import Catlin.C87.W7bb.CTnorm
import Catlin.Cited.FaaDiBruno

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- Entire holomorphic scalar functions are `SmoothNear` every point. -/
private theorem smoothNear_of_differentiable {n : ℕ} {g : Cn n → ℂ}
    (hg : Differentiable ℂ g) (x : Cn n) : SmoothNear g x :=
  SmoothNear.of_contDiff
    (contDiffOn_univ.mp (hg.differentiableOn.contDiffOn_real isOpen_univ le_rfl)) x

/-- Decompose a nonzero multi-index `α` as `α' + e_j`. -/
private theorem exists_add_single_of_ne_zero {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    ∃ (j : Fin n) (α' : Fin n → ℕ), α = α' + Pi.single j 1 := by
  have hex : ∃ j : Fin n, α j ≠ 0 := not_forall.mp fun h => hα (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun i => if i = j then α i - 1 else α i, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
    omega
  · simp [Pi.add_apply, hij]

/-- Any Wirtinger derivative of the zero scalar function vanishes identically. -/
private theorem wirt_zero_fn {n : ℕ} (α β : Fin n → ℕ) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) = fun _ => 0 := by
  have h := wirtDir_const_mul (fun j : Fin n => (Cn.e j : Cn n)) α β 0 (fun _ : Cn n => (1 : ℂ))
  simpa [wirt] using h

/-- For `1 ≤ |μ|`, `‖∂_z^μ z_m‖ ≤ 1` everywhere (equals `1` if `μ = e_m` and `0` otherwise). -/
private theorem norm_wirt_coord_le {n : ℕ} {μ : Fin n → ℕ} (hμ : 1 ≤ midxAbs μ)
    (m : Fin n) (w : Cn n) :
    ‖wirt μ 0 (fun y : Cn n => y m) w‖ ≤ 1 := by
  have hμ_ne : μ ≠ 0 := fun h => by simp [h, midxAbs] at hμ
  obtain ⟨j, μ', rfl⟩ := exists_add_single_of_ne_zero hμ_ne
  have hcoord_sm : SmoothNear (fun y : Cn n => y m) w :=
    smoothNear_of_differentiable (EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable w
  rw [← wirt_dz j μ' 0 hcoord_sm]
  have hdz : dz j (fun y : Cn n => y m) = fun _ => if m = j then (1 : ℂ) else 0 :=
    funext fun y => dz_coord j m y
  rw [hdz]
  by_cases hμ' : μ' = 0
  · subst hμ'
    simp only [wirt_zero]
    split_ifs <;> norm_num
  · obtain ⟨k, μ'', rfl⟩ := exists_add_single_of_ne_zero hμ'
    rw [← wirt_dz k μ'' 0 (SmoothNear.const _ w)]
    have hdzc : dz k (fun _ : Cn n => if m = j then (1 : ℂ) else 0) = fun _ => 0 :=
      funext fun y => dzDir_const (Cn.e k) _ y
    rw [hdzc, wirt_zero_fn]
    norm_num

/-- Each block multi-index in a list is bounded coordinatewise by the list sum. -/
private theorem fst_le_list_sum {m n : ℕ} :
    ∀ (L : _root_.List ((Fin m → ℕ) × Fin n)) {b : (Fin m → ℕ) × Fin n},
      b ∈ L → b.1 ≤ (L.map Prod.fst).sum
  | [], _, hb => by simp at hb
  | a :: tail, b, hb => by
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    rcases _root_.List.mem_cons.mp hb with rfl | htail
    · intro j
      simp [Pi.add_apply]
    · intro j
      exact le_trans (fst_le_list_sum tail htail j) (Nat.le_add_left _ _)

/-- Any nonzero multi-index has positive total order `1 ≤ |α|`. -/
private theorem midxAbs_ne_zero_pos {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    1 ≤ midxAbs α := by
  by_contra hlt
  have h0 : midxAbs α = 0 := by omega
  apply hα
  funext j
  have hj : α j ≤ midxAbs α :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  change α j = 0
  omega

/-- [c87:aux:W7b-near-id-comp] Near-identity holomorphic composition bounds, polydisc mapping inclusion, and closed-polydisc `C^1` Lipschitz estimate in the `C^T` supremum seminorm. -/
theorem nearIdComp (n T : ℕ) :
    ∃ C_comp : ℝ, 1 ≤ C_comp ∧
      ∀ {ρ s : ℝ}, 0 < ρ → s ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {F G f : Cn n → Cn n},
        Differentiable ℂ F → Differentiable ℂ G → Differentiable ℂ f →
        CTnorm T (closedPolydiscR n ρ) (G - _root_.id) ≤ s →
        ((∀ w ∈ closedPolydiscR n ρ,
            supNorm (G w - w) ≤ CTnorm T (closedPolydiscR n ρ) (G - _root_.id) ∧
            CTnorm T (closedPolydiscR n ρ) (G - _root_.id) ≤ s) ∧
          Set.MapsTo G (closedPolydiscR n ρ) (closedPolydiscR n (ρ + s))) ∧
        CTnorm T (closedPolydiscR n ρ) (f ∘ G) ≤
          C_comp * CTnorm T (closedPolydiscR n (ρ + s)) f ∧
        CTnorm T (closedPolydiscR n ρ) (F ∘ G - _root_.id) ≤
          CTnorm T (closedPolydiscR n ρ) (G - _root_.id) +
            C_comp * CTnorm T (closedPolydiscR n (ρ + s)) (F - _root_.id) ∧
        ((∀ u ∈ closedPolydiscR n ρ, ∀ w ∈ closedPolydiscR n ρ,
            supNorm (f u - f w) ≤
              (n : ℝ) * C1seminorm (closedPolydiscR n ρ) f * supNorm (u - w)) ∧
          C1seminorm (closedPolydiscR n ρ) f ≤ CTnorm 1 (closedPolydiscR n ρ) f) := by
  refine ⟨max 1 ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * (2 : ℝ) ^ T), le_max_left _ _, ?_⟩
  intro ρ s _hρ hs F G f hF hG hf hG_eps
  set C_comp : ℝ := max 1 ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * (2 : ℝ) ^ T)
  have hC_comp_ge : (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * (2 : ℝ) ^ T ≤ C_comp :=
    le_max_right _ _
  have hC_comp_one : 1 ≤ C_comp := le_max_left _ _
  have hs_le_one : s ≤ 1 := hs.2
  -- Step 1: (a) near-identity displacement bound and polydisc inclusion `G(P̄_ρ) ⊆ P̄_{ρ + s}`
  have hstep1 :
      ((∀ w ∈ closedPolydiscR n ρ,
          supNorm (G w - w) ≤ CTnorm T (closedPolydiscR n ρ) (G - _root_.id) ∧
          CTnorm T (closedPolydiscR n ρ) (G - _root_.id) ≤ s) ∧
        Set.MapsTo G (closedPolydiscR n ρ) (closedPolydiscR n (ρ + s))) := by
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · exact ⟨(supNorm_sub_id_le_CTnorm_closedPolydiscR T hG.continuous hw).1, hG_eps⟩
    · exact closedPolydiscR_mono (add_le_add le_rfl hG_eps)
        (supNorm_sub_id_le_CTnorm_closedPolydiscR T hG.continuous hw).2
  -- Step 2: derivative bound `‖∂^μ G_m(w)‖ ≤ 2` for `w ∈ P̄_ρ`, `1 ≤ |μ| ≤ T`
  have hstep2 :
      ∀ {w : Cn n}, w ∈ closedPolydiscR n ρ →
        ∀ (μ : Fin n → ℕ) (m : Fin n), 1 ≤ midxAbs μ → midxAbs μ ≤ T →
          ‖wirt μ 0 (fun y => G y m) w‖ ≤ 2 := by
    intro w hw μ m hμ1 hμT
    let D : Cn n → Cn n := G - _root_.id
    have hG_sub_diff : Differentiable ℂ D := hG.sub differentiable_id
    have hsplit : (fun y : Cn n => G y m) =
        (fun y : Cn n => D y m) + (fun y : Cn n => y m) := by
      funext y
      exact (sub_add_cancel (G y m) (y m)).symm
    have hsm1 : SmoothNear (fun y : Cn n => D y m) w :=
      smoothNear_of_differentiable
        ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable.comp hG_sub_diff) w
    have hsm2 : SmoothNear (fun y : Cn n => y m) w :=
      smoothNear_of_differentiable (EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable w
    rw [hsplit, wirt_add μ 0 hsm1 hsm2]
    have hdiff_le : ‖wirt μ 0 (fun y => D y m) w‖ ≤ s :=
      (norm_wirt_le_CTnorm_closedPolydiscR hG_sub_diff hμT hw).trans hG_eps
    have hcoord_le : ‖wirt μ 0 (fun y : Cn n => y m) w‖ ≤ 1 :=
      norm_wirt_coord_le hμ1 m w
    calc ‖wirt μ 0 (fun y => D y m) w + wirt μ 0 (fun y : Cn n => y m) w‖
        ≤ ‖wirt μ 0 (fun y => D y m) w‖ +
            ‖wirt μ 0 (fun y : Cn n => y m) w‖ := norm_add_le _ _
      _ ≤ s + 1 := add_le_add hdiff_le hcoord_le
      _ ≤ 2 := by linarith
  -- Step 3: holomorphic Faà di Bruno expansion and term/coefficient/block bounds
  have hstep3 :
      ∀ {g : Cn n → Cn n}, Differentiable ℂ g →
        ∀ (i : Fin n) (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ T →
          ∀ w ∈ closedPolydiscR n ρ,
            wirt ν 0 (fun y => (g ∘ G) y i) w =
              ∑ t ∈ Catlin.Cited.faaTerms n n ν 0,
                (t.coeff : ℂ) * wirt t.α 0 (fun y => g y i) (G w) * t.holProd G w ∧
            (Catlin.Cited.faaTerms n n ν 0).card ≤ Catlin.Cited.faaDiBrunoBound n T ∧
            ∀ t ∈ Catlin.Cited.faaTerms n n ν 0,
              t.coeff ≤ Catlin.Cited.faaDiBrunoBound n T ∧
              midxAbs t.α ≤ midxAbs ν ∧
              t.holBlocks.length ≤ T ∧
              ∀ b ∈ t.holBlocks, 1 ≤ midxAbs b.1 ∧ midxAbs b.1 ≤ T := by
    intro g hg i ν _hν1 hνT w _hw
    let gi : Cn n → ℂ := fun y => g y i
    have hgi : Differentiable ℂ gi :=
      (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp hg
    have hgi_cd : ContDiffOn ℝ (T : ℕ) gi Set.univ :=
      (hgi.differentiableOn.contDiffOn_real isOpen_univ le_rfl).of_le (by simp)
    have hfb := Catlin.Cited.faaDiBruno isOpen_univ isOpen_univ hG.differentiableOn
      (fun _ _ => Set.mem_univ _) hgi_cd
    have hord : midxAbs ν + midxAbs (0 : Fin n → ℕ) ≤ T := by simpa using hνT
    obtain ⟨hcard, hmeta⟩ := hfb.1 hord
    have hexp : wirt ν 0 (fun y => (g ∘ G) y i) w =
        ∑ t ∈ Catlin.Cited.faaTerms n n ν 0,
          (t.coeff : ℂ) * wirt t.α 0 gi (G w) * t.holProd G w :=
      ((hfb.2.2.2.2 hgi.differentiableOn (Set.mem_univ w) ν 0).1 rfl)
    refine ⟨hexp, hcard, fun t ht => ?_⟩
    obtain ⟨_, hcoeff_le, hhol_nz, _, hhol_sum, _, _, _, hα_le, _, _, _⟩ := hmeta t ht
    have hlen_le : t.holBlocks.length ≤ T := by
      simpa [t.midxAbs_α] using hα_le.trans hνT
    refine ⟨hcoeff_le, hα_le, hlen_le, fun b hb => ?_⟩
    have hb_ne : b.1 ≠ 0 := hhol_nz b hb
    have hb_le : b.1 ≤ ν := hhol_sum ▸ fst_le_list_sum t.holBlocks hb
    exact ⟨midxAbs_ne_zero_pos hb_ne, (Finset.sum_le_sum fun j _ => hb_le j).trans hνT⟩
  -- Step 4: (b) uniform composition bound `‖g ∘ G‖_{C^T(P̄_ρ)} ≤ C_comp * ‖g‖_{C^T(P̄_{ρ + s})}`
  have hstep4 :
      ∀ {g : Cn n → Cn n}, Differentiable ℂ g →
        CTnorm T (closedPolydiscR n ρ) (g ∘ G) ≤
          C_comp * CTnorm T (closedPolydiscR n (ρ + s)) g := by
    intro g hg
    have hM_nn : 0 ≤ CTnorm T (closedPolydiscR n (ρ + s)) g :=
      CTnorm_nonneg T (closedPolydiscR n (ρ + s)) g
    refine CTnorm_le_of_bound (mul_nonneg (zero_le_one.trans hC_comp_one) hM_nn) ?_
    intro i ν hνT w hw
    have hGw : G w ∈ closedPolydiscR n (ρ + s) := hstep1.2 hw
    by_cases hν0 : ν = 0
    · subst hν0
      have h0 : wirt (0 : Fin n → ℕ) 0 (fun y => (g ∘ G) y i) w =
          wirt (0 : Fin n → ℕ) 0 (fun y => g y i) (G w) := by
        simp [wirt_zero]
      rw [h0]
      calc ‖wirt (0 : Fin n → ℕ) 0 (fun y => g y i) (G w)‖
          ≤ CTnorm T (closedPolydiscR n (ρ + s)) g :=
            norm_wirt_le_CTnorm_closedPolydiscR hg hνT hGw
        _ = 1 * CTnorm T (closedPolydiscR n (ρ + s)) g := (one_mul _).symm
        _ ≤ C_comp * CTnorm T (closedPolydiscR n (ρ + s)) g :=
            mul_le_mul_of_nonneg_right hC_comp_one hM_nn
    · have hν1 : 1 ≤ midxAbs ν := midxAbs_ne_zero_pos hν0
      obtain ⟨hexp, hcard, hterms⟩ := hstep3 hg i ν hν1 hνT w hw
      rw [hexp]
      have htri :
          ‖∑ t ∈ Catlin.Cited.faaTerms n n ν 0,
              (t.coeff : ℂ) * wirt t.α 0 (fun y => g y i) (G w) * t.holProd G w‖ ≤
            ∑ t ∈ Catlin.Cited.faaTerms n n ν 0,
              (t.coeff : ℝ) * ‖wirt t.α 0 (fun y => g y i) (G w)‖ * ‖t.holProd G w‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [norm_mul, Complex.norm_natCast]
      have hterm_le : ∀ t ∈ Catlin.Cited.faaTerms n n ν 0,
          (t.coeff : ℝ) * ‖wirt t.α 0 (fun y => g y i) (G w)‖ * ‖t.holProd G w‖ ≤
            (Catlin.Cited.faaDiBrunoBound n T : ℝ) *
              CTnorm T (closedPolydiscR n (ρ + s)) g * (2 : ℝ) ^ T := by
        intro t ht
        obtain ⟨hcoeff_le, hα_le, hlen_le, hblks⟩ := hterms t ht
        have hc : (t.coeff : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
          exact_mod_cast hcoeff_le
        have hfg : ‖wirt t.α 0 (fun y => g y i) (G w)‖ ≤
            CTnorm T (closedPolydiscR n (ρ + s)) g :=
          norm_wirt_le_CTnorm_closedPolydiscR hg (hα_le.trans hνT) hGw
        have hhol : ‖t.holProd G w‖ ≤ (2 : ℝ) ^ T := by
          have h1 := t.norm_holProd_le_pow (fun b hb =>
            hstep2 hw b.1 b.2 (hblks b hb).1 (hblks b hb).2)
          exact h1.trans (pow_le_pow_right₀ (by norm_num) hlen_le)
        have hprod1 : (t.coeff : ℝ) * ‖wirt t.α 0 (fun y => g y i) (G w)‖ ≤
            (Catlin.Cited.faaDiBrunoBound n T : ℝ) *
              CTnorm T (closedPolydiscR n (ρ + s)) g :=
          mul_le_mul hc hfg (norm_nonneg _) (Nat.cast_nonneg _)
        exact mul_le_mul hprod1 hhol (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hM_nn)
      have hsum_le :
          ∑ _t ∈ Catlin.Cited.faaTerms n n ν 0,
              (Catlin.Cited.faaDiBrunoBound n T : ℝ) *
                CTnorm T (closedPolydiscR n (ρ + s)) g * (2 : ℝ) ^ T ≤
            ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * (2 : ℝ) ^ T) *
              CTnorm T (closedPolydiscR n (ρ + s)) g := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcardR : ((Catlin.Cited.faaTerms n n ν 0).card : ℝ) ≤
            (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
          exact_mod_cast hcard
        have hnonneg : 0 ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) *
            CTnorm T (closedPolydiscR n (ρ + s)) g * (2 : ℝ) ^ T :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM_nn) (by positivity)
        calc ((Catlin.Cited.faaTerms n n ν 0).card : ℝ) *
              ((Catlin.Cited.faaDiBrunoBound n T : ℝ) *
                CTnorm T (closedPolydiscR n (ρ + s)) g * (2 : ℝ) ^ T)
            ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) *
                ((Catlin.Cited.faaDiBrunoBound n T : ℝ) *
                  CTnorm T (closedPolydiscR n (ρ + s)) g * (2 : ℝ) ^ T) :=
              mul_le_mul_of_nonneg_right hcardR hnonneg
          _ = ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * (2 : ℝ) ^ T) *
                CTnorm T (closedPolydiscR n (ρ + s)) g := by ring
      calc ‖∑ t ∈ Catlin.Cited.faaTerms n n ν 0,
              (t.coeff : ℂ) * wirt t.α 0 (fun y => g y i) (G w) * t.holProd G w‖
          ≤ ∑ t ∈ Catlin.Cited.faaTerms n n ν 0,
              (t.coeff : ℝ) * ‖wirt t.α 0 (fun y => g y i) (G w)‖ * ‖t.holProd G w‖ := htri
        _ ≤ ∑ _t ∈ Catlin.Cited.faaTerms n n ν 0,
              (Catlin.Cited.faaDiBrunoBound n T : ℝ) *
                CTnorm T (closedPolydiscR n (ρ + s)) g * (2 : ℝ) ^ T :=
            Finset.sum_le_sum hterm_le
        _ ≤ ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * (2 : ℝ) ^ T) *
              CTnorm T (closedPolydiscR n (ρ + s)) g := hsum_le
        _ ≤ C_comp * CTnorm T (closedPolydiscR n (ρ + s)) g :=
            mul_le_mul_of_nonneg_right hC_comp_ge hM_nn
  -- Step 5: (c) decomposition `F ∘ G - id = (F - id) ∘ G + (G - id)` and triangle inequality
  have hstep5 :
      CTnorm T (closedPolydiscR n ρ) (F ∘ G - _root_.id) ≤
        CTnorm T (closedPolydiscR n ρ) (G - _root_.id) +
          C_comp * CTnorm T (closedPolydiscR n (ρ + s)) (F - _root_.id) := by
    have hdecomp : F ∘ G - _root_.id = (F - _root_.id) ∘ G + (G - _root_.id) := by
      funext w
      exact (sub_add_sub_cancel (F (G w)) (G w) w).symm
    have htri :
        CTnorm T (closedPolydiscR n ρ) ((F - _root_.id) ∘ G + (G - _root_.id)) ≤
          CTnorm T (closedPolydiscR n ρ) ((F - _root_.id) ∘ G) +
            CTnorm T (closedPolydiscR n ρ) (G - _root_.id) :=
      CTnorm_add_le (isCompact_closedPolydiscR ρ)
        ((hF.sub differentiable_id).comp hG) (hG.sub differentiable_id)
    have hcomp := hstep4 (hF.sub differentiable_id)
    rw [hdecomp]
    linarith
  -- Step 6: (d) closed-polydisc `C^1` Lipschitz estimate and `[f]_{1, ρ} ≤ ‖f‖_{C^1(P̄_ρ)}`
  have hstep6 :
      (∀ u ∈ closedPolydiscR n ρ, ∀ w ∈ closedPolydiscR n ρ,
          supNorm (f u - f w) ≤
            (n : ℝ) * C1seminorm (closedPolydiscR n ρ) f * supNorm (u - w)) ∧
        C1seminorm (closedPolydiscR n ρ) f ≤ CTnorm 1 (closedPolydiscR n ρ) f :=
    ⟨fun u hu w hw => supNorm_sub_le_C1seminorm_closedPolydiscR hf hu hw,
     C1seminorm_le_CTnorm_one (closedPolydiscR n ρ) f⟩
  exact ⟨hstep1, hstep4 hf, hstep5, hstep6⟩

end Catlin.C87.W7b
