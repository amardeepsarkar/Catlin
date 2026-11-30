import Catlin.C87.W7ba.Tracked

/-!
# Catlin.C87.W7bc.Tower

Boundary-system towers of generation `g` (`0 ≤ g ≤ N_Γ`) and modular link predicates `(TW2)`–`(TW4)`
for Chapter `W7bc` (Catlin 1987, §8: semicontinuity via boundary-system towers, blueprint
definition `c87:aux:W7b-tower`, Definition 32.1):

* `towerRg N g = 2 - g / (N + 1)`, `towerSg N g = 4 - g / (N + 1)`, and
  `towerImgRadius N g = 1 / 2 + g / (2 N + 2)`: generation-dependent polydisc radii (`R_g ∈ (1, 2]`,
  `S_g ∈ (3, 4]`, `1 / 2 + g / (2 N_Γ + 2) ∈ [1 / 2, 1)` for `0 ≤ g ≤ N_Γ`).
* `IsTailTranslationFrom k G`: coordinatewise translation condition `G_m(z) = z_m + t_m` for
  `0`-based `k ≤ m.val` (`m > k` in 1-based indexing), together with upper-triangular inverse
  transfer (`IsUpperTriangularMap.inv_of_bihol`).
* `IsTowerLinkTW2`, `IsTowerLinkTW3`, `IsTowerLinkTW4`: standalone link predicates for `(TW2)`,
  `(TW3)`, and `(TW4)`, reusable on both full towers and intermediate links in
  `c87:aux:W7b-tower-domains`, `c87:aux:W7b-fresh-link`, and `c87:aux:W7b-retained-link`.
* `Catlin.C87.W7b.Tower`: primary definition node for `c87:aux:W7b-tower`, with complete API
  including initial/top level projections, `(TW4)` lexicographic and `δ`-scale consequences,
  pullback lift identity `z''_μ = H_μ(z''_{μ+1})`, rank monotonicity `p_μ ≤ p_{μ+1}` (and
  `p_{μ+1} = p_μ` whenever `p_μ + 2 ≤ μ`), generation/package weakening `mono_gen`, and direct
  bridge from `thm73Setting`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Generation-dependent polydisc radii `R_g`, `S_g`, and `1/2 + g/(2N_Γ+2)` -/

/-- Generation-`g` system polydisc radius `R_g := 2 - g / (N + 1)` (`N = N_Γ`,
Definition 32.1). -/
noncomputable def towerRg (N g : ℕ) : ℝ :=
  2 - (g : ℝ) / ((N : ℝ) + 1)

/-- Generation-`g` factor norm polydisc radius `S_g := 4 - g / (N + 1)` (`N = N_Γ`,
Definition 32.1). -/
noncomputable def towerSg (N g : ℕ) : ℝ :=
  4 - (g : ℝ) / ((N : ℝ) + 1)

/-- Generation-`g` transition image radius `1 / 2 + g / (2 N + 2)` in `(TW2)`
(`N = N_Γ`, Definition 32.1). -/
noncomputable def towerImgRadius (N g : ℕ) : ℝ :=
  1 / 2 + (g : ℝ) / (2 * (N : ℝ) + 2)

section RadiiAPI

@[simp] theorem towerRg_zero (N : ℕ) : towerRg N 0 = 2 := by
  simp [towerRg]

@[simp] theorem towerSg_zero (N : ℕ) : towerSg N 0 = 4 := by
  simp [towerSg]

@[simp] theorem towerImgRadius_zero (N : ℕ) : towerImgRadius N 0 = 1 / 2 := by
  simp [towerImgRadius]

theorem towerSg_eq_add_two (N g : ℕ) : towerSg N g = towerRg N g + 2 := by
  unfold towerSg towerRg
  ring

theorem towerImgRadius_eq (N g : ℕ) :
    towerImgRadius N g = 1 / 2 + (g : ℝ) / (2 * ((N : ℝ) + 1)) := by
  unfold towerImgRadius
  congr 2
  ring

theorem towerRg_step (N g : ℕ) :
    towerRg N g - towerRg N (g + 1) = 1 / ((N : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  unfold towerRg
  push_cast
  field_simp [hpos.ne']
  ring

theorem towerSg_step (N g : ℕ) :
    towerSg N g - towerSg N (g + 1) = 1 / ((N : ℝ) + 1) := by
  rw [towerSg_eq_add_two, towerSg_eq_add_two]
  linarith [towerRg_step N g]

theorem towerImgRadius_step (N g : ℕ) :
    towerImgRadius N (g + 1) - towerImgRadius N g = 1 / (2 * ((N : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  rw [towerImgRadius_eq, towerImgRadius_eq]
  push_cast
  field_simp [hpos.ne']
  ring

theorem towerRg_anti (N : ℕ) {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) :
    towerRg N g₂ ≤ towerRg N g₁ := by
  unfold towerRg
  have hle : (g₁ : ℝ) / ((N : ℝ) + 1) ≤ (g₂ : ℝ) / ((N : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hg) (by positivity)
  linarith

theorem towerSg_anti (N : ℕ) {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) :
    towerSg N g₂ ≤ towerSg N g₁ := by
  rw [towerSg_eq_add_two, towerSg_eq_add_two]
  linarith [towerRg_anti N hg]

theorem towerImgRadius_mono (N : ℕ) {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) :
    towerImgRadius N g₁ ≤ towerImgRadius N g₂ := by
  unfold towerImgRadius
  have hle : (g₁ : ℝ) / (2 * (N : ℝ) + 2) ≤ (g₂ : ℝ) / (2 * (N : ℝ) + 2) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hg) (by positivity)
  linarith

theorem towerRg_ge_one_add_inv {N g : ℕ} (hg : g ≤ N) :
    1 + 1 / ((N : ℝ) + 1) ≤ towerRg N g := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN : towerRg N N = 1 + 1 / ((N : ℝ) + 1) := by
    unfold towerRg
    field_simp [hpos.ne']
    ring
  rw [← hN]
  exact towerRg_anti N hg

theorem one_lt_towerRg {N g : ℕ} (hg : g ≤ N) : 1 < towerRg N g := by
  have hinv : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  linarith [towerRg_ge_one_add_inv hg]

theorem towerRg_le_two (N g : ℕ) : towerRg N g ≤ 2 := by
  unfold towerRg
  have hnn : (0 : ℝ) ≤ (g : ℝ) / ((N : ℝ) + 1) := by positivity
  linarith

theorem towerRg_mem_Ioc {N g : ℕ} (hg : g ≤ N) :
    towerRg N g ∈ Set.Ioc (1 : ℝ) 2 :=
  ⟨one_lt_towerRg hg, towerRg_le_two N g⟩

theorem towerRg_mem_Icc {N g : ℕ} (hg : g ≤ N) :
    towerRg N g ∈ Set.Icc (1 : ℝ) 2 :=
  ⟨(one_lt_towerRg hg).le, towerRg_le_two N g⟩

theorem towerSg_ge_three_add_inv {N g : ℕ} (hg : g ≤ N) :
    3 + 1 / ((N : ℝ) + 1) ≤ towerSg N g := by
  rw [towerSg_eq_add_two]
  linarith [towerRg_ge_one_add_inv hg]

theorem three_lt_towerSg {N g : ℕ} (hg : g ≤ N) : 3 < towerSg N g := by
  have hinv : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  linarith [towerSg_ge_three_add_inv hg]

theorem towerSg_le_four (N g : ℕ) : towerSg N g ≤ 4 := by
  rw [towerSg_eq_add_two]
  linarith [towerRg_le_two N g]

theorem towerSg_mem_Ioc {N g : ℕ} (hg : g ≤ N) :
    towerSg N g ∈ Set.Ioc (3 : ℝ) 4 :=
  ⟨three_lt_towerSg hg, towerSg_le_four N g⟩

theorem half_le_towerImgRadius (N g : ℕ) : 1 / 2 ≤ towerImgRadius N g := by
  unfold towerImgRadius
  have hnn : (0 : ℝ) ≤ (g : ℝ) / (2 * (N : ℝ) + 2) := by positivity
  linarith

theorem towerImgRadius_lt_one {N g : ℕ} (hg : g ≤ N) :
    towerImgRadius N g < 1 := by
  unfold towerImgRadius
  have hden : (0 : ℝ) < 2 * (N : ℝ) + 2 := by positivity
  have hlt : (g : ℝ) / (2 * (N : ℝ) + 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    have hgN : (g : ℝ) ≤ (N : ℝ) := by exact_mod_cast hg
    linarith
  linarith

end RadiiAPI

/-! ### 2. Tail coordinate translations and upper-triangular inverse transfer -/

/-- `G : ℂⁿ → ℂⁿ` acts as a translation in all coordinates strictly above `k` in 1-based indexing
(`k ≤ m.val` in `0`-based `Fin n`, clause `(TW2)(b)` of Definition 32.1): for every `m : Fin n`
with `k ≤ m.val`, there is a constant `t_m ∈ ℂ` such that `G z m = z m + t_m` for all `z`. -/
def IsTailTranslationFrom {n : ℕ} (k : ℕ) (G : Cn n → Cn n) : Prop :=
  ∀ m : Fin n, k ≤ m.val → ∃ t : ℂ, ∀ z : Cn n, G z m = z m + t

section TailTranslationAndUpperAPI

variable {n : ℕ}

theorem isTailTranslationFrom_iff_at_zero (k : ℕ) (G : Cn n → Cn n) :
    IsTailTranslationFrom k G ↔ ∀ m : Fin n, k ≤ m.val → ∀ z : Cn n, G z m = z m + G 0 m := by
  constructor
  · intro h m hm z
    obtain ⟨t, ht⟩ := h m hm
    have h0 := ht 0
    simp only [PiLp.zero_apply, zero_add] at h0
    rw [ht z, h0]
  · exact fun h m hm => ⟨G 0 m, h m hm⟩

theorem IsTailTranslationFrom.apply_eq {k : ℕ} {G : Cn n → Cn n}
    (hG : IsTailTranslationFrom k G) {m : Fin n} (hm : k ≤ m.val) (z : Cn n) :
    G z m = z m + G 0 m :=
  (isTailTranslationFrom_iff_at_zero k G).mp hG m hm z

theorem IsTailTranslationFrom.sub_id_apply {k : ℕ} {G : Cn n → Cn n}
    (hG : IsTailTranslationFrom k G) {m : Fin n} (hm : k ≤ m.val) (z : Cn n) :
    ((G - (_root_.id : Cn n → Cn n)) z) m = G 0 m := by
  change G z m - z m = G 0 m
  rw [hG.apply_eq hm z, add_sub_cancel_left]

theorem IsTailTranslationFrom.id (k : ℕ) :
    IsTailTranslationFrom k (_root_.id : Cn n → Cn n) :=
  fun m _ => ⟨0, fun z => by simp⟩

theorem IsTailTranslationFrom.fun_id (k : ℕ) :
    IsTailTranslationFrom k (fun z : Cn n => z) :=
  IsTailTranslationFrom.id k

theorem IsTailTranslationFrom.add_const (k : ℕ) (w₀ : Cn n) :
    IsTailTranslationFrom k (fun z : Cn n => z + w₀) :=
  fun m _ => ⟨w₀ m, fun _ => rfl⟩

theorem IsTailTranslationFrom.sub_const (k : ℕ) (w₀ : Cn n) :
    IsTailTranslationFrom k (fun z : Cn n => z - w₀) :=
  fun m _ => ⟨-w₀ m, fun z => sub_eq_add_neg (z m) (w₀ m)⟩

theorem IsTailTranslationFrom.mono_level {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {G : Cn n → Cn n} (hG : IsTailTranslationFrom k₁ G) :
    IsTailTranslationFrom k₂ G :=
  fun m hm => hG m (Nat.le_trans hk hm)

theorem IsTailTranslationFrom.comp {k : ℕ} {F G : Cn n → Cn n}
    (hF : IsTailTranslationFrom k F) (hG : IsTailTranslationFrom k G) :
    IsTailTranslationFrom k (F ∘ G) := by
  intro m hm
  obtain ⟨tF, htF⟩ := hF m hm
  obtain ⟨tG, htG⟩ := hG m hm
  refine ⟨tG + tF, fun z => ?_⟩
  simp only [Function.comp_apply, htF (G z), htG z, add_assoc]

theorem IsTailTranslationFrom.inv_of_rightInv {k : ℕ} {G GInv : Cn n → Cn n}
    (hG : IsTailTranslationFrom k G) (hR : Function.RightInverse GInv G) :
    IsTailTranslationFrom k GInv := by
  intro m hm
  obtain ⟨t, ht⟩ := hG m hm
  refine ⟨-t, fun w => ?_⟩
  have hw := congrArg (fun v : Cn n => v m) (hR w)
  dsimp only at hw
  rw [ht (GInv w)] at hw
  rw [← hw, add_neg_cancel_right]

/-- If `G : ℂⁿ → ℂⁿ` is a holomorphic upper-triangular map with holomorphic right inverse `GInv`,
then `GInv` is also upper-triangular and its diagonal partials `∂_{w_m} (GInv_m)(w)` never vanish
(used in `c87:aux:W7b-jet-triangular` Steps 1 and 12). -/
theorem IsUpperTriangularMap.inv_of_bihol {G GInv : Cn n → Cn n}
    (hG : Differentiable ℂ G) (hGInv : Differentiable ℂ GInv)
    (hR : Function.RightInverse GInv G) (hup : IsUpperTriangularMap G) :
    IsUpperTriangularMap GInv ∧ ∀ (m : Fin n) (w : Cn n), dz m (fun u => GInv u m) w ≠ 0 := by
  have hchain : ∀ (m j : Fin n) (w : Cn n),
      (∑ k : Fin n, dz k (fun z => G z m) (GInv w) * dz j (fun u => GInv u k) w) =
        if m = j then 1 else 0 := by
    intro m j w
    have hcomp : HasFDerivAt (G ∘ GInv)
        ((fderiv ℂ G (GInv w)).comp (fderiv ℂ GInv w)) w :=
      (hG (GInv w)).hasFDerivAt.comp w (hGInv w).hasFDerivAt
    have hid : G ∘ GInv = _root_.id := funext hR
    have hfd : (fderiv ℂ G (GInv w)).comp (fderiv ℂ GInv w) = ContinuousLinearMap.id ℂ (Cn n) := by
      have h1 := hcomp.fderiv
      rw [hid, fderiv_id] at h1
      exact h1.symm
    have happ := congrArg (fun L : Cn n →L[ℂ] Cn n => L (Cn.e j) m) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Cn.e_apply] at happ
    rw [fderiv_complex_apply_eq_sum_dz (hG (GInv w))] at happ
    rw [← happ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_complex_coord (hGInv w)]
    rfl
  have hrec : ∀ d : ℕ, ∀ m : Fin n, n - m.val ≤ d →
      (∀ j : Fin n, j < m → ∀ w : Cn n, dz j (fun u => GInv u m) w = 0) ∧
      (∀ w : Cn n, dz m (fun u => GInv u m) w ≠ 0) := by
    intro d
    induction d with
    | zero =>
      intro m hm
      exact absurd m.isLt (by omega)
    | succ d ih =>
      intro m hm
      have hdiag_eq : ∀ (j : Fin n), j ≤ m → ∀ w : Cn n,
          dz m (fun z => G z m) (GInv w) * dz j (fun u => GInv u m) w =
            if m = j then 1 else 0 := by
        intro j hjm w
        rw [← hchain m j w, Finset.sum_eq_single m]
        · intro k _ hkm
          rcases lt_or_gt_of_ne hkm with hlt | hgt
          · rw [(hup m).dz_zero_of_lt hlt (GInv w), zero_mul]
          · have hjk : j < k := lt_of_le_of_lt hjm hgt
            have hk_ih := (ih k (by omega)).1 j hjk w
            rw [hk_ih, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ m))
      have hne : ∀ w : Cn n, dz m (fun z => G z m) (GInv w) ≠ 0 ∧
          dz m (fun u => GInv u m) w ≠ 0 := by
        intro w
        have h1 := hdiag_eq m le_rfl w
        simp only [↓reduceIte] at h1
        exact mul_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
      refine ⟨fun j hjm w => ?_, fun w => (hne w).2⟩
      have h0 := hdiag_eq j hjm.le w
      simp only [hjm.ne', ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hne w).1
  have hdz : ∀ m : Fin n,
      (∀ j : Fin n, j < m → ∀ w : Cn n, dz j (fun u => GInv u m) w = 0) ∧
      (∀ w : Cn n, dz m (fun u => GInv u m) w ≠ 0) :=
    fun m => hrec n m (Nat.sub_le n m.val)
  refine ⟨fun m w₁ w₂ hw => ?_, fun m w => (hdz m).2 w⟩
  let gm : Cn n → ℂ := fun u => GInv u m
  have hgm : Differentiable ℂ gm :=
    (EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable.comp hGInv
  let γ : ℝ → Cn n := fun t => w₁ + t • (w₂ - w₁)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => gm (γ s)) 0 t := by
    intro t _
    have hγt : HasDerivAt γ (w₂ - w₁) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (w₂ - w₁)).const_add w₁
    have hgmR : DifferentiableAt ℝ gm (γ t) :=
      ((hgm (γ t)).hasFDerivAt.restrictScalars ℝ).differentiableAt
    have hcomp := HasFDerivAt.comp_hasDerivAt t hgmR.hasFDerivAt hγt
    have hzero : fderiv ℝ gm (γ t) (w₂ - w₁) = 0 := by
      have hRC : fderiv ℝ gm (γ t) (w₂ - w₁) = fderiv ℂ gm (γ t) (w₂ - w₁) :=
        congrArg (fun L : Cn n →L[ℝ] ℂ => L (w₂ - w₁))
          ((hgm (γ t)).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hRC]
      conv_lhs => rw [Cn.eq_sum_smul_e (w₂ - w₁)]
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, smul_eq_mul, ← dzDir_of_differentiableAt_complex (hgm (γ t)), ← dz]
      by_cases hjm : j < m
      · rw [(hdz m).1 j hjm (γ t), mul_zero]
      · have hdiff : (w₂ - w₁) j = 0 := sub_eq_zero.mpr (hw j (not_lt.mp hjm)).symm
        rw [hdiff, zero_mul]
    rwa [hzero] at hcomp
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => gm (γ s))
    (f' := fun _ : ℝ => (0 : ℂ))
    (C := 0)
    (s := Set.Icc (0 : ℝ) 1)
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun _ _ => by simp)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h0 : gm (γ 0) = GInv w₁ m := by simp [γ, gm]
  have h1 : gm (γ 1) = GInv w₂ m := by simp [γ, gm]
  simp only [h0, h1, zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
  exact hmv.symm

end TailTranslationAndUpperAPI

/-! ### 3. Modular link predicates `(TW2)`, `(TW3)`, `(TW4)` -/

/-- Clause `(TW2)` of Definition 32.1 for a single link at dimension `μ` (`1 ≤ μ ≤ d - 1`) and
generation `g`: two-sided factored transition `H = Θ_L⁻¹ ∘ E ∘ Θ_R` with `ψ_{μ+1} = ψ_μ ∘ H`,
`H(0) = 0`, `H(P̄_2) ⊆ P_{1/2 + g/(2N+2)}`, core polynomial automorphism `E` (`(TW2)(a)`),
upper-triangular tail-translating polynomial automorphisms `Θ_L, Θ_R` (`(TW2)(b)`), and `C^T(P̄_{S_g})`
near-identity bounds (`(TW2)(c)`). -/
structure IsTowerLinkTW2 {n : ℕ} (N T g μ : ℕ) (Ctow C_E_star κ_star : ℝ)
    (Λ_μ : _root_.List ℝ)
    (ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv : Cn n → Cn n)
    (γ κ : ℝ) : Prop where
  /-- Chart factorization `ψ_{μ+1} = ψ_μ ∘ H_μ`. -/
  ψ_comp : ψ_next = ψ_curr ∘ H
  /-- Two-sided factored form `H_μ = (Θ_L^(μ))⁻¹ ∘ E_μ ∘ Θ_R^(μ+1)`. -/
  H_fact : H = Θ_L_inv ∘ E ∘ Θ_R
  /-- Origin preservation `H_μ(0) = 0`. -/
  H_zero : H 0 = 0
  /-- Closed-polydisc image inclusion `H_μ(P̄_2) ⊆ P_{1/2 + g/(2N+2)}`. -/
  H_mapsTo : Set.MapsTo H (closedPolydiscR n 2) (polydiscR n (towerImgRadius N g))
  /-- `(a)` `E_μ` is a holomorphic polynomial map. -/
  E_poly : IsHolPolyMap E
  /-- `(a)` `E_μ⁻¹` is a holomorphic polynomial map. -/
  E_inv_poly : IsHolPolyMap E_inv
  /-- `(a)` `E_μ⁻¹ ∘ E_μ = id`. -/
  E_leftInv : Function.LeftInverse E_inv E
  /-- `(a)` `E_μ ∘ E_μ⁻¹ = id`. -/
  E_rightInv : Function.RightInverse E_inv E
  /-- `(a)` `E_μ(0) = 0`. -/
  E_zero : E 0 = 0
  /-- `(a)` Head diagonal scaling `E_{μ, j}(z) = (γ_μ κ_μ)^{1/λ_j} z_j` for `0`-based `j.val < μ`
  (`1 ≤ j ≤ μ` in 1-based indexing). -/
  E_head : ∀ (j : Fin n), j.val < μ → ∀ z : Cn n,
    E z j = (Real.rpow (γ * κ) (listRecip n Λ_μ j) : ℂ) * z j
  /-- `(a)` Tail coordinate dependence: for `μ ≤ j.val` (`j > μ` in 1-based indexing), `E_{μ, j}`
  depends only on `(z_{μ+1}, …, z_n)`. -/
  E_tail : ∀ (j : Fin n) (hj : μ ≤ j.val),
    DependsOnTailFrom ⟨μ, Nat.lt_of_le_of_lt hj j.isLt⟩ (fun z => E z j)
  /-- `(a)` Norm bound `‖E_μ‖_{C^T(P̄_4)} ≤ C_E^* γ_μ^{1/T}`. -/
  E_norm : CTnorm T (closedPolydiscR n 4) E ≤ C_E_star * Real.rpow γ (1 / (T : ℝ))
  /-- `(a)` Scale parameter range `γ_μ ∈ (0, 1)`. -/
  γ_mem : γ ∈ Set.Ioo (0 : ℝ) 1
  /-- `(a)` Dilation constant range `κ_μ ∈ [κ_*, 1]`. -/
  κ_mem : κ ∈ Set.Icc κ_star 1
  /-- `(b)` `Θ_L^(μ)` is a holomorphic polynomial map. -/
  Θ_L_poly : IsHolPolyMap Θ_L
  /-- `(b)` `(Θ_L^(μ))⁻¹` is a holomorphic polynomial map. -/
  Θ_L_inv_poly : IsHolPolyMap Θ_L_inv
  /-- `(b)` `(Θ_L^(μ))⁻¹ ∘ Θ_L^(μ) = id`. -/
  Θ_L_leftInv : Function.LeftInverse Θ_L_inv Θ_L
  /-- `(b)` `Θ_L^(μ) ∘ (Θ_L^(μ))⁻¹ = id`. -/
  Θ_L_rightInv : Function.RightInverse Θ_L_inv Θ_L
  /-- `(b)` `Θ_R^(μ+1)` is a holomorphic polynomial map. -/
  Θ_R_poly : IsHolPolyMap Θ_R
  /-- `(b)` `(Θ_R^(μ+1))⁻¹` is a holomorphic polynomial map. -/
  Θ_R_inv_poly : IsHolPolyMap Θ_R_inv
  /-- `(b)` `(Θ_R^(μ+1))⁻¹ ∘ Θ_R^(μ+1) = id`. -/
  Θ_R_leftInv : Function.LeftInverse Θ_R_inv Θ_R
  /-- `(b)` `Θ_R^(μ+1) ∘ (Θ_R^(μ+1))⁻¹ = id`. -/
  Θ_R_rightInv : Function.RightInverse Θ_R_inv Θ_R
  /-- `(b)` `Θ_L^(μ)` is upper-triangular. -/
  Θ_L_upper : IsUpperTriangularMap Θ_L
  /-- `(b)` `Θ_R^(μ+1)` is upper-triangular. -/
  Θ_R_upper : IsUpperTriangularMap Θ_R
  /-- `(b)` `Θ_L^(μ)` is a translation in coordinates `> μ` (`0`-based `μ ≤ m.val`). -/
  Θ_L_trans : IsTailTranslationFrom μ Θ_L
  /-- `(b)` `Θ_R^(μ+1)` is a translation in coordinates `> μ + 1` (`0`-based `μ + 1 ≤ m.val`). -/
  Θ_R_trans : IsTailTranslationFrom (μ + 1) Θ_R
  /-- `(c)` `‖Θ_L^(μ) - id‖_{C^T(P̄_{S_g})} ≤ C_tow(g) γ_μ²`. -/
  Θ_L_norm : CTnorm T (closedPolydiscR n (towerSg N g)) (Θ_L - _root_.id) ≤ Ctow * γ ^ 2
  /-- `(c)` `‖(Θ_L^(μ))⁻¹ - id‖_{C^T(P̄_{S_g})} ≤ C_tow(g) γ_μ²`. -/
  Θ_L_inv_norm : CTnorm T (closedPolydiscR n (towerSg N g)) (Θ_L_inv - _root_.id) ≤ Ctow * γ ^ 2
  /-- `(c)` `‖Θ_R^(μ+1) - id‖_{C^T(P̄_{S_g})} ≤ C_tow(g) γ_μ³`. -/
  Θ_R_norm : CTnorm T (closedPolydiscR n (towerSg N g)) (Θ_R - _root_.id) ≤ Ctow * γ ^ 3
  /-- `(c)` `‖(Θ_R^(μ+1))⁻¹ - id‖_{C^T(P̄_{S_g})} ≤ C_tow(g) γ_μ³`. -/
  Θ_R_inv_norm : CTnorm T (closedPolydiscR n (towerSg N g)) (Θ_R_inv - _root_.id) ≤ Ctow * γ ^ 3

namespace IsTowerLinkTW2

variable {n N T g μ : ℕ} {Ctow C_E_star κ_star : ℝ} {Λ_μ : _root_.List ℝ}
  {ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv : Cn n → Cn n} {γ κ : ℝ}

theorem isPolyAutomorphism_E
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsPolyAutomorphism E :=
  IsPolyAutomorphism.of_inv h.E_poly h.E_inv_poly h.E_leftInv h.E_rightInv

theorem isPolyAutomorphism_E_inv
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsPolyAutomorphism E_inv :=
  IsPolyAutomorphism.of_inv h.E_inv_poly h.E_poly h.E_rightInv h.E_leftInv

theorem isPolyAutomorphism_Θ_L
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsPolyAutomorphism Θ_L :=
  IsPolyAutomorphism.of_inv h.Θ_L_poly h.Θ_L_inv_poly h.Θ_L_leftInv h.Θ_L_rightInv

theorem isPolyAutomorphism_Θ_L_inv
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsPolyAutomorphism Θ_L_inv :=
  IsPolyAutomorphism.of_inv h.Θ_L_inv_poly h.Θ_L_poly h.Θ_L_rightInv h.Θ_L_leftInv

theorem isPolyAutomorphism_Θ_R
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsPolyAutomorphism Θ_R :=
  IsPolyAutomorphism.of_inv h.Θ_R_poly h.Θ_R_inv_poly h.Θ_R_leftInv h.Θ_R_rightInv

theorem isPolyAutomorphism_Θ_R_inv
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsPolyAutomorphism Θ_R_inv :=
  IsPolyAutomorphism.of_inv h.Θ_R_inv_poly h.Θ_R_poly h.Θ_R_rightInv h.Θ_R_leftInv

theorem isPolyAutomorphism_H
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsPolyAutomorphism H := by
  rw [h.H_fact]
  exact h.isPolyAutomorphism_Θ_L_inv.comp (h.isPolyAutomorphism_E.comp h.isPolyAutomorphism_Θ_R)

theorem leftInverse_H_inv
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    Function.LeftInverse (Θ_R_inv ∘ E_inv ∘ Θ_L) H := by
  intro z
  rw [h.H_fact]
  simp only [Function.comp_apply]
  rw [h.Θ_L_rightInv, h.E_leftInv, h.Θ_R_leftInv]

theorem rightInverse_H_inv
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    Function.RightInverse (Θ_R_inv ∘ E_inv ∘ Θ_L) H := by
  intro w
  rw [h.H_fact]
  simp only [Function.comp_apply]
  rw [h.Θ_R_rightInv, h.E_rightInv, h.Θ_L_leftInv]

theorem Θ_L_inv_upper
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsUpperTriangularMap Θ_L_inv :=
  (h.Θ_L_upper.inv_of_bihol h.Θ_L_poly.differentiable h.Θ_L_inv_poly.differentiable
    h.Θ_L_rightInv).1

theorem Θ_R_inv_upper
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsUpperTriangularMap Θ_R_inv :=
  (h.Θ_R_upper.inv_of_bihol h.Θ_R_poly.differentiable h.Θ_R_inv_poly.differentiable
    h.Θ_R_rightInv).1

theorem Θ_L_inv_trans
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsTailTranslationFrom μ Θ_L_inv :=
  h.Θ_L_trans.inv_of_rightInv h.Θ_L_rightInv

theorem Θ_R_inv_trans
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ) :
    IsTailTranslationFrom (μ + 1) Θ_R_inv :=
  h.Θ_R_trans.inv_of_rightInv h.Θ_R_rightInv

/-- Explicit `1 / Λ_μ[j]` form of `E_head` when `j.val < Λ_μ.length`. -/
theorem E_head_getElem
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ)
    {j : Fin n} (hj : j.val < μ) (hj_len : j.val < Λ_μ.length) (z : Cn n) :
    E z j = (Real.rpow (γ * κ) (1 / (Λ_μ[j.val]'hj_len)) : ℂ) * z j := by
  rw [h.E_head j hj z, listRecip_of_lt Λ_μ hj_len, one_div]

/-- Monotonicity of `(TW2)` under increasing generation `g ≤ g'`, increasing `Ctow ≤ Ctow'`,
increasing `C_E_star ≤ C_E_star'`, and decreasing `κ_star' ≤ κ_star`. -/
theorem mono_gen
    (h : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ)
    {g' : ℕ} {Ctow' C_E_star' κ_star' : ℝ}
    (hgg' : g ≤ g') (hCtow : Ctow ≤ Ctow') (hCE : C_E_star ≤ C_E_star')
    (hκ : κ_star' ≤ κ_star) :
    IsTowerLinkTW2 N T g' μ Ctow' C_E_star' κ_star' Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ where
  ψ_comp := h.ψ_comp
  H_fact := h.H_fact
  H_zero := h.H_zero
  H_mapsTo := h.H_mapsTo.mono_right fun _ hz j =>
    lt_of_lt_of_le (hz j) (towerImgRadius_mono N hgg')
  E_poly := h.E_poly
  E_inv_poly := h.E_inv_poly
  E_leftInv := h.E_leftInv
  E_rightInv := h.E_rightInv
  E_zero := h.E_zero
  E_head := h.E_head
  E_tail := h.E_tail
  E_norm := h.E_norm.trans
    (mul_le_mul_of_nonneg_right hCE (Real.rpow_nonneg h.γ_mem.1.le _))
  γ_mem := h.γ_mem
  κ_mem := ⟨hκ.trans h.κ_mem.1, h.κ_mem.2⟩
  Θ_L_poly := h.Θ_L_poly
  Θ_L_inv_poly := h.Θ_L_inv_poly
  Θ_L_leftInv := h.Θ_L_leftInv
  Θ_L_rightInv := h.Θ_L_rightInv
  Θ_R_poly := h.Θ_R_poly
  Θ_R_inv_poly := h.Θ_R_inv_poly
  Θ_R_leftInv := h.Θ_R_leftInv
  Θ_R_rightInv := h.Θ_R_rightInv
  Θ_L_upper := h.Θ_L_upper
  Θ_R_upper := h.Θ_R_upper
  Θ_L_trans := h.Θ_L_trans
  Θ_R_trans := h.Θ_R_trans
  Θ_L_norm :=
    (CTnorm_mono_set (closedPolydiscR_mono (towerSg_anti N hgg'))
      (isCompact_closedPolydiscR _) (h.Θ_L_poly.sub IsHolPolyMap.id).differentiable).trans
      (h.Θ_L_norm.trans (mul_le_mul_of_nonneg_right hCtow (sq_nonneg γ)))
  Θ_L_inv_norm :=
    (CTnorm_mono_set (closedPolydiscR_mono (towerSg_anti N hgg'))
      (isCompact_closedPolydiscR _) (h.Θ_L_inv_poly.sub IsHolPolyMap.id).differentiable).trans
      (h.Θ_L_inv_norm.trans (mul_le_mul_of_nonneg_right hCtow (sq_nonneg γ)))
  Θ_R_norm :=
    (CTnorm_mono_set (closedPolydiscR_mono (towerSg_anti N hgg'))
      (isCompact_closedPolydiscR _) (h.Θ_R_poly.sub IsHolPolyMap.id).differentiable).trans
      (h.Θ_R_norm.trans (mul_le_mul_of_nonneg_right hCtow (pow_nonneg h.γ_mem.1.le 3)))
  Θ_R_inv_norm :=
    (CTnorm_mono_set (closedPolydiscR_mono (towerSg_anti N hgg'))
      (isCompact_closedPolydiscR _) (h.Θ_R_inv_poly.sub IsHolPolyMap.id).differentiable).trans
      (h.Θ_R_inv_norm.trans (mul_le_mul_of_nonneg_right hCtow (pow_nonneg h.γ_mem.1.le 3)))

end IsTowerLinkTW2

/-- Clause `(TW3)` of Definition 32.1 on `P_R` for a single link at dimension `μ` and rank `p_μ`:
`r^(μ+1)_i = (γ_μ κ_μ)^{-1/λ_i} r^(μ)_i ∘ H_μ` on `P_R` for `i ∈ {1, p_μ + 2, …, μ}`, and
`Π_{μ+1} = Π_μ γ_μ κ_μ`. -/
structure IsTowerLinkTW3 {n : ℕ} (R : ℝ) (p_μ μ : ℕ) (Λ_μ : _root_.List ℝ)
    (r_curr r_next : Fin n → Cn n → ℝ) (Pi_curr Pi_next : ℝ)
    (H : Cn n → Cn n) (γ κ : ℝ) : Prop where
  /-- Function rescaling on `P_R` for `0`-based `i.val = 0` or `p_μ + 1 ≤ i.val < μ`. -/
  rSys_eq : ∀ i : Fin n, (i.val = 0 ∨ (p_μ + 1 ≤ i.val ∧ i.val < μ)) →
    ∀ z ∈ polydiscR n R,
      r_next i z = Real.rpow (γ * κ) (-(listRecip n Λ_μ i)) * r_curr i (H z)
  /-- Record recurrence `Π_{μ+1} = Π_μ γ_μ κ_μ`. -/
  Pi_eq : Pi_next = Pi_curr * γ * κ

namespace IsTowerLinkTW3

variable {n : ℕ} {R : ℝ} {p_μ μ : ℕ} {Λ_μ : _root_.List ℝ}
  {r_curr r_next : Fin n → Cn n → ℝ} {Pi_curr Pi_next : ℝ}
  {H : Cn n → Cn n} {γ κ : ℝ}

theorem rSys_eq_getElem
    (h : IsTowerLinkTW3 R p_μ μ Λ_μ r_curr r_next Pi_curr Pi_next H γ κ)
    {i : Fin n} (hi : i.val = 0 ∨ (p_μ + 1 ≤ i.val ∧ i.val < μ))
    (hi_len : i.val < Λ_μ.length) {z : Cn n} (hz : z ∈ polydiscR n R) :
    r_next i z = Real.rpow (γ * κ) (-(1 / (Λ_μ[i.val]'hi_len))) * r_curr i (H z) := by
  rw [h.rSys_eq i hi z hz, listRecip_of_lt Λ_μ hi_len, one_div]

theorem restrict
    (h : IsTowerLinkTW3 R p_μ μ Λ_μ r_curr r_next Pi_curr Pi_next H γ κ)
    {R' : ℝ} (hR : R' ≤ R) :
    IsTowerLinkTW3 R' p_μ μ Λ_μ r_curr r_next Pi_curr Pi_next H γ κ where
  rSys_eq := fun i hi z hz => h.rSys_eq i hi z (fun j => lt_of_lt_of_le (hz j) hR)
  Pi_eq := h.Pi_eq

/-- Renormalization pullback of `(TW3)` (`c87:aux:W7b-retained-link` Step 19): if `Θ_next` maps
`P_{R'}` into `P_R` and `Θ_curr ∘ H_tilde = H ∘ Θ_next`, then `(TW3)` persists on `P_{R'}` for
`r_curr · ∘ Θ_curr` and `r_next · ∘ Θ_next` with `H_tilde` and unchanged records. -/
theorem pullback
    (h : IsTowerLinkTW3 R p_μ μ Λ_μ r_curr r_next Pi_curr Pi_next H γ κ)
    {R' : ℝ} {Θ_curr Θ_next H_tilde : Cn n → Cn n}
    (hMaps : Set.MapsTo Θ_next (polydiscR n R') (polydiscR n R))
    (hConj : ∀ z ∈ polydiscR n R', Θ_curr (H_tilde z) = H (Θ_next z)) :
    IsTowerLinkTW3 R' p_μ μ Λ_μ
      (fun i => r_curr i ∘ Θ_curr) (fun i => r_next i ∘ Θ_next)
      Pi_curr Pi_next H_tilde γ κ where
  rSys_eq := fun i hi z hz => by
    simp only [Function.comp_apply]
    rw [h.rSys_eq i hi (Θ_next z) (hMaps hz), hConj z hz]
  Pi_eq := h.Pi_eq

end IsTowerLinkTW3

/-- Clause `(TW4)` of Definition 32.1 for a single link at dimension `μ`:
`Λ_μ^next = Λ_μ ++ [λ'] ∈ Γ(T)` with `λ_{μ+1} < λ' ≤ T` and `γ_μ = δ(Λ_μ^next)^{T^{n-1}}`. -/
structure IsTowerLinkTW4 {n : ℕ} (S : StandingData n) (Λ_μ : _root_.List ℝ)
    (lam_next_sys lam_prime γ : ℝ) : Prop where
  /-- `Λ_μ^next := (Λ_μ, λ') ∈ Γ(T)`. -/
  mem_GammaT : Λ_μ ++ [lam_prime] ∈ GammaT n S.q S.T
  /-- Strict step `λ_{μ+1} < λ'`. -/
  lam_lt : lam_next_sys < lam_prime
  /-- Upper bound `λ' ≤ T`. -/
  lam_le_T : lam_prime ≤ (S.T : ℝ)
  /-- Scale formula `γ_μ = δ(Λ_μ^next)^{T^{n-1}}`. -/
  γ_eq : γ = (S.delta (Λ_μ ++ [lam_prime])) ^ (S.T ^ (n - 1))

namespace IsTowerLinkTW4

variable {n : ℕ} {S : StandingData n} {Λ_μ : _root_.List ℝ} {lam_next_sys lam_prime γ : ℝ}

private theorem append_lt_append_head (l t₁ t₂ : _root_.List ℝ) {a b : ℝ} (hab : a < b) :
    l ++ (a :: t₁) < l ++ (b :: t₂) := by
  rw [Catlin.Cited.listLex_iff]
  refine Or.inr ⟨l.length, by simp, by simp, fun i hi => ?_, ?_⟩
  · rw [_root_.List.getElem_append_left hi, _root_.List.getElem_append_left hi]
  · simp [_root_.List.getElem_append_right le_rfl]
    exact hab

theorem γ_pos (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ) : 0 < γ := by
  rw [h.γ_eq]
  exact pow_pos (S.delta_pos _) _

theorem γ_lt_one (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ) : γ < 1 := by
  rw [h.γ_eq]
  have hexp : S.T ^ (n - 1) ≠ 0 := Nat.ne_of_gt (Nat.one_le_pow _ _ S.one_le_T)
  exact pow_lt_one₀ (S.delta_pos _).le (S.delta_lt_one _) hexp

theorem γ_mem_Ioo (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ) :
    γ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.γ_pos, h.γ_lt_one⟩

theorem γ_le_delta (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ) :
    γ ≤ S.delta (Λ_μ ++ [lam_prime]) := by
  rw [h.γ_eq]
  calc (S.delta (Λ_μ ++ [lam_prime])) ^ (S.T ^ (n - 1))
      ≤ (S.delta (Λ_μ ++ [lam_prime])) ^ 1 :=
        pow_le_pow_of_le_one (S.delta_pos _).le (S.delta_lt_one _).le
          (Nat.one_le_pow _ _ S.one_le_T)
    _ = S.delta (Λ_μ ++ [lam_prime]) := pow_one _

/-- `γ_μ ≤ δ₀` (`c87:aux:W7b-tower-domains` (a) Step 1). -/
theorem γ_le_δ₀ (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ) :
    γ ≤ S.δ₀ :=
  h.γ_le_delta.trans (deltaScale_le_self S.one_le_T S.δ₀_pos.le S.δ₀_lt_one.le _)

/-- Lexicographic consequence `Λ_μ^next ≤ Λ_μ^+` of `(TW4)`. -/
theorem le_seqPlus (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ) :
    Λ_μ ++ [lam_prime] ≤ seqPlus S.T Λ_μ := by
  rcases eq_or_lt_of_le h.lam_le_T with heq | hlt
  · exact le_of_eq (by simp [seqPlus, heq])
  · exact le_of_lt (append_lt_append_head Λ_μ [] [] hlt)

/-- Lexicographic inequality `(Λ_μ, λ_{μ+1}) < Λ_μ^next`. -/
theorem append_lt (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ) :
    Λ_μ ++ [lam_next_sys] < Λ_μ ++ [lam_prime] :=
  append_lt_append_head Λ_μ [] [] h.lam_lt

/-- Lexicographic consequence `Λ_d^+ < Λ_μ^next` of `(TW4)` for any sequence `Λ_d` extending
`Λ_μ ++ [lam_next_sys]` (`c87:aux:W7b-fresh-link`, `c87:thm:7.4` Step 5). -/
theorem seqPlus_lt_of_prefix (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ)
    {Λ_d : _root_.List ℝ} (hpre : Λ_μ ++ [lam_next_sys] <+: Λ_d) :
    seqPlus S.T Λ_d < Λ_μ ++ [lam_prime] := by
  rcases hpre with ⟨tail, rfl⟩
  have heq : (Λ_μ ++ [lam_next_sys] ++ tail) ++ [(S.T : ℝ)] =
      Λ_μ ++ (lam_next_sys :: (tail ++ [(S.T : ℝ)])) := by
    simp [_root_.List.append_assoc]
  unfold seqPlus
  rw [heq]
  exact append_lt_append_head Λ_μ (tail ++ [(S.T : ℝ)]) [] h.lam_lt

/-- Scale inequality `δ(Λ) ≤ γ_μ^{T^{n+1}}` whenever `Λ < Λ_μ^next`
(`c87:aux:W7b-tower-link-consequences` Step 1). -/
theorem delta_le_pow_γ_of_lt (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ)
    {Λ : _root_.List ℝ} (hlt : Λ < Λ_μ ++ [lam_prime]) :
    S.delta Λ ≤ γ ^ (S.T ^ (n + 1)) := by
  have hpow := deltaScale_le_pow_of_lt S.one_le_T S.δ₀_pos.le S.δ₀_lt_one.le h.mem_GammaT hlt
  have hexp : deltaExpBase S.T n = S.T ^ (n - 1) * S.T ^ (n + 1) := by
    unfold deltaExpBase
    rw [← pow_add]
    congr 1
    have := S.two_le_n
    omega
  change deltaScale n S.q S.T S.δ₀ Λ ≤ γ ^ (S.T ^ (n + 1))
  rw [h.γ_eq]
  change deltaScale n S.q S.T S.δ₀ Λ ≤
    (deltaScale n S.q S.T S.δ₀ (Λ_μ ++ [lam_prime]) ^ (S.T ^ (n - 1))) ^ (S.T ^ (n + 1))
  rw [← pow_mul, ← hexp]
  exact hpow

/-- Scale inequality `γ_μ^{T^{-(n-1)}} ≤ δ(Λ_μ^+)` when `Λ_μ ∈ Γ'(T)`
(`c87:aux:W7b-tower-link-consequences` Step 2). -/
theorem rpow_γ_le_delta_seqPlus (h : IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ)
    (hΛ_μ : Λ_μ ∈ GammaPrime n S.q S.T) :
    Real.rpow γ (((S.T : ℝ) ^ (n - 1))⁻¹) ≤ S.delta (seqPlus S.T Λ_μ) := by
  have hroot : Real.rpow γ (((S.T : ℝ) ^ (n - 1))⁻¹) = S.delta (Λ_μ ++ [lam_prime]) := by
    change γ ^ (((S.T : ℝ) ^ (n - 1))⁻¹) = S.delta (Λ_μ ++ [lam_prime])
    rw [h.γ_eq, ← Real.rpow_natCast (S.delta (Λ_μ ++ [lam_prime])) (S.T ^ (n - 1)),
      ← Real.rpow_mul (S.delta_pos _).le]
    have hT : (0 : ℝ) < (S.T : ℝ) := Nat.cast_pos.mpr S.one_le_T
    have hne : ((S.T : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero (n - 1) hT.ne'
    rw [Nat.cast_pow, mul_inv_cancel₀ hne, Real.rpow_one]
  rw [hroot]
  rcases eq_or_lt_of_le h.le_seqPlus with heq | hlt
  · rw [heq]
  · exact (deltaScale_lt_of_lt S.two_le_T S.one_le_n S.δ₀_pos S.δ₀_lt_one
      (seqPlus_mem_GammaT hΛ_μ) hlt).le

end IsTowerLinkTW4

/-! ### 4. Bridge from `thm73Setting` to `(TW2)`–`(TW4)` (`c87:aux:W7b-fresh-link` core) -/

/-- Any `st : thm73Setting` satisfying the `(E1)` norm bound `‖E‖_{C^T(P̄_4)} ≤ C_E^* γ^{1/T}` and
`κ_* ≤ κ` immediately satisfies `(TW2)` (at every generation `g` with `0 ≤ Ctow`), `(TW3)`, and
`(TW4)` with `H = E` and `Θ_L = Θ_R = id`. -/
theorem thm73Setting.toTowerLink {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    {R₀ R : ℝ} {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys)
    (N g : ℕ) {Ctow C_E_star κ_star : ℝ}
    (hCtow : 0 ≤ Ctow)
    (hE_norm : CTnorm S.T (closedPolydiscR n 4) st.E ≤ C_E_star * Real.rpow st.γ (1 / (S.T : ℝ)))
    (hκ_ge : κ_star ≤ st.κ) :
    IsTowerLinkTW2 N S.T g v Ctow C_E_star κ_star sys.Λ
      sys.ψ st.ψNext st.E st.E st.EInv _root_.id _root_.id _root_.id _root_.id st.γ st.κ ∧
    IsTowerLinkTW3 R p v sys.Λ sys.rSys st.rHat sys.κ st.PiNext st.E st.γ st.κ ∧
    IsTowerLinkTW4 S sys.Λ st.lam_next st.lam_succ st.γ := by
  have hid_sub : (_root_.id - _root_.id : Cn n → Cn n) = 0 := sub_self _root_.id
  refine ⟨?_, ?_, ?_⟩
  · refine
      { ψ_comp := rfl
        H_fact := rfl
        H_zero := st.E_zero
        H_mapsTo := fun z hz j => by
          have h12 := st.E_mapsTo_closedPolydiscR_two.2.2
            (st.E_mapsTo_closedPolydiscR_two.2.1 (st.E_mapsTo_closedPolydiscR_two.1 hz)) j
          exact lt_of_lt_of_le h12 (half_le_towerImgRadius N g)
        E_poly := st.isPolyAutomorphism_E.isHolPolyMap
        E_inv_poly := st.isPolyAutomorphism_EInv.isHolPolyMap
        E_leftInv := st.leftInverse_EInv
        E_rightInv := st.rightInverse_EInv
        E_zero := st.E_zero
        E_head := fun j hj z => by
          have hj_len : j.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hj
          rw [st.E_apply_lt hj z, st.tildeWeight_of_lt hj, listRecip_of_lt sys.Λ hj_len, one_div]
        E_tail := fun j hj => (st.E_apply_ge hj).2
        E_norm := hE_norm
        γ_mem := ⟨st.γ_pos, st.γ_lt_one⟩
        κ_mem := ⟨hκ_ge, st.κ_lt_one.le⟩
        Θ_L_poly := IsHolPolyMap.id
        Θ_L_inv_poly := IsHolPolyMap.id
        Θ_L_leftInv := fun _ => rfl
        Θ_L_rightInv := fun _ => rfl
        Θ_R_poly := IsHolPolyMap.id
        Θ_R_inv_poly := IsHolPolyMap.id
        Θ_R_leftInv := fun _ => rfl
        Θ_R_rightInv := fun _ => rfl
        Θ_L_upper := IsUpperTriangularMap.id
        Θ_R_upper := IsUpperTriangularMap.id
        Θ_L_trans := IsTailTranslationFrom.id v
        Θ_R_trans := IsTailTranslationFrom.id (v + 1)
        Θ_L_norm := by rw [hid_sub, CTnorm_zero]; exact mul_nonneg hCtow (sq_nonneg _)
        Θ_L_inv_norm := by rw [hid_sub, CTnorm_zero]; exact mul_nonneg hCtow (sq_nonneg _)
        Θ_R_norm := by
          rw [hid_sub, CTnorm_zero]
          exact mul_nonneg hCtow (pow_nonneg st.γ_pos.le 3)
        Θ_R_inv_norm := by
          rw [hid_sub, CTnorm_zero]
          exact mul_nonneg hCtow (pow_nonneg st.γ_pos.le 3) }
  · refine
      { rSys_eq := fun i hi z _ => by
          have hiv : i.val < v := by
            rcases hi with hi0 | ⟨_, hlt⟩
            · have := st.one_le_v; omega
            · exact hlt
          have hi_len : i.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hiv
          rw [st.rHat_eq_comp_E hiv z, st.tildeWeight_of_lt hiv, listRecip_of_lt sys.Λ hi_len,
            one_div]
        Pi_eq := rfl }
  · exact
      { mem_GammaT := st.hΛ_prime_mem
        lam_lt := st.hlam_lt_succ
        lam_le_T := st.hlam_succ_le_T
        γ_eq := rfl }

/-! ### 5. Primary definition node `Catlin.C87.W7b.Tower` (`c87:aux:W7b-tower`) -/

private theorem word_length_eq_sum_countIdx {n : ℕ} (w : C84.Word n) :
    w.length = ∑ k : Fin n, C84.Word.countIdx w k := by
  induction w with
  | nil => simp [C84.Word.countIdx]
  | cons a tail ih =>
    have hcons : ∀ k : Fin n,
        C84.Word.countIdx (a :: tail) k =
          (if a.1 = k then 1 else 0) + C84.Word.countIdx tail k := by
      intro k
      unfold C84.Word.countIdx
      by_cases h : a.1 = k
      · simp [h, Nat.add_comm]
      · simp [h]
    simp_rw [hcons]
    rw [Finset.sum_add_distrib, _root_.List.length_cons, ih]
    simp [Nat.add_comm]

/-- In any `ApproxBoundarySystemOnR`, every auxiliary weight `Λ[k]` (`p + 1 ≤ k.val < v`, i.e.,
`p + 2 ≤ k ≤ v` in 1-based indexing) satisfies `3 ≤ Λ[k]`. -/
theorem three_le_lam_of_aux {n : ℕ} {R : ℝ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (sys : ApproxBoundarySystemOnR R S B p v) {k : Fin n} (hk1 : p + 1 ≤ k.val)
    (hkv : k.val < v) :
    3 ≤ sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hkv) := by
  have hlen_w : 3 ≤ (sys.w k).length := sys.cl_xi_len k hk1 hkv
  have hrange := (sys.cl_xi_alpha k hk1 hkv).2
  have hsum_eq := (sys.cl_xi_gamma k hk1 hkv).2
  have hout_zero : ∀ μ : Fin n, ¬ (p + 1 ≤ μ.val ∧ μ ≤ k) → (sys.w k).countIdx μ = 0 := by
    intro μ hnot
    unfold C84.Word.countIdx
    rw [_root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
    intro x hx heq
    have hbeq : x.1 = μ := of_decide_eq_true heq
    have hxr := hrange x hx
    rw [hbeq] at hxr
    exact hnot ⟨hxr.1, Fin.mk_le_mk.mpr hxr.2⟩
  have hlen_sum : ((sys.w k).length : ℝ) =
      ∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then ((sys.w k).countIdx μ : ℝ) else 0 := by
    rw [word_length_eq_sum_countIdx (sys.w k), Nat.cast_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs with hμ
    · rfl
    · simp [hout_zero μ hμ]
  have hk_len : k.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hkv
  have hlamk_pos : 0 < sys.Λ[k.val]'hk_len :=
    entry_pos_of_mem_GammaPrime sys.cl_i_mem k.val hk_len
  have hdiv_le : ((sys.w k).length : ℝ) / (sys.Λ[k.val]'hk_len) ≤ 1 := by
    rw [hlen_sum, Finset.sum_div, ← hsum_eq]
    refine Finset.sum_le_sum fun μ _ => ?_
    split_ifs with hμ
    · have hμ_len : μ.val < sys.Λ.length :=
        Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hμ.2) hk_len
      have hget : sys.Λ.getD μ.val 0 = sys.Λ[μ.val]'hμ_len := by simp [hμ_len]
      rw [hget]
      have hμ_pos : 0 < sys.Λ[μ.val]'hμ_len :=
        entry_pos_of_mem_GammaPrime sys.cl_i_mem μ.val hμ_len
      have hmono : sys.Λ[μ.val]'hμ_len ≤ sys.Λ[k.val]'hk_len :=
        mono_of_mem_GammaPrime sys.cl_i_mem hμ_len hk_len (Fin.le_iff_val_le_val.mp hμ.2)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hμ_pos hmono
    · simp
  have h3 : (3 : ℝ) ≤ ((sys.w k).length : ℝ) := by exact_mod_cast hlen_w
  have hle : ((sys.w k).length : ℝ) ≤ sys.Λ[k.val]'hk_len :=
    (div_le_one hlamk_pos).mp hdiv_le
  linarith

/-- [c87:aux:W7b-tower] A boundary-system tower `𝓣 = (ℬ_1, …, ℬ_d)` (`d = n - q + 1`) of
generation `g` (`0 ≤ g ≤ N_Γ`) at `z₀' = S.z₀'` with multitype `Λ_d ∈ Γ'(T)` and Stage-4
constants `(P, Ctow, C_E_star, κ_star)` (Catlin 1987, §8, Definition 32.1). -/
structure Tower {n : ℕ} (S : StandingData n) (g : ℕ) (P : ConstPackage)
    (Ctow C_E_star κ_star : ℝ) (Λ_d : _root_.List ℝ) where
  /-- Generation bound `0 ≤ g ≤ N_Γ` (`N_Γ = |Γ'(T)|`). -/
  hg : g ≤ NGamma n S.q S.T
  /-- Nonnegativity of `C_tow(g)`. -/
  hCtow_nonneg : 0 ≤ Ctow
  /-- Positivity of `C_E^*`. -/
  hCE_pos : 0 < C_E_star
  /-- Lower bound `κ_* ∈ (0, 1]`. -/
  hκ_star : κ_star ∈ Set.Ioc (0 : ℝ) 1
  /-- Top multitype `Λ_d ∈ Γ'(T)`. -/
  hΛ_d_mem : Λ_d ∈ GammaPrime n S.q S.T
  /-- Top multitype has length `d = n - q + 1`. -/
  hΛ_d_len : Λ_d.length = n - S.q + 1
  /-- `(TW1)` Ranks `p_μ` (`0`-based `idx : Fin (n - S.q + 1)`, dimension `μ = idx.val + 1`). -/
  rank : Fin (n - S.q + 1) → ℕ
  /-- `(TW1)` Tracked approximate boundary systems `ℬ_1, …, ℬ_d` at `S.z₀'` on `P_{R_g}` with
  package `P`. -/
  sys : ∀ idx : Fin (n - S.q + 1),
    Tracked (towerRg (NGamma n S.q S.T) g) S P (rank idx) (idx.val + 1)
  /-- `(TW1)` Prefix multitype condition `Λ_μ = Λ_d.take μ` for every `1 ≤ μ ≤ d`. -/
  tw1_multitype : ∀ idx : Fin (n - S.q + 1), (sys idx).Λ = Λ_d.take (idx.val + 1)
  /-- `(TW2)` Transition maps `H_μ : ℂⁿ → ℂⁿ` (`1 ≤ μ ≤ d - 1`, `0`-based `idx : Fin (n - S.q)`). -/
  H : Fin (n - S.q) → Cn n → Cn n
  /-- `(TW2)(a)` Core polynomial automorphisms `E_μ : ℂⁿ → ℂⁿ`. -/
  E : Fin (n - S.q) → Cn n → Cn n
  /-- `(TW2)(a)` Polynomial inverses `E_μ⁻¹ : ℂⁿ → ℂⁿ`. -/
  E_inv : Fin (n - S.q) → Cn n → Cn n
  /-- `(TW2)(b)` Left upper-triangular polynomial automorphisms `Θ_L^(μ)`. -/
  Θ_L : Fin (n - S.q) → Cn n → Cn n
  /-- `(TW2)(b)` Polynomial inverses `(Θ_L^(μ))⁻¹`. -/
  Θ_L_inv : Fin (n - S.q) → Cn n → Cn n
  /-- `(TW2)(b)` Right upper-triangular polynomial automorphisms `Θ_R^(μ+1)`. -/
  Θ_R : Fin (n - S.q) → Cn n → Cn n
  /-- `(TW2)(b)` Polynomial inverses `(Θ_R^(μ+1))⁻¹`. -/
  Θ_R_inv : Fin (n - S.q) → Cn n → Cn n
  /-- `(TW2)(a)` Scale parameters `γ_μ ∈ (0, 1)`. -/
  γ : Fin (n - S.q) → ℝ
  /-- `(TW2)(a)` Dilation factors `κ_μ ∈ [κ_*, 1]`. -/
  κ : Fin (n - S.q) → ℝ
  /-- `(TW4)` Next candidate weights `λ'_μ` forming `Λ_μ^next = (λ_1, …, λ_μ, λ'_μ)`. -/
  lam_prime : Fin (n - S.q) → ℝ
  /-- `(TW2)` Two-sided factored transition condition at generation `g` for each link
  `1 ≤ μ ≤ d - 1`. -/
  tw2 : ∀ idx : Fin (n - S.q),
    IsTowerLinkTW2 (NGamma n S.q S.T) S.T g (idx.val + 1) Ctow C_E_star κ_star
      (Λ_d.take (idx.val + 1))
      (sys idx.castSucc).ψ (sys idx.succ).ψ
      (H idx) (E idx) (E_inv idx)
      (Θ_L idx) (Θ_L_inv idx) (Θ_R idx) (Θ_R_inv idx)
      (γ idx) (κ idx)
  /-- `(TW3)` Function rescaling and record relation on `P_{R_g}` for each link `1 ≤ μ ≤ d - 1`. -/
  tw3 : ∀ idx : Fin (n - S.q),
    IsTowerLinkTW3 (towerRg (NGamma n S.q S.T) g) (rank idx.castSucc) (idx.val + 1)
      (Λ_d.take (idx.val + 1))
      (sys idx.castSucc).rSys (sys idx.succ).rSys
      (sys idx.castSucc).Pi (sys idx.succ).Pi
      (H idx) (γ idx) (κ idx)
  /-- `(TW4)` Multitype and scale link condition for each link `1 ≤ μ ≤ d - 1`. -/
  tw4 : ∀ idx : Fin (n - S.q),
    IsTowerLinkTW4 S (Λ_d.take (idx.val + 1))
      (Λ_d[idx.val + 1]'(by rw [hΛ_d_len]; omega))
      (lam_prime idx) (γ idx)

/-! ### 6. Derived API for `Tower` -/

namespace Tower

variable {n : ℕ} {S : StandingData n} {g : ℕ} {P : ConstPackage}
  {Ctow C_E_star κ_star : ℝ} {Λ_d : _root_.List ℝ}

/-- Polydisc radius `R_g = 2 - g / (N_Γ + 1)` of `𝓣`. -/
noncomputable def Rg (_ : Tower S g P Ctow C_E_star κ_star Λ_d) : ℝ :=
  towerRg (NGamma n S.q S.T) g

/-- Norm polydisc radius `S_g = 4 - g / (N_Γ + 1)` of `𝓣`. -/
noncomputable def Sg (_ : Tower S g P Ctow C_E_star κ_star Λ_d) : ℝ :=
  towerSg (NGamma n S.q S.T) g

/-- Transition image radius `1 / 2 + g / (2 N_Γ + 2)` of `𝓣`. -/
noncomputable def imgRadius (_ : Tower S g P Ctow C_E_star κ_star Λ_d) : ℝ :=
  towerImgRadius (NGamma n S.q S.T) g

theorem Rg_mem_Ioc (T : Tower S g P Ctow C_E_star κ_star Λ_d) :
    T.Rg ∈ Set.Ioc (1 : ℝ) 2 :=
  towerRg_mem_Ioc T.hg

theorem Sg_mem_Ioc (T : Tower S g P Ctow C_E_star κ_star Λ_d) :
    T.Sg ∈ Set.Ioc (3 : ℝ) 4 :=
  towerSg_mem_Ioc T.hg

theorem Λ_d_mem_GammaPrimeLen (T : Tower S g P Ctow C_E_star κ_star Λ_d) :
    Λ_d ∈ GammaPrimeLen n S.q S.T (n - S.q + 1) :=
  ⟨T.hΛ_d_mem, T.hΛ_d_len⟩

/-- Initial level index `0 : Fin (n - q + 1)` (`μ = 1`). -/
def initIdx : Fin (n - S.q + 1) :=
  ⟨0, Nat.succ_pos _⟩

/-- Top level index `n - q : Fin (n - q + 1)` (`μ = d = n - q + 1`). -/
def topIdx : Fin (n - S.q + 1) :=
  ⟨n - S.q, Nat.lt_succ_self _⟩

/-- Rank `p_1` of the initial system `ℬ_1`. -/
def initRank (T : Tower S g P Ctow C_E_star κ_star Λ_d) : ℕ :=
  T.rank initIdx

/-- Rank `p_d` of the top system `ℬ_d` (`c87:thm:8.2`, `c87:aux:W8-supply`). -/
def topRank (T : Tower S g P Ctow C_E_star κ_star Λ_d) : ℕ :=
  T.rank topIdx

/-- Initial tracked system `ℬ_1` (dimension `1`) on `P_{R_g}`. -/
def initSys (T : Tower S g P Ctow C_E_star κ_star Λ_d) :
    Tracked (towerRg (NGamma n S.q S.T) g) S P T.initRank 1 :=
  T.sys initIdx

/-- Top tracked system `ℬ_d` (dimension `d = n - q + 1`) on `P_{R_g}`. -/
def topSys (T : Tower S g P Ctow C_E_star κ_star Λ_d) :
    Tracked (towerRg (NGamma n S.q S.T) g) S P T.topRank (n - S.q + 1) :=
  T.sys topIdx

@[simp] theorem initRank_eq_zero (T : Tower S g P Ctow C_E_star κ_star Λ_d) :
    T.initRank = 0 := by
  have hpv := T.initSys.hpv
  omega

@[simp] theorem topSys_Λ (T : Tower S g P Ctow C_E_star κ_star Λ_d) :
    T.topSys.Λ = Λ_d := by
  change (T.sys topIdx).Λ = Λ_d
  rw [T.tw1_multitype topIdx]
  exact _root_.List.take_of_length_le (by rw [T.hΛ_d_len]; rfl)

/-- Top approximate boundary system `ℬ_d` restricted to the unit polydisc `𝔻ⁿ`
(`c87:thm:7.4`, `c87:aux:W8-supply`). -/
noncomputable def topApproxBoundarySystem (T : Tower S g P Ctow C_E_star κ_star Λ_d) :
    ApproxBoundarySystem S P.B T.topRank (n - S.q + 1) :=
  T.topSys.toApproxBoundarySystem

/-- Next candidate multitype `Λ_μ^next = (λ_1, …, λ_μ, λ'_μ)` for link `idx : Fin (n - q)`. -/
def Λ_next (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) : _root_.List ℝ :=
  Λ_d.take (idx.val + 1) ++ [T.lam_prime idx]

theorem Λ_next_mem_GammaT (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    T.Λ_next idx ∈ GammaT n S.q S.T :=
  (T.tw4 idx).mem_GammaT

theorem γ_pos (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    0 < T.γ idx :=
  (T.tw2 idx).γ_mem.1

theorem γ_lt_one (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    T.γ idx < 1 :=
  (T.tw2 idx).γ_mem.2

theorem γ_le_δ₀ (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    T.γ idx ≤ S.δ₀ :=
  (T.tw4 idx).γ_le_δ₀

theorem κ_ge_κ_star (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    κ_star ≤ T.κ idx :=
  (T.tw2 idx).κ_mem.1

theorem κ_pos (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    0 < T.κ idx :=
  lt_of_lt_of_le T.hκ_star.1 (T.κ_ge_κ_star idx)

theorem κ_le_one (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    T.κ idx ≤ 1 :=
  (T.tw2 idx).κ_mem.2

/-- Consequence `Λ_d^+ < Λ_μ^next` of `(TW4)` (Definition 32.1). -/
theorem seqPlus_Λ_d_lt_Λ_next (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    seqPlus S.T Λ_d < T.Λ_next idx := by
  refine (T.tw4 idx).seqPlus_lt_of_prefix ?_
  have hlt : idx.val + 1 < Λ_d.length := by rw [T.hΛ_d_len]; omega
  rw [_root_.List.take_append_getElem hlt]
  exact ⟨Λ_d.drop (idx.val + 1 + 1), _root_.List.take_append_drop (idx.val + 1 + 1) Λ_d⟩

/-- Consequence `Λ_μ^next ≤ Λ_μ^+` of `(TW4)` (Definition 32.1). -/
theorem Λ_next_le_seqPlus (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    T.Λ_next idx ≤ seqPlus S.T ((T.sys idx.castSucc).Λ) := by
  rw [T.tw1_multitype idx.castSucc, Fin.val_castSucc]
  exact (T.tw4 idx).le_seqPlus

/-- Consequence `Λ_{μ+1} < Λ_μ^next` of `(TW4)` (`c87:aux:W7b-tower-link-consequences`). -/
theorem Λ_succ_lt_Λ_next (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    (T.sys idx.succ).Λ < T.Λ_next idx := by
  have hlt : idx.val + 1 < Λ_d.length := by rw [T.hΛ_d_len]; omega
  have htake : (T.sys idx.succ).Λ =
      Λ_d.take (idx.val + 1) ++ [Λ_d[idx.val + 1]'hlt] := by
    rw [T.tw1_multitype idx.succ, Fin.val_succ]
    exact (_root_.List.take_append_getElem hlt).symm
  rw [htake]
  exact (T.tw4 idx).append_lt

/-- Scale link consequence `δ(Λ_d^+) ≤ γ_μ^{T^{n+1}}` (`c87:aux:W7b-tower-link-consequences`). -/
theorem delta_seqPlus_top_le_pow_γ (T : Tower S g P Ctow C_E_star κ_star Λ_d)
    (idx : Fin (n - S.q)) :
    S.delta (seqPlus S.T Λ_d) ≤ (T.γ idx) ^ (S.T ^ (n + 1)) :=
  (T.tw4 idx).delta_le_pow_γ_of_lt (T.seqPlus_Λ_d_lt_Λ_next idx)

/-- Scale link consequence `δ(Λ_{μ+1}) ≤ γ_μ^{T^{n+1}}` (`c87:aux:W7b-tower-link-consequences`). -/
theorem delta_succ_le_pow_γ (T : Tower S g P Ctow C_E_star κ_star Λ_d)
    (idx : Fin (n - S.q)) :
    S.delta ((T.sys idx.succ).Λ) ≤ (T.γ idx) ^ (S.T ^ (n + 1)) :=
  (T.tw4 idx).delta_le_pow_γ_of_lt (T.Λ_succ_lt_Λ_next idx)

/-- Scale link consequence `γ_μ^{T^{-(n-1)}} ≤ δ(Λ_μ^+)` (`c87:aux:W7b-tower-link-consequences`). -/
theorem rpow_γ_le_delta_seqPlus (T : Tower S g P Ctow C_E_star κ_star Λ_d)
    (idx : Fin (n - S.q)) :
    Real.rpow (T.γ idx) (((S.T : ℝ) ^ (n - 1))⁻¹) ≤
      S.delta (seqPlus S.T ((T.sys idx.castSucc).Λ)) := by
  have hmem : Λ_d.take (idx.val + 1) ∈ GammaPrime n S.q S.T := by
    have h1 := (T.sys idx.castSucc).cl_i_mem
    rwa [T.tw1_multitype idx.castSucc, Fin.val_castSucc] at h1
  rw [T.tw1_multitype idx.castSucc, Fin.val_castSucc]
  exact (T.tw4 idx).rpow_γ_le_delta_seqPlus hmem

/-- Lift pullback relation `z''_μ = H_μ(z''_{μ+1})`, i.e.,
`ψ_μ⁻¹(z') = H_μ(ψ_{μ+1}⁻¹(z'))` (`c87:aux:W7b-lift` Step 4). -/
theorem lift_step_eq (T : Tower S g P Ctow C_E_star κ_star Λ_d)
    (idx : Fin (n - S.q)) (z' : Cn n) :
    (T.sys idx.castSucc).ψInv z' = T.H idx ((T.sys idx.succ).ψInv z') := by
  calc (T.sys idx.castSucc).ψInv z'
      = (T.sys idx.castSucc).ψInv ((T.sys idx.succ).ψ ((T.sys idx.succ).ψInv z')) := by
          rw [(T.sys idx.succ).cl_ii_rightInv z']
    _ = (T.sys idx.castSucc).ψInv
          ((T.sys idx.castSucc).ψ (T.H idx ((T.sys idx.succ).ψInv z'))) := by
          rw [(T.tw2 idx).ψ_comp]; rfl
    _ = T.H idx ((T.sys idx.succ).ψInv z') :=
          (T.sys idx.castSucc).cl_ii_leftInv _

/-- Ranks are nondecreasing across links: `p_μ ≤ p_{μ+1}` (derived from clauses `(i)` and `(xi)` on
the shared prefix `Λ_μ`, used in `c87:aux:W7b-jet-triangular` Step 8). -/
theorem rank_mono (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    T.rank idx.castSucc ≤ T.rank idx.succ := by
  by_contra hnot
  have hlt : T.rank idx.succ < T.rank idx.castSucc := Nat.lt_of_not_ge hnot
  have hcs : idx.castSucc.val = idx.val := Fin.val_castSucc idx
  have hs : idx.succ.val = idx.val + 1 := Fin.val_succ idx
  have hp_lt_n : T.rank idx.succ + 1 < n := by
    have hpv := (T.sys idx.castSucc).hpv
    have hvn := (T.sys idx.castSucc).hvn
    omega
  let k : Fin n := ⟨T.rank idx.succ + 1, hp_lt_n⟩
  have hk_val : k.val = T.rank idx.succ + 1 := rfl
  have hk_lt_curr : k.val < idx.castSucc.val + 1 := by
    have hpv := (T.sys idx.castSucc).hpv
    omega
  have hk_lt_next : k.val < idx.succ.val + 1 := by omega
  have hge3 := three_le_lam_of_aux (T.sys idx.succ).toApproxBoundarySystemOnR le_rfl hk_lt_next
  have heq2 : (T.sys idx.castSucc).Λ[k.val]'(by
      rw [(T.sys idx.castSucc).cl_i_len]; exact hk_lt_curr) = 2 :=
    (T.sys idx.castSucc).cl_i_two k.val _ (by omega) (by omega)
  have hsame :
      (T.sys idx.succ).Λ[k.val]'(by rw [(T.sys idx.succ).cl_i_len]; exact hk_lt_next) =
        (T.sys idx.castSucc).Λ[k.val]'(by
          rw [(T.sys idx.castSucc).cl_i_len]; exact hk_lt_curr) := by
    have h1 : (T.sys idx.succ).Λ[k.val]'(by rw [(T.sys idx.succ).cl_i_len]; exact hk_lt_next) =
        Λ_d[k.val]'(by rw [T.hΛ_d_len]; omega) := by
      simp [T.tw1_multitype idx.succ]
    have h2 : (T.sys idx.castSucc).Λ[k.val]'(by
        rw [(T.sys idx.castSucc).cl_i_len]; exact hk_lt_curr) =
        Λ_d[k.val]'(by rw [T.hΛ_d_len]; omega) := by
      simp [T.tw1_multitype idx.castSucc]
    exact h1.trans h2.symm
  linarith

/-- Whenever `p_μ + 2 ≤ μ` (i.e., `ℬ_μ` already has at least one auxiliary function `r_i`), the
next system `ℬ_{μ+1}` has the exact same rank `p_{μ+1} = p_μ`
(`c87:aux:W7b-jet-triangular` Step 8). -/
theorem rank_eq_of_aux (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q))
    (haux : T.rank idx.castSucc + 2 ≤ idx.val + 1) :
    T.rank idx.succ = T.rank idx.castSucc := by
  apply le_antisymm _ (T.rank_mono idx)
  by_contra hnot
  have hlt : T.rank idx.castSucc < T.rank idx.succ := Nat.lt_of_not_ge hnot
  have hcs : idx.castSucc.val = idx.val := Fin.val_castSucc idx
  have hs : idx.succ.val = idx.val + 1 := Fin.val_succ idx
  let k0 : Fin n := ⟨T.rank idx.castSucc + 1, by
    have hvn := (T.sys idx.castSucc).hvn
    omega⟩
  have hk0_lt_curr : k0.val < idx.castSucc.val + 1 := by dsimp [k0]; omega
  have hk0_lt_next : k0.val < idx.succ.val + 1 := by dsimp [k0]; omega
  have hge3 := three_le_lam_of_aux (T.sys idx.castSucc).toApproxBoundarySystemOnR le_rfl hk0_lt_curr
  have heq2 : (T.sys idx.succ).Λ[k0.val]'(by
      rw [(T.sys idx.succ).cl_i_len]; exact hk0_lt_next) = 2 :=
    (T.sys idx.succ).cl_i_two k0.val _ (by dsimp [k0]; omega) (by dsimp [k0]; omega)
  have hsame :
      (T.sys idx.succ).Λ[k0.val]'(by rw [(T.sys idx.succ).cl_i_len]; exact hk0_lt_next) =
        (T.sys idx.castSucc).Λ[k0.val]'(by
          rw [(T.sys idx.castSucc).cl_i_len]; exact hk0_lt_curr) := by
    have h1 : (T.sys idx.succ).Λ[k0.val]'(by rw [(T.sys idx.succ).cl_i_len]; exact hk0_lt_next) =
        Λ_d[k0.val]'(by rw [T.hΛ_d_len]; dsimp [k0]; omega) := by
      simp [T.tw1_multitype idx.succ]
    have h2 : (T.sys idx.castSucc).Λ[k0.val]'(by
        rw [(T.sys idx.castSucc).cl_i_len]; exact hk0_lt_curr) =
        Λ_d[k0.val]'(by rw [T.hΛ_d_len]; dsimp [k0]; omega) := by
      simp [T.tw1_multitype idx.castSucc]
    exact h1.trans h2.symm
  linarith

/-- Rank step upper bound `p_{μ+1} ≤ p_μ + 1` across every link in a tower. -/
theorem rank_succ_le (T : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    T.rank idx.succ ≤ T.rank idx.castSucc + 1 := by
  by_cases haux : T.rank idx.castSucc + 2 ≤ idx.val + 1
  · rw [T.rank_eq_of_aux idx haux]
    omega
  · have hcs : idx.castSucc.val = idx.val := Fin.val_castSucc idx
    have hs : idx.succ.val = idx.val + 1 := Fin.val_succ idx
    have hp_curr : idx.val ≤ T.rank idx.castSucc := by omega
    have hp_next : T.rank idx.succ + 1 ≤ idx.succ.val + 1 := (T.sys idx.succ).hpv
    omega

/-- Monotonicity / weakening of a tower in generation `g ≤ g' ≤ N_Γ` and Stage-4 constants
(`P.Dominates P'`, `Ctow ≤ Ctow'`, `C_E_star ≤ C_E_star'`, `κ_star' ∈ (0, κ_star]`). -/
noncomputable def mono_gen (T : Tower S g P Ctow C_E_star κ_star Λ_d)
    {g' : ℕ} {P' : ConstPackage} {Ctow' C_E_star' κ_star' : ℝ}
    (hgg' : g ≤ g') (hg' : g' ≤ NGamma n S.q S.T)
    (hdom : P.Dominates P') (hCtow : Ctow ≤ Ctow') (hCE : C_E_star ≤ C_E_star')
    (hκ_pos : 0 < κ_star') (hκ_le : κ_star' ≤ κ_star) :
    Tower S g' P' Ctow' C_E_star' κ_star' Λ_d where
  hg := hg'
  hCtow_nonneg := T.hCtow_nonneg.trans hCtow
  hCE_pos := lt_of_lt_of_le T.hCE_pos hCE
  hκ_star := ⟨hκ_pos, hκ_le.trans T.hκ_star.2⟩
  hΛ_d_mem := T.hΛ_d_mem
  hΛ_d_len := T.hΛ_d_len
  rank := T.rank
  sys := fun idx =>
    ((T.sys idx).restrict (one_lt_towerRg hg').le
      (towerRg_anti (NGamma n S.q S.T) hgg')).mono_package hdom
  tw1_multitype := fun idx => T.tw1_multitype idx
  H := T.H
  E := T.E
  E_inv := T.E_inv
  Θ_L := T.Θ_L
  Θ_L_inv := T.Θ_L_inv
  Θ_R := T.Θ_R
  Θ_R_inv := T.Θ_R_inv
  γ := T.γ
  κ := T.κ
  lam_prime := T.lam_prime
  tw2 := fun idx => (T.tw2 idx).mono_gen hgg' hCtow hCE hκ_le
  tw3 := fun idx => (T.tw3 idx).restrict (towerRg_anti (NGamma n S.q S.T) hgg')
  tw4 := T.tw4

end Tower

end Catlin.C87.W7b
