import Catlin.C87.W7bb.Thm73Setting
import Catlin.C87.W7ba.Denominator
import Catlin.Cited.FaaDiBruno
import Catlin.Cited.Pullback

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem q5_wirt_zero_fn {n : ℕ} (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (0 : Cn n → ℂ) z = 0 := by
  have heq : (0 : Cn n → ℂ) = fun y => (0 : ℂ) * (fun _ : Cn n => (1 : ℂ)) y := by
    funext y; simp
  have h := congrFun (wirt_const_mul α β (0 : ℂ) (fun _ : Cn n => (1 : ℂ))) z
  rw [← heq] at h
  simpa using h

private theorem q5_wirt_eq_zero_of_dz_zero {n : ℕ} {g : Cn n → ℂ} (hg : ContDiff ℝ ∞ g)
    {s : Fin n} (hdz : ∀ y : Cn n, dz s g y = 0) {μ : Fin n → ℕ} (hμs : μ s ≠ 0) (z : Cn n) :
    wirt μ 0 g z = 0 := by
  let μ' : Fin n → ℕ := μ - Pi.single s 1
  have hμ_eq : μ = μ' + Pi.single s 1 := by
    funext i
    simp only [μ', Pi.add_apply, Pi.sub_apply]
    by_cases his : i = s
    · subst his; simp only [Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne his]
  have hdz0 : dz s g = (0 : Cn n → ℂ) := funext hdz
  rw [hμ_eq, ← wirt_dz_on s μ' 0 hg.contDiffOn isOpen_univ (by simp) (Set.mem_univ z),
    hdz0, q5_wirt_zero_fn]

private theorem q5_fst_le_list_sum {n : ℕ} :
    ∀ (L : _root_.List ((Fin n → ℕ) × Fin n)) {b : (Fin n → ℕ) × Fin n},
      b ∈ L → b.1 ≤ (L.map Prod.fst).sum
  | [], _, hb => by simp at hb
  | _ :: tail, b, hb => by
    simp only [_root_.List.mem_cons] at hb
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    rcases hb with rfl | htail
    · intro j; exact Nat.le_add_right _ _
    · intro j; exact (q5_fst_le_list_sum tail htail j).trans (Nat.le_add_left _ _)

private theorem q5_block_wt_le {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    {R₀ R : ℝ} {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys)
    {μ : Fin n → ℕ} {m : Fin n} (hμ_ne : μ ≠ 0)
    (hw_ne : wirt μ 0 (fun y => st.G y m) 0 ≠ 0) :
    listRecip n st.Λ_ext m ≤ wt (listRecip n st.Λ_ext) μ 0 := by
  have hGm_cd : ContDiff ℝ ∞ (fun y : Cn n => st.G y m) :=
    ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
      st.admissible_G.contDiff
  by_cases hm : m.val < v
  · have hm_idx : m < st.vIdx := hm
    have hGm_eq : (fun y : Cn n => st.G y m) = fun y => y m :=
      funext fun y => st.admissible_G.fix_lt m y hm_idx
    have hμ_eq : μ = Pi.single m 1 := by
      by_contra hne_single
      by_cases hex : ∃ s : Fin n, s ≠ m ∧ μ s ≠ 0
      · obtain ⟨s, hsm, hμs⟩ := hex
        have hdz : ∀ y : Cn n, dz s (fun w => st.G w m) y = 0 := fun y => by
          rw [hGm_eq, dz_coord]
          simp [hsm.symm]
        exact hw_ne (q5_wirt_eq_zero_of_dz_zero hGm_cd hdz hμs 0)
      · push Not at hex
        have hm2 : 2 ≤ μ m := by
          by_contra hlt2
          have hm_le1 : μ m ≤ 1 := by omega
          rcases Nat.eq_zero_or_pos (μ m) with hm0 | hm1
          · apply hμ_ne
            funext i
            by_cases him : i = m
            · subst him; exact hm0
            · exact hex i him
          · have hm_eq1 : μ m = 1 := by omega
            apply hne_single
            funext i
            by_cases him : i = m
            · subst him; simp [hm_eq1]
            · simp [hex i him, him]
        let μ' : Fin n → ℕ := μ - Pi.single m 1
        have hμ_add : μ = μ' + Pi.single m 1 := by
          funext i
          simp only [μ', Pi.add_apply, Pi.sub_apply]
          by_cases him : i = m
          · subst him; simp only [Pi.single_eq_same]; omega
          · simp [Pi.single_eq_of_ne him]
        have hdz1 : dz m (fun w => st.G w m) = fun _ => (1 : ℂ) := by
          funext y
          rw [hGm_eq, dz_coord]
          simp
        have hμ'm : μ' m ≠ 0 := by
          simp only [μ', Pi.sub_apply, Pi.single_eq_same]
          omega
        have hzero : wirt μ 0 (fun w => st.G w m) 0 = 0 := by
          rw [hμ_add, ← wirt_dz_on m μ' 0 hGm_cd.contDiffOn isOpen_univ (by simp) (Set.mem_univ 0),
            hdz1]
          exact q5_wirt_eq_zero_of_dz_zero contDiff_const (fun y => dz_const m 1 y) hμ'm 0
        exact hw_ne hzero
    rw [hμ_eq]
    unfold wt
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ him
      simp [Pi.single_eq_of_ne him]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ m))
  · have hm_ge : v ≤ m.val := not_lt.mp hm
    have hhead : ∀ s : Fin n, s.val < v → μ s = 0 := by
      intro s hs
      by_contra hμs
      have hsm : m ≠ s := fun heq => by subst heq; omega
      have hdz : ∀ y : Cn n, dz s (fun w => st.G w m) y = 0 := fun y => by
        rw [st.admissible_G.dz_of_lt hs y]
        simp [hsm]
      exact hw_ne (q5_wirt_eq_zero_of_dz_zero hGm_cd hdz hμs 0)
    have hex : ∃ j : Fin n, μ j ≠ 0 := not_forall.mp fun h => hμ_ne (funext h)
    obtain ⟨j, hμj⟩ := hex
    have hj_ge : v ≤ j.val := by
      by_contra hj_lt
      exact hμj (hhead j (not_le.mp hj_lt))
    have hrec_eq : listRecip n st.Λ_ext j = listRecip n st.Λ_ext m := by
      rw [st.listRecip_Λ_ext_eq j, st.listRecip_Λ_ext_eq m,
        st.tildeWeight_of_ge hj_ge, st.tildeWeight_of_ge hm_ge]
    have hrec_nn : 0 ≤ listRecip n st.Λ_ext m := by
      rw [st.listRecip_Λ_ext_eq m]
      exact inv_nonneg.mpr (st.tildeWeight_pos m).le
    have h1_le : (1 : ℝ) ≤ (μ j : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hμj)
    unfold wt
    calc listRecip n st.Λ_ext m
        = 1 * listRecip n st.Λ_ext m := (one_mul _).symm
      _ ≤ (μ j : ℝ) * listRecip n st.Λ_ext m := mul_le_mul_of_nonneg_right h1_le hrec_nn
      _ = ((μ j : ℝ) + ((0 : Fin n → ℕ) j : ℝ)) * listRecip n st.Λ_ext j := by
          simp [hrec_eq]
      _ ≤ ∑ i : Fin n, ((μ i : ℝ) + ((0 : Fin n → ℕ) i : ℝ)) * listRecip n st.Λ_ext i := by
          refine Finset.single_le_sum (f := fun i : Fin n =>
              ((μ i : ℝ) + ((0 : Fin n → ℕ) i : ℝ)) * listRecip n st.Λ_ext i)
            (fun i _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_)
            (Finset.mem_univ j)
          rw [st.listRecip_Λ_ext_eq i]
          exact inv_nonneg.mpr (st.tildeWeight_pos i).le

/-- [c87:aux:W7b-73-Q5] Verification of Clause `(x)` with constant `C_x = 1` (the `Q5` subweight jet bound) for `r̂_1` at `0` under `C_{Q5} κ⁻¹ δ₀^{T^{-n}/4} ≤ 1`. -/
theorem thm73Q5 (n T : ℕ) {M_K' M_G : ℝ} (hMK' : 0 ≤ M_K') (hMG : 0 ≤ M_G) :
    ∃ C_Q5 : ℝ, 1 ≤ C_Q5 ∧
      ∀ {S : StandingData n} {B : BoundDatum} {p v : ℕ} {R₀ R : ℝ}
        {sys : ApproxBoundarySystemOnR R₀ S B p v}
        (st : thm73Setting S B p v R₀ R sys),
        S.T = T →
        st.K' S.T ≤ M_K' →
        st.C_Gchi ≤ M_G →
        C_Q5 * st.κ⁻¹ * Real.rpow S.δ₀ (((S.T : ℝ) ^ n)⁻¹ / 4) ≤ 1 →
        ∀ α β : Fin n → ℕ,
          listWt st.Λ_ext (α + β) < 1 →
          ‖wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) 0‖ ≤
            Real.rpow (S.delta st.Λ_ext) ((1 - listWt st.Λ_ext (α + β)) / 2) := by
  have _ := hMG
  let N_fdb : ℝ := (Catlin.Cited.faaDiBrunoBound n T : ℝ)
  let C_Q5 : ℝ := max (1 : ℝ) (N_fdb ^ 2 * M_K' * (max (1 : ℝ) M_G) ^ (2 * T))
  refine ⟨C_Q5, le_max_left _ _, ?_⟩
  intro S B p v R₀ R sys st hT hK' hCG hQ5 α β hw_lt
  let w : ℝ := listWt st.Λ_ext (α + β)
  -- Step 1: `|α + β| ≤ T - 1`.
  have step1 : midxAbs α + midxAbs β ≤ S.T - 1 := by
    have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
    have hrec_ge : ∀ j : Fin n, (S.T : ℝ)⁻¹ ≤ listRecip n st.Λ_ext j := fun j => by
      rw [st.listRecip_Λ_ext_eq j]
      exact inv_anti₀ (st.tildeWeight_pos j) (st.tildeWeight_le_T j)
    have hsum_le : ((midxAbs α + midxAbs β : ℕ) : ℝ) * (S.T : ℝ)⁻¹ ≤ w := by
      have habs : (midxAbs α + midxAbs β : ℕ) = ∑ j : Fin n, (α j + β j) := by
        simp [midxAbs, Finset.sum_add_distrib]
      rw [habs, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hnn : (0 : ℝ) ≤ ((α j + β j : ℕ) : ℝ) := Nat.cast_nonneg _
      simpa [Pi.add_apply] using mul_le_mul_of_nonneg_left (hrec_ge j) hnn
    have hlt_T : ((midxAbs α + midxAbs β : ℕ) : ℝ) < (S.T : ℝ) := by
      have h1 : ((midxAbs α + midxAbs β : ℕ) : ℝ) * (S.T : ℝ)⁻¹ < 1 := hsum_le.trans_lt hw_lt
      calc ((midxAbs α + midxAbs β : ℕ) : ℝ)
          = (((midxAbs α + midxAbs β : ℕ) : ℝ) * (S.T : ℝ)⁻¹) * (S.T : ℝ) := by
            rw [mul_assoc, inv_mul_cancel₀ hT_pos.ne', mul_one]
        _ < 1 * (S.T : ℝ) := mul_lt_mul_of_pos_right h1 hT_pos
        _ = (S.T : ℝ) := one_mul _
    have hlt_nat : midxAbs α + midxAbs β < S.T := by exact_mod_cast hlt_T
    omega
  have hs0_smooth : ContDiffOn ℝ ∞ (st.s ⟨0, S.n_pos⟩) (unitPolydisc n) := by
    have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
    have hr_lt : Real.rpow st.γ (1 / (S.T : ℝ)) < 1 :=
      Real.rpow_lt_one st.γ_pos.le st.γ_lt_one (one_div_pos.mpr hT_pos)
    have hΦ_maps : Set.MapsTo st.Φ (unitPolydisc n) (unitPolydisc n) := by
      intro y hy j
      have hphi_lt : st.phiScale j < 1 := (st.phiScale_le_rpow_T j).trans_lt hr_lt
      change ‖(st.phiScale j : ℂ) * y j‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (st.phiScale_pos j).le]
      calc st.phiScale j * ‖y j‖ ≤ st.phiScale j * 1 :=
            mul_le_mul_of_nonneg_left (hy j).le (st.phiScale_pos j).le
        _ = st.phiScale j := mul_one _
        _ < 1 := hphi_lt
    have hΦ_cd : ContDiffOn ℝ ∞ st.Φ (unitPolydisc n) := st.isPolyAutomorphism_Φ.contDiff.contDiffOn
    have hr0 : ContDiffOn ℝ ∞ (sys.rSys ⟨0, S.n_pos⟩) (unitPolydisc n) := by
      rw [unitPolydisc_eq_polydiscR_one]
      exact sys.smooth_r1.mono (polydiscR_mono st.hR₀.1)
    change ContDiffOn ℝ ∞
      (fun y => Real.rpow st.γ (-(1 / st.tildeWeight ⟨0, S.n_pos⟩)) * sys.rSys ⟨0, S.n_pos⟩ (st.Φ y))
      (unitPolydisc n)
    exact contDiffOn_const.mul (hr0.comp hΦ_cd hΦ_maps)
  let V_G : Set (Cn n) := st.G ⁻¹' unitPolydisc n
  have hVG_open : IsOpen V_G :=
    isOpen_unitPolydisc.preimage st.admissible_G.isPolyAutomorphism.continuous
  have h0_VG : (0 : Cn n) ∈ V_G := by
    change st.G 0 ∈ unitPolydisc n
    rw [st.admissible_G.map_zero]
    exact zero_mem_unitPolydisc
  have hrT_eq : st.rTilde ⟨0, S.n_pos⟩ = st.s ⟨0, S.n_pos⟩ ∘ st.G := by
    have hne : (⟨0, S.n_pos⟩ : Fin n).val ≠ v := Nat.ne_of_lt st.one_le_v
    funext y
    simp [thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull, hne, thm73Setting.G]
  have hrT_smooth : ContDiffOn ℝ ∞ (st.rTilde ⟨0, S.n_pos⟩) V_G := by
    rw [hrT_eq]
    exact hs0_smooth.comp st.admissible_G.contDiff.contDiffOn (fun _ hy => hy)
  -- Step 2: `D^α D̄^β r̂_1(0) = κ^{-1 + w} D^α D̄^β r̃_1(0)` and `|D^α D̄^β r̂_1(0)| ≤ κ⁻¹ |D^α D̄^β r̃_1(0)|`.
  have step2 :
      wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) 0 =
        (Real.rpow st.κ (-1 + w) : ℂ) * wirt α β (cplx (st.rTilde ⟨0, S.n_pos⟩)) 0 ∧
      ‖wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) 0‖ ≤
        st.κ⁻¹ * ‖wirt α β (cplx (st.rTilde ⟨0, S.n_pos⟩)) 0‖ := by
    have hΔ_eq : ∀ z k, st.DeltaKappa z k = (Real.rpow st.κ (1 / st.tildeWeight k) : ℂ) * z k :=
      fun _ _ => rfl
    have hrHat_eq : cplx (st.rHat ⟨0, S.n_pos⟩) =
        fun y => (Real.rpow st.κ (-1 : ℝ) : ℂ) * cplx (st.rTilde ⟨0, S.n_pos⟩) (st.DeltaKappa y) := by
      funext y
      simp [thm73Setting.rHat, st.tildeWeight_zero, cplx]
    have hΔ0 : st.DeltaKappa 0 ∈ V_G := by
      rw [st.DeltaKappa_zero]
      exact h0_VG
    have hpb := Catlin.Cited.pullback_wirt_const_mul_rpow_diag st.κ_pos
      (fun j => 1 / st.tildeWeight j) hΔ_eq hVG_open hrT_smooth.cplx 1 α β hΔ0
    have hw_sum : (∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) = w := by
      dsimp only [w, listWt]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [st.listRecip_Λ_ext_eq j, one_div, Pi.add_apply]
    have heq_wirt : wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) 0 =
        (Real.rpow st.κ (-1 + w) : ℂ) * wirt α β (cplx (st.rTilde ⟨0, S.n_pos⟩)) 0 := by
      rw [hrHat_eq, hpb, hw_sum, st.DeltaKappa_zero]
    have hw_nn : 0 ≤ w := by
      dsimp only [w, listWt]
      refine Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) ?_
      rw [st.listRecip_Λ_ext_eq j]
      exact inv_nonneg.mpr (st.tildeWeight_pos j).le
    have hrpow_pos : 0 < Real.rpow st.κ (-1 + w) := Real.rpow_pos_of_pos st.κ_pos _
    have hrpow_le : Real.rpow st.κ (-1 + w) ≤ st.κ⁻¹ := by
      calc Real.rpow st.κ (-1 + w)
          ≤ Real.rpow st.κ (-1) :=
            Real.rpow_le_rpow_of_exponent_ge st.κ_pos st.κ_lt_one.le (by linarith)
        _ = st.κ⁻¹ := Real.rpow_neg_one st.κ
    refine ⟨heq_wirt, ?_⟩
    rw [heq_wirt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpow_pos.le]
    exact mul_le_mul_of_nonneg_right hrpow_le (norm_nonneg _)
  -- Step 3: Faà di Bruno expansion of `D^α D̄^β r̃_1(0) = D^α D̄^β (s_1 ∘ G)(0)`.
  have hord_T : midxAbs α + midxAbs β ≤ T := by
    have hle : midxAbs α + midxAbs β ≤ S.T := step1.trans (Nat.sub_le _ _)
    exact hT ▸ hle
  have hfdb := Catlin.Cited.faaDiBruno (n := n) (N := T) (V := V_G) (U := unitPolydisc n)
    hVG_open isOpen_unitPolydisc st.admissible_G.differentiable.differentiableOn
    (fun _ hy => hy) (hs0_smooth.cplx.of_le (by simp))
  have step3 :
      (Catlin.Cited.faaTerms n n α β).card ≤ Catlin.Cited.faaDiBrunoBound n T ∧
      (∀ t ∈ Catlin.Cited.faaTerms n n α β, t.coeff ≤ Catlin.Cited.faaDiBrunoBound n T) ∧
      wirt α β (cplx (st.rTilde ⟨0, S.n_pos⟩)) 0 =
        ∑ t ∈ Catlin.Cited.faaTerms n n α β,
          (t.coeff : ℂ) * wirt t.α t.β (cplx (st.s ⟨0, S.n_pos⟩)) 0 *
            t.holProd st.G 0 * t.antiProd st.G 0 := by
    have hcomp : cplx (st.rTilde ⟨0, S.n_pos⟩) = cplx (st.s ⟨0, S.n_pos⟩) ∘ st.G := by
      rw [hrT_eq]; rfl
    refine ⟨(hfdb.1 hord_T).1, fun t ht => ((hfdb.1 hord_T).2 t ht).2.1, ?_⟩
    rw [hcomp]
    exact hfdb.2.2.1 h0_VG st.admissible_G.map_zero hord_T
  -- Step 4: Weight monotonicity `|α' + β'|_{Λ̃} ≤ w` for nonzero Faà di Bruno terms.
  have step4 :
      ∀ t ∈ Catlin.Cited.faaTerms n n α β,
        t.holProd st.G 0 ≠ 0 → t.antiProd st.G 0 ≠ 0 →
        listWt st.Λ_ext (t.α + t.β) ≤ w := by
    intro t ht hhol hanti
    have hinv := (hfdb.1 hord_T).2 t ht
    have hhol_blk : ∀ b ∈ t.holBlocks,
        listRecip n st.Λ_ext b.2 ≤ wt (listRecip n st.Λ_ext) b.1 0 := fun b hb =>
      q5_block_wt_le st (hinv.2.2.1 b hb) (fun hz => hhol (t.holProd_eq_zero_of_mem hb hz))
    have hanti_blk : ∀ c ∈ t.antiBlocks,
        listRecip n st.Λ_ext c.2 ≤ wt (listRecip n st.Λ_ext) c.1 0 := fun c hc =>
      q5_block_wt_le st (hinv.2.2.2.1 c hc) (fun hz => hanti (t.antiProd_eq_zero_of_mem hc hz))
    rw [listWt_add_eq_wt, show w = wt (listRecip n st.Λ_ext) α β from listWt_add_eq_wt st.Λ_ext α β]
    exact Catlin.Cited.faaDiBruno_wt_le_of_blocks (listRecip n st.Λ_ext) (listRecip n st.Λ_ext)
      ht hhol_blk hanti_blk
  -- Step 5: `(S8)` bound for `s_1` at `0` on nonzero terms.
  have step5 :
      ∀ t ∈ Catlin.Cited.faaTerms n n α β,
        t.holProd st.G 0 ≠ 0 → t.antiProd st.G 0 ≠ 0 →
        ‖wirt t.α t.β (cplx (st.s ⟨0, S.n_pos⟩)) 0‖ ≤
          M_K' * Real.rpow st.ε (1 - listWt st.Λ_ext (t.α + t.β)) ∧
        M_K' * Real.rpow st.ε (1 - listWt st.Λ_ext (t.α + t.β)) ≤
          M_K' * Real.rpow st.ε (1 - w) := by
    intro t ht hhol hanti
    have hinv := (hfdb.1 hord_T).2 t ht
    have hS8 := st.hS8_s ⟨0, S.n_pos⟩ (Or.inl rfl) t.α t.β
    have hs_eq : rescaledFnOf sys.Λ st.lam_next
        ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) st.Dγ sys.rSys ⟨0, S.n_pos⟩ =
        st.s ⟨0, S.n_pos⟩ := rfl
    have hε_eq : S.delta (sys.Λ ++ [st.lam_next]) /
        ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) = st.ε := rfl
    have htw_eq : tildeWeightOf sys.Λ st.lam_next ⟨0, S.n_pos⟩ = 1 := st.tildeWeight_zero
    have hΛ_eq : sys.Λ ++ [st.lam_next] = st.Λ_ext := rfl
    rw [hs_eq, hε_eq, htw_eq, hΛ_eq, div_one] at hS8
    have hord_t : midxAbs t.α + midxAbs t.β ≤ S.T := by
      have hle1 := hinv.2.2.2.2.2.2.2.2.1
      have hle2 := hinv.2.2.2.2.2.2.2.2.2.2.1
      have hle_ST : midxAbs α + midxAbs β ≤ S.T := step1.trans (Nat.sub_le _ _)
      omega
    have hKt : st.K' (midxAbs t.α + midxAbs t.β) ≤ M_K' :=
      (st.hK'_mono hord_t).trans hK'
    have hε_nn : 0 ≤ Real.rpow st.ε (1 - listWt st.Λ_ext (t.α + t.β)) :=
      Real.rpow_nonneg st.ε_pos.le _
    have h1 : ‖wirt t.α t.β (cplx (st.s ⟨0, S.n_pos⟩)) 0‖ ≤
        M_K' * Real.rpow st.ε (1 - listWt st.Λ_ext (t.α + t.β)) :=
      hS8.trans (mul_le_mul_of_nonneg_right hKt hε_nn)
    have hw_t : listWt st.Λ_ext (t.α + t.β) ≤ w := step4 t ht hhol hanti
    have hrpow_mono :
        Real.rpow st.ε (1 - listWt st.Λ_ext (t.α + t.β)) ≤ Real.rpow st.ε (1 - w) :=
      Real.rpow_le_rpow_of_exponent_ge st.ε_pos st.ε_le_one (by linarith)
    exact ⟨h1, mul_le_mul_of_nonneg_left hrpow_mono hMK'⟩
  -- Step 6: Polynomial derivative bound `‖D^μ G_m(0)‖ ≤ M_G` for `|μ| ≤ S.T`.
  have step6 :
      ∀ (μ : Fin n → ℕ) (m : Fin n), midxAbs μ ≤ S.T →
        ‖wirt μ 0 (fun y => st.G y m) 0‖ ≤ M_G := by
    intro μ m hμ
    have hc := norm_wirt_le_CTnorm_closedPolydiscR st.admissible_G.differentiable (i := m) hμ
      (zero_mem_closedPolydiscR (by norm_num : (0 : ℝ) ≤ 2))
    have hdiv : st.C_Gchi / (n : ℝ) ≤ st.C_Gchi :=
      div_le_self st.C_Gchi_pos.le (by exact_mod_cast S.one_le_n)
    exact hc.trans (st.hG_CTnorm.trans (hdiv.trans hCG))
  -- Step 7: Combined bound `‖D^α D̄^β r̂_1(0)‖ ≤ C_{Q5} κ⁻¹ ε^{1 - w}`.
  have step7 :
      ‖wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) 0‖ ≤
        C_Q5 * st.κ⁻¹ * Real.rpow st.ε (1 - w) := by
    have hrpow_nn : 0 ≤ Real.rpow st.ε (1 - w) := Real.rpow_nonneg st.ε_pos.le _
    have hMG1_ge : (1 : ℝ) ≤ max (1 : ℝ) M_G := le_max_left _ _
    have hMG1_nn : (0 : ℝ) ≤ max (1 : ℝ) M_G := zero_le_one.trans hMG1_ge
    have hterm_le : ∀ t ∈ Catlin.Cited.faaTerms n n α β,
        ‖(t.coeff : ℂ) * wirt t.α t.β (cplx (st.s ⟨0, S.n_pos⟩)) 0 *
            t.holProd st.G 0 * t.antiProd st.G 0‖ ≤
          N_fdb * M_K' * (max (1 : ℝ) M_G) ^ (2 * T) * Real.rpow st.ε (1 - w) := by
      intro t ht
      by_cases hhol : t.holProd st.G 0 = 0
      · simp only [hhol, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMK') (pow_nonneg hMG1_nn _))
          hrpow_nn
      · by_cases hanti : t.antiProd st.G 0 = 0
        · simp only [hanti, mul_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMK') (pow_nonneg hMG1_nn _))
            hrpow_nn
        · have hinv := (hfdb.1 hord_T).2 t ht
          have hs5 := step5 t ht hhol hanti
          have hs_le : ‖wirt t.α t.β (cplx (st.s ⟨0, S.n_pos⟩)) 0‖ ≤
              M_K' * Real.rpow st.ε (1 - w) := hs5.1.trans hs5.2
          have hcoeff_le : (t.coeff : ℝ) ≤ N_fdb := by
            dsimp only [N_fdb]
            exact_mod_cast step3.2.1 t ht
          have hhol_blk : ∀ b ∈ t.holBlocks, ‖wirt b.1 0 (fun y => st.G y b.2) 0‖ ≤ max 1 M_G := by
            intro b hb
            have hle_α : b.1 ≤ α :=
              hinv.2.2.2.2.1 ▸ q5_fst_le_list_sum t.holBlocks hb
            have hb_abs : midxAbs b.1 ≤ S.T :=
              (Finset.sum_le_sum fun j _ => hle_α j).trans
                (le_trans (Nat.le_add_right _ _) (step1.trans (Nat.sub_le _ _)))
            exact (step6 b.1 b.2 hb_abs).trans (le_max_right _ _)
          have hanti_blk : ∀ c ∈ t.antiBlocks, ‖wirt c.1 0 (fun y => st.G y c.2) 0‖ ≤ max 1 M_G := by
            intro c hc
            have hle_β : c.1 ≤ β :=
              hinv.2.2.2.2.2.1 ▸ q5_fst_le_list_sum t.antiBlocks hc
            have hc_abs : midxAbs c.1 ≤ S.T :=
              (Finset.sum_le_sum fun j _ => hle_β j).trans
                (le_trans (Nat.le_add_left _ _) (step1.trans (Nat.sub_le _ _)))
            exact (step6 c.1 c.2 hc_abs).trans (le_max_right _ _)
          have hhol_len : t.holBlocks.length ≤ T := by
            rw [← t.midxAbs_α]
            exact hinv.2.2.2.2.2.2.2.2.1.trans (le_trans (Nat.le_add_right _ _) hord_T)
          have hanti_len : t.antiBlocks.length ≤ T := by
            rw [← t.midxAbs_β]
            exact hinv.2.2.2.2.2.2.2.2.2.2.1.trans (le_trans (Nat.le_add_left _ _) hord_T)
          have hhol_pow : ‖t.holProd st.G 0‖ ≤ (max (1 : ℝ) M_G) ^ T :=
            (t.norm_holProd_le_pow hhol_blk).trans (pow_le_pow_right₀ hMG1_ge hhol_len)
          have hanti_pow : ‖t.antiProd st.G 0‖ ≤ (max (1 : ℝ) M_G) ^ T :=
            (t.norm_antiProd_le_pow hanti_blk).trans (pow_le_pow_right₀ hMG1_ge hanti_len)
          have hprod_pow : ‖t.holProd st.G 0‖ * ‖t.antiProd st.G 0‖ ≤ (max (1 : ℝ) M_G) ^ (2 * T) := by
            calc ‖t.holProd st.G 0‖ * ‖t.antiProd st.G 0‖
                ≤ (max (1 : ℝ) M_G) ^ T * (max (1 : ℝ) M_G) ^ T :=
                  mul_le_mul hhol_pow hanti_pow (norm_nonneg _) (pow_nonneg hMG1_nn _)
              _ = (max (1 : ℝ) M_G) ^ (2 * T) := by rw [← pow_add, two_mul]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
          calc (t.coeff : ℝ) * ‖wirt t.α t.β (cplx (st.s ⟨0, S.n_pos⟩)) 0‖ *
                ‖t.holProd st.G 0‖ * ‖t.antiProd st.G 0‖
              = ((t.coeff : ℝ) * ‖wirt t.α t.β (cplx (st.s ⟨0, S.n_pos⟩)) 0‖) *
                  (‖t.holProd st.G 0‖ * ‖t.antiProd st.G 0‖) := by ring
            _ ≤ (N_fdb * (M_K' * Real.rpow st.ε (1 - w))) * (max (1 : ℝ) M_G) ^ (2 * T) := by
                refine mul_le_mul ?_ hprod_pow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hMK' hrpow_nn))
                exact mul_le_mul hcoeff_le hs_le (norm_nonneg _) (Nat.cast_nonneg _)
            _ = N_fdb * M_K' * (max (1 : ℝ) M_G) ^ (2 * T) * Real.rpow st.ε (1 - w) := by ring
    have hrT_le : ‖wirt α β (cplx (st.rTilde ⟨0, S.n_pos⟩)) 0‖ ≤
        C_Q5 * Real.rpow st.ε (1 - w) := by
      rw [step3.2.2]
      refine (norm_sum_le _ _).trans ?_
      have hsum1 : ∑ t ∈ Catlin.Cited.faaTerms n n α β,
            ‖(t.coeff : ℂ) * wirt t.α t.β (cplx (st.s ⟨0, S.n_pos⟩)) 0 *
                t.holProd st.G 0 * t.antiProd st.G 0‖ ≤
          ((Catlin.Cited.faaTerms n n α β).card : ℝ) *
            (N_fdb * M_K' * (max (1 : ℝ) M_G) ^ (2 * T) * Real.rpow st.ε (1 - w)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_le
      have hcard : ((Catlin.Cited.faaTerms n n α β).card : ℝ) ≤ N_fdb := by
        dsimp only [N_fdb]
        exact_mod_cast step3.1
      have hterm_nn : 0 ≤ N_fdb * M_K' * (max (1 : ℝ) M_G) ^ (2 * T) * Real.rpow st.ε (1 - w) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMK') (pow_nonneg hMG1_nn _))
          hrpow_nn
      calc _ ≤ ((Catlin.Cited.faaTerms n n α β).card : ℝ) *
              (N_fdb * M_K' * (max (1 : ℝ) M_G) ^ (2 * T) * Real.rpow st.ε (1 - w)) := hsum1
        _ ≤ N_fdb * (N_fdb * M_K' * (max (1 : ℝ) M_G) ^ (2 * T) * Real.rpow st.ε (1 - w)) :=
            mul_le_mul_of_nonneg_right hcard hterm_nn
        _ = (N_fdb ^ 2 * M_K' * (max (1 : ℝ) M_G) ^ (2 * T)) * Real.rpow st.ε (1 - w) := by ring
        _ ≤ C_Q5 * Real.rpow st.ε (1 - w) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nn
    calc ‖wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) 0‖
        ≤ st.κ⁻¹ * ‖wirt α β (cplx (st.rTilde ⟨0, S.n_pos⟩)) 0‖ := step2.2
      _ ≤ st.κ⁻¹ * (C_Q5 * Real.rpow st.ε (1 - w)) :=
          mul_le_mul_of_nonneg_left hrT_le (inv_nonneg.mpr st.κ_pos.le)
      _ = C_Q5 * st.κ⁻¹ * Real.rpow st.ε (1 - w) := by ring
  -- Step 8: Denominator gap `T^{-n} ≤ 1 - w`.
  have step8 : ((S.T : ℝ) ^ n)⁻¹ ≤ 1 - w := by
    have hmem_pair :=
      (append_mem_GammaPrime_iff sys.cl_i_mem (by rw [sys.cl_i_len]; exact st.hv_le) st.lam_next).mp
        st.hΛ_ext_mem
    obtain ⟨P, hP_one, _, _, _, hgap⟩ :=
      denominator sys.hpv sys.hvn sys.cl_i_len sys.cl_i_mem sys.cl_i_two
        sys.cl_xi_alpha sys.cl_xi_gamma hmem_pair.1 hmem_pair.2.2
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have h1_rep : ∃ k : ℤ, (1 : ℝ) = (k : ℝ) / (P : ℝ) :=
      ⟨(P : ℤ), by push_cast; exact (div_self hP_pos.ne').symm⟩
    exact hgap α β 1 h1_rep hw_lt
  -- Step 9: `ε ≤ δ''^{1 - T^{-n-1}}` and power splitting of `ε^{1 - w}`.
  have step9 :
      st.ε ≤ Real.rpow st.δ'' (1 - ((S.T : ℝ) ^ (n + 1))⁻¹) ∧
      Real.rpow st.ε (1 - w) ≤
        Real.rpow st.δ'' ((1 - w) / 2) *
          Real.rpow st.δ'' ((1 - w) * (1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹)) := by
    have h2n : n - 1 + (n + 1) = 2 * n := by
      have := S.two_le_n
      omega
    have hδ''_le_γpow : st.δ'' ≤ st.γ ^ (S.T ^ (n + 1)) := by
      have hpow_eq : st.δ' ^ deltaExpBase S.T n = st.γ ^ (S.T ^ (n + 1)) := by
        change st.δ' ^ (S.T ^ (2 * n)) = (st.δ' ^ (S.T ^ (n - 1))) ^ (S.T ^ (n + 1))
        rw [← pow_mul, ← pow_add, h2n]
      exact st.δ''_le_pow_δ'.trans_eq hpow_eq
    let a : ℝ := (S.T : ℝ) ^ (n + 1)
    have ha_pos : 0 < a := pow_pos (by exact_mod_cast S.one_le_T) (n + 1)
    have hrpow_le_γ : Real.rpow st.δ'' a⁻¹ ≤ st.γ := by
      have hr := Real.rpow_le_rpow st.δ''_pos.le hδ''_le_γpow (inv_nonneg.mpr ha_pos.le)
      rw [← Real.rpow_natCast st.γ (S.T ^ (n + 1)), ← Real.rpow_mul st.γ_pos.le] at hr
      push_cast at hr
      have ha_eq : (S.T : ℝ) ^ (n + 1) * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
      rw [ha_eq, Real.rpow_one] at hr
      exact hr
    have hrpow_pos : 0 < Real.rpow st.δ'' a⁻¹ := Real.rpow_pos_of_pos st.δ''_pos _
    have hε_le : st.ε ≤ Real.rpow st.δ'' (1 - a⁻¹) := by
      change st.δ'' / st.γ ≤ Real.rpow st.δ'' (1 - a⁻¹)
      have hdiv : st.δ'' / st.γ ≤ st.δ'' / Real.rpow st.δ'' a⁻¹ :=
        div_le_div_of_nonneg_left st.δ''_pos.le hrpow_pos hrpow_le_γ
      have heq : st.δ'' / Real.rpow st.δ'' a⁻¹ = Real.rpow st.δ'' (1 - a⁻¹) := by
        have hrp : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
        simp only [hrp]
        rw [div_eq_mul_inv, ← Real.rpow_neg st.δ''_pos.le]
        conv_lhs => arg 1; rw [← Real.rpow_one st.δ'']
        rw [← Real.rpow_add st.δ''_pos, sub_eq_add_neg]
      exact hdiv.trans_eq heq
    have hw1_nn : 0 ≤ 1 - w := by linarith
    have hpow_split : Real.rpow st.ε (1 - w) ≤
        Real.rpow st.δ'' ((1 - w) / 2) * Real.rpow st.δ'' ((1 - w) * (1 / 2 - a⁻¹)) := by
      calc Real.rpow st.ε (1 - w)
          ≤ Real.rpow (Real.rpow st.δ'' (1 - a⁻¹)) (1 - w) :=
            Real.rpow_le_rpow st.ε_pos.le hε_le hw1_nn
        _ = Real.rpow st.δ'' ((1 - a⁻¹) * (1 - w)) :=
            (Real.rpow_mul st.δ''_pos.le _ _).symm
        _ = Real.rpow st.δ'' ((1 - w) / 2 + (1 - w) * (1 / 2 - a⁻¹)) := by
            congr 1; ring
        _ = Real.rpow st.δ'' ((1 - w) / 2) * Real.rpow st.δ'' ((1 - w) * (1 / 2 - a⁻¹)) :=
            Real.rpow_add st.δ''_pos _ _
    exact ⟨hε_le, hpow_split⟩
  -- Step 10: Exponent lower bound and monotonicity `δ''^{(1 - w)(1/2 - T^{-n-1})} ≤ δ₀^{T^{-n}/4}`.
  have step10 :
      ((S.T : ℝ) ^ n)⁻¹ / 4 ≤ (1 - w) * (1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹) ∧
      Real.rpow st.δ'' ((1 - w) * (1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹)) ≤
        Real.rpow st.δ'' (((S.T : ℝ) ^ n)⁻¹ / 4) ∧
      Real.rpow st.δ'' (((S.T : ℝ) ^ n)⁻¹ / 4) ≤
        Real.rpow S.δ₀ (((S.T : ℝ) ^ n)⁻¹ / 4) := by
    have hT3 : 3 ≤ S.T := S.three_le_T
    have hn2 : 2 ≤ n := S.two_le_n
    have hpow_27 : 27 ≤ S.T ^ (n + 1) := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ S.T ^ (n + 1) := Nat.pow_le_pow_left hT3 (n + 1)
    have hpow_R : (4 : ℝ) ≤ (S.T : ℝ) ^ (n + 1) := by exact_mod_cast (by omega : 4 ≤ S.T ^ (n + 1))
    have hinv_le : ((S.T : ℝ) ^ (n + 1))⁻¹ ≤ 1 / 4 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have hhalf_ge : (1 : ℝ) / 4 ≤ 1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹ := by linarith
    have hTn_nn : (0 : ℝ) ≤ ((S.T : ℝ) ^ n)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)
    have hexp_ge : ((S.T : ℝ) ^ n)⁻¹ / 4 ≤ (1 - w) * (1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹) := by
      calc ((S.T : ℝ) ^ n)⁻¹ / 4
          = ((S.T : ℝ) ^ n)⁻¹ * (1 / 4) := by ring
        _ ≤ (1 - w) * (1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹) :=
            mul_le_mul step8 hhalf_ge (by norm_num) (by linarith)
    have h1 : Real.rpow st.δ'' ((1 - w) * (1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹)) ≤
        Real.rpow st.δ'' (((S.T : ℝ) ^ n)⁻¹ / 4) :=
      Real.rpow_le_rpow_of_exponent_ge st.δ''_pos st.δ''_lt_one.le hexp_ge
    have h2 : Real.rpow st.δ'' (((S.T : ℝ) ^ n)⁻¹ / 4) ≤
        Real.rpow S.δ₀ (((S.T : ℝ) ^ n)⁻¹ / 4) :=
      Real.rpow_le_rpow st.δ''_pos.le (S.delta_le_δ₀ st.Λ_ext) (div_nonneg hTn_nn (by norm_num))
    exact ⟨hexp_ge, h1, h2⟩
  -- Step 11: Final Q5 conclusion.
  have step11 :
      ‖wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) 0‖ ≤
        Real.rpow (S.delta st.Λ_ext) ((1 - listWt st.Λ_ext (α + β)) / 2) := by
    have hCQ5_κ_nn : 0 ≤ C_Q5 * st.κ⁻¹ :=
      mul_nonneg (zero_le_one.trans (le_max_left _ _)) (inv_nonneg.mpr st.κ_pos.le)
    have hδ''_rpow_nn : 0 ≤ Real.rpow st.δ'' ((1 - w) / 2) :=
      Real.rpow_nonneg st.δ''_pos.le _
    have hε_le : Real.rpow st.ε (1 - w) ≤
        Real.rpow st.δ'' ((1 - w) / 2) * Real.rpow S.δ₀ (((S.T : ℝ) ^ n)⁻¹ / 4) :=
      step9.2.trans (mul_le_mul_of_nonneg_left (step10.2.1.trans step10.2.2) hδ''_rpow_nn)
    calc ‖wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) 0‖
        ≤ C_Q5 * st.κ⁻¹ * Real.rpow st.ε (1 - w) := step7
      _ ≤ C_Q5 * st.κ⁻¹ *
            (Real.rpow st.δ'' ((1 - w) / 2) * Real.rpow S.δ₀ (((S.T : ℝ) ^ n)⁻¹ / 4)) :=
          mul_le_mul_of_nonneg_left hε_le hCQ5_κ_nn
      _ = Real.rpow st.δ'' ((1 - w) / 2) *
            (C_Q5 * st.κ⁻¹ * Real.rpow S.δ₀ (((S.T : ℝ) ^ n)⁻¹ / 4)) := by ring
      _ ≤ Real.rpow st.δ'' ((1 - w) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hQ5 hδ''_rpow_nn
      _ = Real.rpow (S.delta st.Λ_ext) ((1 - listWt st.Λ_ext (α + β)) / 2) := by
          rw [mul_one]; rfl
  exact step11

end Catlin.C87.W7b
