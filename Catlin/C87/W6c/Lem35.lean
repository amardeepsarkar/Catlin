import Catlin.C87.W6a.Setting

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C87.W6

namespace Catlin.C87

private theorem hermInner_self {n : ℕ} (x : Cn n) :
    hermInner x x = (‖x‖ : ℂ) ^ 2 := by
  rw [hermInner_eq_inner_symm, inner_self_eq_norm_sq_to_K]
  rfl

private theorem hermInner_sub_left {n : ℕ} (x₁ x₂ y : Cn n) :
    hermInner (x₁ - x₂) y = hermInner x₁ y - hermInner x₂ y := by
  simp only [hermInner_eq_inner_symm, inner_sub_right]

private theorem hermInner_smul_left {n : ℕ} (c : ℂ) (x y : Cn n) :
    hermInner (c • x) y = c * hermInner x y := by
  simp only [hermInner_eq_inner_symm, inner_smul_right]

private theorem hermInner_sub_right {n : ℕ} (x y₁ y₂ : Cn n) :
    hermInner x (y₁ - y₂) = hermInner x y₁ - hermInner x y₂ := by
  simp only [hermInner_eq_inner_symm, inner_sub_left]

private theorem hermInner_smul_right {n : ℕ} (c : ℂ) (x y : Cn n) :
    hermInner x (c • y) = conj c * hermInner x y := by
  simp only [hermInner_eq_inner_symm, inner_smul_left]

private theorem conj_hermInner {n : ℕ} (x y : Cn n) :
    conj (hermInner x y) = hermInner y x := by
  simp only [hermInner_eq_inner_symm, inner_conj_symm]

private theorem norm_hermInner_le {n : ℕ} (x y : Cn n) :
    ‖hermInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [hermInner_eq_inner_symm]
  simpa [mul_comm] using norm_inner_le_norm y x

private theorem hermInner_map_equiv {n : ℕ} (U : Cn n ≃ₗᵢ[ℂ] Cn n) (x y : Cn n) :
    hermInner (U x) (U y) = hermInner x y := by
  simp only [hermInner_eq_inner_symm, LinearIsometryEquiv.inner_map_map]

private theorem abs_norm_sq_sub_le {n : ℕ} {x y : Cn n} {δ : ℝ}
    (h : ‖hermInner x x - hermInner y y‖ ≤ δ) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ δ := by
  have hcast : hermInner x x - hermInner y y = ((‖x‖ ^ 2 - ‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [hermInner_self, hermInner_self]
    push_cast
    ring
  rwa [hcast, Complex.norm_real, Real.norm_eq_abs] at h

private theorem abs_sub_le_sqrt_of_sq_sub_le {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |x ^ 2 - y ^ 2| ≤ δ) : |x - y| ≤ Real.sqrt δ := by
  have hsq : (x - y) ^ 2 ≤ |x ^ 2 - y ^ 2| := by
    rcases le_total y x with hxy | hxy
    · have h3 : 0 ≤ x ^ 2 - y ^ 2 := by nlinarith
      rw [abs_of_nonneg h3]
      nlinarith
    · have h3 : x ^ 2 - y ^ 2 ≤ 0 := by nlinarith
      rw [abs_of_nonpos h3]
      nlinarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hsq.trans h)

private theorem norm_eq_of_hermInner_self_eq {m n : ℕ} {x : Cn m} {y : Cn n}
    (h : hermInner x x = hermInner y y) : ‖x‖ = ‖y‖ := by
  have hC : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    simpa [hermInner_self] using h
  have hR : ‖x‖ ^ 2 = ‖y‖ ^ 2 := Complex.ofReal_injective hC
  have hsqrt := congrArg Real.sqrt hR
  rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)] at hsqrt

private theorem exists_unitary_e0 {d' : ℕ} (u : Cn (d' + 1)) (hu : ‖u‖ = 1) :
    ∃ Φ : Cn (d' + 1) ≃ₗᵢ[ℂ] Cn (d' + 1), Φ (Cn.e 0) = u := by
  let s : Set (Fin (d' + 1)) := {0}
  let v : Fin (d' + 1) → Cn (d' + 1) := fun _ => u
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    refine ⟨fun _ => hu, ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [s, Set.mem_singleton_iff] at hi hj
    exact False.elim (hij (Subtype.ext (hi.trans hj.symm)))
  have hcard : Module.finrank ℂ (Cn (d' + 1)) = Fintype.card (Fin (d' + 1)) := by
    simp [Cn, CConvexGromov.Cn]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let b₀ : OrthonormalBasis (Fin (d' + 1)) ℂ (Cn (d' + 1)) :=
    EuclideanSpace.basisFun (Fin (d' + 1)) ℂ
  refine ⟨b₀.equiv b (Equiv.refl _), ?_⟩
  have hb₀ : b₀ 0 = (Cn.e 0 : Cn (d' + 1)) :=
    EuclideanSpace.basisFun_apply (Fin (d' + 1)) ℂ 0
  rw [← hb₀, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
  exact hb 0 (Set.mem_singleton 0)

private def consZeroVec {d' : ℕ} (w : Cn d') : Cn (d' + 1) :=
  Cn.mk (Fin.cases 0 w)

private def tailVec {d' : ℕ} (v : Cn (d' + 1)) : Cn d' :=
  Cn.mk (fun j => v j.succ)

private theorem hermInner_e0 {d' : ℕ} (v : Cn (d' + 1)) :
    hermInner v (Cn.e 0) = v 0 := by
  simp [hermInner]

private theorem consZero_tailVec {d' : ℕ} {v : Cn (d' + 1)} (hv0 : v 0 = 0) :
    consZeroVec (tailVec v) = v := by
  apply Cn.ext
  intro j
  cases j using Fin.cases with
  | zero => simp [consZeroVec, hv0]
  | succ k => simp [consZeroVec, tailVec]

private theorem tailVec_consZero {d' : ℕ} (w : Cn d') :
    tailVec (consZeroVec w) = w := by
  apply Cn.ext
  intro k
  simp [tailVec, consZeroVec]

private theorem hermInner_consZero {d' : ℕ} (w₁ w₂ : Cn d') :
    hermInner (consZeroVec w₁) (consZeroVec w₂) = hermInner w₁ w₂ := by
  simp [hermInner, consZeroVec, Fin.sum_univ_succ]

private theorem norm_consZero {d' : ℕ} (w : Cn d') :
    ‖consZeroVec w‖ = ‖w‖ :=
  norm_eq_of_hermInner_self_eq (hermInner_consZero w w)

private theorem consZero_sub {d' : ℕ} (w₁ w₂ : Cn d') :
    consZeroVec w₁ - consZeroVec w₂ = consZeroVec (w₁ - w₂) := by
  apply Cn.ext
  intro j
  cases j using Fin.cases <;> simp [consZeroVec]

private noncomputable def liftFun {d' : ℕ} (U' : Cn d' ≃ₗᵢ[ℂ] Cn d') (v : Cn (d' + 1)) :
    Cn (d' + 1) :=
  Cn.mk (Fin.cases (v 0) (U' (tailVec v)))

@[simp] private theorem liftFun_zero {d' : ℕ} (U' : Cn d' ≃ₗᵢ[ℂ] Cn d') (v : Cn (d' + 1)) :
    liftFun U' v 0 = v 0 := rfl

@[simp] private theorem liftFun_succ {d' : ℕ} (U' : Cn d' ≃ₗᵢ[ℂ] Cn d') (v : Cn (d' + 1))
    (k : Fin d') :
    liftFun U' v k.succ = U' (tailVec v) k := rfl

private theorem tailVec_add {d' : ℕ} (v₁ v₂ : Cn (d' + 1)) :
    tailVec (v₁ + v₂) = tailVec v₁ + tailVec v₂ := by
  apply Cn.ext
  intro k
  rfl

private theorem tailVec_smul {d' : ℕ} (c : ℂ) (v : Cn (d' + 1)) :
    tailVec (c • v) = c • tailVec v := by
  apply Cn.ext
  intro k
  rfl

private theorem norm_liftFun {d' : ℕ} (U' : Cn d' ≃ₗᵢ[ℂ] Cn d') (v : Cn (d' + 1)) :
    ‖liftFun U' v‖ = ‖v‖ := by
  apply norm_eq_of_hermInner_self_eq
  have h1 : hermInner (liftFun U' v) (liftFun U' v) =
      v 0 * conj (v 0) + hermInner (U' (tailVec v)) (U' (tailVec v)) := by
    simp [hermInner, Fin.sum_univ_succ]
  rw [h1, hermInner_map_equiv U']
  simp [hermInner, tailVec, Fin.sum_univ_succ]

private noncomputable def liftUnitary {d' : ℕ} (U' : Cn d' ≃ₗᵢ[ℂ] Cn d') :
    Cn (d' + 1) ≃ₗᵢ[ℂ] Cn (d' + 1) where
  toFun := liftFun U'
  map_add' v₁ v₂ := by
    apply Cn.ext
    intro j
    cases j using Fin.cases with
    | zero => simp
    | succ k => simp [tailVec_add, map_add]
  map_smul' c v := by
    apply Cn.ext
    intro j
    cases j using Fin.cases with
    | zero => simp
    | succ k => simp [tailVec_smul, map_smul]
  invFun := liftFun U'.symm
  left_inv v := by
    apply Cn.ext
    intro j
    cases j using Fin.cases with
    | zero => simp
    | succ k => simp [tailVec]
  right_inv v := by
    apply Cn.ext
    intro j
    cases j using Fin.cases with
    | zero => simp
    | succ k => simp [tailVec]
  norm_map' := norm_liftFun U'

@[simp] private theorem liftUnitary_apply {d' : ℕ} (U' : Cn d' ≃ₗᵢ[ℂ] Cn d') (v : Cn (d' + 1)) :
    liftUnitary U' v = liftFun U' v := rfl

private theorem liftUnitary_e0 {d' : ℕ} (U' : Cn d' ≃ₗᵢ[ℂ] Cn d') :
    liftUnitary U' (Cn.e 0) = Cn.e 0 := by
  have htail : tailVec (Cn.e 0 : Cn (d' + 1)) = 0 := by
    apply Cn.ext; intro k; simp [tailVec]
  apply Cn.ext
  intro j
  cases j using Fin.cases with
  | zero => simp
  | succ k => simp [htail]

private theorem liftUnitary_consZero {d' : ℕ} (U' : Cn d' ≃ₗᵢ[ℂ] Cn d') (w : Cn d') :
    liftUnitary U' (consZeroVec w) = consZeroVec (U' w) := by
  apply Cn.ext
  intro j
  cases j using Fin.cases with
  | zero => simp [consZeroVec]
  | succ k =>
    simp only [liftUnitary_apply, liftFun_succ, tailVec_consZero]
    rfl

/-- [c87:lem:3.5] Approximate Gram matching: if `|⟨E_i, E_j⟩ - ⟨F_i, F_j⟩| ≤ δ` for `p` vectors in `ℂ^d`, there is a unitary `U` on `ℂ^d` with `‖E_i - U F_i‖ ≤ 4^p √δ`. -/
theorem lem35 {p d : ℕ} (E F : Fin p → Cn d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hGram : ∀ i j : Fin p, ‖hermInner (E i) (E j) - hermInner (F i) (F j)‖ ≤ δ) :
    ∃ U : Cn d ≃ₗᵢ[ℂ] Cn d, ∀ i : Fin p, ‖E i - U (F i)‖ ≤ (4 : ℝ) ^ p * Real.sqrt δ := by
  revert d E F δ hδ hGram
  induction p with
  | zero =>
    intro d E F δ _ _
    exact ⟨LinearIsometryEquiv.refl ℂ (Cn d), fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro d E F δ hδ hGram
    rcases m with _ | m'
    · have step1 : ∃ U : Cn d ≃ₗᵢ[ℂ] Cn d,
          ∀ i : Fin 1, ‖E i - U (F i)‖ ≤ (4 : ℝ) ^ (1 : ℕ) * Real.sqrt δ := by
        have hsq : |‖E 0‖ ^ 2 - ‖F 0‖ ^ 2| ≤ δ := abs_norm_sq_sub_le (hGram 0 0)
        have hdiff : |‖E 0‖ - ‖F 0‖| ≤ Real.sqrt δ :=
          abs_sub_le_sqrt_of_sq_sub_le (norm_nonneg _) (norm_nonneg _) hsq
        have hsqrt_le : Real.sqrt δ ≤ (4 : ℝ) ^ (1 : ℕ) * Real.sqrt δ := by
          have : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
          linarith
        by_cases hE0 : E 0 = 0
        · refine ⟨LinearIsometryEquiv.refl ℂ (Cn d), fun i => ?_⟩
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          have hnorm : ‖E 0 - (LinearIsometryEquiv.refl ℂ (Cn d)) (F 0)‖ = |‖E 0‖ - ‖F 0‖| := by
            simp [hE0, abs_of_nonneg (norm_nonneg (F 0))]
          rw [hnorm]
          exact hdiff.trans hsqrt_le
        · by_cases hF0 : F 0 = 0
          · refine ⟨LinearIsometryEquiv.refl ℂ (Cn d), fun i => ?_⟩
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi
            have hnorm : ‖E 0 - (LinearIsometryEquiv.refl ℂ (Cn d)) (F 0)‖ = |‖E 0‖ - ‖F 0‖| := by
              simp [hF0, abs_of_nonneg (norm_nonneg (E 0))]
            rw [hnorm]
            exact hdiff.trans hsqrt_le
          · rcases d with _ | d'
            · exact False.elim (hE0 (Cn.ext fun j => Fin.elim0 j))
            · let rE : ℝ := ‖E 0‖
              let rF : ℝ := ‖F 0‖
              have hrE : 0 < rE := norm_pos_iff.mpr hE0
              have hrF : 0 < rF := norm_pos_iff.mpr hF0
              let e : Cn (d' + 1) := ((rE⁻¹ : ℝ) : ℂ) • E 0
              let f : Cn (d' + 1) := ((rF⁻¹ : ℝ) : ℂ) • F 0
              have he : ‖e‖ = 1 := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrE)]
                exact inv_mul_cancel₀ hrE.ne'
              have hf : ‖f‖ = 1 := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrF)]
                exact inv_mul_cancel₀ hrF.ne'
              obtain ⟨ΦE, hΦE⟩ := exists_unitary_e0 e he
              obtain ⟨ΦF, hΦF⟩ := exists_unitary_e0 f hf
              let U : Cn (d' + 1) ≃ₗᵢ[ℂ] Cn (d' + 1) := ΦF.symm.trans ΦE
              have hUf : U f = e := by
                change ΦE (ΦF.symm f) = e
                rw [← hΦF, LinearIsometryEquiv.symm_apply_apply, hΦE]
              have hE_eq : E 0 = (rE : ℂ) • e := by
                simp [e, smul_smul, mul_inv_cancel₀ hrE.ne']
              have hF_eq : F 0 = (rF : ℂ) • f := by
                simp [f, smul_smul, mul_inv_cancel₀ hrF.ne']
              refine ⟨U, fun i => ?_⟩
              have hi : i = 0 := Subsingleton.elim i 0
              subst hi
              have hsub : E 0 - U (F 0) = ((rE - rF : ℝ) : ℂ) • e := by
                rw [hE_eq, hF_eq, map_smul, hUf, Complex.ofReal_sub, sub_smul]
              have hnorm : ‖E 0 - U (F 0)‖ = |rE - rF| := by
                rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, he, mul_one]
              rw [hnorm]
              exact hdiff.trans hsqrt_le
      exact step1
    · let p1 := m' + 1
      have step2 (hSmall : ∀ i : Fin (p1 + 1), ‖F i‖ ^ 2 ≤ 2 * δ) :
          ∃ U : Cn d ≃ₗᵢ[ℂ] Cn d,
            ∀ i : Fin (p1 + 1), ‖E i - U (F i)‖ ≤ (4 : ℝ) ^ (p1 + 1) * Real.sqrt δ := by
        refine ⟨LinearIsometryEquiv.refl ℂ (Cn d), fun i => ?_⟩
        have hF_le : ‖F i‖ ≤ Real.sqrt 2 * Real.sqrt δ := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) δ, ← Real.sqrt_sq (norm_nonneg (F i))]
          exact Real.sqrt_le_sqrt (hSmall i)
        have hE_sq : ‖E i‖ ^ 2 ≤ 3 * δ := by
          have habs := abs_norm_sq_sub_le (hGram i i)
          have h1 : ‖E i‖ ^ 2 - ‖F i‖ ^ 2 ≤ δ := (le_abs_self _).trans habs
          linarith [hSmall i]
        have hE_le : ‖E i‖ ≤ Real.sqrt 3 * Real.sqrt δ := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) δ, ← Real.sqrt_sq (norm_nonneg (E i))]
          exact Real.sqrt_le_sqrt hE_sq
        have htri : ‖E i - F i‖ ≤ (Real.sqrt 3 + Real.sqrt 2) * Real.sqrt δ := by
          calc ‖E i - F i‖ ≤ ‖E i‖ + ‖F i‖ := norm_sub_le _ _
            _ ≤ Real.sqrt 3 * Real.sqrt δ + Real.sqrt 2 * Real.sqrt δ := add_le_add hE_le hF_le
            _ = (Real.sqrt 3 + Real.sqrt 2) * Real.sqrt δ := by ring
        have hs2 : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        have hs3 : Real.sqrt 3 ≤ 2 := by
          calc Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ (p1 + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos p1)
        have hcoef : Real.sqrt 3 + Real.sqrt 2 ≤ (4 : ℝ) ^ (p1 + 1) := by linarith
        simpa using htri.trans (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg δ))
      by_cases hSmall : ∀ i : Fin (p1 + 1), ‖F i‖ ^ 2 ≤ 2 * δ
      · exact step2 hSmall
      · have step3 : ∃ σ : Equiv.Perm (Fin (p1 + 1)),
            let E' := E ∘ σ
            let F' := F ∘ σ
            let b := ‖F' 0‖ ^ 2
            let a := ‖E' 0‖ ^ 2
            2 * δ < b ∧ (∀ i, ‖F' i‖ ^ 2 ≤ b) ∧ |a - b| ≤ δ ∧ δ < a ∧
            (∀ i j, ‖hermInner (E' i) (E' j) - hermInner (F' i) (F' j)‖ ≤ δ) ∧
            (∀ i, ‖hermInner (E' i) (E' 0) - hermInner (F' i) (F' 0)‖ ≤ δ) ∧
            (∀ i, ‖hermInner (F' i) (F' 0)‖ ≤ b) ∧
            (∀ i, ‖hermInner (E' i) (E' 0)‖ ≤ Real.sqrt ((b + δ) * a)) := by
          obtain ⟨iw, hiw_not⟩ := not_forall.mp hSmall
          have hiw : 2 * δ < ‖F iw‖ ^ 2 := lt_of_not_ge hiw_not
          obtain ⟨i₀, _, hi₀_max⟩ :=
            Finset.exists_max_image Finset.univ (fun i : Fin (p1 + 1) => ‖F i‖ ^ 2)
              Finset.univ_nonempty
          let σ : Equiv.Perm (Fin (p1 + 1)) := Equiv.swap 0 i₀
          have hσ0 : σ 0 = i₀ := Equiv.swap_apply_left 0 i₀
          let E' : Fin (p1 + 1) → Cn d := E ∘ σ
          let F' : Fin (p1 + 1) → Cn d := F ∘ σ
          let b : ℝ := ‖F' 0‖ ^ 2
          let a : ℝ := ‖E' 0‖ ^ 2
          have hb_gt : 2 * δ < b := by
            change 2 * δ < ‖F (σ 0)‖ ^ 2
            rw [hσ0]
            exact lt_of_lt_of_le hiw (hi₀_max iw (Finset.mem_univ iw))
          have hb_max : ∀ i : Fin (p1 + 1), ‖F' i‖ ^ 2 ≤ b := by
            intro i
            change ‖F (σ i)‖ ^ 2 ≤ ‖F (σ 0)‖ ^ 2
            rw [hσ0]
            exact hi₀_max (σ i) (Finset.mem_univ _)
          have hab : |a - b| ≤ δ := abs_norm_sq_sub_le (hGram (σ 0) (σ 0))
          have ha_gt : δ < a := by
            have h1 : -δ ≤ a - b := (abs_le.mp hab).1
            linarith
          have hb_nonneg : 0 ≤ b := by positivity
          have ha_nonneg : 0 ≤ a := by positivity
          refine ⟨σ, hb_gt, hb_max, hab, ha_gt, fun i j => hGram (σ i) (σ j),
            fun i => hGram (σ i) (σ 0), ?_, ?_⟩
          · intro i
            have hFi : ‖F' i‖ ≤ Real.sqrt b := by
              rw [← Real.sqrt_sq (norm_nonneg (F' i))]
              exact Real.sqrt_le_sqrt (hb_max i)
            have hF0 : ‖F' 0‖ = Real.sqrt b := (Real.sqrt_sq (norm_nonneg (F' 0))).symm
            calc ‖hermInner (F' i) (F' 0)‖ ≤ ‖F' i‖ * ‖F' 0‖ := norm_hermInner_le _ _
              _ ≤ Real.sqrt b * Real.sqrt b := by
                  rw [hF0]
                  exact mul_le_mul_of_nonneg_right hFi (Real.sqrt_nonneg b)
              _ = b := Real.mul_self_sqrt hb_nonneg
          · intro i
            have hEi_sq : ‖E' i‖ ^ 2 ≤ b + δ := by
              have h1 : ‖E' i‖ ^ 2 - ‖F' i‖ ^ 2 ≤ δ :=
                (le_abs_self _).trans (abs_norm_sq_sub_le (hGram (σ i) (σ i)))
              linarith [hb_max i]
            have hEi : ‖E' i‖ ≤ Real.sqrt (b + δ) := by
              rw [← Real.sqrt_sq (norm_nonneg (E' i))]
              exact Real.sqrt_le_sqrt hEi_sq
            have hE0 : ‖E' 0‖ = Real.sqrt a := (Real.sqrt_sq (norm_nonneg (E' 0))).symm
            calc ‖hermInner (E' i) (E' 0)‖ ≤ ‖E' i‖ * ‖E' 0‖ := norm_hermInner_le _ _
              _ ≤ Real.sqrt (b + δ) * Real.sqrt a := by
                  rw [hE0]
                  exact mul_le_mul_of_nonneg_right hEi (Real.sqrt_nonneg a)
              _ = Real.sqrt ((b + δ) * a) := (Real.sqrt_mul (by linarith) a).symm
        obtain ⟨σ, hb_gt, hb_max, hab, ha_gt, hGram', hxy, hy_le, hx_le⟩ := step3
        let E' : Fin (p1 + 1) → Cn d := E ∘ σ
        let F' : Fin (p1 + 1) → Cn d := F ∘ σ
        let b : ℝ := ‖F' 0‖ ^ 2
        let a : ℝ := ‖E' 0‖ ^ 2
        let x : Fin (p1 + 1) → ℂ := fun i => hermInner (E' i) (E' 0)
        let y : Fin (p1 + 1) → ℂ := fun i => hermInner (F' i) (F' 0)
        let P : Fin (p1 + 1) → Cn d := fun i => E' i - (x i / (a : ℂ)) • E' 0
        let Q : Fin (p1 + 1) → Cn d := fun i => F' i - (y i / (b : ℂ)) • F' 0
        have ha_pos : 0 < a := by linarith
        have hb_pos : 0 < b := by linarith
        have haC_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
        have hbC_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
        have step4 :
            (∀ i, hermInner (P i) (E' 0) = 0) ∧
            (∀ i, hermInner (Q i) (F' 0) = 0) ∧
            (∀ i j, hermInner (P i) (P j) = hermInner (E' i) (E' j) - x i * conj (x j) / (a : ℂ)) ∧
            (∀ i j, hermInner (Q i) (Q j) = hermInner (F' i) (F' j) - y i * conj (y j) / (b : ℂ)) := by
          have hPE0 : ∀ i, hermInner (P i) (E' 0) = 0 := by
            intro i
            have ha_self : hermInner (E' 0) (E' 0) = (a : ℂ) := by
              rw [hermInner_self]; simp [a]
            calc hermInner (P i) (E' 0)
                = x i - (x i / (a : ℂ)) * hermInner (E' 0) (E' 0) := by
                    simp [P, x, hermInner_sub_left, hermInner_smul_left]
              _ = x i - (x i / (a : ℂ)) * (a : ℂ) := by rw [ha_self]
              _ = 0 := by rw [div_mul_cancel₀ _ haC_ne, sub_self]
          have hQF0 : ∀ i, hermInner (Q i) (F' 0) = 0 := by
            intro i
            have hb_self : hermInner (F' 0) (F' 0) = (b : ℂ) := by
              rw [hermInner_self]; simp [b]
            calc hermInner (Q i) (F' 0)
                = y i - (y i / (b : ℂ)) * hermInner (F' 0) (F' 0) := by
                    simp [Q, y, hermInner_sub_left, hermInner_smul_left]
              _ = y i - (y i / (b : ℂ)) * (b : ℂ) := by rw [hb_self]
              _ = 0 := by rw [div_mul_cancel₀ _ hbC_ne, sub_self]
          refine ⟨hPE0, hQF0, ?_, ?_⟩
          · intro i j
            calc hermInner (P i) (P j)
                = hermInner (P i) (E' j) - conj (x j / (a : ℂ)) * hermInner (P i) (E' 0) := by
                    simp [P, hermInner_sub_right, hermInner_smul_right]
              _ = hermInner (P i) (E' j) := by rw [hPE0 i, mul_zero, sub_zero]
              _ = hermInner (E' i) (E' j) - (x i / (a : ℂ)) * hermInner (E' 0) (E' j) := by
                    simp [P, hermInner_sub_left, hermInner_smul_left]
              _ = hermInner (E' i) (E' j) - x i * conj (x j) / (a : ℂ) := by
                    rw [← conj_hermInner (E' j) (E' 0)]
                    change hermInner (E' i) (E' j) - (x i / (a : ℂ)) * conj (x j) = _
                    ring
          · intro i j
            calc hermInner (Q i) (Q j)
                = hermInner (Q i) (F' j) - conj (y j / (b : ℂ)) * hermInner (Q i) (F' 0) := by
                    simp [Q, hermInner_sub_right, hermInner_smul_right]
              _ = hermInner (Q i) (F' j) := by rw [hQF0 i, mul_zero, sub_zero]
              _ = hermInner (F' i) (F' j) - (y i / (b : ℂ)) * hermInner (F' 0) (F' j) := by
                    simp [Q, hermInner_sub_left, hermInner_smul_left]
              _ = hermInner (F' i) (F' j) - y i * conj (y j) / (b : ℂ) := by
                    rw [← conj_hermInner (F' j) (F' 0)]
                    change hermInner (F' i) (F' j) - (y i / (b : ℂ)) * conj (y j) = _
                    ring
        have step5 : ∀ i j : Fin (p1 + 1),
            ‖x i * conj (x j) / (a : ℂ) - y i * conj (y j) / (b : ℂ)‖ ≤ 4 * δ ∧
            ‖hermInner (P i) (P j) - hermInner (Q i) (Q j)‖ ≤ 5 * δ := by
          intro i j
          have hsplit : x i * conj (x j) / (a : ℂ) - y i * conj (y j) / (b : ℂ) =
              (x i * conj (x j) - y i * conj (y j)) / (b : ℂ) +
              x i * conj (x j) * ((b : ℂ) - (a : ℂ)) / ((a : ℂ) * (b : ℂ)) := by
            field_simp [haC_ne, hbC_ne]
            ring
          have hprod_id : x i * conj (x j) - y i * conj (y j) =
              (x i - y i) * conj (y j) + y i * conj (x j - y j) +
              (x i - y i) * conj (x j - y j) := by
            rw [map_sub]
            ring
          have hprod_norm : ‖x i * conj (x j) - y i * conj (y j)‖ ≤ 2 * b * δ + δ ^ 2 := by
            have h1 : ‖(x i - y i) * conj (y j)‖ ≤ δ * b := by
              rw [norm_mul, RCLike.norm_conj]
              exact mul_le_mul (hxy i) (hy_le j) (norm_nonneg _) hδ
            have h2 : ‖y i * conj (x j - y j)‖ ≤ b * δ := by
              rw [norm_mul, RCLike.norm_conj]
              exact mul_le_mul (hy_le i) (hxy j) (norm_nonneg _) hb_pos.le
            have h3 : ‖(x i - y i) * conj (x j - y j)‖ ≤ δ * δ := by
              rw [norm_mul, RCLike.norm_conj]
              exact mul_le_mul (hxy i) (hxy j) (norm_nonneg _) hδ
            rw [hprod_id]
            calc ‖(x i - y i) * conj (y j) + y i * conj (x j - y j) +
                  (x i - y i) * conj (x j - y j)‖
                ≤ ‖(x i - y i) * conj (y j) + y i * conj (x j - y j)‖ +
                  ‖(x i - y i) * conj (x j - y j)‖ := norm_add_le _ _
              _ ≤ ‖(x i - y i) * conj (y j)‖ + ‖y i * conj (x j - y j)‖ +
                  ‖(x i - y i) * conj (x j - y j)‖ := by linarith [norm_add_le ((x i - y i) * conj (y j)) (y i * conj (x j - y j))]
              _ ≤ δ * b + b * δ + δ * δ := by linarith
              _ = 2 * b * δ + δ ^ 2 := by ring
          have hterm1 : ‖(x i * conj (x j) - y i * conj (y j)) / (b : ℂ)‖ ≤
              (2 * b * δ + δ ^ 2) / b := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
            exact div_le_div_of_nonneg_right hprod_norm hb_pos.le
          have hxx_le : ‖x i * conj (x j)‖ ≤ (b + δ) * a := by
            rw [norm_mul, RCLike.norm_conj]
            calc ‖x i‖ * ‖x j‖
                ≤ Real.sqrt ((b + δ) * a) * Real.sqrt ((b + δ) * a) :=
                  mul_le_mul (hx_le i) (hx_le j) (norm_nonneg _) (Real.sqrt_nonneg _)
              _ = (b + δ) * a := Real.mul_self_sqrt (by positivity)
          have hba_le : ‖(b : ℂ) - (a : ℂ)‖ ≤ δ := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
            exact hab
          have hterm2 : ‖x i * conj (x j) * ((b : ℂ) - (a : ℂ)) / ((a : ℂ) * (b : ℂ))‖ ≤
              (b + δ) * δ / b := by
            rw [norm_div, norm_mul, norm_mul (a : ℂ), Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha_pos, abs_of_pos hb_pos]
            have hnum : ‖x i * conj (x j)‖ * ‖(b : ℂ) - (a : ℂ)‖ ≤ (b + δ) * a * δ :=
              mul_le_mul hxx_le hba_le (norm_nonneg _) (by positivity)
            calc ‖x i * conj (x j)‖ * ‖(b : ℂ) - (a : ℂ)‖ / (a * b)
                ≤ (b + δ) * a * δ / (a * b) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ = (b + δ) * δ / b := by field_simp [ha_pos.ne', hb_pos.ne']
          have h4δ : ‖x i * conj (x j) / (a : ℂ) - y i * conj (y j) / (b : ℂ)‖ ≤ 4 * δ := by
            rw [hsplit]
            calc ‖(x i * conj (x j) - y i * conj (y j)) / (b : ℂ) +
                  x i * conj (x j) * ((b : ℂ) - (a : ℂ)) / ((a : ℂ) * (b : ℂ))‖
                ≤ ‖(x i * conj (x j) - y i * conj (y j)) / (b : ℂ)‖ +
                  ‖x i * conj (x j) * ((b : ℂ) - (a : ℂ)) / ((a : ℂ) * (b : ℂ))‖ := norm_add_le _ _
              _ ≤ (2 * b * δ + δ ^ 2) / b + (b + δ) * δ / b := add_le_add hterm1 hterm2
              _ = (3 * b * δ + 2 * δ ^ 2) / b := by field_simp [hb_pos.ne']; ring
              _ ≤ 4 * δ := by
                  rw [div_le_iff₀ hb_pos]
                  nlinarith
          refine ⟨h4δ, ?_⟩
          have hPQ : hermInner (P i) (P j) - hermInner (Q i) (Q j) =
              (hermInner (E' i) (E' j) - hermInner (F' i) (F' j)) -
              (x i * conj (x j) / (a : ℂ) - y i * conj (y j) / (b : ℂ)) := by
            rw [step4.2.2.1 i j, step4.2.2.2 i j]
            ring
          rw [hPQ]
          calc ‖(hermInner (E' i) (E' j) - hermInner (F' i) (F' j)) -
                (x i * conj (x j) / (a : ℂ) - y i * conj (y j) / (b : ℂ))‖
              ≤ ‖hermInner (E' i) (E' j) - hermInner (F' i) (F' j)‖ +
                ‖x i * conj (x j) / (a : ℂ) - y i * conj (y j) / (b : ℂ)‖ := norm_sub_le _ _
            _ ≤ δ + 4 * δ := add_le_add (hGram' i j) h4δ
            _ = 5 * δ := by ring
        rcases d with _ | d'
        · exfalso
          have hE0 : E' 0 = 0 := Cn.ext fun j => Fin.elim0 j
          have ha0 : a = 0 := by simp [a, hE0]
          linarith
        · let sa : ℝ := Real.sqrt a
          let sb : ℝ := Real.sqrt b
          have hsa : 0 < sa := Real.sqrt_pos.mpr ha_pos
          have hsb : 0 < sb := Real.sqrt_pos.mpr hb_pos
          have hsa_eq : sa = ‖E' 0‖ := Real.sqrt_sq (norm_nonneg (E' 0))
          have hsb_eq : sb = ‖F' 0‖ := Real.sqrt_sq (norm_nonneg (F' 0))
          let e0 : Cn (d' + 1) := ((Real.sqrt a)⁻¹ : ℂ) • E' 0
          let f0 : Cn (d' + 1) := ((Real.sqrt b)⁻¹ : ℂ) • F' 0
          have he0 : ‖e0‖ = 1 := by
            change ‖(sa : ℂ)⁻¹ • E' 0‖ = 1
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsa,
              ← hsa_eq]
            exact inv_mul_cancel₀ hsa.ne'
          have hf0 : ‖f0‖ = 1 := by
            change ‖(sb : ℂ)⁻¹ • F' 0‖ = 1
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsb,
              ← hsb_eq]
            exact inv_mul_cancel₀ hsb.ne'
          have step6 : ∃ (ΦE ΦF : Cn (d' + 1) ≃ₗᵢ[ℂ] Cn (d' + 1))
              (P' Q' : Fin (p1 + 1) → Cn d') (U' : Cn d' ≃ₗᵢ[ℂ] Cn d'),
              ΦE (Cn.e 0) = e0 ∧
              ΦF (Cn.e 0) = f0 ∧
              (∀ i, ΦE (Cn.mk (Fin.cases 0 (P' i))) = P i) ∧
              (∀ i, ΦF (Cn.mk (Fin.cases 0 (Q' i))) = Q i) ∧
              (∀ k : Fin p1, ‖P' k.succ - U' (Q' k.succ)‖ ≤ (4 : ℝ) ^ p1 * Real.sqrt (5 * δ)) := by
            obtain ⟨ΦE, hΦE0⟩ := exists_unitary_e0 e0 he0
            obtain ⟨ΦF, hΦF0⟩ := exists_unitary_e0 f0 hf0
            let P' : Fin (p1 + 1) → Cn d' := fun i => tailVec (ΦE.symm (P i))
            let Q' : Fin (p1 + 1) → Cn d' := fun i => tailVec (ΦF.symm (Q i))
            have hP' : ∀ i, ΦE (consZeroVec (P' i)) = P i := by
              intro i
              have hv0 : (ΦE.symm (P i)) 0 = 0 := by
                rw [← hermInner_e0, ← hermInner_map_equiv ΦE, LinearIsometryEquiv.apply_symm_apply,
                  hΦE0]
                change hermInner (P i) ((sa : ℂ)⁻¹ • E' 0) = 0
                rw [hermInner_smul_right, step4.1 i, mul_zero]
              rw [consZero_tailVec hv0, LinearIsometryEquiv.apply_symm_apply]
            have hQ' : ∀ i, ΦF (consZeroVec (Q' i)) = Q i := by
              intro i
              have hv0 : (ΦF.symm (Q i)) 0 = 0 := by
                rw [← hermInner_e0, ← hermInner_map_equiv ΦF, LinearIsometryEquiv.apply_symm_apply,
                  hΦF0]
                change hermInner (Q i) ((sb : ℂ)⁻¹ • F' 0) = 0
                rw [hermInner_smul_right, step4.2.1 i, mul_zero]
              rw [consZero_tailVec hv0, LinearIsometryEquiv.apply_symm_apply]
            have hGramP' : ∀ k l : Fin p1,
                ‖hermInner (P' k.succ) (P' l.succ) - hermInner (Q' k.succ) (Q' l.succ)‖ ≤ 5 * δ := by
              intro k l
              have hPP : hermInner (P' k.succ) (P' l.succ) = hermInner (P k.succ) (P l.succ) := by
                rw [← hermInner_consZero, ← hermInner_map_equiv ΦE, hP' k.succ, hP' l.succ]
              have hQQ : hermInner (Q' k.succ) (Q' l.succ) = hermInner (Q k.succ) (Q l.succ) := by
                rw [← hermInner_consZero, ← hermInner_map_equiv ΦF, hQ' k.succ, hQ' l.succ]
              rw [hPP, hQQ]
              exact (step5 k.succ l.succ).2
            obtain ⟨U', hU'⟩ := ih (fun k => P' k.succ) (fun k => Q' k.succ) (by positivity) hGramP'
            exact ⟨ΦE, ΦF, P', Q', U', hΦE0, hΦF0, hP', hQ', hU'⟩
          obtain ⟨ΦE, ΦF, P', Q', U', hΦE0, hΦF0, hP', hQ', hU'⟩ := step6
          have step7 : ∃ U : Cn (d' + 1) ≃ₗᵢ[ℂ] Cn (d' + 1),
              U f0 = e0 ∧
              (∀ i, U (Q i) = ΦE (Cn.mk (Fin.cases 0 (U' (Q' i))))) ∧
              (∀ i, E' i - U (F' i) =
                (x i / (Real.sqrt a : ℂ) - y i / (Real.sqrt b : ℂ)) • e0 + (P i - U (Q i))) := by
            let U : Cn (d' + 1) ≃ₗᵢ[ℂ] Cn (d' + 1) := ΦF.symm.trans ((liftUnitary U').trans ΦE)
            have hUf0 : U f0 = e0 := by
              change ΦE (liftUnitary U' (ΦF.symm f0)) = e0
              rw [← hΦF0, LinearIsometryEquiv.symm_apply_apply, liftUnitary_e0, hΦE0]
            have hUQ : ∀ i, U (Q i) = ΦE (consZeroVec (U' (Q' i))) := by
              intro i
              change ΦE (liftUnitary U' (ΦF.symm (Q i))) = ΦE (consZeroVec (U' (Q' i)))
              rw [← hQ' i, LinearIsometryEquiv.symm_apply_apply]
              exact congrArg ΦE (liftUnitary_consZero U' (Q' i))
            refine ⟨U, hUf0, hUQ, fun i => ?_⟩
            have hsaC_ne : (sa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsa.ne'
            have hsbC_ne : (sb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsb.ne'
            have ha_sqC : (sa : ℂ) * (sa : ℂ) = (a : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha_pos.le]
            have hb_sqC : (sb : ℂ) * (sb : ℂ) = (b : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb_pos.le]
            have hE_proj : (x i / (sa : ℂ)) • e0 = (x i / (a : ℂ)) • E' 0 := by
              change (x i / (sa : ℂ)) • ((sa : ℂ)⁻¹ • E' 0) = (x i / (a : ℂ)) • E' 0
              rw [smul_smul]
              congr 1
              rw [← ha_sqC]
              field_simp [hsaC_ne]
            have hF_proj : (y i / (sb : ℂ)) • f0 = (y i / (b : ℂ)) • F' 0 := by
              change (y i / (sb : ℂ)) • ((sb : ℂ)⁻¹ • F' 0) = (y i / (b : ℂ)) • F' 0
              rw [smul_smul]
              congr 1
              rw [← hb_sqC]
              field_simp [hsbC_ne]
            have hEi_eq : E' i = (x i / (sa : ℂ)) • e0 + P i := by
              simp [P, hE_proj]
            have hFi_eq : F' i = (y i / (sb : ℂ)) • f0 + Q i := by
              simp [Q, hF_proj]
            change E' i - U (F' i) = (x i / (sa : ℂ) - y i / (sb : ℂ)) • e0 + (P i - U (Q i))
            rw [hEi_eq, hFi_eq, map_add, map_smul, hUf0, sub_smul]
            abel
          obtain ⟨U, hUf0, hUQ, hDecomp⟩ := step7
          have step8 : ∀ i : Fin (p1 + 1),
              ‖x i / (Real.sqrt a : ℂ) - y i / (Real.sqrt b : ℂ)‖ ≤ 2 * Real.sqrt δ := by
            intro i
            change ‖x i / (sa : ℂ) - y i / (sb : ℂ)‖ ≤ 2 * Real.sqrt δ
            have hsaC_ne : (sa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsa.ne'
            have hsbC_ne : (sb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsb.ne'
            have hsplit8 : x i / (sa : ℂ) - y i / (sb : ℂ) =
                (x i - y i) / (sa : ℂ) + y i * (((sa⁻¹ - sb⁻¹ : ℝ)) : ℂ) := by
              push_cast
              field_simp [hsaC_ne, hsbC_ne]
              ring
            have hterm1 : ‖(x i - y i) / (sa : ℂ)‖ ≤ δ / sa := by
              rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsa]
              exact div_le_div_of_nonneg_right (hxy i) hsa.le
            have hinv_diff : sa⁻¹ - sb⁻¹ = (b - a) / (sa * sb * (sa + sb)) := by
              have hsum_ne : sa + sb ≠ 0 := by positivity
              have ha_sq : sa * sa = a := Real.mul_self_sqrt ha_pos.le
              have hb_sq : sb * sb = b := Real.mul_self_sqrt hb_pos.le
              field_simp [hsa.ne', hsb.ne', hsum_ne]
              nlinarith
            have hterm2 : ‖y i * (((sa⁻¹ - sb⁻¹ : ℝ)) : ℂ)‖ ≤ δ / sa := by
              have hden_pos : 0 < sa * sb * (sa + sb) := by positivity
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hinv_diff, abs_div,
                abs_of_pos hden_pos, abs_sub_comm]
              have hnum : ‖y i‖ * (|a - b| / (sa * sb * (sa + sb))) ≤
                  b * δ / (sa * sb * (sa + sb)) := by
                calc ‖y i‖ * (|a - b| / (sa * sb * (sa + sb)))
                    = ‖y i‖ * |a - b| / (sa * sb * (sa + sb)) := by ring
                  _ ≤ b * δ / (sa * sb * (sa + sb)) :=
                      div_le_div_of_nonneg_right
                        (mul_le_mul (hy_le i) hab (abs_nonneg _) hb_pos.le) hden_pos.le
              refine hnum.trans ?_
              rw [div_le_div_iff₀ hden_pos hsa]
              have hb_le : b ≤ sb * (sa + sb) := by
                have hb_sq : sb * sb = b := Real.mul_self_sqrt hb_pos.le
                have hsasb : 0 ≤ sa * sb := mul_nonneg hsa.le hsb.le
                linarith
              have hmul : b * (δ * sa) ≤ sb * (sa + sb) * (δ * sa) :=
                mul_le_mul_of_nonneg_right hb_le (mul_nonneg hδ hsa.le)
              linarith
            have h2δ_div : 2 * δ / sa ≤ 2 * Real.sqrt δ := by
              rw [div_le_iff₀ hsa]
              have hsqrt_le_sa : Real.sqrt δ ≤ sa := Real.sqrt_le_sqrt ha_gt.le
              have hδ_le : δ ≤ Real.sqrt δ * sa := by
                calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ).symm
                  _ ≤ Real.sqrt δ * sa :=
                      mul_le_mul_of_nonneg_left hsqrt_le_sa (Real.sqrt_nonneg δ)
              linarith
            rw [hsplit8]
            calc ‖(x i - y i) / (sa : ℂ) + y i * (((sa⁻¹ - sb⁻¹ : ℝ)) : ℂ)‖
                ≤ ‖(x i - y i) / (sa : ℂ)‖ + ‖y i * (((sa⁻¹ - sb⁻¹ : ℝ)) : ℂ)‖ := norm_add_le _ _
              _ ≤ δ / sa + δ / sa := add_le_add hterm1 hterm2
              _ = 2 * δ / sa := by ring
              _ ≤ 2 * Real.sqrt δ := h2δ_div
          have step9 : ∀ i : Fin (p1 + 1),
              ‖E' i - U (F' i)‖ ≤ (4 : ℝ) ^ (p1 + 1) * Real.sqrt δ := by
            intro i
            cases i using Fin.cases with
            | zero =>
              have hx0 : x 0 = (a : ℂ) := by
                change hermInner (E' 0) (E' 0) = (a : ℂ)
                rw [hermInner_self]; simp [a]
              have hy0 : y 0 = (b : ℂ) := by
                change hermInner (F' 0) (F' 0) = (b : ℂ)
                rw [hermInner_self]; simp [b]
              have hP0 : P 0 = 0 := by
                simp [P, hx0, div_self haC_ne]
              have hQ0 : Q 0 = 0 := by
                simp [Q, hy0, div_self hbC_ne]
              have hsa_div : (a : ℂ) / (sa : ℂ) = (sa : ℂ) := by
                have ha_sqC : (a : ℂ) = (sa : ℂ) * (sa : ℂ) := by
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha_pos.le]
                rw [ha_sqC, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hsa.ne')]
              have hsb_div : (b : ℂ) / (sb : ℂ) = (sb : ℂ) := by
                have hb_sqC : (b : ℂ) = (sb : ℂ) * (sb : ℂ) := by
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb_pos.le]
                rw [hb_sqC, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hsb.ne')]
              have h0_eq : E' 0 - U (F' 0) = ((sa - sb : ℝ) : ℂ) • e0 := by
                have hd0 := hDecomp 0
                change E' 0 - U (F' 0) = (x 0 / (sa : ℂ) - y 0 / (sb : ℂ)) • e0 + (P 0 - U (Q 0)) at hd0
                rw [hx0, hy0, hsa_div, hsb_div, hP0, hQ0, map_zero, sub_zero, add_zero,
                  ← Complex.ofReal_sub] at hd0
                exact hd0
              have hnorm0 : ‖E' 0 - U (F' 0)‖ = |sa - sb| := by
                rw [h0_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, he0, mul_one]
              have hsasb_le : |sa - sb| ≤ Real.sqrt δ := by
                apply abs_sub_le_sqrt_of_sq_sub_le hsa.le hsb.le
                rwa [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le]
              have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ (p1 + 1) :=
                one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
              rw [hnorm0]
              calc |sa - sb| ≤ Real.sqrt δ := hsasb_le
                _ = 1 * Real.sqrt δ := (one_mul _).symm
                _ ≤ (4 : ℝ) ^ (p1 + 1) * Real.sqrt δ :=
                    mul_le_mul_of_nonneg_right hpow1 (Real.sqrt_nonneg δ)
            | succ k =>
              have hPUQ : ‖P k.succ - U (Q k.succ)‖ ≤ (4 : ℝ) ^ p1 * Real.sqrt 5 * Real.sqrt δ := by
                have hdiff_eq : P k.succ - U (Q k.succ) =
                    ΦE (consZeroVec (P' k.succ - U' (Q' k.succ))) := by
                  have h1 : P k.succ = ΦE (consZeroVec (P' k.succ)) := (hP' k.succ).symm
                  have h2 : U (Q k.succ) = ΦE (consZeroVec (U' (Q' k.succ))) := hUQ k.succ
                  rw [h1, h2, ← map_sub, consZero_sub]
                rw [hdiff_eq, LinearIsometryEquiv.norm_map, norm_consZero]
                simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5) δ, mul_assoc] using hU' k
              have hhead : ‖(x k.succ / (Real.sqrt a : ℂ) - y k.succ / (Real.sqrt b : ℂ)) • e0‖ ≤
                  2 * Real.sqrt δ := by
                rw [norm_smul, he0, mul_one]
                exact step8 k.succ
              have htri : ‖E' k.succ - U (F' k.succ)‖ ≤
                  (2 + (4 : ℝ) ^ p1 * Real.sqrt 5) * Real.sqrt δ := by
                rw [hDecomp k.succ]
                calc ‖(x k.succ / (Real.sqrt a : ℂ) - y k.succ / (Real.sqrt b : ℂ)) • e0 +
                      (P k.succ - U (Q k.succ))‖
                    ≤ ‖(x k.succ / (Real.sqrt a : ℂ) - y k.succ / (Real.sqrt b : ℂ)) • e0‖ +
                      ‖P k.succ - U (Q k.succ)‖ := norm_add_le _ _
                  _ ≤ 2 * Real.sqrt δ + (4 : ℝ) ^ p1 * Real.sqrt 5 * Real.sqrt δ :=
                      add_le_add hhead hPUQ
                  _ = (2 + (4 : ℝ) ^ p1 * Real.sqrt 5) * Real.sqrt δ := by ring
              have hs5 : Real.sqrt 5 ≤ 3 := by
                calc Real.sqrt 5 ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
                  _ = 3 := Real.sqrt_sq (by norm_num)
              have hpow_ge : (4 : ℝ) ≤ (4 : ℝ) ^ p1 := by
                simpa [p1] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos m')
              have hmul5 : (4 : ℝ) ^ p1 * Real.sqrt 5 ≤ (4 : ℝ) ^ p1 * 3 :=
                mul_le_mul_of_nonneg_left hs5 (by positivity)
              have hpow_succ : (4 : ℝ) ^ (p1 + 1) = (4 : ℝ) ^ p1 * 4 := pow_succ (4 : ℝ) p1
              have hcoef : 2 + (4 : ℝ) ^ p1 * Real.sqrt 5 ≤ (4 : ℝ) ^ (p1 + 1) := by linarith
              exact htri.trans (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg δ))
          refine ⟨U, fun j => ?_⟩
          simpa [E', F', Function.comp_apply] using step9 (σ.symm j)

end Catlin.C87
