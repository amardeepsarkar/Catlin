import Catlin.C87.W7a2.EnvelopePrinted
import Catlin.Cited.CompactBounded
import Catlin.Cited.LeibnizWirtinger
import Catlin.Standard.Polynomials.PolyIdentity
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ENNReal ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

/-! ### Private helpers for `envelopeCounterexample` -/

private theorem real_geom_tail_id (a t : ℝ) (ht : 1 - a * t ≠ 0) :
    ∀ k : ℕ, t / (1 - a * t) =
      (∑ j ∈ Finset.Icc 1 k, a ^ (j - 1) * t ^ j) + t ^ (k + 1) * (a ^ k / (1 - a * t))
  | 0 => by simp [div_eq_mul_inv]
  | k + 1 => by
    rw [real_geom_tail_id a t ht k, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp only [Nat.add_sub_cancel]
    have hrem : t ^ (k + 1) * (a ^ k / (1 - a * t)) =
        a ^ k * t ^ (k + 1) + t ^ (k + 1 + 1) * (a ^ (k + 1) / (1 - a * t)) := by
      field_simp [ht]
      ring
    linarith

private theorem nat_prod_range_add_one (k : ℕ) :
    (∏ j ∈ Finset.range k, (j + 1)) = Nat.factorial k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private theorem nat_pow_le_factorial_sq (k : ℕ) : k ^ k ≤ (Nat.factorial k) ^ 2 := by
  have h1 : (∏ j ∈ Finset.range k, (j + 1)) = Nat.factorial k := nat_prod_range_add_one k
  have h2 : (∏ j ∈ Finset.range k, (k - j)) = Nat.factorial k := by
    have href := Finset.prod_range_reflect (fun j => j + 1) k
    rw [h1] at href
    refine Eq.trans ?_ href
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    omega
  calc k ^ k = ∏ _j ∈ Finset.range k, k := by simp
    _ ≤ ∏ j ∈ Finset.range k, ((j + 1) * (k - j)) := by
      refine Finset.prod_le_prod fun j hj => ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      zify [hjlt.le]
      nlinarith
    _ = (∏ j ∈ Finset.range k, (j + 1)) * (∏ j ∈ Finset.range k, (k - j)) :=
      Finset.prod_mul_distrib
    _ = (Nat.factorial k) ^ 2 := by rw [h1, h2, sq]

private theorem normSq_z1_contDiff :
    ContDiff ℝ ∞ (fun z : Cn 2 => ‖z 1‖ ^ 2) := by
  let re1 : Cn 2 →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  let im1 : Cn 2 →L[ℝ] ℝ :=
    Complex.imCLM.comp ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  have heq : (fun z : Cn 2 => ‖z 1‖ ^ 2) = fun z => re1 z ^ 2 + im1 z ^ 2 := by
    funext z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    rfl
  rw [heq]
  exact (re1.contDiff.pow 2).add (im1.contDiff.pow 2)

private theorem hasFDerivAt_normSq_z1_zero :
    HasFDerivAt (fun z : Cn 2 => ‖z 1‖ ^ 2) (0 : Cn 2 →L[ℝ] ℝ) 0 := by
  let re1 : Cn 2 →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  let im1 : Cn 2 →L[ℝ] ℝ :=
    Complex.imCLM.comp ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  have heq : (fun z : Cn 2 => ‖z 1‖ ^ 2) = fun z => re1 z * re1 z + im1 z * im1 z := by
    funext z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rfl
  rw [heq]
  have hre : HasFDerivAt (fun z => re1 z * re1 z) (0 : Cn 2 →L[ℝ] ℝ) 0 := by
    have h := (re1.hasFDerivAt (x := (0 : Cn 2))).mul (re1.hasFDerivAt (x := (0 : Cn 2)))
    have h0 : re1 0 • re1 + re1 0 • re1 = (0 : Cn 2 →L[ℝ] ℝ) := by simp [re1]
    rw [h0] at h
    exact h
  have him : HasFDerivAt (fun z => im1 z * im1 z) (0 : Cn 2 →L[ℝ] ℝ) 0 := by
    have h := (im1.hasFDerivAt (x := (0 : Cn 2))).mul (im1.hasFDerivAt (x := (0 : Cn 2)))
    have h0 : im1 0 • im1 + im1 0 • im1 = (0 : Cn 2 →L[ℝ] ℝ) := by simp [im1]
    rw [h0] at h
    exact h
  have hadd := hre.add him
  have h0 : (0 : Cn 2 →L[ℝ] ℝ) + 0 = 0 := add_zero 0
  rw [h0] at hadd
  exact hadd

private theorem poly_toFn_zmono_0_j (j : ℕ) (z : Cn 2) :
    Poly.toFn (Poly.zmono ![0, j] ![0, j] : Poly (Fin 2)) z = (z 1) ^ j * conj (z 1) ^ j := by
  rw [Poly.toFn, Poly.zeval_mono]
  simp [Fin.prod_univ_two]

private theorem poly_toFn_z0_add_zbar0 (z : Cn 2) :
    Poly.toFn (Poly.z (0 : Fin 2) + Poly.zbar (0 : Fin 2)) z = ((2 * (z 0).re : ℝ) : ℂ) := by
  rw [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar, Complex.add_conj]

private theorem zcoeff_z0_add_zbar0_ne_zero_k {k : ℕ} (hk : 1 ≤ k) :
    Poly.zcoeff (Poly.z (0 : Fin 2) + Poly.zbar (0 : Fin 2)) ![0, k] ![0, k] = 0 := by
  change (MvPolynomial.X (Sum.inl (0 : Fin 2)) + MvPolynomial.X (Sum.inr (0 : Fin 2)) :
      Poly (Fin 2)).coeff (Poly.biIdx ![0, k] ![0, k]) = 0
  rw [AddMonoidAlgebra.coeff_add]
  change (MvPolynomial.X (Sum.inl (0 : Fin 2)) : Poly (Fin 2)).coeff (Poly.biIdx ![0, k] ![0, k]) +
      (MvPolynomial.X (Sum.inr (0 : Fin 2)) : Poly (Fin 2)).coeff (Poly.biIdx ![0, k] ![0, k]) = 0
  rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  have h1 : Finsupp.single (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) 1 ≠
      Poly.biIdx ![0, k] ![0, k] := by
    intro h
    have hv := congrArg (fun d : (Fin 2 ⊕ Fin 2) →₀ ℕ => d (Sum.inl (1 : Fin 2))) h
    simp [Poly.biIdx_inl] at hv
    omega
  have h2 : Finsupp.single (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2) 1 ≠
      Poly.biIdx ![0, k] ![0, k] := by
    intro h
    have hv := congrArg (fun d : (Fin 2 ⊕ Fin 2) →₀ ℕ => d (Sum.inl (1 : Fin 2))) h
    simp [Poly.biIdx_inl] at hv
    omega
  simp only [h1, h2, ↓reduceIte, add_zero]

private noncomputable def R1Poly (a : ℝ) (k : ℕ) : Poly (Fin 2) :=
  ∑ j ∈ Finset.Icc 1 k,
    MvPolynomial.C ((a ^ (j - 1) : ℝ) : ℂ) * Poly.zmono ![0, j] ![0, j]

private theorem R1Poly_toFn (a : ℝ) (k : ℕ) (z : Cn 2) :
    Poly.toFn (R1Poly a k) z =
      ∑ j ∈ Finset.Icc 1 k, ((a ^ (j - 1) : ℝ) : ℂ) * ((z 1) ^ j * conj (z 1) ^ j) := by
  unfold R1Poly
  rw [Poly.toFn]
  simp only [Poly.zeval, map_sum, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact poly_toFn_zmono_0_j j z

private theorem zcoeff_R1Poly_eq (a : ℝ) (k : ℕ) (α β : Fin 2 → ℕ) :
    Poly.zcoeff (R1Poly a k) α β =
      ∑ j ∈ Finset.Icc 1 k,
        if ![0, j] = α ∧ ![0, j] = β then ((a ^ (j - 1) : ℝ) : ℂ) else 0 := by
  unfold R1Poly Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.coeff_C_mul]
  change ((a ^ (j - 1) : ℝ) : ℂ) * Poly.zcoeff (Poly.zmono ![0, j] ![0, j] : Poly (Fin 2)) α β = _
  rw [Poly.zcoeff_zmono]
  split_ifs <;> simp

private theorem zcoeff_R1Poly_pure_hol_zero (a : ℝ) (k : ℕ) (α : Fin 2 → ℕ) :
    Poly.zcoeff (R1Poly a k) α 0 = 0 := by
  rw [zcoeff_R1Poly_eq]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hne : ¬ (![0, j] = α ∧ ![0, j] = (0 : Fin 2 → ℕ)) := by
    rintro ⟨_, h0⟩
    have hv := congrFun h0 (1 : Fin 2)
    simp at hv
    omega
  simp only [hne, ↓reduceIte]

private theorem zcoeff_R1Poly_diag (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Poly.zcoeff (R1Poly a k) ![0, k] ![0, k] = ((a ^ (k - 1) : ℝ) : ℂ) := by
  rw [zcoeff_R1Poly_eq]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have hne : ¬ (![0, j] = ![0, k] ∧ ![0, j] = ![0, k]) := by
      rintro ⟨h1, _⟩
      have hv := congrFun h1 (1 : Fin 2)
      simp at hv
      exact hjk hv
    simp only [hne, ↓reduceIte]
  · intro hkmem
    exact False.elim (hkmem (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩))

private theorem R1_cplx_decomp {a : ℝ} (k : ℕ) {z : Cn 2} (hz : a * ‖z 1‖ ^ 2 < 1) :
    cplx (fun w : Cn 2 => ‖w 1‖ ^ 2 / (1 - a * ‖w 1‖ ^ 2)) z =
      Poly.toFn (R1Poly a k) z +
        Poly.toFn (Poly.zmono ![0, k + 1] ![0, k + 1] : Poly (Fin 2)) z *
          (((a ^ k : ℝ) : ℂ) / ((1 - a * ‖z 1‖ ^ 2 : ℝ) : ℂ)) := by
  have hne : 1 - a * ‖z 1‖ ^ 2 ≠ 0 := by linarith
  have hreal := real_geom_tail_id a (‖z 1‖ ^ 2) hne k
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hreal
  change cplx (fun w : Cn 2 => ‖w 1‖ ^ 2 / (1 - a * ‖w 1‖ ^ 2)) z = _
  simp only [cplx]
  rw [hc, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div]
  rw [R1Poly_toFn, poly_toFn_zmono_0_j]
  have hzz : ((‖z 1‖ ^ 2 : ℝ) : ℂ) = z 1 * conj (z 1) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpow : ∀ m : ℕ, ((‖z 1‖ ^ 2 : ℝ) : ℂ) ^ m = (z 1) ^ m * conj (z 1) ^ m := fun m => by
    rw [hzz, mul_pow]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow (‖z 1‖ ^ 2) j, hpow j]
  · rw [Complex.ofReal_pow, hpow (k + 1)]

private theorem wirt_R1_at_zero (a : ℝ) (α β : Fin 2 → ℕ) :
    let R₁ : Cn 2 → ℝ := fun z => ‖z 1‖ ^ 2 / (1 - a * ‖z 1‖ ^ 2)
    let k : ℕ := max (α 1) (β 1)
    wirt α β (cplx R₁) 0 =
      Poly.zcoeff (R1Poly a k) α β * ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
  intro R₁ k
  let U : Set (Cn 2) := {z : Cn 2 | a * ‖z 1‖ ^ 2 < 1}
  have hU_open : IsOpen U :=
    isOpen_Iio.preimage (continuous_const.mul normSq_z1_contDiff.continuous)
  have h0U : (0 : Cn 2) ∈ U := by simp [U]
  let H_real : Cn 2 → ℝ := fun z => a ^ k / (1 - a * ‖z 1‖ ^ 2)
  let H : Cn 2 → ℂ := cplx H_real
  have hden_sm : ContDiff ℝ ∞ (fun z : Cn 2 => (1 - a * ‖z 1‖ ^ 2 : ℝ)) :=
    contDiff_const.sub (contDiff_const.mul normSq_z1_contDiff)
  have hH_smooth : ContDiffOn ℝ ∞ H U :=
    (contDiffOn_const.div hden_sm.contDiffOn fun z hz => (sub_pos.mpr hz).ne').cplx
  have hM_smooth : ContDiffOn ℝ ∞
      (Poly.toFn (Poly.zmono ![0, k + 1] ![0, k + 1] : Poly (Fin 2))) U :=
    (Poly.contDiff_toFn_real _).contDiffOn
  have hev : cplx R₁ =ᶠ[nhds (0 : Cn 2)]
      (Poly.toFn (R1Poly a k) +
        Poly.toFn (Poly.zmono ![0, k + 1] ![0, k + 1] : Poly (Fin 2)) * H) := by
    filter_upwards [hU_open.mem_nhds h0U] with z hz
    rw [R1_cplx_decomp k hz]
    simp only [H, H_real, cplx, Pi.add_apply, Pi.mul_apply, Complex.ofReal_div, Complex.ofReal_pow]
  rw [wirt_congr_of_eventuallyEq α β hev]
  have hP_near : SmoothNear (Poly.toFn (R1Poly a k)) 0 := Poly.smoothNear_toFn _ 0
  have hM_near : SmoothNear (Poly.toFn (Poly.zmono ![0, k + 1] ![0, k + 1] : Poly (Fin 2))) 0 :=
    Poly.smoothNear_toFn _ 0
  have hH_near : SmoothNear H 0 := ⟨U, hU_open, h0U, hH_smooth⟩
  rw [wirt_add α β hP_near (hM_near.mul hH_near)]
  have hrem : wirt α β (Poly.toFn (Poly.zmono ![0, k + 1] ![0, k + 1] : Poly (Fin 2)) * H) 0 = 0 := by
    rw [Catlin.Cited.leibnizWirtinger.1 hU_open hM_smooth hH_smooth α β (by simp) h0U]
    refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun κ _ => ?_
    have hμle : μ 1 ≤ α 1 := (Finset.mem_Iic.mp hμ) 1
    have hμne : ![0, k + 1] ≠ μ := by
      intro heq
      have hv := congrFun heq (1 : Fin 2)
      simp at hv
      omega
    have hw0 : wirt μ κ (Poly.toFn (Poly.zmono ![0, k + 1] ![0, k + 1] : Poly (Fin 2))) 0 = 0 := by
      rw [Poly.wirt_toFn_zero, Poly.zcoeff_zmono]
      simp [hμne]
    simp [hw0]
  rw [hrem, add_zero, Poly.wirt_toFn_zero]

/-- [c87:aux:W7a-envelope-counterexample] Real-analytic approximate boundary system on `𝔻²` for which the untruncated envelope `D_2(ε)` has infimum `0` and no attaining weight for every `ε ∈ (0, 1)` (Catlin 1987, §5). -/
theorem envelopeCounterexample {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {T₀ : ℕ} (hT₀ : 1 ≤ T₀) {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    let r₁ : Cn 2 → ℝ := fun z => 2 * (z 0).re + ‖z 1‖ ^ 2 / (1 - a * ‖z 1‖ ^ 2)
    (∃ B : BoundDatum,
      B.C_iii = 1 ∧
      B.C_ord = 1 ∧
      B.c_iii = 1 ∧
      B.C_x = 1 ∧
      ∀ S : StandingData 2,
        S.q = 1 →
        S.T₀ = T₀ →
        S.δ₀ = δ₀ →
        S.z₀' = 0 →
        unitPolydisc 2 ⊆ S.U₀ →
        (∀ z ∈ unitPolydisc 2, S.r z = r₁ z) →
        ∃ sys : ApproxBoundarySystem S B 0 1,
          sys.r1 = r₁ ∧
          sys.Λ = [1] ∧
          sys.ψ = id ∧
          sys.ψInv = id ∧
          sys.κ = 1 ∧
          sys.M = fun _ => 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      jetCoeff r₁ ![0, k] ![0, k] = (((Nat.factorial k : ℝ) ^ 2 * a ^ (k - 1) : ℝ) : ℂ)) ∧
    (Eset ([1] : _root_.List ℝ) = {lam : ℝ | ∃ k : ℕ, 1 ≤ k ∧ lam = (k : ℝ)} ∧
      ∀ lam ∈ Eset ([1] : _root_.List ℝ),
        (FsetPrinted 2 ([1] : _root_.List ℝ) lam).Finite ∧
        ∀ ε : ℝ, 0 < ε → 0 < tauPrinted ([1] : _root_.List ℝ) r₁ lam ε) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      envelopePrinted ([1] : _root_.List ℝ) r₁ ε = 0 ∧
      ∀ lam ∈ Eset ([1] : _root_.List ℝ),
        tauPrinted ([1] : _root_.List ℝ) r₁ lam ε ≠ 0) := by
  intro r₁
  have _ := hδ₀
  let R₁ : Cn 2 → ℝ := fun z => ‖z 1‖ ^ 2 / (1 - a * ‖z 1‖ ^ 2)
  let U : Set (Cn 2) := {z : Cn 2 | a * ‖z 1‖ ^ 2 < 1}
  -- Step 1: smoothness of R₁ on U and uniform derivative bounds C_k on 𝔻² (clause v-d)
  have step1 : IsOpen U ∧ closedPolydiscR 2 1 ⊆ U ∧ ContDiffOn ℝ ∞ R₁ U ∧
      ∃ C : ℕ → ℝ, (∀ k : ℕ, 0 < C k) ∧
        ∀ (α β : Fin 2 → ℕ), ∀ z ∈ unitPolydisc 2,
          ‖wirt α β (cplx R₁) z‖ ≤ C (midxAbs α + midxAbs β) := by
    have hU_open : IsOpen U :=
      isOpen_Iio.preimage (continuous_const.mul normSq_z1_contDiff.continuous)
    have hclosed_sub : closedPolydiscR 2 1 ⊆ U := by
      intro z hz
      have hz1 : ‖z 1‖ ≤ 1 := hz 1
      have hsq : ‖z 1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
      change a * ‖z 1‖ ^ 2 < 1
      nlinarith [ha.1, ha.2]
    have hden_sm : ContDiff ℝ ∞ (fun z : Cn 2 => 1 - a * ‖z 1‖ ^ 2) :=
      contDiff_const.sub (contDiff_const.mul normSq_z1_contDiff)
    have hden_ne : ∀ z ∈ U, 1 - a * ‖z 1‖ ^ 2 ≠ 0 := by
      intro z hz; exact (sub_pos.mpr hz).ne'
    have hR1_sm : ContDiffOn ℝ ∞ R₁ U :=
      normSq_z1_contDiff.contDiffOn.div hden_sm.contDiffOn hden_ne
    have hbd_each : ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧
        ∀ p ∈ Catlin.Standard.Calculus.biMidxLe 2 k, ∀ z : Cn 2, (∀ j : Fin 2, ‖z j‖ < 1) →
          ‖wirt p.1 p.2 (cplx R₁) z‖ ≤ Ck := by
      intro k
      refine Catlin.Cited.compactBounded_finset_polydisc_of_closed 1 fun p _ => ?_
      exact ((hR1_sm.cplx.wirt hU_open p.1 p.2).continuousOn).mono hclosed_sub
    choose C hCpos hCbnd using hbd_each
    refine ⟨hU_open, hclosed_sub, hR1_sm, C, hCpos, fun α β z hz => ?_⟩
    exact hCbnd (midxAbs α + midxAbs β) (α, β)
      (Catlin.Standard.Calculus.mem_biMidxLe.mpr le_rfl) z hz
  rcases step1 with ⟨hU_open, hclosed_sub, hR1_sm, C, hCpos, hCbnd⟩
  -- Step 2: clauses (v), (v-a), and vacuous clauses (v-b), (v-c), (vi)–(ix), (xi)–(xii)
  have step2 : R₁ 0 = 0 ∧ fderiv ℝ R₁ 0 = 0 ∧
      (∀ α : Fin 2 → ℕ, α 0 = 0 → 1 ≤ midxAbs α → wirt α 0 (cplx R₁) 0 = 0) := by
    have hR0 : R₁ 0 = 0 := by simp [R₁]
    have hd0 : fderiv ℝ R₁ 0 = 0 := by
      let g₁ : Cn 2 → ℝ := fun z => ‖z 1‖ ^ 2
      let g₂ : Cn 2 → ℝ := fun z => (1 - a * ‖z 1‖ ^ 2)⁻¹
      have hg₂_sm : ContDiffOn ℝ ∞ g₂ U :=
        (contDiff_const.sub (contDiff_const.mul normSq_z1_contDiff)).contDiffOn.inv
          fun z hz => (sub_pos.mpr hz).ne'
      have h0U : (0 : Cn 2) ∈ U := by simp [U]
      have hg₂_diff : DifferentiableAt ℝ g₂ 0 :=
        (hg₂_sm.contDiffAt (hU_open.mem_nhds h0U)).differentiableAt (by simp)
      have hmul : HasFDerivAt (fun z => g₁ z * g₂ z) (0 : Cn 2 →L[ℝ] ℝ) 0 := by
        have h1 := HasFDerivAt.mul hasFDerivAt_normSq_z1_zero hg₂_diff.hasFDerivAt
        have h0 : (‖(0 : Cn 2) 1‖ ^ 2) • fderiv ℝ g₂ 0 + g₂ 0 • (0 : Cn 2 →L[ℝ] ℝ) = 0 := by simp
        rw [h0] at h1
        exact h1
      have hR1_eq : R₁ = fun z => g₁ z * g₂ z := by
        funext z; simp [R₁, g₁, g₂, div_eq_mul_inv]
      rw [hR1_eq]
      exact hmul.fderiv
    refine ⟨hR0, hd0, fun α _ _ => ?_⟩
    rw [wirt_R1_at_zero a α 0]
    simp [zcoeff_R1Poly_pure_hol_zero]
  -- Step 3: clauses (i), (ii), (iii)
  have step3 : ∀ (B : BoundDatum),
      B.C_iii = 1 → B.C_ord = 1 → B.c_iii = 1 →
      ∀ S : StandingData 2,
        S.q = 1 → S.T₀ = T₀ → S.δ₀ = δ₀ → S.z₀' = 0 →
        unitPolydisc 2 ⊆ S.U₀ → (∀ z ∈ unitPolydisc 2, S.r z = r₁ z) →
        ([1] : _root_.List ℝ) ∈ GammaPrime 2 S.q S.T ∧
        Real.rpow (S.delta (seqPlus S.T [1])) ((1 : ℝ) / 4) ≤ 1 ∧
        (∀ (i j : Fin 2), ∀ z ∈ unitPolydisc 2,
          ‖dz j (fun w => (id : Cn 2 → Cn 2) w i) z‖ ≤ B.C_iii * 1) ∧
        (∀ z ∈ unitPolydisc 2,
          B.c_iii * (∏ j : Fin 2, (1 : ℝ)) ≤ ‖(Catlin.holJacMatrix id z).det‖ ∧
          ‖(Catlin.holJacMatrix id z).det‖ ≤ B.C_iii * (∏ j : Fin 2, (1 : ℝ))) := by
    intro B hCiii _ hciii S _ _ _ _ _ _
    refine ⟨singleton_one_mem_GammaPrime _ _ _, ?_, ?_, ?_⟩
    · exact Real.rpow_le_one (S.delta_pos _).le (S.delta_lt_one _).le (by norm_num)
    · intro i j z _
      dsimp only [id]
      rw [Catlin.dz_coord, hCiii, mul_one]
      by_cases hij : i = j <;> simp [hij]
    · intro z _
      have hJ : Catlin.holJacMatrix (id : Cn 2 → Cn 2) z = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        rw [Catlin.holJacMatrix_apply]
        dsimp only [id]
        rw [Catlin.dz_coord, Matrix.one_apply]
      rw [hJ, Matrix.det_one, hciii, hCiii]
      simp
  -- Step 4: clause (x) with C_x = 1
  have step4 : ∀ S : StandingData 2,
      ∀ (α β : Fin 2 → ℕ), listWt ([1] : _root_.List ℝ) (α + β) < 1 →
        ‖wirt α β (cplx r₁) 0‖ ≤
          1 * Real.rpow (S.delta [1]) ((1 - listWt ([1] : _root_.List ℝ) (α + β)) / 2) := by
    intro S α β hw
    have hw_sum : listWt ([1] : _root_.List ℝ) (α + β) =
        ((α 0 + β 0 + (α 1 + β 1) : ℕ) : ℝ) := by
      simp [listWt, Fin.sum_univ_two, listRecip]
    rw [hw_sum] at hw
    have hsum0 : α 0 + β 0 + (α 1 + β 1) = 0 := by
      have hlt1 : α 0 + β 0 + (α 1 + β 1) < 1 := by exact_mod_cast hw
      omega
    have hα0 : α = 0 := funext fun j => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
    have hβ0 : β = 0 := funext fun j => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
    subst hα0; subst hβ0
    simp only [wirt_zero, cplx, r₁, PiLp.zero_apply, Complex.zero_re, mul_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      zero_div, add_zero, Complex.ofReal_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (S.delta_pos _).le _)
  -- Step 5: clause (iv) on M^1_η = tailDisc 2 1 η
  have step5 : ∀ S : StandingData 2,
      S.q = 1 → S.T₀ = T₀ →
      ∀ η ∈ Set.Ioc (0 : ℝ) (Real.rpow (S.delta (seqPlus S.T [1])) (((S.T₀ + 1 : ℕ) : ℝ)⁻¹)),
        η ^ (S.T₀ + 1) ≤ sSup ((fun z => |r₁ z|) '' tailDisc 2 S.q η) := by
    intro S hSq hST0 η hη
    rw [hSq]
    obtain ⟨hη_pos, hη_le⟩ := hη
    have hd_pos : 0 < S.delta (seqPlus S.T [1]) := S.delta_pos _
    have hd_lt : S.delta (seqPlus S.T [1]) < 1 := S.delta_lt_one _
    have hT0v_pos : (0 : ℝ) < ((S.T₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos S.T₀
    have hη_lt_one : η < 1 := by
      have hrpow_lt :
          Real.rpow (S.delta (seqPlus S.T [1])) (((S.T₀ + 1 : ℕ) : ℝ)⁻¹) < 1 :=
        Real.rpow_lt_one hd_pos.le hd_lt (inv_pos.mpr hT0v_pos)
      exact lt_of_le_of_lt hη_le hrpow_lt
    have hbdd : BddAbove ((fun z => |r₁ z|) '' tailDisc 2 1 η) := by
      refine ⟨2 + 1 / (1 - a), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hzu : z ∈ unitPolydisc 2 := tailDisc_subset_unitPolydisc hη_pos hη_lt_one.le hz
      have hz0 : |(z 0).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hzu 0).le
      have hz1 : ‖z 1‖ ≤ 1 := (hzu 1).le
      have hsq : ‖z 1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
      have h1a : 0 < 1 - a := sub_pos.mpr ha.2
      have hden : 1 - a ≤ 1 - a * ‖z 1‖ ^ 2 := by nlinarith [ha.1]
      have hR1_le : |R₁ z| ≤ 1 / (1 - a) := by
        have hnn : 0 ≤ R₁ z := div_nonneg (sq_nonneg _) (h1a.trans_le hden).le
        rw [abs_of_nonneg hnn]
        exact div_le_div₀ zero_le_one hsq h1a hden
      have hre2 : |2 * (z 0).re| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc |r₁ z| = |2 * (z 0).re + R₁ z| := rfl
        _ ≤ |2 * (z 0).re| + |R₁ z| := abs_add_le _ _
        _ ≤ 2 + 1 / (1 - a) := add_le_add hre2 hR1_le
    have hsq_le : η ^ 2 ≤ sSup ((fun z => |r₁ z|) '' tailDisc 2 1 η) := by
      refine le_of_forall_lt fun c hc => ?_
      set mid : ℝ := (max 0 c + η ^ 2) / 2
      have hmid_pos : 0 < mid := by
        have h0 : 0 ≤ max 0 c := le_max_left 0 c
        have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη_pos
        dsimp [mid]; linarith
      have hmid_lt : mid < η ^ 2 := by
        have hmax_lt : max 0 c < η ^ 2 := max_lt (sq_pos_of_pos hη_pos) hc
        dsimp [mid]; linarith
      have hc_lt_mid : c < mid := by
        have hc_le : c ≤ max 0 c := le_max_right 0 c
        dsimp [mid]; linarith
      let zc : Cn 2 := Cn.mk ![0, (Real.sqrt mid : ℂ)]
      have hzc_mem : zc ∈ tailDisc 2 1 η := by
        refine ⟨fun j hj => ?_, ?_⟩
        · have hj0 : j = 0 := by omega
          subst hj0; simp [zc]
        · simp [Fin.sum_univ_two, zc, Real.sq_sqrt hmid_pos.le, hmid_lt]
      have hmid_lt1 : mid < 1 := lt_of_lt_of_le hmid_lt (pow_le_one₀ hη_pos.le hη_lt_one.le)
      have hden_pos : 0 < 1 - a * mid := by nlinarith [ha.1, ha.2]
      have hden_le1 : 1 - a * mid ≤ 1 := by nlinarith [ha.1]
      have hzc_val : r₁ zc = mid / (1 - a * mid) := by
        simp [r₁, zc, Real.sq_sqrt hmid_pos.le]
      have hmid_le_val : mid ≤ |r₁ zc| := by
        rw [hzc_val, abs_of_nonneg (div_nonneg hmid_pos.le hden_pos.le)]
        exact le_div_self hmid_pos.le hden_pos hden_le1
      have hle_sup : |r₁ zc| ≤ sSup ((fun z => |r₁ z|) '' tailDisc 2 1 η) :=
        le_csSup hbdd ⟨zc, hzc_mem, rfl⟩
      exact lt_of_lt_of_le hc_lt_mid (hmid_le_val.trans hle_sup)
    have h2le : 2 ≤ S.T₀ + 1 := by rw [hST0]; omega
    exact (pow_le_pow_of_le_one hη_pos.le hη_lt_one.le h2le).trans hsq_le
  -- Part (1) assembly from Steps 1–5
  have hpart1 : ∃ B : BoundDatum,
      B.C_iii = 1 ∧
      B.C_ord = 1 ∧
      B.c_iii = 1 ∧
      B.C_x = 1 ∧
      ∀ S : StandingData 2,
        S.q = 1 →
        S.T₀ = T₀ →
        S.δ₀ = δ₀ →
        S.z₀' = 0 →
        unitPolydisc 2 ⊆ S.U₀ →
        (∀ z ∈ unitPolydisc 2, S.r z = r₁ z) →
        ∃ sys : ApproxBoundarySystem S B 0 1,
          sys.r1 = r₁ ∧
          sys.Λ = [1] ∧
          sys.ψ = id ∧
          sys.ψInv = id ∧
          sys.κ = 1 ∧
          sys.M = fun _ => 1 := by
    let B : BoundDatum :=
      { C := C
        C_pos := hCpos
        C_iii := 1
        c_iii := 1
        C_ord := 1
        C_x := 1
        c_viii := 1
        C_viii := 1
        c_xi := 1
        C_xi := 1
        one_le_C_iii := le_rfl
        c_iii_pos := zero_lt_one
        c_iii_le_one := le_rfl
        one_le_C_ord := le_rfl
        one_le_C_x := le_rfl
        c_viii_pos := zero_lt_one
        c_viii_le_one := le_rfl
        one_le_C_viii := le_rfl
        c_xi_pos := zero_lt_one
        c_xi_le_one := le_rfl
        one_le_C_xi := le_rfl }
    refine ⟨B, rfl, rfl, rfl, rfl, ?_⟩
    intro S hSq hST0 hSδ0 hSz0' hSU0 hSr
    obtain ⟨hGam, hiii_a, hiii_d, hiii_e⟩ := step3 B rfl rfl rfl S hSq hST0 hSδ0 hSz0' hSU0 hSr
    have hr1_sm : ContDiffOn ℝ ∞ r₁ (unitPolydisc 2) := by
      have hre : ContDiff ℝ ∞ (fun z : Cn 2 => 2 * (z 0).re) :=
        contDiff_const.mul
          (Complex.reCLM.contDiff.comp
            ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
      exact hre.contDiffOn.add (hR1_sm.mono (unitPolydisc_subset_polydiscR le_rfl |>.trans
        (fun z hz => hclosed_sub (polydiscR_subset_closedPolydiscR 1 hz))))
    let sys : ApproxBoundarySystem S B 0 1 :=
      { rSys := fun _ => r₁
        L := fun _ => 0
        hpv := le_rfl
        hvn := by decide
        smooth_r1 := hr1_sm
        smooth_rk := fun _ hk1 hkv => by omega
        smooth_Lk := fun _ hk1 hkv => by omega
        Λ := [1]
        cl_i_len := rfl
        cl_i_mem := hGam
        cl_i_two := fun _ _ h1 hp => by omega
        ψ := id
        ψInv := id
        κ := 1
        cl_ii_hol_ψ := differentiable_id
        cl_ii_hol_ψInv := differentiable_id
        cl_ii_leftInv := fun _ => rfl
        cl_ii_rightInv := fun _ => rfl
        cl_ii_origin := hSz0'.symm
        cl_ii_mapsTo := fun _ hz => hSU0 hz
        cl_ii_κ_pos := zero_lt_one
        cl_ii_r1 := fun z hz => by simp [hSr z hz]
        M := fun _ => 1
        cl_iii_a := ⟨hiii_a, fun _ => le_rfl⟩
        cl_iii_b := fun _ _ => rfl
        cl_iii_c := fun _ _ _ => by simp [B]
        cl_iii_d := hiii_d
        cl_iii_e := hiii_e
        cl_iv := fun _ η hη => step5 S hSq hST0 η hη
        R₁ := R₁
        cl_v_smooth := hR1_sm.mono (fun z hz => hclosed_sub (polydiscR_subset_closedPolydiscR 1 hz))
        cl_v_zero := step2.1
        cl_v_dzero := step2.2.1
        cl_v_eq := fun z _ => by simp [r₁, R₁]
        cl_v_a := fun α hα0 hα1 _ => step2.2.2 α hα0 hα1
        cl_v_b := fun _ hj1 hjp => by omega
        cl_v_c := fun _ _ hj1 hjp => by omega
        cl_v_d := fun α β z hz => hCbnd α β z hz
        Rk := fun _ _ => 0
        cl_vi_smooth := fun _ hk1 hkv => by omega
        cl_vi_eq := fun _ hk1 hkv => by omega
        cl_vi_a := fun _ hk1 hkv => by omega
        cl_vi_b := fun _ hk1 hkv => by omega
        cl_vi_c := fun _ hk1 hkv => by omega
        cl_vii := fun _ _ hk1 hkv => by omega
        cl_viii_levi := fun _ hk1 hkp => by omega
        cl_viii_det := fun _ _ => by simp [B]
        cl_ix_tang := fun _ _ hi1 hiv => by omega
        cl_ix_orth := fun _ _ hj1 hjp => by omega
        cl_x := fun α β hw => step4 S α β hw
        w := fun _ => []
        useIm := fun _ => false
        cl_xi_len := fun _ hk1 hkv => by omega
        cl_xi_alpha := fun _ hk1 hkv => by omega
        cl_xi_beta := fun _ hk1 hkv => by omega
        cl_xi_gamma := fun _ hk1 hkv => by omega
        cl_xi_delta := fun _ hk1 hkv => by omega
        cl_xii := fun _ hk1 hkv => by omega }
    exact ⟨sys, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Step 6: algebraic decomposition of cplx R₁ on U
  have step6 : ∀ k : ℕ, ∀ z ∈ U,
      cplx R₁ z =
        (∑ j ∈ Finset.Icc 1 k, ((a ^ (j - 1) : ℝ) : ℂ) * (z 1) ^ j * conj (z 1) ^ j) +
          ((z 1) ^ (k + 1) * conj (z 1) ^ (k + 1)) *
            (((a ^ k : ℝ) : ℂ) / ((1 - a * ‖z 1‖ ^ 2 : ℝ) : ℂ)) := by
    intro k z hz
    simpa only [R1Poly_toFn, poly_toFn_zmono_0_j, mul_assoc] using R1_cplx_decomp k hz
  -- Step 7: computation of jetCoeff r₁ ![0, k] ![0, k] for k ≥ 1 (Part 2)
  have step7 : ∀ k : ℕ, 1 ≤ k →
      jetCoeff r₁ ![0, k] ![0, k] = (((Nat.factorial k : ℝ) ^ 2 * a ^ (k - 1) : ℝ) : ℂ) := by
    intro k hk
    have hr1_split : cplx r₁ =
        Poly.toFn (Poly.z (0 : Fin 2) + Poly.zbar (0 : Fin 2)) + cplx R₁ := by
      funext z
      simp only [cplx, r₁, R₁, Pi.add_apply, poly_toFn_z0_add_zbar0, Complex.ofReal_add]
    have hre_near : SmoothNear (Poly.toFn (Poly.z (0 : Fin 2) + Poly.zbar (0 : Fin 2))) 0 :=
      Poly.smoothNear_toFn _ 0
    have h0U : (0 : Cn 2) ∈ U := by simp [U]
    have hR1_near : SmoothNear (cplx R₁) 0 := ⟨U, hU_open, h0U, hR1_sm.cplx⟩
    rw [jetCoeff, hr1_split, wirt_add ![0, k] ![0, k] hre_near hR1_near]
    have hre0 : wirt ![0, k] ![0, k]
        (Poly.toFn (Poly.z (0 : Fin 2) + Poly.zbar (0 : Fin 2))) 0 = 0 := by
      rw [Poly.wirt_toFn_zero, zcoeff_z0_add_zbar0_ne_zero_k hk, zero_mul]
    rw [hre0, zero_add, wirt_R1_at_zero a ![0, k] ![0, k]]
    have hmax : max (![0, k] 1) (![0, k] 1) = k := by simp
    rw [hmax, zcoeff_R1Poly_diag a hk]
    have hfact : midxFact ![0, k] = Nat.factorial k := by
      simp [midxFact, Fin.prod_univ_two]
    rw [hfact]
    push_cast
    ring
  -- Step 8: Eset [1], finiteness of FsetPrinted, positivity of tauPrinted (Part 3)
  have step8 : Eset ([1] : _root_.List ℝ) = {lam : ℝ | ∃ k : ℕ, 1 ≤ k ∧ lam = (k : ℝ)} ∧
      ∀ lam ∈ Eset ([1] : _root_.List ℝ),
        (FsetPrinted 2 ([1] : _root_.List ℝ) lam).Finite ∧
        ∀ ε : ℝ, 0 < ε → 0 < tauPrinted ([1] : _root_.List ℝ) r₁ lam ε := by
    refine ⟨Eset_singleton_one, fun lam hlam => ?_⟩
    have hpos : ∀ (i : ℕ) (hi : i < ([1] : _root_.List ℝ).length),
        0 < ([1] : _root_.List ℝ)[i]'hi := by
      intro i hi
      simp at hi
      subst hi
      norm_num
    have hlam_pos : 0 < lam := pos_of_mem_Eset hlam
    exact ⟨FsetPrinted_finite hpos hlam_pos, fun ε hε => tauPrinted_pos r₁ hpos hlam_pos hε⟩
  -- Step 9: upper bound tauPrinted [1] r₁ (2 * k) ε ≤ (k * a)^(-1/2) → 0
  have step9 : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ η : ℝ, 0 < η →
      ∃ k : ℕ, 1 ≤ k ∧
        envelopePrinted ([1] : _root_.List ℝ) r₁ ε ≤ ENNReal.ofReal η := by
    intro ε hε η hη
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / (η ^ 2 * a))
    let k : ℕ := max 1 k₀
    have hk1 : 1 ≤ k := le_max_left 1 k₀
    have hk_gt : 1 / (η ^ 2 * a) < (k : ℝ) :=
      lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 1 k₀)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have h2k_mem : ((2 * k : ℕ) : ℝ) ∈ Eset ([1] : _root_.List ℝ) :=
      natCast_mem_Eset [1] (by omega)
    have hF : (![0, k], ![0, k]) ∈ FsetPrinted 2 ([1] : _root_.List ℝ) (2 * k : ℝ) := by
      rw [mem_FsetPrinted_iff]
      have htail : tailAbs ([1] : _root_.List ℝ).length (![0, k] + ![0, k]) = 2 * k := by
        simp [tailAbs, Fin.sum_univ_two]
        omega
      have hhead : headWt ([1] : _root_.List ℝ) (![0, k] + ![0, k]) = 0 := by
        simp [headWt]
      rw [htail, hhead]
      refine ⟨by omega, ?_⟩
      push_cast
      have h2k_ne : (2 : ℝ) * (k : ℝ) ≠ 0 := by linarith
      rw [zero_add, div_self h2k_ne]
    have hc_eq : jetCoeff r₁ ![0, k] ![0, k] = (((Nat.factorial k : ℝ) ^ 2 * a ^ (k - 1) : ℝ) : ℂ) :=
      step7 k hk1
    have hc_pos : 0 < (Nat.factorial k : ℝ) ^ 2 * a ^ (k - 1) :=
      mul_pos (sq_pos_of_pos (by exact_mod_cast Nat.factorial_pos k)) (pow_pos ha.1 _)
    have hc_ne : jetCoeff r₁ ![0, k] ![0, k] ≠ 0 := by
      rw [hc_eq]
      exact Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hnorm_c : ‖jetCoeff r₁ ![0, k] ![0, k]‖ = (Nat.factorial k : ℝ) ^ 2 * a ^ (k - 1) := by
      rw [hc_eq, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have htail_eq : ((tailAbs ([1] : _root_.List ℝ).length (![0, k] + ![0, k]) : ℕ) : ℝ) =
        (2 * k : ℝ) := by
      simp [tailAbs, Fin.sum_univ_two]
      ring
    have hka_le_c : ((k : ℝ) * a) ^ k ≤ (Nat.factorial k : ℝ) ^ 2 * a ^ (k - 1) := by
      have hfk : (k : ℝ) ^ k ≤ (Nat.factorial k : ℝ) ^ 2 := by
        exact_mod_cast nat_pow_le_factorial_sq k
      have hak : a ^ k ≤ a ^ (k - 1) :=
        pow_le_pow_of_le_one ha.1.le ha.2.le (Nat.sub_le k 1)
      rw [mul_pow]
      exact mul_le_mul hfk hak (pow_nonneg ha.1.le k) (sq_nonneg _)
    have hterm_le : printedTerm ([1] : _root_.List ℝ) r₁ (2 * k : ℝ) ε ![0, k] ![0, k] ≤ η := by
      unfold printedTerm
      rw [hnorm_c, htail_eq]
      have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      have heps_le : Real.rpow ε (1 / (2 * (k : ℝ))) ≤ 1 :=
        Real.rpow_le_one hε.1.le hε.2.le (one_div_nonneg.mpr h2k_pos.le)
      have hrpow_le : Real.rpow ((Nat.factorial k : ℝ) ^ 2 * a ^ (k - 1)) (-(1 / (2 * (k : ℝ)))) ≤
          Real.rpow (((k : ℝ) * a) ^ k) (-(1 / (2 * (k : ℝ)))) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos (mul_pos hk_pos ha.1) k) hka_le_c
          (neg_nonpos.mpr (one_div_nonneg.mpr h2k_pos.le))
      have hka_pos : 0 < (k : ℝ) * a := mul_pos hk_pos ha.1
      have hrpow_eq : Real.rpow (((k : ℝ) * a) ^ k) (-(1 / (2 * (k : ℝ)))) =
          Real.rpow ((k : ℝ) * a) (-(1 / 2 : ℝ)) := by
        change (((k : ℝ) * a) ^ (k : ℕ)) ^ (-(1 / (2 * (k : ℝ)))) = ((k : ℝ) * a) ^ (-(1 / 2 : ℝ))
        rw [← Real.rpow_natCast ((k : ℝ) * a) k, ← Real.rpow_mul hka_pos.le]
        congr 1
        field_simp [hk_pos.ne']
      have hx_pos : 0 < Real.rpow ((k : ℝ) * a) (-(1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos hka_pos _
      have hx_sq : (Real.rpow ((k : ℝ) * a) (-(1 / 2 : ℝ))) ^ 2 = ((k : ℝ) * a)⁻¹ := by
        change (((k : ℝ) * a) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = ((k : ℝ) * a)⁻¹
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hka_pos.le,
          show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      have hinv_lt : ((k : ℝ) * a)⁻¹ < η ^ 2 := by
        have h1 : 1 < (k : ℝ) * a * η ^ 2 := by
          linarith [(div_lt_iff₀ (mul_pos (sq_pos_of_pos hη) ha.1)).mp hk_gt]
        rw [inv_lt_comm₀ hka_pos (sq_pos_of_pos hη)]
        exact (inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos hη)).mpr (by linarith)
      have hx_le_η : Real.rpow ((k : ℝ) * a) (-(1 / 2 : ℝ)) ≤ η := by
        nlinarith [sq_nonneg (η - Real.rpow ((k : ℝ) * a) (-(1 / 2 : ℝ)))]
      calc Real.rpow ε (1 / (2 * (k : ℝ))) *
            Real.rpow ((Nat.factorial k : ℝ) ^ 2 * a ^ (k - 1)) (-(1 / (2 * (k : ℝ))))
          ≤ 1 * Real.rpow (((k : ℝ) * a) ^ k) (-(1 / (2 * (k : ℝ)))) :=
            mul_le_mul heps_le hrpow_le (Real.rpow_nonneg hc_pos.le _) zero_le_one
        _ = Real.rpow ((k : ℝ) * a) (-(1 / 2 : ℝ)) := by rw [one_mul, hrpow_eq]
        _ ≤ η := hx_le_η
    have h2k_eq : ((2 * k : ℕ) : ℝ) = (2 * (k : ℝ)) := by push_cast; rfl
    have henv_le : envelopePrinted ([1] : _root_.List ℝ) r₁ ε ≤
        ENNReal.ofReal (printedTerm ([1] : _root_.List ℝ) r₁ (2 * k : ℝ) ε ![0, k] ![0, k]) := by
      calc envelopePrinted ([1] : _root_.List ℝ) r₁ ε
          ≤ tauPrinted ([1] : _root_.List ℝ) r₁ (2 * (k : ℝ)) ε :=
            envelopePrinted_le_tauPrinted r₁ (h2k_eq ▸ h2k_mem) ε
        _ ≤ ENNReal.ofReal (printedTerm ([1] : _root_.List ℝ) r₁ (2 * k : ℝ) ε ![0, k] ![0, k]) :=
            tauPrinted_le_of_mem hF hc_ne
    exact ⟨k, hk1, henv_le.trans (ENNReal.ofReal_le_ofReal hterm_le)⟩
  -- Step 10: envelopePrinted [1] r₁ ε = 0 and non-attainment (Part 4)
  have step10 : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      envelopePrinted ([1] : _root_.List ℝ) r₁ ε = 0 ∧
      ∀ lam ∈ Eset ([1] : _root_.List ℝ),
        tauPrinted ([1] : _root_.List ℝ) r₁ lam ε ≠ 0 := by
    intro ε hε
    refine ⟨?_, fun lam hlam => (step8.2 lam hlam).2 ε hε.1 |>.ne'⟩
    by_contra hne
    have hpos : 0 < envelopePrinted ([1] : _root_.List ℝ) r₁ ε := pos_iff_ne_zero.mpr hne
    obtain ⟨_, _, hle1⟩ := step9 ε hε 1 zero_lt_one
    have hlt_top : envelopePrinted ([1] : _root_.List ℝ) r₁ ε < ⊤ :=
      lt_of_le_of_lt hle1 ENNReal.ofReal_lt_top
    have hr_pos : 0 < (envelopePrinted ([1] : _root_.List ℝ) r₁ ε).toReal :=
      ENNReal.toReal_pos hne hlt_top.ne
    obtain ⟨_, _, hle_half⟩ := step9 ε hε
      ((envelopePrinted ([1] : _root_.List ℝ) r₁ ε).toReal / 2) (half_pos hr_pos)
    have htoReal : (envelopePrinted ([1] : _root_.List ℝ) r₁ ε).toReal ≤
        (envelopePrinted ([1] : _root_.List ℝ) r₁ ε).toReal / 2 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_half
      rwa [ENNReal.toReal_ofReal (half_pos hr_pos).le] at h
    linarith
  exact ⟨hpart1, step7, step8, step10⟩

end Catlin.C87
