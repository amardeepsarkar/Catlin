import Mathlib
import Catlin.C84.W1a.HomogeneousSystem

/-!
# Catlin.C84.W3a.OrbitM

The codimension-one vector fields `X_{2n-1}, X_{2n}`, right-normed iterated brackets, the orbit
manifold witness structure `OrbitData` of Lemma 7.1 (`c84:lem:7.1`), and the total orbit manifold
definition `Catlin.C84.W3.orbitM` (`c84:aux:W3-def-M`, Catlin 1984 §7, pp. 558–561), together with
the standing codimension-one field conventions of `c84:conv:W3-codim1`.

Index convention:
* Complex coordinates `z_1, …, z_n` on `ℂⁿ = Cn n` are indexed by `0, …, n - 1` in `Fin n`.
* Real coordinates `x_1, …, x_{2n}` on `ℝ^{2n} = ℂⁿ` (`z_j = x_{2j-1} + i x_{2j}`) are indexed by
  `0, …, 2n - 1` in `Fin (2 * n)`: even slot `2 * j.val` is `Re z_j` (1-based `x_{2j-1}`), and odd
  slot `2 * j.val + 1` is `Im z_j` (1-based `x_{2j}`). In particular, for `0 < n`, 1-based indices
  `2n - 1` and `2n` correspond to `⟨2 * n - 2, _⟩` and `⟨2 * n - 1, _⟩` in `Fin (2 * n)`.
* Reciprocal weights `μ : Fin n → ℝ` (`μ_j = 1 / λ_j`, e.g. `Λ.recip` for `Λ : Weight n`) double to
  `doubledRecip μ : Fin (2 * n) → ℝ` corresponding to `Λ' = (λ_1, λ_1, …, λ_n, λ_n)`.
* Real vector fields `X` on `ℂⁿ` are represented as `CVField n` satisfying `X.bar = X.hol`, so at
  every `z ∈ ℂⁿ` the real tangent vector `X(z) ∈ ℝ^{2n} ≅ ℂⁿ` equals `X.hol z` (`X(f)(z) =
  fderiv ℝ f z (X.hol z)`).

Total / junk-value design:
* `orbitDim L_n` (`m`) is canonically `Module.finrank ℝ (bracketSpanAt L_n 0)` for all `n` and `L_n`
  (`0` when `n = 0`; `≥ 2` whenever `IsCodimOneField μ L_n`).
* `OrbitData μ L_n` bundles the witness `(I, hPoly, Z)` and properties `(i)`–`(iv)` constructed by
  `c84:lem:7.1`. When `Nonempty (OrbitData μ L_n)` holds, `orbitIdx`, `orbitPoly`, `orbitMap`,
  `orbitM`, and `orbitField` select a witness via `Classical.choice`. When `OrbitData μ L_n` is
  empty, `orbitIdx` defaults to `{2n - 2, 2n - 1}` (for `0 < n`, or `∅` for `n = 0`), `orbitPoly q`
  defaults to `X_q` on `orbitIdx` and `0` outside `orbitIdx`, and `orbitM` is still
  `Set.range (orbitMap μ L_n)`, so `0 = h(0) ∈ M` and (for `0 < n`) `i_{m-1} = 2n - 1, i_m = 2n`
  hold unconditionally.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

variable {n : ℕ}

/-! ## 1. Real coordinates `x_1, …, x_{2n}` on `ℂⁿ = ℝ^{2n}` -/

/-- Real coordinate `x_{q+1}` (`0`-based `q : Fin (2 * n)`) of `z : Cn n`:
`Re (z j)` when `q = 2j` and `Im (z j)` when `q = 2j + 1` (`c84:conv:W3-notation`). -/
def realCoord (q : Fin (2 * n)) (z : Cn n) : ℝ :=
  if q.val % 2 = 0 then (z ⟨q.val / 2, by have := q.isLt; omega⟩).re
  else (z ⟨q.val / 2, by have := q.isLt; omega⟩).im

/-- Full tuple of `2n` real coordinates `(x_1, …, x_{2n}) : Fin (2 * n) → ℝ` of `z : Cn n`. -/
def realCoords (z : Cn n) : Fin (2 * n) → ℝ :=
  fun q => realCoord q z

/-- Point of `Cn n` with real coordinates `x : Fin (2 * n) → ℝ` (`z_j = x_{2j-1} + i x_{2j}`). -/
noncomputable def ofRealCoords (x : Fin (2 * n) → ℝ) : Cn n :=
  Cn.mk fun j =>
    ⟨x ⟨2 * j.val, by have := j.isLt; omega⟩, x ⟨2 * j.val + 1, by have := j.isLt; omega⟩⟩

@[simp] theorem realCoord_even (j : Fin n) (z : Cn n) :
    realCoord ⟨2 * j.val, by have := j.isLt; omega⟩ z = (z j).re := by
  have hmod : (2 * j.val) % 2 = 0 := by omega
  have hdiv : (2 * j.val) / 2 = j.val := by omega
  simp [realCoord, hmod, hdiv]

@[simp] theorem realCoord_odd (j : Fin n) (z : Cn n) :
    realCoord ⟨2 * j.val + 1, by have := j.isLt; omega⟩ z = (z j).im := by
  have hmod : (2 * j.val + 1) % 2 = 1 := by omega
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  simp [realCoord, hmod, hdiv]

@[simp] theorem realCoords_apply (z : Cn n) (q : Fin (2 * n)) :
    realCoords z q = realCoord q z := rfl

@[simp] theorem ofRealCoords_apply (x : Fin (2 * n) → ℝ) (j : Fin n) :
    ofRealCoords x j =
      ⟨x ⟨2 * j.val, by have := j.isLt; omega⟩, x ⟨2 * j.val + 1, by have := j.isLt; omega⟩⟩ := rfl

@[simp] theorem ofRealCoords_realCoords (z : Cn n) :
    ofRealCoords (realCoords z) = z := by
  apply Cn.ext
  intro j
  apply Complex.ext <;> simp [ofRealCoords, realCoords]

@[simp] theorem realCoord_ofRealCoords (x : Fin (2 * n) → ℝ) (q : Fin (2 * n)) :
    realCoord q (ofRealCoords x) = x q := by
  have hqlt := q.isLt
  by_cases h : q.val % 2 = 0
  · have hq : (⟨2 * (q.val / 2), by omega⟩ : Fin (2 * n)) = q := Fin.ext (by simp; omega)
    simp [realCoord, h, ofRealCoords, hq]
  · have hq : (⟨2 * (q.val / 2) + 1, by omega⟩ : Fin (2 * n)) = q := Fin.ext (by simp; omega)
    simp [realCoord, h, ofRealCoords, hq]

@[simp] theorem realCoords_ofRealCoords (x : Fin (2 * n) → ℝ) :
    realCoords (ofRealCoords x) = x := by
  funext q
  exact realCoord_ofRealCoords x q

theorem realCoord_ext {z w : Cn n} (h : ∀ q : Fin (2 * n), realCoord q z = realCoord q w) :
    z = w := by
  rw [← ofRealCoords_realCoords z, ← ofRealCoords_realCoords w]
  congr 1
  funext q
  exact h q

@[simp] theorem realCoord_zero (q : Fin (2 * n)) : realCoord q (0 : Cn n) = 0 := by
  by_cases h : q.val % 2 = 0 <;> simp [realCoord, h]

@[simp] theorem realCoords_zero : realCoords (0 : Cn n) = 0 := by
  funext q
  exact realCoord_zero q

@[simp] theorem ofRealCoords_zero : ofRealCoords (0 : Fin (2 * n) → ℝ) = 0 := by
  apply realCoord_ext
  intro q
  simp

theorem realCoord_add (q : Fin (2 * n)) (z w : Cn n) :
    realCoord q (z + w) = realCoord q z + realCoord q w := by
  by_cases h : q.val % 2 = 0 <;> simp [realCoord, h]

theorem realCoord_smul (q : Fin (2 * n)) (c : ℝ) (z : Cn n) :
    realCoord q (c • z) = c * realCoord q z := by
  by_cases h : q.val % 2 = 0 <;> simp [realCoord, h]

/-- Standard real basis vector `e_q ∈ ℝ^{2n} = ℂⁿ` (`∂/∂x_{q+1}`). -/
noncomputable def realBasis (q : Fin (2 * n)) : Cn n :=
  ofRealCoords (Pi.single q 1)

@[simp] theorem realCoord_realBasis (p q : Fin (2 * n)) :
    realCoord p (realBasis q) = if p = q then 1 else 0 := by
  simp [realBasis, Pi.single_apply]

theorem realBasis_even (j : Fin n) :
    realBasis ⟨2 * j.val, by have := j.isLt; omega⟩ = Cn.e j := by
  have hjlt := j.isLt
  apply realCoord_ext
  intro q
  have hqlt := q.isLt
  rw [realCoord_realBasis]
  by_cases hpar : q.val % 2 = 0
  · let k : Fin n := ⟨q.val / 2, by omega⟩
    have hklt : k.val < n := k.isLt
    have hqk : q = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp [k]; omega)
    rw [hqk, realCoord_even, Cn.e_apply]
    by_cases hkj : k = j
    · simp [hkj]
    · have hne : (⟨2 * k.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val, by omega⟩ := by
        intro heq
        apply hkj
        exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
      simp [hkj, hne]
  · let k : Fin n := ⟨q.val / 2, by omega⟩
    have hklt : k.val < n := k.isLt
    have hqk : q = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
    have hne : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    rw [hqk, realCoord_odd, Cn.e_apply]
    by_cases hkj : k = j <;> simp [hkj, hne]

theorem realBasis_odd (j : Fin n) :
    realBasis ⟨2 * j.val + 1, by have := j.isLt; omega⟩ = Complex.I • Cn.e j := by
  have hjlt := j.isLt
  apply realCoord_ext
  intro q
  have hqlt := q.isLt
  rw [realCoord_realBasis]
  by_cases hpar : q.val % 2 = 0
  · let k : Fin n := ⟨q.val / 2, by omega⟩
    have hklt : k.val < n := k.isLt
    have hqk : q = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp [k]; omega)
    have hne : (⟨2 * k.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    rw [hqk, realCoord_even]
    by_cases hkj : k = j <;> simp [hkj, hne]
  · let k : Fin n := ⟨q.val / 2, by omega⟩
    have hklt : k.val < n := k.isLt
    have hqk : q = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
    rw [hqk, realCoord_odd]
    by_cases hkj : k = j
    · simp [hkj]
    · have hne : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
        intro heq
        apply hkj
        exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
      simp [hkj, hne]

/-- Continuous `ℝ`-linear map `z ↦ realCoord q z` (`dx_{q+1}`). -/
noncomputable def realCoordCLM (q : Fin (2 * n)) : Cn n →L[ℝ] ℝ :=
  let pj : Cn n →L[ℝ] ℂ :=
    (EuclideanSpace.proj (⟨q.val / 2, by have := q.isLt; omega⟩ : Fin n) :
      Cn n →L[ℂ] ℂ).restrictScalars ℝ
  if q.val % 2 = 0 then Complex.reCLM.comp pj else Complex.imCLM.comp pj

@[simp] theorem realCoordCLM_apply (q : Fin (2 * n)) (z : Cn n) :
    realCoordCLM q z = realCoord q z := by
  by_cases h : q.val % 2 = 0 <;> simp [realCoordCLM, realCoord, h]

theorem coe_realCoordCLM (q : Fin (2 * n)) : ⇑(realCoordCLM q) = realCoord q :=
  funext (realCoordCLM_apply q)

/-- Continuous `ℝ`-linear map `z ↦ realCoords z`. -/
noncomputable def realCoordsCLM : Cn n →L[ℝ] (Fin (2 * n) → ℝ) :=
  ContinuousLinearMap.pi realCoordCLM

@[simp] theorem realCoordsCLM_apply (z : Cn n) :
    realCoordsCLM z = realCoords z := by
  funext q
  exact realCoordCLM_apply q z

theorem coe_realCoordsCLM : ⇑(realCoordsCLM (n := n)) = realCoords :=
  funext realCoordsCLM_apply

/-- Continuous `ℝ`-linear map `x ↦ ofRealCoords x`. -/
noncomputable def ofRealCoordsCLM : (Fin (2 * n) → ℝ) →L[ℝ] Cn n :=
  ∑ q : Fin (2 * n), (ContinuousLinearMap.proj (R := ℝ) q).smulRight (realBasis q)

@[simp] theorem ofRealCoordsCLM_apply (x : Fin (2 * n) → ℝ) :
    ofRealCoordsCLM x = ofRealCoords x := by
  apply realCoord_ext
  intro p
  have hexp : ofRealCoordsCLM x = ∑ q : Fin (2 * n), x q • realBasis q := by
    simp [ofRealCoordsCLM]
  rw [hexp, ← realCoordCLM_apply, map_sum]
  simp only [map_smul, realCoordCLM_apply, realCoord_realBasis, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, realCoord_ofRealCoords]

theorem hasFDerivAt_realCoord (q : Fin (2 * n)) (z : Cn n) :
    HasFDerivAt (realCoord q) (realCoordCLM q) z := by
  rw [← coe_realCoordCLM q]
  exact (realCoordCLM q).hasFDerivAt

@[simp] theorem fderiv_realCoord (q : Fin (2 * n)) (z v : Cn n) :
    fderiv ℝ (realCoord q) z v = realCoord q v := by
  rw [(hasFDerivAt_realCoord q z).fderiv, realCoordCLM_apply]

theorem contDiff_realCoord (q : Fin (2 * n)) : ContDiff ℝ ∞ (realCoord q) := by
  rw [← coe_realCoordCLM q]
  exact (realCoordCLM q).contDiff

theorem contDiff_realCoords : ContDiff ℝ ∞ (realCoords (n := n)) := by
  rw [← coe_realCoordsCLM]
  exact realCoordsCLM.contDiff

theorem contDiff_ofRealCoords : ContDiff ℝ ∞ (ofRealCoords (n := n)) := by
  have heq : (ofRealCoords (n := n)) = ⇑(ofRealCoordsCLM (n := n)) :=
    funext fun x => (ofRealCoordsCLM_apply x).symm
  rw [heq]
  exact ofRealCoordsCLM.contDiff

theorem finrank_real_Cn (m : ℕ) : Module.finrank ℝ (Cn m) = 2 * m := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Cn m), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

/-! ## 2. Doubled reciprocal weights and real ↔ complex homogeneous polynomials -/

/-- Doubled reciprocal weight `μ' = (μ_1, μ_1, …, μ_n, μ_n) : Fin (2 * n) → ℝ` corresponding to
`Λ' = (λ_1, λ_1, …, λ_n, λ_n)` in `c84:conv:W3-codim1` and `c84:aux:W3-def-M`. -/
def doubledRecip (μ : Fin n → ℝ) (q : Fin (2 * n)) : ℝ :=
  μ ⟨q.val / 2, by have := q.isLt; omega⟩

@[simp] theorem doubledRecip_even (μ : Fin n → ℝ) (j : Fin n) :
    doubledRecip μ ⟨2 * j.val, by have := j.isLt; omega⟩ = μ j := by
  have hdiv : (2 * j.val) / 2 = j.val := by omega
  simp [doubledRecip, hdiv]

@[simp] theorem doubledRecip_odd (μ : Fin n → ℝ) (j : Fin n) :
    doubledRecip μ ⟨2 * j.val + 1, by have := j.isLt; omega⟩ = μ j := by
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  simp [doubledRecip, hdiv]

theorem doubledRecip_pos {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j) (q : Fin (2 * n)) :
    0 < doubledRecip μ q :=
  hμ ⟨q.val / 2, by have := q.isLt; omega⟩

theorem antitone_doubledRecip {μ : Fin n → ℝ} (hμ : Antitone μ) :
    Antitone (doubledRecip μ) := by
  intro q₁ q₂ hle
  exact hμ (Fin.mk_le_mk.mpr (Nat.div_le_div_right hle))

theorem doubledRecip_penult (hn : 0 < n) (μ : Fin n → ℝ) :
    doubledRecip μ ⟨2 * n - 2, by omega⟩ = μ ⟨n - 1, by omega⟩ := by
  have hdiv : (2 * n - 2) / 2 = n - 1 := by omega
  simp [doubledRecip, hdiv]

theorem doubledRecip_last (hn : 0 < n) (μ : Fin n → ℝ) :
    doubledRecip μ ⟨2 * n - 1, by omega⟩ = μ ⟨n - 1, by omega⟩ := by
  have hdiv : (2 * n - 1) / 2 = n - 1 := by omega
  simp [doubledRecip, hdiv]

theorem doubledRecip_penult_eq_last (hn : 0 < n) (μ : Fin n → ℝ) :
    doubledRecip μ ⟨2 * n - 2, by omega⟩ = doubledRecip μ ⟨2 * n - 1, by omega⟩ := by
  rw [doubledRecip_penult hn, doubledRecip_last hn]

/-- Evaluate a formal real polynomial `P ∈ ℝ[x_1, …, x_{2n}]` on `Cn n` via `realCoords`. -/
noncomputable def realPolyEval (P : MvPolynomial (Fin (2 * n)) ℝ) (z : Cn n) : ℝ :=
  MvPolynomial.eval (realCoords z) P

theorem contDiff_mvPolyEval {k : ℕ} (P : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ ∞ (fun x : Fin k → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq =>
      have heq : (fun x => MvPolynomial.eval x (p + q)) =
          fun x => MvPolynomial.eval x p + MvPolynomial.eval x q :=
        funext fun x => map_add _ _ _
      rw [heq]
      exact hp.add hq
  | mul_X p i hp =>
      have heq : (fun x => MvPolynomial.eval x (p * MvPolynomial.X i)) =
          fun x => MvPolynomial.eval x p * x i :=
        funext fun x => by simp
      rw [heq]
      exact hp.mul (contDiff_apply ℝ ℝ i)

theorem contDiff_realPolyEval (P : MvPolynomial (Fin (2 * n)) ℝ) :
    ContDiff ℝ ∞ (realPolyEval P) :=
  (contDiff_mvPolyEval P).comp contDiff_realCoords

theorem eval_zero_of_isWeightedHomogeneous_pos {ι : Type*} [Fintype ι] {w : ι → ℝ} {t : ℝ}
    (ht : 0 < t) {P : MvPolynomial ι ℝ} (hP : MvPolynomial.IsWeightedHomogeneous w P t) :
    MvPolynomial.eval 0 P = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  by_contra hne
  have hwt := hP hne
  simp at hwt
  linarith

/-- Generator in `ℂ[z, z̄]` representing real coordinate `x_{q+1}`:
`½(z_j + z̄_j)` for `q = 2j` and `(-i/2)(z_j - z̄_j)` for `q = 2j + 1`. -/
noncomputable def realCoordPoly (q : Fin (2 * n)) : Poly (Fin n) :=
  let j : Fin n := ⟨q.val / 2, by have := q.isLt; omega⟩
  if q.val % 2 = 0 then
    (1 / 2 : ℂ) • (Poly.z j + Poly.zbar j)
  else
    (-(1 / 2 : ℂ) * Complex.I) • (Poly.z j - Poly.zbar j)

theorem toFn_realCoordPoly (q : Fin (2 * n)) (z : Cn n) :
    Poly.toFn (realCoordPoly q) z = (realCoord q z : ℂ) := by
  let j : Fin n := ⟨q.val / 2, by have := q.isLt; omega⟩
  by_cases h : q.val % 2 = 0
  · simp only [realCoordPoly, realCoord, h, ↓reduceIte]
    change Poly.zeval (((1 / 2 : ℂ) • (Poly.z j + Poly.zbar j)) : Poly (Fin n)) (fun k => z k) =
      ((z j).re : ℂ)
    rw [Algebra.smul_def, Poly.zeval_mul, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar]
    have hc : Poly.zeval (algebraMap ℂ (Poly (Fin n)) (1 / 2)) (fun k => z k) = (1 / 2 : ℂ) :=
      Poly.zeval_C (1 / 2) _
    rw [hc]
    (apply Complex.ext <;> simp); ring
  · simp only [realCoordPoly, realCoord, h, ↓reduceIte]
    change Poly.zeval (((-(1 / 2 : ℂ) * Complex.I) • (Poly.z j - Poly.zbar j)) : Poly (Fin n))
      (fun k => z k) = ((z j).im : ℂ)
    have hsub : (Poly.z j - Poly.zbar j : Poly (Fin n)) = Poly.z j + (-1 : ℂ) • Poly.zbar j := by
      rw [neg_one_smul, ← sub_eq_add_neg]
    rw [hsub, Algebra.smul_def, Algebra.smul_def, Poly.zeval_mul, Poly.zeval_add, Poly.zeval_mul,
      Poly.zeval_z, Poly.zeval_zbar]
    have hc1 : Poly.zeval (algebraMap ℂ (Poly (Fin n)) (-(1 / 2 : ℂ) * Complex.I)) (fun k => z k) =
        (-(1 / 2 : ℂ) * Complex.I) := Poly.zeval_C _ _
    have hc2 : Poly.zeval (algebraMap ℂ (Poly (Fin n)) (-1)) (fun k => z k) = (-1 : ℂ) :=
      Poly.zeval_C _ _
    rw [hc1, hc2]
    (apply Complex.ext <;> simp); ring

theorem realCoordPoly_mem_Hclass (μ : Fin n → ℝ) (q : Fin (2 * n)) :
    realCoordPoly q ∈ Hclass μ (doubledRecip μ q) := by
  classical
  let j : Fin n := ⟨q.val / 2, by have := q.isLt; omega⟩
  have hz : (Poly.z j : Poly (Fin n)) ∈ Hclass μ (μ j) := by
    rw [mem_Hclass_iff]
    intro α β hne
    have h1 : α = Pi.single j 1 ∧ β = 0 := by
      by_contra hnot
      apply hne
      simp only [Poly.z, Poly.zcoeff, MvPolynomial.coeff_X]
      have hbi : Finsupp.single (Sum.inl j) 1 ≠ Poly.biIdx α β := by
        intro he
        apply hnot
        refine ⟨funext fun k => ?_, funext fun k => ?_⟩
        · have hk := congrArg (fun d => d (Sum.inl k)) he
          simpa [Poly.biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm] using hk.symm
        · have hk := congrArg (fun d => d (Sum.inr k)) he
          simpa [Poly.biIdx_inr] using hk.symm
      simp [hbi]
    rcases h1 with ⟨rfl, rfl⟩
    simp [wt, Pi.single_apply]
  have hzb : (Poly.zbar j : Poly (Fin n)) ∈ Hclass μ (μ j) := by
    rw [mem_Hclass_iff]
    intro α β hne
    have h1 : α = 0 ∧ β = Pi.single j 1 := by
      by_contra hnot
      apply hne
      simp only [Poly.zbar, Poly.zcoeff, MvPolynomial.coeff_X]
      have hbi : Finsupp.single (Sum.inr j) 1 ≠ Poly.biIdx α β := by
        intro he
        apply hnot
        refine ⟨funext fun k => ?_, funext fun k => ?_⟩
        · have hk := congrArg (fun d => d (Sum.inl k)) he
          simpa [Poly.biIdx_inl] using hk.symm
        · have hk := congrArg (fun d => d (Sum.inr k)) he
          simpa [Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm] using hk.symm
      simp [hbi]
    rcases h1 with ⟨rfl, rfl⟩
    simp [wt, Pi.single_apply]
  change realCoordPoly q ∈ Hclass μ (μ j)
  by_cases h : q.val % 2 = 0
  · simp only [realCoordPoly, h, ↓reduceIte]
    exact Hclass.smul _ (Hclass.add hz hzb)
  · simp only [realCoordPoly, h, ↓reduceIte, sub_eq_add_neg]
    exact Hclass.smul _ (Hclass.add hz (by simpa using Hclass.smul (-1 : ℂ) hzb))

/-- Convert a formal real polynomial `P ∈ ℝ[x_1, …, x_{2n}]` to `Poly (Fin n)` (`ℂ[z, z̄]`). -/
noncomputable def realPolyToPoly : MvPolynomial (Fin (2 * n)) ℝ →ₐ[ℝ] Poly (Fin n) :=
  MvPolynomial.aeval realCoordPoly

theorem toFn_realPolyToPoly (P : MvPolynomial (Fin (2 * n)) ℝ) :
    Poly.toFn (realPolyToPoly P) = cplx (realPolyEval P) := by
  funext z
  induction P using MvPolynomial.induction_on with
  | C c =>
      have hc : realPolyToPoly (n := n) (MvPolynomial.C c) =
          (MvPolynomial.C (c : ℂ) : Poly (Fin n)) := by
        rw [realPolyToPoly, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℝ ℂ (Poly (Fin n))]
        rfl
      rw [hc]
      simp [Poly.toFn, realPolyEval]
  | add p q hp hq =>
      rw [map_add]
      change Poly.zeval (realPolyToPoly p + realPolyToPoly q) (fun k => z k) = _
      rw [Poly.zeval_add]
      change Poly.toFn (realPolyToPoly p) z + Poly.toFn (realPolyToPoly q) z = _
      rw [hp, hq]
      simp [cplx, realPolyEval]
  | mul_X p q hp =>
      rw [map_mul]
      change Poly.zeval (realPolyToPoly p * realPolyToPoly (MvPolynomial.X q)) (fun k => z k) = _
      rw [Poly.zeval_mul]
      have hx : realPolyToPoly (MvPolynomial.X q) = realCoordPoly q := by
        simp [realPolyToPoly]
      rw [hx]
      change Poly.toFn (realPolyToPoly p) z * Poly.toFn (realCoordPoly q) z = _
      rw [hp, toFn_realCoordPoly]
      simp [cplx, realPolyEval]

private theorem Hclass_one (μ : Fin n → ℝ) : (1 : Poly (Fin n)) ∈ Hclass μ 0 := by
  rw [mem_Hclass_iff]
  intro α β hne
  have h0 : α = 0 ∧ β = 0 := by
    by_contra hnot
    apply hne
    simp only [Poly.zcoeff, MvPolynomial.coeff_one]
    have hbi : (0 : (Fin n ⊕ Fin n) →₀ ℕ) ≠ Poly.biIdx α β := by
      intro he
      apply hnot
      refine ⟨funext fun k => ?_, funext fun k => ?_⟩
      · have hk := congrArg (fun d => d (Sum.inl k)) he.symm
        simpa [Poly.biIdx_inl] using hk
      · have hk := congrArg (fun d => d (Sum.inr k)) he.symm
        simpa [Poly.biIdx_inr] using hk
    simp [hbi]
  rcases h0 with ⟨rfl, rfl⟩
  simp [wt]

private theorem Hclass_pow {μ : Fin n → ℝ} {s : ℝ} {p : Poly (Fin n)} (hp : p ∈ Hclass μ s)
    (k : ℕ) : p ^ k ∈ Hclass μ ((k : ℝ) * s) := by
  induction k with
  | zero => simpa using Hclass_one μ
  | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one, right_distrib, one_mul]
      exact Hclass.mul ih hp

theorem realPolyToPoly_mem_Hclass {μ : Fin n → ℝ} {t : ℝ} {P : MvPolynomial (Fin (2 * n)) ℝ}
    (hP : MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) P t) :
    realPolyToPoly P ∈ Hclass μ t := by
  classical
  rw [P.as_sum, map_sum]
  have hsum : ∀ s : Finset (Fin (2 * n) →₀ ℕ),
      (∀ d ∈ s, Finsupp.weight (doubledRecip μ) d = t) →
      (∑ d ∈ s, realPolyToPoly (MvPolynomial.monomial d (P.coeff d))) ∈ Hclass μ t := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using zero_mem_Hclass μ t
    | insert d s hds ih =>
        rw [Finset.sum_insert hds]
        refine Hclass.add ?_ (ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd'))
        have hmon : realPolyToPoly (MvPolynomial.monomial d (P.coeff d)) =
            ((P.coeff d : ℝ) : ℂ) • ∏ q ∈ d.support, realCoordPoly q ^ d q := by
          simp [realPolyToPoly, MvPolynomial.aeval_monomial, Finsupp.prod,
            Algebra.algebraMap_eq_smul_one]
        rw [hmon]
        have hprod : ∀ u : Finset (Fin (2 * n)),
            (∏ q ∈ u, realCoordPoly q ^ d q) ∈
              Hclass μ (∑ q ∈ u, (d q : ℝ) * doubledRecip μ q) := by
          intro u
          induction u using Finset.induction_on with
          | empty => simpa using Hclass_one μ
          | insert q u hqu ihu =>
              rw [Finset.prod_insert hqu, Finset.sum_insert hqu]
              exact Hclass.mul (Hclass_pow (realCoordPoly_mem_Hclass μ q) (d q)) ihu
        have hwt_eq : (∑ q ∈ d.support, (d q : ℝ) * doubledRecip μ q) = t := by
          rw [← hs d (Finset.mem_insert_self d s)]
          simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
        have hmem := hprod d.support
        rw [hwt_eq] at hmem
        exact Hclass.smul ((P.coeff d : ℝ) : ℂ) hmem
  apply hsum P.support
  intro d hd
  exact hP (MvPolynomial.mem_support_iff.mp hd)

/-- Map `p ∈ Poly (Fin n)` to `ℂ[x_1, …, x_{2n}]` via `z_j = x_{2j-1} + i x_{2j}` and
`z̄_j = x_{2j-1} - i x_{2j}`. -/
noncomputable def polyToComplexRealPoly : Poly (Fin n) →ₐ[ℂ] MvPolynomial (Fin (2 * n)) ℂ :=
  MvPolynomial.aeval (Sum.elim
    (fun j : Fin n =>
      MvPolynomial.X ⟨2 * j.val, by have := j.isLt; omega⟩ +
        MvPolynomial.C Complex.I * MvPolynomial.X ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
    (fun j : Fin n =>
      MvPolynomial.X ⟨2 * j.val, by have := j.isLt; omega⟩ -
        MvPolynomial.C Complex.I * MvPolynomial.X ⟨2 * j.val + 1, by have := j.isLt; omega⟩))

open Classical in
/-- Take real parts of coefficients of `Q ∈ ℂ[x_1, …, x_{2n}]`. -/
noncomputable def reMvPoly (Q : MvPolynomial (Fin (2 * n)) ℂ) : MvPolynomial (Fin (2 * n)) ℝ :=
  ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).re

open Classical in
/-- Take imaginary parts of coefficients of `Q ∈ ℂ[x_1, …, x_{2n}]`. -/
noncomputable def imMvPoly (Q : MvPolynomial (Fin (2 * n)) ℂ) : MvPolynomial (Fin (2 * n)) ℝ :=
  ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).im

@[simp] theorem coeff_reMvPoly (Q : MvPolynomial (Fin (2 * n)) ℂ) (d : Fin (2 * n) →₀ ℕ) :
    (reMvPoly Q).coeff d = (Q.coeff d).re := by
  classical
  simp only [reMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ Q.support
  · simp [hd]
  · simp [hd, MvPolynomial.notMem_support_iff.mp hd]

@[simp] theorem coeff_imMvPoly (Q : MvPolynomial (Fin (2 * n)) ℂ) (d : Fin (2 * n) →₀ ℕ) :
    (imMvPoly Q).coeff d = (Q.coeff d).im := by
  classical
  simp only [imMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ Q.support
  · simp [hd]
  · simp [hd, MvPolynomial.notMem_support_iff.mp hd]

/-- Formal real polynomial giving `Re (Poly.toFn p)` in real coordinates. -/
noncomputable def rePolyToRealPoly (p : Poly (Fin n)) : MvPolynomial (Fin (2 * n)) ℝ :=
  reMvPoly (polyToComplexRealPoly p)

/-- Formal real polynomial giving `Im (Poly.toFn p)` in real coordinates. -/
noncomputable def imPolyToRealPoly (p : Poly (Fin n)) : MvPolynomial (Fin (2 * n)) ℝ :=
  imMvPoly (polyToComplexRealPoly p)

theorem eval_polyToComplexRealPoly (p : Poly (Fin n)) (z : Cn n) :
    MvPolynomial.eval (fun q => (realCoord q z : ℂ)) (polyToComplexRealPoly p) =
      Poly.toFn p z := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polyToComplexRealPoly, Poly.toFn]
  | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Poly.toFn, Poly.zeval_add] at hp₁ hp₂ ⊢
      rw [hp₁, hp₂]
  | mul_X p₁ v hp₁ =>
      simp only [map_mul, Poly.toFn, Poly.zeval_mul] at hp₁ ⊢
      rw [hp₁]
      congr 1
      rcases v with j | j
      · simp only [polyToComplexRealPoly, MvPolynomial.aeval_X, Sum.elim_inl, map_add, map_mul,
          MvPolynomial.eval_X, MvPolynomial.eval_C, realCoord_even, realCoord_odd, Poly.zeval]
        apply Complex.ext <;> simp
      · simp only [polyToComplexRealPoly, MvPolynomial.aeval_X, Sum.elim_inr, map_sub, map_mul,
          MvPolynomial.eval_X, MvPolynomial.eval_C, realCoord_even, realCoord_odd, Poly.zeval]
        apply Complex.ext <;> simp

theorem eval_reMvPoly (Q : MvPolynomial (Fin (2 * n)) ℂ) (x : Fin (2 * n) → ℝ) :
    MvPolynomial.eval x (reMvPoly Q) =
      (MvPolynomial.eval (fun q => (x q : ℂ)) Q).re := by
  classical
  simp only [reMvPoly, map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
  rw [MvPolynomial.eval_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let r : ℝ := ∏ i ∈ d.support, x i ^ d i
  have hprod : (∏ i ∈ d.support, (x i : ℂ) ^ d i) = (r : ℂ) := by simp [r]
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem eval_imMvPoly (Q : MvPolynomial (Fin (2 * n)) ℂ) (x : Fin (2 * n) → ℝ) :
    MvPolynomial.eval x (imMvPoly Q) =
      (MvPolynomial.eval (fun q => (x q : ℂ)) Q).im := by
  classical
  simp only [imMvPoly, map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
  rw [MvPolynomial.eval_eq, Complex.im_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let r : ℝ := ∏ i ∈ d.support, x i ^ d i
  have hprod : (∏ i ∈ d.support, (x i : ℂ) ^ d i) = (r : ℂ) := by simp [r]
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

@[simp] theorem realPolyEval_rePolyToRealPoly (p : Poly (Fin n)) (z : Cn n) :
    realPolyEval (rePolyToRealPoly p) z = (Poly.toFn p z).re := by
  rw [realPolyEval, rePolyToRealPoly, eval_reMvPoly]
  exact congrArg Complex.re (eval_polyToComplexRealPoly p z)

@[simp] theorem realPolyEval_imPolyToRealPoly (p : Poly (Fin n)) (z : Cn n) :
    realPolyEval (imPolyToRealPoly p) z = (Poly.toFn p z).im := by
  rw [realPolyEval, imPolyToRealPoly, eval_imMvPoly]
  exact congrArg Complex.im (eval_polyToComplexRealPoly p z)

private theorem isWeightedHomogeneous_C_mul {σ R : Type*} [CommSemiring R] {w : σ → ℝ} {t : ℝ}
    (c : R) {q : MvPolynomial σ R} (hq : MvPolynomial.IsWeightedHomogeneous w q t) :
    MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.C c * q) t := by
  simpa only [zero_add] using (MvPolynomial.isWeightedHomogeneous_C w c).mul hq

private theorem isWeightedHomogeneous_polyToComplexRealPoly {μ : Fin n → ℝ} {t : ℝ}
    {p : Poly (Fin n)} (hp : p ∈ Hclass μ t) :
    MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) (polyToComplexRealPoly p) t := by
  classical
  have hgen : ∀ v : Fin n ⊕ Fin n,
      MvPolynomial.IsWeightedHomogeneous (doubledRecip μ)
        (polyToComplexRealPoly (MvPolynomial.X v)) ((Sum.elim μ μ) v) := by
    intro v
    rcases v with j | j
    · simp only [polyToComplexRealPoly, MvPolynomial.aeval_X, Sum.elim_inl]
      have h1 : MvPolynomial.IsWeightedHomogeneous (doubledRecip μ)
          (MvPolynomial.X ⟨2 * j.val, by have := j.isLt; omega⟩ :
            MvPolynomial (Fin (2 * n)) ℂ) (μ j) := by
        simpa [doubledRecip_even] using
          MvPolynomial.isWeightedHomogeneous_X ℂ (doubledRecip μ)
            ⟨2 * j.val, by have := j.isLt; omega⟩
      have h2 : MvPolynomial.IsWeightedHomogeneous (doubledRecip μ)
          (MvPolynomial.C Complex.I *
            MvPolynomial.X ⟨2 * j.val + 1, by have := j.isLt; omega⟩ :
            MvPolynomial (Fin (2 * n)) ℂ) (μ j) := by
        have hx := MvPolynomial.isWeightedHomogeneous_X ℂ (doubledRecip μ)
          ⟨2 * j.val + 1, by have := j.isLt; omega⟩
        rw [doubledRecip_odd] at hx
        exact isWeightedHomogeneous_C_mul Complex.I hx
      exact h1.add h2
    · simp only [polyToComplexRealPoly, MvPolynomial.aeval_X, Sum.elim_inr]
      have h1 : MvPolynomial.IsWeightedHomogeneous (doubledRecip μ)
          (MvPolynomial.X ⟨2 * j.val, by have := j.isLt; omega⟩ :
            MvPolynomial (Fin (2 * n)) ℂ) (μ j) := by
        simpa [doubledRecip_even] using
          MvPolynomial.isWeightedHomogeneous_X ℂ (doubledRecip μ)
            ⟨2 * j.val, by have := j.isLt; omega⟩
      have hneg : (MvPolynomial.X ⟨2 * j.val, by have := j.isLt; omega⟩ -
            MvPolynomial.C Complex.I *
              MvPolynomial.X ⟨2 * j.val + 1, by have := j.isLt; omega⟩ :
            MvPolynomial (Fin (2 * n)) ℂ) =
          MvPolynomial.X ⟨2 * j.val, by have := j.isLt; omega⟩ +
            MvPolynomial.C (-Complex.I) *
              MvPolynomial.X ⟨2 * j.val + 1, by have := j.isLt; omega⟩ := by
        simp [sub_eq_add_neg]
      rw [hneg]
      have h2 : MvPolynomial.IsWeightedHomogeneous (doubledRecip μ)
          (MvPolynomial.C (-Complex.I) *
            MvPolynomial.X ⟨2 * j.val + 1, by have := j.isLt; omega⟩ :
            MvPolynomial (Fin (2 * n)) ℂ) (μ j) := by
        have hx := MvPolynomial.isWeightedHomogeneous_X ℂ (doubledRecip μ)
          ⟨2 * j.val + 1, by have := j.isLt; omega⟩
        rw [doubledRecip_odd] at hx
        exact isWeightedHomogeneous_C_mul (-Complex.I) hx
      exact h1.add h2
  have hpow : ∀ (v : Fin n ⊕ Fin n) (k : ℕ),
      MvPolynomial.IsWeightedHomogeneous (doubledRecip μ)
        (polyToComplexRealPoly (MvPolynomial.X v) ^ k) ((k : ℝ) * (Sum.elim μ μ) v) := by
    intro v k
    induction k with
    | zero => simpa using MvPolynomial.isWeightedHomogeneous_one ℂ (doubledRecip μ)
    | succ k ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one, right_distrib, one_mul]
        exact ih.mul (hgen v)
  rw [p.as_sum, map_sum]
  have hsum : ∀ s : Finset ((Fin n ⊕ Fin n) →₀ ℕ),
      (∀ d ∈ s, Finsupp.weight (Sum.elim μ μ) d = t) →
      MvPolynomial.IsWeightedHomogeneous (doubledRecip μ)
        (∑ d ∈ s, polyToComplexRealPoly (MvPolynomial.monomial d (p.coeff d))) t := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using MvPolynomial.isWeightedHomogeneous_zero ℂ (doubledRecip μ) t
    | insert d s hds ih =>
        rw [Finset.sum_insert hds]
        refine MvPolynomial.IsWeightedHomogeneous.add ?_
          (ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd'))
        have hmon_eq : MvPolynomial.monomial d (p.coeff d) =
            MvPolynomial.C (p.coeff d) * ∏ v ∈ d.support, (MvPolynomial.X v : Poly (Fin n)) ^ d v := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod]
        rw [hmon_eq, map_mul, map_prod]
        have hc : polyToComplexRealPoly (n := n) (MvPolynomial.C (p.coeff d)) =
            (MvPolynomial.C (p.coeff d) : MvPolynomial (Fin (2 * n)) ℂ) := by
          simp [polyToComplexRealPoly]
        rw [hc]
        have hprod : ∀ u : Finset (Fin n ⊕ Fin n),
            MvPolynomial.IsWeightedHomogeneous (doubledRecip μ)
              (∏ v ∈ u, polyToComplexRealPoly (MvPolynomial.X v ^ d v))
              (∑ v ∈ u, (d v : ℝ) * (Sum.elim μ μ) v) := by
          intro u
          induction u using Finset.induction_on with
          | empty => simpa using MvPolynomial.isWeightedHomogeneous_one ℂ (doubledRecip μ)
          | insert v u hvu ihu =>
              rw [Finset.prod_insert hvu, Finset.sum_insert hvu, map_pow]
              exact (hpow v (d v)).mul ihu
        have hwt_eq : (∑ v ∈ d.support, (d v : ℝ) * (Sum.elim μ μ) v) = t := by
          rw [← hs d (Finset.mem_insert_self d s)]
          simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
        have hm := hprod d.support
        rw [hwt_eq] at hm
        exact isWeightedHomogeneous_C_mul (p.coeff d) hm
  exact hsum p.support fun d hd => hp (MvPolynomial.mem_support_iff.mp hd)

theorem isWeightedHomogeneous_rePolyToRealPoly {μ : Fin n → ℝ} {t : ℝ} {p : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) :
    MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) (rePolyToRealPoly p) t := by
  intro d hd
  apply isWeightedHomogeneous_polyToComplexRealPoly hp
  intro h0
  apply hd
  rw [rePolyToRealPoly, coeff_reMvPoly, h0, Complex.zero_re]

theorem isWeightedHomogeneous_imPolyToRealPoly {μ : Fin n → ℝ} {t : ℝ} {p : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) :
    MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) (imPolyToRealPoly p) t := by
  intro d hd
  apply isWeightedHomogeneous_polyToComplexRealPoly hp
  intro h0
  apply hd
  rw [imPolyToRealPoly, coeff_imMvPoly, h0, Complex.zero_im]

/-- Equivalence between real weighted homogeneous polynomial functions on `ℝ^{2n}` (for
`doubledRecip μ`) and real-valued functions in `HclassFn μ t` on `ℂⁿ`. -/
theorem exists_realHomogPoly_iff_cplx_mem_HclassFn (μ : Fin n → ℝ) (t : ℝ) (f : Cn n → ℝ) :
    (∃ P : MvPolynomial (Fin (2 * n)) ℝ,
      MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) P t ∧ f = realPolyEval P) ↔
      cplx f ∈ HclassFn μ t := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨realPolyToPoly P, realPolyToPoly_mem_Hclass hP, (toFn_realPolyToPoly P).symm⟩
  · rintro ⟨p, hp, hfp⟩
    refine ⟨rePolyToRealPoly p, isWeightedHomogeneous_rePolyToRealPoly hp, ?_⟩
    funext z
    rw [realPolyEval_rePolyToRealPoly, ← hfp]
    rfl

/-! ## 3. Codimension-one fields `X_{2n-1}, X_{2n}` and iterated brackets (`c84:conv:W3-codim1`) -/

/-- The zero complex vector field `0` on `ℂⁿ`. -/
def zeroCVField : CVField n :=
  ⟨0, 0⟩

@[simp] theorem zeroCVField_hol : (zeroCVField (n := n)).hol = 0 := rfl
@[simp] theorem zeroCVField_bar : (zeroCVField (n := n)).bar = 0 := rfl

/-- The real vector field `X_{2n-1} := L_n + L̄_n = 2 Re L_n` of `c84:conv:W3-codim1`
(with erratum `c84:err:W3-X-normalization`). -/
def fieldX1 (L_n : VField n) : CVField n :=
  ⟨L_n, L_n⟩

/-- The real vector field `X_{2n} := i (L_n - L̄_n) = -2 Im L_n` of `c84:conv:W3-codim1`
(with erratum `c84:err:W3-X-normalization`). -/
noncomputable def fieldX2 (L_n : VField n) : CVField n :=
  ⟨Complex.I • L_n, Complex.I • L_n⟩

@[simp] theorem fieldX1_hol (L_n : VField n) : (fieldX1 L_n).hol = L_n := rfl
@[simp] theorem fieldX1_bar (L_n : VField n) : (fieldX1 L_n).bar = L_n := rfl
@[simp] theorem fieldX2_hol (L_n : VField n) : (fieldX2 L_n).hol = Complex.I • L_n := rfl
@[simp] theorem fieldX2_bar (L_n : VField n) : (fieldX2 L_n).bar = Complex.I • L_n := rfl

@[simp] theorem fieldX1_conjugate (L_n : VField n) : (fieldX1 L_n).conjugate = fieldX1 L_n := rfl
@[simp] theorem fieldX2_conjugate (L_n : VField n) : (fieldX2 L_n).conjugate = fieldX2 L_n := rfl

/-- Any globally real `CVField n` (`Z.bar = Z.hol`) acts on `f : Cn n → ℂ` as the real directional
derivative `fderiv ℝ f z (Z.hol z)`. -/
theorem apply_eq_fderiv_of_bar_eq_hol {Z : CVField n} (hZ : Z.bar = Z.hol) (f : Cn n → ℂ)
    (z : Cn n) :
    Z.apply f z = fderiv ℝ f z (Z.hol z) := by
  simp only [CVField.apply, hZ, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir,
    dzDir_add_dzbarDir]

theorem apply_cplx_eq_fderiv_of_bar_eq_hol {Z : CVField n} (hZ : Z.bar = Z.hol) (φ : Cn n → ℝ)
    (z : Cn n) :
    Z.apply (cplx φ) z = (fderiv ℝ φ z (Z.hol z) : ℂ) := by
  rw [apply_eq_fderiv_of_bar_eq_hol hZ, fderiv_cplx]

/-- If `Z.bar = Z.hol`, `Z.hol z ∈ realTangent M z`, and `g : Cn n → ℂ` is smooth (`C^∞`) on an
open neighbourhood `W` of `z` and vanishes on `M ∩ W`, then `Z.apply g z = 0`. -/
theorem apply_eq_zero_of_mem_realTangent {Z : CVField n} (hZ : Z.bar = Z.hol)
    {M W : Set (Cn n)} {z : Cn n} (htan : Z.hol z ∈ realTangent M z) (hW : IsOpen W) (hzW : z ∈ W)
    {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g W) (hvan : ∀ w ∈ M ∩ W, g w = 0) :
    Z.apply g z = 0 := by
  have hre_van : (fun w => (g w).re) ∈ localVanishingFns M z :=
    ⟨W, hW, hzW, Complex.reCLM.contDiff.comp_contDiffOn hg, fun w hw => by simp [hvan w hw]⟩
  have him_van : (fun w => (g w).im) ∈ localVanishingFns M z :=
    ⟨W, hW, hzW, Complex.imCLM.contDiff.comp_contDiffOn hg, fun w hw => by simp [hvan w hw]⟩
  have hre0 : fderiv ℝ (fun w => (g w).re) z (Z.hol z) = 0 := htan _ hre_van
  have him0 : fderiv ℝ (fun w => (g w).im) z (Z.hol z) = 0 := htan _ him_van
  have hg_diff : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp)
  have hre_fd : fderiv ℝ (fun w => (g w).re) z (Z.hol z) = (fderiv ℝ g z (Z.hol z)).re := by
    have hc := (Complex.reCLM.hasFDerivAt.comp z hg_diff.hasFDerivAt).fderiv
    exact congrArg (fun L : Cn n →L[ℝ] ℝ => L (Z.hol z)) hc
  have him_fd : fderiv ℝ (fun w => (g w).im) z (Z.hol z) = (fderiv ℝ g z (Z.hol z)).im := by
    have hc := (Complex.imCLM.hasFDerivAt.comp z hg_diff.hasFDerivAt).fderiv
    exact congrArg (fun L : Cn n →L[ℝ] ℝ => L (Z.hol z)) hc
  rw [apply_eq_fderiv_of_bar_eq_hol hZ]
  apply Complex.ext
  · simpa [hre_fd] using hre0
  · simpa [him_fd] using him0

theorem fieldX1_apply (L_n : VField n) (f : Cn n → ℂ) (z : Cn n) :
    (fieldX1 L_n).apply f z = L_n.apply f z + L_n.applyBar f z := rfl

theorem fieldX2_apply (L_n : VField n) (f : Cn n → ℂ) (z : Cn n) :
    (fieldX2 L_n).apply f z = Complex.I * (L_n.apply f z - L_n.applyBar f z) := by
  simp only [fieldX2, CVField.apply, VField.apply_def, VField.applyBar_def, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, Finset.mul_sum, mul_sub]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

/-- Inverse operator relation `L_n = ½(X_{2n-1} - i X_{2n})` used in `c84:lem:7.3` Step 1. -/
theorem apply_eq_of_fieldX1_fieldX2 (L_n : VField n) (f : Cn n → ℂ) (z : Cn n) :
    L_n.apply f z =
      (1 / 2 : ℂ) * ((fieldX1 L_n).apply f z - Complex.I * (fieldX2 L_n).apply f z) := by
  rw [fieldX1_apply, fieldX2_apply]
  apply Complex.ext <;> simp <;> ring

/-- Inverse operator relation `L̄_n = ½(X_{2n-1} + i X_{2n})` used in `c84:lem:7.3` Step 1. -/
theorem applyBar_eq_of_fieldX1_fieldX2 (L_n : VField n) (f : Cn n → ℂ) (z : Cn n) :
    L_n.applyBar f z =
      (1 / 2 : ℂ) * ((fieldX1 L_n).apply f z + Complex.I * (fieldX2 L_n).apply f z) := by
  rw [fieldX1_apply, fieldX2_apply]
  apply Complex.ext <;> simp <;> ring

/-- Right-normed iterated bracket `[X_1, [X_2, [⋯, [X_k, Y]⋯]]]` (`[]` returns `Y`). -/
noncomputable def rightBracket : _root_.List (CVField n) → CVField n → CVField n
  | [], Y => Y
  | X :: Xs, Y => X.bracket (rightBracket Xs Y)

@[simp] theorem rightBracket_nil (Y : CVField n) : rightBracket [] Y = Y := rfl

@[simp] theorem rightBracket_cons (X : CVField n) (Xs : _root_.List (CVField n)) (Y : CVField n) :
    rightBracket (X :: Xs) Y = X.bracket (rightBracket Xs Y) := rfl

/-- The set of right-normed iterated brackets of a generating set `G ⊆ CVField n` (length `≥ 1`). -/
def rightBrackets (G : Set (CVField n)) : Set (CVField n) :=
  {B | ∃ (Xs : _root_.List (CVField n)) (Y : CVField n),
    (∀ X ∈ Xs, X ∈ G) ∧ Y ∈ G ∧ B = rightBracket Xs Y}

theorem mem_rightBrackets_of_mem {G : Set (CVField n)} {Y : CVField n} (hY : Y ∈ G) :
    Y ∈ rightBrackets G :=
  ⟨[], Y, by simp, hY, rfl⟩

theorem bracket_mem_rightBrackets {G : Set (CVField n)} {X B : CVField n} (hX : X ∈ G)
    (hB : B ∈ rightBrackets G) :
    X.bracket B ∈ rightBrackets G := by
  rcases hB with ⟨Xs, Y, hXs, hY, rfl⟩
  refine ⟨X :: Xs, Y, ?_, hY, rfl⟩
  intro Z hZ
  rcases _root_.List.mem_cons.mp hZ with rfl | hZ'
  · exact hX
  · exact hXs Z hZ'

theorem rightBrackets_ind {G : Set (CVField n)} {P : CVField n → Prop}
    (hbase : ∀ Y ∈ G, P Y)
    (hstep : ∀ X ∈ G, ∀ B ∈ rightBrackets G, P B → P (X.bracket B)) :
    ∀ B ∈ rightBrackets G, P B := by
  rintro B ⟨Xs, Y, hXs, hY, rfl⟩
  induction Xs with
  | nil => exact hbase Y hY
  | cons X Xs ih =>
      have hX : X ∈ G := hXs X _root_.List.mem_cons_self
      have hXs' : ∀ Z ∈ Xs, Z ∈ G := fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
      exact hstep X hX (rightBracket Xs Y) ⟨Xs, Y, hXs', hY, rfl⟩ (ih hXs')

theorem bar_eq_hol_of_mem_rightBrackets {G : Set (CVField n)} (hG : ∀ X ∈ G, X.bar = X.hol)
    {B : CVField n} (hB : B ∈ rightBrackets G) :
    B.bar = B.hol := by
  refine rightBrackets_ind (fun Y hY => hG Y hY) (fun X hX B' _ ih => ?_) B hB
  have hconjX : X.conjugate = X := by
    have hx := hG X hX
    cases X with
    | mk hol bar =>
        dsimp at hx
        subst hx
        rfl
  have hconjB : B'.conjugate = B' := by
    cases B' with
    | mk hol bar =>
        dsimp at ih
        subst ih
        rfl
  have hcb := conjugate_bracket X B'
  rw [hconjX, hconjB] at hcb
  exact congrArg CVField.hol hcb

/-- Real subspace of `Cn n` spanned at `z` by all iterated brackets of `{X_{2n-1}, X_{2n}}`. -/
noncomputable def bracketSpanAt (L_n : VField n) (z : Cn n) : Submodule ℝ (Cn n) :=
  Submodule.span ℝ ((fun B : CVField n => B.hol z) '' rightBrackets {fieldX1 L_n, fieldX2 L_n})

/-- Dimension `m` of the span at `0` of all iterated brackets of `{X_{2n-1}, X_{2n}}`
(`c84:lem:7.1`, `c84:aux:W3-def-M`). -/
noncomputable def orbitDim (L_n : VField n) : ℕ :=
  Module.finrank ℝ (bracketSpanAt L_n 0)

theorem orbitDim_le_two_mul (L_n : VField n) : orbitDim L_n ≤ 2 * n := by
  calc orbitDim L_n
      ≤ Module.finrank ℝ (Cn n) := Submodule.finrank_le _
    _ = 2 * n := finrank_real_Cn n

@[simp] theorem orbitDim_dim_zero (L_n : VField 0) : orbitDim L_n = 0 := by
  have h := orbitDim_le_two_mul L_n
  omega

theorem fieldX1_hol_mem_bracketSpanAt (L_n : VField n) (z : Cn n) :
    (fieldX1 L_n).hol z ∈ bracketSpanAt L_n z :=
  Submodule.subset_span ⟨fieldX1 L_n, mem_rightBrackets_of_mem (by simp), rfl⟩

theorem fieldX2_hol_mem_bracketSpanAt (L_n : VField n) (z : Cn n) :
    (fieldX2 L_n).hol z ∈ bracketSpanAt L_n z :=
  Submodule.subset_span ⟨fieldX2 L_n, mem_rightBrackets_of_mem (by simp), rfl⟩

/-- `Z` lies in the `ℝ[x_1, …, x_{2n}]`-module spanned by `rightBrackets G` (`c84:lem:7.1` (iv)):
`Z = ∑_r f_r(x) B_r` for formal real polynomials `f_r` and iterated brackets `B_r`. -/
def InRealPolyBracketModule (G : Set (CVField n)) (Z : CVField n) : Prop :=
  ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin (2 * n)) ℝ) (B : Fin k → CVField n),
    (∀ r : Fin k, B r ∈ rightBrackets G) ∧
    ∀ z : Cn n,
      Z.hol z = ∑ r : Fin k, realPolyEval (f r) z • (B r).hol z ∧
      Z.bar z = ∑ r : Fin k, realPolyEval (f r) z • (B r).bar z

theorem InRealPolyBracketModule.of_mem_rightBrackets {G : Set (CVField n)} {B : CVField n}
    (hB : B ∈ rightBrackets G) :
    InRealPolyBracketModule G B :=
  ⟨1, fun _ => 1, fun _ => B, fun _ => hB, fun z => by simp [realPolyEval]⟩

theorem InRealPolyBracketModule.bar_eq_hol {G : Set (CVField n)}
    (hG : ∀ X ∈ G, X.bar = X.hol) {Z : CVField n} (hZ : InRealPolyBracketModule G Z) :
    Z.bar = Z.hol := by
  rcases hZ with ⟨k, f, B, hB, hsum⟩
  funext z
  rw [(hsum z).1, (hsum z).2]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [bar_eq_hol_of_mem_rightBrackets hG (hB r)]

theorem InRealPolyBracketModule.apply_eq_sum {Z : CVField n}
    {k : ℕ} {f : Fin k → MvPolynomial (Fin (2 * n)) ℝ} {B : Fin k → CVField n}
    (hsum : ∀ z : Cn n,
      Z.hol z = ∑ r : Fin k, realPolyEval (f r) z • (B r).hol z ∧
      Z.bar z = ∑ r : Fin k, realPolyEval (f r) z • (B r).bar z)
    (g : Cn n → ℂ) (z : Cn n) :
    Z.apply g z = ∑ r : Fin k, (realPolyEval (f r) z : ℂ) * (B r).apply g z := by
  have hproj : ∀ (v : Fin k → Cn n) (c : Fin k → ℝ) (j : Fin n),
      (∑ r : Fin k, c r • v r) j = ∑ r : Fin k, (c r : ℂ) * v r j := by
    intro v c j
    simp [Complex.real_smul]
  have h1 : Z.hol.apply g z =
      ∑ r : Fin k, (realPolyEval (f r) z : ℂ) * (B r).hol.apply g z := by
    simp only [VField.apply_def, (hsum z).1, hproj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : Z.bar.applyBar g z =
      ∑ r : Fin k, (realPolyEval (f r) z : ℂ) * (B r).bar.applyBar g z := by
    simp only [VField.applyBar_def, (hsum z).2, hproj, map_sum, map_mul, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [CVField.apply, h1, h2, ← Finset.sum_add_distrib, mul_add]

/-- Standing codimension-one vector-field hypotheses (`c84:conv:W3-codim1`):
`0 < n`, finite nondecreasing weights (`∀ j, 0 < μ j` and `Antitone μ`), and a homogeneous `(1,0)`
field `L_n ∈ ℋ^{vf}(1/λ_n; Λ)` satisfying `L_n(0) = ∂_{z_n}`. -/
structure IsCodimOneField (μ : Fin n → ℝ) (L_n : VField n) : Prop where
  /-- Positive complex dimension (`2n ≥ 2`). -/
  hn : 0 < n
  /-- All reciprocal weights are positive (`λ_j < ∞`). -/
  μ_pos : ∀ j : Fin n, 0 < μ j
  /-- Reciprocal weights are nonincreasing (`λ_1 ≤ ⋯ ≤ λ_n`). -/
  μ_anti : Antitone μ
  /-- `L_n` is homogeneous of weight `-1/λ_n` (`a_j ∈ ℋ(1/λ_j - 1/λ_n; Λ)`). -/
  L_homog : L_n ∈ HclassVF10 μ (μ ⟨n - 1, by omega⟩)
  /-- Normalization at the origin `L_n(0) = ∂_{z_n}`. -/
  L_zero : L_n 0 = Cn.e ⟨n - 1, by omega⟩

/-- Full codimension-one `𝒯_n`-section characterization of `L_n` relative to a boundary-system
data tuple `D` and weight `Λ` (`c84:conv:W3-codim1`). -/
structure IsCodimOneTField (D : BoundaryData n) (p : ℕ) (Λ : Weight n) (L_n : VField n) : Prop
    extends IsCodimOneField Λ.recip L_n where
  /-- `L_n` satisfies the defining identities of `𝒯_n(ℬ_{n-1})` on `ℂⁿ`. -/
  satisfiesT : D.SatisfiesTOn p (n - 1) hn Set.univ L_n

namespace IsCodimOneField

/-- Every polynomial in `Hclass μ 0` with positive reciprocal weights `μ > 0` is constant. -/
theorem toFn_eq_const_of_mem_Hclass_zero {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j)
    {p : Poly (Fin n)} (hp : p ∈ Hclass μ 0) (z : Cn n) :
    Poly.toFn p z = Poly.toFn p 0 := by
  classical
  have hsupp : ∀ d ∈ p.support, d = 0 := by
    intro d hd
    have hc : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [← Poly.biIdx_surj d] at hc ⊢
    have hwt : wt μ (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) = 0 :=
      (mem_Hclass_iff.mp hp) _ _ hc
    have hα0 : (fun i => d (Sum.inl i)) = 0 := by
      funext i
      by_contra hne
      have hpos : 0 < ((d (Sum.inl i) : ℝ) + (d (Sum.inr i) : ℝ)) * μ i :=
        mul_pos (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
          (Nat.cast_nonneg _)) (hμ i)
      have hle : ((d (Sum.inl i) : ℝ) + (d (Sum.inr i) : ℝ)) * μ i ≤
          wt μ (fun k => d (Sum.inl k)) (fun k => d (Sum.inr k)) :=
        Finset.single_le_sum (f := fun k : Fin n => ((d (Sum.inl k) : ℝ) + (d (Sum.inr k) : ℝ)) * μ k)
          (fun k _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (le_of_lt (hμ k))) (Finset.mem_univ i)
      linarith
    have hβ0 : (fun i => d (Sum.inr i)) = 0 := by
      funext i
      by_contra hne
      have hpos : 0 < ((d (Sum.inl i) : ℝ) + (d (Sum.inr i) : ℝ)) * μ i :=
        mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))) (hμ i)
      have hle : ((d (Sum.inl i) : ℝ) + (d (Sum.inr i) : ℝ)) * μ i ≤
          wt μ (fun k => d (Sum.inl k)) (fun k => d (Sum.inr k)) :=
        Finset.single_le_sum (f := fun k : Fin n => ((d (Sum.inl k) : ℝ) + (d (Sum.inr k) : ℝ)) * μ k)
          (fun k _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (le_of_lt (hμ k))) (Finset.mem_univ i)
      linarith
    rw [hα0, hβ0]
    ext s; rcases s with k | k <;> rfl
  have hpC : p = MvPolynomial.C (p.coeff 0) := by
    ext d
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hnot : d ∉ p.support := fun hm => hd0 (hsupp d hm)
      have hc0 : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
      have h0d : (0 : (Fin n ⊕ Fin n) →₀ ℕ) ≠ d := Ne.symm hd0
      have hcC : (MvPolynomial.C (p.coeff 0) : Poly (Fin n)).coeff d = 0 := by
        simp [MvPolynomial.coeff_C, h0d]
      rw [hc0, hcC]
  rw [hpC]
  simp [Poly.toFn]

/-- Leading coefficient identity `L_n = ∂_n + ∑_{j < n} a_j ∂_j`: the `∂_{z_n}`-coefficient of
`L_n` is identically `1`. -/
theorem coeff_last_eq_one {μ : Fin n → ℝ} {L_n : VField n} (h : IsCodimOneField μ L_n)
    (z : Cn n) :
    L_n.coeff ⟨n - 1, by have := h.hn; omega⟩ z = 1 := by
  have hn := h.hn
  rcases h.L_homog ⟨n - 1, by omega⟩ with ⟨p, hp, hfn⟩
  rw [sub_self] at hp
  have hconst := toFn_eq_const_of_mem_Hclass_zero h.μ_pos hp z
  have h0 : L_n.coeff ⟨n - 1, by omega⟩ 0 = 1 := by
    simp [VField.coeff, h.L_zero]
  rw [hfn, hconst, ← hfn, h0]

/-- Every polynomial function `Poly.toFn p` on `Cn n` is real `C^∞`. -/
theorem contDiff_polyToFn (p : Poly (Fin n)) : ContDiff ℝ ∞ (Poly.toFn p) := by
  have heq : Poly.toFn p =
      fun z : Cn n => (realPolyEval (rePolyToRealPoly p) z : ℂ) +
        (realPolyEval (imPolyToRealPoly p) z : ℂ) * Complex.I := by
    funext z
    rw [realPolyEval_rePolyToRealPoly, realPolyEval_imPolyToRealPoly]
    exact (Complex.re_add_im (Poly.toFn p z)).symm
  rw [heq]
  have hre : ContDiff ℝ ∞ (fun z : Cn n => (realPolyEval (rePolyToRealPoly p) z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_realPolyEval _)
  have him : ContDiff ℝ ∞ (fun z : Cn n => (realPolyEval (imPolyToRealPoly p) z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_realPolyEval _)
  exact hre.add (him.mul contDiff_const)

theorem contDiff_L {μ : Fin n → ℝ} {L_n : VField n} (h : IsCodimOneField μ L_n) :
    ContDiff ℝ ∞ L_n := by
  rw [← contDiffOn_univ, VField.contDiffOn_iff_coeff]
  intro k
  rcases h.L_homog k with ⟨p, _, hfn⟩
  rw [hfn, contDiffOn_univ]
  exact contDiff_polyToFn p

theorem fieldX1_hol_zero {μ : Fin n → ℝ} {L_n : VField n} (h : IsCodimOneField μ L_n) :
    (fieldX1 L_n).hol 0 = realBasis ⟨2 * n - 2, by have := h.hn; omega⟩ := by
  have hn := h.hn
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have heq : (⟨2 * lastIdx.val, by have := lastIdx.isLt; omega⟩ : Fin (2 * n)) =
      ⟨2 * n - 2, by omega⟩ := Fin.ext (by simp [lastIdx]; omega)
  rw [← heq, realBasis_even]
  exact h.L_zero

theorem fieldX2_hol_zero {μ : Fin n → ℝ} {L_n : VField n} (h : IsCodimOneField μ L_n) :
    (fieldX2 L_n).hol 0 = realBasis ⟨2 * n - 1, by have := h.hn; omega⟩ := by
  have hn := h.hn
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have heq : (⟨2 * lastIdx.val + 1, by have := lastIdx.isLt; omega⟩ : Fin (2 * n)) =
      ⟨2 * n - 1, by omega⟩ := Fin.ext (by simp [lastIdx]; omega)
  rw [← heq, realBasis_odd]
  simp [h.L_zero, lastIdx]

/-- At `0`, `X_{2n-1}(0) = ∂_{x_{2n-1}}` and `X_{2n}(0) = ∂_{x_{2n}}` are `ℝ`-linearly independent. -/
theorem linearIndependent_fieldX_zero {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) :
    LinearIndependent ℝ ![((fieldX1 L_n).hol 0), ((fieldX2 L_n).hol 0)] := by
  have hn := h.hn
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h.fieldX1_hol_zero,
    h.fieldX2_hol_zero] at hc
  fin_cases i
  · have h1 := congrArg (realCoord ⟨2 * n - 2, by omega⟩) hc
    have hne : (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * n - 1, by omega⟩ := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    simpa [realCoord_add, realCoord_smul, realCoord_realBasis, hne] using h1
  · have h2 := congrArg (realCoord ⟨2 * n - 1, by omega⟩) hc
    have hne : (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * n - 2, by omega⟩ := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    simpa [realCoord_add, realCoord_smul, realCoord_realBasis, hne] using h2

/-- Under `IsCodimOneField μ L_n`, the bracket dimension satisfies `2 ≤ orbitDim L_n` (`m ≥ 2`). -/
theorem two_le_orbitDim {μ : Fin n → ℝ} {L_n : VField n} (h : IsCodimOneField μ L_n) :
    2 ≤ orbitDim L_n := by
  let v : Fin 2 → Cn n := ![((fieldX1 L_n).hol 0), ((fieldX2 L_n).hol 0)]
  have hsub : Submodule.span ℝ (Set.range v) ≤ bracketSpanAt L_n 0 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact fieldX1_hol_mem_bracketSpanAt L_n 0
    · exact fieldX2_hol_mem_bracketSpanAt L_n 0
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 2 :=
    (finrank_span_eq_card h.linearIndependent_fieldX_zero).trans (Fintype.card_fin 2)
  calc 2 = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := hfin.symm
    _ ≤ Module.finrank ℝ (bracketSpanAt L_n 0) := Submodule.finrank_mono hsub
    _ = orbitDim L_n := rfl

/-- When `orbitDim L_n = 2` (`m = 2`), the bracket span at `0` equals the `2`-plane
`span_ℝ {X_{2n-1}(0), X_{2n}(0)}` (used in `c84:aux:W3-no-zn` Step 3 without invoking Lemma 7.1). -/
theorem bracketSpanAt_zero_eq_of_orbitDim_eq_two {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) (hm : orbitDim L_n = 2) :
    bracketSpanAt L_n 0 = Submodule.span ℝ {(fieldX1 L_n).hol 0, (fieldX2 L_n).hol 0} := by
  let v : Fin 2 → Cn n := ![((fieldX1 L_n).hol 0), ((fieldX2 L_n).hol 0)]
  have hrange : Set.range v = {(fieldX1 L_n).hol 0, (fieldX2 L_n).hol 0} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hsub : Submodule.span ℝ (Set.range v) ≤ bracketSpanAt L_n 0 := by
    rw [hrange, Submodule.span_le]
    rintro x (rfl | rfl)
    · exact fieldX1_hol_mem_bracketSpanAt L_n 0
    · exact fieldX2_hol_mem_bracketSpanAt L_n 0
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) =
      Module.finrank ℝ (bracketSpanAt L_n 0) := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 2 :=
      (finrank_span_eq_card h.linearIndependent_fieldX_zero).trans (Fintype.card_fin 2)
    exact h1.trans hm.symm
  rw [← hrange]
  exact (Submodule.eq_of_le_of_finrank_eq hsub hfin).symm

/-- Bridge to the hypotheses of `c84:lem:7.1`: `X_{2n-1}` has leading components `(1, 0)` on
`(x_{2n-1}, x_{2n})` and real homogeneous polynomial components of weight
`1/Λ'_q - 1/Λ'_{2n}` for `q < 2n - 2`. -/
theorem exists_realPoly_fieldX1 {μ : Fin n → ℝ} {L_n : VField n} (h : IsCodimOneField μ L_n) :
    (∀ z : Cn n,
      realCoord ⟨2 * n - 2, by have := h.hn; omega⟩ ((fieldX1 L_n).hol z) = 1 ∧
      realCoord ⟨2 * n - 1, by have := h.hn; omega⟩ ((fieldX1 L_n).hol z) = 0) ∧
    ∀ q : Fin (2 * n), q.val < 2 * n - 2 →
      ∃ P : MvPolynomial (Fin (2 * n)) ℝ,
        MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) P
          (doubledRecip μ q - doubledRecip μ ⟨2 * n - 1, by have := h.hn; omega⟩) ∧
        ∀ z : Cn n, realCoord q ((fieldX1 L_n).hol z) = realPolyEval P z := by
  have hn := h.hn
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  refine ⟨fun z => ?_, fun q hq => ?_⟩
  · have hlast : L_n.coeff lastIdx z = 1 := h.coeff_last_eq_one z
    have hev : (⟨2 * lastIdx.val, by have := lastIdx.isLt; omega⟩ : Fin (2 * n)) =
        ⟨2 * n - 2, by omega⟩ := Fin.ext (by simp [lastIdx]; omega)
    have hod : (⟨2 * lastIdx.val + 1, by have := lastIdx.isLt; omega⟩ : Fin (2 * n)) =
        ⟨2 * n - 1, by omega⟩ := Fin.ext (by simp [lastIdx]; omega)
    rw [← hev, ← hod, realCoord_even, realCoord_odd]
    change (L_n.coeff lastIdx z).re = 1 ∧ (L_n.coeff lastIdx z).im = 0
    rw [hlast]
    simp
  · let j : Fin n := ⟨q.val / 2, by have := q.isLt; omega⟩
    rcases h.L_homog j with ⟨p, hp, hfn⟩
    have hw : μ j - μ lastIdx =
        doubledRecip μ q - doubledRecip μ ⟨2 * n - 1, by omega⟩ := by
      rw [doubledRecip_last hn]
      rfl
    rw [hw] at hp
    by_cases hpar : q.val % 2 = 0
    · refine ⟨rePolyToRealPoly p, isWeightedHomogeneous_rePolyToRealPoly hp, fun z => ?_⟩
      rw [realPolyEval_rePolyToRealPoly, ← hfn]
      simp [realCoord, hpar, VField.coeff, j]
    · refine ⟨imPolyToRealPoly p, isWeightedHomogeneous_imPolyToRealPoly hp, fun z => ?_⟩
      rw [realPolyEval_imPolyToRealPoly, ← hfn]
      simp [realCoord, hpar, VField.coeff, j]

/-- Bridge to the hypotheses of `c84:lem:7.1`: `X_{2n}` has leading components `(0, 1)` on
`(x_{2n-1}, x_{2n})` and real homogeneous polynomial components of weight
`1/Λ'_q - 1/Λ'_{2n}` for `q < 2n - 2`. -/
theorem exists_realPoly_fieldX2 {μ : Fin n → ℝ} {L_n : VField n} (h : IsCodimOneField μ L_n) :
    (∀ z : Cn n,
      realCoord ⟨2 * n - 2, by have := h.hn; omega⟩ ((fieldX2 L_n).hol z) = 0 ∧
      realCoord ⟨2 * n - 1, by have := h.hn; omega⟩ ((fieldX2 L_n).hol z) = 1) ∧
    ∀ q : Fin (2 * n), q.val < 2 * n - 2 →
      ∃ P : MvPolynomial (Fin (2 * n)) ℝ,
        MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) P
          (doubledRecip μ q - doubledRecip μ ⟨2 * n - 1, by have := h.hn; omega⟩) ∧
        ∀ z : Cn n, realCoord q ((fieldX2 L_n).hol z) = realPolyEval P z := by
  have hn := h.hn
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  refine ⟨fun z => ?_, fun q hq => ?_⟩
  · have hlast : L_n.coeff lastIdx z = 1 := h.coeff_last_eq_one z
    have hev : (⟨2 * lastIdx.val, by have := lastIdx.isLt; omega⟩ : Fin (2 * n)) =
        ⟨2 * n - 2, by omega⟩ := Fin.ext (by simp [lastIdx]; omega)
    have hod : (⟨2 * lastIdx.val + 1, by have := lastIdx.isLt; omega⟩ : Fin (2 * n)) =
        ⟨2 * n - 1, by omega⟩ := Fin.ext (by simp [lastIdx]; omega)
    rw [← hev, ← hod, realCoord_even, realCoord_odd]
    change (Complex.I * L_n.coeff lastIdx z).re = 0 ∧
      (Complex.I * L_n.coeff lastIdx z).im = 1
    rw [hlast]
    simp
  · let j : Fin n := ⟨q.val / 2, by have := q.isLt; omega⟩
    rcases h.L_homog j with ⟨p, hp, hfn⟩
    have hw : μ j - μ lastIdx =
        doubledRecip μ q - doubledRecip μ ⟨2 * n - 1, by omega⟩ := by
      rw [doubledRecip_last hn]
      rfl
    rw [hw] at hp
    by_cases hpar : q.val % 2 = 0
    · have hneg : (-imPolyToRealPoly p : MvPolynomial (Fin (2 * n)) ℝ) =
          MvPolynomial.C (-1 : ℝ) * imPolyToRealPoly p := by simp
      refine ⟨-imPolyToRealPoly p, ?_, fun z => ?_⟩
      · rw [hneg]
        exact isWeightedHomogeneous_C_mul (-1 : ℝ) (isWeightedHomogeneous_imPolyToRealPoly hp)
      · simp only [realPolyEval, map_neg]
        change realCoord q ((Complex.I • L_n) z) = -realPolyEval (imPolyToRealPoly p) z
        rw [realPolyEval_imPolyToRealPoly, ← hfn]
        simp [realCoord, hpar, VField.coeff, j]
    · refine ⟨rePolyToRealPoly p, isWeightedHomogeneous_rePolyToRealPoly hp, fun z => ?_⟩
      change realCoord q ((Complex.I • L_n) z) = realPolyEval (rePolyToRealPoly p) z
      rw [realPolyEval_rePolyToRealPoly, ← hfn]
      simp [realCoord, hpar, VField.coeff, j]

end IsCodimOneField

/-! ## 4. Polynomial graph submanifolds over `ℝ^I` -/

/-- Polynomial map `h : ℝ^{2n} → ℂⁿ` assembled from coordinate polynomials `hPoly`. -/
noncomputable def polyRealMap (hPoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ)
    (x : Fin (2 * n) → ℝ) : Cn n :=
  ofRealCoords fun q => MvPolynomial.eval x (hPoly q)

@[simp] theorem realCoord_polyRealMap (hPoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ)
    (x : Fin (2 * n) → ℝ) (q : Fin (2 * n)) :
    realCoord q (polyRealMap hPoly x) = MvPolynomial.eval x (hPoly q) := by
  simp [polyRealMap]

theorem contDiff_polyRealMap (hPoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ) :
    ContDiff ℝ ∞ (polyRealMap hPoly) :=
  contDiff_ofRealCoords.comp (contDiff_pi.mpr fun q => contDiff_mvPolyEval (hPoly q))

/-- Coordinate mask zeroing entries outside `I ⊆ Fin (2 * n)`. -/
def maskCoords (I : Finset (Fin (2 * n))) (x : Fin (2 * n) → ℝ) (q : Fin (2 * n)) : ℝ :=
  if q ∈ I then x q else 0

/-- Continuous `ℝ`-linear map projecting `z : Cn n` to its real coordinates supported on `I`. -/
noncomputable def maskRealCoordsCLM (I : Finset (Fin (2 * n))) : Cn n →L[ℝ] (Fin (2 * n) → ℝ) :=
  ContinuousLinearMap.pi fun q => if q ∈ I then realCoordCLM q else 0

@[simp] theorem maskRealCoordsCLM_apply (I : Finset (Fin (2 * n))) (z : Cn n) :
    maskRealCoordsCLM I z = maskCoords I (realCoords z) := by
  funext q
  by_cases hq : q ∈ I <;> simp [maskRealCoordsCLM, maskCoords, hq]

theorem eval_eq_of_vars_subset {I : Finset (Fin (2 * n))} {P : MvPolynomial (Fin (2 * n)) ℝ}
    (hvars : P.vars ⊆ I) {x y : Fin (2 * n) → ℝ} (heq : ∀ i ∈ I, x i = y i) :
    MvPolynomial.eval x P = MvPolynomial.eval y P := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hmem_vars : i ∈ P.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨d, hd, hi⟩
  rw [heq i (hvars hmem_vars)]

theorem eval_maskCoords_eq {I : Finset (Fin (2 * n))} {P : MvPolynomial (Fin (2 * n)) ℝ}
    (hvars : P.vars ⊆ I) (x : Fin (2 * n) → ℝ) :
    MvPolynomial.eval (maskCoords I x) P = MvPolynomial.eval x P :=
  eval_eq_of_vars_subset hvars fun i hi => by simp [maskCoords, hi]

theorem fderiv_realPolyEval_eq_zero_of_vars_subset {I : Finset (Fin (2 * n))}
    {P : MvPolynomial (Fin (2 * n)) ℝ} (hvars : P.vars ⊆ I) (z w : Cn n)
    (hw : ∀ i ∈ I, realCoord i w = 0) :
    fderiv ℝ (realPolyEval P) z w = 0 := by
  have heq : realPolyEval P = (fun x => MvPolynomial.eval x P) ∘ maskRealCoordsCLM I := by
    funext u
    simp [realPolyEval, eval_maskCoords_eq hvars]
  have hg_diff : DifferentiableAt ℝ (fun x => MvPolynomial.eval x P) (maskRealCoordsCLM I z) :=
    (contDiff_mvPolyEval P).contDiffAt.differentiableAt (by simp)
  have hf := (hg_diff.hasFDerivAt.comp z (maskRealCoordsCLM I).hasFDerivAt).fderiv
  have hw0 : maskRealCoordsCLM I w = 0 := by
    funext q
    by_cases hq : q ∈ I <;> simp [maskRealCoordsCLM, hq, hw]
  rw [heq, hf, ContinuousLinearMap.comp_apply, hw0, map_zero]

section GraphLemmas

variable {I : Finset (Fin (2 * n))} {hPoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ}

theorem polyRealMap_congr_on_I (hvars : ∀ q : Fin (2 * n), (hPoly q).vars ⊆ I)
    {x y : Fin (2 * n) → ℝ} (heq : ∀ i ∈ I, x i = y i) :
    polyRealMap hPoly x = polyRealMap hPoly y := by
  apply realCoord_ext
  intro q
  simp only [realCoord_polyRealMap]
  exact eval_eq_of_vars_subset (hvars q) heq

theorem range_polyRealMap_eq_fixed (hvars : ∀ q : Fin (2 * n), (hPoly q).vars ⊆ I)
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i) :
    Set.range (polyRealMap hPoly) = {z : Cn n | polyRealMap hPoly (realCoords z) = z} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    apply polyRealMap_congr_on_I hvars
    intro i hi
    simp [hid i hi]
  · intro hz
    exact ⟨realCoords z, hz⟩

theorem range_polyRealMap_eq_graph (hvars : ∀ q : Fin (2 * n), (hPoly q).vars ⊆ I)
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i) :
    Set.range (polyRealMap hPoly) =
      {z : Cn n | ∀ q ∉ I, realCoord q z = MvPolynomial.eval (realCoords z) (hPoly q)} := by
  rw [range_polyRealMap_eq_fixed hvars hid]
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz q _
    have := congrArg (realCoord q) hz
    simpa [realCoord_polyRealMap] using this.symm
  · intro hgraph
    apply realCoord_ext
    intro q
    by_cases hq : q ∈ I
    · simp [hid q hq]
    · simp [hgraph q hq]

/-- Every polynomial graph `M = h(ℝ^I)` is an embedded smooth submanifold of real codimension
`2n - |I|`. -/
theorem isEmbeddedSubmanifoldCodim_range_polyRealMap
    (hvars : ∀ q : Fin (2 * n), (hPoly q).vars ⊆ I)
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i) :
    IsEmbeddedSubmanifoldCodim (2 * n - I.card) (Set.range (polyRealMap hPoly)) := by
  classical
  have hcard : Fintype.card ↥(Iᶜ) = 2 * n - I.card := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  let e : Fin (2 * n - I.card) ≃ ↥(Iᶜ) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let ρ : Fin (2 * n - I.card) → Cn n → ℝ :=
    fun r z => realCoord (e r).1 z - realPolyEval (hPoly (e r).1) z
  intro z _
  refine ⟨Set.univ, ρ, isOpen_univ, Set.mem_univ z, fun r => ?_, fun w _ => ?_, ?_⟩
  · exact ((contDiff_realCoord _).sub (contDiff_realPolyEval _)).contDiffOn
  · rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hmem_not : (e s).1 ∉ I := Finset.mem_compl.mp (e s).2
    have hbasis_I : ∀ i ∈ I, realCoord i (realBasis (e s).1) = 0 := by
      intro i hi
      have hne : i ≠ (e s).1 := fun heq => hmem_not (heq ▸ hi)
      simp [realCoord_realBasis, hne]
    have hval := congrArg (fun L : Cn n →L[ℝ] ℝ => L (realBasis (e s).1)) hc
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, zero_apply] at hval
    have hterm : ∀ r : Fin (2 * n - I.card),
        fderiv ℝ (ρ r) w (realBasis (e s).1) = if r = s then 1 else 0 := by
      intro r
      have hd1 : HasFDerivAt (realCoord (e r).1) (realCoordCLM (e r).1) w :=
        hasFDerivAt_realCoord (e r).1 w
      have hd2 : DifferentiableAt ℝ (realPolyEval (hPoly (e r).1)) w :=
        (contDiff_realPolyEval (hPoly (e r).1)).contDiffAt.differentiableAt (by simp)
      change fderiv ℝ (realCoord (e r).1 - realPolyEval (hPoly (e r).1)) w (realBasis (e s).1) = _
      rw [(hd1.sub hd2.hasFDerivAt).fderiv, sub_apply, realCoordCLM_apply,
        fderiv_realPolyEval_eq_zero_of_vars_subset (hvars (e r).1) w _ hbasis_I, sub_zero,
        realCoord_realBasis]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : (e r).1 ≠ (e s).1 := fun heq => hrs (e.injective (Subtype.ext heq))
        simp [hrs, hne]
    simpa [hterm] using hval
  · rw [Set.inter_univ, range_polyRealMap_eq_graph hvars hid]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, ρ, realPolyEval, sub_eq_zero]
    constructor
    · intro hw r
      exact hw (e r).1 (Finset.mem_compl.mp (e r).2)
    · intro hw q hq
      let qsub : ↥(Iᶜ) := ⟨q, Finset.mem_compl.mpr hq⟩
      simpa [e.apply_symm_apply qsub] using hw (e.symm qsub)

/-- A tangent vector to the polynomial graph `M = h(ℝ^I)` is uniquely determined by its
`I`-coordinates. -/
theorem eq_zero_of_mem_realTangent_of_realCoord_I_zero
    (hvars : ∀ q : Fin (2 * n), (hPoly q).vars ⊆ I)
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i)
    {z w : Cn n} (htan : w ∈ realTangent (Set.range (polyRealMap hPoly)) z)
    (hwI : ∀ i ∈ I, realCoord i w = 0) :
    w = 0 := by
  apply realCoord_ext
  intro q
  rw [realCoord_zero]
  by_cases hq : q ∈ I
  · exact hwI q hq
  · let ρ : Cn n → ℝ := fun u => realCoord q u - realPolyEval (hPoly q) u
    have hvan : ρ ∈ localVanishingFns (Set.range (polyRealMap hPoly)) z := by
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ z,
        ((contDiff_realCoord q).sub (contDiff_realPolyEval (hPoly q))).contDiffOn, ?_⟩
      rintro u ⟨hu, _⟩
      rw [range_polyRealMap_eq_graph hvars hid] at hu
      simp [ρ, realPolyEval, hu q hq]
    have hfd0 : fderiv ℝ ρ z w = 0 := htan ρ hvan
    have hd1 : HasFDerivAt (realCoord q) (realCoordCLM q) z := hasFDerivAt_realCoord q z
    have hd2 : DifferentiableAt ℝ (realPolyEval (hPoly q)) z :=
      (contDiff_realPolyEval (hPoly q)).contDiffAt.differentiableAt (by simp)
    change fderiv ℝ (realCoord q - realPolyEval (hPoly q)) z w = 0 at hfd0
    rw [(hd1.sub hd2.hasFDerivAt).fderiv, sub_apply, realCoordCLM_apply,
      fderiv_realPolyEval_eq_zero_of_vars_subset (hvars q) z w hwI, sub_zero] at hfd0
    exact hfd0

/-- Coordinate line `τ ↦ y + τ e_i` in `ℝ^{2n}` (`Fin (2 * n) → ℝ`). -/
def coordLine (y : Fin (2 * n) → ℝ) (i : Fin (2 * n)) (τ : ℝ) (q : Fin (2 * n)) : ℝ :=
  y q + if q = i then τ else 0

@[simp] theorem coordLine_apply (y : Fin (2 * n) → ℝ) (i : Fin (2 * n)) (τ : ℝ)
    (q : Fin (2 * n)) :
    coordLine y i τ q = y q + if q = i then τ else 0 := rfl

@[simp] theorem coordLine_zero (y : Fin (2 * n) → ℝ) (i : Fin (2 * n)) :
    coordLine y i 0 = y := by
  funext q
  simp [coordLine]

theorem coordLine_eq_add_single (y : Fin (2 * n) → ℝ) (i : Fin (2 * n)) (τ : ℝ) :
    coordLine y i τ = y + Pi.single (M := fun _ => ℝ) i τ := by
  funext q
  by_cases hqi : q = i
  · subst hqi; simp [coordLine]
  · simp [coordLine, hqi]

theorem exists_hasDerivAt_curve_in_set (M : Set (Cn n)) {γ : ℝ → Cn n}
    (hγ_smooth : ContDiff ℝ ∞ γ) (hγ_mem : ∀ τ : ℝ, γ τ ∈ M) (τ₀ : ℝ) :
    ∃ v : Cn n, HasDerivAt γ v τ₀ ∧ v ∈ realTangent M (γ τ₀) := by
  have hγ_diff : DifferentiableAt ℝ γ τ₀ := hγ_smooth.contDiffAt.differentiableAt (by simp)
  refine ⟨deriv γ τ₀, hγ_diff.hasDerivAt, ?_⟩
  intro φ ⟨W, hW, hzW, hφ, hvan⟩
  have hev_W : ∀ᶠ τ in nhds τ₀, γ τ ∈ W := hγ_diff.continuousAt.eventually (hW.mem_nhds hzW)
  have hev_zero : (φ ∘ γ) =ᶠ[nhds τ₀] 0 :=
    hev_W.mono fun τ hτ => hvan (γ τ) ⟨hγ_mem τ, hτ⟩
  have hφ_diff : DifferentiableAt ℝ φ (γ τ₀) :=
    (hφ.contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp)
  have hcomp : HasDerivAt (φ ∘ γ) (fderiv ℝ φ (γ τ₀) (deriv γ τ₀)) τ₀ :=
    hφ_diff.hasFDerivAt.comp_hasDerivAt τ₀ hγ_diff.hasDerivAt
  have hzero_deriv : HasDerivAt (0 : ℝ → ℝ) 0 τ₀ := hasDerivAt_const τ₀ 0
  exact hcomp.unique (hzero_deriv.congr_of_eventuallyEq hev_zero)

/-- Along each coordinate line `τ ↦ h(y + τ e_i)` (`i ∈ I`), the velocity vector lies in
`T_{h(y + τ₀ e_i)} M` and has `I`-coordinates `δ_{i, i'}`. -/
theorem exists_hasDerivAt_polyRealMap_single
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i)
    {i : Fin (2 * n)} (hi : i ∈ I) (y : Fin (2 * n) → ℝ) (τ₀ : ℝ) :
    ∃ v : Cn n,
      HasDerivAt (fun τ : ℝ => polyRealMap hPoly (coordLine y i τ)) v τ₀ ∧
      v ∈ realTangent (Set.range (polyRealMap hPoly)) (polyRealMap hPoly (coordLine y i τ₀)) ∧
      ∀ i' ∈ I, realCoord i' v = if i = i' then 1 else 0 := by
  let eVec : Fin (2 * n) → ℝ := fun q => if q = i then 1 else 0
  let Llin : ℝ →L[ℝ] (Fin (2 * n) → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight eVec
  have hlin_eq : (fun τ : ℝ => coordLine y i τ) = fun τ : ℝ => y + Llin τ := by
    funext τ q
    simp [coordLine, Llin, eVec]
  have hlin : ContDiff ℝ ∞ (fun τ : ℝ => coordLine y i τ) := by
    rw [hlin_eq]
    exact contDiff_const.add Llin.contDiff
  let γ : ℝ → Cn n := fun τ => polyRealMap hPoly (coordLine y i τ)
  have hγ_smooth : ContDiff ℝ ∞ γ := (contDiff_polyRealMap hPoly).comp hlin
  obtain ⟨v, hderiv, hv_tan⟩ :=
    exists_hasDerivAt_curve_in_set (Set.range (polyRealMap hPoly)) hγ_smooth
      (fun τ => ⟨coordLine y i τ, rfl⟩) τ₀
  refine ⟨v, hderiv, hv_tan, fun i' hi' => ?_⟩
  have hd1 : HasDerivAt (realCoord i' ∘ γ) (realCoord i' v) τ₀ := by
    rw [← realCoordCLM_apply i' v]
    exact (hasFDerivAt_realCoord i' (γ τ₀)).comp_hasDerivAt τ₀ hderiv
  by_cases hii' : i = i'
  · subst hii'
    have hcoord : (realCoord i ∘ γ) = (fun _ : ℝ => y i) + id := by
      funext τ
      simp [Function.comp_apply, γ, hid i hi]
    rw [hcoord] at hd1
    have hd2 : HasDerivAt ((fun _ : ℝ => y i) + id) (0 + 1) τ₀ :=
      (hasDerivAt_const τ₀ (y i)).add (hasDerivAt_id τ₀)
    have hv1 := hd1.unique hd2
    simp [hv1]
  · have hcoord : (realCoord i' ∘ γ) = fun _ : ℝ => y i' := by
      funext τ
      have hne : i' ≠ i := Ne.symm hii'
      simp [Function.comp_apply, γ, hid i' hi', hne]
    rw [hcoord] at hd1
    have hv0 := hd1.unique (hasDerivAt_const τ₀ (y i'))
    simp [hii', hv0]

end GraphLemmas

/-! ## 5. Orbit-manifold witness `OrbitData` and total `orbitM` (`c84:aux:W3-def-M`) -/

/-- Witness structure for the homogeneous orbit manifold of `c84:lem:7.1` specialized to
`Q = {1, …, 2n}`, `Λ' = (λ_1, λ_1, …, λ_n, λ_n)`, and `X_{2n-1}, X_{2n}` on `ℂⁿ = ℝ^{2n}`
(`c84:aux:W3-def-M`). -/
structure OrbitData (μ : Fin n → ℝ) (L_n : VField n) where
  /-- Ambient complex dimension is positive (`2n ≥ 2`). -/
  hn : 0 < n
  /-- Coordinate subset `I = {i_1 < ⋯ < i_m} ⊆ Fin (2 * n)`. -/
  I : Finset (Fin (2 * n))
  /-- `2n - 1 ∈ I` (0-based `2n - 2`), giving `i_{m-1} = 2n - 1`. -/
  mem_I_penult : ⟨2 * n - 2, by omega⟩ ∈ I
  /-- `2n ∈ I` (0-based `2n - 1`), giving `i_m = 2n`. -/
  mem_I_last : ⟨2 * n - 1, by omega⟩ ∈ I
  /-- Coordinate polynomials `h_q ∈ ℝ[x_1, …, x_{2n}]` of `h : ℝ^I → ℝ^{2n}`. -/
  hPoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ
  /-- Each `h_q` depends only on variables in `I`. -/
  hPoly_vars : ∀ q : Fin (2 * n), (hPoly q).vars ⊆ I
  /-- Clause `(i)` of `c84:lem:7.1`: `h_i(x_I) = x_i` for `i ∈ I`. -/
  hPoly_id : ∀ i ∈ I, hPoly i = MvPolynomial.X i
  /-- Clause `(ii)` of `c84:lem:7.1`: `h_q ∈ ℋ(1/Λ'_q; (Λ'_i)_{i ∈ I})`. -/
  hPoly_homog : ∀ q : Fin (2 * n),
    MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) (hPoly q) (doubledRecip μ q)
  /-- Vanishing at the origin `h_q(0) = 0` (automatic from `hPoly_homog` when `μ > 0`; see
  `OrbitData.ofPosRecip`). -/
  hPoly_zero : ∀ q : Fin (2 * n), MvPolynomial.eval 0 (hPoly q) = 0
  /-- Clause `(iii)` & `(iv)` of `c84:lem:7.1`: `X_{2n-1}, X_{2n}` and all their right-normed
  iterated brackets are tangent to `M = h(ℝ^I)` at every point of `M`. -/
  brackets_tangent : ∀ B ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n},
    ∀ z ∈ Set.range (polyRealMap hPoly), B.hol z ∈ realTangent (Set.range (polyRealMap hPoly)) z
  /-- Polynomial vector fields `Z_i` (`i ∈ I`, `zeroCVField` for `i ∉ I`) of `c84:lem:7.1` `(iv)`. -/
  Z : Fin (2 * n) → CVField n
  /-- Normalization outside `I`: `Z q = zeroCVField` for `q ∉ I`. -/
  Z_out : ∀ q ∉ I, Z q = zeroCVField
  /-- Clause `(iv)` of `c84:lem:7.1`: each `Z_i` (`i ∈ I`) lies in the real-polynomial module
  generated by right-normed brackets of `{X_{2n-1}, X_{2n}}`. -/
  Z_comb : ∀ i ∈ I, InRealPolyBracketModule {fieldX1 L_n, fieldX2 L_n} (Z i)
  /-- Clause `(iv)` of `c84:lem:7.1`: `dx_{i'}(Z_i) = δ_{i, i'}` on `M` for `i, i' ∈ I`. -/
  Z_kronecker : ∀ i ∈ I, ∀ i' ∈ I, ∀ z ∈ Set.range (polyRealMap hPoly),
    realCoord i' ((Z i).hol z) = if i = i' then 1 else 0

namespace OrbitData

/-- Construct `OrbitData μ L_n` when `∀ j, 0 < μ j`, deriving `hPoly_zero` automatically from
`hPoly_homog`. -/
def ofPosRecip {μ : Fin n → ℝ} {L_n : VField n} (hn : 0 < n) (hμ : ∀ j : Fin n, 0 < μ j)
    (I : Finset (Fin (2 * n)))
    (hpen : ⟨2 * n - 2, by omega⟩ ∈ I) (hlast : ⟨2 * n - 1, by omega⟩ ∈ I)
    (hPoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ)
    (hvars : ∀ q, (hPoly q).vars ⊆ I)
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i)
    (hhomog : ∀ q, MvPolynomial.IsWeightedHomogeneous (doubledRecip μ) (hPoly q) (doubledRecip μ q))
    (hbtan : ∀ B ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n},
      ∀ z ∈ Set.range (polyRealMap hPoly), B.hol z ∈ realTangent (Set.range (polyRealMap hPoly)) z)
    (Z : Fin (2 * n) → CVField n) (hZout : ∀ q ∉ I, Z q = zeroCVField)
    (hZcomb : ∀ i ∈ I, InRealPolyBracketModule {fieldX1 L_n, fieldX2 L_n} (Z i))
    (hZkron : ∀ i ∈ I, ∀ i' ∈ I, ∀ z ∈ Set.range (polyRealMap hPoly),
      realCoord i' ((Z i).hol z) = if i = i' then 1 else 0) :
    OrbitData μ L_n where
  hn := hn
  I := I
  mem_I_penult := hpen
  mem_I_last := hlast
  hPoly := hPoly
  hPoly_vars := hvars
  hPoly_id := hid
  hPoly_homog := hhomog
  hPoly_zero := fun q => eval_zero_of_isWeightedHomogeneous_pos (doubledRecip_pos hμ q) (hhomog q)
  brackets_tangent := hbtan
  Z := Z
  Z_out := hZout
  Z_comb := hZcomb
  Z_kronecker := hZkron

/-- Dimension `m = |I|` of an `OrbitData` witness (proved equal to `orbitDim L_n` in
`card_I_eq_orbitDim`). -/
def m {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n) : ℕ :=
  O.I.card

/-- Polynomial parameterization `h : ℝ^{2n} → ℂⁿ` of `O`. -/
noncomputable def h {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n)
    (x : Fin (2 * n) → ℝ) : Cn n :=
  polyRealMap O.hPoly x

/-- Orbit submanifold `M = h(ℝ^I) ⊆ ℂⁿ` of `O`. -/
def M {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n) : Set (Cn n) :=
  Set.range O.h

@[simp] theorem h_zero {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n) :
    O.h 0 = 0 := by
  apply realCoord_ext
  intro q
  rw [OrbitData.h, realCoord_polyRealMap, O.hPoly_zero q, realCoord_zero]

theorem zero_mem_M {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n) :
    (0 : Cn n) ∈ O.M :=
  ⟨0, O.h_zero⟩

theorem two_le_card_I {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n) :
    2 ≤ O.I.card := by
  have hn := O.hn
  have hsub : ({⟨2 * n - 2, by omega⟩, ⟨2 * n - 1, by omega⟩} : Finset (Fin (2 * n))) ⊆ O.I := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact O.mem_I_penult
    · rw [Finset.mem_singleton.mp hq']
      exact O.mem_I_last
  have hne : (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * n - 1, by omega⟩ := by
    intro he; have := congrArg Fin.val he; simp at this; omega
  calc 2 = ({⟨2 * n - 2, by omega⟩, ⟨2 * n - 1, by omega⟩} : Finset (Fin (2 * n))).card :=
        (Finset.card_pair hne).symm
    _ ≤ O.I.card := Finset.card_le_card hsub

theorem X1_tangent {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n) :
    ∀ z ∈ O.M, (fieldX1 L_n).hol z ∈ realTangent O.M z :=
  O.brackets_tangent (fieldX1 L_n) (mem_rightBrackets_of_mem (by simp))

theorem X2_tangent {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n) :
    ∀ z ∈ O.M, (fieldX2 L_n).hol z ∈ realTangent O.M z :=
  O.brackets_tangent (fieldX2 L_n) (mem_rightBrackets_of_mem (by simp))

theorem Z_bar_eq_hol {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n)
    (q : Fin (2 * n)) :
    (O.Z q).bar = (O.Z q).hol := by
  by_cases hq : q ∈ O.I
  · refine (O.Z_comb q hq).bar_eq_hol ?_
    rintro X (rfl | rfl) <;> rfl
  · rw [O.Z_out q hq]
    rfl

theorem Z_hol_mem_bracketSpanAt {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n)
    {i : Fin (2 * n)} (hi : i ∈ O.I) (z : Cn n) :
    (O.Z i).hol z ∈ bracketSpanAt L_n z := by
  rcases O.Z_comb i hi with ⟨k, f, B, hB, hsum⟩
  rw [(hsum z).1]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨B r, hB r, rfl⟩

theorem Z_tangent {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n)
    {i : Fin (2 * n)} (hi : i ∈ O.I) {z : Cn n} (hz : z ∈ O.M) :
    (O.Z i).hol z ∈ realTangent O.M z := by
  rcases O.Z_comb i hi with ⟨k, f, B, hB, hsum⟩
  rw [(hsum z).1]
  exact Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (O.brackets_tangent (B r) (hB r) z hz)

/-- Pushforward / integral-curve identity `Z_i|_M = h_*(∂/∂x_i)` (`c84:lem:7.1` `(iv)`,
used directly in `c84:lem:7.3` Step 5). -/
theorem hasDerivAt_h_single {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n)
    {i : Fin (2 * n)} (hi : i ∈ O.I) (y : Fin (2 * n) → ℝ) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ => O.h (coordLine y i τ))
      ((O.Z i).hol (O.h (coordLine y i τ₀))) τ₀ := by
  obtain ⟨v, hderiv, hv_tan, hv_coord⟩ :=
    exists_hasDerivAt_polyRealMap_single O.hPoly_id hi y τ₀
  have hzM : O.h (coordLine y i τ₀) ∈ O.M := ⟨coordLine y i τ₀, rfl⟩
  have hZ_tan :
      (O.Z i).hol (polyRealMap O.hPoly (coordLine y i τ₀)) ∈
        realTangent (Set.range (polyRealMap O.hPoly)) (polyRealMap O.hPoly (coordLine y i τ₀)) :=
    O.Z_tangent hi hzM
  have hdiff_zero : v - (O.Z i).hol (O.h (coordLine y i τ₀)) = 0 := by
    apply eq_zero_of_mem_realTangent_of_realCoord_I_zero O.hPoly_vars O.hPoly_id
      (Submodule.sub_mem _ hv_tan hZ_tan)
    intro i' hi'
    have h1 := hv_coord i' hi'
    have h2 : realCoord i' ((O.Z i).hol (polyRealMap O.hPoly (coordLine y i τ₀))) =
        if i = i' then 1 else 0 :=
      O.Z_kronecker i hi i' hi' _ hzM
    rw [← realCoordCLM_apply, map_sub, realCoordCLM_apply, realCoordCLM_apply, h1, h2, sub_self]
  change HasDerivAt (fun τ : ℝ => O.h (coordLine y i τ)) v τ₀ at hderiv
  rwa [sub_eq_zero.mp hdiff_zero] at hderiv

/-- Every tangent vector `v ∈ T_z M` expands uniquely as `∑_{i ∈ I} dx_i(v) Z_i(z)`. -/
theorem eq_sum_Z_of_mem_realTangent {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n)
    {z : Cn n} (hz : z ∈ O.M) {v : Cn n} (hv : v ∈ realTangent O.M z) :
    v = ∑ i ∈ O.I, realCoord i v • (O.Z i).hol z := by
  have hu_tan : (∑ i ∈ O.I, realCoord i v • (O.Z i).hol z) ∈ realTangent O.M z :=
    Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (O.Z_tangent hi hz)
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_realTangent_of_realCoord_I_zero O.hPoly_vars O.hPoly_id
    (Submodule.sub_mem _ hv hu_tan)
  intro i' hi'
  have hsum_coord : realCoord i' (∑ i ∈ O.I, realCoord i v • (O.Z i).hol z) = realCoord i' v := by
    rw [← realCoordCLM_apply, map_sum]
    simp only [map_smul, realCoordCLM_apply, smul_eq_mul]
    have hcongr : ∀ i ∈ O.I,
        realCoord i v * realCoord i' ((O.Z i).hol z) = if i = i' then realCoord i v else 0 := by
      intro i hi
      rw [O.Z_kronecker i hi i' hi' z hz]
      split_ifs <;> ring
    simp [Finset.sum_congr rfl hcongr, hi']
  rw [← realCoordCLM_apply, map_sub, realCoordCLM_apply, realCoordCLM_apply, hsum_coord, sub_self]

theorem linearIndependent_Z_on_M {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n)
    {z : Cn n} (hz : z ∈ O.M) :
    LinearIndependent ℝ (fun i : ↥O.I => (O.Z i.1).hol z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i'
  have hval := congrArg (realCoordCLM i'.1) hc
  rw [map_sum, map_zero] at hval
  have hcongr : ∀ i : ↥O.I,
      realCoordCLM i'.1 (c i • (O.Z i.1).hol z) = if i = i' then c i else 0 := by
    intro i
    rw [map_smul, realCoordCLM_apply, smul_eq_mul, O.Z_kronecker i.1 i.2 i'.1 i'.2 z hz]
    by_cases hii' : i = i'
    · subst hii'; simp
    · have hne : i.1 ≠ i'.1 := fun he => hii' (Subtype.ext he)
      simp [hii', hne]
  rw [Finset.sum_congr rfl (fun i _ => hcongr i), Finset.sum_ite_eq'] at hval
  simpa only [Finset.mem_univ, ↓reduceIte] using hval

/-- Clause `(iv)` of `c84:lem:7.1`: for every `z ∈ M`, `T_z M` equals the span of the values at `z`
of all iterated brackets of `{X_{2n-1}, X_{2n}}`. -/
theorem realTangent_eq_bracketSpanAt {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n)
    {z : Cn n} (hz : z ∈ O.M) :
    realTangent O.M z = bracketSpanAt L_n z := by
  apply le_antisymm
  · intro v hv
    rw [O.eq_sum_Z_of_mem_realTangent hz hv]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (O.Z_hol_mem_bracketSpanAt hi z)
  · rw [bracketSpanAt, Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    exact O.brackets_tangent B hB z hz

theorem finrank_realTangent {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n)
    {z : Cn n} (hz : z ∈ O.M) :
    Module.finrank ℝ (realTangent O.M z) = O.I.card := by
  let e : ↥O.I → Cn n := fun i => (O.Z i.1).hol z
  have hspan : Submodule.span ℝ (Set.range e) = realTangent O.M z := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact O.Z_tangent i.2 hz
    · intro v hv
      rw [O.eq_sum_Z_of_mem_realTangent hz hv, ← Finset.sum_attach O.I]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← hspan, finrank_span_eq_card (O.linearIndependent_Z_on_M hz), Fintype.card_coe]

/-- The cardinality `|I|` of any `OrbitData` witness equals `orbitDim L_n` (`m`). -/
theorem card_I_eq_orbitDim {μ : Fin n → ℝ} {L_n : VField n} (O : OrbitData μ L_n) :
    O.I.card = orbitDim L_n := by
  rw [← O.finrank_realTangent O.zero_mem_M, O.realTangent_eq_bracketSpanAt O.zero_mem_M]
  rfl

/-- Any smooth real function `φ` killed everywhere by all right-normed brackets of
`{X_{2n-1}, X_{2n}}` is constant (`= φ 0`) on `O.M` (by integrating along coordinate lines of
`O.I`). -/
theorem eq_at_zero_on_M_of_rightBrackets_apply_zero {μ : Fin n → ℝ} {L_n : VField n}
    (O : OrbitData μ L_n) {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hkill : ∀ B ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n}, ∀ z : Cn n, B.apply (cplx φ) z = 0) :
    ∀ z ∈ O.M, φ z = φ 0 := by
  have hZ_kill : ∀ i ∈ O.I, ∀ z : Cn n, fderiv ℝ φ z ((O.Z i).hol z) = 0 := by
    intro i hi z
    rcases O.Z_comb i hi with ⟨k, f, B, hB, hsum⟩
    have hap := InRealPolyBracketModule.apply_eq_sum hsum (cplx φ) z
    have h0 : (O.Z i).apply (cplx φ) z = 0 := by
      rw [hap]
      exact Finset.sum_eq_zero fun r _ => by simp [hkill (B r) (hB r) z]
    rw [apply_cplx_eq_fderiv_of_bar_eq_hol (O.Z_bar_eq_hol i)] at h0
    exact Complex.ofReal_eq_zero.mp h0
  have hstep : ∀ i ∈ O.I, ∀ (y : Fin (2 * n) → ℝ) (τ : ℝ),
      φ (O.h (coordLine y i τ)) = φ (O.h y) := by
    intro i hi y τ
    let u : ℝ → ℝ := φ ∘ fun s => O.h (coordLine y i s)
    have hu_deriv : ∀ s : ℝ, HasDerivAt u 0 s := by
      intro s
      have hφ_diff : DifferentiableAt ℝ φ (O.h (coordLine y i s)) :=
        hφ.contDiffAt.differentiableAt (by simp)
      have hc := hφ_diff.hasFDerivAt.comp_hasDerivAt s (O.hasDerivAt_h_single hi y s)
      have hk := hZ_kill i hi (O.h (coordLine y i s))
      rw [hk] at hc
      exact hc
    have hconst : u τ = u 0 :=
      _root_.is_const_of_deriv_eq_zero (fun s => (hu_deriv s).differentiableAt)
        (fun s => (hu_deriv s).deriv) τ 0
    simpa [u] using hconst
  rintro _ ⟨x, rfl⟩
  have hsub : ∀ S : Finset (Fin (2 * n)), S ⊆ O.I →
      φ (O.h (maskCoords S x)) = φ 0 := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
        have hm0 : maskCoords ∅ x = 0 := funext fun q => by simp [maskCoords]
        rw [hm0, O.h_zero]
    | insert i S hiS ih =>
        have hiI : i ∈ O.I := hS (Finset.mem_insert_self i S)
        have hSI : S ⊆ O.I := fun q hq => hS (Finset.mem_insert_of_mem hq)
        have hdecomp : maskCoords (insert i S) x = coordLine (maskCoords S x) i (x i) := by
          funext q
          by_cases hqi : q = i
          · subst hqi
            simp [maskCoords, coordLine, hiS]
          · simp [maskCoords, coordLine, hqi, Finset.mem_insert]
        rw [hdecomp, hstep i hiI (maskCoords S x) (x i), ih hSI]
  have hmask : O.h (maskCoords O.I x) = O.h x :=
    polyRealMap_congr_on_I O.hPoly_vars fun i hi => by simp [maskCoords, hi]
  rw [← hmask]
  exact hsub O.I Finset.Subset.rfl

end OrbitData

/-! ### Total definitions: `orbitIdx`, `orbitPoly`, `orbitMap`, `orbitM`, `orbitField` -/

/-- Default fallback index set `{2n - 2, 2n - 1}` when `0 < n` (`∅` when `n = 0`). -/
def defaultOrbitIdx (n : ℕ) : Finset (Fin (2 * n)) :=
  if hn : 0 < n then {⟨2 * n - 2, by omega⟩, ⟨2 * n - 1, by omega⟩} else ∅

open Classical in
/-- Selected coordinate index set `I ⊆ Fin (2 * n)` of the orbit manifold (`c84:aux:W3-def-M`). -/
noncomputable def orbitIdx (μ : Fin n → ℝ) (L_n : VField n) : Finset (Fin (2 * n)) :=
  if h : Nonempty (OrbitData μ L_n) then (Classical.choice h).I else defaultOrbitIdx n

open Classical in
/-- Selected coordinate polynomials `h_q ∈ ℝ[x_1, …, x_{2n}]` of `h : ℝ^I → ℝ^{2n}`
(`c84:aux:W3-def-M`). -/
noncomputable def orbitPoly (μ : Fin n → ℝ) (L_n : VField n) (q : Fin (2 * n)) :
    MvPolynomial (Fin (2 * n)) ℝ :=
  if h : Nonempty (OrbitData μ L_n) then (Classical.choice h).hPoly q
  else if q ∈ defaultOrbitIdx n then MvPolynomial.X q else 0

/-- Polynomial parameterization `h : ℝ^{2n} → ℂⁿ` of the orbit manifold (`c84:aux:W3-def-M`). -/
noncomputable def orbitMap (μ : Fin n → ℝ) (L_n : VField n) (x : Fin (2 * n) → ℝ) : Cn n :=
  polyRealMap (orbitPoly μ L_n) x

/-- [c84:aux:W3-def-M] The orbit manifold `M ⊆ ℂⁿ` (`ℝ^{2n}`) of `X_{2n-1} = 2 Re L_n` and
`X_{2n} = -2 Im L_n` through `0`, defined as `h(ℝ^I)` for the homogeneous polynomial graph map `h`
of Lemma 7.1. -/
noncomputable def orbitM (μ : Fin n → ℝ) (L_n : VField n) : Set (Cn n) :=
  Set.range (orbitMap μ L_n)

open Classical in
/-- Selected frame vector fields `Z_i` (`i ∈ I`, `zeroCVField` outside `I`) of Lemma 7.1 `(iv)`
along the orbit manifold (`c84:aux:W3-def-M`). -/
noncomputable def orbitField (μ : Fin n → ℝ) (L_n : VField n) (q : Fin (2 * n)) : CVField n :=
  if h : Nonempty (OrbitData μ L_n) then (Classical.choice h).Z q
  else if q ∈ defaultOrbitIdx n then ⟨fun _ => realBasis q, fun _ => realBasis q⟩ else zeroCVField

/-- Convenience abbreviation `orbitMOfWeight Λ L_n := orbitM Λ.recip L_n` for `Λ : Weight n`. -/
noncomputable abbrev orbitMOfWeight (Λ : Weight n) (L_n : VField n) : Set (Cn n) :=
  orbitM Λ.recip L_n

/-! ## 6. Unconditional and `OrbitData`-witnessed API for `orbitM` -/

section OrbitAPI

theorem orbitM_def (μ : Fin n → ℝ) (L_n : VField n) :
    orbitM μ L_n = Set.range (orbitMap μ L_n) := rfl

theorem orbitPoly_vars (μ : Fin n → ℝ) (L_n : VField n) (q : Fin (2 * n)) :
    (orbitPoly μ L_n q).vars ⊆ orbitIdx μ L_n := by
  classical
  by_cases h : Nonempty (OrbitData μ L_n)
  · simp only [orbitPoly, orbitIdx, h, ↓reduceDIte]
    exact (Classical.choice h).hPoly_vars q
  · simp only [orbitPoly, orbitIdx, h, ↓reduceDIte]
    by_cases hq : q ∈ defaultOrbitIdx n
    · simp only [hq, ↓reduceIte, MvPolynomial.vars_X]
      exact Finset.singleton_subset_iff.mpr hq
    · simp [hq]

theorem orbitPoly_id (μ : Fin n → ℝ) (L_n : VField n) {i : Fin (2 * n)}
    (hi : i ∈ orbitIdx μ L_n) :
    orbitPoly μ L_n i = MvPolynomial.X i := by
  classical
  by_cases h : Nonempty (OrbitData μ L_n)
  · simp only [orbitIdx, h, ↓reduceDIte] at hi
    simp only [orbitPoly, h, ↓reduceDIte]
    exact (Classical.choice h).hPoly_id i hi
  · simp only [orbitIdx, h, ↓reduceDIte] at hi
    simp [orbitPoly, h, hi]

@[simp] theorem realCoord_orbitMap_of_mem (μ : Fin n → ℝ) (L_n : VField n) {i : Fin (2 * n)}
    (hi : i ∈ orbitIdx μ L_n) (x : Fin (2 * n) → ℝ) :
    realCoord i (orbitMap μ L_n x) = x i := by
  simp [orbitMap, orbitPoly_id μ L_n hi]

/-- Unconditional origin normalization `h(0) = 0` (`c84:aux:W3-def-M`). -/
@[simp] theorem orbitMap_zero (μ : Fin n → ℝ) (L_n : VField n) :
    orbitMap μ L_n 0 = 0 := by
  classical
  by_cases h : Nonempty (OrbitData μ L_n)
  · have heq : orbitPoly μ L_n = (Classical.choice h).hPoly := funext fun q => by
      simp [orbitPoly, h]
    change polyRealMap (orbitPoly μ L_n) 0 = 0
    rw [heq]
    exact (Classical.choice h).h_zero
  · apply realCoord_ext
    intro q
    simp only [orbitMap, realCoord_polyRealMap, orbitPoly, h, ↓reduceDIte, realCoord_zero]
    by_cases hq : q ∈ defaultOrbitIdx n <;> simp [hq]

/-- Unconditional origin membership `0 = h(0) ∈ M` (`c84:aux:W3-def-M`). -/
theorem zero_mem_orbitM (μ : Fin n → ℝ) (L_n : VField n) :
    (0 : Cn n) ∈ orbitM μ L_n :=
  ⟨0, orbitMap_zero μ L_n⟩

@[simp] theorem orbitM_dim_zero (μ : Fin 0 → ℝ) (L_n : VField 0) :
    orbitM μ L_n = {(0 : Cn 0)} := by
  ext z
  have hz : z = 0 := Subsingleton.elim z 0
  rw [hz]
  simpa using zero_mem_orbitM μ L_n

/-- Unconditional membership `2n - 1 ∈ I` (0-based `2n - 2`) when `0 < n` (`c84:aux:W3-def-M`). -/
theorem mem_orbitIdx_penult (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) :
    ⟨2 * n - 2, by omega⟩ ∈ orbitIdx μ L_n := by
  classical
  by_cases h : Nonempty (OrbitData μ L_n)
  · simp only [orbitIdx, h, ↓reduceDIte]
    exact (Classical.choice h).mem_I_penult
  · simp [orbitIdx, h, defaultOrbitIdx, hn]

/-- Unconditional membership `2n ∈ I` (0-based `2n - 1`) when `0 < n` (`c84:aux:W3-def-M`). -/
theorem mem_orbitIdx_last (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) :
    ⟨2 * n - 1, by omega⟩ ∈ orbitIdx μ L_n := by
  classical
  by_cases h : Nonempty (OrbitData μ L_n)
  · simp only [orbitIdx, h, ↓reduceDIte]
    exact (Classical.choice h).mem_I_last
  · simp [orbitIdx, h, defaultOrbitIdx, hn]

theorem two_le_card_orbitIdx (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) :
    2 ≤ (orbitIdx μ L_n).card := by
  have hsub : ({⟨2 * n - 2, by omega⟩, ⟨2 * n - 1, by omega⟩} : Finset (Fin (2 * n))) ⊆
      orbitIdx μ L_n := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact mem_orbitIdx_penult hn μ L_n
    · rw [Finset.mem_singleton.mp hq']
      exact mem_orbitIdx_last hn μ L_n
  have hne : (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * n - 1, by omega⟩ := by
    intro he; have := congrArg Fin.val he; simp at this; omega
  calc 2 = ({⟨2 * n - 2, by omega⟩, ⟨2 * n - 1, by omega⟩} : Finset (Fin (2 * n))).card :=
        (Finset.card_pair hne).symm
    _ ≤ (orbitIdx μ L_n).card := Finset.card_le_card hsub

/-- Ordered-index form of `i_m = 2n` (`c84:aux:W3-def-M`): the last element of `orbitIdx μ L_n`
is `⟨2 * n - 1, _⟩`. -/
theorem orderEmbOfFin_orbitIdx_last (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) {k : ℕ}
    (hk : (orbitIdx μ L_n).card = k) :
    have hk2 : 2 ≤ k := hk ▸ two_le_card_orbitIdx hn μ L_n
    (orbitIdx μ L_n).orderEmbOfFin hk ⟨k - 1, by omega⟩ = ⟨2 * n - 1, by omega⟩ := by
  intro hk2
  let emb := (orbitIdx μ L_n).orderEmbOfFin hk
  have hmem : (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_orbitIdx_last hn μ L_n
  rcases hmem with ⟨r, hr⟩
  have hle : r ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by have := r.isLt; omega)
  have hemb_le : emb r ≤ emb ⟨k - 1, by omega⟩ := emb.monotone hle
  rw [hr] at hemb_le
  have hval_lt := (emb ⟨k - 1, by omega⟩).isLt
  have hval_ge : 2 * n - 1 ≤ (emb ⟨k - 1, by omega⟩).val := hemb_le
  change emb ⟨k - 1, by omega⟩ = ⟨2 * n - 1, by omega⟩
  exact Fin.ext (by dsimp; omega)

/-- Ordered-index form of `i_{m-1} = 2n - 1` (`c84:aux:W3-def-M`): the penultimate element of
`orbitIdx μ L_n` is `⟨2 * n - 2, _⟩`. -/
theorem orderEmbOfFin_orbitIdx_penult (hn : 0 < n) (μ : Fin n → ℝ) (L_n : VField n) {k : ℕ}
    (hk : (orbitIdx μ L_n).card = k) :
    have hk2 : 2 ≤ k := hk ▸ two_le_card_orbitIdx hn μ L_n
    (orbitIdx μ L_n).orderEmbOfFin hk ⟨k - 2, by omega⟩ = ⟨2 * n - 2, by omega⟩ := by
  intro hk2
  let emb := (orbitIdx μ L_n).orderEmbOfFin hk
  have hlast : emb ⟨k - 1, by omega⟩ = ⟨2 * n - 1, by omega⟩ :=
    orderEmbOfFin_orbitIdx_last hn μ L_n hk
  have hlt : (⟨k - 2, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  have hemb_lt : emb ⟨k - 2, by omega⟩ < ⟨2 * n - 1, by omega⟩ := hlast ▸ emb.strictMono hlt
  have hmem : (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_orbitIdx_penult hn μ L_n
  rcases hmem with ⟨r, hr⟩
  have hr_ne : r ≠ ⟨k - 1, by omega⟩ := by
    intro heq
    rw [heq, hlast] at hr
    have := congrArg Fin.val hr
    simp at this
    omega
  have hr_le : r ≤ ⟨k - 2, by omega⟩ := Fin.mk_le_mk.mpr (by
    have := r.isLt
    have : r.val ≠ k - 1 := fun hv => hr_ne (Fin.ext (by simp [hv]))
    omega)
  have hemb_ge : (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ≤ emb ⟨k - 2, by omega⟩ :=
    hr ▸ emb.monotone hr_le
  have h1 : (emb ⟨k - 2, by omega⟩).val < 2 * n - 1 := hemb_lt
  have h2 : 2 * n - 2 ≤ (emb ⟨k - 2, by omega⟩).val := hemb_ge
  change emb ⟨k - 2, by omega⟩ = ⟨2 * n - 2, by omega⟩
  exact Fin.ext (by dsimp; omega)

/-- Graph characterization `M = {z : x_q = h_q(x_I) for q ∉ I}` (holds unconditionally). -/
theorem orbitM_eq_graph (μ : Fin n → ℝ) (L_n : VField n) :
    orbitM μ L_n =
      {z : Cn n | ∀ q ∉ orbitIdx μ L_n,
        realCoord q z = MvPolynomial.eval (realCoords z) (orbitPoly μ L_n q)} :=
  range_polyRealMap_eq_graph (orbitPoly_vars μ L_n) fun _ hi => orbitPoly_id μ L_n hi

/-- Fixed-point characterization `M = {z : h(realCoords z) = z}` (holds unconditionally). -/
theorem orbitM_eq_fixed (μ : Fin n → ℝ) (L_n : VField n) :
    orbitM μ L_n = {z : Cn n | orbitMap μ L_n (realCoords z) = z} :=
  range_polyRealMap_eq_fixed (orbitPoly_vars μ L_n) fun _ hi => orbitPoly_id μ L_n hi

/-- Unconditional embedded smooth submanifold property of `orbitM μ L_n`. -/
theorem isEmbeddedSubmanifoldCodim_orbitM (μ : Fin n → ℝ) (L_n : VField n) :
    IsEmbeddedSubmanifoldCodim (2 * n - (orbitIdx μ L_n).card) (orbitM μ L_n) :=
  isEmbeddedSubmanifoldCodim_range_polyRealMap (orbitPoly_vars μ L_n)
    fun _ hi => orbitPoly_id μ L_n hi

theorem isEmbeddedSubmanifold_orbitM (μ : Fin n → ℝ) (L_n : VField n) :
    IsEmbeddedSubmanifold (orbitM μ L_n) :=
  ⟨2 * n - (orbitIdx μ L_n).card, isEmbeddedSubmanifoldCodim_orbitM μ L_n⟩

/-- If `dx_q` vanishes on `T_0 M` for a polynomial graph `M = h(ℝ^I)` with `h(0) = 0`,
then `q ∉ I`. -/
theorem not_mem_of_realCoord_eq_zero_on_tangent {I : Finset (Fin (2 * n))}
    {hPoly : Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ}
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i)
    (h0 : polyRealMap hPoly 0 = 0)
    {q : Fin (2 * n)}
    (hzero : ∀ v ∈ realTangent (Set.range (polyRealMap hPoly)) 0, realCoord q v = 0) :
    q ∉ I := by
  intro hq
  obtain ⟨v, _, hv_tan, hv_coord⟩ := exists_hasDerivAt_polyRealMap_single hid hq 0 0
  rw [coordLine_zero, h0] at hv_tan
  have h1 : realCoord q v = 1 := by simpa using hv_coord q hq
  linarith [hzero v hv_tan]

/-- If `dx_q` vanishes on `T_0 M`, then `q ∉ I` (used in `c84:aux:W3-T0M` Step 4). -/
theorem not_mem_orbitIdx_of_realCoord_eq_zero_on_tangent {μ : Fin n → ℝ} {L_n : VField n}
    {q : Fin (2 * n)} (hzero : ∀ v ∈ realTangent (orbitM μ L_n) 0, realCoord q v = 0) :
    q ∉ orbitIdx μ L_n :=
  not_mem_of_realCoord_eq_zero_on_tangent (fun _ hi => orbitPoly_id μ L_n hi)
    (orbitMap_zero μ L_n) hzero

/-! ### Witnessed API under `h : Nonempty (OrbitData μ L_n)` (supplied by `c84:lem:7.1`) -/

open Classical in
/-- Extract the selected `OrbitData` witness whose projections coincide definitionally with
`orbitIdx`, `orbitPoly`, `orbitMap`, `orbitM`, and `orbitField`. -/
noncomputable def orbitDataOfNonempty {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) : OrbitData μ L_n :=
  Classical.choice h

theorem orbitDataOfNonempty_I {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) :
    (orbitDataOfNonempty h).I = orbitIdx μ L_n := by
  classical
  simp [orbitDataOfNonempty, orbitIdx, h]

theorem orbitDataOfNonempty_hPoly {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) :
    (orbitDataOfNonempty h).hPoly = orbitPoly μ L_n := by
  classical
  funext q
  simp [orbitDataOfNonempty, orbitPoly, h]

theorem orbitDataOfNonempty_h {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) :
    (orbitDataOfNonempty h).h = orbitMap μ L_n := by
  funext x
  simp [OrbitData.h, orbitMap, orbitDataOfNonempty_hPoly h]

theorem orbitDataOfNonempty_M {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) :
    (orbitDataOfNonempty h).M = orbitM μ L_n := by
  simp [OrbitData.M, orbitM, orbitDataOfNonempty_h h]

theorem orbitDataOfNonempty_Z {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) :
    (orbitDataOfNonempty h).Z = orbitField μ L_n := by
  classical
  funext q
  simp [orbitDataOfNonempty, orbitField, h]

theorem card_orbitIdx_eq_orbitDim {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) :
    (orbitIdx μ L_n).card = orbitDim L_n := by
  rw [← orbitDataOfNonempty_I h]
  exact (orbitDataOfNonempty h).card_I_eq_orbitDim

theorem orbitPoly_isWeightedHomogeneous {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) (q : Fin (2 * n)) :
    MvPolynomial.IsWeightedHomogeneous (doubledRecip μ)
      (orbitPoly μ L_n q) (doubledRecip μ q) := by
  rw [← orbitDataOfNonempty_hPoly h]
  exact (orbitDataOfNonempty h).hPoly_homog q

theorem fieldX1_tangent_orbitM {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) {z : Cn n} (hz : z ∈ orbitM μ L_n) :
    (fieldX1 L_n).hol z ∈ realTangent (orbitM μ L_n) z := by
  rw [← orbitDataOfNonempty_M h] at hz ⊢
  exact (orbitDataOfNonempty h).X1_tangent z hz

theorem fieldX2_tangent_orbitM {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) {z : Cn n} (hz : z ∈ orbitM μ L_n) :
    (fieldX2 L_n).hol z ∈ realTangent (orbitM μ L_n) z := by
  rw [← orbitDataOfNonempty_M h] at hz ⊢
  exact (orbitDataOfNonempty h).X2_tangent z hz

theorem orbitField_inRealPolyBracketModule {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) {i : Fin (2 * n)} (hi : i ∈ orbitIdx μ L_n) :
    InRealPolyBracketModule {fieldX1 L_n, fieldX2 L_n} (orbitField μ L_n i) := by
  rw [← orbitDataOfNonempty_I h] at hi
  rw [← orbitDataOfNonempty_Z h]
  exact (orbitDataOfNonempty h).Z_comb i hi

theorem orbitField_kronecker {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) {i i' : Fin (2 * n)} (hi : i ∈ orbitIdx μ L_n)
    (hi' : i' ∈ orbitIdx μ L_n) {z : Cn n} (hz : z ∈ orbitM μ L_n) :
    realCoord i' ((orbitField μ L_n i).hol z) = if i = i' then 1 else 0 := by
  rw [← orbitDataOfNonempty_I h] at hi hi'
  rw [← orbitDataOfNonempty_M h] at hz
  rw [← orbitDataOfNonempty_Z h]
  exact (orbitDataOfNonempty h).Z_kronecker i hi i' hi' z hz

theorem hasDerivAt_orbitMap_single {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) {i : Fin (2 * n)} (hi : i ∈ orbitIdx μ L_n)
    (y : Fin (2 * n) → ℝ) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ => orbitMap μ L_n (coordLine y i τ))
      ((orbitField μ L_n i).hol (orbitMap μ L_n (coordLine y i τ₀))) τ₀ := by
  rw [← orbitDataOfNonempty_I h] at hi
  rw [← orbitDataOfNonempty_h h, ← orbitDataOfNonempty_Z h]
  exact (orbitDataOfNonempty h).hasDerivAt_h_single hi y τ₀

theorem realTangent_orbitM_eq_bracketSpanAt {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) {z : Cn n} (hz : z ∈ orbitM μ L_n) :
    realTangent (orbitM μ L_n) z = bracketSpanAt L_n z := by
  rw [← orbitDataOfNonempty_M h] at hz ⊢
  exact (orbitDataOfNonempty h).realTangent_eq_bracketSpanAt hz

theorem eq_at_zero_on_orbitM_of_rightBrackets_apply_zero {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hkill : ∀ B ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n}, ∀ z : Cn n, B.apply (cplx φ) z = 0) :
    ∀ z ∈ orbitM μ L_n, φ z = φ 0 := by
  rw [← orbitDataOfNonempty_M h]
  exact (orbitDataOfNonempty h).eq_at_zero_on_M_of_rightBrackets_apply_zero hφ hkill

/-- Forward direction (`⇒`) of `c84:lem:7.3`: if `g` is smooth (`C^∞`) on `ℂⁿ` and vanishes on
`orbitM μ L_n`, and `L_n` is smooth (`C^∞`), then every word in `{L_n, L̄_n}` applied to `g`
vanishes on `orbitM μ L_n` (and in particular at `0 ∈ orbitM μ L_n`). -/
theorem applyList_eq_zero_on_orbitM {μ : Fin n → ℝ} {L_n : VField n}
    (h : Nonempty (OrbitData μ L_n)) (hL : ContDiff ℝ ∞ L_n)
    (Ls : _root_.List (CVField n))
    (hLs : ∀ L ∈ Ls, L = CVField.ofHol L_n ∨ L = CVField.ofBar L_n)
    {g : Cn n → ℂ} (hg : ContDiff ℝ ∞ g) (hvan : ∀ z ∈ orbitM μ L_n, g z = 0) :
    ContDiff ℝ ∞ (CVField.applyList Ls g) ∧
      ∀ z ∈ orbitM μ L_n, CVField.applyList Ls g z = 0 := by
  induction Ls with
  | nil => exact ⟨hg, hvan⟩
  | cons L rest ih =>
      rcases ih (fun L' hL' => hLs L' (_root_.List.mem_cons_of_mem L hL')) with ⟨hrest_sm, hrest_van⟩
      have hX1_zero : ∀ z ∈ orbitM μ L_n, (fieldX1 L_n).apply (CVField.applyList rest g) z = 0 :=
        fun z hz => apply_eq_zero_of_mem_realTangent rfl (fieldX1_tangent_orbitM h hz)
          isOpen_univ (Set.mem_univ z) hrest_sm.contDiffOn (fun w hw => hrest_van w hw.1)
      have hX2_zero : ∀ z ∈ orbitM μ L_n, (fieldX2 L_n).apply (CVField.applyList rest g) z = 0 :=
        fun z hz => apply_eq_zero_of_mem_realTangent rfl (fieldX2_tangent_orbitM h hz)
          isOpen_univ (Set.mem_univ z) hrest_sm.contDiffOn (fun w hw => hrest_van w hw.1)
      have hL_coeff : ∀ k : Fin n, ContDiff ℝ ∞ (L_n.coeff k) := fun k => by
        rw [← contDiffOn_univ]
        exact ((VField.contDiffOn_iff_coeff L_n Set.univ).mp hL.contDiffOn) k
      rcases hLs L _root_.List.mem_cons_self with rfl | rfl
      · refine ⟨?_, fun z hz => ?_⟩
        · simp only [CVField.applyList_cons, CVField.apply_ofHol]
          have heq : L_n.apply (CVField.applyList rest g) =
              fun z => ∑ k : Fin n, L_n.coeff k z * dz k (CVField.applyList rest g) z := rfl
          rw [heq]
          refine ContDiff.sum fun k _ => (hL_coeff k).mul ?_
          rw [← contDiffOn_univ]
          exact hrest_sm.contDiffOn.dz isOpen_univ k
        · simp only [CVField.applyList_cons, CVField.apply_ofHol]
          rw [apply_eq_of_fieldX1_fieldX2, hX1_zero z hz, hX2_zero z hz]
          simp
      · refine ⟨?_, fun z hz => ?_⟩
        · simp only [CVField.applyList_cons, CVField.apply_ofBar]
          have heq : L_n.applyBar (CVField.applyList rest g) =
              fun z => ∑ k : Fin n, conj (L_n.coeff k z) * dzbar k (CVField.applyList rest g) z := rfl
          rw [heq]
          refine ContDiff.sum fun k _ => (Complex.conjCLE.contDiff.comp (hL_coeff k)).mul ?_
          rw [← contDiffOn_univ]
          exact hrest_sm.contDiffOn.dzbar isOpen_univ k
        · simp only [CVField.applyList_cons, CVField.apply_ofBar]
          rw [applyBar_eq_of_fieldX1_fieldX2, hX1_zero z hz, hX2_zero z hz]
          simp

theorem orbitM_eq_of_forall_orbitData {μ : Fin n → ℝ} {L_n : VField n} {M₀ : Set (Cn n)}
    (hne : Nonempty (OrbitData μ L_n)) (huniq : ∀ O : OrbitData μ L_n, O.M = M₀) :
    orbitM μ L_n = M₀ := by
  rw [← orbitDataOfNonempty_M hne]
  exact huniq (orbitDataOfNonempty hne)

end OrbitAPI

end Catlin.C84.W3
