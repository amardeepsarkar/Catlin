import Mathlib
import Catlin.Standard.Calculus.TangentDerivativeAux
import Catlin.Cited.BracketTangent
import Catlin.Cited.BlockTriangularDet
import Catlin.Cited.DetMultilinear
import Catlin.Cited.PolyDerivativesZero
import Catlin.C84.W3a.Lem72
import Catlin.C84.W3a.Euler
import Catlin.C84.W3a.WeightVars

set_option autoImplicit false

open scoped ContDiff

namespace Catlin.C84

section Helpers

private noncomputable def evalVFFin {N : ℕ} (X : Fin N → MvPolynomial (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm
    (fun q => MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) (X q))

private noncomputable def vfApply {N : ℕ} (X : Fin N → MvPolynomial (Fin N) ℝ)
    (P : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin N) ℝ :=
  ∑ r : Fin N, X r * MvPolynomial.pderiv r P

private noncomputable def polyBracketFin {N : ℕ}
    (X Y : Fin N → MvPolynomial (Fin N) ℝ) (q : Fin N) : MvPolynomial (Fin N) ℝ :=
  ∑ r : Fin N, (X r * MvPolynomial.pderiv r (Y q) - Y r * MvPolynomial.pderiv r (X q))

private def iterBracketsFin {N : ℕ} (X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ) :
    Set (Fin N → MvPolynomial (Fin N) ℝ) :=
  {B | ∃ (Xs : _root_.List (Fin N → MvPolynomial (Fin N) ℝ)) (Y : Fin N → MvPolynomial (Fin N) ℝ),
    (∀ X ∈ Xs, X = X₁ ∨ X = X₂) ∧ (Y = X₁ ∨ Y = X₂) ∧ B = Xs.foldr polyBracketFin Y}

private noncomputable def bracketSpanAtFin {N : ℕ} (X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ {v | ∃ B ∈ iterBracketsFin X₁ X₂, v = evalVFFin B x}

private def inPolyModule {N : ℕ} (X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ)
    (V : Fin N → MvPolynomial (Fin N) ℝ) : Prop :=
  ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin N) ℝ)
    (B : Fin k → Fin N → MvPolynomial (Fin N) ℝ),
    (∀ j : Fin k, B j ∈ iterBracketsFin X₁ X₂) ∧
    ∀ q : Fin N, V q = ∑ j : Fin k, f j * B j q

private def inRealBracketSpan {N : ℕ} (X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ)
    (V : Fin N → MvPolynomial (Fin N) ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ)
    (B : Fin k → Fin N → MvPolynomial (Fin N) ℝ),
    (∀ j : Fin k, B j ∈ iterBracketsFin X₁ X₂) ∧
    ∀ q : Fin N, V q = ∑ j : Fin k, MvPolynomial.C (c j) * B j q

/-! ### Real weighted-homogeneous polynomial lemmas via `Catlin.C84.W3.weightVars` -/

private noncomputable def ofRealPoly {N : ℕ} (p : MvPolynomial (Fin N) ℝ) : Poly (Fin N) :=
  MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.rename Sum.inl p)

private theorem ofRealPoly_eq_zero_iff {N : ℕ} {p : MvPolynomial (Fin N) ℝ} :
    ofRealPoly p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 : MvPolynomial.rename (Sum.inl : Fin N → Fin N ⊕ Fin N) p = 0 :=
      (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective)
        (by simpa [ofRealPoly] using h)
    exact MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa using h1)
  · rintro rfl
    simp [ofRealPoly]

private theorem ofRealPoly_mem_Hclass {N : ℕ} {μ : Fin N → ℝ} {w : ℝ}
    {p : MvPolynomial (Fin N) ℝ} (hp : MvPolynomial.IsWeightedHomogeneous μ p w) :
    ofRealPoly p ∈ Hclass μ w := by
  change MvPolynomial.IsWeightedHomogeneous (Sum.elim μ μ) (ofRealPoly p) w
  intro d hd
  rw [ofRealPoly, MvPolynomial.coeff_map] at hd
  have hd_map : (MvPolynomial.rename (Sum.inl : Fin N → Fin N ⊕ Fin N) p).coeff d ≠ 0 :=
    fun h => hd (by simp [h])
  have hd_exist : ∃ d₀ : Fin N →₀ ℕ,
      Finsupp.mapDomain Sum.inl d₀ = d ∧ p.coeff d₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hd_map (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => hnone u hu)
  rcases hd_exist with ⟨d₀, rfl, hd₀⟩
  have hw₀ := hp hd₀
  change Finsupp.weight (Sum.elim μ μ) (Finsupp.mapDomain Sum.inl d₀) = w
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index]
  · simpa [Finsupp.weight_apply] using hw₀
  · intro _; simp
  · intro _ _ _; ring

private theorem wh_eq_zero_of_neg {N : ℕ} {Λ' : Fin N → ℝ} (hΛ' : ∀ q : Fin N, 0 < Λ' q)
    {w : ℝ} {p : MvPolynomial (Fin N) ℝ}
    (hp : MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) p w) (hw : w < 0) :
    p = 0 := by
  have hwv := Catlin.C84.W3.weightVars hΛ' (ofRealPoly_mem_Hclass hp)
  exact ofRealPoly_eq_zero_iff.mp (hwv.1.1 hw)

private theorem wh_exists_C_of_zero {N : ℕ} {Λ' : Fin N → ℝ} (hΛ' : ∀ q : Fin N, 0 < Λ' q)
    {p : MvPolynomial (Fin N) ℝ}
    (hp : MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) p 0) :
    p = MvPolynomial.C (MvPolynomial.eval 0 p) := by
  have hwv := Catlin.C84.W3.weightVars hΛ' (ofRealPoly_mem_Hclass hp)
  rcases hwv.1.2 rfl with ⟨c, hc⟩
  have hc0 : ((MvPolynomial.eval (0 : Fin N → ℝ) p : ℝ) : ℂ) = c := by
    have hev : Poly.toFn (ofRealPoly p) 0 = c := by
      rw [hc]
      simp [Poly.toFn, Poly.zeval]
    rw [← hev]
    simp [Poly.toFn, Poly.zeval, ofRealPoly]
  rw [← sub_eq_zero]
  apply ofRealPoly_eq_zero_iff.mp
  have hdiff : ofRealPoly p - ofRealPoly (MvPolynomial.C (MvPolynomial.eval (0 : Fin N → ℝ) p)) = 0 := by
    rw [hc, ← hc0]
    simp [ofRealPoly]
  simpa [ofRealPoly, map_sub] using hdiff

private theorem wh_eval_zero_of_pos {N : ℕ} {Λ' : Fin N → ℝ} (hΛ' : ∀ q : Fin N, 0 < Λ' q)
    {w : ℝ} {p : MvPolynomial (Fin N) ℝ}
    (hp : MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) p w) (hw : 0 < w) :
    MvPolynomial.eval 0 p = 0 := by
  have hwv := Catlin.C84.W3.weightVars hΛ' (ofRealPoly_mem_Hclass hp)
  have h0 := hwv.2.2.2.2 hw
  have h1 : ((MvPolynomial.eval (0 : Fin N → ℝ) p : ℝ) : ℂ) = Poly.toFn (ofRealPoly p) 0 := by
    simp [Poly.toFn, Poly.zeval, ofRealPoly]
  rw [h0] at h1
  exact Complex.ofReal_eq_zero.mp h1

private theorem wh_vars_lt_of_lt {N : ℕ} {Λ' : Fin N → ℝ} (hΛ' : ∀ q : Fin N, 0 < Λ' q)
    {w : ℝ} {p : MvPolynomial (Fin N) ℝ}
    (hp : MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) p w)
    {k : Fin N} (hk : w < 1 / Λ' k) :
    ∀ i ∈ p.vars, Λ' k < Λ' i := by
  have hwv := Catlin.C84.W3.weightVars hΛ' (ofRealPoly_mem_Hclass hp)
  have hdep := hwv.2.1.2 k hk
  intro i hi
  rw [MvPolynomial.mem_vars_iff_mem_support] at hi
  rcases hi with ⟨d, hd, hdi⟩
  let α : Fin N → ℕ := fun r => d r
  have hzc : Poly.zcoeff (ofRealPoly p) α 0 ≠ 0 := by
    have hbi : Poly.biIdx α 0 = Finsupp.mapDomain Sum.inl d := by
      ext x
      cases x with
      | inl r =>
          rw [Poly.biIdx_inl, Finsupp.mapDomain_apply_of_injective Sum.inl_injective d r]
      | inr r =>
          rw [Poly.biIdx_inr, Finsupp.mapDomain_of_notMem_range]
          rfl
          simp
    rw [Poly.zcoeff, hbi, ofRealPoly, MvPolynomial.coeff_map,
      MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    simpa [Complex.coe_algebraMap] using
      Complex.ofReal_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
  by_contra hnot
  have hα0 := (hdep α 0 hzc i hnot).1
  exact Finsupp.mem_support_iff.mp hdi hα0

private theorem wh_C_mul {σ : Type*} {w : σ → ℝ} {t : ℝ} (c : ℝ) {p : MvPolynomial σ ℝ}
    (hp : MvPolynomial.IsWeightedHomogeneous w p t) :
    MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.C c * p) t := by
  simpa [zero_add] using (MvPolynomial.isWeightedHomogeneous_C w c).mul hp

private theorem wh_aeval {σ τ : Type*} {w₁ : σ → ℝ} {w₂ : τ → ℝ}
    {f : σ → MvPolynomial τ ℝ} (hf : ∀ r : σ, MvPolynomial.IsWeightedHomogeneous w₂ (f r) (w₁ r))
    {p : MvPolynomial σ ℝ} {t : ℝ} (hp : MvPolynomial.IsWeightedHomogeneous w₁ p t) :
    MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.aeval f p) t := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum p.support _ t fun d hd => ?_
  have hwt := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
  simp only [map_pow, MvPolynomial.aeval_X]
  have hprod : MvPolynomial.IsWeightedHomogeneous w₂
      (d.prod fun r k => (f r) ^ k) (d.sum fun r k => k • w₁ r) := by
    rw [Finsupp.prod, Finsupp.sum]
    refine MvPolynomial.IsWeightedHomogeneous.prod d.support _ _ fun r _ => ?_
    exact (hf r).pow (d r)
  have hsum_eq : (d.sum fun r k => k • w₁ r) = t := by
    simpa [Finsupp.weight_apply, nsmul_eq_mul] using hwt
  rw [hsum_eq] at hprod
  exact wh_C_mul _ hprod

private theorem wh_rename {σ τ : Type*} {w₁ : σ → ℝ} {w₂ : τ → ℝ}
    {e : σ → τ} (he : ∀ r : σ, w₂ (e r) = w₁ r)
    {p : MvPolynomial σ ℝ} {t : ℝ} (hp : MvPolynomial.IsWeightedHomogeneous w₁ p t) :
    MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.rename e p) t := by
  rw [MvPolynomial.rename_eq_aeval]
  refine wh_aeval (fun r => ?_) hp
  rw [← he r]
  exact MvPolynomial.isWeightedHomogeneous_X (R := ℝ) w₂ (e r)

/-! ### Polynomial vector field algebra & `inPolyModule` closure -/

private theorem pderiv_comm {σ : Type*} (r s : σ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv r (MvPolynomial.pderiv s P) =
      MvPolynomial.pderiv s (MvPolynomial.pderiv r P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        map_add, hp]
      by_cases hjr : j = r <;> by_cases hjs : j = s <;>
        simp [hjr, hjs, eq_comm] <;> split_ifs <;> simp <;> ring

private theorem polyBracketFin_eq_vfApply {N : ℕ}
    (X Y : Fin N → MvPolynomial (Fin N) ℝ) (q : Fin N) :
    polyBracketFin X Y q = vfApply X (Y q) - vfApply Y (X q) := by
  simp only [polyBracketFin, vfApply, Finset.sum_sub_distrib]

private theorem vfApply_sub {N : ℕ} (X : Fin N → MvPolynomial (Fin N) ℝ)
    (P Q : MvPolynomial (Fin N) ℝ) :
    vfApply X (P - Q) = vfApply X P - vfApply X Q := by
  simp only [vfApply, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem vfApply_bracket {N : ℕ} (A B : Fin N → MvPolynomial (Fin N) ℝ)
    (P : MvPolynomial (Fin N) ℝ) :
    vfApply (polyBracketFin A B) P = vfApply A (vfApply B P) - vfApply B (vfApply A P) := by
  have hAB : vfApply A (vfApply B P) =
      ∑ r : Fin N, ∑ s : Fin N,
        (A r * MvPolynomial.pderiv r (B s) * MvPolynomial.pderiv s P +
          A r * B s * MvPolynomial.pderiv r (MvPolynomial.pderiv s P)) := by
    simp only [vfApply, map_sum, MvPolynomial.pderiv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hBA : vfApply B (vfApply A P) =
      ∑ r : Fin N, ∑ s : Fin N,
        (B r * MvPolynomial.pderiv r (A s) * MvPolynomial.pderiv s P +
          B r * A s * MvPolynomial.pderiv r (MvPolynomial.pderiv s P)) := by
    simp only [vfApply, map_sum, MvPolynomial.pderiv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hBA_swap : vfApply B (vfApply A P) =
      ∑ r : Fin N, ∑ s : Fin N,
        (B r * MvPolynomial.pderiv r (A s) * MvPolynomial.pderiv s P +
          A r * B s * MvPolynomial.pderiv r (MvPolynomial.pderiv s P)) := by
    rw [hBA]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [pderiv_comm s r P]
    ring
  rw [hAB, hBA_swap, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hdiff :
      (∑ r : Fin N, ∑ s : Fin N,
        ((A r * MvPolynomial.pderiv r (B s) * MvPolynomial.pderiv s P +
            A r * B s * MvPolynomial.pderiv r (MvPolynomial.pderiv s P)) -
          (B r * MvPolynomial.pderiv r (A s) * MvPolynomial.pderiv s P +
            A r * B s * MvPolynomial.pderiv r (MvPolynomial.pderiv s P)))) =
      ∑ r : Fin N, ∑ s : Fin N,
        (A r * MvPolynomial.pderiv r (B s) - B r * MvPolynomial.pderiv r (A s)) *
          MvPolynomial.pderiv s P := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hdiff, Finset.sum_comm]
  simp only [vfApply, polyBracketFin, Finset.sum_mul]

private theorem polyBracketFin_add_left {N : ℕ}
    (X₁ X₂ Y : Fin N → MvPolynomial (Fin N) ℝ) :
    polyBracketFin (X₁ + X₂) Y = polyBracketFin X₁ Y + polyBracketFin X₂ Y := by
  funext q
  simp only [polyBracketFin, Pi.add_apply, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

private theorem polyBracketFin_add_right {N : ℕ}
    (X Y₁ Y₂ : Fin N → MvPolynomial (Fin N) ℝ) :
    polyBracketFin X (Y₁ + Y₂) = polyBracketFin X Y₁ + polyBracketFin X Y₂ := by
  funext q
  simp only [polyBracketFin, Pi.add_apply, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

private theorem polyBracketFin_smul_poly {N : ℕ}
    (f g : MvPolynomial (Fin N) ℝ) (X Y : Fin N → MvPolynomial (Fin N) ℝ) (q : Fin N) :
    polyBracketFin (fun r => f * X r) (fun r => g * Y r) q =
      (f * g) * polyBracketFin X Y q +
        (f * ∑ r : Fin N, X r * MvPolynomial.pderiv r g) * Y q -
        (g * ∑ r : Fin N, Y r * MvPolynomial.pderiv r f) * X q := by
  simp only [polyBracketFin, MvPolynomial.pderiv_mul, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

private theorem polyBracketFin_C_smul_right {N : ℕ} (c : ℝ)
    (X Y : Fin N → MvPolynomial (Fin N) ℝ) :
    polyBracketFin X (fun r => MvPolynomial.C c * Y r) =
      fun q => MvPolynomial.C c * polyBracketFin X Y q := by
  funext q
  simp only [polyBracketFin, MvPolynomial.pderiv_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

private theorem polyBracketFin_sum_left {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Fin N → MvPolynomial (Fin N) ℝ) (Y : Fin N → MvPolynomial (Fin N) ℝ) :
    polyBracketFin (fun r => ∑ j ∈ s, F j r) Y =
      fun q => ∑ j ∈ s, polyBracketFin (F j) Y q := by
  classical
  induction s using Finset.induction_on with
  | empty => funext q; simp [polyBracketFin]
  | insert a s ha ih =>
      have heq : (fun r => ∑ j ∈ insert a s, F j r) = F a + fun r => ∑ j ∈ s, F j r := by
        funext r; exact Finset.sum_insert ha
      rw [heq, polyBracketFin_add_left]
      funext q
      simp [Finset.sum_insert ha, ih]

private theorem polyBracketFin_sum_right {N : ℕ} {ι : Type*} (s : Finset ι)
    (X : Fin N → MvPolynomial (Fin N) ℝ) (G : ι → Fin N → MvPolynomial (Fin N) ℝ) :
    polyBracketFin X (fun r => ∑ j ∈ s, G j r) =
      fun q => ∑ j ∈ s, polyBracketFin X (G j) q := by
  classical
  induction s using Finset.induction_on with
  | empty => funext q; simp [polyBracketFin]
  | insert a s ha ih =>
      have heq : (fun r => ∑ j ∈ insert a s, G j r) = G a + fun r => ∑ j ∈ s, G j r := by
        funext r; exact Finset.sum_insert ha
      rw [heq, polyBracketFin_add_right]
      funext q
      simp [Finset.sum_insert ha, ih]

private theorem polyBracketFin_jacobi {N : ℕ}
    (A B C : Fin N → MvPolynomial (Fin N) ℝ) (q : Fin N) :
    polyBracketFin (polyBracketFin A B) C q =
      polyBracketFin A (polyBracketFin B C) q -
        polyBracketFin B (polyBracketFin A C) q := by
  simp only [polyBracketFin_eq_vfApply, vfApply_bracket, vfApply_sub]
  ring

private theorem inRealBracketSpan_of_mem {N : ℕ} {X₁ X₂ B : Fin N → MvPolynomial (Fin N) ℝ}
    (hB : B ∈ iterBracketsFin X₁ X₂) : inRealBracketSpan X₁ X₂ B :=
  ⟨1, fun _ => 1, fun _ => B, fun _ => hB, fun q => by simp⟩

private theorem inRealBracketSpan_add {N : ℕ} {X₁ X₂ U V : Fin N → MvPolynomial (Fin N) ℝ}
    (hU : inRealBracketSpan X₁ X₂ U) (hV : inRealBracketSpan X₁ X₂ V) :
    inRealBracketSpan X₁ X₂ (U + V) := by
  rcases hU with ⟨k₁, c₁, B₁, hB₁, hUeq⟩
  rcases hV with ⟨k₂, c₂, B₂, hB₂, hVeq⟩
  refine ⟨k₁ + k₂, Fin.append c₁ c₂, Fin.append B₁ B₂, ?_, fun q => ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hB₁ i
    · simpa [Fin.append_right] using hB₂ i
  · simp only [Pi.add_apply, hUeq q, hVeq q, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left, Fin.append_right]

private theorem inRealBracketSpan_smul {N : ℕ} {X₁ X₂ V : Fin N → MvPolynomial (Fin N) ℝ}
    (a : ℝ) (hV : inRealBracketSpan X₁ X₂ V) :
    inRealBracketSpan X₁ X₂ (fun q => MvPolynomial.C a * V q) := by
  rcases hV with ⟨k, c, B, hB, hVeq⟩
  refine ⟨k, fun j => a * c j, B, hB, fun q => ?_⟩
  simp only [hVeq q, Finset.mul_sum, map_mul, mul_assoc]

private theorem inRealBracketSpan_sub {N : ℕ} {X₁ X₂ U V : Fin N → MvPolynomial (Fin N) ℝ}
    (hU : inRealBracketSpan X₁ X₂ U) (hV : inRealBracketSpan X₁ X₂ V) :
    inRealBracketSpan X₁ X₂ (U - V) := by
  have heq : U - V = U + fun q => MvPolynomial.C (-1) * V q := by
    funext q; simp [sub_eq_add_neg]
  rw [heq]
  exact inRealBracketSpan_add hU (inRealBracketSpan_smul (-1) hV)

private theorem iterBracketsFin_cons {N : ℕ} {X₁ X₂ X B : Fin N → MvPolynomial (Fin N) ℝ}
    (hX : X = X₁ ∨ X = X₂) (hB : B ∈ iterBracketsFin X₁ X₂) :
    polyBracketFin X B ∈ iterBracketsFin X₁ X₂ := by
  rcases hB with ⟨Xs, Y, hXs, hY, rfl⟩
  refine ⟨X :: Xs, Y, fun Z hZ => ?_, hY, rfl⟩
  rcases List.mem_cons.mp hZ with rfl | hZ'
  · exact hX
  · exact hXs Z hZ'

private theorem inRealBracketSpan_polyBracket_iter_aux {N : ℕ}
    {X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ}
    (Xs₁ : _root_.List (Fin N → MvPolynomial (Fin N) ℝ))
    (hXs₁ : ∀ X ∈ Xs₁, X = X₁ ∨ X = X₂)
    {Y₁ : Fin N → MvPolynomial (Fin N) ℝ} (hY₁ : Y₁ = X₁ ∨ Y₁ = X₂) :
    ∀ {B₂ : Fin N → MvPolynomial (Fin N) ℝ}, B₂ ∈ iterBracketsFin X₁ X₂ →
      inRealBracketSpan X₁ X₂ (polyBracketFin (Xs₁.foldr polyBracketFin Y₁) B₂) := by
  induction Xs₁ with
  | nil =>
      intro B₂ hB₂
      exact inRealBracketSpan_of_mem (iterBracketsFin_cons hY₁ hB₂)
  | cons X Xs ih =>
      intro B₂ hB₂
      have hX : X = X₁ ∨ X = X₂ := hXs₁ X List.mem_cons_self
      have hXs' : ∀ Z ∈ Xs, Z = X₁ ∨ Z = X₂ := fun Z hZ => hXs₁ Z (List.mem_cons_of_mem X hZ)
      have hjac : polyBracketFin ((X :: Xs).foldr polyBracketFin Y₁) B₂ =
          polyBracketFin X (polyBracketFin (Xs.foldr polyBracketFin Y₁) B₂) -
            polyBracketFin (Xs.foldr polyBracketFin Y₁) (polyBracketFin X B₂) := by
        funext q
        exact polyBracketFin_jacobi X (Xs.foldr polyBracketFin Y₁) B₂ q
      rw [hjac]
      refine inRealBracketSpan_sub ?_ (ih hXs' (iterBracketsFin_cons hX hB₂))
      rcases ih hXs' hB₂ with ⟨k, c, C, hC, hEq⟩
      refine ⟨k, c, fun j => polyBracketFin X (C j), fun j => iterBracketsFin_cons hX (hC j),
        fun q => ?_⟩
      have hfn : polyBracketFin (Xs.foldr polyBracketFin Y₁) B₂ =
          fun r => ∑ j : Fin k, MvPolynomial.C (c j) * C j r := funext hEq
      rw [hfn, polyBracketFin_sum_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrFun (polyBracketFin_C_smul_right (c j) X (C j)) q

private theorem inPolyModule_of_inReal {N : ℕ} {X₁ X₂ V : Fin N → MvPolynomial (Fin N) ℝ}
    (hV : inRealBracketSpan X₁ X₂ V) : inPolyModule X₁ X₂ V := by
  rcases hV with ⟨k, c, B, hB, hVeq⟩
  exact ⟨k, fun j => MvPolynomial.C (c j), B, hB, hVeq⟩

private theorem inPolyModule_of_mem {N : ℕ} {X₁ X₂ B : Fin N → MvPolynomial (Fin N) ℝ}
    (hB : B ∈ iterBracketsFin X₁ X₂) : inPolyModule X₁ X₂ B :=
  inPolyModule_of_inReal (inRealBracketSpan_of_mem hB)

private theorem inPolyModule_zero {N : ℕ} (X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ) :
    inPolyModule X₁ X₂ 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun _ => by simp⟩

private theorem inPolyModule_add {N : ℕ} {X₁ X₂ U V : Fin N → MvPolynomial (Fin N) ℝ}
    (hU : inPolyModule X₁ X₂ U) (hV : inPolyModule X₁ X₂ V) :
    inPolyModule X₁ X₂ (U + V) := by
  rcases hU with ⟨k₁, f₁, B₁, hB₁, hUeq⟩
  rcases hV with ⟨k₂, f₂, B₂, hB₂, hVeq⟩
  refine ⟨k₁ + k₂, Fin.append f₁ f₂, Fin.append B₁ B₂, ?_, fun q => ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hB₁ i
    · simpa [Fin.append_right] using hB₂ i
  · simp only [Pi.add_apply, hUeq q, hVeq q, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left, Fin.append_right]

private theorem inPolyModule_smul {N : ℕ} {X₁ X₂ V : Fin N → MvPolynomial (Fin N) ℝ}
    (g : MvPolynomial (Fin N) ℝ) (hV : inPolyModule X₁ X₂ V) :
    inPolyModule X₁ X₂ (fun q => g * V q) := by
  rcases hV with ⟨k, f, B, hB, hVeq⟩
  refine ⟨k, fun j => g * f j, B, hB, fun q => ?_⟩
  simp only [hVeq q, Finset.mul_sum, mul_assoc]

private theorem inPolyModule_sub {N : ℕ} {X₁ X₂ U V : Fin N → MvPolynomial (Fin N) ℝ}
    (hU : inPolyModule X₁ X₂ U) (hV : inPolyModule X₁ X₂ V) :
    inPolyModule X₁ X₂ (U - V) := by
  have heq : U - V = U + fun q => MvPolynomial.C (-1) * V q := by
    funext q; simp [sub_eq_add_neg]
  rw [heq]
  exact inPolyModule_add hU (inPolyModule_smul _ hV)

private theorem inPolyModule_sum {N : ℕ} {X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ}
    {ι : Type*} (s : Finset ι) (F : ι → Fin N → MvPolynomial (Fin N) ℝ)
    (hF : ∀ i ∈ s, inPolyModule X₁ X₂ (F i)) :
    inPolyModule X₁ X₂ (fun q => ∑ i ∈ s, F i q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun _ : Fin N => (0 : MvPolynomial (Fin N) ℝ)) = 0 := rfl
      simpa [h0] using inPolyModule_zero X₁ X₂
  | insert a s ha ih =>
      have heq : (fun q => ∑ i ∈ insert a s, F i q) = F a + fun q => ∑ i ∈ s, F i q := by
        funext q; exact Finset.sum_insert ha
      rw [heq]
      exact inPolyModule_add (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem inPolyModule_polyBracket {N : ℕ} {X₁ X₂ U V : Fin N → MvPolynomial (Fin N) ℝ}
    (hU : inPolyModule X₁ X₂ U) (hV : inPolyModule X₁ X₂ V) :
    inPolyModule X₁ X₂ (polyBracketFin U V) := by
  rcases hU with ⟨k₁, f₁, B₁, hB₁, hUeq⟩
  rcases hV with ⟨k₂, f₂, B₂, hB₂, hVeq⟩
  have hUfn : U = fun r => ∑ i : Fin k₁, f₁ i * B₁ i r := funext hUeq
  have hVfn : V = fun r => ∑ j : Fin k₂, f₂ j * B₂ j r := funext hVeq
  rw [hUfn, hVfn, polyBracketFin_sum_left]
  refine inPolyModule_sum Finset.univ _ fun i _ => ?_
  rw [polyBracketFin_sum_right]
  refine inPolyModule_sum Finset.univ _ fun j _ => ?_
  have hterm : polyBracketFin (fun r => f₁ i * B₁ i r) (fun r => f₂ j * B₂ j r) =
      (fun q => (f₁ i * f₂ j) * polyBracketFin (B₁ i) (B₂ j) q) +
        (fun q => (f₁ i * ∑ r : Fin N, B₁ i r * MvPolynomial.pderiv r (f₂ j)) * B₂ j q) -
        (fun q => (f₂ j * ∑ r : Fin N, B₂ j r * MvPolynomial.pderiv r (f₁ i)) * B₁ i q) := by
    funext q
    exact polyBracketFin_smul_poly (f₁ i) (f₂ j) (B₁ i) (B₂ j) q
  rw [hterm]
  refine inPolyModule_sub (inPolyModule_add ?_ ?_) ?_
  · rcases hB₁ i with ⟨Xs₁, Y₁, hXs₁, hY₁, hB₁i⟩
    have hb := inRealBracketSpan_polyBracket_iter_aux Xs₁ hXs₁ hY₁ (hB₂ j)
    rw [← hB₁i] at hb
    exact inPolyModule_smul _ (inPolyModule_of_inReal hb)
  · exact inPolyModule_smul _ (inPolyModule_of_mem (hB₂ j))
  · exact inPolyModule_smul _ (inPolyModule_of_mem (hB₁ i))

/-! ### Block-diagonal matrix inversion helper -/

private theorem blockDiag_inv {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) (w : ι → α)
    (hdiag : ∀ i j : ι, w i ≠ w j → A i j = 0) :
    ∀ i j : ι, w i ≠ w j → A⁻¹ i j = 0 := by
  classical
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hmul_left : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hmul_right : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  let Bdiag : Matrix ι ι ℝ := Matrix.of fun i j => if w i = w j then A⁻¹ i j else 0
  have hBdiag_mul : Bdiag * A = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.one_apply, Bdiag, Matrix.of_apply]
    by_cases hik : w i = w k
    · have hcongr : ∀ j : ι,
          (if w i = w j then A⁻¹ i j else 0) * A j k = A⁻¹ i j * A j k := by
        intro j
        by_cases hij : w i = w j
        · simp [hij]
        · have hjk : w j ≠ w k := fun h => hij (hik.trans h.symm)
          simp [hij, hdiag j k hjk]
      simp_rw [hcongr]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul_left i) k
    · have hne : i ≠ k := fun h => hik (congrArg w h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : w i = w j
      · have hjk : w j ≠ w k := fun h => hik (hij.trans h)
        simp [hdiag j k hjk]
      · simp [hij]
  have hEq : Bdiag = A⁻¹ := by
    calc
      Bdiag = Bdiag * 1 := (Matrix.mul_one Bdiag).symm
      _ = Bdiag * (A * A⁻¹) := by rw [hmul_right]
      _ = (Bdiag * A) * A⁻¹ := (Matrix.mul_assoc Bdiag A A⁻¹).symm
      _ = 1 * A⁻¹ := by rw [hBdiag_mul]
      _ = A⁻¹ := Matrix.one_mul A⁻¹
  intro i j hij
  have := congrFun (congrFun hEq i) j
  simpa [Bdiag, hij] using this.symm

/-! ### Smooth evaluation, graph submanifolds, and tangent space characterizations -/

private theorem contDiff_mvPolyEval_fin {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    ContDiff ℝ ∞ (fun x : Fin N → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq =>
      have heq : (fun x : Fin N → ℝ => MvPolynomial.eval x (p + q)) =
          fun x => MvPolynomial.eval x p + MvPolynomial.eval x q :=
        funext fun x => map_add _ _ _
      rw [heq]; exact hp.add hq
  | mul_X p i hp =>
      have heq : (fun x : Fin N → ℝ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
          fun x => MvPolynomial.eval x p * x i :=
        funext fun x => by simp
      rw [heq]; exact hp.mul (contDiff_apply ℝ ℝ i)

private theorem contDiff_eval_euclidean {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) =>
      MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) P) :=
  (contDiff_mvPolyEval_fin P).comp (EuclideanSpace.equiv (Fin N) ℝ).contDiff

private theorem fderiv_mvPolyEval_fin {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (x v : Fin N → ℝ) :
    fderiv ℝ (fun y : Fin N → ℝ => MvPolynomial.eval y P) x v =
      ∑ r : Fin N, v r * MvPolynomial.eval x (MvPolynomial.pderiv r P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have heq : (fun y : Fin N → ℝ => MvPolynomial.eval y (MvPolynomial.C c)) = fun _ => c := by
        funext y; simp
      rw [heq, fderiv_const_apply]; simp
  | add p q hp hq =>
      have heq : (fun y : Fin N → ℝ => MvPolynomial.eval y (p + q)) =
          (fun y => MvPolynomial.eval y p) + (fun y => MvPolynomial.eval y q) := by
        funext y; simp
      have hp_diff : DifferentiableAt ℝ (fun y : Fin N → ℝ => MvPolynomial.eval y p) x :=
        (contDiff_mvPolyEval_fin p).contDiffAt.differentiableAt (by simp)
      have hq_diff : DifferentiableAt ℝ (fun y : Fin N → ℝ => MvPolynomial.eval y q) x :=
        (contDiff_mvPolyEval_fin q).contDiffAt.differentiableAt (by simp)
      rw [heq, fderiv_add hp_diff hq_diff, ContinuousLinearMap.add_apply, hp, hq]
      simp only [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
      have heq : (fun y : Fin N → ℝ => MvPolynomial.eval y (p * MvPolynomial.X i)) =
          (fun y => MvPolynomial.eval y p) * (fun y => y i) := by
        funext y; simp
      have hp_diff : DifferentiableAt ℝ (fun y : Fin N → ℝ => MvPolynomial.eval y p) x :=
        (contDiff_mvPolyEval_fin p).contDiffAt.differentiableAt (by simp)
      have hi_diff : DifferentiableAt ℝ (fun y : Fin N → ℝ => y i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).differentiableAt
      have hfi : fderiv ℝ (fun y : Fin N → ℝ => y i) x v = v i := by
        have hproj : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i) x :=
          ContinuousLinearMap.hasFDerivAt _
        exact congrArg (fun L : (Fin N → ℝ) →L[ℝ] ℝ => L v) hproj.fderiv
      rw [heq, fderiv_mul hp_diff hi_diff, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, hp, hfi]
      classical
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.eval_add,
        MvPolynomial.eval_mul, MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib]
      have hdelta : (∑ r : Fin N, v r * (MvPolynomial.eval x p *
          MvPolynomial.eval x ((Pi.single r (1 : MvPolynomial (Fin N) ℝ) :
            Fin N → MvPolynomial (Fin N) ℝ) i))) =
          v i * MvPolynomial.eval x p := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
      have hleft : (∑ r : Fin N, v r * (MvPolynomial.eval x (MvPolynomial.pderiv r p) * x i)) =
          (∑ r : Fin N, v r * MvPolynomial.eval x (MvPolynomial.pderiv r p)) * x i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hleft, hdelta]
      ring

private theorem fderiv_eval_euclidean {N : ℕ} (P : MvPolynomial (Fin N) ℝ)
    (x v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) =>
      MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) P) x v =
      ∑ r : Fin N, (WithLp.equiv 2 (Fin N → ℝ) v) r *
        MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) (MvPolynomial.pderiv r P) := by
  let e := (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap
  have hdiff : DifferentiableAt ℝ (fun y : Fin N → ℝ => MvPolynomial.eval y P) (e x) :=
    (contDiff_mvPolyEval_fin P).contDiffAt.differentiableAt (by simp)
  have hcomp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) => MvPolynomial.eval (e y) P)
      ((fderiv ℝ (fun y : Fin N → ℝ => MvPolynomial.eval y P) (e x)).comp e) x :=
    hdiff.hasFDerivAt.comp x e.hasFDerivAt
  have hfn : (fun y : EuclideanSpace ℝ (Fin N) =>
      MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) P) =
      fun y => MvPolynomial.eval (e y) P := rfl
  rw [hfn, hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_mvPolyEval_fin]
  rfl

private theorem eval_eq_of_vars_subset_fin {N : ℕ} {I : Finset (Fin N)}
    {P : MvPolynomial (Fin N) ℝ} (hvars : P.vars ⊆ I)
    {x y : Fin N → ℝ} (heq : ∀ i ∈ I, x i = y i) :
    MvPolynomial.eval x P = MvPolynomial.eval y P := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hmem : i ∈ P.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨d, hd, hi⟩
  rw [heq i (hvars hmem)]

private theorem graphMap_range_eq {N : ℕ} (I : Finset (Fin N))
    (hPoly : Fin N → MvPolynomial (Fin N) ℝ)
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i)
    (hvars : ∀ q : Fin N, (hPoly q).vars ⊆ I) :
    let DomI : Type := Subtype (fun q : Fin N => q ∈ I)
    let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
    let coords : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) := WithLp.equiv 2 (Fin N → ℝ)
    let coordsI : EuclideanSpace ℝ DomI → (DomI → ℝ) := WithLp.equiv 2 (DomI → ℝ)
    let embedI : EuclideanSpace ℝ DomI → (Fin N → ℝ) :=
      fun xI q => if hq : q ∈ I then coordsI xI ⟨q, hq⟩ else 0
    let hMap : EuclideanSpace ℝ DomI → EuclideanSpace ℝ (Fin N) :=
      fun xI => toVec (fun q => MvPolynomial.eval (embedI xI) (hPoly q))
    Set.range hMap = {x : EuclideanSpace ℝ (Fin N) |
      ∀ q : Fin N, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)} := by
  intro DomI toVec coords coordsI embedI hMap
  ext x
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨xI, rfl⟩ q _
    have heq_I : ∀ i ∈ I, coords (hMap xI) i = embedI xI i := fun i hi => by
      simp [hMap, coords, toVec, hid i hi, embedI, hi]
    rw [eval_eq_of_vars_subset_fin (hvars q) heq_I]
    simp [hMap, coords, toVec]
  · intro hgraph
    let toVecI : (DomI → ℝ) → EuclideanSpace ℝ DomI := (WithLp.equiv 2 (DomI → ℝ)).symm
    refine ⟨toVecI (fun i => coords x i.1), ?_⟩
    apply (WithLp.equiv 2 (Fin N → ℝ)).injective
    funext q
    change MvPolynomial.eval (embedI (toVecI (fun i => coords x i.1))) (hPoly q) = coords x q
    have heq_I : ∀ i ∈ I, embedI (toVecI (fun j => coords x j.1)) i = coords x i := fun i hi => by
      simp [embedI, hi, coordsI, toVecI]
    rw [eval_eq_of_vars_subset_fin (hvars q) heq_I]
    by_cases hq : q ∈ I
    · simp [hid q hq]
    · exact (hgraph q hq).symm

private theorem graphMap_isEmbeddedSubmanifold {N m : ℕ} (I : Finset (Fin N))
    (hcard : I.card = m) (hPoly : Fin N → MvPolynomial (Fin N) ℝ)
    (hvars : ∀ q : Fin N, (hPoly q).vars ⊆ I) :
    let coords : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) := WithLp.equiv 2 (Fin N → ℝ)
    let M : Set (EuclideanSpace ℝ (Fin N)) :=
      {x | ∀ q : Fin N, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)}
    Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m) M := by
  classical
  intro coords M
  have hcomp_card : Fintype.card ↥(Finset.univ \ I) = N - m := by
    rw [Fintype.card_coe, Finset.sdiff_eq_inter_compl, Finset.univ_inter,
      Finset.card_compl, Fintype.card_fin, hcard]
  let e : Fin (N - m) ≃ ↥(Finset.univ \ I) := (Fintype.equivFinOfCardEq hcomp_card).symm
  let qAt : Fin (N - m) → Fin N := fun j => (e j).1
  have hqAt_not : ∀ j : Fin (N - m), qAt j ∉ I := fun j =>
    (Finset.mem_sdiff.mp (e j).2).2
  let ρ : Fin (N - m) → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun j x => coords x (qAt j) - MvPolynomial.eval (coords x) (hPoly (qAt j))
  intro z _
  refine ⟨Set.univ, ρ, isOpen_univ, Set.mem_univ z, fun j => ?_, fun w _ => ?_, ?_⟩
  · have hcoord_sm : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) => coords x (qAt j)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) (qAt j)).comp
        (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap).contDiff
    exact (hcoord_sm.sub (contDiff_eval_euclidean (hPoly (qAt j)))).contDiffOn
  · rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    let v : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm (Pi.single (qAt j₀) 1)
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => L v) hc
    simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at hval
    have hterm : ∀ j : Fin (N - m), fderiv ℝ (ρ j) w v = if j = j₀ then 1 else 0 := by
      intro j
      let coordCLM : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) (qAt j)).comp
          (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap
      have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) => coords x (qAt j)) coordCLM w :=
        coordCLM.hasFDerivAt
      have hd2 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin N) =>
          MvPolynomial.eval (coords x) (hPoly (qAt j))) w :=
        (contDiff_eval_euclidean (hPoly (qAt j))).contDiffAt.differentiableAt (by simp)
      have hfd : fderiv ℝ (ρ j) w = coordCLM - fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) =>
          MvPolynomial.eval (coords x) (hPoly (qAt j))) w :=
        (hd1.sub hd2.hasFDerivAt).fderiv
      rw [hfd, ContinuousLinearMap.sub_apply, fderiv_eval_euclidean]
      have hsum0 : (∑ r : Fin N, (WithLp.equiv 2 (Fin N → ℝ) v) r *
          MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) w)
            (MvPolynomial.pderiv r (hPoly (qAt j)))) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : r = qAt j₀
        · subst hr
          have hnot_vars : qAt j₀ ∉ (hPoly (qAt j)).vars :=
            fun hmem => hqAt_not j₀ (hvars (qAt j) hmem)
          rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot_vars, map_zero, mul_zero]
        · have hv0 : (WithLp.equiv 2 (Fin N → ℝ) v) r = 0 := by
            change Pi.single (M := fun _ => ℝ) (qAt j₀) (1 : ℝ) r = 0
            exact Pi.single_eq_of_ne hr 1
          rw [hv0, zero_mul]
      rw [hsum0, sub_zero]
      have hc_val : coordCLM v = if j = j₀ then 1 else 0 := by
        change (WithLp.equiv 2 (Fin N → ℝ) v) (qAt j) = _
        have hvv : WithLp.equiv 2 (Fin N → ℝ) v = Pi.single (qAt j₀) 1 := by simp [v]
        rw [hvv, Pi.single_apply]
        by_cases hjj : j = j₀
        · subst hjj; simp
        · have hqne : qAt j ≠ qAt j₀ := fun h => hjj (e.injective (Subtype.ext h))
          simp [hjj, hqne]
      exact hc_val
    simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] at hval
    simp at hval
    exact hval
  · ext x
    simp only [M, ρ, Set.mem_inter_iff, Set.mem_sep_iff, Set.mem_univ, and_true, true_and, Set.mem_ofPred_eq]
    constructor
    · intro hx j
      exact sub_eq_zero.mpr (hx (qAt j) (hqAt_not j))
    · intro hx q hq
      have hmem : q ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨q, hmem⟩
      have hqj : qAt j = q := congrArg Subtype.val hj
      rw [← hqj]
      exact sub_eq_zero.mp (hx j)

private theorem vanishingTangentCr_graph_iff {N : ℕ} (I : Finset (Fin N))
    (hPoly : Fin N → MvPolynomial (Fin N) ℝ)
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i)
    (hvars : ∀ q : Fin N, (hPoly q).vars ⊆ I)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) x) q =
      MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) (hPoly q))
    (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
      {y : EuclideanSpace ℝ (Fin N) | ∀ q : Fin N, q ∉ I →
        (WithLp.equiv 2 (Fin N → ℝ) y) q = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)} x ↔
      ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) v) q =
        ∑ r : Fin N, (WithLp.equiv 2 (Fin N → ℝ) v) r *
          MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) (MvPolynomial.pderiv r (hPoly q)) := by
  let coords := WithLp.equiv 2 (Fin N → ℝ)
  let M : Set (EuclideanSpace ℝ (Fin N)) :=
    {y | ∀ q : Fin N, q ∉ I → coords y q = MvPolynomial.eval (coords y) (hPoly q)}
  constructor
  · intro hv q hq
    let ρ : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y => coords y q - MvPolynomial.eval (coords y) (hPoly q)
    have hρ_van : ρ ∈ Catlin.Standard.Calculus.localVanishingFnsCr ∞ M x := by
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, ?_, fun w hw => sub_eq_zero.mpr (hw.1 q hq)⟩
      have hcoord_sm : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) => coords y q) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) q).comp
          (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap).contDiff
      exact (hcoord_sm.sub (contDiff_eval_euclidean (hPoly q))).contDiffOn
    have hfd0 := hv ρ hρ_van
    let coordCLM : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) q).comp
        (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap
    have hd2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N) =>
        MvPolynomial.eval (coords y) (hPoly q)) x :=
      (contDiff_eval_euclidean (hPoly q)).contDiffAt.differentiableAt (by simp)
    have hfd : fderiv ℝ ρ x = coordCLM - fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) =>
        MvPolynomial.eval (coords y) (hPoly q)) x :=
      (coordCLM.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
    rw [hfd, sub_apply, fderiv_eval_euclidean] at hfd0
    exact sub_eq_zero.mp hfd0
  · intro hv
    let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
    let mask : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) :=
      fun y q => if q ∈ I then coords y q else 0
    let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t =>
      toVec (fun q => MvPolynomial.eval (mask (x + t • v)) (hPoly q))
    have hγ0 : γ 0 = x := by
      apply (WithLp.equiv 2 (Fin N → ℝ)).injective
      funext q
      change MvPolynomial.eval (mask (x + (0 : ℝ) • v)) (hPoly q) = coords x q
      rw [zero_smul, add_zero]
      have heq_I : ∀ i ∈ I, mask x i = coords x i := fun i hi => by simp [mask, hi]
      rw [eval_eq_of_vars_subset_fin (hvars q) heq_I]
      by_cases hq : q ∈ I
      · simp [hid q hq]
      · exact (hx q hq).symm
    have hγM : ∀ t ∈ (Set.univ : Set ℝ), γ t ∈ M := by
      intro t _ q _
      have heq_I : ∀ i ∈ I, coords (γ t) i = mask (x + t • v) i := fun i hi => by
        simp [γ, coords, toVec, hid i hi, mask, hi]
      rw [eval_eq_of_vars_subset_fin (hvars q) heq_I]
      simp [γ, coords, toVec]
    have hγ_smooth : ContDiffOn ℝ ∞ γ Set.univ := by
      refine ContDiff.contDiffOn ?_
      refine (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp ?_
      refine contDiff_pi.mpr fun q => ?_
      have heq_fn : (fun t : ℝ => MvPolynomial.eval (mask (x + t • v)) (hPoly q)) =
          fun t => MvPolynomial.eval (coords (x + t • v)) (hPoly q) := by
        funext t
        exact eval_eq_of_vars_subset_fin (hvars q) fun i hi => by simp [mask, hi]
      rw [heq_fn]
      exact (contDiff_eval_euclidean (hPoly q)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hγ_deriv : HasDerivAt γ v 0 := by
      have hcoord_deriv : ∀ q : Fin N,
          HasDerivAt (fun t : ℝ => coords (γ t) q) (coords v q) 0 := by
        intro q
        have hfn_eq : (fun t : ℝ => coords (γ t) q) =
            (fun y : EuclideanSpace ℝ (Fin N) => MvPolynomial.eval (coords y) (hPoly q)) ∘
              (fun t : ℝ => x + t • v) := by
          funext t
          change MvPolynomial.eval (mask (x + t • v)) (hPoly q) =
            MvPolynomial.eval (coords (x + t • v)) (hPoly q)
          exact eval_eq_of_vars_subset_fin (hvars q) fun i hi => by simp [mask, hi]
        rw [hfn_eq]
        have hpoly_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N) =>
            MvPolynomial.eval (coords y) (hPoly q)) (x + (0 : ℝ) • v) :=
          (contDiff_eval_euclidean (hPoly q)).contDiffAt.differentiableAt (by simp)
        have hline_deriv : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hcomp := hpoly_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline_deriv
        have hval_eq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) =>
            MvPolynomial.eval (coords y) (hPoly q)) x v = coords v q := by
          rw [fderiv_eval_euclidean]
          by_cases hq : q ∈ I
          · rw [hid q hq]
            rw [Finset.sum_eq_single q]
            · simp [coords]
            · intro r _ hr; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hr)]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ q))
          · exact (hv q hq).symm
        simpa [hval_eq] using hcomp
      have hpi : HasDerivAt (fun t q => coords (γ t) q) (fun q => coords v q) (0 : ℝ) :=
        hasDerivAt_pi.mpr hcoord_deriv
      have hcomp_e := ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hpi)
      have hfn_e : ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap ∘ fun t q => coords (γ t) q) = γ := by
        funext t
        apply (WithLp.equiv 2 (Fin N → ℝ)).injective
        rfl
      have hv_e : (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap (fun q => coords v q) = v := by
        apply (WithLp.equiv 2 (Fin N → ℝ)).injective
        rfl
      rw [hfn_e, hv_e] at hcomp_e
      exact hcomp_e
    have hcurve : v ∈ Catlin.Standard.Calculus.curveTangentCr ∞ M x :=
      ⟨Set.univ, γ, isOpen_univ, Set.mem_univ 0, hγ_smooth, hγ0, hγM, hγ_deriv⟩
    have hcone : v ∈ tangentConeAt ℝ M x :=
      Catlin.Standard.Calculus.curveTangentCr_subset_tangentConeAt M x hcurve
    exact Catlin.Standard.Calculus.span_tangentConeAt_le_vanishingTangentCr
      (by simp) (show x ∈ M from hx) (Submodule.subset_span hcone)

private theorem eq_zero_of_vanishingTangentCr_graph {N : ℕ} (I : Finset (Fin N))
    (hPoly : Fin N → MvPolynomial (Fin N) ℝ)
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i)
    (hvars : ∀ q : Fin N, (hPoly q).vars ⊆ I)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) x) q =
      MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) (hPoly q))
    {v : EuclideanSpace ℝ (Fin N)}
    (hv : v ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
      {y | ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
        MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)} x)
    (hvI : ∀ i ∈ I, (WithLp.equiv 2 (Fin N → ℝ) v) i = 0) :
    v = 0 := by
  apply (WithLp.equiv 2 (Fin N → ℝ)).injective
  funext q
  by_cases hq : q ∈ I
  · simpa using hvI q hq
  · have hqeq := (vanishingTangentCr_graph_iff I hPoly hid hvars hx v).mp hv q hq
    rw [hqeq]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r ∈ I
    · rw [hvI r hr, zero_mul]
    · have hnot : r ∉ (hPoly q).vars := fun hmem => hr (hvars q hmem)
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, map_zero, mul_zero]

private theorem evalVFFin_mem_bracketSpanAtFin_of_inPolyModule {N : ℕ}
    {X₁ X₂ V : Fin N → MvPolynomial (Fin N) ℝ} (hV : inPolyModule X₁ X₂ V)
    (x : EuclideanSpace ℝ (Fin N)) :
    evalVFFin V x ∈ bracketSpanAtFin X₁ X₂ x := by
  rcases hV with ⟨k, f, B, hB, hVeq⟩
  have hsum : evalVFFin V x = ∑ j : Fin k,
      MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) (f j) • evalVFFin (B j) x := by
    apply (WithLp.equiv 2 (Fin N → ℝ)).injective
    funext q
    simp [evalVFFin, hVeq q, PiLp.smul_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨B j, hB j, rfl⟩)

private theorem lem72_polyBracketFin {N : ℕ} {Λ' : Fin N → ℝ} (hΛ' : ∀ q : Fin N, 0 < Λ' q)
    {tX tY : ℝ} {a b : Fin N → MvPolynomial (Fin N) ℝ}
    (ha : ∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous (fun j => 1 / Λ' j) (a i) (1 / Λ' i - tX))
    (hb : ∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous (fun j => 1 / Λ' j) (b i) (1 / Λ' i - tY))
    (i : Fin N) :
    MvPolynomial.IsWeightedHomogeneous (fun j => 1 / Λ' j)
      (polyBracketFin a b i) (1 / Λ' i - (tX + tY)) := by
  have h := Catlin.C84.lem72.1 hΛ' ha hb i
  rw [show 1 / Λ' i - tX - tY = 1 / Λ' i - (tX + tY) by ring] at h
  exact h

private theorem graphMap_fderiv_eq_evalVF {N : ℕ} (I : Finset (Fin N))
    (hPoly : Fin N → MvPolynomial (Fin N) ℝ)
    (hid : ∀ i ∈ I, hPoly i = MvPolynomial.X i)
    (hvars : ∀ q : Fin N, (hPoly q).vars ⊆ I)
    (Z : Fin N → Fin N → MvPolynomial (Fin N) ℝ)
    (hZ_tan : ∀ i ∈ I, ∀ x ∈ {y : EuclideanSpace ℝ (Fin N) |
        ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
          MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)},
      evalVFFin (Z i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
        {y : EuclideanSpace ℝ (Fin N) |
          ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
            MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)} x)
    (hZ_kron : ∀ i ∈ I, ∀ i' ∈ I, ∀ x ∈ {y : EuclideanSpace ℝ (Fin N) |
        ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
          MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)},
      MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) (Z i i') = if i = i' then 1 else 0) :
    let DomI : Type := Subtype (fun q : Fin N => q ∈ I)
    let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
    let toVecI : (DomI → ℝ) → EuclideanSpace ℝ DomI := (WithLp.equiv 2 (DomI → ℝ)).symm
    let coordsI : EuclideanSpace ℝ DomI → (DomI → ℝ) := WithLp.equiv 2 (DomI → ℝ)
    let embedI : EuclideanSpace ℝ DomI → (Fin N → ℝ) :=
      fun xI q => if hq : q ∈ I then coordsI xI ⟨q, hq⟩ else 0
    let hMap : EuclideanSpace ℝ DomI → EuclideanSpace ℝ (Fin N) :=
      fun xI => toVec (fun q => MvPolynomial.eval (embedI xI) (hPoly q))
    ∀ (i : DomI) (xI : EuclideanSpace ℝ DomI),
      evalVFFin (Z i.1) (hMap xI) =
        fderiv ℝ hMap xI (toVecI (fun j : DomI => if j = i then 1 else 0)) := by
  classical
  intro DomI toVec toVecI coordsI embedI hMap i xI
  let coords := WithLp.equiv 2 (Fin N → ℝ)
  let M : Set (EuclideanSpace ℝ (Fin N)) :=
    {y | ∀ q : Fin N, q ∉ I → coords y q = MvPolynomial.eval (coords y) (hPoly q)}
  have hM_range : Set.range hMap = M := graphMap_range_eq I hPoly hid hvars
  have hxM : hMap xI ∈ M := by rw [← hM_range]; exact ⟨xI, rfl⟩
  let e_i : EuclideanSpace ℝ DomI := toVecI (fun j : DomI => if j = i then 1 else 0)
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t => hMap (xI + t • e_i)
  let embedCLM : EuclideanSpace ℝ DomI →L[ℝ] (Fin N → ℝ) :=
    { toFun := embedI
      map_add' := fun a b => by
        funext r
        by_cases hr : r ∈ I
        · simp [embedI, hr, coordsI, PiLp.add_apply]
        · simp [embedI, hr]
      map_smul' := fun c a => by
        funext r
        by_cases hr : r ∈ I
        · simp [embedI, hr, coordsI, PiLp.smul_apply]
        · simp [embedI, hr]
      cont := continuous_pi fun r => by
        by_cases hr : r ∈ I
        · have hproj : (fun x : EuclideanSpace ℝ DomI => embedI x r) =
              (EuclideanSpace.proj ⟨r, hr⟩ : EuclideanSpace ℝ DomI →L[ℝ] ℝ) := by
            funext x; simp [embedI, hr, coordsI]
          rw [hproj]
          exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨r, hr⟩ : DomI)).continuous
        · simp [embedI, hr, continuous_const] }
  have hhMap_sm : ContDiff ℝ ∞ hMap := by
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun q => ?_)
    exact (contDiff_mvPolyEval_fin (hPoly q)).comp embedCLM.contDiff
  have hhMap_diff : DifferentiableAt ℝ hMap (xI + (0 : ℝ) • e_i) :=
    hhMap_sm.contDiffAt.differentiableAt (by simp)
  have hline_deriv : HasDerivAt (fun t : ℝ => xI + t • e_i) e_i (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add xI
  have hγ_deriv : HasDerivAt γ (fderiv ℝ hMap xI e_i) (0 : ℝ) := by
    have hc := hhMap_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline_deriv
    rw [zero_smul, add_zero] at hc
    exact hc
  have hγ_sm : ContDiffOn ℝ ∞ γ Set.univ :=
    (hhMap_sm.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
  have hγ_mem : ∀ t ∈ (Set.univ : Set ℝ), γ t ∈ M := fun t _ => by
    rw [← hM_range]; exact ⟨xI + t • e_i, rfl⟩
  have hfd_tan : fderiv ℝ hMap xI e_i ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M (hMap xI) := by
    have hcurve : fderiv ℝ hMap xI e_i ∈ Catlin.Standard.Calculus.curveTangentCr ∞ M (hMap xI) :=
      ⟨Set.univ, γ, isOpen_univ, Set.mem_univ 0, hγ_sm, by simp [γ], hγ_mem, hγ_deriv⟩
    exact Catlin.Standard.Calculus.span_tangentConeAt_le_vanishingTangentCr (by simp) hxM
      (Submodule.subset_span (Catlin.Standard.Calculus.curveTangentCr_subset_tangentConeAt M _ hcurve))
  have hfd_coord : ∀ i' ∈ I, coords (fderiv ℝ hMap xI e_i) i' = if i.1 = i' then 1 else 0 := by
    intro i' hi'
    let projCLM : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i').comp
        (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap
    have hcoord_fn : (fun t : ℝ => coords (γ t) i') =
        fun t : ℝ => coordsI xI ⟨i', hi'⟩ + t * (if (⟨i', hi'⟩ : DomI) = i then 1 else 0) := by
      funext t
      simp [γ, hMap, coords, toVec, hid i' hi', embedI, hi', coordsI, toVecI,
        PiLp.add_apply, PiLp.smul_apply, e_i]
    have hd2 : HasDerivAt (fun t : ℝ => coords (γ t) i')
        (if (⟨i', hi'⟩ : DomI) = i then 1 else 0) (0 : ℝ) := by
      rw [hcoord_fn]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if (⟨i', hi'⟩ : DomI) = i then (1 : ℝ) else 0)).const_add
        (coordsI xI ⟨i', hi'⟩)
    have hd1' : HasDerivAt (fun t : ℝ => coords (γ t) i') (coords (fderiv ℝ hMap xI e_i) i') (0 : ℝ) :=
      projCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_deriv
    have heq := hd1'.unique hd2
    have hiff : (⟨i', hi'⟩ : DomI) = i ↔ i.1 = i' := by
      constructor
      · intro h; exact (congrArg Subtype.val h).symm
      · intro h; exact Subtype.ext h.symm
    simpa [hiff] using heq
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishingTangentCr_graph I hPoly hid hvars (show ∀ q ∉ I, coords (hMap xI) q = MvPolynomial.eval (coords (hMap xI)) (hPoly q) from hxM)
  · exact Submodule.sub_mem _ (hZ_tan i.1 i.2 (hMap xI) hxM) hfd_tan
  · intro i' hi'
    change coords (evalVFFin (Z i.1) (hMap xI)) i' - coords (fderiv ℝ hMap xI e_i) i' = 0
    have h1 : coords (evalVFFin (Z i.1) (hMap xI)) i' = if i.1 = i' then 1 else 0 := by
      simpa [coords, evalVFFin] using hZ_kron i.1 i.2 i' hi' (hMap xI) hxM
    rw [h1, hfd_coord i' hi', sub_self]

private theorem notMem_vars_pderiv {σ : Type*} [DecidableEq σ] (k r : σ)
    (P : MvPolynomial σ ℝ) (h : r ∉ P.vars) :
    r ∉ (MvPolynomial.pderiv k P).vars := by
  intro hr
  rw [MvPolynomial.mem_vars_iff_mem_support] at hr
  rcases hr with ⟨d, hd, hrd⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  apply h
  rw [MvPolynomial.mem_vars_iff_mem_support]
  refine ⟨d + Finsupp.single k 1, MvPolynomial.mem_support_iff.mpr fun hc => hd ?_, ?_⟩
  · have hc' : P.coeff (d + fun₀ | k => 1) = 0 := hc
    simp [hc']
  · rw [Finsupp.mem_support_iff] at hrd ⊢
    rw [Finsupp.add_apply]
    omega

private theorem aeval_eq_of_vars_subset {σ τ : Type*} {S : Finset σ}
    {f g : σ → MvPolynomial τ ℝ} {P : MvPolynomial σ ℝ} (hvars : P.vars ⊆ S)
    (hfg : ∀ q ∈ S, f q = g q) : MvPolynomial.aeval f P = MvPolynomial.aeval g P := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hmem : i ∈ P.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨d, hd, hi⟩
  rw [hfg i (hvars hmem)]

private theorem eval_aeval {σ τ : Type*} (x : τ → ℝ) (g : σ → MvPolynomial τ ℝ)
    (P : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun s => MvPolynomial.eval x (g s)) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have hcomp : ((MvPolynomial.eval x).comp (algebraMap ℝ (MvPolynomial τ ℝ))) = RingHom.id ℝ := by
    ext c
    simp
  rw [hcomp]
  rfl

private theorem pderiv_aeval_sum {N M : ℕ} (f : Fin N → MvPolynomial (Fin M) ℝ)
    (P : MvPolynomial (Fin N) ℝ) (i : Fin M) :
    MvPolynomial.pderiv i (MvPolynomial.aeval f P) =
      ∑ r : Fin N, MvPolynomial.aeval f (MvPolynomial.pderiv r P) * MvPolynomial.pderiv i (f r) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp
  | add P Q ihP ihQ =>
      simp only [map_add, ihP, ihQ, add_mul, Finset.sum_add_distrib]
  | mul_X P s ihP =>
      simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, ihP, MvPolynomial.pderiv_X]
      simp only [add_mul, Finset.sum_add_distrib]
      have h1 : (∑ r : Fin N, MvPolynomial.aeval f (MvPolynomial.pderiv r P) * f s *
          MvPolynomial.pderiv i (f r)) =
          (∑ r : Fin N, MvPolynomial.aeval f (MvPolynomial.pderiv r P) *
            MvPolynomial.pderiv i (f r)) * f s := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      have h2 : (∑ r : Fin N, MvPolynomial.aeval f P *
          MvPolynomial.aeval f (Pi.single (M := fun _ => MvPolynomial (Fin N) ℝ) r (1 : MvPolynomial (Fin N) ℝ) s) *
          MvPolynomial.pderiv i (f r)) =
          MvPolynomial.aeval f P * MvPolynomial.pderiv i (f s) := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hrs
          simp only [Pi.single_apply, hrs.symm, ↓reduceIte, map_zero, mul_zero, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ s))
      rw [h1, h2]

private theorem sum_fin_dropOne {N : ℕ} {R : Type*} [AddCommMonoid R]
    (p₀ : Fin N) (ι : Fin (N - 1) → Fin N) (ιInv : Fin N → Fin (N - 1))
    (hι_ne : ∀ i, ι i ≠ p₀) (hι_inj : Function.Injective ι)
    (hι_right : ∀ q, q ≠ p₀ → ι (ιInv q) = q)
    (F : Fin N → R) :
    (∑ r : Fin N, F r) = F p₀ + ∑ j : Fin (N - 1), F (ι j) := by
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin N)) F (Finset.mem_univ p₀)]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ => ι j)
    (fun j _ => Finset.mem_erase.mpr ⟨hι_ne j, Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ h => hι_inj h)
    (fun r hr => ⟨ιInv r, Finset.mem_univ _, hι_right r (Finset.ne_of_mem_erase hr)⟩)
    (fun _ _ => rfl)

private theorem step12_dropOne {N m : ℕ} (hN3 : 3 ≤ N)
    (Λ' : Fin N → ℝ) (hΛ'_pos : ∀ q : Fin N, 0 < Λ' q) (hΛ'_mono : Monotone Λ')
    (hΛ'_top_q : Λ' ⟨N - 2, by omega⟩ = Λ' ⟨N - 1, by omega⟩)
    (X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ)
    (hX₁_p : X₁ ⟨N - 2, by omega⟩ = 1)
    (hX₁_l : X₁ ⟨N - 1, by omega⟩ = 0)
    (hX₂_p : X₂ ⟨N - 2, by omega⟩ = 0)
    (hX₂_l : X₂ ⟨N - 1, by omega⟩ = 1)
    (hX₁_wt : ∀ q : Fin N, q < ⟨N - 2, by omega⟩ →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) (X₁ q)
        (1 / Λ' q - 1 / Λ' ⟨N - 1, by omega⟩))
    (hX₂_wt : ∀ q : Fin N, q < ⟨N - 2, by omega⟩ →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) (X₂ q)
        (1 / Λ' q - 1 / Λ' ⟨N - 1, by omega⟩))
    (p₀ : Fin N) (hp₀_lt_N2 : p₀.val < N - 2)
    (gp : MvPolynomial (Fin N) ℝ)
    (hgp_vars : ∀ r ∈ gp.vars, p₀.val + 1 ≤ r.val)
    (hgp_wt : MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) gp (1 / Λ' p₀))
    (hm_eq_def : Module.finrank ℝ (bracketSpanAtFin X₁ X₂ 0) = m)
    (hΓ_tan : ∀ B ∈ iterBracketsFin X₁ X₂,
      ∀ x ∈ {x : EuclideanSpace ℝ (Fin N) |
        (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp},
        evalVFFin B x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
          {x : EuclideanSpace ℝ (Fin N) |
            (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp} x) :
    let ι : Fin (N - 1) → Fin N :=
      fun i => if h : i.val < p₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    let ιInv : Fin N → Fin (N - 1) :=
      fun q => if h : q.val < p₀.val then ⟨q.val, by omega⟩
        else ⟨q.val - 1, by have := q.isLt; omega⟩
    let Λ'' : Fin (N - 1) → ℝ := fun i => Λ' (ι i)
    let restrict0 : Fin N → MvPolynomial (Fin (N - 1)) ℝ :=
      fun q => if q = p₀ then 0 else MvPolynomial.X (ιInv q)
    let σ : Fin N → MvPolynomial (Fin (N - 1)) ℝ :=
      fun q => if q = p₀ then MvPolynomial.aeval restrict0 gp
        else MvPolynomial.X (ιInv q)
    let X'₁ : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ :=
      fun i => MvPolynomial.aeval σ (X₁ (ι i))
    let X'₂ : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ :=
      fun i => MvPolynomial.aeval σ (X₂ (ι i))
    2 ≤ N - 1 ∧
    (∀ i : Fin (N - 1), 0 < Λ'' i) ∧
    Monotone Λ'' ∧
    (∀ (hN' : 2 ≤ N - 1), Λ'' ⟨(N - 1) - 2, by omega⟩ = Λ'' ⟨(N - 1) - 1, by omega⟩) ∧
    (∀ (hN' : 2 ≤ N - 1), X'₁ ⟨(N - 1) - 2, by omega⟩ = 1) ∧
    (∀ (hN' : 2 ≤ N - 1), X'₁ ⟨(N - 1) - 1, by omega⟩ = 0) ∧
    (∀ (hN' : 2 ≤ N - 1), X'₂ ⟨(N - 1) - 2, by omega⟩ = 0) ∧
    (∀ (hN' : 2 ≤ N - 1), X'₂ ⟨(N - 1) - 1, by omega⟩ = 1) ∧
    (∀ (hN' : 2 ≤ N - 1), ∀ i : Fin (N - 1), i < ⟨(N - 1) - 2, by omega⟩ →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ'' r) (X'₁ i)
        (1 / Λ'' i - 1 / Λ'' ⟨(N - 1) - 1, by omega⟩)) ∧
    (∀ (hN' : 2 ≤ N - 1), ∀ i : Fin (N - 1), i < ⟨(N - 1) - 2, by omega⟩ →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ'' r) (X'₂ i)
        (1 / Λ'' i - 1 / Λ'' ⟨(N - 1) - 1, by omega⟩)) ∧
    (∀ (Xs : _root_.List (Fin N → MvPolynomial (Fin N) ℝ))
        (Y : Fin N → MvPolynomial (Fin N) ℝ),
      (∀ X ∈ Xs, X = X₁ ∨ X = X₂) → (Y = X₁ ∨ Y = X₂) →
      let Xs' := Xs.map (fun X i => MvPolynomial.aeval σ (X (ι i)))
      let Y' := fun i => MvPolynomial.aeval σ (Y (ι i))
      ∀ i : Fin (N - 1),
        (Xs'.foldr polyBracketFin Y') i =
          MvPolynomial.aeval σ ((Xs.foldr polyBracketFin Y) (ι i))) ∧
    Module.finrank ℝ (bracketSpanAtFin X'₁ X'₂ 0) = m ∧
    m ≤ N - 1 := by
  intro ι ιInv Λ'' restrict0 σ X'₁ X'₂
  let qPenult : Fin N := ⟨N - 2, by omega⟩
  let qLast : Fin N := ⟨N - 1, by omega⟩
  let recip' : Fin N → ℝ := fun q => 1 / Λ' q
  let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
  let coords : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) := WithLp.equiv 2 (Fin N → ℝ)
  have hι_ne : ∀ i : Fin (N - 1), ι i ≠ p₀ := by
    intro i hi
    have hv := congrArg Fin.val hi
    by_cases h : i.val < p₀.val
    · simp [ι, h] at hv; omega
    · simp [ι, h] at hv; omega
  have hι_inv : ∀ i : Fin (N - 1), ιInv (ι i) = i := by
    intro i
    apply Fin.ext
    by_cases h : i.val < p₀.val
    · dsimp only [ι, ιInv]
      rw [dif_pos h, dif_pos (by dsimp; exact h)]
    · dsimp only [ι, ιInv]
      rw [dif_neg h, dif_neg (by dsimp; omega)]
      dsimp
  have hι_right : ∀ q : Fin N, q ≠ p₀ → ι (ιInv q) = q := by
    intro q hq
    have hqv : q.val ≠ p₀.val := fun h => hq (Fin.ext h)
    apply Fin.ext
    by_cases h : q.val < p₀.val
    · dsimp only [ι, ιInv]
      rw [dif_pos h, dif_pos (by dsimp; exact h)]
    · dsimp only [ι, ιInv]
      rw [dif_neg h, dif_neg (by dsimp; omega)]
      dsimp
      omega
  have hι_strict : StrictMono ι := by
    intro i j hij
    rw [Fin.lt_def] at hij ⊢
    by_cases hi : i.val < p₀.val <;> by_cases hj : j.val < p₀.val <;>
      simp [ι, hi, hj] <;> omega
  have hι_penult : ∀ hN' : 2 ≤ N - 1, ι ⟨(N - 1) - 2, by omega⟩ = qPenult := by
    intro hN'
    apply Fin.ext
    have hnot : ¬ ((N - 1) - 2 < p₀.val) := by omega
    simp [ι, qPenult, hnot]
    omega
  have hι_last : ∀ hN' : 2 ≤ N - 1, ι ⟨(N - 1) - 1, by omega⟩ = qLast := by
    intro hN'
    apply Fin.ext
    have hnot : ¬ ((N - 1) - 1 < p₀.val) := by omega
    simp [ι, qLast, hnot]
    omega
  have hN'_ge2 : 2 ≤ N - 1 := by omega
  have hΛ''_pos : ∀ i : Fin (N - 1), 0 < Λ'' i := fun i => hΛ'_pos (ι i)
  have hΛ''_mono : Monotone Λ'' := hΛ'_mono.comp hι_strict.monotone
  have hΛ''_top : ∀ hN' : 2 ≤ N - 1,
      Λ'' ⟨(N - 1) - 2, by omega⟩ = Λ'' ⟨(N - 1) - 1, by omega⟩ := fun hN' => by
    dsimp [Λ'']
    rw [hι_penult hN', hι_last hN']
    exact hΛ'_top_q
  have hX'₁_p : ∀ hN' : 2 ≤ N - 1, X'₁ ⟨(N - 1) - 2, by omega⟩ = 1 := fun hN' => by
    dsimp [X'₁]; rw [hι_penult hN', hX₁_p, map_one]
  have hX'₁_l : ∀ hN' : 2 ≤ N - 1, X'₁ ⟨(N - 1) - 1, by omega⟩ = 0 := fun hN' => by
    dsimp [X'₁]; rw [hι_last hN', hX₁_l, map_zero]
  have hX'₂_p : ∀ hN' : 2 ≤ N - 1, X'₂ ⟨(N - 1) - 2, by omega⟩ = 0 := fun hN' => by
    dsimp [X'₂]; rw [hι_penult hN', hX₂_p, map_zero]
  have hX'₂_l : ∀ hN' : 2 ≤ N - 1, X'₂ ⟨(N - 1) - 1, by omega⟩ = 1 := fun hN' => by
    dsimp [X'₂]; rw [hι_last hN', hX₂_l, map_one]
  let recip'' : Fin (N - 1) → ℝ := fun r => 1 / Λ'' r
  have hrestrict0_p₀ : restrict0 p₀ = 0 := if_pos rfl
  have hrestrict0_ne : ∀ q ≠ p₀, restrict0 q = MvPolynomial.X (ιInv q) := fun q hq => if_neg hq
  have hσ_p₀ : σ p₀ = MvPolynomial.aeval restrict0 gp := if_pos rfl
  have hσ_ne : ∀ q ≠ p₀, σ q = MvPolynomial.X (ιInv q) := fun q hq => if_neg hq
  have hrestrict0_wt : ∀ q : Fin N,
      MvPolynomial.IsWeightedHomogeneous recip'' (restrict0 q) (recip' q) := by
    intro q
    by_cases hq : q = p₀
    · rw [hq, hrestrict0_p₀]
      exact MvPolynomial.isWeightedHomogeneous_zero (R := ℝ) recip'' (recip' p₀)
    · rw [hrestrict0_ne q hq]
      have hwt := MvPolynomial.isWeightedHomogeneous_X (R := ℝ) recip'' (ιInv q)
      have hw : recip'' (ιInv q) = recip' q := by
        simp [recip'', Λ'', recip', hι_right q hq]
      rwa [hw] at hwt
  have hσ_wt : ∀ q : Fin N,
      MvPolynomial.IsWeightedHomogeneous recip'' (σ q) (recip' q) := by
    intro q
    by_cases hq : q = p₀
    · rw [hq, hσ_p₀]
      exact wh_aeval hrestrict0_wt hgp_wt
    · rw [hσ_ne q hq, ← hrestrict0_ne q hq]
      exact hrestrict0_wt q
  have hX'₁_wt : ∀ (hN' : 2 ≤ N - 1) (i : Fin (N - 1)),
      i < ⟨(N - 1) - 2, by omega⟩ →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ'' r) (X'₁ i)
        (1 / Λ'' i - 1 / Λ'' ⟨(N - 1) - 1, by omega⟩) := by
    intro hN' i hi
    have hi_lt : ι i < qPenult := Fin.lt_def.mpr (by
      have hiv := Fin.lt_def.mp hi
      dsimp only [qPenult] at hiv ⊢
      by_cases h : i.val < p₀.val <;> simp [ι, h] <;> omega)
    have hwt := wh_aeval hσ_wt (hX₁_wt (ι i) hi_lt)
    have hw : recip' (ι i) - recip' qLast = 1 / Λ'' i - 1 / Λ'' ⟨(N - 1) - 1, by omega⟩ := by
      simp only [recip', Λ'', hι_last hN', qLast]
    rwa [hw] at hwt
  have hX'₂_wt : ∀ (hN' : 2 ≤ N - 1) (i : Fin (N - 1)),
      i < ⟨(N - 1) - 2, by omega⟩ →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ'' r) (X'₂ i)
        (1 / Λ'' i - 1 / Λ'' ⟨(N - 1) - 1, by omega⟩) := by
    intro hN' i hi
    have hi_lt : ι i < qPenult := Fin.lt_def.mpr (by
      have hiv := Fin.lt_def.mp hi
      dsimp only [qPenult] at hiv ⊢
      by_cases h : i.val < p₀.val <;> simp [ι, h] <;> omega)
    have hwt := wh_aeval hσ_wt (hX₂_wt (ι i) hi_lt)
    have hw : recip' (ι i) - recip' qLast = 1 / Λ'' i - 1 / Λ'' ⟨(N - 1) - 1, by omega⟩ := by
      simp only [recip', Λ'', hι_last hN', qLast]
    rwa [hw] at hwt
  have hp₀_not_gp : p₀ ∉ gp.vars := fun h => by
    have := hgp_vars p₀ h
    omega
  have hpderiv_σ_p₀ : ∀ i : Fin (N - 1),
      MvPolynomial.pderiv i (σ p₀) = MvPolynomial.aeval σ (MvPolynomial.pderiv (ι i) gp) := by
    intro i
    rw [hσ_p₀, pderiv_aeval_sum restrict0 gp i]
    rw [Finset.sum_eq_single (ι i)]
    · have hderiv_self : MvPolynomial.pderiv i (restrict0 (ι i)) = 1 := by
        rw [hrestrict0_ne (ι i) (hι_ne i), MvPolynomial.pderiv_X, hι_inv i, Pi.single_eq_same]
      rw [hderiv_self, mul_one]
      refine aeval_eq_of_vars_subset (S := Finset.univ.erase p₀) ?_ fun q hq => ?_
      · intro r hr
        refine Finset.mem_erase.mpr ⟨fun hrp => ?_, Finset.mem_univ r⟩
        rw [hrp] at hr
        exact notMem_vars_pderiv (ι i) p₀ gp hp₀_not_gp hr
      · have hqne := Finset.ne_of_mem_erase hq
        rw [hrestrict0_ne q hqne, hσ_ne q hqne]
    · intro r _ hr
      by_cases hrp : r = p₀
      · rw [hrp, hrestrict0_p₀, map_zero, mul_zero]
      · have hne : ιInv r ≠ i := fun h => hr (by rw [← hι_right r hrp, h])
        rw [hrestrict0_ne r hrp, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hpderiv_σ : ∀ (i : Fin (N - 1)) (P : MvPolynomial (Fin N) ℝ),
      MvPolynomial.pderiv i (MvPolynomial.aeval σ P) =
        MvPolynomial.aeval σ (MvPolynomial.pderiv (ι i) P) +
          MvPolynomial.aeval σ (MvPolynomial.pderiv p₀ P) *
            MvPolynomial.aeval σ (MvPolynomial.pderiv (ι i) gp) := by
    intro i P
    rw [pderiv_aeval_sum σ P i, sum_fin_dropOne p₀ ι ιInv hι_ne hι_strict.injective hι_right]
    rw [hpderiv_σ_p₀ i, add_comm]
    congr 1
    rw [Finset.sum_eq_single i]
    · have hderiv_self : MvPolynomial.pderiv i (σ (ι i)) = 1 := by
        rw [hσ_ne (ι i) (hι_ne i), MvPolynomial.pderiv_X, hι_inv i, Pi.single_eq_same]
      rw [hderiv_self, mul_one]
    · intro j _ hj
      have hderiv0 : MvPolynomial.pderiv i (σ (ι j)) = 0 := by
        rw [hσ_ne (ι j) (hι_ne j), MvPolynomial.pderiv_X, hι_inv j, Pi.single_eq_of_ne hj]
      rw [hderiv0, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  let Γ : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp}
  let γ : (Fin (N - 1) → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun x' => toVec (fun q => MvPolynomial.eval x' (σ q))
  have hγ_mem : ∀ x' : Fin (N - 1) → ℝ, γ x' ∈ Γ := by
    intro x'
    change MvPolynomial.eval x' (σ p₀) = MvPolynomial.eval (fun q => MvPolynomial.eval x' (σ q)) gp
    rw [hσ_p₀, eval_aeval]
    refine eval_eq_of_vars_subset_fin (I := Finset.univ.erase p₀) ?_ fun q hq => ?_
    · intro r hr
      exact Finset.mem_erase.mpr ⟨fun hrp => hp₀_not_gp (hrp ▸ hr), Finset.mem_univ r⟩
    · have hqne := Finset.ne_of_mem_erase hq
      rw [hrestrict0_ne q hqne, hσ_ne q hqne]
  let IΓ : Finset (Fin N) := Finset.univ.erase p₀
  let hΓ : Fin N → MvPolynomial (Fin N) ℝ := fun q => if q = p₀ then gp else MvPolynomial.X q
  have hIΓ_id : ∀ i ∈ IΓ, hΓ i = MvPolynomial.X i := fun i hi => by
    simp [hΓ, Finset.ne_of_mem_erase hi]
  have hIΓ_vars : ∀ q : Fin N, (hΓ q).vars ⊆ IΓ := by
    intro q r hr
    by_cases hq : q = p₀
    · rw [hq] at hr
      simp only [hΓ, ↓reduceIte] at hr
      exact Finset.mem_erase.mpr ⟨fun hrp => hp₀_not_gp (hrp ▸ hr), Finset.mem_univ r⟩
    · simp only [hΓ, hq, ↓reduceIte, MvPolynomial.vars_X, Finset.mem_singleton] at hr
      subst hr
      exact Finset.mem_erase.mpr ⟨hq, Finset.mem_univ r⟩
  have hΓ_eq : Γ = {x : EuclideanSpace ℝ (Fin N) |
      ∀ q : Fin N, q ∉ IΓ → coords x q = MvPolynomial.eval (coords x) (hΓ q)} := by
    ext x
    simp only [Γ, coords, Set.mem_ofPred_eq, IΓ, Finset.mem_erase, Finset.mem_univ, and_true, not_not]
    constructor
    · intro hx q hq; rw [hq]; simpa [hΓ] using hx
    · intro hx; simpa [hΓ] using hx p₀ rfl
  have hB_p₀_aeval : ∀ B : Fin N → MvPolynomial (Fin N) ℝ,
      (∀ x ∈ Γ, evalVFFin B x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x) →
      MvPolynomial.aeval σ (B p₀) =
        ∑ j : Fin (N - 1), MvPolynomial.aeval σ (B (ι j)) *
          MvPolynomial.aeval σ (MvPolynomial.pderiv (ι j) gp) := by
    intro B hB_tan
    apply MvPolynomial.funext
    intro x'
    have htan := hB_tan (γ x') (hγ_mem x')
    have hmem_graph : γ x' ∈ {x : EuclideanSpace ℝ (Fin N) |
        ∀ q : Fin N, q ∉ IΓ → coords x q = MvPolynomial.eval (coords x) (hΓ q)} := by
      rw [← hΓ_eq]
      exact hγ_mem x'
    have hx' : ∀ q : Fin N, q ∉ IΓ → coords (γ x') q = MvPolynomial.eval (coords (γ x')) (hΓ q) :=
      hmem_graph
    rw [hΓ_eq, vanishingTangentCr_graph_iff IΓ hΓ hIΓ_id hIΓ_vars hx' (evalVFFin B (γ x'))] at htan
    have htan_p₀ := htan p₀ (by simp [IΓ])
    simp only [hΓ, ↓reduceIte] at htan_p₀
    change MvPolynomial.eval (coords (γ x')) (B p₀) =
      ∑ r : Fin N, MvPolynomial.eval (coords (γ x')) (B r) *
        MvPolynomial.eval (coords (γ x')) (MvPolynomial.pderiv r gp) at htan_p₀
    rw [sum_fin_dropOne p₀ ι ιInv hι_ne hι_strict.injective hι_right] at htan_p₀
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hp₀_not_gp, map_zero, mul_zero, zero_add] at htan_p₀
    have hγ_coords : coords (γ x') = fun q => MvPolynomial.eval x' (σ q) := rfl
    rw [eval_aeval, ← hγ_coords, htan_p₀]
    simp only [map_sum, map_mul, eval_aeval, ← hγ_coords]
  have hbracket_pair : ∀ (B C : Fin N → MvPolynomial (Fin N) ℝ),
      (∀ x ∈ Γ, evalVFFin B x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x) →
      (∀ x ∈ Γ, evalVFFin C x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x) →
      ∀ i : Fin (N - 1),
        polyBracketFin (fun j => MvPolynomial.aeval σ (B (ι j)))
          (fun j => MvPolynomial.aeval σ (C (ι j))) i =
          MvPolynomial.aeval σ (polyBracketFin B C (ι i)) := by
    intro B C hB_tan hC_tan i
    dsimp only [polyBracketFin]
    have hterm_eq : ∀ j : Fin (N - 1),
        MvPolynomial.aeval σ (B (ι j)) * MvPolynomial.pderiv j (MvPolynomial.aeval σ (C (ι i))) -
          MvPolynomial.aeval σ (C (ι j)) * MvPolynomial.pderiv j (MvPolynomial.aeval σ (B (ι i))) =
        (MvPolynomial.aeval σ (B (ι j) * MvPolynomial.pderiv (ι j) (C (ι i)) -
          C (ι j) * MvPolynomial.pderiv (ι j) (B (ι i)))) +
        (MvPolynomial.aeval σ (B (ι j)) * MvPolynomial.aeval σ (MvPolynomial.pderiv (ι j) gp) *
            MvPolynomial.aeval σ (MvPolynomial.pderiv p₀ (C (ι i))) -
          MvPolynomial.aeval σ (C (ι j)) * MvPolynomial.aeval σ (MvPolynomial.pderiv (ι j) gp) *
            MvPolynomial.aeval σ (MvPolynomial.pderiv p₀ (B (ι i)))) := by
      intro j
      rw [hpderiv_σ j (C (ι i)), hpderiv_σ j (B (ι i))]
      simp only [map_sub, map_mul]
      ring
    simp_rw [hterm_eq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [← hB_p₀_aeval B hB_tan, ← hB_p₀_aeval C hC_tan]
    have hp₀_term : MvPolynomial.aeval σ (B p₀) * MvPolynomial.aeval σ (MvPolynomial.pderiv p₀ (C (ι i))) -
        MvPolynomial.aeval σ (C p₀) * MvPolynomial.aeval σ (MvPolynomial.pderiv p₀ (B (ι i))) =
        MvPolynomial.aeval σ (B p₀ * MvPolynomial.pderiv p₀ (C (ι i)) -
          C p₀ * MvPolynomial.pderiv p₀ (B (ι i))) := by
      simp only [map_sub, map_mul]
    rw [hp₀_term, add_comm, ← map_sum]
    rw [sum_fin_dropOne p₀ ι ιInv hι_ne hι_strict.injective hι_right
      (fun r => B r * MvPolynomial.pderiv r (C (ι i)) - C r * MvPolynomial.pderiv r (B (ι i)))]
    simp only [map_add, ← map_sum]
  have hX₁_tan : ∀ x ∈ Γ, evalVFFin X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x :=
    hΓ_tan X₁ ⟨[], X₁, fun _ h => False.elim (by simp at h), Or.inl rfl, rfl⟩
  have hX₂_tan : ∀ x ∈ Γ, evalVFFin X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x :=
    hΓ_tan X₂ ⟨[], X₂, fun _ h => False.elim (by simp at h), Or.inr rfl, rfl⟩
  have hbracket_foldr : ∀ (Xs : _root_.List (Fin N → MvPolynomial (Fin N) ℝ))
      (Y : Fin N → MvPolynomial (Fin N) ℝ),
      (∀ X ∈ Xs, X = X₁ ∨ X = X₂) → (Y = X₁ ∨ Y = X₂) →
      let Xs' := Xs.map (fun X i => MvPolynomial.aeval σ (X (ι i)))
      let Y' := fun i => MvPolynomial.aeval σ (Y (ι i))
      ∀ i : Fin (N - 1),
        (Xs'.foldr polyBracketFin Y') i =
          MvPolynomial.aeval σ ((Xs.foldr polyBracketFin Y) (ι i)) := by
    intro Xs Y hXs hY
    induction Xs with
    | nil =>
        intro Xs' Y' i
        rfl
    | cons X₀ Xs_tl ih =>
        intro Xs' Y' i
        have hX₀ : X₀ = X₁ ∨ X₀ = X₂ := hXs X₀ (by simp)
        have hXs_tl : ∀ X ∈ Xs_tl, X = X₁ ∨ X = X₂ := fun X hX => hXs X (by simp [hX])
        have hfun : (Xs_tl.map (fun X j => MvPolynomial.aeval σ (X (ι j)))).foldr polyBracketFin
            (fun j => MvPolynomial.aeval σ (Y (ι j))) =
            fun j => MvPolynomial.aeval σ ((Xs_tl.foldr polyBracketFin Y) (ι j)) :=
          funext (ih hXs_tl)
        simp only [Xs', Y', List.map_cons, List.foldr_cons]
        rw [hfun]
        have hX₀_tan : ∀ x ∈ Γ, evalVFFin X₀ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x := by
          rcases hX₀ with h0 | h0
          · rw [h0]; exact hX₁_tan
          · rw [h0]; exact hX₂_tan
        have hB_mem : (Xs_tl.foldr polyBracketFin Y) ∈ iterBracketsFin X₁ X₂ :=
          ⟨Xs_tl, Y, hXs_tl, hY, rfl⟩
        have hB_tan : ∀ x ∈ Γ,
            evalVFFin (Xs_tl.foldr polyBracketFin Y) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x :=
          hΓ_tan _ hB_mem
        exact hbracket_pair X₀ (Xs_tl.foldr polyBracketFin Y) hX₀_tan hB_tan i
  have hσ_eval0 : ∀ q : Fin N, MvPolynomial.eval 0 (σ q) = 0 := by
    intro q
    by_cases hq : q = p₀
    · rw [hq, hσ_p₀, eval_aeval]
      have h0_eq : (fun r => MvPolynomial.eval 0 (restrict0 r)) = (0 : Fin N → ℝ) := by
        funext r
        by_cases hr : r = p₀
        · rw [hr, hrestrict0_p₀, map_zero, Pi.zero_apply]
        · rw [hrestrict0_ne r hr, MvPolynomial.eval_X, Pi.zero_apply, Pi.zero_apply]
      rw [h0_eq]
      exact wh_eval_zero_of_pos hΛ'_pos hgp_wt (one_div_pos.mpr (hΛ'_pos p₀))
    · rw [hσ_ne q hq, MvPolynomial.eval_X, Pi.zero_apply]
  have heval0_aeval : ∀ P : MvPolynomial (Fin N) ℝ,
      MvPolynomial.eval 0 (MvPolynomial.aeval σ P) = MvPolynomial.eval 0 P := by
    intro P
    rw [eval_aeval]
    exact congrArg (fun x => MvPolynomial.eval x P) (funext hσ_eval0)
  let coords' : EuclideanSpace ℝ (Fin (N - 1)) → (Fin (N - 1) → ℝ) :=
    WithLp.equiv 2 (Fin (N - 1) → ℝ)
  let L : EuclideanSpace ℝ (Fin (N - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun v => toVec (fun q =>
        if q = p₀ then ∑ j : Fin (N - 1), coords' v j * MvPolynomial.eval 0 (MvPolynomial.pderiv (ι j) gp)
        else coords' v (ιInv q))
      map_add' := fun u v => by
        apply (WithLp.equiv 2 (Fin N → ℝ)).injective
        funext q
        by_cases hq : q = p₀
        · simp [hq, add_mul, Finset.sum_add_distrib, toVec, coords']
        · simp [hq, toVec, coords']
      map_smul' := fun c v => by
        apply (WithLp.equiv 2 (Fin N → ℝ)).injective
        funext q
        by_cases hq : q = p₀
        · simp [hq, mul_assoc, Finset.mul_sum, toVec, coords', smul_eq_mul]
        · simp [hq, toVec, coords', smul_eq_mul] }
  have hL_apply : ∀ v q, coords (L v) q =
      if q = p₀ then ∑ j : Fin (N - 1), coords' v j * MvPolynomial.eval 0 (MvPolynomial.pderiv (ι j) gp)
      else coords' v (ιInv q) := fun _ _ => rfl
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply (WithLp.equiv 2 (Fin (N - 1) → ℝ)).injective
    funext j
    have hj := congrArg (fun x => coords x (ι j)) hv
    rw [hL_apply, if_neg (hι_ne j), hι_inv j] at hj
    simpa [coords, coords'] using hj
  have hL_eval : ∀ (B : Fin N → MvPolynomial (Fin N) ℝ),
      B ∈ iterBracketsFin X₁ X₂ →
      L (evalVFFin (fun j => MvPolynomial.aeval σ (B (ι j))) 0) = evalVFFin B 0 := by
    intro B hB
    apply (WithLp.equiv 2 (Fin N → ℝ)).injective
    funext q
    change coords (L (evalVFFin (fun j => MvPolynomial.aeval σ (B (ι j))) 0)) q =
      coords (evalVFFin B 0) q
    rw [hL_apply]
    by_cases hq : q = p₀
    · simp only [hq, ↓reduceIte]
      have hBp₀ := congrArg (MvPolynomial.eval 0) (hB_p₀_aeval B (hΓ_tan B hB))
      rw [heval0_aeval, map_sum] at hBp₀
      simp only [map_mul, heval0_aeval] at hBp₀
      have hcoord_eval : ∀ j : Fin (N - 1),
          coords' (evalVFFin (fun j => MvPolynomial.aeval σ (B (ι j))) 0) j =
            MvPolynomial.eval 0 (MvPolynomial.aeval σ (B (ι j))) := fun _ => rfl
      simp_rw [hcoord_eval, heval0_aeval]
      exact hBp₀.symm
    · simp only [hq, ↓reduceIte]
      have hcoord_eval : coords' (evalVFFin (fun j => MvPolynomial.aeval σ (B (ι j))) 0) (ιInv q) =
          MvPolynomial.eval 0 (MvPolynomial.aeval σ (B (ι (ιInv q)))) := rfl
      rw [hcoord_eval, heval0_aeval, hι_right q hq]
      rfl
  have hmap_eq : Submodule.map L (bracketSpanAtFin X'₁ X'₂ 0) = bracketSpanAtFin X₁ X₂ 0 := by
    rw [bracketSpanAtFin, Submodule.map_span, bracketSpanAtFin]
    congr 1
    ext w
    constructor
    · rintro ⟨v, ⟨B', hB'mem, rfl⟩, rfl⟩
      rcases hB'mem with ⟨Xs', Y', hXs', hY', rfl⟩
      have hlift_list : ∀ (Ls : _root_.List (Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ)),
          (∀ X' ∈ Ls, X' = X'₁ ∨ X' = X'₂) →
          ∃ Xs : _root_.List (Fin N → MvPolynomial (Fin N) ℝ),
            (∀ X ∈ Xs, X = X₁ ∨ X = X₂) ∧
            Ls = Xs.map (fun X i => MvPolynomial.aeval σ (X (ι i))) := by
        intro Ls hLs
        induction Ls with
        | nil => exact ⟨[], fun _ h => False.elim (by simp at h), rfl⟩
        | cons X' Ls_tl ih_Ls =>
            obtain ⟨Xs_tl, hXs_tl, hEq_tl⟩ := ih_Ls (fun X hX => hLs X (by simp [hX]))
            rcases hLs X' (by simp) with hEq1 | hEq2
            · refine ⟨X₁ :: Xs_tl, fun X hX => ?_, ?_⟩
              · rcases List.mem_cons.mp hX with h0 | hmem
                · exact Or.inl h0
                · exact hXs_tl X hmem
              · rw [List.map_cons, hEq1, hEq_tl]
            · refine ⟨X₂ :: Xs_tl, fun X hX => ?_, ?_⟩
              · rcases List.mem_cons.mp hX with h0 | hmem
                · exact Or.inr h0
                · exact hXs_tl X hmem
              · rw [List.map_cons, hEq2, hEq_tl]
      obtain ⟨Xs, hXs, hXs_eq⟩ := hlift_list Xs' hXs'
      have hlift_Y : ∃ Y : Fin N → MvPolynomial (Fin N) ℝ,
          (Y = X₁ ∨ Y = X₂) ∧ Y' = (fun i => MvPolynomial.aeval σ (Y (ι i))) := by
        rcases hY' with hY1 | hY2
        · exact ⟨X₁, Or.inl rfl, hY1⟩
        · exact ⟨X₂, Or.inr rfl, hY2⟩
      obtain ⟨Y, hY, hY_eq⟩ := hlift_Y
      have hfold_eq : (Xs'.foldr polyBracketFin Y') =
          fun i => MvPolynomial.aeval σ ((Xs.foldr polyBracketFin Y) (ι i)) := by
        rw [hXs_eq, hY_eq]
        exact funext (hbracket_foldr Xs Y hXs hY)
      refine ⟨Xs.foldr polyBracketFin Y, ⟨Xs, Y, hXs, hY, rfl⟩, ?_⟩
      rw [hfold_eq]
      exact hL_eval (Xs.foldr polyBracketFin Y) ⟨Xs, Y, hXs, hY, rfl⟩
    · rintro ⟨B, hBmem, rfl⟩
      rcases hBmem with ⟨Xs, Y, hXs, hY, rfl⟩
      let Xs' := Xs.map (fun X i => MvPolynomial.aeval σ (X (ι i)))
      let Y' := fun i => MvPolynomial.aeval σ (Y (ι i))
      have hXs' : ∀ X' ∈ Xs', X' = X'₁ ∨ X' = X'₂ := by
        intro X' hX'
        rcases List.mem_map.mp hX' with ⟨X, hX, hXeq⟩
        rcases hXs X hX with h1 | h2
        · exact Or.inl (by rw [← hXeq, h1])
        · exact Or.inr (by rw [← hXeq, h2])
      have hY' : Y' = X'₁ ∨ Y' = X'₂ := by
        rcases hY with h1 | h2
        · exact Or.inl (by dsimp [Y']; rw [h1]; rfl)
        · exact Or.inr (by dsimp [Y']; rw [h2]; rfl)
      have hfold_eq : (Xs'.foldr polyBracketFin Y') =
          fun i => MvPolynomial.aeval σ ((Xs.foldr polyBracketFin Y) (ι i)) :=
        funext (hbracket_foldr Xs Y hXs hY)
      refine ⟨evalVFFin (Xs'.foldr polyBracketFin Y') 0,
        ⟨Xs'.foldr polyBracketFin Y', ⟨Xs', Y', hXs', hY', rfl⟩, rfl⟩, ?_⟩
      rw [hfold_eq]
      exact hL_eval (Xs.foldr polyBracketFin Y) ⟨Xs, Y, hXs, hY, rfl⟩
  have hm_eq' : Module.finrank ℝ (bracketSpanAtFin X'₁ X'₂ 0) = m := by
    have he := (Submodule.equivMapOfInjective L hL_inj (bracketSpanAtFin X'₁ X'₂ 0)).finrank_eq
    rw [hmap_eq, hm_eq_def] at he
    exact he
  have hm_le' : m ≤ N - 1 := by
    rw [← hm_eq']
    exact (Submodule.finrank_le (bracketSpanAtFin X'₁ X'₂ 0)).trans_eq
      (finrank_euclideanSpace_fin (𝕜 := ℝ))
  exact ⟨hN'_ge2, hΛ''_pos, hΛ''_mono, hΛ''_top, hX'₁_p, hX'₁_l, hX'₂_p, hX'₂_l,
    hX'₁_wt, hX'₂_wt, hbracket_foldr, hm_eq', hm_le'⟩

private theorem vars_aeval_subset {σ τ : Type*} [DecidableEq τ] {S : Finset τ}
    {f : σ → MvPolynomial τ ℝ} (hf : ∀ s : σ, (f s).vars ⊆ S) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval f P).vars ⊆ S := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp [MvPolynomial.vars_C]
  | add P Q ihP ihQ =>
      rw [map_add]
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ihP ihQ)
  | mul_X P s ihP =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ihP (hf s))

private theorem aeval_X_id {σ : Type*} (P : MvPolynomial σ ℝ) :
    MvPolynomial.aeval (MvPolynomial.X (R := ℝ)) P = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q ihP ihQ => simp [map_add, ihP, ihQ]
  | mul_X P s ihP => simp [map_mul, ihP]

private theorem dropOne_pderiv_p0 {N : ℕ}
    (p₀ : Fin N) (ι : Fin (N - 1) → Fin N) (ιInv : Fin N → Fin (N - 1))
    (hι_ne : ∀ i, ι i ≠ p₀) (hι_inv : ∀ i, ιInv (ι i) = i)
    (hι_right : ∀ q, q ≠ p₀ → ι (ιInv q) = q)
    (gp : MvPolynomial (Fin N) ℝ) (hp₀_not_gp : p₀ ∉ gp.vars)
    (restrict0 σ : Fin N → MvPolynomial (Fin (N - 1)) ℝ)
    (hrestrict0_p₀ : restrict0 p₀ = 0)
    (hrestrict0_ne : ∀ q ≠ p₀, restrict0 q = MvPolynomial.X (ιInv q))
    (hσ_p₀ : σ p₀ = MvPolynomial.aeval restrict0 gp)
    (hσ_ne : ∀ q ≠ p₀, σ q = MvPolynomial.X (ιInv q))
    (i : Fin (N - 1)) :
    MvPolynomial.pderiv i (σ p₀) = MvPolynomial.aeval σ (MvPolynomial.pderiv (ι i) gp) := by
  rw [hσ_p₀, pderiv_aeval_sum restrict0 gp i]
  rw [Finset.sum_eq_single (ι i)]
  · have hderiv_self : MvPolynomial.pderiv i (restrict0 (ι i)) = 1 := by
      rw [hrestrict0_ne (ι i) (hι_ne i), MvPolynomial.pderiv_X, hι_inv i, Pi.single_eq_same]
    rw [hderiv_self, mul_one]
    refine aeval_eq_of_vars_subset (S := Finset.univ.erase p₀) ?_ fun q hq => ?_
    · intro r hr
      refine Finset.mem_erase.mpr ⟨fun hrp => ?_, Finset.mem_univ r⟩
      rw [hrp] at hr
      exact notMem_vars_pderiv (ι i) p₀ gp hp₀_not_gp hr
    · have hqne := Finset.ne_of_mem_erase hq
      rw [hrestrict0_ne q hqne, hσ_ne q hqne]
  · intro r _ hr
    by_cases hrp : r = p₀
    · rw [hrp, hrestrict0_p₀, map_zero, mul_zero]
    · have hne : ιInv r ≠ i := fun h => hr (by rw [← hι_right r hrp, h])
      rw [hrestrict0_ne r hrp, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private theorem dropOne_b_p0 {N : ℕ}
    (p₀ : Fin N) (ι : Fin (N - 1) → Fin N) (ιInv : Fin N → Fin (N - 1))
    (hι_ne : ∀ i, ι i ≠ p₀) (hι_inj : Function.Injective ι)
    (hι_right : ∀ q, q ≠ p₀ → ι (ιInv q) = q)
    (gp : MvPolynomial (Fin N) ℝ) (hp₀_not_gp : p₀ ∉ gp.vars)
    (restrict0 σ : Fin N → MvPolynomial (Fin (N - 1)) ℝ)
    (hrestrict0_ne : ∀ q ≠ p₀, restrict0 q = MvPolynomial.X (ιInv q))
    (hσ_p₀ : σ p₀ = MvPolynomial.aeval restrict0 gp)
    (hσ_ne : ∀ q ≠ p₀, σ q = MvPolynomial.X (ιInv q))
    (B : Fin N → MvPolynomial (Fin N) ℝ)
    (hB_tan : ∀ x ∈ {x : EuclideanSpace ℝ (Fin N) |
        (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp},
      evalVFFin B x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
        {x : EuclideanSpace ℝ (Fin N) |
          (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp} x) :
    MvPolynomial.aeval σ (B p₀) =
      ∑ j : Fin (N - 1), MvPolynomial.aeval σ (B (ι j)) *
        MvPolynomial.aeval σ (MvPolynomial.pderiv (ι j) gp) := by
  let coords : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) := WithLp.equiv 2 (Fin N → ℝ)
  let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
  let Γ : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | coords x p₀ = MvPolynomial.eval (coords x) gp}
  let γ : (Fin (N - 1) → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun x' => toVec (fun q => MvPolynomial.eval x' (σ q))
  have hγ_mem : ∀ x' : Fin (N - 1) → ℝ, γ x' ∈ Γ := by
    intro x'
    change MvPolynomial.eval x' (σ p₀) = MvPolynomial.eval (fun q => MvPolynomial.eval x' (σ q)) gp
    rw [hσ_p₀, eval_aeval]
    refine eval_eq_of_vars_subset_fin (I := Finset.univ.erase p₀) ?_ fun q hq => ?_
    · intro r hr
      exact Finset.mem_erase.mpr ⟨fun hrp => hp₀_not_gp (hrp ▸ hr), Finset.mem_univ r⟩
    · have hqne := Finset.ne_of_mem_erase hq
      rw [hrestrict0_ne q hqne, hσ_ne q hqne]
  let IΓ : Finset (Fin N) := Finset.univ.erase p₀
  let hΓ : Fin N → MvPolynomial (Fin N) ℝ := fun q => if q = p₀ then gp else MvPolynomial.X q
  have hIΓ_id : ∀ i ∈ IΓ, hΓ i = MvPolynomial.X i := fun i hi => by
    simp [hΓ, Finset.ne_of_mem_erase hi]
  have hIΓ_vars : ∀ q : Fin N, (hΓ q).vars ⊆ IΓ := by
    intro q r hr
    by_cases hq : q = p₀
    · rw [hq] at hr
      simp only [hΓ, ↓reduceIte] at hr
      exact Finset.mem_erase.mpr ⟨fun hrp => hp₀_not_gp (hrp ▸ hr), Finset.mem_univ r⟩
    · simp only [hΓ, hq, ↓reduceIte, MvPolynomial.vars_X, Finset.mem_singleton] at hr
      subst hr
      exact Finset.mem_erase.mpr ⟨hq, Finset.mem_univ r⟩
  have hΓ_eq : Γ = {x : EuclideanSpace ℝ (Fin N) |
      ∀ q : Fin N, q ∉ IΓ → coords x q = MvPolynomial.eval (coords x) (hΓ q)} := by
    ext x
    simp only [Γ, coords, Set.mem_ofPred_eq, IΓ, Finset.mem_erase, Finset.mem_univ, and_true, not_not]
    constructor
    · intro hx q hq; rw [hq]; simpa [hΓ] using hx
    · intro hx; simpa [hΓ] using hx p₀ rfl
  apply MvPolynomial.funext
  intro x'
  have htan : evalVFFin B (γ x') ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ (γ x') :=
    hB_tan (γ x') (hγ_mem x')
  have hmem_graph : γ x' ∈ {x : EuclideanSpace ℝ (Fin N) |
      ∀ q : Fin N, q ∉ IΓ → coords x q = MvPolynomial.eval (coords x) (hΓ q)} := by
    rw [← hΓ_eq]
    exact hγ_mem x'
  have hx' : ∀ q : Fin N, q ∉ IΓ → coords (γ x') q = MvPolynomial.eval (coords (γ x')) (hΓ q) :=
    hmem_graph
  rw [hΓ_eq, vanishingTangentCr_graph_iff IΓ hΓ hIΓ_id hIΓ_vars hx' (evalVFFin B (γ x'))] at htan
  have htan_p₀ := htan p₀ (by simp [IΓ])
  simp only [hΓ, ↓reduceIte] at htan_p₀
  change MvPolynomial.eval (coords (γ x')) (B p₀) =
    ∑ r : Fin N, MvPolynomial.eval (coords (γ x')) (B r) *
      MvPolynomial.eval (coords (γ x')) (MvPolynomial.pderiv r gp) at htan_p₀
  rw [sum_fin_dropOne p₀ ι ιInv hι_ne hι_inj hι_right] at htan_p₀
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hp₀_not_gp, map_zero, mul_zero, zero_add] at htan_p₀
  have hγ_coords : coords (γ x') = fun q => MvPolynomial.eval x' (σ q) := rfl
  rw [eval_aeval, ← hγ_coords, htan_p₀]
  simp only [map_sum, map_mul, eval_aeval, ← hγ_coords]

private theorem pushforward_vanishingTangent_γ {N : ℕ}
    (p₀ : Fin N) (ι : Fin (N - 1) → Fin N) (ιInv : Fin N → Fin (N - 1))
    (hι_right : ∀ q, q ≠ p₀ → ι (ιInv q) = q)
    (gp : MvPolynomial (Fin N) ℝ)
    (σ : Fin N → MvPolynomial (Fin (N - 1)) ℝ)
    (hσ_ne : ∀ q ≠ p₀, σ q = MvPolynomial.X (ιInv q))
    (hpderiv_σ_p₀ : ∀ i : Fin (N - 1),
      MvPolynomial.pderiv i (σ p₀) = MvPolynomial.aeval σ (MvPolynomial.pderiv (ι i) gp))
    (M' : Set (EuclideanSpace ℝ (Fin (N - 1))))
    (hM'_sub : Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCr ∞ M')
    (M : Set (EuclideanSpace ℝ (Fin N)))
    (hγ_maps : ∀ z' ∈ M',
      ((WithLp.equiv 2 (Fin N → ℝ)).symm
        (fun q => MvPolynomial.eval (WithLp.equiv 2 (Fin (N - 1) → ℝ) z') (σ q))) ∈ M)
    {z' : EuclideanSpace ℝ (Fin (N - 1))} (hz' : z' ∈ M')
    (B : Fin N → MvPolynomial (Fin N) ℝ)
    (hB_p₀ : MvPolynomial.aeval σ (B p₀) =
      ∑ j : Fin (N - 1), MvPolynomial.aeval σ (B (ι j)) *
        MvPolynomial.aeval σ (MvPolynomial.pderiv (ι j) gp))
    (hB'_tan : evalVFFin (fun j => MvPolynomial.aeval σ (B (ι j))) z' ∈
      Catlin.Standard.Calculus.vanishingTangentCr ∞ M' z') :
    evalVFFin B
      ((WithLp.equiv 2 (Fin N → ℝ)).symm
        (fun q => MvPolynomial.eval (WithLp.equiv 2 (Fin (N - 1) → ℝ) z') (σ q))) ∈
      Catlin.Standard.Calculus.vanishingTangentCr ∞ M
        ((WithLp.equiv 2 (Fin N → ℝ)).symm
          (fun q => MvPolynomial.eval (WithLp.equiv 2 (Fin (N - 1) → ℝ) z') (σ q))) := by
  let coords' : EuclideanSpace ℝ (Fin (N - 1)) → (Fin (N - 1) → ℝ) :=
    WithLp.equiv 2 (Fin (N - 1) → ℝ)
  let coords : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) := WithLp.equiv 2 (Fin N → ℝ)
  let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
  let γ : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
    fun y' => toVec (fun q => MvPolynomial.eval (coords' y') (σ q))
  let B' : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ :=
    fun j => MvPolynomial.aeval σ (B (ι j))
  have hγ_cd : ContDiff ℝ ∞ γ := by
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun q => ?_)
    exact contDiff_eval_euclidean (σ q)
  have hcurve' : evalVFFin B' z' ∈ Catlin.Standard.Calculus.curveTangentCr ∞ M' z' :=
    Catlin.Standard.Calculus.embeddedSubmanifoldCr_vanishing_subset_curve
      (by simp) hM'_sub hz' hB'_tan
  rcases hcurve' with ⟨J, α, hJ_open, h0J, hα_cd, hα0, hα_mem, hα_deriv⟩
  have hγα_cd : ContDiffOn ℝ ∞ (γ ∘ α) J := hγ_cd.comp_contDiffOn hα_cd
  have hγα0 : (γ ∘ α) 0 = γ z' := by simp [hα0]
  have hγα_mem : ∀ t ∈ J, (γ ∘ α) t ∈ M := fun t ht => hγ_maps (α t) (hα_mem t ht)
  have hγα_deriv : HasDerivAt (γ ∘ α) (fderiv ℝ γ z' (evalVFFin B' z')) 0 := by
    have hfd : HasFDerivAt γ (fderiv ℝ γ z') (α 0) := by
      rw [hα0]
      exact ((hγ_cd.contDiffAt (x := z')).differentiableAt (by simp)).hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hα_deriv
  have hcurve : fderiv ℝ γ z' (evalVFFin B' z') ∈ Catlin.Standard.Calculus.curveTangentCr ∞ M (γ z') :=
    ⟨J, γ ∘ α, hJ_open, h0J, hγα_cd, hγα0, hγα_mem, hγα_deriv⟩
  have htan : fderiv ℝ γ z' (evalVFFin B' z') ∈
      Catlin.Standard.Calculus.vanishingTangentCr ∞ M (γ z') :=
    Catlin.Standard.Calculus.span_tangentConeAt_le_vanishingTangentCr (by simp)
      (hγ_maps z' hz')
      (Submodule.subset_span (Catlin.Standard.Calculus.curveTangentCr_subset_tangentConeAt M _ hcurve))
  have hfd_eq : fderiv ℝ γ z' (evalVFFin B' z') = evalVFFin B (γ z') := by
    apply (WithLp.equiv 2 (Fin N → ℝ)).injective
    funext q
    let projCLM : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) q).comp
        (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap
    have hcomp : projCLM ∘ γ = fun y' => MvPolynomial.eval (coords' y') (σ q) := rfl
    have hfd_proj : HasFDerivAt (fun y' => MvPolynomial.eval (coords' y') (σ q))
        (projCLM.comp (fderiv ℝ γ z')) z' := by
      have h1 : HasFDerivAt γ (fderiv ℝ γ z') z' :=
        ((hγ_cd.contDiffAt (x := z')).differentiableAt (by simp)).hasFDerivAt
      simpa [hcomp] using projCLM.hasFDerivAt.comp z' h1
    have hproj_val : (WithLp.equiv 2 (Fin N → ℝ)) (fderiv ℝ γ z' (evalVFFin B' z')) q =
        fderiv ℝ (fun y' => MvPolynomial.eval (coords' y') (σ q)) z' (evalVFFin B' z') := by
      have heq := congrArg (fun L : EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ => L (evalVFFin B' z'))
        hfd_proj.fderiv
      exact heq.symm
    rw [hproj_val, fderiv_eval_euclidean (σ q) z' (evalVFFin B' z')]
    change (∑ j : Fin (N - 1), MvPolynomial.eval (coords' z') (B' j) *
        MvPolynomial.eval (coords' z') (MvPolynomial.pderiv j (σ q))) =
      MvPolynomial.eval (coords (γ z')) (B q)
    have hγ_coords : coords (γ z') = fun r => MvPolynomial.eval (coords' z') (σ r) := rfl
    rw [hγ_coords, ← eval_aeval]
    by_cases hq : q = p₀
    · rw [hq]
      simp_rw [hpderiv_σ_p₀]
      have hsum_eval : (∑ j : Fin (N - 1), MvPolynomial.eval (coords' z') (B' j) *
          MvPolynomial.eval (coords' z') (MvPolynomial.aeval σ (MvPolynomial.pderiv (ι j) gp))) =
          MvPolynomial.eval (coords' z') (∑ j : Fin (N - 1),
            MvPolynomial.aeval σ (B (ι j)) * MvPolynomial.aeval σ (MvPolynomial.pderiv (ι j) gp)) := by
        simp only [B', map_sum, map_mul]
      rw [hsum_eval, ← hB_p₀]
    · rw [hσ_ne q hq]
      rw [Finset.sum_eq_single (ιInv q)]
      · simp only [MvPolynomial.pderiv_X, Pi.single_eq_same, map_one, mul_one, B']
        rw [hι_right q hq]
      · intro j _ hj
        simp only [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj.symm, map_zero, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rwa [hfd_eq] at htan

private theorem step13_lift {N m m' : ℕ} (hN3 : 3 ≤ N) (hN'_ge2 : 2 ≤ N - 1)
    (hm_eq : m' = m) (hm'_ge2 : 2 ≤ m') (hm_le : m ≤ N - 1)
    (Λ' : Fin N → ℝ) (hΛ'_pos : ∀ q : Fin N, 0 < Λ' q)
    (X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ)
    (p₀ : Fin N) (hp₀_lt_N2 : p₀.val < N - 2)
    (gp : MvPolynomial (Fin N) ℝ)
    (hgp_vars : ∀ r ∈ gp.vars, p₀.val + 1 ≤ r.val)
    (hgp_wt : MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) gp (1 / Λ' p₀))
    (hΓ_tan : ∀ B ∈ iterBracketsFin X₁ X₂,
      ∀ x ∈ {x : EuclideanSpace ℝ (Fin N) |
        (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp},
        evalVFFin B x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
          {x : EuclideanSpace ℝ (Fin N) |
            (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp} x)
    (ι : Fin (N - 1) → Fin N)
    (hι_def : ι = fun i => if h : i.val < p₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)
    (ιInv : Fin N → Fin (N - 1))
    (hιInv_def : ιInv = fun q => if h : q.val < p₀.val then ⟨q.val, by omega⟩
      else ⟨q.val - 1, by have := q.isLt; omega⟩)
    (Λ'' : Fin (N - 1) → ℝ) (hΛ''_def : Λ'' = fun i => Λ' (ι i))
    (restrict0 : Fin N → MvPolynomial (Fin (N - 1)) ℝ)
    (hrestrict0_def : restrict0 = fun q => if q = p₀ then 0 else MvPolynomial.X (ιInv q))
    (σ : Fin N → MvPolynomial (Fin (N - 1)) ℝ)
    (hσ_def : σ = fun q => if q = p₀ then MvPolynomial.aeval restrict0 gp else MvPolynomial.X (ιInv q))
    (X'₁ : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ)
    (hX'₁_def : X'₁ = fun i => MvPolynomial.aeval σ (X₁ (ι i)))
    (X'₂ : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ)
    (hX'₂_def : X'₂ = fun i => MvPolynomial.aeval σ (X₂ (ι i)))
    (hbracket_foldr : ∀ (Xs : _root_.List (Fin N → MvPolynomial (Fin N) ℝ))
        (Y : Fin N → MvPolynomial (Fin N) ℝ),
      (∀ X ∈ Xs, X = X₁ ∨ X = X₂) → (Y = X₁ ∨ Y = X₂) →
      let Xs' := Xs.map (fun X i => MvPolynomial.aeval σ (X (ι i)))
      let Y' := fun i => MvPolynomial.aeval σ (Y (ι i))
      ∀ i : Fin (N - 1),
        (Xs'.foldr polyBracketFin Y') i =
          MvPolynomial.aeval σ ((Xs.foldr polyBracketFin Y) (ι i)))
    (I' : Finset (Fin (N - 1))) (hPoly' : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ)
    (Z' : Fin (N - 1) → Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ)
    (hI'_card : I'.card = m')
    (hqPenult' : (⟨(N - 1) - 2, by omega⟩ : Fin (N - 1)) ∈ I')
    (hqLast' : (⟨(N - 1) - 1, by omega⟩ : Fin (N - 1)) ∈ I')
    (hhPoly'_id : ∀ i ∈ I', hPoly' i = MvPolynomial.X i)
    (hhPoly'_props : ∀ q : Fin (N - 1), (hPoly' q).vars ⊆ I' ∧
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ'' r) (hPoly' q) (1 / Λ'' q))
    (hM'_sub : Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ ((N - 1) - m')
      (Set.range (fun xI : EuclideanSpace ℝ (Subtype (fun q : Fin (N - 1) => q ∈ I')) =>
        (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm (fun q =>
          MvPolynomial.eval (fun r => if hr : r ∈ I' then (WithLp.equiv 2 _ xI) ⟨r, hr⟩ else 0) (hPoly' q)))))
    (hX'_tan : ∀ x ∈ Set.range (fun xI : EuclideanSpace ℝ (Subtype (fun q : Fin (N - 1) => q ∈ I')) =>
        (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm (fun q =>
          MvPolynomial.eval (fun r => if hr : r ∈ I' then (WithLp.equiv 2 _ xI) ⟨r, hr⟩ else 0) (hPoly' q))),
      evalVFFin X'₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
        (Set.range (fun xI : EuclideanSpace ℝ (Subtype (fun q : Fin (N - 1) => q ∈ I')) =>
          (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm (fun q =>
            MvPolynomial.eval (fun r => if hr : r ∈ I' then (WithLp.equiv 2 _ xI) ⟨r, hr⟩ else 0) (hPoly' q)))) x ∧
      evalVFFin X'₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
        (Set.range (fun xI : EuclideanSpace ℝ (Subtype (fun q : Fin (N - 1) => q ∈ I')) =>
          (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm (fun q =>
            MvPolynomial.eval (fun r => if hr : r ∈ I' then (WithLp.equiv 2 _ xI) ⟨r, hr⟩ else 0) (hPoly' q)))) x)
    (hZ'_mod : ∀ i ∈ I', ∃ (k : ℕ) (f' : Fin k → MvPolynomial (Fin (N - 1)) ℝ)
        (B' : Fin k → Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ),
      (∀ j : Fin k, B' j ∈ iterBracketsFin X'₁ X'₂) ∧ ∀ q : Fin (N - 1), Z' i q = ∑ j : Fin k, f' j * B' j q)
    (hZ'_tan : ∀ i ∈ I', ∀ x ∈ Set.range (fun xI : EuclideanSpace ℝ (Subtype (fun q : Fin (N - 1) => q ∈ I')) =>
        (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm (fun q =>
          MvPolynomial.eval (fun r => if hr : r ∈ I' then (WithLp.equiv 2 _ xI) ⟨r, hr⟩ else 0) (hPoly' q))),
      evalVFFin (Z' i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
        (Set.range (fun xI : EuclideanSpace ℝ (Subtype (fun q : Fin (N - 1) => q ∈ I')) =>
          (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm (fun q =>
            MvPolynomial.eval (fun r => if hr : r ∈ I' then (WithLp.equiv 2 _ xI) ⟨r, hr⟩ else 0) (hPoly' q)))) x)
    (hZ'_unit : ∀ i ∈ I', ∀ i' ∈ I',
      ∀ x ∈ Set.range (fun xI : EuclideanSpace ℝ (Subtype (fun q : Fin (N - 1) => q ∈ I')) =>
        (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm (fun q =>
          MvPolynomial.eval (fun r => if hr : r ∈ I' then (WithLp.equiv 2 _ xI) ⟨r, hr⟩ else 0) (hPoly' q))),
      MvPolynomial.eval (WithLp.equiv 2 (Fin (N - 1) → ℝ) x) (Z' i i') = if i = i' then 1 else 0) :
    let qPenult : Fin N := ⟨N - 2, by omega⟩
    let qLast : Fin N := ⟨N - 1, by omega⟩
    let recip' : Fin N → ℝ := fun q => 1 / Λ' q
    let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
    let coords : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) := WithLp.equiv 2 (Fin N → ℝ)
    2 ≤ m ∧
    ∃ (I : Finset (Fin N)) (hPoly : Fin N → MvPolynomial (Fin N) ℝ)
        (Z : Fin N → Fin N → MvPolynomial (Fin N) ℝ),
      I.card = m ∧
      qPenult ∈ I ∧
      qLast ∈ I ∧
      (∀ i ∈ I, hPoly i = MvPolynomial.X i) ∧
      (∀ q : Fin N, MvPolynomial.vars (hPoly q) ⊆ I ∧
        MvPolynomial.IsWeightedHomogeneous recip' (hPoly q) (recip' q)) ∧
      (let DomI : Type := Subtype (fun q : Fin N => q ∈ I)
        let toVecI : (DomI → ℝ) → EuclideanSpace ℝ DomI := (WithLp.equiv 2 (DomI → ℝ)).symm
        let coordsI : EuclideanSpace ℝ DomI → (DomI → ℝ) := WithLp.equiv 2 (DomI → ℝ)
        let embedI : EuclideanSpace ℝ DomI → (Fin N → ℝ) :=
          fun xI q => if hq : q ∈ I then coordsI xI ⟨q, hq⟩ else 0
        let hMap : EuclideanSpace ℝ DomI → EuclideanSpace ℝ (Fin N) :=
          fun xI => toVec (fun q => MvPolynomial.eval (embedI xI) (hPoly q))
        let M : Set (EuclideanSpace ℝ (Fin N)) := Set.range hMap
        M = {x : EuclideanSpace ℝ (Fin N) |
          ∀ q : Fin N, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)} ∧
        Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m) M ∧
        (∀ x ∈ M,
          evalVFFin X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x ∧
          evalVFFin X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
        (∀ i ∈ I, ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin N) ℝ)
            (B : Fin k → Fin N → MvPolynomial (Fin N) ℝ),
          (∀ j : Fin k, B j ∈ iterBracketsFin X₁ X₂) ∧
          ∀ q : Fin N, Z i q = ∑ j : Fin k, f j * B j q) ∧
        (∀ i ∈ I, ∀ x ∈ M,
          evalVFFin (Z i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
        (∀ i ∈ I, ∀ i' ∈ I, ∀ x ∈ M,
          MvPolynomial.eval (coords x) (Z i i') = if i = i' then 1 else 0) ∧
        (∀ (i : DomI) (xI : EuclideanSpace ℝ DomI),
          evalVFFin (Z i.1) (hMap xI) =
            fderiv ℝ hMap xI (toVecI (fun j : DomI => if j = i then 1 else 0))) ∧
        (∀ z ∈ M,
          Catlin.Standard.Calculus.vanishingTangentCr ∞ M z = bracketSpanAtFin X₁ X₂ z)) := by
  classical
  intro qPenult qLast recip' toVec coords
  have hι_apply : ∀ i : Fin (N - 1),
      ι i = if h : i.val < p₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩ :=
    fun i => congrFun hι_def i
  have hιInv_apply : ∀ q : Fin N,
      ιInv q = if h : q.val < p₀.val then ⟨q.val, by omega⟩
        else ⟨q.val - 1, by have := q.isLt; omega⟩ :=
    fun q => congrFun hιInv_def q
  have hΛ''_apply : ∀ i : Fin (N - 1), Λ'' i = Λ' (ι i) :=
    fun i => congrFun hΛ''_def i
  have hm_ge2 : 2 ≤ m := hm_eq ▸ hm'_ge2
  have hι_ne : ∀ i : Fin (N - 1), ι i ≠ p₀ := by
    intro i hi
    have hv := congrArg Fin.val hi
    rw [hι_apply] at hv
    by_cases h : i.val < p₀.val
    · simp [h] at hv; omega
    · simp [h] at hv; omega
  have hι_inv : ∀ i : Fin (N - 1), ιInv (ι i) = i := by
    intro i
    apply Fin.ext
    rw [hιInv_apply, hι_apply]
    by_cases h : i.val < p₀.val
    · rw [dif_pos h, dif_pos (by dsimp; exact h)]
    · rw [dif_neg h, dif_neg (by dsimp; omega)]
      dsimp
  have hι_right : ∀ q : Fin N, q ≠ p₀ → ι (ιInv q) = q := by
    intro q hq
    have hqv : q.val ≠ p₀.val := fun h => hq (Fin.ext h)
    apply Fin.ext
    rw [hι_apply, hιInv_apply]
    by_cases h : q.val < p₀.val
    · rw [dif_pos h, dif_pos (by dsimp; exact h)]
    · rw [dif_neg h, dif_neg (by dsimp; omega)]
      dsimp
      omega
  have hι_inj : Function.Injective ι := by
    intro i j hij
    have hv := congrArg Fin.val hij
    rw [hι_apply, hι_apply] at hv
    by_cases hi : i.val < p₀.val <;> by_cases hj : j.val < p₀.val
    · simp [hi, hj] at hv; exact Fin.ext hv
    · simp [hi, hj] at hv; omega
    · simp [hi, hj] at hv; omega
    · simp [hi, hj] at hv; exact Fin.ext (by omega)
  have hι_penult : ι ⟨(N - 1) - 2, by omega⟩ = qPenult := by
    apply Fin.ext
    have hnot : ¬ ((N - 1) - 2 < p₀.val) := by omega
    rw [hι_apply]
    simp [qPenult, hnot]
    omega
  have hι_last : ι ⟨(N - 1) - 1, by omega⟩ = qLast := by
    apply Fin.ext
    have hnot : ¬ ((N - 1) - 1 < p₀.val) := by omega
    rw [hι_apply]
    simp [qLast, hnot]
    omega
  have hp₀_not_gp : p₀ ∉ gp.vars := fun h => by
    have := hgp_vars p₀ h
    omega
  let I : Finset (Fin N) := I'.image ι
  have hI_card : I.card = m := by
    rw [Finset.card_image_of_injective I' hι_inj, hI'_card, hm_eq]
  have hqPenult_I : qPenult ∈ I := by
    rw [← hι_penult]
    exact Finset.mem_image_of_mem ι hqPenult'
  have hqLast_I : qLast ∈ I := by
    rw [← hι_last]
    exact Finset.mem_image_of_mem ι hqLast'
  have hmem_I_iff : ∀ q ∈ I, q ≠ p₀ ∧ ιInv q ∈ I' := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
    exact ⟨hι_ne j, by rwa [hι_inv j]⟩
  have hι_mem_I : ∀ j : Fin (N - 1), ι j ∈ I ↔ j ∈ I' := fun j =>
    ⟨fun h => by rcases Finset.mem_image.mp h with ⟨k, hk, hkj⟩; rwa [← hι_inj hkj],
      fun h => Finset.mem_image_of_mem ι h⟩
  let hLift : Fin N → MvPolynomial (Fin N) ℝ :=
    fun q => if q = p₀ then 0 else MvPolynomial.rename ι (hPoly' (ιInv q))
  let hPoly : Fin N → MvPolynomial (Fin N) ℝ :=
    fun q => if q = p₀ then MvPolynomial.aeval hLift gp else MvPolynomial.rename ι (hPoly' (ιInv q))
  have hhPoly_id : ∀ i ∈ I, hPoly i = MvPolynomial.X i := by
    intro i hi
    obtain ⟨hne, hi'⟩ := hmem_I_iff i hi
    simp only [hPoly, hne, ↓reduceIte, hhPoly'_id (ιInv i) hi', MvPolynomial.rename_X, hι_right i hne]
  have hhLift_vars : ∀ s : Fin N, (hLift s).vars ⊆ I := by
    intro s
    by_cases hs : s = p₀
    · simp [hLift, hs]
    · simp only [hLift, hs, ↓reduceIte]
      exact (MvPolynomial.vars_rename ι _).trans
        (Finset.image_subset_image (hhPoly'_props (ιInv s)).1)
  have hhLift_wt : ∀ s : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (hLift s) (recip' s) := by
    intro s
    by_cases hs : s = p₀
    · simp only [hLift, hs, ↓reduceIte]
      exact MvPolynomial.isWeightedHomogeneous_zero (R := ℝ) recip' (recip' p₀)
    · simp only [hLift, hs, ↓reduceIte]
      have hwh := wh_rename (w₁ := fun r => 1 / Λ'' r) (w₂ := recip') (e := ι)
        (fun r => by simp [recip', hΛ''_apply]) (hhPoly'_props (ιInv s)).2
      have hw : 1 / Λ'' (ιInv s) = recip' s := by
        simp [hΛ''_apply, recip', hι_right s hs]
      rwa [hw] at hwh
  have hhPoly_props : ∀ q : Fin N, MvPolynomial.vars (hPoly q) ⊆ I ∧
      MvPolynomial.IsWeightedHomogeneous recip' (hPoly q) (recip' q) := by
    intro q
    by_cases hq : q = p₀
    · simp only [hPoly, hq, ↓reduceIte]
      refine ⟨vars_aeval_subset hhLift_vars gp, ?_⟩
      simpa [hq, recip'] using wh_aeval hhLift_wt hgp_wt
    · have hEq : hPoly q = hLift q := by simp [hPoly, hLift, hq]
      rw [hEq]
      exact ⟨hhLift_vars q, hhLift_wt q⟩
  have hrestrict0_p₀ : restrict0 p₀ = 0 := by rw [hrestrict0_def]; exact if_pos rfl
  have hrestrict0_ne : ∀ q ≠ p₀, restrict0 q = MvPolynomial.X (ιInv q) :=
    fun q hq => by rw [hrestrict0_def]; exact if_neg hq
  have hσ_p₀ : σ p₀ = MvPolynomial.aeval restrict0 gp := by rw [hσ_def]; exact if_pos rfl
  have hσ_ne : ∀ q ≠ p₀, σ q = MvPolynomial.X (ιInv q) :=
    fun q hq => by rw [hσ_def]; exact if_neg hq
  have hpderiv_σ_p₀ : ∀ i : Fin (N - 1),
      MvPolynomial.pderiv i (σ p₀) = MvPolynomial.aeval σ (MvPolynomial.pderiv (ι i) gp) :=
    dropOne_pderiv_p0 p₀ ι ιInv hι_ne hι_inv hι_right gp hp₀_not_gp
      restrict0 σ hrestrict0_p₀ hrestrict0_ne hσ_p₀ hσ_ne
  let coords' : EuclideanSpace ℝ (Fin (N - 1)) → (Fin (N - 1) → ℝ) :=
    WithLp.equiv 2 (Fin (N - 1) → ℝ)
  let toVec' : (Fin (N - 1) → ℝ) → EuclideanSpace ℝ (Fin (N - 1)) :=
    (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm
  let M' : Set (EuclideanSpace ℝ (Fin (N - 1))) := Set.range
    (fun xI : EuclideanSpace ℝ (Subtype (fun q : Fin (N - 1) => q ∈ I')) =>
      toVec' (fun q => MvPolynomial.eval (fun r => if hr : r ∈ I' then (WithLp.equiv 2 _ xI) ⟨r, hr⟩ else 0) (hPoly' q)))
  have hM'_graph : M' = {z' : EuclideanSpace ℝ (Fin (N - 1)) |
      ∀ j : Fin (N - 1), j ∉ I' → coords' z' j = MvPolynomial.eval (coords' z') (hPoly' j)} :=
    graphMap_range_eq I' hPoly' hhPoly'_id (fun q => (hhPoly'_props q).1)
  let γ : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
    fun z' => toVec (fun q => MvPolynomial.eval (coords' z') (σ q))
  have hγ_coord_ι : ∀ z' j, coords (γ z') (ι j) = coords' z' j := fun z' j => by
    change MvPolynomial.eval (coords' z') (σ (ι j)) = coords' z' j
    rw [hσ_ne (ι j) (hι_ne j), MvPolynomial.eval_X, hι_inv j]
  have hγ_eval_rename : ∀ z' (P : MvPolynomial (Fin (N - 1)) ℝ),
      MvPolynomial.eval (coords (γ z')) (MvPolynomial.rename ι P) = MvPolynomial.eval (coords' z') P := by
    intro z' P
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun u => MvPolynomial.eval u P) (funext fun j => hγ_coord_ι z' j)
  refine ⟨hm_ge2, I, hPoly, ?_⟩
  have hZ_ex_i : ∀ i : Fin N, i ∈ I → ∃ (Zi : Fin N → MvPolynomial (Fin N) ℝ),
      (∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin N) ℝ)
          (B : Fin k → Fin N → MvPolynomial (Fin N) ℝ),
        (∀ j : Fin k, B j ∈ iterBracketsFin X₁ X₂) ∧
        ∀ q : Fin N, Zi q = ∑ j : Fin k, f j * B j q) ∧
      (∀ r : Fin (N - 1), MvPolynomial.aeval σ (Zi (ι r)) = Z' (ιInv i) r) := by
    intro i hi
    obtain ⟨_, hi'⟩ := hmem_I_iff i hi
    obtain ⟨k, f', B', hB'mem, hZ'eq⟩ := hZ'_mod (ιInv i) hi'
    have hlift_br : ∀ j : Fin k, ∃ Bj : Fin N → MvPolynomial (Fin N) ℝ,
        Bj ∈ iterBracketsFin X₁ X₂ ∧
        ∀ r : Fin (N - 1), B' j r = MvPolynomial.aeval σ (Bj (ι r)) := by
      intro j
      rcases hB'mem j with ⟨Xs', Y', hXs', hY', hB'eq⟩
      have hlift_list : ∀ (Ls : _root_.List (Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ)),
          (∀ X' ∈ Ls, X' = X'₁ ∨ X' = X'₂) →
          ∃ Xs : _root_.List (Fin N → MvPolynomial (Fin N) ℝ),
            (∀ X ∈ Xs, X = X₁ ∨ X = X₂) ∧
            Ls = Xs.map (fun X r => MvPolynomial.aeval σ (X (ι r))) := by
        intro Ls hLs
        induction Ls with
        | nil => exact ⟨[], fun _ h => False.elim (by simp at h), rfl⟩
        | cons X' Ls_tl ih_Ls =>
            obtain ⟨Xs_tl, hXs_tl, hEq_tl⟩ := ih_Ls (fun X hX => hLs X (by simp [hX]))
            rcases hLs X' (by simp) with hEq1 | hEq2
            · refine ⟨X₁ :: Xs_tl, fun X hX => ?_, ?_⟩
              · rcases List.mem_cons.mp hX with h0 | hmem
                · exact Or.inl h0
                · exact hXs_tl X hmem
              · rw [List.map_cons, hEq1, hEq_tl, hX'₁_def]
            · refine ⟨X₂ :: Xs_tl, fun X hX => ?_, ?_⟩
              · rcases List.mem_cons.mp hX with h0 | hmem
                · exact Or.inr h0
                · exact hXs_tl X hmem
              · rw [List.map_cons, hEq2, hEq_tl, hX'₂_def]
      obtain ⟨Xs, hXs, hXs_eq⟩ := hlift_list Xs' hXs'
      have hlift_Y : ∃ Y : Fin N → MvPolynomial (Fin N) ℝ,
          (Y = X₁ ∨ Y = X₂) ∧ Y' = (fun r => MvPolynomial.aeval σ (Y (ι r))) := by
        rcases hY' with hY1 | hY2
        · exact ⟨X₁, Or.inl rfl, hY1.trans hX'₁_def⟩
        · exact ⟨X₂, Or.inr rfl, hY2.trans hX'₂_def⟩
      obtain ⟨Y, hY, hY_eq⟩ := hlift_Y
      refine ⟨Xs.foldr polyBracketFin Y, ⟨Xs, Y, hXs, hY, rfl⟩, fun r => ?_⟩
      rw [hB'eq, hXs_eq, hY_eq]
      exact hbracket_foldr Xs Y hXs hY r
    let f : Fin k → MvPolynomial (Fin N) ℝ := fun j => MvPolynomial.rename ι (f' j)
    let B : Fin k → Fin N → MvPolynomial (Fin N) ℝ := fun j => (hlift_br j).choose
    refine ⟨fun q => ∑ j : Fin k, f j * B j q,
      ⟨k, f, B, fun j => (hlift_br j).choose_spec.1, fun _ => rfl⟩, fun r => ?_⟩
    rw [map_sum, hZ'eq r]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← (hlift_br j).choose_spec.2 r]
    congr 1
    dsimp [f]
    change MvPolynomial.aeval σ (MvPolynomial.rename ι (f' j)) = f' j
    rw [MvPolynomial.aeval_rename]
    have hcomp : σ ∘ ι = (MvPolynomial.X : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ) := by
      funext s
      exact (hσ_ne (ι s) (hι_ne s)).trans (by rw [hι_inv s])
    rw [hcomp, aeval_X_id]
  let Z : Fin N → Fin N → MvPolynomial (Fin N) ℝ :=
    fun i => if hi : i ∈ I then (hZ_ex_i i hi).choose else 0
  refine ⟨Z, hI_card, hqPenult_I, hqLast_I, hhPoly_id, hhPoly_props, ?_⟩
  intro DomI toVecI coordsI embedI hMap M
  have hM_range : M = {x : EuclideanSpace ℝ (Fin N) |
      ∀ q : Fin N, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)} :=
    graphMap_range_eq I hPoly hhPoly_id (fun q => (hhPoly_props q).1)
  have hM_sub : Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m) M := by
    have hsub := graphMap_isEmbeddedSubmanifold I hI_card hPoly (fun q => (hhPoly_props q).1)
    change Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m)
      {x : EuclideanSpace ℝ (Fin N) |
        ∀ q : Fin N, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)} at hsub
    rwa [← hM_range] at hsub
  have hγ_maps : ∀ z' ∈ M', γ z' ∈ M := by
    intro z' hz'
    rw [hM'_graph] at hz'
    rw [hM_range]
    intro q hq
    by_cases hqp₀ : q = p₀
    · rw [hqp₀]
      simp only [hPoly, ↓reduceIte]
      change MvPolynomial.eval (coords' z') (σ p₀) =
        MvPolynomial.eval (coords (γ z')) (MvPolynomial.aeval hLift gp)
      rw [hσ_p₀, eval_aeval, eval_aeval]
      refine eval_eq_of_vars_subset_fin (I := Finset.univ.erase p₀) ?_ fun r hr => ?_
      · intro s hs
        exact Finset.mem_erase.mpr ⟨fun hsp => hp₀_not_gp (hsp ▸ hs), Finset.mem_univ s⟩
      · have hrne := Finset.ne_of_mem_erase hr
        rw [hrestrict0_ne r hrne, MvPolynomial.eval_X]
        simp only [hLift, hrne, ↓reduceIte]
        rw [hγ_eval_rename]
        by_cases hmem' : ιInv r ∈ I'
        · rw [hhPoly'_id (ιInv r) hmem', MvPolynomial.eval_X]
        · exact hz' (ιInv r) hmem'
    · have hnot' : ιInv q ∉ I' := fun h => hq (by rw [← hι_right q hqp₀]; exact Finset.mem_image_of_mem ι h)
      have hcoord : coords (γ z') q = coords' z' (ιInv q) := by
        change MvPolynomial.eval (coords' z') (σ q) = coords' z' (ιInv q)
        rw [hσ_ne q hqp₀, MvPolynomial.eval_X]
      rw [hcoord, hz' (ιInv q) hnot']
      simp only [hPoly, hqp₀, ↓reduceIte]
      exact (hγ_eval_rename z' (hPoly' (ιInv q))).symm
  have hM_to_M' : ∀ x ∈ M, ∃ z' ∈ M', x = γ z' := by
    intro x hx
    rw [hM_range] at hx
    let z' : EuclideanSpace ℝ (Fin (N - 1)) := toVec' (fun j => coords x (ι j))
    have hz'_mem : z' ∈ M' := by
      rw [hM'_graph]
      intro j hj
      have hij_not : ι j ∉ I := by rwa [hι_mem_I j]
      have hx_ij := hx (ι j) hij_not
      simp only [hPoly, hι_ne j, ↓reduceIte, hι_inv j] at hx_ij
      change coords x (ι j) = MvPolynomial.eval (coords x) (MvPolynomial.rename ι (hPoly' j)) at hx_ij
      rw [MvPolynomial.eval_rename] at hx_ij
      simpa [z', toVec', coords', Function.comp_def] using hx_ij
    refine ⟨z', hz'_mem, ?_⟩
    apply (WithLp.equiv 2 (Fin N → ℝ)).injective
    funext q
    change coords x q = coords (γ z') q
    by_cases hq : q = p₀
    · rw [hq]
      have hγ_memM := hγ_maps z' hz'_mem
      rw [hM_range] at hγ_memM
      have hp₀_not_I : p₀ ∉ I := fun h => (hmem_I_iff p₀ h).1 rfl
      rw [hx p₀ hp₀_not_I, hγ_memM p₀ hp₀_not_I]
      refine eval_eq_of_vars_subset_fin (hhPoly_props p₀).1 fun r hr => ?_
      obtain ⟨hrne, _⟩ := hmem_I_iff r hr
      have hγr : coords (γ z') r = coords x r := by
        change MvPolynomial.eval (coords' z') (σ r) = coords x r
        rw [hσ_ne r hrne, MvPolynomial.eval_X]
        change coords x (ι (ιInv r)) = coords x r
        rw [hι_right r hrne]
      exact hγr.symm
    · have hγq : coords (γ z') q = coords x q := by
        change MvPolynomial.eval (coords' z') (σ q) = coords x q
        rw [hσ_ne q hq, MvPolynomial.eval_X]
        change coords x (ι (ιInv q)) = coords x q
        rw [hι_right q hq]
      exact hγq.symm
  have hB_p₀_of_tan : ∀ B : Fin N → MvPolynomial (Fin N) ℝ,
      (∀ x ∈ {x : EuclideanSpace ℝ (Fin N) |
        (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp},
        evalVFFin B x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
          {x : EuclideanSpace ℝ (Fin N) |
            (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp} x) →
      MvPolynomial.aeval σ (B p₀) =
        ∑ j : Fin (N - 1), MvPolynomial.aeval σ (B (ι j)) *
          MvPolynomial.aeval σ (MvPolynomial.pderiv (ι j) gp) :=
    dropOne_b_p0 p₀ ι ιInv hι_ne hι_inj hι_right gp hp₀_not_gp
      restrict0 σ hrestrict0_ne hσ_p₀ hσ_ne
  have hM'_cr : Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCr ∞ M' := ⟨(N - 1) - m', hM'_sub⟩
  have hX₁_tan_Γ : ∀ x ∈ {x : EuclideanSpace ℝ (Fin N) |
        (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp},
      evalVFFin X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
        {x : EuclideanSpace ℝ (Fin N) |
          (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp} x :=
    hΓ_tan X₁ ⟨[], X₁, fun _ h => False.elim (by simp at h), Or.inl rfl, rfl⟩
  have hX₂_tan_Γ : ∀ x ∈ {x : EuclideanSpace ℝ (Fin N) |
        (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp},
      evalVFFin X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
        {x : EuclideanSpace ℝ (Fin N) |
          (WithLp.equiv 2 (Fin N → ℝ) x) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) gp} x :=
    hΓ_tan X₂ ⟨[], X₂, fun _ h => False.elim (by simp at h), Or.inr rfl, rfl⟩
  have hX_tan : ∀ x ∈ M,
      evalVFFin X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x ∧
      evalVFFin X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x := by
    intro x hx
    obtain ⟨z', hz', rfl⟩ := hM_to_M' x hx
    refine ⟨?_, ?_⟩
    · exact pushforward_vanishingTangent_γ p₀ ι ιInv hι_right gp σ hσ_ne hpderiv_σ_p₀
        M' hM'_cr M hγ_maps hz' X₁ (hB_p₀_of_tan X₁ hX₁_tan_Γ) (hX'₁_def ▸ (hX'_tan z' hz').1)
    · exact pushforward_vanishingTangent_γ p₀ ι ιInv hι_right gp σ hσ_ne hpderiv_σ_p₀
        M' hM'_cr M hγ_maps hz' X₂ (hB_p₀_of_tan X₂ hX₂_tan_Γ) (hX'₂_def ▸ (hX'_tan z' hz').2)
  have hZ_mod : ∀ i ∈ I, ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin N) ℝ)
      (B : Fin k → Fin N → MvPolynomial (Fin N) ℝ),
      (∀ j : Fin k, B j ∈ iterBracketsFin X₁ X₂) ∧ ∀ q : Fin N, Z i q = ∑ j : Fin k, f j * B j q := by
    intro i hi
    simp only [Z, hi, ↓reduceDIte]
    exact (hZ_ex_i i hi).choose_spec.1
  have hZ_tan : ∀ i ∈ I, ∀ x ∈ M,
      evalVFFin (Z i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x := by
    intro i hi x hx
    obtain ⟨z', hz', rfl⟩ := hM_to_M' x hx
    obtain ⟨k, f, B, hBmem, hZeq⟩ := hZ_mod i hi
    have hZi_Γ : ∀ y ∈ {y : EuclideanSpace ℝ (Fin N) |
          (WithLp.equiv 2 (Fin N → ℝ) y) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) gp},
        evalVFFin (Z i) y ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
          {y : EuclideanSpace ℝ (Fin N) |
            (WithLp.equiv 2 (Fin N → ℝ) y) p₀ = MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) gp} y := by
      intro y hy
      have heval_sum : evalVFFin (Z i) y =
          ∑ j : Fin k, MvPolynomial.eval (coords y) (f j) • evalVFFin (B j) y := by
        apply (WithLp.equiv 2 (Fin N → ℝ)).injective
        funext q
        simp [evalVFFin, coords, hZeq q]
      rw [heval_sum]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hΓ_tan (B j) (hBmem j) y hy)
    have hZ'_eq : (fun r => MvPolynomial.aeval σ (Z i (ι r))) = Z' (ιInv i) := by
      funext r
      simp only [Z, hi, ↓reduceDIte]
      exact (hZ_ex_i i hi).choose_spec.2 r
    have hZ'tan : evalVFFin (fun r => MvPolynomial.aeval σ (Z i (ι r))) z' ∈
        Catlin.Standard.Calculus.vanishingTangentCr ∞ M' z' := by
      rw [hZ'_eq]
      exact hZ'_tan (ιInv i) (hmem_I_iff i hi).2 z' hz'
    exact pushforward_vanishingTangent_γ p₀ ι ιInv hι_right gp σ hσ_ne hpderiv_σ_p₀
      M' hM'_cr M hγ_maps hz' (Z i) (hB_p₀_of_tan (Z i) hZi_Γ) hZ'tan
  have hZ_unit : ∀ i ∈ I, ∀ i' ∈ I, ∀ x ∈ M,
      MvPolynomial.eval (coords x) (Z i i') = if i = i' then 1 else 0 := by
    intro i hi i' hi' x hx
    obtain ⟨z', hz', rfl⟩ := hM_to_M' x hx
    obtain ⟨_, hi_I'⟩ := hmem_I_iff i hi
    obtain ⟨hne', hi'_I'⟩ := hmem_I_iff i' hi'
    have hγ_coords : coords (γ z') = fun q => MvPolynomial.eval (coords' z') (σ q) := rfl
    rw [hγ_coords, ← eval_aeval]
    have hZeq : Z i i' = Z i (ι (ιInv i')) := by rw [hι_right i' hne']
    rw [hZeq]
    have hZ_aeval : MvPolynomial.aeval σ (Z i (ι (ιInv i'))) = Z' (ιInv i) (ιInv i') := by
      simp only [Z, hi, ↓reduceDIte]
      exact (hZ_ex_i i hi).choose_spec.2 (ιInv i')
    rw [hZ_aeval, hZ'_unit (ιInv i) hi_I' (ιInv i') hi'_I' z' hz']
    by_cases h_eq : i = i'
    · subst h_eq; simp
    · have hne_inv : ιInv i ≠ ιInv i' := by
        intro heq
        apply h_eq
        rw [← hι_right i (hmem_I_iff i hi).1, ← hι_right i' hne', heq]
      simp [h_eq, hne_inv]
  have hZ_fderiv : ∀ (i : DomI) (xI : EuclideanSpace ℝ DomI),
      evalVFFin (Z i.1) (hMap xI) =
        fderiv ℝ hMap xI (toVecI (fun j : DomI => if j = i then 1 else 0)) := by
    intro i xI
    have hZ_tan_graph : ∀ i ∈ I, ∀ x ∈ {y : EuclideanSpace ℝ (Fin N) |
          ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
            MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)},
        evalVFFin (Z i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
          {y : EuclideanSpace ℝ (Fin N) |
            ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
              MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)} x := by
      intro i hi x hx
      have hM_eq_graph : M = {y : EuclideanSpace ℝ (Fin N) |
          ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
            MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)} := hM_range
      have hxM : x ∈ M := by rw [hM_eq_graph]; exact hx
      rw [← hM_eq_graph]
      exact hZ_tan i hi x hxM
    have hZ_unit_graph : ∀ i ∈ I, ∀ i' ∈ I, ∀ x ∈ {y : EuclideanSpace ℝ (Fin N) |
          ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
            MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)},
        MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) x) (Z i i') = if i = i' then 1 else 0 := by
      intro i hi i' hi' x hx
      have hxM : x ∈ M := by rw [hM_range]; exact hx
      exact hZ_unit i hi i' hi' x hxM
    exact graphMap_fderiv_eq_evalVF I hPoly hhPoly_id (fun q => (hhPoly_props q).1)
      Z hZ_tan_graph hZ_unit_graph i xI
  have hspan_eq : ∀ z ∈ M,
      Catlin.Standard.Calculus.vanishingTangentCr ∞ M z = bracketSpanAtFin X₁ X₂ z := by
    intro z hz
    refine le_antisymm ?_ ?_
    · intro v hv
      let w : EuclideanSpace ℝ (Fin N) := ∑ i : DomI, coords v i.1 • evalVFFin (Z i.1) z
      have hw_span : w ∈ bracketSpanAtFin X₁ X₂ z := by
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        obtain ⟨k, f, B, hBmem, hZeq⟩ := hZ_mod i.1 i.2
        exact evalVFFin_mem_bracketSpanAtFin_of_inPolyModule ⟨k, f, B, hBmem, hZeq⟩ z
      have hw_tan : w ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M z :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hZ_tan i.1 i.2 z hz)
      have hvw_tan : v - w ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M z :=
        Submodule.sub_mem _ hv hw_tan
      have hvw_zero : ∀ i ∈ I, coords (v - w) i = 0 := by
        intro i hi
        have hsum_i : coords w i = coords v i := by
          dsimp [w]
          change (EuclideanSpace.equiv (Fin N) ℝ (∑ j : DomI, coords v j.1 • evalVFFin (Z j.1) z)) i =
            coords v i
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have heval_i : ∀ j : DomI,
              (EuclideanSpace.equiv (Fin N) ℝ (evalVFFin (Z j.1) z)) i = if j.1 = i then 1 else 0 := by
            intro j
            change MvPolynomial.eval (coords z) (Z j.1 i) = _
            exact hZ_unit j.1 j.2 i hi z hz
          simp_rw [heval_i]
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro j _ hj
            have hne : j.1 ≠ i := fun h => hj (Subtype.ext h)
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        have hsub : coords (v - w) i = coords v i - coords w i := rfl
        rw [hsub, hsum_i, sub_self]
      have hz_graph : ∀ q : Fin N, q ∉ I → coords z q = MvPolynomial.eval (coords z) (hPoly q) := by
        rw [hM_range] at hz
        exact hz
      have hvw_eq0 : v - w = 0 := by
        have hM_eq_graph : M = {y : EuclideanSpace ℝ (Fin N) |
            ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
              MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)} := hM_range
        have hvw_tan' : v - w ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞
            {y : EuclideanSpace ℝ (Fin N) |
              ∀ q : Fin N, q ∉ I → (WithLp.equiv 2 (Fin N → ℝ) y) q =
                MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly q)} z := by
          rwa [← hM_eq_graph]
        exact eq_zero_of_vanishingTangentCr_graph I hPoly hhPoly_id (fun q => (hhPoly_props q).1)
          hz_graph hvw_tan' hvw_zero
      rw [sub_eq_zero.mp hvw_eq0]
      exact hw_span
    · rw [bracketSpanAtFin, Submodule.span_le]
      rintro v ⟨B, ⟨Xs, Y, hXs, hY, rfl⟩, rfl⟩
      have hXs_tan : ∀ X ∈ Xs, ∀ y ∈ M,
          Catlin.Standard.Calculus.BracketTangent.evalPolyVF X y ∈
            Catlin.Standard.Calculus.vanishingTangentCr ∞ M y := by
        intro X hX y hy
        rcases hXs X hX with rfl | rfl
        · exact (hX_tan y hy).1
        · exact (hX_tan y hy).2
      have hY_tan : ∀ y ∈ M,
          Catlin.Standard.Calculus.BracketTangent.evalPolyVF Y y ∈
            Catlin.Standard.Calculus.vanishingTangentCr ∞ M y := by
        intro y hy
        rcases hY with rfl | rfl
        · exact (hX_tan y hy).1
        · exact (hX_tan y hy).2
      exact Catlin.Cited.bracketTangent_poly_foldr ⟨N - m, hM_sub⟩ hXs_tan hY_tan z hz
  exact ⟨hM_range, hM_sub, hX_tan, hZ_mod, hZ_tan, hZ_unit, hZ_fderiv, hspan_eq⟩

private theorem lem71_fin :
    ∀ (N : ℕ), 2 ≤ N →
    ∀ (Λ' : Fin N → ℝ), (∀ q : Fin N, 0 < Λ' q) → Monotone Λ' →
      (∀ (hN : 2 ≤ N), Λ' ⟨N - 2, by omega⟩ = Λ' ⟨N - 1, by omega⟩) →
    ∀ (X₁ X₂ : Fin N → MvPolynomial (Fin N) ℝ),
      (∀ (hN : 2 ≤ N), X₁ ⟨N - 2, by omega⟩ = 1) →
      (∀ (hN : 2 ≤ N), X₁ ⟨N - 1, by omega⟩ = 0) →
      (∀ (hN : 2 ≤ N), X₂ ⟨N - 2, by omega⟩ = 0) →
      (∀ (hN : 2 ≤ N), X₂ ⟨N - 1, by omega⟩ = 1) →
      (∀ (hN : 2 ≤ N), ∀ q : Fin N, q < ⟨N - 2, by omega⟩ →
        MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) (X₁ q)
          (1 / Λ' q - 1 / Λ' ⟨N - 1, by omega⟩)) →
      (∀ (hN : 2 ≤ N), ∀ q : Fin N, q < ⟨N - 2, by omega⟩ →
        MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) (X₂ q)
          (1 / Λ' q - 1 / Λ' ⟨N - 1, by omega⟩)) →
    ∀ (hN : 2 ≤ N),
    let qPenult : Fin N := ⟨N - 2, by omega⟩
    let qLast : Fin N := ⟨N - 1, by omega⟩
    let recip' : Fin N → ℝ := fun q => 1 / Λ' q
    let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
    let coords : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) := WithLp.equiv 2 (Fin N → ℝ)
    let evalVF := @evalVFFin N
    let polyBracket := @polyBracketFin N
    let iterBrackets := iterBracketsFin X₁ X₂
    let bracketSpanAt := bracketSpanAtFin X₁ X₂
    let m : ℕ := Module.finrank ℝ (bracketSpanAt 0)
    2 ≤ m ∧
    ∃ (I : Finset (Fin N)) (hPoly : Fin N → MvPolynomial (Fin N) ℝ)
        (Z : Fin N → Fin N → MvPolynomial (Fin N) ℝ),
      I.card = m ∧
      qPenult ∈ I ∧
      qLast ∈ I ∧
      (∀ i ∈ I, hPoly i = MvPolynomial.X i) ∧
      (∀ q : Fin N, MvPolynomial.vars (hPoly q) ⊆ I ∧
        MvPolynomial.IsWeightedHomogeneous recip' (hPoly q) (recip' q)) ∧
      (let DomI : Type := Subtype (fun q : Fin N => q ∈ I)
        let toVecI : (DomI → ℝ) → EuclideanSpace ℝ DomI := (WithLp.equiv 2 (DomI → ℝ)).symm
        let coordsI : EuclideanSpace ℝ DomI → (DomI → ℝ) := WithLp.equiv 2 (DomI → ℝ)
        let embedI : EuclideanSpace ℝ DomI → (Fin N → ℝ) :=
          fun xI q => if hq : q ∈ I then coordsI xI ⟨q, hq⟩ else 0
        let hMap : EuclideanSpace ℝ DomI → EuclideanSpace ℝ (Fin N) :=
          fun xI => toVec (fun q => MvPolynomial.eval (embedI xI) (hPoly q))
        let M : Set (EuclideanSpace ℝ (Fin N)) := Set.range hMap
        M = {x : EuclideanSpace ℝ (Fin N) |
          ∀ q : Fin N, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)} ∧
        Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m) M ∧
        (∀ x ∈ M,
          evalVF X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x ∧
          evalVF X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
        (∀ i ∈ I, ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin N) ℝ)
            (B : Fin k → Fin N → MvPolynomial (Fin N) ℝ),
          (∀ j : Fin k, B j ∈ iterBrackets) ∧
          ∀ q : Fin N, Z i q = ∑ j : Fin k, f j * B j q) ∧
        (∀ i ∈ I, ∀ x ∈ M,
          evalVF (Z i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
        (∀ i ∈ I, ∀ i' ∈ I, ∀ x ∈ M,
          MvPolynomial.eval (coords x) (Z i i') = if i = i' then 1 else 0) ∧
        (∀ (i : DomI) (xI : EuclideanSpace ℝ DomI),
          evalVF (Z i.1) (hMap xI) =
            fderiv ℝ hMap xI (toVecI (fun j : DomI => if j = i then 1 else 0))) ∧
        (∀ z ∈ M,
          Catlin.Standard.Calculus.vanishingTangentCr ∞ M z = bracketSpanAt z)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN_unused Λ' hΛ'_pos hΛ'_mono hΛ'_top_fn X₁ X₂
      hX₁_penult_fn hX₁_last_fn hX₂_penult_fn hX₂_last_fn hX₁_wt_fn hX₂_wt_fn hN
    have hΛ'_top := hΛ'_top_fn hN
    have hX₁_penult := hX₁_penult_fn hN
    have hX₁_last := hX₁_last_fn hN
    have hX₂_penult := hX₂_penult_fn hN
    have hX₂_last := hX₂_last_fn hN
    have hX₁_wt := hX₁_wt_fn hN
    have hX₂_wt := hX₂_wt_fn hN
    dsimp only
    let qPenult : Fin N := ⟨N - 2, by omega⟩
    let qLast : Fin N := ⟨N - 1, by omega⟩
    let recip' : Fin N → ℝ := fun q => 1 / Λ' q
    let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
    let coords : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) := WithLp.equiv 2 (Fin N → ℝ)
    let evalVF : (Fin N → MvPolynomial (Fin N) ℝ) →
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := evalVFFin
    let polyBracket : (Fin N → MvPolynomial (Fin N) ℝ) →
        (Fin N → MvPolynomial (Fin N) ℝ) → (Fin N → MvPolynomial (Fin N) ℝ) := polyBracketFin
    let iterBrackets : Set (Fin N → MvPolynomial (Fin N) ℝ) := iterBracketsFin X₁ X₂
    let bracketSpanAt : EuclideanSpace ℝ (Fin N) → Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
      bracketSpanAtFin X₁ X₂
    let m : ℕ := Module.finrank ℝ (bracketSpanAt 0)
    have hΛ'_top_q : Λ' qPenult = Λ' qLast := hΛ'_top
    have hX₁_p : X₁ qPenult = 1 := hX₁_penult
    have hX₁_l : X₁ qLast = 0 := hX₁_last
    have hX₂_p : X₂ qPenult = 0 := hX₂_penult
    have hX₂_l : X₂ qLast = 1 := hX₂_last
    have hX₁_wt_q : ∀ q < qPenult,
        MvPolynomial.IsWeightedHomogeneous recip' (X₁ q) (recip' q - recip' qLast) := hX₁_wt
    have hX₂_wt_q : ∀ q < qPenult,
        MvPolynomial.IsWeightedHomogeneous recip' (X₂ q) (recip' q - recip' qLast) := hX₂_wt
    -- Step 1: Weights of iterated brackets and `2 ≤ m`
    have step1 :
        (∀ (Xs : _root_.List (Fin N → MvPolynomial (Fin N) ℝ))
            (Y : Fin N → MvPolynomial (Fin N) ℝ),
          (∀ X ∈ Xs, X = X₁ ∨ X = X₂) → (Y = X₁ ∨ Y = X₂) →
          (∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous recip'
            ((Xs.foldr polyBracket Y) i) (recip' i - ((Xs.length + 1 : ℕ) : ℝ) * recip' qLast)) ∧
          (Xs ≠ [] → (Xs.foldr polyBracket Y) qPenult = 0 ∧
            (Xs.foldr polyBracket Y) qLast = 0)) ∧
        2 ≤ m := by
      have hgen_wt : ∀ (Y : Fin N → MvPolynomial (Fin N) ℝ), Y = X₁ ∨ Y = X₂ →
          ∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (Y i) (recip' i - recip' qLast) := by
        intro Y hY i
        rcases lt_trichotomy i qPenult with hlt | heq | hgt
        · rcases hY with rfl | rfl
          · exact hX₁_wt_q i hlt
          · exact hX₂_wt_q i hlt
        · subst heq
          have hw0 : recip' qPenult - recip' qLast = 0 := by
            simp [recip', hΛ'_top_q]
          rw [hw0]
          rcases hY with rfl | rfl
          · rw [hX₁_p]
            exact MvPolynomial.isWeightedHomogeneous_one (R := ℝ) recip'
          · rw [hX₂_p]
            exact MvPolynomial.isWeightedHomogeneous_zero (R := ℝ) recip' 0
        · have hi_last : i = qLast := Fin.ext (by
            have := i.isLt
            have hlt' : (qPenult : Fin N).val < i.val := hgt
            dsimp [qPenult, qLast] at *
            omega)
          subst hi_last
          rw [sub_self]
          rcases hY with rfl | rfl
          · rw [hX₁_l]
            exact MvPolynomial.isWeightedHomogeneous_zero (R := ℝ) recip' 0
          · rw [hX₂_l]
            exact MvPolynomial.isWeightedHomogeneous_one (R := ℝ) recip'
      have hfold_wt : ∀ (Xs : _root_.List (Fin N → MvPolynomial (Fin N) ℝ))
          (Y : Fin N → MvPolynomial (Fin N) ℝ),
          (∀ X ∈ Xs, X = X₁ ∨ X = X₂) → (Y = X₁ ∨ Y = X₂) →
          ∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous recip'
            ((Xs.foldr polyBracket Y) i)
            (recip' i - ((Xs.length + 1 : ℕ) : ℝ) * recip' qLast) := by
        intro Xs Y hXs hY
        induction Xs with
        | nil =>
            simpa using hgen_wt Y hY
        | cons X Xs ih =>
            have hX : X = X₁ ∨ X = X₂ := hXs X List.mem_cons_self
            have hXs' : ∀ Z ∈ Xs, Z = X₁ ∨ Z = X₂ := fun Z hZ => hXs Z (List.mem_cons_of_mem X hZ)
            have ih' := ih hXs'
            have hbr := Catlin.C84.lem72.1 hΛ'_pos
              (tX := recip' qLast) (tY := ((Xs.length + 1 : ℕ) : ℝ) * recip' qLast)
              (hgen_wt X hX) ih'
            intro i
            have hlen : recip' i - recip' qLast - ((Xs.length + 1 : ℕ) : ℝ) * recip' qLast =
                recip' i - (((X :: Xs).length + 1 : ℕ) : ℝ) * recip' qLast := by
              simp only [List.length_cons]
              push_cast
              ring
            have hbr_eq : polyBracketFin X (Xs.foldr polyBracketFin Y) i =
                ∑ j : Fin N, (X j * MvPolynomial.pderiv j ((Xs.foldr polyBracketFin Y) i) -
                  (Xs.foldr polyBracketFin Y) j * MvPolynomial.pderiv j (X i)) := rfl
            rw [List.foldr_cons]
            change MvPolynomial.IsWeightedHomogeneous recip'
              (polyBracketFin X (Xs.foldr polyBracketFin Y) i) _
            rw [hbr_eq, ← hlen]
            exact hbr i
      refine ⟨fun Xs Y hXs hY => ⟨hfold_wt Xs Y hXs hY, fun hne => ?_⟩, ?_⟩
      · have hlen_pos : 1 ≤ Xs.length := List.length_pos_of_ne_nil hne
        have hpos_r : 0 < recip' qLast := one_div_pos.mpr (hΛ'_pos qLast)
        have htop_r : recip' qPenult = recip' qLast := by simp [recip', hΛ'_top_q]
        have hlen_real : (2 : ℝ) ≤ ((Xs.length + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ Xs.length + 1)
        have hneg1 : recip' qPenult - ((Xs.length + 1 : ℕ) : ℝ) * recip' qLast < 0 := by
          rw [htop_r]; nlinarith
        have hneg2 : recip' qLast - ((Xs.length + 1 : ℕ) : ℝ) * recip' qLast < 0 := by
          nlinarith
        exact ⟨wh_eq_zero_of_neg hΛ'_pos (hfold_wt Xs Y hXs hY qPenult) hneg1,
          wh_eq_zero_of_neg hΛ'_pos (hfold_wt Xs Y hXs hY qLast) hneg2⟩
      · let v₁ : EuclideanSpace ℝ (Fin N) := evalVF X₁ 0
        let v₂ : EuclideanSpace ℝ (Fin N) := evalVF X₂ 0
        have hv₁_mem : v₁ ∈ bracketSpanAt 0 :=
          Submodule.subset_span ⟨X₁, ⟨[], X₁, fun _ h => by simp at h, Or.inl rfl, rfl⟩, rfl⟩
        have hv₂_mem : v₂ ∈ bracketSpanAt 0 :=
          Submodule.subset_span ⟨X₂, ⟨[], X₂, fun _ h => by simp at h, Or.inr rfl, rfl⟩, rfl⟩
        have hlin : LinearIndependent ℝ ![v₁, v₂] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hv₁_p : v₁.ofLp qPenult = 1 := by
            dsimp [v₁, evalVF, evalVFFin]
            simp [hX₁_p]
          have hv₂_p : v₂.ofLp qPenult = 0 := by
            dsimp [v₂, evalVF, evalVFFin]
            simp [hX₂_p]
          have hv₁_l : v₁.ofLp qLast = 0 := by
            dsimp [v₁, evalVF, evalVFFin]
            simp [hX₁_l]
          have hv₂_l : v₂.ofLp qLast = 1 := by
            dsimp [v₂, evalVF, evalVFFin]
            simp [hX₂_l]
          have h1 : WithLp.equiv 2 (Fin N → ℝ) (∑ i : Fin 2, c i • ![v₁, v₂] i) qPenult = c 0 := by
            simp [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, hv₁_p, hv₂_p]
          have h2 : WithLp.equiv 2 (Fin N → ℝ) (∑ i : Fin 2, c i • ![v₁, v₂] i) qLast = c 1 := by
            simp [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, hv₁_l, hv₂_l]
          have hc0 : c 0 = 0 := by
            have hq := congrArg (fun u => WithLp.equiv 2 (Fin N → ℝ) u qPenult) hc
            rw [h1] at hq
            simpa using hq
          have hc1 : c 1 = 0 := by
            have hq := congrArg (fun u => WithLp.equiv 2 (Fin N → ℝ) u qLast) hc
            rw [h2] at hq
            simpa using hq
          intro i
          fin_cases i
          · exact hc0
          · exact hc1
        have hspan_le : Submodule.span ℝ (Set.range ![v₁, v₂]) ≤ bracketSpanAt 0 := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact hv₁_mem
          · exact hv₂_mem
        calc
          2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
          _ = Module.finrank ℝ (Submodule.span ℝ (Set.range ![v₁, v₂])) :=
                (finrank_span_eq_card hlin).symm
          _ ≤ Module.finrank ℝ (bracketSpanAt 0) := Submodule.finrank_mono hspan_le
    -- Step 2: Minimal admissible `p ≤ N - 2`
    let Admissible (p : ℕ) (X : Fin N → Fin N → MvPolynomial (Fin N) ℝ)
        (q : Fin N → ℕ) : Prop :=
      X qPenult = X₁ ∧ X qLast = X₂ ∧ q qPenult = 1 ∧ q qLast = 1 ∧
      (∀ j : Fin N, p ≤ j.val →
        X j ∈ iterBrackets ∧ 1 ≤ q j ∧
        ∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (X j i)
          (recip' i - (q j : ℝ) * recip' qLast)) ∧
      ∀ (k : ℕ) (hk : p ≤ k) (hkN : k < N),
        (Matrix.of fun (r c : Fin (N - k)) =>
          MvPolynomial.eval 0 (X ⟨k + r.val, by omega⟩ ⟨k + c.val, by omega⟩)).det ≠ 0
    have step2 : ∃ (p : ℕ) (X : Fin N → Fin N → MvPolynomial (Fin N) ℝ) (q : Fin N → ℕ),
        p ≤ N - 2 ∧ Admissible p X q ∧ ∀ p' < p, ¬ ∃ X' q', Admissible p' X' q' := by
      classical
      let X₀ : Fin N → Fin N → MvPolynomial (Fin N) ℝ :=
        fun j => if j = qPenult then X₁ else if j = qLast then X₂ else 0
      let q₀ : Fin N → ℕ := fun _ => 1
      have hne_pq : qLast ≠ qPenult := by
        intro h
        have := congrArg Fin.val h
        dsimp [qPenult, qLast] at this
        omega
      have hadm_base : Admissible (N - 2) X₀ q₀ := by
        refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
        · simp [X₀]
        · simp [X₀, hne_pq]
        · intro j hj
          have hcases : j = qPenult ∨ j = qLast := by
            have := j.isLt
            by_cases h1 : j.val = N - 2
            · left; exact Fin.ext (by dsimp [qPenult]; omega)
            · right; exact Fin.ext (by dsimp [qLast]; omega)
          rcases hcases with rfl | rfl
          · have hX0p : X₀ qPenult = X₁ := by simp [X₀]
            refine ⟨⟨[], X₁, fun _ h => by simp at h, Or.inl rfl, hX0p⟩, le_rfl, fun i => ?_⟩
            rw [hX0p]
            simpa [q₀] using (step1.1 [] X₁ (fun _ h => by simp at h) (Or.inl rfl)).1 i
          · have hX0l : X₀ qLast = X₂ := by simp [X₀, hne_pq]
            refine ⟨⟨[], X₂, fun _ h => by simp at h, Or.inr rfl, hX0l⟩, le_rfl, fun i => ?_⟩
            rw [hX0l]
            simpa [q₀] using (step1.1 [] X₂ (fun _ h => by simp at h) (Or.inr rfl)).1 i
        · intro k hk hkN
          have hk_cases : k = N - 2 ∨ k = N - 1 := by omega
          rcases hk_cases with rfl | rfl
          · have hM : (Matrix.of fun (r c : Fin (N - (N - 2))) =>
                MvPolynomial.eval 0 (X₀ ⟨(N - 2) + r.val, by omega⟩ ⟨(N - 2) + c.val, by omega⟩)) =
                Matrix.of fun (r c : Fin (N - (N - 2))) => if r = c then (1 : ℝ) else 0 := by
              ext r c
              have hr : r.val = 0 ∨ r.val = 1 := by have := r.isLt; omega
              have hc : c.val = 0 ∨ c.val = 1 := by have := c.isLt; omega
              rcases hr with hr0 | hr1 <;> rcases hc with hc0 | hc1
              · have h1 : (⟨(N - 2) + r.val, by omega⟩ : Fin N) = qPenult := Fin.ext (by dsimp [qPenult]; omega)
                have h2 : (⟨(N - 2) + c.val, by omega⟩ : Fin N) = qPenult := Fin.ext (by dsimp [qPenult]; omega)
                have hrc : r = c := Fin.ext (by omega)
                simp only [Matrix.of_apply]
                rw [h1, h2]
                simp [X₀, hX₁_p, hrc]
              · have h1 : (⟨(N - 2) + r.val, by omega⟩ : Fin N) = qPenult := Fin.ext (by dsimp [qPenult]; omega)
                have h2 : (⟨(N - 2) + c.val, by omega⟩ : Fin N) = qLast := Fin.ext (by dsimp [qLast]; omega)
                have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
                simp only [Matrix.of_apply]
                rw [h1, h2]
                simp [X₀, hX₁_l, hrc]
              · have h1 : (⟨(N - 2) + r.val, by omega⟩ : Fin N) = qLast := Fin.ext (by dsimp [qLast]; omega)
                have h2 : (⟨(N - 2) + c.val, by omega⟩ : Fin N) = qPenult := Fin.ext (by dsimp [qPenult]; omega)
                have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
                simp only [Matrix.of_apply]
                rw [h1, h2]
                simp [X₀, hne_pq, hX₂_p, hrc]
              · have h1 : (⟨(N - 2) + r.val, by omega⟩ : Fin N) = qLast := Fin.ext (by dsimp [qLast]; omega)
                have h2 : (⟨(N - 2) + c.val, by omega⟩ : Fin N) = qLast := Fin.ext (by dsimp [qLast]; omega)
                have hrc : r = c := Fin.ext (by omega)
                simp only [Matrix.of_apply]
                rw [h1, h2]
                simp [X₀, hne_pq, hX₂_l, hrc]
            rw [hM]
            change (1 : Matrix (Fin (N - (N - 2))) (Fin (N - (N - 2))) ℝ).det ≠ 0
            simp
          · have hM : (Matrix.of fun (r c : Fin (N - (N - 1))) =>
                MvPolynomial.eval 0 (X₀ ⟨(N - 1) + r.val, by omega⟩ ⟨(N - 1) + c.val, by omega⟩)) =
                (1 : Matrix (Fin (N - (N - 1))) (Fin (N - (N - 1))) ℝ) := by
              ext r c
              have hr : r.val = 0 := by have := r.isLt; omega
              have hc : c.val = 0 := by have := c.isLt; omega
              have hrc : r = c := Fin.ext (by omega)
              have h1 : (⟨(N - 1) + r.val, by omega⟩ : Fin N) = qLast := Fin.ext (by dsimp [qLast]; omega)
              have h2 : (⟨(N - 1) + c.val, by omega⟩ : Fin N) = qLast := Fin.ext (by dsimp [qLast]; omega)
              simp only [Matrix.of_apply, Matrix.one_apply]
              rw [h1, h2]
              simp [X₀, hne_pq, hX₂_l, hrc]
            rw [hM, Matrix.det_one]
            exact one_ne_zero
      have hex : ∃ p : ℕ, ∃ X q, Admissible p X q := ⟨N - 2, X₀, q₀, hadm_base⟩
      let p := Nat.find hex
      have hp_spec : ∃ X q, Admissible p X q := Nat.find_spec hex
      rcases hp_spec with ⟨X, q, hp_adm⟩
      refine ⟨p, X, q, Nat.find_min' hex ⟨X₀, q₀, hadm_base⟩, hp_adm, fun p' hp' => ?_⟩
      exact Nat.find_min hex hp'
    rcases step2 with ⟨p, X, q, hp_le, hp_adm, hp_min⟩
    rcases hp_adm with ⟨hX_penult, hX_last, hq_penult, hq_last, hX_wt_q, hA_det⟩
    -- Step 3: Claim `Λ' qLast / q j = Λ' j` for `p ≤ j`
    have step3 : ∀ j : Fin N, p ≤ j.val →
        ((q j : ℝ) * recip' qLast = recip' j) ∧
        ∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (X j i) (recip' i - recip' j) := by
      have hclaim : ∀ d : ℕ, ∀ j : Fin N, j.val = N - 1 - d → p ≤ j.val →
          (q j : ℝ) * recip' qLast = recip' j := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ihd =>
          intro j hjd hjp
          by_cases hj_last : j = qLast
          · subst hj_last; simp [hq_last]
          · by_cases hj_pen : j = qPenult
            · subst hj_pen; simp [hq_penult, recip', hΛ'_top_q]
            · have hj_lt : j.val < N - 2 := by
                have := j.isLt
                have h1 : j.val ≠ N - 1 := fun h => hj_last (Fin.ext h)
                have h2 : j.val ≠ N - 2 := fun h => hj_pen (Fin.ext h)
                omega
              let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => Λ' i = Λ' j)
              have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
              let μ' : Fin N := S.max' ⟨j, hjS⟩
              have hjμ' : j ≤ μ' := S.le_max' j hjS
              have hΛ'μ' : Λ' μ' = Λ' j := (Finset.mem_filter.mp (S.max'_mem ⟨j, hjS⟩)).2
              have hΛ'_eq : ∀ i : Fin N, j ≤ i → i ≤ μ' → Λ' i = Λ' j := fun i hij hiμ' =>
                le_antisymm ((hΛ'_mono hiμ').trans hΛ'μ'.le) (hΛ'_mono hij)
              have hΛ'_lt : ∀ i : Fin N, μ' < i → Λ' j < Λ' i := by
                intro i hi
                have hle : Λ' j ≤ Λ' i := hΛ'_mono (hjμ'.trans hi.le)
                refine lt_of_le_of_ne hle fun heq => ?_
                have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm⟩
                exact absurd (S.le_max' i hiS) (not_le_of_gt hi)
              let A : Matrix (Fin (N - j.val)) (Fin (N - j.val)) ℝ :=
                Matrix.of fun r c =>
                  MvPolynomial.eval 0 (X ⟨j.val + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩)
              have hAdet : A.det ≠ 0 := hA_det j.val hjp j.isLt
              let v : Fin (N - j.val) := ⟨μ'.val - j.val, by have := μ'.isLt; have := Fin.le_def.mp hjμ'; omega⟩
              have hupper : ∀ r c : Fin (N - j.val), c ≤ v → v < r → A r c = 0 := by
                intro r c hc hr
                let l : Fin N := ⟨j.val + r.val, by omega⟩
                let i : Fin N := ⟨j.val + c.val, by omega⟩
                have hl_gt_μ' : μ' < l := Fin.lt_def.mpr (by
                  have := Fin.lt_def.mp hr; dsimp [v, l] at *; omega)
                have hi_le_μ' : i ≤ μ' := Fin.le_def.mpr (by
                  have := Fin.le_def.mp hc; dsimp [v, i] at *; omega)
                have hjl : j < l := lt_of_le_of_lt hjμ' hl_gt_μ'
                have hpl : p ≤ l.val := by have := Fin.lt_def.mp hjl; omega
                have hql : (q l : ℝ) * recip' qLast = recip' l :=
                  ihd (N - 1 - l.val) (by have := l.isLt; omega) l (by have := l.isLt; omega) hpl
                have hwt_li : MvPolynomial.IsWeightedHomogeneous recip' (X l i) (recip' i - recip' l) := by
                  rw [← hql]
                  exact (hX_wt_q l hpl).2.2 i
                have hw_pos : 0 < recip' i - recip' l := by
                  have hlt_lam : Λ' i < Λ' l := (hΛ'_mono hi_le_μ').trans_lt (hΛ'μ'.symm ▸ hΛ'_lt l hl_gt_μ')
                  dsimp [recip']
                  exact sub_pos.mpr (one_div_lt_one_div_of_lt (hΛ'_pos i) hlt_lam)
                exact wh_eval_zero_of_pos hΛ'_pos hwt_li hw_pos
              have hsplit := Catlin.Cited.det_finSplit_le_upper v A hupper
              rw [hsplit] at hAdet
              have htop_det : (A.submatrix
                  (fun i : Fin (v.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt v.isLt⟩)
                  (fun i : Fin (v.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt v.isLt⟩)).det ≠ 0 :=
                left_ne_zero_of_mul hAdet
              by_contra hne
              have hrow0 : ∀ c : Fin (v.val + 1),
                  (A.submatrix
                    (fun i : Fin (v.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt v.isLt⟩)
                    (fun i : Fin (v.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt v.isLt⟩)) 0 c = 0 := by
                intro c
                let i : Fin N := ⟨j.val + c.val, by omega⟩
                have hji : j ≤ i := Fin.le_def.mpr (by dsimp [i]; omega)
                have hiμ' : i ≤ μ' := Fin.le_def.mpr (by
                  have := c.isLt; dsimp [v, i] at *; omega)
                have hΛ'ij : Λ' i = Λ' j := hΛ'_eq i hji hiμ'
                have hwt_ji := (hX_wt_q j hjp).2.2 i
                have hw_ne : recip' i - (q j : ℝ) * recip' qLast ≠ 0 := by
                  intro h
                  apply hne
                  dsimp [recip'] at h ⊢
                  rw [← hΛ'ij]
                  exact (sub_eq_zero.mp h).symm
                have hzero_ji : MvPolynomial.eval 0 (X j i) = 0 := by
                  rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
                  · rw [wh_eq_zero_of_neg hΛ'_pos hwt_ji hw_neg, map_zero]
                  · exact wh_eval_zero_of_pos hΛ'_pos hwt_ji hw_pos
                simpa [A, Matrix.submatrix_apply, i] using hzero_ji
              exact htop_det (Matrix.det_eq_zero_of_row_eq_zero 0 hrow0)
      intro j hjp
      have hqj := hclaim (N - 1 - j.val) j (by have := j.isLt; omega) hjp
      refine ⟨hqj, fun i => ?_⟩
      rw [← hqj]
      exact (hX_wt_q j hjp).2.2 i
    -- Step 4: The fields `Y_k` (`p ≤ k`)
    have step4 : ∃ Y : Fin N → Fin N → MvPolynomial (Fin N) ℝ,
        (∀ k : Fin N, p ≤ k.val →
          (∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (Y k i) (recip' i - recip' k)) ∧
          (∀ i : Fin N, p ≤ i.val → MvPolynomial.eval 0 (Y k i) = if k = i then 1 else 0) ∧
          Y k k = 1 ∧
          (∀ i : Fin N, k < i → Y k i = 0) ∧
          inPolyModule X₁ X₂ (Y k)) ∧
        (∀ j : Fin N, p ≤ j.val → ∀ i : Fin N,
          X j i = ∑ k : {k : Fin N // p ≤ k.val},
            MvPolynomial.C (MvPolynomial.eval 0 (X j k.1)) * Y k.1 i) := by
      classical
      let emb : Fin (N - p) → Fin N := fun r => ⟨p + r.val, by omega⟩
      let A_p : Matrix (Fin (N - p)) (Fin (N - p)) ℝ :=
        Matrix.of fun r c => MvPolynomial.eval 0 (X (emb r) (emb c))
      have hAp_det : A_p.det ≠ 0 := hA_det p le_rfl (by omega)
      have hAp_unit : IsUnit A_p.det := isUnit_iff_ne_zero.mpr hAp_det
      let B : Matrix (Fin (N - p)) (Fin (N - p)) ℝ := A_p⁻¹
      have hAp_diag : ∀ r c : Fin (N - p), Λ' (emb r) ≠ Λ' (emb c) → A_p r c = 0 := by
        intro r c hne
        have hwt := (step3 (emb r) (by dsimp [emb]; omega)).2 (emb c)
        have hw_ne : recip' (emb c) - recip' (emb r) ≠ 0 := by
          dsimp [recip']
          intro h
          apply hne
          have h1 : 1 / Λ' (emb c) = 1 / Λ' (emb r) := sub_eq_zero.mp h
          rw [one_div, one_div, inv_inj] at h1; exact h1.symm
        rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
        · simpa [A_p] using congrArg (MvPolynomial.eval 0) (wh_eq_zero_of_neg hΛ'_pos hwt hw_neg)
        · exact wh_eval_zero_of_pos hΛ'_pos hwt hw_pos
      have hB_diag : ∀ r c : Fin (N - p), Λ' (emb r) ≠ Λ' (emb c) → B r c = 0 :=
        blockDiag_inv A_p hAp_det (fun r => Λ' (emb r)) hAp_diag
      have hBA : B * A_p = 1 := Matrix.nonsing_inv_mul A_p hAp_unit
      have hAB : A_p * B = 1 := Matrix.mul_nonsing_inv A_p hAp_unit
      let Y_vf : Fin N → Fin N → MvPolynomial (Fin N) ℝ :=
        fun k i => if hk : p ≤ k.val then
          ∑ r : Fin (N - p), MvPolynomial.C (B ⟨k.val - p, by omega⟩ r) * X (emb r) i
        else 0
      refine ⟨Y_vf, fun k hk => ?_, fun j hj i => ?_⟩
      · have hwt : ∀ i : Fin N,
            MvPolynomial.IsWeightedHomogeneous recip' (Y_vf k i) (recip' i - recip' k) := by
          intro i
          simp only [Y_vf, hk, ↓reduceDIte]
          refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun r _ => ?_
          by_cases hlam : Λ' (⟨p + (k.val - p), by have := k.isLt; omega⟩ : Fin N) = Λ' (emb r)
          · have hk_eq : (⟨p + (k.val - p), by have := k.isLt; omega⟩ : Fin N) = k :=
              Fin.ext (Nat.add_sub_of_le hk)
            rw [hk_eq] at hlam
            have hXwt := (step3 (emb r) (by dsimp [emb]; omega)).2 i
            have heq_w : recip' i - recip' (emb r) = recip' i - recip' k := by
              simp [recip', hlam]
            rw [heq_w] at hXwt
            exact wh_C_mul _ hXwt
          · have hB0 := hB_diag ⟨k.val - p, by omega⟩ r (by simpa [emb] using hlam)
            rw [hB0, map_zero, zero_mul]
            exact MvPolynomial.isWeightedHomogeneous_zero (R := ℝ) recip' _
        have hev : ∀ i : Fin N, p ≤ i.val →
            MvPolynomial.eval 0 (Y_vf k i) = if k = i then 1 else 0 := by
          intro i hi
          simp only [Y_vf, hk, ↓reduceDIte, map_sum, map_mul, MvPolynomial.eval_C]
          have hmul := congrFun (congrFun hBA ⟨k.val - p, by omega⟩) ⟨i.val - p, by omega⟩
          simp only [Matrix.mul_apply, Matrix.one_apply, A_p, Matrix.of_apply] at hmul
          have heq_sum : (∑ r : Fin (N - p), B ⟨k.val - p, by omega⟩ r *
              MvPolynomial.eval 0 (X (emb r) i)) =
              ∑ r : Fin (N - p), B ⟨k.val - p, by omega⟩ r *
                MvPolynomial.eval 0 (X (emb r) (emb ⟨i.val - p, by omega⟩)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 3
            exact Fin.ext (by dsimp [emb]; omega)
          rw [heq_sum, hmul]
          have hfin : (⟨k.val - p, by omega⟩ : Fin (N - p)) = ⟨i.val - p, by omega⟩ ↔ k = i := by
            simp only [Fin.ext_iff]
            omega
          simp [hfin]
        have hkk : Y_vf k k = 1 := by
          have hwt0 : MvPolynomial.IsWeightedHomogeneous recip' (Y_vf k k) 0 := by
            simpa [sub_self] using hwt k
          rw [wh_exists_C_of_zero hΛ'_pos hwt0, hev k hk, if_pos rfl, map_one]
        have hgt0 : ∀ i : Fin N, k < i → Y_vf k i = 0 := by
          intro i hki
          have hi : p ≤ i.val := by have := Fin.lt_def.mp hki; omega
          have hle_lam : Λ' k ≤ Λ' i := hΛ'_mono hki.le
          have hle_w : recip' i - recip' k ≤ 0 := by
            dsimp [recip']
            have hdiv : 1 / Λ' i ≤ 1 / Λ' k :=
              one_div_le_one_div_of_le (hΛ'_pos k) hle_lam
            linarith
          rcases lt_or_eq_of_le hle_w with hlt_w | heq_w
          · exact wh_eq_zero_of_neg hΛ'_pos (hwt i) hlt_w
          · have hwt0 : MvPolynomial.IsWeightedHomogeneous recip' (Y_vf k i) 0 := by
              rw [← heq_w]; exact hwt i
            have hne_ki : k ≠ i := hki.ne
            rw [wh_exists_C_of_zero hΛ'_pos hwt0, hev i hi, if_neg hne_ki, map_zero]
        have hmod : inPolyModule X₁ X₂ (Y_vf k) := by
          have hfun : Y_vf k = fun i => ∑ r : Fin (N - p),
              MvPolynomial.C (B ⟨k.val - p, by omega⟩ r) * X (emb r) i := by
            funext i; simp [Y_vf, hk]
          rw [hfun]
          refine inPolyModule_sum Finset.univ _ fun r _ => ?_
          exact inPolyModule_smul _ (inPolyModule_of_mem (hX_wt_q (emb r) (by dsimp [emb]; omega)).1)
        exact ⟨hwt, hev, hkk, hgt0, hmod⟩
      · let eSub : Fin (N - p) ≃ {k : Fin N // p ≤ k.val} :=
          { toFun := fun r => ⟨emb r, by dsimp [emb]; omega⟩
            invFun := fun k => ⟨k.1.val - p, by omega⟩
            left_inv := fun r => Fin.ext (by dsimp [emb]; omega)
            right_inv := fun k => Subtype.ext (Fin.ext (by dsimp [emb]; omega)) }
        rw [← Equiv.sum_comp eSub]
        have hsum_eq : (∑ r : Fin (N - p),
            MvPolynomial.C (MvPolynomial.eval 0 (X j (eSub r).1)) * Y_vf (eSub r).1 i) =
            ∑ r : Fin (N - p), MvPolynomial.C (A_p ⟨j.val - p, by omega⟩ r) *
              ∑ s : Fin (N - p), MvPolynomial.C (B r s) * X (emb s) i := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hj_eq : emb ⟨j.val - p, by omega⟩ = j := Fin.ext (by dsimp [emb]; omega)
          have hY_eq : Y_vf (eSub r).1 i =
              ∑ s : Fin (N - p), MvPolynomial.C (B r s) * X (emb s) i := by
            have hpr : p ≤ (eSub r).1.val := (eSub r).2
            simp only [Y_vf, hpr, ↓reduceDIte]
            refine Finset.sum_congr rfl fun s _ => ?_
            congr 3
            exact Fin.ext (by dsimp [eSub, emb]; omega)
          rw [hY_eq]
          congr 2
          simp [A_p, hj_eq, eSub]
        rw [hsum_eq]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcollapse : (∑ s : Fin (N - p), ∑ r : Fin (N - p),
            MvPolynomial.C (A_p ⟨j.val - p, by omega⟩ r) * (MvPolynomial.C (B r s) * X (emb s) i)) =
            ∑ s : Fin (N - p), (if (⟨j.val - p, by omega⟩ : Fin (N - p)) = s then 1 else 0) * X (emb s) i := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hmul_ab := congrFun (congrFun hAB ⟨j.val - p, by omega⟩) s
          simp only [Matrix.mul_apply, Matrix.one_apply] at hmul_ab
          have hlhs : (∑ r : Fin (N - p),
              MvPolynomial.C (A_p ⟨j.val - p, by omega⟩ r) * (MvPolynomial.C (B r s) * X (emb s) i)) =
              MvPolynomial.C (∑ r : Fin (N - p), A_p ⟨j.val - p, by omega⟩ r * B r s) * X (emb s) i := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by rw [map_mul, mul_assoc]
          rw [hlhs, hmul_ab]
          split_ifs <;> simp
        rw [hcollapse]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        congr 1
        exact Fin.ext (Nat.add_sub_of_le hj).symm
    rcases step4 with ⟨Y_vf, hY_props, hX_eq_Y⟩
    -- Step 5: The fields `Z_k` (`p ≤ k`)
    have step5 : ∃ Z : Fin N → Fin N → MvPolynomial (Fin N) ℝ,
        (∀ k : Fin N, p ≤ k.val →
          (∀ i : Fin N, p ≤ i.val → Z k i = if i = k then 1 else 0) ∧
          (∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (Z k i) (recip' i - recip' k)) ∧
          inPolyModule X₁ X₂ (Z k)) ∧
        ∃ (f₁ f₂ : {k : Fin N // p ≤ k.val} → MvPolynomial (Fin N) ℝ),
          (∀ i : Fin N, X₁ i = ∑ k : {k : Fin N // p ≤ k.val}, f₁ k * Z k.1 i) ∧
          (∀ i : Fin N, X₂ i = ∑ k : {k : Fin N // p ≤ k.val}, f₂ k * Z k.1 i) := by
      let Z_fn : ℕ → Fin N → MvPolynomial (Fin N) ℝ :=
        WellFounded.fix Nat.lt_wfRel.wf fun m rec =>
          if hm : p + m < N then
            fun q => Y_vf ⟨p + m, hm⟩ q -
              ∑ i : Fin m, Y_vf ⟨p + m, hm⟩ ⟨p + i.val, by omega⟩ * rec i.val i.isLt q
          else fun _ => 0
      have hZ_fn_props : ∀ m : ℕ, (hm : p + m < N) →
          (∀ i : Fin N, p ≤ i.val → Z_fn m i = if i = ⟨p + m, hm⟩ then 1 else 0) ∧
          (∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (Z_fn m i)
            (recip' i - recip' ⟨p + m, hm⟩)) ∧
          inPolyModule X₁ X₂ (Z_fn m) := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro hm
          let k : Fin N := ⟨p + m, hm⟩
          have hk_ge : p ≤ k.val := by dsimp [k]; omega
          have hY_k := hY_props k hk_ge
          have hZ_eq : Z_fn m = fun q => Y_vf k q -
              ∑ i : Fin m, Y_vf k ⟨p + i.val, by omega⟩ * Z_fn i.val q := by
            funext q
            dsimp only [Z_fn]
            rw [WellFounded.fix_eq]
            simp [hm, k]
          refine ⟨fun i hi => ?_, fun i => ?_, ?_⟩
          · rw [hZ_eq]
            dsimp only
            by_cases hik : i = k
            · rw [hik, if_pos rfl]
              have hsum0 : (∑ j : Fin m, Y_vf k ⟨p + j.val, by omega⟩ * Z_fn j.val k) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                have hj_lt : p + j.val < N := by omega
                have hih := (ihm j.val j.isLt hj_lt).1 k (hik ▸ hi)
                have hne : k ≠ (⟨p + j.val, hj_lt⟩ : Fin N) := by
                  intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
                rw [hih, if_neg hne, mul_zero]
              rw [hY_k.2.2.1, hsum0, sub_zero]
            · rw [if_neg hik]
              by_cases hgt : k < i
              · have hsum0 : (∑ j : Fin m, Y_vf k ⟨p + j.val, by omega⟩ * Z_fn j.val i) = 0 := by
                  refine Finset.sum_eq_zero fun j _ => ?_
                  have hj_lt : p + j.val < N := by omega
                  have hih := (ihm j.val j.isLt hj_lt).1 i hi
                  have hne : i ≠ (⟨p + j.val, hj_lt⟩ : Fin N) := by
                    intro h; have := congrArg Fin.val h
                    have := Fin.lt_def.mp hgt
                    dsimp [k] at *; omega
                  rw [hih, if_neg hne, mul_zero]
                rw [hY_k.2.2.2.1 i hgt, hsum0, sub_zero]
              · have hilt : i.val < k.val := by
                  have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
                  have hnotgt : ¬ (k.val < i.val) := fun h => hgt (Fin.lt_def.mpr h)
                  omega
                let j₀ : Fin m := ⟨i.val - p, by dsimp [k] at hilt; omega⟩
                have hsum : (∑ j : Fin m, Y_vf k ⟨p + j.val, by omega⟩ * Z_fn j.val i) =
                    Y_vf k i := by
                  rw [Finset.sum_eq_single j₀]
                  · have hj₀_lt : p + j₀.val < N := by omega
                    have hih := (ihm j₀.val j₀.isLt hj₀_lt).1 i hi
                    have heq_i : i = ⟨p + j₀.val, hj₀_lt⟩ := Fin.ext (by simp [j₀, Nat.add_sub_of_le hi])
                    rw [hih, if_pos heq_i, mul_one,
                      show (⟨p + j₀.val, by omega⟩ : Fin N) = i from heq_i.symm]
                  · intro j _ hjj₀
                    have hj_lt : p + j.val < N := by omega
                    have hih := (ihm j.val j.isLt hj_lt).1 i hi
                    have hne : i ≠ (⟨p + j.val, hj_lt⟩ : Fin N) := by
                      intro h
                      apply hjj₀
                      exact Fin.ext (by
                        have hv := congrArg Fin.val h
                        simp only [j₀] at *
                        omega)
                    rw [hih, if_neg hne, mul_zero]
                  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
                rw [hsum, sub_self]
          · rw [hZ_eq]
            refine MvPolynomial.IsWeightedHomogeneous.sub (hY_k.1 i) ?_
            refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun j _ => ?_
            have hj_lt : p + j.val < N := by omega
            have hw1 := hY_k.1 ⟨p + j.val, hj_lt⟩
            have hw2 := (ihm j.val j.isLt hj_lt).2.1 i
            have heq_w : (recip' ⟨p + j.val, hj_lt⟩ - recip' k) +
                (recip' i - recip' ⟨p + j.val, hj_lt⟩) = recip' i - recip' k := by ring
            rw [← heq_w]
            exact hw1.mul hw2
          · rw [hZ_eq]
            refine inPolyModule_sub hY_k.2.2.2.2 ?_
            refine inPolyModule_sum Finset.univ _ fun j _ => ?_
            have hj_lt : p + j.val < N := by omega
            exact inPolyModule_smul _ (ihm j.val j.isLt hj_lt).2.2
      let Z_vf : Fin N → Fin N → MvPolynomial (Fin N) ℝ :=
        fun k => if hk : p ≤ k.val then Z_fn (k.val - p) else 0
      have hY_in_Z : ∀ m : ℕ, (hm : p + m < N) →
          ∃ g : {k : Fin N // p ≤ k.val} → MvPolynomial (Fin N) ℝ,
            ∀ i : Fin N, Y_vf ⟨p + m, hm⟩ i = ∑ k : {k : Fin N // p ≤ k.val}, g k * Z_vf k.1 i := by
        intro m hm
        let k₀ : Fin N := ⟨p + m, hm⟩
        have hk₀ : p ≤ k₀.val := by dsimp [k₀]; omega
        have hY_comb : ∀ i : Fin N, Y_vf k₀ i = Z_vf k₀ i +
            ∑ j : Fin m, Y_vf k₀ ⟨p + j.val, by omega⟩ * Z_fn j.val i := by
          intro i
          have hZ_def : Z_vf k₀ i = Y_vf k₀ i -
              ∑ j : Fin m, Y_vf k₀ ⟨p + j.val, by omega⟩ * Z_fn j.val i := by
            have hk₀_sub : k₀.val - p = m := by dsimp [k₀]; omega
            simp only [Z_vf, hk₀, ↓reduceDIte, hk₀_sub]
            dsimp only [Z_fn]
            rw [WellFounded.fix_eq]
            simp [hm, k₀]
          rw [hZ_def]
          ring
        let k₀Sub : {k : Fin N // p ≤ k.val} := ⟨k₀, hk₀⟩
        refine ⟨fun k => (if k = k₀Sub then 1 else 0) +
            (if h : k.1.val - p < m then Y_vf k₀ ⟨p + (k.1.val - p), by omega⟩ else 0), fun i => ?_⟩
        rw [hY_comb i]
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1
        let embM : Fin m → {k : Fin N // p ≤ k.val} := fun j => ⟨⟨p + j.val, by omega⟩, by dsimp; omega⟩
        have hinj : Function.Injective embM := fun a b hab => Fin.ext (by
          have := congrArg (fun x : {k : Fin N // p ≤ k.val} => x.1.val) hab
          dsimp [embM] at this; omega)
        have himg : Finset.univ.image embM = Finset.univ.filter (fun k : {k : Fin N // p ≤ k.val} => k.1.val - p < m) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨j, rfl⟩; dsimp [embM]; omega
          · intro hk
            refine ⟨⟨k.1.val - p, hk⟩, Subtype.ext (Fin.ext ?_)⟩
            have := k.2; dsimp [embM]; omega
        have hrhs : (∑ k : {k : Fin N // p ≤ k.val},
            (if h : k.1.val - p < m then Y_vf k₀ ⟨p + (k.1.val - p), by omega⟩ else 0) * Z_vf k.1 i) =
            ∑ k ∈ Finset.univ.filter (fun k : {k : Fin N // p ≤ k.val} => k.1.val - p < m),
              (if h : k.1.val - p < m then Y_vf k₀ ⟨p + (k.1.val - p), by omega⟩ else 0) * Z_vf k.1 i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with h <;> simp
        rw [hrhs, ← himg, Finset.sum_image fun a _ b _ h => hinj h]
        symm
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj_lt : j.val < m := j.isLt
        have hsub : (embM j).1.val - p = j.val := by dsimp [embM]; omega
        have hj_mem : p ≤ (embM j).1.val := (embM j).2
        simp only [embM, hsub, hj_lt, ↓reduceDIte, Z_vf, hj_mem]
      refine ⟨Z_vf, fun k hk => ?_, ?_⟩
      · have hk_lt : p + (k.val - p) < N := by have := k.isLt; omega
        have hspec := hZ_fn_props (k.val - p) hk_lt
        have hk_eq : (⟨p + (k.val - p), hk_lt⟩ : Fin N) = k := Fin.ext (Nat.add_sub_of_le hk)
        simp only [Z_vf, hk, ↓reduceDIte, hk_eq] at hspec ⊢
        exact hspec
      · have hcomb_j : ∀ j : Fin N, p ≤ j.val →
            ∃ f : {k : Fin N // p ≤ k.val} → MvPolynomial (Fin N) ℝ,
              ∀ i : Fin N, X j i = ∑ k : {k : Fin N // p ≤ k.val}, f k * Z_vf k.1 i := by
          intro j hj
          have hY_all : ∀ k : {k : Fin N // p ≤ k.val},
              ∃ g : {k' : Fin N // p ≤ k'.val} → MvPolynomial (Fin N) ℝ,
                ∀ i : Fin N, Y_vf k.1 i = ∑ k' : {k' : Fin N // p ≤ k'.val}, g k' * Z_vf k'.1 i := by
            intro k
            have hk_lt : p + (k.1.val - p) < N := by have := k.1.isLt; omega
            have h := hY_in_Z (k.1.val - p) hk_lt
            have hk_eq : (⟨p + (k.1.val - p), hk_lt⟩ : Fin N) = k.1 := Fin.ext (Nat.add_sub_of_le k.2)
            rwa [hk_eq] at h
          choose g hg using hY_all
          refine ⟨fun k' => ∑ k : {k : Fin N // p ≤ k.val},
            MvPolynomial.C (MvPolynomial.eval 0 (X j k.1)) * g k k', fun i => ?_⟩
          rw [hX_eq_Y j hj i]
          simp_rw [hg _ i, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hp_pen : p ≤ qPenult.val := by dsimp [qPenult]; omega
        have hp_last : p ≤ qLast.val := by dsimp [qLast]; omega
        obtain ⟨f₁, hf₁⟩ := hcomb_j qPenult hp_pen
        obtain ⟨f₂, hf₂⟩ := hcomb_j qLast hp_last
        rw [hX_penult] at hf₁
        rw [hX_last] at hf₂
        exact ⟨f₁, f₂, hf₁, hf₂⟩
    rcases step5 with ⟨Z_vf, hZ_props, ⟨f₁, f₂, hX₁_Z, hX₂_Z⟩⟩
    by_cases hp0 : p = 0
    · -- Step 6: Case `p = 0`
      have step6 :
          2 ≤ m ∧
          ∃ (I : Finset (Fin N)) (hPoly : Fin N → MvPolynomial (Fin N) ℝ)
              (Z : Fin N → Fin N → MvPolynomial (Fin N) ℝ),
            I.card = m ∧
            qPenult ∈ I ∧
            qLast ∈ I ∧
            (∀ i ∈ I, hPoly i = MvPolynomial.X i) ∧
            (∀ q : Fin N, MvPolynomial.vars (hPoly q) ⊆ I ∧
              MvPolynomial.IsWeightedHomogeneous recip' (hPoly q) (recip' q)) ∧
            (let DomI : Type := Subtype (fun q : Fin N => q ∈ I)
              let toVecI : (DomI → ℝ) → EuclideanSpace ℝ DomI := (WithLp.equiv 2 (DomI → ℝ)).symm
              let coordsI : EuclideanSpace ℝ DomI → (DomI → ℝ) := WithLp.equiv 2 (DomI → ℝ)
              let embedI : EuclideanSpace ℝ DomI → (Fin N → ℝ) :=
                fun xI q => if hq : q ∈ I then coordsI xI ⟨q, hq⟩ else 0
              let hMap : EuclideanSpace ℝ DomI → EuclideanSpace ℝ (Fin N) :=
                fun xI => toVec (fun q => MvPolynomial.eval (embedI xI) (hPoly q))
              let M : Set (EuclideanSpace ℝ (Fin N)) := Set.range hMap
              M = {x : EuclideanSpace ℝ (Fin N) |
                ∀ q : Fin N, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)} ∧
              Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m) M ∧
              (∀ x ∈ M,
                evalVF X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x ∧
                evalVF X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
              (∀ i ∈ I, ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin N) ℝ)
                  (B : Fin k → Fin N → MvPolynomial (Fin N) ℝ),
                (∀ j : Fin k, B j ∈ iterBrackets) ∧
                ∀ q : Fin N, Z i q = ∑ j : Fin k, f j * B j q) ∧
              (∀ i ∈ I, ∀ x ∈ M,
                evalVF (Z i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
              (∀ i ∈ I, ∀ i' ∈ I, ∀ x ∈ M,
                MvPolynomial.eval (coords x) (Z i i') = if i = i' then 1 else 0) ∧
              (∀ (i : DomI) (xI : EuclideanSpace ℝ DomI),
                evalVF (Z i.1) (hMap xI) =
                  fderiv ℝ hMap xI (toVecI (fun j : DomI => if j = i then 1 else 0))) ∧
              (∀ z ∈ M,
                Catlin.Standard.Calculus.vanishingTangentCr ∞ M z = bracketSpanAt z)) := by
        subst hp0
        have hZ_unit : ∀ k i : Fin N, Z_vf k i = if i = k then 1 else 0 :=
          fun k i => (hZ_props k (Nat.zero_le _)).1 i (Nat.zero_le _)
        have hspan_top : ∀ z : EuclideanSpace ℝ (Fin N), bracketSpanAt z = ⊤ := by
          intro z
          rw [eq_top_iff]
          intro v _
          have hv_eq : v = ∑ k : Fin N, coords v k • evalVF (Z_vf k) z := by
            apply (WithLp.equiv 2 (Fin N → ℝ)).injective
            funext q
            simp [evalVF, evalVFFin, coords, hZ_unit]
          rw [hv_eq]
          exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
            (evalVFFin_mem_bracketSpanAtFin_of_inPolyModule (hZ_props k (Nat.zero_le _)).2.2 z)
        have hm_eq : m = N := by
          change Module.finrank ℝ (bracketSpanAt 0) = N
          rw [hspan_top 0, finrank_top, finrank_euclideanSpace_fin]
        refine ⟨step1.2, Finset.univ, MvPolynomial.X, Z_vf, ?_, Finset.mem_univ _, Finset.mem_univ _,
          fun _ _ => rfl, fun q => ⟨by simp, MvPolynomial.isWeightedHomogeneous_X (R := ℝ) recip' q⟩, ?_⟩
        · simp [hm_eq]
        · dsimp only
          have hid : ∀ i ∈ (Finset.univ : Finset (Fin N)), (MvPolynomial.X i : MvPolynomial (Fin N) ℝ) = MvPolynomial.X i :=
            fun _ _ => rfl
          have hvars : ∀ q : Fin N, (MvPolynomial.X q : MvPolynomial (Fin N) ℝ).vars ⊆ Finset.univ :=
            fun _ => Finset.subset_univ _
          have hM_eq : Set.range (fun xI : EuclideanSpace ℝ (Subtype (fun q : Fin N => q ∈ (Finset.univ : Finset (Fin N)))) =>
              toVec (fun q => MvPolynomial.eval (fun q_1 => if hq : q_1 ∈ (Finset.univ : Finset (Fin N)) then
                (WithLp.equiv 2 _ xI) ⟨q_1, hq⟩ else 0) (MvPolynomial.X q))) =
              {x : EuclideanSpace ℝ (Fin N) | ∀ q : Fin N, q ∉ (Finset.univ : Finset (Fin N)) →
                coords x q = MvPolynomial.eval (coords x) (MvPolynomial.X q)} :=
            graphMap_range_eq Finset.univ MvPolynomial.X hid hvars
          have hM_univ : {x : EuclideanSpace ℝ (Fin N) | ∀ q : Fin N, q ∉ (Finset.univ : Finset (Fin N)) →
              coords x q = MvPolynomial.eval (coords x) (MvPolynomial.X q)} = Set.univ := by
            ext x; simp
          have hM_sub : Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m)
              {x : EuclideanSpace ℝ (Fin N) | ∀ q : Fin N, q ∉ (Finset.univ : Finset (Fin N)) →
                coords x q = MvPolynomial.eval (coords x) (MvPolynomial.X q)} := by
            simpa [hm_eq] using graphMap_isEmbeddedSubmanifold Finset.univ (Finset.card_fin N) MvPolynomial.X hvars
          have hvan_top : ∀ x : EuclideanSpace ℝ (Fin N),
              Catlin.Standard.Calculus.vanishingTangentCr ∞
                {y : EuclideanSpace ℝ (Fin N) | ∀ q : Fin N, q ∉ (Finset.univ : Finset (Fin N)) →
                  coords y q = MvPolynomial.eval (coords y) (MvPolynomial.X q)} x = ⊤ := by
            intro x
            rw [eq_top_iff]
            intro v _
            rw [vanishingTangentCr_graph_iff Finset.univ MvPolynomial.X hid hvars (fun _ hq => False.elim (hq (Finset.mem_univ _))) v]
            intro _ hq; exact False.elim (hq (Finset.mem_univ _))
          refine ⟨hM_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rwa [← hM_eq] at hM_sub
          · intro x hx
            rw [hM_eq] at hx
            rw [hM_eq, hvan_top x]
            exact ⟨Submodule.mem_top, Submodule.mem_top⟩
          · intro i _
            exact (hZ_props i (Nat.zero_le _)).2.2
          · intro i _ x hx
            rw [hM_eq, hvan_top x]
            exact Submodule.mem_top
          · intro i _ i' _ x _
            rw [hZ_unit i i']
            by_cases h : i = i'
            · subst h; simp
            · have hne : i' ≠ i := fun h' => h h'.symm
              simp [h, hne]
          · intro i xI
            exact graphMap_fderiv_eq_evalVF Finset.univ MvPolynomial.X hid hvars Z_vf
              (fun i _ x hx => by rw [hvan_top x]; exact Submodule.mem_top)
              (fun i _ i' _ x _ => by
                rw [hZ_unit i i']
                by_cases h : i = i'
                · subst h; simp
                · have hne : i' ≠ i := fun h' => h h'.symm
                  simp [h, hne]) i xI
          · intro z _
            rw [hM_eq, hvan_top z, hspan_top z]
      exact step6
    · have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp0
      let p₀ : Fin N := ⟨p - 1, by omega⟩
      -- Auxiliary: `Z_vf k p₀` involves only variables `≥ p`
      have hZ_vars_ge : ∀ k : Fin N, p ≤ k.val → ∀ r : Fin N, r.val < p → r ∉ (Z_vf k p₀).vars := by
        intro k hk r hr hmem
        have hwt := (hZ_props k hk).2.1 p₀
        have hk_pos : 0 < recip' k := one_div_pos.mpr (hΛ'_pos k)
        have hlt_w : recip' p₀ - recip' k < recip' p₀ := by linarith
        have hlt_lam : Λ' p₀ < Λ' r := wh_vars_lt_of_lt hΛ'_pos hwt hlt_w r hmem
        have hr_le : r ≤ p₀ := Fin.le_def.mpr (by dsimp [p₀]; omega)
        exact absurd (hΛ'_mono hr_le) (not_le_of_gt hlt_lam)
      -- Step 7: Case `p ≥ 1`: structure of `Z`-brackets
      have step7 :
          ∀ (ks : _root_.List {k : Fin N // p ≤ k.val}) (k₀ : {k : Fin N // p ≤ k.val}),
            ks ≠ [] →
            let W := (ks.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1)
            let tW : ℝ := recip' k₀.1 + (ks.map (fun k => recip' k.1)).sum
            inPolyModule X₁ X₂ W ∧
            (∀ l : Fin N, p ≤ l.val → W l = 0) ∧
            (∀ l : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (W l) (recip' l - tW)) ∧
            (∀ r : Fin N, r.val < p → r ∉ (W p₀).vars) ∧
            (∀ k : Fin N, p ≤ k.val → polyBracket (Z_vf k) W p₀ = MvPolynomial.pderiv k (W p₀)) ∧
            (∀ i j : Fin N, p ≤ i.val → p ≤ j.val →
              polyBracket (Z_vf i) (Z_vf j) p₀ =
                MvPolynomial.pderiv i (Z_vf j p₀) - MvPolynomial.pderiv j (Z_vf i p₀)) := by
        have hZ_br_all : ∀ (ks : _root_.List {k : Fin N // p ≤ k.val}) (k₀ : {k : Fin N // p ≤ k.val}),
            let W := (ks.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1)
            let tW : ℝ := recip' k₀.1 + (ks.map (fun k => recip' k.1)).sum
            inPolyModule X₁ X₂ W ∧
            (ks ≠ [] → ∀ l : Fin N, p ≤ l.val → W l = 0) ∧
            (∀ l : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (W l) (recip' l - tW)) := by
          intro ks k₀
          induction ks with
          | nil =>
              refine ⟨(hZ_props k₀.1 k₀.2).2.2, fun h => False.elim (h rfl), fun l => ?_⟩
              simpa using (hZ_props k₀.1 k₀.2).2.1 l
          | cons k₁ ks' ih =>
              rcases ih with ⟨ih_mod, ih_zero, ih_wt⟩
              simp only [List.map_cons, List.foldr_cons, List.sum_cons]
              refine ⟨inPolyModule_polyBracket (hZ_props k₁.1 k₁.2).2.2 ih_mod, ?_, fun l => ?_⟩
              · intro _ l hl
                change polyBracketFin (Z_vf k₁.1) ((ks'.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1)) l = 0
                simp only [polyBracketFin]
                refine Finset.sum_eq_zero fun r _ => ?_
                have hdk₁ : MvPolynomial.pderiv r (Z_vf k₁.1 l) = 0 := by
                  rw [(hZ_props k₁.1 k₁.2).1 l hl]
                  split_ifs <;> simp
                have hdw' : MvPolynomial.pderiv r ((ks'.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1) l) = 0 := by
                  by_cases hnil : ks' = []
                  · subst hnil
                    simp only [List.map_nil, List.foldr_nil]
                    rw [(hZ_props k₀.1 k₀.2).1 l hl]
                    split_ifs <;> simp
                  · rw [ih_zero hnil l hl, map_zero]
                rw [hdk₁, hdw', mul_zero, mul_zero, sub_zero]
              · have hbr := lem72_polyBracketFin hΛ'_pos (hZ_props k₁.1 k₁.2).2.1 ih_wt l
                have hlen : recip' l - (recip' k₁.1 + (recip' k₀.1 + (ks'.map (fun k => recip' k.1)).sum)) =
                    recip' l - (recip' k₀.1 + (recip' k₁.1 + (ks'.map (fun k => recip' k.1)).sum)) := by
                  ring
                change MvPolynomial.IsWeightedHomogeneous recip'
                  (polyBracketFin (Z_vf k₁.1) ((ks'.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1)) l)
                  (recip' l - (recip' k₀.1 + (recip' k₁.1 + (ks'.map (fun k => recip' k.1)).sum)))
                rw [← hlen]
                exact hbr
        intro ks k₀ hks
        rcases hZ_br_all ks k₀ with ⟨hmod, hzero, hwt⟩
        have hzero' := hzero hks
        have hvars_W : ∀ r : Fin N, r.val < p → r ∉ ((ks.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1) p₀).vars := by
          intro r hr hmem
          have htW_pos : 0 < recip' k₀.1 + (ks.map (fun k => recip' k.1)).sum := by
            have hsum_nonneg : 0 ≤ (ks.map (fun k => recip' k.1)).sum :=
              List.sum_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
                exact le_of_lt (one_div_pos.mpr (hΛ'_pos k.1))
            linarith [one_div_pos.mpr (hΛ'_pos k₀.1)]
          have hlt_w : recip' p₀ - (recip' k₀.1 + (ks.map (fun k => recip' k.1)).sum) < recip' p₀ := by
            linarith
          have hlt_lam : Λ' p₀ < Λ' r := wh_vars_lt_of_lt hΛ'_pos (hwt p₀) hlt_w r hmem
          have hr_le : r ≤ p₀ := Fin.le_def.mpr (by dsimp [p₀]; omega)
          exact absurd (hΛ'_mono hr_le) (not_le_of_gt hlt_lam)
        refine ⟨hmod, hzero', hwt, hvars_W, fun k hk => ?_, fun i j hi hj => ?_⟩
        · change polyBracketFin (Z_vf k) ((ks.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1)) p₀ = _
          simp only [polyBracketFin]
          rw [Finset.sum_eq_single k]
          · have hZkk : Z_vf k k = 1 := by simp [(hZ_props k hk).1 k hk]
            have hWk : (ks.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1) k = 0 := hzero' k hk
            rw [hZkk, hWk, one_mul, zero_mul, sub_zero]
          · intro r _ hrk
            by_cases hrp : r.val < p
            · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars (hvars_W r hrp),
                MvPolynomial.pderiv_eq_zero_of_notMem_vars (hZ_vars_ge k hk r hrp),
                mul_zero, mul_zero, sub_zero]
            · have hr_ge : p ≤ r.val := Nat.le_of_not_lt hrp
              have hZkr : Z_vf k r = 0 := by rw [(hZ_props k hk).1 r hr_ge, if_neg hrk]
              have hWr : (ks.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1) r = 0 := hzero' r hr_ge
              rw [hZkr, hWr, zero_mul, zero_mul, sub_zero]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
        · change polyBracketFin (Z_vf i) (Z_vf j) p₀ = _
          simp only [polyBracketFin]
          have hterm1 : (∑ r : Fin N, Z_vf i r * MvPolynomial.pderiv r (Z_vf j p₀)) =
              MvPolynomial.pderiv i (Z_vf j p₀) := by
            rw [Finset.sum_eq_single i]
            · rw [(hZ_props i hi).1 i hi, if_pos rfl, one_mul]
            · intro r _ hri
              by_cases hrp : r.val < p
              · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars (hZ_vars_ge j hj r hrp), mul_zero]
              · rw [(hZ_props i hi).1 r (Nat.le_of_not_lt hrp), if_neg hri, zero_mul]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
          have hterm2 : (∑ r : Fin N, Z_vf j r * MvPolynomial.pderiv r (Z_vf i p₀)) =
              MvPolynomial.pderiv j (Z_vf i p₀) := by
            rw [Finset.sum_eq_single j]
            · rw [(hZ_props j hj).1 j hj, if_pos rfl, one_mul]
            · intro r _ hrj
              by_cases hrp : r.val < p
              · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars (hZ_vars_ge i hi r hrp), mul_zero]
              · rw [(hZ_props j hj).1 r (Nat.le_of_not_lt hrp), if_neg hrj, zero_mul]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
          rw [Finset.sum_sub_distrib, hterm1, hterm2]
      -- Step 8: `dx_p(W)(0) = 0` for `Z`-brackets of length ≥ 2
      have step8 :
          ∀ (ks : _root_.List {k : Fin N // p ≤ k.val}) (k₀ : {k : Fin N // p ≤ k.val}),
            ks ≠ [] →
            MvPolynomial.eval 0 (((ks.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1)) p₀) = 0 := by
        intro ks k₀ hks
        rcases step7 ks k₀ hks with ⟨hW_mod, hW_zero, _, _, _, _⟩
        set W := (ks.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf k₀.1)
        by_contra hne0
        rcases hW_mod with ⟨K, f, B, hB_mem, hWeq⟩
        let d : ℕ := N - p
        have hNp : N - (p - 1) = d + 1 := by dsimp [d]; omega
        let embP : Fin d → Fin N := fun r => ⟨p + r.val, by omega⟩
        let embP0 : Fin (d + 1) → Fin N := fun r => ⟨(p - 1) + r.val, by omega⟩
        have hemb0 : embP0 0 = p₀ := Fin.ext (by dsimp [embP0, p₀])
        have hemb_succ : ∀ j : Fin d, embP0 j.succ = embP j := fun j =>
          Fin.ext (by dsimp [embP0, embP]; omega)
        let u : Fin (d + 1) → ℝ := fun c' => MvPolynomial.eval 0 (W (embP0 c'))
        let Mtail : Fin d → Fin (d + 1) → ℝ :=
          fun r c' => MvPolynomial.eval 0 (X (embP r) (embP0 c'))
        have hu0 : u 0 = MvPolynomial.eval 0 (W p₀) := by simp [u, hemb0]
        have hu_succ : ∀ j : Fin d, u j.succ = 0 := by
          intro j
          simp [u, hemb_succ j, hW_zero (embP j) (by dsimp [embP]; omega)]
        have hdet_eq := Catlin.Cited.detMultilinear_finCons_eq_mul_det_tail Mtail hu_succ
        have htail_eq : (Matrix.of fun r j : Fin d => Mtail r j.succ) =
            Matrix.of fun r j : Fin (N - p) =>
              MvPolynomial.eval 0 (X ⟨p + r.val, by omega⟩ ⟨p + j.val, by omega⟩) := by
          ext r j
          simp [Mtail, hemb_succ j, embP]
        have hdet_tail_ne : (Matrix.of fun r j : Fin d => Mtail r j.succ).det ≠ 0 := by
          rw [htail_eq]
          exact hA_det p le_rfl (by omega)
        have hdet_ne : (Matrix.of (Fin.cons u Mtail)).det ≠ 0 := by
          rw [hdet_eq, hu0]
          exact mul_ne_zero hne0 hdet_tail_ne
        have hu_sum : u = ∑ a : Fin K, MvPolynomial.eval 0 (f a) •
            fun c' : Fin (d + 1) => MvPolynomial.eval 0 (B a (embP0 c')) := by
          funext c'
          simp only [u, hWeq (embP0 c'), map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hu_sum] at hdet_ne
        have hdet_ne' : (Matrix.of (Fin.cons (∑ a ∈ (Finset.univ : Finset (Fin K)),
            MvPolynomial.eval 0 (f a) •
              fun c' : Fin (d + 1) => MvPolynomial.eval 0 (B a (embP0 c'))) Mtail)).det ≠ 0 := by
          simpa using hdet_ne
        obtain ⟨a, _, ha_det⟩ := Catlin.Cited.detMultilinear_exists_finCons_ne_zero hdet_ne'
        rcases hB_mem a with ⟨Xs_a, Y_a, hXs_a, hY_a, hBa_eq⟩
        let qBa : ℕ := Xs_a.length + 1
        have hBa_wt : ∀ i : Fin N, MvPolynomial.IsWeightedHomogeneous recip' (B a i)
            (recip' i - (qBa : ℝ) * recip' qLast) := by
          rw [hBa_eq]
          exact (step1.1 Xs_a Y_a hXs_a hY_a).1
        let X' : Fin N → Fin N → MvPolynomial (Fin N) ℝ := fun j => if j = p₀ then B a else X j
        let q' : Fin N → ℕ := fun j => if j = p₀ then qBa else q j
        have hp₀_lt : p₀.val < N - 2 := by dsimp [p₀]; omega
        have hne_pen : p₀ ≠ qPenult := by
          intro h; have := congrArg Fin.val h; dsimp [qPenult] at this; omega
        have hne_last : p₀ ≠ qLast := by
          intro h; have := congrArg Fin.val h; dsimp [qLast] at this; omega
        have hadm' : Admissible (p - 1) X' q' := by
          refine ⟨by simp [X', hne_pen.symm, hX_penult], by simp [X', hne_last.symm, hX_last],
            by simp [q', hne_pen.symm, hq_penult], by simp [q', hne_last.symm, hq_last], ?_, ?_⟩
          · intro j hj
            by_cases hjp : j = p₀
            · subst hjp
              refine ⟨?_, ?_, ?_⟩
              · simp only [X', ↓reduceIte]; exact ⟨Xs_a, Y_a, hXs_a, hY_a, hBa_eq⟩
              · simp [q', qBa]
              · simp [X', q', hBa_wt]
            · have hj_ge : p ≤ j.val := by
                have hne_val : j.val ≠ p - 1 := fun h => hjp (Fin.ext (by dsimp [p₀]; omega))
                omega
              simp only [X', q', hjp, ↓reduceIte]
              exact hX_wt_q j hj_ge
          · intro k hk hkN
            by_cases hkp : k = p - 1
            · subst hkp
              let eFin : Fin (N - (p - 1)) ≃ Fin (d + 1) :=
                ⟨Fin.cast hNp, Fin.cast hNp.symm, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
              let M₁ := Matrix.of fun (r c : Fin (N - (p - 1))) =>
                MvPolynomial.eval 0 (X' ⟨(p - 1) + r.val, by omega⟩ ⟨(p - 1) + c.val, by omega⟩)
              let M₂ := Matrix.of (Fin.cons (fun c' : Fin (d + 1) => MvPolynomial.eval 0 (B a (embP0 c'))) Mtail)
              have hM_eq : M₂ = M₁.reindex eFin eFin := by
                ext r c
                simp only [M₂, M₁, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
                  Equiv.coe_fn_symm_mk]
                have hc0 : (⟨(p - 1) + (eFin.symm c).val, by omega⟩ : Fin N) = embP0 c :=
                  Fin.ext (by dsimp [embP0, eFin])
                refine Fin.cases ?_ (fun r' => ?_) r
                · simp only [Fin.cons_zero]
                  have hr0 : (⟨(p - 1) + (eFin.symm 0).val, by omega⟩ : Fin N) = p₀ :=
                    Fin.ext rfl
                  rw [hr0, hc0]
                  simp only [X', ↓reduceIte]
                · simp only [Fin.cons_succ, Mtail]
                  have hr' : (⟨(p - 1) + (eFin.symm r'.succ).val, by omega⟩ : Fin N) = embP r' :=
                    Fin.ext (by dsimp [embP, eFin]; omega)
                  have hne_r : embP r' ≠ p₀ := by
                    intro h; have := congrArg Fin.val h; dsimp [embP, p₀] at this; omega
                  rw [hr', hc0]
                  simp only [X', hne_r, ↓reduceIte]
              have hM_det : M₂.det = M₁.det := by
                rw [hM_eq, Matrix.det_reindex_self]
              exact hM_det ▸ ha_det
            · have hk_ge : p ≤ k := by omega
              have hM_eq : (Matrix.of fun (r c : Fin (N - k)) =>
                  MvPolynomial.eval 0 (X' ⟨k + r.val, by omega⟩ ⟨k + c.val, by omega⟩)) =
                  Matrix.of fun (r c : Fin (N - k)) =>
                    MvPolynomial.eval 0 (X ⟨k + r.val, by omega⟩ ⟨k + c.val, by omega⟩) := by
                ext r c
                have hne_r : (⟨k + r.val, by omega⟩ : Fin N) ≠ p₀ := by
                  intro h; have := congrArg Fin.val h; dsimp [p₀] at this; omega
                simp [X', hne_r]
              rw [hM_eq]
              exact hA_det k hk_ge hkN
        exact hp_min (p - 1) (by omega) ⟨X', q', hadm'⟩
      -- Step 9: Closedness `∂_i d^j_{p₀} - ∂_j d^i_{p₀} = 0`
      have step9 :
          ∀ i j : Fin N, p ≤ i.val → p ≤ j.val →
            MvPolynomial.pderiv i (Z_vf j p₀) - MvPolynomial.pderiv j (Z_vf i p₀) = 0 := by
        intro i j hi hj
        let eij : MvPolynomial (Fin N) ℝ := MvPolynomial.pderiv i (Z_vf j p₀) - MvPolynomial.pderiv j (Z_vf i p₀)
        let S : Set (Fin N) := {r | p ≤ r.val}
        have heij_vars : ∀ r : Fin N, r ∉ S → MvPolynomial.pderiv r eij = 0 := by
          intro r hr
          have hrp : r.val < p := Nat.lt_of_not_le hr
          simp only [eij, map_sub]
          rw [pderiv_comm r i, pderiv_comm r j,
            MvPolynomial.pderiv_eq_zero_of_notMem_vars (hZ_vars_ge j hj r hrp),
            MvPolynomial.pderiv_eq_zero_of_notMem_vars (hZ_vars_ge i hi r hrp),
            map_zero, map_zero, sub_self]
        have hword : ∀ L : _root_.List (Fin N), (∀ r ∈ L, r ∈ S) →
            ∃ ks : _root_.List {k : Fin N // p ≤ k.val}, ks ≠ [] ∧
              L.foldr (fun r q => MvPolynomial.pderiv r q) eij =
                ((ks.map (fun k => Z_vf k.1)).foldr polyBracket (Z_vf j)) p₀ := by
          intro L hL
          induction L with
          | nil =>
              refine ⟨[⟨i, hi⟩], List.cons_ne_nil _ _, ?_⟩
              simp only [List.foldr_nil, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
              exact ((step7 [⟨i, hi⟩] ⟨j, hj⟩ (List.cons_ne_nil _ _)).2.2.2.2.2 i j hi hj).symm
          | cons r L' ih =>
              have hr : r ∈ S := hL r List.mem_cons_self
              have hL' : ∀ s ∈ L', s ∈ S := fun s hs => hL s (List.mem_cons_of_mem r hs)
              rcases ih hL' with ⟨ks, hks_ne, hks_eq⟩
              refine ⟨⟨r, hr⟩ :: ks, List.cons_ne_nil _ _, ?_⟩
              simp only [List.foldr_cons, hks_eq, List.map_cons]
              exact ((step7 ks ⟨j, hj⟩ hks_ne).2.2.2.2.1 r hr).symm
        refine Catlin.Cited.polyDerivativesZero_of_supported_word_pderiv (0 : Fin N → ℝ) heij_vars fun L hL => ?_
        rcases hword L hL with ⟨ks, hks_ne, hks_eq⟩
        rw [hks_eq]
        exact step8 ks ⟨j, hj⟩ hks_ne
      -- Step 10: Primitive `g_p`
      have step10 :
          ∃ gp : MvPolynomial (Fin N) ℝ,
            (∀ r : Fin N, r ∈ gp.vars → p ≤ r.val) ∧
            MvPolynomial.IsWeightedHomogeneous recip' gp (recip' p₀) ∧
            ∀ k : Fin N, p ≤ k.val → MvPolynomial.pderiv k gp = Z_vf k p₀ := by
        classical
        let gp : MvPolynomial (Fin N) ℝ := MvPolynomial.C (Λ' p₀) *
          ∑ i : {k : Fin N // p ≤ k.val}, MvPolynomial.C (1 / Λ' i.1) * MvPolynomial.X i.1 * Z_vf i.1 p₀
        refine ⟨gp, ?_, ?_, ?_⟩
        · intro r hr
          have hr1 := Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hr)
          have hr_sum_mem : r ∈ (∑ i : {k : Fin N // p ≤ k.val},
              MvPolynomial.C (1 / Λ' i.1) * MvPolynomial.X i.1 * Z_vf i.1 p₀).vars := by
            rcases hr1 with hc | hs
            · simp at hc
            · exact hs
          have hr_sum := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hr_sum_mem)
          rcases hr_sum with ⟨i, _, hri⟩
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hri) with hleft | hright
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hleft) with hc | hx
            · simp at hc
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hx
              subst hx; exact i.2
          · by_contra hnot
            exact hZ_vars_ge i.1 i.2 r (Nat.lt_of_not_le hnot) hright
        · refine wh_C_mul _ (MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun i _ => ?_)
          have hw_X : MvPolynomial.IsWeightedHomogeneous recip' (MvPolynomial.X i.1 : MvPolynomial (Fin N) ℝ) (recip' i.1) :=
            MvPolynomial.isWeightedHomogeneous_X (R := ℝ) recip' i.1
          have hw_Z := (hZ_props i.1 i.2).2.1 p₀
          have heq_w : recip' i.1 + (recip' p₀ - recip' i.1) = recip' p₀ := by ring
          rw [← heq_w]
          exact (wh_C_mul _ hw_X).mul hw_Z
        · intro k hk
          simp only [gp, MvPolynomial.pderiv_C_mul, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
            zero_mul, zero_add, MvPolynomial.pderiv_X]
          have hterm1 : (∑ i : {i : Fin N // p ≤ i.val},
              MvPolynomial.C (1 / Λ' i.1) *
                Pi.single (M := fun _ => MvPolynomial (Fin N) ℝ) k (1 : MvPolynomial (Fin N) ℝ) i.1 *
                Z_vf i.1 p₀) =
              MvPolynomial.C (1 / Λ' k) * Z_vf k p₀ := by
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro i _ hik
              have hne : i.1 ≠ k := fun h => hik (Subtype.ext h)
              simp [Pi.single_eq_of_ne hne]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          have hterm2 : (∑ i : {i : Fin N // p ≤ i.val},
              MvPolynomial.C (1 / Λ' i.1) * MvPolynomial.X i.1 * MvPolynomial.pderiv k (Z_vf i.1 p₀)) =
              ∑ l : Fin N, MvPolynomial.C (1 / Λ' l) * MvPolynomial.X l * MvPolynomial.pderiv l (Z_vf k p₀) := by
            have hcongr : (∑ i : {i : Fin N // p ≤ i.val},
                MvPolynomial.C (1 / Λ' i.1) * MvPolynomial.X i.1 * MvPolynomial.pderiv k (Z_vf i.1 p₀)) =
                ∑ i : {i : Fin N // p ≤ i.val},
                  MvPolynomial.C (1 / Λ' i.1) * MvPolynomial.X i.1 * MvPolynomial.pderiv i.1 (Z_vf k p₀) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sub_eq_zero.mp (step9 k i.1 hk i.2)]
            rw [hcongr]
            let embSub : {i : Fin N // p ≤ i.val} → Fin N := Subtype.val
            rw [← Finset.sum_image (f := fun l : Fin N =>
                MvPolynomial.C (1 / Λ' l) * MvPolynomial.X l * MvPolynomial.pderiv l (Z_vf k p₀))
              (g := embSub) fun a _ b _ h => Subtype.ext h]
            refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl_not => ?_
            have hlp : l.val < p := by
              by_contra hge
              apply hl_not
              rw [Finset.mem_image]
              exact ⟨⟨l, Nat.le_of_not_lt hge⟩, Finset.mem_univ _, rfl⟩
            rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars (hZ_vars_ge k hk l hlp), mul_zero]
          have heuler := Catlin.C84.W3.euler hΛ'_pos ((hZ_props k hk).2.1 p₀)
          have hsplit : (∑ i : {i : Fin N // p ≤ i.val},
              ((MvPolynomial.C (1 / Λ' i.1) * Pi.single (M := fun _ => MvPolynomial (Fin N) ℝ) k (1 : MvPolynomial (Fin N) ℝ) i.1) * Z_vf i.1 p₀ +
                MvPolynomial.C (1 / Λ' i.1) * MvPolynomial.X i.1 * MvPolynomial.pderiv k (Z_vf i.1 p₀))) =
              MvPolynomial.C (1 / Λ' k) * Z_vf k p₀ +
                MvPolynomial.C (recip' p₀ - recip' k) * Z_vf k p₀ := by
            rw [Finset.sum_add_distrib, hterm1, hterm2, heuler]
          rw [hsplit]
          have hΛp₀_ne : Λ' p₀ ≠ 0 := ne_of_gt (hΛ'_pos p₀)
          calc
            MvPolynomial.C (Λ' p₀) * (MvPolynomial.C (1 / Λ' k) * Z_vf k p₀ +
                MvPolynomial.C (recip' p₀ - recip' k) * Z_vf k p₀)
              = MvPolynomial.C (Λ' p₀ * (1 / Λ' k + (1 / Λ' p₀ - 1 / Λ' k))) * Z_vf k p₀ := by
                  simp only [recip', map_add, map_sub, map_mul]; ring
            _ = MvPolynomial.C 1 * Z_vf k p₀ := by
                  have hring : 1 / Λ' k + (1 / Λ' p₀ - 1 / Λ' k) = 1 / Λ' p₀ := by ring
                  rw [hring, mul_one_div_cancel hΛp₀_ne]
            _ = Z_vf k p₀ := by simp
      rcases step10 with ⟨gp, hgp_vars, hgp_wt, hgp_deriv⟩
      -- Step 11: Straightening diffeomorphism `G` and hypersurface `Γ`
      have step11 :
          let Γ : Set (EuclideanSpace ℝ (Fin N)) :=
            {x | coords x p₀ = MvPolynomial.eval (coords x) gp}
          Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ 1 Γ ∧
          (∀ k : Fin N, p ≤ k.val → ∀ x ∈ Γ,
            evalVF (Z_vf k) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x) ∧
          (∀ x ∈ Γ,
            evalVF X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x ∧
            evalVF X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x) ∧
          (∀ B ∈ iterBrackets, ∀ x ∈ Γ,
            evalVF B x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x) := by
        intro Γ
        let IΓ : Finset (Fin N) := Finset.univ.erase p₀
        let hΓ : Fin N → MvPolynomial (Fin N) ℝ := fun q => if q = p₀ then gp else MvPolynomial.X q
        have hIΓ_card : IΓ.card = N - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_fin]
        have hIΓ_id : ∀ i ∈ IΓ, hΓ i = MvPolynomial.X i := fun i hi => by
          simp [hΓ, Finset.ne_of_mem_erase hi]
        have hIΓ_vars : ∀ q : Fin N, (hΓ q).vars ⊆ IΓ := by
          intro q r hr
          by_cases hq : q = p₀
          · subst hq
            simp only [hΓ, ↓reduceIte] at hr
            exact Finset.mem_erase.mpr ⟨by
              intro h; have h1 := congrArg Fin.val h; have h2 := hgp_vars r hr
              dsimp [p₀] at h1; omega, Finset.mem_univ r⟩
          · simp only [hΓ, hq, ↓reduceIte, MvPolynomial.vars_X, Finset.mem_singleton] at hr
            subst hr
            exact Finset.mem_erase.mpr ⟨hq, Finset.mem_univ r⟩
        have hΓ_eq : Γ = {x : EuclideanSpace ℝ (Fin N) |
            ∀ q : Fin N, q ∉ IΓ → coords x q = MvPolynomial.eval (coords x) (hΓ q)} := by
          ext x
          simp only [Γ, Set.mem_ofPred_eq, IΓ, Finset.mem_erase, Finset.mem_univ, and_true, not_not]
          constructor
          · intro hx q hq; subst hq; simpa [hΓ] using hx
          · intro hx; simpa [hΓ] using hx p₀ rfl
        have hΓ_sub : Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ 1 Γ := by
          have hsub := graphMap_isEmbeddedSubmanifold IΓ hIΓ_card hΓ hIΓ_vars
          have hN1 : N - (N - 1) = 1 := by omega
          rw [hN1] at hsub
          rwa [hΓ_eq]
        have hZ_tan : ∀ k : Fin N, p ≤ k.val → ∀ x ∈ Γ,
            evalVF (Z_vf k) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x := by
          intro k hk x hx
          have hx' : ∀ q : Fin N, q ∉ IΓ → coords x q = MvPolynomial.eval (coords x) (hΓ q) := by
            rw [hΓ_eq] at hx; exact hx
          rw [hΓ_eq]
          rw [vanishingTangentCr_graph_iff IΓ hΓ hIΓ_id hIΓ_vars hx' (evalVF (Z_vf k) x)]
          intro q hq
          have hqp : q = p₀ := by simpa [IΓ] using hq
          subst hqp
          simp only [hΓ, ↓reduceIte]
          change MvPolynomial.eval (coords x) (Z_vf k p₀) =
            ∑ r : Fin N, MvPolynomial.eval (coords x) (Z_vf k r) * MvPolynomial.eval (coords x) (MvPolynomial.pderiv r gp)
          rw [Finset.sum_eq_single k]
          · have hZkk : Z_vf k k = 1 := by rw [(hZ_props k hk).1 k hk, if_pos rfl]
            rw [hZkk, map_one, one_mul, hgp_deriv k hk]
          · intro r _ hrk
            by_cases hrp : r.val < p
            · have hr_not : r ∉ gp.vars := fun hmem => absurd (hgp_vars r hmem) (not_le_of_gt hrp)
              rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hr_not, map_zero, mul_zero]
            · rw [(hZ_props k hk).1 r (Nat.le_of_not_lt hrp)]; simp [hrk]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
        have hX_tan : ∀ x ∈ Γ,
            evalVF X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x ∧
            evalVF X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x := by
          intro x hx
          have heval_sum : ∀ (f : {k : Fin N // p ≤ k.val} → MvPolynomial (Fin N) ℝ)
              (X : Fin N → MvPolynomial (Fin N) ℝ),
              (∀ i : Fin N, X i = ∑ k : {k : Fin N // p ≤ k.val}, f k * Z_vf k.1 i) →
              evalVF X x = ∑ k : {k : Fin N // p ≤ k.val},
                MvPolynomial.eval (coords x) (f k) • evalVF (Z_vf k.1) x := by
            intro f X hXf
            apply (WithLp.equiv 2 (Fin N → ℝ)).injective
            funext i
            simp [evalVF, evalVFFin, coords, hXf i]
          refine ⟨?_, ?_⟩
          · rw [heval_sum f₁ X₁ hX₁_Z]
            exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hZ_tan k.1 k.2 x hx)
          · rw [heval_sum f₂ X₂ hX₂_Z]
            exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hZ_tan k.1 k.2 x hx)
        have hB_tan : ∀ B ∈ iterBrackets, ∀ x ∈ Γ,
            evalVF B x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ x := by
          intro B hB x hx
          rcases hB with ⟨Xs, Y, hXs, hY, rfl⟩
          have hXs_tan : ∀ X ∈ Xs, ∀ z ∈ Γ,
              Catlin.Standard.Calculus.BracketTangent.evalPolyVF X z ∈
                Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ z := by
            intro X hX z hz
            rcases hXs X hX with rfl | rfl
            · exact (hX_tan z hz).1
            · exact (hX_tan z hz).2
          have hY_tan : ∀ z ∈ Γ,
              Catlin.Standard.Calculus.BracketTangent.evalPolyVF Y z ∈
                Catlin.Standard.Calculus.vanishingTangentCr ∞ Γ z := by
            intro z hz
            rcases hY with rfl | rfl
            · exact (hX_tan z hz).1
            · exact (hX_tan z hz).2
          exact Catlin.Cited.bracketTangent_poly_foldr ⟨1, hΓ_sub⟩ hXs_tan hY_tan x hx
        exact ⟨hΓ_sub, hZ_tan, hX_tan, hB_tan⟩
      -- Step 12: Restricted problem on `Fin (N - 1)`
      have step12 :
          let ι : Fin (N - 1) → Fin N :=
            fun i => if h : i.val < p₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
          let ιInv : Fin N → Fin (N - 1) :=
            fun q => if h : q.val < p₀.val then ⟨q.val, by dsimp [p₀] at h; omega⟩
              else ⟨q.val - 1, by have := q.isLt; omega⟩
          let Λ'' : Fin (N - 1) → ℝ := fun i => Λ' (ι i)
          let restrict0 : Fin N → MvPolynomial (Fin (N - 1)) ℝ :=
            fun q => if q = p₀ then 0 else MvPolynomial.X (ιInv q)
          let σ : Fin N → MvPolynomial (Fin (N - 1)) ℝ :=
            fun q => if q = p₀ then MvPolynomial.aeval restrict0 gp
              else MvPolynomial.X (ιInv q)
          let X'₁ : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ :=
            fun i => MvPolynomial.aeval σ (X₁ (ι i))
          let X'₂ : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ :=
            fun i => MvPolynomial.aeval σ (X₂ (ι i))
          2 ≤ N - 1 ∧
          (∀ i : Fin (N - 1), 0 < Λ'' i) ∧
          Monotone Λ'' ∧
          (∀ (hN' : 2 ≤ N - 1), Λ'' ⟨(N - 1) - 2, by omega⟩ = Λ'' ⟨(N - 1) - 1, by omega⟩) ∧
          (∀ (hN' : 2 ≤ N - 1), X'₁ ⟨(N - 1) - 2, by omega⟩ = 1) ∧
          (∀ (hN' : 2 ≤ N - 1), X'₁ ⟨(N - 1) - 1, by omega⟩ = 0) ∧
          (∀ (hN' : 2 ≤ N - 1), X'₂ ⟨(N - 1) - 2, by omega⟩ = 0) ∧
          (∀ (hN' : 2 ≤ N - 1), X'₂ ⟨(N - 1) - 1, by omega⟩ = 1) ∧
          (∀ (hN' : 2 ≤ N - 1), ∀ i : Fin (N - 1), i < ⟨(N - 1) - 2, by omega⟩ →
            MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ'' r) (X'₁ i)
              (1 / Λ'' i - 1 / Λ'' ⟨(N - 1) - 1, by omega⟩)) ∧
          (∀ (hN' : 2 ≤ N - 1), ∀ i : Fin (N - 1), i < ⟨(N - 1) - 2, by omega⟩ →
            MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ'' r) (X'₂ i)
              (1 / Λ'' i - 1 / Λ'' ⟨(N - 1) - 1, by omega⟩)) ∧
          (∀ (Xs : _root_.List (Fin N → MvPolynomial (Fin N) ℝ))
              (Y : Fin N → MvPolynomial (Fin N) ℝ),
            (∀ X ∈ Xs, X = X₁ ∨ X = X₂) → (Y = X₁ ∨ Y = X₂) →
            let Xs' := Xs.map (fun X i => MvPolynomial.aeval σ (X (ι i)))
            let Y' := fun i => MvPolynomial.aeval σ (Y (ι i))
            ∀ i : Fin (N - 1),
              (Xs'.foldr polyBracketFin Y') i =
                MvPolynomial.aeval σ ((Xs.foldr polyBracket Y) (ι i))) ∧
          Module.finrank ℝ (bracketSpanAtFin X'₁ X'₂ 0) = m ∧
          m ≤ N - 1 := by
        exact step12_dropOne (by omega) Λ' hΛ'_pos hΛ'_mono hΛ'_top_q
          X₁ X₂ hX₁_p hX₁_l hX₂_p hX₂_l hX₁_wt hX₂_wt p₀ (by dsimp [p₀]; omega)
          gp (fun r hr => by have := hgp_vars r hr; dsimp [p₀]; omega) hgp_wt rfl step11.2.2.2
      -- Step 13: Apply induction hypothesis on `N - 1` and lift `(I', hPoly', Z')`
      have step13 :
          2 ≤ m ∧
          ∃ (I : Finset (Fin N)) (hPoly : Fin N → MvPolynomial (Fin N) ℝ)
              (Z : Fin N → Fin N → MvPolynomial (Fin N) ℝ),
            I.card = m ∧
            qPenult ∈ I ∧
            qLast ∈ I ∧
            (∀ i ∈ I, hPoly i = MvPolynomial.X i) ∧
            (∀ q : Fin N, MvPolynomial.vars (hPoly q) ⊆ I ∧
              MvPolynomial.IsWeightedHomogeneous recip' (hPoly q) (recip' q)) ∧
            (let DomI : Type := Subtype (fun q : Fin N => q ∈ I)
              let toVecI : (DomI → ℝ) → EuclideanSpace ℝ DomI := (WithLp.equiv 2 (DomI → ℝ)).symm
              let coordsI : EuclideanSpace ℝ DomI → (DomI → ℝ) := WithLp.equiv 2 (DomI → ℝ)
              let embedI : EuclideanSpace ℝ DomI → (Fin N → ℝ) :=
                fun xI q => if hq : q ∈ I then coordsI xI ⟨q, hq⟩ else 0
              let hMap : EuclideanSpace ℝ DomI → EuclideanSpace ℝ (Fin N) :=
                fun xI => toVec (fun q => MvPolynomial.eval (embedI xI) (hPoly q))
              let M : Set (EuclideanSpace ℝ (Fin N)) := Set.range hMap
              M = {x : EuclideanSpace ℝ (Fin N) |
                ∀ q : Fin N, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)} ∧
              Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m) M ∧
              (∀ x ∈ M,
                evalVF X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x ∧
                evalVF X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
              (∀ i ∈ I, ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin N) ℝ)
                  (B : Fin k → Fin N → MvPolynomial (Fin N) ℝ),
                (∀ j : Fin k, B j ∈ iterBrackets) ∧
                ∀ q : Fin N, Z i q = ∑ j : Fin k, f j * B j q) ∧
              (∀ i ∈ I, ∀ x ∈ M,
                evalVF (Z i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
              (∀ i ∈ I, ∀ i' ∈ I, ∀ x ∈ M,
                MvPolynomial.eval (coords x) (Z i i') = if i = i' then 1 else 0) ∧
              (∀ (i : DomI) (xI : EuclideanSpace ℝ DomI),
                evalVF (Z i.1) (hMap xI) =
                  fderiv ℝ hMap xI (toVecI (fun j : DomI => if j = i then 1 else 0))) ∧
              (∀ z ∈ M,
                Catlin.Standard.Calculus.vanishingTangentCr ∞ M z = bracketSpanAt z)) := by
        let ι : Fin (N - 1) → Fin N :=
          fun i => if h : i.val < p₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        let ιInv : Fin N → Fin (N - 1) :=
          fun q => if h : q.val < p₀.val then ⟨q.val, by dsimp [p₀] at h; omega⟩
            else ⟨q.val - 1, by have := q.isLt; omega⟩
        let Λ'' : Fin (N - 1) → ℝ := fun i => Λ' (ι i)
        let restrict0 : Fin N → MvPolynomial (Fin (N - 1)) ℝ :=
          fun q => if q = p₀ then 0 else MvPolynomial.X (ιInv q)
        let σ : Fin N → MvPolynomial (Fin (N - 1)) ℝ :=
          fun q => if q = p₀ then MvPolynomial.aeval restrict0 gp
            else MvPolynomial.X (ιInv q)
        let X'₁ : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ :=
          fun i => MvPolynomial.aeval σ (X₁ (ι i))
        let X'₂ : Fin (N - 1) → MvPolynomial (Fin (N - 1)) ℝ :=
          fun i => MvPolynomial.aeval σ (X₂ (ι i))
        rcases step12 with ⟨hN'_ge2, hΛ''_pos, hΛ''_mono, hΛ''_top, hX'₁_p, hX'₁_l, hX'₂_p, hX'₂_l,
          hX'₁_wt, hX'₂_wt, hbracket_foldr, hm_eq', hm_le'⟩
        have hih := ih (N - 1) (by omega) hN'_ge2 Λ'' hΛ''_pos hΛ''_mono hΛ''_top
          X'₁ X'₂ hX'₁_p hX'₁_l hX'₂_p hX'₂_l hX'₁_wt hX'₂_wt hN'_ge2
        rcases hih with ⟨hm'_ge2, I', hPoly', Z', hI'_card, hqPenult', hqLast',
          hhPoly'_id, hhPoly'_props, hM'_range, hM'_sub, hX'_tan, hZ'_mod, hZ'_tan, hZ'_unit, _, _⟩
        exact step13_lift (by omega) hN'_ge2 hm_eq' hm'_ge2 hm_le' Λ' hΛ'_pos X₁ X₂
          p₀ (by dsimp [p₀]; omega) gp (fun r hr => by have := hgp_vars r hr; dsimp [p₀]; omega)
          hgp_wt step11.2.2.2 ι rfl ιInv rfl Λ'' rfl restrict0 rfl σ rfl X'₁ rfl X'₂ rfl
          hbracket_foldr I' hPoly' Z' hI'_card hqPenult' hqLast' hhPoly'_id hhPoly'_props
          hM'_sub hX'_tan hZ'_mod hZ'_tan hZ'_unit
      exact step13

private theorem graphMap_contDiff {N : ℕ} (I : Finset (Fin N))
    (hPoly : Fin N → MvPolynomial (Fin N) ℝ) :
    let DomI : Type := Subtype (fun q : Fin N => q ∈ I)
    let toVec : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
    let coordsI : EuclideanSpace ℝ DomI → (DomI → ℝ) := WithLp.equiv 2 (DomI → ℝ)
    let embedI : EuclideanSpace ℝ DomI → (Fin N → ℝ) :=
      fun xI q => if hq : q ∈ I then coordsI xI ⟨q, hq⟩ else 0
    let hMap : EuclideanSpace ℝ DomI → EuclideanSpace ℝ (Fin N) :=
      fun xI => toVec (fun q => MvPolynomial.eval (embedI xI) (hPoly q))
    ContDiff ℝ ∞ hMap := by
  classical
  intro DomI toVec coordsI embedI hMap
  let embedCLM : EuclideanSpace ℝ DomI →L[ℝ] (Fin N → ℝ) :=
    { toFun := embedI
      map_add' := fun a b => by
        funext r
        by_cases hr : r ∈ I
        · simp [embedI, hr, coordsI, PiLp.add_apply]
        · simp [embedI, hr]
      map_smul' := fun c a => by
        funext r
        by_cases hr : r ∈ I
        · simp [embedI, hr, coordsI, PiLp.smul_apply]
        · simp [embedI, hr]
      cont := continuous_pi fun r => by
        by_cases hr : r ∈ I
        · have hproj : (fun x : EuclideanSpace ℝ DomI => embedI x r) =
              (EuclideanSpace.proj ⟨r, hr⟩ : EuclideanSpace ℝ DomI →L[ℝ] ℝ) := by
            funext x; simp [embedI, hr, coordsI]
          rw [hproj]
          exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨r, hr⟩ : DomI)).continuous
        · simp [embedI, hr, continuous_const] }
  refine (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun q => ?_)
  exact (contDiff_mvPolyEval_fin (hPoly q)).comp embedCLM.contDiff

private theorem isEmbeddedSubmanifoldCodimCr_image {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {k : ℕ} {M : Set E₁} (L : E₁ ≃L[ℝ] E₂)
    (hM : Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ k M) :
    Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ k (L '' M) := by
  intro z hz
  obtain ⟨z₁, hz₁, rfl⟩ := hz
  obtain ⟨W, ρ, hW, hz₁W, hρ, hlin, hMW⟩ := hM z₁ hz₁
  refine ⟨L.symm ⁻¹' W, fun i w => ρ i (L.symm w), hW.preimage L.symm.continuous,
    by simpa using hz₁W, fun i => (hρ i).comp L.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _),
    fun w hw => ?_, ?_⟩
  · have hfd : ∀ i : Fin k, fderiv ℝ (fun y => ρ i (L.symm y)) w =
        (fderiv ℝ (ρ i) (L.symm w)).comp L.symm.toContinuousLinearMap := by
      intro i
      have hdiff : DifferentiableAt ℝ (ρ i) (L.symm w) :=
        ((hρ i).contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)
      exact (hdiff.hasFDerivAt.comp w L.symm.hasFDerivAt).fderiv
    have hlin_w := hlin (L.symm w) hw
    rw [Fintype.linearIndependent_iff] at hlin_w ⊢
    intro c hc i
    apply hlin_w c _ i
    ext v
    have hv := congrArg (fun φ : E₂ →L[ℝ] ℝ => φ (L v)) hc
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      zero_apply] at hv ⊢
    convert hv using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hfd j]
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨⟨x, hxM, rfl⟩, hw⟩
      have hx' : x ∈ M ∩ W := ⟨hxM, by simpa using hw⟩
      rw [hMW] at hx'
      exact ⟨hw, by simpa using hx'.2⟩
    · rintro ⟨hw, hρ0⟩
      have hl : L.symm w ∈ {y ∈ W | ∀ i : Fin k, ρ i y = 0} := ⟨hw, hρ0⟩
      rw [← hMW] at hl
      exact ⟨⟨L.symm w, hl.1, by simp⟩, hw⟩

private theorem mem_vanishingTangentCr_image_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M : Set E₁} (L : E₁ ≃L[ℝ] E₂) (z : E₁) (v : E₁) :
    L v ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ (L '' M) (L z) ↔
      v ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M z := by
  constructor
  · intro hv ψ ⟨W, hW, hzW, hψ, hψ0⟩
    have hφ_mem : (fun y => ψ (L.symm y)) ∈
        Catlin.Standard.Calculus.localVanishingFnsCr ∞ (L '' M) (L z) := by
      refine ⟨L.symm ⁻¹' W, hW.preimage L.symm.continuous, by simpa using hzW,
        hψ.comp L.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _), ?_⟩
      rintro w ⟨⟨x, hxM, rfl⟩, hw⟩
      simpa using hψ0 x ⟨hxM, by simpa using hw⟩
    have hfd0 := hv (fun y => ψ (L.symm y)) hφ_mem
    have hdiff_ψ : DifferentiableAt ℝ ψ z :=
      (hψ.contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp)
    have hdiff_φ : DifferentiableAt ℝ (fun y => ψ (L.symm y)) (L z) := by
      have h1 : DifferentiableAt ℝ ψ (L.symm (L z)) := by simpa using hdiff_ψ
      exact h1.comp (L z) L.symm.differentiableAt
    have hcomp : (fun y => ψ (L.symm y)) ∘ L = ψ := by
      ext x; simp
    have hchain := hdiff_φ.hasFDerivAt.comp z L.hasFDerivAt
    rw [hcomp] at hchain
    rw [hchain.fderiv]
    simpa using hfd0
  · intro hv φ ⟨W₂, hW₂, hzW₂, hφ, hφ0⟩
    have hψ_mem : (fun x => φ (L x)) ∈
        Catlin.Standard.Calculus.localVanishingFnsCr ∞ M z := by
      refine ⟨L ⁻¹' W₂, hW₂.preimage L.continuous, by simpa using hzW₂,
        hφ.comp L.contDiff.contDiffOn (Set.mapsTo_preimage _ _), ?_⟩
      intro x ⟨hxM, hxW⟩
      exact hφ0 (L x) ⟨⟨x, hxM, rfl⟩, hxW⟩
    have hfd0 := hv (fun x => φ (L x)) hψ_mem
    have hdiff_φ : DifferentiableAt ℝ φ (L z) :=
      (hφ.contDiffAt (hW₂.mem_nhds hzW₂)).differentiableAt (by simp)
    have hchain := (hdiff_φ.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    change fderiv ℝ φ (L z) (L v) = 0
    have hchain' : fderiv ℝ (fun x => φ (L x)) z = (fderiv ℝ φ (L z)).comp L.toContinuousLinearMap :=
      hchain
    rw [← hfd0, hchain']
    rfl

private theorem polyBracketFin_toFinVF {N : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (e : Fin N ≃ Q) (X Y : Q → MvPolynomial Q ℝ) (i : Fin N) :
    polyBracketFin (fun j => MvPolynomial.rename e.symm (X (e j)))
        (fun j => MvPolynomial.rename e.symm (Y (e j))) i =
      MvPolynomial.rename e.symm
        (∑ r : Q, (X r * MvPolynomial.pderiv r (Y (e i)) -
          Y r * MvPolynomial.pderiv r (X (e i)))) := by
  simp only [polyBracketFin]
  have hderiv : ∀ (j : Fin N) (P : MvPolynomial Q ℝ),
      MvPolynomial.pderiv j (MvPolynomial.rename e.symm P) =
        MvPolynomial.rename e.symm (MvPolynomial.pderiv (e j) P) := by
    intro j P
    have h1 := MvPolynomial.pderiv_rename (R := ℝ) e.symm.injective (e j) P
    simpa using h1
  simp_rw [hderiv, ← map_mul, ← map_sub, ← map_sum]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl


end Helpers

/-- [c84:lem:7.1] Homogeneous orbit manifold (Catlin 1984, Lemma 7.1, pp. 558–560): for `N ≥ 2`, a
finite linearly ordered coordinate set `Q = {q_1 < ⋯ < q_N}` with `0 < Λ'_{q_1} ≤ ⋯ ≤ Λ'_{q_N}` and
`Λ'_{q_{N-1}} = Λ'_{q_N}`, and real polynomial vector fields `X_{q_{N-1}}, X_{q_N}` with unit
leading components along `∂_{x_{q_{N-1}}}, ∂_{x_{q_N}}` and lower components in
`ℋ(1/Λ'_i - 1/Λ'_{q_N}; Λ')`, the bracket span at `0` has dimension `m ≥ 2` and there exist
`I ⊂ Q` of size `m` containing `q_{N-1}, q_N`, a weighted-homogeneous polynomial graph map
`h : ℝ^I → ℝ^Q` parameterizing an embedded submanifold `M = h(ℝ^I)`, and bracket-module polynomial
vector fields `Z_i` (`i ∈ I`) dual to `dx_{i'}` on `M` pushing forward `∂/∂x_i` and spanning
`T_z M` via iterated brackets at every `z ∈ M`. -/
theorem lem71 {N : ℕ} (hN : 2 ≤ N)
    {Q : Type} [Fintype Q] [LinearOrder Q] (hcard : Fintype.card Q = N)
    {Λ' : Q → ℝ} (hΛ'_pos : ∀ q : Q, 0 < Λ' q) (hΛ'_mono : Monotone Λ')
    (hΛ'_top :
      Λ' (((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 2, by omega⟩).1) =
        Λ' (((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 1, by omega⟩).1))
    (X₁ X₂ : Q → MvPolynomial Q ℝ)
    (hX₁_penult : X₁ (((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 2, by omega⟩).1) = 1)
    (hX₁_last : X₁ (((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 1, by omega⟩).1) = 0)
    (hX₂_penult : X₂ (((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 2, by omega⟩).1) = 0)
    (hX₂_last : X₂ (((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 1, by omega⟩).1) = 1)
    (hX₁_wt : ∀ q : Q,
      q < ((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 2, by omega⟩).1 →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) (X₁ q)
        (1 / Λ' q -
          1 / Λ' (((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 1, by omega⟩).1)))
    (hX₂_wt : ∀ q : Q,
      q < ((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 2, by omega⟩).1 →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ' r) (X₂ q)
        (1 / Λ' q -
          1 / Λ' (((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 1, by omega⟩).1))) :
    let qPenult : Q := ((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 2, by omega⟩).1
    let qLast : Q := ((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 1, by omega⟩).1
    let recip' : Q → ℝ := fun q => 1 / Λ' q
    let toVec : (Q → ℝ) → EuclideanSpace ℝ Q := (WithLp.equiv 2 (Q → ℝ)).symm
    let coords : EuclideanSpace ℝ Q → (Q → ℝ) := WithLp.equiv 2 (Q → ℝ)
    let evalVF : (Q → MvPolynomial Q ℝ) → EuclideanSpace ℝ Q → EuclideanSpace ℝ Q :=
      fun X x => toVec (fun q => MvPolynomial.eval (coords x) (X q))
    let polyBracket :
        (Q → MvPolynomial Q ℝ) → (Q → MvPolynomial Q ℝ) → (Q → MvPolynomial Q ℝ) :=
      fun X Y q =>
        ∑ r : Q, (X r * MvPolynomial.pderiv r (Y q) - Y r * MvPolynomial.pderiv r (X q))
    let iterBrackets : Set (Q → MvPolynomial Q ℝ) :=
      {B | ∃ (Xs : _root_.List (Q → MvPolynomial Q ℝ)) (Y : Q → MvPolynomial Q ℝ),
        (∀ X ∈ Xs, X = X₁ ∨ X = X₂) ∧ (Y = X₁ ∨ Y = X₂) ∧ B = Xs.foldr polyBracket Y}
    let bracketSpanAt : EuclideanSpace ℝ Q → Submodule ℝ (EuclideanSpace ℝ Q) :=
      fun x => Submodule.span ℝ {v | ∃ B ∈ iterBrackets, v = evalVF B x}
    let m : ℕ := Module.finrank ℝ (bracketSpanAt 0)
    2 ≤ m ∧
    ∃ (I : Finset Q) (hPoly : Q → MvPolynomial Q ℝ) (Z : Q → Q → MvPolynomial Q ℝ),
      I.card = m ∧
      qPenult ∈ I ∧
      qLast ∈ I ∧
      (∀ i ∈ I, hPoly i = MvPolynomial.X i) ∧
      (∀ q : Q, MvPolynomial.vars (hPoly q) ⊆ I ∧
        MvPolynomial.IsWeightedHomogeneous recip' (hPoly q) (recip' q)) ∧
      (let DomI : Type := Subtype (fun q : Q => q ∈ I)
        let toVecI : (DomI → ℝ) → EuclideanSpace ℝ DomI := (WithLp.equiv 2 (DomI → ℝ)).symm
        let coordsI : EuclideanSpace ℝ DomI → (DomI → ℝ) := WithLp.equiv 2 (DomI → ℝ)
        let embedI : EuclideanSpace ℝ DomI → (Q → ℝ) :=
          fun xI q => if hq : q ∈ I then coordsI xI ⟨q, hq⟩ else 0
        let hMap : EuclideanSpace ℝ DomI → EuclideanSpace ℝ Q :=
          fun xI => toVec (fun q => MvPolynomial.eval (embedI xI) (hPoly q))
        let M : Set (EuclideanSpace ℝ Q) := Set.range hMap
        M = {x : EuclideanSpace ℝ Q |
          ∀ q : Q, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)} ∧
        Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m) M ∧
        (∀ x ∈ M,
          evalVF X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x ∧
          evalVF X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
        (∀ i ∈ I, ∃ (k : ℕ) (f : Fin k → MvPolynomial Q ℝ)
            (B : Fin k → Q → MvPolynomial Q ℝ),
          (∀ j : Fin k, B j ∈ iterBrackets) ∧
          ∀ q : Q, Z i q = ∑ j : Fin k, f j * B j q) ∧
        (∀ i ∈ I, ∀ x ∈ M,
          evalVF (Z i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x) ∧
        (∀ i ∈ I, ∀ i' ∈ I, ∀ x ∈ M,
          MvPolynomial.eval (coords x) (Z i i') = if i = i' then 1 else 0) ∧
        (∀ (i : DomI) (xI : EuclideanSpace ℝ DomI),
          evalVF (Z i.1) (hMap xI) =
            fderiv ℝ hMap xI (toVecI (fun j : DomI => if j = i then 1 else 0))) ∧
        (∀ z ∈ M,
          Catlin.Standard.Calculus.vanishingTangentCr ∞ M z = bracketSpanAt z)) := by
  classical
  let qPenult : Q := ((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 2, by omega⟩).1
  let qLast : Q := ((Finset.univ : Finset Q).orderIsoOfFin hcard ⟨N - 1, by omega⟩).1
  let recip' : Q → ℝ := fun q => 1 / Λ' q
  let toVec : (Q → ℝ) → EuclideanSpace ℝ Q := (WithLp.equiv 2 (Q → ℝ)).symm
  let coords : EuclideanSpace ℝ Q → (Q → ℝ) := WithLp.equiv 2 (Q → ℝ)
  let evalVF : (Q → MvPolynomial Q ℝ) → EuclideanSpace ℝ Q → EuclideanSpace ℝ Q :=
    fun X x => toVec (fun q => MvPolynomial.eval (coords x) (X q))
  let polyBracket :
      (Q → MvPolynomial Q ℝ) → (Q → MvPolynomial Q ℝ) → (Q → MvPolynomial Q ℝ) :=
    fun X Y q =>
      ∑ r : Q, (X r * MvPolynomial.pderiv r (Y q) - Y r * MvPolynomial.pderiv r (X q))
  let iterBrackets : Set (Q → MvPolynomial Q ℝ) :=
    {B | ∃ (Xs : _root_.List (Q → MvPolynomial Q ℝ)) (Y : Q → MvPolynomial Q ℝ),
      (∀ X ∈ Xs, X = X₁ ∨ X = X₂) ∧ (Y = X₁ ∨ Y = X₂) ∧ B = Xs.foldr polyBracket Y}
  let bracketSpanAt : EuclideanSpace ℝ Q → Submodule ℝ (EuclideanSpace ℝ Q) :=
    fun x => Submodule.span ℝ {v | ∃ B ∈ iterBrackets, v = evalVF B x}
  let m : ℕ := Module.finrank ℝ (bracketSpanAt 0)
  let iso : Fin N ≃o ↥(Finset.univ : Finset Q) := (Finset.univ : Finset Q).orderIsoOfFin hcard
  let e : Fin N ≃o Q :=
    { toFun := fun i => (iso i).1
      invFun := fun q => iso.symm ⟨q, Finset.mem_univ q⟩
      left_inv := fun i => by simp
      right_inv := fun q => by simp
      map_rel_iff' := fun {a b} => by simp [iso.map_rel_iff] }
  have he_penult : e ⟨N - 2, by omega⟩ = qPenult := rfl
  have he_last : e ⟨N - 1, by omega⟩ = qLast := rfl
  let Λ'_fin : Fin N → ℝ := fun i => Λ' (e i)
  have hΛ'_fin_pos : ∀ i : Fin N, 0 < Λ'_fin i := fun i => hΛ'_pos (e i)
  have hΛ'_fin_mono : Monotone Λ'_fin := hΛ'_mono.comp e.monotone
  have hΛ'_fin_top : ∀ hN' : 2 ≤ N, Λ'_fin ⟨N - 2, by omega⟩ = Λ'_fin ⟨N - 1, by omega⟩ :=
    fun _ => hΛ'_top
  let toFinVF : (Q → MvPolynomial Q ℝ) → (Fin N → MvPolynomial (Fin N) ℝ) :=
    fun X i => MvPolynomial.rename e.symm (X (e i))
  let toQVF : (Fin N → MvPolynomial (Fin N) ℝ) → (Q → MvPolynomial Q ℝ) :=
    fun Y q => MvPolynomial.rename e (Y (e.symm q))
  have htoQ_toFin : ∀ X : Q → MvPolynomial Q ℝ, toQVF (toFinVF X) = X := by
    intro X; funext q
    dsimp [toQVF, toFinVF]
    rw [MvPolynomial.rename_rename]
    have hcomp : (e : Fin N → Q) ∘ e.symm = id := funext fun r => e.apply_symm_apply r
    rw [hcomp, MvPolynomial.rename_id]
    simp
  have htoFin_toQ : ∀ Y : Fin N → MvPolynomial (Fin N) ℝ, toFinVF (toQVF Y) = Y := by
    intro Y; funext i
    dsimp [toFinVF, toQVF]
    rw [MvPolynomial.rename_rename]
    have hcomp : (e.symm : Q → Fin N) ∘ e = id := funext fun j => e.symm_apply_apply j
    rw [hcomp, MvPolynomial.rename_id]
    simp
  let X₁_fin : Fin N → MvPolynomial (Fin N) ℝ := toFinVF X₁
  let X₂_fin : Fin N → MvPolynomial (Fin N) ℝ := toFinVF X₂
  have hX₁_fin_p : ∀ hN' : 2 ≤ N, X₁_fin ⟨N - 2, by omega⟩ = 1 := fun _ => by
    dsimp [X₁_fin, toFinVF]; rw [he_penult, hX₁_penult, map_one]
  have hX₁_fin_l : ∀ hN' : 2 ≤ N, X₁_fin ⟨N - 1, by omega⟩ = 0 := fun _ => by
    dsimp [X₁_fin, toFinVF]; rw [he_last, hX₁_last, map_zero]
  have hX₂_fin_p : ∀ hN' : 2 ≤ N, X₂_fin ⟨N - 2, by omega⟩ = 0 := fun _ => by
    dsimp [X₂_fin, toFinVF]; rw [he_penult, hX₂_penult, map_zero]
  have hX₂_fin_l : ∀ hN' : 2 ≤ N, X₂_fin ⟨N - 1, by omega⟩ = 1 := fun _ => by
    dsimp [X₂_fin, toFinVF]; rw [he_last, hX₂_last, map_one]
  have hX₁_fin_wt : ∀ hN' : 2 ≤ N, ∀ i : Fin N, i < ⟨N - 2, by omega⟩ →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ'_fin r) (X₁_fin i)
        (1 / Λ'_fin i - 1 / Λ'_fin ⟨N - 1, by omega⟩) := by
    intro _ i hi
    have hlt : e i < qPenult := e.lt_iff_lt.mpr hi
    have hwh := wh_rename (w₁ := fun r => 1 / Λ' r) (w₂ := fun r => 1 / Λ'_fin r)
      (e := e.symm) (fun r => by simp [Λ'_fin]) (hX₁_wt (e i) hlt)
    simpa [X₁_fin, toFinVF, Λ'_fin, he_last] using hwh
  have hX₂_fin_wt : ∀ hN' : 2 ≤ N, ∀ i : Fin N, i < ⟨N - 2, by omega⟩ →
      MvPolynomial.IsWeightedHomogeneous (fun r => 1 / Λ'_fin r) (X₂_fin i)
        (1 / Λ'_fin i - 1 / Λ'_fin ⟨N - 1, by omega⟩) := by
    intro _ i hi
    have hlt : e i < qPenult := e.lt_iff_lt.mpr hi
    have hwh := wh_rename (w₁ := fun r => 1 / Λ' r) (w₂ := fun r => 1 / Λ'_fin r)
      (e := e.symm) (fun r => by simp [Λ'_fin]) (hX₂_wt (e i) hlt)
    simpa [X₂_fin, toFinVF, Λ'_fin, he_last] using hwh
  have hfin_res := lem71_fin N hN Λ'_fin hΛ'_fin_pos hΛ'_fin_mono hΛ'_fin_top
    X₁_fin X₂_fin hX₁_fin_p hX₁_fin_l hX₂_fin_p hX₂_fin_l hX₁_fin_wt hX₂_fin_wt hN
  dsimp only at hfin_res
  let L : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ Q :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.toEquiv
  have hL_coord : ∀ (u : EuclideanSpace ℝ (Fin N)) (q : Q),
      coords (L u) q = (WithLp.equiv 2 (Fin N → ℝ)) u (e.symm q) := by
    intro u q
    simp [L, coords, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hL_symm_coord : ∀ (y : EuclideanSpace ℝ Q) (i : Fin N),
      (WithLp.equiv 2 (Fin N → ℝ) (L.symm y)) i = coords y (e i) := by
    intro y i
    simp [L, coords, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have heval_toQVF : ∀ (Y : Fin N → MvPolynomial (Fin N) ℝ) (y : EuclideanSpace ℝ Q),
      evalVF (toQVF Y) y = L (evalVFFin Y (L.symm y)) := by
    intro Y y
    apply (WithLp.equiv 2 (Q → ℝ)).injective
    funext q
    change MvPolynomial.eval (coords y) (MvPolynomial.rename e (Y (e.symm q))) =
      coords (L (evalVFFin Y (L.symm y))) q
    rw [MvPolynomial.eval_rename, hL_coord]
    have hcomp : coords y ∘ (e : Fin N → Q) = WithLp.equiv 2 (Fin N → ℝ) (L.symm y) :=
      funext fun j => (hL_symm_coord y j).symm
    rw [hcomp]
    rfl
  have hbracket_foldr : ∀ (Xs : _root_.List (Q → MvPolynomial Q ℝ)) (Y : Q → MvPolynomial Q ℝ),
      (Xs.map toFinVF).foldr polyBracketFin (toFinVF Y) = toFinVF (Xs.foldr polyBracket Y) := by
    intro Xs Y
    induction Xs with
    | nil => rfl
    | cons X tl ih =>
        simp only [List.map_cons, List.foldr_cons, ih]
        funext i
        exact polyBracketFin_toFinVF e.toEquiv X (tl.foldr polyBracket Y) i
  have hiter_iff : ∀ B_fin : Fin N → MvPolynomial (Fin N) ℝ,
      B_fin ∈ iterBracketsFin X₁_fin X₂_fin ↔ toQVF B_fin ∈ iterBrackets := by
    intro B_fin
    constructor
    · rintro ⟨Xs_fin, Y_fin, hXs_fin, hY_fin, rfl⟩
      have hlift : ∀ Ls : _root_.List (Fin N → MvPolynomial (Fin N) ℝ),
          (∀ X ∈ Ls, X = X₁_fin ∨ X = X₂_fin) →
          ∃ Xs : _root_.List (Q → MvPolynomial Q ℝ),
            (∀ X ∈ Xs, X = X₁ ∨ X = X₂) ∧ Ls = Xs.map toFinVF := by
        intro Ls hLs
        induction Ls with
        | nil => exact ⟨[], fun _ h => False.elim (by simp at h), rfl⟩
        | cons X hd ih =>
            obtain ⟨Xs, hXs, hEq⟩ := ih (fun Z hZ => hLs Z (by simp [hZ]))
            rcases hLs X (by simp) with rfl | rfl
            · refine ⟨X₁ :: Xs, fun Z hZ => ?_, ?_⟩
              · rcases List.mem_cons.mp hZ with rfl | hm
                · exact Or.inl rfl
                · exact hXs Z hm
              · simp [hEq, X₁_fin]
            · refine ⟨X₂ :: Xs, fun Z hZ => ?_, ?_⟩
              · rcases List.mem_cons.mp hZ with rfl | hm
                · exact Or.inr rfl
                · exact hXs Z hm
              · simp [hEq, X₂_fin]
      obtain ⟨Xs, hXs, rfl⟩ := hlift Xs_fin hXs_fin
      have hY : ∃ Y : Q → MvPolynomial Q ℝ, (Y = X₁ ∨ Y = X₂) ∧ Y_fin = toFinVF Y := by
        rcases hY_fin with rfl | rfl
        · exact ⟨X₁, Or.inl rfl, rfl⟩
        · exact ⟨X₂, Or.inr rfl, rfl⟩
      obtain ⟨Y, hY_mem, rfl⟩ := hY
      rw [hbracket_foldr, htoQ_toFin]
      exact ⟨Xs, Y, hXs, hY_mem, rfl⟩
    · rintro ⟨Xs, Y, hXs, hY, hB_eq⟩
      have hB_fin : B_fin = toFinVF (Xs.foldr polyBracket Y) := by
        rw [← hB_eq, htoFin_toQ]
      rw [hB_fin, ← hbracket_foldr]
      refine ⟨Xs.map toFinVF, toFinVF Y, fun X hX => ?_, ?_, rfl⟩
      · rcases List.mem_map.mp hX with ⟨X₀, hX₀, rfl⟩
        rcases hXs X₀ hX₀ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hY with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hspan_map : ∀ z : EuclideanSpace ℝ Q,
      bracketSpanAt z = Submodule.map L.toLinearMap (bracketSpanAtFin X₁_fin X₂_fin (L.symm z)) := by
    intro z
    dsimp only [bracketSpanAt]
    rw [bracketSpanAtFin, Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨evalVFFin (toFinVF B) (L.symm z), ⟨toFinVF B, ?_, rfl⟩, ?_⟩
      · rw [hiter_iff, htoQ_toFin]; exact hB
      · change L (evalVFFin (toFinVF B) (L.symm z)) = evalVF B z
        rw [← heval_toQVF, htoQ_toFin]
    · rintro ⟨u, ⟨B_fin, hB_fin, rfl⟩, rfl⟩
      refine ⟨toQVF B_fin, (hiter_iff B_fin).mp hB_fin, ?_⟩
      exact (heval_toQVF B_fin z).symm
  have hm_eq : Module.finrank ℝ (bracketSpanAtFin X₁_fin X₂_fin 0) = m := by
    dsimp [m]
    have hz := hspan_map 0
    simp only [map_zero] at hz
    rw [hz]
    exact (LinearEquiv.finrank_map_eq L.toLinearEquiv (bracketSpanAtFin X₁_fin X₂_fin 0)).symm
  rcases hfin_res with ⟨hm_fin_ge2, I_fin, hPoly_fin, Z_fin, hI_fin_card, hqPenult_fin, hqLast_fin,
    hhPoly_fin_id, hhPoly_fin_props, hM_fin_range, hM_fin_sub, hX_fin_tan, hZ_fin_mod,
    hZ_fin_tan, hZ_fin_unit, hZ_fin_fderiv, hspan_fin_eq⟩
  have hm_ge2 : 2 ≤ m := by rw [← hm_eq]; exact hm_fin_ge2
  refine ⟨hm_ge2, ?_⟩
  let I : Finset Q := I_fin.image e
  let hPoly : Q → MvPolynomial Q ℝ := fun q => MvPolynomial.rename e (hPoly_fin (e.symm q))
  let Z : Q → Q → MvPolynomial Q ℝ := fun q₁ q₂ => MvPolynomial.rename e (Z_fin (e.symm q₁) (e.symm q₂))
  have hI_card : I.card = m := by
    rw [Finset.card_image_of_injective _ e.injective, hI_fin_card, hm_eq]
  have hqPenult_I : qPenult ∈ I := by
    rw [← he_penult]; exact Finset.mem_image_of_mem e hqPenult_fin
  have hqLast_I : qLast ∈ I := by
    rw [← he_last]; exact Finset.mem_image_of_mem e hqLast_fin
  have hhPoly_id : ∀ i ∈ I, hPoly i = MvPolynomial.X i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    simp only [hPoly, e.symm_apply_apply, hhPoly_fin_id j hj, MvPolynomial.rename_X]
  have hhPoly_props : ∀ q : Q, MvPolynomial.vars (hPoly q) ⊆ I ∧
      MvPolynomial.IsWeightedHomogeneous recip' (hPoly q) (recip' q) := by
    intro q
    refine ⟨?_, ?_⟩
    · exact (MvPolynomial.vars_rename e _).trans (Finset.image_subset_image (hhPoly_fin_props (e.symm q)).1)
    · have hwh := wh_rename (w₁ := fun r => 1 / Λ'_fin r) (w₂ := recip') (e := e)
        (fun r => by simp [recip', Λ'_fin]) (hhPoly_fin_props (e.symm q)).2
      simpa [hPoly, recip', Λ'_fin] using hwh
  refine ⟨I, hPoly, Z, hI_card, hqPenult_I, hqLast_I, hhPoly_id, hhPoly_props, ?_⟩
  intro DomI toVecI coordsI embedI hMap M
  let DomI_fin : Type := Subtype (fun j : Fin N => j ∈ I_fin)
  let toVecI_fin : (DomI_fin → ℝ) → EuclideanSpace ℝ DomI_fin := (WithLp.equiv 2 (DomI_fin → ℝ)).symm
  let coordsI_fin : EuclideanSpace ℝ DomI_fin → (DomI_fin → ℝ) := WithLp.equiv 2 (DomI_fin → ℝ)
  let embedI_fin : EuclideanSpace ℝ DomI_fin → (Fin N → ℝ) :=
    fun xI j => if hj : j ∈ I_fin then coordsI_fin xI ⟨j, hj⟩ else 0
  let hMap_fin : EuclideanSpace ℝ DomI_fin → EuclideanSpace ℝ (Fin N) :=
    fun xI => (WithLp.equiv 2 (Fin N → ℝ)).symm (fun j => MvPolynomial.eval (embedI_fin xI) (hPoly_fin j))
  let M_fin : Set (EuclideanSpace ℝ (Fin N)) := Set.range hMap_fin
  have hmem_I_iff : ∀ j : Fin N, e j ∈ I ↔ j ∈ I_fin := fun j => by
    simp [I, e.injective.mem_finset_image]
  let eDom : DomI_fin ≃ DomI :=
    { toFun := fun j => ⟨e j.1, Finset.mem_image_of_mem e j.2⟩
      invFun := fun q => ⟨e.symm q.1, (hmem_I_iff (e.symm q.1)).mp (by simp [q.2])⟩
      left_inv := fun j => Subtype.ext (e.symm_apply_apply j.1)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply q.1) }
  let LDom : EuclideanSpace ℝ DomI_fin ≃ₗᵢ[ℝ] EuclideanSpace ℝ DomI :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eDom
  have hhMap_eq : ∀ xI : EuclideanSpace ℝ DomI, hMap xI = L (hMap_fin (LDom.symm xI)) := by
    intro xI
    apply (WithLp.equiv 2 (Q → ℝ)).injective
    funext q
    change MvPolynomial.eval (embedI xI) (MvPolynomial.rename e (hPoly_fin (e.symm q))) =
      coords (L (hMap_fin (LDom.symm xI))) q
    rw [MvPolynomial.eval_rename, hL_coord]
    change MvPolynomial.eval (embedI xI ∘ e) (hPoly_fin (e.symm q)) =
      MvPolynomial.eval (embedI_fin (LDom.symm xI)) (hPoly_fin (e.symm q))
    refine congrArg (fun f => MvPolynomial.eval f (hPoly_fin (e.symm q))) (funext fun j => ?_)
    change embedI xI (e j) = embedI_fin (LDom.symm xI) j
    by_cases hj : j ∈ I_fin
    · have hej : e j ∈ I := (hmem_I_iff j).mpr hj
      simp [embedI, embedI_fin, hj, hej, LDom, coordsI, coordsI_fin, eDom]
    · have hej : e j ∉ I := fun h => hj ((hmem_I_iff j).mp h)
      simp [embedI, embedI_fin, hj, hej]
  have hM_eq_image : M = L '' M_fin := by
    ext x
    simp only [M, M_fin, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨xI, rfl⟩
      exact ⟨hMap_fin (LDom.symm xI), ⟨LDom.symm xI, rfl⟩, (hhMap_eq xI).symm⟩
    · rintro ⟨y, ⟨yI, rfl⟩, rfl⟩
      refine ⟨LDom yI, ?_⟩
      rw [hhMap_eq, LDom.symm_apply_apply]
  have hM_range : M = {x : EuclideanSpace ℝ Q |
      ∀ q : Q, q ∉ I → coords x q = MvPolynomial.eval (coords x) (hPoly q)} := by
    ext x
    rw [hM_eq_image]
    have himg : x ∈ L '' M_fin ↔ L.symm x ∈ M_fin := by
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro h; exact ⟨L.symm x, h, L.apply_symm_apply x⟩
    have hM_fin_eq : M_fin = {y : EuclideanSpace ℝ (Fin N) |
        ∀ j : Fin N, j ∉ I_fin → (WithLp.equiv 2 (Fin N → ℝ)) y j =
          MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) y) (hPoly_fin j)} := hM_fin_range
    rw [himg, hM_fin_eq]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx q hq
      have hnot : e.symm q ∉ I_fin := fun h => hq (by
        have hm := (hmem_I_iff (e.symm q)).mpr h
        simpa using hm)
      have h1 := hx (e.symm q) hnot
      change (WithLp.equiv 2 (Fin N → ℝ) (L.symm x)) (e.symm q) =
        MvPolynomial.eval (WithLp.equiv 2 (Fin N → ℝ) (L.symm x)) (hPoly_fin (e.symm q)) at h1
      change coords x q = MvPolynomial.eval (coords x) (MvPolynomial.rename e (hPoly_fin (e.symm q)))
      rw [MvPolynomial.eval_rename]
      have hcoords : coords x ∘ e = WithLp.equiv 2 (Fin N → ℝ) (L.symm x) := by
        funext j; exact (hL_symm_coord x j).symm
      rw [hcoords, ← h1, hL_symm_coord x (e.symm q), e.apply_symm_apply]
    · intro hx j hj
      have hnot : e j ∉ I := fun h => hj ((hmem_I_iff j).mp h)
      have h1 := hx (e j) hnot
      change coords x (e j) = MvPolynomial.eval (coords x) (MvPolynomial.rename e (hPoly_fin (e.symm (e j)))) at h1
      rw [e.symm_apply_apply, MvPolynomial.eval_rename] at h1
      have hcoords : coords x ∘ e = WithLp.equiv 2 (Fin N → ℝ) (L.symm x) := by
        funext r; exact (hL_symm_coord x r).symm
      rw [hL_symm_coord x j, ← hcoords]
      exact h1
  have hM_sub : Catlin.Standard.Calculus.IsEmbeddedSubmanifoldCodimCr ∞ (N - m) M := by
    rw [hM_eq_image, ← hm_eq]
    exact isEmbeddedSubmanifoldCodimCr_image L.toContinuousLinearEquiv hM_fin_sub
  have hX_tan : ∀ x ∈ M,
      evalVF X₁ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x ∧
      evalVF X₂ x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x := by
    intro x hx
    rw [hM_eq_image] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    have h1 : evalVF X₁ (L y) = L (evalVFFin X₁_fin y) := by
      have h := heval_toQVF X₁_fin (L y)
      simpa [X₁_fin, htoQ_toFin, L.symm_apply_apply] using h
    have h2 : evalVF X₂ (L y) = L (evalVFFin X₂_fin y) := by
      have h := heval_toQVF X₂_fin (L y)
      simpa [X₂_fin, htoQ_toFin, L.symm_apply_apply] using h
    rw [h1, h2]
    exact ⟨(mem_vanishingTangentCr_image_iff L.toContinuousLinearEquiv y _).mpr (hX_fin_tan y hy).1,
      (mem_vanishingTangentCr_image_iff L.toContinuousLinearEquiv y _).mpr (hX_fin_tan y hy).2⟩
  have hZ_mod : ∀ i ∈ I, ∃ (k : ℕ) (f : Fin k → MvPolynomial Q ℝ)
      (B : Fin k → Q → MvPolynomial Q ℝ),
      (∀ j : Fin k, B j ∈ iterBrackets) ∧ ∀ q : Q, Z i q = ∑ j : Fin k, f j * B j q := by
    intro i hi
    have hi_fin : e.symm i ∈ I_fin := by
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      simpa using hj
    obtain ⟨k, f_fin, B_fin, hB_fin, hZ_eq⟩ := hZ_fin_mod (e.symm i) hi_fin
    refine ⟨k, fun j => MvPolynomial.rename e (f_fin j), fun j => toQVF (B_fin j),
      fun j => (hiter_iff (B_fin j)).mp (hB_fin j), fun q => ?_⟩
    dsimp [Z, toQVF]
    rw [hZ_eq (e.symm q), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
  have hZ_tan : ∀ i ∈ I, ∀ x ∈ M,
      evalVF (Z i) x ∈ Catlin.Standard.Calculus.vanishingTangentCr ∞ M x := by
    intro i hi x hx
    have hi_fin : e.symm i ∈ I_fin := by
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      simpa using hj
    rw [hM_eq_image] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    have hZ_eq : evalVF (Z i) (L y) = L (evalVFFin (Z_fin (e.symm i)) y) := by
      have h := heval_toQVF (Z_fin (e.symm i)) (L y)
      simpa [Z, toQVF, L.symm_apply_apply] using h
    rw [hZ_eq]
    exact (mem_vanishingTangentCr_image_iff L.toContinuousLinearEquiv y _).mpr
      (hZ_fin_tan (e.symm i) hi_fin y hy)
  have hZ_unit : ∀ i ∈ I, ∀ i' ∈ I, ∀ x ∈ M,
      MvPolynomial.eval (coords x) (Z i i') = if i = i' then 1 else 0 := by
    intro i hi i' hi' x hx
    have hi_fin : e.symm i ∈ I_fin := by
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩; simpa using hj
    have hi'_fin : e.symm i' ∈ I_fin := by
      rcases Finset.mem_image.mp hi' with ⟨j, hj, rfl⟩; simpa using hj
    rw [hM_eq_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    change MvPolynomial.eval (coords (L y)) (MvPolynomial.rename e (Z_fin (e.symm i) (e.symm i'))) = _
    rw [MvPolynomial.eval_rename]
    have hcoords : coords (L y) ∘ e = WithLp.equiv 2 (Fin N → ℝ) y := by
      funext j; change coords (L y) (e j) = _; rw [hL_coord, e.symm_apply_apply]
    rw [hcoords, hZ_fin_unit (e.symm i) hi_fin (e.symm i') hi'_fin y hy]
    simp [e.symm.injective.eq_iff]
  have hZ_fderiv : ∀ (i : DomI) (xI : EuclideanSpace ℝ DomI),
      evalVF (Z i.1) (hMap xI) =
        fderiv ℝ hMap xI (toVecI (fun j : DomI => if j = i then 1 else 0)) := by
    intro i xI
    have hhMap_fin_cd : ContDiff ℝ ∞ hMap_fin := graphMap_contDiff I_fin hPoly_fin
    have hhMap_fin_diff : DifferentiableAt ℝ hMap_fin (LDom.symm xI) :=
      hhMap_fin_cd.contDiffAt.differentiableAt (by simp)
    have hfun : hMap = fun y => L (hMap_fin (LDom.symm y)) := funext hhMap_eq
    have hfd_chain : fderiv ℝ hMap xI =
        L.toContinuousLinearMap.comp
          ((fderiv ℝ hMap_fin (LDom.symm xI)).comp LDom.symm.toContinuousLinearMap) := by
      rw [hfun]
      have h1 := L.toContinuousLinearEquiv.hasFDerivAt.comp (LDom.symm xI) hhMap_fin_diff.hasFDerivAt
      have h2 := h1.comp xI LDom.symm.toContinuousLinearEquiv.hasFDerivAt
      exact h2.fderiv
    rw [hfd_chain]
    change evalVF (Z i.1) (hMap xI) =
      L (fderiv ℝ hMap_fin (LDom.symm xI) (LDom.symm (toVecI (fun j : DomI => if j = i then 1 else 0))))
    have he_unit : LDom.symm (toVecI (fun j : DomI => if j = i then 1 else 0)) =
        toVecI_fin (fun k : DomI_fin => if k = eDom.symm i then 1 else 0) := by
      apply (WithLp.equiv 2 (DomI_fin → ℝ)).injective
      funext k
      simp [LDom, toVecI, toVecI_fin, Equiv.piCongrLeft', eDom.eq_symm_apply]
    rw [he_unit, ← hZ_fin_fderiv (eDom.symm i) (LDom.symm xI), hhMap_eq xI]
    have hZ_eq : evalVF (Z i.1) (L (hMap_fin (LDom.symm xI))) =
        L (evalVFFin (Z_fin (e.symm i.1)) (hMap_fin (LDom.symm xI))) := by
      have h := heval_toQVF (Z_fin (e.symm i.1)) (L (hMap_fin (LDom.symm xI)))
      simpa [Z, toQVF, L.symm_apply_apply] using h
    exact hZ_eq
  have hspan_eq : ∀ z ∈ M,
      Catlin.Standard.Calculus.vanishingTangentCr ∞ M z = bracketSpanAt z := by
    intro z hz
    rw [hM_eq_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    have hspan_fin_y : Catlin.Standard.Calculus.vanishingTangentCr ∞ M_fin y =
        bracketSpanAtFin X₁_fin X₂_fin y := hspan_fin_eq y hy
    rw [hspan_map (L y), L.symm_apply_apply, ← hspan_fin_y, hM_eq_image]
    ext v
    rw [Submodule.mem_map]
    constructor
    · intro hv
      refine ⟨L.symm v, ?_, by simp⟩
      exact (mem_vanishingTangentCr_image_iff L.toContinuousLinearEquiv y (L.symm v)).mp
        (by simpa [L.apply_symm_apply] using hv)
    · rintro ⟨u, hu, rfl⟩
      exact (mem_vanishingTangentCr_image_iff L.toContinuousLinearEquiv y u).mpr hu
  exact ⟨hM_range, hM_sub, hX_tan, hZ_mod, hZ_tan, hZ_unit, hZ_fderiv, hspan_eq⟩

end Catlin.C84
