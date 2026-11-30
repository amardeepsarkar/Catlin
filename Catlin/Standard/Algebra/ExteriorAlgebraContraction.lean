import Mathlib
import Catlin.Core.Forms
import Catlin.Standard.Algebra.HermitianExterior

/-!
# Catlin.Standard.Algebra.ExteriorAlgebraContraction

Exterior powers `⋀[R]^q M` inside `ExteriorAlgebra R M`, basis wedge elements `w_J` indexed by
`Catlin.MultiIdx n q`, left contraction / interior multiplication `ι_φ : ⋀[R]^q M →ₗ[R] ⋀[R]^(q-1) M`
(`CliffordAlgebra.contractLeft` at `Q = 0`), uniqueness of the graded linear antiderivation,
explicit basis contraction formula `ι_{φ_m}(∑'_J g_J w_J) = ∑'_{|K|=q-1} g_{mK} w_K` via
`Catlin.prependCoeff` and `Catlin.tupleExt1`, and the induced Hermitian inner product on
`⋀[ℂ]^q (Cn n)` bridged isometrically to `FormFiber n q 0` and
`Catlin.Standard.Algebra.HermitianExterior`.

Supports `Catlin.Cited.exteriorAlgebraContraction` (`found:exterior-algebra-contraction`) with zero
`Catlin.Cited` imports.
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Algebra
open scoped BigOperators ComplexConjugate ComplexOrder

namespace Catlin.Standard.Algebra

/-! ## 1. `MultiIdx` ↔ `Set.powersetCard`, wedge elements `w_J`, and graded isomorphisms -/

section WedgeBasisAndTuples

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Canonical equivalence between `Catlin.MultiIdx n q` and Mathlib's `↑(Set.powersetCard (Fin n) q)`. -/
def multiIdxEquivPowersetCard (n q : ℕ) : MultiIdx n q ≃ ↑(Set.powersetCard (Fin n) q) where
  toFun J := Set.powersetCard.ofCard J.2
  invFun s := ⟨s.val, s.prop⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem multiIdxEquivPowersetCard_val {n q : ℕ} (J : MultiIdx n q) :
    (multiIdxEquivPowersetCard n q J).val = J.1 := rfl

@[simp] theorem ofFinEmbEquiv_symm_multiIdxEquivPowersetCard {n q : ℕ} (J : MultiIdx n q) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (multiIdxEquivPowersetCard n q J)) = J.toTuple := rfl

variable (R) in
/-- Increasing wedge product `w_J = w_{j_1} ∧ ⋯ ∧ w_{j_q}` in `ExteriorAlgebra R M` for
`w : Fin n → M` and `J : MultiIdx n q`. -/
def wedgeAlg {n q : ℕ} (w : Fin n → M) (J : MultiIdx n q) : ExteriorAlgebra R M :=
  ExteriorAlgebra.ιMulti R q (w ∘ J.toTuple)

variable (R) in
/-- Increasing wedge product `w_J = w_{j_1} ∧ ⋯ ∧ w_{j_q}` in the degree-`q` exterior power
`⋀[R]^q M` for `w : Fin n → M` and `J : MultiIdx n q`. -/
def wedgePow {n q : ℕ} (w : Fin n → M) (J : MultiIdx n q) : ⋀[R]^q M :=
  exteriorPower.ιMulti R q (w ∘ J.toTuple)

@[simp] theorem coe_wedgePow {n q : ℕ} (w : Fin n → M) (J : MultiIdx n q) :
    (wedgePow R w J : ExteriorAlgebra R M) = wedgeAlg R w J := rfl

theorem wedgeAlg_apply {n q : ℕ} (w : Fin n → M) (J : MultiIdx n q) :
    wedgeAlg R w J = (List.ofFn fun r : Fin q => ExteriorAlgebra.ι R (w (J.toTuple r))).prod := rfl

@[simp] theorem wedgeAlg_zero {n : ℕ} (w : Fin n → M) (J : MultiIdx n 0) :
    wedgeAlg R w J = 1 := by
  simp [wedgeAlg]

@[simp] theorem wedgePow_zero {n : ℕ} (w : Fin n → M) (J : MultiIdx n 0) :
    wedgePow R w J =
      ⟨1, by
        rw [ExteriorAlgebra.exteriorPower, pow_zero, ← map_one (algebraMap R (ExteriorAlgebra R M))]
        exact Submodule.algebraMap_mem 1⟩ :=
  Subtype.ext (wedgeAlg_zero w J)

theorem wedgeAlg_singleton {n : ℕ} (w : Fin n → M) (j : Fin n) :
    wedgeAlg R w (⟨{j}, Finset.card_singleton j⟩ : MultiIdx n 1) = ExteriorAlgebra.ι R (w j) := by
  let J : MultiIdx n 1 := ⟨{j}, Finset.card_singleton j⟩
  have h0 : J.toTuple 0 = j := by
    simpa [J] using J.toTuple_mem 0
  change ExteriorAlgebra.ιMulti R 1 (w ∘ J.toTuple) = ExteriorAlgebra.ι R (w j)
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  simp [h0]

variable (R M) in
/-- Canonical `R`-linear isomorphism `R ≃ₗ[R] ⋀[R]^0 M` identifying scalars with `Λ^0 M`. -/
def algebraMapPow0 : R ≃ₗ[R] ⋀[R]^0 M where
  toFun r := ⟨algebraMap R (ExteriorAlgebra R M) r, by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem r⟩
  map_add' r₁ r₂ := Subtype.ext (map_add (algebraMap R (ExteriorAlgebra R M)) r₁ r₂)
  map_smul' c r := Subtype.ext (by simp [Algebra.smul_def])
  invFun x := ExteriorAlgebra.algebraMapInv x.1
  left_inv r := ExteriorAlgebra.algebraMap_leftInverse M r
  right_inv x := by
    have hx1 : x.1 ∈ (1 : Submodule R (ExteriorAlgebra R M)) := by
      simpa [ExteriorAlgebra.exteriorPower, pow_zero] using x.2
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp hx1
    apply Subtype.ext
    dsimp only
    rw [← hr, ExteriorAlgebra.algebraMap_leftInverse M r]

@[simp] theorem coe_algebraMapPow0 (r : R) :
    (algebraMapPow0 R M r : ExteriorAlgebra R M) = algebraMap R (ExteriorAlgebra R M) r := rfl

@[simp] theorem algebraMapPow0_one :
    (algebraMapPow0 R M 1 : ExteriorAlgebra R M) = 1 := map_one _

variable (R) in
/-- Canonical `R`-linear isomorphism `M ≃ₗ[R] ⋀[R]^1 M` identifying vectors `v ∈ M` with `Λ^1 M`. -/
def ιPow1 : M ≃ₗ[R] ⋀[R]^1 M where
  toFun v := ⟨ExteriorAlgebra.ι R v, by
    rw [ExteriorAlgebra.exteriorPower, pow_one]
    exact LinearMap.mem_range_self _ v⟩
  map_add' v₁ v₂ := Subtype.ext (map_add (ExteriorAlgebra.ι R) v₁ v₂)
  map_smul' c v := Subtype.ext (map_smul (ExteriorAlgebra.ι R) c v)
  invFun x := ExteriorAlgebra.ιInv x.1
  left_inv v := ExteriorAlgebra.ι_leftInverse v
  right_inv x := by
    have hx1 : x.1 ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M) := by
      simpa [ExteriorAlgebra.exteriorPower, pow_one] using x.2
    obtain ⟨v, hv⟩ := hx1
    apply Subtype.ext
    dsimp only
    rw [← hv, ExteriorAlgebra.ι_leftInverse v]

@[simp] theorem coe_ιPow1 (v : M) :
    (ιPow1 R v : ExteriorAlgebra R M) = ExteriorAlgebra.ι R v := rfl

/-- Graded exterior (wedge) multiplication `⋀[R]^p M →ₗ[R] ⋀[R]^r M →ₗ[R] ⋀[R]^(p + r) M`. -/
def wedgeMul (p r : ℕ) : ⋀[R]^p M →ₗ[R] ⋀[R]^r M →ₗ[R] ⋀[R]^(p + r) M where
  toFun x :=
    { toFun := fun y => ⟨x.1 * y.1, by
        rw [ExteriorAlgebra.exteriorPower, pow_add]
        exact Submodule.mul_mem_mul x.2 y.2⟩
      map_add' := fun y₁ y₂ => Subtype.ext (mul_add x.1 y₁.1 y₂.1)
      map_smul' := fun c y => Subtype.ext (mul_smul_comm c x.1 y.1) }
  map_add' x₁ x₂ := LinearMap.ext fun y => Subtype.ext (add_mul x₁.1 x₂.1 y.1)
  map_smul' c x := LinearMap.ext fun y => Subtype.ext (smul_mul_assoc c x.1 y.1)

@[simp] theorem coe_wedgeMul {p r : ℕ} (x : ⋀[R]^p M) (y : ⋀[R]^r M) :
    (wedgeMul p r x y : ExteriorAlgebra R M) = (x : ExteriorAlgebra R M) * (y : ExteriorAlgebra R M) :=
  rfl

/-- Given an `R`-basis `b : Module.Basis (Fin n) R M`, the induced basis `{b_J}_{J : MultiIdx n q}`
of `⋀[R]^q M` indexed by `Catlin.MultiIdx n q`. -/
noncomputable def exteriorPowerBasis {n : ℕ} (b : Module.Basis (Fin n) R M) (q : ℕ) :
    Module.Basis (MultiIdx n q) R (⋀[R]^q M) :=
  (b.exteriorPower q).reindex (multiIdxEquivPowersetCard n q).symm

@[simp] theorem exteriorPowerBasis_apply {n : ℕ} (b : Module.Basis (Fin n) R M) (q : ℕ)
    (J : MultiIdx n q) :
    exteriorPowerBasis b q J = wedgePow R b J := by
  simp only [exteriorPowerBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_apply]
  rfl

theorem exteriorPowerBasis_repr_ιMulti {n : ℕ} (b : Module.Basis (Fin n) R M) (q : ℕ)
    (u : Fin q → M) (J : MultiIdx n q) :
    (exteriorPowerBasis b q).repr (exteriorPower.ιMulti R q u) J =
      (Matrix.of fun r s => b.coord (J.toTuple s) (u r)).det := by
  have hcoord : (exteriorPowerBasis b q).coord J =
      exteriorPower.ιMultiDual R q b (multiIdxEquivPowersetCard n q J) := by
    refine (exteriorPowerBasis b q).ext fun K => ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, exteriorPowerBasis_apply]
    have hK_eq : wedgePow R b K =
        exteriorPower.ιMulti_family R q b (multiIdxEquivPowersetCard n q K) := rfl
    rw [hK_eq]
    by_cases hKJ : K = J
    · subst hKJ
      rw [Finsupp.single_eq_same,
        exteriorPower.ιMultiDual_apply_diag R q b (multiIdxEquivPowersetCard n q K)]
    · have hne : multiIdxEquivPowersetCard n q J ≠ multiIdxEquivPowersetCard n q K :=
        fun h => hKJ ((multiIdxEquivPowersetCard n q).injective h.symm)
      rw [Finsupp.single_eq_of_ne (Ne.symm hKJ),
        exteriorPower.ιMultiDual_apply_nondiag R q b
          (multiIdxEquivPowersetCard n q J) (multiIdxEquivPowersetCard n q K) hne]
  rw [← Module.Basis.coord_apply, hcoord, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

/-- Sorting an arbitrary tuple `t : Fin q → Fin n` inside `ExteriorAlgebra.ιMulti R q (w ∘ t)`. -/
theorem ιMulti_comp_tuple_eq {n q : ℕ} (w : Fin n → M) (t : Fin q → Fin n) :
    ExteriorAlgebra.ιMulti R q (w ∘ t) =
      if ht : Function.Injective t then
        tupleSignInt t • wedgeAlg R w (MultiIdx.ofTuple ht)
      else 0 := by
  by_cases ht : Function.Injective t
  · simp only [ht, ↓reduceDIte, tupleSignInt]
    have hcomp : w ∘ t = (w ∘ (MultiIdx.ofTuple ht).toTuple) ∘ sortPerm ht := by
      funext r
      change w (t r) = w ((MultiIdx.ofTuple ht).toTuple (sortPerm ht r))
      rw [toTuple_sortPerm_apply ht]
    rw [hcomp, AlternatingMap.map_perm]
    simp [wedgeAlg, Units.smul_def]
  · simp only [ht, ↓reduceDIte]
    have hnot : ¬ Function.Injective (w ∘ t) := fun hinj => ht hinj.of_comp
    exact ExteriorAlgebra.ιMulti_eq_zero_of_not_inj hnot

theorem tupleSignInt_cons {n q : ℕ} (m : Fin n) (K : MultiIdx n q) :
    tupleSignInt (Fin.cons (α := fun _ => Fin n) m K.toTuple) =
      if m ∈ K.1 then 0 else wedgeSignInt K.1 m := by
  apply (Int.cast_injective (α := ℂ))
  rw [← tupleSign_eq_intCast, tupleSign_cons]
  by_cases hm : m ∈ K.1
  · simp [hm]
  · simp [hm, wedgeSign_eq_intCast]

/-- Left wedge `ι(w_m) * w_K` equals `0` if `m ∈ K` and `wedgeSignInt K m • w_{insert m K}` if
`m ∉ K`. -/
theorem ι_mul_wedgeAlg_of_mem {n q : ℕ} (w : Fin n → M) {m : Fin n} {K : MultiIdx n q}
    (hm : m ∈ K.1) :
    ExteriorAlgebra.ι R (w m) * wedgeAlg R w K = 0 := by
  have hcons : ExteriorAlgebra.ι R (w m) * wedgeAlg R w K =
      ExteriorAlgebra.ιMulti R (q + 1) (w ∘ Fin.cons (α := fun _ => Fin n) m K.toTuple) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  have hnot : ¬ Function.Injective (Fin.cons (α := fun _ => Fin n) m K.toTuple) := by
    intro hinj
    have hts := norm_tupleSign_of_injective hinj
    simp [tupleSign_cons, hm] at hts
  rw [hcons, ιMulti_comp_tuple_eq]
  simp [hnot]

theorem ι_mul_wedgeAlg_of_notMem {n q : ℕ} (w : Fin n → M) {m : Fin n} {K : MultiIdx n q}
    (hm : m ∉ K.1) :
    ExteriorAlgebra.ι R (w m) * wedgeAlg R w K =
      wedgeSignInt K.1 m • wedgeAlg R w (MultiIdx.insert m K hm) := by
  have hcons : ExteriorAlgebra.ι R (w m) * wedgeAlg R w K =
      ExteriorAlgebra.ιMulti R (q + 1) (w ∘ Fin.cons (α := fun _ => Fin n) m K.toTuple) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  have hinj : Function.Injective (Fin.cons (α := fun _ => Fin n) m K.toTuple) :=
    MultiIdx.injective_cons_toTuple hm
  rw [hcons, ιMulti_comp_tuple_eq]
  simp only [hinj, ↓reduceDIte, tupleSignInt_cons, hm, ↓reduceIte,
    MultiIdx.ofTuple_cons_toTuple hm]

theorem wedgeAlg_insert_eq_smul_ι_mul {n q : ℕ} (w : Fin n → M) {m : Fin n} {K : MultiIdx n q}
    (hm : m ∉ K.1) :
    wedgeAlg R w (MultiIdx.insert m K hm) =
      wedgeSignInt K.1 m • (ExteriorAlgebra.ι R (w m) * wedgeAlg R w K) := by
  rw [ι_mul_wedgeAlg_of_notMem w hm, smul_smul, wedgeSignInt_mul_self, one_smul]

/-- Uniqueness of the antisymmetric extension `Catlin.tupleExt1 g` of `g : MultiIdx n q → ℂ` to all
ordered `q`-tuples `Fin q → Fin n`. -/
theorem eq_tupleExt1_of_antisymm {n q : ℕ} (g : MultiIdx n q → ℂ) (extG : (Fin q → Fin n) → ℂ)
    (h_inc : ∀ J : MultiIdx n q, extG J.toTuple = g J)
    (h_perm : ∀ (t : Fin q → Fin n) (π : Equiv.Perm (Fin q)),
      extG (t ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * extG t)
    (h_rep : ∀ t : Fin q → Fin n, ¬ Function.Injective t → extG t = 0) :
    extG = tupleExt1 g := by
  funext t
  by_cases ht : Function.Injective t
  · have ht_eq : t = (MultiIdx.ofTuple ht).toTuple ∘ sortPerm ht :=
      (toTuple_comp_sortPerm ht).symm
    conv_lhs => rw [ht_eq]
    rw [h_perm, h_inc, tupleExt1_of_injective g ht, tupleSign_of_injective ht]
  · rw [h_rep t ht, tupleExt1_of_not_injective g ht]

/-- Ordered `q`-tuple `(m, k_1, …, k_{q-1})` when `1 ≤ q`, for uniform `tupleExt1` / `prependCoeff`
comparison in Part (c). -/
def prependTuple {n q : ℕ} (hq : 1 ≤ q) (m : Fin n) (K : MultiIdx n (q - 1)) : Fin q → Fin n :=
  Fin.cons (α := fun _ => Fin n) m K.toTuple ∘ Fin.cast (Nat.sub_add_cancel hq).symm

theorem tupleExt1_prependTuple {n q : ℕ} (hq : 1 ≤ q) (g : MultiIdx n q → ℂ) (m : Fin n)
    (K : MultiIdx n (q - 1)) :
    tupleExt1 g (prependTuple hq m K) = prependCoeff g m K := by
  cases q with
  | zero => omega
  | succ r =>
    simp [prependTuple, tupleExt1_cons, prependCoeff_succ]

end WedgeBasisAndTuples

/-! ## 2. Interior multiplication `ι_φ`, antiderivation uniqueness, and contraction in a basis -/

section Contraction

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Left interior multiplication `ι_φ` on `ExteriorAlgebra R M` (`CliffordAlgebra.contractLeft` at
`Q = 0`), bundled as an `R`-bilinear map in `φ : Module.Dual R M` and the multivector. -/
def interiorMul : Module.Dual R M →ₗ[R] ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M))

@[simp] theorem interiorMul_algebraMap (φ : Module.Dual R M) (r : R) :
    interiorMul φ (algebraMap R (ExteriorAlgebra R M) r) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap 0 φ r

@[simp] theorem interiorMul_one (φ : Module.Dual R M) :
    interiorMul φ (1 : ExteriorAlgebra R M) = 0 :=
  CliffordAlgebra.contractLeft_one 0 φ

@[simp] theorem interiorMul_ι (φ : Module.Dual R M) (v : M) :
    interiorMul φ (ExteriorAlgebra.ι R v) = algebraMap R (ExteriorAlgebra R M) (φ v) :=
  CliffordAlgebra.contractLeft_ι 0 φ v

theorem interiorMul_ι_mul (φ : Module.Dual R M) (v : M) (x : ExteriorAlgebra R M) :
    interiorMul φ (ExteriorAlgebra.ι R v * x) =
      φ v • x - ExteriorAlgebra.ι R v * interiorMul φ x :=
  CliffordAlgebra.contractLeft_ι_mul φ v x

@[simp] theorem interiorMul_self_apply (φ : Module.Dual R M) (x : ExteriorAlgebra R M) :
    interiorMul φ (interiorMul φ x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft φ x

theorem interiorMul_anticomm (φ ψ : Module.Dual R M) (x : ExteriorAlgebra R M) :
    interiorMul φ (interiorMul ψ x) = -interiorMul ψ (interiorMul φ x) :=
  CliffordAlgebra.contractLeft_comm φ ψ x

/-- Graded antiderivation (Leibniz) rule on `ExteriorAlgebra R M`: for `x ∈ ⋀[R]^p M` and any `y`,
`ι_φ(x ∧ y) = (ι_φ x) ∧ y + (-1)^p x ∧ (ι_φ y)`. -/
theorem interiorMul_mul_of_mem_exteriorPower (φ : Module.Dual R M) {p : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) (y : ExteriorAlgebra R M) :
    interiorMul φ (x * y) = interiorMul φ x * y + (-1 : R) ^ p • (x * interiorMul φ y) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [← Algebra.smul_def, map_smul, interiorMul_algebraMap, zero_mul, zero_add, pow_zero,
      one_smul, Algebra.smul_def]
  | add x₁ x₂ i _ _ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul, add_mul, smul_add]
    abel
  | mem_mul m hm i x' hx' ih =>
    obtain ⟨v, rfl⟩ := hm
    change interiorMul φ ((ExteriorAlgebra.ι R v * x') * y) = _
    rw [mul_assoc, interiorMul_ι_mul, ih, interiorMul_ι_mul]
    rw [sub_mul, smul_mul_assoc, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc, pow_succ,
      mul_neg, mul_one, neg_smul]
    abel

/-- `interiorMul φ` maps `⋀[R]^q M` into `⋀[R]^(q - 1) M` for every `q : ℕ` (at `q = 0`, it maps
`⋀[R]^0 M` to `0 ∈ ⋀[R]^0 M`). -/
theorem interiorMul_mem_exteriorPower_pred (φ : Module.Dual R M) :
    ∀ {q : ℕ} {x : ExteriorAlgebra R M}, x ∈ ⋀[R]^q M → interiorMul φ x ∈ ⋀[R]^(q - 1) M := by
  have hzero : ∀ {x : ExteriorAlgebra R M}, x ∈ ⋀[R]^0 M → interiorMul φ x = 0 := by
    intro x hx
    have hx1 : x ∈ (1 : Submodule R (ExteriorAlgebra R M)) := by
      simpa [ExteriorAlgebra.exteriorPower, pow_zero] using hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx1
    exact interiorMul_algebraMap φ r
  intro q x hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp [interiorMul_algebraMap]
  | add x₁ x₂ i _ _ ih₁ ih₂ =>
    rw [map_add]
    exact Submodule.add_mem _ ih₁ ih₂
  | mem_mul m hm i x' hx' ih =>
    obtain ⟨v, rfl⟩ := hm
    change interiorMul φ (ExteriorAlgebra.ι R v * x') ∈ ⋀[R]^i M
    rw [interiorMul_ι_mul]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ (φ v) hx') ?_
    cases i with
    | zero =>
      rw [hzero hx', mul_zero]
      exact Submodule.zero_mem _
    | succ s =>
      have hv_mem : ExteriorAlgebra.ι R v ∈ ⋀[R]^1 M := by
        rw [ExteriorAlgebra.exteriorPower, pow_one]
        exact LinearMap.mem_range_self _ v
      have hmul : ExteriorAlgebra.ι R v * interiorMul φ x' ∈ ⋀[R]^(1 + s) M := by
        rw [ExteriorAlgebra.exteriorPower, pow_add]
        exact Submodule.mul_mem_mul hv_mem ih
      rwa [Nat.add_comm 1 s] at hmul

variable (R) in
/-- Degree-indexed contraction `ι_φ : ⋀[R]^q M →ₗ[R] ⋀[R]^(q - 1) M`, bundled as an `R`-linear map
in `φ : Module.Dual R M`. -/
def contractDeg (q : ℕ) : Module.Dual R M →ₗ[R] (⋀[R]^q M →ₗ[R] ⋀[R]^(q - 1) M) where
  toFun φ :=
    { toFun := fun F => ⟨interiorMul φ F.1, interiorMul_mem_exteriorPower_pred φ F.2⟩
      map_add' := fun F₁ F₂ => Subtype.ext (map_add (interiorMul φ) F₁.1 F₂.1)
      map_smul' := fun c F => Subtype.ext (map_smul (interiorMul φ) c F.1) }
  map_add' φ₁ φ₂ := LinearMap.ext fun F => Subtype.ext (by simp)
  map_smul' c φ := LinearMap.ext fun F => Subtype.ext (by simp)

@[simp] theorem coe_contractDeg_apply (q : ℕ) (φ : Module.Dual R M) (F : ⋀[R]^q M) :
    (contractDeg R q φ F : ExteriorAlgebra R M) = interiorMul φ F.1 := rfl

@[simp] theorem contractDeg_zero (φ : Module.Dual R M) (F : ⋀[R]^0 M) :
    contractDeg R 0 φ F = 0 := by
  apply Subtype.ext
  have hF : F.1 ∈ (1 : Submodule R (ExteriorAlgebra R M)) := by
    simpa [ExteriorAlgebra.exteriorPower, pow_zero] using F.2
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp hF
  change interiorMul φ F.1 = 0
  rw [← hr, interiorMul_algebraMap]

@[simp] theorem contractDeg_one_ιPow1 (φ : Module.Dual R M) (v : M) :
    contractDeg R 1 φ (ιPow1 R v) = algebraMapPow0 R M (φ v) :=
  Subtype.ext (interiorMul_ι φ v)

theorem contractDeg_wedgeMul (φ : Module.Dual R M) {p r : ℕ} (x : ⋀[R]^p M) (y : ⋀[R]^r M) :
    (contractDeg R (p + r) φ (wedgeMul p r x y) : ExteriorAlgebra R M) =
      (contractDeg R p φ x : ExteriorAlgebra R M) * (y : ExteriorAlgebra R M) +
        (-1 : R) ^ p • ((x : ExteriorAlgebra R M) * (contractDeg R r φ y : ExteriorAlgebra R M)) :=
  interiorMul_mul_of_mem_exteriorPower φ x.2 y.1

/-- Predicate that `D : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M` is a graded antiderivation
with respect to the exterior-power grading `⋀[R]^p M`. -/
def IsExteriorAntiderivation (D : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M) : Prop :=
  ∀ (p : ℕ) {x : ExteriorAlgebra R M}, x ∈ ⋀[R]^p M → ∀ y : ExteriorAlgebra R M,
    D (x * y) = D x * y + (-1 : R) ^ p • (x * D y)

/-- Predicate that a degree-indexed family `d : ∀ q : ℕ, ⋀[R]^q M →ₗ[R] ⋀[R]^(q - 1) M` is a
graded antiderivation (`d (x ∧ y) = (d x) ∧ y + (-1)^p x ∧ (d y)` for `x ∈ Λ^p`, `y ∈ Λ^r`). -/
def IsGradedAntiderivation (d : ∀ q : ℕ, ⋀[R]^q M →ₗ[R] ⋀[R]^(q - 1) M) : Prop :=
  ∀ {p r : ℕ} (x : ⋀[R]^p M) (y : ⋀[R]^r M),
    (d (p + r) (wedgeMul p r x y) : ExteriorAlgebra R M) =
      (d p x : ExteriorAlgebra R M) * (y : ExteriorAlgebra R M) +
        (-1 : R) ^ p • ((x : ExteriorAlgebra R M) * (d r y : ExteriorAlgebra R M))

theorem isExteriorAntiderivation_interiorMul (φ : Module.Dual R M) :
    IsExteriorAntiderivation (interiorMul φ) :=
  fun _ _ hx y => interiorMul_mul_of_mem_exteriorPower φ hx y

theorem isGradedAntiderivation_contractDeg (φ : Module.Dual R M) :
    IsGradedAntiderivation (fun q => contractDeg R q φ) :=
  fun x y => contractDeg_wedgeMul φ x y

/-- **Uniqueness on `ExteriorAlgebra R M`** (`found:exterior-algebra-contraction` (b)): for each
`φ : Module.Dual R M`, `interiorMul φ` is the unique `R`-linear antiderivation `D` on
`ExteriorAlgebra R M` satisfying `D (ι v) = φ(v)` for all `v ∈ M`. -/
theorem existsUnique_interiorMul (φ : Module.Dual R M) :
    ∃! D : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M,
      IsExteriorAntiderivation D ∧
        ∀ v : M, D (ExteriorAlgebra.ι R v) = algebraMap R (ExteriorAlgebra R M) (φ v) := by
  refine ⟨interiorMul φ, ⟨isExteriorAntiderivation_interiorMul φ, interiorMul_ι φ⟩, ?_⟩
  rintro D ⟨hanti, hι⟩
  have h1_mem : (1 : ExteriorAlgebra R M) ∈ ⋀[R]^0 M := by
    rw [ExteriorAlgebra.exteriorPower, pow_zero, ← map_one (algebraMap R (ExteriorAlgebra R M))]
    exact Submodule.algebraMap_mem 1
  have hD1 : D 1 = 0 := by
    have h := hanti 0 h1_mem 1
    simp only [mul_one, one_mul, pow_zero, one_smul] at h
    have h2 : D 1 + 0 = D 1 + D 1 := by rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  have hDalg : ∀ r : R, D (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
    intro r
    have hsmul : algebraMap R (ExteriorAlgebra R M) r = r • (1 : ExteriorAlgebra R M) := by
      rw [Algebra.smul_def, mul_one]
    rw [hsmul, map_smul, hD1, smul_zero]
  refine LinearMap.ext fun x => ?_
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [hDalg r, interiorMul_algebraMap]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]
  | ι_mul x' v ih =>
    have hv_mem : ExteriorAlgebra.ι R v ∈ ⋀[R]^1 M := by
      rw [ExteriorAlgebra.exteriorPower, pow_one]
      exact LinearMap.mem_range_self _ v
    change D (ExteriorAlgebra.ι R v * x') = interiorMul φ (ExteriorAlgebra.ι R v * x')
    rw [hanti 1 hv_mem x', hι v, ← Algebra.smul_def, pow_one, neg_one_smul, ← sub_eq_add_neg,
      ih, interiorMul_ι_mul]

private theorem coe_graded_eq_of_coe_eq (d : ∀ q : ℕ, ⋀[R]^q M →ₗ[R] ⋀[R]^(q - 1) M)
    {a b : ℕ} (hab : a = b) {x : ⋀[R]^a M} {y : ⋀[R]^b M}
    (hxy : (x : ExteriorAlgebra R M) = (y : ExteriorAlgebra R M)) :
    (d a x : ExteriorAlgebra R M) = (d b y : ExteriorAlgebra R M) := by
  subst hab
  have h : x = y := Subtype.ext hxy
  rw [h]

/-- **Uniqueness of the graded family `ι_φ : ⋀[R]^q M →ₗ[R] ⋀[R]^(q - 1) M`**
(`found:exterior-algebra-contraction` (b)): for every `φ : Module.Dual R M`,
`fun q => contractDeg R q φ` is the unique graded `R`-linear antiderivation `d` with
`d 1 v = φ(v)` on `⋀[R]^1 M`. -/
theorem existsUnique_contractDeg (φ : Module.Dual R M) :
    ∃! d : (∀ q : ℕ, ⋀[R]^q M →ₗ[R] ⋀[R]^(q - 1) M),
      IsGradedAntiderivation d ∧
        ∀ v : M, d 1 (ιPow1 R v) = algebraMapPow0 R M (φ v) := by
  refine ⟨fun q => contractDeg R q φ,
    ⟨isGradedAntiderivation_contractDeg φ, contractDeg_one_ιPow1 φ⟩, ?_⟩
  rintro d ⟨hanti, h1⟩
  have hd0 : d 0 = 0 := by
    let u0 : ⋀[R]^0 M := algebraMapPow0 R M 1
    have hu0_coe : (u0 : ExteriorAlgebra R M) = 1 := rfl
    have hmul0 : wedgeMul 0 0 u0 u0 = u0 := Subtype.ext (mul_one 1)
    have h : (d 0 (wedgeMul 0 0 u0 u0) : ExteriorAlgebra R M) =
        (d 0 u0 : ExteriorAlgebra R M) * (u0 : ExteriorAlgebra R M) +
          (-1 : R) ^ 0 • ((u0 : ExteriorAlgebra R M) * (d 0 u0 : ExteriorAlgebra R M)) :=
      hanti u0 u0
    rw [hmul0, hu0_coe, mul_one, one_mul, pow_zero, one_smul] at h
    have h2 : (d 0 u0 : ExteriorAlgebra R M) + 0 =
        (d 0 u0 : ExteriorAlgebra R M) + (d 0 u0 : ExteriorAlgebra R M) := by
      rw [add_zero]
      exact h
    have h0 : d 0 u0 = 0 := Subtype.ext (add_left_cancel h2).symm
    refine LinearMap.ext fun F => ?_
    have hF : F = (algebraMapPow0 R M).symm F • u0 := by
      apply Subtype.ext
      have hsymm : algebraMapPow0 R M ((algebraMapPow0 R M).symm F) = F :=
        (algebraMapPow0 R M).apply_symm_apply F
      have hcoe : algebraMap R (ExteriorAlgebra R M) ((algebraMapPow0 R M).symm F) = F.1 :=
        congrArg Subtype.val hsymm
      change (F : ExteriorAlgebra R M) =
        ((algebraMapPow0 R M).symm F) • (u0 : ExteriorAlgebra R M)
      rw [hu0_coe, Algebra.smul_def, mul_one]
      exact hcoe.symm
    rw [hF, map_smul, h0, smul_zero, LinearMap.zero_apply]
  funext q
  induction q with
  | zero =>
    refine LinearMap.ext fun F => ?_
    rw [hd0, LinearMap.zero_apply, contractDeg_zero]
  | succ r ih =>
    apply LinearMap.ext_on (exteriorPower.ιMulti_span R (r + 1) M)
    rintro x ⟨u, rfl⟩
    apply Subtype.ext
    cases r with
    | zero =>
      have hu1 : exteriorPower.ιMulti R 1 u = ιPow1 R (u 0) := by
        apply Subtype.ext
        simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
      rw [hu1, h1 (u 0), contractDeg_one_ιPow1]
    | succ s =>
      have hab : s + 2 = 1 + (s + 1) := by omega
      have hcoe : (exteriorPower.ιMulti R (s + 2) u : ExteriorAlgebra R M) =
          (wedgeMul 1 (s + 1) (ιPow1 R (u 0))
            (exteriorPower.ιMulti R (s + 1) (Matrix.vecTail u)) : ExteriorAlgebra R M) := by
        simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
      have hlhs := coe_graded_eq_of_coe_eq d hab hcoe
      have hrhs := coe_graded_eq_of_coe_eq (fun q => contractDeg R q φ) hab hcoe
      rw [hlhs, hrhs, hanti, contractDeg_wedgeMul, h1 (u 0), contractDeg_one_ιPow1, ih]

/-- If `φ` vanishes on every entry of `v : Fin q → M`, then `interiorMul φ (ιMulti R q v) = 0`. -/
theorem interiorMul_ιMulti_eq_zero_of_forall {q : ℕ} (φ : Module.Dual R M) (v : Fin q → M)
    (hv : ∀ r : Fin q, φ (v r) = 0) :
    interiorMul φ (ExteriorAlgebra.ιMulti R q v) = 0 := by
  induction q with
  | zero =>
    simp
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, interiorMul_ι_mul, hv 0, zero_smul,
      ih (Matrix.vecTail v) (fun i => hv i.succ), mul_zero, sub_zero]

/-- Contraction of a single increasing wedge product `w_J` by a dual vector `φ` satisfying
`φ(w_j) = δ_{m, j}`: returns `0` if `m ∉ J` and `wedgeSignInt J m • w_{J \ {m}}` if `m ∈ J`. -/
theorem interiorMul_wedgeAlg_dual {n q : ℕ} (w : Fin n → M) {φ : Module.Dual R M} {m : Fin n}
    (hφ : ∀ j : Fin n, φ (w j) = if m = j then 1 else 0) (J : MultiIdx n q) :
    interiorMul φ (wedgeAlg R w J) =
      if hm : m ∈ J.1 then wedgeSignInt J.1 m • wedgeAlg R w (MultiIdx.erasePred J m hm) else 0 := by
  have hnot_zero : ∀ {r : ℕ} (K : MultiIdx n r), m ∉ K.1 → interiorMul φ (wedgeAlg R w K) = 0 := by
    intro r K hmK
    apply interiorMul_ιMulti_eq_zero_of_forall
    intro a
    have hne : m ≠ K.toTuple a := fun heq => hmK (heq ▸ K.toTuple_mem a)
    simp [hφ (K.toTuple a), hne]
  by_cases hm : m ∈ J.1
  · simp only [hm, ↓reduceDIte]
    cases q with
    | zero =>
      rw [Finset.card_eq_zero.mp J.2] at hm
      exact absurd hm (Finset.notMem_empty m)
    | succ r =>
      let K : MultiIdx n r := MultiIdx.erase J m hm
      have hmK : m ∉ K.1 := MultiIdx.notMem_erase J m hm
      have hJ : J = MultiIdx.insert m K hmK := (MultiIdx.insert_erase J m hm).symm
      have hsign : wedgeSignInt K.1 m = wedgeSignInt J.1 m := by
        apply (Int.cast_injective (α := ℂ))
        simp [K, ← wedgeSign_eq_intCast]
      have hrew : wedgeAlg R w J =
          wedgeSignInt K.1 m • (ExteriorAlgebra.ι R (w m) * wedgeAlg R w K) := by
        conv_lhs => rw [hJ]
        exact wedgeAlg_insert_eq_smul_ι_mul w hmK
      have hφm : φ (w m) = 1 := by simp [hφ m]
      rw [hrew, map_zsmul (interiorMul φ), interiorMul_ι_mul, hφm, one_smul, hnot_zero K hmK,
        mul_zero, sub_zero, hsign]
      rfl
  · simp only [hm, ↓reduceDIte]
    exact hnot_zero J hm

theorem contractDeg_wedgePow_dual {n q : ℕ} (w : Fin n → M) {φ : Module.Dual R M} {m : Fin n}
    (hφ : ∀ j : Fin n, φ (w j) = if m = j then 1 else 0) (J : MultiIdx n q) :
    contractDeg R q φ (wedgePow R w J) =
      if hm : m ∈ J.1 then wedgeSignInt J.1 m • wedgePow R w (MultiIdx.erasePred J m hm) else 0 := by
  apply Subtype.ext
  rw [coe_contractDeg_apply, coe_wedgePow, interiorMul_wedgeAlg_dual w hφ J]
  by_cases hm : m ∈ J.1 <;> simp [hm]

/-- **Contraction in a basis (`found:exterior-algebra-contraction` (c), general `ℂ`-module form):**
for any `ℂ`-module `V`, family `w : Fin n → V`, dual functional `φ : Module.Dual ℂ V` with
`φ(w_j) = δ_{m, j}`, and coefficients `g : MultiIdx n q → ℂ` (for any `n, q : ℕ`, including `q = 0`
and `q > n`),
`ι_φ(∑_J g_J • w_J) = ∑_K g_{mK} • w_K` where `g_{mK} = prependCoeff g m K`. -/
theorem contractDeg_sum_wedgePow_dual {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n q : ℕ} (w : Fin n → V) {φ : Module.Dual ℂ V} {m : Fin n}
    (hφ : ∀ j : Fin n, φ (w j) = if m = j then 1 else 0) (g : MultiIdx n q → ℂ) :
    contractDeg ℂ q φ (∑ J : MultiIdx n q, g J • wedgePow ℂ w J) =
      ∑ K : MultiIdx n (q - 1), prependCoeff g m K • wedgePow ℂ w K := by
  cases q with
  | zero =>
    simpa using contractDeg_zero φ (∑ J : MultiIdx n 0, g J • wedgePow ℂ w J)
  | succ r =>
    change contractDeg ℂ (r + 1) φ (∑ J : MultiIdx n (r + 1), g J • wedgePow ℂ w J) =
      ∑ K : MultiIdx n r, prependCoeff g m K • wedgePow ℂ w K
    rw [map_sum]
    have hlhs :
        (∑ J : MultiIdx n (r + 1), contractDeg ℂ (r + 1) φ (g J • wedgePow ℂ w J)) =
          ∑ J : MultiIdx n (r + 1),
            if hm : m ∈ J.1 then
              (wedgeSign (MultiIdx.erase J m hm).1 m * g J) •
                wedgePow ℂ w (MultiIdx.erase J m hm)
            else 0 := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [map_smul, contractDeg_wedgePow_dual w hφ J]
      by_cases hm : m ∈ J.1
      · simp only [hm, ↓reduceDIte, MultiIdx.coe_erase, wedgeSign_erase_self]
        change g J • (wedgeSignInt J.1 m • wedgePow ℂ w (MultiIdx.erase J m hm)) =
          (wedgeSign J.1 m * g J) • wedgePow ℂ w (MultiIdx.erase J m hm)
        rw [← Int.cast_smul_eq_zsmul ℂ, ← wedgeSign_eq_intCast, smul_smul, mul_comm]
      · simp [hm]
    have hrhs :
        (∑ K : MultiIdx n r, prependCoeff g m K • wedgePow ℂ w K) =
          ∑ K : MultiIdx n r,
            if hmK : m ∉ K.1 then
              (wedgeSign K.1 m * g (MultiIdx.insert m K hmK)) • wedgePow ℂ w K
            else 0 := by
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [prependCoeff_succ]
      by_cases hmK : m ∈ K.1
      · simp [hmK]
      · simp [hmK, formCoeffExt_of_notMem g hmK]
    rw [hlhs, hrhs]
    let e : {K : MultiIdx n r // m ∉ K.1} ≃ {J : MultiIdx n (r + 1) // m ∈ J.1} :=
      { toFun := fun K => ⟨MultiIdx.insert m K.1 K.2, MultiIdx.mem_insert_self m K.1 K.2⟩
        invFun := fun J => ⟨MultiIdx.erase J.1 m J.2, MultiIdx.notMem_erase J.1 m J.2⟩
        left_inv := fun K => Subtype.ext (MultiIdx.erase_insert m K.1 K.2)
        right_inv := fun J => Subtype.ext (MultiIdx.insert_erase J.1 m J.2) }
    have hsubL :
        (∑ J : MultiIdx n (r + 1),
          if hm : m ∈ J.1 then
            (wedgeSign (MultiIdx.erase J m hm).1 m * g J) • wedgePow ℂ w (MultiIdx.erase J m hm)
          else 0) =
        ∑ J : {J : MultiIdx n (r + 1) // m ∈ J.1},
          (wedgeSign (MultiIdx.erase J.1 m J.2).1 m * g J.1) •
            wedgePow ℂ w (MultiIdx.erase J.1 m J.2) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun J : MultiIdx n (r + 1) => m ∈ J.1)]
      have h0 : (∑ J : {J : MultiIdx n (r + 1) // ¬ m ∈ J.1},
          if hm : m ∈ J.1.1 then
            (wedgeSign (MultiIdx.erase J.1 m hm).1 m * g J.1) •
              wedgePow ℂ w (MultiIdx.erase J.1 m hm)
          else 0) = 0 :=
        Finset.sum_eq_zero fun J _ => by simp [J.2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun J _ => by simp [J.2]
    have hsubR :
        (∑ K : MultiIdx n r,
          if hmK : m ∉ K.1 then
            (wedgeSign K.1 m * g (MultiIdx.insert m K hmK)) • wedgePow ℂ w K
          else 0) =
        ∑ K : {K : MultiIdx n r // m ∉ K.1},
          (wedgeSign K.1.1 m * g (MultiIdx.insert m K.1 K.2)) • wedgePow ℂ w K.1 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun K : MultiIdx n r => m ∉ K.1)]
      have h0 : (∑ K : {K : MultiIdx n r // ¬ m ∉ K.1},
          if hmK : m ∉ K.1.1 then
            (wedgeSign K.1.1 m * g (MultiIdx.insert m K.1 hmK)) • wedgePow ℂ w K.1
          else 0) = 0 :=
        Finset.sum_eq_zero fun K _ => by simp [K.2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun K _ => by simp [K.2]
    rw [hsubL, hsubR, ← e.sum_comp]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp [e]

end Contraction

/-! ## 3. Induced Hermitian product on `⋀[ℂ]^q (Cn n)` and `HermitianExterior` bridge -/

section HermitianExteriorPowerCn

variable {n q : ℕ}

/-- Rectangular Cauchy–Binet formula over `MultiIdx n q` (valid for all `n, q : ℕ`, including
`q = 0` and `q > n`): `det(A * B) = ∑_{|I| = q} det(A_{•, I}) * det(B_{I, •})`. -/
private theorem det_mul_eq_sum_multiIdx (A : Matrix (Fin q) (Fin n) ℂ) (B : Matrix (Fin n) (Fin q) ℂ) :
    (A * B).det =
      ∑ I : MultiIdx n q, (A.submatrix id I.toTuple).det * (B.submatrix I.toTuple id).det := by
  classical
  have hexp : (A * B).det =
      ∑ t : Fin q → Fin n, (A.submatrix id t).det * ∏ a : Fin q, B (t a) a := by
    rw [Matrix.det_apply]
    simp only [Matrix.mul_apply, Units.smul_def, zsmul_eq_mul]
    have hprod : ∀ σ : Equiv.Perm (Fin q),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ a : Fin q, ∑ k : Fin n, A (σ a) k * B k a) =
        ∑ t : Fin q → Fin n,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (∏ a : Fin q, A (σ a) (t a)) * (∏ a : Fin q, B (t a) a) := by
      intro σ
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, Matrix.det_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hexp]
  let term : (Fin q → Fin n) → ℂ := fun t => (A.submatrix id t).det * ∏ a : Fin q, B (t a) a
  have hvanish : ∀ t : Fin q → Fin n, ¬ Function.Injective t → term t = 0 := by
    intro t hnot
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨a₁, a₂, hta, hne⟩ := hnot
    have hd0 : (A.submatrix id t).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i => by simp [hta])
    simp [term, hd0]
  have hfilt : (∑ t : Fin q → Fin n, term t) =
      ∑ t : {t : Fin q → Fin n // Function.Injective t}, term t.1 := by
    calc (∑ t : Fin q → Fin n, term t)
        = ∑ t ∈ Finset.univ.filter (fun t : Fin q → Fin n => Function.Injective t), term t := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : Function.Injective t
            · simp [ht]
            · simp [ht, hvanish t ht]
      _ = ∑ t : {t : Fin q → Fin n // Function.Injective t}, term t.1 :=
            Finset.sum_subtype _ (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) term
  rw [hfilt, ← (multiIdxPermEquivInj n q).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hcol_perm : ∀ π : Equiv.Perm (Fin q),
      (A.submatrix id (I.toTuple ∘ π)).det =
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (A.submatrix id I.toTuple).det := by
    intro π
    have hsub : A.submatrix id (I.toTuple ∘ π) =
        ((A.submatrix id I.toTuple).transpose.submatrix π id).transpose := by
      ext a b
      rfl
    rw [hsub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
  have hI : ∀ π : Equiv.Perm (Fin q),
      term (multiIdxPermEquivInj n q (I, π)).1 =
        (A.submatrix id I.toTuple).det *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ a : Fin q, B (I.toTuple (π a)) a) := by
    intro π
    have hval : (multiIdxPermEquivInj n q (I, π)).1 = I.toTuple ∘ π := rfl
    simp only [term, hval, hcol_perm, Function.comp_apply]
    ring
  simp_rw [hI, ← Finset.mul_sum]
  congr 1
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Units.smul_def, zsmul_eq_mul]

/-- Standard coordinate `ℂ`-basis `Cn.e` of `Cn n = EuclideanSpace ℂ (Fin n)`. -/
noncomputable def coordBasisCn (n : ℕ) : Module.Basis (Fin n) ℂ (Cn n) :=
  (EuclideanSpace.basisFun (Fin n) ℂ).toBasis

@[simp] theorem coordBasisCn_apply (i : Fin n) : coordBasisCn n i = Cn.e i := by
  rw [coordBasisCn, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

@[simp] theorem coordBasisCn_coord_apply (i : Fin n) (v : Cn n) :
    (coordBasisCn n).coord i v = v i := by
  rw [Module.Basis.coord_apply, coordBasisCn, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]

/-- Canonical `ℂ`-linear isomorphism `⋀[ℂ]^q (Cn n) ≃ₗ[ℂ] FormFiber n q 0` sending the standard
wedge basis `{e_I}_{I : MultiIdx n q}` to `{EuclideanSpace.single (I, default) 1}`. -/
noncomputable def exteriorPowerEquivFormFiber (n q : ℕ) : ⋀[ℂ]^q (Cn n) ≃ₗ[ℂ] FormFiber n q 0 :=
  ((exteriorPowerBasis (coordBasisCn n) q).equivFun).trans
    { toFun := fun c => FormFiber.ofCoeff fun I _ => c I
      map_add' := fun c₁ c₂ => FormFiber.ext fun I _ => rfl
      map_smul' := fun a c => FormFiber.ext fun I _ => rfl
      invFun := fun f I => FormFiber.coeff f I default
      left_inv := fun c => funext fun I => rfl
      right_inv := fun f => FormFiber.ext fun I J => by
        rw [Subsingleton.elim J default]
        rfl }

@[simp] theorem coeff_exteriorPowerEquivFormFiber_ιMulti (u : Fin q → Cn n) (I : MultiIdx n q)
    (K : MultiIdx n 0) :
    FormFiber.coeff (exteriorPowerEquivFormFiber n q (exteriorPower.ιMulti ℂ q u)) I K =
      (Matrix.of fun r s => u r (I.toTuple s)).det := by
  change (exteriorPowerBasis (coordBasisCn n) q).repr (exteriorPower.ιMulti ℂ q u) I = _
  rw [exteriorPowerBasis_repr_ιMulti]
  simp only [coordBasisCn_coord_apply]

/-- Under `exteriorPowerEquivFormFiber`, `wedgePow ℂ w J` (`w_{j_1} ∧ ⋯ ∧ w_{j_q}`) maps directly
to `HermitianExterior.wedgeBasisElem w J default`. -/
@[simp] theorem exteriorPowerEquivFormFiber_wedgePow (w : Fin n → Cn n) (J : MultiIdx n q) :
    exteriorPowerEquivFormFiber n q (wedgePow ℂ w J) = wedgeBasisElem w J default := by
  apply FormFiber.ext
  intro I K
  rw [Subsingleton.elim K default, wedgePow, coeff_exteriorPowerEquivFormFiber_ιMulti,
    coeff_wedgeBasisElem]
  have hd0 : (((coframeMatrix w).map conj).submatrix (default : MultiIdx n 0).toTuple
      (default : MultiIdx n 0).toTuple).det = 1 := Matrix.det_isEmpty
  rw [hd0, mul_one]
  rfl

/-- Induced Hermitian inner product on `⋀[ℂ]^q (Cn n)` (first-slot `ℂ`-linear, second-slot
conjugate-linear, matching `Catlin.Standard.Algebra.exteriorInner` and `hermInner`). -/
noncomputable def exteriorPowerHermInner (F H : ⋀[ℂ]^q (Cn n)) : ℂ :=
  exteriorInner (1 : Matrix (Fin n) (Fin n) ℂ)
    (exteriorPowerEquivFormFiber n q F) (exteriorPowerEquivFormFiber n q H)

/-- Squared norm `‖F‖² = Re⟨F, F⟩` on `⋀[ℂ]^q (Cn n)` for the induced Hermitian product. -/
noncomputable def exteriorPowerNormSq (F : ⋀[ℂ]^q (Cn n)) : ℝ :=
  (exteriorPowerHermInner F F).re

/-- Norm `‖F‖ = √(Re⟨F, F⟩)` on `⋀[ℂ]^q (Cn n)` for the induced Hermitian product. -/
noncomputable def exteriorPowerNorm (F : ⋀[ℂ]^q (Cn n)) : ℝ :=
  Real.sqrt (exteriorPowerNormSq F)

/-- Predicate that `ip : ⋀[ℂ]^q (Cn n) → ⋀[ℂ]^q (Cn n) → ℂ` is sesquilinear (`ℂ`-linear in slot 1,
conjugate-linear in slot 2). -/
def IsExteriorPowerSesquilinear (ip : ⋀[ℂ]^q (Cn n) → ⋀[ℂ]^q (Cn n) → ℂ) : Prop :=
  (∀ F₁ F₂ H, ip (F₁ + F₂) H = ip F₁ H + ip F₂ H) ∧
  (∀ c : ℂ, ∀ F H, ip (c • F) H = c * ip F H) ∧
  (∀ F H₁ H₂, ip F (H₁ + H₂) = ip F H₁ + ip F H₂) ∧
  (∀ c : ℂ, ∀ F H, ip F (c • H) = conj c * ip F H)

/-- Predicate that `ip : ⋀[ℂ]^q (Cn n) → ⋀[ℂ]^q (Cn n) → ℂ` is a positive definite Hermitian inner
product (`ℂ`-linear in slot 1, conjugate-linear in slot 2). -/
def IsExteriorPowerHermitianInner (ip : ⋀[ℂ]^q (Cn n) → ⋀[ℂ]^q (Cn n) → ℂ) : Prop :=
  IsExteriorPowerSesquilinear ip ∧
  (∀ F H, ip H F = conj (ip F H)) ∧
  (∀ F, (ip F F).im = 0 ∧ 0 ≤ (ip F F).re ∧ (ip F F = 0 ↔ F = 0))

theorem exteriorPowerHermInner_eq_orthoInner (F H : ⋀[ℂ]^q (Cn n)) :
    exteriorPowerHermInner F H =
      orthoInner (exteriorPowerEquivFormFiber n q F) (exteriorPowerEquivFormFiber n q H) := by
  rw [exteriorPowerHermInner, exteriorInner_one]

theorem isExteriorPowerSesquilinear_exteriorPowerHermInner :
    IsExteriorPowerSesquilinear (exteriorPowerHermInner (n := n) (q := q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F₁ F₂ H
    simp only [exteriorPowerHermInner, map_add, exteriorInner_add_left]
  · intro c F H
    simp only [exteriorPowerHermInner, map_smul, exteriorInner_smul_left]
  · intro F H₁ H₂
    simp only [exteriorPowerHermInner, map_add, exteriorInner_add_right]
  · intro c F H
    simp only [exteriorPowerHermInner, map_smul, exteriorInner_smul_right]

theorem isExteriorPowerHermitianInner_exteriorPowerHermInner :
    IsExteriorPowerHermitianInner (exteriorPowerHermInner (n := n) (q := q)) := by
  have hpos : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef := Matrix.PosDef.one
  have hherm := isHermitianInnerForm_exteriorInner (p := q) (q := 0) hpos
  refine ⟨isExteriorPowerSesquilinear_exteriorPowerHermInner, ?_, ?_⟩
  · intro F H
    exact hherm.2.1 _ _
  · intro F
    refine ⟨(hherm.2.2 _).1, (hherm.2.2 _).2.1, ?_⟩
    unfold exteriorPowerHermInner
    rw [(hherm.2.2 _).2.2]
    exact (exteriorPowerEquivFormFiber n q).map_eq_zero_iff

/-- **Gram-determinant formula on decomposable `q`-vectors** (valid for all `n, q : ℕ`, including
`q = 0` and `q > n`):
`⟨u_1 ∧ ⋯ ∧ u_q, v_1 ∧ ⋯ ∧ v_q⟩ = det(⟨u_a, v_b⟩_{a, b})`. -/
theorem exteriorPowerHermInner_ιMulti (u v : Fin q → Cn n) :
    exteriorPowerHermInner (exteriorPower.ιMulti ℂ q u) (exteriorPower.ιMulti ℂ q v) =
      (Matrix.of fun a b => hermInner (1 : Matrix (Fin n) (Fin n) ℂ) (u a) (v b)).det := by
  let C : Matrix (Fin q) (Fin n) ℂ := fun a i => u a i
  let D : Matrix (Fin n) (Fin q) ℂ := fun i b => conj (v b i)
  have hCD : Matrix.of (fun a b => hermInner (1 : Matrix (Fin n) (Fin n) ℂ) (u a) (v b)) = C * D := by
    ext a b
    rw [Matrix.of_apply, Matrix.mul_apply, hermInner_one]
  rw [hCD, det_mul_eq_sum_multiIdx, exteriorPowerHermInner_eq_orthoInner]
  unfold orthoInner
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Fintype.sum_unique, coeff_exteriorPowerEquivFormFiber_ιMulti,
    coeff_exteriorPowerEquivFormFiber_ιMulti]
  congr 1
  have hD_tr : D.submatrix I.toTuple id =
      (Matrix.of fun b s => conj (v b (I.toTuple s))).transpose := by
    ext i b
    rfl
  have hconj_mat : Matrix.of (fun b s => conj (v b (I.toTuple s))) =
      (Matrix.of fun b s => v b (I.toTuple s)).map conj := by
    ext b s
    rfl
  rw [hD_tr, Matrix.det_transpose, hconj_mat, det_map_conj]

/-- Uniqueness of the induced Hermitian inner product on `⋀[ℂ]^q (Cn n)`: any sesquilinear form
agreeing with `det(⟨u_a, v_b⟩)` on decomposable wedges equals `exteriorPowerHermInner`. -/
theorem eq_exteriorPowerHermInner_of_ιMulti
    {ip : ⋀[ℂ]^q (Cn n) → ⋀[ℂ]^q (Cn n) → ℂ} (hip : IsExteriorPowerSesquilinear ip)
    (hdet : ∀ u v : Fin q → Cn n,
      ip (exteriorPower.ιMulti ℂ q u) (exteriorPower.ιMulti ℂ q v) =
        (Matrix.of fun a b => hermInner (1 : Matrix (Fin n) (Fin n) ℂ) (u a) (v b)).det)
    (F H : ⋀[ℂ]^q (Cn n)) :
    ip F H = exteriorPowerHermInner F H := by
  let e := exteriorPowerEquivFormFiber n q
  let ip' : FormFiber n q 0 → FormFiber n q 0 → ℂ := fun f h => ip (e.symm f) (e.symm h)
  have hip' : IsSesquilinearForm ip' :=
    ⟨fun f₁ f₂ h => by simp only [ip', map_add, hip.1],
     fun c f h => by simp only [ip', map_smul, hip.2.1],
     fun f h₁ h₂ => by simp only [ip', map_add, hip.2.2.1],
     fun c f h => by simp only [ip', map_smul, hip.2.2.2]⟩
  have hwedge : ∀ (I I' : MultiIdx n q) (K K' : MultiIdx n 0),
      ip' (wedgeBasisElem Cn.e I K) (wedgeBasisElem Cn.e I' K') =
        exteriorInner 1 (wedgeBasisElem Cn.e I K) (wedgeBasisElem Cn.e I' K') := by
    intro I I' K K'
    rw [Subsingleton.elim K default, Subsingleton.elim K' default,
      ← exteriorPowerEquivFormFiber_wedgePow Cn.e I,
      ← exteriorPowerEquivFormFiber_wedgePow Cn.e I']
    change ip (e.symm (e (wedgePow ℂ Cn.e I))) (e.symm (e (wedgePow ℂ Cn.e I'))) =
      exteriorPowerHermInner (wedgePow ℂ Cn.e I) (wedgePow ℂ Cn.e I')
    rw [e.symm_apply_apply, e.symm_apply_apply, wedgePow, wedgePow, hdet,
      exteriorPowerHermInner_ιMulti]
  have heq := sesquilinear_eq_of_eq_on_wedgeBasis hip' (isSesquilinearForm_exteriorInner 1)
    isDualCoframeAt_coord hwedge (e F) (e H)
  simpa [ip', exteriorPowerHermInner] using heq

/-- Equivalence between Mathlib's `Orthonormal ℂ w` on `Cn n` and `HermitianExterior`'s
`IsOrthonormalAt 1 w` and `IsOrthonormalCoframeAt 1 w`. -/
theorem hermInner_one_eq_inner_swap (x y : Cn n) :
    hermInner (1 : Matrix (Fin n) (Fin n) ℂ) x y = inner ℂ y x := by
  rw [hermInner_one, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [RCLike.inner_apply]

theorem isOrthonormalAt_one_iff_orthonormal {w : Fin n → Cn n} :
    IsOrthonormalAt (1 : Matrix (Fin n) (Fin n) ℂ) w ↔ Orthonormal ℂ w := by
  rw [orthonormal_iff_ite]
  constructor
  · intro h i j
    rw [← hermInner_one_eq_inner_swap, h j i]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  · intro h i j
    rw [hermInner_one_eq_inner_swap, h j i]
    by_cases hij : i = j <;> simp [hij, eq_comm]

theorem isOrthonormalCoframeAt_one_iff_orthonormal {w : Fin n → Cn n} :
    IsOrthonormalCoframeAt (1 : Matrix (Fin n) (Fin n) ℂ) w ↔ Orthonormal ℂ w := by
  rw [← isOrthonormalAt_one_iff_orthonormal]
  unfold IsOrthonormalCoframeAt covectorInner IsOrthonormalAt
  simp only [inv_one, Matrix.transpose_one]

/-- `ℂ`-basis of `Cn n` induced by any orthonormal `n`-tuple `w : Fin n → Cn n` (valid for all
`n : ℕ`, including `n = 0`, via `HermitianExterior.basisOfFrame`). -/
noncomputable def basisOfOrthonormalCn {w : Fin n → Cn n} (hw : Orthonormal ℂ w) :
    Module.Basis (Fin n) ℂ (Cn n) :=
  basisOfFrame (isOrthonormalAt_one_iff_orthonormal.mpr hw).det_frameMatrix_ne_zero

@[simp] theorem basisOfOrthonormalCn_apply {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    (i : Fin n) :
    basisOfOrthonormalCn hw i = w i :=
  basisOfFrame_apply _ i

@[simp] theorem coe_basisOfOrthonormalCn {w : Fin n → Cn n} (hw : Orthonormal ℂ w) :
    ⇑(basisOfOrthonormalCn hw) = w :=
  funext (basisOfOrthonormalCn_apply hw)

theorem dualBasis_basisOfOrthonormalCn_apply_basis {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    (i j : Fin n) :
    (basisOfOrthonormalCn hw).dualBasis i (w j) = if i = j then 1 else 0 := by
  rw [← basisOfOrthonormalCn_apply hw j, Module.Basis.dualBasis_apply_self]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Explicit Riesz representation of the dual basis `φ_m` of an orthonormal basis `w`:
`φ_m(v) = inner ℂ (w m) v = hermInner 1 v (w m)`. -/
theorem dualBasis_basisOfOrthonormalCn_apply {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    (m : Fin n) (v : Cn n) :
    (basisOfOrthonormalCn hw).dualBasis m v = inner ℂ (w m) v ∧
      (basisOfOrthonormalCn hw).dualBasis m v = hermInner (1 : Matrix (Fin n) (Fin n) ℂ) v (w m) := by
  let b := basisOfOrthonormalCn hw
  have hv : v = ∑ j : Fin n, b.repr v j • w j := by
    simpa [b] using (b.sum_repr v).symm
  have h1 : b.dualBasis m v = inner ℂ (w m) v := by
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, inner_smul_right, dualBasis_basisOfOrthonormalCn_apply_basis hw m j,
      orthonormal_iff_ite.mp hw m j]
  exact ⟨h1, h1.trans (hermInner_one_eq_inner_swap v (w m)).symm⟩

/-- Uniqueness of the dual basis `φ : Fin n → Module.Dual ℂ (Cn n)` for an orthonormal basis `w`. -/
theorem eq_dualBasis_of_apply_orthonormal {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    {φ : Fin n → Module.Dual ℂ (Cn n)}
    (hφ : ∀ i j : Fin n, φ i (w j) = if i = j then 1 else 0) (m : Fin n) :
    φ m = (basisOfOrthonormalCn hw).dualBasis m := by
  refine (basisOfOrthonormalCn hw).ext fun j => ?_
  rw [basisOfOrthonormalCn_apply hw j, hφ m j,
    dualBasis_basisOfOrthonormalCn_apply_basis hw m j]

/-- **Part (a) via `HermitianExterior`:** for any orthonormal basis `w : Fin n → Cn n` (`Orthonormal ℂ w`),
`{wedgePow ℂ w J}_{J : MultiIdx n q}` is an orthonormal `ℂ`-basis of `⋀[ℂ]^q (Cn n)` for the
induced Hermitian product `exteriorPowerHermInner`, with Parseval identity and Fourier expansion. -/
theorem isOrthonormalWedgePow_of_orthonormal {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    (J J' : MultiIdx n q) :
    exteriorPowerHermInner (wedgePow ℂ w J) (wedgePow ℂ w J') = if J = J' then 1 else 0 := by
  have hom : IsOrthonormalCoframeAt (1 : Matrix (Fin n) (Fin n) ℂ) w :=
    isOrthonormalCoframeAt_one_iff_orthonormal.mpr hw
  have hdual : IsDualCoframeAt (dualFrameAt w) w :=
    isDualCoframeAt_dualFrameAt hom.det_coframeMatrix_ne_zero
  have hL : IsOrthonormalAt (1 : Matrix (Fin n) (Fin n) ℂ) (dualFrameAt w) :=
    hom.isOrthonormalAt_of_dual (by simp) hdual
  have horth := isOrthonormalWedge_exteriorInner (p := q) (q := 0) hL hdual J J' default default
  simpa [exteriorPowerHermInner, exteriorPowerEquivFormFiber_wedgePow] using horth

theorem exteriorPowerHermInner_sum_wedgePow {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    (g h : MultiIdx n q → ℂ) :
    exteriorPowerHermInner
        (∑ J : MultiIdx n q, g J • wedgePow ℂ w J)
        (∑ J' : MultiIdx n q, h J' • wedgePow ℂ w J') =
      ∑ J : MultiIdx n q, g J * conj (h J) := by
  have hsesq := isExteriorPowerSesquilinear_exteriorPowerHermInner (n := n) (q := q)
  have hsumL : ∀ (s : Finset (MultiIdx n q)) (f : MultiIdx n q → ⋀[ℂ]^q (Cn n)) (H : ⋀[ℂ]^q (Cn n)),
      exteriorPowerHermInner (∑ x ∈ s, f x) H = ∑ x ∈ s, exteriorPowerHermInner (f x) H := by
    intro s f H
    induction s using Finset.induction_on with
    | empty =>
      have h0 := hsesq.2.1 0 0 H
      simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hsesq.1, ih]
  have hsumR : ∀ (F : ⋀[ℂ]^q (Cn n)) (s : Finset (MultiIdx n q)) (f : MultiIdx n q → ⋀[ℂ]^q (Cn n)),
      exteriorPowerHermInner F (∑ x ∈ s, f x) = ∑ x ∈ s, exteriorPowerHermInner F (f x) := by
    intro F s f
    induction s using Finset.induction_on with
    | empty =>
      have h0 := hsesq.2.2.2 0 F 0
      simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hsesq.2.2.1, ih]
  rw [hsumL]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hsesq.2.1, hsumR]
  rw [Fintype.sum_eq_single J]
  · rw [hsesq.2.2.2, isOrthonormalWedgePow_of_orthonormal hw J J]
    simp
  · intro J' hJ'
    rw [hsesq.2.2.2, isOrthonormalWedgePow_of_orthonormal hw J J']
    simp [Ne.symm hJ']

theorem exteriorPowerHermInner_wedgePow_right {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    (F : ⋀[ℂ]^q (Cn n)) (J : MultiIdx n q) :
    exteriorPowerHermInner F (wedgePow ℂ w J) =
      (exteriorPowerBasis (basisOfOrthonormalCn hw) q).repr F J := by
  let bq := exteriorPowerBasis (basisOfOrthonormalCn hw) q
  have hF : F = ∑ I : MultiIdx n q, bq.repr F I • wedgePow ℂ w I := by
    simpa [bq] using (bq.sum_repr F).symm
  have hJ : wedgePow ℂ w J = ∑ I' : MultiIdx n q, (if I' = J then (1 : ℂ) else 0) • wedgePow ℂ w I' := by
    rw [Fintype.sum_eq_single J (fun I' hI' => by simp [hI'])]
    simp
  conv_lhs => rw [hF, hJ]
  rw [exteriorPowerHermInner_sum_wedgePow hw]
  rw [Fintype.sum_eq_single J (fun I hI => by simp [hI])]
  simp [bq]

theorem eq_sum_exteriorPowerHermInner_wedgePow {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    (F : ⋀[ℂ]^q (Cn n)) :
    F = ∑ J : MultiIdx n q, exteriorPowerHermInner F (wedgePow ℂ w J) • wedgePow ℂ w J := by
  simp_rw [exteriorPowerHermInner_wedgePow_right hw F]
  simpa using ((exteriorPowerBasis (basisOfOrthonormalCn hw) q).sum_repr F).symm

theorem parseval_exteriorPowerHermInner {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    (F H : ⋀[ℂ]^q (Cn n)) :
    exteriorPowerHermInner F H =
      ∑ J : MultiIdx n q,
        exteriorPowerHermInner F (wedgePow ℂ w J) *
          conj (exteriorPowerHermInner H (wedgePow ℂ w J)) := by
  conv_lhs =>
    rw [eq_sum_exteriorPowerHermInner_wedgePow hw F, eq_sum_exteriorPowerHermInner_wedgePow hw H]
  exact exteriorPowerHermInner_sum_wedgePow hw _ _

/-- Bridge to `Catlin.FormFiber.prependHol`: for `f : FormFiber n q 0` representing coefficients in
`{w_J}`, contracting `∑_J f_{J, ∅} • w_J` by `φ_m` has `K`-coefficient `FormFiber.prependHol f m K default`. -/
theorem contractDeg_sum_formFiber_prependHol {w : Fin n → Cn n}
    {φ : Module.Dual ℂ (Cn n)} {m : Fin n}
    (hφ : ∀ j : Fin n, φ (w j) = if m = j then 1 else 0) (f : FormFiber n q 0) :
    contractDeg ℂ q φ (∑ J : MultiIdx n q, FormFiber.coeff f J default • wedgePow ℂ w J) =
      ∑ K : MultiIdx n (q - 1), FormFiber.prependHol f m K default • wedgePow ℂ w K :=
  contractDeg_sum_wedgePow_dual w hφ (fun J => FormFiber.coeff f J default)

end HermitianExteriorPowerCn

end Catlin.Standard.Algebra
