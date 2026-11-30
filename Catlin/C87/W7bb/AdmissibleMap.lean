import Mathlib
import Catlin.C84.W2a.Conventions
import Catlin.C87.W7a1.Notation
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Cited.W4PolyOpen

/-!
# Catlin.C87.W7bb.AdmissibleMap

Polynomial automorphisms of `ℂⁿ`, coordinate-tail dependence, maps admissible at level `k`, and
origin jet normal-form predicates `(PJ_m)`, `(LJ_m)`, `(P1)`, `(P2)` for Chapter W7bb
(Catlin 1987, §7 (II): Theorems 7.3 and 7.4, blueprint definition `c87:aux:W7b-admissible-map`):

* `IsHolPolyFn`, `IsHolPolyMap`, and `IsPolyAutomorphism`: holomorphic polynomial functions,
  holomorphic polynomial maps `ℂⁿ → ℂⁿ`, and polynomial automorphisms of `ℂⁿ` (with polynomial
  two-sided inverse), closed under identity, composition, inversion, linear maps, translations, and
  coordinate shears.
* `DependsOnTailFrom k g` and `IsUpperTriangularMap G`: coordinate-tail dependence on
  `(z_k, …, z_{n-1})` (`0`-based `k : Fin n`, bridged to `Catlin.C84.W2.DependsOnZFrom`), and
  upper-triangular maps (`c87:aux:W7b-tower` (TW2)(b), `c87:aux:W7b-jet-triangular`).
* `Catlin.C87.W7b.AdmissibleMap`: primary definition node `c87:aux:W7b-admissible-map` (maps
  admissible at level `k`), with identity, composition, inverse, level anti-monotonicity,
  coordinate-shear (`c87:aux:W7b-N1`, `c87:aux:W7b-N2`), and block-linear (`c87:aux:W7b-Gamma`)
  constructors.
* `SatisfiesPJ`, `SatisfiesLJ`, `SatisfiesP1`, `SatisfiesP2At`: pure-jet and Levi-jet vanishing
  predicates at `0 ∈ ℂⁿ` (`(PJ_m)` and `(LJ_m)` of `c87:aux:W7b-admissible-map`, `(P1)` and `(P2)`
  of `c87:aux:W7b-N2`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Holomorphic polynomial functions, maps, and polynomial automorphisms of `ℂⁿ` -/

/-- A function `g : ℂⁿ → ℂ` is a holomorphic polynomial function if `g = Poly.toFn p` for some
holomorphic formal polynomial `p : Poly (Fin n)` (`p.IsHolomorphic`). -/
def IsHolPolyFn {n : ℕ} (g : Cn n → ℂ) : Prop :=
  ∃ p : Poly (Fin n), p.IsHolomorphic ∧ g = Poly.toFn p

/-- A map `G : ℂⁿ → ℂⁿ` is a holomorphic polynomial map if each coordinate `z ↦ G z i` is a
holomorphic polynomial function (`c87:aux:W7b-CT-norm`, `c87:aux:W7b-admissible-map`). -/
def IsHolPolyMap {n : ℕ} (G : Cn n → Cn n) : Prop :=
  ∀ i : Fin n, IsHolPolyFn (fun z => G z i)

/-- `G : ℂⁿ → ℂⁿ` is a polynomial automorphism of `ℂⁿ`: `G` is a holomorphic polynomial map and
admits a two-sided inverse `GInv : ℂⁿ → ℂⁿ` that is also a holomorphic polynomial map
(`c87:aux:W7b-admissible-map`, `c87:aux:W7b-73-E`, `c87:aux:W7b-tower`). -/
def IsPolyAutomorphism {n : ℕ} (G : Cn n → Cn n) : Prop :=
  IsHolPolyMap G ∧
    ∃ GInv : Cn n → Cn n,
      IsHolPolyMap GInv ∧ Function.LeftInverse GInv G ∧ Function.RightInverse GInv G

section HolPolyAPI

variable {n : ℕ}

/-- Characterization: `g : ℂⁿ → ℂ` is a holomorphic polynomial function if and only if it is a
polynomial function in `(z, z̄)` (`Poly.IsPolyFn g`) and `ℂ`-differentiable on `ℂⁿ`. -/
theorem isHolPolyFn_iff_isPolyFn_and_differentiable {g : Cn n → ℂ} :
    IsHolPolyFn g ↔ Poly.IsPolyFn g ∧ Differentiable ℂ g := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Poly.isPolyFn_toFn p, hp.differentiable_toFn⟩
  · rintro ⟨⟨p, rfl⟩, hg⟩
    refine ⟨p, (Poly.isHolomorphic_iff_dzbar_toFn p).mpr fun j => funext fun z => ?_, rfl⟩
    exact dzbar_of_differentiableAt_complex (hg z) j

theorem IsHolPolyFn.isPolyFn {g : Cn n → ℂ} (hg : IsHolPolyFn g) : Poly.IsPolyFn g :=
  (isHolPolyFn_iff_isPolyFn_and_differentiable.mp hg).1

theorem IsHolPolyFn.differentiable {g : Cn n → ℂ} (hg : IsHolPolyFn g) : Differentiable ℂ g :=
  (isHolPolyFn_iff_isPolyFn_and_differentiable.mp hg).2

theorem IsHolPolyFn.contDiff {k : WithTop ℕ∞} {g : Cn n → ℂ} (hg : IsHolPolyFn g) :
    ContDiff ℝ k g := by
  rcases hg with ⟨p, _, rfl⟩
  exact Poly.contDiff_toFn_real p

theorem IsHolPolyFn.continuous {g : Cn n → ℂ} (hg : IsHolPolyFn g) : Continuous g :=
  hg.differentiable.continuous

theorem isHolPolyFn_const (c : ℂ) : IsHolPolyFn (fun _ : Cn n => c) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr ⟨Poly.isPolyFn_const c, differentiable_const c⟩

theorem isHolPolyFn_zero : IsHolPolyFn (0 : Cn n → ℂ) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr ⟨Poly.isPolyFn_zero, differentiable_const 0⟩

theorem isHolPolyFn_one : IsHolPolyFn (1 : Cn n → ℂ) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr ⟨Poly.isPolyFn_one, differentiable_const 1⟩

theorem isHolPolyFn_coord (j : Fin n) : IsHolPolyFn (fun z : Cn n => z j) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr
    ⟨Poly.isPolyFn_coord j, (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).differentiable⟩

theorem IsHolPolyFn.add {f g : Cn n → ℂ} (hf : IsHolPolyFn f) (hg : IsHolPolyFn g) :
    IsHolPolyFn (f + g) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr
    ⟨hf.isPolyFn.add hg.isPolyFn, hf.differentiable.add hg.differentiable⟩

theorem IsHolPolyFn.add_fn {f g : Cn n → ℂ} (hf : IsHolPolyFn f) (hg : IsHolPolyFn g) :
    IsHolPolyFn (fun z => f z + g z) :=
  hf.add hg

theorem IsHolPolyFn.sub {f g : Cn n → ℂ} (hf : IsHolPolyFn f) (hg : IsHolPolyFn g) :
    IsHolPolyFn (f - g) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr
    ⟨hf.isPolyFn.sub hg.isPolyFn, hf.differentiable.sub hg.differentiable⟩

theorem IsHolPolyFn.sub_fn {f g : Cn n → ℂ} (hf : IsHolPolyFn f) (hg : IsHolPolyFn g) :
    IsHolPolyFn (fun z => f z - g z) :=
  hf.sub hg

theorem IsHolPolyFn.neg {f : Cn n → ℂ} (hf : IsHolPolyFn f) : IsHolPolyFn (-f) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr
    ⟨hf.isPolyFn.neg, hf.differentiable.neg⟩

theorem IsHolPolyFn.neg_fn {f : Cn n → ℂ} (hf : IsHolPolyFn f) : IsHolPolyFn (fun z => -f z) :=
  hf.neg

theorem IsHolPolyFn.mul {f g : Cn n → ℂ} (hf : IsHolPolyFn f) (hg : IsHolPolyFn g) :
    IsHolPolyFn (f * g) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr
    ⟨hf.isPolyFn.mul hg.isPolyFn, hf.differentiable.mul hg.differentiable⟩

theorem IsHolPolyFn.mul_fn {f g : Cn n → ℂ} (hf : IsHolPolyFn f) (hg : IsHolPolyFn g) :
    IsHolPolyFn (fun z => f z * g z) :=
  hf.mul hg

theorem IsHolPolyFn.smul (c : ℂ) {f : Cn n → ℂ} (hf : IsHolPolyFn f) :
    IsHolPolyFn (c • f) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr
    ⟨hf.isPolyFn.smul c, hf.differentiable.const_smul c⟩

theorem IsHolPolyFn.pow {f : Cn n → ℂ} (hf : IsHolPolyFn f) (m : ℕ) :
    IsHolPolyFn (fun z => f z ^ m) := by
  induction m with
  | zero => simpa using isHolPolyFn_const (n := n) 1
  | succ m ih =>
    have hpow : (fun z => f z ^ (m + 1)) = fun z => f z ^ m * f z := by
      funext z; exact pow_succ (f z) m
    rw [hpow]
    exact ih.mul_fn hf

theorem IsHolPolyFn.finset_sum {ι : Type*} (s : Finset ι) {f : ι → Cn n → ℂ}
    (hf : ∀ i ∈ s, IsHolPolyFn (f i)) :
    IsHolPolyFn (fun z => ∑ i ∈ s, f i z) :=
  isHolPolyFn_iff_isPolyFn_and_differentiable.mpr
    ⟨Poly.IsPolyFn.finset_sum s fun i hi => (hf i hi).isPolyFn,
     fun z => DifferentiableAt.fun_sum fun i hi => (hf i hi).differentiable z⟩

theorem IsHolPolyFn.finset_prod {ι : Type*} (s : Finset ι) {f : ι → Cn n → ℂ}
    (hf : ∀ i ∈ s, IsHolPolyFn (f i)) :
    IsHolPolyFn (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHolPolyFn_const (n := n) 1
  | insert a s ha ih =>
    have hprod : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      funext z; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul_fn
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsHolPolyFn.dz (j : Fin n) {g : Cn n → ℂ} (hg : IsHolPolyFn g) :
    IsHolPolyFn (Catlin.dz j g) := by
  have hd : DifferentiableOn ℂ (Catlin.dz j g) Set.univ :=
    hg.differentiable.differentiableOn.dz_holomorphic isOpen_univ j
  exact isHolPolyFn_iff_isPolyFn_and_differentiable.mpr
    ⟨hg.isPolyFn.dz j, differentiableOn_univ.mp hd⟩

/-- Every holomorphic polynomial map `G : ℂⁿ → ℂⁿ` is globally `ℂ`-differentiable on `ℂⁿ`. -/
theorem IsHolPolyMap.differentiable {G : Cn n → Cn n} (hG : IsHolPolyMap G) :
    Differentiable ℂ G := by
  have hsum : G = fun z => ∑ j : Fin n, (G z j) • (Cn.e j : Cn n) :=
    funext fun z => Cn.eq_sum_smul_e (G z)
  rw [hsum]
  intro z
  exact DifferentiableAt.fun_sum fun j _ => ((hG j).differentiable z).smul_const (Cn.e j)

theorem IsHolPolyMap.contDiff {k : WithTop ℕ∞} {G : Cn n → Cn n} (hG : IsHolPolyMap G) :
    ContDiff ℝ k G := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_piLp (𝕜 := ℝ) 2).mpr fun j => (hG j).contDiff.contDiffOn

theorem IsHolPolyMap.continuous {G : Cn n → Cn n} (hG : IsHolPolyMap G) : Continuous G :=
  hG.differentiable.continuous

/-- Precomposition of a holomorphic polynomial function `g` with a holomorphic polynomial map `F`
is a holomorphic polynomial function. -/
theorem IsHolPolyFn.comp_holPolyMap {g : Cn n → ℂ} {F : Cn n → Cn n}
    (hg : IsHolPolyFn g) (hF : IsHolPolyMap F) :
    IsHolPolyFn (g ∘ F) := by
  rcases hg with ⟨p, hp, rfl⟩
  have hfn : (Poly.toFn p ∘ F) =
      fun z => ∑ d ∈ p.support, p.coeff d * ∏ j : Fin n, (F z j) ^ d (Sum.inl j) := by
    funext z
    exact hp.toFn_eq_sum_support (F z)
  rw [hfn]
  refine IsHolPolyFn.finset_sum p.support fun d _ => ?_
  exact (isHolPolyFn_const (p.coeff d)).mul_fn
    (IsHolPolyFn.finset_prod Finset.univ fun j _ => (hF j).pow (d (Sum.inl j)))

theorem IsHolPolyMap.id : IsHolPolyMap (id : Cn n → Cn n) :=
  fun i => isHolPolyFn_coord i

theorem IsHolPolyMap.fun_id : IsHolPolyMap (fun z : Cn n => z) :=
  IsHolPolyMap.id

theorem IsHolPolyMap.const (c : Cn n) : IsHolPolyMap (fun _ : Cn n => c) :=
  fun i => isHolPolyFn_const (c i)

theorem IsHolPolyMap.add {F G : Cn n → Cn n} (hF : IsHolPolyMap F) (hG : IsHolPolyMap G) :
    IsHolPolyMap (F + G) :=
  fun i => (hF i).add_fn (hG i)

theorem IsHolPolyMap.sub {F G : Cn n → Cn n} (hF : IsHolPolyMap F) (hG : IsHolPolyMap G) :
    IsHolPolyMap (F - G) :=
  fun i => (hF i).sub_fn (hG i)

theorem IsHolPolyMap.add_const {G : Cn n → Cn n} (hG : IsHolPolyMap G) (w₀ : Cn n) :
    IsHolPolyMap (fun z => G z + w₀) :=
  fun i => (hG i).add_fn (isHolPolyFn_const (w₀ i))

theorem IsHolPolyMap.sub_const {G : Cn n → Cn n} (hG : IsHolPolyMap G) (w₀ : Cn n) :
    IsHolPolyMap (fun z => G z - w₀) :=
  fun i => (hG i).sub_fn (isHolPolyFn_const (w₀ i))

/-- Composition of holomorphic polynomial maps is a holomorphic polynomial map. -/
theorem IsHolPolyMap.comp {F G : Cn n → Cn n} (hF : IsHolPolyMap F) (hG : IsHolPolyMap G) :
    IsHolPolyMap (F ∘ G) :=
  fun i => (hF i).comp_holPolyMap hG

/-- Every continuous `ℂ`-linear map `L : ℂⁿ →L[ℂ] ℂⁿ` is a holomorphic polynomial map. -/
theorem IsHolPolyMap.of_clm (L : Cn n →L[ℂ] Cn n) : IsHolPolyMap L := by
  intro i
  have hlin : (fun z : Cn n => L z i) =
      fun z => ∑ j : Fin n, z j * L (Cn.e j) i := by
    funext z
    change (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ) (L z) = _
    conv_lhs => rw [Cn.eq_sum_smul_e z]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    rfl
  rw [hlin]
  exact IsHolPolyFn.finset_sum Finset.univ fun j _ =>
    (isHolPolyFn_coord j).mul_fn (isHolPolyFn_const _)

/-- Diagonal scaling `z ↦ (c_j z_j)_j` is a holomorphic polynomial map (`Φ` and `Δ_κ`). -/
theorem IsHolPolyMap.diag (c : Fin n → ℂ) :
    IsHolPolyMap (fun z : Cn n => Cn.mk fun j => c j * z j) :=
  fun j => (isHolPolyFn_const (c j)).mul_fn (isHolPolyFn_coord j)

theorem IsPolyAutomorphism.isHolPolyMap {G : Cn n → Cn n} (hG : IsPolyAutomorphism G) :
    IsHolPolyMap G := hG.1

theorem IsPolyAutomorphism.differentiable {G : Cn n → Cn n} (hG : IsPolyAutomorphism G) :
    Differentiable ℂ G := hG.1.differentiable

theorem IsPolyAutomorphism.contDiff {k : WithTop ℕ∞} {G : Cn n → Cn n}
    (hG : IsPolyAutomorphism G) : ContDiff ℝ k G := hG.1.contDiff

theorem IsPolyAutomorphism.continuous {G : Cn n → Cn n} (hG : IsPolyAutomorphism G) :
    Continuous G := hG.1.continuous

theorem IsPolyAutomorphism.bijective {G : Cn n → Cn n} (hG : IsPolyAutomorphism G) :
    Function.Bijective G := by
  obtain ⟨_, GInv, _, hL, hR⟩ := hG
  exact ⟨hL.injective, hR.surjective⟩

/-- Every polynomial automorphism of `ℂⁿ` is a global biholomorphism of `ℂⁿ`. -/
theorem IsPolyAutomorphism.isBiholomorphOn_univ {G : Cn n → Cn n} (hG : IsPolyAutomorphism G) :
    IsBiholomorphOn G Set.univ Set.univ := by
  obtain ⟨hGM, GInv, hGInvM, hL, hR⟩ := hG
  exact ⟨isOpen_univ, isOpen_univ, hGM.differentiable.differentiableOn, Set.mapsTo_univ _ _,
    GInv, hGInvM.differentiable.differentiableOn, Set.mapsTo_univ _ _,
    fun w _ => hL w, fun z _ => hR z⟩

theorem IsPolyAutomorphism.of_inv {G GInv : Cn n → Cn n}
    (hG : IsHolPolyMap G) (hGInv : IsHolPolyMap GInv)
    (hL : Function.LeftInverse GInv G) (hR : Function.RightInverse GInv G) :
    IsPolyAutomorphism G :=
  ⟨hG, GInv, hGInv, hL, hR⟩

theorem IsPolyAutomorphism.id : IsPolyAutomorphism (_root_.id : Cn n → Cn n) :=
  ⟨IsHolPolyMap.id, _root_.id, IsHolPolyMap.id, fun _ => rfl, fun _ => rfl⟩

theorem IsPolyAutomorphism.fun_id : IsPolyAutomorphism (fun z : Cn n => z) :=
  IsPolyAutomorphism.id

theorem IsPolyAutomorphism.comp {F G : Cn n → Cn n}
    (hF : IsPolyAutomorphism F) (hG : IsPolyAutomorphism G) :
    IsPolyAutomorphism (F ∘ G) := by
  obtain ⟨hFM, FInv, hFInvM, hFL, hFR⟩ := hF
  obtain ⟨hGM, GInv, hGInvM, hGL, hGR⟩ := hG
  refine ⟨hFM.comp hGM, GInv ∘ FInv, hGInvM.comp hFInvM, fun z => ?_, fun z => ?_⟩
  · simp [Function.comp_apply, hFL (G z), hGL z]
  · simp [Function.comp_apply, hGR (FInv z), hFR z]

/-- Any left inverse of a polynomial automorphism `G` coincides with its polynomial inverse and is
itself a polynomial automorphism. -/
theorem IsPolyAutomorphism.inv_of_leftInv {G H : Cn n → Cn n}
    (hG : IsPolyAutomorphism G) (hL : Function.LeftInverse H G) :
    IsPolyAutomorphism H ∧ Function.RightInverse H G := by
  obtain ⟨hGM, GInv, hGInvM, _, hGR⟩ := hG
  have hHG : H = GInv := by
    funext w
    calc H w = H (G (GInv w)) := by rw [hGR w]
      _ = GInv w := hL (GInv w)
  subst hHG
  exact ⟨⟨hGInvM, G, hGM, hGR, hL⟩, hGR⟩

/-- Every continuous `ℂ`-linear equivalence `e : ℂⁿ ≃L[ℂ] ℂⁿ` is a polynomial automorphism. -/
theorem IsPolyAutomorphism.of_cle (e : Cn n ≃L[ℂ] Cn n) :
    IsPolyAutomorphism e :=
  ⟨IsHolPolyMap.of_clm e.toContinuousLinearMap,
   e.symm, IsHolPolyMap.of_clm e.symm.toContinuousLinearMap,
   e.symm_apply_apply, e.apply_symm_apply⟩

/-- Translation `τ_{w₀}(z) = z + w₀` is a polynomial automorphism (`c87:aux:W7b-renormalize`). -/
theorem IsPolyAutomorphism.add_const (w₀ : Cn n) :
    IsPolyAutomorphism (fun z : Cn n => z + w₀) :=
  ⟨IsHolPolyMap.id.add_const w₀, fun z => z - w₀, IsHolPolyMap.id.sub_const w₀,
   fun z => add_sub_cancel_right z w₀, fun z => sub_add_cancel z w₀⟩

/-- Diagonal scaling `z ↦ (c_j z_j)_j` with `∀ j, c_j ≠ 0` is a polynomial automorphism (`Φ`, `Δ_κ`). -/
theorem IsPolyAutomorphism.diag {c : Fin n → ℂ} (hc : ∀ j : Fin n, c j ≠ 0) :
    IsPolyAutomorphism (fun z : Cn n => Cn.mk fun j => c j * z j) := by
  refine ⟨IsHolPolyMap.diag c, fun z => Cn.mk fun j => (c j)⁻¹ * z j,
    IsHolPolyMap.diag (fun j => (c j)⁻¹), fun z => ?_, fun z => ?_⟩
  · apply Cn.ext; intro j; simp [inv_mul_cancel_left₀ (hc j)]
  · apply Cn.ext; intro j; simp [mul_inv_cancel_left₀ (hc j)]

end HolPolyAPI

/-! ### 2. Tail coordinate dependence and upper-triangular maps -/

/-- `g : ℂⁿ → ℂ` depends only on the tail coordinates `(z_k, …, z_{n-1})` (`k ≤ i`, corresponding
to `(z_k, …, z_n)` in 1-based indexing). -/
def DependsOnTailFrom {n : ℕ} (k : Fin n) (g : Cn n → ℂ) : Prop :=
  ∀ z w : Cn n, (∀ i : Fin n, k ≤ i → z i = w i) → g z = g w

/-- `G : ℂⁿ → ℂⁿ` is upper-triangular: for every `m`, `z ↦ G z m` depends only on
`(z_m, …, z_{n-1})` (`c87:aux:W7b-tower` (TW2)(b), `c87:aux:W7b-jet-triangular`). -/
def IsUpperTriangularMap {n : ℕ} (G : Cn n → Cn n) : Prop :=
  ∀ m : Fin n, DependsOnTailFrom m (fun z => G z m)

section TailDepAPI

variable {n : ℕ}

theorem dependsOnTailFrom_const (k : Fin n) (c : ℂ) :
    DependsOnTailFrom k (fun _ : Cn n => c) :=
  fun _ _ _ => rfl

theorem dependsOnTailFrom_coord {k j : Fin n} (hkj : k ≤ j) :
    DependsOnTailFrom k (fun z : Cn n => z j) :=
  fun _ _ h => h j hkj

theorem DependsOnTailFrom.mono_level {k₁ k₂ : Fin n} (hk : k₁ ≤ k₂)
    {g : Cn n → ℂ} (hg : DependsOnTailFrom k₂ g) :
    DependsOnTailFrom k₁ g :=
  fun z w h => hg z w fun i hi => h i (hk.trans hi)

theorem DependsOnTailFrom.add {k : Fin n} {f g : Cn n → ℂ}
    (hf : DependsOnTailFrom k f) (hg : DependsOnTailFrom k g) :
    DependsOnTailFrom k (fun z => f z + g z) :=
  fun z w h => by dsimp only; rw [hf z w h, hg z w h]

theorem DependsOnTailFrom.sub {k : Fin n} {f g : Cn n → ℂ}
    (hf : DependsOnTailFrom k f) (hg : DependsOnTailFrom k g) :
    DependsOnTailFrom k (fun z => f z - g z) :=
  fun z w h => by dsimp only; rw [hf z w h, hg z w h]

theorem DependsOnTailFrom.mul {k : Fin n} {f g : Cn n → ℂ}
    (hf : DependsOnTailFrom k f) (hg : DependsOnTailFrom k g) :
    DependsOnTailFrom k (fun z => f z * g z) :=
  fun z w h => by dsimp only; rw [hf z w h, hg z w h]

theorem DependsOnTailFrom.dz_zero_of_lt {k s : Fin n} (hsk : s < k)
    {g : Cn n → ℂ} (hg : DependsOnTailFrom k g) (z : Cn n) :
    dz s g z = 0 := by
  refine congrFun (Catlin.dz_eq_zero_of_indep fun y c => hg _ _ fun i hi => ?_) z
  have his : i ≠ s := (lt_of_lt_of_le hsk hi).ne'
  simp [his]

/-- Bridge to `Catlin.C84.W2.DependsOnZFrom` on formal polynomials `p : Poly (Fin n)`:
`Poly.toFn p` satisfies `DependsOnTailFrom k` if and only if `p` satisfies
`C84.W2.DependsOnZFrom k.val`. -/
theorem dependsOnTailFrom_toFn_iff_dependsOnZFrom (k : Fin n) (p : Poly (Fin n)) :
    DependsOnTailFrom k (Poly.toFn p) ↔ C84.W2.DependsOnZFrom k.val p := by
  constructor
  · intro h α β hc i hi
    have hlt : i < k := not_le.mp hi
    have hind : ∀ (z : Cn n) (c : ℂ), Poly.toFn p (z + c • Cn.e i) = Poly.toFn p z :=
      fun z c => h _ _ fun j hj => by
        have hji : j ≠ i := (lt_of_lt_of_le hlt hj).ne'
        simp [hji]
    exact Poly.zcoeff_eq_zero_of_toFn_indep hind hc
  · intro hp z w hzw
    let S : Set (Fin n) := {i : Fin n | k.val ≤ i.val}
    have hproj : C84.W2.projCoords S z = C84.W2.projCoords S w := by
      apply Cn.ext
      intro i
      by_cases hi : i ∈ S
      · have hki : k ≤ i := hi
        simp [C84.W2.projCoords_apply, hi, hzw i hki]
      · simp [C84.W2.projCoords_apply, hi]
    rw [← hp.toFn_projCoords z, ← hp.toFn_projCoords w, hproj]

theorem IsUpperTriangularMap.id : IsUpperTriangularMap (_root_.id : Cn n → Cn n) :=
  fun _ => dependsOnTailFrom_coord le_rfl

theorem IsUpperTriangularMap.add_const (w₀ : Cn n) :
    IsUpperTriangularMap (fun z : Cn n => z + w₀) :=
  fun m => (dependsOnTailFrom_coord le_rfl).add (dependsOnTailFrom_const m (w₀ m))

theorem IsUpperTriangularMap.sub_const (w₀ : Cn n) :
    IsUpperTriangularMap (fun z : Cn n => z - w₀) :=
  fun m => (dependsOnTailFrom_coord le_rfl).sub (dependsOnTailFrom_const m (w₀ m))

theorem IsUpperTriangularMap.comp {F G : Cn n → Cn n}
    (hF : IsUpperTriangularMap F) (hG : IsUpperTriangularMap G) :
    IsUpperTriangularMap (F ∘ G) :=
  fun m z w h => hF m (G z) (G w) fun i hi =>
    hG i z w fun j hj => h j (hi.trans hj)

end TailDepAPI

/-! ### 3. Primary definition `AdmissibleMap` (`c87:aux:W7b-admissible-map`) -/

/-- [c87:aux:W7b-admissible-map] A polynomial automorphism `G : ℂⁿ → ℂⁿ` with `G 0 = 0` is
admissible at level `k` (`k : Fin n`, corresponding to `1 ≤ k ≤ n` in 1-based indexing) if
`G z j = z j` for all `j < k` and `z ↦ G z j` depends only on `(z_k, …, z_{n-1})` for all `k ≤ j`
(Catlin 1987, §7, Definition 31.3). -/
structure AdmissibleMap {n : ℕ} (k : Fin n) (G : Cn n → Cn n) : Prop where
  /-- `G` is a holomorphic polynomial automorphism of `ℂⁿ` (with polynomial two-sided inverse). -/
  isPolyAutomorphism : IsPolyAutomorphism G
  /-- `G` fixes the origin: `G 0 = 0`. -/
  map_zero : G 0 = 0
  /-- Coordinates strictly before `k` are fixed: `G_j(z) = z_j` for `j < k`. -/
  fix_lt : ∀ (j : Fin n) (z : Cn n), j < k → G z j = z j
  /-- Coordinates from `k` onward depend only on `(z_k, …, z_{n-1})`. -/
  tail_dep : ∀ j : Fin n, k ≤ j → DependsOnTailFrom k (fun z => G z j)

section AdmissibleMapAPI

variable {n : ℕ}

theorem AdmissibleMap.isHolPolyMap {k : Fin n} {G : Cn n → Cn n} (hG : AdmissibleMap k G) :
    IsHolPolyMap G :=
  hG.isPolyAutomorphism.isHolPolyMap

theorem AdmissibleMap.differentiable {k : Fin n} {G : Cn n → Cn n} (hG : AdmissibleMap k G) :
    Differentiable ℂ G :=
  hG.isPolyAutomorphism.differentiable

theorem AdmissibleMap.contDiff {r : WithTop ℕ∞} {k : Fin n} {G : Cn n → Cn n}
    (hG : AdmissibleMap k G) : ContDiff ℝ r G :=
  hG.isPolyAutomorphism.contDiff

theorem AdmissibleMap.isBiholomorphOn_univ {k : Fin n} {G : Cn n → Cn n}
    (hG : AdmissibleMap k G) : IsBiholomorphOn G Set.univ Set.univ :=
  hG.isPolyAutomorphism.isBiholomorphOn_univ

/-- The identity map is admissible at every level `k : Fin n`. -/
theorem AdmissibleMap.id (k : Fin n) : AdmissibleMap k (id : Cn n → Cn n) where
  isPolyAutomorphism := IsPolyAutomorphism.id
  map_zero := rfl
  fix_lt := fun _ _ _ => rfl
  tail_dep := fun _ hkj => dependsOnTailFrom_coord hkj

theorem AdmissibleMap.fun_id (k : Fin n) : AdmissibleMap k (fun z : Cn n => z) :=
  AdmissibleMap.id k

/-- Level anti-monotonicity: if `G` is admissible at level `k₂` and `k₁ ≤ k₂`, then `G` is also
admissible at level `k₁`. -/
theorem AdmissibleMap.mono_level {k₁ k₂ : Fin n} (hk : k₁ ≤ k₂)
    {G : Cn n → Cn n} (hG : AdmissibleMap k₂ G) :
    AdmissibleMap k₁ G where
  isPolyAutomorphism := hG.isPolyAutomorphism
  map_zero := hG.map_zero
  fix_lt := fun j z hj => hG.fix_lt j z (lt_of_lt_of_le hj hk)
  tail_dep := fun j hj z w hzw => by
    dsimp only
    by_cases hjk₂ : j < k₂
    · rw [hG.fix_lt j z hjk₂, hG.fix_lt j w hjk₂]
      exact hzw j hj
    · exact hG.tail_dep j (not_lt.mp hjk₂) z w fun i hi => hzw i (hk.trans hi)

/-- Composition of two maps admissible at level `k` is admissible at level `k`
(`c87:aux:W7b-73-E` Step 2: `G = Γ ∘ χ`). -/
theorem AdmissibleMap.comp {k : Fin n} {F G : Cn n → Cn n}
    (hF : AdmissibleMap k F) (hG : AdmissibleMap k G) :
    AdmissibleMap k (F ∘ G) where
  isPolyAutomorphism := hF.isPolyAutomorphism.comp hG.isPolyAutomorphism
  map_zero := by simp [Function.comp_apply, hG.map_zero, hF.map_zero]
  fix_lt := fun j z hj => by
    simp only [Function.comp_apply]
    rw [hF.fix_lt j (G z) hj, hG.fix_lt j z hj]
  tail_dep := fun j hj z w hzw =>
    hF.tail_dep j hj (G z) (G w) fun i hi => hG.tail_dep i hi z w hzw

/-- Any left inverse `H` of a map `G` admissible at level `k` is also admissible at level `k`. -/
theorem AdmissibleMap.inv_of_leftInv {k : Fin n} {G H : Cn n → Cn n}
    (hG : AdmissibleMap k G) (hL : Function.LeftInverse H G) :
    AdmissibleMap k H := by
  obtain ⟨hH_aut, hR⟩ := hG.isPolyAutomorphism.inv_of_leftInv hL
  refine
    { isPolyAutomorphism := hH_aut
      map_zero := by calc H 0 = H (G 0) := by rw [hG.map_zero]
        _ = 0 := hL 0
      fix_lt := fun j w hj => by
        have h := congrArg (fun v : Cn n => v j) (hR w)
        simpa [hG.fix_lt j (H w) hj] using h
      tail_dep := fun j hj w₁ w₂ hw => ?_ }
  let u₁ : Cn n := H w₁
  let u₂ : Cn n := H w₂
  let u₁' : Cn n := Cn.mk fun i => if i < k then w₂ i else u₁ i
  have hGu₁' : G u₁' = w₂ := by
    apply Cn.ext
    intro i
    by_cases hik : i < k
    · rw [hG.fix_lt i u₁' hik]
      simp [u₁', hik]
    · have hki : k ≤ i := not_lt.mp hik
      have hdep : G u₁' i = G u₁ i :=
        hG.tail_dep i hki u₁' u₁ fun m hkm => by
          have hnm : ¬ m < k := not_lt.mpr hkm
          simp [u₁', hnm]
      rw [hdep]
      calc G (H w₁) i = w₁ i := by rw [hR w₁]
        _ = w₂ i := hw i hki
  have hu_eq : u₁' = u₂ := by
    calc u₁' = H (G u₁') := (hL u₁').symm
      _ = H w₂ := by rw [hGu₁']
  have hj_eq := congrArg (fun v : Cn n => v j) hu_eq
  have hnj : ¬ j < k := not_lt.mpr hj
  simpa [u₁', u₁, u₂, hnj] using hj_eq

/-- Partial derivatives of an admissible map at level `k`: for `s < k`,
`∂_{z_s} G_j(z) = δ_{js}` (`c87:aux:W7b-shear` Step 1, Step 5). -/
theorem AdmissibleMap.dz_of_lt {k j s : Fin n} {G : Cn n → Cn n}
    (hG : AdmissibleMap k G) (hs : s < k) (z : Cn n) :
    dz s (fun w => G w j) z = if j = s then 1 else 0 := by
  by_cases hjk : j < k
  · have hfn : (fun w : Cn n => G w j) = fun w => w j :=
      funext fun w => hG.fix_lt j w hjk
    have hlin : (fun w : Cn n => w j) = (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ) := rfl
    rw [hfn, hlin,
      dz_of_differentiableAt_complex (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).differentiableAt,
      ContinuousLinearMap.fderiv]
    simp
  · have hkj : k ≤ j := not_lt.mp hjk
    have hne : j ≠ s := (lt_of_lt_of_le hs hkj).ne'
    simp only [hne, ↓reduceIte]
    exact (hG.tail_dep j hkj).dz_zero_of_lt hs z

/-- Coordinate shear map `χ_j(z) = z_j` (`j ≠ k`), `χ_k(z) = a z_k + h(z)` used in
`c87:aux:W7b-N1` and `c87:aux:W7b-N2`. -/
noncomputable def coordShear (k : Fin n) (a : ℂ) (h : Cn n → ℂ) (z : Cn n) : Cn n :=
  Cn.mk fun j => if j = k then a * z k + h z else z j

/-- Explicit inverse `χ⁻¹_j(w) = w_j` (`j ≠ k`), `χ⁻¹_k(w) = a⁻¹ (w_k - h(w))` of `coordShear`. -/
noncomputable def coordShearInv (k : Fin n) (a : ℂ) (h : Cn n → ℂ) (w : Cn n) : Cn n :=
  Cn.mk fun j => if j = k then a⁻¹ * (w k - h w) else w j

@[simp] theorem coordShear_apply_self (k : Fin n) (a : ℂ) (h : Cn n → ℂ) (z : Cn n) :
    coordShear k a h z k = a * z k + h z := by
  simp [coordShear]

theorem coordShear_apply_ne {k j : Fin n} (hjk : j ≠ k) (a : ℂ) (h : Cn n → ℂ) (z : Cn n) :
    coordShear k a h z j = z j := by
  simp [coordShear, hjk]

@[simp] theorem coordShearInv_apply_self (k : Fin n) (a : ℂ) (h : Cn n → ℂ) (w : Cn n) :
    coordShearInv k a h w k = a⁻¹ * (w k - h w) := by
  simp [coordShearInv]

theorem coordShearInv_apply_ne {k j : Fin n} (hjk : j ≠ k) (a : ℂ) (h : Cn n → ℂ) (w : Cn n) :
    coordShearInv k a h w j = w j := by
  simp [coordShearInv, hjk]

theorem coordShear_leftInv (k : Fin n) {a : ℂ} (ha : a ≠ 0) {h : Cn n → ℂ}
    (hh_strict : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → h z = h w) :
    Function.LeftInverse (coordShearInv k a h) (coordShear k a h) := by
  intro z
  have hh_eq : h (coordShear k a h z) = h z :=
    hh_strict _ _ fun i hi => coordShear_apply_ne hi.ne' a h z
  apply Cn.ext
  intro j
  by_cases hjk : j = k
  · subst hjk
    rw [coordShearInv_apply_self, hh_eq, coordShear_apply_self]
    simp [ha]
  · rw [coordShearInv_apply_ne hjk, coordShear_apply_ne hjk]

theorem coordShear_rightInv (k : Fin n) {a : ℂ} (ha : a ≠ 0) {h : Cn n → ℂ}
    (hh_strict : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → h z = h w) :
    Function.RightInverse (coordShearInv k a h) (coordShear k a h) := by
  intro w
  have hh_eq : h (coordShearInv k a h w) = h w :=
    hh_strict _ _ fun i hi => coordShearInv_apply_ne hi.ne' a h w
  apply Cn.ext
  intro j
  by_cases hjk : j = k
  · subst hjk
    rw [coordShear_apply_self, hh_eq, coordShearInv_apply_self, mul_inv_cancel_left₀ ha]
    ring
  · rw [coordShear_apply_ne hjk, coordShearInv_apply_ne hjk]

theorem isHolPolyMap_coordShear (k : Fin n) (a : ℂ) {h : Cn n → ℂ} (hh : IsHolPolyFn h) :
    IsHolPolyMap (coordShear k a h) := by
  intro j
  by_cases hjk : j = k
  · subst hjk
    have heq : (fun z => coordShear j a h z j) = fun z => a * z j + h z :=
      funext fun z => coordShear_apply_self j a h z
    rw [heq]
    exact ((isHolPolyFn_const a).mul_fn (isHolPolyFn_coord j)).add_fn hh
  · have heq : (fun z => coordShear k a h z j) = fun z => z j :=
      funext fun z => coordShear_apply_ne hjk a h z
    rw [heq]
    exact isHolPolyFn_coord j

theorem isHolPolyMap_coordShearInv (k : Fin n) (a : ℂ) {h : Cn n → ℂ} (hh : IsHolPolyFn h) :
    IsHolPolyMap (coordShearInv k a h) := by
  intro j
  by_cases hjk : j = k
  · subst hjk
    have heq : (fun w => coordShearInv j a h w j) = fun w => a⁻¹ * (w j - h w) :=
      funext fun w => coordShearInv_apply_self j a h w
    rw [heq]
    exact (isHolPolyFn_const a⁻¹).mul_fn ((isHolPolyFn_coord j).sub_fn hh)
  · have heq : (fun w => coordShearInv k a h w j) = fun w => w j :=
      funext fun w => coordShearInv_apply_ne hjk a h w
    rw [heq]
    exact isHolPolyFn_coord j

/-- Every coordinate shear `χ_k(z) = a z_k + h(z_{k+1}, …, z_{n-1})` with `a ≠ 0`, `h` a
holomorphic polynomial, and `h(0) = 0` is admissible at level `k` and upper-triangular
(`c87:aux:W7b-N1`, `c87:aux:W7b-N2`). -/
theorem AdmissibleMap.coordShear (k : Fin n) {a : ℂ} (ha : a ≠ 0) {h : Cn n → ℂ}
    (hh_poly : IsHolPolyFn h) (hh_zero : h 0 = 0)
    (hh_strict : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → h z = h w) :
    AdmissibleMap k (W7b.coordShear k a h) ∧
    AdmissibleMap k (W7b.coordShearInv k a h) ∧
    IsUpperTriangularMap (W7b.coordShear k a h) := by
  have hL := coordShear_leftInv k ha hh_strict
  have hR := coordShear_rightInv k ha hh_strict
  have hadm : AdmissibleMap k (W7b.coordShear k a h) :=
    { isPolyAutomorphism :=
        IsPolyAutomorphism.of_inv (isHolPolyMap_coordShear k a hh_poly)
          (isHolPolyMap_coordShearInv k a hh_poly) hL hR
      map_zero := by
        apply Cn.ext; intro j
        simp [W7b.coordShear, hh_zero]
      fix_lt := fun j z hj => coordShear_apply_ne hj.ne a h z
      tail_dep := fun j hj z w hzw => by
        dsimp only
        by_cases hjk : j = k
        · subst hjk
          simp only [coordShear_apply_self]
          rw [hzw j le_rfl, hh_strict z w fun i hi => hzw i hi.le]
        · rw [coordShear_apply_ne hjk, coordShear_apply_ne hjk]
          exact hzw j hj }
  refine ⟨hadm, hadm.inv_of_leftInv hL, fun m z w hzw => ?_⟩
  dsimp only
  by_cases hmk : m = k
  · subst hmk
    simp only [coordShear_apply_self]
    rw [hzw m le_rfl, hh_strict z w fun i hi => hzw i hi.le]
  · rw [coordShear_apply_ne hmk, coordShear_apply_ne hmk]
    exact hzw m le_rfl

/-- Block-linear tail map `Γ(z) = (z_0, …, z_{k-1}, A z_tail)` for `A ∈ M_{n-k}(ℂ)`
(`c87:aux:W7b-Gamma`). -/
noncomputable def tailLinear (k : Fin n)
    (A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) (z : Cn n) : Cn n :=
  Cn.mk fun j =>
    if hj : k ≤ j then ∑ m : {i : Fin n // k ≤ i}, A ⟨j, hj⟩ m * z m.1 else z j

theorem isHolPolyMap_tailLinear (k : Fin n)
    (A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) :
    IsHolPolyMap (tailLinear k A) := by
  intro j
  by_cases hj : k ≤ j
  · have heq : (fun z => tailLinear k A z j) =
        fun z => ∑ m : {i : Fin n // k ≤ i}, A ⟨j, hj⟩ m * z m.1 := by
      funext z; simp [tailLinear, hj]
    rw [heq]
    exact IsHolPolyFn.finset_sum Finset.univ fun m _ =>
      (isHolPolyFn_const _).mul_fn (isHolPolyFn_coord m.1)
  · have heq : (fun z => tailLinear k A z j) = fun z => z j := by
      funext z; simp [tailLinear, hj]
    rw [heq]
    exact isHolPolyFn_coord j

theorem tailLinear_comp (k : Fin n)
    (A B : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) :
    tailLinear k A ∘ tailLinear k B = tailLinear k (A * B) := by
  funext z
  apply Cn.ext
  intro j
  by_cases hj : k ≤ j
  · simp only [Function.comp_apply, tailLinear, Cn.mk_apply, hj, ↓reduceDIte, Matrix.mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [l.2, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  · simp [Function.comp_apply, tailLinear, hj]

@[simp] theorem tailLinear_one (k : Fin n) :
    tailLinear k (1 : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) = id := by
  funext z
  apply Cn.ext
  intro j
  by_cases hj : k ≤ j
  · simp [tailLinear, Matrix.one_apply]
  · simp [tailLinear, hj]

/-- Every invertible block-linear tail map `tailLinear k A` (`IsUnit A`) is admissible at level `k`
(`c87:aux:W7b-Gamma`). -/
theorem AdmissibleMap.tailLinear_of_isUnit (k : Fin n)
    {A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ} (hA : IsUnit A) :
    AdmissibleMap k (W7b.tailLinear k A) := by
  obtain ⟨u, rfl⟩ := hA
  have hL : Function.LeftInverse (W7b.tailLinear k ↑u⁻¹) (W7b.tailLinear k ↑u) := fun z => by
    change (W7b.tailLinear k ↑u⁻¹ ∘ W7b.tailLinear k ↑u) z = z
    rw [tailLinear_comp, Units.inv_mul, tailLinear_one]; rfl
  have hR : Function.RightInverse (W7b.tailLinear k ↑u⁻¹) (W7b.tailLinear k ↑u) := fun z => by
    change (W7b.tailLinear k ↑u ∘ W7b.tailLinear k ↑u⁻¹) z = z
    rw [tailLinear_comp, Units.mul_inv, tailLinear_one]; rfl
  refine
    { isPolyAutomorphism :=
        IsPolyAutomorphism.of_inv (isHolPolyMap_tailLinear k ↑u)
          (isHolPolyMap_tailLinear k ↑u⁻¹) hL hR
      map_zero := by
        apply Cn.ext; intro j
        simp [W7b.tailLinear]
      fix_lt := fun j z hj => by
        have hnj : ¬ k ≤ j := not_le.mpr hj
        simp [W7b.tailLinear, hnj]
      tail_dep := fun j hj z w hzw => by
        simp only [W7b.tailLinear, Cn.mk_apply, hj, ↓reduceDIte]
        exact Finset.sum_congr rfl fun m _ => by rw [hzw m.1 m.2] }

end AdmissibleMapAPI

/-! ### 4. Origin pure-jet and Levi-jet predicates `(PJ_m)`, `(LJ_m)`, `(P1)`, `(P2)` -/

/-- Pure holomorphic jet vanishing `(PJ_m)` of order `T` at `0 ∈ ℂⁿ` (`m : Fin n`, `1 ≤ m ≤ n` in
1-based indexing, Definition `c87:aux:W7b-admissible-map`):
`D^α f(0) = 0` for all `1 ≤ |α| ≤ T` with `α_0 = ⋯ = α_m = 0`. -/
def SatisfiesPJ {n : ℕ} (T : ℕ) (m : Fin n) (f : Cn n → ℝ) : Prop :=
  ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
    (∀ i : Fin n, i ≤ m → α i = 0) → wirt α 0 (cplx f) 0 = 0

/-- Levi-jet vanishing `(LJ_m)` of order `T - 1` at `0 ∈ ℂⁿ` (`m : Fin n`, `1 ≤ m ≤ n` in 1-based
indexing, Definition `c87:aux:W7b-admissible-map`):
`D^α ∂_{z̄_m} f(0) = 0` for all `1 ≤ |α| ≤ T - 1` with `α_0 = ⋯ = α_m = 0`. -/
def SatisfiesLJ {n : ℕ} (T : ℕ) (m : Fin n) (f : Cn n → ℝ) : Prop :=
  ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T - 1 →
    (∀ i : Fin n, i ≤ m → α i = 0) → wirt α 0 (dzbar m (cplx f)) 0 = 0

/-- Condition `(P1)` of `c87:aux:W7b-N2` and `c87:aux:W7b-case-l2`:
`f(0) = 0`, `∂_{z_1} f(0) = 1`, and `f ∈ (PJ_1)`. -/
def SatisfiesP1 {n : ℕ} (T : ℕ) (f : Cn n → ℝ) : Prop :=
  f 0 = 0 ∧ ∀ hn : 0 < n, dz ⟨0, hn⟩ (cplx f) 0 = 1 ∧ SatisfiesPJ T ⟨0, hn⟩ f

/-- Condition `(P2)` at coordinate `j` (`2 ≤ j ≤ n` in 1-based indexing, `1 ≤ j.val` in `Fin n`)
of `c87:aux:W7b-N2` and `c87:aux:W7b-case-l2`:
`∂_{z_j} ∂_{z̄_j} f(0) = 1` and `f ∈ (LJ_j)`. -/
def SatisfiesP2At {n : ℕ} (T : ℕ) (j : Fin n) (f : Cn n → ℝ) : Prop :=
  dz j (dzbar j (cplx f)) 0 = 1 ∧ SatisfiesLJ T j f

section JetPredicatesAPI

variable {n : ℕ}

/-- Equivalent single-bar multi-index formulation of `SatisfiesLJ` via `unitMidx m`. -/
theorem satisfiesLJ_iff_unitMidx (T : ℕ) (m : Fin n) (f : Cn n → ℝ) :
    SatisfiesLJ T m f ↔
      ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T - 1 →
        (∀ i : Fin n, i ≤ m → α i = 0) → wirt α (unitMidx m) (cplx f) 0 = 0 := by
  unfold SatisfiesLJ
  refine forall_congr' fun α => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [wirt_single_bar_eq]

theorem satisfiesP1_iff {hn : 0 < n} (T : ℕ) (f : Cn n → ℝ) :
    SatisfiesP1 T f ↔
      f 0 = 0 ∧ dz ⟨0, hn⟩ (cplx f) 0 = 1 ∧ SatisfiesPJ T ⟨0, hn⟩ f :=
  ⟨fun h => ⟨h.1, (h.2 hn).1, (h.2 hn).2⟩, fun h => ⟨h.1, fun _ => ⟨h.2.1, h.2.2⟩⟩⟩

theorem SatisfiesPJ.mono_deg {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) {m : Fin n} {f : Cn n → ℝ}
    (hf : SatisfiesPJ T₂ m f) : SatisfiesPJ T₁ m f :=
  fun α h1 hle hzero => hf α h1 (hle.trans hT) hzero

theorem SatisfiesPJ.mono_coord {m₁ m₂ : Fin n} (hm : m₁ ≤ m₂) {T : ℕ} {f : Cn n → ℝ}
    (hf : SatisfiesPJ T m₁ f) : SatisfiesPJ T m₂ f :=
  fun α h1 hle hzero => hf α h1 hle fun i hi => hzero i (hi.trans hm)

/-- `(PJ_m)` is vacuously satisfied at the last coordinate `m.val + 1 = n` (`m = n` in 1-based
indexing, e.g. `v + 1 = n` in `c87:aux:W7b-73-transport` Step 9). -/
theorem satisfiesPJ_last (T : ℕ) {m : Fin n} (hm : m.val + 1 = n) (f : Cn n → ℝ) :
    SatisfiesPJ T m f := by
  intro α h1 _ hzero
  have hall : α = 0 := funext fun i => hzero i (Nat.le_of_lt_succ (by omega))
  subst hall
  simp at h1

/-- `(PJ_0)` holds trivially when `T = 0`. -/
@[simp] theorem satisfiesPJ_deg_zero (m : Fin n) (f : Cn n → ℝ) :
    SatisfiesPJ 0 m f :=
  fun _ h1 h0 _ => absurd (h1.trans h0) (by decide)

theorem SatisfiesLJ.mono_deg {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) {m : Fin n} {f : Cn n → ℝ}
    (hf : SatisfiesLJ T₂ m f) : SatisfiesLJ T₁ m f :=
  fun α h1 hle hzero => hf α h1 (hle.trans (Nat.sub_le_sub_right hT 1)) hzero

theorem satisfiesLJ_of_deg_le_one {T : ℕ} (hT : T ≤ 1) (m : Fin n) (f : Cn n → ℝ) :
    SatisfiesLJ T m f := by
  intro α h1 hle _
  omega

theorem satisfiesLJ_last (T : ℕ) {m : Fin n} (hm : m.val + 1 = n) (f : Cn n → ℝ) :
    SatisfiesLJ T m f := by
  intro α h1 _ hzero
  have hall : α = 0 := funext fun i => hzero i (Nat.le_of_lt_succ (by omega))
  subst hall
  simp at h1

/-- Degree-`1` specialization of `(PJ_m)`: `∂_{z_j} f(0) = 0` for all `m < j` when `1 ≤ T`
(`c87:aux:W7b-73-transport` Step 5). -/
theorem SatisfiesPJ.dz_zero_of_gt {T : ℕ} {m j : Fin n} {f : Cn n → ℝ}
    (hf : SatisfiesPJ T m f) (hT : 1 ≤ T) (hmj : m < j) :
    dz j (cplx f) 0 = 0 := by
  have h := hf (unitMidx j) (by simp) (by simpa using hT) fun i hi =>
    unitMidx_ne (lt_of_le_of_lt hi hmj).ne
  simpa using h

/-- Degree-`1` specialization of `(LJ_m)`: `∂_{z_j} ∂_{z̄_m} f(0) = 0` for all `m < j` when `2 ≤ T`
(`c87:aux:W7b-73-transport` Step 5, `c87:aux:W7b-case-l2` Step 7). -/
theorem SatisfiesLJ.dz_dzbar_zero_of_gt {T : ℕ} {m j : Fin n} {f : Cn n → ℝ}
    (hf : SatisfiesLJ T m f) (hT : 2 ≤ T) (hmj : m < j) :
    dz j (dzbar m (cplx f)) 0 = 0 := by
  have h := hf (unitMidx j) (by simp) (by simp; omega) fun i hi =>
    unitMidx_ne (lt_of_le_of_lt hi hmj).ne
  simpa using h

/-- Germ invariance of `SatisfiesPJ` near `0 ∈ ℂⁿ`. -/
theorem SatisfiesPJ.congr_nhds {T : ℕ} {m : Fin n} {f g : Cn n → ℝ}
    (hf : SatisfiesPJ T m f) (heq : f =ᶠ[nhds 0] g) :
    SatisfiesPJ T m g := by
  intro α h1 hle hzero
  have hcplx : cplx f =ᶠ[nhds 0] cplx g := heq.mono fun _ hz => congrArg (fun r : ℝ => (r : ℂ)) hz
  have hw : wirt α 0 (cplx f) =ᶠ[nhds 0] wirt α 0 (cplx g) := by
    rw [Catlin.Standard.Calculus.wirt_eq_foldOp, Catlin.Standard.Calculus.wirt_eq_foldOp]
    exact Catlin.Standard.Calculus.foldOp_eventuallyEq_nhds _ _ _ hcplx
  rw [← hw.self_of_nhds]
  exact hf α h1 hle hzero

/-- Germ invariance of `SatisfiesLJ` near `0 ∈ ℂⁿ`. -/
theorem SatisfiesLJ.congr_nhds {T : ℕ} {m : Fin n} {f g : Cn n → ℝ}
    (hf : SatisfiesLJ T m f) (heq : f =ᶠ[nhds 0] g) :
    SatisfiesLJ T m g := by
  rw [satisfiesLJ_iff_unitMidx] at hf ⊢
  intro α h1 hle hzero
  have hcplx : cplx f =ᶠ[nhds 0] cplx g := heq.mono fun _ hz => congrArg (fun r : ℝ => (r : ℂ)) hz
  have hw : wirt α (unitMidx m) (cplx f) =ᶠ[nhds 0] wirt α (unitMidx m) (cplx g) := by
    rw [Catlin.Standard.Calculus.wirt_eq_foldOp, Catlin.Standard.Calculus.wirt_eq_foldOp]
    exact Catlin.Standard.Calculus.foldOp_eventuallyEq_nhds _ _ _ hcplx
  rw [← hw.self_of_nhds]
  exact hf α h1 hle hzero

end JetPredicatesAPI

end Catlin.C87.W7b
