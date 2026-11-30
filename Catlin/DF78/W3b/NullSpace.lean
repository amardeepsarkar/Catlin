import Mathlib
import Catlin.Core.Domain
import Catlin.C84.W1a.LeviForm
import Catlin.Standard.Holomorphic.WirtingerChain

/-!
# Catlin.DF78.W3b.NullSpace

The Levi-null space `𝒩_z(r)` of a plurisubharmonic function `r` on `ℂᴺ` (Diederich–Fornæss 1978,
blueprint Definition 9.3), together with its complex Hessian matrix and bridges to
`Catlin.holTangent`, `Catlin.leviAt`, `Catlin.C84.leviNull`, and `Catlin.C84.IsPshOn`.

Index convention: blueprint coordinates `1, …, N` correspond
to `0, …, N - 1` in `Fin N`.

Junk values: `nullSpace r z` is defined for every `r : Cn N → ℝ` and `z : Cn N` with no smoothness
or plurisubharmonicity hypothesis bundled into the type. Where `r` is not real-differentiable at `z`
(or its first derivatives are not differentiable at `z`), `fderiv` vanishes and `nullSpace r z = ⊤`.
For `N = 0`, `Cn 0` is a subsingleton and `nullSpace r z = ⊤`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder
open Catlin

namespace Catlin.DF78

variable {N : ℕ}

/-- [df78:def:null] The Levi-null space
`𝒩_z(r) = {A ∈ ℂᴺ : ∂r(z)(A) = 0 ∧ ∀ b, ∑_a r_{ab̄}(z) A^a = 0}`
of a real-valued function `r` at `z ∈ ℂᴺ`, as a complex linear subspace of `ℂᴺ`. -/
noncomputable def nullSpace (r : Cn N → ℝ) (z : Cn N) : Submodule ℂ (Cn N) where
  carrier := {A | dAt (cplx r) z A = 0 ∧
    ∀ b : Fin N, ∑ a : Fin N, dz a (dzbar b (cplx r)) z * A a = 0}
  zero_mem' := by
    refine ⟨(holTangent r z).zero_mem, fun b => ?_⟩
    simp
  add_mem' := by
    rintro A₁ A₂ ⟨hd₁, hh₁⟩ ⟨hd₂, hh₂⟩
    refine ⟨(holTangent r z).add_mem hd₁ hd₂, fun b => ?_⟩
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, hh₁ b, hh₂ b, add_zero]
  smul_mem' := by
    rintro c A ⟨hd, hh⟩
    refine ⟨(holTangent r z).smul_mem c hd, fun b => ?_⟩
    have hmul : ∀ a : Fin N,
        dz a (dzbar b (cplx r)) z * (c • A) a = c * (dz a (dzbar b (cplx r)) z * A a) := by
      intro a
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [hmul, ← Finset.mul_sum, hh b, mul_zero]

theorem mem_nullSpace_iff (r : Cn N → ℝ) (z A : Cn N) :
    A ∈ nullSpace r z ↔
      dAt (cplx r) z A = 0 ∧ ∀ b : Fin N, ∑ a : Fin N, dz a (dzbar b (cplx r)) z * A a = 0 :=
  Iff.rfl

theorem dAt_eq_zero_of_mem_nullSpace {r : Cn N → ℝ} {z A : Cn N} (hA : A ∈ nullSpace r z) :
    dAt (cplx r) z A = 0 :=
  hA.1

theorem sum_hessian_eq_zero_of_mem_nullSpace {r : Cn N → ℝ} {z A : Cn N}
    (hA : A ∈ nullSpace r z) (b : Fin N) :
    ∑ a : Fin N, dz a (dzbar b (cplx r)) z * A a = 0 :=
  hA.2 b

/-- Every Levi-null vector lies in the complex tangent space `T^{1,0}_z = ker ∂r(z)`. -/
theorem nullSpace_le_holTangent (r : Cn N → ℝ) (z : Cn N) :
    nullSpace r z ≤ holTangent r z :=
  fun _ h => h.1

/-- Pairing `leviAt (cplx r) z A (Cn.e b)` extracts the `b`-th complex Hessian sum
`∑_a r_{ab̄}(z) A^a`. -/
theorem leviAt_e_right (r : Cn N → ℝ) (z A : Cn N) (b : Fin N) :
    leviAt (cplx r) z A (Cn.e b) = ∑ a : Fin N, dz a (dzbar b (cplx r)) z * A a := by
  rw [leviAt_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro k _ hkb
    simp [hkb]
  · intro hb
    exact False.elim (hb (Finset.mem_univ b))

/-- If `A ∈ nullSpace r z`, then `∂∂̄r(z)(A, B̄) = 0` for every `B ∈ ℂᴺ` (unconditionally). -/
theorem leviAt_eq_zero_right_of_mem_nullSpace {r : Cn N → ℝ} {z A : Cn N}
    (hA : A ∈ nullSpace r z) (B : Cn N) :
    leviAt (cplx r) z A B = 0 := by
  rw [leviAt_def, Finset.sum_comm]
  have hsum : ∀ b : Fin N,
      (∑ a : Fin N, dz a (dzbar b (cplx r)) z * A a * conj (B b)) =
        (∑ a : Fin N, dz a (dzbar b (cplx r)) z * A a) * conj (B b) := by
    intro b
    rw [Finset.sum_mul]
  simp_rw [hsum, hA.2, zero_mul, Finset.sum_const_zero]

/-- `A ∈ nullSpace r z` iff `∂r(z)(A) = 0` and `∂∂̄r(z)(A, B̄) = 0` for all `B ∈ ℂᴺ`. -/
theorem mem_nullSpace_iff_leviAt_forall (r : Cn N → ℝ) (z A : Cn N) :
    A ∈ nullSpace r z ↔ dAt (cplx r) z A = 0 ∧ ∀ B : Cn N, leviAt (cplx r) z A B = 0 := by
  constructor
  · intro hA
    exact ⟨hA.1, leviAt_eq_zero_right_of_mem_nullSpace hA⟩
  · rintro ⟨hd, hB⟩
    refine ⟨hd, fun b => ?_⟩
    rw [← leviAt_e_right]
    exact hB (Cn.e b)

/-- `nullSpace r z` is always contained in `Catlin.C84.leviNull r z` (which restricts test vectors
`B` to `holTangent r z`). -/
theorem nullSpace_le_leviNull (r : Cn N → ℝ) (z : Cn N) :
    nullSpace r z ≤ Catlin.C84.leviNull r z := by
  intro A hA
  exact ⟨hA.1, fun B _ => leviAt_eq_zero_right_of_mem_nullSpace hA B⟩

/-- `nullSpace r z` depends only on the germ of `r` at `z`. -/
theorem nullSpace_congr_of_eventuallyEq {r₁ r₂ : Cn N → ℝ} {z : Cn N}
    (h : r₁ =ᶠ[nhds z] r₂) :
    nullSpace r₁ z = nullSpace r₂ z := by
  have hcplx : cplx r₁ =ᶠ[nhds z] cplx r₂ := h.fun_comp fun t : ℝ => (t : ℂ)
  have hdz : ∀ a : Fin N, dz a (cplx r₁) z = dz a (cplx r₂) z :=
    fun a => dz_congr_of_eventuallyEq hcplx a
  have hdzbar : ∀ b : Fin N, dzbar b (cplx r₁) =ᶠ[nhds z] dzbar b (cplx r₂) :=
    fun b => hcplx.eventually_nhds.mono fun _ hw => dzbar_congr_of_eventuallyEq hw b
  have h2 : ∀ a b : Fin N, dz a (dzbar b (cplx r₁)) z = dz a (dzbar b (cplx r₂)) z :=
    fun a b => dz_congr_of_eventuallyEq (hdzbar b) a
  ext A
  simp only [mem_nullSpace_iff, dAt_def, hdz, h2]

@[simp] theorem nullSpace_const (c : ℝ) (z : Cn N) :
    nullSpace (fun _ : Cn N => c) z = ⊤ := by
  have hdzbar : ∀ b : Fin N, dzbar b (cplx fun _ : Cn N => c) = 0 := by
    intro b
    funext w
    simp [dzbar, dzbarDir]
  ext A
  simp [mem_nullSpace_iff, dAt_def, hdzbar, dz, dzDir]

@[simp] theorem nullSpace_zero_fn (z : Cn N) :
    nullSpace (0 : Cn N → ℝ) z = ⊤ :=
  nullSpace_const 0 z

theorem nullSpace_dim_zero (r : Cn 0 → ℝ) (z : Cn 0) :
    nullSpace r z = ⊤ := by
  ext A
  have hA : A = 0 := Subsingleton.elim A 0
  rw [hA]
  exact ⟨fun _ => trivial, fun _ => Submodule.zero_mem _⟩

/-! ### Complex Hessian matrix `(r_{ab̄}(z))` and plurisubharmonicity bridges -/

/-- The complex Hessian matrix `(r_{ab̄}(z))_{a,b}` with `(a, b)`-entry
`∂²r / ∂w_a ∂w̄_b (z) = dz a (dzbar b (cplx r)) z`. -/
noncomputable def complexHessian (r : Cn N → ℝ) (z : Cn N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => dz a (dzbar b (cplx r)) z

@[simp] theorem complexHessian_apply (r : Cn N → ℝ) (z : Cn N) (a b : Fin N) :
    complexHessian r z a b = dz a (dzbar b (cplx r)) z :=
  rfl

/-- `(complexHessian r z)ᵀ` acts on `A` by `(H A)_b = ∑_a r_{ab̄}(z) A^a`. -/
theorem complexHessian_transpose_mulVec (r : Cn N → ℝ) (z : Cn N) (A : Fin N → ℂ) (b : Fin N) :
    ((complexHessian r z).transpose.mulVec A) b =
      ∑ a : Fin N, dz a (dzbar b (cplx r)) z * A a := by
  simp [Matrix.mulVec, dotProduct, complexHessian]

/-- `leviAt (cplx r) z A B = B̄ᵀ (complexHessian r z)ᵀ A`. -/
theorem leviAt_eq_dotProduct_complexHessian (r : Cn N → ℝ) (z A B : Cn N) :
    leviAt (cplx r) z A B =
      dotProduct (star fun b => B b) ((complexHessian r z).transpose.mulVec fun a => A a) := by
  rw [leviAt_def, Finset.sum_comm]
  simp only [dotProduct, Pi.star_def, RCLike.star_def, complexHessian_transpose_mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- If `r` is real `C²` at `z`, then `complexHessian r z` is Hermitian (`r_{bā}̄ = r_{ab̄}`). -/
theorem complexHessian_isHermitian {r : Cn N → ℝ} {z : Cn N} (hr : ContDiffAt ℝ 2 r z) :
    (complexHessian r z).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, complexHessian_apply]
  have hcplx : ContDiffAt ℝ 2 (cplx r) z :=
    Complex.ofRealCLM.contDiff.comp_contDiffAt z hr
  have hreal : (fun w : Cn N => conj (cplx r w)) = cplx r := by
    funext w
    simp [cplx]
  calc
    conj (dz b (dzbar a (cplx r)) z)
        = dzbar b (fun y => conj (dzbar a (cplx r) y)) z := conj_dz b _ z
    _ = dzbar b (dz a (fun w => conj (cplx r w))) z := by
        congr 1
        funext y
        exact conj_dzbar a (cplx r) y
    _ = dzbar b (dz a (cplx r)) z := by rw [hreal]
    _ = dz a (dzbar b (cplx r)) z := (dz_dzbar_comm hcplx a b).symm

/-- A matrix `M` over `ℂ` is Hermitian positive semidefinite iff `Mᵀ` is. -/
theorem posSemidef_transpose_iff (M : Matrix (Fin N) (Fin N) ℂ) :
    M.transpose.PosSemidef ↔ M.PosSemidef := by
  have key : ∀ A : Matrix (Fin N) (Fin N) ℂ, A.PosSemidef → A.transpose.PosSemidef := by
    intro A hA
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
    refine ⟨hA.1.transpose, fun x => ?_⟩
    have h := hA.2 (star x)
    have hdot : dotProduct (star (star x)) (A.mulVec (star x)) =
        dotProduct (star x) (A.transpose.mulVec x) := by
      simp only [star_star, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : A j i = star (A i j) := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.1.symm j) i
      rw [hji]
      simp only [Pi.star_def]
      ring
    rwa [hdot] at h
  exact ⟨fun h => by simpa using key M.transpose h, key M⟩

/-- For any Hermitian matrix `H : Matrix (Fin N) (Fin N) ℂ`, `star x ⬝ᵥ (H *ᵥ x)` has zero
imaginary part. -/
theorem isHermitian_dotProduct_mulVec_im_zero {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (x : Fin N → ℂ) :
    (dotProduct (star x) (H.mulVec x)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have h1 : dotProduct (star x) (H.mulVec x) =
      ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (x i) * H i j * x j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_def, RCLike.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, map_sum]
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : starRingEnd ℂ (H i j) = H j i := by
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hH j) i
  rw [hij]
  ring

/-- If `complexHessian r z` is Hermitian, it is positive semidefinite iff
`0 ≤ (leviAt (cplx r) z ξ ξ).re` for all `ξ ∈ ℂᴺ`. -/
theorem complexHessian_posSemidef_iff {r : Cn N → ℝ} {z : Cn N}
    (hH : (complexHessian r z).IsHermitian) :
    (complexHessian r z).PosSemidef ↔ ∀ ξ : Cn N, 0 ≤ (leviAt (cplx r) z ξ ξ).re := by
  rw [← posSemidef_transpose_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHt : (complexHessian r z).transpose.IsHermitian := hH.transpose
  constructor
  · rintro ⟨_, hpos⟩ ξ
    rw [leviAt_eq_dotProduct_complexHessian]
    exact (RCLike.nonneg_iff.mp (hpos fun a => ξ a)).1
  · intro hpos
    refine ⟨hHt, fun x => ?_⟩
    let ξ : Cn N := Cn.mk x
    have hval : dotProduct (star x) ((complexHessian r z).transpose.mulVec x) =
        leviAt (cplx r) z ξ ξ :=
      (leviAt_eq_dotProduct_complexHessian r z ξ ξ).symm
    have him : (dotProduct (star x) ((complexHessian r z).transpose.mulVec x)).im = 0 :=
      isHermitian_dotProduct_mulVec_im_zero hHt x
    rw [RCLike.nonneg_iff]
    exact ⟨by simpa [hval] using hpos ξ, him⟩

/-- On an open set `U`, `Catlin.C84.IsPshOn U r` holds iff `r` is `C²` on `U` and
`complexHessian r z` is positive semidefinite at every `z ∈ U`. -/
theorem isPshOn_iff_complexHessian_posSemidef {U : Set (Cn N)} (hU : IsOpen U) {r : Cn N → ℝ} :
    Catlin.C84.IsPshOn U r ↔
      ContDiffOn ℝ 2 r U ∧ ∀ z ∈ U, (complexHessian r z).PosSemidef := by
  refine ⟨fun ⟨hr, hpos⟩ => ⟨hr, fun z hz => ?_⟩, fun ⟨hr, hpsd⟩ => ⟨hr, fun z hz ξ => ?_⟩⟩
  · have hH := complexHessian_isHermitian (hr.contDiffAt (hU.mem_nhds hz))
    exact (complexHessian_posSemidef_iff hH).mpr (hpos z hz)
  · have hH := (hpsd z hz).1
    exact (complexHessian_posSemidef_iff hH).mp (hpsd z hz) ξ

/-- When `complexHessian r z` is positive semidefinite, `nullSpace r z` coincides with
`Catlin.C84.leviNull r z` (`𝒩_z(r) = {ξ ∈ T^{1,0}_z : ℒ_z(ξ, η) = 0 ∀ η ∈ T^{1,0}_z}`). -/
theorem nullSpace_eq_leviNull_of_posSemidef {r : Cn N → ℝ} {z : Cn N}
    (hpsd : (complexHessian r z).PosSemidef) :
    nullSpace r z = Catlin.C84.leviNull r z := by
  apply le_antisymm (nullSpace_le_leviNull r z)
  intro A ⟨hAtan, hAnull⟩
  have hdiag : leviAt (cplx r) z A A = 0 := hAnull A hAtan
  rw [leviAt_eq_dotProduct_complexHessian] at hdiag
  have hHt : (complexHessian r z).transpose.PosSemidef :=
    (posSemidef_transpose_iff (complexHessian r z)).mpr hpsd
  have hmul : (complexHessian r z).transpose.mulVec (fun a => A a) = 0 :=
    hHt.dotProduct_mulVec_zero_iff.mp hdiag
  refine ⟨hAtan, fun b => ?_⟩
  simpa [complexHessian_transpose_mulVec] using congrFun hmul b

end Catlin.DF78
