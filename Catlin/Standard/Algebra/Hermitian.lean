import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Algebra.Hermitian

General linear-algebraic and spectral facts for Hermitian sesquilinear forms on finite-dimensional
complex vector spaces and Hermitian / positive semidefinite complex matrices.

Used by `Catlin.Cited.hermitian` (`found:hermitian`) and available for overlapping Hermitian leaves
(`found:psd-kernel`, `found:spectral-hermitian`, `found:spectral-theorem-hermitian`,
`found:hermitian-congruence`).
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate

namespace Catlin.Standard.Algebra

/-! ### Constructing Hermitian sesquilinear forms (`W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ`) -/

/-- Build a sesquilinear form `W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ` (`ℂ`-linear in the first slot,
conjugate-linear in the second slot) from a two-variable function `f : W → W → ℂ` that is
`ℂ`-linear in the first slot and conjugate-symmetric (`f y x = conj (f x y)`). -/
def mkHermitianForm {W : Type*} [AddCommGroup W] [Module ℂ W] (f : W → W → ℂ)
    (hadd : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul : ∀ (c : ℂ) x y, f (c • x) y = c * f x y)
    (hsymm : ∀ x y, f y x = conj (f x y)) : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => f x y
      map_add' := fun y₁ y₂ => by
        rw [hsymm (y₁ + y₂) x, hadd y₁ y₂ x, map_add, ← hsymm y₁ x, ← hsymm y₂ x]
      map_smul' := fun c y => by
        rw [hsymm (c • y) x, hsmul c y x, map_mul, ← hsymm y x, smul_eq_mul] }
  map_add' x₁ x₂ := by
    ext y
    exact hadd x₁ x₂ y
  map_smul' c x := by
    ext y
    exact hsmul c x y

@[simp]
theorem mkHermitianForm_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (f : W → W → ℂ)
    (hadd : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul : ∀ (c : ℂ) x y, f (c • x) y = c * f x y)
    (hsymm : ∀ x y, f y x = conj (f x y)) (x y : W) :
    mkHermitianForm f hadd hsmul hsymm x y = f x y := rfl

theorem mkHermitianForm_symm {W : Type*} [AddCommGroup W] [Module ℂ W] (f : W → W → ℂ)
    (hadd : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul : ∀ (c : ℂ) x y, f (c • x) y = c * f x y)
    (hsymm : ∀ x y, f y x = conj (f x y)) (x y : W) :
    mkHermitianForm f hadd hsmul hsymm y x = conj (mkHermitianForm f hadd hsmul hsymm x y) :=
  hsymm x y

theorem mem_ker_hermitianForm_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (ξ : W) :
    ξ ∈ LinearMap.ker h ↔ ∀ η : W, h ξ η = 0 :=
  LinearMap.ext_iff

theorem hermitianForm_diag_im_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (hh : ∀ x y : W, h y x = conj (h x y)) (x : W) :
    (h x x).im = 0 := by
  have him := congrArg Complex.im (hh x x)
  simp only [Complex.conj_im] at him
  linarith

/-! ### Part (a): Invertible Gram matrix, rank lower bound, and direct sum decomposition -/

theorem gram_isUnit_isCompl {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ι → W)
    (hG : IsUnit (Matrix.of fun i j : ι => h (ξ i) (ξ j))) :
    LinearIndependent ℂ ξ ∧
      IsCompl (Submodule.span ℂ (Set.range ξ)) (⨅ i : ι, LinearMap.ker (h.flip (ξ i))) := by
  set G : Matrix ι ι ℂ := Matrix.of fun i j => h (ξ i) (ξ j)
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hdetT : IsUnit G.transpose.det := by simpa only [Matrix.det_transpose] using hdet
  have hsum_apply : ∀ (c : ι → ℂ) (j : ι),
      h (∑ i, c i • ξ i) (ξ j) = (G.transpose.mulVec c) j := by
    intro c j
    change (h.flip (ξ j)) (∑ i, c i • ξ i) = (G.transpose.mulVec c) j
    rw [map_sum]
    simp only [LinearMap.map_smul, LinearMap.flip_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, G, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hc_zero : ∀ c : ι → ℂ, (∀ j : ι, h (∑ i, c i • ξ i) (ξ j) = 0) → c = 0 := by
    intro c hc
    have hmul : G.transpose.mulVec c = 0 :=
      funext fun j => by rw [← hsum_apply c j, hc j, Pi.zero_apply]
    have hinv := congrArg G.transpose⁻¹.mulVec hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G.transpose hdetT, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  have hli : LinearIndependent ℂ ξ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    exact congrFun (hc_zero c fun j => by simp [hc])
  have hdisj : Disjoint (Submodule.span ℂ (Set.range ξ))
      (⨅ i : ι, LinearMap.ker (h.flip (ξ i))) := by
    let bS : Module.Basis ι ℂ ↥(Submodule.span ℂ (Set.range ξ)) := Module.Basis.span hli
    rw [Submodule.disjoint_def]
    intro w hwS hwT
    let c : ι → ℂ := bS.equivFun ⟨w, hwS⟩
    have hw_eq : ∑ i, c i • ξ i = w := by
      have hsub := congrArg Subtype.val (bS.sum_equivFun ⟨w, hwS⟩)
      simpa [AddSubmonoidClass.coe_finsetSum, bS, c] using hsub
    rw [← hw_eq]
    have hc0 : c = 0 := hc_zero c fun j => by
      rw [hw_eq]
      have hj := (Submodule.mem_iInf _).mp hwT j
      simpa using hj
    simp [hc0]
  have hcodisj : Codisjoint (Submodule.span ℂ (Set.range ξ))
      (⨅ i : ι, LinearMap.ker (h.flip (ξ i))) := by
    rw [codisjoint_iff, Submodule.eq_top_iff']
    intro w
    let v : ι → ℂ := fun j => h w (ξ j)
    let c : ι → ℂ := G.transpose⁻¹.mulVec v
    let s : W := ∑ i, c i • ξ i
    have hs : s ∈ Submodule.span ℂ (Set.range ξ) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hws : w - s ∈ ⨅ i : ι, LinearMap.ker (h.flip (ξ i)) := by
      rw [Submodule.mem_iInf]
      intro j
      change h (w - s) (ξ j) = 0
      rw [map_sub, LinearMap.sub_apply, hsum_apply c j]
      have hGc : G.transpose.mulVec c = v := by
        dsimp [c]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G.transpose hdetT, Matrix.one_mulVec]
      rw [congrFun hGc j]
      exact sub_self (v j)
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hs hws
  exact ⟨hli, ⟨hdisj, hcodisj⟩⟩

theorem gram_isUnit_rank_and_isCompl {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ι → W)
    (hG : IsUnit (Matrix.of fun i j : ι => h (ξ i) (ξ j))) :
    Fintype.card ι ≤ Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) ∧
      IsCompl (Submodule.span ℂ (Set.range ξ)) (⨅ i : ι, LinearMap.ker (h.flip (ξ i))) := by
  obtain ⟨hli, hcompl⟩ := gram_isUnit_isCompl h ξ hG
  refine ⟨?_, hcompl⟩
  have hker_le : LinearMap.ker h ≤ ⨅ i : ι, LinearMap.ker (h.flip (ξ i)) := by
    intro w hw
    rw [Submodule.mem_iInf]
    intro i
    rw [LinearMap.mem_ker] at hw ⊢
    change h w (ξ i) = 0
    simp [hw]
  have hdisj_ker : Disjoint (Submodule.span ℂ (Set.range ξ)) (LinearMap.ker h) :=
    hcompl.disjoint.mono_right hker_le
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℂ (Set.range ξ)) (LinearMap.ker h)
  rw [hdisj_ker.eq_bot, finrank_bot, add_zero, finrank_span_eq_card hli] at hfr
  have hle := Submodule.finrank_le (Submodule.span ℂ (Set.range ξ) ⊔ LinearMap.ker h)
  omega

/-! ### Part (b): Cauchy–Schwarz kernel characterization for positive semidefinite forms -/

theorem mem_ker_of_psd_diag_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (hh : ∀ x y : W, h y x = conj (h x y))
    (hpos : ∀ x : W, 0 ≤ (h x x).re) {ξ : W} (hξ : h ξ ξ = 0) :
    ξ ∈ LinearMap.ker h := by
  rw [LinearMap.mem_ker]
  ext η
  simp only [LinearMap.zero_apply]
  set z : ℂ := h ξ η
  let a : ℝ := -((h η η).re + 1)
  have hval : h ((a : ℂ) • ξ + z • η) ((a : ℂ) • ξ + z • η) =
      (Complex.normSq z : ℂ) * (((2 * a : ℝ) : ℂ) + h η η) := by
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
      RingHom.id_apply, smul_eq_mul, Complex.conj_ofReal, hξ, hh ξ η]
    have hzz : z * conj z = (Complex.normSq z : ℂ) := Complex.mul_conj z
    have hzz' : conj z * z = (Complex.normSq z : ℂ) := by rw [mul_comm, hzz]
    change (a : ℂ) * ((a : ℂ) * 0 + z * conj z) + conj z * ((a : ℂ) * z + z * h η η) =
      (Complex.normSq z : ℂ) * (((2 * a : ℝ) : ℂ) + h η η)
    push_cast
    calc
      (a : ℂ) * ((a : ℂ) * 0 + z * conj z) + conj z * ((a : ℂ) * z + z * h η η)
          = (a : ℂ) * (z * conj z) + (a : ℂ) * (conj z * z) + (conj z * z) * h η η := by ring
      _ = (Complex.normSq z : ℂ) * (2 * (a : ℂ) + h η η) := by
          rw [hzz, hzz']
          ring
  have hre : (h ((a : ℂ) • ξ + z • η) ((a : ℂ) • ξ + z • η)).re =
      Complex.normSq z * (-(h η η).re - 2) := by
    rw [hval]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, a]
    ring
  have hnn1 : 0 ≤ (h ((a : ℂ) • ξ + z • η) ((a : ℂ) • ξ + z • η)).re := hpos _
  have hnn2 : 0 ≤ (h η η).re := hpos η
  have hnsq : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  rw [hre] at hnn1
  have hnsq0 : Complex.normSq z = 0 := by nlinarith
  exact Complex.normSq_eq_zero.mp hnsq0

/-! ### Part (c): Matrix rank of a sesquilinear form and block-diagonal rank -/

theorem rank_eq_matrix_rank {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) :
    Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) =
      (Matrix.of fun i j : ι => h (b i) (b j)).rank := by
  classical
  set M : Matrix ι ι ℂ := Matrix.of fun i j => h (b i) (b j)
  have happly : ∀ (ξ : W) (j : ι), h ξ (b j) = (M.transpose.mulVec (b.equivFun ξ)) j := by
    intro ξ j
    conv_lhs => rw [← b.sum_equivFun ξ]
    change (h.flip (b j)) (∑ i, b.equivFun ξ i • b i) = (M.transpose.mulVec (b.equivFun ξ)) j
    rw [map_sum]
    simp only [LinearMap.map_smul, LinearMap.flip_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, M, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hker_iff : ∀ ξ : W, ξ ∈ LinearMap.ker h ↔
      b.equivFun ξ ∈ LinearMap.ker M.transpose.mulVecLin := by
    intro ξ
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h0
      funext j
      rw [← happly ξ j, h0, LinearMap.zero_apply, Pi.zero_apply]
    · intro h0
      ext η
      rw [LinearMap.zero_apply, ← b.sum_equivFun η, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [LinearMap.map_smulₛₗ, happly ξ j, congrFun h0 j, Pi.zero_apply, smul_zero]
  have hmap : Submodule.map (b.equivFun : W →ₗ[ℂ] ι → ℂ) (LinearMap.ker h) =
      LinearMap.ker M.transpose.mulVecLin := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact (hker_iff ξ).mp hξ
    · intro hx
      refine ⟨b.equivFun.symm x, ?_, b.equivFun.apply_symm_apply x⟩
      rw [hker_iff, b.equivFun.apply_symm_apply]
      exact hx
  have hfr_ker : Module.finrank ℂ (LinearMap.ker h) =
      Module.finrank ℂ (LinearMap.ker M.transpose.mulVecLin) := by
    rw [← hmap]
    exact (b.equivFun.finrank_map_eq (LinearMap.ker h)).symm
  have hfr_W : Module.finrank ℂ W = Fintype.card ι := Module.finrank_eq_card_basis b
  have hrn := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
  rw [Module.finrank_pi (R := ℂ)] at hrn
  have hMrank : M.transpose.rank = Module.finrank ℂ (LinearMap.range M.transpose.mulVecLin) := rfl
  rw [Matrix.rank_transpose M] at hMrank
  omega

theorem rank_fromBlocks_diag {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (H₁ : Matrix ι₁ ι₁ ℂ) (H₂ : Matrix ι₂ ι₂ ℂ) :
    (Matrix.fromBlocks H₁ (0 : Matrix ι₁ ι₂ ℂ) (0 : Matrix ι₂ ι₁ ℂ) H₂).rank =
      H₁.rank + H₂.rank := by
  classical
  let e : (ι₁ ⊕ ι₂ → ℂ) ≃ₗ[ℂ] (ι₁ → ℂ) × (ι₂ → ℂ) :=
    LinearEquiv.sumArrowLequivProdArrow ι₁ ι₂ ℂ ℂ
  set B := Matrix.fromBlocks H₁ (0 : Matrix ι₁ ι₂ ℂ) (0 : Matrix ι₂ ι₁ ℂ) H₂
  have hmul : ∀ v : ι₁ ⊕ ι₂ → ℂ,
      e (B.mulVecLin v) = (H₁.mulVecLin (e v).1, H₂.mulVecLin (e v).2) := by
    intro v
    apply Prod.ext
    · funext i
      simp [e, Matrix.mulVec, dotProduct, B]
    · funext j
      simp [e, Matrix.mulVec, dotProduct, B]
  have hmap : Submodule.map (e : (ι₁ ⊕ ι₂ → ℂ) →ₗ[ℂ] (ι₁ → ℂ) × (ι₂ → ℂ))
      (LinearMap.range B.mulVecLin) =
      (LinearMap.range H₁.mulVecLin).prod (LinearMap.range H₂.mulVecLin) := by
    ext ⟨y₁, y₂⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨v, ⟨u, rfl⟩, hev⟩
      rw [hmul u] at hev
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hev
      exact ⟨⟨(e u).1, rfl⟩, ⟨(e u).2, rfl⟩⟩
    · rintro ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩
      let u : ι₁ ⊕ ι₂ → ℂ := e.symm (x₁, x₂)
      refine ⟨B.mulVecLin u, ⟨u, rfl⟩, ?_⟩
      rw [hmul u, e.apply_symm_apply]
  have hfr : B.rank =
      Module.finrank ℂ ↥((LinearMap.range H₁.mulVecLin).prod (LinearMap.range H₂.mulVecLin)) := by
    change Module.finrank ℂ (LinearMap.range B.mulVecLin) = _
    rw [← hmap]
    exact (e.finrank_map_eq (LinearMap.range B.mulVecLin)).symm
  rw [hfr, (Submodule.prodEquiv (LinearMap.range H₁.mulVecLin)
    (LinearMap.range H₂.mulVecLin)).finrank_eq, Module.finrank_prod]
  rfl

theorem rank_of_fromBlocks_zero {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b : Module.Basis (ι₁ ⊕ ι₂) ℂ W) (H : Matrix ι₁ ι₁ ℂ)
    (hb : Matrix.of (fun i j : ι₁ ⊕ ι₂ => h (b i) (b j)) = Matrix.fromBlocks H 0 0 0) :
    Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) = H.rank := by
  rw [rank_eq_matrix_rank h b, hb, rank_fromBlocks_diag H (0 : Matrix ι₂ ι₂ ℂ),
    Matrix.rank_zero, add_zero]

/-! ### Part (d): Canonical block basis `[[H, 0], [0, 0]]` with `H` invertible -/

theorem exists_block_basis {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (hh : ∀ x y : W, h y x = conj (h x y)) :
    ∃ (b : Module.Basis
        (Fin (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h)) ⊕
          Fin (Module.finrank ℂ (LinearMap.ker h))) ℂ W)
      (H : Matrix (Fin (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h)))
        (Fin (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h))) ℂ),
      IsUnit H ∧
        Matrix.of (fun i j => h (b i) (b j)) = Matrix.fromBlocks H 0 0 0 ∧
        Submodule.span ℂ (Set.range (b ∘ Sum.inr)) = LinearMap.ker h := by
  set K : Submodule ℂ W := LinearMap.ker h
  set r : ℕ := Module.finrank ℂ W - Module.finrank ℂ K
  set k : ℕ := Module.finrank ℂ K
  obtain ⟨C, hCK⟩ := Submodule.exists_isCompl K
  have hCK' : IsCompl C K := hCK.symm
  have hsum : Module.finrank ℂ C + k = Module.finrank ℂ W :=
    Submodule.finrank_add_eq_of_isCompl hCK'
  have hr : Module.finrank ℂ C = r := by omega
  let bC : Module.Basis (Fin r) ℂ C := Module.finBasisOfFinrankEq ℂ C hr
  let bK : Module.Basis (Fin k) ℂ K := Module.finBasis ℂ K
  let eCK : (C × K) ≃ₗ[ℂ] W := Submodule.prodEquivOfIsCompl C K hCK'
  let b : Module.Basis (Fin r ⊕ Fin k) ℂ W := (bC.prod bK).map eCK
  have hb_inl : ∀ i : Fin r, b (Sum.inl i) = (bC i : W) := by
    intro i
    simp [b, eCK]
  have hb_inr : ∀ j : Fin k, b (Sum.inr j) = (bK j : W) := by
    intro j
    simp [b, eCK]
  let H : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => h (b (Sum.inl i)) (b (Sum.inl j))
  have hmat : Matrix.of (fun i j : Fin r ⊕ Fin k => h (b i) (b j)) = Matrix.fromBlocks H 0 0 0 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => rfl
      | inr j =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hkj : b (Sum.inr j) ∈ K := by
          rw [hb_inr j]
          exact (bK j).2
        have h0 : h (b (Sum.inr j)) (b (Sum.inl i)) = 0 := by
          rw [LinearMap.mem_ker] at hkj
          simp [hkj]
        rw [hh (b (Sum.inr j)) (b (Sum.inl i)), h0, map_zero]
    | inr i =>
      have hki : b (Sum.inr i) ∈ K := by
        rw [hb_inr i]
        exact (bK i).2
      have h0 : h (b (Sum.inr i)) (b y) = 0 := by
        rw [LinearMap.mem_ker] at hki
        simp [hki]
      cases y <;> simp [h0]
  have hrankH : H.rank = r := (rank_of_fromBlocks_zero h b H hmat).symm
  have hunitH : IsUnit H := by
    have hrange_top : LinearMap.range H.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_pi (R := ℂ), Fintype.card_fin]
      exact hrankH
    have hsurj : Function.Surjective H.mulVecLin := LinearMap.range_eq_top.mp hrange_top
    have hinj : Function.Injective H.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
    have hdet_ne : H.det ≠ 0 := by
      intro hdet0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      exact hv_ne (hinj (by simpa using hv0))
    exact (Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  have hspan : Submodule.span ℂ (Set.range (b ∘ Sum.inr)) = K := by
    have hcomp : b ∘ Sum.inr = K.subtype ∘ bK := funext hb_inr
    rw [hcomp, Set.range_comp, Submodule.span_image, bK.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  exact ⟨b, H, hunitH, hmat, hspan⟩

/-! ### Part (e): Congruence invariance of rank -/

theorem rank_eq_of_congruent {W W' : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (h' : W' →ₗ[ℂ] W' →ₗ⋆[ℂ] ℂ)
    (A : W' ≃ₗ[ℂ] W) (hcongr : ∀ ξ η : W', h' ξ η = h (A ξ) (A η)) :
    Module.finrank ℂ W' - Module.finrank ℂ (LinearMap.ker h') =
      Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker h) := by
  have hmap : Submodule.map (A : W' →ₗ[ℂ] W) (LinearMap.ker h') = LinearMap.ker h := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      ext w
      rw [LinearMap.zero_apply, ← A.apply_symm_apply w, ← hcongr ξ (A.symm w), hξ,
        LinearMap.zero_apply]
    · intro hy
      refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩
      ext η
      rw [LinearMap.zero_apply, hcongr (A.symm y) η, A.apply_symm_apply y, hy,
        LinearMap.zero_apply]
  have hfr_ker : Module.finrank ℂ (LinearMap.ker h') = Module.finrank ℂ (LinearMap.ker h) := by
    rw [← hmap]
    exact (A.finrank_map_eq (LinearMap.ker h')).symm
  rw [A.finrank_eq, hfr_ker]

/-! ### Part (f): Norm–quadratic inequality `‖Ax‖² ≤ ‖A‖ (x* A x).re` for PSD matrices -/

theorem norm_sq_toEuclideanCLM_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * (dotProduct (star x.ofLp) (A.mulVec x.ofLp)).re := by
  set T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  set b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := hA.1.eigenvectorBasis
  set μ : ι → ℝ := hA.1.eigenvalues
  have hTb : ∀ i : ι, T (b i) = (μ i : ℂ) • b i := by
    intro i
    apply (WithLp.equiv 2 (ι → ℂ)).injective
    funext j
    have heig := congrFun (hA.1.mulVec_eigenvectorBasis i) j
    simpa [T, b, μ, Complex.real_smul] using heig
  have hselfadj : ∀ u v : EuclideanSpace ℂ ι, inner ℂ u (T v) = inner ℂ (T u) v := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct (A.mulVec v.ofLp) (star u.ofLp) =
      dotProduct v.ofLp (star (A.mulVec u.ofLp))
    rw [Matrix.star_mulVec, hA.1.eq, dotProduct_comm (A.mulVec v.ofLp),
      Matrix.dotProduct_mulVec, dotProduct_comm]
  have hrepr : ∀ i : ι, b.repr (T x) i = (μ i : ℂ) * b.repr x i := by
    intro i
    rw [b.repr_apply_apply, hselfadj (b i) x, hTb i, inner_smul_left, Complex.conj_ofReal,
      ← b.repr_apply_apply]
  have hnorm_sq : ‖T x‖ ^ 2 = ∑ i : ι, (μ i) ^ 2 * ‖b.repr x i‖ ^ 2 := by
    rw [← b.repr.norm_map (T x), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖b.repr (T x) i‖ ^ 2 = (μ i) ^ 2 * ‖b.repr x i‖ ^ 2
    rw [hrepr i, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hquad : (dotProduct (star x.ofLp) (A.mulVec x.ofLp)).re =
      ∑ i : ι, μ i * ‖b.repr x i‖ ^ 2 := by
    have hinner : dotProduct (star x.ofLp) (A.mulVec x.ofLp) = inner ℂ x (T x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [hinner, ← b.repr.inner_map_map x (T x), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (b.repr (T x) i * conj (b.repr x i)).re = μ i * ‖b.repr x i‖ ^ 2
    rw [hrepr i, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have heig_le : ∀ i : ι, μ i ≤ ‖T‖ := by
    intro i
    have hμ0 : 0 ≤ μ i := hA.eigenvalues_nonneg i
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 : ‖T (b i)‖ = μ i := by
      rw [hTb i, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ0, hbi, mul_one]
    have h2 : ‖T (b i)‖ ≤ ‖T‖ * ‖b i‖ := T.le_opNorm (b i)
    rw [h1, hbi, mul_one] at h2
    exact h2
  rw [hnorm_sq, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hμ0 : 0 ≤ μ i := hA.eigenvalues_nonneg i
  have hterm0 : 0 ≤ μ i * ‖b.repr x i‖ ^ 2 := mul_nonneg hμ0 (sq_nonneg _)
  calc
    (μ i) ^ 2 * ‖b.repr x i‖ ^ 2 = μ i * (μ i * ‖b.repr x i‖ ^ 2) := by ring
    _ ≤ ‖T‖ * (μ i * ‖b.repr x i‖ ^ 2) := mul_le_mul_of_nonneg_right (heig_le i) hterm0

/-! ### Part (g): Polarization for complex matrices -/

theorem eq_zero_of_dotProduct_mulVec_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hzero : ∀ x : ι → ℂ, dotProduct (star x) (A.mulVec x) = 0) : A = 0 := by
  classical
  have hbilin : ∀ x y : ι → ℂ,
      dotProduct (star (x + y)) (A.mulVec (x + y)) =
        dotProduct (star x) (A.mulVec x) + dotProduct (star x) (A.mulVec y) +
          dotProduct (star y) (A.mulVec x) + dotProduct (star y) (A.mulVec y) := by
    intro x y
    simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    ring
  have hpol : ∀ x y : ι → ℂ, dotProduct (star x) (A.mulVec y) = 0 := by
    intro x y
    have h1 := hbilin x y
    rw [hzero (x + y), hzero x, hzero y, zero_add, add_zero] at h1
    have h2 := hbilin x (Complex.I • y)
    rw [hzero (x + Complex.I • y), hzero x, hzero (Complex.I • y), zero_add, add_zero] at h2
    have hxy : dotProduct (star x) (A.mulVec (Complex.I • y)) =
        Complex.I * dotProduct (star x) (A.mulVec y) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hyx : dotProduct (star (Complex.I • y)) (A.mulVec x) =
        -Complex.I * dotProduct (star y) (A.mulVec x) := by
      have hstar : star (Complex.I • y) = (-Complex.I) • star y := by
        funext i
        simp [Pi.smul_apply]
      rw [hstar, smul_dotProduct, smul_eq_mul]
    rw [hxy, hyx] at h2
    have hdiff : dotProduct (star x) (A.mulVec y) -
        dotProduct (star y) (A.mulVec x) = 0 := by
      have hmulI : Complex.I * (dotProduct (star x) (A.mulVec y) -
          dotProduct (star y) (A.mulVec x)) = 0 := by
        linear_combination -h2
      exact (mul_eq_zero.mp hmulI).resolve_left Complex.I_ne_zero
    linear_combination (-h1 + hdiff) / 2
  ext i j
  have hij := hpol (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

/-! ### Part (h): Vanishing on the Euclidean unit sphere -/

theorem eq_zero_of_sphere_zero {ι : Type*} [Fintype ι] {q : Matrix ι ι ℂ}
    (hS : ∀ θ : EuclideanSpace ℂ ι, ‖θ‖ = 1 → ∑ s : ι, ∑ t : ι, q s t * θ s * conj (θ t) = 0) :
    q = 0 ∧ ∀ w : EuclideanSpace ℂ ι, ∑ s : ι, ∑ t : ι, q s t * w s * conj (w t) = 0 := by
  have hall : ∀ w : EuclideanSpace ℂ ι, ∑ s : ι, ∑ t : ι, q s t * w s * conj (w t) = 0 := by
    intro w
    by_cases hw : w = 0
    · subst hw
      simp
    · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hnwc : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw
      let θ : EuclideanSpace ℂ ι := ((‖w‖ : ℂ)⁻¹) • w
      have hθ_norm : ‖θ‖ = 1 := by
        dsimp [θ]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
          inv_mul_cancel₀ hnw]
      have h0 := hS θ hθ_norm
      have hscale : (∑ s : ι, ∑ t : ι, q s t * θ s * conj (θ t)) =
          ((‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ)⁻¹) * ∑ s : ι, ∑ t : ι, q s t * w s * conj (w t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hθs : θ s = (‖w‖ : ℂ)⁻¹ * w s := rfl
        have hθt : θ t = (‖w‖ : ℂ)⁻¹ * w t := rfl
        rw [hθs, hθt, map_mul, map_inv₀, Complex.conj_ofReal]
        ring
      rw [hscale] at h0
      have hinv_ne : (‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ)⁻¹ ≠ 0 :=
        mul_ne_zero (inv_ne_zero hnwc) (inv_ne_zero hnwc)
      exact (mul_eq_zero.mp h0).resolve_left hinv_ne
  refine ⟨?_, hall⟩
  apply eq_zero_of_dotProduct_mulVec_zero
  intro x
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 (star x)
  have hw := hall w
  have hrel : dotProduct (star x) (q.mulVec x) =
      ∑ s : ι, ∑ t : ι, q s t * w s * conj (w t) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    have hws : w s = conj (x s) := rfl
    have hwt : conj (w t) = x t := Complex.conj_conj (x t)
    rw [hws, hwt]
    change conj (x s) * (q s t * x t) = q s t * conj (x s) * x t
    ring
  rw [hrel, hw]

/-! ### Reusable spectral expansion & PSD diagonal-zero helpers (for sibling leaves) -/

/-- Entrywise orthonormal eigenbasis expansion `A j k = ∑ m, μ_m (u_m)_j conj((u_m)_k)`
for a Hermitian matrix `A`. -/
theorem spectral_sum_outer {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (j k : ι) :
    A j k = ∑ m : ι, (hA.eigenvalues m : ℂ) * hA.eigenvectorBasis m j *
      conj (hA.eigenvectorBasis m k) := by
  have hspec := congrFun (congrFun hA.spectral_theorem j) k
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hspec
  conv_lhs => rw [hspec]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, hA.eigenvectorUnitary_apply,
    hA.eigenvectorUnitary_apply]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.star_def]
  ring

/-- If `A` is positive semidefinite and `A i i = 0`, then row `i` and column `i` of `A` vanish. -/
theorem psd_row_col_zero_of_diag_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {i : ι} (hii : A i i = 0) (j : ι) :
    A j i = 0 ∧ A i j = 0 := by
  classical
  have hdot : dotProduct (star (Pi.single i (1 : ℂ))) (A.mulVec (Pi.single i (1 : ℂ))) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hii
  have hcol : A.mulVec (Pi.single i (1 : ℂ)) = 0 := (hA.dotProduct_mulVec_zero_iff).mp hdot
  have hji : A j i = 0 := by
    have := congrFun hcol j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hij : A i j = 0 := by
    have h := congrFun (congrFun hA.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply, hji] using h.symm
  exact ⟨hji, hij⟩

end Catlin.Standard.Algebra
