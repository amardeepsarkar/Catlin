import Mathlib
import Catlin.C84.W3c.MapPhi
import Catlin.C84.W4a.LevelPredicate
import Catlin.DF78.W3b.NullSpace
import Catlin.C84.W3c.VinBoundary
import Catlin.C84.W3c.ReThetaTest
import Catlin.C84.W3c.RankOnMprime
import Catlin.C84.W3c.LinCoeffHol
import Catlin.C84.W3c.Bprime
import Catlin.DF78.W3b.MemNullSpaceIff
import Catlin.C84.W3a.WeightVars
import Catlin.C84.W1b.VclassCalculus
import Catlin.Cited.PshHolomorphicPullback
import Catlin.Cited.PshCircleAverage
import Catlin.Cited.PshLimit
import Catlin.Cited.PsdKernel
import Catlin.Cited.PolyIdentity
import Catlin.Cited.BlockTriangularDet
import Catlin.Cited.Hermitian

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder
open Catlin Catlin.C84

namespace Catlin.C84.W3

section RankOnRHelpers

private theorem ofHol_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : CVField.ofHol L ∈ HclassVF μ s := by
  intro k
  refine ⟨hL k, ?_⟩
  exact ⟨0, zero_mem_Hclass μ (μ k - s), by
    funext z
    simp [CVField.coeffBar, Poly.toFn, Poly.zeval]⟩

private theorem ofBar_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : CVField.ofBar L ∈ HclassVF μ s := by
  intro k
  refine ⟨?_, ?_⟩
  · exact ⟨0, zero_mem_Hclass μ (μ k - s), by
      funext z
      simp [CVField.coeff, VField.coeff, Poly.toFn, Poly.zeval]⟩
  · exact W4.HclassFn.conj (hL k)

private theorem hclassFn_zero_eq_const {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {f : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip 0) (w : Cn n) :
    f w = f 0 := by
  rcases hf with ⟨P, hP, rfl⟩
  have hlam : ∀ i : Fin n, 0 < Λ.toRealTuple i :=
    fun i => lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (hfin i))
  have hrec : (fun i : Fin n => 1 / Λ.toRealTuple i) = Λ.recip := by
    funext i
    simp [Weight.toRealTuple]
  have hP' : P ∈ Hclass (fun i => 1 / Λ.toRealTuple i) 0 := hrec.symm ▸ hP
  obtain ⟨c, rfl⟩ := (weightVars hlam hP').1.2 rfl
  simp [Poly.toFn]

private theorem leviForm_symm {n : ℕ} {ρ : Cn n → ℝ} {z : Cn n}
    (hρ : ContDiffAt ℝ 2 (cplx ρ) z) (x y : Cn n) :
    LeviForm ρ z y x = conj (LeviForm ρ z x y) := by
  simp only [LeviForm_def, map_sum, map_mul, Complex.conj_conj]
  have hcoeff : ∀ a b : Fin n,
      conj (dz a (dzbar b (cplx ρ)) z) = dz b (dzbar a (cplx ρ)) z := by
    intro a b
    rw [conj_dz]
    have hfun : (fun w => conj (dzbar b (cplx ρ) w)) = dz b (cplx ρ) := by
      funext w
      rw [conj_dzbar]
      simp [cplx]
    rw [hfun, ← dz_dzbar_comm hρ b a]
  simp only [hcoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private noncomputable def leviHermitianCn {n : ℕ} (r : Cn n → ℝ) (z : Cn n)
    (hr : ContDiffAt ℝ 2 (cplx r) z) :
    Cn n →ₗ[ℂ] Cn n →ₗ⋆[ℂ] ℂ :=
  Catlin.Standard.Algebra.mkHermitianForm
    (fun x y : Cn n => LeviForm r z x y)
    (fun x₁ x₂ y => LeviForm_add_left r z x₁ x₂ y)
    (fun c x y => LeviForm_smul_left r z c x y)
    (fun x y => leviForm_symm hr x y)

private noncomputable def dAtLin {n : ℕ} (f : Cn n → ℂ) (z : Cn n) : Cn n →ₗ[ℂ] ℂ where
  toFun ξ := dAt f z ξ
  map_add' ξ₁ ξ₂ := by simp only [dAt_eq_dzDir, dzDir_add_dir]
  map_smul' c ξ := by simp only [dAt_eq_dzDir, dzDir_smul_dir, RingHom.id_apply, smul_eq_mul]

private theorem fieldLnPrime_last_coeff_eq_one {n : ℕ} (hn : 0 < n)
    (D : BoundaryData n) {μ : Fin n → ℝ} {L_n : VField n} (hLn : IsCodimOneField μ L_n)
    (w : Cn n) :
    fieldLnPrime D μ L_n w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 := by
  let Φ := mapPhi D μ L_n
  let Ψ := mapPhiInv D μ L_n
  have hBi := isBiholomorphOn_mapPhi D μ L_n
  have hBiInv := isBiholomorphOn_mapPhiInv D μ L_n
  have hpull : fieldLnPrime D μ L_n w = fderiv ℂ Ψ (Φ w) (L_n (Φ w)) :=
    VField.pullback_eq_of_inv isOpen_univ isOpen_univ hBi.differentiableOn
      hBiInv.differentiableOn (Set.mapsTo_univ _ _)
      (fun y _ => mapPhiInv_mapPhi D μ L_n y)
      (fun z _ => mapPhi_mapPhiInv D μ L_n z)
      L_n (Set.mem_univ w)
  let π : Cn n →L[ℂ] ℂ := EuclideanSpace.proj ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hπ_comp : π ∘ Ψ = π := by
    funext z
    exact shearPhiInv_of_mem _ (mem_orbitIdxJ_last hn μ L_n) z
  have hΨ_diff : DifferentiableAt ℂ Ψ (Φ w) :=
    hBiInv.differentiableOn.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ (Φ w)))
  have hderiv1 : HasFDerivAt (π ∘ Ψ) (π.comp (fderiv ℂ Ψ (Φ w))) (Φ w) :=
    π.hasFDerivAt.comp (Φ w) hΨ_diff.hasFDerivAt
  have hderiv2 : HasFDerivAt (π ∘ Ψ) π (Φ w) := by
    rw [hπ_comp]
    exact π.hasFDerivAt
  have hcomp_eq : π.comp (fderiv ℂ Ψ (Φ w)) = π := hderiv1.unique hderiv2
  rw [hpull]
  change π (fderiv ℂ Ψ (Φ w) (L_n (Φ w))) = 1
  rw [← ContinuousLinearMap.comp_apply, hcomp_eq]
  exact hLn.coeff_last_eq_one (Φ w)

private noncomputable def polySubst {ι κ : Type*} (P : ι → Poly κ) :
    Poly ι →ₐ[ℂ] Poly κ :=
  MvPolynomial.aeval (Sum.elim P (fun i => Poly.conjPoly (P i)))

private theorem zeval_polySubst {ι κ : Type*} (P : ι → Poly κ) (q : Poly ι) (x : κ → ℂ) :
    Poly.zeval (polySubst P q) x = Poly.zeval q (fun i => Poly.zeval (P i) x) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [polySubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Poly.zeval_C, Poly.zeval_C]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Poly.zeval_add, hp₁, hp₂]
  | mul_X p₁ s ih =>
    rw [map_mul, Poly.zeval_mul, ih, Poly.zeval_mul]
    congr 1
    rw [polySubst, MvPolynomial.aeval_X]
    cases s with
    | inl i =>
      rw [Sum.elim_inl]
      change Poly.zeval (P i) x = Poly.zeval (Poly.z i) (fun j => Poly.zeval (P j) x)
      rw [Poly.zeval_z]
    | inr i =>
      rw [Sum.elim_inr, Poly.zeval_conjPoly]
      change conj (Poly.zeval (P i) x) = Poly.zeval (Poly.zbar i) (fun j => Poly.zeval (P j) x)
      rw [Poly.zeval_zbar]

private noncomputable def polyRestrictAxis {n : ℕ} (j₁ : Fin n) (Q : Poly (Fin n)) :
    Poly (Fin 1) :=
  MvPolynomial.aeval
    (Sum.elim (fun i => if i = j₁ then Poly.z (0 : Fin 1) else 0)
      (fun i => if i = j₁ then Poly.zbar (0 : Fin 1) else 0)) Q

private theorem zeval_polyRestrictAxis {n : ℕ} (j₁ : Fin n) (Q : Poly (Fin n)) (θ : ℂ) :
    Poly.zeval (polyRestrictAxis j₁ Q) (fun _ => θ) = Poly.toFn Q (θ • (Cn.e j₁ : Cn n)) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp [polyRestrictAxis, Poly.toFn]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [show polyRestrictAxis j₁ (p₁ + p₂) = polyRestrictAxis j₁ p₁ + polyRestrictAxis j₁ p₂ from
      map_add _ _ _]
    rw [Poly.zeval_add, hp₁, hp₂]
    simp [Poly.toFn, Poly.zeval]
  | mul_X p₁ s ih =>
    rw [show polyRestrictAxis j₁ (p₁ * MvPolynomial.X s) =
        polyRestrictAxis j₁ p₁ * polyRestrictAxis j₁ (MvPolynomial.X s) from map_mul _ _ _]
    rw [Poly.zeval_mul, ih]
    simp only [Poly.toFn, Poly.zeval_mul]
    congr 1
    dsimp only [polyRestrictAxis]
    rw [MvPolynomial.aeval_X]
    cases s with
    | inl i =>
      simp only [Sum.elim_inl]
      by_cases hi : i = j₁
      · subst hi; simp [Poly.zeval, Poly.z, Cn.e]
      · simp [Poly.zeval, Cn.e, hi]
    | inr i =>
      simp only [Sum.elim_inr]
      by_cases hi : i = j₁
      · subst hi; simp [Poly.zeval, Poly.zbar, Cn.e]
      · simp [Poly.zeval, Cn.e, hi]

@[simp] private theorem polyRestrictAxis_C {n : ℕ} (j₁ : Fin n) (c : ℂ) :
    polyRestrictAxis j₁ (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [polyRestrictAxis]

@[simp] private theorem polyRestrictAxis_zero {n : ℕ} (j₁ : Fin n) :
    polyRestrictAxis j₁ 0 = 0 := by
  simp [polyRestrictAxis]

private noncomputable def polyFlat1D (P : Poly (Fin 1)) : Poly (Fin 1) :=
  MvPolynomial.aeval
    (Sum.elim (fun _ : Fin 1 => Poly.z (0 : Fin 1)) (fun _ : Fin 1 => -Poly.z (0 : Fin 1))) P

private theorem isHolomorphic_polyFlat1D (P : Poly (Fin 1)) :
    (polyFlat1D P).IsHolomorphic := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [polyFlat1D, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact Poly.isHolomorphic_C c
  | add p₁ p₂ hp₁ hp₂ =>
    dsimp only [polyFlat1D] at hp₁ hp₂ ⊢
    rw [map_add]
    exact hp₁.add hp₂
  | mul_X p₁ s ih =>
    dsimp only [polyFlat1D] at ih ⊢
    rw [map_mul, MvPolynomial.aeval_X]
    cases s with
    | inl _ => exact ih.mul (Poly.isHolomorphic_z 0)
    | inr _ => exact ih.mul (Poly.isHolomorphic_z 0).neg

private theorem zeval_polyFlat1D_of_re_zero (P : Poly (Fin 1)) {θ : ℂ} (hθ : θ.re = 0) :
    Poly.zeval (polyFlat1D P) (fun _ => θ) = Poly.zeval P (fun _ => θ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [polyFlat1D]
  | add p₁ p₂ hp₁ hp₂ =>
    dsimp only [polyFlat1D] at hp₁ hp₂ ⊢
    rw [map_add, Poly.zeval_add, hp₁, hp₂, Poly.zeval_add]
  | mul_X p₁ s ih =>
    dsimp only [polyFlat1D] at ih ⊢
    rw [map_mul, Poly.zeval_mul, ih, Poly.zeval_mul]
    congr 1
    rw [MvPolynomial.aeval_X]
    cases s with
    | inl i =>
      rw [Subsingleton.elim i 0]
      simp [Poly.zeval, Poly.z]
    | inr i =>
      rw [Subsingleton.elim i 0]
      have hconj : conj θ = -θ := by
        apply Complex.ext <;> simp [hθ]
      simp [Poly.zeval, Poly.z, hconj]

@[simp] private theorem polyFlat1D_C (c : ℂ) :
    polyFlat1D (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [polyFlat1D]

@[simp] private theorem polyFlat1D_zero :
    polyFlat1D 0 = 0 := by
  simp [polyFlat1D]

private theorem poly_fin1_eq_zero_of_re_zero {P : Poly (Fin 1)} (hhol : P.IsHolomorphic)
    (hzero : ∀ θ : ℂ, θ.re = 0 → Poly.zeval P (fun _ => θ) = 0) :
    ∀ θ : ℂ, Poly.zeval P (fun _ => θ) = 0 := by
  let toPolyC : Poly (Fin 1) →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => Polynomial.X) (fun _ : Fin 1 => (0 : Polynomial ℂ)))
  have heval : ∀ θ : ℂ, Polynomial.eval θ (toPolyC P) = Poly.zeval P (fun _ => θ) := by
    intro θ
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, Polynomial.eval_finsetSum, Poly.zeval, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hc : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    let α : Fin 1 → ℕ := fun i => d (Sum.inl i)
    let β : Fin 1 → ℕ := fun i => d (Sum.inr i)
    have hβ0 : β = 0 := hhol α β (by rw [Poly.zcoeff, Poly.biIdx_surj]; exact hc)
    have hd_inr : d (Sum.inr 0) = 0 := congrFun hβ0 0
    have hd_eq : d = Finsupp.single (Sum.inl (0 : Fin 1)) (d (Sum.inl 0)) := by
      ext s
      rcases s with i | i
      · rw [Subsingleton.elim i 0]; simp
      · rw [Subsingleton.elim i 0, hd_inr]; simp
    rw [hd_eq]
    change Polynomial.eval θ
        (MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => Polynomial.X) (fun _ : Fin 1 => (0 : Polynomial ℂ)))
          (MvPolynomial.monomial (Finsupp.single (Sum.inl 0) (d (Sum.inl 0)))
            (P.coeff (Finsupp.single (Sum.inl 0) (d (Sum.inl 0)))))) =
      MvPolynomial.eval (Sum.elim (fun _ => θ) (fun _ => conj θ))
        (MvPolynomial.monomial (Finsupp.single (Sum.inl 0) (d (Sum.inl 0)))
          (P.coeff (Finsupp.single (Sum.inl 0) (d (Sum.inl 0)))))
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, MvPolynomial.eval_monomial]
    have hprod1 : (Finsupp.single (Sum.inl (0 : Fin 1)) (d (Sum.inl 0))).prod
        (fun x e => (Sum.elim (fun _ : Fin 1 => Polynomial.X) (fun _ : Fin 1 => (0 : Polynomial ℂ)) x) ^ e) =
        Polynomial.X ^ (d (Sum.inl 0)) := by
      simp [Finsupp.prod_single_index]
    have hprod2 : (Finsupp.single (Sum.inl (0 : Fin 1)) (d (Sum.inl 0))).prod
        (fun x e => (Sum.elim (fun _ : Fin 1 => θ) (fun _ : Fin 1 => conj θ) x) ^ e) =
        θ ^ (d (Sum.inl 0)) := by
      simp [Finsupp.prod_single_index]
    rw [hprod1, hprod2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  let q : Polynomial ℂ := toPolyC P
  have hq0 : q = 0 := by
    by_contra hne
    have hinf : (Set.range (fun t : ℝ => Complex.I * (t : ℂ))).Infinite := by
      refine Set.infinite_range_of_injective fun t₁ t₂ h => ?_
      have := congrArg Complex.im h
      simpa using this
    have hsub : Set.range (fun t : ℝ => Complex.I * (t : ℂ)) ⊆ (q.roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      rw [show Polynomial.eval (Complex.I * (t : ℂ)) q =
          Polynomial.eval (Complex.I * (t : ℂ)) (toPolyC P) from rfl, heval (Complex.I * (t : ℂ))]
      exact hzero (Complex.I * (t : ℂ)) (by simp)
    exact (hinf.mono hsub) q.roots.toFinset.finite_toSet
  intro θ
  rw [← heval θ, show toPolyC P = q from rfl, hq0, Polynomial.eval_zero]

private theorem isRealPoly_curve_variation_var {N : ℕ} {r : Cn N → ℝ} (hr : DF78.IsRealPoly r)
    {γ Y : ℂ → Cn N}
    (hγ : ∀ a : Fin N,
      ∃ P : Poly (Fin 1), P.IsHolomorphic ∧ ∀ θ : ℂ, γ θ a = Poly.zeval P (fun _ => θ))
    (hY : ∀ a : Fin N,
      ∃ P : Poly (Fin 1), P.IsHolomorphic ∧ ∀ θ : ℂ, Y θ a = Poly.zeval P (fun _ => θ)) :
    DF78.IsRealPoly (fun w : Cn 2 => r (γ (w 1) + (w 0) • Y (w 1))) := by
  rcases hr with ⟨pr, hpr⟩
  choose Pγ _ hPγ_eq using hγ
  choose PY _ hPY_eq using hY
  let lift1 (Q : Poly (Fin 1)) : Poly (Fin 2) :=
    MvPolynomial.rename (Sum.map (fun _ : Fin 1 => (1 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2))) Q
  have hlift1 : ∀ (Q : Poly (Fin 1)) (w : Cn 2),
      Poly.zeval (lift1 Q) (fun j => w j) = Poly.zeval Q (fun _ => w 1) := by
    intro Q w
    change MvPolynomial.eval (Sum.elim (fun j => w j) (fun j => conj (w j)))
        (MvPolynomial.rename (Sum.map (fun _ => (1 : Fin 2)) (fun _ => (1 : Fin 2))) Q) =
      MvPolynomial.eval (Sum.elim (fun _ => w 1) (fun _ => conj (w 1))) Q
    rw [MvPolynomial.eval_rename]
    apply congrArg (fun f => MvPolynomial.eval f Q)
    funext s
    cases s <;> rfl
  let S : Fin N → Poly (Fin 2) := fun a => lift1 (Pγ a) + Poly.z (0 : Fin 2) * lift1 (PY a)
  refine ⟨polySubst S pr, ?_⟩
  funext w
  have hS : ∀ a : Fin N,
      Poly.zeval (S a) (fun j => w j) = (γ (w 1) + (w 0) • Y (w 1)) a := by
    intro a
    simp only [S, Poly.zeval_add, Poly.zeval_mul, Poly.zeval_z, hlift1, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [hPγ_eq a (w 1), hPY_eq a (w 1)]
  change cplx r (γ (w 1) + (w 0) • Y (w 1)) = Poly.toFn (polySubst S pr) w
  rw [hpr, Poly.toFn, Poly.toFn, zeval_polySubst]
  congr 1
  funext a
  exact (hS a).symm

private theorem isUnit_of_mulVec_eq_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ c : Fin m → ℂ, M.mulVec c = 0 → c = 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hc_ne (h c hc0)

private theorem det_eq_of_blockTriangular {m : ℕ} {α : Type*} [DecidableEq α] [LinearOrder α]
    (b : Fin m → α) (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.BlockTriangular b) (hB : B.BlockTriangular b)
    (hdiag : ∀ i j : Fin m, b i = b j → A i j = B i j) :
    A.det = B.det := by
  rw [Catlin.Cited.blockTriangularDet hA, Catlin.Cited.blockTriangularDet hB]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  ext ⟨i, hi⟩ ⟨j, hj⟩
  exact hdiag i j (hi.trans hj.symm)

private theorem linearIndependent_of_submatrix_det_ne_zero {n m : ℕ}
    (idx : Fin m → Fin n) (v : Fin m → Cn n)
    (hdet : (Matrix.of fun i j : Fin m => v j (idx i)).det ≠ 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => v j (idx i)
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hmul : M.mulVec c = 0 := by
    funext i
    have hcoord := congrArg (fun x : Cn n => x (idx i)) hc
    have hproj : (∑ r : Fin m, c r • v r).ofLp (idx i) = ∑ r : Fin m, c r * v r (idx i) := by
      rw [show (∑ r : Fin m, c r • v r).ofLp (idx i) =
          (EuclideanSpace.proj (idx i) : Cn n →L[ℂ] ℂ) (∑ r : Fin m, c r • v r) from rfl,
        map_sum]
      rfl
    have h0 : (0 : Cn n) (idx i) = 0 := rfl
    change (∑ j : Fin m, M i j * c j) = 0
    have hsum : (∑ j : Fin m, M i j * c j) = ∑ j : Fin m, c j * v j (idx i) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum, ← hproj]
    exact hcoord.trans h0
  exact fun r => congrFun (Matrix.mulVec_injective_of_isUnit hunit
    (hmul.trans (Matrix.mulVec_zero M).symm)) r

private theorem rankOnR_step1 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let γ : ℂ → Cn n := fun θ => θ • (Cn.e j₁ : Cn n)
    let idxHead : Fin p → Fin n := fun i => ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩
    let idxTail : Fin (n - (p + 1)) → Fin n := fun r => ⟨p + 1 + r.val, by omega⟩
    (DF78.IsRealPoly ρ₁ ∧ IsPshOn Set.univ ρ₁ ∧ (∀ θ : ℂ, ρ₁ (γ θ) = 0)) ∧
    ((∀ w : Cn n, dz ⟨0, B.hn⟩ (cplx ρ₁) w = 1) ∧
      (∀ w : Cn n, Module.finrank ℂ (holTangent ρ₁ w) = n - 1)) ∧
    ((∀ k : Fin n, 1 ≤ k.val → ∀ w : Cn n, (L' k).apply (cplx ρ₁) w = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → ∀ l : Fin n, 1 ≤ l.val → l.val ≤ p → ∀ w : Cn n,
        LeviForm ρ₁ w (L' k w) (L' l w) = 0)) ∧
    (∃ G : Matrix (Fin p) (Fin p) ℂ, G.PosDef ∧
      ∀ (w : Cn n) (i j : Fin p),
        LeviForm ρ₁ w (L' (idxHead i) w) (L' (idxHead j) w) = G i j) ∧
    IsUnit (Matrix.of fun i j : Fin (n - (p + 1)) => L' (idxTail j) 0 (idxTail i)) ∧
    (∀ θ : ℂ, θ.re = 0 → ∀ k : Fin n, p + 1 ≤ k.val →
      L' k (γ θ) ∈ DF78.nullSpace ρ₁ (γ θ)) ∧
    (∀ k : Fin n, 1 ≤ k.val → ∀ j : Fin n,
      ∃ Q : Poly (Fin n), Q ∈ Hclass Λ.recip (Λ.recip j - Λ.recip k) ∧
        (L' k).coeff j = Poly.toFn Q) := by
  intro ρ₁ L' j₁ γ idxHead idxTail
  have hBp := Bprime B Λ hT L_n hLn hm
  dsimp only at hBp
  obtain ⟨B', hB'_data, _, hB'_psh, _, _⟩ := hBp.1.1
  have hB'_r : B'.r = rhoFn B.toBoundaryData Λ.recip L_n := congrArg BoundaryData.r hB'_data
  have hB'_L : B'.L = (bPrimeData B.toBoundaryData Λ.recip L_n).L := congrArg BoundaryData.L hB'_data
  have hρ1_eq : B'.r1 = ρ₁ := by
    change B'.r ⟨0, B'.hn⟩ = rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    rw [hB'_r]
  have hL'_eq_B' : ∀ k : Fin n, k.val < n - 1 → L' k = B'.L k := by
    intro k hk
    have hne : k.val + 1 ≠ n := by omega
    simp only [L', fieldLPrime, hne, ↓reduceIte, hB'_L]
  have hρ₁_smooth : ContDiffOn ℝ ∞ ρ₁ Set.univ := hρ1_eq ▸ B'.r1_def.smooth
  have hρ₁_psh : IsPshOn Set.univ ρ₁ := hρ1_eq ▸ hB'_psh
  have hV := VinBoundary B Λ hT L_n hLn hm
  dsimp only at hV
  have hM := rankOnMprime B Λ hT L_n hLn hm
  dsimp only at hM
  have hlam : ∀ i : Fin n, 0 < Λ.toRealTuple i :=
    fun i => lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (hT.isStandard.isFinite i))
  have hrec : (fun i : Fin n => 1 / Λ.toRealTuple i) = Λ.recip := by
    funext i; simp [Weight.toRealTuple]
  have hF1 : DF78.IsRealPoly ρ₁ ∧ IsPshOn Set.univ ρ₁ ∧ (∀ θ : ℂ, ρ₁ (γ θ) = 0) := by
    rcases hBp.1.2.1 ⟨0, B.hn⟩ (Or.inl rfl) with ⟨P, _, hP⟩
    refine ⟨⟨P, hP⟩, hρ₁_psh, fun θ => ?_⟩
    apply hV.1 (γ θ)
    apply axisR_subset_subspaceV Λ.recip L_n
    simp only [axisR, B.hn, ↓reduceDIte]
    exact smul_e_mem_coordAxis j₁ θ
  have hF2 : (∀ w : Cn n, dz ⟨0, B.hn⟩ (cplx ρ₁) w = 1) ∧
      (∀ w : Cn n, Module.finrank ℂ (holTangent ρ₁ w) = n - 1) := by
    refine ⟨hBp.1.2.2.2.2.1, fun w => ?_⟩
    have hker : LinearMap.ker (dAtLin (cplx ρ₁) w) = holTangent ρ₁ w := rfl
    have hsurj : Function.Surjective (dAtLin (cplx ρ₁) w) := by
      intro c
      refine ⟨c • Cn.e ⟨0, B.hn⟩, ?_⟩
      have hqe : dAtLin (cplx ρ₁) w (Cn.e ⟨0, B.hn⟩) = 1 := by
        simpa [dAtLin, dAt_def] using hBp.1.2.2.2.2.1 w
      rw [map_smul, hqe, smul_eq_mul, mul_one]
    have hrn := LinearMap.finrank_range_add_finrank_ker (dAtLin (cplx ρ₁) w)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, finrank_Cn, hker] at hrn
    omega
  have hF3_tang : ∀ k : Fin n, 1 ≤ k.val → ∀ w : Cn n, (L' k).apply (cplx ρ₁) w = 0 := by
    intro k hk w
    by_cases hkp : k.val ≤ p
    · have hklt : k.val < n - 1 := by have := B.hpv; omega
      rw [hL'_eq_B' k hklt, ← hρ1_eq]
      exact B'.bs1_tang k hk hkp w (Set.mem_univ w)
    · have hk1 : p + 1 ≤ k.val := by omega
      by_cases hklt : k.val < n - 1
      · exact (hBp.2.2.2.2.2.1 k hk1 hklt w).1
      · have hkn : k.val + 1 = n := by have := k.isLt; omega
        have hLk : L' k = fieldLnPrime B.toBoundaryData Λ.recip L_n := by
          simp [L', fieldLPrime, hkn]
        rw [hLk]
        exact hBp.1.2.2.2.1.1 w (Set.mem_univ w)
  have hF3_levi : ∀ k : Fin n, p + 1 ≤ k.val → ∀ l : Fin n, 1 ≤ l.val → l.val ≤ p →
      ∀ w : Cn n, LeviForm ρ₁ w (L' k w) (L' l w) = 0 := by
    intro k hk l hl1 hlp w
    have hllt : l.val < n - 1 := by have := B.hpv; omega
    rw [LeviForm, ← CVField.ddbar_ofHol_ofBar, hL'_eq_B' l hllt]
    by_cases hklt : k.val < n - 1
    · rw [hL'_eq_B' k hklt, ← hρ1_eq]
      exact (B'.bs2_a k hk hklt).2.1 l hl1 hlp w (Set.mem_univ w)
    · have hkn : k.val + 1 = n := by have := k.isLt; omega
      have hLk : L' k = fieldLnPrime B.toBoundaryData Λ.recip L_n := by
        simp [L', fieldLPrime, hkn]
      rw [hLk, hB'_L]
      dsimp only [ρ₁, rhoFn]
      exact hBp.1.2.2.2.1.2.1 l hl1 hlp w (Set.mem_univ w)
  have hF4 : ∃ G : Matrix (Fin p) (Fin p) ℂ, G.PosDef ∧
      ∀ (w : Cn n) (i j : Fin p),
        LeviForm ρ₁ w (L' (idxHead i) w) (L' (idxHead j) w) = G i j := by
    let G : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun i j : Fin p =>
        CVField.ddbar (cplx B'.r1)
          (CVField.ofHol (B'.L ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩))
          (CVField.ofBar (B'.L ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩)) 0
    have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr B'.bs1_inv
    have hG_eq : ∀ (w : Cn n) (i j : Fin p),
        LeviForm ρ₁ w (L' (idxHead i) w) (L' (idxHead j) w) = G i j := by
      intro w i j
      let i' : Fin n := idxHead i
      let j' : Fin n := idxHead j
      have hi1 : 1 ≤ i'.val := by dsimp [i', idxHead]; omega
      have hip : i'.val ≤ p := by dsimp [i', idxHead]; omega
      have hj1 : 1 ≤ j'.val := by dsimp [j', idxHead]; omega
      have hjp : j'.val ≤ p := by dsimp [j', idxHead]; omega
      have hi_lt : i'.val < n - 1 := by have := B.hpv; omega
      have hj_lt : j'.val < n - 1 := by have := B.hpv; omega
      have hcalc := (Vclass.calculus Λ).2
      have hρ1_H : cplx ρ₁ ∈ HclassFn Λ.recip 1 := by
        have h := hBp.1.2.1 ⟨0, B.hn⟩ (Or.inl rfl)
        have h0 : Λ ⟨0, B.hn⟩ = 1 := hT.isStandard.hasBaseWeights.1 B.hn
        rwa [Weight.recip_apply, h0, wtRecip_one] at h
      have hLi_H : CVField.ofHol (L' i') ∈ HclassVF Λ.recip (2⁻¹ : ℝ) := by
        have h := ofHol_mem_HclassVF (hBp.1.2.2.1 i' hi1)
        have hi2 : Λ i' = ((2 : ℝ) : WithTop ℝ) := hT.isStandard.hasBaseWeights.2 i' hi1 hip
        rwa [Weight.recip_apply, hi2, wtRecip_coe] at h
      have hLj_H : CVField.ofBar (L' j') ∈ HclassVF Λ.recip (2⁻¹ : ℝ) := by
        have h := ofBar_mem_HclassVF (hBp.1.2.2.1 j' hj1)
        have hj2 : Λ j' = ((2 : ℝ) : WithTop ℝ) := hT.isStandard.hasBaseWeights.2 j' hj1 hjp
        rwa [Weight.recip_apply, hj2, wtRecip_coe] at h
      have hdd_H : CVField.ddbar (cplx ρ₁) (CVField.ofHol (L' i')) (CVField.ofBar (L' j')) ∈
          HclassFn Λ.recip 0 := by
        have h := hcalc.2.2.2.1 1 (2⁻¹ : ℝ) (2⁻¹ : ℝ) (cplx ρ₁) hρ1_H _ hLi_H _ hLj_H
        have hsub : (1 : ℝ) - 2⁻¹ - 2⁻¹ = 0 := by norm_num
        rwa [hsub] at h
      rw [LeviForm, ← CVField.ddbar_ofHol_ofBar,
        hclassFn_zero_eq_const hT.isStandard.isFinite hdd_H w]
      have hi'_eq : i' = ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩ := rfl
      have hj'_eq : j' = ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩ := rfl
      rw [← hρ1_eq, hL'_eq_B' i' hi_lt, hL'_eq_B' j' hj_lt, hi'_eq, hj'_eq]
      rfl
    have hr₁_c2_0 : ContDiffAt ℝ 2 (cplx ρ₁) 0 :=
      (hρ₁_smooth.cplx.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ 0))).of_le (by simp)
    have hG_herm : G.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, ← hG_eq 0]
      exact (leviForm_symm hr₁_c2_0 (L' (idxHead j) 0) (L' (idxHead i) 0)).symm
    have hG_psd : G.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hG_herm, fun x => ?_⟩
      let ξ : Cn n := ∑ i : Fin p, star (x i) • L' (idxHead i) 0
      have hval : dotProduct (star x) (G.mulVec x) = LeviForm ρ₁ 0 ξ ξ := by
        have hexp : LeviForm ρ₁ 0 ξ ξ =
            ∑ j : Fin p, ∑ i : Fin p, star (x i) * x j * G i j := by
          change leviHermitianCn ρ₁ 0 hr₁_c2_0 ξ ξ = _
          dsimp only [ξ]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [LinearMap.map_smulₛₗ, smul_eq_mul]
          rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
          change (starRingEnd ℂ) (star (x j)) * (star (x i) *
            LeviForm ρ₁ 0 (L' (idxHead i) 0) (L' (idxHead j) 0)) = _
          have hcj : (starRingEnd ℂ) (star (x j)) = x j := by simp
          rw [hcj, hG_eq 0 i j]
          ring
        rw [hexp, Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have him : (dotProduct (star x) (G.mulVec x)).im = 0 :=
        DF78.isHermitian_dotProduct_mulVec_im_zero hG_herm x
      rw [RCLike.nonneg_iff]
      refine ⟨?_, him⟩
      rw [hval]
      exact hρ₁_psh.2 0 (Set.mem_univ 0) ξ
    exact ⟨G, Catlin.Cited.psdKernel_posDef_of_isUnit hG_psd hG_unit, hG_eq⟩
  have hF5 : IsUnit (Matrix.of fun i j : Fin (n - (p + 1)) => L' (idxTail j) 0 (idxTail i)) := by
    let M₀ : Matrix (Fin (n - (p + 1))) (Fin (n - (p + 1))) ℂ :=
      Matrix.of fun i j => L' (idxTail j) 0 (idxTail i)
    refine isUnit_of_mulVec_eq_zero fun c hc => ?_
    have hhead0 : ∀ (k : Fin n) (a : Fin n), p + 1 ≤ k.val → a.val < p + 1 → L' k 0 a = 0 := by
      intro k a hk ha
      rcases hBp.1.2.2.1 k (by omega) a with ⟨P, hP, hP_eq⟩
      have hP' : P ∈ Hclass (fun i => 1 / Λ.toRealTuple i) (Λ.recip a - Λ.recip k) :=
        hrec.symm ▸ hP
      have hw_pos : 0 < Λ.recip a - Λ.recip k := by
        have hk3 : Λ.recip k ≤ (3 : ℝ)⁻¹ := hT.isStandard.recip_le_third hk
        by_cases ha0 : a.val = 0
        · have ha_eq : a = ⟨0, B.hn⟩ := Fin.ext ha0
          have h1 : Λ.recip a = 1 := by
            rw [ha_eq, Weight.recip_apply, hT.isStandard.hasBaseWeights.1 B.hn, wtRecip_one]
          linarith
        · have ha1 : 1 ≤ a.val := by omega
          have hap : a.val ≤ p := by omega
          have h2 : Λ.recip a = (2 : ℝ)⁻¹ := by
            rw [Weight.recip_apply, hT.isStandard.hasBaseWeights.2 a ha1 hap, wtRecip_ofNat]
          linarith
      have h0 : Poly.toFn P 0 = 0 := (weightVars hlam hP').2.2.2.2 hw_pos
      change (L' k).coeff a 0 = 0
      rw [hP_eq]
      exact h0
    have hsum0 : (∑ r : Fin (n - (p + 1)), c r • L' (idxTail r) 0) = 0 := by
      apply Cn.ext
      intro a
      rw [show (∑ r : Fin (n - (p + 1)), c r • L' (idxTail r) 0).ofLp a =
          (EuclideanSpace.proj a : Cn n →L[ℂ] ℂ)
            (∑ r : Fin (n - (p + 1)), c r • L' (idxTail r) 0) from rfl,
        map_sum]
      change (∑ r : Fin (n - (p + 1)), c r * L' (idxTail r) 0 a) = 0
      by_cases ha : a.val < p + 1
      · refine Finset.sum_eq_zero fun r _ => ?_
        change c r * L' (idxTail r) 0 a = 0
        rw [hhead0 (idxTail r) a (by dsimp [idxTail]; omega) ha, mul_zero]
      · let i : Fin (n - (p + 1)) := ⟨a.val - (p + 1), by omega⟩
        have hai : idxTail i = a := Fin.ext (by dsimp [idxTail, i]; omega)
        have hrow := congrFun hc i
        change (∑ r : Fin (n - (p + 1)), L' (idxTail r) 0 (idxTail i) * c r) = 0 at hrow
        rw [← hai]
        rw [Finset.sum_congr rfl fun r _ => mul_comm (c r) _]
        exact hrow
    have hc_lt : ∀ m : ℕ, ∀ r : Fin (n - (p + 1)),
        r.val = m → p + 1 + r.val < n - 1 → c r = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro r hrm hrlt
        let k : Fin n := idxTail r
        have hk1 : p + 1 ≤ k.val := by dsimp [k, idxTail]; omega
        have hklt : k.val < n - 1 := by dsimp [k, idxTail]; omega
        have hd_sum : dAt (cplx (B'.r k)) 0
            (∑ r' : Fin (n - (p + 1)), c r' • L' (idxTail r') 0) = 0 := by
          rw [hsum0]
          simp [dAt_def]
        change dAtLin (cplx (B'.r k)) 0
            (∑ r' : Fin (n - (p + 1)), c r' • L' (idxTail r') 0) = 0 at hd_sum
        rw [map_sum] at hd_sum
        have hterm : ∀ r' : Fin (n - (p + 1)),
            dAtLin (cplx (B'.r k)) 0 (c r' • L' (idxTail r') 0) =
              if r' = r then c r * (B'.L k).apply (cplx (B'.r k)) 0 else 0 := by
          intro r'
          rw [map_smul, smul_eq_mul]
          by_cases hlt' : r'.val < r.val
          · have hr'ne : r' ≠ r := Fin.ne_of_val_ne (by omega)
            have hc'0 : c r' = 0 := ih r'.val (hrm ▸ hlt') r' rfl (by omega)
            simp [hr'ne, hc'0]
          · by_cases heq' : r' = r
            · rw [heq']
              simp only [↓reduceIte, dAtLin, LinearMap.coe_mk, AddHom.coe_mk,
                dAt_eq_dzDir, ← VField.apply_eq_dzDir]
              change c r * (L' k).apply (cplx (B'.r k)) 0 = _
              rw [hL'_eq_B' k hklt]
            · have hgt' : r.val < r'.val := by
                have hne_val : r'.val ≠ r.val := fun h => heq' (Fin.ext h)
                omega
              simp only [heq', ↓reduceIte]
              let k' : Fin n := idxTail r'
              have hk'k : k.val < k'.val := by dsimp [k, k', idxTail]; omega
              have hk'0 : dAt (cplx (B'.r k)) 0 (L' k' 0) = 0 := by
                rw [dAt_eq_dzDir, ← VField.apply_eq_dzDir]
                by_cases hk'lt : k'.val < n - 1
                · rw [hL'_eq_B' k' hk'lt]
                  exact (B'.bs2_a k' (by omega) hk'lt).2.2 k hk1 hk'k 0 (Set.mem_univ 0)
                · have hk'n : k'.val + 1 = n := by have := k'.isLt; omega
                  have hLk' : L' k' = fieldLnPrime B.toBoundaryData Λ.recip L_n := by
                    simp [L', fieldLPrime, hk'n]
                  rw [hLk', hB'_r]
                  exact hBp.1.2.2.2.1.2.2 k hk1 hklt 0 (Set.mem_univ 0)
              change c r' * dAt (cplx (B'.r k)) 0 (L' k' 0) = 0
              rw [hk'0, mul_zero]
        rw [Finset.sum_congr rfl fun r' _ => hterm r', Finset.sum_ite_eq'] at hd_sum
        simp only [Finset.mem_univ, ↓reduceIte] at hd_sum
        have hdiag_ne : (B'.L k).apply (cplx (B'.r k)) 0 ≠ 0 := B'.bs2_e k hk1 hklt
        exact (mul_eq_zero.mp hd_sum).resolve_right hdiag_ne
    funext r
    by_cases hrlt : p + 1 + r.val < n - 1
    · exact hc_lt r.val r rfl hrlt
    · have hr_eq : p + 1 + r.val = n - 1 := by have := r.isLt; omega
      have hlast_term : c r • L' (idxTail r) 0 = 0 := by
        have hsingle : (∑ r' : Fin (n - (p + 1)), c r' • L' (idxTail r') 0) =
            c r • L' (idxTail r) 0 := by
          rw [Finset.sum_eq_single r]
          · intro r' _ hr'ne
            have hr'lt : p + 1 + r'.val < n - 1 := by
              have := r'.isLt
              have hval_ne : r'.val ≠ r.val := fun h => hr'ne (Fin.ext h)
              omega
            simp [hc_lt r'.val r' rfl hr'lt]
          · intro hr_mem
            exact False.elim (hr_mem (Finset.mem_univ r))
        rwa [hsingle] at hsum0
      have hk_last : idxTail r = ⟨n - 1, Nat.sub_lt B.hn Nat.zero_lt_one⟩ := Fin.ext hr_eq
      have hL'_last : L' (idxTail r) = fieldLnPrime B.toBoundaryData Λ.recip L_n := by
        rw [hk_last]
        exact fieldLPrime_last B.hn B.toBoundaryData Λ.recip L_n
      rw [hL'_last] at hlast_term
      have hcoord := congrArg (fun v : Cn n => v ⟨n - 1, Nat.sub_lt B.hn Nat.zero_lt_one⟩) hlast_term
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        fieldLnPrime_last_coeff_eq_one B.hn B.toBoundaryData hLn.toIsCodimOneField 0,
        mul_one] at hcoord
      exact hcoord
  have hF6 : ∀ θ : ℂ, θ.re = 0 → ∀ k : Fin n, p + 1 ≤ k.val →
      L' k (γ θ) ∈ DF78.nullSpace ρ₁ (γ θ) := by
    intro θ hθ k hk
    have hT_mem : γ θ ∈ curveT B.toBoundaryData Λ.recip L_n := by
      rw [hBp.2.2.1]
      refine ⟨θ.im, ?_⟩
      congr 1
      apply Complex.ext <;> simp [hθ]
    exact hM.1 (γ θ) hT_mem.1 k hk
  have hF7 : ∀ k : Fin n, 1 ≤ k.val → ∀ j : Fin n,
      ∃ Q : Poly (Fin n), Q ∈ Hclass Λ.recip (Λ.recip j - Λ.recip k) ∧
        (L' k).coeff j = Poly.toFn Q :=
    fun k hk j => hBp.1.2.2.1 k hk j
  exact ⟨hF1, hF2, ⟨hF3_tang, hF3_levi⟩, hF4, hF5, hF6, hF7⟩

private theorem rankOnR_step8 {n p : ℕ}
    (Λ : Weight n) (hfin : Λ.IsFinite)
    (L' : Fin n → VField n)
    (Pflat : Fin n → Fin n → Poly (Fin 1))
    (Y : Fin n → ℂ → Cn n)
    (hY_def : ∀ k θ j, Y k θ j = Poly.zeval (Pflat k j) (fun _ => θ))
    (idxTail : Fin (n - (p + 1)) → Fin n)
    (hidx_ge : ∀ r, p + 1 ≤ (idxTail r).val)
    (hM₀_unit : IsUnit (Matrix.of fun i j : Fin (n - (p + 1)) => L' (idxTail j) 0 (idxTail i)))
    (hF7 : ∀ k : Fin n, 1 ≤ k.val → ∀ j : Fin n,
      ∃ Q : Poly (Fin n), Q ∈ Hclass Λ.recip (Λ.recip j - Λ.recip k) ∧
        (L' k).coeff j = Poly.toFn Q)
    (hPflat_const : ∀ k : Fin n, p + 1 ≤ k.val → ∀ j : Fin n, Λ j = Λ k →
      ∀ θ : ℂ, Poly.zeval (Pflat k j) (fun _ => θ) = L' k 0 j)
    (hPflat_zero : ∀ k : Fin n, p + 1 ≤ k.val → ∀ j : Fin n, Λ k < Λ j →
      Pflat k j = 0) :
    (∀ θ : ℂ, LinearIndependent ℂ (fun r : Fin (n - (p + 1)) => Y (idxTail r) θ)) ∧
    (∀ w : Cn n, LinearIndependent ℂ (fun r : Fin (n - (p + 1)) => L' (idxTail r) w)) := by
  have hlam : ∀ i : Fin n, 0 < Λ.toRealTuple i :=
    fun i => lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (hfin i))
  have hrec : (fun i : Fin n => 1 / Λ.toRealTuple i) = Λ.recip := by
    funext i; simp [Weight.toRealTuple]
  let b : Fin (n - (p + 1)) → WithTop ℝ := fun r => Λ (idxTail r)
  let M₀ : Matrix (Fin (n - (p + 1))) (Fin (n - (p + 1))) ℂ :=
    Matrix.of fun i j => L' (idxTail j) 0 (idxTail i)
  have hM₀_det : M₀.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M₀).mp hM₀_unit)
  have hL_tri_zero : ∀ (w : Cn n) (i j : Fin (n - (p + 1))),
      b j < b i → L' (idxTail j) w (idxTail i) = 0 := by
    intro w i j hlt
    have hj_ge : p + 1 ≤ (idxTail j).val := hidx_ge j
    obtain ⟨Q, hQ_mem, hQ_eq⟩ := hF7 (idxTail j) (by omega) (idxTail i)
    have hQ_mem' : Q ∈ Hclass (fun s => 1 / Λ.toRealTuple s)
        (Λ.recip (idxTail i) - Λ.recip (idxTail j)) := hrec.symm ▸ hQ_mem
    have hneg : Λ.recip (idxTail i) - Λ.recip (idxTail j) < 0 := by
      have hlt' : Λ.recip (idxTail i) < Λ.recip (idxTail j) :=
        (wtRecip_lt_wtRecip_iff (Λ.one_le (idxTail j)) (Λ.one_le (idxTail i))).mpr hlt
      linarith
    have hQ0 : Q = 0 := (weightVars hlam hQ_mem').1.1 hneg
    change (L' (idxTail j)).coeff (idxTail i) w = 0
    rw [hQ_eq, hQ0]
    simp [Poly.toFn, Poly.zeval]
  have htri0 : M₀.BlockTriangular b := fun i j hlt => hL_tri_zero 0 i j hlt
  have hM_det : ∀ w : Cn n,
      (Matrix.of fun i j : Fin (n - (p + 1)) => L' (idxTail j) w (idxTail i)).det = M₀.det := by
    intro w
    refine det_eq_of_blockTriangular b _ M₀ (fun i j hlt => hL_tri_zero w i j hlt) htri0
      fun i j hΛ_eq => ?_
    dsimp only [b] at hΛ_eq
    have hj_ge : p + 1 ≤ (idxTail j).val := hidx_ge j
    obtain ⟨Q, hQ_mem, hQ_eq⟩ := hF7 (idxTail j) (by omega) (idxTail i)
    have hQ_mem' : Q ∈ Hclass (fun s => 1 / Λ.toRealTuple s)
        (Λ.recip (idxTail i) - Λ.recip (idxTail j)) := hrec.symm ▸ hQ_mem
    have h0 : Λ.recip (idxTail i) - Λ.recip (idxTail j) = 0 := by
      rw [Weight.recip_apply, Weight.recip_apply, hΛ_eq, sub_self]
    obtain ⟨c, hc⟩ := (weightVars hlam hQ_mem').1.2 h0
    change (L' (idxTail j)).coeff (idxTail i) w = (L' (idxTail j)).coeff (idxTail i) 0
    rw [hQ_eq, hc, Poly.toFn, Poly.zeval_C, Poly.toFn, Poly.zeval_C]
  have hMflat_det : ∀ θ : ℂ,
      (Matrix.of fun i j : Fin (n - (p + 1)) => Y (idxTail j) θ (idxTail i)).det = M₀.det := by
    intro θ
    refine det_eq_of_blockTriangular b _ M₀ ?_ htri0 fun i j hΛ_eq => ?_
    · intro i j hlt
      simp only [Matrix.of_apply]
      rw [hY_def]
      rw [hPflat_zero (idxTail j) (hidx_ge j) (idxTail i) hlt]
      simp [Poly.zeval]
    · dsimp only [b] at hΛ_eq
      simp only [Matrix.of_apply]
      rw [hY_def]
      exact hPflat_const (idxTail j) (hidx_ge j) (idxTail i) hΛ_eq θ
  refine ⟨fun θ => ?_, fun w => ?_⟩
  · exact linearIndependent_of_submatrix_det_ne_zero idxTail _ (by rw [hMflat_det θ]; exact hM₀_det)
  · exact linearIndependent_of_submatrix_det_ne_zero idxTail _ (by rw [hM_det w]; exact hM₀_det)

private theorem rankOnR_step9 {n p : ℕ} (hpn : p + 1 ≤ n)
    (ρ₁ : Cn n → ℝ) (hρ₁_smooth : ContDiffOn ℝ ∞ ρ₁ Set.univ)
    (L' : Fin n → VField n) (Y : Fin n → ℂ → Cn n) (γ : ℂ → Cn n)
    (idxHead : Fin p → Fin n) (hhead_pos : ∀ i, 1 ≤ (idxHead i).val)
    (idxTail : Fin (n - (p + 1)) → Fin n) (htail_ge : ∀ r, p + 1 ≤ (idxTail r).val)
    (hfin_T : ∀ w : Cn n, Module.finrank ℂ (holTangent ρ₁ w) = n - 1)
    (hF3_tang : ∀ k : Fin n, 1 ≤ k.val → ∀ w : Cn n, (L' k).apply (cplx ρ₁) w = 0)
    (G : Matrix (Fin p) (Fin p) ℂ) (hG_posdef : G.PosDef)
    (hG_eq : ∀ (w : Cn n) (i j : Fin p),
      LeviForm ρ₁ w (L' (idxHead i) w) (L' (idxHead j) w) = G i j)
    (hstep7 : ∀ k : Fin n, p + 1 ≤ k.val → ∀ θ : ℂ, Y k θ ∈ DF78.nullSpace ρ₁ (γ θ))
    (hstep8_1 : ∀ θ : ℂ, LinearIndependent ℂ (fun r : Fin (n - (p + 1)) => Y (idxTail r) θ))
    (θ : ℂ) :
    let w := γ θ
    let W_w : Submodule ℂ (Cn n) :=
      Submodule.span ℂ (Set.range fun i : Fin p => L' (idxHead i) w)
    let Y_w : Submodule ℂ (Cn n) :=
      Submodule.span ℂ (Set.range fun r : Fin (n - (p + 1)) => Y (idxTail r) θ)
    Module.finrank ℂ W_w = p ∧
    W_w ⊔ Y_w = holTangent ρ₁ w ∧
    Disjoint W_w Y_w ∧
    Disjoint W_w (DF78.nullSpace ρ₁ w) ∧
    (∀ A ∈ W_w, LeviForm ρ₁ w A A = 0 → A = 0) := by
  intro w W_w Y_w
  have hr₁_c2 : ContDiffAt ℝ 2 (cplx ρ₁) w :=
    (hρ₁_smooth.cplx.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ w))).of_le (by simp)
  let hForm : Cn n →ₗ[ℂ] Cn n →ₗ⋆[ℂ] ℂ := leviHermitianCn ρ₁ w hr₁_c2
  have hW_zero_of_levi0 : ∀ A ∈ W_w, LeviForm ρ₁ w A A = 0 → A = 0 := by
    intro A hA hAA
    refine Catlin.Cited.psdKernel_span_eq_zero_of_gram_isUnit hForm
      (fun i : Fin p => L' (idxHead i) w) ?_ ?_ hA hAA
    · have heq : (Matrix.of fun i j : Fin p => hForm (L' (idxHead i) w) (L' (idxHead j) w)) = G := by
        ext i j; exact hG_eq w i j
      rw [heq]; exact hG_posdef.posSemidef
    · have heq : (Matrix.of fun i j : Fin p => hForm (L' (idxHead i) w) (L' (idxHead j) w)) = G := by
        ext i j; exact hG_eq w i j
      rw [heq]; exact hG_posdef.isUnit
  have hli_W : LinearIndependent ℂ (fun i : Fin p => L' (idxHead i) w) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmulT : G.transpose.mulVec c = 0 := by
      funext j
      have hlevi0 : LeviForm ρ₁ w (∑ i : Fin p, c i • L' (idxHead i) w) (L' (idxHead j) w) = 0 := by
        rw [hc, LeviForm_zero_left]
      change hForm (∑ i : Fin p, c i • L' (idxHead i) w) (L' (idxHead j) w) = 0 at hlevi0
      rw [map_sum] at hlevi0
      simp only [LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul] at hlevi0
      have heq : (∑ i : Fin p, c i * hForm (L' (idxHead i) w) (L' (idxHead j) w)) =
          G.transpose.mulVec c j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change c i * LeviForm ρ₁ w (L' (idxHead i) w) (L' (idxHead j) w) = G i j * c i
        rw [hG_eq w i j, mul_comm]
      rwa [heq] at hlevi0
    have hGt : IsUnit G.transpose := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det G).mp hG_posdef.isUnit
    exact fun i => congrFun (Matrix.mulVec_injective_of_isUnit hGt
      (hmulT.trans (Matrix.mulVec_zero G.transpose).symm)) i
  have hfin_W : Module.finrank ℂ W_w = p := by
    rw [finrank_span_eq_card hli_W, Fintype.card_fin]
  have hfin_Y : Module.finrank ℂ Y_w = n - (p + 1) := by
    rw [finrank_span_eq_card (hstep8_1 θ), Fintype.card_fin]
  have hW_le_T : W_w ≤ holTangent ρ₁ w := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change L' (idxHead i) w ∈ holTangent ρ₁ w
    rw [mem_holTangent, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
    exact hF3_tang (idxHead i) (hhead_pos i) w
  have hY_le_null : Y_w ≤ DF78.nullSpace ρ₁ w := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact hstep7 (idxTail r) (htail_ge r) θ
  have hY_le_T : Y_w ≤ holTangent ρ₁ w :=
    le_trans hY_le_null (DF78.nullSpace_le_holTangent ρ₁ w)
  have hdisj_null : Disjoint W_w (DF78.nullSpace ρ₁ w) := by
    rw [Submodule.disjoint_def]
    intro A hAW hAnull
    exact hW_zero_of_levi0 A hAW (DF78.leviAt_eq_zero_right_of_mem_nullSpace hAnull A)
  have hdisj_Y : Disjoint W_w Y_w := hdisj_null.mono_right hY_le_null
  have hsup_eq_T : W_w ⊔ Y_w = holTangent ρ₁ w := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le hW_le_T hY_le_T) ?_
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W_w Y_w
    have hinf0 : Module.finrank ℂ ↥(W_w ⊓ Y_w) = 0 := by
      rw [hdisj_Y.eq_bot, finrank_bot]
    rw [hinf0, add_zero, hfin_W, hfin_Y] at hadd
    rw [hfin_T w, hadd]
    omega
  exact ⟨hfin_W, hsup_eq_T, hdisj_Y, hdisj_null, hW_zero_of_levi0⟩

private theorem rankOnR_step10 {n p : ℕ}
    (ρ₁ : Cn n → ℝ) (hρ₁_smooth : ContDiffOn ℝ ∞ ρ₁ Set.univ)
    (L' : Fin n → VField n) (Y : Fin n → ℂ → Cn n) (γ : ℂ → Cn n)
    (idxHead : Fin p → Fin n) (hhead_rng : ∀ i, 1 ≤ (idxHead i).val ∧ (idxHead i).val ≤ p)
    (idxTail : Fin (n - (p + 1)) → Fin n) (htail_ge : ∀ r, p + 1 ≤ (idxTail r).val)
    (R : Set (Cn n)) (hR : R ⊆ Set.range γ)
    (hF3_tang : ∀ k : Fin n, 1 ≤ k.val → ∀ w : Cn n, (L' k).apply (cplx ρ₁) w = 0)
    (hF3_levi : ∀ k : Fin n, p + 1 ≤ k.val → ∀ l : Fin n, 1 ≤ l.val → l.val ≤ p → ∀ w : Cn n,
      LeviForm ρ₁ w (L' k w) (L' l w) = 0)
    (hstep7 : ∀ k : Fin n, p + 1 ≤ k.val → ∀ θ : ℂ, Y k θ ∈ DF78.nullSpace ρ₁ (γ θ))
    (hstep9 : ∀ θ : ℂ,
      let w := γ θ
      let W_w : Submodule ℂ (Cn n) :=
        Submodule.span ℂ (Set.range fun i : Fin p => L' (idxHead i) w)
      let Y_w : Submodule ℂ (Cn n) :=
        Submodule.span ℂ (Set.range fun r : Fin (n - (p + 1)) => Y (idxTail r) θ)
      Module.finrank ℂ W_w = p ∧
      W_w ⊔ Y_w = holTangent ρ₁ w ∧
      Disjoint W_w Y_w ∧
      Disjoint W_w (DF78.nullSpace ρ₁ w) ∧
      (∀ A ∈ W_w, LeviForm ρ₁ w A A = 0 → A = 0)) :
    ∀ w ∈ R, ∀ k : Fin n, p + 1 ≤ k.val → L' k w ∈ DF78.nullSpace ρ₁ w := by
  intro w hw k hk
  rcases hR hw with ⟨θ, rfl⟩
  obtain ⟨_, hsup_eq_T, _, _, hW_zero_of_levi0⟩ := hstep9 θ
  have hLk_T : L' k (γ θ) ∈ holTangent ρ₁ (γ θ) := by
    rw [mem_holTangent, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
    exact hF3_tang k (by omega) (γ θ)
  rw [← hsup_eq_T, Submodule.mem_sup] at hLk_T
  rcases hLk_T with ⟨A, hAW, Bvec, hBY, hAB⟩
  have hB_null : Bvec ∈ DF78.nullSpace ρ₁ (γ θ) := by
    have hY_le_null : Submodule.span ℂ (Set.range fun r : Fin (n - (p + 1)) => Y (idxTail r) θ) ≤
        DF78.nullSpace ρ₁ (γ θ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      exact hstep7 (idxTail r) (htail_ge r) θ
    exact hY_le_null hBY
  have hA_perp : ∀ i : Fin p, LeviForm ρ₁ (γ θ) A (L' (idxHead i) (γ θ)) = 0 := by
    intro i
    have hL_perp : LeviForm ρ₁ (γ θ) (L' k (γ θ)) (L' (idxHead i) (γ θ)) = 0 :=
      hF3_levi k hk (idxHead i) (hhead_rng i).1 (hhead_rng i).2 (γ θ)
    have hB_perp : LeviForm ρ₁ (γ θ) Bvec (L' (idxHead i) (γ θ)) = 0 :=
      DF78.leviAt_eq_zero_right_of_mem_nullSpace hB_null _
    rw [← hAB, LeviForm_add_left] at hL_perp
    linear_combination hL_perp - hB_perp
  have hAA : LeviForm ρ₁ (γ θ) A A = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hAW
    have hr₁_c2 : ContDiffAt ℝ 2 (cplx ρ₁) (γ θ) :=
      (hρ₁_smooth.cplx.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (γ θ)))).of_le (by simp)
    let hForm : Cn n →ₗ[ℂ] Cn n →ₗ⋆[ℂ] ℂ := leviHermitianCn ρ₁ (γ θ) hr₁_c2
    change hForm A A = 0
    conv_lhs => rhs; rw [← hc]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.map_smulₛₗ, smul_eq_mul]
    change conj (c i) * LeviForm ρ₁ (γ θ) A (L' (idxHead i) (γ θ)) = 0
    rw [hA_perp i, mul_zero]
  have hA0 : A = 0 := hW_zero_of_levi0 A hAW hAA
  have hLk_eq_B : L' k (γ θ) = Bvec := by rw [← hAB, hA0, zero_add]
  rwa [hLk_eq_B]

private theorem rankOnR_step11 {n p : ℕ} (hpn : p + 1 ≤ n)
    (ρ₁ : Cn n → ℝ) (hρ₁_psh : IsPshOn Set.univ ρ₁)
    (L' : Fin n → VField n) (Y : Fin n → ℂ → Cn n) (γ : ℂ → Cn n)
    (idxHead : Fin p → Fin n) (hhead_pos : ∀ i, 1 ≤ (idxHead i).val)
    (idxTail : Fin (n - (p + 1)) → Fin n) (hidxTail_eq : ∀ r : Fin (n - (p + 1)), (idxTail r).val = p + 1 + r.val)
    (R : Set (Cn n)) (hR : R ⊆ Set.range γ)
    (hfin_T : ∀ w : Cn n, Module.finrank ℂ (holTangent ρ₁ w) = n - 1)
    (hF3_tang : ∀ k : Fin n, 1 ≤ k.val → ∀ w : Cn n, (L' k).apply (cplx ρ₁) w = 0)
    (hstep8_2 : ∀ w : Cn n, LinearIndependent ℂ (fun r : Fin (n - (p + 1)) => L' (idxTail r) w))
    (hstep9 : ∀ θ : ℂ,
      let w := γ θ
      let W_w : Submodule ℂ (Cn n) :=
        Submodule.span ℂ (Set.range fun i : Fin p => L' (idxHead i) w)
      let Y_w : Submodule ℂ (Cn n) :=
        Submodule.span ℂ (Set.range fun r : Fin (n - (p + 1)) => Y (idxTail r) θ)
      Module.finrank ℂ W_w = p ∧
      W_w ⊔ Y_w = holTangent ρ₁ w ∧
      Disjoint W_w Y_w ∧
      Disjoint W_w (DF78.nullSpace ρ₁ w) ∧
      (∀ A ∈ W_w, LeviForm ρ₁ w A A = 0 → A = 0))
    (hstep10 : ∀ w ∈ R, ∀ k : Fin n, p + 1 ≤ k.val → L' k w ∈ DF78.nullSpace ρ₁ w) :
    (∀ w ∈ R, leviRank ρ₁ w = p) ∧
    (∀ w ∈ R,
      DF78.nullSpace ρ₁ w =
        Submodule.span ℂ ((fun k : Fin n => L' k w) '' {k : Fin n | p + 1 ≤ k.val})) := by
  have hS_range : ∀ w : Cn n,
      Submodule.span ℂ ((fun k : Fin n => L' k w) '' {k : Fin n | p + 1 ≤ k.val}) =
        Submodule.span ℂ (Set.range fun r : Fin (n - (p + 1)) => L' (idxTail r) w) := by
    intro w
    refine congrArg (Submodule.span ℂ) (Set.ext fun v => ?_)
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk_le : p + 1 ≤ k.val := hk
      exact ⟨⟨k.val - (p + 1), by omega⟩,
        congrArg (fun x => L' x w) (Fin.ext (by
          rw [hidxTail_eq]
          dsimp
          omega))⟩
    · rintro ⟨r, rfl⟩
      exact ⟨idxTail r, by rw [hidxTail_eq]; omega, rfl⟩
  have hspan_eq : ∀ w ∈ R,
      DF78.nullSpace ρ₁ w =
        Submodule.span ℂ ((fun k : Fin n => L' k w) '' {k : Fin n | p + 1 ≤ k.val}) := by
    intro w hw
    rcases hR hw with ⟨θ, rfl⟩
    obtain ⟨hfin_W, _, _, hdisj_null, _⟩ := hstep9 θ
    let S_w : Submodule ℂ (Cn n) :=
      Submodule.span ℂ ((fun k : Fin n => L' k (γ θ)) '' {k : Fin n | p + 1 ≤ k.val})
    have hS_le : S_w ≤ DF78.nullSpace ρ₁ (γ θ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      exact hstep10 (γ θ) hw k hk
    have hfin_S : Module.finrank ℂ S_w = n - (p + 1) := by
      change Module.finrank ℂ
          (Submodule.span ℂ ((fun k : Fin n => L' k (γ θ)) '' {k : Fin n | p + 1 ≤ k.val})) =
        n - (p + 1)
      rw [hS_range (γ θ), finrank_span_eq_card (hstep8_2 (γ θ)), Fintype.card_fin]
    have hW_le_T : Submodule.span ℂ (Set.range fun i : Fin p => L' (idxHead i) (γ θ)) ≤
        holTangent ρ₁ (γ θ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change L' (idxHead i) (γ θ) ∈ holTangent ρ₁ (γ θ)
      rw [mem_holTangent, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
      exact hF3_tang (idxHead i) (hhead_pos i) (γ θ)
    have hfin_null_le : Module.finrank ℂ (DF78.nullSpace ρ₁ (γ θ)) ≤ n - (p + 1) := by
      have hsup_le := sup_le hW_le_T (DF78.nullSpace_le_holTangent ρ₁ (γ θ))
      have hfin_mono := Submodule.finrank_mono hsup_le
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℂ (Set.range fun i : Fin p => L' (idxHead i) (γ θ)))
        (DF78.nullSpace ρ₁ (γ θ))
      have hinf0 : Module.finrank ℂ
          ↥(Submodule.span ℂ (Set.range fun i : Fin p => L' (idxHead i) (γ θ)) ⊓
            DF78.nullSpace ρ₁ (γ θ)) = 0 := by
        rw [hdisj_null.eq_bot, finrank_bot]
      have hsum_le : p + Module.finrank ℂ (DF78.nullSpace ρ₁ (γ θ)) ≤ n - 1 := by
        have h1 : Module.finrank ℂ
            ↥(Submodule.span ℂ (Set.range fun i : Fin p => L' (idxHead i) (γ θ)) ⊔
              DF78.nullSpace ρ₁ (γ θ)) =
            p + Module.finrank ℂ (DF78.nullSpace ρ₁ (γ θ)) := by
          rw [hinf0, add_zero, hfin_W] at hadd
          exact hadd
        have h2 : Module.finrank ℂ (holTangent ρ₁ (γ θ)) = n - 1 := hfin_T (γ θ)
        exact h1 ▸ h2 ▸ hfin_mono
      set d := Module.finrank ℂ (DF78.nullSpace ρ₁ (γ θ))
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hS_le
      (le_antisymm (Submodule.finrank_mono hS_le) (hfin_S ▸ hfin_null_le))).symm
  refine ⟨fun w hw => ?_, hspan_eq⟩
  have hpsd : (DF78.complexHessian ρ₁ w).PosSemidef :=
    ((DF78.isPshOn_iff_complexHessian_posSemidef isOpen_univ).mp hρ₁_psh).2 w (Set.mem_univ w)
  have hnull_eq : DF78.nullSpace ρ₁ w = leviNull ρ₁ w :=
    DF78.nullSpace_eq_leviNull_of_posSemidef hpsd
  have hfin_null : Module.finrank ℂ (leviNull ρ₁ w) = n - (p + 1) := by
    rw [← hnull_eq, hspan_eq w hw, hS_range w, finrank_span_eq_card (hstep8_2 w),
      Fintype.card_fin]
  rw [leviRank, hfin_T w, hfin_null]
  omega

end RankOnRHelpers

/-- [c84:aux:W3-rank-R] Along the complex axis `R = ℂ e_{j_1}`, every `L'_k(w)` (`p + 2 ≤ k ≤ n`) lies in `𝒩_w(ρ_1)`, the Levi form of `ρ_1` at `w` has rank `p`, and `𝒩_w(ρ_1) = span {L'_{p+2}(w), …, L'_n(w)}` (closes OPEN-W3-3). -/
theorem rankOnR {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    (∀ w ∈ axisR Λ.recip L_n, ∀ k : Fin n, p + 1 ≤ k.val → L' k w ∈ DF78.nullSpace ρ₁ w) ∧
    (∀ w ∈ axisR Λ.recip L_n, leviRank ρ₁ w = p) ∧
    (∀ w ∈ axisR Λ.recip L_n,
      DF78.nullSpace ρ₁ w =
        Submodule.span ℂ ((fun k : Fin n => L' k w) '' {k : Fin n | p + 1 ≤ k.val})) := by
  intro ρ₁ L'
  set j₁ : Fin n := orbitFirstIdx B.hn Λ.recip L_n
  let γ : ℂ → Cn n := fun θ => θ • (Cn.e j₁ : Cn n)
  let idxHead : Fin p → Fin n := fun i => ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩
  let idxTail : Fin (n - (p + 1)) → Fin n := fun r => ⟨p + 1 + r.val, by omega⟩
  have hlam : ∀ i : Fin n, 0 < Λ.toRealTuple i :=
    fun i => lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (hT.isStandard.isFinite i))
  have hrec : (fun i : Fin n => 1 / Λ.toRealTuple i) = Λ.recip := by
    funext i; simp [Weight.toRealTuple]
  have hR_sub : axisR Λ.recip L_n ⊆ Set.range γ := by
    intro w hw
    have hR : axisR Λ.recip L_n = coordAxis j₁ := by simp [axisR, B.hn, j₁]
    rwa [hR, coordAxis_eq_range] at hw
  -- Step 1: Facts (F1)-(F7).
  have step1 := rankOnR_step1 B Λ hT L_n hLn hm
  dsimp only at step1
  have hρ₁_smooth : ContDiffOn ℝ ∞ ρ₁ Set.univ :=
    (step1.1.1.contDiff).contDiffOn
  -- Step 2: Holomorphic extension of L'_k from T via P^♭_{kj}(θ) := P_{kj}(θ, -θ).
  have step2 : ∃ Pflat : Fin n → Fin n → Poly (Fin 1),
      (∀ k : Fin n, p + 1 ≤ k.val → ∀ j : Fin n, (Pflat k j).IsHolomorphic) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → ∀ j : Fin n, Λ j = Λ k →
        ∀ θ : ℂ, Poly.zeval (Pflat k j) (fun _ => θ) = L' k 0 j) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → ∀ j : Fin n, Λ k < Λ j →
        Pflat k j = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → ∀ θ : ℂ, θ.re = 0 →
        Cn.mk (fun j => Poly.zeval (Pflat k j) (fun _ => θ)) = L' k (γ θ)) := by
    have hF7' : ∀ k j : Fin n, ∃ Q : Poly (Fin n),
        1 ≤ k.val → Q ∈ Hclass Λ.recip (Λ.recip j - Λ.recip k) ∧ (L' k).coeff j = Poly.toFn Q := by
      intro k j
      by_cases hk : 1 ≤ k.val
      · obtain ⟨Q, hQ1, hQ2⟩ := step1.2.2.2.2.2.2 k hk j
        exact ⟨Q, fun _ => ⟨hQ1, hQ2⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose Q hQ_spec using hF7'
    let Pflat : Fin n → Fin n → Poly (Fin 1) := fun k j => polyFlat1D (polyRestrictAxis j₁ (Q k j))
    refine ⟨Pflat, fun k _ j => isHolomorphic_polyFlat1D _, ?_, ?_, ?_⟩
    · intro k hk j hΛ θ
      obtain ⟨hQ_mem, hQ_eq⟩ := hQ_spec k j (by omega)
      have hQ_mem' : Q k j ∈ Hclass (fun i => 1 / Λ.toRealTuple i) (Λ.recip j - Λ.recip k) :=
        hrec.symm ▸ hQ_mem
      have h0 : Λ.recip j - Λ.recip k = 0 := by rw [Weight.recip_apply, Weight.recip_apply, hΛ, sub_self]
      obtain ⟨c, hc⟩ := (weightVars hlam hQ_mem').1.2 h0
      have hP_eq : Pflat k j = MvPolynomial.C c := by
        simp [Pflat, hc]
      rw [hP_eq, Poly.zeval_C]
      change c = (L' k).coeff j 0
      rw [hQ_eq, hc, Poly.toFn, Poly.zeval_C]
    · intro k hk j hΛ
      obtain ⟨hQ_mem, _⟩ := hQ_spec k j (by omega)
      have hQ_mem' : Q k j ∈ Hclass (fun i => 1 / Λ.toRealTuple i) (Λ.recip j - Λ.recip k) :=
        hrec.symm ▸ hQ_mem
      have hneg : Λ.recip j - Λ.recip k < 0 := by
        have hlt : Λ.recip j < Λ.recip k :=
          (wtRecip_lt_wtRecip_iff (Λ.one_le k) (Λ.one_le j)).mpr hΛ
        linarith
      have hQ0 : Q k j = 0 := (weightVars hlam hQ_mem').1.1 hneg
      simp [Pflat, hQ0]
    · intro k hk θ hθ
      apply Cn.ext
      intro j
      change Poly.zeval (polyFlat1D (polyRestrictAxis j₁ (Q k j))) (fun _ => θ) = L' k (γ θ) j
      rw [zeval_polyFlat1D_of_re_zero _ hθ, zeval_polyRestrictAxis j₁ (Q k j) θ]
      have hQ_eqj := (hQ_spec k j (by omega)).2
      change Poly.toFn (Q k j) (γ θ) = (L' k).coeff j (γ θ)
      rw [hQ_eqj]
  obtain ⟨Pflat, hPflat_hol, hPflat_const, hPflat_zero, hPflat_eq⟩ := step2
  let Y : Fin n → ℂ → Cn n := fun k θ => Cn.mk fun j => Poly.zeval (Pflat k j) (fun _ => θ)
  have hγ_poly : ∀ a : Fin n,
      ∃ P : Poly (Fin 1), P.IsHolomorphic ∧ ∀ θ : ℂ, γ θ a = Poly.zeval P (fun _ => θ) := by
    intro a
    by_cases ha : a = j₁
    · refine ⟨Poly.z 0, Poly.isHolomorphic_z 0, fun θ => ?_⟩
      subst ha
      simp [γ, Cn.e]
    · refine ⟨0, Poly.isHolomorphic_zero, fun θ => ?_⟩
      simp [γ, Cn.e, ha, Poly.zeval]
  have hγ_diff : Differentiable ℂ γ :=
    Catlin.Standard.Psh.differentiable_curve_of_isHolomorphic_poly hγ_poly
  have hY_poly : ∀ k : Fin n, p + 1 ≤ k.val → ∀ a : Fin n,
      ∃ P : Poly (Fin 1), P.IsHolomorphic ∧ ∀ θ : ℂ, Y k θ a = Poly.zeval P (fun _ => θ) :=
    fun k hk a => ⟨Pflat k a, hPflat_hol k hk a, fun θ => rfl⟩
  have hY_diff : ∀ k : Fin n, p + 1 ≤ k.val → Differentiable ℂ (Y k) :=
    fun k hk => Catlin.Standard.Psh.differentiable_curve_of_isHolomorphic_poly (hY_poly k hk)
  -- Step 3: Tangency h_k(θ) = ∂ρ₁(θ e_{j_1})(Y_k(θ)) ≡ 0.
  have step3 : ∀ k : Fin n, p + 1 ≤ k.val → ∀ θ : ℂ,
      dAt (cplx ρ₁) (γ θ) (Y k θ) = 0 := by
    intro k hk
    have hcoeff : ∀ a : Fin n, ∃ A : Poly (Fin 1),
        A.IsHolomorphic ∧ ∀ θ : ℂ, dAt (cplx ρ₁) (γ θ) (Cn.e a) = Poly.zeval A (fun _ => θ) :=
      fun a => linCoeffHol B.hn step1.1.1 step1.1.2.1 hγ_poly step1.1.2.2 (Cn.e a)
    choose A hA_hol hA_eq using hcoeff
    let Hk : Poly (Fin 1) := ∑ a : Fin n, Pflat k a * A a
    have Hk_hol : Hk.IsHolomorphic := by
      dsimp only [Hk]
      refine Finset.sum_induction (fun a => Pflat k a * A a) (fun p => p.IsHolomorphic)
        (fun _ _ hp hq => hp.add hq) Poly.isHolomorphic_zero fun a _ =>
        (hPflat_hol k hk a).mul (hA_hol a)
    have hHk_eval : ∀ θ : ℂ, dAt (cplx ρ₁) (γ θ) (Y k θ) = Poly.zeval Hk (fun _ => θ) := by
      intro θ
      have hdecomp : Y k θ = ∑ a : Fin n, (Y k θ a) • (Cn.e a : Cn n) := Cn.eq_sum_smul_e (Y k θ)
      conv_lhs => rw [hdecomp]
      change dAtLin (cplx ρ₁) (γ θ) (∑ a : Fin n, (Y k θ a) • (Cn.e a : Cn n)) = _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, Hk, Poly.zeval, map_sum, map_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      change Poly.zeval (Pflat k a) (fun _ => θ) * dAt (cplx ρ₁) (γ θ) (Cn.e a) =
        Poly.zeval (Pflat k a) (fun _ => θ) * Poly.zeval (A a) (fun _ => θ)
      rw [hA_eq a θ]
    have hHk_re0 : ∀ θ : ℂ, θ.re = 0 → Poly.zeval Hk (fun _ => θ) = 0 := by
      intro θ hθ
      have hYk_eq : Y k θ = L' k (γ θ) := hPflat_eq k hk θ hθ
      rw [← hHk_eval θ, hYk_eq, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
      exact step1.2.2.1.1 k (by omega) (γ θ)
    intro θ
    rw [hHk_eval θ]
    exact poly_fin1_eq_zero_of_re_zero Hk_hol hHk_re0 θ
  -- Step 4: Psh test function G_k(u, θ) = ρ₁(θ e_{j_1} + u Y_k(θ)).
  let Gfn : Fin n → Cn 2 → ℝ := fun k z => ρ₁ (γ (z 1) + (z 0) • Y k (z 1))
  have step4 : ∀ k : Fin n, p + 1 ≤ k.val →
      DF78.IsRealPoly (Gfn k) ∧
      IsPshOn Set.univ (Gfn k) ∧
      (∀ θ : ℂ, Gfn k (Cn.mk ![0, θ]) = 0) ∧
      (∀ θ : ℂ, dz 0 (cplx (Gfn k)) (Cn.mk ![0, θ]) = 0) ∧
      (∀ θ : ℂ, dzbar 0 (cplx (Gfn k)) (Cn.mk ![0, θ]) = 0) ∧
      (∀ θ : ℂ, dz 0 (dzbar 0 (cplx (Gfn k))) (Cn.mk ![0, θ]) =
        LeviForm ρ₁ (γ θ) (Y k θ) (Y k θ)) := by
    intro k hk
    have hG_poly : DF78.IsRealPoly (Gfn k) :=
      isRealPoly_curve_variation_var step1.1.1 hγ_poly (hY_poly k hk)
    have hG_psh : IsPshOn Set.univ (Gfn k) :=
      Catlin.Cited.pshHolomorphicPullback_curve_variation step1.1.2.1 hγ_diff (hY_diff k hk)
    have hG_zero : ∀ θ : ℂ, Gfn k (Cn.mk ![0, θ]) = 0 := by
      intro θ
      change ρ₁ (γ θ + (0 : ℂ) • Y k θ) = 0
      rw [zero_smul, add_zero]
      exact step1.1.2.2 θ
    have hG_dz : ∀ θ : ℂ, dz 0 (cplx (Gfn k)) (Cn.mk ![0, θ]) = 0 := by
      intro θ
      let w₀ : Cn 2 := Cn.mk ![0, θ]
      let p0 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 0
      let p1 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 1
      let F : Cn 2 → Cn n := fun w => γ (w 1) + (w 0) • Y k (w 1)
      have hF : Differentiable ℂ F :=
        (hγ_diff.comp p1.differentiable).add (p0.differentiable.smul ((hY_diff k hk).comp p1.differentiable))
      have hF_w0 : F w₀ = γ θ := by
        have h0 : w₀ 0 = 0 := rfl
        have h1 : w₀ 1 = θ := rfl
        dsimp only [F]; rw [h0, h1, zero_smul, add_zero]
      have hray : HasDerivAt (fun t : ℂ => F (w₀ + t • Cn.e 0)) (Y k θ) 0 := by
        have hlin : (fun t : ℂ => F (w₀ + t • Cn.e 0)) = fun t : ℂ => γ θ + t • Y k θ := by
          funext t
          have h0 : (w₀ + t • (Cn.e 0 : Cn 2)) 0 = t := by simp [w₀, Cn.e]
          have h1 : (w₀ + t • (Cn.e 0 : Cn 2)) 1 = θ := by simp [w₀, Cn.e]
          dsimp only [F]; rw [h0, h1]
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Y k θ)).const_add (γ θ)
      have hcomp : HasDerivAt (fun t : ℂ => F (w₀ + t • Cn.e 0)) (fderiv ℂ F w₀ (Cn.e 0)) 0 := by
        have hline : HasDerivAt (fun t : ℂ => w₀ + t • (Cn.e 0 : Cn 2)) (Cn.e 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Cn.e 0 : Cn 2)).const_add w₀
        have hF0 : HasFDerivAt F (fderiv ℂ F w₀) (w₀ + (0 : ℂ) • (Cn.e 0 : Cn 2)) := by
          simpa using (hF w₀).hasFDerivAt
        exact hF0.comp_hasDerivAt 0 hline
      have hfd : fderiv ℂ F w₀ (Cn.e 0) = Y k θ := hcomp.unique hray
      have hcplx_r : ContDiff ℝ ∞ (cplx ρ₁) := contDiffOn_univ.mp hρ₁_smooth.cplx
      change dzDir (Cn.e 0) ((cplx ρ₁) ∘ F) w₀ = 0
      rw [dzDir_comp_holomorphic (hcplx_r.differentiable (by simp) (F w₀)) (hF w₀) (Cn.e 0),
        hfd, hF_w0, ← dAt_eq_dzDir]
      exact step3 k hk θ
    have hG_dzbar : ∀ θ : ℂ, dzbar 0 (cplx (Gfn k)) (Cn.mk ![0, θ]) = 0 := by
      intro θ
      have hreal : (fun y : Cn 2 => conj (cplx (Gfn k) y)) = cplx (Gfn k) := by
        funext y; simp [cplx]
      have hconj := conj_dz (0 : Fin 2) (cplx (Gfn k)) (Cn.mk ![0, θ])
      rw [hreal, hG_dz θ, map_zero] at hconj
      exact hconj.symm
    have hG_dd : ∀ θ : ℂ, dz 0 (dzbar 0 (cplx (Gfn k))) (Cn.mk ![0, θ]) =
        LeviForm ρ₁ (γ θ) (Y k θ) (Y k θ) := by
      intro θ
      let w₀ : Cn 2 := Cn.mk ![0, θ]
      have hlev : dz 0 (dzbar 0 (cplx (Gfn k))) w₀ = LeviForm (Gfn k) w₀ (Cn.e 0) (Cn.e 0) := by
        rw [LeviForm_def]
        rw [Finset.sum_eq_single (0 : Fin 2), Finset.sum_eq_single (0 : Fin 2)] <;>
          simp [Cn.e]
      have hr2 : ContDiffAt ℝ 2 ρ₁ (γ (w₀ 1) + (w₀ 0) • Y k (w₀ 1)) :=
        (hρ₁_smooth.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).of_le (by simp)
      have hpb := Catlin.Cited.pshHolomorphicPullback_curve_variation_leviForm_e0
        hγ_diff (hY_diff k hk) w₀ hr2
      have h0 : w₀ 0 = 0 := rfl
      have h1 : w₀ 1 = θ := rfl
      rw [hlev, hpb]
      simp [h0, h1]
    exact ⟨hG_poly, hG_psh, hG_zero, hG_dz, hG_dzbar, hG_dd⟩
  -- Step 5: Circle average and lowest homogeneous part c_k(θ) |u|^2.
  let cFn : Fin n → ℂ → ℝ := fun k θ => (dz 0 (dzbar 0 (cplx (Gfn k))) (Cn.mk ![0, θ])).re
  have step5 : ∀ k : Fin n, p + 1 ≤ k.val →
      (∀ θ : ℂ, (cFn k θ : ℂ) = LeviForm ρ₁ (γ θ) (Y k θ) (Y k θ)) ∧
      (∃ p_c : Poly (Fin 1), ∀ θ : ℂ, (cFn k θ : ℂ) = Poly.zeval p_c (fun _ => θ)) ∧
      IsPshOn Set.univ (Catlin.Standard.Psh.circleAvgFin2Coord0 (Gfn k)) ∧
      IsPshOn Set.univ (fun z : Cn 2 => cFn k (z 1) * ‖z 0‖ ^ 2) := by
    intro k hk
    obtain ⟨⟨P_G, hP_G⟩, hG_psh, hG_zero, _, _, hG_dd⟩ := step4 k hk
    obtain ⟨hc_eq, hc_poly, ⟨E_bar, P_E, hE_poly, hE_deg, havg_eq⟩, havg_psh, _⟩ :=
      Catlin.Cited.pshCircleAverage_fin2_quad_of_vanish_coord0 hP_G hG_psh hG_zero
    have hc_psh : IsPshOn Set.univ (fun z : Cn 2 => cFn k (z 1) * ‖z 0‖ ^ 2) :=
      Catlin.Cited.pshLimit_fin2_quad_of_higher_deg hc_poly hE_poly
        (fun α β hne => by linarith [(hE_deg α β hne).1]) havg_eq havg_psh
    refine ⟨fun θ => ?_, hc_poly, havg_psh, hc_psh⟩
    rw [(hc_eq θ).1, hG_dd θ]
  -- Step 6: c_k ≡ 0 via ReThetaTest.
  have step6 : ∀ k : Fin n, p + 1 ≤ k.val → ∀ θ : ℂ, cFn k θ = 0 := by
    intro k hk
    obtain ⟨hc_levi, hc_poly, _, hc_psh⟩ := step5 k hk
    refine reThetaTest hc_poly (fun θ hθ => ?_) hc_psh
    have hnull : Y k θ ∈ DF78.nullSpace ρ₁ (γ θ) := by
      have hYk_eq : Y k θ = L' k (γ θ) := hPflat_eq k hk θ hθ
      rw [hYk_eq]
      exact step1.2.2.2.2.2.1 θ hθ k hk
    have h0 : (cFn k θ : ℂ) = 0 := by
      rw [hc_levi θ]
      exact DF78.leviAt_eq_zero_right_of_mem_nullSpace hnull (Y k θ)
    exact Complex.ofReal_eq_zero.mp h0
  -- Step 7: Y_k(θ) is Levi-null for every θ.
  have step7 : ∀ k : Fin n, p + 1 ≤ k.val → ∀ θ : ℂ,
      Y k θ ∈ DF78.nullSpace ρ₁ (γ θ) := by
    intro k hk θ
    have hd0 : dAt (cplx ρ₁) (γ θ) (Y k θ) = 0 := step3 k hk θ
    have hlevi0 : leviAt (cplx ρ₁) (γ θ) (Y k θ) (Y k θ) = 0 := by
      rw [← LeviForm, ← (step5 k hk).1 θ, step6 k hk θ, Complex.ofReal_zero]
    exact (DF78.memNullSpaceIff isOpen_univ hρ₁_smooth step1.1.2.1 (Set.mem_univ (γ θ))
      (Y k θ)).1.mpr ⟨hd0, hlevi0⟩
  -- Step 8: Linear independence of Y_{p+2}(θ), ..., Y_n(θ) and L'_{p+2}(w), ..., L'_n(w).
  have step8 := rankOnR_step8 Λ hT.isStandard.isFinite L' Pflat Y (fun _ _ _ => rfl)
    idxTail (fun r => by dsimp [idxTail]; omega) step1.2.2.2.2.1 step1.2.2.2.2.2.2
    hPflat_const hPflat_zero
  -- Step 9: Decomposition T^{1,0}_w = W_w ⊕ Y_w.
  have step9 : ∀ θ : ℂ,
      let w := γ θ
      let W_w : Submodule ℂ (Cn n) :=
        Submodule.span ℂ (Set.range fun i : Fin p => L' (idxHead i) w)
      let Y_w : Submodule ℂ (Cn n) :=
        Submodule.span ℂ (Set.range fun r : Fin (n - (p + 1)) => Y (idxTail r) θ)
      Module.finrank ℂ W_w = p ∧
      W_w ⊔ Y_w = holTangent ρ₁ w ∧
      Disjoint W_w Y_w ∧
      Disjoint W_w (DF78.nullSpace ρ₁ w) ∧
      (∀ A ∈ W_w, LeviForm ρ₁ w A A = 0 → A = 0) := by
    obtain ⟨G, hG_posdef, hG_eq⟩ := step1.2.2.2.1
    exact rankOnR_step9 (le_trans B.hpv B.hvn) ρ₁ hρ₁_smooth L' Y γ idxHead
      (fun i => by dsimp [idxHead]; omega) idxTail (fun r => by dsimp [idxTail]; omega)
      step1.2.1.2 step1.2.2.1.1 G hG_posdef hG_eq step7 step8.1
  -- Step 10: L'_k(w) is Levi-null along R.
  have step10 : ∀ w ∈ axisR Λ.recip L_n, ∀ k : Fin n, p + 1 ≤ k.val →
      L' k w ∈ DF78.nullSpace ρ₁ w :=
    rankOnR_step10 ρ₁ hρ₁_smooth L' Y γ idxHead
      (fun i => ⟨by dsimp [idxHead]; omega, by dsimp [idxHead]; omega⟩)
      idxTail (fun r => by dsimp [idxTail]; omega) (axisR Λ.recip L_n) hR_sub
      step1.2.2.1.1 step1.2.2.1.2 step7 step9
  -- Step 11: Levi rank is p and nullSpace equals span of L'_{p+2}(w), ..., L'_n(w).
  have step11 :
      (∀ w ∈ axisR Λ.recip L_n, leviRank ρ₁ w = p) ∧
      (∀ w ∈ axisR Λ.recip L_n,
        DF78.nullSpace ρ₁ w =
          Submodule.span ℂ ((fun k : Fin n => L' k w) '' {k : Fin n | p + 1 ≤ k.val})) :=
    rankOnR_step11 (le_trans B.hpv B.hvn) ρ₁ step1.1.2.1 L' Y γ idxHead
      (fun i => by dsimp [idxHead]; omega) idxTail (fun r => rfl) (axisR Λ.recip L_n) hR_sub
      step1.2.1.2 step1.2.2.1.1 step8.2 step9 step10
  exact ⟨step10, step11.1, step11.2⟩

end Catlin.C84.W3
