import Mathlib
import Catlin.C84.W1a.RkVanish
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2b.NF
import Catlin.C84.W2b.PshOps

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

private noncomputable def evalZZeroVar {n N : ℕ} :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin N)
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr l) => Poly.z l
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr l) => Poly.zbar l

private noncomputable def evalZZero {n N : ℕ} (q : Poly (Fin n ⊕ Fin N)) : Poly (Fin N) :=
  MvPolynomial.aeval evalZZeroVar q

private theorem coeff_mul_X_eq {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℂ) (u : σ) (e : σ →₀ ℕ) :
    (p * MvPolynomial.X u).coeff e =
      if 1 ≤ e u then p.coeff (e - Finsupp.single u 1) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hX1 : (MvPolynomial.X u : MvPolynomial σ ℂ) ^ 1 =
        MvPolynomial.monomial (Finsupp.single u 1) (1 : ℂ) :=
      MvPolynomial.X_pow_eq_monomial
    have hX : (MvPolynomial.X u : MvPolynomial σ ℂ) =
        MvPolynomial.monomial (Finsupp.single u 1) (1 : ℂ) := by
      simpa using hX1
    rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    by_cases he : 1 ≤ e u
    · simp only [he, ↓reduceIte]
      have hiff : d + Finsupp.single u 1 = e ↔ d = e - Finsupp.single u 1 := by
        constructor
        · intro h
          ext v
          have hv := congrArg (fun f => f v) h
          by_cases hvu : v = u
          · subst hvu
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at hv ⊢
            omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              eq_false (Ne.symm hvu), ↓reduceIte, add_zero, tsub_zero] at hv ⊢
            exact hv
        · intro h
          ext v
          have hv := congrArg (fun f => f v) h
          by_cases hvu : v = u
          · subst hvu
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at hv ⊢
            omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              eq_false (Ne.symm hvu), ↓reduceIte, add_zero, tsub_zero] at hv ⊢
            exact hv
      by_cases hd : d = e - Finsupp.single u 1
      · have hde : d + Finsupp.single u 1 = e := hiff.mpr hd
        simp only [eq_true hde, eq_true hd, ↓reduceIte]
      · have hde : d + Finsupp.single u 1 ≠ e := fun h => hd (hiff.mp h)
        simp only [eq_false hde, eq_false hd, ↓reduceIte]
    · simp only [he, ↓reduceIte]
      have hne : d + Finsupp.single u 1 ≠ e := by
        intro h
        have hu := congrArg (fun f => f u) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hu
        omega
      simp [hne]
  | add p₁ p₂ hp₁ hp₂ =>
    have hadd : (p₁ * MvPolynomial.X u + p₂ * MvPolynomial.X u).coeff e =
        (p₁ * MvPolynomial.X u).coeff e + (p₂ * MvPolynomial.X u).coeff e := by simp
    rw [add_mul, hadd, hp₁, hp₂]
    split_ifs <;> simp

private theorem toFn_evalZZero {n N : ℕ} (q : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.toFn (evalZZero q) θ = Poly.toFnParam q (0, θ) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [evalZZero, Poly.toFn, Poly.toFnParam]
  | add p r hp hr =>
    simp only [evalZZero, map_add, Poly.toFn, Poly.zeval_add, Poly.toFnParam] at hp hr ⊢
    rw [hp, hr]
  | mul_X p s hp =>
    have hm : evalZZero (p * MvPolynomial.X s) =
        evalZZero p * evalZZero (MvPolynomial.X s) := map_mul _ _ _
    simp only [hm, Poly.toFn, Poly.zeval_mul, Poly.toFnParam] at hp ⊢
    rw [hp]
    congr 1
    rcases s with (i | l) | (i | l) <;>
      simp [evalZZero, evalZZeroVar, Poly.zeval, Poly.z, Poly.zbar]

private theorem zcoeff_evalZZero {n N : ℕ} (q : Poly (Fin n ⊕ Fin N))
    (γ δ : Fin N → ℕ) :
    Poly.zcoeff (evalZZero q) γ δ = Poly.zcoeffParam q 0 0 γ δ := by
  classical
  induction q using MvPolynomial.induction_on generalizing γ δ with
  | C c =>
    have hC : evalZZero (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) = MvPolynomial.C c := by
      simp [evalZZero]
    rw [hC, Poly.zcoeff_C, Poly.zcoeffParam, Poly.zcoeff_C]
    have h0 : (Sum.elim (0 : Fin n → ℕ) γ = 0 ∧ Sum.elim (0 : Fin n → ℕ) δ = 0) ↔
        (γ = 0 ∧ δ = 0) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨funext fun l => congrFun h1 (Sum.inr l),
          funext fun l => congrFun h2 (Sum.inr l)⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by ext x; cases x <;> rfl, by ext x; cases x <;> rfl⟩
    by_cases h : γ = 0 ∧ δ = 0 <;> simp [h0, h]
  | add p r hp hr =>
    have ha : evalZZero (p + r) = evalZZero p + evalZZero r := map_add _ _ _
    rw [ha, Poly.zcoeff_add, Poly.zcoeffParam, Poly.zcoeff_add, hp, hr]
    rfl
  | mul_X p s hp =>
    have hm : evalZZero (p * MvPolynomial.X s) = evalZZero p * evalZZeroVar s := by
      simp [evalZZero]
    rw [hm]
    rcases s with (i | l) | (i | l)
    · simp only [evalZZeroVar, mul_zero, Poly.zcoeffParam, Poly.zcoeff]
      rw [coeff_mul_X_eq]
      simp [Poly.biIdx_inl]
    · simp only [evalZZeroVar, Poly.z, Poly.zcoeffParam, Poly.zcoeff]
      rw [coeff_mul_X_eq, coeff_mul_X_eq]
      simp only [Poly.biIdx_inl, Sum.elim_inr]
      by_cases hγl : 1 ≤ γ l
      · simp only [hγl, ↓reduceIte]
        have h1 : Poly.biIdx γ δ - Finsupp.single (Sum.inl l) 1 =
            Poly.biIdx (γ - Pi.single l 1) δ := by
          ext t; cases t <;> simp [Poly.biIdx_inl, Poly.biIdx_inr, Pi.single_apply,
            Finsupp.single_apply, eq_comm]
        have h2 : Poly.biIdx (Sum.elim (0 : Fin n → ℕ) γ) (Sum.elim 0 δ) -
            Finsupp.single (Sum.inl (Sum.inr l)) 1 =
            Poly.biIdx (Sum.elim 0 (γ - Pi.single l 1)) (Sum.elim 0 δ) := by
          ext t; rcases t with (j | m) | (j | m) <;>
            simp [Poly.biIdx_inl, Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply,
              eq_comm]
        rw [h1, h2]
        exact hp (γ - Pi.single l 1) δ
      · simp [hγl]
    · simp only [evalZZeroVar, mul_zero, Poly.zcoeffParam, Poly.zcoeff]
      rw [coeff_mul_X_eq]
      simp [Poly.biIdx_inr]
    · simp only [evalZZeroVar, Poly.zbar, Poly.zcoeffParam, Poly.zcoeff]
      rw [coeff_mul_X_eq, coeff_mul_X_eq]
      simp only [Poly.biIdx_inr, Sum.elim_inr]
      by_cases hδl : 1 ≤ δ l
      · simp only [hδl, ↓reduceIte]
        have h1 : Poly.biIdx γ δ - Finsupp.single (Sum.inr l) 1 =
            Poly.biIdx γ (δ - Pi.single l 1) := by
          ext t; cases t <;> simp [Poly.biIdx_inl, Poly.biIdx_inr, Pi.single_apply,
            Finsupp.single_apply, eq_comm]
        have h2 : Poly.biIdx (Sum.elim (0 : Fin n → ℕ) γ) (Sum.elim 0 δ) -
            Finsupp.single (Sum.inr (Sum.inr l)) 1 =
            Poly.biIdx (Sum.elim 0 γ) (Sum.elim 0 (δ - Pi.single l 1)) := by
          ext t; rcases t with (j | m) | (j | m) <;>
            simp [Poly.biIdx_inl, Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply,
              eq_comm]
        rw [h1, h2]
        exact hp γ (δ - Pi.single l 1)
      · simp [hδl]

private theorem zcoeffParam_pderivZ_inl_zero {n N : ℕ} (P : Poly (Fin n ⊕ Fin N))
    (j : Fin n) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.pderivZ (Sum.inl j) P) 0 0 γ δ =
      Poly.zcoeffParam P (Pi.single j 1) 0 γ δ := by
  classical
  rw [Poly.zcoeffParam, Poly.pderivZ, Poly.zcoeff_pderivZ]
  have h0 : (Sum.elim (0 : Fin n → ℕ) γ) (Sum.inl j) = 0 := rfl
  have hadd : Sum.elim (0 : Fin n → ℕ) γ + Pi.single (Sum.inl j) 1 =
      Sum.elim (Pi.single j 1) γ := by
    ext s
    cases s with
    | inl i => simp [Pi.single_apply]
    | inr l => simp
  rw [h0, hadd]
  simp [Poly.zcoeffParam]

private theorem dz_toFn_zero {m : ℕ} (q : Poly (Fin m)) (j : Fin m) :
    dz j (Poly.toFn q) 0 = Poly.zcoeff q (Pi.single j 1) 0 := by
  classical
  have h0 : Poly.toFn (MvPolynomial.pderiv (Sum.inl j) q) 0 =
      Poly.zcoeff (MvPolynomial.pderiv (Sum.inl j) q) 0 0 := by
    rw [Poly.toFn_zero_pt, Poly.zcoeff, Poly.biIdx_zero]
  rw [Poly.dz_toFn, h0, Poly.zcoeff_pderivZ]
  simp

private theorem dtheta_eq_dz_thetaSlice {n N : ℕ} {f : Cn n × Cn N → ℂ} {θ : Cn N}
    (hf : DifferentiableAt ℝ f (0, θ)) (l : Fin N) :
    dtheta l f (0, θ) = dz l (fun θ' => f (0, θ')) θ := by
  have hmk : HasFDerivAt (fun θ' : Cn N => ((0 : Cn n), θ'))
      (ContinuousLinearMap.inr ℝ (Cn n) (Cn N)) θ :=
    (hasFDerivAt_const (0 : Cn n) θ).prodMk (hasFDerivAt_id θ)
  have hcomp : ∀ v : Cn N, fderiv ℝ (fun θ' => f (0, θ')) θ v = fderiv ℝ f (0, θ) (0, v) := by
    intro v
    have hfd : HasFDerivAt (fun θ' => f (0, θ'))
        ((fderiv ℝ f (0, θ)).comp (ContinuousLinearMap.inr ℝ (Cn n) (Cn N))) θ :=
      hf.hasFDerivAt.comp θ hmk
    exact DFunLike.congr_fun hfd.fderiv v
  simp only [dtheta, dz, dzDir, etheta_def, ← hcomp]
  have hI : ((0 : Cn n), Complex.I • Cn.e l) = Complex.I • ((0 : Cn n), Cn.e l) := by simp
  rw [hcomp (Complex.I • Cn.e l), hI]

private theorem dthetabar_eq_dzbar_thetaSlice {n N : ℕ} {f : Cn n × Cn N → ℂ} {θ : Cn N}
    (hf : DifferentiableAt ℝ f (0, θ)) (l : Fin N) :
    dthetabar l f (0, θ) = dzbar l (fun θ' => f (0, θ')) θ := by
  have hmk : HasFDerivAt (fun θ' : Cn N => ((0 : Cn n), θ'))
      (ContinuousLinearMap.inr ℝ (Cn n) (Cn N)) θ :=
    (hasFDerivAt_const (0 : Cn n) θ).prodMk (hasFDerivAt_id θ)
  have hcomp : ∀ v : Cn N, fderiv ℝ (fun θ' => f (0, θ')) θ v = fderiv ℝ f (0, θ) (0, v) := by
    intro v
    have hfd : HasFDerivAt (fun θ' => f (0, θ'))
        ((fderiv ℝ f (0, θ)).comp (ContinuousLinearMap.inr ℝ (Cn n) (Cn N))) θ :=
      hf.hasFDerivAt.comp θ hmk
    exact DFunLike.congr_fun hfd.fderiv v
  simp only [dthetabar, dzbar, dzbarDir, etheta_def, ← hcomp]
  have hI : ((0 : Cn n), Complex.I • Cn.e l) = Complex.I • ((0 : Cn n), Cn.e l) := by simp
  rw [hcomp (Complex.I • Cn.e l), hI]

private theorem zcoeffParam_add {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (p + q) α β γ δ =
      Poly.zcoeffParam p α β γ δ + Poly.zcoeffParam q α β γ δ :=
  Poly.zcoeff_add p q _ _

private theorem zcoeffParam_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (∑ k ∈ s, g k) α β γ δ =
      ∑ k ∈ s, Poly.zcoeffParam (g k) α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem toFnParam_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (∑ k ∈ s, g k) x = ∑ k ∈ s, Poly.toFnParam (g k) x := by
  simp [Poly.toFnParam, Poly.zeval]

private theorem zcoeffParam_zbarParam_mul_zero {n N : ℕ} (i : Fin n)
    (q : Poly (Fin n ⊕ Fin N)) (α : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zbarParam i * q) α 0 γ δ = 0 := by
  classical
  rw [Poly.zcoeffParam, Poly.zcoeff, Poly.zbarParam, Poly.zbar, mul_comm, coeff_mul_X_eq]
  simp [Poly.biIdx_inr]

private theorem zcoeffParam_zParam_mul_single {n N : ℕ} (i j : Fin n)
    (q : Poly (Fin n ⊕ Fin N)) (γ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zParam i * q) (Pi.single j 1) 0 γ 0 =
      if i = j then Poly.zcoeffParam q 0 0 γ 0 else 0 := by
  classical
  rw [Poly.zcoeffParam, Poly.zcoeff, Poly.zParam, Poly.z, mul_comm, coeff_mul_X_eq]
  simp only [Poly.biIdx_inl, Sum.elim_inl]
  by_cases hij : i = j
  · subst hij
    simp only [Pi.single_eq_same, le_refl, ↓reduceIte]
    have hsub : Poly.biIdx (Sum.elim (Pi.single i 1) γ) (Sum.elim (0 : Fin n → ℕ) 0) -
        Finsupp.single (Sum.inl (Sum.inl i)) 1 =
        Poly.biIdx (Sum.elim (0 : Fin n → ℕ) γ) (Sum.elim 0 0) := by
      ext t
      rcases t with (k | m) | (k | m) <;>
        simp [Poly.biIdx_inl, Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]
    rw [hsub]
    rfl
  · simp [hij]

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private theorem mul_conj_eq_norm_sq (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem eq_single_one_of_sum_eq_one {n : ℕ} {α : Fin n → ℕ}
    (hsum : ∑ i : Fin n, α i = 1) : ∃ j : Fin n, α = Pi.single j 1 := by
  have hne : ∃ j : Fin n, α j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have : ∑ i : Fin n, α i = 0 := Finset.sum_eq_zero fun i _ => hall i
    omega
  obtain ⟨j, hj⟩ := hne
  refine ⟨j, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    have hle : α i ≤ ∑ k : Fin n, α k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Pi.single_eq_same]
    omega
  · have hpair : α i + α j ≤ ∑ k : Fin n, α k :=
      Finset.add_le_sum (f := α) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i) (Finset.mem_univ j) hij
    rw [Pi.single_eq_of_ne hij]
    omega

/-- [c84:aux:W2-base-linear] If `ℬ_v ∈ ℋ_{p,n-v}(Λ*)` is normalized in `(6.1)`–`(6.2)` (`Λ₀`
standard finite, `ε > 0`) and `r_1` is plurisubharmonic on `ℂⁿ × ℂᴺ`, then the coefficient of `z_j`
(`j ≥ 2`) in `r_1(·, θ)` vanishes for all `θ ∈ ℂᴺ` and `r_1(·, θ) ∈ 𝒜(1; Λ_{(2)})` for
`Λ_{(2)} = (1, 2, …, 2) ∈ Γ_n`. -/
theorem baseLinear {n N p v : ℕ}
    {Λ₀ : Weight n} (hstd : IsStandardWeight p Λ₀)
    {ε : ℝ} (hε : 0 < ε)
    (F : ParamFamily n N p v)
    (hF : F ∈ HomogParamFamily n N p v Λ₀.recip ε)
    (hnorm : F.IsNormalized)
    (hpsh : IsPshParam (F.r ⟨0, F.hn⟩)) :
    (∃ P : Poly (Fin n ⊕ Fin N),
      cplx (F.r ⟨0, F.hn⟩) = Poly.toFnParam P ∧
      ∀ j : Fin n, 1 ≤ j.val → ∀ θ : Cn N,
        Poly.zcoeff (Poly.slice P θ) (Pi.single j 1) 0 = 0) ∧
    (∀ j : Fin n, 1 ≤ j.val → ∀ θ : Cn N,
      dz j (cplx ((F.slice θ).r ⟨0, F.hn⟩)) 0 = 0) ∧
    (∀ θ : Cn N,
      cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass (oneTwoWeight n).recip 1) := by
  have hr0 : Λ₀.recip ⟨0, F.hn⟩ = 1 := by
    rw [Weight.recip_apply, hstd.hasBaseWeights.1 F.hn]
    simp [wtRecip]
  have hr1_mem : cplx (F.r ⟨0, F.hn⟩) ∈ HclassParamFn (N := N) Λ₀.recip ε 1 := hr0 ▸ hF.1
  obtain ⟨P, hP_hom, hP_fn⟩ := hr1_mem
  let Ls : ParamWeight n := ParamWeight.ofWeight hstd.isFinite hε
  have hLs_recip : Ls.recip = Λ₀.recip := ParamWeight.recip_ofWeight hstd.isFinite hε
  have hP_Ls : P ∈ Ls.hclass N 1 := by
    simpa [ParamWeight.hclass, Ls] using hP_hom
  let a : Fin n → Poly (Fin N) := fun j => evalZZero (Poly.pderivZ (Sum.inl j) P)
  -- Step 1: `a_j(θ) := C_{e_j, 0}(r_1)(θ) = ∂_{z_j} r_1(0, θ)` (`j ≥ 2`) has `Λ*`-weight `1 - 1/λ_j > 0`,
  -- hence has no constant term.
  have step1 : ∀ j : Fin n, 1 ≤ j.val →
      0 < 1 - Ls.recip j ∧
      Poly.pderivZ (Sum.inl j) P ∈ Ls.hclass N (1 - Ls.recip j) ∧
      Poly.zcoeff (a j) 0 0 = 0 ∧
      (∀ γ δ : Fin N → ℕ, Poly.zcoeff (a j) γ δ = Poly.zcoeffParam P (Pi.single j 1) 0 γ δ) ∧
      (∀ θ : Cn N, Poly.toFn (a j) θ = dzParam j (cplx (F.r ⟨0, F.hn⟩)) (0, θ)) := by
    intro j hj1
    have hrec_lt : Ls.recip j < 1 := by
      rw [hLs_recip]
      by_cases hjp : j.val ≤ p
      · have h2 : Λ₀ j = ((2 : ℝ) : WithTop ℝ) := hstd.hasBaseWeights.2 j hj1 hjp
        rw [Weight.recip_apply, h2, wtRecip_coe]
        norm_num
      · have h3 : Λ₀.recip j ≤ (3 : ℝ)⁻¹ := hstd.recip_le_third (by omega)
        linarith
    have hpos : 0 < 1 - Ls.recip j := sub_pos.mpr hrec_lt
    have hQj : Poly.pderivZ (Sum.inl j) P ∈ Ls.hclass N (1 - Ls.recip j) :=
      ((monomialCalculus Ls P 0 1 0).2.2.1 hP_Ls).1 j |>.1
    have hconst0 : Poly.zcoeffParam (Poly.pderivZ (Sum.inl j) P) 0 0 0 0 = 0 :=
      (monomialCalculus Ls P 0 (1 - Ls.recip j) 0).2.2.2.1.2.2 hpos _ hQj
    have hcoeff : ∀ γ δ : Fin N → ℕ,
        Poly.zcoeff (a j) γ δ = Poly.zcoeffParam P (Pi.single j 1) 0 γ δ := fun γ δ => by
      dsimp [a]
      rw [zcoeff_evalZZero, zcoeffParam_pderivZ_inl_zero]
    have ha00 : Poly.zcoeff (a j) 0 0 = 0 := by
      dsimp [a]
      rw [zcoeff_evalZZero, hconst0]
    have htoFn : ∀ θ : Cn N,
        Poly.toFn (a j) θ = dzParam j (cplx (F.r ⟨0, F.hn⟩)) (0, θ) := fun θ => by
      dsimp [a]
      rw [toFn_evalZZero, hP_fn]
      exact (congrFun (Poly.dzDir_inl_toFnParam j P) (0, θ)).symm
    exact ⟨hpos, hQj, ha00, hcoeff, htoFn⟩
  -- Step 2: `r_1(0, θ) = 0` for all `θ`, so `∂_{θ_l} ∂_{θ̄_l} r_1(0, θ) = 0`.
  have step2 : (∀ θ : Cn N, F.r ⟨0, F.hn⟩ (0, θ) = 0) ∧
      (∀ (l : Fin N) (θ : Cn N), dtheta l (dthetabar l (cplx (F.r ⟨0, F.hn⟩))) (0, θ) = 0) := by
    have hr0_θ : ∀ θ : Cn N, F.r ⟨0, F.hn⟩ (0, θ) = 0 := fun θ => by
      simpa using (rkVanish (F.slice θ)).2 ⟨0, F.hn⟩ (Or.inl rfl)
    refine ⟨hr0_θ, fun l θ => ?_⟩
    have hcplx0 : (fun θ' : Cn N => cplx (F.r ⟨0, F.hn⟩) (0, θ')) = 0 := by
      funext θ'
      simp [cplx, hr0_θ θ']
    have hdbar0 : ∀ θ' : Cn N, dthetabar l (cplx (F.r ⟨0, F.hn⟩)) (0, θ') = 0 := fun θ' => by
      have hdiff : DifferentiableAt ℝ (cplx (F.r ⟨0, F.hn⟩)) (0, θ') := by
        rw [hP_fn]
        exact Poly.differentiable_toFnParam P (0, θ')
      rw [dthetabar_eq_dzbar_thetaSlice hdiff l, hcplx0]
      exact congrFun (dzbarDir_zero_fn (Cn.e l)) θ'
    have hdbar_diff : DifferentiableAt ℝ (dthetabar l (cplx (F.r ⟨0, F.hn⟩))) (0, θ) := by
      have heq : dthetabar l (cplx (F.r ⟨0, F.hn⟩)) =
          Poly.toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inr l)) P) := by
        rw [hP_fn]
        exact Poly.dzbarDir_inr_toFnParam l P
      rw [heq]
      exact Poly.differentiable_toFnParam _ (0, θ)
    rw [dtheta_eq_dz_thetaSlice hdbar_diff l,
      show (fun θ' => dthetabar l (cplx (F.r ⟨0, F.hn⟩)) (0, θ')) = 0 from funext hdbar0]
    exact congrFun (dzDir_zero_fn (Cn.e l)) θ
  -- Step 3: Plurisubharmonicity on `ℂⁿ × ℂᴺ` at `(0, θ)` gives `∂_{z_j} ∂_{θ̄_l} r_1(0, θ) = 0`,
  -- so `a_j` is a holomorphic polynomial in `θ`.
  have step3 : ∀ j : Fin n, 1 ≤ j.val →
      (∀ (l : Fin N) (θ : Cn N), dzParam j (dthetabar l (cplx (F.r ⟨0, F.hn⟩))) (0, θ) = 0) ∧
      Poly.IsHolomorphic (a j) := by
    intro j hj1
    let u : Cn (n + N) → ℝ := F.r ⟨0, F.hn⟩ ∘ paramEquiv.symm
    have hcu : cplx u = cplx (F.r ⟨0, F.hn⟩) ∘ paramEquiv.symm := rfl
    have hmixed : ∀ (l : Fin N) (θ : Cn N),
        dzParam j (dthetabar l (cplx (F.r ⟨0, F.hn⟩))) (0, θ) = 0 := by
      intro l θ
      have hdbar_eq : dthetabar l (cplx (F.r ⟨0, F.hn⟩)) ∘ paramEquiv.symm =
          dzbar (Fin.natAdd n l) (cplx u) := by
        funext y
        change dthetabar l (cplx (F.r ⟨0, F.hn⟩)) (paramEquiv.symm y) = _
        rw [dthetabar_eq_dzbar_paramEquiv, ContinuousLinearEquiv.apply_symm_apply, hcu]
      have hdiag : dz (Fin.natAdd n l) (dzbar (Fin.natAdd n l) (cplx u)) (paramEquiv (0, θ)) = 0 := by
        rw [← hdbar_eq, ← dtheta_eq_dz_paramEquiv]
        exact step2.2 l θ
      have hoff := ((pshOps (m := n + N) (by have := F.hn; omega)).2.2.2 hpsh
        (paramEquiv (0, θ)) (Fin.natAdd n l) (Fin.castAdd N j) hdiag).2
      rw [dzParam_eq_dz_paramEquiv, hdbar_eq]
      exact hoff
    refine ⟨hmixed, ?_⟩
    rw [Poly.isHolomorphic_iff_dzbar_toFn]
    intro l
    funext θ
    have hcomm : dzParam j (dthetabar l (cplx (F.r ⟨0, F.hn⟩))) (0, θ) =
        dthetabar l (dzParam j (cplx (F.r ⟨0, F.hn⟩))) (0, θ) := by
      have hsm : ContDiffOn ℝ ∞ (cplx (F.r ⟨0, F.hn⟩)) Set.univ := by
        rw [hP_fn]
        exact (Poly.contDiff_toFnParam P).contDiffOn
      exact dzDir_dzbarDir_comm_on hsm isOpen_univ (ez j) (etheta l) (Set.mem_univ (0, θ))
    have hdz_diff : DifferentiableAt ℝ (dzParam j (cplx (F.r ⟨0, F.hn⟩))) (0, θ) := by
      have heq : dzParam j (cplx (F.r ⟨0, F.hn⟩)) =
          Poly.toFnParam (Poly.pderivZ (Sum.inl j) P) := by
        rw [hP_fn]
        exact Poly.dzDir_inl_toFnParam j P
      rw [heq]
      exact Poly.differentiable_toFnParam _ (0, θ)
    have hslice_eq : Poly.toFn (a j) = fun θ' => dzParam j (cplx (F.r ⟨0, F.hn⟩)) (0, θ') :=
      funext (step1 j hj1).2.2.2.2
    rw [hslice_eq, ← dthetabar_eq_dzbar_thetaSlice hdz_diff l, ← hcomm, hmixed l θ]
    rfl
  -- Step 4: Every monomial `z_j θ^γ θ̄^δ` occurring in `r_1` (`j ≥ 2`) has `δ = 0` and `γ ≠ 0`,
  -- hence is pure.
  have step4 : ∀ j : Fin n, 1 ≤ j.val → ∀ γ δ : Fin N → ℕ,
      Poly.zcoeffParam P (Pi.single j 1) 0 γ δ ≠ 0 →
      δ = 0 ∧ γ ≠ 0 ∧ IsPureParamIdx (Pi.single j 1) 0 γ 0 ∧ IsPureParamIdx (0 : Fin n → ℕ) 0 γ 0 := by
    intro j hj1 γ δ hc
    have hcoeff_eq := (step1 j hj1).2.2.2.1
    have haj_ne : Poly.zcoeff (a j) γ δ ≠ 0 := by rwa [hcoeff_eq]
    have hδ : δ = 0 := (step3 j hj1).2 γ δ haj_ne
    subst hδ
    have hγ : γ ≠ 0 := by
      intro hγ0
      subst hγ0
      exact haj_ne (step1 j hj1).2.2.1
    have hsingle_ne : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := by
      intro h0
      have := congrFun h0 j
      simp at this
    exact ⟨rfl, hγ, Or.inl ⟨rfl, rfl, Or.inl hsingle_ne⟩, Or.inl ⟨rfl, rfl, Or.inr hγ⟩⟩
  -- Step 5: Normal form `(6.2)` excludes pure terms in `f_1` (`j ≥ p + 2`) and `f_j` (`2 ≤ j ≤ p + 1`),
  -- hence `a_j ≡ 0`.
  have step5 :
      (∀ j : Fin n, 1 ≤ j.val → ∀ θ : Cn N,
        Poly.zcoeff (Poly.slice P θ) (Pi.single j 1) 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → ∀ θ : Cn N,
        dz j (cplx ((F.slice θ).r ⟨0, F.hn⟩)) 0 = 0) := by
    obtain ⟨W⟩ := hnorm
    let idx : Fin p → Fin n := fun k => ⟨k.val + 1, by have := W.hpv; have := W.hvn; omega⟩
    let P_norm : Poly (Fin n ⊕ Fin N) :=
      (Poly.zParam ⟨0, F.hn⟩ + Poly.zbarParam ⟨0, F.hn⟩) +
      (∑ k : Fin p, Poly.zParam (idx k) * Poly.zbarParam (idx k)) +
      W.f ⟨0, F.hn⟩ +
      ∑ k : Fin p, (Poly.zParam (idx k) * W.f (idx k) +
        Poly.zbarParam (idx k) * Poly.conjPoly (W.f (idx k)))
    have hP_eq : P = P_norm := by
      apply Poly.toFnParam_injective
      funext ⟨z, θ⟩
      rw [← congrFun hP_fn (z, θ), W.eq_r1 z θ]
      simp only [P_norm, Poly.toFnParam_add, Poly.toFnParam_zParam, Poly.toFnParam_zbarParam]
      have hsum1 : Poly.toFnParam
          (∑ k : Fin p, Poly.zParam (idx k) * Poly.zbarParam (idx k)) (z, θ) =
          ∑ k : Fin p, ((‖z (idx k)‖ ^ 2 : ℝ) : ℂ) := by
        rw [toFnParam_finset_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Poly.toFnParam_mul, Poly.toFnParam_zParam, Poly.toFnParam_zbarParam,
          mul_conj_eq_norm_sq]
      have hsum2 : Poly.toFnParam
          (∑ k : Fin p, (Poly.zParam (idx k) * W.f (idx k) +
            Poly.zbarParam (idx k) * Poly.conjPoly (W.f (idx k)))) (z, θ) =
          ∑ k : Fin p, ((2 * (z (idx k) * Poly.toFnParam (W.f (idx k)) (z, θ)).re : ℝ) : ℂ) := by
        rw [toFnParam_finset_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Poly.toFnParam_add, Poly.toFnParam_mul, Poly.toFnParam_zParam,
          Poly.toFnParam_zbarParam, Poly.toFnParam_conjPoly, ← map_mul, add_conj_eq_two_re]
      rw [hsum1, hsum2, add_conj_eq_two_re]
      push_cast
      ring
    have hzcoeff_zero : ∀ j : Fin n, 1 ≤ j.val → ∀ γ δ : Fin N → ℕ,
        Poly.zcoeffParam P (Pi.single j 1) 0 γ δ = 0 := by
      intro j hj1 γ δ
      by_contra hc
      obtain ⟨hδ0, _, hpure_j, hpure_0⟩ := step4 j hj1 γ δ hc
      subst hδ0
      have hc' : Poly.zcoeffParam P_norm (Pi.single j 1) 0 γ 0 ≠ 0 := hP_eq ▸ hc
      have hz0 : Poly.zcoeffParam (Poly.zParam ⟨0, F.hn⟩) (Pi.single j 1) 0 γ 0 = 0 := by
        have hmul1 : (Poly.zParam ⟨0, F.hn⟩ : Poly (Fin n ⊕ Fin N)) = Poly.zParam ⟨0, F.hn⟩ * 1 :=
          (mul_one _).symm
        rw [hmul1, zcoeffParam_zParam_mul_single]
        have hne : (⟨0, F.hn⟩ : Fin n) ≠ j := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      have hzbar0 : Poly.zcoeffParam (Poly.zbarParam ⟨0, F.hn⟩) (Pi.single j 1) 0 γ 0 = 0 := by
        have hmul1 : (Poly.zbarParam ⟨0, F.hn⟩ : Poly (Fin n ⊕ Fin N)) =
            Poly.zbarParam ⟨0, F.hn⟩ * 1 := (mul_one _).symm
        rw [hmul1, zcoeffParam_zbarParam_mul_zero]
      have hquad0 : Poly.zcoeffParam
          (∑ k : Fin p, Poly.zParam (idx k) * Poly.zbarParam (idx k)) (Pi.single j 1) 0 γ 0 = 0 := by
        rw [zcoeffParam_finset_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [mul_comm]
        exact zcoeffParam_zbarParam_mul_zero (idx k) (Poly.zParam (idx k)) (Pi.single j 1) γ 0
      have hsum_red : Poly.zcoeffParam
          (∑ k : Fin p, (Poly.zParam (idx k) * W.f (idx k) +
            Poly.zbarParam (idx k) * Poly.conjPoly (W.f (idx k)))) (Pi.single j 1) 0 γ 0 =
          ∑ k : Fin p, (if idx k = j then Poly.zcoeffParam (W.f (idx k)) 0 0 γ 0 else 0) := by
        rw [zcoeffParam_finset_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [zcoeffParam_add, zcoeffParam_zParam_mul_single, zcoeffParam_zbarParam_mul_zero, add_zero]
      have hP_norm_coeff : Poly.zcoeffParam P_norm (Pi.single j 1) 0 γ 0 =
          Poly.zcoeffParam (W.f ⟨0, F.hn⟩) (Pi.single j 1) 0 γ 0 +
          ∑ k : Fin p, (if idx k = j then Poly.zcoeffParam (W.f (idx k)) 0 0 γ 0 else 0) := by
        dsimp only [P_norm]
        simp only [zcoeffParam_add, hz0, hzbar0, hquad0, hsum_red]
        ring
      rw [hP_norm_coeff] at hc'
      by_cases hjp : p + 1 ≤ j.val
      · have hsum0 : (∑ k : Fin p,
            if idx k = j then Poly.zcoeffParam (W.f (idx k)) 0 0 γ 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : idx k ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp [idx] at this; omega
          simp [hne]
        rw [hsum0, add_zero] at hc'
        have h0_lt_v : (⟨0, F.hn⟩ : Fin n).val < v := Nat.zero_lt_of_lt W.hpv
        exact (withoutPureTerms_param_iff (W.f ⟨0, F.hn⟩)).mp
          (W.noPure ⟨0, F.hn⟩ h0_lt_v) (Pi.single j 1) 0 γ 0 hc' hpure_j
      · have hj_le_p : j.val ≤ p := by omega
        have hf0 : Poly.zcoeffParam (W.f ⟨0, F.hn⟩) (Pi.single j 1) 0 γ 0 = 0 := by
          by_contra hf0_ne
          have hdep := (W.dep_base ⟨0, F.hn⟩ (Nat.zero_le p) (Pi.single j 1) 0 γ 0 hf0_ne
            j (by change ¬ p + 1 ≤ j.val; omega)).1
          simp at hdep
        let k₀ : Fin p := ⟨j.val - 1, by omega⟩
        have hk₀_eq : idx k₀ = j := Fin.ext (by dsimp [idx, k₀]; omega)
        have hsum_k0 : (∑ k : Fin p,
            if idx k = j then Poly.zcoeffParam (W.f (idx k)) 0 0 γ 0 else 0) =
            Poly.zcoeffParam (W.f j) 0 0 γ 0 := by
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀_eq]
          · intro k _ hk_ne
            have hidx_ne : idx k ≠ j := fun h => hk_ne <| Fin.ext <| by
              have := congrArg Fin.val h; dsimp [idx, k₀] at this ⊢; omega
            simp [hidx_ne]
          · intro hk₀_mem
            exact False.elim (hk₀_mem (Finset.mem_univ k₀))
        rw [hf0, zero_add, hsum_k0] at hc'
        exact (withoutPureTerms_param_iff (W.f j)).mp
          (W.noPure j (by have := W.hpv; omega)) 0 0 γ 0 hc' hpure_0
    have hslice_zero : ∀ j : Fin n, 1 ≤ j.val → ∀ θ : Cn N,
        Poly.zcoeff (Poly.slice P θ) (Pi.single j 1) 0 = 0 := by
      intro j hj1 θ
      by_contra hne
      obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hne
      exact hγδ (hzcoeff_zero j hj1 γ δ)
    refine ⟨hslice_zero, fun j hj1 θ => ?_⟩
    have hfn_slice : cplx ((F.slice θ).r ⟨0, F.hn⟩) = Poly.toFn (Poly.slice P θ) := by
      rw [Poly.toFn_slice]
      funext z
      simpa [cplx] using congrFun hP_fn (z, θ)
    rw [hfn_slice, dz_toFn_zero]
    exact hslice_zero j hj1 θ
  -- Step 6: Monomials of `Λ_{(2)}`-weight `< 1` are `1`, `z_j`, `z̄_j` (`j ≥ 2`), none of which occur;
  -- hence `r_1(·, θ) ∈ 𝒜(1; Λ_{(2)})`.
  have step6 : ∀ θ : Cn N,
      cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass (oneTwoWeight n).recip 1 := by
    intro θ
    let Ls2 : ParamWeight n := ParamWeight.ofWeight (oneTwoWeight_isFinite n) hε
    have hLs2_recip : Ls2.recip = (oneTwoWeight n).recip :=
      ParamWeight.recip_ofWeight (oneTwoWeight_isFinite n) hε
    have hfn_slice : cplx ((F.slice θ).r ⟨0, F.hn⟩) = Poly.toFn (Poly.slice P θ) := by
      rw [Poly.toFn_slice]
      funext z
      simpa [cplx] using congrFun hP_fn (z, θ)
    rw [hfn_slice, ← hLs2_recip]
    rw [((monomialCalculus Ls2 P 0 1 0).2.2.2.2.2.2.2.2.2 (Poly.slice P θ)).2]
    intro α β hc
    change 1 ≤ wt Ls2.recip α β
    rw [hLs2_recip]
    by_contra hlt_not
    have hlt : wt (oneTwoWeight n).recip α β < 1 := lt_of_not_ge hlt_not
    let i₀ : Fin n := ⟨0, F.hn⟩
    have hrec_i0 : (oneTwoWeight n).recip i₀ = 1 := by
      change wtRecip (if i₀.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)) = 1
      simp [i₀, wtRecip]
    have hrec_ge_half : ∀ i : Fin n, (1 / 2 : ℝ) ≤ (oneTwoWeight n).recip i := by
      intro i
      change (1 / 2 : ℝ) ≤ wtRecip (if i.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ))
      by_cases hi : i.val = 0
      · simp [hi, wtRecip]; norm_num
      · simp [hi, wtRecip]
    have hnonneg : ∀ i : Fin n, 0 ≤ ((α i : ℝ) + (β i : ℝ)) * (oneTwoWeight n).recip i :=
      fun i => mul_nonneg (by positivity) (Weight.recip_nonneg _ i)
    have hi0_lt : ((α i₀ : ℝ) + (β i₀ : ℝ)) < 1 := by
      have hle : ((α i₀ : ℝ) + (β i₀ : ℝ)) * (oneTwoWeight n).recip i₀ ≤
          wt (oneTwoWeight n).recip α β :=
        Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i₀)
      rw [hrec_i0, mul_one] at hle
      exact lt_of_le_of_lt hle hlt
    have hi0_nat : α i₀ + β i₀ = 0 := by
      have hcast : ((α i₀ + β i₀ : ℕ) : ℝ) < 1 := by push_cast; exact hi0_lt
      have : α i₀ + β i₀ < 1 := by exact_mod_cast hcast
      omega
    have hα_i0 : α i₀ = 0 := by omega
    have hβ_i0 : β i₀ = 0 := by omega
    have hhalf_sum : (1 / 2 : ℝ) * (((∑ i : Fin n, α i) + (∑ i : Fin n, β i) : ℕ) : ℝ) ≤
        wt (oneTwoWeight n).recip α β := by
      have hsum_eq : (1 / 2 : ℝ) * (((∑ i : Fin n, α i) + (∑ i : Fin n, β i) : ℕ) : ℝ) =
          ∑ i : Fin n, ((α i : ℝ) + (β i : ℝ)) * (1 / 2 : ℝ) := by
        push_cast
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hrec_ge_half i) (by positivity)
    have htot_le_one : (∑ i : Fin n, α i) + (∑ i : Fin n, β i) ≤ 1 := by
      have hlt2 : (((∑ i : Fin n, α i) + (∑ i : Fin n, β i) : ℕ) : ℝ) < 2 := by
        linarith [lt_of_le_of_lt hhalf_sum hlt]
      have : (∑ i : Fin n, α i) + (∑ i : Fin n, β i) < 2 := by exact_mod_cast hlt2
      omega
    by_cases htot0 : (∑ i : Fin n, α i) + (∑ i : Fin n, β i) = 0
    · have hα0 : α = 0 := funext fun i => by
        have : ∑ k : Fin n, α k = 0 := by omega
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp this i (Finset.mem_univ i)
      have hβ0 : β = 0 := funext fun i => by
        have : ∑ k : Fin n, β k = 0 := by omega
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp this i (Finset.mem_univ i)
      subst hα0; subst hβ0
      have hc00 : Poly.zcoeff (Poly.slice P θ) 0 0 = 0 := by
        rw [← Poly.zeval_zero_eq_zcoeff]
        have h0 : Poly.zeval (Poly.slice P θ) 0 = Poly.toFn (Poly.slice P θ) 0 := by
          rw [Poly.toFn_zero_pt, Poly.zeval_zero]
        rw [h0, ← hfn_slice]
        simp [cplx, step2.1 θ]
      exact hc hc00
    · by_cases hα_sum1 : ∑ i : Fin n, α i = 1
      · have hβ_sum0 : ∑ i : Fin n, β i = 0 := by omega
        have hβ0 : β = 0 := funext fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hβ_sum0 i (Finset.mem_univ i)
        obtain ⟨j, rfl⟩ := eq_single_one_of_sum_eq_one hα_sum1
        subst hβ0
        have hj1 : 1 ≤ j.val := by
          by_contra hj0
          have hji0 : j = i₀ := Fin.ext (by dsimp [i₀]; omega)
          subst hji0
          simp at hα_i0
        exact hc (step5.1 j hj1 θ)
      · have hα_sum0 : ∑ i : Fin n, α i = 0 := by omega
        have hβ_sum1 : ∑ i : Fin n, β i = 1 := by omega
        have hα0 : α = 0 := funext fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hα_sum0 i (Finset.mem_univ i)
        obtain ⟨j, rfl⟩ := eq_single_one_of_sum_eq_one hβ_sum1
        subst hα0
        have hj1 : 1 ≤ j.val := by
          by_contra hj0
          have hji0 : j = i₀ := Fin.ext (by dsimp [i₀]; omega)
          subst hji0
          simp at hβ_i0
        have hreal : ∀ z ∈ (Set.univ : Set (Cn n)),
            conj (Poly.toFn (Poly.slice P θ) z) = Poly.toFn (Poly.slice P θ) z := by
          intro z _
          rw [← hfn_slice]
          simp [cplx]
        have hsymm := (Poly.zcoeff_conj_symm_iff_toFn_real (Poly.slice P θ)
          isOpen_univ Set.univ_nonempty).mp hreal (Pi.single j 1) 0
        rw [step5.1 j hj1 θ, map_zero] at hsymm
        exact hc hsymm
  exact ⟨⟨P, hP_fn, step5.1⟩, step5.2, step6⟩

end Catlin.C84.W2
