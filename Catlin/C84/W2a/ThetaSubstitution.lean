import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.MonomialCalculus
import Catlin.Cited.PolyIdentity

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

private def sigmaIdx {n N : ℕ} :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)
  | Sum.inl (Sum.inl j) => Sum.inl (Sum.inl j)
  | Sum.inl (Sum.inr l) => Sum.inl (Sum.inr l)
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
  | Sum.inr (Sum.inr l) => Sum.inl (Sum.inr l)

private noncomputable abbrev sigmaVar {n N : ℕ} :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N) :=
  Sum.elim
    (Sum.elim Poly.zParam Poly.theta)
    (Sum.elim Poly.zbarParam Poly.theta)

private theorem aeval_sigmaVar_eq_rename {n N : ℕ} :
    (MvPolynomial.aeval (sigmaVar (n := n) (N := N)) :
      Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin n ⊕ Fin N)) =
    MvPolynomial.rename sigmaIdx := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [MvPolynomial.aeval_X, MvPolynomial.rename_X]
  rcases s with (j | l) | (j | l) <;> rfl

private theorem mapDomain_sigmaIdx_biIdx {n N : ℕ}
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Finsupp.mapDomain sigmaIdx (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) =
      Poly.biIdx (Sum.elim α (γ + δ)) (Sum.elim β 0) := by
  classical
  ext t
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases t with (j | l) | (j | l)
  · simp [sigmaIdx, Finsupp.single_apply, Poly.biIdx_inl]
  · simp [sigmaIdx, Finsupp.single_apply, Poly.biIdx_inl, Poly.biIdx_inr]
  · simp [sigmaIdx, Finsupp.single_apply, Poly.biIdx_inr]
  · simp [sigmaIdx, Poly.biIdx_inr]

private theorem aeval_sigmaVar_zmonoParam {n N : ℕ}
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    MvPolynomial.aeval sigmaVar (Poly.zmonoParam α β γ δ) =
      Poly.zmonoParam α β (γ + δ) 0 := by
  rw [aeval_sigmaVar_eq_rename, Poly.zmonoParam, Poly.zmono, MvPolynomial.rename_monomial,
    mapDomain_sigmaIdx_biIdx]
  rfl

private theorem exists_of_zcoeffParam_aeval_sigmaVar_ne_zero {n N : ℕ}
    {p : Poly (Fin n ⊕ Fin N)} {α β : Fin n → ℕ} {κ δ' : Fin N → ℕ}
    (hc : Poly.zcoeffParam (MvPolynomial.aeval sigmaVar p) α β κ δ' ≠ 0) :
    δ' = 0 ∧ ∃ γ δ : Fin N → ℕ, γ + δ = κ ∧ Poly.zcoeffParam p α β γ δ ≠ 0 := by
  classical
  have hsum_ne :
      (∑ d ∈ p.support,
        (MvPolynomial.aeval sigmaVar (MvPolynomial.monomial d (p.coeff d))).coeff
          (Poly.biIdx (Sum.elim α κ) (Sum.elim β δ'))) ≠ 0 := by
    rw [← MvPolynomial.coeff_sum, ← map_sum, ← p.as_sum]
    exact hc
  obtain ⟨d, hd_mem, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  let α₀ : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
  let β₀ : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
  let γ₀ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ₀ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hd_eq : d = Poly.biIdx (Sum.elim α₀ γ₀) (Sum.elim β₀ δ₀) := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hmon : MvPolynomial.aeval sigmaVar (MvPolynomial.monomial d (p.coeff d)) =
      MvPolynomial.monomial (Poly.biIdx (Sum.elim α₀ (γ₀ + δ₀)) (Sum.elim β₀ 0)) (p.coeff d) := by
    rw [hd_eq, aeval_sigmaVar_eq_rename, MvPolynomial.rename_monomial, mapDomain_sigmaIdx_biIdx]
  rw [hmon, MvPolynomial.coeff_monomial] at hd_ne
  split_ifs at hd_ne with hbi
  · have hα : α₀ = α := funext fun j => by
      simpa [Poly.biIdx_inl] using congrArg (fun x => x (Sum.inl (Sum.inl j))) hbi
    have hκ : γ₀ + δ₀ = κ := funext fun l => by
      simpa [Poly.biIdx_inl] using congrArg (fun x => x (Sum.inl (Sum.inr l))) hbi
    have hβ : β₀ = β := funext fun j => by
      simpa [Poly.biIdx_inr] using congrArg (fun x => x (Sum.inr (Sum.inl j))) hbi
    have hδ' : (0 : Fin N → ℕ) = δ' := funext fun l => by
      simpa [Poly.biIdx_inr] using congrArg (fun x => x (Sum.inr (Sum.inr l))) hbi
    refine ⟨hδ'.symm, γ₀, δ₀, hκ, ?_⟩
    rw [Poly.zcoeffParam, Poly.zcoeff, ← hα, ← hβ, ← hd_eq]
    exact MvPolynomial.mem_support_iff.mp hd_mem
  · exact absurd rfl hd_ne

private theorem toFnParam_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (h : ι → Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (∑ a ∈ s, h a) x = ∑ a ∈ s, Poly.toFnParam (h a) x := by
  unfold Poly.toFnParam Poly.zeval
  exact map_sum (MvPolynomial.eval _) h s

private theorem sumElim_sub_single_inl {n N : ℕ} (α : Fin n → ℕ) (γ : Fin N → ℕ) (j : Fin n) :
    Sum.elim α γ - Pi.single (Sum.inl j) 1 = Sum.elim (α - Pi.single j 1) γ := by
  classical
  ext s
  cases s with
  | inl i => simp [Pi.single_apply]
  | inr l => simp

private theorem pderivZ_inl_zmonoParam {n N : ℕ} (j : Fin n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.pderivZ (Sum.inl j) (Poly.zmonoParam α β γ δ) =
      (α j : ℂ) • Poly.zmonoParam (α - Pi.single j 1) β γ δ := by
  classical
  unfold Poly.pderivZ Poly.zmonoParam
  rw [Poly.pderivZ_zmono, Sum.elim_inl, sumElim_sub_single_inl]

private theorem pderivZbar_inl_zmonoParam {n N : ℕ} (j : Fin n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.pderivZbar (Sum.inl j) (Poly.zmonoParam α β γ δ) =
      (β j : ℂ) • Poly.zmonoParam α (β - Pi.single j 1) γ δ := by
  classical
  unfold Poly.pderivZbar Poly.zmonoParam
  rw [Poly.pderivZbar_zmono, Sum.elim_inl, sumElim_sub_single_inl]

private theorem pderivZ_smul {ι : Type*} (i : ι) (c : ℂ) (p : Poly ι) :
    Poly.pderivZ i (c • p) = c • Poly.pderivZ i p :=
  (MvPolynomial.pderiv (Sum.inl i)).map_smul c p

private theorem pderivZbar_smul {ι : Type*} (i : ι) (c : ℂ) (p : Poly ι) :
    Poly.pderivZbar i (c • p) = c • Poly.pderivZbar i p :=
  (MvPolynomial.pderiv (Sum.inr i)).map_smul c p

private theorem pderivZ_sum {ι α : Type*} (i : ι) (s : Finset α) (h : α → Poly ι) :
    Poly.pderivZ i (∑ a ∈ s, h a) = ∑ a ∈ s, Poly.pderivZ i (h a) :=
  map_sum (MvPolynomial.pderiv (Sum.inl i)) h s

private theorem pderivZbar_sum {ι α : Type*} (i : ι) (s : Finset α) (h : α → Poly ι) :
    Poly.pderivZbar i (∑ a ∈ s, h a) = ∑ a ∈ s, Poly.pderivZbar i (h a) :=
  map_sum (MvPolynomial.pderiv (Sum.inr i)) h s

/-- [c84:aux:W2-theta-substitution] Properties of the `ℂ`-algebra homomorphism
`σ : ℂ[w, w̄, θ, θ̄] → ℂ[w, w̄, θ]` sending `θ̄_l ↦ θ_l`: agreement on `θ ∈ ℝᴺ`, commutation with
`∂_{w_j}`, `∂_{w̄_j}`, and `w = 0`, joint holomorphy, and preservation of `ℋ(t; Λ*)`, slice
`ℋ(t; Λ')`, and `α = β = 0` vanishing. -/
theorem thetaSubstitution {n N : ℕ} (hN : 1 ≤ N) (Ls : ParamWeight n)
    (f g : Poly (Fin n ⊕ Fin N)) (t : ℝ) :
    let σ : Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin n ⊕ Fin N) :=
      MvPolynomial.aeval
        (Sum.elim
          (Sum.elim Poly.zParam Poly.theta)
          (Sum.elim Poly.zbarParam Poly.theta))
    let evalZeroZ : Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin n ⊕ Fin N) :=
      MvPolynomial.aeval
        (Sum.elim
          (Sum.elim (0 : Fin n → Poly (Fin n ⊕ Fin N)) Poly.theta)
          (Sum.elim (0 : Fin n → Poly (Fin n ⊕ Fin N)) Poly.thetabar))
    (∀ (w : Cn n) (θ : Cn N),
      (∀ l : Fin N, (θ l).im = 0) →
      Poly.toFnParam (σ f) (w, θ) = Poly.toFnParam f (w, θ)) ∧
    (σ (f + g) = σ f + σ g ∧
      σ (f * g) = σ f * σ g ∧
      (∀ c : ℂ, σ (MvPolynomial.C c) = MvPolynomial.C c) ∧
      (∀ j : Fin n,
        σ (Poly.pderivZ (Sum.inl j) f) = Poly.pderivZ (Sum.inl j) (σ f) ∧
        σ (Poly.pderivZbar (Sum.inl j) f) = Poly.pderivZbar (Sum.inl j) (σ f)) ∧
      σ (evalZeroZ f) = evalZeroZ (σ f)) ∧
    (f.IsHolomorphicInZ → (σ f).IsHolomorphic) ∧
    (f ∈ Ls.hclass N t → σ f ∈ Ls.hclass N t) ∧
    (∀ Λ' : CnWeight n,
      (∀ θ : Cn N, Poly.slice f θ ∈ Hclass Λ'.recip t) →
      ∀ θ : Cn N, Poly.slice (σ f) θ ∈ Hclass Λ'.recip t) ∧
    ((∀ γ δ : Fin N → ℕ, Poly.zcoeffParam f 0 0 γ δ = 0) →
      ∀ γ δ : Fin N → ℕ, Poly.zcoeffParam (σ f) 0 0 γ δ = 0) := by
  let _ := hN
  intro σ evalZeroZ
  -- Step 1: Action of σ on monomials m_{αβγδ} and resulting monomial support of σ p.
  have step1 :
      (∀ (α β : Fin n → ℕ) (γ δ : Fin N → ℕ),
        σ (Poly.zmonoParam α β γ δ) = Poly.zmonoParam α β (γ + δ) 0) ∧
      (∀ (p : Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (κ δ' : Fin N → ℕ),
        Poly.zcoeffParam (σ p) α β κ δ' ≠ 0 →
        δ' = 0 ∧ ∃ γ δ : Fin N → ℕ, γ + δ = κ ∧ Poly.zcoeffParam p α β γ δ ≠ 0) :=
    ⟨aeval_sigmaVar_zmonoParam, fun _ _ _ _ _ hc =>
      exists_of_zcoeffParam_aeval_sigmaVar_ne_zero hc⟩
  -- Step 2: Part (a) — pointwise agreement on w ∈ ℂⁿ and real θ ∈ ℝᴺ.
  have step2 : ∀ (w : Cn n) (θ : Cn N),
      (∀ l : Fin N, (θ l).im = 0) →
      Poly.toFnParam (σ f) (w, θ) = Poly.toFnParam f (w, θ) := by
    classical
    intro w θ hθ
    have hconj : ∀ l : Fin N, conj (θ l) = θ l := fun l =>
      Complex.ext rfl (by simp [hθ l])
    conv_lhs => rw [f.as_sum]
    conv_rhs => rw [f.as_sum]
    rw [map_sum σ, toFnParam_sum, toFnParam_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    let α₀ : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
    let β₀ : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
    let γ₀ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
    let δ₀ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
    have hd_eq : MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.C (f.coeff d) * Poly.zmonoParam α₀ β₀ γ₀ δ₀ := by
      have hidx : d = Poly.biIdx (Sum.elim α₀ γ₀) (Sum.elim β₀ δ₀) := by
        ext s; rcases s with (j | l) | (j | l) <;> rfl
      rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, ← hidx]
    rw [hd_eq, map_mul σ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, step1.1,
      Poly.toFnParam_mul, Poly.toFnParam_mul, Poly.toFnParam_C,
      Poly.toFnParam_zmonoParam, Poly.toFnParam_zmonoParam]
    have hprod_θ :
        (∏ l : Fin N, θ l ^ (γ₀ + δ₀) l) * (∏ l : Fin N, conj (θ l) ^ (0 : Fin N → ℕ) l) =
          (∏ l : Fin N, θ l ^ γ₀ l) * (∏ l : Fin N, conj (θ l) ^ δ₀ l) := by
      simp only [Pi.add_apply, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, hconj,
        pow_add, Finset.prod_mul_distrib]
    calc
      f.coeff d * ((∏ j, w j ^ α₀ j) * (∏ j, conj (w j) ^ β₀ j) *
          (∏ l, θ l ^ (γ₀ + δ₀) l) * (∏ l, conj (θ l) ^ (0 : Fin N → ℕ) l))
        = f.coeff d * (((∏ j, w j ^ α₀ j) * (∏ j, conj (w j) ^ β₀ j)) *
            ((∏ l, θ l ^ (γ₀ + δ₀) l) * (∏ l, conj (θ l) ^ (0 : Fin N → ℕ) l))) := by ring
      _ = f.coeff d * (((∏ j, w j ^ α₀ j) * (∏ j, conj (w j) ^ β₀ j)) *
            ((∏ l, θ l ^ γ₀ l) * (∏ l, conj (θ l) ^ δ₀ l))) := by rw [hprod_θ]
      _ = f.coeff d * ((∏ j, w j ^ α₀ j) * (∏ j, conj (w j) ^ β₀ j) *
            (∏ l, θ l ^ γ₀ l) * (∏ l, conj (θ l) ^ δ₀ l)) := by ring
  -- Step 3: Part (b) — ℂ-algebra homomorphism laws and commutation with ∂_{w_j}, ∂_{w̄_j}, w = 0.
  have step3 : σ (f + g) = σ f + σ g ∧
      σ (f * g) = σ f * σ g ∧
      (∀ c : ℂ, σ (MvPolynomial.C c) = MvPolynomial.C c) ∧
      (∀ j : Fin n,
        σ (Poly.pderivZ (Sum.inl j) f) = Poly.pderivZ (Sum.inl j) (σ f) ∧
        σ (Poly.pderivZbar (Sum.inl j) f) = Poly.pderivZbar (Sum.inl j) (σ f)) ∧
      σ (evalZeroZ f) = evalZeroZ (σ f) := by
    refine ⟨map_add σ f g, map_mul σ f g, fun c => MvPolynomial.aeval_C _ c, ?_, ?_⟩
    · intro j
      classical
      have hmon_eq : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
          σ (Poly.pderivZ (Sum.inl j) (MvPolynomial.monomial d (f.coeff d))) =
            Poly.pderivZ (Sum.inl j) (σ (MvPolynomial.monomial d (f.coeff d))) ∧
          σ (Poly.pderivZbar (Sum.inl j) (MvPolynomial.monomial d (f.coeff d))) =
            Poly.pderivZbar (Sum.inl j) (σ (MvPolynomial.monomial d (f.coeff d))) := by
        intro d
        let α₀ : Fin n → ℕ := fun i => d (Sum.inl (Sum.inl i))
        let β₀ : Fin n → ℕ := fun i => d (Sum.inr (Sum.inl i))
        let γ₀ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
        let δ₀ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
        have hd_eq : MvPolynomial.monomial d (f.coeff d) =
            (f.coeff d) • Poly.zmonoParam α₀ β₀ γ₀ δ₀ := by
          have hidx : d = Poly.biIdx (Sum.elim α₀ γ₀) (Sum.elim β₀ δ₀) := by
            ext s; rcases s with (i | l) | (i | l) <;> rfl
          rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hidx]
        rw [hd_eq]
        refine ⟨?_, ?_⟩
        · rw [pderivZ_smul, pderivZ_inl_zmonoParam,
            map_smul σ, map_smul σ, step1.1,
            map_smul σ, step1.1, pderivZ_smul, pderivZ_inl_zmonoParam]
        · rw [pderivZbar_smul, pderivZbar_inl_zmonoParam,
            map_smul σ, map_smul σ, step1.1,
            map_smul σ, step1.1, pderivZbar_smul, pderivZbar_inl_zmonoParam]
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [f.as_sum]
        conv_rhs => rw [f.as_sum]
        rw [pderivZ_sum, map_sum σ, map_sum σ, pderivZ_sum]
        exact Finset.sum_congr rfl fun d _ => (hmon_eq d).1
      · conv_lhs => rw [f.as_sum]
        conv_rhs => rw [f.as_sum]
        rw [pderivZbar_sum, map_sum σ, map_sum σ, pderivZbar_sum]
        exact Finset.sum_congr rfl fun d _ => (hmon_eq d).2
    · have hcomp : σ.comp evalZeroZ = evalZeroZ.comp σ := by
        apply MvPolynomial.algHom_ext
        intro s
        dsimp only [σ, evalZeroZ]
        rcases s with (j | l) | (j | l) <;>
          simp [Poly.zParam, Poly.zbarParam, Poly.theta, Poly.thetabar, Poly.z, Poly.zbar]
      exact AlgHom.congr_fun hcomp f
  -- Step 4: Parts (c) and (f) — joint holomorphy and preservation of α = β = 0 vanishing.
  have step4 :
      (f.IsHolomorphicInZ → (σ f).IsHolomorphic) ∧
      ((∀ γ δ : Fin N → ℕ, Poly.zcoeffParam f 0 0 γ δ = 0) →
        ∀ γ δ : Fin N → ℕ, Poly.zcoeffParam (σ f) 0 0 γ δ = 0) := by
    refine ⟨?_, ?_⟩
    · intro hhol
      rw [Poly.isHolomorphic_param_iff]
      intro α β κ δ' hc
      obtain ⟨hδ', γ, δ, _, hfc⟩ := step1.2 f α β κ δ' hc
      exact ⟨hhol α β γ δ hfc, hδ'⟩
    · intro hf0 κ δ'
      by_contra hc
      obtain ⟨_, γ, δ, _, hfc⟩ := step1.2 f 0 0 κ δ' hc
      exact hfc (hf0 γ δ)
  -- Step 5: Part (d) — preservation of ℋ(t; Λ*).
  have step5 : f ∈ Ls.hclass N t → σ f ∈ Ls.hclass N t := by
    intro hf
    rw [ParamWeight.hclass, mem_HclassParam_iff] at hf ⊢
    intro α β κ δ' hc
    obtain ⟨rfl, γ, δ, rfl, hfc⟩ := step1.2 f α β κ δ' hc
    have hwt : wtParam Ls.recip Ls.eps α β (γ + δ) 0 = wtParam Ls.recip Ls.eps α β γ δ := by
      simp only [wtParam_eq, Pi.add_apply, Pi.zero_apply, Nat.cast_add, Nat.cast_zero, add_zero]
    rw [hwt]
    exact hf α β γ δ hfc
  -- Step 6: Part (e) — preservation of slice ℋ(t; Λ') for every θ ∈ ℂᴺ.
  have step6 : ∀ Λ' : CnWeight n,
      (∀ θ : Cn N, Poly.slice f θ ∈ Hclass Λ'.recip t) →
      ∀ θ : Cn N, Poly.slice (σ f) θ ∈ Hclass Λ'.recip t := by
    intro Λ' hslice θ
    have hf_van : ∀ α β γ δ, Λ'.monomWt α β ≠ t → Poly.zcoeffParam f α β γ δ = 0 :=
      ((monomialCalculus Ls f f t t).2.2.2.2.2.2.1 Λ').1 hslice
    rw [mem_Hclass_iff]
    intro α β hc
    obtain ⟨κ, δ', hσc⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
    obtain ⟨_, γ, δ, _, hfc⟩ := step1.2 f α β κ δ' hσc
    by_contra hne
    exact hfc (hf_van α β γ δ hne)
  exact ⟨step2, step3, step4.1, step5, step6, step4.2⟩

end Catlin.C84.W2
