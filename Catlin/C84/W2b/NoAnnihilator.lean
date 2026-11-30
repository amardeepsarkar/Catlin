import Mathlib
import Catlin.C84.W2a.Conventions
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2b.NF
import Catlin.C84.W2b.Reduction
import Catlin.C84.W2b.Flow
import Catlin.C84.W2b.Contradiction

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem isHomog_aeval_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ₁ : ι → ℝ} {μ₂ : κ → ℝ} {t : ℝ}
    (f : ι ⊕ ι → Poly κ)
    (hf : ∀ s : ι ⊕ ι, (f s).IsHomog μ₂ (Sum.elim μ₁ μ₁ s))
    {p : Poly ι} (hp : p.IsHomog μ₁ t) :
    (MvPolynomial.aeval f p).IsHomog μ₂ t := by
  classical
  let w₁ : ι ⊕ ι → ℝ := Sum.elim μ₁ μ₁
  let w₂ : κ ⊕ κ → ℝ := Sum.elim μ₂ μ₂
  have hprod : ∀ (a : Finset (ι ⊕ ι)) (e : ι ⊕ ι → ℕ),
      MvPolynomial.IsWeightedHomogeneous w₂ (∏ s ∈ a, f s ^ e s) (∑ s ∈ a, e s • w₁ s) := by
    intro a e
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isWeightedHomogeneous_one ℂ w₂
    | insert s a hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      have hpow : MvPolynomial.IsWeightedHomogeneous w₂ (f s ^ e s) (e s • w₁ s) := by
        simpa using (hf s).pow (e s)
      exact hpow.mul ih
  have hsum : ∀ a : Finset ((ι ⊕ ι) →₀ ℕ),
      (∀ d ∈ a, Finsupp.weight w₁ d = t) →
      MvPolynomial.IsWeightedHomogeneous w₂
        (∑ d ∈ a, MvPolynomial.aeval f (MvPolynomial.monomial d (p.coeff d))) t := by
    intro a ha
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ w₂ t
    | insert d a hd ih =>
      rw [Finset.sum_insert hd]
      refine MvPolynomial.IsWeightedHomogeneous.add ?_
        (ih fun d' hd' => ha d' (Finset.mem_insert_of_mem hd'))
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      have hwt : ∑ s ∈ d.support, d s • w₁ s = t := by
        rw [← ha d (Finset.mem_insert_self d a)]
        rfl
      have hc : MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.C (p.coeff d)) 0 :=
        MvPolynomial.isWeightedHomogeneous_C w₂ (p.coeff d)
      have hm := hc.mul (hprod d.support d)
      rwa [zero_add, hwt] at hm
  change MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.aeval f p) t
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact hsum p.support fun d hd => hp (MvPolynomial.mem_support_iff.mp hd)

private theorem dz_comp_clm_aux {a b : ℕ} (T : Cn a →L[ℂ] Cn b) {f : Cn b → ℂ}
    (hf : Differentiable ℝ f) (i : Fin a) (j : Fin b) (hTe : T (Cn.e i) = Cn.e j)
    (u : Cn a) :
    dz i (f ∘ T) u = dz j f (T u) := by
  have hfd : fderiv ℝ (f ∘ T) u = (fderiv ℝ f (T u)).comp (T.restrictScalars ℝ) :=
    ((hf (T u)).hasFDerivAt.comp u (T.restrictScalars ℝ).hasFDerivAt).fderiv
  have hI : T (Complex.I • Cn.e i) = Complex.I • Cn.e j := by
    rw [map_smul, hTe]
  simp only [dz, dzDir, hfd, ContinuousLinearMap.comp_apply]
  change (1 / 2 : ℂ) * (fderiv ℝ f (T u) (T (Cn.e i)) -
      Complex.I * fderiv ℝ f (T u) (T (Complex.I • Cn.e i))) =
    (1 / 2 : ℂ) * (fderiv ℝ f (T u) (Cn.e j) -
      Complex.I * fderiv ℝ f (T u) (Complex.I • Cn.e j))
  rw [hTe, hI]

private theorem dz_comp_clm_zero_aux {a b : ℕ} (T : Cn a →L[ℂ] Cn b) {f : Cn b → ℂ}
    (hf : Differentiable ℝ f) (i : Fin a) (hTe : T (Cn.e i) = 0)
    (u : Cn a) :
    dz i (f ∘ T) u = 0 := by
  have hfd : fderiv ℝ (f ∘ T) u = (fderiv ℝ f (T u)).comp (T.restrictScalars ℝ) :=
    ((hf (T u)).hasFDerivAt.comp u (T.restrictScalars ℝ).hasFDerivAt).fderiv
  have hI : T (Complex.I • Cn.e i) = 0 := by
    rw [map_smul, hTe, smul_zero]
  simp only [dz, dzDir, hfd, ContinuousLinearMap.comp_apply]
  change (1 / 2 : ℂ) * (fderiv ℝ f (T u) (T (Cn.e i)) -
      Complex.I * fderiv ℝ f (T u) (T (Complex.I • Cn.e i))) = 0
  rw [hTe, hI, map_zero, mul_zero, sub_zero, mul_zero]

/-- [c84:aux:W2-no-annihilator] If `s ∈ ℋ(1; Λ')` is a real polynomial depending only on
`(u_1, …, u_v)` (`1 ≤ v ≤ n - 1`) with `s(0) = 0`, `ds(0) ≠ 0`, and `NF(s; λ_1, …, λ_v)`, then any
holomorphic polynomials `h_i ∈ ℋ(1/λ_i - 1/λ'; Λ')` (`1 ≤ i ≤ v`) satisfying
`∑_{i=1}^v (∂_{u_i} s) h_i ≡ 0` vanish identically. -/
theorem noAnnihilator {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v < n)
    {Λ₀ : Weight n} (hfin : Λ₀.IsFinite)
    {lam' : ℝ} (hlam' : Λ₀.toRealTuple ⟨v - 1, by omega⟩ ≤ lam')
    (Λ' : CnWeight n)
    (hΛ' : ∀ j : Fin n, Λ' j = if j.val < v then Λ₀.toRealTuple j else lam')
    {s : Cn n → ℝ} {P : Poly (Fin n)}
    (hP : P ∈ Hclass Λ'.recip 1)
    (hs_eq : cplx s = Poly.toFn P)
    (hs_dep : DependsOnZ {j : Fin n | j.val < v} P)
    (hs0 : s 0 = 0)
    (hds : fderiv ℝ s 0 ≠ 0)
    (hNF : NF s (Λ₀.prefixTuple v))
    {h : Fin v → Poly (Fin n)}
    (hh_hol : ∀ i : Fin v, (h i).IsHolomorphic)
    (hh_hom : ∀ i : Fin v,
      h i ∈ Hclass Λ'.recip (Λ₀.recip ⟨i.val, lt_trans i.isLt hvn⟩ - (lam')⁻¹))
    (hpde : ∀ u : Cn n,
      ∑ i : Fin v, dz ⟨i.val, lt_trans i.isLt hvn⟩ (cplx s) u * Poly.toFn (h i) u = 0) :
    ∀ i : Fin v, h i = 0 := by
  by_contra hh_all
  let Λ : CnWeight n := CnWeight.ofWeight hfin
  -- Step 1: Apply `reduction` to obtain `q, π, μq, g` and `ς = s_q ∘ P_π` with `(I)` or `(II)`.
  have step1 : ∃ (q : ℕ) (hq1 : 1 ≤ q) (hqv : q ≤ v)
      (π : Equiv.Perm (Fin q))
      (μq : CnWeight q)
      (g : Fin q → Poly (Fin q)),
      (∀ i : Fin q, Λ ⟨(π i).val, by omega⟩ = Λ ⟨i.val, by omega⟩) ∧
      (π = Equiv.refl (Fin q) ∨ ∃ a b : Fin q, π = Equiv.swap a b) ∧
      (∀ i : Fin q, μq i = Λ ⟨i.val, by omega⟩) ∧
      (∀ i : Fin q, (g i).IsHolomorphic) ∧
      g ⟨q - 1, by omega⟩ = 1 ∧
      (∀ i : Fin q, g i ∈ Hclass μq.recip (μq.recip i - μq.recip ⟨q - 1, by omega⟩)) ∧
      (let P_pi : Cn q → Cn q := fun u => Cn.mk fun i => u (π i)
       let s_q : Cn q → ℂ := fun u =>
         Poly.toFn P (Cn.mk fun j : Fin n => if hj : j.val < q then u ⟨j.val, hj⟩ else 0)
       let ς : Cn q → ℂ := s_q ∘ P_pi
       (∃ Q : Poly (Fin q), Poly.toFn Q = ς) ∧
       (∀ u : Cn q, ∑ i : Fin q, dz i ς u * Poly.toFn (g i) u = 0)) ∧
      ((∀ μ : Fin n, q ≤ μ.val → Λ ⟨q - 1, by omega⟩ < Λ' μ) ∨
        (q = v ∧ Λ ⟨v - 1, by omega⟩ = lam')) := by
    have hh_nz : ∃ i : Fin v, h i ≠ 0 := not_forall.mp hh_all
    have hΛ_rec : Λ.recip = Λ₀.recip := CnWeight.recip_ofWeight hfin
    have hh_hom' : ∀ i : Fin v,
        h i ∈ Hclass Λ'.recip (Λ.recip ⟨i.val, lt_trans i.isLt hvn⟩ - (lam')⁻¹) := by
      intro i
      rw [hΛ_rec]
      exact hh_hom i
    have hpdeP : ∀ u : Cn n,
        ∑ i : Fin v, dz ⟨i.val, lt_trans i.isLt hvn⟩ (Poly.toFn P) u * Poly.toFn (h i) u = 0 := by
      intro u
      rw [← hs_eq]
      exact hpde u
    exact reduction hv1 hvn Λ hlam' Λ' hΛ' P hs_dep h hh_hol hh_hom' hh_nz hpdeP
  obtain ⟨q, hq1, hqv, π, μq, g, hπ_wt, _, hμq, hg_hol, hg_last, hg_hom,
    ⟨⟨Q_ς, hQ_ς⟩, hς_pde⟩, hI_or_II⟩ := step1
  let P_pi : Cn q → Cn q := fun u => Cn.mk fun i => u (π i)
  let ς_real : Cn q → ℝ := fun u =>
    s (Cn.mk fun j : Fin n => if hj : j.val < q then (P_pi u) ⟨j.val, hj⟩ else 0)
  -- Step 2: Apply `flow` with `M = q` and `μ = μq` to eliminate `v_q, v̄_q`.
  have step2 : ∃ Φ ∈ μq.kmaps,
      (∀ k : Fin q, ∃ τ : Poly (Fin q),
        DependsOnZFrom (k.val + 1) τ ∧ ∀ v : Cn q, Φ v k = v k + Poly.toFn τ v) ∧
      (∀ v : Cn q, Φ v ⟨q - 1, by omega⟩ = v ⟨q - 1, by omega⟩) ∧
      ∃ Q_flow : Poly (Fin q),
        cplx (ς_real ∘ Φ) = Poly.toFn Q_flow ∧
        ∀ α β : Fin q → ℕ, Poly.zcoeff Q_flow α β ≠ 0 →
          α ⟨q - 1, by omega⟩ = 0 ∧ β ⟨q - 1, by omega⟩ = 0 := by
    have hς_eq : cplx ς_real = Poly.toFn Q_ς := by
      funext u
      rw [cplx_apply]
      change cplx s (Cn.mk fun j : Fin n => if hj : j.val < q then (P_pi u) ⟨j.val, hj⟩ else 0) = _
      rw [hs_eq]
      exact (congrFun hQ_ς u).symm
    have hς_pde' : ∀ u : Cn q, ∑ i : Fin q, dz i (cplx ς_real) u * Poly.toFn (g i) u = 0 := by
      intro u
      have heq : cplx ς_real =
          ((fun v : Cn q => Poly.toFn P (Cn.mk fun j : Fin n => if hj : j.val < q then v ⟨j.val, hj⟩ else 0)) ∘ P_pi) := by
        rw [hς_eq, hQ_ς]
      rw [heq]
      exact hς_pde u
    exact flow hq1 μq (fun i _ => ⟨hg_hol i, hg_hom i⟩) hg_last hς_eq hς_pde'
  obtain ⟨Φ, hΦ_kmaps, _, _, Q_flow, hQ_flow_eq, hQ_flow_no_q⟩ := step2
  let hqn : q ≤ n := le_of_lt (lt_of_le_of_lt hqv hvn)
  let projQ : Cn n → Cn q := fun v => Cn.mk fun j : Fin q => v ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩
  let Ψ : Cn n → Cn n := fun v =>
    Cn.mk fun i : Fin n => if hi : i.val < q then Φ (projQ v) (π ⟨i.val, hi⟩) else v i
  -- Step 3: `Ψ ∈ Λ'.kmaps`.
  have step3 : Ψ ∈ Λ'.kmaps := by
    let liftPolyQ : Poly (Fin q) →ₐ[ℂ] Poly (Fin n) :=
      MvPolynomial.aeval
        (Sum.elim
          (fun j : Fin q => (Poly.z ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩ : Poly (Fin n)))
          (fun j : Fin q => (Poly.zbar ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩ : Poly (Fin n))))
    have htoFn_lift : ∀ (p : Poly (Fin q)) (v : Cn n),
        Poly.toFn (liftPolyQ p) v = Poly.toFn p (projQ v) := by
      intro p v
      induction p using MvPolynomial.induction_on with
      | C c => simp [liftPolyQ]
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Poly.toFn_add, hp₁, hp₂]
      | mul_X p₁ s hp₁ =>
        simp only [map_mul, Poly.toFn_mul, hp₁]
        congr 1
        cases s with
        | inl j =>
          dsimp only [liftPolyQ]
          rw [MvPolynomial.aeval_X, Sum.elim_inl, Poly.toFn_z]
          change v ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩ = Poly.toFn (Poly.z j) (projQ v)
          rw [Poly.toFn_z]
        | inr j =>
          dsimp only [liftPolyQ]
          rw [MvPolynomial.aeval_X, Sum.elim_inr, Poly.toFn_zbar]
          change (starRingEnd ℂ) (v ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩) = Poly.toFn (Poly.zbar j) (projQ v)
          rw [Poly.toFn_zbar]
    have hhol_lift : ∀ {p : Poly (Fin q)}, p.IsHolomorphic → (liftPolyQ p).IsHolomorphic := by
      intro p hp
      have hpeq := (Poly.isHolomorphic_iff_ofMvPoly_toMvPoly p).mp hp
      rw [← hpeq]
      let gl : MvPolynomial (Fin q) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
        MvPolynomial.aeval (fun j : Fin q => MvPolynomial.X ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩)
      have heq : liftPolyQ.comp Poly.ofMvPoly = Poly.ofMvPoly.comp gl := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [liftPolyQ, Poly.ofMvPoly_X, Poly.z, gl]
      have hcomp := congrArg (fun f : MvPolynomial (Fin q) ℂ →ₐ[ℂ] Poly (Fin n) => f (Poly.toMvPoly p)) heq
      change liftPolyQ (Poly.ofMvPoly (Poly.toMvPoly p)) = Poly.ofMvPoly (gl (Poly.toMvPoly p)) at hcomp
      rw [hcomp]
      exact Poly.isHolomorphic_ofMvPoly (gl (Poly.toMvPoly p))
    have hHclass_lift : ∀ {t : ℝ} {p : Poly (Fin q)},
        p ∈ Hclass μq.recip t → liftPolyQ p ∈ Hclass Λ'.recip t := by
      intro t p hp
      refine isHomog_aeval_aux _ (fun s => ?_) hp
      cases s with
      | inl j =>
        have hjv : j.val < v := lt_of_lt_of_le j.isLt hqv
        have hrec : μq.recip j = Λ'.recip ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩ := by
          simp only [CnWeight.recip_apply, hμq j, hΛ']
          split_ifs
          rfl
        simp only [Sum.elim_inl, hrec]
        exact Poly.isHomog_z Λ'.recip ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩
      | inr j =>
        have hjv : j.val < v := lt_of_lt_of_le j.isLt hqv
        have hrec : μq.recip j = Λ'.recip ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩ := by
          simp only [CnWeight.recip_apply, hμq j, hΛ']
          split_ifs
          rfl
        simp only [Sum.elim_inr, hrec]
        exact Poly.isHomog_zbar Λ'.recip ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k.val < q
      · let k' : Fin q := ⟨k.val, hk⟩
        obtain ⟨p, hp_hom, hp_hol, hp_fn⟩ := hΦ_kmaps.1 (π k')
        have hrec_eq : μq.recip (π k') = Λ'.recip k := by
          have hkv : k.val < v := lt_of_lt_of_le hk hqv
          simp only [CnWeight.recip_apply, hμq (π k'), hπ_wt k', hΛ']
          split_ifs
          rfl
        refine ⟨liftPolyQ p, hrec_eq ▸ hHclass_lift hp_hom, hhol_lift hp_hol, ?_⟩
        funext v
        rw [htoFn_lift, ← hp_fn]
        simp only [Ψ, hk, ↓reduceDIte, k']
      · refine ⟨Poly.z k, Poly.isHomog_z Λ'.recip k, ?_, ?_⟩
        · rw [← Poly.ofMvPoly_X]
          exact Poly.isHolomorphic_ofMvPoly (MvPolynomial.X k)
        · funext v
          simp only [Ψ, hk, ↓reduceDIte, Poly.toFn_z]
    · let projQCLM : Cn n →L[ℂ] Cn q :=
        (EuclideanSpace.equiv (Fin q) ℂ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun j : Fin q =>
            EuclideanSpace.proj ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩)
      have hprojQCLM_apply : ∀ u : Cn n, projQCLM u = projQ u := by
        intro u
        apply Cn.ext
        intro j
        simp [projQCLM, projQ]
      have hprojQCLM_e_lt : ∀ {j : Fin n} (hj : j.val < q), projQCLM (Cn.e j) = Cn.e ⟨j.val, hj⟩ := by
        intro j hj
        apply Cn.ext
        intro i
        rw [hprojQCLM_apply]
        simp [projQ, Fin.ext_iff]
      have hprojQCLM_e_ge : ∀ {j : Fin n}, ¬ j.val < q → projQCLM (Cn.e j) = 0 := by
        intro j hj
        apply Cn.ext
        intro i
        rw [hprojQCLM_apply]
        simp only [projQ, Cn.e_apply, PiLp.zero_apply]
        split_ifs with h
        · exact False.elim (hj (h ▸ i.isLt))
        · rfl
      have hM_eq : ∀ k j : Fin n,
          holJacMatrix Ψ 0 k j =
            if hk : k.val < q then
              if hj : j.val < q then holJacMatrix Φ 0 (π ⟨k.val, hk⟩) ⟨j.val, hj⟩ else 0
            else if k = j then 1 else 0 := by
        intro k j
        rw [holJacMatrix_apply]
        by_cases hk : k.val < q
        · simp only [hk, ↓reduceDIte]
          let f : Cn q → ℂ := fun u => Φ u (π ⟨k.val, hk⟩)
          have hf_diff : Differentiable ℝ f := by
            obtain ⟨p, _, _, hp_fn⟩ := hΦ_kmaps.1 (π ⟨k.val, hk⟩)
            change Differentiable ℝ (fun u => Φ u (π ⟨k.val, hk⟩))
            rw [hp_fn]
            exact Poly.differentiable_toFn p
          have hcomp : (fun z : Cn n => Ψ z k) = f ∘ projQCLM := by
            funext z
            simp only [Ψ, hk, ↓reduceDIte, Function.comp_apply, hprojQCLM_apply, f]
          rw [hcomp]
          by_cases hj : j.val < q
          · simp only [hj, ↓reduceDIte]
            rw [dz_comp_clm_aux projQCLM hf_diff j ⟨j.val, hj⟩ (hprojQCLM_e_lt hj) 0,
              map_zero, holJacMatrix_apply]
          · simp only [hj, ↓reduceDIte]
            exact dz_comp_clm_zero_aux projQCLM hf_diff j (hprojQCLM_e_ge hj) 0
        · simp only [hk, ↓reduceDIte]
          have hcoord : (fun z : Cn n => Ψ z k) = fun z => z k := by
            funext z
            simp only [Ψ, hk, ↓reduceDIte]
          rw [hcoord, dz_coord]
      obtain ⟨B_unit, hB_eq⟩ := Kmaps.isUnit_holJacMatrix hΦ_kmaps
      let B : Matrix (Fin q) (Fin q) ℂ := ↑B_unit⁻¹
      have hJB : holJacMatrix Φ 0 * B = 1 := by
        rw [← hB_eq]
        exact Units.mul_inv B_unit
      let N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j =>
        if hk : k.val < q then
          if hj : j.val < q then B ⟨k.val, hk⟩ (π ⟨j.val, hj⟩) else 0
        else if k = j then 1 else 0
      have hMN : holJacMatrix Ψ 0 * N = 1 := by
        ext k j
        rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases hk : k.val < q
        · by_cases hj : j.val < q
          · let emb : Fin q ↪ Fin n := ⟨Fin.castLE hqn, Fin.castLE_injective hqn⟩
            have hsum_emb :
                (∑ l : Fin n, holJacMatrix Ψ 0 k l * N l j) =
                  ∑ l ∈ Finset.univ.map emb, holJacMatrix Ψ 0 k l * N l j := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl_not => ?_
              have hl_ge : ¬ l.val < q := by
                intro hl
                exact hl_not (Finset.mem_map.mpr ⟨⟨l.val, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              rw [hM_eq k l]
              simp [hk, hl_ge]
            rw [hsum_emb, Finset.sum_map]
            have hsum_q :
                (∑ l' : Fin q, holJacMatrix Ψ 0 k (emb l') * N (emb l') j) =
                  (holJacMatrix Φ 0 * B) (π ⟨k.val, hk⟩) (π ⟨j.val, hj⟩) := by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun l' _ => ?_
              rw [hM_eq k (emb l')]
              simp [hk, hj, l'.isLt, emb, N]
            rw [hsum_q, hJB, Matrix.one_apply]
            split_ifs with hπeq hkj hkj
            · rfl
            · exfalso
              apply hkj
              exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) (π.injective hπeq))
            · exfalso
              apply hπeq
              exact congrArg π (Fin.ext (congrArg (Fin.val : Fin n → ℕ) hkj))
            · rfl
          · have hne : k ≠ j := fun h => hj (h ▸ hk)
            simp only [hne, ↓reduceIte]
            refine Finset.sum_eq_zero fun l _ => ?_
            by_cases hl : l.val < q
            · have hN0 : N l j = 0 := by simp [N, hl, hj]
              rw [hN0, mul_zero]
            · rw [hM_eq k l]
              simp [hk, hl]
        · have hrow : ∀ l : Fin n, holJacMatrix Ψ 0 k l * N l j = if k = l then N k j else 0 := by
            intro l
            rw [hM_eq k l]
            simp only [hk, ↓reduceDIte]
            split_ifs with hkl
            · subst hkl; simp
            · simp
          simp_rw [hrow]
          rw [Finset.sum_ite_eq Finset.univ k (fun _ => N k j)]
          simp [Finset.mem_univ, N, hk]
      have hNM : N * holJacMatrix Ψ 0 = 1 := by
        rwa [Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))] at hMN
      exact ⟨⟨holJacMatrix Ψ 0, N, hMN, hNM⟩, rfl⟩
  let q₀ : Fin n := ⟨q - 1, by omega⟩
  have hq₀_lt_v : q₀.val < v := by change q - 1 < v; omega
  -- Step 4: `σ := s ∘ Ψ` has polynomial `Q` whose monomials containing `q₀` also contain some `μ > q₀`.
  have step4 : ∃ Q : Poly (Fin n),
      cplx (s ∘ Ψ) = Poly.toFn Q ∧
      ∀ α β : Fin n → ℕ, Poly.zcoeff Q α β ≠ 0 → 1 ≤ α q₀ + β q₀ →
        ∃ μ : Fin n, q₀ < μ ∧ 1 ≤ α μ + β μ := by
    choose F _ _ hF_fn using step3.1
    let substCnFn : (Fin n → Poly (Fin n)) → Poly (Fin n) →ₐ[ℂ] Poly (Fin n) :=
      fun G => MvPolynomial.aeval (Sum.elim G (fun i => Poly.conjPoly (G i)))
    have htoFn_substCn : ∀ (G : Fin n → Poly (Fin n)) (p : Poly (Fin n)) (w : Cn n),
        Poly.toFn (substCnFn G p) w = Poly.toFn p (Cn.mk fun i => Poly.toFn (G i) w) := by
      intro G p w
      let u : Cn n := Cn.mk fun i => Poly.toFn (G i) w
      change Poly.toFn (substCnFn G p) w = Poly.toFn p u
      induction p using MvPolynomial.induction_on with
      | C c => simp [substCnFn]
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Poly.toFn_add, hp₁, hp₂]
      | mul_X p₁ s hp₁ =>
        simp only [map_mul, Poly.toFn_mul, hp₁]
        congr 1
        dsimp only [substCnFn]
        rw [MvPolynomial.aeval_X]
        cases s with
        | inl i => simp only [Sum.elim_inl]; exact (Poly.toFn_z i u).symm
        | inr i => simp only [Sum.elim_inr, Poly.toFn_conjPoly]; exact (Poly.toFn_zbar i u).symm
    let Q : Poly (Fin n) := substCnFn F P
    have hQ_eq : cplx (s ∘ Ψ) = Poly.toFn Q := by
      funext w
      have hΨw : (Cn.mk fun i => Poly.toFn (F i) w) = Ψ w := by
        apply Cn.ext
        intro i
        exact (congrFun (hF_fn i) w).symm
      rw [htoFn_substCn F P w, hΨw, ← hs_eq]
      rfl
    let projPolyQ : Poly (Fin n) →ₐ[ℂ] Poly (Fin q) :=
      MvPolynomial.aeval
        (Sum.elim
          (fun j : Fin n => if hj : j.val < q then (Poly.z ⟨j.val, hj⟩ : Poly (Fin q)) else 0)
          (fun j : Fin n => if hj : j.val < q then (Poly.zbar ⟨j.val, hj⟩ : Poly (Fin q)) else 0))
    let embedQ : Cn q → Cn n := fun u =>
      Cn.mk fun j : Fin n => if hj : j.val < q then u ⟨j.val, hj⟩ else 0
    have htoFn_proj : ∀ (p : Poly (Fin n)) (u : Cn q),
        Poly.toFn (projPolyQ p) u = Poly.toFn p (embedQ u) := by
      intro p u
      induction p using MvPolynomial.induction_on with
      | C c => simp [projPolyQ]
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Poly.toFn_add, hp₁, hp₂]
      | mul_X p₁ s hp₁ =>
        simp only [map_mul, Poly.toFn_mul, hp₁]
        congr 1
        cases s with
        | inl j =>
          by_cases hj : j.val < q <;>
            simp [projPolyQ, Poly.toFn, Poly.zeval, Poly.z, embedQ, hj]
        | inr j =>
          by_cases hj : j.val < q <;>
            simp [projPolyQ, Poly.toFn, Poly.zeval, Poly.zbar, embedQ, hj]
    have hproj_eq : projPolyQ Q = Q_flow := by
      apply Poly.toFn_injective
      funext u
      rw [htoFn_proj Q u, ← hQ_eq, ← hQ_flow_eq]
      have hproj_embed : projQ (embedQ u) = u := by
        apply Cn.ext
        intro i
        simp [projQ, embedQ, i.isLt]
      have hΨ_embed : Ψ (embedQ u) =
          Cn.mk fun j : Fin n => if hj : j.val < q then (P_pi (Φ u)) ⟨j.val, hj⟩ else 0 := by
        apply Cn.ext
        intro j
        by_cases hj : j.val < q
        · simp [Ψ, hj, hproj_embed, P_pi]
        · simp [Ψ, embedQ, hj]
      change cplx s (Ψ (embedQ u)) = cplx ς_real (Φ u)
      rw [hΨ_embed]
    have hproj_monomial : ∀ (d : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ),
        projPolyQ (MvPolynomial.monomial d c) =
          if ∀ j : Fin n, ¬ j.val < q → d (Sum.inl j) = 0 ∧ d (Sum.inr j) = 0 then
            MvPolynomial.monomial
              (Poly.biIdx
                (fun i : Fin q => d (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))
                (fun i : Fin q => d (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))) c
          else 0 := by
      intro d c
      classical
      let f : Fin n ⊕ Fin n → Poly (Fin q) :=
        Sum.elim
          (fun j : Fin n => if hj : j.val < q then (Poly.z ⟨j.val, hj⟩ : Poly (Fin q)) else 0)
          (fun j : Fin n => if hj : j.val < q then (Poly.zbar ⟨j.val, hj⟩ : Poly (Fin q)) else 0)
      change MvPolynomial.aeval f (MvPolynomial.monomial d c) = _
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      split_ifs with hcond
      · let emb : Fin q ↪ Fin n := ⟨Fin.castLE hqn, Fin.castLE_injective hqn⟩
        let d' : (Fin q ⊕ Fin q) →₀ ℕ :=
          Poly.biIdx
            (fun i : Fin q => d (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))
            (fun i : Fin q => d (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))
        have hprod1 : d.prod (fun s e => f s ^ e) =
            (∏ j : Fin n, f (Sum.inl j) ^ d (Sum.inl j)) *
              (∏ j : Fin n, f (Sum.inr j) ^ d (Sum.inr j)) := by
          rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
        have hprod2 : d'.prod (fun s e => MvPolynomial.X s ^ e) =
            (∏ i : Fin q, (Poly.z i : Poly (Fin q)) ^ d (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩)) *
              (∏ i : Fin q, (Poly.zbar i : Poly (Fin q)) ^ d (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩)) := by
          rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
          rfl
        have hL : (∏ j : Fin n, f (Sum.inl j) ^ d (Sum.inl j)) =
            ∏ i : Fin q, (Poly.z i : Poly (Fin q)) ^ d (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩) := by
          have hsub : (∏ j : Fin n, f (Sum.inl j) ^ d (Sum.inl j)) =
              ∏ j ∈ Finset.univ.map emb, f (Sum.inl j) ^ d (Sum.inl j) := by
            symm
            refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj_not => ?_
            have hj_ge : ¬ j.val < q := fun hj =>
              hj_not (Finset.mem_map.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            rw [(hcond j hj_ge).1, pow_zero]
          rw [hsub, Finset.prod_map]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [f, emb, i.isLt]
          rfl
        have hR : (∏ j : Fin n, f (Sum.inr j) ^ d (Sum.inr j)) =
            ∏ i : Fin q, (Poly.zbar i : Poly (Fin q)) ^ d (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩) := by
          have hsub : (∏ j : Fin n, f (Sum.inr j) ^ d (Sum.inr j)) =
              ∏ j ∈ Finset.univ.map emb, f (Sum.inr j) ^ d (Sum.inr j) := by
            symm
            refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj_not => ?_
            have hj_ge : ¬ j.val < q := fun hj =>
              hj_not (Finset.mem_map.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            rw [(hcond j hj_ge).2, pow_zero]
          rw [hsub, Finset.prod_map]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [f, emb, i.isLt]
          rfl
        rw [hprod1, hL, hR, ← hprod2, ← MvPolynomial.monomial_eq]
      · push Not at hcond
        obtain ⟨j, hj, hne⟩ := hcond
        have hzero : ∃ s ∈ d.support, f s ^ d s = 0 := by
          by_cases h1 : d (Sum.inl j) ≠ 0
          · refine ⟨Sum.inl j, Finsupp.mem_support_iff.mpr h1, ?_⟩
            dsimp [f]
            simp [hj, zero_pow h1]
          · have h2 : d (Sum.inr j) ≠ 0 := hne (not_not.mp h1)
            refine ⟨Sum.inr j, Finsupp.mem_support_iff.mpr h2, ?_⟩
            dsimp [f]
            simp [hj, zero_pow h2]
        obtain ⟨s, hs, hfs⟩ := hzero
        rw [Finsupp.prod, Finset.prod_eq_zero hs hfs, mul_zero]
    have hzcoeff_proj : ∀ (α β : Fin n → ℕ),
        (∀ j : Fin n, ¬ j.val < q → α j = 0 ∧ β j = 0) →
        Poly.zcoeff (projPolyQ Q)
          (fun i : Fin q => α ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩)
          (fun i : Fin q => β ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩) = Poly.zcoeff Q α β := by
      intro α β hzero
      classical
      let α' : Fin q → ℕ := fun i => α ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩
      let β' : Fin q → ℕ := fun i => β ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩
      have hsum : projPolyQ Q =
          ∑ d ∈ Q.support,
            if ∀ j : Fin n, ¬ j.val < q → d (Sum.inl j) = 0 ∧ d (Sum.inr j) = 0 then
              MvPolynomial.monomial
                (Poly.biIdx
                  (fun i : Fin q => d (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))
                  (fun i : Fin q => d (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))) (Q.coeff d)
            else 0 := by
        conv_lhs => rw [Q.as_sum]
        rw [map_sum]
        exact Finset.sum_congr rfl fun d _ => hproj_monomial d (Q.coeff d)
      unfold Poly.zcoeff
      rw [hsum, MvPolynomial.coeff_sum]
      have hterm : ∀ d : (Fin n ⊕ Fin n) →₀ ℕ,
          (if ∀ j : Fin n, ¬ j.val < q → d (Sum.inl j) = 0 ∧ d (Sum.inr j) = 0 then
            MvPolynomial.monomial
              (Poly.biIdx
                (fun i : Fin q => d (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))
                (fun i : Fin q => d (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))) (Q.coeff d)
          else 0).coeff (Poly.biIdx α' β') =
            if d = Poly.biIdx α β then Q.coeff d else 0 := by
        intro d
        by_cases hcond : ∀ j : Fin n, ¬ j.val < q → d (Sum.inl j) = 0 ∧ d (Sum.inr j) = 0
        · rw [ite_eq_left hcond, MvPolynomial.coeff_monomial]
          let d' : (Fin q ⊕ Fin q) →₀ ℕ :=
            Poly.biIdx
              (fun i : Fin q => d (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))
              (fun i : Fin q => d (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩))
          have heqv : d' = Poly.biIdx α' β' ↔ d = Poly.biIdx α β := by
            constructor
            · intro hd'
              ext s
              cases s with
              | inl j =>
                by_cases hj : j.val < q
                · have h_in := congrArg (fun f : (Fin q ⊕ Fin q) →₀ ℕ => f (Sum.inl ⟨j.val, hj⟩)) hd'
                  simpa [d', Poly.biIdx_inl, α'] using h_in
                · rw [(hcond j hj).1, Poly.biIdx_inl, (hzero j hj).1]
              | inr j =>
                by_cases hj : j.val < q
                · have h_in := congrArg (fun f : (Fin q ⊕ Fin q) →₀ ℕ => f (Sum.inr ⟨j.val, hj⟩)) hd'
                  simpa [d', Poly.biIdx_inr, β'] using h_in
                · rw [(hcond j hj).2, Poly.biIdx_inr, (hzero j hj).2]
            · intro hd
              subst hd
              ext s
              cases s <;> rfl
          change (if d' = Poly.biIdx α' β' then Q.coeff d else 0) =
            if d = Poly.biIdx α β then Q.coeff d else 0
          simp only [heqv]
        · rw [ite_eq_right hcond]
          have h0coeff : (0 : Poly (Fin q)).coeff (Poly.biIdx α' β') = 0 := by simp
          rw [h0coeff]
          by_cases heq : d = Poly.biIdx α β
          · exfalso
            apply hcond
            intro j hj
            rw [heq]
            simpa [Poly.biIdx_inl, Poly.biIdx_inr] using hzero j hj
          · simp [heq]
      rw [Finset.sum_congr rfl fun d _ => hterm d]
      by_cases hmem : Poly.biIdx α β ∈ Q.support
      · rw [Finset.sum_eq_single (Poly.biIdx α β)]
        · simp
        · intro d _ hd; simp [hd]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hne : d ≠ Poly.biIdx α β := fun h => hmem (h ▸ hd)
        simp [hne]
    refine ⟨Q, hQ_eq, fun α β hc hq₀ => ?_⟩
    by_contra hno
    push Not at hno
    have hzero : ∀ j : Fin n, ¬ j.val < q → α j = 0 ∧ β j = 0 := by
      intro j hj
      have hj_gt : q₀ < j := by
        change q - 1 < j.val
        omega
      have hle0 := hno j hj_gt
      omega
    have hzc : Poly.zcoeff Q_flow
        (fun i : Fin q => α ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩)
        (fun i : Fin q => β ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩) ≠ 0 := by
      rw [← hproj_eq, hzcoeff_proj α β hzero]
      exact hc
    have h0 := hQ_flow_no_q _ _ hzc
    change α q₀ = 0 ∧ β q₀ = 0 at h0
    omega
  obtain ⟨Q, hQ_eq, hQ_mon⟩ := step4
  -- Step 5: Case (I) gives a contradiction via `W2.contradiction`.
  have step5 : (∀ μ : Fin n, q ≤ μ.val → Λ ⟨q - 1, by omega⟩ < Λ' μ) → False := by
    intro hI
    refine contradiction hv1 hvn hfin hlam' Λ' hΛ' hP hs_eq hs0 hds hNF q₀ hq₀_lt_v step3 hQ_eq ?_
    intro α β hc ⟨j, hj_ge, hj_pos⟩
    rcases eq_or_lt_of_le hj_ge with rfl | hj_gt
    · obtain ⟨μ, hqμ, hμ_pos⟩ := hQ_mon α β hc hj_pos
      have hμ_ge : q ≤ μ.val := by
        have : q₀.val < μ.val := hqμ
        change q - 1 < μ.val at this
        omega
      exact ⟨μ, hqμ, hI μ hμ_ge, hμ_pos⟩
    · have hj_ge_q : q ≤ j.val := by
        have : q₀.val < j.val := hj_gt
        change q - 1 < j.val at this
        omega
      exact ⟨j, hj_gt, hI j hj_ge_q, hj_pos⟩
  -- Step 6: Case (II) (`q = v`) makes `W2.contradiction`'s hypothesis vacuous.
  have step6 : (q = v ∧ Λ ⟨v - 1, by omega⟩ = lam') → False := by
    intro ⟨hqv_eq, _⟩
    refine contradiction hv1 hvn hfin hlam' Λ' hΛ' hP hs_eq hs0 hds hNF q₀ hq₀_lt_v step3 hQ_eq ?_
    intro α β hc ⟨j, hj_ge, hj_pos⟩
    exfalso
    have hindep : ∀ μ : Fin n, q₀ < μ → α μ = 0 ∧ β μ = 0 := by
      intro μ hqμ
      refine Poly.zcoeff_eq_zero_of_toFn_indep (fun z c => ?_) hc
      have hμ_ge_v : v ≤ μ.val := by
        have : q₀.val < μ.val := hqμ
        change q - 1 < μ.val at this
        omega
      rw [← hQ_eq]
      change cplx s (Ψ (z + c • Cn.e μ)) = cplx s (Ψ z)
      rw [hs_eq]
      rw [← hs_dep.toFn_projCoords (Ψ (z + c • Cn.e μ)), ← hs_dep.toFn_projCoords (Ψ z)]
      congr 1
      apply Cn.ext
      intro i
      by_cases hi : i.val < v
      · have hiq : i.val < q := hqv_eq.symm ▸ hi
        have hproj_eq : projQ (z + c • Cn.e μ) = projQ z := by
          apply Cn.ext
          intro k
          have hkne : (⟨k.val, lt_of_lt_of_le k.isLt hqn⟩ : Fin n) ≠ μ := by
            intro heq
            have hkv : k.val = μ.val := congrArg Fin.val heq
            omega
          simp [projQ, hkne]
        simp [projCoords, Ψ, hi, hiq, hproj_eq]
      · simp [projCoords, hi]
    rcases eq_or_lt_of_le hj_ge with rfl | hj_gt
    · obtain ⟨μ, hqμ, hμ_pos⟩ := hQ_mon α β hc hj_pos
      obtain ⟨hα0, hβ0⟩ := hindep μ hqμ
      omega
    · obtain ⟨hα0, hβ0⟩ := hindep j hj_gt
      omega
  exact hI_or_II.elim step5 step6

end Catlin.C84.W2
