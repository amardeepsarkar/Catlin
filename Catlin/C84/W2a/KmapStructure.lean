import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.MonomialCalculus
import Catlin.Cited.BlockTriangularDet

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

open Classical in
private noncomputable def filterPoly {n N : ℕ}
    (Q : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (p : Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  ∑ d ∈ p.support,
    if Q (fun i => d (Sum.inl (Sum.inl i))) (fun i => d (Sum.inr (Sum.inl i)))
         (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l))) then
      MvPolynomial.monomial d (p.coeff d)
    else 0

open Classical in
private theorem zcoeffParam_filterPoly {n N : ℕ}
    (Q : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (p : Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (filterPoly Q p) α β γ δ =
      if Q α β γ δ then Poly.zcoeffParam p α β γ δ else 0 := by
  unfold filterPoly Poly.zcoeffParam Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (if Q (fun i => d (Sum.inl (Sum.inl i))) (fun i => d (Sum.inr (Sum.inl i)))
            (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l))) then
        MvPolynomial.monomial d (p.coeff d)
      else 0).coeff d₀ =
        if d = d₀ then (if Q α β γ δ then p.coeff d₀ else 0) else 0 := by
    intro d
    by_cases hd : d = d₀
    · rw [hd]
      have hα : (fun i => d₀ (Sum.inl (Sum.inl i))) = α := funext fun _ => rfl
      have hβ : (fun i => d₀ (Sum.inr (Sum.inl i))) = β := funext fun _ => rfl
      have hγ : (fun l => d₀ (Sum.inl (Sum.inr l))) = γ := funext fun _ => rfl
      have hδ : (fun l => d₀ (Sum.inr (Sum.inr l))) = δ := funext fun _ => rfl
      rw [hα, hβ, hγ, hδ]
      by_cases hQ : Q α β γ δ <;> simp [hQ]
    · by_cases hQ : Q (fun i => d (Sum.inl (Sum.inl i))) (fun i => d (Sum.inr (Sum.inl i)))
          (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l)))
      · simp [hQ, hd, MvPolynomial.coeff_monomial]
      · simp [hQ, hd]
  rw [Finset.sum_congr rfl fun d _ => hterm d, Finset.sum_ite_eq']
  change (if d₀ ∈ p.support then (if Q α β γ δ then p.coeff d₀ else 0) else 0) =
    if Q α β γ δ then p.coeff d₀ else 0
  by_cases hmem : d₀ ∈ p.support
  · simp only [hmem, ↓reduceIte]
  · simp only [hmem, ↓reduceIte, MvPolynomial.notMem_support_iff.mp hmem]
    by_cases hQ : Q α β γ δ <;> simp only [hQ, ↓reduceIte]

open Classical in
private noncomputable def diagConstMatrix {n N : ℕ} (Ls : ParamWeight n)
    (c : Matrix (Fin n) (Fin n) (Poly (Fin n ⊕ Fin N))) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j => if Ls.lam j = Ls.lam k then Poly.toFnParam (c k j) (0, 0) else 0

private theorem zcoeffParam_add {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (p + q) α β γ δ =
      Poly.zcoeffParam p α β γ δ + Poly.zcoeffParam q α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (q : ι → Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (∑ m ∈ s, q m) α β γ δ = ∑ m ∈ s, Poly.zcoeffParam (q m) α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem sum_single_one {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, (Pi.single j 1 : Fin n → ℕ) i) = 1 := by
  simp [Pi.single_apply]

private theorem eq_single_of_sum_eq_one {n : ℕ} {α : Fin n → ℕ}
    (h : ∑ i : Fin n, α i = 1) : ∃ j : Fin n, α = Pi.single j 1 := by
  have hne : ∃ j ∈ (Finset.univ : Finset (Fin n)), α j ≠ 0 := by
    by_contra h0
    have hs : ∑ i : Fin n, α i = 0 :=
      Finset.sum_eq_zero fun j hj => Classical.not_not.mp fun hne' => h0 ⟨j, hj, hne'⟩
    omega
  obtain ⟨j, _, _⟩ := hne
  refine ⟨j, funext fun i => ?_⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) α (Finset.mem_univ j)
  rw [h] at hsplit
  by_cases hij : i = j
  · subst hij
    simp only [Pi.single_eq_same]
    omega
  · simp only [Pi.single_eq_of_ne hij]
    have hi_mem : i ∈ (Finset.univ : Finset (Fin n)).erase j :=
      Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hi_le : α i ≤ ∑ m ∈ Finset.univ.erase j, α m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem
    omega

private theorem single_one_eq_iff {n : ℕ} (j m : Fin n) :
    (Pi.single j 1 : Fin n → ℕ) = Pi.single m 1 ↔ j = m := by
  constructor
  · intro h
    by_contra hne
    have hj := congrFun h j
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hj
  · rintro rfl
    rfl

open Classical in
private theorem zcoeffParam_mul_zParam_of_dep_empty {n N : ℕ}
    {q : Poly (Fin n ⊕ Fin N)} (hq : DependsOnZParam ∅ q) (j : Fin n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (q * Poly.zParam j) α β γ δ =
      if α = Pi.single j 1 ∧ β = 0 then Poly.zcoeffParam q 0 0 γ δ else 0 := by
  unfold Poly.zcoeffParam Poly.zcoeff Poly.zParam Poly.z
  rw [MvPolynomial.coeff_mul_X']
  by_cases h1 : α = Pi.single j 1 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h1
    let d := Poly.biIdx (Sum.elim (Pi.single j 1) γ) (Sum.elim 0 δ)
    have hmem : Sum.inl (Sum.inl j) ∈ d.support := by
      rw [Finsupp.mem_support_iff]
      change (Pi.single j 1 : Fin n → ℕ) j ≠ 0
      simp
    have hsub : d - Finsupp.single (Sum.inl (Sum.inl j)) 1 =
        Poly.biIdx (Sum.elim 0 γ) (Sum.elim 0 δ) := by
      ext s
      rcases s with (i | l) | (i | l)
      · change (Pi.single j 1 : Fin n → ℕ) i -
          (Finsupp.single (Sum.inl (Sum.inl j)) 1) (Sum.inl (Sum.inl i)) = 0
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · simp [d, Poly.biIdx_inl]
      · simp [d, Poly.biIdx_inr]
      · simp [d, Poly.biIdx_inr]
    change (if Sum.inl (Sum.inl j) ∈ d.support then
        q.coeff (d - Finsupp.single (Sum.inl (Sum.inl j)) 1) else 0) = _
    simp [hmem, hsub]
  · simp only [eq_false h1, ↓reduceIte]
    let d := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
    change (if Sum.inl (Sum.inl j) ∈ d.support then
        q.coeff (d - Finsupp.single (Sum.inl (Sum.inl j)) 1) else 0) = 0
    by_cases hmem : Sum.inl (Sum.inl j) ∈ d.support
    · simp only [eq_true hmem, ↓reduceIte]
      have hαj : α j ≠ 0 := Finsupp.mem_support_iff.mp hmem
      let α' : Fin n → ℕ := α - Pi.single j 1
      have hsub : d - Finsupp.single (Sum.inl (Sum.inl j)) 1 =
          Poly.biIdx (Sum.elim α' γ) (Sum.elim β δ) := by
        ext s
        rcases s with (i | l) | (i | l)
        · change α i - (Finsupp.single (Sum.inl (Sum.inl j)) 1) (Sum.inl (Sum.inl i)) =
            α i - (Pi.single j 1 : Fin n → ℕ) i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        · simp [d, Poly.biIdx_inl]
        · simp [d, Poly.biIdx_inr]
        · simp [d, Poly.biIdx_inr]
      rw [hsub]
      change Poly.zcoeffParam q α' β γ δ = 0
      by_contra hc
      have h0 : α' = 0 ∧ β = 0 :=
        ⟨funext fun i => (hq α' β γ δ hc i (fun h => False.elim h)).1,
         funext fun i => (hq α' β γ δ hc i (fun h => False.elim h)).2⟩
      apply h1
      refine ⟨funext fun i => ?_, h0.2⟩
      have hi := congrFun h0.1 i
      change α i - (Pi.single j 1 : Fin n → ℕ) i = 0 at hi
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same] at hi ⊢
        omega
      · simp only [Pi.single_eq_of_ne hij] at hi ⊢
        omega
    · simp [hmem]

private theorem eq_C_of_dependsOnZ_empty {n : ℕ} {q : Poly (Fin n)} (hq : DependsOnZ ∅ q) :
    q = MvPolynomial.C (Poly.toFn q 0) := by
  classical
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_C]
  by_cases h0 : α = 0 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp only [and_self, ↓reduceIte]
    have hz : Poly.toFn q 0 = Poly.zeval q 0 := by
      change Poly.zeval q (fun j => (0 : Cn n) j) = Poly.zeval q 0
      have hzero : (fun j : Fin n => (0 : Cn n) j) = 0 := funext fun _ => by simp
      rw [hzero]
    rw [hz, Poly.zeval_zero_eq_zcoeff]
  · simp only [eq_false h0, ↓reduceIte]
    by_contra hc
    apply h0
    exact ⟨funext fun i => (hq α β hc i (fun h => False.elim h)).1,
      funext fun i => (hq α β hc i (fun h => False.elim h)).2⟩

private theorem dz_toFn_zero_eq_zcoeff {n : ℕ} (j : Fin n) (p : Poly (Fin n)) :
    dz j (Poly.toFn p) 0 = Poly.zcoeff p (Pi.single j 1) 0 := by
  rw [Poly.dz_toFn]
  have hz : Poly.toFn (Poly.pderivZ j p) 0 = Poly.zeval (Poly.pderivZ j p) 0 := by
    change Poly.zeval (Poly.pderivZ j p) (fun i => (0 : Cn n) i) = _
    have hzero : (fun i : Fin n => (0 : Cn n) i) = 0 := funext fun _ => by simp
    rw [hzero]
  rw [hz, Poly.zeval_zero_eq_zcoeff, Poly.zcoeff_pderivZ]
  simp

open Classical in
private theorem zcoeff_C_mul_z {n : ℕ} (a : ℂ) (m j : Fin n) :
    Poly.zcoeff (MvPolynomial.C a * Poly.z m : Poly (Fin n)) (Pi.single j 1) 0 =
      if m = j then a else 0 := by
  have hidx : Finsupp.single (Sum.inl m : Fin n ⊕ Fin n) 1 = Poly.biIdx (Pi.single m 1) 0 := by
    ext s
    rcases s with i | i
    · by_cases him : i = m
      · subst him; simp [Poly.biIdx_inl]
      · have hmi : m ≠ i := fun h => him h.symm
        simp only [Finsupp.single_apply, Sum.inl.injEq, eq_false hmi, ↓reduceIte,
          Poly.biIdx_inl, Pi.single_eq_of_ne him]
    · simp [Poly.biIdx_inr]
  have hz : (Poly.z m : Poly (Fin n)) = Poly.zmono (Pi.single m 1) 0 := by
    unfold Poly.z Poly.zmono
    have hX1 : (MvPolynomial.X (Sum.inl m) : Poly (Fin n)) ^ 1 =
        MvPolynomial.monomial (Finsupp.single (Sum.inl m) 1) (1 : ℂ) :=
      MvPolynomial.X_pow_eq_monomial
    rw [pow_one] at hX1
    rw [hX1, hidx]
  rw [hz]
  unfold Poly.zcoeff
  rw [MvPolynomial.coeff_C_mul]
  change a * Poly.zcoeff (Poly.zmono (Pi.single m 1) (0 : Fin n → ℕ)) (Pi.single j 1) 0 = _
  rw [Poly.zcoeff_zmono, single_one_eq_iff]
  by_cases hmj : m = j <;> simp [hmj]

private noncomputable def liftZPoly {n N : ℕ} (q : Poly (Fin n)) : Poly (Fin n ⊕ Fin N) :=
  MvPolynomial.rename
    (Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin N) (Sum.inl : Fin n → Fin n ⊕ Fin N)) q

private theorem toFnParam_liftZPoly {n N : ℕ} (q : Poly (Fin n)) (x : Cn n × Cn N) :
    Poly.toFnParam (liftZPoly q) x = Poly.toFn q x.1 := by
  simp only [liftZPoly, Poly.toFnParam, Poly.toFn, Poly.zeval, MvPolynomial.eval_rename]
  exact congrArg (fun g => MvPolynomial.eval g q) (funext fun s => by cases s <;> rfl)

private theorem zcoeffParam_liftZPoly_ne_zero {n N : ℕ} {q : Poly (Fin n)}
    {α β : Fin n → ℕ} {γ δ : Fin N → ℕ}
    (hc : Poly.zcoeffParam (liftZPoly q) α β γ δ ≠ 0) :
    γ = 0 ∧ δ = 0 ∧ Poly.zcoeff q α β ≠ 0 := by
  let f : Fin n ⊕ Fin n → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) :=
    Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin N) (Sum.inl : Fin n → Fin n ⊕ Fin N)
  have hf : Function.Injective f := Sum.inl_injective.sumMap Sum.inl_injective
  obtain ⟨u, hu_eq, hu_ne⟩ := MvPolynomial.coeff_rename_ne_zero f q
    (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) hc
  have hα : (fun i => u (Sum.inl i)) = α := funext fun i => by
    have hi := congrArg (fun d => d (f (Sum.inl i))) hu_eq
    rw [Finsupp.mapDomain_apply_of_injective hf] at hi
    exact hi
  have hβ : (fun i => u (Sum.inr i)) = β := funext fun i => by
    have hi := congrArg (fun d => d (f (Sum.inr i))) hu_eq
    rw [Finsupp.mapDomain_apply_of_injective hf] at hi
    exact hi
  have hγ : γ = 0 := funext fun l => by
    have hl := congrArg (fun d => d (Sum.inl (Sum.inr l))) hu_eq
    have hnr : Sum.inl (Sum.inr l) ∉ Set.range f := by
      rintro ⟨s, hs⟩
      cases s <;> simp [f] at hs
    rw [Finsupp.mapDomain_of_notMem_range u _ hnr] at hl
    exact hl.symm
  have hδ : δ = 0 := funext fun l => by
    have hl := congrArg (fun d => d (Sum.inr (Sum.inr l))) hu_eq
    have hnr : Sum.inr (Sum.inr l) ∉ Set.range f := by
      rintro ⟨s, hs⟩
      cases s <;> simp [f] at hs
    rw [Finsupp.mapDomain_of_notMem_range u _ hnr] at hl
    exact hl.symm
  refine ⟨hγ, hδ, ?_⟩
  unfold Poly.zcoeff
  rw [← hα, ← hβ, Poly.biIdx_surj]
  exact hu_ne

/-- [c84:aux:W2-Kstructure] Decomposition `Φ_k(w, θ) = ∑_j c^k_j(θ) w_j + R_k(w, θ)` of elements of
`𝒦(Λ*)`, block-triangularity and constant Jacobian determinant `det C_0`, `θ = 0` and
`θ`-independent bridges with `𝒦(Λ)`, and upper-set variable dependence. -/
theorem KmapStructure {n N : ℕ} (Ls : ParamWeight n) {Φ : Cn n × Cn N → Cn n}
    (hΦ : Φ ∈ Ls.kmaps N) :
    (∃ (P : Fin n → Poly (Fin n ⊕ Fin N))
        (c : Matrix (Fin n) (Fin n) (Poly (Fin n ⊕ Fin N)))
        (R : Fin n → Poly (Fin n ⊕ Fin N))
        (C₀ : Matrix (Fin n) (Fin n) ℂ),
      (∀ k : Fin n,
        P k ∈ Ls.hclass N (Ls.recip k) ∧
        (P k).IsHolomorphicInZ ∧
        (fun x => Φ x k) = Poly.toFnParam (P k) ∧
        P k = (∑ j : Fin n, c k j * Poly.zParam j) + R k ∧
        (R k).IsHolomorphicInZ ∧
        (∀ α β γ δ,
          Poly.zcoeffParam (R k) α β γ δ =
            if 2 ≤ (∑ i : Fin n, α i) + (∑ i : Fin n, β i) then
              Poly.zcoeffParam (P k) α β γ δ
            else 0)) ∧
      (∀ k j : Fin n,
        c k j ∈ Ls.hclass N (Ls.recip k - Ls.recip j) ∧
        DependsOnZParam ∅ (c k j) ∧
        (∀ θ : Cn N, holJacMatrix (paramSlice Φ θ) 0 k j = Poly.toFnParam (c k j) (0, θ)) ∧
        (Ls.lam j < Ls.lam k → c k j = 0) ∧
        (Ls.lam j = Ls.lam k → ∃ a : ℂ, c k j = MvPolynomial.C a) ∧
        (Ls.lam k < Ls.lam j → Poly.zcoeffParam (c k j) 0 0 0 0 = 0)) ∧
      (∀ k : Fin n,
        DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (R k) ∧
        DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (P k) ∧
        (∃ k' : Fin n,
          Ls.lam k' = Ls.lam k ∧
          (∀ j : Fin n, Ls.lam j = Ls.lam k → k' ≤ j) ∧
          DependsOnZParamFrom k'.val (P k))) ∧
      (∀ k j : Fin n,
        (Ls.lam j = Ls.lam k → c k j = MvPolynomial.C (C₀ k j)) ∧
        (Ls.lam j ≠ Ls.lam k → C₀ k j = 0)) ∧
      LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) C₀ ∧
      (∀ θ : Cn N, (holJacMatrix (paramSlice Φ θ) 0).det = C₀.det) ∧
      IsUnit C₀ ∧
      (∀ μ : ℝ, 0 ≤ μ → ∀ k : Fin n, μ < Ls.lam k →
        DependsOnZParam {j : Fin n | μ < Ls.lam j} (P k))) ∧
    paramSlice Φ 0 ∈ Ls.base.kmaps ∧
    (∀ Φ₀ ∈ Ls.base.kmaps, (fun x : Cn n × Cn N => Φ₀ x.1) ∈ Ls.kmaps N) := by
  let P : Fin n → Poly (Fin n ⊕ Fin N) := fun k => (hΦ.1 k).choose
  -- Step 1: Coordinate polynomials P_k ∈ ℋ(1/λ_k; Λ*) holomorphic in z satisfy
  -- wt_{Λ*}(α, 0, γ, δ) = 1/λ_k and α ≠ 0 on every occurring monomial (by (K1*), (K2*)).
  have step1 : ∀ k : Fin n,
      P k ∈ Ls.hclass N (Ls.recip k) ∧
      (P k).IsHolomorphicInZ ∧
      (fun x => Φ x k) = Poly.toFnParam (P k) ∧
      (∀ α β γ δ, Poly.zcoeffParam (P k) α β γ δ ≠ 0 →
        β = 0 ∧ α ≠ 0 ∧ Ls.wt α 0 γ δ = Ls.recip k) := by
    intro k
    obtain ⟨hPk_hom, hPk_hol, hPk_fn⟩ := (hΦ.1 k).choose_spec
    refine ⟨hPk_hom, hPk_hol, hPk_fn, fun α β γ δ hc => ?_⟩
    have hβ : β = 0 := hPk_hol α β γ δ hc
    subst hβ
    have hwt : Ls.wt α 0 γ δ = Ls.recip k :=
      (mem_HclassParam_iff Ls.recip Ls.eps (Ls.recip k) (P k)).mp hPk_hom α 0 γ δ hc
    refine ⟨rfl, ?_, hwt⟩
    rintro rfl
    let last : Fin n := ⟨n - 1, by have := k.isLt; omega⟩
    let t₀ : ℝ := Ls.recip last
    have ht₀_pos : 0 < t₀ := Ls.base.recip_pos last
    have hmc := monomialCalculus Ls (P k) 0 t₀ 0
    have hsliceA : ∀ θ : Cn N, paramSlice (Poly.toFnParam (P k)) θ ∈ Aclass Ls.recip t₀ := by
      intro θ
      rw [← Poly.toFn_slice]
      rw [(hmc.2.2.2.2.2.2.2.2.2 (Poly.slice (P k) θ)).2]
      intro α' β' hc'
      by_cases h0 : α' = 0 ∧ β' = 0
      · obtain ⟨rfl, rfl⟩ := h0
        exfalso
        apply hc'
        have hz1 : Poly.zcoeff (Poly.slice (P k) θ) 0 0 = Poly.toFn (Poly.slice (P k) θ) 0 := by
          rw [← Poly.zeval_zero_eq_zcoeff]
          change Poly.zeval (Poly.slice (P k) θ) 0 =
            Poly.zeval (Poly.slice (P k) θ) (fun i => (0 : Cn n) i)
          have hzero : (fun i : Fin n => (0 : Cn n) i) = 0 := funext fun _ => by simp
          rw [hzero]
        have hval0 : Poly.toFnParam (P k) (0, θ) = Φ (0, θ) k := (congrFun hPk_fn (0, θ)).symm
        rw [hz1, Poly.toFn_slice, paramSlice_apply, hval0, hΦ.2.1 θ]
        simp
      · have hex : ∃ i : Fin n, α' i ≠ 0 ∨ β' i ≠ 0 := by
          by_contra hno
          exact h0
            ⟨funext fun i => Classical.not_not.mp fun h => hno ⟨i, Or.inl h⟩,
             funext fun i => Classical.not_not.mp fun h => hno ⟨i, Or.inr h⟩⟩
        obtain ⟨i, hi⟩ := hex
        have h1 : (1 : ℝ) ≤ (α' i : ℝ) + (β' i : ℝ) := by
          rcases hi with hαi | hβi
          · have : 1 ≤ α' i := Nat.pos_of_ne_zero hαi
            have : (1 : ℝ) ≤ (α' i : ℝ) := by exact_mod_cast this
            have : (0 : ℝ) ≤ (β' i : ℝ) := Nat.cast_nonneg _
            linarith
          · have : 1 ≤ β' i := Nat.pos_of_ne_zero hβi
            have : (1 : ℝ) ≤ (β' i : ℝ) := by exact_mod_cast this
            have : (0 : ℝ) ≤ (α' i : ℝ) := Nat.cast_nonneg _
            linarith
        have hle_last : i ≤ last := Fin.le_def.mpr (by have := i.isLt; dsimp [last]; omega)
        have hrec_le : t₀ ≤ Ls.recip i := Ls.base.antitone_recip hle_last
        have hterm : Ls.recip i ≤ ((α' i : ℝ) + (β' i : ℝ)) * Ls.recip i :=
          le_mul_of_one_le_left (le_of_lt (Ls.base.recip_pos i)) h1
        have hsum : ((α' i : ℝ) + (β' i : ℝ)) * Ls.recip i ≤ Ls.base.monomWt α' β' :=
          Finset.single_le_sum
            (fun m _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (le_of_lt (Ls.base.recip_pos m)))
            (Finset.mem_univ i)
        linarith
    have hz0 : Poly.zcoeffParam (P k) 0 0 γ δ = 0 :=
      (hmc.2.2.2.2.2.2.1 Ls.base).2 hsliceA 0 0 γ δ (by simpa [CnWeight.monomWt] using ht₀_pos)
    exact hc hz0
  let c : Matrix (Fin n) (Fin n) (Poly (Fin n ⊕ Fin N)) :=
    Matrix.of fun k j => filterPoly (fun α β _ _ => α = 0 ∧ β = 0) (Poly.pderivZ (Sum.inl j) (P k))
  let R : Fin n → Poly (Fin n ⊕ Fin N) :=
    fun k => filterPoly (fun α β _ _ => 2 ≤ (∑ i : Fin n, α i) + (∑ i : Fin n, β i)) (P k)
  -- Step 2: Decomposition P_k = ∑_j c^k_j w_j + R_k and properties of c^k_j (part (a)).
  have step2 :
      (∀ k : Fin n,
        P k = (∑ j : Fin n, c k j * Poly.zParam j) + R k ∧
        (R k).IsHolomorphicInZ ∧
        (∀ α β γ δ,
          Poly.zcoeffParam (R k) α β γ δ =
            if 2 ≤ (∑ i : Fin n, α i) + (∑ i : Fin n, β i) then
              Poly.zcoeffParam (P k) α β γ δ
            else 0)) ∧
      (∀ k j : Fin n,
        c k j ∈ Ls.hclass N (Ls.recip k - Ls.recip j) ∧
        DependsOnZParam ∅ (c k j) ∧
        (∀ θ : Cn N, holJacMatrix (paramSlice Φ θ) 0 k j = Poly.toFnParam (c k j) (0, θ)) ∧
        (Ls.lam j < Ls.lam k → c k j = 0) ∧
        (Ls.lam j = Ls.lam k → ∃ a : ℂ, c k j = MvPolynomial.C a) ∧
        (Ls.lam k < Ls.lam j → Poly.zcoeffParam (c k j) 0 0 0 0 = 0)) := by
    have hc_coeff : ∀ (k j : Fin n) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ),
        Poly.zcoeffParam (c k j) α β γ δ =
          if α = 0 ∧ β = 0 then Poly.zcoeffParam (P k) (Pi.single j 1) 0 γ δ else 0 := by
      classical
      intro k j α β γ δ
      change Poly.zcoeffParam
        (filterPoly (fun α' β' _ _ => α' = 0 ∧ β' = 0) (Poly.pderivZ (Sum.inl j) (P k)))
        α β γ δ = _
      rw [zcoeffParam_filterPoly]
      by_cases h0 : α = 0 ∧ β = 0
      · obtain ⟨rfl, rfl⟩ := h0
        simp only [and_self, ↓reduceIte, Poly.zcoeffParam, Poly.zcoeff_pderivZ]
        have h1 : Sum.elim (0 : Fin n → ℕ) γ + Pi.single (Sum.inl j) 1 =
            Sum.elim (Pi.single j 1) γ := by
          ext s
          rcases s with i | l
          · by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
          · simp
        rw [h1]
        simp
      · simp [h0]
    have hc_dep : ∀ k j : Fin n, DependsOnZParam ∅ (c k j) := by
      classical
      intro k j α β γ δ hc i _
      rw [hc_coeff] at hc
      by_cases h0 : α = 0 ∧ β = 0
      · exact ⟨congrFun h0.1 i, congrFun h0.2 i⟩
      · simp [h0] at hc
    have hR_coeff : ∀ (k : Fin n) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ),
        Poly.zcoeffParam (R k) α β γ δ =
          if 2 ≤ (∑ i : Fin n, α i) + (∑ i : Fin n, β i) then
            Poly.zcoeffParam (P k) α β γ δ
          else 0 := by
      intro k α β γ δ
      dsimp [R]
      rw [zcoeffParam_filterPoly]
      by_cases h2 : 2 ≤ (∑ i : Fin n, α i) + (∑ i : Fin n, β i) <;> simp [h2]
    have hR_hol : ∀ k : Fin n, (R k).IsHolomorphicInZ := by
      intro k α β γ δ hc
      rw [hR_coeff] at hc
      by_cases h2 : 2 ≤ (∑ i : Fin n, α i) + (∑ i : Fin n, β i)
      · simp only [h2, ↓reduceIte] at hc
        exact (step1 k).2.1 α β γ δ hc
      · simp [h2] at hc
    have hdecomp : ∀ k : Fin n, P k = (∑ j : Fin n, c k j * Poly.zParam j) + R k := by
      classical
      intro k
      apply Poly.ext_coeffParam
      intro α β γ δ
      rw [zcoeffParam_add, zcoeffParam_finset_sum, hR_coeff]
      have hterm : ∀ j : Fin n,
          Poly.zcoeffParam (c k j * Poly.zParam j) α β γ δ =
            if α = Pi.single j 1 ∧ β = 0 then
              Poly.zcoeffParam (P k) (Pi.single j 1) 0 γ δ
            else 0 := by
        intro j
        rw [zcoeffParam_mul_zParam_of_dep_empty (hc_dep k j), hc_coeff]
        simp
      simp_rw [hterm]
      by_cases h2 : 2 ≤ (∑ i : Fin n, α i) + (∑ i : Fin n, β i)
      · simp only [h2, ↓reduceIte]
        have hsum0 : (∑ j : Fin n,
            if α = Pi.single j 1 ∧ β = 0 then
              Poly.zcoeffParam (P k) (Pi.single j 1) 0 γ δ
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : α = Pi.single j 1 ∧ β = 0
          · obtain ⟨rfl, rfl⟩ := hj
            simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at h2
            rw [sum_single_one j] at h2
            omega
          · simp [hj]
        rw [hsum0, zero_add]
      · simp only [h2, ↓reduceIte, add_zero]
        by_cases hβ : β = 0
        · subst hβ
          simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at h2
          by_cases hα0 : ∑ i : Fin n, α i = 0
          · have hα_eq : α = 0 := funext fun i =>
              Nat.eq_zero_of_le_zero
                ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hα0.le)
            subst hα_eq
            have hP0 : Poly.zcoeffParam (P k) 0 0 γ δ = 0 := by
              by_contra hc
              exact ((step1 k).2.2.2 0 0 γ δ hc).2.1 rfl
            rw [hP0]
            symm
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : (0 : Fin n → ℕ) ≠ Pi.single j 1 := by
              intro h0j
              have := congrFun h0j j
              simp at this
            simp [hne]
          · have hsum1 : ∑ i : Fin n, α i = 1 := by omega
            obtain ⟨j₀, rfl⟩ := eq_single_of_sum_eq_one hsum1
            have hite : ∀ j : Fin n,
                (if (Pi.single j₀ 1 : Fin n → ℕ) = Pi.single j 1 ∧ (0 : Fin n → ℕ) = 0 then
                  Poly.zcoeffParam (P k) (Pi.single j 1) 0 γ δ
                else 0) =
                  if j = j₀ then Poly.zcoeffParam (P k) (Pi.single j₀ 1) 0 γ δ else 0 := by
              intro j
              by_cases hjj : j = j₀
              · subst hjj; simp
              · have hne : (Pi.single j₀ 1 : Fin n → ℕ) ≠ Pi.single j 1 :=
                  fun h => hjj ((single_one_eq_iff j₀ j).mp h).symm
                simp [hjj, hne]
            rw [Finset.sum_congr rfl fun j _ => hite j,
              Finset.sum_ite_eq' Finset.univ j₀
                (fun _ => Poly.zcoeffParam (P k) (Pi.single j₀ 1) 0 γ δ)]
            simp only [Finset.mem_univ, ↓reduceIte]
        · have hP0 : Poly.zcoeffParam (P k) α β γ δ = 0 := by
            by_contra hc
            exact hβ ((step1 k).2.1 α β γ δ hc)
          rw [hP0]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [hβ]
    refine ⟨fun k => ⟨hdecomp k, hR_hol k, hR_coeff k⟩, fun k j => ?_⟩
    have hpd_mem : Poly.pderivZ (Sum.inl j) (P k) ∈ Ls.hclass N (Ls.recip k - Ls.recip j) :=
      (((monomialCalculus Ls (P k) 0 (Ls.recip k) 0).2.2.1 ((step1 k).1)).1 j).1
    have hc_mem : c k j ∈ Ls.hclass N (Ls.recip k - Ls.recip j) := by
      classical
      refine (monomialCalculus Ls (Poly.pderivZ (Sum.inl j) (P k)) 0
        (Ls.recip k - Ls.recip j) 0).2.2.2.2.1 hpd_mem (c k j) fun α β γ δ => ?_
      by_cases h0 : α = 0 ∧ β = 0
      · right
        change Poly.zcoeffParam
          (filterPoly (fun α' β' _ _ => α' = 0 ∧ β' = 0) (Poly.pderivZ (Sum.inl j) (P k)))
          α β γ δ = _
        rw [zcoeffParam_filterPoly]
        simp only [eq_true h0, ↓reduceIte]
      · left
        change Poly.zcoeffParam
          (filterPoly (fun α' β' _ _ => α' = 0 ∧ β' = 0) (Poly.pderivZ (Sum.inl j) (P k)))
          α β γ δ = 0
        rw [zcoeffParam_filterPoly]
        simp only [eq_false h0, ↓reduceIte]
    have hjac : ∀ θ : Cn N, holJacMatrix (paramSlice Φ θ) 0 k j =
        Poly.toFnParam (c k j) (0, θ) := by
      classical
      intro θ
      rw [holJacMatrix_apply]
      have hfn_eq : (fun z : Cn n => paramSlice Φ θ z k) = Poly.toFn (Poly.slice (P k) θ) := by
        funext z
        rw [Poly.toFn_slice, paramSlice_apply, paramSlice_apply, ← (step1 k).2.2.1]
      rw [hfn_eq, dz_toFn_zero_eq_zcoeff]
      have hsl : Poly.slice (P k) θ =
          (∑ m : Fin n, MvPolynomial.C (Poly.toFnParam (c k m) (0, θ)) * Poly.z m) +
            Poly.slice (R k) θ := by
        conv_lhs => rw [hdecomp k]
        rw [Poly.slice_add, show Poly.slice (∑ m : Fin n, c k m * Poly.zParam m) θ =
          ∑ m : Fin n, Poly.slice (c k m * Poly.zParam m) θ from map_sum (Poly.sliceHom θ) _ _]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Poly.slice_mul, Poly.slice_zParam]
        congr 1
        rw [eq_C_of_dependsOnZ_empty ((hc_dep k m).slice θ), Poly.toFn_slice, paramSlice_apply]
      rw [hsl, Poly.zcoeff_add]
      have hR_sl : Poly.zcoeff (Poly.slice (R k) θ) (Pi.single j 1) 0 = 0 := by
        by_contra hc
        obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
        rw [hR_coeff] at hγδ
        have hnot : ¬(2 ≤ (∑ i : Fin n, (Pi.single j 1 : Fin n → ℕ) i) +
            ∑ i : Fin n, (0 : Fin n → ℕ) i) := by
          rw [sum_single_one j]
          simp
        simp only [hnot, ↓reduceIte] at hγδ
        exact hγδ rfl
      rw [hR_sl, add_zero]
      have hsum_zc : Poly.zcoeff
          (∑ m : Fin n, MvPolynomial.C (Poly.toFnParam (c k m) (0, θ)) * Poly.z m)
          (Pi.single j 1) 0 =
          ∑ m : Fin n,
            Poly.zcoeff (MvPolynomial.C (Poly.toFnParam (c k m) (0, θ)) * Poly.z m)
              (Pi.single j 1) 0 := by
        simp [Poly.zcoeff]
      rw [hsum_zc]
      simp_rw [zcoeff_C_mul_z]
      simp
    have hmc_sign := (monomialCalculus (N := N) Ls 0 0 (Ls.recip k - Ls.recip j) 0).2.2.2.1
    refine ⟨hc_mem, hc_dep k j, hjac, ?_, ?_, ?_⟩
    · intro hlt
      have hrec_lt : Ls.recip k < Ls.recip j := inv_strictAnti₀ (Ls.base.pos j) hlt
      have ht_neg : Ls.recip k - Ls.recip j < 0 := sub_neg.mpr hrec_lt
      have hset := hmc_sign.1 ht_neg
      rw [hset, Set.mem_singleton_iff] at hc_mem
      exact hc_mem
    · intro heq
      have ht_zero : Ls.recip k - Ls.recip j = 0 := by
        simp [ParamWeight.recip, CnWeight.recip, cnRecip, ParamWeight.lam] at heq ⊢
        rw [heq, sub_self]
      have hc0 : c k j ∈ Ls.hclass N 0 := ht_zero ▸ hc_mem
      rw [hmc_sign.2.1] at hc0
      obtain ⟨a, ha⟩ := hc0
      exact ⟨a, ha.symm⟩
    · intro hlt
      have hrec_lt : Ls.recip j < Ls.recip k := inv_strictAnti₀ (Ls.base.pos k) hlt
      have ht_pos : 0 < Ls.recip k - Ls.recip j := sub_pos.mpr hrec_lt
      exact hmc_sign.2.2 ht_pos (c k j) hc_mem
  -- Step 3: Variable dependence of R_k and P_k, and minimal equal-weight index k' (part (b)).
  have step3 : ∀ k : Fin n,
      DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (R k) ∧
      DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (P k) ∧
      (∃ k' : Fin n,
        Ls.lam k' = Ls.lam k ∧
        (∀ j : Fin n, Ls.lam j = Ls.lam k → k' ≤ j) ∧
        DependsOnZParamFrom k'.val (P k)) := by
    intro k
    have hR_dep : DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (R k) := by
      intro α β γ δ hcR j hj
      rw [(step2.1 k).2.2] at hcR
      by_cases hdeg : 2 ≤ (∑ i : Fin n, α i) + (∑ i : Fin n, β i)
      · simp only [hdeg, ↓reduceIte] at hcR
        obtain ⟨hβ0, _, hwt⟩ := (step1 k).2.2.2 α β γ δ hcR
        subst hβ0
        refine ⟨?_, rfl⟩
        by_contra hαj
        simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at hdeg
        let α' : Fin n → ℕ := α - Pi.single j 1
        have hα_split : α = Pi.single j 1 + α' := by
          ext i
          by_cases hij : i = j
          · subst hij
            simp only [α', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
            omega
          · simp [α', hij]
        have hsum_α' : 1 ≤ ∑ i : Fin n, α' i := by
          have hs : ∑ i : Fin n, α i = 1 + ∑ i : Fin n, α' i := by
            simp only [hα_split, Pi.add_apply, Finset.sum_add_distrib]
            rw [sum_single_one j]
          omega
        have hα'_ne : α' ≠ 0 := by
          intro h0
          rw [h0] at hsum_α'
          simp at hsum_α'
        have hwt_pos : 0 < wt Ls.recip α' 0 := by
          have hnn : 0 ≤ wt Ls.recip α' 0 :=
            Finset.sum_nonneg fun m _ =>
              mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (le_of_lt (Ls.base.recip_pos m))
          have hne0 : wt Ls.recip α' 0 ≠ 0 := fun h0 =>
            hα'_ne ((wt_eq_zero_iff_of_pos Ls.base.recip_pos α' 0).mp h0).1
          exact lt_of_le_of_ne hnn hne0.symm
        have hwt_single : wt Ls.recip (Pi.single j 1) 0 = Ls.recip j := by
          simp [wt, Pi.single_apply]
        have hwt_α : wt Ls.recip α 0 = Ls.recip j + wt Ls.recip α' 0 := by
          have hadd := wt_add Ls.recip (Pi.single j 1) 0 α' 0
          rw [← hα_split, add_zero] at hadd
          rw [hadd, hwt_single]
        have hθ_nn : 0 ≤ ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps :=
          Finset.sum_nonneg fun l _ =>
            div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt Ls.eps_pos)
        have hrec_lt : Ls.recip j < Ls.recip k := by
          rw [ParamWeight.wt, wtParam_eq, hwt_α] at hwt
          linarith
        have hlam_lt : Ls.lam k < Ls.lam j := by
          have hinv := inv_strictAnti₀ (Ls.base.recip_pos j) hrec_lt
          simpa [ParamWeight.recip, CnWeight.recip, cnRecip, ParamWeight.lam] using hinv
        exact hj hlam_lt
      · simp [hdeg] at hcR
    have hP_dep : DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (P k) := by
      intro α β γ δ hcP j hj
      obtain ⟨hβ0, _, hwt⟩ := (step1 k).2.2.2 α β γ δ hcP
      subst hβ0
      refine ⟨?_, rfl⟩
      by_contra hαj
      have h1 : (1 : ℝ) ≤ (α j : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hαj
      have hterm : Ls.recip j ≤ ((α j : ℝ) + ((0 : Fin n → ℕ) j : ℝ)) * Ls.recip j := by
        simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
        exact le_mul_of_one_le_left (le_of_lt (Ls.base.recip_pos j)) h1
      have hsum : ((α j : ℝ) + ((0 : Fin n → ℕ) j : ℝ)) * Ls.recip j ≤ wt Ls.recip α 0 :=
        Finset.single_le_sum
          (fun m _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (le_of_lt (Ls.base.recip_pos m)))
          (Finset.mem_univ j)
      have hθ_nn : 0 ≤ ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps :=
        Finset.sum_nonneg fun l _ =>
          div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt Ls.eps_pos)
      have hrec_le : Ls.recip j ≤ Ls.recip k := by
        rw [ParamWeight.wt, wtParam_eq] at hwt
        linarith
      have hlam_le : Ls.lam k ≤ Ls.lam j := by
        have hinv := inv_anti₀ (Ls.base.recip_pos j) hrec_le
        simpa [ParamWeight.recip, CnWeight.recip, cnRecip, ParamWeight.lam] using hinv
      exact hj hlam_le
    refine ⟨hR_dep, hP_dep, ?_⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => Ls.lam j = Ls.lam k)
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
    let k' : Fin n := S.min' ⟨k, hkS⟩
    have hk'_eq : Ls.lam k' = Ls.lam k := (Finset.mem_filter.mp (S.min'_mem ⟨k, hkS⟩)).2
    have hk'_min : ∀ j : Fin n, Ls.lam j = Ls.lam k → k' ≤ j := fun j hj =>
      S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    refine ⟨k', hk'_eq, hk'_min, hP_dep.mono fun j (hj : Ls.lam k ≤ Ls.lam j) => ?_⟩
    change k'.val ≤ j.val
    rw [← Fin.le_def]
    rcases lt_or_eq_of_le hj with hlt | heq
    · by_contra hnot
      have hjk' : j ≤ k' := le_of_lt (lt_of_not_ge hnot)
      have hmono : Ls.lam j ≤ Ls.lam k' := Ls.base.mono hjk'
      linarith
    · exact hk'_min j heq.symm
  let C₀ : Matrix (Fin n) (Fin n) ℂ := diagConstMatrix Ls c
  -- Step 4: Constant Λ-block-diagonal matrix C₀, Jacobian determinant identity, and invertibility (part (c)).
  have step4 :
      (∀ k j : Fin n,
        (Ls.lam j = Ls.lam k → c k j = MvPolynomial.C (C₀ k j)) ∧
        (Ls.lam j ≠ Ls.lam k → C₀ k j = 0)) ∧
      LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) C₀ ∧
      (∀ θ : Cn N, (holJacMatrix (paramSlice Φ θ) 0).det = C₀.det) ∧
      IsUnit C₀ := by
    have hC₀_props : ∀ k j : Fin n,
        (Ls.lam j = Ls.lam k → c k j = MvPolynomial.C (C₀ k j)) ∧
        (Ls.lam j ≠ Ls.lam k → C₀ k j = 0) := by
      classical
      intro k j
      refine ⟨fun hjk => ?_, fun hjk => ?_⟩
      · obtain ⟨a, ha⟩ := (step2.2 k j).2.2.2.2.1 hjk
        have hC₀_eq : C₀ k j = Poly.toFnParam (c k j) (0, 0) := by
          dsimp [C₀, diagConstMatrix]
          simp [hjk]
        rw [hC₀_eq, ha, Poly.toFnParam_C]
      · dsimp [C₀, diagConstMatrix]
        simp [hjk]
    have hC₀_bdiag : LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) C₀ := by
      intro k j hne
      exact (hC₀_props k j).2 fun h => hne (congrArg _ h)
    have hdet : ∀ θ : Cn N, (holJacMatrix (paramSlice Φ θ) 0).det = C₀.det := by
      classical
      intro θ
      refine Catlin.Cited.det_eq_of_blockTriangular_blockDiag (b := Ls.lam) ?_ ?_ ?_
      · intro k j hjk
        rw [(step2.2 k j).2.2.1 θ, (step2.2 k j).2.2.2.1 hjk, Poly.toFnParam_zero_poly]
      · intro k j hkj
        exact (hC₀_props k j).2 (Ne.symm hkj)
      · intro k j hkj
        rw [(step2.2 k j).2.2.1 θ, (hC₀_props k j).1 hkj.symm, Poly.toFnParam_C]
    have hunit : IsUnit C₀ := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← hdet 0]
      exact hΦ.2.2 0
    exact ⟨hC₀_props, hC₀_bdiag, hdet, hunit⟩
  -- Step 5: θ = 0 slice lies in 𝒦(Λ) and θ-independent maps in 𝒦(Λ) lie in 𝒦(Λ*) (part (d)).
  have step5 :
      paramSlice Φ 0 ∈ Ls.base.kmaps ∧
      (∀ Φ₀ ∈ Ls.base.kmaps, (fun x : Cn n × Cn N => Φ₀ x.1) ∈ Ls.kmaps N) := by
    refine ⟨KmapsParam.slice_zero_mem_Kmaps hΦ, fun Φ₀ hΦ₀ => ?_⟩
    refine ⟨fun k => ?_, fun θ => Ls.base.map_zero_of_mem_kmaps hΦ₀, fun θ => ?_⟩
    · obtain ⟨q, hq_hom, hq_hol, hq_fn⟩ := hΦ₀.1 k
      refine ⟨liftZPoly q, ?_, ?_, ?_⟩
      · rw [mem_HclassParam_iff]
        intro α β γ δ hc
        obtain ⟨rfl, rfl, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
        have hwt : wt Ls.recip α β = Ls.recip k := (mem_Hclass_iff.mp hq_hom) α β hq_ne
        rw [wtParam_eq, hwt]
        simp
      · intro α β γ δ hc
        obtain ⟨_, _, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
        exact hq_hol α β hq_ne
      · funext x
        rw [toFnParam_liftZPoly, ← hq_fn]
    · change (holJacMatrix Φ₀ 0).det ≠ 0
      exact Kmaps.det_holJacMatrix_ne_zero hΦ₀
  -- Step 6: Upper-set variable dependence of P_k for μ ≥ 0 and λ_k > μ (part (e)).
  have step6 : ∀ μ : ℝ, 0 ≤ μ → ∀ k : Fin n, μ < Ls.lam k →
      DependsOnZParam {j : Fin n | μ < Ls.lam j} (P k) := by
    intro μ _ k hμk
    exact (step3 k).2.1.mono fun j (hj : Ls.lam k ≤ Ls.lam j) => lt_of_lt_of_le hμk hj
  refine ⟨⟨P, c, R, C₀, ?_, step2.2, step3, step4.1, step4.2.1, step4.2.2.1, step4.2.2.2, step6⟩,
    step5.1, step5.2⟩
  intro k
  exact ⟨(step1 k).1, (step1 k).2.1, (step1 k).2.2.1, (step2.1 k).1, (step2.1 k).2.1, (step2.1 k).2.2⟩

end Catlin.C84.W2
