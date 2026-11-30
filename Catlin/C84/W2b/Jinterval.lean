import Mathlib
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2b.Levels

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W2

private noncomputable def cnWeightTail {n η : ℕ} (hη1 : 1 ≤ η) (hηn : η < n)
    {Λ₀ : Weight n} (hfin : Λ₀.IsFinite) {μ : ℝ}
    (hμ : Λ₀.toRealTuple ⟨η - 1, by omega⟩ ≤ μ) : CnWeight n where
  val := fun i => if i.val < η then Λ₀.toRealTuple i else μ
  one_le := fun i => by
    have hcn := isCnWeight_toRealTuple hfin
    by_cases hi : i.val < η
    · simp only [hi, ↓reduceIte]
      exact hcn.1 i
    · simp only [hi, ↓reduceIte]
      exact le_trans (hcn.1 ⟨η - 1, by omega⟩) hμ
  mono := fun i j hij => by
    have hcn := isCnWeight_toRealTuple hfin
    by_cases hj : j.val < η
    · have hi : i.val < η := lt_of_le_of_lt hij hj
      simp only [hi, hj, ↓reduceIte]
      exact hcn.2 hij
    · by_cases hi : i.val < η
      · simp only [hi, hj, ↓reduceIte]
        have hi_le : i ≤ ⟨η - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        exact le_trans (hcn.2 hi_le) hμ
      · simp only [hi, hj, ↓reduceIte, le_rfl]

private theorem cnWeightTail_recip {n η : ℕ} (hη1 : 1 ≤ η) (hηn : η < n)
    {Λ₀ : Weight n} (hfin : Λ₀.IsFinite) {μ : ℝ}
    (hμ : Λ₀.toRealTuple ⟨η - 1, by omega⟩ ≤ μ) :
    (cnWeightTail hη1 hηn hfin hμ).recip =
      fun i : Fin n => if i.val < η then Λ₀.recip i else μ⁻¹ := by
  funext i
  change (if i.val < η then Λ₀.toRealTuple i else μ)⁻¹ = _
  by_cases hi : i.val < η <;> simp [hi, Weight.toRealTuple]

private theorem coeff_filter_support {σ : Type*} (r : MvPolynomial σ ℂ)
    (p : (σ →₀ ℕ) → Prop) [DecidablePred p] (m : σ →₀ ℕ) :
    (∑ d ∈ r.support.filter p, MvPolynomial.monomial d (r.coeff d)).coeff m =
      if p m then r.coeff m else 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hsum : (∑ d ∈ r.support.filter p, if d = m then r.coeff d else 0) =
      if m ∈ r.support.filter p then r.coeff m else 0 := Finset.sum_ite_eq' _ _ _
  rw [hsum]
  by_cases hp : p m
  · by_cases hm : m ∈ r.support
    · have hmem : m ∈ r.support.filter p := Finset.mem_filter.mpr ⟨hm, hp⟩
      simp [hmem, hp]
    · have hmem : m ∉ r.support.filter p := fun h => hm (Finset.mem_filter.mp h).1
      simp [hmem, hp, MvPolynomial.notMem_support_iff.mp hm]
  · have hmem : m ∉ r.support.filter p := fun h => hp (Finset.mem_filter.mp h).2
    simp [hmem, hp]

private theorem exists_zcoeff_slice_ne_zero_iff {n N : ℕ}
    (r : Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) :
    (∃ θ : Cn N, Poly.zcoeff (Poly.slice r θ) α β ≠ 0) ↔
      (∃ γ δ : Fin N → ℕ, Poly.zcoeffParam r α β γ δ ≠ 0) := by
  classical
  constructor
  · rintro ⟨θ, hθ⟩
    exact Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hθ
  · rintro ⟨γ₀, δ₀, hne₀⟩
    by_contra hno_ex
    have hno : ∀ θ : Cn N, Poly.zcoeff (Poly.slice r θ) α β = 0 :=
      fun θ => Classical.not_not.mp fun h => hno_ex ⟨θ, h⟩
    let keep : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → Prop :=
      fun d => (fun j => d (Sum.inl (Sum.inl j))) = α ∧ (fun j => d (Sum.inr (Sum.inl j))) = β
    let P : Poly (Fin n ⊕ Fin N) :=
      ∑ d ∈ r.support.filter keep, MvPolynomial.monomial d (r.coeff d)
    let Q : Poly (Fin n ⊕ Fin N) :=
      ∑ d ∈ r.support.filter (fun d => ¬ keep d), MvPolynomial.monomial d (r.coeff d)
    have hr_eq : P + Q = r := by
      dsimp [P, Q]
      rw [Finset.sum_filter_add_sum_filter_not, ← r.as_sum]
    have hP_coeff : ∀ (α' β' : Fin n → ℕ) (γ δ : Fin N → ℕ),
        Poly.zcoeffParam P α' β' γ δ =
          if α' = α ∧ β' = β then Poly.zcoeffParam r α' β' γ δ else 0 := by
      intro α' β' γ δ
      unfold Poly.zcoeffParam Poly.zcoeff
      rw [coeff_filter_support]
      rfl
    have hQ_coeff : ∀ γ δ : Fin N → ℕ, Poly.zcoeffParam Q α β γ δ = 0 := by
      intro γ δ
      unfold Poly.zcoeffParam Poly.zcoeff
      rw [coeff_filter_support]
      have hk : keep (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) := ⟨rfl, rfl⟩
      simp [hk]
    have hQ_slice : ∀ θ : Cn N, Poly.zcoeff (Poly.slice Q θ) α β = 0 := by
      intro θ
      by_contra hc
      obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
      exact hγδ (hQ_coeff γ δ)
    have hP_slice : ∀ (θ : Cn N) (α' β' : Fin n → ℕ),
        Poly.zcoeff (Poly.slice P θ) α' β' = 0 := by
      intro θ α' β'
      by_cases hab : α' = α ∧ β' = β
      · rcases hab with ⟨rfl, rfl⟩
        have hsum : Poly.zcoeff (Poly.slice r θ) α' β' =
            Poly.zcoeff (Poly.slice P θ) α' β' + Poly.zcoeff (Poly.slice Q θ) α' β' := by
          rw [← hr_eq, Poly.slice_add, Poly.zcoeff_add]
        rw [hno θ, hQ_slice θ, add_zero] at hsum
        exact hsum.symm
      · by_contra hc
        obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
        rw [hP_coeff] at hγδ
        simp only [hab, ↓reduceIte, ne_eq, not_true_eq_false] at hγδ
    let W₁ : CnWeight n := ⟨fun _ => 1, fun _ => le_rfl, monotone_const⟩
    let Ls₁ : ParamWeight n := ⟨W₁, 1, zero_lt_one⟩
    let t : ℝ := W₁.monomWt α β + 1
    have hA : ∀ θ : Cn N, paramSlice (Poly.toFnParam P) θ ∈ Aclass W₁.recip t := by
      intro θ
      rw [← Poly.toFn_slice]
      exact (((monomialCalculus Ls₁ P 0 t t).2.2.2.2.2.2.2.2.2 (Poly.slice P θ)).2).mpr
        fun α' β' hc => False.elim (hc (hP_slice θ α' β'))
    have hzero := ((monomialCalculus Ls₁ P 0 t t).2.2.2.2.2.2.1 W₁).2 hA α β γ₀ δ₀
      (lt_add_one (W₁.monomWt α β))
    rw [hP_coeff] at hzero
    simp only [and_self, ↓reduceIte] at hzero
    exact hne₀ hzero

private noncomputable def headWt {n : ℕ} (η : ℕ) (Λ₀ : Weight n) (α β : Fin n → ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < η),
    ((α i : ℝ) + (β i : ℝ)) * Λ₀.recip i

private def tailDeg {n : ℕ} (η : ℕ) (α β : Fin n → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => η ≤ i.val), (α i + β i)

private theorem wt_recipMu_eq {n : ℕ} (η : ℕ) (Λ₀ : Weight n) (μ : ℝ) (α β : Fin n → ℕ) :
    wt (fun i : Fin n => if i.val < η then Λ₀.recip i else μ⁻¹) α β =
      headWt η Λ₀ α β + (tailDeg η α β : ℝ) / μ := by
  unfold wt headWt tailDeg
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < η)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [(Finset.mem_filter.mp hi).2]
  · have hflt : Finset.univ.filter (fun i : Fin n => ¬ i.val < η) =
        Finset.univ.filter (fun i : Fin n => η ≤ i.val) := by
      ext i
      simp [not_lt]
    rw [hflt, div_eq_mul_inv, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hnot : ¬ i.val < η := not_lt.mpr (Finset.mem_filter.mp hi).2
    simp [hnot, Nat.cast_add]

private noncomputable def mkTailWeight {n η : ℕ} (hη1 : 1 ≤ η) (hηn : η < n)
    {Λ₀ : Weight n} (hfin : Λ₀.IsFinite)
    {lamStar : ℝ} (hlam : Λ₀.toRealTuple ⟨η - 1, by omega⟩ ≤ lamStar)
    {α₀ β₀ : Fin n → ℕ} (hb₀ : 1 ≤ tailDeg η α₀ β₀)
    (hwt1 : headWt η Λ₀ α₀ β₀ + (tailDeg η α₀ β₀ : ℝ) / lamStar = 1) : Weight n where
  val := fun i => if i.val < η then Λ₀ i else (lamStar : WithTop ℝ)
  one_le := fun i => by
    by_cases hi : i.val < η
    · simp only [hi, ↓reduceIte]
      exact Λ₀.one_le i
    · simp only [hi, ↓reduceIte]
      have h1 : 1 ≤ lamStar :=
        le_trans ((isCnWeight_toRealTuple hfin).1 ⟨η - 1, by omega⟩) hlam
      exact WithTop.coe_le_coe.mpr h1
  mono := fun i j hij => by
    by_cases hj : j.val < η
    · have hi : i.val < η := lt_of_le_of_lt hij hj
      simp only [hi, hj, ↓reduceIte]
      exact Λ₀.mono hij
    · by_cases hi : i.val < η
      · simp only [hi, hj, ↓reduceIte]
        let idxPrev : Fin n := ⟨η - 1, by omega⟩
        have hle1 : Λ₀ i ≤ Λ₀ idxPrev := Λ₀.mono (Fin.mk_le_mk.mpr (by omega))
        have hle2 : Λ₀ idxPrev ≤ (lamStar : WithTop ℝ) := by
          rw [← Λ₀.coe_toRealTuple_of_ne_top (hfin idxPrev)]
          exact WithTop.coe_le_coe.mpr hlam
        exact le_trans hle1 hle2
      · simp only [hi, hj, ↓reduceIte, le_rfl]
  adm := fun k => by
    by_cases hk : k.val < η
    · rcases Λ₀.adm k with htop | ⟨a, ha1, hsum⟩
      · exact Or.inl (by simp [hk, htop])
      · refine Or.inr ⟨a, ha1, ?_⟩
        rw [← hsum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ k := Finset.mem_Iic.mp hj
        have hj_lt : j.val < η := lt_of_le_of_lt hj_le hk
        simp [hj_lt]
    · right
      let a : Fin n → ℕ := fun j =>
        if j.val < η then α₀ j + β₀ j
        else if j = k then tailDeg η α₀ β₀
        else 0
      refine ⟨a, by simp [a, hk, hb₀], ?_⟩
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iic k) (fun j : Fin n => j.val < η)]
      have hhead_set : (Finset.Iic k).filter (fun j : Fin n => j.val < η) =
          Finset.univ.filter (fun j : Fin n => j.val < η) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_univ, true_and,
          and_iff_right_iff_imp]
        intro hj
        exact Fin.mk_le_mk.mpr (by omega)
      have hhead_sum :
          (∑ j ∈ (Finset.Iic k).filter (fun j : Fin n => j.val < η),
            (a j : ℝ) * wtRecip (if j.val < η then Λ₀ j else (lamStar : WithTop ℝ))) =
          headWt η Λ₀ α₀ β₀ := by
        rw [hhead_set]
        unfold headWt
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j.val < η := (Finset.mem_filter.mp hj).2
        simp [a, hj_lt, Nat.cast_add, Weight.recip]
      have htail_sum :
          (∑ j ∈ (Finset.Iic k).filter (fun j : Fin n => ¬ j.val < η),
            (a j : ℝ) * wtRecip (if j.val < η then Λ₀ j else (lamStar : WithTop ℝ))) =
          (tailDeg η α₀ β₀ : ℝ) / lamStar := by
        have hcongr :
            (∑ j ∈ (Finset.Iic k).filter (fun j : Fin n => ¬ j.val < η),
              (a j : ℝ) * wtRecip (if j.val < η then Λ₀ j else (lamStar : WithTop ℝ))) =
            ∑ j ∈ (Finset.Iic k).filter (fun j : Fin n => ¬ j.val < η),
              if j = k then (tailDeg η α₀ β₀ : ℝ) * lamStar⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_not : ¬ j.val < η := (Finset.mem_filter.mp hj).2
          by_cases hjk : j = k <;> simp [a, hj_not, hk, hjk]
        have hk_mem : k ∈ (Finset.Iic k).filter (fun j : Fin n => ¬ j.val < η) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, hk⟩
        rw [hcongr, Finset.sum_ite_eq']
        simp only [hk_mem, ↓reduceIte, div_eq_mul_inv]
      rw [hhead_sum, htail_sum, hwt1]

/-- [c84:aux:W2-J-interval] For a polynomial `r` on `ℂⁿ × ℂᴺ` (`1 ≤ η ≤ n - 1`) with
`r(·, θ) ∈ 𝒜(1; Λ_{μ_0})` (`μ_0 ≥ λ_η`), the set `J = {μ ≥ μ_0 : ∀ θ, r(·, θ) ∈ 𝒜(1; Λ_μ)}` is
either `[μ_0, ∞)` or `[μ_0, λ*]` for some `λ* ≥ μ_0` with `Λ_{λ*} ∈ Γ_{n,η+1}` and a tail-active
`z`-bidegree `(α_0, β_0)` of `r` having `wt_{Λ_{λ*}}(α_0, β_0) = 1`. -/
theorem Jinterval {n N η : ℕ} (hη1 : 1 ≤ η) (hηn : η < n)
    (r : Poly (Fin n ⊕ Fin N))
    {Λ₀ : Weight n} (hfin : Λ₀.IsFinite)
    {μ₀ : ℝ} (hμ₀ : Λ₀.toRealTuple ⟨η - 1, by omega⟩ ≤ μ₀) :
    let recipMu : ℝ → Fin n → ℝ := fun μ i => if i.val < η then Λ₀.recip i else μ⁻¹
    (∀ θ : Cn N, paramSlice (Poly.toFnParam r) θ ∈ Aclass (recipMu μ₀) 1) →
    let J : Set ℝ :=
      {μ : ℝ | μ₀ ≤ μ ∧ ∀ θ : Cn N, paramSlice (Poly.toFnParam r) θ ∈ Aclass (recipMu μ) 1}
    J = Set.Ici μ₀ ∨
    ∃ (lamStar : ℝ) (Λstar : Weight n),
      μ₀ ≤ lamStar ∧
      J = Set.Icc μ₀ lamStar ∧
      IsTailReplacedWeight η Λ₀ lamStar Λstar ∧
      Λstar.InGammaNV (η + 1) ∧
      ∃ α₀ β₀ : Fin n → ℕ,
        (∃ θ : Cn N, Poly.zcoeff (Poly.slice r θ) α₀ β₀ ≠ 0) ∧
        (∃ γ δ : Fin N → ℕ, Poly.zcoeffParam r α₀ β₀ γ δ ≠ 0) ∧
        1 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => η ≤ i.val), (α₀ i + β₀ i)) ∧
        wt Λstar.recip α₀ β₀ = 1 := by
  classical
  intro recipMu hJ₀ J
  have h1_μ₀ : 1 ≤ μ₀ := le_trans ((isCnWeight_toRealTuple hfin).1 ⟨η - 1, by omega⟩) hμ₀
  have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le zero_lt_one h1_μ₀
  have step1 : ∀ {μ : ℝ}, μ₀ ≤ μ →
      ((∀ θ : Cn N, paramSlice (Poly.toFnParam r) θ ∈ Aclass (recipMu μ) 1) ↔
        ∀ α β : Fin n → ℕ, (∃ θ : Cn N, Poly.zcoeff (Poly.slice r θ) α β ≠ 0) →
          1 ≤ wt (recipMu μ) α β) := by
    intro μ hμ
    have hμ_lam : Λ₀.toRealTuple ⟨η - 1, by omega⟩ ≤ μ := le_trans hμ₀ hμ
    let Wμ : CnWeight n := cnWeightTail hη1 hηn hfin hμ_lam
    have hWμ_recip : Wμ.recip = recipMu μ := cnWeightTail_recip hη1 hηn hfin hμ_lam
    let Lsμ : ParamWeight n := ⟨Wμ, 1, zero_lt_one⟩
    constructor
    · intro hA α β hslice
      obtain ⟨γ, δ, hγδ⟩ := (exists_zcoeff_slice_ne_zero_iff r α β).mp hslice
      have hA' : ∀ θ : Cn N, paramSlice (Poly.toFnParam r) θ ∈ Aclass Wμ.recip 1 := by
        rwa [hWμ_recip]
      have hvan := ((monomialCalculus Lsμ r 0 1 1).2.2.2.2.2.2.1 Wμ).2 hA' α β γ δ
      by_contra hlt
      have hlt' : Wμ.monomWt α β < 1 := by
        rw [CnWeight.monomWt, hWμ_recip]
        exact lt_of_not_ge hlt
      exact hγδ (hvan hlt')
    · intro hwt θ
      rw [← Poly.toFn_slice, ← hWμ_recip]
      exact (((monomialCalculus Lsμ r 0 1 1).2.2.2.2.2.2.2.2.2 (Poly.slice r θ)).2).mpr
        fun α β hc => by
          rw [CnWeight.monomWt, hWμ_recip]
          exact hwt α β ⟨θ, hc⟩
  have step2 : ∀ {α β : Fin n → ℕ},
      (∃ θ : Cn N, Poly.zcoeff (Poly.slice r θ) α β ≠ 0) →
      (∀ μ : ℝ, wt (recipMu μ) α β = headWt η Λ₀ α β + (tailDeg η α β : ℝ) / μ) ∧
      (1 ≤ headWt η Λ₀ α β → ∀ {μ : ℝ}, μ₀ ≤ μ → 1 ≤ wt (recipMu μ) α β) ∧
      (headWt η Λ₀ α β < 1 →
        1 ≤ tailDeg η α β ∧
        μ₀ ≤ (tailDeg η α β : ℝ) / (1 - headWt η Λ₀ α β) ∧
        ∀ {μ : ℝ}, μ₀ ≤ μ →
          (1 ≤ wt (recipMu μ) α β ↔ μ ≤ (tailDeg η α β : ℝ) / (1 - headWt η Λ₀ α β))) := by
    intro α β hact
    have hwt_μ₀ : 1 ≤ wt (recipMu μ₀) α β := (step1 le_rfl).mp hJ₀ α β hact
    refine ⟨fun μ => wt_recipMu_eq η Λ₀ μ α β, ?_, ?_⟩
    · intro hA μ hμ
      have hμ_pos : 0 < μ := lt_of_lt_of_le hμ₀_pos hμ
      have hdiv_nonneg : 0 ≤ (tailDeg η α β : ℝ) / μ :=
        div_nonneg (Nat.cast_nonneg _) (le_of_lt hμ_pos)
      rw [wt_recipMu_eq η Λ₀ μ α β]
      linarith
    · intro hA_lt
      have hb_pos : 1 ≤ tailDeg η α β := by
        by_contra hnot
        have hb0 : tailDeg η α β = 0 := by omega
        rw [wt_recipMu_eq η Λ₀ μ₀ α β, hb0, Nat.cast_zero, zero_div, add_zero] at hwt_μ₀
        linarith
      have hiff : ∀ {μ : ℝ}, μ₀ ≤ μ →
          (1 ≤ wt (recipMu μ) α β ↔ μ ≤ (tailDeg η α β : ℝ) / (1 - headWt η Λ₀ α β)) := by
        intro μ hμ
        have hμ_pos : 0 < μ := lt_of_lt_of_le hμ₀_pos hμ
        have hsub_pos : 0 < 1 - headWt η Λ₀ α β := sub_pos.mpr hA_lt
        rw [wt_recipMu_eq η Λ₀ μ α β]
        have h1 : (1 ≤ headWt η Λ₀ α β + (tailDeg η α β : ℝ) / μ) ↔
            1 - headWt η Λ₀ α β ≤ (tailDeg η α β : ℝ) / μ :=
          ⟨fun h => by linarith, fun h => by linarith⟩
        rw [h1, le_div_iff₀ hμ_pos, mul_comm, ← le_div_iff₀ hsub_pos]
      exact ⟨hb_pos, (hiff le_rfl).mp hwt_μ₀, hiff⟩
  have step3 : J = Set.Ici μ₀ ∨
      ∃ (lamStar : ℝ) (α₀ β₀ : Fin n → ℕ),
        μ₀ ≤ lamStar ∧
        J = Set.Icc μ₀ lamStar ∧
        (∃ θ : Cn N, Poly.zcoeff (Poly.slice r θ) α₀ β₀ ≠ 0) ∧
        (∃ γ δ : Fin N → ℕ, Poly.zcoeffParam r α₀ β₀ γ δ ≠ 0) ∧
        1 ≤ tailDeg η α₀ β₀ ∧
        headWt η Λ₀ α₀ β₀ + (tailDeg η α₀ β₀ : ℝ) / lamStar = 1 := by
    let projZ : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin n → ℕ) × (Fin n → ℕ) :=
      fun d => (fun i => d (Sum.inl (Sum.inl i)), fun i => d (Sum.inr (Sum.inl i)))
    let activeFinset : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := r.support.image projZ
    have hmem_active : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
        p ∈ activeFinset ↔ ∃ θ : Cn N, Poly.zcoeff (Poly.slice r θ) p.1 p.2 ≠ 0 := by
      intro p
      rw [exists_zcoeff_slice_ne_zero_iff]
      constructor
      · intro hp
        obtain ⟨d, hd_mem, hd_eq⟩ := Finset.mem_image.mp hp
        let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
        let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
        have hbi : Poly.biIdx (Sum.elim p.1 γ) (Sum.elim p.2 δ) = d := by
          have h1 : (fun i => d (Sum.inl (Sum.inl i))) = p.1 := congrArg Prod.fst hd_eq
          have h2 : (fun i => d (Sum.inr (Sum.inl i))) = p.2 := congrArg Prod.snd hd_eq
          ext s
          rcases s with (i | l) | (i | l)
          · exact (congrFun h1 i).symm
          · rfl
          · exact (congrFun h2 i).symm
          · rfl
        refine ⟨γ, δ, ?_⟩
        unfold Poly.zcoeffParam Poly.zcoeff
        rw [hbi]
        exact MvPolynomial.mem_support_iff.mp hd_mem
      · rintro ⟨γ, δ, hne⟩
        refine Finset.mem_image.mpr ⟨Poly.biIdx (Sum.elim p.1 γ) (Sum.elim p.2 δ), ?_, ?_⟩
        · exact MvPolynomial.mem_support_iff.mpr hne
        · exact Prod.ext rfl rfl
    let lowFinset : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
      activeFinset.filter (fun p => headWt η Λ₀ p.1 p.2 < 1)
    let bound : (Fin n → ℕ) × (Fin n → ℕ) → ℝ :=
      fun p => (tailDeg η p.1 p.2 : ℝ) / (1 - headWt η Λ₀ p.1 p.2)
    by_cases hlow : lowFinset.Nonempty
    · right
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image lowFinset bound hlow
      let α₀ : Fin n → ℕ := p₀.1
      let β₀ : Fin n → ℕ := p₀.2
      let lamStar : ℝ := bound p₀
      have hp₀_act : ∃ θ : Cn N, Poly.zcoeff (Poly.slice r θ) α₀ β₀ ≠ 0 :=
        (hmem_active p₀).mp (Finset.mem_filter.mp hp₀_mem).1
      have hp₀_param : ∃ γ δ : Fin N → ℕ, Poly.zcoeffParam r α₀ β₀ γ δ ≠ 0 :=
        (exists_zcoeff_slice_ne_zero_iff r α₀ β₀).mp hp₀_act
      have hA₀_lt : headWt η Λ₀ α₀ β₀ < 1 := (Finset.mem_filter.mp hp₀_mem).2
      obtain ⟨hb₀_pos, hμ₀_le, hiff₀⟩ := (step2 hp₀_act).2.2 hA₀_lt
      have hJ_eq : J = Set.Icc μ₀ lamStar := by
        ext μ
        change (μ₀ ≤ μ ∧ ∀ θ : Cn N, paramSlice (Poly.toFnParam r) θ ∈ Aclass (recipMu μ) 1) ↔
          μ₀ ≤ μ ∧ μ ≤ lamStar
        constructor
        · rintro ⟨hμ, hA⟩
          exact ⟨hμ, (hiff₀ hμ).mp ((step1 hμ).mp hA α₀ β₀ hp₀_act)⟩
        · rintro ⟨hμ, hle⟩
          refine ⟨hμ, (step1 hμ).mpr fun α β hact => ?_⟩
          by_cases hA_lt : headWt η Λ₀ α β < 1
          · have hp_mem : (α, β) ∈ lowFinset :=
              Finset.mem_filter.mpr ⟨(hmem_active (α, β)).mpr hact, hA_lt⟩
            exact (((step2 hact).2.2 hA_lt).2.2 hμ).mpr (le_trans hle (hp₀_min (α, β) hp_mem))
          · exact (step2 hact).2.1 (not_lt.mp hA_lt) hμ
      have hwt1 : headWt η Λ₀ α₀ β₀ + (tailDeg η α₀ β₀ : ℝ) / lamStar = 1 := by
        have hsub_ne : 1 - headWt η Λ₀ α₀ β₀ ≠ 0 := ne_of_gt (sub_pos.mpr hA₀_lt)
        have hlam_ne : lamStar ≠ 0 := ne_of_gt (lt_of_lt_of_le hμ₀_pos hμ₀_le)
        have hmul : (tailDeg η α₀ β₀ : ℝ) = (1 - headWt η Λ₀ α₀ β₀) * lamStar := by
          dsimp [lamStar, bound, α₀, β₀]
          rw [mul_comm]
          exact (div_mul_cancel₀ _ hsub_ne).symm
        have hdiv : (tailDeg η α₀ β₀ : ℝ) / lamStar = 1 - headWt η Λ₀ α₀ β₀ := by
          rw [hmul, mul_div_cancel_right₀ _ hlam_ne]
        linarith
      exact ⟨lamStar, α₀, β₀, hμ₀_le, hJ_eq, hp₀_act, hp₀_param, hb₀_pos, hwt1⟩
    · left
      ext μ
      change (μ₀ ≤ μ ∧ ∀ θ : Cn N, paramSlice (Poly.toFnParam r) θ ∈ Aclass (recipMu μ) 1) ↔
        μ₀ ≤ μ
      rw [and_iff_left_iff_imp]
      intro hμ
      refine (step1 hμ).mpr fun α β hact => ?_
      have hnot_lt : ¬ headWt η Λ₀ α β < 1 := by
        intro hlt
        exact hlow ⟨(α, β), Finset.mem_filter.mpr ⟨(hmem_active (α, β)).mpr hact, hlt⟩⟩
      exact (step2 hact).2.1 (not_lt.mp hnot_lt) hμ
  have step4 : ∀ (lamStar : ℝ) (α₀ β₀ : Fin n → ℕ),
      μ₀ ≤ lamStar →
      1 ≤ tailDeg η α₀ β₀ →
      headWt η Λ₀ α₀ β₀ + (tailDeg η α₀ β₀ : ℝ) / lamStar = 1 →
      ∃ Λstar : Weight n,
        IsTailReplacedWeight η Λ₀ lamStar Λstar ∧
        Λstar.InGammaNV (η + 1) ∧
        wt Λstar.recip α₀ β₀ = 1 := by
    intro lamStar α₀ β₀ hμ₀_le hb₀_pos hwt1
    let Λstar : Weight n := mkTailWeight hη1 hηn hfin (le_trans hμ₀ hμ₀_le) hb₀_pos hwt1
    have htail : IsTailReplacedWeight η Λ₀ lamStar Λstar := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · change (if i.val < η then Λ₀ i else (lamStar : WithTop ℝ)) = Λ₀ i
        simp only [hi, ↓reduceIte]
      · change (if i.val < η then Λ₀ i else (lamStar : WithTop ℝ)) = (lamStar : WithTop ℝ)
        have hnot : ¬ i.val < η := not_lt.mpr hi
        simp only [hnot, ↓reduceIte]
    have hrecip_eq : Λstar.recip = recipMu lamStar := by
      funext i
      change wtRecip (if i.val < η then Λ₀ i else (lamStar : WithTop ℝ)) =
        if i.val < η then Λ₀.recip i else lamStar⁻¹
      by_cases hi : i.val < η <;> simp [hi, Weight.recip]
    have hwt_star : wt Λstar.recip α₀ β₀ = 1 := by
      rw [hrecip_eq, wt_recipMu_eq η Λ₀ lamStar α₀ β₀, hwt1]
    exact ⟨Λstar, htail, htail.inGammaNV, hwt_star⟩
  rcases step3 with hIci | ⟨lamStar, α₀, β₀, hμ₀_le, hJ_eq, hp₀_act, hp₀_param, hb₀_pos, hwt1⟩
  · exact Or.inl hIci
  · obtain ⟨Λstar, htail, hNV, hwt_star⟩ := step4 lamStar α₀ β₀ hμ₀_le hb₀_pos hwt1
    exact Or.inr ⟨lamStar, Λstar, hμ₀_le, hJ_eq, htail, hNV,
      α₀, β₀, hp₀_act, hp₀_param, hb₀_pos, hwt_star⟩

end Catlin.C84.W2
