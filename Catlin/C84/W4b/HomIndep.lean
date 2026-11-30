import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.Cited.PolyCoeff

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

private noncomputable def wtU {m a : ℕ} (μ : Fin m → ℝ) (α' β' : Fin (m + a) → ℕ) : ℝ :=
  wt (fun i : Fin m => (μ i)⁻¹) (fun i => α' (Fin.castAdd a i)) (fun i => β' (Fin.castAdd a i))

private def degX {m a : ℕ} (α' β' : Fin (m + a) → ℕ) : ℕ :=
  ∑ j : Fin a, (α' (Fin.natAdd m j) + β' (Fin.natAdd m j))

private def degY {q : ℕ} (γ δ : Fin q → ℕ) : ℕ :=
  ∑ l : Fin q, (γ l + δ l)

private def packIdx {n N : ℕ} (α' : Fin n → ℕ) (γ : Fin N → ℕ) : Fin (n + N) → ℕ :=
  fun k => if hk : k.val < n then α' ⟨k.val, hk⟩
    else γ ⟨k.val - n, by have := k.isLt; omega⟩

private theorem packIdx_castAdd {n N : ℕ} (α' : Fin n → ℕ) (γ : Fin N → ℕ) (j : Fin n) :
    packIdx α' γ (Fin.castAdd N j) = α' j := by
  unfold packIdx
  simp

private theorem packIdx_natAdd {n N : ℕ} (α' : Fin n → ℕ) (γ : Fin N → ℕ) (l : Fin N) :
    packIdx α' γ (Fin.natAdd n l) = γ l := by
  unfold packIdx
  simp

private theorem packIdx_split {n N : ℕ} (A : Fin (n + N) → ℕ) :
    packIdx (fun j : Fin n => A (Fin.castAdd N j)) (fun l : Fin N => A (Fin.natAdd n l)) = A := by
  funext k
  unfold packIdx
  split_ifs with hk
  · exact congrArg A (Fin.ext rfl)
  · exact congrArg A (Fin.ext (by simp; omega))

private theorem zcoeff_renameParam {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α' β' : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeff (Poly.renameParam p) (packIdx α' γ) (packIdx β' δ) =
      Poly.zcoeffParam p α' β' γ δ := by
  let e : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) ≃ Fin (n + N) ⊕ Fin (n + N) :=
    Equiv.sumCongr finSumFinEquiv finSumFinEquiv
  have hmap : (Poly.biIdx (Sum.elim α' γ) (Sum.elim β' δ)).mapDomain e =
      Poly.biIdx (packIdx α' γ) (packIdx β' δ) := by
    ext t
    obtain ⟨s, rfl⟩ := e.surjective t
    rw [Finsupp.mapDomain_equiv_apply, e.symm_apply_apply]
    rcases s with (j | l) | (j | l)
    · simp [e, Poly.biIdx_inl, packIdx_castAdd]
    · simp [e, Poly.biIdx_inl, packIdx_natAdd]
    · simp [e, Poly.biIdx_inr, packIdx_castAdd]
    · simp [e, Poly.biIdx_inr, packIdx_natAdd]
  change (MvPolynomial.rename e p).coeff (Poly.biIdx (packIdx α' γ) (packIdx β' δ)) =
    p.coeff (Poly.biIdx (Sum.elim α' γ) (Sum.elim β' δ))
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain e e.injective]

private theorem wt_split_full {m a q : ℕ} (μ : Fin m → ℝ) (ε : ℝ)
    (α' β' : Fin (m + a) → ℕ) (γ δ : Fin q → ℕ) :
    wt (fun k : Fin (m + a + q) => if hk : k.val < m then (μ ⟨k.val, hk⟩)⁻¹ else ε⁻¹)
        (packIdx α' γ) (packIdx β' δ) =
      wtU μ α' β' + ((degX α' β' + degY γ δ : ℕ) : ℝ) / ε := by
  unfold wtU degX degY
  unfold wt
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : (∑ i : Fin m,
      ((packIdx α' γ (Fin.castAdd q (Fin.castAdd a i)) : ℝ) +
        (packIdx β' δ (Fin.castAdd q (Fin.castAdd a i)) : ℝ)) *
        (if hk : (Fin.castAdd q (Fin.castAdd a i)).val < m then (μ ⟨_, hk⟩)⁻¹ else ε⁻¹)) =
      ∑ i : Fin m, ((α' (Fin.castAdd a i) : ℝ) + (β' (Fin.castAdd a i) : ℝ)) * (μ i)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [packIdx_castAdd, packIdx_castAdd]
    split_ifs with hk
    · rfl
    · exfalso; apply hk; simp
  have h2 : (∑ j : Fin a,
      ((packIdx α' γ (Fin.castAdd q (Fin.natAdd m j)) : ℝ) +
        (packIdx β' δ (Fin.castAdd q (Fin.natAdd m j)) : ℝ)) *
        (if hk : (Fin.castAdd q (Fin.natAdd m j)).val < m then (μ ⟨_, hk⟩)⁻¹ else ε⁻¹)) =
      (∑ j : Fin a, ((α' (Fin.natAdd m j) : ℝ) + (β' (Fin.natAdd m j) : ℝ))) * ε⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [packIdx_castAdd, packIdx_castAdd]
    split_ifs with hk
    · exfalso; simp at hk
    · rfl
  have h3 : (∑ l : Fin q,
      ((packIdx α' γ (Fin.natAdd (m + a) l) : ℝ) +
        (packIdx β' δ (Fin.natAdd (m + a) l) : ℝ)) *
        (if hk : (Fin.natAdd (m + a) l).val < m then (μ ⟨_, hk⟩)⁻¹ else ε⁻¹)) =
      (∑ l : Fin q, ((γ l : ℝ) + (δ l : ℝ))) * ε⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [packIdx_natAdd, packIdx_natAdd]
    split_ifs with hk
    · exfalso; simp at hk; omega
    · rfl
  rw [h1, h2, h3, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_add, div_eq_mul_inv]
  ring

private theorem wt_split_slice {m a : ℕ} (μ : Fin m → ℝ) (lam : ℝ) (α' β' : Fin (m + a) → ℕ) :
    wt (fun k : Fin (m + a) => if hk : k.val < m then (μ ⟨k.val, hk⟩)⁻¹ else lam⁻¹) α' β' =
      wtU μ α' β' + (degX α' β' : ℝ) / lam := by
  unfold wtU degX
  unfold wt
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin m,
      ((α' (Fin.castAdd a i) : ℝ) + (β' (Fin.castAdd a i) : ℝ)) *
        (if hk : (Fin.castAdd a i).val < m then (μ ⟨_, hk⟩)⁻¹ else lam⁻¹)) =
      ∑ i : Fin m, ((α' (Fin.castAdd a i) : ℝ) + (β' (Fin.castAdd a i) : ℝ)) * (μ i)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hk
    · rfl
    · exfalso; apply hk; simp
  have h2 : (∑ j : Fin a,
      ((α' (Fin.natAdd m j) : ℝ) + (β' (Fin.natAdd m j) : ℝ)) *
        (if hk : (Fin.natAdd m j).val < m then (μ ⟨_, hk⟩)⁻¹ else lam⁻¹)) =
      (∑ j : Fin a, ((α' (Fin.natAdd m j) : ℝ) + (β' (Fin.natAdd m j) : ℝ))) * lam⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hk
    · exfalso; simp at hk
    · rfl
  rw [h1, h2, Nat.cast_sum]
  simp only [Nat.cast_add, div_eq_mul_inv]

/-- [c84:aux:W4-hom-indep] A weighted-homogeneous polynomial `F(u, x, y)` in
`ℋ(t; (μ_1, …, μ_m, ε, …, ε))` whose `(u, x)`-slices lie in `𝒜(t; (μ_1, …, μ_m, λ, …, λ))` for all
`y ∈ ℂ^q` and all `λ` in an unbounded subset `S ⊆ (0, ∞)` is independent of `(x, y)`. -/
theorem homIndep {m a q : ℕ} {μ : Fin m → ℝ} (hμ : ∀ i : Fin m, 0 < μ i)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (F : Poly (Fin (m + a + q)))
    (hF : F ∈ Hclass (fun k : Fin (m + a + q) =>
      if hk : k.val < m then (μ ⟨k.val, hk⟩)⁻¹ else ε⁻¹) t)
    {S : Set ℝ} (hS_pos : S ⊆ Set.Ioi (0 : ℝ)) (hS_unbdd : ¬ BddAbove S)
    (hslice : ∀ (y : Cn q) (lam : ℝ), lam ∈ S →
      (fun ux : Cn (m + a) =>
        Poly.toFn F (Cn.mk fun k : Fin (m + a + q) =>
          if hk : k.val < m + a then ux ⟨k.val, hk⟩
          else y ⟨k.val - (m + a), by have := k.isLt; omega⟩)) ∈
        Aclass (fun k : Fin (m + a) =>
          if hk : k.val < m then (μ ⟨k.val, hk⟩)⁻¹ else lam⁻¹) t) :
    let join3 : Cn m → Cn a → Cn q → Cn (m + a + q) := fun u x y =>
      Cn.mk fun k : Fin (m + a + q) =>
        if hk1 : k.val < m then u ⟨k.val, hk1⟩
        else if hk2 : k.val < m + a then x ⟨k.val - m, by omega⟩
        else y ⟨k.val - (m + a), by have := k.isLt; omega⟩
    ∀ (u : Cn m) (x : Cn a) (y : Cn q),
      Poly.toFn F (join3 u x y) = Poly.toFn F (join3 u 0 0) := by
  let _ := hμ
  intro join3 u x y
  let p : Poly (Fin (m + a) ⊕ Fin q) := Poly.renameParam.symm F
  have hF_eq : Poly.renameParam p = F := Poly.renameParam.apply_symm_apply F
  let Q : (Fin (m + a) → ℕ) → (Fin (m + a) → ℕ) → Poly (Fin q) :=
    Catlin.Cited.polyCoeffSlice p
  -- Step 1: Weighted homogeneity of F and definition of Q_{αβab}(y)
  have step1 :
      (∀ (α' β' : Fin (m + a) → ℕ) (γ δ : Fin q → ℕ),
        Poly.zcoeffParam p α' β' γ δ ≠ 0 →
          wtU μ α' β' + ((degX α' β' + degY γ δ : ℕ) : ℝ) / ε = t) ∧
      (∀ (α' β' : Fin (m + a) → ℕ) (γ δ : Fin q → ℕ),
        Poly.zcoeff (Q α' β') γ δ = Poly.zcoeffParam p α' β' γ δ) := by
    refine ⟨fun α' β' γ δ hc => ?_, fun α' β' γ δ => Catlin.Cited.zcoeff_polyCoeffSlice p α' β' γ δ⟩
    rw [← zcoeff_renameParam, hF_eq] at hc
    rw [← wt_split_full μ ε α' β' γ δ]
    exact mem_Hclass_iff.mp hF (packIdx α' γ) (packIdx β' δ) hc
  -- Step 2: Taylor / Wirtinger coefficient of F(·, ·, y) at (α, β, a, b) is α!β!a!b! Q_{αβab}(y)
  have step2 :
      ∀ (y' : Cn q) (α' β' : Fin (m + a) → ℕ),
        wirt α' β' (paramSlice (Poly.toFnParam p) y') 0 =
          Poly.toFn (Q α' β') y' * ((midxFact α' : ℂ) * (midxFact β' : ℂ)) :=
    fun y' α' β' => Catlin.Cited.polyCoeff_wirt_paramSlice_zero p α' β' y'
  have hslice_eq : ∀ y' : Cn q,
      paramSlice (Poly.toFnParam p) y' =
        (fun ux : Cn (m + a) =>
          Poly.toFn F (Cn.mk fun k : Fin (m + a + q) =>
            if hk : k.val < m + a then ux ⟨k.val, hk⟩
            else y' ⟨k.val - (m + a), by have := k.isLt; omega⟩)) := by
    intro y'
    funext ux
    have hpt : paramEquiv (ux, y') = Cn.mk fun k : Fin (m + a + q) =>
        if hk : k.val < m + a then ux ⟨k.val, hk⟩
        else y' ⟨k.val - (m + a), by have := k.isLt; omega⟩ := by
      apply Cn.ext
      intro k
      by_cases hk : k.val < m + a
      · have hk_eq : k = Fin.castAdd q ⟨k.val, hk⟩ := Fin.ext rfl
        rw [hk_eq, paramEquiv_apply_castAdd]
        simp [hk]
      · have hk_eq : k = Fin.natAdd (m + a) ⟨k.val - (m + a), by have := k.isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hk_eq, paramEquiv_apply_natAdd]
        simp
    rw [← hpt, paramSlice_apply, ← hF_eq, Poly.toFn_renameParam]
  -- Step 3: If wt_μ(α, β) < t, then Q_{αβab} ≡ 0 and all c_{αβabγδ} = 0
  have step3 :
      ∀ (α' β' : Fin (m + a) → ℕ),
        wtU μ α' β' < t →
          Q α' β' = 0 ∧ ∀ (γ δ : Fin q → ℕ), Poly.zcoeffParam p α' β' γ δ = 0 := by
    intro α' β' hwt
    obtain ⟨lam, hlamS, hMlt⟩ := not_bddAbove_iff.mp hS_unbdd ((degX α' β' : ℝ) / (t - wtU μ α' β'))
    have hlam_pos : 0 < lam := hS_pos hlamS
    have hsub_pos : 0 < t - wtU μ α' β' := sub_pos.mpr hwt
    have hmul : (degX α' β' : ℝ) < lam * (t - wtU μ α' β') := (div_lt_iff₀ hsub_pos).mp hMlt
    have hdiv : (degX α' β' : ℝ) / lam < t - wtU μ α' β' :=
      (div_lt_iff₀ hlam_pos).mpr (by linarith)
    let wLam : Fin (m + a) → ℝ := fun k => if hk : k.val < m then (μ ⟨k.val, hk⟩)⁻¹ else lam⁻¹
    have hwt_lam : wt wLam α' β' < t := by
      rw [wt_split_slice]
      linarith
    have hwirt0 : ∀ y' : Cn q, wirt α' β' (paramSlice (Poly.toFnParam p) y') 0 = 0 := by
      intro y'
      have hs := hslice y' lam hlamS
      rw [← hslice_eq y'] at hs
      exact hs.2 α' β' hwt_lam
    have hQ0 : Q α' β' = 0 := by
      rw [← Poly.toFn_eq_zero_iff]
      funext y'
      have h2 := step2 y' α' β'
      rw [hwirt0 y'] at h2
      have hfa : (midxFact α' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α').ne'
      have hfb : (midxFact β' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos β').ne'
      exact (mul_eq_zero.mp h2.symm).resolve_right (mul_ne_zero hfa hfb)
    refine ⟨hQ0, fun γ δ => ?_⟩
    rw [← step1.2 α' β' γ δ, hQ0, Poly.zcoeff_zero]
  -- Step 4: Any coefficient with (a, b, γ, δ) ≠ 0 vanishes, so F depends only on u
  have step4 :
      ∀ (A B : Fin (m + a + q) → ℕ),
        (∃ k : Fin (m + a + q), m ≤ k.val ∧ (A k ≠ 0 ∨ B k ≠ 0)) →
          Poly.zcoeff F A B = 0 := by
    intro A B ⟨k, hkm, hk_ne⟩
    let α' : Fin (m + a) → ℕ := fun j => A (Fin.castAdd q j)
    let β' : Fin (m + a) → ℕ := fun j => B (Fin.castAdd q j)
    let γ : Fin q → ℕ := fun l => A (Fin.natAdd (m + a) l)
    let δ : Fin q → ℕ := fun l => B (Fin.natAdd (m + a) l)
    have hcoeff_eq : Poly.zcoeff F A B = Poly.zcoeffParam p α' β' γ δ := by
      rw [← hF_eq, ← packIdx_split A, ← packIdx_split B]
      exact zcoeff_renameParam p α' β' γ δ
    rw [hcoeff_eq]
    by_contra hc
    have hdeg_pos : 0 < degX α' β' + degY γ δ := by
      by_cases hkma : k.val < m + a
      · let j : Fin a := ⟨k.val - m, by omega⟩
        have hj : Fin.castAdd q (Fin.natAdd m j) = k := Fin.ext (by simp [j]; omega)
        have hj_pos : 0 < α' (Fin.natAdd m j) + β' (Fin.natAdd m j) := by
          dsimp [α', β']
          rw [hj]
          omega
        have hle : α' (Fin.natAdd m j) + β' (Fin.natAdd m j) ≤ degX α' β' := by
          dsimp [degX]
          exact Finset.single_le_sum (f := fun j => α' (Fin.natAdd m j) + β' (Fin.natAdd m j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      · let l : Fin q := ⟨k.val - (m + a), by have := k.isLt; omega⟩
        have hl : Fin.natAdd (m + a) l = k := Fin.ext (by simp [l]; omega)
        have hl_pos : 0 < γ l + δ l := by
          dsimp [γ, δ]
          rw [hl]
          omega
        have hle : γ l + δ l ≤ degY γ δ := by
          dsimp [degY]
          exact Finset.single_le_sum (f := fun l => γ l + δ l) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l)
        omega
    have hdiv_pos : 0 < ((degX α' β' + degY γ δ : ℕ) : ℝ) / ε :=
      div_pos (Nat.cast_pos.mpr hdeg_pos) hε
    have hwt_lt : wtU μ α' β' < t := by
      have h1 := step1.1 α' β' γ δ hc
      linarith
    exact hc ((step3 α' β' hwt_lt).2 γ δ)
  -- Conclusion: only monomials u^α ū^β occur, so F(join3 u x y) = F(join3 u 0 0)
  simp only [Poly.toFn, Poly.zeval]
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [MvPolynomial.eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun s hs => ?_
  have hd_ne : F.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hs_ne : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  let A : Fin (m + a + q) → ℕ := fun k => d (Sum.inl k)
  let B : Fin (m + a + q) → ℕ := fun k => d (Sum.inr k)
  have hz_ne : Poly.zcoeff F A B ≠ 0 := by
    rw [Poly.zcoeff, Poly.biIdx_surj]
    exact hd_ne
  rcases s with k | k
  · have hkm : k.val < m := by
      by_contra hnot
      exact hz_ne (step4 A B ⟨k, Nat.le_of_not_lt hnot, Or.inl hs_ne⟩)
    simp only [Sum.elim_inl, join3]
    simp [hkm]
  · have hkm : k.val < m := by
      by_contra hnot
      exact hz_ne (step4 A B ⟨k, Nat.le_of_not_lt hnot, Or.inr hs_ne⟩)
    simp only [Sum.elim_inr, join3]
    simp [hkm]

end Catlin.C84.W4
