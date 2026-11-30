import Mathlib
import Catlin.C84.W1a.Weight

set_option autoImplicit false

open Catlin

namespace Catlin.C84.Weight

/-- [c84:aux:W1-Gamma-discrete] For any finite weight prefix `λ₁ ≤ ⋯ ≤ λ_{k-1} < ∞`, the set of
admissible finite entries `λ` at index `k` in `[1, T]` is finite for every real `T`. -/
theorem discrete {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkn : k - 1 ≤ n) (Λ : Weight n)
    (hfin : ∀ j : Fin n, j.val < k - 1 → Λ j < ⊤) (T : ℝ) :
    ({lam : ℝ |
        (if hk1 : k = 1 then (1 : WithTop ℝ)
         else Λ ⟨k - 2, Nat.lt_of_lt_of_le (by omega) hkn⟩) ≤ (lam : WithTop ℝ) ∧
        ∃ a : Fin k → ℕ,
          1 ≤ a ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ∧
          (∑ j : Fin k,
            (a j : ℝ) * wtRecip
              (if hj : j.val < k - 1 then Λ ⟨j.val, Nat.lt_of_lt_of_le hj hkn⟩
               else (lam : WithTop ℝ))) = 1} ∩
      Set.Icc 1 T).Finite := by
  let Ak : Set ℝ :=
    {lam : ℝ |
      (if hk1 : k = 1 then (1 : WithTop ℝ)
       else Λ ⟨k - 2, Nat.lt_of_lt_of_le (by omega) hkn⟩) ≤ (lam : WithTop ℝ) ∧
      ∃ a : Fin k → ℕ,
        1 ≤ a ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ∧
        (∑ j : Fin k,
          (a j : ℝ) * wtRecip
            (if hj : j.val < k - 1 then Λ ⟨j.val, Nat.lt_of_lt_of_le hj hkn⟩
             else (lam : WithTop ℝ))) = 1}
  change (Ak ∩ Set.Icc 1 T).Finite
  let idxPrev : Fin (k - 1) → Fin n := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩
  let lamPrev : Fin (k - 1) → ℝ := fun j => Λ.toRealTuple (idxPrev j)
  let sOf : (Fin (k - 1) → ℕ) → ℝ := fun b => 1 - ∑ j : Fin (k - 1), (b j : ℝ) / lamPrev j
  let S : Set ℝ :=
    {s : ℝ | ∃ b : Fin (k - 1) → ℕ, (∀ j : Fin (k - 1), (b j : ℝ) < lamPrev j) ∧ s = sOf b} ∩
      Set.Ioc 0 1
  have hne_top : ∀ j : Fin (k - 1), Λ (idxPrev j) ≠ ⊤ :=
    fun j => ne_of_lt (hfin (idxPrev j) j.isLt)
  have hlamPrev_pos : ∀ j : Fin (k - 1), 0 < lamPrev j :=
    fun j => lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (hne_top j))
  have hlamPrev_inv : ∀ j : Fin (k - 1), (lamPrev j)⁻¹ = wtRecip (Λ (idxPrev j)) := fun j => by
    change ((wtRecip (Λ (idxPrev j)))⁻¹)⁻¹ = wtRecip (Λ (idxPrev j))
    exact inv_inv _
  -- Step 1: express λ ∈ A_k as a_k / s with a_k ≥ 1 and s = 1 - ∑_{j < k} a_j / λ_j > 0.
  have step1 : ∀ lam ∈ Ak, ∃ (b : Fin (k - 1) → ℕ) (ak : ℕ),
      1 ≤ ak ∧ 0 < sOf b ∧ lam = (ak : ℝ) / sOf b := by
    intro lam hlam
    rcases hlam with ⟨hlam_ge, a, hak1, hsum⟩
    have hlam1 : 1 ≤ lam := by
      by_cases hk1 : k = 1
      · simp only [hk1, ↓reduceDIte] at hlam_ge
        exact WithTop.coe_le_coe.mp (show ((1 : ℝ) : WithTop ℝ) ≤ (lam : WithTop ℝ) from hlam_ge)
      · simp only [hk1, ↓reduceDIte] at hlam_ge
        have h1_le : ((1 : ℝ) : WithTop ℝ) ≤ (lam : WithTop ℝ) :=
          le_trans (Λ.one_le ⟨k - 2, Nat.lt_of_lt_of_le (by omega) hkn⟩) hlam_ge
        exact WithTop.coe_le_coe.mp h1_le
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    let lastK : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    let b : Fin (k - 1) → ℕ := fun m => a ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.sub_le k 1)⟩
    let ak : ℕ := a lastK
    let term : Fin k → ℝ := fun j =>
      (a j : ℝ) * wtRecip
        (if hj : j.val < k - 1 then Λ ⟨j.val, Nat.lt_of_lt_of_le hj hkn⟩
         else (lam : WithTop ℝ))
    have hsum' : (∑ j ∈ Finset.univ.erase lastK, term j) + term lastK = 1 := by
      rw [Finset.sum_erase_add Finset.univ term (Finset.mem_univ lastK)]
      exact hsum
    have hlast_term : term lastK = (ak : ℝ) * lam⁻¹ := by
      simp [term, ak, lastK]
    have hprev_sum :
        (∑ j ∈ Finset.univ.erase lastK, term j) = ∑ m : Fin (k - 1), (b m : ℝ) / lamPrev m := by
      symm
      refine Finset.sum_bij (fun m _ => ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.sub_le k 1)⟩)
        ?_ ?_ ?_ ?_
      · intro m _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hval : m.val = k - 1 := congrArg (fun x : Fin k => x.val) heq
        exact absurd hval (ne_of_lt m.isLt)
      · intro m₁ _ m₂ _ heq
        exact Fin.ext (congrArg (fun x : Fin k => x.val) heq)
      · intro j hj
        have hj_ne : j ≠ lastK := (Finset.mem_erase.mp hj).1
        have hj_val_ne : j.val ≠ k - 1 := fun hv => hj_ne (Fin.ext hv)
        have hj_lt : j.val < k - 1 := by
          have hjk : j.val < k := j.isLt
          omega
        exact ⟨⟨j.val, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro m _
        dsimp [term, b]
        simp only [m.isLt, ↓reduceDIte, div_eq_mul_inv, hlamPrev_inv m]
        rfl
    rw [hprev_sum, hlast_term] at hsum'
    have hs_eq : sOf b = (ak : ℝ) * lam⁻¹ := by
      dsimp [sOf]
      linarith
    have hs_pos : 0 < sOf b := by
      rw [hs_eq]
      exact mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hak1))
        (inv_pos.mpr hlam_pos)
    have hlam_eq : lam = (ak : ℝ) / sOf b := by
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      have hs_ne : sOf b ≠ 0 := ne_of_gt hs_pos
      have hmul : lam * sOf b = (ak : ℝ) := by
        rw [hs_eq, ← mul_assoc, mul_comm lam (ak : ℝ), mul_assoc, mul_inv_cancel₀ hlam_ne, mul_one]
      exact (eq_div_iff hs_ne).mpr hmul
    exact ⟨b, ak, hak1, hs_pos, hlam_eq⟩
  -- Step 2: each a_j < λ_j when s > 0, so s ∈ S and S is finite.
  have step2 : (∀ b : Fin (k - 1) → ℕ, 0 < sOf b → sOf b ∈ S) ∧ S.Finite := by
    constructor
    · intro b hs_pos
      have hterm_nonneg : ∀ j : Fin (k - 1), 0 ≤ (b j : ℝ) / lamPrev j := fun j =>
        div_nonneg (Nat.cast_nonneg _) (le_of_lt (hlamPrev_pos j))
      have hsum_nonneg : 0 ≤ ∑ j : Fin (k - 1), (b j : ℝ) / lamPrev j :=
        Finset.sum_nonneg fun j _ => hterm_nonneg j
      have hsum_lt_one : (∑ j : Fin (k - 1), (b j : ℝ) / lamPrev j) < 1 := by
        dsimp [sOf] at hs_pos
        linarith
      have hs_le_one : sOf b ≤ 1 := by
        dsimp [sOf]
        linarith
      have hbj_lt : ∀ j : Fin (k - 1), (b j : ℝ) < lamPrev j := by
        intro j
        have hle : (b j : ℝ) / lamPrev j ≤ ∑ i : Fin (k - 1), (b i : ℝ) / lamPrev i :=
          Finset.single_le_sum (fun i _ => hterm_nonneg i) (Finset.mem_univ j)
        have hlt : (b j : ℝ) * (lamPrev j)⁻¹ < 1 := by
          rw [← div_eq_mul_inv]
          exact lt_of_le_of_lt hle hsum_lt_one
        have hmul := mul_lt_mul_of_pos_right hlt (hlamPrev_pos j)
        rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt (hlamPrev_pos j)), mul_one, one_mul] at hmul
      exact ⟨⟨b, hbj_lt, rfl⟩, ⟨hs_pos, hs_le_one⟩⟩
    · let boxB : Set (Fin (k - 1) → ℕ) :=
        Set.pi Set.univ fun j => Set.Iic (Nat.floor (lamPrev j))
      have hboxB_fin : boxB.Finite :=
        Set.Finite.pi fun j => Set.finite_le_nat _
      refine (hboxB_fin.image sOf).subset ?_
      rintro s ⟨⟨b, hbj_lt, rfl⟩, _⟩
      refine ⟨b, ?_, rfl⟩
      intro j _
      exact Nat.le_floor (le_of_lt (hbj_lt j))
  -- Step 3: if moreover 1 ≤ λ ≤ T and s ∈ S, then a_k = λ s ≤ T.
  have step3 : ∀ {lam : ℝ} {ak : ℕ} {s : ℝ},
      1 ≤ lam → lam ≤ T → s ∈ S → lam = (ak : ℝ) / s → (ak : ℝ) ≤ T := by
    intro lam ak s hlam1 hlamT hsS hlam_eq
    have hs_pos : 0 < s := hsS.2.1
    have hs_le1 : s ≤ 1 := hsS.2.2
    have hak_eq : lam * s = (ak : ℝ) := (eq_div_iff (ne_of_gt hs_pos)).mp hlam_eq
    calc (ak : ℝ) = lam * s := hak_eq.symm
      _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hs_le1 (by linarith)
      _ = lam := mul_one lam
      _ ≤ T := hlamT
  -- Step 4: A_k ∩ [1, T] ⊆ {a / s : a ∈ {1, …, ⌊T⌋}, s ∈ S}, which is finite.
  have step4 : Ak ∩ Set.Icc 1 T ⊆
      (fun p : ℕ × ℝ => (p.1 : ℝ) / p.2) '' (Set.Icc 1 (Nat.floor T) ×ˢ S) := by
    rintro lam ⟨hlamA, hlam1, hlamT⟩
    obtain ⟨b, ak, hak1, hs_pos, hlam_eq⟩ := step1 lam hlamA
    have hs_mem : sOf b ∈ S := step2.1 b hs_pos
    have hak_le_T : (ak : ℝ) ≤ T := step3 hlam1 hlamT hs_mem hlam_eq
    exact ⟨(ak, sOf b), ⟨⟨hak1, Nat.le_floor hak_le_T⟩, hs_mem⟩, hlam_eq.symm⟩
  exact (((Set.finite_Icc 1 (Nat.floor T)).prod step2.2).image
    (fun p : ℕ × ℝ => (p.1 : ℝ) / p.2)).subset step4

end Catlin.C84.Weight
