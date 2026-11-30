import Mathlib
import Catlin.C84.W1a.Weight
import Catlin.C84.W1a.WeightDiscrete

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- Subset of `D` agreeing with `m` on all indices `< s`. -/
private def dPref {n : ℕ} (D : Set (Weight n)) (m : Fin n → WithTop ℝ) (s : ℕ) :
    Set (Weight n) :=
  {Λ ∈ D | ∀ j : Fin n, j.val < s → Λ j = m j}

/-- Values at index `idx` of weights in `dPref D m idx.val`. -/
private def vSet {n : ℕ} (D : Set (Weight n)) (m : Fin n → WithTop ℝ) (idx : Fin n) :
    Set (WithTop ℝ) :=
  (fun Λ : Weight n => Λ idx) '' dPref D m idx.val

open Classical in
/-- Iterative prefix construction of `m_1, …, m_n` over `s = 0, …, n`. -/
private noncomputable def multitypeSeq {n : ℕ} (D : Set (Weight n)) :
    ℕ → Fin n → WithTop ℝ
  | 0 => fun _ => ⊤
  | s + 1 =>
    let prev := multitypeSeq D s
    if hs : s < n then
      let idx : Fin n := ⟨s, hs⟩
      let Vs := vSet D prev idx
      let val : WithTop ℝ :=
        if h : ∃ v : WithTop ℝ, IsGreatest Vs v ∧ v < ⊤ then Classical.choose h else ⊤
      Function.update prev idx val
    else prev

private theorem multitypeSeq_stable {n : ℕ} (D : Set (Weight n)) {s t : ℕ} {j : Fin n}
    (hjs : j.val < s) (hst : s ≤ t) :
    multitypeSeq D t j = multitypeSeq D s j := by
  classical
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · rfl
    · have ih' := ih (Nat.le_of_lt_succ hlt)
      by_cases ht : t < n
      · simp only [multitypeSeq, ht, ↓reduceDIte]
        have hne : j ≠ ⟨t, ht⟩ := by
          intro heq
          have : j.val = t := congrArg Fin.val heq
          omega
        rw [Function.update_of_ne hne, ih']
      · simp only [multitypeSeq, ht, ↓reduceDIte]
        exact ih'

/-- [c84:aux:W1-multitype-exists] Every nonempty subset of `Γ_n` admits a unique least upper bound
in `Γ_n`, with finite-entry attainment and unbounded-entry approach. -/
theorem multitypeExists {n : ℕ} {D : Set (Weight n)} (hD : D.Nonempty) :
    ∃ M : Weight n,
      IsLUB D M ∧
      (∀ M' : Weight n, IsLUB D M' → M' = M) ∧
      (∀ j : Fin n, M j < ⊤ → ∃ Λ ∈ D, ∀ i ≤ j, Λ i = M i) ∧
      (∀ j : Fin n,
        (∀ hj : 0 < j.val, M ⟨j.val - 1, by omega⟩ < ⊤) →
        ∀ T : ℝ, (T : WithTop ℝ) < M j →
          ∃ Λ ∈ D, (∀ i < j, Λ i = M i) ∧ (T : WithTop ℝ) < Λ j) := by
  classical
  let m : Fin n → WithTop ℝ := multitypeSeq D n
  -- Step 1: Construction of m_1, ..., m_n and prefix sets D_i, with characterizing step equation.
  have step1 : ∀ idx : Fin n,
      (m idx =
        if h : ∃ v : WithTop ℝ, IsGreatest (vSet D m idx) v ∧ v < ⊤
        then Classical.choose h else ⊤) ∧
      (m idx < ⊤ → IsGreatest (vSet D m idx) (m idx) ∧ (dPref D m (idx.val + 1)).Nonempty) := by
    intro idx
    have hs : idx.val < n := idx.isLt
    have hm_eq1 : m idx = multitypeSeq D (idx.val + 1) idx :=
      multitypeSeq_stable D (Nat.lt_succ_self idx.val) hs
    have hdPref_eq : dPref D (multitypeSeq D idx.val) idx.val = dPref D m idx.val := by
      ext Λ
      constructor
      · rintro ⟨hΛD, hpref⟩
        refine ⟨hΛD, fun j hj => ?_⟩
        rw [hpref j hj]
        exact (multitypeSeq_stable D hj (le_of_lt hs)).symm
      · rintro ⟨hΛD, hpref⟩
        refine ⟨hΛD, fun j hj => ?_⟩
        rw [hpref j hj]
        exact multitypeSeq_stable D hj (le_of_lt hs)
    have hvSet_eq : vSet D (multitypeSeq D idx.val) idx = vSet D m idx := by
      simp only [vSet, hdPref_eq]
    have hm_char : m idx =
        if h : ∃ v : WithTop ℝ, IsGreatest (vSet D m idx) v ∧ v < ⊤
        then Classical.choose h else ⊤ := by
      rw [hm_eq1]
      simp only [multitypeSeq, hs, ↓reduceDIte, Fin.eta, Function.update_self, hvSet_eq]
    refine ⟨hm_char, fun hm_lt => ?_⟩
    by_cases hex : ∃ v : WithTop ℝ, IsGreatest (vSet D m idx) v ∧ v < ⊤
    · have hm_choose : m idx = Classical.choose hex := by
        simp only [hm_char, hex, ↓reduceDIte]
      have hG : IsGreatest (vSet D m idx) (m idx) := hm_choose ▸ (Classical.choose_spec hex).1
      obtain ⟨Λ, hΛ_pref, hΛ_eq⟩ := hG.1
      refine ⟨hG, ⟨Λ, hΛ_pref.1, fun j hj => ?_⟩⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | hj_eq
      · exact hΛ_pref.2 j hj_lt
      · have hj_idx : j = idx := Fin.ext hj_eq
        rw [hj_idx]
        exact hΛ_eq
    · exfalso
      have hm_top : m idx = ⊤ := by
        simp only [hm_char, hex, ↓reduceDIte]
      exact (ne_of_lt hm_lt) hm_top
  -- Step 2: By Weight.discrete, whenever D_i is nonempty and V_i is bounded above by a real T,
  -- max V_i < ⊤ exists and D_{i+1} is nonempty.
  have step2 : ∀ idx : Fin n, (dPref D m idx.val).Nonempty →
      (∃ T : ℝ, ∀ Λ ∈ dPref D m idx.val, Λ idx ≤ (T : WithTop ℝ)) →
      m idx < ⊤ ∧ IsGreatest (vSet D m idx) (m idx) ∧ (dPref D m (idx.val + 1)).Nonempty := by
    intro idx hne ⟨T, hT⟩
    obtain ⟨Λ₀, hΛ₀⟩ := hne
    let k : ℕ := idx.val + 1
    have hk : 1 ≤ k := by omega
    have hkn : k - 1 ≤ n := by
      have := idx.isLt
      omega
    have hfin : ∀ j : Fin n, j.val < k - 1 → Λ₀ j < ⊤ := by
      intro j hj
      have hj_le : j ≤ idx := Fin.le_def.mpr (by omega)
      exact lt_of_le_of_lt (le_trans (Λ₀.mono hj_le) (hT Λ₀ hΛ₀)) (WithTop.coe_lt_top T)
    let Ak : Set ℝ :=
      {lam : ℝ |
        (if hk1 : k = 1 then (1 : WithTop ℝ)
         else Λ₀ ⟨k - 2, Nat.lt_of_lt_of_le (by omega) hkn⟩) ≤ (lam : WithTop ℝ) ∧
        ∃ a : Fin k → ℕ,
          1 ≤ a ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ∧
          (∑ j : Fin k,
            (a j : ℝ) * wtRecip
              (if hj : j.val < k - 1 then Λ₀ ⟨j.val, Nat.lt_of_lt_of_le hj hkn⟩
               else (lam : WithTop ℝ))) = 1}
    have hAk_fin : (Ak ∩ Set.Icc 1 T).Finite := Weight.discrete k hk hkn Λ₀ hfin T
    have hV_sub : vSet D m idx ⊆ (fun r : ℝ => (r : WithTop ℝ)) '' (Ak ∩ Set.Icc 1 T) := by
      rintro x ⟨Λ, hΛ, rfl⟩
      have hΛ_le : Λ idx ≤ (T : WithTop ℝ) := hT Λ hΛ
      have hΛ_ne : Λ idx ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hΛ_le (WithTop.coe_lt_top T))
      let lam : ℝ := Λ.toRealTuple idx
      have hlam_coe : (lam : WithTop ℝ) = Λ idx := Weight.coe_toRealTuple_of_ne_top Λ hΛ_ne
      have hlam_ge1 : 1 ≤ lam := Weight.one_le_toRealTuple Λ hΛ_ne
      have hlam_leT : lam ≤ T := WithTop.coe_le_coe.mp (hlam_coe.symm ▸ hΛ_le)
      have hlam_Ak : lam ∈ Ak := by
        refine ⟨?_, ?_⟩
        · by_cases hk1 : k = 1
          · simp only [hk1, ↓reduceDIte, hlam_coe]
            exact Λ.one_le idx
          · simp only [hk1, ↓reduceDIte, hlam_coe]
            let prev : Fin n := ⟨k - 2, Nat.lt_of_lt_of_le (by omega) hkn⟩
            have hprev_lt : prev.val < idx.val := by dsimp [prev, k]; omega
            have heq_prev : Λ₀ prev = Λ prev :=
              (hΛ₀.2 prev hprev_lt).trans (hΛ.2 prev hprev_lt).symm
            rw [heq_prev]
            exact Λ.mono (Fin.le_def.mpr (le_of_lt hprev_lt))
        · rcases Λ.adm idx with htop | ⟨a', ha'1, hsum⟩
          · exact absurd htop hΛ_ne
          · refine ⟨fun j => a' ⟨j.val, Nat.lt_of_lt_of_le (by omega) (Nat.succ_le_of_lt idx.isLt)⟩, ?_, ?_⟩
            · have hlast : (⟨(⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).val,
                  Nat.lt_of_lt_of_le (by omega) (Nat.succ_le_of_lt idx.isLt)⟩ : Fin n) = idx := by
                apply Fin.ext
                dsimp [k]
              simpa [hlast] using ha'1
            · rw [← hsum]
              refine Finset.sum_bij (fun (j : Fin k) _ =>
                (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt idx.isLt)⟩ : Fin n))
                ?_ ?_ ?_ ?_
              · intro j _
                apply Finset.mem_Iic.mpr
                apply Fin.le_def.mpr
                change j.val ≤ idx.val
                have := j.isLt
                dsimp [k] at this
                omega
              · intro j₁ _ j₂ _ heq
                exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
              · intro y hy
                have hy_le : y.val ≤ idx.val := Fin.le_def.mp (Finset.mem_Iic.mp hy)
                exact ⟨⟨y.val, by dsimp [k]; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro j _
                by_cases hj : j.val < k - 1
                · simp only [hj, ↓reduceDIte]
                  let jn : Fin n := ⟨j.val, Nat.lt_of_lt_of_le hj hkn⟩
                  have hjn_lt : jn.val < idx.val := by dsimp [jn, k] at *; omega
                  have heq_j : Λ₀ jn = Λ jn :=
                    (hΛ₀.2 jn hjn_lt).trans (hΛ.2 jn hjn_lt).symm
                  change (a' _ : ℝ) * wtRecip (Λ₀ jn) = (a' _ : ℝ) * wtRecip (Λ jn)
                  rw [heq_j]
                · simp only [hj, ↓reduceDIte, hlam_coe]
                  have hj_eq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt idx.isLt)⟩ : Fin n) = idx :=
                    Fin.ext (by
                      have := j.isLt
                      dsimp [k] at *
                      omega)
                  rw [hj_eq]
      exact ⟨lam, ⟨hlam_Ak, hlam_ge1, hlam_leT⟩, hlam_coe⟩
    have hV_fin : (vSet D m idx).Finite :=
      (hAk_fin.image (fun r : ℝ => (r : WithTop ℝ))).subset hV_sub
    have hV_ne : (vSet D m idx).Nonempty := ⟨Λ₀ idx, Λ₀, hΛ₀, rfl⟩
    let F := hV_fin.toFinset
    have hF : F.Nonempty := hV_fin.toFinset_nonempty.mpr hV_ne
    let v₀ : WithTop ℝ := F.max' hF
    have hv₀_mem : v₀ ∈ vSet D m idx := hV_fin.mem_toFinset.mp (Finset.max'_mem F hF)
    have hv₀_ub : v₀ ∈ upperBounds (vSet D m idx) := fun v hv =>
      Finset.le_max' F v (hV_fin.mem_toFinset.mpr hv)
    have hv₀_lt : v₀ < ⊤ := by
      obtain ⟨Λ₁, hΛ₁, hΛ₁_eq⟩ := hv₀_mem
      rw [← hΛ₁_eq]
      exact lt_of_le_of_lt (hT Λ₁ hΛ₁) (WithTop.coe_lt_top T)
    have hex : ∃ v : WithTop ℝ, IsGreatest (vSet D m idx) v ∧ v < ⊤ :=
      ⟨v₀, ⟨hv₀_mem, hv₀_ub⟩, hv₀_lt⟩
    have hm_lt : m idx < ⊤ := by
      have hm_eq_choose : m idx = Classical.choose hex := by
        simp only [(step1 idx).1, hex, ↓reduceDIte]
      rw [hm_eq_choose]
      exact (Classical.choose_spec hex).2
    exact ⟨hm_lt, ((step1 idx).2 hm_lt).1, ((step1 idx).2 hm_lt).2⟩
  -- Step 3: M := (m_1, ..., m_n) belongs to Γ_n.
  have step3 : IsWeightTuple m := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rcases eq_top_or_lt_top (m i) with htop | hlt
      · rw [htop]
        exact le_top
      · obtain ⟨Λ, hΛ⟩ := ((step1 i).2 hlt).2
        rw [← hΛ.2 i (Nat.lt_succ_self i.val)]
        exact Λ.one_le i
    · intro i k hik
      rcases eq_top_or_lt_top (m k) with htop | hlt
      · rw [htop]
        exact le_top
      · obtain ⟨Λ, hΛ⟩ := ((step1 k).2 hlt).2
        have hik_val : i.val < k.val + 1 := Nat.lt_succ_of_le (Fin.le_def.mp hik)
        rw [← hΛ.2 i hik_val, ← hΛ.2 k (Nat.lt_succ_self k.val)]
        exact Λ.mono hik
    · intro k
      rcases eq_top_or_lt_top (m k) with htop | hlt
      · exact Or.inl htop
      · obtain ⟨Λ, hΛ⟩ := ((step1 k).2 hlt).2
        have hk_eq : Λ k = m k := hΛ.2 k (Nat.lt_succ_self k.val)
        rcases Λ.adm k with hΛtop | ⟨a, ha1, hsum⟩
        · exact Or.inl (hk_eq ▸ hΛtop)
        · refine Or.inr ⟨a, ha1, ?_⟩
          rw [← hsum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_val : j.val < k.val + 1 :=
            Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hj))
          rw [← hΛ.2 j hj_val]
  let M : Weight n := Weight.ofIsWeightTuple step3
  -- Step 4: M is an upper bound of D in the lexicographic order on Γ_n.
  have step4 : M ∈ upperBounds D := by
    intro Λ hΛD
    by_cases h_eq : Λ = M
    · exact le_of_eq h_eq
    · have hex : ∃ i : Fin n, Λ i ≠ M i := by
        by_contra hall
        exact h_eq (Weight.ext (funext fun i => Classical.not_not.mp fun hni => hall ⟨i, hni⟩))
      let S := Finset.univ.filter fun i : Fin n => Λ i ≠ M i
      have hS_ne : S.Nonempty :=
        let ⟨i, hi⟩ := hex
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i : Fin n := S.min' hS_ne
      have hi_ne : Λ i ≠ M i := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
      have hj_eq : ∀ j : Fin n, j < i → Λ j = M j := by
        intro j hj
        by_contra hj_ne
        exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
      have hΛ_pref : Λ ∈ dPref D m i.val := ⟨hΛD, fun j hj => hj_eq j hj⟩
      have hi_lt : Λ i < M i := by
        rcases eq_top_or_lt_top (m i) with htop | hlt
        · have hMi : M i = ⊤ := htop
          exact lt_of_le_of_ne (hMi ▸ le_top) hi_ne
        · have hG := ((step1 i).2 hlt).1
          have hle : Λ i ≤ M i := hG.2 ⟨Λ, hΛ_pref, rfl⟩
          exact lt_of_le_of_ne hle hi_ne
      exact le_of_lt (Weight.lt_iff_lex.mpr ⟨i, hj_eq, hi_lt⟩)
  -- Step 5: M is the unique least upper bound of D in Γ_n.
  have step5 : IsLUB D M ∧ (∀ M' : Weight n, IsLUB D M' → M' = M) := by
    have hLUB : IsLUB D M := by
      refine ⟨step4, fun U hU => ?_⟩
      by_contra hnot
      have hUM : U < M := lt_of_not_ge hnot
      obtain ⟨k, hk_eq, hk_lt⟩ := Weight.lt_iff_lex.mp hUM
      have hUk_lt_top : U k < ⊤ := lt_of_lt_of_le hk_lt le_top
      have hk_pref_ne : (dPref D m k.val).Nonempty := by
        by_cases hk0 : k.val = 0
        · obtain ⟨Λ₀, hΛ₀⟩ := hD
          exact ⟨Λ₀, hΛ₀, fun j hj => by omega⟩
        · let prev : Fin n := ⟨k.val - 1, by omega⟩
          have hprev_lt : prev < k := Fin.lt_def.mpr (by dsimp [prev]; omega)
          have hm_prev : m prev < ⊤ := by
            change M prev < ⊤
            rw [← hk_eq prev hprev_lt]
            exact lt_of_le_of_lt (U.mono (le_of_lt hprev_lt)) hUk_lt_top
          have hne' := ((step1 prev).2 hm_prev).2
          have hval : prev.val + 1 = k.val := by dsimp [prev]; omega
          rwa [hval] at hne'
      rcases eq_top_or_lt_top (m k) with hmk_top | hmk_lt
      · have hUk_ne : U k ≠ ⊤ := ne_of_lt hUk_lt_top
        let T : ℝ := U.toRealTuple k
        have hT_coe : (T : WithTop ℝ) = U k := Weight.coe_toRealTuple_of_ne_top U hUk_ne
        have hnot_bdd : ¬ ∀ Λ ∈ dPref D m k.val, Λ k ≤ (T : WithTop ℝ) := by
          intro hbdd
          have hm_lt := (step2 k hk_pref_ne ⟨T, hbdd⟩).1
          exact (ne_of_lt hm_lt) hmk_top
        simp only [not_forall, not_le] at hnot_bdd
        obtain ⟨Λ, hΛ_pref, hT_lt⟩ := hnot_bdd
        have hU_lt_Λ : U < Λ := Weight.lt_iff_lex.mpr
          ⟨k, fun j hj => (hk_eq j hj).trans (hΛ_pref.2 j hj).symm, hT_coe ▸ hT_lt⟩
        exact not_lt_of_ge (hU hΛ_pref.1) hU_lt_Λ
      · obtain ⟨Λ, hΛ_pref⟩ := ((step1 k).2 hmk_lt).2
        have hΛk : Λ k = M k := hΛ_pref.2 k (Nat.lt_succ_self k.val)
        have hU_lt_Λ : U < Λ := Weight.lt_iff_lex.mpr
          ⟨k, fun j hj =>
            (hk_eq j hj).trans (hΛ_pref.2 j (Nat.lt_trans hj (Nat.lt_succ_self k.val))).symm,
            hΛk.symm ▸ hk_lt⟩
        exact not_lt_of_ge (hU hΛ_pref.1) hU_lt_Λ
    exact ⟨hLUB, fun M' hM' => hM'.unique hLUB⟩
  -- Step 6: Finite-entry attainment (2): if M j < ⊤, some Λ ∈ D agrees with M on all i ≤ j.
  have step6 : ∀ j : Fin n, M j < ⊤ → ∃ Λ ∈ D, ∀ i ≤ j, Λ i = M i := by
    intro j hj
    obtain ⟨Λ, hΛ⟩ := ((step1 j).2 hj).2
    exact ⟨Λ, hΛ.1, fun i hi => hΛ.2 i (Nat.lt_succ_of_le (Fin.le_def.mp hi))⟩
  -- Step 7: Approach property (3): if earlier entries are finite and T < M j, some Λ ∈ D agrees
  -- with M on all i < j and satisfies T < Λ j.
  have step7 : ∀ j : Fin n,
      (∀ hj : 0 < j.val, M ⟨j.val - 1, by omega⟩ < ⊤) →
      ∀ T : ℝ, (T : WithTop ℝ) < M j →
        ∃ Λ ∈ D, (∀ i < j, Λ i = M i) ∧ (T : WithTop ℝ) < Λ j := by
    intro j hprev T hT
    rcases eq_top_or_lt_top (M j) with hMj_top | hMj_lt
    · have hj_pref_ne : (dPref D m j.val).Nonempty := by
        by_cases hj0 : j.val = 0
        · obtain ⟨Λ₀, hΛ₀⟩ := hD
          exact ⟨Λ₀, hΛ₀, fun i hi => by omega⟩
        · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
          let prev : Fin n := ⟨j.val - 1, by omega⟩
          have hm_prev : m prev < ⊤ := hprev hj_pos
          have hne' := ((step1 prev).2 hm_prev).2
          have hval : prev.val + 1 = j.val := by dsimp [prev]; omega
          rwa [hval] at hne'
      have hnot_bdd : ¬ ∀ Λ ∈ dPref D m j.val, Λ j ≤ (T : WithTop ℝ) := by
        intro hbdd
        have hm_lt := (step2 j hj_pref_ne ⟨T, hbdd⟩).1
        exact (ne_of_lt hm_lt) hMj_top
      simp only [not_forall, not_le] at hnot_bdd
      obtain ⟨Λ, hΛ_pref, hT_lt⟩ := hnot_bdd
      exact ⟨Λ, hΛ_pref.1, fun i hi => hΛ_pref.2 i hi, hT_lt⟩
    · obtain ⟨Λ, hΛD, hΛ_eq⟩ := step6 j hMj_lt
      refine ⟨Λ, hΛD, fun i hi => hΛ_eq i (le_of_lt hi), ?_⟩
      rwa [hΛ_eq j le_rfl]
  exact ⟨M, step5.1, step5.2, step6, step7⟩

end Catlin.C84
