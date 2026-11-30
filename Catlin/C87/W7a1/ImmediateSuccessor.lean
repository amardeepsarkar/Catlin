import Catlin.C87.W7a1.DeltaScale

set_option autoImplicit false

namespace Catlin.C87

private theorem getLastD_eq_getElem {α : Type*} (l : _root_.List α) (d : α) (hl : 0 < l.length) :
    l.getLastD d = l[l.length - 1]'(Nat.sub_lt hl Nat.zero_lt_one) := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    induction t generalizing a with
    | nil => simp
    | cons b t' ih => simpa using ih b (by simp)

private theorem list_getD_eq_getElem (l : _root_.List ℝ) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := by
  simp [hi]

/-- [c87:aux:W7a-successor] For `Λ_v ∈ Γ'(T)` of length `v ≤ n - q` and `λ̃_v = max(2, λ_v)`,
`(Λ_v, λ̃_v) ∈ Γ'(T)` is the immediate successor of `Λ_v` in `Γ(T)` and satisfies
`δ(Λ_v) = δ((Λ_v, λ̃_v))^ϖ`. -/
theorem immediateSuccessor {n q T : ℕ} (hT : 2 ≤ T)
    {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T) (hv : Λ.length ≤ n - q) :
    let Λ' : _root_.List ℝ := Λ ++ [tildeLam Λ]
    Λ' ∈ GammaPrime n q T ∧
    Λ < Λ' ∧
    (∀ X ∈ GammaT n q T, ¬ (Λ < X ∧ X < Λ')) ∧
    (∀ δ₀ : ℝ, deltaScale n q T δ₀ Λ = deltaScale n q T δ₀ Λ' ^ deltaExpBase T n) := by
  intro Λ'
  have hlast : Λ.getLastD 1 = Λ[Λ.length - 1]'(Nat.sub_lt hΛ.1 Nat.zero_lt_one) :=
    getLastD_eq_getElem Λ 1 hΛ.1
  have hlast_le_T : Λ.getLastD 1 ≤ (T : ℝ) := by
    rw [hlast]
    rcases Nat.eq_or_lt_of_le hΛ.1 with hv1 | hv2
    · have hidx0 : Λ.length - 1 = 0 := by omega
      simp only [hidx0, hΛ.2.2.1 hΛ.1]
      have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      linarith
    · exact (hΛ.2.2.2.1 (Λ.length - 1) (Nat.sub_lt hΛ.1 Nat.zero_lt_one) (by omega)).2
  have htilde_ge : 2 ≤ tildeLam Λ := two_le_tildeLam Λ
  have htilde_le : tildeLam Λ ≤ (T : ℝ) := max_le (by exact_mod_cast hT) hlast_le_T
  have htilde_of_eq1 : Λ.length = 1 → tildeLam Λ = 2 := by
    intro hv1
    have hidx0 : Λ.length - 1 = 0 := by omega
    rw [tildeLam, hlast]
    simp only [hidx0, hΛ.2.2.1 hΛ.1]
    norm_num
  have htilde_of_ge2 :
      2 ≤ Λ.length → tildeLam Λ = Λ[Λ.length - 1]'(Nat.sub_lt hΛ.1 Nat.zero_lt_one) := by
    intro hv2
    have h2 : 2 ≤ Λ[Λ.length - 1]'(Nat.sub_lt hΛ.1 Nat.zero_lt_one) :=
      (hΛ.2.2.2.1 (Λ.length - 1) (Nat.sub_lt hΛ.1 Nat.zero_lt_one) (by omega)).1
    rw [tildeLam, hlast, max_eq_right h2]
  -- Step 1: Admissibility of `λ̃_v` at entry `v + 1` (0-based index `Λ.length`) and inherited earlier arrays
  have step1 : ∀ k : ℕ, 1 ≤ k → k < Λ'.length → ∃ a : ℕ → ℕ, HasAdmArray Λ' k a := by
    intro k hk1 hk
    have hlen' : Λ'.length = Λ.length + 1 := by simp [Λ']
    by_cases hk_lt : k < Λ.length
    · obtain ⟨a, ha1, hsum⟩ := hΛ.2.2.2.2.2 k hk1 hk_lt
      refine ⟨a, ha1, ?_⟩
      rw [← hsum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      have hiΛ : i < Λ.length := lt_of_le_of_lt hik hk_lt
      have hiΛ' : i < Λ'.length := by omega
      have hget : Λ'.getD i 0 = Λ.getD i 0 := by
        rw [list_getD_eq_getElem Λ' hiΛ', list_getD_eq_getElem Λ hiΛ]
        exact _root_.List.getElem_append_left hiΛ
      rw [hget]
    · have hkeq : k = Λ.length := by omega
      subst hkeq
      rcases Nat.eq_or_lt_of_le hΛ.1 with hv1 | hv2
      · refine ⟨fun _ => 2, by simp, ?_⟩
        have hlen1 : Λ.length = 1 := hv1.symm
        rw [hlen1]
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hget1 : Λ'.getD 1 0 = 2 := by
          have h1lt : 1 < Λ'.length := by omega
          rw [list_getD_eq_getElem Λ' h1lt]
          simp [Λ', hlen1, htilde_of_eq1 hlen1]
        rw [hget1]
        norm_num
      · obtain ⟨a, ha1, hsum⟩ :=
          hΛ.2.2.2.2.2 (Λ.length - 1) (by omega) (Nat.sub_lt hΛ.1 Nat.zero_lt_one)
        let a' : ℕ → ℕ := fun i =>
          if i = Λ.length then 1 else if i = Λ.length - 1 then a (Λ.length - 1) - 1 else a i
        refine ⟨a', by simp [a'], ?_⟩
        have hsplit1 : Finset.Icc 1 Λ.length = insert Λ.length (Finset.Icc 1 (Λ.length - 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : Λ.length ∉ Finset.Icc 1 (Λ.length - 1) := by
          simp only [Finset.mem_Icc]; omega
        have hsplit2 : Finset.Icc 1 (Λ.length - 1) =
            insert (Λ.length - 1) (Finset.Ico 1 (Λ.length - 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        have hnot2 : Λ.length - 1 ∉ Finset.Ico 1 (Λ.length - 1) := by simp
        have hget_last : Λ'.getD Λ.length 0 = Λ.getD (Λ.length - 1) 0 := by
          have hlt1 : Λ.length < Λ'.length := by omega
          have hlt2 : Λ.length - 1 < Λ.length := Nat.sub_lt hΛ.1 Nat.zero_lt_one
          rw [list_getD_eq_getElem Λ' hlt1, list_getD_eq_getElem Λ hlt2]
          simp [Λ', htilde_of_ge2 hv2]
        have hget_prev : Λ'.getD (Λ.length - 1) 0 = Λ.getD (Λ.length - 1) 0 := by
          have hlt2 : Λ.length - 1 < Λ.length := Nat.sub_lt hΛ.1 Nat.zero_lt_one
          have hlt1 : Λ.length - 1 < Λ'.length := by omega
          rw [list_getD_eq_getElem Λ' hlt1, list_getD_eq_getElem Λ hlt2]
          exact _root_.List.getElem_append_left hlt2
        have hsum_ico :
            ∑ i ∈ Finset.Ico 1 (Λ.length - 1), (a' i : ℝ) / Λ'.getD i 0 =
            ∑ i ∈ Finset.Ico 1 (Λ.length - 1), (a i : ℝ) / Λ.getD i 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi
          have hi_ne1 : i ≠ Λ.length := by omega
          have hi_ne2 : i ≠ Λ.length - 1 := by omega
          have hiΛ : i < Λ.length := by omega
          have hiΛ' : i < Λ'.length := by omega
          have hget_i : Λ'.getD i 0 = Λ.getD i 0 := by
            rw [list_getD_eq_getElem Λ' hiΛ', list_getD_eq_getElem Λ hiΛ]
            exact _root_.List.getElem_append_left hiΛ
          rw [hget_i]
          simp [a', hi_ne1, hi_ne2]
        have hne_prev : Λ.length - 1 ≠ Λ.length := by omega
        have hcast_sub : ((a (Λ.length - 1) - 1 : ℕ) : ℝ) = (a (Λ.length - 1) : ℝ) - 1 := by
          rw [Nat.cast_sub ha1, Nat.cast_one]
        rw [hsplit1, Finset.sum_insert hnot1, hsplit2, Finset.sum_insert hnot2, hsum_ico]
        simp only [a', ↓reduceIte, hne_prev, Nat.cast_one, hget_last, hget_prev, hcast_sub]
        have hsum_split :
            (a (Λ.length - 1) : ℝ) / Λ.getD (Λ.length - 1) 0 +
              ∑ i ∈ Finset.Ico 1 (Λ.length - 1), (a i : ℝ) / Λ.getD i 0 = 1 := by
          rw [hsplit2, Finset.sum_insert hnot2] at hsum
          exact hsum
        linarith [show (1 : ℝ) / Λ.getD (Λ.length - 1) 0 +
            ((a (Λ.length - 1) : ℝ) - 1) / Λ.getD (Λ.length - 1) 0 =
            (a (Λ.length - 1) : ℝ) / Λ.getD (Λ.length - 1) 0 by ring]
  -- Step 2: `Λ' ∈ Γ'(T)` and `Λ < Λ'`
  have step2 : Λ' ∈ GammaPrime n q T ∧ Λ < Λ' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, step1⟩, Catlin.Cited.listLex_lt_append_singleton Λ (tildeLam Λ)⟩
    · simp [Λ']
    · simp only [Λ', _root_.List.length_append, _root_.List.length_singleton]
      omega
    · intro _
      simp only [Λ', _root_.List.getElem_append_left hΛ.1]
      exact hΛ.2.2.1 hΛ.1
    · intro i hi hi1
      have hlen' : Λ'.length = Λ.length + 1 := by simp [Λ']
      by_cases hiΛ : i < Λ.length
      · simp only [Λ', _root_.List.getElem_append_left hiΛ]
        exact hΛ.2.2.2.1 i hiΛ hi1
      · have hieq : i = Λ.length := by omega
        subst hieq
        simp only [Λ', _root_.List.getElem_append_right le_rfl, Nat.sub_self,
          _root_.List.getElem_singleton]
        exact ⟨htilde_ge, htilde_le⟩
    · intro i j hi hj hi1 hij
      have hlen' : Λ'.length = Λ.length + 1 := by simp [Λ']
      by_cases hjΛ : j < Λ.length
      · have hiΛ : i < Λ.length := lt_of_le_of_lt hij hjΛ
        simp only [Λ', _root_.List.getElem_append_left hiΛ, _root_.List.getElem_append_left hjΛ]
        exact hΛ.2.2.2.2.1 i j hiΛ hjΛ hi1 hij
      · have hjeq : j = Λ.length := by omega
        subst hjeq
        by_cases hiΛ : i < Λ.length
        · simp only [Λ', _root_.List.getElem_append_left hiΛ,
            _root_.List.getElem_append_right le_rfl, Nat.sub_self, _root_.List.getElem_singleton]
          have hlast_lt : Λ.length - 1 < Λ.length := Nat.sub_lt hΛ.1 Nat.zero_lt_one
          have hmono : Λ[i]'hiΛ ≤ Λ[Λ.length - 1]'hlast_lt :=
            hΛ.2.2.2.2.1 i (Λ.length - 1) hiΛ hlast_lt hi1 (by omega)
          rw [← hlast] at hmono
          exact hmono.trans (le_max_right 2 _)
        · have hieq : i = Λ.length := by omega
          subst hieq
          exact le_rfl
  -- Step 3: Any `X ∈ Γ(T)` with `Λ < X < Λ'` must have `Λ` as a prefix
  have step3 : ∀ X ∈ GammaT n q T, Λ < X → X < Λ' → Λ <+: X := by
    intro X _ h1 h2
    by_contra hnp
    obtain ⟨k, hkΛ, hkX, heq, hlt⟩ :=
      Catlin.Cited.listLex_exists_first_diff_of_lt_of_not_isPrefix h1 hnp
    have hkΛ' : k < Λ'.length := by simp [Λ']; omega
    have hΛ'X : Λ' < X := by
      refine Catlin.Cited.listLex_lt_of_first_diff hkΛ' hkX (fun i hi => ?_) ?_
      · rw [show Λ'[i]'(Nat.lt_trans hi hkΛ') = Λ[i]'(Nat.lt_trans hi hkΛ) from
          _root_.List.getElem_append_left (Nat.lt_trans hi hkΛ)]
        exact heq i hi
      · rw [show Λ'[k]'hkΛ' = Λ[k]'hkΛ from _root_.List.getElem_append_left hkΛ]
        exact hlt
    exact lt_asymm h2 hΛ'X
  -- Step 4: No `X ∈ Γ(T)` lies strictly between `Λ` and `Λ'`
  have step4 : ∀ X ∈ GammaT n q T, ¬ (Λ < X ∧ X < Λ') := by
    rintro X hX ⟨h1, h2⟩
    obtain ⟨t, ht⟩ := step3 X hX h1 h2
    have ht_ne : t ≠ [] := by
      intro hnil
      rw [hnil, _root_.List.append_nil] at ht
      exact ne_of_lt h1 ht
    cases t with
    | nil => exact ht_ne rfl
    | cons x t' =>
      have hX_eq : X = Λ ++ x :: t' := ht.symm
      have hv_lt_X : Λ.length < X.length := by rw [hX_eq]; simp
      have hbounds := mem_GammaT_bounds hT hX
      have hx_ge2 : 2 ≤ x := by
        have h2X := hbounds.2.2.1 Λ.length hv_lt_X hΛ.1
        have hXv : X[Λ.length]'hv_lt_X = x := by simp [hX_eq]
        rw [hXv] at h2X
        exact h2X.1
      have hlast_le_x : Λ.getLastD 1 ≤ x := by
        have hv1_lt : Λ.length - 1 < X.length := by omega
        have hmono := hbounds.2.2.2 (Λ.length - 1) Λ.length hv1_lt hv_lt_X (Nat.sub_le _ _)
        have hXprev : X[Λ.length - 1]'hv1_lt = Λ[Λ.length - 1]'(Nat.sub_lt hΛ.1 Nat.zero_lt_one) := by
          simp [hX_eq, _root_.List.getElem_append_left (Nat.sub_lt hΛ.1 Nat.zero_lt_one)]
        have hXv : X[Λ.length]'hv_lt_X = x := by simp [hX_eq]
        rw [hXprev, hXv] at hmono
        rwa [hlast]
      have htilde_le_x : tildeLam Λ ≤ x := max_le hx_ge2 hlast_le_x
      have hΛ'_le_X : Λ' ≤ X := by
        rcases eq_or_lt_of_le htilde_le_x with h_eq | h_lt
        · refine Catlin.Cited.listLex_le_of_isPrefix ?_
          exact ⟨t', by rw [hX_eq, ← h_eq]; simp [Λ']⟩
        · have hk1 : Λ.length < Λ'.length := by simp [Λ']
          refine le_of_lt (Catlin.Cited.listLex_lt_of_first_diff hk1 hv_lt_X (fun i hi => ?_) ?_)
          · simp [Λ', hX_eq, _root_.List.getElem_append_left hi]
          · have hΛ'v : Λ'[Λ.length]'hk1 = tildeLam Λ := by simp [Λ']
            have hXv : X[Λ.length]'hv_lt_X = x := by simp [hX_eq]
            rwa [hΛ'v, hXv]
      exact not_lt_of_ge hΛ'_le_X h2
  -- Step 5: Immediate successor power law `δ(Λ) = δ(Λ')^ϖ`
  have step5 : ∀ δ₀ : ℝ, deltaScale n q T δ₀ Λ = deltaScale n q T δ₀ Λ' ^ deltaExpBase T n := by
    intro δ₀
    exact deltaScale_eq_pow_of_succ δ₀ (subset_GammaT n q T step2.1) step2.2 step4
  exact ⟨step2.1, step2.2, step4, step5⟩

end Catlin.C87
