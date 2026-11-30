import Catlin.C87.W8b.Lists

set_option autoImplicit false

namespace Catlin.C87.W8

section Helpers

private theorem list_getD_eq_getElem (l : _root_.List ℝ) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := by
  simp [hi]

private theorem gammaPrimeLen_one (n q T : ℕ) :
    gammaPrimeLen n q T 1 = {([1] : _root_.List ℝ)} := by
  ext Λ
  simp only [gammaPrimeLen, Catlin.C87.GammaPrimeLen, Set.mem_sep_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hΛ, hlen⟩
    cases Λ with
    | nil => simp at hlen
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : x = 1 := hΛ.2.2.1 (by simp)
        subst hx
        rfl
      | cons _ _ => simp at hlen
  · rintro rfl
    exact ⟨Catlin.C87.singleton_one_mem_GammaPrime n q T, rfl⟩

private noncomputable def extendStep (μ T : ℕ) (p : _root_.List ℝ)
    (f : ↥(Finset.Icc 1 μ) → Fin (T + 1)) : _root_.List ℝ :=
  let aVal : ℕ → ℝ := fun i => if hi : i ∈ Finset.Icc 1 μ then ((f ⟨i, hi⟩).val : ℝ) else 0
  let s : ℝ := ∑ i ∈ Finset.Ico 1 μ, aVal i / p.getD i 0
  p ++ [aVal μ / (1 - s)]

private theorem step3_admArray_repr {n q T μ : ℕ} (hμ : 1 ≤ μ) {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ gammaPrimeLen n q T (μ + 1)) :
    ∃ a : ℕ → ℕ,
      (∀ i ∈ Finset.Icc 1 μ, a i < T + 1) ∧
      1 ≤ a μ ∧
      (let s : ℝ := ∑ i ∈ Finset.Ico 1 μ, (a i : ℝ) / (Λ.take μ).getD i 0
       0 < 1 - s ∧ Λ = (Λ.take μ) ++ [(a μ : ℝ) / (1 - s)]) := by
  have hΛ' : Λ ∈ gammaPrime n q T := hΛ.1
  have hlen : Λ.length = μ + 1 := hΛ.2
  obtain ⟨a, ha1, hsum⟩ := hΛ'.2.2.2.2.2 μ hμ (by omega)
  have ha_lt : ∀ i ∈ Finset.Icc 1 μ, a i < T + 1 := by
    intro i hi
    obtain ⟨hi1, hiμ⟩ := Finset.mem_Icc.mp hi
    have hi_lt : i < Λ.length := by omega
    have hget : Λ.getD i 0 = Λ[i]'hi_lt := list_getD_eq_getElem Λ hi_lt
    have h2T := hΛ'.2.2.2.1 i hi_lt hi1
    have hpos : 0 < Λ.getD i 0 := by rw [hget]; linarith
    have hnonneg : ∀ j ∈ Finset.Icc 1 μ, 0 ≤ (a j : ℝ) / Λ.getD j 0 := by
      intro j hj
      obtain ⟨hj1, hjμ⟩ := Finset.mem_Icc.mp hj
      have hj_lt : j < Λ.length := by omega
      have hget_j : Λ.getD j 0 = Λ[j]'hj_lt := list_getD_eq_getElem Λ hj_lt
      have h2_j := (hΛ'.2.2.2.1 j hj_lt hj1).1
      exact div_nonneg (Nat.cast_nonneg _) (by rw [hget_j]; linarith)
    have hsingle : (a i : ℝ) / Λ.getD i 0 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum hnonneg hi
    have hai_le : (a i : ℝ) ≤ (T : ℝ) := by
      have hle1 : (a i : ℝ) ≤ Λ.getD i 0 := (div_le_one hpos).mp hsingle
      rw [hget] at hle1
      exact hle1.trans h2T.2
    have hai_nat : a i ≤ T := by exact_mod_cast hai_le
    omega
  refine ⟨a, ha_lt, ha1, ?_⟩
  dsimp only
  have hs_eq : (∑ i ∈ Finset.Ico 1 μ, (a i : ℝ) / (Λ.take μ).getD i 0) =
      ∑ i ∈ Finset.Ico 1 μ, (a i : ℝ) / Λ.getD i 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨_, hiμ⟩ := Finset.mem_Ico.mp hi
    have hi_take : i < (Λ.take μ).length := by
      rw [_root_.List.length_take_of_le (by omega)]
      exact hiμ
    have hi_full : i < Λ.length := by omega
    rw [list_getD_eq_getElem _ hi_take, list_getD_eq_getElem _ hi_full,
      _root_.List.getElem_take]
  have hsplit : Finset.Icc 1 μ = insert μ (Finset.Ico 1 μ) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem : μ ∉ Finset.Ico 1 μ := by simp
  have hμ_lt : μ < Λ.length := by omega
  have hget_μ : Λ.getD μ 0 = Λ[μ]'hμ_lt := list_getD_eq_getElem Λ hμ_lt
  have hsum' : (a μ : ℝ) / Λ[μ]'hμ_lt +
      (∑ i ∈ Finset.Ico 1 μ, (a i : ℝ) / (Λ.take μ).getD i 0) = 1 := by
    have hs1 := hsum
    rw [hsplit, Finset.sum_insert hnotmem, hget_μ, ← hs_eq] at hs1
    exact hs1
  have h1s : 1 - ∑ i ∈ Finset.Ico 1 μ, (a i : ℝ) / (Λ.take μ).getD i 0 =
      (a μ : ℝ) / Λ[μ]'hμ_lt := by linarith
  have haμ_pos : (0 : ℝ) < (a μ : ℝ) := by
    have : (1 : ℝ) ≤ (a μ : ℝ) := by exact_mod_cast ha1
    linarith
  have hlam_pos : (0 : ℝ) < Λ[μ]'hμ_lt := by
    have := (hΛ'.2.2.2.1 μ hμ_lt hμ).1
    linarith
  refine ⟨by rw [h1s]; exact div_pos haμ_pos hlam_pos, ?_⟩
  have hval : (a μ : ℝ) / (1 - ∑ i ∈ Finset.Ico 1 μ, (a i : ℝ) / (Λ.take μ).getD i 0) =
      Λ[μ]'hμ_lt := by
    rw [h1s, div_div_eq_mul_div, mul_div_cancel_left₀ _ haμ_pos.ne']
  rw [hval]
  calc Λ = Λ.take (μ + 1) := (_root_.List.take_of_length_le (by omega)).symm
    _ = Λ.take μ ++ [Λ[μ]'hμ_lt] := (_root_.List.take_append_getElem hμ_lt).symm

private theorem card_gammaPrimeLen_succ_le_of_repr {n q T μ : ℕ} (hμ : 1 ≤ μ)
    (hprefix : ∀ Λ ∈ gammaPrimeLen n q T (μ + 1), Λ.take μ ∈ gammaPrimeLen n q T μ)
    (hrepr : ∀ Λ ∈ gammaPrimeLen n q T (μ + 1),
      ∃ a : ℕ → ℕ,
        (∀ i ∈ Finset.Icc 1 μ, a i < T + 1) ∧
        1 ≤ a μ ∧
        (let s : ℝ := ∑ i ∈ Finset.Ico 1 μ, (a i : ℝ) / (Λ.take μ).getD i 0
         0 < 1 - s ∧ Λ = (Λ.take μ) ++ [(a μ : ℝ) / (1 - s)])) :
    (gammaPrimeLen n q T (μ + 1)).ncard ≤
      (gammaPrimeLen n q T μ).ncard * (T + 1) ^ μ := by
  classical
  let S : Finset (_root_.List ℝ × (↥(Finset.Icc 1 μ) → Fin (T + 1))) :=
    gammaPrimeLenFinset n q T μ ×ˢ (Finset.univ : Finset (↥(Finset.Icc 1 μ) → Fin (T + 1)))
  let φ : _root_.List ℝ × (↥(Finset.Icc 1 μ) → Fin (T + 1)) → _root_.List ℝ :=
    fun x => extendStep μ T x.1 x.2
  have hsub : gammaPrimeLenFinset n q T (μ + 1) ⊆ S.image φ := by
    intro Λ hΛ_mem
    have hΛ : Λ ∈ gammaPrimeLen n q T (μ + 1) := mem_gammaPrimeLenFinset.mp hΛ_mem
    have hp : Λ.take μ ∈ gammaPrimeLenFinset n q T μ :=
      mem_gammaPrimeLenFinset.mpr (hprefix Λ hΛ)
    obtain ⟨a, ha_lt, _, _, hΛ_eq⟩ := hrepr Λ hΛ
    let f : ↥(Finset.Icc 1 μ) → Fin (T + 1) := fun i => ⟨a i.1, ha_lt i.1 i.2⟩
    refine Finset.mem_image.mpr ⟨(Λ.take μ, f), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, ?_⟩
    dsimp only [φ, extendStep]
    have ha_sum : (∑ i ∈ Finset.Ico 1 μ,
        (if hi : i ∈ Finset.Icc 1 μ then ((f ⟨i, hi⟩).val : ℝ) else 0) /
          (Λ.take μ).getD i 0) =
        ∑ i ∈ Finset.Ico 1 μ, (a i : ℝ) / (Λ.take μ).getD i 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ∈ Finset.Icc 1 μ := Finset.Ico_subset_Icc_self hi
      simp [hi', f]
    have hμ_mem : μ ∈ Finset.Icc 1 μ := Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩
    have ha_μ : (if hi : μ ∈ Finset.Icc 1 μ then ((f ⟨μ, hi⟩).val : ℝ) else 0) = (a μ : ℝ) := by
      simp [hμ_mem, f]
    rw [ha_sum, ha_μ]
    exact hΛ_eq.symm
  rw [ncard_gammaPrimeLen_eq_card, ncard_gammaPrimeLen_eq_card]
  calc (gammaPrimeLenFinset n q T (μ + 1)).card
    _ ≤ (S.image φ).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = (gammaPrimeLenFinset n q T μ).card *
          (Finset.univ : Finset (↥(Finset.Icc 1 μ) → Fin (T + 1))).card :=
        Finset.card_product _ _
    _ = (gammaPrimeLenFinset n q T μ).card * (T + 1) ^ μ := by
        congr 1
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          Nat.card_Icc]
        simp

private theorem card_gammaPrime_le_sum (n q T : ℕ)
    (hbound : ∀ μ ∈ Finset.Icc 1 (topDim n q),
      (gammaPrimeLen n q T μ).ncard ≤ (T + 1) ^ (μ * (μ - 1) / 2)) :
    let d : ℕ := topDim n q
    (gammaPrime n q T).ncard ≤ d * (T + 1) ^ (d * (d - 1) / 2) := by
  intro d
  classical
  have hsub : gammaPrimeFinset n q T ⊆
      (Finset.Icc 1 d).biUnion (fun μ => gammaPrimeLenFinset n q T μ) := by
    intro Λ hΛ_mem
    have hΛ : Λ ∈ gammaPrime n q T := mem_gammaPrimeFinset.mp hΛ_mem
    refine Finset.mem_biUnion.mpr ⟨Λ.length, ?_, mem_gammaPrimeLenFinset.mpr ⟨hΛ, rfl⟩⟩
    exact Finset.mem_Icc.mpr ⟨hΛ.1, hΛ.2.1⟩
  rw [ncard_gammaPrime_eq_card]
  calc (gammaPrimeFinset n q T).card
    _ ≤ ((Finset.Icc 1 d).biUnion (fun μ => gammaPrimeLenFinset n q T μ)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ μ ∈ Finset.Icc 1 d, (gammaPrimeLenFinset n q T μ).card :=
        Finset.card_biUnion_le
    _ = ∑ μ ∈ Finset.Icc 1 d, (gammaPrimeLen n q T μ).ncard := by
        refine Finset.sum_congr rfl fun μ _ => (ncard_gammaPrimeLen_eq_card n q T μ).symm
    _ ≤ ∑ _μ ∈ Finset.Icc 1 d, (T + 1) ^ (d * (d - 1) / 2) := by
        refine Finset.sum_le_sum fun μ hμ => ?_
        have hμd : μ ≤ d := (Finset.mem_Icc.mp hμ).2
        refine (hbound μ hμ).trans (Nat.pow_le_pow_right (Nat.succ_pos T) ?_)
        exact Nat.div_le_div_right (Nat.mul_le_mul hμd (Nat.sub_le_sub_right hμd 1))
    _ = (Finset.Icc 1 d).card * (T + 1) ^ (d * (d - 1) / 2) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = d * (T + 1) ^ (d * (d - 1) / 2) := by
        rw [Nat.card_Icc]
        simp

private theorem card_gammaT_le_two_mul (n q T : ℕ) :
    (gammaT n q T).ncard ≤ 2 * (gammaPrime n q T).ncard := by
  classical
  have hsub : gammaTFinset n q T ⊆
      gammaPrimeFinset n q T ∪ (gammaPrimeFinset n q T).image (Catlin.C87.seqPlus T) := by
    intro Λ hΛ_mem
    have hΛ : Λ ∈ gammaT n q T := mem_gammaTFinset.mp hΛ_mem
    rcases hΛ with hp | ⟨Λ₀, hp₀, rfl⟩
    · exact Finset.mem_union_left _ (mem_gammaPrimeFinset.mpr hp)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨Λ₀, mem_gammaPrimeFinset.mpr hp₀, rfl⟩)
  rw [ncard_gammaT_eq_card, ncard_gammaPrime_eq_card]
  calc (gammaTFinset n q T).card
    _ ≤ (gammaPrimeFinset n q T ∪ (gammaPrimeFinset n q T).image (Catlin.C87.seqPlus T)).card :=
        Finset.card_le_card hsub
    _ ≤ (gammaPrimeFinset n q T).card +
          ((gammaPrimeFinset n q T).image (Catlin.C87.seqPlus T)).card :=
        Finset.card_union_le _ _
    _ ≤ (gammaPrimeFinset n q T).card + (gammaPrimeFinset n q T).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (gammaPrimeFinset n q T).card := (two_mul _).symm

end Helpers

/-- [c87:aux:W8-count] Finiteness and explicit upper bounds on the cardinalities of `Γ'_μ(T)`, `Γ'(T)`, and `Γ(T)` for `1 ≤ μ ≤ d`. -/
theorem countLists {n q T : ℕ} (h : lists n q T) :
    let d : ℕ := topDim n q
    (∀ μ : ℕ, 1 ≤ μ → μ ≤ d →
      (gammaPrimeLen n q T μ).ncard ≤ (T + 1) ^ (μ * (μ - 1) / 2)) ∧
    (gammaPrime n q T).ncard ≤ d * (T + 1) ^ (d * (d - 1) / 2) ∧
    (gammaT n q T).ncard ≤ 2 * (gammaPrime n q T).ncard ∧
    (gammaT n q T).ncard ≤ 2 * d * (T + 1) ^ (d * (d - 1) / 2) ∧
    (gammaT n q T).Finite := by
  intro d
  have _hd : 1 ≤ d := h.one_le_d
  have step1 : gammaPrimeLen n q T 1 = {([1] : _root_.List ℝ)} :=
    gammaPrimeLen_one n q T
  have step2 : ∀ μ : ℕ, 1 ≤ μ →
      ∀ Λ ∈ gammaPrimeLen n q T (μ + 1), Λ.take μ ∈ gammaPrimeLen n q T μ := by
    intro μ hμ Λ hΛ
    have hlen : Λ.length = μ + 1 := hΛ.2
    exact take_mem_gammaPrimeLen hΛ.1 hμ (by omega)
  have step3 : ∀ μ : ℕ, 1 ≤ μ →
      ∀ Λ ∈ gammaPrimeLen n q T (μ + 1),
        ∃ a : ℕ → ℕ,
          (∀ i ∈ Finset.Icc 1 μ, a i < T + 1) ∧
          1 ≤ a μ ∧
          (let s : ℝ := ∑ i ∈ Finset.Ico 1 μ, (a i : ℝ) / (Λ.take μ).getD i 0
           0 < 1 - s ∧ Λ = (Λ.take μ) ++ [(a μ : ℝ) / (1 - s)]) :=
    fun _ hμ _ hΛ => step3_admArray_repr hμ hΛ
  have step4_all : ∀ μ : ℕ, 1 ≤ μ →
      (gammaPrimeLen n q T μ).ncard ≤ (T + 1) ^ (μ * (μ - 1) / 2) := by
    intro μ hμ1
    induction μ with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        rw [step1, Set.ncard_singleton]
        simp
      | succ m =>
        have hm1 : 1 ≤ m + 1 := by omega
        have hcard_succ : (gammaPrimeLen n q T (m + 2)).ncard ≤
            (gammaPrimeLen n q T (m + 1)).ncard * (T + 1) ^ (m + 1) :=
          card_gammaPrimeLen_succ_le_of_repr hm1 (step2 (m + 1) hm1) (step3 (m + 1) hm1)
        have ih' := ih hm1
        have hexp : (m + 1) * ((m + 1) - 1) / 2 + (m + 1) =
            (m + 2) * ((m + 2) - 1) / 2 := by
          have h1 : (m + 1) - 1 = m := by omega
          have h2 : (m + 2) - 1 = m + 1 := by omega
          rw [h1, h2, ← Nat.add_mul_div_left _ _ zero_lt_two]
          congr 1
          ring
        calc (gammaPrimeLen n q T (m + 2)).ncard
          _ ≤ (gammaPrimeLen n q T (m + 1)).ncard * (T + 1) ^ (m + 1) := hcard_succ
          _ ≤ (T + 1) ^ ((m + 1) * ((m + 1) - 1) / 2) * (T + 1) ^ (m + 1) :=
              Nat.mul_le_mul_right _ ih'
          _ = (T + 1) ^ ((m + 1) * ((m + 1) - 1) / 2 + (m + 1)) := (pow_add _ _ _).symm
          _ = (T + 1) ^ ((m + 2) * ((m + 2) - 1) / 2) := by rw [hexp]
  have step4 : ∀ μ : ℕ, 1 ≤ μ → μ ≤ d →
      (gammaPrimeLen n q T μ).ncard ≤ (T + 1) ^ (μ * (μ - 1) / 2) :=
    fun μ hμ1 _ => step4_all μ hμ1
  have step5 :
      (gammaPrime n q T).ncard ≤ d * (T + 1) ^ (d * (d - 1) / 2) ∧
      (gammaT n q T).ncard ≤ 2 * (gammaPrime n q T).ncard ∧
      (gammaT n q T).ncard ≤ 2 * d * (T + 1) ^ (d * (d - 1) / 2) ∧
      (gammaT n q T).Finite := by
    have hgp : (gammaPrime n q T).ncard ≤ d * (T + 1) ^ (d * (d - 1) / 2) :=
      card_gammaPrime_le_sum n q T fun μ hμ =>
        step4 μ (Finset.mem_Icc.mp hμ).1 (Finset.mem_Icc.mp hμ).2
    have hgt_le : (gammaT n q T).ncard ≤ 2 * (gammaPrime n q T).ncard :=
      card_gammaT_le_two_mul n q T
    have hgt_bound : (gammaT n q T).ncard ≤ 2 * d * (T + 1) ^ (d * (d - 1) / 2) := by
      calc (gammaT n q T).ncard
        _ ≤ 2 * (gammaPrime n q T).ncard := hgt_le
        _ ≤ 2 * (d * (T + 1) ^ (d * (d - 1) / 2)) := Nat.mul_le_mul_left 2 hgp
        _ = 2 * d * (T + 1) ^ (d * (d - 1) / 2) := (mul_assoc _ _ _).symm
    have hgt_fin : (gammaT n q T).Finite := Catlin.C87.GammaT_finite n q T
    exact ⟨hgp, hgt_le, hgt_bound, hgt_fin⟩
  exact ⟨step4, step5.1, step5.2.1, step5.2.2.1, step5.2.2.2⟩

end Catlin.C87.W8
