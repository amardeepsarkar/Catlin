import Catlin.C87.W7a1.GammaPrime

set_option autoImplicit false

namespace Catlin.C87

private theorem list_getD_eq_getElem (l : _root_.List ℝ) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := by
  simp [hi]

private noncomputable def arrayEntry {n T : ℕ} (A : Fin n → Fin n → Fin (T + 1)) (k i : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k - 1 < n ∧ 1 ≤ i ∧ i - 1 < n then
    ((A ⟨k - 1, h.2.1⟩ ⟨i - 1, h.2.2.2⟩).val : ℝ)
  else 0

private noncomputable def arraySeq {n T : ℕ} (A : Fin n → Fin n → Fin (T + 1)) : ℕ → _root_.List ℝ
  | 0 => []
  | 1 => [1]
  | r + 2 =>
      let prev := arraySeq A (r + 1)
      let s := ∑ i ∈ Finset.Ico 1 (r + 1), arrayEntry A (r + 1) i / prev.getD i 0
      prev ++ [arrayEntry A (r + 1) (r + 1) / (1 - s)]

/-- [c87:aux:W7a-GammaT-finite] The sets `Γ'(T)` and `Γ(T)` are finite, with
`|Γ(T)| ≤ 2 |Γ'(T)|` and `|Γ'(T)| ≤ (n - q + 1) (T + 1)^(n^2)`. -/
theorem gammaPrimeFinite (n q T : ℕ) :
    (GammaPrime n q T).Finite ∧
    (GammaT n q T).Finite ∧
    (GammaT n q T).ncard ≤ 2 * (GammaPrime n q T).ncard ∧
    (GammaPrime n q T).ncard ≤ (n - q + 1) * (T + 1) ^ (n ^ 2) := by
  -- Step 1: Admissibility array entries satisfy 0 ≤ a^k_i ≤ T for 1 ≤ i ≤ k < Λ.length.
  have step1 : ∀ {Λ : _root_.List ℝ}, Λ ∈ GammaPrime n q T →
      ∀ (k : ℕ), 1 ≤ k → k < Λ.length →
        ∃ a : ℕ → ℕ, HasAdmArray Λ k a ∧ ∀ i ∈ Finset.Icc 1 k, a i ≤ T := by
    intro Λ hΛ k hk1 hk
    obtain ⟨a, ha1, hsum⟩ := hΛ.2.2.2.2.2 k hk1 hk
    refine ⟨a, ⟨ha1, hsum⟩, fun i hi => ?_⟩
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    have hi_lt : i < Λ.length := Nat.lt_of_le_of_lt hik hk
    have hget : Λ.getD i 0 = Λ[i]'hi_lt := list_getD_eq_getElem Λ hi_lt
    have h2 : 2 ≤ Λ[i]'hi_lt ∧ Λ[i]'hi_lt ≤ (T : ℝ) := hΛ.2.2.2.1 i hi_lt hi1
    have hpos : 0 < Λ.getD i 0 := by rw [hget]; linarith
    have hnonneg : ∀ j ∈ Finset.Icc 1 k, 0 ≤ (a j : ℝ) / Λ.getD j 0 := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      have hj_lt : j < Λ.length := Nat.lt_of_le_of_lt hjk hk
      have hget_j : Λ.getD j 0 = Λ[j]'hj_lt := list_getD_eq_getElem Λ hj_lt
      have h2_j := (hΛ.2.2.2.1 j hj_lt hj1).1
      exact div_nonneg (Nat.cast_nonneg _) (by rw [hget_j]; linarith)
    have hsingle : (a i : ℝ) / Λ.getD i 0 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum hnonneg hi
    have hai_le : (a i : ℝ) ≤ (T : ℝ) := by
      have hle1 : (a i : ℝ) ≤ Λ.getD i 0 := (div_le_one hpos).mp hsingle
      rw [hget] at hle1
      exact hle1.trans h2.2
    exact_mod_cast hai_le
  -- Step 2: For 1 ≤ k < Λ.length, 1 - ∑_{i < k} a^k_i / τ_i = a^k_k / τ_k > 0 and τ_k = a^k_k / (1 - ∑_{i=1}^{k-1} a^k_i / τ_i).
  have step2 : ∀ {Λ : _root_.List ℝ}, Λ ∈ GammaPrime n q T →
      ∀ {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Λ.length) {a : ℕ → ℕ},
        HasAdmArray Λ k a →
          0 < (a k : ℝ) / Λ[k]'hk ∧
          1 - (∑ i ∈ Finset.Ico 1 k, (a i : ℝ) / Λ.getD i 0) = (a k : ℝ) / Λ[k]'hk ∧
          Λ[k]'hk = (a k : ℝ) / (1 - ∑ i ∈ Finset.Ico 1 k, (a i : ℝ) / Λ.getD i 0) := by
    intro Λ hΛ k hk1 hk a ⟨hak_pos, hsum⟩
    have h2k : 2 ≤ Λ[k]'hk := (hΛ.2.2.2.1 k hk hk1).1
    have hτ_pos : 0 < Λ[k]'hk := by linarith
    have hak_ge1 : (1 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast hak_pos
    have hak_pos_r : 0 < (a k : ℝ) := by linarith
    have hterm_pos : 0 < (a k : ℝ) / Λ[k]'hk := div_pos hak_pos_r hτ_pos
    have hsplit : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnotmem : k ∉ Finset.Ico 1 k := by simp
    have hget : Λ.getD k 0 = Λ[k]'hk := list_getD_eq_getElem Λ hk
    have hsum' : (a k : ℝ) / Λ[k]'hk +
        (∑ i ∈ Finset.Ico 1 k, (a i : ℝ) / Λ.getD i 0) = 1 := by
      rw [← hget]
      have hs := hsum
      rwa [hsplit, Finset.sum_insert hnotmem] at hs
    have hdiff : 1 - (∑ i ∈ Finset.Ico 1 k, (a i : ℝ) / Λ.getD i 0) = (a k : ℝ) / Λ[k]'hk := by
      linarith
    have hrec : Λ[k]'hk = (a k : ℝ) / (1 - ∑ i ∈ Finset.Ico 1 k, (a i : ℝ) / Λ.getD i 0) := by
      rw [hdiff, div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt hak_pos_r)]
    exact ⟨hterm_pos, hdiff, hrec⟩
  -- Step 3: Every Λ ∈ Γ'(T) equals arraySeq A m for some m ∈ [1, n - q + 1] and A : Fin n → Fin n → Fin (T + 1).
  have step3 : ∀ {Λ : _root_.List ℝ}, Λ ∈ GammaPrime n q T →
      ∃ m ∈ Finset.Icc 1 (n - q + 1), ∃ A : Fin n → Fin n → Fin (T + 1), Λ = arraySeq A m := by
    intro Λ hΛ
    classical
    refine ⟨Λ.length, Finset.mem_Icc.mpr ⟨hΛ.1, hΛ.2.1⟩, ?_⟩
    have hadm : ∀ k : Fin n, k.val + 1 < Λ.length →
        ∃ a : ℕ → ℕ, HasAdmArray Λ (k.val + 1) a ∧ ∀ i ∈ Finset.Icc 1 (k.val + 1), a i ≤ T :=
      fun k hk => step1 hΛ (k.val + 1) (by omega) hk
    let aFn : Fin n → ℕ → ℕ := fun k =>
      if hk : k.val + 1 < Λ.length then Classical.choose (hadm k hk) else fun _ => 0
    have haFn_spec : ∀ k : Fin n, (hk : k.val + 1 < Λ.length) →
        HasAdmArray Λ (k.val + 1) (aFn k) ∧ ∀ i ∈ Finset.Icc 1 (k.val + 1), aFn k i ≤ T := by
      intro k hk
      dsimp only [aFn]
      simp only [hk, ↓reduceDIte]
      exact Classical.choose_spec (hadm k hk)
    let A : Fin n → Fin n → Fin (T + 1) := fun k i =>
      if hki : k.val + 1 < Λ.length ∧ i.val ≤ k.val then
        ⟨aFn k (i.val + 1),
          Nat.lt_succ_of_le ((haFn_spec k hki.1).2 (i.val + 1)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))⟩
      else ⟨0, Nat.zero_lt_succ T⟩
    refine ⟨A, ?_⟩
    have htake : ∀ k : ℕ, k ≤ Λ.length → arraySeq A k = Λ.take k := by
      intro k
      induction k with
      | zero => intro _; simp [arraySeq]
      | succ k' ih =>
        cases k' with
        | zero =>
          intro hk
          apply _root_.List.ext_getElem
          · simp [arraySeq]; omega
          · intro i hi₁ hi₂
            have hi0 : i = 0 := by simp [arraySeq] at hi₁; omega
            subst hi0
            rw [_root_.List.getElem_take, hΛ.2.2.1 hΛ.1]
            rfl
        | succ r =>
          intro hk
          have hprev : arraySeq A (r + 1) = Λ.take (r + 1) := ih (by omega)
          have hr_lt : r + 1 < Λ.length := hk
          have hr_n : r < n := by have := hΛ.2.1; omega
          let kIdx : Fin n := ⟨r, hr_n⟩
          have hk_lt : kIdx.val + 1 < Λ.length := hr_lt
          obtain ⟨hadm_k, _⟩ := haFn_spec kIdx hk_lt
          have hA_eq : ∀ i ∈ Finset.Icc 1 (r + 1), arrayEntry A (r + 1) i = (aFn kIdx i : ℝ) := by
            intro i hi
            obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
            have hi_n : i - 1 < n := by omega
            have hcond : 1 ≤ r + 1 ∧ (r + 1) - 1 < n ∧ 1 ≤ i ∧ i - 1 < n :=
              ⟨by omega, by omega, hi1, hi_n⟩
            have hki : (⟨(r + 1) - 1, hcond.2.1⟩ : Fin n).val + 1 < Λ.length ∧
                (⟨i - 1, hcond.2.2.2⟩ : Fin n).val ≤ (⟨(r + 1) - 1, hcond.2.1⟩ : Fin n).val := by
              simp; omega
            have hi_sub : i - 1 + 1 = i := by omega
            have hidx_eq : (⟨(r + 1) - 1, hcond.2.1⟩ : Fin n) = kIdx := by ext; simp [kIdx]
            dsimp only [arrayEntry, A]
            simp only [hcond, and_self, ↓reduceDIte, hki]
            change ((aFn ⟨r + 1 - 1, hcond.2.1⟩ (i - 1 + 1) : ℕ) : ℝ) = (aFn kIdx i : ℝ)
            rw [hidx_eq, hi_sub]
          have hs_eq : (∑ i ∈ Finset.Ico 1 (r + 1),
              arrayEntry A (r + 1) i / (arraySeq A (r + 1)).getD i 0) =
              ∑ i ∈ Finset.Ico 1 (r + 1), (aFn kIdx i : ℝ) / Λ.getD i 0 := by
            rw [hprev]
            refine Finset.sum_congr rfl fun i hi => ?_
            obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi
            have hi_m : i < Λ.length := by omega
            have htake_len : i < (Λ.take (r + 1)).length := by simp; omega
            have hget_eq : (Λ.take (r + 1)).getD i 0 = Λ.getD i 0 := by
              rw [list_getD_eq_getElem _ htake_len, list_getD_eq_getElem _ hi_m,
                _root_.List.getElem_take]
            rw [hA_eq i (Finset.mem_Icc.mpr ⟨hi1, Nat.le_of_lt hilt⟩), hget_eq]
          have hdiag : arrayEntry A (r + 1) (r + 1) = (aFn kIdx (r + 1) : ℝ) :=
            hA_eq (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          have hstep2_k := (step2 hΛ (by omega) hr_lt hadm_k).2.2
          have hval : arrayEntry A (r + 1) (r + 1) /
              (1 - ∑ i ∈ Finset.Ico 1 (r + 1),
                arrayEntry A (r + 1) i / (arraySeq A (r + 1)).getD i 0) = Λ[r + 1]'hr_lt := by
            rw [hdiag, hs_eq]
            exact hstep2_k.symm
          dsimp only [arraySeq]
          rw [hval, hprev, ← _root_.List.take_append_getElem hr_lt]
    simpa using (htake Λ.length le_rfl).symm
  -- Step 4: Γ'(T) is covered by the finite product of size (n - q + 1)(T + 1)^(n^2), and Λ ↦ Λ^+ gives |Γ(T)| ≤ 2 |Γ'(T)|.
  have step4 :
      (GammaPrime n q T).Finite ∧
      (GammaT n q T).Finite ∧
      (GammaT n q T).ncard ≤ 2 * (GammaPrime n q T).ncard ∧
      (GammaPrime n q T).ncard ≤ (n - q + 1) * (T + 1) ^ (n ^ 2) := by
    let P := { m : ℕ // m ∈ Finset.Icc 1 (n - q + 1) } × (Fin n → Fin n → Fin (T + 1))
    let f : P → _root_.List ℝ := fun p => arraySeq p.2 p.1.val
    have hsub : GammaPrime n q T ⊆ Set.range f := by
      intro Λ hΛ
      obtain ⟨m, hm, A, rfl⟩ := step3 hΛ
      exact ⟨(⟨m, hm⟩, A), rfl⟩
    have hGp_fin : (GammaPrime n q T).Finite :=
      (Set.finite_range f).subset hsub
    have hGt_fin : (GammaT n q T).Finite :=
      hGp_fin.union (hGp_fin.image (seqPlus T))
    have hcard_Gt : (GammaT n q T).ncard ≤ 2 * (GammaPrime n q T).ncard := by
      have h1 : (GammaT n q T).ncard ≤
          (GammaPrime n q T).ncard + (seqPlus T '' GammaPrime n q T).ncard :=
        Set.ncard_union_le (GammaPrime n q T) (seqPlus T '' GammaPrime n q T)
      have h2 : (seqPlus T '' GammaPrime n q T).ncard ≤ (GammaPrime n q T).ncard :=
        Set.ncard_image_le hGp_fin
      omega
    have hcard_Gp : (GammaPrime n q T).ncard ≤ (n - q + 1) * (T + 1) ^ (n ^ 2) := by
      have h1 : (GammaPrime n q T).ncard ≤ (Set.range f).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_range f)
      have h2 : (Set.range f).ncard ≤ Fintype.card P := by
        rw [← Set.image_univ]
        calc (f '' Set.univ).ncard
            ≤ (Set.univ : Set P).ncard := Set.ncard_image_le (Set.toFinite Set.univ)
          _ = Fintype.card P := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      have hcard_P : Fintype.card P = (n - q + 1) * (T + 1) ^ (n ^ 2) := by
        dsimp only [P]
        rw [Fintype.card_prod, Fintype.card_coe, Nat.card_Icc]
        simp only [Fintype.card_fun, Fintype.card_fin]
        rw [← pow_mul, ← sq]
        have hIcc : n - q + 1 + 1 - 1 = n - q + 1 := by omega
        rw [hIcc]
      omega
    exact ⟨hGp_fin, hGt_fin, hcard_Gt, hcard_Gp⟩
  exact step4

end Catlin.C87
