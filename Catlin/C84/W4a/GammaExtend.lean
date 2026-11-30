import Catlin.C84.W1a.Weight

set_option autoImplicit false

namespace Catlin.C84.W4

/-- [c84:aux:W4-gamma-extend] Extending a weight by a constant tail: for `1 ≤ v ≤ n - 1`, a finite
weight `Λ₀ ∈ Γ_n`, and a real number `lam ≥ λ_v`, the `(v + 1)`-tuple `(λ_1, …, λ_v, lam)` lies in
`Γ_{v+1}` if and only if `(λ_1, …, λ_v, lam, …, lam)` defines a weight `Λ ∈ Γ_{n, v+1}`. -/
theorem gammaExtend {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v < n)
    {Λ₀ : Weight n} (hfin : Λ₀.IsFinite)
    (lam : ℝ) (hlam : Λ₀.toRealTuple ⟨v - 1, by omega⟩ ≤ lam) :
    Fin.snoc (fun i : Fin v => Λ₀ ⟨i.val, lt_trans i.isLt hvn⟩) (lam : WithTop ℝ) ∈
        GammaN (v + 1) ↔
      ∃ Λ : Weight n,
        Λ.InGammaNV (v + 1) ∧
        ∀ i : Fin n, Λ i = if i.val < v then Λ₀ i else (lam : WithTop ℝ) := by
  let τ : Fin (v + 1) → WithTop ℝ :=
    Fin.snoc (fun i : Fin v => Λ₀ ⟨i.val, lt_trans i.isLt hvn⟩) (lam : WithTop ℝ)
  let extVal : Fin n → WithTop ℝ :=
    fun i : Fin n => if i.val < v then Λ₀ i else (lam : WithTop ℝ)
  have hvn_le : v + 1 ≤ n := Nat.succ_le_of_lt hvn
  have step1 :
      (∀ j : Fin (v + 1), τ j = extVal ⟨j.val, lt_of_lt_of_le j.isLt hvn_le⟩) ∧
      (∀ k : Fin (v + 1),
        (τ k = ⊤ ∨ ∃ a : Fin (v + 1) → ℕ, 1 ≤ a k ∧
          (∑ j ∈ Finset.Iic k, (a j : ℝ) * wtRecip (τ j)) = 1) ↔
        (extVal ⟨k.val, lt_of_lt_of_le k.isLt hvn_le⟩ = ⊤ ∨
          ∃ b : Fin n → ℕ, 1 ≤ b ⟨k.val, lt_of_lt_of_le k.isLt hvn_le⟩ ∧
            (∑ j ∈ Finset.Iic (⟨k.val, lt_of_lt_of_le k.isLt hvn_le⟩ : Fin n),
              (b j : ℝ) * wtRecip (extVal j)) = 1)) ∧
      ((∀ i : Fin n, (1 : WithTop ℝ) ≤ extVal i) ∧ Monotone extVal) ∧
      ((∀ i : Fin (v + 1), (1 : WithTop ℝ) ≤ τ i) ∧ Monotone τ) := by
    have hτ_eq : ∀ j : Fin (v + 1), τ j = extVal ⟨j.val, lt_of_lt_of_le j.isLt hvn_le⟩ := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [τ, extVal]
      · simp [τ, extVal, i.isLt]
    have hadm_iff : ∀ k : Fin (v + 1),
        (τ k = ⊤ ∨ ∃ a : Fin (v + 1) → ℕ, 1 ≤ a k ∧
          (∑ j ∈ Finset.Iic k, (a j : ℝ) * wtRecip (τ j)) = 1) ↔
        (extVal ⟨k.val, lt_of_lt_of_le k.isLt hvn_le⟩ = ⊤ ∨
          ∃ b : Fin n → ℕ, 1 ≤ b ⟨k.val, lt_of_lt_of_le k.isLt hvn_le⟩ ∧
            (∑ j ∈ Finset.Iic (⟨k.val, lt_of_lt_of_le k.isLt hvn_le⟩ : Fin n),
              (b j : ℝ) * wtRecip (extVal j)) = 1) := by
      intro k
      let k' : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt hvn_le⟩
      constructor
      · rintro (htop | ⟨a, ha, hsum⟩)
        · left
          rwa [← hτ_eq k]
        · right
          let b : Fin n → ℕ := fun j => if hj : j.val < v + 1 then a ⟨j.val, hj⟩ else 0
          refine ⟨b, ?_, ?_⟩
          · simpa only [b, k', k.isLt, ↓reduceDIte] using ha
          · rw [← hsum]
            refine Finset.sum_bij
              (fun (j : Fin n) (hj : j ∈ Finset.Iic k') =>
                ⟨j.val, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)) k.isLt⟩)
              ?_ ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_Iic.mpr
                (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)))
            · intro j₁ _ j₂ _ heq
              exact Fin.ext (congrArg (fun x : Fin (v + 1) => x.val) heq)
            · intro m hm
              have hmn : m.val < n := lt_of_lt_of_le m.isLt hvn_le
              exact ⟨⟨m.val, hmn⟩,
                Finset.mem_Iic.mpr
                  (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hm))),
                rfl⟩
            · intro j hj
              have hj_lt : j.val < v + 1 :=
                lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)) k.isLt
              have hb_eq : b j = a ⟨j.val, hj_lt⟩ := by simp only [b, hj_lt, ↓reduceDIte]
              have hτ_j : τ ⟨j.val, hj_lt⟩ = extVal j := hτ_eq ⟨j.val, hj_lt⟩
              rw [hb_eq, hτ_j]
      · rintro (htop | ⟨b, hb, hsum⟩)
        · left
          rwa [hτ_eq k]
        · right
          let a : Fin (v + 1) → ℕ := fun j => b ⟨j.val, lt_of_lt_of_le j.isLt hvn_le⟩
          refine ⟨a, hb, ?_⟩
          rw [← hsum]
          refine Finset.sum_bij
            (fun (j : Fin (v + 1)) (_ : j ∈ Finset.Iic k) =>
              (⟨j.val, lt_of_lt_of_le j.isLt hvn_le⟩ : Fin n))
            ?_ ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_Iic.mpr
              (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)))
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
          · intro m hm
            have hmv : m.val < v + 1 :=
              lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hm)) k.isLt
            exact ⟨⟨m.val, hmv⟩,
              Finset.mem_Iic.mpr
                (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hm))),
              rfl⟩
          · intro j _
            rw [hτ_eq j]
    let iv : Fin n := ⟨v - 1, by omega⟩
    have hiv_le_lam : Λ₀ iv ≤ (lam : WithTop ℝ) := by
      rw [← Λ₀.coe_toRealTuple_of_ne_top (hfin iv)]
      exact WithTop.coe_le_coe.mpr hlam
    have hone_le_lam : (1 : WithTop ℝ) ≤ (lam : WithTop ℝ) :=
      le_trans (Λ₀.one_le iv) hiv_le_lam
    have hext_one_le : ∀ i : Fin n, (1 : WithTop ℝ) ≤ extVal i := by
      intro i
      dsimp [extVal]
      split_ifs with hi
      · exact Λ₀.one_le i
      · exact hone_le_lam
    have hext_mono : Monotone extVal := by
      intro i j hij
      dsimp [extVal]
      split_ifs with hi hj
      · exact Λ₀.mono hij
      · have hi_le_iv : i ≤ iv := Fin.mk_le_mk.mpr (by omega)
        exact le_trans (Λ₀.mono hi_le_iv) hiv_le_lam
      · exfalso
        have hij_val : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hij
        omega
      · exact le_rfl
    have hτ_one_le : ∀ i : Fin (v + 1), (1 : WithTop ℝ) ≤ τ i := by
      intro i
      rw [hτ_eq i]
      exact hext_one_le _
    have hτ_mono : Monotone τ := by
      intro i j hij
      rw [hτ_eq i, hτ_eq j]
      exact hext_mono (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp hij))
    exact ⟨hτ_eq, hadm_iff, ⟨hext_one_le, hext_mono⟩, ⟨hτ_one_le, hτ_mono⟩⟩
  have step2 :
      (∃ Λ : Weight n, Λ.InGammaNV (v + 1) ∧ ∀ i : Fin n, Λ i = extVal i) →
        τ ∈ GammaN (v + 1) := by
    rintro ⟨Λ, _, hΛ⟩
    have hΛ_eq : (⇑Λ : Fin n → WithTop ℝ) = extVal := funext hΛ
    refine ⟨step1.2.2.2.1, step1.2.2.2.2, fun k => ?_⟩
    rw [step1.2.1 k, ← hΛ_eq]
    exact Λ.adm ⟨k.val, lt_of_lt_of_le k.isLt hvn_le⟩
  have step3 :
      τ ∈ GammaN (v + 1) →
        ∃ Λ : Weight n, Λ.InGammaNV (v + 1) ∧ ∀ i : Fin n, Λ i = extVal i := by
    intro hτ
    have hext_wt : IsWeightTuple extVal := by
      refine ⟨step1.2.2.1.1, step1.2.2.1.2, fun k => ?_⟩
      by_cases hk : k.val < v + 1
      · exact (step1.2.1 ⟨k.val, hk⟩).mp (hτ.2.2 ⟨k.val, hk⟩)
      · rcases hτ.2.2 (Fin.last v) with htop | ⟨a, ha_last, hsum⟩
        · exfalso
          have hlast : τ (Fin.last v) = (lam : WithTop ℝ) := by
            simp [τ]
          rw [hlast] at htop
          exact WithTop.coe_ne_top htop
        · right
          let a' : Fin n → ℕ := fun j =>
            if hj : j.val < v then a (Fin.castSucc ⟨j.val, hj⟩)
            else if j = k then a (Fin.last v)
            else 0
          have hk_not_lt_v : ¬ k.val < v := by omega
          refine ⟨a', ?_, ?_⟩
          · simpa [a', hk_not_lt_v] using ha_last
          · have hIic_last : Finset.Iic (Fin.last v) = Finset.univ := by
              ext j
              simp [Fin.le_last]
            rw [hIic_last, Fin.sum_univ_castSucc] at hsum
            have hsplit : Finset.Iic k = insert k ((Finset.Iic k).erase k) :=
              (Finset.insert_erase (Finset.mem_Iic.mpr le_rfl)).symm
            rw [hsplit, Finset.sum_insert (Finset.notMem_erase k _)]
            have hk_term :
                (a' k : ℝ) * wtRecip (extVal k) =
                  (a (Fin.last v) : ℝ) * wtRecip (τ (Fin.last v)) := by
              have ha'k : a' k = a (Fin.last v) := by
                simp [a', hk_not_lt_v]
              have hextk : extVal k = τ (Fin.last v) := by
                simp [extVal, τ, hk_not_lt_v]
              rw [ha'k, hextk]
            have hrest :
                ∑ j ∈ (Finset.Iic k).erase k, (a' j : ℝ) * wtRecip (extVal j) =
                  ∑ i : Fin v, (a (Fin.castSucc i) : ℝ) * wtRecip (τ (Fin.castSucc i)) := by
              have hsub :
                  ∑ j ∈ (Finset.Iic k).erase k, (a' j : ℝ) * wtRecip (extVal j) =
                    ∑ j ∈ ((Finset.Iic k).erase k).filter (fun j : Fin n => j.val < v),
                      (a' j : ℝ) * wtRecip (extVal j) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
                have hj_nv : ¬ j.val < v := fun hvj => hnot (Finset.mem_filter.mpr ⟨hj, hvj⟩)
                have hjk : j ≠ k := Finset.ne_of_mem_erase hj
                have ha'j : a' j = 0 := by
                  simp [a', hj_nv, hjk]
                simp [ha'j]
              rw [hsub]
              refine Finset.sum_bij
                (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin v))
                ?_ ?_ ?_ ?_
              · intro _ _
                exact Finset.mem_univ _
              · intro j₁ _ j₂ _ heq
                exact Fin.ext (congrArg (fun x : Fin v => x.val) heq)
              · intro i _
                let j : Fin n := ⟨i.val, lt_trans i.isLt hvn⟩
                have hjk : j ≠ k := by
                  intro heq
                  have hval : j.val = k.val := congrArg Fin.val heq
                  have hi_lt : i.val < v := i.isLt
                  dsimp [j] at hval
                  omega
                have hj_le : j ≤ k := Fin.mk_le_mk.mpr (by have := i.isLt; omega)
                exact ⟨j,
                  Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr ⟨hjk, Finset.mem_Iic.mpr hj_le⟩, i.isLt⟩,
                  rfl⟩
              · intro j hj
                have hj_lt : j.val < v := (Finset.mem_filter.mp hj).2
                have ha'j : a' j = a (Fin.castSucc ⟨j.val, hj_lt⟩) := by
                  simp [a', hj_lt]
                have hextj : extVal j = τ (Fin.castSucc ⟨j.val, hj_lt⟩) := by
                  simp only [extVal, hj_lt, ↓reduceIte, τ, Fin.snoc_castSucc]
                rw [ha'j, hextj]
            rw [hk_term, hrest, add_comm]
            exact hsum
    let Λ : Weight n := Weight.ofIsWeightTuple hext_wt
    refine ⟨Λ, ?_, fun _ => rfl⟩
    intro i j hi hj
    change extVal i = extVal j
    have hi_not : ¬ i.val < v := by omega
    have hj_not : ¬ j.val < v := by omega
    simp [extVal, hi_not, hj_not]
  exact ⟨step3, step2⟩

end Catlin.C84.W4
