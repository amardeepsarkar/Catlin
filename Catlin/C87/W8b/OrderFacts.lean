import Catlin.C87.W8b.Lists

set_option autoImplicit false

namespace Catlin.C87.W8

/-- [c87:aux:W8-order] Extremal elements, prefix comparisons, `Λ⁺` order preservation on `Γ'_d(T)`, and length-`(d+1)` characterization for the lexicographic order on `Γ(T)`. -/
theorem orderFacts {n q T : ℕ} (h : lists n q T) :
    let d : ℕ := topDim n q
    (thetaMax d T ∈ gammaT n q T ∧
      ∀ Λ ∈ gammaT n q T, Λ ≤ thetaMax d T) ∧
    (∀ Θ ∈ gammaPrimeTop n q T, ∀ Θ' ∈ gammaPrimeTop n q T,
      Θ < Θ' → listPlus T Θ < listPlus T Θ') ∧
    (∀ Θ ∈ gammaPrime n q T, Θ < listPlus T Θ) ∧
    (thetaMin d ∈ gammaPrimeTop n q T ∧
      (∀ Θ ∈ gammaPrimeTop n q T, thetaMin d ≤ Θ) ∧
      {Λ ∈ gammaT n q T | Λ < listPlus T (thetaMin d)} =
        (fun μ : ℕ => (thetaMin d).take μ) '' Set.Icc 1 d) ∧
    (∀ Λ ∈ gammaT n q T, Λ.length = d + 1 → Λ.getLast? = some (T : ℝ)) := by
  intro d
  have hd1 : 1 ≤ d := one_le_topDim n q
  have hd0 : d ≠ 0 := by omega
  have step1 : thetaMax d T ∈ gammaT n q T ∧ thetaMin d ∈ gammaPrimeTop n q T :=
    ⟨thetaMax_mem_gammaT h.two_le_T, thetaMin_mem_gammaPrimeTop h.two_le_T⟩
  have step2 : ∀ Λ ∈ gammaT n q T, Λ.length = d + 1 → Λ.getLast? = some (T : ℝ) := by
    intro Λ hΛ hlen
    rcases hΛ with hgp | ⟨Λ₀, _, rfl⟩
    · have hle : Λ.length ≤ d := hgp.2.1
      omega
    · simp [Catlin.C87.seqPlus]
  have step3 : ∀ Λ ∈ gammaT n q T, Λ ≤ thetaMax d T := by
    intro Λ hΛ
    obtain ⟨_, h0, h2T, _⟩ := Catlin.C87.mem_GammaT_bounds h.two_le_T hΛ
    have hlen : Λ.length ≤ (thetaMax d T).length := by
      rw [length_thetaMax]
      rcases hΛ with hgp | ⟨Λ₀, hgp, rfl⟩
      · have hle : Λ.length ≤ d := hgp.2.1
        omega
      · have hle : Λ₀.length ≤ d := hgp.2.1
        rw [Catlin.C87.length_seqPlus]
        omega
    refine Catlin.Cited.listLex_le_of_length_le_of_getElem_le hlen fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [h0 hi]
      simp [thetaMax]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hmax_get : (thetaMax d T)[j + 1]'(Nat.lt_of_lt_of_le hi hlen) = (T : ℝ) := by
        simp [thetaMax]
      rw [hmax_get]
      exact (h2T (j + 1) hi hipos).2
  have step4 :
      (∀ Θ ∈ gammaPrimeTop n q T, ∀ Θ' ∈ gammaPrimeTop n q T,
        Θ < Θ' → listPlus T Θ < listPlus T Θ') ∧
      (∀ Θ ∈ gammaPrime n q T, Θ < listPlus T Θ) := by
    refine ⟨fun Θ hΘ Θ' hΘ' hlt => ?_, fun Θ _ => Catlin.C87.lt_seqPlus T Θ⟩
    have hlen : Θ.length = Θ'.length := hΘ.2.trans hΘ'.2.symm
    exact (Catlin.Cited.listLex_append_lt_append_of_length_eq hlen [(T : ℝ)]).mpr hlt
  have step5 :
      (∀ Θ ∈ gammaPrimeTop n q T, thetaMin d ≤ Θ) ∧
      {Λ ∈ gammaT n q T | Λ < listPlus T (thetaMin d)} =
        (fun μ : ℕ => (thetaMin d).take μ) '' Set.Icc 1 d := by
    refine ⟨?_, ?_⟩
    · intro Θ hΘ
      have hlen : (thetaMin d).length ≤ Θ.length := by
        rw [length_thetaMin, hΘ.2]
      refine Catlin.Cited.listLex_le_of_length_le_of_getElem_le hlen fun i hi => ?_
      have hi_len : i < Θ.length := Nat.lt_of_lt_of_le hi hlen
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · have hΘ0 : Θ[0]'hi_len = 1 := hΘ.1.2.2.1 hi_len
        have hmin0 : (thetaMin d)[0]'hi = 1 := by
          simp [thetaMin, constTailList, hd0]
        rw [hmin0, hΘ0]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hmin_get : (thetaMin d)[j + 1]'hi = 2 := by
          simp [thetaMin, constTailList, hd0]
        rw [hmin_get]
        exact (hΘ.1.2.2.2.1 (j + 1) hi_len hipos).1
    · ext Λ
      constructor
      · rintro ⟨hΛ, hlt⟩
        obtain ⟨h1, h0, h2T, _⟩ := Catlin.C87.mem_GammaT_bounds h.two_le_T hΛ
        have hge : ∀ (i : ℕ) (hi : i < Λ.length) (his : i < (thetaMin d ++ [(T : ℝ)]).length),
            (thetaMin d ++ [(T : ℝ)])[i]'his ≤ Λ[i]'hi := by
          intro i hi his
          have his_d : i < d + 1 := by
            simpa [_root_.List.length_append, _root_.List.length_singleton, length_thetaMin] using his
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · have hmin0 : (thetaMin d ++ [(T : ℝ)])[0]'his = 1 := by
              rw [_root_.List.getElem_append_left (by rw [length_thetaMin]; exact hd1)]
              simp [thetaMin, constTailList, hd0]
            rw [hmin0, h0 hi]
          · by_cases hid : i < d
            · have hmin_i : (thetaMin d ++ [(T : ℝ)])[i]'his = 2 := by
                rw [_root_.List.getElem_append_left (by rw [length_thetaMin]; exact hid)]
                obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
                simp [thetaMin, constTailList, hd0]
              rw [hmin_i]
              exact (h2T i hi hipos).1
            · have hieq : i = d := by omega
              have hΛlen : Λ.length = d + 1 := by
                have hle : Λ.length ≤ d + 1 := by
                  rcases hΛ with hgp | ⟨Λ₀, hgp, rfl⟩
                  · have : Λ.length ≤ d := hgp.2.1; omega
                  · have : Λ₀.length ≤ d := hgp.2.1
                    rw [Catlin.C87.length_seqPlus]; omega
                omega
              have hlast : Λ.getLast? = some (T : ℝ) := step2 Λ hΛ hΛlen
              have hne : Λ ≠ [] := by intro hnil; simp [hnil] at hΛlen
              rw [_root_.List.getLast?_eq_getLast_of_ne_nil hne, _root_.List.getLast_eq_getElem] at hlast
              have hΛ_i : Λ[i]'hi = (T : ℝ) := by
                have hidx : Λ[Λ.length - 1]'(Nat.sub_lt (by omega) zero_lt_one) = Λ[i]'hi := by
                  congr 1
                  omega
                rw [← hidx]
                exact Option.some.inj hlast
              have hmin_i : (thetaMin d ++ [(T : ℝ)])[i]'his = (T : ℝ) := by
                rw [_root_.List.getElem_append_right (by rw [length_thetaMin]; omega)]
                simp [length_thetaMin, hieq]
              rw [hmin_i, hΛ_i]
        have hpre : Λ <+: thetaMin d :=
          (Catlin.Cited.listLex_lt_append_singleton_iff_isPrefix hge).mp hlt
        rcases hpre with ⟨t, ht⟩
        have hlen_le : Λ.length ≤ d := by
          have := congrArg _root_.List.length ht
          rw [_root_.List.length_append, length_thetaMin] at this
          omega
        refine ⟨Λ.length, ⟨h1, hlen_le⟩, ?_⟩
        dsimp only
        rw [← ht, _root_.List.take_left]
      · rintro ⟨μ, ⟨h1, hμ⟩, rfl⟩
        refine ⟨Catlin.C87.subset_GammaT n q T
            (take_mem_gammaPrimeLen step1.2.1 h1 (by simpa [length_thetaMin] using hμ)).1, ?_⟩
        have hle : (thetaMin d).take μ ≤ thetaMin d :=
          Catlin.Cited.listLex_le_of_isPrefix (_root_.List.take_prefix μ (thetaMin d))
        exact lt_of_le_of_lt hle (Catlin.C87.lt_seqPlus T (thetaMin d))
  exact ⟨⟨step1.1, step3⟩, step4.1, step4.2, ⟨step1.2, step5.1, step5.2⟩, step2⟩

end Catlin.C87.W8
