import Catlin.C87.W8b.Scales
import Catlin.C87.W8b.OrderFacts

set_option autoImplicit false

namespace Catlin.C87.W8

/-- [c87:aux:W8-scale-facts] Recursive and closed-form scale hierarchy properties of `m(Λ)`, `δ_s(Λ)`, `A_l`, and `ρ_l` on `Γ(T)` and `Γ'_d(T)`. -/
theorem scaleFacts {n q T : ℕ} (h : lists n q T) :
    let d : ℕ := topDim n q
    let L : ℕ := topCountL n q T
    (∀ s ∈ Set.Ioo (0 : ℝ) 1,
      scales n q T s (thetaMax d T) = s ∧
      ∀ Λ ∈ gammaT n q T, ∀ Λ' ∈ gammaT n q T,
        Λ < Λ' →
        (∀ Λ'' ∈ gammaT n q T, ¬ (Λ < Λ'' ∧ Λ'' < Λ')) →
        scales n q T s Λ = (scales n q T s Λ') ^ scaleBeta T n) ∧
    (∀ Λ ∈ gammaT n q T, ∀ Λ' ∈ gammaT n q T,
      Λ < Λ' → scaleRank n q T Λ' + 1 ≤ scaleRank n q T Λ) ∧
    (expA n q T 1 = 1 ∧
      (∀ l : ℕ, 2 ≤ l → l ≤ L → scaleBeta T n * expA n q T (l - 1) ≤ expA n q T l) ∧
      (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ ≤ L → expA n q T l₁ ≤ expA n q T l₂) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        rhoScale n q T s 1 = s ∧
        (∀ l : ℕ, 1 ≤ l → l ≤ L → rhoScale n q T s l ≤ s) ∧
        (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ ≤ L →
          rhoScale n q T s l₂ ≤ rhoScale n q T s l₁))) ∧
    (scaleRank n q T (listPlus T (thetaLast n q T)) = (gammaT n q T).ncard - d - 1 ∧
      expALast n q T = T ^ (2 * n * ((gammaT n q T).ncard - d - 1))) := by
  intro d L
  have ord := orderFacts h
  have hd1 : 1 ≤ d := one_le_topDim n q
  have hL1 : 1 ≤ L := one_le_topCountL h.two_le_T
  -- Step 1 (b): transitivity of `<` on `Γ(T)` gives `m(Λ') + 1 ≤ m(Λ)` for `Λ < Λ'`.
  have step1 :
      ∀ Λ ∈ gammaT n q T, ∀ Λ' ∈ gammaT n q T,
        Λ < Λ' → scaleRank n q T Λ' + 1 ≤ scaleRank n q T Λ := by
    intro Λ _ Λ' hΛ' hlt
    exact Catlin.C87.deltaRank_add_one_le_of_lt hΛ' hlt
  -- Step 2 (a): `m(Θ_max) = 0`, and immediate succession `Λ < Λ'` gives `m(Λ) = m(Λ') + 1` and `δ_s(Λ) = δ_s(Λ')^β`.
  have step2 :
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        scales n q T s (thetaMax d T) = s ∧
        ∀ Λ ∈ gammaT n q T, ∀ Λ' ∈ gammaT n q T,
          Λ < Λ' →
          (∀ Λ'' ∈ gammaT n q T, ¬ (Λ < Λ'' ∧ Λ'' < Λ')) →
          scales n q T s Λ = (scales n q T s Λ') ^ scaleBeta T n := by
    intro s _
    refine ⟨Catlin.C87.deltaScale_eq_self_of_max s ord.1.2, ?_⟩
    intro Λ _ Λ' hΛ' hlt hsucc
    exact Catlin.C87.deltaScale_eq_pow_of_succ s hΛ' hlt hsucc
  -- Step 3 (c): `Θ_1 = (1, T, ..., T)` maximizes `Γ'_d(T)`, so `A_1 = 1`; strict order gives `β A_{l-1} ≤ A_l` and monotonicity of `A_l` and `ρ_l`.
  have step3 :
      expA n q T 1 = 1 ∧
        (∀ l : ℕ, 2 ≤ l → l ≤ L → scaleBeta T n * expA n q T (l - 1) ≤ expA n q T l) ∧
        (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ ≤ L → expA n q T l₁ ≤ expA n q T l₂) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1,
          rhoScale n q T s 1 = s ∧
          (∀ l : ℕ, 1 ≤ l → l ≤ L → rhoScale n q T s l ≤ s) ∧
          (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ ≤ L →
            rhoScale n q T s l₂ ≤ rhoScale n q T s l₁)) := by
    have htheta1_mem : thetaAt n q T 1 ∈ gammaPrimeTop n q T :=
      thetaAt_mem_gammaPrimeTop le_rfl hL1
    have hmax_mem : thetaMaxTop d T ∈ gammaPrimeTop n q T :=
      thetaMaxTop_mem_gammaPrimeTop h.two_le_T
    have hmax_le : thetaMaxTop d T ≤ thetaAt n q T 1 :=
      le_thetaFirst_of_mem_gammaPrimeTop hmax_mem
    have htheta1_le : thetaAt n q T 1 ≤ thetaMaxTop d T := by
      by_contra hnot
      have hlt : thetaMaxTop d T < thetaAt n q T 1 := lt_of_not_ge hnot
      have hlt_plus : listPlus T (thetaMaxTop d T) < listPlus T (thetaAt n q T 1) :=
        ord.2.1 (thetaMaxTop d T) hmax_mem (thetaAt n q T 1) htheta1_mem hlt
      rw [listPlus_thetaMaxTop hd1 T] at hlt_plus
      have hmem_plus : listPlus T (thetaAt n q T 1) ∈ gammaT n q T :=
        Catlin.C87.seqPlus_mem_GammaT htheta1_mem.1
      exact not_lt_of_ge (ord.1.2 _ hmem_plus) hlt_plus
    have htheta1_eq : thetaAt n q T 1 = thetaMaxTop d T :=
      le_antisymm htheta1_le hmax_le
    have hA1 : expA n q T 1 = 1 := by
      have hrank0 : scaleRank n q T (listPlus T (thetaAt n q T 1)) = 0 := by
        rw [htheta1_eq, listPlus_thetaMaxTop hd1 T]
        exact Catlin.C87.deltaRank_eq_zero_of_max ord.1.2
      simp [expA, hrank0]
    have hstep_A : ∀ l : ℕ, 2 ≤ l → l ≤ L → scaleBeta T n * expA n q T (l - 1) ≤ expA n q T l := by
      intro l hl2 hlL
      have hlm1 : 1 ≤ l - 1 := by omega
      have hlmL : l - 1 ≤ L := by omega
      have hl1 : 1 ≤ l := by omega
      have hmem_l : thetaAt n q T l ∈ gammaPrimeTop n q T :=
        thetaAt_mem_gammaPrimeTop hl1 hlL
      have hmem_lm : thetaAt n q T (l - 1) ∈ gammaPrimeTop n q T :=
        thetaAt_mem_gammaPrimeTop hlm1 hlmL
      have hlt_theta : thetaAt n q T l < thetaAt n q T (l - 1) :=
        thetaAt_strictAntiOn hlm1 (by omega) hlL
      have hlt_plus : listPlus T (thetaAt n q T l) < listPlus T (thetaAt n q T (l - 1)) :=
        ord.2.1 _ hmem_l _ hmem_lm hlt_theta
      have hrank :
          scaleRank n q T (listPlus T (thetaAt n q T (l - 1))) + 1 ≤
            scaleRank n q T (listPlus T (thetaAt n q T l)) :=
        step1 _ (Catlin.C87.seqPlus_mem_GammaT hmem_l.1)
          _ (Catlin.C87.seqPlus_mem_GammaT hmem_lm.1) hlt_plus
      calc scaleBeta T n * expA n q T (l - 1)
          = scaleBeta T n ^ (scaleRank n q T (listPlus T (thetaAt n q T (l - 1))) + 1) := by
            rw [expA, pow_succ, mul_comm]
        _ ≤ scaleBeta T n ^ scaleRank n q T (listPlus T (thetaAt n q T l)) :=
            Nat.pow_le_pow_right (one_le_scaleBeta h.one_le_T n) hrank
        _ = expA n q T l := rfl
    have hmono_A : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ ≤ L → expA n q T l₁ ≤ expA n q T l₂ := by
      intro l₁ l₂ hl1 h12 hl2
      induction l₂ with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le h12 with heq | hlt
        · rw [heq]
        · have hkL : k ≤ L := by omega
          have h1k : l₁ ≤ k := by omega
          have ihk := ih h1k hkL
          have hstepk := hstep_A (k + 1) (by omega) hl2
          have hbeta : 1 ≤ scaleBeta T n := one_le_scaleBeta h.one_le_T n
          calc expA n q T l₁ ≤ expA n q T k := ihk
            _ = 1 * expA n q T k := (one_mul _).symm
            _ ≤ scaleBeta T n * expA n q T k := Nat.mul_le_mul_right _ hbeta
            _ ≤ expA n q T (k + 1) := by simpa using hstepk
    refine ⟨hA1, hstep_A, hmono_A, fun s hs => ⟨?_, ?_, ?_⟩⟩
    · rw [rhoScale_eq_pow, hA1, pow_one]
    · intro l _ _
      exact rhoScale_le_self h.one_le_T hs.1.le hs.2.le l
    · intro l₁ l₂ hl1 h12 hl2
      rw [rhoScale_eq_pow, rhoScale_eq_pow]
      exact pow_le_pow_of_le_one hs.1.le hs.2.le (hmono_A l₁ l₂ hl1 h12 hl2)
  -- Step 4 (d): `Θ_L = Θ_min` and exactly `d` elements of `Γ(T)` lie below `Θ_L⁺`, so `m(Θ_L⁺) = |Γ(T)| - d - 1` and `A_L = T^{2n(|Γ(T)| - d - 1)}`.
  have step4 :
      scaleRank n q T (listPlus T (thetaLast n q T)) = (gammaT n q T).ncard - d - 1 ∧
        expALast n q T = T ^ (2 * n * ((gammaT n q T).ncard - d - 1)) := by
    have hlast_mem : thetaLast n q T ∈ gammaPrimeTop n q T :=
      thetaAt_mem_gammaPrimeTop hL1 le_rfl
    have hmin_le : thetaMin d ≤ thetaLast n q T :=
      ord.2.2.2.1.2.1 (thetaLast n q T) hlast_mem
    have hlast_le : thetaLast n q T ≤ thetaMin d :=
      thetaLast_le_of_mem_gammaPrimeTop ord.2.2.2.1.1
    have hlast_eq : thetaLast n q T = thetaMin d :=
      le_antisymm hlast_le hmin_le
    have hplus_mem : listPlus T (thetaLast n q T) ∈ gammaTFinset n q T :=
      mem_gammaTFinset.mpr (Catlin.C87.seqPlus_mem_GammaT hlast_mem.1)
    have hpart := Catlin.Cited.finset_card_gt_add_card_lt_add_one
      (gammaTFinset n q T) hplus_mem
    have hlt_filter :
        (gammaTFinset n q T).filter (· < listPlus T (thetaLast n q T)) =
          (Finset.Icc 1 d).image (fun μ : ℕ => (thetaMin d).take μ) := by
      ext Λ
      have hmem_iff : Λ ∈ {Λ ∈ gammaT n q T | Λ < listPlus T (thetaMin d)} ↔
          Λ ∈ (fun μ : ℕ => (thetaMin d).take μ) '' Set.Icc 1 d := by
        rw [ord.2.2.2.1.2.2]
      simp only [Finset.mem_filter, mem_gammaTFinset, Finset.mem_image, Finset.mem_Icc, hlast_eq]
      simpa [Set.mem_sep_iff, Set.mem_image, Set.mem_Icc] using hmem_iff
    have hinj : Set.InjOn (fun μ : ℕ => (thetaMin d).take μ) (Finset.Icc 1 d : Set ℕ) := by
      intro μ₁ hμ₁ μ₂ hμ₂ heq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hμ₁ hμ₂
      have hlen := congrArg _root_.List.length heq
      rw [_root_.List.length_take_of_le (by rw [length_thetaMin]; exact hμ₁.2),
        _root_.List.length_take_of_le (by rw [length_thetaMin]; exact hμ₂.2)] at hlen
      exact hlen
    have hlt_card :
        ((gammaTFinset n q T).filter (· < listPlus T (thetaLast n q T))).card = d := by
      rw [hlt_filter, Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
    have hpart_eq :
        scaleRank n q T (listPlus T (thetaLast n q T)) +
          ((gammaTFinset n q T).filter (· < listPlus T (thetaLast n q T))).card + 1 =
          (gammaT n q T).ncard := by
      rw [scaleRank_eq_card_filter, ncard_gammaT_eq_card]
      convert hpart
    have hrank_last :
        scaleRank n q T (listPlus T (thetaLast n q T)) = (gammaT n q T).ncard - d - 1 := by
      omega
    have hexp_last : expALast n q T = T ^ (2 * n * ((gammaT n q T).ncard - d - 1)) := by
      change scaleBeta T n ^ scaleRank n q T (listPlus T (thetaLast n q T)) = _
      rw [hrank_last, scaleBeta_def, ← pow_mul]
    exact ⟨hrank_last, hexp_last⟩
  exact ⟨step2, step1, step3, step4⟩

end Catlin.C87.W8
