import Catlin.C87.W7ba.RescaledClass
import Catlin.C87.W7bb.AdmissibleMap
import Catlin.C87.W7ba.Ltheta
import Catlin.C87.W7ba.LambdaGeThree
import Catlin.C87.W7bb.NormalPureJet
import Catlin.C87.W7a3.ListAmplitude

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C87

namespace Catlin.C87.W7b

private lemma word_length_eq_sum_countIdx {n : ℕ} (a b : ℕ) :
    ∀ w : C84.Word n, (∀ x ∈ w, a ≤ x.1.val ∧ x.1.val ≤ b) →
      (∑ μ : Fin n, if a ≤ μ.val ∧ μ.val ≤ b then C84.Word.countIdx w μ else 0) = w.length
  | [], _ => by simp [C84.Word.countIdx]
  | x :: xs, hx => by
    have hx_self := hx x (by simp)
    have hxs : ∀ y ∈ xs, a ≤ y.1.val ∧ y.1.val ≤ b := fun y hy => hx y (by simp [hy])
    have ih := word_length_eq_sum_countIdx a b xs hxs
    have hstep : ∀ μ : Fin n,
        (if a ≤ μ.val ∧ μ.val ≤ b then C84.Word.countIdx (x :: xs) μ else 0) =
          (if a ≤ μ.val ∧ μ.val ≤ b then C84.Word.countIdx xs μ else 0) +
            (if μ = x.1 then 1 else 0) := by
      intro μ
      by_cases hcond : a ≤ μ.val ∧ μ.val ≤ b
      · by_cases hμ : μ = x.1
        · subst hμ
          simp [C84.Word.countIdx, hcond]
        · have hne : x.1 ≠ μ := Ne.symm hμ
          simp [C84.Word.countIdx, hcond, hμ, hne]
      · have hμ : μ ≠ x.1 := fun h => hcond (h ▸ hx_self)
        simp [hcond, hμ]
    simp_rw [hstep, Finset.sum_add_distrib, ih]
    simp

/-- [c87:aux:W7b-case-lgt2] Extension analysis in the length-`≥ 3` case `ℓ = |𝓛_θ| > 2`: `λ_{v+1} ≥ 3`, new auxiliary function `s_{v+1}` with pivot `|L_θ s_{v+1}(0)| ≥ c_{7.2} / 2`, and `c_{7.2} / 4 ≤ |∂_{v+1} ρ_{v+1}(0)| ≤ C(n, T, K)`. -/
theorem caseLGtTwo (n T : ℕ) (K : ℕ → ℝ) :
    ∃ (C_d : ℝ) (ε₂ : ℝ → ℝ),
      0 < C_d ∧
      (∀ {c72 : ℝ}, 0 < c72 → ε₂ c72 ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      ∀ {v p : ℕ} {Λ_ext : _root_.List ℝ} {ε : ℝ}
        (sys : RescaledClass (n := n) T v p Λ_ext K ε)
        {U_θ : Set (Cn n)},
        IsOpen U_θ → (0 : Cn n) ∈ U_θ → U_θ ⊆ unitPolydisc n →
        ∀ {θ : Cn n},
          (∀ j : Fin n, j.val < v → θ j = 0) → ‖θ‖ = 1 →
        ∀ {Lθ : VField n},
          ContDiffOn ℝ ∞ Lθ U_θ →
          (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s) →
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            ∀ w ∈ U_θ, Lθ.apply (cplx (sys.rSys i)) w = 0) →
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ w ∈ U_θ,
              CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar (sys.L j)) w = 0) →
        ∀ {w_θ : C84.Word n} {c72 : ℝ},
          3 ≤ w_θ.length →
          w_θ.IsRangeWord (p + 1) v →
          w_θ.IsOrdered →
          1 ≤ w_θ.countIdx ⟨v, sys.hvn⟩ →
          (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
              (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1 →
          0 < c72 →
          c72 ≤
            ‖C84.evalListDdbar (cplx sys.s1)
              (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ) 0‖ →
        ε ≤ ε₂ c72 →
        3 ≤ sys.lamNext ∧
        (∃ useIm_θ : Bool,
          c72 / 2 ≤
            ‖Lθ.apply (cplx (auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ useIm_θ)) 0‖) ∧
        ∀ (useIm_θ : Bool)
          {A AInv : Matrix {i : Fin n // (⟨v, sys.hvn⟩ : Fin n) ≤ i}
              {i : Fin n // (⟨v, sys.hvn⟩ : Fin n) ≤ i} ℂ},
          c72 / 2 ≤
            ‖Lθ.apply (cplx (auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ useIm_θ)) 0‖ →
          A * AInv = 1 →
          AInv * A = 1 →
          (∀ s : {i : Fin n // (⟨v, sys.hvn⟩ : Fin n) ≤ i},
            A s ⟨⟨v, sys.hvn⟩, le_rfl⟩ = θ s.1) →
          let vIdx : Fin n := ⟨v, sys.hvn⟩
          let s_next : Cn n → ℝ :=
            auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ useIm_θ
          let Γ : Cn n → Cn n := tailLinear vIdx A
          let ρ_next : Cn n → ℝ := s_next ∘ Γ
          let d_next : ℂ := dz vIdx (cplx ρ_next) 0
          c72 / 4 ≤ ‖d_next‖ ∧
          ‖d_next‖ ≤ C_d ∧
          (VField.pullback Γ Lθ).apply (cplx ρ_next) 0 = Lθ.apply (cplx s_next) 0 ∧
          ∃ h : Cn n → ℂ,
            IsHolPolyFn h ∧
            h 0 = 0 ∧
            (∀ z w : Cn n, (∀ i : Fin n, v < i.val → z i = w i) → h z = h w) ∧
            (∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 h = 0) ∧
            dz vIdx (cplx (ρ_next ∘ coordShear vIdx d_next⁻¹ h)) 0 = 1 ∧
            SatisfiesPJ T vIdx (ρ_next ∘ coordShear vIdx d_next⁻¹ h) := by
  by_cases hvalid : IsPackageSeq K ∧ 2 ≤ n ∧ 2 ≤ T
  · rcases hvalid with ⟨hK, hn2, hT2⟩
    obtain ⟨ε₁, ρ₀, U_θ_L, K'', hε₁, hρ₀, hU_L_open, _, hU_L_unit, hρ₀_sub,
      hK''_pos, hK''_seq, hL_sys, _⟩ := Ltheta n T hK
    let K_X : ℝ := max (K T) ((n : ℝ) * K'' T)
    let K_f : ℝ := K T
    let C_deriv : ℝ :=
      ((n : ℝ) * (2 : ℝ) ^ T * K_X) ^ T *
        (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ T * K_f * K_X ^ 2)
    let C_d : ℝ := (n : ℝ) * C_deriv
    let D_err : ℝ := (n : ℝ) * K'' 0 * C_deriv
    let ε₂ : ℝ → ℝ := fun c72 => min ε₁ (min (1 / 2) ((c72 / (4 * D_err)) ^ 3))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hKf_ge_one : 1 ≤ K_f := hK.2.trans (hK.1 (Nat.zero_le T))
    have hKf_pos : 0 < K_f := lt_of_lt_of_le zero_lt_one hKf_ge_one
    have hKX_ge_one : 1 ≤ K_X := hKf_ge_one.trans (le_max_left _ _)
    have hKX_pos : 0 < K_X := lt_of_lt_of_le zero_lt_one hKX_ge_one
    have hCderiv_pos : 0 < C_deriv := by dsimp [C_deriv]; positivity
    have hCd_pos : 0 < C_d := by dsimp [C_d]; positivity
    have hDerr_pos : 0 < D_err := by have := hK''_pos 0; dsimp [D_err]; positivity
    have hε₂_mem : ∀ {c72 : ℝ}, 0 < c72 → ε₂ c72 ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
      intro c72 hc72
      refine ⟨lt_min hε₁.1 (lt_min (by norm_num) (by positivity)),
        (min_le_right _ _).trans (min_le_left _ _)⟩
    refine ⟨C_d, ε₂, hCd_pos, hε₂_mem, ?_⟩
    intro v p Λ_ext ε sys U_θ hU_open h0_U hU_unit θ hθ_head hθ_norm
      Lθ hLθ_smooth hLθ_tail hLθ_tang hLθ_orth w_θ c72
      hw_len hw_range hw_ord hw_cnt hw_wt hc72_pos hc72_amp hε_le
    let vIdx : Fin n := ⟨v, sys.hvn⟩
    have hε_le_1 : ε ≤ ε₁ := hε_le.trans (min_le_left _ _)
    obtain ⟨a_basis, Lθ_fn, _, hLθ_fn⟩ := hL_sys sys hε_le_1
    rcases hLθ_fn θ with ⟨_, _, _, _, _, hLθ_uniq, hLθ_wirt, _, hLθ_eps⟩
    -- Step 1: `L¹ ∈ {L_θ, L̄_θ}` since `w_θ` is ordered with `l_{v+1} > 0`.
    have step1_head :
        ∃ (x : Fin n × Bool) (rest : C84.Word n),
          w_θ = x :: rest ∧ x.1 = vIdx ∧ 2 ≤ rest.length ∧
          C84.evalListDdbar (cplx sys.s1)
            (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ) 0 =
            (if x.2 then CVField.ofBar Lθ else CVField.ofHol Lθ).apply
              (C84.evalListDdbar (cplx sys.s1)
                (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ.tail)) 0 := by
      obtain ⟨x, rest, hw_eq⟩ :=
        _root_.List.exists_cons_of_ne_nil (_root_.List.ne_nil_of_length_pos (by omega : 0 < w_θ.length))
      have hrest_len : 2 ≤ rest.length := by
        rw [hw_eq, _root_.List.length_cons] at hw_len
        omega
      have hx_le : x.1.val ≤ v := (hw_range.2 x (by simp [hw_eq])).2
      have hcnt_pos : 0 < (w_θ.filter (fun y => decide (y.1 = vIdx))).length :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one hw_cnt
      obtain ⟨y, hy_mem⟩ := _root_.List.length_pos_iff_exists_mem.mp hcnt_pos
      rw [_root_.List.mem_filter, decide_eq_true_eq] at hy_mem
      have hx_ge : vIdx ≤ x.1 := by
        rw [hw_eq] at hy_mem
        rcases _root_.List.mem_cons.mp hy_mem.1 with rfl | hy_rest
        · exact le_of_eq hy_mem.2.symm
        · have hord' := hw_ord
          rw [hw_eq, C84.Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons] at hord'
          have hy_map : y.1 ∈ rest.map Prod.fst := _root_.List.mem_map.mpr ⟨y, hy_rest, rfl⟩
          exact hy_mem.2 ▸ hord'.1 y.1 hy_map
      have hx1 : x.1 = vIdx := Fin.ext (Nat.le_antisymm hx_le hx_ge)
      have hsharp : sharpFieldOf v sys.L Lθ x.1 = Lθ := by
        simp [sharpFieldOf, hx1, vIdx]
      have hlen_real : 2 ≤ (C84.Word.realize (sharpFieldOf v sys.L Lθ) rest).length := by
        simp [C84.Word.length_realize, hrest_len]
      refine ⟨x, rest, hw_eq, hx1, hrest_len, ?_⟩
      rw [hw_eq, C84.Word.realize_cons, hsharp, C84.evalListDdbar_cons_of_two_le _ _ hlen_real]
      rfl
    have hLθ_eq_0 : Lθ 0 = Lθ_fn θ 0 :=
      hLθ_uniq Lθ 0 (hρ₀_sub (zero_mem_closedPolydiscR hρ₀.1.le))
        (fun s hs => hLθ_tail s hs 0 h0_U)
        (fun i hi => hLθ_tang i hi 0 h0_U)
        (fun j hj1 hjp => hLθ_orth j hj1 hjp 0 h0_U)
    -- Uniform smoothness and `C¹` derivative bound at `0` for `g` and `s_next`.
    have step_deriv_bound :
        SmoothNear (C84.evalListDdbar (cplx sys.s1)
          (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ.tail)) 0 ∧
        ∀ (useIm_θ : Bool),
          let s_next := auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ useIm_θ
          SmoothNear (cplx s_next) 0 ∧
          ∀ k : Fin n, ‖dz k (cplx s_next) 0‖ ≤ C_deriv := by
      have hsum_len :
          (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then (w_θ.countIdx μ : ℝ) else 0) =
            (w_θ.length : ℝ) := by
        have hnat := word_length_eq_sum_countIdx (p + 1) v w_θ hw_range.2
        calc (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then (w_θ.countIdx μ : ℝ) else 0)
            = ∑ μ : Fin n, ((if p + 1 ≤ μ.val ∧ μ.val ≤ v then w_θ.countIdx μ else 0 : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl fun μ _ => ?_
                split_ifs <;> simp
          _ = ((∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then w_θ.countIdx μ else 0 : ℕ) : ℝ) := by
                rw [Nat.cast_sum]
          _ = (w_θ.length : ℝ) := by rw [hnat]
      have hsum_div_le : (w_θ.length : ℝ) / (T : ℝ) ≤ 1 := by
        rw [← hsum_len, Finset.sum_div, ← hw_wt]
        refine Finset.sum_le_sum fun μ _ => ?_
        by_cases hμ : p + 1 ≤ μ.val ∧ μ.val ≤ v
        · simp only [hμ]
          have hμ_len : μ.val < Λ_ext.length := by rw [sys.hΛ_len]; omega
          have hpos : 0 < Λ_ext[μ.val]'hμ_len :=
            entry_pos_of_mem_GammaPrime sys.hΛ_mem μ.val hμ_len
          have hle_T : Λ_ext[μ.val]'hμ_len ≤ (T : ℝ) :=
            (sys.hΛ_mem.2.2.2.1 μ.val hμ_len (by omega)).2
          have hgetD : Λ_ext.getD μ.val 0 = Λ_ext[μ.val]'hμ_len := by simp [hμ_len]
          rw [hgetD]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle_T
        · simp only [hμ, ↓reduceIte, zero_div, le_refl]
      have hT_pos_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      have hw_len_le_T : w_θ.length ≤ T := by
        have : (w_θ.length : ℝ) ≤ (T : ℝ) := (div_le_one hT_pos_real).mp hsum_div_le
        exact_mod_cast this
      obtain ⟨x, rest, hw_eq, _, hrest_len, _⟩ := step1_head
      have htail_eq : w_θ.tail = rest := by simp [hw_eq]
      have htail_len_ge : 2 ≤ w_θ.tail.length := by simpa [htail_eq] using hrest_len
      have htail_len_le : w_θ.tail.length ≤ T - 1 := by
        rw [htail_eq]
        have : w_θ.length = rest.length + 1 := by simp [hw_eq]
        omega
      let I : Set (Fin n) := {k : Fin n | p + 1 ≤ k.val ∧ k.val ≤ v}
      have htail_mem : ∀ y ∈ w_θ.tail, y.1 ∈ I := fun y hy => by
        have hy' : y ∈ w_θ := _root_.List.mem_of_mem_tail hy
        exact hw_range.2 y hy'
      have hU_inter_open : IsOpen (U_θ ∩ U_θ_L) := hU_open.inter hU_L_open
      have h0_inter : (0 : Cn n) ∈ U_θ ∩ U_θ_L :=
        ⟨h0_U, hρ₀_sub (zero_mem_closedPolydiscR hρ₀.1.le)⟩
      have hLθ_eq_on : ∀ w ∈ U_θ ∩ U_θ_L, Lθ w = Lθ_fn θ w := fun w hw =>
        hLθ_uniq Lθ w hw.2
          (fun s hs => hLθ_tail s hs w hw.1)
          (fun i hi => hLθ_tang i hi w hw.1)
          (fun j hj1 hjp => hLθ_orth j hj1 hjp w hw.1)
      let M : ℕ := 1 + w_θ.tail.length - 2
      have hM_le_T : M ≤ T := by omega
      have hM2_le_T : M + 2 ≤ T := by omega
      have hX_jet :
          ∀ k ∈ I, ∀ j : Fin n,
            ((sharpFieldOf v sys.L Lθ) k).coeff j ∈
              ScaledJet (fun _ : Fin n => (1 : ℝ)) M ((1 : ℝ) / (1 : ℝ)) K_X := by
        intro k hk j
        have hk1 : p + 1 ≤ k.val := hk.1
        have hkv : k.val ≤ v := hk.2
        rw [div_one]
        by_cases hkeq : k.val = v
        · have hsharp : sharpFieldOf v sys.L Lθ k = Lθ := by simp [sharpFieldOf, hkeq]
          rw [hsharp]
          have hsmooth_j : ContDiffOn ℝ ∞ (Lθ.coeff j) U_θ :=
            (VField.contDiffOn_iff_coeff Lθ U_θ).mp hLθ_smooth j
          refine ScaledJet.of_contDiffOn hsmooth_j hU_open h0_U fun α β hle => ?_
          have hev : Lθ.coeff j =ᶠ[nhds (0 : Cn n)] (Lθ_fn θ).coeff j :=
            Filter.eventuallyEq_of_mem (hU_inter_open.mem_nhds h0_inter) fun w hw =>
              congrArg (fun u => u j) (hLθ_eq_on w hw)
          rw [Catlin.wirt_congr_of_eventuallyEq α β hev, scaleInvProd_ones, mul_one, mul_one]
          have hbd := hLθ_wirt j α β 0 h0_inter.2
          rw [hθ_norm, mul_one] at hbd
          have hK_le : K'' (midxAbs α + midxAbs β) ≤ K'' T :=
            hK''_seq.1 (hle.trans hM_le_T)
          have hK_le' : (n : ℝ) * K'' (midxAbs α + midxAbs β) ≤ K_X :=
            (mul_le_mul_of_nonneg_left hK_le hn_pos.le).trans (le_max_right _ _)
          exact hbd.trans hK_le'
        · have hk_lt : k.val < v := Nat.lt_of_le_of_ne hkv hkeq
          have hsharp : sharpFieldOf v sys.L Lθ k = sys.L k := by simp [sharpFieldOf, hkeq]
          rw [hsharp]
          have hk_ge1 : 1 ≤ k.val := by omega
          have hsmooth_j : ContDiffOn ℝ ∞ ((sys.L k).coeff j) (unitPolydisc n) :=
            (VField.contDiffOn_iff_coeff (sys.L k) (unitPolydisc n)).mp
              (sys.smooth_L k hk_ge1 hk_lt) j
          refine ScaledJet.of_contDiffOn hsmooth_j isOpen_unitPolydisc zero_mem_unitPolydisc
            fun α β hle => ?_
          rw [scaleInvProd_ones, mul_one, mul_one]
          have hbd := sys.s1_bound_b k j hk_ge1 hk_lt α β 0 zero_mem_unitPolydisc
          have hK_le : K (midxAbs α + midxAbs β) ≤ K T :=
            hK.1 (hle.trans hM_le_T)
          exact hbd.trans (hK_le.trans (le_max_left _ _))
      have hs1_jet : cplx sys.s1 ∈ ScaledJet (fun _ : Fin n => (1 : ℝ)) (M + 2) 1 K_f := by
        refine ScaledJet.of_contDiffOn sys.smooth_s1.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
          fun α β hle => ?_
        rw [scaleInvProd_ones, mul_one, mul_one]
        have hbd := sys.s1_bound_s ⟨0, sys.n_pos⟩ (Or.inl rfl) α β 0 zero_mem_unitPolydisc
        exact hbd.trans (hK.1 (hle.trans hM2_le_T))
      have hamp := listAmplitude isScaleVec_ones I (sharpFieldOf v sys.L Lθ) 1
        zero_lt_one hKf_pos.le hKX_pos.le w_θ.tail htail_len_ge htail_mem hX_jet hs1_jet
      have hA_one : 1 * (w_θ.tail.map fun x => ((1 : ℝ))⁻¹).prod = 1 := by simp
      rw [hA_one] at hamp
      have hKL_le :
          ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (w_θ.tail.length - 2) *
              (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2) ≤ C_deriv := by
        have hlen_sub_le : w_θ.tail.length - 2 ≤ T := by omega
        have hbase_ge_one : 1 ≤ (n : ℝ) * (2 : ℝ) ^ M * K_X := by
          have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hn_ge_one h2M) hKX_ge_one
        have hbase_le : (n : ℝ) * (2 : ℝ) ^ M * K_X ≤ (n : ℝ) * (2 : ℝ) ^ T * K_X := by
          have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) hM_le_T
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hn_pos.le) hKX_pos.le
        have hpow_le :
            ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (w_θ.tail.length - 2) ≤
              ((n : ℝ) * (2 : ℝ) ^ T * K_X) ^ T := by
          have h1 :
              ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (w_θ.tail.length - 2) ≤
                ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ T :=
            pow_le_pow_right₀ hbase_ge_one hlen_sub_le
          have h2 :
              ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ T ≤
                ((n : ℝ) * (2 : ℝ) ^ T * K_X) ^ T :=
            pow_le_pow_left₀ (by positivity) hbase_le T
          exact h1.trans h2
        have htail_le :
            2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2 ≤
              2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ T * K_f * K_X ^ 2 := by
          have h4 : (4 : ℝ) ^ M ≤ (4 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) hM_le_T
          have hpos : 0 ≤ 2 * (n : ℝ) ^ 2 * K_f * K_X ^ 2 := by positivity
          calc 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2
              = (2 * (n : ℝ) ^ 2 * K_f * K_X ^ 2) * (4 : ℝ) ^ M := by ring
            _ ≤ (2 * (n : ℝ) ^ 2 * K_f * K_X ^ 2) * (4 : ℝ) ^ T :=
                mul_le_mul_of_nonneg_left h4 hpos
            _ = 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ T * K_f * K_X ^ 2 := by ring
        exact mul_le_mul hpow_le htail_le (by positivity) (by positivity)
      have hg_jet :
          C84.evalListDdbar (cplx sys.s1)
              (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ.tail) ∈
            ScaledJet (fun _ : Fin n => (1 : ℝ)) 1 1 C_deriv :=
        ScaledJet.mono (fun _ => zero_le_one) le_rfl (by positivity) zero_le_one le_rfl hKL_le hamp
      refine ⟨hg_jet.1, fun useIm_θ => ?_⟩
      have hs_jet :
          cplx (auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ useIm_θ) ∈
            ScaledJet (fun _ : Fin n => (1 : ℝ)) 1 1 C_deriv := by
        cases useIm_θ
        · change cplx (fun z => (C84.evalListDdbar (cplx sys.s1)
              (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ.tail) z).re) ∈
            ScaledJet (fun _ : Fin n => (1 : ℝ)) 1 1 C_deriv
          exact ScaledJet.re hg_jet
        · change cplx (fun z => (C84.evalListDdbar (cplx sys.s1)
              (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ.tail) z).im) ∈
            ScaledJet (fun _ : Fin n => (1 : ℝ)) 1 1 C_deriv
          exact ScaledJet.im hg_jet
      refine ⟨hs_jet.1, fun k => ?_⟩
      have hdz_eq :
          dz k (cplx (auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ useIm_θ)) 0 =
            wirt (unitMidx k) 0
              (cplx (auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ useIm_θ)) 0 :=
        (congrFun (Catlin.Standard.Holomorphic.wirt_single_left k _) 0).symm
      rw [hdz_eq]
      have hle1 : midxAbs (unitMidx k) + midxAbs (0 : Fin n → ℕ) ≤ 1 := by simp
      have hbd := hs_jet.2 (unitMidx k) 0 hle1
      simpa using hbd
    -- Step 2: Linearity and `|L̄_θ h(0)| = |L_θ h(0)|` give `|L_θ s_{v+1}(0)| ≥ c_{7.2} / 2`.
    have step2_choice :
        ∃ useIm_θ : Bool,
          c72 / 2 ≤
            ‖Lθ.apply (cplx (auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ useIm_θ)) 0‖ := by
      let g : Cn n → ℂ :=
        C84.evalListDdbar (cplx sys.s1)
          (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ.tail)
      let sRe : Cn n → ℝ := auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ false
      let sIm : Cn n → ℝ := auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ true
      have hgRe_diff : DifferentiableAt ℝ (cplx sRe) 0 :=
        (step_deriv_bound.2 false).1.contDiffAt.differentiableAt (by simp)
      have hgIm_diff : DifferentiableAt ℝ (cplx sIm) 0 :=
        (step_deriv_bound.2 true).1.contDiffAt.differentiableAt (by simp)
      have hg_split : g = cplx sRe + fun w => Complex.I * cplx sIm w := by
        funext w
        apply Complex.ext <;> simp [g, sRe, sIm, auxFnNextOf, C84.realPartChoice, cplx]
      obtain ⟨x, _, _, _, _, hx_eval⟩ := step1_head
      have hc72_pair :
          c72 ≤ ‖Lθ.apply (cplx sRe) 0‖ + ‖Lθ.apply (cplx sIm) 0‖ := by
        have hc72_app :
            c72 ≤ ‖(if x.2 then CVField.ofBar Lθ else CVField.ofHol Lθ).apply g 0‖ := by
          simpa [g, hx_eval] using hc72_amp
        cases hx2 : x.2
        · simp only [hx2, Bool.false_eq_true, ↓reduceIte, CVField.apply_ofHol] at hc72_app
          rw [hg_split, VField.apply_add Lθ hgRe_diff (hgIm_diff.const_mul Complex.I),
            VField.apply_const_mul] at hc72_app
          have htri := norm_add_le (Lθ.apply (cplx sRe) 0) (Complex.I * Lθ.apply (cplx sIm) 0)
          rw [norm_mul, Complex.norm_I, one_mul] at htri
          exact hc72_app.trans htri
        · simp only [hx2, ↓reduceIte, CVField.apply_ofBar] at hc72_app
          rw [hg_split, VField.applyBar_add Lθ hgRe_diff (hgIm_diff.const_mul Complex.I),
            VField.applyBar_const_mul] at hc72_app
          have hbar_norm : ∀ h : Cn n → ℝ, ‖Lθ.applyBar (cplx h) 0‖ = ‖Lθ.apply (cplx h) 0‖ := by
            intro h
            have hconj := VField.conj_apply Lθ (cplx h) 0
            have heq_conj : (fun y => starRingEnd ℂ (cplx h y)) = cplx h := by
              funext y; simp [cplx]
            rw [heq_conj] at hconj
            rw [← hconj, Complex.norm_conj]
          have htri := norm_add_le (Lθ.applyBar (cplx sRe) 0) (Complex.I * Lθ.applyBar (cplx sIm) 0)
          rw [norm_mul, Complex.norm_I, one_mul, hbar_norm sRe, hbar_norm sIm] at htri
          exact hc72_app.trans htri
      by_cases hre : c72 / 2 ≤ ‖Lθ.apply (cplx sRe) 0‖
      · exact ⟨false, hre⟩
      · exact ⟨true, by linarith⟩
    -- Step 3: `λ_{v+1} ≥ 3`.
    have step3_lam : 3 ≤ sys.lamNext := by
      by_cases hpv_eq : p + 1 = v
      · have hcnt_eq : w_θ.countIdx vIdx = w_θ.length := by
          simp only [C84.Word.countIdx, _root_.List.length_filter_eq_length_iff, decide_eq_true_eq]
          intro y hy
          have hyb := hw_range.2 y hy
          exact Fin.ext (by change y.1.val = v; omega)
        have hsum_eq :
            (∑ μ : Fin n,
              if p + 1 ≤ μ.val ∧ μ.val ≤ v then
                (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0
              else 0) =
              (w_θ.countIdx vIdx : ℝ) / Λ_ext.getD vIdx.val 0 := by
          refine (Finset.sum_eq_single vIdx
            (fun μ _ hμne => ite_eq_right (fun ⟨h1, h2⟩ =>
              absurd (Fin.ext (by change μ.val = v; omega)) hμne))
            (fun hmem => absurd (Finset.mem_univ vIdx) hmem)).trans ?_
          have hv_cond : p + 1 ≤ vIdx.val ∧ vIdx.val ≤ v := ⟨sys.hpv, le_rfl⟩
          simp [hv_cond]
        have hv_len : v < Λ_ext.length := by rw [sys.hΛ_len]; exact Nat.lt_succ_self v
        have hgetD : Λ_ext.getD vIdx.val 0 = sys.lamNext := by
          change Λ_ext.getD v 0 = Λ_ext[v]'hv_len
          simp [hv_len]
        rw [hsum_eq, hcnt_eq, hgetD] at hw_wt
        have hlam_pos : 0 < sys.lamNext := lt_of_lt_of_le (by norm_num) sys.two_le_lamNext
        have heq_len : sys.lamNext = (w_θ.length : ℝ) := by
          have hdiv := (div_eq_iff hlam_pos.ne').mp hw_wt
          rw [one_mul] at hdiv
          exact hdiv.symm
        rw [heq_len]
        exact_mod_cast hw_len
      · have hp1_lt_v : p + 1 < v := Nat.lt_of_le_of_ne sys.hpv hpv_eq
        have hv_ge3 : 3 ≤ sys.lamPrev := (lambdaGeThree sys).1 (v - 1) (by omega) (by omega)
        exact hv_ge3.trans sys.lamPrev_le_lamNext
    refine ⟨step3_lam, step2_choice, ?_⟩
    intro useIm_θ A AInv hc_piv hAAInv hAInvA hAcol
    let s_next : Cn n → ℝ := auxFnNextOf sys.s1 (sharpFieldOf v sys.L Lθ) w_θ useIm_θ
    let Γ : Cn n → Cn n := tailLinear vIdx A
    let ρ_next : Cn n → ℝ := s_next ∘ Γ
    let d_next : ℂ := dz vIdx (cplx ρ_next) 0
    have hA_unit : IsUnit A := ⟨⟨A, AInv, hAAInv, hAInvA⟩, rfl⟩
    have hΓ_adm : AdmissibleMap vIdx Γ := AdmissibleMap.tailLinear_of_isUnit vIdx hA_unit
    -- Step 4: `d_{v+1} = ∑_s θ_s ∂_s s_{v+1}(0) = L_θ s_{v+1}(0) - ∑_{k < v} a_k(0) ∂_k s_{v+1}(0)`.
    have step4_formula :
        d_next = ∑ s : Fin n, dz s (cplx s_next) 0 * θ s ∧
        d_next = Lθ.apply (cplx s_next) 0 -
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < v),
            Lθ.coeff k 0 * dz k (cplx s_next) 0 := by
      have hs_diff : DifferentiableAt ℝ (cplx s_next) (Γ 0) := by
        rw [hΓ_adm.map_zero]
        exact (step_deriv_bound.2 useIm_θ).1.contDiffAt.differentiableAt (by simp)
      have hΓ_diff : DifferentiableAt ℂ Γ 0 := hΓ_adm.isPolyAutomorphism.differentiable 0
      have hdz_Γ : ∀ s : Fin n, dz vIdx (fun y => Γ y s) 0 = θ s := by
        intro s
        by_cases hs : vIdx ≤ s
        · let Lrow : Cn n →L[ℂ] ℂ :=
            ∑ m : {i : Fin n // vIdx ≤ i}, A ⟨s, hs⟩ m • (EuclideanSpace.proj m.1 : Cn n →L[ℂ] ℂ)
          have hrow_eq : (fun y : Cn n => Γ y s) = fun y => Lrow y := by
            funext y
            simp only [Γ, tailLinear, Cn.mk_apply, hs, ↓reduceDIte, Lrow,
              FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
              Pi.smul_apply, smul_eq_mul]
            rfl
          rw [hrow_eq, dz_of_differentiableAt_complex Lrow.differentiableAt, Lrow.fderiv]
          simp only [Lrow, FunLike.coe_sum, Finset.sum_apply,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          have he_sum :
              (∑ m : {i : Fin n // vIdx ≤ i},
                A ⟨s, hs⟩ m * (EuclideanSpace.proj m.1 : Cn n →L[ℂ] ℂ) (Cn.e vIdx)) =
                A ⟨s, hs⟩ ⟨vIdx, le_rfl⟩ := by
            rw [Finset.sum_eq_single ⟨vIdx, le_rfl⟩]
            · simp [Cn.e]
            · intro m _ hm
              have hm_ne : vIdx ≠ m.1 := fun h => hm (Subtype.ext h.symm)
              simp [Cn.e, hm_ne]
            · intro hmem
              exact absurd (Finset.mem_univ (⟨vIdx, le_rfl⟩ : {i : Fin n // vIdx ≤ i})) hmem
          rw [he_sum]
          exact hAcol ⟨s, hs⟩
        · have hs_lt : s.val < v := not_le.mp hs
          have hrow_eq : (fun y : Cn n => Γ y s) = fun y => y s := by
            funext y; simp [Γ, tailLinear, hs]
          have hs_ne : s ≠ vIdx := fun h => hs_lt.ne (congrArg Fin.val h)
          rw [hrow_eq, dz_coord, ite_eq_right_iff.mpr (fun h => absurd h hs_ne), hθ_head s hs_lt]
      have hd_sum : d_next = ∑ s : Fin n, dz s (cplx s_next) 0 * θ s := by
        change dz vIdx (cplx s_next ∘ Γ) 0 = _
        rw [dz_comp_holomorphic hs_diff hΓ_diff, hΓ_adm.map_zero]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hdz_Γ s]
      refine ⟨hd_sum, ?_⟩
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun k : Fin n => k.val < v) (fun k => Lθ.coeff k 0 * dz k (cplx s_next) 0)
      have htail_sum :
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.val < v),
            Lθ.coeff k 0 * dz k (cplx s_next) 0) =
            ∑ s : Fin n, dz s (cplx s_next) 0 * θ s := by
        have hθ_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun k : Fin n => k.val < v) (fun s => dz s (cplx s_next) 0 * θ s)
        have hhead_zero :
            (∑ s ∈ Finset.univ.filter (fun k : Fin n => k.val < v),
              dz s (cplx s_next) 0 * θ s) = 0 :=
          Finset.sum_eq_zero fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            simp [hθ_head s hs]
        rw [← hθ_split, hhead_zero, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        rw [hLθ_tail k hk 0 h0_U, mul_comm]
      have hL_eq : Lθ.apply (cplx s_next) 0 =
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < v),
            Lθ.coeff k 0 * dz k (cplx s_next) 0) + d_next := by
        change (∑ k : Fin n, Lθ.coeff k 0 * dz k (cplx s_next) 0) = _
        rw [← hsplit, htail_sum, hd_sum]
      exact eq_sub_iff_add_eq'.mpr hL_eq.symm
    -- Step 5: `|a_k(0)| ≤ K''_0 ε^{1/3}` and `|∂_k s_{v+1}(0)| ≤ C_deriv` give `c_{7.2}/4 ≤ |d_{v+1}| ≤ C_d`.
    have step5_bounds : c72 / 4 ≤ ‖d_next‖ ∧ ‖d_next‖ ≤ C_d := by
      have hs_bd : ∀ k : Fin n, ‖dz k (cplx s_next) 0‖ ≤ C_deriv :=
        (step_deriv_bound.2 useIm_θ).2
      have hupper : ‖d_next‖ ≤ C_d := by
        rw [step4_formula.1]
        calc ‖∑ s : Fin n, dz s (cplx s_next) 0 * θ s‖
            ≤ ∑ s : Fin n, ‖dz s (cplx s_next) 0 * θ s‖ := norm_sum_le _ _
          _ ≤ ∑ _s : Fin n, C_deriv := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [norm_mul]
              have hθs : ‖θ s‖ ≤ 1 := by
                simpa [hθ_norm] using PiLp.norm_apply_le θ s
              simpa only [mul_one] using mul_le_mul (hs_bd s) hθs (norm_nonneg _) hCderiv_pos.le
          _ = C_d := by simp [C_d]
      have hlower : c72 / 4 ≤ ‖d_next‖ := by
        let err : ℂ :=
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < v),
            Lθ.coeff k 0 * dz k (cplx s_next) 0
        have herr_le : ‖err‖ ≤ c72 / 4 := by
          have hcard_le : (Finset.univ.filter (fun k : Fin n => k.val < v)).card ≤ n := by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k => k.val < v)
          have hterm_le :
              ∀ k ∈ Finset.univ.filter (fun k : Fin n => k.val < v),
                ‖Lθ.coeff k 0 * dz k (cplx s_next) 0‖ ≤
                  K'' 0 * Real.rpow ε ((1 : ℝ) / 3) * C_deriv := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hk_eps : ‖Lθ.coeff k 0‖ ≤ K'' 0 * Real.rpow ε ((1 : ℝ) / 3) := by
              have hcoeff : Lθ.coeff k 0 = (Lθ_fn θ).coeff k 0 := congrArg (fun u => u k) hLθ_eq_0
              rw [hcoeff]
              simpa [hθ_norm] using hLθ_eps step3_lam k hk
            rw [norm_mul]
            exact mul_le_mul hk_eps (hs_bd k) (norm_nonneg _)
              (mul_nonneg (hK''_pos 0).le (Real.rpow_nonneg sys.ε_pos.le _))
          have hrpow_le : Real.rpow ε ((1 : ℝ) / 3) ≤ c72 / (4 * D_err) := by
            have hε_cube : ε ≤ (c72 / (4 * D_err)) ^ 3 :=
              hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
            have h1 : Real.rpow ε ((1 : ℝ) / 3) ≤
                Real.rpow ((c72 / (4 * D_err)) ^ 3) ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow sys.ε_pos.le hε_cube (by norm_num)
            have h2 :
                Real.rpow ((c72 / (4 * D_err)) ^ (3 : ℕ)) ((1 : ℝ) / 3) = c72 / (4 * D_err) := by
              change ((c72 / (4 * D_err)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = c72 / (4 * D_err)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
            exact h1.trans_eq h2
          calc ‖err‖
              ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < v),
                  ‖Lθ.coeff k 0 * dz k (cplx s_next) 0‖ := norm_sum_le _ _
            _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin n => k.val < v),
                  K'' 0 * Real.rpow ε ((1 : ℝ) / 3) * C_deriv := Finset.sum_le_sum hterm_le
            _ = ((Finset.univ.filter (fun k : Fin n => k.val < v)).card : ℝ) *
                  (K'' 0 * Real.rpow ε ((1 : ℝ) / 3) * C_deriv) := by simp
            _ ≤ (n : ℝ) * (K'' 0 * Real.rpow ε ((1 : ℝ) / 3) * C_deriv) := by
                have hcard_r :
                    ((Finset.univ.filter (fun k : Fin n => k.val < v)).card : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast hcard_le
                exact mul_le_mul_of_nonneg_right hcard_r
                  (mul_nonneg (mul_nonneg (hK''_pos 0).le (Real.rpow_nonneg sys.ε_pos.le _))
                    hCderiv_pos.le)
            _ = D_err * Real.rpow ε ((1 : ℝ) / 3) := by dsimp [D_err]; ring
            _ ≤ D_err * (c72 / (4 * D_err)) :=
                mul_le_mul_of_nonneg_left hrpow_le hDerr_pos.le
            _ = c72 / 4 := by field_simp [hDerr_pos.ne']
        have hL_tri : ‖Lθ.apply (cplx s_next) 0‖ ≤ ‖d_next‖ + ‖err‖ := by
          have hsum : Lθ.apply (cplx s_next) 0 = d_next + err := by
            rw [step4_formula.2]; exact (sub_add_cancel _ _).symm
          rw [hsum]
          exact norm_add_le d_next err
        linarith
      exact ⟨hlower, hupper⟩
    -- Step 6: Naturality `(Γ⁻¹_* L_θ) ρ_{v+1}(0) = L_θ s_{v+1}(0)`.
    have step6_nat :
        (VField.pullback Γ Lθ).apply (cplx ρ_next) 0 = Lθ.apply (cplx s_next) 0 := by
      have hBi : IsBiholomorphOn Γ Set.univ Set.univ := hΓ_adm.isPolyAutomorphism.isBiholomorphOn_univ
      have hs_diff : DifferentiableAt ℝ (cplx s_next) (Γ 0) := by
        rw [hΓ_adm.map_zero]
        exact (step_deriv_bound.2 useIm_θ).1.contDiffAt.differentiableAt (by simp)
      exact (VField.pullback_apply hBi Lθ (Set.mem_univ 0) hs_diff).trans (by rw [hΓ_adm.map_zero])
    -- Pure-jet normalization via Lemma `c87:aux:W7b-N1` (`normalPureJet`).
    have step7_pj :
        ∃ h : Cn n → ℂ,
          IsHolPolyFn h ∧
          h 0 = 0 ∧
          (∀ z w : Cn n, (∀ i : Fin n, v < i.val → z i = w i) → h z = h w) ∧
          (∀ ν : Fin n → ℕ, T < midxAbs ν → wirt ν 0 h = 0) ∧
          dz vIdx (cplx (ρ_next ∘ coordShear vIdx d_next⁻¹ h)) 0 = 1 ∧
          SatisfiesPJ T vIdx (ρ_next ∘ coordShear vIdx d_next⁻¹ h) := by
      have hT_pos : 1 ≤ T := by omega
      have hd_ne : d_next ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) step5_bounds.1)
      have hs_cont : ContDiffAt ℝ ∞ s_next 0 :=
        Complex.reCLM.contDiff.contDiffAt.comp 0 (step_deriv_bound.2 useIm_θ).1.contDiffAt
      have hΓ_cont : ContDiffAt ℝ ∞ Γ 0 := hΓ_adm.isPolyAutomorphism.contDiff.contDiffAt
      have hρ_cont : ContDiffAt ℝ (T + 1 : ℕ) ρ_next 0 := by
        have hcomp : ContDiffAt ℝ ∞ (s_next ∘ Γ) 0 := by
          rw [← hΓ_adm.map_zero] at hs_cont
          exact hs_cont.comp 0 hΓ_cont
        exact hcomp.of_le (by simp)
      obtain ⟨hex, hprop⟩ :=
        (normalPureJet n T hT_pos).choose_spec.choose_spec.2.2 hρ_cont hd_ne
      obtain ⟨h, ⟨hh_poly, hh_zero, hh_strict, hh_deg, hh_PJ⟩, _⟩ := hex
      have hres := hprop h hh_poly hh_zero hh_strict hh_deg hh_PJ
      exact ⟨h, hh_poly, hh_zero, fun z w hzw => hh_strict z w (fun i hi => hzw i hi),
        hh_deg, hres.2.1.1, hres.2.1.2⟩
    exact ⟨step5_bounds.1, step5_bounds.2, step6_nat, step7_pj⟩
  · refine ⟨1, fun _ => 1 / 2, zero_lt_one, fun _ => ⟨by norm_num, le_rfl⟩, ?_⟩
    intro v p Λ_ext ε sys
    exfalso
    apply hvalid
    refine ⟨sys.isPackageSeq, sys.two_le_n, ?_⟩
    have h1 : (2 : ℝ) ≤ sys.lamNext := sys.two_le_lamNext
    have h2 : sys.lamNext ≤ (T : ℝ) := sys.lamNext_le_T
    exact_mod_cast h1.trans h2

end Catlin.C87.W7b
