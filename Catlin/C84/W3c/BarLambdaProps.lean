import Mathlib
import Catlin.C84.W3c.BarLambda
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3c.ExistsNu
import Catlin.C84.W3c.RankOnR
import Catlin.C84.W3a.Cartan
import Catlin.C84.W3c.Bprime
import Catlin.DF78.W3b.MemNullSpaceIff

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

private theorem bar_contDiffOn_of_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : ContDiffOn ℝ ∞ L Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro j
  rcases hL j with ⟨p, _, hp⟩
  rw [hp, contDiffOn_univ]
  exact IsCodimOneField.contDiff_polyToFn p

private theorem bar_propJWeightSum_prev {n p μ ν : ℕ} {recip : Fin n → ℝ} (hanti : Antitone recip)
    (hpν : p + 1 ≤ ν) (hνμ : ν < μ) (hν_pos : 0 < ν) (hν_lt : ν < n) (w : Word n) :
    propJWeightSum p μ recip ⟨ν - 1, by omega⟩ w =
      barLowerSum p ν recip w + (barUpperCount ν μ w : ℝ) * recip ⟨ν - 1, by omega⟩ := by
  unfold propJWeightSum barLowerSum barUpperCount
  rw [← barLowerFinset_union_barUpperFinset hpν hνμ,
    Finset.sum_union (disjoint_barLowerFinset_barUpperFinset n p ν μ)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k.val < ν := (mem_barLowerFinset_iff.mp hk).2
    have hk_le : k ≤ ⟨ν - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    rw [max_eq_left (hanti hk_le)]
  · rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_ge : ν ≤ k.val := (mem_barUpperFinset_iff.mp hk).1
    have hk_ge' : (⟨ν - 1, by omega⟩ : Fin n) ≤ k := Fin.mk_le_mk.mpr (by omega)
    rw [max_eq_right (hanti hk_ge')]

private theorem bar_word_props {n p μ ν : ℕ} {Λ : Weight n} (hstd : IsStandardWeight p Λ)
    {L' : Fin n → VField n} {ρ₁ : Cn n → ℝ} {R : Set (Cn n)}
    (hν_lo : p + 1 ≤ ν) (hν_hi : ν + 1 < μ) (hν_lt : ν < n)
    (hmin : ∀ ν' : ℕ, p + 1 ≤ ν' → ν' < ν → ¬ ExistsNonzeroPropJOn p μ ν' Λ.recip L' ρ₁ R)
    {w : Word n} (hw : IsBarLambdaWord p μ ν Λ.recip L' ρ₁ R w) :
    let νIdx : Fin n := ⟨ν, hν_lt⟩
    let νPrev : Fin n := ⟨ν - 1, by omega⟩
    1 ≤ barUpperCount ν μ w ∧
    barLowerSum p ν Λ.recip w < 1 ∧
    0 < wordLambda p μ ν Λ.recip w ∧
    wordLambda p μ ν Λ.recip w < Λ.toRealTuple νIdx ∧
    barLowerSum p ν Λ.recip w +
      (wordLambda p μ ν Λ.recip w)⁻¹ * (barUpperCount ν μ w : ℝ) = 1 ∧
    (p + 2 ≤ ν → Λ.toRealTuple νPrev ≤ wordLambda p μ ν Λ.recip w ∧
      3 ≤ wordLambda p μ ν Λ.recip w) := by
  intro νIdx νPrev
  have hfin : Λ.IsFinite := hstd.isFinite
  have hrec_pos : ∀ k : Fin n, 0 < Λ.recip k := Λ.isFinite_iff_recip_pos.mp hfin
  have hanti : Antitone Λ.recip := Λ.antitone_recip
  obtain ⟨hwNat, hw_nz⟩ := hw
  obtain ⟨hν_lt', hwJ⟩ := (Word.hasPropertyJNat_succ_iff p μ ν Λ.recip w).mp hwNat
  have hup : 1 ≤ barUpperCount ν μ w := by
    by_contra hlt
    have hup0 : barUpperCount ν μ w = 0 := by omega
    obtain ⟨hp2, hw_pred⟩ := hasPropertyJ_pred_of_barUpperCount_eq_zero hanti hν_lt' hwJ hup0
    have hw_nat_pred : Word.HasPropertyJNat p μ ((ν - 1) + 1) Λ.recip w :=
      (Word.hasPropertyJNat_succ_iff p μ (ν - 1) Λ.recip w).mpr ⟨by omega, hw_pred⟩
    exact hmin (ν - 1) (by omega) (by omega) ⟨w, hw_nat_pred, hw_nz⟩
  have hsum_lt : barLowerSum p ν Λ.recip w + (barUpperCount ν μ w : ℝ) * Λ.recip νIdx < 1 := by
    rw [← propJWeightSum_eq_barLower_add_barUpper (p := p) (μ := μ) (ν := ν) hanti hν_lo
      (by omega) hν_lt w]
    exact hwJ.2.2.2.2.2
  have hup_pos : (0 : ℝ) < (barUpperCount ν μ w : ℝ) := by exact_mod_cast hup
  have hlo : barLowerSum p ν Λ.recip w < 1 := by
    have : 0 < (barUpperCount ν μ w : ℝ) * Λ.recip νIdx := mul_pos hup_pos (hrec_pos νIdx)
    linarith
  have hpos : 0 < wordLambda p μ ν Λ.recip w := wordLambda_pos hup hlo
  have hlt_top : wordLambda p μ ν Λ.recip w < Λ.toRealTuple νIdx := by
    have h1 := wordLambda_lt_inv_recip hanti hν_lt' (hrec_pos ⟨ν, hν_lt'⟩) hwJ hup
    simpa [Weight.toRealTuple] using h1
  have heq_one := barLowerSum_add_inv_wordLambda_mul_eq_one hup hlo
  refine ⟨hup, hlo, hpos, hlt_top, heq_one, fun hp2 => ?_⟩
  have hlam_ge3 : 3 ≤ Λ.toRealTuple νPrev := by
    have hle := hstd.2.2 νPrev (by dsimp [νPrev]; omega)
    rw [← Λ.coe_toRealTuple_of_ne_top (hfin νPrev)] at hle
    exact WithTop.coe_le_coe.mp hle
  have hge_prev : Λ.toRealTuple νPrev ≤ wordLambda p μ ν Λ.recip w := by
    by_contra hlt_prev
    push Not at hlt_prev
    have hrecip_lt : Λ.recip νPrev < (wordLambda p μ ν Λ.recip w)⁻¹ := by
      have hinv := inv_strictAnti₀ hpos hlt_prev
      simpa [Weight.toRealTuple] using hinv
    have hsplit_prev := bar_propJWeightSum_prev (p := p) (μ := μ) (ν := ν) hanti hν_lo
      (by omega) (by omega) hν_lt w
    have hmul_lt : (barUpperCount ν μ w : ℝ) * Λ.recip νPrev <
        (wordLambda p μ ν Λ.recip w)⁻¹ * (barUpperCount ν μ w : ℝ) := by
      nlinarith
    have hsum_prev_lt : propJWeightSum p μ Λ.recip νPrev w < 1 := by linarith
    have hw_pred : Word.HasPropertyJ p μ Λ.recip νPrev w :=
      ⟨by dsimp [νPrev]; omega, by dsimp [νPrev]; omega, hwJ.2.2.1, hwJ.2.2.2.1,
        hwJ.2.2.2.2.1, hsum_prev_lt⟩
    have hw_nat_pred : Word.HasPropertyJNat p μ ((ν - 1) + 1) Λ.recip w :=
      (Word.hasPropertyJNat_succ_iff p μ (ν - 1) Λ.recip w).mpr ⟨by omega, hw_pred⟩
    exact hmin (ν - 1) (by omega) (by omega) ⟨w, hw_nat_pred, hw_nz⟩
  exact ⟨hge_prev, le_trans hlam_ge3 hge_prev⟩

private theorem bar_step3_nu_eq {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let R := axisR Λ.recip L_n
    let μ := defMu p L' (orbitFirstIdx B.hn Λ.recip L_n)
    let ν := defNu p μ Λ.recip L' ρ₁ R
    μ ≤ n → ν < n → ν = p + 1 →
    (∀ w : Word n, IsBarLambdaWord p μ ν Λ.recip L' ρ₁ R w →
      3 ≤ wordLambda p μ ν Λ.recip w) ∧
    ∀ (hν_pos : 0 < ν) (hν_lt : ν < n),
      Λ.toRealTuple ⟨ν - 1, Nat.lt_trans (Nat.sub_lt hν_pos Nat.zero_lt_one) hν_lt⟩ ≤ 3 := by
  intro L' ρ₁ R μ ν hμn hν_lt hν_eq
  have hfin : Λ.IsFinite := hT.isStandard.isFinite
  have hlam_le3 : ∀ (hν_pos : 0 < ν) (hν_lt : ν < n),
      Λ.toRealTuple ⟨ν - 1, Nat.lt_trans (Nat.sub_lt hν_pos Nat.zero_lt_one) hν_lt⟩ ≤ 3 := by
    intro hν_pos hν_lt'
    let νPrev : Fin n := ⟨ν - 1, Nat.lt_trans (Nat.sub_lt hν_pos Nat.zero_lt_one) hν_lt'⟩
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · have hprev_eq : νPrev = ⟨0, B.hn⟩ := Fin.ext (by show ν - 1 = 0; omega)
      have h1 : Λ νPrev = 1 := hprev_eq ▸ hT.isStandard.hasBaseWeights.1 B.hn
      have hcoe : ((Λ.toRealTuple νPrev : ℝ) : WithTop ℝ) = ((1 : ℝ) : WithTop ℝ) := by
        rw [Λ.coe_toRealTuple_of_ne_top (hfin νPrev), h1]; rfl
      have hreal : Λ.toRealTuple νPrev = 1 := WithTop.coe_inj.mp hcoe
      linarith
    · have hprev_val : 1 ≤ νPrev.val ∧ νPrev.val ≤ p := by show 1 ≤ ν - 1 ∧ ν - 1 ≤ p; omega
      have h2 : Λ νPrev = 2 := hT.isStandard.hasBaseWeights.2 νPrev hprev_val.1 hprev_val.2
      have hcoe : ((Λ.toRealTuple νPrev : ℝ) : WithTop ℝ) = ((2 : ℝ) : WithTop ℝ) := by
        rw [Λ.coe_toRealTuple_of_ne_top (hfin νPrev), h2]; rfl
      have hreal : Λ.toRealTuple νPrev = 2 := WithTop.coe_inj.mp hcoe
      linarith
  refine ⟨fun w hw => ?_, hlam_le3⟩
  obtain ⟨hwNat, ⟨z, hzR, hne_z⟩⟩ := hw
  obtain ⟨_, hwJ⟩ := (Word.hasPropertyJNat_succ_iff p μ ν Λ.recip w).mp hwNat
  have hletters := hwJ.2.2.2.2.1
  have hlam_len : wordLambda p μ ν Λ.recip w = (w.length : ℝ) := by
    rw [hν_eq]
    exact wordLambda_self_eq_length Λ.recip hletters
  rw [hlam_len]
  by_contra hlt3
  have hlen_eq2 : w.length = 2 := by
    have hlen2 : 2 ≤ w.length := hwJ.2.2.1
    have hlt_nat : w.length < 3 := by exact_mod_cast (lt_of_not_ge hlt3)
    omega
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at hlen_eq2
  · simp at hlen_eq2
  · have hBp := Bprime B Λ hT L_n hLn hm
    obtain ⟨B', hB'_data, _, hB'_psh, _, _⟩ := hBp.1.1
    have hB'_r : B'.r = rhoFn B.toBoundaryData Λ.recip L_n := congrArg BoundaryData.r hB'_data
    have hρ1_eq : B'.r1 = ρ₁ := by
      change B'.r ⟨0, B'.hn⟩ = rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
      rw [hB'_r]
    have hρ₁_smooth : ContDiffOn ℝ ∞ ρ₁ Set.univ := hρ1_eq ▸ B'.r1_def.smooth
    have hρ₁_c2 : ContDiffOn ℝ 2 ρ₁ Set.univ := hρ₁_smooth.of_le (by simp)
    have hρ₁_psh : IsPshOn Set.univ ρ₁ := hρ1_eq ▸ hB'_psh
    have ha_rng := hletters a (by simp)
    have hb_rng := hletters b (by simp)
    have hLa_c1 : ContDiffOn ℝ 1 (L' a.1) Set.univ :=
      (bar_contDiffOn_of_HclassVF10 (hBp.1.2.2.1 a.1 (by omega))).of_le (by simp)
    have hLb_c1 : ContDiffOn ℝ 1 (L' b.1) Set.univ :=
      (bar_contDiffOn_of_HclassVF10 (hBp.1.2.2.1 b.1 (by omega))).of_le (by simp)
    have hLa_tan : ∀ u ∈ Set.univ, (L' a.1).apply (cplx ρ₁) u = 0 := fun u _ =>
      (hBp.2.2.2.2.2.1 a.1 ha_rng.1 (by omega) u).1
    have hLb_tan : ∀ u ∈ Set.univ, (L' b.1).apply (cplx ρ₁) u = 0 := fun u _ =>
      (hBp.2.2.2.2.2.1 b.1 hb_rng.1 (by omega) u).1
    have hcart := cartan isOpen_univ hρ₁_c2 hLa_c1 hLb_c1 hLa_tan hLb_tan z (Set.mem_univ z)
    have hcart_rev := cartan isOpen_univ hρ₁_c2 hLb_c1 hLa_c1 hLb_tan hLa_tan z (Set.mem_univ z)
    have hrank := (rankOnR B Λ hT L_n hLn hm).1
    have ha_null : L' a.1 z ∈ DF78.nullSpace ρ₁ z := hrank z hzR a.1 ha_rng.1
    have hnull_a := (DF78.memNullSpaceIff isOpen_univ hρ₁_smooth hρ₁_psh (Set.mem_univ z)
      (L' a.1 z)).2 ha_null (L' b.1 z)
    have hzero : evalListD (cplx ρ₁) (Word.realize L' [a, b]) z = 0 := by
      cases ha2 : a.2 <;> cases hb2 : b.2
      · simp only [Word.realize, _root_.List.map_cons, _root_.List.map_nil, ha2, hb2,
          Bool.false_eq_true, ↓reduceIte, evalListD_pair]
        exact hcart.2.2.1
      · simp only [Word.realize, _root_.List.map_cons, _root_.List.map_nil, ha2, hb2,
          Bool.false_eq_true, ↓reduceIte, evalListD_pair]
        rw [hcart.1, CVField.ddbar_ofHol_ofBar]
        exact hnull_a.1
      · simp only [Word.realize, _root_.List.map_cons, _root_.List.map_nil, ha2, hb2,
          Bool.false_eq_true, ↓reduceIte, evalListD_pair]
        rw [hcart_rev.2.1, CVField.ddbar_ofHol_ofBar, hnull_a.2, neg_zero]
      · simp only [Word.realize, _root_.List.map_cons, _root_.List.map_nil, ha2, hb2,
          ↓reduceIte, evalListD_pair]
        exact hcart.2.2.2
    exact hne_z hzero
  · simp at hlen_eq2

end Helpers

/-- [c84:aux:W3-barlambda] Finiteness, rationality, and bounds `λ_ν ≤ λ̄_{ν+1} < λ_{ν+1}`, `λ̄_{ν+1} ≥ 3` of `λ̄_{ν+1}`; sub-weight list vanishing on `R`; and standard finite weight membership `Λ̄ ∈ Γ_{μ-1, ν+1}`. -/
theorem barLambdaProps {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let R := axisR Λ.recip L_n
    let μ := defMu p L' j₁
    let ν := defNu p μ Λ.recip L' ρ₁ R
    let barLam := barLambda p μ ν Λ.recip L' ρ₁ R
    ∃ (hν_pos : 0 < ν) (hν_lt : ν < n),
      let νPrev : Fin n := ⟨ν - 1, Nat.lt_trans (Nat.sub_lt hν_pos Nat.zero_lt_one) hν_lt⟩
      let νIdx : Fin n := ⟨ν, hν_lt⟩
      ((∀ w : Word n, IsBarLambdaWord p μ ν Λ.recip L' ρ₁ R w →
          1 ≤ barUpperCount ν μ w ∧
          barLowerSum p ν Λ.recip w < 1 ∧
          0 < wordLambda p μ ν Λ.recip w ∧
          wordLambda p μ ν Λ.recip w < Λ.toRealTuple νIdx ∧
          barLowerSum p ν Λ.recip w +
            (wordLambda p μ ν Λ.recip w)⁻¹ * (barUpperCount ν μ w : ℝ) = 1) ∧
        (barLambdaSet p μ ν Λ.recip L' ρ₁ R).Finite ∧
        (∃ w₀ : Word n,
          IsBarLambdaWord p μ ν Λ.recip L' ρ₁ R w₀ ∧
          wordLambda p μ ν Λ.recip w₀ = barLam) ∧
        Λ.toRealTuple νPrev ≤ barLam ∧
        barLam < Λ.toRealTuple νIdx ∧
        3 ≤ barLam ∧
        (∃ q : ℚ, (q : ℝ) = barLam) ∧
        (ν = p + 1 → Λ.toRealTuple νPrev ≤ 2 ∧ (2 : ℝ) < 3 ∧ 3 ≤ barLam)) ∧
      (∀ w : Word n,
        w.IsOrdered →
        (∀ x ∈ w, p + 1 ≤ x.1.val ∧ x.1.val + 1 < μ) →
        barLowerSum p ν Λ.recip w + (barUpperCount ν μ w : ℝ) / barLam < 1 →
        ∀ z ∈ R, evalListD (cplx ρ₁) (Word.realize L' w) z = 0) ∧
      (∃ hbar : barLam ∈ W4.adm (W4.prefixWeight ν Λ),
        (barLambdaWeight μ ν hbar).IsFinite ∧
        IsStandardWeight p (barLambdaWeight μ ν hbar) ∧
        (barLambdaWeight μ ν hbar).InGammaNV (ν + 1) ∧
        (W4.extendWeight (ν + 1) (W4.prefixWeight ν Λ) hbar).IsFinite) := by
  intro j₁ L' ρ₁ R μ ν barLam
  obtain ⟨hμ3, hμn, hν_lo, hν_hi, hne, hmin⟩ := existsNu B Λ hT L_n hLn hm
  change p + 3 ≤ μ at hμ3
  change μ ≤ n at hμn
  change p + 1 ≤ ν at hν_lo
  change ν ≤ μ - 2 at hν_hi
  change ExistsNonzeroPropJOn p μ ν Λ.recip L' ρ₁ R at hne
  change ∀ ν' : ℕ, p + 1 ≤ ν' → ν' < ν → ¬ ExistsNonzeroPropJOn p μ ν' Λ.recip L' ρ₁ R at hmin
  have hν_pos : 0 < ν := by omega
  have hν_lt : ν < n := by omega
  let νPrev : Fin n := ⟨ν - 1, Nat.lt_trans (Nat.sub_lt hν_pos Nat.zero_lt_one) hν_lt⟩
  let νIdx : Fin n := ⟨ν, hν_lt⟩
  have hfin : Λ.IsFinite := hT.isStandard.isFinite
  have hrec_pos : ∀ k : Fin n, 0 < Λ.recip k := Λ.isFinite_iff_recip_pos.mp hfin
  have hanti : Antitone Λ.recip := Λ.antitone_recip
  have hw_props : ∀ w : Word n, IsBarLambdaWord p μ ν Λ.recip L' ρ₁ R w →
      1 ≤ barUpperCount ν μ w ∧
      barLowerSum p ν Λ.recip w < 1 ∧
      0 < wordLambda p μ ν Λ.recip w ∧
      wordLambda p μ ν Λ.recip w < Λ.toRealTuple νIdx ∧
      barLowerSum p ν Λ.recip w +
        (wordLambda p μ ν Λ.recip w)⁻¹ * (barUpperCount ν μ w : ℝ) = 1 ∧
      (p + 2 ≤ ν → Λ.toRealTuple νPrev ≤ wordLambda p μ ν Λ.recip w ∧
        3 ≤ wordLambda p μ ν Λ.recip w) := fun w hw =>
    bar_word_props hT.isStandard hν_lo (by omega) hν_lt hmin hw
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := exists_word_eq_barLambda (fun h => hrec_pos ⟨ν, h⟩) hne
  obtain ⟨hup₀, hlo₀, hpos₀, hlt₀, _, hge₀⟩ := hw_props w₀ hw₀
  have hlt_idx : barLam < Λ.toRealTuple νIdx := by
    change barLambda p μ ν Λ.recip L' ρ₁ R < Λ.toRealTuple νIdx
    rw [← hw₀_eq]; exact hlt₀
  have hbar_pos : 0 < barLam := by
    change 0 < barLambda p μ ν Λ.recip L' ρ₁ R
    rw [← hw₀_eq]; exact hpos₀
  have hge_prev_and_3 : Λ.toRealTuple νPrev ≤ barLam ∧ 3 ≤ barLam := by
    by_cases hν_eq : ν = p + 1
    · have h3 := bar_step3_nu_eq B Λ hT L_n hLn hm hμn hν_lt hν_eq
      have h3_w₀ := h3.1 w₀ hw₀
      rw [hw₀_eq] at h3_w₀
      exact ⟨le_trans (h3.2 hν_pos hν_lt) h3_w₀, h3_w₀⟩
    · have hp2 : p + 2 ≤ ν := by omega
      have h2 := hge₀ hp2
      rw [hw₀_eq] at h2
      exact h2
  have hle_last : Λ.toRealTuple ⟨ν - 1, by omega⟩ ≤ wordLambda p μ ν Λ.recip w₀ := by
    rw [hw₀_eq]; exact hge_prev_and_3.1
  have hbar : barLam ∈ W4.adm (W4.prefixWeight ν Λ) := by
    change barLambda p μ ν Λ.recip L' ρ₁ R ∈ W4.adm (W4.prefixWeight ν Λ)
    rw [← hw₀_eq]
    exact wordLambda_mem_adm hfin hν_lo (le_of_lt hν_lt) hup₀ hlo₀ hle_last
  have hrat : ∃ q : ℚ, (q : ℝ) = barLam := by
    obtain ⟨q, _, hq⟩ := W4.exists_rat_of_mem_adm hbar
    exact ⟨q, hq.symm⟩
  have step3_le_two : ν = p + 1 → Λ.toRealTuple νPrev ≤ 2 := by
    intro hν_eq
    by_cases hp0 : p = 0
    · have hprev_eq : νPrev = ⟨0, B.hn⟩ := Fin.ext (by show ν - 1 = 0; omega)
      have h1 : Λ νPrev = 1 := hprev_eq ▸ hT.isStandard.hasBaseWeights.1 B.hn
      have hcoe : ((Λ.toRealTuple νPrev : ℝ) : WithTop ℝ) = ((1 : ℝ) : WithTop ℝ) := by
        rw [Λ.coe_toRealTuple_of_ne_top (hfin νPrev), h1]; rfl
      have hreal : Λ.toRealTuple νPrev = 1 := WithTop.coe_inj.mp hcoe
      linarith
    · have hprev_val : 1 ≤ νPrev.val ∧ νPrev.val ≤ p := by show 1 ≤ ν - 1 ∧ ν - 1 ≤ p; omega
      have h2 : Λ νPrev = 2 := hT.isStandard.hasBaseWeights.2 νPrev hprev_val.1 hprev_val.2
      have hcoe : ((Λ.toRealTuple νPrev : ℝ) : WithTop ℝ) = ((2 : ℝ) : WithTop ℝ) := by
        rw [Λ.coe_toRealTuple_of_ne_top (hfin νPrev), h2]; rfl
      have hreal : Λ.toRealTuple νPrev = 2 := WithTop.coe_inj.mp hcoe
      linarith
  refine ⟨hν_pos, hν_lt, ?_, ?_, ?_⟩
  · refine ⟨fun w hw => ?_, finite_barLambdaSet p μ ν (fun h => hrec_pos ⟨ν, h⟩) L' ρ₁ R,
      ⟨w₀, hw₀, hw₀_eq⟩, hge_prev_and_3.1, hlt_idx, hge_prev_and_3.2, hrat,
      fun hνeq => ⟨step3_le_two hνeq, by norm_num, hge_prev_and_3.2⟩⟩
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := hw_props w hw
    exact ⟨h1, h2, h3, h4, h5⟩
  · -- Part (b): Step 5
    intro w hw_ord hw_letters hsum z hzR
    by_cases hlen : w.length < 2
    · rcases w with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · simp [Word.realize_nil, evalListD_nil]
      · simp [Word.realize_cons, Word.realize_nil, evalListD_singleton]
      · simp at hlen
    · have hlen2 : 2 ≤ w.length := by omega
      by_cases hup0 : barUpperCount ν μ w = 0
      · have hlo : barLowerSum p ν Λ.recip w < 1 := by simpa [hup0] using hsum
        have hprop : propJWeightSum p μ Λ.recip νIdx w < 1 := by
          rw [propJWeightSum_eq_barLower_add_barUpper (p := p) (μ := μ) (ν := ν) hanti hν_lo
            (by omega) hν_lt w, hup0, Nat.cast_zero, zero_mul, add_zero]
          exact hlo
        have hwJ : Word.HasPropertyJ p μ Λ.recip νIdx w :=
          ⟨by show p + 1 ≤ ν; omega, by show ν + 1 < μ; omega, hlen2, hw_ord, hw_letters, hprop⟩
        obtain ⟨hp2, hw_pred⟩ := hasPropertyJ_pred_of_barUpperCount_eq_zero hanti hν_lt hwJ hup0
        have hw_nat_pred : Word.HasPropertyJNat p μ ((ν - 1) + 1) Λ.recip w :=
          (Word.hasPropertyJNat_succ_iff p μ (ν - 1) Λ.recip w).mpr ⟨by omega, hw_pred⟩
        by_contra hne_z
        exact hmin (ν - 1) (by omega) (by omega) ⟨w, hw_nat_pred, z, hzR, hne_z⟩
      · have hup1 : 1 ≤ barUpperCount ν μ w := Nat.pos_of_ne_zero hup0
        have hrecip_lt : Λ.recip νIdx < barLam⁻¹ := by
          have hinv := inv_strictAnti₀ hbar_pos hlt_idx
          simpa [Weight.toRealTuple] using hinv
        have hup_pos : (0 : ℝ) < (barUpperCount ν μ w : ℝ) := by exact_mod_cast hup1
        have hmul_le : (barUpperCount ν μ w : ℝ) * Λ.recip νIdx ≤
            (barUpperCount ν μ w : ℝ) / barLam := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (le_of_lt hrecip_lt) (le_of_lt hup_pos)
        have hprop_lt : propJWeightSum p μ Λ.recip νIdx w < 1 := by
          rw [propJWeightSum_eq_barLower_add_barUpper (p := p) (μ := μ) (ν := ν) hanti hν_lo
            (by omega) hν_lt w]
          linarith
        have hw_nat : Word.HasPropertyJNat p μ (ν + 1) Λ.recip w :=
          (Word.hasPropertyJNat_succ_iff p μ ν Λ.recip w).mpr
            ⟨hν_lt, by show p + 1 ≤ ν; omega, by show ν + 1 < μ; omega, hlen2, hw_ord,
              hw_letters, hprop_lt⟩
        have hlo : barLowerSum p ν Λ.recip w < 1 := by
          have hdiv_pos : 0 < (barUpperCount ν μ w : ℝ) / barLam := div_pos hup_pos hbar_pos
          linarith
        have hden_pos : 0 < 1 - barLowerSum p ν Λ.recip w := by linarith
        have hlam_lt : wordLambda p μ ν Λ.recip w < barLam := by
          unfold wordLambda
          rw [div_lt_iff₀ hden_pos]
          have h1 : (barUpperCount ν μ w : ℝ) / barLam < 1 - barLowerSum p ν Λ.recip w := by
            linarith
          have hmul := mul_lt_mul_of_pos_right h1 hbar_pos
          rwa [div_mul_cancel₀ _ (ne_of_gt hbar_pos), mul_comm] at hmul
        by_contra hne_z
        have hbar_le := barLambda_le_wordLambda (fun h => hrec_pos ⟨ν, h⟩)
          (w := w) ⟨hw_nat, z, hzR, hne_z⟩
        linarith
  · -- Part (c): Step 6
    exact ⟨hbar, barLambdaWeight_isFinite μ ν hbar,
      barLambdaWeight_isStandardWeight hT.isStandard μ hν_lo (le_of_lt hν_lt) hbar hge_prev_and_3.2,
      barLambdaWeight_inGammaNV μ ν hbar,
      W4.extendWeight_isFinite (W4.prefixWeight ν Λ) hbar⟩

end Catlin.C84.W3
