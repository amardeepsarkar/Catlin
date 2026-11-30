import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W1a.MultitypeExists
import Catlin.C84.W1a.ShortListsVanish
import Catlin.C84.W1a.CStarAttained
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.BoundarySystemPullback
import Catlin.C84.W1b.HypW
import Catlin.C84.W1b.Prop36
import Catlin.C84.W1b.Cor35

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem isOpen_inter_preimage_of_biholo {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ V U) {U' : Set (Cn n)} (hU' : IsOpen U') :
    IsOpen (V ∩ Φ ⁻¹' U') := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hyV, hyU'⟩
  have hΦ_at : DifferentiableAt ℂ Φ y :=
    hΦ.differentiableOn.differentiableAt (hΦ.isOpen_source.mem_nhds hyV)
  exact Filter.inter_mem (hΦ.isOpen_source.mem_nhds hyV)
    (hΦ_at.continuousAt.preimage_mem_nhds (hU'.mem_nhds hyU'))

private theorem isBiholomorphOn_restrict_target {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ V U) {U' : Set (Cn n)} (hU' : IsOpen U') (hsub : U' ⊆ U) :
    IsBiholomorphOn Φ (V ∩ Φ ⁻¹' U') U' := by
  obtain ⟨hV, hU, hDiff, hMaps, Ψ, hΨ, hMapsΨ, hLeft, hRight⟩ := hΦ
  have hBi : IsBiholomorphOn Φ V U := ⟨hV, hU, hDiff, hMaps, Ψ, hΨ, hMapsΨ, hLeft, hRight⟩
  refine ⟨isOpen_inter_preimage_of_biholo hBi hU', hU',
    hDiff.mono Set.inter_subset_left, fun _ hy => hy.2,
    Ψ, hΨ.mono hsub, fun z hz => ⟨hMapsΨ (hsub hz), ?_⟩,
    fun y hy => hLeft y hy.1, fun z hz => hRight z (hsub hz)⟩
  show Φ (Ψ z) ∈ U'
  rw [hRight z (hsub hz)]
  exact hz

private theorem satisfiesTOn_pullback {n : ℕ} {V U S' S : Set (Cn n)} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ V U) (hS'V : S' ⊆ V) (hMapsS : Set.MapsTo Φ S' S)
    {D : BoundaryData n} {p μ : ℕ} (hn : 0 < n)
    (hr0 : ContDiffOn ℝ ∞ (D.r ⟨0, hn⟩) U)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ContDiffOn ℝ ∞ (D.r k) U)
    {X : VField n} (hX : D.SatisfiesTOn p μ hn S X) :
    (D.pullback Φ).SatisfiesTOn p μ hn S' (VField.pullback Φ X) := by
  refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
  · have hwV : w ∈ V := hS'V hw
    have hr_diff : DifferentiableAt ℝ (cplx (D.r ⟨0, hn⟩)) (Φ w) :=
      (hr0.cplx.contDiffAt
        (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hwV))).differentiableAt (by simp)
    change (VField.pullback Φ X).apply (cplx (D.r ⟨0, hn⟩) ∘ Φ) w = 0
    rw [VField.pullback_apply hΦ X hwV hr_diff]
    exact hX.1 (Φ w) (hMapsS hw)
  · have hwV : w ∈ V := hS'V hw
    have hr_c2 : ContDiffAt ℝ 2 (cplx (D.r ⟨0, hn⟩)) (Φ w) :=
      (hr0.cplx.of_le (by simp)).contDiffAt
        (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hwV))
    simp only [BoundaryData.pullback_L, ← CVField.pullback_ofHol, ← CVField.pullback_ofBar]
    change CVField.ddbar (cplx (D.r ⟨0, hn⟩) ∘ Φ)
      (CVField.pullback Φ (CVField.ofHol X))
      (CVField.pullback Φ (CVField.ofBar (D.L j))) w = 0
    rw [CVField.pullback_ddbar hΦ _ _ hwV hr_c2]
    exact hX.2.1 j hj1 hjp (Φ w) (hMapsS hw)
  · have hwV : w ∈ V := hS'V hw
    have hr_diff : DifferentiableAt ℝ (cplx (D.r k)) (Φ w) :=
      ((hrk k hk1 hkμ).cplx.contDiffAt
        (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hwV))).differentiableAt (by simp)
    change (VField.pullback Φ X).apply (cplx (D.r k) ∘ Φ) w = 0
    rw [VField.pullback_apply hΦ X hwV hr_diff]
    exact hX.2.2 k hk1 hkμ (Φ w) (hMapsS hw)

/-- [c84:aux:W4-multi-field-bound] Upper bound `c*_{v+1}(ℬ_v; 0) ≤ λ` from a nonvanishing list at `0` containing one or more germs in `𝒯_{v+1}(ℬ_v)_0` (or their conjugates), assuming `(2.2a)_v` and `(2.2b)_v` (repairs Catlin 1984, p. 569). -/
theorem multiFieldBound {n : ℕ} {U : Set (Cn n)} {p v : ℕ} (hv : v < n)
    (B : BoundarySystem n U 0 p v) (hpsc : LeviPscNear U B.r1 0)
    {lam : ℝ} (hlam : 0 < lam)
    (Ls : _root_.List (CVField n)) (η : Fin Ls.length → Fin n)
    (hlen : 2 ≤ Ls.length)
    (hletters : ∀ i : Fin Ls.length,
      p + 1 ≤ (η i).val ∧ (η i).val ≤ v ∧
      ∃ g : GermConvention n U 0,
        B.toBoundaryData.IsSectionT U p (η i).val B.hn 0 g ∧
        (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field))
    (hI : (Finset.univ.filter (fun i : Fin Ls.length => (η i).val = v)).Nonempty)
    (hsum :
      let I : Finset (Fin Ls.length) := Finset.univ.filter (fun i => (η i).val = v)
      (∑ i ∈ Finset.univ \ I, 1 / B.c (η i)) + (I.card : ℝ) / lam ≤ 1)
    (hne : evalListD (cplx B.r1) Ls 0 ≠ 0)
    (h22a : Level22a p v) (h22b : Level22b p v) :
    B.toBoundaryData.cStar U p v 0 ≤ (lam : WithTop ℝ) := by
  by_contra hnot_le
  have hlt_cstar : (lam : WithTop ℝ) < B.toBoundaryData.cStar U p v 0 := lt_of_not_ge hnot_le
  let M : Weight n := multitype B.r1 0
  let vIdx : Fin n := ⟨v, hv⟩
  -- Step 1: By (2.2a)_v and (2.2b)_v, m_{v+1}(0) = c*_{v+1} > lam, M^v(0) = C^v(B_v), all entries < v are finite.
  have step1 :
      (lam : WithTop ℝ) < M vIdx ∧
      (∀ (i : Fin n) (hi : i.val < v), M i = commutatorEntry B i.val ∧ M i < ⊤) := by
    have h22a_eq := h22a U 0 B hpsc
    have h22b_eq := h22b hv U 0 B hpsc
    refine ⟨?_, fun i hi => ?_⟩
    · change (lam : WithTop ℝ) < M ⟨v, hv⟩
      rw [h22b_eq]
      exact hlt_cstar
    · have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, hi⟩) h22a_eq
      rw [commutatorMultitypeV_get] at hget
      have hMi : M i = commutatorEntry B i.val := by
        have hpref : (multitypePrefix v B.r1 0).get ⟨i.val, hi⟩ = M i :=
          Weight.prefixTuple_get_of_lt M ⟨i.val, hi⟩ i.isLt
        exact hpref.symm.trans hget.symm
      refine ⟨hMi, ?_⟩
      rw [hMi]
      by_cases hi0 : i.val = 0
      · rw [hi0, commutatorEntry_zero]
        exact WithTop.coe_lt_top (1 : ℝ)
      · by_cases hip : i.val ≤ p
        · rw [commutatorEntry_of_le_p B (by omega) hip]
          exact WithTop.coe_lt_top (2 : ℝ)
        · have heq := commutatorEntry_of_between B i (by omega) hi
          rw [heq]
          exact WithTop.coe_lt_top _
  -- Step 2: Lemma 2.15 yields a distinguished weight Λ' agreeing with M below v and satisfying lam < Λ'_{v+1}.
  have step2 :
      ∃ Λ' ∈ Distinguished B.r1 0,
        (∀ i < vIdx, Λ' i = M i) ∧ (lam : WithTop ℝ) < Λ' vIdx := by
    have hsmooth : SmoothNear B.r1 0 := ⟨U, B.isOpen_ambient, B.hz₀, B.r1_def.smooth⟩
    have hD_ne : (Distinguished B.r1 0).Nonempty := Distinguished.nonempty hsmooth B.r1_zero
    obtain ⟨M₀, hM₀_lub, _, _, hM₀_app⟩ := multitypeExists hD_ne
    have hM₀_eq : M = M₀ := multitype_eq_of_isLUB hM₀_lub
    have hlt' : (lam : WithTop ℝ) < M₀ vIdx := hM₀_eq ▸ step1.1
    have hprev : ∀ hv0 : 0 < vIdx.val, M₀ ⟨vIdx.val - 1, by omega⟩ < ⊤ := fun hv0 => by
      have hv1 : vIdx.val - 1 < v := by dsimp [vIdx] at hv0 ⊢; omega
      simpa [hM₀_eq] using (step1.2 ⟨vIdx.val - 1, by omega⟩ hv1).2
    simpa [hM₀_eq] using hM₀_app vIdx hprev lam hlt'
  rcases step2 with ⟨Λ', hΛ'D, hΛ'_pref, hΛ'_gt⟩
  -- Step 3: Short lists of length 2 in T_{≥ p+2} vanish at 0, so 3 ≤ Ls.length.
  have step3 : 3 ≤ Ls.length := by
    by_contra hlt3
    have hlen2 : Ls.length = 2 := by omega
    have hLs_eq : Ls = [Ls.get ⟨0, by omega⟩, Ls.get ⟨1, by omega⟩] := by
      cases Ls with
      | nil => simp at hlen2
      | cons a t =>
        cases t with
        | nil => simp at hlen2
        | cons b t2 =>
          cases t2 with
          | nil => rfl
          | cons c t3 => simp at hlen2
    rcases shortListsVanish B with ⟨U₁, _, h0U₁, _, hshort⟩
    have hmem : ∀ i : Fin Ls.length,
        (∃ k : Fin n, p + 1 ≤ k.val ∧ k.val < v ∧
            (Ls.get i = CVField.ofHol (B.L k) ∨ Ls.get i = CVField.ofBar (B.L k))) ∨
          (∃ (μ : ℕ) (g : GermConvention n U 0), p + 1 ≤ μ ∧ μ ≤ v ∧ μ < n ∧
            B.toBoundaryData.IsSectionT U p μ B.hn 0 g ∧
            (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field)) := by
      intro i
      rcases hletters i with ⟨h1, h2, g, hg, hlor⟩
      exact Or.inr ⟨(η i).val, g, h1, h2, Nat.lt_of_le_of_lt h2 hv, hg, hlor⟩
    have hzero := (hshort 0 h0U₁ B.r1_zero B.rank_eq).2
      (Ls.get ⟨0, by omega⟩) (Ls.get ⟨1, by omega⟩) (hmem ⟨0, by omega⟩) (hmem ⟨1, by omega⟩)
    rw [← hLs_eq] at hzero
    exact hne hzero
  -- Step 4: Λ' satisfies (W).
  have step4 : HypW p Λ' := by
    have hC_eq : commutatorMultitypeV B = Λ'.prefixTuple v := by
      apply WeightTuple.ext
      intro i
      have hin : i.val < n := Nat.lt_of_lt_of_le i.isLt B.hvn
      have hi_lt : (⟨i.val, hin⟩ : Fin n) < vIdx := Fin.lt_def.mpr i.isLt
      rw [commutatorMultitypeV_get, Weight.prefixTuple_get_of_lt Λ' i hin,
        hΛ'_pref ⟨i.val, hin⟩ hi_lt, (step1.2 ⟨i.val, hin⟩ i.isLt).1]
    refine HypW.of_commutatorMultitypeV_eq_prefix B hC_eq fun hp1 => ?_
    by_cases hpv_lt : p + 1 < v
    · have hlt_v : (⟨p + 1, hp1⟩ : Fin n) < vIdx := Fin.lt_def.mpr hpv_lt
      rw [hΛ'_pref ⟨p + 1, hp1⟩ hlt_v, (step1.2 ⟨p + 1, hp1⟩ hpv_lt).1]
      have heq := commutatorEntry_of_between B ⟨p + 1, hp1⟩ le_rfl hpv_lt
      change commutatorEntry B (p + 1) = ((B.c ⟨p + 1, hp1⟩ : ℝ) : WithTop ℝ) at heq
      rw [heq]
      exact WithTop.coe_le_coe.mpr ((cStarAttained B).2 hpv_lt)
    · have hv_eq : v = p + 1 := by have := B.hpv; omega
      let I : Finset (Fin Ls.length) := Finset.univ.filter (fun i => (η i).val = v)
      have hI_univ : I = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro i _
        have h1 := (hletters i).1
        have h2 := (hletters i).2.1
        omega
      have hsdiff : Finset.univ \ I = ∅ := by simp [hI_univ]
      have hcard : I.card = Ls.length := by simp [hI_univ]
      have hsum' := hsum
      change (∑ i ∈ Finset.univ \ I, 1 / B.c (η i)) + (I.card : ℝ) / lam ≤ 1 at hsum'
      rw [hsdiff, Finset.sum_empty, zero_add, hcard, div_le_one hlam] at hsum'
      have h3_lam : (3 : ℝ) ≤ lam := by
        have h3_len : (3 : ℝ) ≤ (Ls.length : ℝ) := by exact_mod_cast step3
        linarith
      have hidx_eq : (⟨p + 1, hp1⟩ : Fin n) = vIdx := Fin.ext hv_eq.symm
      rw [hidx_eq]
      exact le_of_lt (lt_of_le_of_lt (WithTop.coe_le_coe.mpr h3_lam) hΛ'_gt)
  -- Step 5: Pulling back B and Ls along the biholomorphism Ψ : W' → U₀ gives B' and Ls'.
  have step5 :
      ∃ (W' : Set (Cn n)) (B' : BoundarySystem n W' 0 p v)
        (Ls' : _root_.List (CVField n)) (η' : Fin Ls'.length → Fin n),
        cplx B'.r1 ∈ Aclass Λ'.recip 1 ∧
        commutatorMultitypeV B' = Λ'.prefixTuple v ∧
        Ls'.length = Ls.length ∧
        (∀ i : Fin Ls'.length,
          ∃ i₀ : Fin Ls.length, η' i = η i₀ ∧
            ∃ g' : GermConvention n W' 0,
              p + 1 ≤ (η' i).val ∧ (η' i).val ≤ v ∧
              B'.toBoundaryData.IsSectionT W' p (η' i).val B'.hn 0 g' ∧
              (Ls'.get i = CVField.ofHol g'.field ∨ Ls'.get i = CVField.ofBar g'.field)) ∧
        (∑ i : Fin Ls'.length, Λ'.recip (η' i)) = (∑ i : Fin Ls.length, Λ'.recip (η i)) ∧
        evalListD (cplx B'.r1) Ls' 0 ≠ 0 := by
    obtain ⟨V, V', Φ, Ψ, hbi, h0V, hΦ0, hr1_Ψ⟩ := hΛ'D
    have h0V' : (0 : Cn n) ∈ V' := hbi.zero_mem_target h0V hΦ0
    have hΨ0 : Ψ 0 = 0 := hbi.inv_zero_eq h0V hΦ0
    let g_fun : Fin Ls.length → GermConvention n U 0 :=
      fun i => Classical.choose (hletters i).2.2
    have hg_sec : ∀ i : Fin Ls.length,
        B.toBoundaryData.IsSectionT U p (η i).val B.hn 0 (g_fun i) :=
      fun i => (Classical.choose_spec (hletters i).2.2).1
    have hg_eq : ∀ i : Fin Ls.length,
        Ls.get i = CVField.ofHol (g_fun i).field ∨ Ls.get i = CVField.ofBar (g_fun i).field :=
      fun i => (Classical.choose_spec (hletters i).2.2).2
    let U_g : Set (Cn n) := ⋂ i : Fin Ls.length, (g_fun i).nhd
    have hUg_open : IsOpen U_g := isOpen_iInter_of_finite fun i => (g_fun i).isOpen_nhd
    have h0Ug : (0 : Cn n) ∈ U_g := Set.mem_iInter.mpr fun i => (g_fun i).mem_nhd
    let U₀ : Set (Cn n) := (U ∩ V) ∩ U_g
    have hU₀_open : IsOpen U₀ := (B.isOpen_ambient.inter hbi.isOpen_source).inter hUg_open
    have h0U₀ : (0 : Cn n) ∈ U₀ := ⟨⟨B.hz₀, h0V⟩, h0Ug⟩
    have hU₀_sub_U : U₀ ⊆ U := Set.inter_subset_left.trans Set.inter_subset_left
    have hU₀_sub_V : U₀ ⊆ V := Set.inter_subset_left.trans Set.inter_subset_right
    have hU₀_sub_g : ∀ i : Fin Ls.length, U₀ ⊆ (g_fun i).nhd :=
      fun i => Set.inter_subset_right.trans (Set.iInter_subset _ i)
    obtain ⟨B₀, hB₀_data⟩ := (BoundarySystem.trunc B B.hpv le_rfl).2 U₀ hU₀_open h0U₀ hU₀_sub_U
    have hBiΨ_full : IsBiholomorphOn Ψ V' V :=
      ⟨hbi.isOpen_target, hbi.isOpen_source, hbi.holo_inv, hbi.mapsTo_inv,
        Φ, hbi.holo_to, hbi.mapsTo_to, hbi.right_inv, hbi.left_inv⟩
    let W' : Set (Cn n) := V' ∩ Ψ ⁻¹' U₀
    have hBiΨ : IsBiholomorphOn Ψ W' U₀ :=
      isBiholomorphOn_restrict_target hBiΨ_full hU₀_open hU₀_sub_V
    have h0W' : (0 : Cn n) ∈ W' := ⟨h0V', by simpa [hΨ0] using h0U₀⟩
    obtain ⟨hEval_pb, _, B', hB'_data, hB'_cm, _⟩ :=
      BoundarySystem.pullback B₀ hBiΨ h0W' hΨ0
    let Ls' : _root_.List (CVField n) := Ls.map (CVField.pullback Ψ)
    have hlen_eq : Ls'.length = Ls.length := _root_.List.length_map _
    let η' : Fin Ls'.length → Fin n := fun i => η (i.cast hlen_eq)
    have hr1_eq : cplx B'.r1 = fun w => cplx B.r1 (Ψ w) := by
      funext w
      have hr_B' : B'.r = (B₀.toBoundaryData.pullback Ψ).r :=
        congrArg BoundaryData.r hB'_data
      have hr_B₀ : B₀.r = B.r := congrArg BoundaryData.r hB₀_data
      change Complex.ofReal (B'.r ⟨0, B'.hn⟩ w) = Complex.ofReal (B.r ⟨0, B.hn⟩ (Ψ w))
      have hidx : (⟨0, B'.hn⟩ : Fin n) = ⟨0, B.hn⟩ := Fin.ext rfl
      rw [hidx, hr_B', BoundaryData.pullback_r, hr_B₀]
    have hr1_B' : cplx B'.r1 ∈ Aclass Λ'.recip 1 := by rwa [hr1_eq]
    have hcm_B' : commutatorMultitypeV B' = Λ'.prefixTuple v := by
      apply WeightTuple.ext
      intro i
      have hin : i.val < n := Nat.lt_of_lt_of_le i.isLt B.hvn
      have hcm_i := congrArg (fun T => WeightTuple.get T ⟨i.val, hin⟩) hB'_cm
      simp only [commutatorMultitype_get] at hcm_i
      rw [commutatorMultitypeV_get, hcm_i, Weight.prefixTuple_get_of_lt Λ' i hin]
      have hc_eq : B₀.c = B.c := congrArg BoundaryData.c hB₀_data
      have hent_eq : commutatorEntry B₀ i.val = commutatorEntry B i.val := by
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · by_cases hip : i.val ≤ p
          · rw [commutatorEntry_of_le_p B₀ (by omega) hip,
              commutatorEntry_of_le_p B (by omega) hip]
          · have h1 := commutatorEntry_of_between B₀ ⟨i.val, hin⟩
              (show p + 1 ≤ (⟨i.val, hin⟩ : Fin n).val by dsimp; omega) i.isLt
            have h2 := commutatorEntry_of_between B ⟨i.val, hin⟩
              (show p + 1 ≤ (⟨i.val, hin⟩ : Fin n).val by dsimp; omega) i.isLt
            change commutatorEntry B₀ i.val = _ at h1
            change commutatorEntry B i.val = _ at h2
            rw [h1, h2, hc_eq]
      rw [hent_eq, ← (step1.2 ⟨i.val, hin⟩ i.isLt).1]
      exact (hΛ'_pref ⟨i.val, hin⟩ (Fin.lt_def.mpr i.isLt)).symm
    have hPure : IsPureFieldList U₀ Ls := by
      refine ⟨hlen, fun L hL => ?_⟩
      obtain ⟨i, rfl⟩ := _root_.List.mem_iff_get.mp hL
      have hsmooth_g : ContDiffOn ℝ ∞ (g_fun i).field U₀ :=
        (g_fun i).smooth_field.mono (hU₀_sub_g i)
      rcases hg_eq i with h | h <;> rw [h]
      · exact ⟨⟨hsmooth_g, contDiffOn_const⟩, CVField.isPure_ofHol _⟩
      · exact ⟨⟨contDiffOn_const, hsmooth_g⟩, CVField.isPure_ofBar _⟩
    have hEval_eq : evalListD (cplx B'.r1) Ls' 0 = evalListD (cplx B.r1) Ls 0 := by
      have hr0_eq : cplx B'.r1 = cplx (B₀.r1 ∘ Ψ) := by
        funext w
        have hr_B₀ : B₀.r = B.r := congrArg BoundaryData.r hB₀_data
        change cplx B'.r1 w = Complex.ofReal (B₀.r ⟨0, B₀.hn⟩ (Ψ w))
        rw [hr1_eq, hr_B₀]
        rfl
      have hB₀r1 : B₀.r1 = B.r1 := by
        funext z
        have hr_B₀ : B₀.r = B.r := congrArg BoundaryData.r hB₀_data
        change B₀.r ⟨0, B₀.hn⟩ z = B.r ⟨0, B.hn⟩ z
        rw [hr_B₀]
      rw [hr0_eq]
      have hpb := hEval_pb Ls hPure 0 h0W'
      simpa [Ls', hΨ0, hB₀r1] using hpb
    refine ⟨W', B', Ls', η', hr1_B', hcm_B', hlen_eq, fun i => ?_, ?_, ?_⟩
    · let i₀ : Fin Ls.length := i.cast hlen_eq
      let g' : GermConvention n W' 0 :=
        { nhd := W'
          field := VField.pullback Ψ (g_fun i₀).field
          isOpen_nhd := hBiΨ.isOpen_source
          mem_nhd := h0W'
          nhd_subset := Set.Subset.rfl
          smooth_field := VField.pullback_contDiffOn hBiΨ
            ((g_fun i₀).smooth_field.mono (hU₀_sub_g i₀)) }
      refine ⟨i₀, rfl, g', (hletters i₀).1, (hletters i₀).2.1, ?_, ?_⟩
      · have hsec_U₀ : B₀.toBoundaryData.SatisfiesTOn p (η i₀).val B₀.hn U₀ (g_fun i₀).field := by
          rw [hB₀_data]
          exact (hg_sec i₀).mono (hU₀_sub_g i₀)
        have hsec_pb := satisfiesTOn_pullback hBiΨ Set.Subset.rfl hBiΨ.mapsTo B₀.hn
          B₀.r1_def.smooth
          (fun k hk1 hkμ => B₀.rk_smooth k hk1 (lt_of_lt_of_le hkμ (hletters i₀).2.1))
          hsec_U₀
        change B'.toBoundaryData.SatisfiesTOn p (η' i).val B'.hn W' g'.field
        rw [hB'_data]
        exact hsec_pb
      · have hget_map : Ls'.get i = CVField.pullback Ψ (Ls.get i₀) := by
          simp [Ls', i₀]
        rw [hget_map]
        rcases hg_eq i₀ with h | h <;> rw [h]
        · left; exact CVField.pullback_ofHol Ψ (g_fun i₀).field
        · right; exact CVField.pullback_ofBar Ψ (g_fun i₀).field
    · exact Fintype.sum_equiv (Fin.castOrderIso hlen_eq).toEquiv _ _ fun _ => rfl
    · rw [hEval_eq]
      exact hne
  rcases step5 with ⟨W', B', Ls', η', hr1_B', hcm_B', hlen_eq, hletters', hsum_eq, hne'⟩
  -- Step 6: Proposition 3.6 yields HypWv Λ' B'.
  have step6 : HypWv Λ' B' := by
    have hrk_B' := (prop36 Λ' B' step4 hr1_B' hcm_B').1
    have hr1_0 : cplx (B'.r ⟨0, B'.hn⟩) ∈ Aclass Λ'.recip (Λ'.recip ⟨0, B'.hn⟩) := by
      rw [step4.recip_zero B'.hn]
      exact hr1_B'
    exact ⟨step4, hr1_0, hrk_B'⟩
  -- Step 7: Corollary 3.5 gives vanishing at 0 when s < 1.
  have step7 :
      (∑ i : Fin Ls'.length, Λ'.recip (η' i)) < 1 →
      evalListD (cplx B'.r1) Ls' 0 = 0 := by
    refine ((cor35 Λ' B' step6).1 Ls' η' (by omega) fun i => ?_).2
    rcases hletters' i with ⟨_, _, g', h1, h2, hsec, hlor⟩
    exact ⟨g', Or.inr ⟨h1, h2, hsec⟩, hlor⟩
  -- Step 8: Since I is nonempty and Λ'_{v+1} > lam, s < 1, contradicting hne'.
  have step8 : (∑ i : Fin Ls'.length, Λ'.recip (η' i)) < 1 := by
    rw [hsum_eq]
    let I : Finset (Fin Ls.length) := Finset.univ.filter (fun i => (η i).val = v)
    have hsplit : (∑ i : Fin Ls.length, Λ'.recip (η i)) =
        (∑ i ∈ Finset.univ \ I, Λ'.recip (η i)) + ∑ i ∈ I, Λ'.recip (η i) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ I)]
    have hsdiff_eq : (∑ i ∈ Finset.univ \ I, Λ'.recip (η i)) =
        ∑ i ∈ Finset.univ \ I, 1 / B.c (η i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnotI : (η i).val ≠ v := by
        intro hveq
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hveq⟩)
      have hlt_v : (η i).val < v := Nat.lt_of_le_of_ne (hletters i).2.1 hnotI
      have hη_lt : η i < vIdx := Fin.lt_def.mpr hlt_v
      have hval := (hΛ'_pref (η i) hη_lt).trans (step1.2 (η i) hlt_v).1
      have hcomm := commutatorEntry_of_between B (η i) (hletters i).1 hlt_v
      change commutatorEntry B (η i).val = ((B.c (η i) : ℝ) : WithTop ℝ) at hcomm
      rw [Weight.recip_apply, hval, hcomm, wtRecip_coe, one_div]
    have hv_recip_lt : Λ'.recip vIdx < 1 / lam := by
      rw [Weight.recip_apply]
      cases hval : Λ' vIdx with
      | top =>
        rw [wtRecip_top]
        exact div_pos one_pos hlam
      | coe r =>
        rw [hval] at hΛ'_gt
        have hr : lam < r := WithTop.coe_lt_coe.mp hΛ'_gt
        rw [wtRecip_coe, one_div]
        exact (inv_lt_inv₀ (by linarith) hlam).mpr hr
    have hI_eq : (∑ i ∈ I, Λ'.recip (η i)) = (I.card : ℝ) * Λ'.recip vIdx := by
      have hcongr : ∀ i ∈ I, Λ'.recip (η i) = Λ'.recip vIdx := by
        intro i hi
        have heq : (η i).val = v := (Finset.mem_filter.mp hi).2
        have hidx : η i = vIdx := Fin.ext heq
        rw [hidx]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hI_pos : (0 : ℝ) < (I.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hI
    have hI_lt : (∑ i ∈ I, Λ'.recip (η i)) < (I.card : ℝ) / lam := by
      rw [hI_eq, div_eq_mul_inv, ← one_div]
      exact mul_lt_mul_of_pos_left hv_recip_lt hI_pos
    have hsum' := hsum
    change (∑ i ∈ Finset.univ \ I, 1 / B.c (η i)) + (I.card : ℝ) / lam ≤ 1 at hsum'
    linarith
  exact hne' (step7 step8)

end Catlin.C84.W4
