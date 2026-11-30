import Mathlib
import Catlin.C84.W1a.Multitype
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.MultitypeLowEntries
import Catlin.C84.W1a.MultitypeExists
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.BoundarySystemPullback
import Catlin.C84.W1a.CStarAttained
import Catlin.C84.W1b.Prop36

set_option autoImplicit false

open Catlin

namespace Catlin.C84

private theorem cStar_eq_of_subset {n : ℕ} (D : BoundaryData n) {U U' : Set (Cn n)} {z : Cn n}
    (p μ : ℕ) (hU' : IsOpen U') (hz : z ∈ U') (hU'U : U' ⊆ U) :
    D.cStar U' p μ z = D.cStar U p μ z := by
  unfold BoundaryData.cStar
  congr 1
  by_cases hμ : 0 < n ∧ μ < n
  · simp only [BoundaryData.cStarENNReal, hμ, and_self, ↓reduceDIte]
    congr 1
    ext t
    constructor
    · rintro ⟨w, g, hord, hadm, hsec, hne, ht⟩
      exact ⟨w, g.monoAmbient hU'U, hord, hadm, hsec, hne, ht⟩
    · rintro ⟨w, g, hord, hadm, hsec, hne, ht⟩
      refine ⟨w, ⟨g.nhd ∩ U', g.field, g.isOpen_nhd.inter hU', ⟨g.mem_nhd, hz⟩,
        Set.inter_subset_right, g.smooth_field.mono Set.inter_subset_left⟩,
        hord, hadm, BoundaryData.SatisfiesTOn.mono hsec Set.inter_subset_left, hne, ht⟩
  · simp only [BoundaryData.cStarENNReal, hμ, ↓reduceDIte]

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

private theorem commutatorEntry_lt_top_of_lt {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p μ k : ℕ}
    (B : BoundarySystem n U z₀ p μ) (hk : k < μ) :
    commutatorEntry B k < ⊤ := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [commutatorEntry_zero]
    exact WithTop.coe_lt_top (1 : ℝ)
  · by_cases hkp : k ≤ p
    · rw [commutatorEntry_of_le_p B (by omega) hkp]
      exact WithTop.coe_lt_top (2 : ℝ)
    · have hkn : k < n := Nat.lt_of_lt_of_le hk B.hvn
      have heq := commutatorEntry_of_between B ⟨k, hkn⟩ (show p + 1 ≤ k by omega) hk
      change commutatorEntry B k = _ at heq
      rw [heq]
      exact WithTop.coe_lt_top _

private theorem commutatorMultitypeSucc_get_eq_cStar {n : ℕ} {U : Set (Cn n)} {p μ v : ℕ}
    (B : BoundarySystem n U 0 p μ) (hμ : μ < n) (hpv : p + 1 ≤ v) (hvμ : v ≤ μ) :
    (commutatorMultitypeSucc B).get ⟨v, Nat.lt_succ_of_le hvμ⟩ =
      B.toBoundaryData.cStar U p v 0 := by
  rcases Nat.eq_or_lt_of_le hvμ with rfl | hlt
  · rw [commutatorMultitypeSucc_last]
    simp [commutatorNextEntry, hμ]
  · rw [commutatorMultitypeSucc_get_of_lt B ⟨v, Nat.lt_succ_of_le hvμ⟩ hlt]
    have hvn : v < n := Nat.lt_trans hlt hμ
    have heq := commutatorEntry_of_between B ⟨v, hvn⟩ hpv hlt
    change commutatorEntry B v = ((B.c ⟨v, hvn⟩ : ℝ) : WithTop ℝ) at heq
    rw [heq]
    exact B.bs2_c ⟨v, hvn⟩ hpv hlt

/-- [c84:thm:3.7] The `(μ+1)`-th commutator multitype dominates the `(μ+1)`-th multitype prefix `ℳ^{μ+1}(0) ≤ 𝒞^{μ+1}(ℬ_μ)` lexicographically (Catlin 1984, Theorem 3.7). -/
theorem thm37 {n : ℕ} {U : Set (Cn n)} {p μ : ℕ}
    (B : BoundarySystem n U 0 p μ) (hμ : μ < n) :
    multitypePrefix (μ + 1) B.r1 0 ≤ commutatorMultitypeSucc B := by
  classical
  let M : Weight n := multitype B.r1 0
  let Mpref : WeightTuple (μ + 1) := multitypePrefix (μ + 1) B.r1 0
  let C : WeightTuple (μ + 1) := commutatorMultitypeSucc B
  -- Step 1: m_1 = c_1 = 1 and m_i = c_i = 2 for 2 ≤ i ≤ p + 1 (0-based 0 and 1 ≤ i ≤ p).
  have step1 :
      (M ⟨0, B.hn⟩ = 1 ∧ C.get ⟨0, Nat.zero_lt_succ μ⟩ = 1) ∧
      (∀ i : Fin n, 1 ≤ i.val → i.val ≤ p → M i = 2) ∧
      (∀ i : Fin (μ + 1), 1 ≤ i.val → i.val ≤ p → C.get i = 2) ∧
      (∀ hp : p + 2 ≤ n, (3 : WithTop ℝ) ≤ M ⟨p + 1, by omega⟩) := by
    have hlow := (multitypeLowEntries B.r1_def B.hz₀ B.r1_zero).2.2
    have hrank : leviRank B.r1 0 = p := B.rank_eq
    have hhpv := B.hpv
    refine ⟨⟨hlow.1 B.hn, ?_⟩, ?_, ?_, ?_⟩
    · have h0μ : (0 : ℕ) < μ := by omega
      rw [commutatorMultitypeSucc_get_of_lt B ⟨0, Nat.zero_lt_succ μ⟩ h0μ]
      exact commutatorEntry_zero B
    · intro i hi1 hip
      exact hlow.2.1 i hi1 (hrank.symm ▸ hip)
    · intro i hi1 hip
      have hiμ : i.val < μ := by omega
      rw [commutatorMultitypeSucc_get_of_lt B i hiμ]
      exact commutatorEntry_of_le_p B hi1 hip
    · intro hp
      have hp' : leviRank (B.r ⟨0, B.hn⟩) 0 + 2 ≤ n := by
        change leviRank B.r1 0 + 2 ≤ n
        omega
      have h3 : (3 : WithTop ℝ) ≤ M ⟨leviRank (B.r ⟨0, B.hn⟩) 0 + 1, by omega⟩ := hlow.2.2 hp'
      have hidx : (⟨leviRank (B.r ⟨0, B.hn⟩) 0 + 1, by omega⟩ : Fin n) = ⟨p + 1, by omega⟩ :=
        Fin.ext (show leviRank B.r1 0 + 1 = p + 1 by omega)
      rwa [hidx] at h3
  -- Step 2: Largest v ≤ μ + 1 with m_i = c_i for all i < v; p + 1 ≤ v ≤ μ + 1,
  -- equality when v = μ + 1, and for v ≤ μ we have m_{v+1} ≠ c_{v+1} and m_v = c_v < ⊤.
  have step2 :
      ∃ v : ℕ,
        p + 1 ≤ v ∧ v ≤ μ + 1 ∧
        (∀ i : Fin (μ + 1), i.val < v → Mpref.get i = C.get i) ∧
        (v = μ + 1 → Mpref = C) ∧
        (∀ hv : v ≤ μ,
          Mpref.get ⟨v, Nat.lt_succ_of_le hv⟩ ≠ C.get ⟨v, Nat.lt_succ_of_le hv⟩ ∧
          M ⟨v - 1, by omega⟩ = C.get ⟨v - 1, by omega⟩ ∧
          M ⟨v - 1, by omega⟩ < ⊤) := by
    let S : Finset ℕ :=
      (Finset.Iic (μ + 1)).filter fun k => ∀ i : Fin (μ + 1), i.val < k → Mpref.get i = C.get i
    have hp1_mem : p + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_Iic]
      refine ⟨Nat.le_succ_of_le B.hpv, fun i hi => ?_⟩
      have hin : i.val < n := Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt hμ)
      have hMget : Mpref.get i = M ⟨i.val, hin⟩ :=
        Weight.prefixTuple_get_of_lt M i hin
      rw [hMget]
      by_cases hi0 : i.val = 0
      · have hi_n : (⟨i.val, hin⟩ : Fin n) = ⟨0, B.hn⟩ := Fin.ext hi0
        have hi_c : i = ⟨0, Nat.zero_lt_succ μ⟩ := Fin.ext hi0
        rw [hi_n, hi_c, step1.1.1, step1.1.2]
      · have hi1 : 1 ≤ i.val := by omega
        have hip : i.val ≤ p := by omega
        rw [step1.2.1 ⟨i.val, hin⟩ hi1 hip, step1.2.2.1 i hi1 hip]
    let v : ℕ := S.max' ⟨p + 1, hp1_mem⟩
    have hv_mem : v ∈ S := S.max'_mem ⟨p + 1, hp1_mem⟩
    have hpv : p + 1 ≤ v := S.le_max' (p + 1) hp1_mem
    have hv_le : v ≤ μ + 1 := Finset.mem_Iic.mp (Finset.mem_filter.mp hv_mem).1
    have hv_eq : ∀ i : Fin (μ + 1), i.val < v → Mpref.get i = C.get i :=
      (Finset.mem_filter.mp hv_mem).2
    refine ⟨v, hpv, hv_le, hv_eq, fun hv_top => ?_, fun hv => ?_⟩
    · apply WeightTuple.ext
      intro i
      have hi_lt : i.val < v := by
        have := i.isLt
        omega
      exact hv_eq i hi_lt
    · refine ⟨?_, ?_, ?_⟩
      · intro heq_v
        have hv1_mem : v + 1 ∈ S := by
          rw [Finset.mem_filter, Finset.mem_Iic]
          refine ⟨Nat.succ_le_succ hv, fun i hi => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq_i
          · exact hv_eq i hlt
          · have hi_eq : i = ⟨v, Nat.lt_succ_of_le hv⟩ := Fin.ext heq_i
            rwa [hi_eq]
        have hle : v + 1 ≤ v := S.le_max' (v + 1) hv1_mem
        omega
      · have hvm1_lt : v - 1 < v := by omega
        have hvm1_succ : v - 1 < μ + 1 := by omega
        have hvm1_n : v - 1 < n := by omega
        have hMget : Mpref.get ⟨v - 1, hvm1_succ⟩ = M ⟨v - 1, hvm1_n⟩ :=
          Weight.prefixTuple_get_of_lt M ⟨v - 1, hvm1_succ⟩ hvm1_n
        rw [← hMget]
        exact hv_eq ⟨v - 1, hvm1_succ⟩ hvm1_lt
      · have hvm1_lt : v - 1 < v := by omega
        have hvm1_μ : v - 1 < μ := by omega
        have hvm1_succ : v - 1 < μ + 1 := by omega
        have hvm1_n : v - 1 < n := by omega
        have hMget : Mpref.get ⟨v - 1, hvm1_succ⟩ = M ⟨v - 1, hvm1_n⟩ :=
          Weight.prefixTuple_get_of_lt M ⟨v - 1, hvm1_succ⟩ hvm1_n
        rw [← hMget, hv_eq ⟨v - 1, hvm1_succ⟩ hvm1_lt]
        change (commutatorMultitypeSucc B).get ⟨v - 1, hvm1_succ⟩ < ⊤
        rw [commutatorMultitypeSucc_get_of_lt B ⟨v - 1, hvm1_succ⟩ hvm1_μ]
        exact commutatorEntry_lt_top_of_lt B hvm1_μ
  obtain ⟨v, hpv, hv_le_succ, hpref_eq, heq_top, hv_lt_props⟩ := step2
  by_cases hv_top : v = μ + 1
  · exact le_of_eq (heq_top hv_top)
  have hvμ : v ≤ μ := by omega
  have hvn : v < n := Nat.lt_of_le_of_lt hvμ hμ
  let vSucc : Fin (μ + 1) := ⟨v, Nat.lt_succ_of_le hvμ⟩
  let vFin : Fin n := ⟨v, hvn⟩
  -- Step 3: If m_{v+1} > c_{v+1}, then c_{v+1} is real and there is Λ ∈ Distinguished B.r1 0
  -- with Λ_i = m_i = c_i for i < v and Λ_{v+1} > c_{v+1}.
  have step3 :
      C.get vSucc < Mpref.get vSucc →
      ∃ Λ ∈ Distinguished B.r1 0,
        (∀ (i : Fin n) (hi : i.val < v),
          Λ i = M i ∧ M i = C.get ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_succ_of_le hvμ)⟩) ∧
        C.get vSucc < Λ vFin := by
    intro hlt_v
    have hsm : SmoothNear B.r1 0 :=
      ⟨U, B.r1_def.isOpen, B.hz₀, B.r1_def.smooth⟩
    have hD_ne : (Distinguished B.r1 0).Nonempty :=
      Distinguished.nonempty hsm B.r1_zero
    obtain ⟨M₀, hLUB, _, _, hApp⟩ := multitypeExists hD_ne
    have hM_eq : M = M₀ := multitype_eq_of_isLUB hLUB
    have hMget_v : Mpref.get vSucc = M vFin :=
      Weight.prefixTuple_get_of_lt M vSucc hvn
    have hprev_fin : ∀ hj : 0 < vFin.val, M₀ ⟨vFin.val - 1, by omega⟩ < ⊤ := by
      intro _
      rw [← hM_eq]
      exact (hv_lt_props hvμ).2.2
    have hT_ex : ∃ T : ℝ, (T : WithTop ℝ) = C.get vSucc := by
      cases hx : C.get vSucc with
      | top =>
        rw [hx] at hlt_v
        exact absurd hlt_v (not_lt_of_ge le_top)
      | coe T => exact ⟨T, rfl⟩
    obtain ⟨T, hT⟩ := hT_ex
    have hT_lt : (T : WithTop ℝ) < M₀ vFin := by
      rw [hT, ← hM_eq, ← hMget_v]
      exact hlt_v
    obtain ⟨Λ, hΛD, hΛ_eq, hΛ_gt⟩ := hApp vFin hprev_fin T hT_lt
    refine ⟨Λ, hΛD, fun i hi => ⟨?_, ?_⟩, ?_⟩
    · have hi_lt : i < vFin := Fin.lt_def.mpr hi
      rw [hΛ_eq i hi_lt, hM_eq]
    · let iSucc : Fin (μ + 1) := ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_succ_of_le hvμ)⟩
      have hMi : Mpref.get iSucc = M i :=
        Weight.prefixTuple_get_of_lt M iSucc i.isLt
      rw [← hMi]
      exact hpref_eq iSucc hi
    · rwa [← hT]
  -- Step 4: Any such Λ satisfies standing hypothesis (W) at rank p.
  have step4 :
      ∀ Λ : Weight n,
        (∀ (i : Fin n) (hi : i.val < v),
          Λ i = M i ∧ M i = C.get ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_succ_of_le hvμ)⟩) →
        C.get vSucc < Λ vFin →
        HypW p Λ := by
    intro Λ hΛ_pref hΛ_gt
    have hp_le_n : p + 1 ≤ n := le_trans B.hpv B.hvn
    refine HypW.of_three_le_first hp_le_n ?_ ?_ ?_
    · have h0v : (0 : ℕ) < v := Nat.zero_lt_of_lt hpv
      rw [(hΛ_pref ⟨0, Nat.zero_lt_of_lt hp_le_n⟩ h0v).1]
      exact step1.1.1
    · intro j hj1 hjp
      have hjv : j.val < v := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hjp) hpv
      rw [(hΛ_pref j hjv).1]
      exact step1.2.1 j hj1 hjp
    · intro hp_lt_n
      by_cases hp2v : p + 2 ≤ v
      · have hp1_lt_v : (⟨p + 1, hp_lt_n⟩ : Fin n).val < v := by
          change p + 1 < v
          omega
        rw [(hΛ_pref ⟨p + 1, hp_lt_n⟩ hp1_lt_v).1]
        exact step1.2.2.2 hp_lt_n
      · have hv_eq_p1 : v = p + 1 := by omega
        have hfin_eq : (⟨p + 1, hp_lt_n⟩ : Fin n) = vFin := Fin.ext hv_eq_p1.symm
        rw [hfin_eq]
        have h3_le_C : (3 : WithTop ℝ) ≤ C.get vSucc := by
          by_cases hv_eq_μ : v = μ
          · have hcstar_eq : C.get vSucc = B.toBoundaryData.cStar U p v 0 :=
              commutatorMultitypeSucc_get_eq_cStar B hμ hpv hvμ
            rw [hcstar_eq, hv_eq_μ]
            have hμ_eq : μ = p + 1 := hv_eq_μ.symm.trans hv_eq_p1
            rcases ((cStarAttained B).1 hμ).2.2.2 hμ_eq with htop | ⟨m, hm3, hm_eq⟩
            · rw [htop]
              exact le_top
            · rw [hm_eq]
              exact WithTop.coe_le_coe.mpr (by exact_mod_cast hm3)
          · have hv_lt_μ : v < μ := Nat.lt_of_le_of_ne hvμ hv_eq_μ
            have h_get : C.get vSucc = commutatorEntry B v :=
              commutatorMultitypeSucc_get_of_lt B vSucc hv_lt_μ
            have h_ent : commutatorEntry B v = ((B.c vFin : ℝ) : WithTop ℝ) :=
              commutatorEntry_of_between B vFin hpv hv_lt_μ
            rw [h_get, h_ent]
            have hp1_lt_μ : p + 1 < μ := hv_eq_p1 ▸ hv_lt_μ
            have h3_c : (3 : ℝ) ≤ B.c ⟨p + 1, Nat.lt_of_lt_of_le hp1_lt_μ B.hvn⟩ :=
              (cStarAttained B).2 hp1_lt_μ
            have hvFin_eq : vFin = ⟨p + 1, Nat.lt_of_lt_of_le hp1_lt_μ B.hvn⟩ :=
              Fin.ext hv_eq_p1
            rw [hvFin_eq]
            exact WithTop.coe_le_coe.mpr h3_c
        exact le_of_lt (lt_of_le_of_lt h3_le_C hΛ_gt)
  -- Step 5: Pulling back the prefix B_v along Ψ = Φ⁻¹ gives a boundary system B' about 0
  -- with cplx B'.r1 ∈ Aclass Λ.recip 1, C^v(B') = Λ^v, and c*_{v+1}(B'; 0) = c_{v+1}.
  have step5 :
      ∀ Λ ∈ Distinguished B.r1 0,
        (∀ (i : Fin n) (hi : i.val < v),
          Λ i = M i ∧ M i = C.get ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_succ_of_le hvμ)⟩) →
        ∃ (W' : Set (Cn n)) (B' : BoundarySystem n W' 0 p v),
          cplx B'.r1 ∈ Aclass Λ.recip 1 ∧
          commutatorMultitypeV B' = Λ.prefixTuple v ∧
          B'.toBoundaryData.cStar W' p v 0 = C.get vSucc := by
    intro Λ hΛD hΛ_pref
    obtain ⟨V, V', Φ, Ψ, hbi, h0V, hΦ0, hr1_Ψ⟩ := hΛD
    have h0V' : (0 : Cn n) ∈ V' := hbi.zero_mem_target h0V hΦ0
    have hΨ0 : Ψ 0 = 0 := hbi.inv_zero_eq h0V hΦ0
    let U₀ : Set (Cn n) := U ∩ V
    have hU₀_open : IsOpen U₀ := B.isOpen_ambient.inter hbi.isOpen_source
    have h0U₀ : (0 : Cn n) ∈ U₀ := ⟨B.hz₀, h0V⟩
    obtain ⟨Bv, hBv_data⟩ :=
      (BoundarySystem.trunc B hpv hvμ).2 U₀ hU₀_open h0U₀ Set.inter_subset_left
    have hBiΨ_full : IsBiholomorphOn Ψ V' V :=
      ⟨hbi.isOpen_target, hbi.isOpen_source, hbi.holo_inv, hbi.mapsTo_inv,
        Φ, hbi.holo_to, hbi.mapsTo_to, hbi.right_inv, hbi.left_inv⟩
    let W' : Set (Cn n) := V' ∩ Ψ ⁻¹' U₀
    have hBiΨ : IsBiholomorphOn Ψ W' U₀ :=
      isBiholomorphOn_restrict_target hBiΨ_full hU₀_open Set.inter_subset_right
    have h0W' : (0 : Cn n) ∈ W' := ⟨h0V', by simpa [U₀, hΨ0] using h0U₀⟩
    obtain ⟨B', hB'_data, hB'_cm, hB'_cstar⟩ :=
      (BoundarySystem.pullback Bv hBiΨ h0W' hΨ0).2.2
    refine ⟨W', B', ?_, ?_, ?_⟩
    · have hr1_eq : cplx B'.r1 = fun w => cplx B.r1 (Ψ w) := by
        funext w
        have hr_B' : B'.r = (Bv.toBoundaryData.pullback Ψ).r :=
          congrArg BoundaryData.r hB'_data
        have hr_Bv : Bv.r = B.r := congrArg BoundaryData.r hBv_data
        change Complex.ofReal (B'.r ⟨0, B'.hn⟩ w) = Complex.ofReal (B.r ⟨0, B.hn⟩ (Ψ w))
        have hidx : (⟨0, B'.hn⟩ : Fin n) = ⟨0, B.hn⟩ := Fin.ext rfl
        rw [hidx, hr_B', BoundaryData.pullback_r, hr_Bv]
      rwa [hr1_eq]
    · apply WeightTuple.ext
      intro i
      have hin : i.val < n := Nat.lt_trans i.isLt hvn
      have hiμ : i.val < μ := Nat.lt_of_lt_of_le i.isLt hvμ
      have hcm_i := congrArg (fun T => WeightTuple.get T ⟨i.val, hin⟩) hB'_cm
      simp only [commutatorMultitype_get] at hcm_i
      rw [commutatorMultitypeV_get, hcm_i, Weight.prefixTuple_get_of_lt Λ i hin]
      have hc_eq : Bv.c = B.c := congrArg BoundaryData.c hBv_data
      have hent_eq : commutatorEntry Bv i.val = commutatorEntry B i.val := by
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · by_cases hip : i.val ≤ p
          · rw [commutatorEntry_of_le_p Bv (by omega) hip,
              commutatorEntry_of_le_p B (by omega) hip]
          · have h1 := commutatorEntry_of_between Bv ⟨i.val, hin⟩ (show p + 1 ≤ i.val by omega) i.isLt
            have h2 := commutatorEntry_of_between B ⟨i.val, hin⟩ (show p + 1 ≤ i.val by omega) hiμ
            change commutatorEntry Bv i.val = _ at h1
            change commutatorEntry B i.val = _ at h2
            rw [h1, h2, hc_eq]
      rw [hent_eq]
      let iSucc : Fin (μ + 1) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ_of_le hvμ)⟩
      rw [← commutatorMultitypeSucc_get_of_lt B iSucc hiμ]
      have hΛi := hΛ_pref ⟨i.val, hin⟩ i.isLt
      exact (hΛi.1.trans hΛi.2).symm
    · rw [hB'_cstar hvn, hBv_data,
        cStar_eq_of_subset B.toBoundaryData p v hU₀_open h0U₀ Set.inter_subset_left,
        ← commutatorMultitypeSucc_get_eq_cStar B hμ hpv hvμ]
  -- Step 6: Proposition 3.6 yields c_{v+1} ≥ λ_{v+1} > c_{v+1}, a contradiction;
  -- hence m_{v+1} < c_{v+1} and M^{μ+1}(0) < C^{μ+1}(B_μ).
  have step6 : Mpref < C := by
    have hnot_gt : ¬ C.get vSucc < Mpref.get vSucc := by
      intro hgt
      obtain ⟨Λ, hΛD, hΛ_pref, hΛ_gt⟩ := step3 hgt
      have hW : HypW p Λ := step4 Λ hΛ_pref hΛ_gt
      obtain ⟨W', B', hr1_B', hcm_B', hcstar_B'⟩ := step5 Λ hΛD hΛ_pref
      have hle : Λ vFin ≤ B'.toBoundaryData.cStar W' p v 0 :=
        (prop36 Λ B' hW hr1_B' hcm_B').2 hvn
      rw [hcstar_B'] at hle
      exact not_lt_of_ge hle hΛ_gt
    have hle_v : Mpref.get vSucc ≤ C.get vSucc := not_lt.mp hnot_gt
    have hlt_v : Mpref.get vSucc < C.get vSucc :=
      lt_of_le_of_ne hle_v (hv_lt_props hvμ).1
    exact WeightTuple.lt_iff.mpr ⟨vSucc, fun j hj => hpref_eq j (Fin.lt_def.mp hj), hlt_v⟩
  exact le_of_lt step6

end Catlin.C84
