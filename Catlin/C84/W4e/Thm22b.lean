import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4a.Notation
import Catlin.C84.W1a.BoundarySystemPullback
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.MultitypeLowEntries
import Catlin.C84.W1a.MultitypeExists
import Catlin.C84.W1b.HypW
import Catlin.C84.W1b.Prop36
import Catlin.C84.W1b.Thm37
import Catlin.C84.W1c.PiCalculus
import Catlin.C84.W1c.Prop44
import Catlin.C84.W2a.HomListTransfer
import Catlin.C84.W2a.Prop53
import Catlin.C84.W4b.Adm
import Catlin.C84.W4b.Dominating
import Catlin.C84.W4b.NoTailFree
import Catlin.Cited.ChainHolomorphic

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem multitype_comp_add {n : ℕ} (r₁ : Cn n → ℝ) (z₀ : Cn n) :
    multitype (r₁ ∘ fun w => z₀ + w) 0 = multitype r₁ z₀ := by
  have hdist : Distinguished (r₁ ∘ fun w => z₀ + w) 0 = Distinguished r₁ z₀ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro W ⟨V, V', Φ, Ψ, hbi, h0V, hΦ0, hA⟩
      refine ⟨(fun z => z - z₀) ⁻¹' V, V', Φ ∘ (fun z => z - z₀), fun y => z₀ + Ψ y,
        ⟨hbi.isOpen_source.preimage (continuous_id.sub continuous_const), hbi.isOpen_target,
         hbi.holo_to.comp (differentiable_id.sub (differentiable_const z₀)).differentiableOn
           (fun _ hz => hz),
         ((differentiable_const z₀).add differentiable_id).differentiableOn.comp hbi.holo_inv
           (fun _ _ => Set.mem_univ _),
         fun _ hz => hbi.mapsTo_to hz,
         fun _ hw => by change (z₀ + Ψ _) - z₀ ∈ V; rw [add_sub_cancel_left]; exact hbi.mapsTo_inv hw,
         fun z hz => by change z₀ + Ψ (Φ (z - z₀)) = z; rw [hbi.left_inv _ hz, add_sub_cancel],
         fun w hw => by change Φ ((z₀ + Ψ w) - z₀) = w; rw [add_sub_cancel_left, hbi.right_inv w hw]⟩,
        by change z₀ - z₀ ∈ V; simpa using h0V, by change Φ (z₀ - z₀) = 0; simpa using hΦ0, hA⟩
    · rintro W ⟨V, V', Φ, Ψ, hbi, hz₀V, hΦ0, hA⟩
      refine ⟨(fun w => z₀ + w) ⁻¹' V, V', Φ ∘ (fun w => z₀ + w), fun y => Ψ y - z₀,
        ⟨hbi.isOpen_source.preimage (continuous_const.add continuous_id), hbi.isOpen_target,
         hbi.holo_to.comp ((differentiable_const z₀).add differentiable_id).differentiableOn
           (fun _ hz => hz),
         (differentiable_id.sub (differentiable_const z₀)).differentiableOn.comp hbi.holo_inv
           (fun _ _ => Set.mem_univ _),
         fun _ hw => hbi.mapsTo_to hw,
         fun _ hy => by change z₀ + (Ψ _ - z₀) ∈ V; rw [add_sub_cancel]; exact hbi.mapsTo_inv hy,
         fun w hw => by change Ψ (Φ (z₀ + w)) - z₀ = w; rw [hbi.left_inv _ hw, add_sub_cancel_left],
         fun y hy => by change Φ (z₀ + (Ψ y - z₀)) = y; rw [add_sub_cancel, hbi.right_inv y hy]⟩,
        by change z₀ + 0 ∈ V; simpa using hz₀V, by change Φ (z₀ + 0) = 0; simpa using hΦ0, ?_⟩
      convert hA using 1
      funext y
      simp
  simp only [multitype, hdist]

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

private theorem leviPscNear_mono {n : ℕ} {U V : Set (Cn n)} {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hV : IsOpen V) (hz₀ : z₀ ∈ V) (h : LeviPscNear U r₁ z₀) :
    LeviPscNear V r₁ z₀ := by
  rcases h with ⟨U', hU'open, hz₀U', _, hPsc⟩
  exact ⟨U' ∩ V, hU'open.inter hV, ⟨hz₀U', hz₀⟩, Set.inter_subset_right,
    hPsc.mono Set.inter_subset_left⟩

private theorem leviPscNear_pullback {n : ℕ} {V U : Set (Cn n)} {ψ : Cn n → Cn n}
    {w₀ z₀ : Cn n} {r₁ : Cn n → ℝ}
    (hBi : IsBiholomorphOn ψ V U) (hw₀ : w₀ ∈ V) (hψ0 : ψ w₀ = z₀)
    (hr₁ : ContDiffOn ℝ ∞ r₁ U) (hpsc : LeviPscNear U r₁ z₀) :
    LeviPscNear V (r₁ ∘ ψ) w₀ := by
  rcases hpsc with ⟨U₁, hU₁open, hz₀U₁, hU₁U, hPscU₁⟩
  let W₁ : Set (Cn n) := V ∩ ψ ⁻¹' U₁
  have hW₁open : IsOpen W₁ :=
    hBi.differentiableOn.continuousOn.isOpen_inter_preimage hBi.isOpen_source hU₁open
  have hw₀W₁ : w₀ ∈ W₁ := ⟨hw₀, by change ψ w₀ ∈ U₁; rwa [hψ0]⟩
  refine ⟨W₁, hW₁open, hw₀W₁, Set.inter_subset_left, fun w hw hrw ξ hξ => ?_⟩
  have hψ_at : DifferentiableAt ℂ ψ w :=
    hBi.differentiableOn.differentiableAt (hBi.isOpen_source.mem_nhds hw.1)
  have hr₁_c2 : ContDiffAt ℝ 2 (cplx r₁) (ψ w) :=
    (hr₁.cplx.of_le (by simp)).contDiffAt (hBi.isOpen_target.mem_nhds (hU₁U hw.2))
  have hr₁_diff : DifferentiableAt ℝ (cplx r₁) (ψ w) :=
    hr₁_c2.differentiableAt (by decide)
  have htan : dAt (cplx r₁) (ψ w) (fderiv ℂ ψ w ξ) = 0 := by
    rw [← dAt_comp_holomorphic hr₁_diff hψ_at ξ]
    exact hξ
  have hlev : LeviForm (r₁ ∘ ψ) w ξ ξ =
      LeviForm r₁ (ψ w) (fderiv ℂ ψ w ξ) (fderiv ℂ ψ w ξ) := by
    unfold LeviForm
    exact leviAt_comp_holomorphic hBi.isOpen_source hBi.differentiableOn hw.1 hr₁_c2 ξ ξ
  simp only [LeviForm] at hlev ⊢
  rw [hlev]
  exact hPscU₁ (ψ w) hw.2 hrw (fderiv ℂ ψ w ξ) htan

private theorem commutatorMultitypeV_eq_of_c_eq {n p μ : ℕ} {U₁ U₂ : Set (Cn n)}
    {z₁ z₂ : Cn n} {B₁ : BoundarySystem n U₁ z₁ p μ} {B₂ : BoundarySystem n U₂ z₂ p μ}
    (hc : B₁.c = B₂.c) :
    commutatorMultitypeV B₁ = commutatorMultitypeV B₂ := by
  apply WeightTuple.ext
  intro i
  simp only [commutatorMultitypeV_get, commutatorEntry]
  split_ifs with h0 hp hlt
  · rfl
  · rfl
  · exact congrArg (fun c : Fin n → ℝ => ((c ⟨i.val, _⟩ : ℝ) : WithTop ℝ)) hc
  · rfl

/-- [c84:aux:W4-core] Level statement `(2.2b)_μ` (`m_{μ+1}(z₀) = c*_{μ+1}(ℬ_μ; z₀)` for codimension `n - μ ≥ 1` under Levi pseudoconvexity near `z₀`) follows from `(6.1)_μ` and `(2.2a)_μ` when `p + 1 ≤ μ` (Catlin 1984, pp. 554–555). -/
theorem thm22b {p μ : ℕ} (hμ : p + 1 ≤ μ) (h61 : Level61 p μ) (h22a : Level22a p μ) :
    Level22b p μ := by
  intro n hμn U z₀ B hpsc
  have hμ_pos : 0 < μ := by omega
  -- Step 1: 𝒞^μ(ℬ_μ) = ℳ^μ(z₀) by (2.2a)_μ.
  have step1 : commutatorMultitypeV B = multitypePrefix μ B.r1 z₀ :=
    h22a U z₀ B hpsc
  -- Step 2: Translate z₀ to 0 and apply Theorem 3.7; with Step 1, m_{μ+1}(z₀) ≤ c*_{μ+1}(ℬ_μ; z₀).
  have step2 : multitype B.r1 z₀ ⟨μ, hμn⟩ ≤ B.toBoundaryData.cStar U p μ z₀ := by
    let Φ_tr : Cn n → Cn n := fun w => z₀ + w
    let Ψ_tr : Cn n → Cn n := fun z => z - z₀
    let U_tr : Set (Cn n) := Φ_tr ⁻¹' U
    have hU_tr : IsOpen U_tr := B.isOpen_ambient.preimage (continuous_const.add continuous_id)
    have h0_tr : (0 : Cn n) ∈ U_tr := by change z₀ + 0 ∈ U; simpa using B.hz₀
    have hBi_tr : IsBiholomorphOn Φ_tr U_tr U :=
      ⟨hU_tr, B.isOpen_ambient,
       ((differentiable_const z₀).add differentiable_id).differentiableOn, fun _ hw => hw,
       Ψ_tr, (differentiable_id.sub (differentiable_const z₀)).differentiableOn,
       fun z hz => by change z₀ + (z - z₀) ∈ U; rwa [add_sub_cancel],
       fun w _ => add_sub_cancel_left z₀ w, fun z _ => add_sub_cancel z₀ z⟩
    have hΦ0_tr : Φ_tr 0 = z₀ := add_zero z₀
    obtain ⟨-, -, B_tr, hBtr_data, hBtr_cm, hBtr_cStar⟩ :=
      BoundarySystem.pullback B hBi_tr h0_tr hΦ0_tr
    have h37 : multitypePrefix (μ + 1) B_tr.r1 0 ≤ commutatorMultitypeSucc B_tr :=
      thm37 B_tr hμn
    have hr1_tr : B_tr.r1 = B.r1 ∘ fun w => z₀ + w := by
      unfold BoundarySystem.r1
      rw [congrArg BoundaryData.r hBtr_data]
      rfl
    have hmt_tr : multitype B_tr.r1 0 = multitype B.r1 z₀ := by
      rw [hr1_tr]
      exact multitype_comp_add B.r1 z₀
    have hpref_eq : ∀ i : Fin (μ + 1), i.val < μ →
        (multitypePrefix (μ + 1) B_tr.r1 0).get i = (commutatorMultitypeSucc B_tr).get i := by
      intro i hi
      have hin : i.val < n := lt_trans hi hμn
      rw [multitypePrefix, Weight.prefixTuple_get_of_lt _ i hin, hmt_tr,
        commutatorMultitypeSucc_get_of_lt B_tr i hi]
      have hcm_i := congrArg (fun T => WeightTuple.get T ⟨i.val, hin⟩) hBtr_cm
      simp only [commutatorMultitype_get] at hcm_i
      have h1_i := congrArg (fun T => WeightTuple.get T ⟨i.val, hi⟩) step1
      rw [commutatorMultitypeV_get, multitypePrefix,
        Weight.prefixTuple_get_of_lt _ ⟨i.val, hi⟩ hin] at h1_i
      exact h1_i.symm.trans hcm_i.symm
    have hlast_le :
        (multitypePrefix (μ + 1) B_tr.r1 0).get ⟨μ, Nat.lt_succ_self μ⟩ ≤
        (commutatorMultitypeSucc B_tr).get ⟨μ, Nat.lt_succ_self μ⟩ := by
      rcases eq_or_lt_of_le h37 with heq | hlt
      · exact le_of_eq (congrArg (fun T => WeightTuple.get T ⟨μ, Nat.lt_succ_self μ⟩) heq)
      · obtain ⟨k, _, hlt_k⟩ := WeightTuple.lt_iff.mp hlt
        have hk_not_lt : ¬ k.val < μ := fun hk =>
          ne_of_lt hlt_k (hpref_eq k hk)
        have hk_lt : k.val < μ + 1 := k.isLt
        have hk_eq : k = ⟨μ, Nat.lt_succ_self μ⟩ :=
          Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hk_not_lt) hk_lt)
        exact le_of_lt (hk_eq ▸ hlt_k)
    rw [multitypePrefix, Weight.prefixTuple_get_of_lt _ ⟨μ, Nat.lt_succ_self μ⟩ hμn, hmt_tr,
      commutatorMultitypeSucc_last, commutatorNextEntry] at hlast_le
    simpa [hμn, hBtr_cStar hμn] using hlast_le
  -- Step 3: Suppose m < c for contradiction; then m < ∞, m ≥ 3, m ∈ adm(ℳ^μ), and Λ is finite and standard.
  by_contra hne
  have hm_lt_c : multitype B.r1 z₀ ⟨μ, hμn⟩ < B.toBoundaryData.cStar U p μ z₀ :=
    lt_of_le_of_ne step2 hne
  have hm_fin : multitype B.r1 z₀ ⟨μ, hμn⟩ < ⊤ := lt_of_lt_of_le hm_lt_c le_top
  let m : ℝ := (multitype B.r1 z₀).toRealTuple ⟨μ, hμn⟩
  have hm_adm : m ∈ adm (prefixWeight μ (multitype B.r1 z₀)) :=
    toRealTuple_mem_adm_prefixWeight (multitype B.r1 z₀) hμn (ne_of_lt hm_fin)
  let Λ : Weight n := extendWeight n (prefixWeight μ (multitype B.r1 z₀)) hm_adm
  have step3 :
      (m : WithTop ℝ) = multitype B.r1 z₀ ⟨μ, hμn⟩ ∧
      (m : WithTop ℝ) < B.toBoundaryData.cStar U p μ z₀ ∧
      (3 : ℝ) ≤ m ∧
      Λ.IsFinite ∧
      Λ.InGammaNV (μ + 1) ∧
      IsStandardWeight p Λ ∧
      Λ.prefixTuple μ = commutatorMultitypeV B := by
    have hm_coe : (m : WithTop ℝ) = multitype B.r1 z₀ ⟨μ, hμn⟩ :=
      (multitype B.r1 z₀).coe_toRealTuple_of_ne_top (ne_of_lt hm_fin)
    have hlow := (multitypeLowEntries B.r1_def B.hz₀ B.r1_zero).2.2
    have hrank : leviRank B.r1 z₀ = p := B.rank_eq
    have hp2 : leviRank B.r1 z₀ + 2 ≤ n := by rw [hrank]; omega
    have h3_p1 : (3 : WithTop ℝ) ≤ multitype B.r1 z₀ ⟨p + 1, by omega⟩ := by
      have hidx : (⟨leviRank B.r1 z₀ + 1, hp2⟩ : Fin n) = ⟨p + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h3 := hlow.2.2 hp2
      change (3 : WithTop ℝ) ≤ multitype B.r1 z₀ ⟨leviRank B.r1 z₀ + 1, hp2⟩ at h3
      rwa [hidx] at h3
    have h3_top : ((3 : ℝ) : WithTop ℝ) ≤ (m : WithTop ℝ) := by
      rw [hm_coe]
      exact le_trans h3_p1 ((multitype B.r1 z₀).mono (Fin.mk_le_mk.mpr hμ))
    have hm3 : (3 : ℝ) ≤ m := WithTop.coe_le_coe.mp h3_top
    have hΛ_fin : Λ.IsFinite := extendWeight_isFinite _ hm_adm
    have hΛ_gamma : Λ.InGammaNV (μ + 1) := extendWeight_inGammaNV _ hm_adm
    have hΛ_std : IsStandardWeight p Λ := by
      refine ⟨hΛ_fin, ⟨fun hn => ?_, fun j hj1 hjp => ?_⟩, fun j hj => ?_⟩
      · rw [extendWeight_apply_of_lt _ hm_adm ⟨0, hn⟩ hμ_pos,
          prefixWeight_apply_of_lt _ ⟨0, hμ_pos⟩ hn]
        exact hlow.1 hn
      · have hjμ : j.val < μ := by omega
        rw [extendWeight_apply_of_lt _ hm_adm j hjμ,
          prefixWeight_apply_of_lt _ ⟨j.val, hjμ⟩ j.isLt]
        exact hlow.2.1 j hj1 (hrank.symm ▸ hjp)
      · by_cases hjμ : j.val < μ
        · rw [extendWeight_apply_of_lt _ hm_adm j hjμ,
            prefixWeight_apply_of_lt _ ⟨j.val, hjμ⟩ j.isLt]
          exact le_trans h3_p1 ((multitype B.r1 z₀).mono (Fin.mk_le_mk.mpr hj))
        · rw [extendWeight_apply_of_ge _ hm_adm j (not_lt.mp hjμ)]
          exact h3_top
    have hΛ_pref : Λ.prefixTuple μ = commutatorMultitypeV B := by
      rw [step1]
      apply WeightTuple.ext
      intro i
      have hin : i.val < n := lt_trans i.isLt hμn
      rw [Weight.prefixTuple_get_of_lt Λ i hin, multitypePrefix,
        Weight.prefixTuple_get_of_lt _ i hin,
        extendWeight_apply_of_lt _ hm_adm ⟨i.val, hin⟩ i.isLt,
        prefixWeight_apply_of_lt _ i hin]
    exact ⟨hm_coe, hm_coe ▸ hm_lt_c, hm3, hΛ_fin, hΛ_gamma, hΛ_std, hΛ_pref⟩
  -- Step 4: Dominating coordinates (χ, ψ) and pulled-back system B' ∈ 𝒜_{p, n-μ}(Λ) about 0.
  have step4 :
      ∃ (V V' : Set (Cn n)) (χ ψ : Cn n → Cn n),
        IsBiholomorphismOn V V' χ ψ ∧ z₀ ∈ V ∧ χ z₀ = 0 ∧
        (fun w => cplx B.r1 (ψ w)) ∈ Aclass Λ.recip 1 ∧
        ∃ (V'₀ : Set (Cn n)) (B' : BoundarySystem n V'₀ 0 p μ),
          IsOpen V'₀ ∧ (0 : Cn n) ∈ V'₀ ∧
          B'.toBoundaryData = B.toBoundaryData.pullback ψ ∧
          B' ∈ AclassSystem V'₀ p μ Λ ∧
          commutatorMultitypeV B' = Λ.prefixTuple μ ∧
          B'.toBoundaryData.cStar V'₀ p μ 0 = B.toBoundaryData.cStar U p μ z₀ ∧
          LeviPscNear V'₀ B'.r1 0 := by
    have hmv : multitype B.r1 z₀ ⟨μ - 1, by omega⟩ < ⊤ :=
      lt_of_le_of_lt ((multitype B.r1 z₀).mono (Fin.mk_le_mk.mpr (by omega))) hm_fin
    obtain ⟨-, V, V', χ, ψ, hbi, hz₀V, hχ0, hr₁_A⟩ :=
      dominating hμ_pos hμn B.r1_def B.hz₀ B.r1_zero hmv hm_adm (le_of_eq step3.1)
    let U₀ : Set (Cn n) := U ∩ V
    have hU₀ : IsOpen U₀ := B.r1_def.isOpen.inter hbi.isOpen_source
    have hz₀U₀ : z₀ ∈ U₀ := ⟨B.hz₀, hz₀V⟩
    obtain ⟨B₀, hB₀_data⟩ := (BoundarySystem.trunc B hμ le_rfl).2 U₀ hU₀ hz₀U₀ Set.inter_subset_left
    let V'₀ : Set (Cn n) := V' ∩ ψ ⁻¹' U₀
    have hV'₀ : IsOpen V'₀ :=
      hbi.holo_inv.continuousOn.isOpen_inter_preimage hbi.isOpen_target hU₀
    have hψ0 : ψ 0 = z₀ := hbi.inv_zero_eq hz₀V hχ0
    have h0V'₀ : (0 : Cn n) ∈ V'₀ :=
      ⟨hbi.zero_mem_target hz₀V hχ0, by change ψ 0 ∈ U₀; rwa [hψ0]⟩
    have hBi_ψ : IsBiholomorphOn ψ V'₀ U₀ :=
      ⟨hV'₀, hU₀, hbi.holo_inv.mono Set.inter_subset_left, fun _ hw => hw.2,
       χ, hbi.holo_to.mono Set.inter_subset_right,
       fun z hz => ⟨hbi.mapsTo_to hz.2, by change ψ (χ z) ∈ U₀; rw [hbi.left_inv z hz.2]; exact hz⟩,
       fun w hw => hbi.right_inv w hw.1, fun z hz => hbi.left_inv z hz.2⟩
    obtain ⟨-, -, B', hB'_data_raw, hB'_cm, hB'_cStar_raw⟩ :=
      BoundarySystem.pullback B₀ hBi_ψ h0V'₀ hψ0
    have hB'_data : B'.toBoundaryData = B.toBoundaryData.pullback ψ := by
      rw [hB'_data_raw, hB₀_data]
    have hB'_C : commutatorMultitypeV B' = Λ.prefixTuple μ := by
      have hc : B'.c = B.c := by
        rw [congrArg BoundaryData.c hB'_data]
        rfl
      exact (commutatorMultitypeV_eq_of_c_eq hc).trans step3.2.2.2.2.2.2.symm
    have hW : HypW p Λ :=
      HypW.of_hasBaseWeights (by omega) step3.2.2.2.2.2.1.hasBaseWeights
        (fun j hj => step3.2.2.2.2.2.1.three_le hj)
    have hr1_B' : cplx B'.r1 ∈ Aclass Λ.recip 1 := by
      have hr1_eq : cplx B'.r1 = fun w => cplx B.r1 (ψ w) := by
        unfold BoundarySystem.r1
        rw [congrArg BoundaryData.r hB'_data]
        rfl
      rw [hr1_eq]
      exact hr₁_A
    have hrk_B' := (prop36 Λ B' hW hr1_B' hB'_C).1
    have hB'_A : B' ∈ AclassSystem V'₀ p μ Λ := by
      refine ⟨step3.2.2.2.2.2.1.hasBaseWeights, ?_, hrk_B'⟩
      change cplx B'.r1 ∈ Aclass Λ.recip (Λ.recip ⟨0, B'.hn⟩)
      rw [hW.recip_zero B'.hn]
      exact hr1_B'
    have hB'_cStar : B'.toBoundaryData.cStar V'₀ p μ 0 = B.toBoundaryData.cStar U p μ z₀ := by
      rw [hB'_cStar_raw hμn, hB₀_data,
        cStar_eq_of_subset B.toBoundaryData p μ hU₀ hz₀U₀ Set.inter_subset_left]
    have hB'_psc : LeviPscNear V'₀ B'.r1 0 := by
      have hr1_eq : B'.r1 = B.r1 ∘ ψ := by
        unfold BoundarySystem.r1
        rw [congrArg BoundaryData.r hB'_data]
        rfl
      rw [hr1_eq]
      exact leviPscNear_pullback hBi_ψ h0V'₀ hψ0 (B.r1_def.smooth.mono Set.inter_subset_left)
        (leviPscNear_mono hU₀ hz₀U₀ hpsc)
    exact ⟨V, V', χ, ψ, hbi, hz₀V, hχ0, hr₁_A, V'₀, B', hV'₀, h0V'₀,
      hB'_data, hB'_A, hB'_C, hB'_cStar, hB'_psc⟩
  rcases step4 with ⟨V, V', χ, ψ, hbi, hz₀V, hχ0, hr₁_A, V'₀, B', hV'₀, h0V'₀,
    hB'_data, hB'_A, hB'_C, hB'_cStar, hB'_psc⟩
  -- Step 5: Truncation Btilde ∈ ℋ_{p, n-μ}(Λ) with plurisubharmonic r̃_1 and vanishing lists.
  have step5 :
      ∃ Btilde : BoundarySystem n Set.univ 0 p μ,
        Btilde ∈ HomogeneousSystem p μ Λ ∧
        commutatorMultitypeV Btilde = Λ.prefixTuple μ ∧
        IsPshOn Set.univ Btilde.r1 ∧
        cplx Btilde.r1 = piFn Λ.recip 1 (fun w => cplx B.r1 (ψ w)) ∧
        AllHomogAdmissibleListsVanish p μ Λ Btilde.toBoundaryData := by
    have hΛ_fin := step3.2.2.2.1
    have hΛ_gamma := step3.2.2.2.2.1
    have hΛ_std := step3.2.2.2.2.2.1
    obtain ⟨Btilde, hBt_data, hBt_hom, hBt_C, -, hBt_vanish, hBt_psc⟩ :=
      prop44 B' Λ hΛ_fin (fun _ => hΛ_gamma)
        (hΛ_std.hasBaseWeights.1 B'.hn)
        hΛ_std.hasBaseWeights.2
        (fun i hi => hΛ_std.three_le hi)
        hB'_A hB'_C
    have hBt_psh : IsPshOn Set.univ Btilde.r1 := (hBt_psc hB'_psc).1
    have hBt_r1_pi : cplx Btilde.r1 = piFn Λ.recip 1 (fun w => cplx B.r1 (ψ w)) := by
      have hcalc := (Catlin.C84.pi.calculus hΛ_fin).1.2.2.1 1 hr₁_A.1
      have hr1_re : cplx (fun z => ((fun w => cplx B.r1 (ψ w)) z).re) =
          fun w => cplx B.r1 (ψ w) := by
        funext w
        simp [cplx]
      rw [hr1_re] at hcalc
      have hr1_Bt : Btilde.r1 = fun z => (piFn Λ.recip 1 (fun w => cplx B.r1 (ψ w)) z).re := by
        funext z
        change Btilde.toBoundaryData.r ⟨0, Btilde.hn⟩ z = _
        rw [hBt_data]
        change (Poly.toFn (pi Λ.recip (Λ.recip ⟨0, B'.hn⟩) (cplx (B'.r ⟨0, B'.hn⟩))) z).re = _
        have hr1_eq' : cplx (B'.r ⟨0, B'.hn⟩) = fun w => cplx B.r1 (ψ w) := by
          rw [congrArg BoundaryData.r hB'_data]
          rfl
        have hrec0 : Λ.recip ⟨0, B'.hn⟩ = 1 := by
          rw [Weight.recip_apply, hΛ_std.hasBaseWeights.1 B'.hn, wtRecip_one]
        rw [hr1_eq', hrec0]
        rfl
      rw [hr1_Bt]
      exact hcalc.2.1.symm
    have hBt_all : AllHomogAdmissibleListsVanish p μ Λ Btilde.toBoundaryData := by
      intro hv w X hord hadm hX hT
      have hlt_cStar : Λ ⟨μ, hv⟩ < B'.toBoundaryData.cStar V'₀ p μ 0 := by
        rw [hB'_cStar, extendWeight_apply_of_ge _ hm_adm ⟨μ, hv⟩ le_rfl]
        exact step3.2.1
      have hadm' : w.IsAdmissible p ⟨μ, hv⟩ Btilde.c :=
        (isAdmissible_c_iff_toRealTuple hv hΛ_fin hBt_C w).mpr hadm
      exact hBt_vanish hv hlt_cStar w X hord hadm' hX isOpen_univ (Set.mem_univ 0) hT
    exact ⟨Btilde, hBt_hom, hBt_C, hBt_psh, hBt_r1_pi, hBt_all⟩
  rcases step5 with ⟨Btilde, hBt_hom, hBt_C, hBt_psh, hBt_r1_pi, hBt_vanish⟩
  -- Step 6: Normalization Φ ∈ 𝒦(Λ) yielding B_norm ∈ NormalizedSystem p μ Λ.
  have step6 :
      ∃ (Φ : Cn n → Cn n) (B_norm : BoundarySystem n Set.univ 0 p μ),
        Φ ∈ Λ.kmaps ∧
        B_norm ∈ NormalizedSystem p μ Λ ∧
        B_norm.toBoundaryData = Btilde.toBoundaryData.pullback Φ ∧
        commutatorMultitypeV B_norm = Λ.prefixTuple μ := by
    obtain ⟨Φ, hΦ_K, B_norm, hBnorm_sys, hBnorm_data⟩ :=
      prop53 step3.2.2.2.2.2.1 hBt_hom hBt_psh
    have hBnorm_C : commutatorMultitypeV B_norm = Λ.prefixTuple μ := by
      have hc : B_norm.c = Btilde.c := by
        rw [congrArg BoundaryData.c hBnorm_data]
        rfl
      exact (commutatorMultitypeV_eq_of_c_eq hc).trans hBt_C
    exact ⟨Φ, B_norm, hΦ_K, hBnorm_sys, hBnorm_data, hBnorm_C⟩
  rcases step6 with ⟨Φ, B_norm, hΦ_K, hBnorm_sys, hBnorm_data, hBnorm_C⟩
  -- Step 7: All homogeneous ordered (μ+1)-admissible lists of B_norm vanish at 0.
  have step7 : AllHomogAdmissibleListsVanish p μ Λ B_norm.toBoundaryData := by
    have hTrans := W2.homListTransfer hμn step3.2.2.2.1 step3.2.2.2.2.1 hBt_hom hΦ_K
    have hVanishBt :
        ∀ (w : Word n) (X : VField n),
          w.IsOrdered →
          w.IsAdmissible p ⟨μ, hμn⟩ Btilde.c →
          IsHomogStepField Λ.recip ⟨μ, hμn⟩ X →
          Btilde.toBoundaryData.SatisfiesTOn p μ (Nat.zero_lt_of_lt hμn) Set.univ X →
          evalListD (cplx (Btilde.toBoundaryData.r ⟨0, Nat.zero_lt_of_lt hμn⟩))
            (Word.realizeWith Btilde.toBoundaryData.L ⟨μ, hμn⟩ X w) 0 = 0 := by
      intro w X hord hadm hX hT
      have hadm' : w.IsAdmissible p ⟨μ, hμn⟩ Λ.toRealTuple :=
        (isAdmissible_c_iff_toRealTuple hμn step3.2.2.2.1 hBt_C w).mp hadm
      exact hBt_vanish hμn w X hord hadm' hX hT
    have hVanishNorm := hTrans hVanishBt
    rw [← hBnorm_data] at hVanishNorm
    intro hv w X hord hadm hX hT
    have hadm' : w.IsAdmissible p ⟨μ, hμn⟩ B_norm.c :=
      (isAdmissible_c_iff_toRealTuple hμn step3.2.2.2.1 hBnorm_C w).mpr hadm
    exact hVanishNorm w X hord hadm' hX hT
  -- Step 8: By (6.1)_μ, B_norm.r1 is tail-free, so π_1(r_1 ∘ ψ) ∘ Φ is tail-free.
  have step8 : IsTailFree μ (piFn Λ.recip 1 (fun w => cplx B.r1 (ψ w)) ∘ Φ) := by
    have h61_hyp : Thm61Hyp p μ Λ B_norm :=
      ⟨hμn, step3.2.2.2.2.1, step3.2.2.2.2.2.1, hBnorm_sys.2.1, hBnorm_sys.2.2.2,
       hBnorm_sys.2.2.1, hBnorm_C, step7⟩
    have htf : IsTailFree μ B_norm.r1 := (h61 Λ B_norm h61_hyp).r1 B_norm.hn
    have htf_cplx : IsTailFree μ (cplx B_norm.r1) := isTailFree_cplx_iff.mpr htf
    have hr1_eq : cplx B_norm.r1 = piFn Λ.recip 1 (fun w => cplx B.r1 (ψ w)) ∘ Φ := by
      have hr1_pb : cplx B_norm.r1 = cplx Btilde.r1 ∘ Φ := by
        unfold BoundarySystem.r1
        rw [congrArg BoundaryData.r hBnorm_data]
        rfl
      rw [hr1_pb, hBt_r1_pi]
    rwa [← hr1_eq]
  -- Step 9: Contradiction with noTailFree.
  have step9 : False :=
    noTailFree hμ_pos hμn B.r1_def B.hz₀ B.r1_zero hm_fin hbi hz₀V hχ0 hr₁_A ⟨Φ, hΦ_K, step8⟩
  exact step9.elim

end Catlin.C84.W4
