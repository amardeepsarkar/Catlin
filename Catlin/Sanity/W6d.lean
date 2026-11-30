import Catlin.C87.W6d.Thm37Setting

/-!
# Catlin.Sanity.W6d

Non-vacuity and worked computation sanity suite for `W6d` (`c87:conv:W6-thm37`,
`Catlin.C87.W6.thm37Setting` in `Catlin/C87/W6d/Thm37Setting.lean`), proved with `0` unproved
assumptions and `0` `sorry`:

1. Exact evaluation of the ideal `1`-type `idealType (maxIdeal 1) 1 = 1` on `ℂ¹` with attaining
   coordinate germ `z₀Germ(z) = z_0 ∈ maxIdeal 1`.
2. Explicit instantiation `sanitySetting1 : thm37Setting 1 1 (maxIdeal 1)` (`d = 1`, `V^1 = ⊤`)
   together with its `ofBranchAttainment` counterpart.
3. Explicit Proposition 3.1 chart `sanityChart1 : Prop31Chart 1 1 ⊤` (`γ_0(ζ, a) = ζ e_0`),
   verification of `ord_γ_eq` (`= 1`) and `chartBranchMin` (`= 1`), and proof that
   `sanitySetting1.E 1 = Set.univ` (`IsGenericSet (sanitySetting1.E 1)`).
4. Verification of Theorem 3.7's colength bound
   `idealMult (sliceIdealGr (maxIdeal 1) S) ≤ ∏ i ∈ Finset.Icc 1 1, idealType (maxIdeal 1) i`
   (`1 ≤ 1`) for every `S ∈ sanitySetting1.E 1`.
5. Two-dimensional cut-out and tangent-cone transversality check (`n = 2`, `Vc 1 = {z_0 = 0}`,
   `(ℂ ∙ e_0) ∩ C_0(Vc 1) = {0}`), exercising Clause (ii) of `E_k` when `k < d`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6

namespace Catlin.Sanity.W6d

/-! ## 1. Exact evaluation `idealType (maxIdeal 1) 1 = 1` -/

/-- Coordinate holomorphic germ `z ↦ z_0` at `0 ∈ ℂ¹`. -/
noncomputable def z₀Germ : HoloGerm 1 :=
  HoloGerm.ofLinear (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).toLinearMap

theorem z₀Germ_mem_maxIdeal : z₀Germ ∈ maxIdeal 1 := by
  rw [mem_maxIdeal_iff]
  rfl

private theorem repFn_eventuallyEq_ofLinear {n : ℕ} (ℓ : Cn n →ₗ[ℂ] ℂ) :
    (HoloGerm.ofLinear ℓ).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ℓ z :=
  HoloGerm.repFn_eventuallyEq_ofHoloOn (fun z => ℓ z) isOpen_univ (Set.mem_univ 0)
    ℓ.toContinuousLinearMap.differentiable.differentiableOn

theorem z₀Germ_repFn_ev : z₀Germ.repFn =ᶠ[𝓝 (0 : Cn 1)] fun z : Cn 1 => z 0 :=
  repFn_eventuallyEq_ofLinear _

private theorem eq_top_of_gr11 (S : Gr 1 1) : S = Gr.top 1 :=
  Subsingleton.elim S (Gr.top 1)

private theorem span_e0_eq_top :
    Submodule.span ℂ ({Cn.e (0 : Fin 1)} : Set (Cn 1)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : z = (z 0) • Cn.e (0 : Fin 1) := by
    apply Cn.ext
    intro i
    fin_cases i
    simp [Cn.e]
  rw [hz]
  exact Submodule.smul_mem _ (z 0) (Submodule.subset_span (Set.mem_singleton _))

private theorem coe_top_submodule_eq_univ {n : ℕ} :
    ((⊤ : Submodule ℂ (Cn n)) : Set (Cn n)) = Set.univ :=
  Set.eq_univ_of_forall fun _ => trivial

private theorem e0_ne_zero : (Cn.e (0 : Fin 1) : Cn 1) ≠ 0 := by
  intro h
  have := congrArg (fun v : Cn 1 => v 0) h
  simp [Cn.e] at this

private theorem ord_smul_e0 {ψ : ℂ → ℂ} {γ : ℂ → Cn 1}
    (heq : ∀ᶠ ζ in 𝓝 (0 : ℂ), γ ζ = ψ ζ • Cn.e (0 : Fin 1)) :
    ord γ = ord ψ := by
  rw [ord_congr_cn heq, ord_cn_eq]
  have hcoord : (fun t : ℂ => (ψ t • Cn.e (0 : Fin 1)) (0 : Fin 1)) = ψ := by
    funext t; simp [Cn.e]
  apply le_antisymm
  · exact le_trans (iInf_le _ (0 : Fin 1)) (by rw [hcoord]; rfl)
  · refine le_iInf fun i => ?_
    fin_cases i
    change ord ψ ≤ ordScalar (fun t : ℂ => (ψ t • Cn.e (0 : Fin 1)) (0 : Fin 1))
    rw [hcoord]
    rfl

/-- Along any branch parametrization `γ` of `(ℂ¹, 0)`, the coordinate function `z ↦ z_0` has
contact ratio `1`. -/
theorem branchContactRatio_proj0_eq_one {γ : ℂ → Cn 1}
    (hγ : IsBranchParam (⊤ : SetGerm0 1) γ) :
    branchContactRatio (fun z : Cn 1 => z 0) γ = 1 := by
  have htop_span : (⊤ : SetGerm0 1) =
      SetGerm.ofSet (Submodule.span ℂ ({Cn.e (0 : Fin 1)} : Set (Cn 1)) : Set (Cn 1)) := by
    rw [span_e0_eq_top, coe_top_submodule_eq_univ]
    rfl
  have hγ' : IsBranchParam
      (SetGerm.ofSet (Submodule.span ℂ ({Cn.e (0 : Fin 1)} : Set (Cn 1)) : Set (Cn 1))) γ := by
    rwa [← htop_span]
  obtain ⟨_, ψ, _, _, _, _, heq_nhd⟩ :=
    isBranchParam_span_singleton_factor e0_ne_zero hγ'
  have hord_γ : ord γ = ord ψ := ord_smul_e0 heq_nhd
  have hcomp_ev : ((fun z : Cn 1 => z 0) ∘ γ) =ᶠ[𝓝 (0 : ℂ)] ψ :=
    heq_nhd.mono fun ζ hζ => by simp [Function.comp, hζ, Cn.e]
  unfold branchContactRatio
  rw [ord_congr_complex hcomp_ev, ← hord_γ]
  exact ENNReal.div_self hγ.ord_coe_ne_zero hγ.ord_coe_ne_top

/-- Every germ `g ∈ maxIdeal 1` has branch contact ratio `≥ 1` along any branch of `(ℂ¹, 0)`. -/
theorem one_le_branchContactRatio_of_mem_maxIdeal {g : HoloGerm 1} (hg : g ∈ maxIdeal 1)
    {γ : ℂ → Cn 1} (hγ : IsBranchParam (⊤ : SetGerm0 1) γ) :
    (1 : ℝ≥0∞) ≤ branchContactRatio g.repFn γ := by
  have htop_span : (⊤ : SetGerm0 1) =
      SetGerm.ofSet (Submodule.span ℂ ({Cn.e (0 : Fin 1)} : Set (Cn 1)) : Set (Cn 1)) := by
    rw [span_e0_eq_top, coe_top_submodule_eq_univ]
    rfl
  have hγ' : IsBranchParam
      (SetGerm.ofSet (Submodule.span ℂ ({Cn.e (0 : Fin 1)} : Set (Cn 1)) : Set (Cn 1))) γ := by
    rwa [← htop_span]
  obtain ⟨δ, ψ, hδ, hψ_diff, hψ0, hψ_nc, heq_nhd⟩ :=
    isBranchParam_span_singleton_factor e0_ne_zero hγ'
  have hana_ψ : AnalyticAt ℂ ψ 0 :=
    (hψ_diff.analyticOnNhd (isOpen_disc δ)) 0 (zero_mem_disc.mpr hδ)
  have hψ_not0 : ¬ ∀ᶠ ζ in 𝓝 (0 : ℂ), ψ ζ = 0 := hψ_nc
  obtain ⟨e, Ψ, hΨ_an, hΨ_ne, hψ_fac⟩ :=
    (hana_ψ.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hψ_not0
  have he_pos : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · have h0 := hψ_fac.self_of_nhds
      simp [hψ0] at h0
      exact False.elim (hΨ_ne h0.symm)
    · exact hpos
  obtain ⟨V_Ψ, hVΨ_nhds, hΨ_an_V⟩ :=
    Filter.eventually_iff_exists_mem.mp hΨ_an.eventually_analyticAt
  obtain ⟨U_Ψ, hUΨ_sub, hUΨ_o, h0_UΨ⟩ := mem_nhds_iff.mp hVΨ_nhds
  have hΨ_diff : DifferentiableOn ℂ Ψ U_Ψ := fun z hz =>
    (hΨ_an_V z (hUΨ_sub hz)).differentiableAt.differentiableWithinAt
  have hψ_fac' : ψ =ᶠ[𝓝 (0 : ℂ)] fun ζ => ζ ^ e * Ψ ζ :=
    hψ_fac.mono fun ζ hζ => by simpa [sub_zero, smul_eq_mul] using hζ
  have hord_γ : ord γ = (e : ℕ∞) := by
    rw [ord_smul_e0 heq_nhd, ord_congr_complex hψ_fac',
      ord_pow_mul_of_ne_zero hUΨ_o h0_UΨ hΨ_diff hΨ_ne e]
  let G : ℂ → ℂ := fun w => g.repFn (w • Cn.e (0 : Fin 1))
  let U_G : Set ℂ := {w : ℂ | w • Cn.e (0 : Fin 1) ∈ g.repDom}
  have hUG_o : IsOpen U_G :=
    g.isOpen_repDom.preimage (continuous_id.smul continuous_const)
  have h0_UG : (0 : ℂ) ∈ U_G := by
    simpa [U_G] using g.zero_mem_repDom
  have hG_diff : DifferentiableOn ℂ G U_G :=
    g.differentiableOn_repFn.comp
      ((differentiable_id : Differentiable ℂ (fun w : ℂ => w)).smul
        (differentiable_const _)).differentiableOn
      fun _ hw => hw
  have hG0 : G 0 = 0 := by
    have hg0 : g.repFn 0 = 0 := by
      rw [← g.eval0_eq_repFn_zero]
      exact (mem_maxIdeal_iff g).mp hg
    simpa [G] using hg0
  have hψ_tendsto : Filter.Tendsto ψ (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hc := hana_ψ.continuousAt.tendsto
    rwa [hψ0] at hc
  have hcomp_G : (g.repFn ∘ γ) =ᶠ[𝓝 (0 : ℂ)] fun ζ => G (ψ ζ) :=
    heq_nhd.mono fun ζ hζ => by simp [Function.comp, G, hζ]
  by_cases hG_ev0 : ∀ᶠ w in 𝓝 (0 : ℂ), G w = 0
  · have hcomp0 : (g.repFn ∘ γ) =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) :=
      hcomp_G.trans (hψ_tendsto.eventually hG_ev0)
    unfold branchContactRatio
    rw [ord_congr_complex hcomp0, ord_zero_complex, hord_γ]
    simp [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top e)]
  · have hana_G : AnalyticAt ℂ G 0 := (hG_diff.analyticOnNhd hUG_o) 0 h0_UG
    obtain ⟨r, H, hH_an, hH_ne, hG_fac⟩ :=
      (hana_G.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hG_ev0
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · have h0 := hG_fac.self_of_nhds
        simp [hG0] at h0
        exact False.elim (hH_ne h0.symm)
      · exact hpos
    let K : ℂ → ℂ := fun ζ => Ψ ζ ^ r * H (ψ ζ)
    have hK_an : AnalyticAt ℂ K 0 :=
      (hΨ_an.pow r).mul ((hψ0 ▸ hH_an).comp hana_ψ)
    have hK_ne : K 0 ≠ 0 := by
      dsimp [K]
      rw [hψ0]
      exact mul_ne_zero (pow_ne_zero r hΨ_ne) hH_ne
    obtain ⟨V_K, hVK_nhds, hK_an_V⟩ :=
      Filter.eventually_iff_exists_mem.mp hK_an.eventually_analyticAt
    obtain ⟨U_K, hUK_sub, hUK_o, h0_UK⟩ := mem_nhds_iff.mp hVK_nhds
    have hK_diff : DifferentiableOn ℂ K U_K := fun z hz =>
      (hK_an_V z (hUK_sub hz)).differentiableAt.differentiableWithinAt
    have hGψ_fac : (fun ζ => G (ψ ζ)) =ᶠ[𝓝 (0 : ℂ)] fun ζ => ζ ^ (e * r) * K ζ := by
      refine ((hψ_tendsto.eventually hG_fac).and hψ_fac').mono fun ζ ⟨hGζ, hψζ⟩ => ?_
      have hGζ' : G (ψ ζ) = (ψ ζ) ^ r * H (ψ ζ) := by
        simpa [sub_zero, smul_eq_mul] using hGζ
      dsimp only [K]
      rw [hGζ', hψζ, mul_pow, ← pow_mul]
      ring
    have hord_comp : ord (g.repFn ∘ γ) = ((e * r : ℕ) : ℕ∞) := by
      rw [ord_congr_complex (hcomp_G.trans hGψ_fac),
        ord_pow_mul_of_ne_zero hUK_o h0_UK hK_diff hK_ne (e * r)]
    unfold branchContactRatio
    rw [hord_comp, hord_γ]
    have hle_er : (e : ℝ≥0∞) ≤ ((e * r : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.le_mul_of_pos_right e hr_pos
    have he_ne0 : (e : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he_netop : (e : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top e
    calc (1 : ℝ≥0∞) = (e : ℝ≥0∞) / (e : ℝ≥0∞) := (ENNReal.div_self he_ne0 he_netop).symm
      _ ≤ ((e * r : ℕ) : ℝ≥0∞) / (e : ℝ≥0∞) := ENNReal.div_le_div_right hle_er (e : ℝ≥0∞)

theorem holoSliceContact_z₀Germ_eq_one (S : Gr 1 1) :
    holoSliceContact (q := 1) z₀Germ (⊤ : SetGerm0 1) S = 1 := by
  have hS : S = Gr.top 1 := eq_top_of_gr11 S
  subst hS
  change sliceContact (q := 1) z₀Germ.repFn (⊤ : SetGerm0 1) (Gr.top 1) = 1
  rw [sliceContact_congr_of_eventuallyEq (q := 1) z₀Germ_repFn_ev (⊤ : SetGerm0 1) (Gr.top 1)]
  have htop_line : (⊤ : SetGerm0 1) ⊓ SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) =
      SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) := top_inf_eq _
  rw [sliceContact_of_inter_eq_line (q := 1) (fun z : Cn 1 => z 0) (Gr.top 1) htop_line]
  have htop_germ : (SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) : SetGerm0 1) = ⊤ := by
    change SetGerm.ofSet ((⊤ : Submodule ℂ (Cn 1)) : Set (Cn 1)) = ⊤
    rw [coe_top_submodule_eq_univ]
    rfl
  rw [htop_germ]
  have hγ₀ : IsBranchParam (⊤ : SetGerm0 1) (fun ζ : ℂ => ζ • Cn.e (0 : Fin 1)) := by
    have hray := isBranchParam_linear_ray e0_ne_zero
    rw [span_e0_eq_top, coe_top_submodule_eq_univ] at hray
    exact hray
  exact (componentContact_eq_of_const (f := fun z : Cn 1 => z 0) hγ₀ fun γ hγ =>
    (branchContactRatio_proj0_eq_one hγ).trans
      (branchContactRatio_proj0_eq_one hγ₀).symm).trans
    (branchContactRatio_proj0_eq_one hγ₀)

theorem holoVarietyContact_z₀Germ_eq_one :
    holoVarietyContact 1 z₀Germ (⊤ : SetGerm0 1) = 1 := by
  unfold holoVarietyContact
  refine varietyContact_eq_of_hasGenericValueOn le_rfl ?_
  refine ⟨Set.univ, isOpen_univ, dense_univ, fun S _ => admissiblePlane_top_self S, fun S _ => ?_⟩
  exact holoSliceContact_z₀Germ_eq_one S

theorem one_le_holoVarietyContact_of_mem_maxIdeal {g : HoloGerm 1} (hg : g ∈ maxIdeal 1) :
    (1 : ℝ≥0∞) ≤ holoVarietyContact 1 g (⊤ : SetGerm0 1) := by
  let D : Set (Gr 1 1) := {S : Gr 1 1 | admissiblePlane (q := 1) (⊤ : SetGerm0 1) S}
  let Φ : Gr 1 1 → ℝ≥0∞ := sliceContact (q := 1) g.repFn (⊤ : SetGerm0 1)
  change (1 : ℝ≥0∞) ≤ genericValOn D Φ
  classical
  by_cases hex : ∃ c : ℝ≥0∞, HasGenericValueOn D Φ c
  · obtain ⟨c, hc⟩ := hex
    rw [genericValOn_eq_of_hasGenericValueOn le_rfl hc]
    obtain ⟨U, _, hUd, _, hUc⟩ := hc
    have : Nonempty (Gr 1 1) := ⟨Gr.top 1⟩
    obtain ⟨S, hSU⟩ := hUd.nonempty
    rw [← hUc S hSU]
    have hS : S = Gr.top 1 := eq_top_of_gr11 S
    subst hS
    dsimp only [Φ]
    have htop_line : (⊤ : SetGerm0 1) ⊓ SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) =
        SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) := top_inf_eq _
    rw [sliceContact_of_inter_eq_line _ (Gr.top 1) htop_line]
    have htop_germ : (SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) : SetGerm0 1) = ⊤ := rfl
    rw [htop_germ]
    have hγ₀ : IsBranchParam (⊤ : SetGerm0 1) (fun ζ : ℂ => ζ • Cn.e (0 : Fin 1)) := by
      have hray := isBranchParam_linear_ray e0_ne_zero
      rw [span_e0_eq_top, coe_top_submodule_eq_univ] at hray
      exact hray
    exact le_trans (one_le_branchContactRatio_of_mem_maxIdeal hg hγ₀)
      (le_iSup₂ (f := fun (γ : ℂ → Cn 1) (_ : IsBranchParam ⊤ γ) => branchContactRatio g.repFn γ)
        (fun ζ : ℂ => ζ • Cn.e (0 : Fin 1)) hγ₀)
  · simp [genericValOn, hex]

theorem idealVarietyContact_maxIdeal_one :
    idealVarietyContact 1 (maxIdeal 1) (⊤ : SetGerm0 1) = 1 := by
  apply le_antisymm
  · exact le_trans (iInf₂_le z₀Germ z₀Germ_mem_maxIdeal)
      (le_of_eq holoVarietyContact_z₀Germ_eq_one)
  · exact le_iInf₂ fun g hg => one_le_holoVarietyContact_of_mem_maxIdeal hg

/-- Worked evaluation `D_1(m) = 1` on `O_1` (`c87:aux:W6-Dn-ideal` (b) at `n = 1`). -/
theorem idealType_maxIdeal_one : idealType (maxIdeal 1) 1 = 1 := by
  rw [idealType_self le_rfl, idealVarietyContact_maxIdeal_one]

/-! ## 2. Concrete `thm37Setting 1 1 (maxIdeal 1)` and `ofBranchAttainment` -/

/-- Non-vacuous witness of `Catlin.C87.W6.thm37Setting` for `n = 1, q = 1, I = maxIdeal 1`. -/
noncomputable def sanitySetting1 : thm37Setting 1 1 (maxIdeal 1) :=
  thm37Setting.ofUnconditional le_rfl le_rfl le_rfl
    (fun i hi1 hi2 => by
      obtain rfl : i = 1 := by omega
      rw [idealType_maxIdeal_one]
      exact ENNReal.one_lt_top)
    (fun _ => z₀Germ)
    (fun _ _ _ => z₀Germ_mem_maxIdeal)
    (fun k hk1 hkd => by
      obtain rfl : k = 1 := by omega
      change holoVarietyContact 1 z₀Germ ⊤ = idealVarietyContact 1 (maxIdeal 1) ⊤
      rw [holoVarietyContact_z₀Germ_eq_one, idealVarietyContact_maxIdeal_one])

/-- Also instantiate `thm37Setting 1 1 (maxIdeal 1)` via `thm37Setting.ofBranchAttainment`. -/
noncomputable def sanitySetting1_via_attainment : thm37Setting 1 1 (maxIdeal 1) :=
  thm37Setting.ofBranchAttainment le_rfl le_rfl le_rfl
    (fun i hi1 hi2 => by
      obtain rfl : i = 1 := by omega
      rw [idealType_maxIdeal_one]
      exact ENNReal.one_lt_top)
    (fun m V hm1 hm2 hpure => by
      obtain rfl : m = 1 := by omega
      obtain rfl : V = ⊤ := (SetGerm.isVarietyGerm_self_iff_eq_top V).mp hpure.1
      exact ⟨z₀Germ, z₀Germ_mem_maxIdeal,
        holoVarietyContact_z₀Germ_eq_one.trans idealVarietyContact_maxIdeal_one.symm⟩)

@[simp] theorem sanitySetting1_d : sanitySetting1.d = 1 := rfl

@[simp] theorem sanitySetting1_V_one : sanitySetting1.V 1 = ⊤ := rfl

theorem sanitySetting1_contact_f1 :
    holoVarietyContact 1 (sanitySetting1.f 1) (sanitySetting1.V 1) = 1 := by
  rw [sanitySetting1.contact_f_one_eq]
  exact idealVarietyContact_maxIdeal_one

/-! ## 3. Concrete `Prop31Chart` and proof that `sanitySetting1.E 1 = Set.univ` -/

/-- Explicit Proposition 3.1 chart on `(ℂ¹, 0)` for any germ `V` equal to `⊤` at `n = 1, m = 1`. -/
noncomputable def chartDim1 {V : SetGerm0 1} (hV : V = ⊤) : Prop31Chart 1 1 V where
  hm_pos := le_rfl
  hm_le := le_rfl
  a₀ := 0
  σ := 1
  hσ := zero_lt_one
  ρ := 1
  hρ := zero_lt_one
  repV := Set.univ
  germ_repV := hV.symm
  P := 1
  hP := le_rfl
  e := fun _ => 1
  he := fun _ => le_rfl
  ϱ := fun _ => 1
  hϱ := fun _ => zero_lt_one
  γ := fun _ p => p.1 • Cn.e (0 : Fin 1)
  Γ := fun _ _ => Cn.e (0 : Fin 1)
  holo_γ := fun _ =>
    ((ContinuousLinearMap.fst ℂ ℂ (Cn (Nq 1 1))).smulRight
      (Cn.e (0 : Fin 1))).differentiable.differentiableOn
  holo_Γ := fun _ => differentiableOn_const (Cn.e (0 : Fin 1))
  γ_zero := fun _ _ _ => by simp
  γ_mem_V := fun _ _ _ _ _ => trivial
  γ_mem_plane := fun a _ _ _ _ => by
    rw [mem_planeChart_iff le_rfl le_rfl]
    intro i
    exact Fin.elim0 i
  γ_injOn := fun _ _ _ _ _ _ _ h => by
    have h0 := congrArg (fun v : Cn 1 => v 0) h
    simpa [Cn.e] using h0
  γ_coord_m := fun _ _ _ _ _ => by
    simp [Cn.e]
  γ_factor := fun _ _ _ _ _ => by
    simp
  slice_cover := fun _ _ z hz => by
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      refine Set.mem_iUnion.mpr ⟨⟨0, Nat.one_pos⟩, z 0, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [disc, Metric.mem_ball, dist_zero_right]
          have hnorm : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
          have hzball : ‖z‖ < 1 := by simpa using hz.2
          linarith
        · intro hz0_c
          apply hz0
          apply Cn.ext
          intro i
          fin_cases i
          exact hz0_c
      · apply Cn.ext
        intro i
        fin_cases i
        simp [Cn.e]
  branches_disjoint := fun _ _ j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂))
  admissible_slice := fun a _ => by
    rw [hV]
    exact admissiblePlane_top_self (planeChart le_rfl a)
  irredComponents_eq := fun a _ => by
    rw [hV]
    have hpc : planeChart (n := 1) (q := 1) le_rfl a = Gr.top 1 :=
      eq_top_of_gr11 (planeChart le_rfl a)
    have hinf : (⊤ : SetGerm0 1) ⊓ SetGerm.ofSet (planeChart le_rfl a : Set (Cn 1)) = ⊤ := by
      rw [hpc, top_inf_eq]
      rfl
    have hirr : (⊤ : SetGerm0 1).IsIrreducibleAnalyticGerm := by
      have hsub := SetGerm.isIrreducibleAnalyticGerm_submodule (⊤ : Submodule ℂ (Cn 1))
      rwa [show (SetGerm.ofSet ((⊤ : Submodule ℂ (Cn 1)) : Set (Cn 1)) : SetGerm0 1) = ⊤ from rfl]
        at hsub
    have himg_top : SetGerm.ofSet ((fun ζ : ℂ => ζ • Cn.e (0 : Fin 1)) '' disc 1) =
        (⊤ : SetGerm0 1) := by
      rw [← SetGerm.ofSet_univ, SetGerm.ofSet_eq_iff_nhd]
      refine ⟨Metric.ball (0 : Cn 1) 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, ?_⟩
      ext z
      constructor
      · rintro ⟨_, hz⟩
        exact ⟨trivial, hz⟩
      · rintro ⟨_, hz⟩
        refine ⟨⟨z 0, ?_, ?_⟩, hz⟩
        · rw [disc, Metric.mem_ball, dist_zero_right]
          have hnorm : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
          have hzball : ‖z‖ < 1 := by simpa using hz
          linarith
        · apply Cn.ext
          intro i
          fin_cases i
          simp [Cn.e]
    rw [hinf, SetGerm.irredComponents_of_irreducible hirr]
    ext W
    simp only [Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro rfl
      exact ⟨⟨0, Nat.one_pos⟩, himg_top⟩
    · rintro ⟨_, rfl⟩
      exact himg_top
  branchGerms_injective := fun _ _ j₁ j₂ _ => Subsingleton.elim j₁ j₂

/-- Explicit Proposition 3.1 chart for `V^1 = (ℂ¹, 0)` (`⊤`) at `n = 1, m = 1`. -/
noncomputable abbrev sanityChart1 : Prop31Chart 1 1 (⊤ : SetGerm0 1) :=
  chartDim1 rfl

theorem chartDim1_ord_γ {V : SetGerm0 1} (hV : V = ⊤) (j : Fin (chartDim1 hV).P) :
    ord (fun ζ : ℂ => (chartDim1 hV).γ j (ζ, 0)) = 1 :=
  (chartDim1 hV).ord_γ_eq (a := 0) (Metric.mem_ball_self (x := (0 : Cn (Nq 1 1))) zero_lt_one) j

theorem sanityChart1_ord_γ :
    ord (fun ζ : ℂ => sanityChart1.γ ⟨0, Nat.one_pos⟩ (ζ, 0)) = 1 :=
  chartDim1_ord_γ rfl ⟨0, Nat.one_pos⟩

theorem chartDim1_chartBranchMin_z₀Germ {V : SetGerm0 1} (hV : V = ⊤)
    (j : Fin (chartDim1 hV).P) :
    chartBranchMin (chartDim1 hV) z₀Germ.repFn j = 1 := by
  let C := chartDim1 hV
  rw [chartBranchMin_congr_of_eventuallyEq C z₀Germ_repFn_ev j, chartBranchMin_eq_iInf_ord]
  have hord1 : ∀ a ∈ Metric.ball C.a₀ C.σ,
      ord (fun ζ : ℂ => (C.γ j (ζ, a)) 0) = 1 := by
    intro a _
    have heq : (fun ζ : ℂ => (C.γ j (ζ, a)) 0) = fun ζ : ℂ => ζ ^ 1 := by
      funext ζ; simp [C, chartDim1, Cn.e]
    rw [heq]
    exact ord_pow 1
  have h0_mem : (0 : Cn (Nq 1 1)) ∈ Metric.ball C.a₀ C.σ :=
    Metric.mem_ball_self (x := (0 : Cn (Nq 1 1))) zero_lt_one
  apply le_antisymm
  · exact le_trans (iInf₂_le (0 : Cn (Nq 1 1)) h0_mem) (le_of_eq (hord1 0 h0_mem))
  · exact le_iInf₂ fun a ha => le_of_eq (hord1 a ha).symm

theorem sanityChart1_chartBranchMin_z₀Germ :
    chartBranchMin sanityChart1 z₀Germ.repFn ⟨0, Nat.one_pos⟩ = 1 :=
  chartDim1_chartBranchMin_z₀Germ rfl ⟨0, Nat.one_pos⟩

/-- Every plane in `Gr(1, 1)` belongs to `sanitySetting1.E 1`. -/
theorem sanitySetting1_E_one_eq_univ :
    sanitySetting1.E 1 = Set.univ := by
  ext S
  simp only [Set.mem_univ, iff_true]
  have hS : S = Gr.top 1 := eq_top_of_gr11 S
  subst hS
  let A : Cn 1 ≃L[ℂ] Cn 1 := ContinuousLinearEquiv.refl ℂ (Cn 1)
  have hmapV : (sanitySetting1.V 1).mapCLE A = ⊤ := by simp [A]
  let C : Prop31Chart 1 1 ((sanitySetting1.V 1).mapCLE A) := chartDim1 hmapV
  have h0_mem : (0 : Cn (Nq 1 1)) ∈ Metric.ball C.a₀ C.σ :=
    Metric.mem_ball_self (x := (0 : Cn (Nq 1 1))) zero_lt_one
  refine sanitySetting1.mem_E_of_chart le_rfl le_rfl A C 0
    (admissibleCoords_self _)
    h0_mem
    (Subsingleton.elim _ _)
    (fun j => ?_)
    (fun hlt => absurd hlt (lt_irrefl 1))
  have hcompA : ((sanitySetting1.f 1).repFn ∘ A.symm) = z₀Germ.repFn := by
    funext z
    simp [A, sanitySetting1, thm37Setting.ofUnconditional]
  have hfnA : (fun ζ : ℂ => (sanitySetting1.f 1).repFn (A.symm (C.γ j (ζ, 0)))) =
      (fun ζ : ℂ => z₀Germ.repFn (C.γ j (ζ, 0))) := by
    funext ζ
    simp [A, sanitySetting1, thm37Setting.ofUnconditional]
  have hmin : chartBranchMin C z₀Germ.repFn j = 1 :=
    chartDim1_chartBranchMin_z₀Germ hmapV j
  rw [hfnA, hcompA, hmin]
  have hcont : ContinuousAt (fun ζ : ℂ => C.γ j (ζ, 0)) 0 :=
    (C.holo_γ_slice h0_mem j).continuousOn.continuousAt
      ((isOpen_disc (C.ϱ j)).mem_nhds (zero_mem_disc.mpr (C.hϱ j)))
  have ht : Filter.Tendsto (fun ζ : ℂ => C.γ j (ζ, 0)) (𝓝 0) (𝓝 0) := by
    have hc := hcont.tendsto
    rwa [C.γ_zero 0 h0_mem j] at hc
  have hord_ev : ord (fun ζ : ℂ => z₀Germ.repFn (C.γ j (ζ, 0))) =
      ord (fun ζ : ℂ => (C.γ j (ζ, 0)) 0) :=
    ord_congr_complex (ht.eventually z₀Germ_repFn_ev)
  have heq : (fun ζ : ℂ => (C.γ j (ζ, 0)) 0) = fun ζ : ℂ => ζ ^ 1 := by
    funext ζ; simp [C, chartDim1, Cn.e]
  rw [hord_ev, heq]
  exact ord_pow 1

theorem sanitySetting1_E_one_generic :
    IsGenericSet (sanitySetting1.E 1) := by
  rw [sanitySetting1_E_one_eq_univ]
  exact IsGenericSet.univ 1 1

/-- Verification of Theorem 3.7's conclusion on `sanitySetting1`:
for every `S ∈ sanitySetting1.E 1`, `mult(I_S) ≤ ∏_{i=1}^1 D_i(I)` (`1 ≤ 1`). -/
theorem sanity_thm37_bound_dim1 :
    ∀ S ∈ sanitySetting1.E 1,
      ((idealMult (sliceIdealGr (maxIdeal 1) S) : ℕ∞) : ℝ≥0∞) ≤
        ∏ i ∈ Finset.Icc 1 1, idealType (maxIdeal 1) i := by
  intro S _
  have hS : S = Gr.top 1 := eq_top_of_gr11 S
  subst hS
  have hslice : sliceIdealGr (maxIdeal 1) (Gr.top 1) = maxIdeal 1 :=
    sliceIdeal_top (maxIdeal 1)
  rw [hslice, idealMult_maxIdeal, Finset.Icc_self, Finset.prod_singleton, idealType_maxIdeal_one]
  simp

/-! ## 4. Two-dimensional cut-out and tangent-cone transversality (`k < d`) -/

/-- Coordinate germ `z ↦ z_0` on `ℂ²`. -/
noncomputable def z₀Germ2 : HoloGerm 2 :=
  HoloGerm.ofLinear (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).toLinearMap

/-- Complex line `L_1 = {z ∈ ℂ² : z_0 = 0} = ℂ ∙ e_1`. -/
noncomputable def coordLineE1 : Submodule ℂ (Cn 2) :=
  LinearMap.ker (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).toLinearMap

/-- Cutting `(ℂ², 0)` by `z₀Germ2` produces the analytic line germ `ofSet coordLineE1`, whose
tangent cone meets `Gr.stdPlane` (`ℂ ∙ e_0`) solely at `{0}` (exercising Clause (ii) of `E_k`). -/
theorem sanity_codimVariety_dim2_transverse :
    let V1 := thm37CodimVariety (fun _ => z₀Germ2) 1
    V1 = SetGerm.ofSet (coordLineE1 : Set (Cn 2)) ∧
      (Gr.stdPlane (Nat.le_succ 1) : Set (Cn 2)) ∩ tangentCone V1 = {(0 : Cn 2)} := by
  intro V1
  have hV1 : V1 = SetGerm.ofSet (coordLineE1 : Set (Cn 2)) := by
    dsimp [V1]
    rw [top_inf_eq]
    unfold HoloGerm.zeroGerm
    rw [SetGerm.ofSet_eq_iff]
    have hrep2 : z₀Germ2.repFn =ᶠ[𝓝 (0 : Cn 2)] fun z : Cn 2 => z 0 :=
      repFn_eventuallyEq_ofLinear _
    refine hrep2.mono fun z hz => ?_
    exact propext ⟨fun h0 => by simpa [coordLineE1, hz] using h0,
      fun h0 => by simpa [coordLineE1, ← hz] using h0⟩
  refine ⟨hV1, ?_⟩
  rw [hV1, tangentCone_submodule]
  apply Set.Subset.antisymm
  · rintro z ⟨hz0, hz1⟩
    rw [Set.mem_singleton_iff]
    have hz_z0 : z 0 = 0 := hz1
    change z ∈ Submodule.span ℂ (Set.range fun i : Fin 1 => (Cn.e ⟨i.val, by omega⟩ : Cn 2)) at hz0
    have hz_z1 : z 1 = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz0
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        have hne : ¬ ((1 : Fin 2) = (0 : Fin 2)) := by decide
        simp [Cn.e, hne]
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    apply Cn.ext
    intro k
    fin_cases k
    · exact hz_z0
    · exact hz_z1
  · rw [Set.singleton_subset_iff]
    exact ⟨(Gr.stdPlane (Nat.le_succ 1)).zero_mem, coordLineE1.zero_mem⟩

end Catlin.Sanity.W6d
