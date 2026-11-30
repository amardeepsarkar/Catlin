import Catlin.C87.W6a.IdealType
import Catlin.C87.W6a.OrdProps
import Catlin.Cited.CurveGerm
import Catlin.Cited.Grassmannian

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open Catlin

namespace Catlin.C87.W6

section Helpers

private theorem repFn_zero_of_mem_maxIdeal {n : ℕ} {f : HoloGerm n} (hf : f ∈ maxIdeal n) :
    f.repFn 0 = 0 := by
  have hval : (↑f.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ).value = f.eval0 :=
    congrArg Filter.Germ.value f.coe_repFn
  change f.repFn 0 = f.eval0 at hval
  rw [hval]
  exact (mem_maxIdeal_iff f).mp hf

private theorem one_le_branchContactRatio_of_eq_zero {n : ℕ} {f : Cn n → ℂ}
    (hf : SmoothNear f 0) (hf0 : f 0 = 0) {C : SetGerm0 n} {γ : ℂ → Cn n}
    (hγ : IsBranchParam C γ) :
    (1 : ℝ≥0∞) ≤ branchContactRatio f γ := by
  obtain ⟨δ, hδ, hdiff, h0, _, _⟩ := id hγ
  have hord : ord γ ≤ ord (f ∘ γ) :=
    (ordProps.2.2.2.2.2 ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hdiff⟩ h0).1 hf hf0
  have hord_coe : ((ord γ : ℕ∞) : ℝ≥0∞) ≤ ((ord (f ∘ γ) : ℕ∞) : ℝ≥0∞) := by
    exact_mod_cast hord
  unfold branchContactRatio
  rw [← ENNReal.div_self hγ.ord_coe_ne_zero hγ.ord_coe_ne_top]
  exact ENNReal.div_le_div hord_coe le_rfl

private theorem one_le_componentContact_of_dim_one {n : ℕ} {X C : SetGerm0 n}
    (hX_ana : X.IsAnalyticGerm)
    (hX_dim : ∀ C' ∈ X.irredComponents, C'.dimWithBot = (1 : WithBot ℕ))
    (hC : C ∈ X.irredComponents) {f : Cn n → ℂ} (hf : SmoothNear f 0) (hf0 : f 0 = 0) :
    (1 : ℝ≥0∞) ≤ componentContact f C := by
  obtain ⟨P, C_comp, _, _, β, hA, hB, _⟩ := Catlin.Cited.curveGerm_full hX_ana hX_dim
  have hC_range : C ∈ Set.range C_comp := hA.1.symm ▸ hC
  obtain ⟨j, rfl⟩ := hC_range
  have hβ : IsBranchParam (C_comp j) (β j) := (hB j).2.2.2
  exact le_trans (one_le_branchContactRatio_of_eq_zero hf hf0 hβ)
    (le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsBranchParam (C_comp j) γ) =>
      branchContactRatio f γ) (β j) hβ)

private theorem one_le_varietyContact_of_eq_zero {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (V : SetGerm0 n) {f : Cn n → ℂ} (hf : SmoothNear f 0) (hf0 : f 0 = 0) :
    (1 : ℝ≥0∞) ≤ varietyContact i f V := by
  unfold varietyContact genericValOn
  split_ifs with h
  · have hc := Classical.choose_spec h
    obtain ⟨U, _, hUd, hUsub, hUval⟩ := hc
    have : Nonempty (Gr (n + 1 - i) n) := Gr.nonempty_of_le (by omega)
    obtain ⟨S, hSU⟩ := hUd.nonempty
    have hadm : admissiblePlane V S := hUsub hSU
    rw [← hUval S hSU, sliceContact_of_admissible f hadm]
    obtain ⟨C, hC⟩ := hadm.2.1
    exact le_trans (one_le_componentContact_of_dim_one hadm.1 hadm.2.2 hC hf hf0)
      (le_iSup₂ (f := fun (C' : SetGerm0 n)
        (_ : C' ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents) =>
          componentContact f C') C hC)
  · exact le_top

private theorem ord_linear_ray {n : ℕ} {w : Cn n} (hw : w ≠ 0) :
    ord (fun ζ : ℂ => ζ • w) = (1 : ℕ∞) := by
  have hex : ∃ i : Fin n, w i ≠ 0 := by
    by_contra hall
    apply hw
    apply Cn.ext
    intro i
    exact Classical.not_not.mp fun hi => hall ⟨i, hi⟩
  obtain ⟨i₀, hwi₀⟩ := hex
  have hcoord : (fun ζ : ℂ => (ζ • w) i₀) = fun ζ : ℂ => ζ ^ 1 * w i₀ := by
    funext ζ; simp
  have h1 : ordScalar (fun ζ : ℂ => (ζ • w) i₀) = (1 : ℕ∞) := by
    rw [hcoord]
    exact ord_pow_mul_of_ne_zero isOpen_univ (Set.mem_univ 0)
      (differentiableOn_const (w i₀)) hwi₀ 1
  have hle : ord (fun ζ : ℂ => ζ • w) ≤ (1 : ℕ∞) := by
    rw [ord_cn_eq, ← h1]
    exact iInf_le (fun i : Fin n => ordScalar (fun ζ : ℂ => (ζ • w) i)) i₀
  exact le_antisymm hle (one_le_ordVec_of_eq_zero (by simp))

private theorem dzDir_one_comp_linear_ray {n : ℕ} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (h0 : (0 : Cn n) ∈ U) (hf : DifferentiableOn ℂ f U) (w : Cn n) :
    dzDir (1 : ℂ) (fun ζ : ℂ => f (ζ • w)) 0 = dAt f 0 w := by
  let F : ℂ → Cn n := fun ζ => ζ • w
  have hF_deriv : HasDerivAt F w 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
  have hF_fderiv : fderiv ℂ F 0 (1 : ℂ) = w := by
    rw [hF_deriv.hasFDerivAt.fderiv]
    simp
  have hF_diff : DifferentiableAt ℂ F 0 := hF_deriv.differentiableAt
  have hf_diff : DifferentiableAt ℝ f (F 0) :=
    (hf.differentiableAt (hU.mem_nhds (by simpa [F] using h0))).restrictScalars ℝ
  change dzDir (1 : ℂ) (f ∘ F) 0 = dAt f 0 w
  rw [dzDir_comp_holomorphic hf_diff hF_diff 1, hF_fderiv,
    show F 0 = 0 by simp [F], dAt_eq_dzDir]

private theorem componentContact_line_eq_one_of_dAt_ne_zero {n : ℕ} {h : HoloGerm n}
    (hh0 : h.repFn 0 = 0) {L : Gr 1 n} {w : Cn n}
    (hw_mem : w ∈ L.subspace) (hd : dAt h.repFn 0 w ≠ 0) :
    componentContact h.repFn (SetGerm.ofSet (L : Set (Cn n))) = 1 := by
  have hw_ne : w ≠ 0 := by
    rintro rfl
    apply hd
    simp [dAt_def]
  have hL_span : L.subspace = Submodule.span ℂ {w} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)) ?_).symm
    rw [finrank_span_singleton hw_ne, L.finrank_eq]
  let g : ℂ → ℂ := fun ζ => h.repFn (ζ • w)
  have hF_holo : Differentiable ℂ (fun ζ : ℂ => ζ • w) :=
    (differentiable_id : Differentiable ℂ (fun ζ : ℂ => ζ)).smul (differentiable_const w)
  have hF_cd : ContDiffOn ℝ ∞ (fun ζ : ℂ => ζ • w) Set.univ :=
    (((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ).contDiff.contDiffOn
  have hray_smooth : SmoothNear (fun ζ : ℂ => ζ • w) 0 :=
    SmoothNear.of_contDiffOn hF_cd isOpen_univ (Set.mem_univ 0)
  have hg_smooth : SmoothNear g 0 := by
    obtain ⟨U, hUo, h0U, hhU⟩ := h.smoothNear_repFn
    refine ⟨(fun ζ : ℂ => ζ • w) ⁻¹' U, hUo.preimage hF_holo.continuous, ?_, ?_⟩
    · simpa using h0U
    · exact hhU.comp (hF_cd.mono (Set.subset_univ _)) (Set.mapsTo_preimage _ U)
  have hord_g : ord g = (1 : ℕ∞) := by
    have h1 : (1 : ℕ∞) ≤ ord g := one_le_ordScalar_of_eq_zero (by simp [g, hh0])
    have hdz : dzDir (1 : ℂ) g 0 ≠ 0 := by
      rw [dzDir_one_comp_linear_ray h.isOpen_repDom h.zero_mem_repDom
        h.differentiableOn_repFn w]
      exact hd
    have h2 : ord g ≤ (1 : ℕ∞) := ordScalar_le_of_ne_zero (u := 1) (w := 0) (by simpa using hdz)
    exact le_antisymm h2 h1
  have hγ₀ : IsBranchParam (SetGerm.ofSet (L : Set (Cn n))) (fun ζ : ℂ => ζ • w) := by
    change IsBranchParam (SetGerm.ofSet (L.subspace : Set (Cn n))) (fun ζ : ℂ => ζ • w)
    rw [hL_span]
    exact isBranchParam_linear_ray hw_ne
  have hray_ratio : branchContactRatio h.repFn (fun ζ : ℂ => ζ • w) = 1 := by
    unfold branchContactRatio
    change ((ord g : ℕ∞) : ℝ≥0∞) / ((ord (fun ζ : ℂ => ζ • w) : ℕ∞) : ℝ≥0∞) = 1
    rw [hord_g, ord_linear_ray hw_ne]
    simp
  rw [componentContact_eq_of_const hγ₀, hray_ratio]
  intro γ hγ
  have hγ' : IsBranchParam (SetGerm.ofSet (Submodule.span ℂ {w} : Set (Cn n))) γ := by
    change IsBranchParam (SetGerm.ofSet (L.subspace : Set (Cn n))) γ at hγ
    rwa [← hL_span]
  obtain ⟨δ, ψ, hδ, hψ_diff, hψ0, hψ_nc, heq_nhd⟩ :=
    isBranchParam_span_singleton_factor hw_ne hγ'
  have hψ_lt : ord ψ < ⊤ :=
    ord_lt_top_of_holomorphic_nonconst hδ hψ_diff
      (fun h0 => hψ_nc (h0.mono fun _ hx => by simpa [hψ0] using hx))
  obtain ⟨d, hd_eq⟩ := ENat.ne_top_iff_exists.mp hψ_lt.ne
  have hd1 : 1 ≤ d := by
    have h1 : (1 : ℕ∞) ≤ ord ψ := one_le_ordScalar_of_eq_zero hψ0
    rw [← hd_eq] at h1
    exact_mod_cast h1
  have hpartD := ordProps.2.2.2.2.1
    ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hψ_diff⟩ hψ0 hd1 hd_eq.symm
  have hord_fg : ord (h.repFn ∘ γ) = (d : ℕ∞) := by
    have hcomp_ev : (h.repFn ∘ γ) =ᶠ[𝓝 (0 : ℂ)] (g ∘ ψ) :=
      heq_nhd.mono fun ζ hζ => by simp [g, hζ]
    rw [ord_congr_complex hcomp_ev, hpartD.1 hg_smooth, hord_g, mul_one]
  have hord_γ : ord γ = (d : ℕ∞) := by
    have hγ_ev : γ =ᶠ[𝓝 (0 : ℂ)] ((fun ζ : ℂ => ζ • w) ∘ ψ) := heq_nhd
    rw [ord_congr_cn hγ_ev, hpartD.2 hray_smooth, ord_linear_ray hw_ne, mul_one]
  rw [hray_ratio]
  unfold branchContactRatio
  rw [hord_fg, hord_γ]
  have hd_ne0 : ((d : ℕ∞) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd_netop : ((d : ℕ∞) : ℝ≥0∞) ≠ ⊤ := by exact_mod_cast ENat.natCast_ne_top d
  exact ENNReal.div_self hd_ne0 hd_netop

end Helpers

/-- [c87:aux:W6-Dn-ideal] Lower bound `τ(I, V) ≥ 1` and `D_i(I) ≥ 1` for ideals `I ⊆ m`, and `D_n(I) = 1` when `I` contains a germ with `∂h(0) ≠ 0`. -/
theorem DnIdeal {n : ℕ} {I : Ideal (HoloGerm n)} (hI : I ≤ maxIdeal n) :
    ((∀ {i : ℕ}, 1 ≤ i → i ≤ n →
        ∀ {V : SetGerm0 n}, V.IsVarietyGerm i →
          (1 : ℝ≥0∞) ≤ idealVarietyContact i I V) ∧
      (∀ i : ℕ, (1 : ℝ≥0∞) ≤ idealType I i)) ∧
    (∀ h ∈ I, (∃ ξ : Cn n, dAt h.repFn 0 ξ ≠ 0) → idealType I n = 1) := by
  have step1 :
      (∀ {i : ℕ}, 1 ≤ i → i ≤ n →
          ∀ {V : SetGerm0 n}, V.IsVarietyGerm i →
            (1 : ℝ≥0∞) ≤ idealVarietyContact i I V) ∧
        (∀ i : ℕ, (1 : ℝ≥0∞) ≤ idealType I i) := by
    have h_var : ∀ {i : ℕ}, 1 ≤ i → i ≤ n →
        ∀ {V : SetGerm0 n}, V.IsVarietyGerm i →
          (1 : ℝ≥0∞) ≤ idealVarietyContact i I V := by
      intro i hi1 hin V _
      exact le_iInf₂ fun f hf =>
        one_le_varietyContact_of_eq_zero hi1 hin V f.smoothNear_repFn
          (repFn_zero_of_mem_maxIdeal (hI hf))
    refine ⟨h_var, fun i => ?_⟩
    by_cases hcond : 1 ≤ i ∧ i ≤ n
    · let V : SetGerm0 n := SetGerm.ofSet ((Gr.stdPlane hcond.2 : Gr i n) : Set (Cn n))
      have hV : V.IsVarietyGerm i := SetGerm.isVarietyGerm_gr (Gr.stdPlane hcond.2)
      have h1 : (1 : ℝ≥0∞) ≤ idealVarietyContact i I V := h_var hcond.1 hcond.2 hV
      have hle : idealVarietyContact i I V ≤ idealType I i := by
        simp only [idealType, hcond, and_self, ↓reduceIte]
        exact le_iSup₂ (f := fun (W : SetGerm0 n) (_ : W.IsVarietyGerm i) =>
          idealVarietyContact i I W) V hV
      exact le_trans h1 hle
    · simp [idealType, hcond]
  have step2 :
      ∀ h ∈ I, (∃ ξ : Cn n, dAt h.repFn 0 ξ ≠ 0) → idealType I n = 1 := by
    rintro h hh ⟨ξ, hξ⟩
    have hn : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      apply hξ
      simp [dAt_def]
    refine le_antisymm ?_ (step1.2 n)
    rw [idealType_self hn I]
    refine le_trans (iInf₂_le (f := fun g (_ : g ∈ I) => holoVarietyContact n g ⊤) h hh) ?_
    change varietyContact n h.repFn ⊤ ≤ 1
    let ℓ : Cn n →ₗ[ℂ] ℂ :=
      { toFun := fun v => dAt h.repFn 0 v
        map_add' := fun u v => by
          simp only [dAt_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [dAt_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring }
    let H : Submodule ℂ (Cn n) := LinearMap.ker ℓ
    have hrange_top : LinearMap.range ℓ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨(c / ℓ ξ) • ξ, ?_⟩
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ c hξ
    have hH_fin : Module.finrank ℂ H = n - 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
      have hcn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
      rw [hrange_top, finrank_top, Module.finrank_self, hcn] at hrk
      change 1 + Module.finrank ℂ H = n at hrk
      omega
    let L_H : Gr (n - 1) n := ⟨H, hH_fin⟩
    have hGr := Catlin.Cited.grassmannian.2.2.2.2.1 (s := n + 1 - n) (l := n - 1) L_H (by omega)
    let U : Set (Gr (n + 1 - n) n) :=
      {S : Gr (n + 1 - n) n |
        Module.finrank ℂ ↥(S.subspace ⊓ L_H.subspace) = n + 1 - n + (n - 1) - n}
    have hUo : IsOpen U := hGr.1
    have hUd : Dense U := hGr.2.1
    have hU_val : ∀ S ∈ U, sliceContact h.repFn ⊤ S = 1 := by
      intro S hSU
      have hzero_dim : Module.finrank ℂ ↥(S.subspace ⊓ H) = 0 := by
        have hmem :
            Module.finrank ℂ ↥(S.subspace ⊓ L_H.subspace) = n + 1 - n + (n - 1) - n := hSU
        have hzero : n + 1 - n + (n - 1) - n = 0 := by omega
        rw [hzero] at hmem
        exact hmem
      have hinf_bot : S.subspace ⊓ H = ⊥ := Submodule.finrank_eq_zero.mp hzero_dim
      have hnot_le : ¬ S.subspace ≤ H := by
        intro hle
        have heq : S.subspace ⊓ H = S.subspace := inf_of_le_left hle
        rw [heq] at hinf_bot
        have hrank := congrArg (fun M : Submodule ℂ (Cn n) => Module.finrank ℂ M) hinf_bot
        rw [S.finrank_eq, finrank_bot] at hrank
        omega
      rw [SetLike.not_le_iff_exists] at hnot_le
      obtain ⟨w, hwS, hwH⟩ := hnot_le
      have hdw : dAt h.repFn 0 w ≠ 0 := hwH
      let L : Gr 1 n := ⟨S.subspace, by rw [S.finrank_eq]; omega⟩
      rw [sliceContact_of_inter_eq_line h.repFn L (top_inf_eq _)]
      exact componentContact_line_eq_one_of_dAt_ne_zero
        (repFn_zero_of_mem_maxIdeal (hI hh)) hwS hdw
    have hgen : HasGenericValueOn {S : Gr (n + 1 - n) n | admissiblePlane (⊤ : SetGerm0 n) S}
        (sliceContact h.repFn ⊤) 1 :=
      ⟨U, hUo, hUd, fun S _ => admissiblePlane_top_self S, hU_val⟩
    rw [varietyContact_eq_of_hasGenericValueOn hn hgen]
  exact ⟨step1, step2⟩

end Catlin.C87.W6
