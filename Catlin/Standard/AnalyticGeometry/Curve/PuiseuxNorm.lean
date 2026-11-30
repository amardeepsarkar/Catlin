import Catlin.Standard.AnalyticGeometry.Curve.IrredCurveCover

/-!
# Catlin.Standard.AnalyticGeometry.Curve.PuiseuxNorm

Puiseux uniformization `β : Δ_1 → repC` with `IsHomeoNhdOfZero repC β` for an irreducible
`1`-dimensional analytic germ `C` at `0 ∈ ℂⁿ`, via cyclic punctured-disc covering classification
(`CoveringPunctured.coveringPunctured_ball_connected`), Riemann removable singularity
(`Standard.Holomorphic.RiemannExtension`), and compact-to-T2 bicontinuity.

Supporting infrastructure for `pf-p10-curve-puiseux` and `CurveDecompAB`.

## Main declarations

* `isHomeoNhdOfZero_of_holo_injOn_closedBall`: compact-disc injectivity yields `IsHomeoNhdOfZero`.
* `puiseux_riemannExt_on_punctured_disc`: covering trivialization over `Δ*_{r₀}` extended across
  `0` and rescaled to `disc 1`.
* `irred_curve_puiseux_norm` (target of `pf-p10-curve-puiseux`).
* `isCurveNormalization_of_irred_curve`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology BigOperators
open Catlin Catlin.C87.W6 Catlin.Standard.Holomorphic
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.CoveringPunctured
open Catlin.Standard.AnalyticGeometry.CurveGerm
open Catlin.Standard.AnalyticGeometry.Curve.IrredCurveCover

namespace Catlin.Standard.AnalyticGeometry.Curve.PuiseuxNorm

/-! ### 1. Compact-disc bicontinuity helper -/

/-- A map `β : ℂ → ℂⁿ` continuous and injective on the closed unit disc `closedBall 0 1` with
`β '' disc 1 = R` satisfies `IsHomeoNhdOfZero R β`. -/
theorem isHomeoNhdOfZero_of_holo_injOn_closedBall {n : ℕ} {R : Set (Cn n)} {β : ℂ → Cn n}
    (hcont : ContinuousOn β (Metric.closedBall (0 : ℂ) 1))
    (hinj : Set.InjOn β (Metric.closedBall (0 : ℂ) 1))
    (himg : β '' disc 1 = R) :
    IsHomeoNhdOfZero R β := by
  have hinj_disc : Set.InjOn β (disc 1) := hinj.mono Metric.ball_subset_closedBall
  have hcont_disc : ContinuousOn β (disc 1) := hcont.mono Metric.ball_subset_closedBall
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let fK : K → (β '' K) := fun z => ⟨β z.1, ⟨z.1, z.2, rfl⟩⟩
  have hfK_cont : Continuous fK :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
  have hfK_bij : Function.Bijective fK := by
    constructor
    · intro z₁ z₂ heq
      exact Subtype.ext (hinj z₁.2 z₂.2 (congrArg Subtype.val heq))
    · rintro ⟨_, ζ, hζ, rfl⟩
      exact ⟨⟨ζ, hζ⟩, rfl⟩
  let eqvK : K ≃ (β '' K) := Equiv.ofBijective fK hfK_bij
  let eK : K ≃ₜ (β '' K) := hfK_cont.homeoOfEquivCompactToT2 (f := eqvK)
  let inc : (β '' disc 1) → (β '' K) := fun z =>
    ⟨z.1, Set.image_mono Metric.ball_subset_closedBall z.2⟩
  have hinc_cont : Continuous inc := continuous_subtype_val.subtype_mk _
  let gInv : (β '' disc 1) → ℂ := fun z => (eK.symm (inc z)).1
  have hgInv_cont : Continuous gInv :=
    continuous_subtype_val.comp (eK.symm.continuous.comp hinc_cont)
  have hgInv_eq : (β '' disc 1).domRestrict (Function.invFunOn β (disc 1)) = gInv := by
    funext z
    obtain ⟨ζ, hζ, hζeq⟩ := z.2
    have hleft : Function.invFunOn β (disc 1) z.1 = ζ := by
      rw [← hζeq]
      exact hinj_disc.bijOn_image.invOn_invFunOn.1 hζ
    have heK_apply : eK ⟨ζ, Metric.ball_subset_closedBall hζ⟩ = inc z :=
      Subtype.ext hζeq
    have heK_symm : eK.symm (inc z) = ⟨ζ, Metric.ball_subset_closedBall hζ⟩ :=
      eK.symm_apply_eq.mpr heK_apply.symm
    change Function.invFunOn β (disc 1) z.1 = (eK.symm (inc z)).1
    rw [hleft, heK_symm]
  have hcont_inv : ContinuousOn (Function.invFunOn β (disc 1)) (β '' disc 1) :=
    continuousOn_iff_continuous_domRestrict.mpr (by rw [hgInv_eq]; exact hgInv_cont)
  refine ⟨hinj_disc, hcont_disc, hcont_inv, himg.subset, Set.univ, isOpen_univ,
    Set.mem_univ 0, ?_⟩
  rw [himg]
  exact Set.inter_subset_left

/-! ### 2. Covering trivialization and Riemann extension across `0` -/

private noncomputable def lineC1' : ℂ →L[ℂ] Cn 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => Cn.mk fun _ : Fin 1 => t
      map_add' := fun _ _ => by apply Cn.ext; intro i; fin_cases i; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro i; fin_cases i; simp }

private theorem lineC1'_apply_zero (t : ℂ) : (lineC1' t : Cn 1) 0 = t := rfl

private theorem lineC1'_proj_zero (w : Cn 1) : lineC1' (w 0) = w := by
  apply Cn.ext
  intro i
  fin_cases i
  rfl

private theorem norm_cn1_eq_abs_zero' (w : Cn 1) : ‖w‖ = ‖w 0‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg w) (norm_nonneg (w 0)), PiLp.norm_sq_eq_of_L2]
  simp

private theorem exists_norm_lt_of_proper_fiber0' {n : ℕ}
    {r₀ : ℝ} (hr₀ : 0 < r₀) {r'' : Fin (n - 1) → ℝ}
    {repV : Set (Cn n)} (hsub : repV ⊆ cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r''))
    (hFiber0 : repV ∩ {z : Cn n | projFirst 1 z = 0} = {(0 : Cn n)})
    (hProper : IsProperMap
      (fun x : {z ∈ repV | projFirst 1 z ∈ polydisc (fun _ : Fin 1 => r₀)} =>
        (⟨projFirst 1 x.1, x.2.2⟩ : polydisc (fun _ : Fin 1 => r₀))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∀ z ∈ repV, ‖(projFirst 1 z : Cn 1) 0‖ < s → ‖z‖ < ε := by
  let U' : Set (Cn 1) := polydisc (fun _ : Fin 1 => r₀)
  let V_cyl : Set (Cn n) := {z ∈ repV | projFirst 1 z ∈ U'}
  let π_C : V_cyl → U' := fun x => ⟨projFirst 1 x.1, x.2.2⟩
  let F : Set V_cyl := {x : V_cyl | ε ≤ ‖x.1‖}
  have hF_closed : IsClosed F :=
    isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  have hπF_closed : IsClosed (π_C '' F) := hProper.isClosedMap F hF_closed
  let zeroU' : U' := ⟨0, zero_mem_polydisc (fun _ => hr₀)⟩
  have hzero_not : zeroU' ∉ π_C '' F := by
    rintro ⟨⟨x, hx_rep, _⟩, hxF, hx_eq⟩
    have hx_pf : projFirst 1 x = 0 := congrArg Subtype.val hx_eq
    have hx_mem : x ∈ repV ∩ {z : Cn n | projFirst 1 z = 0} := ⟨hx_rep, hx_pf⟩
    rw [hFiber0, Set.mem_singleton_iff] at hx_mem
    have hnorm0 : ‖x‖ = 0 := by rw [hx_mem, norm_zero]
    have hle : ε ≤ ‖x‖ := hxF
    linarith
  obtain ⟨s, hs_pos, hs_ball⟩ := Metric.isOpen_iff.mp hπF_closed.isOpen_compl zeroU' hzero_not
  refine ⟨s, hs_pos, fun z hz_rep hz_lt => ?_⟩
  have hz_U' : projFirst 1 z ∈ U' := (hsub hz_rep).1
  have hz_dist : (⟨projFirst 1 z, hz_U'⟩ : U') ∈ Metric.ball zeroU' s := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_cn1_eq_abs_zero']
    exact hz_lt
  have hnot_in : (⟨projFirst 1 z, hz_U'⟩ : U') ∉ π_C '' F := hs_ball hz_dist
  by_contra hnot
  have hge : ε ≤ ‖z‖ := not_lt.mp hnot
  exact hnot_in ⟨⟨z, hz_rep, hz_U'⟩, hge, rfl⟩

/-- Trivialize a connected `μ`-sheeted holomorphic covering over `puncturedDisc r₀` via
`ζ ↦ ζ^μ`, extend across `0` by `RiemannExtension`, and rescale to `disc 1`. -/
theorem puiseux_riemannExt_on_punctured_disc {n μ : ℕ} (_hn : 1 ≤ n) (hμ : 1 ≤ μ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {r'' : Fin (n - 1) → ℝ} (hr'' : ∀ j, 0 < r'' j)
    {repC' : Set (Cn n)}
    (hsub : repC' ⊆ cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r''))
    (h0repC' : (0 : Cn n) ∈ repC')
    (hProper : IsProperMap
      (fun x : {z ∈ repC' | projFirst 1 z ∈ polydisc (fun _ : Fin 1 => r₀)} =>
        (⟨projFirst 1 x.1, x.2.2⟩ : polydisc (fun _ : Fin 1 => r₀))))
    (hFiber0 : repC' ∩ {z : Cn n | projFirst 1 z = 0} = {(0 : Cn n)})
    (hConn : IsConnected {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀})
    (hCov : IsCoveringMap
      (fun x : {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀} =>
        (⟨((0 : Cn 0), (projFirst 1 x.1 : Cn 1) 0),
          ⟨Metric.mem_ball_self one_pos, x.2.2⟩⟩ :
          Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀)))
    (hCard : ∀ b : (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀),
      ((fun x : {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀} =>
        (⟨((0 : Cn 0), (projFirst 1 x.1 : Cn 1) 0),
          ⟨Metric.mem_ball_self one_pos, x.2.2⟩⟩ :
          Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀)) ⁻¹' {b}).Finite ∧
      Nat.card ((fun x : {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀} =>
        (⟨((0 : Cn 0), (projFirst 1 x.1 : Cn 1) 0),
          ⟨Metric.mem_ball_self one_pos, x.2.2⟩⟩ :
          Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀)) ⁻¹' {b}) = μ)
    (hLocal : ∀ t ∈ puncturedDisc r₀,
      ∃ N : Set ℂ, IsOpen N ∧ t ∈ N ∧ N ⊆ puncturedDisc r₀ ∧
        ∃ g : Fin μ → ℂ → Cn (n - 1),
          (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
          (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
          (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
          {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ N} =
            ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N,
              combineCoords (Cn.mk fun _ : Fin 1 => u) (g l u) = z}) :
    ∃ (r₁ : ℝ) (β₀ : ℂ → Cn n),
      0 < r₁ ∧ r₁ < r₀ ∧
      DifferentiableOn ℂ β₀ (disc 2) ∧
      β₀ 0 = 0 ∧
      Set.InjOn β₀ (Metric.closedBall (0 : ℂ) 1) ∧
      β₀ '' disc 1 = {z ∈ repC' | ‖(projFirst 1 z : Cn 1) 0‖ < r₁} := by
  classical
  let V_star : Set (Cn n) := {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀}
  have : ConnectedSpace V_star := isConnected_iff_connectedSpace.mp hConn
  let R₀ : ℝ := r₀ ^ ((1 : ℝ) / (μ : ℝ))
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos hr₀ _
  have hμ_ne : (μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR₀_pow : R₀ ^ μ = r₀ := by
    dsimp only [R₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le, one_div_mul_cancel hμ_ne, Real.rpow_one]
  obtain ⟨_, Θ, hΘ⟩ :=
    coveringPunctured_ball_connected (p := 0) (t₀ := (0 : Cn 0)) one_pos hr₀ (E := V_star) μ
      hCov hCard
  let G₀ : ℂ → Cn n := fun ζ =>
    if hζ : ζ ∈ puncturedDisc R₀ then
      (Θ ⟨((0 : Cn 0), ζ), ⟨Metric.mem_ball_self one_pos, hζ⟩⟩).1
    else 0
  have hG₀_mem : ∀ {ζ : ℂ}, ζ ∈ puncturedDisc R₀ → G₀ ζ ∈ V_star := by
    intro ζ hζ
    simp only [G₀, hζ, ↓reduceDIte]
    exact (Θ ⟨((0 : Cn 0), ζ), ⟨Metric.mem_ball_self one_pos, hζ⟩⟩).2
  have hG₀_pf : ∀ {ζ : ℂ}, ζ ∈ puncturedDisc R₀ → (projFirst 1 (G₀ ζ) : Cn 1) 0 = ζ ^ μ := by
    intro ζ hζ
    simp only [G₀, hζ, ↓reduceDIte]
    have h1 := congrArg Prod.snd (hΘ (0 : Cn 0) (Metric.mem_ball_self one_pos) ζ hζ)
    simpa using h1
  have hG₀_inj : Set.InjOn G₀ (puncturedDisc R₀) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have hΘ_eq : Θ ⟨((0 : Cn 0), ζ₁), ⟨Metric.mem_ball_self one_pos, hζ₁⟩⟩ =
        Θ ⟨((0 : Cn 0), ζ₂), ⟨Metric.mem_ball_self one_pos, hζ₂⟩⟩ := by
      apply Subtype.ext
      simpa [G₀, hζ₁, hζ₂] using heq
    have hp := congrArg (fun x : (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc R₀) => x.1.2)
      (Θ.injective hΘ_eq)
    exact hp
  have hG₀_surj : ∀ z ∈ V_star, ∃ ζ ∈ puncturedDisc R₀, G₀ ζ = z := by
    intro z hz
    let p := Θ.symm ⟨z, hz⟩
    have hp_eq : p = ⟨((0 : Cn 0), p.1.2), ⟨Metric.mem_ball_self one_pos, p.2.2⟩⟩ :=
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
    refine ⟨p.1.2, p.2.2, ?_⟩
    have hΘp : Θ ⟨((0 : Cn 0), p.1.2), ⟨Metric.mem_ball_self one_pos, p.2.2⟩⟩ = ⟨z, hz⟩ := by
      rw [← hp_eq]
      exact Θ.apply_symm_apply ⟨z, hz⟩
    have hG₀_val : G₀ p.1.2 =
        (Θ ⟨((0 : Cn 0), p.1.2), ⟨Metric.mem_ball_self one_pos, p.2.2⟩⟩).1 := by
      dsimp only [G₀]
      split_ifs with h
      · rfl
      · exact False.elim (h p.2.2)
    rw [hG₀_val]
    exact congrArg Subtype.val hΘp
  have hG₀_cont : ContinuousOn G₀ (puncturedDisc R₀) := by
    let g_pd : puncturedDisc R₀ → Cn n := fun ζ =>
      (Θ ⟨((0 : Cn 0), ζ.1), ⟨Metric.mem_ball_self one_pos, ζ.2⟩⟩).1
    have hg_cont : Continuous g_pd :=
      continuous_subtype_val.comp
        (Θ.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _))
    have heq : (puncturedDisc R₀).domRestrict G₀ = g_pd := by
      funext ζ
      change G₀ ζ.1 = g_pd ζ
      simp only [G₀, g_pd, ζ.2, ↓reduceDIte]
    exact continuousOn_iff_continuous_domRestrict.mpr (by rw [heq]; exact hg_cont)
  have hG₀_diff : DifferentiableOn ℂ G₀ (puncturedDisc R₀) := by
    intro ζ₀ hζ₀
    have ht₀_ball : ζ₀ ^ μ ∈ disc r₀ := by
      rw [disc, Metric.mem_ball, dist_zero_right, norm_pow, ← hR₀_pow]
      have hnorm_lt : ‖ζ₀‖ < R₀ := by simpa [disc, Metric.mem_ball, dist_zero_right] using hζ₀.1
      exact pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) (by omega)
    have ht₀_pd : ζ₀ ^ μ ∈ puncturedDisc r₀ := ⟨ht₀_ball, pow_ne_zero μ hζ₀.2⟩
    obtain ⟨N, hNo, ht₀N, _, g, hg_diff, _, hg_inj, hrep_eq⟩ := hLocal (ζ₀ ^ μ) ht₀_pd
    let O₀ : Set ℂ := puncturedDisc R₀ ∩ (fun ζ : ℂ => ζ ^ μ) ⁻¹' N
    have hO₀_open : IsOpen O₀ := (isOpen_puncturedDisc R₀).inter (hNo.preimage (continuous_pow μ))
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hO₀_open ζ₀ ⟨hζ₀, ht₀N⟩
    let O : Set ℂ := Metric.ball ζ₀ ε
    have hO_open : IsOpen O := Metric.isOpen_ball
    have hO_conn : IsConnected O :=
      ⟨⟨ζ₀, Metric.mem_ball_self hε_pos⟩, (convex_ball ζ₀ ε).isPreconnected⟩
    let φ : Fin μ → ℂ → Cn n := fun l ζ => combineCoords (lineC1' (ζ ^ μ)) (g l (ζ ^ μ))
    have hφ_diff : ∀ l : Fin μ, DifferentiableOn ℂ (φ l) O := by
      intro l
      have heq_φ : φ l = fun ζ =>
          combineCoordsLeftCLM n 1 (lineC1' (ζ ^ μ)) + combineCoordsRightCLM n 1 (g l (ζ ^ μ)) := by
        funext ζ
        exact combineCoords_eq_left_add_right _ _
      rw [heq_φ]
      have h1 : Differentiable ℂ (fun ζ : ℂ => combineCoordsLeftCLM n 1 (lineC1' (ζ ^ μ))) :=
        ((combineCoordsLeftCLM n 1).comp lineC1').differentiable.comp (differentiable_pow μ)
      have h2 : DifferentiableOn ℂ (fun ζ : ℂ => combineCoordsRightCLM n 1 (g l (ζ ^ μ))) O :=
        (combineCoordsRightCLM n 1).differentiable.comp_differentiableOn
          ((hg_diff l).comp (differentiable_pow μ).differentiableOn fun ζ hζ => (hε_sub hζ).2)
      exact h1.differentiableOn.add h2
    let A : Fin μ → Set ℂ := fun l => {ζ : ℂ | G₀ ζ = φ l ζ}
    have hA_closed : ∀ l : Fin μ, IsClosed {ζ : O | ζ.1 ∈ A l} := by
      intro l
      have hG₀_O : Continuous (O.domRestrict G₀) :=
        continuousOn_iff_continuous_domRestrict.mp (hG₀_cont.mono fun ζ hζ => (hε_sub hζ).1)
      have hφ_O : Continuous (O.domRestrict (φ l)) :=
        continuousOn_iff_continuous_domRestrict.mp (hφ_diff l).continuousOn
      exact isClosed_eq hG₀_O hφ_O
    have hA_disj : Pairwise fun l₁ l₂ : Fin μ => Disjoint (O ∩ A l₁) (O ∩ A l₂) := by
      intro l₁ l₂ hne
      rw [Set.disjoint_left]
      intro ζ h₁ h₂
      have h12 : φ l₁ ζ = φ l₂ ζ := h₁.2.symm.trans h₂.2
      have hpr := congrArg (projRest 1) h12
      dsimp only [φ] at hpr
      rw [projRest_combineCoords, projRest_combineCoords] at hpr
      exact hg_inj l₁ l₂ hne (ζ ^ μ) (hε_sub h₁.1).2 hpr
    have hA_cov : O ⊆ ⋃ l : Fin μ, A l := by
      intro ζ hζ
      have hζ_pd : ζ ∈ puncturedDisc R₀ := (hε_sub hζ).1
      have hζ_N : ζ ^ μ ∈ N := (hε_sub hζ).2
      have hmem_rep : G₀ ζ ∈ {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ N} :=
        ⟨(hG₀_mem hζ_pd).1, by rw [hG₀_pf hζ_pd]; exact hζ_N⟩
      rw [hrep_eq, Set.mem_iUnion] at hmem_rep
      obtain ⟨l, u, _, hul⟩ := hmem_rep
      have hu_eq : u = ζ ^ μ := by
        have hpf := congrArg (fun z : Cn n => (projFirst 1 z : Cn 1) 0) hul
        rw [projFirst_combineCoords _hn] at hpf
        change u = (projFirst 1 (G₀ ζ) : Cn 1) 0 at hpf
        rw [hG₀_pf hζ_pd] at hpf
        exact hpf
      refine Set.mem_iUnion.mpr ⟨l, ?_⟩
      change G₀ ζ = φ l ζ
      rw [← hul, hu_eq]
      rfl
    obtain ⟨l₀, hl₀_sub, _⟩ := exists_unique_of_closed_partition hO_conn hA_closed hA_disj hA_cov
    have hφ_at : DifferentiableAt ℂ (φ l₀) ζ₀ :=
      (hφ_diff l₀).differentiableAt (hO_open.mem_nhds (Metric.mem_ball_self hε_pos))
    have hev : G₀ =ᶠ[𝓝 ζ₀] φ l₀ :=
      Filter.eventually_of_mem (hO_open.mem_nhds (Metric.mem_ball_self hε_pos)) fun ζ hζ =>
        hl₀_sub hζ
    exact (hφ_at.congr_of_eventuallyEq hev).differentiableWithinAt
  let M₂ : ℝ := r₀ ^ 2 + ∑ j : Fin (n - 1), (r'' j) ^ 2
  have hM₂_nn : 0 ≤ M₂ :=
    add_nonneg (sq_nonneg r₀) (Finset.sum_nonneg fun j _ => sq_nonneg (r'' j))
  let C_bd : ℝ := Real.sqrt M₂
  have hC_bd_nn : 0 ≤ C_bd := Real.sqrt_nonneg M₂
  have hG₀_bdd : ∀ ζ ∈ puncturedDisc R₀, ‖G₀ ζ‖ ≤ C_bd := by
    intro ζ hζ
    have hcyl := hsub (hG₀_mem hζ).1
    have hpf_lt : ‖projFirst 1 (G₀ ζ)‖ < r₀ := by
      rw [norm_cn1_eq_abs_zero']
      exact hcyl.1 0
    have hpf_sq : ‖projFirst 1 (G₀ ζ)‖ ^ 2 ≤ r₀ ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) hr₀.le |>.mpr hpf_lt.le
    have hpr_sq : ‖projRest 1 (G₀ ζ)‖ ^ 2 ≤ ∑ j : Fin (n - 1), (r'' j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun j _ => ?_
      exact sq_le_sq₀ (norm_nonneg _) (hr'' j).le |>.mpr (hcyl.2 j).le
    have hsq : ‖G₀ ζ‖ ^ 2 ≤ C_bd ^ 2 := by
      rw [norm_sq_eq_projFirst_add_projRest _hn (G₀ ζ), Real.sq_sqrt hM₂_nn]
      exact add_le_add hpf_sq hpr_sq
    exact (sq_le_sq₀ (norm_nonneg _) hC_bd_nn).mp hsq
  let g_ext : ℂ × Cn 0 → Cn n := fun p => G₀ p.1
  have hg_ext_diff : DifferentiableOn ℂ g_ext ((Metric.ball (0 : ℂ) R₀ \ {0}) ×ˢ Set.univ) :=
    hG₀_diff.comp differentiable_fst.differentiableOn fun p hp => hp.1
  have hg_ext_bdd : ∃ C : ℝ, ∀ p ∈ (Metric.ball (0 : ℂ) R₀ \ {0}) ×ˢ (Set.univ : Set (Cn 0)),
      ‖g_ext p‖ ≤ C :=
    ⟨C_bd, fun p hp => hG₀_bdd p.1 hp.1⟩
  have hriem := differentiableOn_riemannExt_of_bdd isOpen_univ hg_ext_diff hg_ext_bdd
  let G : ℂ → Cn n := fun ζ => riemannExt g_ext (ζ, (0 : Cn 0))
  have hG_diff : DifferentiableOn ℂ G (disc R₀) :=
    hriem.comp (differentiable_id.prodMk (differentiable_const (0 : Cn 0))).differentiableOn
      fun ζ hζ => ⟨hζ, trivial⟩
  have hG_eq_punct : ∀ {ζ : ℂ}, ζ ∈ puncturedDisc R₀ → G ζ = G₀ ζ := fun {ζ} hζ =>
    riemannExt_eq_of_ne g_ext hζ.2
  have hG_zero : G 0 = 0 := by
    have hcont : ContinuousAt G 0 :=
      hG_diff.continuousOn.continuousAt ((isOpen_disc R₀).mem_nhds (zero_mem_disc.mpr hR₀_pos))
    have ht1 : Filter.Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 (G 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 (0 : Cn n)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨s, hs_pos, hs_prop⟩ :=
        exists_norm_lt_of_proper_fiber0' hr₀ hsub hFiber0 hProper hε
      let δs : ℝ := min R₀ (s ^ ((1 : ℝ) / (μ : ℝ)))
      have hδs_pos : 0 < δs := lt_min hR₀_pos (Real.rpow_pos_of_pos hs_pos _)
      rw [eventually_nhdsWithin_iff]
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hδs_pos) fun ζ hζ hζ_ne => ?_
      have hζ_pd : ζ ∈ puncturedDisc R₀ :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hζ, hζ_ne⟩
      have hζ_s : ‖ζ‖ < s ^ ((1 : ℝ) / (μ : ℝ)) := by
        simpa [Metric.mem_ball, dist_zero_right] using
          Metric.ball_subset_ball (min_le_right _ _) hζ
      have hs_pow : (s ^ ((1 : ℝ) / (μ : ℝ))) ^ μ = s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le, one_div_mul_cancel hμ_ne, Real.rpow_one]
      have hpf_lt : ‖(projFirst 1 (G₀ ζ) : Cn 1) 0‖ < s := by
        rw [hG₀_pf hζ_pd, norm_pow, ← hs_pow]
        exact pow_lt_pow_left₀ hζ_s (norm_nonneg _) (by omega)
      rw [hG_eq_punct hζ_pd, dist_zero_right]
      exact hs_prop (G₀ ζ) (hG₀_mem hζ_pd).1 hpf_lt
    exact tendsto_nhds_unique ht1 ht2
  let R₁ : ℝ := R₀ / 2
  have hR₁_pos : 0 < R₁ := half_pos hR₀_pos
  have hR₁_lt : R₁ < R₀ := half_lt_self hR₀_pos
  let r₁ : ℝ := R₁ ^ μ
  have hr₁_pos : 0 < r₁ := pow_pos hR₁_pos μ
  have hr₁_lt : r₁ < r₀ := by
    dsimp only [r₁]
    rw [← hR₀_pow]
    exact pow_lt_pow_left₀ hR₁_lt hR₁_pos.le (by omega)
  let β₀ : ℂ → Cn n := fun t => G ((R₁ : ℂ) * t)
  have hβ₀_maps2 : Set.MapsTo (fun t : ℂ => (R₁ : ℂ) * t) (disc 2) (disc R₀) := by
    intro t ht
    rw [disc, Metric.mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]
    calc R₁ * ‖t‖ < R₁ * 2 := mul_lt_mul_of_pos_left ht hR₁_pos
      _ = R₀ := by dsimp [R₁]; ring
  have hβ₀_diff : DifferentiableOn ℂ β₀ (disc 2) :=
    hG_diff.comp ((differentiable_const (R₁ : ℂ)).mul differentiable_id).differentiableOn
      hβ₀_maps2
  have hβ₀_zero : β₀ 0 = 0 := by simp [β₀, hG_zero]
  have hβ₀_inj : Set.InjOn β₀ (Metric.closedBall (0 : ℂ) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hR₁_ne : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁_pos.ne'
    have ht_lt : ∀ t ∈ Metric.closedBall (0 : ℂ) 1, (R₁ : ℂ) * t ∈ disc R₀ := fun t ht =>
      hβ₀_maps2 (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) ht)
    have hpf_G : ∀ {ζ : ℂ}, ζ ∈ disc R₀ → (projFirst 1 (G ζ) : Cn 1) 0 = ζ ^ μ := by
      intro ζ hζ
      by_cases hζ0 : ζ = 0
      · subst hζ0; simp [hG_zero, zero_pow (by omega : μ ≠ 0)]
      · rw [hG_eq_punct ⟨hζ, hζ0⟩, hG₀_pf ⟨hζ, hζ0⟩]
    have hpow_eq : ((R₁ : ℂ) * t₁) ^ μ = ((R₁ : ℂ) * t₂) ^ μ := by
      rw [← hpf_G (ht_lt t₁ ht₁), ← hpf_G (ht_lt t₂ ht₂)]
      exact congrArg (fun z : Cn n => (projFirst 1 z : Cn 1) 0) heq
    by_cases ht₁0 : t₁ = 0
    · subst ht₁0
      have h0 : ((R₁ : ℂ) * t₂) ^ μ = 0 := by simpa [zero_pow (by omega : μ ≠ 0)] using hpow_eq.symm
      by_contra ht₂0
      exact pow_ne_zero μ (mul_ne_zero hR₁_ne (Ne.symm ht₂0)) h0
    · have ht₂0 : t₂ ≠ 0 := by
        intro h0
        have h0' : ((R₁ : ℂ) * t₁) ^ μ = 0 := by
          simpa [h0, zero_pow (by omega : μ ≠ 0)] using hpow_eq
        exact pow_ne_zero μ (mul_ne_zero hR₁_ne ht₁0) h0'
      have hpd₁ : (R₁ : ℂ) * t₁ ∈ puncturedDisc R₀ := ⟨ht_lt t₁ ht₁, mul_ne_zero hR₁_ne ht₁0⟩
      have hpd₂ : (R₁ : ℂ) * t₂ ∈ puncturedDisc R₀ := ⟨ht_lt t₂ ht₂, mul_ne_zero hR₁_ne ht₂0⟩
      have hG₀_eq : G₀ ((R₁ : ℂ) * t₁) = G₀ ((R₁ : ℂ) * t₂) := by
        change G ((R₁ : ℂ) * t₁) = G ((R₁ : ℂ) * t₂) at heq
        rwa [hG_eq_punct hpd₁, hG_eq_punct hpd₂] at heq
      exact mul_left_cancel₀ hR₁_ne (hG₀_inj hpd₁ hpd₂ hG₀_eq)
  have hβ₀_img : β₀ '' disc 1 = {z ∈ repC' | ‖(projFirst 1 z : Cn 1) 0‖ < r₁} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases ht0 : t = 0
      · subst ht0
        simp only [β₀, mul_zero, hG_zero, Set.mem_ofPred_eq, map_zero, PiLp.zero_apply, norm_zero]
        exact ⟨h0repC', hr₁_pos⟩
      · have hRt_pd : (R₁ : ℂ) * t ∈ puncturedDisc R₀ := by
          refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr hR₁_pos.ne') ht0⟩
          rw [disc, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hR₁_pos.le]
          have ht_lt : ‖t‖ < 1 := by simpa [disc, Metric.mem_ball, dist_zero_right] using ht
          calc R₁ * ‖t‖ < R₁ * 1 := mul_lt_mul_of_pos_left ht_lt hR₁_pos
            _ < R₀ := by linarith
        refine ⟨?_, ?_⟩
        · dsimp only [β₀]
          rw [hG_eq_punct hRt_pd]
          exact (hG₀_mem hRt_pd).1
        · dsimp only [β₀]
          rw [hG_eq_punct hRt_pd, hG₀_pf hRt_pd, norm_pow, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hR₁_pos.le, mul_pow]
          have ht_lt : ‖t‖ < 1 := by simpa [disc, Metric.mem_ball, dist_zero_right] using ht
          have ht_pow : ‖t‖ ^ μ < 1 := by
            simpa using pow_lt_pow_left₀ ht_lt (norm_nonneg t) (by omega)
          calc R₁ ^ μ * ‖t‖ ^ μ < R₁ ^ μ * 1 := mul_lt_mul_of_pos_left ht_pow hr₁_pos
            _ = r₁ := mul_one _
    · rintro ⟨hz_rep, hz_lt⟩
      by_cases hpf0 : (projFirst 1 z : Cn 1) 0 = 0
      · have hpf : projFirst 1 z = 0 := by
          rw [← lineC1'_proj_zero (projFirst 1 z), hpf0, map_zero]
        have hz0 : z ∈ ({(0 : Cn n)} : Set (Cn n)) := hFiber0 ▸ ⟨hz_rep, hpf⟩
        rw [Set.mem_singleton_iff] at hz0
        exact ⟨0, zero_mem_disc.mpr zero_lt_one, by rw [hz0, hβ₀_zero]⟩
      · have hpf_pd : (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀ :=
          ⟨by simpa [disc, Metric.mem_ball, dist_zero_right] using hz_lt.trans hr₁_lt, hpf0⟩
        obtain ⟨ζ, hζ_pd, hG₀ζ⟩ := hG₀_surj z ⟨hz_rep, hpf_pd⟩
        have hζ_pow_lt : ‖ζ‖ ^ μ < R₁ ^ μ := by
          rw [← norm_pow, ← hG₀_pf hζ_pd, hG₀ζ]
          exact hz_lt
        have hζ_lt : ‖ζ‖ < R₁ := lt_of_pow_lt_pow_left₀ μ hR₁_pos.le hζ_pow_lt
        let t : ℂ := ζ / (R₁ : ℂ)
        have ht_disc : t ∈ disc 1 := by
          rw [disc, Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hR₁_pos.le]
          exact (div_lt_one hR₁_pos).mpr hζ_lt
        refine ⟨t, ht_disc, ?_⟩
        dsimp only [β₀, t]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR₁_pos.ne'), hG_eq_punct hζ_pd, hG₀ζ]
  exact ⟨r₁, β₀, hr₁_pos, hr₁_lt, hβ₀_diff, hβ₀_zero, hβ₀_inj, hβ₀_img⟩

/-! ### 3. Main Puiseux normalization theorem for irreducible `1`-dimensional germs -/

/-- Puiseux normalization (`pf-p10-curve-puiseux` target): every irreducible `1`-dimensional
analytic germ `C` at `0 ∈ ℂⁿ` admits a representative `R = β '' disc 1` and holomorphic
homeomorphism `β : disc 1 → R` with `β 0 = 0`. -/
theorem irred_curve_puiseux_norm {n : ℕ} {C : SetGerm0 n}
    (hC : C.IsIrreducibleAnalyticGerm) (hCdim : C.dimWithBot = (1 : WithBot ℕ)) :
    ∃ (R : Set (Cn n)) (β : ℂ → Cn n),
      SetGerm.ofSet R = C ∧
      DifferentiableOn ℂ β (disc 1) ∧
      β 0 = 0 ∧
      β '' disc 1 = R ∧
      IsHomeoNhdOfZero R β := by
  obtain ⟨A, r₀, r'', repC', μ, hn1, hr₀, hr'', hsub, _, hGerm, h0repC', hμ,
      hProper, hFiber0, hConn, hCov, hCard, hLocal⟩ :=
    irred_curve_connected_cover hC hCdim
  obtain ⟨r₁, β₀, hr₁_pos, _, hβ₀_diff, hβ₀_0, hβ₀_inj, hβ₀_img⟩ :=
    puiseux_riemannExt_on_punctured_disc hn1 hμ hr₀ hr'' hsub h0repC'
      hProper hFiber0 hConn hCov hCard hLocal
  let R' : Set (Cn n) := {z ∈ repC' | ‖(projFirst 1 z : Cn 1) 0‖ < r₁}
  let R : Set (Cn n) := A.symm '' R'
  let β : ℂ → Cn n := fun t => A.symm (β₀ t)
  have hR'_germ : SetGerm.ofSet R' = C.mapCLE A := by
    let W₁ : Set (Cn n) := {z : Cn n | ‖(projFirst 1 z : Cn 1) 0‖ < r₁}
    have hW₁_open : IsOpen W₁ :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp (projFirst 1)).continuous.norm
        continuous_const
    have h0_W₁ : (0 : Cn n) ∈ W₁ := by simpa [W₁] using hr₁_pos
    have hR'_eq_rep : (SetGerm.ofSet R' : SetGerm0 n) = SetGerm.ofSet repC' := by
      rw [SetGerm.ofSet_eq_iff_nhd]
      refine ⟨W₁, hW₁_open, h0_W₁, ?_⟩
      ext z
      simp only [R', W₁, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    exact hR'_eq_rep.trans hGerm
  have hR_germ : SetGerm.ofSet R = C := by
    have h1 : SetGerm.ofSet R = (SetGerm.ofSet R').mapCLE A.symm := rfl
    rw [h1, hR'_germ]
    induction C using Quotient.inductionOn' with
    | h X =>
      change SetGerm.ofSet (A.symm '' (A '' X)) = SetGerm.ofSet X
      congr 1
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        simpa using hx
      · intro hx
        exact ⟨A z, ⟨z, hx, rfl⟩, A.symm_apply_apply z⟩
  have hβ_diff2 : DifferentiableOn ℂ β (disc 2) :=
    A.symm.differentiable.comp_differentiableOn hβ₀_diff
  have hβ_diff : DifferentiableOn ℂ β (disc 1) :=
    hβ_diff2.mono (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))
  have hβ_cont_cl : ContinuousOn β (Metric.closedBall (0 : ℂ) 1) :=
    hβ_diff2.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  have hβ_zero : β 0 = 0 := by simp [β, hβ₀_0]
  have hβ_inj : Set.InjOn β (Metric.closedBall (0 : ℂ) 1) := fun t₁ ht₁ t₂ ht₂ heq =>
    hβ₀_inj ht₁ ht₂ (A.symm.injective heq)
  have hβ_img : β '' disc 1 = R := by
    change (A.symm ∘ β₀) '' disc 1 = A.symm '' R'
    rw [Set.image_comp, hβ₀_img]
  exact ⟨R, β, hR_germ, hβ_diff, hβ_zero, hβ_img,
    isHomeoNhdOfZero_of_holo_injOn_closedBall hβ_cont_cl hβ_inj hβ_img⟩

/-- Bundled `IsCurveNormalization C β` corollary of `irred_curve_puiseux_norm`. -/
theorem isCurveNormalization_of_irred_curve {n : ℕ} {C : SetGerm0 n}
    (hC : C.IsIrreducibleAnalyticGerm) (hCdim : C.dimWithBot = (1 : WithBot ℕ)) :
    ∃ β : ℂ → Cn n, IsCurveNormalization C β := by
  obtain ⟨R, β, hRC, hdiff, h0, _, hhomeo⟩ := irred_curve_puiseux_norm hC hCdim
  exact ⟨β, hdiff, h0, R, hRC, hhomeo⟩

end Catlin.Standard.AnalyticGeometry.Curve.PuiseuxNorm
