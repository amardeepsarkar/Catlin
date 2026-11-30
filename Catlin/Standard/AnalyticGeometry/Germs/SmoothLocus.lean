import Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Holomorphic.RiemannExtension

/-!
# Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus

Multivariable Riemann removable singularity across `{d = 0}`, finite-fibre constant-rank
dichotomy, dense `q`-dimensional complex manifold locus of `Z(p)`, and dimension equality
`dimWithBot (Z(p)) = D.q`.

Supporting infrastructure for `pf-p10-germs-smoothLocus`, `IrredDecomp`, `DimDrop`, and
`Cover.PrimeCover`.

## Main declarations

* `exists_holo_extension_of_bdd_compl_zero_set`: multivariable Riemann extension across a proper
  holomorphic hypersurface `{d = 0}`.
* `exists_open_image_or_infinite_fibre_of_holo`: constant-rank / finite-fibre open image lemma.
* `prime_germ_smooth_locus_dim` (target of `pf-p10-germs-smoothLocus`).
* `dimWithBot_idealZeroGerm_of_primeParam`, `isComplexManifoldAt_dense_of_isIrreducible`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6 Catlin.Standard.Holomorphic
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz

namespace Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus

/-! ### 1. Multivariable Riemann removable singularity -/

private theorem holo_extend_finset_compl_of_bdd {U₀ : Set ℂ} (hU₀ : IsOpen U₀)
    (S : Finset ℂ) (hSU : ∀ s ∈ S, s ∈ U₀) {g : ℂ → ℂ} {C : ℝ}
    (hg : DifferentiableOn ℂ g (U₀ \ (S : Set ℂ)))
    (hbdd : ∀ t ∈ U₀ \ (S : Set ℂ), ‖g t‖ ≤ C) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U₀ ∧ Set.EqOn G g (U₀ \ (S : Set ℂ)) := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨g, ?_, fun _ _ => rfl⟩
    simpa using hg
  | @insert s S' hs ih =>
    let U₁ : Set ℂ := U₀ \ (S' : Set ℂ)
    have hU₁_open : IsOpen U₁ := hU₀.sdiff S'.finite_toSet.isClosed
    have hs_mem : s ∈ U₁ := ⟨hSU s (Finset.mem_insert_self s S'), by simpa [Finset.mem_coe] using hs⟩
    have hdiff_eq : U₁ \ {s} = U₀ \ ((insert s S' : Finset ℂ) : Set ℂ) := by
      ext t
      simp only [U₁, Set.mem_sdiff, Set.mem_singleton_iff, Finset.coe_insert, Set.mem_insert_iff,
        not_or]
      tauto
    have hBdd : BddAbove (norm ∘ g '' (U₁ \ {s})) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [hdiff_eq] at ht
      exact hbdd t ht
    let g₁ : ℂ → ℂ := Function.update g s (Filter.limUnder (𝓝[≠] s) g)
    have hg_u₁ : DifferentiableOn ℂ g (U₁ \ {s}) := by rwa [hdiff_eq]
    have hg₁ : DifferentiableOn ℂ g₁ U₁ :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (hU₁_open.mem_nhds hs_mem)
        hg_u₁ hBdd
    have hbdd₁ : ∀ t ∈ U₁, ‖g₁ t‖ ≤ C := by
      intro t ht
      by_cases hts : t = s
      · subst hts
        have hcont : ContinuousAt (fun w => ‖g₁ w‖) t :=
          (hg₁.differentiableAt (hU₁_open.mem_nhds hs_mem)).continuousAt.norm
        have htend : Filter.Tendsto (fun w => ‖g₁ w‖) (𝓝[≠] t) (𝓝 ‖g₁ t‖) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ w in 𝓝[≠] t, ‖g₁ w‖ ≤ C := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [hU₁_open.mem_nhds hs_mem] with w hwU₁ hne
          have hmem : w ∈ U₀ \ ((insert t S' : Finset ℂ) : Set ℂ) := by
            rw [← hdiff_eq]
            exact ⟨hwU₁, hne⟩
          have hupd : g₁ w = g w := Function.update_of_ne hne _ g
          rw [hupd]
          exact hbdd w hmem
        exact le_of_tendsto htend hev
      · have hmem : t ∈ U₀ \ ((insert s S' : Finset ℂ) : Set ℂ) := by
          rw [← hdiff_eq]
          exact ⟨ht, hts⟩
        have hupd : g₁ t = g t := Function.update_of_ne hts _ g
        rw [hupd]
        exact hbdd t hmem
    obtain ⟨G, hG_diff, hG_eq⟩ :=
      ih (fun x hx => hSU x (Finset.mem_insert_of_mem hx)) hg₁ hbdd₁
    refine ⟨G, hG_diff, fun t ht => ?_⟩
    rw [← hdiff_eq] at ht
    have hupd : g₁ t = g t := Function.update_of_ne ht.2 _ g
    exact (hG_eq ht.1).trans hupd

private theorem finite_zeros_closedBall_of_holo {R₁ R₂ : ℝ} (_hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) R₂))
    (hψ_ne : ∃ t ∈ Metric.ball (0 : ℂ) R₂, ψ t ≠ 0) :
    {t ∈ Metric.closedBall (0 : ℂ) R₁ | ψ t = 0}.Finite := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R₁
  let S : Set ℂ := {t ∈ K | ψ t = 0}
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) R₂ := Metric.closedBall_subset_ball hR₁₂
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R₁
  have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) R₂) :=
    hψ.analyticOnNhd Metric.isOpen_ball
  have hS_cpt : IsCompact S := by
    have hcont_K : Continuous (fun t : K => ψ t.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hψ.continuousOn.mono hK_sub)
    have hcl_sub : IsClosed ((Subtype.val : K → ℂ) ⁻¹' S) := by
      have heq : ((Subtype.val : K → ℂ) ⁻¹' S) = (fun t : K => ψ t.1) ⁻¹' {0} := by
        ext ⟨t, ht⟩
        simp [S]
      rw [heq]
      exact isClosed_singleton.preimage hcont_K
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
    have himg : Subtype.val '' ((Subtype.val : K → ℂ) ⁻¹' S) = S := by
      ext t
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right, S, Set.mem_ofPred_eq]
      tauto
    rw [← himg]
    exact hcl_sub.isCompact.image continuous_subtype_val
  have hS_iso : ∀ t ∈ S, ∃ V ∈ 𝓝 t, ∀ w ∈ V, w ∈ S → w = t := by
    intro t htS
    have ht_ball : t ∈ Metric.ball (0 : ℂ) R₂ := hK_sub htS.1
    rcases (hψ_an t ht_ball).eventually_eq_zero_or_eventually_ne_zero with hev0 | hne0
    · exfalso
      have hzero := hψ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) R₂).isPreconnected ht_ball hev0
      obtain ⟨t₁, ht₁_ball, ht₁_ne⟩ := hψ_ne
      exact ht₁_ne (hzero ht₁_ball)
    · rw [eventually_nhdsWithin_iff] at hne0
      refine ⟨{w | w ≠ t → ψ w ≠ 0}, hne0, fun w hw hwS => ?_⟩
      by_contra hne
      exact hw hne hwS.2
  let U_iso : ∀ t ∈ S, Set ℂ := fun t ht => Classical.choose (hS_iso t ht)
  have hU_nhds : ∀ t (ht : t ∈ S), U_iso t ht ∈ 𝓝 t :=
    fun t ht => (Classical.choose_spec (hS_iso t ht)).1
  obtain ⟨fin, hS_cov⟩ := hS_cpt.elim_nhds_subcover' U_iso hU_nhds
  refine (fin.finite_toSet.image Subtype.val).subset ?_
  intro w hwS
  obtain ⟨⟨t, htS⟩, ht_fin, hwU⟩ := Set.mem_iUnion₂.mp (hS_cov hwS)
  exact ⟨⟨t, htS⟩, ht_fin, ((Classical.choose_spec (hS_iso t htS)).2 w hwU hwS).symm⟩

theorem exists_holo_extension_of_bdd_compl_zero_set {q : ℕ} {U : Set (Cn q)}
    (hUo : IsOpen U) (hUconn : IsPreconnected U) {d f : Cn q → ℂ}
    (hd : DifferentiableOn ℂ d U) (hd_ne : ∃ z ∈ U, d z ≠ 0)
    (hf : DifferentiableOn ℂ f {z ∈ U | d z ≠ 0})
    (hbdd : ∀ a ∈ U, ∃ V ∈ 𝓝 a, ∃ C : ℝ, ∀ z ∈ V ∩ {z ∈ U | d z ≠ 0}, ‖f z‖ ≤ C) :
    ∃ F : Cn q → ℂ, DifferentiableOn ℂ F U ∧ Set.EqOn F f {z ∈ U | d z ≠ 0} := by
  classical
  have hlocal : ∀ a ∈ U, ∃ (ε : ℝ) (F_a : Cn q → ℂ),
      0 < ε ∧ Metric.ball a ε ⊆ U ∧
      DifferentiableOn ℂ F_a (Metric.ball a ε) ∧
      Set.EqOn F_a f (Metric.ball a ε ∩ {z ∈ U | d z ≠ 0}) := by
    intro a ha
    obtain ⟨V, hV_nhds, C, hC⟩ := hbdd a ha
    obtain ⟨V₀, hV₀_sub, hV₀_open, ha_V₀⟩ := mem_nhds_iff.mp hV_nhds
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp (hUo.inter hV₀_open) a ⟨ha, ha_V₀⟩
    have hR2_sub : Metric.ball a (R / 2) ⊆ U :=
      (Metric.ball_subset_ball (by linarith)).trans (hR_sub.trans Set.inter_subset_left)
    obtain ⟨w, hw_ball, hdw⟩ := differentiableOn_exists_ne_zero_of_open_subset
      hUo hUconn hd hd_ne Metric.isOpen_ball ⟨a, Metric.mem_ball_self (half_pos hR_pos)⟩ hR2_sub
    let v : Cn q := w - a
    have hv_norm : ‖v‖ < R / 2 := by
      simpa [v, Metric.mem_ball, dist_eq_norm] using hw_ball
    let line : ℂ → Cn q := fun t => a + t • v
    have hline_diff : Differentiable ℂ line :=
      (differentiable_const a).add (differentiable_id.smul_const v)
    have hline_maps : Set.MapsTo line (Metric.ball (0 : ℂ) 2) (Metric.ball a R) := by
      intro t ht
      have ht_lt : ‖t‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
      rw [Metric.mem_ball, dist_eq_norm, show line t - a = t • v by simp [line]]
      rw [norm_smul]
      calc ‖t‖ * ‖v‖ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right ht_lt.le (norm_nonneg _)
        _ < 2 * (R / 2) := mul_lt_mul_of_pos_left hv_norm two_pos
        _ = R := by ring
    have hd_line_diff : DifferentiableOn ℂ (d ∘ line) (Metric.ball (0 : ℂ) 2) :=
      hd.comp hline_diff.differentiableOn fun t ht => (hR_sub (hline_maps ht)).1
    have hd_line_an : AnalyticOnNhd ℂ (d ∘ line) (Metric.ball (0 : ℂ) 2) :=
      hd_line_diff.analyticOnNhd Metric.isOpen_ball
    have hne_nhds : ∀ᶠ t in 𝓝[≠] (0 : ℂ), d (line t) ≠ 0 := by
      rcases (hd_line_an 0 (Metric.mem_ball_self two_pos)).eventually_eq_zero_or_eventually_ne_zero
          with hev0 | hne0
      · exfalso
        have hzero := hd_line_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 2).isPreconnected (Metric.mem_ball_self two_pos) hev0
        have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
          simp [Metric.mem_ball, dist_zero_right]
        have h01 := hzero h1_mem
        have hline1 : line 1 = w := by simp [line, v]
        rw [Function.comp_apply, hline1] at h01
        exact hdw h01
      · exact hne0
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_nhds
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ne⟩ := hne_nhds
    let r₁ : ℝ := min (δ₀ / 2) (1 / 4)
    have hr₁_pos : 0 < r₁ := lt_min (half_pos hδ₀_pos) (by norm_num)
    have hr₁_lt_δ : r₁ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
    have hr₁_le_qtr : r₁ ≤ 1 / 4 := min_le_right _ _
    have hsph_ne : ∀ t ∈ Metric.sphere (0 : ℂ) r₁, d (a + t • v) ≠ 0 := by
      intro t ht
      have ht_norm : ‖t‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using ht
      have ht_ball : dist t 0 < δ₀ := by rw [dist_zero_right, ht_norm]; exact hr₁_lt_δ
      have ht_ne0 : t ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at ht_norm
        linarith
      exact hδ₀_ne ht_ball ht_ne0
    let Ω_sph : Set (ℂ × Cn q) := {p | p.2 + p.1 • v ∈ U ∧ d (p.2 + p.1 • v) ≠ 0}
    have hΩ_sph_open : IsOpen Ω_sph := by
      have hmap_cont : Continuous (fun p : ℂ × Cn q => p.2 + p.1 • v) :=
        continuous_snd.add (continuous_fst.smul continuous_const)
      have hU_reg_open : IsOpen {z ∈ U | d z ≠ 0} :=
        hd.continuousOn.isOpen_inter_preimage hUo isOpen_ne
      exact hU_reg_open.preimage hmap_cont
    have hball_cover : ∀ t : ℂ, ∃ η : ℝ, 0 < η ∧
        (t ∈ Metric.sphere (0 : ℂ) r₁ → Metric.ball t η ×ˢ Metric.ball a η ⊆ Ω_sph) := by
      intro t
      by_cases ht : t ∈ Metric.sphere (0 : ℂ) r₁
      · have hta_mem : (t, a) ∈ Ω_sph := by
          have ht_norm : ‖t‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using ht
          have ht_ball : t ∈ Metric.ball (0 : ℂ) 2 := by
            rw [Metric.mem_ball, dist_zero_right, ht_norm]
            linarith
          exact ⟨(hR_sub (hline_maps ht_ball)).1, hsph_ne t ht⟩
        obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hΩ_sph_open (t, a) hta_mem
        refine ⟨η, hη_pos, fun _ => ?_⟩
        rw [ball_prod_same]
        exact hη_sub
      · exact ⟨1, one_pos, fun h => False.elim (ht h)⟩
    choose η hη_pos hη_prop using hball_cover
    have hsph_cpt : IsCompact (Metric.sphere (0 : ℂ) r₁) := isCompact_sphere 0 r₁
    obtain ⟨s_set, hs_sub, hs_fin, hs_cov⟩ := hsph_cpt.elim_finite_subcover_image
      (fun t _ => Metric.isOpen_ball)
      (fun t ht => Set.mem_biUnion ht (Metric.mem_ball_self (hη_pos t)))
    let s : Finset ℂ := hs_fin.toFinset
    have hs_ne : s.Nonempty := by
      by_contra hempty
      have hr₁_sph : (r₁ : ℂ) ∈ Metric.sphere (0 : ℂ) r₁ := by simp [abs_of_pos hr₁_pos]
      have hcov := hs_cov hr₁_sph
      simp only [Set.mem_iUnion, exists_prop] at hcov
      rcases hcov with ⟨t, hts, _⟩
      exact hempty ⟨t, hs_fin.mem_toFinset.mpr hts⟩
    let Uζ : Set ℂ := ⋃ t ∈ s, Metric.ball t (η t)
    have hUζ_open : IsOpen Uζ :=
      isOpen_biUnion fun t _ => Metric.isOpen_ball
    have hsph_Uζ : Metric.sphere (0 : ℂ) r₁ ⊆ Uζ := by
      intro t ht
      have hcov := hs_cov ht
      simp only [Set.mem_iUnion, exists_prop] at hcov
      rcases hcov with ⟨w₀, hw₀, htw₀⟩
      exact Set.mem_biUnion (hs_fin.mem_toFinset.mpr hw₀) htw₀
    let ε₀ : ℝ := s.inf' hs_ne η
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun t _ => hη_pos t
    have hUζ_prod : Uζ ×ˢ Metric.ball a ε₀ ⊆ Ω_sph := by
      rintro ⟨t, z⟩ ⟨ht_Uζ, hz_ball⟩
      simp only [Uζ, Set.mem_iUnion, exists_prop] at ht_Uζ
      rcases ht_Uζ with ⟨t₀, ht₀_s, htt₀⟩
      have ht₀_sph : t₀ ∈ Metric.sphere (0 : ℂ) r₁ := hs_sub (hs_fin.mem_toFinset.mp ht₀_s)
      have hz_eta : z ∈ Metric.ball a (η t₀) :=
        Metric.ball_subset_ball (Finset.inf'_le η ht₀_s) hz_ball
      exact hη_prop t₀ ht₀_sph ⟨htt₀, hz_eta⟩
    let ε : ℝ := min ε₀ (R / 4)
    have hε_pos : 0 < ε := lt_min hε₀_pos (by linarith)
    have hball_ε_sub : Metric.ball a ε ⊆ U := by
      refine (Metric.ball_subset_ball (min_le_right _ _)).trans ?_
      exact (Metric.ball_subset_ball (by linarith)).trans (hR_sub.trans Set.inter_subset_left)
    let g : ℂ × Cn q → ℂ := fun p => f (p.2 + p.1 • v)
    have hg_diff : DifferentiableOn ℂ g (Uζ ×ˢ Metric.ball a ε) := by
      have hmap_diff : Differentiable ℂ (fun p : ℂ × Cn q => p.2 + p.1 • v) :=
        differentiable_snd.add (differentiable_fst.smul_const v)
      refine hf.comp hmap_diff.differentiableOn ?_
      intro p hp
      have hp' : p ∈ Uζ ×ˢ Metric.ball a ε₀ :=
        ⟨hp.1, Metric.ball_subset_ball (min_le_left _ _) hp.2⟩
      exact hUζ_prod hp'
    let F_hat : ℂ × Cn q → ℂ := fun p =>
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ w in C(0, r₁), (w - p.1)⁻¹ • g (w, p.2)
    have hci_holo : DifferentiableOn ℂ F_hat (Metric.ball (0 : ℂ) r₁ ×ˢ Metric.ball a ε) :=
      differentiableOn_cauchyCircleIntegral_param
        hUζ_open Metric.isOpen_ball hr₁_pos hsph_Uζ hg_diff
    let F_a : Cn q → ℂ := fun z => F_hat (0, z)
    have hF_a_diff : DifferentiableOn ℂ F_a (Metric.ball a ε) :=
      hci_holo.comp ((differentiable_const (0 : ℂ)).prodMk differentiable_id).differentiableOn
        fun z hz => ⟨Metric.mem_ball_self hr₁_pos, hz⟩
    refine ⟨ε, F_a, hε_pos, hball_ε_sub, hF_a_diff, ?_⟩
    intro z ⟨hz_ball, hz_U, hdz_ne⟩
    have hz_ball_R4 : ‖z - a‖ < R / 4 := by
      have := (Metric.mem_ball.mp hz_ball).trans_le (min_le_right _ _)
      rwa [dist_eq_norm] at this
    have hz_maps : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2 * r₁), z + t • v ∈ U ∩ V₀ := by
      intro t ht
      have ht_lt : ‖t‖ < 3 / 2 * r₁ := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have ht_lt1 : ‖t‖ < 1 := by linarith
      apply hR_sub
      rw [Metric.mem_ball, dist_eq_norm, show z + t • v - a = (z - a) + t • v by abel]
      calc ‖(z - a) + t • v‖ ≤ ‖z - a‖ + ‖t • v‖ := norm_add_le _ _
        _ = ‖z - a‖ + ‖t‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ ‖z - a‖ + 1 * ‖v‖ := add_le_add_right (mul_le_mul_of_nonneg_right ht_lt1.le (norm_nonneg _)) _
        _ < R / 4 + R / 2 := add_lt_add hz_ball_R4 (by simpa using hv_norm)
        _ < R := by linarith
    let ψ : ℂ → ℂ := fun t => d (z + t • v)
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) (3 / 2 * r₁)) := by
      have hl : Differentiable ℂ (fun t : ℂ => z + t • v) :=
        (differentiable_const z).add (differentiable_id.smul_const v)
      exact hd.comp hl.differentiableOn fun t ht => (hz_maps t ht).1
    have hψ_ne : ∃ t ∈ Metric.ball (0 : ℂ) (3 / 2 * r₁), ψ t ≠ 0 :=
      ⟨0, Metric.mem_ball_self (by positivity), by simpa [ψ] using hdz_ne⟩
    have hS_fin := finite_zeros_closedBall_of_holo
      (show (0 : ℝ) < 5 / 4 * r₁ by positivity) (by linarith) hψ_diff hψ_ne
    let U₀ : Set ℂ := Metric.ball (0 : ℂ) (5 / 4 * r₁)
    have hU₀_open : IsOpen U₀ := Metric.isOpen_ball
    let S : Finset ℂ := hS_fin.toFinset.filter (· ∈ U₀)
    have hSU : ∀ s ∈ S, s ∈ U₀ := fun s hs => (Finset.mem_filter.mp hs).2
    have hU₀_sub_32 : U₀ ⊆ Metric.ball (0 : ℂ) (3 / 2 * r₁) :=
      Metric.ball_subset_ball (by linarith)
    have hd_U₀_diff : ∀ t ∈ U₀ \ (S : Set ℂ), z + t • v ∈ U ∩ V₀ ∧ d (z + t • v) ≠ 0 := by
      intro t ⟨htU₀, htS⟩
      have hmaps := hz_maps t (hU₀_sub_32 htU₀)
      refine ⟨hmaps, ?_⟩
      intro hdz0
      apply htS
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨Metric.ball_subset_closedBall htU₀, hdz0⟩, htU₀⟩
    let φ_z : ℂ → ℂ := fun t => f (z + t • v)
    have hφ_z_diff : DifferentiableOn ℂ φ_z (U₀ \ (S : Set ℂ)) := by
      have hl : Differentiable ℂ (fun t : ℂ => z + t • v) :=
        (differentiable_const z).add (differentiable_id.smul_const v)
      exact hf.comp hl.differentiableOn fun t ht => ⟨(hd_U₀_diff t ht).1.1, (hd_U₀_diff t ht).2⟩
    have hφ_z_bdd : ∀ t ∈ U₀ \ (S : Set ℂ), ‖φ_z t‖ ≤ C := by
      intro t ht
      have hmem := hd_U₀_diff t ht
      exact hC (z + t • v) ⟨hV₀_sub hmem.1.2, hmem.1.1, hmem.2⟩
    obtain ⟨G, hG_diff, hG_eq⟩ := holo_extend_finset_compl_of_bdd hU₀_open S hSU hφ_z_diff hφ_z_bdd
    have h0_mem : (0 : ℂ) ∈ U₀ \ (S : Set ℂ) := by
      refine ⟨Metric.mem_ball_self (by positivity), ?_⟩
      intro h0S
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at h0S
      exact hdz_ne (by simpa [ψ] using h0S.1.2)
    have hG0 : G 0 = f z := by simpa [φ_z] using hG_eq h0_mem
    have hsph_sub_U₀ : Metric.sphere (0 : ℂ) r₁ ⊆ U₀ \ (S : Set ℂ) := by
      intro t ht
      have ht_norm : ‖t‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using ht
      have htU₀ : t ∈ U₀ := by rw [Metric.mem_ball, dist_zero_right, ht_norm]; linarith
      refine ⟨htU₀, ?_⟩
      intro htS
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at htS
      have hmem_prod : (t, z) ∈ Uζ ×ˢ Metric.ball a ε₀ :=
        ⟨hsph_Uζ ht, Metric.ball_subset_ball (min_le_left _ _) hz_ball⟩
      exact (hUζ_prod hmem_prod).2 htS.1.2
    have hG_cl : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) r₁) := by
      have hcball : Metric.closedBall (0 : ℂ) r₁ ⊆ U₀ := Metric.closedBall_subset_ball (by linarith)
      exact ((hG_diff.mono hcball).mono Metric.closure_ball_subset_closedBall).diffContOnCl
    have hcif := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_diffContOnCl
      (Metric.mem_ball_self hr₁_pos) hG_cl
    have hcongr : (∮ w in C(0, r₁), (w - 0)⁻¹ • G w) = ∮ w in C(0, r₁), (w - 0)⁻¹ • g (w, z) := by
      refine circleIntegral.integral_congr hr₁_pos.le fun w hw => ?_
      rw [hG_eq (hsph_sub_U₀ hw)]
    dsimp only [F_a, F_hat]
    rw [← hcongr, hcif, hG0]
  choose ε F_a hε_pos hball_U hF_diff hF_eq using hlocal
  have hagree : ∀ (a : Cn q) (ha : a ∈ U) (b : Cn q) (hb : b ∈ U),
      Set.EqOn (F_a a ha) (F_a b hb) (Metric.ball a (ε a ha) ∩ Metric.ball b (ε b hb)) := by
    intro a ha b hb z hz
    let W : Set (Cn q) := Metric.ball a (ε a ha) ∩ Metric.ball b (ε b hb)
    have hWo : IsOpen W := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hWU : W ⊆ U := Set.inter_subset_left.trans (hball_U a ha)
    have hca : ContinuousAt (F_a a ha) z :=
      ((hF_diff a ha).differentiableAt (Metric.isOpen_ball.mem_nhds hz.1)).continuousAt
    have hcb : ContinuousAt (F_a b hb) z :=
      ((hF_diff b hb).differentiableAt (Metric.isOpen_ball.mem_nhds hz.2)).continuousAt
    by_contra hne
    have hca_sub : ContinuousAt (fun w => F_a a ha w - F_a b hb w) z := hca.sub hcb
    obtain ⟨N, hN_mem, hN_ne⟩ :=
      Filter.eventually_iff_exists_mem.mp (hca_sub.eventually_ne (sub_ne_zero.mpr hne))
    obtain ⟨N₀, hN₀_sub, hN₀_open, hz_N₀⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (hWo.mem_nhds hz) hN_mem)
    obtain ⟨y, hy_N₀, hdy_ne⟩ := differentiableOn_exists_ne_zero_of_open_subset
      hUo hUconn hd hd_ne hN₀_open ⟨z, hz_N₀⟩ fun w hw => hWU (hN₀_sub hw).1
    have hy_W : y ∈ W := (hN₀_sub hy_N₀).1
    have hy_reg : y ∈ {w ∈ U | d w ≠ 0} := ⟨hWU hy_W, hdy_ne⟩
    have hy_eq : F_a a ha y = F_a b hb y :=
      (hF_eq a ha ⟨hy_W.1, hy_reg⟩).trans (hF_eq b hb ⟨hy_W.2, hy_reg⟩).symm
    exact (hN_ne y (hN₀_sub hy_N₀).2) (sub_eq_zero.mpr hy_eq)
  let F : Cn q → ℂ := fun z => if hz : z ∈ U then F_a z hz z else 0
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    have hev : F =ᶠ[𝓝 z] F_a z hz := by
      filter_upwards [(Metric.isOpen_ball (x := z) (ε := ε z hz)).mem_nhds
          (Metric.mem_ball_self (hε_pos z hz))] with w hw
      have hwU : w ∈ U := hball_U z hz hw
      have hwa : w ∈ Metric.ball w (ε w hwU) ∩ Metric.ball z (ε z hz) :=
        ⟨Metric.mem_ball_self (hε_pos w hwU), hw⟩
      dsimp only [F]
      simp only [hwU, ↓reduceDIte]
      exact hagree w hwU z hz hwa
    have hdiff_z : DifferentiableAt ℂ (F_a z hz) z :=
      (hF_diff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hε_pos z hz)))
    exact (hdiff_z.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro z hz
    dsimp only [F]
    simp only [hz.1, ↓reduceDIte]
    exact hF_eq z hz.1 ⟨Metric.mem_ball_self (hε_pos z hz.1), hz⟩

/-! ### 2. Finite-fibre constant-rank dichotomy and smooth locus of prime germs -/

theorem exists_open_image_or_infinite_fibre_of_holo {n q r : ℕ} (hqr : q ≤ r)
    {O : Set (Cn r)} (hOo : IsOpen O) (hOne : O.Nonempty)
    {W : Set (Cn n)} (hWo : IsOpen W)
    {φ : Cn r → Cn n} {ψ : Cn n → Cn r}
    (hφ : DifferentiableOn ℂ φ O) (hψ : DifferentiableOn ℂ ψ W)
    (hmap : Set.MapsTo φ O W) (hleft : ∀ u ∈ O, ψ (φ u) = u)
    (hfin : ∀ z' : Cn q, ({u ∈ O | projFirst q (φ u) = z'}).Finite) :
    r = q ∧ ∃ u₀ ∈ O, ∃ B ⊆ (fun u => projFirst q (φ u)) '' O,
      IsOpen B ∧ projFirst q (φ u₀) ∈ B := by
  classical
  have _ := hWo
  have _ := hψ
  have _ := hmap
  have _ := hleft
  let f : Cn r → Cn q := fun u => projFirst q (φ u)
  have hf : DifferentiableOn ℂ f O :=
    (projFirst q).differentiable.differentiableOn.comp hφ (Set.mapsTo_univ _ _)
  let rk : Cn r → ℕ := fun u => Module.finrank ℂ (LinearMap.range (fderiv ℂ f u).toLinearMap)
  have hrk_le_q : ∀ u, rk u ≤ q := fun u => by
    have hle := Submodule.finrank_le (LinearMap.range (fderiv ℂ f u).toLinearMap)
    simpa [Cn] using hle
  have hrk_le_r : ∀ u, rk u ≤ r := fun u => by
    have hle := (fderiv ℂ f u).toLinearMap.finrank_range_le
    simpa [Cn] using hle
  let S_rk : Set ℕ := rk '' O
  have hS_ne : S_rk.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hOne
    exact ⟨rk u₀, u₀, hu₀, rfl⟩
  have hS_bdd : BddAbove S_rk := ⟨q, by rintro _ ⟨u, _, rfl⟩; exact hrk_le_q u⟩
  obtain ⟨u₁, hu₁O, hu₁_eq⟩ := Nat.sSup_mem hS_ne hS_bdd
  set k : ℕ := sSup S_rk
  have h_rk_le : ∀ u ∈ O, rk u ≤ k := fun u hu => le_csSup hS_bdd ⟨u, hu, rfl⟩
  have hk_le_q : k ≤ q := hu₁_eq ▸ hrk_le_q u₁
  have hk_le_r : k ≤ r := hu₁_eq ▸ hrk_le_r u₁
  by_cases hkr : k = r
  · have hrq : r = q := by omega
    refine ⟨hrq, ?_⟩
    subst hrq
    have hf_range : LinearMap.range (fderiv ℂ f u₁).toLinearMap = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      change rk u₁ = Module.finrank ℂ (Cn r)
      rw [hu₁_eq, hkr]
      simp [Cn]
    have hf_surj : Function.Surjective (fderiv ℂ f u₁).toLinearMap :=
      LinearMap.range_eq_top.mp hf_range
    have hf_bij : Function.Bijective (fderiv ℂ f u₁) :=
      ⟨(LinearMap.injective_iff_surjective (f := (fderiv ℂ f u₁).toLinearMap)).mpr hf_surj,
        hf_surj⟩
    obtain ⟨V, V', Ψ, _, hu₁V, hVO, hV'o, hfu₁V', hV'eq, _, _, _, _, _, _, _, _⟩ :=
      holomorphic_inverse_function_of_bijective hOo hu₁O hf hf_bij
    refine ⟨u₁, hu₁O, V', ?_, hV'o, hfu₁V'⟩
    rw [hV'eq]
    exact Set.image_mono hVO
  · have hk_lt : k < r := Nat.lt_of_le_of_ne hk_le_r hkr
    exfalso
    by_cases hk0 : k = 0
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hOo u₁ hu₁O
      have hf_const : ∀ u ∈ Metric.ball u₁ δ, f u = f u₁ := by
        intro u hu
        have hzero : ∀ w ∈ Metric.ball u₁ δ, ‖fderivWithin ℂ f (Metric.ball u₁ δ) w‖ ≤ 0 := by
          intro w hw
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
          have hfr : Module.finrank ℂ (LinearMap.range (fderiv ℂ f w).toLinearMap) = 0 :=
            Nat.eq_zero_of_le_zero (hk0 ▸ h_rk_le w (hδ_sub hw))
          have hbot : LinearMap.range (fderiv ℂ f w).toLinearMap = ⊥ :=
            Submodule.finrank_eq_zero.mp hfr
          have hf0 : fderiv ℂ f w = 0 := by
            ext v
            have hv : (fderiv ℂ f w) v ∈ (⊥ : Submodule ℂ (Cn q)) := hbot ▸ ⟨v, rfl⟩
            rw [Submodule.mem_bot] at hv
            simp [hv]
          rw [hf0, norm_zero]
        have hle := (convex_ball u₁ δ).norm_image_sub_le_of_norm_fderivWithin_le
          (hf.mono hδ_sub) hzero (Metric.mem_ball_self hδ_pos) hu
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
        exact hle
      have hr_pos : 0 < r := by omega
      let e₀ : Cn r := Cn.e ⟨0, hr_pos⟩
      let line : ℝ → Cn r := fun t => u₁ + (t : ℂ) • e₀
      have hline_inj : Function.Injective line := by
        intro t₁ t₂ ht
        have h1 := congrArg (fun z : Cn r => z ⟨0, hr_pos⟩) ht
        have h1' : (t₁ : ℂ) = (t₂ : ℂ) := by simpa [line, e₀, Cn.e_apply] using h1
        exact Complex.ofReal_injective h1'
      have hline_maps : Set.MapsTo line (Set.Ioo 0 δ) {u ∈ O | f u = f u₁} := by
        intro t ht
        have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, Cn.e]
        have hball : line t ∈ Metric.ball u₁ δ := by
          rw [Metric.mem_ball, dist_eq_norm, show line t - u₁ = (t : ℂ) • e₀ by simp [line]]
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, he₀_norm, mul_one]
          exact ht.2
        exact ⟨hδ_sub hball, hf_const _ hball⟩
      exact ((Set.Ioo_infinite hδ_pos).image hline_inj.injOn).mono hline_maps.image_subset
        (hfin (f u₁))
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      let T₁ : Cn r →ₗ[ℂ] Cn q := (fderiv ℂ f u₁).toLinearMap
      let t_col : Set (Cn q) := Set.range fun j : Fin r => T₁ (Cn.e j)
      have ht_span : Submodule.span ℂ t_col = LinearMap.range T₁ := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact ⟨Cn.e j, rfl⟩
        · rintro _ ⟨v, rfl⟩
          rw [Cn.eq_sum_smul_e v, map_sum]
          refine Submodule.sum_mem _ fun j _ => ?_
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨b_col, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℂ t_col
      have hb_span_range : Submodule.span ℂ b_col = LinearMap.range T₁ :=
        hb_span.trans ht_span
      have hb_fin : b_col.Finite := (Set.finite_range _).subset hb_sub
      let _ : Fintype b_col := hb_fin.fintype
      have hb_card : Fintype.card b_col = k := by
        have hfr := finrank_span_eq_card hb_li
        rw [Subtype.range_coe, hb_span_range] at hfr
        exact hfr.symm.trans hu₁_eq
      let e_col : Fin k ≃ b_col := (Fintype.equivFinOfCardEq hb_card).symm
      have hcol_ex : ∀ a : Fin k, ∃ j : Fin r, T₁ (Cn.e j) = (e_col a).1 := fun a =>
        hb_sub (e_col a).2
      choose colIdx hcol_eq using hcol_ex
      have hcol_inj : Function.Injective colIdx := by
        intro a₁ a₂ ha
        have heq := congrArg T₁ (congrArg Cn.e ha)
        rw [hcol_eq a₁, hcol_eq a₂] at heq
        exact e_col.injective (Subtype.ext heq)
      let v : Fin k → Cn q := fun a => T₁ (Cn.e (colIdx a))
      have hv_li : LinearIndependent ℂ v := by
        have hv_eq : v = (fun x : b_col => x.1) ∘ e_col := by
          ext a i
          exact congrArg (fun z : Cn q => z i) (hcol_eq a)
        rw [hv_eq]
        exact hb_li.comp e_col e_col.injective
      let r_vec : Fin q → Cn k := fun i => Cn.mk fun a : Fin k => star (v a i)
      have hr_span : Submodule.span ℂ (Set.range r_vec) = ⊤ := by
        rw [← Submodule.orthogonal_eq_bot_iff]
        by_contra hbot
        change (Submodule.span ℂ (Set.range r_vec))ᗮ ≠ ⊥ at hbot
        rw [Submodule.ne_bot_iff] at hbot
        obtain ⟨c, hc_mem, hc_ne⟩ := hbot
        have hzero_coord : ∀ i : Fin q, (∑ a : Fin k, c a * v a i) = 0 := by
          intro i
          have h_ip : inner ℂ (r_vec i) c = 0 :=
            inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ c).mp hc_mem (r_vec i)
              (Submodule.subset_span ⟨i, rfl⟩))
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h_ip
          simpa [dotProduct, r_vec] using h_ip
        have hsum_v : ∑ a : Fin k, c a • v a = 0 := by
          apply Cn.ext
          intro i
          change (EuclideanSpace.proj (𝕜 := ℂ) i) (∑ a : Fin k, c a • v a) = 0
          rw [map_sum]
          simpa [PiLp.smul_apply, smul_eq_mul] using hzero_coord i
        have hc0 := Fintype.linearIndependent_iff.mp hv_li c hsum_v
        apply hc_ne
        apply Cn.ext
        intro a
        exact hc0 a
      obtain ⟨b_row, hbr_sub, hbr_span, hbr_li⟩ := exists_linearIndependent ℂ (Set.range r_vec)
      have hbr_span_top : Submodule.span ℂ b_row = ⊤ := hbr_span.trans hr_span
      have hbr_fin : b_row.Finite := (Set.finite_range _).subset hbr_sub
      let _ : Fintype b_row := hbr_fin.fintype
      have hbr_card : Fintype.card b_row = k := by
        have hfr := finrank_span_eq_card hbr_li
        rw [Subtype.range_coe, hbr_span_top, finrank_top] at hfr
        simpa [Cn] using hfr.symm
      let e_row : Fin k ≃ b_row := (Fintype.equivFinOfCardEq hbr_card).symm
      have hrow_ex : ∀ b : Fin k, ∃ i : Fin q, r_vec i = (e_row b).1 := fun b =>
        hbr_sub (e_row b).2
      choose rowIdx hrow_eq using hrow_ex
      have hr_span_row : Submodule.span ℂ (Set.range fun b : Fin k => r_vec (rowIdx b)) = ⊤ := by
        have hrange : Set.range (fun b : Fin k => r_vec (rowIdx b)) = b_row := by
          ext x
          simp only [Set.mem_range, hrow_eq]
          constructor
          · rintro ⟨b, rfl⟩; exact (e_row b).2
          · intro hx; exact ⟨e_row.symm ⟨x, hx⟩, by simp⟩
        rw [hrange, hbr_span_top]
      let s_col : Finset (Fin r) := Finset.univ.image colIdx
      have hs_col_card : s_col.card = k := by
        rw [Finset.card_image_of_injective _ hcol_inj, Finset.card_fin]
      let s_rem : Finset (Fin r) := Finset.univ \ s_col
      have hs_rem_card : Fintype.card s_rem = r - k := by
        rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, hs_col_card]
      let e_rem : Fin (r - k) ≃ s_rem := (Fintype.equivFinOfCardEq hs_rem_card).symm
      let σ₀ : Fin k ⊕ Fin (r - k) → Fin r :=
        Sum.elim colIdx (fun b => (e_rem b).1)
      have hσ₀_inj : Function.Injective σ₀ := by
        rintro (a₁ | b₁) (a₂ | b₂) h
        · exact congrArg Sum.inl (hcol_inj h)
        · exfalso
          change colIdx a₁ = (e_rem b₂).1 at h
          have h1 : colIdx a₁ ∈ s_col := Finset.mem_image_of_mem colIdx (Finset.mem_univ a₁)
          have h2 : (e_rem b₂).1 ∈ s_rem := (e_rem b₂).2
          rw [← h] at h2
          exact (Finset.mem_sdiff.mp h2).2 h1
        · exfalso
          change (e_rem b₁).1 = colIdx a₂ at h
          have h1 : colIdx a₂ ∈ s_col := Finset.mem_image_of_mem colIdx (Finset.mem_univ a₂)
          have h2 : (e_rem b₁).1 ∈ s_rem := (e_rem b₁).2
          rw [h] at h2
          exact (Finset.mem_sdiff.mp h2).2 h1
        · exact congrArg Sum.inr (e_rem.injective (Subtype.ext h))
      have hσ₀_bij : Function.Bijective σ₀ := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hσ₀_inj, ?_⟩
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      let σ : Fin k ⊕ Fin (r - k) ≃ Fin r := Equiv.ofBijective σ₀ hσ₀_bij
      let toLinE : Cn k × Cn (r - k) →ₗ[ℂ] Cn r :=
        { toFun := fun p => Cn.mk fun j => match σ.symm j with
            | Sum.inl a => p.1 a
            | Sum.inr b => p.2 b
          map_add' := fun p₁ p₂ => by
            apply Cn.ext; intro j; simp only [PiLp.add_apply, Prod.fst_add,
              Prod.snd_add]; cases hσ : σ.symm j <;> simp
          map_smul' := fun c p => by
            apply Cn.ext; intro j; simp only [PiLp.smul_apply, Prod.smul_fst,
              Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; cases hσ : σ.symm j <;> simp }
      let invLinE : Cn r →ₗ[ℂ] Cn k × Cn (r - k) :=
        { toFun := fun u =>
            (Cn.mk fun a => u (σ (Sum.inl a)), Cn.mk fun b => u (σ (Sum.inr b)))
          map_add' := fun u₁ u₂ => by
            ext <;> simp
          map_smul' := fun c u => by
            ext <;> simp }
      let E_lin : (Cn k × Cn (r - k)) ≃ₗ[ℂ] Cn r :=
        LinearEquiv.ofLinearMap toLinE invLinE
          (by
            apply LinearMap.ext; intro u; apply Cn.ext; intro j
            simp only [LinearMap.comp_apply, toLinE, invLinE, LinearMap.coe_mk, AddHom.coe_mk,
              Cn.mk_apply, LinearMap.id_apply]
            have hj : σ (σ.symm j) = j := σ.apply_symm_apply j
            cases hσ : σ.symm j with
            | inl a => rw [hσ] at hj; simp [hj]
            | inr b => rw [hσ] at hj; simp [hj])
          (by
            apply LinearMap.ext; rintro ⟨x, y⟩
            apply Prod.ext <;> apply Cn.ext <;> intro a <;> simp [toLinE, invLinE])
      let E_coord : (Cn k × Cn (r - k)) ≃L[ℂ] Cn r :=
        { toLinearEquiv := E_lin
          continuous_toFun := by
            refine ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin r => ℂ)).symm.continuous).comp
              (continuous_pi fun j => ?_)
            cases hσ : σ.symm j with
            | inl a =>
              change Continuous fun p : Cn k × Cn (r - k) => (EuclideanSpace.proj (𝕜 := ℂ) a) p.1
              exact (EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp continuous_fst
            | inr b =>
              change Continuous fun p : Cn k × Cn (r - k) => (EuclideanSpace.proj (𝕜 := ℂ) b) p.2
              exact (EuclideanSpace.proj (𝕜 := ℂ) b).continuous.comp continuous_snd
          continuous_invFun := by
            exact (((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => ℂ)).symm.continuous).comp
              (continuous_pi fun a =>
                (EuclideanSpace.proj (𝕜 := ℂ) (σ (Sum.inl a))).continuous)).prodMk
              (((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (r - k) => ℂ)).symm.continuous).comp
                (continuous_pi fun b =>
                  (EuclideanSpace.proj (𝕜 := ℂ) (σ (Sum.inr b))).continuous)) }
      let E_left : Cn k →L[ℂ] Cn r :=
        E_coord.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ (Cn k) (Cn (r - k)))
      have hE_left_e : ∀ a : Fin k, E_left (Cn.e a) = Cn.e (colIdx a) := by
        intro a
        apply Cn.ext
        intro j
        change (E_coord (Cn.e a, 0)) j = (Cn.e (colIdx a)) j
        have hcol_σ : σ (Sum.inl a) = colIdx a := rfl
        have h1 : (E_coord (Cn.e a, 0)) j =
            match σ.symm j with
            | Sum.inl a' => (Cn.e a : Cn k) a'
            | Sum.inr _ => (0 : ℂ) := rfl
        rw [h1]
        by_cases hj : j = colIdx a
        · subst hj
          rw [← hcol_σ, σ.symm_apply_apply]
          simp
        · have hne_inl : σ.symm j ≠ Sum.inl a := fun heq =>
            hj (by rw [← hcol_σ, ← heq, σ.apply_symm_apply])
          cases hmj : σ.symm j with
          | inl a' =>
            have ha' : a' ≠ a := fun h => hne_inl (by rw [hmj, h])
            simp [ha', hj]
          | inr b' =>
            simp [hj]
      let π_row : Cn q →L[ℂ] Cn k :=
        LinearMap.toContinuousLinearMap
          { toFun := fun z => Cn.mk fun b : Fin k => z (rowIdx b)
            map_add' := fun _ _ => by apply Cn.ext; intro b; simp
            map_smul' := fun _ _ => by apply Cn.ext; intro b; simp }
      let F : Cn k × Cn (r - k) → Cn k := fun p => π_row (f (E_coord p)) - π_row (f u₁)
      let Ω : Set (Cn k × Cn (r - k)) := E_coord ⁻¹' O
      have hΩ_open : IsOpen Ω := hOo.preimage E_coord.continuous
      let p₁ := E_coord.symm u₁
      let x₁ : Cn k := p₁.1
      let y₁ : Cn (r - k) := p₁.2
      have hp₁_eq : (x₁, y₁) = p₁ := rfl
      have h0_mem : (x₁, y₁) ∈ Ω := by
        change E_coord (E_coord.symm u₁) ∈ O
        rw [E_coord.apply_symm_apply]
        exact hu₁O
      have hF_diff : DifferentiableOn ℂ F Ω :=
        (π_row.differentiable.comp_differentiableOn
          (hf.comp E_coord.differentiable.differentiableOn (fun _ hp => hp))).sub
          (differentiableOn_const _)
      have hF0 : F (x₁, y₁) = 0 := by
        dsimp only [F]
        change π_row (f (E_coord (E_coord.symm u₁))) - π_row (f u₁) = 0
        rw [E_coord.apply_symm_apply, sub_self]
      have hfderiv_F_x : ∀ (u : Cn r) (hu : u ∈ O) (p : Cn k × Cn (r - k)),
          E_coord p = u →
          fderiv ℂ (fun x => F (x, p.2)) p.1 =
            π_row.comp ((fderiv ℂ f u).comp E_left) := by
        intro u hu p hpu
        have hF_at : DifferentiableAt ℂ F p :=
          hF_diff.differentiableAt (hΩ_open.mem_nhds (by simpa [Ω, hpu] using hu))
        have h1 : HasFDerivAt (fun x : Cn k => (x, p.2))
            (ContinuousLinearMap.inl ℂ (Cn k) (Cn (r - k))) p.1 :=
          hasFDerivAt_prodMk_left p.1 p.2
        have hF_eq_fun : F = fun q => π_row (f (E_coord q)) - π_row (f u₁) := rfl
        have hfu : DifferentiableAt ℂ f u := hf.differentiableAt (hOo.mem_nhds hu)
        have hE : HasFDerivAt E_coord (E_coord : Cn k × Cn (r - k) →L[ℂ] Cn r) p :=
          E_coord.hasFDerivAt
        have hcomp1 : HasFDerivAt (fun q => π_row (f (E_coord q)))
            (π_row.comp ((fderiv ℂ f u).comp (E_coord : Cn k × Cn (r - k) →L[ℂ] Cn r))) p := by
          have hfa : HasFDerivAt f (fderiv ℂ f u) (E_coord p) := hpu ▸ hfu.hasFDerivAt
          exact (π_row.hasFDerivAt (x := f (E_coord p))).comp p (hfa.comp p hE)
        have hsub := hcomp1.sub_const (π_row (f u₁))
        have hfull := hsub.comp p.1 h1
        exact hfull.fderiv
      have hBij : Function.Bijective (fderiv ℂ (fun x => F (x, y₁)) x₁) := by
        rw [hfderiv_F_x u₁ hu₁O (x₁, y₁) (E_coord.apply_symm_apply u₁)]
        have hinj : Function.Injective (π_row.comp ((fderiv ℂ f u₁).comp E_left)).toLinearMap := by
          rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          intro c hc
          have hc_eq : ∀ b : Fin k, (π_row ((fderiv ℂ f u₁) (E_left c))) b = 0 := fun b =>
            congrArg (fun z : Cn k => z b) hc
          have h_ip : ∀ b : Fin k, inner ℂ (r_vec (rowIdx b)) c = 0 := by
            intro b
            have hc_b := hc_eq b
            have hE_c : E_left c = ∑ a : Fin k, c a • Cn.e (colIdx a) := by
              conv_lhs => rw [Cn.eq_sum_smul_e c, map_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [map_smul, hE_left_e a]
            have hT_c : (fderiv ℂ f u₁) (E_left c) = ∑ a : Fin k, c a • v a := by
              rw [hE_c, map_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [map_smul]
              rfl
            change (EuclideanSpace.proj (𝕜 := ℂ) (rowIdx b)) ((fderiv ℂ f u₁) (E_left c)) = 0 at hc_b
            rw [hT_c, map_sum] at hc_b
            simp_rw [map_smul, smul_eq_mul] at hc_b
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine (Finset.sum_congr rfl fun a _ => ?_).trans hc_b
            dsimp only [r_vec]
            rw [Pi.star_apply, star_star]
            rfl
          have hc_orth : c ∈ (Submodule.span ℂ (Set.range fun b : Fin k => r_vec (rowIdx b)))ᗮ := by
            rw [Submodule.mem_orthogonal']
            intro w hw
            induction hw using Submodule.span_induction with
            | mem _ h => rcases h with ⟨b, rfl⟩; exact inner_eq_zero_symm.mpr (h_ip b)
            | zero => simp
            | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
            | smul α x _ hx => rw [inner_smul_right, hx, mul_zero]
          rw [hr_span_row, Submodule.top_orthogonal_eq_bot] at hc_orth
          exact hc_orth
        exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (π_row.comp
          ((fderiv ℂ f u₁).comp E_left)).toLinearMap)).mp hinj⟩
      obtain ⟨ε, σ_y, t_star, hε_pos, hσy_pos, hprod_sub, ht_diff, _, ht_maps, _, ht_zero,
        ht_bij, _, _⟩ := holomorphic_implicit_function_cn hΩ_open h0_mem hF_diff hF0 hBij
      let γ : Cn (r - k) → Cn r := fun y => E_coord (t_star y, y)
      have hγ_maps : ∀ y ∈ Metric.ball y₁ σ_y, γ y ∈ O := fun y hy =>
        hprod_sub ⟨ht_maps hy, hy⟩
      have hγ_diff : DifferentiableOn ℂ γ (Metric.ball y₁ σ_y) :=
        E_coord.differentiable.comp_differentiableOn
          (ht_diff.prodMk differentiableOn_id)
      have hcomp_const : ∀ y ∈ Metric.ball y₁ σ_y, π_row (f (γ y)) = π_row (f u₁) := by
        intro y hy
        have hF0_y : F (t_star y, y) = 0 :=
          (ht_zero y hy (t_star y) (ht_maps hy)).mpr rfl
        exact sub_eq_zero.mp hF0_y
      have hfγ_const : ∀ y ∈ Metric.ball y₁ σ_y, f (γ y) = f (γ y₁) := by
        intro y hy
        have hzero : ∀ w ∈ Metric.ball y₁ σ_y,
            ‖fderivWithin ℂ (f ∘ γ) (Metric.ball y₁ σ_y) w‖ ≤ 0 := by
          intro w hw
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
          have hπ_zero : fderiv ℂ (fun y' => π_row (f (γ y'))) w = 0 := by
            have hev : (fun y' => π_row (f (γ y'))) =ᶠ[𝓝 w] fun _ => π_row (f u₁) :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hcomp_const
            rw [hev.fderiv_eq]
            simp
          have hγw : DifferentiableAt ℂ γ w := hγ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
          have hfγw : DifferentiableAt ℂ f (γ w) :=
            hf.differentiableAt (hOo.mem_nhds (hγ_maps w hw))
          have hchain_π : fderiv ℂ (fun y' => π_row (f (γ y'))) w =
              π_row.comp ((fderiv ℂ f (γ w)).comp (fderiv ℂ γ w)) := by
            have h1 := (π_row.hasFDerivAt (x := f (γ w))).comp w (hfγw.hasFDerivAt.comp w hγw.hasFDerivAt)
            exact h1.fderiv
          have hchain_f : fderiv ℂ (f ∘ γ) w = (fderiv ℂ f (γ w)).comp (fderiv ℂ γ w) :=
            (hfγw.hasFDerivAt.comp w hγw.hasFDerivAt).fderiv
          have hcomp_bij : Function.Bijective
              (π_row.comp ((fderiv ℂ f (γ w)).comp E_left)) := by
            have hb := (ht_bij (t_star w) (ht_maps hw) w hw).1
            rwa [hfderiv_F_x (γ w) (hγ_maps w hw) (t_star w, w) rfl] at hb
          let S_w := LinearMap.range (fderiv ℂ f (γ w)).toLinearMap
          let π_Sw : S_w →ₗ[ℂ] Cn k := π_row.toLinearMap.domRestrict S_w
          have hπ_Sw_surj : Function.Surjective π_Sw := by
            intro z
            obtain ⟨x, hx⟩ := hcomp_bij.2 z
            exact ⟨⟨(fderiv ℂ f (γ w)) (E_left x), E_left x, rfl⟩, hx⟩
          have hSw_le : Module.finrank ℂ S_w ≤ Module.finrank ℂ (Cn k) := by
            simpa [Cn] using h_rk_le (γ w) (hγ_maps w hw)
          have hSw_ge : Module.finrank ℂ (Cn k) ≤ Module.finrank ℂ S_w :=
            LinearMap.finrank_le_finrank_of_surjective hπ_Sw_surj
          have hπ_Sw_inj : Function.Injective π_Sw :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (le_antisymm hSw_le hSw_ge)).mpr hπ_Sw_surj
          have hfγ_zero : fderiv ℂ (f ∘ γ) w = 0 := by
            refine ContinuousLinearMap.ext fun z => ?_
            rw [hchain_f, ContinuousLinearMap.comp_apply]
            have hmem : (fderiv ℂ f (γ w)) (fderiv ℂ γ w z) ∈ S_w := ⟨fderiv ℂ γ w z, rfl⟩
            have h0 : π_Sw ⟨(fderiv ℂ f (γ w)) (fderiv ℂ γ w z), hmem⟩ = 0 := by
              have h1 := congrArg (fun L : Cn (r - k) →L[ℂ] Cn k => L z) hπ_zero
              rw [hchain_π] at h1
              exact h1
            have h0' := hπ_Sw_inj (h0.trans (map_zero π_Sw).symm)
            exact congrArg Subtype.val h0'
          rw [hfγ_zero, norm_zero]
        have hle := (convex_ball y₁ σ_y).norm_image_sub_le_of_norm_fderivWithin_le
          (hf.comp hγ_diff hγ_maps) hzero (Metric.mem_ball_self hσy_pos) hy
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
        exact hle
      have hγ_inj : Function.Injective γ := by
        intro y y' hy
        exact congrArg Prod.snd (E_coord.injective hy)
      have hm_pos : 0 < r - k := by omega
      let e₀ : Cn (r - k) := Cn.e ⟨0, hm_pos⟩
      let line : ℝ → Cn (r - k) := fun t => y₁ + (t : ℂ) • e₀
      have hline_inj : Function.Injective line := by
        intro t₁ t₂ ht
        have h1 := congrArg (fun z : Cn (r - k) => z ⟨0, hm_pos⟩) ht
        have h1' : (t₁ : ℂ) = (t₂ : ℂ) := by simpa [line, e₀, Cn.e_apply] using h1
        exact Complex.ofReal_injective h1'
      have hline_maps : Set.MapsTo (γ ∘ line) (Set.Ioo 0 σ_y) {u ∈ O | f u = f (γ y₁)} := by
        intro t ht
        have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, Cn.e]
        have hball : line t ∈ Metric.ball y₁ σ_y := by
          rw [Metric.mem_ball, dist_eq_norm, show line t - y₁ = (t : ℂ) • e₀ by simp [line]]
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, he₀_norm, mul_one]
          exact ht.2
        exact ⟨hγ_maps _ hball, hfγ_const _ hball⟩
      exact ((Set.Ioo_infinite hσy_pos).image (hγ_inj.comp hline_inj).injOn).mono
        hline_maps.image_subset (hfin (f (γ y₁)))

/-! ### 3. Helpers for smooth locus and dimension of prime germs -/

private theorem diffOn_finset_sum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {s : Finset ι} {f : ι → E → F} {U : Set E}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun x => ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private noncomputable def evalRootProdPoly {μ N : ℕ} (c : Fin N → ℂ) (u : Fin μ → Cn N) :
    Polynomial ℂ :=
  ∏ i : Fin μ, (Polynomial.X - Polynomial.C (∑ j : Fin N, c j * u i j))

private theorem coeff_finset_prod_X_sub_C_diffOn {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Finset ι)
    {f : ι → E → ℂ} {U : Set E} (hf : ∀ i ∈ S, DifferentiableOn ℂ (f i) U) :
    ∀ k : ℕ, DifferentiableOn ℂ (fun x => (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff k) U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty]
    exact differentiableOn_const _
  | @insert a S ha ih =>
    intro k
    have hprod : (fun x => (∏ i ∈ insert a S, (Polynomial.X - Polynomial.C (f i x))).coeff k) =
        fun x => ((Polynomial.X - Polynomial.C (f a x)) *
          ∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff k := by
      ext x
      rw [Finset.prod_insert ha]
    rw [hprod]
    have ha_diff := hf a (Finset.mem_insert_self a S)
    have hS_diff : ∀ k', DifferentiableOn ℂ
        (fun x => (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff k') U :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    cases k with
    | zero =>
      have h0 : (fun x => ((Polynomial.X - Polynomial.C (f a x)) *
          ∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff 0) =
          fun x => -f a x * (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff 0 := by
        ext x
        simp [Polynomial.coeff_zero_eq_eval_zero]
      rw [h0]
      exact ha_diff.neg.mul (hS_diff 0)
    | succ m =>
      have hm : (fun x => ((Polynomial.X - Polynomial.C (f a x)) *
          ∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff (m + 1)) =
          fun x => (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff m -
            f a x * (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff (m + 1) := by
        ext x
        exact Polynomial.coeff_X_sub_C_mul
      rw [hm]
      exact (hS_diff m).sub (ha_diff.mul (hS_diff (m + 1)))

private theorem coeff_finset_prod_X_sub_C_continuous {X ι : Type*} [TopologicalSpace X]
    (S : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ S, Continuous (f i)) :
    ∀ k : ℕ, Continuous (fun x => (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty]
    exact continuous_const
  | @insert a S ha ih =>
    intro k
    have hprod : (fun x => (∏ i ∈ insert a S, (Polynomial.X - Polynomial.C (f i x))).coeff k) =
        fun x => ((Polynomial.X - Polynomial.C (f a x)) *
          ∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff k := by
      ext x
      rw [Finset.prod_insert ha]
    rw [hprod]
    have ha_cont := hf a (Finset.mem_insert_self a S)
    have hS_cont := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    cases k with
    | zero =>
      have h0 : (fun x => ((Polynomial.X - Polynomial.C (f a x)) *
          ∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff 0) =
          fun x => -f a x * (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff 0 := by
        ext x
        simp [Polynomial.coeff_zero_eq_eval_zero]
      rw [h0]
      exact ha_cont.neg.mul (hS_cont 0)
    | succ m =>
      have hm : (fun x => ((Polynomial.X - Polynomial.C (f a x)) *
          ∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff (m + 1)) =
          fun x => (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff m -
            f a x * (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i x))).coeff (m + 1) := by
        ext x
        exact Polynomial.coeff_X_sub_C_mul
      rw [hm]
      exact (hS_cont m).sub (ha_cont.mul (hS_cont (m + 1)))

private theorem norm_coeff_finset_prod_X_sub_C_le {ι : Type*} (S : Finset ι)
    {α : ι → ℂ} {M : ℝ} (hM : 0 ≤ M) (hα : ∀ i ∈ S, ‖α i‖ ≤ M) :
    ∀ k : ℕ, ‖(∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).coeff k‖ ≤ (1 + M) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | @insert a S ha ih =>
    intro k
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have haM : ‖α a‖ ≤ M := hα a (Finset.mem_insert_self a S)
    have hS : ∀ k', ‖(∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).coeff k'‖ ≤ (1 + M) ^ S.card :=
      ih fun i hi => hα i (Finset.mem_insert_of_mem hi)
    have h1M_nonneg : 0 ≤ (1 + M) ^ S.card := pow_nonneg (by linarith) _
    cases k with
    | zero =>
      have h0 : ((Polynomial.X - Polynomial.C (α a)) *
          ∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).coeff 0 =
          -α a * (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).coeff 0 := by
        simp [Polynomial.coeff_zero_eq_eval_zero]
      rw [h0, norm_mul, norm_neg]
      calc ‖α a‖ * ‖(∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).coeff 0‖
          ≤ M * (1 + M) ^ S.card := mul_le_mul haM (hS 0) (norm_nonneg _) hM
        _ ≤ (1 + M) ^ S.card * (1 + M) := by nlinarith
    | succ m =>
      rw [Polynomial.coeff_X_sub_C_mul]
      calc ‖(∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).coeff m -
            α a * (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).coeff (m + 1)‖
          ≤ ‖(∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).coeff m‖ +
            ‖α a‖ * ‖(∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).coeff (m + 1)‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ (1 + M) ^ S.card + M * (1 + M) ^ S.card :=
            add_le_add (hS m) (mul_le_mul haM (hS (m + 1)) (norm_nonneg _) hM)
        _ = (1 + M) ^ S.card * (1 + M) := by ring

private theorem multiset_enum {α : Type*} (s : Multiset α) :
    ∃ f : Fin s.card → α, Multiset.ofList (List.ofFn f) = s := by
  let l : List α := s.toList
  have hl : l.length = s.card := Multiset.length_toList s
  refine ⟨fun i => l.get (Fin.cast hl.symm i), ?_⟩
  have hof : List.ofFn (fun i : Fin s.card => l.get (Fin.cast hl.symm i)) = l := by
    apply List.ext_get (by simp [hl])
    intro i hi1 hi2
    simp
  rw [hof]
  exact Multiset.coe_toList s

private theorem repFn_zero_at_zero {n : ℕ} (g : HoloGerm n) : g.repFn 0 = g.eval0 :=
  congrArg Filter.Germ.value g.coe_repFn

private theorem repFn_ev_zero {n : ℕ} :
    (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (0 : ℂ) := by
  rw [← Filter.Germ.coe_eq]
  exact (0 : HoloGerm n).coe_repFn

private theorem repFn_ev_one {n : ℕ} :
    (1 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (1 : ℂ) := by
  rw [← Filter.Germ.coe_eq]
  exact (1 : HoloGerm n).coe_repFn

private theorem repFn_ev_add {n : ℕ} (a b : HoloGerm n) :
    (a + b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z + b.repFn z := by
  rw [← Filter.Germ.coe_eq]
  calc (↑(a + b).repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
      = (a + b).1 := (a + b).coe_repFn
    _ = a.1 + b.1 := rfl
    _ = ↑a.repFn + ↑b.repFn := by rw [← a.coe_repFn, ← b.coe_repFn]
    _ = ↑(fun z => a.repFn z + b.repFn z) := rfl

private theorem repFn_ev_mul {n : ℕ} (a b : HoloGerm n) :
    (a * b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z * b.repFn z := by
  rw [← Filter.Germ.coe_eq]
  calc (↑(a * b).repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
      = (a * b).1 := (a * b).coe_repFn
    _ = a.1 * b.1 := rfl
    _ = ↑a.repFn * ↑b.repFn := by rw [← a.coe_repFn, ← b.coe_repFn]
    _ = ↑(fun z => a.repFn z * b.repFn z) := rfl

private theorem repFn_ev_const {n : ℕ} (c : ℂ) :
    (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c := by
  rw [← Filter.Germ.coe_eq]
  exact (algebraMap ℂ (HoloGerm n) c).coe_repFn

private theorem repFn_ev_sub {n : ℕ} (a b : HoloGerm n) :
    (a - b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z - b.repFn z := by
  have heq : a - b = a + algebraMap ℂ (HoloGerm n) (-1) * b := by
    rw [map_neg, map_one]
    ring
  filter_upwards [repFn_ev_add a (algebraMap ℂ (HoloGerm n) (-1) * b),
    repFn_ev_mul (algebraMap ℂ (HoloGerm n) (-1)) b, repFn_ev_const (n := n) (-1)] with z ha hm hc
  rw [heq, ha, hm, hc]
  ring

private theorem repFn_ev_pow {n : ℕ} (a : HoloGerm n) :
    ∀ k : ℕ, (a ^ k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => (a.repFn z) ^ k
  | 0 => by simpa using repFn_ev_one
  | k + 1 => by
    filter_upwards [repFn_ev_mul (a ^ k) a, repFn_ev_pow a k] with z hm ih
    rw [pow_succ, pow_succ, hm, ih]

private theorem repFn_ev_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HoloGerm n) :
    (∑ i ∈ s, f i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ i ∈ s, (f i).repFn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using repFn_ev_zero
  | @insert i s hi ih =>
    filter_upwards [repFn_ev_add (f i) (∑ j ∈ s, f j), ih] with z ha hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ha, hs]

private theorem repFn_ev_smul {n : ℕ} (c : ℂ) (a : HoloGerm n) :
    (c • a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => c * a.repFn z := by
  rw [Algebra.smul_def]
  filter_upwards [repFn_ev_mul (algebraMap ℂ (HoloGerm n) c) a,
    repFn_ev_const (n := n) c] with z hm hc
  rw [hm, hc]

private theorem repFn_ev_embedUp {q n : ℕ} (hq : q ≤ n) (a : HoloGerm q) :
    (embedHoloGermUp hq a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn (projFirst q z) :=
  Filter.Germ.coe_eq.mp (embedHoloGermUp hq a).coe_repFn

private theorem repFn_ev_coord {n : ℕ} (k : Fin n) :
    (coordGerm n k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => z k :=
  Filter.Germ.coe_eq.mp (coordGerm n k).coe_repFn

private theorem repFn_ev_evalPolyHoloGerm {q n : ℕ} (hq : q ≤ n) (ξ : HoloGerm n)
    (P : Polynomial (HoloGerm q)) :
    (evalPolyHoloGerm hq ξ P).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => (polyEvalAt P (projFirst q z)).eval (ξ.repFn z) := by
  change (Polynomial.eval₂ (embedHoloGermUp hq).toRingHom ξ P).repFn =ᶠ[𝓝 (0 : Cn n)] _
  rw [Polynomial.eval₂_eq_sum_range]
  have hsum := repFn_ev_sum (Finset.range (P.natDegree + 1))
    (fun k => (embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k)
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      ((embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) * (ξ.repFn z) ^ k := fun k _ => by
    have hm := repFn_ev_mul ((embedHoloGermUp hq).toRingHom (P.coeff k)) (ξ ^ k)
    have he : ((embedHoloGermUp hq).toRingHom (P.coeff k)).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) := repFn_ev_embedUp hq (P.coeff k)
    have hp := repFn_ev_pow ξ k
    filter_upwards [hm, he, hp] with z hzm hze hzp
    rw [hzm, hze, hzp]
  have hfin : ∀ᶠ z in 𝓝 (0 : Cn n),
      ∀ k ∈ Finset.range (P.natDegree + 1),
        ((embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn z =
          (P.coeff k).repFn (projFirst q z) * (ξ.repFn z) ^ k :=
    (Filter.eventually_all_finset _).mpr hterm
  filter_upwards [hsum, hfin] with z hzs hzk
  rw [hzs]
  calc ∑ k ∈ Finset.range (P.natDegree + 1),
        ((embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn z
      = ∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k).repFn (projFirst q z) * (ξ.repFn z) ^ k :=
        Finset.sum_congr rfl fun k hk => hzk k hk
    _ = (polyEvalAt P (projFirst q z)).eval (ξ.repFn z) := by
        simp [polyEvalAt, Polynomial.eval_finsetSum]

private theorem repFn_vanish_of_mem_span {n M : ℕ} {g : Fin M → HoloGerm n} {h : HoloGerm n}
    (hh : h ∈ Ideal.span (Set.range g)) :
    ∀ᶠ z in 𝓝 (0 : Cn n), (∀ l : Fin M, (g l).repFn z = 0) → h.repFn z = 0 := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨l, rfl⟩
    exact Filter.Eventually.of_forall fun _ h0 => h0 l
  | zero =>
    filter_upwards [repFn_ev_zero (n := n)] with z hz _
    exact hz
  | add x y _ _ ihx ihy =>
    filter_upwards [repFn_ev_add x y, ihx, ihy] with z ha hx hy h0
    rw [ha, hx h0, hy h0, add_zero]
  | smul a x _ ihx =>
    have hm := repFn_ev_mul a x
    filter_upwards [hm, ihx] with z hzm hx h0
    change (a * x).repFn z = 0
    rw [hzm, hx h0, mul_zero]

private theorem polyEvalAt_coeff_of_le {q : ℕ} (P : Polynomial (HoloGerm q)) (z' : Cn q)
    {k : ℕ} (hk : k ≤ P.natDegree) :
    (polyEvalAt P z').coeff k = (P.coeff k).repFn z' := by
  simp only [polyEvalAt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    simp [hbk.symm]
  · intro hk_nmem
    exact False.elim (hk_nmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

private theorem polyEvalAt_coeff_of_gt {q : ℕ} (P : Polynomial (HoloGerm q)) (z' : Cn q)
    {k : ℕ} (hk : P.natDegree < k) :
    (polyEvalAt P z').coeff k = 0 := by
  simp only [polyEvalAt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro b hb
  have hb_le : b ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hne : k ≠ b := by omega
  simp [hne]

private theorem polyEvalAt_eval_eq_sum {q : ℕ} (P : Polynomial (HoloGerm q)) (z' : Cn q) (w : ℂ) :
    (polyEvalAt P z').eval w =
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).repFn z' * w ^ k := by
  simp [polyEvalAt, Polynomial.eval_finsetSum]

private theorem polyEvalAt_monic_ev {q : ℕ} {P : Polynomial (HoloGerm q)} (hP : P.Monic) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), (polyEvalAt P z').Monic ∧ (polyEvalAt P z').natDegree = P.natDegree := by
  have hlead : P.coeff P.natDegree = 1 := hP.leadingCoeff
  filter_upwards [repFn_ev_one (n := q)] with z' hz1
  have hcoeff_lead : (polyEvalAt P z').coeff P.natDegree = 1 := by
    rw [polyEvalAt_coeff_of_le P z' le_rfl, hlead, hz1]
  have hdeg : (polyEvalAt P z').natDegree = P.natDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => polyEvalAt_coeff_of_gt P z' hk)
      (by rw [hcoeff_lead]; exact one_ne_zero)
  refine ⟨?_, hdeg⟩
  change (polyEvalAt P z').coeff (polyEvalAt P z').natDegree = 1
  rw [hdeg, hcoeff_lead]

private theorem polyEvalAt_add_ev {q : ℕ} (A B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (A + B) z' = polyEvalAt A z' + polyEvalAt B z' := by
  let N := max (A + B).natDegree (max A.natDegree B.natDegree) + 1
  have hfin : ∀ᶠ z' in 𝓝 (0 : Cn q), ∀ k ∈ Finset.range N,
      ((A + B).coeff k).repFn z' = (A.coeff k).repFn z' + (B.coeff k).repFn z' :=
    (Filter.eventually_all_finset _).mpr fun k _ => by
      rw [Polynomial.coeff_add]
      exact repFn_ev_add (A.coeff k) (B.coeff k)
  filter_upwards [hfin, repFn_ev_zero (n := q)] with z' hzk hz0
  ext k
  rw [Polynomial.coeff_add]
  by_cases hk : k < N
  · have hsum := hzk k (Finset.mem_range.mpr hk)
    have hLHS : (polyEvalAt (A + B) z').coeff k = ((A + B).coeff k).repFn z' := by
      by_cases h1 : k ≤ (A + B).natDegree
      · exact polyEvalAt_coeff_of_le _ z' h1
      · rw [polyEvalAt_coeff_of_gt _ z' (lt_of_not_ge h1),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h1), hz0]
    have hA : (polyEvalAt A z').coeff k = (A.coeff k).repFn z' := by
      by_cases h1 : k ≤ A.natDegree
      · exact polyEvalAt_coeff_of_le _ z' h1
      · rw [polyEvalAt_coeff_of_gt _ z' (lt_of_not_ge h1),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h1), hz0]
    have hB : (polyEvalAt B z').coeff k = (B.coeff k).repFn z' := by
      by_cases h1 : k ≤ B.natDegree
      · exact polyEvalAt_coeff_of_le _ z' h1
      · rw [polyEvalAt_coeff_of_gt _ z' (lt_of_not_ge h1),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h1), hz0]
    rw [hLHS, hA, hB, hsum]
  · have hk' : N ≤ k := le_of_not_gt hk
    rw [polyEvalAt_coeff_of_gt _ z' (by omega), polyEvalAt_coeff_of_gt _ z' (by omega),
      polyEvalAt_coeff_of_gt _ z' (by omega), add_zero]

private theorem polyEvalAt_C_ev {q : ℕ} (c : HoloGerm q) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (Polynomial.C c) z' = Polynomial.C (c.repFn z') := by
  filter_upwards [repFn_ev_zero (n := q)] with z' _
  ext k
  cases k with
  | zero =>
    rw [polyEvalAt_coeff_of_le _ z' (Nat.zero_le _), Polynomial.coeff_C_zero,
      Polynomial.coeff_C_zero]
  | succ m =>
    have hgt : (Polynomial.C c).natDegree < m + 1 := by
      rw [Polynomial.natDegree_C]
      exact Nat.succ_pos m
    rw [polyEvalAt_coeff_of_gt _ z' hgt, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero m)]

private theorem polyEvalAt_C_mul_ev {q : ℕ} (c : HoloGerm q) (B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (Polynomial.C c * B) z' = Polynomial.C (c.repFn z') * polyEvalAt B z' := by
  let N := B.natDegree + 1
  have hfin : ∀ᶠ z' in 𝓝 (0 : Cn q), ∀ k ∈ Finset.range N,
      (c * B.coeff k).repFn z' = c.repFn z' * (B.coeff k).repFn z' :=
    (Filter.eventually_all_finset _).mpr fun k _ => repFn_ev_mul c (B.coeff k)
  filter_upwards [hfin, repFn_ev_zero (n := q)] with z' hzk hz0
  ext k
  rw [Polynomial.coeff_C_mul]
  by_cases hk : k < N
  · have hdeg_le : (Polynomial.C c * B).natDegree ≤ B.natDegree := Polynomial.natDegree_C_mul_le c B
    have hkB : k ≤ B.natDegree := Nat.lt_succ_iff.mp hk
    have hLHS : (polyEvalAt (Polynomial.C c * B) z').coeff k = (c * B.coeff k).repFn z' := by
      rw [← Polynomial.coeff_C_mul]
      by_cases h1 : k ≤ (Polynomial.C c * B).natDegree
      · exact polyEvalAt_coeff_of_le _ z' h1
      · rw [polyEvalAt_coeff_of_gt _ z' (lt_of_not_ge h1),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h1), hz0]
    rw [hLHS, polyEvalAt_coeff_of_le B z' hkB, hzk k (Finset.mem_range.mpr hk)]
  · have hk_gt : B.natDegree < k := Nat.lt_of_not_ge fun hle => hk (Nat.lt_succ_of_le hle)
    have hgt1 : (Polynomial.C c * B).natDegree < k :=
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_le c B) hk_gt
    rw [polyEvalAt_coeff_of_gt _ z' hgt1, polyEvalAt_coeff_of_gt B z' hk_gt, mul_zero]

private theorem polyEvalAt_X_mul_ev {q : ℕ} (B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (Polynomial.X * B) z' = Polynomial.X * polyEvalAt B z' := by
  filter_upwards [repFn_ev_zero (n := q)] with z' hz0
  ext k
  cases k with
  | zero =>
    rw [polyEvalAt_coeff_of_le _ z' (Nat.zero_le _), Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_X_mul_zero, hz0]
  | succ m =>
    rw [Polynomial.coeff_X_mul]
    have hcoeff : (Polynomial.X * B).coeff (m + 1) = B.coeff m := Polynomial.coeff_X_mul B m
    by_cases hB0 : B = 0
    · subst hB0
      simp [polyEvalAt, hz0]
    · have hdeg_XB : (Polynomial.X * B).natDegree = B.natDegree + 1 := by
        rw [mul_comm, Polynomial.natDegree_mul_X hB0]
      by_cases hm : m ≤ B.natDegree
      · rw [polyEvalAt_coeff_of_le _ z' (by rw [hdeg_XB]; omega), hcoeff,
          polyEvalAt_coeff_of_le B z' hm]
      · have hm_gt : B.natDegree < m := lt_of_not_ge hm
        rw [polyEvalAt_coeff_of_gt _ z' (by rw [hdeg_XB]; omega),
          polyEvalAt_coeff_of_gt B z' hm_gt]

private theorem polyEvalAt_mul_ev {q : ℕ} (A B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (A * B) z' = polyEvalAt A z' * polyEvalAt B z' := by
  induction A using Polynomial.induction_on' with
  | add A₁ A₂ ih₁ ih₂ =>
    rw [add_mul]
    filter_upwards [polyEvalAt_add_ev (A₁ * B) (A₂ * B), polyEvalAt_add_ev A₁ A₂, ih₁, ih₂] with
      z' ha1 ha2 h1 h2
    rw [ha1, ha2, h1, h2, add_mul]
  | monomial n c =>
    induction n with
    | zero =>
      simpa only [Polynomial.monomial_zero_left] using
        (by
          filter_upwards [polyEvalAt_C_mul_ev c B, polyEvalAt_C_ev c] with z' hcm hc
          rw [hcm, hc])
    | succ m ihm =>
      have hX_mon : Polynomial.monomial (m + 1) c = Polynomial.X * Polynomial.monomial m c := by
        ext k
        cases k with
        | zero => simp [Polynomial.coeff_monomial]
        | succ k' => rw [Polynomial.coeff_X_mul]; simp [Polynomial.coeff_monomial]
      have hX_ev : ∀ᶠ z' in 𝓝 (0 : Cn q),
          polyEvalAt (Polynomial.X : Polynomial (HoloGerm q)) z' = Polynomial.X := by
        filter_upwards [polyEvalAt_X_mul_ev (1 : Polynomial (HoloGerm q)),
          polyEvalAt_C_ev (1 : HoloGerm q), repFn_ev_one (n := q)] with z' hX h1 hz1
        have h1_eq : polyEvalAt (1 : Polynomial (HoloGerm q)) z' = 1 := by
          change polyEvalAt (Polynomial.C 1) z' = 1
          rw [h1, hz1, Polynomial.C_1]
        rw [mul_one] at hX
        rw [hX, h1_eq, mul_one]
      rw [hX_mon, mul_assoc]
      filter_upwards [polyEvalAt_X_mul_ev (Polynomial.monomial m c * B),
        polyEvalAt_X_mul_ev (Polynomial.monomial m c), hX_ev, ihm] with z' h1 h2 hX ih
      rw [h1, h2, ih, mul_assoc]

private theorem polyEvalAt_derivative_ev {q : ℕ} (P : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt P.derivative z' = (polyEvalAt P z').derivative := by
  let N := P.natDegree + 2
  have hfin : ∀ᶠ z' in 𝓝 (0 : Cn q), ∀ k ∈ Finset.range N,
      (P.derivative.coeff k).repFn z' = ((k + 1 : ℕ) : ℂ) * (P.coeff (k + 1)).repFn z' :=
    (Filter.eventually_all_finset _).mpr fun k _ => by
      have h1 : P.derivative.coeff k = ((k + 1 : ℕ) : ℂ) • P.coeff (k + 1) := by
        rw [Polynomial.coeff_derivative]
        calc P.coeff (k + 1) * (↑k + 1)
            = P.coeff (k + 1) * ((k + 1 : ℕ) : HoloGerm q) := by push_cast; rfl
          _ = ((k + 1 : ℕ) : HoloGerm q) * P.coeff (k + 1) := mul_comm _ _
          _ = algebraMap ℂ (HoloGerm q) ((k + 1 : ℕ) : ℂ) * P.coeff (k + 1) := by rw [map_natCast]
          _ = ((k + 1 : ℕ) : ℂ) • P.coeff (k + 1) := (Algebra.smul_def _ _).symm
      rw [h1]
      exact repFn_ev_smul ((k + 1 : ℕ) : ℂ) (P.coeff (k + 1))
  filter_upwards [hfin, repFn_ev_zero (n := q)] with z' hzk hz0
  ext k
  rw [Polynomial.coeff_derivative]
  by_cases hk : k < N
  · have hLHS : (polyEvalAt P.derivative z').coeff k = (P.derivative.coeff k).repFn z' := by
      by_cases h1 : k ≤ P.derivative.natDegree
      · exact polyEvalAt_coeff_of_le _ z' h1
      · rw [polyEvalAt_coeff_of_gt _ z' (lt_of_not_ge h1),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h1), hz0]
    have hP : (polyEvalAt P z').coeff (k + 1) = (P.coeff (k + 1)).repFn z' := by
      by_cases h1 : k + 1 ≤ P.natDegree
      · exact polyEvalAt_coeff_of_le _ z' h1
      · rw [polyEvalAt_coeff_of_gt _ z' (lt_of_not_ge h1),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h1), hz0]
    rw [hLHS, hP, hzk k (Finset.mem_range.mpr hk)]
    push_cast
    ring
  · have hk' : N ≤ k := le_of_not_gt hk
    have hdeg_le : P.derivative.natDegree ≤ P.natDegree :=
      (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)
    rw [polyEvalAt_coeff_of_gt _ z' (by omega), polyEvalAt_coeff_of_gt _ z' (by omega), zero_mul]

private theorem distinguished_roots_lt_ev {q : ℕ} {P : Polynomial (HoloGerm q)}
    (hP : Weierstrass.WeierstrassPrep.IsDistinguishedPoly P)
    (hdeg : 1 ≤ P.natDegree) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), ∀ w : ℂ, (polyEvalAt P z').eval w = 0 → ‖w‖ < ε := by
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let B : ℝ := δ ^ P.natDegree / (P.natDegree : ℝ)
  have hB_pos : 0 < B := div_pos (pow_pos hδ_pos _) (Nat.cast_pos.mpr (by omega))
  have hcoeff_small : ∀ᶠ z' in 𝓝 (0 : Cn q),
      ∀ k ∈ Finset.range P.natDegree, ‖(P.coeff k).repFn z'‖ < B :=
    (Filter.eventually_all_finset _).mpr fun k hk => by
      have hk_lt : k < P.natDegree := Finset.mem_range.mp hk
      have hmem : P.coeff k ∈ maxIdeal q := hP.mem hk_lt
      have hev0 : (P.coeff k).eval0 = 0 := (mem_maxIdeal_iff _).mp hmem
      have hcont : ContinuousAt (fun z' => ‖(P.coeff k).repFn z'‖) 0 :=
        ((P.coeff k).differentiableOn_repFn.continuousOn.continuousAt
          ((P.coeff k).isOpen_repDom.mem_nhds (P.coeff k).zero_mem_repDom)).norm
      have h0 : ‖(P.coeff k).repFn 0‖ = 0 := by rw [repFn_zero_at_zero, hev0, norm_zero]
      exact hcont.eventually
        (show ∀ᶠ y : ℝ in 𝓝 ‖(P.coeff k).repFn 0‖, y < B by rw [h0]; exact Iio_mem_nhds hB_pos)
  filter_upwards [polyEvalAt_monic_ev hP.monic, hcoeff_small] with z' ⟨hmon, hdeg_z⟩ hsmall w hw
  by_contra hnot
  have hw_ge : δ ≤ ‖w‖ := le_trans hδ_lt_ε.le (not_lt.mp hnot)
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hδ_pos hw_ge
  have hpow_ge : ∀ k < P.natDegree, δ ^ P.natDegree ≤ ‖w‖ ^ (P.natDegree - k) := fun k hk =>
    calc δ ^ P.natDegree
        ≤ δ ^ (P.natDegree - k) :=
          pow_le_pow_of_le_one hδ_pos.le hδ_le1 (Nat.sub_le _ _)
      _ ≤ ‖w‖ ^ (P.natDegree - k) := pow_le_pow_left₀ hδ_pos.le hw_ge _
  have heval : ∑ k ∈ Finset.range P.natDegree, (P.coeff k).repFn z' * w ^ k + w ^ P.natDegree = 0 := by
    rw [polyEvalAt_eval_eq_sum] at hw
    rw [Finset.sum_range_succ] at hw
    have hlead1 : (P.coeff P.natDegree).repFn z' = 1 := by
      rw [← polyEvalAt_coeff_of_le P z' le_rfl, ← hdeg_z]
      exact hmon.leadingCoeff
    rw [hlead1, one_mul] at hw
    exact hw
  have hneg : w ^ P.natDegree = -∑ k ∈ Finset.range P.natDegree, (P.coeff k).repFn z' * w ^ k :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact heval)
  have hwn : ‖w‖ ^ P.natDegree =
      ‖∑ k ∈ Finset.range P.natDegree, (P.coeff k).repFn z' * w ^ k‖ := by
    rw [← norm_pow, hneg, norm_neg]
  have hterm_lt : ∀ k ∈ Finset.range P.natDegree,
      ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k < ‖w‖ ^ P.natDegree / (P.natDegree : ℝ) := by
    intro k hk
    have hk_lt : k < P.natDegree := Finset.mem_range.mp hk
    have hc_lt : ‖(P.coeff k).repFn z'‖ < ‖w‖ ^ (P.natDegree - k) / (P.natDegree : ℝ) :=
      lt_of_lt_of_le (hsmall k hk)
        (div_le_div_of_nonneg_right (hpow_ge k hk_lt) (Nat.cast_nonneg _))
    have hwk_pos : 0 < ‖w‖ ^ k := pow_pos hw_pos k
    calc ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k
        < (‖w‖ ^ (P.natDegree - k) / (P.natDegree : ℝ)) * ‖w‖ ^ k :=
          mul_lt_mul_of_pos_right hc_lt hwk_pos
      _ = (‖w‖ ^ (P.natDegree - k) * ‖w‖ ^ k) / (P.natDegree : ℝ) := by ring
      _ = ‖w‖ ^ P.natDegree / (P.natDegree : ℝ) := by
          rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
  have hne_zero : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlt : ‖w‖ ^ P.natDegree < ‖w‖ ^ P.natDegree := by
    calc ‖w‖ ^ P.natDegree
        ≤ ∑ k ∈ Finset.range P.natDegree, ‖(P.coeff k).repFn z' * w ^ k‖ := by
          rw [hwn]; exact norm_sum_le _ _
      _ = ∑ k ∈ Finset.range P.natDegree, ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_pow]
      _ < ∑ _k ∈ Finset.range P.natDegree, ‖w‖ ^ P.natDegree / (P.natDegree : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hdeg⟩ hterm_lt
      _ = ‖w‖ ^ P.natDegree := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hne_zero]
  exact lt_irrefl _ hlt

private theorem exists_polydisc_sub_nhds {q n : ℕ} (hq : q ≤ n) {N : Set (Cn n)}
    (hN : N ∈ 𝓝 (0 : Cn n)) :
    ∃ (r' : Fin q → ℝ) (r'' : Fin (n - q) → ℝ),
      (∀ i, 0 < r' i) ∧ (∀ j, 0 < r'' j) ∧ cylinderSet (polydisc r') (polydisc r'') ⊆ N := by
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp hN
  let r : ℝ := ρ / (2 * (n + 1))
  have hr_pos : 0 < r := div_pos hρ_pos (by positivity)
  refine ⟨fun _ => r, fun _ => r, fun _ => hr_pos, fun _ => hr_pos, ?_⟩
  exact (cylinderSet_polydisc_subset_ball hq hρ_pos).trans hball

private theorem exists_polydisc_sub_nhds_q {q : ℕ} {N : Set (Cn q)} (hN : N ∈ 𝓝 (0 : Cn q)) :
    ∃ r' : Fin q → ℝ, (∀ i, 0 < r' i) ∧ polydisc r' ⊆ N := by
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp hN
  let r : ℝ := ρ / (2 * (q + 1))
  have hr_pos : 0 < r := div_pos hρ_pos (by positivity)
  refine ⟨fun _ => r, fun _ => hr_pos, fun z' hz' => hball ?_⟩
  have hcyl : combineCoords z' (0 : Cn (q - q)) ∈
      cylinderSet (polydisc fun _ : Fin q => r) (polydisc fun _ : Fin (q - q) => r) := by
    refine ⟨?_, ?_⟩
    · rwa [projFirst_combineCoords (le_refl q)]
    · rw [projRest_combineCoords]
      exact zero_mem_polydisc fun _ => hr_pos
  have hmem := cylinderSet_polydisc_subset_ball (le_refl q) hρ_pos hcyl
  have hcombine : combineCoords z' (0 : Cn (q - q)) = z' := by
    apply Cn.ext
    intro i
    have hi : i.val < q := i.isLt
    change (if h : (i : ℕ) < q then z' ⟨i, h⟩ else 0) = z' i
    simp [hi]
  rwa [hcombine] at hmem

private theorem diffOn_cn_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    {f : Fin m → E → ℂ} {U : Set E} (hf : ∀ j : Fin m, DifferentiableOn ℂ (f j) U) :
    DifferentiableOn ℂ (fun x => Cn.mk fun j => f j x) U := by
  have heq : (fun x => Cn.mk fun j => f j x) = fun x => ∑ j : Fin m, (f j x) • (Cn.e j : Cn m) := by
    ext x j
    simp [Finset.sum_apply, Cn.e, Pi.single_apply]
  rw [heq]
  exact diffOn_finset_sum fun j _ => (hf j).smul (differentiableOn_const (Cn.e j : Cn m))

private theorem isComplexManifoldAt_comp_cle {n d : ℕ} {S : Set (Cn n)} {w : Cn n}
    (h : IsComplexManifoldAt d S w) (B : Cn n ≃L[ℂ] Cn n) :
    IsComplexManifoldAt d (B '' S) (B w) := by
  obtain ⟨hwS, W, O, φ, ψ, hWo, hwW, hOo, hφ, hψ, himg, hleft⟩ := h
  refine ⟨⟨w, hwS, rfl⟩, B.symm ⁻¹' W, O, fun u => B (φ u), fun z => ψ (B.symm z),
    hWo.preimage B.symm.continuous, by simpa using hwW, hOo,
    B.differentiable.comp_differentiableOn hφ,
    hψ.comp B.symm.differentiable.differentiableOn (fun _ hz => hz), ?_, fun u hu => ?_⟩
  · ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨u, huO, rfl⟩
      have hφ_mem : φ u ∈ S ∩ W := himg ▸ ⟨u, huO, rfl⟩
      exact ⟨⟨φ u, hφ_mem.1, rfl⟩, by simpa using hφ_mem.2⟩
    · rintro ⟨⟨y, hyS, rfl⟩, hyW⟩
      have hyW' : y ∈ W := by simpa using hyW
      have hy_im : y ∈ φ '' O := himg ▸ ⟨hyS, hyW'⟩
      obtain ⟨u, huO, rfl⟩ := hy_im
      exact ⟨u, huO, rfl⟩
  · dsimp only
    rw [B.symm_apply_apply]
    exact hleft u hu

private theorem prime_germ_transfer_cle {n : ℕ} {p : Ideal (HoloGerm n)} (D : PrimeParamData p)
    {X_rep : Set (Cn n)} (hX_eq : SetGerm.ofSet X_rep = idealZeroGerm D.p')
    (hX_dim : (idealZeroGerm D.p').dimWithBot = (D.q : WithBot ℕ))
    (hX_dense : ∃ W₀ : Set (Cn n), IsOpen W₀ ∧ (0 : Cn n) ∈ W₀ ∧
      ∀ W : Set (Cn n), IsOpen W → (0 : Cn n) ∈ W → W ⊆ W₀ →
        X_rep ∩ W ⊆ closure {w ∈ X_rep ∩ W | IsComplexManifoldAt D.q X_rep w}) :
    (idealZeroGerm p).IsAnalyticGerm ∧
    (idealZeroGerm p).dimWithBot = (D.q : WithBot ℕ) ∧
    ∀ Y : Set (Cn n), SetGerm.ofSet Y = idealZeroGerm p →
      ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ (0 : Cn n) ∈ U₀ ∧
        ∀ U : Set (Cn n), IsOpen U → (0 : Cn n) ∈ U → U ⊆ U₀ →
          Y ∩ U ⊆ closure {z ∈ Y ∩ U | IsComplexManifoldAt D.q Y z} := by
  have hAna : (idealZeroGerm p).IsAnalyticGerm := isAnalyticGerm_idealZeroGerm_all p
  have hA_comap : idealZeroGerm D.p' = SetGerm.mapCLE D.A (idealZeroGerm p) :=
    idealZeroGerm_comap_comapCLE D.A p
  have hLB : IsLocalBiholo n Set.univ Set.univ 0 0 (D.A : Cn n → Cn n) (D.A.symm : Cn n → Cn n) :=
    { isOpen_left := isOpen_univ
      isOpen_right := isOpen_univ
      mem_left := Set.mem_univ 0
      mem_right := Set.mem_univ 0
      holo_fwd := D.A.differentiable.differentiableOn
      holo_bwd := D.A.symm.differentiable.differentiableOn
      map_pt := map_zero D.A
      inv_pt := map_zero D.A.symm
      left_inv := Filter.Eventually.of_forall fun z => D.A.symm_apply_apply z
      right_inv := Filter.Eventually.of_forall fun z => D.A.apply_symm_apply z }
  have hdim_p : (idealZeroGerm p).dimWithBot = (D.q : WithBot ℕ) := by
    obtain ⟨Y₀, hY₀⟩ := Quotient.exists_rep (idealZeroGerm p)
    have hY₀_eq : SetGerm.ofSet Y₀ = idealZeroGerm p := hY₀
    have hcomap_eq : comapGerm (D.A.symm : Cn n → Cn n) hLB.continuousAt_bwd hLB.inv_pt
        (idealZeroGerm p) = idealZeroGerm D.p' := by
      rw [← hY₀_eq, comapGerm_ofSet, hA_comap, ← hY₀_eq, SetGerm.mapCLE_ofSet]
      congr 1
      ext w
      exact ⟨fun h => ⟨D.A.symm w, h, D.A.apply_symm_apply w⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    have hdw := dimWithBot_comapGerm hLB (idealZeroGerm p)
    rw [hcomap_eq, hX_dim] at hdw
    exact hdw.symm
  refine ⟨hAna, hdim_p, ?_⟩
  intro Y hY
  have hAY : (SetGerm.ofSet ((D.A : Cn n → Cn n) '' Y) : SetGerm0 n) = SetGerm.ofSet X_rep := by
    rw [← SetGerm.mapCLE_ofSet D.A Y, hY, ← hA_comap, hX_eq]
  rw [SetGerm.ofSet_eq_iff] at hAY
  obtain ⟨N₁, hN₁_iff, hN₁o, h0N₁⟩ := eventually_nhds_iff.mp hAY
  obtain ⟨W₀, hW₀o, h0W₀, hW₀_dense⟩ := hX_dense
  refine ⟨D.A ⁻¹' (W₀ ∩ N₁), (hW₀o.inter hN₁o).preimage D.A.continuous,
    by simpa using ⟨h0W₀, h0N₁⟩, ?_⟩
  intro U hUo h0U hUU₀ z hz
  let W : Set (Cn n) := D.A.symm ⁻¹' U
  have hWo : IsOpen W := hUo.preimage D.A.symm.continuous
  have h0W : (0 : Cn n) ∈ W := by simpa [W] using h0U
  have hWW₀ : W ⊆ W₀ := by
    intro w hw
    have hwU : D.A.symm w ∈ U := hw
    have hwU₀ := hUU₀ hwU
    change D.A (D.A.symm w) ∈ W₀ ∩ N₁ at hwU₀
    rw [D.A.apply_symm_apply] at hwU₀
    exact hwU₀.1
  have hWN₁ : W ⊆ N₁ := by
    intro w hw
    have hwU₀ := hUU₀ hw
    change D.A (D.A.symm w) ∈ W₀ ∩ N₁ at hwU₀
    rw [D.A.apply_symm_apply] at hwU₀
    exact hwU₀.2
  have hW_eq : X_rep ∩ W = (D.A '' Y) ∩ W := by
    ext w
    constructor
    · rintro ⟨hwX, hwW⟩
      exact ⟨(hN₁_iff w (hWN₁ hwW)).mpr hwX, hwW⟩
    · rintro ⟨hwAY, hwW⟩
      exact ⟨(hN₁_iff w (hWN₁ hwW)).mp hwAY, hwW⟩
  have hzW : D.A z ∈ X_rep ∩ W := by
    rw [hW_eq]
    exact ⟨⟨z, hz.1, rfl⟩, by simpa [W] using hz.2⟩
  have hz_cl := hW₀_dense W hWo h0W hWW₀ hzW
  have him := image_closure_subset_closure_image D.A.symm.continuous
    ⟨D.A z, hz_cl, D.A.symm_apply_apply z⟩
  refine closure_mono ?_ him
  rintro y ⟨w, ⟨⟨hwX, hwW⟩, hman⟩, rfl⟩
  have hman_AY : IsComplexManifoldAt D.q ((D.A : Cn n → Cn n) '' Y) w :=
    hman.congr_nhd hWo hwW hW_eq
  have hman_Y' := isComplexManifoldAt_comp_cle hman_AY D.A.symm
  have hsym_im : (D.A.symm : Cn n → Cn n) '' ((D.A : Cn n → Cn n) '' Y) = Y := by
    ext u
    simp
  rw [hsym_im] at hman_Y'
  have hwAY : w ∈ (D.A : Cn n → Cn n) '' Y := (hN₁_iff w (hWN₁ hwW)).mpr hwX
  obtain ⟨u, huY, hu_eq⟩ := hwAY
  have hsym_w : D.A.symm w = u := by rw [← hu_eq, D.A.symm_apply_apply]
  exact ⟨⟨by rwa [hsym_w], hwW⟩, hman_Y'⟩

private theorem prime_germ_smooth_locus_dim_q_zero {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (D : PrimeParamData p) (hq0 : D.q = 0) :
    (idealZeroGerm p).IsAnalyticGerm ∧
    (idealZeroGerm p).dimWithBot = (D.q : WithBot ℕ) ∧
    ∀ Y : Set (Cn n), SetGerm.ofSet Y = idealZeroGerm p →
      ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ (0 : Cn n) ∈ U₀ ∧
        ∀ U : Set (Cn n), IsOpen U → (0 : Cn n) ∈ U → U ⊆ U₀ →
          Y ∩ U ⊆ closure {z ∈ Y ∩ U | IsComplexManifoldAt D.q Y z} := by
  have hp' : D.p'.IsPrime := hp.comap _
  have hcn0 : ∀ z' : Cn D.q, z' = 0 := fun z' => by
    apply Cn.ext
    intro i
    exact False.elim (Nat.not_lt_zero i.val (hq0 ▸ i.isLt))
  have hmax0 : ∀ a : HoloGerm D.q, a ∈ maxIdeal D.q → a = 0 := fun a ha => by
    have hev0 : a.eval0 = 0 := (mem_maxIdeal_iff a).mp ha
    apply Subtype.ext
    rw [← a.coe_repFn, ← (0 : HoloGerm D.q).coe_repFn, Filter.Germ.coe_eq]
    refine Filter.Eventually.of_forall fun z' => ?_
    have h00 : (0 : HoloGerm D.q).eval0 = 0 := rfl
    rw [hcn0 z', repFn_zero_at_zero, hev0, repFn_zero_at_zero, h00]
  have hcoord_mem : ∀ i : Fin n, coordGerm n i ∈ D.p' := by
    intro i
    let j : Fin (n - D.q) := ⟨i.val, by omega⟩
    have hPj : D.P_coord j = Polynomial.X ^ (D.P_coord j).natDegree := by
      ext k
      rw [Polynomial.coeff_X_pow]
      by_cases hk_eq : k = (D.P_coord j).natDegree
      · subst hk_eq
        simp [(D.hP_coord_dist j).monic.leadingCoeff]
      · by_cases hk_lt : k < (D.P_coord j).natDegree
        · simp [hk_eq, hmax0 _ ((D.hP_coord_dist j).mem hk_lt)]
        · have hk_gt : (D.P_coord j).natDegree < k := by omega
          simp [hk_eq, Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt]
    have hdeg_pos : 1 ≤ (D.P_coord j).natDegree := by
      by_contra h0
      have hd0 : (D.P_coord j).natDegree = 0 := by omega
      rw [hd0, pow_zero] at hPj
      have h1 : (1 : HoloGerm n) ∈ D.p' := by
        have hm : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ D.p' := D.hP_coord_mem j
        rw [hPj, map_one] at hm
        exact hm
      exact hp'.ne_top (Ideal.eq_top_of_isUnit_mem D.p' h1 isUnit_one)
    have hpow : coordGerm n i ^ (D.P_coord j).natDegree ∈ D.p' := by
      have hm : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ D.p' := D.hP_coord_mem j
      rw [hPj, map_pow] at hm
      change (Polynomial.eval₂ (embedHoloGermUp D.hq_le).toRingHom
        (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩) Polynomial.X) ^
        (D.P_coord j).natDegree ∈ D.p' at hm
      rw [Polynomial.eval₂_X] at hm
      have hidx : (⟨D.q + j.val, by have := j.isLt; omega⟩ : Fin n) = i := Fin.ext (by simp [j, hq0])
      rw [hidx] at hm
      exact hm
    exact hp'.mem_of_pow_mem _ hpow
  obtain ⟨_, _, M, g, _, _, hspan, _, _, _, _⟩ := exists_polydisc_primeParam_rep hp D
  have hX_zero : SetGerm.ofSet ({(0 : Cn n)} : Set (Cn n)) = idealZeroGerm D.p' := by
    have hle1 : SetGerm.ofSet ({(0 : Cn n)} : Set (Cn n)) ≤ idealZeroGerm D.p' := by
      refine mem_base_ofSet_singleton_le (isAnalyticGerm_idealZeroGerm_all D.p') ?_
      intro hbot
      have h1_van : (1 : HoloGerm n) ∈ vanishingIdeal (idealZeroGerm D.p') := by
        rw [hbot, mem_vanishingIdeal_iff]
        exact bot_le
      rw [vanishingIdeal_idealZeroGerm_of_isPrime hp'] at h1_van
      exact hp'.ne_top (Ideal.eq_top_of_isUnit_mem D.p' h1_van isUnit_one)
    have hle2 : idealZeroGerm D.p' ≤ SetGerm.ofSet ({(0 : Cn n)} : Set (Cn n)) := by
      rw [hspan, idealZeroGerm_span, genZeroGerm, SetGerm.ofSet_le_iff]
      have hfin : ∀ᶠ z in 𝓝 (0 : Cn n),
          ∀ i : Fin n, ((∀ l : Fin M, (g l).repFn z = 0) → z i = 0) :=
        Filter.eventually_all.mpr fun i => by
          have hv := repFn_vanish_of_mem_span (hspan ▸ hcoord_mem i)
          filter_upwards [hv, repFn_ev_coord i] with z hzv hzc hg0
          rw [← hzc, hzv hg0]
      filter_upwards [hfin] with z hz hg0
      rw [Set.mem_singleton_iff]
      apply Cn.ext
      intro i
      exact hz i hg0
    exact le_antisymm hle1 hle2
  have hX_eq : SetGerm.ofSet ({(0 : Cn n)} : Set (Cn n)) = idealZeroGerm D.p' := hX_zero
  have hX_dim : (idealZeroGerm D.p').dimWithBot = (D.q : WithBot ℕ) := by
    rw [← hX_eq]
    have hsub : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by
      ext; simp
    rw [hsub, SetGerm.dimWithBot_submodule]
    simp [hq0]
  have hX_dense : ∃ W₀ : Set (Cn n), IsOpen W₀ ∧ (0 : Cn n) ∈ W₀ ∧
      ∀ W : Set (Cn n), IsOpen W → (0 : Cn n) ∈ W → W ⊆ W₀ →
        ({(0 : Cn n)} : Set (Cn n)) ∩ W ⊆
          closure {w ∈ ({(0 : Cn n)} : Set (Cn n)) ∩ W | IsComplexManifoldAt D.q {(0 : Cn n)} w} := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ 0, fun W _ _ _ w hw => ?_⟩
    obtain rfl : w = 0 := hw.1
    apply subset_closure
    refine ⟨hw, ?_⟩
    rw [hq0]
    refine ⟨rfl, Set.univ, Set.univ, fun _ => (0 : Cn n), fun _ => (0 : Cn 0), isOpen_univ,
      Set.mem_univ 0, isOpen_univ, differentiableOn_const _, differentiableOn_const _, ?_,
      fun u _ => Cn.ext fun i => Fin.elim0 i⟩
    ext z
    simp
  exact prime_germ_transfer_cle D hX_eq hX_dim hX_dense

private theorem prime_germ_smooth_locus_dim_q_eq_n {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (D : PrimeParamData p) (hqn : D.q = n) :
    (idealZeroGerm p).IsAnalyticGerm ∧
    (idealZeroGerm p).dimWithBot = (D.q : WithBot ℕ) ∧
    ∀ Y : Set (Cn n), SetGerm.ofSet Y = idealZeroGerm p →
      ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ (0 : Cn n) ∈ U₀ ∧
        ∀ U : Set (Cn n), IsOpen U → (0 : Cn n) ∈ U → U ⊆ U₀ →
          Y ∩ U ⊆ closure {z ∈ Y ∩ U | IsComplexManifoldAt D.q Y z} := by
  have _ := hp
  have hproj_comb : ∀ z : Cn n, combineCoordsLeftCLM n D.q (projFirst D.q z) = z := fun z => by
    have hcomb : combineCoordsLeftCLM n D.q (projFirst D.q z) = combineCoords (projFirst D.q z) 0 := rfl
    rw [hcomb]
    apply Cn.ext
    intro i
    have hi : i.val < D.q := by rw [hqn]; exact i.isLt
    simp [combineCoords, projFirst, hi]
  have hp'_bot : D.p' = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    let L : Cn D.q →L[ℂ] Cn n := combineCoordsLeftCLM n D.q
    let fq : HoloGerm D.q :=
      HoloGerm.ofHoloOn (fun w : Cn D.q => f.repFn (L w))
        (f.isOpen_repDom.preimage L.continuous) (by simpa [map_zero] using f.zero_mem_repDom)
        (f.differentiableOn_repFn.comp L.differentiable.differentiableOn fun _ hw => hw)
    have hemb : embedHoloGermUp D.hq_le fq = f := by
      apply Subtype.ext
      rw [← (embedHoloGermUp D.hq_le fq).coe_repFn, ← f.coe_repFn, Filter.Germ.coe_eq]
      have hfq : fq.repFn =ᶠ[𝓝 (0 : Cn D.q)] fun w => f.repFn (L w) :=
        Filter.Germ.coe_eq.mp fq.coe_repFn
      have hp_tend : Filter.Tendsto (projFirst D.q) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn D.q)) := by
        simpa using (projFirst D.q).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
      filter_upwards [repFn_ev_embedUp D.hq_le fq, hp_tend.eventually hfq] with z hz1 hz2
      rw [hz1, hz2, hproj_comb z]
    have hq0 : (Ideal.Quotient.mk D.p') (embedHoloGermUp D.hq_le fq) =
        (Ideal.Quotient.mk D.p') (embedHoloGermUp D.hq_le 0) := by
      rw [hemb, Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      simp only [map_zero]
    have hfq0 : fq = 0 := D.inj_base hq0
    rw [Ideal.mem_bot, ← hemb, hfq0, map_zero]
  have hX_eq : (SetGerm.ofSet (Set.univ : Set (Cn n)) : SetGerm0 n) = idealZeroGerm D.p' := by
    rw [hp'_bot, idealZeroGerm_bot, SetGerm.ofSet_univ]
  have hX_dim : (idealZeroGerm D.p').dimWithBot = (D.q : WithBot ℕ) := by
    rw [← hX_eq]
    have hsub : (Set.univ : Set (Cn n)) = ((⊤ : Submodule ℂ (Cn n)) : Set (Cn n)) := rfl
    rw [hsub, SetGerm.dimWithBot_submodule, finrank_top, finrank_euclideanSpace_fin, hqn]
  have hX_dense : ∃ W₀ : Set (Cn n), IsOpen W₀ ∧ (0 : Cn n) ∈ W₀ ∧
      ∀ W : Set (Cn n), IsOpen W → (0 : Cn n) ∈ W → W ⊆ W₀ →
        (Set.univ : Set (Cn n)) ∩ W ⊆
          closure {w ∈ (Set.univ : Set (Cn n)) ∩ W | IsComplexManifoldAt D.q (Set.univ : Set (Cn n)) w} := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ 0, fun W _ _ _ w hw => ?_⟩
    apply subset_closure
    refine ⟨hw, Set.mem_univ w, Set.univ, Set.univ, combineCoordsLeftCLM n D.q, projFirst D.q,
      isOpen_univ, Set.mem_univ w, isOpen_univ,
      (combineCoordsLeftCLM n D.q).differentiable.differentiableOn,
      (projFirst D.q).differentiable.differentiableOn, ?_, fun u _ => ?_⟩
    · ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.inter_self, iff_true]
      exact ⟨projFirst D.q z, hproj_comb z⟩
    · change projFirst D.q (combineCoords u 0) = u
      exact projFirst_combineCoords D.hq_le u 0
  exact prime_germ_transfer_cle D hX_eq hX_dim hX_dense

private structure FullNhdProps {n M : ℕ} {p : Ideal (HoloGerm n)} (D : PrimeParamData p)
    (ρ' : Fin D.q → ℝ) (ρ'' : Fin (n - D.q) → ℝ) (g : Fin M → HoloGerm n) (z : Cn n) : Prop where
  in_cyl : z ∈ cylinderSet (polydisc ρ') (polydisc ρ'')
  in_ξ_dom : z ∈ D.ξ.repDom
  in_g_dom : ∀ l : Fin M, z ∈ (g l).repDom
  ξ_eq : D.ξ.repFn z = ∑ j : Fin (n - D.q), D.c_prim j * projRest D.q z j
  P_prim_eq : (evalPolyHoloGerm D.hq_le D.ξ D.P_prim).repFn z =
    (polyEvalAt D.P_prim (projFirst D.q z)).eval (D.ξ.repFn z)
  P_coord_eq : ∀ j : Fin (n - D.q), (polyToHoloGermAt D.hq_le j (D.P_coord j)).repFn z =
    (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval (projRest D.q z j)
  Q_coord_eq : ∀ j : Fin (n - D.q),
    (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
      evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)).repFn z =
      D.δ.repFn (projFirst D.q z) * projRest D.q z j -
        (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval (D.ξ.repFn z)
  P_prim_van : (∀ l : Fin M, (g l).repFn z = 0) →
    (evalPolyHoloGerm D.hq_le D.ξ D.P_prim).repFn z = 0
  P_coord_van : (∀ l : Fin M, (g l).repFn z = 0) →
    ∀ j : Fin (n - D.q), (polyToHoloGermAt D.hq_le j (D.P_coord j)).repFn z = 0
  Q_coord_van : (∀ l : Fin M, (g l).repFn z = 0) →
    ∀ j : Fin (n - D.q),
      (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
        evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)).repFn z = 0

private structure BaseNhdProps {n : ℕ} {p : Ideal (HoloGerm n)} (D : PrimeParamData p)
    (r'₀ ρ' : Fin D.q → ℝ) (r'' : Fin (n - D.q) → ℝ) (z' : Cn D.q) : Prop where
  in_r'₀ : z' ∈ polydisc r'₀
  in_ρ' : z' ∈ polydisc ρ'
  in_d_dom : z' ∈ D.d.repDom
  in_δ_dom : z' ∈ D.δ.repDom
  in_discRes_dom : z' ∈ D.discRes.repDom
  d_mul : D.d.repFn z' = D.δ.repFn z' * D.discRes.repFn z'
  P_prim_dom : ∀ k ∈ Finset.range (D.P_prim.natDegree + 1), z' ∈ (D.P_prim.coeff k).repDom
  Q_coord_dom : ∀ j : Fin (n - D.q),
    ∀ k ∈ Finset.range ((D.Q_coord j).natDegree + 1), z' ∈ ((D.Q_coord j).coeff k).repDom
  P_prim_monic : (polyEvalAt D.P_prim z').Monic
  P_prim_deg : (polyEvalAt D.P_prim z').natDegree = D.P_prim.natDegree
  P_coord_monic : ∀ j : Fin (n - D.q), (polyEvalAt (D.P_coord j) z').Monic
  P_coord_roots_lt : ∀ j : Fin (n - D.q), ∀ w : ℂ,
    (polyEvalAt (D.P_coord j) z').eval w = 0 → ‖w‖ < r'' j / 2
  bez_eq : polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
    polyEvalAt D.V_bez z' * (polyEvalAt D.P_prim z').derivative =
    Polynomial.C (D.discRes.repFn z')

private structure PrimeRepPolydisc {n : ℕ} {p : Ideal (HoloGerm n)} (D : PrimeParamData p) where
  ρ' : Fin D.q → ℝ
  ρ'' : Fin (n - D.q) → ℝ
  r'₀ : Fin D.q → ℝ
  r' : Fin D.q → ℝ
  r'' : Fin (n - D.q) → ℝ
  M : ℕ
  g : Fin M → HoloGerm n
  hρ'_pos : ∀ i, 0 < ρ' i
  hr'_pos : ∀ i, 0 < r' i
  hr''_pos : ∀ j, 0 < r'' j
  hspan : D.p' = Ideal.span (Set.range g)
  hsub_full : cylinderSet (polydisc r'₀) (polydisc r'') ⊆ {z | FullNhdProps D ρ' ρ'' g z}
  hsub_q : polydisc r' ⊆ {z' | BaseNhdProps D r'₀ ρ' r'' z'}
  hrep_root : ∀ z' ∈ polydisc ρ', D.d.repFn z' ≠ 0 →
    ∀ w : ℂ, (polyEvalAt D.P_prim z').eval w = 0 →
      let z'' : Cn (n - D.q) := Cn.mk fun j =>
        (polyEvalAt (D.Q_coord j) z').eval w / D.δ.repFn z'
      z'' ∈ polydisc ρ'' ∧
      (∀ j : Fin (n - D.q), (polyEvalAt (D.P_coord j) z').eval (z'' j) = 0) ∧
      (∀ l : Fin M, (g l).repFn (combineCoords z' z'') = 0) ∧
      D.ξ.repFn (combineCoords z' z'') = w

private theorem exists_primeRepPolydisc {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (D : PrimeParamData p) : Nonempty (PrimeRepPolydisc D) := by
  have hp' : D.p'.IsPrime := hp.comap _
  have hP_coord_deg_pos : ∀ j : Fin (n - D.q), 1 ≤ (D.P_coord j).natDegree := by
    intro j
    by_contra h0
    have hd0 : (D.P_coord j).natDegree = 0 := by omega
    have hP1 : D.P_coord j = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (D.hP_coord_dist j).monic hd0
    have h1 : (1 : HoloGerm n) ∈ D.p' := by
      have hm : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ D.p' := D.hP_coord_mem j
      rw [hP1, map_one] at hm
      exact hm
    exact hp'.ne_top (Ideal.eq_top_of_isUnit_mem D.p' h1 isUnit_one)
  obtain ⟨ρ', ρ'', M, g, hρ'_pos, hρ''_pos, hspan, _, _, _, hrep_root⟩ :=
    exists_polydisc_primeParam_rep hp D
  have hξ_eq_ev : D.ξ.repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => ∑ j : Fin (n - D.q), D.c_prim j * projRest D.q z j := by
    change (∑ j : Fin (n - D.q), D.c_prim j • coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩).repFn =ᶠ[𝓝 0] _
    have hs := repFn_ev_sum (Finset.univ : Finset (Fin (n - D.q)))
      (fun j => D.c_prim j • coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)
    have ht : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - D.q),
        (D.c_prim j • coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩).repFn z =
          D.c_prim j * projRest D.q z j :=
      Filter.eventually_all.mpr fun j => by
        filter_upwards [repFn_ev_smul (D.c_prim j) (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩),
          repFn_ev_coord ⟨D.q + j.val, by have := j.isLt; omega⟩] with z hzs hzc
        rw [hzs, hzc]
        rfl
    filter_upwards [hs, ht] with z hzs hzt
    rw [hzs]
    exact Finset.sum_congr rfl fun j _ => hzt j
  have hP_coord_ev : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - D.q),
      (polyToHoloGermAt D.hq_le j (D.P_coord j)).repFn z =
        (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval (projRest D.q z j) :=
    Filter.eventually_all.mpr fun j => by
      have he := repFn_ev_evalPolyHoloGerm D.hq_le
        (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩) (D.P_coord j)
      have hc := repFn_ev_coord (n := n) ⟨D.q + j.val, by have := j.isLt; omega⟩
      filter_upwards [he, hc] with z hze hzc
      change (evalPolyHoloGerm D.hq_le (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)
          (D.P_coord j)).repFn z = _
      rw [hze, hzc]
      rfl
  have hQ_coord_ev : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - D.q),
      (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
        evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)).repFn z =
        D.δ.repFn (projFirst D.q z) * projRest D.q z j -
          (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval (D.ξ.repFn z) :=
    Filter.eventually_all.mpr fun j => by
      filter_upwards [repFn_ev_sub (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)
          (evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)),
        repFn_ev_mul (embedHoloGermUp D.hq_le D.δ) (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩),
        repFn_ev_embedUp D.hq_le D.δ,
        repFn_ev_coord ⟨D.q + j.val, by have := j.isLt; omega⟩,
        repFn_ev_evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)] with z hsub hmul hemb hzc hze
      rw [hsub, hmul, hemb, hzc, hze]
      rfl
  have hP_coord_van : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - D.q),
      (∀ l : Fin M, (g l).repFn z = 0) → (polyToHoloGermAt D.hq_le j (D.P_coord j)).repFn z = 0 :=
    Filter.eventually_all.mpr fun j => repFn_vanish_of_mem_span (hspan ▸ D.hP_coord_mem j)
  have hQ_coord_van : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - D.q),
      (∀ l : Fin M, (g l).repFn z = 0) →
        (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
          evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)).repFn z = 0 :=
    Filter.eventually_all.mpr fun j => repFn_vanish_of_mem_span (hspan ▸ D.hQ_coord_mem j)
  have hP_prim_van : ∀ᶠ z in 𝓝 (0 : Cn n),
      (∀ l : Fin M, (g l).repFn z = 0) → (evalPolyHoloGerm D.hq_le D.ξ D.P_prim).repFn z = 0 :=
    repFn_vanish_of_mem_span (hspan ▸ D.hP_prim_mem)
  have hN_full_mem : {z : Cn n | FullNhdProps D ρ' ρ'' g z} ∈ 𝓝 (0 : Cn n) := by
    have hcyl_mem : cylinderSet (polydisc ρ') (polydisc ρ'') ∈ 𝓝 (0 : Cn n) :=
      (isOpen_cylinderSet (isOpen_polydisc ρ') (isOpen_polydisc ρ'')).mem_nhds
        ⟨by rw [map_zero]; exact zero_mem_polydisc hρ'_pos,
         by rw [map_zero]; exact zero_mem_polydisc hρ''_pos⟩
    have hg_mem : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ l : Fin M, z ∈ (g l).repDom :=
      Filter.eventually_all.mpr fun l => (g l).isOpen_repDom.mem_nhds (g l).zero_mem_repDom
    filter_upwards [hcyl_mem, D.ξ.isOpen_repDom.mem_nhds D.ξ.zero_mem_repDom, hg_mem,
      hξ_eq_ev, repFn_ev_evalPolyHoloGerm D.hq_le D.ξ D.P_prim, hP_coord_ev, hQ_coord_ev,
      hP_prim_van, hP_coord_van, hQ_coord_van] with
      z hc hξd hgd hξe hPpe hPce hQce hPpv hPcv hQcv
    exact ⟨hc, hξd, hgd, hξe, hPpe, hPce, hQce, hPpv, fun h0 j => hPcv j h0, fun h0 j => hQcv j h0⟩
  obtain ⟨r'₀, r'', hr'₀_pos, hr''_pos, hsub_full⟩ := exists_polydisc_sub_nhds D.hq_le hN_full_mem
  have hd_mul_ev : D.d.repFn =ᶠ[𝓝 (0 : Cn D.q)] fun z' => D.δ.repFn z' * D.discRes.repFn z' :=
    repFn_ev_mul D.δ D.discRes
  have hbez_ev : ∀ᶠ z' in 𝓝 (0 : Cn D.q),
      polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
        polyEvalAt D.V_bez z' * (polyEvalAt D.P_prim z').derivative =
        Polynomial.C (D.discRes.repFn z') := by
    filter_upwards [polyEvalAt_add_ev (D.U_bez * D.P_prim) (D.V_bez * D.P_prim.derivative),
      polyEvalAt_mul_ev D.U_bez D.P_prim, polyEvalAt_mul_ev D.V_bez D.P_prim.derivative,
      polyEvalAt_derivative_ev D.P_prim, polyEvalAt_C_ev D.discRes] with
      z' hadd hm1 hm2 hder hC
    rw [← hder, ← hm1, ← hm2, ← hadd, D.hbez, hC]
  have hNq_mem : {z' : Cn D.q | BaseNhdProps D r'₀ ρ' r'' z'} ∈ 𝓝 (0 : Cn D.q) := by
    have hp_dom : ∀ᶠ z' in 𝓝 (0 : Cn D.q),
        ∀ k ∈ Finset.range (D.P_prim.natDegree + 1), z' ∈ (D.P_prim.coeff k).repDom :=
      (Filter.eventually_all_finset _).mpr fun k _ =>
        (D.P_prim.coeff k).isOpen_repDom.mem_nhds (D.P_prim.coeff k).zero_mem_repDom
    have hq_dom : ∀ᶠ z' in 𝓝 (0 : Cn D.q), ∀ j : Fin (n - D.q),
        ∀ k ∈ Finset.range ((D.Q_coord j).natDegree + 1), z' ∈ ((D.Q_coord j).coeff k).repDom :=
      Filter.eventually_all.mpr fun j =>
        (Filter.eventually_all_finset _).mpr fun k _ =>
          ((D.Q_coord j).coeff k).isOpen_repDom.mem_nhds ((D.Q_coord j).coeff k).zero_mem_repDom
    have hP_coord_mon : ∀ᶠ z' in 𝓝 (0 : Cn D.q), ∀ j : Fin (n - D.q),
        (polyEvalAt (D.P_coord j) z').Monic ∧
          (polyEvalAt (D.P_coord j) z').natDegree = (D.P_coord j).natDegree :=
      Filter.eventually_all.mpr fun j => polyEvalAt_monic_ev (D.hP_coord_dist j).monic
    have hr_lt : ∀ᶠ z' in 𝓝 (0 : Cn D.q), ∀ j : Fin (n - D.q), ∀ w : ℂ,
        (polyEvalAt (D.P_coord j) z').eval w = 0 → ‖w‖ < r'' j / 2 :=
      Filter.eventually_all.mpr fun j =>
        distinguished_roots_lt_ev (D.hP_coord_dist j) (hP_coord_deg_pos j) (half_pos (hr''_pos j))
    filter_upwards [(isOpen_polydisc r'₀).mem_nhds (zero_mem_polydisc hr'₀_pos),
      (isOpen_polydisc ρ').mem_nhds (zero_mem_polydisc hρ'_pos),
      D.d.isOpen_repDom.mem_nhds D.d.zero_mem_repDom,
      D.δ.isOpen_repDom.mem_nhds D.δ.zero_mem_repDom,
      D.discRes.isOpen_repDom.mem_nhds D.discRes.zero_mem_repDom,
      hd_mul_ev, hp_dom, hq_dom, polyEvalAt_monic_ev D.hP_prim_dist.monic,
      hP_coord_mon, hr_lt, hbez_ev] with
      z' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9.1, h9.2, fun j => (h10 j).1, h11, h12⟩
  obtain ⟨r', hr'_pos, hsub_q⟩ := exists_polydisc_sub_nhds_q hNq_mem
  exact ⟨⟨ρ', ρ'', r'₀, r', r'', M, g, hρ'_pos, hr'_pos, hr''_pos, hspan, hsub_full, hsub_q, hrep_root⟩⟩

private theorem polyEvalAt_diffOn_prod {q : ℕ} {U : Set (Cn q)} (P : Polynomial (HoloGerm q))
    (hdom : ∀ k ∈ Finset.range (P.natDegree + 1), ∀ z' ∈ U, z' ∈ (P.coeff k).repDom) :
    DifferentiableOn ℂ (fun p : ℂ × Cn q => (polyEvalAt P p.2).eval p.1) (Set.univ ×ˢ U) := by
  have heq : (fun p : ℂ × Cn q => (polyEvalAt P p.2).eval p.1) =
      fun p => ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).repFn p.2 * p.1 ^ k := by
    ext p
    exact polyEvalAt_eval_eq_sum P p.2 p.1
  rw [heq]
  refine diffOn_finset_sum fun k hk => ?_
  have hk_diff : DifferentiableOn ℂ (fun z' => (P.coeff k).repFn z') U :=
    (P.coeff k).differentiableOn_repFn.mono fun z' hz' => hdom k hk z' hz'
  exact (hk_diff.comp differentiable_snd.differentiableOn fun _ hp => hp.2).mul
    (differentiable_fst.differentiableOn.pow k)

private theorem primeRepPolydisc_d_ne_zero {n : ℕ} {p : Ideal (HoloGerm n)} {D : PrimeParamData p}
    (S : PrimeRepPolydisc D) : ∃ z' ∈ polydisc S.r', D.d.repFn z' ≠ 0 := by
  by_contra h0
  push Not at h0
  have hd0 : D.d = 0 := by
    apply Subtype.ext
    rw [← D.d.coe_repFn, ← (0 : HoloGerm D.q).coe_repFn, Filter.Germ.coe_eq]
    filter_upwards [(isOpen_polydisc S.r').mem_nhds (zero_mem_polydisc S.hr'_pos),
      repFn_ev_zero (n := D.q)] with z' hz' hz0
    rw [h0 z' hz', hz0]
  exact (mul_ne_zero D.hδ_ne D.hdiscRes_ne) hd0

private theorem primeRepPolydisc_smooth_on_reg {n : ℕ} {p : Ideal (HoloGerm n)}
    {D : PrimeParamData p} (S : PrimeRepPolydisc D) :
    let cyl := cylinderSet (polydisc S.r') (polydisc S.r'')
    let X := {z ∈ cyl | ∀ l : Fin S.M, (S.g l).repFn z = 0}
    let X_reg := {z ∈ X | D.d.repFn (projFirst D.q z) ≠ 0}
    ∀ z₀ ∈ X_reg, IsComplexManifoldAt D.q X z₀ := by
  classical
  intro cyl X X_reg z₀ ⟨⟨hz₀_cyl, hz₀_g⟩, hz₀_d⟩
  have hcyl_full : ∀ z ∈ cyl, z ∈ cylinderSet (polydisc S.r'₀) (polydisc S.r'') := fun z hz =>
    ⟨(S.hsub_q hz.1).in_r'₀, hz.2⟩
  have hd_diff_r' : DifferentiableOn ℂ D.d.repFn (polydisc S.r') :=
    D.d.differentiableOn_repFn.mono fun z' hz' => (S.hsub_q hz').in_d_dom
  have hδ_diff_r' : DifferentiableOn ℂ D.δ.repFn (polydisc S.r') :=
    D.δ.differentiableOn_repFn.mono fun z' hz' => (S.hsub_q hz').in_δ_dom
  have hF_prim_diff : DifferentiableOn ℂ
      (fun p : ℂ × Cn D.q => (polyEvalAt D.P_prim p.2).eval p.1) (Set.univ ×ˢ polydisc S.r') :=
    polyEvalAt_diffOn_prod D.P_prim fun k hk z' hz' => (S.hsub_q hz').P_prim_dom k hk
  have hz₀_full := S.hsub_full (hcyl_full z₀ hz₀_cyl)
  let z'₀ : Cn D.q := projFirst D.q z₀
  let w₀ : ℂ := D.ξ.repFn z₀
  have hw₀_root : (polyEvalAt D.P_prim z'₀).eval w₀ = 0 := by
    have h1 := hz₀_full.P_prim_van hz₀_g
    rwa [hz₀_full.P_prim_eq] at h1
  have hder_ne : (polyEvalAt D.P_prim z'₀).derivative.eval w₀ ≠ 0 := by
    intro hder0
    have hq_prop := S.hsub_q hz₀_cyl.1
    dsimp only [z'₀] at hw₀_root hder0
    have hbez_at := congrArg (fun P : Polynomial ℂ => P.eval w₀) hq_prop.bez_eq
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hw₀_root, hder0,
      mul_zero, add_zero] at hbez_at
    have hd_mul := hq_prop.d_mul
    rw [← hbez_at, mul_zero] at hd_mul
    exact hz₀_d hd_mul
  have hBij : Function.Bijective
      (fderiv ℂ (fun s : ℂ => (polyEvalAt D.P_prim z'₀).eval s) w₀) := by
    rw [(Polynomial.hasDerivAt (polyEvalAt D.P_prim z'₀) w₀).hasFDerivAt.fderiv]
    refine ⟨fun a b hab => mul_right_cancel₀ hder_ne ?_,
      fun y => ⟨y / (polyEvalAt D.P_prim z'₀).derivative.eval w₀, ?_⟩⟩
    · simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hab
    · change (y / (polyEvalAt D.P_prim z'₀).derivative.eval w₀) •
          (polyEvalAt D.P_prim z'₀).derivative.eval w₀ = y
      rw [smul_eq_mul, div_mul_cancel₀ _ hder_ne]
  obtain ⟨ε, σ, w_star, hε_pos, hσ_pos, hprod_sub, hw_diff, hw_maps, _, hw_zero, _, _, _, _⟩ :=
    holomorphic_implicit_function_banach_bijective (isOpen_univ.prod (isOpen_polydisc S.r'))
      (Set.mk_mem_prod (Set.mem_univ w₀) hz₀_cyl.1) hF_prim_diff hw₀_root hBij
  have hσ_sub : Metric.ball z'₀ σ ⊆ polydisc S.r' := fun u hu =>
    (hprod_sub (Set.mk_mem_prod (Metric.mem_ball_self hε_pos) hu)).2
  let O : Set (Cn D.q) := {u ∈ Metric.ball z'₀ σ | D.d.repFn u ≠ 0}
  have hO_sub_r' : O ⊆ polydisc S.r' := fun u hu => hσ_sub hu.1
  have hO_open : IsOpen O :=
    (hd_diff_r'.continuousOn.mono hσ_sub).isOpen_inter_preimage Metric.isOpen_ball isOpen_ne
  have hz'₀_O : z'₀ ∈ O := ⟨Metric.mem_ball_self hσ_pos, hz₀_d⟩
  have hO_δ_ne : ∀ u ∈ O, D.δ.repFn u ≠ 0 := fun u hu hδ0 => by
    have hdm := (S.hsub_q (hO_sub_r' hu)).d_mul
    rw [hδ0, zero_mul] at hdm
    exact hu.2 hdm
  let φ : Cn D.q → Cn n := fun u =>
    combineCoords u (Cn.mk fun j => (polyEvalAt (D.Q_coord j) u).eval (w_star u) / D.δ.repFn u)
  let ψ : Cn n → Cn D.q := projFirst D.q
  let W : Set (Cn n) := {z ∈ cylinderSet O (polydisc S.r'') | D.ξ.repFn z ∈ Metric.ball w₀ ε}
  have hcylO_sub : cylinderSet O (polydisc S.r'') ⊆ cyl := fun z hz => ⟨hO_sub_r' hz.1, hz.2⟩
  have hcylO_open : IsOpen (cylinderSet O (polydisc S.r'')) :=
    isOpen_cylinderSet hO_open (isOpen_polydisc S.r'')
  have hξ_diff_O : DifferentiableOn ℂ D.ξ.repFn (cylinderSet O (polydisc S.r'')) :=
    D.ξ.differentiableOn_repFn.mono fun z hz => (S.hsub_full (hcyl_full z (hcylO_sub hz))).in_ξ_dom
  have hWo : IsOpen W :=
    hξ_diff_O.continuousOn.isOpen_inter_preimage hcylO_open Metric.isOpen_ball
  have hz₀_W : z₀ ∈ W := ⟨⟨hz'₀_O, hz₀_cyl.2⟩, Metric.mem_ball_self hε_pos⟩
  have hφ_diff : DifferentiableOn ℂ φ O := by
    refine differentiableOn_combineCoords (diffOn_cn_mk fun j => ?_)
    have hQj_poly : DifferentiableOn ℂ (fun u => (polyEvalAt (D.Q_coord j) u).eval (w_star u)) O := by
      have hcomp := polyEvalAt_diffOn_prod (D.Q_coord j) (U := polydisc S.r')
        fun k hk z' hz' => (S.hsub_q hz').Q_coord_dom j k hk
      exact hcomp.comp ((hw_diff.mono fun u hu => hu.1).prodMk differentiableOn_id)
        fun u hu => ⟨Set.mem_univ _, hO_sub_r' hu⟩
    simp_rw [div_eq_mul_inv]
    exact hQj_poly.mul ((hδ_diff_r'.mono hO_sub_r').inv hO_δ_ne)
  have hψ_diff : DifferentiableOn ℂ ψ W := (projFirst D.q).differentiable.differentiableOn
  refine ⟨⟨hz₀_cyl, hz₀_g⟩, W, O, φ, ψ, hWo, hz₀_W, hO_open, hφ_diff, hψ_diff, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨u, huO, rfl⟩
      have hu_r' : u ∈ polydisc S.r' := hO_sub_r' huO
      have hu_ρ' : u ∈ polydisc S.ρ' := (S.hsub_q hu_r').in_ρ'
      have hw_eval : (polyEvalAt D.P_prim u).eval (w_star u) = 0 :=
        (hw_zero u huO.1 (w_star u) (hw_maps huO.1)).mpr rfl
      obtain ⟨_, hPz'', hgz'', hξz''⟩ := S.hrep_root u hu_ρ' huO.2 (w_star u) hw_eval
      have hz''_mem : (Cn.mk fun j => (polyEvalAt (D.Q_coord j) u).eval (w_star u) / D.δ.repFn u) ∈
          polydisc S.r'' := fun j =>
        lt_trans ((S.hsub_q hu_r').P_coord_roots_lt j _ (hPz'' j)) (half_lt_self (S.hr''_pos j))
      have hφ_cyl : φ u ∈ cylinderSet O (polydisc S.r'') := by
        refine ⟨?_, ?_⟩
        · rwa [projFirst_combineCoords D.hq_le]
        · rwa [projRest_combineCoords]
      refine ⟨⟨hcylO_sub hφ_cyl, hgz''⟩, hφ_cyl, ?_⟩
      rw [hξz'']
      exact hw_maps huO.1
    · rintro ⟨⟨hz_cyl, hz_g⟩, hz_cylO, hz_ball⟩
      have hz_full := S.hsub_full (hcyl_full z hz_cyl)
      have hw_eval : (polyEvalAt D.P_prim (projFirst D.q z)).eval (D.ξ.repFn z) = 0 := by
        have h1 := hz_full.P_prim_van hz_g
        rwa [hz_full.P_prim_eq] at h1
      have hw_star_eq : D.ξ.repFn z = w_star (projFirst D.q z) :=
        (hw_zero (projFirst D.q z) hz_cylO.1.1 (D.ξ.repFn z) hz_ball).mp hw_eval
      refine ⟨projFirst D.q z, hz_cylO.1, ?_⟩
      dsimp only [φ]
      have hrest_eq : (Cn.mk fun j => (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval
          (w_star (projFirst D.q z)) / D.δ.repFn (projFirst D.q z)) = projRest D.q z := by
        apply Cn.ext
        intro j
        have hq0 := hz_full.Q_coord_van hz_g j
        rw [hz_full.Q_coord_eq j] at hq0
        have hδ_ne := hO_δ_ne (projFirst D.q z) hz_cylO.1
        have hmul : D.δ.repFn (projFirst D.q z) * projRest D.q z j =
            (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval (w_star (projFirst D.q z)) := by
          rw [← hw_star_eq]
          exact sub_eq_zero.mp hq0
        rw [Cn.mk_apply, ← hmul, mul_div_cancel_left₀ _ hδ_ne]
      rw [hrest_eq, combineCoords_proj]
  · intro u _
    exact projFirst_combineCoords D.hq_le u _

private theorem primeRepPolydisc_dense {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    {D : PrimeParamData p} (S : PrimeRepPolydisc D) (hq_pos : 1 ≤ D.q) (hq_lt : D.q < n) :
    let cyl := cylinderSet (polydisc S.r') (polydisc S.r'')
    let X := {z ∈ cyl | ∀ l : Fin S.M, (S.g l).repFn z = 0}
    ∃ W₀ : Set (Cn n), IsOpen W₀ ∧ (0 : Cn n) ∈ W₀ ∧
      ∀ W : Set (Cn n), IsOpen W → (0 : Cn n) ∈ W → W ⊆ W₀ →
        X ∩ W ⊆ closure {w ∈ X ∩ W | IsComplexManifoldAt D.q X w} := by
  classical
  have _ := hq_pos
  have _ := hq_lt
  intro cyl X
  have hp' : D.p'.IsPrime := hp.comap _
  let N : ℕ := n - D.q
  let μ : ℕ := D.P_prim.natDegree
  have hcyl_open : IsOpen cyl := isOpen_cylinderSet (isOpen_polydisc S.r') (isOpen_polydisc S.r'')
  have h0_cyl : (0 : Cn n) ∈ cyl :=
    ⟨by rw [map_zero]; exact zero_mem_polydisc S.hr'_pos,
     by rw [map_zero]; exact zero_mem_polydisc S.hr''_pos⟩
  have hcyl_full : ∀ z ∈ cyl, z ∈ cylinderSet (polydisc S.r'₀) (polydisc S.r'') := fun z hz =>
    ⟨(S.hsub_q hz.1).in_r'₀, hz.2⟩
  have hX_eq : SetGerm.ofSet X = idealZeroGerm D.p' := by
    rw [S.hspan, idealZeroGerm_span, genZeroGerm, SetGerm.ofSet_eq_iff]
    refine Filter.eventually_of_mem (hcyl_open.mem_nhds h0_cyl) fun z hz => propext ?_
    simp [X, hz]
  let U'_reg : Set (Cn D.q) := {z' ∈ polydisc S.r' | D.d.repFn z' ≠ 0}
  let X_reg : Set (Cn n) := {z ∈ X | D.d.repFn (projFirst D.q z) ≠ 0}
  have hd_diff_r' : DifferentiableOn ℂ D.d.repFn (polydisc S.r') :=
    D.d.differentiableOn_repFn.mono fun z' hz' => (S.hsub_q hz').in_d_dom
  have hδ_diff_r' : DifferentiableOn ℂ D.δ.repFn (polydisc S.r') :=
    D.δ.differentiableOn_repFn.mono fun z' hz' => (S.hsub_q hz').in_δ_dom
  have hd_ne_r' := primeRepPolydisc_d_ne_zero S
  obtain ⟨hU'_open, hU'_dense, _⟩ :=
    polydisc_nonvanishing_open_dense_connected S.hr'_pos hd_diff_r' hd_ne_r'
  have hXreg_man := primeRepPolydisc_smooth_on_reg S
  have hP_prim_roots_card : ∀ z' ∈ polydisc S.r',
      (polyEvalAt D.P_prim z').roots.card = μ := fun z' hz' => by
    have hs := (IsAlgClosed.splits (polyEvalAt D.P_prim z')).natDegree_eq_card_roots
    rw [(S.hsub_q hz').P_prim_deg] at hs
    exact hs.symm
  have hP_prim_roots_nodup : ∀ z' ∈ U'_reg, (polyEvalAt D.P_prim z').roots.Nodup := fun z' hz' => by
    apply Polynomial.nodup_roots
    change IsCoprime (polyEvalAt D.P_prim z') (polyEvalAt D.P_prim z').derivative
    have hdisc_ne : D.discRes.repFn z' ≠ 0 := fun h0 => by
      have hdm := (S.hsub_q hz'.1).d_mul
      rw [h0, mul_zero] at hdm
      exact hz'.2 hdm
    refine ⟨Polynomial.C (D.discRes.repFn z')⁻¹ * polyEvalAt D.U_bez z',
      Polynomial.C (D.discRes.repFn z')⁻¹ * polyEvalAt D.V_bez z', ?_⟩
    calc Polynomial.C (D.discRes.repFn z')⁻¹ * polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
          Polynomial.C (D.discRes.repFn z')⁻¹ * polyEvalAt D.V_bez z' *
            (polyEvalAt D.P_prim z').derivative
        = Polynomial.C (D.discRes.repFn z')⁻¹ *
            (polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
              polyEvalAt D.V_bez z' * (polyEvalAt D.P_prim z').derivative) := by ring
      _ = Polynomial.C (D.discRes.repFn z')⁻¹ * Polynomial.C (D.discRes.repFn z') := by
          rw [(S.hsub_q hz'.1).bez_eq]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hdisc_ne, Polynomial.C_1]
  have hF_prim_diff : DifferentiableOn ℂ
      (fun p : ℂ × Cn D.q => (polyEvalAt D.P_prim p.2).eval p.1) (Set.univ ×ˢ polydisc S.r') :=
    polyEvalAt_diffOn_prod D.P_prim fun k hk z' hz' => (S.hsub_q hz').P_prim_dom k hk
  have hP_prim_deriv_ne : ∀ z' ∈ U'_reg, ∀ w : ℂ, (polyEvalAt D.P_prim z').eval w = 0 →
      (polyEvalAt D.P_prim z').derivative.eval w ≠ 0 := fun z' hz' w hw0 hder0 => by
    have hq_prop := S.hsub_q hz'.1
    have hbez_at := congrArg (fun P : Polynomial ℂ => P.eval w) hq_prop.bez_eq
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hw0, hder0,
      mul_zero, add_zero] at hbez_at
    have hd_mul := hq_prop.d_mul
    rw [← hbez_at, mul_zero] at hd_mul
    exact hz'.2 hd_mul
  let q_poly (c : Fin N → ℂ) (z' : Cn D.q) : Polynomial ℂ :=
    ((polyEvalAt D.P_prim z').roots.map fun w =>
      Polynomial.X - Polynomial.C (∑ j : Fin N, c j * ((polyEvalAt (D.Q_coord j) z').eval w / D.δ.repFn z'))).prod
  have hq_poly_diff : ∀ (c : Fin N → ℂ) (k : ℕ),
      DifferentiableOn ℂ (fun z' => (q_poly c z').coeff k) U'_reg := by
    intro c k z'₀ hz'₀
    have hnd := hP_prim_roots_nodup z'₀ hz'₀
    have hcard := hP_prim_roots_card z'₀ hz'₀.1
    have htofin_card : (polyEvalAt D.P_prim z'₀).roots.toFinset.card = μ := by
      rw [Multiset.toFinset_card_of_nodup hnd, hcard]
    let e_roots : Fin μ ≃ ↥(polyEvalAt D.P_prim z'₀).roots.toFinset :=
      (Finset.equivFinOfCardEq htofin_card).symm
    let w₀ : Fin μ → ℂ := fun i => (e_roots i : ℂ)
    have hw₀_inj : Function.Injective w₀ := Subtype.val_injective.comp e_roots.injective
    have hw₀_root : ∀ i : Fin μ, (polyEvalAt D.P_prim z'₀).eval (w₀ i) = 0 := by
      intro i
      have hmem : w₀ i ∈ (polyEvalAt D.P_prim z'₀).roots :=
        Multiset.mem_toFinset.mp (e_roots i).2
      exact (Polynomial.mem_roots (S.hsub_q hz'₀.1).P_prim_monic.ne_zero).mp hmem
    have himpl : ∀ i : Fin μ, ∃ (ε_i σ_i : ℝ) (w_i : Cn D.q → ℂ),
        0 < ε_i ∧ 0 < σ_i ∧ Metric.ball z'₀ σ_i ⊆ polydisc S.r' ∧
        DifferentiableOn ℂ w_i (Metric.ball z'₀ σ_i) ∧
        Set.MapsTo w_i (Metric.ball z'₀ σ_i) (Metric.ball (w₀ i) ε_i) ∧
        w_i z'₀ = w₀ i ∧
        (∀ u ∈ Metric.ball z'₀ σ_i, (polyEvalAt D.P_prim u).eval (w_i u) = 0) := by
      intro i
      have hder_ne := hP_prim_deriv_ne z'₀ hz'₀ (w₀ i) (hw₀_root i)
      have hBij : Function.Bijective
          (fderiv ℂ (fun s : ℂ => (polyEvalAt D.P_prim z'₀).eval s) (w₀ i)) := by
        rw [(Polynomial.hasDerivAt (polyEvalAt D.P_prim z'₀) (w₀ i)).hasFDerivAt.fderiv]
        refine ⟨fun a b hab => mul_right_cancel₀ hder_ne ?_,
          fun y => ⟨y / (polyEvalAt D.P_prim z'₀).derivative.eval (w₀ i), ?_⟩⟩
        · simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hab
        · change (y / (polyEvalAt D.P_prim z'₀).derivative.eval (w₀ i)) •
              (polyEvalAt D.P_prim z'₀).derivative.eval (w₀ i) = y
          rw [smul_eq_mul, div_mul_cancel₀ _ hder_ne]
      obtain ⟨ε_i, σ_i, w_i, hε_i, hσ_i, hsub_i, hwd_i, hwm_i, hw0_i, hwz_i, _, _, _, _⟩ :=
        holomorphic_implicit_function_banach_bijective (isOpen_univ.prod (isOpen_polydisc S.r'))
          (Set.mk_mem_prod (Set.mem_univ (w₀ i)) hz'₀.1) hF_prim_diff (hw₀_root i) hBij
      exact ⟨ε_i, σ_i, w_i, hε_i, hσ_i,
        fun u hu => (hsub_i (Set.mk_mem_prod (Metric.mem_ball_self hε_i) hu)).2,
        hwd_i, hwm_i, hw0_i, fun u hu => (hwz_i u hu (w_i u) (hwm_i hu)).mpr rfl⟩
    choose _ε_i σ_i w_i _hε_i hσ_i _hsub_i hw_diff _hw_maps hw_at0 hw_eval0 using himpl
    have hnhds_u : {u : Cn D.q | u ∈ U'_reg ∧ (∀ i : Fin μ, u ∈ Metric.ball z'₀ (σ_i i)) ∧
        (∀ i j : Fin μ, i ≠ j → w_i i u ≠ w_i j u)} ∈ 𝓝 z'₀ := by
      have hball_ev : ∀ᶠ u in 𝓝 z'₀, ∀ i : Fin μ, u ∈ Metric.ball z'₀ (σ_i i) :=
        Filter.eventually_all.mpr fun i =>
          Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hσ_i i))
      have hne_ev : ∀ᶠ u in 𝓝 z'₀, ∀ i j : Fin μ, i ≠ j → w_i i u ≠ w_i j u :=
        Filter.eventually_all.mpr fun i =>
          Filter.eventually_all.mpr fun j => by
            by_cases hij : i = j
            · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
            · have hc_i : ContinuousAt (w_i i) z'₀ :=
                ((hw_diff i).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hσ_i i)))).continuousAt
              have hc_j : ContinuousAt (w_i j) z'₀ :=
                ((hw_diff j).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hσ_i j)))).continuousAt
              have hdiff_ne : w_i i z'₀ - w_i j z'₀ ≠ 0 := by
                rw [hw_at0 i, hw_at0 j, sub_ne_zero]
                exact hw₀_inj.ne hij
              filter_upwards [(hc_i.sub hc_j).eventually_ne hdiff_ne] with u hu _
              exact sub_ne_zero.mp hu
      filter_upwards [hU'_open.mem_nhds hz'₀, hball_ev, hne_ev] with u hu1 hu2 hu3
      exact ⟨hu1, hu2, hu3⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds_u
    have hloc_eq : ∀ u ∈ Metric.ball z'₀ δ, (q_poly c u).coeff k =
        (∏ i : Fin μ, (Polynomial.X - Polynomial.C (∑ j : Fin N, c j *
          ((polyEvalAt (D.Q_coord j) u).eval (w_i i u) / D.δ.repFn u)))).coeff k := by
      intro u hu
      have hu_prop := hδ_sub hu
      have hS_inj : Function.Injective (fun i : Fin μ => w_i i u) := by
        intro i j hij
        by_contra hne
        exact hu_prop.2.2 i j hne hij
      let S_u : Finset ℂ := Finset.univ.image (fun i : Fin μ => w_i i u)
      have hS_sub : S_u ⊆ (polyEvalAt D.P_prim u).roots.toFinset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (S.hsub_q hu_prop.1.1).P_prim_monic.ne_zero]
        exact hw_eval0 i u (hu_prop.2.1 i)
      have hS_card : S_u.card = μ := by
        rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
      have hR_card : (polyEvalAt D.P_prim u).roots.toFinset.card ≤ S_u.card := by
        rw [hS_card, ← hP_prim_roots_card u hu_prop.1.1]
        exact Multiset.toFinset_card_le _
      have hS_eq : S_u = (polyEvalAt D.P_prim u).roots.toFinset :=
        Finset.eq_of_subset_of_card_le hS_sub hR_card
      have hM_eq : (polyEvalAt D.P_prim u).roots = S_u.val := by
        calc (polyEvalAt D.P_prim u).roots
            = (polyEvalAt D.P_prim u).roots.dedup :=
              (Multiset.dedup_eq_self.mpr (hP_prim_roots_nodup u hu_prop.1)).symm
          _ = (polyEvalAt D.P_prim u).roots.toFinset.val := (Multiset.toFinset_val _).symm
          _ = S_u.val := by rw [← hS_eq]
      dsimp only [q_poly]
      rw [hM_eq, ← Finset.prod_eq_multiset_prod, Finset.prod_image fun a _ b _ h => hS_inj h]
    have hdiff_prod : DifferentiableOn ℂ (fun u =>
        (∏ i : Fin μ, (Polynomial.X - Polynomial.C (∑ j : Fin N, c j *
          ((polyEvalAt (D.Q_coord j) u).eval (w_i i u) / D.δ.repFn u)))).coeff k)
        (Metric.ball z'₀ δ) := by
      refine coeff_finset_prod_X_sub_C_diffOn Finset.univ (fun i _ => ?_) k
      refine diffOn_finset_sum fun j _ => (differentiableOn_const (c j)).mul ?_
      have hQj_poly : DifferentiableOn ℂ (fun u => (polyEvalAt (D.Q_coord j) u).eval (w_i i u))
          (Metric.ball z'₀ δ) := by
        have hcomp := polyEvalAt_diffOn_prod (D.Q_coord j) (U := polydisc S.r')
          fun k' hk' z' hz' => (S.hsub_q hz').Q_coord_dom j k' hk'
        exact hcomp.comp (((hw_diff i).mono fun u hu => (hδ_sub hu).2.1 i).prodMk
          differentiableOn_id) fun u hu => ⟨Set.mem_univ _, (hδ_sub hu).1.1⟩
      simp_rw [div_eq_mul_inv]
      refine hQj_poly.mul ((hδ_diff_r'.mono fun u hu => (hδ_sub hu).1.1).inv fun u hu hδ0 => ?_)
      have hdm := (S.hsub_q (hδ_sub hu).1.1).d_mul
      rw [hδ0, zero_mul] at hdm
      exact (hδ_sub hu).1.2 hdm
    have hda := hdiff_prod.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    have hev_loc : (fun z' => (q_poly c z').coeff k) =ᶠ[𝓝 z'₀] _ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) hloc_eq
    exact (hda.congr_of_eventuallyEq hev_loc).differentiableWithinAt
  have hq_poly_bdd : ∀ (c : Fin N → ℂ) (k : ℕ), ∀ z' ∈ U'_reg,
      ‖(q_poly c z').coeff k‖ ≤ (1 + ∑ j : Fin N, ‖c j‖ * (S.r'' j / 2)) ^ μ := by
    intro c k z' hz'
    have hcard := hP_prim_roots_card z' hz'.1
    obtain ⟨wz, hwz_eq⟩ := multiset_enum (polyEvalAt D.P_prim z').roots
    let w_seq : Fin μ → ℂ := fun i => wz (Fin.cast hcard.symm i)
    have hw_seq_eq : Multiset.ofList (List.ofFn w_seq) = (polyEvalAt D.P_prim z').roots := by
      calc Multiset.ofList (List.ofFn w_seq)
          = Multiset.ofList (List.ofFn wz) := by
            congr 1
            apply List.ext_get (by simp [hcard])
            intro i _ _
            simp [w_seq]
        _ = (polyEvalAt D.P_prim z').roots := hwz_eq
    have hpoly_eq : q_poly c z' = ∏ i : Fin μ, (Polynomial.X - Polynomial.C (∑ j : Fin N, c j *
        ((polyEvalAt (D.Q_coord j) z').eval (w_seq i) / D.δ.repFn z'))) := by
      dsimp only [q_poly]
      rw [← hw_seq_eq, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
      rfl
    rw [hpoly_eq]
    have hM : 0 ≤ ∑ j : Fin N, ‖c j‖ * (S.r'' j / 2) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (half_pos (S.hr''_pos j)).le
    have hle := norm_coeff_finset_prod_X_sub_C_le Finset.univ (M := ∑ j : Fin N, ‖c j‖ * (S.r'' j / 2)) hM
      (fun i _ => by
        have hw_root : (polyEvalAt D.P_prim z').eval (w_seq i) = 0 := by
          have hmem : w_seq i ∈ (polyEvalAt D.P_prim z').roots := by
            rw [← hw_seq_eq]
            exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
          exact (Polynomial.mem_roots (S.hsub_q hz'.1).P_prim_monic.ne_zero).mp hmem
        obtain ⟨_, hPz'', _, _⟩ := S.hrep_root z' (S.hsub_q hz'.1).in_ρ' hz'.2 _ hw_root
        calc ‖∑ j : Fin N, c j * ((polyEvalAt (D.Q_coord j) z').eval
                (w_seq i) / D.δ.repFn z')‖
            ≤ ∑ j : Fin N, ‖c j * ((polyEvalAt (D.Q_coord j) z').eval
                (w_seq i) / D.δ.repFn z')‖ := norm_sum_le _ _
          _ = ∑ j : Fin N, ‖c j‖ * ‖(polyEvalAt (D.Q_coord j) z').eval
                (w_seq i) / D.δ.repFn z'‖ := by
              refine Finset.sum_congr rfl fun j _ => norm_mul _ _
          _ ≤ ∑ j : Fin N, ‖c j‖ * (S.r'' j / 2) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact ((S.hsub_q hz'.1).P_coord_roots_lt j _ (hPz'' j)).le) k
    simpa [Finset.card_fin] using hle
  let c_t : Fin (μ * N + 1) → Fin N → ℂ := fun t j => ((t.val : ℕ) : ℂ) ^ (j : ℕ)
  have hext : ∀ (t : Fin (μ * N + 1)) (k : ℕ), ∃ A : Cn D.q → ℂ,
      DifferentiableOn ℂ A (polydisc S.r') ∧ Set.EqOn A (fun z' => (q_poly (c_t t) z').coeff k) U'_reg := by
    intro t k
    exact exists_holo_extension_of_bdd_compl_zero_set (isOpen_polydisc S.r')
      (isConnected_polydisc S.hr'_pos).isPreconnected hd_diff_r' hd_ne_r' (hq_poly_diff (c_t t) k)
      fun a ha => ⟨polydisc S.r', (isOpen_polydisc S.r').mem_nhds ha,
        (1 + ∑ j : Fin N, ‖c_t t j‖ * (S.r'' j / 2)) ^ μ,
        fun z' hz' => hq_poly_bdd (c_t t) k z' hz'.2⟩
  choose A_ext hA_diff hA_eq using hext
  let Φ_t : Fin (μ * N + 1) → Cn n → ℂ := fun t z =>
    ∑ k ∈ Finset.range (μ + 1), A_ext t k (projFirst D.q z) * (∑ j : Fin N, c_t t j * projRest D.q z j) ^ k
  have hΦ_diff : ∀ t : Fin (μ * N + 1), DifferentiableOn ℂ (Φ_t t) cyl := fun t => by
    refine diffOn_finset_sum fun k _ => ?_
    have hA_comp : DifferentiableOn ℂ (fun z => A_ext t k (projFirst D.q z)) cyl :=
      (hA_diff t k).comp (projFirst D.q).differentiable.differentiableOn fun z hz => hz.1
    have hlin : DifferentiableOn ℂ (fun z => ∑ j : Fin N, c_t t j * projRest D.q z j) cyl :=
      diffOn_finset_sum fun j _ => (differentiableOn_const _).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp_differentiableOn
          (projRest D.q).differentiable.differentiableOn)
    exact hA_comp.mul (hlin.pow k)
  let φ_t : Fin (μ * N + 1) → HoloGerm n := fun t =>
    HoloGerm.ofHoloOn (Φ_t t) hcyl_open h0_cyl (hΦ_diff t)
  have hφ_mem : ∀ t : Fin (μ * N + 1), φ_t t ∈ D.p' := by
    intro t
    have hprod_mem : embedHoloGermUp D.hq_le D.d * φ_t t ∈ D.p' := by
      rw [← vanishingIdeal_idealZeroGerm_of_isPrime hp', mem_vanishingIdeal_iff, ← hX_eq,
        HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
      have hev_prod : (embedHoloGermUp D.hq_le D.d * φ_t t).repFn =ᶠ[𝓝 (0 : Cn n)]
          fun z => D.d.repFn (projFirst D.q z) * Φ_t t z := by
        have he1 := repFn_ev_mul (embedHoloGermUp D.hq_le D.d) (φ_t t)
        have he2 := repFn_ev_embedUp D.hq_le D.d
        have he3 : (φ_t t).repFn =ᶠ[𝓝 (0 : Cn n)] Φ_t t := Filter.Germ.coe_eq.mp (φ_t t).coe_repFn
        filter_upwards [he1, he2, he3] with z h1 h2 h3
        rw [h1, h2, h3]
      filter_upwards [hcyl_open.mem_nhds h0_cyl, hev_prod] with z hz_cyl hprod_eq hzX
      rw [hprod_eq]
      by_cases hd0 : D.d.repFn (projFirst D.q z) = 0
      · rw [hd0, zero_mul]
      · have hz_full := S.hsub_full (hcyl_full z hz_cyl)
        have hz'_reg : projFirst D.q z ∈ U'_reg := ⟨hz_cyl.1, hd0⟩
        have hw_eval : (polyEvalAt D.P_prim (projFirst D.q z)).eval (D.ξ.repFn z) = 0 := by
          have h1 := hz_full.P_prim_van hzX.2
          rwa [hz_full.P_prim_eq] at h1
        have hξ_mem_roots : D.ξ.repFn z ∈ (polyEvalAt D.P_prim (projFirst D.q z)).roots :=
          (Polynomial.mem_roots (S.hsub_q hz_cyl.1).P_prim_monic.ne_zero).mpr hw_eval
        have hδ_ne : D.δ.repFn (projFirst D.q z) ≠ 0 := fun hδ0 => by
          have hdm := (S.hsub_q hz_cyl.1).d_mul
          rw [hδ0, zero_mul] at hdm
          exact hd0 hdm
        have hrest_eq : ∀ j : Fin N, projRest D.q z j =
            (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval (D.ξ.repFn z) /
              D.δ.repFn (projFirst D.q z) := fun j => by
          have hq0 := hz_full.Q_coord_van hzX.2 j
          rw [hz_full.Q_coord_eq j] at hq0
          have hmul : D.δ.repFn (projFirst D.q z) * projRest D.q z j =
              (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval (D.ξ.repFn z) := sub_eq_zero.mp hq0
          rw [← hmul, mul_div_cancel_left₀ _ hδ_ne]
        have hq_deg : (q_poly (c_t t) (projFirst D.q z)).natDegree < μ + 1 := by
          let m_roots := (polyEvalAt D.P_prim (projFirst D.q z)).roots.map fun w =>
            Polynomial.X - Polynomial.C (∑ j : Fin N, c_t t j *
              ((polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval w / D.δ.repFn (projFirst D.q z)))
          have hdeg_le : (q_poly (c_t t) (projFirst D.q z)).natDegree ≤
              (Multiset.map Polynomial.natDegree m_roots).sum :=
            Polynomial.natDegree_multiset_prod_le m_roots
          have hdeg_sum : (Multiset.map Polynomial.natDegree m_roots).sum = μ := by
            have hconst : Multiset.map Polynomial.natDegree m_roots =
                Multiset.replicate m_roots.card 1 := by
              rw [← Multiset.map_const' m_roots 1]
              refine Multiset.map_congr rfl ?_
              intro P hP
              rcases Multiset.mem_map.mp hP with ⟨w, _, rfl⟩
              exact Polynomial.natDegree_X_sub_C _
            rw [hconst, Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.card_map,
              hP_prim_roots_card _ hz_cyl.1]
          omega
        have hq_root : (q_poly (c_t t) (projFirst D.q z)).eval
            (∑ j : Fin N, c_t t j * projRest D.q z j) = 0 := by
          dsimp only [q_poly]
          rw [Polynomial.eval_multiset_prod]
          refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr
            ⟨D.ξ.repFn z, hξ_mem_roots, rfl⟩, ?_⟩)
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hrest_eq j]
        have hΦ_eq_eval : Φ_t t z = (q_poly (c_t t) (projFirst D.q z)).eval
            (∑ j : Fin N, c_t t j * projRest D.q z j) := by
          dsimp only [Φ_t]
          rw [Polynomial.eval_eq_sum_range' hq_deg]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hA_eq t k hz'_reg]
        rw [hΦ_eq_eval, hq_root, mul_zero]
    rcases hp'.mem_or_mem hprod_mem with hd_mem | hφ_t_mem
    · exfalso
      have h0 : (Ideal.Quotient.mk D.p') (embedHoloGermUp D.hq_le D.d) =
          (Ideal.Quotient.mk D.p') (embedHoloGermUp D.hq_le 0) := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hd_mem]
        simp only [map_zero]
      exact (mul_ne_zero D.hδ_ne D.hdiscRes_ne) (D.inj_base h0)
    · exact hφ_t_mem
  have hU₀_van : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ t : Fin (μ * N + 1), z ∈ cyl ∧ (z ∈ X → Φ_t t z = 0) :=
    Filter.eventually_all.mpr fun t => by
      have hle := mem_vanishingIdeal_iff.mp (by rw [vanishingIdeal_idealZeroGerm_of_isPrime hp']; exact hφ_mem t)
      rw [← hX_eq, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hle
      have he3 : (φ_t t).repFn =ᶠ[𝓝 (0 : Cn n)] Φ_t t := Filter.Germ.coe_eq.mp (φ_t t).coe_repFn
      filter_upwards [hcyl_open.mem_nhds h0_cyl, hle, he3] with z hzc hzeq hrep
      exact ⟨hzc, fun hzX => by rw [← hrep]; exact hzeq hzX⟩
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0_U₀⟩ := mem_nhds_iff.mp hU₀_van
  refine ⟨U₀, hU₀_open, h0_U₀, fun W hWo h0W hWU₀ z₀ hz₀ => ?_⟩
  have _ := h0W
  have hz₀_X : z₀ ∈ X := hz₀.1
  have hz₀_W : z₀ ∈ W := hz₀.2
  have hz₀_U₀ : z₀ ∈ U₀ := hWU₀ hz₀_W
  let z'₀ : Cn D.q := projFirst D.q z₀
  have hz'₀_r' : z'₀ ∈ polydisc S.r' := hz₀_X.1.1
  have hz'₀_cl : z'₀ ∈ closure U'_reg := hU'_dense hz'₀_r'
  have hseq_exists : ∀ m : ℕ, ∃ z' ∈ U'_reg, dist z' z'₀ < 1 / ((m : ℝ) + 1) := fun m => by
    obtain ⟨z', hz', hdist⟩ := Metric.mem_closure_iff.mp hz'₀_cl (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨z', hz', by rwa [dist_comm]⟩
  choose z'_m hz'_m_reg hz'_m_dist using hseq_exists
  have hz'_m_tend : Filter.Tendsto z'_m Filter.atTop (𝓝 z'₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hε
    refine ⟨M₀, fun m hm => lt_trans (hz'_m_dist m) ?_⟩
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) hM₀
  have hw_m_exists : ∀ m : ℕ, ∃ w : Fin μ → ℂ,
      Multiset.ofList (List.ofFn w) = (polyEvalAt D.P_prim (z'_m m)).roots := fun m => by
    have hcard := hP_prim_roots_card (z'_m m) (hz'_m_reg m).1
    obtain ⟨w, hw⟩ := multiset_enum (polyEvalAt D.P_prim (z'_m m)).roots
    refine ⟨fun i => w (Fin.cast hcard.symm i), ?_⟩
    calc Multiset.ofList (List.ofFn fun i : Fin μ => w (Fin.cast hcard.symm i))
        = Multiset.ofList (List.ofFn w) := by
          congr 1
          apply List.ext_get (by simp [hcard])
          intro i _ _
          simp
      _ = (polyEvalAt D.P_prim (z'_m m)).roots := hw
  choose w_m hw_m_roots using hw_m_exists
  let v_m : ℕ → Fin μ → Cn N := fun m i => Cn.mk fun j =>
    (polyEvalAt (D.Q_coord j) (z'_m m)).eval (w_m m i) / D.δ.repFn (z'_m m)
  let R_v : ℝ := Real.sqrt (∑ j : Fin N, (S.r'' j / 2) ^ 2)
  have hR_v_nonneg : 0 ≤ R_v := Real.sqrt_nonneg _
  have hv_m_bdd : ∀ m : ℕ, v_m m ∈ Metric.closedBall (0 : Fin μ → Cn N) R_v := fun m => by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_v_nonneg]
    intro i
    have hw_root : (polyEvalAt D.P_prim (z'_m m)).eval (w_m m i) = 0 := by
      have hmem : w_m m i ∈ (polyEvalAt D.P_prim (z'_m m)).roots := by
        rw [← hw_m_roots m]
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      exact (Polynomial.mem_roots (S.hsub_q (hz'_m_reg m).1).P_prim_monic.ne_zero).mp hmem
    obtain ⟨_, hPz'', _, _⟩ :=
      S.hrep_root (z'_m m) (S.hsub_q (hz'_m_reg m).1).in_ρ' (hz'_m_reg m).2 (w_m m i) hw_root
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun j _ => ?_
    have hj_lt := (S.hsub_q (hz'_m_reg m).1).P_coord_roots_lt j _ (hPz'' j)
    have hj_norm : ‖(v_m m i) j‖ < S.r'' j / 2 := hj_lt
    exact pow_le_pow_left₀ (norm_nonneg _) hj_norm.le 2
  obtain ⟨u_lim, _, φ_sub, hφ_sub, hvu_tend⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_closedBall) hv_m_bdd
  have hΦ_u_zero : ∀ t : Fin (μ * N + 1),
      (evalRootProdPoly (c_t t) u_lim).eval (∑ j : Fin N, c_t t j * projRest D.q z₀ j) = 0 := by
    intro t
    have hdeg_lt : (evalRootProdPoly (c_t t) u_lim).natDegree < μ + 1 := by
      have hdeg_eq : (evalRootProdPoly (c_t t) u_lim).natDegree = μ := by
        dsimp only [evalRootProdPoly]
        rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun _ _ => Polynomial.monic_X_sub_C _]
        trans ∑ _i : Fin μ, 1
        · refine Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_sub_C _
        · simp
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg_lt]
    have hcoeff_eq : ∀ k : ℕ, (evalRootProdPoly (c_t t) u_lim).coeff k = A_ext t k z'₀ := by
      intro k
      have htend_lhs : Filter.Tendsto
          (fun m => (evalRootProdPoly (c_t t) (v_m (φ_sub m))).coeff k) Filter.atTop
          (𝓝 ((evalRootProdPoly (c_t t) u_lim).coeff k)) := by
        have hcont : Continuous (fun u : Fin μ → Cn N => (evalRootProdPoly (c_t t) u).coeff k) := by
          refine coeff_finset_prod_X_sub_C_continuous Finset.univ (fun i _ => ?_) k
          exact continuous_finsetSum Finset.univ fun j _ =>
            continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp (continuous_apply i))
        exact (hcont.continuousAt).tendsto.comp hvu_tend
      have htend_rhs : Filter.Tendsto (fun m => A_ext t k (z'_m (φ_sub m))) Filter.atTop
          (𝓝 (A_ext t k z'₀)) := by
        have hcA : ContinuousAt (A_ext t k) z'₀ :=
          ((hA_diff t k).differentiableAt ((isOpen_polydisc S.r').mem_nhds hz'₀_r')).continuousAt
        exact hcA.tendsto.comp (hz'_m_tend.comp hφ_sub.tendsto_atTop)
      have hseq_eq : ∀ m : ℕ, (evalRootProdPoly (c_t t) (v_m (φ_sub m))).coeff k =
          A_ext t k (z'_m (φ_sub m)) := fun m => by
        rw [hA_eq t k (hz'_m_reg (φ_sub m))]
        congr 1
        dsimp only [evalRootProdPoly, q_poly, v_m]
        rw [← hw_m_roots (φ_sub m), Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
        rfl
      exact tendsto_nhds_unique (htend_lhs.congr hseq_eq) htend_rhs
    have hΦ_z₀ : Φ_t t z₀ = 0 := (hU₀_sub hz₀_U₀ t).2 hz₀_X
    rw [← hΦ_z₀]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoeff_eq k]
  have hi_exists : ∀ t : Fin (μ * N + 1), ∃ i : Fin μ,
      ∑ j : Fin N, c_t t j * (projRest D.q z₀ j - u_lim i j) = 0 := fun t => by
    have heval := hΦ_u_zero t
    dsimp only [evalRootProdPoly] at heval
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
    rcases heval with ⟨i, _, hi0⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi0
    refine ⟨i, ?_⟩
    calc ∑ j : Fin N, c_t t j * (projRest D.q z₀ j - u_lim i j)
        = ∑ j : Fin N, c_t t j * projRest D.q z₀ j - ∑ j : Fin N, c_t t j * u_lim i j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hi0, sub_self]
  let f_pig : Fin (μ * N + 1) → Fin μ := fun t => Classical.choose (hi_exists t)
  have hf_pig_lt : (Finset.univ : Finset (Fin μ)).card * N <
      (Finset.univ : Finset (Fin (μ * N + 1))).card := by
    simp
  obtain ⟨i₀, _, hi₀_card⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun a _ => Finset.mem_univ (f_pig a)) hf_pig_lt
  let S₀ : Finset (Fin (μ * N + 1)) := {t ∈ Finset.univ | f_pig t = i₀}
  have hN_le_S₀ : N ≤ S₀.card := Nat.le_of_lt hi₀_card
  obtain ⟨T, hTS₀, hT_card⟩ := Finset.exists_subset_card_eq hN_le_S₀
  let e_T : Fin N ≃ ↥T := (Finset.equivFinOfCardEq hT_card).symm
  let f_vand : Fin N → ℂ := fun k => (((e_T k : Fin (μ * N + 1)).val : ℕ) : ℂ)
  have hf_vand_inj : Function.Injective f_vand := fun k₁ k₂ heq => by
    have hnat : (e_T k₁ : Fin (μ * N + 1)).val = (e_T k₂ : Fin (μ * N + 1)).val :=
      Nat.cast_injective heq
    exact e_T.injective (Subtype.ext (Fin.ext hnat))
  have hsum_vand : ∀ k : Fin N,
      ∑ j : Fin N, f_vand k ^ (j : ℕ) * (projRest D.q z₀ j - u_lim i₀ j) = 0 := fun k => by
    have hk_mem : (e_T k : Fin (μ * N + 1)) ∈ S₀ := hTS₀ (e_T k).2
    have hfk : f_pig (e_T k : Fin (μ * N + 1)) = i₀ := (Finset.mem_filter.mp hk_mem).2
    have hspec := Classical.choose_spec (hi_exists (e_T k : Fin (μ * N + 1)))
    rw [← hfk]
    exact hspec
  have hv_zero := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf_vand_inj hsum_vand
  have hrest_lim : projRest D.q z₀ = u_lim i₀ := by
    apply Cn.ext
    intro j
    exact sub_eq_zero.mp (congrFun hv_zero j)
  let x_seq : ℕ → Cn n := fun m => combineCoords (z'_m (φ_sub m)) (v_m (φ_sub m) i₀)
  have hx_seq_reg : ∀ m : ℕ, x_seq m ∈ X_reg := fun m => by
    have hz'_m := hz'_m_reg (φ_sub m)
    have hw_root : (polyEvalAt D.P_prim (z'_m (φ_sub m))).eval (w_m (φ_sub m) i₀) = 0 := by
      have hmem : w_m (φ_sub m) i₀ ∈ (polyEvalAt D.P_prim (z'_m (φ_sub m))).roots := by
        rw [← hw_m_roots (φ_sub m)]
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i₀, rfl⟩)
      exact (Polynomial.mem_roots (S.hsub_q hz'_m.1).P_prim_monic.ne_zero).mp hmem
    obtain ⟨_, hPz'', hgz'', _⟩ :=
      S.hrep_root (z'_m (φ_sub m)) (S.hsub_q hz'_m.1).in_ρ' hz'_m.2 (w_m (φ_sub m) i₀) hw_root
    have hv_pol : v_m (φ_sub m) i₀ ∈ polydisc S.r'' := fun j =>
      lt_trans ((S.hsub_q hz'_m.1).P_coord_roots_lt j _ (hPz'' j)) (half_lt_self (S.hr''_pos j))
    have hcyl_x : x_seq m ∈ cyl := by
      refine ⟨?_, ?_⟩
      · rw [projFirst_combineCoords D.hq_le]
        exact hz'_m.1
      · rw [projRest_combineCoords]
        exact hv_pol
    refine ⟨⟨hcyl_x, hgz''⟩, ?_⟩
    rw [projFirst_combineCoords D.hq_le]
    exact hz'_m.2
  have hx_tend : Filter.Tendsto x_seq Filter.atTop (𝓝 z₀) := by
    have hcomb_eq : (fun p : Cn D.q × Cn N => combineCoords (n := n) p.1 p.2) =
        fun p => combineCoordsLeftCLM n D.q p.1 + combineCoordsRightCLM n D.q p.2 := by
      funext p
      apply Cn.ext
      intro i
      change (combineCoords (n := n) p.1 p.2) i =
        (combineCoords (n := n) p.1 0 + combineCoords (n := n) 0 p.2) i
      simp only [PiLp.add_apply, combineCoords, Cn.mk_apply, PiLp.zero_apply]
      split_ifs <;> simp
    have hcomb_cont : Continuous (fun p : Cn D.q × Cn N => combineCoords (n := n) p.1 p.2) := by
      rw [hcomb_eq]
      exact ((combineCoordsLeftCLM n D.q).continuous.comp continuous_fst).add
        ((combineCoordsRightCLM n D.q).continuous.comp continuous_snd)
    have hpair_tend : Filter.Tendsto (fun m => (z'_m (φ_sub m), v_m (φ_sub m) i₀))
        Filter.atTop (𝓝 (projFirst D.q z₀, projRest D.q z₀)) :=
      (hz'_m_tend.comp hφ_sub.tendsto_atTop).prodMk_nhds
        (hrest_lim ▸ (continuous_apply i₀).continuousAt.tendsto.comp hvu_tend)
    have hz₀_eq : combineCoords (projFirst D.q z₀) (projRest D.q z₀) = z₀ := combineCoords_proj z₀
    rw [← hz₀_eq]
    exact hcomb_cont.continuousAt.tendsto.comp hpair_tend
  refine mem_closure_of_tendsto hx_tend ?_
  filter_upwards [hx_tend.eventually (hWo.mem_nhds hz₀_W)] with m hmW
  exact ⟨⟨(hx_seq_reg m).1, hmW⟩, hXreg_man (x_seq m) (hx_seq_reg m)⟩

private theorem prime_germ_smooth_locus_dim_main {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (D : PrimeParamData p) (hq_pos : 1 ≤ D.q) (hq_lt : D.q < n) :
    (idealZeroGerm p).IsAnalyticGerm ∧
    (idealZeroGerm p).dimWithBot = (D.q : WithBot ℕ) ∧
    ∀ Y : Set (Cn n), SetGerm.ofSet Y = idealZeroGerm p →
      ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ (0 : Cn n) ∈ U₀ ∧
        ∀ U : Set (Cn n), IsOpen U → (0 : Cn n) ∈ U → U ⊆ U₀ →
          Y ∩ U ⊆ closure {z ∈ Y ∩ U | IsComplexManifoldAt D.q Y z} := by
  classical
  obtain ⟨S⟩ := exists_primeRepPolydisc hp D
  have hp' : D.p'.IsPrime := hp.comap _
  let cyl := cylinderSet (polydisc S.r') (polydisc S.r'')
  let X := {z ∈ cyl | ∀ l : Fin S.M, (S.g l).repFn z = 0}
  have hcyl_open : IsOpen cyl := isOpen_cylinderSet (isOpen_polydisc S.r') (isOpen_polydisc S.r'')
  have h0_cyl : (0 : Cn n) ∈ cyl :=
    ⟨by rw [map_zero]; exact zero_mem_polydisc S.hr'_pos,
     by rw [map_zero]; exact zero_mem_polydisc S.hr''_pos⟩
  have hcyl_full : ∀ z ∈ cyl, z ∈ cylinderSet (polydisc S.r'₀) (polydisc S.r'') := fun z hz =>
    ⟨(S.hsub_q hz.1).in_r'₀, hz.2⟩
  have hX_eq : SetGerm.ofSet X = idealZeroGerm D.p' := by
    rw [S.hspan, idealZeroGerm_span, genZeroGerm, SetGerm.ofSet_eq_iff]
    refine Filter.eventually_of_mem (hcyl_open.mem_nhds h0_cyl) fun z hz => propext ?_
    simp [X, hz]
  have hX_dense := primeRepPolydisc_dense hp S hq_pos hq_lt
  have hdim_X : (idealZeroGerm D.p').dimWithBot = (D.q : WithBot ℕ) := by
    apply le_antisymm
    · rw [← hX_eq]
      unfold SetGerm.dimWithBot
      refine csSup_le' ?_
      rintro _ ⟨d, hd, rfl⟩
      change (SetGerm.ofSet X : SetGerm0 n).HasDimNear d at hd
      rw [SetGerm.hasDimNear_ofSet] at hd
      obtain ⟨p₀, hp₀, hp₀_man⟩ := hd cyl hcyl_open h0_cyl
      obtain ⟨_, W_d, O_d, φ_d, ψ_d, hWd, hp₀W, hOd, hφd, hψd, himg_d, hleft_d⟩ := hp₀_man
      have hOd_ne : O_d.Nonempty := by
        have hp₀_im : p₀ ∈ φ_d '' O_d := himg_d ▸ ⟨hp₀.1, hp₀W⟩
        exact ⟨hp₀_im.choose, hp₀_im.choose_spec.1⟩
      have hmap_d : Set.MapsTo φ_d O_d W_d := fun u hu =>
        (himg_d ▸ ⟨u, hu, rfl⟩ : φ_d u ∈ X ∩ W_d).2
      have hfin_d : ∀ z' : Cn D.q, ({u ∈ O_d | projFirst D.q (φ_d u) = z'}).Finite := by
        intro z'
        by_cases hz'_r' : z' ∈ polydisc S.r'
        · let rootSet : ∀ j : Fin (n - D.q), Set ℂ := fun j =>
            {w : ℂ | (polyEvalAt (D.P_coord j) z').eval w = 0}
          have hfin_j : ∀ j : Fin (n - D.q), (rootSet j).Finite := fun j =>
            ((S.hsub_q hz'_r').P_coord_monic j).ne_zero |> fun hne =>
              ((polyEvalAt (D.P_coord j) z').roots.finite_toSet).subset fun w hw => by
                simpa [rootSet, Polynomial.mem_roots hne] using hw
          let prodSet : Set (Fin (n - D.q) → ℂ) := Set.univ.pi rootSet
          have hfin_prod : prodSet.Finite := Set.Finite.pi hfin_j
          let F_fib : Cn d → (Fin (n - D.q) → ℂ) := fun u j => projRest D.q (φ_d u) j
          have hF_inj : Set.InjOn F_fib {u ∈ O_d | projFirst D.q (φ_d u) = z'} := by
            intro u₁ hu₁ u₂ hu₂ heq
            have hrest : projRest D.q (φ_d u₁) = projRest D.q (φ_d u₂) := Cn.ext fun j => congrFun heq j
            have hfirst : projFirst D.q (φ_d u₁) = projFirst D.q (φ_d u₂) := hu₁.2.trans hu₂.2.symm
            have hφ_eq : φ_d u₁ = φ_d u₂ := by
              rw [← combineCoords_proj (φ_d u₁), ← combineCoords_proj (φ_d u₂), hfirst, hrest]
            rw [← hleft_d u₁ hu₁.1, ← hleft_d u₂ hu₂.1, hφ_eq]
          have hF_maps : Set.MapsTo F_fib {u ∈ O_d | projFirst D.q (φ_d u) = z'} prodSet := by
            intro u hu j _
            have hφ_X : φ_d u ∈ X := (himg_d.subset ⟨u, hu.1, rfl⟩).1
            have hφ_full := S.hsub_full (hcyl_full (φ_d u) hφ_X.1)
            have h0 := hφ_full.P_coord_van hφ_X.2 j
            rw [hφ_full.P_coord_eq j, hu.2] at h0
            exact h0
          exact Set.Finite.of_finite_image (hfin_prod.subset hF_maps.image_subset) hF_inj
        · have hemp : {u ∈ O_d | projFirst D.q (φ_d u) = z'} = ∅ := by
            ext u
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hu heq
            have hφ_X : φ_d u ∈ X := (himg_d.subset ⟨u, hu, rfl⟩).1
            exact hz'_r' (heq ▸ hφ_X.1.1)
          rw [hemp]
          exact Set.finite_empty
      by_contra hlt
      have hqd_lt : D.q < d := WithBot.coe_lt_coe.mp (lt_of_not_ge hlt)
      have hd_eq := (exists_open_image_or_infinite_fibre_of_holo hqd_lt.le hOd hOd_ne hWd hφd hψd
        hmap_d hleft_d hfin_d).1
      omega
    · rw [← hX_eq]
      unfold SetGerm.dimWithBot
      refine le_csSup ⟨(n : WithBot ℕ), by
        rintro _ ⟨d, hd, rfl⟩
        change (SetGerm.ofSet X : SetGerm0 n).HasDimNear d at hd
        exact WithBot.coe_le_coe.mpr hd.le_ambient⟩ ?_
      refine ⟨D.q, ?_, rfl⟩
      change (SetGerm.ofSet X : SetGerm0 n).HasDimNear D.q
      rw [SetGerm.hasDimNear_ofSet]
      intro U hUo h0U
      obtain ⟨W₀, hW₀o, h0W₀, hW₀_dense⟩ := hX_dense
      let U' : Set (Cn n) := U ∩ W₀
      have hU'o : IsOpen U' := hUo.inter hW₀o
      have h0U' : (0 : Cn n) ∈ U' := ⟨h0U, h0W₀⟩
      have h0_X : (0 : Cn n) ∈ X := by
        refine ⟨h0_cyl, fun l => ?_⟩
        have hgl_mem : S.g l ∈ D.p' := S.hspan ▸ Ideal.subset_span ⟨l, rfl⟩
        have hgl_eval0 : (S.g l).eval0 = 0 := by
          by_contra hne
          exact hp'.ne_top (Ideal.eq_top_of_isUnit_mem D.p' hgl_mem ((Weierstrass.PolydiscSeries.isUnit_iff_eval0_ne_zero _).mpr hne))
        rw [repFn_zero_at_zero, hgl_eval0]
      have hcl := hW₀_dense U' hU'o h0U' Set.inter_subset_right ⟨h0_X, h0U'⟩
      have hne_set : {w ∈ X ∩ U' | IsComplexManifoldAt D.q X w}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, closure_empty] at hcl
        exact hcl
      obtain ⟨p₀, ⟨hp₀X, hp₀U'⟩, hp₀_man⟩ := hne_set
      exact ⟨p₀, ⟨hp₀X, hp₀U'.1⟩, hp₀_man⟩
  exact prime_germ_transfer_cle D hX_eq hdim_X hX_dense

/-- Embedded smooth-locus density and dimension formula for `idealZeroGerm p` (`pf-p10-germs-smoothLocus`
target): `Z(p)` is an analytic germ of dimension `D.q`, and its `D.q`-manifold locus is dense in
every sufficiently small representative. -/
theorem prime_germ_smooth_locus_dim {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (D : PrimeParamData p) :
    (idealZeroGerm p).IsAnalyticGerm ∧
    (idealZeroGerm p).dimWithBot = (D.q : WithBot ℕ) ∧
    ∀ Y : Set (Cn n), SetGerm.ofSet Y = idealZeroGerm p →
      ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ (0 : Cn n) ∈ U₀ ∧
        ∀ U : Set (Cn n), IsOpen U → (0 : Cn n) ∈ U → U ⊆ U₀ →
          Y ∩ U ⊆ closure {z ∈ Y ∩ U | IsComplexManifoldAt D.q Y z} := by
  by_cases hq0 : D.q = 0
  · exact prime_germ_smooth_locus_dim_q_zero hp D hq0
  · by_cases hqn : D.q = n
    · exact prime_germ_smooth_locus_dim_q_eq_n hp D hqn
    · have hq_pos : 1 ≤ D.q := Nat.pos_of_ne_zero hq0
      have hq_lt : D.q < n := lt_of_le_of_ne D.hq_le hqn
      exact prime_germ_smooth_locus_dim_main hp D hq_pos hq_lt

theorem dimWithBot_idealZeroGerm_of_primeParam {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (D : PrimeParamData p) :
    (idealZeroGerm p).dimWithBot = (D.q : WithBot ℕ) :=
  (prime_germ_smooth_locus_dim hp D).2.1

theorem isComplexManifoldAt_dense_of_isIrreducible {n : ℕ} {V : SetGerm0 n}
    (hV : V.IsIrreducibleAnalyticGerm) :
    V.dimWithBot ≠ ⊥ ∧
    ∀ Y : Set (Cn n), SetGerm.ofSet Y = V →
      ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ (0 : Cn n) ∈ U₀ ∧
        ∀ U : Set (Cn n), IsOpen U → (0 : Cn n) ∈ U → U ⊆ U₀ →
          Y ∩ U ⊆ closure {z ∈ Y ∩ U | IsComplexManifoldAt V.dim Y z} := by
  have hAna : V.IsAnalyticGerm := hV.1
  have hp : (vanishingIdeal V).IsPrime :=
    (isIrreducibleAnalyticGerm_iff_isPrime_vanishingIdeal hAna).mp hV
  obtain ⟨D⟩ := prime_ideal_parametrization hp
  have hmain := prime_germ_smooth_locus_dim hp D
  rw [idealZeroGerm_vanishingIdeal hAna] at hmain
  have hdim_eq : V.dim = D.q := by
    have h1 := dimWithBot_eq_coe_dim_of_ne_bot (V := V) (by rw [hmain.2.1]; simp)
    rw [hmain.2.1] at h1
    exact (WithBot.coe_injective h1).symm
  refine ⟨by rw [hmain.2.1]; simp, ?_⟩
  rw [hdim_eq]
  exact hmain.2.2

end Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus
