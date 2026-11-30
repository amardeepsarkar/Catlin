import Catlin.C87.W6a.Setting
import Catlin.C87.W6a.Ord

/-!
# Catlin.C87.W6a.AdmissiblePlane

Admissible `(n - q + 1)`-planes for a `q`-dimensional analytic germ `V` at `0 ∈ ℂⁿ` and branch
parametrizations of `1`-dimensional analytic germs (blueprint definition
`c87:def:W6-admissible-plane`; Catlin 1987, p. 132 and Proposition 3.1 (iv)).

* `Catlin.C87.W6.admissiblePlane V S`: `(V ∩ S, 0)` is a nonempty analytic germ at `0` every
  irreducible component of which has dimension `1`.
* `IsBranchParam C γ`: `γ : Δ_δ → ℂⁿ` is a nonconstant holomorphic curve on some open disc `Δ_δ`
  (`δ > 0`) with `γ 0 = 0` and image germ contained in `C`.
* Junk values: `admissiblePlane ⊥ S` is `False`; for `q > n + 1`, `n + 1 - q = 0` so `S = {0}` and
  `V ∩ S ≤ {0}` has dimension `≤ 0 ≠ 1`, making `admissiblePlane V S` `False`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-- [c87:def:W6-admissible-plane] A plane `S ∈ Gr(n - q + 1, n)` is admissible for an analytic germ
`V` at `0 ∈ ℂⁿ` of dimension `q` if `(V ∩ S, 0)` is a nonempty analytic germ all of whose
irreducible components have dimension `1`. -/
def admissiblePlane {n q : ℕ} (V : SetGerm0 n) (S : Gr (n + 1 - q) n) : Prop :=
  let VS := V ⊓ SetGerm.ofSet (S : Set (Cn n))
  VS.IsAnalyticGerm ∧ VS.irredComponents.Nonempty ∧
    ∀ C ∈ VS.irredComponents, C.dimWithBot = (1 : WithBot ℕ)

/-- A branch parametrization of an irreducible `1`-dimensional analytic germ `C` at `0 ∈ ℂⁿ`:
a holomorphic map `γ : Δ_δ → ℂⁿ` on some open disc `Δ_δ` (`δ > 0`) with `γ 0 = 0`, not eventually
`0` near `0`, and `(γ(Δ_δ), 0) ≤ C` (`c87:def:W6-admissible-plane`). -/
def IsBranchParam {n : ℕ} (C : SetGerm0 n) (γ : ℂ → Cn n) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ γ (disc δ) ∧ γ 0 = 0 ∧
    ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0) ∧ SetGerm.ofSet (γ '' disc δ) ≤ C

section API

@[simp] theorem not_admissiblePlane_bot {n q : ℕ} (S : Gr (n + 1 - q) n) :
    ¬ admissiblePlane (q := q) (⊥ : SetGerm0 n) S := by
  rintro ⟨_, hne, _⟩
  simp at hne

/-- Whenever `(V ∩ S, 0)` equals the germ of a `1`-dimensional complex line `L ∈ Gr(1, n)`, `S` is
admissible for `V` with unique component `L`. -/
theorem admissiblePlane_of_inter_eq_line {n q : ℕ} {V : SetGerm0 n}
    {S : Gr (n + 1 - q) n} (L : Gr 1 n)
    (hVS : V ⊓ SetGerm.ofSet (S : Set (Cn n)) = SetGerm.ofSet (L : Set (Cn n))) :
    admissiblePlane V S := by
  have hirr : (SetGerm.ofSet (L : Set (Cn n)) : SetGerm0 n).IsIrreducibleAnalyticGerm :=
    SetGerm.isIrreducibleAnalyticGerm_submodule L.subspace
  have hcomp : (SetGerm.ofSet (L : Set (Cn n)) : SetGerm0 n).irredComponents =
      {SetGerm.ofSet (L : Set (Cn n))} :=
    SetGerm.irredComponents_of_irreducible hirr
  have hdim : (SetGerm.ofSet (L : Set (Cn n)) : SetGerm0 n).dimWithBot = (1 : WithBot ℕ) :=
    (SetGerm.isVarietyGerm_gr L).2
  dsimp only [admissiblePlane]
  rw [hVS, hcomp]
  exact ⟨hirr.1, Set.singleton_nonempty _, fun C hC => (Set.mem_singleton_iff.mp hC) ▸ hdim⟩

/-- At `q = n`, every complex line `S ∈ Gr(n + 1 - n, n)` is admissible for `(ℂⁿ, 0)` (`⊤`). -/
theorem admissiblePlane_top_self {n : ℕ} (S : Gr (n + 1 - n) n) :
    admissiblePlane (q := n) (⊤ : SetGerm0 n) S := by
  let L : Gr 1 n := ⟨S.subspace, by rw [S.finrank_eq]; omega⟩
  exact admissiblePlane_of_inter_eq_line L (top_inf_eq _)

theorem IsBranchParam.congr_of_eventuallyEq {n : ℕ} {C : SetGerm0 n} {γ₁ γ₂ : ℂ → Cn n}
    (h : IsBranchParam C γ₁) (heq : γ₁ =ᶠ[𝓝 (0 : ℂ)] γ₂) :
    IsBranchParam C γ₂ := by
  obtain ⟨δ, hδ, hdiff₁, h0₁, hnc₁, himg₁⟩ := h
  obtain ⟨W, hW_nhds, hW_eq⟩ := Filter.eventually_iff_exists_mem.mp heq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hW_nhds
  let δ' : ℝ := min δ r
  have hδ' : 0 < δ' := lt_min hδ hr_pos
  have hsub_δ : disc δ' ⊆ disc δ := Metric.ball_subset_ball (min_le_left δ r)
  have hsub_W : disc δ' ⊆ W := fun t ht =>
    hr_sub (Metric.ball_subset_ball (min_le_right δ r) ht)
  have hdiff₂ : DifferentiableOn ℂ γ₂ (disc δ') :=
    (hdiff₁.mono hsub_δ).congr fun t ht => (hW_eq t (hsub_W ht)).symm
  have h0₂ : γ₂ 0 = 0 := (hW_eq 0 (hsub_W (zero_mem_disc.mpr hδ'))).symm.trans h0₁
  have hnc₂ : ¬ (γ₂ =ᶠ[𝓝 (0 : ℂ)] 0) := fun h₂0 => hnc₁ (heq.trans h₂0)
  have himg_sub : γ₂ '' disc δ' ⊆ γ₁ '' disc δ := by
    rintro z ⟨t, ht, rfl⟩
    exact ⟨t, hsub_δ ht, hW_eq t (hsub_W ht)⟩
  exact ⟨δ', hδ', hdiff₂, h0₂, hnc₂, (SetGerm.ofSet_mono himg_sub).trans himg₁⟩

/-- Equivalence of `IsBranchParam C γ` with existence of a concrete representative `X` of `C`
containing `γ(Δ_δ)` and a point `t ∈ Δ_δ` with `γ(t) ≠ 0`. -/
theorem isBranchParam_iff_rep {n : ℕ} {C : SetGerm0 n} {γ : ℂ → Cn n} :
    IsBranchParam C γ ↔
      ∃ (δ : ℝ) (X : Set (Cn n)), 0 < δ ∧ DifferentiableOn ℂ γ (disc δ) ∧
        γ 0 = 0 ∧ (∃ t ∈ disc δ, γ t ≠ 0) ∧ SetGerm.ofSet X = C ∧ γ '' disc δ ⊆ X := by
  constructor
  · rintro ⟨δ, hδ, hdiff, h0, hnc, himg⟩
    have hex_ne : ∃ t ∈ disc δ, γ t ≠ 0 := by
      by_contra hall0
      apply hnc
      exact Filter.eventually_of_mem ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ)) fun t ht =>
        Classical.not_not.mp fun hne => hall0 ⟨t, ht, hne⟩
    obtain ⟨t₀, ht₀, hγt₀⟩ := hex_ne
    have hle : (SetGerm.ofSet (γ '' disc δ) : SetGerm0 n) ≤ SetGerm.ofSet C.rep := by
      simpa using himg
    obtain ⟨U, hU_nhds, hU_imp⟩ := Filter.eventually_iff_exists_mem.mp hle
    have hcont : ContinuousAt γ 0 :=
      hdiff.continuousOn.continuousAt ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ))
    have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
      have ht : Filter.Tendsto γ (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) := h0 ▸ hcont.tendsto
      exact ht hU_nhds
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
    let δ' : ℝ := min δ r
    have hδ' : 0 < δ' := lt_min hδ hr_pos
    have hsub_δ : disc δ' ⊆ disc δ := Metric.ball_subset_ball (min_le_left δ r)
    have hex_ne' : ∃ t ∈ disc δ', γ t ≠ 0 := by
      by_contra hall0'
      have hana : AnalyticOnNhd ℂ γ (disc δ) := hdiff.analyticOnNhd (isOpen_disc δ)
      have h0_nhd : γ =ᶠ[𝓝 (0 : ℂ)] 0 :=
        Filter.eventually_of_mem ((isOpen_disc δ').mem_nhds (zero_mem_disc.mpr hδ')) fun t ht =>
          Classical.not_not.mp fun hne => hall0' ⟨t, ht, hne⟩
      have heq0 := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_disc δ) (zero_mem_disc.mpr hδ) h0_nhd ht₀
      exact hγt₀ heq0
    refine ⟨δ', C.rep, hδ', hdiff.mono hsub_δ, h0, hex_ne', C.ofSet_rep, ?_⟩
    rintro z ⟨t, ht, rfl⟩
    have htU : γ t ∈ U := hr_sub (Metric.ball_subset_ball (min_le_right δ r) ht)
    exact hU_imp (γ t) htU ⟨t, hsub_δ ht, rfl⟩
  · rintro ⟨δ, X, hδ, hdiff, h0, ⟨t₀, ht₀, hγt₀⟩, rfl, hsub⟩
    refine ⟨δ, hδ, hdiff, h0, ?_, SetGerm.ofSet_mono hsub⟩
    intro h0_nhd
    have hana : AnalyticOnNhd ℂ γ (disc δ) := hdiff.analyticOnNhd (isOpen_disc δ)
    have heq0 := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_disc δ) (zero_mem_disc.mpr hδ) h0_nhd ht₀
    exact hγt₀ heq0

theorem IsBranchParam.one_le_ord {n : ℕ} {C : SetGerm0 n} {γ : ℂ → Cn n}
    (h : IsBranchParam C γ) : (1 : ℕ∞) ≤ ord γ := by
  obtain ⟨_, _, _, h0, _, _⟩ := h
  exact one_le_ordVec_of_eq_zero h0

theorem IsBranchParam.ord_lt_top {n : ℕ} {C : SetGerm0 n} {γ : ℂ → Cn n}
    (h : IsBranchParam C γ) : ord γ < ⊤ := by
  obtain ⟨δ, hδ, hdiff, h0, hnc, _⟩ := h
  have hex_coord : ∃ i : Fin n, ¬ ((fun t => γ t i) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0) := by
    by_contra hall
    apply hnc
    have hfin : ∀ i : Fin n, (fun t => γ t i) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := fun i =>
      Classical.not_not.mp fun hni => hall ⟨i, hni⟩
    refine (Filter.eventually_all.mpr hfin).mono fun t ht => ?_
    apply Cn.ext
    intro i
    exact ht i
  obtain ⟨i₀, hi₀⟩ := hex_coord
  have hi_diff : DifferentiableOn ℂ (fun t => γ t i₀) (disc δ) :=
    (EuclideanSpace.proj (𝕜 := ℂ) i₀).differentiable.comp_differentiableOn hdiff
  have hi0 : γ 0 i₀ = 0 := by simp [h0]
  have hlt := ord_lt_top_of_holomorphic_nonconst hδ hi_diff (by simpa [hi0] using hi₀)
  exact lt_of_le_of_lt (iInf_le (fun i : Fin n => ordScalar (fun t => γ t i)) i₀) hlt

theorem IsBranchParam.ord_coe_ne_zero {n : ℕ} {C : SetGerm0 n} {γ : ℂ → Cn n}
    (h : IsBranchParam C γ) : ((ord γ : ℕ∞) : ℝ≥0∞) ≠ 0 := by
  have h1 : (1 : ℝ≥0∞) ≤ ((ord γ : ℕ∞) : ℝ≥0∞) := by
    exact_mod_cast h.one_le_ord
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one h1)

theorem IsBranchParam.ord_coe_ne_top {n : ℕ} {C : SetGerm0 n} {γ : ℂ → Cn n}
    (h : IsBranchParam C γ) : ((ord γ : ℕ∞) : ℝ≥0∞) ≠ ⊤ := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt h.ord_lt_top)
  rw [← hm]
  exact ENNReal.natCast_ne_top m

/-- Linear ray `ζ ↦ ζ • w` (`w ≠ 0`) is a branch parametrization of the complex line `ℂ ∙ w`. -/
theorem isBranchParam_linear_ray {n : ℕ} {w : Cn n} (hw : w ≠ 0) :
    IsBranchParam (SetGerm.ofSet (Submodule.span ℂ {w} : Set (Cn n))) (fun ζ : ℂ => ζ • w) := by
  refine ⟨1, zero_lt_one,
    ((differentiable_id : Differentiable ℂ (fun ζ : ℂ => ζ)).smul
      (differentiable_const w)).differentiableOn,
    by simp, ?_, ?_⟩
  · intro h0
    obtain ⟨r, hr_pos, hr0⟩ := Metric.mem_nhds_iff.mp h0
    let ζ₀ : ℂ := ((r / 2 : ℝ) : ℂ)
    have hζ₀_mem : ζ₀ ∈ Metric.ball (0 : ℂ) r := by
      simp only [Metric.mem_ball, dist_zero_right, ζ₀, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos)]
      linarith
    have hζ₀_ne : ζ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hr_pos))
    have hsmul0 : ζ₀ • w = 0 := hr0 hζ₀_mem
    exact hw ((smul_eq_zero.mp hsmul0).resolve_left hζ₀_ne)
  · apply SetGerm.ofSet_mono
    rintro z ⟨ζ, _, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨ζ, rfl⟩

/-- Every branch parametrization `γ` of the complex line `ℂ ∙ w` (`w ≠ 0`) factors near `0` as
`γ(ζ) = ψ(ζ) • w` for a nonconstant holomorphic scalar germ `ψ` with `ψ 0 = 0`. -/
theorem isBranchParam_span_singleton_factor {n : ℕ} {w : Cn n} (hw : w ≠ 0) {γ : ℂ → Cn n}
    (hγ : IsBranchParam (SetGerm.ofSet (Submodule.span ℂ {w} : Set (Cn n))) γ) :
    ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ DifferentiableOn ℂ ψ (disc δ) ∧
      ψ 0 = 0 ∧ ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧ ∀ᶠ ζ in 𝓝 (0 : ℂ), γ ζ = ψ ζ • w := by
  have hex_i : ∃ i : Fin n, w i ≠ 0 := by
    by_contra hall
    apply hw
    apply Cn.ext
    intro i
    exact Classical.not_not.mp fun hni => hall ⟨i, hni⟩
  obtain ⟨i₀, hwi₀⟩ := hex_i
  obtain ⟨δ, hδ, hdiff, h0, hnc, himg⟩ := hγ
  let ψ : ℂ → ℂ := fun ζ => γ ζ i₀ / w i₀
  have hψ_diff : DifferentiableOn ℂ ψ (disc δ) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i₀).differentiable.comp_differentiableOn hdiff).div_const (w i₀)
  have hψ0 : ψ 0 = 0 := by simp [ψ, h0]
  obtain ⟨U, hU_nhds, hU_imp⟩ := Filter.eventually_iff_exists_mem.mp himg
  have hcont : ContinuousAt γ 0 :=
    hdiff.continuousOn.continuousAt ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ))
  have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℂ) := (h0 ▸ hcont.tendsto) hU_nhds
  have heq_nhd : ∀ᶠ ζ in 𝓝 (0 : ℂ), γ ζ = ψ ζ • w := by
    refine Filter.eventually_of_mem
      (Filter.inter_mem ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ)) hpre)
      fun ζ ⟨hζδ, hζU⟩ => ?_
    have hmem_span : γ ζ ∈ Submodule.span ℂ {w} := hU_imp (γ ζ) hζU ⟨ζ, hζδ, rfl⟩
    rw [Submodule.mem_span_singleton] at hmem_span
    obtain ⟨c, hc⟩ := hmem_span
    have hci₀ : γ ζ i₀ = c * w i₀ := by
      have := congrArg (fun v : Cn n => v i₀) hc.symm
      simpa using this
    have hc_eq : c = ψ ζ := by
      dsimp [ψ]
      rw [hci₀, mul_div_cancel_right₀ c hwi₀]
    rw [← hc_eq, hc]
  have hψ_nc : ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro hψ0_ev
    apply hnc
    refine (heq_nhd.and hψ0_ev).mono fun ζ ⟨hγ_eq, hψ_eq⟩ => ?_
    have h0z : ψ ζ = 0 := hψ_eq
    rw [hγ_eq, h0z, zero_smul]
    rfl
  exact ⟨δ, ψ, hδ, hψ_diff, hψ0, hψ_nc, heq_nhd⟩

end API

end Catlin.C87.W6
