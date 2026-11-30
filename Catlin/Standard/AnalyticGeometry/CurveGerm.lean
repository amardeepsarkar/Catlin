import Mathlib
import Catlin.C87.W6a.AdmissiblePlane
import Catlin.Standard.AnalyticGeometry.AnalyticGerms
import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.Standard.AnalyticGeometry.CurveGerm

Shared foundational definitions and proved lemmas supporting `found:curve-germ`
(`Catlin.Cited.curveGerm`) in local complex-analytic geometry over `Catlin.C87.W6`:

1. **Punctured-disc connectedness & finite closed partitions (`0 sorry`)**:
   connectedness of `puncturedDisc δ` for `0 < δ`, finite clopen-partition uniqueness on
   connected sets, finite-union germ identities, and punctured-disc nonvanishing of nonconstant
   holomorphic curves.
2. **Local curve normalization `IsHomeoNhdOfZero` and `IsCurveNormalization` (`0 sorry`)**:
   homeomorphism `disc 1 ≃ₜ (β '' disc 1)`, preservation of germ equality `SetGerm.ofSet (β '' disc η)`
   for every `η ∈ (0, 1]`, `IsBranchParam C β`, compact/closed sub-disc images, and isolation of
   critical points of `β`.
3. **Factorization of holomorphic curves from decomposition + normalization (`0 sorry`)**:
   complete derivation of part (c) of `found:curve-germ` from parts (a) and (b) via punctured-disc
   connectedness, 1D holomorphic inverse function theorem, and Riemann removable singularity;
   plus open-mapping neighbourhood coverage (`open_mapping_disc_subset`, `germ_eq_of_comp_homeo`)
   and positive integer order extraction (`exists_pos_nat_ord_of_holo_nonconst`).
4. **Downstream `C87` adapters (`0 sorry`)**:
   - `prop31_components_of_curveGerm` and `prop31_components_of_coord_pow_of_curveGerm` (for
     `c87:prop:3.1`, Steps 9–10);
   - `reparam_factorization_of_curveGerm` (for `c87:aux:W6-reparam`);
   - `isBranchParam_component_of_curveGerm` (for `c87:thm:W6-comparison`, Steps 15–16).
5. **Unconditional instances (`0 sorry`)**:
   complete end-to-end verification for `X = ⊥`, single complex lines `L : Gr 1 n`, and finite
   unions of distinct complex lines `L : Fin P → Gr 1 n`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.AnalyticGerms

namespace Catlin.Standard.AnalyticGeometry.CurveGerm

/-! ### 1. Punctured-disc connectedness, finite partitions, and nonvanishing -/

section TopologyHelpers

private theorem invFunOn_mem_of_mem_image {α β : Type*} [Nonempty α] {f : α → β} {s : Set α}
    {y : β} (hy : y ∈ f '' s) : Function.invFunOn f s y ∈ s := by
  have hex : ∃ x ∈ s, f x = y := hy
  simp only [Function.invFunOn, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

/-- The punctured open disc `Δ*_δ = disc δ \ {0}` is connected whenever `0 < δ`. -/
theorem isConnected_puncturedDisc {δ : ℝ} (hδ : 0 < δ) : IsConnected (puncturedDisc δ) := by
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hS_conn : IsConnected (Set.Ioo (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)) :=
    (isConnected_Ioo hδ).prod isConnected_univ
  have himg : φ '' (Set.Ioo (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)) = puncturedDisc δ := by
    ext z
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hrδ⟩, _⟩, rfl⟩
      have hnorm : ‖φ (r, θ)‖ = r := by
        simp only [φ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos hr0]
      have hne : φ (r, θ) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm
        linarith
      exact ⟨by simpa [disc, Metric.mem_ball, dist_zero_right, hnorm] using hrδ, hne⟩
    · rintro ⟨hz_ball, hz_ne⟩
      have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      have hz_norm_lt : ‖z‖ < δ := by simpa [disc, Metric.mem_ball, dist_zero_right] using hz_ball
      refine ⟨(‖z‖, Complex.arg z), ⟨⟨hz_norm_pos, hz_norm_lt⟩, trivial⟩, ?_⟩
      simp [φ, Complex.norm_mul_exp_arg_mul_I z]
  rw [← himg]
  exact hS_conn.image φ hφ_cont.continuousOn

private theorem isClosed_biUnion_finset_helper {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → Set α) (hf : ∀ i ∈ s, IsClosed (f i)) :
    IsClosed (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any finite pairwise-disjoint closed cover of a connected set `S` is wholly contained in a
unique piece. -/
theorem exists_unique_of_closed_partition {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsConnected S) {P : ℕ} {A : Fin P → Set α}
    (hA_closed : ∀ j : Fin P, IsClosed {x : S | x.1 ∈ A j})
    (hA_disj : Pairwise fun i j : Fin P => Disjoint (S ∩ A i) (S ∩ A j))
    (hA_cov : S ⊆ ⋃ j : Fin P, A j) :
    ∃! j : Fin P, S ⊆ A j := by
  have hS_pre : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.isPreconnected
  obtain ⟨x₀, hx₀S⟩ := hS.nonempty
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin P, x₀ ∈ A j₀ := by
    simpa [Set.mem_iUnion] using hA_cov hx₀S
  have hsub_j₀ : S ⊆ A j₀ := by
    let B : Fin P → Set S := fun j => {x : S | x.1 ∈ A j}
    let U : Set S := B j₀
    let V : Set S := ⋃ i ∈ Finset.univ.erase j₀, B i
    have hU_cl : IsClosed U := hA_closed j₀
    have hV_cl : IsClosed V :=
      isClosed_biUnion_finset_helper (Finset.univ.erase j₀) B fun i _ => hA_closed i
    have hUV_cov : (Set.univ : Set S) ⊆ U ∪ V := by
      intro x _
      obtain ⟨j, hj⟩ : ∃ j : Fin P, x.1 ∈ A j := by
        simpa [Set.mem_iUnion] using hA_cov x.2
      by_cases hj_eq : j = j₀
      · left; subst hj_eq; exact hj
      · right; exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_eq, Finset.mem_univ j⟩, hj⟩
    have hUV_disj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro x hxU hxV
      obtain ⟨i, hi_mem, hxBi⟩ := Set.mem_iUnion₂.mp hxV
      have hij : i ≠ j₀ := (Finset.mem_erase.mp hi_mem).1
      exact Set.disjoint_left.mp (hA_disj hij) ⟨x.2, hxBi⟩ ⟨x.2, hxU⟩
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
        isPreconnected_univ U V hU_cl hV_cl hUV_cov hUV_disj with hSU | hSV
    · intro x hxS
      exact hSU (Set.mem_univ ⟨x, hxS⟩)
    · exfalso
      have hx₀U : (⟨x₀, hx₀S⟩ : S) ∈ U := hj₀
      have hx₀V : (⟨x₀, hx₀S⟩ : S) ∈ V := hSV (Set.mem_univ (⟨x₀, hx₀S⟩ : S))
      exact Set.disjoint_left.mp hUV_disj hx₀U hx₀V
  refine ⟨j₀, hsub_j₀, fun j hj_sub => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hA_disj hne) ⟨hx₀S, hj_sub hx₀S⟩ ⟨hx₀S, hsub_j₀ hx₀S⟩

/-- Finite supremum of set germs equals the germ of the union. -/
theorem ofSet_iUnion_fin {n P : ℕ} (R : Fin P → Set (Cn n)) :
    (Finset.univ : Finset (Fin P)).sup (fun j => (SetGerm.ofSet (R j) : SetGerm0 n)) =
      SetGerm.ofSet (⋃ j : Fin P, R j) := by
  have haux : ∀ s : Finset (Fin P),
      s.sup (fun j => (SetGerm.ofSet (R j) : SetGerm0 n)) =
        SetGerm.ofSet (⋃ j ∈ s, R j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      rw [Finset.sup_insert, ih, ← SetGerm.ofSet_union]
      congr 1
      ext z
      simp
  simpa using haux Finset.univ

/-- Shrinking a disc so a continuous map vanishing at `0` stays in a given open neighbourhood `U` of `0`. -/
theorem exists_disc_mapsTo_of_continuousOn {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {γ : ℂ → Cn n} (hcont : ContinuousOn γ (disc δ)) (h0 : γ 0 = 0)
    {U : Set (Cn n)} (hUo : IsOpen U) (h0U : (0 : Cn n) ∈ U) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ Set.MapsTo γ (disc δ₁) U := by
  have hca : ContinuousAt γ 0 := hcont.continuousAt ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ))
  have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℂ) := hca.preimage_mem_nhds (by rw [h0]; exact hUo.mem_nhds h0U)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min δ r, lt_min hδ hr_pos, min_le_left δ r, fun ζ hζ => ?_⟩
  exact hr_sub (Metric.ball_subset_ball (min_le_right δ r) hζ)

/-- A holomorphic curve `γ : Δ_δ → ℂⁿ` that is not eventually `0` near `0` is nonvanishing on a
smaller punctured disc `Δ*_{δ₁}`. -/
theorem exists_puncturedDisc_ne_zero_of_holo_nonconst {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {γ : ℂ → Cn n} (hdiff : DifferentiableOn ℂ γ (disc δ))
    (hnc : ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0)) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ ∀ ζ ∈ puncturedDisc δ₁, γ ζ ≠ 0 := by
  have hex : ∃ i : Fin n, ¬ ((fun ζ => γ ζ i) =ᶠ[𝓝 (0 : ℂ)] 0) := by
    by_contra hall
    apply hnc
    have hfin : ∀ i : Fin n, (fun ζ => γ ζ i) =ᶠ[𝓝 (0 : ℂ)] 0 := fun i =>
      Classical.not_not.mp fun hni => hall ⟨i, hni⟩
    refine (Filter.eventually_all.mpr hfin).mono fun ζ hζ => ?_
    apply Cn.ext
    intro i
    exact hζ i
  obtain ⟨i₀, hi₀⟩ := hex
  have hi_diff : DifferentiableOn ℂ (fun ζ => γ ζ i₀) (disc δ) :=
    (EuclideanSpace.proj (𝕜 := ℂ) i₀).differentiable.comp_differentiableOn hdiff
  have hi_ana : AnalyticAt ℂ (fun ζ => γ ζ i₀) 0 :=
    (hi_diff.analyticOnNhd (isOpen_disc δ)) 0 (zero_mem_disc.mpr hδ)
  have hne_punct : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), γ ζ i₀ ≠ 0 :=
    (hi_ana.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hi₀
  obtain ⟨U, hU_nhds, hU_imp⟩ := Filter.eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp hne_punct)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨min δ r, lt_min hδ hr_pos, min_le_left δ r, fun ζ hζ => ?_⟩
  intro hγ0
  have hζ_r : ζ ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball (min_le_right δ r) hζ.1
  have hcoord : γ ζ i₀ = 0 := by simp [hγ0]
  exact hU_imp ζ (hr_sub hζ_r) hζ.2 hcoord

end TopologyHelpers

/-! ### 2. Local curve normalization `IsHomeoNhdOfZero` and `IsCurveNormalization` -/

section Normalization

/-- `β : ℂ → ℂⁿ` is a homeomorphism of `disc 1` onto a neighbourhood of `0` in `R : Set (Cn n)`:
`β` maps `disc 1` bijectively and bicontinuously onto `β '' disc 1 ⊆ R`, and `β '' disc 1` contains
`R ∩ U` for some open neighbourhood `U` of `0 ∈ ℂⁿ`. -/
structure IsHomeoNhdOfZero {n : ℕ} (R : Set (Cn n)) (β : ℂ → Cn n) : Prop where
  /-- Injectivity of `β` on `Δ_1`. -/
  injOn : Set.InjOn β (disc 1)
  /-- Continuity of `β` on `Δ_1`. -/
  continuousOn : ContinuousOn β (disc 1)
  /-- Continuity of the inverse on `β(Δ_1)`. -/
  continuousOn_inv : ContinuousOn (Function.invFunOn β (disc 1)) (β '' disc 1)
  /-- Containment `β(Δ_1) ⊆ R`. -/
  image_subset : β '' disc 1 ⊆ R
  /-- Neighbourhood property: `R ∩ U ⊆ β(Δ_1)` for an open `U ∋ 0`. -/
  exists_nhd_subset : ∃ U : Set (Cn n), IsOpen U ∧ (0 : Cn n) ∈ U ∧ R ∩ U ⊆ β '' disc 1

/-- Bundle `β : ℂ → ℂⁿ` being a holomorphic normalization of a `1`-dimensional irreducible germ `C`:
holomorphic on `disc 1`, `β 0 = 0`, and a homeomorphism onto a neighbourhood of `0` in a
representative `R` of `C`. -/
def IsCurveNormalization {n : ℕ} (C : SetGerm0 n) (β : ℂ → Cn n) : Prop :=
  DifferentiableOn ℂ β (disc 1) ∧ β 0 = 0 ∧
  ∃ R : Set (Cn n), SetGerm.ofSet R = C ∧ IsHomeoNhdOfZero R β

/-- Homeomorphism `disc 1 ≃ₜ (β '' disc 1)` extracted from `IsHomeoNhdOfZero R β`. -/
noncomputable def IsHomeoNhdOfZero.homeomorph {n : ℕ} {R : Set (Cn n)} {β : ℂ → Cn n}
    (h : IsHomeoNhdOfZero R β) : disc (1 : ℝ) ≃ₜ (β '' disc 1) where
  toFun ζ := ⟨β ζ.1, ⟨ζ.1, ζ.2, rfl⟩⟩
  invFun z := ⟨Function.invFunOn β (disc 1) z.1, invFunOn_mem_of_mem_image z.2⟩
  left_inv ζ := Subtype.ext (h.injOn.bijOn_image.invOn_invFunOn.1 ζ.2)
  right_inv z := Subtype.ext (h.injOn.bijOn_image.invOn_invFunOn.2 z.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp h.continuousOn).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp h.continuousOn_inv).subtype_mk _

/-- For any `η ∈ (0, 1]`, `β '' disc η` is a neighbourhood of `0` in `R`. -/
theorem IsHomeoNhdOfZero.image_disc_nhd {n : ℕ} {R : Set (Cn n)} {β : ℂ → Cn n}
    (h : IsHomeoNhdOfZero R β) (h0 : β 0 = 0) {η : ℝ} (hη_pos : 0 < η) :
    ∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧ R ∩ V ⊆ β '' disc η := by
  let e := h.homeomorph
  let O_sub : Set (disc (1 : ℝ)) := {ζ : disc (1 : ℝ) | ζ.1 ∈ disc η}
  have hO_open : IsOpen O_sub := (isOpen_disc η).preimage continuous_subtype_val
  have heO_open : IsOpen (e '' O_sub) := e.isOpenMap O_sub hO_open
  obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp heO_open
  have h0_mem : (⟨0, zero_mem_disc.mpr zero_lt_one⟩ : disc (1 : ℝ)) ∈ O_sub :=
    zero_mem_disc.mpr hη_pos
  have h0_im : e ⟨0, zero_mem_disc.mpr zero_lt_one⟩ ∈ e '' O_sub := ⟨_, h0_mem, rfl⟩
  have h0W : (0 : Cn n) ∈ W := by
    rw [← hW_eq] at h0_im
    exact h0 ▸ h0_im
  obtain ⟨U, hUo, h0U, hRU⟩ := h.exists_nhd_subset
  refine ⟨U ∩ W, hUo.inter hWo, ⟨h0U, h0W⟩, fun z ⟨hzR, hzU, hzW⟩ => ?_⟩
  have hz_im : z ∈ β '' disc 1 := hRU ⟨hzR, hzU⟩
  have hz_pre : (⟨z, hz_im⟩ : β '' disc 1) ∈ Subtype.val ⁻¹' W := hzW
  rw [hW_eq] at hz_pre
  obtain ⟨ζ, hζO, hζ_eq⟩ := hz_pre
  have hval := congrArg Subtype.val hζ_eq
  exact ⟨ζ.1, hζO, hval⟩

/-- Every sub-disc image `β '' disc η` (`0 < η ≤ 1`) represents the same germ at `0` as `R`. -/
theorem IsHomeoNhdOfZero.ofSet_image_disc {n : ℕ} {R : Set (Cn n)} {β : ℂ → Cn n}
    (h : IsHomeoNhdOfZero R β) (h0 : β 0 = 0) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    (SetGerm.ofSet (β '' disc η) : SetGerm0 n) = SetGerm.ofSet R := by
  obtain ⟨V, hVo, h0V, hRV⟩ := h.image_disc_nhd h0 hη_pos
  rw [SetGerm.ofSet_eq_iff_nhd]
  refine ⟨V, hVo, h0V, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨ζ, hζ, rfl⟩, hzV⟩
    exact ⟨h.image_subset ⟨ζ, Metric.ball_subset_ball hη_le hζ, rfl⟩, hzV⟩
  · rintro ⟨hzR, hzV⟩
    exact ⟨hRV ⟨hzR, hzV⟩, hzV⟩

/-- Images of strictly smaller closed discs `closedBall 0 r` (`r < 1`) are compact and closed. -/
theorem IsHomeoNhdOfZero.image_closedBall_isClosed {n : ℕ} {R : Set (Cn n)} {β : ℂ → Cn n}
    (h : IsHomeoNhdOfZero R β) {r : ℝ} (hr : r < 1) :
    IsCompact (β '' Metric.closedBall (0 : ℂ) r) ∧ IsClosed (β '' Metric.closedBall (0 : ℂ) r) := by
  have hcomp : IsCompact (β '' Metric.closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (h.continuousOn.mono (Metric.closedBall_subset_ball hr))
  exact ⟨hcomp, hcomp.isClosed⟩

/-- `(R ∩ B(0, s)) \ {0}` is nonempty for every `s > 0`. -/
theorem IsHomeoNhdOfZero.punctured_inter_ball_nonempty {n : ℕ} {R : Set (Cn n)} {β : ℂ → Cn n}
    (h : IsHomeoNhdOfZero R β) (h0 : β 0 = 0) {s : ℝ} (hs : 0 < s) :
    ((R ∩ Metric.ball (0 : Cn n) s) \ {(0 : Cn n)}).Nonempty := by
  have hca : ContinuousAt β 0 :=
    h.continuousOn.continuousAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr zero_lt_one))
  have hball_nhd : Metric.ball (0 : Cn n) s ∈ 𝓝 (β 0) := by
    rw [h0]
    exact Metric.ball_mem_nhds 0 hs
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hca.preimage_mem_nhds hball_nhd)
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
  let ζ₀ : ℂ := (r : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = r := by
    simp [ζ₀, Real.norm_of_nonneg (le_of_lt hr_pos)]
  have hζ₀_disc : ζ₀ ∈ disc 1 := by
    rw [disc, Metric.mem_ball, dist_zero_right, hζ₀_norm]
    linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
  have hζ₀_ball : ζ₀ ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, hζ₀_norm]
    linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
  have hζ₀_ne : ζ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  have hβ_ne : β ζ₀ ≠ 0 := by
    intro heq
    exact hζ₀_ne (h.injOn hζ₀_disc (zero_mem_disc.mpr zero_lt_one) (heq.trans h0.symm))
  exact ⟨β ζ₀, ⟨h.image_subset ⟨ζ₀, hζ₀_disc, rfl⟩, hδ_sub hζ₀_ball⟩, hβ_ne⟩

/-- A holomorphic homeomorphism `β : Δ_1 → R` is a valid `IsBranchParam C β`. -/
theorem isBranchParam_of_holo_homeo {n : ℕ} {C : SetGerm0 n} {R : Set (Cn n)}
    (hRC : SetGerm.ofSet R = C) {β : ℂ → Cn n}
    (hdiff : DifferentiableOn ℂ β (disc 1)) (h0 : β 0 = 0) (hhomeo : IsHomeoNhdOfZero R β) :
    IsBranchParam C β := by
  refine ⟨1, zero_lt_one, hdiff, h0, ?_, ?_⟩
  · intro h_ev0
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp h_ev0
    let r' : ℝ := min (1 / 2) (r / 2)
    have hpos : 0 < r' := lt_min (by norm_num) (half_pos hr_pos)
    let ζ₀ : ℂ := (r' : ℂ)
    have hζ₀_norm : ‖ζ₀‖ = r' := by
      simp [ζ₀, Real.norm_of_nonneg (le_of_lt hpos)]
    have hζ₀_disc : ζ₀ ∈ disc 1 := by
      rw [disc, Metric.mem_ball, dist_zero_right, hζ₀_norm]
      linarith [min_le_left (1 / 2 : ℝ) (r / 2)]
    have hζ₀_r : ζ₀ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, hζ₀_norm]
      linarith [min_le_right (1 / 2 : ℝ) (r / 2)]
    have hζ₀_ne : ζ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    have hβ0 : β ζ₀ = 0 := hr_sub hζ₀_r
    exact hζ₀_ne (hhomeo.injOn hζ₀_disc (zero_mem_disc.mpr zero_lt_one) (hβ0.trans h0.symm))
  · rw [hhomeo.ofSet_image_disc h0 zero_lt_one le_rfl, hRC]

/-- Every injective holomorphic curve `β : Δ_1 → ℂⁿ` has a coordinate `i₀` whose derivative is
nonvanishing on some punctured disc `Δ*_η` (`0 < η ≤ 1`). -/
theorem exists_deriv_coord_ne_zero_puncturedDisc {n : ℕ} {β : ℂ → Cn n}
    (hdiff : DifferentiableOn ℂ β (disc 1)) (hinj : Set.InjOn β (disc 1)) :
    ∃ (i₀ : Fin n) (η : ℝ), 0 < η ∧ η ≤ 1 ∧
      ∀ w ∈ puncturedDisc η, deriv (fun u => β u i₀) w ≠ 0 := by
  have hex : ∃ (i₀ : Fin n) (w₀ : ℂ), w₀ ∈ disc 1 ∧ deriv (fun u => β u i₀) w₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hconst : ∀ i : Fin n, ∀ w ∈ disc 1, β w i = β 0 i := by
      intro i w hw
      have hi_diff : DifferentiableOn ℂ (fun u => β u i) (disc 1) :=
        (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hdiff
      exact (isOpen_disc 1).is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        hi_diff (fun z hz => hall i z hz) hw (zero_mem_disc.mpr zero_lt_one)
    have heq : β (1 / 2 : ℂ) = β 0 := by
      apply Cn.ext
      intro i
      exact hconst i (1 / 2 : ℂ) (by norm_num [disc, Metric.mem_ball])
    have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
    exact hne (hinj (by norm_num [disc, Metric.mem_ball]) (zero_mem_disc.mpr zero_lt_one) heq)
  obtain ⟨i₀, w₀, hw₀, hderiv_ne⟩ := hex
  let g : ℂ → ℂ := deriv (fun u => β u i₀)
  have hi_diff : DifferentiableOn ℂ (fun u => β u i₀) (disc 1) :=
    (EuclideanSpace.proj (𝕜 := ℂ) i₀).differentiable.comp_differentiableOn hdiff
  have hg_ana : AnalyticOnNhd ℂ g (disc 1) := (hi_diff.analyticOnNhd (isOpen_disc 1)).deriv
  have hg_not_ev0 : ¬ (g =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro hg0
    exact hderiv_ne (hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_disc 1) (zero_mem_disc.mpr zero_lt_one) hg0 hw₀)
  have hg_punct : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w ≠ 0 :=
    ((hg_ana 0 (zero_mem_disc.mpr zero_lt_one)).eventually_eq_or_eventually_ne
      analyticAt_const).resolve_left hg_not_ev0
  obtain ⟨U, hU_nhds, hU_imp⟩ :=
    Filter.eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp hg_punct)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨i₀, min 1 r, lt_min zero_lt_one hr_pos, min_le_left 1 r, fun w hw => ?_⟩
  exact hU_imp w (hr_sub (Metric.ball_subset_ball (min_le_right 1 r) hw.1)) hw.2

end Normalization

/-! ### 3. Derivation of part (c) from (a) + (b), open mapping, and order extraction -/

section Factorization

/-- Derivation of `found:curve-germ` (c) from the decomposition/disjointness of (a) and the
holomorphic homeomorphism parametrizations of (b), proved with `0 sorry`. -/
theorem curveGerm_partC_of_ab {n P : ℕ} {X : SetGerm0 n}
    {C_comp : Fin P → SetGerm0 n} {repComp : Fin P → Set (Cn n)} {β : Fin P → ℂ → Cn n}
    (hX_eq : X = Finset.univ.sup C_comp)
    (hrep_eq : ∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j)
    (hdisj : ∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)})
    (hB : ∀ j : Fin P,
      DifferentiableOn ℂ (β j) (disc 1) ∧ β j 0 = 0 ∧ IsHomeoNhdOfZero (repComp j) (β j))
    {γ : ℂ → Cn n} {δ : ℝ} (hδ : 0 < δ) (hγ_diff : DifferentiableOn ℂ γ (disc δ))
    (hγ0 : γ 0 = 0) (hγ_nc : ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0))
    (hγ_sub : SetGerm.ofSet (γ '' disc δ) ≤ X) :
    ∃! j : Fin P, ∃ (δ' : ℝ) (ψ : ℂ → ℂ),
      0 < δ' ∧ δ' ≤ δ ∧ DifferentiableOn ℂ ψ (disc δ') ∧
      ψ 0 = 0 ∧ ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧
      Set.MapsTo ψ (disc δ') (disc 1) ∧
      ∀ ζ ∈ disc δ', γ ζ = β j (ψ ζ) := by
  have hX_rep : X = SetGerm.ofSet (⋃ j : Fin P, repComp j) := by
    rw [hX_eq, ← ofSet_iUnion_fin]
    refine Finset.sup_congr rfl fun j _ => (hrep_eq j).symm
  have hγ_le_union : (SetGerm.ofSet (γ '' disc δ) : SetGerm0 n) ≤
      SetGerm.ofSet (⋃ j : Fin P, repComp j) := hX_rep ▸ hγ_sub
  obtain ⟨W_X, hW_X_nhds, hW_X_imp⟩ := Filter.eventually_iff_exists_mem.mp hγ_le_union
  obtain ⟨U_X, hU_X_sub, hU_Xo, h0U_X⟩ := mem_nhds_iff.mp hW_X_nhds
  let B_comp : Fin P → Set (Cn n) := fun j => β j '' Metric.closedBall (0 : ℂ) (1 / 2)
  have hB_closed : ∀ j : Fin P, IsClosed (B_comp j) := fun j =>
    ((hB j).2.2.image_closedBall_isClosed (by norm_num)).2
  have hB_nhd : ∀ j : Fin P, ∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧
      repComp j ∩ V ⊆ B_comp j := by
    intro j
    obtain ⟨V, hVo, h0V, hRV⟩ := (hB j).2.2.image_disc_nhd (hB j).2.1 (by norm_num : (0 : ℝ) < 1 / 2)
    refine ⟨V, hVo, h0V, hRV.trans (Set.image_mono Metric.ball_subset_closedBall)⟩
  choose V_nhd hV_open h0V_nhd hRV_sub using hB_nhd
  let V_all : Set (Cn n) := U_X ∩ ⋂ j : Fin P, V_nhd j
  have hV_all_open : IsOpen V_all := hU_Xo.inter (isOpen_iInter_of_finite hV_open)
  have h0_V_all : (0 : Cn n) ∈ V_all := ⟨h0U_X, Set.mem_iInter.mpr h0V_nhd⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hγ_maps_V⟩ :=
    exists_disc_mapsTo_of_continuousOn hδ hγ_diff.continuousOn hγ0 hV_all_open h0_V_all
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hγ_ne⟩ :=
    exists_puncturedDisc_ne_zero_of_holo_nonconst hδ₁_pos
      (hγ_diff.mono (Metric.ball_subset_ball hδ₁_le)) hγ_nc
  have hδ₂_le_δ : δ₂ ≤ δ := le_trans hδ₂_le hδ₁_le
  let S : Set ℂ := puncturedDisc δ₂
  have hS_conn : IsConnected S := isConnected_puncturedDisc hδ₂_pos
  let A : Fin P → Set ℂ := fun j => γ ⁻¹' B_comp j
  have hγ_cont_S : Continuous (S.domRestrict γ) :=
    continuousOn_iff_continuous_domRestrict.mp
      (hγ_diff.continuousOn.mono fun _ hζ => Metric.ball_subset_ball hδ₂_le_δ hζ.1)
  have hA_closed : ∀ j : Fin P, IsClosed {ζ : S | ζ.1 ∈ A j} := fun j =>
    (hB_closed j).preimage hγ_cont_S
  have hB_sub_rep : ∀ j : Fin P, B_comp j ⊆ repComp j := fun j =>
    (Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))).trans
      (hB j).2.2.image_subset
  have hA_disj : Pairwise fun i j : Fin P => Disjoint (S ∩ A i) (S ∩ A j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ζ hζi hζj
    have hmem_i : γ ζ ∈ repComp i := hB_sub_rep i hζi.2
    have hmem_j : γ ζ ∈ repComp j := hB_sub_rep j hζj.2
    have h0 : γ ζ ∈ ({(0 : Cn n)} : Set (Cn n)) := (hdisj i j hij) ▸ ⟨hmem_i, hmem_j⟩
    exact hγ_ne ζ hζi.1 h0
  have hA_cov : S ⊆ ⋃ j : Fin P, A j := by
    intro ζ hζS
    have hζ_disc : ζ ∈ disc δ := Metric.ball_subset_ball hδ₂_le_δ hζS.1
    have hγζ_V : γ ζ ∈ V_all := hγ_maps_V (Metric.ball_subset_ball hδ₂_le hζS.1)
    have hγζ_union : γ ζ ∈ ⋃ j : Fin P, repComp j :=
      hW_X_imp (γ ζ) (hU_X_sub hγζ_V.1) ⟨ζ, hζ_disc, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hγζ_union
    exact Set.mem_iUnion.mpr ⟨j, hRV_sub j ⟨hj, Set.mem_iInter.mp hγζ_V.2 j⟩⟩
  obtain ⟨j₀, hj₀_sub, _⟩ := exists_unique_of_closed_partition hS_conn hA_closed hA_disj hA_cov
  have hγ_disc₂_B : ∀ ζ ∈ disc δ₂, γ ζ ∈ B_comp j₀ := by
    intro ζ hζ
    by_cases hζ0 : ζ = 0
    · subst hζ0
      rw [hγ0, ← (hB j₀).2.1]
      exact ⟨0, Metric.mem_closedBall_self (by norm_num), rfl⟩
    · exact hj₀_sub ⟨hζ, hζ0⟩
  have hγ_disc₂_img : ∀ ζ ∈ disc δ₂, γ ζ ∈ β j₀ '' disc 1 := fun ζ hζ =>
    Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)) (hγ_disc₂_B ζ hζ)
  let ψ : ℂ → ℂ := fun ζ => Function.invFunOn (β j₀) (disc 1) (γ ζ)
  have hψ_comp : ∀ ζ ∈ disc δ₂, β j₀ (ψ ζ) = γ ζ := fun ζ hζ =>
    (hB j₀).2.2.injOn.bijOn_image.invOn_invFunOn.2 (hγ_disc₂_img ζ hζ)
  have hψ_maps₂ : Set.MapsTo ψ (disc δ₂) (disc 1) := fun ζ hζ =>
    invFunOn_mem_of_mem_image (hγ_disc₂_img ζ hζ)
  have hψ0 : ψ 0 = 0 := by
    have h0_im : (0 : ℂ) ∈ disc 1 := zero_mem_disc.mpr zero_lt_one
    have hmem0 : (0 : ℂ) ∈ disc δ₂ := zero_mem_disc.mpr hδ₂_pos
    exact (hB j₀).2.2.injOn (hψ_maps₂ hmem0) h0_im
      ((hψ_comp 0 hmem0).trans (hγ0.trans (hB j₀).2.1.symm))
  have hψ_cont₂ : ContinuousOn ψ (disc δ₂) :=
    (hB j₀).2.2.continuousOn_inv.comp (hγ_diff.continuousOn.mono (Metric.ball_subset_ball hδ₂_le_δ))
      hγ_disc₂_img
  obtain ⟨i₀, η, hη_pos, hη_le, hβ_deriv_ne⟩ :=
    exists_deriv_coord_ne_zero_puncturedDisc (hB j₀).1 (hB j₀).2.2.injOn
  have hψ_ca0 : ContinuousAt ψ 0 :=
    hψ_cont₂.continuousAt ((isOpen_disc δ₂).mem_nhds (zero_mem_disc.mpr hδ₂_pos))
  have hη_nhd : disc η ∈ 𝓝 (ψ 0) := by
    rw [hψ0]
    exact (isOpen_disc η).mem_nhds (zero_mem_disc.mpr hη_pos)
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp (hψ_ca0.preimage_mem_nhds hη_nhd)
  let δ' : ℝ := min δ₂ r'
  have hδ'_pos : 0 < δ' := lt_min hδ₂_pos hr'_pos
  have hδ'_le₂ : δ' ≤ δ₂ := min_le_left δ₂ r'
  have hδ'_le : δ' ≤ δ := le_trans hδ'_le₂ hδ₂_le_δ
  have hψ_maps_η : Set.MapsTo ψ (disc δ') (disc η) := fun ζ hζ =>
    hr'_sub (Metric.ball_subset_ball (min_le_right δ₂ r') hζ)
  have hψ_maps₁ : Set.MapsTo ψ (disc δ') (disc 1) := fun ζ hζ =>
    Metric.ball_subset_ball hη_le (hψ_maps_η hζ)
  have hψ_punct_diff : DifferentiableOn ℂ ψ (puncturedDisc δ') := by
    intro ζ₀ hζ₀
    have hζ₀_disc₂ : ζ₀ ∈ disc δ₂ := Metric.ball_subset_ball hδ'_le₂ hζ₀.1
    have hζ₀_discδ : ζ₀ ∈ disc δ := Metric.ball_subset_ball hδ'_le hζ₀.1
    have hψζ₀_ne : ψ ζ₀ ≠ 0 := by
      intro h0
      have heq : γ ζ₀ = 0 := by
        rw [← hψ_comp ζ₀ hζ₀_disc₂, h0, (hB j₀).2.1]
      exact hγ_ne ζ₀ ⟨hζ₀_disc₂, hζ₀.2⟩ heq
    have hw₀_punct : ψ ζ₀ ∈ puncturedDisc η := ⟨hψ_maps_η hζ₀.1, hψζ₀_ne⟩
    have hw₀_disc1 : ψ ζ₀ ∈ disc 1 := Metric.ball_subset_ball hη_le hw₀_punct.1
    let f : ℂ → ℂ := fun u => β j₀ u i₀
    have hf_diff : DifferentiableOn ℂ f (disc 1) :=
      (EuclideanSpace.proj (𝕜 := ℂ) i₀).differentiable.comp_differentiableOn (hB j₀).1
    have hf_cd : ContDiffOn ℂ ∞ f (disc 1) :=
      (hf_diff.analyticOnNhd (isOpen_disc 1)).contDiffOn (isOpen_disc 1).uniqueDiffOn
    have hc_ne : deriv f (ψ ζ₀) ≠ 0 := hβ_deriv_ne (ψ ζ₀) hw₀_punct
    let c : ℂ := deriv f (ψ ζ₀)
    let e : ℂ ≃L[ℂ] ℂ :=
      { toLinearEquiv :=
          { toFun := fun t => c * t
            invFun := fun t => c⁻¹ * t
            map_add' := fun _ _ => mul_add _ _ _
            map_smul' := fun a x => by simp only [smul_eq_mul, RingHom.id_apply]; ring
            left_inv := fun t => by simp [c, hc_ne]
            right_inv := fun t => by simp [c, hc_ne] }
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hf_hasFDeriv : HasFDerivAt f (e : ℂ →L[ℂ] ℂ) (ψ ζ₀) := by
      have hderiv := (hf_diff.differentiableAt ((isOpen_disc 1).mem_nhds hw₀_disc1)).hasDerivAt.hasFDerivAt
      convert hderiv using 1
      ext
      simp [e, c, mul_comm]
    obtain ⟨U₀, V₀, g, hU₀_open, hw₀_U₀, _, hV₀_open, hfw_V₀, _, _, hg_cd, _, _, hg_left, _, _, _⟩ :=
      Catlin.contDiffOn_inverse_function (isOpen_disc 1) hw₀_disc1 hf_cd hf_hasFDeriv (by simp)
    have hψ_ca : ContinuousAt ψ ζ₀ :=
      hψ_cont₂.continuousAt ((isOpen_disc δ₂).mem_nhds hζ₀_disc₂)
    have hev_U₀ : ∀ᶠ ζ in 𝓝 ζ₀, ψ ζ ∈ U₀ := hψ_ca.preimage_mem_nhds (hU₀_open.mem_nhds hw₀_U₀)
    have hev_disc₂ : ∀ᶠ ζ in 𝓝 ζ₀, ζ ∈ disc δ₂ := (isOpen_disc δ₂).mem_nhds hζ₀_disc₂
    have hev_eq : ψ =ᶠ[𝓝 ζ₀] fun ζ => g (γ ζ i₀) := by
      refine (hev_U₀.and hev_disc₂).mono fun ζ ⟨hζ_U₀, hζ_disc₂⟩ => ?_
      have hβeq : f (ψ ζ) = γ ζ i₀ := congrArg (fun v : Cn n => v i₀) (hψ_comp ζ hζ_disc₂)
      dsimp only
      change f (ψ ζ) = (γ ζ).ofLp i₀ at hβeq
      rw [← hβeq, hg_left (ψ ζ) hζ_U₀]
    have hγi₀_diff : DifferentiableAt ℂ (fun ζ => γ ζ i₀) ζ₀ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) i₀).differentiableAt).comp ζ₀
        (hγ_diff.differentiableAt ((isOpen_disc δ).mem_nhds hζ₀_discδ))
    have hg_diff : DifferentiableAt ℂ g (γ ζ₀ i₀) := by
      have hmemV : γ ζ₀ i₀ ∈ V₀ := by
        have hβeq : f (ψ ζ₀) = γ ζ₀ i₀ := congrArg (fun v : Cn n => v i₀) (hψ_comp ζ₀ hζ₀_disc₂)
        rwa [← hβeq]
      exact (hg_cd.contDiffAt (hV₀_open.mem_nhds hmemV)).differentiableAt (by simp)
    exact ((hg_diff.comp ζ₀ hγi₀_diff).congr_of_eventuallyEq hev_eq).differentiableWithinAt
  have hBdd : BddAbove (norm ∘ ψ '' (Metric.ball (0 : ℂ) δ' \ {(0 : ℂ)})) := by
    refine ⟨η, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact le_of_lt (by simpa [disc, Metric.mem_ball, dist_zero_right] using hψ_maps_η hζ.1)
  have hψ_upd_diff :
      DifferentiableOn ℂ (Function.update ψ 0 (Filter.limUnder (𝓝[≠] (0 : ℂ)) ψ)) (disc δ') :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hδ'_pos)
      hψ_punct_diff hBdd
  have hlim : Filter.limUnder (𝓝[≠] (0 : ℂ)) ψ = ψ 0 :=
    ((hψ_cont₂.continuousAt ((isOpen_disc δ₂).mem_nhds (zero_mem_disc.mpr hδ₂_pos))).mono_left
      nhdsWithin_le_nhds).limUnder_eq
  have hupd_eq : Function.update ψ 0 (Filter.limUnder (𝓝[≠] (0 : ℂ)) ψ) = ψ := by
    rw [hlim, Function.update_eq_self]
  have hψ_diff : DifferentiableOn ℂ ψ (disc δ') := hupd_eq ▸ hψ_upd_diff
  have hψ_nc : ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro h0
    apply hγ_nc
    have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ disc δ' := (isOpen_disc δ').mem_nhds (zero_mem_disc.mpr hδ'_pos)
    refine (h0.and hev).mono fun ζ ⟨hψz, hζ⟩ => ?_
    have hψz' : ψ ζ = 0 := hψz
    change γ ζ = 0
    rw [← hψ_comp ζ (Metric.ball_subset_ball hδ'_le₂ hζ), hψz', (hB j₀).2.1]
  refine ⟨j₀, ⟨δ', ψ, hδ'_pos, hδ'_le, hψ_diff, hψ0, hψ_nc, hψ_maps₁,
    fun ζ hζ => (hψ_comp ζ (Metric.ball_subset_ball hδ'_le₂ hζ)).symm⟩, ?_⟩
  rintro j₁ ⟨δ₁', ψ₁, hδ₁'_pos, _, _, _, _, hψ₁_maps, hcomp₁⟩
  by_contra hij
  let r_min : ℝ := min δ' δ₁'
  have hr_min_pos : 0 < r_min := lt_min hδ'_pos hδ₁'_pos
  let t_test : ℝ := min (r_min / 2) (δ₂ / 2)
  have hpos_test : 0 < t_test := lt_min (half_pos hr_min_pos) (half_pos hδ₂_pos)
  let ζ_test : ℂ := (t_test : ℂ)
  have hζ_norm : ‖ζ_test‖ = t_test := by
    simp [ζ_test, Real.norm_of_nonneg (le_of_lt hpos_test)]
  have hζ_ne : ζ_test ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos_test)
  have hζ_disc₂ : ζ_test ∈ disc δ₂ := by
    rw [disc, Metric.mem_ball, dist_zero_right, hζ_norm]
    linarith [min_le_right (r_min / 2) (δ₂ / 2)]
  have hζ_disc' : ζ_test ∈ disc δ' := by
    rw [disc, Metric.mem_ball, dist_zero_right, hζ_norm]
    linarith [min_le_left (r_min / 2) (δ₂ / 2), min_le_left δ' δ₁']
  have hζ_disc₁' : ζ_test ∈ disc δ₁' := by
    rw [disc, Metric.mem_ball, dist_zero_right, hζ_norm]
    linarith [min_le_left (r_min / 2) (δ₂ / 2), min_le_right δ' δ₁']
  have hmem_j₀ : γ ζ_test ∈ repComp j₀ := by
    rw [← hψ_comp ζ_test hζ_disc₂]
    exact (hB j₀).2.2.image_subset ⟨ψ ζ_test, hψ_maps₁ hζ_disc', rfl⟩
  have hmem_j₁ : γ ζ_test ∈ repComp j₁ := by
    rw [hcomp₁ ζ_test hζ_disc₁']
    exact (hB j₁).2.2.image_subset ⟨ψ₁ ζ_test, hψ₁_maps hζ_disc₁', rfl⟩
  have h0_eq : γ ζ_test ∈ ({(0 : Cn n)} : Set (Cn n)) :=
    (hdisj j₀ j₁ (Ne.symm hij)) ▸ ⟨hmem_j₀, hmem_j₁⟩
  exact hγ_ne ζ_test ⟨hζ_disc₂, hζ_ne⟩ h0_eq

/-- Extract a finite positive integer vanishing order `1 ≤ d` for a nonconstant holomorphic
function `ψ : Δ_δ → ℂ` with `ψ 0 = 0`. -/
theorem exists_pos_nat_ord_of_holo_nonconst {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ ψ (disc δ)) (h0 : ψ 0 = 0) (hnc : ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0)) :
    ∃ d : ℕ, 1 ≤ d ∧ ord ψ = (d : ℕ∞) := by
  have h1 : (1 : ℕ∞) ≤ ord ψ := by
    rw [ord_complex_eq]
    exact one_le_ordScalar_of_eq_zero h0
  have hnc' : ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] fun _ => ψ 0) := by
    intro h
    apply hnc
    exact h.mono fun ζ hζ => by simpa [h0] using hζ
  have hlt : ord ψ < ⊤ := ord_lt_top_of_holomorphic_nonconst hδ hdiff hnc'
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hlt)
  have hd_pos : 1 ≤ d := by
    have h1' : ((1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by simpa [hd] using h1
    exact Nat.cast_le.mp h1'
  exact ⟨d, hd_pos, hd.symm⟩

/-- Open mapping theorem for a nonconstant holomorphic `ψ : Δ_{δ'} → ℂ` with `ψ 0 = 0`:
`ψ(Δ_{δ'})` contains an open disc `Δ_η` (`0 < η ≤ 1`). -/
theorem open_mapping_disc_subset {δ' : ℝ} (hδ' : 0 < δ') {ψ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ ψ (disc δ')) (h0 : ψ 0 = 0) (hnc : ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ disc η ⊆ ψ '' disc δ' := by
  have hana : AnalyticAt ℂ ψ 0 :=
    (hdiff.analyticOnNhd (isOpen_disc δ')) 0 (zero_mem_disc.mpr hδ')
  have hnot_const : ¬ (∀ᶠ z in 𝓝 (0 : ℂ), ψ z = ψ 0) := by
    intro h
    apply hnc
    exact h.mono fun z hz => by simpa [h0] using hz
  have hmap : 𝓝 (0 : ℂ) ≤ Filter.map ψ (𝓝 (0 : ℂ)) := by
    simpa [h0] using (hana.eventually_constant_or_nhds_le_map_nhds).resolve_left hnot_const
  have him_nhd : ψ '' disc δ' ∈ 𝓝 (0 : ℂ) :=
    hmap (Filter.image_mem_map ((isOpen_disc δ').mem_nhds (zero_mem_disc.mpr hδ')))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp him_nhd
  refine ⟨min 1 r, lt_min zero_lt_one hr_pos, min_le_left 1 r, ?_⟩
  exact (Metric.ball_subset_ball (min_le_right 1 r)).trans hr_sub

/-- Composition `γ = β ∘ ψ` on `Δ_{δ'}` with `ψ` nonconstant holomorphic and `β` a normalization
of `C` covers a full neighbourhood of `0` in `R` and therefore has germ `C` at `0`. -/
theorem germ_eq_of_comp_homeo {n : ℕ} {C : SetGerm0 n} {R : Set (Cn n)}
    (hRC : SetGerm.ofSet R = C) {β : ℂ → Cn n} (h0β : β 0 = 0) (hhomeo : IsHomeoNhdOfZero R β)
    {γ : ℂ → Cn n} {δ' : ℝ} (hδ' : 0 < δ') {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (disc δ')) (hψ0 : ψ 0 = 0)
    (hψ_nc : ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0)) (hψ_maps : Set.MapsTo ψ (disc δ') (disc 1))
    (hcomp : ∀ ζ ∈ disc δ', γ ζ = β (ψ ζ)) :
    (SetGerm.ofSet (γ '' disc δ') : SetGerm0 n) = C ∧
      ∃ s : ℝ, 0 < s ∧
        (R ∩ Metric.ball (0 : Cn n) s) ⊆ γ '' disc δ' ∧
        ((R ∩ Metric.ball (0 : Cn n) s) \ {(0 : Cn n)}) ⊆ γ '' puncturedDisc δ' := by
  obtain ⟨η, hη_pos, _, hη_sub⟩ := open_mapping_disc_subset hδ' hψ_diff hψ0 hψ_nc
  obtain ⟨V, hVo, h0V, hRV⟩ := hhomeo.image_disc_nhd h0β hη_pos
  obtain ⟨s, hs_pos, hs_sub⟩ := Metric.isOpen_iff.mp hVo 0 h0V
  have hcov : (R ∩ Metric.ball (0 : Cn n) s) ⊆ γ '' disc δ' := by
    intro z ⟨hzR, hzs⟩
    obtain ⟨w, hw_η, rfl⟩ := hRV ⟨hzR, hs_sub hzs⟩
    obtain ⟨ζ, hζ_δ', rfl⟩ := hη_sub hw_η
    exact ⟨ζ, hζ_δ', hcomp ζ hζ_δ'⟩
  have hcov_punct : ((R ∩ Metric.ball (0 : Cn n) s) \ {(0 : Cn n)}) ⊆ γ '' puncturedDisc δ' := by
    intro z ⟨hz_mem, hz_ne⟩
    obtain ⟨ζ, hζ_δ', hγζ⟩ := hcov hz_mem
    have hζ_ne : ζ ≠ 0 := by
      rintro rfl
      apply hz_ne
      rw [← hγζ, hcomp 0 (zero_mem_disc.mpr hδ'), hψ0, h0β]
      rfl
    exact ⟨ζ, ⟨hζ_δ', hζ_ne⟩, hγζ⟩
  have hgerm_ge : C ≤ SetGerm.ofSet (γ '' disc δ') := by
    rw [← hRC, SetGerm.ofSet_le_iff]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hs_pos) fun z hzs hzR => ?_
    exact hcov ⟨hzR, hzs⟩
  have hgerm_le : SetGerm.ofSet (γ '' disc δ') ≤ C := by
    rw [← hRC]
    refine SetGerm.ofSet_mono ?_
    rintro z ⟨ζ, hζ, rfl⟩
    rw [hcomp ζ hζ]
    exact hhomeo.image_subset ⟨ψ ζ, hψ_maps hζ, rfl⟩
  exact ⟨le_antisymm hgerm_le hgerm_ge, s, hs_pos, hcov, hcov_punct⟩

end Factorization

/-! ### 4. Downstream `C87` adapters (`0 sorry` from the core curve-germ conclusion) -/

section Adapters

/-- Core type of the `found:curve-germ` conclusion for an analytic germ `X : SetGerm0 n`
whose irreducible components all have dimension `1`. -/
def CurveGermData {n : ℕ} (X : SetGerm0 n) : Prop :=
  ∃ (P : ℕ) (C_comp : Fin P → SetGerm0 n)
    (repX : Set (Cn n)) (repComp : Fin P → Set (Cn n))
    (β : Fin P → ℂ → Cn n),
    (Set.range C_comp = X.irredComponents ∧
      Function.Injective C_comp ∧
      X = Finset.univ.sup C_comp ∧
      SetGerm.ofSet repX = X ∧
      (∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j) ∧
      repX = ⋃ j : Fin P, repComp j ∧
      (∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)})) ∧
    (∀ j : Fin P,
      DifferentiableOn ℂ (β j) (disc 1) ∧
      β j 0 = 0 ∧
      IsHomeoNhdOfZero (repComp j) (β j)) ∧
    (∀ {γ : ℂ → Cn n} {δ : ℝ}, 0 < δ → DifferentiableOn ℂ γ (disc δ) →
      γ 0 = 0 → ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0) → SetGerm.ofSet (γ '' disc δ) ≤ X →
      ∃! j : Fin P, ∃ (δ' : ℝ) (ψ : ℂ → ℂ),
        0 < δ' ∧ δ' ≤ δ ∧ DifferentiableOn ℂ ψ (disc δ') ∧
        ψ 0 = 0 ∧ ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧
        Set.MapsTo ψ (disc δ') (disc 1) ∧
        ∀ ζ ∈ disc δ', γ ζ = β j (ψ ζ))

/-- Component count `P = 0 ↔ X = ⊥` and `1 ≤ P ↔ X ≠ ⊥` from `CurveGermData X`. -/
theorem num_components_iff_of_curveGermData {n : ℕ} {X : SetGerm0 n}
    {P : ℕ} {C_comp : Fin P → SetGerm0 n}
    (h_range : Set.range C_comp = X.irredComponents)
    (h_sup : X = Finset.univ.sup C_comp) :
    (P = 0 ↔ X = ⊥) ∧ (1 ≤ P ↔ X ≠ ⊥) ∧ (1 ≤ P ↔ X.irredComponents.Nonempty) := by
  have hp0 : P = 0 ↔ X = ⊥ := by
    constructor
    · rintro rfl
      simpa using h_sup
    · intro hX0
      by_contra hPne
      have hpos : 0 < P := Nat.pos_of_ne_zero hPne
      let j : Fin P := ⟨0, hpos⟩
      have hj : C_comp j ∈ X.irredComponents := h_range ▸ Set.mem_range_self j
      rw [hX0, SetGerm.irredComponents_bot] at hj
      exact hj
  have hp1 : 1 ≤ P ↔ X ≠ ⊥ := by
    rw [← not_iff_not, not_le, Nat.lt_one_iff, not_not]
    exact hp0
  have hp1' : 1 ≤ P ↔ X.irredComponents.Nonempty := by
    rw [← h_range]
    constructor
    · intro h
      exact ⟨C_comp ⟨0, h⟩, Set.mem_range_self _⟩
    · rintro ⟨_, ⟨j, rfl⟩⟩
      exact Nat.succ_le_of_lt (Fin.pos j)
  exact ⟨hp0, hp1, hp1'⟩

/-- If `‖γ ζ‖ ≥ c ‖ζ‖^e` on `disc ϱ` (`c > 0`, `1 ≤ e`), shrinking to any sub-disc `disc δ'`
preserves the germ `SetGerm.ofSet (γ '' disc ϱ)`. -/
theorem ofSet_image_disc_eq_of_norm_ge {n : ℕ} {γ : ℂ → Cn n} {ϱ δ' c : ℝ} {e : ℕ}
    (hc : 0 < c) (_he : 1 ≤ e) (hδ' : 0 < δ') (hδ'_le : δ' ≤ ϱ)
    (hbound : ∀ ζ ∈ disc ϱ, c * ‖ζ‖ ^ e ≤ ‖γ ζ‖) :
    (SetGerm.ofSet (γ '' disc ϱ) : SetGerm0 n) = SetGerm.ofSet (γ '' disc δ') := by
  rw [SetGerm.ofSet_eq_iff_nhd]
  have hr_pos : 0 < c * δ' ^ e := mul_pos hc (pow_pos hδ' e)
  refine ⟨Metric.ball (0 : Cn n) (c * δ' ^ e), Metric.isOpen_ball,
    Metric.mem_ball_self hr_pos, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨ζ, hζ, rfl⟩, hz_ball⟩
    have hlt_pow : ‖ζ‖ ^ e < δ' ^ e := by
      have h1 : c * ‖ζ‖ ^ e < c * δ' ^ e :=
        lt_of_le_of_lt (hbound ζ hζ) (by simpa [Metric.mem_ball, dist_zero_right] using hz_ball)
      exact (mul_lt_mul_iff_right₀ hc).mp h1
    have hlt : ‖ζ‖ < δ' := by
      by_contra hge
      have hge' : δ' ≤ ‖ζ‖ := not_lt.mp hge
      have hpow : δ' ^ e ≤ ‖ζ‖ ^ e := pow_le_pow_left₀ (le_of_lt hδ') hge' e
      linarith
    exact ⟨⟨ζ, by simpa [disc, Metric.mem_ball, dist_zero_right] using hlt, rfl⟩, hz_ball⟩
  · rintro ⟨⟨ζ, hζ, rfl⟩, hz_ball⟩
    exact ⟨⟨ζ, Metric.ball_subset_ball hδ'_le hζ, rfl⟩, hz_ball⟩

/-- Coordinate-power specialization for `Prop31`: if `γ ζ idx = ζ ^ e` on `disc ϱ` (`1 ≤ e`),
shrinking to any sub-disc `disc δ'` preserves `SetGerm.ofSet (γ '' disc ϱ)`. -/
theorem ofSet_image_disc_eq_of_coord_pow {n : ℕ} {γ : ℂ → Cn n} {ϱ δ' : ℝ}
    {idx : Fin n} {e : ℕ} (he : 1 ≤ e) (hδ' : 0 < δ') (hδ'_le : δ' ≤ ϱ)
    (hcoord : ∀ ζ ∈ disc ϱ, γ ζ idx = ζ ^ e) :
    (SetGerm.ofSet (γ '' disc ϱ) : SetGerm0 n) = SetGerm.ofSet (γ '' disc δ') := by
  refine ofSet_image_disc_eq_of_norm_ge zero_lt_one he hδ' hδ'_le fun ζ hζ => ?_
  rw [one_mul]
  calc
    ‖ζ‖ ^ e = ‖ζ ^ e‖ := (norm_pow ζ e).symm
    _ = ‖γ ζ idx‖ := by rw [hcoord ζ hζ]
    _ ≤ ‖γ ζ‖ := PiLp.norm_apply_le (γ ζ) idx

/-- Adapter for `c87:aux:W6-reparam`: extracts a single normalization `β` of an irreducible
`1`-dimensional analytic germ `C` and factors every `IsBranchParam C γ` as `γ =ᶠ[𝓝 0] β ∘ ψ`
with `1 ≤ d` and `ord ψ = d`. -/
theorem reparam_factorization_of_curveGerm {n : ℕ} {C : SetGerm0 n}
    (hC_irred : C.IsIrreducibleAnalyticGerm)
    (hCG : CurveGermData C) :
    ∃ (R : Set (Cn n)) (β : ℂ → Cn n),
      SetGerm.ofSet R = C ∧
      DifferentiableOn ℂ β (disc 1) ∧
      β 0 = 0 ∧
      IsHomeoNhdOfZero R β ∧
      IsBranchParam C β ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → SetGerm.ofSet (β '' disc r) = C) ∧
      ∀ {γ : ℂ → Cn n}, IsBranchParam C γ →
        ∃ (δ' : ℝ) (ψ : ℂ → ℂ) (d : ℕ),
          0 < δ' ∧ DifferentiableOn ℂ ψ (disc δ') ∧ ψ 0 = 0 ∧
          ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧ 1 ≤ d ∧ ord ψ = (d : ℕ∞) ∧
          Set.MapsTo ψ (disc δ') (disc 1) ∧
          (∀ ζ ∈ disc δ', γ ζ = β (ψ ζ)) ∧
          γ =ᶠ[𝓝 (0 : ℂ)] β ∘ ψ := by
  obtain ⟨P, C_comp, _, repComp, β, hA, hB, hC⟩ := hCG
  obtain ⟨hA_range, hA_inj, _, _, hA_repComp, _, _⟩ := hA
  have hcomp_C : C.irredComponents = {C} := SetGerm.irredComponents_of_irreducible hC_irred
  have hP_pos : 0 < P := by
    by_contra hP0
    have hP_eq : P = 0 := by omega
    subst hP_eq
    have hCmem : C ∈ C.irredComponents := hcomp_C ▸ Set.mem_singleton C
    rw [← hA_range] at hCmem
    obtain ⟨j, _⟩ := hCmem
    exact Fin.elim0 j
  have hsub : Subsingleton (Fin P) := by
    refine ⟨fun j₁ j₂ => hA_inj ?_⟩
    have h1 : C_comp j₁ ∈ C.irredComponents := hA_range ▸ Set.mem_range_self j₁
    have h2 : C_comp j₂ ∈ C.irredComponents := hA_range ▸ Set.mem_range_self j₂
    rw [hcomp_C, Set.mem_singleton_iff] at h1 h2
    exact h1.trans h2.symm
  have hP1 : P = 1 := by
    by_contra hP_ne
    have hP2 : 2 ≤ P := by omega
    have heq : (⟨0, by omega⟩ : Fin P) = ⟨1, by omega⟩ := Subsingleton.elim _ _
    exact absurd (congrArg Fin.val heq) (by norm_num)
  subst hP1
  let j₀ : Fin 1 := 0
  have hC0 : C_comp j₀ = C := by
    have hmem : C_comp j₀ ∈ C.irredComponents := hA_range ▸ Set.mem_range_self j₀
    rwa [hcomp_C, Set.mem_singleton_iff] at hmem
  have hrep0 : SetGerm.ofSet (repComp j₀) = C := (hA_repComp j₀).trans hC0
  have hβ0 := hB j₀
  refine ⟨repComp j₀, β j₀, hrep0, hβ0.1, hβ0.2.1, hβ0.2.2,
    isBranchParam_of_holo_homeo hrep0 hβ0.1 hβ0.2.1 hβ0.2.2,
    fun r hr_pos hr_le => (hβ0.2.2.ofSet_image_disc hβ0.2.1 hr_pos hr_le).trans hrep0, ?_⟩
  intro γ hγ
  obtain ⟨δ, hδ, hγ_diff, hγ0, hγ_nc, hγ_sub⟩ := hγ
  obtain ⟨j, ⟨δ', ψ, hδ'_pos, _, hψ_diff, hψ0, hψ_nc, hψ_maps, hcomp⟩, _⟩ :=
    hC hδ hγ_diff hγ0 hγ_nc hγ_sub
  have hj_eq : j = j₀ := Subsingleton.elim j j₀
  subst hj_eq
  obtain ⟨d, hd1, hd_ord⟩ := exists_pos_nat_ord_of_holo_nonconst hδ'_pos hψ_diff hψ0 hψ_nc
  have hev : γ =ᶠ[𝓝 (0 : ℂ)] β j₀ ∘ ψ :=
    Filter.eventually_of_mem ((isOpen_disc δ').mem_nhds (zero_mem_disc.mpr hδ'_pos)) fun ζ hζ =>
      hcomp ζ hζ
  exact ⟨δ', ψ, d, hδ'_pos, hψ_diff, hψ0, hψ_nc, hd1, hd_ord, hψ_maps, hcomp, hev⟩

/-- Adapter for `c87:thm:W6-comparison`: any `IsBranchParam X γ` for a curve germ `X` is a
branch parametrization of a unique irreducible component `C ∈ X.irredComponents`. -/
theorem isBranchParam_component_of_curveGerm {n : ℕ} {X : SetGerm0 n}
    (hCG : CurveGermData X) {γ : ℂ → Cn n} (hγ : IsBranchParam X γ) :
    ∃! C : SetGerm0 n, C ∈ X.irredComponents ∧ IsBranchParam C γ := by
  obtain ⟨P, C_comp, _, repComp, β, hA, hB, hC⟩ := hCG
  obtain ⟨hA_range, _, _, _, hA_repComp, _, hA_disj⟩ := hA
  obtain ⟨δ, hδ, hγ_diff, hγ0, hγ_nc, hγ_sub⟩ := hγ
  obtain ⟨j₀, ⟨δ', ψ, hδ'_pos, hδ'_le, hψ_diff, hψ0, hψ_nc, hψ_maps, hcomp⟩, _⟩ :=
    hC hδ hγ_diff hγ0 hγ_nc hγ_sub
  have hCj₀_mem : C_comp j₀ ∈ X.irredComponents := hA_range ▸ Set.mem_range_self j₀
  have hγ_le_j₀ : SetGerm.ofSet (γ '' disc δ') ≤ C_comp j₀ := by
    rw [← hA_repComp j₀]
    refine SetGerm.ofSet_mono ?_
    rintro z ⟨ζ, hζ, rfl⟩
    rw [hcomp ζ hζ]
    exact (hB j₀).2.2.image_subset ⟨ψ ζ, hψ_maps hζ, rfl⟩
  have hγ_j₀ : IsBranchParam (C_comp j₀) γ :=
    ⟨δ', hδ'_pos, hγ_diff.mono (Metric.ball_subset_ball hδ'_le), hγ0, hγ_nc, hγ_le_j₀⟩
  refine ⟨C_comp j₀, ⟨hCj₀_mem, hγ_j₀⟩, ?_⟩
  rintro C₁ ⟨hC₁_mem, hγ₁⟩
  rw [← hA_range] at hC₁_mem
  obtain ⟨j₁, rfl⟩ := hC₁_mem
  obtain ⟨δ₁, hδ₁, _, _, _, hγ_sub₁⟩ := hγ₁
  by_contra hne
  have hle_bot : (SetGerm.ofSet (γ '' disc (min δ' δ₁)) : SetGerm0 n) ≤
      SetGerm.ofSet {(0 : Cn n)} := by
    have h1 : (SetGerm.ofSet (γ '' disc (min δ' δ₁)) : SetGerm0 n) ≤ C_comp j₀ :=
      le_trans (SetGerm.ofSet_mono (Set.image_mono (Metric.ball_subset_ball (min_le_left δ' δ₁))))
        hγ_le_j₀
    have h2 : (SetGerm.ofSet (γ '' disc (min δ' δ₁)) : SetGerm0 n) ≤ C_comp j₁ :=
      le_trans (SetGerm.ofSet_mono (Set.image_mono (Metric.ball_subset_ball (min_le_right δ' δ₁))))
        hγ_sub₁
    have h3 : (SetGerm.ofSet (γ '' disc (min δ' δ₁)) : SetGerm0 n) ≤ C_comp j₀ ⊓ C_comp j₁ :=
      le_inf h1 h2
    have hdisj_germ : C_comp j₀ ⊓ C_comp j₁ = SetGerm.ofSet {(0 : Cn n)} := by
      rw [← hA_repComp j₀, ← hA_repComp j₁, ← SetGerm.ofSet_inter,
        hA_disj j₀ j₁ (fun heq => hne (congrArg C_comp heq.symm))]
    exact hdisj_germ ▸ h3
  obtain ⟨U, hU_nhds, hU_imp⟩ := Filter.eventually_iff_exists_mem.mp hle_bot
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let d_min := min δ' δ₁
  have hd_min : 0 < d_min := lt_min hδ'_pos hδ₁
  obtain ⟨δ_small, hδ_small_pos, hδ_small_le, hmaps_r⟩ :=
    exists_disc_mapsTo_of_continuousOn hd_min
      (hγ_diff.continuousOn.mono (Metric.ball_subset_ball (le_trans (min_le_left δ' δ₁) hδ'_le)))
      hγ0 Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
  apply hγ_nc
  refine Filter.eventually_of_mem ((isOpen_disc δ_small).mem_nhds (zero_mem_disc.mpr hδ_small_pos)) ?_
  intro ζ hζ
  have hmem_im : γ ζ ∈ γ '' disc (min δ' δ₁) :=
    ⟨ζ, Metric.ball_subset_ball hδ_small_le hζ, rfl⟩
  exact hU_imp (γ ζ) (hr_sub (hmaps_r hζ)) hmem_im

/-- Adapter for `c87:prop:3.1` Steps 9–10: given pairwise-disjoint holomorphic curves
`γ : Fin K → ℂ → ℂⁿ` on `disc (ϱ k)` whose punctured images locally cover `(repX' ∩ B(0, ρ)) \ {0}`
and whose germs are stable under shrinking `ϱ k` to `δ'`, `k ↦ germ(γ k '' disc (ϱ k))` gives a
bijection `Fin K ≃ Fin P` onto `X.irredComponents`. -/
theorem prop31_components_of_curveGerm {n K : ℕ} {X : SetGerm0 n}
    (hCG : CurveGermData X)
    {repX' : Set (Cn n)} (hrepX' : SetGerm.ofSet repX' = X)
    {ρ : ℝ} (hρ : 0 < ρ)
    {ϱ : Fin K → ℝ} {γ : Fin K → ℂ → Cn n}
    (hϱ : ∀ k : Fin K, 0 < ϱ k)
    (hγ_diff : ∀ k : Fin K, DifferentiableOn ℂ (γ k) (disc (ϱ k)))
    (hγ0 : ∀ k : Fin K, γ k 0 = 0)
    (hγ_nc : ∀ k : Fin K, ¬ (γ k =ᶠ[𝓝 (0 : ℂ)] 0))
    (hγ_sub : ∀ k : Fin K, SetGerm.ofSet (γ k '' disc (ϱ k)) ≤ X)
    (hγ_stable : ∀ k : Fin K, ∀ δ' : ℝ, 0 < δ' → δ' ≤ ϱ k →
      (SetGerm.ofSet (γ k '' disc (ϱ k)) : SetGerm0 n) = SetGerm.ofSet (γ k '' disc δ'))
    (hγ_disj : Pairwise fun k₁ k₂ : Fin K =>
      Disjoint (γ k₁ '' puncturedDisc (ϱ k₁)) (γ k₂ '' puncturedDisc (ϱ k₂)))
    (hγ_cov : ((repX' ∩ Metric.ball (0 : Cn n) ρ) \ {(0 : Cn n)}) ⊆
      ⋃ k : Fin K, γ k '' puncturedDisc (ϱ k)) :
    X.irredComponents = Set.range (fun k : Fin K => SetGerm.ofSet (γ k '' disc (ϱ k))) ∧
    Function.Injective (fun k : Fin K => (SetGerm.ofSet (γ k '' disc (ϱ k)) : SetGerm0 n)) ∧
    (X ≠ ⊥ → 1 ≤ K) := by
  obtain ⟨P, C_comp, _, repComp, β, hA, hB, hC⟩ := hCG
  obtain ⟨hA_range, hA_inj, hA_sup, _, hA_repComp, _, hA_disj⟩ := hA
  have hmap_k : ∀ k : Fin K, ∃ (j : Fin P) (s : ℝ),
      0 < s ∧
      SetGerm.ofSet (γ k '' disc (ϱ k)) = C_comp j ∧
      ((repComp j ∩ Metric.ball (0 : Cn n) s) \ {(0 : Cn n)}) ⊆ γ k '' puncturedDisc (ϱ k) := by
    intro k
    obtain ⟨j, ⟨δ', ψ, hδ'_pos, hδ'_le, hψ_diff, hψ0, hψ_nc, hψ_maps, hcomp⟩, _⟩ :=
      hC (hϱ k) (hγ_diff k) (hγ0 k) (hγ_nc k) (hγ_sub k)
    obtain ⟨hgerm_eq, s, hs_pos, _, hcov_punct⟩ :=
      germ_eq_of_comp_homeo (hA_repComp j) (hB j).2.1 (hB j).2.2 hδ'_pos hψ_diff hψ0 hψ_nc
        hψ_maps hcomp
    refine ⟨j, s, hs_pos, (hγ_stable k δ' hδ'_pos hδ'_le).trans hgerm_eq, ?_⟩
    exact hcov_punct.trans (Set.image_mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hδ'_le)))
  choose j_of s_of hs_pos hgerm_k hcov_k using hmap_k
  have hj_inj : Function.Injective j_of := by
    intro k₁ k₂ hjk
    by_contra hne
    let s_min := min (s_of k₁) (s_of k₂)
    have hs_min : 0 < s_min := lt_min (hs_pos k₁) (hs_pos k₂)
    obtain ⟨z, ⟨⟨hzR, hzs⟩, hz_ne⟩⟩ :=
      (hB (j_of k₁)).2.2.punctured_inter_ball_nonempty (hB (j_of k₁)).2.1 hs_min
    have hz₁ : z ∈ γ k₁ '' puncturedDisc (ϱ k₁) :=
      hcov_k k₁ ⟨⟨hzR, Metric.ball_subset_ball (min_le_left _ _) hzs⟩, hz_ne⟩
    have hzR₂ : z ∈ repComp (j_of k₂) := hjk ▸ hzR
    have hz₂ : z ∈ γ k₂ '' puncturedDisc (ϱ k₂) :=
      hcov_k k₂ ⟨⟨hzR₂, Metric.ball_subset_ball (min_le_right _ _) hzs⟩, hz_ne⟩
    exact Set.disjoint_left.mp (hγ_disj hne) hz₁ hz₂
  have hj_surj : Function.Surjective j_of := by
    intro j
    have hle_X : C_comp j ≤ X := by
      rw [hA_sup]
      exact Finset.le_sup (f := C_comp) (Finset.mem_univ j)
    have hle_rep : (SetGerm.ofSet (repComp j) : SetGerm0 n) ≤ SetGerm.ofSet repX' := by
      rw [hA_repComp j, hrepX']; exact hle_X
    obtain ⟨W_j, hW_j_nhds, hW_j_imp⟩ := Filter.eventually_iff_exists_mem.mp hle_rep
    obtain ⟨r_X, hr_X_pos, hr_X_sub⟩ := Metric.mem_nhds_iff.mp hW_j_nhds
    have hex_seq : ∀ m : ℕ, ∃ k : Fin K,
        ∃ z ∈ repComp j ∩ Metric.ball (0 : Cn n) (min ρ r_X / (m + 1 : ℝ)),
          z ≠ 0 ∧ z ∈ γ k '' puncturedDisc (ϱ k) := by
      intro m
      have hm_pos : 0 < min ρ r_X / (m + 1 : ℝ) :=
        div_pos (lt_min hρ hr_X_pos) (by positivity)
      obtain ⟨z, ⟨⟨hzR, hzs⟩, hz_ne⟩⟩ :=
        (hB j).2.2.punctured_inter_ball_nonempty (hB j).2.1 hm_pos
      have hm_le_1 : (1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_pos m
      have hz_lt_min : z ∈ Metric.ball (0 : Cn n) (min ρ r_X) := by
        rw [Metric.mem_ball, dist_zero_right] at hzs ⊢
        calc
          ‖z‖ < min ρ r_X / (m + 1 : ℝ) := hzs
          _ ≤ min ρ r_X / 1 := div_le_div_of_nonneg_left (le_of_lt (lt_min hρ hr_X_pos)) zero_lt_one hm_le_1
          _ = min ρ r_X := div_one _
      have hz_rX : z ∈ Metric.ball (0 : Cn n) r_X :=
        Metric.ball_subset_ball (min_le_right _ _) hz_lt_min
      have hz_ρ : z ∈ Metric.ball (0 : Cn n) ρ :=
        Metric.ball_subset_ball (min_le_left _ _) hz_lt_min
      have hz_repX' : z ∈ repX' := hW_j_imp z (hr_X_sub hz_rX) hzR
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hγ_cov ⟨⟨hz_repX', hz_ρ⟩, hz_ne⟩)
      exact ⟨k, z, ⟨hzR, hzs⟩, hz_ne, hk⟩
    choose k_seq z_seq hz_mem hz_ne hz_im using hex_seq
    by_cases hK0 : K = 0
    · subst hK0; exact Fin.elim0 (k_seq 0)
    have hex_inf : ∃ k : Fin K, ∀ M : ℕ, ∃ m ≥ M, k_seq m = k := by
      by_contra hnot
      push Not at hnot
      choose M_of hM_of using hnot
      let M_max : ℕ := Finset.univ.sup M_of
      have hlt := hM_of (k_seq M_max) M_max
        (Finset.le_sup (f := M_of) (Finset.mem_univ (k_seq M_max)))
      exact hlt rfl
    obtain ⟨k, hk_inf⟩ := hex_inf
    refine ⟨k, ?_⟩
    by_contra hjk_ne
    have hle_jof : (SetGerm.ofSet (γ k '' disc (ϱ k)) : SetGerm0 n) ≤ SetGerm.ofSet (repComp (j_of k)) := by
      rw [hgerm_k k, hA_repComp (j_of k)]
    obtain ⟨W_k, hW_k_nhds, hW_k_imp⟩ := Filter.eventually_iff_exists_mem.mp hle_jof
    obtain ⟨r_k, hr_k_pos, hr_k_sub⟩ := Metric.mem_nhds_iff.mp hW_k_nhds
    obtain ⟨M_big, hM_big⟩ : ∃ M : ℕ, min ρ r_X / (M + 1 : ℝ) < r_k := by
      obtain ⟨M, hM⟩ := exists_nat_gt (min ρ r_X / r_k)
      refine ⟨M, ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < M + 1)]
      calc
        min ρ r_X = r_k * (min ρ r_X / r_k) := by field_simp [hr_k_pos.ne']
        _ < r_k * M := mul_lt_mul_of_pos_left hM hr_k_pos
        _ ≤ r_k * (M + 1 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hr_k_pos)
    obtain ⟨m, hm_ge, hkm⟩ := hk_inf M_big
    have hm_le : min ρ r_X / (m + 1 : ℝ) ≤ min ρ r_X / (M_big + 1 : ℝ) := by
      apply div_le_div_of_nonneg_left (le_of_lt (lt_min hρ hr_X_pos)) (by positivity)
      exact_mod_cast Nat.succ_le_succ hm_ge
    have hz_rk : z_seq m ∈ Metric.ball (0 : Cn n) r_k := by
      have hz_m := (hz_mem m).2
      rw [Metric.mem_ball, dist_zero_right] at hz_m ⊢
      linarith
    have hz_in_im : z_seq m ∈ γ k '' disc (ϱ k) := by
      obtain ⟨ζ, hζ, hζz⟩ := hkm ▸ hz_im m
      exact ⟨ζ, hζ.1, hζz⟩
    have hz_jof : z_seq m ∈ repComp (j_of k) := hW_k_imp (z_seq m) (hr_k_sub hz_rk) hz_in_im
    have hz_0 : z_seq m ∈ ({(0 : Cn n)} : Set (Cn n)) :=
      (hA_disj (j_of k) j hjk_ne) ▸ ⟨hz_jof, (hz_mem m).1⟩
    exact hz_ne m hz_0
  have hcomp_inj : Function.Injective fun k : Fin K =>
      (SetGerm.ofSet (γ k '' disc (ϱ k)) : SetGerm0 n) := by
    intro k₁ k₂ h
    apply hj_inj
    apply hA_inj
    exact (hgerm_k k₁).symm.trans (h.trans (hgerm_k k₂))
  have hcomp_range : X.irredComponents =
      Set.range fun k : Fin K => SetGerm.ofSet (γ k '' disc (ϱ k)) := by
    rw [← hA_range]
    ext C
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hj_surj j
      exact ⟨k, (hgerm_k k).trans (congrArg C_comp hk)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨j_of k, (hgerm_k k).symm⟩
  refine ⟨hcomp_range, hcomp_inj, fun hXne => ?_⟩
  have hP1 : 1 ≤ P := (num_components_iff_of_curveGermData hA_range hA_sup).2.1.mpr hXne
  obtain ⟨k, _⟩ := hj_surj ⟨0, hP1⟩
  exact Nat.succ_le_of_lt (Fin.pos k)

/-- Specialization of `prop31_components_of_curveGerm` directly using `Prop31`'s coordinate
power condition `(γ k ζ) idx = ζ ^ (e k)` (`1 ≤ e k`). -/
theorem prop31_components_of_coord_pow_of_curveGerm {n K : ℕ} {X : SetGerm0 n}
    (hCG : CurveGermData X)
    {repX' : Set (Cn n)} (hrepX' : SetGerm.ofSet repX' = X)
    {ρ : ℝ} (hρ : 0 < ρ)
    {ϱ : Fin K → ℝ} {γ : Fin K → ℂ → Cn n} {idx : Fin n} {e : Fin K → ℕ}
    (hϱ : ∀ k : Fin K, 0 < ϱ k)
    (he : ∀ k : Fin K, 1 ≤ e k)
    (hγ_diff : ∀ k : Fin K, DifferentiableOn ℂ (γ k) (disc (ϱ k)))
    (hγ0 : ∀ k : Fin K, γ k 0 = 0)
    (hγ_nc : ∀ k : Fin K, ¬ (γ k =ᶠ[𝓝 (0 : ℂ)] 0))
    (hγ_coord : ∀ k : Fin K, ∀ ζ ∈ disc (ϱ k), γ k ζ idx = ζ ^ (e k))
    (hγ_sub : ∀ k : Fin K, SetGerm.ofSet (γ k '' disc (ϱ k)) ≤ X)
    (hγ_disj : Pairwise fun k₁ k₂ : Fin K =>
      Disjoint (γ k₁ '' puncturedDisc (ϱ k₁)) (γ k₂ '' puncturedDisc (ϱ k₂)))
    (hγ_cov : repX' ∩ Metric.ball (0 : Cn n) ρ ⊆
      {(0 : Cn n)} ∪ ⋃ k : Fin K, γ k '' puncturedDisc (ϱ k)) :
    X.irredComponents = Set.range (fun k : Fin K => SetGerm.ofSet (γ k '' disc (ϱ k))) ∧
    Function.Injective (fun k : Fin K => (SetGerm.ofSet (γ k '' disc (ϱ k)) : SetGerm0 n)) ∧
    (X ≠ ⊥ → 1 ≤ K) :=
  prop31_components_of_curveGerm hCG hrepX' hρ hϱ hγ_diff hγ0 hγ_nc hγ_sub
    (fun k _ hδ' hδ'_le => ofSet_image_disc_eq_of_coord_pow (he k) hδ' hδ'_le (hγ_coord k))
    hγ_disj (fun _ ⟨hz1, hz2⟩ => (hγ_cov hz1).resolve_left hz2)

end Adapters

/-! ### 5. Unconditional `0 sorry` instances: `⊥`, single `1`-line, finite union of `1`-lines -/

section UnconditionalInstances

/-- Complete `CurveGermData` for the empty germ `⊥` (`P = 0`), proved with `0 sorry`. -/
theorem curveGermData_bot (n : ℕ) : CurveGermData (⊥ : SetGerm0 n) := by
  refine ⟨0, Fin.elim0, ∅, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
  · refine ⟨?_, fun i => Fin.elim0 i, by simp, rfl, fun j => Fin.elim0 j,
      by simp, fun i => Fin.elim0 i⟩
    ext C
    simp [SetGerm.irredComponents_bot]
  · intro j; exact Fin.elim0 j
  · intro γ δ hδ _ hγ0 _ hγ_sub
    exfalso
    have hle : (SetGerm.ofSet (γ '' disc δ) : SetGerm0 n) = ⊥ := le_bot_iff.mp hγ_sub
    have hmem : (SetGerm.ofSet (γ '' disc δ) : SetGerm0 n).MemBase := by
      rw [SetGerm.memBase_ofSet]
      exact ⟨0, zero_mem_disc.mpr hδ, hγ0⟩
    rw [hle] at hmem
    exact hmem

/-- A unit vector `v ∈ ℂⁿ` (`‖v‖ = 1`) yields a holomorphic normalization `β(ζ) = ζ • v` of the
complex line `ℂ ∙ v`. -/
theorem isHomeoNhdOfZero_unit_ray {n : ℕ} {v : Cn n} (hv : ‖v‖ = 1) :
    IsHomeoNhdOfZero (Submodule.span ℂ {v} : Set (Cn n)) (fun ζ : ℂ => ζ • v) := by
  let β : ℂ → Cn n := fun ζ => ζ • v
  have hinj : Set.InjOn β (disc 1) := by
    intro ζ₁ _ ζ₂ _ h
    have hsub : (ζ₁ - ζ₂) • v = 0 := by simp [β, sub_smul, h]
    rcases smul_eq_zero.mp hsub with h0 | hv0
    · exact sub_eq_zero.mp h0
    · exfalso; rw [hv0, norm_zero] at hv; norm_num at hv
  have hcont : ContinuousOn β (disc 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hinner_v : inner ℂ v v = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    norm_num
  have hinv_eq : Set.EqOn (Function.invFunOn β (disc 1)) (fun z : Cn n => inner ℂ v z)
      (β '' disc 1) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hleft : Function.invFunOn β (disc 1) (β ζ) = ζ := hinj.bijOn_image.invOn_invFunOn.1 hζ
    dsimp only
    rw [hleft]
    change ζ = inner ℂ v (ζ • v)
    rw [inner_smul_right, hinner_v, mul_one]
  have hinv_cont : ContinuousOn (Function.invFunOn β (disc 1)) (β '' disc 1) :=
    ((continuous_const.inner continuous_id).continuousOn).congr hinv_eq
  have himg_sub : β '' disc 1 ⊆ (Submodule.span ℂ {v} : Set (Cn n)) := by
    rintro _ ⟨ζ, _, rfl⟩
    exact Submodule.smul_mem _ ζ (Submodule.subset_span (Set.mem_singleton v))
  refine ⟨hinj, hcont, hinv_cont, himg_sub, Metric.ball (0 : Cn n) 1, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one, ?_⟩
  rintro z ⟨hz_span, hz_ball⟩
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hz_span
  obtain ⟨ζ, rfl⟩ := hz_span
  refine ⟨ζ, ?_, rfl⟩
  rw [disc, Metric.mem_ball, dist_zero_right]
  have hnorm : ‖ζ • v‖ = ‖ζ‖ := by rw [norm_smul, hv, mul_one]
  simpa [Metric.mem_ball, dist_zero_right, hnorm] using hz_ball

/-- Complete `CurveGermData` for a finite union of distinct `1`-dimensional complex subspaces
`L : Fin P → Gr 1 n`, proved with `0 sorry`. -/
theorem curveGermData_gr_lines {n P : ℕ} (L : Fin P → Gr 1 n) (hL_inj : Function.Injective L) :
    CurveGermData (SetGerm.ofSet (⋃ j : Fin P, (L j : Set (Cn n)))) := by
  classical
  let C_comp : Fin P → SetGerm0 n := fun j => SetGerm.ofSet (L j : Set (Cn n))
  let repComp : Fin P → Set (Cn n) := fun j => (L j : Set (Cn n))
  let repX : Set (Cn n) := ⋃ j : Fin P, repComp j
  have hex_unit : ∀ j : Fin P, ∃ v : Cn n, v ∈ (L j).subspace ∧ ‖v‖ = 1 := by
    intro j
    have hne_bot : (L j).subspace ≠ ⊥ := by
      intro h0
      have hfin := (L j).finrank_eq
      rw [h0, finrank_bot] at hfin
      omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hnw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    refine ⟨(‖w‖⁻¹ : ℂ) • w, (L j).subspace.smul_mem _ hw_mem, ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ hnw_ne]
  choose v_of hv_mem hv_norm using hex_unit
  have hspan_eq : ∀ j : Fin P, (L j).subspace = Submodule.span ℂ {v_of j} := by
    intro j
    have hv_ne : v_of j ≠ 0 := by
      intro h0
      have := hv_norm j
      rw [h0, norm_zero] at this
      norm_num at this
    have hle : Submodule.span ℂ {v_of j} ≤ (L j).subspace :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv_mem j))
    have hfin : Module.finrank ℂ (Submodule.span ℂ {v_of j}) = Module.finrank ℂ (L j).subspace := by
      rw [finrank_span_singleton hv_ne, (L j).finrank_eq]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  let β : Fin P → ℂ → Cn n := fun j ζ => ζ • v_of j
  have hdisj : ∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)} := by
    intro i j hij
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, repComp]
    constructor
    · rintro ⟨hzi, hzj⟩
      by_contra hz0
      have hspan_le_i : Submodule.span ℂ {z} ≤ (L i).subspace :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzi)
      have hspan_le_j : Submodule.span ℂ {z} ≤ (L j).subspace :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzj)
      have hfi : Module.finrank ℂ (Submodule.span ℂ {z}) = Module.finrank ℂ (L i).subspace := by
        rw [finrank_span_singleton hz0, (L i).finrank_eq]
      have hfj : Module.finrank ℂ (Submodule.span ℂ {z}) = Module.finrank ℂ (L j).subspace := by
        rw [finrank_span_singleton hz0, (L j).finrank_eq]
      have hsub_eq : (L i).subspace = (L j).subspace :=
        (Submodule.eq_of_le_of_finrank_eq hspan_le_i hfi).symm.trans
          (Submodule.eq_of_le_of_finrank_eq hspan_le_j hfj)
      exact hij (hL_inj (Gr.ext hsub_eq))
    · rintro rfl
      exact ⟨(L i).zero_mem, (L j).zero_mem⟩
  have hX_sup : SetGerm.ofSet repX = Finset.univ.sup C_comp := (ofSet_iUnion_fin repComp).symm
  let S_comp : Finset (SetGerm0 n) := Finset.univ.image C_comp
  have hS_sup : SetGerm.ofSet repX = S_comp.sup id := by
    rw [hX_sup]
    change Finset.univ.sup C_comp = (Finset.image C_comp Finset.univ).sup id
    rw [Finset.sup_image]
    rfl
  have hC_inj : Function.Injective C_comp := by
    intro i j heq
    by_contra hij
    have hle : C_comp i ≤ C_comp j := le_of_eq heq
    have hinf : C_comp i ⊓ C_comp j = C_comp i := inf_eq_left.mpr hle
    have hbot_eq : C_comp i = SetGerm.ofSet {(0 : Cn n)} := by
      rw [← hinf]
      change SetGerm.ofSet (repComp i) ⊓ SetGerm.ofSet (repComp j) = _
      rw [← SetGerm.ofSet_inter, hdisj i j hij]
    have hm : (v_of i) ∈ (L i).subspace := hv_mem i
    have hev : (repComp i) =ᶠ[𝓝 (0 : Cn n)] {(0 : Cn n)} := SetGerm.ofSet_eq_iff.mp hbot_eq
    have hev_mem : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ repComp i ↔ z = 0 := hev.mono fun z hz => Eq.to_iff hz
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev_mem
    let z₀ : Cn n := ((r / 2 : ℝ) : ℂ) • v_of i
    have hz₀_norm : ‖z₀‖ = r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (half_pos hr_pos)),
        hv_norm i, mul_one]
    have hz₀_ball : z₀ ∈ Metric.ball (0 : Cn n) r := by
      rw [Metric.mem_ball, dist_zero_right, hz₀_norm]; linarith
    have hz₀_mem : z₀ ∈ repComp i := (L i).subspace.smul_mem _ hm
    have hz₀_eq0 : z₀ = 0 := (hr_sub hz₀_ball).mp hz₀_mem
    rw [hz₀_eq0, norm_zero] at hz₀_norm
    linarith
  have hirred_eq : (SetGerm.ofSet repX : SetGerm0 n).irredComponents = (S_comp : Set (SetGerm0 n)) := by
    refine irredComponents_eq_of_irredundant_sup S_comp ?_ hS_sup ?_
    · rintro W hW
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show W ∈ Finset.image C_comp Finset.univ from hW)
      exact SetGerm.isIrreducibleAnalyticGerm_submodule (L j).subspace
    · rintro W₁ hW₁ W₂ hW₂ hle
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show W₁ ∈ Finset.image C_comp Finset.univ from hW₁)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show W₂ ∈ Finset.image C_comp Finset.univ from hW₂)
      by_cases hij : i = j
      · subst hij; rfl
      · exfalso
        have hinf : C_comp i ⊓ C_comp j = C_comp i := inf_eq_left.mpr hle
        have hbot_eq : C_comp i = SetGerm.ofSet {(0 : Cn n)} := by
          rw [← hinf]
          change SetGerm.ofSet (repComp i) ⊓ SetGerm.ofSet (repComp j) = _
          rw [← SetGerm.ofSet_inter, hdisj i j hij]
        have hev_mem : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ repComp i ↔ z = 0 :=
          (SetGerm.ofSet_eq_iff.mp hbot_eq).mono fun z hz => Eq.to_iff hz
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev_mem
        let z₀ : Cn n := ((r / 2 : ℝ) : ℂ) • v_of i
        have hz₀_norm : ‖z₀‖ = r / 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (half_pos hr_pos)),
            hv_norm i, mul_one]
        have hz₀_ball : z₀ ∈ Metric.ball (0 : Cn n) r := by
          rw [Metric.mem_ball, dist_zero_right, hz₀_norm]; linarith
        have hz₀_eq0 : z₀ = 0 := (hr_sub hz₀_ball).mp ((L i).subspace.smul_mem _ (hv_mem i))
        rw [hz₀_eq0, norm_zero] at hz₀_norm
        linarith
  have hrange : Set.range C_comp = (SetGerm.ofSet repX : SetGerm0 n).irredComponents := by
    rw [hirred_eq]
    ext C
    change (∃ y, C_comp y = C) ↔ C ∈ Finset.image C_comp Finset.univ
    simp
  have hB : ∀ j : Fin P,
      DifferentiableOn ℂ (β j) (disc 1) ∧ β j 0 = 0 ∧ IsHomeoNhdOfZero (repComp j) (β j) := by
    intro j
    refine ⟨((differentiable_id : Differentiable ℂ (fun ζ : ℂ => ζ)).smul
      (differentiable_const (v_of j))).differentiableOn, by simp [β], ?_⟩
    have heq : repComp j = (Submodule.span ℂ {v_of j} : Set (Cn n)) := by
      change ((L j).subspace : Set (Cn n)) = _
      rw [hspan_eq j]
    rw [heq]
    exact isHomeoNhdOfZero_unit_ray (hv_norm j)
  refine ⟨P, C_comp, repX, repComp, β, ⟨hrange, hC_inj, hX_sup, rfl, fun _ => rfl, rfl, hdisj⟩,
    hB, ?_⟩
  intro γ δ hδ hγ_diff hγ0 hγ_nc hγ_sub
  exact curveGerm_partC_of_ab hX_sup (fun _ => rfl) hdisj hB hδ hγ_diff hγ0 hγ_nc hγ_sub

/-- Complete `CurveGermData` for a single `1`-dimensional complex line `L : Gr 1 n`, `0 sorry`. -/
theorem curveGermData_gr_line {n : ℕ} (L : Gr 1 n) :
    CurveGermData (SetGerm.ofSet (L : Set (Cn n))) := by
  have hL : (SetGerm.ofSet (⋃ _ : Fin 1, (L : Set (Cn n))) : SetGerm0 n) =
      SetGerm.ofSet (L : Set (Cn n)) := by
    congr 1; ext z; simp
  rw [← hL]
  exact curveGermData_gr_lines (fun _ : Fin 1 => L) (fun i j _ => Subsingleton.elim i j)

end UnconditionalInstances

end Catlin.Standard.AnalyticGeometry.CurveGerm
