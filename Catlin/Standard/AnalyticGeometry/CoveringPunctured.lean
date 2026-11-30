import Mathlib
import Catlin.C87.W6a.Setting

/-!
# Catlin.Standard.AnalyticGeometry.CoveringPunctured

Topological and complex-analytic covering-space engine for finite coverings of `D × Δ*_δ`
(`found:covering-punctured`):

* Local homeomorphisms over a locally path-connected space induce `LocallyPathConnectedSpace`,
  making connected components clopen; restricting a covering map to a clopen subset yields a
  covering map.
* Over a connected base space, fibers of a covering map are mutually equivalent (hence constant
  finite cardinality).
* Every finite-sheeted covering space over a connected locally path-connected space decomposes
  into finitely many pairwise disjoint connected open covering subspaces whose sheet counts sum
  to `μ`.
* Universal cover `D × {w : ℂ | w.re < Real.log δ} → D × Δ*_δ` via `(t, w) ↦ (t, exp w)`,
  unique continuous map lifting from the simply connected universal cover, `2πiℤ`-periodicity,
  and classification of connected `e`-sheeted coverings of `D × Δ*_δ` via
  `(t, ζ) ↦ (t, ζ ^ e)`.
* Local disjoint continuous section constructor `isCoveringMap_of_local_sections` for
  `c87:aux:W6-sheets` (`CoverData.local_graphs`).
-/

set_option autoImplicit false

open scoped Topology
open Catlin Catlin.C87.W6

namespace Catlin.Standard.AnalyticGeometry.CoveringPunctured

/-! ### 1. Local path-connectedness, clopen components, and constant fiber cardinality -/

/-- A space admitting a local homeomorphism to a locally path-connected space is itself locally
path-connected. -/
theorem locallyPathConnectedSpace_of_isLocalHomeomorph {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {f : E → X} (hf : IsLocalHomeomorph f) : LocallyPathConnectedSpace E := by
  refine ⟨fun e => ?_⟩
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨s₀, hs₀_sub, hs₀o, hes₀⟩ := mem_nhds_iff.mp hs
  obtain ⟨U, hUe, hUemb⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hf e
  have heU : e ∈ U := mem_of_mem_nhds hUe
  let W : Set E := interior U ∩ s₀
  have hWo : IsOpen W := isOpen_interior.inter hs₀o
  have heW : e ∈ W := ⟨mem_interior_iff_mem_nhds.mpr hUe, hes₀⟩
  let Wsub : Set U := Subtype.val ⁻¹' W
  have hWsub_open : IsOpen Wsub := hWo.preimage continuous_subtype_val
  let V₀ : Set X := U.domRestrict f '' Wsub
  have hV₀_open : IsOpen V₀ := hUemb.isOpenMap Wsub hWsub_open
  have hfe_V₀ : f e ∈ V₀ := ⟨⟨e, heU⟩, heW, rfl⟩
  obtain ⟨V, ⟨hVo, hfeV, hVpc⟩, hVV₀⟩ :=
    (isOpen_isPathConnected_basis (f e)).mem_iff.mp (hV₀_open.mem_nhds hfe_V₀)
  let s' : Set E := W ∩ f ⁻¹' V
  refine ⟨s', ?_, ?_, Set.inter_subset_left.trans (Set.inter_subset_right.trans hs₀_sub)⟩
  · have hcont : ContinuousAt f e := hf.continuous.continuousAt
    exact Filter.inter_mem (hWo.mem_nhds heW) (hcont.preimage_mem_nhds (hVo.mem_nhds hfeV))
  · refine ⟨e, ⟨heW, hfeV⟩, fun e' ⟨he'W, he'V⟩ => ?_⟩
    obtain ⟨γ, hγV⟩ := hVpc.joinedIn (f e) hfeV (f e') he'V
    let eRange : U ≃ₜ Set.range (U.domRestrict f) :=
      { toFun := fun u => ⟨U.domRestrict f u, ⟨u, rfl⟩⟩
        invFun := fun y => Classical.choose y.2
        left_inv := fun u =>
          hUemb.injective (Classical.choose_spec (⟨u, rfl⟩ : ∃ x, U.domRestrict f x = U.domRestrict f u))
        right_inv := fun y => Subtype.ext (Classical.choose_spec y.2)
        continuous_toFun := hUemb.continuous.subtype_mk _
        continuous_invFun := hUemb.isInducing.continuous_iff.mpr <| by
          have hfun : (U.domRestrict f ∘ fun y : Set.range (U.domRestrict f) => Classical.choose y.2) =
              Subtype.val := by
            funext y
            exact Classical.choose_spec y.2
          rw [hfun]
          exact continuous_subtype_val }
    have hγ_range : ∀ t : unitInterval, γ t ∈ Set.range (U.domRestrict f) := by
      intro t
      obtain ⟨u, _, hu⟩ := hVV₀ (hγV t)
      exact ⟨u, hu⟩
    let γU : unitInterval → U := fun t => eRange.symm ⟨γ t, hγ_range t⟩
    have hγU_cont : Continuous γU := by
      refine eRange.symm.continuous.comp ?_
      exact Continuous.subtype_mk γ.continuous hγ_range
    have hγU_val : ∀ t, U.domRestrict f (γU t) = γ t := fun t =>
      congrArg Subtype.val (eRange.apply_symm_apply ⟨γ t, hγ_range t⟩)
    have hγU_0 : (γU 0).1 = e := by
      have h0 : U.domRestrict f (γU 0) = U.domRestrict f ⟨e, heU⟩ := by
        simpa [U.domRestrict_apply] using (hγU_val 0).trans γ.source
      exact congrArg Subtype.val (hUemb.injective h0)
    have hγU_1 : (γU 1).1 = e' := by
      have he'U : e' ∈ U := interior_subset he'W.1
      have h1 : U.domRestrict f (γU 1) = U.domRestrict f ⟨e', he'U⟩ := by
        simpa [U.domRestrict_apply] using (hγU_val 1).trans γ.target
      exact congrArg Subtype.val (hUemb.injective h1)
    let Γ : Path e e' :=
      { toFun := fun t => (γU t).1
        continuous_toFun := continuous_subtype_val.comp hγU_cont
        source' := hγU_0
        target' := hγU_1 }
    refine ⟨Γ, fun t => ?_⟩
    obtain ⟨u, huW, hu_eq⟩ := hVV₀ (hγV t)
    have hu_eq' : U.domRestrict f (γU t) = U.domRestrict f u := (hγU_val t).trans hu_eq.symm
    have hmemW : (γU t).1 ∈ W := by
      have h1 : γU t = u := hUemb.injective hu_eq'
      change (γU t).1 ∈ W
      rw [h1]
      exact huW
    have hmemV : f (γU t).1 ∈ V := by
      have hfeq : f (γU t).1 = γ t := by
        simpa [U.domRestrict_apply] using hγU_val t
      rw [hfeq]
      exact hγV t
    exact ⟨hmemW, hmemV⟩

/-- Connected components of the total space of a covering map over a locally path-connected
base space are clopen. -/
theorem isClopen_connectedComponent_of_isCoveringMap {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {pE : E → X} (cov : IsCoveringMap pE) (e : E) :
    IsClopen (connectedComponent e) := by
  have : LocallyPathConnectedSpace E :=
    locallyPathConnectedSpace_of_isLocalHomeomorph cov.isLocalHomeomorph
  refine ⟨isClosed_connectedComponent, ?_⟩
  rw [← pathComponent_eq_connectedComponent]
  exact IsOpen.pathComponent e

/-- Fibers over points inside an evenly covered neighborhood are equivalent to the model fiber. -/
noncomputable def fiberEquivOfEvenlyCovered {E X I : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace I]
    {pE : E → X} {U : Set X} (H : pE ⁻¹' U ≃ₜ U × I) (hH : ∀ e, (H e).1.1 = pE e.1)
    {y : X} (hyU : y ∈ U) :
    (pE ⁻¹' {y}) ≃ I where
  toFun e := (H ⟨e.1, by
    change pE e.1 ∈ U
    have hpe : pE e.1 = y := e.2
    rw [hpe]; exact hyU⟩).2
  invFun i := ⟨(H.symm (⟨y, hyU⟩, i)).1, by
    have := hH (H.symm (⟨y, hyU⟩, i))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm⟩
  left_inv e := by
    apply Subtype.ext
    have heU : e.1 ∈ pE ⁻¹' U := by
      change pE e.1 ∈ U
      have hpe : pE e.1 = y := e.2
      rw [hpe]; exact hyU
    have h1 : (⟨y, hyU⟩ : U) = (H ⟨e.1, heU⟩).1 := by
      apply Subtype.ext
      exact (e.2.symm.trans (hH ⟨e.1, heU⟩).symm)
    have h2 : H.symm (⟨y, hyU⟩, (H ⟨e.1, heU⟩).2) = ⟨e.1, heU⟩ := by
      rw [h1]
      exact H.symm_apply_apply ⟨e.1, heU⟩
    exact congrArg (fun z : pE ⁻¹' U => z.1) h2
  right_inv i := by
    have h1 : pE (H.symm (⟨y, hyU⟩, i)).1 = y := by
      have := hH (H.symm (⟨y, hyU⟩, i))
      simp only [Homeomorph.apply_symm_apply] at this
      exact this.symm
    have h2 : (⟨(H.symm (⟨y, hyU⟩, i)).1, by
        change pE (H.symm (⟨y, hyU⟩, i)).1 ∈ U
        rw [h1]; exact hyU⟩ : pE ⁻¹' U) =
        H.symm (⟨y, hyU⟩, i) := Subtype.ext rfl
    change (H ⟨(H.symm (⟨y, hyU⟩, i)).1, _⟩).2 = i
    rw [h2, H.apply_symm_apply]

/-- Over a connected base space, all fibers of a covering map are mutually equivalent. -/
theorem fiber_equiv_of_isCoveringMap {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [ConnectedSpace X]
    {pE : E → X} (cov : IsCoveringMap pE) (x y : X) :
    Nonempty ((pE ⁻¹' {x}) ≃ (pE ⁻¹' {y})) := by
  let S : Set X := {z : X | Nonempty ((pE ⁻¹' {z}) ≃ (pE ⁻¹' {y}))}
  have hS_clopen : IsClopen S := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      obtain ⟨_, U, hzU, hUo, _, H, hH⟩ := cov z
      refine Filter.mem_of_superset (hUo.mem_nhds hzU) fun w hwU hw => hz ?_
      obtain ⟨eqv_wy⟩ := hw
      have ez := fiberEquivOfEvenlyCovered H hH hzU
      have ew := fiberEquivOfEvenlyCovered H hH hwU
      exact ⟨(ez.trans ew.symm).trans eqv_wy⟩
    · rw [isOpen_iff_mem_nhds]
      intro z hz
      obtain ⟨_, U, hzU, hUo, _, H, hH⟩ := cov z
      refine Filter.mem_of_superset (hUo.mem_nhds hzU) fun w hwU => ?_
      obtain ⟨eqv_zy⟩ := hz
      have ez := fiberEquivOfEvenlyCovered H hH hzU
      have ew := fiberEquivOfEvenlyCovered H hH hwU
      exact ⟨(ew.trans ez.symm).trans eqv_zy⟩
  have hSuniv : S = Set.univ := hS_clopen.eq_univ ⟨y, ⟨Equiv.refl _⟩⟩
  have hxS : x ∈ S := by rw [hSuniv]; trivial
  exact hxS

/-- Over a connected base space, all fibers of a covering map have the same finiteness and
`Nat.card`. -/
theorem natCard_fiber_eq_of_isCoveringMap {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [ConnectedSpace X]
    {pE : E → X} (cov : IsCoveringMap pE) (x y : X) :
    ((pE ⁻¹' {x}).Finite ↔ (pE ⁻¹' {y}).Finite) ∧
      Nat.card (pE ⁻¹' {x}) = Nat.card (pE ⁻¹' {y}) := by
  obtain ⟨e⟩ := fiber_equiv_of_isCoveringMap cov x y
  refine ⟨?_, Nat.card_congr e⟩
  constructor
  · intro hx
    exact @Set.toFinite _ (pE ⁻¹' {y}) ((Equiv.finite_iff e).mp hx.to_subtype)
  · intro hy
    exact @Set.toFinite _ (pE ⁻¹' {x}) ((Equiv.finite_iff e).mpr hy.to_subtype)

/-- Restricting a covering map over a locally path-connected base space to a clopen subset `C`
of the total space yields a covering map `C → X`. -/
theorem isCoveringMap_restrict_isClopen {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {pE : E → X} (cov : IsCoveringMap pE) {C : Set E} (hC : IsClopen C) :
    IsCoveringMap (fun y : C => pE y.1) := by
  intro x
  obtain ⟨_, U, hxU, hUo, hpUo, H, hH⟩ := cov x
  obtain ⟨U', ⟨hU'o, hxU', hU'pc⟩, hU'U⟩ :=
    (isOpen_isPathConnected_basis x).mem_iff.mp (hUo.mem_nhds hxU)
  let I_C : Type _ := {i : pE ⁻¹' {x} // (H.symm (⟨x, hxU⟩, i)).1 ∈ C}
  have hI_C_disc : DiscreteTopology I_C := inferInstance
  have hconst_mem : ∀ (i : pE ⁻¹' {x}) (u : U'),
      (H.symm (⟨u.1, hU'U u.2⟩, i)).1 ∈ C ↔ (H.symm (⟨x, hxU⟩, i)).1 ∈ C := by
    intro i u
    let φ : U' → E := fun v => (H.symm (⟨v.1, hU'U v.2⟩, i)).1
    have hφ_cont : Continuous φ := by
      refine continuous_subtype_val.comp (H.symm.continuous.comp ?_)
      exact Continuous.prodMk (Continuous.subtype_mk continuous_subtype_val _) continuous_const
    have hφ_clopen : IsClopen (φ ⁻¹' C) := hC.preimage hφ_cont
    have : ConnectedSpace U' := isConnected_iff_connectedSpace.mp hU'pc.isConnected
    rcases isClopen_iff.mp hφ_clopen with h0 | h1
    · have hu0 : u ∉ φ ⁻¹' C := by rw [h0]; exact Set.notMem_empty u
      have hx0 : (⟨x, hxU'⟩ : U') ∉ φ ⁻¹' C := by rw [h0]; exact Set.notMem_empty _
      simp only [Set.mem_preimage, φ] at hu0 hx0
      exact iff_of_false hu0 hx0
    · have hu1 : u ∈ φ ⁻¹' C := by rw [h1]; trivial
      have hx1 : (⟨x, hxU'⟩ : U') ∈ φ ⁻¹' C := by rw [h1]; trivial
      simp only [Set.mem_preimage, φ] at hu1 hx1
      exact iff_of_true hu1 hx1
  let pC : C → X := fun y => pE y.1
  have hpC_cont : Continuous pC := cov.continuous.comp continuous_subtype_val
  have hpC_U' : IsOpen (pC ⁻¹' U') := hU'o.preimage hpC_cont
  have H_to_mem : ∀ (y : pC ⁻¹' U'),
      (H.symm (⟨x, hxU⟩, (H ⟨y.1.1, hU'U y.2⟩).2)).1 ∈ C := by
    intro y
    let e₀ : pE ⁻¹' U := ⟨y.1.1, hU'U y.2⟩
    have hyU' : pE y.1.1 ∈ U' := y.2
    have h1 : (⟨pE y.1.1, hU'U hyU'⟩ : U) = (H e₀).1 := by
      apply Subtype.ext
      exact (hH e₀).symm
    have h2 : H.symm (⟨pE y.1.1, hU'U hyU'⟩, (H e₀).2) = e₀ := by
      rw [h1]
      exact H.symm_apply_apply e₀
    rw [← hconst_mem (H e₀).2 ⟨pE y.1.1, hyU'⟩]
    change (H.symm (⟨pE y.1.1, hU'U hyU'⟩, (H e₀).2)).1 ∈ C
    rw [h2]
    exact y.1.2
  have H_inv_mem_C : ∀ (u : U') (i : I_C),
      (H.symm (⟨u.1, hU'U u.2⟩, i.1)).1 ∈ C := fun u i =>
    (hconst_mem i.1 u).mpr i.2
  have H_inv_mem_U' : ∀ (u : U') (i : I_C),
      pE (H.symm (⟨u.1, hU'U u.2⟩, i.1)).1 ∈ U' := by
    intro u i
    have h1 := hH (H.symm (⟨u.1, hU'U u.2⟩, i.1))
    simp only [Homeomorph.apply_symm_apply] at h1
    rw [← h1]
    exact u.2
  let HC : (pC ⁻¹' U') ≃ₜ U' × I_C :=
    { toFun := fun y => (⟨pE y.1.1, y.2⟩, ⟨(H ⟨y.1.1, hU'U y.2⟩).2, H_to_mem y⟩)
      invFun := fun ui => ⟨⟨(H.symm (⟨ui.1.1, hU'U ui.1.2⟩, ui.2.1)).1, H_inv_mem_C ui.1 ui.2⟩,
        H_inv_mem_U' ui.1 ui.2⟩
      left_inv := fun y => by
        apply Subtype.ext
        apply Subtype.ext
        let e₀ : pE ⁻¹' U := ⟨y.1.1, hU'U y.2⟩
        have h1 : (⟨pE y.1.1, hU'U y.2⟩ : U) = (H e₀).1 := Subtype.ext (hH e₀).symm
        change (H.symm (⟨pE y.1.1, hU'U y.2⟩, (H e₀).2)).1 = y.1.1
        rw [h1, H.symm_apply_apply]
      right_inv := fun ui => by
        have h1 : pE (H.symm (⟨ui.1.1, hU'U ui.1.2⟩, ui.2.1)).1 = ui.1.1 := by
          have := hH (H.symm (⟨ui.1.1, hU'U ui.1.2⟩, ui.2.1))
          simp only [Homeomorph.apply_symm_apply] at this
          exact this.symm
        apply Prod.ext
        · exact Subtype.ext h1
        · apply Subtype.ext
          have h2 : (⟨(H.symm (⟨ui.1.1, hU'U ui.1.2⟩, ui.2.1)).1,
              hU'U (H_inv_mem_U' ui.1 ui.2)⟩ : pE ⁻¹' U) =
              H.symm (⟨ui.1.1, hU'U ui.1.2⟩, ui.2.1) := Subtype.ext rfl
          change (H ⟨(H.symm (⟨ui.1.1, hU'U ui.1.2⟩, ui.2.1)).1,
            hU'U (H_inv_mem_U' ui.1 ui.2)⟩).2 = ui.2.1
          rw [h2, H.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact Continuous.subtype_mk (hpC_cont.comp continuous_subtype_val) _
        · refine Continuous.subtype_mk (continuous_snd.comp (H.continuous.comp ?_)) _
          exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine continuous_subtype_val.comp (H.symm.continuous.comp ?_)
        exact Continuous.prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _)
          (continuous_subtype_val.comp continuous_snd) }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨hI_C_disc, U', hxU', hU'o, hpC_U', HC, fun _ => rfl⟩

/-- Decomposition of a finite-sheeted covering space over a connected locally path-connected
base space into finitely many connected open covering components whose sheet counts sum to `μ`. -/
theorem covering_decomposition_of_connected_locallyPathConnected
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {E : Type*} [TopologicalSpace E] {pE : E → X} (μ : ℕ)
    (cov : IsCoveringMap pE)
    (hμ : ∀ x : X, (pE ⁻¹' {x}).Finite ∧ Nat.card (pE ⁻¹' {x}) = μ) :
    ∃ (K : ℕ) (U : Fin K → Set E) (e : Fin K → ℕ),
      Pairwise (fun k₁ k₂ => Disjoint (U k₁) (U k₂)) ∧
      (⋃ k : Fin K, U k) = Set.univ ∧
      (∀ k : Fin K, IsOpen (U k) ∧ IsConnected (U k)) ∧
      (∀ k : Fin K, 1 ≤ e k ∧
        IsCoveringMap (fun y : U k => pE y.1) ∧
        ∀ x : X, ((fun y : U k => pE y.1) ⁻¹' {x}).Finite ∧
          Nat.card ((fun y : U k => pE y.1) ⁻¹' {x}) = e k) ∧
      (∑ k : Fin K, e k) = μ := by
  let x₀ : X := Classical.arbitrary X
  have hx₀_fin : (pE ⁻¹' {x₀}).Finite := (hμ x₀).1
  have hx₀_card : Nat.card (pE ⁻¹' {x₀}) = μ := (hμ x₀).2
  have hcomp_clopen : ∀ c : ConnectedComponents E,
      IsClopen (ConnectedComponents.mk ⁻¹' ({c} : Set (ConnectedComponents E))) := by
    intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    have heq : ConnectedComponents.mk ⁻¹' ({ConnectedComponents.mk y} : Set (ConnectedComponents E)) =
        connectedComponent y := by
      ext z
      change ConnectedComponents.mk z = ConnectedComponents.mk y ↔ z ∈ connectedComponent y
      rw [ConnectedComponents.coe_eq_coe']
    rw [heq]
    exact isClopen_connectedComponent_of_isCoveringMap cov y
  have hcomp_cov : ∀ c : ConnectedComponents E,
      IsCoveringMap (fun y : (ConnectedComponents.mk ⁻¹' ({c} : Set (ConnectedComponents E))) => pE y.1) :=
    fun c => isCoveringMap_restrict_isClopen cov (hcomp_clopen c)
  have hcomp_fiber_ne : ∀ c : ConnectedComponents E,
      ∃ y ∈ ConnectedComponents.mk ⁻¹' ({c} : Set (ConnectedComponents E)), pE y = x₀ := by
    intro c
    obtain ⟨y₀, hy₀⟩ := ConnectedComponents.surjective_coe c
    let C := ConnectedComponents.mk ⁻¹' ({c} : Set (ConnectedComponents E))
    have hy₀C : y₀ ∈ C := by simp [C, hy₀]
    have hcovC := hcomp_cov c
    let pC : C → X := fun y => pE y.1
    have hfin_py₀ : (pC ⁻¹' {pE y₀}).Finite := by
      have hinj : Function.Injective (fun y : (pC ⁻¹' {pE y₀}) =>
          (⟨y.1.1, y.2⟩ : pE ⁻¹' {pE y₀})) := by
        intro a b hab
        exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1) hab))
      have : Finite (pE ⁻¹' {pE y₀}) := (hμ (pE y₀)).1.to_subtype
      exact @Set.toFinite _ (pC ⁻¹' {pE y₀}) (Finite.of_injective _ hinj)
    obtain ⟨eqv⟩ := fiber_equiv_of_isCoveringMap hcovC (pE y₀) x₀
    let y₀_in_fib : pC ⁻¹' {pE y₀} := ⟨⟨y₀, hy₀C⟩, rfl⟩
    let z := eqv y₀_in_fib
    exact ⟨z.1.1, z.1.2, z.2⟩
  have hsurj_comp : Function.Surjective
      (fun y : pE ⁻¹' {x₀} => ConnectedComponents.mk y.1) := by
    intro c
    obtain ⟨y, hyc, hyx₀⟩ := hcomp_fiber_ne c
    exact ⟨⟨y, hyx₀⟩, hyc⟩
  have : Finite (pE ⁻¹' {x₀}) := hx₀_fin.to_subtype
  have : Finite (ConnectedComponents E) := Finite.of_surjective _ hsurj_comp
  let _ : Fintype (ConnectedComponents E) := Fintype.ofFinite (ConnectedComponents E)
  let K : ℕ := Fintype.card (ConnectedComponents E)
  let eqv : Fin K ≃ ConnectedComponents E := (Fintype.equivFin (ConnectedComponents E)).symm
  let U : Fin K → Set E := fun k => ConnectedComponents.mk ⁻¹' {eqv k}
  let e : Fin K → ℕ := fun k => Nat.card ((fun y : U k => pE y.1) ⁻¹' {x₀})
  refine ⟨K, U, e, ?_, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ hk
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hk
    exact eqv.injective ((hy₁ : ConnectedComponents.mk y = eqv k₁).symm.trans hy₂)
  · rw [Set.iUnion_eq_univ_iff]
    intro y
    exact ⟨eqv.symm (ConnectedComponents.mk y), by simp [U]⟩
  · intro k
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (eqv k)
    have heq : U k = connectedComponent y := by
      ext z
      change ConnectedComponents.mk z = eqv k ↔ z ∈ connectedComponent y
      rw [← hy, ConnectedComponents.coe_eq_coe']
    rw [heq]
    exact ⟨(isClopen_connectedComponent_of_isCoveringMap cov y).isOpen, isConnected_connectedComponent⟩
  · intro k
    have hcov_k := hcomp_cov (eqv k)
    let p_k : U k → X := fun y => pE y.1
    have hfin_x₀ : (p_k ⁻¹' {x₀}).Finite := by
      have : Finite (pE ⁻¹' {x₀}) := hx₀_fin.to_subtype
      have hinj : Function.Injective (fun y : (p_k ⁻¹' {x₀}) =>
          (⟨y.1.1, y.2⟩ : pE ⁻¹' {x₀})) := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h))
      exact @Set.toFinite _ (p_k ⁻¹' {x₀}) (Finite.of_injective _ hinj)
    obtain ⟨y₀, hy₀U, hy₀x₀⟩ := hcomp_fiber_ne (eqv k)
    have hne_x₀ : (p_k ⁻¹' {x₀}).Nonempty := ⟨⟨y₀, hy₀U⟩, hy₀x₀⟩
    have he_pos : 1 ≤ e k := by
      have : Finite (p_k ⁻¹' {x₀}) := hfin_x₀.to_subtype
      have : Nonempty (p_k ⁻¹' {x₀}) := hne_x₀.to_subtype
      exact Nat.succ_le_of_lt Nat.card_pos
    refine ⟨he_pos, hcov_k, fun x => ?_⟩
    obtain ⟨hfin_iff, hcard_eq⟩ := natCard_fiber_eq_of_isCoveringMap hcov_k x x₀
    exact ⟨hfin_iff.mpr hfin_x₀, hcard_eq⟩
  · let fibEquiv : (pE ⁻¹' {x₀}) ≃ Σ k : Fin K, ((fun y : U k => pE y.1) ⁻¹' {x₀}) :=
      { toFun := fun y =>
          ⟨eqv.symm (ConnectedComponents.mk y.1), ⟨⟨y.1, by simp [U]⟩, y.2⟩⟩
        invFun := fun s => ⟨s.2.1.1, s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun s => by
          rcases s with ⟨k, ⟨⟨y, hyU⟩, hyx₀⟩⟩
          have hk : eqv.symm (ConnectedComponents.mk y) = k := by
            apply eqv.injective
            simpa [U] using hyU
          subst hk
          rfl }
    have : ∀ k : Fin K, Finite ((fun y : U k => pE y.1) ⁻¹' {x₀}) := by
      intro k
      have : Finite (pE ⁻¹' {x₀}) := hx₀_fin.to_subtype
      exact Finite.of_injective
        (fun y : ((fun y : U k => pE y.1) ⁻¹' {x₀}) => (⟨y.1.1, y.2⟩ : pE ⁻¹' {x₀}))
        (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h)))
    have hsum : (∑ k : Fin K, e k) = Nat.card (pE ⁻¹' {x₀}) := by
      rw [Nat.card_congr fibEquiv, Nat.card_sigma]
    exact hsum.trans hx₀_card

/-! ### 2. Quotient-map homeomorphism and universal cover of `D × Δ*_δ` -/

/-- Two surjective, continuous, open maps from the same domain `A` with identical point fibers
induce a homeomorphism `X ≃ₜ Y` commuting with the projections. -/
noncomputable def homeomorphOfIsOpenMapSurjSameKernel
    {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    {f : A → X} {g : A → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hg_cont : Continuous g) (hg_open : IsOpenMap g) (hg_surj : Function.Surjective g)
    (hker : ∀ a₁ a₂ : A, f a₁ = f a₂ ↔ g a₁ = g a₂) :
    X ≃ₜ Y :=
  let toFun : X → Y := fun x => g (Function.surjInv hf_surj x)
  let invFun : Y → X := fun y => f (Function.surjInv hg_surj y)
  have hto_eq : ∀ a : A, toFun (f a) = g a := fun a =>
    (hker (Function.surjInv hf_surj (f a)) a).mp (Function.surjInv_eq hf_surj (f a))
  have hinv_eq : ∀ a : A, invFun (g a) = f a := fun a =>
    (hker (Function.surjInv hg_surj (g a)) a).mpr (Function.surjInv_eq hg_surj (g a))
  have hfq : Topology.IsQuotientMap f := hf_open.isQuotientMap hf_cont hf_surj
  have hgq : Topology.IsQuotientMap g := hg_open.isQuotientMap hg_cont hg_surj
  { toFun := toFun
    invFun := invFun
    left_inv := fun x => by
      obtain ⟨a, rfl⟩ := hf_surj x
      rw [hto_eq, hinv_eq]
    right_inv := fun y => by
      obtain ⟨a, rfl⟩ := hg_surj y
      rw [hinv_eq, hto_eq]
    continuous_toFun := by
      rw [hfq.continuous_iff]
      simpa [Function.comp_def, hto_eq] using hg_cont
    continuous_invFun := by
      rw [hgq.continuous_iff]
      simpa [Function.comp_def, hinv_eq] using hf_cont }

theorem homeomorphOfIsOpenMapSurjSameKernel_apply
    {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    {f : A → X} {g : A → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hg_cont : Continuous g) (hg_open : IsOpenMap g) (hg_surj : Function.Surjective g)
    (hker : ∀ a₁ a₂ : A, f a₁ = f a₂ ↔ g a₁ = g a₂) (a : A) :
    homeomorphOfIsOpenMapSurjSameKernel hf_cont hf_open hf_surj hg_cont hg_open hg_surj hker (f a) =
      g a :=
  (hker (Function.surjInv hf_surj (f a)) a).mp (Function.surjInv_eq hf_surj (f a))

/-- Half-plane `{w : ℂ | w.re < Real.log δ}` serving as the universal cover of `puncturedDisc δ`. -/
def halfPlane (δ : ℝ) : Set ℂ := {w : ℂ | w.re < Real.log δ}

theorem isOpen_halfPlane (δ : ℝ) : IsOpen (halfPlane δ) :=
  Complex.continuous_re.isOpen_preimage _ isOpen_Iio

theorem convex_halfPlane (δ : ℝ) : Convex ℝ (halfPlane δ) :=
  (convex_Iio (Real.log δ)).linear_preimage Complex.reLm

theorem nonempty_halfPlane {δ : ℝ} : (halfPlane δ).Nonempty :=
  ⟨((Real.log δ - 1 : ℝ) : ℂ), by simp [halfPlane]⟩

theorem exp_mem_puncturedDisc {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : w ∈ halfPlane δ) :
    Complex.exp w ∈ puncturedDisc δ := by
  refine ⟨?_, Complex.exp_ne_zero w⟩
  rw [disc, mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_log hδ]
  exact Real.exp_lt_exp.mpr hw

theorem exp_mem_puncturedDisc_iff {δ : ℝ} (hδ : 0 < δ) {w : ℂ} :
    Complex.exp w ∈ puncturedDisc δ ↔ w ∈ halfPlane δ := by
  constructor
  · intro hw
    have hlt : Real.exp w.re < δ := by
      have h1 : Complex.exp w ∈ Metric.ball (0 : ℂ) δ := hw.1
      rwa [mem_ball_zero_iff, Complex.norm_exp] at h1
    rw [← Real.exp_log hδ] at hlt
    exact Real.exp_lt_exp.mp hlt
  · exact exp_mem_puncturedDisc hδ

/-- Exponential map `halfPlane δ → puncturedDisc δ` on subtypes. -/
noncomputable def expHalfPlane {δ : ℝ} (hδ : 0 < δ) :
    halfPlane δ → puncturedDisc δ :=
  fun w => ⟨Complex.exp w.1, exp_mem_puncturedDisc hδ w.2⟩

theorem continuous_expHalfPlane {δ : ℝ} (hδ : 0 < δ) :
    Continuous (expHalfPlane hδ) :=
  Continuous.subtype_mk (Complex.continuous_exp.comp continuous_subtype_val) _

theorem surjective_expHalfPlane {δ : ℝ} (hδ : 0 < δ) :
    Function.Surjective (expHalfPlane hδ) := by
  intro ζ
  have hζ_ne : ζ.1 ≠ 0 := ζ.2.2
  have hζ_norm_pos : 0 < ‖ζ.1‖ := norm_pos_iff.mpr hζ_ne
  have hζ_lt : ‖ζ.1‖ < δ := mem_ball_zero_iff.mp ζ.2.1
  have hw : Complex.log ζ.1 ∈ halfPlane δ := by
    change (Complex.log ζ.1).re < Real.log δ
    rw [Complex.log_re]
    exact Real.log_lt_log hζ_norm_pos hζ_lt
  refine ⟨⟨Complex.log ζ.1, hw⟩, Subtype.ext ?_⟩
  exact Complex.exp_log hζ_ne

theorem isOpenMap_expHalfPlane {δ : ℝ} (hδ : 0 < δ) :
    IsOpenMap (expHalfPlane hδ) := by
  intro U hU
  have hU_open : IsOpen (Subtype.val '' U) :=
    (isOpen_halfPlane δ).isOpenMap_subtype_val U hU
  have himg_open : IsOpen (Complex.exp '' (Subtype.val '' U)) :=
    Complex.isOpenMap_exp _ hU_open
  have heq : expHalfPlane hδ '' U =
      Subtype.val ⁻¹' (Complex.exp '' (Subtype.val '' U)) := by
    ext ζ
    constructor
    · rintro ⟨w, hwU, rfl⟩
      exact ⟨w.1, ⟨w, hwU, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨w, hwU, rfl⟩, hz⟩
      exact ⟨w, hwU, Subtype.ext hz⟩
  rw [heq]
  exact himg_open.preimage continuous_subtype_val

theorem isCoveringMap_expHalfPlane {δ : ℝ} (hδ : 0 < δ) :
    IsCoveringMap (expHalfPlane hδ) := by
  let t : Set {z : ℂ // z ≠ 0} := {z | ‖z.1‖ < δ}
  have hcov_res := Complex.isCoveringMap_exp.restrictPreimage t
  let e₁ : halfPlane δ ≃ₜ ((fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' t) :=
    { toFun := fun w => ⟨w.1, mem_ball_zero_iff.mp (exp_mem_puncturedDisc hδ w.2).1⟩
      invFun := fun w => ⟨w.1, (exp_mem_puncturedDisc_iff hδ).mp
        ⟨mem_ball_zero_iff.mpr w.2, Complex.exp_ne_zero w.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let e₂ : t ≃ₜ puncturedDisc δ :=
    { toFun := fun z => ⟨z.1.1, mem_ball_zero_iff.mpr z.2, z.1.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.2⟩, mem_ball_zero_iff.mp z.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
  have hcomp : (e₂ ∘ t.restrictPreimage
      (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ∘ e₁) =
      expHalfPlane hδ := rfl
  rw [← hcomp]
  exact (hcov_res.homeomorph_comp e₂).comp_homeomorph e₁

/-- Product of `id : A → A` with a covering map `g : B₁ → B₂` is a covering map. -/
theorem isCoveringMap_prodMap_id {A B₁ B₂ : Type*}
    [TopologicalSpace A] [TopologicalSpace B₁] [TopologicalSpace B₂]
    {g : B₁ → B₂} (cov : IsCoveringMap g) :
    IsCoveringMap (Prod.map (id : A → A) g) := by
  intro ⟨a, b₂⟩
  obtain ⟨hI, U, hb₂U, hUo, hgUo, H, hH⟩ := cov b₂
  let W : Set (A × B₂) := Set.univ ×ˢ U
  have hWo : IsOpen W := isOpen_univ.prod hUo
  have habW : (a, b₂) ∈ W := ⟨trivial, hb₂U⟩
  have hpre_eq : Prod.map (id : A → A) g ⁻¹' W = Set.univ ×ˢ (g ⁻¹' U) := by
    ext ⟨x, y⟩
    simp [W]
  have hpre_open : IsOpen (Prod.map (id : A → A) g ⁻¹' W) := by
    rw [hpre_eq]
    exact isOpen_univ.prod hgUo
  let ePre : (Prod.map (id : A → A) g ⁻¹' W) ≃ₜ A × (g ⁻¹' U) :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eBase : A × U ≃ₜ W :=
    { toFun := fun q => ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let HW : (Prod.map (id : A → A) g ⁻¹' W) ≃ₜ W × (g ⁻¹' {b₂}) :=
    (ePre.trans (Homeomorph.prodCongr (.refl A) H)).trans
      ((Homeomorph.prodAssoc A U (g ⁻¹' {b₂})).symm.trans (Homeomorph.prodCongr eBase (.refl _)))
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨hI, W, habW, hWo, hpre_open, HW, fun p => ?_⟩
  ext
  · rfl
  · exact hH ⟨p.1.2, p.2.2⟩

/-- Product map `q : D ×ˢ halfPlane δ → D ×ˢ puncturedDisc δ`, `(t, w) ↦ (t, exp w)`. -/
noncomputable def prodExpMap {V : Type*} (D : Set V) {δ : ℝ} (hδ : 0 < δ) :
    (D ×ˢ halfPlane δ) → (D ×ˢ puncturedDisc δ) :=
  fun p => ⟨(p.1.1, Complex.exp p.1.2), p.2.1, exp_mem_puncturedDisc hδ p.2.2⟩

theorem continuous_prodExpMap {V : Type*} [TopologicalSpace V]
    (D : Set V) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (prodExpMap D hδ) := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    (Complex.continuous_exp.comp (continuous_snd.comp continuous_subtype_val))

theorem surjective_prodExpMap {V : Type*} (D : Set V) {δ : ℝ} (hδ : 0 < δ) :
    Function.Surjective (prodExpMap D hδ) := by
  intro ⟨⟨t, ζ⟩, ht, hζ⟩
  obtain ⟨⟨w, hw⟩, hw_eq⟩ := surjective_expHalfPlane hδ ⟨ζ, hζ⟩
  refine ⟨⟨(t, w), ht, hw⟩, Subtype.ext (Prod.ext rfl ?_)⟩
  exact congrArg Subtype.val hw_eq

theorem isOpenMap_prodExpMap {V : Type*} [TopologicalSpace V]
    (D : Set V) {δ : ℝ} (hδ : 0 < δ) :
    IsOpenMap (prodExpMap D hδ) := by
  let eDom : (D ×ˢ halfPlane δ) ≃ₜ (D × halfPlane δ) :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eCod : (D × puncturedDisc δ) ≃ₜ (D ×ˢ puncturedDisc δ) :=
    { toFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      invFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcomp : (eCod ∘ Prod.map (id : D → D) (expHalfPlane hδ) ∘ eDom) = prodExpMap D hδ := rfl
  rw [← hcomp]
  exact (eCod.isOpenMap.comp ((IsOpenMap.id.prodMap (isOpenMap_expHalfPlane hδ)).comp eDom.isOpenMap))

theorem isCoveringMap_prodExpMap {V : Type*} [TopologicalSpace V]
    (D : Set V) {δ : ℝ} (hδ : 0 < δ) :
    IsCoveringMap (prodExpMap D hδ) := by
  let eDom : (D ×ˢ halfPlane δ) ≃ₜ (D × halfPlane δ) :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eCod : (D × puncturedDisc δ) ≃ₜ (D ×ˢ puncturedDisc δ) :=
    { toFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      invFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcomp : (eCod ∘ Prod.map (id : D → D) (expHalfPlane hδ) ∘ eDom) = prodExpMap D hδ := rfl
  rw [← hcomp]
  exact ((isCoveringMap_prodMap_id (isCoveringMap_expHalfPlane hδ)).homeomorph_comp eCod).comp_homeomorph eDom

theorem isOpen_puncturedDisc_prod {V : Type*} [TopologicalSpace V]
    {D : Set V} (hDo : IsOpen D) (δ : ℝ) :
    IsOpen (D ×ˢ puncturedDisc δ) :=
  hDo.prod (isOpen_puncturedDisc δ)

theorem isConnected_puncturedDisc_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set V} (hDc : Convex ℝ D) (hDne : D.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (D ×ˢ puncturedDisc δ) := by
  have hU_conv : Convex ℝ (D ×ˢ halfPlane δ) := hDc.prod (convex_halfPlane δ)
  have hU_ne : (D ×ˢ halfPlane δ).Nonempty := hDne.prod nonempty_halfPlane
  have hU_conn : IsConnected (D ×ˢ halfPlane δ) := hU_conv.isPathConnected hU_ne |>.isConnected
  have hU_conn_sp : ConnectedSpace (D ×ˢ halfPlane δ) :=
    isConnected_iff_connectedSpace.mp hU_conn
  have hconn_sub : IsConnected (Set.univ : Set (D ×ˢ puncturedDisc δ)) := by
    rw [← (surjective_prodExpMap D hδ).range_eq, ← Set.image_univ]
    exact isConnected_univ.image _ (continuous_prodExpMap D hδ).continuousOn
  have hsp : ConnectedSpace (D ×ˢ puncturedDisc δ) :=
    connectedSpace_iff_univ.mpr hconn_sub
  exact isConnected_iff_connectedSpace.mpr hsp

/-! ### 3. Classification of connected finite-sheeted coverings of `D × Δ*_δ` -/

/-- General classification of connected finite-sheeted covering spaces over `D × Δ*_δ` for any
nonempty open convex set `D ⊆ V` in a real normed space `V`. -/
theorem covering_punctured_connected_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set V} (hDo : IsOpen D) (hDc : Convex ℝ D) (hDne : D.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    {pE : E → (D ×ˢ puncturedDisc δ)} (e : ℕ)
    (cov : IsCoveringMap pE)
    (he : ∀ b : (D ×ˢ puncturedDisc δ), (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = e) :
    1 ≤ e ∧
      ∃ Θ : (D ×ˢ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))) ≃ₜ E,
        ∀ (t : V) (ht : t ∈ D) (ζ : ℂ) (hζ : ζ ∈ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))),
          (pE (Θ ⟨(t, ζ), ht, hζ⟩) : V × ℂ) = (t, ζ ^ e) := by
  let U : Set (V × ℂ) := D ×ˢ halfPlane δ
  let B : Set (V × ℂ) := D ×ˢ puncturedDisc δ
  have hUo : IsOpen U := hDo.prod (isOpen_halfPlane δ)
  have hU_conv : Convex ℝ U := hDc.prod (convex_halfPlane δ)
  have hU_ne : U.Nonempty := hDne.prod nonempty_halfPlane
  have hBo : IsOpen B := isOpen_puncturedDisc_prod hDo δ
  have hB_conn : IsConnected B := isConnected_puncturedDisc_prod hDc hDne hδ
  have : ConnectedSpace B := isConnected_iff_connectedSpace.mp hB_conn
  have : LocallyPathConnectedSpace B := hBo.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  have : ContractibleSpace U := hU_conv.contractibleSpace hU_ne
  have : SimplyConnectedSpace U := SimplyConnectedSpace.ofContractible U
  have : ConnectedSpace U := inferInstance
  have : LocallyPathConnectedSpace E :=
    locallyPathConnectedSpace_of_isLocalHomeomorph cov.isLocalHomeomorph
  have : PathConnectedSpace E := PathConnectedSpace.of_locallyPathConnectedSpace
  -- Step 1: `1 ≤ e` since `E` is connected (hence nonempty) and fibers are finite of size `e`.
  have he_pos : 1 ≤ e := by
    obtain ⟨y⟩ := ‹ConnectedSpace E›.toNonempty
    have hfin := (he (pE y)).1
    have hcard := (he (pE y)).2
    have : Finite (pE ⁻¹' {pE y}) := hfin.to_subtype
    have : Nonempty (pE ⁻¹' {pE y}) := ⟨⟨y, rfl⟩⟩
    rw [← hcard]
    exact Nat.succ_le_of_lt Nat.card_pos
  refine ⟨he_pos, ?_⟩
  -- Step 2: Basepoint `u₀ ∈ U`, `b₀ = q u₀ ∈ B`, and a lift `y₀ ∈ pE⁻¹ {b₀}`.
  obtain ⟨t₀, ht₀⟩ := hDne
  obtain ⟨w₀, hw₀⟩ := nonempty_halfPlane (δ := δ)
  let u₀ : U := ⟨(t₀, w₀), ht₀, hw₀⟩
  let q : C(U, B) := ⟨prodExpMap D hδ, continuous_prodExpMap D hδ⟩
  have hq_cov : IsCoveringMap (q : U → B) := isCoveringMap_prodExpMap D hδ
  have hy₀_ex : ∃ y₀ : E, pE y₀ = q u₀ := by
    obtain ⟨y_arb⟩ := ‹ConnectedSpace E›.toNonempty
    obtain ⟨eqv⟩ := fiber_equiv_of_isCoveringMap cov (pE y_arb) (q u₀)
    exact ⟨(eqv ⟨y_arb, rfl⟩).1, (eqv ⟨y_arb, rfl⟩).2⟩
  obtain ⟨y₀, hy₀⟩ := hy₀_ex
  -- Step 3: Universal lift `Φ : C(U, E)` with `Φ u₀ = y₀` and `pE ∘ Φ = q`.
  obtain ⟨Φ, ⟨hΦ_u₀, hΦ_lifts⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts q u₀ y₀ hy₀
  -- Step 4: `Φ` is surjective (by path lifting through `q` and uniqueness of lifts through `pE`).
  have hΦ_surj : Function.Surjective (Φ : U → E) := by
    intro y
    let γ : Path y₀ y := PathConnectedSpace.somePath y₀ y
    let γB : C(unitInterval, B) := ⟨fun s => pE (γ s), cov.continuous.comp γ.continuous⟩
    have hγB0 : γB 0 = q u₀ := by simp [γB, γ.source, hy₀]
    let γU : C(unitInterval, U) := hq_cov.liftPath γB u₀ hγB0
    have hcomp_eq : pE ∘ (Φ ∘ γU) = pE ∘ γ := by
      funext s
      calc
        pE (Φ (γU s)) = q (γU s) := congr_fun hΦ_lifts (γU s)
        _ = γB s := congr_fun (hq_cov.liftPath_lifts γB u₀ hγB0) s
        _ = pE (γ s) := rfl
    have h0_eq : (Φ ∘ γU) 0 = γ 0 := by
      dsimp only [Function.comp_apply, γU]
      rw [hq_cov.liftPath_zero γB u₀ hγB0, hΦ_u₀, γ.source]
    have hlift_eq := cov.eq_of_comp_eq (Φ.continuous.comp γU.continuous) γ.continuous hcomp_eq 0 h0_eq
    refine ⟨γU 1, ?_⟩
    simpa [Function.comp_apply, γ.target] using congr_fun hlift_eq 1
  -- Step 5: `Φ` is an open map (`pE ∘ Φ = q` where `pE`, `q` are local homeomorphisms).
  have hcomp_lhomeo : IsLocalHomeomorph (pE ∘ (Φ : U → E)) := by
    rw [hΦ_lifts]
    exact hq_cov.isLocalHomeomorph
  have hΦ_lhomeo : IsLocalHomeomorph (Φ : U → E) :=
    hcomp_lhomeo.of_comp cov.isLocalHomeomorph Φ.continuous
  have hΦ_open : IsOpenMap (Φ : U → E) := hΦ_lhomeo.isOpenMap
  -- Step 6: Deck shift `shift (k : ℤ) : U → U`, `(t, w) ↦ (t, w + k * 2πi)`.
  let twoPiI : ℂ := 2 * Real.pi * Complex.I
  have htwoPiI_re : ∀ k : ℤ, ((k : ℂ) * twoPiI).re = 0 := by
    intro k
    simp [twoPiI]
  let shift : ℤ → U → U := fun k u =>
    ⟨(u.1.1, u.1.2 + (k : ℂ) * twoPiI), u.2.1, by
      change (u.1.2 + (k : ℂ) * twoPiI).re < Real.log δ
      rw [Complex.add_re, htwoPiI_re, add_zero]
      exact u.2.2⟩
  have hshift_cont : ∀ k : ℤ, Continuous (shift k) := by
    intro k
    refine Continuous.subtype_mk ?_ _
    exact Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      ((continuous_snd.comp continuous_subtype_val).add continuous_const)
  have hshift_add : ∀ k₁ k₂ : ℤ, ∀ u : U, shift (k₁ + k₂) u = shift k₁ (shift k₂ u) := by
    intro k₁ k₂ u
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change u.1.2 + ((k₁ + k₂ : ℤ) : ℂ) * twoPiI =
      (u.1.2 + (k₂ : ℂ) * twoPiI) + (k₁ : ℂ) * twoPiI
    push_cast
    ring
  have hshift_zero : ∀ u : U, shift 0 u = u := by
    intro u
    apply Subtype.ext
    refine Prod.ext rfl ?_
    simp [shift]
  have hq_shift : ∀ k : ℤ, ∀ u : U, q (shift k u) = q u := by
    intro k u
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change Complex.exp (u.1.2 + (k : ℂ) * twoPiI) = Complex.exp u.1.2
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Uniqueness of lifts gives global shift invariance from pointwise agreement.
  have hΦ_shift_eq_of_pt : ∀ (k : ℤ) (u : U),
      Φ (shift k u) = Φ u → ∀ v : U, Φ (shift k v) = Φ v := by
    intro k u hku v
    have hcomp : pE ∘ (Φ ∘ shift k) = pE ∘ Φ := by
      funext w
      calc
        pE (Φ (shift k w)) = q (shift k w) := congr_fun hΦ_lifts (shift k w)
        _ = q w := hq_shift k w
        _ = pE (Φ w) := (congr_fun hΦ_lifts w).symm
    have heq := cov.eq_of_comp_eq (Φ.continuous.comp (hshift_cont k)) Φ.continuous hcomp u hku
    exact congr_fun heq v
  have hΦ_shift_diff : ∀ k₁ k₂ : ℤ,
      Φ (shift k₁ u₀) = Φ (shift k₂ u₀) → ∀ v : U, Φ (shift (k₂ - k₁) v) = Φ v := by
    intro k₁ k₂ h12 v
    have hcomp : pE ∘ (Φ ∘ shift k₁) = pE ∘ (Φ ∘ shift k₂) := by
      funext w
      calc
        pE (Φ (shift k₁ w)) = q (shift k₁ w) := congr_fun hΦ_lifts (shift k₁ w)
        _ = q (shift k₂ w) := (hq_shift k₁ w).trans (hq_shift k₂ w).symm
        _ = pE (Φ (shift k₂ w)) := (congr_fun hΦ_lifts (shift k₂ w)).symm
    have heq := cov.eq_of_comp_eq
      (Φ.continuous.comp (hshift_cont k₁)) (Φ.continuous.comp (hshift_cont k₂)) hcomp u₀ h12
    have h_at : Φ (shift k₁ (shift (-k₁) u₀)) = Φ (shift k₂ (shift (-k₁) u₀)) :=
      congr_fun heq (shift (-k₁) u₀)
    have hL : shift k₁ (shift (-k₁) u₀) = u₀ := by
      rw [← hshift_add, add_neg_cancel, hshift_zero]
    have hR : shift k₂ (shift (-k₁) u₀) = shift (k₂ - k₁) u₀ := by
      rw [← hshift_add, sub_eq_add_neg]
    rw [hL, hR] at h_at
    exact hΦ_shift_eq_of_pt (k₂ - k₁) u₀ h_at.symm v
  -- Step 7: Minimal positive period `m ≥ 1` of `k ↦ Φ (shift k u₀)`, and `m = e`.
  have hperiod_ex : ∃ m : ℕ, 0 < m ∧ Φ (shift (m : ℤ) u₀) = Φ u₀ := by
    have : Finite (pE ⁻¹' {q u₀}) := (he (q u₀)).1.to_subtype
    let _ : Fintype (pE ⁻¹' {q u₀}) := Fintype.ofFinite _
    have hcard_lt : Fintype.card (pE ⁻¹' {q u₀}) < Fintype.card (Fin (e + 1)) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, (he (q u₀)).2]
      exact Nat.lt_succ_self e
    let fibMap : Fin (e + 1) → (pE ⁻¹' {q u₀}) := fun i =>
      ⟨Φ (shift (i.1 : ℤ) u₀), by
        change pE (Φ (shift (i.1 : ℤ) u₀)) = q u₀
        exact (congr_fun hΦ_lifts _).trans (hq_shift _ u₀)⟩
    obtain ⟨i, j, hij, heq_fib⟩ := Fintype.exists_ne_map_eq_of_card_lt fibMap hcard_lt
    have heq_val : Φ (shift (i.1 : ℤ) u₀) = Φ (shift (j.1 : ℤ) u₀) := congrArg Subtype.val heq_fib
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · refine ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt, ?_⟩
      have hcast : ((j.1 - i.1 : ℕ) : ℤ) = (j.1 : ℤ) - (i.1 : ℤ) := Int.ofNat_sub hlt.le
      rw [hcast]
      exact hΦ_shift_diff i.1 j.1 heq_val u₀
    · refine ⟨i.1 - j.1, Nat.sub_pos_of_lt hgt, ?_⟩
      have hcast : ((i.1 - j.1 : ℕ) : ℤ) = (i.1 : ℤ) - (j.1 : ℤ) := Int.ofNat_sub hgt.le
      rw [hcast]
      exact hΦ_shift_diff j.1 i.1 heq_val.symm u₀
  classical
  let m : ℕ := Nat.find hperiod_ex
  have hm_spec : 0 < m ∧ Φ (shift (m : ℤ) u₀) = Φ u₀ := Nat.find_spec hperiod_ex
  have hm_pos : 0 < m := hm_spec.1
  have hm_min : ∀ n : ℕ, 0 < n → n < m → Φ (shift (n : ℤ) u₀) ≠ Φ u₀ := by
    intro n hn_pos hn_lt heq
    exact Nat.find_min hperiod_ex hn_lt ⟨hn_pos, heq⟩
  have hm_all : ∀ v : U, Φ (shift (m : ℤ) v) = Φ v :=
    hΦ_shift_eq_of_pt (m : ℤ) u₀ hm_spec.2
  have hm_neg : ∀ v : U, Φ (shift (-(m : ℤ)) v) = Φ v := by
    intro v
    have h1 := hm_all (shift (-(m : ℤ)) v)
    rw [← hshift_add, add_neg_cancel, hshift_zero] at h1
    exact h1.symm
  have hm_mul : ∀ q' : ℤ, ∀ v : U, Φ (shift (q' * (m : ℤ)) v) = Φ v := by
    intro q'
    induction q' using Int.induction_on with
    | zero =>
      intro v; simp [hshift_zero]
    | succ k ih =>
      intro v
      have hadd : ((k : ℤ) + 1) * (m : ℤ) = (m : ℤ) + (k : ℤ) * (m : ℤ) := by ring
      rw [hadd, hshift_add, hm_all, ih]
    | pred k ih =>
      intro v
      have hsub : (-(k : ℤ) - 1) * (m : ℤ) = -(m : ℤ) + (-(k : ℤ)) * (m : ℤ) := by ring
      rw [hsub, hshift_add, hm_neg, ih]
  -- Bijection `Fin m ≃ pE ⁻¹' {q u₀}` proving `m = e`.
  let fibBij : Fin m → (pE ⁻¹' {q u₀}) := fun r =>
    ⟨Φ (shift (r.1 : ℤ) u₀), (congr_fun hΦ_lifts _).trans (hq_shift _ u₀)⟩
  have hfib_bij : Function.Bijective fibBij := by
    constructor
    · intro r₁ r₂ heq
      have hval : Φ (shift (r₁.1 : ℤ) u₀) = Φ (shift (r₂.1 : ℤ) u₀) := congrArg Subtype.val heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hpos : 0 < r₂.1 - r₁.1 := Nat.sub_pos_of_lt hlt
        have hlt_m : r₂.1 - r₁.1 < m := lt_of_le_of_lt (Nat.sub_le _ _) r₂.2
        have hcast : ((r₂.1 - r₁.1 : ℕ) : ℤ) = (r₂.1 : ℤ) - (r₁.1 : ℤ) := Int.ofNat_sub hlt.le
        apply hm_min (r₂.1 - r₁.1) hpos hlt_m
        rw [hcast]
        exact hΦ_shift_diff r₁.1 r₂.1 hval u₀
      · have hpos : 0 < r₁.1 - r₂.1 := Nat.sub_pos_of_lt hgt
        have hlt_m : r₁.1 - r₂.1 < m := lt_of_le_of_lt (Nat.sub_le _ _) r₁.2
        have hcast : ((r₁.1 - r₂.1 : ℕ) : ℤ) = (r₁.1 : ℤ) - (r₂.1 : ℤ) := Int.ofNat_sub hgt.le
        apply hm_min (r₁.1 - r₂.1) hpos hlt_m
        rw [hcast]
        exact hΦ_shift_diff r₂.1 r₁.1 hval.symm u₀
    · intro ⟨y, hy⟩
      obtain ⟨u, rfl⟩ := hΦ_surj y
      have hqu : q u = q u₀ := (congr_fun hΦ_lifts u).symm.trans hy
      have ht_eq : u.1.1 = u₀.1.1 := congrArg (fun p : B => p.1.1) hqu
      have hexp_eq : Complex.exp u.1.2 = Complex.exp u₀.1.2 := congrArg (fun p : B => p.1.2) hqu
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hu_eq : u = shift k u₀ := by
        apply Subtype.ext
        exact Prod.ext ht_eq hk
      have hm_int_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
      have hr_nn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm_int_pos.ne'
      have hr_lt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm_int_pos
      let r : Fin m := ⟨(k % (m : ℤ)).toNat, by omega⟩
      have hr_cast : (r.1 : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hr_nn
      have hk_div : k = (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) := (Int.mul_ediv_add_emod k (m : ℤ)).symm
      refine ⟨r, Subtype.ext ?_⟩
      change Φ (shift (r.1 : ℤ) u₀) = Φ u
      rw [hu_eq, hk_div, hshift_add]
      have hcomm : (m : ℤ) * (k / (m : ℤ)) = (k / (m : ℤ)) * (m : ℤ) := mul_comm _ _
      rw [hcomm, hm_mul, ← hr_cast]
  have hm_eq_e : m = e := by
    have h1 := Nat.card_congr (Equiv.ofBijective fibBij hfib_bij)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, (he (q u₀)).2] at h1
    exact h1
  -- Step 8: Exact fiber characterization of `Φ` and construction of `Θ`.
  have hΦ_ker : ∀ u₁ u₂ : U,
      Φ u₁ = Φ u₂ ↔ u₁.1.1 = u₂.1.1 ∧ ∃ q' : ℤ, u₁.1.2 = u₂.1.2 + ((q' * (e : ℤ) : ℤ) : ℂ) * twoPiI := by
    intro u₁ u₂
    constructor
    · intro h12
      have hqu : q u₁ = q u₂ := (congr_fun hΦ_lifts u₁).symm.trans ((congrArg pE h12).trans (congr_fun hΦ_lifts u₂))
      have ht_eq : u₁.1.1 = u₂.1.1 := congrArg (fun p : B => p.1.1) hqu
      have hexp_eq : Complex.exp u₁.1.2 = Complex.exp u₂.1.2 := congrArg (fun p : B => p.1.2) hqu
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hu₁_eq : u₁ = shift k u₂ := Subtype.ext (Prod.ext ht_eq hk)
      have hm_int_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
      have hr_nn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm_int_pos.ne'
      have hr_lt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm_int_pos
      let r : ℕ := (k % (m : ℤ)).toNat
      have hr_cast : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hr_nn
      have hk_div : k = (m : ℤ) * (k / (m : ℤ)) + (r : ℤ) := by
        rw [hr_cast]
        exact (Int.mul_ediv_add_emod k (m : ℤ)).symm
      have hΦ_r : Φ (shift (r : ℤ) u₂) = Φ u₂ := by
        have h1 : Φ u₁ = Φ (shift ((m : ℤ) * (k / (m : ℤ))) (shift (r : ℤ) u₂)) := by
          rw [← hshift_add, ← hk_div, ← hu₁_eq]
        rw [mul_comm (m : ℤ) (k / (m : ℤ)), hm_mul] at h1
        exact h1.symm.trans h12
      have hΦ_r_u₀ : Φ (shift (r : ℤ) u₀) = Φ u₀ := hΦ_shift_eq_of_pt (r : ℤ) u₂ hΦ_r u₀
      have hr0 : r = 0 := by
        by_contra hr_ne
        exact hm_min r (Nat.pos_of_ne_zero hr_ne) (by omega) hΦ_r_u₀
      have hk_mul : k = (k / (m : ℤ)) * (e : ℤ) := by
        have h1 : (r : ℤ) = 0 := by simp [hr0]
        calc
          k = (m : ℤ) * (k / (m : ℤ)) + (r : ℤ) := hk_div
          _ = (k / (m : ℤ)) * (m : ℤ) := by rw [h1, add_zero, mul_comm]
          _ = (k / (m : ℤ)) * (e : ℤ) := by rw [hm_eq_e]
      refine ⟨ht_eq, k / (m : ℤ), ?_⟩
      rw [hk_mul] at hk
      exact hk
    · rintro ⟨ht_eq, q', hk⟩
      have hu₁_eq : u₁ = shift (q' * (e : ℤ)) u₂ := Subtype.ext (Prod.ext ht_eq hk)
      rw [hu₁_eq, ← hm_eq_e, hm_mul]
  -- Step 9: Compare `Φ` with `q_e : U → D ×ˢ puncturedDisc (δ ^ (1 / e))`, `(t, w) ↦ (t, exp (w / e))`.
  let δe : ℝ := δ ^ ((1 : ℝ) / (e : ℝ))
  have hδe_pos : 0 < δe := Real.rpow_pos_of_pos hδ _
  let Ue : Set (V × ℂ) := D ×ˢ halfPlane δe
  let Be : Set (V × ℂ) := D ×ˢ puncturedDisc δe
  have he_real_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  have he_cplx_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_δe : Real.log δe = Real.log δ / (e : ℝ) := by
    rw [show δe = δ ^ ((1 : ℝ) / (e : ℝ)) from rfl, Real.log_rpow hδ]
    ring
  have hscale_mem : ∀ w : ℂ, w ∈ halfPlane δ ↔ w / (e : ℂ) ∈ halfPlane δe := by
    intro w
    change w.re < Real.log δ ↔ (w / (e : ℂ)).re < Real.log δe
    have hre : (w / (e : ℂ)).re = w.re / (e : ℝ) := by
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hre, hlog_δe, div_lt_div_iff_of_pos_right he_real_pos]
  let scaleDom : U ≃ₜ Ue :=
    { toFun := fun u => ⟨(u.1.1, u.1.2 / (e : ℂ)), u.2.1, (hscale_mem u.1.2).mp u.2.2⟩
      invFun := fun v => ⟨(v.1.1, v.1.2 * (e : ℂ)), v.2.1,
        (hscale_mem (v.1.2 * (e : ℂ))).mpr (by simpa [mul_div_cancel_right₀ _ he_cplx_ne] using v.2.2)⟩
      left_inv := fun u => by
        apply Subtype.ext; refine Prod.ext rfl ?_
        exact div_mul_cancel₀ _ he_cplx_ne
      right_inv := fun v => by
        apply Subtype.ext; refine Prod.ext rfl ?_
        exact mul_div_cancel_right₀ _ he_cplx_ne
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
          ((continuous_snd.comp continuous_subtype_val).div_const _)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
          ((continuous_snd.comp continuous_subtype_val).mul_const _) }
  let qe : U → Be := fun u => prodExpMap D hδe_pos (scaleDom u)
  have hqe_cont : Continuous qe := (continuous_prodExpMap D hδe_pos).comp scaleDom.continuous
  have hqe_open : IsOpenMap qe := (isOpenMap_prodExpMap D hδe_pos).comp scaleDom.isOpenMap
  have hqe_surj : Function.Surjective qe :=
    (surjective_prodExpMap D hδe_pos).comp scaleDom.surjective
  have hqe_ker : ∀ u₁ u₂ : U, qe u₁ = qe u₂ ↔ Φ u₁ = Φ u₂ := by
    intro u₁ u₂
    rw [hΦ_ker u₁ u₂]
    have hq_iff : qe u₁ = qe u₂ ↔
        u₁.1.1 = u₂.1.1 ∧ Complex.exp (u₁.1.2 / (e : ℂ)) = Complex.exp (u₂.1.2 / (e : ℂ)) := by
      simp only [qe, prodExpMap, scaleDom, Subtype.ext_iff, Prod.ext_iff]
      rfl
    rw [hq_iff, Complex.exp_eq_exp_iff_exists_int]
    refine and_congr_right fun _ => exists_congr fun q' => ?_
    constructor
    · intro hw
      have h1 : (u₁.1.2 / (e : ℂ)) * (e : ℂ) =
          (u₂.1.2 / (e : ℂ) + (q' : ℂ) * twoPiI) * (e : ℂ) := congrArg (· * (e : ℂ)) hw
      rw [div_mul_cancel₀ _ he_cplx_ne, add_mul, div_mul_cancel₀ _ he_cplx_ne] at h1
      rw [h1]
      push_cast
      ring
    · intro hw
      have h1 : u₁.1.2 / (e : ℂ) =
          (u₂.1.2 + ((q' * (e : ℤ) : ℤ) : ℂ) * twoPiI) / (e : ℂ) := congrArg (· / (e : ℂ)) hw
      rw [h1, add_div]
      push_cast
      rw [mul_assoc, mul_comm ((e : ℂ)) twoPiI, ← mul_assoc, mul_div_cancel_right₀ _ he_cplx_ne]
  let Θ : Be ≃ₜ E :=
    homeomorphOfIsOpenMapSurjSameKernel hqe_cont hqe_open hqe_surj Φ.continuous hΦ_open hΦ_surj hqe_ker
  refine ⟨Θ, fun t ht ζ hζ => ?_⟩
  obtain ⟨u, hu⟩ := hqe_surj ⟨(t, ζ), ht, hζ⟩
  have hΘ_eq : Θ ⟨(t, ζ), ht, hζ⟩ = Φ u := by
    rw [← hu]
    exact homeomorphOfIsOpenMapSurjSameKernel_apply
      hqe_cont hqe_open hqe_surj Φ.continuous hΦ_open hΦ_surj hqe_ker u
  rw [hΘ_eq]
  have hp_eq : (pE (Φ u) : V × ℂ) = (q u : V × ℂ) := congrArg Subtype.val (congr_fun hΦ_lifts u)
  rw [hp_eq]
  have hu_t : u.1.1 = t := congrArg (fun p : Be => p.1.1) hu
  have hu_ζ : Complex.exp (u.1.2 / (e : ℂ)) = ζ := congrArg (fun p : Be => p.1.2) hu
  change (u.1.1, Complex.exp u.1.2) = (t, ζ ^ e)
  refine Prod.ext hu_t ?_
  have hexp_eq : Complex.exp u.1.2 = ζ ^ e := by
    rw [← hu_ζ, ← Complex.exp_nat_mul]
    congr 1
    exact (mul_div_cancel₀ _ he_cplx_ne).symm
  exact hexp_eq

/-! ### 4. Ball specializations (`Metric.ball t₀ ε₀ ⊆ Cn p`) and local-section covering constructor -/

/-- Part (a) of `found:covering-punctured` for `B = Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ` in `Cn p × ℂ`. -/
theorem coveringPunctured_ball_decomp
    {p : ℕ} {t₀ : Cn p} {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    {E : Type*} [TopologicalSpace E]
    {pE : E → (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ)} (μ : ℕ)
    (cov : IsCoveringMap pE)
    (hμ : ∀ b : (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ),
      (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = μ) :
    ∃ (K : ℕ) (U : Fin K → Set E) (e : Fin K → ℕ),
      Pairwise (fun k₁ k₂ => Disjoint (U k₁) (U k₂)) ∧
      (⋃ k : Fin K, U k) = Set.univ ∧
      (∀ k : Fin K, IsOpen (U k) ∧ IsConnected (U k)) ∧
      (∀ k : Fin K, 1 ≤ e k ∧
        IsCoveringMap (fun y : U k => pE y.1) ∧
        ∀ b : (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ),
          ((fun y : U k => pE y.1) ⁻¹' {b}).Finite ∧
            Nat.card ((fun y : U k => pE y.1) ⁻¹' {b}) = e k) ∧
      (∑ k : Fin K, e k) = μ := by
  have hBo : IsOpen (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ) :=
    isOpen_puncturedDisc_prod Metric.isOpen_ball δ
  have hBc : IsConnected (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ) :=
    isConnected_puncturedDisc_prod (convex_ball t₀ ε₀) ⟨t₀, Metric.mem_ball_self hε₀⟩ hδ
  have : ConnectedSpace (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ) :=
    isConnected_iff_connectedSpace.mp hBc
  have : LocallyPathConnectedSpace (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ) :=
    hBo.locallyPathConnectedSpace
  exact covering_decomposition_of_connected_locallyPathConnected μ cov hμ

/-- Part (b) of `found:covering-punctured` for `B = Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ` in `Cn p × ℂ`. -/
theorem coveringPunctured_ball_connected
    {p : ℕ} {t₀ : Cn p} {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    {pE : E → (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ)} (e : ℕ)
    (cov : IsCoveringMap pE)
    (he : ∀ b : (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ),
      (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = e) :
    1 ≤ e ∧
      ∃ Θ : (Metric.ball t₀ ε₀ ×ˢ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))) ≃ₜ E,
        ∀ (t : Cn p) (ht : t ∈ Metric.ball t₀ ε₀) (ζ : ℂ)
          (hζ : ζ ∈ puncturedDisc (δ ^ ((1 : ℝ) / (e : ℝ)))),
          (pE (Θ ⟨(t, ζ), ht, hζ⟩) : Cn p × ℂ) = (t, ζ ^ e) :=
  covering_punctured_connected_convex Metric.isOpen_ball (convex_ball t₀ ε₀)
    ⟨t₀, Metric.mem_ball_self hε₀⟩ hδ e cov he

/-- Construct `IsCoveringMap` and constant finite fiber cardinality `μ` for a subset `V_B ⊆ Y`
over `B ⊆ Z` from local disjoint continuous sections (`CoverData.local_graphs` pattern in `W6a/Sheets`). -/
theorem isCoveringMap_of_local_sections
    {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {V_B : Set Y} {B : Set Z} {p : Y → Z}
    (hp_cont : ContinuousOn p V_B)
    (hp_maps : Set.MapsTo p V_B B)
    (μ : ℕ)
    (hloc : ∀ b ∈ B, ∃ N : Set Z, IsOpen N ∧ b ∈ N ∧ N ⊆ B ∧
      ∃ s : Fin μ → Z → Y,
        (∀ l : Fin μ, ContinuousOn (s l) N) ∧
        (∀ l : Fin μ, ∀ u ∈ N, s l u ∈ V_B ∧ p (s l u) = u) ∧
        (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, s l₁ u ≠ s l₂ u) ∧
        V_B ∩ p ⁻¹' N = ⋃ l : Fin μ, s l '' N) :
    let pE : V_B → B := fun y => ⟨p y.1, hp_maps y.2⟩
    IsCoveringMap pE ∧ ∀ b : B, (pE ⁻¹' {b}).Finite ∧ Nat.card (pE ⁻¹' {b}) = μ := by
  intro pE
  have hpE_cont : Continuous pE :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hp_cont) _
  have hcov : IsCoveringMap pE := by
    intro b
    obtain ⟨N, hNo, hbN, hNB, s, hs_cont, hs_sec, hs_disj, hs_cov⟩ := hloc b.1 b.2
    let Nb : Set B := Subtype.val ⁻¹' N
    have hNb_open : IsOpen Nb := hNo.preimage continuous_subtype_val
    have hbNb : b ∈ Nb := hbN
    have hpre_open : IsOpen (pE ⁻¹' Nb) := hNb_open.preimage hpE_cont
    have hex_unique : ∀ (y : pE ⁻¹' Nb), ∃! l : Fin μ, (y.1.1 : Y) = s l (p y.1.1) := by
      intro y
      have hy_mem : y.1.1 ∈ V_B ∩ p ⁻¹' N := ⟨y.1.2, y.2⟩
      rw [hs_cov, Set.mem_iUnion] at hy_mem
      obtain ⟨l, u, huN, hul⟩ := hy_mem
      have hu_eq : u = p y.1.1 := by
        have hpu := (hs_sec l u huN).2
        rw [← hul, hpu]
      refine ⟨l, ?_, ?_⟩
      · dsimp only; rw [← hu_eq, hul]
      · intro l' hl'
        by_contra hne
        have hp_in_N : p y.1.1 ∈ N := y.2
        exact hs_disj l' l hne _ hp_in_N (hl'.symm.trans (by rw [← hu_eq, hul]))
    classical
    let idx : (pE ⁻¹' Nb) → Fin μ := fun y => Classical.choose (hex_unique y)
    have hidx_eq : ∀ y : pE ⁻¹' Nb, (y.1.1 : Y) = s (idx y) (p y.1.1) := fun y =>
      (Classical.choose_spec (hex_unique y)).1
    have hidx_unique : ∀ (y : pE ⁻¹' Nb) (l : Fin μ),
        (y.1.1 : Y) = s l (p y.1.1) → l = idx y := fun y l hl =>
      (Classical.choose_spec (hex_unique y)).2 l hl
    have hidx_cont : Continuous idx := by
      rw [continuous_def]
      intro S _
      have hpre_S : idx ⁻¹' S = ⋃ l ∈ S, idx ⁻¹' {l} := by
        ext y
        simp
      rw [hpre_S]
      refine isOpen_biUnion fun l₀ _ => ?_
      rw [isOpen_iff_mem_nhds]
      intro y hy
      change idx y = l₀ at hy
      have hxN : p y.1.1 ∈ N := y.2
      have hsep : ∀ l : Fin μ, l ≠ l₀ →
          ∃ W₁ W₂ : Set Y, IsOpen W₁ ∧ IsOpen W₂ ∧
            s l₀ (p y.1.1) ∈ W₁ ∧ s l (p y.1.1) ∈ W₂ ∧ Disjoint W₁ W₂ := by
        intro l hl
        exact t2_separation (hs_disj l₀ l hl.symm _ hxN)
      choose W₁ W₂ hW₁o hW₂o hmem₁ hmem₂ hWdisj using hsep
      have hN_l : ∀ l : Fin μ, ∀ hl : l ≠ l₀,
          ∃ Nl : Set Z, Nl ∈ 𝓝 (p y.1.1) ∧ IsOpen Nl ∧ Nl ⊆ N ∧
            ∀ u ∈ Nl, s l u ∈ W₂ l hl := by
        intro l hl
        have hnhd : N ∩ s l ⁻¹' W₂ l hl ∈ 𝓝[N] (p y.1.1) :=
          Filter.inter_mem self_mem_nhdsWithin
            (((hs_cont l).continuousWithinAt hxN).preimage_mem_nhdsWithin
              ((hW₂o l hl).mem_nhds (hmem₂ l hl)))
        rw [nhdsWithin_eq_nhds.mpr (hNo.mem_nhds hxN)] at hnhd
        obtain ⟨Nl, hNl_sub, hNl_o, hNl_mem⟩ := mem_nhds_iff.mp hnhd
        exact ⟨Nl, hNl_o.mem_nhds hNl_mem, hNl_o, hNl_sub.trans Set.inter_subset_left,
          fun u hu => (hNl_sub hu).2⟩
      let N' : Set Z := N ∩ ⋂ (l : Fin μ) (hl : l ≠ l₀),
        (Classical.choose (hN_l l hl))
      let W' : Set Y := ⋂ (l : Fin μ) (hl : l ≠ l₀), W₁ l hl
      have hN'o : IsOpen N' :=
        hNo.inter (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun hl =>
          (Classical.choose_spec (hN_l l hl)).2.1)
      have hW'o : IsOpen W' :=
        isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun hl => hW₁o l hl
      have hy_W' : y.1.1 ∈ W' := by
        simp only [W', Set.mem_iInter]
        intro l hl
        rw [hidx_eq y, hy]
        exact hmem₁ l hl
      have hpy_N' : p y.1.1 ∈ N' := by
        refine ⟨hxN, Set.mem_iInter.mpr fun l => Set.mem_iInter.mpr fun hl => ?_⟩
        exact mem_of_mem_nhds (Classical.choose_spec (hN_l l hl)).1
      let U_y : Set (pE ⁻¹' Nb) :=
        {y' | y'.1.1 ∈ W' ∧ p y'.1.1 ∈ N'}
      have hU_y_open : IsOpen U_y :=
        (hW'o.preimage (continuous_subtype_val.comp continuous_subtype_val)).inter
          (hN'o.preimage (continuous_subtype_val.comp (hpE_cont.comp continuous_subtype_val)))
      refine Filter.mem_of_superset (hU_y_open.mem_nhds ⟨hy_W', hpy_N'⟩) ?_
      intro y' ⟨hy'W', hpy'N'⟩
      change idx y' = l₀
      symm
      apply hidx_unique y' l₀
      have hy'_mem : y'.1.1 ∈ V_B ∩ p ⁻¹' N := ⟨y'.1.2, y'.2⟩
      rw [hs_cov, Set.mem_iUnion] at hy'_mem
      obtain ⟨l', u', hu'N, hu'l'⟩ := hy'_mem
      have hu'_eq : u' = p y'.1.1 := by rw [← hu'l', (hs_sec l' u' hu'N).2]
      have hl'_eq : l' = l₀ := by
        by_contra hl'_ne
        have h1 : y'.1.1 ∈ W₁ l' hl'_ne := (Set.mem_iInter.mp (Set.mem_iInter.mp hy'W' l') hl'_ne)
        have hN'_l' := Set.mem_iInter.mp (Set.mem_iInter.mp hpy'N'.2 l') hl'_ne
        have h2 : s l' (p y'.1.1) ∈ W₂ l' hl'_ne :=
          (Classical.choose_spec (hN_l l' hl'_ne)).2.2.2 _ hN'_l'
        have hy'eq : y'.1.1 = s l' (p y'.1.1) := by rw [← hu'_eq, hu'l']
        rw [← hy'eq] at h2
        exact (hWdisj l' hl'_ne).le_bot ⟨h1, h2⟩
      rw [← hu'_eq, ← hl'_eq, hu'l']
    let H : (pE ⁻¹' Nb) ≃ₜ Nb × Fin μ :=
      { toFun := fun y => (⟨pE y.1, y.2⟩, idx y)
        invFun := fun ul =>
          ⟨⟨s ul.2 ul.1.1.1, (hs_sec ul.2 ul.1.1.1 ul.1.2).1⟩,
            by
              change p (s ul.2 ul.1.1.1) ∈ N
              rw [(hs_sec ul.2 ul.1.1.1 ul.1.2).2]
              exact ul.1.2⟩
        left_inv := fun y => by
          apply Subtype.ext
          apply Subtype.ext
          exact (hidx_eq y).symm
        right_inv := fun ⟨⟨⟨u, huB⟩, huN⟩, l⟩ => by
          have hp_eq : p (s l u) = u := (hs_sec l u huN).2
          have hfirst : (⟨pE ⟨s l u, (hs_sec l u huN).1⟩, by
              change p (s l u) ∈ N; rw [hp_eq]; exact huN⟩ : Nb) = ⟨⟨u, huB⟩, huN⟩ := by
            apply Subtype.ext
            apply Subtype.ext
            exact hp_eq
          apply Prod.ext hfirst
          symm
          apply hidx_unique
          change s l u = s l (p (s l u))
          rw [hp_eq]
        continuous_toFun :=
          Continuous.prodMk (Continuous.subtype_mk (hpE_cont.comp continuous_subtype_val) _) hidx_cont
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          have hsub : Continuous (fun ul : Nb × Fin μ => s ul.2 ul.1.1.1) := by
            rw [continuous_iff_continuousAt]
            intro ⟨u_sub, l⟩
            let S_nhd : Set (Nb × Fin μ) := (Set.univ : Set Nb) ×ˢ ({l} : Set (Fin μ))
            have hS_open : IsOpen S_nhd := isOpen_univ.prod (isOpen_discrete {l})
            have hnhd : S_nhd ∈ 𝓝 (u_sub, l) := hS_open.mem_nhds ⟨trivial, rfl⟩
            have hcont_l : Continuous (fun q : Nb × Fin μ => s l q.1.1.1) := by
              have hcl : Continuous (N.domRestrict (s l)) :=
                continuousOn_iff_continuous_domRestrict.mp (hs_cont l)
              have hmap : Continuous (fun q : Nb × Fin μ => (⟨q.1.1.1, q.1.2⟩ : N)) :=
                Continuous.subtype_mk
                  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)) _
              exact hcl.comp hmap
            have hcongr : (fun q : Nb × Fin μ => s q.2 q.1.1.1) =ᶠ[𝓝 (u_sub, l)]
                (fun q : Nb × Fin μ => s l q.1.1.1) := by
              refine Filter.eventuallyEq_of_mem hnhd fun q hq => ?_
              have hql : q.2 = l := by simpa [S_nhd] using hq
              rw [hql]
            exact hcont_l.continuousAt.congr hcongr.symm
          exact hsub }
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage
      ⟨inferInstance, Nb, hbNb, hNb_open, hpre_open, H, fun _ => rfl⟩
  refine ⟨hcov, fun b => ?_⟩
  obtain ⟨N, _, hbN, _, s, _, hs_sec, hs_disj, hs_cov⟩ := hloc b.1 b.2
  let fibMap : Fin μ → (pE ⁻¹' {b}) := fun l =>
    ⟨⟨s l b.1, (hs_sec l b.1 hbN).1⟩, Subtype.ext (hs_sec l b.1 hbN).2⟩
  have hfib_bij : Function.Bijective fibMap := by
    constructor
    · intro l₁ l₂ heq
      by_contra hne
      exact hs_disj l₁ l₂ hne b.1 hbN (congrArg (fun x => x.1.1) heq)
    · intro ⟨⟨y, hyV⟩, hyb⟩
      have hy_mem : y ∈ V_B ∩ p ⁻¹' N := ⟨hyV, by
        have hpy : p y = b.1 := congrArg Subtype.val hyb
        simpa [hpy] using hbN⟩
      rw [hs_cov, Set.mem_iUnion] at hy_mem
      obtain ⟨l, u, huN, hul⟩ := hy_mem
      have hu_eq : u = b.1 := by
        have hpy : p y = b.1 := congrArg Subtype.val hyb
        rw [← hpy, ← hul, (hs_sec l u huN).2]
      exact ⟨l, Subtype.ext (Subtype.ext (by dsimp [fibMap]; rw [← hu_eq, hul]))⟩
  have : Fintype (pE ⁻¹' {b}) := Fintype.ofEquiv (Fin μ) (Equiv.ofBijective fibMap hfib_bij)
  refine ⟨Set.toFinite _, ?_⟩
  rw [Nat.card_congr (Equiv.ofBijective fibMap hfib_bij).symm, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end Catlin.Standard.AnalyticGeometry.CoveringPunctured
