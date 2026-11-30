import Mathlib
import Catlin.C87.W6a.Setting

/-!
# Catlin.Standard.AnalyticGeometry.W4AnalyticIntersection

Supporting infrastructure for `found:W4-analytic-intersection` (`Catlin.Cited.w4AnalyticIntersection`)
and its downstream user `c84:aux:W4-main-4` (`Catlin.C84.W4.main4`):

* Embedded complex submanifolds `IsComplexManifoldAt q X z₀` represent analytic germs at `z₀`,
  and their intersections with complex affine subspaces `{z | z - z₀ ∈ V_S}` represent nonempty
  analytic germs at `z₀`.
* Biholomorphic images of linear subspaces (and specifically the tail coordinate subspace
  `tailSubspace n q = {w : ℂⁿ | ∀ i, i < n - q → w i = 0}`) are embedded complex submanifolds.
* Extraction of `d ≥ k` with `V.HasDimNear d` from `(k : WithBot ℕ) ≤ V.dimWithBot`.
* Rescaling of holomorphic curves between germ representatives on the unit disc `disc 1`,
  and lifting holomorphic curves through injective linear embeddings `z₀ + ι w` and local
  biholomorphisms `G`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6

namespace Catlin.Standard.AnalyticGeometry.W4AnalyticIntersection

/-! ### 1. Analyticity of embedded complex submanifolds and affine intersections -/

/-- Any embedded complex submanifold near `z₀` (`IsComplexManifoldAt q X z₀`) defines a
complex-analytic germ at `z₀` (`SetGerm.IsAnalyticGerm`). -/
theorem isAnalyticGerm_of_isComplexManifoldAt {n q : ℕ} {X : Set (Cn n)} {z₀ : Cn n}
    (hX : IsComplexManifoldAt q X z₀) :
    (SetGerm.ofSet X : SetGerm n z₀).IsAnalyticGerm := by
  obtain ⟨hz₀X, W, O, φ, ψ, hWo, hz₀W, hOo, hφ, hψ, himg, hleft⟩ := hX
  have hz₀_im : z₀ ∈ φ '' O := himg ▸ ⟨hz₀X, hz₀W⟩
  obtain ⟨u₀, hu₀O, hu₀_eq⟩ := hz₀_im
  let W' : Set (Cn n) := W ∩ ψ ⁻¹' O
  have hW'o : IsOpen W' := hψ.continuousOn.isOpen_inter_preimage hWo hOo
  have hz₀W' : z₀ ∈ W' := ⟨hz₀W, by simpa [Set.mem_preimage, ← hu₀_eq, hleft u₀ hu₀O] using hu₀O⟩
  have hψ_diff : DifferentiableOn ℂ ψ W' := hψ.mono Set.inter_subset_left
  have hφψ_diff : DifferentiableOn ℂ (φ ∘ ψ) W' :=
    hφ.comp hψ_diff (fun _ hz => hz.2)
  let projCoord : Fin n → Cn n →L[ℂ] ℂ := fun i => EuclideanSpace.proj i
  have hf_diff : ∀ i : Fin n, DifferentiableOn ℂ (fun z => φ (ψ z) i - z i) W' := by
    intro i
    exact ((projCoord i).differentiable.comp_differentiableOn hφψ_diff).sub
      (projCoord i).differentiable.differentiableOn
  have hXW'_eq : (X ∩ W') ∩ W' = {z ∈ W' | ∀ i : Fin n, φ (ψ z) i - z i = 0} := by
    ext z
    constructor
    · rintro ⟨⟨hzX, hzW'⟩, _⟩
      refine ⟨hzW', fun i => ?_⟩
      have hz_im : z ∈ φ '' O := himg ▸ ⟨hzX, hzW'.1⟩
      obtain ⟨u, huO, hu_eq⟩ := hz_im
      have hψz : ψ z = u := by rw [← hu_eq, hleft u huO]
      simp [hψz, hu_eq]
    · rintro ⟨hzW', hz0⟩
      have hφψz : φ (ψ z) = z := by
        apply Cn.ext
        intro i
        exact sub_eq_zero.mp (hz0 i)
      have hz_im : z ∈ φ '' O := ⟨ψ z, hzW'.2, hφψz⟩
      have hzXW : z ∈ X ∩ W := himg ▸ hz_im
      exact ⟨⟨hzXW.1, hzW'⟩, hzW'⟩
  have hAnalytic : IsAnalyticSet W' (X ∩ W') :=
    ⟨hW'o, Set.inter_subset_right, fun _ hp =>
      ⟨W', hW'o, hp, Set.Subset.rfl, n, fun i z => φ (ψ z) i - z i, hf_diff, hXW'_eq⟩⟩
  refine ⟨W', X ∩ W', hz₀W', hAnalytic, ?_⟩
  rw [SetGerm.ofSet_eq_iff_nhd]
  refine ⟨W', hW'o, hz₀W', ?_⟩
  simp [Set.inter_assoc]

/-- Any complex affine subspace `{z : ℂⁿ | z - z₀ ∈ V_S}` defines an analytic germ at `z₀`. -/
theorem isAnalyticGerm_affineSubspace {n : ℕ} (z₀ : Cn n) (V_S : Submodule ℂ (Cn n)) :
    (SetGerm.ofSet {z : Cn n | z - z₀ ∈ V_S} : SetGerm n z₀).IsAnalyticGerm := by
  rw [← SetGerm.isAnalyticGerm_subBase_iff, SetGerm.subBase_ofSet]
  simpa using SetGerm.isAnalyticGerm_submodule V_S

/-- The intersection of an embedded complex submanifold near `z₀` with a complex affine subspace
through `z₀` defines a nonempty analytic germ at `z₀`. -/
theorem isAnalyticGerm_inter_affine_of_isComplexManifoldAt {n q : ℕ}
    {X : Set (Cn n)} {z₀ : Cn n} (hX : IsComplexManifoldAt q X z₀)
    (V_S : Submodule ℂ (Cn n)) :
    let S : Set (Cn n) := {z : Cn n | z - z₀ ∈ V_S}
    (SetGerm.ofSet (X ∩ S) : SetGerm n z₀).IsAnalyticGerm ∧
    (SetGerm.ofSet (X ∩ S) : SetGerm n z₀) ≠ ⊥ := by
  intro S
  refine ⟨?_, ?_⟩
  · rw [SetGerm.ofSet_inter]
    exact (isAnalyticGerm_of_isComplexManifoldAt hX).inf (isAnalyticGerm_affineSubspace z₀ V_S)
  · intro hbot
    change (SetGerm.ofSet (X ∩ S) : SetGerm n z₀) = SetGerm.ofSet ∅ at hbot
    rw [SetGerm.ofSet_eq_iff] at hbot
    have hz₀_mem : z₀ ∈ X ∩ S := ⟨hX.1, by simp [S]⟩
    exact Eq.mp hbot.self_of_nhds hz₀_mem

/-! ### 2. Biholomorphic images of linear subspaces and tail coordinate subspaces -/

/-- The image `G(P ∩ V)` of a `q`-dimensional complex linear subspace `P ≤ ℂⁿ` under a
biholomorphism `G : V → V'` with `0 ∈ V` and `G 0 = z₀` is an embedded `q`-dimensional complex
submanifold at `z₀` (`IsComplexManifoldAt q _ z₀`). -/
theorem isComplexManifoldAt_biholomorph_image {n q : ℕ} {G : Cn n → Cn n}
    {V V' : Set (Cn n)} {z₀ : Cn n} (hBi : IsBiholomorphOn G V V')
    (h0V : (0 : Cn n) ∈ V) (hG0 : G 0 = z₀)
    (P : Submodule ℂ (Cn n)) (hPq : Module.finrank ℂ P = q) :
    IsComplexManifoldAt q (G '' ((P : Set (Cn n)) ∩ V)) z₀ := by
  obtain ⟨hVo, hV'o, hG, hMapsG, Ψ, hΨ, _, hLeft, _⟩ := hBi
  have hequiv : Cn q ≃ₗ[ℂ] P :=
    (LinearEquiv.ofFinrankEq P (Cn q) (by simp [Cn, hPq])).symm
  let eL : Cn q ≃L[ℂ] P := hequiv.toContinuousLinearEquiv
  let embL : Cn q →L[ℂ] Cn n := P.subtypeL.comp eL.toContinuousLinearMap
  have hemb_inj : Function.Injective embL.toLinearMap :=
    Subtype.val_injective.comp eL.injective
  obtain ⟨retrLin, hretr⟩ := LinearMap.exists_leftInverse_of_injective embL.toLinearMap
    (LinearMap.ker_eq_bot.mpr hemb_inj)
  let retrL : Cn n →L[ℂ] Cn q := retrLin.toContinuousLinearMap
  have hretr_apply : ∀ u : Cn q, retrL (embL u) = u := fun u =>
    LinearMap.congr_fun hretr u
  let O : Set (Cn q) := embL ⁻¹' V
  have hOo : IsOpen O := hVo.preimage embL.continuous
  let φ : Cn q → Cn n := fun u => G (embL u)
  let ψ : Cn n → Cn q := fun z => retrL (Ψ z)
  have hφ : DifferentiableOn ℂ φ O :=
    hG.comp embL.differentiable.differentiableOn (fun _ hu => hu)
  have hψ : DifferentiableOn ℂ ψ V' :=
    retrL.differentiable.comp_differentiableOn hΨ
  have hz₀_mem : z₀ ∈ G '' ((P : Set (Cn n)) ∩ V) :=
    ⟨0, ⟨P.zero_mem, h0V⟩, hG0⟩
  have himg : φ '' O = (G '' ((P : Set (Cn n)) ∩ V)) ∩ V' := by
    ext z
    constructor
    · rintro ⟨u, huO, rfl⟩
      refine ⟨⟨embL u, ⟨(eL u).2, huO⟩, rfl⟩, hMapsG huO⟩
    · rintro ⟨⟨w, ⟨hwP, hwV⟩, rfl⟩, _⟩
      let u : Cn q := eL.symm ⟨w, hwP⟩
      have hu_eq : embL u = w := by simp [embL, u]
      refine ⟨u, ?_, by simp [φ, hu_eq]⟩
      change embL u ∈ V
      rw [hu_eq]
      exact hwV
  have hleft_inv : ∀ u ∈ O, ψ (φ u) = u := by
    intro u huO
    change retrL (Ψ (G (embL u))) = u
    rw [hLeft (embL u) huO, hretr_apply u]
  exact ⟨hz₀_mem, V', O, φ, ψ, hV'o, hG0 ▸ hMapsG h0V, hOo, hφ, hψ, himg, hleft_inv⟩

/-- Tail coordinate subspace `P = {w ∈ ℂⁿ : w_0 = … = w_{n-q-1} = 0}` (`w_1 = … = w_{n-q} = 0`
in 1-based indexing of `c84:aux:W4-main-4`). -/
def tailSubspace (n q : ℕ) : Submodule ℂ (Cn n) where
  carrier := {w : Cn n | ∀ i : Fin n, i.val < n - q → w i = 0}
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c {a} ha i hi := by simp [ha i hi]

@[simp] theorem mem_tailSubspace_iff {n q : ℕ} {w : Cn n} :
    w ∈ tailSubspace n q ↔ ∀ i : Fin n, i.val < n - q → w i = 0 := Iff.rfl

/-- Canonical embedding `ζ ↦ (0, ζ)` from `ℂ^q` onto `tailSubspace n q` for `q ≤ n`. -/
noncomputable def tailEquiv {n q : ℕ} (hq : q ≤ n) : Cn q ≃ₗ[ℂ] tailSubspace n q where
  toFun ζ :=
    ⟨Cn.mk fun i => if h : n - q ≤ i.val then ζ ⟨i.val - (n - q), by omega⟩ else 0,
      fun i hi => by
        have hnot : ¬ (n - q ≤ i.val) := not_le.mpr hi
        simp [hnot]⟩
  invFun w := Cn.mk fun j => w.1 ⟨(n - q) + j.val, by omega⟩
  map_add' ζ₁ ζ₂ := by
    apply Subtype.ext
    apply Cn.ext
    intro i
    change (if h : n - q ≤ i.val then (ζ₁ + ζ₂) ⟨i.val - (n - q), by omega⟩ else 0) =
      (if h : n - q ≤ i.val then ζ₁ ⟨i.val - (n - q), by omega⟩ else 0) +
      (if h : n - q ≤ i.val then ζ₂ ⟨i.val - (n - q), by omega⟩ else 0)
    split_ifs with h
    · simp
    · simp
  map_smul' c ζ := by
    apply Subtype.ext
    apply Cn.ext
    intro i
    change (if h : n - q ≤ i.val then (c • ζ) ⟨i.val - (n - q), by omega⟩ else 0) =
      c * (if h : n - q ≤ i.val then ζ ⟨i.val - (n - q), by omega⟩ else 0)
    split_ifs with h
    · simp
    · simp
  left_inv ζ := by
    apply Cn.ext
    intro j
    change (if h : n - q ≤ (n - q) + j.val then ζ ⟨(n - q) + j.val - (n - q), by omega⟩ else 0) =
      ζ j
    split_ifs with h
    · exact congrArg ζ (Fin.ext (by dsimp; omega))
    · exfalso; omega
  right_inv w := by
    apply Subtype.ext
    apply Cn.ext
    intro i
    change (if h : n - q ≤ i.val then w.1 ⟨(n - q) + (i.val - (n - q)), by omega⟩ else 0) = w.1 i
    split_ifs with h
    · exact congrArg w.1 (Fin.ext (by dsimp; omega))
    · have hlt : i.val < n - q := Nat.lt_of_not_le h
      exact (w.2 i hlt).symm

@[simp] theorem tailEquiv_apply_ge {n q : ℕ} (hq : q ≤ n) (ζ : Cn q) (j : Fin q) :
    ((tailEquiv hq ζ : Cn n)) ⟨(n - q) + j.val, by omega⟩ = ζ j := by
  change (if h : n - q ≤ (n - q) + j.val then ζ ⟨(n - q) + j.val - (n - q), by omega⟩ else 0) =
    ζ j
  split_ifs with h
  · exact congrArg ζ (Fin.ext (by dsimp; omega))
  · exfalso; omega

@[simp] theorem tailEquiv_apply_lt {n q : ℕ} (hq : q ≤ n) (ζ : Cn q) {i : Fin n}
    (hi : i.val < n - q) :
    ((tailEquiv hq ζ : Cn n)) i = 0 :=
  (tailEquiv hq ζ).2 i hi

theorem tailEquiv_symm_apply {n q : ℕ} (hq : q ≤ n) (w : tailSubspace n q) (j : Fin q) :
    (tailEquiv hq).symm w j = w.1 ⟨(n - q) + j.val, by omega⟩ := rfl

theorem finrank_tailSubspace {n q : ℕ} (hq : q ≤ n) :
    Module.finrank ℂ (tailSubspace n q) = q := by
  rw [(tailEquiv hq).symm.finrank_eq]
  simp [Cn]

/-- For `q ≤ n`, the biholomorphic image `G((tailSubspace n q) ∩ V)` is an embedded
`q`-dimensional complex submanifold at `z₀ = G 0`. -/
theorem isComplexManifoldAt_tailSubspace_biholomorph_image {n q : ℕ} (hq : q ≤ n)
    {G : Cn n → Cn n} {V V' : Set (Cn n)} {z₀ : Cn n} (hBi : IsBiholomorphOn G V V')
    (h0V : (0 : Cn n) ∈ V) (hG0 : G 0 = z₀) :
    IsComplexManifoldAt q (G '' ((tailSubspace n q : Set (Cn n)) ∩ V)) z₀ :=
  isComplexManifoldAt_biholomorph_image hBi h0V hG0 (tailSubspace n q) (finrank_tailSubspace hq)

/-! ### 3. Dimension witnesses, curve rescaling, and curve lifting -/

/-- If `((k : ℕ) : WithBot ℕ) ≤ V.dimWithBot`, then `V.HasDimNear d` holds for some `k ≤ d ≤ n`. -/
theorem exists_hasDimNear_of_coe_le_dimWithBot {n k : ℕ} {z₀ : Cn n} {V : SetGerm n z₀}
    (h : ((k : ℕ) : WithBot ℕ) ≤ V.dimWithBot) :
    ∃ d : ℕ, k ≤ d ∧ d ≤ n ∧ V.HasDimNear d := by
  let S_nat : Set ℕ := {d : ℕ | V.HasDimNear d}
  let S_wb : Set (WithBot ℕ) := (fun d : ℕ => (d : WithBot ℕ)) '' S_nat
  have hS_ne : S_wb.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hbot : V.dimWithBot = ⊥ := by simp [SetGerm.dimWithBot, S_wb, S_nat, hemp]
    rw [hbot] at h
    exact not_le_of_gt (WithBot.bot_lt_coe k) h
  have hS_fin : S_wb.Finite := by
    have hnat_sub : S_nat ⊆ Set.Iic n := fun d hd => hd.le_ambient
    exact ((Set.finite_Iic n).subset hnat_sub).image _
  have hF_ne : hS_fin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hS_ne
    exact ⟨x, hS_fin.mem_toFinset.mpr hx⟩
  let m : WithBot ℕ := hS_fin.toFinset.max' hF_ne
  have hm_mem : m ∈ S_wb := hS_fin.mem_toFinset.mp (Finset.max'_mem _ hF_ne)
  have hm_ub : ∀ x ∈ S_wb, x ≤ m := fun x hx =>
    Finset.le_max' _ x (hS_fin.mem_toFinset.mpr hx)
  have hsup_eq : V.dimWithBot = m := by
    change sSup S_wb = m
    exact le_antisymm (csSup_le hS_ne hm_ub) (le_csSup hS_fin.bddAbove hm_mem)
  obtain ⟨d, hd, hdm⟩ := hm_mem
  have hd_eq : (d : WithBot ℕ) = V.dimWithBot := hdm.trans hsup_eq.symm
  have hkd : k ≤ d := WithBot.coe_le_coe.mp (le_trans h (le_of_eq hd_eq.symm))
  exact ⟨d, hkd, hd.le_ambient, hd⟩

/-- Rescale a nonconstant holomorphic curve `γ₀ : disc δ → Z₀` (`γ₀ 0 = z₀`) onto `disc 1`
landing in any germ-equivalent representative `Z` (`Z =ᶠ[𝓝 z₀] Z₀`). -/
theorem curve_rescale_unit_disc {n : ℕ} {z₀ : Cn n} {Z Z₀ : Set (Cn n)} {δ : ℝ}
    (hδ : 0 < δ) (hZ : Z =ᶠ[𝓝 z₀] Z₀) {γ₀ : ℂ → Cn n}
    (hγ₀_diff : DifferentiableOn ℂ γ₀ (disc δ)) (hγ₀_0 : γ₀ 0 = z₀)
    (hγ₀_nc : ¬ (γ₀ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀))
    (hγ₀_mem : ∀ t ∈ disc δ, γ₀ t ∈ Z₀) :
    ∃ γ : ℂ → Cn n,
      DifferentiableOn ℂ γ (disc 1) ∧
      γ 0 = z₀ ∧
      ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀) ∧
      (∃ t ∈ disc 1, γ t ≠ z₀) ∧
      ∀ t ∈ disc 1, γ t ∈ Z := by
  have hZ_nhd : ∀ᶠ z in 𝓝 z₀, z ∈ Z ↔ z ∈ Z₀ := hZ.mono fun _ hz => hz.to_iff
  obtain ⟨U, hU_mem, hU_iff⟩ := Filter.eventually_iff_exists_mem.mp hZ_nhd
  obtain ⟨V, hVU, hVo, hz₀V⟩ := mem_nhds_iff.mp hU_mem
  have hcont0 : ContinuousAt γ₀ 0 :=
    (hγ₀_diff.differentiableAt ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ))).continuousAt
  have hpre : ∀ᶠ t in 𝓝 (0 : ℂ), γ₀ t ∈ V :=
    hcont0.preimage_mem_nhds (hVo.mem_nhds (hγ₀_0.symm ▸ hz₀V))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let ρ : ℝ := min δ r
  have hρ_pos : 0 < ρ := lt_min hδ hr_pos
  have hρ_le_δ : ρ ≤ δ := min_le_left δ r
  have hρ_le_r : ρ ≤ r := min_le_right δ r
  let scale : ℂ → ℂ := fun t => (ρ : ℂ) * t
  let γ : ℂ → Cn n := fun t => γ₀ (scale t)
  have hscale_maps : Set.MapsTo scale (disc 1) (disc δ) := by
    intro t ht
    have ht1 : ‖t‖ < 1 := by simpa [disc, dist_zero_right] using Metric.mem_ball.mp ht
    show scale t ∈ Metric.ball (0 : ℂ) δ
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(ρ : ℂ) * t‖ < δ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    calc ρ * ‖t‖ < ρ * 1 := mul_lt_mul_of_pos_left ht1 hρ_pos
      _ = ρ := mul_one ρ
      _ ≤ δ := hρ_le_δ
  have hscale_diff : DifferentiableOn ℂ scale (disc 1) :=
    ((differentiable_const (ρ : ℂ)).mul differentiable_id).differentiableOn
  have hγ_diff : DifferentiableOn ℂ γ (disc 1) := hγ₀_diff.comp hscale_diff hscale_maps
  have hγ_0 : γ 0 = z₀ := by simp [γ, scale, hγ₀_0]
  have hγ_nc : ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀) := by
    intro hconst
    apply hγ₀_nc
    let unscale : ℂ → ℂ := fun u => (ρ : ℂ)⁻¹ * u
    have hunscale_tend : Filter.Tendsto unscale (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      have hc : Continuous unscale := continuous_const.mul continuous_id
      simpa [unscale] using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    refine (hunscale_tend.eventually hconst).mono fun u hu => ?_
    have hsu : scale (unscale u) = u := by
      dsimp [scale, unscale]
      field_simp [hρC]
    simpa [γ, hsu] using hu
  have hγ_ex : ∃ t ∈ disc 1, γ t ≠ z₀ := by
    by_contra hall
    push Not at hall
    exact hγ_nc (Filter.eventually_of_mem ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos)) hall)
  have hγ_mem : ∀ t ∈ disc 1, γ t ∈ Z := by
    intro t ht
    have ht1 : ‖t‖ < 1 := by simpa [disc, dist_zero_right] using Metric.mem_ball.mp ht
    have hst_r : scale t ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖(ρ : ℂ) * t‖ < r
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      calc ρ * ‖t‖ < ρ * 1 := mul_lt_mul_of_pos_left ht1 hρ_pos
        _ = ρ := mul_one ρ
        _ ≤ r := hρ_le_r
    have hV : γ₀ (scale t) ∈ V := hr_sub hst_r
    have hZ₀ : γ₀ (scale t) ∈ Z₀ := hγ₀_mem (scale t) (hscale_maps ht)
    exact (hU_iff (γ₀ (scale t)) (hVU hV)).mpr hZ₀
  exact ⟨γ, hγ_diff, hγ_0, hγ_nc, hγ_ex, hγ_mem⟩

/-- Lift a nonconstant holomorphic curve `γ : disc 1 → z₀ + ι(ℂ^s)` through an injective
`ℂ`-linear map `ι : ℂ^s →ₗ[ℂ] ℂⁿ` to a nonconstant holomorphic curve `γ̂ : disc 1 → ℂ^s`
with `γ̂ 0 = 0` and `γ t = z₀ + ι (γ̂ t)` on `disc 1`. -/
theorem lift_curve_affine_injective {n s : ℕ} {z₀ : Cn n} (ι : Cn s →ₗ[ℂ] Cn n)
    (hι : Function.Injective ι) {γ : ℂ → Cn n}
    (hγ_diff : DifferentiableOn ℂ γ (disc 1)) (hγ_0 : γ 0 = z₀)
    (hγ_nc : ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀))
    (hγ_mem : ∀ t ∈ disc 1, γ t ∈ Set.range (fun w => z₀ + ι w)) :
    ∃ γhat : ℂ → Cn s,
      DifferentiableOn ℂ γhat (disc 1) ∧
      γhat 0 = 0 ∧
      ¬ (γhat =ᶠ[𝓝 (0 : ℂ)] 0) ∧
      ∀ t ∈ disc 1, γ t = z₀ + ι (γhat t) := by
  obtain ⟨retrLin, hretr⟩ := LinearMap.exists_leftInverse_of_injective ι (LinearMap.ker_eq_bot.mpr hι)
  let retr : Cn n →L[ℂ] Cn s := retrLin.toContinuousLinearMap
  have hretr_apply : ∀ w : Cn s, retr (ι w) = w := fun w => LinearMap.congr_fun hretr w
  let γhat : ℂ → Cn s := fun t => retr (γ t - z₀)
  have hdiff : DifferentiableOn ℂ γhat (disc 1) :=
    retr.differentiable.comp_differentiableOn (hγ_diff.sub (differentiableOn_const z₀))
  have h0 : γhat 0 = 0 := by simp [γhat, hγ_0]
  have hrep : ∀ t ∈ disc 1, γ t = z₀ + ι (γhat t) := by
    intro t ht
    obtain ⟨w, hw⟩ := hγ_mem t ht
    have hsub : γ t - z₀ = ι w := by rw [← hw]; simp
    have hval : γhat t = w := by dsimp [γhat]; rw [hsub, hretr_apply]
    rw [hval]
    exact hw.symm
  have hnc : ¬ (γhat =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro hzero
    apply hγ_nc
    have hdisc_nhd : disc 1 ∈ 𝓝 (0 : ℂ) := (isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos)
    refine ((Filter.eventually_mem_set.mpr hdisc_nhd).and hzero).mono fun t ⟨ht, hzt⟩ => ?_
    have hzt' : γhat t = 0 := hzt
    rw [hrep t ht, hzt', map_zero, add_zero]
  exact ⟨γhat, hdiff, h0, hnc, hrep⟩

/-- Lift a nonconstant holomorphic curve `γ : disc 1 → G(A ∩ V)` through a biholomorphism
`G : V → V'` (with inverse `Ψ : V' → V`, `0 ∈ V`, `G 0 = z₀`) to a nonconstant holomorphic
curve `η := Ψ ∘ γ : disc 1 → A ∩ V` with `η 0 = 0` and `G (η t) = γ t`. -/
theorem lift_curve_biholomorph_preimage {n : ℕ} {G : Cn n → Cn n} {V V' : Set (Cn n)}
    {z₀ : Cn n} (hBi : IsBiholomorphOn G V V') (h0V : (0 : Cn n) ∈ V) (hG0 : G 0 = z₀)
    (A : Set (Cn n)) {γ : ℂ → Cn n}
    (hγ_diff : DifferentiableOn ℂ γ (disc 1)) (hγ_0 : γ 0 = z₀)
    (hγ_nc : ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀))
    (hγ_mem : ∀ t ∈ disc 1, γ t ∈ G '' (A ∩ V)) :
    ∃ η : ℂ → Cn n,
      DifferentiableOn ℂ η (disc 1) ∧
      η 0 = 0 ∧
      ¬ (η =ᶠ[𝓝 (0 : ℂ)] 0) ∧
      ∀ t ∈ disc 1, η t ∈ A ∧ η t ∈ V ∧ G (η t) = γ t := by
  obtain ⟨_, _, _, hMapsG, Ψ, hΨ, _, hLeft, _⟩ := hBi
  let η : ℂ → Cn n := fun t => Ψ (γ t)
  have hMaps_γ : Set.MapsTo γ (disc 1) V' := by
    intro t ht
    obtain ⟨w, ⟨_, hwV⟩, hwG⟩ := hγ_mem t ht
    rw [← hwG]
    exact hMapsG hwV
  have hdiff : DifferentiableOn ℂ η (disc 1) := hΨ.comp hγ_diff hMaps_γ
  have h0 : η 0 = 0 := by
    change Ψ (γ 0) = 0
    rw [hγ_0, ← hG0, hLeft 0 h0V]
  have hmem : ∀ t ∈ disc 1, η t ∈ A ∧ η t ∈ V ∧ G (η t) = γ t := by
    intro t ht
    obtain ⟨w, ⟨hwA, hwV⟩, hwG⟩ := hγ_mem t ht
    have hη_eq : η t = w := by
      change Ψ (γ t) = w
      rw [← hwG, hLeft w hwV]
    rw [hη_eq]
    exact ⟨hwA, hwV, hwG⟩
  have hnc : ¬ (η =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro hzero
    apply hγ_nc
    have hdisc_nhd : disc 1 ∈ 𝓝 (0 : ℂ) := (isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos)
    refine ((Filter.eventually_mem_set.mpr hdisc_nhd).and hzero).mono fun t ⟨ht, hzt⟩ => ?_
    have hzt' : η t = 0 := hzt
    rw [← (hmem t ht).2.2, hzt', hG0]
  exact ⟨η, hdiff, h0, hnc, hmem⟩

end Catlin.Standard.AnalyticGeometry.W4AnalyticIntersection
