import Mathlib
import Catlin.Standard.AnalyticGeometry.CurveGerm
import Catlin.Standard.AnalyticGeometry.CoveringPunctured
import Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly
import Catlin.Standard.AnalyticGeometry.Germs.DimDrop
import Catlin.Standard.Holomorphic.RiemannExtension

/-!
# Catlin.Standard.AnalyticGeometry.Curve.IrredCurveCover

Linear coordinate isolation `C ⊓ L_1 = {0}`, discriminant zero isolation on punctured discs,
Vandermonde linear-form separation, analyticity of covering sheet closures, and connected
`μ`-sheeted punctured-disc covering for irreducible `1`-dimensional analytic germs at `0 ∈ ℂⁿ`.

Supporting infrastructure for `pf-p10-curve-cover` and `PuiseuxNorm`.

## Main declarations

* `swapCLE`, `swapCLE_isLocalBiholo`, `mapCLE_eq_comapGerm`: coordinate swaps as global
  biholomorphisms preserving analyticity, irreducibility, and dimension.
* `dimWithBot_ofSet_singleton_zero`, `eq_ofSet_singleton_zero_of_dimWithBot_eq_zero`,
  `one_le_ambient_of_dimWithBot_eq_one`, `exists_swapCLE_isolated_coordKernelLq`.
* `oneD_isolated_zero_near_zero`, `vandermonde_linear_forms_separate`,
  `component_union_zero_isAnalyticSet`.
* `irred_curve_connected_cover` (target of `pf-p10-curve-cover`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology BigOperators Polynomial
open Catlin Catlin.C87.W6 Catlin.Standard.Holomorphic
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.CoveringPunctured
open Catlin.Standard.AnalyticGeometry.CurveGerm
open Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly
open Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp
open Catlin.Standard.AnalyticGeometry.Germs.DimDrop

namespace Catlin.Standard.AnalyticGeometry.Curve.IrredCurveCover

/-! ### 1. Coordinate swaps, `mapCLE` invariance, and `0`-dimensional germs -/

private noncomputable def swapCLM {n : ℕ} (i j : Fin n) : Cn n →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk fun k => z (Equiv.swap i j k)
      map_add' := fun _ _ => by apply Cn.ext; intro k; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro k; simp }

/-- Coordinate swap `Cn n ≃L[ℂ] Cn n` swapping indices `i` and `j`. -/
noncomputable def swapCLE {n : ℕ} (i j : Fin n) : Cn n ≃L[ℂ] Cn n where
  toLinearEquiv :=
    { toFun := swapCLM i j
      invFun := swapCLM i j
      map_add' := (swapCLM i j).map_add
      map_smul' := (swapCLM i j).map_smul
      left_inv := fun z => by
        apply Cn.ext
        intro k
        simp [swapCLM]
      right_inv := fun z => by
        apply Cn.ext
        intro k
        simp [swapCLM] }
  continuous_toFun := (swapCLM i j).continuous
  continuous_invFun := (swapCLM i j).continuous

/-- Every continuous `ℂ`-linear equivalence `A : Cn n ≃L[ℂ] Cn n` gives a global local
biholomorphism at `0`. -/
theorem swapCLE_isLocalBiholo {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) :
    IsLocalBiholo n Set.univ Set.univ 0 0 A A.symm :=
  { isOpen_left := isOpen_univ
    isOpen_right := isOpen_univ
    mem_left := Set.mem_univ 0
    mem_right := Set.mem_univ 0
    holo_fwd := A.differentiable.differentiableOn
    holo_bwd := A.symm.differentiable.differentiableOn
    map_pt := map_zero A
    inv_pt := map_zero A.symm
    left_inv := Filter.Eventually.of_forall fun z => A.symm_apply_apply z
    right_inv := Filter.Eventually.of_forall fun z => A.apply_symm_apply z }

/-- Pushforward `V.mapCLE A` equals `comapGerm A.symm ... V`. -/
theorem mapCLE_eq_comapGerm {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    V.mapCLE A = comapGerm A.symm A.symm.continuous.continuousAt A.symm.map_zero V := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change SetGerm.ofSet (A '' X) = SetGerm.ofSet (A.symm ⁻¹' X)
    congr 1
    ext w
    exact ⟨fun ⟨x, hx, hAx⟩ => by rw [← hAx]; simpa using hx,
      fun hw => ⟨A.symm w, hw, A.apply_symm_apply w⟩⟩

private theorem comapGerm_inf {n : ℕ} {z₁ z₂ : Cn n} (Ψ : Cn n → Cn n)
    (hΨ_cont : ContinuousAt Ψ z₂) (hΨ_pt : Ψ z₂ = z₁) (V₁ V₂ : SetGerm n z₁) :
    comapGerm Ψ hΨ_cont hΨ_pt (V₁ ⊓ V₂) =
      comapGerm Ψ hΨ_cont hΨ_pt V₁ ⊓ comapGerm Ψ hΨ_cont hΨ_pt V₂ := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.ofSet (Ψ ⁻¹' (X₁ ∩ X₂)) = SetGerm.ofSet (Ψ ⁻¹' X₁ ∩ Ψ ⁻¹' X₂)
      rfl

/-- The singleton germ `{0}` at `0 ∈ ℂⁿ` has complex dimension `0`. -/
theorem dimWithBot_ofSet_singleton_zero (n : ℕ) :
    (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).dimWithBot = (0 : WithBot ℕ) := by
  have h : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by
    simp
  rw [h, SetGerm.dimWithBot_submodule, finrank_bot]
  rfl

/-- Any nonempty `0`-dimensional analytic germ at `0 ∈ ℂⁿ` equals `SetGerm.ofSet {0}`. -/
theorem eq_ofSet_singleton_zero_of_dimWithBot_eq_zero {n : ℕ} {W : SetGerm0 n}
    (hW : W.IsAnalyticGerm) (hW_ne : W ≠ ⊥) (hW_dim : W.dimWithBot = (0 : WithBot ℕ)) :
    W = SetGerm.ofSet {(0 : Cn n)} := by
  have h0le : SetGerm.ofSet {(0 : Cn n)} ≤ W := mem_base_ofSet_singleton_le hW hW_ne
  have h0_ana : (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).IsAnalyticGerm := by
    have h : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by simp
    rw [h]
    exact SetGerm.isAnalyticGerm_submodule ⊥
  obtain ⟨hfin, hsup, _, _⟩ := analyticGerms_core_decomp_std W hW
  refine le_antisymm ?_ h0le
  rw [hsup]
  refine Finset.sup_le fun U hU => ?_
  have hUcomp : U ∈ W.irredComponents := hfin.mem_toFinset.mp hU
  have h0_le_U : SetGerm.ofSet {(0 : Cn n)} ≤ U :=
    mem_base_ofSet_singleton_le hUcomp.1.1 hUcomp.1.2.1
  have hU_le_0 : U ≤ SetGerm.ofSet {(0 : Cn n)} := by
    by_contra hnot
    have hlt : SetGerm.ofSet {(0 : Cn n)} < U :=
      lt_of_le_not_ge h0_le_U hnot
    have hdim_lt : (0 : WithBot ℕ) < U.dimWithBot := by
      rw [← dimWithBot_ofSet_singleton_zero n]
      exact analyticGerms_core_dimDrop_std hUcomp.1 h0_ana hlt
    have hdim_le : U.dimWithBot ≤ (0 : WithBot ℕ) := by
      rw [← hW_dim]
      exact dimWithBot_mono_of_isAnalyticGerm hUcomp.1.1 hW hUcomp.2.1
    exact not_lt_of_ge hdim_le hdim_lt
  exact hU_le_0

/-- Any `1`-dimensional analytic germ at `0 ∈ ℂⁿ` forces ambient dimension `1 ≤ n`. -/
theorem one_le_ambient_of_dimWithBot_eq_one {n : ℕ} {C : SetGerm0 n}
    (hC : C.IsAnalyticGerm) (hCdim : C.dimWithBot = (1 : WithBot ℕ)) :
    1 ≤ n :=
  SetGerm.IsVarietyGerm.le_ambient ⟨hC, hCdim⟩

/-- For `2 ≤ n`, any irreducible `1`-dimensional analytic germ `C` at `0 ∈ ℂⁿ` admits a coordinate
swap `A` isolating `C.mapCLE A ⊓ L_1 = {0}`. -/
theorem exists_swapCLE_isolated_coordKernelLq {n : ℕ} (hn : 2 ≤ n)
    {C : SetGerm0 n} (hC : C.IsIrreducibleAnalyticGerm)
    (hCdim : C.dimWithBot = (1 : WithBot ℕ)) :
    ∃ A : Cn n ≃L[ℂ] Cn n,
      (C.mapCLE A).IsIrreducibleAnalyticGerm ∧
      (C.mapCLE A).IsPureVarietyGerm 1 ∧
      C.mapCLE A ⊓ SetGerm.ofSet (coordKernelLq n 1 : Set (Cn n)) =
        SetGerm.ofSet {(0 : Cn n)} := by
  let H : Fin n → Submodule ℂ (Cn n) :=
    fun i => LinearMap.ker (EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap
  have h0_ana : (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).IsAnalyticGerm := by
    have h : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by simp
    rw [h]
    exact SetGerm.isAnalyticGerm_submodule ⊥
  have hex_i : ∃ i₀ : Fin n, ¬ (C ≤ SetGerm.ofSet (H i₀ : Set (Cn n))) := by
    by_contra hall
    push Not at hall
    have hle0 : C ≤ SetGerm.ofSet {(0 : Cn n)} := by
      rw [← SetGerm.ofSet_rep C, SetGerm.ofSet_le_iff]
      have hev : ∀ i : Fin n, ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ C.rep → z ∈ H i := fun i => by
        have hi := hall i
        rwa [← SetGerm.ofSet_rep C, SetGerm.ofSet_le_iff] at hi
      refine (Filter.eventually_all.mpr hev).mono fun z hz hzC => ?_
      rw [Set.mem_singleton_iff]
      apply Cn.ext
      intro i
      exact hz i hzC
    have hdim_le : C.dimWithBot ≤ (0 : WithBot ℕ) := by
      rw [← dimWithBot_ofSet_singleton_zero n]
      exact dimWithBot_mono_of_isAnalyticGerm hC.1 h0_ana hle0
    rw [hCdim] at hdim_le
    exact absurd (WithBot.coe_le_coe.mp hdim_le) (by norm_num)
  obtain ⟨i₀, hi₀⟩ := hex_i
  let W : SetGerm0 n := C ⊓ SetGerm.ofSet (H i₀ : Set (Cn n))
  have hW_ana : W.IsAnalyticGerm := hC.1.inf (SetGerm.isAnalyticGerm_submodule (H i₀))
  have hWC_lt : W < C := lt_of_le_not_ge inf_le_left fun hCW => hi₀ (le_trans hCW inf_le_right)
  have h0_le_W : SetGerm.ofSet {(0 : Cn n)} ≤ W :=
    le_inf (mem_base_ofSet_singleton_le hC.1 hC.2.1)
      (SetGerm.ofSet_mono (Set.singleton_subset_iff.mpr (H i₀).zero_mem))
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hm : (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).MemBase := Set.mem_singleton 0
    have hm' := SetGerm.le_memBase h0_le_W hm
    rw [hbot] at hm'
    exact hm'
  have hW_dim_lt : W.dimWithBot < C.dimWithBot :=
    analyticGerms_core_dimDrop_std hC hW_ana hWC_lt
  have hW_dim_ne_bot : W.dimWithBot ≠ ⊥ :=
    (analyticGerms_core_decomp_std W hW_ana).2.2.2 hW_ne
  have hW_dim_coe : W.dimWithBot = (W.dim : WithBot ℕ) :=
    dimWithBot_eq_coe_dim_of_ne_bot hW_dim_ne_bot
  have hW_dim_nat_lt : W.dim < 1 := by
    have hlt := hW_dim_lt
    rw [hW_dim_coe, hCdim] at hlt
    exact WithBot.coe_lt_coe.mp hlt
  have hW_dim_zero : W.dimWithBot = (0 : WithBot ℕ) := by
    have : W.dim = 0 := by omega
    rw [hW_dim_coe, this]
    rfl
  have hW_eq0 : W = SetGerm.ofSet {(0 : Cn n)} :=
    eq_ofSet_singleton_zero_of_dimWithBot_eq_zero hW_ana hW_ne hW_dim_zero
  let idx0 : Fin n := ⟨0, by omega⟩
  let A : Cn n ≃L[ℂ] Cn n := swapCLE idx0 i₀
  let hLB := swapCLE_isLocalBiholo A
  have hCA_irred : (C.mapCLE A).IsIrreducibleAnalyticGerm := by
    rw [mapCLE_eq_comapGerm, isIrreducibleAnalyticGerm_comapGerm_iff hLB]
    exact hC
  have hCA_var : (C.mapCLE A).IsVarietyGerm 1 := by
    rw [mapCLE_eq_comapGerm, isVarietyGerm_comapGerm_iff hLB]
    exact ⟨hC.1, hCdim⟩
  have hCA_pure : (C.mapCLE A).IsPureVarietyGerm 1 := by
    refine ⟨hCA_var, fun U hU => ?_⟩
    rw [SetGerm.irredComponents_of_irreducible hCA_irred, Set.mem_singleton_iff] at hU
    rw [hU, hCA_var.2]
  have hpre_H : A.symm ⁻¹' (H i₀ : Set (Cn n)) = (coordKernelLq n 1 : Set (Cn n)) := by
    ext z
    simp only [Set.mem_preimage, SetLike.mem_coe, H, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, mem_coordKernelLq_iff]
    change (A.symm z) i₀ = 0 ↔ ∀ k : Fin n, k.val < 1 → z k = 0
    have hcoord : (A.symm z) i₀ = z idx0 := by
      change (swapCLM idx0 i₀ z) i₀ = z idx0
      simp [swapCLM, Equiv.swap_apply_right]
    rw [hcoord]
    constructor
    · intro hz k hk
      have hkeq : k = idx0 := Fin.ext (by simp only [idx0]; omega)
      rwa [hkeq]
    · intro hz
      exact hz idx0 (by simp [idx0])
  have hCA_iso : C.mapCLE A ⊓ SetGerm.ofSet (coordKernelLq n 1 : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)} := by
    rw [mapCLE_eq_comapGerm, ← hpre_H,
      ← comapGerm_ofSet A.symm A.symm.continuous.continuousAt A.symm.map_zero (H i₀ : Set (Cn n)),
      ← comapGerm_inf]
    change comapGerm A.symm A.symm.continuous.continuousAt A.symm.map_zero W = _
    rw [hW_eq0, comapGerm_ofSet]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact A.symm.map_eq_zero_iff
  exact ⟨A, hCA_irred, hCA_pure, hCA_iso⟩

/-! ### 2. 1D isolated zeros of the discriminant and Vandermonde analyticity of covering sheets -/

private noncomputable def lineC1 : ℂ →L[ℂ] Cn 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => Cn.mk fun _ : Fin 1 => t
      map_add' := fun _ _ => by apply Cn.ext; intro i; fin_cases i; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro i; fin_cases i; simp }

private theorem lineC1_apply_zero (t : ℂ) : (lineC1 t : Cn 1) 0 = t := rfl

private theorem lineC1_proj_zero (w : Cn 1) : lineC1 (w 0) = w := by
  apply Cn.ext
  intro i
  fin_cases i
  rfl

private theorem lineC1_mem_polydisc_iff {r : ℝ} {t : ℂ} :
    lineC1 t ∈ polydisc (fun _ : Fin 1 => r) ↔ t ∈ disc r := by
  simp only [polydisc, Set.mem_ofPred_eq, disc, Metric.mem_ball, dist_zero_right]
  constructor
  · intro h; exact h 0
  · intro ht i; fin_cases i; exact ht

/-- A non-identically-zero holomorphic function `d` on `polydisc (fun _ => δ)` (`Cn 1 → ℂ`) is
nonvanishing on `polydisc (fun _ => r₀) \ {0}` for some `0 < r₀ ≤ δ`. -/
theorem oneD_isolated_zero_near_zero {δ : ℝ} (hδ : 0 < δ) {d : Cn 1 → ℂ}
    (hd_holo : DifferentiableOn ℂ d (polydisc (fun _ : Fin 1 => δ)))
    (hd_ne : ∃ w' ∈ polydisc (fun _ : Fin 1 => δ), d w' ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ δ ∧
      ∀ w' ∈ polydisc (fun _ : Fin 1 => r₀), w' ≠ 0 → d w' ≠ 0 := by
  let d₁ : ℂ → ℂ := fun t => d (lineC1 t)
  have hd₁_diff : DifferentiableOn ℂ d₁ (disc δ) :=
    hd_holo.comp lineC1.differentiable.differentiableOn fun t ht =>
      lineC1_mem_polydisc_iff.mpr ht
  have hd₁_ana : AnalyticOnNhd ℂ d₁ (disc δ) := hd₁_diff.analyticOnNhd (isOpen_disc δ)
  obtain ⟨w', hw'_mem, hw'_ne⟩ := hd_ne
  have hnot_ev0 : ¬ (d₁ =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro h0
    have hw'0_disc : w' 0 ∈ disc δ := lineC1_mem_polydisc_iff.mp (by rwa [lineC1_proj_zero])
    have hzero := hd₁_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_disc δ) (zero_mem_disc.mpr hδ) h0 hw'0_disc
    have hd_zero : d w' = 0 := by
      have := hzero
      dsimp only [d₁] at this
      rwa [lineC1_proj_zero] at this
    exact hw'_ne hd_zero
  have hne_punct : ∀ᶠ t in 𝓝[≠] (0 : ℂ), d₁ t ≠ 0 :=
    ((hd₁_ana 0 (zero_mem_disc.mpr hδ)).eventually_eq_or_eventually_ne
      analyticAt_const).resolve_left hnot_ev0
  obtain ⟨U, hU_nhds, hU_imp⟩ :=
    Filter.eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp hne_punct)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨min δ r, lt_min hδ hr_pos, min_le_left δ r, fun u hu hu_ne => ?_⟩
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    apply hu_ne
    rw [← lineC1_proj_zero u, h0, map_zero]
  have hu0_r : u 0 ∈ Metric.ball (0 : ℂ) r := by
    have hlt : ‖u 0‖ < min δ r := hu 0
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hlt (min_le_right δ r)
  have hne : d₁ (u 0) ≠ 0 := hU_imp (u 0) (hr_sub hu0_r) hu0_ne
  simpa [d₁, lineC1_proj_zero] using hne

/-- Vandermonde linear forms `z ↦ ∑ j, k^j * z_j` (`k : Fin (e * (m - 1) + 1)`) separate any
point `w ∈ ℂ^m` from any finite set `S` of cardinality `≤ e`. -/
theorem vandermonde_linear_forms_separate {m e : ℕ} (he : 1 ≤ e) :
    let M : ℕ := e * (m - 1) + 1
    let c : Fin M → Fin m → ℂ := fun k j => ((k : ℂ) ^ (j : ℕ))
    ∀ (S : Finset (Cn m)), S.card ≤ e → ∀ w : Cn m,
      (∀ k : Fin M, ∃ v ∈ S,
        (∑ j : Fin m, c k j * w j) = ∑ j : Fin m, c k j * v j) →
      w ∈ S := by
  intro M c S hS w hmatch
  by_cases hm0 : m = 0
  · subst hm0
    have hM0 : 0 < M := by positivity
    obtain ⟨v, hvS, _⟩ := hmatch ⟨0, hM0⟩
    have hwv : w = v := by apply Cn.ext; intro j; exact Fin.elim0 j
    exact hwv ▸ hvS
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    classical
    let f : Fin M → S := fun k =>
      ⟨Classical.choose (hmatch k), (Classical.choose_spec (hmatch k)).1⟩
    have hcard_lt : Fintype.card S * (m - 1) < Fintype.card (Fin M) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      calc S.card * (m - 1) ≤ e * (m - 1) := Nat.mul_le_mul_right (m - 1) hS
        _ < e * (m - 1) + 1 := Nat.lt_succ_self _
    obtain ⟨v₀, hv₀⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hcard_lt
    let F : Finset (Fin M) := Finset.univ.filter (fun k : Fin M => f k = v₀)
    have hm_le_F : m ≤ F.card := by
      have : m - 1 < F.card := hv₀
      omega
    obtain ⟨T, hTF, hTcard⟩ := Finset.exists_subset_card_eq hm_le_F
    let eT : Fin m ≃ T := (T.equivFinOfCardEq hTcard).symm
    let ι : Fin m → Fin M := fun a => (eT a).1
    have hι_inj : Function.Injective ι := fun a b hab => eT.injective (Subtype.ext hab)
    let nodes : Fin m → ℂ := fun a => (ι a : ℂ)
    have hnodes_inj : Function.Injective nodes := by
      intro a b hab
      apply hι_inj
      apply Fin.ext
      exact Nat.cast_injective hab
    let V : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde nodes
    let d : Fin m → ℂ := fun j => w j - v₀.1 j
    have hmul : V.mulVec d = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, nodes, d, Pi.zero_apply]
      have haT : ι a ∈ T := (eT a).2
      have haF : ι a ∈ F := hTF haT
      have hfa : f (ι a) = v₀ := (Finset.mem_filter.mp haF).2
      have hspec : (∑ j : Fin m, c (ι a) j * w j) = ∑ j : Fin m, c (ι a) j * (f (ι a)).1 j :=
        (Classical.choose_spec (hmatch (ι a))).2
      rw [hfa] at hspec
      calc ∑ j : Fin m, ((ι a : ℕ) : ℂ) ^ (j : ℕ) * (w j - v₀.1 j)
          = (∑ j : Fin m, c (ι a) j * w j) - ∑ j : Fin m, c (ι a) j * v₀.1 j := by
              simp only [c, mul_sub, Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr hspec
    have hdet_ne : V.det ≠ 0 := by
      change (Matrix.vandermonde nodes).det ≠ 0
      rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr fun heq => Fin.ne_of_gt (Finset.mem_Ioi.mp hj) (hnodes_inj heq)
    have hd0 : d = 0 := by
      by_contra hd_ne
      exact hdet_ne ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨d, hd_ne, hmul⟩)
    have hwv : w = v₀.1 := by
      apply Cn.ext; intro j
      have hj : d j = 0 := congrFun hd0 j
      exact sub_eq_zero.mp hj
    exact hwv ▸ v₀.2

private theorem norm_cn1_eq_abs_zero (w : Cn 1) : ‖w‖ = ‖w 0‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg w) (norm_nonneg (w 0)), PiLp.norm_sq_eq_of_L2]
  simp

private theorem exists_norm_lt_of_proper_fiber0 {n : ℕ}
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
    rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_cn1_eq_abs_zero]
    exact hz_lt
  have hnot_in : (⟨projFirst 1 z, hz_U'⟩ : U') ∉ π_C '' F := hs_ball hz_dist
  by_contra hnot
  have hge : ε ≤ ‖z‖ := not_lt.mp hnot
  exact hnot_in ⟨⟨z, hz_rep, hz_U'⟩, hge, rfl⟩

private theorem coeff_X_sub_C_mul_zero (a : ℂ) (Q : Polynomial ℂ) :
    ((Polynomial.X - Polynomial.C a) * Q).coeff 0 = - (a * Q.coeff 0) := by
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
    zero_mul, Polynomial.coeff_C_mul, zero_sub]

private theorem coeff_X_sub_C_mul_succ (a : ℂ) (Q : Polynomial ℂ) (i : ℕ) :
    ((Polynomial.X - Polynomial.C a) * Q).coeff (i + 1) = Q.coeff i - a * Q.coeff (i + 1) := by
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

private theorem linearProd_coeff_differentiableOn {ι : Type*} (S : Finset ι)
    {N : Set ℂ} (f : ι → ℂ → ℂ) (hf : ∀ l ∈ S, DifferentiableOn ℂ (f l) N) :
    ∀ i : ℕ, DifferentiableOn ℂ
      (fun u => (∏ l ∈ S, (Polynomial.X - Polynomial.C (f l u))).coeff i) N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i
    simp only [Finset.prod_empty]
    exact differentiableOn_const _
  | @insert a s has ih =>
    have hf_a : DifferentiableOn ℂ (f a) N := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ l ∈ s, DifferentiableOn ℂ (f l) N :=
      fun l hl => hf l (Finset.mem_insert_of_mem hl)
    have ihs := ih hf_s
    intro i
    have hprod : ∀ u, (∏ l ∈ insert a s, (Polynomial.X - Polynomial.C (f l u))) =
        (Polynomial.X - Polynomial.C (f a u)) * ∏ l ∈ s, (Polynomial.X - Polynomial.C (f l u)) :=
      fun u => Finset.prod_insert has
    simp_rw [hprod]
    cases i with
    | zero =>
      simp_rw [coeff_X_sub_C_mul_zero]
      exact (hf_a.mul (ihs 0)).neg
    | succ k =>
      simp_rw [coeff_X_sub_C_mul_succ]
      exact (ihs k).sub (hf_a.mul (ihs (k + 1)))

private theorem linearProd_coeff_norm_le {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ l ∈ S, ‖f l‖ ≤ B) :
    ∀ i : ℕ, ‖(∏ l ∈ S, (Polynomial.X - Polynomial.C (f l))).coeff i‖ ≤ (1 + B) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | @insert a s has ih =>
    have hfa : ‖f a‖ ≤ B := hf a (Finset.mem_insert_self a s)
    have ihs := ih (fun l hl => hf l (Finset.mem_insert_of_mem hl))
    intro i
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
    cases i with
    | zero =>
      rw [coeff_X_sub_C_mul_zero, norm_neg, norm_mul]
      calc ‖f a‖ * ‖(∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff 0‖
          ≤ B * (1 + B) ^ s.card := mul_le_mul hfa (ihs 0) (norm_nonneg _) hB
        _ ≤ (1 + B) * (1 + B) ^ s.card :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    | succ k =>
      rw [coeff_X_sub_C_mul_succ]
      calc ‖(∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff k -
              f a * (∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff (k + 1)‖
          ≤ ‖(∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff k‖ +
              ‖f a‖ * ‖(∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff (k + 1)‖ := by
            rw [← norm_mul]
            exact norm_sub_le _ _
        _ ≤ (1 + B) ^ s.card + B * (1 + B) ^ s.card :=
            add_le_add (ihs k) (mul_le_mul hfa (ihs (k + 1)) (norm_nonneg _) hB)
        _ = (1 + B) * (1 + B) ^ s.card := by ring

private theorem linearProd_coeff_norm_le_of_lt {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hfε : ∀ l ∈ S, ‖f l‖ ≤ ε) (hfB : ∀ l ∈ S, ‖f l‖ ≤ B) :
    ∀ i : ℕ, i < S.card →
      ‖(∏ l ∈ S, (Polynomial.X - Polynomial.C (f l))).coeff i‖ ≤
        (S.card : ℝ) * ε * (1 + B) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i hi
    simp at hi
  | @insert a s has ih =>
    have hfa_ε : ‖f a‖ ≤ ε := hfε a (Finset.mem_insert_self a s)
    have hfs_ε : ∀ l ∈ s, ‖f l‖ ≤ ε := fun l hl => hfε l (Finset.mem_insert_of_mem hl)
    have hfs_B : ∀ l ∈ s, ‖f l‖ ≤ B := fun l hl => hfB l (Finset.mem_insert_of_mem hl)
    have ih_lt := ih hfs_ε hfs_B
    have ih_all := linearProd_coeff_norm_le s f hB hfs_B
    intro i hi
    rw [Finset.card_insert_of_notMem has] at hi ⊢
    rw [Finset.prod_insert has]
    have h1B : 1 ≤ 1 + B := by linarith
    have hpow_le : (1 + B) ^ s.card ≤ (1 + B) ^ (s.card + 1) := by
      rw [pow_succ']
      exact le_mul_of_one_le_left (pow_nonneg (by linarith) _) h1B
    cases i with
    | zero =>
      rw [coeff_X_sub_C_mul_zero, norm_neg, norm_mul]
      have h1_le_card : (1 : ℝ) ≤ ((s.card + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos s.card
      calc ‖f a‖ * ‖(∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff 0‖
          ≤ ε * (1 + B) ^ s.card := mul_le_mul hfa_ε (ih_all 0) (norm_nonneg _) hε
        _ ≤ ε * (1 + B) ^ (s.card + 1) := mul_le_mul_of_nonneg_left hpow_le hε
        _ = 1 * ε * (1 + B) ^ (s.card + 1) := by ring
        _ ≤ ((s.card + 1 : ℕ) : ℝ) * ε * (1 + B) ^ (s.card + 1) := by
            gcongr
    | succ k =>
      have hk : k < s.card := Nat.lt_of_succ_lt_succ hi
      rw [coeff_X_sub_C_mul_succ]
      calc ‖(∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff k -
              f a * (∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff (k + 1)‖
          ≤ ‖(∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff k‖ +
              ‖f a‖ * ‖(∏ l ∈ s, (Polynomial.X - Polynomial.C (f l))).coeff (k + 1)‖ := by
            rw [← norm_mul]
            exact norm_sub_le _ _
        _ ≤ (s.card : ℝ) * ε * (1 + B) ^ s.card + ε * (1 + B) ^ s.card :=
            add_le_add (ih_lt k hk) (mul_le_mul hfa_ε (ih_all (k + 1)) (norm_nonneg _) hε)
        _ = ((s.card + 1 : ℕ) : ℝ) * ε * (1 + B) ^ s.card := by
            push_cast; ring
        _ ≤ ((s.card + 1 : ℕ) : ℝ) * ε * (1 + B) ^ (s.card + 1) := by
            gcongr

private theorem linearProd_eval_eq_pow_add_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    {e : ℕ} (hcard : S.card = e) (w : ℂ) :
    Polynomial.eval w (∏ l ∈ S, (Polynomial.X - Polynomial.C (f l))) =
      w ^ e + ∑ i : Fin e, (∏ l ∈ S, (Polynomial.X - Polynomial.C (f l))).coeff i.1 * w ^ i.1 := by
  let P : Polynomial ℂ := ∏ l ∈ S, (Polynomial.X - Polynomial.C (f l))
  have hmonic : P.Monic :=
    Polynomial.monic_prod_of_monic S _ fun l _ => Polynomial.monic_X_sub_C (f l)
  have hdeg : P.natDegree = e := by
    rw [Polynomial.natDegree_prod_of_monic S _ fun l _ => Polynomial.monic_X_sub_C (f l)]
    simp [hcard]
  have hlead : P.coeff e = 1 := by
    rw [← hdeg]
    exact hmonic.leadingCoeff
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, one_mul, add_comm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * w ^ i) e).symm

/-- Closure `(Subtype.val '' E) ∪ {0}` of an open `e`-sheeted covering piece `E ⊆ V_star` over
`puncturedDisc r₀` is a complex-analytic subset of `cylinderSet (polydisc (fun _ => r₀)) (polydisc r'')`. -/
theorem component_union_zero_isAnalyticSet {n : ℕ} (hn : 2 ≤ n)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {r'' : Fin (n - 1) → ℝ} (hr'' : ∀ j, 0 < r'' j)
    {repV : Set (Cn n)} (hsub : repV ⊆ cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r''))
    (h0repV : (0 : Cn n) ∈ repV)
    (hFiber0 : repV ∩ {z : Cn n | projFirst 1 z = 0} = {(0 : Cn n)})
    (hProper : IsProperMap
      (fun x : {z ∈ repV | projFirst 1 z ∈ polydisc (fun _ : Fin 1 => r₀)} =>
        (⟨projFirst 1 x.1, x.2.2⟩ : polydisc (fun _ : Fin 1 => r₀))))
    (hLocalSec : ∀ t ∈ puncturedDisc r₀,
      ∃ N : Set ℂ, IsOpen N ∧ t ∈ N ∧ N ⊆ puncturedDisc r₀ ∧
        ∃ (μ : ℕ) (g : Fin μ → ℂ → Cn (n - 1)),
          (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
          (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
          (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
          {z ∈ repV | (projFirst 1 z : Cn 1) 0 ∈ N} =
            ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords (Cn.mk fun _ : Fin 1 => u) (g l u) = z})
    {V_star : Set (Cn n)} (hVstar_def : V_star = {z ∈ repV | (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀})
    {E : Set V_star} (hE_open : IsOpen E)
    {e : ℕ} (he : 1 ≤ e)
    (hE_card : ∀ t ∈ puncturedDisc r₀,
      ({y : V_star | y ∈ E ∧ (projFirst 1 y.1 : Cn 1) 0 = t}).Finite ∧
      Nat.card {y : V_star | y ∈ E ∧ (projFirst 1 y.1 : Cn 1) 0 = t} = e) :
    IsAnalyticSet
      (cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r''))
      ((Subtype.val '' E) ∪ {(0 : Cn n)}) := by
  classical
  let U' : Set (Cn 1) := polydisc (fun _ : Fin 1 => r₀)
  let U'' : Set (Cn (n - 1)) := polydisc r''
  let cyl : Set (Cn n) := cylinderSet U' U''
  have hcyl_open : IsOpen cyl := isOpen_cylinderSet (isOpen_polydisc _) (isOpen_polydisc r'')
  have hVstar_mem : ∀ w : V_star,
      w.1 ∈ repV ∧ (projFirst 1 w.1 : Cn 1) 0 ∈ puncturedDisc r₀ := fun w =>
    Eq.mp (congrArg (w.1 ∈ ·) hVstar_def) w.2
  have hset_sub : (Subtype.val '' E) ∪ {(0 : Cn n)} ⊆ cyl := by
    rintro z (⟨y, _, rfl⟩ | rfl)
    · exact hsub (hVstar_mem y).1
    · exact hsub h0repV
  let m : ℕ := n - 1
  let M : ℕ := e * (m - 1) + 1
  let c : Fin M → Fin m → ℂ := fun k j => ((k : ℂ) ^ (j : ℕ))
  let ξ : Fin M → Cn m →L[ℂ] ℂ := fun k =>
    LinearMap.toContinuousLinearMap
      { toFun := fun v => ∑ j : Fin m, c k j * v j
        map_add' := fun v₁ v₂ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
  let fibCard_card : ∀ {t : ℂ} (ht : t ∈ puncturedDisc r₀),
      (hE_card t ht).1.toFinset.card = e := fun {t} ht => by
    have hfin := (hE_card t ht).1
    rw [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset, Set.ncard_def]
    exact (hE_card t ht).2
  let P : Fin M → ℂ → Polynomial ℂ := fun k t =>
    if ht : t ∈ puncturedDisc r₀ then
      ∏ y ∈ (hE_card t ht).1.toFinset, (Polynomial.X - Polynomial.C (ξ k (projRest 1 y.1)))
    else Polynomial.X ^ e
  have hP_holo : ∀ (k : Fin M) (i : ℕ),
      DifferentiableOn ℂ (fun t => (P k t).coeff i) (puncturedDisc r₀) := by
    intro k i t₀ ht₀
    obtain ⟨N, hNo, ht₀N, hN_sub, μ, g, hg_diff, hg_mem, hg_inj, hrep_eq⟩ := hLocalSec t₀ ht₀
    let s_raw : Fin μ → ℂ → Cn n := fun l u => combineCoords (Cn.mk fun _ : Fin 1 => u) (g l u)
    have hs_mem_Vstar : ∀ l : Fin μ, ∀ u ∈ N, s_raw l u ∈ V_star := by
      intro l u huN
      have hs_in_union : s_raw l u ∈ ⋃ l' : Fin μ,
          {z : Cn n | ∃ u' ∈ N, combineCoords (Cn.mk fun _ : Fin 1 => u') (g l' u') = z} :=
        Set.mem_iUnion.mpr ⟨l, u, huN, rfl⟩
      rw [← hrep_eq] at hs_in_union
      rw [hVstar_def]
      exact ⟨hs_in_union.1, hN_sub hs_in_union.2⟩
    let L₀ : Finset (Fin μ) :=
      Finset.univ.filter fun l => (⟨s_raw l t₀, hs_mem_Vstar l t₀ ht₀N⟩ : V_star) ∈ E
    have hL_bij : ∀ (u : ℂ) (huN : u ∈ N),
        let Lu : Finset (Fin μ) :=
          Finset.univ.filter fun l => (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star) ∈ E
        Lu.card = e ∧
        (hE_card u (hN_sub huN)).1.toFinset =
          Lu.image (fun l => (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star)) := by
      intro u huN Lu
      have hmap_inj : Set.InjOn (fun l : Fin μ => (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star))
          (Lu : Set (Fin μ)) := by
        intro l₁ _ l₂ _ heq
        by_contra hne
        have hval := congrArg (fun y : V_star => projRest 1 y.1) heq
        dsimp only [s_raw] at hval
        rw [projRest_combineCoords, projRest_combineCoords] at hval
        exact hg_inj l₁ l₂ hne u huN hval
      have himg_eq : (hE_card u (hN_sub huN)).1.toFinset =
          Lu.image (fun l => (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star)) := by
        ext y
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Lu]
        constructor
        · rintro ⟨hyE, hyu⟩
          have hy_rep : y.1 ∈ repV := (hVstar_mem y).1
          have hy_in : y.1 ∈ {z ∈ repV | (projFirst 1 z : Cn 1) 0 ∈ N} :=
            ⟨hy_rep, hyu ▸ huN⟩
          rw [hrep_eq, Set.mem_iUnion] at hy_in
          obtain ⟨l, u', hu'N, hu'l⟩ := hy_in
          have hu'u : u' = u := by
            have h1 := congrArg (fun z : Cn n => (projFirst 1 z : Cn 1) 0) hu'l
            dsimp only at h1
            have hqn : 1 ≤ n := by omega
            rw [projFirst_combineCoords hqn] at h1
            exact h1.trans hyu
          rw [hu'u] at hu'l
          have hy_sub : (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star) = y := Subtype.ext hu'l
          refine ⟨l, ?_, hy_sub⟩
          rwa [hy_sub]
        · rintro ⟨l, hlE, rfl⟩
          refine ⟨hlE, ?_⟩
          have hqn : 1 ≤ n := by omega
          simp [s_raw, projFirst_combineCoords hqn]
      have hcard_Lu : Lu.card = e := by
        rw [← Finset.card_image_of_injOn hmap_inj, ← himg_eq]
        exact fibCard_card (hN_sub huN)
      exact ⟨hcard_Lu, himg_eq⟩
    have hL₀_card : L₀.card = e := (hL_bij t₀ ht₀N).1
    let N_l : Fin μ → Set ℂ := fun l =>
      {u ∈ N | (s_raw l u) ∈ Subtype.val '' E}
    have hs_raw_cont : ∀ l : Fin μ, ContinuousOn (s_raw l) N := by
      intro l
      have h1 : ContinuousOn (fun u : ℂ => (lineC1 u, g l u)) N :=
        lineC1.continuous.continuousOn.prodMk (hg_diff l).continuousOn
      exact continuous_combineCoords.comp_continuousOn h1
    have hE_pre_open : ∀ l : Fin μ, l ∈ L₀ → IsOpen (N_l l) := by
      intro l _
      obtain ⟨W_E, hW_Eo, hW_Eeq⟩ := isOpen_induced_iff.mp hE_open
      have heq_sub : N_l l = {u ∈ N | s_raw l u ∈ W_E} := by
        ext u
        simp only [N_l, Set.mem_ofPred_eq]
        refine and_congr_right fun huN => ?_
        constructor
        · rintro ⟨y, hyE, hy_eq⟩
          have hy_sub : (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star) ∈ E := by
            convert hyE using 1; exact Subtype.ext hy_eq.symm
          have hy_pre : (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star) ∈ Subtype.val ⁻¹' W_E := by
            rwa [hW_Eeq]
          exact hy_pre
        · intro huW
          have hyE : (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star) ∈ E := by
            rw [← hW_Eeq]; exact huW
          exact ⟨_, hyE, rfl⟩
      rw [heq_sub]
      exact (hs_raw_cont l).isOpen_inter_preimage hNo hW_Eo
    have ht₀_Nl : ∀ l ∈ L₀, t₀ ∈ N_l l := by
      intro l hl
      refine ⟨ht₀N, ⟨s_raw l t₀, hs_mem_Vstar l t₀ ht₀N⟩, (Finset.mem_filter.mp hl).2, rfl⟩
    let N' : Set ℂ := N ∩ ⋂ l ∈ L₀, N_l l
    have hN'o : IsOpen N' := hNo.inter (isOpen_biInter_finset hE_pre_open)
    have ht₀N' : t₀ ∈ N' := ⟨ht₀N, Set.mem_iInter₂.mpr ht₀_Nl⟩
    have hN'_sub_N : N' ⊆ N := Set.inter_subset_left
    have hP_eq_N' : ∀ u ∈ N',
        P k u = ∏ l ∈ L₀, (Polynomial.X - Polynomial.C (ξ k (g l u))) := by
      intro u huN'
      have huN : u ∈ N := hN'_sub_N huN'
      have hu_pd : u ∈ puncturedDisc r₀ := hN_sub huN
      dsimp only [P]
      split_ifs
      let Lu : Finset (Fin μ) :=
        Finset.univ.filter fun l => (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star) ∈ E
      have hL₀_sub_Lu : L₀ ⊆ Lu := by
        intro l hl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
        obtain ⟨y, hyE, hy_eq⟩ := (Set.mem_iInter₂.mp huN'.2 l hl).2
        convert hyE using 1
        exact Subtype.ext hy_eq.symm
      have hLu_eq_L₀ : Lu = L₀ :=
        (Finset.eq_of_subset_of_card_le hL₀_sub_Lu
          (by rw [(hL_bij u huN).1, hL₀_card])).symm
      rw [(hL_bij u huN).2]
      change ∏ y ∈ Finset.image (fun l => (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star)) Lu,
          (Polynomial.X - Polynomial.C (ξ k (projRest 1 y.1))) = _
      rw [hLu_eq_L₀]
      have hinj_L₀ : Set.InjOn (fun l : Fin μ => (⟨s_raw l u, hs_mem_Vstar l u huN⟩ : V_star))
          (L₀ : Set (Fin μ)) := by
        intro l₁ _ l₂ _ heq
        by_contra hne
        have hval := congrArg (fun y : V_star => projRest 1 y.1) heq
        dsimp only [s_raw] at hval
        rw [projRest_combineCoords, projRest_combineCoords] at hval
        exact hg_inj l₁ l₂ hne u huN hval
      rw [Finset.prod_image (by intro l₁ hl₁ l₂ hl₂ heq; exact hinj_L₀ hl₁ hl₂ heq)]
      refine Finset.prod_congr rfl fun l _ => ?_
      dsimp only [s_raw]
      rw [projRest_combineCoords]
    have hQ_diff : DifferentiableOn ℂ
        (fun u => (∏ l ∈ L₀, (Polynomial.X - Polynomial.C (ξ k (g l u)))).coeff i) N' :=
      linearProd_coeff_differentiableOn L₀ (fun l u => ξ k (g l u)) (fun l _ =>
        ((ξ k).differentiable.comp_differentiableOn ((hg_diff l).mono hN'_sub_N))) i
    have hcongr : (fun u => (P k u).coeff i) =ᶠ[𝓝 t₀]
        fun u => (∏ l ∈ L₀, (Polynomial.X - Polynomial.C (ξ k (g l u)))).coeff i := by
      refine Filter.eventually_of_mem (hN'o.mem_nhds ht₀N') fun u hu => ?_
      dsimp only
      rw [hP_eq_N' u hu]
    have hdiff_at : DifferentiableAt ℂ
        (fun u => (∏ l ∈ L₀, (Polynomial.X - Polynomial.C (ξ k (g l u)))).coeff i) t₀ :=
      hQ_diff.differentiableAt (hN'o.mem_nhds ht₀N')
    exact (hdiff_at.congr_of_eventuallyEq hcongr).differentiableWithinAt
  let B : Fin M → ℝ := fun k => ∑ j : Fin m, ‖c k j‖ * r'' j
  have hB_nn : ∀ k : Fin M, 0 ≤ B k := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hr'' j).le
  have hP_bdd : ∀ (k : Fin M) (i : ℕ) (t : ℂ), t ∈ puncturedDisc r₀ →
      ‖(P k t).coeff i‖ ≤ (1 + B k) ^ e := by
    intro k i t ht
    dsimp only [P]
    split_ifs
    refine le_trans (linearProd_coeff_norm_le _ _ (hB_nn k) (fun y _ => ?_) i) ?_
    · have hy_rep : y.1 ∈ repV := (hVstar_mem y).1
      have hy_U'' : projRest 1 y.1 ∈ U'' := (hsub hy_rep).2
      calc ‖ξ k (projRest 1 y.1)‖
          = ‖∑ j : Fin m, c k j * projRest 1 y.1 j‖ := rfl
        _ ≤ ∑ j : Fin m, ‖c k j * projRest 1 y.1 j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin m, ‖c k j‖ * r'' j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hy_U'' j).le (norm_nonneg _)
    · rw [fibCard_card ht]
  let g_ext : Fin M → ℕ → ℂ × Cn 0 → ℂ := fun k i p => (P k p.1).coeff i
  let A_ext : Fin M → ℕ → ℂ → ℂ := fun k i t => riemannExt (g_ext k i) (t, (0 : Cn 0))
  have hA_diff : ∀ (k : Fin M) (i : ℕ), DifferentiableOn ℂ (A_ext k i) (disc r₀) := by
    intro k i
    have hg_diff : DifferentiableOn ℂ (g_ext k i) ((Metric.ball (0 : ℂ) r₀ \ {0}) ×ˢ Set.univ) :=
      (hP_holo k i).comp differentiable_fst.differentiableOn fun p hp => hp.1
    have hg_bdd : ∃ C : ℝ, ∀ p ∈ (Metric.ball (0 : ℂ) r₀ \ {0}) ×ˢ (Set.univ : Set (Cn 0)),
        ‖g_ext k i p‖ ≤ C :=
      ⟨(1 + B k) ^ e, fun p hp => hP_bdd k i p.1 hp.1⟩
    have hriem := differentiableOn_riemannExt_of_bdd isOpen_univ hg_diff hg_bdd
    exact hriem.comp (differentiable_id.prodMk (differentiable_const (0 : Cn 0))).differentiableOn
      fun t ht => ⟨ht, trivial⟩
  have hA_eq_punct : ∀ (k : Fin M) (i : ℕ) {t : ℂ}, t ∈ puncturedDisc r₀ →
      A_ext k i t = (P k t).coeff i := fun k i {t} ht =>
    riemannExt_eq_of_ne (g_ext k i) ht.2
  have hA_zero : ∀ (k : Fin M) (i : ℕ), i < e → A_ext k i 0 = 0 := by
    intro k i hi
    have hcont : ContinuousAt (A_ext k i) 0 :=
      (hA_diff k i).continuousOn.continuousAt ((isOpen_disc r₀).mem_nhds (zero_mem_disc.mpr hr₀))
    have ht1 : Filter.Tendsto (A_ext k i) (𝓝[≠] (0 : ℂ)) (𝓝 (A_ext k i 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (A_ext k i) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      let C_sum : ℝ := ∑ j : Fin m, ‖c k j‖
      have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun j _ => norm_nonneg _
      have hBk_nn : 0 ≤ B k := hB_nn k
      let eps_coeff : ℝ := δ / (2 * ((e : ℝ) * (1 + B k) ^ e + 1))
      have heps_coeff_pos : 0 < eps_coeff := by positivity
      let eps_z : ℝ := eps_coeff / (C_sum + 1)
      have heps_z_pos : 0 < eps_z := by positivity
      obtain ⟨s, hs_pos, hs_prop⟩ :=
        exists_norm_lt_of_proper_fiber0 hr₀ hsub hFiber0 hProper heps_z_pos
      rw [eventually_nhdsWithin_iff]
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (lt_min hr₀ hs_pos)) fun t ht ht_ne => ?_
      have ht_pd : t ∈ puncturedDisc r₀ :=
        ⟨Metric.ball_subset_ball (min_le_left r₀ s) ht, ht_ne⟩
      have ht_s : ‖t‖ < s := by
        simpa [Metric.mem_ball, dist_zero_right] using
          Metric.ball_subset_ball (min_le_right r₀ s) ht
      rw [hA_eq_punct k i ht_pd, dist_zero_right]
      dsimp only [P]
      split_ifs
      have hroots_eps : ∀ y ∈ (hE_card t ht_pd).1.toFinset, ‖ξ k (projRest 1 y.1)‖ ≤ eps_coeff := by
        intro y hy_mem
        rw [Set.Finite.mem_toFinset] at hy_mem
        have hyV := hVstar_mem y
        have hy_norm_lt : ‖y.1‖ < eps_z := hs_prop y.1 hyV.1 (by simpa [hy_mem.2] using ht_s)
        have hy_rest_le : ‖projRest 1 y.1‖ ≤ eps_z :=
          (norm_projRest_le (by omega : 1 ≤ n) y.1).trans hy_norm_lt.le
        calc ‖ξ k (projRest 1 y.1)‖
            = ‖∑ j : Fin m, c k j * projRest 1 y.1 j‖ := rfl
          _ ≤ ∑ j : Fin m, ‖c k j * projRest 1 y.1 j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin m, ‖c k j‖ * eps_z := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                ((PiLp.norm_apply_le (projRest 1 y.1) j).trans hy_rest_le) (norm_nonneg _)
          _ = C_sum * eps_z := by rw [← Finset.sum_mul]
          _ ≤ (C_sum + 1) * eps_z := by nlinarith
          _ = eps_coeff := by dsimp [eps_z]; field_simp [(by positivity : C_sum + 1 ≠ 0)]
      have hroots_B : ∀ y ∈ (hE_card t ht_pd).1.toFinset, ‖ξ k (projRest 1 y.1)‖ ≤ B k := by
        intro y _
        have hyV := hVstar_mem y
        have hy_U'' : projRest 1 y.1 ∈ U'' := (hsub hyV.1).2
        calc ‖ξ k (projRest 1 y.1)‖
            = ‖∑ j : Fin m, c k j * projRest 1 y.1 j‖ := rfl
          _ ≤ ∑ j : Fin m, ‖c k j * projRest 1 y.1 j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin m, ‖c k j‖ * r'' j := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hy_U'' j).le (norm_nonneg _)
      have hbd := linearProd_coeff_norm_le_of_lt _ _ heps_coeff_pos.le (hB_nn k)
        hroots_eps hroots_B i (by rw [fibCard_card ht_pd]; exact hi)
      rw [fibCard_card ht_pd] at hbd
      have hlt_half : (e : ℝ) * eps_coeff * (1 + B k) ^ e < δ := by
        have hden : (e : ℝ) * (1 + B k) ^ e + 1 ≠ 0 := by positivity
        have hmul_eq : (e : ℝ) * eps_coeff * (1 + B k) ^ e =
            (δ / 2) * (((e : ℝ) * (1 + B k) ^ e) / ((e : ℝ) * (1 + B k) ^ e + 1)) := by
          dsimp [eps_coeff]
          field_simp [hden]
        have hfrac_lt : ((e : ℝ) * (1 + B k) ^ e) / ((e : ℝ) * (1 + B k) ^ e + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        calc (e : ℝ) * eps_coeff * (1 + B k) ^ e
            = (δ / 2) * (((e : ℝ) * (1 + B k) ^ e) / ((e : ℝ) * (1 + B k) ^ e + 1)) := hmul_eq
          _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left hfrac_lt.le (by positivity)
          _ < δ := by linarith
      exact lt_of_le_of_lt hbd hlt_half
    exact tendsto_nhds_unique ht1 ht2
  let F : Fin M → Cn n → ℂ := fun k z =>
    (ξ k (projRest 1 z)) ^ e +
      ∑ i : Fin e, A_ext k i.1 ((projFirst 1 z : Cn 1) 0) * (ξ k (projRest 1 z)) ^ i.1
  have hF_holo : ∀ k : Fin M, DifferentiableOn ℂ (F k) cyl := by
    intro k
    have hξz : Differentiable ℂ (fun z : Cn n => ξ k (projRest 1 z)) :=
      ((ξ k).comp (projRest 1)).differentiable
    have hpf0 : Differentiable ℂ (fun z : Cn n => (projFirst 1 z : Cn 1) 0) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp (projFirst 1)).differentiable
    have hmaps : Set.MapsTo (fun z : Cn n => (projFirst 1 z : Cn 1) 0) cyl (disc r₀) := by
      intro z hz
      exact lineC1_mem_polydisc_iff.mp (by rw [lineC1_proj_zero]; exact hz.1)
    refine (hξz.pow e).differentiableOn.add ?_
    refine DifferentiableOn.fun_sum fun i _ => ?_
    have hAi : DifferentiableOn ℂ (fun z : Cn n => A_ext k i.1 ((projFirst 1 z : Cn 1) 0)) cyl :=
      (hA_diff k i.1).comp hpf0.differentiableOn hmaps
    exact hAi.mul (hξz.pow i.1).differentiableOn
  refine ⟨hcyl_open, hset_sub, fun p hp => ⟨cyl, hcyl_open, hp, Set.Subset.rfl, M, F, hF_holo, ?_⟩⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz_union, hz_cyl⟩
    refine ⟨hz_cyl, fun k => ?_⟩
    rcases hz_union with ⟨y, hyE, rfl⟩ | rfl
    · have hyV := hVstar_mem y
      have hy_pd : (projFirst 1 y.1 : Cn 1) 0 ∈ puncturedDisc r₀ := hyV.2
      have hcoeff_eq : ∀ i : Fin e,
          A_ext k i.1 ((projFirst 1 y.1 : Cn 1) 0) = (P k ((projFirst 1 y.1 : Cn 1) 0)).coeff i.1 :=
        fun i => hA_eq_punct k i.1 hy_pd
      simp only [F]
      simp_rw [hcoeff_eq]
      dsimp only [P]
      split_ifs with h_pd
      swap; · exact False.elim (h_pd hy_pd)
      rw [← linearProd_eval_eq_pow_add_sum _ _ (fibCard_card hy_pd) (ξ k (projRest 1 y.1)),
        Polynomial.eval_prod]
      refine Finset.prod_eq_zero ((hE_card _ hy_pd).1.mem_toFinset.mpr ⟨hyE, rfl⟩) ?_
      simp
    · have he0 : (0 : ℂ) ^ e = 0 := zero_pow (by omega)
      simp only [F, map_zero, he0, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      change A_ext k i.1 0 * 0 ^ i.1 = 0
      rw [hA_zero k i.1 i.2, zero_mul]
  · rintro ⟨hz_cyl, hz_zero⟩
    refine ⟨?_, hz_cyl⟩
    let t : ℂ := (projFirst 1 z : Cn 1) 0
    by_cases ht0 : t = 0
    · have hpf0 : projFirst 1 z = 0 := by
        rw [← lineC1_proj_zero (projFirst 1 z)]
        change lineC1 t = 0
        rw [ht0, map_zero]
      have hξ_pow0 : ∀ k : Fin M, (ξ k (projRest 1 z)) ^ e = 0 := by
        intro k
        have hk0 := hz_zero k
        simp only [F] at hk0
        change (ξ k (projRest 1 z)) ^ e + ∑ i : Fin e, A_ext k i.1 t * (ξ k (projRest 1 z)) ^ i.1 = 0 at hk0
        rw [ht0] at hk0
        have hsum0 : ∑ i : Fin e, A_ext k i.1 0 * (ξ k (projRest 1 z)) ^ i.1 = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hA_zero k i.1 i.2, zero_mul]
        rwa [hsum0, add_zero] at hk0
      have hξ_0 : ∀ k : Fin M, ξ k (projRest 1 z) = 0 := fun k => by
        by_contra hne
        exact pow_ne_zero e hne (hξ_pow0 k)
      have hpr_in : projRest 1 z ∈ ({(0 : Cn m)} : Finset (Cn m)) := by
        refine vandermonde_linear_forms_separate he {(0 : Cn m)} (by simp; omega) (projRest 1 z) ?_
        intro k
        refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
        simpa [ξ] using hξ_0 k
      have hpr0 : projRest 1 z = 0 := Finset.mem_singleton.mp hpr_in
      have hz0 : z = 0 := by
        rw [← combineCoords_proj (q := 1) z, hpf0, hpr0]
        apply Cn.ext; intro k; simp [combineCoords]
      exact Or.inr hz0
    · have ht_pd : t ∈ puncturedDisc r₀ :=
        ⟨lineC1_mem_polydisc_iff.mp (by rw [lineC1_proj_zero]; exact hz_cyl.1), ht0⟩
      let S : Finset (Cn m) := (hE_card t ht_pd).1.toFinset.image (fun y : V_star => projRest 1 y.1)
      have hS_card : S.card ≤ e :=
        Finset.card_image_le.trans_eq (fibCard_card ht_pd)
      have hmatch : ∀ k : Fin M, ∃ v ∈ S,
          (∑ j : Fin m, c k j * projRest 1 z j) = ∑ j : Fin m, c k j * v j := by
        intro k
        have hk0 := hz_zero k
        simp only [F] at hk0
        have hcoeff_eq : ∀ i : Fin e, A_ext k i.1 t = (P k t).coeff i.1 :=
          fun i => hA_eq_punct k i.1 ht_pd
        change (ξ k (projRest 1 z)) ^ e +
            ∑ i : Fin e, A_ext k i.1 t * (ξ k (projRest 1 z)) ^ i.1 = 0 at hk0
        simp_rw [hcoeff_eq] at hk0
        dsimp only [P] at hk0
        split_ifs at hk0
        rw [← linearProd_eval_eq_pow_add_sum _ _ (fibCard_card ht_pd) (ξ k (projRest 1 z)),
          Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hk0
        obtain ⟨y, hy_mem, hy_eval⟩ := hk0
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hy_eval
        exact ⟨projRest 1 y.1, Finset.mem_image_of_mem _ hy_mem, hy_eval⟩
      have hpr_mem := vandermonde_linear_forms_separate he S hS_card (projRest 1 z) hmatch
      obtain ⟨y, hy_mem, hy_pr⟩ := Finset.mem_image.mp hpr_mem
      rw [Set.Finite.mem_toFinset] at hy_mem
      have hpf_eq : projFirst 1 y.1 = projFirst 1 z := by
        rw [← lineC1_proj_zero (projFirst 1 y.1), ← lineC1_proj_zero (projFirst 1 z), hy_mem.2]
      have hz_eq : z = y.1 := by
        rw [← combineCoords_proj (q := 1) z, ← combineCoords_proj (q := 1) y.1, hpf_eq, hy_pr]
      exact Or.inl ⟨y, hy_mem.1, hz_eq.symm⟩

/-! ### 3. Main connected cover theorem for irreducible `1`-dimensional germs -/

private theorem homeomorph_isCoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : E ≃ₜ X) : IsCoveringMap e := by
  intro x
  let U : Set X := Set.univ
  let H : ↑(e ⁻¹' U) ≃ₜ U × Unit :=
    { toFun := fun y => (⟨e y.1, trivial⟩, ())
      invFun := fun p => ⟨e.symm p.1.1, trivial⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
      right_inv := fun p => Prod.ext (Subtype.ext (e.apply_symm_apply p.1.1)) (Subsingleton.elim _ _)
      continuous_toFun :=
        ((e.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const
      continuous_invFun :=
        (e.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _ }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, U, Set.mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

/-- Connected `μ`-sheeted branched cover over `puncturedDisc r₀` (`pf-p10-curve-cover` target) for
an irreducible `1`-dimensional analytic germ `C` at `0 ∈ ℂⁿ`, after a coordinate swap `A`. -/
theorem irred_curve_connected_cover {n : ℕ} {C : SetGerm0 n}
    (hC : C.IsIrreducibleAnalyticGerm) (hCdim : C.dimWithBot = (1 : WithBot ℕ)) :
    ∃ (A : Cn n ≃L[ℂ] Cn n) (r₀ : ℝ) (r'' : Fin (n - 1) → ℝ)
      (repC' : Set (Cn n)) (μ : ℕ),
      1 ≤ n ∧
      0 < r₀ ∧
      (∀ j : Fin (n - 1), 0 < r'' j) ∧
      repC' ⊆ cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r'') ∧
      IsAnalyticSet (cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r'')) repC' ∧
      SetGerm.ofSet repC' = C.mapCLE A ∧
      (0 : Cn n) ∈ repC' ∧
      1 ≤ μ ∧
      (let U' : Set (Cn 1) := polydisc (fun _ : Fin 1 => r₀)
       let U'' : Set (Cn (n - 1)) := polydisc r''
       let V_cyl : Set (Cn n) := {z ∈ repC' | projFirst 1 z ∈ U'}
       let V_star : Set (Cn n) := {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀}
       let π_C : V_cyl → U' := fun x => ⟨projFirst 1 x.1, x.2.2⟩
       let π_star : V_star → (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀) :=
         fun x => ⟨((0 : Cn 0), (projFirst 1 x.1 : Cn 1) 0),
           ⟨Metric.mem_ball_self one_pos, x.2.2⟩⟩
       IsProperMap π_C ∧
       repC' ∩ {z : Cn n | projFirst 1 z = 0} = {(0 : Cn n)} ∧
       IsConnected V_star ∧
       IsCoveringMap π_star ∧
       (∀ b : (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀),
         (π_star ⁻¹' {b}).Finite ∧ Nat.card (π_star ⁻¹' {b}) = μ) ∧
       (∀ t ∈ puncturedDisc r₀,
         ∃ N : Set ℂ, IsOpen N ∧ t ∈ N ∧ N ⊆ puncturedDisc r₀ ∧
           ∃ g : Fin μ → ℂ → Cn (n - 1),
             (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
             (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
             (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
             {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ N} =
               ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N,
                 combineCoords (Cn.mk fun _ : Fin 1 => u) (g l u) = z})) := by
  have hn1 : 1 ≤ n := one_le_ambient_of_dimWithBot_eq_one hC.1 hCdim
  by_cases hn2 : 2 ≤ n
  · obtain ⟨A, hCA_irred, hCA_pure, hCA_iso⟩ :=
      exists_swapCLE_isolated_coordKernelLq hn2 hC hCdim
    obtain ⟨r'_init, r''_init, repV_init, μ, d, hr'_init, hr''_init, hAna_init, _, hGerm_init, _,
        hμ, hd_holo_init, hd_ne_init, hProper_init, hFiber0_init, hGraphs_init, _, _, _⟩ :=
      analyticCover_core_lt_std (q := 1) le_rfl (by omega : 1 < n) hCA_pure hCA_iso
        (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : Cn n))
    let δ : ℝ := r'_init 0
    have hδ : 0 < δ := hr'_init 0
    have hr'_eq_δ : r'_init = fun _ : Fin 1 => δ := by
      ext i; fin_cases i; rfl
    obtain ⟨r_iso, hr_iso_pos, _, hd_iso⟩ :=
      oneD_isolated_zero_near_zero hδ (hr'_eq_δ ▸ hd_holo_init) (hr'_eq_δ ▸ hd_ne_init)
    let W₀ : Set (Cn n) := {z : Cn n | ‖(projFirst 1 z : Cn 1) 0‖ < r_iso}
    have hW₀o : IsOpen W₀ :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp (projFirst 1)).continuous.norm
        continuous_const
    have hW₀ : W₀ ∈ 𝓝 (0 : Cn n) := hW₀o.mem_nhds (by simpa [W₀] using hr_iso_pos)
    have h0repV_init : (0 : Cn n) ∈ repV_init :=
      (hFiber0_init.symm ▸ Set.mem_singleton (0 : Cn n)).1
    have hProper_init' := (isProperMap_rep_iff hAna_init.2.1).mp hProper_init
    obtain ⟨r'₁, r''₁, hr'₁, hr''₁, hr'₁_le, _, hCyl₁_sub, hAna₁, hGerm₁, _,
        hProper₁, hFiber0₁, hGraphs₁⟩ :=
      analyticCover_shrink (by omega : 1 ≤ n) hr'_init hr''_init hAna_init h0repV_init hμ
        hd_holo_init hd_ne_init hProper_init' hFiber0_init hGraphs_init hW₀
    let r₀ : ℝ := r'₁ 0
    have hr₀ : 0 < r₀ := hr'₁ 0
    have hr'₁_eq : r'₁ = fun _ : Fin 1 => r₀ := by
      ext i; fin_cases i; rfl
    let repC' : Set (Cn n) := repV_init ∩ cylinderSet (polydisc r'₁) (polydisc r''₁)
    have hrepC'_sub : repC' ⊆ cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r''₁) := by
      rw [← hr'₁_eq]
      exact Set.inter_subset_right
    have hAnaC' : IsAnalyticSet (cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r''₁)) repC' := by
      rw [← hr'₁_eq]
      exact hAna₁
    have hGermC' : SetGerm.ofSet repC' = C.mapCLE A := hGerm₁.trans hGerm_init
    have h0repC' : (0 : Cn n) ∈ repC' := (hFiber0₁.symm ▸ Set.mem_singleton (0 : Cn n)).1
    have hProperC' : IsProperMap
        (fun x : {z ∈ repC' | projFirst 1 z ∈ polydisc (fun _ : Fin 1 => r₀)} =>
          (⟨projFirst 1 x.1, x.2.2⟩ : polydisc (fun _ : Fin 1 => r₀))) := by
      have h1 := (isProperMap_rep_iff hAna₁.2.1).mpr hProper₁
      let eDom : {z ∈ repC' | projFirst 1 z ∈ polydisc (fun _ : Fin 1 => r₀)} ≃ₜ
          {z ∈ repV_init ∩ cylinderSet (polydisc r'₁) (polydisc r''₁) | projFirst 1 z ∈ polydisc r'₁} :=
        { toFun := fun x => ⟨x.1, x.2.1, by rw [hr'₁_eq]; exact x.2.2⟩
          invFun := fun x => ⟨x.1, x.2.1, by rw [← hr'₁_eq]; exact x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_subtype_val.subtype_mk
            (fun x => ⟨x.2.1, by rw [hr'₁_eq]; exact x.2.2⟩)
          continuous_invFun := continuous_subtype_val.subtype_mk
            (fun x => ⟨x.2.1, by rw [← hr'₁_eq]; exact x.2.2⟩) }
      let eCod : polydisc r'₁ ≃ₜ polydisc (fun _ : Fin 1 => r₀) :=
        { toFun := fun y => ⟨y.1, by rw [← hr'₁_eq]; exact y.2⟩
          invFun := fun y => ⟨y.1, by rw [hr'₁_eq]; exact y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_subtype_val.subtype_mk
            (fun y => by rw [← hr'₁_eq]; exact y.2)
          continuous_invFun := continuous_subtype_val.subtype_mk
            (fun y => by rw [hr'₁_eq]; exact y.2) }
      exact (eCod.isProperMap.comp h1).comp eDom.isProperMap
    have hFiber0C' : repC' ∩ {z : Cn n | projFirst 1 z = 0} = {(0 : Cn n)} := hFiber0₁
    have hd_punct : ∀ w' ∈ polydisc (fun _ : Fin 1 => r₀), w' ≠ 0 → d w' ≠ 0 := by
      intro w' hw' hw'_ne
      have hw'_r'₁ : w' ∈ polydisc r'₁ := hr'₁_eq ▸ hw'
      have hz_cyl : combineCoords w' (0 : Cn (n - 1)) ∈ cylinderSet (polydisc r'₁) (polydisc r''₁) :=
        ⟨by simpa [projFirst_combineCoords (by omega : 1 ≤ n)] using hw'_r'₁,
         by simpa [projRest_combineCoords] using zero_mem_polydisc hr''₁⟩
      have hz_W₀ : combineCoords w' (0 : Cn (n - 1)) ∈ W₀ := hCyl₁_sub hz_cyl
      have hw'_iso : w' ∈ polydisc (fun _ : Fin 1 => r_iso) := by
        intro i; fin_cases i
        simpa [W₀, projFirst_combineCoords (by omega : 1 ≤ n)] using hz_W₀
      exact hd_iso w' hw'_iso hw'_ne
    let U'' : Set (Cn (n - 1)) := polydisc r''₁
    let V_star : Set (Cn n) := {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀}
    let π_star : V_star → (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀) :=
      fun x => ⟨((0 : Cn 0), (projFirst 1 x.1 : Cn 1) 0), ⟨Metric.mem_ball_self one_pos, x.2.2⟩⟩
    let B : Set (Cn 1) := {w' : Cn 1 | w' 0 ∈ puncturedDisc r₀}
    have hBU' : B ⊆ {w' ∈ polydisc r'₁ | d w' ≠ 0} := by
      intro w' hw'
      have hw'_U' : w' ∈ polydisc (fun _ : Fin 1 => r₀) := by
        rw [← lineC1_proj_zero w', lineC1_mem_polydisc_iff]
        exact hw'.1
      have hw'_ne : w' ≠ 0 := by
        intro h0
        apply hw'.2
        rw [h0]; rfl
      exact ⟨hr'₁_eq ▸ hw'_U', hd_punct w' hw'_U' hw'_ne⟩
    have hGraphs₁_cont :
        ∀ w' ∈ polydisc r'₁, d w' ≠ 0 →
          ∃ N : Set (Cn 1), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r'₁ \ {u : Cn 1 | d u = 0} ∧
            ∃ g : Fin μ → Cn 1 → Cn (n - 1),
              (∀ l : Fin μ, ContinuousOn (g l) N) ∧
              (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r''₁) ∧
              (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
              repC' ∩ cylinderSet N (polydisc r''₁) =
                ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z} := by
      intro w' hw' hdw'
      obtain ⟨N, hNo, hw'N, hNU', g, hg_diff, hg_mem, hg_inj, hrep_eq⟩ := hGraphs₁ w' hw' hdw'
      exact ⟨N, hNo, hw'N, hNU', g, fun l => (hg_diff l).continuousOn, hg_mem, hg_inj, hrep_eq⟩
    have hsub_pd : polydisc r'₁ ⊆ polydisc r'_init := fun u hu i => lt_of_lt_of_le (hu i) (hr'₁_le i)
    have hd_cont₁ : ContinuousOn d (polydisc r'₁) := (hd_holo_init.mono hsub_pd).continuousOn
    have hCovB := localGraphs_isCoveringMap_restrict (by omega : 1 ≤ n)
      (isOpen_polydisc r'₁) (isOpen_polydisc r''₁) hAna₁.2.1 hd_cont₁ hGraphs₁_cont hBU'
    let eB : B ≃ₜ (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀) :=
      { toFun := fun w => ⟨((0 : Cn 0), w.1 0), ⟨Metric.mem_ball_self one_pos, w.2⟩⟩
        invFun := fun b => ⟨lineC1 b.1.2, by
          change lineC1 b.1.2 0 ∈ puncturedDisc r₀
          rw [lineC1_apply_zero]
          exact b.2.2⟩
        left_inv := fun w => Subtype.ext (lineC1_proj_zero w.1)
        right_inv := fun b => Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
        continuous_toFun := Continuous.subtype_mk
          (Continuous.prodMk continuous_const
            ((EuclideanSpace.proj (𝕜 := ℂ) 0).continuous.comp continuous_subtype_val))
          (fun w => ⟨Metric.mem_ball_self one_pos, w.2⟩)
        continuous_invFun :=
          (lineC1.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
            (fun b => by
              change lineC1 b.1.2 0 ∈ puncturedDisc r₀
              rw [lineC1_apply_zero]
              exact b.2.2) }
    have hCov_star : IsCoveringMap π_star := hCovB.1.homeomorph_comp eB
    have hCard_star : ∀ b : (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀),
        (π_star ⁻¹' {b}).Finite ∧ Nat.card (π_star ⁻¹' {b}) = μ := by
      intro b
      have hfib_eq : π_star ⁻¹' {b} =
          ((fun x : V_star => (⟨projFirst 1 x.1, x.2.2⟩ : B)) ⁻¹' {eB.symm b}) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        change eB ⟨projFirst 1 x.1, x.2.2⟩ = b ↔ ⟨projFirst 1 x.1, x.2.2⟩ = eB.symm b
        exact eB.toEquiv.eq_symm_apply.symm
      rw [hfib_eq]
      obtain ⟨e⟩ := hCovB.2.1 (eB.symm b)
      have : Finite ((fun x : V_star => (⟨projFirst 1 x.1, x.2.2⟩ : B)) ⁻¹' {eB.symm b}) :=
        Finite.of_equiv (Fin μ) e.symm
      refine ⟨Set.toFinite _, ?_⟩
      exact (Nat.card_congr e).trans (Nat.card_fin μ)
    have hLocal_star : ∀ t ∈ puncturedDisc r₀,
        ∃ N : Set ℂ, IsOpen N ∧ t ∈ N ∧ N ⊆ puncturedDisc r₀ ∧
          ∃ g : Fin μ → ℂ → Cn (n - 1),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ N} =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N,
                combineCoords (Cn.mk fun _ : Fin 1 => u) (g l u) = z} := by
      intro t ht
      have hw'_mem : lineC1 t ∈ polydisc r'₁ := hr'₁_eq ▸ (lineC1_mem_polydisc_iff.mpr ht.1)
      have hw'_ne : lineC1 t ≠ 0 := by
        intro h0; apply ht.2
        have := congrArg (fun w : Cn 1 => w 0) h0
        simpa [lineC1_apply_zero] using this
      have hdw' : d (lineC1 t) ≠ 0 := hd_punct (lineC1 t) (hr'₁_eq ▸ hw'_mem) hw'_ne
      obtain ⟨N₁, hN₁o, htN₁, _, g₁, hg₁_diff, hg₁_mem, hg₁_inj, hrep₁_eq⟩ :=
        hGraphs₁ (lineC1 t) hw'_mem hdw'
      let N : Set ℂ := (lineC1 ⁻¹' N₁) ∩ puncturedDisc r₀
      have hNo : IsOpen N := (hN₁o.preimage lineC1.continuous).inter (isOpen_puncturedDisc r₀)
      have htN : t ∈ N := ⟨htN₁, ht⟩
      have hN_sub : N ⊆ puncturedDisc r₀ := Set.inter_subset_right
      let g : Fin μ → ℂ → Cn (n - 1) := fun l u => g₁ l (lineC1 u)
      refine ⟨N, hNo, htN, hN_sub, g, ?_, ?_, ?_, ?_⟩
      · intro l
        exact (hg₁_diff l).comp lineC1.differentiable.differentiableOn fun u hu => hu.1
      · intro l u hu
        exact hg₁_mem l (lineC1 u) hu.1
      · intro l₁ l₂ hne u hu
        exact hg₁_inj l₁ l₂ hne (lineC1 u) hu.1
      · ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨hz_rep, hz_N⟩
          have hpf_N₁ : projFirst 1 z ∈ N₁ := by
            rw [← lineC1_proj_zero (projFirst 1 z)]
            exact hz_N.1
          have hpr_U'' : projRest 1 z ∈ U'' := (hrepC'_sub hz_rep).2
          have hz_in : z ∈ repC' ∩ cylinderSet N₁ (polydisc r''₁) := ⟨hz_rep, hpf_N₁, hpr_U''⟩
          rw [hrep₁_eq, Set.mem_iUnion] at hz_in
          obtain ⟨l, u', hu'N₁, hu'z⟩ := hz_in
          have hu'_eq : u' = projFirst 1 z := by
            have := congrArg (projFirst 1) hu'z
            simpa [projFirst_combineCoords (by omega : 1 ≤ n)] using this
          let u : ℂ := (projFirst 1 z : Cn 1) 0
          have hu_line : lineC1 u = u' := by rw [hu'_eq, lineC1_proj_zero]
          refine ⟨l, u, hz_N, ?_⟩
          change combineCoords (lineC1 u) (g₁ l (lineC1 u)) = z
          rw [hu_line]
          exact hu'z
        · rintro ⟨l, u, huN, rfl⟩
          have hz_in : combineCoords (lineC1 u) (g l u) ∈ repC' ∩ cylinderSet N₁ (polydisc r''₁) := by
            rw [hrep₁_eq]
            exact Set.mem_iUnion.mpr ⟨l, lineC1 u, huN.1, rfl⟩
          refine ⟨hz_in.1, ?_⟩
          have hpf : (projFirst 1 (combineCoords (Cn.mk fun _ : Fin 1 => u) (g l u)) : Cn 1) 0 = u := by
            rw [projFirst_combineCoords (by omega : 1 ≤ n)]
          rw [hpf]
          exact huN
    obtain ⟨K, U, e, hDisj, hUnion, hOpenConn, hCovParts, hSum⟩ :=
      coveringPunctured_ball_decomp (t₀ := (0 : Cn 0)) one_pos hr₀ μ hCov_star hCard_star
    have hK_pos : 0 < K := by
      by_contra hK0
      have hKeq : K = 0 := by omega
      subst hKeq
      simp at hSum
      omega
    let W : Fin K → Set (Cn n) := fun k => (Subtype.val '' U k) ∪ {(0 : Cn n)}
    have hW_ana_set : ∀ k : Fin K,
        IsAnalyticSet (cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r''₁)) (W k) := by
      intro k
      refine component_union_zero_isAnalyticSet hn2 hr₀ hr''₁ hrepC'_sub h0repC' hFiber0C'
        hProperC' (fun t ht => let ⟨N, hNo, htN, hN_sub, g, hg⟩ := hLocal_star t ht
          ⟨N, hNo, htN, hN_sub, μ, g, hg⟩)
        rfl (hOpenConn k).1 (hCovParts k).1 ?_
      intro t ht
      let b : (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀) :=
        ⟨((0 : Cn 0), t), ⟨Metric.mem_ball_self one_pos, ht⟩⟩
      have hfib := (hCovParts k).2.2 b
      let fibEquiv : {y : V_star | y ∈ U k ∧ (projFirst 1 y.1 : Cn 1) 0 = t} ≃
          ((fun y : U k => π_star y.1) ⁻¹' {b}) :=
        { toFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext (Prod.ext (Subsingleton.elim _ _) y.2.2)⟩
          invFun := fun y => ⟨y.1.1, y.1.2, congrArg (fun p => p.1.2) y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Finite ((fun y : U k => π_star y.1) ⁻¹' {b}) := hfib.1.to_subtype
      have : Finite {y : V_star | y ∈ U k ∧ (projFirst 1 y.1 : Cn 1) 0 = t} :=
        Finite.of_equiv _ fibEquiv.symm
      refine ⟨Set.toFinite _, ?_⟩
      rw [Nat.card_congr fibEquiv]
      exact hfib.2
    have hW_ana : ∀ k : Fin K, (SetGerm.ofSet (W k) : SetGerm0 n).IsAnalyticGerm := fun k =>
      ⟨cylinderSet (polydisc (fun _ : Fin 1 => r₀)) (polydisc r''₁), W k,
        ⟨by simpa using zero_mem_polydisc (fun _ => hr₀),
         by simpa using zero_mem_polydisc hr''₁⟩, hW_ana_set k, rfl⟩
    have hrep_union : repC' = ⋃ k : Fin K, W k := by
      ext z
      constructor
      · intro hz
        by_cases hz0 : z = 0
        · exact Set.mem_iUnion.mpr ⟨⟨0, hK_pos⟩, Or.inr hz0⟩
        · have hpf_ne : projFirst 1 z ≠ 0 := by
            intro hpf0
            have hmem : z ∈ repC' ∩ {z : Cn n | projFirst 1 z = 0} := ⟨hz, hpf0⟩
            rw [hFiber0C', Set.mem_singleton_iff] at hmem
            exact hz0 hmem
          have hz0_ne : (projFirst 1 z : Cn 1) 0 ≠ 0 := by
            intro h0
            apply hpf_ne
            rw [← lineC1_proj_zero (projFirst 1 z), h0, map_zero]
          have hz_pd : (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀ :=
            ⟨lineC1_mem_polydisc_iff.mp (by rw [lineC1_proj_zero]; exact (hrepC'_sub hz).1), hz0_ne⟩
          have hzV : z ∈ V_star := ⟨hz, hz_pd⟩
          have hmem_univ : (⟨z, hzV⟩ : V_star) ∈ (⋃ k : Fin K, U k) := by
            rw [hUnion]; trivial
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem_univ
          exact Set.mem_iUnion.mpr ⟨k, Or.inl ⟨⟨z, hzV⟩, hk, rfl⟩⟩
      · intro hzU
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hzU
        rcases hk with ⟨y, _, rfl⟩ | rfl
        · exact y.2.1
        · exact h0repC'
    have hCA_sup : C.mapCLE A = (Finset.univ : Finset (Fin K)).sup (fun k => SetGerm.ofSet (W k)) := by
      rw [← hGermC', hrep_union, ← ofSet_iUnion_fin]
    obtain ⟨k₀, _, hk₀_le⟩ := irred_le_of_le_finset_sup hCA_irred Finset.univ
      (fun k => (SetGerm.ofSet (W k) : SetGerm0 n)) (fun k _ => hW_ana k) hCA_sup.le
    rw [← hGermC', SetGerm.ofSet_le_iff] at hk₀_le
    obtain ⟨S_nhd, hS_mem, hS_imp⟩ := Filter.eventually_iff_exists_mem.mp hk₀_le
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hS_mem
    have hK_uniq : ∀ k : Fin K, k = k₀ := by
      intro k₁
      by_contra hk_ne
      obtain ⟨s, hs_pos, hs_prop⟩ :=
        exists_norm_lt_of_proper_fiber0 hr₀ hrepC'_sub hFiber0C' hProperC' hρ_pos
      let t_val : ℝ := min (r₀ / 2) (s / 2)
      have ht_pos : 0 < t_val := lt_min (half_pos hr₀) (half_pos hs_pos)
      let t : ℂ := (t_val : ℂ)
      have ht_norm : ‖t‖ = t_val := by simp [t, Real.norm_of_nonneg ht_pos.le]
      have ht_pd : t ∈ puncturedDisc r₀ := by
        refine ⟨?_, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
        rw [disc, Metric.mem_ball, dist_zero_right, ht_norm]
        linarith [min_le_left (r₀ / 2) (s / 2)]
      have ht_s : ‖t‖ < s := by
        rw [ht_norm]
        linarith [min_le_right (r₀ / 2) (s / 2)]
      let b : (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀) :=
        ⟨((0 : Cn 0), t), ⟨Metric.mem_ball_self one_pos, ht_pd⟩⟩
      have hfib := (hCovParts k₁).2.2 b
      have : Finite ((fun y : U k₁ => π_star y.1) ⁻¹' {b}) := hfib.1.to_subtype
      have hpos_card : 0 < Nat.card ((fun y : U k₁ => π_star y.1) ⁻¹' {b}) := by
        rw [hfib.2]; exact (hCovParts k₁).1
      obtain ⟨⟨⟨y₁, hy₁U⟩, hy₁_eq⟩⟩ := (Nat.card_pos_iff.mp hpos_card).1
      have hy₁_pf : (projFirst 1 y₁.1 : Cn 1) 0 = t := congrArg (fun p => p.1.2) hy₁_eq
      have hy₁_norm : ‖y₁.1‖ < ρ :=
        hs_prop y₁.1 y₁.2.1 (by simpa [hy₁_pf] using ht_s)
      have hy₁_W : y₁.1 ∈ W k₀ :=
        hS_imp y₁.1 (hρ_sub (by simpa [Metric.mem_ball, dist_zero_right] using hy₁_norm)) y₁.2.1
      have hy₁_ne0 : y₁.1 ≠ 0 := by
        intro h0
        have hpf0 : (projFirst 1 y₁.1 : Cn 1) 0 = 0 := by rw [h0, map_zero]; rfl
        rw [hy₁_pf] at hpf0
        exact ht_pd.2 hpf0
      have hy₁U₀ : y₁ ∈ U k₀ := by
        rcases hy₁_W with ⟨y₀, hy₀U, hy₀_eq⟩ | h0
        · convert hy₀U using 1; exact Subtype.ext hy₀_eq.symm
        · exact absurd h0 hy₁_ne0
      exact Set.disjoint_left.mp (hDisj hk_ne) hy₁U hy₁U₀
    have hUk₀_univ : U k₀ = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      have hy : y ∈ ⋃ k : Fin K, U k := by rw [hUnion]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
      rwa [hK_uniq k] at hk
    have hVstar_eq : V_star = Subtype.val '' U k₀ := by
      rw [hUk₀_univ, Set.image_univ, Subtype.range_coe]
    have hConn_star : IsConnected V_star := by
      rw [hVstar_eq]
      exact (hOpenConn k₀).2.image Subtype.val continuous_subtype_val.continuousOn
    exact ⟨A, r₀, r''₁, repC', μ, hn1, hr₀, hr''₁, hrepC'_sub, hAnaC', hGermC', h0repC', hμ,
      hProperC', hFiber0C', hConn_star, hCov_star, hCard_star, hLocal_star⟩
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hC_top : C = ⊤ := (SetGerm.isVarietyGerm_self_iff_eq_top C).mp ⟨hC.1, hCdim⟩
    let A : Cn 1 ≃L[ℂ] Cn 1 := ContinuousLinearEquiv.refl ℂ (Cn 1)
    let r₀ : ℝ := 1
    let r'' : Fin (1 - 1) → ℝ := fun _ => 1
    let repC' : Set (Cn 1) := polydisc (fun _ : Fin 1 => r₀)
    let U' : Set (Cn 1) := polydisc (fun _ : Fin 1 => r₀)
    let U'' : Set (Cn (1 - 1)) := polydisc r''
    let V_cyl : Set (Cn 1) := {z ∈ repC' | projFirst 1 z ∈ U'}
    let V_star : Set (Cn 1) := {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ puncturedDisc r₀}
    let π_C : V_cyl → U' := fun x => ⟨projFirst 1 x.1, x.2.2⟩
    let π_star : V_star → (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀) :=
      fun x => ⟨((0 : Cn 0), (projFirst 1 x.1 : Cn 1) 0), ⟨Metric.mem_ball_self one_pos, x.2.2⟩⟩
    have hr''_pos : ∀ j : Fin (1 - 1), 0 < r'' j := fun j => Fin.elim0 (Fin.cast (Nat.sub_self 1) j)
    have hCyl_eq : cylinderSet U' U'' = U' := cylinderSet_eq_polydisc_of_eq _ r''
    have hAna : IsAnalyticSet (cylinderSet U' U'') repC' := by
      rw [hCyl_eq]
      exact isAnalyticSet_self (isOpen_polydisc _)
    have hGerm : SetGerm.ofSet repC' = C.mapCLE A := by
      have hCA : C.mapCLE A = C := by
        induction C using Quotient.inductionOn' with
        | h X =>
          change SetGerm.ofSet (A '' X) = SetGerm.ofSet X
          congr 1; ext z; simp [A]
      rw [hCA, hC_top]
      change SetGerm.ofSet repC' = SetGerm.ofSet Set.univ
      rw [SetGerm.ofSet_eq_iff_nhd]
      exact ⟨repC', isOpen_polydisc _, zero_mem_polydisc (fun _ => zero_lt_one), by simp⟩
    have hProper : IsProperMap π_C := by
      let eHomeo : V_cyl ≃ₜ U' :=
        { toFun := π_C
          invFun := fun y => ⟨y.1, y.2, by rw [projFirst_self]; exact y.2⟩
          left_inv := fun x => Subtype.ext (projFirst_self x.1)
          right_inv := fun y => Subtype.ext (projFirst_self y.1)
          continuous_toFun := ((projFirst 1).continuous.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := continuous_subtype_val.subtype_mk _ }
      exact eHomeo.isProperMap
    have hFiber0 : repC' ∩ {z : Cn 1 | projFirst 1 z = 0} = {(0 : Cn 1)} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, projFirst_self, Set.mem_singleton_iff,
        and_iff_right_iff_imp]
      rintro rfl
      exact zero_mem_polydisc (fun _ => zero_lt_one)
    have hConn_star : IsConnected V_star := by
      have heq : V_star = lineC1 '' puncturedDisc 1 := by
        ext z
        simp only [V_star, Set.mem_ofPred_eq, Set.mem_image, projFirst_self, repC', r₀]
        constructor
        · rintro ⟨_, hz_pd⟩
          exact ⟨z 0, hz_pd, lineC1_proj_zero z⟩
        · rintro ⟨t, ht_pd, rfl⟩
          exact ⟨lineC1_mem_polydisc_iff.mpr ht_pd.1, ht_pd⟩
      rw [heq]
      exact (isConnected_puncturedDisc one_pos).image lineC1 lineC1.continuous.continuousOn
    let eStar : V_star ≃ₜ (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀) :=
      { toFun := π_star
        invFun := fun b => ⟨lineC1 b.1.2, lineC1_mem_polydisc_iff.mpr b.2.2.1, b.2.2⟩
        left_inv := fun x => Subtype.ext (by simp [π_star, projFirst_self, lineC1_proj_zero])
        right_inv := fun b => Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
        continuous_toFun := Continuous.subtype_mk
          (continuous_const.prodMk
            (((EuclideanSpace.proj (𝕜 := ℂ) 0).comp (projFirst 1)).continuous.comp
              continuous_subtype_val)) _
        continuous_invFun :=
          (lineC1.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
    have hCov_star : IsCoveringMap π_star := homeomorph_isCoveringMap eStar
    have hCard_star : ∀ b : (Metric.ball (0 : Cn 0) 1 ×ˢ puncturedDisc r₀),
        (π_star ⁻¹' {b}).Finite ∧ Nat.card (π_star ⁻¹' {b}) = 1 := by
      intro b
      have hfib_eq : π_star ⁻¹' {b} = {eStar.symm b} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact eStar.toEquiv.eq_symm_apply.symm
      rw [hfib_eq]
      exact ⟨Set.finite_singleton _, Nat.card_unique⟩
    have hLocal_star : ∀ t ∈ puncturedDisc r₀,
        ∃ N : Set ℂ, IsOpen N ∧ t ∈ N ∧ N ⊆ puncturedDisc r₀ ∧
          ∃ g : Fin 1 → ℂ → Cn (1 - 1),
            (∀ l : Fin 1, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin 1, ∀ u ∈ N, g l u ∈ U'') ∧
            (∀ l₁ l₂ : Fin 1, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            {z ∈ repC' | (projFirst 1 z : Cn 1) 0 ∈ N} =
              ⋃ l : Fin 1, {z : Cn 1 | ∃ u ∈ N,
                combineCoords (Cn.mk fun _ : Fin 1 => u) (g l u) = z} := by
      intro t ht
      refine ⟨puncturedDisc r₀, isOpen_puncturedDisc r₀, ht, Set.Subset.rfl, fun _ _ => 0,
        fun _ => differentiableOn_const 0,
        fun _ _ _ j => Fin.elim0 (Fin.cast (Nat.sub_self 1) j),
        fun l₁ l₂ hne => (hne (Subsingleton.elim l₁ l₂)).elim, ?_⟩
      ext z
      simp only [Set.mem_ofPred_eq, projFirst_self, Set.mem_iUnion, exists_const]
      constructor
      · rintro ⟨_, hz_pd⟩
        refine ⟨z 0, hz_pd, ?_⟩
        apply Cn.ext; intro k; fin_cases k; simp [combineCoords]
      · rintro ⟨u, hu_pd, rfl⟩
        have heq_u : combineCoords (Cn.mk fun _ : Fin 1 => u) (0 : Cn (1 - 1)) = lineC1 u := by
          apply Cn.ext; intro k; fin_cases k; simp [combineCoords, lineC1]
        rw [heq_u]
        exact ⟨lineC1_mem_polydisc_iff.mpr hu_pd.1, hu_pd⟩
    exact ⟨A, r₀, r'', repC', 1, hn1, one_pos, hr''_pos, by rw [hCyl_eq], hAna, hGerm,
      zero_mem_polydisc (fun _ => one_pos), le_rfl, hProper, hFiber0, hConn_star, hCov_star,
      hCard_star, hLocal_star⟩

end Catlin.Standard.AnalyticGeometry.Curve.IrredCurveCover
