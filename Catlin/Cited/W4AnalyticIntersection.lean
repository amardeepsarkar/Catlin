import Catlin.C87.W6a.Setting
import Catlin.Standard.AnalyticGeometry.W4AnalyticIntersection
import Catlin.Cited.AnalyticGerms
import Catlin.Cited.CurveGerm
import Catlin.Cited.HolomorphicInverseFunction

/-!
# Catlin.Cited.W4AnalyticIntersection

Foundational result `found:W4-analytic-intersection` (Chapter W4 Foundations):
dimension of intersections of complex submanifolds with complex affine subspaces, and existence of
nonconstant holomorphic curves in positive-dimensional complex-analytic germs.

* `Catlin.Cited.w4AnalyticIntersection`: canonical `found:W4-analytic-intersection` theorem
  (derived from `Catlin.Cited.analyticGerms_core_decomp`, `Catlin.Cited.analyticGerms_core_dimDrop`,
  `Catlin.Cited.analyticGerms_core_krull`, `Catlin.Cited.curveGerm_core_ab`, and
  `Catlin.Cited.holomorphicInverseFunction_local_bijective`).
* Proved projections and downstream adapters (0 additional `sorry`s):
  `w4AnalyticIntersection_dim`, `w4AnalyticIntersection_dim_gr`,
  `w4AnalyticIntersection_dim_range`, `w4AnalyticIntersection_curve`,
  `w4AnalyticIntersection_submanifold_affine_curve`,
  `w4AnalyticIntersection_biholomorph_injective`, and
  `w4AnalyticIntersection_biholomorph_tailSubspace` (for `c84:aux:W4-main-4`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.W4AnalyticIntersection

namespace Catlin.Cited

section W4AnalyticIntersectionHelpers

open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.CurveGerm

/-! ### 0a. Local biholomorphism order and component transfer helpers -/

private theorem comapGerm_mono {n : ℕ} {z₁ z₂ : Cn n} {Ψ : Cn n → Cn n}
    (hΨ_cont : ContinuousAt Ψ z₂) (hΨ_pt : Ψ z₂ = z₁) {V₁ V₂ : SetGerm n z₁}
    (hV : V₁ ≤ V₂) :
    comapGerm Ψ hΨ_cont hΨ_pt V₁ ≤ comapGerm Ψ hΨ_cont hΨ_pt V₂ := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change (SetGerm.ofSet X₁ : SetGerm n z₁) ≤ SetGerm.ofSet X₂ at hV
      rw [SetGerm.ofSet_le_iff] at hV
      change comapGerm Ψ hΨ_cont hΨ_pt (SetGerm.ofSet X₁) ≤
        comapGerm Ψ hΨ_cont hΨ_pt (SetGerm.ofSet X₂)
      rw [comapGerm_ofSet, comapGerm_ofSet, SetGerm.ofSet_le_iff]
      have ht : Filter.Tendsto Ψ (𝓝 z₂) (𝓝 z₁) := hΨ_pt ▸ hΨ_cont.tendsto
      exact ht.eventually hV

private theorem comapGerm_le_iff {n : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n}
    {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) (V₁ V₂ : SetGerm n z₁) :
    comapGerm Ψ h.continuousAt_bwd h.inv_pt V₁ ≤
        comapGerm Ψ h.continuousAt_bwd h.inv_pt V₂ ↔
      V₁ ≤ V₂ := by
  constructor
  · intro hle
    have hback := comapGerm_mono h.continuousAt_fwd h.map_pt hle
    rwa [h.comapGerm_symm_comp, h.comapGerm_symm_comp] at hback
  · exact comapGerm_mono h.continuousAt_bwd h.inv_pt

private theorem comapGerm_inf {n : ℕ} {z₁ z₂ : Cn n} {Ψ : Cn n → Cn n}
    (hΨ_cont : ContinuousAt Ψ z₂) (hΨ_pt : Ψ z₂ = z₁) (V₁ V₂ : SetGerm n z₁) :
    comapGerm Ψ hΨ_cont hΨ_pt (V₁ ⊓ V₂) =
      comapGerm Ψ hΨ_cont hΨ_pt V₁ ⊓ comapGerm Ψ hΨ_cont hΨ_pt V₂ := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.ofSet (Ψ ⁻¹' (X₁ ∩ X₂)) = SetGerm.ofSet (Ψ ⁻¹' X₁ ∩ Ψ ⁻¹' X₂)
      rfl

private theorem comapGerm_eq_bot_iff {n : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n}
    {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) (V : SetGerm n z₁) :
    comapGerm Ψ h.continuousAt_bwd h.inv_pt V = ⊥ ↔ V = ⊥ := by
  rw [← comapGerm_bot Ψ h.continuousAt_bwd h.inv_pt]
  exact h.comapGerm_injective.eq_iff

private theorem comapGerm_mem_irredComponents_iff {n : ℕ} {U₁ U₂ : Set (Cn n)}
    {z₁ z₂ : Cn n} {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ)
    (C V : SetGerm n z₁) :
    C ∈ V.irredComponents ↔
      comapGerm Ψ h.continuousAt_bwd h.inv_pt C ∈
        (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).irredComponents := by
  constructor
  · rintro ⟨hCirred, hCV, hCmax⟩
    refine ⟨(isIrreducibleAnalyticGerm_comapGerm_iff h C).mpr hCirred,
      (comapGerm_le_iff h C V).mpr hCV, ?_⟩
    intro W' hW'irr hCW' hW'V
    let W : SetGerm n z₁ := comapGerm Φ h.continuousAt_fwd h.map_pt W'
    have hW_eq : comapGerm Ψ h.continuousAt_bwd h.inv_pt W = W' :=
      h.symm.comapGerm_symm_comp W'
    have hWirr : W.IsIrreducibleAnalyticGerm :=
      (isIrreducibleAnalyticGerm_comapGerm_iff h.symm W').mpr hW'irr
    have hCW : C ≤ W := (comapGerm_le_iff h C W).mp (hW_eq.symm ▸ hCW')
    have hWV : W ≤ V := (comapGerm_le_iff h W V).mp (hW_eq.symm ▸ hW'V)
    have heq : C = W := hCmax W hWirr hCW hWV
    rw [heq, hW_eq]
  · rintro ⟨hC'irr, hC'V', hC'max⟩
    refine ⟨(isIrreducibleAnalyticGerm_comapGerm_iff h C).mp hC'irr,
      (comapGerm_le_iff h C V).mp hC'V', ?_⟩
    intro W hWirr hCW hWV
    have hW'irr : (comapGerm Ψ h.continuousAt_bwd h.inv_pt W).IsIrreducibleAnalyticGerm :=
      (isIrreducibleAnalyticGerm_comapGerm_iff h W).mpr hWirr
    have hC'W' : comapGerm Ψ h.continuousAt_bwd h.inv_pt C ≤
        comapGerm Ψ h.continuousAt_bwd h.inv_pt W :=
      (comapGerm_le_iff h C W).mpr hCW
    have hW'V' : comapGerm Ψ h.continuousAt_bwd h.inv_pt W ≤
        comapGerm Ψ h.continuousAt_bwd h.inv_pt V :=
      (comapGerm_le_iff h W V).mpr hWV
    exact h.comapGerm_injective (hC'max _ hW'irr hC'W' hW'V')

private theorem comapGerm_irredComponents_nonempty_iff {n : ℕ} {U₁ U₂ : Set (Cn n)}
    {z₁ z₂ : Cn n} {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ)
    (V : SetGerm n z₁) :
    (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).irredComponents.Nonempty ↔
      V.irredComponents.Nonempty := by
  constructor
  · rintro ⟨C', hC'⟩
    refine ⟨comapGerm Φ h.continuousAt_fwd h.map_pt C', ?_⟩
    rw [comapGerm_mem_irredComponents_iff h, h.symm.comapGerm_symm_comp]
    exact hC'
  · rintro ⟨C, hC⟩
    exact ⟨comapGerm Ψ h.continuousAt_bwd h.inv_pt C,
      (comapGerm_mem_irredComponents_iff h C V).mp hC⟩

/-! ### 0b. Analyticity of `HoloGerm.zeroGerm` and iterated Krull bound -/

private theorem holoGerm_zeroGerm_isAnalyticGerm {n : ℕ} (g : HoloGerm n) :
    g.zeroGerm.IsAnalyticGerm := by
  let U : Set (Cn n) := g.repDom
  let X : Set (Cn n) := {z ∈ U | g.repFn z = 0}
  refine ⟨U, X, g.zero_mem_repDom, ⟨g.isOpen_repDom, Set.inter_subset_left, fun p hp => ?_⟩, ?_⟩
  · refine ⟨U, g.isOpen_repDom, hp, Set.Subset.rfl, 1, fun _ z => g.repFn z,
      fun _ => g.differentiableOn_repFn, ?_⟩
    ext z
    simp only [X, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hzU, hgz⟩, _⟩ => ⟨hzU, fun _ => hgz⟩,
      fun ⟨hzU, hgz⟩ => ⟨⟨hzU, hgz 0⟩, hzU⟩⟩
  · rw [HoloGerm.zeroGerm, SetGerm.ofSet_eq_iff_nhd]
    refine ⟨U, g.isOpen_repDom, g.zero_mem_repDom, ?_⟩
    ext z
    simp only [X, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hzU, hgz⟩, _⟩ => ⟨hgz, hzU⟩,
      fun ⟨hgz, hzU⟩ => ⟨⟨hzU, hgz⟩, hzU⟩⟩

private theorem isAnalyticGerm_fin_zeroGerm {n k : ℕ} (f : Fin k → HoloGerm n) :
    (SetGerm.ofSet {z : Cn n | ∀ i : Fin k, (f i).repFn z = 0} : SetGerm0 n).IsAnalyticGerm := by
  induction k with
  | zero =>
    have huniv : ({z : Cn n | ∀ i : Fin 0, (f i).repFn z = 0} : Set (Cn n)) = Set.univ := by
      ext z; simp
    rw [huniv, SetGerm.ofSet_univ]
    exact SetGerm.isAnalyticGerm_top
  | succ k ih =>
    let f' : Fin k → HoloGerm n := fun i => f i.castSucc
    have hsplit : {z : Cn n | ∀ i : Fin (k + 1), (f i).repFn z = 0} =
        {z : Cn n | ∀ i : Fin k, (f' i).repFn z = 0} ∩
          {z : Cn n | (f (Fin.last k)).repFn z = 0} := by
      ext z
      simp only [Set.mem_inter_iff, Fin.forall_fin_succ']
      rfl
    rw [hsplit, SetGerm.ofSet_inter]
    exact (ih f').inf (holoGerm_zeroGerm_isAnalyticGerm (f (Fin.last k)))

private theorem holoGerms_inter_dim_ge {n q s : ℕ} {V : SetGerm0 n}
    (hV : V.IsPureVarietyGerm q) :
    ∀ (f : Fin s → HoloGerm n), (∀ i : Fin s, f i ∈ maxIdeal n) →
      ∀ C ∈ (V ⊓ SetGerm.ofSet {z : Cn n | ∀ i : Fin s, (f i).repFn z = 0}).irredComponents,
        ((q - s : ℕ) : WithBot ℕ) ≤ C.dimWithBot := by
  induction s with
  | zero =>
    intro f _
    have htop : (SetGerm.ofSet {z : Cn n | ∀ i : Fin 0, (f i).repFn z = 0} : SetGerm0 n) = ⊤ := by
      rw [← SetGerm.ofSet_univ]
      congr 1
      ext z
      simp
    rw [htop, inf_top_eq]
    intro C hC
    rw [hV.2 C hC, Nat.sub_zero]
  | succ s ih =>
    intro f hf
    let f' : Fin s → HoloGerm n := fun i => f i.castSucc
    let Zs : SetGerm0 n := SetGerm.ofSet {z : Cn n | ∀ i : Fin s, (f' i).repFn z = 0}
    let V_prev : SetGerm0 n := V ⊓ Zs
    let g_last : HoloGerm n := f (Fin.last s)
    have hsplit_set : {z : Cn n | ∀ i : Fin (s + 1), (f i).repFn z = 0} =
        {z : Cn n | ∀ i : Fin s, (f' i).repFn z = 0} ∩ {z : Cn n | g_last.repFn z = 0} := by
      ext z
      simp only [Set.mem_inter_iff, Fin.forall_fin_succ']
      rfl
    have hV_prev_ana : V_prev.IsAnalyticGerm := hV.1.1.inf (isAnalyticGerm_fin_zeroGerm f')
    have hV_curr_eq : V ⊓ SetGerm.ofSet {z : Cn n | ∀ i : Fin (s + 1), (f i).repFn z = 0} =
        V_prev ⊓ g_last.zeroGerm := by
      rw [hsplit_set, SetGerm.ofSet_inter]
      change V ⊓ (Zs ⊓ g_last.zeroGerm) = (V ⊓ Zs) ⊓ g_last.zeroGerm
      rw [inf_assoc]
    rw [hV_curr_eq]
    intro C hC
    obtain ⟨hfin_prev, hsup_prev, _, _⟩ := analyticGerms_core_decomp V_prev hV_prev_ana
    have hC_le_prev : C ≤ V_prev := le_trans hC.2.1 inf_le_left
    rw [hsup_prev] at hC_le_prev
    obtain ⟨W, hWmem, hCW⟩ := irred_le_of_le_finset_sup hC.1 hfin_prev.toFinset id
      (fun W' hW' => (hfin_prev.mem_toFinset.mp hW').1.1) hC_le_prev
    have hWcomp : W ∈ V_prev.irredComponents := hfin_prev.mem_toFinset.mp hWmem
    have hk := analyticGerms_core_krull hV_prev_ana (hf (Fin.last s)) C hC W hWcomp hCW
    have hW_ge := ih f' (fun i => hf i.castSucc) W hWcomp
    have hW_ne : W.dimWithBot ≠ ⊥ := (analyticGerms_core_decomp W hWcomp.1.1).2.2.2 hWcomp.1.2.1
    rw [dimWithBot_eq_coe_dim_of_ne_bot hW_ne] at hW_ge
    have hW_nat : q - s ≤ W.dim := WithBot.coe_le_coe.mp hW_ge
    have hsub_nat : q - (s + 1) ≤ W.dim - 1 := by omega
    have hsub_le : ((q - (s + 1) : ℕ) : WithBot ℕ) ≤ ((W.dim - 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr hsub_nat
    exact le_trans hsub_le hk

/-! ### 0c. Coordinate splitting helpers, straightening biholomorphism, and Part (a) -/

private noncomputable def embedRight (q m : ℕ) : Cn m →L[ℂ] Cn (q + m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Cn.mk (Fin.addCases 0 w)
      map_add' := fun w₁ w₂ => by
        apply Cn.ext
        intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp
      map_smul' := fun c w => by
        apply Cn.ext
        intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp }

@[simp] private theorem splitLeft_embedRight (q m : ℕ) (w : Cn m) :
    splitLeft q m (embedRight q m w) = 0 := by
  apply Cn.ext
  intro i
  simp [splitLeft, embedRight]

@[simp] private theorem splitRight_embedRight (q m : ℕ) (w : Cn m) :
    splitRight q m (embedRight q m w) = w := by
  apply Cn.ext
  intro j
  simp [splitRight, embedRight]

private theorem embedLeft_splitLeft_add_embedRight_splitRight (q m : ℕ) (v : Cn (q + m)) :
    embedLeft q m (splitLeft q m v) + embedRight q m (splitRight q m v) = v := by
  apply Cn.ext
  intro idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
    simp [embedLeft, embedRight, splitLeft, splitRight]

private noncomputable def cnCongr {k n : ℕ} (h : k = n) : Cn k ≃L[ℂ] Cn n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => Cn.mk (fun i => v (Fin.cast h.symm i))
      invFun := fun w => Cn.mk (fun j => w (Fin.cast h j))
      map_add' := fun _ _ => by apply Cn.ext; intro i; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro i; simp
      left_inv := fun _ => by apply Cn.ext; intro j; simp
      right_inv := fun _ => by apply Cn.ext; intro i; simp }

private theorem exists_linear_retract_on_ker {n q m : ℕ} (Sψ : Cn n →L[ℂ] Cn q)
    (hsurj : Function.Surjective Sψ.toLinearMap) (hqm : q + m = n) :
    ∃ π_K : Cn n →L[ℂ] Cn m, ∀ v : Cn n, Sψ v = 0 → π_K v = 0 → v = 0 := by
  let K : Submodule ℂ (Cn n) := LinearMap.ker Sψ.toLinearMap
  have hSψ_range : LinearMap.range Sψ.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hK_fin : Module.finrank ℂ K = m := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Sψ.toLinearMap
    rw [hSψ_range, finrank_top] at hsum
    simp only [Cn, finrank_euclideanSpace, Fintype.card_fin] at hsum
    change q + Module.finrank ℂ K = n at hsum
    omega
  obtain ⟨CK, hcK⟩ := K.exists_isCompl
  let projK : Cn n →ₗ[ℂ] K := Submodule.projectionOnto K CK hcK
  let eK : K ≃ₗ[ℂ] Cn m := LinearEquiv.ofFinrankEq K (Cn m) (by simp [Cn, hK_fin])
  refine ⟨(eK.toLinearMap.comp projK).toContinuousLinearMap, fun v hv h0 => ?_⟩
  have hvK : v ∈ K := hv
  have h1 : eK ⟨v, hvK⟩ = 0 := by
    change eK (projK v) = 0 at h0
    rwa [Submodule.projectionOnto_apply_left hcK ⟨v, hvK⟩] at h0
  have h2 : (⟨v, hvK⟩ : K) = 0 := eK.injective (h1.trans (map_zero eK).symm)
  exact congrArg Subtype.val h2

private theorem exists_straightening_biholo {n q : ℕ} {z₀ : Cn n} {X : Set (Cn n)}
    (hX : IsComplexManifoldAt q X z₀) :
    ∃ (V₁ V₂ : Set (Cn n)) (Φ Ψ : Cn n → Cn n) (P_sub : Submodule ℂ (Cn n))
      (hBi : IsLocalBiholo n V₁ V₂ z₀ 0 Φ Ψ),
      Module.finrank ℂ P_sub = q ∧
      (SetGerm.ofSet (P_sub : Set (Cn n)) : SetGerm0 n).IsPureVarietyGerm q ∧
      comapGerm Ψ hBi.continuousAt_bwd hBi.inv_pt (SetGerm.ofSet X) =
        SetGerm.ofSet (P_sub : Set (Cn n)) := by
  have hq_le : q ≤ n := hX.le_ambient
  obtain ⟨hz₀X, W, O, φ, ψ, hWo, hz₀W, hOo, hφ, hψ, himg, hleft⟩ := hX
  have hz₀_im : z₀ ∈ φ '' O := himg.symm ▸ ⟨hz₀X, hz₀W⟩
  obtain ⟨u₀, hu₀O, hu₀_eq⟩ := hz₀_im
  have hψz₀ : ψ z₀ = u₀ := by rw [← hu₀_eq, hleft u₀ hu₀O]
  let W' : Set (Cn n) := W ∩ ψ ⁻¹' O
  have hW'o : IsOpen W' := hψ.continuousOn.isOpen_inter_preimage hWo hOo
  have hz₀W' : z₀ ∈ W' := ⟨hz₀W, by simp [Set.mem_preimage, hψz₀, hu₀O]⟩
  have hφ_at : DifferentiableAt ℂ φ u₀ := hφ.differentiableAt (hOo.mem_nhds hu₀O)
  have hψ_at : DifferentiableAt ℂ ψ z₀ := hψ.differentiableAt (hWo.mem_nhds hz₀W)
  let T : Cn q →L[ℂ] Cn n := fderiv ℂ φ u₀
  let Sψ : Cn n →L[ℂ] Cn q := fderiv ℂ ψ z₀
  have hfderiv_comp : Sψ.comp T = ContinuousLinearMap.id ℂ (Cn q) := by
    have hcomp_eq : (ψ ∘ φ) =ᶠ[𝓝 u₀] id :=
      Filter.eventually_of_mem (hOo.mem_nhds hu₀O) fun u hu => hleft u hu
    have hψ_at' : DifferentiableAt ℂ ψ (φ u₀) := by rwa [hu₀_eq]
    have h1 : HasFDerivAt (ψ ∘ φ) ((fderiv ℂ ψ (φ u₀)).comp (fderiv ℂ φ u₀)) u₀ :=
      hψ_at'.hasFDerivAt.comp u₀ hφ_at.hasFDerivAt
    have h2 : HasFDerivAt (id : Cn q → Cn q) (ContinuousLinearMap.id ℂ (Cn q)) u₀ :=
      (ContinuousLinearMap.id ℂ (Cn q)).hasFDerivAt
    have huniq := (hcomp_eq.hasFDerivAt_iff.mp h1).unique h2
    change (fderiv ℂ ψ z₀).comp (fderiv ℂ φ u₀) = ContinuousLinearMap.id ℂ (Cn q)
    rwa [hu₀_eq] at huniq
  let m : ℕ := n - q
  have hqm : q + m = n := Nat.add_sub_of_le hq_le
  have hSψ_surj : Function.Surjective Sψ.toLinearMap := fun y =>
    ⟨T y, by change (Sψ.comp T) y = y; rw [hfderiv_comp]; rfl⟩
  obtain ⟨π_K, hπ_inj_K⟩ := exists_linear_retract_on_ker Sψ hSψ_surj hqm
  let E : Cn (q + m) ≃L[ℂ] Cn n := cnCongr hqm
  let Φ : Cn n → Cn n := fun z =>
    E (embedLeft q m (ψ z - u₀) + embedRight q m (π_K (z - φ (ψ z))))
  have hΦ_z₀ : Φ z₀ = 0 := by
    simp [Φ, hψz₀, hu₀_eq]
  have hψ_W' : DifferentiableOn ℂ ψ W' := hψ.mono Set.inter_subset_left
  have hφψ_W' : DifferentiableOn ℂ (fun z => φ (ψ z)) W' :=
    hφ.comp hψ_W' (fun _ hz => hz.2)
  have hΦ_diff : DifferentiableOn ℂ Φ W' :=
    E.toContinuousLinearMap.differentiable.comp_differentiableOn
      (((embedLeft q m).differentiable.comp_differentiableOn
          (hψ_W'.sub (differentiableOn_const u₀))).add
        (((embedRight q m).comp π_K).differentiable.comp_differentiableOn
          (differentiableOn_id.sub hφψ_W')))
  let L : Cn n →L[ℂ] Cn n :=
    E.toContinuousLinearMap.comp
      ((embedLeft q m).comp Sψ +
        ((embedRight q m).comp π_K).comp
          (ContinuousLinearMap.id ℂ (Cn n) - T.comp Sψ))
  have hΦ_has : HasFDerivAt Φ L z₀ := by
    have hφ_has : HasFDerivAt φ T (ψ z₀) := by
      rw [hψz₀]
      exact hφ_at.hasFDerivAt
    have hg1 : HasFDerivAt (fun z => embedLeft q m (ψ z - u₀))
        ((embedLeft q m).comp Sψ) z₀ :=
      (embedLeft q m).hasFDerivAt.comp z₀ (hψ_at.hasFDerivAt.sub_const u₀)
    have hg2 : HasFDerivAt (fun z => embedRight q m (π_K (z - φ (ψ z))))
        (((embedRight q m).comp π_K).comp
          (ContinuousLinearMap.id ℂ (Cn n) - T.comp Sψ)) z₀ :=
      ((embedRight q m).comp π_K).hasFDerivAt.comp z₀
        ((hasFDerivAt_id z₀).sub (hφ_has.comp z₀ hψ_at.hasFDerivAt))
    exact E.toContinuousLinearMap.hasFDerivAt.comp z₀ (hg1.add hg2)
  have hL_zero : ∀ v : Cn n, L v = 0 → v = 0 := by
    intro v hv0
    have hE0 : embedLeft q m (Sψ v) +
        embedRight q m (π_K (v - T (Sψ v))) = 0 := by
      apply E.injective
      simpa [L, map_zero] using hv0
    have hSψv : Sψ v = 0 := by
      have h := congrArg (splitLeft q m) hE0
      simpa using h
    have hπv : π_K v = 0 := by
      have h := congrArg (splitRight q m) hE0
      simpa [hSψv] using h
    exact hπ_inj_K v hSψv hπv
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ h12
    rw [← sub_eq_zero]
    exact hL_zero (v₁ - v₂) (by rw [map_sub, h12, sub_self])
  have hL_bij : Function.Bijective (fderiv ℂ Φ z₀) := by
    rw [hΦ_has.fderiv]
    exact ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  obtain ⟨V₁, V₂, Ψ, hV₁o, hz₀V₁, hV₁W', hV₂o, h0V₂, _, _, _, _, hΨ_diff, _, hMapsΨ,
    hLeft, hRight, _⟩ := holomorphicInverseFunction_local_bijective hW'o hz₀W' hΦ_diff hL_bij
  have h0V₂' : (0 : Cn n) ∈ V₂ := hΦ_z₀ ▸ h0V₂
  have hΨ_0 : Ψ 0 = z₀ := by
    rw [← hΦ_z₀, hLeft z₀ hz₀V₁]
  have hBi : IsLocalBiholo n V₁ V₂ z₀ 0 Φ Ψ :=
    { isOpen_left := hV₁o
      isOpen_right := hV₂o
      mem_left := hz₀V₁
      mem_right := h0V₂'
      holo_fwd := hΦ_diff.mono hV₁W'
      holo_bwd := hΨ_diff
      map_pt := hΦ_z₀
      inv_pt := hΨ_0
      left_inv := Filter.eventually_of_mem (hV₁o.mem_nhds hz₀V₁) hLeft
      right_inv := Filter.eventually_of_mem (hV₂o.mem_nhds h0V₂') hRight }
  let P_sub : Submodule ℂ (Cn n) :=
    LinearMap.ker ((splitRight q m).toLinearMap.comp E.symm.toContinuousLinearMap.toLinearMap)
  have hP_finrank : Module.finrank ℂ P_sub = q := by
    let eP : Cn q ≃ₗ[ℂ] P_sub :=
      { toFun := fun u =>
          ⟨E (embedLeft q m u), by
            change splitRight q m (E.symm (E (embedLeft q m u))) = 0
            simp only [ContinuousLinearEquiv.symm_apply_apply, splitRight_embedLeft]⟩
        invFun := fun w => splitLeft q m (E.symm w.1)
        map_add' := fun u₁ u₂ => by
          apply Subtype.ext
          change E (embedLeft q m (u₁ + u₂)) = E (embedLeft q m u₁) + E (embedLeft q m u₂)
          rw [map_add, map_add]
        map_smul' := fun c u => by
          apply Subtype.ext
          change E (embedLeft q m (c • u)) = c • E (embedLeft q m u)
          rw [map_smul, map_smul]
        left_inv := fun u => by
          simp only [ContinuousLinearEquiv.symm_apply_apply, splitLeft_embedLeft]
        right_inv := fun w => by
          apply Subtype.ext
          have hw : splitRight q m (E.symm w.1) = 0 := w.2
          have hsum := embedLeft_splitLeft_add_embedRight_splitRight q m (E.symm w.1)
          rw [hw, map_zero, add_zero] at hsum
          change E (embedLeft q m (splitLeft q m (E.symm w.1))) = w.1
          rw [hsum, ContinuousLinearEquiv.apply_symm_apply] }
    rw [← eP.finrank_eq]
    simp [Cn]
  have hP_irr : (SetGerm.ofSet (P_sub : Set (Cn n)) : SetGerm0 n).IsIrreducibleAnalyticGerm :=
    SetGerm.isIrreducibleAnalyticGerm_submodule P_sub
  have hP_dim : (SetGerm.ofSet (P_sub : Set (Cn n)) : SetGerm0 n).dimWithBot = (q : WithBot ℕ) := by
    rw [SetGerm.dimWithBot_submodule, hP_finrank]
  have hP_pure : (SetGerm.ofSet (P_sub : Set (Cn n)) : SetGerm0 n).IsPureVarietyGerm q := by
    refine ⟨⟨hP_irr.1, hP_dim⟩, fun W₀ hW₀ => ?_⟩
    rw [SetGerm.irredComponents_of_irreducible hP_irr, Set.mem_singleton_iff] at hW₀
    rwa [hW₀]
  have hX_comap : comapGerm Ψ hBi.continuousAt_bwd hBi.inv_pt (SetGerm.ofSet X) =
      SetGerm.ofSet (P_sub : Set (Cn n)) := by
    rw [comapGerm_ofSet, SetGerm.ofSet_eq_iff]
    let u_of : Cn n → Cn q := fun w => u₀ + splitLeft q m (E.symm w)
    have hu_of_cont : Continuous u_of :=
      continuous_const.add ((splitLeft q m).continuous.comp E.symm.continuous)
    have hu_of_0 : u_of 0 = u₀ := by simp [u_of]
    have hφ_ca : ContinuousAt φ u₀ := hφ.continuousOn.continuousAt (hOo.mem_nhds hu₀O)
    have hφu_ca : ContinuousAt (fun w => φ (u_of w)) 0 :=
      (hu_of_0 ▸ hφ_ca).comp hu_of_cont.continuousAt
    have h1 : ∀ᶠ w in 𝓝 (0 : Cn n), w ∈ V₂ := hV₂o.mem_nhds h0V₂'
    have h2 : ∀ᶠ w in 𝓝 (0 : Cn n), u_of w ∈ O :=
      hu_of_cont.continuousAt.preimage_mem_nhds (by simpa [hu_of_0] using hOo.mem_nhds hu₀O)
    have h3 : ∀ᶠ w in 𝓝 (0 : Cn n), φ (u_of w) ∈ V₁ :=
      hφu_ca.preimage_mem_nhds (by simpa [hu_of_0, hu₀_eq] using hV₁o.mem_nhds hz₀V₁)
    refine (h1.and (h2.and h3)).mono fun w ⟨hwV₂, hwO, hwV₁⟩ => propext ?_
    constructor
    · intro hwX
      have hΨw_V₁ : Ψ w ∈ V₁ := hMapsΨ hwV₂
      have hΨw_XW : Ψ w ∈ X ∩ W := ⟨hwX, (hV₁W' hΨw_V₁).1⟩
      rw [← himg] at hΨw_XW
      obtain ⟨u, huO, hu_eq'⟩ := hΨw_XW
      have hΦ_u : Φ (φ u) = E (embedLeft q m (u - u₀)) := by
        change E (embedLeft q m (ψ (φ u) - u₀) +
          embedRight q m (π_K (φ u - φ (ψ (φ u))))) = E (embedLeft q m (u - u₀))
        rw [hleft u huO, sub_self, map_zero, map_zero, add_zero]
      have hw_eq : w = E (embedLeft q m (u - u₀)) := by
        rw [← hRight w hwV₂, ← hu_eq', hΦ_u]
      change splitRight q m (E.symm w) = 0
      rw [hw_eq, ContinuousLinearEquiv.symm_apply_apply, splitRight_embedLeft]
    · intro hwP
      have hwP' : splitRight q m (E.symm w) = 0 := hwP
      let z_til : Cn n := φ (u_of w)
      have hz_til_XW : z_til ∈ X ∩ W := himg ▸ ⟨u_of w, hwO, rfl⟩
      have hz_til_X : z_til ∈ X := hz_til_XW.1
      have hΦ_til : Φ z_til = w := by
        have hsum := embedLeft_splitLeft_add_embedRight_splitRight q m (E.symm w)
        rw [hwP', map_zero, add_zero] at hsum
        have h1' : ψ z_til - u₀ = splitLeft q m (E.symm w) := by
          dsimp [z_til]
          rw [hleft (u_of w) hwO]
          simp [u_of]
        have h2' : z_til - φ (ψ z_til) = 0 := by
          dsimp [z_til]
          rw [hleft (u_of w) hwO, sub_self]
        change E (embedLeft q m (ψ z_til - u₀) + embedRight q m (π_K (z_til - φ (ψ z_til)))) = w
        rw [h1', h2', map_zero, map_zero, add_zero, hsum, ContinuousLinearEquiv.apply_symm_apply]
      have hΨ_til : Ψ w = z_til := by
        rw [← hΦ_til, hLeft z_til hwV₁]
      change Ψ w ∈ X
      rwa [hΨ_til]
  exact ⟨V₁, V₂, Φ, Ψ, P_sub, hBi, hP_finrank, hP_pure, hX_comap⟩

private theorem w4AnalyticIntersection_partA ⦃n q s : ℕ⦄ {z₀ : Cn n} {X : Set (Cn n)}
    {V_S : Submodule ℂ (Cn n)} (hX : IsComplexManifoldAt q X z₀)
    (hs : Module.finrank ℂ V_S = s) :
    let S : Set (Cn n) := {z : Cn n | z - z₀ ∈ V_S}
    let XS : SetGerm n z₀ := SetGerm.ofSet (X ∩ S)
    XS.IsAnalyticGerm ∧
    XS.irredComponents.Nonempty ∧
    (∀ C ∈ XS.irredComponents, ((q + s - n : ℕ) : WithBot ℕ) ≤ C.dimWithBot) ∧
    ((q + s - n : ℕ) : WithBot ℕ) ≤ XS.dimWithBot := by
  intro S XS
  obtain ⟨hXS_ana, hXS_ne⟩ := isAnalyticGerm_inter_affine_of_isComplexManifoldAt hX V_S
  have hs_le : s ≤ n := by
    have hle := Submodule.finrank_le V_S
    simpa [Cn, hs] using hle
  obtain ⟨V₁, V₂, Φ, Ψ, P_sub, hBi, _, hP_pure, hX_comap⟩ := exists_straightening_biholo hX
  obtain ⟨ℓ, hS_eq⟩ := submodule_eq_iInf_ker_linear V_S hs
  let g : Fin (n - s) → Cn n → ℂ := fun i w => ℓ i (Ψ w - z₀)
  have hg_diff : ∀ i : Fin (n - s), DifferentiableOn ℂ (g i) V₂ := fun i =>
    (ℓ i).toContinuousLinearMap.differentiable.comp_differentiableOn
      (hBi.holo_bwd.sub (differentiableOn_const z₀))
  let f : Fin (n - s) → HoloGerm n := fun i =>
    HoloGerm.ofHoloOn (g i) hBi.isOpen_right hBi.mem_right (hg_diff i)
  have hf_max : ∀ i : Fin (n - s), f i ∈ maxIdeal n := by
    intro i
    rw [mem_maxIdeal_iff, HoloGerm.eval0_ofHoloOn]
    simp [g, hBi.inv_pt]
  have hS_comap : comapGerm Ψ hBi.continuousAt_bwd hBi.inv_pt (SetGerm.ofSet S) =
      SetGerm.ofSet {w : Cn n | ∀ i : Fin (n - s), (f i).repFn w = 0} := by
    rw [comapGerm_ofSet, SetGerm.ofSet_eq_iff]
    have hrep_all : ∀ᶠ w in 𝓝 (0 : Cn n), ∀ i : Fin (n - s), (f i).repFn w = g i w :=
      Filter.eventually_all.mpr fun i =>
        HoloGerm.repFn_eventuallyEq_ofHoloOn (g i) hBi.isOpen_right hBi.mem_right (hg_diff i)
    refine hrep_all.mono fun w hw => propext ?_
    change (Ψ w - z₀ ∈ V_S) ↔ ∀ i : Fin (n - s), (f i).repFn w = 0
    rw [show Ψ w - z₀ ∈ V_S ↔ Ψ w - z₀ ∈ (V_S : Set (Cn n)) from Iff.rfl, hS_eq]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hℓ i
      rw [hw i]
      exact hℓ i
    · intro hf0 i
      exact (hw i).symm.trans (hf0 i)
  let XS₀ : SetGerm0 n := comapGerm Ψ hBi.continuousAt_bwd hBi.inv_pt XS
  have hXS₀_eq : XS₀ = SetGerm.ofSet (P_sub : Set (Cn n)) ⊓
      SetGerm.ofSet {w : Cn n | ∀ i : Fin (n - s), (f i).repFn w = 0} := by
    change comapGerm Ψ hBi.continuousAt_bwd hBi.inv_pt (SetGerm.ofSet (X ∩ S)) = _
    rw [SetGerm.ofSet_inter, comapGerm_inf, hX_comap, hS_comap]
  have hXS₀_ana : XS₀.IsAnalyticGerm := (isAnalyticGerm_comapGerm_iff hBi XS).mpr hXS_ana
  have hXS₀_ne : XS₀ ≠ ⊥ := by
    dsimp [XS₀]
    rwa [comapGerm_eq_bot_iff hBi]
  have hbound_0 : ∀ C₀ ∈ XS₀.irredComponents, ((q + s - n : ℕ) : WithBot ℕ) ≤ C₀.dimWithBot := by
    intro C₀ hC₀
    rw [hXS₀_eq] at hC₀
    have hk := holoGerms_inter_dim_ge hP_pure f hf_max C₀ hC₀
    have hsub_eq : q - (n - s) = q + s - n := by omega
    rwa [hsub_eq] at hk
  have hbound : ∀ C ∈ XS.irredComponents, ((q + s - n : ℕ) : WithBot ℕ) ≤ C.dimWithBot := by
    intro C hC
    have hC₀ : comapGerm Ψ hBi.continuousAt_bwd hBi.inv_pt C ∈ XS₀.irredComponents :=
      (comapGerm_mem_irredComponents_iff hBi C XS).mp hC
    have hle := hbound_0 _ hC₀
    rwa [dimWithBot_comapGerm hBi C] at hle
  obtain ⟨hfin₀, hsup₀, hdim₀, _⟩ := analyticGerms_core_decomp XS₀ hXS₀_ana
  have hF₀_ne : hfin₀.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sup_empty] at hsup₀
    exact hXS₀_ne hsup₀
  obtain ⟨C₀, hC₀mem⟩ := hF₀_ne
  have hXS_irred_ne : XS.irredComponents.Nonempty := by
    rw [← comapGerm_irredComponents_nonempty_iff hBi XS]
    exact ⟨C₀, hfin₀.mem_toFinset.mp hC₀mem⟩
  have hXS_dim : ((q + s - n : ℕ) : WithBot ℕ) ≤ XS.dimWithBot := by
    have hC₀_le : ((q + s - n : ℕ) : WithBot ℕ) ≤ C₀.dimWithBot :=
      hbound_0 C₀ (hfin₀.mem_toFinset.mp hC₀mem)
    have hsup_le : C₀.dimWithBot ≤ XS₀.dimWithBot := by
      rw [hdim₀]
      exact Finset.le_sup (f := SetGerm.dimWithBot) hC₀mem
    rw [← dimWithBot_comapGerm hBi XS]
    exact le_trans hC₀_le hsup_le
  exact ⟨hXS_ana, hXS_irred_ne, hbound, hXS_dim⟩

/-! ### 0d. Curve selection in positive-dimensional analytic germs (Part (b)) -/

private theorem exists_oneDim_irred_le_of_irred {n : ℕ} :
    ∀ d : ℕ, 1 ≤ d → ∀ {W : SetGerm0 n}, W.IsIrreducibleAnalyticGerm →
      W.dimWithBot = (d : WithBot ℕ) →
      ∃ C₁ : SetGerm0 n, C₁.IsIrreducibleAnalyticGerm ∧ C₁ ≤ W ∧ C₁.dimWithBot = (1 : WithBot ℕ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd1 W hW hWdim
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      exact ⟨W, hW, le_rfl, hWdim⟩
    · have hd2 : 2 ≤ d := by omega
      have hex_coord : ∃ i₀ : Fin n,
          ¬ (W ≤ (HoloGerm.ofLinear (EuclideanSpace.proj (𝕜 := ℂ) i₀)).zeroGerm) := by
        by_contra hall
        push Not at hall
        have hle_sing : W ≤ SetGerm.ofSet {(0 : Cn n)} := by
          induction W using Quotient.inductionOn' with
          | h X =>
            change ∀ i : Fin n, (SetGerm.ofSet X : SetGerm0 n) ≤
              (HoloGerm.ofLinear (EuclideanSpace.proj (𝕜 := ℂ) i)).zeroGerm at hall
            have hcoord : ∀ i : Fin n, ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ X → z i = 0 := by
              intro i
              have hle := hall i
              rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hle
              have hev : (HoloGerm.ofLinear (EuclideanSpace.proj (𝕜 := ℂ) i)).repFn =ᶠ[𝓝 (0 : Cn n)]
                  fun z => z i :=
                HoloGerm.repFn_eventuallyEq_ofHoloOn _ isOpen_univ (Set.mem_univ 0)
                  (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.differentiableOn
              exact (hle.and hev).mono fun z ⟨hz1, hz2⟩ hzX => hz2.symm.trans (hz1 hzX)
            change (SetGerm.ofSet X : SetGerm0 n) ≤ SetGerm.ofSet {(0 : Cn n)}
            rw [SetGerm.ofSet_le_iff]
            refine (Filter.eventually_all.mpr hcoord).mono fun z hz hzX => ?_
            rw [Set.mem_singleton_iff]
            apply Cn.ext
            intro i
            exact hz i hzX
        have hdecomp : ∀ V : SetGerm0 n, V.IsAnalyticGerm →
            ∃ hfin : V.irredComponents.Finite,
              V = hfin.toFinset.sup id ∧ V.dimWithBot = hfin.toFinset.sup SetGerm.dimWithBot := by
          intro V hV
          obtain ⟨hf, hs, hd, _⟩ := analyticGerms_core_decomp V hV
          exact ⟨hf, hs, hd⟩
        have hbot_eq : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by
          ext z; simp
        have hsing_ana : (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).IsAnalyticGerm := by
          rw [hbot_eq]
          exact SetGerm.isAnalyticGerm_submodule ⊥
        have hsing_dim : (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).dimWithBot = (0 : WithBot ℕ) := by
          rw [hbot_eq, SetGerm.dimWithBot_submodule, finrank_bot]
          rfl
        have hle_dim := dimWithBot_le_of_le_of_decomp_drop hdecomp
          (fun _ _ => analyticGerms_core_dimDrop) hW.1 hsing_ana hle_sing
        rw [hWdim, hsing_dim] at hle_dim
        have : d ≤ 0 := WithBot.coe_le_coe.mp hle_dim
        omega
      obtain ⟨i₀, hi₀⟩ := hex_coord
      let f : HoloGerm n := HoloGerm.ofLinear (EuclideanSpace.proj (𝕜 := ℂ) i₀)
      let A : SetGerm0 n := W ⊓ f.zeroGerm
      have hf_ana : f.zeroGerm.IsAnalyticGerm := holoGerm_zeroGerm_isAnalyticGerm f
      have hA_ana : A.IsAnalyticGerm := hW.1.inf hf_ana
      have hA_lt : A < W := lt_of_le_of_ne inf_le_left fun heq => hi₀ (heq ▸ inf_le_right)
      have hA_ne : A ≠ ⊥ := by
        have hW_sing : SetGerm.ofSet {(0 : Cn n)} ≤ W :=
          mem_base_ofSet_singleton_le hW.1 hW.2.1
        have hf_sing : SetGerm.ofSet {(0 : Cn n)} ≤ f.zeroGerm := by
          have hev : f.repFn =ᶠ[𝓝 (0 : Cn n)] fun z => z i₀ :=
            HoloGerm.repFn_eventuallyEq_ofHoloOn _ isOpen_univ (Set.mem_univ 0)
              (EuclideanSpace.proj (𝕜 := ℂ) i₀).differentiable.differentiableOn
          have hf0 : f.repFn 0 = 0 := by
            simpa using hev.self_of_nhds
          rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
          exact Filter.Eventually.of_forall fun z hz => by
            rw [Set.mem_singleton_iff] at hz
            simpa [hz] using hf0
        have hsing_le : SetGerm.ofSet {(0 : Cn n)} ≤ A := le_inf hW_sing hf_sing
        intro hbot
        rw [hbot, le_bot_iff] at hsing_le
        have hm : (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).MemBase := Set.mem_singleton 0
        rw [hsing_le] at hm
        exact hm
      obtain ⟨hfinA, hsupA, _, _⟩ := analyticGerms_core_decomp A hA_ana
      have hFA_ne : hfinA.toFinset.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sup_empty] at hsupA
        exact hA_ne hsupA
      obtain ⟨C, hCmem⟩ := hFA_ne
      have hCcomp : C ∈ A.irredComponents := hfinA.mem_toFinset.mp hCmem
      have hC_irr : C.IsIrreducibleAnalyticGerm := hCcomp.1
      have hCA : C ≤ A := hCcomp.2.1
      have hCW : C ≤ W := le_trans hCA inf_le_left
      have hCW_lt : C < W := lt_of_le_of_lt hCA hA_lt
      have hC_lt_dim : C.dimWithBot < W.dimWithBot :=
        analyticGerms_core_dimDrop hW hC_irr.1 hCW_lt
      have hf_max : f ∈ maxIdeal n := ofLinear_mem_maxIdeal _
      have hW_comp : W ∈ W.irredComponents := by
        rw [SetGerm.irredComponents_of_irreducible hW]
        exact Set.mem_singleton W
      have hk := analyticGerms_core_krull hW.1 hf_max C hCcomp W hW_comp hCW
      have hW_dim_nat : W.dim = d := by
        have hWne_dim : W.dimWithBot ≠ ⊥ := by
          rw [hWdim]
          exact WithBot.coe_ne_bot
        have hcoe := dimWithBot_eq_coe_dim_of_ne_bot hWne_dim
        rw [hWdim] at hcoe
        exact (WithBot.coe_inj.mp hcoe).symm
      have hCne_dim : C.dimWithBot ≠ ⊥ :=
        (analyticGerms_core_decomp C hC_irr.1).2.2.2 hC_irr.2.1
      have hC_coe := dimWithBot_eq_coe_dim_of_ne_bot hCne_dim
      rw [hC_coe, hWdim] at hC_lt_dim
      rw [hC_coe, hW_dim_nat] at hk
      have hC_lt_nat : C.dim < d := WithBot.coe_lt_coe.mp hC_lt_dim
      have hC_ge_nat : d - 1 ≤ C.dim := WithBot.coe_le_coe.mp hk
      have hC_dim_eq : C.dim = d - 1 := by omega
      obtain ⟨C₁, hC₁_irr, hC₁C, hC₁_dim⟩ :=
        ih (d - 1) (by omega) (by omega) hC_irr (by rw [hC_coe, hC_dim_eq])
      exact ⟨C₁, hC₁_irr, le_trans hC₁C hCW, hC₁_dim⟩

private theorem w4AnalyticIntersection_partB_zero {n : ℕ} {Y₀ : SetGerm0 n}
    (hY₀ : Y₀.IsAnalyticGerm) (hdim : (1 : WithBot ℕ) ≤ Y₀.dimWithBot)
    {Z₀ : Set (Cn n)} (hZ₀ : SetGerm.ofSet Z₀ = Y₀) :
    ∃ γ : ℂ → Cn n,
      DifferentiableOn ℂ γ (disc 1) ∧
      γ 0 = 0 ∧
      ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0) ∧
      (∃ t ∈ disc 1, γ t ≠ 0) ∧
      ∀ t ∈ disc 1, γ t ∈ Z₀ := by
  obtain ⟨hfin, _, hdim_eq, _⟩ := analyticGerms_core_decomp Y₀ hY₀
  have hF_ne : hfin.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sup_empty] at hdim_eq
    rw [hdim_eq] at hdim
    exact not_le_of_gt (WithBot.bot_lt_coe 1) hdim
  obtain ⟨W, hWmem, hWmax⟩ := Finset.exists_mem_eq_sup hfin.toFinset hF_ne SetGerm.dimWithBot
  have hWcomp : W ∈ Y₀.irredComponents := hfin.mem_toFinset.mp hWmem
  have hW_dim_eq : W.dimWithBot = Y₀.dimWithBot := by rw [← hWmax, ← hdim_eq]
  have hW_ge1 : (1 : WithBot ℕ) ≤ W.dimWithBot := hW_dim_eq ▸ hdim
  have hWne_dim : W.dimWithBot ≠ ⊥ :=
    (analyticGerms_core_decomp W hWcomp.1.1).2.2.2 hWcomp.1.2.1
  have hW_coe := dimWithBot_eq_coe_dim_of_ne_bot hWne_dim
  have hW_nat1 : 1 ≤ W.dim := by
    rw [hW_coe] at hW_ge1
    exact WithBot.coe_le_coe.mp hW_ge1
  obtain ⟨C₁, hC₁_irr, hC₁W, hC₁_dim⟩ :=
    exists_oneDim_irred_le_of_irred W.dim hW_nat1 hWcomp.1 hW_coe
  have hC₁_le : C₁ ≤ Y₀ := le_trans hC₁W hWcomp.2.1
  have hC₁_comps : ∀ C ∈ C₁.irredComponents, C.dimWithBot = (1 : WithBot ℕ) := by
    intro C hC
    rw [SetGerm.irredComponents_of_irreducible hC₁_irr, Set.mem_singleton_iff] at hC
    rwa [hC]
  obtain ⟨P, C_comp, _, repComp, β, hA, hB⟩ := curveGerm_core_ab hC₁_irr.1 hC₁_comps
  obtain ⟨hA_range, _, _, _, hA_repComp, _, _⟩ := hA
  have hC₁_in_range : C₁ ∈ Set.range C_comp := by
    rw [hA_range, SetGerm.irredComponents_of_irreducible hC₁_irr]
    exact Set.mem_singleton C₁
  obtain ⟨j₀, hj₀⟩ := hC₁_in_range
  let β₀ : ℂ → Cn n := β j₀
  let R₀ : Set (Cn n) := repComp j₀
  have hR₀_eq : (SetGerm.ofSet R₀ : SetGerm0 n) = C₁ := (hA_repComp j₀).trans hj₀
  obtain ⟨hβ₀_diff, hβ₀_0, hhomeo⟩ := hB j₀
  have hβ₀_nc : ¬ (β₀ =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro hev0
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev0
    let r' : ℝ := min (1 / 2) (r / 2)
    have hpos : 0 < r' := lt_min (by norm_num) (half_pos hr_pos)
    let ζ₀ : ℂ := (r' : ℂ)
    have hζ₀_norm : ‖ζ₀‖ = r' := by simp [ζ₀, Real.norm_of_nonneg (le_of_lt hpos)]
    have hζ₀_disc : ζ₀ ∈ disc 1 := by
      rw [disc, Metric.mem_ball, dist_zero_right, hζ₀_norm]
      linarith [min_le_left (1 / 2 : ℝ) (r / 2)]
    have hζ₀_r : ζ₀ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, hζ₀_norm]
      linarith [min_le_right (1 / 2 : ℝ) (r / 2)]
    have hζ₀_ne : ζ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    have hβ0 : β₀ ζ₀ = 0 := hr_sub hζ₀_r
    exact hζ₀_ne (hhomeo.injOn hζ₀_disc (zero_mem_disc.mpr zero_lt_one) (hβ0.trans hβ₀_0.symm))
  have hR₀_le_Z₀ : (SetGerm.ofSet R₀ : SetGerm0 n) ≤ SetGerm.ofSet Z₀ := by
    rw [hR₀_eq, hZ₀]
    exact hC₁_le
  have h_ev_eq : (R₀ ∩ Z₀) =ᶠ[𝓝 (0 : Cn n)] R₀ := by
    rw [SetGerm.ofSet_le_iff] at hR₀_le_Z₀
    refine hR₀_le_Z₀.mono fun z hz => propext ?_
    exact ⟨fun h => h.1, fun h => ⟨h, hz h⟩⟩
  obtain ⟨γ, hγ_diff, hγ_0, hγ_nc, hγ_ex, hγ_mem⟩ :=
    curve_rescale_unit_disc zero_lt_one h_ev_eq hβ₀_diff hβ₀_0 hβ₀_nc
      (fun t ht => hhomeo.image_subset ⟨t, ht, rfl⟩)
  exact ⟨γ, hγ_diff, hγ_0, hγ_nc, hγ_ex, fun t ht => (hγ_mem t ht).2⟩

private theorem w4AnalyticIntersection_partB ⦃n : ℕ⦄ {z₀ : Cn n} {Y : SetGerm n z₀}
    (hY : Y.IsAnalyticGerm) (hdim : (1 : WithBot ℕ) ≤ Y.dimWithBot)
    {Z : Set (Cn n)} (hZ : SetGerm.ofSet Z = Y) :
    ∃ γ : ℂ → Cn n,
      DifferentiableOn ℂ γ (disc 1) ∧
      γ 0 = z₀ ∧
      ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀) ∧
      (∃ t ∈ disc 1, γ t ≠ z₀) ∧
      ∀ t ∈ disc 1, γ t ∈ Z := by
  let Z₀ : Set (Cn n) := {w : Cn n | z₀ + w ∈ Z}
  have hZ₀_eq : (SetGerm.ofSet Z₀ : SetGerm0 n) = Y.subBase := by
    rw [← hZ, SetGerm.subBase_ofSet]
  have hY₀_ana : Y.subBase.IsAnalyticGerm := SetGerm.isAnalyticGerm_subBase_iff.mpr hY
  have hY₀_dim : (1 : WithBot ℕ) ≤ Y.subBase.dimWithBot := by
    simpa [SetGerm.dimWithBot_subBase] using hdim
  obtain ⟨γ₀, hγ₀_diff, hγ₀_0, hγ₀_nc, ⟨t₀, ht₀, ht₀_ne⟩, hγ₀_mem⟩ :=
    w4AnalyticIntersection_partB_zero hY₀_ana hY₀_dim hZ₀_eq
  let γ : ℂ → Cn n := fun t => z₀ + γ₀ t
  refine ⟨γ, (differentiableOn_const z₀).add hγ₀_diff, by simp [γ, hγ₀_0], ?_, ?_, ?_⟩
  · intro hev
    apply hγ₀_nc
    refine hev.mono fun t ht => ?_
    have ht' : z₀ + γ₀ t = z₀ := ht
    simpa using ht'
  · refine ⟨t₀, ht₀, ?_⟩
    intro h0
    apply ht₀_ne
    simpa [γ] using h0
  · intro t ht
    exact hγ₀_mem t ht

end W4AnalyticIntersectionHelpers

/-- [found:W4-analytic-intersection] Dimension of intersections of analytic sets; curves in
positive-dimensional germs.
(a) Let `X ⊆ ℂⁿ` be an embedded complex submanifold of dimension `q` near `z₀`
(`IsComplexManifoldAt q X z₀`) and let `S = {z ∈ ℂⁿ | z - z₀ ∈ V_S}` be a complex affine
subspace of dimension `s` through `z₀` (`Module.finrank ℂ V_S = s`). Then the germ `(X ∩ S, z₀)`
is a nonempty analytic germ at `z₀` (`IsAnalyticGerm`, `irredComponents.Nonempty`) of dimension
`≥ q + s - n`, and every irreducible component `C ∈ (ofSet (X ∩ S)).irredComponents` has
dimension `≥ q + s - n` (`((q + s - n : ℕ) : WithBot ℕ) ≤ C.dimWithBot`).
(b) If an analytic germ `Y` at `z₀` has dimension `≥ 1` (`Y.IsAnalyticGerm` and
`(1 : WithBot ℕ) ≤ Y.dimWithBot`), then for any representative `Z : Set (Cn n)` of `Y`
(`SetGerm.ofSet Z = Y`), there exists a holomorphic map `γ : ℂ → ℂⁿ` on `disc 1 = {t : ℂ | ‖t‖ < 1}`
with `γ 0 = z₀`, not eventually constant equal to `z₀` near `0` (and taking a value `γ t ≠ z₀`
on `disc 1`), and `γ t ∈ Z` for all `t ∈ disc 1`.

Reference:
(a) E. M. Chirka, *Complex Analytic Sets*, §3.6, Prop. 1 ("codimension of intersection");
R. C. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*, Ch. III, Sect. C.
(b) Chirka, op. cit., §6.1 (local parametrization of curves; curve selection), or
`found:curve-germ`(b) applied to a `1`-dimensional analytic subgerm. -/
theorem w4AnalyticIntersection :
    (∀ ⦃n q s : ℕ⦄ {z₀ : Cn n} {X : Set (Cn n)} {V_S : Submodule ℂ (Cn n)},
      IsComplexManifoldAt q X z₀ →
      Module.finrank ℂ V_S = s →
      let S : Set (Cn n) := {z : Cn n | z - z₀ ∈ V_S}
      let XS : SetGerm n z₀ := SetGerm.ofSet (X ∩ S)
      XS.IsAnalyticGerm ∧
      XS.irredComponents.Nonempty ∧
      (∀ C ∈ XS.irredComponents, ((q + s - n : ℕ) : WithBot ℕ) ≤ C.dimWithBot) ∧
      ((q + s - n : ℕ) : WithBot ℕ) ≤ XS.dimWithBot) ∧
    (∀ ⦃n : ℕ⦄ {z₀ : Cn n} {Y : SetGerm n z₀},
      Y.IsAnalyticGerm → (1 : WithBot ℕ) ≤ Y.dimWithBot →
      ∀ {Z : Set (Cn n)}, SetGerm.ofSet Z = Y →
        ∃ γ : ℂ → Cn n,
          DifferentiableOn ℂ γ (disc 1) ∧
          γ 0 = z₀ ∧
          ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀) ∧
          (∃ t ∈ disc 1, γ t ≠ z₀) ∧
          ∀ t ∈ disc 1, γ t ∈ Z) := by
  exact ⟨w4AnalyticIntersection_partA, w4AnalyticIntersection_partB⟩

/-! ### 1. Part (a) and Part (b) projections and subspace adapters -/

/-- Part (a) of `Catlin.Cited.w4AnalyticIntersection`: intersection dimension of an embedded
`q`-dimensional complex submanifold `X` with an `s`-dimensional complex affine subspace
`z₀ + V_S`. -/
theorem w4AnalyticIntersection_dim {n q s : ℕ} {z₀ : Cn n} {X : Set (Cn n)}
    {V_S : Submodule ℂ (Cn n)} (hX : IsComplexManifoldAt q X z₀)
    (hs : Module.finrank ℂ V_S = s) :
    let S : Set (Cn n) := {z : Cn n | z - z₀ ∈ V_S}
    let XS : SetGerm n z₀ := SetGerm.ofSet (X ∩ S)
    XS.IsAnalyticGerm ∧
    XS.irredComponents.Nonempty ∧
    (∀ C ∈ XS.irredComponents, ((q + s - n : ℕ) : WithBot ℕ) ≤ C.dimWithBot) ∧
    ((q + s - n : ℕ) : WithBot ℕ) ≤ XS.dimWithBot :=
  w4AnalyticIntersection.1 hX hs

/-- Grassmannian `Gr s n` adapter for Part (a) of `Catlin.Cited.w4AnalyticIntersection`. -/
theorem w4AnalyticIntersection_dim_gr {n q s : ℕ} {z₀ : Cn n} {X : Set (Cn n)}
    (hX : IsComplexManifoldAt q X z₀) (S_gr : Gr s n) :
    let S : Set (Cn n) := {z : Cn n | z - z₀ ∈ S_gr.subspace}
    let XS : SetGerm n z₀ := SetGerm.ofSet (X ∩ S)
    XS.IsAnalyticGerm ∧
    XS.irredComponents.Nonempty ∧
    (∀ C ∈ XS.irredComponents, ((q + s - n : ℕ) : WithBot ℕ) ≤ C.dimWithBot) ∧
    ((q + s - n : ℕ) : WithBot ℕ) ≤ XS.dimWithBot :=
  w4AnalyticIntersection_dim hX S_gr.finrank_eq

/-- Injective linear-map `ι : ℂ^s →ₗ[ℂ] ℂⁿ` adapter for Part (a) of
`Catlin.Cited.w4AnalyticIntersection`, with `S = Set.range (fun w => z₀ + ι w)`. -/
theorem w4AnalyticIntersection_dim_range {n q s : ℕ} {z₀ : Cn n} {X : Set (Cn n)}
    (hX : IsComplexManifoldAt q X z₀) (ι : Cn s →ₗ[ℂ] Cn n) (hι : Function.Injective ι) :
    let S : Set (Cn n) := Set.range (fun w => z₀ + ι w)
    let XS : SetGerm n z₀ := SetGerm.ofSet (X ∩ S)
    XS.IsAnalyticGerm ∧
    XS.irredComponents.Nonempty ∧
    (∀ C ∈ XS.irredComponents, ((q + s - n : ℕ) : WithBot ℕ) ≤ C.dimWithBot) ∧
    ((q + s - n : ℕ) : WithBot ℕ) ≤ XS.dimWithBot := by
  have hs : Module.finrank ℂ (LinearMap.range ι) = s := by
    rw [← (LinearEquiv.ofInjective ι hι).finrank_eq]
    simp [Cn]
  have hS_eq : Set.range (fun w => z₀ + ι w) = {z : Cn n | z - z₀ ∈ LinearMap.range ι} := by
    ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq, LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, by simp⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, by rw [hw, add_sub_cancel]⟩
  simpa [hS_eq] using w4AnalyticIntersection_dim hX hs

/-- Part (b) of `Catlin.Cited.w4AnalyticIntersection`: curve selection in a positive-dimensional
analytic germ `Y` at `z₀` landing inside any chosen representative `Z` of `Y`. -/
theorem w4AnalyticIntersection_curve {n : ℕ} {z₀ : Cn n} {Y : SetGerm n z₀}
    (hY : Y.IsAnalyticGerm) (hdim : (1 : WithBot ℕ) ≤ Y.dimWithBot)
    {Z : Set (Cn n)} (hZ : SetGerm.ofSet Z = Y) :
    ∃ γ : ℂ → Cn n,
      DifferentiableOn ℂ γ (disc 1) ∧
      γ 0 = z₀ ∧
      ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀) ∧
      (∃ t ∈ disc 1, γ t ≠ z₀) ∧
      ∀ t ∈ disc 1, γ t ∈ Z :=
  w4AnalyticIntersection.2 hY hdim hZ

/-! ### 2. Combined intersection-and-curve adapters (for `c84:aux:W4-main-4`) -/

/-- Combined Parts (a) and (b): if `X` is an embedded `q`-dimensional complex submanifold near
`z₀`, `V_S ≤ ℂⁿ` has dimension `s`, and `n + 1 ≤ q + s`, then `X ∩ (z₀ + V_S)` contains a
nonconstant holomorphic curve `γ : disc 1 → ℂⁿ` with `γ 0 = z₀`. -/
theorem w4AnalyticIntersection_submanifold_affine_curve {n q s : ℕ} {z₀ : Cn n}
    {X : Set (Cn n)} {V_S : Submodule ℂ (Cn n)} (hX : IsComplexManifoldAt q X z₀)
    (hs : Module.finrank ℂ V_S = s) (hdim : n + 1 ≤ q + s) :
    ∃ γ : ℂ → Cn n,
      DifferentiableOn ℂ γ (disc 1) ∧
      γ 0 = z₀ ∧
      ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀) ∧
      (∃ t ∈ disc 1, γ t ≠ z₀) ∧
      ∀ t ∈ disc 1, γ t ∈ X ∧ γ t - z₀ ∈ V_S := by
  obtain ⟨hAnalytic, _, _, hXS_dim⟩ := w4AnalyticIntersection_dim hX hs
  have hle : 1 ≤ q + s - n := by omega
  have h1 : (1 : WithBot ℕ) ≤
      (SetGerm.ofSet (X ∩ {z : Cn n | z - z₀ ∈ V_S}) : SetGerm n z₀).dimWithBot :=
    le_trans (WithBot.coe_le_coe.mpr hle) hXS_dim
  exact w4AnalyticIntersection_curve hAnalytic h1 rfl

/-- Downstream adapter for `c84:aux:W4-main-4` (Steps 2–3) with an arbitrary `q`-dimensional
subspace `P ≤ ℂⁿ`: given a local biholomorphism `G : V → V'` (`0 ∈ V`, `G 0 = z₀`) and an
injective `ℂ`-linear map `ι : ℂ^{n + 1 - q} →ₗ[ℂ] ℂⁿ` (`q ≤ n`), constructs nonconstant
holomorphic curves `γ : disc 1 → ℂⁿ`, `γ̂ : disc 1 → ℂ^{n + 1 - q}`, and `η : disc 1 → ℂⁿ`
with `γ 0 = z₀`, `γ̂ 0 = 0`, `η 0 = 0`, `γ t = z₀ + ι (γ̂ t)`, and `G (η t) = γ t` (`η t ∈ P ∩ V`). -/
theorem w4AnalyticIntersection_biholomorph_injective {n q : ℕ} (hqn : q ≤ n)
    {G : Cn n → Cn n} {V V' : Set (Cn n)} {z₀ : Cn n} (hBi : IsBiholomorphOn G V V')
    (h0V : (0 : Cn n) ∈ V) (hG0 : G 0 = z₀)
    (P : Submodule ℂ (Cn n)) (hPq : Module.finrank ℂ P = q)
    (ι : Cn (n + 1 - q) →ₗ[ℂ] Cn n) (hι : Function.Injective ι) :
    ∃ (γ : ℂ → Cn n) (γhat : ℂ → Cn (n + 1 - q)) (η : ℂ → Cn n),
      DifferentiableOn ℂ γ (disc 1) ∧
      γ 0 = z₀ ∧
      ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀) ∧
      DifferentiableOn ℂ γhat (disc 1) ∧
      γhat 0 = 0 ∧
      ¬ (γhat =ᶠ[𝓝 (0 : ℂ)] 0) ∧
      DifferentiableOn ℂ η (disc 1) ∧
      η 0 = 0 ∧
      ¬ (η =ᶠ[𝓝 (0 : ℂ)] 0) ∧
      (∀ t ∈ disc 1, γ t = z₀ + ι (γhat t)) ∧
      (∀ t ∈ disc 1, η t ∈ P ∧ η t ∈ V ∧ G (η t) = γ t) := by
  let X : Set (Cn n) := G '' ((P : Set (Cn n)) ∩ V)
  have hX : IsComplexManifoldAt q X z₀ :=
    isComplexManifoldAt_biholomorph_image hBi h0V hG0 P hPq
  let V_S : Submodule ℂ (Cn n) := LinearMap.range ι
  have hs : Module.finrank ℂ V_S = n + 1 - q := by
    rw [← (LinearEquiv.ofInjective ι hι).finrank_eq]
    simp [Cn]
  have hsum : n + 1 ≤ q + (n + 1 - q) := by omega
  obtain ⟨γ, hγ_diff, hγ_0, hγ_nc, _, hγ_mem⟩ :=
    w4AnalyticIntersection_submanifold_affine_curve hX hs hsum
  have hγ_range : ∀ t ∈ disc 1, γ t ∈ Set.range (fun w => z₀ + ι w) := by
    intro t ht
    obtain ⟨w, hw⟩ := (hγ_mem t ht).2
    exact ⟨w, by dsimp; rw [hw, add_sub_cancel]⟩
  obtain ⟨γhat, hγhat_diff, hγhat_0, hγhat_nc, hγhat_eq⟩ :=
    lift_curve_affine_injective ι hι hγ_diff hγ_0 hγ_nc hγ_range
  obtain ⟨η, hη_diff, hη_0, hη_nc, hη_mem⟩ :=
    lift_curve_biholomorph_preimage hBi h0V hG0 (P : Set (Cn n))
      hγ_diff hγ_0 hγ_nc (fun t ht => (hγ_mem t ht).1)
  exact ⟨γ, γhat, η, hγ_diff, hγ_0, hγ_nc, hγhat_diff, hγhat_0, hγhat_nc,
    hη_diff, hη_0, hη_nc, hγhat_eq, hη_mem⟩

/-- Tail-subspace specialization of `w4AnalyticIntersection_biholomorph_injective` for
`c84:aux:W4-main-4` (`P = tailSubspace n q = {w | w_0 = … = w_{n-q-1} = 0}`): also returns the
`ℂ^q`-valued curve `η_q : disc 1 → ℂ^q` such that `tailEquiv hqn (η_q t) ∈ V` and
`G (tailEquiv hqn (η_q t)) = z₀ + ι (γ̂ t)` on `disc 1`. -/
theorem w4AnalyticIntersection_biholomorph_tailSubspace {n q : ℕ} (hqn : q ≤ n)
    {G : Cn n → Cn n} {V V' : Set (Cn n)} {z₀ : Cn n} (hBi : IsBiholomorphOn G V V')
    (h0V : (0 : Cn n) ∈ V) (hG0 : G 0 = z₀)
    (ι : Cn (n + 1 - q) →ₗ[ℂ] Cn n) (hι : Function.Injective ι) :
    ∃ (γ : ℂ → Cn n) (γhat : ℂ → Cn (n + 1 - q)) (ηq : ℂ → Cn q),
      DifferentiableOn ℂ γ (disc 1) ∧
      γ 0 = z₀ ∧
      ¬ (γ =ᶠ[𝓝 (0 : ℂ)] fun _ => z₀) ∧
      DifferentiableOn ℂ γhat (disc 1) ∧
      γhat 0 = 0 ∧
      ¬ (γhat =ᶠ[𝓝 (0 : ℂ)] 0) ∧
      DifferentiableOn ℂ ηq (disc 1) ∧
      ηq 0 = 0 ∧
      ¬ (ηq =ᶠ[𝓝 (0 : ℂ)] 0) ∧
      (∀ t ∈ disc 1, γ t = z₀ + ι (γhat t)) ∧
      (∀ t ∈ disc 1,
        (tailEquiv hqn (ηq t) : Cn n) ∈ V ∧ G (tailEquiv hqn (ηq t) : Cn n) = γ t) := by
  obtain ⟨γ, γhat, η, hγ_diff, hγ_0, hγ_nc, hγhat_diff, hγhat_0, hγhat_nc,
    hη_diff, hη_0, hη_nc, hγhat_eq, hη_mem⟩ :=
    w4AnalyticIntersection_biholomorph_injective hqn hBi h0V hG0
      (tailSubspace n q) (finrank_tailSubspace hqn) ι hι
  let tailProjLin : Cn n →ₗ[ℂ] Cn q :=
    { toFun := fun w => Cn.mk fun j => w ⟨(n - q) + j.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let tailProj : Cn n →L[ℂ] Cn q := tailProjLin.toContinuousLinearMap
  let ηq : ℂ → Cn q := fun t => tailProj (η t)
  have hηq_diff : DifferentiableOn ℂ ηq (disc 1) :=
    tailProj.differentiable.comp_differentiableOn hη_diff
  have hηq_0 : ηq 0 = 0 := by simp [ηq, hη_0]
  have hηq_eq : ∀ t ∈ disc 1, (tailEquiv hqn (ηq t) : Cn n) = η t := by
    intro t ht
    have hP : η t ∈ tailSubspace n q := (hη_mem t ht).1
    apply Cn.ext
    intro i
    by_cases h : n - q ≤ i.val
    · change (if _ : n - q ≤ i.val then
          (ηq t) ⟨i.val - (n - q), by omega⟩ else 0) = η t i
      split_ifs
      change (η t) ⟨(n - q) + (i.val - (n - q)), by omega⟩ = η t i
      exact congrArg (η t) (Fin.ext (by dsimp; omega))
    · have hlt : i.val < n - q := Nat.lt_of_not_le h
      rw [tailEquiv_apply_lt hqn (ηq t) hlt, hP i hlt]
  have hηq_nc : ¬ (ηq =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro hzero
    apply hη_nc
    have hdisc_nhd : disc 1 ∈ 𝓝 (0 : ℂ) := (isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos)
    refine ((Filter.eventually_mem_set.mpr hdisc_nhd).and hzero).mono fun t ⟨ht, hzt⟩ => ?_
    have hzt' : ηq t = 0 := hzt
    rw [← hηq_eq t ht, hzt', map_zero]
    rfl
  refine ⟨γ, γhat, ηq, hγ_diff, hγ_0, hγ_nc, hγhat_diff, hγhat_0, hγhat_nc,
    hηq_diff, hηq_0, hηq_nc, hγhat_eq, fun t ht => ?_⟩
  rw [hηq_eq t ht]
  exact ⟨(hη_mem t ht).2.1, (hη_mem t ht).2.2⟩

end Catlin.Cited
