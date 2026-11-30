import Catlin.C87.W6a.Dq
import Catlin.C87.W6a.OrdProps
import Catlin.Standard.Calculus.Grassmannian
import CConvexGromov.Paper.S18.Lem_18_9

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open Catlin Catlin.Standard.Calculus.Grassmannian

namespace Catlin.C87.W6

/-! ### Private helpers for Step 1: linear maps on `SetGerm0` and `Gr` -/

private theorem setGerm_mapCLE_ofSet {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (X : Set (Cn n)) :
    (SetGerm.ofSet X : SetGerm0 n).mapCLE A = SetGerm.ofSet (A '' X) := rfl

private theorem setGerm_mapCLE_symm_mapCLE {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).mapCLE A.symm = V := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change SetGerm.ofSet (A.symm '' (A '' X)) = SetGerm.ofSet X
    rw [SetGerm.ofSet_eq_iff]
    refine Filter.Eventually.of_forall fun z => propext ?_
    constructor
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      simpa using hx
    · intro hz
      exact ⟨A z, ⟨z, hz, rfl⟩, A.symm_apply_apply z⟩

private theorem setGerm_mapCLE_mapCLE_symm {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A.symm).mapCLE A = V :=
  setGerm_mapCLE_symm_mapCLE A.symm V

private theorem setGerm_mapCLE_injective {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) :
    Function.Injective (SetGerm.mapCLE A : SetGerm0 n → SetGerm0 n) := by
  intro V₁ V₂ h
  rw [← setGerm_mapCLE_symm_mapCLE A V₁, ← setGerm_mapCLE_symm_mapCLE A V₂, h]

private theorem setGerm_mapCLE_mono {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {V₁ V₂ : SetGerm0 n}
    (h : V₁ ≤ V₂) : V₁.mapCLE A ≤ V₂.mapCLE A := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.ofSet (A '' X₁) ≤ SetGerm.ofSet (A '' X₂)
      rw [SetGerm.ofSet_le_iff]
      have ht : Filter.Tendsto A.symm (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
        simpa using (A.symm.continuous.continuousAt (x := (0 : Cn n))).tendsto
      refine (ht.eventually h).mono fun w hw => ?_
      rintro ⟨x, hx, rfl⟩
      exact ⟨x, by simpa using hw (by simpa using hx), rfl⟩

private theorem setGerm_mapCLE_le_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {V₁ V₂ : SetGerm0 n} :
    V₁.mapCLE A ≤ V₂.mapCLE A ↔ V₁ ≤ V₂ :=
  ⟨fun h => by simpa [setGerm_mapCLE_symm_mapCLE] using setGerm_mapCLE_mono A.symm h,
    setGerm_mapCLE_mono A⟩

private theorem setGerm_mapCLE_sup {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V₁ V₂ : SetGerm0 n) :
    (V₁ ⊔ V₂).mapCLE A = V₁.mapCLE A ⊔ V₂.mapCLE A := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.ofSet (A '' (X₁ ∪ X₂)) = SetGerm.ofSet (A '' X₁ ∪ A '' X₂)
      rw [Set.image_union]

private theorem setGerm_mapCLE_inf {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V₁ V₂ : SetGerm0 n) :
    (V₁ ⊓ V₂).mapCLE A = V₁.mapCLE A ⊓ V₂.mapCLE A := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.ofSet (A '' (X₁ ∩ X₂)) = SetGerm.ofSet (A '' X₁ ∩ A '' X₂)
      rw [Set.image_inter A.injective]

private theorem isAnalyticGerm_mapCLE {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {V : SetGerm0 n}
    (hV : V.IsAnalyticGerm) : (V.mapCLE A).IsAnalyticGerm := by
  obtain ⟨U, X, h0U, ha, rfl⟩ := hV
  let U' : Set (Cn n) := A.symm ⁻¹' U
  let X' : Set (Cn n) := A.symm ⁻¹' X
  have hU'o : IsOpen U' := ha.1.preimage A.symm.continuous
  have hX'_eq : A '' X = X' := by
    ext w
    exact ⟨fun ⟨x, hx, hAx⟩ => by rw [← hAx]; simpa [X'] using hx,
      fun hw => ⟨A.symm w, hw, A.apply_symm_apply w⟩⟩
  refine ⟨U', X', by simpa [U'] using h0U, ⟨hU'o, fun w hw => ha.2.1 hw, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨W, hWo, hpW, hWU, k, f, hf, hXW⟩ := ha.2.2 (A.symm p) hp
    refine ⟨A.symm ⁻¹' W, hWo.preimage A.symm.continuous, hpW, fun w hw => hWU hw,
      k, fun i w => f i (A.symm w),
      fun i => (hf i).comp A.symm.differentiable.differentiableOn (fun _ hw => hw), ?_⟩
    ext w
    simpa [X', Set.mem_preimage] using Set.ext_iff.mp hXW (A.symm w)
  · change SetGerm.ofSet X' = SetGerm.ofSet (A '' X)
    rw [hX'_eq]

private theorem isAnalyticGerm_mapCLE_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).IsAnalyticGerm ↔ V.IsAnalyticGerm :=
  ⟨fun h => by simpa [setGerm_mapCLE_symm_mapCLE] using isAnalyticGerm_mapCLE A.symm h,
    isAnalyticGerm_mapCLE A⟩

private theorem hasDimNear_mapCLE {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {d : ℕ} {V : SetGerm0 n}
    (hV : V.HasDimNear d) : (V.mapCLE A).HasDimNear d := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change (SetGerm.ofSet (A '' X) : SetGerm0 n).HasDimNear d
    rw [SetGerm.hasDimNear_ofSet]
    intro U hUo h0U
    have hU'o : IsOpen (A ⁻¹' U) := hUo.preimage A.continuous
    obtain ⟨p, ⟨hpX, hpU⟩, _, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ :=
      hV (A ⁻¹' U) hU'o (by simpa using h0U)
    refine ⟨A p, ⟨⟨p, hpX, rfl⟩, hpU⟩, ⟨p, hpX, rfl⟩, A.symm ⁻¹' W, O,
      fun u => A (φ u), fun w => ψ (A.symm w),
      hWo.preimage A.symm.continuous, by simpa using hpW, hOo,
      A.differentiable.differentiableOn.comp hφ (Set.mapsTo_univ _ _),
      hψ.comp A.symm.differentiable.differentiableOn (fun _ hw => hw),
      ?_, fun u hu => by simp [hleft u hu]⟩
    ext w
    constructor
    · rintro ⟨u, huO, rfl⟩
      have hφW : φ u ∈ X ∩ W := himg ▸ ⟨u, huO, rfl⟩
      exact ⟨⟨φ u, hφW.1, rfl⟩, by simpa using hφW.2⟩
    · rintro ⟨⟨x, hxX, rfl⟩, hwW⟩
      have hxW : x ∈ W := by simpa using hwW
      have hmem : x ∈ φ '' O := himg.symm ▸ ⟨hxX, hxW⟩
      obtain ⟨u, huO, rfl⟩ := hmem
      exact ⟨u, huO, rfl⟩

private theorem hasDimNear_mapCLE_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (d : ℕ) (V : SetGerm0 n) :
    (V.mapCLE A).HasDimNear d ↔ V.HasDimNear d :=
  ⟨fun h => by simpa [setGerm_mapCLE_symm_mapCLE] using hasDimNear_mapCLE A.symm h,
    hasDimNear_mapCLE A⟩

private theorem dimWithBot_mapCLE {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).dimWithBot = V.dimWithBot := by
  simp [SetGerm.dimWithBot, hasDimNear_mapCLE_iff]

private theorem isVarietyGerm_mapCLE_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (q : ℕ)
    (V : SetGerm0 n) : (V.mapCLE A).IsVarietyGerm q ↔ V.IsVarietyGerm q := by
  simp [SetGerm.IsVarietyGerm, isAnalyticGerm_mapCLE_iff, dimWithBot_mapCLE]

private theorem isIrreducibleAnalyticGerm_mapCLE_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n)
    (V : SetGerm0 n) :
    (V.mapCLE A).IsIrreducibleAnalyticGerm ↔ V.IsIrreducibleAnalyticGerm := by
  constructor
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨(isAnalyticGerm_mapCLE_iff A V).mp hana, ?_, ?_⟩
    · intro h0
      apply hne
      rw [h0]
      change SetGerm.ofSet (A '' (∅ : Set (Cn n))) = ⊥
      simp
    · intro V₁ V₂ hV₁ hV₂ hunion
      have hunion' : V.mapCLE A = V₁.mapCLE A ⊔ V₂.mapCLE A := by
        rw [← setGerm_mapCLE_sup, hunion]
      rcases hirr (V₁.mapCLE A) (V₂.mapCLE A) (isAnalyticGerm_mapCLE A hV₁)
        (isAnalyticGerm_mapCLE A hV₂) hunion' with h1 | h2
      · exact Or.inl (setGerm_mapCLE_injective A h1)
      · exact Or.inr (setGerm_mapCLE_injective A h2)
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨isAnalyticGerm_mapCLE A hana, ?_, ?_⟩
    · intro h0
      apply hne
      apply setGerm_mapCLE_injective A
      rw [h0]
      change (⊥ : SetGerm0 n) = SetGerm.ofSet (A '' (∅ : Set (Cn n)))
      simp
    · intro W₁ W₂ hW₁ hW₂ hunion
      have hunion' : V = W₁.mapCLE A.symm ⊔ W₂.mapCLE A.symm := by
        calc V = (V.mapCLE A).mapCLE A.symm := (setGerm_mapCLE_symm_mapCLE A V).symm
          _ = (W₁ ⊔ W₂).mapCLE A.symm := by rw [hunion]
          _ = W₁.mapCLE A.symm ⊔ W₂.mapCLE A.symm := setGerm_mapCLE_sup A.symm W₁ W₂
      rcases hirr (W₁.mapCLE A.symm) (W₂.mapCLE A.symm) (isAnalyticGerm_mapCLE A.symm hW₁)
        (isAnalyticGerm_mapCLE A.symm hW₂) hunion' with h1 | h2
      · left
        calc V.mapCLE A = (W₁.mapCLE A.symm).mapCLE A := by rw [h1]
          _ = W₁ := setGerm_mapCLE_mapCLE_symm A W₁
      · right
        calc V.mapCLE A = (W₂.mapCLE A.symm).mapCLE A := by rw [h2]
          _ = W₂ := setGerm_mapCLE_mapCLE_symm A W₂

private theorem isIrredCompOf_mapCLE_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (W V : SetGerm0 n) :
    (W.mapCLE A).IsIrredCompOf (V.mapCLE A) ↔ W.IsIrredCompOf V := by
  constructor
  · rintro ⟨hirr, hle, hmax⟩
    refine ⟨(isIrreducibleAnalyticGerm_mapCLE_iff A W).mp hirr,
      (setGerm_mapCLE_le_iff A).mp hle, fun W' hW' hWW' hW'V => ?_⟩
    apply setGerm_mapCLE_injective A
    exact hmax (W'.mapCLE A) ((isIrreducibleAnalyticGerm_mapCLE_iff A W').mpr hW')
      (setGerm_mapCLE_mono A hWW') (setGerm_mapCLE_mono A hW'V)
  · rintro ⟨hirr, hle, hmax⟩
    refine ⟨(isIrreducibleAnalyticGerm_mapCLE_iff A W).mpr hirr,
      setGerm_mapCLE_mono A hle, fun W' hW' hWW' hW'V => ?_⟩
    have heq := hmax (W'.mapCLE A.symm)
      ((isIrreducibleAnalyticGerm_mapCLE_iff A.symm W').mpr hW')
      (by simpa [setGerm_mapCLE_symm_mapCLE] using setGerm_mapCLE_mono A.symm hWW')
      (by simpa [setGerm_mapCLE_symm_mapCLE] using setGerm_mapCLE_mono A.symm hW'V)
    calc W.mapCLE A = (W'.mapCLE A.symm).mapCLE A := by rw [heq]
      _ = W' := setGerm_mapCLE_mapCLE_symm A W'

private theorem mem_irredComponents_mapCLE_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (W V : SetGerm0 n) :
    W ∈ (V.mapCLE A).irredComponents ↔ W.mapCLE A.symm ∈ V.irredComponents := by
  change W.IsIrredCompOf (V.mapCLE A) ↔ (W.mapCLE A.symm).IsIrredCompOf V
  rw [← isIrredCompOf_mapCLE_iff A (W.mapCLE A.symm) V, setGerm_mapCLE_mapCLE_symm]

private theorem grMap_coe {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (S : Gr m n) :
    ((grMap Λ S : Gr m n) : Set (Cn n)) = Λ '' (S : Set (Cn n)) := by
  ext w
  change w ∈ Submodule.map (Λ.toLinearEquiv : Cn n →ₗ[ℂ] Cn n) S.subspace ↔
    w ∈ Λ '' (S.subspace : Set (Cn n))
  rw [Submodule.mem_map]
  rfl

private theorem grMap_symm_grMap {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (S : Gr m n) :
    grMap Λ.symm (grMap Λ S) = S := by
  apply Gr.ext
  ext w
  change w ∈ Submodule.map (Λ.symm.toLinearEquiv : Cn n →ₗ[ℂ] Cn n)
      (Submodule.map (Λ.toLinearEquiv : Cn n →ₗ[ℂ] Cn n) S.subspace) ↔ w ∈ S.subspace
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Submodule.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  · intro hw
    exact ⟨Λ w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩, Λ.symm_apply_apply w⟩

private theorem grMap_grMap_symm {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (S : Gr m n) :
    grMap Λ (grMap Λ.symm S) = S :=
  grMap_symm_grMap Λ.symm S

private theorem continuous_grMap {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    Continuous (grMap Λ : Gr m n → Gr m n) := by
  rw [continuous_iff_continuousAt]
  intro S₀
  obtain ⟨B, hB_inj, hB_range⟩ := exists_frame S₀
  let F : Gr m n → (Cn m →L[ℂ] Cn n) := fun S => S.toProj ∘L B
  have hF_cont : Continuous F := continuous_toProj.clm_comp continuous_const
  let V : Set (Gr m n) := {S | Function.Injective (F S)}
  have hVo : IsOpen V :=
    (isOpen_setOf_injective_clm (E := Cn m) (F := Cn n)).preimage hF_cont
  have hFS₀ : F S₀ = B := by
    apply ContinuousLinearMap.ext
    intro u
    have hBu : B u ∈ S₀.subspace := by
      rw [← hB_range]
      exact LinearMap.mem_range_self B.toLinearMap u
    change S₀.subspace.starProjection (B u) = B u
    exact Submodule.starProjection_eq_self_iff.mpr hBu
  have hS₀V : S₀ ∈ V := by
    change Function.Injective (F S₀)
    rw [hFS₀]
    exact hB_inj
  let G : Gr m n → (Cn m →L[ℂ] Cn n) := fun S => Λ.toContinuousLinearMap ∘L F S
  have hG_cont : Continuous G := continuous_const.clm_comp hF_cont
  have hG_inj : ∀ S ∈ V, Function.Injective (G S) := fun S hS => Λ.injective.comp hS
  have hG_range : ∀ S ∈ V,
      (grMap Λ S).subspace = LinearMap.range (G S).toLinearMap := by
    intro S hS
    have hF_range : LinearMap.range (F S).toLinearMap = S.subspace := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨u, rfl⟩
        exact Submodule.starProjection_apply_mem S.subspace (B u)
      · rw [LinearMap.finrank_range_of_inj hS, S.finrank_eq]
        simp [Cn]
    rw [grMap_subspace, ← hF_range]
    ext w
    simp only [G, Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨F S u, ⟨u, rfl⟩, rfl⟩
  have hon : ContinuousOn (grMap Λ) V :=
    continuousOn_gr_of_range hG_cont.continuousOn hG_inj hG_range
  exact hon.continuousAt (hVo.mem_nhds hS₀V)

private noncomputable def grHomeomorph {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    Gr m n ≃ₜ Gr m n where
  toFun := grMap Λ
  invFun := grMap Λ.symm
  left_inv := grMap_symm_grMap Λ
  right_inv := grMap_grMap_symm Λ
  continuous_toFun := continuous_grMap Λ
  continuous_invFun := continuous_grMap Λ.symm

/-! ### Private helpers for Steps 2–4: slice contact and generic values under `Λ` -/

private theorem admissiblePlane_grMap_iff {n q : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n)
    (S : Gr (n + 1 - q) n) :
    admissiblePlane (V.mapCLE Λ) (grMap Λ S) ↔ admissiblePlane V S := by
  have hinf : V.mapCLE Λ ⊓ SetGerm.ofSet (grMap Λ S : Set (Cn n)) =
      (V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ := by
    rw [setGerm_mapCLE_inf, grMap_coe, setGerm_mapCLE_ofSet]
  dsimp only [admissiblePlane]
  rw [hinf, isAnalyticGerm_mapCLE_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨C, hC⟩, hdim⟩
    have hC' : C.mapCLE Λ.symm ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents :=
      (mem_irredComponents_mapCLE_iff Λ C _).mp hC
    refine ⟨⟨C.mapCLE Λ.symm, hC'⟩, fun W hW => ?_⟩
    have hWA : W.mapCLE Λ ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ).irredComponents := by
      rw [mem_irredComponents_mapCLE_iff, setGerm_mapCLE_symm_mapCLE]
      exact hW
    simpa [dimWithBot_mapCLE] using hdim (W.mapCLE Λ) hWA
  · rintro ⟨⟨C, hC⟩, hdim⟩
    have hCA : C.mapCLE Λ ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ).irredComponents := by
      rw [mem_irredComponents_mapCLE_iff, setGerm_mapCLE_symm_mapCLE]
      exact hC
    refine ⟨⟨C.mapCLE Λ, hCA⟩, fun W hW => ?_⟩
    have hW' := (mem_irredComponents_mapCLE_iff Λ W _).mp hW
    have hd := hdim (W.mapCLE Λ.symm) hW'
    simpa [dimWithBot_mapCLE] using hd

private theorem isBranchParam_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) {C : SetGerm0 n}
    {γ : ℂ → Cn n} (hγ : IsBranchParam C γ) :
    IsBranchParam (C.mapCLE Λ) (Λ ∘ γ) := by
  obtain ⟨δ, hδ, hdiff, h0, hnc, himg⟩ := hγ
  refine ⟨δ, hδ, Λ.differentiable.comp_differentiableOn hdiff, by simp [h0], ?_, ?_⟩
  · intro h0'
    apply hnc
    refine h0'.mono fun t ht => ?_
    have ht' : Λ (γ t) = 0 := ht
    have := congrArg Λ.symm ht'
    simpa using this
  · have himg_eq : (Λ ∘ γ) '' disc δ = Λ '' (γ '' disc δ) := by
      ext w
      simp [Set.mem_image]
    rw [himg_eq]
    exact setGerm_mapCLE_mono Λ himg

private theorem isBranchParam_comp_cle_iff {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (C : SetGerm0 n)
    (γ : ℂ → Cn n) :
    IsBranchParam (C.mapCLE Λ) (Λ ∘ γ) ↔ IsBranchParam C γ := by
  constructor
  · intro h
    have h' := isBranchParam_comp_cle Λ.symm h
    have hcomp : Λ.symm ∘ (Λ ∘ γ) = γ := by
      ext t i
      simp
    rwa [setGerm_mapCLE_symm_mapCLE, hcomp] at h'
  · exact isBranchParam_comp_cle Λ

private theorem ord_le_ord_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) {γ : ℂ → Cn n}
    (hγ_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U)
    (hγ0 : γ 0 = 0) :
    ord γ ≤ ord (Λ ∘ γ) := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm => ?_
  obtain ⟨C, δ₁, hC, hδ₁, hbound⟩ := (ordProps.2.2.2.2.2 hγ_diff hγ0).2 m hm
  rw [ord_cn_eq]
  refine le_iInf fun i => ?_
  obtain ⟨U, hU, h0U, hdiff⟩ := hγ_diff
  have hi_diff : DifferentiableOn ℂ (fun t => (Λ (γ t)) i) U :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp
      Λ.differentiable).comp_differentiableOn hdiff
  have hi_smooth : SmoothNear (fun t => (Λ (γ t)) i) 0 :=
    ⟨U, hU, h0U, (hi_diff.contDiffOn hU).restrict_scalars ℝ⟩
  change (m : ℕ∞) ≤ ord (fun t => (Λ (γ t)) i)
  rw [ordProps.1 hi_smooth m]
  refine ⟨(‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * C, δ₁, by positivity, hδ₁, fun t ht => ?_⟩
  have h1 : ‖(Λ (γ t)) i‖ ≤ ‖Λ (γ t)‖ := PiLp.norm_apply_le (Λ (γ t)) i
  have h2 : ‖Λ (γ t)‖ ≤ ‖(Λ : Cn n →L[ℂ] Cn n)‖ * ‖γ t‖ :=
    Λ.toContinuousLinearMap.le_opNorm (γ t)
  have h3 : ‖(Λ : Cn n →L[ℂ] Cn n)‖ * ‖γ t‖ ≤ (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * ‖γ t‖ := by
    gcongr
    linarith
  have h4 : (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * ‖γ t‖ ≤
      (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * (C * ‖t‖ ^ m) := by
    gcongr
    exact hbound t ht
  calc ‖(Λ (γ t)) i‖ ≤ ‖Λ (γ t)‖ := h1
    _ ≤ ‖(Λ : Cn n →L[ℂ] Cn n)‖ * ‖γ t‖ := h2
    _ ≤ (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * ‖γ t‖ := h3
    _ ≤ (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * (C * ‖t‖ ^ m) := h4
    _ = ((‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * C) * ‖t‖ ^ m := by ring

private theorem ord_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) {γ : ℂ → Cn n}
    (hγ_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U)
    (hγ0 : γ 0 = 0) :
    ord (Λ ∘ γ) = ord γ := by
  refine le_antisymm ?_ (ord_le_ord_comp_cle Λ hγ_diff hγ0)
  obtain ⟨U, hU, h0U, hdiff⟩ := hγ_diff
  have hcomp_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ (Λ ∘ γ) U :=
    ⟨U, hU, h0U, Λ.differentiable.comp_differentiableOn hdiff⟩
  have hcomp0 : (Λ ∘ γ) 0 = 0 := by simp [hγ0]
  have hle := ord_le_ord_comp_cle Λ.symm hcomp_diff hcomp0
  have heq : Λ.symm ∘ (Λ ∘ γ) = γ := by
    ext t i
    simp
  rwa [heq] at hle

private theorem branchContactRatio_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    {C : SetGerm0 n} {γ : ℂ → Cn n} (hγ : IsBranchParam C γ) :
    branchContactRatio (f ∘ Λ.symm) (Λ ∘ γ) = branchContactRatio f γ := by
  obtain ⟨δ, hδ, hdiff, h0, _, _⟩ := hγ
  have hcomp_fn : (f ∘ Λ.symm) ∘ (Λ ∘ γ) = f ∘ γ := by
    ext t
    simp
  have hord : ord (Λ ∘ γ) = ord γ :=
    ord_comp_cle Λ ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hdiff⟩ h0
  simp only [branchContactRatio, hcomp_fn, hord]

private theorem componentContact_mapCLE {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    (C : SetGerm0 n) :
    componentContact (f ∘ Λ.symm) (C.mapCLE Λ) = componentContact f C := by
  apply le_antisymm
  · refine iSup₂_le fun γ' hγ' => ?_
    have hγ : IsBranchParam C (Λ.symm ∘ γ') := by
      have h := isBranchParam_comp_cle Λ.symm hγ'
      rwa [setGerm_mapCLE_symm_mapCLE] at h
    have hratio := branchContactRatio_comp_cle Λ f hγ
    have hcomp_eq : Λ ∘ (Λ.symm ∘ γ') = γ' := by
      ext t i
      simp
    rw [hcomp_eq] at hratio
    rw [hratio]
    exact le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsBranchParam C γ) => branchContactRatio f γ)
      (Λ.symm ∘ γ') hγ
  · refine iSup₂_le fun γ hγ => ?_
    rw [← branchContactRatio_comp_cle Λ f hγ]
    exact le_iSup₂ (f := fun (γ' : ℂ → Cn n) (_ : IsBranchParam (C.mapCLE Λ) γ') =>
        branchContactRatio (f ∘ Λ.symm) γ')
      (Λ ∘ γ) (isBranchParam_comp_cle Λ hγ)

private theorem sliceContact_mapCLE {n q : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    (V : SetGerm0 n) (S : Gr (n + 1 - q) n) :
    sliceContact (f ∘ Λ.symm) (V.mapCLE Λ) (grMap Λ S) = sliceContact f V S := by
  classical
  by_cases hS : admissiblePlane V S
  · have hS' : admissiblePlane (V.mapCLE Λ) (grMap Λ S) :=
      (admissiblePlane_grMap_iff Λ V S).mpr hS
    rw [sliceContact_of_admissible _ hS', sliceContact_of_admissible _ hS]
    have hinf : V.mapCLE Λ ⊓ SetGerm.ofSet (grMap Λ S : Set (Cn n)) =
        (V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ := by
      rw [setGerm_mapCLE_inf, grMap_coe, setGerm_mapCLE_ofSet]
    rw [hinf]
    apply le_antisymm
    · refine iSup₂_le fun C' hC' => ?_
      have hC : C'.mapCLE Λ.symm ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents :=
        (mem_irredComponents_mapCLE_iff Λ C' _).mp hC'
      have hcc := componentContact_mapCLE Λ f (C'.mapCLE Λ.symm)
      rw [setGerm_mapCLE_mapCLE_symm] at hcc
      rw [hcc]
      exact le_iSup₂ (f := fun (C : SetGerm0 n)
          (_ : C ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents) =>
          componentContact f C)
        (C'.mapCLE Λ.symm) hC
    · refine iSup₂_le fun C hC => ?_
      have hC' : C.mapCLE Λ ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ).irredComponents := by
        rw [mem_irredComponents_mapCLE_iff, setGerm_mapCLE_symm_mapCLE]
        exact hC
      rw [← componentContact_mapCLE Λ f C]
      exact le_iSup₂ (f := fun (C' : SetGerm0 n)
          (_ : C' ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ).irredComponents) =>
          componentContact (f ∘ Λ.symm) C')
        (C.mapCLE Λ) hC'
  · have hS' : ¬ admissiblePlane (V.mapCLE Λ) (grMap Λ S) := by
      rwa [admissiblePlane_grMap_iff Λ V S]
    rw [sliceContact_of_not_admissible _ hS', sliceContact_of_not_admissible _ hS]

private theorem hasGenericValueOn_mapCLE_iff {n q : ℕ} (Λ : Cn n ≃L[ℂ] Cn n)
    (f : Cn n → ℂ) (V : SetGerm0 n) (c : ℝ≥0∞) :
    HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane (V.mapCLE Λ) S}
        (sliceContact (f ∘ Λ.symm) (V.mapCLE Λ)) c ↔
      HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S}
        (sliceContact f V) c := by
  let hΛ := grHomeomorph (m := n + 1 - q) (n := n) Λ
  constructor
  · rintro ⟨U', hU'o, hU'd, hU'sub, hU'val⟩
    refine ⟨hΛ ⁻¹' U', hU'o.preimage hΛ.continuous, hU'd.preimage hΛ.isOpenMap, ?_, ?_⟩
    · intro S hS
      exact (admissiblePlane_grMap_iff Λ V S).mp (hU'sub hS)
    · intro S hS
      have hval := hU'val (grMap Λ S) hS
      rwa [sliceContact_mapCLE] at hval
  · rintro ⟨U, hUo, hUd, hUsub, hUval⟩
    refine ⟨hΛ.symm ⁻¹' U, hUo.preimage hΛ.symm.continuous, hUd.preimage hΛ.symm.isOpenMap, ?_, ?_⟩
    · intro S' hS'
      have hadm : admissiblePlane V (grMap Λ.symm S') := hUsub hS'
      have h1 := (admissiblePlane_grMap_iff Λ V (grMap Λ.symm S')).mpr hadm
      rwa [grMap_grMap_symm] at h1
    · intro S' hS'
      have hval := hUval (grMap Λ.symm S') hS'
      have hsc := sliceContact_mapCLE Λ f V (grMap Λ.symm S')
      rw [grMap_grMap_symm] at hsc
      exact hsc.trans hval

/-! ### Private helpers for Step 5: smooth factors and boundary defining functions -/

private theorem smoothNear_comp_shifted {n : ℕ} {g : Cn n → ℝ} {z₀ : Cn n}
    (hg : SmoothNear g z₀) {δ : ℝ} (hδ : 0 < δ) {γ : ℂ → Cn n}
    (hγ_diff : DifferentiableOn ℂ γ (disc δ)) (hγ0 : γ 0 = 0) :
    SmoothNear (fun t : ℂ => (g (z₀ + γ t) : ℂ)) 0 := by
  obtain ⟨U, hUo, hz₀U, hgU⟩ := hg
  let ψ : ℂ → Cn n := fun t => z₀ + γ t
  have hψ_diff : DifferentiableOn ℂ ψ (disc δ) :=
    (differentiableOn_const z₀).add hγ_diff
  have hψ_cd : ContDiffOn ℝ ∞ ψ (disc δ) :=
    (hψ_diff.contDiffOn (isOpen_disc δ)).restrict_scalars ℝ
  let W : Set ℂ := disc δ ∩ ψ ⁻¹' U
  have hWo : IsOpen W := hψ_cd.continuousOn.isOpen_inter_preimage (isOpen_disc δ) hUo
  have h0W : (0 : ℂ) ∈ W := ⟨zero_mem_disc.mpr hδ, by simp [ψ, hγ0, hz₀U]⟩
  have hcomp : ContDiffOn ℝ ∞ (fun t => g (ψ t)) W :=
    hgU.comp (hψ_cd.mono Set.inter_subset_left) fun _ ht => ht.2
  exact ⟨W, hWo, h0W, hcomp.cplx⟩

private theorem ord_shifted_mul_eq {n : ℕ} {z₀ : Cn n} {r φ : Cn n → ℝ}
    (hr : SmoothNear r z₀) (hφ : SmoothNear φ z₀) (hφ0 : φ z₀ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) {γ : ℂ → Cn n}
    (hγ_diff : DifferentiableOn ℂ γ (disc δ)) (hγ0 : γ 0 = 0) :
    ord (cplx (shiftedDefining (fun z => φ z * r z) z₀) ∘ γ) =
      ord (cplx (shiftedDefining r z₀) ∘ γ) := by
  have hr_smooth : SmoothNear (fun t => cplx (shiftedDefining r z₀) (γ t)) 0 :=
    smoothNear_comp_shifted hr hδ hγ_diff hγ0
  have hφ_smooth : SmoothNear (fun t => (φ (z₀ + γ t) : ℂ)) 0 :=
    smoothNear_comp_shifted hφ hδ hγ_diff hγ0
  have hφ0_c : ((φ (z₀ + γ 0) : ℂ)) ≠ 0 := by
    simpa [hγ0] using Complex.ofReal_ne_zero.mpr hφ0
  have heq : (cplx (shiftedDefining (fun z => φ z * r z) z₀) ∘ γ) =
      fun t => (φ (z₀ + γ t) : ℂ) * cplx (shiftedDefining r z₀) (γ t) := by
    funext t
    simp [cplx, shiftedDefining]
  rw [heq]
  exact (ordProps.2.2.2.1 hr_smooth hφ_smooth).2 hφ0_c

private theorem r_eq_zero_of_mem_frontier {n : ℕ} {Ω U : Set (Cn n)} {r : Cn n → ℝ}
    (h : IsDefiningOn Ω U r) {z : Cn n} (hzU : z ∈ U) (hzf : z ∈ frontier Ω) :
    r z = 0 := by
  by_contra hne
  rcases lt_trichotomy (r z) 0 with hlt | heq | hgt
  · have hopen : IsOpen {w ∈ U | r w < 0} :=
      h.smooth.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Iio
    have hsub : {w ∈ U | r w < 0} ⊆ Ω := fun w ⟨hwU, hrw⟩ => (h.mem_iff w hwU).mpr hrw
    have hint : z ∈ interior Ω :=
      mem_interior.mpr ⟨{w ∈ U | r w < 0}, hsub, hopen, ⟨hzU, hlt⟩⟩
    exact hzf.2 hint
  · exact hne heq
  · have hopen : IsOpen {w ∈ U | 0 < r w} :=
      h.smooth.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Ioi
    have hdisj : Disjoint {w ∈ U | 0 < r w} Ω := by
      rw [Set.disjoint_left]
      intro w ⟨hwU, hpos⟩ hwΩ
      have hlt := (h.mem_iff w hwU).mp hwΩ
      linarith
    have hnotcl : z ∉ closure Ω := by
      intro hcl
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hcl {w ∈ U | 0 < r w} hopen ⟨hzU, hgt⟩
      exact Set.disjoint_left.mp hdisj hw1 hw2
    exact hnotcl hzf.1

private theorem isLocalDefiningFunction_of_isDefiningOn {n : ℕ} {Ω U : Set (Cn n)}
    {r : Cn n → ℝ} (h : IsDefiningOn Ω U r) {z : Cn n} (hzU : z ∈ U) :
    CConvexGromov.IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω z r :=
  ⟨U, h.isOpen.mem_nhds hzU, h.smooth, h.mem_iff, h.dr_ne z hzU⟩

private theorem wirt1_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (u w : ℕ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) 0 =
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] g) 0 := by
  have hev_w : (dzbarDir (1 : ℂ))^[w] f =ᶠ[𝓝 (0 : ℂ)] (dzbarDir (1 : ℂ))^[w] g := by
    induction w with
    | zero => exact h
    | succ w ih =>
      simp only [Function.iterate_succ_apply']
      obtain ⟨A, hA_nhds, hA_eq⟩ := Filter.eventually_iff_exists_mem.mp ih
      obtain ⟨B, hBA, hBo, h0B⟩ := mem_nhds_iff.mp hA_nhds
      refine Filter.eventually_of_mem (hBo.mem_nhds h0B) fun x hx => ?_
      have hx_eq : (dzbarDir (1 : ℂ))^[w] f =ᶠ[𝓝 x] (dzbarDir (1 : ℂ))^[w] g :=
        Filter.eventually_of_mem (hBo.mem_nhds hx) fun y hy => hA_eq y (hBA hy)
      simp only [dzbarDir, hx_eq.fderiv_eq]
  have hev_uw : (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) =ᶠ[𝓝 (0 : ℂ)]
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] g) := by
    induction u with
    | zero => exact hev_w
    | succ u ih =>
      simp only [Function.iterate_succ_apply']
      obtain ⟨A, hA_nhds, hA_eq⟩ := Filter.eventually_iff_exists_mem.mp ih
      obtain ⟨B, hBA, hBo, h0B⟩ := mem_nhds_iff.mp hA_nhds
      refine Filter.eventually_of_mem (hBo.mem_nhds h0B) fun x hx => ?_
      have hx_eq : (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) =ᶠ[𝓝 x]
          (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] g) :=
        Filter.eventually_of_mem (hBo.mem_nhds hx) fun y hy => hA_eq y (hBA hy)
      simp only [dzDir, hx_eq.fderiv_eq]
  exact hev_uw.self_of_nhds

private theorem ord_shiftedDefining_le_of_isDefiningOn {n : ℕ}
    {Ω U₁ U₂ : Set (Cn n)} {z₀ : Cn n} {r₁ r₂ : Cn n → ℝ}
    (hz₁ : z₀ ∈ U₁) (hz₂ : z₀ ∈ U₂) (hzf : z₀ ∈ frontier Ω)
    (hr₁ : IsDefiningOn Ω U₁ r₁) (hr₂ : IsDefiningOn Ω U₂ r₂)
    {δ : ℝ} (hδ : 0 < δ) {γ : ℂ → Cn n}
    (hγ_diff : DifferentiableOn ℂ γ (disc δ)) (hγ0 : γ 0 = 0) :
    ord (cplx (shiftedDefining r₁ z₀) ∘ γ) ≤ ord (cplx (shiftedDefining r₂ z₀) ∘ γ) := by
  have hr₁0 : r₁ z₀ = 0 := r_eq_zero_of_mem_frontier hr₁ hz₁ hzf
  have hloc₁ := isLocalDefiningFunction_of_isDefiningOn hr₁ hz₁
  have hloc₂ := isLocalDefiningFunction_of_isDefiningOn hr₂ hz₂
  refine ENat.forall_natCast_le_iff_le.mp fun k hk => ?_
  rw [ord_complex_eq, le_ordScalar_iff] at hk ⊢
  intro u w huw
  obtain ⟨H, hH_cd, hH_eq⟩ := CConvexGromov.Paper.lem_18_9 Ω z₀ r₁ r₂ hloc₁ hloc₂ hr₁0 k
  obtain ⟨s₁, hs₁, hHs₁⟩ := hH_cd.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVs₁, hVo, hz₀V⟩ := mem_nhds_iff.mp hs₁
  obtain ⟨s₂, hs₂, hEqs₂⟩ := Filter.eventually_iff_exists_mem.mp hH_eq
  obtain ⟨W, hWs₂, hWo, hz₀W⟩ := mem_nhds_iff.mp hs₂
  let ψ : ℂ → Cn n := fun t => z₀ + γ t
  have hψ_diff : DifferentiableOn ℂ ψ (disc δ) :=
    (differentiableOn_const z₀).add hγ_diff
  have hψ_cd : ContDiffOn ℝ ∞ ψ (disc δ) :=
    (hψ_diff.contDiffOn (isOpen_disc δ)).restrict_scalars ℝ
  let O : Set ℂ := disc δ ∩ ψ ⁻¹' (V ∩ W ∩ U₁)
  have hOo : IsOpen O :=
    hψ_cd.continuousOn.isOpen_inter_preimage (isOpen_disc δ) ((hVo.inter hWo).inter hr₁.isOpen)
  have h0O : (0 : ℂ) ∈ O := ⟨zero_mem_disc.mpr hδ, by simp [ψ, hγ0, hz₀V, hz₀W, hz₁]⟩
  let h_fn : ℂ → ℂ := fun t => (H (ψ t) : ℂ)
  let r₁_fn : ℂ → ℂ := cplx (shiftedDefining r₁ z₀) ∘ γ
  have hev_eq : cplx (shiftedDefining r₂ z₀) ∘ γ =ᶠ[𝓝 (0 : ℂ)] h_fn * r₁_fn := by
    refine Filter.eventually_of_mem (hOo.mem_nhds h0O) fun t ht => ?_
    have htW : ψ t ∈ W := ht.2.1.2
    have hmul : r₂ (ψ t) = H (ψ t) * r₁ (ψ t) := hEqs₂ (ψ t) (hWs₂ htW)
    change (r₂ (ψ t) : ℂ) = (H (ψ t) : ℂ) * (r₁ (ψ t) : ℂ)
    rw [hmul, Complex.ofReal_mul]
  rw [wirt1_eventuallyEq hev_eq u w]
  have hk_le_inf : ((k : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  have hH_O : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) h_fn O := by
    have h1 : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) (fun t => H (ψ t)) O :=
      (hHs₁.mono hVs₁).comp ((hψ_cd.mono Set.inter_subset_left).of_le hk_le_inf)
        fun _ ht => ht.2.1.1
    exact h1.cplx
  have hr₁_O : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) r₁_fn O := by
    have h1 : ContDiffOn ℝ ∞ (fun t => r₁ (ψ t)) O :=
      hr₁.smooth.comp (hψ_cd.mono Set.inter_subset_left) fun _ ht => ht.2.2
    exact (h1.of_le hk_le_inf).cplx
  have hprod := wirtDir_mul_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w)
    hH_O hr₁_O hOo (by exact_mod_cast (by simp [midxAbs]; omega)) (x := (0 : ℂ)) h0O
  change (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (h_fn * r₁_fn)) 0 = 0
  have hwirt_eq : (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (h_fn * r₁_fn)) 0 =
      wirtDir (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w) (h_fn * r₁_fn) 0 := by
    unfold wirtDir
    rfl
  rw [hwirt_eq, hprod]
  refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  have key : ∀ a b : Fin 1 → ℕ, a 0 + b 0 < k →
      wirtDir (fun _ : Fin 1 => (1 : ℂ)) a b r₁_fn 0 = 0 := fun a b hab => by
    unfold wirtDir
    exact hk (a 0) (b 0) hab
  rw [key _ _ (by simp only [Pi.sub_apply]; omega), mul_zero]

/-- [c87:aux:W6-invariance] Invariance of generic variety contact and Catlin's `q`-type `D_q` under complex linear coordinate changes and multiplication by smooth nonvanishing factors. -/
theorem invariance {n : ℕ} :
    (∀ {q : ℕ}, 1 ≤ q → q ≤ n →
      ∀ {V : SetGerm0 n}, V.IsVarietyGerm q →
        ∀ {f : Cn n → ℂ}, SmoothNear f 0 →
          ∀ Λ : Cn n ≃L[ℂ] Cn n,
            varietyContact q (f ∘ Λ.symm) (V.mapCLE Λ) = varietyContact q f V) ∧
    (∀ {r₀ : Cn n → ℝ}, SmoothNear r₀ 0 →
      ∀ (Λ : Cn n ≃L[ℂ] Cn n) (q : ℕ),
        Catlin.C87.Dq (r₀ ∘ Λ.symm) 0 q = Catlin.C87.Dq r₀ 0 q) ∧
    (∀ {z₀ : Cn n} {r φ : Cn n → ℝ},
      SmoothNear r z₀ → SmoothNear φ z₀ → φ z₀ ≠ 0 →
      let r_tilde : Cn n → ℝ := fun z => φ z * r z
      (∀ (q : ℕ) (V : SetGerm n z₀) (S : Gr (n + 1 - q) n),
        sliceContactAt r_tilde z₀ V S = sliceContactAt r z₀ V S) ∧
      (∀ (q : ℕ) (V : SetGerm n z₀),
        varietyContactAt q r_tilde z₀ V = varietyContactAt q r z₀ V) ∧
      (∀ q : ℕ, Catlin.C87.Dq r_tilde z₀ q = Catlin.C87.Dq r z₀ q)) ∧
    (∀ {Ω U₁ U₂ : Set (Cn n)} {z₀ : Cn n} {r₁ r₂ : Cn n → ℝ},
      z₀ ∈ U₁ → z₀ ∈ U₂ → z₀ ∈ frontier Ω →
      IsDefiningOn Ω U₁ r₁ → IsDefiningOn Ω U₂ r₂ →
      ∀ q : ℕ, Catlin.C87.Dq r₁ z₀ q = Catlin.C87.Dq r₂ z₀ q) := by
  -- Step 1: Λ preserves analyticity, dimension, and irreducible components, and acts as a homeomorphism on Gr(n - q + 1, n).
  have step1 :
      (∀ (Λ : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n),
        ((V.mapCLE Λ).IsAnalyticGerm ↔ V.IsAnalyticGerm) ∧
        (V.mapCLE Λ).dimWithBot = V.dimWithBot ∧
        (∀ W : SetGerm0 n, W ∈ (V.mapCLE Λ).irredComponents ↔
          W.mapCLE Λ.symm ∈ V.irredComponents)) ∧
      (∀ (m : ℕ) (Λ : Cn n ≃L[ℂ] Cn n) (U : Set (Gr m n)),
        IsOpen U → Dense U →
        IsOpen ((grHomeomorph (m := m) Λ).symm ⁻¹' U) ∧
        Dense ((grHomeomorph (m := m) Λ).symm ⁻¹' U)) := by
    refine ⟨fun Λ V => ⟨isAnalyticGerm_mapCLE_iff Λ V, dimWithBot_mapCLE Λ V,
        fun W => mem_irredComponents_mapCLE_iff Λ W V⟩,
      fun m Λ U hUo hUd => ?_⟩
    let hΛ := grHomeomorph (m := m) (n := n) Λ
    exact ⟨hUo.preimage hΛ.symm.continuous, hUd.preimage hΛ.symm.isOpenMap⟩
  -- Step 2: Λ V ∩ Λ S = Λ(V ∩ S) and branch parametrizations correspond via γ ↦ Λ ∘ γ.
  have step2 :
      (∀ {q : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) (S : Gr (n + 1 - q) n),
        V.mapCLE Λ ⊓ SetGerm.ofSet (grMap Λ S : Set (Cn n)) =
          (V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ) ∧
      (∀ (Λ : Cn n ≃L[ℂ] Cn n) (C : SetGerm0 n) (γ : ℂ → Cn n),
        IsBranchParam (C.mapCLE Λ) (Λ ∘ γ) ↔ IsBranchParam C γ) := by
    refine ⟨fun Λ V S => ?_, fun Λ C γ => isBranchParam_comp_cle_iff Λ C γ⟩
    rw [setGerm_mapCLE_inf, grMap_coe, setGerm_mapCLE_ofSet]
  -- Step 3: ord(Λ ∘ γ) = ord(γ) and (f ∘ Λ⁻¹) ∘ (Λ ∘ γ) = f ∘ γ.
  have step3 :
      ∀ (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ) {C : SetGerm0 n} {γ : ℂ → Cn n},
        IsBranchParam C γ →
        ord (Λ ∘ γ) = ord γ ∧ (f ∘ Λ.symm) ∘ (Λ ∘ γ) = f ∘ γ := by
    intro Λ f C γ ⟨δ, hδ, hdiff, h0, _, _⟩
    refine ⟨ord_comp_cle Λ ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hdiff⟩ h0, ?_⟩
    ext t
    simp
  -- Step 4: Slice contact and generic values agree under Λ (part (a)), and taking suprema over V ↦ Λ V gives part (b).
  have step4 :
      (∀ {q : ℕ}, 1 ≤ q → q ≤ n →
        ∀ {V : SetGerm0 n}, V.IsVarietyGerm q →
          ∀ {f : Cn n → ℂ}, SmoothNear f 0 →
            ∀ Λ : Cn n ≃L[ℂ] Cn n,
              varietyContact q (f ∘ Λ.symm) (V.mapCLE Λ) = varietyContact q f V) ∧
      (∀ {r₀ : Cn n → ℝ}, SmoothNear r₀ 0 →
        ∀ (Λ : Cn n ≃L[ℂ] Cn n) (q : ℕ),
          Catlin.C87.Dq (r₀ ∘ Λ.symm) 0 q = Catlin.C87.Dq r₀ 0 q) := by
    have hpartA :
        ∀ {q : ℕ}, 1 ≤ q → q ≤ n →
          ∀ {V : SetGerm0 n}, V.IsVarietyGerm q →
            ∀ {f : Cn n → ℂ}, SmoothNear f 0 →
              ∀ Λ : Cn n ≃L[ℂ] Cn n,
                varietyContact q (f ∘ Λ.symm) (V.mapCLE Λ) = varietyContact q f V := by
      classical
      intro q hq1 _ V _ f _ Λ
      by_cases hex : ∃ c : ℝ≥0∞,
          HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S} (sliceContact f V) c
      · obtain ⟨c, hc⟩ := hex
        have hc' := (hasGenericValueOn_mapCLE_iff (q := q) Λ f V c).mpr hc
        rw [varietyContact_eq_of_hasGenericValueOn hq1 hc',
          varietyContact_eq_of_hasGenericValueOn hq1 hc]
      · have hex' : ¬ ∃ c : ℝ≥0∞,
            HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane (V.mapCLE Λ) S}
              (sliceContact (f ∘ Λ.symm) (V.mapCLE Λ)) c := by
          rintro ⟨c, hc'⟩
          exact hex ⟨c, (hasGenericValueOn_mapCLE_iff (q := q) Λ f V c).mp hc'⟩
        simp only [varietyContact, genericValOn, hex, hex', ↓reduceDIte]
    refine ⟨hpartA, fun {r₀} hr₀ Λ q => ?_⟩
    by_cases hcond : 1 ≤ q ∧ q ≤ n
    · obtain ⟨hq1, hqn⟩ := hcond
      rw [Catlin.C87.Dq_eq_iSup_zero hq1 hqn, Catlin.C87.Dq_eq_iSup_zero hq1 hqn]
      have hshift_eq : cplx (shiftedDefining (r₀ ∘ Λ.symm) 0) = (cplx r₀) ∘ Λ.symm := by
        funext z
        simp [cplx, shiftedDefining]
      have hshift0_eq : cplx (shiftedDefining r₀ 0) = cplx r₀ := by
        funext z
        simp [cplx, shiftedDefining]
      rw [hshift_eq, hshift0_eq]
      obtain ⟨U, hUo, h0U, hr₀U⟩ := hr₀
      have hcr₀ : SmoothNear (cplx r₀) 0 := ⟨U, hUo, h0U, hr₀U.cplx⟩
      apply le_antisymm
      · refine iSup₂_le fun V₀ hV₀ => ?_
        have hV₀' : (V₀.mapCLE Λ.symm).IsVarietyGerm q :=
          (isVarietyGerm_mapCLE_iff Λ.symm q V₀).mpr hV₀
        have heq := hpartA hq1 hqn hV₀' hcr₀ Λ
        rw [setGerm_mapCLE_mapCLE_symm] at heq
        rw [heq]
        exact le_iSup₂ (f := fun (W : SetGerm0 n) (_ : W.IsVarietyGerm q) =>
            varietyContact q (cplx r₀) W)
          (V₀.mapCLE Λ.symm) hV₀'
      · refine iSup₂_le fun V₀ hV₀ => ?_
        have hV₀' : (V₀.mapCLE Λ).IsVarietyGerm q :=
          (isVarietyGerm_mapCLE_iff Λ q V₀).mpr hV₀
        rw [← hpartA hq1 hqn hV₀ hcr₀ Λ]
        exact le_iSup₂ (f := fun (W : SetGerm0 n) (_ : W.IsVarietyGerm q) =>
            varietyContact q ((cplx r₀) ∘ Λ.symm) W)
          (V₀.mapCLE Λ) hV₀'
    · simp [Catlin.C87.Dq, hcond]
  -- Step 5: Part (c): invariance under multiplication by smooth nonvanishing factors and choice of local defining function.
  have step5 :
      (∀ {z₀ : Cn n} {r φ : Cn n → ℝ},
        SmoothNear r z₀ → SmoothNear φ z₀ → φ z₀ ≠ 0 →
        let r_tilde : Cn n → ℝ := fun z => φ z * r z
        (∀ (q : ℕ) (V : SetGerm n z₀) (S : Gr (n + 1 - q) n),
          sliceContactAt r_tilde z₀ V S = sliceContactAt r z₀ V S) ∧
        (∀ (q : ℕ) (V : SetGerm n z₀),
          varietyContactAt q r_tilde z₀ V = varietyContactAt q r z₀ V) ∧
        (∀ q : ℕ, Catlin.C87.Dq r_tilde z₀ q = Catlin.C87.Dq r z₀ q)) ∧
      (∀ {Ω U₁ U₂ : Set (Cn n)} {z₀ : Cn n} {r₁ r₂ : Cn n → ℝ},
        z₀ ∈ U₁ → z₀ ∈ U₂ → z₀ ∈ frontier Ω →
        IsDefiningOn Ω U₁ r₁ → IsDefiningOn Ω U₂ r₂ →
        ∀ q : ℕ, Catlin.C87.Dq r₁ z₀ q = Catlin.C87.Dq r₂ z₀ q) := by
    have hmul :
        ∀ {z₀ : Cn n} {r φ : Cn n → ℝ},
          SmoothNear r z₀ → SmoothNear φ z₀ → φ z₀ ≠ 0 →
          let r_tilde : Cn n → ℝ := fun z => φ z * r z
          (∀ (q : ℕ) (V : SetGerm n z₀) (S : Gr (n + 1 - q) n),
            sliceContactAt r_tilde z₀ V S = sliceContactAt r z₀ V S) ∧
          (∀ (q : ℕ) (V : SetGerm n z₀),
            varietyContactAt q r_tilde z₀ V = varietyContactAt q r z₀ V) ∧
          (∀ q : ℕ, Catlin.C87.Dq r_tilde z₀ q = Catlin.C87.Dq r z₀ q) := by
      intro z₀ r φ hr hφ hφ0
      dsimp only
      let r_tilde : Cn n → ℝ := fun z => φ z * r z
      have hslice : ∀ (q : ℕ) (V : SetGerm n z₀) (S : Gr (n + 1 - q) n),
          sliceContactAt r_tilde z₀ V S = sliceContactAt r z₀ V S := by
        intro q V S
        classical
        dsimp only [sliceContactAt]
        by_cases hS : admissiblePlane V.subBase S
        · rw [sliceContact_of_admissible _ hS, sliceContact_of_admissible _ hS]
          refine iSup_congr fun C => iSup_congr fun _ =>
            iSup_congr fun γ => iSup_congr fun hγ => ?_
          obtain ⟨δ, hδ, hdiff, h0, _, _⟩ := hγ
          have hord := ord_shifted_mul_eq hr hφ hφ0 hδ hdiff h0
          dsimp only [branchContactRatio, r_tilde]
          rw [hord]
        · rw [sliceContact_of_not_admissible _ hS, sliceContact_of_not_admissible _ hS]
      have hvar : ∀ (q : ℕ) (V : SetGerm n z₀),
          varietyContactAt q r_tilde z₀ V = varietyContactAt q r z₀ V := by
        intro q V
        have hfun : sliceContact (q := q) (cplx (shiftedDefining r_tilde z₀)) V.subBase =
            sliceContact (q := q) (cplx (shiftedDefining r z₀)) V.subBase := by
          funext S
          exact hslice q V S
        simp only [varietyContactAt, varietyContact, hfun]
      refine ⟨hslice, hvar, fun q => ?_⟩
      by_cases hcond : 1 ≤ q ∧ q ≤ n
      · simp only [Catlin.C87.Dq, hcond]
        exact iSup_congr fun V => iSup_congr fun _ => hvar q V
      · simp [Catlin.C87.Dq, hcond]
    refine ⟨hmul, fun {Ω U₁ U₂ z₀ r₁ r₂} hz₁ hz₂ hzf hr₁ hr₂ q => ?_⟩
    have hord_eq : ∀ {δ : ℝ} (hδ : 0 < δ) {γ : ℂ → Cn n},
        DifferentiableOn ℂ γ (disc δ) → γ 0 = 0 →
        ord (cplx (shiftedDefining r₁ z₀) ∘ γ) = ord (cplx (shiftedDefining r₂ z₀) ∘ γ) := by
      intro δ hδ γ hdiff h0
      exact le_antisymm
        (ord_shiftedDefining_le_of_isDefiningOn hz₁ hz₂ hzf hr₁ hr₂ hδ hdiff h0)
        (ord_shiftedDefining_le_of_isDefiningOn hz₂ hz₁ hzf hr₂ hr₁ hδ hdiff h0)
    have hslice : ∀ (q' : ℕ) (V : SetGerm n z₀) (S : Gr (n + 1 - q') n),
        sliceContactAt r₁ z₀ V S = sliceContactAt r₂ z₀ V S := by
      intro q' V S
      classical
      dsimp only [sliceContactAt]
      by_cases hS : admissiblePlane V.subBase S
      · rw [sliceContact_of_admissible _ hS, sliceContact_of_admissible _ hS]
        refine iSup_congr fun C => iSup_congr fun _ =>
          iSup_congr fun γ => iSup_congr fun hγ => ?_
        obtain ⟨δ, hδ, hdiff, h0, _, _⟩ := hγ
        simp only [branchContactRatio, hord_eq hδ hdiff h0]
      · rw [sliceContact_of_not_admissible _ hS, sliceContact_of_not_admissible _ hS]
    have hvar : ∀ (q' : ℕ) (V : SetGerm n z₀),
        varietyContactAt q' r₁ z₀ V = varietyContactAt q' r₂ z₀ V := by
      intro q' V
      have hfun : sliceContact (q := q') (cplx (shiftedDefining r₁ z₀)) V.subBase =
          sliceContact (q := q') (cplx (shiftedDefining r₂ z₀)) V.subBase := by
        funext S
        exact hslice q' V S
      simp only [varietyContactAt, varietyContact, hfun]
    by_cases hcond : 1 ≤ q ∧ q ≤ n
    · simp only [Catlin.C87.Dq, hcond]
      exact iSup_congr fun V => iSup_congr fun _ => hvar q V
    · simp [Catlin.C87.Dq, hcond]
  exact ⟨step4.1, step4.2, step5.1, step5.2⟩

end Catlin.C87.W6
