import Catlin.C87.W6a.AdmissibleCoords
import Catlin.Cited.AnalyticGerms
import Catlin.Cited.Grassmannian
import Catlin.Cited.ProjectiveGeneric
import Catlin.Cited.TangentCone

set_option autoImplicit false

open scoped Topology
open Catlin

namespace Catlin.C87.W6

section Helpers

private lemma toGrassmannian_isZariskiClosed {m n : ℕ} (hm : m ≤ n) {Z : Set (Gr m n)}
    (hZ : Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.IsZariskiClosed Z) :
    Catlin.Standard.Calculus.Grassmannian.IsZariskiClosed hm Z := by
  classical
  obtain ⟨T, -, hT⟩ := hZ
  intro Q P hPQ
  let bP : Module.Basis (Fin m) ℂ P :=
    Module.finBasisOfFinrankEq ℂ P
      (Catlin.Standard.Calculus.Grassmannian.finrank_of_isCompl hm Q hPQ)
  let N : ℕ := Module.finrank ℂ (P →L[ℂ] Q.subspace)
  let bHom : Module.Basis (Fin N) ℂ (P →L[ℂ] Q.subspace) :=
    Module.finBasisOfFinrankEq ℂ (P →L[ℂ] Q.subspace) rfl
  let v : (P →L[ℂ] Q.subspace) → Fin m → Cn n :=
    fun A j => (bP j : Cn n) + (A (bP j) : Cn n)
  have hv_lin : ∀ A : P →L[ℂ] Q.subspace, LinearIndependent ℂ (v A) := by
    intro A
    have hgm := Catlin.Standard.Calculus.Grassmannian.graphMap_injective hPQ.disjoint A
    exact bP.linearIndependent.map'
      (Catlin.Standard.Calculus.Grassmannian.graphMap P Q.subspace A).toLinearMap
      (LinearMap.ker_eq_bot.mpr hgm)
  have hv_mem : ∀ (A : P →L[ℂ] Q.subspace) (j : Fin m),
      v A j ∈ Catlin.Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A := by
    intro A j
    change v A j ∈ (Catlin.Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A).subspace
    rw [Catlin.Standard.Calculus.Grassmannian.mem_graphChart_iff]
    exact ⟨bP j, rfl⟩
  let coordEval (p : Fin m × Fin n) : (P →L[ℂ] Q.subspace) →ₗ[ℂ] ℂ :=
    { toFun := fun A => (A (bP p.1) : Cn n) p.2
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp }
  let linEntry : Fin m × Fin n → MvPolynomial (Fin N) ℂ := fun p =>
    MvPolynomial.C ((bP p.1 : Cn n) p.2) +
      ∑ i : Fin N, MvPolynomial.C (coordEval p (bHom i)) * MvPolynomial.X i
  have heval_linEntry : ∀ (A : P →L[ℂ] Q.subspace) (p : Fin m × Fin n),
      MvPolynomial.eval (fun i => bHom.repr A i) (linEntry p) = v A p.1 p.2 := by
    intro A p
    have hA_eq : A = ∑ i : Fin N, bHom.repr A i • bHom i := (bHom.sum_repr A).symm
    have hAp_eq : (A (bP p.1) : Cn n) p.2 =
        ∑ i : Fin N, bHom.repr A i * coordEval p (bHom i) := by
      change coordEval p A = _
      conv_lhs => rw [hA_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    simp only [linEntry, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hcomm : (∑ i : Fin N, coordEval p (bHom i) * bHom.repr A i) =
        (A (bP p.1) : Cn n) p.2 := by
      rw [hAp_eq]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    rfl
  let polyFn : MvPolynomial (Fin m × Fin n) ℂ → (P →L[ℂ] Q.subspace) → ℂ :=
    fun G A => Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.frameEval (v A) G
  refine ⟨polyFn '' T, ?_, ?_⟩
  · rintro _ ⟨G, -, rfl⟩
    refine ⟨N, bHom, MvPolynomial.bind₁ linEntry G, fun A => ?_⟩
    rw [Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.eval_bind₁_eq]
    simp only [polyFn, Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.frameEval,
      heval_linEntry]
  · ext A
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image]
    exact hT (Catlin.Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A)
      (v A) (hv_lin A) (hv_mem A)

private lemma isOpen_dense_compl_of_isProperZariskiClosed {m n : ℕ} (hm : m ≤ n)
    {Z : Set (Gr m n)}
    (hZ : Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.IsProperZariskiClosed Z) :
    IsOpen Zᶜ ∧ Dense Zᶜ := by
  have hZg : Catlin.Standard.Calculus.Grassmannian.IsZariskiClosed hm Z :=
    toGrassmannian_isZariskiClosed hm hZ.1
  have hZ_closed : IsClosed Z := hZg.isClosed
  have hZ_nd : IsNowhereDense Z :=
    (Catlin.Cited.grassmannian.2.2.2.2.2 hm Z hZg hZ.2).1
  have hinter : interior Z = ∅ := by
    simpa [IsNowhereDense, hZ_closed.closure_eq] using hZ_nd
  exact ⟨hZ_closed.isOpen_compl, interior_eq_empty_iff_dense_compl.mp hinter⟩

private lemma projDimWithBot_eq_projGeneric {n : ℕ} (Y : Set (ProjCn n)) :
    Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y =
      Catlin.Standard.AnalyticGeometry.TangentCone.projDimWithBot Y := by
  have hset :
      {k : ℕ | Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.projHasDim k Y} =
        {d : ℕ | ∃ y ∈ Y, Catlin.Standard.AnalyticGeometry.TangentCone.IsProjManifoldAt d Y y} := by
    ext k
    simp only [Set.mem_ofPred_eq,
      Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.projHasDim,
      Catlin.Standard.AnalyticGeometry.TangentCone.IsProjManifoldAt]
    constructor
    · rintro ⟨y, hy, hman⟩; exact ⟨y, hy, hy, hman⟩
    · rintro ⟨y, hy, -, hman⟩; exact ⟨y, hy, hman⟩
  change sSup ((fun k : ℕ => (k : WithBot ℕ)) '' _) =
      sSup ((fun d : ℕ => (d : WithBot ℕ)) '' _)
  rw [hset]

private lemma mapCLE_symm_mapCLE' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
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

private lemma mapCLE_mapCLE_symm' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A.symm).mapCLE A = V :=
  mapCLE_symm_mapCLE' A.symm V

private lemma mapCLE_injective' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) :
    Function.Injective (SetGerm.mapCLE A : SetGerm0 n → SetGerm0 n) := by
  intro V₁ V₂ h
  rw [← mapCLE_symm_mapCLE' A V₁, ← mapCLE_symm_mapCLE' A V₂, h]

private lemma mapCLE_mono' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {V₁ V₂ : SetGerm0 n} (h : V₁ ≤ V₂) :
    V₁.mapCLE A ≤ V₂.mapCLE A := by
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

private lemma mapCLE_le_iff' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {V₁ V₂ : SetGerm0 n} :
    V₁.mapCLE A ≤ V₂.mapCLE A ↔ V₁ ≤ V₂ :=
  ⟨fun h => by simpa [mapCLE_symm_mapCLE'] using mapCLE_mono' A.symm h, mapCLE_mono' A⟩

private lemma mapCLE_bot' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) :
    (⊥ : SetGerm0 n).mapCLE A = ⊥ := by
  change SetGerm.ofSet (A '' ∅) = SetGerm.ofSet ∅
  simp

private lemma mapCLE_sup' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V₁ V₂ : SetGerm0 n) :
    (V₁ ⊔ V₂).mapCLE A = V₁.mapCLE A ⊔ V₂.mapCLE A := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.ofSet (A '' (X₁ ∪ X₂)) = SetGerm.ofSet (A '' X₁ ∪ A '' X₂)
      rw [Set.image_union]

private lemma isAnalyticGerm_mapCLE' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {V : SetGerm0 n}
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

private lemma isAnalyticGerm_mapCLE_iff' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).IsAnalyticGerm ↔ V.IsAnalyticGerm :=
  ⟨fun h => by simpa [mapCLE_symm_mapCLE'] using isAnalyticGerm_mapCLE' A.symm h,
    isAnalyticGerm_mapCLE' A⟩

private lemma hasDimNear_mapCLE' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {d : ℕ} {V : SetGerm0 n}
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

private lemma hasDimNear_mapCLE_iff' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (d : ℕ) (V : SetGerm0 n) :
    (V.mapCLE A).HasDimNear d ↔ V.HasDimNear d :=
  ⟨fun h => by simpa [mapCLE_symm_mapCLE'] using hasDimNear_mapCLE' A.symm h,
    hasDimNear_mapCLE' A⟩

private lemma dimWithBot_mapCLE' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).dimWithBot = V.dimWithBot := by
  simp [SetGerm.dimWithBot, hasDimNear_mapCLE_iff']

private lemma isIrreducibleAnalyticGerm_mapCLE_iff' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n)
    (V : SetGerm0 n) :
    (V.mapCLE A).IsIrreducibleAnalyticGerm ↔ V.IsIrreducibleAnalyticGerm := by
  constructor
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨(isAnalyticGerm_mapCLE_iff' A V).mp hana, fun h0 => hne (by simp [h0, mapCLE_bot']), ?_⟩
    intro V₁ V₂ hV₁ hV₂ hunion
    have hunion' : V.mapCLE A = V₁.mapCLE A ⊔ V₂.mapCLE A := by
      rw [← mapCLE_sup', hunion]
    rcases hirr (V₁.mapCLE A) (V₂.mapCLE A) (isAnalyticGerm_mapCLE' A hV₁)
      (isAnalyticGerm_mapCLE' A hV₂) hunion' with h1 | h2
    · exact Or.inl (mapCLE_injective' A h1)
    · exact Or.inr (mapCLE_injective' A h2)
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨isAnalyticGerm_mapCLE' A hana, ?_, ?_⟩
    · intro h0
      apply hne
      apply mapCLE_injective' A
      simpa [mapCLE_bot'] using h0
    · intro W₁ W₂ hW₁ hW₂ hunion
      have hunion' : V = W₁.mapCLE A.symm ⊔ W₂.mapCLE A.symm := by
        calc V = (V.mapCLE A).mapCLE A.symm := (mapCLE_symm_mapCLE' A V).symm
          _ = (W₁ ⊔ W₂).mapCLE A.symm := by rw [hunion]
          _ = W₁.mapCLE A.symm ⊔ W₂.mapCLE A.symm := mapCLE_sup' A.symm W₁ W₂
      rcases hirr (W₁.mapCLE A.symm) (W₂.mapCLE A.symm) (isAnalyticGerm_mapCLE' A.symm hW₁)
        (isAnalyticGerm_mapCLE' A.symm hW₂) hunion' with h1 | h2
      · left
        calc V.mapCLE A = (W₁.mapCLE A.symm).mapCLE A := by rw [h1]
          _ = W₁ := mapCLE_mapCLE_symm' A W₁
      · right
        calc V.mapCLE A = (W₂.mapCLE A.symm).mapCLE A := by rw [h2]
          _ = W₂ := mapCLE_mapCLE_symm' A W₂

private lemma isIrredCompOf_mapCLE_iff' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (W V : SetGerm0 n) :
    (W.mapCLE A).IsIrredCompOf (V.mapCLE A) ↔ W.IsIrredCompOf V := by
  constructor
  · rintro ⟨hirr, hle, hmax⟩
    refine ⟨(isIrreducibleAnalyticGerm_mapCLE_iff' A W).mp hirr,
      (mapCLE_le_iff' A).mp hle, fun W' hW' hWW' hW'V => ?_⟩
    apply mapCLE_injective' A
    exact hmax (W'.mapCLE A) ((isIrreducibleAnalyticGerm_mapCLE_iff' A W').mpr hW')
      (mapCLE_mono' A hWW') (mapCLE_mono' A hW'V)
  · rintro ⟨hirr, hle, hmax⟩
    refine ⟨(isIrreducibleAnalyticGerm_mapCLE_iff' A W).mpr hirr,
      mapCLE_mono' A hle, fun W' hW' hWW' hW'V => ?_⟩
    have heq := hmax (W'.mapCLE A.symm)
      ((isIrreducibleAnalyticGerm_mapCLE_iff' A.symm W').mpr hW')
      (by simpa [mapCLE_symm_mapCLE'] using mapCLE_mono' A.symm hWW')
      (by simpa [mapCLE_symm_mapCLE'] using mapCLE_mono' A.symm hW'V)
    calc W.mapCLE A = (W'.mapCLE A.symm).mapCLE A := by rw [heq]
      _ = W' := mapCLE_mapCLE_symm' A W'

private lemma irredComponents_mapCLE' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).irredComponents = (fun W => W.mapCLE A) '' V.irredComponents := by
  ext W
  simp only [SetGerm.irredComponents, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hW
    refine ⟨W.mapCLE A.symm, ?_, mapCLE_mapCLE_symm' A W⟩
    rw [← isIrredCompOf_mapCLE_iff' A (W.mapCLE A.symm) V, mapCLE_mapCLE_symm']
    exact hW
  · rintro ⟨W', hW', rfl⟩
    exact (isIrredCompOf_mapCLE_iff' A W' V).mpr hW'

private lemma mapCLE_finset_sup {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (s : Finset (SetGerm0 n)) :
    (s.sup id).mapCLE A = s.sup (fun W => W.mapCLE A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [mapCLE_bot']
  | insert a s ha ih =>
    simp only [Finset.sup_insert, id_eq]
    rw [mapCLE_sup', ih]

private lemma purePart_mapCLE' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (q : ℕ) (V : SetGerm0 n) :
    (V.mapCLE A).purePart q = (V.purePart q).mapCLE A := by
  classical
  by_cases hfin : V.irredComponents.Finite
  · have hfin' : (V.mapCLE A).irredComponents.Finite := by
      rw [irredComponents_mapCLE']
      exact hfin.image _
    have hfs' : hfin'.toFinset = hfin.toFinset.image (fun W => W.mapCLE A) := by
      ext W
      simp [irredComponents_mapCLE']
    have hflt : hfin'.toFinset.filter (fun W => W.dimWithBot = (q : WithBot ℕ)) =
        (hfin.toFinset.filter (fun W => W.dimWithBot = (q : WithBot ℕ))).image
          (fun W => W.mapCLE A) := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_image, hfs']
      constructor
      · rintro ⟨⟨W', hW', rfl⟩, hdim⟩
        refine ⟨W', ⟨hW', ?_⟩, rfl⟩
        simpa [dimWithBot_mapCLE'] using hdim
      · rintro ⟨W', ⟨hW', hdim⟩, rfl⟩
        exact ⟨⟨W', hW', rfl⟩, by simpa [dimWithBot_mapCLE'] using hdim⟩
    simp only [SetGerm.purePart, hfin, hfin', ↓reduceDIte]
    rw [hflt, Finset.sup_image, mapCLE_finset_sup]
    rfl
  · have hfin' : ¬ (V.mapCLE A).irredComponents.Finite := by
      intro h
      apply hfin
      have himg : V.irredComponents = (fun W => W.mapCLE A.symm) '' (V.mapCLE A).irredComponents := by
        rw [irredComponents_mapCLE', ← Set.image_comp]
        ext W
        simp [mapCLE_symm_mapCLE']
      rw [himg]
      exact h.image _
    simp only [SetGerm.purePart, hfin, hfin', ↓reduceDIte]
    exact (mapCLE_bot' A).symm

private lemma tangentCone_mapCLE' {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (X : SetGerm0 n) :
    tangentCone (X.mapCLE A) = A '' tangentCone X := by
  induction X using Quotient.inductionOn' with
  | h S =>
    change tangentConeSet (A '' S) = A '' tangentConeSet S
    ext w
    constructor
    · rintro ⟨z, c, hz, hz0, hcw⟩
      refine ⟨A.symm w, ⟨fun ν => A.symm (z ν), c, fun ν => ?_, ?_, ?_⟩,
        A.apply_symm_apply w⟩
      · obtain ⟨x, hx, hAx⟩ := hz ν
        dsimp only
        rw [← hAx]
        simpa using hx
      · have hlim : Filter.Tendsto (fun ν => A.symm (z ν)) Filter.atTop (𝓝 (A.symm 0)) :=
          (A.symm.continuous.continuousAt (x := (0 : Cn n))).tendsto.comp hz0
        simpa using hlim
      · have hlim := (A.symm.continuous.continuousAt (x := w)).tendsto.comp hcw
        refine hlim.congr fun ν => ?_
        simp [map_smul]
    · rintro ⟨u, ⟨z, c, hz, hz0, hcu⟩, rfl⟩
      refine ⟨fun ν => A (z ν), c, fun ν => ⟨z ν, hz ν, rfl⟩, ?_, ?_⟩
      · have hlim : Filter.Tendsto (fun ν => A (z ν)) Filter.atTop (𝓝 (A 0)) :=
          (A.continuous.continuousAt (x := (0 : Cn n))).tendsto.comp hz0
        simpa using hlim
      · have hlim := (A.continuous.continuousAt (x := u)).tendsto.comp hcu
        refine hlim.congr fun ν => ?_
        simp [map_smul]

private lemma exists_unitary_map_eq_coordKernelLq {n q : ℕ} (hq_lt : q < n)
    (L : Gr (n - q) n) :
    ∃ U : Cn n ≃ₗᵢ[ℂ] Cn n,
      Submodule.map U.toLinearMap L.subspace = coordKernelLq n q := by
  let bL : OrthonormalBasis (Fin (Module.finrank ℂ L.subspace)) ℂ L.subspace :=
    stdOrthonormalBasis ℂ L.subspace
  let eL : Fin (n - q) ≃ Fin (Module.finrank ℂ L.subspace) := finCongr L.finrank_eq.symm
  let s : Set (Fin n) := {k : Fin n | q ≤ k.val}
  let v : Fin n → Cn n := fun k =>
    if hk : q ≤ k.val then ((bL (eL ⟨k.val - q, by omega⟩) : L.subspace) : Cn n) else 0
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      have hk' : q ≤ k.val := hk
      change ‖v k‖ = 1
      simp only [v, hk', ↓reduceDIte]
      exact bL.orthonormal.1 _
    · rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hne
      have hk₁' : q ≤ k₁.val := hk₁
      have hk₂' : q ≤ k₂.val := hk₂
      change inner ℂ (v k₁) (v k₂) = 0
      simp only [v, hk₁', hk₂', ↓reduceDIte]
      have hidx_ne : eL ⟨k₁.val - q, by omega⟩ ≠ eL ⟨k₂.val - q, by omega⟩ := by
        intro heq
        apply hne
        have hinj : k₁.val - q = k₂.val - q := congrArg Fin.val (eL.injective heq)
        have hval : k₁.val = k₂.val := by
          rw [← Nat.sub_add_cancel hk₁', ← Nat.sub_add_cancel hk₂', hinj]
        exact Subtype.ext (Fin.ext hval)
      exact bL.orthonormal.2 hidx_ne
  have hcard : Module.finrank ℂ (Cn n) = Fintype.card (Fin n) := by
    simp [Cn, CConvexGromov.Cn]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let b₀ : OrthonormalBasis (Fin n) ℂ (Cn n) := EuclideanSpace.basisFun (Fin n) ℂ
  let U : Cn n ≃ₗᵢ[ℂ] Cn n := b.equiv b₀ (Equiv.refl _)
  refine ⟨U, ?_⟩
  let f : Fin (n - q) → Cn n := fun j => b ⟨q + j.val, by omega⟩
  have hf_mem : ∀ j : Fin (n - q), f j ∈ L.subspace := by
    intro j
    have hmem_s : (⟨q + j.val, by omega⟩ : Fin n) ∈ s := by simp [s]
    have hbv : b ⟨q + j.val, by omega⟩ = v ⟨q + j.val, by omega⟩ := hb _ hmem_s
    have hle : q ≤ (⟨q + j.val, by omega⟩ : Fin n).val := by simp
    change b ⟨q + j.val, by omega⟩ ∈ L.subspace
    rw [hbv]
    simp only [v, hle, ↓reduceDIte]
    exact (bL _).2
  have hf_li : LinearIndependent ℂ f := by
    have hinj : Function.Injective (fun j : Fin (n - q) => (⟨q + j.val, by omega⟩ : Fin n)) := by
      intro j₁ j₂ h
      exact Fin.ext (by have := Fin.mk.inj h; omega)
    exact b.toBasis.linearIndependent.comp _ hinj
  have hL_eq : L.subspace = Submodule.span ℂ (Set.range f) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hf_mem j
    · rw [finrank_span_eq_card hf_li, Fintype.card_fin, L.finrank_eq]
  have hU_f : ∀ j : Fin (n - q), U (f j) = (Cn.e ⟨q + j.val, by omega⟩ : Cn n) := by
    intro j
    have h1 : U (f j) = b₀ ⟨q + j.val, by omega⟩ := by
      dsimp [U, f]
      rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
    rw [h1]
    exact EuclideanSpace.basisFun_apply (Fin n) ℂ ⟨q + j.val, by omega⟩
  have hmap_span : Submodule.map U.toLinearMap L.subspace =
      Submodule.span ℂ (Set.range fun j : Fin (n - q) => (Cn.e ⟨q + j.val, by omega⟩ : Cn n)) := by
    rw [hL_eq, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext z
    simp [Function.comp, hU_f]
  rw [hmap_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_coordKernelLq_iff]
    intro k hk
    have hne : k ≠ ⟨q + j.val, by omega⟩ := fun h => by
      have hval := congrArg Fin.val h
      dsimp at hval
      omega
    simp [Cn.e, hne]
  · intro z hz
    rw [mem_coordKernelLq_iff] at hz
    have hz_eq : z = ∑ j : Fin (n - q),
        z ⟨q + j.val, by omega⟩ • (Cn.e ⟨q + j.val, by omega⟩ : Cn n) := by
      apply Cn.ext
      intro k
      change z k = (EuclideanSpace.proj (𝕜 := ℂ) k)
        (∑ j : Fin (n - q), z ⟨q + j.val, by omega⟩ • (Cn.e ⟨q + j.val, by omega⟩ : Cn n))
      rw [map_sum]
      by_cases hk : k.val < q
      · rw [hz k hk]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : k ≠ ⟨q + j.val, by omega⟩ := fun h => by
          have hval := congrArg Fin.val h
          dsimp at hval
          omega
        simp [Cn.e, hne]
      · let j₀ : Fin (n - q) := ⟨k.val - q, by omega⟩
        symm
        rw [Finset.sum_eq_single j₀]
        · have hj₀ : (⟨q + j₀.val, by omega⟩ : Fin n) = k := Fin.ext (by dsimp [j₀]; omega)
          simp [Cn.e, hj₀]
        · intro j _ hjj₀
          have hne : k ≠ ⟨q + j.val, by omega⟩ := fun h => by
            apply hjj₀
            have hval := congrArg Fin.val h
            dsimp at hval
            exact Fin.ext (by dsimp [j₀]; omega)
          simp [Cn.e, hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j₀))
    rw [hz_eq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Helpers

/-- [c87:aux:W6-admissible-exist] Generic `(n - q)`-planes meet `C_0(V_q)` only at `0` and each becomes `L_q` after a unitary change of coordinates. -/
theorem admissibleExist {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q < n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) :
    IsGenericSet {L : Gr (n - q) n |
      (L : Set (Cn n)) ∩ tangentCone (V.purePart q) = {(0 : Cn n)}} ∧
    ∀ L : Gr (n - q) n,
      (L : Set (Cn n)) ∩ tangentCone (V.purePart q) = {(0 : Cn n)} →
      ∃ U : Cn n ≃ₗᵢ[ℂ] Cn n,
        Submodule.map U.toLinearMap L.subspace = coordKernelLq n q ∧
        admissibleCoordMap q V U.toContinuousLinearEquiv := by
  have hPure : (V.purePart q).IsPureVarietyGerm q :=
    (Catlin.Cited.analyticGerms_purePart_lowerPart hV).2.1
  have hVq_var : (V.purePart q).IsVarietyGerm q := hPure.1
  have hVq_ana : (V.purePart q).IsAnalyticGerm := hVq_var.1
  have hVq_dim : (V.purePart q).dimWithBot = (q : WithBot ℕ) := hVq_var.2
  let Y : Set (ProjCn n) := projOfSet (tangentCone (V.purePart q))
  have step1 : Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.IsProjectiveAlgebraicSet Y ∧
      Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y =
        ((q - 1 : ℕ) : WithBot ℕ) := by
    have hY_alg := Catlin.Cited.tangentCone_isProjAlgSet hVq_ana
    have hY_dim := Catlin.Cited.tangentCone_projDimWithBot hVq_ana hq_pos hVq_dim
    refine ⟨?_, ?_⟩
    · rw [Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.isProjectiveAlgebraicSet_iff_eval_rep_zero]
      exact hY_alg
    · rw [projDimWithBot_eq_projGeneric]
      exact hY_dim
  have step2 : ∃ Z : Set (Gr (n - q) n),
      IsOpen Zᶜ ∧ Dense Zᶜ ∧
      {S : Gr (n - q) n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty} ⊆ Z := by
    have hdim_lt :
        Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y +
          (((n - q) - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) := by
      rw [step1.2]
      norm_cast
      omega
    obtain ⟨Z, hZ_prop, hZ_sub⟩ :=
      Catlin.Cited.projectiveGeneric.1 (by omega) (Nat.sub_le n q) step1.1 hdim_lt
    obtain ⟨hZc_open, hZc_dense⟩ := isOpen_dense_compl_of_isProperZariskiClosed (Nat.sub_le n q) hZ_prop
    exact ⟨Z, hZc_open, hZc_dense, hZ_sub⟩
  have step3 : IsGenericSet {L : Gr (n - q) n |
      (L : Set (Cn n)) ∩ tangentCone (V.purePart q) = {(0 : Cn n)}} := by
    obtain ⟨Z, hZc_open, hZc_dense, hZ_sub⟩ := step2
    refine ⟨Zᶜ, hZc_open, hZc_dense, fun L hL_compl => ?_⟩
    have hemp : projOfSet (L : Set (Cn n)) ∩ Y = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      exact hL_compl (hZ_sub ⟨y, hy⟩)
    exact (Catlin.Standard.AnalyticGeometry.TangentCone.projOfSet_inter_eq_empty_iff_eq_zero_of_cone
      (fun c _ z hz => L.subspace.smul_mem c hz)
      (fun c _ z hz => smul_mem_tangentCone c hz)
      L.zero_mem
      (zero_mem_tangentCone_of_memBase hVq_var.memBase)).mp hemp
  have step4 : ∀ L : Gr (n - q) n,
      (L : Set (Cn n)) ∩ tangentCone (V.purePart q) = {(0 : Cn n)} →
      ∃ U : Cn n ≃ₗᵢ[ℂ] Cn n,
        Submodule.map U.toLinearMap L.subspace = coordKernelLq n q ∧
        admissibleCoordMap q V U.toContinuousLinearEquiv := by
    intro L hL
    obtain ⟨U, hU_map⟩ := exists_unitary_map_eq_coordKernelLq hq_lt L
    refine ⟨U, hU_map, ?_⟩
    dsimp [admissibleCoordMap, admissibleCoords]
    let A : Cn n ≃L[ℂ] Cn n := U.toContinuousLinearEquiv
    have hLq_img : (coordKernelLq n q : Set (Cn n)) = A '' (L : Set (Cn n)) := by
      rw [← hU_map]
      ext w
      change w ∈ Submodule.map U.toLinearMap L.subspace ↔ w ∈ A '' (L.subspace : Set (Cn n))
      rw [Submodule.mem_map]
      rfl
    have hcone_img :
        tangentCone ((V.mapCLE A).purePart q) = A '' tangentCone (V.purePart q) := by
      rw [purePart_mapCLE', tangentCone_mapCLE']
    rw [hLq_img, hcone_img, ← Set.image_inter A.injective, hL]
    simp
  exact ⟨step3, step4⟩

end Catlin.C87.W6
