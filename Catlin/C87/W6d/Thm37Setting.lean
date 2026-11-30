import Catlin.C87.W6a.AdmissibleCoords
import Catlin.C87.W6a.IdealType

/-!
# Catlin.C87.W6d.Thm37Setting

Standing data and good-plane sets for Theorem 3.7 (Catlin 1987, §3 (IV), p. 155;
blueprint convention `c87:conv:W6-thm37`).

* `Gr.cast` and `Gr.mapCLE`: dimension-index transport and linear-coordinate pushforward on
  Grassmannians `Gr m n`.
* `SetGerm` / `admissiblePlane` invariance under continuous `ℂ`-linear equivalences
  `A : Cn n ≃L[ℂ] Cn n`.
* `Prop31Chart` and `chartBranchMin`: bundled local slice chart of `c87:prop:3.1` in admissible
  coordinates together with the chartwise minimum branch vanishing order `m_j(f)` of
  `c87:aux:W6-chart-min`.
* `thm37CodimVariety`, `thm37GoodPlanes`, `chooseAttainingElem`, `thm37RecVariety`, `thm37RecFn`:
  total recursive cut-out varieties `V^{n-k}` and good plane sets `E_k ⊆ Gr(k, n)`.
* `Catlin.C87.W6.thm37Setting`: the primary convention structure bundling `(n, q, I)` and the
  recursively chosen sequence `f_k ∈ I`, with projections `d`, `Vc`, `V`, `E` and constructor
  `thm37Setting.ofBranchAttainment`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-! ### Grassmannian index cast and linear pushforward -/

namespace Gr

/-- Reindex `S ∈ Gr(m₁, n)` along an equality `m₁ = m₂` without changing the underlying subspace. -/
def cast {m₁ m₂ n : ℕ} (h : m₁ = m₂) (S : Gr m₁ n) : Gr m₂ n where
  subspace := S.subspace
  finrank_eq := S.finrank_eq.trans h

@[simp] theorem subspace_cast {m₁ m₂ n : ℕ} (h : m₁ = m₂) (S : Gr m₁ n) :
    (S.cast h).subspace = S.subspace := rfl

@[simp] theorem coe_cast {m₁ m₂ n : ℕ} (h : m₁ = m₂) (S : Gr m₁ n) :
    ((S.cast h : Gr m₂ n) : Set (Cn n)) = (S : Set (Cn n)) := rfl

@[simp] theorem mem_cast_iff {m₁ m₂ n : ℕ} (h : m₁ = m₂) (S : Gr m₁ n) (z : Cn n) :
    z ∈ S.cast h ↔ z ∈ S := Iff.rfl

@[simp] theorem cast_rfl {m n : ℕ} (S : Gr m n) : S.cast rfl = S := rfl

@[simp] theorem cast_cast {m₁ m₂ m₃ n : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃) (S : Gr m₁ n) :
    (S.cast h₁).cast h₂ = S.cast (h₁.trans h₂) := rfl

/-- Pushforward `A(S) ∈ Gr(m, n)` of an `m`-plane `S` under `A : ℂⁿ ≃L[ℂ] ℂⁿ`. -/
noncomputable def mapCLE {m n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (S : Gr m n) : Gr m n where
  subspace := Submodule.map A.toLinearMap S.subspace
  finrank_eq :=
    (Submodule.equivMapOfInjective A.toLinearMap A.injective S.subspace).symm.finrank_eq.trans
      S.finrank_eq

@[simp] theorem subspace_mapCLE {m n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (S : Gr m n) :
    (S.mapCLE A).subspace = Submodule.map A.toLinearMap S.subspace := rfl

@[simp] theorem mem_mapCLE_iff {m n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (S : Gr m n) (w : Cn n) :
    w ∈ S.mapCLE A ↔ A.symm w ∈ S := by
  change w ∈ Submodule.map A.toLinearMap S.subspace ↔ A.symm w ∈ S.subspace
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hw
    exact ⟨A.symm w, hw, A.apply_symm_apply w⟩

@[simp] theorem coe_mapCLE {m n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (S : Gr m n) :
    ((S.mapCLE A : Gr m n) : Set (Cn n)) = A '' (S : Set (Cn n)) := by
  ext w
  change w ∈ Submodule.map A.toLinearMap S.subspace ↔ w ∈ A '' (S.subspace : Set (Cn n))
  rw [Submodule.mem_map]
  rfl

@[simp] theorem mapCLE_refl {m n : ℕ} (S : Gr m n) :
    S.mapCLE (ContinuousLinearEquiv.refl ℂ (Cn n)) = S := by
  ext z
  simp

@[simp] theorem mapCLE_symm_mapCLE {m n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (S : Gr m n) :
    (S.mapCLE A).mapCLE A.symm = S := by
  ext z
  simp

@[simp] theorem mapCLE_mapCLE_symm {m n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (S : Gr m n) :
    (S.mapCLE A.symm).mapCLE A = S := by
  ext z
  simp

@[simp] theorem cast_mapCLE {m₁ m₂ n : ℕ} (h : m₁ = m₂) (A : Cn n ≃L[ℂ] Cn n) (S : Gr m₁ n) :
    (S.mapCLE A).cast h = (S.cast h).mapCLE A := rfl

end Gr

/-! ### Linear equivalence invariance of `SetGerm` and `admissiblePlane` -/

namespace SetGerm

section MapCLE

variable {n : ℕ}

@[simp] theorem mapCLE_ofSet (A : Cn n ≃L[ℂ] Cn n) (X : Set (Cn n)) :
    (ofSet X : SetGerm0 n).mapCLE A = ofSet (A '' X) := rfl

@[simp] theorem mapCLE_refl (V : SetGerm0 n) :
    V.mapCLE (ContinuousLinearEquiv.refl ℂ (Cn n)) = V := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change ofSet ((ContinuousLinearEquiv.refl ℂ (Cn n)) '' X) = ofSet X
    simp

@[simp] theorem mapCLE_symm_mapCLE (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).mapCLE A.symm = V := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change ofSet (A.symm '' (A '' X)) = ofSet X
    rw [ofSet_eq_iff]
    refine Filter.Eventually.of_forall fun z => propext ?_
    constructor
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      simpa using hx
    · intro hz
      exact ⟨A z, ⟨z, hz, rfl⟩, A.symm_apply_apply z⟩

@[simp] theorem mapCLE_mapCLE_symm (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A.symm).mapCLE A = V :=
  mapCLE_symm_mapCLE A.symm V

theorem mapCLE_injective (A : Cn n ≃L[ℂ] Cn n) :
    Function.Injective (mapCLE A : SetGerm0 n → SetGerm0 n) := by
  intro V₁ V₂ h
  rw [← mapCLE_symm_mapCLE A V₁, ← mapCLE_symm_mapCLE A V₂, h]

theorem mapCLE_mono (A : Cn n ≃L[ℂ] Cn n) {V₁ V₂ : SetGerm0 n} (h : V₁ ≤ V₂) :
    V₁.mapCLE A ≤ V₂.mapCLE A := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change ofSet (A '' X₁) ≤ ofSet (A '' X₂)
      rw [ofSet_le_iff]
      have ht : Filter.Tendsto A.symm (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
        simpa using (A.symm.continuous.continuousAt (x := (0 : Cn n))).tendsto
      refine (ht.eventually h).mono fun w hw => ?_
      rintro ⟨x, hx, rfl⟩
      exact ⟨x, by simpa using hw (by simpa using hx), rfl⟩

@[simp] theorem mapCLE_le_iff (A : Cn n ≃L[ℂ] Cn n) {V₁ V₂ : SetGerm0 n} :
    V₁.mapCLE A ≤ V₂.mapCLE A ↔ V₁ ≤ V₂ :=
  ⟨fun h => by simpa using mapCLE_mono A.symm h, mapCLE_mono A⟩

@[simp] theorem mapCLE_bot (A : Cn n ≃L[ℂ] Cn n) :
    (⊥ : SetGerm0 n).mapCLE A = ⊥ := by
  change ofSet (A '' ∅) = ofSet ∅
  simp

@[simp] theorem mapCLE_top (A : Cn n ≃L[ℂ] Cn n) :
    (⊤ : SetGerm0 n).mapCLE A = ⊤ := by
  change ofSet (A '' Set.univ) = ofSet Set.univ
  have huniv : (A '' Set.univ : Set (Cn n)) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨A.symm w, trivial, A.apply_symm_apply w⟩
  rw [huniv]

@[simp] theorem mapCLE_sup (A : Cn n ≃L[ℂ] Cn n) (V₁ V₂ : SetGerm0 n) :
    (V₁ ⊔ V₂).mapCLE A = V₁.mapCLE A ⊔ V₂.mapCLE A := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change ofSet (A '' (X₁ ∪ X₂)) = ofSet (A '' X₁ ∪ A '' X₂)
      rw [Set.image_union]

@[simp] theorem mapCLE_inf (A : Cn n ≃L[ℂ] Cn n) (V₁ V₂ : SetGerm0 n) :
    (V₁ ⊓ V₂).mapCLE A = V₁.mapCLE A ⊓ V₂.mapCLE A := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change ofSet (A '' (X₁ ∩ X₂)) = ofSet (A '' X₁ ∩ A '' X₂)
      rw [Set.image_inter A.injective]

theorem isAnalyticGerm_mapCLE (A : Cn n ≃L[ℂ] Cn n) {V : SetGerm0 n}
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
  · change ofSet X' = ofSet (A '' X)
    rw [hX'_eq]

@[simp] theorem isAnalyticGerm_mapCLE_iff (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).IsAnalyticGerm ↔ V.IsAnalyticGerm :=
  ⟨fun h => by simpa using isAnalyticGerm_mapCLE A.symm h, isAnalyticGerm_mapCLE A⟩

theorem hasDimNear_mapCLE (A : Cn n ≃L[ℂ] Cn n) {d : ℕ} {V : SetGerm0 n}
    (hV : V.HasDimNear d) : (V.mapCLE A).HasDimNear d := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change (ofSet (A '' X) : SetGerm0 n).HasDimNear d
    rw [hasDimNear_ofSet]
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

@[simp] theorem hasDimNear_mapCLE_iff (A : Cn n ≃L[ℂ] Cn n) (d : ℕ) (V : SetGerm0 n) :
    (V.mapCLE A).HasDimNear d ↔ V.HasDimNear d :=
  ⟨fun h => by simpa using hasDimNear_mapCLE A.symm h, hasDimNear_mapCLE A⟩

@[simp] theorem dimWithBot_mapCLE (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).dimWithBot = V.dimWithBot := by
  simp [dimWithBot]

@[simp] theorem isIrreducibleAnalyticGerm_mapCLE_iff (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (V.mapCLE A).IsIrreducibleAnalyticGerm ↔ V.IsIrreducibleAnalyticGerm := by
  constructor
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨(isAnalyticGerm_mapCLE_iff A V).mp hana, fun h0 => hne (by simp [h0]), ?_⟩
    intro V₁ V₂ hV₁ hV₂ hunion
    have hunion' : V.mapCLE A = V₁.mapCLE A ⊔ V₂.mapCLE A := by
      rw [← mapCLE_sup, hunion]
    rcases hirr (V₁.mapCLE A) (V₂.mapCLE A) (isAnalyticGerm_mapCLE A hV₁)
      (isAnalyticGerm_mapCLE A hV₂) hunion' with h1 | h2
    · exact Or.inl (mapCLE_injective A h1)
    · exact Or.inr (mapCLE_injective A h2)
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨isAnalyticGerm_mapCLE A hana, ?_, ?_⟩
    · intro h0
      apply hne
      apply mapCLE_injective A
      simpa using h0
    · intro W₁ W₂ hW₁ hW₂ hunion
      have hunion' : V = W₁.mapCLE A.symm ⊔ W₂.mapCLE A.symm := by
        calc V = (V.mapCLE A).mapCLE A.symm := (mapCLE_symm_mapCLE A V).symm
          _ = (W₁ ⊔ W₂).mapCLE A.symm := by rw [hunion]
          _ = W₁.mapCLE A.symm ⊔ W₂.mapCLE A.symm := mapCLE_sup A.symm W₁ W₂
      rcases hirr (W₁.mapCLE A.symm) (W₂.mapCLE A.symm) (isAnalyticGerm_mapCLE A.symm hW₁)
        (isAnalyticGerm_mapCLE A.symm hW₂) hunion' with h1 | h2
      · left
        calc V.mapCLE A = (W₁.mapCLE A.symm).mapCLE A := by rw [h1]
          _ = W₁ := mapCLE_mapCLE_symm A W₁
      · right
        calc V.mapCLE A = (W₂.mapCLE A.symm).mapCLE A := by rw [h2]
          _ = W₂ := mapCLE_mapCLE_symm A W₂

@[simp] theorem isIrredCompOf_mapCLE_iff (A : Cn n ≃L[ℂ] Cn n) (W V : SetGerm0 n) :
    (W.mapCLE A).IsIrredCompOf (V.mapCLE A) ↔ W.IsIrredCompOf V := by
  constructor
  · rintro ⟨hirr, hle, hmax⟩
    refine ⟨(isIrreducibleAnalyticGerm_mapCLE_iff A W).mp hirr,
      (mapCLE_le_iff A).mp hle, fun W' hW' hWW' hW'V => ?_⟩
    apply mapCLE_injective A
    exact hmax (W'.mapCLE A) ((isIrreducibleAnalyticGerm_mapCLE_iff A W').mpr hW')
      (mapCLE_mono A hWW') (mapCLE_mono A hW'V)
  · rintro ⟨hirr, hle, hmax⟩
    refine ⟨(isIrreducibleAnalyticGerm_mapCLE_iff A W).mpr hirr,
      mapCLE_mono A hle, fun W' hW' hWW' hW'V => ?_⟩
    have heq := hmax (W'.mapCLE A.symm)
      ((isIrreducibleAnalyticGerm_mapCLE_iff A.symm W').mpr hW')
      (by simpa using mapCLE_mono A.symm hWW')
      (by simpa using mapCLE_mono A.symm hW'V)
    calc W.mapCLE A = (W'.mapCLE A.symm).mapCLE A := by rw [heq]
      _ = W' := mapCLE_mapCLE_symm A W'

theorem mem_irredComponents_mapCLE_iff (A : Cn n ≃L[ℂ] Cn n) (W V : SetGerm0 n) :
    W ∈ (V.mapCLE A).irredComponents ↔ W.mapCLE A.symm ∈ V.irredComponents := by
  change W.IsIrredCompOf (V.mapCLE A) ↔ (W.mapCLE A.symm).IsIrredCompOf V
  rw [← isIrredCompOf_mapCLE_iff A (W.mapCLE A.symm) V, mapCLE_mapCLE_symm]

/-- `(ℂⁿ, 0)` (`⊤`) is a pure `n`-dimensional variety germ at `0 ∈ ℂⁿ`. -/
theorem isPureVarietyGerm_top (n : ℕ) : (⊤ : SetGerm0 n).IsPureVarietyGerm n := by
  have hirr : (⊤ : SetGerm0 n).IsIrreducibleAnalyticGerm := by
    have hsub := isIrreducibleAnalyticGerm_submodule (⊤ : Submodule ℂ (Cn n))
    have htop : (ofSet ((⊤ : Submodule ℂ (Cn n)) : Set (Cn n)) : SetGerm0 n) = ⊤ := by
      change ofSet Set.univ = ⊤
      rfl
    rwa [htop] at hsub
  have hvar : (⊤ : SetGerm0 n).IsVarietyGerm n :=
    (isVarietyGerm_self_iff_eq_top ⊤).mpr rfl
  refine ⟨hvar, fun W hW => ?_⟩
  rw [irredComponents_of_irreducible hirr, Set.mem_singleton_iff] at hW
  rw [hW, hvar.2]

end MapCLE

end SetGerm

/-- Admissibility of a slicing plane is invariant under continuous `ℂ`-linear equivalences. -/
theorem admissiblePlane_mapCLE_iff {n q : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n)
    (S : Gr (n + 1 - q) n) :
    admissiblePlane (V.mapCLE A) (S.mapCLE A) ↔ admissiblePlane V S := by
  have hinf : V.mapCLE A ⊓ SetGerm.ofSet (S.mapCLE A : Set (Cn n)) =
      (V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE A := by
    rw [SetGerm.mapCLE_inf, Gr.coe_mapCLE]
    rfl
  dsimp only [admissiblePlane]
  rw [hinf, SetGerm.isAnalyticGerm_mapCLE_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨C, hC⟩, hdim⟩
    have hC' : C.mapCLE A.symm ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents :=
      (SetGerm.mem_irredComponents_mapCLE_iff A C _).mp hC
    refine ⟨⟨C.mapCLE A.symm, hC'⟩, fun W hW => ?_⟩
    have hWA : W.mapCLE A ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE A).irredComponents := by
      rw [SetGerm.mem_irredComponents_mapCLE_iff, SetGerm.mapCLE_symm_mapCLE]
      exact hW
    simpa using hdim (W.mapCLE A) hWA
  · rintro ⟨⟨C, hC⟩, hdim⟩
    have hCA : C.mapCLE A ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE A).irredComponents := by
      rw [SetGerm.mem_irredComponents_mapCLE_iff, SetGerm.mapCLE_symm_mapCLE]
      exact hC
    refine ⟨⟨C.mapCLE A, hCA⟩, fun W hW => ?_⟩
    have hW' := (SetGerm.mem_irredComponents_mapCLE_iff A W _).mp hW
    have hd := hdim (W.mapCLE A.symm) hW'
    simpa using hd

/-! ### Holomorphic zero-locus germs -/

/-- For every holomorphic germ `g ∈ O_n`, `g.zeroGerm` is an analytic germ at `0 ∈ ℂⁿ`. -/
theorem HoloGerm.isAnalyticGerm_zeroGerm {n : ℕ} (g : HoloGerm n) :
    g.zeroGerm.IsAnalyticGerm := by
  refine ⟨g.repDom, {z ∈ g.repDom | g.repFn z = 0}, g.zero_mem_repDom,
    ⟨g.isOpen_repDom, fun z hz => hz.1, fun p hp => ?_⟩, ?_⟩
  · refine ⟨g.repDom, g.isOpen_repDom, hp, Set.Subset.rfl, 1, fun _ => g.repFn,
      fun _ => g.differentiableOn_repFn, ?_⟩
    ext z
    change (z ∈ g.repDom ∧ g.repFn z = 0) ∧ z ∈ g.repDom ↔
      z ∈ g.repDom ∧ ∀ _ : Fin 1, g.repFn z = 0
    constructor
    · rintro ⟨⟨hzD, hz0⟩, _⟩
      exact ⟨hzD, fun _ => hz0⟩
    · rintro ⟨hzD, hz0⟩
      exact ⟨⟨hzD, hz0 0⟩, hzD⟩
  · rw [HoloGerm.zeroGerm, SetGerm.ofSet_eq_iff_nhd]
    refine ⟨g.repDom, g.isOpen_repDom, g.zero_mem_repDom, ?_⟩
    ext z
    change (z ∈ g.repDom ∧ g.repFn z = 0) ∧ z ∈ g.repDom ↔ g.repFn z = 0 ∧ z ∈ g.repDom
    tauto

theorem HoloGerm.eval0_eq_repFn_zero {n : ℕ} (g : HoloGerm n) :
    g.eval0 = g.repFn 0 := by
  change g.1.value = g.repFn 0
  rw [← g.coe_repFn]
  rfl

@[simp] theorem HoloGerm.memBase_zeroGerm_iff {n : ℕ} (g : HoloGerm n) :
    g.zeroGerm.MemBase ↔ g ∈ maxIdeal n := by
  change (0 : Cn n) ∈ {z : Cn n | g.repFn z = 0} ↔ g.eval0 = 0
  rw [g.eval0_eq_repFn_zero]
  rfl

/-! ### Proposition 3.1 chart data and chartwise minimum branch orders -/

/-- Bundled local slice chart of Proposition 3.1 (`c87:prop:3.1`, clauses (i)–(iv)) for an
`m`-dimensional analytic germ `V` at `0 ∈ ℂⁿ` in admissible coordinates: an open ball
`B(a₀, σ) ⊆ ℂ^{N_m}`, ambient radius `ρ > 0`, branch count `P ≥ 1`, multiplicities
`e_1, …, e_P ≥ 1`, disc radii `ϱ_1, …, ϱ_P > 0`, and holomorphic branch maps `γ_j` and
factored maps `Γ_j` on `Δ_{ϱ_j} × B(a₀, σ)`. -/
structure Prop31Chart (n m : ℕ) (V : SetGerm0 n) where
  /-- `1 ≤ m`. -/
  hm_pos : 1 ≤ m
  /-- `m ≤ n`. -/
  hm_le : m ≤ n
  /-- Chart center `a⁰ ∈ ℂ^{N_m}`. -/
  a₀ : Cn (Nq n m)
  /-- Chart radius `σ > 0`. -/
  σ : ℝ
  /-- `0 < σ`. -/
  hσ : 0 < σ
  /-- Ambient ball radius `ρ > 0`. -/
  ρ : ℝ
  /-- `0 < ρ`. -/
  hρ : 0 < ρ
  /-- Representative subset of `V` on which the slice inclusions hold. -/
  repV : Set (Cn n)
  /-- `repV` represents the germ `V` at `0`. -/
  germ_repV : SetGerm.ofSet repV = V
  /-- Number of branches `P ≥ 1`. -/
  P : ℕ
  /-- `1 ≤ P`. -/
  hP : 1 ≤ P
  /-- Branch multiplicities `e_j ≥ 1`. -/
  e : Fin P → ℕ
  /-- `1 ≤ e_j` for each branch `j`. -/
  he : ∀ j : Fin P, 1 ≤ e j
  /-- Parameter disc radii `ϱ_j > 0`. -/
  ϱ : Fin P → ℝ
  /-- `0 < ϱ_j` for each branch `j`. -/
  hϱ : ∀ j : Fin P, 0 < ϱ j
  /-- Holomorphic branch parametrizations `γ_j : Δ_{ϱ_j} × B(a₀, σ) → ℂⁿ`. -/
  γ : Fin P → ℂ × Cn (Nq n m) → Cn n
  /-- Factored holomorphic maps `Γ_j : Δ_{ϱ_j} × B(a₀, σ) → ℂⁿ` with `γ_j(ζ, a) = ζ^{e_j} Γ_j(ζ, a)`. -/
  Γ : Fin P → ℂ × Cn (Nq n m) → Cn n
  /-- Joint holomorphy of `γ_j` on `Δ_{ϱ_j} × B(a₀, σ)`. -/
  holo_γ : ∀ j : Fin P, DifferentiableOn ℂ (γ j) (disc (ϱ j) ×ˢ Metric.ball a₀ σ)
  /-- Joint holomorphy of `Γ_j` on `Δ_{ϱ_j} × B(a₀, σ)`. -/
  holo_Γ : ∀ j : Fin P, DifferentiableOn ℂ (Γ j) (disc (ϱ j) ×ˢ Metric.ball a₀ σ)
  /-- Clause (i): `γ_j(0, a) = 0`. -/
  γ_zero : ∀ a ∈ Metric.ball a₀ σ, ∀ j : Fin P, γ j (0, a) = 0
  /-- Clause (i): `γ_j(ζ, a) ∈ V` (in `repV`). -/
  γ_mem_V : ∀ a ∈ Metric.ball a₀ σ, ∀ j : Fin P, ∀ ζ ∈ disc (ϱ j), γ j (ζ, a) ∈ repV
  /-- Clause (i): `γ_j(ζ, a) ∈ S_a`. -/
  γ_mem_plane : ∀ a ∈ Metric.ball a₀ σ, ∀ j : Fin P, ∀ ζ ∈ disc (ϱ j),
    γ j (ζ, a) ∈ planeChart hm_pos a
  /-- Clause (i): `γ_j(·, a)` is injective on `Δ_{ϱ_j}`. -/
  γ_injOn : ∀ a ∈ Metric.ball a₀ σ, ∀ j : Fin P,
    Set.InjOn (fun ζ : ℂ => γ j (ζ, a)) (disc (ϱ j))
  /-- Clause (ii): `γ_{j, m}(ζ, a) = ζ^{e_j}` (0-based index `m - 1`). -/
  γ_coord_m : ∀ a ∈ Metric.ball a₀ σ, ∀ j : Fin P, ∀ ζ ∈ disc (ϱ j),
    γ j (ζ, a) ⟨m - 1, by omega⟩ = ζ ^ (e j)
  /-- Clause (ii): `γ_j(ζ, a) = ζ^{e_j} Γ_j(ζ, a)`. -/
  γ_factor : ∀ a ∈ Metric.ball a₀ σ, ∀ j : Fin P, ∀ ζ ∈ disc (ϱ j),
    γ j (ζ, a) = (ζ ^ (e j)) • Γ j (ζ, a)
  /-- Clause (iii): `(V ∩ S_a) ∩ B(0, ρ) ⊆ {0} ∪ ⋃_j γ_j(Δ*_{ϱ_j}, a)`. -/
  slice_cover : ∀ a ∈ Metric.ball a₀ σ,
    (repV ∩ (planeChart hm_pos a : Set (Cn n))) ∩ Metric.ball (0 : Cn n) ρ ⊆
      {(0 : Cn n)} ∪ ⋃ j : Fin P, (fun ζ : ℂ => γ j (ζ, a)) '' puncturedDisc (ϱ j)
  /-- Clause (iii): the punctured-disc images `γ_j(Δ*_{ϱ_j}, a)` are pairwise disjoint. -/
  branches_disjoint : ∀ a ∈ Metric.ball a₀ σ,
    Pairwise fun j₁ j₂ : Fin P =>
      Disjoint ((fun ζ : ℂ => γ j₁ (ζ, a)) '' puncturedDisc (ϱ j₁))
        ((fun ζ : ℂ => γ j₂ (ζ, a)) '' puncturedDisc (ϱ j₂))
  /-- Clause (iv): `S_a` is admissible for `V` (every irreducible component of `(V ∩ S_a, 0)` has
  dimension `1`). -/
  admissible_slice : ∀ a ∈ Metric.ball a₀ σ, admissiblePlane V (planeChart hm_pos a)
  /-- Clause (iv): the irreducible components of `(V ∩ S_a, 0)` are the germs at `0` of
  `γ_j(Δ_{ϱ_j}, a)`. -/
  irredComponents_eq : ∀ a ∈ Metric.ball a₀ σ,
    (V ⊓ SetGerm.ofSet (planeChart hm_pos a : Set (Cn n))).irredComponents =
      Set.range fun j : Fin P => SetGerm.ofSet ((fun ζ : ℂ => γ j (ζ, a)) '' disc (ϱ j))
  /-- Clause (iv): the branch germs at `0` of `γ_j(Δ_{ϱ_j}, a)` are pairwise distinct. -/
  branchGerms_injective : ∀ a ∈ Metric.ball a₀ σ,
    Function.Injective fun j : Fin P =>
      (SetGerm.ofSet ((fun ζ : ℂ => γ j (ζ, a)) '' disc (ϱ j)) : SetGerm0 n)

namespace Prop31Chart

variable {n m : ℕ} {V : SetGerm0 n} (C : Prop31Chart n m V)

/-- Germ at `0 ∈ ℂⁿ` of the `j`-th branch `γ_j(Δ_{ϱ_j}, a)` at parameter `a`. -/
def branchGerm (j : Fin C.P) (a : Cn (Nq n m)) : SetGerm0 n :=
  SetGerm.ofSet ((fun ζ : ℂ => C.γ j (ζ, a)) '' disc (C.ϱ j))

theorem holo_γ_slice {a : Cn (Nq n m)} (ha : a ∈ Metric.ball C.a₀ C.σ) (j : Fin C.P) :
    DifferentiableOn ℂ (fun ζ : ℂ => C.γ j (ζ, a)) (disc (C.ϱ j)) :=
  (C.holo_γ j).comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
    fun _ hζ => ⟨hζ, ha⟩

theorem holo_Γ_slice {a : Cn (Nq n m)} (ha : a ∈ Metric.ball C.a₀ C.σ) (j : Fin C.P) :
    DifferentiableOn ℂ (fun ζ : ℂ => C.Γ j (ζ, a)) (disc (C.ϱ j)) :=
  (C.holo_Γ j).comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
    fun _ hζ => ⟨hζ, ha⟩

/-- Each `ζ ↦ C.γ j (ζ, a)` is a valid branch parametrization of `C.branchGerm j a`. -/
theorem isBranchParam_γ {a : Cn (Nq n m)} (ha : a ∈ Metric.ball C.a₀ C.σ) (j : Fin C.P) :
    IsBranchParam (C.branchGerm j a) (fun ζ : ℂ => C.γ j (ζ, a)) := by
  refine ⟨C.ϱ j, C.hϱ j, C.holo_γ_slice ha j, C.γ_zero a ha j, ?_, le_rfl⟩
  intro h0
  obtain ⟨r, hr_pos, hr0⟩ := Metric.mem_nhds_iff.mp h0
  let δ : ℝ := min r (C.ϱ j)
  have hδ : 0 < δ := lt_min hr_pos (C.hϱ j)
  let ζ₀ : ℂ := ((δ / 2 : ℝ) : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = δ / 2 := by
    simp only [ζ₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
  have hζ₀_r : ζ₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, hζ₀_norm]
    linarith [min_le_left r (C.ϱ j)]
  have hζ₀_disc : ζ₀ ∈ disc (C.ϱ j) := by
    rw [disc, Metric.mem_ball, dist_zero_right, hζ₀_norm]
    linarith [min_le_right r (C.ϱ j)]
  have hζ₀_ne : ζ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hδ))
  have hpow_ne : ζ₀ ^ (C.e j) ≠ 0 := pow_ne_zero (C.e j) hζ₀_ne
  have hcoord0 : C.γ j (ζ₀, a) ⟨m - 1, by have := C.hm_pos; have := C.hm_le; omega⟩ = 0 := by
    have hv : C.γ j (ζ₀, a) = 0 := hr0 hζ₀_r
    simp [hv]
  rw [C.γ_coord_m a ha j ζ₀ hζ₀_disc] at hcoord0
  exact hpow_ne hcoord0

/-- Proposition 3.1 (ii) consequence: `ord (γ_j(·, a)) = e_j` for every `a ∈ B(a₀, σ)`. -/
theorem ord_γ_eq {a : Cn (Nq n m)} (ha : a ∈ Metric.ball C.a₀ C.σ) (j : Fin C.P) :
    ord (fun ζ : ℂ => C.γ j (ζ, a)) = (C.e j : ℕ∞) := by
  have hm_lt : m - 1 < n := by have := C.hm_pos; have := C.hm_le; omega
  let idx : Fin n := ⟨m - 1, hm_lt⟩
  have hdisc_nhd : disc (C.ϱ j) ∈ 𝓝 (0 : ℂ) :=
    (isOpen_disc (C.ϱ j)).mem_nhds (zero_mem_disc.mpr (C.hϱ j))
  rw [ord_cn_eq]
  apply le_antisymm
  · refine le_trans (iInf_le (fun i : Fin n => ordScalar (fun ζ : ℂ => C.γ j (ζ, a) i)) idx) ?_
    have hev : (fun ζ : ℂ => C.γ j (ζ, a) idx) =ᶠ[𝓝 (0 : ℂ)] fun ζ : ℂ => ζ ^ (C.e j) :=
      Filter.eventually_of_mem hdisc_nhd fun ζ hζ => C.γ_coord_m a ha j ζ hζ
    rw [ordScalar_congr_of_eventuallyEq hev]
    exact le_of_eq (ord_pow (C.e j))
  · refine le_iInf fun i => ?_
    let g : ℂ → ℂ := fun ζ => C.Γ j (ζ, a) i
    have hg_diff : DifferentiableOn ℂ g (disc (C.ϱ j)) :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn (C.holo_Γ_slice ha j)
    have hfac_ev : (fun ζ : ℂ => C.γ j (ζ, a) i) =ᶠ[𝓝 (0 : ℂ)] fun ζ : ℂ => ζ ^ (C.e j) * g ζ := by
      refine Filter.eventually_of_mem hdisc_nhd fun ζ hζ => ?_
      have hf := congrArg (fun v : Cn n => v i) (C.γ_factor a ha j ζ hζ)
      simpa [g] using hf
    rw [ordScalar_congr_of_eventuallyEq hfac_ev]
    by_cases hg0_ev : ∀ᶠ ζ in 𝓝 (0 : ℂ), g ζ = 0
    · have hzero : (fun ζ : ℂ => ζ ^ (C.e j) * g ζ) =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) :=
        hg0_ev.mono fun ζ hζ => by simp [hζ]
      rw [ordScalar_congr_of_eventuallyEq hzero, ordScalar_zero]
      exact le_top
    · have hana : AnalyticAt ℂ g 0 :=
        (hg_diff.analyticOnNhd (isOpen_disc (C.ϱ j))) 0 (zero_mem_disc.mpr (C.hϱ j))
      obtain ⟨r, h, hh_an, hh_ne, hgh⟩ :=
        (hana.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hg0_ev
      obtain ⟨V_h, hV_nhds, hh_an_V⟩ :=
        Filter.eventually_iff_exists_mem.mp hh_an.eventually_analyticAt
      obtain ⟨U_h, hUV, hUo, h0U⟩ := mem_nhds_iff.mp hV_nhds
      have hh_diff : DifferentiableOn ℂ h U_h := fun z hz =>
        (hh_an_V z (hUV hz)).differentiableAt.differentiableWithinAt
      have hprod_ev : (fun ζ : ℂ => ζ ^ (C.e j) * g ζ) =ᶠ[𝓝 (0 : ℂ)]
          fun ζ : ℂ => ζ ^ (C.e j + r) * h ζ := by
        refine hgh.mono fun ζ hζ => ?_
        have hζ' : g ζ = ζ ^ r * h ζ := by simpa [sub_zero, smul_eq_mul] using hζ
        dsimp only
        rw [hζ', pow_add]
        ring
      rw [ordScalar_congr_of_eventuallyEq hprod_ev]
      change (C.e j : ℕ∞) ≤ ord (fun ζ : ℂ => ζ ^ (C.e j + r) * h ζ)
      rw [ord_pow_mul_of_ne_zero hUo h0U hh_diff hh_ne (C.e j + r)]
      exact_mod_cast Nat.le_add_right (C.e j) r

end Prop31Chart

/-- Chartwise minimum branch vanishing order `m_j(f) ∈ ℕ∞` of `f` along the `j`-th branch family
on `B(a₀, σ)` (`c87:aux:W6-chart-min`): the least `u + w` such that
`a ↦ ∂_ζ^u ∂_{ζ̄}^w (f ∘ γ_j(·, a))(0)` is not identically zero on `B(a₀, σ)` (`⊤` if none). -/
noncomputable def chartBranchMin {n m : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n m V) (f : Cn n → ℂ) (j : Fin C.P) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ u w : ℕ,
    (∃ a ∈ Metric.ball C.a₀ C.σ,
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w]
        (fun ζ : ℂ => f (C.γ j (ζ, a)))) (0 : ℂ) ≠ 0) ∧
    k = ((u + w : ℕ) : ℕ∞)}

/-- Equivalence of `chartBranchMin C f j` with `⨅ a ∈ B(a₀, σ), ord (f ∘ γ_j(·, a))`. -/
theorem chartBranchMin_eq_iInf_ord {n m : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n m V) (f : Cn n → ℂ) (j : Fin C.P) :
    chartBranchMin C f j =
      ⨅ a ∈ Metric.ball C.a₀ C.σ, ord (fun ζ : ℂ => f (C.γ j (ζ, a))) := by
  unfold chartBranchMin
  apply le_antisymm
  · refine le_iInf₂ fun a ha => ?_
    rw [ord_complex_eq, ordScalar]
    refine le_sInf ?_
    rintro _ ⟨u, w, hne, rfl⟩
    exact sInf_le ⟨u, w, ⟨a, ha, hne⟩, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨u, w, ⟨a, ha, hne⟩, rfl⟩
    refine le_trans (iInf₂_le a ha) ?_
    rw [ord_complex_eq, ordScalar]
    exact sInf_le ⟨u, w, hne, rfl⟩

/-- `m_j(f) ≤ ord (f ∘ γ_j(·, a))` for every `a ∈ B(a₀, σ)` (`c87:aux:W6-chart-min` (a)). -/
theorem chartBranchMin_le_ord {n m : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n m V) (f : Cn n → ℂ) (j : Fin C.P)
    {a : Cn (Nq n m)} (ha : a ∈ Metric.ball C.a₀ C.σ) :
    chartBranchMin C f j ≤ ord (fun ζ : ℂ => f (C.γ j (ζ, a))) := by
  rw [chartBranchMin_eq_iInf_ord]
  exact iInf₂_le a ha

/-- `chartBranchMin C f j` depends only on the germ of `f` at `0 ∈ ℂⁿ`. -/
theorem chartBranchMin_congr_of_eventuallyEq {n m : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n m V) {f₁ f₂ : Cn n → ℂ} (hf : f₁ =ᶠ[𝓝 (0 : Cn n)] f₂)
    (j : Fin C.P) :
    chartBranchMin C f₁ j = chartBranchMin C f₂ j := by
  rw [chartBranchMin_eq_iInf_ord, chartBranchMin_eq_iInf_ord]
  refine iInf_congr fun a => iInf_congr fun ha => ?_
  have hcont : ContinuousAt (fun ζ : ℂ => C.γ j (ζ, a)) 0 :=
    (C.holo_γ_slice ha j).continuousOn.continuousAt
      ((isOpen_disc (C.ϱ j)).mem_nhds (zero_mem_disc.mpr (C.hϱ j)))
  have ht : Filter.Tendsto (fun ζ : ℂ => C.γ j (ζ, a)) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) :=
    (C.γ_zero a ha j) ▸ hcont.tendsto
  exact ord_congr_complex (ht.eventually hf)

/-! ### Recursive variety sequence and good plane sets for Theorem 3.7 -/

/-- Codimension-`k` cut-out germ `V^{n-k} = {f_1 = ⋯ = f_k = 0}` starting at `V^n = (ℂⁿ, 0)` (`⊤`). -/
noncomputable def thm37CodimVariety {n : ℕ} (f : ℕ → HoloGerm n) : ℕ → SetGerm0 n
  | 0 => ⊤
  | k + 1 => thm37CodimVariety f k ⊓ (f (k + 1)).zeroGerm

@[simp] theorem thm37CodimVariety_zero {n : ℕ} (f : ℕ → HoloGerm n) :
    thm37CodimVariety f 0 = ⊤ := rfl

@[simp] theorem thm37CodimVariety_succ {n : ℕ} (f : ℕ → HoloGerm n) (k : ℕ) :
    thm37CodimVariety f (k + 1) = thm37CodimVariety f k ⊓ (f (k + 1)).zeroGerm := rfl

/-- `thm37CodimVariety f k` equals the common zero-locus germ `{f_1 = ⋯ = f_k = 0}` at `0 ∈ ℂⁿ`. -/
theorem thm37CodimVariety_eq_ofSet_commonZero {n : ℕ} (f : ℕ → HoloGerm n) :
    ∀ k : ℕ, thm37CodimVariety f k =
      SetGerm.ofSet {z : Cn n | ∀ j : ℕ, 1 ≤ j → j ≤ k → (f j).repFn z = 0}
  | 0 => by
    have huniv : {z : Cn n | ∀ j : ℕ, 1 ≤ j → j ≤ 0 → (f j).repFn z = 0} = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      intro j hj1 hj0
      omega
    rw [thm37CodimVariety_zero, huniv, SetGerm.ofSet_univ]
  | k + 1 => by
    rw [thm37CodimVariety_succ, thm37CodimVariety_eq_ofSet_commonZero f k, HoloGerm.zeroGerm,
      ← SetGerm.ofSet_inter]
    congr 1
    ext z
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hk, hk1⟩ j hj1 hjk
      rcases Nat.of_le_succ hjk with hle | rfl
      · exact hk j hj1 hle
      · exact hk1
    · intro hall
      exact ⟨fun j hj1 hjk => hall j hj1 (Nat.le_succ_of_le hjk),
        hall (k + 1) (Nat.succ_pos k) le_rfl⟩

theorem isAnalyticGerm_thm37CodimVariety {n : ℕ} (f : ℕ → HoloGerm n) :
    ∀ k : ℕ, (thm37CodimVariety f k).IsAnalyticGerm
  | 0 => SetGerm.isAnalyticGerm_top
  | k + 1 => (isAnalyticGerm_thm37CodimVariety f k).inf (f (k + 1)).isAnalyticGerm_zeroGerm

theorem memBase_thm37CodimVariety {n : ℕ} {f : ℕ → HoloGerm n} :
    ∀ {k : ℕ}, (∀ j : ℕ, 1 ≤ j → j ≤ k → f j ∈ maxIdeal n) →
      (thm37CodimVariety f k).MemBase
  | 0, _ => trivial
  | k + 1, hf => by
    rw [thm37CodimVariety_eq_ofSet_commonZero] at *
    rw [SetGerm.memBase_ofSet]
    intro j hj1 hjk
    have hmem : f j ∈ maxIdeal n := hf j hj1 hjk
    rw [mem_maxIdeal_iff, (f j).eval0_eq_repFn_zero] at hmem
    exact hmem

/-- Good plane set `E_k ⊆ Gr(k, n)` of convention `c87:conv:W6-thm37` (`∅` outside `1 ≤ k ≤ d` or
`1 ≤ q ≤ n`): planes `S ∈ Gr(k, n)` such that (i) `S` is admissible for `V^{n-k+1}` and `S = S_a`
in admissible coordinates `A` for `V^{n-k+1}` with `a` in a chart of `c87:prop:3.1` at which
`ord(f_k ∘ γ_j(·, a)) = m_j(f_k)` for all branches `j`; and (ii) if `k < d`,
`S ∩ C_0 V^{n-k} = {0}`. -/
def thm37GoodPlanes {n : ℕ} (q : ℕ) (f : ℕ → HoloGerm n) (k : ℕ) : Set (Gr k n) :=
  if h : 1 ≤ k ∧ k ≤ n + 1 - q ∧ 1 ≤ q ∧ q ≤ n then
    let m : ℕ := n + 1 - k
    let hm_pos : 1 ≤ m := by omega
    let hkm : k = n + 1 - m := by omega
    let V_prev : SetGerm0 n := thm37CodimVariety f (k - 1)
    let V_curr : SetGerm0 n := thm37CodimVariety f k
    {S : Gr k n |
      admissiblePlane (q := m) V_prev (S.cast hkm) ∧
      (∃ (A : Cn n ≃L[ℂ] Cn n) (C : Prop31Chart n m (V_prev.mapCLE A)) (a : Cn (Nq n m)),
        admissibleCoordMap m V_prev A ∧
        a ∈ Metric.ball C.a₀ C.σ ∧
        S.mapCLE A = (planeChart hm_pos a).cast hkm.symm ∧
        ∀ j : Fin C.P,
          ord (fun ζ : ℂ => (f k).repFn (A.symm (C.γ j (ζ, a)))) =
            chartBranchMin C ((f k).repFn ∘ A.symm) j) ∧
      (k < n + 1 - q → (S : Set (Cn n)) ∩ tangentCone V_curr = {(0 : Cn n)})}
  else
    ∅

/-! ### Total selector for ideal-type attainment -/

/-- Total classical selector returning an element `f_* ∈ I` attaining
`τ(f_*, V) = τ(I, V)` at dimension `m` when one exists (`0 ∈ I` otherwise). -/
noncomputable def chooseAttainingElem {n : ℕ} (I : Ideal (HoloGerm n)) (m : ℕ)
    (V : SetGerm0 n) : HoloGerm n :=
  open Classical in
  if h : ∃ f ∈ I, holoVarietyContact m f V = idealVarietyContact m I V then
    Classical.choose h
  else
    0

theorem chooseAttainingElem_mem {n : ℕ} (I : Ideal (HoloGerm n)) (m : ℕ) (V : SetGerm0 n) :
    chooseAttainingElem I m V ∈ I := by
  classical
  by_cases h : ∃ f ∈ I, holoVarietyContact m f V = idealVarietyContact m I V
  · simp only [chooseAttainingElem, h, ↓reduceDIte]
    exact (Classical.choose_spec h).1
  · simp [chooseAttainingElem, h, I.zero_mem]

theorem chooseAttainingElem_spec {n : ℕ} {I : Ideal (HoloGerm n)} {m : ℕ} {V : SetGerm0 n}
    (h : ∃ f ∈ I, holoVarietyContact m f V = idealVarietyContact m I V) :
    holoVarietyContact m (chooseAttainingElem I m V) V = idealVarietyContact m I V := by
  classical
  simp only [chooseAttainingElem, h, ↓reduceDIte]
  exact (Classical.choose_spec h).2

/-- Canonical recursive sequence of varieties built from `chooseAttainingElem`. -/
noncomputable def thm37RecVariety {n : ℕ} (I : Ideal (HoloGerm n)) : ℕ → SetGerm0 n
  | 0 => ⊤
  | j + 1 =>
    let Vj := thm37RecVariety I j
    Vj ⊓ (chooseAttainingElem I (n - j) Vj).zeroGerm

/-- Canonical recursive sequence of elements `f_k ∈ I` (`1 ≤ k`) built from `chooseAttainingElem`. -/
noncomputable def thm37RecFn {n : ℕ} (I : Ideal (HoloGerm n)) : ℕ → HoloGerm n
  | 0 => 0
  | j + 1 => chooseAttainingElem I (n - j) (thm37RecVariety I j)

theorem thm37CodimVariety_thm37RecFn {n : ℕ} (I : Ideal (HoloGerm n)) :
    ∀ j : ℕ, thm37CodimVariety (thm37RecFn I) j = thm37RecVariety I j
  | 0 => rfl
  | j + 1 => by
    rw [thm37CodimVariety_succ, thm37CodimVariety_thm37RecFn I j]
    rfl

/-! ### Primary convention node `Catlin.C87.W6.thm37Setting` -/

/-- [c87:conv:W6-thm37] Standing data for Theorem 3.7: an ideal `I ≤ maxIdeal n` with `1 ≤ q ≤ n`,
`d = n - q + 1`, and finite ideal types `D_i(I) < ∞` for `q ≤ i ≤ n`, together with recursively
chosen `f_k ∈ I` (`1 ≤ k ≤ d`) attaining `τ(f_k, V^{n-k+1}) = τ(I, V^{n-k+1})`, cut-out germs
`V^{n-k} = V^{n-k+1} ∩ {f_k = 0}` starting from `V^n = (ℂⁿ, 0)`, and good plane sets
`E_k ⊆ Gr(k, n)`. -/
structure thm37Setting (n q : ℕ) (I : Ideal (HoloGerm n)) where
  /-- `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- `q ≤ n`. -/
  hq_le : q ≤ n
  /-- `I ⊆ m` (`I ≤ maxIdeal n`). -/
  hI_le_max : I ≤ maxIdeal n
  /-- `D_i(I) < ∞` for `q ≤ i ≤ n`. -/
  hD_lt_top : ∀ i : ℕ, q ≤ i → i ≤ n → idealType I i < ⊤
  /-- Chosen elements `f_k ∈ I` (`1 ≤ k ≤ d`; values outside `1 ≤ k ≤ d` are unused). -/
  f : ℕ → HoloGerm n
  /-- Membership `f_k ∈ I` for `1 ≤ k ≤ d` (`d = n + 1 - q`). -/
  hf_mem : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 - q → f k ∈ I
  /-- Attainment `τ(f_k, V^{n-k+1}) = τ(I, V^{n-k+1})` whenever `V^{n-k+1}` is pure of dimension
  `n - k + 1` (`1 ≤ k ≤ d`, Lemma `c87:aux:W6-branch-ideal`(c)). -/
  hf_contact : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 - q →
    (thm37CodimVariety f (k - 1)).IsPureVarietyGerm (n + 1 - k) →
    holoVarietyContact (n + 1 - k) (f k) (thm37CodimVariety f (k - 1)) =
      idealVarietyContact (n + 1 - k) I (thm37CodimVariety f (k - 1))

namespace thm37Setting

section API

variable {n q : ℕ} {I : Ideal (HoloGerm n)} (st : thm37Setting n q I)

/-- Step count `d := n - q + 1` (`n + 1 - q`). -/
abbrev d (_ : thm37Setting n q I) : ℕ := n + 1 - q

/-- Codimension-indexed variety germ `Vc k = {f_1 = ⋯ = f_k = 0}` (`Vc 0 = (ℂⁿ, 0)`). -/
noncomputable def Vc (k : ℕ) : SetGerm0 n :=
  thm37CodimVariety st.f k

/-- Dimension-indexed variety germ `V m` (`V n = (ℂⁿ, 0)`, `V (n + 1 - k) = V^{n-k+1}`,
`V (n - k) = V^{n-k}`). -/
noncomputable def V (m : ℕ) : SetGerm0 n :=
  thm37CodimVariety st.f (n - m)

/-- Good `k`-plane set `E_k ⊆ Gr(k, n)` (`1 ≤ k ≤ d`). -/
def E (k : ℕ) : Set (Gr k n) :=
  thm37GoodPlanes q st.f k

theorem one_le_n (st : thm37Setting n q I) : 1 ≤ n :=
  le_trans st.hq_pos st.hq_le

theorem one_le_d (st : thm37Setting n q I) : 1 ≤ st.d := by
  have := st.hq_le
  dsimp [d]
  omega

theorem d_le_n (st : thm37Setting n q I) : st.d ≤ n := by
  have := st.hq_pos
  have := st.hq_le
  dsimp [d]
  omega

theorem d_eq_sub_add_one (st : thm37Setting n q I) : st.d = n - q + 1 := by
  have := st.hq_le
  dsimp [d]
  omega

@[simp] theorem Vc_zero : st.Vc 0 = ⊤ := rfl

@[simp] theorem Vc_succ (k : ℕ) : st.Vc (k + 1) = st.Vc k ⊓ (st.f (k + 1)).zeroGerm := rfl

@[simp] theorem V_self : st.V n = ⊤ := by
  simp [V]

theorem V_of_ge {m : ℕ} (hm : n ≤ m) : st.V m = ⊤ := by
  have hsub : n - m = 0 := Nat.sub_eq_zero_of_le hm
  simp [V, hsub]

theorem V_sub_eq_Vc {k : ℕ} (hk : k ≤ n) : st.V (n - k) = st.Vc k := by
  have hsub : n - (n - k) = k := by omega
  simp [V, Vc, hsub]

theorem V_add_one_sub_eq_Vc {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    st.V (n + 1 - k) = st.Vc (k - 1) := by
  have hsub : n - (n + 1 - k) = k - 1 := by omega
  simp [V, Vc, hsub]

/-- Recursion relation `V^{n-k} = V^{n-k+1} ∩ {f_k = 0}` for `1 ≤ k < d` (in fact for `1 ≤ k ≤ n`). -/
theorem V_step {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    st.V (n - k) = st.V (n + 1 - k) ⊓ (st.f k).zeroGerm := by
  rw [st.V_sub_eq_Vc hkn, st.V_add_one_sub_eq_Vc hk1 (by omega)]
  cases k with
  | zero => omega
  | succ j => rfl

/-- Common zero-locus representation `Vc k = {f_1 = ⋯ = f_k = 0}`. -/
theorem Vc_eq_ofSet_commonZero (k : ℕ) :
    st.Vc k = SetGerm.ofSet {z : Cn n | ∀ j : ℕ, 1 ≤ j → j ≤ k → (st.f j).repFn z = 0} :=
  thm37CodimVariety_eq_ofSet_commonZero st.f k

/-- Common zero-locus representation `V^{n-k} = {f_1 = ⋯ = f_k = 0}` for `k ≤ n`. -/
theorem V_sub_eq_ofSet_commonZero {k : ℕ} (hk : k ≤ n) :
    st.V (n - k) = SetGerm.ofSet {z : Cn n | ∀ j : ℕ, 1 ≤ j → j ≤ k → (st.f j).repFn z = 0} := by
  rw [st.V_sub_eq_Vc hk]
  exact st.Vc_eq_ofSet_commonZero k

theorem isPureVarietyGerm_V_self : (st.V n).IsPureVarietyGerm n := by
  rw [st.V_self]
  exact SetGerm.isPureVarietyGerm_top n

theorem isAnalyticGerm_Vc (k : ℕ) : (st.Vc k).IsAnalyticGerm :=
  isAnalyticGerm_thm37CodimVariety st.f k

theorem isAnalyticGerm_V (m : ℕ) : (st.V m).IsAnalyticGerm :=
  isAnalyticGerm_thm37CodimVariety st.f (n - m)

theorem f_mem {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d) : st.f k ∈ I :=
  st.hf_mem k hk1 hkd

theorem f_mem_maxIdeal {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d) : st.f k ∈ maxIdeal n :=
  st.hI_le_max (st.f_mem hk1 hkd)

theorem f_eval0_eq_zero {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d) : (st.f k).eval0 = 0 :=
  (mem_maxIdeal_iff _).mp (st.f_mem_maxIdeal hk1 hkd)

theorem memBase_Vc {k : ℕ} (hkd : k ≤ st.d) : (st.Vc k).MemBase :=
  memBase_thm37CodimVariety fun _ hj1 hjk => st.f_mem_maxIdeal hj1 (le_trans hjk hkd)

theorem memBase_V {k : ℕ} (hkd : k ≤ st.d) : (st.V (n - k)).MemBase := by
  rw [st.V_sub_eq_Vc (le_trans hkd st.d_le_n)]
  exact st.memBase_Vc hkd

/-! ### Ideal-contact attainment and finiteness bounds -/

/-- Attainment `τ(f_k, V^{n-k+1}) = τ(I, V^{n-k+1})` in `st.V` notation whenever `V^{n-k+1}` is pure
of dimension `n - k + 1` (`1 ≤ k ≤ d`). -/
theorem contact_eq_of_pure {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d)
    (hpure : (st.V (n + 1 - k)).IsPureVarietyGerm (n + 1 - k)) :
    holoVarietyContact (n + 1 - k) (st.f k) (st.V (n + 1 - k)) =
      idealVarietyContact (n + 1 - k) I (st.V (n + 1 - k)) := by
  have hk_le_n1 : k ≤ n + 1 := le_trans hkd (Nat.le_succ_of_le st.d_le_n)
  rw [st.V_add_one_sub_eq_Vc hk1 hk_le_n1] at hpure ⊢
  exact st.hf_contact k hk1 hkd hpure

/-- Upper bound `τ(f_k, V^{n-k+1}) ≤ D_{n-k+1}(I)` when `V^{n-k+1}` is pure of dimension
`n - k + 1` (`1 ≤ k ≤ d`). -/
theorem contact_le_idealType_of_pure {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d)
    (hpure : (st.V (n + 1 - k)).IsPureVarietyGerm (n + 1 - k)) :
    holoVarietyContact (n + 1 - k) (st.f k) (st.V (n + 1 - k)) ≤ idealType I (n + 1 - k) := by
  rw [st.contact_eq_of_pure hk1 hkd hpure]
  have hqm : q ≤ n + 1 - k := by dsimp [d] at hkd; omega
  have hmn : n + 1 - k ≤ n := by omega
  have hcond : 1 ≤ n + 1 - k ∧ n + 1 - k ≤ n := ⟨le_trans st.hq_pos hqm, hmn⟩
  simp only [idealType, hcond]
  exact le_iSup₂
    (f := fun (W : SetGerm0 n) (_ : W.IsVarietyGerm (n + 1 - k)) =>
      idealVarietyContact (n + 1 - k) I W)
    (st.V (n + 1 - k)) hpure.1

/-- Finiteness `τ(f_k, V^{n-k+1}) < ∞` when `V^{n-k+1}` is pure of dimension `n - k + 1`
(Step 1 of `c87:aux:W6-thm37-dims`). -/
theorem contact_lt_top_of_pure {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d)
    (hpure : (st.V (n + 1 - k)).IsPureVarietyGerm (n + 1 - k)) :
    holoVarietyContact (n + 1 - k) (st.f k) (st.V (n + 1 - k)) < ⊤ := by
  have hqm : q ≤ n + 1 - k := by dsimp [d] at hkd; omega
  have hmn : n + 1 - k ≤ n := by omega
  exact lt_of_le_of_lt (st.contact_le_idealType_of_pure hk1 hkd hpure)
    (st.hD_lt_top (n + 1 - k) hqm hmn)

/-- Base step `k = 1`: `τ(f_1, V^n) = τ(I, V^n)` holds unconditionally. -/
theorem contact_f_one_eq :
    holoVarietyContact n (st.f 1) (st.V n) = idealVarietyContact n I (st.V n) := by
  have hsub : n + 1 - 1 = n := by omega
  have hpure : (st.V (n + 1 - 1)).IsPureVarietyGerm (n + 1 - 1) := by
    rw [hsub]
    exact st.isPureVarietyGerm_V_self
  simpa [hsub] using st.contact_eq_of_pure le_rfl st.one_le_d hpure

/-- Base step `k = 1`: `τ(f_1, V^n) < ∞` holds unconditionally. -/
theorem contact_f_one_lt_top :
    holoVarietyContact n (st.f 1) (st.V n) < ⊤ := by
  have hsub : n + 1 - 1 = n := by omega
  have hpure : (st.V (n + 1 - 1)).IsPureVarietyGerm (n + 1 - 1) := by
    rw [hsub]
    exact st.isPureVarietyGerm_V_self
  simpa [hsub] using st.contact_lt_top_of_pure le_rfl st.one_le_d hpure

/-! ### Good plane sets `E_k` API -/

theorem E_of_lt_one {k : ℕ} (hk : k < 1) : st.E k = ∅ := by
  have hn : ¬ (1 ≤ k ∧ k ≤ n + 1 - q ∧ 1 ≤ q ∧ q ≤ n) := fun h => by omega
  simp [E, thm37GoodPlanes, hn]

theorem E_of_gt {k : ℕ} (hk : st.d < k) : st.E k = ∅ := by
  have hn : ¬ (1 ≤ k ∧ k ≤ n + 1 - q ∧ 1 ≤ q ∧ q ≤ n) := fun h => by
    dsimp [d] at hk; omega
  simp [E, thm37GoodPlanes, hn]

/-- Unfolding characterization of `S ∈ st.E k` for `1 ≤ k ≤ st.d`. -/
theorem mem_E_iff {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d) (S : Gr k n) :
    S ∈ st.E k ↔
      have hdn : st.d ≤ n := st.d_le_n
      let m : ℕ := n + 1 - k
      let hm_pos : 1 ≤ m := by omega
      let hkm : k = n + 1 - m := by omega
      admissiblePlane (q := m) (st.V m) (S.cast hkm) ∧
      (∃ (A : Cn n ≃L[ℂ] Cn n) (C : Prop31Chart n m ((st.V m).mapCLE A)) (a : Cn (Nq n m)),
        admissibleCoordMap m (st.V m) A ∧
        a ∈ Metric.ball C.a₀ C.σ ∧
        S.mapCLE A = (planeChart hm_pos a).cast hkm.symm ∧
        ∀ j : Fin C.P,
          ord (fun ζ : ℂ => (st.f k).repFn (A.symm (C.γ j (ζ, a)))) =
            chartBranchMin C ((st.f k).repFn ∘ A.symm) j) ∧
      (k < st.d → (S : Set (Cn n)) ∩ tangentCone (st.V (n - k)) = {(0 : Cn n)}) := by
  have hcond : 1 ≤ k ∧ k ≤ n + 1 - q ∧ 1 ≤ q ∧ q ≤ n := ⟨hk1, hkd, st.hq_pos, st.hq_le⟩
  have hdn : st.d ≤ n := st.d_le_n
  have hV_prev : st.V (n + 1 - k) = thm37CodimVariety st.f (k - 1) :=
    st.V_add_one_sub_eq_Vc hk1 (by omega)
  have hV_curr : st.V (n - k) = thm37CodimVariety st.f k :=
    st.V_sub_eq_Vc (le_trans hkd hdn)
  simp only [E, thm37GoodPlanes, hcond]
  change (admissiblePlane _ _ ∧ _ ∧ _) ↔ _
  rw [← hV_prev, ← hV_curr]

theorem admissiblePlane_of_mem_E {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d)
    {S : Gr k n} (hS : S ∈ st.E k) :
    admissiblePlane (q := n + 1 - k) (st.V (n + 1 - k))
      (S.cast (by have := st.d_le_n; omega)) :=
  ((st.mem_E_iff hk1 hkd S).mp hS).1

theorem cone_inter_eq_zero_of_mem_E {k : ℕ} (hk1 : 1 ≤ k) (hklt : k < st.d)
    {S : Gr k n} (hS : S ∈ st.E k) :
    (S : Set (Cn n)) ∩ tangentCone (st.V (n - k)) = {(0 : Cn n)} :=
  ((st.mem_E_iff hk1 (le_of_lt hklt) S).mp hS).2.2 hklt

/-- Construct `S ∈ st.E k` from admissible coordinates `A` and a `Prop31Chart` `C`
(deriving `admissiblePlane` automatically via `admissiblePlane_mapCLE_iff` and
`C.admissible_slice`). -/
theorem mem_E_of_chart {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d) {S : Gr k n}
    (A : Cn n ≃L[ℂ] Cn n)
    (C : Prop31Chart n (n + 1 - k) ((st.V (n + 1 - k)).mapCLE A))
    (a : Cn (Nq n (n + 1 - k)))
    (hadmA : admissibleCoordMap (n + 1 - k) (st.V (n + 1 - k)) A)
    (ha : a ∈ Metric.ball C.a₀ C.σ)
    (hS : S.mapCLE A =
      (planeChart (by have := st.d_le_n; omega) a).cast (by have := st.d_le_n; omega))
    (hord : ∀ j : Fin C.P,
      ord (fun ζ : ℂ => (st.f k).repFn (A.symm (C.γ j (ζ, a)))) =
        chartBranchMin C ((st.f k).repFn ∘ A.symm) j)
    (hcone : k < st.d → (S : Set (Cn n)) ∩ tangentCone (st.V (n - k)) = {(0 : Cn n)}) :
    S ∈ st.E k := by
  rw [st.mem_E_iff hk1 hkd S]
  have hdn : st.d ≤ n := st.d_le_n
  have hkm : k = n + 1 - (n + 1 - k) := by omega
  have hadm_plane : admissiblePlane (q := n + 1 - k) (st.V (n + 1 - k)) (S.cast hkm) := by
    rw [← admissiblePlane_mapCLE_iff A]
    have hcast_eq : (S.cast hkm).mapCLE A = planeChart (by omega) a := by
      rw [← Gr.cast_mapCLE, hS, Gr.cast_cast, Gr.cast_rfl]
    rw [hcast_eq]
    exact C.admissible_slice a ha
  exact ⟨hadm_plane, ⟨A, C, a, hadmA, ha, hS, hord⟩, hcone⟩

/-- Construct `thm37Setting n q I` when attainment holds unconditionally on `1 ≤ k ≤ d`. -/
def ofUnconditional (hq_pos : 1 ≤ q) (hq_le : q ≤ n) (hI_le_max : I ≤ maxIdeal n)
    (hD_lt_top : ∀ i : ℕ, q ≤ i → i ≤ n → idealType I i < ⊤)
    (f : ℕ → HoloGerm n)
    (hf_mem : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 - q → f k ∈ I)
    (hf_contact : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 - q →
      holoVarietyContact (n + 1 - k) (f k) (thm37CodimVariety f (k - 1)) =
        idealVarietyContact (n + 1 - k) I (thm37CodimVariety f (k - 1))) :
    thm37Setting n q I where
  hq_pos := hq_pos
  hq_le := hq_le
  hI_le_max := hI_le_max
  hD_lt_top := hD_lt_top
  f := f
  hf_mem := hf_mem
  hf_contact := fun k hk1 hkd _ => hf_contact k hk1 hkd

/-- Construct `thm37Setting n q I` from ideal-type attainment on pure variety germs of dimension
`m ∈ [q, n]` (`c87:aux:W6-branch-ideal` (c)). -/
noncomputable def ofBranchAttainment (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    (hI_le_max : I ≤ maxIdeal n)
    (hD_lt_top : ∀ i : ℕ, q ≤ i → i ≤ n → idealType I i < ⊤)
    (hattain : ∀ (m : ℕ) (V : SetGerm0 n), q ≤ m → m ≤ n → V.IsPureVarietyGerm m →
      ∃ f ∈ I, holoVarietyContact m f V = idealVarietyContact m I V) :
    thm37Setting n q I where
  hq_pos := hq_pos
  hq_le := hq_le
  hI_le_max := hI_le_max
  hD_lt_top := hD_lt_top
  f := thm37RecFn I
  hf_mem := fun k hk1 _ => by
    cases k with
    | zero => omega
    | succ j => exact chooseAttainingElem_mem I (n - j) (thm37RecVariety I j)
  hf_contact := fun k hk1 hkd hpure => by
    cases k with
    | zero => omega
    | succ j =>
      have hqm : q ≤ n - j := by omega
      have hmn : n - j ≤ n := Nat.sub_le n j
      have hsub : n + 1 - (j + 1) = n - j := by omega
      have hk1_sub : j + 1 - 1 = j := rfl
      rw [hk1_sub, thm37CodimVariety_thm37RecFn I j, hsub] at hpure ⊢
      exact chooseAttainingElem_spec (hattain (n - j) (thm37RecVariety I j) hqm hmn hpure)

end API

end thm37Setting

end Catlin.C87.W6
