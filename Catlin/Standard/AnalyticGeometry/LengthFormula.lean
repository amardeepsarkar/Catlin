import Mathlib
import Catlin.C87.W6d.Thm37Setting
import Catlin.Standard.AnalyticGeometry.AnalyticGerms
import Catlin.Standard.Holomorphic.AnalyticZeroSets

/-!
# Catlin.Standard.AnalyticGeometry.LengthFormula

Shared foundational infrastructure for `found:length-formula` (`Catlin.Cited.lengthFormula`)
and its downstream user `c87:aux:W6-length-step` (`Catlin.C87.W6.lengthStep`), all proved
with `0 sorry` and standard Lean axioms only:

1. **Common zero-locus germs of finitely generated ideals (`idealZeroGerm`)**:
   independence of the choice of finite generating tuple (`genZeroGerm_eq_of_span_eq`),
   analyticity, join-to-infimum compatibility (`idealZeroGerm_sup`), and bridge to
   `thm37CodimVariety`.
2. **Linear-embedding pushforward extensions (`mapLinearEmbed`)**, at any basepoint `z₀`:
   pullback `preimageLinear`, order reflection, injectivity, `⊔`/`⊓` compatibility,
   irreducibility, the `irredComponents` bijection and `IsPureVarietyGerm`.
3. **Curve-germ parametrizations (`IsCurveGermParam`)**, the data of `found:curve-germ`(b)
   (holomorphic injective `β : Δ₁ → ℂᵐ`, `β 0 = 0`, homeomorphism onto a neighbourhood of `0`
   in a representative of `C`): `germ_eq`, `isBranchParam`, and `1 ≤ ord (f ∘ β) < ⊤` for `f`
   with an isolated zero on `C`.
4. **Holomorphic restriction (`comapHolo L : O_n →ₐ[ℂ] O_m`)**: surjectivity along a split
   linear embedding and the colength identity
   `idealMult (L ⊔ ker comapHolo) = idealMult (Ideal.map comapHolo L)`.
5. **Complete `0 sorry` proof of the length formula in ambient dimensions `m = 0` and `m = 1`**:
   derivative nonvanishing of 1D injective holomorphic maps (`deriv_ne_zero_of_differentiableOn_injOn`),
   unit-power factorization in `O₁`, explicit basis/dimension `mult((z^r)) = r`, and both
   the existential and universal length formulas for `m ≤ 1`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology BigOperators
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.AnalyticGerms

namespace Catlin.Standard.AnalyticGeometry.LengthFormula

/-! ### 1. Common zero-locus germs of finitely generated ideals in `HoloGerm m` -/

section IdealZeroGerm

/-- Common zero-locus germ `Z(g_1, …, g_k) ⊆ (ℂᵐ, 0)` of a finite tuple `g : Fin k → HoloGerm m`. -/
noncomputable def genZeroGerm {m k : ℕ} (g : Fin k → HoloGerm m) : SetGerm0 m :=
  SetGerm.ofSet {z : Cn m | ∀ i : Fin k, (g i).repFn z = 0}

@[simp] theorem genZeroGerm_zero {m : ℕ} (g : Fin 0 → HoloGerm m) :
    genZeroGerm g = ⊤ := by
  have huniv : {z : Cn m | ∀ i : Fin 0, (g i).repFn z = 0} = Set.univ := by
    ext z
    simp
  rw [genZeroGerm, huniv, SetGerm.ofSet_univ]

private theorem finset_inf_zeroGerm_le {m k : ℕ} (g : Fin k → HoloGerm m) (s : Finset (Fin k)) :
    s.inf (fun i : Fin k => (g i).zeroGerm) ≤
      SetGerm.ofSet {z : Cn m | ∀ i ∈ s, (g i).repFn z = 0} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have huniv : {z : Cn m | ∀ i ∈ (∅ : Finset (Fin k)), (g i).repFn z = 0} = Set.univ := by
      ext z; simp
    rw [huniv, SetGerm.ofSet_univ]
    exact le_top
  | @insert a s has ih =>
    rw [Finset.inf_insert]
    have hle : (g a).zeroGerm ⊓ s.inf (fun i => (g i).zeroGerm) ≤
        (g a).zeroGerm ⊓ SetGerm.ofSet {z : Cn m | ∀ i ∈ s, (g i).repFn z = 0} :=
      inf_le_inf_left _ ih
    refine hle.trans ?_
    rw [HoloGerm.zeroGerm, ← SetGerm.ofSet_inter]
    refine SetGerm.ofSet_mono ?_
    rintro z ⟨hza, hzs⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hza
    · exact hzs i his

/-- Common zero germ of a finite tuple equals the finitary infimum of the individual zero germs. -/
theorem genZeroGerm_eq_finset_inf {m k : ℕ} (g : Fin k → HoloGerm m) :
    genZeroGerm g = Finset.univ.inf (fun i : Fin k => (g i).zeroGerm) := by
  apply le_antisymm
  · refine Finset.le_inf fun i _ => SetGerm.ofSet_mono fun z hz => hz i
  · refine (finset_inf_zeroGerm_le g Finset.univ).trans ?_
    exact SetGerm.ofSet_mono fun z hz i => hz i (Finset.mem_univ i)

/-- A finite tuple of holomorphic germs defines an analytic germ at `0 ∈ ℂᵐ`. -/
theorem isAnalyticGerm_genZeroGerm {m k : ℕ} (g : Fin k → HoloGerm m) :
    (genZeroGerm g).IsAnalyticGerm := by
  rw [genZeroGerm_eq_finset_inf]
  have hfin : ∀ s : Finset (Fin k),
      (s.inf (fun i : Fin k => (g i).zeroGerm)).IsAnalyticGerm := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using SetGerm.isAnalyticGerm_top
    | @insert a s has ih =>
      rw [Finset.inf_insert]
      exact (g a).isAnalyticGerm_zeroGerm.inf ih
  exact hfin Finset.univ

private theorem repFn_zero_eventuallyEq {m : ℕ} :
    (0 : HoloGerm m).repFn =ᶠ[𝓝 (0 : Cn m)] (0 : Cn m → ℂ) :=
  Filter.Germ.coe_eq.mp (0 : HoloGerm m).coe_repFn

private theorem repFn_add_eventuallyEq {m : ℕ} (a b : HoloGerm m) :
    (a + b).repFn =ᶠ[𝓝 (0 : Cn m)] (fun z => a.repFn z + b.repFn z) := by
  apply Filter.Germ.coe_eq.mp
  have h1 : (↑(a + b).repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = (a + b).1 := (a + b).coe_repFn
  have h2 : (↑a.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = a.1 := a.coe_repFn
  have h3 : (↑b.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = b.1 := b.coe_repFn
  rw [h1]
  change a.1 + b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) +
    (↑b.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ)
  rw [h2, h3]

private theorem repFn_mul_eventuallyEq {m : ℕ} (a b : HoloGerm m) :
    (a * b).repFn =ᶠ[𝓝 (0 : Cn m)] (fun z => a.repFn z * b.repFn z) := by
  apply Filter.Germ.coe_eq.mp
  have h1 : (↑(a * b).repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = (a * b).1 := (a * b).coe_repFn
  have h2 : (↑a.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = a.1 := a.coe_repFn
  have h3 : (↑b.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = b.1 := b.coe_repFn
  rw [h1]
  change a.1 * b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) *
    (↑b.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ)
  rw [h2, h3]

/-- Any germ `Z` contained in `s.zeroGerm` for every `s ∈ S` is contained in `f.zeroGerm` for
every `f ∈ Ideal.span S`. -/
theorem le_zeroGerm_of_mem_span {m : ℕ} {S : Set (HoloGerm m)} {Z : SetGerm0 m}
    (hZ : ∀ s ∈ S, Z ≤ s.zeroGerm) {f : HoloGerm m} (hf : f ∈ Ideal.span S) :
    Z ≤ f.zeroGerm := by
  induction hf using Submodule.span_induction with
  | mem s hs => exact hZ s hs
  | zero =>
    have htop : (0 : HoloGerm m).zeroGerm = ⊤ := by
      rw [HoloGerm.zeroGerm, ← SetGerm.ofSet_univ, SetGerm.ofSet_eq_iff]
      exact repFn_zero_eventuallyEq.mono fun z hz => by simp [hz]
    rw [htop]
    exact le_top
  | add a b _ _ ha hb =>
    have hle : a.zeroGerm ⊓ b.zeroGerm ≤ (a + b).zeroGerm := by
      rw [HoloGerm.zeroGerm, HoloGerm.zeroGerm, ← SetGerm.ofSet_inter, HoloGerm.zeroGerm,
        SetGerm.ofSet_le_iff]
      exact (repFn_add_eventuallyEq a b).mono fun z hz ⟨hza, hzb⟩ => by
        change (a + b).repFn z = 0
        rw [hz]
        show a.repFn z + b.repFn z = 0
        rw [hza, hzb, add_zero]
    exact (le_inf ha hb).trans hle
  | smul c a _ ha =>
    have hle : a.zeroGerm ≤ (c * a).zeroGerm := by
      rw [HoloGerm.zeroGerm, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
      exact (repFn_mul_eventuallyEq c a).mono fun z hz hza => by
        change (c * a).repFn z = 0
        rw [hz]
        show c.repFn z * a.repFn z = 0
        rw [hza, mul_zero]
    exact ha.trans hle

/-- Every element `f ∈ Ideal.span (Set.range g)` vanishes on `genZeroGerm g`. -/
theorem genZeroGerm_le_zeroGerm_of_mem_span {m k : ℕ} (g : Fin k → HoloGerm m)
    {f : HoloGerm m} (hf : f ∈ Ideal.span (Set.range g)) :
    genZeroGerm g ≤ f.zeroGerm :=
  le_zeroGerm_of_mem_span (by rintro _ ⟨i, rfl⟩; exact SetGerm.ofSet_mono fun _ hz => hz i) hf

/-- The common zero germ `genZeroGerm` depends only on the generated ideal `Ideal.span (Set.range g)`. -/
theorem genZeroGerm_eq_of_span_eq {m k₁ k₂ : ℕ}
    {g₁ : Fin k₁ → HoloGerm m} {g₂ : Fin k₂ → HoloGerm m}
    (hspan : Ideal.span (Set.range g₁) = Ideal.span (Set.range g₂)) :
    genZeroGerm g₁ = genZeroGerm g₂ := by
  apply le_antisymm
  · rw [genZeroGerm_eq_finset_inf g₂]
    refine Finset.le_inf fun j _ => genZeroGerm_le_zeroGerm_of_mem_span g₁ ?_
    rw [hspan]
    exact Ideal.subset_span ⟨j, rfl⟩
  · rw [genZeroGerm_eq_finset_inf g₁]
    refine Finset.le_inf fun i _ => genZeroGerm_le_zeroGerm_of_mem_span g₂ ?_
    rw [← hspan]
    exact Ideal.subset_span ⟨i, rfl⟩

/-- Convert `Ideal.FG` (`Submodule.FG`) to a `Fin k`-indexed generating tuple. -/
theorem exists_fin_span_of_fg {m : ℕ} {J : Ideal (HoloGerm m)} (hJ : J.FG) :
    ∃ (k : ℕ) (g : Fin k → HoloGerm m), J = Ideal.span (Set.range g) := by
  obtain ⟨s, hs⟩ := hJ
  let e : s ≃ Fin s.card := s.equivFin
  refine ⟨s.card, fun i => (e.symm i).1, ?_⟩
  rw [← hs]
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨e ⟨x, hx⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (e.symm i).2

/-- Common zero-locus germ `Z(J) ⊆ (ℂᵐ, 0)` of an ideal `J ≤ HoloGerm m` (defined via any
finite generating set of `J`, and `⊥` if `J` is not finitely generated). -/
noncomputable def idealZeroGerm {m : ℕ} (J : Ideal (HoloGerm m)) : SetGerm0 m :=
  open Classical in
  if h : ∃ (k : ℕ) (g : Fin k → HoloGerm m), J = Ideal.span (Set.range g) then
    genZeroGerm (Classical.choose_spec h).choose
  else
    ⊥

/-- For any finite tuple `g : Fin k → HoloGerm m`, `idealZeroGerm (Ideal.span (Set.range g))`
equals `genZeroGerm g`. -/
@[simp] theorem idealZeroGerm_span {m k : ℕ} (g : Fin k → HoloGerm m) :
    idealZeroGerm (Ideal.span (Set.range g)) = genZeroGerm g := by
  classical
  have hex : ∃ (k' : ℕ) (g' : Fin k' → HoloGerm m),
      Ideal.span (Set.range g) = Ideal.span (Set.range g') := ⟨k, g, rfl⟩
  simp only [idealZeroGerm, hex, ↓reduceDIte]
  exact genZeroGerm_eq_of_span_eq (Classical.choose_spec hex).choose_spec.symm

@[simp] theorem idealZeroGerm_bot (m : ℕ) :
    idealZeroGerm (⊥ : Ideal (HoloGerm m)) = ⊤ := by
  let g : Fin 0 → HoloGerm m := Fin.elim0
  have hspan : (⊥ : Ideal (HoloGerm m)) = Ideal.span (Set.range g) := by
    rw [Set.range_eq_empty, Ideal.span_empty]
  rw [hspan, idealZeroGerm_span, genZeroGerm_zero]

@[simp] theorem idealZeroGerm_top (m : ℕ) :
    idealZeroGerm (⊤ : Ideal (HoloGerm m)) = ⊥ := by
  let g : Fin 1 → HoloGerm m := fun _ => 1
  have hspan : (⊤ : Ideal (HoloGerm m)) = Ideal.span (Set.range g) := by
    rw [eq_comm, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, rfl⟩
  rw [hspan, idealZeroGerm_span, genZeroGerm]
  rw [← SetGerm.ofSet_empty, SetGerm.ofSet_eq_iff]
  have h1 : (1 : HoloGerm m).repFn =ᶠ[𝓝 (0 : Cn m)] (1 : Cn m → ℂ) :=
    Filter.Germ.coe_eq.mp (1 : HoloGerm m).coe_repFn
  exact h1.mono fun z hz => propext ⟨fun h => one_ne_zero (hz.symm.trans (h 0)), False.elim⟩

@[simp] theorem idealZeroGerm_span_singleton {m : ℕ} (f : HoloGerm m) :
    idealZeroGerm (Ideal.span ({f} : Set (HoloGerm m))) = f.zeroGerm := by
  let g : Fin 1 → HoloGerm m := fun _ => f
  have hspan : Ideal.span ({f} : Set (HoloGerm m)) = Ideal.span (Set.range g) := by
    congr 1; ext x; simp [g]
  rw [hspan, idealZeroGerm_span, genZeroGerm, HoloGerm.zeroGerm]
  congr 1; ext z; simp [g]

theorem idealZeroGerm_sup {m : ℕ} {J₁ J₂ : Ideal (HoloGerm m)}
    (h₁ : J₁.FG) (h₂ : J₂.FG) :
    idealZeroGerm (J₁ ⊔ J₂) = idealZeroGerm J₁ ⊓ idealZeroGerm J₂ := by
  obtain ⟨k₁, g₁, rfl⟩ := exists_fin_span_of_fg h₁
  obtain ⟨k₂, g₂, rfl⟩ := exists_fin_span_of_fg h₂
  let g : Fin (k₁ + k₂) → HoloGerm m := Fin.append g₁ g₂
  have hspan : Ideal.span (Set.range g₁) ⊔ Ideal.span (Set.range g₂) =
      Ideal.span (Set.range g) := by
    rw [← Ideal.span_union]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_range, g]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd k₂ i, by simp [Fin.append_left]⟩
      · exact ⟨Fin.natAdd k₁ j, by simp [Fin.append_right]⟩
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun i => Or.inl ⟨i, by simp [Fin.append_left]⟩)
        (fun j => Or.inr ⟨j, by simp [Fin.append_right]⟩) i
  rw [hspan, idealZeroGerm_span, idealZeroGerm_span, idealZeroGerm_span]
  rw [genZeroGerm, genZeroGerm, genZeroGerm, ← SetGerm.ofSet_inter]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, g]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simpa [Fin.append_left] using h (Fin.castAdd k₂ i)
    · simpa [Fin.append_right] using h (Fin.natAdd k₁ j)
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun i => by simpa [Fin.append_left] using h1 i)
      (fun j => by simpa [Fin.append_right] using h2 j) i

theorem isAnalyticGerm_idealZeroGerm {m : ℕ} {J : Ideal (HoloGerm m)} (hJ : J.FG) :
    (idealZeroGerm J).IsAnalyticGerm := by
  obtain ⟨k, g, rfl⟩ := exists_fin_span_of_fg hJ
  rw [idealZeroGerm_span]
  exact isAnalyticGerm_genZeroGerm g

/-- Bridge to `thm37CodimVariety f k`: the ideal spanned by `{f_1, …, f_k}` has zero germ equal
to `thm37CodimVariety f k`. -/
theorem idealZeroGerm_thm37CodimVariety {n : ℕ} (f : ℕ → HoloGerm n) (k : ℕ) :
    idealZeroGerm (Ideal.span {g : HoloGerm n | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ g = f j}) =
      thm37CodimVariety f k := by
  let g : Fin k → HoloGerm n := fun j => f (j.val + 1)
  have hspan : Ideal.span {h : HoloGerm n | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ h = f j} =
      Ideal.span (Set.range g) := by
    congr 1
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_range, g]
    constructor
    · rintro ⟨j, hj1, hjk, rfl⟩
      exact ⟨⟨j - 1, by omega⟩, show f (j - 1 + 1) = f j by rw [Nat.sub_add_cancel hj1]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val + 1, by omega, by omega, rfl⟩
  rw [hspan, idealZeroGerm_span, genZeroGerm, thm37CodimVariety_eq_ofSet_commonZero]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, g]
  constructor
  · intro hz j hj1 hjk
    have := hz ⟨j - 1, by omega⟩
    have hidx : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    simp only [hidx] at this
    exact this
  · intro hz i
    exact hz (i.val + 1) (by omega) (by omega)

theorem memBase_idealZeroGerm_of_le_maxIdeal {m : ℕ} {J : Ideal (HoloGerm m)}
    (hJ : J.FG) (hm : J ≤ maxIdeal m) : (idealZeroGerm J).MemBase := by
  obtain ⟨k, g, rfl⟩ := exists_fin_span_of_fg hJ
  rw [idealZeroGerm_span, genZeroGerm, SetGerm.memBase_ofSet]
  intro i
  have hmem : g i ∈ maxIdeal m := hm (Ideal.subset_span ⟨i, rfl⟩)
  rw [mem_maxIdeal_iff, (g i).eval0_eq_repFn_zero] at hmem
  exact hmem

theorem mem_maxIdeal_of_singleton_le_inter_zeroGerm {m : ℕ} {Z : SetGerm0 m} {f : HoloGerm m}
    (h : SetGerm.ofSet {(0 : Cn m)} ≤ Z ⊓ f.zeroGerm) : f ∈ maxIdeal m := by
  have h0 : SetGerm.ofSet {(0 : Cn m)} ≤ f.zeroGerm := h.trans inf_le_right
  have hm : f.zeroGerm.MemBase := SetGerm.le_memBase h0 (by simp)
  exact f.memBase_zeroGerm_iff.mp hm

end IdealZeroGerm

/-! ### 2. Linear-embedding pushforward extensions (`mapLinearEmbed`) -/

section LinearEmbedExtensions

/-- Pullback of a set germ `V : SetGerm n (ι z₀)` at `ι z₀` along an injective continuous `ℂ`-linear map
`ι : Cn k →L[ℂ] Cn n`. -/
noncomputable def preimageLinear {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} (V : SetGerm n (ι z₀)) : SetGerm k z₀ :=
  Quotient.liftOn' V (fun Y => SetGerm.ofSet (ι ⁻¹' Y)) fun Y₁ Y₂ h => by
    rw [SetGerm.ofSet_eq_iff]
    have ht : Filter.Tendsto ι (𝓝 z₀) (𝓝 (ι z₀)) := ι.continuous.continuousAt.tendsto
    exact (ht.eventually h).mono fun w hw => hw

@[simp] theorem preimageLinear_ofSet {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} (Y : Set (Cn n)) :
    preimageLinear ι (SetGerm.ofSet Y : SetGerm n (ι z₀)) = SetGerm.ofSet (ι ⁻¹' Y) := rfl

theorem preimageLinear_mono {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} {V₁ V₂ : SetGerm n (ι z₀)}
    (h : V₁ ≤ V₂) : preimageLinear ι V₁ ≤ preimageLinear ι V₂ := by
  induction V₁ using Quotient.inductionOn' with
  | h Y₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h Y₂ =>
      change (SetGerm.ofSet (ι ⁻¹' Y₁) : SetGerm k z₀) ≤ SetGerm.ofSet (ι ⁻¹' Y₂)
      change (SetGerm.ofSet Y₁ : SetGerm n (ι z₀)) ≤ SetGerm.ofSet Y₂ at h
      rw [SetGerm.ofSet_le_iff] at h ⊢
      have ht : Filter.Tendsto ι (𝓝 z₀) (𝓝 (ι z₀)) := ι.continuous.continuousAt.tendsto
      exact (ht.eventually h).mono fun w hw hmem => hw hmem

@[simp] theorem preimageLinear_mapLinearEmbed {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k}
    (hι : Function.Injective ι) (Z : SetGerm k z₀) :
    preimageLinear ι (mapLinearEmbed ι hι Z) = Z := by
  induction Z using Quotient.inductionOn' with
  | h X =>
    change SetGerm.ofSet (ι ⁻¹' (ι '' X)) = SetGerm.ofSet X
    rw [Set.preimage_image_eq X hι]

theorem mapLinearEmbed_preimageLinear {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k}
    (hι : Function.Injective ι) {V : SetGerm n (ι z₀)} (hV : V ≤ SetGerm.ofSet (Set.range ι)) :
    mapLinearEmbed ι hι (preimageLinear ι V) = V := by
  induction V using Quotient.inductionOn' with
  | h Y =>
    change SetGerm.ofSet (ι '' (ι ⁻¹' Y)) = SetGerm.ofSet Y
    change (SetGerm.ofSet Y : SetGerm n (ι z₀)) ≤ SetGerm.ofSet (Set.range ι) at hV
    rw [Set.image_preimage_eq_inter_range, SetGerm.ofSet_eq_iff]
    rw [SetGerm.ofSet_le_iff] at hV
    exact hV.mono fun z hz => propext ⟨fun h => h.1, fun hy => ⟨hy, hz hy⟩⟩

theorem mapLinearEmbed_mono {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} (hι : Function.Injective ι)
    {A B : SetGerm k z₀} (hAB : A ≤ B) :
    mapLinearEmbed ι hι A ≤ mapLinearEmbed ι hι B := by
  induction A using Quotient.inductionOn' with
  | h X =>
    induction B using Quotient.inductionOn' with
    | h Y =>
      change SetGerm.ofSet (ι '' X) ≤ SetGerm.ofSet (ι '' Y)
      change (SetGerm.ofSet X : SetGerm k z₀) ≤ SetGerm.ofSet Y at hAB
      obtain ⟨π, hπ⟩ := exists_leftInv_clm_of_injective ι hι
      rw [SetGerm.ofSet_le_iff] at hAB ⊢
      have ht : Filter.Tendsto π (𝓝 (ι z₀)) (𝓝 z₀) := by
        have h := (π.continuous.continuousAt (x := ι z₀)).tendsto
        rwa [hπ] at h
      refine (ht.eventually hAB).mono fun w hw ⟨x, hx, hxw⟩ => ?_
      have hpx : π w = x := by rw [← hxw, hπ]
      have hxY : π w ∈ Y := hw (by rw [hpx]; exact hx)
      rw [hpx] at hxY
      exact ⟨x, hxY, hxw⟩

@[simp] theorem mapLinearEmbed_le_iff {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} (hι : Function.Injective ι)
    (A B : SetGerm k z₀) :
    mapLinearEmbed ι hι A ≤ mapLinearEmbed ι hι B ↔ A ≤ B := by
  constructor
  · intro h
    have h' := preimageLinear_mono ι h
    rwa [preimageLinear_mapLinearEmbed, preimageLinear_mapLinearEmbed] at h'
  · exact mapLinearEmbed_mono ι hι

theorem mapLinearEmbed_injective {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} (hι : Function.Injective ι) :
    Function.Injective (mapLinearEmbed ι hι (z₀ := z₀)) := by
  intro A B hAB
  apply le_antisymm
  · exact (mapLinearEmbed_le_iff ι hι A B).mp hAB.le
  · exact (mapLinearEmbed_le_iff ι hι B A).mp hAB.symm.le

@[simp] theorem mapLinearEmbed_bot {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} (hι : Function.Injective ι) :
    mapLinearEmbed ι hι (⊥ : SetGerm k z₀) = ⊥ := by
  rw [← SetGerm.ofSet_empty, mapLinearEmbed_ofSet, Set.image_empty, SetGerm.ofSet_empty]

@[simp] theorem mapLinearEmbed_top {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} (hι : Function.Injective ι) :
    mapLinearEmbed ι hι (⊤ : SetGerm k z₀) = SetGerm.ofSet (Set.range ι) := by
  rw [← SetGerm.ofSet_univ, mapLinearEmbed_ofSet, Set.image_univ]

@[simp] theorem mapLinearEmbed_singleton {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k}
    (hι : Function.Injective ι) :
    mapLinearEmbed ι hι (SetGerm.ofSet {z₀} : SetGerm k z₀) = SetGerm.ofSet {ι z₀} := by
  rw [mapLinearEmbed_ofSet, Set.image_singleton]

@[simp] theorem mapLinearEmbed_sup {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} (hι : Function.Injective ι)
    (A B : SetGerm k z₀) :
    mapLinearEmbed ι hι (A ⊔ B) = mapLinearEmbed ι hι A ⊔ mapLinearEmbed ι hι B := by
  induction A using Quotient.inductionOn' with
  | h X =>
    induction B using Quotient.inductionOn' with
    | h Y =>
      change SetGerm.ofSet (ι '' (X ∪ Y)) = SetGerm.ofSet (ι '' X) ⊔ SetGerm.ofSet (ι '' Y)
      rw [Set.image_union, SetGerm.ofSet_union]

@[simp] theorem mapLinearEmbed_inf {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k} (hι : Function.Injective ι)
    (A B : SetGerm k z₀) :
    mapLinearEmbed ι hι (A ⊓ B) = mapLinearEmbed ι hι A ⊓ mapLinearEmbed ι hι B := by
  induction A using Quotient.inductionOn' with
  | h X =>
    induction B using Quotient.inductionOn' with
    | h Y =>
      change SetGerm.ofSet (ι '' (X ∩ Y)) = SetGerm.ofSet (ι '' X) ⊓ SetGerm.ofSet (ι '' Y)
      rw [Set.image_inter hι, SetGerm.ofSet_inter]

/-- Linear embeddings preserve irreducibility of analytic germs in both directions. -/
@[simp] theorem isIrreducibleAnalyticGerm_mapLinearEmbed_iff {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k}
    (hι : Function.Injective ι) (Z : SetGerm k z₀) :
    (mapLinearEmbed ι hι Z).IsIrreducibleAnalyticGerm ↔ Z.IsIrreducibleAnalyticGerm := by
  have hZrange : mapLinearEmbed ι hι Z ≤ SetGerm.ofSet (Set.range ι) := by
    rw [← mapLinearEmbed_top ι hι]
    exact mapLinearEmbed_mono ι hι le_top
  constructor
  · rintro ⟨hAn, hne, hirr⟩
    refine ⟨(isAnalyticGerm_mapLinearEmbed_iff ι hι Z).mp hAn, ?_, ?_⟩
    · intro hbot
      apply hne
      rw [hbot, mapLinearEmbed_bot]
    · intro Z₁ Z₂ hZ₁ hZ₂ hsup
      have hsup' : mapLinearEmbed ι hι Z =
          mapLinearEmbed ι hι Z₁ ⊔ mapLinearEmbed ι hι Z₂ := by
        rw [← mapLinearEmbed_sup, hsup]
      rcases hirr _ _ ((isAnalyticGerm_mapLinearEmbed_iff ι hι Z₁).mpr hZ₁)
          ((isAnalyticGerm_mapLinearEmbed_iff ι hι Z₂).mpr hZ₂) hsup' with h1 | h2
      · left; exact mapLinearEmbed_injective ι hι h1
      · right; exact mapLinearEmbed_injective ι hι h2
  · rintro ⟨hAn, hne, hirr⟩
    refine ⟨(isAnalyticGerm_mapLinearEmbed_iff ι hι Z).mpr hAn, ?_, ?_⟩
    · intro hbot
      apply hne
      exact mapLinearEmbed_injective ι hι (hbot.trans (mapLinearEmbed_bot ι hι).symm)
    · intro V₁ V₂ hV₁ hV₂ hsup
      have hV₁_le : V₁ ≤ SetGerm.ofSet (Set.range ι) :=
        le_trans le_sup_left (hsup.symm.trans_le hZrange)
      have hV₂_le : V₂ ≤ SetGerm.ofSet (Set.range ι) :=
        le_trans le_sup_right (hsup.symm.trans_le hZrange)
      let Z₁ := preimageLinear ι V₁
      let Z₂ := preimageLinear ι V₂
      have hV₁_eq : mapLinearEmbed ι hι Z₁ = V₁ := mapLinearEmbed_preimageLinear ι hι hV₁_le
      have hV₂_eq : mapLinearEmbed ι hι Z₂ = V₂ := mapLinearEmbed_preimageLinear ι hι hV₂_le
      have hZ₁ : Z₁.IsAnalyticGerm :=
        (isAnalyticGerm_mapLinearEmbed_iff ι hι Z₁).mp (hV₁_eq.symm ▸ hV₁)
      have hZ₂ : Z₂.IsAnalyticGerm :=
        (isAnalyticGerm_mapLinearEmbed_iff ι hι Z₂).mp (hV₂_eq.symm ▸ hV₂)
      have hsupZ : Z = Z₁ ⊔ Z₂ := by
        apply mapLinearEmbed_injective ι hι
        rw [mapLinearEmbed_sup, hV₁_eq, hV₂_eq, hsup]
      rcases hirr Z₁ Z₂ hZ₁ hZ₂ hsupZ with h1 | h2
      · left; rw [← hV₁_eq, ← h1]
      · right; rw [← hV₂_eq, ← h2]

/-- Irreducible components commute with `mapLinearEmbed`. -/
theorem irredComponents_mapLinearEmbed {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k}
    (hι : Function.Injective ι) (Z : SetGerm k z₀) :
    (mapLinearEmbed ι hι Z).irredComponents =
      (mapLinearEmbed ι hι (z₀ := z₀)) '' Z.irredComponents := by
  have hZrange : mapLinearEmbed ι hι Z ≤ SetGerm.ofSet (Set.range ι) := by
    rw [← mapLinearEmbed_top ι hι]
    exact mapLinearEmbed_mono ι hι le_top
  ext W
  constructor
  · rintro ⟨hWirr, hWZ, hWmax⟩
    have hWrange : W ≤ SetGerm.ofSet (Set.range ι) := hWZ.trans hZrange
    let C := preimageLinear ι W
    have hCW : mapLinearEmbed ι hι C = W := mapLinearEmbed_preimageLinear ι hι hWrange
    refine ⟨C, ⟨?_, ?_, ?_⟩, hCW⟩
    · exact (isIrreducibleAnalyticGerm_mapLinearEmbed_iff ι hι C).mp (hCW.symm ▸ hWirr)
    · rw [← mapLinearEmbed_le_iff ι hι, hCW]
      exact hWZ
    · intro C' hC'irr hCC' hC'Z
      apply mapLinearEmbed_injective ι hι
      rw [hCW]
      exact hWmax (mapLinearEmbed ι hι C')
        ((isIrreducibleAnalyticGerm_mapLinearEmbed_iff ι hι C').mpr hC'irr)
        (hCW ▸ mapLinearEmbed_mono ι hι hCC')
        (mapLinearEmbed_mono ι hι hC'Z)
  · rintro ⟨C, ⟨hCirr, hCZ, hCmax⟩, rfl⟩
    refine ⟨(isIrreducibleAnalyticGerm_mapLinearEmbed_iff ι hι C).mpr hCirr,
      mapLinearEmbed_mono ι hι hCZ, ?_⟩
    intro W' hW'irr hCW' hW'Z
    have hW'range : W' ≤ SetGerm.ofSet (Set.range ι) := hW'Z.trans hZrange
    let C' := preimageLinear ι W'
    have hC'W' : mapLinearEmbed ι hι C' = W' := mapLinearEmbed_preimageLinear ι hι hW'range
    have hCC' : C ≤ C' := by
      rw [← mapLinearEmbed_le_iff ι hι, hC'W']
      exact hCW'
    have hC'Z : C' ≤ Z := by
      rw [← mapLinearEmbed_le_iff ι hι, hC'W']
      exact hW'Z
    have hC'irr : C'.IsIrreducibleAnalyticGerm :=
      (isIrreducibleAnalyticGerm_mapLinearEmbed_iff ι hι C').mp (hC'W'.symm ▸ hW'irr)
    rw [← hC'W', hCmax C' hC'irr hCC' hC'Z]

@[simp] theorem isPureVarietyGerm_mapLinearEmbed_iff {k n q : ℕ} (ι : Cn k →L[ℂ] Cn n) {z₀ : Cn k}
    (hι : Function.Injective ι) (Z : SetGerm k z₀) :
    (mapLinearEmbed ι hι Z).IsPureVarietyGerm q ↔ Z.IsPureVarietyGerm q := by
  simp only [SetGerm.IsPureVarietyGerm, isVarietyGerm_mapLinearEmbed_iff,
    irredComponents_mapLinearEmbed]
  constructor
  · rintro ⟨hV, hcomp⟩
    refine ⟨hV, fun C hC => ?_⟩
    have := hcomp (mapLinearEmbed ι hι C) ⟨C, hC, rfl⟩
    simpa using this
  · rintro ⟨hV, hcomp⟩
    refine ⟨hV, ?_⟩
    rintro W ⟨C, hC, rfl⟩
    simpa using hcomp C hC

end LinearEmbedExtensions

/-! ### 3. Primitive curve-germ parametrizations (`IsCurveGermParam`) -/

section CurveGermParam

/-- Primitive curve-germ parametrization of a `1`-dimensional irreducible germ `C : SetGerm0 m` as
in `found:curve-germ`(b): an injective holomorphic map `β : Δ₁ → ℂᵐ` with `β(0) = 0` that
induces a homeomorphism from `Δ₁` onto a neighbourhood of `0` in a representative `X` of `C`. -/
def IsCurveGermParam {m : ℕ} (C : SetGerm0 m) (β : ℂ → Cn m) : Prop :=
  DifferentiableOn ℂ β (disc 1) ∧
  β 0 = 0 ∧
  Set.InjOn β (disc 1) ∧
  ∃ X : Set (Cn m), SetGerm.ofSet X = C ∧
    β '' disc 1 ⊆ X ∧
    (∃ W : Set (Cn m), IsOpen W ∧ (0 : Cn m) ∈ W ∧ X ∩ W ⊆ β '' disc 1) ∧
    ∃ inv : Cn m → ℂ, ContinuousOn inv (β '' disc 1) ∧
      (∀ t ∈ disc 1, inv (β t) = t)

/-- The image `β(Δ₁)` of a primitive curve-germ parametrization represents the germ `C`. -/
theorem IsCurveGermParam.germ_eq {m : ℕ} {C : SetGerm0 m} {β : ℂ → Cn m}
    (hβ : IsCurveGermParam C β) :
    SetGerm.ofSet (β '' disc 1) = C := by
  obtain ⟨_, _, _, X, hXC, hsub, ⟨W, hWo, h0W, hWsub⟩, _⟩ := hβ
  rw [← hXC]
  apply le_antisymm
  · exact SetGerm.ofSet_mono hsub
  · have hXW : (SetGerm.ofSet X : SetGerm0 m) = SetGerm.ofSet (X ∩ W) := by
      rw [SetGerm.ofSet_eq_iff_nhd]
      refine ⟨W, hWo, h0W, ?_⟩
      ext z
      simp [and_comm]
    rw [hXW]
    exact SetGerm.ofSet_mono hWsub

/-- Every primitive curve-germ parametrization `IsCurveGermParam C β` is a valid `IsBranchParam C β`. -/
theorem IsCurveGermParam.isBranchParam {m : ℕ} {C : SetGerm0 m} {β : ℂ → Cn m}
    (hβ : IsCurveGermParam C β) : IsBranchParam C β := by
  have hgerm := hβ.germ_eq
  obtain ⟨hdiff, h0, hinj, _, _, _, _, _⟩ := hβ
  refine ⟨1, one_pos, hdiff, h0, ?_, le_of_eq hgerm⟩
  intro hev
  have hana : AnalyticOnNhd ℂ β (disc 1) := hdiff.analyticOnNhd (isOpen_disc 1)
  have h0_disc : (0 : ℂ) ∈ disc 1 := zero_mem_disc.mpr one_pos
  have hhalf_disc : (1 / 2 : ℂ) ∈ disc 1 := by
    rw [disc, Metric.mem_ball, dist_zero_right]
    norm_num
  have heq0 : β (1 / 2 : ℂ) = 0 :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_disc 1) h0_disc hev hhalf_disc
  have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  exact hne (hinj hhalf_disc h0_disc (heq0.trans h0.symm))


theorem IsCurveGermParam.one_le_ord_of_mem_maxIdeal {m : ℕ} {C : SetGerm0 m} {β : ℂ → Cn m}
    (hβ : IsCurveGermParam C β) {f : HoloGerm m} (hf : f ∈ maxIdeal m) :
    (1 : ℕ∞) ≤ ord (f.repFn ∘ β) := by
  apply one_le_ordScalar_of_eq_zero
  change f.repFn (β 0) = 0
  rw [hβ.2.1, ← f.eval0_eq_repFn_zero]
  exact hf

theorem IsCurveGermParam.ord_lt_top_of_isolated_zero {m : ℕ} {Z C : SetGerm0 m} {β : ℂ → Cn m}
    (hβ : IsCurveGermParam C β) (hCZ : C ≤ Z) {f : HoloGerm m}
    (hiso : Z ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)}) :
    ord (f.repFn ∘ β) < ⊤ := by
  have hgerm := hβ.germ_eq
  obtain ⟨hdiff, h0, hinj, _, _, _, _, _⟩ := hβ
  have hβ_cont : ContinuousAt β 0 :=
    hdiff.continuousOn.continuousAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))
  have ht_β : Filter.Tendsto β (𝓝 (0 : ℂ)) (𝓝 (0 : Cn m)) := by
    simpa [h0] using hβ_cont.tendsto
  have hf_nhd : f.repDom ∈ 𝓝 (0 : Cn m) := f.isOpen_repDom.mem_nhds f.zero_mem_repDom
  have hpre_f : β ⁻¹' f.repDom ∈ 𝓝 (0 : ℂ) := ht_β hf_nhd
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hpre_f ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos)))
  have hcomp_diff : DifferentiableOn ℂ (f.repFn ∘ β) (disc r) := by
    intro t ht
    have ht_mem := hr_sub ht
    exact (f.differentiableOn_repFn (β t) ht_mem.1).comp t
      ((hdiff t ht_mem.2).mono fun _ hx => (hr_sub hx).2) fun _ hx => (hr_sub hx).1
  have hnc : ¬ ((f.repFn ∘ β) =ᶠ[𝓝 (0 : ℂ)] fun _ => (f.repFn ∘ β) 0) := by
    intro hev
    have hf0 : (f.repFn ∘ β) 0 = 0 := by
      have hf_max : f ∈ maxIdeal m := by
        apply mem_maxIdeal_of_singleton_le_inter_zeroGerm
        rw [hiso]
      dsimp [Function.comp_apply]
      rw [h0, ← f.eval0_eq_repFn_zero]
      exact hf_max
    have hev0 : (f.repFn ∘ β) =ᶠ[𝓝 (0 : ℂ)] 0 := hev.mono fun t ht => ht.trans hf0
    have hana : AnalyticOnNhd ℂ (f.repFn ∘ β) (disc r) := hcomp_diff.analyticOnNhd (isOpen_disc r)
    have hdisc_zero : ∀ t ∈ disc r, f.repFn (β t) = 0 := fun t ht =>
      hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_disc r) (zero_mem_disc.mpr hr_pos) hev0 ht
    have hle_sing : SetGerm.ofSet (β '' disc 1) ⊓ f.zeroGerm ≤ SetGerm.ofSet {(0 : Cn m)} := by
      rw [← hiso]
      exact inf_le_inf_right _ (hgerm.trans_le hCZ)
    rw [HoloGerm.zeroGerm, ← SetGerm.ofSet_inter, SetGerm.ofSet_le_iff] at hle_sing
    obtain ⟨U, hU_nhds, hU_imp⟩ := Filter.eventually_iff_exists_mem.mp hle_sing
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (ht_β hU_nhds)
        (Filter.inter_mem (Metric.ball_mem_nhds 0 hr_pos) (Metric.ball_mem_nhds 0 one_pos)))
    let t₀ : ℂ := ((r' / 2 : ℝ) : ℂ)
    have ht₀_ne : t₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr'_pos).ne'
    have ht₀_ball : t₀ ∈ Metric.ball (0 : ℂ) r' := by
      rw [Metric.mem_ball, dist_zero_right]
      simp only [t₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr'_pos)]
      linarith
    have ht₀_mem := hr'_sub ht₀_ball
    have hβt₀_0 : β t₀ = 0 := hU_imp (β t₀) ht₀_mem.1
      ⟨⟨t₀, ht₀_mem.2.2, rfl⟩, hdisc_zero t₀ ht₀_mem.2.1⟩
    exact ht₀_ne (hinj ht₀_mem.2.2 (zero_mem_disc.mpr one_pos) (hβt₀_0.trans h0.symm))
  exact ord_lt_top_of_holomorphic_nonconst hr_pos hcomp_diff hnc

end CurveGermParam

/-! ### 4. Holomorphic restriction `comapHolo` and quotient colength -/

section LinearRestriction

/-- Restriction `g ↦ g ∘ L : HoloGerm n →ₐ[ℂ] HoloGerm m` along any continuous `ℂ`-linear map
`L : Cn m →L[ℂ] Cn n`. -/
noncomputable def comapHolo {m n : ℕ} (L : Cn m →L[ℂ] Cn n) : HoloGerm n →ₐ[ℂ] HoloGerm m where
  toFun g := HoloGerm.ofHoloOn (g.repFn ∘ L) (g.isOpen_repDom.preimage L.continuous)
    (by simpa using g.zero_mem_repDom)
    (g.differentiableOn_repFn.comp L.differentiable.differentiableOn fun _ h => h)
  map_one' := by
    ext1
    apply Filter.Germ.coe_eq.mpr
    have h1 : (1 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] (1 : Cn n → ℂ) :=
      Filter.Germ.coe_eq.mp (1 : HoloGerm n).coe_repFn
    have ht : Filter.Tendsto L (𝓝 (0 : Cn m)) (𝓝 (0 : Cn n)) := by
      simpa using L.continuous.continuousAt (x := (0 : Cn m)) |>.tendsto
    exact (ht.eventually h1).mono fun w hw => hw
  map_mul' a b := by
    ext1
    change (↑((a * b).repFn ∘ L) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) =
      (↑(a.repFn ∘ L) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) *
      (↑(b.repFn ∘ L) : Filter.Germ (𝓝 (0 : Cn m)) ℂ)
    rw [← Filter.Germ.coe_mul]
    apply Filter.Germ.coe_eq.mpr
    have ht : Filter.Tendsto L (𝓝 (0 : Cn m)) (𝓝 (0 : Cn n)) := by
      simpa using L.continuous.continuousAt (x := (0 : Cn m)) |>.tendsto
    exact (ht.eventually (repFn_mul_eventuallyEq a b)).mono fun w hw => hw
  map_zero' := by
    ext1
    apply Filter.Germ.coe_eq.mpr
    have ht : Filter.Tendsto L (𝓝 (0 : Cn m)) (𝓝 (0 : Cn n)) := by
      simpa using L.continuous.continuousAt (x := (0 : Cn m)) |>.tendsto
    exact (ht.eventually (repFn_zero_eventuallyEq (m := n))).mono fun w hw => hw
  map_add' a b := by
    ext1
    change (↑((a + b).repFn ∘ L) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) =
      (↑(a.repFn ∘ L) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) +
      (↑(b.repFn ∘ L) : Filter.Germ (𝓝 (0 : Cn m)) ℂ)
    rw [← Filter.Germ.coe_add]
    apply Filter.Germ.coe_eq.mpr
    have ht : Filter.Tendsto L (𝓝 (0 : Cn m)) (𝓝 (0 : Cn n)) := by
      simpa using L.continuous.continuousAt (x := (0 : Cn m)) |>.tendsto
    exact (ht.eventually (repFn_add_eventuallyEq a b)).mono fun w hw => hw
  commutes' c := by
    ext1
    apply Filter.Germ.coe_eq.mpr
    have hc : (HoloGerm.constRingHom n c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c :=
      Filter.Germ.coe_eq.mp (HoloGerm.constRingHom n c).coe_repFn
    have ht : Filter.Tendsto L (𝓝 (0 : Cn m)) (𝓝 (0 : Cn n)) := by
      simpa using L.continuous.continuousAt (x := (0 : Cn m)) |>.tendsto
    exact (ht.eventually hc).mono fun w hw => hw

theorem comapHolo_repFn_eventuallyEq {m n : ℕ} (L : Cn m →L[ℂ] Cn n) (g : HoloGerm n) :
    (comapHolo L g).repFn =ᶠ[𝓝 (0 : Cn m)] g.repFn ∘ L :=
  HoloGerm.repFn_eventuallyEq_ofHoloOn (g.repFn ∘ L) (g.isOpen_repDom.preimage L.continuous)
    (by simpa using g.zero_mem_repDom)
    (g.differentiableOn_repFn.comp L.differentiable.differentiableOn fun _ h => h)

@[simp] theorem comapHolo_ofLinear {m n : ℕ} (L : Cn m →L[ℂ] Cn n) (ℓ : Cn n →ₗ[ℂ] ℂ) :
    comapHolo L (HoloGerm.ofLinear ℓ) = HoloGerm.ofLinear (ℓ.comp L.toLinearMap) := by
  ext1
  change (↑((HoloGerm.ofLinear ℓ).repFn ∘ L) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) =
    ↑(fun w : Cn m => (ℓ.comp L.toLinearMap) w)
  apply Filter.Germ.coe_eq.mpr
  have hℓ : (HoloGerm.ofLinear ℓ).repFn =ᶠ[𝓝 (0 : Cn n)] (fun z => ℓ z) :=
    HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
  have ht : Filter.Tendsto L (𝓝 (0 : Cn m)) (𝓝 (0 : Cn n)) := by
    simpa using L.continuous.continuousAt (x := (0 : Cn m)) |>.tendsto
  exact (ht.eventually hℓ).mono fun w hw => hw

/-- Restriction along a linear map with a continuous linear left inverse is surjective. -/
theorem comapHolo_surjective_of_leftInv {m n : ℕ} (ι : Cn m →L[ℂ] Cn n) (π : Cn n →L[ℂ] Cn m)
    (hπ : ∀ w : Cn m, π (ι w) = w) :
    Function.Surjective (comapHolo ι) := by
  intro h
  refine ⟨comapHolo π h, ?_⟩
  ext1
  rw [← h.coe_repFn]
  change (↑((comapHolo π h).repFn ∘ ι) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑h.repFn
  apply Filter.Germ.coe_eq.mpr
  have hrep : (comapHolo π h).repFn =ᶠ[𝓝 (0 : Cn n)] h.repFn ∘ π :=
    comapHolo_repFn_eventuallyEq π h
  have ht : Filter.Tendsto ι (𝓝 (0 : Cn m)) (𝓝 (0 : Cn n)) := by
    simpa using ι.continuous.continuousAt (x := (0 : Cn m)) |>.tendsto
  exact (ht.eventually hrep).mono fun w hw => by
    change (comapHolo π h).repFn (ι w) = h.repFn w
    rw [hw]
    simp [hπ w]

/-- Quotient isomorphism `O_n / (L ⊔ ker comapHolo) ≃ₗ[ℂ] O_m / Ideal.map comapHolo L` and
resulting colength equality (`Step 1` of `c87:aux:W6-length-step`). -/
theorem idealMult_sup_ker_eq_idealMult_map {m n : ℕ}
    (ι : Cn m →L[ℂ] Cn n) (π : Cn n →L[ℂ] Cn m) (hπ : ∀ w : Cn m, π (ι w) = w)
    (L : Ideal (HoloGerm n)) :
    idealMult (L ⊔ RingHom.ker (comapHolo ι).toRingHom) =
      idealMult (Ideal.map (comapHolo ι).toRingHom L) := by
  let f : HoloGerm n →ₐ[ℂ] HoloGerm m := comapHolo ι
  have hsurj : Function.Surjective f := comapHolo_surjective_of_leftInv ι π hπ
  let K := Ideal.map f.toRingHom L
  let T : HoloGerm n →ₗ[ℂ] (HoloGerm m ⧸ K) :=
    (K.restrictScalars ℂ).mkQ.comp f.toLinearMap
  have hT_surj : Function.Surjective T := (Submodule.mkQ_surjective _).comp hsurj
  have hT_ker : LinearMap.ker T = (L ⊔ RingHom.ker f.toRingHom).restrictScalars ℂ := by
    ext x
    rw [LinearMap.mem_ker]
    change (K.restrictScalars ℂ).mkQ (f x) = 0 ↔
      x ∈ (L ⊔ RingHom.ker f.toRingHom).restrictScalars ℂ
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem,
      Submodule.restrictScalars_mem]
    change f x ∈ Ideal.map f.toRingHom L ↔ x ∈ L ⊔ RingHom.ker f.toRingHom
    constructor
    · intro hfx
      obtain ⟨a, haL, hfa⟩ := (Ideal.mem_map_iff_of_surjective f.toRingHom hsurj).mp hfx
      have hker : x - a ∈ RingHom.ker f.toRingHom := by
        rw [RingHom.mem_ker, map_sub]
        exact sub_eq_zero.mpr hfa.symm
      have hadd : x = a + (x - a) := by abel
      rw [hadd]
      exact Submodule.add_mem_sup haL hker
    · intro hx
      obtain ⟨a, haL, b, hbker, rfl⟩ := Submodule.mem_sup.mp hx
      have hfb : f b = 0 := hbker
      rw [map_add, hfb, add_zero]
      exact Ideal.mem_map_of_mem f.toRingHom haL
  let hequiv : (HoloGerm n ⧸ (L ⊔ RingHom.ker f.toRingHom)) ≃ₗ[ℂ] (HoloGerm m ⧸ K) :=
    (Submodule.quotEquivOfEq _ _ hT_ker.symm).trans (LinearMap.quotKerEquivOfSurjective T hT_surj)
  unfold idealMult
  exact congrArg Cardinal.toENat hequiv.rank_eq

end LinearRestriction

/-! ### 5. Complete `0 sorry` proof of the length formula in dimensions `m = 0` and `m = 1` -/

section DimOneLengthFormula

/-- Any injective holomorphic function `g` on an open disc `disc δ` (`δ > 0`) has `deriv g 0 ≠ 0`. -/
theorem deriv_ne_zero_of_differentiableOn_injOn {δ : ℝ} (hδ : 0 < δ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (disc δ)) (hinj : Set.InjOn g (disc δ)) :
    deriv g 0 ≠ 0 := by
  let g₀ : ℂ → ℂ := fun z => g z - g 0
  have hg₀_diff : DifferentiableOn ℂ g₀ (disc δ) := hg.sub (differentiableOn_const (g 0))
  have hg₀_inj : Set.InjOn g₀ (disc δ) := fun x hx y hy h => hinj hx hy (sub_left_inj.mp h)
  have hg₀_0 : g₀ 0 = 0 := sub_self (g 0)
  have hderiv_eq : deriv g₀ 0 = deriv g 0 := by
    have hdg : DifferentiableAt ℂ g 0 :=
      (hg.differentiableAt ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ)))
    exact (hdg.hasDerivAt.sub_const (g 0)).deriv
  rw [← hderiv_eq]
  intro hderiv0
  have hana : AnalyticAt ℂ g₀ 0 :=
    (hg₀_diff.analyticOnNhd (isOpen_disc δ)) 0 (zero_mem_disc.mpr hδ)
  have hnot0 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g₀ z = 0 := by
    intro hev
    have hhalf_disc : ((δ / 2 : ℝ) : ℂ) ∈ disc δ := by
      rw [disc, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ)]
      linarith
    have hana_on : AnalyticOnNhd ℂ g₀ (disc δ) := hg₀_diff.analyticOnNhd (isOpen_disc δ)
    have hz := hana_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_disc δ) (zero_mem_disc.mpr hδ) hev hhalf_disc
    have hne : ((δ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hδ).ne'
    exact hne (hg₀_inj hhalf_disc (zero_mem_disc.mpr hδ) (hz.trans hg₀_0.symm))
  obtain ⟨k, h, hh_ana, hh0, hfact⟩ :=
    hana.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot0
  have hfact' : ∀ᶠ z in 𝓝 (0 : ℂ), g₀ z = z ^ k * h z :=
    hfact.mono fun z hz => by rw [hz, sub_zero, smul_eq_mul]
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hev0 : g₀ 0 = (0 : ℂ) ^ 0 * h 0 := hfact'.self_of_nhds
    rw [pow_zero, one_mul, hg₀_0] at hev0
    exact hh0 hev0.symm
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hlin : (fun z => z * h z) =ᶠ[𝓝 (0 : ℂ)] g₀ :=
      hfact'.mono fun z hz => by rw [hz, pow_one]
    have hd_prod : HasDerivAt (fun z => z * h z) (1 * h 0 + 0 * deriv h 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul hh_ana.differentiableAt.hasDerivAt
    have hd_g0 : deriv g₀ 0 = h 0 := by
      rw [← hlin.deriv_eq, hd_prod.deriv]
      ring
    exact hh0 (hd_g0 ▸ hderiv0)
  have hk2 : 2 ≤ k := by omega
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  -- a `k`-th root `c` of `h 0`
  obtain ⟨c, hc_pow⟩ := IsAlgClosed.exists_pow_nat_eq (h 0) (Nat.pos_of_ne_zero hk0)
  -- an analytic `k`-th root `u` of `q = h / h 0` near `0`
  let q : ℂ → ℂ := fun z => h z / h 0
  have hq_ana : AnalyticAt ℂ q 0 := hh_ana.div analyticAt_const hh0
  have hq0 : q 0 = 1 := div_self hh0
  have hslit1 : q 0 ∈ Complex.slitPlane := by rw [hq0]; exact Complex.one_mem_slitPlane
  let u : ℂ → ℂ := fun z => Complex.exp (Complex.log (q z) / (k : ℂ))
  have hu_ana : AnalyticAt ℂ u 0 :=
    ((hq_ana.clog hslit1).div analyticAt_const hk_ne).cexp'
  let ψ : ℂ → ℂ := fun z => (c * z) * u z
  have hψ_ana : AnalyticAt ℂ ψ 0 := (analyticAt_const.mul analyticAt_id).mul hu_ana
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_pow_nhd : ∀ᶠ z in 𝓝 (0 : ℂ), ψ z ^ k = g₀ z := by
    have hq_nhd : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ Complex.slitPlane :=
      hq_ana.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit1)
    filter_upwards [hfact', hq_nhd] with z hfz hqz
    have hq_ne : q z ≠ 0 := Complex.slitPlane_ne_zero hqz
    have hu_pow : u z ^ k = q z := by
      change Complex.exp (Complex.log (q z) / (k : ℂ)) ^ k = q z
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk_ne, Complex.exp_log hq_ne]
    calc
      ψ z ^ k = (c ^ k) * (z ^ k) * (u z ^ k) := by
        change ((c * z) * u z) ^ k = _
        rw [mul_pow, mul_pow]
      _ = h 0 * z ^ k * (h z / h 0) := by rw [hc_pow, hu_pow]
      _ = z ^ k * h z := by field_simp
      _ = g₀ z := hfz.symm
  have hψ_nc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = ψ 0 := by
    intro hev
    apply hnot0
    filter_upwards [hev, hψ_pow_nhd] with z hz hzk
    rw [← hzk, hz, hψ0, zero_pow hk0]
  have hmap : 𝓝 (ψ 0) ≤ Filter.map ψ (𝓝 0) :=
    hψ_ana.eventually_constant_or_nhds_le_map_nhds.resolve_left hψ_nc
  rw [hψ0] at hmap
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hψ_pow_nhd ((isOpen_disc δ).mem_nhds (zero_mem_disc.mpr hδ)))
  have himg : ψ '' Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) :=
    hmap (Filter.image_mem_map (Metric.ball_mem_nhds 0 hr_pos))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp himg
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (k : ℂ))
  have hζ_pow : ζ ^ k = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (k : ℂ)) ^ k = 1
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk_ne, Nat.cast_one, mul_one]
    exact Complex.exp_two_pi_mul_I
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ_pow hk0
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hdvd : k ∣ 1 := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hk0).mp h1
    have := Nat.dvd_one.mp hdvd
    omega
  let w₀ : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hw₀_ne : w₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε_pos).ne'
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [w₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
    linarith
  have hζw₀_ball : ζ * w₀ ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hζ_norm, one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using hw₀_ball
  obtain ⟨z₁, hz₁_r, hψz₁⟩ := hε_sub hw₀_ball
  obtain ⟨z₂, hz₂_r, hψz₂⟩ := hε_sub hζw₀_ball
  have hz₁_disc : z₁ ∈ disc δ := (hr_sub hz₁_r).2
  have hz₂_disc : z₂ ∈ disc δ := (hr_sub hz₂_r).2
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    have hψeq : ψ z₁ = ψ z₂ := by rw [heq]
    rw [hψz₁, hψz₂] at hψeq
    have : 1 * w₀ = ζ * w₀ := by rw [one_mul]; exact hψeq
    exact hζ_ne ((mul_right_cancel₀ hw₀_ne this).symm)
  have hg_eq : g₀ z₁ = g₀ z₂ := by
    rw [← (hr_sub hz₁_r).1, ← (hr_sub hz₂_r).1, hψz₁, hψz₂, mul_pow, hζ_pow, one_mul]
  exact hz_ne (hg₀_inj hz₁_disc hz₂_disc hg_eq)

/-- Canonical coordinate germ `z ↦ z₀` in `HoloGerm 1`. -/
noncomputable def zCoord1 : HoloGerm 1 :=
  HoloGerm.ofLinear (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).toLinearMap

theorem zCoord1_repFn_eventuallyEq :
    zCoord1.repFn =ᶠ[𝓝 (0 : Cn 1)] fun z : Cn 1 => (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)) z := by
  unfold zCoord1 HoloGerm.ofLinear
  exact HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _

theorem zCoord1_eval0 : zCoord1.eval0 = 0 := by
  show (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).toLinearMap 0 = 0
  exact map_zero _

/-- Cancellation of `zCoord1` in `HoloGerm 1`. -/
theorem zCoord1_mul_left_cancel {a b : HoloGerm 1} (h : zCoord1 * a = zCoord1 * b) :
    a = b := by
  let fromC : ℂ →L[ℂ] Cn 1 :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e (0 : Fin 1) : Cn 1)
  let toC : Cn 1 →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 1)
  have h_ft : ∀ z : Cn 1, fromC (toC z) = z := fun z => by
    apply Cn.ext; intro i; fin_cases i; simp [toC, fromC, Cn.e]
  have h_tf : ∀ t : ℂ, toC (fromC t) = t := fun t => by simp [toC, fromC, Cn.e]
  have hev_prod : (fun t : ℂ => t * a.repFn (fromC t)) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ => t * b.repFn (fromC t) := by
    have ht : Filter.Tendsto fromC (𝓝 (0 : ℂ)) (𝓝 (0 : Cn 1)) := by
      simpa using fromC.continuous.continuousAt (x := (0 : ℂ)) |>.tendsto
    have ha := ht.eventually (repFn_mul_eventuallyEq zCoord1 a)
    have hb := ht.eventually (repFn_mul_eventuallyEq zCoord1 b)
    have hrep : zCoord1.repFn ∘ fromC =ᶠ[𝓝 (0 : ℂ)] fun t => t := by
      exact (ht.eventually zCoord1_repFn_eventuallyEq).mono fun t ht => by
        simp only [Function.comp_apply]
        rw [ht]
        simp [fromC, Cn.e]
    have heq_rep : (zCoord1 * a).repFn =ᶠ[𝓝 (0 : Cn 1)] (zCoord1 * b).repFn := by
      apply Filter.Germ.coe_eq.mp
      rw [(zCoord1 * a).coe_repFn, (zCoord1 * b).coe_repFn, h]
    filter_upwards [ha, hb, hrep, ht.eventually heq_rep] with t h1 h2 h3 h4
    have h1' : (zCoord1 * a).repFn (fromC t) = zCoord1.repFn (fromC t) * a.repFn (fromC t) := h1
    have h2' : (zCoord1 * b).repFn (fromC t) = zCoord1.repFn (fromC t) * b.repFn (fromC t) := h2
    have h4' : (zCoord1 * a).repFn (fromC t) = (zCoord1 * b).repFn (fromC t) := h4
    have h3' : zCoord1.repFn (fromC t) = t := h3
    rw [h1', h2', h3'] at h4'
    exact h4'
  have hev_ne : (fun t : ℂ => a.repFn (fromC t)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun t : ℂ => b.repFn (fromC t) := by
    rw [Filter.eventuallyEq_iff_exists_mem] at hev_prod ⊢
    obtain ⟨U, hU, hUeq⟩ := hev_prod
    refine ⟨U ∩ {(0 : ℂ)}ᶜ, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
      fun t ht => ?_⟩
    exact mul_left_cancel₀ ht.2 (hUeq ht.1)
  have ha_cont : ContinuousAt (fun t : ℂ => a.repFn (fromC t)) 0 :=
    ContinuousAt.comp_of_eq (a.differentiableOn_repFn.continuousOn.continuousAt
      (a.isOpen_repDom.mem_nhds a.zero_mem_repDom)) fromC.continuous.continuousAt (map_zero fromC)
  have hb_cont : ContinuousAt (fun t : ℂ => b.repFn (fromC t)) 0 :=
    ContinuousAt.comp_of_eq (b.differentiableOn_repFn.continuousOn.continuousAt
      (b.isOpen_repDom.mem_nhds b.zero_mem_repDom)) fromC.continuous.continuousAt (map_zero fromC)
  have h0_eq : a.repFn (fromC 0) = b.repFn (fromC 0) := by
    have hta : Filter.Tendsto (fun t : ℂ => a.repFn (fromC t)) (𝓝[≠] (0 : ℂ))
        (𝓝 (a.repFn (fromC 0))) := ha_cont.continuousWithinAt.tendsto
    have htb : Filter.Tendsto (fun t : ℂ => b.repFn (fromC t)) (𝓝[≠] (0 : ℂ))
        (𝓝 (b.repFn (fromC 0))) := hb_cont.continuousWithinAt.tendsto
    exact tendsto_nhds_unique (hta.congr' hev_ne) htb
  have hev_all : (fun t : ℂ => a.repFn (fromC t)) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ => b.repFn (fromC t) := by
    obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp
      (eventually_nhdsWithin_iff.mp hev_ne)
    refine Filter.eventually_of_mem hU_nhds fun t ht => ?_
    by_cases ht0 : t = 0
    · subst ht0; exact h0_eq
    · exact hU_eq t ht ht0
  ext1
  rw [← a.coe_repFn, ← b.coe_repFn, Filter.Germ.coe_eq]
  have ht : Filter.Tendsto toC (𝓝 (0 : Cn 1)) (𝓝 (0 : ℂ)) := by
    simpa using toC.continuous.continuousAt (x := (0 : Cn 1)) |>.tendsto
  exact (ht.eventually hev_all).mono fun z hz => by simpa [h_ft z] using hz

/-- Unit-power factorization in `HoloGerm 1`: every nonzero `f ∈ O₁` equals `zCoord1 ^ r * u` for
some `r : ℕ` and unit `u : (HoloGerm 1)ˣ`, with `1 ≤ r ↔ f ∈ maxIdeal 1`. -/
theorem holoGerm_one_factorization {f : HoloGerm 1} (hf0 : f ≠ 0) :
    ∃ (r : ℕ) (u : (HoloGerm 1)ˣ), f = zCoord1 ^ r * (u : HoloGerm 1) ∧
      (1 ≤ r ↔ f ∈ maxIdeal 1) := by
  let toC : Cn 1 →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 1)
  let fromC : ℂ →L[ℂ] Cn 1 :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e (0 : Fin 1) : Cn 1)
  have h_ft : ∀ z : Cn 1, fromC (toC z) = z := fun z => by
    apply Cn.ext; intro i; fin_cases i; simp [toC, fromC, Cn.e]
  let g : ℂ → ℂ := fun w => f.repFn (fromC w)
  have hg_diff : DifferentiableOn ℂ g (fromC ⁻¹' f.repDom) :=
    f.differentiableOn_repFn.comp fromC.differentiable.differentiableOn (fun _ hw => hw)
  have hg_ana : AnalyticAt ℂ g 0 :=
    (hg_diff.analyticOnNhd (f.isOpen_repDom.preimage fromC.continuous)) 0
      (by simpa using f.zero_mem_repDom)
  have hg_ne0 : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), g w = 0 := by
    intro hev
    apply hf0
    ext1
    rw [← f.coe_repFn]
    apply Filter.Germ.coe_eq.mpr
    have ht : Filter.Tendsto toC (𝓝 (0 : Cn 1)) (𝓝 (0 : ℂ)) := by
      simpa using toC.continuous.continuousAt (x := (0 : Cn 1)) |>.tendsto
    refine (ht.eventually hev).mono fun z hz => ?_
    change f.repFn z = 0
    simpa [g, h_ft z] using hz
  obtain ⟨r, u_fn, hu_ana, hu0, hr_eq⟩ :=
    hg_ana.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hg_ne0
  obtain ⟨Vu, hVu_nhds, hu_ana_Vu⟩ := Filter.eventually_iff_exists_mem.mp hu_ana.eventually_analyticAt
  have hu_ne_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), u_fn w ≠ 0 := hu_ana.continuousAt.eventually_ne hu0
  obtain ⟨W, hW_sub, hWo, h0W⟩ := mem_nhds_iff.mp (Filter.inter_mem hVu_nhds hu_ne_nhds)
  have hu_diff : DifferentiableOn ℂ u_fn W := fun w hw =>
    (hu_ana_Vu w (hW_sub hw).1).differentiableAt.differentiableWithinAt
  have hu_ne_W : ∀ w ∈ W, u_fn w ≠ 0 := fun w hw => (hW_sub hw).2
  have hinv_diff : DifferentiableOn ℂ (fun w => (u_fn w)⁻¹) W := hu_diff.inv hu_ne_W
  let Wz : Set (Cn 1) := toC ⁻¹' W
  have hWzo : IsOpen Wz := hWo.preimage toC.continuous
  have h0Wz : (0 : Cn 1) ∈ Wz := by simpa [Wz] using h0W
  let u_germ : HoloGerm 1 := HoloGerm.ofHoloOn (fun z => u_fn (toC z)) hWzo h0Wz
    (hu_diff.comp toC.differentiable.differentiableOn fun _ hz => hz)
  let v_germ : HoloGerm 1 := HoloGerm.ofHoloOn (fun z => (u_fn (toC z))⁻¹) hWzo h0Wz
    (hinv_diff.comp toC.differentiable.differentiableOn fun _ hz => hz)
  have huv : u_germ * v_germ = 1 := by
    ext1
    change (↑(fun z => u_fn (toC z) * (u_fn (toC z))⁻¹) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ↑(fun _ : Cn 1 => (1 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact Filter.eventually_of_mem (hWzo.mem_nhds h0Wz) fun z hz =>
      mul_inv_cancel₀ (hu_ne_W (toC z) hz)
  let u_unit : (HoloGerm 1)ˣ := ⟨u_germ, v_germ, huv, mul_comm v_germ u_germ ▸ huv⟩
  have hf_eq : f = zCoord1 ^ r * (u_unit : HoloGerm 1) := by
    ext1
    rw [← f.coe_repFn]
    have hz_pow : ((zCoord1 ^ r : HoloGerm 1) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
        ↑(fun z : Cn 1 => (toC z) ^ r) := by
      have hz1 : (zCoord1 : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun z : Cn 1 => toC z) := rfl
      change ((zCoord1 : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) ^ r) = _
      rw [hz1]
      rfl
    change (↑f.repFn : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ((zCoord1 ^ r : HoloGerm 1) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) *
      (u_germ : Filter.Germ (𝓝 (0 : Cn 1)) ℂ)
    rw [hz_pow]
    change (↑f.repFn : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      (↑(fun z : Cn 1 => (toC z) ^ r) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) *
      (↑(fun z : Cn 1 => u_fn (toC z)) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ)
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    have ht : Filter.Tendsto toC (𝓝 (0 : Cn 1)) (𝓝 (0 : ℂ)) := by
      simpa using toC.continuous.continuousAt (x := (0 : Cn 1)) |>.tendsto
    refine (ht.eventually hr_eq).mono fun z hz => ?_
    change g (toC z) = (toC z - 0) ^ r • u_fn (toC z) at hz
    simpa [g, h_ft z, sub_zero, smul_eq_mul] using hz
  refine ⟨r, u_unit, hf_eq, ?_⟩
  rw [hf_eq, mem_maxIdeal_iff]
  have hmul : (zCoord1 ^ r * (u_unit : HoloGerm 1)).eval0 = zCoord1.eval0 ^ r * u_fn 0 := by
    show HoloGerm.eval0AlgHom 1 (zCoord1 ^ r * u_germ) = _
    rw [map_mul, map_pow]
    congr 1
  rw [hmul, zCoord1_eval0]
  cases r with
  | zero => simp [hu0]
  | succ k => simp

/-- Every `h ∈ HoloGerm 1` decomposes modulo `(zCoord1 ^ r)` as `∑_{i < r} c_i zCoord1^i + zCoord1^r * q`. -/
theorem holoGerm_one_taylor_remainder (r : ℕ) (h : HoloGerm 1) :
    ∃ (c : Fin r → ℂ) (q : HoloGerm 1),
      h = (∑ i : Fin r, c i • zCoord1 ^ i.val) + zCoord1 ^ r * q := by
  induction r generalizing h with
  | zero =>
    exact ⟨Fin.elim0, h, by simp⟩
  | succ r ih =>
    let c₀ : ℂ := h.eval0
    let h' : HoloGerm 1 := h - HoloGerm.constRingHom 1 c₀
    have hh' : h' ∈ maxIdeal 1 := by
      show HoloGerm.eval0AlgHom 1 (h - HoloGerm.constRingHom 1 c₀) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr rfl
    have hex_div : ∃ h₁ : HoloGerm 1, h' = zCoord1 * h₁ := by
      by_cases hh'0 : h' = 0
      · exact ⟨0, by simp [hh'0]⟩
      · obtain ⟨k, u, hk_eq, hk_mem⟩ := holoGerm_one_factorization hh'0
        have hk1 : 1 ≤ k := hk_mem.mpr hh'
        refine ⟨zCoord1 ^ (k - 1) * (u : HoloGerm 1), ?_⟩
        rw [hk_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
    obtain ⟨h₁, hh₁⟩ := hex_div
    obtain ⟨c', q', hq'⟩ := ih h₁
    let c : Fin (r + 1) → ℂ := Fin.cons c₀ c'
    refine ⟨c, q', ?_⟩
    have h_split : h = HoloGerm.constRingHom 1 c₀ + zCoord1 * h₁ := by
      rw [← hh₁]; simp [h', c₀]
    rw [h_split, hq', Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, Fin.val_succ]
    have hconst : c₀ • (1 : HoloGerm 1) = HoloGerm.constRingHom 1 c₀ := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [hconst, mul_add, Finset.mul_sum, add_assoc]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, pow_succ']
    · rw [pow_succ', mul_assoc]

private theorem holoGerm_one_poly_eq_zero_of_mul_pow :
    ∀ (r : ℕ) (c : Fin r → ℂ) (q : HoloGerm 1),
      (∑ i : Fin r, c i • zCoord1 ^ i.val) = zCoord1 ^ r * q → c = 0
  | 0, _, _, _ => by
    funext i; exact Fin.elim0 i
  | r + 1, c, q, h => by
    have hz0 : zCoord1.eval0 = 0 := zCoord1_eval0
    have hc0 : c 0 = 0 := by
      have hev := congrArg (HoloGerm.eval0AlgHom 1) h
      rw [map_sum, Fin.sum_univ_succ, map_mul, map_pow] at hev
      have hrest : ∑ x : Fin r, (HoloGerm.eval0AlgHom 1) (c x.succ • zCoord1 ^ x.succ.val) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Algebra.smul_def, map_mul, map_pow]
        change _ * zCoord1.eval0 ^ (x.val + 1) = 0
        rw [hz0, zero_pow (Nat.succ_ne_zero x.val), mul_zero]
      have hrhs : (HoloGerm.eval0AlgHom 1 zCoord1) ^ (r + 1) * HoloGerm.eval0AlgHom 1 q = 0 := by
        change zCoord1.eval0 ^ (r + 1) * q.eval0 = 0
        rw [hz0, zero_pow (Nat.succ_ne_zero r), zero_mul]
      rw [hrest, add_zero, hrhs] at hev
      simpa [Algebra.smul_def, HoloGerm.eval0AlgHom] using hev
    have hsplit : (∑ i : Fin (r + 1), c i • zCoord1 ^ i.val) =
        zCoord1 * ∑ j : Fin r, c j.succ • zCoord1 ^ j.val := by
      rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, pow_succ', Algebra.smul_def, Algebra.smul_def, mul_left_comm]
    have hrhs_split : zCoord1 ^ (r + 1) * q = zCoord1 * (zCoord1 ^ r * q) := by
      rw [pow_succ', mul_assoc]
    rw [hsplit, hrhs_split] at h
    have hcancel := zCoord1_mul_left_cancel h
    have ih := holoGerm_one_poly_eq_zero_of_mul_pow r (fun j => c j.succ) q hcancel
    funext i
    refine Fin.cases hc0 (fun j => congrFun ih j) i

/-- Colength of `(zCoord1 ^ r)` in `HoloGerm 1` equals `r`. -/
theorem idealMult_span_zCoord_pow (r : ℕ) :
    idealMult (Ideal.span ({zCoord1 ^ r} : Set (HoloGerm 1))) = (r : ℕ∞) := by
  let J : Ideal (HoloGerm 1) := Ideal.span ({zCoord1 ^ r} : Set (HoloGerm 1))
  let M : Submodule ℂ (HoloGerm 1) := J.restrictScalars ℂ
  let toQ : (Fin r → ℂ) →ₗ[ℂ] (HoloGerm 1 ⧸ M) :=
    { toFun := fun c => M.mkQ (∑ i : Fin r, c i • zCoord1 ^ i.val)
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun k a => by
        rw [RingHom.id_apply, ← LinearMap.map_smul, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hsurj : Function.Surjective toQ := by
    intro x
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective M x
    obtain ⟨c, q, rfl⟩ := holoGerm_one_taylor_remainder r h
    refine ⟨c, ?_⟩
    apply (Submodule.Quotient.eq M).mpr
    change (∑ i : Fin r, c i • zCoord1 ^ i.val) -
      ((∑ i : Fin r, c i • zCoord1 ^ i.val) + zCoord1 ^ r * q) ∈ J
    have hsub : (∑ i : Fin r, c i • zCoord1 ^ i.val) -
        ((∑ i : Fin r, c i • zCoord1 ^ i.val) + zCoord1 ^ r * q) = -(zCoord1 ^ r * q) := by ring
    rw [hsub]
    exact J.neg_mem (Ideal.mul_mem_right q J (Ideal.subset_span (Set.mem_singleton _)))
  have hinj : Function.Injective toQ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hmem : (∑ i : Fin r, c i • zCoord1 ^ i.val) ∈ J :=
      (Submodule.Quotient.mk_eq_zero M).mp hc
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    exact holoGerm_one_poly_eq_zero_of_mul_pow r c q hq
  let hequiv : (Fin r → ℂ) ≃ₗ[ℂ] (HoloGerm 1 ⧸ M) :=
    LinearEquiv.ofBijective toQ ⟨hinj, hsurj⟩
  rw [idealMult, ← (Submodule.Quotient.restrictScalarsEquiv ℂ J).rank_eq, ← hequiv.rank_eq,
    rank_fin_fun]
  simp

private theorem top_ne_singleton_zero_dimOne :
    (⊤ : SetGerm0 1) ≠ SetGerm.ofSet {(0 : Cn 1)} := by
  intro heq
  rw [← SetGerm.ofSet_univ, SetGerm.ofSet_eq_iff_nhd] at heq
  obtain ⟨U, hUo, h0U, hUeq⟩ := heq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds h0U)
  let z : Cn 1 := ((r / 2 : ℝ) : ℂ) • (Cn.e (0 : Fin 1) : Cn 1)
  have hz_ball : z ∈ Metric.ball (0 : Cn 1) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_pos), EuclideanSpace.norm_single, norm_one, mul_one]
    linarith
  have hz_mem : z ∈ Set.univ ∩ U := ⟨trivial, hr_sub hz_ball⟩
  rw [hUeq] at hz_mem
  have hz0 : z = 0 := hz_mem.1
  have h0_val : z 0 = 0 := by simp [hz0]
  simp [z, Cn.e] at h0_val
  linarith

private theorem isCurveGermParam_std_dimOne :
    IsCurveGermParam (⊤ : SetGerm0 1) (fun t : ℂ => t • (Cn.e (0 : Fin 1) : Cn 1)) := by
  let β : ℂ → Cn 1 := fun t => t • (Cn.e (0 : Fin 1) : Cn 1)
  have hdiff : DifferentiableOn ℂ β (disc 1) :=
    (differentiable_id.smul_const (Cn.e (0 : Fin 1) : Cn 1)).differentiableOn
  have hinj : Set.InjOn β (disc 1) := fun t₁ _ t₂ _ h => by
    have := congrArg (fun z : Cn 1 => z 0) h
    simpa [β, Cn.e] using this
  refine ⟨hdiff, zero_smul ℂ _, hinj, Set.univ, SetGerm.ofSet_univ, Set.subset_univ _,
    ⟨Metric.ball (0 : Cn 1) 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, ?_⟩,
    fun z => z 0, (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous.continuousOn, ?_⟩
  · rintro z ⟨_, hz⟩
    refine ⟨z 0, ?_, ?_⟩
    · rw [disc, Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (PiLp.norm_apply_le z (0 : Fin 1))
        (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    · apply Cn.ext; intro i; fin_cases i; simp [β, Cn.e]
  · intro t _; simp [β, Cn.e]

private theorem ord_comp_curveGermParam_dimOne {β : ℂ → Cn 1}
    (hβ : IsCurveGermParam (⊤ : SetGerm0 1) β) {f : HoloGerm 1} (hf0 : f ≠ 0)
    {r : ℕ} {u : (HoloGerm 1)ˣ} (hf_eq : f = zCoord1 ^ r * (u : HoloGerm 1)) :
    ord (f.repFn ∘ β) = (r : ℕ∞) := by
  let g : ℂ → ℂ := fun t => β t 0
  have hg_diff : DifferentiableOn ℂ g (disc 1) := fun t ht =>
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiableAt.comp_differentiableWithinAt t
      (hβ.1 t ht)
  have hg_inj : Set.InjOn g (disc 1) := fun t₁ ht₁ t₂ ht₂ h => by
    apply hβ.2.2.1 ht₁ ht₂
    apply Cn.ext; intro i; fin_cases i; exact h
  have hg_deriv : deriv g 0 ≠ 0 := deriv_ne_zero_of_differentiableOn_injOn one_pos hg_diff hg_inj
  have hg_ana : AnalyticAt ℂ g 0 :=
    (hg_diff.analyticOnNhd (isOpen_disc 1)) 0 (zero_mem_disc.mpr one_pos)
  have hg0 : g 0 = 0 := by simp [g, hβ.2.1]
  have hg_ne0 : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), g t = 0 := by
    intro hev
    have h0_disc : (0 : ℂ) ∈ disc 1 := zero_mem_disc.mpr one_pos
    have hhalf_disc : (1 / 2 : ℂ) ∈ disc 1 := by
      rw [disc, Metric.mem_ball, dist_zero_right]; norm_num
    have hana_on := hg_diff.analyticOnNhd (isOpen_disc 1)
    have hhalf0 := hana_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_disc 1) h0_disc hev hhalf_disc
    have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
    exact hne (hg_inj hhalf_disc h0_disc (hhalf0.trans hg0.symm))
  obtain ⟨m, h_g, hh_g_ana, hh_g0, hg_fact⟩ :=
    hg_ana.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hg_ne0
  have hm_eq : m = 1 := by
    have hm0 : m ≠ 0 := by
      rintro rfl
      have hself : g 0 = (0 - 0 : ℂ) ^ 0 • h_g 0 := hg_fact.self_of_nhds
      rw [pow_zero, one_smul, hg0] at hself
      exact hh_g0 hself.symm
    by_contra hm1
    have hm2 : 2 ≤ m := by omega
    have hderiv0 : deriv g 0 = 0 := by
      have hev : g =ᶠ[𝓝 (0 : ℂ)] fun t => t * (t ^ (m - 1) * h_g t) := by
        refine hg_fact.mono fun t ht => ?_
        have hm_split : t ^ m = t * t ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
        simpa [sub_zero, smul_eq_mul, hm_split, mul_assoc] using ht
      rw [hev.deriv_eq]
      have hprod : HasDerivAt (fun t : ℂ => t * (t ^ (m - 1) * h_g t))
          (1 * (0 ^ (m - 1) * h_g 0) + 0 * deriv (fun t : ℂ => t ^ (m - 1) * h_g t) 0) 0 :=
        (hasDerivAt_id' (0 : ℂ)).mul
          (((differentiable_id.pow (m - 1)).differentiableAt.mul hh_g_ana.differentiableAt).hasDerivAt)
      rw [hprod.deriv, zero_pow (by omega)]
      simp
    exact hg_deriv hderiv0
  subst hm_eq
  have hg_ev : (fun t : ℂ => g t) =ᶠ[𝓝 (0 : ℂ)] fun t => t * h_g t :=
    hg_fact.mono fun t ht => by simpa [sub_zero, pow_one, smul_eq_mul] using ht
  have ht_β : Filter.Tendsto β (𝓝 (0 : ℂ)) (𝓝 (0 : Cn 1)) := by
    have hcont := hβ.1.continuousOn.continuousAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))
    simpa [hβ.2.1] using hcont.tendsto
  have hf_rep : f.repFn =ᶠ[𝓝 (0 : Cn 1)] fun z : Cn 1 => (z 0) ^ r * (u : HoloGerm 1).repFn z := by
    have h1 : (↑f.repFn : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = f.1 := f.coe_repFn
    have h2 : f.1 = (zCoord1 ^ r * (u : HoloGerm 1)).1 := by rw [hf_eq]
    have hpow : ((zCoord1 ^ r : HoloGerm 1).1 : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
        ↑(fun z : Cn 1 => (z 0) ^ r) := by
      have hz1 : (zCoord1.1 : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun z : Cn 1 => z 0) := rfl
      change zCoord1.1 ^ r = _
      rw [hz1]; rfl
    have hmul := repFn_mul_eventuallyEq (zCoord1 ^ r) (u : HoloGerm 1)
    have hf_ev : f.repFn =ᶠ[𝓝 (0 : Cn 1)] (zCoord1 ^ r * (u : HoloGerm 1)).repFn := by
      apply Filter.Germ.coe_eq.mp
      rw [h1, h2, ← (zCoord1 ^ r * (u : HoloGerm 1)).coe_repFn]
    have hp_ev : (zCoord1 ^ r).repFn =ᶠ[𝓝 (0 : Cn 1)] fun z : Cn 1 => (z 0) ^ r := by
      apply Filter.Germ.coe_eq.mp
      rw [(zCoord1 ^ r).coe_repFn, hpow]
    filter_upwards [hf_ev, hmul, hp_ev] with z hz1 hz2 hz3
    rw [hz1, hz2, hz3]
  let w_fn : ℂ → ℂ := fun t => h_g t ^ r * (u : HoloGerm 1).repFn (β t)
  have hcomp_ev : (f.repFn ∘ β) =ᶠ[𝓝 (0 : ℂ)] fun t => t ^ r * w_fn t := by
    filter_upwards [ht_β.eventually hf_rep, hg_ev] with t ht1 ht2
    change f.repFn (β t) = t ^ r * (h_g t ^ r * (u : HoloGerm 1).repFn (β t))
    rw [ht1]
    change (g t) ^ r * (u : HoloGerm 1).repFn (β t) = _
    rw [ht2, mul_pow, mul_assoc]
  obtain ⟨Vh, hVh_nhds, hh_ana_Vh⟩ := Filter.eventually_iff_exists_mem.mp hh_g_ana.eventually_analyticAt
  have h_pre_u : β ⁻¹' (u : HoloGerm 1).repDom ∈ 𝓝 (0 : ℂ) :=
    ht_β ((u : HoloGerm 1).isOpen_repDom.mem_nhds (u : HoloGerm 1).zero_mem_repDom)
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hVh_nhds
      (Filter.inter_mem h_pre_u ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))))
  have hw_diff : DifferentiableOn ℂ w_fn (disc δ') := by
    intro t ht
    have hmem := hδ'_sub ht
    have h1 : DifferentiableAt ℂ (fun s => h_g s ^ r) t :=
      ((hh_ana_Vh t hmem.1).differentiableAt).pow r
    have h2 : DifferentiableWithinAt ℂ (fun s => (u : HoloGerm 1).repFn (β s)) (disc δ') t :=
      ((u : HoloGerm 1).differentiableOn_repFn (β t) hmem.2.1).comp t
        ((hβ.1 t hmem.2.2).mono fun _ hx => (hδ'_sub hx).2.2) fun _ hx => (hδ'_sub hx).2.1
    exact h1.differentiableWithinAt.mul h2
  have hu_ne0 : (u : HoloGerm 1).repFn 0 ≠ 0 := by
    rw [← (u : HoloGerm 1).eval0_eq_repFn_zero]
    exact (u.isUnit.map (HoloGerm.eval0AlgHom 1)).ne_zero
  have hw0 : w_fn 0 ≠ 0 := by
    dsimp [w_fn]
    rw [hβ.2.1]
    exact mul_ne_zero (pow_ne_zero r hh_g0) hu_ne0
  rw [ord_congr_complex hcomp_ev]
  exact ord_pow_mul_of_ne_zero (isOpen_disc δ') (zero_mem_disc.mpr hδ'_pos) hw_diff hw0 r

/-- Dimension `m = 0` case of `found:length-formula` (vacuous, `0 sorry`). -/
theorem lengthFormula_dim_zero_exist {J : Ideal (HoloGerm 0)}
    (hdim : (idealZeroGerm J).IsVarietyGerm 1) :
    ∃ (P : ℕ) (C : Fin P → SetGerm0 0) (β : Fin P → ℂ → Cn 0) (ℓ : Fin P → ℕ),
      1 ≤ P ∧
      Function.Injective C ∧
      Set.range C = (idealZeroGerm J).irredComponents ∧
      (∀ j : Fin P, (C j).IsVarietyGerm 1 ∧ IsCurveGermParam (C j) (β j)) ∧
      (∀ j : Fin P, 1 ≤ ℓ j) ∧
      ∀ f : HoloGerm 0,
        idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn 0)} →
        idealMult (J ⊔ Ideal.span {f}) =
          ∑ j : Fin P, ((ℓ j : ℕ∞) * ord (f.repFn ∘ β j)) := by
  exfalso
  have hle := hdim.le_ambient
  omega

/-- Dimension `m = 0` universal case of `found:length-formula` (vacuous, `0 sorry`). -/
theorem lengthFormula_dim_zero_univ {J : Ideal (HoloGerm 0)}
    (hdim : (idealZeroGerm J).IsVarietyGerm 1)
    {P : ℕ} (C : Fin P → SetGerm0 0) (β : Fin P → ℂ → Cn 0)
    (_ : Function.Injective C)
    (_ : Set.range C = (idealZeroGerm J).irredComponents)
    (_ : ∀ j : Fin P, IsCurveGermParam (C j) (β j)) :
    ∃ ℓ : Fin P → ℕ,
      (∀ j : Fin P, 1 ≤ ℓ j) ∧
      ∀ f : HoloGerm 0,
        idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn 0)} →
        idealMult (J ⊔ Ideal.span {f}) =
          ∑ j : Fin P, ((ℓ j : ℕ∞) * ord (f.repFn ∘ β j)) := by
  exfalso
  have hle := hdim.le_ambient
  omega

private theorem dimOne_J_eq_bot {J : Ideal (HoloGerm 1)}
    (hgen : ∃ g : Fin (1 - 1) → HoloGerm 1, J = Ideal.span (Set.range g)) :
    J = ⊥ := by
  obtain ⟨g, rfl⟩ := hgen
  haveI : IsEmpty (Fin (1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [Set.range_eq_empty, Ideal.span_empty]

private theorem dimOne_irredComponents_top :
    (⊤ : SetGerm0 1).irredComponents = {(⊤ : SetGerm0 1)} := by
  have hirr : (⊤ : SetGerm0 1).IsIrreducibleAnalyticGerm := by
    have hsub : (SetGerm.ofSet ((⊤ : Submodule ℂ (Cn 1)) : Set (Cn 1)) : SetGerm0 1) = ⊤ := by
      simp [SetGerm.ofSet_univ]
    rw [← hsub]
    exact SetGerm.isIrreducibleAnalyticGerm_submodule ⊤
  exact SetGerm.irredComponents_of_irreducible hirr

private theorem dimOne_formula_for_param {f : HoloGerm 1}
    (hiso : (⊤ : SetGerm0 1) ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn 1)})
    {β : ℂ → Cn 1} (hβ : IsCurveGermParam (⊤ : SetGerm0 1) β) :
    idealMult (⊥ ⊔ Ideal.span ({f} : Set (HoloGerm 1))) =
      ((1 : ℕ) : ℕ∞) * ord (f.repFn ∘ β) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    have htop0 : (0 : HoloGerm 1).zeroGerm = ⊤ := by
      rw [HoloGerm.zeroGerm, ← SetGerm.ofSet_univ, SetGerm.ofSet_eq_iff]
      exact repFn_zero_eventuallyEq.mono fun z hz => by simp [hz]
    rw [htop0, top_inf_eq] at hiso
    exact top_ne_singleton_zero_dimOne hiso
  obtain ⟨r, u, hf_eq, _⟩ := holoGerm_one_factorization hf0
  have hspan_eq : Ideal.span ({f} : Set (HoloGerm 1)) =
      Ideal.span ({zCoord1 ^ r} : Set (HoloGerm 1)) := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, hf_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_singleton_le_iff_mem]
      have hz_eq : zCoord1 ^ r = f * ((↑u⁻¹ : HoloGerm 1)) := by
        rw [hf_eq, mul_assoc, Units.mul_inv, mul_one]
      rw [hz_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  rw [bot_sup_eq, hspan_eq, idealMult_span_zCoord_pow r,
    ord_comp_curveGermParam_dimOne hβ hf0 hf_eq, Nat.cast_one, one_mul]

/-- Complete `0 sorry` proof of `found:length-formula` (existential form) in dimension `m = 1`. -/
theorem lengthFormula_dim_one_exist {J : Ideal (HoloGerm 1)}
    (hgen : ∃ g : Fin (1 - 1) → HoloGerm 1, J = Ideal.span (Set.range g))
    (_ : (idealZeroGerm J).IsVarietyGerm 1) :
    ∃ (P : ℕ) (C : Fin P → SetGerm0 1) (β : Fin P → ℂ → Cn 1) (ℓ : Fin P → ℕ),
      1 ≤ P ∧
      Function.Injective C ∧
      Set.range C = (idealZeroGerm J).irredComponents ∧
      (∀ j : Fin P, (C j).IsVarietyGerm 1 ∧ IsCurveGermParam (C j) (β j)) ∧
      (∀ j : Fin P, 1 ≤ ℓ j) ∧
      ∀ f : HoloGerm 1,
        idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn 1)} →
        idealMult (J ⊔ Ideal.span {f}) =
          ∑ j : Fin P, ((ℓ j : ℕ∞) * ord (f.repFn ∘ β j)) := by
  have hJ : J = ⊥ := dimOne_J_eq_bot hgen
  subst hJ
  have hZ : idealZeroGerm (⊥ : Ideal (HoloGerm 1)) = ⊤ := idealZeroGerm_bot 1
  rw [hZ]
  refine ⟨1, fun _ => ⊤, fun _ t => t • (Cn.e (0 : Fin 1) : Cn 1), fun _ => 1,
    le_rfl, fun a b _ => Subsingleton.elim a b, ?_, ?_, fun _ => le_rfl, ?_⟩
  · rw [dimOne_irredComponents_top]
    ext V; simp
  · intro _
    refine ⟨?_, isCurveGermParam_std_dimOne⟩
    have hgr := SetGerm.isVarietyGerm_gr (Gr.top 1)
    have htop_eq : (SetGerm.ofSet (Gr.top 1 : Set (Cn 1)) : SetGerm0 1) = ⊤ := rfl
    rwa [htop_eq] at hgr
  · intro f hiso
    simpa using dimOne_formula_for_param hiso isCurveGermParam_std_dimOne

/-- Complete `0 sorry` proof of `found:length-formula` (universal form) in dimension `m = 1`. -/
theorem lengthFormula_dim_one_univ {J : Ideal (HoloGerm 1)}
    (hgen : ∃ g : Fin (1 - 1) → HoloGerm 1, J = Ideal.span (Set.range g))
    (_ : (idealZeroGerm J).IsVarietyGerm 1)
    {P : ℕ} (C : Fin P → SetGerm0 1) (β : Fin P → ℂ → Cn 1)
    (hC_inj : Function.Injective C)
    (hC_range : Set.range C = (idealZeroGerm J).irredComponents)
    (hβ : ∀ j : Fin P, IsCurveGermParam (C j) (β j)) :
    ∃ ℓ : Fin P → ℕ,
      (∀ j : Fin P, 1 ≤ ℓ j) ∧
      ∀ f : HoloGerm 1,
        idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn 1)} →
        idealMult (J ⊔ Ideal.span {f}) =
          ∑ j : Fin P, ((ℓ j : ℕ∞) * ord (f.repFn ∘ β j)) := by
  have hJ : J = ⊥ := dimOne_J_eq_bot hgen
  subst hJ
  have hZ : idealZeroGerm (⊥ : Ideal (HoloGerm 1)) = ⊤ := idealZeroGerm_bot 1
  rw [hZ, dimOne_irredComponents_top] at hC_range
  have hC_top : ∀ j : Fin P, C j = ⊤ := fun j => by
    have hm : C j ∈ ({(⊤ : SetGerm0 1)} : Set (SetGerm0 1)) := hC_range ▸ ⟨j, rfl⟩
    exact Set.mem_singleton_iff.mp hm
  have htop_mem : (⊤ : SetGerm0 1) ∈ Set.range C := hC_range ▸ Set.mem_singleton ⊤
  obtain ⟨j₀, _⟩ := htop_mem
  have huniq : ∀ j : Fin P, j = j₀ := fun j => hC_inj ((hC_top j).trans (hC_top j₀).symm)
  haveI : Unique (Fin P) := ⟨⟨j₀⟩, huniq⟩
  refine ⟨fun _ => 1, fun _ => le_rfl, fun f hiso => ?_⟩
  rw [hZ] at hiso
  have hβ0 : IsCurveGermParam (⊤ : SetGerm0 1) (β j₀) := hC_top j₀ ▸ hβ j₀
  simpa [Unique.eq_default] using dimOne_formula_for_param hiso hβ0

end DimOneLengthFormula

end Catlin.Standard.AnalyticGeometry.LengthFormula
