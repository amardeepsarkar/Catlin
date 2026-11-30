import Mathlib
import Catlin.C84.W1a.Hclass
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Lem51
import Catlin.C84.W4b.Hcalculus
import Catlin.C84.W4b.KTaylor
import Catlin.Cited.ChainHolomorphic
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem hclassFn_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (0 : Cn n → ℂ) ∈ HclassFn μ t :=
  ⟨0, zero_mem_Hclass μ t, by funext z; simp [Poly.toFn, Poly.zeval]⟩

private theorem hclassFn_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (hg : g ∈ HclassFn μ t) :
    f + g ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨p + q, Hclass.add hp hq, ?_⟩
  funext z
  simp [Poly.toFn]

private theorem hclassFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) {μ : Fin n → ℝ} {t : ℝ}
    {F : ι → Cn n → ℂ} (hF : ∀ i ∈ s, F i ∈ HclassFn μ t) :
    (fun z => ∑ i ∈ s, F i z) ∈ HclassFn μ t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hclassFn_zero μ t
  | insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, F i z) = F a + fun z => ∑ i ∈ s, F i z := by
      funext z
      exact Finset.sum_insert ha
    rw [heq]
    exact hclassFn_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private theorem hclassFn_conj {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite) {t : ℝ}
    {f : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip t) :
    (fun z => conj (f z)) ∈ HclassFn Λ.recip t := by
  rw [← ((Hcalculus Λ hfin).2.1.2 t).2]
  exact ⟨f, hf, rfl⟩

private theorem conjugate_mem_HclassVF {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    {σ : ℝ} {Z : CVField n} (hZ : Z ∈ HclassVF Λ.recip σ) :
    Z.conjugate ∈ HclassVF Λ.recip σ := by
  intro k
  refine ⟨?_, ?_⟩
  · have hc : (fun z => conj (Z.coeffBar k z)) ∈ HclassFn Λ.recip (Λ.recip k - σ) :=
      hclassFn_conj Λ hfin (hZ k).2
    have heq : Z.conjugate.coeff k = fun z => conj (Z.coeffBar k z) := by
      funext z
      simp [CVField.conjugate, CVField.coeff, CVField.coeffBar]
    rwa [heq]
  · have hc : (fun z => conj (Z.coeff k z)) ∈ HclassFn Λ.recip (Λ.recip k - σ) :=
      hclassFn_conj Λ hfin (hZ k).1
    have heq : Z.conjugate.coeffBar k = fun z => conj (Z.coeff k z) := by
      funext z
      simp [CVField.conjugate, CVField.coeff, CVField.coeffBar]
    rwa [heq]

/-- [c84:aux:W4-K-fields] Pullback along `Φ ∈ 𝒦(Λ)` preserves pure-type homogeneous vector fields
in `ℋ^{\mathrm{vf}}(σ; Λ)` and their `(1,0)` or `(0,1)` type. -/
theorem KFields {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps Λ.recip)
    {σ : ℝ} {X : CVField n} (hX : X ∈ HclassVF Λ.recip σ) (hpure : X.IsPure) :
    CVField.pullback Φ X ∈ HclassVF Λ.recip σ ∧
    (X.IsHol → (CVField.pullback Φ X).IsHol) ∧
    (X.IsAntiHol → (CVField.pullback Φ X).IsAntiHol) := by
  let Ψ : Cn n → Cn n := kmapInvCn Φ
  -- Step 1: Ψ := Φ⁻¹ ∈ Kmaps Λ.recip and (dΦ(w))⁻¹ = dΨ(Φ(w))
  have step1 : Ψ ∈ Kmaps Λ.recip ∧ IsBiholomorphOn Φ Set.univ Set.univ ∧
      (∀ w : Cn n, Ψ (Φ w) = w) ∧ (∀ z : Cn n, Φ (Ψ z) = z) ∧
      (∀ w : Cn n, clmInv (fderiv ℂ Φ w) = fderiv ℂ Ψ (Φ w)) := by
    have hΦW : Φ ∈ (W2.CnWeight.ofWeight hfin).kmaps := by
      rwa [W2.CnWeight.kmaps_ofWeight hfin]
    obtain ⟨hBij, hΨW⟩ := (lem51 (W2.CnWeight.ofWeight hfin)).2 Φ hΦW
    have hΨ : Ψ ∈ Kmaps Λ.recip := by
      rwa [W2.CnWeight.kmaps_ofWeight hfin] at hΨW
    have hLeft : ∀ w : Cn n, Ψ (Φ w) = w := kmapInvCn_apply_self hBij
    have hRight : ∀ z : Cn n, Φ (Ψ z) = z := apply_kmapInvCn_self hBij
    have hΦ_diff : DifferentiableOn ℂ Φ Set.univ := (Kmaps.differentiable hΦ).differentiableOn
    have hΨ_diff : DifferentiableOn ℂ Ψ Set.univ := (Kmaps.differentiable hΨ).differentiableOn
    have hBi : IsBiholomorphOn Φ Set.univ Set.univ :=
      ⟨isOpen_univ, isOpen_univ, hΦ_diff, Set.mapsTo_univ Φ _,
        Ψ, hΨ_diff, Set.mapsTo_univ Ψ _, fun w _ => hLeft w, fun z _ => hRight z⟩
    refine ⟨hΨ, hBi, hLeft, hRight, fun w => ?_⟩
    exact (fderiv_inv_of_holomorphic_inv isOpen_univ isOpen_univ hΦ_diff hΨ_diff
      (Set.mapsTo_univ Φ _) (fun y _ => hLeft y) (fun z _ => hRight z) (Set.mem_univ w)).2
  -- Step 2: coordinate formula for Φ^* Z and weight of ∂_{z_j} Ψ_i · Z^j
  have step2 : ∀ ⦃Z : CVField n⦄, Z ∈ HclassVF Λ.recip σ → ∀ i : Fin n,
      (∀ w : Cn n, (CVField.pullback Φ Z).coeff i w =
        ∑ j : Fin n, dz j (fun z => Ψ z i) (Φ w) * Z.coeff j (Φ w)) ∧
      (∀ j : Fin n,
        dz j (fun z => Ψ z i) * Z.coeff j ∈ HclassFn Λ.recip (Λ.recip i - σ)) := by
    intro Z hZ i
    obtain ⟨hΨ, _, hLeft, hRight, _⟩ := step1
    have hcalc := Hcalculus Λ hfin
    refine ⟨fun w => ?_, fun j => ?_⟩
    · exact VField.pullback_coeff_of_inv isOpen_univ isOpen_univ
        (Kmaps.differentiable hΦ).differentiableOn (Kmaps.differentiable hΨ).differentiableOn
        (Set.mapsTo_univ Φ _) (fun y _ => hLeft y) (fun z _ => hRight z) Z.hol i (Set.mem_univ w)
    · obtain ⟨p, hp, _, hp_fn⟩ := hΨ.1 i
      have hΨi : (fun z => Ψ z i) ∈ HclassFn Λ.recip (Λ.recip i) := ⟨p, hp, hp_fn⟩
      have hdΨ : dz j (fun z => Ψ z i) ∈ HclassFn Λ.recip (Λ.recip i - Λ.recip j) :=
        ((hcalc.2.2.1 (Λ.recip i) j).2 (fun z => Ψ z i) hΨi).1
      have hprod := (hcalc.2.1.1 (Λ.recip i - Λ.recip j) (Λ.recip j - σ)).2
        (dz j (fun z => Ψ z i)) hdΨ (Z.coeff j) (hZ j).1
      have hwt : (Λ.recip i - Λ.recip j) + (Λ.recip j - σ) = Λ.recip i - σ := by ring
      rwa [hwt] at hprod
  -- Step 3: composition with Φ preserves HclassFn, and conjugate reduction for (0,1) fields
  have step3 : CVField.pullback Φ X ∈ HclassVF Λ.recip σ ∧
      (X.IsHol → (CVField.pullback Φ X).IsHol) ∧
      (X.IsAntiHol → (CVField.pullback Φ X).IsAntiHol) := by
    have hchain := (Cited.chainHolomorphic isOpen_univ isOpen_univ
      (Kmaps.differentiable hΦ).differentiableOn (Set.mapsTo_univ Φ _)).2 step1.2.1
    have hktaylor := (KTaylor Λ hfin hΦ).2.2.1
    have hhol_pb : ∀ Z : CVField n, Z.IsHol → (CVField.pullback Φ Z).IsHol :=
      fun Z hZ => (hchain.2.2.2.1 Z).2.1 hZ
    have hanti_pb : ∀ Z : CVField n, Z.IsAntiHol → (CVField.pullback Φ Z).IsAntiHol := by
      intro Z hZ
      have hZc : Z.conjugate.IsHol := hZ
      have hpb_conj : (CVField.pullback Φ Z.conjugate).IsHol := hhol_pb Z.conjugate hZc
      rw [(hchain.2.2.2.1 Z).1] at hpb_conj
      exact hpb_conj
    have hhol_vf : ∀ ⦃Z : CVField n⦄, Z ∈ HclassVF Λ.recip σ → Z.IsHol →
        CVField.pullback Φ Z ∈ HclassVF Λ.recip σ := by
      intro Z hZ hZhol i
      refine ⟨?_, ?_⟩
      · let g : Cn n → ℂ := fun z => ∑ j : Fin n, (dz j (fun y => Ψ y i) * Z.coeff j) z
        have hg : g ∈ HclassFn Λ.recip (Λ.recip i - σ) :=
          hclassFn_sum Finset.univ (F := fun j => dz j (fun y => Ψ y i) * Z.coeff j)
            fun j _ => (step2 hZ i).2 j
        have hgΦ : g ∘ Φ ∈ HclassFn Λ.recip (Λ.recip i - σ) :=
          hktaylor (Λ.recip i - σ) g hg
        have heq : (CVField.pullback Φ Z).coeff i = g ∘ Φ := by
          funext w
          exact (step2 hZ i).1 w
        rwa [heq]
      · have hpb_bar : (CVField.pullback Φ Z).bar = 0 := hhol_pb Z hZhol
        have heq : (CVField.pullback Φ Z).coeffBar i = 0 := by
          funext w
          simp [CVField.coeffBar, hpb_bar]
        rw [heq]
        exact hclassFn_zero Λ.recip (Λ.recip i - σ)
    refine ⟨?_, hhol_pb X, hanti_pb X⟩
    rcases hpure with hXhol | hXanti
    · exact hhol_vf hX hXhol
    · have hXc_mem : X.conjugate ∈ HclassVF Λ.recip σ := conjugate_mem_HclassVF Λ hfin hX
      have hXc_hol : X.conjugate.IsHol := hXanti
      have hpb_Xc : CVField.pullback Φ X.conjugate ∈ HclassVF Λ.recip σ :=
        hhol_vf hXc_mem hXc_hol
      have hpb_X : (CVField.pullback Φ X.conjugate).conjugate ∈ HclassVF Λ.recip σ :=
        conjugate_mem_HclassVF Λ hfin hpb_Xc
      have hconj_eq : (CVField.pullback Φ X.conjugate).conjugate = CVField.pullback Φ X := by
        rw [(hchain.2.2.2.1 X).1, CVField.conjugate_conjugate]
      rwa [hconj_eq] at hpb_X
  exact step3

end Catlin.C84.W4
