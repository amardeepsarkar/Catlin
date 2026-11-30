import Mathlib
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W1a.Truncation
import Catlin.C84.W1b.LetterWeights
import Catlin.C84.W1b.Prop32
import Catlin.C84.W1b.VclassCalculus
import Catlin.C84.W1c.HypT
import Catlin.C84.W1c.PiCalculus
import Catlin.C84.W2a.Normalized

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-trunc-lists] Values at `0` of truncated lists mixing `L̃_k, L̃̄_k` (`2 ≤ k ≤ v`) and
several truncated fields `Ỹ_a, Ỹ̄_a` (`Y_a ∈ 𝒯_{v+1}(ℬ_v)`): `(ℒ̃ ∂r̃_1)(0) = 0` when `∑_i σ_i ≠ 1`,
and `(ℒ̃ ∂r̃_1)(0) = (ℒ ∂r_1)(0)` when `∑_i σ_i = 1`. -/
theorem truncLists {n p v : ℕ} (hv : v < n) (Λ : Weight n)
    (hstd : IsStandardWeight p Λ)
    (hgamma : Λ.InGammaNV (v + 1))
    {U : Set (Cn n)} (B : BoundarySystem n U 0 p v)
    (hB : B ∈ AclassSystem U p v Λ)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    {q : ℕ} (V : Fin q → Set (Cn n)) (Y : Fin q → VField n)
    (hY : ∀ a : Fin q,
      IsOpen (V a) ∧ (0 : Cn n) ∈ V a ∧
      ContDiffOn ℝ ∞ (Y a) (V a) ∧
      B.toBoundaryData.SatisfiesTOn p v B.hn (V a) (Y a))
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (src : Fin ℓ → {k : Fin n // 1 ≤ k.val ∧ k.val < v} ⊕ Fin q)
    (useBar : Fin ℓ → Bool) :
    let X : Fin ℓ → CVField n := fun i =>
      let F : VField n := match src i with
        | Sum.inl k => B.L k.1
        | Sum.inr a => Y a
      if useBar i then CVField.ofBar F else CVField.ofHol F
    let Xtilde : Fin ℓ → CVField n := fun i =>
      let Ftilde : VField n := match src i with
        | Sum.inl k => (truncation Λ B.toBoundaryData).L k.1
        | Sum.inr a => piVF10 Λ.recip (Λ.recip ⟨v, hv⟩) (Y a)
      if useBar i then CVField.ofBar Ftilde else CVField.ofHol Ftilde
    let σ : Fin ℓ → ℝ := fun i =>
      match src i with
      | Sum.inl k => Λ.recip k.1
      | Sum.inr _ => Λ.recip ⟨v, hv⟩
    ((∑ i : Fin ℓ, σ i) ≠ 1 →
      evalListD (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩))
        (_root_.List.ofFn Xtilde) 0 = 0) ∧
    ((∑ i : Fin ℓ, σ i) = 1 →
      evalListD (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩))
        (_root_.List.ofFn Xtilde) 0 =
      evalListD (cplx B.r1) (_root_.List.ofFn X) 0) := by
  intro X Xtilde σ
  let _ := hgamma
  let _ := hC
  have hT : HypT Λ B :=
    HypT.of_three_le_of_mem_aclassSystem hstd.1 (by simpa using hstd.2.2) hB
  -- Step 1: Every letter X i lies in 𝒱(σ i; Λ) and has Π^{vf}_{σ i}(X i) = Xtilde i.
  have step1 : ∀ i : Fin ℓ,
      X i ∈ Vclass Λ.recip (σ i) ∧ piVF Λ.recip (σ i) (X i) = Xtilde i := by
    have hpiVF_ofHol : ∀ (w : ℝ) (Z : VField n),
        piVF Λ.recip w (CVField.ofHol Z) = CVField.ofHol (piVF10 Λ.recip w Z) := by
      intro w Z
      apply CVField.ext
      · rfl
      · funext z
        apply Cn.ext
        intro k
        have hcb : (CVField.ofHol Z).coeffBar k = 0 := by
          funext y
          simp [CVField.coeffBar]
        change conj (piFn Λ.recip (Λ.recip k - w) ((CVField.ofHol Z).coeffBar k) z) = 0
        rw [hcb]
        simp [piFn, pi_zero, Poly.toFn, Poly.zeval]
    have hpiVF_ofBar : ∀ (w : ℝ) {Z : VField n},
        Z ∈ Vclass10 Λ.recip w →
        piVF Λ.recip w (CVField.ofBar Z) = CVField.ofBar (piVF10 Λ.recip w Z) := by
      intro w Z hZ
      have hhol : CVField.ofHol Z ∈ Vclass Λ.recip w := ofHol_mem_Vclass_iff.mpr hZ
      have hsm : CVFieldSmoothNear (CVField.ofHol Z) 0 := Vclass.cvfieldSmoothNear hhol
      have hconj := ((C84.pi.calculus hT.isFinite).2.2.2.1 w (CVField.ofHol Z)).2.1 hsm
      rw [← CVField.conjugate_ofHol Z, hconj, hpiVF_ofHol w Z]
      rfl
    intro i
    dsimp only [X, Xtilde, σ]
    cases hsrc : src i with
    | inl k =>
      have hLW := (letterWeights Λ B hT.hypWv).2 k.1 k.2.1 k.2.2
      have hV10 : B.L k.1 ∈ Vclass10 Λ.recip (Λ.recip k.1) :=
        ofHol_mem_Vclass_iff.mp hLW.1
      have htilde_eq : (truncation Λ B.toBoundaryData).L k.1 =
          piVF10 Λ.recip (Λ.recip k.1) (B.L k.1) := rfl
      cases useBar i
      · simp only [Bool.false_eq_true, ↓reduceIte, htilde_eq]
        exact ⟨hLW.1, hpiVF_ofHol (Λ.recip k.1) (B.L k.1)⟩
      · simp only [↓reduceIte, htilde_eq]
        exact ⟨hLW.2, hpiVF_ofBar (Λ.recip k.1) hV10⟩
    | inr a =>
      let g : GermConvention n U 0 :=
        { nhd := U ∩ V a
          field := Y a
          isOpen_nhd := B.isOpen_ambient.inter (hY a).1
          mem_nhd := ⟨B.hz₀, (hY a).2.1⟩
          nhd_subset := Set.inter_subset_left
          smooth_field := (hY a).2.2.1.mono Set.inter_subset_right }
      have hg : B.toBoundaryData.IsSectionT U p v B.hn 0 g :=
        (hY a).2.2.2.mono Set.inter_subset_right
      have hV10 : Y a ∈ Vclass10 Λ.recip (Λ.recip ⟨v, hv⟩) :=
        (prop32 Λ B hv hT.hypWv g hg).2
      have hhol : CVField.ofHol (Y a) ∈ Vclass Λ.recip (Λ.recip ⟨v, hv⟩) :=
        ofHol_mem_Vclass_iff.mpr hV10
      have hbar : CVField.ofBar (Y a) ∈ Vclass Λ.recip (Λ.recip ⟨v, hv⟩) :=
        ((Vclass.calculus Λ).1.2.2.2.2.1 (Λ.recip ⟨v, hv⟩)).2.2.2.1 (CVField.ofHol (Y a)) hhol
      cases useBar i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hhol, hpiVF_ofHol (Λ.recip ⟨v, hv⟩) (Y a)⟩
      · simp only [↓reduceIte]
        exact ⟨hbar, hpiVF_ofBar (Λ.recip ⟨v, hv⟩) hV10⟩
  -- Step 2: By weighted Taylor truncation compatibility on lists (pi.calculus),
  -- evalListD (cplx r̃₁) (List.ofFn Xtilde) = Π_{1 - ∑ σ_i}(evalListD (cplx B.r1) (List.ofFn X)).
  have step2 :
      evalListD (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩))
          (_root_.List.ofFn Xtilde) =
        piFn Λ.recip (1 - ∑ i : Fin ℓ, σ i)
          (evalListD (cplx B.r1) (_root_.List.ofFn X)) := by
    have hr1_eq : cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩) =
        piFn Λ.recip 1 (cplx B.r1) := by
      have hre := ((C84.pi.calculus hT.isFinite).1.2.2.1 1 hT.r1_mem_one.1).2.1
      have hcplx : (cplx fun z => (cplx B.r1 z).re) = cplx B.r1 := by
        funext z
        simp [cplx]
      rw [hcplx] at hre
      have hr1T : cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩) =
          cplx fun z => (piFn Λ.recip 1 (cplx B.r1) z).re := by
        funext z
        simp [truncation_r, hT.truncFunR_zero_eq, cplx]
      exact hr1T.trans hre.symm
    let Ls := _root_.List.ofFn X
    have hlen : Ls.length = ℓ := by simp [Ls]
    have hLs2 : 2 ≤ Ls.length := by
      rw [hlen]
      exact hℓ
    let w : Fin Ls.length → ℝ := fun i => σ (i.cast hlen)
    have hLs_V : ∀ i : Fin Ls.length, Ls.get i ∈ Vclass Λ.recip (w i) := by
      intro i
      have hget : Ls.get i = X (i.cast hlen) := by
        simp [Ls]
        rfl
      rw [hget]
      exact (step1 (i.cast hlen)).1
    have hcalc := (C84.pi.calculus hT.isFinite).2.2.2.2.2.2 Ls w hLs2 hLs_V hT.r1_mem_one
    have hofFn : (_root_.List.ofFn fun i : Fin Ls.length =>
        piVF Λ.recip (w i) (Ls.get i)) = _root_.List.ofFn Xtilde := by
      refine _root_.List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      have hiℓ : i < ℓ := by simpa using h₂
      have hiLs : i < Ls.length := by simpa [hlen] using hiℓ
      have hget : Ls.get ⟨i, hiLs⟩ = X ⟨i, hiℓ⟩ := by
        rw [_root_.List.get_eq_getElem]
        simp [Ls]
      have hw : w ⟨i, hiLs⟩ = σ ⟨i, hiℓ⟩ := rfl
      rw [_root_.List.getElem_ofFn, _root_.List.getElem_ofFn, hget, hw]
      exact (step1 ⟨i, hiℓ⟩).2
    have hsum : (∑ i : Fin Ls.length, w i) = ∑ i : Fin ℓ, σ i :=
      Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ => rfl
    rw [hr1_eq, ← hofFn, ← hsum]
    exact hcalc.symm
  -- Step 3: Evaluate Π_{1 - c}(f) at 0 for c ≠ 1 and c = 1 (cf. Prop. 4.3).
  have step3 : ∀ (c : ℝ) (f : Cn n → ℂ),
      (c ≠ 1 → piFn Λ.recip (1 - c) f 0 = 0) ∧
      (c = 1 → piFn Λ.recip (1 - c) f 0 = f 0) := by
    have hcalc := (C84.pi.calculus hT.isFinite).1
    intro c f
    refine ⟨fun hc => hcalc.2.2.2.2.2.2.1 f (sub_ne_zero.mpr hc.symm), fun hc => ?_⟩
    rw [hc, sub_self]
    unfold piFn
    rw [hcalc.2.2.2.2.2.1 f, Poly.toFn_C]
  rw [step2]
  exact step3 (∑ i : Fin ℓ, σ i) (evalListD (cplx B.r1) (_root_.List.ofFn X))

end Catlin.C84.W4
