import Mathlib
import Catlin.C84.W1a.Conventions
import Catlin.C84.W1a.List
import Catlin.C84.W4d.Model10

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W4

section SliceHelpers

open scoped ComplexConjugate

private def sliceLinLM {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n) : Cn m →ₗ[ℂ] Cn n where
  toFun u := Cn.mk fun k : Fin n => Sum.elim (fun i => u i) (fun _ => 0) (e.symm k)
  map_add' u v := by
    apply Cn.ext
    intro k
    rw [PiLp.add_apply]
    change Sum.elim (fun i => (u + v) i) (fun _ => 0) (e.symm k) =
      Sum.elim (fun i => u i) (fun _ => 0) (e.symm k) +
      Sum.elim (fun i => v i) (fun _ => 0) (e.symm k)
    rcases hk : e.symm k with i | j <;> simp [PiLp.add_apply]
  map_smul' c u := by
    apply Cn.ext
    intro k
    simp only [RingHom.id_apply, PiLp.smul_apply]
    change Sum.elim (fun i => (c • u) i) (fun _ => 0) (e.symm k) =
      c • Sum.elim (fun i => u i) (fun _ => 0) (e.symm k)
    rcases hk : e.symm k with i | j <;> simp [PiLp.smul_apply]

private noncomputable def sliceLinCLM {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n) :
    Cn m →L[ℂ] Cn n :=
  (sliceLinLM e).toContinuousLinearMap

private theorem sliceLinCLM_e {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n) (i : Fin m) :
    sliceLinCLM e (Cn.e i) = Cn.e (e (Sum.inl i)) := by
  apply Cn.ext
  intro k
  change Sum.elim (fun a => (Cn.e i : Cn m) a) (fun _ => 0) (e.symm k) =
    (Cn.e (e (Sum.inl i)) : Cn n) k
  rw [Cn.e_apply]
  rcases hk : e.symm k with a | b
  · simp only [Sum.elim_inl]
    rw [Cn.e_apply]
    have hiff : a = i ↔ k = e (Sum.inl i) := by
      constructor
      · intro h
        subst h
        exact (e.apply_symm_apply k).symm.trans (congrArg e hk)
      · intro h
        subst h
        simp at hk
        exact hk.symm
    simp [hiff]
  · simp only [Sum.elim_inr]
    have hne : k ≠ e (Sum.inl i) := by
      intro h
      subst h
      simp at hk
    simp [hne]

private def sliceEmbedFun {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n) (θ : Cn l) :
    Cn m → Cn n := fun u =>
  Cn.mk fun k : Fin n => Sum.elim (fun i => u i) (fun j => θ j) (e.symm k)

private def sliceOffset {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n) (θ : Cn l) : Cn n :=
  Cn.mk fun k : Fin n => Sum.elim (fun _ => 0) (fun j => θ j) (e.symm k)

private theorem sliceEmbedFun_eq {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n) (θ : Cn l)
    (u : Cn m) :
    sliceEmbedFun e θ u = sliceLinCLM e u + sliceOffset e θ := by
  apply Cn.ext
  intro k
  rw [PiLp.add_apply]
  change Sum.elim (fun i => u i) (fun j => θ j) (e.symm k) =
    Sum.elim (fun i => u i) (fun _ => 0) (e.symm k) +
    Sum.elim (fun _ => 0) (fun j => θ j) (e.symm k)
  rcases hk : e.symm k with i | j <;> simp

private theorem hasFDerivAt_sliceEmbedFun {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    (θ : Cn l) (u : Cn m) :
    HasFDerivAt (sliceEmbedFun e θ) (sliceLinCLM e) u := by
  have heq : sliceEmbedFun e θ = fun v => sliceLinCLM e v + sliceOffset e θ :=
    funext (sliceEmbedFun_eq e θ)
  rw [heq]
  exact (sliceLinCLM e).hasFDerivAt.add_const (sliceOffset e θ)

private theorem differentiableAt_sliceEmbedFun {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    (θ : Cn l) (u : Cn m) :
    DifferentiableAt ℂ (sliceEmbedFun e θ) u :=
  (hasFDerivAt_sliceEmbedFun e θ u).differentiableAt

private theorem fderiv_sliceEmbedFun {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    (θ : Cn l) (u : Cn m) :
    fderiv ℂ (sliceEmbedFun e θ) u = sliceLinCLM e :=
  (hasFDerivAt_sliceEmbedFun e θ u).fderiv

private theorem continuous_sliceEmbedFun {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    (θ : Cn l) :
    Continuous (sliceEmbedFun e θ) :=
  continuous_iff_continuousAt.mpr fun u => (differentiableAt_sliceEmbedFun e θ u).continuousAt

private theorem sliceLinCLM_sliceVF {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    {V : Set (Cn n)} (θ : Cn l) {L : VField n}
    (htan : IsTangentToSlices (Set.range (fun b : Fin l => e (Sum.inr b))) V L)
    {u : Cn m} (hu : sliceEmbedFun e θ u ∈ V) :
    sliceLinCLM e (Cn.mk fun i : Fin m => L (sliceEmbedFun e θ u) (e (Sum.inl i))) =
      L (sliceEmbedFun e θ u) := by
  apply Cn.ext
  intro k
  change Sum.elim (fun i => L (sliceEmbedFun e θ u) (e (Sum.inl i))) (fun _ => 0) (e.symm k) =
    L (sliceEmbedFun e θ u) k
  rcases hk : e.symm k with i | b
  · simp only [Sum.elim_inl]
    have hek : e (Sum.inl i) = k := by
      calc e (Sum.inl i) = e (e.symm k) := congrArg e hk.symm
        _ = k := e.apply_symm_apply k
    rw [hek]
  · simp only [Sum.elim_inr]
    have hek : e (Sum.inr b) = k := by
      calc e (Sum.inr b) = e (e.symm k) := congrArg e hk.symm
        _ = k := e.apply_symm_apply k
    have hkJ : k ∈ Set.range (fun b' : Fin l => e (Sum.inr b')) := ⟨b, hek⟩
    exact (htan k hkJ (sliceEmbedFun e θ u) hu).symm

private theorem bracket_smoothOn {n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {X Y : CVField n} (hX : X.SmoothOn V) (hY : Y.SmoothOn V) :
    (X.bracket Y).SmoothOn V := by
  have hXc : X.conjugate.SmoothOn V := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn V := ⟨hY.2, hY.1⟩
  constructor
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hX.apply_contDiffOn hV ((VField.contDiffOn_iff_coeff Y.hol V).mp hY.1 k)).sub
      (hY.apply_contDiffOn hV ((VField.contDiffOn_iff_coeff X.hol V).mp hX.1 k))
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hXc.apply_contDiffOn hV ((VField.contDiffOn_iff_coeff Y.bar V).mp hY.2 k)).sub
      (hYc.apply_contDiffOn hV ((VField.contDiffOn_iff_coeff X.bar V).mp hX.2 k))

private theorem leviAt_contDiffOn {n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f V)
    {A B : VField n} (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B V) :
    ContDiffOn ℝ ∞ (fun z => leviAt f z (A z) (B z)) V := by
  have hA' := (VField.contDiffOn_iff_coeff A V).mp hA
  have hB' := (VField.contDiffOn_iff_coeff B V).mp hB
  change ContDiffOn ℝ ∞
    (fun z => ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) z * A.coeff j z * conj (B.coeff k z)) V
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ?_
  have hdz : ContDiffOn ℝ ∞ (dz j (dzbar k f)) V := (hf.dzbar hV k).dz hV j
  have hconj : ContDiffOn ℝ ∞ (fun z => conj (B.coeff k z)) V :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn (hB' k)
  exact (hdz.mul (hA' j)).mul hconj

private theorem ddbar_contDiffOn {n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f V)
    {X Y : CVField n} (hX : X.SmoothOn V) (hY : Y.SmoothOn V) :
    ContDiffOn ℝ ∞ (CVField.ddbar f X Y) V :=
  (leviAt_contDiffOn hV hf hX.1 hY.2).sub (leviAt_contDiffOn hV hf hY.1 hX.2)

private theorem evalListD_contDiffOn {n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f V)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn V) :
    ContDiffOn ℝ ∞ (evalListD f Ls) V := by
  induction Ls with
  | nil => exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · have hbr : (L.bracket M).SmoothOn V :=
          bracket_smoothOn hV (hLs L (by simp)) (hLs M (by simp))
        have hhol := (VField.contDiffOn_iff_coeff (L.bracket M).hol V).mp hbr.1
        change ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n, dz k f z * (L.bracket M).hol z k) V
        exact ContDiffOn.sum fun k _ => (hf.dz hV k).mul (hhol k)
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [evalListD_cons_of_two_le f L hlen]
        exact (hLs L (by simp)).apply_contDiffOn hV
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

private theorem evalListDdbar_contDiffOn {n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f V)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn V) :
    ContDiffOn ℝ ∞ (evalListDdbar f Ls) V := by
  induction Ls with
  | nil => exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · exact ddbar_contDiffOn hV hf (hLs L (by simp)) (hLs M (by simp))
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [evalListDdbar_cons_of_two_le f L hlen]
        exact (hLs L (by simp)).apply_contDiffOn hV
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

private def slicePairLM {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n) :
    ((Fin m → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) where
  toFun p :=
    (fun a : Fin n => Sum.elim (fun i => p.1 i) (fun _ => 0) (e.symm a),
     fun a : Fin n => Sum.elim (fun i => p.2 i) (fun _ => 0) (e.symm a))
  map_add' p q := by
    apply Prod.ext <;> funext a <;> rcases hk : e.symm a with i | j <;> simp [hk]
  map_smul' c p := by
    apply Prod.ext <;> funext a <;> rcases hk : e.symm a with i | j <;> simp [hk]

end SliceHelpers

/-- [c84:aux:W4-slice] Slice restriction `ι_θ : ℂ^I → ℂⁿ` along a coordinate partition
`I ⊔ J = {1, …, n}` commutes with action on functions, pure types, conjugation, Lie brackets,
`∂f`, `∂∂̄f`, list evaluations, and pointwise linear independence for fields tangent to `J`-slices. -/
theorem slice {n m l : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    {V : Set (Cn n)} (hV : IsOpen V) (θ : Cn l) :
    let J : Set (Fin n) := Set.range (fun b : Fin l => e (Sum.inr b))
    let ι : Cn m → Cn n := fun u =>
      Cn.mk fun k : Fin n =>
        match e.symm k with
        | Sum.inl i => u i
        | Sum.inr j => θ j
    let sliceVF : VField n → VField m := fun L u =>
      Cn.mk fun i : Fin m => L (ι u) (e (Sum.inl i))
    let sliceCVF : CVField n → CVField m := fun Z =>
      ⟨sliceVF Z.hol, sliceVF Z.bar⟩
    let IsTangentCVF : CVField n → Prop := fun Z =>
      IsTangentToSlices J V Z.hol ∧ IsTangentToSlices J V Z.bar
    (∀ (X : CVField n), X.SmoothOn V → IsTangentCVF X →
      ((X.IsHol → (sliceCVF X).IsHol) ∧
        (X.IsAntiHol → (sliceCVF X).IsAntiHol) ∧
        sliceCVF X.conjugate = (sliceCVF X).conjugate) ∧
      ∀ (f : Cn n → ℂ), ContDiffOn ℝ ∞ f V →
        ∀ u ∈ ι ⁻¹' V, X.apply f (ι u) = (sliceCVF X).apply (f ∘ ι) u) ∧
    (∀ (X Y : CVField n),
      X.SmoothOn V → Y.SmoothOn V → IsTangentCVF X → IsTangentCVF Y →
      IsTangentCVF (X.bracket Y) ∧
      ∀ u ∈ ι ⁻¹' V,
        (sliceCVF (X.bracket Y)).hol u = ((sliceCVF X).bracket (sliceCVF Y)).hol u ∧
        (sliceCVF (X.bracket Y)).bar u = ((sliceCVF X).bracket (sliceCVF Y)).bar u) ∧
    (∀ (X Y : CVField n) (f : Cn n → ℂ),
      X.SmoothOn V → Y.SmoothOn V → IsTangentCVF X → IsTangentCVF Y →
      ContDiffOn ℝ ∞ f V →
      ∀ u ∈ ι ⁻¹' V,
        CVField.d f X (ι u) = CVField.d (f ∘ ι) (sliceCVF X) u ∧
        CVField.ddbar f X Y (ι u) = CVField.ddbar (f ∘ ι) (sliceCVF X) (sliceCVF Y) u) ∧
    (∀ (Ls : _root_.List (CVField n)) (f : Cn n → ℂ),
      (∀ L ∈ Ls, L.SmoothOn V ∧ L.IsPure ∧ IsTangentCVF L) →
      ContDiffOn ℝ ∞ f V →
      ∀ u ∈ ι ⁻¹' V,
        evalListD f Ls (ι u) = evalListD (f ∘ ι) (Ls.map sliceCVF) u ∧
        evalListDdbar f Ls (ι u) = evalListDdbar (f ∘ ι) (Ls.map sliceCVF) u) ∧
    ((∀ (k : ℕ) (L : Fin k → VField n) (u : Cn m),
        ι u ∈ V →
        (∀ r : Fin k, IsTangentToSlices J V (L r)) →
        LinearIndependent ℂ (fun r : Fin k => L r (ι u)) →
        LinearIndependent ℂ (fun r : Fin k => sliceVF (L r) u)) ∧
      (∀ (k : ℕ) (Z : Fin k → CVField n) (u : Cn m),
        ι u ∈ V →
        (∀ r : Fin k, IsTangentCVF (Z r)) →
        LinearIndependent ℂ
          (fun r : Fin k =>
            (fun a : Fin n => (Z r).coeff a (ι u), fun a : Fin n => (Z r).coeffBar a (ι u))) →
        LinearIndependent ℂ
          (fun r : Fin k =>
            (fun i : Fin m => (sliceCVF (Z r)).coeff i u,
              fun i : Fin m => (sliceCVF (Z r)).coeffBar i u)))) := by
  intro J ι sliceVF sliceCVF IsTangentCVF
  have hι_eq : ι = sliceEmbedFun e θ := by
    funext u
    apply Cn.ext
    intro k
    dsimp only [ι, sliceEmbedFun]
    cases e.symm k <;> rfl
  have hι_diff : ∀ u, DifferentiableAt ℂ ι u := by
    rw [hι_eq]
    exact differentiableAt_sliceEmbedFun e θ
  have hι_fd : ∀ u, fderiv ℂ ι u = sliceLinCLM e := by
    rw [hι_eq]
    exact fderiv_sliceEmbedFun e θ
  have hι_cont : Continuous ι := by
    rw [hι_eq]
    exact continuous_sliceEmbedFun e θ
  have hslice_vf : ∀ {L : VField n} {u : Cn m},
      IsTangentToSlices J V L → ι u ∈ V →
      sliceLinCLM e (sliceVF L u) = L (ι u) := by
    intro L u htan hu
    have h := sliceLinCLM_sliceVF e θ htan (hι_eq ▸ hu)
    simp only [← hι_eq] at h
    exact h
  -- Step 1: Wirtinger derivatives of `f ∘ ι` along slice coordinates.
  have step1 : ∀ (f : Cn n → ℂ) (u : Cn m), DifferentiableAt ℝ f (ι u) → ∀ i : Fin m,
      dz i (f ∘ ι) u = dz (e (Sum.inl i)) f (ι u) ∧
      dzbar i (f ∘ ι) u = dzbar (e (Sum.inl i)) f (ι u) := by
    intro f u hf i
    constructor
    · change dzDir (Cn.e i) (f ∘ ι) u = dzDir (Cn.e (e (Sum.inl i))) f (ι u)
      rw [dzDir_comp_holomorphic hf (hι_diff u), hι_fd u, sliceLinCLM_e]
    · change dzbarDir (Cn.e i) (f ∘ ι) u = dzbarDir (Cn.e (e (Sum.inl i))) f (ι u)
      rw [dzbarDir_comp_holomorphic hf (hι_diff u), hι_fd u, sliceLinCLM_e]
  -- Step 2: Part (a) — pure types, conjugation, and field action on functions.
  have step2 : ∀ (X : CVField n), X.SmoothOn V → IsTangentCVF X →
      ((X.IsHol → (sliceCVF X).IsHol) ∧
        (X.IsAntiHol → (sliceCVF X).IsAntiHol) ∧
        sliceCVF X.conjugate = (sliceCVF X).conjugate) ∧
      ∀ (f : Cn n → ℂ), ContDiffOn ℝ ∞ f V →
        ∀ u ∈ ι ⁻¹' V, X.apply f (ι u) = (sliceCVF X).apply (f ∘ ι) u := by
    intro X _ hXtan
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro hhol
      rw [CVField.IsHol] at hhol ⊢
      funext u
      apply Cn.ext
      intro i
      simp [sliceCVF, sliceVF, hhol]
    · intro hanti
      rw [CVField.IsAntiHol] at hanti ⊢
      funext u
      apply Cn.ext
      intro i
      simp [sliceCVF, sliceVF, hanti]
    · rfl
    · intro f hf u hu
      have hf_diff : DifferentiableAt ℝ f (ι u) :=
        (hf.contDiffAt (hV.mem_nhds hu)).differentiableAt (by simp)
      have hhol_eq := hslice_vf hXtan.1 hu
      have hbar_eq := hslice_vf hXtan.2 hu
      simp only [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, sliceCVF]
      rw [dzDir_comp_holomorphic hf_diff (hι_diff u),
        dzbarDir_comp_holomorphic hf_diff (hι_diff u),
        hι_fd u, hhol_eq, hbar_eq]
  -- Step 3: Part (b) — Lie bracket tangency and restriction.
  have happly0 : ∀ (Z : CVField n) (z : Cn n), Z.apply (fun _ => 0) z = 0 := by
    intro Z z
    simp [CVField.apply, VField.apply_def, VField.applyBar_def, dz, dzbar, dzDir, dzbarDir]
  have step3 : ∀ (X Y : CVField n),
      X.SmoothOn V → Y.SmoothOn V → IsTangentCVF X → IsTangentCVF Y →
      IsTangentCVF (X.bracket Y) ∧
      ∀ u ∈ ι ⁻¹' V,
        (sliceCVF (X.bracket Y)).hol u = ((sliceCVF X).bracket (sliceCVF Y)).hol u ∧
        (sliceCVF (X.bracket Y)).bar u = ((sliceCVF X).bracket (sliceCVF Y)).bar u := by
    intro X Y hXsm hYsm hXtan hYtan
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k hkJ z hz
      have hY0 : Y.hol.coeff k =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [hV.mem_nhds hz] with w hw
        exact hYtan.1 k hkJ w hw
      have hX0 : X.hol.coeff k =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [hV.mem_nhds hz] with w hw
        exact hXtan.1 k hkJ w hw
      simp only [CVField.bracket, VField.ofCoeff_apply]
      rw [X.apply_congr_of_eventuallyEq hY0, Y.apply_congr_of_eventuallyEq hX0,
        happly0, happly0, sub_self]
    · intro k hkJ z hz
      have hY0 : Y.bar.coeff k =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [hV.mem_nhds hz] with w hw
        exact hYtan.2 k hkJ w hw
      have hX0 : X.bar.coeff k =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [hV.mem_nhds hz] with w hw
        exact hXtan.2 k hkJ w hw
      simp only [CVField.bracket, VField.ofCoeff_apply]
      rw [X.conjugate.apply_congr_of_eventuallyEq hY0, Y.conjugate.apply_congr_of_eventuallyEq hX0,
        happly0, happly0, sub_self]
    · intro u hu
      have hXa := (step2 X hXsm hXtan).2
      have hYa := (step2 Y hYsm hYtan).2
      have hXca := (step2 X.conjugate ⟨hXsm.2, hXsm.1⟩ ⟨hXtan.2, hXtan.1⟩).2
      have hYca := (step2 Y.conjugate ⟨hYsm.2, hYsm.1⟩ ⟨hYtan.2, hYtan.1⟩).2
      constructor
      · apply Cn.ext
        intro i
        have hY_coeff : ContDiffOn ℝ ∞ (Y.hol.coeff (e (Sum.inl i))) V :=
          (VField.contDiffOn_iff_coeff Y.hol V).mp hYsm.1 (e (Sum.inl i))
        have hX_coeff : ContDiffOn ℝ ∞ (X.hol.coeff (e (Sum.inl i))) V :=
          (VField.contDiffOn_iff_coeff X.hol V).mp hXsm.1 (e (Sum.inl i))
        simp only [sliceCVF, sliceVF, CVField.bracket, VField.ofCoeff_apply]
        rw [hXa _ hY_coeff u hu, hYa _ hX_coeff u hu]
        rfl
      · apply Cn.ext
        intro i
        have hY_coeff : ContDiffOn ℝ ∞ (Y.bar.coeff (e (Sum.inl i))) V :=
          (VField.contDiffOn_iff_coeff Y.bar V).mp hYsm.2 (e (Sum.inl i))
        have hX_coeff : ContDiffOn ℝ ∞ (X.bar.coeff (e (Sum.inl i))) V :=
          (VField.contDiffOn_iff_coeff X.bar V).mp hXsm.2 (e (Sum.inl i))
        simp only [sliceCVF, sliceVF, CVField.bracket, VField.ofCoeff_apply]
        rw [hXca _ hY_coeff u hu, hYca _ hX_coeff u hu]
        rfl
  -- Step 4: Part (c) — `∂f` and `∂∂̄f` commute with slice restriction.
  have hd_eq : ∀ (Z : CVField n) (f : Cn n → ℂ),
      IsTangentToSlices J V Z.hol → ContDiffOn ℝ ∞ f V →
      ∀ u ∈ ι ⁻¹' V, CVField.d f Z (ι u) = CVField.d (f ∘ ι) (sliceCVF Z) u := by
    intro Z f hZtan hf u hu
    have hf_diff : DifferentiableAt ℝ f (ι u) :=
      (hf.contDiffAt (hV.mem_nhds hu)).differentiableAt (by simp)
    have hZ_eq := hslice_vf hZtan hu
    simp only [CVField.d, sliceCVF]
    rw [dAt_comp_holomorphic hf_diff (hι_diff u), hι_fd u, hZ_eq]
  have step4 : ∀ (X Y : CVField n) (f : Cn n → ℂ),
      X.SmoothOn V → Y.SmoothOn V → IsTangentCVF X → IsTangentCVF Y →
      ContDiffOn ℝ ∞ f V →
      ∀ u ∈ ι ⁻¹' V,
        CVField.d f X (ι u) = CVField.d (f ∘ ι) (sliceCVF X) u ∧
        CVField.ddbar f X Y (ι u) = CVField.ddbar (f ∘ ι) (sliceCVF X) (sliceCVF Y) u := by
    intro X Y f _ _ hXtan hYtan hf u hu
    refine ⟨hd_eq X f hXtan.1 hf u hu, ?_⟩
    have hf2 : ContDiffAt ℝ 2 f (ι u) := (hf.contDiffAt (hV.mem_nhds hu)).of_le (by simp)
    have hι_diffOn : DifferentiableOn ℂ ι Set.univ :=
      fun w _ => (hι_diff w).differentiableWithinAt
    have hXhol := hslice_vf hXtan.1 hu
    have hXbar := hslice_vf hXtan.2 hu
    have hYhol := hslice_vf hYtan.1 hu
    have hYbar := hslice_vf hYtan.2 hu
    simp only [CVField.ddbar, sliceCVF]
    rw [leviAt_comp_holomorphic isOpen_univ hι_diffOn (Set.mem_univ u) hf2,
      leviAt_comp_holomorphic isOpen_univ hι_diffOn (Set.mem_univ u) hf2,
      hι_fd u, hXhol, hYbar, hYhol, hXbar]
  -- Step 5: Parts (d) and (e) — list evaluations and pointwise linear independence.
  have step5 :
      (∀ (Ls : _root_.List (CVField n)) (f : Cn n → ℂ),
        (∀ L ∈ Ls, L.SmoothOn V ∧ L.IsPure ∧ IsTangentCVF L) →
        ContDiffOn ℝ ∞ f V →
        ∀ u ∈ ι ⁻¹' V,
          evalListD f Ls (ι u) = evalListD (f ∘ ι) (Ls.map sliceCVF) u ∧
          evalListDdbar f Ls (ι u) = evalListDdbar (f ∘ ι) (Ls.map sliceCVF) u) ∧
      ((∀ (k : ℕ) (L : Fin k → VField n) (u : Cn m),
          ι u ∈ V →
          (∀ r : Fin k, IsTangentToSlices J V (L r)) →
          LinearIndependent ℂ (fun r : Fin k => L r (ι u)) →
          LinearIndependent ℂ (fun r : Fin k => sliceVF (L r) u)) ∧
        (∀ (k : ℕ) (Z : Fin k → CVField n) (u : Cn m),
          ι u ∈ V →
          (∀ r : Fin k, IsTangentCVF (Z r)) →
          LinearIndependent ℂ
            (fun r : Fin k =>
              (fun a : Fin n => (Z r).coeff a (ι u), fun a : Fin n => (Z r).coeffBar a (ι u))) →
          LinearIndependent ℂ
            (fun r : Fin k =>
              (fun i : Fin m => (sliceCVF (Z r)).coeff i u,
                fun i : Fin m => (sliceCVF (Z r)).coeffBar i u)))) := by
    have hpre_open : IsOpen (ι ⁻¹' V) := hV.preimage hι_cont
    have hd_list : ∀ (Ls : _root_.List (CVField n)) (f : Cn n → ℂ),
        (∀ L ∈ Ls, L.SmoothOn V ∧ L.IsPure ∧ IsTangentCVF L) →
        ContDiffOn ℝ ∞ f V →
        ∀ u ∈ ι ⁻¹' V, evalListD f Ls (ι u) = evalListD (f ∘ ι) (Ls.map sliceCVF) u := by
      intro Ls f hLs hf
      induction Ls with
      | nil => intro _ _; rfl
      | cons L rest ih =>
        rcases rest with _ | ⟨M, tail⟩
        · intro _ _; rfl
        · rcases tail with _ | ⟨N, tail'⟩
          · intro u hu
            have hL := hLs L (by simp)
            have hM := hLs M (by simp)
            have hbr := step3 L M hL.1 hM.1 hL.2.2 hM.2.2
            simp only [_root_.List.map_cons, _root_.List.map_nil, evalListD_pair]
            rw [hd_eq (L.bracket M) f hbr.1.1 hf u hu]
            simp only [CVField.d, (hbr.2 u hu).1]
          · intro u hu
            have hlen : 2 ≤ (M :: N :: tail').length := by simp
            have hL := hLs L (by simp)
            have hrest : ∀ K ∈ (M :: N :: tail'), K.SmoothOn V ∧ K.IsPure ∧ IsTangentCVF K :=
              fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK)
            have hrest_smooth : ContDiffOn ℝ ∞ (evalListD f (M :: N :: tail')) V :=
              evalListD_contDiffOn hV hf fun K hK => (hrest K hK).1
            simp only [_root_.List.map_cons]
            rw [evalListD_cons_of_two_le f L hlen,
              evalListD_cons_of_two_le (f ∘ ι) (sliceCVF L) (by simp),
              (step2 L hL.1 hL.2.2).2 _ hrest_smooth u hu]
            have hev : (evalListD f (M :: N :: tail') ∘ ι) =ᶠ[nhds u]
                evalListD (f ∘ ι) (sliceCVF M :: sliceCVF N :: tail'.map sliceCVF) := by
              filter_upwards [hpre_open.mem_nhds hu] with y hy
              simpa [_root_.List.map_cons] using ih hrest y hy
            exact (sliceCVF L).apply_congr_of_eventuallyEq hev
    have hddbar_list : ∀ (Ls : _root_.List (CVField n)) (f : Cn n → ℂ),
        (∀ L ∈ Ls, L.SmoothOn V ∧ L.IsPure ∧ IsTangentCVF L) →
        ContDiffOn ℝ ∞ f V →
        ∀ u ∈ ι ⁻¹' V, evalListDdbar f Ls (ι u) = evalListDdbar (f ∘ ι) (Ls.map sliceCVF) u := by
      intro Ls f hLs hf
      induction Ls with
      | nil => intro _ _; rfl
      | cons L rest ih =>
        rcases rest with _ | ⟨M, tail⟩
        · intro _ _; rfl
        · rcases tail with _ | ⟨N, tail'⟩
          · intro u hu
            have hL := hLs L (by simp)
            have hM := hLs M (by simp)
            simp only [_root_.List.map_cons, _root_.List.map_nil, evalListDdbar_pair]
            exact (step4 L M f hL.1 hM.1 hL.2.2 hM.2.2 hf u hu).2
          · intro u hu
            have hlen : 2 ≤ (M :: N :: tail').length := by simp
            have hL := hLs L (by simp)
            have hrest : ∀ K ∈ (M :: N :: tail'), K.SmoothOn V ∧ K.IsPure ∧ IsTangentCVF K :=
              fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK)
            have hrest_smooth : ContDiffOn ℝ ∞ (evalListDdbar f (M :: N :: tail')) V :=
              evalListDdbar_contDiffOn hV hf fun K hK => (hrest K hK).1
            simp only [_root_.List.map_cons]
            rw [evalListDdbar_cons_of_two_le f L hlen,
              evalListDdbar_cons_of_two_le (f ∘ ι) (sliceCVF L) (by simp),
              (step2 L hL.1 hL.2.2).2 _ hrest_smooth u hu]
            have hev : (evalListDdbar f (M :: N :: tail') ∘ ι) =ᶠ[nhds u]
                evalListDdbar (f ∘ ι) (sliceCVF M :: sliceCVF N :: tail'.map sliceCVF) := by
              filter_upwards [hpre_open.mem_nhds hu] with y hy
              simpa [_root_.List.map_cons] using ih hrest y hy
            exact (sliceCVF L).apply_congr_of_eventuallyEq hev
    refine ⟨fun Ls f hLs hf u hu => ⟨hd_list Ls f hLs hf u hu, hddbar_list Ls f hLs hf u hu⟩,
      ?_, ?_⟩
    · intro k L u hu hLtan hlin
      have hcomp : (fun r : Fin k => L r (ι u)) =
          (sliceLinCLM e).toLinearMap ∘ (fun r : Fin k => sliceVF (L r) u) := by
        funext r
        exact (hslice_vf (hLtan r) hu).symm
      rw [hcomp] at hlin
      exact hlin.of_comp (sliceLinCLM e).toLinearMap
    · intro k Z u hu hZtan hlin
      have hcomp : (fun r : Fin k =>
            (fun a : Fin n => (Z r).coeff a (ι u), fun a : Fin n => (Z r).coeffBar a (ι u))) =
          slicePairLM e ∘ (fun r : Fin k =>
            (fun i : Fin m => (sliceCVF (Z r)).coeff i u,
              fun i : Fin m => (sliceCVF (Z r)).coeffBar i u)) := by
        funext r
        apply Prod.ext
        · funext a
          rcases ha : e.symm a with i | b
          · have hea : e (Sum.inl i) = a := by
              calc e (Sum.inl i) = e (e.symm a) := congrArg e ha.symm
                _ = a := e.apply_symm_apply a
            simp [slicePairLM, ha, sliceCVF, sliceVF, CVField.coeff, VField.coeff, hea]
          · have hea : e (Sum.inr b) = a := by
              calc e (Sum.inr b) = e (e.symm a) := congrArg e ha.symm
                _ = a := e.apply_symm_apply a
            have haJ : a ∈ J := ⟨b, hea⟩
            simp [slicePairLM, ha, CVField.coeff, VField.coeff, (hZtan r).1 a haJ (ι u) hu]
        · funext a
          rcases ha : e.symm a with i | b
          · have hea : e (Sum.inl i) = a := by
              calc e (Sum.inl i) = e (e.symm a) := congrArg e ha.symm
                _ = a := e.apply_symm_apply a
            simp [slicePairLM, ha, sliceCVF, sliceVF, CVField.coeffBar, hea]
          · have hea : e (Sum.inr b) = a := by
              calc e (Sum.inr b) = e (e.symm a) := congrArg e ha.symm
                _ = a := e.apply_symm_apply a
            have haJ : a ∈ J := ⟨b, hea⟩
            simp [slicePairLM, ha, CVField.coeffBar, (hZtan r).2 a haJ (ι u) hu]
      rw [hcomp] at hlin
      exact hlin.of_comp (slicePairLM e)
  exact ⟨step2, step3, step4, step5.1, step5.2⟩

end Catlin.C84.W4
