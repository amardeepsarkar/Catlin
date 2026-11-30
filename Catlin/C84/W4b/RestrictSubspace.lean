import Mathlib
import Catlin.C84.W1a.Conventions
import Catlin.C84.W4a.Notation
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W4

private def tailEmbed (n m : ℕ) (ζ : Cn (n - m)) : Cn n :=
  Cn.mk fun k : Fin n =>
    if hk : m ≤ k.val then ζ ⟨k.val - m, by have := k.isLt; omega⟩ else 0

private theorem tailEmbed_apply_of_ge {n m : ℕ} (ζ : Cn (n - m)) (k : Fin n) (hk : m ≤ k.val) :
    tailEmbed n m ζ k = ζ ⟨k.val - m, by have := k.isLt; omega⟩ := by
  simp [tailEmbed, hk]

private theorem tailEmbed_apply_of_lt {n m : ℕ} (ζ : Cn (n - m)) (k : Fin n) (hk : k.val < m) :
    tailEmbed n m ζ k = 0 := by
  have hnot : ¬ m ≤ k.val := not_le.mpr hk
  simp [tailEmbed, hnot]

private theorem tailEmbed_mem_tailSubspace {n m : ℕ} (ζ : Cn (n - m)) :
    tailEmbed n m ζ ∈ tailSubspace n m :=
  fun i hi => tailEmbed_apply_of_lt ζ i hi

private def tailEmbedLM (n m : ℕ) : Cn (n - m) →ₗ[ℂ] Cn n where
  toFun := tailEmbed n m
  map_add' ζ₁ ζ₂ := by
    apply Cn.ext
    intro k
    change tailEmbed n m (ζ₁ + ζ₂) k = tailEmbed n m ζ₁ k + tailEmbed n m ζ₂ k
    by_cases hk : m ≤ k.val
    · rw [tailEmbed_apply_of_ge _ k hk, tailEmbed_apply_of_ge _ k hk, tailEmbed_apply_of_ge _ k hk]
      rfl
    · have hk' : k.val < m := not_le.mp hk
      rw [tailEmbed_apply_of_lt _ k hk', tailEmbed_apply_of_lt _ k hk',
        tailEmbed_apply_of_lt _ k hk', add_zero]
  map_smul' c ζ := by
    apply Cn.ext
    intro k
    simp only [RingHom.id_apply]
    change tailEmbed n m (c • ζ) k = c • tailEmbed n m ζ k
    by_cases hk : m ≤ k.val
    · rw [tailEmbed_apply_of_ge _ k hk, tailEmbed_apply_of_ge _ k hk]
      rfl
    · have hk' : k.val < m := not_le.mp hk
      rw [tailEmbed_apply_of_lt _ k hk', tailEmbed_apply_of_lt _ k hk', smul_zero]

private noncomputable def tailEmbedCLM (n m : ℕ) : Cn (n - m) →L[ℂ] Cn n :=
  (tailEmbedLM n m).toContinuousLinearMap

private theorem coe_tailEmbedCLM (n m : ℕ) :
    (tailEmbedCLM n m : Cn (n - m) → Cn n) = tailEmbed n m := rfl

private theorem cvfield_apply_congr_of_eventuallyEq {k : ℕ} (Z : CVField k)
    {f₁ f₂ : Cn k → ℂ} {ζ : Cn k} (h : f₁ =ᶠ[nhds ζ] f₂) :
    Z.apply f₁ ζ = Z.apply f₂ ζ := by
  simp only [CVField.apply_def]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ => by rw [dz_congr_of_eventuallyEq h j])
    (Finset.sum_congr rfl fun j _ => by rw [dzbar_congr_of_eventuallyEq h j])

/-- [c84:aux:W4-restrict-subspace] Restriction to `A = {z_1 = ⋯ = z_m = 0}` of `(1,0)` fields (and
their conjugates and compositions) that are constant in the tail directions and vanish in the head
directions along `A`, together with commutativity of the resulting constant-coefficient operators. -/
theorem restrictSubspace {n m : ℕ} (hm : m < n)
    {V : Set (Cn n)} (hV : IsOpen V) :
    let ι : Cn (n - m) → Cn n := fun ζ =>
      Cn.mk fun k : Fin n =>
        if hk : m ≤ k.val then ζ ⟨k.val - m, by have := k.isLt; omega⟩ else 0
    let Dhol : Cn (n - m) → VField (n - m) := fun b _ => b
    (∀ (b : Cn (n - m)) (X : VField n),
      ContDiffOn ℝ ∞ X V →
      (∀ z ∈ V, ∀ j : Fin n, m ≤ j.val →
        X z j = b ⟨j.val - m, by have := j.isLt; omega⟩) →
      (∀ z ∈ V ∩ tailSubspace n m, ∀ i : Fin n, i.val < m → X z i = 0) →
      ∀ (h : Cn n → ℂ), ContDiffOn ℝ ∞ h V →
        ∀ ζ : Cn (n - m), ι ζ ∈ V →
          X.apply h (ι ζ) = (Dhol b).apply (h ∘ ι) ζ ∧
          X.applyBar h (ι ζ) = (Dhol b).applyBar (h ∘ ι) ζ) ∧
    (∀ (q : ℕ) (b : Fin q → Cn (n - m)) (X : Fin q → VField n) (useBar : Fin q → Bool),
      (∀ r : Fin q,
        ContDiffOn ℝ ∞ (X r) V ∧
        (∀ z ∈ V, ∀ j : Fin n, m ≤ j.val →
          X r z j = b r ⟨j.val - m, by have := j.isLt; omega⟩) ∧
        (∀ z ∈ V ∩ tailSubspace n m, ∀ i : Fin n, i.val < m → X r z i = 0)) →
      let Y : Fin q → CVField n := fun r =>
        if useBar r then CVField.ofBar (X r) else CVField.ofHol (X r)
      let E : Fin q → CVField (n - m) := fun r =>
        if useBar r then CVField.ofBar (Dhol (b r)) else CVField.ofHol (Dhol (b r))
      ∀ (h : Cn n → ℂ), ContDiffOn ℝ ∞ h V →
        ∀ ζ : Cn (n - m), ι ζ ∈ V →
          CVField.applyList (List.ofFn Y) h (ι ζ) =
            CVField.applyList (List.ofFn E) (h ∘ ι) ζ) ∧
    (∀ (b₁ b₂ : Cn (n - m)) (u₁ u₂ : Bool) {W : Set (Cn (n - m))}, IsOpen W →
      ∀ {g : Cn (n - m) → ℂ}, ContDiffOn ℝ ∞ g W →
      let E₁ : CVField (n - m) := if u₁ then CVField.ofBar (Dhol b₁) else CVField.ofHol (Dhol b₁)
      let E₂ : CVField (n - m) := if u₂ then CVField.ofBar (Dhol b₂) else CVField.ofHol (Dhol b₂)
      ∀ ζ ∈ W, E₁.apply (E₂.apply g) ζ = E₂.apply (E₁.apply g) ζ) := by
  let _ := hm
  intro ι Dhol
  have hι : ι = tailEmbed n m := rfl
  -- Step 1: Along `A`, `X (ι ζ) = ι b`, so `X.apply h (ι ζ) = dzDir (ι b) h (ι ζ)`.
  have step1 : ∀ (b : Cn (n - m)) (X : VField n),
      (∀ z ∈ V, ∀ j : Fin n, m ≤ j.val →
        X z j = b ⟨j.val - m, by have := j.isLt; omega⟩) →
      (∀ z ∈ V ∩ tailSubspace n m, ∀ i : Fin n, i.val < m → X z i = 0) →
      ∀ (h : Cn n → ℂ) (ζ : Cn (n - m)), ι ζ ∈ V →
        X (ι ζ) = ι b ∧ X.apply h (ι ζ) = dzDir (ι b) h (ι ζ) := by
    intro b X htail hhead h ζ hζ
    have hXeq : X (ι ζ) = ι b := by
      apply Cn.ext
      intro k
      by_cases hk : m ≤ k.val
      · rw [htail (ι ζ) hζ k hk, hι, tailEmbed_apply_of_ge b k hk]
      · have hk' : k.val < m := not_le.mp hk
        have hmem : ι ζ ∈ V ∩ tailSubspace n m :=
          ⟨hζ, by rw [hι]; exact tailEmbed_mem_tailSubspace ζ⟩
        rw [hhead (ι ζ) hmem k hk', hι, tailEmbed_apply_of_lt b k hk']
    refine ⟨hXeq, ?_⟩
    rw [VField.apply_eq_dzDir, hXeq]
  -- Step 2: Wirtinger differentiation along `A` identifies `dzDir (ι b) h (ι ζ)` and
  -- `dzbarDir (ι b) h (ι ζ)` with `(Dhol b).apply (h ∘ ι) ζ` and `(Dhol b).applyBar (h ∘ ι) ζ`.
  have step2 : ∀ (b : Cn (n - m)) (h : Cn n → ℂ), ContDiffOn ℝ ∞ h V →
      ∀ ζ : Cn (n - m), ι ζ ∈ V →
        dzDir (ι b) h (ι ζ) = (Dhol b).apply (h ∘ ι) ζ ∧
        dzbarDir (ι b) h (ι ζ) = (Dhol b).applyBar (h ∘ ι) ζ := by
    intro b h hh ζ hζ
    have hh_diff : DifferentiableAt ℝ h (ι ζ) :=
      (hh.contDiffAt (hV.mem_nhds hζ)).differentiableAt (by simp)
    have hι_fderiv : HasFDerivAt ι (tailEmbedCLM n m) ζ := by
      rw [hι, ← coe_tailEmbedCLM]
      exact (tailEmbedCLM n m).hasFDerivAt
    have hι_apply : (fderiv ℂ ι ζ) b = ι b := by
      rw [hι_fderiv.fderiv, coe_tailEmbedCLM, ← hι]
    constructor
    · rw [VField.apply_eq_dzDir]
      dsimp only [Dhol]
      rw [dzDir_comp_holomorphic hh_diff hι_fderiv.differentiableAt b, hι_apply]
    · rw [VField.applyBar_eq_dzbarDir]
      dsimp only [Dhol]
      rw [dzbarDir_comp_holomorphic hh_diff hι_fderiv.differentiableAt b, hι_apply]
  -- Step 3: Repeat Steps 1–2 for `X.applyBar` and combine into the single-field restriction law.
  have step3 : ∀ (b : Cn (n - m)) (X : VField n),
      ContDiffOn ℝ ∞ X V →
      (∀ z ∈ V, ∀ j : Fin n, m ≤ j.val →
        X z j = b ⟨j.val - m, by have := j.isLt; omega⟩) →
      (∀ z ∈ V ∩ tailSubspace n m, ∀ i : Fin n, i.val < m → X z i = 0) →
      ∀ (h : Cn n → ℂ), ContDiffOn ℝ ∞ h V →
        ∀ ζ : Cn (n - m), ι ζ ∈ V →
          X.apply h (ι ζ) = (Dhol b).apply (h ∘ ι) ζ ∧
          X.applyBar h (ι ζ) = (Dhol b).applyBar (h ∘ ι) ζ := by
    intro b X _ htail hhead h hh ζ hζ
    obtain ⟨hXeq, hhol1⟩ := step1 b X htail hhead h ζ hζ
    obtain ⟨hhol2, hbar2⟩ := step2 b h hh ζ hζ
    refine ⟨hhol1.trans hhol2, ?_⟩
    rw [VField.applyBar_eq_dzbarDir, hXeq, hbar2]
  -- Step 4: Induction on `q` for `CVField.applyList` and commutativity of constant-coefficient `Eᵢ`.
  have step4 :
      (∀ (q : ℕ) (b : Fin q → Cn (n - m)) (X : Fin q → VField n) (useBar : Fin q → Bool),
        (∀ r : Fin q,
          ContDiffOn ℝ ∞ (X r) V ∧
          (∀ z ∈ V, ∀ j : Fin n, m ≤ j.val →
            X r z j = b r ⟨j.val - m, by have := j.isLt; omega⟩) ∧
          (∀ z ∈ V ∩ tailSubspace n m, ∀ i : Fin n, i.val < m → X r z i = 0)) →
        let Y : Fin q → CVField n := fun r =>
          if useBar r then CVField.ofBar (X r) else CVField.ofHol (X r)
        let E : Fin q → CVField (n - m) := fun r =>
          if useBar r then CVField.ofBar (Dhol (b r)) else CVField.ofHol (Dhol (b r))
        ∀ (h : Cn n → ℂ), ContDiffOn ℝ ∞ h V →
          ∀ ζ : Cn (n - m), ι ζ ∈ V →
            CVField.applyList (List.ofFn Y) h (ι ζ) =
              CVField.applyList (List.ofFn E) (h ∘ ι) ζ) ∧
      (∀ (b₁ b₂ : Cn (n - m)) (u₁ u₂ : Bool) {W : Set (Cn (n - m))}, IsOpen W →
        ∀ {g : Cn (n - m) → ℂ}, ContDiffOn ℝ ∞ g W →
        let E₁ : CVField (n - m) := if u₁ then CVField.ofBar (Dhol b₁) else CVField.ofHol (Dhol b₁)
        let E₂ : CVField (n - m) := if u₂ then CVField.ofBar (Dhol b₂) else CVField.ofHol (Dhol b₂)
        ∀ ζ ∈ W, E₁.apply (E₂.apply g) ζ = E₂.apply (E₁.apply g) ζ) := by
    constructor
    · intro q
      induction q with
      | zero =>
        intro b X useBar _
        dsimp only
        intro h _ ζ _
        simp [List.ofFn_zero, CVField.applyList_nil]
      | succ q ih =>
        intro b X useBar hX
        dsimp only
        intro h hh ζ hζ
        let Y : Fin (q + 1) → CVField n := fun r =>
          if useBar r then CVField.ofBar (X r) else CVField.ofHol (X r)
        let E : Fin (q + 1) → CVField (n - m) := fun r =>
          if useBar r then CVField.ofBar (Dhol (b r)) else CVField.ofHol (Dhol (b r))
        change CVField.applyList (List.ofFn Y) h (ι ζ) =
          CVField.applyList (List.ofFn E) (h ∘ ι) ζ
        rw [List.ofFn_succ, List.ofFn_succ, CVField.applyList_cons, CVField.applyList_cons]
        set h' : Cn n → ℂ := CVField.applyList (List.ofFn (fun i : Fin q => Y i.succ)) h
        have hh' : ContDiffOn ℝ ∞ h' V := by
          refine CVField.applyList_contDiffOn hV ?_ hh
          intro L hL
          rw [List.mem_ofFn] at hL
          rcases hL with ⟨i, rfl⟩
          dsimp only [Y]
          split_ifs
          · exact ⟨contDiffOn_const, (hX i.succ).1⟩
          · exact ⟨(hX i.succ).1, contDiffOn_const⟩
        have h0 := step3 (b 0) (X 0) (hX 0).1 (hX 0).2.1 (hX 0).2.2 h' hh' ζ hζ
        have hhead_step : (Y 0).apply h' (ι ζ) = (E 0).apply (h' ∘ ι) ζ := by
          dsimp only [Y, E]
          split_ifs
          · simp only [CVField.apply_ofBar]
            exact h0.2
          · simp only [CVField.apply_ofHol]
            exact h0.1
        have hι_cont : Continuous ι := by
          rw [hι, ← coe_tailEmbedCLM]
          exact (tailEmbedCLM n m).continuous
        have hev : (h' ∘ ι) =ᶠ[nhds ζ]
            CVField.applyList (List.ofFn (fun i : Fin q => E i.succ)) (h ∘ ι) := by
          filter_upwards [(hV.preimage hι_cont).mem_nhds hζ] with ζ' hζ'
          exact ih (fun i => b i.succ) (fun i => X i.succ) (fun i => useBar i.succ)
            (fun i => hX i.succ) h hh ζ' hζ'
        rw [hhead_step, cvfield_apply_congr_of_eventuallyEq (E 0) hev]
    · intro b₁ b₂ u₁ u₂ W hW g hg
      dsimp only
      intro ζ hζ
      have hg2 : ContDiffAt ℝ 2 g ζ :=
        (hg.contDiffAt (hW.mem_nhds hζ)).of_le (by simp)
      have hhol_eq : ∀ (b : Cn (n - m)) (f : Cn (n - m) → ℂ),
          (CVField.ofHol (Dhol b)).apply f = dzDir b f := by
        intro b f
        funext w
        rw [CVField.apply_ofHol, VField.apply_eq_dzDir]
      have hbar_eq : ∀ (b : Cn (n - m)) (f : Cn (n - m) → ℂ),
          (CVField.ofBar (Dhol b)).apply f = dzbarDir b f := by
        intro b f
        funext w
        rw [CVField.apply_ofBar, VField.applyBar_eq_dzbarDir]
      cases u₁ <;> cases u₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, hhol_eq, hbar_eq]
      · exact dzDir_comm hg2 b₁ b₂
      · exact dzDir_dzbarDir_comm hg2 b₁ b₂
      · exact (dzDir_dzbarDir_comm hg2 b₂ b₁).symm
      · exact dzbarDir_comm hg2 b₁ b₂
  exact ⟨step3, step4.1, step4.2⟩

end Catlin.C84.W4
