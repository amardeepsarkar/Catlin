import Catlin.C87.W7a3.ScaledJet
import Catlin.C87.W7a3.Lem61

set_option autoImplicit false

open Catlin

namespace Catlin.C87

private theorem evalListDdbar_cons_of_two_le {n : ℕ} (f : Cn n → ℂ)
    (L : CVField n) {Ls : _root_.List (CVField n)} (hLs : 2 ≤ Ls.length) :
    C84.evalListDdbar f (L :: Ls) = L.apply (C84.evalListDdbar f Ls) := by
  rcases Ls with _ | ⟨L₁, _ | ⟨L₂, Ls'⟩⟩
  · simp at hLs
  · simp at hLs
  · rfl

private theorem prod_inv_pos {n : ℕ} {d : Fin n → ℝ} (hd : IsScaleVec d)
    (u : C84.Word n) : 0 < (u.map fun x => (d x.1)⁻¹).prod := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_pos (inv_pos.mpr (hd.pos x.1)) ih

/-- [c87:aux:W7a-list-amplitude] Scaled origin jet bound `𝓛 ∂∂̄f ∈ 𝓙^N_d(A ∏_s d_{k_s}⁻¹; K_𝓛)` for an iterated vector-field list expression of length `ℓ ≥ 2`. -/
theorem listAmplitude {n : ℕ} {d : Fin n → ℝ} (hd : IsScaleVec d)
    (I : Set (Fin n)) (X : Fin n → VField n)
    (N : ℕ) {A K_f K_X : ℝ} (hA : 0 < A) (hKf : 0 ≤ K_f) (hKX : 0 ≤ K_X)
    (w : C84.Word n) (hw_len : 2 ≤ w.length) (hw_mem : ∀ x ∈ w, x.1 ∈ I) :
    let ℓ : ℕ := w.length
    let M : ℕ := N + ℓ - 2
    (∀ k ∈ I, ∀ j : Fin n, (X k).coeff j ∈ ScaledJet d M (d j / d k) K_X) →
    ∀ {f : Cn n → ℂ}, f ∈ ScaledJet d (M + 2) A K_f →
      let K_L : ℝ :=
        ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (ℓ - 2) *
          (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2)
      C84.evalListDdbar f (C84.Word.realize X w) ∈
        ScaledJet d N (A * (w.map fun x => (d x.1)⁻¹).prod) K_L := by
  intro ℓ M hX f hf K_L
  -- Step 1: base length-2 expression `∂∂̄f(L^{ℓ-1}, L^ℓ)` at order `M`.
  have step1 :
      ∀ u v : Fin n × Bool, u.1 ∈ I → v.1 ∈ I →
        C84.evalListDdbar f (C84.Word.realize X [u, v]) ∈
          ScaledJet d M (A * ([u, v].map fun x => (d x.1)⁻¹).prod)
            (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2) := by
    intro u v hu hv
    have hA_uv_nn : 0 ≤ A * ([u, v].map fun x => (d x.1)⁻¹).prod :=
      (mul_pos hA (prod_inv_pos hd [u, v])).le
    have hK2_nn : 0 ≤ (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X * K_X := by positivity
    have hK2_le :
        (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X * K_X ≤
          2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2 := by
      have hsq :
          2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2 =
            2 * ((n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X * K_X) := by
        ring
      linarith
    have hA_eq₁ : A / (d u.1 * d v.1) = A * ([u, v].map fun x => (d x.1)⁻¹).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, div_eq_mul_inv,
        mul_inv]
      ring
    have hA_eq₂ : A / (d v.1 * d u.1) = A * ([u, v].map fun x => (d x.1)⁻¹).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, div_eq_mul_inv,
        mul_inv]
      ring
    simp only [C84.Word.realize, List.map_cons, List.map_nil, C84.evalListDdbar]
    cases hu2 : u.2 <;> cases hv2 : v.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : CVField.ddbar f (CVField.ofHol (X u.1)) (CVField.ofHol (X v.1)) = 0 := by
        funext z
        exact CVField.ddbar_ofHol_ofHol f (X u.1) (X v.1) z
      rw [h0]
      exact ScaledJet.zero_mem hd.nonneg M (mul_nonneg (by positivity) hA_uv_nn)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlem := ((Lem61 hd M hA (hd.pos u.1) (hd.pos v.1) hKf hKX hKX).2 hf).2
        (X u.1) (X v.1) (hX u.1 hu) (hX v.1 hv)
      rw [hA_eq₁] at hlem
      exact ScaledJet.mono hd.nonneg le_rfl hK2_nn hA_uv_nn le_rfl hK2_le hlem
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hanti :
          CVField.ddbar f (CVField.ofBar (X u.1)) (CVField.ofHol (X v.1)) =
            -CVField.ddbar f (CVField.ofHol (X v.1)) (CVField.ofBar (X u.1)) := by
        funext z
        exact CVField.ddbar_antisymm f (CVField.ofHol (X v.1)) (CVField.ofBar (X u.1)) z
      have hlem := ((Lem61 hd M hA (hd.pos v.1) (hd.pos u.1) hKf hKX hKX).2 hf).2
        (X v.1) (X u.1) (hX v.1 hv) (hX u.1 hu)
      have hneg := ScaledJet.neg hlem
      rw [← hanti, hA_eq₂] at hneg
      exact ScaledJet.mono hd.nonneg le_rfl hK2_nn hA_uv_nn le_rfl hK2_le hneg
    · simp only [↓reduceIte]
      have h0 : CVField.ddbar f (CVField.ofBar (X u.1)) (CVField.ofBar (X v.1)) = 0 := by
        funext z
        exact ddbar_ofBar_ofBar f (X u.1) (X v.1) z
      rw [h0]
      exact ScaledJet.zero_mem hd.nonneg M (mul_nonneg (by positivity) hA_uv_nn)
  -- Step 2: single-step differentiation `L^s g_{s+1}` reducing order `M' + 1` to `M'`.
  have step2 :
      ∀ (x : Fin n × Bool), x.1 ∈ I →
        ∀ (M' : ℕ), M' ≤ M →
          ∀ {A' K' : ℝ}, 0 < A' → 0 ≤ K' →
            ∀ {g : Cn n → ℂ}, g ∈ ScaledJet d (M' + 1) A' K' →
              (if x.2 then CVField.ofBar (X x.1) else CVField.ofHol (X x.1)).apply g ∈
                ScaledJet d M' (A' * (d x.1)⁻¹) ((n : ℝ) * (2 : ℝ) ^ M * K_X * K') := by
    intro x hx M' hM' A' K' hA' hK' g hg
    have hXc : ∀ j : Fin n, (X x.1).coeff j ∈ ScaledJet d M' (d j / d x.1) K_X :=
      fun j => ScaledJet.mono_order hM' _ _ (hX x.1 hx j)
    have hlem := (Lem61 hd M' hA' (hd.pos x.1) zero_lt_one hK' hKX le_rfl).1 (X x.1) hg hXc
    have h2pow : (2 : ℝ) ^ M' ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM'
    have hK_le : (n : ℝ) * (2 : ℝ) ^ M' * K_X * K' ≤ (n : ℝ) * (2 : ℝ) ^ M * K_X * K' := by
      have h1 : (n : ℝ) * (2 : ℝ) ^ M' ≤ (n : ℝ) * (2 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_left h2pow (Nat.cast_nonneg n)
      have h2 : (n : ℝ) * (2 : ℝ) ^ M' * K_X ≤ (n : ℝ) * (2 : ℝ) ^ M * K_X :=
        mul_le_mul_of_nonneg_right h1 hKX
      exact mul_le_mul_of_nonneg_right h2 hK'
    have hA_eq : A' / d x.1 = A' * (d x.1)⁻¹ := div_eq_mul_inv A' (d x.1)
    have hA_nn : 0 ≤ A' * (d x.1)⁻¹ := mul_nonneg hA'.le (inv_nonneg.mpr (hd.nonneg x.1))
    cases hx2 : x.2
    · simp only [Bool.false_eq_true, ↓reduceIte, CVField.apply_ofHol]
      have hhol := hlem.1
      rw [hA_eq] at hhol
      exact ScaledJet.mono hd.nonneg le_rfl (by positivity) hA_nn le_rfl hK_le hhol
    · simp only [↓reduceIte, CVField.apply_ofBar]
      have hbar := hlem.2
      rw [hA_eq] at hbar
      exact ScaledJet.mono hd.nonneg le_rfl (by positivity) hA_nn le_rfl hK_le hbar
  -- Step 3: induction on prefixes `u` of length `2 ≤ u.length ≤ ℓ` down to `N = M + 2 - ℓ`.
  have step3 :
      ∀ u : C84.Word n, 2 ≤ u.length → u.length ≤ ℓ → (∀ x ∈ u, x.1 ∈ I) →
        C84.evalListDdbar f (C84.Word.realize X u) ∈
          ScaledJet d (M + 2 - u.length) (A * (u.map fun x => (d x.1)⁻¹).prod)
            (((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (u.length - 2) *
              (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2)) := by
    intro u
    induction u with
    | nil =>
      intro hlen
      simp at hlen
    | cons x rest ih =>
      intro hlen hle hmem
      have hxI : x.1 ∈ I := hmem x (by simp)
      have hrest_mem : ∀ y ∈ rest, y.1 ∈ I := fun y hy => hmem y (by simp [hy])
      by_cases hrest : 2 ≤ rest.length
      · have hrest_le : rest.length ≤ ℓ := by
          simp only [List.length_cons] at hle
          omega
        have ih_rest := ih hrest hrest_le hrest_mem
        have hlen_realize : 2 ≤ (C84.Word.realize X rest).length := by
          simpa [C84.Word.realize] using hrest
        have heval :
            C84.evalListDdbar f (C84.Word.realize X (x :: rest)) =
              (if x.2 then CVField.ofBar (X x.1) else CVField.ofHol (X x.1)).apply
                (C84.evalListDdbar f (C84.Word.realize X rest)) := by
          rw [C84.Word.realize, List.map_cons]
          exact evalListDdbar_cons_of_two_le f _ hlen_realize
        have hM_le : M + 2 - (x :: rest).length ≤ M := by
          simp only [List.length_cons]
          omega
        have hord_eq : M + 2 - (x :: rest).length + 1 = M + 2 - rest.length := by
          have h2l : 2 ≤ ℓ := hw_len
          have hle' : (x :: rest).length ≤ M + 2 := by
            dsimp only [M]
            omega
          simp only [List.length_cons] at hle' ⊢
          omega
        rw [← hord_eq] at ih_rest
        have hstep := step2 x hxI (M + 2 - (x :: rest).length) hM_le
          (mul_pos hA (prod_inv_pos hd rest)) (by positivity) ih_rest
        have hA_eq :
            A * (rest.map fun y => (d y.1)⁻¹).prod * (d x.1)⁻¹ =
              A * ((x :: rest).map fun y => (d y.1)⁻¹).prod := by
          simp only [List.map_cons, List.prod_cons]
          ring
        have hlen_sub : (x :: rest).length - 2 = (rest.length - 2) + 1 := by
          simp only [List.length_cons]
          omega
        have hK_eq :
            (n : ℝ) * (2 : ℝ) ^ M * K_X *
                (((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (rest.length - 2) *
                  (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2)) =
              ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ ((x :: rest).length - 2) *
                (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2) := by
          rw [hlen_sub, pow_succ']
          ring
        rw [← heval, hA_eq, hK_eq] at hstep
        exact hstep
      · rcases rest with _ | ⟨y, _ | ⟨z, zs⟩⟩
        · simp at hlen
        · have hyI : y.1 ∈ I := hrest_mem y (by simp)
          have hord : M + 2 - [x, y].length = M := by simp
          have hpow : [x, y].length - 2 = 0 := by simp
          rw [hord, hpow, pow_zero, one_mul]
          exact step1 x y hxI hyI
        · exfalso
          apply hrest
          simp
  have hres := step3 w hw_len le_rfl hw_mem
  have hord : M + 2 - w.length = N := by omega
  simpa [ℓ, K_L, hord] using hres

end Catlin.C87
