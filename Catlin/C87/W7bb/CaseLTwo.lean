import Catlin.C87.W7ba.RescaledClass
import Catlin.C87.W7ba.LambdaGeThree
import Catlin.C87.W7bb.AdmissibleMap
import Catlin.C87.W7bb.Shear
import Catlin.C87.W7bb.NormalLevi
import Catlin.Cited.Hermitian
import Catlin.Cited.Cramer
import Catlin.Cited.Adjugate
import Catlin.Cited.Pullback
import Catlin.Cited.LeibnizWirtinger

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder
open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem cplx_two_re_eq {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => 2 * (w i).re) = fun w => w i + conj (w i) := by
  funext w
  apply Complex.ext <;> (simp; try ring)

private theorem cplx_normSq_eq {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => ‖w i‖ ^ 2) = fun w => w i * conj (w i) := by
  funext w
  rw [cplx_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem dz_coord_conj {n : ℕ} (j i : Fin n) (x : Cn n) :
    dz j (fun w : Cn n => conj (w i)) x = 0 := by
  rw [← Complex.conj_conj (dz j (fun w : Cn n => conj (w i)) x), conj_dz]
  have hid : (fun y : Cn n => conj (conj (y i))) = fun y => y i := by
    funext y; simp
  rw [hid, dzbar_coord, map_zero]

private theorem dzbar_coord_conj {n : ℕ} (j i : Fin n) (x : Cn n) :
    dzbar j (fun w : Cn n => conj (w i)) x = if i = j then 1 else 0 := by
  rw [← Complex.conj_conj (dzbar j (fun w : Cn n => conj (w i)) x), conj_dzbar]
  have hid : (fun y : Cn n => conj (conj (y i))) = fun y => y i := by
    funext y; simp
  rw [hid, dz_coord]
  by_cases hij : i = j <;> simp [hij]

private theorem dz_two_re {n : ℕ} (k i : Fin n) (x : Cn n) :
    dz k (cplx (fun w : Cn n => 2 * (w i).re)) x = if i = k then 1 else 0 := by
  rw [cplx_two_re_eq]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) x :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x h1
  change dz k ((fun w => w i) + (fun w => conj (w i))) x = _
  rw [dz_add k h1 h2, dz_coord, dz_coord_conj, add_zero]

private theorem dzbar_two_re {n : ℕ} (m i : Fin n) (x : Cn n) :
    dzbar m (cplx (fun w : Cn n => 2 * (w i).re)) x = if i = m then 1 else 0 := by
  rw [cplx_two_re_eq]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) x :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x h1
  change dzbar m ((fun w => w i) + (fun w => conj (w i))) x = _
  rw [dzbar_add m h1 h2, dzbar_coord, dzbar_coord_conj, zero_add]

private theorem dz_norm_sq_eq {n : ℕ} (k i : Fin n) :
    dz k (cplx (fun w : Cn n => ‖w i‖ ^ 2)) = fun w => if i = k then conj (w i) else 0 := by
  funext w
  rw [cplx_normSq_eq]
  have h1 : DifferentiableAt ℝ (fun y : Cn n => y i) w :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Cn n => starRingEnd ℂ (y i)) w :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp w h1
  have hdz := dz_mul (j := k) (f := fun y : Cn n => y i)
    (g := fun y : Cn n => starRingEnd ℂ (y i)) h1 h2
  change dz k (fun y : Cn n => y i * starRingEnd ℂ (y i)) w = _
  rw [hdz, dz_coord, dz_coord_conj]
  by_cases hik : i = k <;> simp [hik]

private theorem dzbar_norm_sq_eq {n : ℕ} (m i : Fin n) :
    dzbar m (cplx (fun w : Cn n => ‖w i‖ ^ 2)) = fun w => if i = m then w i else 0 := by
  funext w
  rw [cplx_normSq_eq]
  have h1 : DifferentiableAt ℝ (fun y : Cn n => y i) w :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Cn n => starRingEnd ℂ (y i)) w :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp w h1
  have hdzbar := dzbar_mul (j := m) (f := fun y : Cn n => y i)
    (g := fun y : Cn n => starRingEnd ℂ (y i)) h1 h2
  change dzbar m (fun y : Cn n => y i * starRingEnd ℂ (y i)) w = _
  rw [hdzbar, dzbar_coord, dzbar_coord_conj]
  by_cases him : i = m <;> simp [him]

private theorem dz_dzbar_norm_sq {n : ℕ} (k m i : Fin n) (x : Cn n) :
    dz k (dzbar m (cplx (fun w : Cn n => ‖w i‖ ^ 2))) x = if i = m ∧ i = k then 1 else 0 := by
  rw [dzbar_norm_sq_eq]
  by_cases him : i = m
  · simp [him, dz_coord]
  · simp only [him, false_and, ↓reduceIte]
    exact dz_const k 0 x

private theorem sum_countIdx_eq_length {n : ℕ} (w : C84.Word n) :
    ∑ μ : Fin n, w.countIdx μ = w.length := by
  induction w with
  | nil => simp [C84.Word.countIdx]
  | cons x xs ih =>
    simp only [C84.Word.countIdx, _root_.List.filter_cons, _root_.List.length_cons]
    have hsplit :
        (∑ μ : Fin n,
          (if decide (x.1 = μ) then x :: _root_.List.filter (fun y => decide (y.1 = μ)) xs
            else _root_.List.filter (fun y => decide (y.1 = μ)) xs).length) =
          ∑ μ : Fin n,
            ((if x.1 = μ then 1 else 0) +
              (_root_.List.filter (fun y => decide (y.1 = μ)) xs).length) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      by_cases h : x.1 = μ <;> simp [h, add_comm]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ x.1]
    simp only [Finset.mem_univ, ↓reduceIte]
    change 1 + (∑ μ : Fin n, C84.Word.countIdx xs μ) = xs.length + 1
    rw [ih, add_comm]

private theorem exists_pos_of_one_le_midxAbs {n : ℕ} {α : Fin n → ℕ} (h : 1 ≤ midxAbs α) :
    ∃ k : Fin n, 1 ≤ α k := by
  by_contra hall
  push Not at hall
  have h0 : midxAbs α = 0 := Finset.sum_eq_zero fun i _ => by have := hall i; omega
  omega

private theorem wirt_const_zero_apply {n : ℕ} (α β : Fin n → ℕ) (x : Cn n) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) x = 0 := by
  have h := congrFun (wirt_const_mul α β (0 : ℂ) (fun _ : Cn n => (0 : ℂ))) x
  simpa using h

private theorem wirt_split_dz {n : ℕ} {k : Fin n} {α β : Fin n → ℕ}
    (_hk : 1 ≤ α k) {f : Cn n → ℂ} (hf : SmoothNear f 0) :
    wirt α β f 0 = wirt (α - Pi.single k 1) β (dz k f) 0 := by
  have hα : α = (α - Pi.single k 1) + Pi.single k 1 := by
    funext i
    by_cases hik : i = k
    · subst hik; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hik]; omega
  conv_lhs => rw [hα]
  exact (wirt_dz k (α - Pi.single k 1) β hf).symm

private theorem leviAt_head_tail {n p v : ℕ} (hv : v = p + 1) (hvn : v < n)
    {f : Cn n → ℂ}
    (hIp : ∀ k i : Fin n, 1 ≤ k.val → k.val ≤ p → 1 ≤ i.val → i.val ≤ p →
      dz k (dzbar i f) 0 = if k = i then 1 else 0)
    (hoff : ∀ i k : Fin n, 1 ≤ i.val → i.val ≤ p → v ≤ k.val →
      dz k (dzbar i f) 0 = 0 ∧ dz i (dzbar k f) 0 = 0)
    {U V : Cn n} (hU0 : U ⟨0, by omega⟩ = 0) (hV0 : V ⟨0, by omega⟩ = 0) :
    leviAt f 0 U V =
      (∑ i : Fin p, U ⟨i.val + 1, by omega⟩ * conj (V ⟨i.val + 1, by omega⟩)) +
        ∑ i : Fin (n - v), ∑ k : Fin (n - v),
          dz ⟨v + k.val, by omega⟩ (dzbar ⟨v + i.val, by omega⟩ f) 0 *
            U ⟨v + k.val, by omega⟩ * conj (V ⟨v + i.val, by omega⟩) := by
  let j₀ : Fin n := ⟨0, by omega⟩
  rw [leviAt_def]
  have hrow : ∀ a : Fin n,
      (∑ b : Fin n, dz a (dzbar b f) 0 * U a * conj (V b)) =
        (if ha : 1 ≤ a.val ∧ a.val ≤ p then U a * conj (V a) else 0) +
          (if hav : v ≤ a.val then
            ∑ i : Fin (n - v),
              dz a (dzbar ⟨v + i.val, by omega⟩ f) 0 * U a *
                conj (V ⟨v + i.val, by omega⟩)
          else 0) := by
    intro a
    by_cases ha0 : a.val = 0
    · have haj₀ : a = j₀ := Fin.ext ha0
      have h1 : ¬ (1 ≤ a.val ∧ a.val ≤ p) := by omega
      have h2 : ¬ (v ≤ a.val) := by omega
      simp only [h1, ↓reduceDIte, h2, add_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [haj₀, hU0, mul_zero, zero_mul]
    · by_cases hap : a.val ≤ p
      · have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero ha0
        have h2 : ¬ (v ≤ a.val) := by omega
        simp only [ha1, hap, and_self, ↓reduceDIte, h2, add_zero]
        have hterm : ∀ b : Fin n,
            dz a (dzbar b f) 0 * U a * conj (V b) =
              if b = a then U a * conj (V a) else 0 := by
          intro b
          by_cases hb0 : b.val = 0
          · have hbj₀ : b = j₀ := Fin.ext hb0
            have hba : b ≠ a := fun h => ha0 (by rw [← h, hb0])
            simp only [hba, ↓reduceIte]
            rw [hbj₀, hV0, map_zero, mul_zero]
          · by_cases hbp : b.val ≤ p
            · have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero hb0
              rw [hIp a b ha1 hap hb1 hbp]
              by_cases hba : b = a
              · subst hba; simp
              · simp [hba, Ne.symm hba]
            · have hbv : v ≤ b.val := by omega
              have hba : b ≠ a := fun h => hbp (by rw [h]; exact hap)
              simp only [hba, ↓reduceIte]
              rw [(hoff a b ha1 hap hbv).2, zero_mul, zero_mul]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      · have hav : v ≤ a.val := by omega
        have h1 : ¬ (1 ≤ a.val ∧ a.val ≤ p) := fun h => hap h.2
        simp only [h1, ↓reduceDIte, zero_add, hav]
        have hsub : (∑ b : Fin n, dz a (dzbar b f) 0 * U a * conj (V b)) =
            ∑ b ∈ Finset.univ.filter (fun b : Fin n => v ≤ b.val),
              dz a (dzbar b f) 0 * U a * conj (V b) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin n => v ≤ b.val)]
          have h0 : (∑ b ∈ Finset.univ.filter (fun b : Fin n => ¬ v ≤ b.val),
              dz a (dzbar b f) 0 * U a * conj (V b)) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            by_cases hb0 : b.val = 0
            · have hbj₀ : b = j₀ := Fin.ext hb0
              rw [hbj₀, hV0, map_zero, mul_zero]
            · have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero hb0
              have hbp : b.val ≤ p := by omega
              rw [(hoff b a hb1 hbp hav).1, zero_mul, zero_mul]
          rw [h0, add_zero]
        rw [hsub]
        symm
        refine Finset.sum_bij (fun i _ => (⟨v + i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨⟨b.val - v, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp; omega
        · intro i _; rfl
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n => 1 ≤ a.val ∧ a.val ≤ p)]
    have h0 : (∑ a ∈ Finset.univ.filter (fun a : Fin n => ¬ (1 ≤ a.val ∧ a.val ≤ p)),
        if ha : 1 ≤ a.val ∧ a.val ≤ p then U a * conj (V a) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [ha]
    rw [h0, add_zero]
    symm
    refine Finset.sum_bij (fun i _ => (⟨i.val + 1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
    · intro i _
      have ha : 1 ≤ (⟨i.val + 1, by omega⟩ : Fin n).val ∧
          (⟨i.val + 1, by omega⟩ : Fin n).val ≤ p := by dsimp; omega
      simp [ha]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n => v ≤ a.val)]
    have h0 : (∑ a ∈ Finset.univ.filter (fun a : Fin n => ¬ v ≤ a.val),
        if hav : v ≤ a.val then
          ∑ i : Fin (n - v),
            dz a (dzbar ⟨v + i.val, by omega⟩ f) 0 * U a *
              conj (V ⟨v + i.val, by omega⟩)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [ha]
    rw [h0, add_zero]
    have hsimp :
        (∑ a ∈ Finset.univ.filter (fun a : Fin n => v ≤ a.val),
          if hav : v ≤ a.val then
            ∑ i : Fin (n - v),
              dz a (dzbar ⟨v + i.val, by omega⟩ f) 0 * U a *
                conj (V ⟨v + i.val, by omega⟩)
          else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n => v ≤ a.val),
          ∑ i : Fin (n - v),
            dz a (dzbar ⟨v + i.val, by omega⟩ f) 0 * U a *
              conj (V ⟨v + i.val, by omega⟩) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [ha, ↓reduceDIte]
    rw [hsimp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    refine Finset.sum_bij (fun k _ => (⟨v + k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro k₁ _ k₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨⟨a.val - v, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
    · intro k _
      rfl

private theorem leviAt_diag_head {n p : ℕ} (hp : p < n) {f : Cn n → ℂ}
    (hIp : ∀ k i : Fin n, 1 ≤ k.val → k.val ≤ p → 1 ≤ i.val → i.val ≤ p →
      dz k (dzbar i f) 0 = if k = i then 1 else 0)
    (hoff : ∀ i k : Fin n, 1 ≤ i.val → i.val ≤ p → p < k.val →
      dz k (dzbar i f) 0 = 0 ∧ dz i (dzbar k f) 0 = 0)
    {U V : Cn n} (hU0 : U ⟨0, by omega⟩ = 0) (hV0 : V ⟨0, by omega⟩ = 0)
    (hUtail : ∀ s : Fin n, p < s.val → U s = 0) :
    leviAt f 0 U V =
      ∑ i : Fin p, U ⟨i.val + 1, by omega⟩ * conj (V ⟨i.val + 1, by omega⟩) := by
  let j₀ : Fin n := ⟨0, by omega⟩
  rw [leviAt_def]
  have hrow : ∀ a : Fin n,
      (∑ b : Fin n, dz a (dzbar b f) 0 * U a * conj (V b)) =
        if 1 ≤ a.val ∧ a.val ≤ p then U a * conj (V a) else 0 := by
    intro a
    by_cases ha0 : a.val = 0
    · have ha : ¬ (1 ≤ a.val ∧ a.val ≤ p) := by omega
      simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have haj₀ : a = j₀ := Fin.ext ha0
      rw [haj₀, hU0, mul_zero, zero_mul]
    · by_cases hap : a.val ≤ p
      · have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero ha0
        simp only [ha1, hap, and_self, ↓reduceIte]
        have hterm : ∀ b : Fin n,
            dz a (dzbar b f) 0 * U a * conj (V b) =
              if b = a then U a * conj (V a) else 0 := by
          intro b
          by_cases hb0 : b.val = 0
          · have hba : b ≠ a := fun h => ha0 (by rw [← h, hb0])
            simp only [hba, ↓reduceIte]
            have hbj₀ : b = j₀ := Fin.ext hb0
            rw [hbj₀, hV0, map_zero, mul_zero]
          · by_cases hbp : b.val ≤ p
            · have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero hb0
              rw [hIp a b ha1 hap hb1 hbp]
              by_cases hba : b = a
              · subst hba; simp
              · simp [hba, Ne.symm hba]
            · have hpb : p < b.val := by omega
              have hba : b ≠ a := fun h => hbp (by rw [h]; exact hap)
              simp only [hba, ↓reduceIte]
              rw [(hoff a b ha1 hap hpb).2, zero_mul, zero_mul]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      · have ha : ¬ (1 ≤ a.val ∧ a.val ≤ p) := fun h => hap h.2
        have hpa : p < a.val := by omega
        simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [hUtail a hpa, mul_zero, zero_mul]
  simp_rw [hrow]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n => 1 ≤ a.val ∧ a.val ≤ p)]
  have h0 : (∑ a ∈ Finset.univ.filter (fun a : Fin n => ¬ (1 ≤ a.val ∧ a.val ≤ p)),
      if 1 ≤ a.val ∧ a.val ≤ p then U a * conj (V a) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp [ha]
  rw [h0, add_zero]
  symm
  refine Finset.sum_bij (fun i _ => (⟨i.val + 1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp; omega
  · intro i _
    have ha : 1 ≤ (⟨i.val + 1, by omega⟩ : Fin n).val ∧
        (⟨i.val + 1, by omega⟩ : Fin n).val ≤ p := by dsimp; omega
    simp [ha]

private theorem admissible_fderiv_lt {n : ℕ} {vIdx : Fin n} {E : Cn n → Cn n}
    (hE : AdmissibleMap vIdx E) {i : Fin n} (hi : i < vIdx) (u : Cn n) :
    (fderiv ℂ E 0 u) i = u i := by
  have heq : (fun z => (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ) (E z)) =
      (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ) := funext fun z => hE.fix_lt i z hi
  have hd1 : HasFDerivAt (fun z => (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ) (E z))
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).comp (fderiv ℂ E 0)) 0 :=
    (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).hasFDerivAt.comp 0 (hE.differentiable 0).hasFDerivAt
  rw [heq] at hd1
  have hfd := hd1.unique (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).hasFDerivAt
  exact DFunLike.congr_fun hfd u

private theorem tailLinear_eq_of_tail_eq {n : ℕ} (vIdx : Fin n)
    {A AInv : Matrix {i : Fin n // vIdx ≤ i} {i : Fin n // vIdx ≤ i} ℂ}
    (hAInvA : AInv * A = 1) {u v : Cn n}
    (huv : ∀ s : Fin n, vIdx ≤ s → tailLinear vIdx A u s = tailLinear vIdx A v s) :
    ∀ s : Fin n, vIdx ≤ s → u s = v s := by
  let y : {m : Fin n // vIdx ≤ m} → ℂ := fun m => u m.1 - v m.1
  have hAy : A.mulVec y = 0 := by
    ext s
    have hs : vIdx ≤ s.1 := s.2
    have h1 : tailLinear vIdx A u s.1 = ∑ m : {m : Fin n // vIdx ≤ m}, A s m * u m.1 := by
      simp only [tailLinear, Cn.mk_apply, hs, ↓reduceDIte]
    have h2 : tailLinear vIdx A v s.1 = ∑ m : {m : Fin n // vIdx ≤ m}, A s m * v m.1 := by
      simp only [tailLinear, Cn.mk_apply, hs, ↓reduceDIte]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, y]
    calc (∑ m : {m : Fin n // vIdx ≤ m}, A s m * (u m.1 - v m.1))
        = (∑ m : {m : Fin n // vIdx ≤ m}, A s m * u m.1) -
            (∑ m : {m : Fin n // vIdx ≤ m}, A s m * v m.1) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun m _ => by ring
      _ = tailLinear vIdx A u s.1 - tailLinear vIdx A v s.1 := by rw [h1, h2]
      _ = 0 := sub_eq_zero.mpr (huv s.1 hs)
  have hy0 : y = 0 := by
    calc y = (1 : Matrix {m : Fin n // vIdx ≤ m} {m : Fin n // vIdx ≤ m} ℂ).mulVec y :=
            (Matrix.one_mulVec y).symm
      _ = (AInv * A).mulVec y := by rw [hAInvA]
      _ = AInv.mulVec (A.mulVec y) := (Matrix.mulVec_mulVec y AInv A).symm
      _ = AInv.mulVec 0 := by rw [hAy]
      _ = 0 := Matrix.mulVec_zero AInv
  intro s hs
  exact sub_eq_zero.mp (congrFun hy0 ⟨s, hs⟩)

private theorem coordShear_fderiv_ne {n : ℕ} (k : Fin n) (a : ℂ) (h : Cn n → ℂ)
    (hd : DifferentiableAt ℂ (coordShear k a h) 0) {s : Fin n} (hsne : s ≠ k) (w : Cn n) :
    (fderiv ℂ (coordShear k a h) 0 w) s = w s := by
  have heq : (fun z => (EuclideanSpace.proj s : Cn n →L[ℂ] ℂ) (coordShear k a h z)) =
      (EuclideanSpace.proj s : Cn n →L[ℂ] ℂ) :=
    funext fun z => coordShear_apply_ne hsne a h z
  have hd1 : HasFDerivAt (fun z => (EuclideanSpace.proj s : Cn n →L[ℂ] ℂ) (coordShear k a h z))
      ((EuclideanSpace.proj s : Cn n →L[ℂ] ℂ).comp (fderiv ℂ (coordShear k a h) 0)) 0 :=
    (EuclideanSpace.proj s : Cn n →L[ℂ] ℂ).hasFDerivAt.comp 0 hd.hasFDerivAt
  rw [heq] at hd1
  exact DFunLike.congr_fun (hd1.unique (EuclideanSpace.proj s : Cn n →L[ℂ] ℂ).hasFDerivAt) w

private theorem coordShear_arg_diffAt {n : ℕ} (k : Fin n) (a : ℂ) (h : Cn n → ℂ)
    (hd : DifferentiableAt ℂ (coordShear k a h) 0) : DifferentiableAt ℂ h 0 := by
  have heq : h = fun z =>
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) (coordShear k a h z) -
        a * (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) z := by
    funext z
    change h z = coordShear k a h z k - a * z k
    rw [coordShear_apply_self]
    ring
  rw [heq]
  exact ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiableAt.comp 0 hd).sub
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiableAt.const_mul a)

private theorem coordShear_fderiv_self {n : ℕ} (k : Fin n) (a : ℂ) (h : Cn n → ℂ)
    (hd : DifferentiableAt ℂ (coordShear k a h) 0) (hdh : DifferentiableAt ℂ h 0) (w : Cn n) :
    (fderiv ℂ (coordShear k a h) 0 w) k = a * w k + fderiv ℂ h 0 w := by
  let pk : Cn n →L[ℂ] ℂ := EuclideanSpace.proj k
  have heq : (fun z => pk (coordShear k a h z)) = fun z => a * pk z + h z := by
    funext z
    exact coordShear_apply_self k a h z
  have hd1 : HasFDerivAt (fun z => pk (coordShear k a h z))
      (pk.comp (fderiv ℂ (coordShear k a h) 0)) 0 :=
    pk.hasFDerivAt.comp 0 hd.hasFDerivAt
  have hd2 : HasFDerivAt (fun z => a * pk z + h z)
      ((a • pk) + fderiv ℂ h 0) 0 :=
    (pk.hasFDerivAt.const_mul a).add hdh.hasFDerivAt
  rw [heq] at hd1
  have hfd := DFunLike.congr_fun (hd1.unique hd2) w
  simpa [pk] using hfd

private theorem fderiv_eq_sum_dz_zero {n : ℕ} {g : Cn n → ℂ} (hg : DifferentiableAt ℂ g 0)
    (w : Cn n) :
    fderiv ℂ g 0 w = ∑ s : Fin n, w s * dz s g 0 := by
  conv_lhs => rw [Cn.eq_sum_smul_e w]
  rw [_root_.map_sum (fderiv ℂ g 0)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(fderiv ℂ g 0).map_smul, smul_eq_mul, dz_of_differentiableAt_complex hg s]

private theorem s1_preliminaries {n T v p : ℕ} {Λ_ext : _root_.List ℝ} {K : ℕ → ℝ} {ε : ℝ}
    (sys : RescaledClass (n := n) T v p Λ_ext K ε) :
    let j₀ : Fin n := ⟨0, sys.n_pos⟩
    (∀ k : Fin n, dz k (cplx sys.s1) 0 = if k = j₀ then 1 else 0) ∧
    SatisfiesP1 T sys.s1 ∧
    (∀ k m : Fin n,
      dz k (dzbar m (cplx sys.s1)) 0 =
        (if k = m ∧ 1 ≤ m.val ∧ m.val ≤ p then 1 else 0) +
          dz k (dzbar m (cplx sys.R₁)) 0) ∧
    (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → SatisfiesP2At T j sys.s1) := by
  let j₀ : Fin n := ⟨0, sys.n_pos⟩
  have hre_cd : ContDiff ℝ ∞ (cplx (fun w : Cn n => 2 * (w j₀).re)) := by
    rw [cplx_two_re_eq]
    have h1 : ContDiff ℝ ∞ (fun w : Cn n => w j₀) :=
      ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    exact h1.add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1)
  have hnorm_cd : ∀ r : Fin n, ContDiff ℝ ∞ (cplx (fun w : Cn n => ‖w r‖ ^ 2)) := by
    intro r
    rw [cplx_normSq_eq]
    have h1 : ContDiff ℝ ∞ (fun w : Cn n => w r) :=
      ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    exact h1.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1)
  have hquad_cd : ContDiff ℝ ∞
      (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) := by
    have hfn :
        (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
          fun w => ∑ r : Fin n,
            (if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) w := by
      funext w; simp
    rw [hfn]
    exact ContDiff.sum fun r _ => by
      by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
      · simp only [hr, and_self, ↓reduceIte]; exact hnorm_cd r
      · simp only [hr, ↓reduceIte]; exact contDiff_const
  have hR1_sm : ContDiffOn ℝ ∞ sys.R₁ (unitPolydisc n) := sys.s2_smooth
  have hs1_sm : ContDiffOn ℝ ∞ sys.s1 (unitPolydisc n) := sys.smooth_s1
  have hs1_ev : cplx sys.s1 =ᶠ[nhds 0]
      cplx (fun w : Cn n => 2 * (w j₀).re) +
        (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) +
        cplx sys.R₁ := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    change cplx (sys.rSys j₀) w = _
    rw [cplx_apply, sys.s2_eq w hw]
    simp only [Pi.add_apply, Finset.sum_apply, cplx_apply, Complex.ofReal_add, Complex.ofReal_sum]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  have hR1_diff : DifferentiableAt ℝ (cplx sys.R₁) 0 :=
    (hR1_sm.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
      (by simp)
  have hR1_df_cplx : fderiv ℝ (cplx sys.R₁) 0 = 0 := by
    have hd : DifferentiableAt ℝ sys.R₁ 0 :=
      (hR1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
        (by simp)
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp (0 : Cn n) hd.hasFDerivAt).fderiv
    change fderiv ℝ (cplx sys.R₁) 0 = Complex.ofRealCLM.comp (fderiv ℝ sys.R₁ 0) at hc
    rw [hc, sys.s2_R1_dzero]
    ext w; simp
  have hdz_R1 : ∀ k : Fin n, dz k (cplx sys.R₁) 0 = 0 := fun k => by
    simp [dz, dzDir, hR1_df_cplx]
  have hs1_dz : ∀ k : Fin n, dz k (cplx sys.s1) 0 = if k = j₀ then 1 else 0 := by
    intro k
    rw [dz_congr_of_eventuallyEq hs1_ev k]
    rw [dz_add k ((hre_cd.contDiffAt.differentiableAt (by simp)).add
        (hquad_cd.contDiffAt.differentiableAt (by simp))) hR1_diff,
      dz_add k (hre_cd.contDiffAt.differentiableAt (by simp))
        (hquad_cd.contDiffAt.differentiableAt (by simp)),
      hdz_R1 k, add_zero, dz_two_re k j₀ 0]
    have hquad0 :
        dz k (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
          cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 = 0 := by
      have hsum_eq :
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
            fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) w := by
        funext w; simp
      rw [hsum_eq, ← wirt_unitMidx_left k,
        wirt_sum_on (unitMidx k) 0 Finset.univ (fun r _ => by
          split_ifs
          · exact (hnorm_cd r).contDiffOn
          · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [wirt_unitMidx_left k]
      split_ifs
      · rw [dz_norm_sq_eq]; simp
      · exact dz_const k 0 0
    rw [hquad0, add_zero]
    by_cases hk : k = j₀ <;> simp [hk, eq_comm]
  have hsm_re : SmoothNear (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 :=
    SmoothNear.of_contDiff hre_cd 0
  have hsm_quad : SmoothNear (∑ r : Fin n,
      if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 :=
    SmoothNear.of_contDiff hquad_cd 0
  have hsm_R1 : SmoothNear (cplx sys.R₁) 0 :=
    SmoothNear.of_contDiffOn hR1_sm.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
  have hs1_P1 : SatisfiesP1 T sys.s1 := by
    rw [satisfiesP1_iff (hn := sys.n_pos)]
    refine ⟨sys.s1_zero, by simpa [j₀] using hs1_dz j₀, ?_⟩
    intro α h1 hle hzero
    have hα0 : α j₀ = 0 := hzero j₀ le_rfl
    rw [wirt_congr_of_eventuallyEq α 0 hs1_ev,
      wirt_add α 0 (hsm_re.add hsm_quad) hsm_R1,
      wirt_add α 0 hsm_re hsm_quad,
      sys.s2_va α hα0 h1 hle, add_zero]
    obtain ⟨k, hk⟩ := exists_pos_of_one_le_midxAbs h1
    have hkj₀ : k ≠ j₀ := fun h => by rw [h, hα0] at hk; omega
    have hre0 : wirt α 0 (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 = 0 := by
      rw [wirt_split_dz hk hsm_re]
      have hdz0 : dz k (cplx (fun w : Cn n => 2 * (w j₀).re)) = fun _ => 0 := by
        funext w
        rw [dz_two_re]
        simp [hkj₀.symm]
      rw [hdz0]
      exact wirt_const_zero_apply _ _ 0
    have hquad0 : wirt α 0
        (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
          cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 = 0 := by
      have hsum_eq :
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
            fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) w := by
        funext w; simp
      rw [hsum_eq, wirt_sum_on α 0 Finset.univ (fun r _ => by
        split_ifs
        · exact (hnorm_cd r).contDiffOn
        · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
      · simp only [hr, and_self, ↓reduceIte]
        have hsm_r : SmoothNear (cplx (fun y : Cn n => ‖y r‖ ^ 2)) 0 :=
          SmoothNear.of_contDiff (hnorm_cd r) 0
        rw [wirt_split_dz hk hsm_r, dz_norm_sq_eq]
        by_cases hrk : r = k
        · simp only [hrk, ↓reduceIte]
          let α' : Fin n → ℕ := α - Pi.single k 1
          change wirt α' 0 (fun w => conj (w k)) 0 = 0
          by_cases hα' : 1 ≤ midxAbs α'
          · obtain ⟨l, hl⟩ := exists_pos_of_one_le_midxAbs hα'
            have hsm_conj : SmoothNear (fun w : Cn n => conj (w k)) 0 :=
              SmoothNear.of_contDiff ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp
                ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff) 0
            rw [wirt_split_dz hl hsm_conj]
            have hdz_conj0 : dz l (fun w : Cn n => conj (w k)) = fun _ => 0 := by
              funext w; exact dz_coord_conj l k w
            rw [hdz_conj0]
            exact wirt_const_zero_apply _ _ 0
          · have ha0 : α' = 0 := funext fun i => by
              have h0 : midxAbs α' = 0 := by omega
              have hle_i : α' i ≤ midxAbs α' :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              simp only [Pi.zero_apply]
              omega
            rw [ha0, wirt_zero]
            simp
        · simp only [hrk, ↓reduceIte]
          exact wirt_const_zero_apply _ _ 0
      · simp only [hr, ↓reduceIte]
        exact wirt_const_zero_apply _ _ 0
    rw [hre0, hquad0, add_zero]
  have hs1_split : ∀ k m : Fin n,
      dz k (dzbar m (cplx sys.s1)) 0 =
        (if k = m ∧ 1 ≤ m.val ∧ m.val ≤ p then 1 else 0) +
          dz k (dzbar m (cplx sys.R₁)) 0 := by
    intro k m
    have hw : dz k (dzbar m (cplx sys.s1)) 0 = wirt (unitMidx k) (unitMidx m) (cplx sys.s1) 0 := by
      rw [wirt_single_bar_eq, wirt_unitMidx_left]
    rw [hw, wirt_congr_of_eventuallyEq (unitMidx k) (unitMidx m) hs1_ev,
      wirt_add (unitMidx k) (unitMidx m) (hsm_re.add hsm_quad) hsm_R1,
      wirt_add (unitMidx k) (unitMidx m) hsm_re hsm_quad]
    have hre0 : wirt (unitMidx k) (unitMidx m) (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 = 0 := by
      rw [wirt_single_bar_eq, wirt_unitMidx_left]
      have hconst : dzbar m (cplx (fun w : Cn n => 2 * (w j₀).re)) =
          fun _ => if j₀ = m then (1 : ℂ) else 0 := by
        funext w; exact dzbar_two_re m j₀ w
      rw [hconst, dz_const]
    have hquad1 : wirt (unitMidx k) (unitMidx m)
        (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
          cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 =
          if k = m ∧ 1 ≤ m.val ∧ m.val ≤ p then 1 else 0 := by
      have hsum_eq :
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
            fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) w := by
        funext w; simp
      rw [hsum_eq, wirt_sum_on (unitMidx k) (unitMidx m) Finset.univ (fun r _ => by
        split_ifs
        · exact (hnorm_cd r).contDiffOn
        · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
      have hsingle : ∀ r : Fin n,
          wirt (unitMidx k) (unitMidx m) (if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) 0 =
            if r = m then (if k = m ∧ 1 ≤ m.val ∧ m.val ≤ p then (1 : ℂ) else 0) else 0 := by
        intro r
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
        by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
        · simp only [hr, and_self, ↓reduceIte, dz_dzbar_norm_sq]
          by_cases hrm : r = m <;> by_cases hkm : k = m
          · subst hrm; subst hkm; simp [hr]
          · subst hrm; simp [hkm, Ne.symm hkm]
          · subst hkm; simp [hrm]
          · simp [hrm]
        · simp only [hr, ↓reduceIte]
          have hdzb0 : dzbar m (0 : Cn n → ℂ) = 0 := by funext w; exact dzbar_const m 0 w
          rw [hdzb0]
          have hdz0 : dz k (0 : Cn n → ℂ) 0 = 0 := dz_const k 0 0
          rw [hdz0]
          by_cases hrm : r = m
          · subst hrm; simp [hr]
          · simp [hrm]
      simp_rw [hsingle]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hR1_w : wirt (unitMidx k) (unitMidx m) (cplx sys.R₁) 0 = dz k (dzbar m (cplx sys.R₁)) 0 := by
      rw [wirt_single_bar_eq, wirt_unitMidx_left]
    rw [hre0, hquad1, hR1_w, zero_add]
  have hs1_P2 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → SatisfiesP2At T j sys.s1 := by
    intro j hj1 hjp
    refine ⟨?_, ?_⟩
    · rw [hs1_split j j, sys.s2_vb j hj1 hjp]
      simp [hj1, hjp]
    · rw [satisfiesLJ_iff_unitMidx]
      intro α h1 hle hzero
      rw [wirt_congr_of_eventuallyEq α (unitMidx j) hs1_ev,
        wirt_add α (unitMidx j) (hsm_re.add hsm_quad) hsm_R1,
        wirt_add α (unitMidx j) hsm_re hsm_quad]
      have hR1_0 : wirt α (unitMidx j) (cplx sys.R₁) 0 = 0 := by
        rw [wirt_single_bar_eq]
        exact sys.s2_vc j α hj1 hjp hle hzero
      have hre0 : wirt α (unitMidx j) (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 = 0 := by
        rw [wirt_single_bar_eq]
        have hjj₀ : j₀ ≠ j := fun h => by
          have := congrArg Fin.val h
          dsimp [j₀] at this; omega
        have hdzb : dzbar j (cplx (fun w : Cn n => 2 * (w j₀).re)) = fun _ => 0 := by
          funext w; rw [dzbar_two_re]; simp [hjj₀]
        rw [hdzb]
        exact wirt_const_zero_apply _ _ 0
      have hquad0 : wirt α (unitMidx j)
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 = 0 := by
        have hsum_eq :
            (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
              fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
                cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) w := by
          funext w; simp
        rw [hsum_eq, wirt_sum_on α (unitMidx j) Finset.univ (fun r _ => by
          split_ifs
          · exact (hnorm_cd r).contDiffOn
          · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [wirt_single_bar_eq]
        by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
        · simp only [hr, and_self, ↓reduceIte]
          rw [dzbar_norm_sq_eq]
          by_cases hrj : r = j
          · simp only [hrj, ↓reduceIte]
            obtain ⟨k, hk⟩ := exists_pos_of_one_le_midxAbs h1
            have hkj : k ≠ j := fun h => by
              have := hzero k (by rw [h])
              omega
            have hsm_j : SmoothNear (fun w : Cn n => w j) 0 :=
              SmoothNear.of_contDiff
                ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff 0
            rw [wirt_split_dz hk hsm_j]
            have hdz_j0 : dz k (fun w : Cn n => w j) = fun _ => 0 := by
              funext w; rw [dz_coord]; simp [hkj.symm]
            rw [hdz_j0]
            exact wirt_const_zero_apply _ _ 0
          · simp only [hrj, ↓reduceIte]
            exact wirt_const_zero_apply _ _ 0
        · simp only [hr, ↓reduceIte]
          have hdzb0 : dzbar j (0 : Cn n → ℂ) = 0 := by funext w; exact dzbar_const j 0 w
          rw [hdzb0]
          exact wirt_const_zero_apply _ _ 0
      rw [hre0, hquad0, hR1_0, zero_add, add_zero]
  exact ⟨hs1_dz, hs1_P1, hs1_split, hs1_P2⟩

/-- [c87:aux:W7b-case-l2] Extension analysis in the length-`2` case `ℓ = |𝓛_θ| = 2`: `λ_{v+1} = 2`, `v = p + 1`, Levi lower bound `c_{v+1} ≥ c_{ℓ2}`, and rank-`(p + 1)` normal form after Lemma `c87:aux:W7b-N2`. -/
theorem caseLTwo (n T : ℕ) (K : ℕ → ℝ) :
    ∃ (ε₁ : ℝ) (c_l2 : ℝ → ℝ),
      ε₁ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      (∀ {c72 : ℝ}, 0 < c72 → 0 < c_l2 c72) ∧
      ∀ {v p : ℕ} {Λ_ext : _root_.List ℝ} {ε : ℝ}
        (sys : RescaledClass (n := n) T v p Λ_ext K ε),
        ε ≤ ε₁ →
        ∀ {U_θ : Set (Cn n)},
          IsOpen U_θ → (0 : Cn n) ∈ U_θ → U_θ ⊆ unitPolydisc n →
        ∀ {θ : Cn n},
          (∀ j : Fin n, j.val < v → θ j = 0) → ‖θ‖ = 1 →
        ∀ {Lθ : VField n},
          ContDiffOn ℝ ∞ Lθ U_θ →
          (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s) →
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            ∀ w ∈ U_θ, Lθ.apply (cplx (sys.rSys i)) w = 0) →
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ w ∈ U_θ,
              CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar (sys.L j)) w = 0) →
        ∀ {w_θ : C84.Word n} {c72 : ℝ},
          w_θ.length = 2 →
          w_θ.IsRangeWord (p + 1) v →
          w_θ.IsOrdered →
          1 ≤ w_θ.countIdx ⟨v, sys.hvn⟩ →
          (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
              (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1 →
          0 < c72 →
          c72 ≤
            ‖C84.evalListDdbar (cplx sys.s1)
              (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ) 0‖ →
        ∀ {A AInv : Matrix {i : Fin n // (⟨v, sys.hvn⟩ : Fin n) ≤ i}
            {i : Fin n // (⟨v, sys.hvn⟩ : Fin n) ≤ i} ℂ},
          A * AInv = 1 →
          AInv * A = 1 →
          (∀ s : {i : Fin n // (⟨v, sys.hvn⟩ : Fin n) ≤ i},
            A s ⟨⟨v, sys.hvn⟩, le_rfl⟩ = θ s.1) →
          let vIdx : Fin n := ⟨v, sys.hvn⟩
          let Γ : Cn n → Cn n := tailLinear vIdx A
          let ρ₁ : Cn n → ℝ := sys.s1 ∘ Γ
          let L'' : Fin n → VField n := fun j =>
            VField.pullback Γ (sharpFieldOf v sys.L Lθ j)
          (sys.lamNext = 2 ∧ v = p + 1) ∧
          (SatisfiesP1 T ρ₁ ∧
            (∀ j : Fin n, 1 ≤ j.val → j.val < v → SatisfiesP2At T j ρ₁) ∧
            c_l2 c72 ≤ (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re) ∧
          ∃ g : Cn n → ℂ,
            IsHolPolyFn g ∧
            g 0 = 0 ∧
            (∀ z w : Cn n, (∀ i : Fin n, v < i.val → z i = w i) → g z = g w) ∧
            (∀ ν : Fin n → ℕ, T - 1 < midxAbs ν → wirt ν 0 g = 0) ∧
            let c_v1 : ℝ := (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re
            let χ : Cn n → Cn n := coordShear vIdx ((Real.sqrt c_v1)⁻¹ : ℂ) g
            let rT1 : Cn n → ℝ := ρ₁ ∘ χ
            let LT : Fin n → VField n := fun j => VField.pullback χ (L'' j)
            AdmissibleMap vIdx χ ∧
            SatisfiesP1 T rT1 ∧
            (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p + 1 → SatisfiesP2At T j rT1) ∧
            CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0 =
              CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0 ∧
            c72 ≤
              (CVField.ddbar (cplx rT1)
                (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0).re ∧
            c72 ≤
              ‖CVField.ddbar (cplx rT1)
                (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0‖ ∧
            (K 0)⁻¹ * Real.sqrt (c_l2 c72) ≤
              ‖(leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt sys.hpv sys.hvn) 0).det‖ := by
  let C_denom : ℝ :=
    1 + (n : ℝ) ^ 6 * ((n.factorial : ℝ) ^ 2) * (max 1 (K 0)) ^ (2 * n + 2) * max 0 (K 2)
  have hC_denom_pos : 0 < C_denom := by
    dsimp only [C_denom]
    positivity
  refine ⟨(1 / 2 : ℝ), fun c72 => c72 / C_denom, ⟨by norm_num, le_rfl⟩,
    fun hc => div_pos hc hC_denom_pos, ?_⟩
  intro v p Λ_ext ε sys _hε U_θ hU_θ h0_U hU_sub θ hθ_head _hθ_norm
    Lθ hLθ_sm hLθ_tail hLθ_tang hLθ_orth w_θ c72
    hw_len hw_range _hw_ord _hw_cnt hw_wt hc72 hw_amp
    A AInv hAAInv hAInvA hA_col vIdx Γ ρ₁ L''
  -- Preliminaries: `2 ≤ T`, `AdmissibleMap vIdx Γ`, `(S2)` derivatives of `s_1`, `(P1)` & `(P2)` for `s_1`.
  have hT2 : 2 ≤ T := by
    have h2 : (2 : ℝ) ≤ (T : ℝ) := sys.two_le_lamNext.trans sys.lamNext_le_T
    exact_mod_cast h2
  have hA_unit : IsUnit A := ⟨⟨A, AInv, hAAInv, hAInvA⟩, rfl⟩
  have hΓ_adm : AdmissibleMap vIdx Γ :=
    AdmissibleMap.tailLinear_of_isUnit vIdx hA_unit
  have hΓ_e : Γ (Cn.e vIdx) = θ := by
    apply Cn.ext
    intro j
    by_cases hj : vIdx ≤ j
    · simp only [Γ, tailLinear, Cn.mk_apply, hj, ↓reduceDIte]
      have hsum : (∑ m : {i : Fin n // vIdx ≤ i},
          A ⟨j, hj⟩ m * (Cn.e vIdx : Cn n) m.1) = A ⟨j, hj⟩ ⟨vIdx, le_rfl⟩ := by
        rw [Finset.sum_eq_single ⟨vIdx, le_rfl⟩]
        · simp
        · intro m _ hm
          have hm_ne : m.1 ≠ vIdx := fun h => hm (Subtype.ext h)
          simp [hm_ne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum, hA_col ⟨j, hj⟩]
    · have hj_lt : j.val < v := not_le.mp hj
      have hj_ne : j ≠ vIdx := fun h => hj_lt.ne (congrArg Fin.val h)
      simp [Γ, tailLinear, hj, hj_ne, hθ_head j hj_lt]
  have hΓ_lin : ∃ L_Γ : Cn n →L[ℂ] Cn n, ∀ ζ : Cn n, Γ ζ = L_Γ ζ := by
    let L0 : Cn n →ₗ[ℂ] Cn n :=
      { toFun := Γ
        map_add' := fun x y => by
          apply Cn.ext; intro j
          by_cases hj : vIdx ≤ j
          · simp [Γ, tailLinear, hj, mul_add, Finset.sum_add_distrib]
          · simp [Γ, tailLinear, hj]
        map_smul' := fun c x => by
          apply Cn.ext; intro j
          by_cases hj : vIdx ≤ j
          · simp only [Γ, tailLinear, Cn.mk_apply, hj, ↓reduceDIte, RingHom.id_apply,
              PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
          · simp [Γ, tailLinear, hj] }
    exact ⟨L0.toContinuousLinearMap, fun _ => rfl⟩
  have hΓ_fderiv : fderiv ℂ Γ 0 (Cn.e vIdx) = θ := by
    obtain ⟨L_Γ, hL_eq⟩ := hΓ_lin
    have hΓ_eq : Γ = fun ζ => L_Γ ζ := funext hL_eq
    rw [hΓ_eq, L_Γ.fderiv, ← hL_eq, hΓ_e]
  let j₀ : Fin n := ⟨0, sys.n_pos⟩
  have hR1_sm : ContDiffOn ℝ ∞ sys.R₁ (unitPolydisc n) := sys.s2_smooth
  have hs1_sm : ContDiffOn ℝ ∞ sys.s1 (unitPolydisc n) := sys.smooth_s1
  obtain ⟨hs1_dz, hs1_P1, hs1_split, hs1_P2⟩ := s1_preliminaries sys
  have hLθ_0 : Lθ.coeff j₀ 0 = 0 := by
    have htan := hLθ_tang j₀ (Or.inl rfl) 0 h0_U
    rw [VField.apply_def] at htan
    have hsum : (∑ k : Fin n, Lθ 0 k * dz k (cplx (sys.rSys j₀)) 0) = Lθ.coeff j₀ 0 := by
      change (∑ k : Fin n, Lθ 0 k * dz k (cplx sys.s1) 0) = Lθ 0 j₀
      rw [Finset.sum_eq_single j₀]
      · simp [hs1_dz j₀, j₀]
      · intro k _ hkj; have hkj' : k ≠ ⟨0, sys.n_pos⟩ := hkj; simp [hs1_dz k, hkj']
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [hsum] at htan
    exact htan
  have hL_0 : ∀ j : Fin n, 1 ≤ j.val → j.val < v → (sys.L j).coeff j₀ 0 = 0 := by
    intro j hj1 hjv
    have htan := sys.s5_tang j j₀ hj1 hjv (Or.inl rfl) (Fin.lt_def.mpr (by dsimp [j₀]; omega))
      0 zero_mem_unitPolydisc
    rw [VField.apply_def] at htan
    have hsum : (∑ k : Fin n, (sys.L j) 0 k * dz k (cplx (sys.rSys j₀)) 0) =
        (sys.L j).coeff j₀ 0 := by
      change (∑ k : Fin n, (sys.L j) 0 k * dz k (cplx sys.s1) 0) = (sys.L j) 0 j₀
      rw [Finset.sum_eq_single j₀]
      · simp [hs1_dz j₀, j₀]
      · intro k _ hkj; have hkj' : k ≠ ⟨0, sys.n_pos⟩ := hkj; simp [hs1_dz k, hkj']
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [hsum] at htan
    exact htan
  -- Step 1: `ℓ = 2` weight-1 implies both letters have index `v`, `λ_{v+1} = 2`, `v = p + 1`,
  -- and `|∂∂̄ s_1(L_θ, L̄_θ)(0)| ≥ c_{7.2}`.
  have hstep1 : sys.lamNext = 2 ∧ v = p + 1 ∧
      c72 ≤ ‖CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0‖ := by
    have hv_eq : v = p + 1 := by
      by_contra hne
      have hp1_lt_v : p + 1 < v := Nat.lt_of_le_of_ne sys.hpv (Ne.symm hne)
      have hlam_ge3 := (lambdaGeThree sys).1
      have hp1_len : p + 1 < Λ_ext.length := by rw [sys.hΛ_len]; omega
      have hge3_p1 : (3 : ℝ) ≤ Λ_ext[p + 1]'hp1_len := hlam_ge3 (p + 1) le_rfl hp1_lt_v
      have hterm_le : ∀ μ : Fin n,
          (if p + 1 ≤ μ.val ∧ μ.val ≤ v then
            (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) ≤
          (w_θ.countIdx μ : ℝ) / 3 := by
        intro μ
        by_cases hμ : p + 1 ≤ μ.val ∧ μ.val ≤ v
        · simp only [hμ, and_self, ↓reduceIte]
          have hμ_len : μ.val < Λ_ext.length := by rw [sys.hΛ_len]; omega
          have hmono := mono_of_mem_GammaPrime sys.hΛ_mem hp1_len hμ_len hμ.1
          have hgetD : Λ_ext.getD μ.val 0 = Λ_ext[μ.val]'hμ_len := by simp [hμ_len]
          rw [hgetD]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (hge3_p1.trans hmono)
        · simp only [hμ, ↓reduceIte]
          positivity
      have hsum_le : (1 : ℝ) ≤ (w_θ.length : ℝ) / 3 := by
        calc (1 : ℝ)
            = ∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
                (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0 := hw_wt.symm
          _ ≤ ∑ μ : Fin n, (w_θ.countIdx μ : ℝ) / 3 := Finset.sum_le_sum fun μ _ => hterm_le μ
          _ = (∑ μ : Fin n, (w_θ.countIdx μ : ℝ)) / 3 := (Finset.sum_div _ _ _).symm
          _ = (w_θ.length : ℝ) / 3 := by
              congr 1
              exact_mod_cast sum_countIdx_eq_length w_θ
      rw [hw_len] at hsum_le
      norm_num at hsum_le
    have hall_v : ∀ x ∈ w_θ, x.1 = vIdx := by
      intro x hx
      have hxb := hw_range.2 x hx
      exact Fin.ext (by dsimp [vIdx]; omega)
    have hcnt_v : w_θ.countIdx vIdx = 2 := by
      rw [← hw_len]
      simp only [C84.Word.countIdx, _root_.List.length_filter_eq_length_iff, decide_eq_true_eq]
      exact hall_v
    have hcnt_ne : ∀ μ : Fin n, μ ≠ vIdx → w_θ.countIdx μ = 0 := by
      intro μ hμ
      simp only [C84.Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff,
        decide_eq_true_eq]
      intro x hx hxv
      exact hμ (hxv.symm.trans (hall_v x hx))
    have hwt_v : (2 : ℝ) / sys.lamNext = 1 := by
      have hsum_v :
          (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
            (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) =
            (w_θ.countIdx vIdx : ℝ) / Λ_ext.getD vIdx.val 0 := by
        refine (Finset.sum_eq_single vIdx (fun μ _ hμ => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
        · split_ifs
          · simp [hcnt_ne μ hμ]
          · rfl
        · have hv_cond : p + 1 ≤ vIdx.val ∧ vIdx.val ≤ v := by
            dsimp [vIdx]; have := sys.hpv; omega
          simp [hv_cond]
      have hv_len : v < Λ_ext.length := by rw [sys.hΛ_len]; exact Nat.lt_succ_self v
      have hgetD : Λ_ext.getD vIdx.val 0 = sys.lamNext := by
        change Λ_ext.getD v 0 = Λ_ext[v]'hv_len
        simp [hv_len]
      rw [hsum_v, hcnt_v, hgetD] at hw_wt
      exact_mod_cast hw_wt
    have hlam2 : sys.lamNext = 2 := by
      have hpos : (0 : ℝ) < sys.lamNext := lt_of_lt_of_le (by norm_num) sys.two_le_lamNext
      have h := (div_eq_iff hpos.ne').mp hwt_v
      linarith
    have hddbar_le :
        c72 ≤ ‖CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0‖ := by
      rcases w_θ with _ | ⟨⟨a, ba⟩, _ | ⟨⟨b, bb⟩, _ | _⟩⟩
      · simp at hw_len
      · simp at hw_len
      · have ha : a = vIdx := hall_v (a, ba) (by simp)
        have hb : b = vIdx := hall_v (b, bb) (by simp)
        subst ha; subst hb
        have hsharp : sharpFieldOf v sys.L Lθ vIdx = Lθ := by simp [sharpFieldOf, vIdx]
        rw [C84.Word.realize] at hw_amp
        simp only [_root_.List.map_cons, _root_.List.map_nil, hsharp,
          C84.evalListDdbar_pair] at hw_amp
        cases ba <;> cases bb
        · simp only [Bool.false_eq_true, ↓reduceIte, CVField.ddbar, CVField.ofHol_hol,
            CVField.ofHol_bar, Pi.zero_apply, leviAt_def, sub_self, norm_zero] at hw_amp
          linarith
        · exact hw_amp
        · have hneg : CVField.ddbar (cplx sys.s1) (CVField.ofBar Lθ) (CVField.ofHol Lθ) 0 =
              -CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0 := by
            simp [CVField.ddbar, leviAt_def]
          simpa [hneg, norm_neg] using hw_amp
        · simp only [↓reduceIte, CVField.ddbar, CVField.ofBar_hol, CVField.ofBar_bar,
            Pi.zero_apply, leviAt_def, sub_self, norm_zero] at hw_amp
          linarith
      · simp at hw_len
    exact ⟨hlam2, hv_eq, hddbar_le⟩
  -- Step 2: `ρ_1 = s_1 ∘ Γ` satisfies `(P1)` and `(P2)` for `j < v` (i.e. `j ≤ p`).
  have hstep2 : SatisfiesP1 T ρ₁ ∧
      ∀ j : Fin n, 1 ≤ j.val → j.val < v → SatisfiesP2At T j ρ₁ := by
    have hsh := (shear T hΓ_adm).1
    have hs1_cT : ContDiffAt ℝ (T + 1 : ℕ) sys.s1 0 :=
      (hs1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le (by simp)
    have hs1_c1 : ContDiffAt ℝ (1 : ℕ) sys.s1 0 :=
      (hs1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le (by simp)
    have hs1_c2 : ContDiffAt ℝ (2 : ℕ) sys.s1 0 :=
      (hs1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le (by simp)
    have hj0_lt : j₀ < vIdx := Fin.lt_def.mpr (by dsimp [j₀, vIdx]; exact Nat.pos_of_ne_zero (by have := sys.hpv; omega))
    have hsh0 := hsh j₀ hj0_lt (f := sys.s1)
    have hP1_ρ1 : SatisfiesP1 T ρ₁ := by
      rw [satisfiesP1_iff (hn := sys.n_pos)]
      have h0 : ρ₁ 0 = 0 := by
        change (sys.s1 ∘ Γ) 0 = 0
        rw [hsh0.2.2.1]
        exact sys.s1_zero
      have hdz : dz j₀ (cplx ρ₁) 0 = 1 := by
        rw [hsh0.2.2.2.1 hs1_c1]
        exact hs1_dz j₀
      have hPJ : SatisfiesPJ T j₀ ρ₁ :=
        hsh0.1 hs1_cT ((satisfiesP1_iff (hn := sys.n_pos) T sys.s1).mp hs1_P1).2.2
      exact ⟨h0, hdz, hPJ⟩
    refine ⟨hP1_ρ1, ?_⟩
    intro j hj1 hjv
    have hj_lt : j < vIdx := Fin.lt_def.mpr hjv
    have hjp : j.val ≤ p := by omega
    have hshj := hsh j hj_lt (f := sys.s1)
    have hj_P2 := hs1_P2 j hj1 hjp
    exact ⟨by rw [hshj.2.2.2.2 hs1_c2]; exact hj_P2.1, hshj.2.1 hs1_cT hj_P2.2⟩
  -- Step 3: Levi matrix of `s_1` at `0` on `{dw_1 = 0}` is `diag(I_p, Q)` with `Q ≥ 0` and `‖Q‖ ≤ K_2`.
  let m : ℕ := n - v
  let Q : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
    dz ⟨v + j.val, by omega⟩ (dzbar ⟨v + i.val, by omega⟩ (cplx sys.s1)) 0
  have hstep3 :
      (∀ a b : Fin n,
        conj (dz a (dzbar b (cplx sys.s1)) 0) = dz b (dzbar a (cplx sys.s1)) 0) ∧
      (∀ k i : Fin n, 1 ≤ k.val → k.val ≤ p → 1 ≤ i.val → i.val ≤ p →
        dz k (dzbar i (cplx sys.s1)) 0 = if k = i then 1 else 0) ∧
      (∀ i k : Fin n, 1 ≤ i.val → i.val ≤ p → v ≤ k.val →
        dz k (dzbar i (cplx sys.s1)) 0 = 0 ∧ dz i (dzbar k (cplx sys.s1)) 0 = 0) ∧
      Q.PosSemidef ∧
      (∀ i j : Fin m, ‖Q i j‖ ≤ K 2) := by
    have hconj : ∀ a b : Fin n,
        conj (dz a (dzbar b (cplx sys.s1)) 0) = dz b (dzbar a (cplx sys.s1)) 0 := by
      intro a b
      have h1 : dz a (dzbar b (cplx sys.s1)) 0 = wirt (unitMidx a) (unitMidx b) (cplx sys.s1) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      have h2 : dz b (dzbar a (cplx sys.s1)) 0 = wirt (unitMidx b) (unitMidx a) (cplx sys.s1) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [h1, h2]
      exact Catlin.Cited.leibnizWirtinger_conj_cplx_on isOpen_unitPolydisc hs1_sm
        (unitMidx a) (unitMidx b) (by simp) zero_mem_unitPolydisc
    have hR1_conj : ∀ a b : Fin n,
        conj (dz a (dzbar b (cplx sys.R₁)) 0) = dz b (dzbar a (cplx sys.R₁)) 0 := by
      intro a b
      have h1 : dz a (dzbar b (cplx sys.R₁)) 0 = wirt (unitMidx a) (unitMidx b) (cplx sys.R₁) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      have h2 : dz b (dzbar a (cplx sys.R₁)) 0 = wirt (unitMidx b) (unitMidx a) (cplx sys.R₁) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [h1, h2]
      exact Catlin.Cited.leibnizWirtinger_conj_cplx_on isOpen_unitPolydisc hR1_sm
        (unitMidx a) (unitMidx b) (by simp) zero_mem_unitPolydisc
    have hR1_off : ∀ i k : Fin n, 1 ≤ i.val → i.val ≤ p → i < k →
        dz k (dzbar i (cplx sys.R₁)) 0 = 0 := by
      intro i k hi1 hip hik
      have hvc := sys.s2_vc i (unitMidx k) hi1 hip (by simp; omega)
        (fun l hli => unitMidx_ne (lt_of_le_of_lt hli hik).ne)
      simpa [wirt_unitMidx_left] using hvc
    have hIp : ∀ k i : Fin n, 1 ≤ k.val → k.val ≤ p → 1 ≤ i.val → i.val ≤ p →
        dz k (dzbar i (cplx sys.s1)) 0 = if k = i then 1 else 0 := by
      intro k i hk1 hkp hi1 hip
      rw [hs1_split k i]
      simp only [hi1, hip, and_self, and_true]
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · have hzero : dz k (dzbar i (cplx sys.R₁)) 0 = 0 := by
          rw [← Complex.conj_conj (dz k (dzbar i (cplx sys.R₁)) 0), hR1_conj k i,
            hR1_off k i hk1 hkp hlt, map_zero]
        simp [hlt.ne, hzero]
      · simp [sys.s2_vb k hk1 hkp]
      · simp [hgt.ne', hR1_off i k hi1 hip hgt]
    have hoff : ∀ i k : Fin n, 1 ≤ i.val → i.val ≤ p → v ≤ k.val →
        dz k (dzbar i (cplx sys.s1)) 0 = 0 ∧ dz i (dzbar k (cplx sys.s1)) 0 = 0 := by
      intro i k hi1 hip hkv
      have hik : i < k := Fin.lt_def.mpr (by omega)
      have hki0 : dz k (dzbar i (cplx sys.s1)) 0 = 0 := by
        rw [hs1_split k i]
        simp only [hik.ne', false_and, ↓reduceIte, zero_add]
        exact hR1_off i k hi1 hip hik
      exact ⟨hki0, by rw [← hconj k i, hki0, map_zero]⟩
    have hQ_herm : Q.IsHermitian := by
      ext i j
      change conj (Q j i) = Q i j
      dsimp only [Q, Matrix.of_apply]
      exact hconj ⟨v + i.val, by omega⟩ ⟨v + j.val, by omega⟩
    have hQ_psd : Q.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ_herm fun x => ?_
      let V : Cn n := Cn.mk fun k =>
        if hk : v ≤ k.val then x ⟨k.val - v, by omega⟩ else 0
      have hV0 : V j₀ = 0 := by
        have hv0 : ¬ v ≤ j₀.val := by change ¬ v ≤ 0; omega
        simp [V, hv0]
      have hdAt : dAt (cplx sys.s1) 0 V = 0 := by
        rw [dAt_def]
        have hsum : (∑ k : Fin n, dz k (cplx sys.s1) 0 * V k) = V j₀ := by
          rw [Finset.sum_eq_single j₀]
          · simp [hs1_dz j₀, j₀]
          · intro k _ hkj; have hkj' : k ≠ ⟨0, sys.n_pos⟩ := hkj; simp [hs1_dz k, hkj']
          · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
        rw [hsum, hV0]
      have hpsc : 0 ≤ (leviAt (cplx sys.s1) 0 V V).re :=
        sys.s10_leviAt zero_mem_unitPolydisc sys.s1_zero hdAt
      have hdot_eq : star x ⬝ᵥ Q.mulVec x = leviAt (cplx sys.s1) 0 V V := by
        have hht := leviAt_head_tail hstep1.2.1 sys.hvn hIp hoff hV0 hV0
        have hhead0 :
            (∑ i : Fin p, V ⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ *
              conj (V ⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnv : ¬ v ≤ (⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ : Fin n).val := by
            have := i.isLt; have := hstep1.2.1; dsimp; omega
          simp [V, hnv]
        rw [hht, hhead0, zero_add]
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hvi : v ≤ (⟨v + i.val, by omega⟩ : Fin n).val := by dsimp; omega
        have hvj : v ≤ (⟨v + j.val, by omega⟩ : Fin n).val := by dsimp; omega
        have hVi : V ⟨v + i.val, by omega⟩ = x i := by
          simp only [V, hvi, ↓reduceDIte]; congr 1; ext; dsimp; omega
        have hVj : V ⟨v + j.val, by omega⟩ = x j := by
          simp only [V, hvj, ↓reduceDIte]; congr 1; ext; dsimp; omega
        rw [hVi, hVj]
        change conj (x i) * (Q i j * x j) = Q i j * x j * conj (x i)
        ring
      have him : (star x ⬝ᵥ Q.mulVec x).im = 0 := by
        have hconj_dot : conj (star x ⬝ᵥ Q.mulVec x) = star x ⬝ᵥ Q.mulVec x := by
          change star (star x ⬝ᵥ Q.mulVec x) = star x ⬝ᵥ Q.mulVec x
          conv_lhs =>
            rw [Matrix.star_dotProduct, Matrix.star_mulVec, star_star, hQ_herm.eq,
              ← Matrix.dotProduct_mulVec]
        exact Complex.conj_eq_iff_im.mp hconj_dot
      rw [RCLike.nonneg_iff]
      refine ⟨?_, him⟩
      rw [hdot_eq]
      exact hpsc
    have hQ_bd : ∀ i j : Fin m, ‖Q i j‖ ≤ K 2 := by
      intro i j
      dsimp only [Q, Matrix.of_apply]
      have hw_eq : dz ⟨v + j.val, by omega⟩ (dzbar ⟨v + i.val, by omega⟩ (cplx sys.s1)) 0 =
          wirt (unitMidx ⟨v + j.val, by omega⟩) (unitMidx ⟨v + i.val, by omega⟩) (cplx sys.s1) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [hw_eq]
      have hb := sys.s1_bound_s j₀ (Or.inl rfl)
        (unitMidx ⟨v + j.val, by omega⟩) (unitMidx ⟨v + i.val, by omega⟩)
        0 zero_mem_unitPolydisc
      simp only [midxAbs_unitMidx] at hb
      exact hb
    exact ⟨hconj, hIp, hoff, hQ_psd, hQ_bd⟩
  -- Step 4: `B̄ a'(0) = -(b̄^j_t(0) (Q θ)_t)_j` and bound on `|a'(0)|^2`.
  let B : Matrix (Fin p) (Fin p) ℂ :=
    leviSubmatrix sys.L p (Nat.lt_of_lt_of_le sys.hpv (Nat.le_of_lt sys.hvn)) 0
  let Bbar : Matrix (Fin p) (Fin p) ℂ := B.map (starRingEnd ℂ)
  let a' : Fin p → ℂ := fun i => Lθ.coeff ⟨i.val + 1, by have := sys.p_lt_n; omega⟩ 0
  let θ_tail : Cn m := Cn.mk fun i => θ ⟨v + i.val, by omega⟩
  have hstep4 :
      (∀ j : Fin p,
        Bbar.mulVec a' j =
          -∑ i : Fin m,
            conj ((sys.L ⟨j.val + 1, by have := sys.p_lt_n; omega⟩).coeff
              ⟨v + i.val, by omega⟩ 0) *
              Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail i) ∧
      (∑ i : Fin p, ‖a' i‖ ^ 2) ≤
        (n : ℝ) ^ 5 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (2 * n + 2) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ ^ 2 := by
    have heq_sys : ∀ j : Fin p,
        Bbar.mulVec a' j =
          -∑ i : Fin m,
            conj ((sys.L ⟨j.val + 1, by have := sys.p_lt_n; omega⟩).coeff
              ⟨v + i.val, by omega⟩ 0) *
              Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail i := by
      intro j
      let j' : Fin n := ⟨j.val + 1, by have := sys.p_lt_n; omega⟩
      have hj'1 : 1 ≤ j'.val := by dsimp [j']; omega
      have hj'p : j'.val ≤ p := by dsimp [j']; omega
      have hj'v : j'.val < v := by dsimp [j']; omega
      have horth := hLθ_orth j' hj'1 hj'p 0 h0_U
      rw [CVField.ddbar_ofHol_ofBar,
        leviAt_head_tail hstep1.2.1 sys.hvn hstep3.2.1 hstep3.2.2.1 hLθ_0
          (hL_0 j' hj'1 hj'v)] at horth
      have hhead :
          (∑ i : Fin p, Lθ 0 ⟨i.val + 1, by have := sys.p_lt_n; omega⟩ *
              conj (sys.L j' 0 ⟨i.val + 1, by have := sys.p_lt_n; omega⟩)) =
            Bbar.mulVec a' j := by
        simp only [Matrix.mulVec, dotProduct, Bbar, Matrix.map_apply, B, leviSubmatrix_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change Lθ.coeff ⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ 0 *
            conj ((sys.L j').coeff ⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ 0) =
          conj ((sys.L j').coeff ⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ 0) * a' i
        ring
      have htail :
          (∑ i : Fin m, ∑ k : Fin m,
              dz ⟨v + k.val, by have := k.isLt; dsimp [m] at this; omega⟩
                (dzbar ⟨v + i.val, by have := i.isLt; dsimp [m] at this; omega⟩ (cplx sys.s1)) 0 *
                Lθ 0 ⟨v + k.val, by have := k.isLt; dsimp [m] at this; omega⟩ *
                conj (sys.L j' 0 ⟨v + i.val, by have := i.isLt; dsimp [m] at this; omega⟩)) =
            ∑ i : Fin m, conj ((sys.L j').coeff ⟨v + i.val, by omega⟩ 0) *
              Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hclm : Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail i =
            ∑ k : Fin m, Q i k * θ_tail k := by
          rw [Matrix.ofLp_toEuclideanCLM]; rfl
        rw [hclm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hLk : Lθ 0 ⟨v + k.val, by have := k.isLt; dsimp [m] at this; omega⟩ =
            θ ⟨v + k.val, by have := k.isLt; dsimp [m] at this; omega⟩ :=
          hLθ_tail ⟨v + k.val, by have := k.isLt; dsimp [m] at this; omega⟩
            (by dsimp; omega) 0 h0_U
        rw [hLk]
        change Q i k * θ_tail k * conj ((sys.L j').coeff ⟨v + i.val, by omega⟩ 0) =
          conj ((sys.L j').coeff ⟨v + i.val, by omega⟩ 0) * (Q i k * θ_tail k)
        ring
      rw [hhead, htail] at horth
      exact eq_neg_of_add_eq_zero_left horth
    refine ⟨heq_sys, ?_⟩
    let rhs : Fin p → ℂ := fun j =>
      -∑ i : Fin m,
        conj ((sys.L ⟨j.val + 1, by have := sys.p_lt_n; omega⟩).coeff
          ⟨v + i.val, by omega⟩ 0) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail i
    have hK0_nn : 0 ≤ K 0 := sys.K0_pos.le
    have hBbar_det : (K 0)⁻¹ ≤ ‖Bbar.det‖ := by
      have hdet_eq : Bbar.det = conj B.det := (RingHom.map_det (starRingEnd ℂ) B).symm
      rw [hdet_eq, RCLike.norm_conj]
      exact sys.s4_det
    have hBbar_det_ne : Bbar.det ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le sys.K0_inv_pos hBbar_det)
    have hBbar_entry : ∀ r c : Fin p, ‖Bbar r c‖ ≤ K 0 := by
      intro r c
      dsimp only [Bbar, Matrix.map_apply, B, leviSubmatrix_apply]
      rw [RCLike.norm_conj]
      have hb := sys.s1_bound_b ⟨r.val + 1, by have := sys.p_lt_n; omega⟩
        ⟨c.val + 1, by have := sys.p_lt_n; omega⟩ (by dsimp; omega) (by dsimp; omega)
        0 0 0 zero_mem_unitPolydisc
      simpa using hb
    have hBbar_inv : ∀ r c : Fin p, ‖Bbar⁻¹ r c‖ ≤ (n.factorial : ℝ) * (K 0) ^ n := by
      intro r c
      have hcr := Catlin.Cited.cramer_norm_inv_apply_le Bbar (by linarith [sys.hK0])
        hBbar_entry sys.K0_inv_pos hBbar_det r c
      have hpfac : ((p - 1).factorial : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by have := sys.p_lt_n; omega)
      have hp_pow : (K 0) ^ (p - 1) ≤ (K 0) ^ (n - 1) :=
        pow_le_pow_right₀ sys.hK0 (by have := sys.p_lt_n; omega)
      have hk_pow : (K 0) ^ (n - 1) * K 0 ≤ (K 0) ^ n := by
        have hn1 : 1 ≤ n := sys.one_le_n
        rw [← pow_succ, Nat.sub_add_cancel hn1]
      have hnum :
          (((Fintype.card (Fin p) - 1).factorial : ℝ) * (K 0) ^ (Fintype.card (Fin p) - 1)) /
            (K 0)⁻¹ ≤ (n.factorial : ℝ) * (K 0) ^ n := by
        rw [Fintype.card_fin, div_inv_eq_mul]
        calc (((p - 1).factorial : ℝ) * (K 0) ^ (p - 1)) * K 0
            ≤ ((n.factorial : ℝ) * (K 0) ^ (n - 1)) * K 0 := by
                gcongr
          _ = (n.factorial : ℝ) * ((K 0) ^ (n - 1) * K 0) := by ring
          _ ≤ (n.factorial : ℝ) * (K 0) ^ n := by gcongr
      exact hcr.trans hnum
    have hrhs_bd : ∀ j : Fin p,
        ‖rhs j‖ ≤ (n : ℝ) * K 0 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ := by
      intro j
      dsimp only [rhs]
      rw [norm_neg]
      have hsum_bd :
          ‖∑ i : Fin m,
            conj ((sys.L ⟨j.val + 1, by have := sys.p_lt_n; omega⟩).coeff
              ⟨v + i.val, by omega⟩ 0) *
              Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail i‖ ≤
            ∑ i : Fin m, K 0 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, RCLike.norm_conj]
        have hb := sys.s1_bound_b ⟨j.val + 1, by have := sys.p_lt_n; omega⟩
          ⟨v + i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          0 0 0 zero_mem_unitPolydisc
        have hcoord := Catlin.Cited.cramer_cn_coord_norm_le
          (Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail) i
        exact mul_le_mul (by simpa using hb) hcoord (norm_nonneg _) sys.K0_pos.le
      refine hsum_bd.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n v
      have hnn : 0 ≤ K 0 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ :=
        mul_nonneg sys.K0_pos.le (norm_nonneg _)
      calc (m : ℝ) * (K 0 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖)
          ≤ (n : ℝ) * (K 0 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖) :=
            mul_le_mul_of_nonneg_right hm_le hnn
        _ = (n : ℝ) * K 0 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ := by ring
    have ha'_eq : a' = Bbar⁻¹.mulVec rhs :=
      (Catlin.Cited.cramer_mulVec_eq_iff hBbar_det_ne a' rhs).mp (funext heq_sys)
    have ha'_bd : ∀ i : Fin p,
        ‖a' i‖ ≤ (n : ℝ) ^ 2 * (n.factorial : ℝ) * (K 0) ^ (n + 1) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ := by
      intro i
      rw [ha'_eq]
      change ‖∑ j : Fin p, Bbar⁻¹ i j * rhs j‖ ≤ _
      have hsum :
          ‖∑ j : Fin p, Bbar⁻¹ i j * rhs j‖ ≤
            ∑ _j : Fin p, ((n.factorial : ℝ) * (K 0) ^ n) *
              ((n : ℝ) * K 0 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hBbar_inv i j) (hrhs_bd j) (norm_nonneg _)
          (by positivity)
      refine hsum.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hp_le : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast sys.p_lt_n.le
      calc (p : ℝ) * (((n.factorial : ℝ) * (K 0) ^ n) *
              ((n : ℝ) * K 0 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖))
          ≤ (n : ℝ) * (((n.factorial : ℝ) * (K 0) ^ n) *
              ((n : ℝ) * K 0 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖)) :=
            mul_le_mul_of_nonneg_right hp_le (by positivity)
        _ = (n : ℝ) ^ 2 * (n.factorial : ℝ) * (K 0) ^ (n + 1) *
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ := by
            rw [pow_succ]; ring
    have hsum_sq :
        (∑ i : Fin p, ‖a' i‖ ^ 2) ≤
          ∑ _i : Fin p, ((n : ℝ) ^ 2 * (n.factorial : ℝ) * (K 0) ^ (n + 1) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (ha'_bd i) 2
    refine hsum_sq.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp_le : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast sys.p_lt_n.le
    calc (p : ℝ) * ((n : ℝ) ^ 2 * (n.factorial : ℝ) * (K 0) ^ (n + 1) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖) ^ 2
        ≤ (n : ℝ) * ((n : ℝ) ^ 2 * (n.factorial : ℝ) * (K 0) ^ (n + 1) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hp_le (sq_nonneg _)
      _ = (n : ℝ) ^ 5 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (2 * n + 2) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ ^ 2 := by
          have hpow : ((K 0) ^ (n + 1)) ^ 2 = (K 0) ^ (2 * n + 2) := by
            rw [← pow_mul]
            congr 1; ring
          calc (n : ℝ) * ((n : ℝ) ^ 2 * (n.factorial : ℝ) * (K 0) ^ (n + 1) *
                  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖) ^ 2
              = (n : ℝ) ^ 5 * ((n.factorial : ℝ) ^ 2) * ((K 0) ^ (n + 1)) ^ 2 *
                  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ ^ 2 := by ring
            _ = _ := by rw [hpow]
  -- Step 5: `∂∂̄ s_1(L_θ, L̄_θ)(0) = |a'(0)|^2 + θ^* Q θ` and `‖Q θ‖^2 ≤ n K_2 (θ^* Q θ).re`.
  have hstep5 :
      CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0 =
        (((∑ i : Fin p, ‖a' i‖ ^ 2) +
          (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re : ℝ) : ℂ) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ ^ 2 ≤
        (n : ℝ) * K 2 * (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re := by
    have hdd :
        CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0 =
          (((∑ i : Fin p, ‖a' i‖ ^ 2 : ℝ) : ℂ) +
            dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)) := by
      rw [CVField.ddbar_ofHol_ofBar,
        leviAt_head_tail hstep1.2.1 sys.hvn hstep3.2.1 hstep3.2.2.1 hLθ_0 hLθ_0]
      congr 1
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change Lθ.coeff ⟨i.val + 1, by have := sys.p_lt_n; omega⟩ 0 *
            conj (Lθ.coeff ⟨i.val + 1, by have := sys.p_lt_n; omega⟩ 0) =
          ((‖a' i‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        have hLk : Lθ 0 ⟨v + k.val, by have := k.isLt; change k.val < n - v at this; omega⟩ =
            θ ⟨v + k.val, by have := k.isLt; change k.val < n - v at this; omega⟩ :=
          hLθ_tail ⟨v + k.val, by have := k.isLt; change k.val < n - v at this; omega⟩ (by dsimp; omega) 0 h0_U
        have hLi : Lθ 0 ⟨v + i.val, by have := i.isLt; change i.val < n - v at this; omega⟩ =
            θ ⟨v + i.val, by have := i.isLt; change i.val < n - v at this; omega⟩ :=
          hLθ_tail ⟨v + i.val, by have := i.isLt; change i.val < n - v at this; omega⟩ (by dsimp; omega) 0 h0_U
        rw [hLk, hLi]
        change Q i k * θ_tail k * conj (θ_tail i) = conj (θ_tail.ofLp i) * (Q i k * θ_tail.ofLp k)
        ring
    have hdot_nonneg : 0 ≤ dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp) :=
      hstep3.2.2.2.1.dotProduct_mulVec_nonneg θ_tail.ofLp
    have hdot_im : (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).im = 0 :=
      (RCLike.nonneg_iff.mp hdot_nonneg).2
    have hdot_re_nn : 0 ≤ (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re :=
      (RCLike.nonneg_iff.mp hdot_nonneg).1
    have hdot_real : dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp) =
        ((dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re : ℂ) :=
      Complex.ext rfl (by simp [hdot_im])
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hdd, hdot_real, ← Complex.ofReal_add]
    · have hhf := Catlin.Cited.hermitian_f_fintype hstep3.2.2.2.1 θ_tail
      have hK2_nn : 0 ≤ K 2 :=
        (le_trans zero_le_one sys.hK0).trans (sys.hK_mono (by decide : 0 ≤ 2))
      have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ ≤ (m : ℝ) * K 2 :=
        Catlin.Cited.adjugate_opNorm_clm_le Q (Matrix.toEuclideanCLM (𝕜 := ℂ) Q)
          (fun w i => by rw [Matrix.ofLp_toEuclideanCLM]; rfl) hK2_nn hstep3.2.2.2.2
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n v
      have hop_n : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ ≤ (n : ℝ) * K 2 :=
        hop.trans (mul_le_mul_of_nonneg_right hm_le hK2_nn)
      exact hhf.trans (mul_le_mul_of_nonneg_right hop_n hdot_re_nn)
  -- Step 6: `c_{v+1} = (θ^* Q θ).re ≥ c_{7.2} / C_denom > 0`.
  have hstep6 :
      (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re =
        (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re ∧
      c72 / C_denom ≤ (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re ∧
      0 < (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re := by
    have hs1_c2 : ContDiffAt ℝ 2 (cplx sys.s1) (Γ 0) := by
      rw [hΓ_adm.map_zero]
      exact (hs1_sm.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le
        (by simp)
    have hcomp : cplx ρ₁ = cplx sys.s1 ∘ Γ := rfl
    have hdz_ρ₁ : dz vIdx (dzbar vIdx (cplx ρ₁)) 0 =
        ∑ a : Fin n, ∑ b : Fin n,
          dz a (dzbar b (cplx sys.s1)) 0 * dz vIdx (fun y => Γ y a) 0 *
            conj (dz vIdx (fun y => Γ y b) 0) := by
      rw [hcomp, Catlin.dz_dzbar_comp_holomorphic isOpen_univ
        hΓ_adm.differentiable.differentiableOn (Set.mem_univ 0) hs1_c2 vIdx vIdx,
        hΓ_adm.map_zero]
    have hdz_Γ : ∀ a : Fin n, dz vIdx (fun y => Γ y a) 0 = θ a := by
      intro a
      rw [← hΓ_fderiv]
      change dzDir (Cn.e vIdx) (fun y => Γ y a) 0 = (fderiv ℂ Γ 0 (Cn.e vIdx)) a
      exact (fderiv_complex_coord (hΓ_adm.differentiable 0) (Cn.e vIdx) a).symm
    simp_rw [hdz_Γ] at hdz_ρ₁
    have hsum_θ :
        (∑ a : Fin n, ∑ b : Fin n, dz a (dzbar b (cplx sys.s1)) 0 * θ a * conj (θ b)) =
          dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp) := by
      change leviAt (cplx sys.s1) 0 θ θ = _
      have hθ0 : θ j₀ = 0 := hθ_head j₀ (by dsimp [j₀]; exact sys.one_le_v)
      rw [leviAt_head_tail hstep1.2.1 sys.hvn hstep3.2.1 hstep3.2.2.1 hθ0 hθ0]
      have hhead0 :
          (∑ i : Fin p, θ ⟨i.val + 1, by have := sys.p_lt_n; omega⟩ *
              conj (θ ⟨i.val + 1, by have := sys.p_lt_n; omega⟩)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hθ_head ⟨i.val + 1, by have := sys.p_lt_n; omega⟩ (by dsimp; omega), zero_mul]
      rw [hhead0, zero_add]
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      change Q i k * θ_tail k * conj (θ_tail i) = conj (θ_tail.ofLp i) * (Q i k * θ_tail.ofLp k)
      ring
    have hre_eq : (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re =
        (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re := by
      rw [hdz_ρ₁, hsum_θ]
    have hc_nonneg : 0 ≤ (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re :=
      (RCLike.nonneg_iff.mp (hstep3.2.2.2.1.dotProduct_mulVec_nonneg θ_tail.ofLp)).1
    have hdd_norm :
        ‖CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0‖ =
          (∑ i : Fin p, ‖a' i‖ ^ 2) +
            (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re := by
      rw [hstep5.1, Complex.norm_real, Real.norm_of_nonneg]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc_nonneg
    have hK0_nn : 0 ≤ K 0 := sys.K0_pos.le
    have hK0_max : max 1 (K 0) = K 0 := max_eq_right sys.hK0
    have hK2_nn : 0 ≤ K 2 :=
      (le_trans zero_le_one sys.hK0).trans (sys.hK_mono (by decide : 0 ≤ 2))
    have hK2_max : max 0 (K 2) = K 2 := max_eq_right hK2_nn
    have hC_eq : C_denom =
        1 + (n : ℝ) ^ 6 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (2 * n + 2) * K 2 := by
      dsimp only [C_denom]
      rw [hK0_max, hK2_max]
    have ha'_chain :
        (∑ i : Fin p, ‖a' i‖ ^ 2) ≤
          ((n : ℝ) ^ 6 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (2 * n + 2) * K 2) *
            (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re := by
      calc (∑ i : Fin p, ‖a' i‖ ^ 2)
          ≤ (n : ℝ) ^ 5 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (2 * n + 2) *
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q θ_tail‖ ^ 2 := hstep4.2
        _ ≤ (n : ℝ) ^ 5 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (2 * n + 2) *
              ((n : ℝ) * K 2 * (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re) := by
            gcongr
            exact hstep5.2
        _ = ((n : ℝ) ^ 6 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (2 * n + 2) * K 2) *
              (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re := by ring
    have hc72_le :
        c72 ≤ C_denom * (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re := by
      calc c72
          ≤ ‖CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0‖ := hstep1.2.2
        _ = (∑ i : Fin p, ‖a' i‖ ^ 2) +
              (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re := hdd_norm
        _ ≤ ((n : ℝ) ^ 6 * ((n.factorial : ℝ) ^ 2) * (K 0) ^ (2 * n + 2) * K 2) *
              (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re +
              (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re := by linarith
        _ = C_denom * (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re := by
            rw [hC_eq]; ring
    have hdiv_le : c72 / C_denom ≤ (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re := by
      rw [hre_eq, div_le_iff₀ hC_denom_pos]
      linarith
    exact ⟨hre_eq, hdiv_le, lt_of_lt_of_le (div_pos hc72 hC_denom_pos) hdiv_le⟩
  -- Step 7: Apply `normalLevi` (`c87:aux:W7b-N2`) at `k = vIdx` to `ρ_1`.
  have hΓ_sm : ContDiff ℝ ∞ Γ := by
    obtain ⟨L_Γ, hL_Γ⟩ := hΓ_lin
    have hΓ_eq : Γ = fun ζ => L_Γ ζ := funext hL_Γ
    rw [hΓ_eq]
    exact (L_Γ.restrictScalars ℝ).contDiff
  have hρ₁_cT : ContDiffAt ℝ (T + 1 : ℕ) ρ₁ 0 := by
    have hs1_cT : ContDiffAt ℝ (T + 1 : ℕ) sys.s1 (Γ 0) := by
      rw [hΓ_adm.map_zero]
      exact (hs1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le (by simp)
    exact hs1_cT.comp 0 (hΓ_sm.contDiffAt.of_le (by simp))
  have hstep7 :
      ∃ g : Cn n → ℂ,
        IsHolPolyFn g ∧
        g 0 = 0 ∧
        (∀ z w : Cn n, (∀ i : Fin n, v < i.val → z i = w i) → g z = g w) ∧
        (∀ ν : Fin n → ℕ, T - 1 < midxAbs ν → wirt ν 0 g = 0) ∧
        (∀ s : Fin n, dz s g 0 =
          if vIdx < s then
            -((dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re : ℂ)⁻¹ *
              dz s (dzbar vIdx (cplx ρ₁)) 0
          else 0) ∧
        let c_v1 : ℝ := (dz vIdx (dzbar vIdx (cplx ρ₁)) 0).re
        let χ : Cn n → Cn n := coordShear vIdx ((Real.sqrt c_v1)⁻¹ : ℂ) g
        let rT1 : Cn n → ℝ := ρ₁ ∘ χ
        AdmissibleMap vIdx χ ∧
        SatisfiesP1 T rT1 ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p + 1 → SatisfiesP2At T j rT1) := by
    obtain ⟨_, _, _, _, hnl⟩ := normalLevi n T hT2
    obtain ⟨g, hg_poly, hg0, hg_strict, hg_deg, hdz_g, ⟨hχ_adm, _⟩, ⟨hrT1_P1, hrT1_P2⟩, _⟩ :=
      hnl (k := vIdx) sys.one_le_v hρ₁_cT hstep2.1
        (fun j hj1 hjk => hstep2.2 j hj1 (Fin.lt_def.mp hjk)) hstep6.2.2
    refine ⟨g, hg_poly, hg0, fun z w hzw => hg_strict z w (fun i hi => hzw i (Fin.lt_def.mp hi)),
      hg_deg, hdz_g, hχ_adm, hrT1_P1, ?_⟩
    intro j hj1 hjp1
    exact hrT1_P2 j hj1 (Fin.le_def.mpr (by dsimp [vIdx]; omega))
  obtain ⟨g, hg_poly, hg0, hg_strict, hg_deg, hdz_g, hχ_adm, hrT1_P1, hrT1_P2⟩ := hstep7
  refine ⟨⟨hstep1.1, hstep1.2.1⟩, ⟨hstep2.1, hstep2.2, hstep6.2.1⟩,
    g, hg_poly, hg0, hg_strict, hg_deg, ?_⟩
  intro c_v1 χ rT1 LT
  -- Step 8: Value identity `∂∂̄ r̃_1(L̃_{v+1}, L̃̄_{v+1})(0) = ∂∂̄ s_1(L_θ, L̄_θ)(0)` and bounds.
  have hBi_Γ : IsBiholomorphOn Γ Set.univ Set.univ := hΓ_adm.isBiholomorphOn_univ
  have hBi_χ : IsBiholomorphOn χ Set.univ Set.univ := hχ_adm.isBiholomorphOn_univ
  have hΓ0 : Γ 0 = 0 := hΓ_adm.map_zero
  have hχ0 : χ 0 = 0 := hχ_adm.map_zero
  have hs1_c2_0 : ContDiffAt ℝ 2 (cplx sys.s1) 0 :=
    (hs1_sm.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le (by simp)
  have hρ₁_c2_0 : ContDiffAt ℝ 2 (cplx ρ₁) 0 := by
    have hs1_c2_Γ : ContDiffAt ℝ 2 (cplx sys.s1) (Γ 0) := by
      rw [hΓ0]
      exact hs1_c2_0
    exact hs1_c2_Γ.comp 0 (hΓ_sm.contDiffAt.of_le (by simp))
  have hddbar_pb : ∀ U₁ U₂ : VField n,
      CVField.ddbar (cplx rT1)
          (CVField.ofHol (VField.pullback χ (VField.pullback Γ U₁)))
          (CVField.ofBar (VField.pullback χ (VField.pullback Γ U₂))) 0 =
        CVField.ddbar (cplx sys.s1) (CVField.ofHol U₁) (CVField.ofBar U₂) 0 := by
    intro U₁ U₂
    have hρ₁_c2_χ : ContDiffAt ℝ 2 (cplx ρ₁) (χ 0) := by
      rw [hχ0]
      exact hρ₁_c2_0
    have hs1_c2_Γ : ContDiffAt ℝ 2 (cplx sys.s1) (Γ 0) := by
      rw [hΓ0]
      exact hs1_c2_0
    have hcomp1 : cplx rT1 = (cplx ρ₁) ∘ χ := rfl
    have hcomp2 : cplx ρ₁ = (cplx sys.s1) ∘ Γ := rfl
    rw [hcomp1, ← CVField.pullback_ofHol, ← CVField.pullback_ofBar,
      CVField.pullback_ddbar hBi_χ _ _ (Set.mem_univ 0) hρ₁_c2_χ, hχ0]
    rw [hcomp2, ← CVField.pullback_ofHol, ← CVField.pullback_ofBar,
      CVField.pullback_ddbar hBi_Γ _ _ (Set.mem_univ 0) hs1_c2_Γ, hΓ0]
  have hstep8 :
      CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0 =
        CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0 ∧
      c72 ≤
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0).re ∧
      c72 ≤
        ‖CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0‖ := by
    have hsharp_v : sharpFieldOf v sys.L Lθ vIdx = Lθ := by simp [sharpFieldOf, vIdx]
    have h8_eq :
        CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0 =
          CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0 := by
      change CVField.ddbar (cplx rT1)
          (CVField.ofHol (VField.pullback χ (VField.pullback Γ (sharpFieldOf v sys.L Lθ vIdx))))
          (CVField.ofBar (VField.pullback χ (VField.pullback Γ (sharpFieldOf v sys.L Lθ vIdx)))) 0 = _
      rw [hsharp_v]
      exact hddbar_pb Lθ Lθ
    let r_dd : ℝ :=
      (∑ i : Fin p, ‖a' i‖ ^ 2) + (dotProduct (star θ_tail.ofLp) (Q.mulVec θ_tail.ofLp)).re
    have hr_nn : 0 ≤ r_dd :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (RCLike.nonneg_iff.mp (hstep3.2.2.2.1.dotProduct_mulVec_nonneg θ_tail.ofLp)).1
    have hdd_eq_r : CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0 =
        (r_dd : ℂ) := hstep5.1
    have hnorm_re :
        (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0).re =
          ‖CVField.ddbar (cplx sys.s1) (CVField.ofHol Lθ) (CVField.ofBar Lθ) 0‖ := by
      rw [h8_eq, hdd_eq_r, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hr_nn]
    refine ⟨h8_eq, ?_, ?_⟩
    · rw [hnorm_re]; exact hstep1.2.2
    · rw [h8_eq]; exact hstep1.2.2
  -- Step 9: Value of `L̃_{v+1}(0)` and preservation of `L̃_j` (`j ≤ p`) head entries.
  have hstep9 :
      (LT vIdx).coeff j₀ 0 = 0 ∧
      (LT vIdx).coeff vIdx 0 = (Real.sqrt c_v1 : ℂ) ∧
      (∀ s : Fin n, v < s.val → (LT vIdx).coeff s 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        (LT j).coeff j₀ 0 = 0 ∧
        ∀ i : Fin n, 1 ≤ i.val → i.val ≤ p → (LT j).coeff i 0 = (sys.L j).coeff i 0) := by
    have hpb_lt : ∀ (E : Cn n → Cn n), AdmissibleMap vIdx E →
        IsBiholomorphOn E Set.univ Set.univ →
        ∀ (M : VField n) (i : Fin n), i < vIdx →
          (VField.pullback E M 0) i = M 0 i := by
      intro E hE hBiE M i hi
      have hfd : fderiv ℂ E 0 (VField.pullback E M 0) = M 0 := by
        change fderiv ℂ E 0 (clmInv (fderiv ℂ E 0) (M (E 0))) = M 0
        rw [hE.map_zero]
        exact apply_clmInv (hBiE.bijective_fderiv (Set.mem_univ 0)) (M 0)
      rw [← admissible_fderiv_lt hE hi (VField.pullback E M 0), hfd]
    have hLT_lt : ∀ (j i : Fin n), i < vIdx →
        (LT j).coeff i 0 = (sharpFieldOf v sys.L Lθ j).coeff i 0 := by
      intro j i hi
      change (VField.pullback χ (VField.pullback Γ (sharpFieldOf v sys.L Lθ j)) 0) i = _
      rw [hpb_lt χ hχ_adm hBi_χ _ i hi, hpb_lt Γ hΓ_adm hBi_Γ _ i hi]
      rfl
    have hj0_lt : j₀ < vIdx := Fin.lt_def.mpr (by dsimp [j₀, vIdx]; exact sys.one_le_v)
    have hLTv_0 : (LT vIdx).coeff j₀ 0 = 0 := by
      rw [hLT_lt vIdx j₀ hj0_lt]
      have hsharp_v : sharpFieldOf v sys.L Lθ vIdx = Lθ := by simp [sharpFieldOf, vIdx]
      rw [hsharp_v]
      exact hLθ_0
    have hLTj_head : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        (LT j).coeff j₀ 0 = 0 ∧
        ∀ i : Fin n, 1 ≤ i.val → i.val ≤ p → (LT j).coeff i 0 = (sys.L j).coeff i 0 := by
      intro j hj1 hjp
      have hjv : j.val < v := by omega
      have hsharp_j : sharpFieldOf v sys.L Lθ j = sys.L j := by
        simp [sharpFieldOf, hjv.ne]
      refine ⟨?_, ?_⟩
      · rw [hLT_lt j j₀ hj0_lt, hsharp_j]
        exact hL_0 j hj1 hjv
      · intro i hi1 hip
        have hiv : i < vIdx := Fin.lt_def.mpr (by dsimp [vIdx]; omega)
        rw [hLT_lt j i hiv, hsharp_j]
    -- Compute tail entries of `u = L'' vIdx 0` via `Γ` linearity and `AInv * A = 1`.
    let u : Cn n := L'' vIdx 0
    have hu_fderiv : fderiv ℂ Γ 0 u = Lθ 0 := by
      have hsharp_v : sharpFieldOf v sys.L Lθ vIdx = Lθ := by simp [sharpFieldOf, vIdx]
      change fderiv ℂ Γ 0 (clmInv (fderiv ℂ Γ 0) (sharpFieldOf v sys.L Lθ vIdx (Γ 0))) = Lθ 0
      rw [hsharp_v, hΓ_adm.map_zero]
      exact apply_clmInv (hBi_Γ.bijective_fderiv (Set.mem_univ 0)) (Lθ 0)
    have hΓ_u : Γ u = Lθ 0 := by
      obtain ⟨L_Γ, hL_Γ⟩ := hΓ_lin
      have hΓ_eq : Γ = fun ζ => L_Γ ζ := funext hL_Γ
      have hu' := hu_fderiv
      rw [hΓ_eq, L_Γ.fderiv] at hu'
      rw [hΓ_eq]
      exact hu'
    have hu_tail : ∀ s : Fin n, v ≤ s.val → u s = if s = vIdx then 1 else 0 := by
      intro s hsv
      have huv : ∀ t : Fin n, vIdx ≤ t → tailLinear vIdx A u t = tailLinear vIdx A (Cn.e vIdx) t := by
        intro t ht
        change Γ u t = Γ (Cn.e vIdx) t
        rw [hΓ_u, hΓ_e]
        exact hLθ_tail t (Fin.le_def.mp ht) 0 h0_U
      rw [tailLinear_eq_of_tail_eq vIdx hAInvA huv s (Fin.le_def.mpr hsv), Cn.e_apply]
    -- Now compute `w = LT vIdx 0` from `fderiv ℂ χ 0 w = u`.
    let w : Cn n := LT vIdx 0
    have hw_fderiv : fderiv ℂ χ 0 w = u := by
      change fderiv ℂ χ 0 (clmInv (fderiv ℂ χ 0) (L'' vIdx (χ 0))) = u
      rw [hχ0]
      exact apply_clmInv (hBi_χ.bijective_fderiv (Set.mem_univ 0)) u
    have hχ_ne : ∀ s : Fin n, s ≠ vIdx → (fderiv ℂ χ 0 w) s = w s :=
      fun s hsne => coordShear_fderiv_ne vIdx ((Real.sqrt c_v1)⁻¹ : ℂ) g
        (hχ_adm.differentiable 0) hsne w
    have hLTv_tail : ∀ s : Fin n, v < s.val → (LT vIdx).coeff s 0 = 0 := by
      intro s hsv
      have hsne : s ≠ vIdx := fun h => by have := congrArg Fin.val h; dsimp [vIdx] at this; omega
      change w s = 0
      rw [← hχ_ne s hsne, hw_fderiv, hu_tail s (le_of_lt hsv)]
      simp [hsne]
    have hg_diff : DifferentiableAt ℂ g 0 :=
      coordShear_arg_diffAt vIdx ((Real.sqrt c_v1)⁻¹ : ℂ) g (hχ_adm.differentiable 0)
    have hχ_self : (fderiv ℂ χ 0 w) vIdx =
        ((Real.sqrt c_v1)⁻¹ : ℂ) * w vIdx + fderiv ℂ g 0 w :=
      coordShear_fderiv_self vIdx ((Real.sqrt c_v1)⁻¹ : ℂ) g (hχ_adm.differentiable 0) hg_diff w
    have hfg0 : fderiv ℂ g 0 w = 0 := by
      rw [fderiv_eq_sum_dz_zero hg_diff w]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hdz_g s]
      by_cases hsv : vIdx < s
      · have hws : w s = 0 := hLTv_tail s (Fin.lt_def.mp hsv)
        rw [hws, zero_mul]
      · simp [hsv]
    have hLTv_self : (LT vIdx).coeff vIdx 0 = (Real.sqrt c_v1 : ℂ) := by
      have hu_v : u vIdx = 1 := by
        rw [hu_tail vIdx le_rfl]
        simp
      have heq1 : ((Real.sqrt c_v1)⁻¹ : ℂ) * w vIdx = 1 := by
        have h := hχ_self
        rw [hw_fderiv, hu_v, hfg0, add_zero] at h
        exact h.symm
      have hsqrt_pos : 0 < Real.sqrt c_v1 := Real.sqrt_pos.mpr hstep6.2.2
      have hsqrt_ne : (Real.sqrt c_v1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      calc (LT vIdx).coeff vIdx 0
          = w vIdx := rfl
        _ = (Real.sqrt c_v1 : ℂ) * ((Real.sqrt c_v1 : ℂ)⁻¹ * w vIdx) :=
            (mul_inv_cancel_left₀ hsqrt_ne (w vIdx)).symm
        _ = (Real.sqrt c_v1 : ℂ) * (((Real.sqrt c_v1)⁻¹ : ℂ) * w vIdx) := by
            rw [← Complex.ofReal_inv]
        _ = (Real.sqrt c_v1 : ℂ) := by rw [heq1, mul_one]
    exact ⟨hLTv_0, hLTv_self, hLTv_tail, hLTj_head⟩
  -- Step 10: Levi orthogonality `B (conj x') + √c_{v+1} β = 0`.
  have hstep10 :
      ∀ j : Fin p,
        ∑ i : Fin p,
          B j i * conj ((LT vIdx).coeff ⟨i.val + 1, by have := sys.p_lt_n; omega⟩ 0) +
          (Real.sqrt c_v1 : ℂ) *
            (LT ⟨j.val + 1, by have := sys.p_lt_n; omega⟩).coeff vIdx 0 = 0 := by
    let U_r : Set (Cn n) := (Γ ∘ χ) ⁻¹' unitPolydisc n
    have hχ_sm : ContDiff ℝ ∞ χ := hχ_adm.contDiff
    have hΓχ_cont : Continuous (Γ ∘ χ) :=
      hΓ_sm.continuous.comp hχ_sm.continuous
    have hUr_open : IsOpen U_r := isOpen_unitPolydisc.preimage hΓχ_cont
    have h0_Ur : (0 : Cn n) ∈ U_r := by
      simp only [U_r, Set.mem_preimage, Function.comp_apply, hχ0, hΓ0]
      exact zero_mem_unitPolydisc
    have hrT1_sm : ContDiffOn ℝ ∞ rT1 U_r := by
      have hcomp : rT1 = sys.s1 ∘ (Γ ∘ χ) := rfl
      rw [hcomp]
      exact hs1_sm.comp (hΓ_sm.comp hχ_sm).contDiffOn (Set.mapsTo_preimage _ _)
    have hrT1_conj : ∀ a b : Fin n,
        conj (dz a (dzbar b (cplx rT1)) 0) = dz b (dzbar a (cplx rT1)) 0 := by
      intro a b
      have h1 : dz a (dzbar b (cplx rT1)) 0 = wirt (unitMidx a) (unitMidx b) (cplx rT1) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      have h2 : dz b (dzbar a (cplx rT1)) 0 = wirt (unitMidx b) (unitMidx a) (cplx rT1) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [h1, h2]
      exact Catlin.Cited.leibnizWirtinger_conj_cplx_on hUr_open hrT1_sm
        (unitMidx a) (unitMidx b) (by simp) h0_Ur
    have hrT1_Ip : ∀ k i : Fin n, 1 ≤ k.val → k.val ≤ p + 1 → 1 ≤ i.val → i.val ≤ p + 1 →
        dz k (dzbar i (cplx rT1)) 0 = if k = i then 1 else 0 := by
      intro k i hk1 hkp1 hi1 hip1
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · have hzero : dz i (dzbar k (cplx rT1)) 0 = 0 :=
          (hrT1_P2 k hk1 hkp1).2.dz_dzbar_zero_of_gt hT2 hlt
        simp [hlt.ne, ← hrT1_conj i k, hzero]
      · simp only [↓reduceIte]
        exact (hrT1_P2 k hk1 hkp1).1
      · simp only [hgt.ne', ↓reduceIte]
        exact (hrT1_P2 i hi1 hip1).2.dz_dzbar_zero_of_gt hT2 hgt
    have hrT1_off : ∀ i k : Fin n, 1 ≤ i.val → i.val ≤ p + 1 → p + 1 < k.val →
        dz k (dzbar i (cplx rT1)) 0 = 0 ∧ dz i (dzbar k (cplx rT1)) 0 = 0 := by
      intro i k hi1 hip1 hpk
      have hik : i < k := Fin.lt_def.mpr (by omega)
      have hki0 : dz k (dzbar i (cplx rT1)) 0 = 0 :=
        (hrT1_P2 i hi1 hip1).2.dz_dzbar_zero_of_gt hT2 hik
      exact ⟨hki0, by rw [← hrT1_conj k i, hki0, map_zero]⟩
    intro j
    let j' : Fin n := ⟨j.val + 1, by have := j.isLt; have := sys.p_lt_n; omega⟩
    have hj'1 : 1 ≤ j'.val := by dsimp [j']; omega
    have hj'p : j'.val ≤ p := by dsimp [j']; have := j.isLt; omega
    have hj'v : j'.val ≠ v := by dsimp [j']; omega
    have hsharp_v : sharpFieldOf v sys.L Lθ vIdx = Lθ := by simp [sharpFieldOf, vIdx]
    have hsharp_j : sharpFieldOf v sys.L Lθ j' = sys.L j' := by simp [sharpFieldOf, hj'v]
    have horth0 :
        CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT j')) 0 = 0 := by
      change CVField.ddbar (cplx rT1)
          (CVField.ofHol (VField.pullback χ (VField.pullback Γ (sharpFieldOf v sys.L Lθ vIdx))))
          (CVField.ofBar (VField.pullback χ (VField.pullback Γ (sharpFieldOf v sys.L Lθ j')))) 0 = 0
      rw [hsharp_v, hsharp_j, hddbar_pb Lθ (sys.L j')]
      exact hLθ_orth j' hj'1 hj'p 0 h0_U
    rw [CVField.ddbar_ofHol_ofBar,
      leviAt_diag_head (p := p + 1) (Nat.lt_of_le_of_lt sys.hpv sys.hvn) hrT1_Ip hrT1_off
        hstep9.1 (hstep9.2.2.2 j' hj'1 hj'p).1
        (fun s hs => hstep9.2.2.1 s (by omega))] at horth0
    rw [Fin.sum_univ_castSucc] at horth0
    have hhead :
        (∑ i : Fin p,
          (LT vIdx 0) ⟨(i.castSucc).val + 1,
            by have := i.isLt; have := sys.hpv; have := sys.hvn; omega⟩ *
            conj ((LT j' 0) ⟨(i.castSucc).val + 1,
              by have := i.isLt; have := sys.hpv; have := sys.hvn; omega⟩)) =
          ∑ i : Fin p,
            (LT vIdx).coeff ⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ 0 *
              conj (B j i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : 1 ≤ (⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ : Fin n).val := by
        dsimp; omega
      have hip : (⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ : Fin n).val ≤ p := by
        dsimp; have := i.isLt; omega
      change (LT vIdx).coeff ⟨(i.castSucc).val + 1,
          by have := i.isLt; have := sys.hpv; have := sys.hvn; omega⟩ 0 *
          conj ((LT j').coeff ⟨(i.castSucc).val + 1,
            by have := i.isLt; have := sys.hpv; have := sys.hvn; omega⟩ 0) = _
      rw [show (⟨(i.castSucc).val + 1,
          by have := i.isLt; have := sys.hpv; have := sys.hvn; omega⟩ : Fin n) =
          ⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ from rfl]
      congr 2
      rw [(hstep9.2.2.2 j' hj'1 hj'p).2 _ hi1 hip]
      rfl
    have hlast_term :
        (LT vIdx 0) ⟨(Fin.last p).val + 1, by have := sys.hpv; have := sys.hvn; omega⟩ *
            conj ((LT j' 0) ⟨(Fin.last p).val + 1, by have := sys.hpv; have := sys.hvn; omega⟩) =
          (Real.sqrt c_v1 : ℂ) * conj ((LT j').coeff vIdx 0) := by
      have hlast_idx :
          (⟨(Fin.last p).val + 1,
            by have := sys.hpv; have := sys.hvn; omega⟩ : Fin n) = vIdx := by
        ext; dsimp [Fin.last, vIdx]; exact hstep1.2.1.symm
      change (LT vIdx).coeff _ 0 * conj ((LT j').coeff _ 0) = _
      rw [hlast_idx, hstep9.2.1]
    rw [hhead, hlast_term] at horth0
    have hhorth_conj := congrArg (starRingEnd ℂ) horth0
    rw [map_zero, map_add, map_sum] at hhorth_conj
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at hhorth_conj
    convert hhorth_conj using 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
  -- Step 11: Schur complement determinant formula.
  let β : Fin p → ℂ := fun j => (LT ⟨j.val + 1, by have := j.isLt; have := sys.p_lt_n; omega⟩).coeff vIdx 0
  have hB_det_ne : B.det ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le sys.K0_inv_pos sys.s4_det)
  have hstep11 :
      (leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt sys.hpv sys.hvn) 0).det =
        B.det * ((Real.sqrt c_v1 : ℂ) *
          ((1 : ℂ) + ∑ i : Fin p, ((‖(B⁻¹.mulVec β) i‖ ^ 2 : ℝ) : ℂ))) := by
    let M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
      leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt sys.hpv sys.hvn) 0
    let x' : Fin p → ℂ := fun i =>
      (LT vIdx).coeff ⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ 0
    let B_blk : Matrix (Fin p) (Fin 1) ℂ := Matrix.of fun j _ => β j
    let C_blk : Matrix (Fin 1) (Fin p) ℂ := Matrix.of fun _ i => x' i
    let D_blk : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => (Real.sqrt c_v1 : ℂ)
    have hM_re : M.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks B B_blk C_blk D_blk := by
      ext a b
      rcases a with j | j <;> rcases b with i | i
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_symm,
          finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁, M, leviSubmatrix_apply]
        have hj1 : 1 ≤ (⟨j.val + 1, by have := j.isLt; have := sys.p_lt_n; omega⟩ : Fin n).val := by
          dsimp; omega
        have hjp : (⟨j.val + 1, by have := j.isLt; have := sys.p_lt_n; omega⟩ : Fin n).val ≤ p := by
          dsimp; have := j.isLt; omega
        have hi1 : 1 ≤ (⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ : Fin n).val := by
          dsimp; omega
        have hip : (⟨i.val + 1, by have := i.isLt; have := sys.p_lt_n; omega⟩ : Fin n).val ≤ p := by
          dsimp; have := i.isLt; omega
        exact (hstep9.2.2.2 _ hj1 hjp).2 _ hi1 hip
      · have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_symm,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₂]
        dsimp only [M, leviSubmatrix_apply, B_blk, Matrix.of_apply, β]
        rw [show (⟨(Fin.natAdd p (0 : Fin 1)).val + 1,
            by have := sys.hpv; have := sys.hvn; omega⟩ : Fin n) = vIdx from by
          ext; dsimp [vIdx, Fin.natAdd]; exact hstep1.2.1.symm]
        rfl
      · have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_symm,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₂₁]
        dsimp only [M, leviSubmatrix_apply, C_blk, Matrix.of_apply, x']
        rw [show (⟨(Fin.natAdd p (0 : Fin 1)).val + 1,
            by have := sys.hpv; have := sys.hvn; omega⟩ : Fin n) = vIdx from by
          ext; dsimp [vIdx, Fin.natAdd]; exact hstep1.2.1.symm]
        rfl
      · have hj0 : j = 0 := Subsingleton.elim j 0
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hj0; subst hi0
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_symm,
          finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂]
        dsimp only [M, leviSubmatrix_apply, D_blk, Matrix.of_apply]
        rw [show (⟨(Fin.natAdd p (0 : Fin 1)).val + 1,
            by have := sys.hpv; have := sys.hvn; omega⟩ : Fin n) = vIdx from by
          ext; dsimp [vIdx, Fin.natAdd]; exact hstep1.2.1.symm]
        exact hstep9.2.1
    have hx'_eq : ∀ i : Fin p, x' i = -((Real.sqrt c_v1 : ℂ) * conj ((B⁻¹.mulVec β) i)) := by
      have hmul : B.mulVec (fun i => conj (x' i)) = -((Real.sqrt c_v1 : ℂ) • β) := by
        ext j
        have h10 := hstep10 j
        simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        exact eq_neg_of_add_eq_zero_left h10
      have hsol : (fun i => conj (x' i)) = B⁻¹.mulVec (-((Real.sqrt c_v1 : ℂ) • β)) :=
        (Catlin.Cited.cramer_mulVec_eq_iff hB_det_ne (fun i => conj (x' i)) _).mp hmul
      intro i
      have hi := congrFun hsol i
      simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hic := congrArg (starRingEnd ℂ) hi
      simp only [Complex.conj_conj, map_neg, map_mul, Complex.conj_ofReal] at hic
      exact hic
    have hdet_re : M.det = (Matrix.fromBlocks B B_blk C_blk D_blk).det := by
      rw [← Matrix.det_reindex_self finSumFinEquiv.symm M, hM_re]
    rw [hdet_re, Catlin.Cited.cramer_det_fromBlocks_schur B B_blk C_blk D_blk hB_det_ne]
    congr 1
    rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.mul_assoc]
    have hCB : (C_blk * (B⁻¹ * B_blk)) 0 0 =
        -((Real.sqrt c_v1 : ℂ) * ∑ i : Fin p, ((‖(B⁻¹.mulVec β) i‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.mul_apply]
      have hterm_mul : ∀ i : Fin p,
          C_blk 0 i * (B⁻¹ * B_blk) i 0 =
            -((Real.sqrt c_v1 : ℂ) * ((‖(B⁻¹.mulVec β) i‖ ^ 2 : ℝ) : ℂ)) := by
        intro i
        have hB_col : (B⁻¹ * B_blk) i 0 = (B⁻¹.mulVec β) i := by
          rw [Matrix.mul_apply]
          rfl
        have hCi : C_blk 0 i = x' i := rfl
        rw [hB_col, hCi, hx'_eq i]
        have hnc : conj ((B⁻¹.mulVec β) i) * (B⁻¹.mulVec β) i =
            ((‖(B⁻¹.mulVec β) i‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc -((Real.sqrt c_v1 : ℂ) * conj ((B⁻¹.mulVec β) i)) * (B⁻¹.mulVec β) i
            = -((Real.sqrt c_v1 : ℂ) * (conj ((B⁻¹.mulVec β) i) * (B⁻¹.mulVec β) i)) := by ring
          _ = -((Real.sqrt c_v1 : ℂ) * ((‖(B⁻¹.mulVec β) i‖ ^ 2 : ℝ) : ℂ)) := by rw [hnc]
      simp_rw [hterm_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    dsimp [D_blk]
    rw [hCB]
    ring
  -- Step 12: Determinant lower bound `K_0⁻¹ √(c_{ℓ2}) ≤ |det[ã^j_i(0)]|`.
  have hstep12 :
      (K 0)⁻¹ * Real.sqrt (c72 / C_denom) ≤
        ‖(leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt sys.hpv sys.hvn) 0).det‖ := by
    let s_sum : ℝ := ∑ i : Fin p, ‖(B⁻¹.mulVec β) i‖ ^ 2
    have hs_nn : 0 ≤ s_sum := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs_eq :
        (1 : ℂ) + ∑ i : Fin p, ((‖(B⁻¹.mulVec β) i‖ ^ 2 : ℝ) : ℂ) = ((1 + s_sum : ℝ) : ℂ) := by
      dsimp only [s_sum]
      push_cast
      rfl
    have hnorm_det :
        ‖(leviSubmatrix LT (p + 1) (Nat.lt_of_le_of_lt sys.hpv sys.hvn) 0).det‖ =
          ‖B.det‖ * (Real.sqrt c_v1 * (1 + s_sum)) := by
      rw [hstep11, hs_eq, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnorm_det]
    have hK0_inv_nn : 0 ≤ (K 0)⁻¹ := sys.K0_inv_pos.le
    have hsqrt_le : Real.sqrt (c72 / C_denom) ≤ Real.sqrt c_v1 :=
      Real.sqrt_le_sqrt hstep6.2.1
    have h1_le : Real.sqrt c_v1 ≤ Real.sqrt c_v1 * (1 + s_sum) := by
      calc Real.sqrt c_v1
          = Real.sqrt c_v1 * 1 := (mul_one _).symm
        _ ≤ Real.sqrt c_v1 * (1 + s_sum) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    calc (K 0)⁻¹ * Real.sqrt (c72 / C_denom)
        ≤ ‖B.det‖ * Real.sqrt (c72 / C_denom) :=
            mul_le_mul_of_nonneg_right sys.s4_det (Real.sqrt_nonneg _)
      _ ≤ ‖B.det‖ * (Real.sqrt c_v1 * (1 + s_sum)) :=
            mul_le_mul_of_nonneg_left (hsqrt_le.trans h1_le) (norm_nonneg _)
  exact ⟨hχ_adm, hrT1_P1, hrT1_P2, hstep8.1, hstep8.2.1, hstep8.2.2, hstep12⟩

end Catlin.C87.W7b
