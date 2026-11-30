import Catlin.Core.Basic
import Catlin.Cited.DetLeibniz

set_option autoImplicit false

open scoped NNReal

namespace Catlin.C87

private theorem prod_sub_prod_telescoping :
    ∀ {m : ℕ} (x y : Fin m → ℂ),
      (∏ ρ : Fin m, x ρ) - (∏ ρ : Fin m, y ρ) =
        ∑ k : Fin m,
          (∏ ρ ∈ Finset.Iio k, y ρ) * (x k - y k) * (∏ ρ ∈ Finset.Ioi k, x ρ)
  | 0, x, y => by simp
  | m + 1, x, y => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsplit :
        x 0 * (∏ i : Fin m, x i.succ) - y 0 * (∏ i : Fin m, y i.succ) =
          (x 0 - y 0) * (∏ i : Fin m, x i.succ) +
            y 0 * ((∏ i : Fin m, x i.succ) - (∏ i : Fin m, y i.succ)) := by
      ring
    rw [hsplit, prod_sub_prod_telescoping (fun i => x i.succ) (fun i => y i.succ),
      Finset.mul_sum]
    let succEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
    have h0 :
        (∏ ρ ∈ Finset.Iio (0 : Fin (m + 1)), y ρ) * (x 0 - y 0) *
            (∏ ρ ∈ Finset.Ioi (0 : Fin (m + 1)), x ρ) =
          (x 0 - y 0) * (∏ i : Fin m, x i.succ) := by
      have hIio0 : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
        ext ρ
        simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false]
        exact Fin.not_lt_zero ρ
      have hIoi0 : Finset.Ioi (0 : Fin (m + 1)) = Finset.univ.map succEmb := by
        ext ρ
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, succEmb,
          Function.Embedding.coeFn_mk]
        refine Fin.cases ?_ (fun i => ?_) ρ
        · simp
        · exact ⟨fun _ => ⟨i, rfl⟩, fun _ => Fin.succ_pos i⟩
      rw [hIio0, hIoi0, Finset.prod_empty, one_mul, Finset.prod_map]
      rfl
    have hsucc : ∀ k : Fin m,
        (∏ ρ ∈ Finset.Iio k.succ, y ρ) * (x k.succ - y k.succ) *
            (∏ ρ ∈ Finset.Ioi k.succ, x ρ) =
          y 0 * ((∏ i ∈ Finset.Iio k, y i.succ) * (x k.succ - y k.succ) *
            (∏ i ∈ Finset.Ioi k, x i.succ)) := by
      intro k
      have hIio_succ :
          Finset.Iio k.succ = insert (0 : Fin (m + 1)) ((Finset.Iio k).map succEmb) := by
        ext ρ
        simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map, succEmb,
          Function.Embedding.coeFn_mk]
        refine Fin.cases ?_ (fun i => ?_) ρ
        · simp [Fin.succ_pos]
        · simp [Fin.succ_lt_succ_iff]
      have h0_not_mem : (0 : Fin (m + 1)) ∉ (Finset.Iio k).map succEmb := by
        simp [succEmb, Fin.succ_ne_zero]
      have hIoi_succ : Finset.Ioi k.succ = (Finset.Ioi k).map succEmb := by
        ext ρ
        simp only [Finset.mem_Ioi, Finset.mem_map, succEmb, Function.Embedding.coeFn_mk]
        refine Fin.cases ?_ (fun i => ?_) ρ
        · simp
        · simp [Fin.succ_lt_succ_iff]
      rw [hIio_succ, Finset.prod_insert h0_not_mem, Finset.prod_map, hIoi_succ, Finset.prod_map]
      simp only [succEmb, Function.Embedding.coeFn_mk]
      ring
    rw [h0]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (hsucc k).symm

/-- [c87:aux:W7a-det-lipschitz] Quantitative Lipschitz bound `‖det X - det Y‖ ≤ m · m! · R^{m-1} max_{ρ,l} ‖X_{ρl} - Y_{ρl}‖` for `m × m` complex matrices with entries bounded in modulus by `R ≥ 1`. -/
theorem detLipschitz {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) {R : ℝ} (hR : 1 ≤ R)
    (hX : ∀ ρ l : Fin m, ‖X ρ l‖ ≤ R) (hY : ∀ ρ l : Fin m, ‖Y ρ l‖ ≤ R) :
    ‖X.det - Y.det‖ ≤
      (m : ℝ) * (m.factorial : ℝ) * R ^ (m - 1) *
        (((Finset.univ : Finset (Fin m × Fin m)).sup
          (fun p => ‖X p.1 p.2 - Y p.1 p.2‖₊) : ℝ≥0) : ℝ) := by
  have hR_nonneg : 0 ≤ R := by linarith
  -- Step 1: Leibniz expansion for det X - det Y
  have step1 :
      X.det - Y.det =
        ∑ σ : Equiv.Perm (Fin m),
          Equiv.Perm.sign σ • ((∏ ρ : Fin m, X ρ (σ ρ)) - ∏ ρ : Fin m, Y ρ (σ ρ)) := by
    rw [Catlin.Cited.detLeibniz.1 X, Catlin.Cited.detLeibniz.1 Y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_sub]
  -- Step 2: Telescoping identity and modulus bound for products of bounded complex numbers
  have step2 :
      ∀ (x y : Fin m → ℂ), (∀ ρ : Fin m, ‖x ρ‖ ≤ R) → (∀ ρ : Fin m, ‖y ρ‖ ≤ R) →
        ((∏ ρ : Fin m, x ρ) - (∏ ρ : Fin m, y ρ) =
          ∑ k : Fin m, (∏ ρ ∈ Finset.Iio k, y ρ) * (x k - y k) * (∏ ρ ∈ Finset.Ioi k, x ρ)) ∧
        ‖(∏ ρ : Fin m, x ρ) - (∏ ρ : Fin m, y ρ)‖ ≤
          (m : ℝ) * R ^ (m - 1) *
            (((Finset.univ : Finset (Fin m)).sup (fun k => ‖x k - y k‖₊) : ℝ≥0) : ℝ) := by
    intro x y hx hy
    have htel := prod_sub_prod_telescoping x y
    refine ⟨htel, ?_⟩
    let d : ℝ := (((Finset.univ : Finset (Fin m)).sup (fun k => ‖x k - y k‖₊) : ℝ≥0) : ℝ)
    rw [htel]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k : Fin m,
        ‖(∏ ρ ∈ Finset.Iio k, y ρ) * (x k - y k) * (∏ ρ ∈ Finset.Ioi k, x ρ)‖ ≤
          R ^ (m - 1) * d := by
      intro k
      rw [norm_mul, norm_mul, norm_prod, norm_prod]
      have hy_prod : ∏ ρ ∈ Finset.Iio k, ‖y ρ‖ ≤ R ^ (Finset.Iio k).card := by
        calc ∏ ρ ∈ Finset.Iio k, ‖y ρ‖
            ≤ ∏ _ρ ∈ Finset.Iio k, R :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun ρ _ => hy ρ)
          _ = R ^ (Finset.Iio k).card := Finset.prod_const R
      have hx_prod : ∏ ρ ∈ Finset.Ioi k, ‖x ρ‖ ≤ R ^ (Finset.Ioi k).card := by
        calc ∏ ρ ∈ Finset.Ioi k, ‖x ρ‖
            ≤ ∏ _ρ ∈ Finset.Ioi k, R :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun ρ _ => hx ρ)
          _ = R ^ (Finset.Ioi k).card := Finset.prod_const R
      have hk_diff : ‖x k - y k‖ ≤ d := by
        change ((‖x k - y k‖₊ : ℝ≥0) : ℝ) ≤ d
        exact NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun j => ‖x j - y j‖₊) (Finset.mem_univ k))
      have hcard : (Finset.Iio k).card + (Finset.Ioi k).card = m - 1 := by
        rw [Fin.card_Iio, Fin.card_Ioi]
        omega
      calc (∏ ρ ∈ Finset.Iio k, ‖y ρ‖) * ‖x k - y k‖ * (∏ ρ ∈ Finset.Ioi k, ‖x ρ‖)
          ≤ R ^ (Finset.Iio k).card * d * R ^ (Finset.Ioi k).card := by gcongr
        _ = (R ^ (Finset.Iio k).card * R ^ (Finset.Ioi k).card) * d := by ring
        _ = R ^ ((Finset.Iio k).card + (Finset.Ioi k).card) * d := by rw [← pow_add]
        _ = R ^ (m - 1) * d := by rw [hcard]
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  -- Step 3: Sum over the m! permutations via the triangle inequality
  have step3 :
      ‖X.det - Y.det‖ ≤
        (m : ℝ) * (m.factorial : ℝ) * R ^ (m - 1) *
          (((Finset.univ : Finset (Fin m × Fin m)).sup
            (fun p => ‖X p.1 p.2 - Y p.1 p.2‖₊) : ℝ≥0) : ℝ) := by
    let D : ℝ := (((Finset.univ : Finset (Fin m × Fin m)).sup
      (fun p => ‖X p.1 p.2 - Y p.1 p.2‖₊) : ℝ≥0) : ℝ)
    rw [step1]
    refine (norm_sum_le _ _).trans ?_
    have hperm : ∀ σ : Equiv.Perm (Fin m),
        ‖Equiv.Perm.sign σ • ((∏ ρ : Fin m, X ρ (σ ρ)) - ∏ ρ : Fin m, Y ρ (σ ρ))‖ ≤
          (m : ℝ) * R ^ (m - 1) * D := by
      intro σ
      rw [norm_units_zsmul]
      have h2 := (step2 (fun ρ => X ρ (σ ρ)) (fun ρ => Y ρ (σ ρ))
        (fun ρ => hX ρ (σ ρ)) (fun ρ => hY ρ (σ ρ))).2
      have hsup :
          (((Finset.univ : Finset (Fin m)).sup
              (fun k => ‖X k (σ k) - Y k (σ k)‖₊) : ℝ≥0) : ℝ) ≤ D := by
        apply NNReal.coe_le_coe.mpr
        refine Finset.sup_le fun k _ => ?_
        exact Finset.le_sup (f := fun p : Fin m × Fin m => ‖X p.1 p.2 - Y p.1 p.2‖₊)
          (Finset.mem_univ (k, σ k))
      have hmR_nonneg : 0 ≤ (m : ℝ) * R ^ (m - 1) := by positivity
      exact h2.trans (mul_le_mul_of_nonneg_left hsup hmR_nonneg)
    refine (Finset.sum_le_sum fun σ _ => hperm σ).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    exact le_of_eq (by ring)
  exact step3

end Catlin.C87
