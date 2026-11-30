import Catlin.C87.W7a2.Eset
import Catlin.C87.W7a2.Lem52

set_option autoImplicit false

namespace Catlin.C87

private theorem headWt_eq_sum_Ico {n : ℕ} {Λ : _root_.List ℝ} (hlen : Λ.length ≤ n)
    {ν : Fin n → ℕ} (hν0 : ∀ h0 : 0 < n, ν ⟨0, h0⟩ = 0) :
    (∑ i ∈ Finset.Ico 1 Λ.length,
      ((if h : i < n then ν ⟨i, h⟩ else 0 : ℕ) : ℝ) / Λ.getD i 0) = headWt Λ ν := by
  unfold headWt
  symm
  calc (∑ j : Fin n, if h : j.val < Λ.length then (ν j : ℝ) / Λ[j.val] else 0)
      = ∑ i ∈ Finset.range n,
          if h : i < Λ.length then
            ((if hn' : i < n then ν ⟨i, hn'⟩ else 0 : ℕ) : ℝ) / Λ[i]
          else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.isLt]
    _ = ∑ i ∈ Finset.range Λ.length,
          ((if hn' : i < n then ν ⟨i, hn'⟩ else 0 : ℕ) : ℝ) / Λ.getD i 0 := by
        have hsub : Finset.range Λ.length ⊆ Finset.range n := Finset.range_mono hlen
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i < Λ.length := Finset.mem_range.mp hi
          simp [hilt]
        · intro i _ hi_not
          have hnlt : ¬ i < Λ.length := fun h => hi_not (Finset.mem_range.mpr h)
          simp [hnlt]
    _ = ∑ i ∈ Finset.Ico 1 Λ.length,
          ((if hn' : i < n then ν ⟨i, hn'⟩ else 0 : ℕ) : ℝ) / Λ.getD i 0 := by
        by_cases hlen0 : Λ.length = 0
        · simp [hlen0]
        · have hpos : 0 < Λ.length := Nat.pos_of_ne_zero hlen0
          have hn_pos : 0 < n := Nat.lt_of_lt_of_le hpos hlen
          have hsplit : Finset.range Λ.length = insert 0 (Finset.Ico 1 Λ.length) := by
            ext i
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            omega
          rw [hsplit, Finset.sum_insert (by simp)]
          simp [hn_pos, hν0]

/-- [c87:aux:W7a-dilation-separation] Quantitative exponent gap `a(ν) + b(ν)/λ_* - t ≥ T^{-(v-1)} / b̄` when `a(ν) < t < a(ν) + b(ν)/λ_*` for `t = 1 - ∑_{j=2}^v m_j / λ_j` and `λ_* ∈ E_{v+1}(Λ_v)`. -/
theorem dilationSeparation {n q T : ℕ} {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T)
    {lam_star : ℝ} (hlam : 0 < lam_star)
    {νBar : Fin n → ℕ} {bBar : ℕ}
    (hνBar0 : ∀ h0 : 0 < n, νBar ⟨0, h0⟩ = 0) (hbBar : 1 ≤ bBar)
    (hrep : headWt Λ νBar + (bBar : ℝ) / lam_star = 1)
    (m : ℕ → ℕ) {ν : Fin n → ℕ}
    (hν0 : ∀ h0 : 0 < n, ν ⟨0, h0⟩ = 0) (hb : 1 ≤ tailAbs Λ.length ν) :
    let t : ℝ := 1 - ∑ j ∈ Finset.Ico 1 Λ.length, (m j : ℝ) / Λ.getD j 0
    let b : ℕ := tailAbs Λ.length ν
    headWt Λ ν < t →
    t < headWt Λ ν + (b : ℝ) / lam_star →
    ((T : ℝ) ^ (Λ.length - 1))⁻¹ / (bBar : ℝ) ≤ headWt Λ ν + (b : ℝ) / lam_star - t := by
  intro t b ht_gt ht_lt
  have hlen_lt : Λ.length < n := by
    by_contra hnot
    have hge : n ≤ Λ.length := Nat.le_of_not_lt hnot
    have h0 : tailAbs Λ.length ν = 0 := tailAbs_of_ge hge ν
    omega
  have hlen : Λ.length ≤ n := hlen_lt.le
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hb
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  set lam : ℝ := (b : ℝ) / (t - headWt Λ ν)
  let aBar : ℕ → ℕ := fun i => if h : i < n then νBar ⟨i, h⟩ else 0
  let a : ℕ → ℕ := fun i => (if h : i < n then ν ⟨i, h⟩ else 0) + m i
  -- Step 1: `lam = b / (t - a(ν)) > 0` lies in `E_{v+1}(Λ)` with representation `(ν_j + m_j; b)`,
  -- `lam_star` lies in `E_{v+1}(Λ)` with representation `(νBar_j; bBar)`, and `1/lam < 1/lam_star`.
  have step1 :
      IsEsetRep Λ lam_star aBar bBar ∧
      IsEsetRep Λ lam a b ∧
      1 / lam < 1 / lam_star ∧
      lam_star ≠ lam := by
    have hrep_star : IsEsetRep Λ lam_star aBar bBar := by
      refine ⟨hlam, hbBar, ?_⟩
      rw [headWt_eq_sum_Ico hlen hνBar0]
      exact hrep
    have hsub_pos : 0 < t - headWt Λ ν := sub_pos.mpr ht_gt
    have hlam_pos : 0 < lam := div_pos hb_pos hsub_pos
    have hrep_lam : IsEsetRep Λ lam a b := by
      refine ⟨hlam_pos, hb, ?_⟩
      have hsum_a :
          (∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℝ) / Λ.getD i 0) =
            headWt Λ ν + ∑ j ∈ Finset.Ico 1 Λ.length, (m j : ℝ) / Λ.getD j 0 := by
        have hsplit_sum :
            (∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℝ) / Λ.getD i 0) =
              (∑ i ∈ Finset.Ico 1 Λ.length,
                ((if h : i < n then ν ⟨i, h⟩ else 0 : ℕ) : ℝ) / Λ.getD i 0) +
              ∑ j ∈ Finset.Ico 1 Λ.length, (m j : ℝ) / Λ.getD j 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [a]
          push_cast
          ring
        rw [hsplit_sum, headWt_eq_sum_Ico hlen hν0]
      have hb_div_lam : (b : ℝ) / lam = t - headWt Λ ν := by
        dsimp only [lam]
        exact div_div_cancel₀ hb_ne
      rw [hsum_a, hb_div_lam]
      dsimp only [t]
      ring
    have hinv_lt : 1 / lam < 1 / lam_star := by
      have hinv_lam : 1 / lam = (t - headWt Λ ν) / (b : ℝ) := by
        dsimp only [lam]
        rw [one_div, inv_div]
      have hsub_lt : t - headWt Λ ν < (b : ℝ) / lam_star := sub_lt_iff_lt_add'.mpr ht_lt
      have hdiv_lt : (t - headWt Λ ν) / (b : ℝ) < ((b : ℝ) / lam_star) / (b : ℝ) :=
        div_lt_div_of_pos_right hsub_lt hb_pos
      have hcancel : ((b : ℝ) / lam_star) / (b : ℝ) = 1 / lam_star := by
        rw [div_right_comm, div_self hb_ne]
      rw [← hinv_lam, hcancel] at hdiv_lt
      exact hdiv_lt
    have hne : lam_star ≠ lam := by
      intro heq
      rw [heq] at hinv_lt
      exact lt_irrefl _ hinv_lt
    exact ⟨hrep_star, hrep_lam, hinv_lt, hne⟩
  -- Step 2: Apply `Lem52` to `lam_star ≠ lam` and multiply by `b`.
  have step2 : ((T : ℝ) ^ (Λ.length - 1))⁻¹ / (bBar : ℝ) ≤ headWt Λ ν + (b : ℝ) / lam_star - t := by
    have hsep : ((T : ℝ) ^ (Λ.length - 1))⁻¹ / ((bBar : ℝ) * (b : ℝ)) ≤
        |1 / lam_star - 1 / lam| :=
      (Lem52 hΛ step1.2.2.2 step1.1 step1.2.1).1
    rw [abs_of_pos (sub_pos.mpr step1.2.2.1)] at hsep
    have hmul := mul_le_mul_of_nonneg_right hsep hb_pos.le
    have hlhs : ((T : ℝ) ^ (Λ.length - 1))⁻¹ / ((bBar : ℝ) * (b : ℝ)) * (b : ℝ) =
        ((T : ℝ) ^ (Λ.length - 1))⁻¹ / (bBar : ℝ) := by
      rw [← div_div, div_mul_cancel₀ _ hb_ne]
    have hrhs : (1 / lam_star - 1 / lam) * (b : ℝ) = headWt Λ ν + (b : ℝ) / lam_star - t := by
      dsimp only [lam]
      rw [sub_mul, div_mul_eq_mul_div, one_mul, one_div, inv_div, div_mul_cancel₀ _ hb_ne]
      ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  exact step2

end Catlin.C87
