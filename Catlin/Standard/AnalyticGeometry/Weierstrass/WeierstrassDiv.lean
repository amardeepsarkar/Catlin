import Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep

/-!
# Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassDiv

Convergent Weierstrass Division Theorem in `HoloGerm (n + 1)` over `HoloGerm n`.

Supporting infrastructure for `pf-p10-weierstrass-div` and `HoloGermNoetherian`.

## Main declarations

* `exists_polydisc_contraction_of_distinguished`: polydisc `ℓ¹` contraction bound for the
  lower-degree tail `W - X^s` of a distinguished polynomial `W`.
* `weierstrass_division_distinguished`: unique convergent division by a distinguished polynomial.
* `weierstrass_division`: unique convergent Weierstrass division by any regular germ
  (target of `pf-p10-weierstrass-div`).
* `weierstrass_quotient_span_range`: finite generation of the quotient `O_{n+1} / (f)` over `O_n`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep

namespace Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassDiv

/-! ### Germ and polynomial representative helpers -/

private theorem repFn_zero_eq_eval0 {m : ℕ} (g : HoloGerm m) :
    g.repFn 0 = g.eval0 :=
  congrArg Filter.Germ.value g.coe_repFn

private theorem repFn_add_eventuallyEq {m : ℕ} (g₁ g₂ : HoloGerm m) :
    (g₁ + g₂).repFn =ᶠ[𝓝 (0 : Cn m)] fun z => g₁.repFn z + g₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (g₁ + g₂).coe_repFn]
  change g₁.1 + g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) + ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem repFn_mul_eventuallyEq {m : ℕ} (g₁ g₂ : HoloGerm m) :
    (g₁ * g₂).repFn =ᶠ[𝓝 (0 : Cn m)] fun z => g₁.repFn z * g₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (g₁ * g₂).coe_repFn]
  change g₁.1 * g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) * ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem germ_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → HoloGerm m)
    (f : ι → Cn m → ℂ)
    (hg : ∀ i ∈ s, (g i).1 = (↑(f i) : Filter.Germ (𝓝 (0 : Cn m)) ℂ)) :
    (∑ i ∈ s, g i).1 = (↑(fun z => ∑ i ∈ s, f i z) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    change (g i).1 + (∑ j ∈ t, g j).1 = _
    rw [hg i (Finset.mem_insert_self i t),
      ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)), ← Filter.Germ.coe_add]
    refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => ?_)
    exact (Finset.sum_insert (f := fun j => f j z) hi).symm

private theorem tendsto_splitLeft_zero (n : ℕ) :
    Filter.Tendsto (splitLeft n 1) (𝓝 (0 : Cn (n + 1))) (𝓝 (0 : Cn n)) := by
  simpa using (splitLeft n 1).continuous.continuousAt (x := (0 : Cn (n + 1))) |>.tendsto

private theorem poly_eq_sum_range_of_degree_lt {R : Type*} [Semiring R]
    {Q : Polynomial R} {s : ℕ} (hdeg : Q.degree < (s : WithBot ℕ)) :
    Q = ∑ j ∈ Finset.range s, Polynomial.C (Q.coeff j) * Polynomial.X ^ j := by
  cases s with
  | zero =>
    have h0 : ∀ m : ℕ, Q.coeff m = 0 := fun m =>
      (Polynomial.degree_lt_iff_coeff_zero Q 0).mp hdeg m (Nat.zero_le m)
    have hQ : Q = 0 := Polynomial.ext fun m => by simp [h0 m]
    simp [hQ]
  | succ m =>
    have hnat : Q.natDegree < m + 1 := by
      by_cases hQ : Q = 0
      · simp [hQ]
      · have hd : Q.degree = (Q.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hQ
        rw [hd] at hdeg
        exact WithBot.coe_lt_coe.mp hdeg
    exact Polynomial.as_sum_range_C_mul_X_pow' Q hnat

private theorem poly_sub_X_pow_eq_sum_range {n : ℕ} {W : Polynomial (HoloGerm n)}
    (hW : IsDistinguishedPoly W) :
    W - Polynomial.X ^ W.natDegree =
      ∑ j ∈ Finset.range W.natDegree, Polynomial.C (W.coeff j) * Polynomial.X ^ j := by
  have hsum : W = (∑ j ∈ Finset.range W.natDegree, Polynomial.C (W.coeff j) * Polynomial.X ^ j) +
      Polynomial.X ^ W.natDegree := by
    conv_lhs => rw [W.as_sum_range_C_mul_X_pow, Finset.sum_range_succ]
    rw [hW.monic.coeff_natDegree, map_one, one_mul]
  exact sub_eq_of_eq_add hsum

private theorem polyToHoloGerm_sum_range_repFn_eventuallyEq {n s : ℕ}
    (c : ℕ → HoloGerm n) :
    (polyToHoloGerm n (∑ j ∈ Finset.range s, Polynomial.C (c j) * Polynomial.X ^ j)).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      fun z : Cn (n + 1) => ∑ j ∈ Finset.range s, (c j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j := by
  have hpoly_eq :
      polyToHoloGerm n (∑ j ∈ Finset.range s, Polynomial.C (c j) * Polynomial.X ^ j) =
        ∑ j ∈ Finset.range s, embedHoloGerm n (c j) * lastVarGerm n ^ j := by
    change Polynomial.eval₂ (embedHoloGerm n).toRingHom (lastVarGerm n)
        (∑ j ∈ Finset.range s, Polynomial.C (c j) * Polynomial.X ^ j) = _
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rfl
  have hlast_ev : (lastVarGerm n).1 = (↑(lastCoord n) : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) := rfl
  have hpow_ev : ∀ k : ℕ, (lastVarGerm n ^ k : HoloGerm (n + 1)).1 =
      ↑(fun z : Cn (n + 1) => (lastCoord n z) ^ k) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (lastVarGerm n ^ k).1 * (lastVarGerm n).1 = _
      rw [ih, hlast_ev, ← Filter.Germ.coe_mul]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => (pow_succ _ _).symm)
  have hterm_ev : ∀ j ∈ Finset.range s,
      (embedHoloGerm n (c j) * lastVarGerm n ^ j).1 =
        ↑(fun z : Cn (n + 1) => (c j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) := by
    intro j _
    change (embedHoloGerm n (c j)).1 * (lastVarGerm n ^ j).1 = _
    have h1 : (embedHoloGerm n (c j)).1 =
        ↑(fun z : Cn (n + 1) => (c j).repFn (splitLeft n 1 z)) := rfl
    rw [h1, hpow_ev j, ← Filter.Germ.coe_mul]
    rfl
  have hsum_ev := germ_finset_sum (Finset.range s)
    (fun j => embedHoloGerm n (c j) * lastVarGerm n ^ j)
    (fun j z => (c j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) hterm_ev
  rw [← Filter.Germ.coe_eq,
    (polyToHoloGerm n (∑ j ∈ Finset.range s, Polynomial.C (c j) * Polynomial.X ^ j)).coe_repFn,
    hpoly_eq]
  exact hsum_ev

private theorem lastVarGerm_pow_repFn_eventuallyEq (n s : ℕ) :
    (lastVarGerm n ^ s).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      fun z : Cn (n + 1) => (lastCoord n z) ^ s := by
  have hlast_ev : (lastVarGerm n).1 = (↑(lastCoord n) : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) := rfl
  have hpow_ev : (lastVarGerm n ^ s : HoloGerm (n + 1)).1 =
      ↑(fun z : Cn (n + 1) => (lastCoord n z) ^ s) := by
    induction s with
    | zero => rfl
    | succ k ih =>
      change (lastVarGerm n ^ k).1 * (lastVarGerm n).1 = _
      rw [ih, hlast_ev, ← Filter.Germ.coe_mul]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => (pow_succ _ _).symm)
  rw [← Filter.Germ.coe_eq, (lastVarGerm n ^ s).coe_repFn]
  exact hpow_ev

/-! ### Multi-index `Fin.snoc` / `liftCoeff` bridges -/

private def snocIdx {n : ℕ} (j : ℕ) (β : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) β j

private def liftCoeff {n : ℕ} (j : ℕ) (c : (Fin n → ℕ) → ℂ) (α : Fin (n + 1) → ℕ) : ℂ :=
  if α (Fin.last n) = j then c (Fin.init α) else 0

private theorem snocIdx_injective {n : ℕ} (j : ℕ) :
    Function.Injective (snocIdx (n := n) j) := by
  intro β₁ β₂ h
  have := congrArg Fin.init h
  simpa [snocIdx, Fin.init_snoc] using this

private theorem liftCoeff_snoc {n : ℕ} (j : ℕ) (c : (Fin n → ℕ) → ℂ) (β : Fin n → ℕ) :
    liftCoeff j c (snocIdx j β) = c β := by
  simp [liftCoeff, snocIdx, Fin.snoc_last, Fin.init_snoc]

private theorem liftCoeff_eq_zero_of_notMem_range {n : ℕ} (j : ℕ) (c : (Fin n → ℕ) → ℂ)
    {α : Fin (n + 1) → ℕ} (hα : α ∉ Set.range (snocIdx (n := n) j)) :
    liftCoeff j c α = 0 := by
  have hne : α (Fin.last n) ≠ j := by
    intro heq
    apply hα
    refine ⟨Fin.init α, ?_⟩
    change Fin.snoc (α := fun _ => ℕ) (Fin.init α) j = α
    rw [← heq, Fin.snoc_init_self]
  simp [liftCoeff, hne]

private theorem prod_snoc_real {n : ℕ} (ρ' : Fin n → ℝ) (r_n : ℝ)
    (β : Fin n → ℕ) (j : ℕ) :
    (∏ k : Fin (n + 1), (Fin.snoc (α := fun _ => ℝ) ρ' r_n k) ^ ((snocIdx j β) k)) =
      (∏ k : Fin n, (ρ' k) ^ (β k)) * r_n ^ j := by
  rw [Fin.prod_univ_castSucc]
  simp [snocIdx, Fin.snoc_castSucc, Fin.snoc_last]

private theorem monomCn_snoc {n : ℕ} (β : Fin n → ℕ) (j : ℕ) (z : Cn (n + 1)) :
    monomCn (snocIdx j β) z = monomCn β (splitLeft n 1 z) * (lastCoord n z) ^ j := by
  unfold monomCn
  rw [Fin.prod_univ_castSucc]
  have hlast : z (Fin.last n) = lastCoord n z := rfl
  simp only [snocIdx, Fin.snoc_castSucc, Fin.snoc_last, hlast]
  congr 1

private theorem openPolydisc_snoc_mem {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    {z : Cn (n + 1)} (hz : z ∈ openPolydisc (0 : Cn (n + 1)) (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) :
    splitLeft n 1 z ∈ openPolydisc (0 : Cn n) ρ' ∧ ‖lastCoord n z‖ < r_n := by
  rw [← joinLast_splitLeft_lastCoord z, joinLast_mem_openPolydisc_iff] at hz
  exact hz

private theorem seriesSummableAt_liftCoeff {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (_hr_n : 0 ≤ r_n) (j : ℕ) {c : (Fin n → ℕ) → ℂ} (hc : SeriesSummableAt ρ' c) :
    SeriesSummableAt (Fin.snoc (α := fun _ => ℝ) ρ' r_n) (liftCoeff j c) := by
  unfold SeriesSummableAt
  let F : (Fin (n + 1) → ℕ) → ℝ := fun α =>
    ‖liftCoeff j c α‖ * ∏ k : Fin (n + 1), (Fin.snoc (α := fun _ => ℝ) ρ' r_n k) ^ (α k)
  change Summable F
  rw [← (snocIdx_injective (n := n) j).summable_iff (f := F)
    (fun α hα => by simp [F, liftCoeff_eq_zero_of_notMem_range j c hα])]
  refine (hc.mul_right (r_n ^ j)).congr fun β => ?_
  change (‖c β‖ * ∏ k : Fin n, (ρ' k) ^ (β k)) * r_n ^ j = F (snocIdx j β)
  dsimp only [F]
  rw [liftCoeff_snoc, prod_snoc_real]
  ring

private theorem polydiscL1Norm_liftCoeff {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (_hr_n : 0 ≤ r_n) (j : ℕ) {c : (Fin n → ℕ) → ℂ} (_hc : SeriesSummableAt ρ' c) :
    polydiscL1Norm (Fin.snoc (α := fun _ => ℝ) ρ' r_n) (liftCoeff j c) =
      polydiscL1Norm ρ' c * r_n ^ j := by
  unfold polydiscL1Norm
  let F : (Fin (n + 1) → ℕ) → ℝ := fun α =>
    ‖liftCoeff j c α‖ * ∏ k : Fin (n + 1), (Fin.snoc (α := fun _ => ℝ) ρ' r_n k) ^ (α k)
  change (∑' α, F α) = _
  have hsupp : Function.support F ⊆ Set.range (snocIdx (n := n) j) := by
    intro α hα
    by_contra hnot
    apply hα
    simp [F, liftCoeff_eq_zero_of_notMem_range j c hnot]
  rw [← (snocIdx_injective (n := n) j).tsum_eq hsupp]
  calc (∑' β : Fin n → ℕ, F (snocIdx j β))
      = ∑' β : Fin n → ℕ, (‖c β‖ * ∏ k : Fin n, (ρ' k) ^ (β k)) * r_n ^ j := by
          refine tsum_congr fun β => ?_
          dsimp only [F]
          rw [liftCoeff_snoc, prod_snoc_real]
          ring
    _ = (∑' β : Fin n → ℕ, ‖c β‖ * ∏ k : Fin n, (ρ' k) ^ (β k)) * r_n ^ j := tsum_mul_right

private theorem seriesEval_liftCoeff {n : ℕ} (j : ℕ) (c : (Fin n → ℕ) → ℂ) (z : Cn (n + 1)) :
    seriesEval (liftCoeff j c) z = seriesEval c (splitLeft n 1 z) * (lastCoord n z) ^ j := by
  unfold seriesEval
  let F : (Fin (n + 1) → ℕ) → ℂ := fun α => liftCoeff j c α * monomCn α z
  change (∑' α, F α) = _
  have hsupp : Function.support F ⊆ Set.range (snocIdx (n := n) j) := by
    intro α hα
    by_contra hnot
    apply hα
    simp [F, liftCoeff_eq_zero_of_notMem_range j c hnot]
  rw [← (snocIdx_injective (n := n) j).tsum_eq hsupp]
  calc (∑' β : Fin n → ℕ, F (snocIdx j β))
      = ∑' β : Fin n → ℕ, (c β * monomCn β (splitLeft n 1 z)) * (lastCoord n z) ^ j := by
          refine tsum_congr fun β => ?_
          dsimp only [F]
          rw [liftCoeff_snoc, monomCn_snoc]
          ring
    _ = (∑' β : Fin n → ℕ, c β * monomCn β (splitLeft n 1 z)) * (lastCoord n z) ^ j :=
          tsum_mul_right

private theorem tsum_finset_sum {ι α R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    [T2Space R] [ContinuousAdd R] (s : Finset ι) {f : ι → α → R}
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' a, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [Summable.tsum_add (hf i (Finset.mem_insert_self i t))
      (summable_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private theorem seriesSummableAt_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    {ρ : Fin m → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (c : ι → (Fin m → ℕ) → ℂ)
    (hc : ∀ i ∈ s, SeriesSummableAt ρ (c i)) :
    SeriesSummableAt ρ (fun α => ∑ i ∈ s, c i α) := by
  classical
  have hsum : Summable (fun α : Fin m → ℕ =>
      ∑ i ∈ s, ‖c i α‖ * ∏ k : Fin m, (ρ k) ^ (α k)) :=
    summable_sum fun i hi => hc i hi
  refine Summable.of_nonneg_of_le (fun α => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun k _ => pow_nonneg (hρ k) _)) (fun α => ?_) hsum
  have hnn : 0 ≤ ∏ k : Fin m, (ρ k) ^ (α k) :=
    Finset.prod_nonneg fun k _ => pow_nonneg (hρ k) _
  calc ‖∑ i ∈ s, c i α‖ * ∏ k : Fin m, (ρ k) ^ (α k)
      ≤ (∑ i ∈ s, ‖c i α‖) * ∏ k : Fin m, (ρ k) ^ (α k) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) hnn
    _ = ∑ i ∈ s, ‖c i α‖ * ∏ k : Fin m, (ρ k) ^ (α k) := Finset.sum_mul _ _ _

private theorem polydiscL1Norm_finset_sum_le {m : ℕ} {ι : Type*} (s : Finset ι)
    {ρ : Fin m → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (c : ι → (Fin m → ℕ) → ℂ)
    (hc : ∀ i ∈ s, SeriesSummableAt ρ (c i)) :
    polydiscL1Norm ρ (fun α => ∑ i ∈ s, c i α) ≤ ∑ i ∈ s, polydiscL1Norm ρ (c i) := by
  have hsum_lhs := seriesSummableAt_finset_sum s hρ c hc
  have hsum_rhs : Summable (fun α : Fin m → ℕ =>
      ∑ i ∈ s, ‖c i α‖ * ∏ k : Fin m, (ρ k) ^ (α k)) :=
    summable_sum fun i hi => hc i hi
  have hle : ∀ α : Fin m → ℕ,
      ‖∑ i ∈ s, c i α‖ * ∏ k : Fin m, (ρ k) ^ (α k) ≤
        ∑ i ∈ s, ‖c i α‖ * ∏ k : Fin m, (ρ k) ^ (α k) := fun α => by
    have hnn : 0 ≤ ∏ k : Fin m, (ρ k) ^ (α k) :=
      Finset.prod_nonneg fun k _ => pow_nonneg (hρ k) _
    calc ‖∑ i ∈ s, c i α‖ * ∏ k : Fin m, (ρ k) ^ (α k)
        ≤ (∑ i ∈ s, ‖c i α‖) * ∏ k : Fin m, (ρ k) ^ (α k) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) hnn
      _ = ∑ i ∈ s, ‖c i α‖ * ∏ k : Fin m, (ρ k) ^ (α k) := Finset.sum_mul _ _ _
  calc polydiscL1Norm ρ (fun α => ∑ i ∈ s, c i α)
      ≤ ∑' α : Fin m → ℕ, ∑ i ∈ s, ‖c i α‖ * ∏ k : Fin m, (ρ k) ^ (α k) :=
        hsum_lhs.tsum_le_tsum hle hsum_rhs
    _ = ∑ i ∈ s, polydiscL1Norm ρ (c i) := tsum_finset_sum s fun i hi => hc i hi

private theorem seriesEval_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    {ρ : Fin m → ℝ} (_hρ : ∀ k, 0 ≤ ρ k) (c : ι → (Fin m → ℕ) → ℂ)
    (hc : ∀ i ∈ s, SeriesSummableAt ρ (c i)) {z : Cn m} (hz : ∀ k, ‖z k‖ ≤ ρ k) :
    seriesEval (fun α => ∑ i ∈ s, c i α) z = ∑ i ∈ s, seriesEval (c i) z := by
  have hs_z : ∀ i ∈ s, Summable (fun α : Fin m → ℕ => c i α * monomCn α z) := by
    intro i hi
    refine Summable.of_norm_bounded (hc i hi) fun α => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold monomCn
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz k) _
  unfold seriesEval
  calc (∑' α : Fin m → ℕ, (∑ i ∈ s, c i α) * monomCn α z)
      = ∑' α : Fin m → ℕ, ∑ i ∈ s, c i α * monomCn α z := by
          refine tsum_congr fun α => ?_; rw [Finset.sum_mul]
    _ = ∑ i ∈ s, ∑' α : Fin m → ℕ, c i α * monomCn α z := tsum_finset_sum s hs_z

/-! ### 1. Contraction bound for distinguished polynomials -/

theorem exists_polydisc_contraction_of_distinguished {n : ℕ} {W : Polynomial (HoloGerm n)}
    (hW : IsDistinguishedPoly W) (hs : 1 ≤ W.natDegree)
    {ρ'_max : Fin n → ℝ} (hρ'_max : ∀ k, 0 < ρ'_max k) {r_n_max : ℝ} (hr_n_max : 0 < r_n_max) :
    ∃ (ρ' : Fin n → ℝ) (r_n : ℝ),
      (∀ k, 0 < ρ' k ∧ ρ' k ≤ ρ'_max k) ∧
      (0 < r_n ∧ r_n ≤ r_n_max) ∧
      (∀ j < W.natDegree, openPolydisc (0 : Cn n) ρ' ⊆ (W.coeff j).repDom) ∧
      SeriesSummableAt (Fin.snoc ρ' r_n)
        (taylorCoeff (polyToHoloGerm n (W - Polynomial.X ^ W.natDegree)).repFn) ∧
      polydiscL1Norm (Fin.snoc ρ' r_n)
        (taylorCoeff (polyToHoloGerm n (W - Polynomial.X ^ W.natDegree)).repFn) ≤
        (1 / 2 : ℝ) * r_n ^ W.natDegree := by
  set s : ℕ := W.natDegree
  have hs_ne : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hrepr : ∀ j : Fin s, ∃ (R_j : Fin n → ℝ) (A_j : ℝ),
      (∀ k : Fin n, 0 < R_j k) ∧ 0 ≤ A_j ∧
      openPolydisc (0 : Cn n) R_j ⊆ (W.coeff j.1).repDom ∧
      DifferentiableOn ℂ (W.coeff j.1).repFn (openPolydisc (0 : Cn n) R_j) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) R_j, ‖(W.coeff j.1).repFn z‖ ≤ A_j) ∧
      (∀ α : Fin n → ℕ, ‖germTaylorCoeff (W.coeff j.1) α‖ ≤ A_j / ∏ k : Fin n, (R_j k) ^ (α k)) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) R_j,
        HasSum (fun α : Fin n → ℕ => germTaylorCoeff (W.coeff j.1) α * monomCn α z)
          ((W.coeff j.1).repFn z)) := fun j =>
    holoGerm_polydisc_series_repr (W.coeff j.1)
  let R_j : Fin s → Fin n → ℝ := fun j => Classical.choose (hrepr j)
  let A_j : Fin s → ℝ := fun j => Classical.choose (Classical.choose_spec (hrepr j))
  have hspec : ∀ j : Fin s,
      (∀ k : Fin n, 0 < R_j j k) ∧ 0 ≤ A_j j ∧
      openPolydisc (0 : Cn n) (R_j j) ⊆ (W.coeff j.1).repDom ∧
      DifferentiableOn ℂ (W.coeff j.1).repFn (openPolydisc (0 : Cn n) (R_j j)) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) (R_j j), ‖(W.coeff j.1).repFn z‖ ≤ A_j j) ∧
      (∀ α : Fin n → ℕ, ‖germTaylorCoeff (W.coeff j.1) α‖ ≤ A_j j / ∏ k : Fin n, (R_j j k) ^ (α k)) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) (R_j j),
        HasSum (fun α : Fin n → ℕ => germTaylorCoeff (W.coeff j.1) α * monomCn α z)
          ((W.coeff j.1).repFn z)) := fun j =>
    Classical.choose_spec (Classical.choose_spec (hrepr j))
  let R' : Fin n → ℝ := fun k =>
    min (ρ'_max k) ((Finset.univ : Finset (Fin s)).inf' Finset.univ_nonempty fun j => R_j j k)
  have hR'_pos : ∀ k, 0 < R' k := fun k => by
    refine lt_min (hρ'_max k) ?_
    rw [Finset.lt_inf'_iff Finset.univ_nonempty]
    intro j _
    exact (hspec j).1 k
  have hR'_le_max : ∀ k, R' k ≤ ρ'_max k := fun k => min_le_left _ _
  have hR'_le_j : ∀ j : Fin s, ∀ k, R' k ≤ R_j j k := fun j k =>
    (min_le_right _ _).trans (Finset.inf'_le (fun j => R_j j k) (Finset.mem_univ j))
  have hpoly_sub_j : ∀ j : Fin s, openPolydisc (0 : Cn n) R' ⊆ openPolydisc (0 : Cn n) (R_j j) :=
    fun j z hz k => (hz k).trans_le (hR'_le_j j k)
  let A : ℝ := ∑ j : Fin s, A_j j
  have hAj_le_A : ∀ j : Fin s, A_j j ≤ A := fun j =>
    Finset.single_le_sum (fun i _ => (hspec i).2.1) (Finset.mem_univ j)
  let r_n : ℝ := r_n_max
  let M : ℝ := A * ∑ j : Fin s, r_n ^ (j : ℕ)
  have htarget_pos : 0 < (1 / 2 : ℝ) * r_n ^ s := by positivity
  let phi : ℝ → ℝ := fun θ => M * ((1 - θ)⁻¹ ^ n - 1)
  have hphi_cont : ContinuousAt phi 0 := by
    have h1 : ContinuousAt (fun θ : ℝ => 1 - θ) 0 := continuousAt_const.sub continuousAt_id
    have h2 : ContinuousAt (fun θ : ℝ => (1 - θ)⁻¹) 0 := h1.inv₀ (by norm_num)
    exact continuousAt_const.mul ((h2.pow n).sub continuousAt_const)
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hev_lt : ∀ᶠ θ in 𝓝 (0 : ℝ), phi θ < (1 / 2 : ℝ) * r_n ^ s :=
    hphi_cont.eventually (gt_mem_nhds (by simpa [hphi0] using htarget_pos))
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhds_iff.mp hev_lt
  let θ : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have hθ0 : 0 < θ := lt_min (by norm_num) (half_pos hδ_pos)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hθ0.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hphi_θ : phi θ ≤ (1 / 2 : ℝ) * r_n ^ s := (hδ_lt hθ_ball).le
  let ρ' : Fin n → ℝ := fun k => θ * R' k
  have hρ'_pos : ∀ k, 0 < ρ' k := fun k => mul_pos hθ0 (hR'_pos k)
  have hρ'_le : ∀ k, ρ' k ≤ ρ'_max k := fun k =>
    (mul_le_of_le_one_left (hR'_pos k).le hθ1.le).trans (hR'_le_max k)
  have hρ'_lt_R' : ∀ k, ρ' k < R' k := fun k => mul_lt_of_lt_one_left (hR'_pos k) hθ1
  have hsub_ρ'R' : openPolydisc (0 : Cn n) ρ' ⊆ openPolydisc (0 : Cn n) R' :=
    fun z hz k => (hz k).trans (hρ'_lt_R' k)
  let ρ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) ρ' r_n
  have hρ_pos : ∀ k : Fin (n + 1), 0 < ρ k := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [ρ] using hr_n_max
    · simpa [ρ] using hρ'_pos i
  let c_j : Fin s → (Fin (n + 1) → ℕ) → ℂ := fun j =>
    liftCoeff j.1 (germTaylorCoeff (W.coeff j.1))
  let c : (Fin (n + 1) → ℕ) → ℂ := fun α => ∑ j : Fin s, c_j j α
  have hc_j_sum_left : ∀ j : Fin s, SeriesSummableAt ρ' (germTaylorCoeff (W.coeff j.1)) := by
    intro j
    exact seriesSummableAt_taylorCoeff_of_openPolydisc hR'_pos (fun k => (hρ'_pos k).le) hρ'_lt_R'
      ((hspec j).2.2.2.1.mono (hpoly_sub_j j))
      fun z hz => ((hspec j).2.2.2.2.1 z (hpoly_sub_j j hz)).trans (hAj_le_A j)
  have hc_j_sum : ∀ j : Fin s, SeriesSummableAt ρ (c_j j) := fun j =>
    seriesSummableAt_liftCoeff hr_n_max.le j.1 (hc_j_sum_left j)
  have hc_sum : SeriesSummableAt ρ c :=
    seriesSummableAt_finset_sum Finset.univ (fun k => (hρ_pos k).le) c_j fun j _ => hc_j_sum j
  have hnorm_j : ∀ j : Fin s,
      polydiscL1Norm ρ (c_j j) ≤ A * ((1 - θ)⁻¹ ^ n - 1) * r_n ^ (j : ℕ) := by
    intro j
    rw [polydiscL1Norm_liftCoeff hr_n_max.le j.1 (hc_j_sum_left j)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_n_max.le _)
    have hf0 : (W.coeff j.1).repFn 0 = 0 := by
      rw [repFn_zero_eq_eval0]
      exact (mem_maxIdeal_iff _).mp (hW.mem j.2)
    exact polydiscL1Norm_scale_le_of_eval_zero hR'_pos ((hspec j).2.2.2.1.mono (hpoly_sub_j j))
      (fun z hz => ((hspec j).2.2.2.2.1 z (hpoly_sub_j j hz)).trans (hAj_le_A j)) hf0 hθ0 hθ1
  have hnorm_c : polydiscL1Norm ρ c ≤ (1 / 2 : ℝ) * r_n ^ s := by
    calc polydiscL1Norm ρ c
        ≤ ∑ j : Fin s, polydiscL1Norm ρ (c_j j) :=
          polydiscL1Norm_finset_sum_le Finset.univ (fun k => (hρ_pos k).le) c_j fun j _ => hc_j_sum j
      _ ≤ ∑ j : Fin s, A * ((1 - θ)⁻¹ ^ n - 1) * r_n ^ (j : ℕ) :=
          Finset.sum_le_sum fun j _ => hnorm_j j
      _ = M * ((1 - θ)⁻¹ ^ n - 1) := by
          rw [← Finset.mul_sum]; dsimp [M]; ring
      _ ≤ (1 / 2 : ℝ) * r_n ^ s := hphi_θ
  have hev_rep : (polyToHoloGerm n (W - Polynomial.X ^ s)).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      seriesEval c := by
    have h1 : (polyToHoloGerm n (W - Polynomial.X ^ s)).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
        fun z : Cn (n + 1) =>
          ∑ j ∈ Finset.range s, (W.coeff j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j := by
      rw [poly_sub_X_pow_eq_sum_range hW]
      exact polyToHoloGerm_sum_range_repFn_eventuallyEq fun j => W.coeff j
    have h2 : (fun z : Cn (n + 1) =>
          ∑ j ∈ Finset.range s, (W.coeff j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) =ᶠ[𝓝 (0 : Cn (n + 1))]
        seriesEval c := by
      refine Filter.eventually_of_mem
        ((isOpen_openPolydisc (0 : Cn (n + 1)) ρ).mem_nhds
          (self_mem_openPolydisc 0 hρ_pos)) fun z hz => ?_
      have hzw := openPolydisc_snoc_mem hz
      have hz'_R : splitLeft n 1 z ∈ openPolydisc (0 : Cn n) R' := hsub_ρ'R' hzw.1
      have hsum_j : ∀ j : Fin s,
          seriesEval (germTaylorCoeff (W.coeff j.1)) (splitLeft n 1 z) = (W.coeff j.1).repFn (splitLeft n 1 z) :=
        fun j => ((hspec j).2.2.2.2.2.2 (splitLeft n 1 z) (hpoly_sub_j j hz'_R)).tsum_eq
      have hse_sum : seriesEval c z = ∑ j : Fin s, seriesEval (c_j j) z :=
        seriesEval_finset_sum Finset.univ (fun k => (hρ_pos k).le) c_j (fun j _ => hc_j_sum j)
          fun k => by simpa [openPolydisc] using (hz k).le
      dsimp only
      rw [hse_sum, ← Fin.sum_univ_eq_sum_range fun j =>
          (W.coeff j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c_j]
      rw [seriesEval_liftCoeff, hsum_j j]
    exact h1.trans h2
  have htaylor_eq : taylorCoeff (polyToHoloGerm n (W - Polynomial.X ^ s)).repFn = c := by
    funext α
    rw [taylorCoeff_congr_eventuallyEq hev_rep α,
      taylorCoeff_seriesEval_of_seriesSummableAt hρ_pos hc_sum α]
  refine ⟨ρ', r_n, fun k => ⟨hρ'_pos k, hρ'_le k⟩, ⟨hr_n_max, le_rfl⟩, fun j hj => ?_, ?_, ?_⟩
  · exact hsub_ρ'R'.trans ((hpoly_sub_j ⟨j, hj⟩).trans (hspec ⟨j, hj⟩).2.2.1)
  · change SeriesSummableAt ρ (taylorCoeff (polyToHoloGerm n (W - Polynomial.X ^ s)).repFn)
    rw [htaylor_eq]
    exact hc_sum
  · change polydiscL1Norm ρ (taylorCoeff (polyToHoloGerm n (W - Polynomial.X ^ s)).repFn) ≤
      (1 / 2 : ℝ) * r_n ^ s
    rw [htaylor_eq]
    exact hnorm_c

/-! ### `PolydiscL1` shift, truncation, and multiplication operators -/

private def addLast {n : ℕ} (s : ℕ) (β : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (Fin.init β) (β (Fin.last n) + s)

private def subLast {n : ℕ} (s : ℕ) (α : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (Fin.init α) (α (Fin.last n) - s)

private theorem addLast_injective {n : ℕ} (s : ℕ) :
    Function.Injective (addLast (n := n) s) := by
  intro β₁ β₂ h
  have hinit : Fin.init β₁ = Fin.init β₂ := by
    have := congrArg Fin.init h
    simpa [addLast, Fin.init_snoc] using this
  have hlast : β₁ (Fin.last n) = β₂ (Fin.last n) := by
    have := congrArg (fun γ => γ (Fin.last n)) h
    simp only [addLast, Fin.snoc_last] at this
    omega
  rw [← Fin.snoc_init_self β₁, ← Fin.snoc_init_self β₂, hinit, hlast]

private theorem addLast_last {n : ℕ} (s : ℕ) (β : Fin (n + 1) → ℕ) :
    addLast s β (Fin.last n) = β (Fin.last n) + s := by
  simp [addLast, Fin.snoc_last]

private theorem subLast_addLast {n : ℕ} (s : ℕ) (β : Fin (n + 1) → ℕ) :
    subLast s (addLast s β) = β := by
  simp only [subLast, addLast, Fin.init_snoc, Fin.snoc_last, Nat.add_sub_cancel]
  exact Fin.snoc_init_self β

private theorem addLast_subLast {n : ℕ} {s : ℕ} {α : Fin (n + 1) → ℕ}
    (hα : s ≤ α (Fin.last n)) : addLast s (subLast s α) = α := by
  simp only [addLast, subLast, Fin.init_snoc, Fin.snoc_last, Nat.sub_add_cancel hα]
  exact Fin.snoc_init_self α

private theorem mem_range_addLast_iff {n : ℕ} (s : ℕ) (α : Fin (n + 1) → ℕ) :
    α ∈ Set.range (addLast (n := n) s) ↔ s ≤ α (Fin.last n) := by
  constructor
  · rintro ⟨β, rfl⟩
    rw [addLast_last]
    omega
  · intro h
    exact ⟨subLast s α, addLast_subLast h⟩

private theorem prod_addLast_complex {n : ℕ} (ρ : Fin (n + 1) → ℝ) (s : ℕ)
    (β : Fin (n + 1) → ℕ) :
    (∏ k : Fin (n + 1), (ρ k : ℂ) ^ ((addLast s β) k)) =
      (∏ k : Fin (n + 1), (ρ k : ℂ) ^ (β k)) * (ρ (Fin.last n) : ℂ) ^ s := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [addLast, Fin.snoc_castSucc, Fin.snoc_last, pow_add]
  have hcast : ∀ i : Fin n, Fin.init β i = β i.castSucc := fun _ => rfl
  simp_rw [hcast]
  ring

private theorem monomCn_addLast {n : ℕ} (s : ℕ) (β : Fin (n + 1) → ℕ) (z : Cn (n + 1)) :
    monomCn (addLast s β) z = (lastCoord n z) ^ s * monomCn β z := by
  unfold monomCn
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hcast : ∀ i : Fin n, Fin.init β i = β i.castSucc := fun _ => rfl
  have hlast : z (Fin.last n) = lastCoord n z := rfl
  simp only [addLast, Fin.snoc_castSucc, Fin.snoc_last, pow_add, hlast]
  simp_rw [hcast]
  ring

private theorem polydiscL1_ext {m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ k, 0 < ρ k)
    {x y : PolydiscL1 ρ} (h : ∀ α, polydiscL1Coeff ρ x α = polydiscL1Coeff ρ y α) : x = y := by
  ext α
  have hne : (∏ k : Fin m, (ρ k : ℂ) ^ (α k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hρ k).ne')
  have hα := h α
  unfold polydiscL1Coeff at hα
  exact (div_left_inj' hne).mp hα

private theorem polydiscL1Coeff_sub {m : ℕ} (ρ : Fin m → ℝ) (x y : PolydiscL1 ρ)
    (α : Fin m → ℕ) :
    polydiscL1Coeff ρ (x - y) α = polydiscL1Coeff ρ x α - polydiscL1Coeff ρ y α := by
  simp [polydiscL1Coeff, sub_div]

private noncomputable def quotShift {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (s : ℕ) (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) :
    PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n) :=
  ⟨fun β => (r_n : ℂ)⁻¹ ^ s * x (addLast s β), by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hx := (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at hx
    have hcomp := hx.comp_injective (addLast_injective (n := n) s)
    refine (hcomp.mul_left (‖(r_n : ℂ)⁻¹ ^ s‖)).congr fun β => ?_
    change ‖(r_n : ℂ)⁻¹ ^ s‖ * ‖x (addLast s β)‖ = ‖(r_n : ℂ)⁻¹ ^ s * x (addLast s β)‖
    rw [norm_mul]⟩

private theorem quotShift_apply {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (s : ℕ) (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) (β : Fin (n + 1) → ℕ) :
    quotShift s x β = (r_n : ℂ)⁻¹ ^ s * x (addLast s β) := rfl

private theorem quotShift_coeff {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ} (hr_n : r_n ≠ 0)
    (s : ℕ) (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) (β : Fin (n + 1) → ℕ) :
    polydiscL1Coeff (Fin.snoc (α := fun _ => ℝ) ρ' r_n) (quotShift s x) β =
      polydiscL1Coeff (Fin.snoc (α := fun _ => ℝ) ρ' r_n) x (addLast s β) := by
  unfold polydiscL1Coeff
  rw [quotShift_apply, prod_addLast_complex, Fin.snoc_last]
  have hne : (r_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_n
  rw [inv_pow, ← div_eq_inv_mul, div_div, mul_comm ((r_n : ℂ) ^ s)]

private theorem quotShift_sub {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (s : ℕ) (x y : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) :
    quotShift s (x - y) = quotShift s x - quotShift s y := by
  ext β
  change (r_n : ℂ)⁻¹ ^ s * (x (addLast s β) - y (addLast s β)) =
    (r_n : ℂ)⁻¹ ^ s * x (addLast s β) - (r_n : ℂ)⁻¹ ^ s * y (addLast s β)
  exact mul_sub _ _ _

private theorem norm_quotShift_le {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ} (hr_n : 0 < r_n)
    (s : ℕ) (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) :
    ‖quotShift s x‖ ≤ r_n⁻¹ ^ s * ‖x‖ := by
  have hx := (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hx
  have hcomp := hx.comp_injective (addLast_injective (n := n) s)
  rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) (quotShift s x),
    lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x]
  simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one]
  have h1 : (∑' β : Fin (n + 1) → ℕ, ‖(quotShift s x) β‖) =
      r_n⁻¹ ^ s * ∑' β : Fin (n + 1) → ℕ, ‖x (addLast s β)‖ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun β => ?_
    rw [quotShift_apply, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr_n.le]
  have h2 : (∑' β : Fin (n + 1) → ℕ, ‖x (addLast s β)‖) ≤ ∑' α : Fin (n + 1) → ℕ, ‖x α‖ :=
    hcomp.tsum_le_tsum_of_inj (addLast s) (addLast_injective s)
      (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hx
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.mpr hr_n.le) s)

private noncomputable def remTrunc {n : ℕ} {ρ : Fin (n + 1) → ℝ}
    (s : ℕ) (x : PolydiscL1 ρ) : PolydiscL1 ρ :=
  ⟨fun α => if α (Fin.last n) < s then x α else 0, by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hx := (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at hx
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_) hx
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg (x α)⟩

private theorem remTrunc_apply {n : ℕ} {ρ : Fin (n + 1) → ℝ}
    (s : ℕ) (x : PolydiscL1 ρ) (α : Fin (n + 1) → ℕ) :
    remTrunc s x α = if α (Fin.last n) < s then x α else 0 := rfl

private theorem remTrunc_coeff {n : ℕ} {ρ : Fin (n + 1) → ℝ}
    (s : ℕ) (x : PolydiscL1 ρ) (α : Fin (n + 1) → ℕ) :
    polydiscL1Coeff ρ (remTrunc s x) α =
      if α (Fin.last n) < s then polydiscL1Coeff ρ x α else 0 := by
  unfold polydiscL1Coeff
  rw [remTrunc_apply]
  split_ifs <;> simp

private noncomputable def shiftUp {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (s : ℕ) (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) :
    PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n) :=
  ⟨fun α => if s ≤ α (Fin.last n) then (r_n : ℂ) ^ s * x (subLast s α) else 0, by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hx := (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at hx
    rw [← (addLast_injective (n := n) s).summable_iff (fun α hα => by
      have hnot : ¬ s ≤ α (Fin.last n) := (mem_range_addLast_iff s α).not.mp hα
      simp [hnot])]
    refine (hx.mul_left ‖(r_n : ℂ) ^ s‖).congr fun β => ?_
    have hge : s ≤ addLast s β (Fin.last n) := by rw [addLast_last]; omega
    change ‖(r_n : ℂ) ^ s‖ * ‖x β‖ =
      ‖if s ≤ addLast s β (Fin.last n) then (r_n : ℂ) ^ s * x (subLast s (addLast s β)) else 0‖
    simp only [hge, ↓reduceIte, subLast_addLast, norm_mul]⟩

private theorem shiftUp_apply {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (s : ℕ) (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) (α : Fin (n + 1) → ℕ) :
    shiftUp s x α = if s ≤ α (Fin.last n) then (r_n : ℂ) ^ s * x (subLast s α) else 0 := rfl

private theorem quotShift_shiftUp_add {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ} (hr_n : r_n ≠ 0)
    (s : ℕ) (q r : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n))
    (hr : ∀ α, s ≤ α (Fin.last n) → r α = 0) :
    quotShift s (shiftUp s q + r) = q := by
  ext β
  have hge : s ≤ addLast s β (Fin.last n) := by rw [addLast_last]; omega
  change (r_n : ℂ)⁻¹ ^ s * ((if s ≤ addLast s β (Fin.last n) then
    (r_n : ℂ) ^ s * q (subLast s (addLast s β)) else 0) + r (addLast s β)) = q β
  simp only [hr _ hge, add_zero, hge, ↓reduceIte, subLast_addLast]
  have hne : (r_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_n
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero s hne), one_mul]

private theorem remTrunc_shiftUp_add {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (s : ℕ) (q r : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n))
    (hr : ∀ α, s ≤ α (Fin.last n) → r α = 0) :
    remTrunc s (shiftUp s q + r) = r := by
  ext α
  change (if α (Fin.last n) < s then
    (if s ≤ α (Fin.last n) then (r_n : ℂ) ^ s * q (subLast s α) else 0) + r α else 0) = r α
  by_cases hlt : α (Fin.last n) < s
  · have hnot : ¬ s ≤ α (Fin.last n) := by omega
    simp [hlt, hnot]
  · have hge : s ≤ α (Fin.last n) := by omega
    simp [hlt, (hr α hge).symm]

private noncomputable def mulL1 {m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ k, 0 < ρ k)
    (x y : PolydiscL1 ρ) : PolydiscL1 ρ :=
  ⟨fun α => seriesMul (polydiscL1Coeff ρ x) (polydiscL1Coeff ρ y) α *
      ∏ k : Fin m, (ρ k : ℂ) ^ (α k), by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hm := seriesSummableAt_mul (fun k => (hρ k).le)
      (seriesSummableAt_polydiscL1Coeff hρ x) (seriesSummableAt_polydiscL1Coeff hρ y)
    refine hm.congr fun α => ?_
    rw [norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hρ k).le]⟩

private theorem mulL1_coeff {m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ k, 0 < ρ k)
    (x y : PolydiscL1 ρ) (α : Fin m → ℕ) :
    polydiscL1Coeff ρ (mulL1 hρ x y) α = seriesMul (polydiscL1Coeff ρ x) (polydiscL1Coeff ρ y) α := by
  have hne : (∏ k : Fin m, (ρ k : ℂ) ^ (α k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hρ k).ne')
  change (seriesMul (polydiscL1Coeff ρ x) (polydiscL1Coeff ρ y) α * ∏ k : Fin m, (ρ k : ℂ) ^ (α k)) /
    ∏ k : Fin m, (ρ k : ℂ) ^ (α k) = _
  exact mul_div_cancel_right₀ _ hne

private theorem mulL1_sub_left {m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ k, 0 < ρ k)
    (x₁ x₂ y : PolydiscL1 ρ) :
    mulL1 hρ (x₁ - x₂) y = mulL1 hρ x₁ y - mulL1 hρ x₂ y := by
  refine polydiscL1_ext hρ fun α => ?_
  rw [polydiscL1Coeff_sub, mulL1_coeff, mulL1_coeff, mulL1_coeff]
  simp only [seriesMul, polydiscL1Coeff_sub, sub_mul, Finset.sum_sub_distrib]

private theorem norm_mulL1_le {m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ k, 0 < ρ k)
    (x y : PolydiscL1 ρ) :
    ‖mulL1 hρ x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_polydiscL1_eq hρ (mulL1 hρ x y), norm_polydiscL1_eq hρ x, norm_polydiscL1_eq hρ y]
  have h1 := polydiscL1Norm_mul_le (fun k => (hρ k).le)
    (seriesSummableAt_polydiscL1Coeff hρ x) (seriesSummableAt_polydiscL1Coeff hρ y)
  have hcoeff : polydiscL1Coeff ρ (mulL1 hρ x y) =
      seriesMul (polydiscL1Coeff ρ x) (polydiscL1Coeff ρ y) :=
    funext (mulL1_coeff hρ x y)
  rwa [hcoeff]

private theorem summable_seriesEval_polydiscL1 {m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ k, 0 < ρ k)
    (x : PolydiscL1 ρ) {z : Cn m} (hz : ∀ k, ‖z k‖ ≤ ρ k) :
    Summable (fun α : Fin m → ℕ => polydiscL1Coeff ρ x α * monomCn α z) := by
  refine Summable.of_norm_bounded (seriesSummableAt_polydiscL1Coeff hρ x) fun α => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold monomCn
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz k) _

private theorem seriesEval_polydiscL1_split {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (hρ' : ∀ k, 0 < ρ' k) (hr_n : 0 < r_n) (s : ℕ)
    (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) {z : Cn (n + 1)}
    (hz : z ∈ openPolydisc (0 : Cn (n + 1)) (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) :
    seriesEval (polydiscL1Coeff (Fin.snoc (α := fun _ => ℝ) ρ' r_n) x) z =
      (lastCoord n z) ^ s *
        seriesEval (polydiscL1Coeff (Fin.snoc (α := fun _ => ℝ) ρ' r_n) (quotShift s x)) z +
        seriesEval (polydiscL1Coeff (Fin.snoc (α := fun _ => ℝ) ρ' r_n) (remTrunc s x)) z := by
  let ρ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) ρ' r_n
  have hρ : ∀ k : Fin (n + 1), 0 < ρ k := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [ρ] using hr_n
    · simpa [ρ] using hρ' i
  have hz_le : ∀ k, ‖z k‖ ≤ ρ k := fun k => by simpa [openPolydisc] using (hz k).le
  have ha_sum := summable_seriesEval_polydiscL1 hρ x hz_le
  have hrem_sum := summable_seriesEval_polydiscL1 hρ (remTrunc s x) hz_le
  let a : (Fin (n + 1) → ℕ) → ℂ := fun α => polydiscL1Coeff ρ x α * monomCn α z
  let a_rem : (Fin (n + 1) → ℕ) → ℂ := fun α => polydiscL1Coeff ρ (remTrunc s x) α * monomCn α z
  let a_high : (Fin (n + 1) → ℕ) → ℂ := fun α => a α - a_rem α
  have hhigh_sum : Summable a_high := ha_sum.sub hrem_sum
  have hsplit : seriesEval (polydiscL1Coeff ρ x) z =
      (∑' α, a_high α) + seriesEval (polydiscL1Coeff ρ (remTrunc s x)) z := by
    change (∑' α, a α) = (∑' α, a_high α) + ∑' α, a_rem α
    rw [← hhigh_sum.tsum_add hrem_sum]
    refine tsum_congr fun α => by ring
  have hhigh_eq : ∀ α, a_high α = if s ≤ α (Fin.last n) then a α else 0 := fun α => by
    dsimp only [a_high, a_rem, a]
    rw [remTrunc_coeff]
    by_cases hlt : α (Fin.last n) < s
    · have hnot : ¬ s ≤ α (Fin.last n) := by omega
      simp [hlt, hnot]
    · have hge : s ≤ α (Fin.last n) := by omega
      simp [hlt, hge]
  have hsupp : Function.support a_high ⊆ Set.range (addLast (n := n) s) := by
    intro α hα
    by_contra hnot
    apply hα
    have hnot_ge : ¬ s ≤ α (Fin.last n) := (mem_range_addLast_iff s α).not.mp hnot
    simp [hhigh_eq, hnot_ge]
  have hhigh_tsum : (∑' α, a_high α) =
      (lastCoord n z) ^ s * seriesEval (polydiscL1Coeff ρ (quotShift s x)) z := by
    rw [← (addLast_injective (n := n) s).tsum_eq hsupp]
    unfold seriesEval
    rw [← tsum_mul_left]
    refine tsum_congr fun β => ?_
    have hge : s ≤ addLast s β (Fin.last n) := by rw [addLast_last]; omega
    simp only [hhigh_eq, hge, ↓reduceIte]
    dsimp only [a]
    rw [← quotShift_coeff hr_n.ne' s x β, monomCn_addLast]
    ring
  rw [hsplit, hhigh_tsum]

private noncomputable def sliceSeq {n : ℕ} {ρ : Fin (n + 1) → ℝ}
    (x : PolydiscL1 ρ) (j : ℕ) (β : Fin n → ℕ) : ℂ :=
  polydiscL1Coeff ρ x (snocIdx j β)

private theorem seriesSummableAt_sliceSeq {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (hρ' : ∀ k, 0 < ρ' k) (hr_n : 0 < r_n)
    (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) (j : ℕ) :
    SeriesSummableAt ρ' (sliceSeq x j) := by
  let ρ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) ρ' r_n
  have hρ : ∀ k : Fin (n + 1), 0 < ρ k := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [ρ] using hr_n
    · simpa [ρ] using hρ' i
  have hx := (seriesSummableAt_polydiscL1Coeff hρ x).comp_injective (snocIdx_injective (n := n) j)
  refine (hx.mul_left ((r_n ^ j)⁻¹)).congr fun β => ?_
  change (r_n ^ j)⁻¹ * (‖polydiscL1Coeff ρ x (snocIdx j β)‖ *
      ∏ k : Fin (n + 1), (ρ k) ^ ((snocIdx j β) k)) =
    ‖sliceSeq x j β‖ * ∏ k : Fin n, (ρ' k) ^ (β k)
  rw [prod_snoc_real]
  dsimp only [sliceSeq, ρ]
  have hne : r_n ^ j ≠ 0 := pow_ne_zero j hr_n.ne'
  field_simp [hne]

private noncomputable def remPoly {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (hρ' : ∀ k, 0 < ρ' k) (hr_n : 0 < r_n) (s : ℕ)
    (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) : Polynomial (HoloGerm n) :=
  ∑ j ∈ Finset.range s,
    Polynomial.C (HoloGerm.ofHoloOn (seriesEval (sliceSeq x j))
      (isOpen_openPolydisc (0 : Cn n) ρ') (self_mem_openPolydisc 0 hρ')
      (differentiableOn_seriesEval_of_seriesSummableAt hρ' (seriesSummableAt_sliceSeq hρ' hr_n x j))) *
      Polynomial.X ^ j

private theorem remPoly_degree_lt {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (hρ' : ∀ k, 0 < ρ' k) (hr_n : 0 < r_n) (s : ℕ)
    (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) :
    (remPoly hρ' hr_n s x).degree < (s : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [remPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_lt : j < s := Finset.mem_range.mp hj
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · omega
  · rfl

private theorem polydiscL1Coeff_remTrunc_eq_sum {n : ℕ} {ρ : Fin (n + 1) → ℝ}
    (s : ℕ) (x : PolydiscL1 ρ) (α : Fin (n + 1) → ℕ) :
    polydiscL1Coeff ρ (remTrunc s x) α =
      ∑ j ∈ Finset.range s, liftCoeff j (sliceSeq x j) α := by
  rw [remTrunc_coeff]
  by_cases hlt : α (Fin.last n) < s
  · simp only [hlt, ↓reduceIte]
    rw [Finset.sum_eq_single (α (Fin.last n))
      (fun j _ hj => by simp [liftCoeff, hj.symm])
      (fun hnot => absurd (Finset.mem_range.mpr hlt) hnot)]
    simp only [liftCoeff, ↓reduceIte, sliceSeq, snocIdx, Fin.snoc_init_self]
  · simp only [hlt, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < s := Finset.mem_range.mp hj
    have hne : α (Fin.last n) ≠ j := by omega
    simp [liftCoeff, hne]

private theorem polyToHoloGerm_remPoly_repFn_eventuallyEq {n : ℕ} {ρ' : Fin n → ℝ} {r_n : ℝ}
    (hρ' : ∀ k, 0 < ρ' k) (hr_n : 0 < r_n) (s : ℕ)
    (x : PolydiscL1 (Fin.snoc (α := fun _ => ℝ) ρ' r_n)) :
    (polyToHoloGerm n (remPoly hρ' hr_n s x)).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      seriesEval (polydiscL1Coeff (Fin.snoc (α := fun _ => ℝ) ρ' r_n) (remTrunc s x)) := by
  let ρ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) ρ' r_n
  have hρ : ∀ k : Fin (n + 1), 0 < ρ k := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [ρ] using hr_n
    · simpa [ρ] using hρ' i
  let cj : ℕ → HoloGerm n := fun j =>
    HoloGerm.ofHoloOn (seriesEval (sliceSeq x j))
      (isOpen_openPolydisc (0 : Cn n) ρ') (self_mem_openPolydisc 0 hρ')
      (differentiableOn_seriesEval_of_seriesSummableAt hρ' (seriesSummableAt_sliceSeq hρ' hr_n x j))
  have h1 : (polyToHoloGerm n (remPoly hρ' hr_n s x)).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      fun z : Cn (n + 1) =>
        ∑ j ∈ Finset.range s, (cj j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j :=
    polyToHoloGerm_sum_range_repFn_eventuallyEq cj
  have hcj_ev : ∀ j ∈ Finset.range s,
      (fun z : Cn (n + 1) => (cj j).repFn (splitLeft n 1 z)) =ᶠ[𝓝 (0 : Cn (n + 1))]
        fun z : Cn (n + 1) => seriesEval (sliceSeq x j) (splitLeft n 1 z) := fun j _ =>
    (tendsto_splitLeft_zero n).eventually (HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _)
  have hsum_ev :
      (fun z : Cn (n + 1) => ∑ j ∈ Finset.range s, (cj j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) =ᶠ[𝓝 (0 : Cn (n + 1))]
        fun z : Cn (n + 1) => ∑ j ∈ Finset.range s, seriesEval (sliceSeq x j) (splitLeft n 1 z) * (lastCoord n z) ^ j := by
    have hall : ∀ᶠ z in 𝓝 (0 : Cn (n + 1)), ∀ j ∈ Finset.range s,
        (cj j).repFn (splitLeft n 1 z) = seriesEval (sliceSeq x j) (splitLeft n 1 z) :=
      (Filter.eventually_all_finset (Finset.range s)).mpr hcj_ev
    refine hall.mono fun z hz => Finset.sum_congr rfl fun j hj => ?_
    rw [hz j hj]
  have h2 :
      (fun z : Cn (n + 1) => ∑ j ∈ Finset.range s, seriesEval (sliceSeq x j) (splitLeft n 1 z) * (lastCoord n z) ^ j) =ᶠ[𝓝 (0 : Cn (n + 1))]
        seriesEval (polydiscL1Coeff ρ (remTrunc s x)) := by
    refine Filter.eventually_of_mem
      ((isOpen_openPolydisc (0 : Cn (n + 1)) ρ).mem_nhds (self_mem_openPolydisc 0 hρ)) fun z hz => ?_
    have hcoeff : polydiscL1Coeff ρ (remTrunc s x) =
        fun α => ∑ j ∈ Finset.range s, liftCoeff j (sliceSeq x j) α :=
      funext (polydiscL1Coeff_remTrunc_eq_sum s x)
    rw [hcoeff, seriesEval_finset_sum (Finset.range s) (fun k => (hρ k).le)
      (fun j => liftCoeff j (sliceSeq x j))
      (fun j _ => seriesSummableAt_liftCoeff hr_n.le j (seriesSummableAt_sliceSeq hρ' hr_n x j))
      (fun k => by simpa [openPolydisc] using (hz k).le)]
    refine Finset.sum_congr rfl fun j _ => (seriesEval_liftCoeff j (sliceSeq x j) z).symm
  exact h1.trans (hsum_ev.trans h2)

/-! ### 2. Weierstrass Division for distinguished polynomials -/

private theorem weierstrass_division_distinguished_exists {n : ℕ}
    {W : Polynomial (HoloGerm n)} (hW : IsDistinguishedPoly W)
    (hs : 1 ≤ W.natDegree) (g : HoloGerm (n + 1)) :
    ∃ (q : HoloGerm (n + 1)) (r : Polynomial (HoloGerm n)),
      r.degree < (W.natDegree : WithBot ℕ) ∧
      g = q * polyToHoloGerm n W + polyToHoloGerm n r := by
  set s : ℕ := W.natDegree
  let P : Polynomial (HoloGerm n) := W - Polynomial.X ^ s
  have hP_W : polyToHoloGerm n W = lastVarGerm n ^ s + polyToHoloGerm n P := by
    have hW_eq : W = Polynomial.X ^ s + P := by dsimp [P]; ring
    conv_lhs => rw [hW_eq]
    simp only [map_add, map_pow]
    congr 1
    change Polynomial.eval₂ (embedHoloGerm n).toRingHom (lastVarGerm n) Polynomial.X ^ s = _
    simp
  obtain ⟨Rg, Ag, hRg_pos, _, _, hRg_diff, hRg_bd, _, hRg_sum⟩ :=
    holoGerm_polydisc_series_repr g
  let ρ'_max : Fin n → ℝ := fun k => Rg k.castSucc / 2
  let r_n_max : ℝ := Rg (Fin.last n) / 2
  have hρ'_max : ∀ k, 0 < ρ'_max k := fun k => half_pos (hRg_pos k.castSucc)
  have hr_n_max : 0 < r_n_max := half_pos (hRg_pos (Fin.last n))
  obtain ⟨ρ', r_n, hρ'_bd, hr_n_bd, _, hP_sum, _⟩ :=
    exists_polydisc_contraction_of_distinguished hW hs hρ'_max hr_n_max
  have hρ' : ∀ k, 0 < ρ' k := fun k => (hρ'_bd k).1
  have hr_n : 0 < r_n := hr_n_bd.1
  let ρ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) ρ' r_n
  have hρ : ∀ k : Fin (n + 1), 0 < ρ k := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [ρ] using hr_n
    · simpa [ρ] using hρ' i
  have hρ_lt_Rg : ∀ k : Fin (n + 1), ρ k < Rg k := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [ρ, r_n_max] using hr_n_bd.2.trans_lt (half_lt_self (hRg_pos (Fin.last n)))
    · simpa [ρ, ρ'_max] using ((hρ'_bd i).2).trans_lt (half_lt_self (hRg_pos i.castSucc))
  have hg_sum : SeriesSummableAt ρ (germTaylorCoeff g) :=
    seriesSummableAt_taylorCoeff_of_openPolydisc hRg_pos (fun k => (hρ k).le) hρ_lt_Rg hRg_diff hRg_bd
  obtain ⟨g_L1, hg_L1⟩ := exists_polydiscL1_of_seriesSummableAt hρ hg_sum
  obtain ⟨P_L1, hP_L1⟩ := exists_polydiscL1_of_seriesSummableAt hρ hP_sum
  have hP_L1_norm : ‖P_L1‖ ≤ (1 / 2 : ℝ) * r_n ^ s := by
    rw [norm_polydiscL1_eq hρ P_L1]
    have hc : polydiscL1Coeff ρ P_L1 = taylorCoeff (polyToHoloGerm n P).repFn := funext hP_L1
    rwa [hc]
  let T : PolydiscL1 ρ → PolydiscL1 ρ := fun h => g_L1 - mulL1 hρ (quotShift s h) P_L1
  have hT_contract : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun h₁ h₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T h₁ - T h₂ = mulL1 hρ (quotShift s (h₂ - h₁)) P_L1 := by
      dsimp only [T]
      rw [sub_sub_sub_cancel_left, ← mulL1_sub_left hρ, ← quotShift_sub]
    rw [hdiff]
    have hmul := norm_mulL1_le hρ (quotShift s (h₂ - h₁)) P_L1
    have hqs := norm_quotShift_le hr_n s (h₂ - h₁)
    have hK : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    calc ‖mulL1 hρ (quotShift s (h₂ - h₁)) P_L1‖
        ≤ ‖quotShift s (h₂ - h₁)‖ * ‖P_L1‖ := hmul
      _ ≤ (r_n⁻¹ ^ s * ‖h₂ - h₁‖) * ((1 / 2 : ℝ) * r_n ^ s) :=
          mul_le_mul hqs hP_L1_norm (norm_nonneg _)
            (mul_nonneg (pow_nonneg (inv_nonneg.mpr hr_n.le) _) (norm_nonneg _))
      _ = ((1 / 2 : NNReal) : ℝ) * ‖h₁ - h₂‖ := by
          have hne : r_n ^ s ≠ 0 := pow_ne_zero s hr_n.ne'
          rw [hK, norm_sub_rev h₂ h₁, inv_pow]
          field_simp [hne]
  let h := ContractingWith.fixedPoint T hT_contract
  have hh_fix : g_L1 = h + mulL1 hρ (quotShift s h) P_L1 := by
    have hfx : T h = h := hT_contract.fixedPoint_isFixedPt
    dsimp only [T] at hfx
    exact eq_add_of_sub_eq hfx
  let q_L1 := quotShift s h
  let r_L1 := remTrunc s h
  let q : HoloGerm (n + 1) :=
    HoloGerm.ofHoloOn (seriesEval (polydiscL1Coeff ρ q_L1))
      (isOpen_openPolydisc (0 : Cn (n + 1)) ρ) (self_mem_openPolydisc 0 hρ)
      (differentiableOn_seriesEval_of_seriesSummableAt hρ (seriesSummableAt_polydiscL1Coeff hρ q_L1))
  let r : Polynomial (HoloGerm n) := remPoly hρ' hr_n s h
  refine ⟨q, r, remPoly_degree_lt hρ' hr_n s h, ?_⟩
  obtain ⟨RP, _, hRP_pos, _, _, _, _, _, hRP_sum⟩ :=
    holoGerm_polydisc_series_repr (polyToHoloGerm n P)
  have hq_ev : q.repFn =ᶠ[𝓝 (0 : Cn (n + 1))] seriesEval (polydiscL1Coeff ρ q_L1) :=
    HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
  have hr_ev : (polyToHoloGerm n r).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      seriesEval (polydiscL1Coeff ρ r_L1) :=
    polyToHoloGerm_remPoly_repFn_eventuallyEq hρ' hr_n s h
  have hW_ev : (polyToHoloGerm n W).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      fun z : Cn (n + 1) => (lastCoord n z) ^ s + (polyToHoloGerm n P).repFn z := by
    rw [hP_W]
    have h1 := repFn_add_eventuallyEq (lastVarGerm n ^ s) (polyToHoloGerm n P)
    have h2 := lastVarGerm_pow_repFn_eventuallyEq n s
    refine h1.trans (h2.mono fun z hz => ?_)
    dsimp only at hz ⊢; rw [hz]
  have hP_ev : (polyToHoloGerm n P).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      seriesEval (polydiscL1Coeff ρ P_L1) := by
    let R_min : Fin (n + 1) → ℝ := fun k => min (ρ k) (RP k)
    have hR_min_pos : ∀ k, 0 < R_min k := fun k => lt_min (hρ k) (hRP_pos k)
    refine Filter.eventually_of_mem
      ((isOpen_openPolydisc (0 : Cn (n + 1)) R_min).mem_nhds (self_mem_openPolydisc 0 hR_min_pos))
      fun z hz => ?_
    have hz_RP : z ∈ openPolydisc (0 : Cn (n + 1)) RP := fun k => (hz k).trans_le (min_le_right _ _)
    have hse := (hRP_sum z hz_RP).tsum_eq
    change (polyToHoloGerm n P).repFn z = _
    rw [← hse]
    refine tsum_congr fun α => ?_
    rw [hP_L1 α]
    rfl
  have hg_ev : g.repFn =ᶠ[𝓝 (0 : Cn (n + 1))] seriesEval (polydiscL1Coeff ρ g_L1) := by
    refine Filter.eventually_of_mem
      ((isOpen_openPolydisc (0 : Cn (n + 1)) ρ).mem_nhds (self_mem_openPolydisc 0 hρ))
      fun z hz => ?_
    have hz_Rg : z ∈ openPolydisc (0 : Cn (n + 1)) Rg := fun k => (hz k).trans (hρ_lt_Rg k)
    have hse := (hRg_sum z hz_Rg).tsum_eq
    rw [← hse]
    refine tsum_congr fun α => ?_
    rw [hg_L1 α]
  have hg_eval_eq : ∀ z ∈ openPolydisc (0 : Cn (n + 1)) ρ,
      seriesEval (polydiscL1Coeff ρ g_L1) z =
        seriesEval (polydiscL1Coeff ρ q_L1) z *
            ((lastCoord n z) ^ s + seriesEval (polydiscL1Coeff ρ P_L1) z) +
          seriesEval (polydiscL1Coeff ρ r_L1) z := by
    intro z hz
    have hz_le : ∀ k, ‖z k‖ ≤ ρ k := fun k => by simpa [openPolydisc] using (hz k).le
    have hs_h := summable_seriesEval_polydiscL1 hρ h hz_le
    have hs_mul := summable_seriesEval_polydiscL1 hρ (mulL1 hρ q_L1 P_L1) hz_le
    have hg_add : seriesEval (polydiscL1Coeff ρ g_L1) z =
        seriesEval (polydiscL1Coeff ρ h) z + seriesEval (polydiscL1Coeff ρ (mulL1 hρ q_L1 P_L1)) z := by
      unfold seriesEval
      rw [← hs_h.tsum_add hs_mul]
      refine tsum_congr fun α => ?_
      rw [hh_fix, polydiscL1Coeff_add, add_mul]
    have hmul_eval : seriesEval (polydiscL1Coeff ρ (mulL1 hρ q_L1 P_L1)) z =
        seriesEval (polydiscL1Coeff ρ q_L1) z * seriesEval (polydiscL1Coeff ρ P_L1) z := by
      have hc : polydiscL1Coeff ρ (mulL1 hρ q_L1 P_L1) =
          seriesMul (polydiscL1Coeff ρ q_L1) (polydiscL1Coeff ρ P_L1) :=
        funext (mulL1_coeff hρ q_L1 P_L1)
      rw [hc]
      exact seriesEval_mul_of_seriesSummableAt hρ
        (seriesSummableAt_polydiscL1Coeff hρ q_L1) (seriesSummableAt_polydiscL1Coeff hρ P_L1) hz
    have hsplit := seriesEval_polydiscL1_split hρ' hr_n s h hz
    rw [hg_add, hmul_eval, hsplit]
    dsimp only [q_L1, r_L1]
    ring
  have hrhs_ev : (q * polyToHoloGerm n W + polyToHoloGerm n r).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      fun z => q.repFn z * (polyToHoloGerm n W).repFn z + (polyToHoloGerm n r).repFn z := by
    have hadd := repFn_add_eventuallyEq (q * polyToHoloGerm n W) (polyToHoloGerm n r)
    have hmul := repFn_mul_eventuallyEq q (polyToHoloGerm n W)
    refine hadd.trans (hmul.mono fun z hz => ?_)
    dsimp only at hz ⊢; rw [hz]
  have hpoly_nhd : openPolydisc (0 : Cn (n + 1)) ρ ∈ 𝓝 (0 : Cn (n + 1)) :=
    (isOpen_openPolydisc (0 : Cn (n + 1)) ρ).mem_nhds (self_mem_openPolydisc 0 hρ)
  have hall : g.repFn =ᶠ[𝓝 (0 : Cn (n + 1))] (q * polyToHoloGerm n W + polyToHoloGerm n r).repFn := by
    filter_upwards [hpoly_nhd, hg_ev, hq_ev, hr_ev, hW_ev, hP_ev, hrhs_ev] with
      z hz hzg hzq hzr hzW hzP hzrhs
    rw [hzrhs, hzW, hzP, hzg, hzq, hzr, hg_eval_eq z hz]
  ext1
  rw [← g.coe_repFn, ← (q * polyToHoloGerm n W + polyToHoloGerm n r).coe_repFn, Filter.Germ.coe_eq]
  exact hall

private theorem weierstrass_division_distinguished_unique_zero {n : ℕ}
    {W : Polynomial (HoloGerm n)} (hW : IsDistinguishedPoly W)
    (hs : 1 ≤ W.natDegree) {qd : HoloGerm (n + 1)} {rd : Polynomial (HoloGerm n)}
    (hrd_deg : rd.degree < (W.natDegree : WithBot ℕ))
    (hdiff_zero : qd * polyToHoloGerm n W + polyToHoloGerm n rd = 0) :
    qd = 0 ∧ rd = 0 := by
  set s : ℕ := W.natDegree
  let P : Polynomial (HoloGerm n) := W - Polynomial.X ^ s
  have hP_W : polyToHoloGerm n W = lastVarGerm n ^ s + polyToHoloGerm n P := by
    have hW_eq : W = Polynomial.X ^ s + P := by dsimp [P]; ring
    conv_lhs => rw [hW_eq]
    simp only [map_add, map_pow]
    congr 1
    change Polynomial.eval₂ (embedHoloGerm n).toRingHom (lastVarGerm n) Polynomial.X ^ s = _
    simp
  obtain ⟨Rqd, _, hRqd_pos, _, _, hRqd_diff, hRqd_bd, _, hRqd_sum⟩ :=
    holoGerm_polydisc_series_repr qd
  have hcoeff_repr : ∀ j : Fin s, ∃ (R_j : Fin n → ℝ) (A_j : ℝ),
      (∀ k : Fin n, 0 < R_j k) ∧ 0 ≤ A_j ∧
      openPolydisc (0 : Cn n) R_j ⊆ (rd.coeff j.1).repDom ∧
      DifferentiableOn ℂ (rd.coeff j.1).repFn (openPolydisc (0 : Cn n) R_j) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) R_j, ‖(rd.coeff j.1).repFn z‖ ≤ A_j) ∧
      (∀ α : Fin n → ℕ, ‖germTaylorCoeff (rd.coeff j.1) α‖ ≤ A_j / ∏ k : Fin n, (R_j k) ^ (α k)) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) R_j,
        HasSum (fun α : Fin n → ℕ => germTaylorCoeff (rd.coeff j.1) α * monomCn α z)
          ((rd.coeff j.1).repFn z)) := fun j =>
    holoGerm_polydisc_series_repr (rd.coeff j.1)
  let R_rj : Fin s → Fin n → ℝ := fun j => Classical.choose (hcoeff_repr j)
  let A_rj : Fin s → ℝ := fun j => Classical.choose (Classical.choose_spec (hcoeff_repr j))
  have hspec_r : ∀ j : Fin s,
      (∀ k : Fin n, 0 < R_rj j k) ∧ 0 ≤ A_rj j ∧
      openPolydisc (0 : Cn n) (R_rj j) ⊆ (rd.coeff j.1).repDom ∧
      DifferentiableOn ℂ (rd.coeff j.1).repFn (openPolydisc (0 : Cn n) (R_rj j)) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) (R_rj j), ‖(rd.coeff j.1).repFn z‖ ≤ A_rj j) ∧
      (∀ α : Fin n → ℕ, ‖germTaylorCoeff (rd.coeff j.1) α‖ ≤ A_rj j / ∏ k : Fin n, (R_rj j k) ^ (α k)) ∧
      (∀ z ∈ openPolydisc (0 : Cn n) (R_rj j),
        HasSum (fun α : Fin n → ℕ => germTaylorCoeff (rd.coeff j.1) α * monomCn α z)
          ((rd.coeff j.1).repFn z)) := fun j =>
    Classical.choose_spec (Classical.choose_spec (hcoeff_repr j))
  have hs_ne : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let ρ₁'_max : Fin n → ℝ := fun k =>
    min (Rqd k.castSucc / 2)
      (((Finset.univ : Finset (Fin s)).inf' Finset.univ_nonempty fun j => R_rj j k) / 2)
  let r₁_n_max : ℝ := Rqd (Fin.last n) / 2
  have hρ₁'_max : ∀ k, 0 < ρ₁'_max k := fun k => by
    refine lt_min (half_pos (hRqd_pos k.castSucc)) (half_pos ?_)
    rw [Finset.lt_inf'_iff Finset.univ_nonempty]
    intro j _
    exact (hspec_r j).1 k
  have hr₁_n_max : 0 < r₁_n_max := half_pos (hRqd_pos (Fin.last n))
  obtain ⟨ρ₁', r₁_n, hρ₁'_bd, hr₁_n_bd, _, hP_sum₁, _⟩ :=
    exists_polydisc_contraction_of_distinguished hW hs hρ₁'_max hr₁_n_max
  have hρ₁' : ∀ k, 0 < ρ₁' k := fun k => (hρ₁'_bd k).1
  have hr₁_n : 0 < r₁_n := hr₁_n_bd.1
  let ρ₁ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) ρ₁' r₁_n
  have hρ₁ : ∀ k : Fin (n + 1), 0 < ρ₁ k := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [ρ₁] using hr₁_n
    · simpa [ρ₁] using hρ₁' i
  have hρ₁_lt_Rqd : ∀ k : Fin (n + 1), ρ₁ k < Rqd k := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [ρ₁, r₁_n_max] using hr₁_n_bd.2.trans_lt (half_lt_self (hRqd_pos (Fin.last n)))
    · simpa [ρ₁, ρ₁'_max] using
        ((hρ₁'_bd i).2.trans (min_le_left _ _)).trans_lt (half_lt_self (hRqd_pos i.castSucc))
  have hqd_sum : SeriesSummableAt ρ₁ (germTaylorCoeff qd) :=
    seriesSummableAt_taylorCoeff_of_openPolydisc hRqd_pos (fun k => (hρ₁ k).le) hρ₁_lt_Rqd
      hRqd_diff hRqd_bd
  obtain ⟨qd_L1, hqd_L1⟩ := exists_polydiscL1_of_seriesSummableAt hρ₁ hqd_sum
  have hr_j_lt : ∀ j : Fin s, ∀ k, ρ₁' k < R_rj j k := fun j k => by
    have hle1 : ρ₁' k ≤ ρ₁'_max k := (hρ₁'_bd k).2
    have hle2 : ρ₁'_max k ≤
        ((Finset.univ : Finset (Fin s)).inf' Finset.univ_nonempty fun i => R_rj i k) / 2 :=
      min_le_right _ _
    have hinf_pos : 0 < (Finset.univ : Finset (Fin s)).inf' Finset.univ_nonempty fun i => R_rj i k := by
      rw [Finset.lt_inf'_iff Finset.univ_nonempty]
      intro i _; exact (hspec_r i).1 k
    have hlt : ((Finset.univ : Finset (Fin s)).inf' Finset.univ_nonempty fun i => R_rj i k) / 2 <
        (Finset.univ : Finset (Fin s)).inf' Finset.univ_nonempty fun i => R_rj i k :=
      half_lt_self hinf_pos
    exact (hle1.trans hle2).trans_lt (hlt.trans_le (Finset.inf'_le (fun i => R_rj i k) (Finset.mem_univ j)))
  have hr_j_sum_left : ∀ j : Fin s, SeriesSummableAt ρ₁' (germTaylorCoeff (rd.coeff j.1)) := fun j =>
    seriesSummableAt_taylorCoeff_of_openPolydisc (hspec_r j).1 (fun k => (hρ₁' k).le) (hr_j_lt j)
      (hspec_r j).2.2.2.1 (hspec_r j).2.2.2.2.1
  let rd_j : Fin s → (Fin (n + 1) → ℕ) → ℂ := fun j =>
    liftCoeff j.1 (germTaylorCoeff (rd.coeff j.1))
  let rd_seq : (Fin (n + 1) → ℕ) → ℂ := fun α => ∑ j : Fin s, rd_j j α
  have hrd_j_sum : ∀ j : Fin s, SeriesSummableAt ρ₁ (rd_j j) := fun j =>
    seriesSummableAt_liftCoeff hr₁_n.le j.1 (hr_j_sum_left j)
  have hrd_sum : SeriesSummableAt ρ₁ rd_seq :=
    seriesSummableAt_finset_sum Finset.univ (fun k => (hρ₁ k).le) rd_j fun j _ => hrd_j_sum j
  obtain ⟨rd_L1, hrd_L1⟩ := exists_polydiscL1_of_seriesSummableAt hρ₁ hrd_sum
  obtain ⟨P_L1₁, hP_L1₁⟩ := exists_polydiscL1_of_seriesSummableAt hρ₁ hP_sum₁
  have hP_L1₁_norm : ‖P_L1₁‖ ≤ (1 / 2 : ℝ) * r₁_n ^ s := by
    rw [norm_polydiscL1_eq hρ₁ P_L1₁]
    have hc : polydiscL1Coeff ρ₁ P_L1₁ = taylorCoeff (polyToHoloGerm n P).repFn := funext hP_L1₁
    rwa [hc]
  have hrd_L1_zero : ∀ α, s ≤ α (Fin.last n) → rd_L1 α = 0 := by
    intro α hge
    have hne0 : (∏ k : Fin (n + 1), (ρ₁ k : ℂ) ^ (α k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hρ₁ k).ne')
    have hc0 : polydiscL1Coeff ρ₁ rd_L1 α = 0 := by
      rw [hrd_L1 α]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : α (Fin.last n) ≠ j.1 := by have := j.2; omega
      simp [rd_j, liftCoeff, hne]
    unfold polydiscL1Coeff at hc0
    exact (div_eq_zero_iff.mp hc0).resolve_right hne0
  let h₁ : PolydiscL1 ρ₁ := shiftUp s qd_L1 + rd_L1
  have hqs₁ : quotShift s h₁ = qd_L1 := quotShift_shiftUp_add hr₁_n.ne' s qd_L1 rd_L1 hrd_L1_zero
  have hrem₁ : remTrunc s h₁ = rd_L1 := remTrunc_shiftUp_add s qd_L1 rd_L1 hrd_L1_zero
  have hqd_pow_coeff : ∀ α,
      germTaylorCoeff (qd * lastVarGerm n ^ s) α = polydiscL1Coeff ρ₁ (shiftUp s qd_L1) α := by
    have hev_prod : (qd * lastVarGerm n ^ s).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
        seriesEval (polydiscL1Coeff ρ₁ (shiftUp s qd_L1)) := by
      have hmul_ev := repFn_mul_eventuallyEq qd (lastVarGerm n ^ s)
      have hpow_ev := lastVarGerm_pow_repFn_eventuallyEq n s
      have hqd_ev : qd.repFn =ᶠ[𝓝 (0 : Cn (n + 1))] seriesEval (polydiscL1Coeff ρ₁ qd_L1) := by
        refine Filter.eventually_of_mem
          ((isOpen_openPolydisc (0 : Cn (n + 1)) ρ₁).mem_nhds (self_mem_openPolydisc 0 hρ₁))
          fun z hz => ?_
        have hz_R : z ∈ openPolydisc (0 : Cn (n + 1)) Rqd := fun k => (hz k).trans (hρ₁_lt_Rqd k)
        rw [← (hRqd_sum z hz_R).tsum_eq]
        refine tsum_congr fun α => ?_
        rw [hqd_L1 α]
      have hsplit_ev : (fun z : Cn (n + 1) =>
            seriesEval (polydiscL1Coeff ρ₁ qd_L1) z * (lastCoord n z) ^ s) =ᶠ[𝓝 (0 : Cn (n + 1))]
          seriesEval (polydiscL1Coeff ρ₁ (shiftUp s qd_L1)) := by
        refine Filter.eventually_of_mem
          ((isOpen_openPolydisc (0 : Cn (n + 1)) ρ₁).mem_nhds (self_mem_openPolydisc 0 hρ₁))
          fun z hz => ?_
        have hse_shift := seriesEval_polydiscL1_split hρ₁' hr₁_n s (shiftUp s qd_L1) hz
        have hqs_sh : quotShift s (shiftUp s qd_L1) = qd_L1 := by
          simpa using quotShift_shiftUp_add hr₁_n.ne' s qd_L1 0 (fun _ _ => rfl)
        have hrem_sh : remTrunc s (shiftUp s qd_L1) = 0 := by
          simpa using remTrunc_shiftUp_add s qd_L1 0 (fun _ _ => rfl)
        have hrem0 : seriesEval (polydiscL1Coeff ρ₁ (0 : PolydiscL1 ρ₁)) z = 0 := by
          unfold seriesEval polydiscL1Coeff
          simp
        rw [hqs_sh, hrem_sh, hrem0, add_zero] at hse_shift
        rw [hse_shift, mul_comm]
      have h1 : (qd * lastVarGerm n ^ s).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
          fun z => seriesEval (polydiscL1Coeff ρ₁ qd_L1) z * (lastCoord n z) ^ s := by
        filter_upwards [hmul_ev, hpow_ev, hqd_ev] with z hzm hzp hzq
        rw [hzm, hzp, hzq]
      exact h1.trans hsplit_ev
    intro α
    change taylorCoeff (qd * lastVarGerm n ^ s).repFn α = _
    rw [taylorCoeff_congr_eventuallyEq hev_prod α,
      taylorCoeff_seriesEval_of_seriesSummableAt hρ₁ (seriesSummableAt_polydiscL1Coeff hρ₁ _) α]
  have hrd_coeff : ∀ α,
      germTaylorCoeff (polyToHoloGerm n rd) α = polydiscL1Coeff ρ₁ rd_L1 α := by
    have hrd_sum_poly : rd = ∑ j ∈ Finset.range s, Polynomial.C (rd.coeff j) * Polynomial.X ^ j :=
      poly_eq_sum_range_of_degree_lt hrd_deg
    have hev_rd : (polyToHoloGerm n rd).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
        seriesEval (polydiscL1Coeff ρ₁ rd_L1) := by
      have h1 : (polyToHoloGerm n rd).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
          fun z : Cn (n + 1) =>
            ∑ j ∈ Finset.range s, (rd.coeff j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j := by
        conv_lhs => rw [hrd_sum_poly]
        exact polyToHoloGerm_sum_range_repFn_eventuallyEq fun j => rd.coeff j
      have h2 : (fun z : Cn (n + 1) =>
            ∑ j ∈ Finset.range s, (rd.coeff j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) =ᶠ[𝓝 (0 : Cn (n + 1))]
          seriesEval (polydiscL1Coeff ρ₁ rd_L1) := by
        refine Filter.eventually_of_mem
          ((isOpen_openPolydisc (0 : Cn (n + 1)) ρ₁).mem_nhds (self_mem_openPolydisc 0 hρ₁))
          fun z hz => ?_
        have hzw := openPolydisc_snoc_mem hz
        have hrd_eval : ∀ j : Fin s,
            seriesEval (germTaylorCoeff (rd.coeff j.1)) (splitLeft n 1 z) =
              (rd.coeff j.1).repFn (splitLeft n 1 z) := by
          intro j
          have hz_j : splitLeft n 1 z ∈ openPolydisc (0 : Cn n) (R_rj j) := fun k =>
            (hzw.1 k).trans (hr_j_lt j k)
          exact ((hspec_r j).2.2.2.2.2.2 (splitLeft n 1 z) hz_j).tsum_eq
        have hc_eq : polydiscL1Coeff ρ₁ rd_L1 = rd_seq := funext hrd_L1
        dsimp only
        rw [hc_eq, ← Fin.sum_univ_eq_sum_range fun j =>
            (rd.coeff j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j]
        rw [seriesEval_finset_sum Finset.univ (fun k => (hρ₁ k).le) rd_j
          (fun j _ => hrd_j_sum j) (fun k => by simpa [openPolydisc] using (hz k).le)]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [rd_j]
        rw [seriesEval_liftCoeff, hrd_eval j]
      exact h1.trans h2
    intro α
    change taylorCoeff (polyToHoloGerm n rd).repFn α = _
    rw [taylorCoeff_congr_eventuallyEq hev_rd α,
      taylorCoeff_seriesEval_of_seriesSummableAt hρ₁ (seriesSummableAt_polydiscL1Coeff hρ₁ _) α]
  have hh₁_eq_neg : h₁ = - mulL1 hρ₁ (quotShift s h₁) P_L1₁ := by
    rw [hqs₁]
    refine eq_neg_of_add_eq_zero_left (polydiscL1_ext hρ₁ fun α => ?_)
    have h0_rep : (0 : HoloGerm (n + 1)).repFn =ᶠ[𝓝 (0 : Cn (n + 1))] 0 := by
      rw [← Filter.Germ.coe_eq, (0 : HoloGerm (n + 1)).coe_repFn]; rfl
    have h0 : germTaylorCoeff (qd * polyToHoloGerm n W + polyToHoloGerm n rd) α = 0 := by
      rw [hdiff_zero]
      change taylorCoeff (0 : HoloGerm (n + 1)).repFn α = 0
      rw [taylorCoeff_congr_eventuallyEq h0_rep α]
      have hle := norm_taylorCoeff_le_of_openPolydisc (n := n + 1) (ρ := fun _ => 1) (A := 0)
        (f := (0 : Cn (n + 1) → ℂ)) (fun _ => zero_lt_one) (differentiableOn_const 0)
        (fun _ _ => by simp) α
      simpa only [zero_div, norm_le_zero_iff] using hle
    have hexp : qd * polyToHoloGerm n W + polyToHoloGerm n rd =
        qd * lastVarGerm n ^ s + polyToHoloGerm n rd + qd * polyToHoloGerm n P := by
      rw [hP_W]; ring
    rw [hexp, germTaylorCoeff_add, germTaylorCoeff_add, hqd_pow_coeff, hrd_coeff,
      germTaylorCoeff_mul] at h0
    have hP_c : germTaylorCoeff (polyToHoloGerm n P) = polydiscL1Coeff ρ₁ P_L1₁ :=
      funext fun β => (hP_L1₁ β).symm
    have hqd_c : germTaylorCoeff qd = polydiscL1Coeff ρ₁ qd_L1 :=
      funext fun β => (hqd_L1 β).symm
    have h00 : polydiscL1Coeff ρ₁ 0 α = 0 := by simp [polydiscL1Coeff]
    rw [polydiscL1Coeff_add, polydiscL1Coeff_add, mulL1_coeff, ← hqd_c, ← hP_c, h00]
    simpa [h₁, polydiscL1Coeff_add] using h0
  have hh₁_norm : ‖h₁‖ ≤ (1 / 2 : ℝ) * ‖h₁‖ := by
    conv_lhs => rw [hh₁_eq_neg, norm_neg]
    have hmul := norm_mulL1_le hρ₁ (quotShift s h₁) P_L1₁
    have hqs := norm_quotShift_le hr₁_n s h₁
    calc ‖mulL1 hρ₁ (quotShift s h₁) P_L1₁‖
        ≤ ‖quotShift s h₁‖ * ‖P_L1₁‖ := hmul
      _ ≤ (r₁_n⁻¹ ^ s * ‖h₁‖) * ((1 / 2 : ℝ) * r₁_n ^ s) :=
          mul_le_mul hqs hP_L1₁_norm (norm_nonneg _)
            (mul_nonneg (pow_nonneg (inv_nonneg.mpr hr₁_n.le) _) (norm_nonneg _))
      _ = (1 / 2 : ℝ) * ‖h₁‖ := by
          have hne : r₁_n ^ s ≠ 0 := pow_ne_zero s hr₁_n.ne'
          rw [inv_pow]
          field_simp [hne]
  have hh₁_zero : h₁ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg h₁])
  have hqd_zero : qd = 0 := by
    refine eq_zero_of_germTaylorCoeff_eq_zero fun α => ?_
    have hq0 : quotShift s (0 : PolydiscL1 ρ₁) = 0 := by
      ext β; rw [quotShift_apply]; simp
    rw [← hqd_L1 α, ← hqs₁, hh₁_zero, hq0]
    simp [polydiscL1Coeff]
  have hrd_zero : rd = 0 := by
    refine Polynomial.ext fun m => ?_
    by_cases hm : m < s
    · refine eq_zero_of_germTaylorCoeff_eq_zero fun β => ?_
      have hrem_zero : rd_L1 = 0 := by
        rw [← hrem₁, hh₁_zero]
        ext α; rw [remTrunc_apply]; simp
      have hcoeff0 : polydiscL1Coeff ρ₁ rd_L1 (snocIdx m β) = 0 := by
        rw [hrem_zero]; simp [polydiscL1Coeff]
      rw [hrd_L1] at hcoeff0
      have hsum_m : ∑ j : Fin s, rd_j j (snocIdx m β) =
          germTaylorCoeff (rd.coeff m) β := by
        rw [Finset.sum_eq_single ⟨m, hm⟩
          (fun j _ hj => by
            have hne : m ≠ j.1 := fun heq => hj (Fin.ext heq.symm)
            simp [rd_j, liftCoeff, snocIdx, Fin.snoc_last, hne])
          (fun hnot => absurd (Finset.mem_univ _) hnot)]
        exact liftCoeff_snoc m _ β
      dsimp only [rd_seq] at hcoeff0
      rw [hsum_m] at hcoeff0
      exact hcoeff0
    · exact (Polynomial.degree_lt_iff_coeff_zero rd s).mp hrd_deg m (not_lt.mp hm)
  exact ⟨hqd_zero, hrd_zero⟩

theorem weierstrass_division_distinguished {n : ℕ} {W : Polynomial (HoloGerm n)}
    (hW : IsDistinguishedPoly W) (g : HoloGerm (n + 1)) :
    ∃! p : HoloGerm (n + 1) × Polynomial (HoloGerm n),
      p.2.degree < (W.natDegree : WithBot ℕ) ∧
      g = p.1 * polyToHoloGerm n W + polyToHoloGerm n p.2 := by
  by_cases hs0 : W.natDegree = 0
  · have hW1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hW.monic hs0
    refine ⟨(g, 0), ⟨by simp [hs0], by simp [hW1]⟩, ?_⟩
    rintro ⟨q, r⟩ ⟨hr_deg, hqr_eq⟩
    dsimp only at hr_deg hqr_eq
    have hr0 : r = 0 := by
      rw [hs0] at hr_deg
      refine Polynomial.ext fun m => ?_
      simpa using (Polynomial.degree_lt_iff_coeff_zero r 0).mp hr_deg m (Nat.zero_le m)
    subst hr0
    simp only [hW1, map_one, mul_one, map_zero, add_zero] at hqr_eq
    exact Prod.ext hqr_eq.symm rfl
  · have hs : 1 ≤ W.natDegree := Nat.one_le_iff_ne_zero.mpr hs0
    obtain ⟨q, r, hr_deg, hg_eq⟩ := weierstrass_division_distinguished_exists hW hs g
    refine ⟨(q, r), ⟨hr_deg, hg_eq⟩, ?_⟩
    rintro ⟨q', r'⟩ ⟨hr'_deg, hq'r'_eq⟩
    dsimp only at hr'_deg hq'r'_eq
    have hrd_deg : (r' - r).degree < (W.natDegree : WithBot ℕ) :=
      (Polynomial.degree_sub_le r' r).trans_lt (max_lt hr'_deg hr_deg)
    have hdiff_zero : (q' - q) * polyToHoloGerm n W + polyToHoloGerm n (r' - r) = 0 := by
      rw [sub_mul, map_sub]
      have h1 : q' * polyToHoloGerm n W + polyToHoloGerm n r' =
          q * polyToHoloGerm n W + polyToHoloGerm n r := hq'r'_eq.symm.trans hg_eq
      linear_combination h1
    obtain ⟨hqd_zero, hrd_zero⟩ :=
      weierstrass_division_distinguished_unique_zero hW hs hrd_deg hdiff_zero
    exact Prod.ext (sub_eq_zero.mp hqd_zero) (sub_eq_zero.mp hrd_zero)

/-! ### 3. General Weierstrass Division and quotient span -/

/-- Convergent Weierstrass Division Theorem in `HoloGerm (n + 1)`: for `f` regular of order `s`
in `z_n` and arbitrary `g ∈ O_{n+1}`, there exist unique `q ∈ O_{n+1}` and `r ∈ O_n[z_n]` of
degree `< s` with `g = q * f + r`. -/
theorem weierstrass_division {n s : ℕ} {f g : HoloGerm (n + 1)} (hf : IsRegularInLast f s) :
    ∃! p : HoloGerm (n + 1) × Polynomial (HoloGerm n),
      p.2.degree < (s : WithBot ℕ) ∧ g = p.1 * f + polyToHoloGerm n p.2 := by
  obtain ⟨⟨u, W⟩, ⟨hu, hW, hf_eq⟩, _⟩ := weierstrass_preparation_of_regular hf
  have hdeg : W.natDegree = s := weierstrass_preparation_natDegree_eq hf hu hW hf_eq
  obtain ⟨⟨q₀, r⟩, ⟨hr_deg, hdiv⟩, huniq⟩ := weierstrass_division_distinguished hW g
  obtain ⟨u_unit, rfl⟩ := hu
  let q : HoloGerm (n + 1) := q₀ * ↑u_unit⁻¹
  have hr_deg_s : r.degree < (s : WithBot ℕ) := hdeg ▸ hr_deg
  have hdiv_f : g = q * f + polyToHoloGerm n r := by
    rw [hdiv, hf_eq]
    dsimp only [q]
    rw [mul_assoc, ← mul_assoc (↑u_unit⁻¹ : HoloGerm (n + 1)) (↑u_unit : HoloGerm (n + 1))]
    simp
  refine ⟨(q, r), ⟨hr_deg_s, hdiv_f⟩, ?_⟩
  rintro ⟨q', r'⟩ ⟨hr'_deg, hdiv'⟩
  dsimp only at hr'_deg hdiv'
  have hdiv'_W : g = (q' * ↑u_unit) * polyToHoloGerm n W + polyToHoloGerm n r' := by
    rw [hdiv', hf_eq, mul_assoc]
  have hp := huniq (q' * ↑u_unit, r') ⟨hdeg ▸ hr'_deg, hdiv'_W⟩
  have hq' : q' * ↑u_unit = q₀ := congrArg Prod.fst hp
  have hr' : r' = r := congrArg Prod.snd hp
  have hq'_eq : q' = q := by
    dsimp only [q]
    calc q' = q' * (↑u_unit * ↑u_unit⁻¹) := by simp
      _ = (q' * ↑u_unit) * ↑u_unit⁻¹ := (mul_assoc _ _ _).symm
      _ = q₀ * ↑u_unit⁻¹ := by rw [hq']
  exact Prod.ext hq'_eq hr'

theorem weierstrass_quotient_span_range {n s : ℕ} {f : HoloGerm (n + 1)}
    (hf : IsRegularInLast f s) (g : HoloGerm (n + 1)) :
    ∃ c : Fin s → HoloGerm n,
      Ideal.Quotient.mk (Ideal.span {f}) g =
        ∑ j : Fin s, Ideal.Quotient.mk (Ideal.span {f})
          (embedHoloGerm n (c j) * lastVarGerm n ^ (j : ℕ)) := by
  obtain ⟨⟨q, r⟩, ⟨hr_deg, hdiv⟩, _⟩ := weierstrass_division (g := g) hf
  dsimp only at hr_deg hdiv
  let c : Fin s → HoloGerm n := fun j => r.coeff j.1
  refine ⟨c, ?_⟩
  have hr_sum : r = ∑ j ∈ Finset.range s, Polynomial.C (r.coeff j) * Polynomial.X ^ j :=
    poly_eq_sum_range_of_degree_lt hr_deg
  have hpoly_r : polyToHoloGerm n r =
      ∑ j : Fin s, embedHoloGerm n (c j) * lastVarGerm n ^ (j : ℕ) := by
    conv_lhs => rw [hr_sum]
    change Polynomial.eval₂ (embedHoloGerm n).toRingHom (lastVarGerm n)
        (∑ j ∈ Finset.range s, Polynomial.C (r.coeff j) * Polynomial.X ^ j) = _
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rw [Fin.sum_univ_eq_sum_range fun j => embedHoloGerm n (r.coeff j) * lastVarGerm n ^ j]
    rfl
  let π := Ideal.Quotient.mk (Ideal.span {f})
  have hqf_mem : q * f ∈ Ideal.span {f} :=
    Ideal.mul_mem_left (Ideal.span {f}) q (Ideal.subset_span rfl)
  have hqf_zero : π (q * f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hqf_mem
  calc π g = π (q * f + polyToHoloGerm n r) := by rw [hdiv]
    _ = π (q * f) + π (polyToHoloGerm n r) := map_add π _ _
    _ = π (polyToHoloGerm n r) := by rw [hqf_zero, zero_add]
    _ = ∑ j : Fin s, π (embedHoloGerm n (c j) * lastVarGerm n ^ (j : ℕ)) := by
        rw [hpoly_r, map_sum]

end Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassDiv
