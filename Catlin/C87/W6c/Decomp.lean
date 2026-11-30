import Catlin.C87.W6c.Thm34Setting
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Algebra.MatrixSqrt
import Catlin.Standard.Holomorphic.CauchyEstimates
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Polynomials.PolyDomain
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Matrix Topology
open Catlin Catlin.Standard.Calculus Catlin.Standard.Algebra

namespace Catlin.C87.W6

/-! ### Private helpers for Lemma 24.9 (`c87:aux:W6-decomp`) -/

private def CoeffContOn {n : ℕ} (P : Cn n → Poly (Fin n)) (K : Set (Cn n)) : Prop :=
  ∀ d : (Fin n ⊕ Fin n) →₀ ℕ, ContinuousOn (fun w => (P w).coeff d) K

private theorem coeffContOn_const {n : ℕ} (Q : Poly (Fin n)) (K : Set (Cn n)) :
    CoeffContOn (fun _ => Q) K :=
  fun _ => continuousOn_const

private theorem coeffContOn_C {n : ℕ} {c : Cn n → ℂ} {K : Set (Cn n)}
    (hc : ContinuousOn c K) :
    CoeffContOn (fun w => (MvPolynomial.C (c w) : Poly (Fin n))) K := by
  classical
  intro d
  by_cases hd : (0 : (Fin n ⊕ Fin n) →₀ ℕ) = d
  · subst hd
    simpa [MvPolynomial.coeff_C] using hc
  · simpa [MvPolynomial.coeff_C, hd] using continuousOn_const

private theorem CoeffContOn.add {n : ℕ} {P Q : Cn n → Poly (Fin n)} {K : Set (Cn n)}
    (hP : CoeffContOn P K) (hQ : CoeffContOn Q K) :
    CoeffContOn (fun w => P w + Q w) K := by
  intro d
  have h : (fun w => (P w + Q w).coeff d) = fun w => (P w).coeff d + (Q w).coeff d :=
    funext fun w => Finsupp.add_apply _ _ _
  rw [h]
  exact (hP d).add (hQ d)

private theorem CoeffContOn.sub {n : ℕ} {P Q : Cn n → Poly (Fin n)} {K : Set (Cn n)}
    (hP : CoeffContOn P K) (hQ : CoeffContOn Q K) :
    CoeffContOn (fun w => P w - Q w) K := by
  intro d
  have h : (fun w => (P w - Q w).coeff d) = fun w => (P w).coeff d - (Q w).coeff d :=
    funext fun w => Finsupp.sub_apply _ _ _
  rw [h]
  exact (hP d).sub (hQ d)

private theorem CoeffContOn.mul {n : ℕ} {P Q : Cn n → Poly (Fin n)} {K : Set (Cn n)}
    (hP : CoeffContOn P K) (hQ : CoeffContOn Q K) :
    CoeffContOn (fun w => P w * Q w) K := by
  classical
  intro d
  simp only [MvPolynomial.coeff_mul]
  exact continuousOn_finsetSum _ fun x _ => (hP x.1).mul (hQ x.2)

private theorem CoeffContOn.pow {n : ℕ} {P : Cn n → Poly (Fin n)} {K : Set (Cn n)}
    (hP : CoeffContOn P K) :
    ∀ m : ℕ, CoeffContOn (fun w => P w ^ m) K
  | 0 => by simpa only [pow_zero] using coeffContOn_const 1 K
  | m + 1 => by simpa only [pow_succ] using (hP.pow m).mul hP

private theorem coeffContOn_prod {n : ℕ} {ι : Type*}
    (s : Finset ι) {F : ι → Cn n → Poly (Fin n)} {K : Set (Cn n)}
    (hF : ∀ i ∈ s, CoeffContOn (F i) K) :
    CoeffContOn (fun w => ∏ i ∈ s, F i w) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using coeffContOn_const 1 K
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem coeffContOn_sum {n : ℕ} {ι : Type*}
    (s : Finset ι) {F : ι → Cn n → Poly (Fin n)} {K : Set (Cn n)}
    (hF : ∀ i ∈ s, CoeffContOn (F i) K) :
    CoeffContOn (fun w => ∑ i ∈ s, F i w) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using coeffContOn_const 0 K
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem CoeffContOn.zcoeff {n : ℕ} {P : Cn n → Poly (Fin n)} {K : Set (Cn n)}
    (hP : CoeffContOn P K) (α β : Fin n → ℕ) :
    ContinuousOn (fun w => Poly.zcoeff (P w) α β) K :=
  hP (Poly.biIdx α β)

private noncomputable def shiftedMono {n : ℕ} (w : Cn n) (μ : Fin n → ℕ) : Poly (Fin n) :=
  ∏ i : Fin n, (Poly.z i - MvPolynomial.C (w i)) ^ (μ i)

private theorem isHolomorphic_shiftedMono {n : ℕ} (w : Cn n) (μ : Fin n → ℕ) :
    Poly.IsHolomorphic (shiftedMono w μ) :=
  Poly.isHolomorphic_prod Finset.univ fun i _ =>
    ((Poly.isHolomorphic_z i).sub (Poly.isHolomorphic_C (w i))).pow (μ i)

private theorem totalDegree_C_mul_le {n : ℕ} (c : ℂ) (P : Poly (Fin n)) :
    (MvPolynomial.C c * P).totalDegree ≤ P.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

private theorem totalDegree_shiftedMono_le {n : ℕ} (w : Cn n) (μ : Fin n → ℕ) :
    (shiftedMono w μ).totalDegree ≤ midxAbs μ := by
  unfold shiftedMono
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  calc (∑ i : Fin n, ((Poly.z i - MvPolynomial.C (w i) : Poly (Fin n)) ^ μ i).totalDegree)
      ≤ ∑ i : Fin n, μ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (Poly.z i - MvPolynomial.C (w i) : Poly (Fin n)).totalDegree ≤ 1 := by
          rw [sub_eq_add_neg, ← MvPolynomial.C_neg]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · unfold Poly.z; exact (MvPolynomial.totalDegree_X (Sum.inl i)).le
          · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
        exact (MvPolynomial.totalDegree_pow _ (μ i)).trans
          (by simpa using Nat.mul_le_mul_left (μ i) h1)
    _ = midxAbs μ := rfl

private theorem toFn_shiftedMono {n : ℕ} (w z : Cn n) (μ : Fin n → ℕ) :
    Poly.toFn (shiftedMono w μ) z = wirtMonomial μ 0 (z - w) := by
  simp [Poly.toFn, Poly.zeval, Poly.z, shiftedMono, wirtMonomial]

private theorem toFn_shiftedMono_self {n : ℕ} {w : Cn n} {μ : Fin n → ℕ}
    (hμ : 1 ≤ midxAbs μ) :
    Poly.toFn (shiftedMono w μ) w = 0 := by
  rw [toFn_shiftedMono, sub_self]
  have hex : ∃ i : Fin n, 1 ≤ μ i := by
    by_contra hall
    push Not at hall
    have h0 : midxAbs μ = 0 := Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.mp (hall i)
    omega
  obtain ⟨i, hi⟩ := hex
  unfold wirtMonomial
  have hprod : (∏ j : Fin n, ((0 : Cn n) j) ^ (μ j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (Nat.pos_iff_ne_zero.mp hi))
  rw [hprod, zero_mul]

private theorem coeffContOn_shiftedMono {n : ℕ} (K : Set (Cn n)) (μ : Fin n → ℕ) :
    CoeffContOn (fun w => shiftedMono w μ) K := by
  unfold shiftedMono
  refine coeffContOn_prod Finset.univ fun i _ => ?_
  have hw_i : ContinuousOn (fun w : Cn n => w i) K :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) i).continuousOn
  exact ((coeffContOn_const (Poly.z i) K).sub (coeffContOn_C hw_i)).pow (μ i)

private theorem midxAbs_pos_iff_ne_zero {ι : Type*} [Fintype ι] {α : ι → ℕ} :
    1 ≤ midxAbs α ↔ α ≠ 0 := by
  constructor
  · rintro h rfl
    simp [midxAbs_zero] at h
  · intro hne
    by_contra hlt
    apply hne
    funext i
    have h0 : midxAbs α = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)

private theorem biMidxLe_split {n M : ℕ} (T : (Fin n → ℕ) × (Fin n → ℕ) → ℂ) :
    (∑ p ∈ biMidxLe n M, T p) =
      T (0, 0) +
      (∑ μ ∈ (midxLe (Fin n) M).filter (fun μ => 1 ≤ midxAbs μ), T (μ, 0)) +
      (∑ ν ∈ (midxLe (Fin n) M).filter (fun ν => 1 ≤ midxAbs ν), T (0, ν)) +
      (∑ p ∈ (biMidxLe n M).filter (fun p => 1 ≤ midxAbs p.1 ∧ 1 ≤ midxAbs p.2), T p) := by
  rw [← Finset.sum_filter_add_sum_filter_not (biMidxLe n M) (fun p => p.2 = 0)]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((biMidxLe n M).filter (fun p => p.2 = 0)) (fun p => p.1 = 0)]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((biMidxLe n M).filter (fun p => ¬p.2 = 0)) (fun p => p.1 = 0)]
  have h00 : (((biMidxLe n M).filter (fun p => p.2 = 0)).filter (fun p => p.1 = 0)) = {(0, 0)} := by
    ext ⟨μ, ν⟩
    simp only [Finset.mem_filter, mem_biMidxLe, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; simp
  have h_hol :
      (∑ p ∈ ((biMidxLe n M).filter (fun p => p.2 = 0)).filter (fun p => ¬p.1 = 0), T p) =
        ∑ μ ∈ (midxLe (Fin n) M).filter (fun μ => 1 ≤ midxAbs μ), T (μ, 0) := by
    symm
    refine Finset.sum_bij (fun μ _ => (μ, 0)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro μ hμ
      simp only [Finset.mem_filter, mem_midxLe, mem_biMidxLe, midxAbs_zero, add_zero,
        midxAbs_pos_iff_ne_zero] at hμ ⊢
      exact ⟨⟨hμ.1, trivial⟩, hμ.2⟩
    · intro μ₁ _ μ₂ _ h; exact (Prod.mk.inj h).1
    · rintro ⟨μ, ν⟩ hp
      simp only [Finset.mem_filter, mem_biMidxLe] at hp
      rcases hp with ⟨⟨hdeg, rfl⟩, hμ0⟩
      rw [midxAbs_zero, add_zero] at hdeg
      exact ⟨μ, Finset.mem_filter.mpr ⟨mem_midxLe.mpr hdeg, midxAbs_pos_iff_ne_zero.mpr hμ0⟩, rfl⟩
  have h_bar :
      (∑ p ∈ ((biMidxLe n M).filter (fun p => ¬p.2 = 0)).filter (fun p => p.1 = 0), T p) =
        ∑ ν ∈ (midxLe (Fin n) M).filter (fun ν => 1 ≤ midxAbs ν), T (0, ν) := by
    symm
    refine Finset.sum_bij (fun ν _ => (0, ν)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ν hν
      simp only [Finset.mem_filter, mem_midxLe, mem_biMidxLe, midxAbs_zero, zero_add,
        midxAbs_pos_iff_ne_zero] at hν ⊢
      exact ⟨⟨hν.1, hν.2⟩, trivial⟩
    · intro ν₁ _ ν₂ _ h; exact (Prod.mk.inj h).2
    · rintro ⟨μ, ν⟩ hp
      simp only [Finset.mem_filter, mem_biMidxLe] at hp
      rcases hp with ⟨⟨hdeg, hν0⟩, rfl⟩
      rw [midxAbs_zero, zero_add] at hdeg
      exact ⟨ν, Finset.mem_filter.mpr ⟨mem_midxLe.mpr hdeg, midxAbs_pos_iff_ne_zero.mpr hν0⟩, rfl⟩
  have h_mix : (((biMidxLe n M).filter (fun p => ¬p.2 = 0)).filter (fun p => ¬p.1 = 0)) =
      (biMidxLe n M).filter (fun p => 1 ≤ midxAbs p.1 ∧ 1 ≤ midxAbs p.2) := by
    ext ⟨μ, ν⟩
    simp only [Finset.mem_filter, midxAbs_pos_iff_ne_zero]
    tauto
  rw [h00, Finset.sum_singleton, h_hol, h_bar, h_mix]
  ring

private theorem wirt_const_zero_of_pos {m : ℕ} {α β : Fin m → ℕ}
    (h : 1 ≤ midxAbs α + midxAbs β) (c : ℂ) :
    wirt α β (fun _ : Cn m => c) 0 = 0 := by
  have hfn : (fun _ : Cn m => c) = Poly.toFn (MvPolynomial.C c : Poly (Fin m)) := by
    funext x; simp [Poly.toFn]
  rw [hfn, wirt_poly_toFn_zero, Poly.zcoeff_C]
  have hne : ¬(α = 0 ∧ β = 0) := by
    rintro ⟨rfl, rfl⟩
    simp [midxAbs_zero] at h
  simp [hne]

private theorem wirt_holo_mul_conj {q : ℕ} {V : Set (Cn q)} (hV : IsOpen V)
    (h0V : (0 : Cn q) ∈ V) {P Q : Cn q → ℂ}
    (hP : DifferentiableOn ℂ P V) (hQ : DifferentiableOn ℂ Q V)
    (α β : Fin q → ℕ) :
    wirt α β (fun x => P x * conj (Q x)) 0 = wirt α 0 P 0 * conj (wirt β 0 Q 0) := by
  have hP_sm : SmoothNear P 0 := ⟨V, hV, h0V, hP.contDiffOn_real hV le_rfl⟩
  have hQ_sm : SmoothNear Q 0 := ⟨V, hV, h0V, hQ.contDiffOn_real hV le_rfl⟩
  change wirt α β (P * fun x => conj (Q x)) 0 = _
  rw [Catlin.wirt_mul α β hP_sm hQ_sm.conj]
  have h_inner : ∀ μ ∈ Finset.Iic α,
      (∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
          wirt μ ν P 0 * wirt (α - μ) (β - ν) (fun x => conj (Q x)) 0) =
      (midxChoose α μ : ℂ) * wirt μ 0 P 0 * wirt (α - μ) β (fun x => conj (Q x)) 0 := by
    intro μ _
    rw [Finset.sum_eq_single (0 : Fin q → ℕ)]
    · simp
    · intro ν _ hν0
      rw [wirt_eq_zero_of_dzbar_ne_zero hV hP hν0 h0V]
      ring
    · intro hnot
      exact absurd (Finset.mem_Iic.mpr fun _ => Nat.zero_le _) hnot
  rw [Finset.sum_congr rfl h_inner]
  rw [Finset.sum_eq_single α]
  · simp [wirt_conj 0 β hQ_sm]
  · intro μ hμ hμα
    have hle : μ ≤ α := Finset.mem_Iic.mp hμ
    have hsub_ne : α - μ ≠ 0 := by
      intro h0
      apply hμα
      funext i
      have hi : α i - μ i = 0 := congrFun h0 i
      have hlei : μ i ≤ α i := hle i
      omega
    rw [wirt_conj (α - μ) β hQ_sm,
      wirt_eq_zero_of_dzbar_ne_zero hV hQ hsub_ne h0V, map_zero, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_Iic.mpr le_rfl) hnot

private theorem wirt_conj_holo_eq_zero {q : ℕ} {V : Set (Cn q)} (hV : IsOpen V)
    (h0V : (0 : Cn q) ∈ V) {Q : Cn q → ℂ} (hQ : DifferentiableOn ℂ Q V)
    {α : Fin q → ℕ} (hα : 1 ≤ midxAbs α) (β : Fin q → ℕ) :
    wirt α β (fun x => conj (Q x)) 0 = 0 := by
  have heq : (fun x => conj (Q x)) = fun x => (1 : ℂ) * conj (Q x) := by funext x; simp
  rw [heq, wirt_holo_mul_conj hV h0V (differentiableOn_const 1) hQ α β,
    wirt_const_zero_of_pos (by omega) 1, zero_mul]

private theorem ofReal_norm_sq_eq_sum_mul_conj {d : ℕ} (v : Cn d) :
    ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin d, v j * conj (v j) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]

private theorem smoothNear_normSq_holo {q d : ℕ} {V : Set (Cn q)} (hV : IsOpen V)
    (h0V : (0 : Cn q) ∈ V) {Φ : Cn q → Cn d}
    (hΦ : ∀ j : Fin d, DifferentiableOn ℂ (fun x => Φ x j) V) :
    SmoothNear (fun x => ((‖Φ x‖ ^ 2 : ℝ) : ℂ)) 0 := by
  refine ⟨V, hV, h0V, ?_⟩
  have hfn : (fun x => ((‖Φ x‖ ^ 2 : ℝ) : ℂ)) =
      fun x => ∑ j : Fin d, Φ x j * conj (Φ x j) :=
    funext fun x => ofReal_norm_sq_eq_sum_mul_conj (Φ x)
  rw [hfn]
  refine ContDiffOn.sum fun j _ => ?_
  have hj : ContDiffOn ℝ ∞ (fun x => Φ x j) V := (hΦ j).contDiffOn_real hV le_rfl
  exact hj.mul (Complex.conjCLE.contDiff.comp_contDiffOn hj)

private theorem wirt_normSq_holo {q d : ℕ} {V : Set (Cn q)} (hV : IsOpen V)
    (h0V : (0 : Cn q) ∈ V) {Φ : Cn q → Cn d}
    (hΦ : ∀ j : Fin d, DifferentiableOn ℂ (fun x => Φ x j) V)
    (α β : Fin q → ℕ) :
    wirt α β (fun x => ((‖Φ x‖ ^ 2 : ℝ) : ℂ)) 0 =
      ∑ j : Fin d, wirt α 0 (fun x => Φ x j) 0 * conj (wirt β 0 (fun x => Φ x j) 0) := by
  have hfn : (fun x => ((‖Φ x‖ ^ 2 : ℝ) : ℂ)) =
      fun x => ∑ j : Fin d, Φ x j * conj (Φ x j) :=
    funext fun x => ofReal_norm_sq_eq_sum_mul_conj (Φ x)
  have hcd : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      ContDiffOn ℝ ∞ (fun x => Φ x j * conj (Φ x j)) V := by
    intro j _
    have hj : ContDiffOn ℝ ∞ (fun x => Φ x j) V := (hΦ j).contDiffOn_real hV le_rfl
    exact hj.mul (Complex.conjCLE.contDiff.comp_contDiffOn hj)
  rw [hfn, wirt_sum_on α β Finset.univ hcd hV (WithTop.coe_le_coe.mpr le_top) h0V]
  exact Finset.sum_congr rfl fun j _ => wirt_holo_mul_conj hV h0V (hΦ j) (hΦ j) α β

/-- [c87:aux:W6-decomp] Degree-`2K` Taylor polynomial decomposition `J_w = r(w) + 2 Re h_w + ‖F_w‖² - ‖G_w‖²` of `r` around `w ∈ closedBall 0 ρ_D` with continuous polynomial coefficients. -/
theorem decomp {n q : ℕ} (S : thm34Setting n q) :
    let d_K : ℕ := ((midxLe (Fin n) (2 * S.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
    let J : Cn n → Cn n → ℂ := fun w z =>
      Poly.toFn (wirtTaylorPoly (2 * S.K) (cplx S.r) w) (z - w)
    ∃ (ρ_D C_D L_K : ℝ) (h : Cn n → Poly (Fin n)) (F G : Cn n → Fin d_K → Poly (Fin n)),
      let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
      let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F w j) z
      let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G w j) z
      0 < ρ_D ∧ 0 < C_D ∧ 0 < L_K ∧
      (∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D,
        Poly.IsHolomorphic (h w) ∧ (h w).totalDegree ≤ 2 * S.K ∧
        (∀ j : Fin d_K, Poly.IsHolomorphic (F w j) ∧ (F w j).totalDegree ≤ 2 * S.K - 1) ∧
        (∀ j : Fin d_K, Poly.IsHolomorphic (G w j) ∧ (G w j).totalDegree ≤ 2 * S.K - 1) ∧
        (∀ z : Cn n,
          J w z = ((S.r w + 2 * (hw w z).re + ‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ z : Cn n, ‖z - w‖ ≤ ρ_D → ‖cplx S.r z - J w z‖ ≤ C_D * ‖z - w‖ ^ (2 * S.K + 1)) ∧
        hw w w = 0 ∧ Fw w w = 0 ∧ Gw w w = 0 ∧
        (∀ ξ : Cn n, dAt (hw w) w ξ = dAt (cplx S.r) w ξ) ∧
        (∀ g : Cn q → Cn n,
          (∃ V : Set (Cn q), IsOpen V ∧ (0 : Cn q) ∈ V ∧ DifferentiableOn ℂ g V) →
          g 0 = w →
          (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.K →
            wirt α 0 (fun x => J w (g x)) 0 = wirt α 0 (fun x => hw w (g x)) 0) ∧
          (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
            midxAbs α + midxAbs β ≤ 2 * S.K →
            wirt α β (fun x => J w (g x)) 0 =
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Fw w (g x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Fw w (g x) j) 0) -
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Gw w (g x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Gw w (g x) j) 0)))) ∧
      (∀ α β : Fin n → ℕ,
        ContinuousOn (fun w => Poly.zcoeff (h w) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (F w j) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (G w j) α β) (Metric.closedBall (0 : Cn n) ρ_D)) := by
  intro d_K J
  let idxSet : Finset (Fin n → ℕ) := (midxLe (Fin n) (2 * S.K - 1)).filter fun μ => 1 ≤ midxAbs μ
  let holSet : Finset (Fin n → ℕ) := (midxLe (Fin n) (2 * S.K)).filter fun μ => 1 ≤ midxAbs μ
  let eIdx : Fin d_K ≃ {μ : Fin n → ℕ // μ ∈ idxSet} := idxSet.equivFin.symm
  let μOf : Fin d_K → (Fin n → ℕ) := fun j => (eIdx j).1
  have hμOf_mem : ∀ j : Fin d_K, μOf j ∈ idxSet := fun j => (eIdx j).2
  have hμOf_pos : ∀ j : Fin d_K, 1 ≤ midxAbs (μOf j) :=
    fun j => (Finset.mem_filter.mp (hμOf_mem j)).2
  have hμOf_le : ∀ j : Fin d_K, midxAbs (μOf j) ≤ 2 * S.K - 1 :=
    fun j => mem_midxLe.mp (Finset.mem_filter.mp (hμOf_mem j)).1
  have hr_cplx : ContDiffOn ℝ ∞ (cplx S.r) S.U₀ := S.smooth_r.cplx
  -- Step 1: Choose ρ_D, C_D > 0 and prove uniform Wirtinger Taylor remainder bound
  have step1 : ∃ (ρ_D C_D : ℝ), 0 < ρ_D ∧ 0 < C_D ∧
      Metric.closedBall (0 : Cn n) (2 * ρ_D) ⊆ S.U₀ ∧
      ∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D, ∀ z : Cn n,
        ‖z - w‖ ≤ ρ_D → ‖cplx S.r z - J w z‖ ≤ C_D * ‖z - w‖ ^ (2 * S.K + 1) := by
    obtain ⟨R₀, hR₀, hball_U₀⟩ := Metric.isOpen_iff.mp S.isOpen_U₀ 0 S.zero_mem_U₀
    let ρ_D : ℝ := R₀ / 3
    have hρ_D : 0 < ρ_D := by dsimp [ρ_D]; positivity
    have h2ρ_lt : 2 * ρ_D < R₀ := by dsimp [ρ_D]; linarith
    have hcb2_U₀ : Metric.closedBall (0 : Cn n) (2 * ρ_D) ⊆ S.U₀ :=
      (Metric.closedBall_subset_ball h2ρ_lt).trans hball_U₀
    let B₂ : Set (Cn n) := Metric.closedBall (0 : Cn n) (2 * ρ_D)
    have hB₂_comp : IsCompact B₂ := isCompact_closedBall 0 (2 * ρ_D)
    have hcont_max : ContinuousOn (fun u => maxWirtNorm (2 * S.K + 1) (cplx S.r) u) B₂ := by
      unfold maxWirtNorm
      suffices hnn : ContinuousOn (fun u =>
          (biMidxEq n (2 * S.K + 1)).sup fun p => ‖wirt p.1 p.2 (cplx S.r) u‖₊) B₂ from
        NNReal.continuous_coe.comp_continuousOn hnn
      have hall : ∀ p ∈ biMidxEq n (2 * S.K + 1),
          ContinuousOn (fun u => ‖wirt p.1 p.2 (cplx S.r) u‖₊) B₂ := fun p _ =>
        ((wirt_contDiffOn_top hr_cplx S.isOpen_U₀).continuousOn.mono hcb2_U₀).nnnorm
      revert hall
      refine Finset.induction_on (biMidxEq n (2 * S.K + 1)) ?_ ?_
      · intro _; exact continuousOn_const
      · intro a s ha ih hall
        simp only [Finset.sup_insert]
        exact (hall a (Finset.mem_insert_self a s)).sup
          (ih fun b hb => hall b (Finset.mem_insert_of_mem hb))
    obtain ⟨M_r, hM_r⟩ := hB₂_comp.exists_bound_of_continuousOn hcont_max
    have h0_B₂ : (0 : Cn n) ∈ B₂ := Metric.mem_closedBall_self (by positivity)
    have hM_nn : 0 ≤ M_r := le_trans (maxWirtNorm_nonneg (cplx S.r) 0)
      (by simpa [Real.norm_of_nonneg (maxWirtNorm_nonneg (cplx S.r) 0)] using hM_r 0 h0_B₂)
    let C_D : ℝ := wirtTaylorConst n (2 * S.K) * M_r + 1
    have hC_D : 0 < C_D := by
      have hw_nn : 0 ≤ wirtTaylorConst n (2 * S.K) := by unfold wirtTaylorConst; positivity
      dsimp [C_D]; nlinarith
    refine ⟨ρ_D, C_D, hρ_D, hC_D, hcb2_U₀, ?_⟩
    intro w hw z hzw
    have hw_norm : ‖w‖ ≤ ρ_D := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hw_B₂ : w ∈ B₂ := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hz_B₂ : z ∈ B₂ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_le_insert' z w]
    have hseg_B₂ : segment ℝ w z ⊆ B₂ := (convex_closedBall 0 (2 * ρ_D)).segment_subset hw_B₂ hz_B₂
    have hb := wirt_taylor_norm_bound_at (N := 2 * S.K) S.isOpen_U₀
      (hr_cplx.of_le (WithTop.coe_le_coe.mpr le_top)) (hseg_B₂.trans hcb2_U₀)
    have hsup_le : sSup ((fun u => maxWirtNorm (2 * S.K + 1) (cplx S.r) u) '' segment ℝ w z) ≤
        M_r := by
      refine csSup_le ⟨_, ⟨w, left_mem_segment ℝ w z, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      simpa [Real.norm_of_nonneg (maxWirtNorm_nonneg (cplx S.r) u)] using hM_r u (hseg_B₂ hu)
    calc ‖cplx S.r z - J w z‖
        ≤ wirtTaylorConst n (2 * S.K) * ‖z - w‖ ^ (2 * S.K + 1) *
            sSup ((fun u => maxWirtNorm (2 * S.K + 1) (cplx S.r) u) '' segment ℝ w z) := hb
      _ ≤ wirtTaylorConst n (2 * S.K) * ‖z - w‖ ^ (2 * S.K + 1) * M_r :=
          mul_le_mul_of_nonneg_left hsup_le (by unfold wirtTaylorConst; positivity)
      _ = (wirtTaylorConst n (2 * S.K) * M_r) * ‖z - w‖ ^ (2 * S.K + 1) := by ring
      _ ≤ C_D * ‖z - w‖ ^ (2 * S.K + 1) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_D]; linarith) (by positivity)
  obtain ⟨ρ_D, C_D, hρ_D, hC_D, hcb2_U₀, hrem⟩ := step1
  let K_ball : Set (Cn n) := Metric.closedBall (0 : Cn n) ρ_D
  have hK_sub_U₀ : K_ball ⊆ S.U₀ :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb2_U₀
  have hconj_r : ∀ w ∈ K_ball, ∀ μ ν : Fin n → ℕ,
      conj (wirt μ ν (cplx S.r) w) = wirt ν μ (cplx S.r) w := by
    intro w hw μ ν
    have hsm : SmoothNear (cplx S.r) w := ⟨S.U₀, S.isOpen_U₀, hK_sub_U₀ hw, hr_cplx⟩
    have hc := conj_wirt μ ν hsm
    have hreal : (fun y : Cn n => conj (cplx S.r y)) = cplx S.r := by
      funext y; simp [cplx]
    rwa [hreal] at hc
  let h : Cn n → Poly (Fin n) := fun w =>
    ∑ μ ∈ holSet, MvPolynomial.C (wirt μ 0 (cplx S.r) w / (midxFact μ : ℂ)) * shiftedMono w μ
  let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
  -- Step 2: Reality of r, holomorphic polynomial h_w, and 4-way split of J_w(z)
  have step2 : ∀ w ∈ K_ball,
      Poly.IsHolomorphic (h w) ∧ (h w).totalDegree ≤ 2 * S.K ∧
      ∀ z : Cn n,
        J w z = (S.r w : ℂ) + hw w z + conj (hw w z) +
          ∑ p ∈ (biMidxLe n (2 * S.K)).filter (fun p => 1 ≤ midxAbs p.1 ∧ 1 ≤ midxAbs p.2),
            (wirt p.1 p.2 (cplx S.r) w / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
              wirtMonomial p.1 p.2 (z - w) := by
    intro w hw_mem
    refine ⟨?_, ?_, ?_⟩
    · exact Poly.isHolomorphic_sum holSet fun μ _ =>
        (Poly.isHolomorphic_C _).mul (isHolomorphic_shiftedMono w μ)
    · refine (MvPolynomial.totalDegree_finsetSum holSet _).trans ?_
      rw [Finset.sup_le_iff]
      intro μ hμ
      have hμ_le : midxAbs μ ≤ 2 * S.K := mem_midxLe.mp (Finset.mem_filter.mp hμ).1
      exact (totalDegree_C_mul_le _ _).trans ((totalDegree_shiftedMono_le w μ).trans hμ_le)
    · intro z
      have hhw_eval : hw w z =
          ∑ μ ∈ holSet, (wirt μ 0 (cplx S.r) w / (midxFact μ : ℂ)) * wirtMonomial μ 0 (z - w) := by
        dsimp [hw, h]
        simp only [Poly.toFn, Poly.zeval, map_sum, map_mul, MvPolynomial.eval_C]
        refine Finset.sum_congr rfl fun μ _ => ?_
        congr 1
        exact toFn_shiftedMono w z μ
      dsimp [J]
      rw [toFn_wirtTaylorPoly,
        biMidxLe_split (fun p =>
          (wirt p.1 p.2 (cplx S.r) w / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            wirtMonomial p.1 p.2 (z - w))]
      have h00 : (wirt 0 0 (cplx S.r) w / ((midxFact (0 : Fin n → ℕ) : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ))) *
          wirtMonomial 0 0 (z - w) = (S.r w : ℂ) := by
        simp [wirtMonomial, cplx]
      have h_hol_eq : (∑ μ ∈ holSet,
          (wirt μ 0 (cplx S.r) w / ((midxFact μ : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ))) *
            wirtMonomial μ 0 (z - w)) = hw w z := by
        rw [hhw_eval]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp
      have h_bar_eq : (∑ ν ∈ holSet,
          (wirt 0 ν (cplx S.r) w / ((midxFact (0 : Fin n → ℕ) : ℂ) * (midxFact ν : ℂ))) *
            wirtMonomial 0 ν (z - w)) = conj (hw w z) := by
        rw [hhw_eval, map_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [← hconj_r w hw_mem ν 0]
        simp [wirtMonomial]
      rw [h00, h_hol_eq, h_bar_eq]
  let M : Cn n → Matrix (Fin d_K) (Fin d_K) ℂ := fun w j k =>
    if midxAbs (μOf k) + midxAbs (μOf j) ≤ 2 * S.K then
      wirt (μOf k) (μOf j) (cplx S.r) w / ((midxFact (μOf k) : ℂ) * (midxFact (μOf j) : ℂ))
    else 0
  -- Step 3: Hermitian matrix M(w), continuity, and mixed-term sesquilinear identity
  have step3 : (∀ w ∈ K_ball, (M w).IsHermitian) ∧
      (∀ j k : Fin d_K, ContinuousOn (fun w => M w j k) K_ball) ∧
      ∀ w ∈ K_ball, ∀ z : Cn n,
        (∑ p ∈ (biMidxLe n (2 * S.K)).filter (fun p => 1 ≤ midxAbs p.1 ∧ 1 ≤ midxAbs p.2),
          (wirt p.1 p.2 (cplx S.r) w / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            wirtMonomial p.1 p.2 (z - w)) =
        ∑ j : Fin d_K, ∑ k : Fin d_K,
          M w j k * Poly.toFn (shiftedMono w (μOf k)) z *
            conj (Poly.toFn (shiftedMono w (μOf j)) z) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw_mem
      change (M w)ᴴ = M w
      ext j k
      rw [Matrix.conjTranspose_apply]
      simp only [M]
      rw [add_comm (midxAbs (μOf j)) (midxAbs (μOf k))]
      split_ifs with hle
      · change conj (wirt (μOf j) (μOf k) (cplx S.r) w /
          ((midxFact (μOf j) : ℂ) * (midxFact (μOf k) : ℂ))) = _
        rw [map_div₀, hconj_r w hw_mem (μOf j) (μOf k), map_mul, Complex.conj_natCast,
          Complex.conj_natCast, mul_comm (midxFact (μOf j) : ℂ)]
      · simp
    · intro j k
      dsimp [M]
      by_cases hle : midxAbs (μOf k) + midxAbs (μOf j) ≤ 2 * S.K
      · simp only [hle, ↓reduceIte, div_eq_mul_inv]
        exact ((wirt_contDiffOn_top hr_cplx S.isOpen_U₀).continuousOn.mono hK_sub_U₀).mul
          continuousOn_const
      · simp [hle, continuousOn_const]
    · intro w _ z
      have h_reindex :
          (∑ j : Fin d_K, ∑ k : Fin d_K,
            M w j k * Poly.toFn (shiftedMono w (μOf k)) z *
              conj (Poly.toFn (shiftedMono w (μOf j)) z)) =
          ∑ p ∈ idxSet ×ˢ idxSet,
            (if midxAbs p.1 + midxAbs p.2 ≤ 2 * S.K then
              wirt p.1 p.2 (cplx S.r) w / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))
            else 0) * wirtMonomial p.1 p.2 (z - w) := by
        rw [Finset.sum_comm]
        let Φ : (Fin n → ℕ) → (Fin n → ℕ) → ℂ := fun μ ν =>
          (if midxAbs μ + midxAbs ν ≤ 2 * S.K then
            wirt μ ν (cplx S.r) w / ((midxFact μ : ℂ) * (midxFact ν : ℂ))
          else 0) * wirtMonomial μ ν (z - w)
        have hterm : ∀ k j : Fin d_K,
            M w j k * Poly.toFn (shiftedMono w (μOf k)) z *
              conj (Poly.toFn (shiftedMono w (μOf j)) z) = Φ (μOf k) (μOf j) := by
          intro k j
          dsimp [M, Φ]
          rw [toFn_shiftedMono, toFn_shiftedMono, mul_assoc]
          congr 1
          simp [wirtMonomial]
        simp_rw [hterm]
        have h1 : (∑ k : Fin d_K, ∑ j : Fin d_K, Φ (μOf k) (μOf j)) =
            ∑ x : {μ // μ ∈ idxSet}, ∑ y : {ν // ν ∈ idxSet}, Φ x.1 y.1 := by
          exact Fintype.sum_equiv eIdx _ _ fun k =>
            Fintype.sum_equiv eIdx _ _ fun j => rfl
        rw [h1]
        have h2 : (∑ x : {μ // μ ∈ idxSet}, ∑ y : {ν // ν ∈ idxSet}, Φ x.1 y.1) =
            ∑ μ ∈ idxSet, ∑ ν ∈ idxSet, Φ μ ν := by
          change (∑ x ∈ idxSet.attach, ∑ y ∈ idxSet.attach, Φ x.1 y.1) = _
          rw [Finset.sum_attach idxSet (fun μ => ∑ y ∈ idxSet.attach, Φ μ y.1)]
          exact Finset.sum_congr rfl fun μ _ => Finset.sum_attach idxSet (fun ν => Φ μ ν)
        rw [h2, ← Finset.sum_product']
      rw [h_reindex]
      rw [← Finset.sum_filter_add_sum_filter_not (idxSet ×ˢ idxSet)
        (fun p => midxAbs p.1 + midxAbs p.2 ≤ 2 * S.K)]
      have h_zero : (∑ p ∈ (idxSet ×ˢ idxSet).filter
          (fun p => ¬midxAbs p.1 + midxAbs p.2 ≤ 2 * S.K),
          (if midxAbs p.1 + midxAbs p.2 ≤ 2 * S.K then
            wirt p.1 p.2 (cplx S.r) w / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))
          else 0) * wirtMonomial p.1 p.2 (z - w)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hnot := (Finset.mem_filter.mp hp).2
        simp [hnot]
      rw [h_zero, add_zero]
      have hset_eq : (biMidxLe n (2 * S.K)).filter (fun p => 1 ≤ midxAbs p.1 ∧ 1 ≤ midxAbs p.2) =
          (idxSet ×ˢ idxSet).filter (fun p => midxAbs p.1 + midxAbs p.2 ≤ 2 * S.K) := by
        ext ⟨μ, ν⟩
        simp only [Finset.mem_filter, mem_biMidxLe, Finset.mem_product, idxSet, mem_midxLe]
        omega
      rw [hset_eq]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hle := (Finset.mem_filter.mp hp).2
      simp [hle]
  obtain ⟨L_K, hL_K, hSqrt⟩ :=
    exists_pos_shift_matrixPosSqrt_decomp (isCompact_closedBall (0 : Cn n) ρ_D) step3.1 step3.2.1
  let S_mat : Cn n → Matrix (Fin d_K) (Fin d_K) ℂ :=
    fun w => matrixPosSqrt (M w + (L_K : ℂ) • (1 : Matrix (Fin d_K) (Fin d_K) ℂ))
  have hS_cont : ∀ i j : Fin d_K, ContinuousOn (fun w => S_mat w i j) K_ball := hSqrt.2.1
  have hS_norm_diff : ∀ w ∈ K_ball, ∀ v : Fin d_K → ℂ,
      ((‖Cn.mk (S_mat w *ᵥ v)‖ ^ 2 -
        ‖Cn.mk (fun j => (Real.sqrt L_K : ℂ) * v j)‖ ^ 2 : ℝ) : ℂ) =
          ∑ j : Fin d_K, ∑ k : Fin d_K, M w j k * v k * conj (v j) := hSqrt.2.2.2
  let F : Cn n → Fin d_K → Poly (Fin n) := fun w j =>
    ∑ k : Fin d_K, MvPolynomial.C (S_mat w j k) * shiftedMono w (μOf k)
  let G : Cn n → Fin d_K → Poly (Fin n) := fun w j =>
    MvPolynomial.C (Real.sqrt L_K : ℂ) * shiftedMono w (μOf j)
  let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F w j) z
  let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G w j) z
  -- Step 4: Holomorphy and degree bounds of F_w, G_w, and decomposition J_w = r(w) + 2 Re h_w + ‖F_w‖² - ‖G_w‖²
  have step4 : ∀ w ∈ K_ball,
      (∀ j : Fin d_K, Poly.IsHolomorphic (F w j) ∧ (F w j).totalDegree ≤ 2 * S.K - 1) ∧
      (∀ j : Fin d_K, Poly.IsHolomorphic (G w j) ∧ (G w j).totalDegree ≤ 2 * S.K - 1) ∧
      ∀ z : Cn n,
        J w z = ((S.r w + 2 * (hw w z).re + ‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ) := by
    intro w hw_mem
    refine ⟨?_, ?_, ?_⟩
    · intro j
      refine ⟨Poly.isHolomorphic_sum Finset.univ fun k _ =>
        (Poly.isHolomorphic_C _).mul (isHolomorphic_shiftedMono w (μOf k)), ?_⟩
      refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
      rw [Finset.sup_le_iff]
      intro k _
      exact (totalDegree_C_mul_le _ _).trans
        ((totalDegree_shiftedMono_le w (μOf k)).trans (hμOf_le k))
    · intro j
      refine ⟨(Poly.isHolomorphic_C _).mul (isHolomorphic_shiftedMono w (μOf j)),
        (totalDegree_C_mul_le _ _).trans
          ((totalDegree_shiftedMono_le w (μOf j)).trans (hμOf_le j))⟩
    · intro z
      let zwVec : Fin d_K → ℂ := fun k => Poly.toFn (shiftedMono w (μOf k)) z
      have hFw_eq : Fw w z = Cn.mk (S_mat w *ᵥ zwVec) := by
        apply Cn.ext; intro j
        simp [Fw, F, Poly.toFn, Poly.zeval, Matrix.mulVec, dotProduct, zwVec]
      have hGw_eq : Gw w z = Cn.mk (fun j => (Real.sqrt L_K : ℂ) * zwVec j) := by
        apply Cn.ext; intro j
        simp [Gw, G, Poly.toFn, Poly.zeval, zwVec]
      rw [(step2 w hw_mem).2.2 z, step3.2.2 w hw_mem z,
        ← hS_norm_diff w hw_mem zwVec, ← hFw_eq, ← hGw_eq]
      have hre : hw w z + conj (hw w z) = ((2 * (hw w z).re : ℝ) : ℂ) := by
        (apply Complex.ext <;> simp); ring
      calc (S.r w : ℂ) + hw w z + conj (hw w z) +
            ((‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ)
          = (S.r w : ℂ) + (hw w z + conj (hw w z)) +
              ((‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ) := by ring
        _ = ((S.r w + 2 * (hw w z).re + ‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ) := by
            rw [hre]; push_cast; ring
  -- Step 5: Vanishing at w and matching complex differential ∂h_w(w) = ∂r(w)
  have step5 : ∀ w ∈ K_ball,
      hw w w = 0 ∧ Fw w w = 0 ∧ Gw w w = 0 ∧
      ∀ ξ : Cn n, dAt (hw w) w ξ = dAt (cplx S.r) w ξ := by
    intro w hw_mem
    have hhw_w : hw w w = 0 := by
      dsimp [hw, h]
      simp only [Poly.toFn, Poly.zeval, map_sum, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hpos : 1 ≤ midxAbs μ := (Finset.mem_filter.mp hμ).2
      have h0 := toFn_shiftedMono_self (w := w) hpos
      unfold Poly.toFn Poly.zeval at h0
      rw [h0, mul_zero]
    have hFw_w : Fw w w = 0 := by
      apply Cn.ext; intro j
      simp only [Fw, F, PiLp.zero_apply, Poly.toFn, Poly.zeval, map_sum, map_mul,
        MvPolynomial.eval_C]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h0 := toFn_shiftedMono_self (w := w) (hμOf_pos k)
      unfold Poly.toFn Poly.zeval at h0
      rw [h0, mul_zero]
    have hGw_w : Gw w w = 0 := by
      apply Cn.ext; intro j
      have h0 := toFn_shiftedMono_self (w := w) (hμOf_pos j)
      simp only [Gw, G, PiLp.zero_apply, Poly.toFn, Poly.zeval, map_mul,
        MvPolynomial.eval_C] at h0 ⊢
      rw [h0, mul_zero]
    refine ⟨hhw_w, hFw_w, hGw_w, fun ξ => ?_⟩
    suffices hdz : ∀ k : Fin n, dz k (hw w) w = dz k (cplx S.r) w by
      simp only [dAt_def, hdz]
    intro k
    let P_h : Poly (Fin n) :=
      ∑ μ ∈ holSet, MvPolynomial.C (wirt μ 0 (cplx S.r) w / (midxFact μ : ℂ)) * Poly.zmono μ 0
    have hhw_shift : hw w = fun z => Poly.toFn P_h (z - w) := by
      funext z
      dsimp [hw, h, P_h]
      simp only [Poly.toFn, Poly.zeval, map_sum, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun μ _ => ?_
      congr 1
      have h1 := toFn_shiftedMono w z μ
      have h2 := toFn_zmono_eq_wirtMonomial μ 0 (z - w)
      unfold Poly.toFn Poly.zeval at h1 h2
      exact h1.trans h2.symm
    have hfderiv_shift : fderiv ℝ (fun z : Cn n => Poly.toFn P_h (z - w)) w =
        fderiv ℝ (Poly.toFn P_h) 0 := by
      have hf0 : HasFDerivAt (Poly.toFn P_h) (fderiv ℝ (Poly.toFn P_h) 0) (w - w) := by
        rw [sub_self]
        exact ((Poly.differentiable_toFn P_h) 0).hasFDerivAt
      have hsub : HasFDerivAt (fun z : Cn n => z - w) (ContinuousLinearMap.id ℝ (Cn n)) w := by
        simpa using ((ContinuousLinearMap.id ℝ (Cn n)).hasFDerivAt (x := w)).sub_const w
      have hcomp : HasFDerivAt (fun z : Cn n => Poly.toFn P_h (z - w))
          ((fderiv ℝ (Poly.toFn P_h) 0).comp (ContinuousLinearMap.id ℝ (Cn n))) w :=
        (hf0.comp (f := fun z : Cn n => z - w) w hsub).congr_of_eventuallyEq
          (Filter.EventuallyEq.of_eq (funext fun _ => rfl))
      exact hcomp.fderiv.trans (ContinuousLinearMap.comp_id _)
    have hdz_shift : dz k (hw w) w = dz k (Poly.toFn P_h) 0 := by
      rw [hhw_shift]
      simp only [dz, dzDir, hfderiv_shift]
    rw [hdz_shift]
    have hdz_P0 : dz k (Poly.toFn P_h) 0 = wirt (Pi.single k 1) 0 (Poly.toFn P_h) 0 := by
      have h1 := Catlin.dz_wirt k 0 0 (Poly.smoothNear_toFn P_h 0)
      simpa using h1
    rw [hdz_P0, wirt_poly_toFn_zero]
    have hfact1 : midxFact (Pi.single k 1 : Fin n → ℕ) = 1 := by
      have h := midxFact_add_single (0 : Fin n → ℕ) k
      simpa using h
    have habs1 : midxAbs (Pi.single k 1 : Fin n → ℕ) = 1 := by
      have h := midxAbs_add_single (0 : Fin n → ℕ) k
      simpa using h
    have hmem_ek : (Pi.single k 1 : Fin n → ℕ) ∈ holSet := by
      rw [Finset.mem_filter, mem_midxLe, habs1]
      have hK1 : 1 ≤ S.K := S.one_le_K
      omega
    have hzcoeff_Ph : Poly.zcoeff P_h (Pi.single k 1) 0 = wirt (Pi.single k 1) 0 (cplx S.r) w := by
      dsimp [P_h]
      unfold Poly.zcoeff
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single (Pi.single k 1)]
      · rw [MvPolynomial.coeff_C_mul]
        have hm := Poly.zcoeff_zmono (Pi.single k 1 : Fin n → ℕ) 0 (Pi.single k 1) 0
        unfold Poly.zcoeff at hm
        rw [hm, hfact1]
        simp
      · intro μ _ hμk
        rw [MvPolynomial.coeff_C_mul]
        have hm := Poly.zcoeff_zmono μ (0 : Fin n → ℕ) (Pi.single k 1) 0
        unfold Poly.zcoeff at hm
        rw [hm]
        simp [hμk]
      · intro hnot
        exact absurd hmem_ek hnot
    have hsm_r : SmoothNear (cplx S.r) w := ⟨S.U₀, S.isOpen_U₀, hK_sub_U₀ hw_mem, hr_cplx⟩
    have hdz_r : wirt (Pi.single k 1) 0 (cplx S.r) w = dz k (cplx S.r) w := by
      have h1 := Catlin.dz_wirt k 0 0 hsm_r
      simpa using h1.symm
    rw [hfact1, midxFact_zero, hzcoeff_Ph, hdz_r]
    simp
  -- Step 6: Pure and mixed Wirtinger jet identities along local holomorphic g with g(0) = w
  have step6 : ∀ w ∈ K_ball, ∀ g : Cn q → Cn n,
      (∃ V : Set (Cn q), IsOpen V ∧ (0 : Cn q) ∈ V ∧ DifferentiableOn ℂ g V) →
      g 0 = w →
      (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.K →
        wirt α 0 (fun x => J w (g x)) 0 = wirt α 0 (fun x => hw w (g x)) 0) ∧
      (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
        midxAbs α + midxAbs β ≤ 2 * S.K →
        wirt α β (fun x => J w (g x)) 0 =
          hermInner (Cn.mk fun j => wirt α 0 (fun x => Fw w (g x) j) 0)
            (Cn.mk fun j => wirt β 0 (fun x => Fw w (g x) j) 0) -
          hermInner (Cn.mk fun j => wirt α 0 (fun x => Gw w (g x) j) 0)
            (Cn.mk fun j => wirt β 0 (fun x => Gw w (g x) j) 0)) := by
    intro w hw_mem g ⟨V, hV, h0V, hg⟩ hg0
    have hhg_hol : DifferentiableOn ℂ (fun x => hw w (g x)) V :=
      ((step2 w hw_mem).1.differentiable_toFn.differentiableOn).comp hg (Set.mapsTo_univ _ _)
    have hFg_hol : ∀ j : Fin d_K, DifferentiableOn ℂ (fun x => Fw w (g x) j) V := fun j =>
      (((step4 w hw_mem).1 j).1.differentiable_toFn.differentiableOn).comp hg (Set.mapsTo_univ _ _)
    have hGg_hol : ∀ j : Fin d_K, DifferentiableOn ℂ (fun x => Gw w (g x) j) V := fun j =>
      (((step4 w hw_mem).2.1 j).1.differentiable_toFn.differentiableOn).comp hg
        (Set.mapsTo_univ _ _)
    have sm_c : SmoothNear (fun _ : Cn q => (S.r w : ℂ)) 0 := SmoothNear.const _ 0
    have sm_h : SmoothNear (fun x => hw w (g x)) 0 :=
      ⟨V, hV, h0V, hhg_hol.contDiffOn_real hV le_rfl⟩
    have sm_hbar : SmoothNear (fun x => conj (hw w (g x))) 0 := sm_h.conj
    have sm_F : SmoothNear (fun x => ((‖Fw w (g x)‖ ^ 2 : ℝ) : ℂ)) 0 :=
      smoothNear_normSq_holo hV h0V hFg_hol
    have sm_G : SmoothNear (fun x => ((‖Gw w (g x)‖ ^ 2 : ℝ) : ℂ)) 0 :=
      smoothNear_normSq_holo hV h0V hGg_hol
    have hJ_fn : (fun x => J w (g x)) =
        ((((fun _ : Cn q => (S.r w : ℂ)) + fun x => hw w (g x)) +
            fun x => conj (hw w (g x))) +
          fun x => ((‖Fw w (g x)‖ ^ 2 : ℝ) : ℂ)) -
        fun x => ((‖Gw w (g x)‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      rw [(step4 w hw_mem).2.2 (g x)]
      have hre : ((2 * (hw w (g x)).re : ℝ) : ℂ) = hw w (g x) + conj (hw w (g x)) := by
        (apply Complex.ext <;> simp); ring
      simp only [Pi.add_apply, Pi.sub_apply]
      push_cast at hre ⊢
      linear_combination hre
    have hirt_split : ∀ α β : Fin q → ℕ,
        wirt α β (fun x => J w (g x)) 0 =
          wirt α β (fun _ => (S.r w : ℂ)) 0 +
          wirt α β (fun x => hw w (g x)) 0 +
          wirt α β (fun x => conj (hw w (g x))) 0 +
          wirt α β (fun x => ((‖Fw w (g x)‖ ^ 2 : ℝ) : ℂ)) 0 -
          wirt α β (fun x => ((‖Gw w (g x)‖ ^ 2 : ℝ) : ℂ)) 0 := by
      intro α β
      rw [hJ_fn,
        Catlin.wirt_sub α β (((sm_c.add sm_h).add sm_hbar).add sm_F) sm_G,
        Catlin.wirt_add α β ((sm_c.add sm_h).add sm_hbar) sm_F,
        Catlin.wirt_add α β (sm_c.add sm_h) sm_hbar,
        Catlin.wirt_add α β sm_c sm_h]
    refine ⟨?_, ?_⟩
    · intro α hα _
      rw [hirt_split α 0,
        wirt_const_zero_of_pos (by omega) (S.r w : ℂ),
        wirt_conj_holo_eq_zero hV h0V hhg_hol hα 0,
        wirt_normSq_holo hV h0V hFg_hol α 0,
        wirt_normSq_holo hV h0V hGg_hol α 0]
      have hF0 : (∑ j : Fin d_K,
          wirt α 0 (fun x => Fw w (g x) j) 0 * conj (wirt 0 0 (fun x => Fw w (g x) j) 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj0 : Fw w (g 0) j = 0 := by
          rw [hg0, (step5 w hw_mem).2.1]; rfl
        simp [hj0]
      have hG0 : (∑ j : Fin d_K,
          wirt α 0 (fun x => Gw w (g x) j) 0 * conj (wirt 0 0 (fun x => Gw w (g x) j) 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj0 : Gw w (g 0) j = 0 := by
          rw [hg0, (step5 w hw_mem).2.2.1]; rfl
        simp [hj0]
      rw [hF0, hG0]
      ring
    · intro α β hα hβ _
      have hβ_ne : β ≠ 0 := midxAbs_pos_iff_ne_zero.mp hβ
      rw [hirt_split α β,
        wirt_const_zero_of_pos (by omega) (S.r w : ℂ),
        wirt_eq_zero_of_dzbar_ne_zero hV hhg_hol hβ_ne h0V,
        wirt_conj_holo_eq_zero hV h0V hhg_hol hα β,
        wirt_normSq_holo hV h0V hFg_hol α β,
        wirt_normSq_holo hV h0V hGg_hol α β]
      unfold hermInner
      simp only
      ring
  -- Step 7: Continuity of polynomial coefficients of h_w, F_w, G_w on closedBall 0 ρ_D
  have step7 :
      (∀ α β : Fin n → ℕ, ContinuousOn (fun w => Poly.zcoeff (h w) α β) K_ball) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ), ContinuousOn (fun w => Poly.zcoeff (F w j) α β) K_ball) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ), ContinuousOn (fun w => Poly.zcoeff (G w j) α β) K_ball) := by
    have hc_h : CoeffContOn h K_ball := by
      refine coeffContOn_sum holSet fun μ _ => ?_
      have hw_cont : ContinuousOn (fun w => wirt μ 0 (cplx S.r) w / (midxFact μ : ℂ)) K_ball := by
        simp only [div_eq_mul_inv]
        exact ((wirt_contDiffOn_top hr_cplx S.isOpen_U₀).continuousOn.mono hK_sub_U₀).mul
          continuousOn_const
      exact (coeffContOn_C hw_cont).mul (coeffContOn_shiftedMono K_ball μ)
    have hc_F : ∀ j : Fin d_K, CoeffContOn (fun w => F w j) K_ball := fun j =>
      coeffContOn_sum Finset.univ fun k _ =>
        (coeffContOn_C (hS_cont j k)).mul (coeffContOn_shiftedMono K_ball (μOf k))
    have hc_G : ∀ j : Fin d_K, CoeffContOn (fun w => G w j) K_ball := fun j =>
      (coeffContOn_const (MvPolynomial.C (Real.sqrt L_K : ℂ)) K_ball).mul
        (coeffContOn_shiftedMono K_ball (μOf j))
    exact ⟨fun α β => hc_h.zcoeff α β,
      fun j α β => (hc_F j).zcoeff α β,
      fun j α β => (hc_G j).zcoeff α β⟩
  refine ⟨ρ_D, C_D, L_K, h, F, G, ?_⟩
  refine ⟨hρ_D, hC_D, hL_K, ?_, step7.1, step7.2.1, step7.2.2⟩
  intro w hw_mem
  exact ⟨(step2 w hw_mem).1, (step2 w hw_mem).2.1,
    (step4 w hw_mem).1, (step4 w hw_mem).2.1, (step4 w hw_mem).2.2,
    hrem w hw_mem,
    (step5 w hw_mem).1, (step5 w hw_mem).2.1, (step5 w hw_mem).2.2.1, (step5 w hw_mem).2.2.2,
    step6 w hw_mem⟩

end Catlin.C87.W6
