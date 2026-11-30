import Catlin.C87.W7bb.CTnorm
import Catlin.C87.W7bb.AdmissibleMap
import Catlin.C87.W7bb.Shear
import Catlin.Cited.FaaDiBruno

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87 Catlin.Standard.Calculus

namespace Catlin.C87.W7b

private noncomputable def nlCoeff {n : ℕ} (k : Fin n) (hfn : Cn n → ℝ) (γ : Fin n → ℕ) : ℂ :=
  wirt γ (unitMidx k) (cplx hfn) 0 / (midxFact γ : ℂ)

private noncomputable def nlStepPoly {n : ℕ} (k : Fin n) (μ : ℕ) (hfn : Cn n → ℝ) :
    Poly (Fin n) :=
  ∑ γ ∈ (midxEq (Fin n) μ).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0),
    MvPolynomial.C (nlCoeff k hfn γ) * Poly.zmono γ 0

private noncomputable def nlState {n : ℕ} (k : Fin n) (f : Cn n → ℝ) (c : ℝ) :
    ℕ → (Cn n → ℝ) × Poly (Fin n)
  | 0 => (f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0, 0)
  | μ + 1 =>
    let prev := nlState k f c μ
    let C_next := nlStepPoly k (μ + 1) prev.1
    (prev.1 ∘ coordShear k 1 (fun z => -Poly.toFn C_next z), prev.2 + C_next)

private theorem nlState_comp_step {n : ℕ} (k : Fin n) (f : Cn n → ℝ) (c : ℝ) (μ : ℕ) :
    (nlState k f c (μ + 1)).1 =
      (nlState k f c μ).1 ∘
        coordShear k 1 (fun z => -Poly.toFn (nlStepPoly k (μ + 1) (nlState k f c μ).1) z) :=
  rfl

private noncomputable def nlKAM (A M : ℝ) : ℝ :=
  max 1 (max (Real.sqrt (max A 0)) (Real.sqrt (max M 0)))

private noncomputable def nlGenBoundRec (n T : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, A, M =>
      (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * max M 1 * nlKAM A M ^ T
  | μ + 1, A, M =>
      (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * nlGenBoundRec n T μ A M *
        (1 + nlGenBoundRec n T μ A M) ^ T

private noncomputable def nlEtaBoundRec (n T : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 2
  | μ + 1, M =>
      nlEtaBoundRec n T μ M *
        (1 + (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * nlGenBoundRec n T μ 2 M *
          (1 + nlGenBoundRec n T μ 2 M) ^ T)

private noncomputable def nlPolyConst (n T : ℕ) : ℝ :=
  (T : ℝ) * ((midxLe (Fin n) T).card : ℝ) * ((T.factorial : ℝ) * (8 : ℝ) ^ T)

private noncomputable def nlCGen (n T : ℕ) (A M : ℝ) : ℝ :=
  2 * (8 * nlKAM A M + nlKAM A M * nlPolyConst n T * nlGenBoundRec n T (T - 1) A M)

private noncomputable def nlCEta (n T : ℕ) (M : ℝ) : ℝ :=
  16 + 2 * nlPolyConst n T * nlEtaBoundRec n T (T - 1) M

private theorem nlKAM_ge_one (A M : ℝ) : 1 ≤ nlKAM A M :=
  le_max_left _ _

private theorem nlGenBoundRec_ge_one (n T : ℕ) :
    ∀ (μ : ℕ) (A M : ℝ), 1 ≤ nlGenBoundRec n T μ A M
  | 0, A, M => by
      have hb : (1 : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
        exact_mod_cast Catlin.Cited.one_le_faaDiBrunoBound n T
      have h1 : (1 : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
      have h3 : (1 : ℝ) ≤ nlKAM A M ^ T := one_le_pow₀ (nlKAM_ge_one A M)
      unfold nlGenBoundRec
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  | μ + 1, A, M => by
      have ih := nlGenBoundRec_ge_one n T μ A M
      have hb : (1 : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
        exact_mod_cast Catlin.Cited.one_le_faaDiBrunoBound n T
      have h1 : (1 : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 := by nlinarith
      have h3 : (1 : ℝ) ≤ (1 + nlGenBoundRec n T μ A M) ^ T :=
        one_le_pow₀ (by linarith)
      unfold nlGenBoundRec
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 ih) h3

private theorem nlGenBoundRec_mono (n T : ℕ) {μ₁ μ₂ : ℕ} (h : μ₁ ≤ μ₂) (A M : ℝ) :
    nlGenBoundRec n T μ₁ A M ≤ nlGenBoundRec n T μ₂ A M := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      refine ih.trans ?_
      have hrec := nlGenBoundRec_ge_one n T m A M
      have hb : (1 : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
        exact_mod_cast Catlin.Cited.one_le_faaDiBrunoBound n T
      have h1 : (1 : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 := by nlinarith
      have h3 : (1 : ℝ) ≤ (1 + nlGenBoundRec n T m A M) ^ T := one_le_pow₀ (by linarith)
      calc nlGenBoundRec n T m A M
          = 1 * nlGenBoundRec n T m A M * 1 := by ring
        _ ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * nlGenBoundRec n T m A M *
              (1 + nlGenBoundRec n T m A M) ^ T := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (by linarith)) h3 zero_le_one ?_
            exact mul_nonneg (by positivity) (by linarith)
        _ = nlGenBoundRec n T (m + 1) A M := rfl

private theorem nlEtaBoundRec_pos (n T : ℕ) :
    ∀ (μ : ℕ) (M : ℝ), 0 < nlEtaBoundRec n T μ M
  | 0, _ => by unfold nlEtaBoundRec; norm_num
  | μ + 1, M => by
      have ih := nlEtaBoundRec_pos n T μ M
      have hg := nlGenBoundRec_ge_one n T μ 2 M
      have hfac : 0 < 1 + (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 *
          nlGenBoundRec n T μ 2 M * (1 + nlGenBoundRec n T μ 2 M) ^ T := by positivity
      unfold nlEtaBoundRec
      exact mul_pos ih hfac

private theorem nlEtaBoundRec_mono (n T : ℕ) {μ₁ μ₂ : ℕ} (h : μ₁ ≤ μ₂) (M : ℝ) :
    nlEtaBoundRec n T μ₁ M ≤ nlEtaBoundRec n T μ₂ M := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      refine ih.trans ?_
      have hp := nlEtaBoundRec_pos n T m M
      have hg := nlGenBoundRec_ge_one n T m 2 M
      have hfac : 1 ≤ 1 + (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 *
          nlGenBoundRec n T m 2 M * (1 + nlGenBoundRec n T m 2 M) ^ T := by
        have : 0 ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 *
            nlGenBoundRec n T m 2 M * (1 + nlGenBoundRec n T m 2 M) ^ T := by positivity
        linarith
      exact (le_mul_of_one_le_right hp.le hfac).trans_eq rfl

private theorem nlPolyConst_nonneg (n T : ℕ) : 0 ≤ nlPolyConst n T := by
  unfold nlPolyConst
  positivity

private theorem dz_dzbar_cplx_real {n : ℕ} {f : Cn n → ℝ} (hf : ContDiffAt ℝ 2 f 0) (k : Fin n) :
    dz k (dzbar k (cplx f)) 0 = ((dz k (dzbar k (cplx f)) 0).re : ℂ) := by
  have hfc : ContDiffAt ℝ 2 (cplx f) 0 := Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hf
  have hconj_fn : (fun y : Cn n => conj (dzbar k (cplx f) y)) = dz k (cplx f) := by
    funext y
    rw [conj_dzbar]
    congr 1
    funext w
    exact Complex.conj_ofReal (f w)
  have hconj : conj (dz k (dzbar k (cplx f)) 0) = dz k (dzbar k (cplx f)) 0 := by
    rw [conj_dz, hconj_fn, dz_dzbar_comm hfc k k]
  have him : (dz k (dzbar k (cplx f)) 0).im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl (by simp [him])

private theorem norm_wirt_le_fullCTnormScalar {n T : ℕ} {g : Cn n → ℂ} {α β : Fin n → ℕ}
    (hord : midxAbs α + midxAbs β ≤ T) :
    ‖wirt α β g 0‖ ≤ fullCTnormScalar T {0} g := by
  have hmem : (α, β) ∈ biMidxLe n T := mem_biMidxLe.mpr hord
  have hsup := Finset.le_sup (f := fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
    Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 g z‖) '' ({0} : Set (Cn n))))) hmem
  have hcoe : (Real.toNNReal (sSup ((fun z => ‖wirt α β g z‖) '' ({0} : Set (Cn n)))) : ℝ) ≤
      fullCTnormScalar T {0} g := by
    exact_mod_cast hsup
  rw [Set.image_singleton, csSup_singleton, Real.coe_toNNReal _ (norm_nonneg _)] at hcoe
  exact hcoe

private theorem pderiv_smul_complex {n : ℕ} (v : Fin n ⊕ Fin n) (c : ℂ) (q : Poly (Fin n)) :
    MvPolynomial.pderiv v (c • q) = c • MvPolynomial.pderiv v q := by
  simp [MvPolynomial.smul_eq_C_mul, (MvPolynomial.pderiv v).leibniz]

private theorem iterate_pderivZ_zmono {n : ℕ} (j : Fin n) (m : ℕ) (α β : Fin n → ℕ) :
    (MvPolynomial.pderiv (Sum.inl j))^[m] (Poly.zmono α β : Poly (Fin n)) =
      (Nat.descFactorial (α j) m : ℂ) • Poly.zmono (α - Pi.single j m) β := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pderiv_smul_complex, Poly.pderivZ_zmono, smul_smul]
      have hsub : α - Pi.single j m - Pi.single j 1 = α - Pi.single j (m + 1) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [hij]
      have hcoeff : ((α - (Pi.single j m : Fin n → ℕ)) j : ℂ) * (Nat.descFactorial (α j) m : ℂ) =
          (Nat.descFactorial (α j) (m + 1) : ℂ) := by
        rw [Pi.sub_apply, Pi.single_eq_same]
        norm_cast
      rw [hsub, mul_comm (Nat.descFactorial (α j) m : ℂ), hcoeff]

private theorem wirtPoly_zmono_hol {n : ℕ} (ν γ : Fin n → ℕ) :
    Poly.wirtPoly ν 0 (Poly.zmono γ 0 : Poly (Fin n)) =
      (∏ j : Fin n, (Nat.descFactorial (γ j) (ν j) : ℂ)) • Poly.zmono (γ - ν) 0 := by
  have hzero : ∀ (l : _root_.List (Fin n)) (p : Poly (Fin n)),
      l.foldr (fun j q => (MvPolynomial.pderiv (Sum.inr j))^[(0 : Fin n → ℕ) j] q) p = p := by
    intro l p
    induction l with
    | nil => rfl
    | cons a l ih => rw [_root_.List.foldr_cons, ih]; rfl
  have hfold : ∀ (l : _root_.List (Fin n)), l.Nodup →
      l.foldr (fun j q => (MvPolynomial.pderiv (Sum.inl j))^[ν j] q) (Poly.zmono γ 0 : Poly (Fin n)) =
        (l.map fun j => (Nat.descFactorial (γ j) (ν j) : ℂ)).prod •
          Poly.zmono (fun i => if i ∈ l then γ i - ν i else γ i) 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [_root_.List.nodup_cons] at hl
        rw [_root_.List.foldr_cons, ih hl.2]
        have him : ∀ (m : ℕ) (q : Poly (Fin n)) (c : ℂ),
            (MvPolynomial.pderiv (Sum.inl a))^[m] (c • q) =
              c • (MvPolynomial.pderiv (Sum.inl a))^[m] q := by
          intro m q c
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm, pderiv_smul_complex]
        rw [him, iterate_pderivZ_zmono, smul_smul, _root_.List.map_cons, _root_.List.prod_cons]
        have ha : (if a ∈ l then γ a - ν a else γ a) = γ a := by simp [hl.1]
        rw [ha]
        congr 1
        · exact mul_comm _ _
        · congr 1
          funext i
          by_cases hia : i = a
          · subst hia; simp [hl.1]
          · simp [hia]
  unfold Poly.wirtPoly
  rw [hzero, hfold _ (_root_.List.nodup_finRange n)]
  have hprod : ((_root_.List.finRange n).map fun j => (Nat.descFactorial (γ j) (ν j) : ℂ)).prod =
      ∏ j : Fin n, (Nat.descFactorial (γ j) (ν j) : ℂ) :=
    (Fin.prod_univ_def _).symm
  have hexp : (fun i : Fin n => if i ∈ _root_.List.finRange n then γ i - ν i else γ i) = γ - ν := by
    funext i; simp [_root_.List.mem_finRange]
  rw [hprod, hexp]

private theorem midxFact_le_factorial_midxAbs {n : ℕ} (γ : Fin n → ℕ) :
    midxFact γ ≤ (midxAbs γ).factorial := by
  have hprod : ∀ (s : Finset (Fin n)), (∏ i ∈ s, (γ i).factorial) ≤ (∑ i ∈ s, γ i).factorial := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have h1 : (γ a).factorial * ∏ i ∈ s, (γ i).factorial ≤
            (γ a).factorial * (∑ i ∈ s, γ i).factorial :=
          Nat.mul_le_mul_left _ ih
        have h2 : (γ a).factorial * (∑ i ∈ s, γ i).factorial ≤
            (γ a + ∑ i ∈ s, γ i).factorial := by
          have hch := Nat.choose_mul_factorial_mul_factorial (by omega : γ a ≤ γ a + ∑ i ∈ s, γ i)
          have hsub : γ a + ∑ i ∈ s, γ i - γ a = ∑ i ∈ s, γ i := by omega
          rw [hsub] at hch
          have hpos0 : 0 < (γ a + ∑ i ∈ s, γ i).choose (γ a) := Nat.choose_pos (by omega)
          have hpos : 1 ≤ (γ a + ∑ i ∈ s, γ i).choose (γ a) := hpos0
          calc (γ a).factorial * (∑ i ∈ s, γ i).factorial
              = 1 * ((γ a).factorial * (∑ i ∈ s, γ i).factorial) := by ring
            _ ≤ (γ a + ∑ i ∈ s, γ i).choose (γ a) * ((γ a).factorial * (∑ i ∈ s, γ i).factorial) :=
                Nat.mul_le_mul_right _ hpos
            _ = (γ a + ∑ i ∈ s, γ i).factorial := by rw [← hch]; ring
        exact h1.trans h2
  exact hprod Finset.univ

private theorem toFn_smul {n : ℕ} (c : ℂ) (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (c • p) z = c * Poly.toFn p z := by
  rw [Poly.toFn, Poly.zeval, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  rfl

private theorem toFn_zmono_hol {n : ℕ} (γ : Fin n → ℕ) (z : Cn n) :
    Poly.toFn (Poly.zmono γ 0 : Poly (Fin n)) z = ∏ j : Fin n, z j ^ γ j := by
  change Poly.zeval (Poly.zmono γ 0) (fun i => z i) = _
  rw [Poly.zeval_mono]
  simp

private theorem norm_wirt_zmono_le_closedPolydiscR {n T : ℕ} {γ ν : Fin n → ℕ}
    (hγ : midxAbs γ ≤ T) {z : Cn n} (hz : z ∈ closedPolydiscR n 8) :
    ‖wirt ν 0 (Poly.toFn (Poly.zmono γ 0)) z‖ ≤ (T.factorial : ℝ) * (8 : ℝ) ^ T := by
  rw [Poly.wirt_toFn, wirtPoly_zmono_hol, toFn_smul, toFn_zmono_hol, norm_mul, norm_prod, norm_prod]
  have hdesc_le : ∏ j : Fin n, ‖(Nat.descFactorial (γ j) (ν j) : ℂ)‖ ≤ (T.factorial : ℝ) := by
    have h1 : ∏ j : Fin n, ‖(Nat.descFactorial (γ j) (ν j) : ℂ)‖ =
        ((∏ j : Fin n, Nat.descFactorial (γ j) (ν j) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp
    rw [h1]
    norm_cast
    calc ∏ j : Fin n, Nat.descFactorial (γ j) (ν j)
        ≤ ∏ j : Fin n, (γ j).factorial := by
          refine Finset.prod_le_prod fun j _ => ?_
          by_cases hle : ν j ≤ γ j
          · have hmul := Nat.factorial_mul_descFactorial hle
            have hpos : 1 ≤ (γ j - ν j).factorial := Nat.factorial_pos _
            calc Nat.descFactorial (γ j) (ν j)
                = 1 * Nat.descFactorial (γ j) (ν j) := by ring
              _ ≤ (γ j - ν j).factorial * Nat.descFactorial (γ j) (ν j) :=
                  Nat.mul_le_mul_right _ hpos
              _ = (γ j).factorial := hmul
          · simp [Nat.descFactorial_of_lt (not_le.mp hle)]
      _ = midxFact γ := rfl
      _ ≤ (midxAbs γ).factorial := midxFact_le_factorial_midxAbs γ
      _ ≤ T.factorial := Nat.factorial_le hγ
  have hpow_le : ∏ j : Fin n, ‖z j ^ (γ j - ν j)‖ ≤ (8 : ℝ) ^ T := by
    calc ∏ j : Fin n, ‖z j ^ (γ j - ν j)‖
        = ∏ j : Fin n, ‖z j‖ ^ (γ j - ν j) :=
          Finset.prod_congr rfl fun j _ => norm_pow _ _
      _ ≤ ∏ j : Fin n, (8 : ℝ) ^ (γ j - ν j) :=
          Finset.prod_le_prod₀ (fun j _ => pow_nonneg (norm_nonneg _) _) fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hz j) _
      _ = (8 : ℝ) ^ (∑ j : Fin n, (γ j - ν j)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ (8 : ℝ) ^ T := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          calc ∑ j : Fin n, (γ j - ν j)
              ≤ ∑ j : Fin n, γ j := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
            _ = midxAbs γ := rfl
            _ ≤ T := hγ
  exact mul_le_mul hdesc_le hpow_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

private theorem wirt_zmono_eq_zero_of_lt {n : ℕ} {γ ν : Fin n → ℕ}
    (h : midxAbs γ < midxAbs ν) (z : Cn n) :
    wirt ν 0 (Poly.toFn (Poly.zmono γ 0)) z = 0 := by
  have hex : ∃ j : Fin n, γ j < ν j := by
    by_contra hnot
    push Not at hnot
    have hle : midxAbs ν ≤ midxAbs γ := Finset.sum_le_sum fun j _ => hnot j
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  rw [Poly.wirt_toFn, wirtPoly_zmono_hol, toFn_smul]
  have hprod : (∏ j : Fin n, (Nat.descFactorial (γ j) (ν j) : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Nat.descFactorial_of_lt hj₀])
  rw [hprod, zero_mul]

private theorem nlStepPoly_holomorphic {n : ℕ} (k : Fin n) (μ : ℕ) (hfn : Cn n → ℝ) :
    (nlStepPoly k μ hfn).IsHolomorphic := by
  intro α β hc
  unfold nlStepPoly at hc
  rw [Poly.zcoeff, MvPolynomial.coeff_sum] at hc
  obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  change Poly.zcoeff (MvPolynomial.C (nlCoeff k hfn γ) * Poly.zmono γ 0) α β ≠ 0 at hγ
  rw [MvPolynomial.C_mul', Poly.zcoeff_smul, Poly.zcoeff_zmono] at hγ
  by_contra hβ
  exact hγ (by simp [Ne.symm hβ])

private theorem zcoeff_nlStepPoly {n : ℕ} (k : Fin n) (μ : ℕ) (hfn : Cn n → ℝ) (α : Fin n → ℕ) :
    Poly.zcoeff (nlStepPoly k μ hfn) α 0 =
      if midxAbs α = μ ∧ ∀ i : Fin n, i ≤ k → α i = 0 then nlCoeff k hfn α else 0 := by
  unfold nlStepPoly
  rw [Poly.zcoeff, MvPolynomial.coeff_sum]
  have hterm : ∀ γ : Fin n → ℕ,
      (MvPolynomial.C (nlCoeff k hfn γ) * Poly.zmono γ 0).coeff (Poly.biIdx α 0) =
        if γ = α then nlCoeff k hfn γ else 0 := by
    intro γ
    change Poly.zcoeff (MvPolynomial.C (nlCoeff k hfn γ) * Poly.zmono γ 0) α 0 = _
    rw [MvPolynomial.C_mul', Poly.zcoeff_smul, Poly.zcoeff_zmono]
    simp
  simp_rw [hterm]
  split_ifs with h
  · have hmem : α ∈ (midxEq (Fin n) μ).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0) :=
      Finset.mem_filter.mpr ⟨mem_midxEq.mpr h.1, h.2⟩
    rw [Finset.sum_eq_single α]
    · simp
    · intro γ _ hne
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  · refine Finset.sum_eq_zero fun γ hγ => ?_
    have hγ' : midxAbs γ = μ ∧ ∀ i : Fin n, i ≤ k → γ i = 0 := by
      simpa [mem_midxEq] using hγ
    have hne : γ ≠ α := fun heq => h (heq ▸ hγ')
    simp [hne]

private theorem nlStepPoly_tail {n : ℕ} (k : Fin n) (μ : ℕ) (hfn : Cn n → ℝ)
    {z w : Cn n} (hzw : ∀ i : Fin n, k < i → z i = w i) :
    Poly.toFn (nlStepPoly k μ hfn) z = Poly.toFn (nlStepPoly k μ hfn) w := by
  unfold nlStepPoly
  change MvPolynomial.eval (Sum.elim (fun j => z j) fun j => conj (z j)) (∑ γ ∈ _, _) =
    MvPolynomial.eval (Sum.elim (fun j => w j) fun j => conj (w j)) (∑ γ ∈ _, _)
  rw [MvPolynomial.eval_sum, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  change Poly.zeval (MvPolynomial.C (nlCoeff k hfn γ) * Poly.zmono γ 0) (fun j => z j) =
    Poly.zeval (MvPolynomial.C (nlCoeff k hfn γ) * Poly.zmono γ 0) (fun j => w j)
  have hz_mono : Poly.zeval (Poly.zmono γ 0) (fun j => z j) = ∏ j : Fin n, z j ^ γ j :=
    toFn_zmono_hol γ z
  have hw_mono : Poly.zeval (Poly.zmono γ 0) (fun j => w j) = ∏ j : Fin n, w j ^ γ j :=
    toFn_zmono_hol γ w
  rw [Poly.zeval_mul, Poly.zeval_mul, Poly.zeval_C, Poly.zeval_C, hz_mono, hw_mono]
  have hγk : ∀ i : Fin n, i ≤ k → γ i = 0 := (Finset.mem_filter.mp hγ).2
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hik : k < i
  · rw [hzw i hik]
  · simp [hγk i (not_lt.mp hik)]

private theorem wirt_nlStepPoly_zero {n : ℕ} (k : Fin n) (μ : ℕ) (hfn : Cn n → ℝ)
    {α : Fin n → ℕ} (hα : ∀ i : Fin n, i ≤ k → α i = 0) :
    wirt α 0 (Poly.toFn (nlStepPoly k μ hfn)) 0 =
      if midxAbs α = μ then wirt α (unitMidx k) (cplx hfn) 0 else 0 := by
  rw [Poly.wirt_toFn_zero, zcoeff_nlStepPoly, midxFact_zero, Nat.cast_one, mul_one]
  split_ifs with h1 h2 h2
  · unfold nlCoeff
    have hne : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
    rw [div_mul_cancel₀ _ hne]
  · exact absurd h1.1 h2
  · exact absurd ⟨h2, hα⟩ h1
  · simp

private theorem wirt_coord_zero {n : ℕ} (ν : Fin n → ℕ) (r : Fin n) :
    wirt ν 0 (fun y : Cn n => y r) 0 = if ν = unitMidx r then 1 else 0 := by
  have hcoord : (fun y : Cn n => y r) = Poly.toFn (Poly.zmono (unitMidx r) 0) := by
    funext y
    rw [toFn_zmono_hol]
    symm
    exact (Finset.prod_eq_single r
      (fun i _ hir => by simp [unitMidx_ne hir])
      (fun hr => absurd (Finset.mem_univ r) hr)).trans (by simp [unitMidx])
  rw [hcoord, Poly.wirt_toFn_zero, Poly.zcoeff_zmono]
  by_cases h : unitMidx r = ν
  · subst h
    simp [midxFact_unitMidx]
  · simp [h, Ne.symm h]

private theorem midx_mem_le_sum {n : ℕ} {μ : Fin n → ℕ} :
    ∀ {L : _root_.List (Fin n → ℕ)}, μ ∈ L → ∀ i : Fin n, μ i ≤ L.sum i
  | [], h, _ => nomatch h
  | a :: tail, h, i => by
      rw [_root_.List.mem_cons] at h
      simp only [_root_.List.sum_cons, Pi.add_apply]
      rcases h with rfl | htail
      · exact Nat.le_add_right _ _
      · exact (midx_mem_le_sum htail i).trans (Nat.le_add_left _ _)

private theorem midxAbs_list_sum {n : ℕ} :
    ∀ L : _root_.List (Fin n → ℕ), midxAbs L.sum = (L.map midxAbs).sum
  | [] => by simp [midxAbs]
  | a :: l => by
      simp only [_root_.List.sum_cons, _root_.List.map_cons]
      have hadd : midxAbs (a + l.sum) = midxAbs a + midxAbs l.sum := by
        simp [midxAbs, Finset.sum_add_distrib]
      rw [hadd, midxAbs_list_sum l]

private theorem list_val_lt_sum_of_length_ge_two {α : Type*} (f : α → ℕ) :
    ∀ {L : _root_.List α}, (∀ a ∈ L, 1 ≤ f a) → 2 ≤ L.length → ∀ a ∈ L, f a < (L.map f).sum
  | [], _, h, _, _ => by simp at h
  | [x], _, h, _, _ => by simp at h
  | x :: y :: tail, hf, _, a, ha => by
      simp only [_root_.List.map_cons, _root_.List.sum_cons]
      have hx : 1 ≤ f x := hf x _root_.List.mem_cons_self
      have hy : 1 ≤ f y := hf y (_root_.List.mem_cons_of_mem _ _root_.List.mem_cons_self)
      rcases _root_.List.mem_cons.mp ha with rfl | ha'
      · omega
      · have hle : f a ≤ f y + (tail.map f).sum := by
          rcases _root_.List.mem_cons.mp ha' with rfl | ha''
          · exact Nat.le_add_right _ _
          · exact le_trans (_root_.List.le_sum_of_mem (_root_.List.mem_map.mpr ⟨a, ha'', rfl⟩))
              (Nat.le_add_left _ _)
        omega

private theorem antiProd_unitMidx {n : ℕ} {α₀ : Fin n → ℕ} (k : Fin n)
    {t : Catlin.Cited.FaaDiBrunoTerm n n}
    (ht : t ∈ Catlin.Cited.faaTerms n n α₀ (unitMidx k))
    (K : Cn n → Cn n) :
    (∃ r : Fin n, t.antiBlocks = [(unitMidx k, r)] ∧ t.β = unitMidx r ∧
      t.antiProd K 0 = conj (dz k (fun y => K y r) 0)) ∧
    ((∀ r : Fin n, dz k (fun y => K y r) 0 = if r = k then 1 else 0) →
      t.antiProd K 0 = if t.β = unitMidx k then 1 else 0) := by
  have hm_ne : (unitMidx k : Fin n → ℕ) ≠ 0 := fun h0 => by
    have := congrFun h0 k
    simp [unitMidx] at this
  have hβ_bounds := Catlin.Cited.faaTerms_midxAbs_β ht
  have hβ_len : t.antiBlocks.length = 1 := by
    have hle1 : midxAbs t.β ≤ 1 := by simpa [midxAbs_unitMidx] using hβ_bounds.1
    have hge1 : 1 ≤ midxAbs t.β := hβ_bounds.2 hm_ne
    rw [← t.midxAbs_β]
    omega
  obtain ⟨c, hc_eq⟩ := _root_.List.length_eq_one_iff.mp hβ_len
  have hsum_anti := Catlin.Cited.faaTerms_antiBlocks_sum ht
  rw [hc_eq, _root_.List.map_singleton, _root_.List.sum_singleton] at hsum_anti
  have hc1 : c.1 = unitMidx k := hsum_anti
  have htβ : t.β = unitMidx c.2 := by
    funext s
    rw [t.β_apply s, hc_eq]
    simp [unitMidx, Pi.single_apply, eq_comm]
  have hprod : t.antiProd K 0 = conj (dz k (fun y => K y c.2) 0) := by
    rw [show t.antiProd K 0 = conj (wirt (Pi.single k 1) 0 (fun y => K y c.2) 0) from by
      change Catlin.Standard.Holomorphic.antiProdK K t.antiBlocks 0 = _
      rw [hc_eq, Catlin.Standard.Holomorphic.antiProdK_cons,
        Catlin.Standard.Holomorphic.antiProdK_nil, mul_one, hc1]; rfl]
    rw [Catlin.Standard.Holomorphic.wirt_single_left k]
  refine ⟨⟨c.2, by rw [hc_eq, ← hc1], htβ, hprod⟩, fun hK => ?_⟩
  rw [hprod, hK c.2, htβ]
  by_cases hck : c.2 = k
  · subst hck; simp
  · have hne : unitMidx c.2 ≠ unitMidx k := fun h => hck (by
      have := congrFun h c.2
      simp [unitMidx, hck] at this)
    simp [hck, hne]

private theorem norm_list_prod_le_special {α : Type*} (b₀ : α) (C_sp C_gen : ℝ)
    (hsp : 0 ≤ C_sp) (hgen : 1 ≤ C_gen) (f : α → ℂ) :
    ∀ {L : _root_.List α}, b₀ ∈ L → ‖f b₀‖ ≤ C_sp → (∀ b ∈ L, ‖f b‖ ≤ C_gen) →
      ‖(L.map f).prod‖ ≤ C_sp * C_gen ^ L.length
  | [], hb, _, _ => by simp at hb
  | a :: tail, hb, hfb₀, hall => by
      simp only [_root_.List.map_cons, _root_.List.prod_cons, _root_.List.length_cons, norm_mul]
      have hgen_nn : 0 ≤ C_gen := zero_le_one.trans hgen
      rcases _root_.List.mem_cons.mp hb with rfl | htail
      · have htail_le : ‖(tail.map f).prod‖ ≤ C_gen ^ tail.length := by
          calc ‖(tail.map f).prod‖
              ≤ (tail.map fun _ => C_gen).prod :=
                Catlin.Standard.Holomorphic.FaaDiBrunoTerm.norm_list_prod_le tail f (fun _ => C_gen)
                  fun b hb => hall b (_root_.List.mem_cons_of_mem _ hb)
            _ = C_gen ^ tail.length := by simp
        calc ‖f b₀‖ * ‖(tail.map f).prod‖
            ≤ C_sp * C_gen ^ tail.length :=
              mul_le_mul hfb₀ htail_le (norm_nonneg _) hsp
          _ ≤ C_sp * C_gen ^ (tail.length + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgen (Nat.le_succ _)) hsp
      · have ih := norm_list_prod_le_special b₀ C_sp C_gen hsp hgen f htail hfb₀
          fun b hb => hall b (_root_.List.mem_cons_of_mem _ hb)
        have ha : ‖f a‖ ≤ C_gen := hall a _root_.List.mem_cons_self
        calc ‖f a‖ * ‖(tail.map f).prod‖
            ≤ C_gen * (C_sp * C_gen ^ tail.length) :=
              mul_le_mul ha ih (norm_nonneg _) hgen_nn
          _ = C_sp * C_gen ^ (tail.length + 1) := by rw [pow_succ']; ring

private theorem poly_toFn_add {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p + q) z = Poly.toFn p z + Poly.toFn q z :=
  Poly.zeval_add p q (fun i => z i)

private theorem poly_toFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) (P : ι → Poly (Fin n))
    (z : Cn n) :
    Poly.toFn (∑ i ∈ s, P i) z = ∑ i ∈ s, Poly.toFn (P i) z := by
  classical
  induction s using Finset.induction with
  | empty => simp [Poly.toFn, Poly.zeval]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, poly_toFn_add, ih]

private theorem norm_wirt_nlStepPoly_closedPolydiscR {n T : ℕ} (k : Fin n) (μ : ℕ)
    (hμT : μ ≤ T) (hfn : Cn n → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcoeff : ∀ γ ∈ (midxEq (Fin n) μ).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0),
      ‖nlCoeff k hfn γ‖ ≤ B)
    (ν : Fin n → ℕ) {z : Cn n} (hz : z ∈ closedPolydiscR n 8) :
    ‖wirt ν 0 (Poly.toFn (nlStepPoly k μ hfn)) z‖ ≤
      ((midxLe (Fin n) T).card : ℝ) * B * ((T.factorial : ℝ) * (8 : ℝ) ^ T) := by
  let S := (midxEq (Fin n) μ).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0)
  have hfn_eq : Poly.toFn (nlStepPoly k μ hfn) =
      fun w => ∑ γ ∈ S, nlCoeff k hfn γ * Poly.toFn (Poly.zmono γ 0) w := by
    funext w
    unfold nlStepPoly
    rw [poly_toFn_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul, toFn_smul]
  rw [hfn_eq, wirt_sum_on (k := ∞) ν 0 S (U := Set.univ)
    (fun γ _ => ((contDiff_const.mul (Poly.contDiff_toFn_real (Poly.zmono γ 0))).contDiffOn :
      ContDiffOn ℝ ∞ (fun w => nlCoeff k hfn γ * Poly.toFn (Poly.zmono γ 0) w) Set.univ))
    isOpen_univ (by simp) (Set.mem_univ z)]
  have hterm : ∀ γ ∈ S,
      ‖wirt ν 0 (fun w => nlCoeff k hfn γ * Poly.toFn (Poly.zmono γ 0) w) z‖ ≤
        B * ((T.factorial : ℝ) * (8 : ℝ) ^ T) := by
    intro γ hγ
    have hγT : midxAbs γ ≤ T := (mem_midxEq.mp (Finset.mem_filter.mp hγ).1).le.trans hμT
    have hmul : (fun w : Cn n => nlCoeff k hfn γ * Poly.toFn (Poly.zmono γ 0) w) =
        nlCoeff k hfn γ • Poly.toFn (Poly.zmono γ 0) := rfl
    rw [hmul, wirt_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul (hcoeff γ hγ) (norm_wirt_zmono_le_closedPolydiscR hγT hz)
      (norm_nonneg _) hB
  have hcard : S.card ≤ (midxLe (Fin n) T).card := by
    refine Finset.card_le_card fun γ hγ => ?_
    exact mem_midxLe.mpr ((mem_midxEq.mp (Finset.mem_filter.mp hγ).1).le.trans hμT)
  calc ‖∑ γ ∈ S, wirt ν 0 (fun w => nlCoeff k hfn γ * Poly.toFn (Poly.zmono γ 0) w) z‖
      ≤ ∑ γ ∈ S, ‖wirt ν 0 (fun w => nlCoeff k hfn γ * Poly.toFn (Poly.zmono γ 0) w) z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _γ ∈ S, B * ((T.factorial : ℝ) * (8 : ℝ) ^ T) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (B * ((T.factorial : ℝ) * (8 : ℝ) ^ T)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((midxLe (Fin n) T).card : ℝ) * (B * ((T.factorial : ℝ) * (8 : ℝ) ^ T)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((midxLe (Fin n) T).card : ℝ) * B * ((T.factorial : ℝ) * (8 : ℝ) ^ T) := by ring

private theorem norm_wirt_Hseq_closedPolydiscR {n T : ℕ} (k : Fin n) (f : Cn n → ℝ) (c : ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hH_sum : (nlState k f c (T - 1)).2 =
      ∑ μ ∈ Finset.range (T - 1), nlStepPoly k (μ + 1) (nlState k f c μ).1)
    (hcoeff : ∀ μ ∈ Finset.range (T - 1),
      ∀ γ ∈ (midxEq (Fin n) (μ + 1)).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0),
        ‖nlCoeff k (nlState k f c μ).1 γ‖ ≤ B)
    (ν : Fin n → ℕ) {z : Cn n} (hz : z ∈ closedPolydiscR n 8) :
    ‖wirt ν 0 (Poly.toFn (nlState k f c (T - 1)).2) z‖ ≤ nlPolyConst n T * B := by
  have hfn_eq : Poly.toFn (nlState k f c (T - 1)).2 =
      fun w => ∑ μ ∈ Finset.range (T - 1),
        Poly.toFn (nlStepPoly k (μ + 1) (nlState k f c μ).1) w := by
    funext w
    rw [hH_sum, poly_toFn_sum]
  rw [hfn_eq, wirt_sum_on (k := ∞) ν 0 (Finset.range (T - 1)) (U := Set.univ)
    (fun μ _ => (Poly.contDiff_toFn_real _).contDiffOn) isOpen_univ (by simp) (Set.mem_univ z)]
  have hterm : ∀ μ ∈ Finset.range (T - 1),
      ‖wirt ν 0 (Poly.toFn (nlStepPoly k (μ + 1) (nlState k f c μ).1)) z‖ ≤
        ((midxLe (Fin n) T).card : ℝ) * B * ((T.factorial : ℝ) * (8 : ℝ) ^ T) := by
    intro μ hμ
    have hμT : μ + 1 ≤ T := by
      have := Finset.mem_range.mp hμ
      omega
    exact norm_wirt_nlStepPoly_closedPolydiscR k (μ + 1) hμT _ B hB (hcoeff μ hμ) ν hz
  calc ‖∑ μ ∈ Finset.range (T - 1),
          wirt ν 0 (Poly.toFn (nlStepPoly k (μ + 1) (nlState k f c μ).1)) z‖
      ≤ ∑ μ ∈ Finset.range (T - 1),
          ‖wirt ν 0 (Poly.toFn (nlStepPoly k (μ + 1) (nlState k f c μ).1)) z‖ := norm_sum_le _ _
    _ ≤ ∑ _μ ∈ Finset.range (T - 1),
          ((midxLe (Fin n) T).card : ℝ) * B * ((T.factorial : ℝ) * (8 : ℝ) ^ T) :=
        Finset.sum_le_sum hterm
    _ = ((T - 1 : ℕ) : ℝ) * (((midxLe (Fin n) T).card : ℝ) * B * ((T.factorial : ℝ) * (8 : ℝ) ^ T)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (T : ℝ) * (((midxLe (Fin n) T).card : ℝ) * B * ((T.factorial : ℝ) * (8 : ℝ) ^ T)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.sub_le T 1
    _ = nlPolyConst n T * B := by unfold nlPolyConst; ring

private theorem norm_wirt_linear_coord_closedPolydiscR {n : ℕ} (k : Fin n) (a : ℂ)
    (ν : Fin n → ℕ) {z : Cn n} (hz : z ∈ closedPolydiscR n 8) :
    ‖wirt ν 0 (fun w : Cn n => a * w k) z‖ ≤ 8 * ‖a‖ := by
  have hcoord : (fun w : Cn n => a * w k) = a • Poly.toFn (Poly.zmono (unitMidx k) 0) := by
    funext w
    rw [Pi.smul_apply, smul_eq_mul, toFn_zmono_hol]
    congr 1
    symm
    exact (Finset.prod_eq_single k (fun i _ hik => by simp [unitMidx_ne hik])
      (fun hk => absurd (Finset.mem_univ k) hk)).trans (by simp [unitMidx])
  rw [hcoord, wirt_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
  have hz_le := norm_wirt_zmono_le_closedPolydiscR (T := 1) (γ := unitMidx k) (ν := ν)
    (by simp [midxAbs_unitMidx]) hz
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul] at hz_le
  calc ‖a‖ * ‖wirt ν 0 (Poly.toFn (Poly.zmono (unitMidx k) 0)) z‖
      ≤ ‖a‖ * 8 := mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
    _ = 8 * ‖a‖ := by ring

private theorem norm_wirt_comp_le_faaDiBruno {n T : ℕ}
    {K : Cn n → Cn n} (hK : Differentiable ℂ K) (hK0 : K 0 = 0)
    {hfn : Cn n → ℝ} (hfn_cd : ContDiffAt ℝ (T : ℕ) (cplx hfn) 0)
    {M_f M_K : ℝ} (hMf_nn : 0 ≤ M_f) (hMK_one : 1 ≤ M_K)
    (hMf : ∀ α' β' : Fin n → ℕ, midxAbs α' + midxAbs β' ≤ T → ‖wirt α' β' (cplx hfn) 0‖ ≤ M_f)
    (hMK : ∀ ν : Fin n → ℕ, ∀ r : Fin n, 1 ≤ midxAbs ν → midxAbs ν ≤ T →
      ‖wirt ν 0 (fun y => K y r) 0‖ ≤ M_K)
    {α β : Fin n → ℕ} (hord : midxAbs α + midxAbs β ≤ T) :
    ‖wirt α β (cplx (hfn ∘ K)) 0‖ ≤
      (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * M_f * M_K ^ T := by
  have hcomp : cplx (hfn ∘ K) = cplx hfn ∘ K := rfl
  rw [hcomp, Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
    hK.differentiableOn hK0 hfn_cd hord]
  have hfb := (Catlin.Cited.faaDiBruno isOpen_univ isOpen_univ hK.differentiableOn
    (fun _ _ => Set.mem_univ _)
    (contDiffOn_const : ContDiffOn ℝ (T : ℕ) (fun _ : Cn n => (0 : ℂ)) Set.univ)).1 hord
  obtain ⟨hcard, hmeta⟩ := hfb
  have htri :
      ‖∑ t ∈ Catlin.Cited.faaTerms n n α β,
          (t.coeff : ℂ) * wirt t.α t.β (cplx hfn) 0 * t.holProd K 0 * t.antiProd K 0‖ ≤
        ∑ t ∈ Catlin.Cited.faaTerms n n α β,
          (t.coeff : ℝ) * ‖wirt t.α t.β (cplx hfn) 0‖ * ‖t.holProd K 0‖ * ‖t.antiProd K 0‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
    simp only [norm_mul, Complex.norm_natCast]
  have hterm : ∀ t ∈ Catlin.Cited.faaTerms n n α β,
      (t.coeff : ℝ) * ‖wirt t.α t.β (cplx hfn) 0‖ * ‖t.holProd K 0‖ * ‖t.antiProd K 0‖ ≤
        (Catlin.Cited.faaDiBrunoBound n T : ℝ) * M_f * M_K ^ T := by
    intro t ht
    obtain ⟨_, hcoeff_le, hhol_nz, hanti_nz, hhol_sum, hanti_sum, _, _, hα_le, _, hβ_le, _⟩ :=
      hmeta t ht
    have hcoeffR : (t.coeff : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
      exact_mod_cast hcoeff_le
    have htot : midxAbs t.α + midxAbs t.β ≤ T := (Nat.add_le_add hα_le hβ_le).trans hord
    have hf_le : ‖wirt t.α t.β (cplx hfn) 0‖ ≤ M_f := hMf t.α t.β htot
    have hhol_blk : ∀ b ∈ t.holBlocks, ‖wirt b.1 0 (fun y => K y b.2) 0‖ ≤ M_K := by
      intro b hb
      have hne : b.1 ≠ 0 := hhol_nz b hb
      have hpos : 1 ≤ midxAbs b.1 := by
        by_contra hlt
        have h0 : midxAbs b.1 = 0 := by omega
        apply hne; funext i; exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
      have hmem : b.1 ∈ t.holBlocks.map Prod.fst := _root_.List.mem_map.mpr ⟨b, hb, rfl⟩
      have hle : midxAbs b.1 ≤ midxAbs α :=
        Finset.sum_le_sum fun i _ => by simpa [hhol_sum] using midx_mem_le_sum hmem i
      exact hMK b.1 b.2 hpos (hle.trans (hord.trans' (Nat.le_add_right _ _)))
    have hanti_blk : ∀ c ∈ t.antiBlocks, ‖wirt c.1 0 (fun y => K y c.2) 0‖ ≤ M_K := by
      intro c hc
      have hne : c.1 ≠ 0 := hanti_nz c hc
      have hpos : 1 ≤ midxAbs c.1 := by
        by_contra hlt
        have h0 : midxAbs c.1 = 0 := by omega
        apply hne; funext i; exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
      have hmem : c.1 ∈ t.antiBlocks.map Prod.fst := _root_.List.mem_map.mpr ⟨c, hc, rfl⟩
      have hle : midxAbs c.1 ≤ midxAbs β :=
        Finset.sum_le_sum fun i _ => by simpa [hanti_sum] using midx_mem_le_sum hmem i
      exact hMK c.1 c.2 hpos (hle.trans (hord.trans' (Nat.le_add_left _ _)))
    have hhol_prod := t.norm_holProd_le_pow hhol_blk
    have hanti_prod := t.norm_antiProd_le_pow hanti_blk
    have hMK_nn : 0 ≤ M_K := zero_le_one.trans hMK_one
    have hprod_pow : ‖t.holProd K 0‖ * ‖t.antiProd K 0‖ ≤ M_K ^ T := by
      calc ‖t.holProd K 0‖ * ‖t.antiProd K 0‖
          ≤ M_K ^ t.holBlocks.length * M_K ^ t.antiBlocks.length :=
            mul_le_mul hhol_prod hanti_prod (norm_nonneg _) (pow_nonneg hMK_nn _)
        _ = M_K ^ (t.holBlocks.length + t.antiBlocks.length) := (pow_add _ _ _).symm
        _ ≤ M_K ^ T := by
            refine pow_le_pow_right₀ hMK_one ?_
            rw [← t.midxAbs_α, ← t.midxAbs_β]
            exact htot
    calc (t.coeff : ℝ) * ‖wirt t.α t.β (cplx hfn) 0‖ * ‖t.holProd K 0‖ * ‖t.antiProd K 0‖
        = ((t.coeff : ℝ) * ‖wirt t.α t.β (cplx hfn) 0‖) * (‖t.holProd K 0‖ * ‖t.antiProd K 0‖) := by ring
      _ ≤ ((Catlin.Cited.faaDiBrunoBound n T : ℝ) * M_f) * M_K ^ T :=
          mul_le_mul (mul_le_mul hcoeffR hf_le (norm_nonneg _) (Nat.cast_nonneg _))
            hprod_pow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) hMf_nn)
      _ = (Catlin.Cited.faaDiBrunoBound n T : ℝ) * M_f * M_K ^ T := by ring
  have hsum_le :
      ∑ _t ∈ Catlin.Cited.faaTerms n n α β,
          (Catlin.Cited.faaDiBrunoBound n T : ℝ) * M_f * M_K ^ T ≤
        (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * M_f * M_K ^ T := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : ((Catlin.Cited.faaTerms n n α β).card : ℝ) ≤
        (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by exact_mod_cast hcard
    have hMK_nn : 0 ≤ M_K := zero_le_one.trans hMK_one
    calc ((Catlin.Cited.faaTerms n n α β).card : ℝ) *
          ((Catlin.Cited.faaDiBrunoBound n T : ℝ) * M_f * M_K ^ T)
        ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) *
            ((Catlin.Cited.faaDiBrunoBound n T : ℝ) * M_f * M_K ^ T) :=
          mul_le_mul_of_nonneg_right hcardR (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMf_nn) (pow_nonneg hMK_nn _))
      _ = (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * M_f * M_K ^ T := by ring
  exact htri.trans ((Finset.sum_le_sum hterm).trans hsum_le)

private theorem gen_deriv_bound {n T : ℕ} (hT : 2 ≤ T) {k : Fin n} {f : Cn n → ℝ}
    (hf : ContDiffAt ℝ (T + 1 : ℕ) f 0)
    {c : ℝ} (_hc_pos : 0 < c) (hc_def : c = (dz k (dzbar k (cplx f)) 0).re)
    (hχ0_adm : AdmissibleMap k (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0))
    (hstep2_adm : ∀ μ : ℕ, AdmissibleMap k (coordShear k 1
      (fun z => -Poly.toFn (nlStepPoly k (μ + 1) (nlState k f c μ).1) z)))
    (hcd : ∀ μ : ℕ, μ ≤ T - 1 →
      ContDiffAt ℝ (T + 1 : ℕ) (nlState k f c μ).1 0)
    {A M : ℝ} (hA : 0 < A) (hAc : A⁻¹ ≤ c)
    (hfM : fullCTnormScalar (T + 1) {0} (cplx f) ≤ M) :
    ∀ μ : ℕ, μ ≤ T - 1 →
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T →
        ‖wirt α β (cplx (nlState k f c μ).1) 0‖ ≤
          nlGenBoundRec n T μ A M := by
  have hc_le_M : c ≤ M := by
    have h2 : midxAbs (unitMidx k) + midxAbs (unitMidx k) ≤ T + 1 := by
      simp [midxAbs_unitMidx]; omega
    have hw : wirt (unitMidx k) (unitMidx k) (cplx f) 0 = dz k (dzbar k (cplx f)) 0 := by
      rw [wirt_single_bar_eq, wirt_unitMidx_left]
    have hre : c ≤ ‖dz k (dzbar k (cplx f)) 0‖ := by
      rw [hc_def]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [← hw] at hre
    exact hre.trans ((norm_wirt_le_fullCTnormScalar h2).trans hfM)
  have hc_inv_le : (Real.sqrt c)⁻¹ ≤ nlKAM A M := by
    have hcinv : c⁻¹ ≤ A := inv_le_of_inv_le₀ hA hAc
    rw [← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt (hcinv.trans (le_max_left A 0))).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  intro μ hμ
  induction μ with
  | zero =>
      intro α β hord
      have hf_cd : ContDiffAt ℝ (T : ℕ) (cplx f) 0 :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp 0
          (hf.of_le (by exact_mod_cast Nat.le_succ T))
      have hK_cd : ∀ ν : Fin n → ℕ, ∀ r : Fin n, 1 ≤ midxAbs ν → midxAbs ν ≤ T →
          ‖wirt ν 0 (fun y => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y r) 0‖ ≤ nlKAM A M := by
        intro ν r hν1 _
        by_cases hrk : r = k
        · subst hrk
          have heq : (fun y : Cn n => coordShear r ((Real.sqrt c)⁻¹ : ℂ) 0 y r) =
              ((Real.sqrt c)⁻¹ : ℂ) • (fun y : Cn n => y r) := by
            funext y; simp [coordShear]
          rw [heq, wirt_smul, Pi.smul_apply, smul_eq_mul, norm_mul, wirt_coord_zero]
          have h1 : ‖if ν = unitMidx r then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> norm_num
          have hnorm : ‖((Real.sqrt c)⁻¹ : ℂ)‖ ≤ nlKAM A M := by
            rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c))]
            exact hc_inv_le
          exact (mul_le_mul hnorm h1 (norm_nonneg _) (zero_le_one.trans (nlKAM_ge_one A M))).trans
            (by rw [mul_one])
        · have heq : (fun y : Cn n => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y r) = fun y => y r := by
            funext y; exact coordShear_apply_ne hrk _ _ y
          rw [heq, wirt_coord_zero]
          have h1 : ‖if ν = unitMidx r then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> norm_num
          exact h1.trans (nlKAM_ge_one A M)
      have hMf : ∀ α' β' : Fin n → ℕ, midxAbs α' + midxAbs β' ≤ T →
          ‖wirt α' β' (cplx f) 0‖ ≤ max M 1 := fun α' β' h' =>
        (norm_wirt_le_fullCTnormScalar (h'.trans (Nat.le_succ T))).trans (hfM.trans (le_max_left M 1))
      change ‖wirt α β (cplx (f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0)) 0‖ ≤ nlGenBoundRec n T 0 A M
      exact norm_wirt_comp_le_faaDiBruno hχ0_adm.differentiable hχ0_adm.map_zero hf_cd
        (zero_le_one.trans (le_max_right M 1)) (nlKAM_ge_one A M) hMf hK_cd hord
  | succ μ ih =>
      intro α β hord
      have ih' := ih (Nat.le_of_succ_le hμ)
      have hμ_cd : ContDiffAt ℝ (T : ℕ) (cplx (nlState k f c μ).1) 0 :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp 0
          ((hcd μ (Nat.le_of_succ_le hμ)).of_le (by exact_mod_cast Nat.le_succ T))
      set C_next := nlStepPoly k (μ + 1) (nlState k f c μ).1
      set χ_next := coordShear k 1 (fun z => -Poly.toFn C_next z)
      have hadm := hstep2_adm μ
      have hK_cd : ∀ ν : Fin n → ℕ, ∀ r : Fin n, 1 ≤ midxAbs ν → midxAbs ν ≤ T →
          ‖wirt ν 0 (fun y => χ_next y r) 0‖ ≤ 1 + nlGenBoundRec n T μ A M := by
        intro ν r hν1 _
        by_cases hrk : r = k
        · subst hrk
          have heq : (fun y : Cn n => χ_next y r) = (fun y => y r) - Poly.toFn C_next := by
            funext y; simp [χ_next, coordShear, sub_eq_add_neg]
          have hsm1 : SmoothNear (fun y : Cn n => y r) 0 :=
            SmoothNear.of_contDiff
              ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff 0
          have hsm2 : SmoothNear (Poly.toFn C_next) 0 := Poly.smoothNear_toFn C_next 0
          rw [heq, wirt_sub ν 0 hsm1 hsm2]
          have hy_le : ‖wirt ν 0 (fun y : Cn n => y r) 0‖ ≤ 1 := by
            rw [wirt_coord_zero]; split_ifs <;> norm_num
          have hC_le : ‖wirt ν 0 (Poly.toFn C_next) 0‖ ≤ nlGenBoundRec n T μ A M := by
            rw [Poly.wirt_toFn_zero, zcoeff_nlStepPoly, midxFact_zero, Nat.cast_one, mul_one]
            split_ifs with hcond
            · unfold nlCoeff
              have hord_ν : midxAbs ν + midxAbs (unitMidx r) ≤ T := by
                rw [hcond.1, midxAbs_unitMidx]; omega
              rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (midxFact_pos ν).ne')]
              exact ih' ν (unitMidx r) hord_ν
            · simp [(zero_le_one.trans (nlGenBoundRec_ge_one n T μ A M))]
          exact (norm_sub_le _ _).trans (add_le_add hy_le hC_le)
        · have heq : (fun y : Cn n => χ_next y r) = fun y => y r := by
            funext y; exact coordShear_apply_ne hrk _ _ y
          rw [heq, wirt_coord_zero]
          have h1 : ‖if ν = unitMidx r then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> norm_num
          linarith [nlGenBoundRec_ge_one n T μ A M]
      have hgen_nn : 0 ≤ nlGenBoundRec n T μ A M :=
        zero_le_one.trans (nlGenBoundRec_ge_one n T μ A M)
      have h1gen : 1 ≤ 1 + nlGenBoundRec n T μ A M := by linarith
      rw [nlState_comp_step]
      exact norm_wirt_comp_le_faaDiBruno hadm.differentiable hadm.map_zero hμ_cd
        hgen_nn h1gen ih' hK_cd hord

private theorem CTnorm_shear_poly_le {n T : ℕ} (k : Fin n) (f : Cn n → ℝ) (c : ℝ)
    (F : Cn n → Cn n) (a b : ℂ) (B_other B_lin B_poly B_coeff : ℝ)
    (hBo : 0 ≤ B_other) (_hBl : 0 ≤ B_lin) (hBp : 0 ≤ B_poly) (hBc : 0 ≤ B_coeff)
    (h_other : ∀ j : Fin n, j ≠ k → ∀ ν : Fin n → ℕ, midxAbs ν ≤ T →
      ∀ z ∈ closedPolydiscR n 8, ‖wirt ν 0 (fun w => F w j) z‖ ≤ B_other)
    (h_k : (fun w : Cn n => F w k) = fun w => a * w k + b * Poly.toFn (nlState k f c (T - 1)).2 w)
    (ha : ‖a‖ ≤ B_lin) (hb : ‖b‖ ≤ B_poly)
    (hH_sum : (nlState k f c (T - 1)).2 =
      ∑ μ ∈ Finset.range (T - 1), nlStepPoly k (μ + 1) (nlState k f c μ).1)
    (hcoeff : ∀ μ ∈ Finset.range (T - 1),
      ∀ γ ∈ (midxEq (Fin n) (μ + 1)).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0),
        ‖nlCoeff k (nlState k f c μ).1 γ‖ ≤ B_coeff) :
    CTnorm T (closedPolydiscR n 8) F ≤
      max B_other (8 * B_lin + B_poly * nlPolyConst n T * B_coeff) := by
  have hP := nlPolyConst_nonneg n T
  have hRHS_nn : 0 ≤ max B_other (8 * B_lin + B_poly * nlPolyConst n T * B_coeff) :=
    le_max_of_le_left hBo
  refine CTnorm_le_of_bound hRHS_nn fun i ν hν z hz => ?_
  by_cases hik : i = k
  · subst hik
    have hsm1 : SmoothNear (fun w : Cn n => a * w i) z :=
      SmoothNear.of_contDiff
        ((((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff).const_smul a) z
    have hsm2 : SmoothNear (fun w : Cn n => b * Poly.toFn (nlState i f c (T - 1)).2 w) z :=
      SmoothNear.of_contDiff ((Poly.contDiff_toFn_real _).const_smul b) z
    have hsplit : (fun w : Cn n => F w i) =
        (fun w => a * w i) + (fun w => b * Poly.toFn (nlState i f c (T - 1)).2 w) := h_k
    rw [hsplit, wirt_add ν 0 hsm1 hsm2]
    have h1 : ‖wirt ν 0 (fun w : Cn n => a * w i) z‖ ≤ 8 * B_lin :=
      (norm_wirt_linear_coord_closedPolydiscR i a ν hz).trans
        (mul_le_mul_of_nonneg_left ha (by norm_num))
    have h2 : ‖wirt ν 0 (fun w : Cn n => b * Poly.toFn (nlState i f c (T - 1)).2 w) z‖ ≤
        B_poly * nlPolyConst n T * B_coeff := by
      have hmul : (fun w : Cn n => b * Poly.toFn (nlState i f c (T - 1)).2 w) =
          b • Poly.toFn (nlState i f c (T - 1)).2 := rfl
      rw [hmul, wirt_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul hb (norm_wirt_Hseq_closedPolydiscR i f c B_coeff hBc hH_sum hcoeff ν hz)
        (norm_nonneg _) hBp
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_right _ _)
  · exact (h_other i hik ν hν z hz).trans (le_max_left _ _)

private theorem nlState_snd_eq_sum {n : ℕ} (k : Fin n) (f : Cn n → ℝ) (c : ℝ) :
    ∀ μ : ℕ, (nlState k f c μ).2 = ∑ m ∈ Finset.range μ, nlStepPoly k (m + 1) (nlState k f c m).1
  | 0 => rfl
  | μ + 1 => by
      change (nlState k f c μ).2 + nlStepPoly k (μ + 1) (nlState k f c μ).1 = _
      rw [nlState_snd_eq_sum k f c μ, Finset.sum_range_succ]

private theorem sqrt_near_one_bounds {c η : ℝ} (hc : |c - 1| ≤ η) (hη : η ≤ 1 / 2) :
    |(Real.sqrt c)⁻¹ - 1| ≤ 2 * η ∧
    |Real.sqrt c - 1| ≤ η ∧
    (Real.sqrt c)⁻¹ ≤ 2 ∧
    (2 : ℝ)⁻¹ ≤ c ∧
    0 ≤ η := by
  have hη_nn : 0 ≤ η := (abs_nonneg _).trans hc
  have hc_ge : (2 : ℝ)⁻¹ ≤ c := by
    have h1 : -(1 / 2 : ℝ) ≤ c - 1 := by linarith [(abs_le.mp hc).1]
    linarith
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt c := by
    have hq : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hq]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt c := by linarith
  have hinv_le : (Real.sqrt c)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hsqrt_pos]
    linarith
  have hsqrt_sub : |Real.sqrt c - 1| ≤ η := by
    have hid : Real.sqrt c - 1 = (c - 1) / (Real.sqrt c + 1) := by
      have hne : Real.sqrt c + 1 ≠ 0 := by linarith
      field_simp [hne]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ c)]
    rw [hid, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt c + 1)]
    calc |c - 1| / (Real.sqrt c + 1)
        ≤ |c - 1| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by linarith)
      _ = |c - 1| := div_one _
      _ ≤ η := hc
  have hinv_sub : |(Real.sqrt c)⁻¹ - 1| ≤ 2 * η := by
    have hid : (Real.sqrt c)⁻¹ - 1 = -(Real.sqrt c - 1) / Real.sqrt c := by
      field_simp [hsqrt_pos.ne']
      ring
    rw [hid, abs_div, abs_neg, abs_of_pos hsqrt_pos]
    calc |Real.sqrt c - 1| / Real.sqrt c
        ≤ η / (1 / 2) := div_le_div₀ hη_nn hsqrt_sub (by norm_num) hsqrt_ge
      _ = 2 * η := by ring
  exact ⟨hinv_sub, hsqrt_sub, hinv_le, hc_ge, hη_nn⟩

private theorem nlStep1 {n T : ℕ} (hT : 2 ≤ T) {k : Fin n} (hk : 1 ≤ k.val)
    {f : Cn n → ℝ} (hf : ContDiffAt ℝ (T + 1 : ℕ) f 0)
    (hf_P1 : SatisfiesP1 T f)
    (hf_P2 : ∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j f)
    {c : ℝ} (hc_pos : 0 < c) (hc_def : c = (dz k (dzbar k (cplx f)) 0).re) :
    ContDiffAt ℝ (T + 1 : ℕ) (nlState k f c 0).1 0 ∧
    SatisfiesP1 T (nlState k f c 0).1 ∧
    (∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j (nlState k f c 0).1) ∧
    dz k (dzbar k (cplx (nlState k f c 0).1)) 0 = 1 := by
  have hc_sqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hc_inv_ne : ((Real.sqrt c : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hc_sqrt_pos.ne')
  have h0n : 0 < n := Nat.lt_of_lt_of_le (by omega : 0 < 1) (Nat.le_trans hk k.isLt.le)
  have h0_lt_k : (⟨0, h0n⟩ : Fin n) < k := Fin.mk_lt_mk.mpr (by omega)
  have hχ0_adm : AdmissibleMap k (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) :=
    (AdmissibleMap.coordShear k hc_inv_ne isHolPolyFn_zero rfl (fun _ _ _ => rfl)).1
  let f_seq : ℕ → (Cn n → ℝ) := fun μ => (nlState k f c μ).1
  have hf0_cd : ContDiffAt ℝ (T + 1 : ℕ) (f_seq 0) 0 := by
    change ContDiffAt ℝ (T + 1 : ℕ) (f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) 0
    have hf' : ContDiffAt ℝ (T + 1 : ℕ) f (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 0) := by
      rwa [hχ0_adm.map_zero]
    exact hf'.comp 0 hχ0_adm.contDiff.contDiffAt
  have hsh := (shear T hχ0_adm).1
  have hf0_P1 : SatisfiesP1 T (f_seq 0) := by
    have h0 := hsh ⟨0, h0n⟩ h0_lt_k (f := f)
    change (f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) 0 = 0 ∧ _
    refine ⟨by rw [h0.2.2.1, hf_P1.1], fun hn => ?_⟩
    have h0' := hsh ⟨0, hn⟩ (Fin.mk_lt_mk.mpr (by omega)) (f := f)
    change dz ⟨0, hn⟩ (cplx (f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0)) 0 = 1 ∧ _
    exact ⟨by rw [h0'.2.2.2.1 (hf.of_le (by exact_mod_cast (by omega : 1 ≤ T + 1))), (hf_P1.2 hn).1],
      h0'.1 hf (hf_P1.2 hn).2⟩
  have hf0_P2 : ∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j (f_seq 0) := by
    intro j hj hjk
    have hj' := hsh j hjk (f := f)
    have hP2 := hf_P2 j hj hjk
    change dz j (dzbar j (cplx (f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0))) 0 = 1 ∧ _
    exact ⟨by rw [hj'.2.2.2.2 (hf.of_le (by exact_mod_cast (by omega : 2 ≤ T + 1))), hP2.1],
      hj'.2.1 hf hP2.2⟩
  have hf0_dd : dz k (dzbar k (cplx (f_seq 0))) 0 = 1 := by
    have hfc : ContDiffAt ℝ 2 (cplx f) (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 0) := by
      rw [hχ0_adm.map_zero]
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0
        (hf.of_le (by exact_mod_cast (by omega : 2 ≤ T + 1)))
    have hcomp : cplx (f_seq 0) = cplx f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 := rfl
    rw [hcomp, dz_dzbar_comp_holomorphic isOpen_univ hχ0_adm.differentiable.differentiableOn
      (Set.mem_univ 0) hfc k k, hχ0_adm.map_zero]
    have hdz_χ0 : ∀ r : Fin n, dz k (fun y => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y r) 0 =
        if r = k then ((Real.sqrt c)⁻¹ : ℂ) else 0 := by
      intro r
      by_cases hrk : r = k
      · subst hrk
        have heq : (fun y : Cn n => coordShear r ((Real.sqrt c)⁻¹ : ℂ) 0 y r) =
            fun y => ((Real.sqrt c)⁻¹ : ℂ) * y r := by
          funext y; simp [coordShear]
        rw [heq, dz_const_mul, dz_coord]
        simp
      · have heq : (fun y : Cn n => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y r) = fun y => y r := by
          funext y; exact coordShear_apply_ne hrk _ _ y
        rw [heq, dz_coord]
        simp [hrk]
    simp_rw [hdz_χ0]
    rw [Finset.sum_eq_single k (fun a _ hak => Finset.sum_eq_zero fun b _ => by simp [hak])
      (fun hk_not => False.elim (hk_not (Finset.mem_univ k)))]
    rw [Finset.sum_eq_single k (fun b _ hbk => by simp [hbk])
      (fun hk_not => False.elim (hk_not (Finset.mem_univ k)))]
    simp only [↓reduceIte]
    have hc_eq : dz k (dzbar k (cplx f)) 0 = (c : ℂ) := by
      rw [hc_def]
      exact dz_dzbar_cplx_real (hf.of_le (by exact_mod_cast (by omega : 2 ≤ T + 1))) k
    rw [hc_eq]
    have hconj : conj ((Real.sqrt c : ℂ)⁻¹) = (Real.sqrt c : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [hconj, ← Complex.ofReal_inv]
    norm_cast
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    field_simp [hc_sqrt_pos.ne']
    exact hsq.symm
  exact ⟨hf0_cd, hf0_P1, hf0_P2, hf0_dd⟩

private theorem nlStep2 {n : ℕ} (k : Fin n) (f : Cn n → ℝ) (c : ℝ) (μ : ℕ) :
    let C_next : Poly (Fin n) := nlStepPoly k (μ + 1) (nlState k f c μ).1
    let χ_next : Cn n → Cn n := coordShear k 1 (fun z => -Poly.toFn C_next z)
    C_next.IsHolomorphic ∧
    Poly.toFn C_next 0 = 0 ∧
    (∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → Poly.toFn C_next z = Poly.toFn C_next w) ∧
    AdmissibleMap k χ_next ∧
    (∀ α : Fin n → ℕ,
      Poly.zcoeff C_next α 0 =
        if midxAbs α = μ + 1 ∧ ∀ i : Fin n, i ≤ k → α i = 0 then
          nlCoeff k (nlState k f c μ).1 α
        else 0) ∧
    (∀ α : Fin n → ℕ, (∀ i : Fin n, i ≤ k → α i = 0) →
      wirt α 0 (Poly.toFn C_next) 0 =
        if midxAbs α = μ + 1 then wirt α (unitMidx k) (cplx (nlState k f c μ).1) 0 else 0) := by
  let f_seq : ℕ → (Cn n → ℝ) := fun μ => (nlState k f c μ).1
  dsimp only
  set C_next : Poly (Fin n) := nlStepPoly k (μ + 1) (f_seq μ)
  have hhol : C_next.IsHolomorphic := nlStepPoly_holomorphic k (μ + 1) (f_seq μ)
  have h0 : Poly.toFn C_next 0 = 0 := by
    change Poly.zeval C_next 0 = 0
    rw [Poly.zeval_zero_eq_zcoeff, zcoeff_nlStepPoly]
    simp
  have htail : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) →
      Poly.toFn C_next z = Poly.toFn C_next w :=
    fun z w hzw => nlStepPoly_tail k (μ + 1) (f_seq μ) hzw
  have hneg_hol : IsHolPolyFn (fun z => -Poly.toFn C_next z) :=
    IsHolPolyFn.neg ⟨C_next, hhol, rfl⟩
  have hadm : AdmissibleMap k (coordShear k 1 (fun z => -Poly.toFn C_next z)) :=
    (AdmissibleMap.coordShear k one_ne_zero hneg_hol (by simp [h0])
      (fun z w hzw => by simp [htail z w hzw])).1
  refine ⟨hhol, h0, htail, hadm, fun α => zcoeff_nlStepPoly k (μ + 1) (f_seq μ) α,
    fun α hα => wirt_nlStepPoly_zero k (μ + 1) (f_seq μ) hα⟩

private theorem nlStep3 {n T : ℕ} (hT : 2 ≤ T) {k : Fin n} {f : Cn n → ℝ} {c : ℝ} (μ : ℕ)
    (hfμ_cd : ContDiffAt ℝ (T + 1 : ℕ) (nlState k f c μ).1 0)
    (hfμ_dd : dz k (dzbar k (cplx (nlState k f c μ).1)) 0 = 1) :
    ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T - 1 →
      (∀ i : Fin n, i ≤ k → α i = 0) →
      (midxAbs α < μ + 1 →
        wirt α (unitMidx k) (cplx (nlState k f c (μ + 1)).1) 0 =
          wirt α (unitMidx k) (cplx (nlState k f c μ).1) 0) ∧
      (midxAbs α = μ + 1 →
        wirt α (unitMidx k) (cplx (nlState k f c (μ + 1)).1) 0 = 0) := by
  let f_seq : ℕ → (Cn n → ℝ) := fun μ => (nlState k f c μ).1
  have step2 := nlStep2 k f c
  intro α hα1 hαT hαk
  obtain ⟨_, _, _, hadm, _, hwirtC⟩ := step2 μ
  set C_next : Poly (Fin n) := nlStepPoly k (μ + 1) (f_seq μ)
  set χ_next : Cn n → Cn n := coordShear k 1 (fun z => -Poly.toFn C_next z)
  have hfc : ContDiffAt ℝ (T : ℕ) (cplx (f_seq μ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      (hfμ_cd.of_le (by exact_mod_cast Nat.le_succ T))
  have hord : midxAbs α + midxAbs (unitMidx k) ≤ T := by
    rw [midxAbs_unitMidx]; omega
  have hcomp : cplx (f_seq (μ + 1)) = cplx (f_seq μ) ∘ χ_next := rfl
  have hdz_χ : ∀ r : Fin n, dz k (fun y => χ_next y r) 0 = if r = k then 1 else 0 := by
    intro r
    by_cases hrk : r = k
    · subst hrk
      have heq : (fun y : Cn n => χ_next y r) = (fun y => y r) - Poly.toFn C_next := by
        funext y; simp [χ_next, coordShear, sub_eq_add_neg]
      have hC_dz : dz r (Poly.toFn C_next) 0 = 0 := by
        rw [← wirt_unitMidx_left, Poly.wirt_toFn_zero, zcoeff_nlStepPoly]
        have hnot : ¬ (midxAbs (unitMidx r) = μ + 1 ∧ ∀ i : Fin n, i ≤ r → unitMidx r i = 0) := by
          rintro ⟨_, hzero⟩
          have := hzero r le_rfl
          simp [unitMidx] at this
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      have h1 : DifferentiableAt ℝ (fun y : Cn n => y r) 0 :=
        ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
      have h2 : DifferentiableAt ℝ (Poly.toFn C_next) 0 :=
        (Poly.contDiff_toFn_real (k := ∞) C_next).differentiable (by simp) 0
      rw [heq, dz_sub r h1 h2, dz_coord, hC_dz]
      simp
    · have heq : (fun y : Cn n => χ_next y r) = fun y => y r := by
        funext y; exact coordShear_apply_ne hrk _ _ y
      rw [heq, dz_coord]
  have hwirt_χ_k : ∀ ν : Fin n → ℕ, (∀ i : Fin n, i ≤ k → ν i = 0) →
      wirt ν 0 (fun y => χ_next y k) 0 =
        if midxAbs ν = μ + 1 then -wirt ν (unitMidx k) (cplx (f_seq μ)) 0 else 0 := by
    intro ν hνk
    have heq : (fun y : Cn n => χ_next y k) = (fun y => y k) - Poly.toFn C_next := by
      funext y; simp [χ_next, coordShear, sub_eq_add_neg]
    have hsm1 : SmoothNear (fun y : Cn n => y k) 0 :=
      SmoothNear.of_contDiff
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff 0
    have hsm2 : SmoothNear (Poly.toFn C_next) 0 := Poly.smoothNear_toFn C_next 0
    have hyk0 : wirt ν 0 (fun y : Cn n => y k) 0 = 0 := by
      rw [wirt_coord_zero]
      have hne : ν ≠ unitMidx k := fun h => by
        have := congrFun h k
        rw [hνk k le_rfl, unitMidx_self] at this
        exact zero_ne_one this
      simp [hne]
    rw [heq, wirt_sub ν 0 hsm1 hsm2, hyk0, zero_sub, hwirtC ν hνk]
    split_ifs <;> simp [f_seq]
  have h_id_exp : wirt α (unitMidx k) (cplx (f_seq μ)) 0 =
      ∑ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
        (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 * t.holProd _root_.id 0 *
          t.antiProd _root_.id 0 := by
    have h := Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
      differentiable_id.differentiableOn rfl hfc hord
    exact h
  have h_χ_exp : wirt α (unitMidx k) (cplx (f_seq (μ + 1))) 0 =
      ∑ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
        (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 * t.holProd χ_next 0 *
          t.antiProd χ_next 0 := by
    rw [hcomp]
    exact Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
      hadm.differentiable.differentiableOn hadm.map_zero hfc hord
  have h_anti_eq : ∀ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
      t.antiProd χ_next 0 = t.antiProd _root_.id 0 := by
    intro t ht
    have h1 := (antiProd_unitMidx k ht χ_next).2 hdz_χ
    have h2 := (antiProd_unitMidx k ht _root_.id).2 fun r => by
      change dz k (fun y : Cn n => y r) 0 = if r = k then 1 else 0
      rw [dz_coord]
    rw [h1, h2]
  have h_block_info : ∀ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
      ∀ b ∈ t.holBlocks, (∀ i : Fin n, i ≤ k → b.1 i = 0) ∧
        1 ≤ midxAbs b.1 ∧ midxAbs b.1 ≤ midxAbs α := by
    intro t ht b hb
    have hsum := Catlin.Cited.faaTerms_holBlocks_sum ht
    have hmem : b.1 ∈ t.holBlocks.map Prod.fst := _root_.List.mem_map.mpr ⟨b, hb, rfl⟩
    have hb_le : ∀ i : Fin n, b.1 i ≤ α i := fun i => by
      simpa [hsum] using midx_mem_le_sum hmem i
    have hb_zero : ∀ i : Fin n, i ≤ k → b.1 i = 0 := fun i hi => by
      have := hb_le i
      rw [hαk i hi] at this
      omega
    have hb_ne : b.1 ≠ 0 := Catlin.Cited.faaTerms_holBlocks_nonempty ht b hb
    have hb_pos : 1 ≤ midxAbs b.1 := by
      by_contra hlt
      have h0 : midxAbs b.1 = 0 := by omega
      apply hb_ne
      funext i
      exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
    have hb_abs : midxAbs b.1 ≤ midxAbs α := Finset.sum_le_sum fun i _ => hb_le i
    exact ⟨hb_zero, hb_pos, hb_abs⟩
  have h_block_eq_of_lt : ∀ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
      (∀ b ∈ t.holBlocks, midxAbs b.1 < μ + 1) →
      t.holProd χ_next 0 = t.holProd _root_.id 0 := by
    intro t ht hlt
    change Catlin.Standard.Holomorphic.prodK χ_next t.holBlocks 0 =
      Catlin.Standard.Holomorphic.prodK _root_.id t.holBlocks 0
    unfold Catlin.Standard.Holomorphic.prodK
    congr 1
    refine _root_.List.map_congr_left fun b hb => ?_
    by_cases hbk : b.2 = k
    · change wirt b.1 0 (fun y => χ_next y b.2) 0 = wirt b.1 0 (fun y : Cn n => y b.2) 0
      rw [hbk, hwirt_χ_k b.1 (h_block_info t ht b hb).1,
        ite_eq_right_iff.mpr (fun h => absurd h (hlt b hb).ne), wirt_coord_zero]
      have hne : b.1 ≠ unitMidx k := fun h => by
        have := congrFun h k
        rw [(h_block_info t ht b hb).1 k le_rfl, unitMidx_self] at this
        exact zero_ne_one this
      simp [hne]
    · change wirt b.1 0 (fun y => χ_next y b.2) 0 = wirt b.1 0 (fun y : Cn n => y b.2) 0
      have heq : (fun y : Cn n => χ_next y b.2) = fun y => y b.2 := by
        funext y; exact coordShear_apply_ne hbk _ _ y
      rw [heq]
  constructor
  · intro hlt
    rw [h_χ_exp, h_id_exp]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hhol := h_block_eq_of_lt t ht fun b hb =>
      lt_of_le_of_lt (h_block_info t ht b hb).2.2 hlt
    rw [hhol, h_anti_eq t ht]
  · intro heq_mu
    have hα_ne : α ≠ 0 := fun h0 => by simp [h0, midxAbs] at hα1
    have h_chi_split := Catlin.Standard.Holomorphic.faaTerms_filter_hol_length_one_unit_anti_sum
      hα_ne k χ_next (cplx (f_seq μ)) 0
    have h_id_split_sum := Catlin.Standard.Holomorphic.faaTerms_filter_hol_length_one_unit_anti_sum
      hα_ne k _root_.id (cplx (f_seq μ)) 0
    rw [hadm.map_zero] at h_chi_split
    change ∑ t ∈ (Catlin.Cited.faaTerms n n α (unitMidx k)).filter (fun t => decide (midxAbs t.α = 1)),
        _ = _ at h_chi_split h_id_split_sum
    rw [h_χ_exp,
      ← Finset.sum_filter_add_sum_filter_not (Catlin.Cited.faaTerms n n α (unitMidx k))
        (fun t => decide (midxAbs t.α = 1))]
    have h_chi_f1 :
        ∑ t ∈ (Catlin.Cited.faaTerms n n α (unitMidx k)).filter (fun t => decide (midxAbs t.α = 1)),
          (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 * t.holProd χ_next 0 * t.antiProd χ_next 0 =
        ∑ r : Fin n, ∑ r' : Fin n,
          dz r (dzbar r' (cplx (f_seq μ))) 0 * wirt α 0 (fun y => χ_next y r) 0 *
            conj (dz k (fun y => χ_next y r') 0) := by
      simpa only [decide_eq_true_eq] using h_chi_split
    have h_id_split : wirt α (unitMidx k) (cplx (f_seq μ)) 0 =
        (∑ r : Fin n, ∑ r' : Fin n,
          dz r (dzbar r' (cplx (f_seq μ))) 0 * wirt α 0 (fun y : Cn n => y r) 0 *
            conj (dz k (fun y : Cn n => y r') 0)) +
        ∑ t ∈ (Catlin.Cited.faaTerms n n α (unitMidx k)).filter
            (fun t => ¬ decide (midxAbs t.α = 1)),
          (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 * t.holProd _root_.id 0 *
            t.antiProd _root_.id 0 := by
      rw [h_id_exp,
        ← Finset.sum_filter_add_sum_filter_not (Catlin.Cited.faaTerms n n α (unitMidx k))
          (fun t => decide (midxAbs t.α = 1))]
      have h_id_f1 :
          ∑ t ∈ (Catlin.Cited.faaTerms n n α (unitMidx k)).filter (fun t => decide (midxAbs t.α = 1)),
            (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 * t.holProd _root_.id 0 * t.antiProd _root_.id 0 =
          ∑ r : Fin n, ∑ r' : Fin n,
            dz r (dzbar r' (cplx (f_seq μ))) 0 * wirt α 0 (fun y : Cn n => y r) 0 *
              conj (dz k (fun y : Cn n => y r') 0) := by
        simpa only [decide_eq_true_eq, id_eq] using h_id_split_sum
      rw [h_id_f1]
    rw [h_chi_f1]
    have h_higher_eq :
        ∑ t ∈ (Catlin.Cited.faaTerms n n α (unitMidx k)).filter
            (fun t => ¬ decide (midxAbs t.α = 1)),
          (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 * t.holProd χ_next 0 *
            t.antiProd χ_next 0 =
        ∑ t ∈ (Catlin.Cited.faaTerms n n α (unitMidx k)).filter
            (fun t => ¬ decide (midxAbs t.α = 1)),
          (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 * t.holProd _root_.id 0 *
            t.antiProd _root_.id 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_filter] at ht
      have ht_mem := ht.1
      have hne1 : midxAbs t.α ≠ 1 := by simpa using ht.2
      have hpos_α : 1 ≤ midxAbs t.α := (Catlin.Cited.faaTerms_midxAbs_α ht_mem).2 hα_ne
      have hlen2 : 2 ≤ t.holBlocks.length := by
        rw [← t.midxAbs_α]
        omega
      have hlt_all : ∀ b ∈ t.holBlocks, midxAbs b.1 < μ + 1 := by
        intro b hb
        have hlt_sum := list_val_lt_sum_of_length_ge_two
          (fun b : (Fin n → ℕ) × Fin n => midxAbs b.1)
          (fun b' hb' => (h_block_info t ht_mem b' hb').2.1) hlen2 b hb
        have hsum_eq : (t.holBlocks.map fun b' => midxAbs b'.1).sum = midxAbs α := by
          have hsum := Catlin.Cited.faaTerms_holBlocks_sum ht_mem
          rw [← hsum, midxAbs_list_sum (t.holBlocks.map Prod.fst), _root_.List.map_map]
          rfl
        rw [hsum_eq, heq_mu] at hlt_sum
        exact hlt_sum
      rw [h_block_eq_of_lt t ht_mem hlt_all, h_anti_eq t ht_mem]
    have h_lin_diff :
        (∑ r : Fin n, ∑ r' : Fin n,
          dz r (dzbar r' (cplx (f_seq μ))) 0 * wirt α 0 (fun y => χ_next y r) 0 *
            conj (dz k (fun y => χ_next y r') 0)) =
        (∑ r : Fin n, ∑ r' : Fin n,
          dz r (dzbar r' (cplx (f_seq μ))) 0 * wirt α 0 (fun y : Cn n => y r) 0 *
            conj (dz k (fun y : Cn n => y r') 0)) -
          wirt α (unitMidx k) (cplx (f_seq μ)) 0 := by
      have h1 : ∀ r' : Fin n, conj (dz k (fun y => χ_next y r') 0) = if r' = k then 1 else 0 := by
        intro r'; rw [hdz_χ]; split_ifs <;> simp
      have h2 : ∀ r' : Fin n, conj (dz k (fun y : Cn n => y r') 0) = if r' = k then 1 else 0 := by
        intro r'; rw [dz_coord]; split_ifs <;> simp
      simp_rw [h1, h2]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun r => dz r (dzbar k (cplx (f_seq μ))) 0 *
          wirt α 0 (fun y : Cn n => y r) 0) (Finset.mem_univ k)]
      have hsum_ne : ∑ r ∈ Finset.univ.erase k,
            dz r (dzbar k (cplx (f_seq μ))) 0 * wirt α 0 (fun y => χ_next y r) 0 =
          ∑ r ∈ Finset.univ.erase k,
            dz r (dzbar k (cplx (f_seq μ))) 0 * wirt α 0 (fun y : Cn n => y r) 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
        have heq : (fun y : Cn n => χ_next y r) = fun y => y r := by
          funext y; exact coordShear_apply_ne hrk _ _ y
        rw [heq]
      have h_id_k : wirt α 0 (fun y : Cn n => y k) 0 = 0 := by
        rw [wirt_coord_zero]
        have hne : α ≠ unitMidx k := fun h => by
          have := congrFun h k
          rw [hαk k le_rfl, unitMidx_self] at this
          exact zero_ne_one this
        simp [hne]
      rw [hwirt_χ_k α hαk, hsum_ne, h_id_k, hfμ_dd]
      simp only [heq_mu, ↓reduceIte]
      ring
    rw [h_lin_diff, h_higher_eq]
    calc _ = (wirt α (unitMidx k) (cplx (f_seq μ)) 0) -
            wirt α (unitMidx k) (cplx (f_seq μ)) 0 := by
          rw [h_id_split]; ring
      _ = 0 := sub_self _

private theorem nlStep5 {n T : ℕ} (hT : 2 ≤ T) {k : Fin n} (hk : 1 ≤ k.val)
    {f : Cn n → ℝ} {c : ℝ} (μ : ℕ)
    (hfμ_cd : ContDiffAt ℝ (T + 1 : ℕ) (nlState k f c μ).1 0)
    (hfμ_P1 : SatisfiesP1 T (nlState k f c μ).1)
    (hfμ_P2 : ∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j (nlState k f c μ).1) :
    ContDiffAt ℝ (T + 1 : ℕ) (nlState k f c (μ + 1)).1 0 ∧
    SatisfiesP1 T (nlState k f c (μ + 1)).1 ∧
    (∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j (nlState k f c (μ + 1)).1) := by
  have h0n : 0 < n := Nat.lt_of_lt_of_le (by omega : 0 < 1) (Nat.le_trans hk k.isLt.le)
  have h0_lt_k : (⟨0, h0n⟩ : Fin n) < k := Fin.mk_lt_mk.mpr (by omega)
  let f_seq : ℕ → (Cn n → ℝ) := fun μ => (nlState k f c μ).1
  have step2 := nlStep2 k f c
  obtain ⟨_, _, _, hadm, _, _⟩ := step2 μ
  set χ_next : Cn n → Cn n := coordShear k 1 (fun z => -Poly.toFn (nlStepPoly k (μ + 1) (f_seq μ)) z)
  have hf_eq : f_seq (μ + 1) = f_seq μ ∘ χ_next := rfl
  have hf_cd' : ContDiffAt ℝ (T + 1 : ℕ) (f_seq (μ + 1)) 0 := by
    rw [hf_eq]
    have h1 : ContDiffAt ℝ (T + 1 : ℕ) (f_seq μ) (χ_next 0) := by rwa [hadm.map_zero]
    exact h1.comp 0 hadm.contDiff.contDiffAt
  have hsh := (shear T hadm).1
  have hP1' : SatisfiesP1 T (f_seq (μ + 1)) := by
    have h0 := hsh ⟨0, h0n⟩ h0_lt_k (f := f_seq μ)
    refine ⟨by rw [hf_eq, h0.2.2.1]; exact hfμ_P1.1, fun hn => ?_⟩
    have h0' := hsh ⟨0, hn⟩ (Fin.mk_lt_mk.mpr (by omega)) (f := f_seq μ)
    exact ⟨by rw [hf_eq, h0'.2.2.2.1 (hfμ_cd.of_le (by exact_mod_cast (by omega : 1 ≤ T + 1)))]; exact (hfμ_P1.2 hn).1,
      h0'.1 hfμ_cd (hfμ_P1.2 hn).2⟩
  have hP2' : ∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j (f_seq (μ + 1)) := by
    intro j hj hjk
    have hj' := hsh j hjk (f := f_seq μ)
    have hP2 := hfμ_P2 j hj hjk
    exact ⟨by rw [hf_eq, hj'.2.2.2.2 (hfμ_cd.of_le (by exact_mod_cast (by omega : 2 ≤ T + 1)))]; exact hP2.1,
      hj'.2.1 hfμ_cd hP2.2⟩
  exact ⟨hf_cd', hP1', hP2'⟩

private theorem nlStep4 {n T : ℕ} (hT : 2 ≤ T) {k : Fin n} (hk : 1 ≤ k.val)
    {f : Cn n → ℝ} (hf : ContDiffAt ℝ (T + 1 : ℕ) f 0)
    (hf_P1 : SatisfiesP1 T f)
    (hf_P2 : ∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j f)
    {c : ℝ} (hc_pos : 0 < c) (hc_def : c = (dz k (dzbar k (cplx f)) 0).re) :
    ∀ μ : ℕ, μ ≤ T - 1 →
      ContDiffAt ℝ (T + 1 : ℕ) (nlState k f c μ).1 0 ∧
      SatisfiesP1 T (nlState k f c μ).1 ∧
      (∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j (nlState k f c μ).1) ∧
      dz k (dzbar k (cplx (nlState k f c μ).1)) 0 = 1 ∧
      (∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ μ →
        (∀ i : Fin n, i ≤ k → α i = 0) →
        wirt α 0 (dzbar k (cplx (nlState k f c μ).1)) 0 = 0) := by
  let f_seq : ℕ → (Cn n → ℝ) := fun μ => (nlState k f c μ).1
  have step1 := nlStep1 hT hk hf hf_P1 hf_P2 hc_pos hc_def
  have step2 := nlStep2 k f c
  have step3 := @nlStep3 n T hT k f c
  have step5 := @nlStep5 n T hT k hk f c
  intro μ hμ
  induction μ with
  | zero =>
      refine ⟨step1.1, step1.2.1, step1.2.2.1, step1.2.2.2, ?_⟩
      intro α h1 h0 _
      omega
  | succ μ ih =>
      obtain ⟨hfμ_cd, hfμ_P1, hfμ_P2, hfμ_dd, hfμ_van⟩ := ih (Nat.le_of_succ_le hμ)
      obtain ⟨hf_cd', hP1', hP2'⟩ := step5 μ hfμ_cd hfμ_P1 hfμ_P2
      have hdd' : dz k (dzbar k (cplx (f_seq (μ + 1)))) 0 = 1 := by
        obtain ⟨_, _, _, hadm, _, _⟩ := step2 μ
        set C_next : Poly (Fin n) := nlStepPoly k (μ + 1) (f_seq μ)
        set χ_next : Cn n → Cn n := coordShear k 1 (fun z => -Poly.toFn C_next z)
        have hfc : ContDiffAt ℝ 2 (cplx (f_seq μ)) (χ_next 0) := by
          rw [hadm.map_zero]
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0
            (hfμ_cd.of_le (by exact_mod_cast (by omega : 2 ≤ T + 1)))
        have hcomp : cplx (f_seq (μ + 1)) = cplx (f_seq μ) ∘ χ_next := rfl
        rw [hcomp, dz_dzbar_comp_holomorphic isOpen_univ hadm.differentiable.differentiableOn
          (Set.mem_univ 0) hfc k k, hadm.map_zero]
        have hdz_χ : ∀ r : Fin n, dz k (fun y => χ_next y r) 0 = if r = k then 1 else 0 := by
          intro r
          by_cases hrk : r = k
          · subst hrk
            have heq : (fun y : Cn n => χ_next y r) = (fun y => y r) - Poly.toFn C_next := by
              funext y; simp [χ_next, coordShear, sub_eq_add_neg]
            have hC_dz : dz r (Poly.toFn C_next) 0 = 0 := by
              rw [← wirt_unitMidx_left, Poly.wirt_toFn_zero, zcoeff_nlStepPoly]
              have hnot : ¬ (midxAbs (unitMidx r) = μ + 1 ∧ ∀ i : Fin n, i ≤ r → unitMidx r i = 0) := by
                rintro ⟨_, hzero⟩
                have := hzero r le_rfl
                simp [unitMidx] at this
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
            have h1 : DifferentiableAt ℝ (fun y : Cn n => y r) 0 :=
              ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
            have h2 : DifferentiableAt ℝ (Poly.toFn C_next) 0 :=
              (Poly.contDiff_toFn_real (k := ∞) C_next).differentiable (by simp) 0
            rw [heq, dz_sub r h1 h2, dz_coord, hC_dz]
            simp
          · have heq : (fun y : Cn n => χ_next y r) = fun y => y r := by
              funext y; exact coordShear_apply_ne hrk _ _ y
            rw [heq, dz_coord]
        simp_rw [hdz_χ]
        simp
        exact hfμ_dd
      have hvan' : ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ μ + 1 →
          (∀ i : Fin n, i ≤ k → α i = 0) →
          wirt α 0 (dzbar k (cplx (f_seq (μ + 1)))) 0 = 0 := by
        intro α h1 hle hαk
        rw [← wirt_single_bar_eq]
        have hs3 := step3 μ hfμ_cd hfμ_dd α h1 (hle.trans hμ) hαk
        by_cases heq : midxAbs α = μ + 1
        · exact hs3.2 heq
        · have hlt : midxAbs α < μ + 1 := lt_of_le_of_ne hle heq
          rw [hs3.1 hlt, wirt_single_bar_eq]
          exact hfμ_van α h1 (by omega) hαk
      exact ⟨hf_cd', hP1', hP2', hdd', hvan'⟩

private theorem nlStep6_poly {n T : ℕ} (hT : 2 ≤ T) {k : Fin n} (hk : 1 ≤ k.val)
    {f : Cn n → ℝ} (hf : ContDiffAt ℝ (T + 1 : ℕ) f 0)
    {c : ℝ} (hc_pos : 0 < c) :
    let gPoly : Poly (Fin n) := (-((Real.sqrt c)⁻¹ : ℂ)) • (nlState k f c (T - 1)).2
    let g : Cn n → ℂ := Poly.toFn gPoly
    IsHolPolyFn g ∧
    g 0 = 0 ∧
    (∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → g z = g w) ∧
    (∀ ν : Fin n → ℕ, T - 1 < midxAbs ν → wirt ν 0 g = 0) ∧
    (∀ s : Fin n, dz s g 0 =
      if k < s then -(c : ℂ)⁻¹ * dz s (dzbar k (cplx f)) 0 else 0) ∧
    (∀ μ : ℕ, (nlState k f c μ).1 =
      f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ)
        (fun z => -((Real.sqrt c)⁻¹ : ℂ) * Poly.toFn (nlState k f c μ).2 z)) := by
  dsimp only
  have hc_sqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hc_inv_ne : ((Real.sqrt c : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hc_sqrt_pos.ne')
  have hχ0_adm : AdmissibleMap k (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) :=
    (AdmissibleMap.coordShear k hc_inv_ne isHolPolyFn_zero rfl (fun _ _ _ => rfl)).1
  let f_seq : ℕ → (Cn n → ℝ) := fun μ => (nlState k f c μ).1
  let H_seq : ℕ → Poly (Fin n) := fun μ => (nlState k f c μ).2
  let gPoly : Poly (Fin n) := (-((Real.sqrt c)⁻¹ : ℂ)) • H_seq (T - 1)
  let g : Cn n → ℂ := Poly.toFn gPoly
  have step2 := nlStep2 k f c
  have hH_hol : ∀ μ : ℕ, (H_seq μ).IsHolomorphic := by
    intro μ
    induction μ with
    | zero =>
        intro α β hc
        change Poly.zcoeff (0 : Poly (Fin n)) α β ≠ 0 at hc
        simp [Poly.zcoeff] at hc
    | succ μ ih =>
        intro α β hc
        change Poly.zcoeff (H_seq μ + nlStepPoly k (μ + 1) (f_seq μ)) α β ≠ 0 at hc
        rw [Poly.zcoeff, AddMonoidAlgebra.coeff_add] at hc
        by_contra hβ
        have h1 : (H_seq μ).zcoeff α β = 0 := by
          by_contra hne; exact hβ (ih α β hne)
        have h2 : (nlStepPoly k (μ + 1) (f_seq μ)).zcoeff α β = 0 := by
          by_contra hne; exact hβ (nlStepPoly_holomorphic k (μ + 1) (f_seq μ) α β hne)
        exact hc (by
          change (H_seq μ).zcoeff α β + (nlStepPoly k (μ + 1) (f_seq μ)).zcoeff α β = 0
          rw [h1, h2, add_zero])
  have hH_zero : ∀ μ : ℕ, Poly.toFn (H_seq μ) 0 = 0 := by
    intro μ
    induction μ with
    | zero =>
        change Poly.zeval (0 : Poly (Fin n)) 0 = 0
        simp [Poly.zeval]
    | succ μ ih =>
        change Poly.toFn (H_seq μ + nlStepPoly k (μ + 1) (f_seq μ)) 0 = 0
        rw [poly_toFn_add, ih, (step2 μ).2.1, add_zero]
  have hH_tail : ∀ μ : ℕ, ∀ z w : Cn n,
      (∀ i : Fin n, k < i → z i = w i) →
      Poly.toFn (H_seq μ) z = Poly.toFn (H_seq μ) w := by
    intro μ
    induction μ with
    | zero =>
        intro z w _
        change Poly.zeval (0 : Poly (Fin n)) (fun i => z i) =
          Poly.zeval (0 : Poly (Fin n)) (fun i => w i)
        simp [Poly.zeval]
    | succ μ ih =>
        intro z w hzw
        change Poly.toFn (H_seq μ + nlStepPoly k (μ + 1) (f_seq μ)) z =
          Poly.toFn (H_seq μ + nlStepPoly k (μ + 1) (f_seq μ)) w
        rw [poly_toFn_add, poly_toFn_add, ih z w hzw, (step2 μ).2.2.1 z w hzw]
  have hH_deg : ∀ μ : ℕ, ∀ ν : Fin n → ℕ, μ < midxAbs ν → Poly.zcoeff (H_seq μ) ν 0 = 0 := by
    intro μ ν hν
    change (H_seq μ).coeff (Poly.biIdx ν 0) = 0
    rw [show H_seq μ = (nlState k f c μ).2 from rfl, nlState_snd_eq_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    change Poly.zcoeff (nlStepPoly k (m + 1) (f_seq m)) ν 0 = 0
    rw [(step2 m).2.2.2.2.1 ν]
    have hm_lt : m < μ := Finset.mem_range.mp hm
    have hne : midxAbs ν ≠ m + 1 := by omega
    simp [hne]
  have hf_comp : ∀ μ : ℕ,
      f_seq μ = f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ)
        (fun z => -((Real.sqrt c)⁻¹ : ℂ) * Poly.toFn (H_seq μ) z) := by
    intro μ
    induction μ with
    | zero =>
        funext z
        simp only [f_seq, nlState, Function.comp_apply]
        congr 1
        apply Cn.ext; intro j
        by_cases hjk : j = k
        · subst hjk
          have h0fn : Poly.toFn (H_seq 0) z = 0 := by
            change Poly.zeval (0 : Poly (Fin n)) (fun i => z i) = 0
            simp [Poly.zeval]
          simp [coordShear, h0fn]
        · simp [coordShear, hjk]
    | succ μ ih =>
        rw [show f_seq (μ + 1) = (nlState k f c (μ + 1)).1 from rfl, nlState_comp_step,
          show (nlState k f c μ).1 = f_seq μ from rfl]
        nth_rw 1 [ih]
        rw [Function.comp_assoc]
        congr 1
        funext z
        apply Cn.ext; intro j
        by_cases hjk : j = k
        · subst hjk
          have htail_eq : Poly.toFn (H_seq μ)
              (coordShear j 1 (fun w => -Poly.toFn (nlStepPoly j (μ + 1) (f_seq μ)) w) z) =
              Poly.toFn (H_seq μ) z :=
            hH_tail μ _ z fun i hi => coordShear_apply_ne hi.ne' _ _ z
          simp only [Function.comp_apply, coordShear_apply_self, one_mul]
          rw [htail_eq,
            show H_seq (μ + 1) = H_seq μ + nlStepPoly j (μ + 1) (f_seq μ) from rfl,
            poly_toFn_add]
          ring
        · simp [Function.comp_apply, coordShear_apply_ne hjk]
  have hg_hol_poly : gPoly.IsHolomorphic := by
    intro α β hc
    dsimp only [gPoly] at hc
    rw [Poly.zcoeff, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul] at hc
    exact hH_hol (T - 1) α β (right_ne_zero_of_mul hc)
  have hg_hol : IsHolPolyFn g := ⟨gPoly, hg_hol_poly, rfl⟩
  have hg_zero : g 0 = 0 := by
    change Poly.toFn ((-((Real.sqrt c)⁻¹ : ℂ)) • H_seq (T - 1)) 0 = 0
    rw [toFn_smul, hH_zero, mul_zero]
  have hg_tail : ∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → g z = g w := by
    intro z w hzw
    change Poly.toFn ((-((Real.sqrt c)⁻¹ : ℂ)) • H_seq (T - 1)) z =
      Poly.toFn ((-((Real.sqrt c)⁻¹ : ℂ)) • H_seq (T - 1)) w
    rw [toFn_smul, toFn_smul, hH_tail (T - 1) z w hzw]
  have hg_deg : ∀ ν : Fin n → ℕ, T - 1 < midxAbs ν → wirt ν 0 g = 0 := by
    intro ν hν
    funext z
    dsimp only [g, gPoly]
    rw [show Poly.toFn ((-((Real.sqrt c)⁻¹ : ℂ)) • H_seq (T - 1)) =
        (-((Real.sqrt c)⁻¹ : ℂ)) • Poly.toFn (H_seq (T - 1)) from
      funext fun w => toFn_smul _ _ w]
    rw [wirt_smul, Pi.smul_apply, smul_eq_mul]
    have hsum_fn : Poly.toFn (H_seq (T - 1)) = fun w => ∑ m ∈ Finset.range (T - 1),
        Poly.toFn (nlStepPoly k (m + 1) (f_seq m)) w := by
      funext w
      rw [show H_seq (T - 1) = (nlState k f c (T - 1)).2 from rfl,
        nlState_snd_eq_sum, poly_toFn_sum]
    rw [hsum_fn, wirt_sum_on (k := ∞) ν 0 (Finset.range (T - 1)) (U := Set.univ)
      (fun m _ => (Poly.contDiff_toFn_real _).contDiffOn) isOpen_univ (by simp) (Set.mem_univ z)]
    have hzero_sum : (∑ m ∈ Finset.range (T - 1),
        wirt ν 0 (Poly.toFn (nlStepPoly k (m + 1) (f_seq m))) z) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_lt : m + 1 ≤ T - 1 := by
        have := Finset.mem_range.mp hm
        omega
      let S := (midxEq (Fin n) (m + 1)).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0)
      have hstep_fn : Poly.toFn (nlStepPoly k (m + 1) (f_seq m)) =
          fun w => ∑ γ ∈ S, nlCoeff k (f_seq m) γ * Poly.toFn (Poly.zmono γ 0) w := by
        funext w
        unfold nlStepPoly
        rw [poly_toFn_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul, toFn_smul]
      rw [hstep_fn, wirt_sum_on (k := ∞) ν 0 S (U := Set.univ)
        (fun γ _ => ((contDiff_const.mul (Poly.contDiff_toFn_real (Poly.zmono γ 0))).contDiffOn :
          ContDiffOn ℝ ∞ (fun w => nlCoeff k (f_seq m) γ * Poly.toFn (Poly.zmono γ 0) w) Set.univ))
        isOpen_univ (by simp) (Set.mem_univ z)]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hγ_abs : midxAbs γ = m + 1 := mem_midxEq.mp (Finset.mem_filter.mp hγ).1
      have hmul : (fun w : Cn n => nlCoeff k (f_seq m) γ * Poly.toFn (Poly.zmono γ 0) w) =
          nlCoeff k (f_seq m) γ • Poly.toFn (Poly.zmono γ 0) := rfl
      rw [hmul, wirt_smul, Pi.smul_apply, smul_eq_mul,
        wirt_zmono_eq_zero_of_lt (by omega : midxAbs γ < midxAbs ν), mul_zero]
    rw [hzero_sum, mul_zero]
    rfl
  have hg_dz : ∀ s : Fin n, dz s g 0 =
      if k < s then -(c : ℂ)⁻¹ * dz s (dzbar k (cplx f)) 0 else 0 := by
    intro s
    dsimp only [g, gPoly]
    rw [← wirt_unitMidx_left, Poly.wirt_toFn_zero, Poly.zcoeff, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.coeff_C_mul, ← Poly.zcoeff, midxFact_unitMidx, midxFact_zero,
      Nat.cast_one, mul_one, mul_one]
    have hcoeff_H : Poly.zcoeff (H_seq (T - 1)) (unitMidx s) 0 =
        if k < s then nlCoeff k (f_seq 0) (unitMidx s) else 0 := by
      rw [Poly.zcoeff, show H_seq (T - 1) = (nlState k f c (T - 1)).2 from rfl,
        nlState_snd_eq_sum, MvPolynomial.coeff_sum]
      have h0mem : 0 ∈ Finset.range (T - 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · change Poly.zcoeff (nlStepPoly k 1 (f_seq 0)) (unitMidx s) 0 = _
        rw [(step2 0).2.2.2.2.1 (unitMidx s)]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd h1.2 fun hall => by
            have := hall s (not_lt.mp h2)
            simp [unitMidx] at this
        · have hall : ∀ i : Fin n, i ≤ k → unitMidx s i = 0 := fun i hi =>
            unitMidx_ne (lt_of_le_of_lt hi h3).ne
          exact absurd ⟨midxAbs_unitMidx s, hall⟩ h1
        · rfl
      · intro m _ hm0
        change Poly.zcoeff (nlStepPoly k (m + 1) (f_seq m)) (unitMidx s) 0 = 0
        rw [(step2 m).2.2.2.2.1 (unitMidx s)]
        have hne : midxAbs (unitMidx s) ≠ m + 1 := by
          rw [midxAbs_unitMidx]; omega
        split_ifs with hcond
        · exact absurd hcond.1 hne
        · rfl
      · intro hnot
        exact absurd h0mem hnot
    rw [hcoeff_H]
    split_ifs with hks
    · unfold nlCoeff
      rw [midxFact_unitMidx, Nat.cast_one, div_one, wirt_single_bar_eq, wirt_unitMidx_left]
      have hfc : ContDiffAt ℝ 2 (cplx f) (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 0) := by
        rw [hχ0_adm.map_zero]
        exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0
          (hf.of_le (by exact_mod_cast (by omega : 2 ≤ T + 1)))
      have hcomp0 : cplx (f_seq 0) = cplx f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 := rfl
      rw [hcomp0, dz_dzbar_comp_holomorphic isOpen_univ hχ0_adm.differentiable.differentiableOn
        (Set.mem_univ 0) hfc s k, hχ0_adm.map_zero]
      have hdz_χ0_s : ∀ a : Fin n, dz s (fun y => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y a) 0 =
          if a = s then 1 else 0 := by
        intro a
        have hak : a ≠ k → (fun y : Cn n => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y a) = fun y => y a :=
          fun h => funext fun y => coordShear_apply_ne h _ _ y
        by_cases h1 : a = k
        · subst h1
          have hsk : a ≠ s := hks.ne
          have heq : (fun y : Cn n => coordShear a ((Real.sqrt c)⁻¹ : ℂ) 0 y a) =
              ((Real.sqrt c)⁻¹ : ℂ) • (fun y : Cn n => y a) := by
            funext y; simp [coordShear]
          rw [heq, dz_smul, dz_coord]
          simp [hsk]
        · rw [hak h1, dz_coord]
      have hdz_χ0_k : ∀ b : Fin n, dz k (fun y => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y b) 0 =
          if b = k then ((Real.sqrt c)⁻¹ : ℂ) else 0 := by
        intro b
        by_cases hbk : b = k
        · subst hbk
          have heq : (fun y : Cn n => coordShear b ((Real.sqrt c)⁻¹ : ℂ) 0 y b) =
              ((Real.sqrt c)⁻¹ : ℂ) • (fun y : Cn n => y b) := by
            funext y; simp [coordShear]
          rw [heq, dz_smul, dz_coord]
          simp
        · have heq : (fun y : Cn n => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y b) = fun y => y b :=
            funext fun y => coordShear_apply_ne hbk _ _ y
          rw [heq, dz_coord]
          simp [hbk]
      simp_rw [hdz_χ0_s, hdz_χ0_k]
      rw [Finset.sum_eq_single s (fun a _ has => Finset.sum_eq_zero fun b _ => by simp [has])
        (fun hs => absurd (Finset.mem_univ s) hs)]
      rw [Finset.sum_eq_single k (fun b _ hbk => by simp [hbk])
        (fun hk' => absurd (Finset.mem_univ k) hk')]
      simp only [↓reduceIte, mul_one]
      have hconj : conj ((Real.sqrt c : ℂ)⁻¹) = (Real.sqrt c : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.conj_ofReal]
      rw [hconj]
      have hsq : ((Real.sqrt c : ℂ)⁻¹) * ((Real.sqrt c : ℂ)⁻¹) = (c : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv]
        norm_cast
        rw [Real.mul_self_sqrt hc_pos.le]
      calc -((Real.sqrt c)⁻¹ : ℂ) * (dz s (dzbar k (cplx f)) 0 * (Real.sqrt c : ℂ)⁻¹)
          = -(((Real.sqrt c : ℂ)⁻¹) * ((Real.sqrt c : ℂ)⁻¹)) * dz s (dzbar k (cplx f)) 0 := by ring
        _ = -(c : ℂ)⁻¹ * dz s (dzbar k (cplx f)) 0 := by rw [hsq]
    · simp
  exact ⟨hg_hol, hg_zero, hg_tail, hg_deg, hg_dz, hf_comp⟩

private theorem nlStep6 {n T : ℕ} (hT : 2 ≤ T) {k : Fin n} (hk : 1 ≤ k.val)
    {f : Cn n → ℝ} (hf : ContDiffAt ℝ (T + 1 : ℕ) f 0)
    (hf_P1 : SatisfiesP1 T f)
    (hf_P2 : ∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j f)
    {c : ℝ} (hc_pos : 0 < c) (hc_def : c = (dz k (dzbar k (cplx f)) 0).re) :
    let g : Cn n → ℂ := Poly.toFn ((-((Real.sqrt c)⁻¹ : ℂ)) • (nlState k f c (T - 1)).2)
    let χ : Cn n → Cn n := coordShear k ((Real.sqrt c)⁻¹ : ℂ) g
    let χInv : Cn n → Cn n := coordShearInv k ((Real.sqrt c)⁻¹ : ℂ) g
    IsHolPolyFn g ∧
    g 0 = 0 ∧
    (∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → g z = g w) ∧
    (∀ ν : Fin n → ℕ, T - 1 < midxAbs ν → wirt ν 0 g = 0) ∧
    (∀ s : Fin n, dz s g 0 =
      if k < s then -(c : ℂ)⁻¹ * dz s (dzbar k (cplx f)) 0 else 0) ∧
    (AdmissibleMap k χ ∧
      AdmissibleMap k χInv ∧
      Function.LeftInverse χInv χ ∧
      Function.RightInverse χInv χ) ∧
    (SatisfiesP1 T (f ∘ χ) ∧
      ∀ j : Fin n, 1 ≤ j.val → j ≤ k → SatisfiesP2At T j (f ∘ χ)) ∧
    (∀ {A M : ℝ},
      0 < A →
      A⁻¹ ≤ c →
      fullCTnormScalar (T + 1) {0} (cplx f) ≤ M →
      CTnorm T (closedPolydiscR n 8) χ +
        CTnorm T (closedPolydiscR n 8) χInv ≤ nlCGen n T A M) := by
  dsimp only
  have hc_sqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hc_inv_ne : ((Real.sqrt c : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hc_sqrt_pos.ne')
  have hχ0_adm : AdmissibleMap k (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) :=
    (AdmissibleMap.coordShear k hc_inv_ne isHolPolyFn_zero rfl (fun _ _ _ => rfl)).1
  let f_seq : ℕ → (Cn n → ℝ) := fun μ => (nlState k f c μ).1
  let H_seq : ℕ → Poly (Fin n) := fun μ => (nlState k f c μ).2
  let gPoly : Poly (Fin n) := (-((Real.sqrt c)⁻¹ : ℂ)) • H_seq (T - 1)
  let g : Cn n → ℂ := Poly.toFn gPoly
  let χ : Cn n → Cn n := coordShear k ((Real.sqrt c)⁻¹ : ℂ) g
  let χInv : Cn n → Cn n := coordShearInv k ((Real.sqrt c)⁻¹ : ℂ) g
  have step2 := nlStep2 k f c
  have step4 := nlStep4 hT hk hf hf_P1 hf_P2 hc_pos hc_def
  obtain ⟨hg_hol, hg_zero, hg_tail, hg_deg, hg_dz, hf_comp⟩ := nlStep6_poly hT hk hf hc_pos
  have hχ_adm_pair := AdmissibleMap.coordShear k hc_inv_ne hg_hol hg_zero hg_tail
  have hχ_L : Function.LeftInverse χInv χ := coordShear_leftInv k hc_inv_ne hg_tail
  have hχ_R : Function.RightInverse χInv χ := coordShear_rightInv k hc_inv_ne hg_tail
  have hfχ_eq : f ∘ χ = f_seq (T - 1) := by
    change f ∘ χ = (nlState k f c (T - 1)).1
    rw [hf_comp (T - 1)]
    congr 1
    funext z
    apply Cn.ext; intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [χ, coordShear_apply_self]
      rw [show g z = -((Real.sqrt c)⁻¹ : ℂ) * Poly.toFn (H_seq (T - 1)) z from
        toFn_smul (-((Real.sqrt c)⁻¹ : ℂ)) (H_seq (T - 1)) z]
    · simp [χ, coordShear_apply_ne hjk]
  have hstep4_last := step4 (T - 1) le_rfl
  have hP1_final : SatisfiesP1 T (f ∘ χ) := by
    rw [hfχ_eq]
    exact hstep4_last.2.1
  have hP2_final : ∀ j : Fin n, 1 ≤ j.val → j ≤ k → SatisfiesP2At T j (f ∘ χ) := by
    intro j hj hjk
    rw [hfχ_eq]
    rcases eq_or_lt_of_le hjk with rfl | hj_lt
    · exact ⟨hstep4_last.2.2.2.1, hstep4_last.2.2.2.2⟩
    · exact hstep4_last.2.2.1 j hj hj_lt
  have h_cgen : ∀ {A M : ℝ}, 0 < A → A⁻¹ ≤ c →
      fullCTnormScalar (T + 1) {0} (cplx f) ≤ M →
      CTnorm T (closedPolydiscR n 8) χ + CTnorm T (closedPolydiscR n 8) χInv ≤ nlCGen n T A M := by
    intro A M hA hAc hfM
    have hc_le_M : c ≤ M := by
      have h2 : midxAbs (unitMidx k) + midxAbs (unitMidx k) ≤ T + 1 := by
        simp [midxAbs_unitMidx]; omega
      have hw : wirt (unitMidx k) (unitMidx k) (cplx f) 0 = dz k (dzbar k (cplx f)) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      have hre : c ≤ ‖dz k (dzbar k (cplx f)) 0‖ := by
        rw [hc_def]
        exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rw [← hw] at hre
      exact hre.trans ((norm_wirt_le_fullCTnormScalar h2).trans hfM)
    have hK_pos : 1 ≤ nlKAM A M := nlKAM_ge_one A M
    have hinv_norm : ‖((Real.sqrt c)⁻¹ : ℂ)‖ ≤ nlKAM A M := by
      rw [← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hc_sqrt_pos.le), ← Real.sqrt_inv]
      exact (Real.sqrt_le_sqrt ((inv_le_of_inv_le₀ hA hAc).trans (le_max_left A 0))).trans
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hsqrt_norm : ‖(Real.sqrt c : ℂ)‖ ≤ nlKAM A M := by
      rw [Complex.norm_real, Real.norm_of_nonneg hc_sqrt_pos.le]
      exact (Real.sqrt_le_sqrt (hc_le_M.trans (le_max_left M 0))).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))
    have hgen_bound := gen_deriv_bound hT hf hc_pos hc_def hχ0_adm
      (fun μ => (step2 μ).2.2.2.1) (fun μ hμ => (step4 μ hμ).1) hA hAc hfM
    have hcoeff_bound : ∀ μ ∈ Finset.range (T - 1),
        ∀ γ ∈ (midxEq (Fin n) (μ + 1)).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0),
          ‖nlCoeff k (f_seq μ) γ‖ ≤ nlGenBoundRec n T (T - 1) A M := by
      intro μ hμ γ hγ
      have hμ_lt : μ < T - 1 := Finset.mem_range.mp hμ
      have hγ_abs : midxAbs γ = μ + 1 := mem_midxEq.mp (Finset.mem_filter.mp hγ).1
      have hord_γ : midxAbs γ + midxAbs (unitMidx k) ≤ T := by
        rw [hγ_abs, midxAbs_unitMidx]; omega
      unfold nlCoeff
      rw [norm_div, Complex.norm_natCast]
      have hfact1 : (1 : ℝ) ≤ (midxFact γ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (midxFact_pos γ)
      calc ‖wirt γ (unitMidx k) (cplx (f_seq μ)) 0‖ / (midxFact γ : ℝ)
          ≤ ‖wirt γ (unitMidx k) (cplx (f_seq μ)) 0‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hfact1
        _ = ‖wirt γ (unitMidx k) (cplx (f_seq μ)) 0‖ := div_one _
        _ ≤ nlGenBoundRec n T μ A M := hgen_bound μ hμ_lt.le γ (unitMidx k) hord_γ
        _ ≤ nlGenBoundRec n T (T - 1) A M := nlGenBoundRec_mono n T hμ_lt.le A M
    have hgen_nn : 0 ≤ nlGenBoundRec n T (T - 1) A M :=
      zero_le_one.trans (nlGenBoundRec_ge_one n T (T - 1) A M)
    have hχ_k : (fun w : Cn n => χ w k) =
        fun w => ((Real.sqrt c)⁻¹ : ℂ) * w k +
          (-((Real.sqrt c)⁻¹ : ℂ)) * Poly.toFn (H_seq (T - 1)) w := by
      funext w
      simp only [χ, coordShear_apply_self]
      rw [show g w = -((Real.sqrt c)⁻¹ : ℂ) * Poly.toFn (H_seq (T - 1)) w from
        toFn_smul (-((Real.sqrt c)⁻¹ : ℂ)) (H_seq (T - 1)) w]
    have hχInv_k : (fun w : Cn n => χInv w k) =
        fun w => (Real.sqrt c : ℂ) * w k + (1 : ℂ) * Poly.toFn (H_seq (T - 1)) w := by
      funext w
      simp only [χInv, coordShearInv_apply_self]
      rw [show g w = -((Real.sqrt c)⁻¹ : ℂ) * Poly.toFn (H_seq (T - 1)) w from
        toFn_smul (-((Real.sqrt c)⁻¹ : ℂ)) (H_seq (T - 1)) w]
      have hinv_inv : (((Real.sqrt c)⁻¹ : ℂ))⁻¹ = (Real.sqrt c : ℂ) := inv_inv _
      have hmul1 : (Real.sqrt c : ℂ) * ((Real.sqrt c)⁻¹ : ℂ) = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc_sqrt_pos.ne')
      rw [hinv_inv]
      calc (Real.sqrt c : ℂ) * (w k - -((Real.sqrt c)⁻¹ : ℂ) * Poly.toFn (H_seq (T - 1)) w)
          = (Real.sqrt c : ℂ) * w k +
              ((Real.sqrt c : ℂ) * ((Real.sqrt c)⁻¹ : ℂ)) * Poly.toFn (H_seq (T - 1)) w := by ring
        _ = (Real.sqrt c : ℂ) * w k + 1 * Poly.toFn (H_seq (T - 1)) w := by rw [hmul1]
    have hχ_other : ∀ j : Fin n, j ≠ k → ∀ ν : Fin n → ℕ, midxAbs ν ≤ T →
        ∀ z ∈ closedPolydiscR n 8, ‖wirt ν 0 (fun w => χ w j) z‖ ≤ 8 := by
      intro j hjk ν _ z hz
      have heq : (fun w : Cn n => χ w j) = fun w => (1 : ℂ) * w j := by
        funext w; rw [coordShear_apply_ne hjk, one_mul]
      rw [heq]
      exact (norm_wirt_linear_coord_closedPolydiscR j 1 ν hz).trans (by simp)
    have hχInv_other : ∀ j : Fin n, j ≠ k → ∀ ν : Fin n → ℕ, midxAbs ν ≤ T →
        ∀ z ∈ closedPolydiscR n 8, ‖wirt ν 0 (fun w => χInv w j) z‖ ≤ 8 := by
      intro j hjk ν _ z hz
      have heq : (fun w : Cn n => χInv w j) = fun w => (1 : ℂ) * w j := by
        funext w; rw [coordShearInv_apply_ne hjk, one_mul]
      rw [heq]
      exact (norm_wirt_linear_coord_closedPolydiscR j 1 ν hz).trans (by simp)
    have hχ_norm := CTnorm_shear_poly_le k f c χ ((Real.sqrt c)⁻¹ : ℂ) (-((Real.sqrt c)⁻¹ : ℂ))
      8 (nlKAM A M) (nlKAM A M) (nlGenBoundRec n T (T - 1) A M)
      (by norm_num) (by linarith) (by linarith) hgen_nn
      hχ_other hχ_k hinv_norm (by simpa [norm_neg] using hinv_norm)
      (nlState_snd_eq_sum k f c (T - 1)) hcoeff_bound
    have hχInv_norm := CTnorm_shear_poly_le k f c χInv (Real.sqrt c : ℂ) (1 : ℂ)
      8 (nlKAM A M) (nlKAM A M) (nlGenBoundRec n T (T - 1) A M)
      (by norm_num) (by linarith) (by linarith) hgen_nn
      hχInv_other hχInv_k hsqrt_norm (by simpa using hK_pos)
      (nlState_snd_eq_sum k f c (T - 1)) hcoeff_bound
    have h8 : 8 ≤ 8 * nlKAM A M + nlKAM A M * nlPolyConst n T * nlGenBoundRec n T (T - 1) A M := by
      have hP := nlPolyConst_nonneg n T
      nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ nlKAM A M) hP) hgen_nn]
    rw [max_eq_right h8] at hχ_norm hχInv_norm
    unfold nlCGen
    linarith
  exact ⟨hg_hol, hg_zero, hg_tail, hg_deg, hg_dz,
    ⟨hχ_adm_pair.1, hχ_adm_pair.2.1, hχ_L, hχ_R⟩,
    ⟨hP1_final, hP2_final⟩, h_cgen⟩

private theorem nlStep7 {n T : ℕ} (hT : 2 ≤ T) {k : Fin n} (hk : 1 ≤ k.val)
    {f : Cn n → ℝ} (hf : ContDiffAt ℝ (T + 1 : ℕ) f 0)
    (hf_P1 : SatisfiesP1 T f)
    (hf_P2 : ∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j f)
    {c : ℝ} (hc_pos : 0 < c) (hc_def : c = (dz k (dzbar k (cplx f)) 0).re) :
    ∀ {M η : ℝ},
      fullCTnormScalar (T + 1) {0} (cplx f) ≤ M →
      |c - 1| ≤ η →
      η ≤ 1 / 2 →
      (∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T - 1 →
        (∀ i : Fin n, i ≤ k → α i = 0) →
        ‖wirt α 0 (dzbar k (cplx f)) 0‖ ≤ η) →
      ∀ μ : ℕ, μ ≤ T - 1 →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T - 1 →
          (∀ i : Fin n, i ≤ k → α i = 0) →
          ‖wirt α (unitMidx k) (cplx (nlState k f c μ).1) 0‖ ≤ nlEtaBoundRec n T μ M * η := by
  have hc_sqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hc_inv_ne : ((Real.sqrt c : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hc_sqrt_pos.ne')
  have hχ0_adm : AdmissibleMap k (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) :=
    (AdmissibleMap.coordShear k hc_inv_ne isHolPolyFn_zero rfl (fun _ _ _ => rfl)).1
  let f_seq : ℕ → (Cn n → ℝ) := fun μ => (nlState k f c μ).1
  have step2 := nlStep2 k f c
  have step4 := nlStep4 hT hk hf hf_P1 hf_P2 hc_pos hc_def
  intro M η hfM hc1 hη hf_eta μ hμ
  obtain ⟨_, _, hinv_le, hc_ge, hη_nn⟩ := sqrt_near_one_bounds hc1 hη
  have hgen_bound := gen_deriv_bound hT hf hc_pos hc_def hχ0_adm
    (fun μ' => (step2 μ').2.2.2.1) (fun μ' hμ' => (step4 μ' hμ').1)
    (by norm_num : (0 : ℝ) < 2) hc_ge hfM
  induction μ with
  | zero =>
      intro α hα1 hαT hαk
      have hfc : ContDiffAt ℝ (T : ℕ) (cplx f) 0 :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp 0
          (hf.of_le (by exact_mod_cast Nat.le_succ T))
      have hord : midxAbs α + midxAbs (unitMidx k) ≤ T := by
        rw [midxAbs_unitMidx]; omega
      have h_id_exp : wirt α (unitMidx k) (cplx f) 0 =
          ∑ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
            (t.coeff : ℂ) * wirt t.α t.β (cplx f) 0 * t.holProd _root_.id 0 *
              t.antiProd _root_.id 0 :=
        Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
          differentiable_id.differentiableOn rfl hfc hord
      have h_χ0_exp : wirt α (unitMidx k) (cplx (f_seq 0)) 0 =
          ∑ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
            (t.coeff : ℂ) * wirt t.α t.β (cplx f) 0 *
              t.holProd (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) 0 *
              t.antiProd (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) 0 := by
        change wirt α (unitMidx k) (cplx f ∘ coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) 0 = _
        exact Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
          hχ0_adm.differentiable.differentiableOn hχ0_adm.map_zero hfc hord
      have hdz_χ0 : ∀ r : Fin n, dz k (fun y => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y r) 0 =
          if r = k then ((Real.sqrt c)⁻¹ : ℂ) else 0 := by
        intro r
        by_cases hrk : r = k
        · subst hrk
          have heq : (fun y : Cn n => coordShear r ((Real.sqrt c)⁻¹ : ℂ) 0 y r) =
              ((Real.sqrt c)⁻¹ : ℂ) • (fun y : Cn n => y r) := by
            funext y; simp [coordShear]
          rw [heq, dz_smul, dz_coord]; simp
        · have heq : (fun y : Cn n => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y r) = fun y => y r :=
            funext fun y => coordShear_apply_ne hrk _ _ y
          rw [heq, dz_coord]; simp [hrk]
      have h_eq_mul : wirt α (unitMidx k) (cplx (f_seq 0)) 0 =
          ((Real.sqrt c)⁻¹ : ℂ) * wirt α (unitMidx k) (cplx f) 0 := by
        rw [h_χ0_exp, h_id_exp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hhol : t.holProd (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) 0 = t.holProd _root_.id 0 := by
          change Catlin.Standard.Holomorphic.prodK (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) t.holBlocks 0 =
            Catlin.Standard.Holomorphic.prodK _root_.id t.holBlocks 0
          unfold Catlin.Standard.Holomorphic.prodK
          congr 1
          refine _root_.List.map_congr_left fun b hb => ?_
          have hsum := Catlin.Cited.faaTerms_holBlocks_sum ht
          have hmem : b.1 ∈ t.holBlocks.map Prod.fst := _root_.List.mem_map.mpr ⟨b, hb, rfl⟩
          have hbk_zero : b.1 k = 0 := by
            have := midx_mem_le_sum hmem k
            rw [hsum, hαk k le_rfl] at this
            omega
          by_cases hbk : b.2 = k
          · change wirt b.1 0 (fun y => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y b.2) 0 =
              wirt b.1 0 (fun y : Cn n => y b.2) 0
            rw [hbk]
            have heq : (fun y : Cn n => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y k) =
                ((Real.sqrt c)⁻¹ : ℂ) • (fun y : Cn n => y k) := by
              funext y; simp [coordShear]
            rw [heq, wirt_smul, Pi.smul_apply, smul_eq_mul, wirt_coord_zero]
            have hne : b.1 ≠ unitMidx k := fun h => by
              have := congrFun h k
              rw [hbk_zero, unitMidx_self] at this
              exact zero_ne_one this
            simp [hne]
          · change wirt b.1 0 (fun y => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y b.2) 0 =
              wirt b.1 0 (fun y : Cn n => y b.2) 0
            have heq : (fun y : Cn n => coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0 y b.2) = fun y => y b.2 :=
              funext fun y => coordShear_apply_ne hbk _ _ y
            rw [heq]
        have hanti : t.antiProd (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0) 0 =
            ((Real.sqrt c)⁻¹ : ℂ) * t.antiProd _root_.id 0 := by
          obtain ⟨r, hblocks, htβ, hprod1⟩ :=
            (antiProd_unitMidx k ht (coordShear k ((Real.sqrt c)⁻¹ : ℂ) 0)).1
          have hprod2 : t.antiProd _root_.id 0 = conj (dz k (fun y : Cn n => y r) 0) := by
            rw [show t.antiProd _root_.id 0 = conj (wirt (Pi.single k 1) 0 (fun y : Cn n => y r) 0) from by
              change Catlin.Standard.Holomorphic.antiProdK _root_.id t.antiBlocks 0 = _
              rw [hblocks, Catlin.Standard.Holomorphic.antiProdK_cons,
                Catlin.Standard.Holomorphic.antiProdK_nil, mul_one]; rfl]
            rw [Catlin.Standard.Holomorphic.wirt_single_left k]
          rw [hprod1, hprod2, hdz_χ0 r, dz_coord]
          by_cases hrk : r = k
          · subst hrk
            have hconj : conj ((Real.sqrt c : ℂ)⁻¹) = (Real.sqrt c : ℂ)⁻¹ := by
              rw [← Complex.ofReal_inv, Complex.conj_ofReal]
            simp [hconj]
          · simp [hrk]
        rw [hhol, hanti]
        ring
      rw [h_eq_mul, norm_mul, wirt_single_bar_eq]
      have hnorm_c : ‖((Real.sqrt c)⁻¹ : ℂ)‖ ≤ 2 := by
        rw [← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hc_sqrt_pos.le)]
        exact hinv_le
      exact (mul_le_mul hnorm_c (hf_eta α hα1 hαT hαk) (norm_nonneg _) (by norm_num)).trans_eq
        (by simp [nlEtaBoundRec])
  | succ μ ih =>
      intro α hα1 hαT hαk
      have ih' := ih (Nat.le_of_succ_le hμ)
      have hμ_cd : ContDiffAt ℝ (T : ℕ) (cplx (f_seq μ)) 0 :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp 0
          ((step4 μ (Nat.le_of_succ_le hμ)).1.of_le (by exact_mod_cast Nat.le_succ T))
      have hord : midxAbs α + midxAbs (unitMidx k) ≤ T := by
        rw [midxAbs_unitMidx]; omega
      set C_next := nlStepPoly k (μ + 1) (f_seq μ)
      set χ_next := coordShear k 1 (fun z => -Poly.toFn C_next z)
      obtain ⟨_, _, _, hadm, _, hwirtC⟩ := step2 μ
      have hdz_χ : ∀ r : Fin n, dz k (fun y => χ_next y r) 0 = if r = k then 1 else 0 := by
        intro r
        by_cases hrk : r = k
        · subst hrk
          have heq : (fun y : Cn n => χ_next y r) = (fun y => y r) - Poly.toFn C_next := by
            funext y; simp [χ_next, coordShear, sub_eq_add_neg]
          have hC_dz : dz r (Poly.toFn C_next) 0 = 0 := by
            rw [← wirt_unitMidx_left, Poly.wirt_toFn_zero, zcoeff_nlStepPoly]
            have hnot : ¬ (midxAbs (unitMidx r) = μ + 1 ∧ ∀ i : Fin n, i ≤ r → unitMidx r i = 0) := by
              rintro ⟨_, hzero⟩
              have := hzero r le_rfl
              simp [unitMidx] at this
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
          have h1 : DifferentiableAt ℝ (fun y : Cn n => y r) 0 :=
            ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
          have h2 : DifferentiableAt ℝ (Poly.toFn C_next) 0 :=
            (Poly.contDiff_toFn_real (k := ∞) C_next).differentiable (by simp) 0
          rw [heq, dz_sub r h1 h2, dz_coord, hC_dz]
          simp
        · have heq : (fun y : Cn n => χ_next y r) = fun y => y r := by
            funext y; exact coordShear_apply_ne hrk _ _ y
          rw [heq, dz_coord]
      have h_id_exp : wirt α (unitMidx k) (cplx (f_seq μ)) 0 =
          ∑ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
            (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 * t.holProd _root_.id 0 *
              t.antiProd _root_.id 0 :=
        Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
          differentiable_id.differentiableOn rfl hμ_cd hord
      have h_χ_exp : wirt α (unitMidx k) (cplx (f_seq (μ + 1))) 0 =
          ∑ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
            (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 * t.holProd χ_next 0 *
              t.antiProd χ_next 0 := by
        rw [show f_seq (μ + 1) = (nlState k f c (μ + 1)).1 from rfl, nlState_comp_step,
          show (nlState k f c μ).1 = f_seq μ from rfl]
        exact Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
          hadm.differentiable.differentiableOn hadm.map_zero hμ_cd hord
      have h_anti_eq : ∀ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
          t.antiProd χ_next 0 = t.antiProd _root_.id 0 := by
        intro t ht
        have h1 := (antiProd_unitMidx k ht χ_next).2 hdz_χ
        have h2 := (antiProd_unitMidx k ht _root_.id).2 fun r => by
          change dz k (fun y : Cn n => y r) 0 = if r = k then 1 else 0
          rw [dz_coord]
        rw [h1, h2]
      have hdiff_eq :
          wirt α (unitMidx k) (cplx (f_seq (μ + 1))) 0 - wirt α (unitMidx k) (cplx (f_seq μ)) 0 =
          ∑ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
            (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 *
              (t.holProd χ_next 0 - t.holProd _root_.id 0) * t.antiProd χ_next 0 := by
        rw [h_χ_exp, h_id_exp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [h_anti_eq t ht]
        ring
      have hfb := (Catlin.Cited.faaDiBruno isOpen_univ isOpen_univ hadm.differentiable.differentiableOn
        (fun _ _ => Set.mem_univ _)
        (contDiffOn_const : ContDiffOn ℝ (T : ℕ) (fun _ : Cn n => (0 : ℂ)) Set.univ)).1 hord
      obtain ⟨hcard, hmeta⟩ := hfb
      have hterm_le : ∀ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
          ‖(t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 *
              (t.holProd χ_next 0 - t.holProd _root_.id 0) * t.antiProd χ_next 0‖ ≤
            (Catlin.Cited.faaDiBrunoBound n T : ℝ) * nlGenBoundRec n T μ 2 M *
              ((nlEtaBoundRec n T μ M * η) * (1 + nlGenBoundRec n T μ 2 M) ^ T) := by
        intro t ht
        obtain ⟨_, hcoeff_le, hhol_nz, _, hhol_sum, _, _, _, hα_le, _, hβ_le, _⟩ := hmeta t ht
        have hblock_info : ∀ b ∈ t.holBlocks, (∀ i : Fin n, i ≤ k → b.1 i = 0) ∧
            1 ≤ midxAbs b.1 ∧ midxAbs b.1 ≤ midxAbs α := by
          intro b hb
          have hmem : b.1 ∈ t.holBlocks.map Prod.fst := _root_.List.mem_map.mpr ⟨b, hb, rfl⟩
          have hb_le : ∀ i : Fin n, b.1 i ≤ α i := fun i => by
            simpa [hhol_sum] using midx_mem_le_sum hmem i
          have hb_zero : ∀ i : Fin n, i ≤ k → b.1 i = 0 := fun i hi => by
            have := hb_le i; rw [hαk i hi] at this; omega
          have hb_ne : b.1 ≠ 0 := hhol_nz b hb
          have hb_pos : 1 ≤ midxAbs b.1 := by
            by_contra hlt
            have h0 : midxAbs b.1 = 0 := by omega
            apply hb_ne; funext i; exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
          exact ⟨hb_zero, hb_pos, Finset.sum_le_sum fun i _ => hb_le i⟩
        have hblock_gen : ∀ b ∈ t.holBlocks,
            ‖wirt b.1 0 (fun y => χ_next y b.2) 0‖ ≤ 1 + nlGenBoundRec n T μ 2 M := by
          intro b hb
          obtain ⟨hb_zero, _, hb_abs⟩ := hblock_info b hb
          by_cases hbk : b.2 = k
          · rw [hbk]
            have heq : (fun y : Cn n => χ_next y k) = (fun y => y k) - Poly.toFn C_next := by
              funext y; simp [χ_next, coordShear, sub_eq_add_neg]
            have hsm1 : SmoothNear (fun y : Cn n => y k) 0 :=
              SmoothNear.of_contDiff
                ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff 0
            have hsm2 : SmoothNear (Poly.toFn C_next) 0 := Poly.smoothNear_toFn C_next 0
            rw [heq, wirt_sub b.1 0 hsm1 hsm2, wirt_coord_zero, hwirtC b.1 hb_zero]
            have hy_le : ‖if b.1 = unitMidx k then (1 : ℂ) else 0‖ ≤ 1 := by
              split_ifs <;> norm_num
            have hC_le : ‖if midxAbs b.1 = μ + 1 then wirt b.1 (unitMidx k) (cplx (f_seq μ)) 0 else 0‖ ≤
                nlGenBoundRec n T μ 2 M := by
              split_ifs with heqb
              · have hord_b : midxAbs b.1 + midxAbs (unitMidx k) ≤ T := by
                  rw [heqb, midxAbs_unitMidx]; omega
                exact hgen_bound μ (Nat.le_of_succ_le hμ) b.1 (unitMidx k) hord_b
              · simp [zero_le_one.trans (nlGenBoundRec_ge_one n T μ 2 M)]
            exact (norm_sub_le _ _).trans (add_le_add hy_le hC_le)
          · have heq : (fun y : Cn n => χ_next y b.2) = fun y => y b.2 :=
              funext fun y => coordShear_apply_ne hbk _ _ y
            rw [heq, wirt_coord_zero]
            have h1 : ‖if b.1 = unitMidx b.2 then (1 : ℂ) else 0‖ ≤ 1 := by
              split_ifs <;> norm_num
            linarith [nlGenBoundRec_ge_one n T μ 2 M]
        have hdiff_prod : ‖t.holProd χ_next 0 - t.holProd _root_.id 0‖ ≤
            (nlEtaBoundRec n T μ M * η) * (1 + nlGenBoundRec n T μ 2 M) ^ T := by
          by_cases hex : ∃ b₀ ∈ t.holBlocks, b₀.2 = k ∧ midxAbs b₀.1 = μ + 1
          · obtain ⟨b₀, hb₀, hb₀k, hb₀abs⟩ := hex
            have hid0 : t.holProd _root_.id 0 = 0 := by
              refine t.holProd_eq_zero_of_mem hb₀ ?_
              change wirt b₀.1 0 (fun y : Cn n => y b₀.2) 0 = 0
              rw [hb₀k, wirt_coord_zero]
              have hne : b₀.1 ≠ unitMidx k := fun h => by
                have := congrFun h k
                rw [(hblock_info b₀ hb₀).1 k le_rfl, unitMidx_self] at this
                exact zero_ne_one this
              simp [hne]
            rw [hid0, sub_zero]
            have hb₀_sp : ‖wirt b₀.1 0 (fun y => χ_next y b₀.2) 0‖ ≤ nlEtaBoundRec n T μ M * η := by
              rw [hb₀k]
              have heq : (fun y : Cn n => χ_next y k) = (fun y => y k) - Poly.toFn C_next := by
                funext y; simp [χ_next, coordShear, sub_eq_add_neg]
              have hsm1 : SmoothNear (fun y : Cn n => y k) 0 :=
                SmoothNear.of_contDiff
                  ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff 0
              have hsm2 : SmoothNear (Poly.toFn C_next) 0 := Poly.smoothNear_toFn C_next 0
              have hyk0 : wirt b₀.1 0 (fun y : Cn n => y k) 0 = 0 := by
                rw [wirt_coord_zero]
                have hne : b₀.1 ≠ unitMidx k := fun h => by
                  have := congrFun h k
                  rw [(hblock_info b₀ hb₀).1 k le_rfl, unitMidx_self] at this
                  exact zero_ne_one this
                simp [hne]
              rw [heq, wirt_sub b₀.1 0 hsm1 hsm2, hyk0, zero_sub,
                hwirtC b₀.1 (hblock_info b₀ hb₀).1]
              simp only [hb₀abs, ↓reduceIte, norm_neg]
              exact ih' b₀.1 (hblock_info b₀ hb₀).2.1 (by rw [hb₀abs]; exact hμ)
                (hblock_info b₀ hb₀).1
            have hgen_1 : 1 ≤ 1 + nlGenBoundRec n T μ 2 M := by
              linarith [nlGenBoundRec_ge_one n T μ 2 M]
            have hsp_nn : 0 ≤ nlEtaBoundRec n T μ M * η :=
              mul_nonneg (nlEtaBoundRec_pos n T μ M).le hη_nn
            have hprod_le := norm_list_prod_le_special b₀ (nlEtaBoundRec n T μ M * η)
              (1 + nlGenBoundRec n T μ 2 M) hsp_nn hgen_1
              (fun b => wirt b.1 0 (fun y => χ_next y b.2) 0) hb₀ hb₀_sp hblock_gen
            have hlenT : t.holBlocks.length ≤ T := by
              rw [← t.midxAbs_α]
              exact (hα_le.trans hαT).trans (Nat.sub_le T 1)
            exact hprod_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgen_1 hlenT) hsp_nn)
          · push Not at hex
            have heq_prod : t.holProd χ_next 0 = t.holProd _root_.id 0 := by
              change Catlin.Standard.Holomorphic.prodK χ_next t.holBlocks 0 =
                Catlin.Standard.Holomorphic.prodK _root_.id t.holBlocks 0
              unfold Catlin.Standard.Holomorphic.prodK
              congr 1
              refine _root_.List.map_congr_left fun b hb => ?_
              change wirt b.1 0 (fun y => χ_next y b.2) 0 = wirt b.1 0 (fun y : Cn n => y b.2) 0
              by_cases hbk : b.2 = k
              · have hne_abs : midxAbs b.1 ≠ μ + 1 := hex b hb hbk
                have heq : (fun y : Cn n => χ_next y k) = (fun y => y k) - Poly.toFn C_next := by
                  funext y; simp [χ_next, coordShear, sub_eq_add_neg]
                have hsm1 : SmoothNear (fun y : Cn n => y k) 0 :=
                  SmoothNear.of_contDiff
                    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff 0
                have hsm2 : SmoothNear (Poly.toFn C_next) 0 := Poly.smoothNear_toFn C_next 0
                rw [hbk, heq, wirt_sub b.1 0 hsm1 hsm2, hwirtC b.1 (hblock_info b hb).1]
                simp [hne_abs]
              · have heq : (fun y : Cn n => χ_next y b.2) = fun y => y b.2 :=
                  funext fun y => coordShear_apply_ne hbk _ _ y
                rw [heq]
            rw [heq_prod, sub_self, norm_zero]
            have hgen_1 : 0 ≤ 1 + nlGenBoundRec n T μ 2 M := by
              linarith [nlGenBoundRec_ge_one n T μ 2 M]
            exact mul_nonneg (mul_nonneg (nlEtaBoundRec_pos n T μ M).le hη_nn)
              (pow_nonneg hgen_1 _)
        have hanti_le : ‖t.antiProd χ_next 0‖ ≤ 1 := by
          rw [(antiProd_unitMidx k ht χ_next).2 hdz_χ]
          split_ifs <;> norm_num
        have hf_le : ‖wirt t.α t.β (cplx (f_seq μ)) 0‖ ≤ nlGenBoundRec n T μ 2 M :=
          hgen_bound μ (Nat.le_of_succ_le hμ) t.α t.β (by
            have := Nat.add_le_add hα_le hβ_le
            rw [midxAbs_unitMidx] at this
            omega)
        have hcoeffR : (t.coeff : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
          exact_mod_cast hcoeff_le
        have hgen_nn : 0 ≤ nlGenBoundRec n T μ 2 M :=
          zero_le_one.trans (nlGenBoundRec_ge_one n T μ 2 M)
        have hrhs_nn : 0 ≤ (nlEtaBoundRec n T μ M * η) * (1 + nlGenBoundRec n T μ 2 M) ^ T := by
          have h1 : 0 ≤ 1 + nlGenBoundRec n T μ 2 M := by linarith
          exact mul_nonneg (mul_nonneg (nlEtaBoundRec_pos n T μ M).le hη_nn) (pow_nonneg h1 _)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
        calc (t.coeff : ℝ) * ‖wirt t.α t.β (cplx (f_seq μ)) 0‖ *
              ‖t.holProd χ_next 0 - t.holProd _root_.id 0‖ * ‖t.antiProd χ_next 0‖
            ≤ ((Catlin.Cited.faaDiBrunoBound n T : ℝ) * nlGenBoundRec n T μ 2 M) *
                ((nlEtaBoundRec n T μ M * η) * (1 + nlGenBoundRec n T μ 2 M) ^ T) * 1 := by
              refine mul_le_mul (mul_le_mul (mul_le_mul hcoeffR hf_le (norm_nonneg _) (Nat.cast_nonneg _))
                hdiff_prod (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hgen_nn))
                hanti_le (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hgen_nn) hrhs_nn)
          _ = (Catlin.Cited.faaDiBrunoBound n T : ℝ) * nlGenBoundRec n T μ 2 M *
                ((nlEtaBoundRec n T μ M * η) * (1 + nlGenBoundRec n T μ 2 M) ^ T) := by ring
      have hdiff_norm :
          ‖wirt α (unitMidx k) (cplx (f_seq (μ + 1))) 0 - wirt α (unitMidx k) (cplx (f_seq μ)) 0‖ ≤
            ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * nlGenBoundRec n T μ 2 M *
              (1 + nlGenBoundRec n T μ 2 M) ^ T) * (nlEtaBoundRec n T μ M * η) := by
        rw [hdiff_eq]
        have hgen_nn : 0 ≤ nlGenBoundRec n T μ 2 M :=
          zero_le_one.trans (nlGenBoundRec_ge_one n T μ 2 M)
        have hrhs_nn : 0 ≤ (nlEtaBoundRec n T μ M * η) * (1 + nlGenBoundRec n T μ 2 M) ^ T := by
          have h1 : 0 ≤ 1 + nlGenBoundRec n T μ 2 M := by linarith
          exact mul_nonneg (mul_nonneg (nlEtaBoundRec_pos n T μ M).le hη_nn) (pow_nonneg h1 _)
        have hcardR : ((Catlin.Cited.faaTerms n n α (unitMidx k)).card : ℝ) ≤
            (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by exact_mod_cast hcard
        calc ‖∑ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
                (t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 *
                  (t.holProd χ_next 0 - t.holProd _root_.id 0) * t.antiProd χ_next 0‖
            ≤ ∑ t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
                ‖(t.coeff : ℂ) * wirt t.α t.β (cplx (f_seq μ)) 0 *
                  (t.holProd χ_next 0 - t.holProd _root_.id 0) * t.antiProd χ_next 0‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _t ∈ Catlin.Cited.faaTerms n n α (unitMidx k),
                (Catlin.Cited.faaDiBrunoBound n T : ℝ) * nlGenBoundRec n T μ 2 M *
                  ((nlEtaBoundRec n T μ M * η) * (1 + nlGenBoundRec n T μ 2 M) ^ T) :=
              Finset.sum_le_sum hterm_le
          _ = ((Catlin.Cited.faaTerms n n α (unitMidx k)).card : ℝ) *
                ((Catlin.Cited.faaDiBrunoBound n T : ℝ) * nlGenBoundRec n T μ 2 M *
                  ((nlEtaBoundRec n T μ M * η) * (1 + nlGenBoundRec n T μ 2 M) ^ T)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) *
                ((Catlin.Cited.faaDiBrunoBound n T : ℝ) * nlGenBoundRec n T μ 2 M *
                  ((nlEtaBoundRec n T μ M * η) * (1 + nlGenBoundRec n T μ 2 M) ^ T)) :=
              mul_le_mul_of_nonneg_right hcardR
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hgen_nn) hrhs_nn)
          _ = ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * nlGenBoundRec n T μ 2 M *
                (1 + nlGenBoundRec n T μ 2 M) ^ T) * (nlEtaBoundRec n T μ M * η) := by ring
      have htri : ‖wirt α (unitMidx k) (cplx (f_seq (μ + 1))) 0‖ ≤
          ‖wirt α (unitMidx k) (cplx (f_seq μ)) 0‖ +
            ‖wirt α (unitMidx k) (cplx (f_seq (μ + 1))) 0 - wirt α (unitMidx k) (cplx (f_seq μ)) 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (wirt α (unitMidx k) (cplx (f_seq μ)) 0)
          (wirt α (unitMidx k) (cplx (f_seq (μ + 1))) 0 - wirt α (unitMidx k) (cplx (f_seq μ)) 0)
      calc ‖wirt α (unitMidx k) (cplx (f_seq (μ + 1))) 0‖
          ≤ nlEtaBoundRec n T μ M * η +
              ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * nlGenBoundRec n T μ 2 M *
                (1 + nlGenBoundRec n T μ 2 M) ^ T) * (nlEtaBoundRec n T μ M * η) :=
            htri.trans (add_le_add (ih' α hα1 hαT hαk) hdiff_norm)
        _ = nlEtaBoundRec n T (μ + 1) M * η := by
            change _ = (nlEtaBoundRec n T μ M * (1 + (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 *
              nlGenBoundRec n T μ 2 M * (1 + nlGenBoundRec n T μ 2 M) ^ T)) * η
            ring

private theorem nlStep10 {n T : ℕ} (hT : 2 ≤ T) {k : Fin n} (hk : 1 ≤ k.val)
    {f : Cn n → ℝ} (hf : ContDiffAt ℝ (T + 1 : ℕ) f 0)
    (hf_P1 : SatisfiesP1 T f)
    (hf_P2 : ∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j f)
    {c : ℝ} (hc_pos : 0 < c) (hc_def : c = (dz k (dzbar k (cplx f)) 0).re) :
    let g : Cn n → ℂ := Poly.toFn ((-((Real.sqrt c)⁻¹ : ℂ)) • (nlState k f c (T - 1)).2)
    let χ : Cn n → Cn n := coordShear k ((Real.sqrt c)⁻¹ : ℂ) g
    let χInv : Cn n → Cn n := coordShearInv k ((Real.sqrt c)⁻¹ : ℂ) g
    ∀ {M η : ℝ},
      fullCTnormScalar (T + 1) {0} (cplx f) ≤ M →
      |c - 1| ≤ η →
      η ≤ 1 / 2 →
      (∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T - 1 →
        (∀ i : Fin n, i ≤ k → α i = 0) →
        ‖wirt α 0 (dzbar k (cplx f)) 0‖ ≤ η) →
      CTnorm T (closedPolydiscR n 8) (χ - _root_.id) ≤ nlCEta n T M * η ∧
      CTnorm T (closedPolydiscR n 8) (χInv - _root_.id) ≤ nlCEta n T M * η := by
  dsimp only
  have hc_sqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  let f_seq : ℕ → (Cn n → ℝ) := fun μ => (nlState k f c μ).1
  let H_seq : ℕ → Poly (Fin n) := fun μ => (nlState k f c μ).2
  let gPoly : Poly (Fin n) := (-((Real.sqrt c)⁻¹ : ℂ)) • H_seq (T - 1)
  let g : Cn n → ℂ := Poly.toFn gPoly
  let χ : Cn n → Cn n := coordShear k ((Real.sqrt c)⁻¹ : ℂ) g
  let χInv : Cn n → Cn n := coordShearInv k ((Real.sqrt c)⁻¹ : ℂ) g
  -- Blueprint Step 9: Polynomial representation and O(η) coefficient bounds for χ - id and χ⁻¹ - id
  have step9 :
      ∀ {M η : ℝ},
        fullCTnormScalar (T + 1) {0} (cplx f) ≤ M →
        |c - 1| ≤ η →
        η ≤ 1 / 2 →
        (∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T - 1 →
          (∀ i : Fin n, i ≤ k → α i = 0) →
          ‖wirt α 0 (dzbar k (cplx f)) 0‖ ≤ η) →
        (∀ z : Cn n, ∀ j : Fin n, j ≠ k →
          ((χ - _root_.id : Cn n → Cn n) z) j = 0 ∧ ((χInv - _root_.id : Cn n → Cn n) z) j = 0) ∧
        (∀ z : Cn n, ((χ - _root_.id : Cn n → Cn n) z) k = (((Real.sqrt c)⁻¹ : ℂ) - 1) * z k + g z) ∧
        (∀ z : Cn n, ((χInv - _root_.id : Cn n → Cn n) z) k = ((Real.sqrt c : ℂ) - 1) * z k + Poly.toFn (H_seq (T - 1)) z) ∧
        ‖(((Real.sqrt c)⁻¹ : ℂ) - 1)‖ ≤ 2 * η ∧
        ‖((Real.sqrt c : ℂ) - 1)‖ ≤ η ∧
        ∀ μ ∈ Finset.range (T - 1),
          ∀ γ ∈ (midxEq (Fin n) (μ + 1)).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0),
            ‖nlCoeff k (f_seq μ) γ‖ ≤ nlEtaBoundRec n T (T - 1) M * η := by
    intro M η hfM hc1 hη hf_eta
    obtain ⟨hinv_sub, hsqrt_sub, _, _, hη_nn⟩ := sqrt_near_one_bounds hc1 hη
    have hother : ∀ z : Cn n, ∀ j : Fin n, j ≠ k →
        ((χ - _root_.id : Cn n → Cn n) z) j = 0 ∧
        ((χInv - _root_.id : Cn n → Cn n) z) j = 0 := by
      intro z j hjk
      change χ z j - z j = 0 ∧ χInv z j - z j = 0
      rw [coordShear_apply_ne hjk, coordShearInv_apply_ne hjk, sub_self]
      exact ⟨rfl, rfl⟩
    have hχk : ∀ z : Cn n, ((χ - _root_.id : Cn n → Cn n) z) k =
        (((Real.sqrt c)⁻¹ : ℂ) - 1) * z k + g z := by
      intro z
      change χ z k - z k = _
      rw [coordShear_apply_self]
      ring
    have hχInvk : ∀ z : Cn n, ((χInv - _root_.id : Cn n → Cn n) z) k =
        ((Real.sqrt c : ℂ) - 1) * z k + Poly.toFn (H_seq (T - 1)) z := by
      intro z
      change χInv z k - z k = _
      rw [coordShearInv_apply_self]
      have hgw : g z = -((Real.sqrt c)⁻¹ : ℂ) * Poly.toFn (H_seq (T - 1)) z :=
        toFn_smul (-((Real.sqrt c)⁻¹ : ℂ)) (H_seq (T - 1)) z
      have hinv_inv : (((Real.sqrt c)⁻¹ : ℂ))⁻¹ = (Real.sqrt c : ℂ) := inv_inv _
      have hmul1 : (Real.sqrt c : ℂ) * ((Real.sqrt c)⁻¹ : ℂ) = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc_sqrt_pos.ne')
      rw [hgw, hinv_inv]
      calc (Real.sqrt c : ℂ) * (z k - -((Real.sqrt c)⁻¹ : ℂ) * Poly.toFn (H_seq (T - 1)) z) - z k
          = ((Real.sqrt c : ℂ) - 1) * z k +
              ((Real.sqrt c : ℂ) * ((Real.sqrt c)⁻¹ : ℂ)) * Poly.toFn (H_seq (T - 1)) z := by ring
        _ = ((Real.sqrt c : ℂ) - 1) * z k + Poly.toFn (H_seq (T - 1)) z := by rw [hmul1, one_mul]
    have hnorm1 : ‖(((Real.sqrt c)⁻¹ : ℂ) - 1)‖ ≤ 2 * η := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
      exact hinv_sub
    have hnorm2 : ‖((Real.sqrt c : ℂ) - 1)‖ ≤ η := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
      exact hsqrt_sub
    have hcoeff_eta : ∀ μ ∈ Finset.range (T - 1),
        ∀ γ ∈ (midxEq (Fin n) (μ + 1)).filter (fun γ => ∀ i : Fin n, i ≤ k → γ i = 0),
          ‖nlCoeff k (f_seq μ) γ‖ ≤ nlEtaBoundRec n T (T - 1) M * η := by
      intro μ hμ γ hγ
      have hμ_lt : μ < T - 1 := Finset.mem_range.mp hμ
      have hγ_abs : midxAbs γ = μ + 1 := mem_midxEq.mp (Finset.mem_filter.mp hγ).1
      have hγ_k : ∀ i : Fin n, i ≤ k → γ i = 0 := (Finset.mem_filter.mp hγ).2
      unfold nlCoeff
      rw [norm_div, Complex.norm_natCast]
      have hfact1 : (1 : ℝ) ≤ (midxFact γ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (midxFact_pos γ)
      have hstep7_γ := nlStep7 hT hk hf hf_P1 hf_P2 hc_pos hc_def hfM hc1 hη hf_eta μ hμ_lt.le γ
        (by rw [hγ_abs]; omega) (by rw [hγ_abs]; omega) hγ_k
      calc ‖wirt γ (unitMidx k) (cplx (f_seq μ)) 0‖ / (midxFact γ : ℝ)
          ≤ ‖wirt γ (unitMidx k) (cplx (f_seq μ)) 0‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hfact1
        _ = ‖wirt γ (unitMidx k) (cplx (f_seq μ)) 0‖ := div_one _
        _ ≤ nlEtaBoundRec n T μ M * η := hstep7_γ
        _ ≤ nlEtaBoundRec n T (T - 1) M * η :=
            mul_le_mul_of_nonneg_right (nlEtaBoundRec_mono n T hμ_lt.le M) hη_nn
    exact ⟨hother, hχk, hχInvk, hnorm1, hnorm2, hcoeff_eta⟩
  -- Blueprint Step 10: C^T(P̄_8) bound for χ - id and χ⁻¹ - id
  have step10 :
      ∀ {M η : ℝ},
        fullCTnormScalar (T + 1) {0} (cplx f) ≤ M →
        |c - 1| ≤ η →
        η ≤ 1 / 2 →
        (∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T - 1 →
          (∀ i : Fin n, i ≤ k → α i = 0) →
          ‖wirt α 0 (dzbar k (cplx f)) 0‖ ≤ η) →
        CTnorm T (closedPolydiscR n 8) (χ - _root_.id) ≤ nlCEta n T M * η ∧
        CTnorm T (closedPolydiscR n 8) (χInv - _root_.id) ≤ nlCEta n T M * η := by
    intro M η hfM hc1 hη hf_eta
    obtain ⟨hother, hχk, hχInvk, hnorm1, hnorm2, hcoeff_eta⟩ := step9 hfM hc1 hη hf_eta
    obtain ⟨_, _, hinv_le, _, hη_nn⟩ := sqrt_near_one_bounds hc1 hη
    have hinv_norm : ‖-((Real.sqrt c)⁻¹ : ℂ)‖ ≤ 2 := by
      rw [norm_neg, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hc_sqrt_pos.le)]
      exact hinv_le
    have hcoeff_nn : 0 ≤ nlEtaBoundRec n T (T - 1) M * η :=
      mul_nonneg (nlEtaBoundRec_pos n T (T - 1) M).le hη_nn
    have hχ_k_eq : (fun w : Cn n => ((χ - _root_.id : Cn n → Cn n) w) k) =
        fun w => (((Real.sqrt c)⁻¹ : ℂ) - 1) * w k +
          (-((Real.sqrt c)⁻¹ : ℂ)) * Poly.toFn (H_seq (T - 1)) w := by
      funext w
      rw [hχk w]
      dsimp only [g, gPoly]
      rw [toFn_smul]
    have hχInv_k_eq : (fun w : Cn n => ((χInv - _root_.id : Cn n → Cn n) w) k) =
        fun w => ((Real.sqrt c : ℂ) - 1) * w k + (1 : ℂ) * Poly.toFn (H_seq (T - 1)) w := by
      funext w
      rw [hχInvk w, one_mul]
    have hw0 : (0 : Cn n → ℂ) = (0 : ℂ) • (0 : Cn n → ℂ) := by funext w; simp
    have hχ_other : ∀ j : Fin n, j ≠ k → ∀ ν : Fin n → ℕ, midxAbs ν ≤ T →
        ∀ z ∈ closedPolydiscR n 8,
          ‖wirt ν 0 (fun w => ((χ - _root_.id : Cn n → Cn n) w) j) z‖ ≤ 0 := by
      intro j hjk ν _ z _
      have h0 : (fun w : Cn n => ((χ - _root_.id : Cn n → Cn n) w) j) = (0 : Cn n → ℂ) := by
        funext w; exact (hother w j hjk).1
      rw [h0, hw0, wirt_smul, Pi.smul_apply, smul_eq_mul, zero_mul, norm_zero]
    have hχInv_other : ∀ j : Fin n, j ≠ k → ∀ ν : Fin n → ℕ, midxAbs ν ≤ T →
        ∀ z ∈ closedPolydiscR n 8,
          ‖wirt ν 0 (fun w => ((χInv - _root_.id : Cn n → Cn n) w) j) z‖ ≤ 0 := by
      intro j hjk ν _ z _
      have h0 : (fun w : Cn n => ((χInv - _root_.id : Cn n → Cn n) w) j) = (0 : Cn n → ℂ) := by
        funext w; exact (hother w j hjk).2
      rw [h0, hw0, wirt_smul, Pi.smul_apply, smul_eq_mul, zero_mul, norm_zero]
    have h1 := CTnorm_shear_poly_le k f c (χ - _root_.id) (((Real.sqrt c)⁻¹ : ℂ) - 1)
      (-((Real.sqrt c)⁻¹ : ℂ)) 0 (2 * η) 2 (nlEtaBoundRec n T (T - 1) M * η)
      le_rfl (by linarith) (by norm_num) hcoeff_nn
      hχ_other hχ_k_eq hnorm1 hinv_norm (nlState_snd_eq_sum k f c (T - 1)) hcoeff_eta
    have h2 := CTnorm_shear_poly_le k f c (χInv - _root_.id) ((Real.sqrt c : ℂ) - 1)
      (1 : ℂ) 0 (2 * η) 2 (nlEtaBoundRec n T (T - 1) M * η)
      le_rfl (by linarith) (by norm_num) hcoeff_nn
      hχInv_other hχInv_k_eq (hnorm2.trans (by linarith)) (by norm_num)
      (nlState_snd_eq_sum k f c (T - 1)) hcoeff_eta
    have hrhs : max (0 : ℝ) (8 * (2 * η) + 2 * nlPolyConst n T * (nlEtaBoundRec n T (T - 1) M * η)) =
        nlCEta n T M * η := by
      have hP := nlPolyConst_nonneg n T
      have hnn : 0 ≤ 8 * (2 * η) + 2 * nlPolyConst n T * (nlEtaBoundRec n T (T - 1) M * η) := by
        nlinarith [mul_nonneg hP hcoeff_nn]
      rw [max_eq_right hnn]
      unfold nlCEta
      ring
    rw [hrhs] at h1 h2
    exact ⟨h1, h2⟩
  exact fun {M η} hfM hc1 hη hf_eta => step10 hfM hc1 hη hf_eta

/-- [c87:aux:W7b-N2] Coordinate-shear normalization of the mixed Levi jet `(P2)` (`∂_{z_k} ∂_{z̄_k} = 1` and `(LJ_k)`) at coordinate `k ≥ 2`, preserving `(P1)` and lower `(P2)` conditions with `C^T(P̄_8)` bounds. -/
theorem normalLevi (n T : ℕ) (hT : 2 ≤ T) :
    ∃ (C_gen : ℝ → ℝ → ℝ) (C : ℝ → ℝ),
      (∀ A M : ℝ, 0 < C_gen A M) ∧
      (∀ M : ℝ, 0 < C M) ∧
      ∀ {k : Fin n}, 1 ≤ k.val →
      ∀ {f : Cn n → ℝ},
        ContDiffAt ℝ (T + 1 : ℕ) f 0 →
        SatisfiesP1 T f →
        (∀ j : Fin n, 1 ≤ j.val → j < k → SatisfiesP2At T j f) →
        0 < (dz k (dzbar k (cplx f)) 0).re →
        let c : ℝ := (dz k (dzbar k (cplx f)) 0).re
        ∃ g : Cn n → ℂ,
          IsHolPolyFn g ∧
          g 0 = 0 ∧
          (∀ z w : Cn n, (∀ i : Fin n, k < i → z i = w i) → g z = g w) ∧
          (∀ ν : Fin n → ℕ, T - 1 < midxAbs ν → wirt ν 0 g = 0) ∧
          (∀ s : Fin n, dz s g 0 =
            if k < s then -(c : ℂ)⁻¹ * dz s (dzbar k (cplx f)) 0 else 0) ∧
          let χ : Cn n → Cn n := coordShear k ((Real.sqrt c)⁻¹ : ℂ) g
          let χInv : Cn n → Cn n := coordShearInv k ((Real.sqrt c)⁻¹ : ℂ) g
          (AdmissibleMap k χ ∧
            AdmissibleMap k χInv ∧
            Function.LeftInverse χInv χ ∧
            Function.RightInverse χInv χ) ∧
          (SatisfiesP1 T (f ∘ χ) ∧
            ∀ j : Fin n, 1 ≤ j.val → j ≤ k → SatisfiesP2At T j (f ∘ χ)) ∧
          (∀ {A M : ℝ},
            0 < A →
            A⁻¹ ≤ c →
            fullCTnormScalar (T + 1) {0} (cplx f) ≤ M →
            CTnorm T (closedPolydiscR n 8) χ +
              CTnorm T (closedPolydiscR n 8) χInv ≤ C_gen A M) ∧
          (∀ {M η : ℝ},
            fullCTnormScalar (T + 1) {0} (cplx f) ≤ M →
            |c - 1| ≤ η →
            η ≤ 1 / 2 →
            (∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T - 1 →
              (∀ i : Fin n, i ≤ k → α i = 0) →
              ‖wirt α 0 (dzbar k (cplx f)) 0‖ ≤ η) →
            CTnorm T (closedPolydiscR n 8) (χ - _root_.id) ≤ C M * η ∧
            CTnorm T (closedPolydiscR n 8) (χInv - _root_.id) ≤ C M * η) := by
  refine ⟨nlCGen n T, nlCEta n T, ?_, ?_, ?_⟩
  · intro A M
    have hK : 1 ≤ nlKAM A M := nlKAM_ge_one A M
    have hG : 1 ≤ nlGenBoundRec n T (T - 1) A M := nlGenBoundRec_ge_one n T (T - 1) A M
    have hP : 0 ≤ nlPolyConst n T := nlPolyConst_nonneg n T
    unfold nlCGen
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ nlKAM A M) hP)
      (by linarith : 0 ≤ nlGenBoundRec n T (T - 1) A M)]
  · intro M
    have hE : 0 < nlEtaBoundRec n T (T - 1) M := nlEtaBoundRec_pos n T (T - 1) M
    have hP : 0 ≤ nlPolyConst n T := nlPolyConst_nonneg n T
    unfold nlCEta
    linarith [mul_nonneg hP hE.le]
  · intro k hk f hf hf_P1 hf_P2 hc_pos
    dsimp only
    set c : ℝ := (dz k (dzbar k (cplx f)) 0).re
    let g : Cn n → ℂ := Poly.toFn ((-((Real.sqrt c)⁻¹ : ℂ)) • (nlState k f c (T - 1)).2)
    let χ : Cn n → Cn n := coordShear k ((Real.sqrt c)⁻¹ : ℂ) g
    let χInv : Cn n → Cn n := coordShearInv k ((Real.sqrt c)⁻¹ : ℂ) g
    have step6 := nlStep6 hT hk hf hf_P1 hf_P2 hc_pos rfl
    exact ⟨g, step6.1, step6.2.1, step6.2.2.1, step6.2.2.2.1, step6.2.2.2.2.1,
      step6.2.2.2.2.2.1, step6.2.2.2.2.2.2.1, step6.2.2.2.2.2.2.2,
      fun {M η} hfM hc1 hη hf_eta => nlStep10 hT hk hf hf_P1 hf_P2 hc_pos rfl hfM hc1 hη hf_eta⟩
end Catlin.C87.W7b
