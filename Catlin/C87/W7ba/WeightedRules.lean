import Catlin.C87.W7ba.WeightedDefs
import Catlin.Cited.PolyCoeff
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Polynomials.PolyDomain

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

private theorem wt_single_left_aux {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    wt μ (Pi.single k 1) 0 = μ k := by
  change (∑ i, (((Pi.single k (1 : ℕ) : Fin n → ℕ) i : ℝ) + ((0 : Fin n → ℕ) i : ℝ)) * μ i) = μ k
  simp [Pi.single_apply]

private theorem wt_single_right_aux {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    wt μ 0 (Pi.single k 1) = μ k := by
  change (∑ i, (((0 : Fin n → ℕ) i : ℝ) + ((Pi.single k (1 : ℕ) : Fin n → ℕ) i : ℝ)) * μ i) = μ k
  simp [Pi.single_apply]

private theorem wt_eq_zero_iff_aux {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    {α β : Fin n → ℕ} : wt μ α β = 0 ↔ α = 0 ∧ β = 0 := by
  constructor
  · intro hwt
    unfold wt at hwt
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ((α i : ℝ) + (β i : ℝ)) * μ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ i).le).mp hwt
    have hsum : ∀ i : Fin n, (α i : ℝ) + (β i : ℝ) = 0 := fun i =>
      (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_right (hμ i).ne'
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have h0 : (α i : ℝ) = 0 := by
        linarith [hsum i, Nat.cast_nonneg (α := ℝ) (α i), Nat.cast_nonneg (α := ℝ) (β i)]
      exact Nat.cast_eq_zero.mp h0
    · have h0 : (β i : ℝ) = 0 := by
        linarith [hsum i, Nat.cast_nonneg (α := ℝ) (α i), Nat.cast_nonneg (α := ℝ) (β i)]
      exact Nat.cast_eq_zero.mp h0
  · rintro ⟨rfl, rfl⟩
    exact wt_zero μ

private theorem midxFact_add_single_aux {n : ℕ} (α : Fin n → ℕ) (k : Fin n) :
    midxFact (α + Pi.single k 1) = (α k + 1) * midxFact α := by
  let γ : Fin n → ℕ := α + Pi.single k 1
  change ∏ i : Fin n, (γ i).factorial = (α k + 1) * ∏ i : Fin n, (α i).factorial
  have h1 := (Finset.mul_prod_erase Finset.univ
    (fun i : Fin n => (γ i).factorial) (Finset.mem_univ k)).symm
  have h2 := (Finset.mul_prod_erase Finset.univ
    (fun i : Fin n => (α i).factorial) (Finset.mem_univ k)).symm
  rw [h1, h2]
  have hk : (γ k).factorial = (α k + 1) * (α k).factorial := by
    simp [γ, Nat.factorial_succ]
  have hrest : ∏ i ∈ Finset.univ.erase k, (γ i).factorial =
      ∏ i ∈ Finset.univ.erase k, (α i).factorial := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    simp [γ, Pi.single_eq_of_ne hne]
  rw [hk, hrest, mul_assoc]

private theorem aclass_add_aux {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ C84.Aclass μ t) (hg : g ∈ C84.Aclass μ t) : f + g ∈ C84.Aclass μ t := by
  refine ⟨hf.1.add hg.1, fun α β hlt => ?_⟩
  rw [wirt_add α β hf.1 hg.1, hf.2 α β hlt, hg.2 α β hlt, add_zero]

private theorem aclass_smul_aux {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} (c : ℂ) {f : Cn n → ℂ}
    (hf : f ∈ C84.Aclass μ t) : c • f ∈ C84.Aclass μ t := by
  refine ⟨hf.1.smul c, fun α β hlt => ?_⟩
  rw [wirt_smul α β c f, Pi.smul_apply, smul_eq_mul, hf.2 α β hlt, mul_zero]

private theorem aclass_sub_aux {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ C84.Aclass μ t) (hg : g ∈ C84.Aclass μ t) : f - g ∈ C84.Aclass μ t := by
  have hneg : -g = (-1 : ℂ) • g := by funext z; simp
  rw [sub_eq_add_neg, hneg]
  exact aclass_add_aux hf (aclass_smul_aux (-1) hg)

private theorem aclass_sum_aux {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {ι : Type*} (S : Finset ι)
    {F : ι → Cn n → ℂ} (hF : ∀ i ∈ S, F i ∈ C84.Aclass μ t) :
    (∑ i ∈ S, F i) ∈ C84.Aclass μ t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact C84.zero_mem_Aclass μ t
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact aclass_add_aux (hF a (Finset.mem_insert_self a S))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem smoothNear_sum_aux {n : ℕ} {ι : Type*} (S : Finset ι) {F : ι → Cn n → ℂ}
    (hF : ∀ i ∈ S, SmoothNear (F i) 0) :
    SmoothNear (∑ i ∈ S, F i) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (∑ _i ∈ (∅ : Finset ι), F _i) = fun _ => 0 := by funext z; simp
    rw [h0]
    exact SmoothNear.const 0 0
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem piFn_zero_aux {n : ℕ} (μ : Fin n → ℝ) (s : ℝ) :
    truncFn μ s (0 : Cn n → ℂ) = 0 := by
  funext z
  simp [truncFn, C84.piFn]

private theorem piFn_add_aux {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    {f g : Cn n → ℂ} (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    truncFn μ s (f + g) = truncFn μ s f + truncFn μ s g := by
  have hpoly : truncPoly μ s (f + g) = truncPoly μ s f + truncPoly μ s g := by
    apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_add, truncPoly, C84.zcoeff_pi hμ, C84.zcoeff_pi hμ, C84.zcoeff_pi hμ]
    by_cases hwt : wt μ α β = s
    · simp only [hwt, ↓reduceIte, wirt_add α β hf hg, add_div]
    · simp [hwt]
  funext z
  change Poly.toFn (truncPoly μ s (f + g)) z =
    Poly.toFn (truncPoly μ s f) z + Poly.toFn (truncPoly μ s g) z
  rw [hpoly]
  simp

private theorem piFn_smul_aux {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    (c : ℂ) (f : Cn n → ℂ) :
    truncFn μ s (c • f) = c • truncFn μ s f := by
  have hpoly : truncPoly μ s (c • f) = c • truncPoly μ s f := by
    apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_smul, truncPoly, C84.zcoeff_pi hμ, C84.zcoeff_pi hμ]
    by_cases hwt : wt μ α β = s
    · simp only [hwt, ↓reduceIte, wirt_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    · simp [hwt]
  funext z
  change Poly.toFn (truncPoly μ s (c • f)) z = c * Poly.toFn (truncPoly μ s f) z
  rw [hpoly, MvPolynomial.smul_eq_C_mul, Poly.toFn_mul, Poly.toFn_C]

private theorem piFn_sub_aux {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    {f g : Cn n → ℂ} (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    truncFn μ s (f - g) = truncFn μ s f - truncFn μ s g := by
  have hneg : -g = (-1 : ℂ) • g := by funext z; simp
  rw [sub_eq_add_neg, hneg, piFn_add_aux hμ s hf (hg.smul (-1)), piFn_smul_aux hμ s (-1) g]
  funext z
  simp [sub_eq_add_neg]

private theorem piFn_sum_aux {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    {ι : Type*} (S : Finset ι) {F : ι → Cn n → ℂ}
    (hF : ∀ i ∈ S, SmoothNear (F i) 0) :
    truncFn μ s (∑ i ∈ S, F i) = ∑ i ∈ S, truncFn μ s (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (∑ _i ∈ (∅ : Finset ι), F _i) = 0 := Finset.sum_empty
    rw [h0, Finset.sum_empty, piFn_zero_aux]
  | @insert a S ha ih =>
    have ha_sm : SmoothNear (F a) 0 := hF a (Finset.mem_insert_self a S)
    have hS_sm : SmoothNear (∑ i ∈ S, F i) 0 :=
      smoothNear_sum_aux S fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, piFn_add_aux hμ s ha_sm hS_sm,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem zcoeff_mul_eq_sum_aux {n : ℕ} (p q : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (p * q) α β =
      ∑ γ ∈ Finset.Iic α, ∑ δ ∈ Finset.Iic β,
        Poly.zcoeff p γ δ * Poly.zcoeff q (α - γ) (β - δ) := by
  rw [Catlin.Cited.polyCoeff.1 (p * q) α β]
  have hmul : Poly.toFn (p * q) = Poly.toFn p * Poly.toFn q :=
    funext (Poly.toFn_mul p q)
  rw [hmul, wirt_mul_div_midxFact α β (Poly.smoothNear_toFn p 0) (Poly.smoothNear_toFn q 0)]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [← Catlin.Cited.polyCoeff.1 p γ δ, ← Catlin.Cited.polyCoeff.1 q (α - γ) (β - δ)]

/-- [c87:aux:W7b-weighted-rules] Weighted Taylor filtration and truncation calculus rules `(a)`–`(f)` for `𝒜(s; Λ̃)`, `𝒜_+(s; Λ̃)`, `ℋ(s; Λ̃)`, `𝒱(w; Λ̃)`, `H_s`, and `H^{\mathrm{vf}}_w`. -/
theorem weightedRules {n : ℕ} {μ : Fin n → ℝ} (hW : weightedDefs n μ) :
    (∀ {s : ℝ} {f : Cn n → ℂ}, f ∈ C84.Aclass μ s →
      f - truncFn μ s f ∈ AclassPlus μ s ∧
      (∀ {P : Poly (Fin n)}, P ∈ C84.Hclass μ s →
        f - Poly.toFn P ∈ AclassPlus μ s → P = truncPoly μ s f) ∧
      (fun z => conj (f z)) ∈ C84.Aclass μ s ∧
      truncPoly μ s (fun z => conj (f z)) = Poly.conjPoly (truncPoly μ s f) ∧
      truncFn μ s (fun z => conj (f z)) = (fun z => conj (truncFn μ s f z))) ∧
    (∀ {s : ℝ} {f : Cn n → ℂ}, f ∈ C84.Aclass μ s → ∀ k : Fin n,
      dz k f ∈ C84.Aclass μ (s - μ k) ∧
      dzbar k f ∈ C84.Aclass μ (s - μ k) ∧
      truncPoly μ (s - μ k) (dz k f) = Poly.pderivZ k (truncPoly μ s f) ∧
      truncFn μ (s - μ k) (dz k f) = dz k (truncFn μ s f) ∧
      truncPoly μ (s - μ k) (dzbar k f) = Poly.pderivZbar k (truncPoly μ s f) ∧
      truncFn μ (s - μ k) (dzbar k f) = dzbar k (truncFn μ s f)) ∧
    (∀ {s t : ℝ} {f g : Cn n → ℂ}, f ∈ C84.Aclass μ s → g ∈ C84.Aclass μ t →
      f * g ∈ C84.Aclass μ (s + t) ∧
      truncPoly μ (s + t) (f * g) = truncPoly μ s f * truncPoly μ t g ∧
      truncFn μ (s + t) (f * g) = truncFn μ s f * truncFn μ t g) ∧
    (∀ {s w : ℝ} {f : Cn n → ℂ} {X : CVField n},
      f ∈ C84.Aclass μ s → X ∈ C84.Vclass μ w →
      X.apply f ∈ C84.Aclass μ (s - w) ∧
      truncFn μ (s - w) (X.apply f) = (truncVF μ w X).apply (truncFn μ s f)) ∧
    (∀ {s w₁ w₂ : ℝ} {f : Cn n → ℂ} {Y₁ Y₂ : CVField n},
      f ∈ C84.Aclass μ s → Y₁ ∈ C84.Vclass μ w₁ → Y₂ ∈ C84.Vclass μ w₂ →
      Y₁.IsPure → Y₂.IsPure →
      CVField.ddbar f Y₁ Y₂ ∈ C84.Aclass μ (s - w₁ - w₂) ∧
      truncFn μ (s - w₁ - w₂) (CVField.ddbar f Y₁ Y₂) =
        CVField.ddbar (truncFn μ s f) (truncVF μ w₁ Y₁) (truncVF μ w₂ Y₂)) ∧
    ((∀ {t : ℝ} {P : Poly (Fin n)}, P ∈ C84.Hclass μ t →
        (t ≠ 0 → Poly.toFn P 0 = 0) ∧ (t < 0 → P = 0)) ∧
      ∀ h : Cn n → ℂ,
        truncPoly μ 0 h = MvPolynomial.C (h 0) ∧
        ∀ z : Cn n, truncFn μ 0 h z = h 0) := by
  have hμ : ∀ i : Fin n, 0 < μ i := hW.recip_pos
  -- Step 1 (a): Remainder in AclassPlus, uniqueness, and conjugation compatibility
  have step1 : ∀ {s : ℝ} {f : Cn n → ℂ}, f ∈ C84.Aclass μ s →
      f - truncFn μ s f ∈ AclassPlus μ s ∧
      (∀ {P : Poly (Fin n)}, P ∈ C84.Hclass μ s →
        f - Poly.toFn P ∈ AclassPlus μ s → P = truncPoly μ s f) ∧
      (fun z => conj (f z)) ∈ C84.Aclass μ s ∧
      truncPoly μ s (fun z => conj (f z)) = Poly.conjPoly (truncPoly μ s f) ∧
      truncFn μ s (fun z => conj (f z)) = (fun z => conj (truncFn μ s f z)) := by
    intro s f hf
    have hrem : f - truncFn μ s f ∈ AclassPlus μ s := by
      refine ⟨hf.1.sub (Poly.smoothNear_toFn _ 0), fun α β hle => ?_⟩
      dsimp only [truncFn, C84.piFn]
      rw [wirt_sub α β hf.1 (Poly.smoothNear_toFn _ 0), Poly.wirt_toFn_zero, C84.zcoeff_pi hμ]
      by_cases hwt : wt μ α β = s
      · have hfa : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
        have hfb : (midxFact β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos β).ne'
        simp only [hwt, ↓reduceIte]
        rw [div_mul_cancel₀ _ (mul_ne_zero hfa hfb), sub_self]
      · have hlt : wt μ α β < s := lt_of_le_of_ne hle hwt
        simp only [hwt, ↓reduceIte, zero_mul, sub_zero]
        exact hf.2 α β hlt
    have huniq : ∀ {P : Poly (Fin n)}, P ∈ C84.Hclass μ s →
        f - Poly.toFn P ∈ AclassPlus μ s → P = truncPoly μ s f := by
      intro P hP hdiff
      apply Poly.ext_coeff
      intro α β
      rw [truncPoly, C84.zcoeff_pi hμ]
      by_cases hwt : wt μ α β = s
      · have hzero := hdiff.2 α β hwt.le
        rw [wirt_sub α β hf.1 (Poly.smoothNear_toFn P 0), sub_eq_zero] at hzero
        simp only [hwt, ↓reduceIte]
        rw [Catlin.Cited.polyCoeff.1 P α β, hzero]
      · simp only [hwt, ↓reduceIte]
        by_contra hne
        exact hwt (C84.mem_Hclass_iff.mp hP α β hne)
    have hconj_mem : (fun z => conj (f z)) ∈ C84.Aclass μ s := by
      refine ⟨hf.1.conj, fun α β hlt => ?_⟩
      rw [wirt_conj α β hf.1, hf.2 β α ((wt_comm μ β α).trans_lt hlt), map_zero]
    have hconj_poly : truncPoly μ s (fun z => conj (f z)) = Poly.conjPoly (truncPoly μ s f) := by
      apply Poly.ext_coeff
      intro α β
      rw [Poly.zcoeff_conjPoly, truncPoly, C84.zcoeff_pi hμ, C84.zcoeff_pi hμ, wt_comm μ β α]
      by_cases hwt : wt μ α β = s
      · simp only [hwt, ↓reduceIte, wirt_conj α β hf.1, map_div₀, map_mul, map_natCast]
        rw [mul_comm (midxFact β : ℂ) (midxFact α : ℂ)]
      · simp [hwt]
    have hconj_fn :
        truncFn μ s (fun z => conj (f z)) = (fun z => conj (truncFn μ s f z)) := by
      funext z
      change Poly.toFn (truncPoly μ s (fun z => conj (f z))) z =
        conj (Poly.toFn (truncPoly μ s f) z)
      rw [hconj_poly, Poly.toFn_conjPoly]
    exact ⟨hrem, huniq, hconj_mem, hconj_poly, hconj_fn⟩
  -- Step 2 (b): Wirtinger coordinate derivatives dz and dzbar
  have step2 : ∀ {s : ℝ} {f : Cn n → ℂ}, f ∈ C84.Aclass μ s → ∀ k : Fin n,
      dz k f ∈ C84.Aclass μ (s - μ k) ∧
      dzbar k f ∈ C84.Aclass μ (s - μ k) ∧
      truncPoly μ (s - μ k) (dz k f) = Poly.pderivZ k (truncPoly μ s f) ∧
      truncFn μ (s - μ k) (dz k f) = dz k (truncFn μ s f) ∧
      truncPoly μ (s - μ k) (dzbar k f) = Poly.pderivZbar k (truncPoly μ s f) ∧
      truncFn μ (s - μ k) (dzbar k f) = dzbar k (truncFn μ s f) := by
    intro s f hf k
    have hdz_mem : dz k f ∈ C84.Aclass μ (s - μ k) := by
      refine ⟨hf.1.dz k, fun α β hlt => ?_⟩
      rw [wirt_dz k α β hf.1]
      apply hf.2
      have hadd := wt_add μ α β (Pi.single k 1) 0
      rw [add_zero, wt_single_left_aux] at hadd
      linarith
    have hdzbar_mem : dzbar k f ∈ C84.Aclass μ (s - μ k) := by
      refine ⟨hf.1.dzbar k, fun α β hlt => ?_⟩
      rw [wirt_dzbar k α β hf.1]
      apply hf.2
      have hadd := wt_add μ α β 0 (Pi.single k 1)
      rw [add_zero, wt_single_right_aux] at hadd
      linarith
    have hdz_poly : truncPoly μ (s - μ k) (dz k f) = Poly.pderivZ k (truncPoly μ s f) := by
      symm
      apply Poly.ext_coeff
      intro α β
      rw [Poly.zcoeff_pderivZ, truncPoly, C84.zcoeff_pi hμ, C84.zcoeff_pi hμ]
      have hwt_shift : wt μ (α + Pi.single k 1) β = wt μ α β + μ k := by
        have h := wt_add μ α β (Pi.single k 1) 0
        rwa [add_zero, wt_single_left_aux] at h
      have hiff : (wt μ (α + Pi.single k 1) β = s) ↔ (wt μ α β = s - μ k) := by
        rw [hwt_shift]
        constructor <;> intro h <;> linarith
      by_cases hwt : wt μ α β = s - μ k
      · have hwt' : wt μ (α + Pi.single k 1) β = s := hiff.mpr hwt
        simp only [hwt, hwt', ↓reduceIte]
        rw [wirt_dz k α β hf.1, midxFact_add_single_aux α k]
        push_cast
        have hne : ((α k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (α k)
        field_simp [hne]
      · have hwt' : wt μ (α + Pi.single k 1) β ≠ s := mt hiff.mp hwt
        simp [hwt, hwt']
    have hdz_fn : truncFn μ (s - μ k) (dz k f) = dz k (truncFn μ s f) := by
      change Poly.toFn (truncPoly μ (s - μ k) (dz k f)) = dz k (Poly.toFn (truncPoly μ s f))
      rw [hdz_poly, Poly.dz_toFn]
    have hdzbar_poly :
        truncPoly μ (s - μ k) (dzbar k f) = Poly.pderivZbar k (truncPoly μ s f) := by
      symm
      apply Poly.ext_coeff
      intro α β
      rw [Poly.zcoeff_pderivZbar, truncPoly, C84.zcoeff_pi hμ, C84.zcoeff_pi hμ]
      have hwt_shift : wt μ α (β + Pi.single k 1) = wt μ α β + μ k := by
        have h := wt_add μ α β 0 (Pi.single k 1)
        rwa [add_zero, wt_single_right_aux] at h
      have hiff : (wt μ α (β + Pi.single k 1) = s) ↔ (wt μ α β = s - μ k) := by
        rw [hwt_shift]
        constructor <;> intro h <;> linarith
      by_cases hwt : wt μ α β = s - μ k
      · have hwt' : wt μ α (β + Pi.single k 1) = s := hiff.mpr hwt
        simp only [hwt, hwt', ↓reduceIte]
        rw [wirt_dzbar k α β hf.1, midxFact_add_single_aux β k]
        push_cast
        have hne : ((β k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (β k)
        field_simp [hne]
      · have hwt' : wt μ α (β + Pi.single k 1) ≠ s := mt hiff.mp hwt
        simp [hwt, hwt']
    have hdzbar_fn : truncFn μ (s - μ k) (dzbar k f) = dzbar k (truncFn μ s f) := by
      change Poly.toFn (truncPoly μ (s - μ k) (dzbar k f)) =
        dzbar k (Poly.toFn (truncPoly μ s f))
      rw [hdzbar_poly, Poly.dzbar_toFn]
    exact ⟨hdz_mem, hdzbar_mem, hdz_poly, hdz_fn, hdzbar_poly, hdzbar_fn⟩
  -- Step 3 (c): Multiplication in Aclass and truncPoly / truncFn
  have step3 : ∀ {s t : ℝ} {f g : Cn n → ℂ}, f ∈ C84.Aclass μ s → g ∈ C84.Aclass μ t →
      f * g ∈ C84.Aclass μ (s + t) ∧
      truncPoly μ (s + t) (f * g) = truncPoly μ s f * truncPoly μ t g ∧
      truncFn μ (s + t) (f * g) = truncFn μ s f * truncFn μ t g := by
    intro s t f g hf hg
    have hmul_mem : f * g ∈ C84.Aclass μ (s + t) := by
      refine ⟨hf.1.mul hg.1, fun α β hlt => ?_⟩
      rw [wirt_mul α β hf.1 hg.1]
      refine Finset.sum_eq_zero fun γ hγ => Finset.sum_eq_zero fun δ hδ => ?_
      have hγle : γ ≤ α := Finset.mem_Iic.mp hγ
      have hδle : δ ≤ β := Finset.mem_Iic.mp hδ
      have hγadd : γ + (α - γ) = α := funext fun i => Nat.add_sub_of_le (hγle i)
      have hδadd : δ + (β - δ) = β := funext fun i => Nat.add_sub_of_le (hδle i)
      have hwt : wt μ γ δ + wt μ (α - γ) (β - δ) = wt μ α β := by
        have h := wt_add μ γ δ (α - γ) (β - δ)
        rwa [hγadd, hδadd, eq_comm] at h
      by_cases h1 : wt μ γ δ < s
      · rw [hf.2 γ δ h1]
        ring
      · have h2 : wt μ (α - γ) (β - δ) < t := by linarith
        rw [hg.2 (α - γ) (β - δ) h2]
        ring
    have hmul_poly : truncPoly μ (s + t) (f * g) = truncPoly μ s f * truncPoly μ t g := by
      have hpq_homog : truncPoly μ s f * truncPoly μ t g ∈ C84.Hclass μ (s + t) :=
        C84.Hclass.mul (C84.pi_mem_Hclass μ s f) (C84.pi_mem_Hclass μ t g)
      apply Poly.ext_coeff
      intro α β
      by_cases hwt : wt μ α β = s + t
      · rw [truncPoly, C84.zcoeff_pi hμ, zcoeff_mul_eq_sum_aux]
        simp only [hwt, ↓reduceIte]
        rw [wirt_mul_div_midxFact α β hf.1 hg.1]
        refine Finset.sum_congr rfl fun γ hγ => Finset.sum_congr rfl fun δ hδ => ?_
        have hγle : γ ≤ α := Finset.mem_Iic.mp hγ
        have hδle : δ ≤ β := Finset.mem_Iic.mp hδ
        have hγadd : γ + (α - γ) = α := funext fun i => Nat.add_sub_of_le (hγle i)
        have hδadd : δ + (β - δ) = β := funext fun i => Nat.add_sub_of_le (hδle i)
        have hwt_split : wt μ γ δ + wt μ (α - γ) (β - δ) = s + t := by
          have h := wt_add μ γ δ (α - γ) (β - δ)
          rwa [hγadd, hδadd, hwt, eq_comm] at h
        rw [truncPoly, truncPoly, C84.zcoeff_pi hμ, C84.zcoeff_pi hμ]
        rcases lt_trichotomy (wt μ γ δ) s with hlt | heq | hgt
        · have hne : wt μ γ δ ≠ s := hlt.ne
          simp only [hne, ↓reduceIte, zero_mul, hf.2 γ δ hlt, zero_div]
        · have heq2 : wt μ (α - γ) (β - δ) = t := by linarith
          simp only [heq, heq2, ↓reduceIte]
        · have hlt2 : wt μ (α - γ) (β - δ) < t := by linarith
          have hne2 : wt μ (α - γ) (β - δ) ≠ t := hlt2.ne
          simp only [hne2, ↓reduceIte, mul_zero, hg.2 (α - γ) (β - δ) hlt2, zero_div]
      · rw [truncPoly, C84.zcoeff_pi hμ]
        simp only [hwt, ↓reduceIte]
        symm
        by_contra hne
        exact hwt (C84.mem_Hclass_iff.mp hpq_homog α β hne)
    have hmul_fn : truncFn μ (s + t) (f * g) = truncFn μ s f * truncFn μ t g := by
      funext z
      change Poly.toFn (truncPoly μ (s + t) (f * g)) z =
        Poly.toFn (truncPoly μ s f) z * Poly.toFn (truncPoly μ t g) z
      rw [hmul_poly, Poly.toFn_mul]
    exact ⟨hmul_mem, hmul_poly, hmul_fn⟩
  -- Step 4 (d): Vector-field application X f
  have step4 : ∀ {s w : ℝ} {f : Cn n → ℂ} {X : CVField n},
      f ∈ C84.Aclass μ s → X ∈ C84.Vclass μ w →
      X.apply f ∈ C84.Aclass μ (s - w) ∧
      truncFn μ (s - w) (X.apply f) = (truncVF μ w X).apply (truncFn μ s f) := by
    intro s w f X hf hX
    have happly_eq : ∀ (W : CVField n) (g : Cn n → ℂ),
        W.apply g = (∑ k : Fin n, W.coeff k * dz k g) + (∑ k : Fin n, W.coeffBar k * dzbar k g) := by
      intro W g
      funext z
      simp [CVField.apply_def, Finset.sum_apply]
    have hdz : ∀ k : Fin n, dz k f ∈ C84.Aclass μ (s - μ k) :=
      fun k => (step2 hf k).1
    have hdzbar : ∀ k : Fin n, dzbar k f ∈ C84.Aclass μ (s - μ k) :=
      fun k => (step2 hf k).2.1
    have hterm1 : ∀ k : Fin n, X.coeff k * dz k f ∈ C84.Aclass μ (s - w) := fun k => by
      have hm := (step3 (hX k).1 (hdz k)).1
      exact (show (μ k - w) + (s - μ k) = s - w by ring) ▸ hm
    have hterm2 : ∀ k : Fin n, X.coeffBar k * dzbar k f ∈ C84.Aclass μ (s - w) := fun k => by
      have hm := (step3 (hX k).2 (hdzbar k)).1
      exact (show (μ k - w) + (s - μ k) = s - w by ring) ▸ hm
    refine ⟨?_, ?_⟩
    · rw [happly_eq X f]
      exact aclass_add_aux (aclass_sum_aux Finset.univ fun k _ => hterm1 k)
        (aclass_sum_aux Finset.univ fun k _ => hterm2 k)
    · have hsm1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), SmoothNear (X.coeff k * dz k f) 0 :=
        fun k _ => (hterm1 k).1
      have hsm2 : ∀ k ∈ (Finset.univ : Finset (Fin n)), SmoothNear (X.coeffBar k * dzbar k f) 0 :=
        fun k _ => (hterm2 k).1
      rw [happly_eq X f, happly_eq (truncVF μ w X) (truncFn μ s f),
        piFn_add_aux hμ (s - w) (smoothNear_sum_aux Finset.univ hsm1)
          (smoothNear_sum_aux Finset.univ hsm2),
        piFn_sum_aux hμ (s - w) Finset.univ hsm1,
        piFn_sum_aux hμ (s - w) Finset.univ hsm2]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hmul := (step3 (hX k).1 (hdz k)).2.2
        have hcongr : truncFn μ (s - w) (X.coeff k * dz k f) =
            truncFn μ ((μ k - w) + (s - μ k)) (X.coeff k * dz k f) := by
          rw [show s - w = (μ k - w) + (s - μ k) by ring]
        rw [hcongr, hmul, (step2 hf k).2.2.2.1]
        rfl
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hmul := (step3 (hX k).2 (hdzbar k)).2.2
        have hcongr : truncFn μ (s - w) (X.coeffBar k * dzbar k f) =
            truncFn μ ((μ k - w) + (s - μ k)) (X.coeffBar k * dzbar k f) := by
          rw [show s - w = (μ k - w) + (s - μ k) by ring]
        rw [hcongr, hmul, (step2 hf k).2.2.2.2.2]
        simp only [truncVF, C84.piVF, C84.coeffBar_cvfieldOfCoeffs, truncFn]
  -- Step 5 (e): Complex Hessian ddbar f Y₁ Y₂
  have step5 : ∀ {s w₁ w₂ : ℝ} {f : Cn n → ℂ} {Y₁ Y₂ : CVField n},
      f ∈ C84.Aclass μ s → Y₁ ∈ C84.Vclass μ w₁ → Y₂ ∈ C84.Vclass μ w₂ →
      Y₁.IsPure → Y₂.IsPure →
      CVField.ddbar f Y₁ Y₂ ∈ C84.Aclass μ (s - w₁ - w₂) ∧
      truncFn μ (s - w₁ - w₂) (CVField.ddbar f Y₁ Y₂) =
        CVField.ddbar (truncFn μ s f) (truncVF μ w₁ Y₁) (truncVF μ w₂ Y₂) := by
    intro s w₁ w₂ f Y₁ Y₂ hf hY₁ hY₂ _ _
    have hddbar_eq : ∀ (g : Cn n → ℂ) (A B : CVField n),
        CVField.ddbar g A B =
          ∑ j : Fin n, ∑ k : Fin n,
            dz j (dzbar k g) * (A.coeff j * B.coeffBar k - B.coeff j * A.coeffBar k) := by
      intro g A B
      funext z
      rw [C84.ddbar_eq_sum]
      simp [Finset.sum_apply]
    have hfbar : ∀ k : Fin n, dzbar k f ∈ C84.Aclass μ (s - μ k) :=
      fun k => (step2 hf k).2.1
    have hfjk : ∀ j k : Fin n, dz j (dzbar k f) ∈ C84.Aclass μ (s - μ k - μ j) :=
      fun j k => (step2 (hfbar k) j).1
    have hdjk_mem : ∀ j k : Fin n,
        Y₁.coeff j * Y₂.coeffBar k - Y₂.coeff j * Y₁.coeffBar k ∈
          C84.Aclass μ ((μ j - w₁) + (μ k - w₂)) := by
      intro j k
      have hxy := (step3 (hY₁ j).1 (hY₂ k).2).1
      have hyx : Y₂.coeff j * Y₁.coeffBar k ∈ C84.Aclass μ ((μ j - w₁) + (μ k - w₂)) :=
        (show (μ j - w₂) + (μ k - w₁) = (μ j - w₁) + (μ k - w₂) by ring) ▸
          (step3 (hY₂ j).1 (hY₁ k).2).1
      exact aclass_sub_aux hxy hyx
    have hterm_mem : ∀ j k : Fin n,
        dz j (dzbar k f) * (Y₁.coeff j * Y₂.coeffBar k - Y₂.coeff j * Y₁.coeffBar k) ∈
          C84.Aclass μ (s - w₁ - w₂) := fun j k => by
      have hm := (step3 (hfjk j k) (hdjk_mem j k)).1
      exact (show (s - μ k - μ j) + ((μ j - w₁) + (μ k - w₂)) = s - w₁ - w₂ by ring) ▸ hm
    refine ⟨?_, ?_⟩
    · rw [hddbar_eq f Y₁ Y₂]
      exact aclass_sum_aux Finset.univ fun j _ =>
        aclass_sum_aux Finset.univ fun k _ => hterm_mem j k
    · have hterm_sm : ∀ j k : Fin n,
          SmoothNear (dz j (dzbar k f) *
            (Y₁.coeff j * Y₂.coeffBar k - Y₂.coeff j * Y₁.coeffBar k)) 0 :=
        fun j k => (hterm_mem j k).1
      rw [hddbar_eq f Y₁ Y₂,
        hddbar_eq (truncFn μ s f) (truncVF μ w₁ Y₁) (truncVF μ w₂ Y₂),
        piFn_sum_aux hμ (s - w₁ - w₂) Finset.univ
          (fun j _ => smoothNear_sum_aux Finset.univ (fun k _ => hterm_sm j k))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [piFn_sum_aux hμ (s - w₁ - w₂) Finset.univ (fun k _ => hterm_sm j k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcongr : truncFn μ (s - w₁ - w₂)
            (dz j (dzbar k f) * (Y₁.coeff j * Y₂.coeffBar k - Y₂.coeff j * Y₁.coeffBar k)) =
          truncFn μ ((s - μ k - μ j) + ((μ j - w₁) + (μ k - w₂)))
            (dz j (dzbar k f) * (Y₁.coeff j * Y₂.coeffBar k - Y₂.coeff j * Y₁.coeffBar k)) := by
        rw [show s - w₁ - w₂ = (s - μ k - μ j) + ((μ j - w₁) + (μ k - w₂)) by ring]
      rw [hcongr, (step3 (hfjk j k) (hdjk_mem j k)).2.2]
      congr 1
      · rw [(step2 (hfbar k) j).2.2.2.1, (step2 hf k).2.2.2.2.2]
      · have hyx_congr : truncFn μ ((μ j - w₁) + (μ k - w₂)) (Y₂.coeff j * Y₁.coeffBar k) =
            truncFn μ ((μ j - w₂) + (μ k - w₁)) (Y₂.coeff j * Y₁.coeffBar k) := by
          rw [show (μ j - w₁) + (μ k - w₂) = (μ j - w₂) + (μ k - w₁) by ring]
        rw [piFn_sub_aux hμ _ ((hY₁ j).1.1.mul (hY₂ k).2.1) ((hY₂ j).1.1.mul (hY₁ k).2.1),
          (step3 (hY₁ j).1 (hY₂ k).2).2.2,
          hyx_congr,
          (step3 (hY₂ j).1 (hY₁ k).2).2.2]
        simp only [truncVF, C84.piVF, C84.coeff_cvfieldOfCoeffs, C84.coeffBar_cvfieldOfCoeffs,
          truncFn]
  -- Step 6 (f): Homogeneous vanishing at 0, negative weights, and weight-0 truncation
  have step6 : (∀ {t : ℝ} {P : Poly (Fin n)}, P ∈ C84.Hclass μ t →
        (t ≠ 0 → Poly.toFn P 0 = 0) ∧ (t < 0 → P = 0)) ∧
      ∀ h : Cn n → ℂ,
        truncPoly μ 0 h = MvPolynomial.C (h 0) ∧
        ∀ z : Cn n, truncFn μ 0 h z = h 0 := by
    refine ⟨?_, ?_⟩
    · intro t P hP
      refine ⟨?_, ?_⟩
      · intro ht
        change Poly.zeval P 0 = 0
        rw [Poly.zeval_zero_eq_zcoeff]
        by_contra hne
        exact ht ((C84.mem_Hclass_iff.mp hP 0 0 hne).symm.trans (wt_zero μ))
      · intro ht
        apply Poly.ext_coeff
        intro α β
        rw [Poly.zcoeff_zero]
        by_contra hne
        have hwt := C84.mem_Hclass_iff.mp hP α β hne
        have hnn := wt_nonneg (fun i => (hμ i).le) α β
        linarith
    · intro h
      have h0 : truncPoly μ 0 h = MvPolynomial.C (h 0) := by
        apply Poly.ext_coeff
        intro α β
        rw [truncPoly, C84.zcoeff_pi hμ, Poly.zcoeff_C]
        by_cases hab : α = 0 ∧ β = 0
        · obtain ⟨rfl, rfl⟩ := hab
          simp [wirt_zero]
        · have hne : wt μ α β ≠ 0 := mt (wt_eq_zero_iff_aux hμ).mp hab
          simp [hab, hne]
      refine ⟨h0, fun z => ?_⟩
      change Poly.toFn (truncPoly μ 0 h) z = h 0
      rw [h0, Poly.toFn_C]
  exact ⟨step1, step2, step3, step4, step5, step6⟩

end Catlin.C87.W7b
