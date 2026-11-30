import Mathlib
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.List
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.Lem31
import Catlin.C84.W1b.VclassCalculus
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Polynomials.PolyIdentity
import Catlin.Standard.Polynomials.PolyDomain

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.pi

private theorem wt_eq_zero_iff_of_pos {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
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

private theorem wt_single_left {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    wt μ (Pi.single k 1) 0 = μ k := by
  change (∑ i, (((Pi.single k (1 : ℕ) : Fin n → ℕ) i : ℝ) + ((0 : Fin n → ℕ) i : ℝ)) * μ i) = μ k
  simp [Pi.single_apply]

private theorem wt_single_right {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    wt μ 0 (Pi.single k 1) = μ k := by
  change (∑ i, (((0 : Fin n → ℕ) i : ℝ) + ((Pi.single k (1 : ℕ) : Fin n → ℕ) i : ℝ)) * μ i) = μ k
  simp [Pi.single_apply]

private theorem midxFact_add_single {n : ℕ} (α : Fin n → ℕ) (k : Fin n) :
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

private theorem toFn_smul {n : ℕ} (c : ℂ) (p : Poly (Fin n)) :
    Poly.toFn (c • p) = c • Poly.toFn p := by
  funext z
  rw [MvPolynomial.smul_eq_C_mul, Poly.toFn_mul, Poly.toFn_C, Pi.smul_apply, smul_eq_mul]

private theorem cplx_re_eq {n : ℕ} (f : Cn n → ℂ) :
    cplx (fun z => (f z).re) = ((1 / 2 : ℝ) : ℂ) • (f + fun z => conj (f z)) := by
  funext z
  apply Complex.ext <;> simp [cplx, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem cplx_im_eq {n : ℕ} (f : Cn n → ℂ) :
    cplx (fun z => (f z).im) =
      ((-(1 / 2 : ℝ) : ℂ) * Complex.I) • (f + (-1 : ℂ) • fun z => conj (f z)) := by
  funext z
  apply Complex.ext <;> simp [cplx, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem pi_add {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    {f g : Cn n → ℂ} (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    C84.pi μ s (f + g) = C84.pi μ s f + C84.pi μ s g := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_add, zcoeff_pi hμ, zcoeff_pi hμ, zcoeff_pi hμ]
  by_cases hwt : wt μ α β = s
  · simp only [hwt, ↓reduceIte, wirt_add α β hf hg, add_div]
  · simp [hwt]

private theorem pi_smul {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    (c : ℂ) (f : Cn n → ℂ) :
    C84.pi μ s (c • f) = c • C84.pi μ s f := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_smul, zcoeff_pi hμ, zcoeff_pi hμ]
  by_cases hwt : wt μ α β = s
  · simp only [hwt, ↓reduceIte, wirt_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  · simp [hwt]

private theorem pi_conj {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) :
    C84.pi μ s (fun z => conj (f z)) = Poly.conjPoly (C84.pi μ s f) := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_conjPoly, zcoeff_pi hμ, zcoeff_pi hμ, wt_comm μ β α]
  by_cases hwt : wt μ α β = s
  · simp only [hwt, ↓reduceIte, wirt_conj α β hf, map_div₀, map_mul, map_natCast]
    rw [mul_comm (midxFact β : ℂ) (midxFact α : ℂ)]
  · simp [hwt]

private theorem piFn_zero {n : ℕ} (μ : Fin n → ℝ) (s : ℝ) :
    piFn μ s (0 : Cn n → ℂ) = 0 := by
  funext z
  simp [piFn]

private theorem piFn_congr_wt {n : ℕ} (μ : Fin n → ℝ) {s₁ s₂ : ℝ} (hs : s₁ = s₂)
    (f : Cn n → ℂ) : piFn μ s₁ f = piFn μ s₂ f :=
  hs ▸ rfl

private theorem piFn_add {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    {f g : Cn n → ℂ} (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    piFn μ s (f + g) = piFn μ s f + piFn μ s g := by
  funext z
  simp [piFn, pi_add hμ s hf hg]

private theorem piFn_smul {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    (c : ℂ) (f : Cn n → ℂ) :
    piFn μ s (c • f) = c • piFn μ s f := by
  unfold piFn
  rw [pi_smul hμ s c f, toFn_smul]

private theorem piFn_sub {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    {f g : Cn n → ℂ} (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    piFn μ s (f - g) = piFn μ s f - piFn μ s g := by
  have hneg : -g = (-1 : ℂ) • g := by funext z; simp
  rw [sub_eq_add_neg, hneg, piFn_add hμ s hf (hg.smul (-1)), piFn_smul hμ s (-1) g]
  funext z
  simp [sub_eq_add_neg]

private theorem smoothNear_sum {n : ℕ} {ι : Type*} (S : Finset ι) {F : ι → Cn n → ℂ}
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

private theorem piFn_sum {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    {ι : Type*} (S : Finset ι) {F : ι → Cn n → ℂ}
    (hF : ∀ i ∈ S, SmoothNear (F i) 0) :
    piFn μ s (∑ i ∈ S, F i) = ∑ i ∈ S, piFn μ s (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (∑ _i ∈ (∅ : Finset ι), F _i) = 0 := Finset.sum_empty
    rw [h0, Finset.sum_empty, piFn_zero]
  | @insert a S ha ih =>
    have ha_sm : SmoothNear (F a) 0 := hF a (Finset.mem_insert_self a S)
    have hS_sm : SmoothNear (∑ i ∈ S, F i) 0 :=
      smoothNear_sum S fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, piFn_add hμ s ha_sm hS_sm,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem piFn_conj {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) :
    piFn μ s (fun z => conj (f z)) = fun z => conj (piFn μ s f z) := by
  funext z
  simp [piFn, pi_conj hμ s hf]

private theorem pderivZ_pi {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (t : ℝ)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) (k : Fin n) :
    Poly.pderivZ k (C84.pi μ t f) = C84.pi μ (t - μ k) (dz k f) := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_pderivZ, zcoeff_pi hμ, zcoeff_pi hμ]
  have hwt_shift : wt μ (α + Pi.single k 1) β = wt μ α β + μ k := by
    have h := wt_add μ α β (Pi.single k 1) 0
    rwa [add_zero, wt_single_left] at h
  have hiff : (wt μ (α + Pi.single k 1) β = t) ↔ (wt μ α β = t - μ k) := by
    rw [hwt_shift]
    constructor <;> intro h <;> linarith
  by_cases hwt : wt μ α β = t - μ k
  · have hwt' : wt μ (α + Pi.single k 1) β = t := hiff.mpr hwt
    simp only [hwt, hwt', ↓reduceIte]
    rw [wirt_dz k α β hf, midxFact_add_single α k]
    push_cast
    have hne : ((α k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (α k)
    field_simp [hne]
  · have hwt' : wt μ (α + Pi.single k 1) β ≠ t := mt hiff.mp hwt
    simp [hwt, hwt']

private theorem pderivZbar_pi {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (t : ℝ)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) (k : Fin n) :
    Poly.pderivZbar k (C84.pi μ t f) = C84.pi μ (t - μ k) (dzbar k f) := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_pderivZbar, zcoeff_pi hμ, zcoeff_pi hμ]
  have hwt_shift : wt μ α (β + Pi.single k 1) = wt μ α β + μ k := by
    have h := wt_add μ α β 0 (Pi.single k 1)
    rwa [add_zero, wt_single_right] at h
  have hiff : (wt μ α (β + Pi.single k 1) = t) ↔ (wt μ α β = t - μ k) := by
    rw [hwt_shift]
    constructor <;> intro h <;> linarith
  by_cases hwt : wt μ α β = t - μ k
  · have hwt' : wt μ α (β + Pi.single k 1) = t := hiff.mpr hwt
    simp only [hwt, hwt', ↓reduceIte]
    rw [wirt_dzbar k α β hf, midxFact_add_single β k]
    push_cast
    have hne : ((β k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (β k)
    field_simp [hne]
  · have hwt' : wt μ α (β + Pi.single k 1) ≠ t := mt hiff.mp hwt
    simp [hwt, hwt']

private theorem zcoeff_mul_eq_sum {n : ℕ} (p q : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (p * q) α β =
      ∑ γ ∈ Finset.Iic α, ∑ δ ∈ Finset.Iic β,
        Poly.zcoeff p γ δ * Poly.zcoeff q (α - γ) (β - δ) := by
  rw [Poly.zcoeff_eq_wirt_div (p * q) α β]
  have hmul : Poly.toFn (p * q) = Poly.toFn p * Poly.toFn q :=
    funext (Poly.toFn_mul p q)
  rw [hmul, wirt_mul_div_midxFact α β (Poly.smoothNear_toFn p 0) (Poly.smoothNear_toFn q 0)]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [← Poly.zcoeff_eq_wirt_div p γ δ, ← Poly.zcoeff_eq_wirt_div q (α - γ) (β - δ)]

private theorem pi_mul {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {s t : ℝ}
    {f g : Cn n → ℂ} (hf : f ∈ Aclass μ s) (hg : g ∈ Aclass μ t) :
    C84.pi μ (s + t) (f * g) = C84.pi μ s f * C84.pi μ t g := by
  have hpq_homog : C84.pi μ s f * C84.pi μ t g ∈ Hclass μ (s + t) :=
    Hclass.mul (pi_mem_Hclass μ s f) (pi_mem_Hclass μ t g)
  apply Poly.ext_coeff
  intro α β
  by_cases hwt : wt μ α β = s + t
  · rw [zcoeff_pi hμ, zcoeff_mul_eq_sum]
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
    rw [zcoeff_pi hμ, zcoeff_pi hμ]
    rcases lt_trichotomy (wt μ γ δ) s with hlt | heq | hgt
    · have hne : wt μ γ δ ≠ s := hlt.ne
      simp only [hne, ↓reduceIte, zero_mul, hf.2 γ δ hlt, zero_div]
    · have heq2 : wt μ (α - γ) (β - δ) = t := by linarith
      simp only [heq, heq2, ↓reduceIte]
    · have hlt2 : wt μ (α - γ) (β - δ) < t := by linarith
      have hne2 : wt μ (α - γ) (β - δ) ≠ t := hlt2.ne
      simp only [hne2, ↓reduceIte, mul_zero, hg.2 (α - γ) (β - δ) hlt2, zero_div]
  · rw [zcoeff_pi hμ]
    simp only [hwt, ↓reduceIte]
    symm
    by_contra hne
    exact hwt (mem_Hclass_iff.mp hpq_homog α β hne)

private theorem piFn_mul {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {s t : ℝ}
    {f g : Cn n → ℂ} (hf : f ∈ Aclass μ s) (hg : g ∈ Aclass μ t) :
    piFn μ (s + t) (f * g) = piFn μ s f * piFn μ t g := by
  funext z
  simp [piFn, pi_mul hμ hf hg]

private theorem cvfield_ext_coeffs {n : ℕ} {Z₁ Z₂ : CVField n}
    (h1 : ∀ k : Fin n, Z₁.coeff k = Z₂.coeff k)
    (h2 : ∀ k : Fin n, Z₁.coeffBar k = Z₂.coeffBar k) : Z₁ = Z₂ := by
  apply CVField.ext
  · funext z; apply Cn.ext; intro k
    exact congrFun (h1 k) z
  · funext z; apply Cn.ext; intro k
    have h := congrArg conj (congrFun (h2 k) z)
    simpa [CVField.coeffBar] using h

/-- [c84:aux:W1-pi-calculus] Weighted Taylor truncation `Π_s` and `Π^{\mathrm{vf}}_w` for a finite
weight `Λ` satisfy `ℂ`-linearity, conjugation and real/imaginary commutation, `ℋ`-projection,
Wirtinger derivative shift, `𝒜`-multiplicativity, vector-field/1-form/bracket/`∂∂̄` compatibility,
and list evaluation compatibility. -/
theorem calculus {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite) :
    ((∀ (s : ℝ) {f g : Cn n → ℂ}, SmoothNear f 0 → SmoothNear g 0 →
        C84.pi Λ.recip s (f + g) = C84.pi Λ.recip s f + C84.pi Λ.recip s g) ∧
      (∀ (s : ℝ) (c : ℂ) {f : Cn n → ℂ}, SmoothNear f 0 →
        C84.pi Λ.recip s (c • f) = c • C84.pi Λ.recip s f) ∧
      (∀ (s : ℝ) {f : Cn n → ℂ}, SmoothNear f 0 →
        piFn Λ.recip s (fun z => conj (f z)) = (fun z => conj (piFn Λ.recip s f z)) ∧
        piFn Λ.recip s (cplx fun z => (f z).re) =
          cplx (fun z => (piFn Λ.recip s f z).re) ∧
        piFn Λ.recip s (cplx fun z => (f z).im) =
          cplx (fun z => (piFn Λ.recip s f z).im)) ∧
      (∀ (s : ℝ) (f : Cn n → ℂ), C84.pi Λ.recip s f ∈ Hclass Λ.recip s) ∧
      (∀ (s : ℝ) {P : Poly (Fin n)}, P ∈ Hclass Λ.recip s →
        C84.pi Λ.recip s (Poly.toFn P) = P) ∧
      (∀ f : Cn n → ℂ, C84.pi Λ.recip 0 f = MvPolynomial.C (f 0)) ∧
      (∀ {s : ℝ} (f : Cn n → ℂ), s ≠ 0 → piFn Λ.recip s f 0 = 0) ∧
      (∀ {s t : ℝ} {f : Cn n → ℂ}, f ∈ Aclass Λ.recip t → s < t →
        C84.pi Λ.recip s f = 0)) ∧
    (∀ (t : ℝ) {f : Cn n → ℂ}, SmoothNear f 0 → ∀ k : Fin n,
      dz k (piFn Λ.recip t f) = piFn Λ.recip (t - Λ.recip k) (dz k f) ∧
      dzbar k (piFn Λ.recip t f) = piFn Λ.recip (t - Λ.recip k) (dzbar k f)) ∧
    (∀ {s t : ℝ} {f g : Cn n → ℂ}, f ∈ Aclass Λ.recip s → g ∈ Aclass Λ.recip t →
      C84.pi Λ.recip (s + t) (f * g) = C84.pi Λ.recip s f * C84.pi Λ.recip t g) ∧
    (∀ (w : ℝ) (Z : CVField n),
      piVF Λ.recip w Z ∈ HclassVF Λ.recip w ∧
      (CVFieldSmoothNear Z 0 → piVF Λ.recip w Z.conjugate = (piVF Λ.recip w Z).conjugate) ∧
      (Z.IsHol → (piVF Λ.recip w Z).IsHol)) ∧
    (∀ {w t : ℝ} {Z : CVField n} {f : Cn n → ℂ},
      Z ∈ Vclass Λ.recip w → f ∈ Aclass Λ.recip t →
      piFn Λ.recip (t - w) (Z.apply f) = (piVF Λ.recip w Z).apply (piFn Λ.recip t f) ∧
      piFn Λ.recip (t - w) (CVField.d f Z) = CVField.d (piFn Λ.recip t f) (piVF Λ.recip w Z)) ∧
    (∀ {w₁ w₂ : ℝ} {X Y : CVField n},
      X ∈ Vclass Λ.recip w₁ → Y ∈ Vclass Λ.recip w₂ →
      piVF Λ.recip (w₁ + w₂) (X.bracket Y) =
        (piVF Λ.recip w₁ X).bracket (piVF Λ.recip w₂ Y) ∧
      ∀ {t : ℝ} {f : Cn n → ℂ}, f ∈ Aclass Λ.recip t →
        piFn Λ.recip (t - w₁ - w₂) (CVField.ddbar f X Y) =
          CVField.ddbar (piFn Λ.recip t f) (piVF Λ.recip w₁ X) (piVF Λ.recip w₂ Y)) ∧
    (∀ (Ls : _root_.List (CVField n)) (w : Fin Ls.length → ℝ) {t : ℝ} {f : Cn n → ℂ},
      2 ≤ Ls.length →
      (∀ i : Fin Ls.length, Ls.get i ∈ Vclass Λ.recip (w i)) →
      f ∈ Aclass Λ.recip t →
      piFn Λ.recip (t - ∑ i : Fin Ls.length, w i) (evalListD f Ls) =
        evalListD (piFn Λ.recip t f)
          (_root_.List.ofFn fun i : Fin Ls.length => piVF Λ.recip (w i) (Ls.get i))) := by
  have hμ : ∀ i : Fin n, 0 < Λ.recip i := (Weight.isFinite_iff_recip_pos Λ).mp hfin
  have hbasic := Aclass.basic Λ
  have hl := lem31 Λ
  have hvc := (Vclass.calculus Λ).1
  -- Step 1: C-linearity, conjugation, Re/Im, Hclass projection, weight 0, and Aclass vanishing
  have step1 :
      (∀ (s : ℝ) {f g : Cn n → ℂ}, SmoothNear f 0 → SmoothNear g 0 →
          C84.pi Λ.recip s (f + g) = C84.pi Λ.recip s f + C84.pi Λ.recip s g) ∧
        (∀ (s : ℝ) (c : ℂ) {f : Cn n → ℂ}, SmoothNear f 0 →
          C84.pi Λ.recip s (c • f) = c • C84.pi Λ.recip s f) ∧
        (∀ (s : ℝ) {f : Cn n → ℂ}, SmoothNear f 0 →
          piFn Λ.recip s (fun z => conj (f z)) = (fun z => conj (piFn Λ.recip s f z)) ∧
          piFn Λ.recip s (cplx fun z => (f z).re) =
            cplx (fun z => (piFn Λ.recip s f z).re) ∧
          piFn Λ.recip s (cplx fun z => (f z).im) =
            cplx (fun z => (piFn Λ.recip s f z).im)) ∧
        (∀ (s : ℝ) (f : Cn n → ℂ), C84.pi Λ.recip s f ∈ Hclass Λ.recip s) ∧
        (∀ (s : ℝ) {P : Poly (Fin n)}, P ∈ Hclass Λ.recip s →
          C84.pi Λ.recip s (Poly.toFn P) = P) ∧
        (∀ f : Cn n → ℂ, C84.pi Λ.recip 0 f = MvPolynomial.C (f 0)) ∧
        (∀ {s : ℝ} (f : Cn n → ℂ), s ≠ 0 → piFn Λ.recip s f 0 = 0) ∧
        (∀ {s t : ℝ} {f : Cn n → ℂ}, f ∈ Aclass Λ.recip t → s < t →
          C84.pi Λ.recip s f = 0) := by
    refine ⟨fun s {_ _} hf hg => pi_add hμ s hf hg,
      fun s c {f} _ => pi_smul hμ s c f,
      ?_, pi_mem_Hclass Λ.recip, ?_, ?_, ?_, ?_⟩
    · intro s f hf
      refine ⟨piFn_conj hμ s hf, ?_, ?_⟩
      · rw [cplx_re_eq f, piFn_smul hμ s, piFn_add hμ s hf hf.conj,
          piFn_conj hμ s hf, ← cplx_re_eq (piFn Λ.recip s f)]
      · rw [cplx_im_eq f, piFn_smul hμ s, piFn_add hμ s hf (hf.conj.smul (-1)),
          piFn_smul hμ s (-1), piFn_conj hμ s hf, ← cplx_im_eq (piFn Λ.recip s f)]
    · intro s P hP
      apply Poly.ext_coeff
      intro α β
      rw [zcoeff_pi hμ]
      by_cases hwt : wt Λ.recip α β = s
      · simp only [hwt, ↓reduceIte, ← Poly.zcoeff_eq_wirt_div P α β]
      · simp only [hwt, ↓reduceIte]
        symm
        by_contra hne
        exact hwt (mem_Hclass_iff.mp hP α β hne)
    · intro f
      apply Poly.ext_coeff
      intro α β
      rw [zcoeff_pi hμ, Poly.zcoeff_C]
      by_cases h0 : α = 0 ∧ β = 0
      · obtain ⟨rfl, rfl⟩ := h0
        simp
      · have hne : wt Λ.recip α β ≠ 0 := mt (wt_eq_zero_iff_of_pos hμ).mp h0
        simp [h0, hne]
    · intro s f hs
      exact (hbasic.2.2.2.2.1.2.2.2 hfin).2 s hs _ (pi_mem_Hclass Λ.recip s f)
    · intro s t f hf hst
      apply Poly.ext_coeff
      intro α β
      rw [zcoeff_pi hμ, Poly.zcoeff_zero]
      by_cases hwt : wt Λ.recip α β = s
      · simp only [hwt, ↓reduceIte, hf.2 α β (hwt.trans_lt hst), zero_div]
      · simp [hwt]
  -- Step 2: Wirtinger coordinate derivatives dz and dzbar commute with piFn with weight shift
  have step2 : ∀ (t : ℝ) {f : Cn n → ℂ}, SmoothNear f 0 → ∀ k : Fin n,
      dz k (piFn Λ.recip t f) = piFn Λ.recip (t - Λ.recip k) (dz k f) ∧
      dzbar k (piFn Λ.recip t f) = piFn Λ.recip (t - Λ.recip k) (dzbar k f) := by
    intro t f hf k
    refine ⟨?_, ?_⟩
    · rw [piFn, piFn, Poly.dz_toFn]
      exact congrArg Poly.toFn (pderivZ_pi hμ t hf k)
    · rw [piFn, piFn, Poly.dzbar_toFn]
      exact congrArg Poly.toFn (pderivZbar_pi hμ t hf k)
  -- Step 3: Multiplicativity of pi on products of functions in Aclass(s) and Aclass(t)
  have step3 : ∀ {s t : ℝ} {f g : Cn n → ℂ}, f ∈ Aclass Λ.recip s → g ∈ Aclass Λ.recip t →
      C84.pi Λ.recip (s + t) (f * g) = C84.pi Λ.recip s f * C84.pi Λ.recip t g :=
    fun hf hg => pi_mul hμ hf hg
  -- Step 4: HclassVF membership, conjugation, and (1,0)-preservation for piVF
  have step4 : ∀ (w : ℝ) (Z : CVField n),
      piVF Λ.recip w Z ∈ HclassVF Λ.recip w ∧
      (CVFieldSmoothNear Z 0 → piVF Λ.recip w Z.conjugate = (piVF Λ.recip w Z).conjugate) ∧
      (Z.IsHol → (piVF Λ.recip w Z).IsHol) := by
    intro w Z
    refine ⟨piVF_mem_HclassVF Λ.recip w Z, ?_, ?_⟩
    · intro hZ
      rw [cvfieldSmoothNear_iff] at hZ
      have hsm_hol : ∀ k : Fin n, SmoothNear (Z.coeff k) 0 := by
        intro k
        obtain ⟨U, hU, h0, hUsm⟩ := hZ.1
        exact ⟨U, hU, h0, (VField.contDiffOn_iff_coeff Z.hol U).mp hUsm k⟩
      have hsm_bar : ∀ k : Fin n, SmoothNear (Z.coeffBar k) 0 := by
        intro k
        obtain ⟨U, hU, h0, hUsm⟩ := hZ.2
        have hcb : Z.coeffBar k = fun z => conj (Z.bar.coeff k z) := rfl
        rw [hcb]
        exact SmoothNear.conj ⟨U, hU, h0, (VField.contDiffOn_iff_coeff Z.bar U).mp hUsm k⟩
      apply cvfield_ext_coeffs
      · intro k
        have hzc : Z.conjugate.coeff k = fun z => conj (Z.coeffBar k z) := by
          funext z
          simp [CVField.conjugate, CVField.coeff, VField.coeff, CVField.coeffBar]
        have hrhs : (piVF Λ.recip w Z).conjugate.coeff k =
            fun z => conj ((piVF Λ.recip w Z).coeffBar k z) := by
          funext z
          simp [CVField.conjugate, CVField.coeff, VField.coeff, CVField.coeffBar]
        rw [hrhs]
        simp only [piVF, coeff_cvfieldOfCoeffs, coeffBar_cvfieldOfCoeffs, hzc,
          piFn_conj hμ _ (hsm_bar k)]
      · intro k
        have hzcb : Z.conjugate.coeffBar k = fun z => conj (Z.coeff k z) := by
          funext z
          simp [CVField.conjugate, CVField.coeff, VField.coeff, CVField.coeffBar]
        have hrhs : (piVF Λ.recip w Z).conjugate.coeffBar k =
            fun z => conj ((piVF Λ.recip w Z).coeff k z) := by
          funext z
          simp [CVField.conjugate, CVField.coeff, VField.coeff, CVField.coeffBar]
        rw [hrhs]
        simp only [piVF, coeff_cvfieldOfCoeffs, coeffBar_cvfieldOfCoeffs, hzcb,
          piFn_conj hμ _ (hsm_hol k)]
    · intro hhol
      unfold CVField.IsHol piVF cvfieldOfCoeffs
      dsimp only
      funext z
      apply Cn.ext
      intro k
      have hcb : Z.coeffBar k = 0 := by
        funext y
        simp [CVField.coeffBar, (show Z.bar = 0 from hhol)]
      simp [hcb, piFn_zero]
  -- Step 5: Compatibility of piFn with vector-field action Z.apply and 1-form pairing CVField.d
  have step5 : ∀ {w t : ℝ} {Z : CVField n} {f : Cn n → ℂ},
      Z ∈ Vclass Λ.recip w → f ∈ Aclass Λ.recip t →
      piFn Λ.recip (t - w) (Z.apply f) = (piVF Λ.recip w Z).apply (piFn Λ.recip t f) ∧
      piFn Λ.recip (t - w) (CVField.d f Z) = CVField.d (piFn Λ.recip t f) (piVF Λ.recip w Z) := by
    intro w t Z f hZ hf
    have hdz : ∀ k : Fin n, dz k f ∈ Aclass Λ.recip (t - Λ.recip k) :=
      fun k => (hl.1 t f hf k).1
    have hdzbar : ∀ k : Fin n, dzbar k f ∈ Aclass Λ.recip (t - Λ.recip k) :=
      fun k => (hl.1 t f hf k).2
    refine ⟨?_, ?_⟩
    · have happly_eq : ∀ (W : CVField n) (g : Cn n → ℂ),
          W.apply g = (∑ k : Fin n, W.coeff k * dz k g) + (∑ k : Fin n, W.coeffBar k * dzbar k g) := by
        intro W g; funext z; simp [CVField.apply_def, Finset.sum_apply]
      have hsm1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), SmoothNear (Z.coeff k * dz k f) 0 :=
        fun k _ => (hZ k).1.1.mul (hdz k).1
      have hsm2 : ∀ k ∈ (Finset.univ : Finset (Fin n)), SmoothNear (Z.coeffBar k * dzbar k f) 0 :=
        fun k _ => (hZ k).2.1.mul (hdzbar k).1
      rw [happly_eq Z f, happly_eq (piVF Λ.recip w Z) (piFn Λ.recip t f),
        piFn_add hμ (t - w) (smoothNear_sum Finset.univ hsm1) (smoothNear_sum Finset.univ hsm2),
        piFn_sum hμ (t - w) Finset.univ hsm1,
        piFn_sum hμ (t - w) Finset.univ hsm2]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [piFn_congr_wt Λ.recip (show t - w = (Λ.recip k - w) + (t - Λ.recip k) by ring),
          piFn_mul hμ (hZ k).1 (hdz k), (step2 t hf.1 k).1]
        rfl
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [piFn_congr_wt Λ.recip (show t - w = (Λ.recip k - w) + (t - Λ.recip k) by ring),
          piFn_mul hμ (hZ k).2 (hdzbar k), (step2 t hf.1 k).2]
        simp only [piVF, coeffBar_cvfieldOfCoeffs]
    · have hd_eq : ∀ (W : CVField n) (g : Cn n → ℂ),
          CVField.d g W = ∑ k : Fin n, dz k g * W.coeff k := by
        intro W g; funext z; simp [CVField.d, dAt_def, CVField.coeff, VField.coeff, Finset.sum_apply]
      have hsmd : ∀ k ∈ (Finset.univ : Finset (Fin n)), SmoothNear (dz k f * Z.coeff k) 0 :=
        fun k _ => (hdz k).1.mul (hZ k).1.1
      rw [hd_eq Z f, hd_eq (piVF Λ.recip w Z) (piFn Λ.recip t f),
        piFn_sum hμ (t - w) Finset.univ hsmd]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [piFn_congr_wt Λ.recip (show t - w = (t - Λ.recip k) + (Λ.recip k - w) by ring),
        piFn_mul hμ (hdz k) (hZ k).1, (step2 t hf.1 k).1]
      rfl
  -- Step 6: Compatibility of piVF with Lie bracket and piFn with complex Hessian CVField.ddbar
  have step6 : ∀ {w₁ w₂ : ℝ} {X Y : CVField n},
      X ∈ Vclass Λ.recip w₁ → Y ∈ Vclass Λ.recip w₂ →
      piVF Λ.recip (w₁ + w₂) (X.bracket Y) =
        (piVF Λ.recip w₁ X).bracket (piVF Λ.recip w₂ Y) ∧
      ∀ {t : ℝ} {f : Cn n → ℂ}, f ∈ Aclass Λ.recip t →
        piFn Λ.recip (t - w₁ - w₂) (CVField.ddbar f X Y) =
          CVField.ddbar (piFn Λ.recip t f) (piVF Λ.recip w₁ X) (piVF Λ.recip w₂ Y) := by
    intro w₁ w₂ X Y hX hY
    refine ⟨?_, ?_⟩
    · apply cvfield_ext_coeffs
      · intro k
        have hc_eq : ∀ A B : CVField n,
            (A.bracket B).coeff k = A.apply (B.coeff k) - B.apply (A.coeff k) :=
          fun A B => funext fun z => CVField.bracket_coeff A B k z
        have hXY_sm : SmoothNear (X.apply (Y.coeff k)) 0 := (hvc.1 _ _ _ (hY k).1 _ hX).1
        have hYX_sm : SmoothNear (Y.apply (X.coeff k)) 0 := (hvc.1 _ _ _ (hX k).1 _ hY).1
        change piFn Λ.recip (Λ.recip k - (w₁ + w₂)) ((X.bracket Y).coeff k) =
          ((piVF Λ.recip w₁ X).bracket (piVF Λ.recip w₂ Y)).coeff k
        rw [hc_eq X Y, hc_eq (piVF Λ.recip w₁ X) (piVF Λ.recip w₂ Y),
          piFn_sub hμ _ hXY_sm hYX_sm]
        congr 1
        · rw [piFn_congr_wt Λ.recip (show Λ.recip k - (w₁ + w₂) = (Λ.recip k - w₂) - w₁ by ring),
            (step5 hX (hY k).1).1]
          rfl
        · rw [piFn_congr_wt Λ.recip (show Λ.recip k - (w₁ + w₂) = (Λ.recip k - w₁) - w₂ by ring),
            (step5 hY (hX k).1).1]
          rfl
      · intro k
        have hcb_eq : ∀ A B : CVField n,
            (A.bracket B).coeffBar k = A.apply (B.coeffBar k) - B.apply (A.coeffBar k) :=
          fun A B => funext fun z => bracket_coeffBar A B k z
        have hXY_sm : SmoothNear (X.apply (Y.coeffBar k)) 0 := (hvc.1 _ _ _ (hY k).2 _ hX).1
        have hYX_sm : SmoothNear (Y.apply (X.coeffBar k)) 0 := (hvc.1 _ _ _ (hX k).2 _ hY).1
        conv_lhs => simp only [piVF, coeffBar_cvfieldOfCoeffs]
        rw [hcb_eq X Y, hcb_eq (piVF Λ.recip w₁ X) (piVF Λ.recip w₂ Y),
          piFn_sub hμ _ hXY_sm hYX_sm]
        congr 1
        · rw [piFn_congr_wt Λ.recip (show Λ.recip k - (w₁ + w₂) = (Λ.recip k - w₂) - w₁ by ring),
            (step5 hX (hY k).2).1]
          simp only [piVF, coeffBar_cvfieldOfCoeffs]
        · rw [piFn_congr_wt Λ.recip (show Λ.recip k - (w₁ + w₂) = (Λ.recip k - w₁) - w₂ by ring),
            (step5 hY (hX k).2).1]
          simp only [piVF, coeffBar_cvfieldOfCoeffs]
    · intro t f hf
      have hddbar_eq : ∀ (g : Cn n → ℂ) (A B : CVField n),
          CVField.ddbar g A B =
            ∑ j : Fin n, ∑ k : Fin n,
              dz j (dzbar k g) * (A.coeff j * B.coeffBar k - B.coeff j * A.coeffBar k) := by
        intro g A B; funext z; rw [ddbar_eq_sum]; simp [Finset.sum_apply]
      have hmul_a : ∀ {t₁ t₂ : ℝ} {g₁ g₂ : Cn n → ℂ},
          g₁ ∈ Aclass Λ.recip t₁ → g₂ ∈ Aclass Λ.recip t₂ →
          g₁ * g₂ ∈ Aclass Λ.recip (t₁ + t₂) := by
        intro t₁ t₂ g₁ g₂ hg₁ hg₂
        have hp := hl.2.2.2.1 2 ![t₁, t₂] ![g₁, g₂] fun i => by
          fin_cases i
          · exact hg₁
          · exact hg₂
        simpa [Fin.prod_univ_two, Fin.sum_univ_two] using hp
      have hsub_a : ∀ {s : ℝ} {g₁ g₂ : Cn n → ℂ},
          g₁ ∈ Aclass Λ.recip s → g₂ ∈ Aclass Λ.recip s → g₁ - g₂ ∈ Aclass Λ.recip s := by
        intro s g₁ g₂ hg₁ hg₂
        have hneg : -g₂ = (-1 : ℂ) • g₂ := by funext z; simp
        rw [sub_eq_add_neg, hneg]
        exact (hbasic.1 s).2.1 _ hg₁ _ ((hbasic.1 s).2.2.1 (-1) _ hg₂)
      have hfbar : ∀ k : Fin n, dzbar k f ∈ Aclass Λ.recip (t - Λ.recip k) :=
        fun k => (hl.1 t f hf k).2
      have hfjk : ∀ j k : Fin n, dz j (dzbar k f) ∈ Aclass Λ.recip (t - Λ.recip k - Λ.recip j) :=
        fun j k => (hl.1 _ _ (hfbar k) j).1
      have hdjk_mem : ∀ j k : Fin n,
          X.coeff j * Y.coeffBar k - Y.coeff j * X.coeffBar k ∈
            Aclass Λ.recip ((Λ.recip j - w₁) + (Λ.recip k - w₂)) := by
        intro j k
        have hxy : X.coeff j * Y.coeffBar k ∈
            Aclass Λ.recip ((Λ.recip j - w₁) + (Λ.recip k - w₂)) :=
          hmul_a (hX j).1 (hY k).2
        have hyx : Y.coeff j * X.coeffBar k ∈
            Aclass Λ.recip ((Λ.recip j - w₁) + (Λ.recip k - w₂)) :=
          (show (Λ.recip j - w₂) + (Λ.recip k - w₁) =
            (Λ.recip j - w₁) + (Λ.recip k - w₂) by ring) ▸ hmul_a (hY j).1 (hX k).2
        exact hsub_a hxy hyx
      have hterm_sm : ∀ j k : Fin n,
          SmoothNear (dz j (dzbar k f) *
            (X.coeff j * Y.coeffBar k - Y.coeff j * X.coeffBar k)) 0 :=
        fun j k => (hfjk j k).1.mul (hdjk_mem j k).1
      rw [hddbar_eq f X Y, hddbar_eq (piFn Λ.recip t f) (piVF Λ.recip w₁ X) (piVF Λ.recip w₂ Y),
        piFn_sum hμ (t - w₁ - w₂) Finset.univ
          (fun j _ => smoothNear_sum Finset.univ (fun k _ => hterm_sm j k))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [piFn_sum hμ (t - w₁ - w₂) Finset.univ (fun k _ => hterm_sm j k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [piFn_congr_wt Λ.recip
          (show t - w₁ - w₂ =
            (t - Λ.recip k - Λ.recip j) + ((Λ.recip j - w₁) + (Λ.recip k - w₂)) by ring),
        piFn_mul hμ (hfjk j k) (hdjk_mem j k)]
      congr 1
      · rw [← (step2 (t - Λ.recip k) (hfbar k).1 j).1, ← (step2 t hf.1 k).2]
      · rw [piFn_sub hμ _ ((hX j).1.1.mul (hY k).2.1) ((hY j).1.1.mul (hX k).2.1),
          piFn_mul hμ (hX j).1 (hY k).2,
          piFn_congr_wt Λ.recip
            (show (Λ.recip j - w₁) + (Λ.recip k - w₂) =
              (Λ.recip j - w₂) + (Λ.recip k - w₁) by ring),
          piFn_mul hμ (hY j).1 (hX k).2]
        simp only [piVF, coeff_cvfieldOfCoeffs, coeffBar_cvfieldOfCoeffs]
  -- Step 7: List evaluation compatibility evalListD by induction on list length >= 2
  have step7 : ∀ (Ls : _root_.List (CVField n)) (w : Fin Ls.length → ℝ) {t : ℝ} {f : Cn n → ℂ},
      2 ≤ Ls.length →
      (∀ i : Fin Ls.length, Ls.get i ∈ Vclass Λ.recip (w i)) →
      f ∈ Aclass Λ.recip t →
      piFn Λ.recip (t - ∑ i : Fin Ls.length, w i) (evalListD f Ls) =
        evalListD (piFn Λ.recip t f)
          (_root_.List.ofFn fun i : Fin Ls.length => piVF Λ.recip (w i) (Ls.get i)) := by
    intro Ls
    induction Ls with
    | nil =>
      intro _ _ _ hlen _ _
      simp at hlen
    | cons L₁ tail ih =>
      rcases tail with _ | ⟨L₂, rest⟩
      · intro _ _ _ hlen _ _
        simp at hlen
      · rcases rest with _ | ⟨L₃, rest'⟩
        · intro w t f _ hw hf
          have hofFn : (_root_.List.ofFn fun i : Fin [L₁, L₂].length =>
              piVF Λ.recip (w i) ([L₁, L₂].get i)) =
              [piVF Λ.recip (w 0) L₁, piVF Λ.recip (w 1) L₂] := by
            simp [_root_.List.ofFn_succ]
          have hsum : (∑ i : Fin [L₁, L₂].length, w i) = w 0 + w 1 := Fin.sum_univ_two w
          have hL₁ : L₁ ∈ Vclass Λ.recip (w 0) := hw 0
          have hL₂ : L₂ ∈ Vclass Λ.recip (w 1) := hw 1
          have hbr : L₁.bracket L₂ ∈ Vclass Λ.recip (w 0 + w 1) :=
            hvc.2.1 (w 0) (w 1) L₁ hL₁ L₂ hL₂
          rw [hofFn, hsum, evalListD_pair, evalListD_pair,
            (step5 hbr hf).2, (step6 hL₁ hL₂).1]
        · intro w t f _ hw hf
          have htail_len : 2 ≤ (L₂ :: L₃ :: rest').length := by simp
          let tail' := _root_.List.ofFn fun i : Fin (L₂ :: L₃ :: rest').length =>
            piVF Λ.recip (w i.succ) ((L₂ :: L₃ :: rest').get i)
          have htail'_len : 2 ≤ tail'.length := by simp [tail']
          have hofFn : (_root_.List.ofFn fun i : Fin (L₁ :: L₂ :: L₃ :: rest').length =>
              piVF Λ.recip (w i) ((L₁ :: L₂ :: L₃ :: rest').get i)) =
              piVF Λ.recip (w 0) L₁ :: tail' :=
            _root_.List.ofFn_succ
          have hsum : (∑ i : Fin (L₁ :: L₂ :: L₃ :: rest').length, w i) =
              w 0 + ∑ i : Fin (L₂ :: L₃ :: rest').length, w i.succ := Fin.sum_univ_succ w
          have htail_mem : evalListD f (L₂ :: L₃ :: rest') ∈
              Aclass Λ.recip (t - ∑ i : Fin (L₂ :: L₃ :: rest').length, w i.succ) :=
            (hvc.2.2.2.2.2 t f hf).1 (L₂ :: L₃ :: rest') (fun i => w i.succ) htail_len
              (fun i => hw i.succ)
          have hL₁ : L₁ ∈ Vclass Λ.recip (w 0) := hw 0
          rw [hofFn, hsum,
            evalListD_cons_of_two_le f L₁ htail_len,
            evalListD_cons_of_two_le (piFn Λ.recip t f) (piVF Λ.recip (w 0) L₁) htail'_len,
            piFn_congr_wt Λ.recip
              (show t - (w 0 + ∑ i : Fin (L₂ :: L₃ :: rest').length, w i.succ) =
                (t - ∑ i : Fin (L₂ :: L₃ :: rest').length, w i.succ) - w 0 by ring),
            (step5 hL₁ htail_mem).1,
            ih (fun i => w i.succ) htail_len (fun i => hw i.succ) hf]
  exact ⟨step1, step2, step3, step4, step5, step6, step7⟩

end Catlin.C84.pi
