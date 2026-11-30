import Mathlib
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.LetterWeights
import Catlin.C84.W1b.LeviBlock
import Catlin.C84.W1b.Prop32
import Catlin.C84.W1c.HypT
import Catlin.C84.W1c.Lem42
import Catlin.C84.W1c.PiCalculus
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

section TruncIdentitiesHelpers

private theorem foldr_zero_exp {m : ℕ} (l : _root_.List (Fin m))
    (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(0 : Fin m → ℕ) k] g) f = f := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [_root_.List.foldr_cons, Pi.zero_apply, Function.iterate_zero, id_eq]
    exact ih

private theorem foldr_single_notMem {m : ℕ} (l : _root_.List (Fin m)) {j : Fin m}
    (hj : j ∉ l) (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(Pi.single j 1 : Fin m → ℕ) k] g) f = f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ j := fun h => hj (by simp [h])
    have hjt : j ∉ t := fun h => hj (by simp [h])
    simp [Pi.single_eq_of_ne hne, ih hjt]

private theorem foldr_single_of_mem {m : ℕ} {l : _root_.List (Fin m)} (hl : l.Nodup) {j : Fin m}
    (hj : j ∈ l) (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(Pi.single j 1 : Fin m → ℕ) k] g) f = D j f := by
  induction l with
  | nil => nomatch hj
  | cons a t ih =>
    rw [_root_.List.nodup_cons] at hl
    rcases _root_.List.mem_cons.mp hj with rfl | hjt
    · simp [foldr_single_notMem t hl.1 D f]
    · have hne : a ≠ j := fun h => hl.1 (h ▸ hjt)
      simp [Pi.single_eq_of_ne hne, ih hl.2 hjt]

private theorem wirt_single_zero {n : ℕ} (j : Fin n) (f : Cn n → ℂ) :
    wirt (Pi.single j 1) 0 f = dz j f := by
  unfold wirt wirtDir
  rw [foldr_zero_exp (_root_.List.finRange n) (fun k => dzbarDir (Cn.e k)) f,
    foldr_single_of_mem (_root_.List.nodup_finRange n) (_root_.List.mem_finRange j)
      (fun k => dzDir (Cn.e k)) f]
  rfl

private theorem wirt_zero_single {n : ℕ} (j : Fin n) (f : Cn n → ℂ) :
    wirt 0 (Pi.single j 1) f = dzbar j f := by
  unfold wirt wirtDir
  rw [foldr_single_of_mem (_root_.List.nodup_finRange n) (_root_.List.mem_finRange j)
      (fun k => dzbarDir (Cn.e k)) f,
    foldr_zero_exp (_root_.List.finRange n) (fun k => dzDir (Cn.e k)) _]
  rfl

private theorem midxFact_single {n : ℕ} (j : Fin n) : midxFact (Pi.single j 1 : Fin n → ℕ) = 1 := by
  unfold midxFact
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases h : i = j <;> simp [h]

private theorem wt_single_zero {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) :
    wt μ (Pi.single j 1) 0 = μ j := by
  unfold wt
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem wt_zero_single {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) :
    wt μ 0 (Pi.single j 1) = μ j := by
  unfold wt
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem toFn_add_apply {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p + q) z = Poly.toFn p z + Poly.toFn q z := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_smul_apply {n : ℕ} (a : ℂ) (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (a • p) z = a * Poly.toFn p z := by
  rw [MvPolynomial.smul_eq_C_mul]
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_zmono_single_zero {n : ℕ} (i₀ : Fin n) (z : Cn n) :
    Poly.toFn (Poly.zmono (Pi.single i₀ 1) 0) z = z i₀ := by
  change Poly.zeval (Poly.zmono (Pi.single i₀ 1) 0) (fun j => z j) = z i₀
  rw [Poly.zeval_mono]
  have hp2 : (∏ i : Fin n, conj (z i) ^ (0 : Fin n → ℕ) i) = 1 := by simp
  rw [hp2, mul_one, Finset.prod_eq_single i₀]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))

private theorem toFn_zmono_zero_single {n : ℕ} (i₀ : Fin n) (z : Cn n) :
    Poly.toFn (Poly.zmono 0 (Pi.single i₀ 1)) z = conj (z i₀) := by
  change Poly.zeval (Poly.zmono 0 (Pi.single i₀ 1)) (fun j => z j) = conj (z i₀)
  rw [Poly.zeval_mono]
  have hp1 : (∏ i : Fin n, z i ^ (0 : Fin n → ℕ) i) = 1 := by simp
  rw [hp1, one_mul, Finset.prod_eq_single i₀]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))

private theorem piVF_ofHol {n : ℕ} (μ : Fin n → ℝ) (w : ℝ) (X : VField n) :
    piVF μ w (CVField.ofHol X) = CVField.ofHol (piVF10 μ w X) := by
  apply CVField.ext
  · rfl
  · funext z
    apply Cn.ext
    intro k
    have hcb : (CVField.ofHol X).coeffBar k = 0 := by
      funext y
      simp [CVField.coeffBar]
    change conj (piFn μ (μ k - w) ((CVField.ofHol X).coeffBar k) z) = 0
    rw [hcb]
    simp [piFn, pi_zero, Poly.toFn, Poly.zeval]

private theorem piVF_ofBar {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite) (w : ℝ) {X : VField n}
    (hhol : CVField.ofHol X ∈ Vclass Λ.recip w) :
    piVF Λ.recip w (CVField.ofBar X) = CVField.ofBar (piVF10 Λ.recip w X) := by
  have hsm : CVFieldSmoothNear (CVField.ofHol X) 0 := Vclass.cvfieldSmoothNear hhol
  have hconj := ((C84.pi.calculus hfin).2.2.2.1 w (CVField.ofHol X)).2.1 hsm
  rw [← CVField.conjugate_ofHol X, hconj, piVF_ofHol]
  rfl

private theorem cplx_truncFunR_eq_piFn {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    (D : BoundaryData n) (k : Fin n) (hsm : SmoothNear (cplx (D.r k)) 0) :
    cplx ((truncation Λ D).r k) = piFn Λ.recip (Λ.recip k) (cplx (D.r k)) := by
  have hre := ((C84.pi.calculus hfin).1.2.2.1 (Λ.recip k) hsm).2.1
  have hcplx : (cplx fun z => (cplx (D.r k) z).re) = cplx (D.r k) := by
    funext z
    simp [cplx]
  rw [hcplx] at hre
  have htr : cplx ((truncation Λ D).r k) =
      cplx fun z => (piFn Λ.recip (Λ.recip k) (cplx (D.r k)) z).re := by
    funext z
    simp [truncation_r, truncFunR, truncPolyR, piFn, cplx]
  exact htr.trans hre.symm

private theorem piFn_zero_wt {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    (f : Cn n → ℂ) (z : Cn n) :
    piFn Λ.recip 0 f z = f 0 := by
  have h0 := (C84.pi.calculus hfin).1.2.2.2.2.2.1 f
  simp [piFn, h0, Poly.toFn]

private theorem piFn_eq_zero_of_eqOn {n : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    {W : Set (Cn n)} (hW : IsOpen W) (h0W : (0 : Cn n) ∈ W)
    {F : Cn n → ℂ} (hF : ∀ y ∈ W, F y = 0) (z : Cn n) :
    piFn μ s F z = 0 := by
  have hev : F =ᶠ[nhds 0] (0 : Cn n → ℂ) :=
    Filter.eventuallyEq_of_mem (hW.mem_nhds h0W) fun y hy => hF y hy
  have hpi : pi μ s F = 0 := (pi_congr_of_eventuallyEq μ s hev).trans (pi_zero μ s)
  simp [piFn, hpi, Poly.toFn, Poly.zeval]

private theorem piVF10_apply_eq_piFn {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {w t : ℝ} {X : VField n} {f : Cn n → ℂ}
    (hX : CVField.ofHol X ∈ Vclass Λ.recip w) (hf : f ∈ Aclass Λ.recip t) :
    (piVF10 Λ.recip w X).apply (piFn Λ.recip t f) =
      piFn Λ.recip (t - w) (X.apply f) := by
  have hcalc := ((C84.pi.calculus hfin).2.2.2.2.1 hX hf).1
  rw [CVField.apply_ofHol, piVF_ofHol, CVField.apply_ofHol] at hcalc
  exact hcalc.symm

private theorem piVF10_apply_eq_zero_of_eqOn {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {w t : ℝ} {X : VField n} {f : Cn n → ℂ}
    (hX : CVField.ofHol X ∈ Vclass Λ.recip w) (hf : f ∈ Aclass Λ.recip t)
    {W : Set (Cn n)} (hW : IsOpen W) (h0W : (0 : Cn n) ∈ W)
    (hvan : ∀ y ∈ W, X.apply f y = 0) (z : Cn n) :
    (piVF10 Λ.recip w X).apply (piFn Λ.recip t f) z = 0 := by
  rw [congrFun (piVF10_apply_eq_piFn hfin hX hf) z]
  exact piFn_eq_zero_of_eqOn Λ.recip (t - w) hW h0W hvan z

private theorem ddbar_piVF10_eq_piFn {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {w₁ w₂ t : ℝ} {X Y : VField n} {f : Cn n → ℂ}
    (hX : CVField.ofHol X ∈ Vclass Λ.recip w₁)
    (hYhol : CVField.ofHol Y ∈ Vclass Λ.recip w₂)
    (hYbar : CVField.ofBar Y ∈ Vclass Λ.recip w₂)
    (hf : f ∈ Aclass Λ.recip t) :
    CVField.ddbar (piFn Λ.recip t f)
        (CVField.ofHol (piVF10 Λ.recip w₁ X))
        (CVField.ofBar (piVF10 Λ.recip w₂ Y)) =
      piFn Λ.recip (t - w₁ - w₂) (CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y)) := by
  have hcalc := ((C84.pi.calculus hfin).2.2.2.2.2.1 hX hYbar).2 hf
  rw [piVF_ofHol, piVF_ofBar hfin w₂ hYhol] at hcalc
  exact hcalc.symm

private theorem ddbar_piVF10_eq_zero_of_eqOn {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {w₁ w₂ t : ℝ} {X Y : VField n} {f : Cn n → ℂ}
    (hX : CVField.ofHol X ∈ Vclass Λ.recip w₁)
    (hYhol : CVField.ofHol Y ∈ Vclass Λ.recip w₂)
    (hYbar : CVField.ofBar Y ∈ Vclass Λ.recip w₂)
    (hf : f ∈ Aclass Λ.recip t)
    {W : Set (Cn n)} (hW : IsOpen W) (h0W : (0 : Cn n) ∈ W)
    (hvan : ∀ y ∈ W, CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) y = 0)
    (z : Cn n) :
    CVField.ddbar (piFn Λ.recip t f)
        (CVField.ofHol (piVF10 Λ.recip w₁ X))
        (CVField.ofBar (piVF10 Λ.recip w₂ Y)) z = 0 := by
  rw [congrFun (ddbar_piVF10_eq_piFn hfin hX hYhol hYbar hf) z]
  exact piFn_eq_zero_of_eqOn Λ.recip (t - w₁ - w₂) hW h0W hvan z

private theorem mem_Aclass_of_mem_HclassFn {n : ℕ} {μ : Fin n → ℝ} {t : ℝ}
    {f : Cn n → ℂ} (hf : f ∈ HclassFn μ t) : f ∈ Aclass μ t := by
  obtain ⟨P, hP, rfl⟩ := hf
  refine ⟨Poly.smoothNear_toFn P 0, fun α β hlt => ?_⟩
  have hc : Poly.zcoeff P α β = 0 := by
    by_contra hne
    exact hlt.ne (mem_Hclass_iff.mp hP α β hne)
  rw [Poly.wirt_toFn_zero, hc]
  simp

private theorem smoothNear_of_mem_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {w : ℝ}
    {L : VField n} (hL : L ∈ HclassVF10 μ w) : SmoothNear L 0 :=
  Vclass10.smoothNear fun k => mem_Aclass_of_mem_HclassFn (hL k)

end TruncIdentitiesHelpers

/-- [c84:aux:W1-trunc-identities] Under `(T_v)`, the boundary-system identities, normal-variable
decomposition `r̃₁ = 2 Re(c z₁) + P₁`, global nonvanishing of `dr̃₁`, Levi rank `p` at `0`,
weight-`1 - 1/λ_k` list truncation, and `𝒯_{v+1}` identities pass to the truncation `B̃_v` on
`ℂⁿ`. -/
theorem truncIdentities {n : ℕ} {U : Set (Cn n)} {p v : ℕ} {Λ : Weight n}
    {B : BoundarySystem n U 0 p v} (hT : HypT Λ B) :
    let Dtilde : BoundaryData n := truncation Λ B.toBoundaryData
    let r1Tilde : Cn n → ℝ := Dtilde.r ⟨0, B.hn⟩
    let c : ℂ := dz ⟨0, B.hn⟩ (cplx B.r1) 0
    (∀ j : Fin n, 1 ≤ j.val → j.val < v → ∀ z : Cn n,
      (Dtilde.L j).apply (cplx r1Tilde) z = 0) ∧
    (∀ j k : Fin n, p + 1 ≤ j.val → j.val < v → 1 ≤ k.val → k.val ≤ p → ∀ z : Cn n,
      CVField.ddbar (cplx r1Tilde) (CVField.ofHol (Dtilde.L j)) (CVField.ofBar (Dtilde.L k)) z = 0) ∧
    (∀ k j : Fin n, p + 1 ≤ k.val → k.val < j.val → j.val < v → ∀ z : Cn n,
      (Dtilde.L j).apply (cplx (Dtilde.r k)) z = 0) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (∀ z : Cn n, (Dtilde.L k).apply (cplx (Dtilde.r k)) z = (B.L k).apply (cplx (B.r k)) 0) ∧
      (B.L k).apply (cplx (B.r k)) 0 ≠ 0) ∧
    (∀ i j : Fin n, 1 ≤ i.val → i.val ≤ p → 1 ≤ j.val → j.val ≤ p → ∀ z : Cn n,
      CVField.ddbar (cplx r1Tilde) (CVField.ofHol (Dtilde.L i)) (CVField.ofBar (Dtilde.L j)) z =
        CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L i)) (CVField.ofBar (B.L j)) 0) ∧
    (c ≠ 0 ∧
      (∃ P₁ ∈ Hclass Λ.recip 1,
        (∀ α β : Fin n → ℕ, Poly.zcoeff P₁ α β ≠ 0 → α ⟨0, B.hn⟩ = 0 ∧ β ⟨0, B.hn⟩ = 0) ∧
        (∀ z : Cn n, (Poly.toFn P₁ z).im = 0) ∧
        (∀ z : Cn n, r1Tilde z = 2 * (c * z ⟨0, B.hn⟩).re + (Poly.toFn P₁ z).re)) ∧
      (∀ z : Cn n, fderiv ℝ r1Tilde z ≠ 0) ∧
      cplx r1Tilde ∈ HclassFn Λ.recip 1 ∧
      cplx r1Tilde ∈ Aclass Λ.recip 1) ∧
    leviRank r1Tilde 0 = p ∧
    (∀ (k : Fin n) (w : Word n),
      2 ≤ w.length →
      (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v) →
      w.weightVal Λ.recip = 1 - Λ.recip k →
      piFn Λ.recip (Λ.recip k) (evalListD (cplx B.r1) (Word.realize B.L w)) =
        evalListD (cplx r1Tilde) (Word.realize Dtilde.L w)) ∧
    (∀ (hv : v < n) (g : GermConvention n U 0),
      B.toBoundaryData.IsSectionT U p v B.hn 0 g →
      Dtilde.SatisfiesTOn p v B.hn Set.univ (truncStepField Λ v g.field)) := by
  intro Dtilde r1Tilde c
  let i₀ : Fin n := ⟨0, B.hn⟩
  have hD_L : ∀ j : Fin n, Dtilde.L j = piVF10 Λ.recip (Λ.recip j) (B.L j) :=
    fun _ => rfl
  have hr1T_eq : cplx r1Tilde = piFn Λ.recip 1 (cplx B.r1) := by
    have h := cplx_truncFunR_eq_piFn hT.isFinite B.toBoundaryData i₀ hT.r1_mem_one.1
    rw [hT.hypW.recip_zero B.hn] at h
    exact h
  have hrkT_eq : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      cplx (Dtilde.r k) = piFn Λ.recip (Λ.recip k) (cplx (B.r k)) :=
    fun k hk1 hkv => cplx_truncFunR_eq_piFn hT.isFinite B.toBoundaryData k (hT.rk_mem k hk1 hkv).1
  -- Step 1: Weight-class memberships of L_j, L ∈ 𝒯_{v+1}(ℬ_v)_0, and r_k
  have step1 :
      (∀ j : Fin n, 1 ≤ j.val → j.val < v →
        CVField.ofHol (B.L j) ∈ Vclass Λ.recip (Λ.recip j) ∧
        CVField.ofBar (B.L j) ∈ Vclass Λ.recip (Λ.recip j)) ∧
      (∀ (hv : v < n) (g : GermConvention n U 0),
        B.toBoundaryData.IsSectionT U p v B.hn 0 g →
        CVField.ofHol g.field ∈ Vclass Λ.recip (Λ.recip ⟨v, hv⟩)) ∧
      cplx B.r1 ∈ Aclass Λ.recip 1 ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k)) :=
    ⟨(letterWeights Λ B hT.hypWv).2,
     fun hv g hg => ofHol_mem_Vclass_iff.mpr (prop32 Λ B hv hT.hypWv g hg).2,
     hT.r1_mem_one,
     hT.rk_mem⟩
  -- Step 2: (a), (c), and the L̃ r̃_1 ≡ 0, L̃ r̃_k ≡ 0 clauses of the last sentence
  have step2 :
      (∀ j : Fin n, 1 ≤ j.val → j.val < v → ∀ z : Cn n,
        (Dtilde.L j).apply (cplx r1Tilde) z = 0) ∧
      (∀ k j : Fin n, p + 1 ≤ k.val → k.val < j.val → j.val < v → ∀ z : Cn n,
        (Dtilde.L j).apply (cplx (Dtilde.r k)) z = 0) ∧
      (∀ (hv : v < n) (g : GermConvention n U 0),
        B.toBoundaryData.IsSectionT U p v B.hn 0 g →
        (∀ z ∈ (Set.univ : Set (Cn n)),
          (truncStepField Λ v g.field).apply (cplx (Dtilde.r ⟨0, B.hn⟩)) z = 0) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ (Set.univ : Set (Cn n)),
          (truncStepField Λ v g.field).apply (cplx (Dtilde.r k)) z = 0)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj1 hjv z
      rw [hD_L j, hr1T_eq]
      have htang : ∀ y ∈ U, (B.L j).apply (cplx B.r1) y = 0 := by
        by_cases hjp : j.val ≤ p
        · exact B.bs1_tang j hj1 hjp
        · exact (B.bs2_a j (by omega) hjv).1
      exact piVF10_apply_eq_zero_of_eqOn hT.isFinite (step1.1 j hj1 hjv).1 step1.2.2.1
        B.isOpen_ambient B.hz₀ htang z
    · intro k j hk1 hkj hjv z
      have hjp : p + 1 ≤ j.val := by omega
      have hj1 : 1 ≤ j.val := by omega
      rw [hD_L j, hrkT_eq k hk1 (Nat.lt_trans hkj hjv)]
      exact piVF10_apply_eq_zero_of_eqOn hT.isFinite (step1.1 j hj1 hjv).1
        (step1.2.2.2 k hk1 (Nat.lt_trans hkj hjv)) B.isOpen_ambient B.hz₀
        ((B.bs2_a j hjp hjv).2.2 k hk1 hkj) z
    · intro hv g hg
      have hstep : truncStepField Λ v g.field = piVF10 Λ.recip (Λ.recip ⟨v, hv⟩) g.field := by
        simp [truncStepField, hv]
      refine ⟨fun z _ => ?_, fun k hk1 hkv z _ => ?_⟩
      · change (truncStepField Λ v g.field).apply (cplx r1Tilde) z = 0
        rw [hstep, hr1T_eq]
        exact piVF10_apply_eq_zero_of_eqOn hT.isFinite (step1.2.1 hv g hg) step1.2.2.1
          g.isOpen_nhd g.mem_nhd hg.1 z
      · rw [hstep, hrkT_eq k hk1 hkv]
        exact piVF10_apply_eq_zero_of_eqOn hT.isFinite (step1.2.1 hv g hg)
          (step1.2.2.2 k hk1 hkv) g.isOpen_nhd g.mem_nhd (hg.2.2 k hk1 hkv) z
  -- Step 3: (b) and the ∂∂̄r̃_1(L̃, L̃̄_k) ≡ 0 clause of the last sentence
  have step3 :
      (∀ j k : Fin n, p + 1 ≤ j.val → j.val < v → 1 ≤ k.val → k.val ≤ p → ∀ z : Cn n,
        CVField.ddbar (cplx r1Tilde) (CVField.ofHol (Dtilde.L j)) (CVField.ofBar (Dtilde.L k)) z = 0) ∧
      (∀ (hv : v < n) (g : GermConvention n U 0),
        B.toBoundaryData.IsSectionT U p v B.hn 0 g →
        ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ (Set.univ : Set (Cn n)),
          CVField.ddbar (cplx (Dtilde.r ⟨0, B.hn⟩))
            (CVField.ofHol (truncStepField Λ v g.field)) (CVField.ofBar (Dtilde.L k)) z = 0) := by
    refine ⟨?_, ?_⟩
    · intro j k hj1 hjv hk1 hkp z
      have hj1' : 1 ≤ j.val := by omega
      have hkv : k.val < v := by have := B.hpv; omega
      rw [hD_L j, hD_L k, hr1T_eq]
      exact ddbar_piVF10_eq_zero_of_eqOn hT.isFinite (step1.1 j hj1' hjv).1
        (step1.1 k hk1 hkv).1 (step1.1 k hk1 hkv).2 step1.2.2.1
        B.isOpen_ambient B.hz₀ ((B.bs2_a j hj1 hjv).2.1 k hk1 hkp) z
    · intro hv g hg k hk1 hkp z _
      have hkv : k.val < v := by have := B.hpv; omega
      have hstep : truncStepField Λ v g.field = piVF10 Λ.recip (Λ.recip ⟨v, hv⟩) g.field := by
        simp [truncStepField, hv]
      change CVField.ddbar (cplx r1Tilde)
        (CVField.ofHol (truncStepField Λ v g.field)) (CVField.ofBar (Dtilde.L k)) z = 0
      rw [hstep, hD_L k, hr1T_eq]
      exact ddbar_piVF10_eq_zero_of_eqOn hT.isFinite (step1.2.1 hv g hg)
        (step1.1 k hk1 hkv).1 (step1.1 k hk1 hkv).2 step1.2.2.1
        g.isOpen_nhd g.mem_nhd (hg.2.1 k hk1 hkp) z
  -- Step 4: (d) Constant nonvanishing diagonal identities L̃_k r̃_k ≡ (L_k r_k)(0) ≠ 0
  have step4 :
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        (∀ z : Cn n, (Dtilde.L k).apply (cplx (Dtilde.r k)) z = (B.L k).apply (cplx (B.r k)) 0) ∧
        (B.L k).apply (cplx (B.r k)) 0 ≠ 0 := by
    intro k hk1 hkv
    have hk1' : 1 ≤ k.val := by omega
    refine ⟨fun z => ?_, B.bs2_e k hk1 hkv⟩
    rw [hD_L k, hrkT_eq k hk1 hkv,
      congrFun (piVF10_apply_eq_piFn hT.isFinite (step1.1 k hk1' hkv).1 (step1.2.2.2 k hk1 hkv)) z,
      sub_self]
    exact piFn_zero_wt hT.isFinite ((B.L k).apply (cplx (B.r k))) z
  -- Step 5: (e) Constant Levi-block entries ∂∂̄r̃_1(L̃_i, L̃̄_j) ≡ ∂∂̄r_1(L_i, L̄_j)(0)
  have step5 :
      ∀ i j : Fin n, 1 ≤ i.val → i.val ≤ p → 1 ≤ j.val → j.val ≤ p → ∀ z : Cn n,
        CVField.ddbar (cplx r1Tilde) (CVField.ofHol (Dtilde.L i)) (CVField.ofBar (Dtilde.L j)) z =
          CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L i)) (CVField.ofBar (B.L j)) 0 := by
    intro i j hi1 hip hj1 hjp z
    have hiv : i.val < v := by have := B.hpv; omega
    have hjv : j.val < v := by have := B.hpv; omega
    rw [hD_L i, hD_L j, hr1T_eq,
      congrFun (ddbar_piVF10_eq_piFn hT.isFinite (step1.1 i hi1 hiv).1
        (step1.1 j hj1 hjv).1 (step1.1 j hj1 hjv).2 step1.2.2.1) z]
    have hwt0 : 1 - Λ.recip i - Λ.recip j = 0 := by
      rw [hT.hypW.recip_of_between hi1 hip, hT.hypW.recip_of_between hj1 hjp]
      norm_num
    rw [hwt0]
    exact piFn_zero_wt hT.isFinite
      (CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L i)) (CVField.ofBar (B.L j))) z
  -- Step 6: (f) Normal-variable decomposition, dr̃_1 ≠ 0, and HclassFn / Aclass membership of r̃_1
  have step6 :
      c ≠ 0 ∧
      (∃ P₁ ∈ Hclass Λ.recip 1,
        (∀ α β : Fin n → ℕ, Poly.zcoeff P₁ α β ≠ 0 → α ⟨0, B.hn⟩ = 0 ∧ β ⟨0, B.hn⟩ = 0) ∧
        (∀ z : Cn n, (Poly.toFn P₁ z).im = 0) ∧
        (∀ z : Cn n, r1Tilde z = 2 * (c * z ⟨0, B.hn⟩).re + (Poly.toFn P₁ z).re)) ∧
      (∀ z : Cn n, fderiv ℝ r1Tilde z ≠ 0) ∧
      cplx r1Tilde ∈ HclassFn Λ.recip 1 ∧
      cplx r1Tilde ∈ Aclass Λ.recip 1 := by
    let idxP : Fin p → Fin n :=
      fun m => ⟨m.val + 1, by have := B.hpv; have := B.hvn; omega⟩
    have hidx1 : ∀ m : Fin p, 1 ≤ (idxP m).val := fun m => Nat.le_add_left 1 m.val
    have hidxp : ∀ m : Fin p, (idxP m).val ≤ p := fun m => Nat.succ_le_of_lt m.isLt
    have hidxv : ∀ m : Fin p, (idxP m).val < v :=
      fun m => Nat.lt_of_le_of_lt (hidxp m) B.hpv
    let Lb : Fin p → VField n := fun m => B.L (idxP m)
    have hLb_sm : ∀ m : Fin p, SmoothNear (Lb m) 0 := fun m =>
      ⟨U, B.isOpen_ambient, B.hz₀, B.Lj_smooth (idxP m) (hidx1 m) (hidxv m)⟩
    have hLb_tang : ∀ m : Fin p, (Lb m).apply (cplx B.r1) =ᶠ[nhds 0] 0 := fun m =>
      Filter.eventuallyEq_of_mem (B.isOpen_ambient.mem_nhds B.hz₀) fun y hy =>
        B.bs1_tang (idxP m) (hidx1 m) (hidxp m) y hy
    have hGb : IsUnit (Matrix.of fun a b : Fin p =>
        CVField.ddbar (cplx B.r1) (CVField.ofHol (Lb a)) (CVField.ofBar (Lb b)) 0) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr B.bs1_inv
    obtain ⟨c₀, hc₀_ne, hc₀_dAt⟩ :=
      (leviBlock Λ hT.hypW B.r1 step1.2.2.1 B.r1_zero (B.r1_def.dr_ne 0 B.hz₀)
        Lb hLb_sm hLb_tang hGb).1
    have hc_eq : c = c₀ := by
      have h1 := hc₀_dAt (Cn.e i₀)
      have hlhs : dAt (cplx B.r1) 0 (Cn.e i₀) = c := by
        rw [dAt_def, Finset.sum_eq_single i₀]
        · simp [c, i₀]
        · intro k _ hk; simp [hk]
        · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
      have hrhs : c₀ * (Cn.e i₀ : Cn n) ⟨0, hT.hypW.hn⟩ = c₀ := by
        have he0 : (⟨0, hT.hypW.hn⟩ : Fin n) = i₀ := rfl
        rw [he0]
        simp
      rw [hlhs, hrhs] at h1
      exact h1
    have hc_ne : c ≠ 0 := hc_eq ▸ hc₀_ne
    have hμ0 : Λ.recip i₀ = 1 := hT.hypW.recip_zero B.hn
    let P : Poly (Fin n) := pi Λ.recip 1 (cplx B.r1)
    let Lpoly : Poly (Fin n) :=
      c • Poly.zmono (Pi.single i₀ 1) 0 + conj c • Poly.zmono 0 (Pi.single i₀ 1)
    let P₁ : Poly (Fin n) := P + (-1 : ℂ) • Lpoly
    have hzmono10 : Poly.zmono (Pi.single i₀ 1) 0 ∈ Hclass Λ.recip 1 := by
      have h := Poly.isHomog_zmono Λ.recip (Pi.single i₀ 1) 0
      rw [wt_single_zero, hμ0] at h
      exact h
    have hzmono01 : Poly.zmono 0 (Pi.single i₀ 1) ∈ Hclass Λ.recip 1 := by
      have h := Poly.isHomog_zmono Λ.recip 0 (Pi.single i₀ 1)
      rw [wt_zero_single, hμ0] at h
      exact h
    have hP1_H : P₁ ∈ Hclass Λ.recip 1 :=
      Hclass.add (pi_mem_Hclass Λ.recip 1 (cplx B.r1))
        (Hclass.smul (-1) (Hclass.add (Hclass.smul c hzmono10) (Hclass.smul (conj c) hzmono01)))
    have hcP_10 : Poly.zcoeff P (Pi.single i₀ 1) 0 = c := by
      have hwt1 : wt Λ.recip (Pi.single i₀ 1) 0 = 1 := by rw [wt_single_zero, hμ0]
      rw [zcoeff_pi hT.recip_pos]
      simp [hwt1, wirt_single_zero, midxFact_single, c, i₀]
    have hcP_01 : Poly.zcoeff P 0 (Pi.single i₀ 1) = conj c := by
      have hwt1 : wt Λ.recip 0 (Pi.single i₀ 1) = 1 := by rw [wt_zero_single, hμ0]
      rw [zcoeff_pi hT.recip_pos]
      have hconj : conj c = dzbar i₀ (cplx B.r1) 0 := by
        dsimp only [c, i₀]
        rw [conj_dz]
        have hcr : (fun y : Cn n => conj (cplx B.r1 y)) = cplx B.r1 := by
          funext y
          simp [cplx]
        rw [hcr]
      simp [hwt1, wirt_zero_single, midxFact_single, hconj]
    have hsingle_ne_zero : (Pi.single i₀ 1 : Fin n → ℕ) ≠ 0 := by
      intro h
      have := congrFun h i₀
      simp at this
    have hP1_indep : ∀ α β : Fin n → ℕ, Poly.zcoeff P₁ α β ≠ 0 → α i₀ = 0 ∧ β i₀ = 0 := by
      intro α β hne
      by_contra hnot
      have hpos : 0 < α ⟨0, B.hn⟩ + β ⟨0, B.hn⟩ := by
        change 0 < α i₀ + β i₀
        omega
      have hwt : wt Λ.recip α β = 1 := mem_Hclass_iff.mp hP1_H α β hne
      obtain ⟨hsum1, hrest⟩ := hT.wt_eq_one_of_pos_zero hwt hpos
      change α i₀ + β i₀ = 1 at hsum1
      rcases (by omega : (α i₀ = 1 ∧ β i₀ = 0) ∨ (α i₀ = 0 ∧ β i₀ = 1)) with
        ⟨hα0, hβ0⟩ | ⟨hα0, hβ0⟩
      · have hα : α = Pi.single i₀ 1 := funext fun j => by
          by_cases hj : j = i₀
          · subst hj; simp [hα0]
          · simp [(hrest j hj).1, hj]
        have hβ : β = 0 := funext fun j => by
          by_cases hj : j = i₀
          · subst hj; simp [hβ0]
          · simp [(hrest j hj).2]
        subst hα hβ
        apply hne
        dsimp only [P₁, Lpoly]
        rw [Poly.zcoeff_add, Poly.zcoeff_smul, Poly.zcoeff_add, Poly.zcoeff_smul,
          Poly.zcoeff_smul, Poly.zcoeff_zmono, Poly.zcoeff_zmono, hcP_10]
        simp [hsingle_ne_zero.symm]
      · have hα : α = 0 := funext fun j => by
          by_cases hj : j = i₀
          · subst hj; simp [hα0]
          · simp [(hrest j hj).1]
        have hβ : β = Pi.single i₀ 1 := funext fun j => by
          by_cases hj : j = i₀
          · subst hj; simp [hβ0]
          · simp [(hrest j hj).2, hj]
        subst hα hβ
        apply hne
        dsimp only [P₁, Lpoly]
        rw [Poly.zcoeff_add, Poly.zcoeff_smul, Poly.zcoeff_add, Poly.zcoeff_smul,
          Poly.zcoeff_smul, Poly.zcoeff_zmono, Poly.zcoeff_zmono, hcP_01]
        simp [hsingle_ne_zero]
    have hLpoly_toFn : ∀ z : Cn n, Poly.toFn Lpoly z = ((2 * (c * z i₀).re : ℝ) : ℂ) := by
      intro z
      dsimp only [Lpoly]
      rw [toFn_add_apply, toFn_smul_apply, toFn_smul_apply,
        toFn_zmono_single_zero, toFn_zmono_zero_single, ← map_mul]
      apply Complex.ext <;> simp <;> ring
    have hP1_toFn : ∀ z : Cn n, Poly.toFn P₁ z = ((r1Tilde z - 2 * (c * z i₀).re : ℝ) : ℂ) := by
      intro z
      have hP_z : Poly.toFn P z = (r1Tilde z : ℂ) := (congrFun hr1T_eq z).symm
      dsimp only [P₁]
      rw [toFn_add_apply, toFn_smul_apply, hP_z, hLpoly_toFn z]
      push_cast
      ring
    have hdz_i0 : ∀ z : Cn n, dz i₀ (cplx r1Tilde) z = c := by
      intro z
      have hdz := congrFun (((C84.pi.calculus hT.isFinite).2.1 1 step1.2.2.1.1 i₀).1) z
      rw [← hr1T_eq, hμ0, sub_self] at hdz
      exact hdz.trans (piFn_zero_wt hT.isFinite (dz i₀ (cplx B.r1)) z)
    have hdr1T : ∀ z : Cn n, fderiv ℝ r1Tilde z ≠ 0 := fun z =>
      (fderiv_ne_zero_iff_exists_dz_ne_zero r1Tilde z).mpr ⟨i₀, by rw [hdz_i0 z]; exact hc_ne⟩
    have hr1T_H : cplx r1Tilde ∈ HclassFn Λ.recip 1 := by
      rw [hr1T_eq]
      exact piFn_mem_HclassFn Λ.recip 1 (cplx B.r1)
    have hr1T_A : cplx r1Tilde ∈ Aclass Λ.recip 1 :=
      mem_Aclass_of_mem_HclassFn hr1T_H
    refine ⟨hc_ne, ⟨P₁, hP1_H, hP1_indep, fun z => ?_, fun z => ?_⟩, hdr1T, hr1T_H, hr1T_A⟩
    · rw [hP1_toFn z, Complex.ofReal_im]
    · have hre : (Poly.toFn P₁ z).re = r1Tilde z - 2 * (c * z i₀).re := by
        rw [hP1_toFn z, Complex.ofReal_re]
      linarith
  -- Step 7: (g) Levi rank of r̃_1 at 0 equals p
  have step7 : leviRank r1Tilde 0 = p := by
    have hr1T_zero : r1Tilde 0 = 0 := by
      have h0 : cplx r1Tilde 0 = 0 := Aclass.eval_zero_eq_zero zero_lt_one step6.2.2.2.2
      simpa [cplx] using congrArg Complex.re h0
    let idxP : Fin p → Fin n :=
      fun m => ⟨m.val + 1, by have := B.hpv; have := B.hvn; omega⟩
    have hidx1 : ∀ m : Fin p, 1 ≤ (idxP m).val := fun m => Nat.le_add_left 1 m.val
    have hidxp : ∀ m : Fin p, (idxP m).val ≤ p := fun m => Nat.succ_le_of_lt m.isLt
    have hidxv : ∀ m : Fin p, (idxP m).val < v :=
      fun m => Nat.lt_of_le_of_lt (hidxp m) B.hpv
    let Lt : Fin p → VField n := fun m => Dtilde.L (idxP m)
    have hLt_sm : ∀ m : Fin p, SmoothNear (Lt m) 0 := fun m =>
      smoothNear_of_mem_HclassVF10
        (truncSpecialField_mem_HclassVF10 Λ B.toBoundaryData (idxP m))
    have hLt_tang : ∀ m : Fin p, (Lt m).apply (cplx r1Tilde) =ᶠ[nhds 0] 0 := fun m =>
      Filter.Eventually.of_forall fun z => step2.1 (idxP m) (hidx1 m) (hidxv m) z
    have hGt_eq : (Matrix.of fun a b : Fin p =>
        CVField.ddbar (cplx r1Tilde) (CVField.ofHol (Lt a)) (CVField.ofBar (Lt b)) 0) =
        Matrix.of fun a b : Fin p =>
          CVField.ddbar (cplx B.r1)
            (CVField.ofHol (B.L (idxP a)))
            (CVField.ofBar (B.L (idxP b))) 0 := by
      ext a b
      exact step5 (idxP a) (idxP b) (hidx1 a) (hidxp a) (hidx1 b) (hidxp b) 0
    have hGt : IsUnit (Matrix.of fun a b : Fin p =>
        CVField.ddbar (cplx r1Tilde) (CVField.ofHol (Lt a)) (CVField.ofBar (Lt b)) 0) := by
      rw [hGt_eq]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr B.bs1_inv
    exact (leviBlock Λ hT.hypW r1Tilde step6.2.2.2.2 hr1T_zero (step6.2.2.1 0)
      Lt hLt_sm hLt_tang hGt).2.2.2.2.2.2.2.2
  -- Step 8: (h) Weight-(1 - 1/λ_k) list truncation identity
  have step8 :
      ∀ (k : Fin n) (w : Word n),
        2 ≤ w.length →
        (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v) →
        w.weightVal Λ.recip = 1 - Λ.recip k →
        piFn Λ.recip (Λ.recip k) (evalListD (cplx B.r1) (Word.realize B.L w)) =
          evalListD (cplx r1Tilde) (Word.realize Dtilde.L w) := by
    intro k w hlen hw hwt
    have hl42 : evalListD (cplx r1Tilde) (Word.realize Dtilde.L w) =
        piFn Λ.recip (1 - w.weightVal Λ.recip) (evalListD (cplx B.r1) (Word.realize B.L w)) :=
      ((lem42 hT).2 w hlen hw).1
    have h1 : 1 - w.weightVal Λ.recip = Λ.recip k := by linarith
    rw [h1] at hl42
    exact hl42.symm
  exact ⟨step2.1, step3.1, step2.2.1, step4, step5, step6, step7, step8,
    fun hv g hg => ⟨(step2.2.2 hv g hg).1, step3.2 hv g hg, (step2.2.2 hv g hg).2⟩⟩

end Catlin.C84
