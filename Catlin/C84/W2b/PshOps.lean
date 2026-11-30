import Mathlib
import Catlin.Core.Poly
import Catlin.C84.W1a.LeviForm
import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Cited.ChainHolomorphic
import Catlin.Cited.Hermitian
import Catlin.Cited.MatrixInverse

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem rpow_eq_pow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

private theorem differentiableAt_dzbar_of_contDiffAt_two {n : ℕ} {f : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) (k : Fin n) :
    DifferentiableAt ℝ (dzbar k f) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (by norm_num)
  have h2 : ∀ v : Cn n, DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z := fun v =>
    (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  unfold dzbar dzbarDir
  exact ((h2 _).add ((h2 _).const_mul Complex.I)).const_mul (1 / 2 : ℂ)

private theorem leviAt_const_mul {n : ℕ} (a : ℂ) {g : Cn n → ℂ} {z : Cn n}
    (hg : ContDiffAt ℝ 2 g z) (ξ η : Cn n) :
    leviAt (fun y => a * g y) z ξ η = a * leviAt g z ξ η := by
  have hdz_dzbar : ∀ j k : Fin n,
      dz j (dzbar k (fun y => a * g y)) z = a * dz j (dzbar k g) z := by
    intro j k
    have hev : dzbar k (fun y => a * g y) =ᶠ[nhds z] fun y => a * dzbar k g y := by
      filter_upwards [hg.eventually (by simp)] with y hgy
      exact dzbarDir_const_mul a (hgy.differentiableAt (by norm_num)) (Cn.e k)
    rw [dz_congr_of_eventuallyEq hev]
    exact dzDir_const_mul a (differentiableAt_dzbar_of_contDiffAt_two hg k) (Cn.e j)
  simp only [leviAt_def, hdz_dzbar, Finset.mul_sum, mul_assoc]

private theorem norm_cn_e {n : ℕ} (j : Fin n) : ‖(Cn.e j : Cn n)‖ = 1 := by
  have hsq : ‖(Cn.e j : Cn n)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
    · simp [Cn.e]
    · intro k _ hk; simp [Cn.e, hk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  nlinarith [norm_nonneg (Cn.e j : Cn n)]

private theorem norm_I_smul_cn_e {n : ℕ} (j : Fin n) :
    ‖Complex.I • (Cn.e j : Cn n)‖ = 1 := by
  rw [norm_smul, Complex.norm_I, one_mul, norm_cn_e]

private theorem norm_dz_dzbar_le_iteratedFDeriv_two {n : ℕ} {h : Cn n → ℂ} {z : Cn n}
    (hh : ContDiffAt ℝ 2 h z) (j k : Fin n) :
    ‖dz j (dzbar k h) z‖ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ h) z :=
    (hh.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have happ : ∀ a b : Cn n,
      DifferentiableAt ℝ (fun y => fderiv ℝ h y a) z ∧
        fderiv ℝ (fun y => fderiv ℝ h y a) z b = iteratedFDeriv ℝ 2 h z ![b, a] := by
    intro a b
    have hd : HasFDerivAt (fun y => fderiv ℝ h y a)
        ((ContinuousLinearMap.apply ℝ ℂ a).comp (fderiv ℝ (fderiv ℝ h) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp z hf1.hasFDerivAt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [iteratedFDeriv_two_apply]
    exact congrArg (fun L : Cn n →L[ℝ] ℂ => L b) hd.fderiv
  have hbar_fd : ∀ b : Cn n,
      fderiv ℝ (dzbar k h) z b =
        (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 h z ![b, Cn.e k] +
          Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k]) := by
    intro b
    have h1 := (happ (Cn.e k) b).1.hasFDerivAt
    have h2 := ((happ (Complex.I • Cn.e k) b).1.hasFDerivAt).const_mul Complex.I
    have h3 := (h1.add h2).const_mul (1 / 2 : ℂ)
    have hval : fderiv ℝ (dzbar k h) z b =
        (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ h y (Cn.e k)) z b +
          Complex.I * fderiv ℝ (fun y => fderiv ℝ h y (Complex.I • Cn.e k)) z b) :=
      congrArg (fun L : Cn n →L[ℝ] ℂ => L b) h3.fderiv
    rw [hval, (happ (Cn.e k) b).2, (happ (Complex.I • Cn.e k) b).2]
  have hbound2 : ∀ b a : Cn n, ‖b‖ = 1 → ‖a‖ = 1 →
      ‖iteratedFDeriv ℝ 2 h z ![b, a]‖ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by
    intro b a hb ha
    have hle := (iteratedFDeriv ℝ 2 h z).le_opNorm ![b, a]
    rwa [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      hb, ha, mul_one, mul_one] at hle
  have hbar_b : ∀ b : Cn n, ‖b‖ = 1 →
      ‖fderiv ℝ (dzbar k h) z b‖ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by
    intro b hb
    rw [hbar_fd b]
    have t1 := hbound2 b (Cn.e k) hb (norm_cn_e k)
    have t2 : ‖Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k]‖ ≤
        ‖iteratedFDeriv ℝ 2 h z‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact hbound2 b (Complex.I • Cn.e k) hb (norm_I_smul_cn_e k)
    calc ‖(1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 h z ![b, Cn.e k] +
            Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k])‖
        = (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ 2 h z ![b, Cn.e k] +
            Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k]‖ := by
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      _ ≤ (1 / 2 : ℝ) * (‖iteratedFDeriv ℝ 2 h z ![b, Cn.e k]‖ +
            ‖Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k]‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by linarith
  unfold dz dzDir
  have s1 := hbar_b (Cn.e j) (norm_cn_e j)
  have s2 : ‖Complex.I * fderiv ℝ (dzbar k h) z (Complex.I • Cn.e j)‖ ≤
      ‖iteratedFDeriv ℝ 2 h z‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hbar_b (Complex.I • Cn.e j) (norm_I_smul_cn_e j)
  calc ‖(1 / 2 : ℂ) * (fderiv ℝ (dzbar k h) z (Cn.e j) -
          Complex.I * fderiv ℝ (dzbar k h) z (Complex.I • Cn.e j))‖
      = (1 / 2 : ℝ) * ‖fderiv ℝ (dzbar k h) z (Cn.e j) -
          Complex.I * fderiv ℝ (dzbar k h) z (Complex.I • Cn.e j)‖ := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (dzbar k h) z (Cn.e j)‖ +
          ‖Complex.I * fderiv ℝ (dzbar k h) z (Complex.I • Cn.e j)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by linarith

private theorem dz_dzbar_sub_at {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (j k : Fin n) :
    dz j (dzbar k (fun y => f y - g y)) z = dz j (dzbar k f) z - dz j (dzbar k g) z := by
  have hev : dzbar k (fun y => f y - g y) =ᶠ[nhds z] fun y => dzbar k f y - dzbar k g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact dzbarDir_sub (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
      (Cn.e k)
  rw [dz_congr_of_eventuallyEq hev]
  exact dzDir_sub (differentiableAt_dzbar_of_contDiffAt_two hf k)
    (differentiableAt_dzbar_of_contDiffAt_two hg k) (Cn.e j)

private theorem norm_dz_dzbar_cplx_sub_le {n : ℕ} {f g : Cn n → ℝ} {x : Cn n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j k : Fin n) :
    ‖dz j (dzbar k (cplx f)) x - dz j (dzbar k (cplx g)) x‖ ≤
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖ := by
  have hfc : ContDiffAt ℝ 2 (cplx f) x := Complex.ofRealCLM.contDiff.contDiffAt.comp x hf
  have hgc : ContDiffAt ℝ 2 (cplx g) x := Complex.ofRealCLM.contDiff.contDiffAt.comp x hg
  have hsub_fg : ContDiffAt ℝ 2 (f - g) x := hf.sub hg
  have hsub_cplx : (fun y => cplx f y - cplx g y) = Complex.ofRealLI ∘ (f - g) := by
    funext y; simp [cplx]
  have hsub_c2 : ContDiffAt ℝ 2 (Complex.ofRealLI ∘ (f - g)) x := by
    rw [← hsub_cplx]
    exact hfc.sub hgc
  rw [← dz_dzbar_sub_at hfc hgc j k, hsub_cplx]
  calc ‖dz j (dzbar k (Complex.ofRealLI ∘ (f - g))) x‖
      ≤ ‖iteratedFDeriv ℝ 2 (Complex.ofRealLI ∘ (f - g)) x‖ :=
        norm_dz_dzbar_le_iteratedFDeriv_two hsub_c2 j k
    _ = ‖iteratedFDeriv ℝ 2 (f - g) x‖ :=
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left hsub_fg (by simp)
    _ = ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖ := by
        rw [iteratedFDeriv_sub_apply hf hg]

private theorem iteratedFDeriv_finset_sum_real {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Cn n → ℝ) (hf : ∀ p ∈ S, ContDiff ℝ ∞ (f p)) (k : ℕ) (x : Cn n) :
    iteratedFDeriv ℝ k (fun y => ∑ p ∈ S, f p y) x =
      ∑ p ∈ S, iteratedFDeriv ℝ k (f p) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    change iteratedFDeriv ℝ k (fun _ => (0 : ℝ)) x = 0
    simp
  | insert a s ha ih =>
    have hfun : (fun y => ∑ p ∈ insert a s, f p y) =
        f a + (fun y => ∑ p ∈ s, f p y) := by
      funext y; simp [Finset.sum_insert ha]
    have hfa : ContDiff ℝ k (f a) := (hf a (Finset.mem_insert_self a s)).of_le (by simp)
    have hfs : ContDiff ℝ k (fun y => ∑ p ∈ s, f p y) :=
      ContDiff.sum fun p hp => (hf p (Finset.mem_insert_of_mem hp)).of_le (by simp)
    rw [hfun, iteratedFDeriv_add_apply hfa.contDiffAt hfs.contDiffAt,
      Finset.sum_insert ha, ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]

private theorem tendsto_rpow_zero_of_pos {e : ℝ} (he : 0 < e) :
    Filter.Tendsto (fun t : ℝ => Real.rpow t e) (nhds 0) (nhds 0) := by
  simp only [rpow_eq_pow]
  have h := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto
  rwa [Real.zero_rpow he.ne'] at h

private theorem tendsto_finsetSum_zero {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ S, Filter.Tendsto (F i) (nhds 0) (nhds 0)) :
    Filter.Tendsto (fun t => ∑ i ∈ S, F i t) (nhds 0) (nhds 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem exists_Ioc_le_of_tendsto_zero {U : ℝ → ℝ}
    (hU : Filter.Tendsto U (nhds 0) (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, U t ≤ ε := by
  have hev : {t : ℝ | U t < ε} ∈ nhds (0 : ℝ) := hU (Iio_mem_nhds hε)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨min 1 (r / 2), lt_min zero_lt_one (half_pos hr_pos), min_le_left _ _, fun t ht => ?_⟩
  have ht_lt : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hr_pos)
  exact le_of_lt (hr_sub ht_lt)

private theorem conj_dz_dzbar_cplx {n : ℕ} {u : Cn n → ℝ} {x : Cn n}
    (huc2 : ContDiffAt ℝ 2 (cplx u) x) (j k : Fin n) :
    conj (dz j (dzbar k (cplx u)) x) = dz k (dzbar j (cplx u)) x := by
  rw [conj_dz]
  have hfun : (fun y => conj (dzbar k (cplx u) y)) = dz k (cplx u) := by
    funext y
    rw [conj_dzbar]
    have hc : (fun z => conj (cplx u z)) = cplx u := by
      funext z; simp [cplx]
    rw [hc]
  rw [hfun, ← dz_dzbar_comm huc2 k j]

private theorem LeviForm_symm {n : ℕ} {u : Cn n → ℝ} {x : Cn n}
    (huc2 : ContDiffAt ℝ 2 (cplx u) x) (ξ η : Cn n) :
    LeviForm u x η ξ = conj (LeviForm u x ξ η) := by
  simp only [LeviForm_def, map_sum, map_mul, Complex.conj_conj, conj_dz_dzbar_cplx huc2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private theorem LeviForm_e_e {n : ℕ} (u : Cn n → ℝ) (x : Cn n) (j k : Fin n) :
    LeviForm u x (Cn.e j) (Cn.e k) = dz j (dzbar k (cplx u)) x := by
  rw [LeviForm_def, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp [Cn.e]
    · intro q _ hq
      simp [Cn.e, hq]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [Cn.e, hp]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- [c84:aux:W2-psh-ops] Operations preserving `C²` plurisubharmonicity on `ℂᵐ` (`m ≥ 1`):
`(a)` composition with a global biholomorphism and positive real scaling; `(b)` `C²` limits on
compact sets as `t → 0⁺`; `(c)` `C²`-on-compacts convergence `∑_{e ∈ E} t^e P_e → P_0` as `t → 0⁺`
for finite `E ⊂ [0, ∞)` and real polynomials `P_e`; `(d)` off-diagonal complex Hessian vanishing
`u_{a b̄}(x) = u_{b ā}(x) = 0` whenever `u_{a ā}(x) = 0`. -/
theorem pshOps {m : ℕ} (hm : 1 ≤ m) :
    (∀ {u : Cn m → ℝ}, IsPshOn Set.univ u →
      (∀ {F : Cn m → Cn m}, IsBiholomorphOn F Set.univ Set.univ → IsPshOn Set.univ (u ∘ F)) ∧
      (∀ {c : ℝ}, 0 < c → IsPshOn Set.univ (fun x => c * u x))) ∧
    (∀ {u_t : ℝ → Cn m → ℝ} {u : Cn m → ℝ},
      ContDiffOn ℝ 2 u Set.univ →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, IsPshOn Set.univ (u_t t)) →
      (∀ K : Set (Cn m), IsCompact K → ∀ k ≤ 2, ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ k (u_t t) x - iteratedFDeriv ℝ k u x‖ ≤ ε) →
      IsPshOn Set.univ u) ∧
    (∀ (E : Finset ℝ) (P : ℝ → Cn m → ℝ) (P₀ : Cn m → ℝ),
      (∀ e ∈ E, 0 ≤ e) →
      (∀ e ∈ E, ∃ q : Poly (Fin m), cplx (P e) = Poly.toFn q) →
      (((0 : ℝ) ∈ E → P₀ = P 0) ∧ ((0 : ℝ) ∉ E → P₀ = 0)) →
      ∀ K : Set (Cn m), IsCompact K → ∀ k ≤ 2, ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ k (fun y => ∑ e ∈ E, Real.rpow t e * P e y) x -
            iteratedFDeriv ℝ k P₀ x‖ ≤ ε) ∧
    (∀ {u : Cn m → ℝ}, IsPshOn Set.univ u →
      ∀ (x : Cn m) (a b : Fin m),
        dz a (dzbar a (cplx u)) x = 0 →
        dz a (dzbar b (cplx u)) x = 0 ∧ dz b (dzbar a (cplx u)) x = 0) := by
  let _ := hm
  -- Step 1: (a) Composition with a global biholomorphism and positive real scaling.
  have step1 :
      ∀ {u : Cn m → ℝ}, IsPshOn Set.univ u →
        (∀ {F : Cn m → Cn m}, IsBiholomorphOn F Set.univ Set.univ → IsPshOn Set.univ (u ∘ F)) ∧
        (∀ {c : ℝ}, 0 < c → IsPshOn Set.univ (fun x => c * u x)) := by
    intro u hu
    refine ⟨?_, ?_⟩
    · intro F hBi
      obtain ⟨hV, hU, hFd, hMaps, Ψ, hΨd, hMapsΨ, hLeft, hRight⟩ := hBi
      have hBi' : IsBiholomorphOn F Set.univ Set.univ :=
        ⟨hV, hU, hFd, hMaps, Ψ, hΨd, hMapsΨ, hLeft, hRight⟩
      have hF_c2 : ContDiffOn ℝ 2 F Set.univ :=
        (hFd.contDiffOn_real hV le_rfl).of_le (by simp)
      refine ⟨hu.1.comp hF_c2 hMaps, fun x hx ξ => ?_⟩
      let X : VField m := fun _ => ξ
      let Y : VField m := VField.pullback Ψ X
      have hYX : VField.pullback F Y x = ξ :=
        VField.pullback_inv_cancel hV hU hFd hΨd hMaps hMapsΨ hLeft hRight X hx
      have huc2 : ContDiffAt ℝ 2 (cplx u) (F x) :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn hu.1).contDiffAt (hU.mem_nhds (hMaps hx))
      have hddbar : LeviForm (u ∘ F) x ξ ξ = LeviForm u (F x) (Y (F x)) (Y (F x)) := by
        calc LeviForm (u ∘ F) x ξ ξ
            = leviAt (cplx u ∘ F) x (VField.pullback F Y x) (VField.pullback F Y x) := by
                rw [hYX]; rfl
          _ = CVField.ddbar (cplx u ∘ F)
                (CVField.pullback F (CVField.ofHol Y))
                (CVField.pullback F (CVField.ofBar Y)) x := by
                rw [CVField.pullback_ofHol, CVField.pullback_ofBar, CVField.ddbar_ofHol_ofBar]
          _ = CVField.ddbar (cplx u) (CVField.ofHol Y) (CVField.ofBar Y) (F x) :=
                CVField.pullback_ddbar hBi' (CVField.ofHol Y) (CVField.ofBar Y) hx huc2
          _ = LeviForm u (F x) (Y (F x)) (Y (F x)) :=
                CVField.ddbar_ofHol_ofBar (cplx u) Y Y (F x)
      rw [hddbar]
      exact hu.2 (F x) (hMaps hx) (Y (F x))
    · intro c hc
      refine ⟨contDiffOn_const.mul hu.1, fun x hx ξ => ?_⟩
      have huc2 : ContDiffAt ℝ 2 (cplx u) x :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn hu.1).contDiffAt (isOpen_univ.mem_nhds hx)
      have hcplx : cplx (fun y => c * u y) = fun y => (c : ℂ) * cplx u y := by
        funext y; simp [cplx]
      have hlevi : LeviForm (fun y => c * u y) x ξ ξ = (c : ℂ) * LeviForm u x ξ ξ := by
        unfold LeviForm
        rw [hcplx]
        exact leviAt_const_mul (c : ℂ) huc2 ξ ξ
      rw [hlevi, Complex.re_ofReal_mul]
      exact mul_nonneg hc.le (hu.2 x hx ξ)
  -- Step 2: (b) `C²` limits on compact sets as `t → 0⁺` preserve plurisubharmonicity.
  have step2 :
      ∀ {u_t : ℝ → Cn m → ℝ} {u : Cn m → ℝ},
        ContDiffOn ℝ 2 u Set.univ →
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, IsPshOn Set.univ (u_t t)) →
        (∀ K : Set (Cn m), IsCompact K → ∀ k ≤ 2, ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ x ∈ K,
            ‖iteratedFDeriv ℝ k (u_t t) x - iteratedFDeriv ℝ k u x‖ ≤ ε) →
        IsPshOn Set.univ u := by
    intro u_t u hu hut hconv
    refine ⟨hu, fun x hx ξ => ?_⟩
    by_contra hlt
    have hlt' : (LeviForm u x ξ ξ).re < 0 := not_le.mp hlt
    let η : ℝ := -(LeviForm u x ξ ξ).re / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    let S : ℝ := ∑ j : Fin m, ∑ k : Fin m, ‖ξ j‖ * ‖ξ k‖
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hS1_pos : 0 < S + 1 := by linarith
    let ε : ℝ := η / (S + 1)
    have hε_pos : 0 < ε := div_pos hη_pos hS1_pos
    obtain ⟨δ, hδ_pos, hδ_bd⟩ := hconv {x} isCompact_singleton 2 le_rfl ε hε_pos
    let t : ℝ := min 1 δ
    have ht_pos : 0 < t := lt_min zero_lt_one hδ_pos
    have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht_pos, min_le_left 1 δ⟩
    have htδ : t ∈ Set.Ioc (0 : ℝ) δ := ⟨ht_pos, min_le_right 1 δ⟩
    have hut_c2 : ContDiffAt ℝ 2 (u_t t) x :=
      (hut t ht1).1.contDiffAt (isOpen_univ.mem_nhds hx)
    have hu_c2 : ContDiffAt ℝ 2 u x :=
      hu.contDiffAt (isOpen_univ.mem_nhds hx)
    have hut_nn : 0 ≤ (LeviForm (u_t t) x ξ ξ).re := (hut t ht1).2 x hx ξ
    have hiter_le : ‖iteratedFDeriv ℝ 2 (u_t t) x - iteratedFDeriv ℝ 2 u x‖ ≤ ε :=
      hδ_bd t htδ x (Set.mem_singleton x)
    have hlevi_sub :
        LeviForm (u_t t) x ξ ξ - LeviForm u x ξ ξ =
          ∑ j : Fin m, ∑ k : Fin m,
            (dz j (dzbar k (cplx (u_t t))) x - dz j (dzbar k (cplx u)) x) * ξ j * conj (ξ k) := by
      simp only [LeviForm_def, ← Finset.sum_sub_distrib, sub_mul]
    have hlevi_norm : ‖LeviForm (u_t t) x ξ ξ - LeviForm u x ξ ξ‖ ≤ ε * S := by
      rw [hlevi_sub]
      calc ‖∑ j : Fin m, ∑ k : Fin m,
              (dz j (dzbar k (cplx (u_t t))) x - dz j (dzbar k (cplx u)) x) * ξ j * conj (ξ k)‖
          ≤ ∑ j : Fin m, ‖∑ k : Fin m,
              (dz j (dzbar k (cplx (u_t t))) x - dz j (dzbar k (cplx u)) x) * ξ j * conj (ξ k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin m, ∑ k : Fin m,
              ‖(dz j (dzbar k (cplx (u_t t))) x - dz j (dzbar k (cplx u)) x) * ξ j * conj (ξ k)‖ :=
            Finset.sum_le_sum fun j _ => norm_sum_le _ _
        _ ≤ ∑ j : Fin m, ∑ k : Fin m, ε * (‖ξ j‖ * ‖ξ k‖) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact (norm_dz_dzbar_cplx_sub_le hut_c2 hu_c2 j k).trans hiter_le
        _ = ε * S := by
            simp only [S, Finset.mul_sum]
    have hεS_le : ε * S ≤ η := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ hS1_pos]
      nlinarith
    have hre_diff :
        (LeviForm (u_t t) x ξ ξ).re - (LeviForm u x ξ ξ).re ≤ η := by
      calc (LeviForm (u_t t) x ξ ξ).re - (LeviForm u x ξ ξ).re
          = (LeviForm (u_t t) x ξ ξ - LeviForm u x ξ ξ).re := (Complex.sub_re _ _).symm
        _ ≤ |(LeviForm (u_t t) x ξ ξ - LeviForm u x ξ ξ).re| := le_abs_self _
        _ ≤ ‖LeviForm (u_t t) x ξ ξ - LeviForm u x ξ ξ‖ := Complex.abs_re_le_norm _
        _ ≤ ε * S := hlevi_norm
        _ ≤ η := hεS_le
    dsimp [η] at hre_diff
    linarith
  -- Step 3: (c) `C²`-on-compacts convergence of finite real-exponent polynomial sums as `t → 0⁺`.
  have step3 :
      ∀ (E : Finset ℝ) (P : ℝ → Cn m → ℝ) (P₀ : Cn m → ℝ),
        (∀ e ∈ E, 0 ≤ e) →
        (∀ e ∈ E, ∃ q : Poly (Fin m), cplx (P e) = Poly.toFn q) →
        (((0 : ℝ) ∈ E → P₀ = P 0) ∧ ((0 : ℝ) ∉ E → P₀ = 0)) →
        ∀ K : Set (Cn m), IsCompact K → ∀ k ≤ 2, ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ x ∈ K,
            ‖iteratedFDeriv ℝ k (fun y => ∑ e ∈ E, Real.rpow t e * P e y) x -
              iteratedFDeriv ℝ k P₀ x‖ ≤ ε := by
    intro E P P₀ hE_nn hP_poly hP0 K hK k _hk ε hε
    classical
    have hP_cd : ∀ e ∈ E, ContDiff ℝ ∞ (P e) := by
      intro e he
      obtain ⟨q, hq⟩ := hP_poly e he
      have hre : P e = fun y => Complex.reCLM (Poly.toFn q y) := by
        funext y
        have hy := congrArg Complex.re (congrFun hq y)
        simpa [cplx] using hy
      rw [hre]
      exact Complex.reCLM.contDiff.comp (Catlin.Cited.contDiff_polyToFn q)
    have hP0_cd : ContDiff ℝ ∞ P₀ := by
      by_cases h0 : (0 : ℝ) ∈ E
      · rw [hP0.1 h0]
        exact hP_cd 0 h0
      · rw [hP0.2 h0]
        show ContDiff ℝ ∞ (fun _ => (0 : ℝ))
        exact contDiff_const
    let Epos : Finset ℝ := E.erase 0
    have hE_pos : ∀ e ∈ Epos, 0 < e := by
      intro e he
      exact lt_of_le_of_ne (hE_nn e (Finset.mem_of_mem_erase he))
        (Ne.symm (Finset.ne_of_mem_erase he))
    have hsub_eq : ∀ t : ℝ,
        (fun y => ∑ e ∈ E, Real.rpow t e * P e y) - P₀ =
          fun y => ∑ e ∈ Epos, Real.rpow t e • P e y := by
      intro t
      funext y
      simp only [Pi.sub_apply, smul_eq_mul, Epos]
      by_cases h0 : (0 : ℝ) ∈ E
      · rw [hP0.1 h0, ← Finset.add_sum_erase E (fun e => Real.rpow t e * P e y) h0,
          rpow_eq_pow, Real.rpow_zero, one_mul, add_sub_cancel_left]
      · rw [hP0.2 h0, Pi.zero_apply, sub_zero, Finset.erase_eq_of_notMem h0]
    have hbd : ∀ e : ℝ, e ∈ Epos →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ k (P e) x‖ ≤ B := by
      intro e he
      have hcont : Continuous (fun x : Cn m => ‖iteratedFDeriv ℝ k (P e) x‖) :=
        ((hP_cd e (Finset.mem_of_mem_erase he)).continuous_iteratedFDeriv (by simp)).norm
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
      have hx' := hB x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hx'
      exact hx'.trans (le_max_left _ _)
    let B : ℝ → ℝ := fun e => if he : e ∈ Epos then Classical.choose (hbd e he) else 0
    have hB_spec : ∀ e (he : e ∈ Epos), 0 ≤ B e ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ k (P e) x‖ ≤ B e := by
      intro e he
      simp only [B, he, ↓reduceDIte]
      exact Classical.choose_spec (hbd e he)
    let U : ℝ → ℝ := fun t => ∑ e ∈ Epos, Real.rpow t e * B e
    have hU_tendsto : Filter.Tendsto U (nhds 0) (nhds 0) :=
      tendsto_finsetSum_zero Epos fun e he => by
        simpa using (tendsto_rpow_zero_of_pos (hE_pos e he)).mul_const (B e)
    obtain ⟨δ, hδ_pos, _, hδ_bd⟩ := exists_Ioc_le_of_tendsto_zero hU_tendsto hε
    refine ⟨δ, hδ_pos, fun t ht x hx => ?_⟩
    have hsum_cd : ContDiff ℝ k (fun y => ∑ e ∈ E, Real.rpow t e * P e y) :=
      ContDiff.sum fun e he => contDiff_const.mul ((hP_cd e he).of_le (by simp))
    have hP0_cd_k : ContDiff ℝ k P₀ := hP0_cd.of_le (by simp)
    rw [← iteratedFDeriv_sub_apply hsum_cd.contDiffAt hP0_cd_k.contDiffAt, hsub_eq t,
      iteratedFDeriv_finset_sum_real Epos (fun e y => Real.rpow t e • P e y)
        (fun e he => (hP_cd e (Finset.mem_of_mem_erase he)).const_smul (Real.rpow t e)) k x]
    calc ‖∑ e ∈ Epos, iteratedFDeriv ℝ k (fun y => Real.rpow t e • P e y) x‖
        ≤ ∑ e ∈ Epos, ‖iteratedFDeriv ℝ k (fun y => Real.rpow t e • P e y) x‖ := norm_sum_le _ _
      _ ≤ ∑ e ∈ Epos, Real.rpow t e * B e := by
          refine Finset.sum_le_sum fun e he => ?_
          have hPe_k : ContDiffAt ℝ k (P e) x :=
            ((hP_cd e (Finset.mem_of_mem_erase he)).of_le (by simp)).contDiffAt
          rw [iteratedFDeriv_const_smul_apply' hPe_k, norm_smul, rpow_eq_pow,
            Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), ← rpow_eq_pow]
          exact mul_le_mul_of_nonneg_left ((hB_spec e he).2 x hx) (Real.rpow_nonneg ht.1.le _)
      _ ≤ ε := hδ_bd t ht
  -- Step 4: (d) Off-diagonal complex Hessian vanishing when `u_{a ā}(x) = 0`.
  have step4 :
      ∀ {u : Cn m → ℝ}, IsPshOn Set.univ u →
        ∀ (x : Cn m) (a b : Fin m),
          dz a (dzbar a (cplx u)) x = 0 →
          dz a (dzbar b (cplx u)) x = 0 ∧ dz b (dzbar a (cplx u)) x = 0 := by
    intro u hu x a b haa
    have huc2 : ContDiffAt ℝ 2 (cplx u) x :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hu.1).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ x))
    let h : Cn m →ₗ[ℂ] Cn m →ₗ⋆[ℂ] ℂ :=
      Standard.Algebra.mkHermitianForm (LeviForm u x) (LeviForm_add_left u x)
        (LeviForm_smul_left u x) (LeviForm_symm huc2)
    have hsymm : ∀ ξ η : Cn m, h η ξ = conj (h ξ η) :=
      Standard.Algebra.mkHermitianForm_symm _ _ _ _
    have hpos : ∀ ξ : Cn m, 0 ≤ (h ξ ξ).re := fun ξ => hu.2 x (Set.mem_univ x) ξ
    have haa' : h (Cn.e a) (Cn.e a) = 0 := by
      change LeviForm u x (Cn.e a) (Cn.e a) = 0
      rwa [LeviForm_e_e]
    have hker : Cn.e a ∈ LinearMap.ker h :=
      Catlin.Cited.hermitian.2.1 h hsymm hpos haa'
    have hab : h (Cn.e a) (Cn.e b) = 0 :=
      (Standard.Algebra.mem_ker_hermitianForm_iff h (Cn.e a)).mp hker (Cn.e b)
    have hba : h (Cn.e b) (Cn.e a) = 0 := by
      rw [hsymm (Cn.e a) (Cn.e b), hab, map_zero]
    have hab' : dz a (dzbar b (cplx u)) x = 0 := by
      rw [← LeviForm_e_e]; exact hab
    have hba' : dz b (dzbar a (cplx u)) x = 0 := by
      rw [← LeviForm_e_e]; exact hba
    exact ⟨hab', hba'⟩
  exact ⟨step1, step2, step3, step4⟩

end Catlin.C84.W2
