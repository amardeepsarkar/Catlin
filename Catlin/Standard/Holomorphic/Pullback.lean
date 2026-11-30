import Mathlib
import Catlin.Core.VectorField
import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.Standard.Holomorphic.Pullback

Shared foundations for `found:pullback` (`Catlin.Cited.pullback`) and its downstream users in
`Catlin.C87.W7ba` and `Catlin.C87.W7bb` (`c87:aux:W7b-psc-record`, `c87:aux:W7b-naturality`,
`c87:aux:W7b-73-transport`):

* Pointwise germ congruence and scalar linearity of `dAt`, `leviAt`, `CVField.apply`, and
  `CVField.ddbar` (including real-scalar scaling of complex vector fields
  `⟨(a : ℂ) • X.hol, (a : ℂ) • X.bar⟩`).
* `ContDiffOn ℝ 2` / `DifferentiableOn ℂ` forms of the holomorphic chain rule and biholomorphic
  pull-back identities for `dAt`, `leviAt`, `dz`, `dzbar`, `CVField.apply`, and `CVField.ddbar`.
* Diagonal linear maps `diagMap c z = (c_k z_k)_k` (invertible `ℂ`-linear equivalences, global and
  preimage biholomorphisms, explicit pull-back formulas `Δ⁻¹_* L` and `Δ⁻¹_* X`, and higher-order
  Wirtinger scaling `wirt α β (f ∘ Δ)`).
* Import-free list-recursion naturality and homogeneous scaling lemmas for any list-`∂∂̄` evaluator
  matching `C84.evalListDdbar`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin

namespace Catlin.Standard.Holomorphic

/-! ### 1. Germ congruence and scalar linearity for `dAt`, `leviAt`, and `CVField` operators -/

section CongruenceAndScaling

theorem dAt_congr_of_eventuallyEq {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (h : f =ᶠ[nhds z] g) (ξ : Cn n) :
    dAt f z ξ = dAt g z ξ := by
  simp only [dAt_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dz_congr_of_eventuallyEq h k]

theorem leviAt_congr_of_eventuallyEq {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (h : f =ᶠ[nhds z] g) (ξ η : Cn n) :
    leviAt f z ξ η = leviAt g z ξ η := by
  have hbar : ∀ k : Fin n, dzbar k f =ᶠ[nhds z] dzbar k g := by
    intro k
    filter_upwards [h.eventually_nhds] with y hy
    exact dzbar_congr_of_eventuallyEq hy k
  simp only [leviAt_def]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [dz_congr_of_eventuallyEq (hbar k) j]

theorem CVField.ddbar_congr_of_eventuallyEq {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (h : f =ᶠ[nhds z] g) (X Y : CVField n) :
    CVField.ddbar f X Y z = CVField.ddbar g X Y z := by
  simp only [CVField.ddbar, leviAt_congr_of_eventuallyEq h]

theorem dAt_const_mul {n : ℕ} (c : ℂ) (f : Cn n → ℂ) (z ξ : Cn n) :
    dAt (fun y => c * f y) z ξ = c * dAt f z ξ := by
  simp only [dAt_def, dz_const_mul, mul_assoc, Finset.mul_sum]

theorem dAt_cplx_const_mul {n : ℕ} (a : ℝ) (r : Cn n → ℝ) (z ξ : Cn n) :
    dAt (cplx (fun y => a * r y)) z ξ = (a : ℂ) * dAt (cplx r) z ξ := by
  have hc : cplx (fun y => a * r y) = fun y => (a : ℂ) * cplx r y := by
    funext y; simp [cplx]
  rw [hc, dAt_const_mul]

theorem leviAt_const_mul {n : ℕ} (c : ℂ) (f : Cn n → ℂ) (z ξ η : Cn n) :
    leviAt (fun y => c * f y) z ξ η = c * leviAt f z ξ η := by
  have hbar : ∀ k : Fin n, dzbar k (fun y => c * f y) = fun y => c * dzbar k f y := by
    intro k; funext y; exact dzbar_const_mul k c f y
  simp only [leviAt_def, hbar, dz_const_mul, Finset.mul_sum, mul_assoc]

theorem leviAt_cplx_const_mul {n : ℕ} (a : ℝ) (r : Cn n → ℝ) (z ξ η : Cn n) :
    leviAt (cplx (fun y => a * r y)) z ξ η = (a : ℂ) * leviAt (cplx r) z ξ η := by
  have hc : cplx (fun y => a * r y) = fun y => (a : ℂ) * cplx r y := by
    funext y; simp [cplx]
  rw [hc, leviAt_const_mul]

theorem CVField.ddbar_const_mul {n : ℕ} (c : ℂ) (f : Cn n → ℂ) (X Y : CVField n) (z : Cn n) :
    CVField.ddbar (fun y => c * f y) X Y z = c * CVField.ddbar f X Y z := by
  simp only [CVField.ddbar, leviAt_const_mul, mul_sub]

theorem CVField.ddbar_cplx_const_mul {n : ℕ} (a : ℝ) (r : Cn n → ℝ) (X Y : CVField n)
    (z : Cn n) :
    CVField.ddbar (cplx (fun y => a * r y)) X Y z = (a : ℂ) * CVField.ddbar (cplx r) X Y z := by
  have hc : cplx (fun y => a * r y) = fun y => (a : ℂ) * cplx r y := by
    funext y; simp [cplx]
  rw [hc, CVField.ddbar_const_mul]

theorem leviAt_smul_left {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (c : ℂ) (ξ η : Cn n) :
    leviAt f z (c • ξ) η = c * leviAt f z ξ η := by
  simp only [leviAt_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem leviAt_smul_right {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (c : ℂ) (ξ η : Cn n) :
    leviAt f z ξ (c • η) = conj c * leviAt f z ξ η := by
  simp only [leviAt_def, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem VField.smul_apply {n : ℕ} (c : ℂ) (L : VField n) (f : Cn n → ℂ) (z : Cn n) :
    (c • L).apply f z = c * L.apply f z := by
  simp only [VField.apply_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem VField.smul_applyBar {n : ℕ} (c : ℂ) (L : VField n) (f : Cn n → ℂ) (z : Cn n) :
    (c • L).applyBar f z = conj c * L.applyBar f z := by
  simp only [VField.applyBar_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, map_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem VField.smul_contDiffOn {n : ℕ} {U : Set (Cn n)} (c : ℂ) {L : VField n}
    (hL : ContDiffOn ℝ ∞ L U) :
    ContDiffOn ℝ ∞ (c • L) U :=
  contDiffOn_const.smul hL

theorem CVField.realSmul_apply {n : ℕ} (a : ℝ) (X : CVField n) (f : Cn n → ℂ) (z : Cn n) :
    ({ hol := (a : ℂ) • X.hol, bar := (a : ℂ) • X.bar } : CVField n).apply f z =
      (a : ℂ) * X.apply f z := by
  simp only [CVField.apply, VField.smul_apply, VField.smul_applyBar, Complex.conj_ofReal, mul_add]

theorem CVField.ddbar_realSmul_left {n : ℕ} (f : Cn n → ℂ) (a : ℝ) (X Y : CVField n)
    (z : Cn n) :
    CVField.ddbar f ({ hol := (a : ℂ) • X.hol, bar := (a : ℂ) • X.bar } : CVField n) Y z =
      (a : ℂ) * CVField.ddbar f X Y z := by
  simp only [CVField.ddbar, Pi.smul_apply, leviAt_smul_left, leviAt_smul_right,
    Complex.conj_ofReal, mul_sub]

theorem CVField.ddbar_realSmul_right {n : ℕ} (f : Cn n → ℂ) (X : CVField n) (b : ℝ)
    (Y : CVField n) (z : Cn n) :
    CVField.ddbar f X ({ hol := (b : ℂ) • Y.hol, bar := (b : ℂ) • Y.bar } : CVField n) z =
      (b : ℂ) * CVField.ddbar f X Y z := by
  simp only [CVField.ddbar, Pi.smul_apply, leviAt_smul_left, leviAt_smul_right,
    Complex.conj_ofReal, mul_sub]

theorem CVField.SmoothOn.realSmul {n : ℕ} {U : Set (Cn n)} (a : ℝ) {X : CVField n}
    (hX : X.SmoothOn U) :
    ({ hol := (a : ℂ) • X.hol, bar := (a : ℂ) • X.bar } : CVField n).SmoothOn U :=
  ⟨VField.smul_contDiffOn (a : ℂ) hX.1, VField.smul_contDiffOn (a : ℂ) hX.2⟩

theorem CVField.IsPure.realSmul {n : ℕ} (a : ℝ) {X : CVField n} (hX : X.IsPure) :
    ({ hol := (a : ℂ) • X.hol, bar := (a : ℂ) • X.bar } : CVField n).IsPure := by
  rcases hX with h | h
  · left; rw [CVField.IsHol] at h ⊢; simp [h]
  · right; rw [CVField.IsAntiHol] at h ⊢; simp [h]

theorem CVField.SmoothOn.bracket {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    (X.bracket Y).SmoothOn U := by
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  constructor
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hX.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.hol U).mp hY.1 k)).sub
      (hY.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 k))
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hXc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.bar U).mp hY.2 k)).sub
      (hYc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.bar U).mp hX.2 k))

theorem CVField.SmoothOn.ddbar_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) {X Y : CVField n}
    (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    ContDiffOn ℝ ∞ (CVField.ddbar f X Y) U := by
  have hXhol := (VField.contDiffOn_iff_coeff X.hol U).mp hX.1
  have hXbar := (VField.contDiffOn_iff_coeff X.bar U).mp hX.2
  have hYhol := (VField.contDiffOn_iff_coeff Y.hol U).mp hY.1
  have hYbar := (VField.contDiffOn_iff_coeff Y.bar U).mp hY.2
  have hlevi : ∀ (A B : VField n),
      (∀ k, ContDiffOn ℝ ∞ (A.coeff k) U) →
      (∀ k, ContDiffOn ℝ ∞ (B.coeff k) U) →
      ContDiffOn ℝ ∞ (fun z => leviAt f z (A z) (B z)) U := by
    intro A B hA hB
    simp only [leviAt_def]
    refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ?_
    exact (((hf.dzbar hU k).dz hU j).mul (hA j)).mul
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn (hB k))
  exact (hlevi X.hol Y.bar hXhol hYbar).sub (hlevi Y.hol X.bar hYhol hXbar)

end CongruenceAndScaling

/-! ### 2. Open-set `C²` holomorphic chain rules and biholomorphic pull-back wrappers -/

section HolomorphicChainAndPullback

theorem dz_conj_eq_zero_of_differentiableAt {m n : ℕ} {F : Cn m → Cn n} {w : Cn m}
    (hF : DifferentiableAt ℂ F w) (j : Fin m) (m' : Fin n) :
    dz j (fun y => conj (F y m')) w = 0 := by
  rw [← conj_dzbar]
  have hFm : DifferentiableAt ℂ (fun y => F y m') w :=
    (differentiableAt_complex_cn_iff.mp hF) m'
  rw [dzbar_of_differentiableAt_complex hFm, map_zero]

theorem dAt_comp_holomorphic_on {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (V : Cn m) :
    dAt (f ∘ F) w V = dAt f (F w) (fderiv ℂ F w V) :=
  dAt_comp_holomorphic
    ((hf.contDiffAt (hU'.mem_nhds (hMaps hw))).differentiableAt (by norm_num))
    (hF.differentiableAt (hU.mem_nhds hw)) V

theorem leviAt_comp_holomorphic_on {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (V₁ V₂ : Cn m) :
    leviAt (f ∘ F) w V₁ V₂ = leviAt f (F w) (fderiv ℂ F w V₁) (fderiv ℂ F w V₂) :=
  leviAt_comp_holomorphic hU hF hw (hf.contDiffAt (hU'.mem_nhds (hMaps hw))) V₁ V₂

theorem dz_comp_holomorphic_on {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (j : Fin m) :
    dz j (f ∘ F) w = ∑ k : Fin n, dz k f (F w) * dz j (fun y => F y k) w :=
  dz_comp_holomorphic
    ((hf.contDiffAt (hU'.mem_nhds (hMaps hw))).differentiableAt (by norm_num))
    (hF.differentiableAt (hU.mem_nhds hw)) j

theorem dzbar_dz_comp_holomorphic_on {m n : ℕ} {U : Set (Cn m)} {U' : Set (Cn n)}
    (hU : IsOpen U) (hU' : IsOpen U') {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U)
    (hMaps : Set.MapsTo F U U') {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn m} (hw : w ∈ U) (l j : Fin m) :
    dzbar l (dz j (f ∘ F)) w =
      ∑ k : Fin n, ∑ m' : Fin n,
        dz k (dzbar m' f) (F w) * dz j (fun y => F y k) w *
          conj (dz l (fun y => F y m') w) := by
  have hF2 : ContDiffOn ℝ 2 F U := (hF.contDiffOn_real hU le_rfl).of_le (by simp)
  have hcomp2 : ContDiffAt ℝ 2 (f ∘ F) w :=
    (hf.comp hF2 hMaps).contDiffAt (hU.mem_nhds hw)
  rw [← dz_dzbar_comm hcomp2 j l]
  exact dz_dzbar_comp_holomorphic hU hF hw (hf.contDiffAt (hU'.mem_nhds (hMaps hw))) j l

theorem CVField.pullback_apply_contDiffOn {n : ℕ} {U U' : Set (Cn n)} {G : Cn n → Cn n}
    (hBi : IsBiholomorphOn G U U') (X : CVField n) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn n} (hw : w ∈ U) :
    (CVField.pullback G X).apply (f ∘ G) w = X.apply f (G w) :=
  CVField.pullback_apply hBi X hw
    ((hf.contDiffAt (hBi.isOpen_target.mem_nhds (hBi.mapsTo hw))).differentiableAt (by norm_num))

theorem CVField.pullback_ddbar_contDiffOn {n : ℕ} {U U' : Set (Cn n)} {G : Cn n → Cn n}
    (hBi : IsBiholomorphOn G U U') (X Y : CVField n) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U')
    {w : Cn n} (hw : w ∈ U) :
    CVField.ddbar (f ∘ G) (CVField.pullback G X) (CVField.pullback G Y) w =
      CVField.ddbar f X Y (G w) :=
  CVField.pullback_ddbar hBi X Y hw (hf.contDiffAt (hBi.isOpen_target.mem_nhds (hBi.mapsTo hw)))

end HolomorphicChainAndPullback

/-! ### 3. Diagonal linear maps `Δ(z) = (c_k z_k)_k` and Wirtinger scaling -/

section DiagonalMaps

/-- Diagonal `ℂ`-linear map `z ↦ (c₁ z₁, …, cₙ zₙ)` on `ℂⁿ`. -/
def diagMap {n : ℕ} (c : Fin n → ℂ) (z : Cn n) : Cn n :=
  Cn.mk fun k => c k * z k

@[simp] theorem diagMap_apply {n : ℕ} (c : Fin n → ℂ) (z : Cn n) (k : Fin n) :
    diagMap c z k = c k * z k := rfl

/-- Continuous `ℂ`-linear equivalence `z ↦ (c_k z_k)_k` when every `c_k ≠ 0`. -/
noncomputable def diagCLE {n : ℕ} (c : Fin n → ℂ) (hc : ∀ k : Fin n, c k ≠ 0) :
    Cn n ≃L[ℂ] Cn n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := diagMap c
      invFun := diagMap fun k => (c k)⁻¹
      map_add' := fun u v => by apply Cn.ext; intro k; simp [mul_add]
      map_smul' := fun a u => by apply Cn.ext; intro k; simp; ring
      left_inv := fun z => by apply Cn.ext; intro k; simp [inv_mul_cancel_left₀ (hc k)]
      right_inv := fun z => by apply Cn.ext; intro k; simp [mul_inv_cancel_left₀ (hc k)] }

@[simp] theorem diagCLE_coe {n : ℕ} (c : Fin n → ℂ) (hc : ∀ k : Fin n, c k ≠ 0) :
    (diagCLE c hc : Cn n → Cn n) = diagMap c := rfl

@[simp] theorem diagCLE_symm_coe {n : ℕ} (c : Fin n → ℂ) (hc : ∀ k : Fin n, c k ≠ 0) :
    ((diagCLE c hc).symm : Cn n → Cn n) = diagMap fun k => (c k)⁻¹ := rfl

private noncomputable def diagCLM {n : ℕ} (c : Fin n → ℂ) : Cn n →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := diagMap c
      map_add' := fun u v => by apply Cn.ext; intro k; simp [mul_add]
      map_smul' := fun a u => by apply Cn.ext; intro k; simp; ring }

theorem continuous_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = c k * z k) : Continuous Δ := by
  have heq : Δ = (diagCLM c : Cn n → Cn n) := by
    funext z; apply Cn.ext; intro k; exact hΔ z k
  rw [heq]
  exact (diagCLM c).continuous

theorem isBiholomorphOn_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k : Fin n, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) :
    IsBiholomorphOn Δ Set.univ Set.univ := by
  have heq : Δ = (diagCLE c hc : Cn n → Cn n) := by
    funext z; apply Cn.ext; intro k; exact hΔ z k
  rw [heq]
  exact IsBiholomorphOn.of_cle (diagCLE c hc)

theorem isBiholomorphOn_diagMap {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k : Fin n, c k ≠ 0) :
    IsBiholomorphOn (diagMap c) Set.univ Set.univ :=
  isBiholomorphOn_of_eq_diagMap hc fun _ _ => rfl

theorem isBiholomorphOn_of_eq_diagMap_preimage {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {c : Fin n → ℂ} (hc : ∀ k : Fin n, c k ≠ 0) {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = c k * z k) :
    IsOpen (Δ ⁻¹' U) ∧ IsBiholomorphOn Δ (Δ ⁻¹' U) U := by
  have h := (isBiholomorphOn_of_eq_diagMap hc hΔ).restr_target hU (Set.subset_univ U)
  simpa using h

theorem isBiholomorphOn_of_eq_diagReal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ k : Fin n, 0 < d k)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k) :
    IsBiholomorphOn Δ Set.univ Set.univ :=
  isBiholomorphOn_of_eq_diagMap (fun k => Complex.ofReal_ne_zero.mpr (hd k).ne') hΔ

theorem isBiholomorphOn_of_eq_diagReal_preimage {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {d : Fin n → ℝ} (hd : ∀ k : Fin n, 0 < d k) {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k) :
    IsOpen (Δ ⁻¹' U) ∧ IsBiholomorphOn Δ (Δ ⁻¹' U) U :=
  isBiholomorphOn_of_eq_diagMap_preimage hU (fun k => Complex.ofReal_ne_zero.mpr (hd k).ne') hΔ

theorem fderiv_complex_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = c k * z k) (w v : Cn n) (k : Fin n) :
    fderiv ℂ Δ w v k = c k * v k := by
  have heq : Δ = (diagCLM c : Cn n → Cn n) := by
    funext z; apply Cn.ext; intro i; exact hΔ z i
  rw [heq, (diagCLM c).fderiv]
  rfl

theorem VField.pullback_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k : Fin n, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (L : VField n) (w : Cn n) :
    VField.pullback Δ L w = Cn.mk fun k => (c k)⁻¹ * L (Δ w) k := by
  have heq : Δ = (diagCLE c hc : Cn n → Cn n) := by
    funext z; apply Cn.ext; intro k; exact hΔ z k
  have h := VField.pullback_eq_of_inv isOpen_univ isOpen_univ
    (heq ▸ (diagCLE c hc).differentiable.differentiableOn)
    ((diagCLE c hc).symm.differentiable.differentiableOn)
    (Set.mapsTo_univ _ _)
    (fun y _ => by rw [heq]; exact (diagCLE c hc).symm_apply_apply y)
    (fun y _ => by rw [heq]; exact (diagCLE c hc).apply_symm_apply y)
    L (Set.mem_univ w)
  have hfd : fderiv ℂ ((diagCLE c hc).symm : Cn n → Cn n) (Δ w) =
      (diagCLE c hc).symm.toContinuousLinearMap :=
    (diagCLE c hc).symm.toContinuousLinearMap.fderiv
  rw [h, hfd]
  rfl

theorem VField.pullback_coeff_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k : Fin n, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (L : VField n) (w : Cn n) (k : Fin n) :
    (VField.pullback Δ L).coeff k w = (c k)⁻¹ * L.coeff k (Δ w) := by
  simp only [VField.coeff_apply, VField.pullback_of_eq_diagMap hc hΔ, Cn.mk_apply]

theorem CVField.pullback_coeff_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k : Fin n, c k ≠ 0)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k) (X : CVField n) (w : Cn n) (k : Fin n) :
    (CVField.pullback Δ X).coeff k w = (c k)⁻¹ * X.coeff k (Δ w) :=
  VField.pullback_coeff_of_eq_diagMap hc hΔ X.hol w k

theorem CVField.pullback_coeffBar_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ}
    (hc : ∀ k : Fin n, c k ≠ 0) {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = c k * z k)
    (X : CVField n) (w : Cn n) (k : Fin n) :
    (CVField.pullback Δ X).coeffBar k w = conj (c k)⁻¹ * X.coeffBar k (Δ w) := by
  simp only [CVField.coeffBar, CVField.pullback, VField.pullback_of_eq_diagMap hc hΔ,
    Cn.mk_apply, map_mul]

theorem VField.pullback_of_eq_diagReal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ k : Fin n, 0 < d k)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k) (L : VField n) (w : Cn n) :
    VField.pullback Δ L w = Cn.mk fun k => (d k : ℂ)⁻¹ * L (Δ w) k :=
  VField.pullback_of_eq_diagMap (fun k => Complex.ofReal_ne_zero.mpr (hd k).ne') hΔ L w

theorem VField.pullback_coeff_of_eq_diagReal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ k : Fin n, 0 < d k)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k) (L : VField n) (w : Cn n)
    (k : Fin n) :
    (VField.pullback Δ L).coeff k w = (d k : ℂ)⁻¹ * L.coeff k (Δ w) :=
  VField.pullback_coeff_of_eq_diagMap (fun k => Complex.ofReal_ne_zero.mpr (hd k).ne') hΔ L w k

theorem CVField.pullback_coeff_of_eq_diagReal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ k : Fin n, 0 < d k)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k) (X : CVField n) (w : Cn n)
    (k : Fin n) :
    (CVField.pullback Δ X).coeff k w = (d k : ℂ)⁻¹ * X.coeff k (Δ w) :=
  CVField.pullback_coeff_of_eq_diagMap (fun k => Complex.ofReal_ne_zero.mpr (hd k).ne') hΔ X w k

theorem CVField.pullback_coeffBar_of_eq_diagReal {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ k : Fin n, 0 < d k) {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k)
    (X : CVField n) (w : Cn n) (k : Fin n) :
    (CVField.pullback Δ X).coeffBar k w = (d k : ℂ)⁻¹ * X.coeffBar k (Δ w) := by
  rw [CVField.pullback_coeffBar_of_eq_diagMap (fun k => Complex.ofReal_ne_zero.mpr (hd k).ne') hΔ]
  simp

theorem dz_comp_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = c k * z k) {f : Cn n → ℂ} {w : Cn n}
    (hf : DifferentiableAt ℝ f (Δ w)) (j : Fin n) :
    dz j (f ∘ Δ) w = c j * dz j f (Δ w) := by
  have heq : Δ = (diagCLM c : Cn n → Cn n) := by
    funext z; apply Cn.ext; intro k; exact hΔ z k
  have hΔd : DifferentiableAt ℂ Δ w := heq ▸ (diagCLM c).differentiableAt
  rw [dz_comp_holomorphic hf hΔd j]
  have hterm : ∀ k : Fin n,
      dz k f (Δ w) * dz j (fun y => Δ y k) w = if k = j then c j * dz j f (Δ w) else 0 := by
    intro k
    have hdk : (fun y : Cn n => Δ y k) = fun y => c k * y k := funext fun y => hΔ y k
    rw [hdk, dz_const_mul, dz_coord]
    split_ifs with hkj
    · subst hkj; ring
    · simp
  simp [hterm]

theorem dzbar_comp_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = c k * z k) {f : Cn n → ℂ} {w : Cn n}
    (hf : DifferentiableAt ℝ f (Δ w)) (j : Fin n) :
    dzbar j (f ∘ Δ) w = conj (c j) * dzbar j f (Δ w) := by
  have heq : Δ = (diagCLM c : Cn n → Cn n) := by
    funext z; apply Cn.ext; intro k; exact hΔ z k
  have hΔd : DifferentiableAt ℂ Δ w := heq ▸ (diagCLM c).differentiableAt
  rw [dzbar_comp_holomorphic hf hΔd j]
  have hterm : ∀ k : Fin n,
      dzbar k f (Δ w) * conj (dz j (fun y => Δ y k) w) =
        if k = j then conj (c j) * dzbar j f (Δ w) else 0 := by
    intro k
    have hdk : (fun y : Cn n => Δ y k) = fun y => c k * y k := funext fun y => hΔ y k
    rw [hdk, dz_const_mul, dz_coord]
    split_ifs with hkj
    · subst hkj; ring
    · simp
  simp [hterm]

private theorem contDiffOn_iterate_op {n : ℕ} {U : Set (Cn n)}
    (op : Fin n → (Cn n → ℂ) → Cn n → ℂ)
    (hop : ∀ (j : Fin n) ⦃g : Cn n → ℂ⦄, ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ (op j g) U)
    (j : Fin n) (m : ℕ) {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ ((op j)^[m] g) U := by
  induction m generalizing g with
  | zero => exact hg
  | succ m ih =>
    simpa only [Function.iterate_succ_apply] using ih (hop j hg)

private theorem iterate_dz_comp_diag {n : ℕ} {c : Fin n → ℂ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = c k * z k) {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j : Fin n) (m : ℕ) :
    ∀ w : Cn n, Δ w ∈ U →
      (dz j)^[m] (f ∘ Δ) w = c j ^ m * ((dz j)^[m] f (Δ w)) := by
  induction m generalizing f with
  | zero => intro w _; simp
  | succ m ih =>
    intro w hw
    have hV : IsOpen (Δ ⁻¹' U) := hU.preimage (continuous_of_eq_diagMap hΔ)
    have hcongr : (fun y => (dz j)^[m] (f ∘ Δ) y) =ᶠ[nhds w]
        fun y => c j ^ m * ((dz j)^[m] f (Δ y)) := by
      filter_upwards [hV.mem_nhds hw] with y hy
      exact ih hf y hy
    have h_iter : ContDiffOn ℝ ∞ ((dz j)^[m] f) U :=
      contDiffOn_iterate_op dz (fun k _ hg => hg.dz hU k) j m hf
    have hdiff : DifferentiableAt ℝ ((dz j)^[m] f) (Δ w) :=
      (h_iter.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
    rw [Function.iterate_succ_apply', dz_congr_of_eventuallyEq hcongr j, dz_const_mul]
    have hstep := dz_comp_of_eq_diagMap hΔ hdiff j
    rw [show dz j (fun y => (dz j)^[m] f (Δ y)) w = dz j ((dz j)^[m] f ∘ Δ) w from rfl,
      hstep, Function.iterate_succ_apply']
    ring

private theorem iterate_dzbar_comp_diag {n : ℕ} {c : Fin n → ℂ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = c k * z k) {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j : Fin n) (m : ℕ) :
    ∀ w : Cn n, Δ w ∈ U →
      (dzbar j)^[m] (f ∘ Δ) w = conj (c j) ^ m * ((dzbar j)^[m] f (Δ w)) := by
  induction m generalizing f with
  | zero => intro w _; simp
  | succ m ih =>
    intro w hw
    have hV : IsOpen (Δ ⁻¹' U) := hU.preimage (continuous_of_eq_diagMap hΔ)
    have hcongr : (fun y => (dzbar j)^[m] (f ∘ Δ) y) =ᶠ[nhds w]
        fun y => conj (c j) ^ m * ((dzbar j)^[m] f (Δ y)) := by
      filter_upwards [hV.mem_nhds hw] with y hy
      exact ih hf y hy
    have h_iter : ContDiffOn ℝ ∞ ((dzbar j)^[m] f) U :=
      contDiffOn_iterate_op dzbar (fun k _ hg => hg.dzbar hU k) j m hf
    have hdiff : DifferentiableAt ℝ ((dzbar j)^[m] f) (Δ w) :=
      (h_iter.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
    rw [Function.iterate_succ_apply', dzbar_congr_of_eventuallyEq hcongr j, dzbar_const_mul]
    have hstep := dzbar_comp_of_eq_diagMap hΔ hdiff j
    rw [show dzbar j (fun y => (dzbar j)^[m] f (Δ y)) w = dzbar j ((dzbar j)^[m] f ∘ Δ) w from rfl,
      hstep, Function.iterate_succ_apply']
    ring

private theorem contDiffOn_foldr_op {n : ℕ} {U : Set (Cn n)}
    (op : Fin n → (Cn n → ℂ) → Cn n → ℂ)
    (hop : ∀ (j : Fin n) ⦃g : Cn n → ℂ⦄, ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ (op j g) U)
    (k : Fin n → ℕ) (l : _root_.List (Fin n)) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (l.foldr (fun j g => (op j)^[k j] g) f) U := by
  induction l with
  | nil => exact hf
  | cons a tail ih =>
    simp only [_root_.List.foldr_cons]
    exact contDiffOn_iterate_op op hop a (k a) ih

private theorem foldr_comp_diag {n : ℕ} {c scalar : Fin n → ℂ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = c k * z k) {U : Set (Cn n)} (hU : IsOpen U)
    (op : Fin n → (Cn n → ℂ) → Cn n → ℂ)
    (hop_cd : ∀ (j : Fin n) ⦃g : Cn n → ℂ⦄, ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ (op j g) U)
    (hop_const : ∀ (j : Fin n) (a : ℂ) (g : Cn n → ℂ) (y : Cn n),
      op j (fun z => a * g z) y = a * op j g y)
    (hop_ev : ∀ (j : Fin n) ⦃g₁ g₂ : Cn n → ℂ⦄ {w : Cn n},
      g₁ =ᶠ[nhds w] g₂ → op j g₁ w = op j g₂ w)
    (hop_diag : ∀ (j : Fin n) ⦃g : Cn n → ℂ⦄, ContDiffOn ℝ ∞ g U → ∀ m : ℕ, ∀ w : Cn n,
      Δ w ∈ U → (op j)^[m] (g ∘ Δ) w = scalar j ^ m * ((op j)^[m] g (Δ w)))
    (k : Fin n → ℕ) (l : _root_.List (Fin n)) (hl : l.Nodup)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ w : Cn n, Δ w ∈ U →
      l.foldr (fun j g => (op j)^[k j] g) (f ∘ Δ) w =
        (∏ j ∈ l.toFinset, scalar j ^ k j) * l.foldr (fun j g => (op j)^[k j] g) f (Δ w) := by
  have hop_iter_const : ∀ (j : Fin n) (m : ℕ) (a : ℂ) (g : Cn n → ℂ),
      (op j)^[m] (fun z => a * g z) = fun z => a * (op j)^[m] g z := by
    intro j m a g
    induction m generalizing g with
    | zero => rfl
    | succ m ih =>
      have h1 : op j (fun z => a * g z) = fun z => a * op j g z := funext fun y => hop_const j a g y
      simp only [Function.iterate_succ_apply, h1]
      exact ih (op j g)
  have hop_iter_ev : ∀ (j : Fin n) (m : ℕ) ⦃g₁ g₂ : Cn n → ℂ⦄ {w : Cn n},
      g₁ =ᶠ[nhds w] g₂ → (op j)^[m] g₁ w = (op j)^[m] g₂ w := by
    intro j m
    induction m with
    | zero => intro g₁ g₂ w h; exact h.eq_of_nhds
    | succ m ih =>
      intro g₁ g₂ w h
      have hev : (op j)^[m] g₁ =ᶠ[nhds w] (op j)^[m] g₂ := by
        filter_upwards [h.eventually_nhds] with y hy
        exact ih hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hop_ev j hev
  induction l with
  | nil => intro w _; simp
  | cons a tail ih =>
    intro w hw
    rcases _root_.List.nodup_cons.mp hl with ⟨ha_not_mem, htail_nodup⟩
    have hV : IsOpen (Δ ⁻¹' U) := hU.preimage (continuous_of_eq_diagMap hΔ)
    have hcongr :
        tail.foldr (fun j g => (op j)^[k j] g) (f ∘ Δ) =ᶠ[nhds w]
          fun y => (∏ j ∈ tail.toFinset, scalar j ^ k j) *
            (tail.foldr (fun j g => (op j)^[k j] g) f ∘ Δ) y := by
      filter_upwards [hV.mem_nhds hw] with y hy
      exact ih htail_nodup y hy
    have htail_cd : ContDiffOn ℝ ∞ (tail.foldr (fun j g => (op j)^[k j] g) f) U :=
      contDiffOn_foldr_op op hop_cd k tail hf
    simp only [_root_.List.foldr_cons]
    rw [hop_iter_ev a (k a) hcongr, hop_iter_const a (k a)]
    dsimp only
    rw [hop_diag a htail_cd (k a) w hw]
    have ha_fin : a ∉ tail.toFinset := by simpa [_root_.List.mem_toFinset] using ha_not_mem
    simp only [_root_.List.toFinset_cons, Finset.prod_insert ha_fin]
    ring

/-- Higher-order Wirtinger chain rule for a diagonal linear map `Δ(z) = (c_k z_k)_k` on an open
set `U`: `D^α D̄^β (f ∘ Δ)(w) = (∏_j c_j^{α_j} conj(c_j)^{β_j}) (D^α D̄^β f)(Δ w)`. -/
theorem wirt_comp_of_eq_diagMap {n : ℕ} {c : Fin n → ℂ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = c k * z k) {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (α β : Fin n → ℕ)
    {w : Cn n} (hw : Δ w ∈ U) :
    wirt α β (f ∘ Δ) w =
      (∏ j : Fin n, c j ^ α j * conj (c j) ^ β j) * wirt α β f (Δ w) := by
  unfold wirt wirtDir
  change (_root_.List.finRange n).foldr (fun j g => (dz j)^[α j] g)
      ((_root_.List.finRange n).foldr (fun j g => (dzbar j)^[β j] g) (f ∘ Δ)) w =
    (∏ j : Fin n, c j ^ α j * conj (c j) ^ β j) *
      ((_root_.List.finRange n).foldr (fun j g => (dz j)^[α j] g)
        ((_root_.List.finRange n).foldr (fun j g => (dzbar j)^[β j] g) f) (Δ w))
  have hnodup : (_root_.List.finRange n).Nodup := _root_.List.nodup_finRange n
  have htoFinset : (_root_.List.finRange n).toFinset = Finset.univ := by
    ext j; simp
  have hV : IsOpen (Δ ⁻¹' U) := hU.preimage (continuous_of_eq_diagMap hΔ)
  have hbar_congr :
      (_root_.List.finRange n).foldr (fun j g => (dzbar j)^[β j] g) (f ∘ Δ) =ᶠ[nhds w]
        fun y => (∏ j : Fin n, conj (c j) ^ β j) *
          ((_root_.List.finRange n).foldr (fun j g => (dzbar j)^[β j] g) f ∘ Δ) y := by
    filter_upwards [hV.mem_nhds hw] with y hy
    have hbar := foldr_comp_diag (scalar := fun j => conj (c j)) hΔ hU dzbar
      (fun k _ hg => hg.dzbar hU k)
      (fun k a g z => dzbar_const_mul k a g z)
      (fun k _ _ _ h => dzbar_congr_of_eventuallyEq h k)
      (fun k _ hg m z hz => iterate_dzbar_comp_diag hΔ hU hg k m z hz)
      β (_root_.List.finRange n) hnodup hf y hy
    simpa [htoFinset] using hbar
  have hbar_cd :
      ContDiffOn ℝ ∞ ((_root_.List.finRange n).foldr (fun j g => (dzbar j)^[β j] g) f) U :=
    contDiffOn_foldr_op dzbar (fun k _ hg => hg.dzbar hU k) β (_root_.List.finRange n) hf
  have hdz_iter_ev : ∀ (j : Fin n) (m : ℕ) ⦃g₁ g₂ : Cn n → ℂ⦄ {x : Cn n},
      g₁ =ᶠ[nhds x] g₂ → (dz j)^[m] g₁ x = (dz j)^[m] g₂ x := by
    intro j m
    induction m with
    | zero => intro g₁ g₂ x h; exact h.eq_of_nhds
    | succ m ih =>
      intro g₁ g₂ x h
      have hev : (dz j)^[m] g₁ =ᶠ[nhds x] (dz j)^[m] g₂ := by
        filter_upwards [h.eventually_nhds] with y hy
        exact ih hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact dz_congr_of_eventuallyEq hev j
  have hdz_iter_const : ∀ (j : Fin n) (m : ℕ) (a : ℂ) (g : Cn n → ℂ),
      (dz j)^[m] (fun z => a * g z) = fun z => a * (dz j)^[m] g z := by
    intro j m a g
    induction m generalizing g with
    | zero => rfl
    | succ m ih =>
      have h1 : dz j (fun z => a * g z) = fun z => a * dz j g z := funext fun y => dz_const_mul j a g y
      simp only [Function.iterate_succ_apply, h1]
      exact ih (dz j g)
  have hfold_ev : ∀ (l : _root_.List (Fin n)) ⦃g₁ g₂ : Cn n → ℂ⦄ {x : Cn n},
      g₁ =ᶠ[nhds x] g₂ →
      l.foldr (fun j g => (dz j)^[α j] g) g₁ x = l.foldr (fun j g => (dz j)^[α j] g) g₂ x := by
    intro l
    induction l with
    | nil => intro g₁ g₂ x h; exact h.eq_of_nhds
    | cons a tail ih =>
      intro g₁ g₂ x h
      have hev : tail.foldr (fun j g => (dz j)^[α j] g) g₁ =ᶠ[nhds x]
          tail.foldr (fun j g => (dz j)^[α j] g) g₂ := by
        filter_upwards [h.eventually_nhds] with y hy
        exact ih hy
      simp only [_root_.List.foldr_cons]
      exact hdz_iter_ev a (α a) hev
  have hfold_const : ∀ (l : _root_.List (Fin n)) (a : ℂ) (g : Cn n → ℂ),
      l.foldr (fun j h => (dz j)^[α j] h) (fun z => a * g z) =
        fun z => a * l.foldr (fun j h => (dz j)^[α j] h) g z := by
    intro l a g
    induction l with
    | nil => rfl
    | cons j tail ih =>
      simp only [_root_.List.foldr_cons, ih, hdz_iter_const]
  rw [hfold_ev (_root_.List.finRange n) hbar_congr, hfold_const]
  dsimp only
  have hdz := foldr_comp_diag (scalar := c) hΔ hU dz (fun k _ hg => hg.dz hU k)
    (fun k a g z => dz_const_mul k a g z)
    (fun k _ _ _ h => dz_congr_of_eventuallyEq h k)
    (fun k _ hg m z hz => iterate_dz_comp_diag hΔ hU hg k m z hz)
    α (_root_.List.finRange n) hnodup hbar_cd w hw
  simp only [htoFinset] at hdz
  rw [hdz, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => mul_comm _ _)

/-- Positive real diagonal specialization of `wirt_comp_of_eq_diagMap`:
`D^α D̄^β (f ∘ Δ)(w) = (∏_j (d_j : ℂ)^{α_j + β_j}) (D^α D̄^β f)(Δ w)`. -/
theorem wirt_comp_of_eq_diagReal {n : ℕ} {d : Fin n → ℝ} {Δ : Cn n → Cn n}
    (hΔ : ∀ z k, Δ z k = (d k : ℂ) * z k) {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (α β : Fin n → ℕ)
    {w : Cn n} (hw : Δ w ∈ U) :
    wirt α β (f ∘ Δ) w =
      (∏ j : Fin n, (d j : ℂ) ^ (α j + β j)) * wirt α β f (Δ w) := by
  rw [wirt_comp_of_eq_diagMap hΔ hU hf α β hw]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.conj_ofReal, ← pow_add]

/-- Anisotropic weighted dilation formula (`c87:aux:W7b-73-transport` Step 2):
for `κ > 0`, `Δ z k = (κ^{μ_k} : ℂ) * z_k`, and `t : ℝ`,
`D^α D̄^β (κ^{-t} f ∘ Δ)(w) = κ^{-t + ∑_j (α_j + β_j) μ_j} (D^α D̄^β f)(Δ w)`. -/
theorem wirt_const_mul_comp_rpow_diag {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (μ : Fin n → ℝ)
    {Δ : Cn n → Cn n} (hΔ : ∀ z k, Δ z k = (Real.rpow κ (μ k) : ℂ) * z k)
    {U : Set (Cn n)} (hU : IsOpen U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (t : ℝ) (α β : Fin n → ℕ) {w : Cn n} (hw : Δ w ∈ U) :
    wirt α β (fun y => (Real.rpow κ (-t) : ℂ) * f (Δ y)) w =
      (Real.rpow κ (-t + ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * μ j) : ℂ) *
        wirt α β f (Δ w) := by
  have hcomp : (fun y => (Real.rpow κ (-t) : ℂ) * f (Δ y)) =
      fun y => (Real.rpow κ (-t) : ℂ) * (f ∘ Δ) y := rfl
  rw [hcomp, wirt_const_mul]
  dsimp only
  rw [wirt_comp_of_eq_diagReal hΔ hU hf α β hw]
  have hpow : ∀ j : Fin n,
      (Real.rpow κ (μ j) : ℂ) ^ (α j + β j) =
        (Real.rpow κ (((α j + β j : ℕ) : ℝ) * μ j) : ℂ) := by
    intro j
    rw [← Complex.ofReal_pow]
    congr 1
    change (κ ^ (μ j)) ^ (α j + β j) = κ ^ (((α j + β j : ℕ) : ℝ) * μ j)
    rw [← Real.rpow_natCast (κ ^ (μ j)) (α j + β j), ← Real.rpow_mul hκ.le, mul_comm]
  have hprod : (∏ j : Fin n, (Real.rpow κ (μ j) : ℂ) ^ (α j + β j)) =
      (Real.rpow κ (∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * μ j) : ℂ) := by
    simp_rw [hpow]
    have hsum : ∀ s : Finset (Fin n),
        (∏ j ∈ s, (Real.rpow κ (((α j + β j : ℕ) : ℝ) * μ j) : ℂ)) =
          (Real.rpow κ (∑ j ∈ s, ((α j + β j : ℕ) : ℝ) * μ j) : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Complex.ofReal_mul]
        congr 1
        exact (Real.rpow_add hκ _ _).symm
    exact hsum Finset.univ
  rw [← mul_assoc, hprod, ← Complex.ofReal_mul]
  congr 2
  exact (Real.rpow_add hκ _ _).symm

end DiagonalMaps

/-! ### 4. Generic list-`∂∂̄` naturality and real-scalar homogeneity -/

section ListNaturality

private theorem eval_contDiffOn_generic {n : ℕ}
    (eval : (Cn n → ℂ) → _root_.List (CVField n) → Cn n → ℂ)
    (h0 : ∀ f, eval f [] = 0)
    (h1 : ∀ f L, eval f [L] = 0)
    (h2 : ∀ f X Y, eval f [X, Y] = CVField.ddbar f X Y)
    (hcons : ∀ f L M N tail, eval f (L :: M :: N :: tail) = L.apply (eval f (M :: N :: tail)))
    {U : Set (Cn n)} (hU : IsOpen U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U) :
    ContDiffOn ℝ ∞ (eval f Ls) U := by
  induction Ls with
  | nil => rw [h0]; exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · rw [h1]; exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · rw [h2]
        exact CVField.SmoothOn.ddbar_contDiffOn hU hf
          (hLs L (by simp)) (hLs M (by simp))
      · rw [hcons]
        exact (hLs L (by simp)).apply_contDiffOn hU
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

/-- Naturality of list-`∂∂̄` evaluation under a biholomorphism `G : V → U` (`c87:aux:W7b-naturality`),
parameterized over any evaluator matching `C84.evalListDdbar`. -/
theorem evalList_ddbar_pullback_generic {n : ℕ}
    (eval : (Cn n → ℂ) → _root_.List (CVField n) → Cn n → ℂ)
    (h0 : ∀ f, eval f [] = 0)
    (h1 : ∀ f L, eval f [L] = 0)
    (h2 : ∀ f X Y, eval f [X, Y] = CVField.ddbar f X Y)
    (hcons : ∀ f L M N tail, eval f (L :: M :: N :: tail) = L.apply (eval f (M :: N :: tail)))
    {V U : Set (Cn n)} {G : Cn n → Cn n} (hBi : IsBiholomorphOn G V U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U)
    {w : Cn n} (hw : w ∈ V) :
    eval (f ∘ G) (Ls.map (CVField.pullback G)) w = eval f Ls (G w) := by
  induction Ls generalizing w with
  | nil => simp [h0]
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · simp [h1]
    · rcases tail with _ | ⟨N, tail'⟩
      · simp only [_root_.List.map_cons, _root_.List.map_nil, h2]
        exact CVField.pullback_ddbar hBi L M hw
          ((hf.of_le (by simp)).contDiffAt (hBi.isOpen_target.mem_nhds (hBi.mapsTo hw)))
      · change eval (f ∘ G) (CVField.pullback G L :: (M :: N :: tail').map (CVField.pullback G)) w =
            eval f (L :: M :: N :: tail') (G w)
        have hcons_lhs :
            eval (f ∘ G) (CVField.pullback G L :: (M :: N :: tail').map (CVField.pullback G)) w =
              (CVField.pullback G L).apply
                (eval (f ∘ G) ((M :: N :: tail').map (CVField.pullback G))) w := by
          simp only [_root_.List.map_cons]
          exact congrFun (hcons (f ∘ G) (CVField.pullback G L) (CVField.pullback G M)
            (CVField.pullback G N) (tail'.map (CVField.pullback G))) w
        rw [hcons_lhs, hcons f L M N tail']
        have hrest : ∀ K ∈ (M :: N :: tail'), K.SmoothOn U :=
          fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK)
        have hev :
            eval (f ∘ G) ((M :: N :: tail').map (CVField.pullback G)) =ᶠ[nhds w]
              (eval f (M :: N :: tail') ∘ G) := by
          filter_upwards [hBi.isOpen_source.mem_nhds hw] with y hy
          exact ih hrest hy
        rw [CVField.apply_congr_of_eventuallyEq _ hev]
        have htail_smooth : ContDiffOn ℝ ∞ (eval f (M :: N :: tail')) U :=
          eval_contDiffOn_generic eval h0 h1 h2 hcons hBi.isOpen_target hf hrest
        exact CVField.pullback_apply hBi L hw
          ((htail_smooth.contDiffAt (hBi.isOpen_target.mem_nhds (hBi.mapsTo hw))).differentiableAt
            (by simp))

/-- Homogeneous real-scalar multilinearity of list-`∂∂̄` evaluation (`c87:aux:W7b-naturality`
Step 3), pulling out `c` on `f` and `(a_j)` on the fields of `Ls`. -/
theorem evalList_ddbar_realSmul_generic {n : ℕ}
    (eval : (Cn n → ℂ) → _root_.List (CVField n) → Cn n → ℂ)
    (h0 : ∀ f, eval f [] = 0)
    (h1 : ∀ f L, eval f [L] = 0)
    (h2 : ∀ f X Y, eval f [X, Y] = CVField.ddbar f X Y)
    (hcons : ∀ f L M N tail, eval f (L :: M :: N :: tail) = L.apply (eval f (M :: N :: tail)))
    (c : ℝ) (f : Cn n → ℂ) (Ls : _root_.List (CVField n)) (a : Fin Ls.length → ℝ) (w : Cn n) :
    let scaledLs : _root_.List (CVField n) :=
      _root_.List.ofFn fun j : Fin Ls.length =>
        { hol := (a j : ℂ) • (Ls.get j).hol
          bar := (a j : ℂ) • (Ls.get j).bar }
    eval (fun y => (c : ℂ) * f y) scaledLs w =
      ((c : ℂ) * ∏ j : Fin Ls.length, (a j : ℂ)) * eval f Ls w := by
  induction Ls generalizing w with
  | nil => simp [h0]
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · have hof :
          (_root_.List.ofFn fun j : Fin ([L] : _root_.List (CVField n)).length =>
            ({ hol := (a j : ℂ) • (([L] : _root_.List (CVField n)).get j).hol
               bar := (a j : ℂ) • (([L] : _root_.List (CVField n)).get j).bar } : CVField n)) =
            [{ hol := (a ⟨0, by simp⟩ : ℂ) • L.hol
               bar := (a ⟨0, by simp⟩ : ℂ) • L.bar }] := by
        simp [_root_.List.ofFn_succ]
      dsimp only
      rw [hof, h1, h1]
      simp
    · rcases tail with _ | ⟨N, tail'⟩
      · have hof :
            (_root_.List.ofFn fun j : Fin ([L, M] : _root_.List (CVField n)).length =>
              ({ hol := (a j : ℂ) • (([L, M] : _root_.List (CVField n)).get j).hol
                 bar := (a j : ℂ) • (([L, M] : _root_.List (CVField n)).get j).bar } : CVField n)) =
              [{ hol := (a 0 : ℂ) • L.hol, bar := (a 0 : ℂ) • L.bar },
               { hol := (a 1 : ℂ) • M.hol, bar := (a 1 : ℂ) • M.bar }] := by
          rw [_root_.List.ofFn_succ, _root_.List.ofFn_succ, _root_.List.ofFn_zero]
          rfl
        dsimp only
        rw [hof, h2, h2, CVField.ddbar_const_mul, CVField.ddbar_realSmul_left,
          CVField.ddbar_realSmul_right]
        have hprod : (∏ j : Fin ([L, M] : _root_.List (CVField n)).length, (a j : ℂ)) =
            (a 0 : ℂ) * (a 1 : ℂ) := Fin.prod_univ_two fun j : Fin 2 => (a j : ℂ)
        rw [hprod]
        change (c : ℂ) * ((a 0 : ℂ) * ((a 1 : ℂ) * CVField.ddbar f L M w)) =
          (c : ℂ) * ((a 0 : ℂ) * (a 1 : ℂ)) * CVField.ddbar f L M w
        ring
      · let rest := M :: N :: tail'
        let aTail : Fin rest.length → ℝ := fun j => a j.succ
        let scaledTail : _root_.List (CVField n) :=
          _root_.List.ofFn fun j : Fin rest.length =>
            { hol := (aTail j : ℂ) • (rest.get j).hol
              bar := (aTail j : ℂ) • (rest.get j).bar }
        let L' : CVField n :=
          { hol := (a 0 : ℂ) • L.hol, bar := (a 0 : ℂ) • L.bar }
        have hlen_tail : scaledTail.length = rest.length := _root_.List.length_ofFn
        have hof :
            (_root_.List.ofFn fun j : Fin (L :: rest).length =>
              ({ hol := (a j : ℂ) • ((L :: rest).get j).hol
                 bar := (a j : ℂ) • ((L :: rest).get j).bar } : CVField n)) =
              L' :: scaledTail := by
          rw [_root_.List.ofFn_succ]
          rfl
        have hscaled_match :
            ∃ X' Y' Z', scaledTail = X' :: Y' :: Z' := by
          have hs0 : scaledTail.length = tail'.length + 2 := by
            rw [hlen_tail]; rfl
          rcases scaledTail with _ | ⟨X', rest1⟩
          · simp at hs0
          · rcases rest1 with _ | ⟨Y', Z'⟩
            · simp at hs0
            · exact ⟨X', Y', Z', rfl⟩
        rcases hscaled_match with ⟨X', Y', Z', hst_eq⟩
        dsimp only
        rw [hof, hst_eq, hcons, hcons f L M N tail']
        have hfun : eval (fun y => (c : ℂ) * f y) (X' :: Y' :: Z') =
            fun y => ((c : ℂ) * ∏ j : Fin rest.length, (aTail j : ℂ)) *
              eval f rest y := by
          funext y
          rw [← hst_eq]
          exact ih aTail y
        rw [hfun, CVField.realSmul_apply, CVField.apply_const_mul]
        have hprod : (∏ j : Fin (L :: rest).length, (a j : ℂ)) =
            (a 0 : ℂ) * ∏ i : Fin rest.length, (a i.succ : ℂ) :=
          Fin.prod_univ_succ fun j : Fin (rest.length + 1) => (a j : ℂ)
        rw [hprod]
        ring

end ListNaturality

end Catlin.Standard.Holomorphic
