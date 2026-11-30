import Catlin.DF78.W3b.GraphData
import Catlin.DF78.W3b.Frame
import Catlin.DF78.W3b.BracketCoord

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.DF78

private theorem dAt_hol_eq_I_mul_nu {N : ℕ} (G : GraphData N)
    {X : CVField N} (hX_real : IsRealOn Set.univ X)
    (hXs : ∀ (j : Fin (N - 1)) (w : Cn N), X.apply (cplx (G.s j)) w = 0)
    (j : Fin (N - 1)) (w : Cn N) :
    (-Complex.I * dAt (cplx (G.s j)) w (X.hol w)).im = 0 ∧
      dAt (cplx (G.s j)) w (X.hol w) =
        Complex.I * (((-Complex.I * dAt (cplx (G.s j)) w (X.hol w)).re : ℝ) : ℂ) := by
  have happ := hX_real.apply_cplx (Set.mem_univ w) (G.s j)
  rw [hXs j w] at happ
  have hf0 : fderiv ℝ (G.s j) w (X.hol w) = 0 := Complex.ofReal_eq_zero.mp happ.symm
  rw [Catlin.C84.fderiv_eq_two_re_dAt] at hf0
  have hre : (dAt (cplx (G.s j)) w (X.hol w)).re = 0 := by linarith
  refine ⟨by simp [Complex.mul_im, hre], ?_⟩
  apply Complex.ext
  · simp [hre]
  · simp

private theorem cvfield_apply_zero {N : ℕ} (Z : CVField N) :
    Z.apply (0 : Cn N → ℂ) = 0 := by
  funext w
  have hdz : ∀ k : Fin N, dz k (0 : Cn N → ℂ) w = 0 := fun k => by
    change dzDir (Cn.e k) (fun _ : Cn N => (0 : ℂ)) w = 0
    simp
  have hdzbar : ∀ k : Fin N, dzbar k (0 : Cn N → ℂ) w = 0 := fun k => by
    change dzbarDir (Cn.e k) (fun _ : Cn N => (0 : ℂ)) w = 0
    simp
  simp [CVField.apply_def, hdz, hdzbar]

private theorem cvfield_apply_const_mul {N : ℕ} (Z : CVField N) (c : ℂ)
    {f : Cn N → ℂ} {w : Cn N} (hf : DifferentiableAt ℝ f w) :
    Z.apply (fun y => c * f y) w = c * Z.apply f w := by
  simp only [CVField.apply_def, dz, dzbar, dzDir_const_mul c hf, dzbarDir_const_mul c hf,
    Finset.mul_sum, mul_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

private theorem cvfield_apply_add {N : ℕ} (Z : CVField N)
    {f g : Cn N → ℂ} {w : Cn N} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    Z.apply (fun y => f y + g y) w = Z.apply f w + Z.apply g w := by
  simp only [CVField.apply_def, dz, dzbar, dzDir_add hf hg, dzbarDir_add hf hg,
    mul_add, Finset.sum_add_distrib]
  ring

private theorem cvfield_apply_finset_sum {N : ℕ} {ι : Type*} (Z : CVField N) (s : Finset ι)
    {F : ι → Cn N → ℂ} {w : Cn N} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) w) :
    Z.apply (fun y => ∑ i ∈ s, F i y) w = ∑ i ∈ s, Z.apply (F i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact congrFun (cvfield_apply_zero Z) w
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha' : DifferentiableAt ℝ (F a) w := hF a (Finset.mem_insert_self a s)
      have hs' : DifferentiableAt ℝ (fun y => ∑ i ∈ s, F i y) w :=
        DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
      rw [cvfield_apply_add Z ha' hs', ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private theorem cvfield_apply_mul {N : ℕ} (Z : CVField N)
    {f g : Cn N → ℂ} {w : Cn N} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    Z.apply (fun y => f y * g y) w = Z.apply f w * g w + f w * Z.apply g w := by
  simp only [CVField.apply_def, dz_mul hf hg, dzbar_mul hf hg]
  calc
    (∑ k : Fin N, Z.coeff k w * (dz k f w * g w + f w * dz k g w)) +
        ∑ k : Fin N, Z.coeffBar k w * (dzbar k f w * g w + f w * dzbar k g w)
      = (∑ k : Fin N, Z.coeff k w * dz k f w * g w +
          ∑ k : Fin N, f w * (Z.coeff k w * dz k g w)) +
        (∑ k : Fin N, Z.coeffBar k w * dzbar k f w * g w +
          ∑ k : Fin N, f w * (Z.coeffBar k w * dzbar k g w)) := by
        congr 1 <;> rw [← Finset.sum_add_distrib] <;> refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k : Fin N, Z.coeff k w * dz k f w + ∑ k : Fin N, Z.coeffBar k w * dzbar k f w) * g w +
        f w * (∑ k : Fin N, Z.coeff k w * dz k g w +
          ∑ k : Fin N, Z.coeffBar k w * dzbar k g w) := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        ring

private theorem leviAt_add_right {N : ℕ} (f : Cn N → ℂ) (w ξ η₁ η₂ : Cn N) :
    leviAt f w ξ (η₁ + η₂) = leviAt f w ξ η₁ + leviAt f w ξ η₂ := by
  simp only [leviAt_def, PiLp.add_apply, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

private theorem leviAt_smul_right {N : ℕ} (f : Cn N → ℂ) (w ξ : Cn N) (α : ℂ) (η : Cn N) :
    leviAt f w ξ (α • η) = conj α * leviAt f w ξ η := by
  simp only [leviAt_def, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

private theorem leviAt_finset_sum_right {N : ℕ} {ι : Type*} (f : Cn N → ℂ) (w ξ : Cn N)
    (s : Finset ι) (η : ι → Cn N) :
    leviAt f w ξ (∑ i ∈ s, η i) = ∑ i ∈ s, leviAt f w ξ (η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leviAt_def]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, leviAt_add_right, ih]

private theorem reField_imField_apply_s_zero {N : ℕ} (G : GraphData N)
    (j : Fin (N - 1)) (w : Cn N) :
    (reField G.E0).apply (cplx (G.s j)) w = 0 ∧
      (imField G.E0).apply (cplx (G.s j)) w = 0 := by
  have hE0_apply : G.E0.apply (cplx (G.s j)) w = 0 := by
    rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir, (frame G).1.2 j w]
  have hE0_bar : G.E0.applyBar (cplx (G.s j)) w = 0 := by
    have hconj_s : (fun y : Cn N => conj (cplx (G.s j) y)) = cplx (G.s j) :=
      funext fun y => Complex.conj_ofReal (G.s j y)
    have hc := VField.conj_apply G.E0 (cplx (G.s j)) w
    rw [hconj_s, hE0_apply, map_zero] at hc
    exact hc.symm
  refine ⟨?_, ?_⟩
  · rw [reField_apply, hE0_apply, hE0_bar]; ring
  · rw [imField_apply, hE0_apply, hE0_bar]; ring

private theorem bracket_apply_s_zero {N : ℕ} (G : GraphData N) {j : Fin (N - 1)}
    {X B : CVField N} (hX_sm : X.SmoothOn Set.univ) (hB_sm : B.SmoothOn Set.univ)
    (hXs : ∀ w : Cn N, X.apply (cplx (G.s j)) w = 0)
    (hBs : ∀ w : Cn N, B.apply (cplx (G.s j)) w = 0)
    (w : Cn N) :
    (X.bracket B).apply (cplx (G.s j)) w = 0 := by
  have hf2 : ContDiffAt ℝ 2 (cplx (G.s j)) w :=
    (Complex.ofRealCLM.contDiff.comp (G.contDiff_s (k := 2) j)).contDiffAt
  rw [CVField.bracket_apply_eq isOpen_univ hX_sm hB_sm (Set.mem_univ w) hf2]
  have hB0 : B.apply (cplx (G.s j)) = 0 := funext hBs
  have hX0 : X.apply (cplx (G.s j)) = 0 := funext hXs
  rw [hB0, hX0, cvfield_apply_zero, cvfield_apply_zero, sub_self]

/-- [df78:aux:W3-normal-bracket] Formula for the normal components of [Re E₀, B] and [Im E₀, B] under generic graph data. -/
theorem normalBracket {N : ℕ} (G : GraphData N)
    {B : CVField N} (hB_smooth : B.SmoothOn Set.univ) (hB_real : IsRealOn Set.univ B)
    (hBs : ∀ (j : Fin (N - 1)) (w : Cn N), B.apply (cplx (G.s j)) w = 0)
    {β₁ β₂ : Cn N → ℝ}
    (hβ : ∀ w : Cn N,
      B.hol w =
        (∑ b : Fin (N - 1), dAt (cplx (G.s b)) w (B.hol w) • G.E b w) +
          ((β₁ w : ℂ) + Complex.I * (β₂ w : ℂ)) • G.E0 w) :
    let ν : CVField N → Fin (N - 1) → Cn N → ℝ :=
      fun X j w => (-Complex.I * dAt (cplx (G.s j)) w (X.hol w)).re
    let B₁ : CVField N := (reField G.E0).bracket B
    let B₂ : CVField N := (imField G.E0).bracket B
    let Dν : Fin (N - 1) → Cn N → ℂ := fun j w =>
      G.E0.apply (cplx (ν B j)) w - ∑ b : Fin (N - 1), G.mu j b w * (ν B b w : ℂ)
    (∀ (j : Fin (N - 1)) (w : Cn N),
      (-Complex.I * dAt (cplx (G.s j)) w (B.hol w)).im = 0) ∧
    (∀ (j : Fin (N - 1)) (w : Cn N),
      ν B₁ j w = (Dν j w).re - β₂ w * G.lam j w ∧
      ν B₂ j w = (Dν j w).im - β₁ w * G.lam j w) := by
  intro ν B₁ B₂ Dν
  let E0c : CVField N := CVField.ofHol G.E0
  have step1 :
      (∀ (j : Fin (N - 1)) (w : Cn N),
        (-Complex.I * dAt (cplx (G.s j)) w (B.hol w)).im = 0) ∧
      (∀ (j : Fin (N - 1)) (w : Cn N),
        dAt (cplx (G.s j)) w (B.hol w) = Complex.I * cplx (ν B j) w) :=
    ⟨fun j w => (dAt_hol_eq_I_mul_nu G hB_real hBs j w).1,
      fun j w => (dAt_hol_eq_I_mul_nu G hB_real hBs j w).2⟩
  have step2 : ∀ (j : Fin (N - 1)) (w : Cn N),
      dAt (cplx (G.s j)) w ((E0c.bracket B).hol w) =
        G.E0.apply (fun y => dAt (cplx (G.s j)) y (B.hol y)) w -
        (∑ a : Fin N, ∑ c : Fin N,
          dz c (dz a (cplx (G.s j))) w * G.E0 w c * B.hol w a) -
        B.apply (fun y => dAt (cplx (G.s j)) y (G.E0 y)) w +
        (∑ a : Fin N,
          ((∑ c : Fin N, dz c (dz a (cplx (G.s j))) w * B.hol w c) +
            ∑ c : Fin N, dzbar c (dz a (cplx (G.s j))) w * conj (B.hol w c)) *
            G.E0 w a) := by
    intro j w
    let f : Cn N → ℂ := cplx (G.s j)
    have hf_smooth : ContDiffOn ℝ ∞ f Set.univ :=
      (Complex.ofRealCLM.contDiff.comp (G.contDiff_s j)).contDiffOn
    have hdz_smooth : ∀ a : Fin N, ContDiffOn ℝ ∞ (dz a f) Set.univ :=
      fun a => hf_smooth.dz isOpen_univ a
    have hdz_diff : ∀ a : Fin N, DifferentiableAt ℝ (dz a f) w :=
      fun a => ((hdz_smooth a).contDiffAt Filter.univ_mem).differentiableAt (by simp)
    have hb_diff : ∀ a : Fin N, DifferentiableAt ℝ (B.hol.coeff a) w :=
      fun a => (((VField.contDiffOn_iff_coeff B.hol Set.univ).mp hB_smooth.1 a).contDiffAt
        Filter.univ_mem).differentiableAt (by simp)
    have he_diff : ∀ a : Fin N, DifferentiableAt ℝ (G.E0.coeff a) w :=
      fun a => (((VField.contDiffOn_iff_coeff G.E0 Set.univ).mp G.contDiffOn_E0 a).contDiffAt
        Filter.univ_mem).differentiableAt (by simp)
    have hlhs : dAt f w ((E0c.bracket B).hol w) =
        ∑ a : Fin N, dz a f w * (G.E0.apply (B.hol.coeff a) w - B.apply (G.E0.coeff a) w) := by
      rw [dAt_def]
      refine Finset.sum_congr rfl fun a _ => ?_
      change dz a f w * (E0c.apply (B.hol.coeff a) w - B.apply (E0c.hol.coeff a) w) = _
      rw [CVField.apply_ofHol, CVField.ofHol_hol]
    have hE0_leib : G.E0.apply (fun y => dAt f y (B.hol y)) w =
        (∑ a : Fin N, ∑ c : Fin N, dz c (dz a f) w * G.E0 w c * B.hol w a) +
          ∑ a : Fin N, dz a f w * G.E0.apply (B.hol.coeff a) w := by
      change G.E0.apply (fun y => ∑ a : Fin N, dz a f y * B.hol.coeff a y) w = _
      rw [VField.apply_eq_dzDir,
        dzDir_finset_sum Finset.univ (F := fun a y => dz a f y * B.hol.coeff a y)
          (fun a _ => (hdz_diff a).mul (hb_diff a)) (G.E0 w)]
      have hterm : ∀ a : Fin N,
          dzDir (G.E0 w) (fun y => dz a f y * B.hol.coeff a y) w =
            (∑ c : Fin N, dz c (dz a f) w * G.E0 w c) * B.hol w a +
              dz a f w * G.E0.apply (B.hol.coeff a) w := by
        intro a
        rw [dzDir_mul (hdz_diff a) (hb_diff a), dzDir_eq_sum, ← VField.apply_eq_dzDir]
        rfl
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_mul]
    have hB_wirt := (bracketCoord isOpen_univ hB_smooth hB_real hB_smooth hB_real).2
    have hB_leib : B.apply (fun y => dAt f y (G.E0 y)) w =
        (∑ a : Fin N,
          ((∑ c : Fin N, dz c (dz a f) w * B.hol w c) +
            ∑ c : Fin N, dzbar c (dz a f) w * conj (B.hol w c)) * G.E0 w a) +
          ∑ a : Fin N, dz a f w * B.apply (G.E0.coeff a) w := by
      change B.apply (fun y => ∑ a : Fin N, dz a f y * G.E0.coeff a y) w = _
      rw [cvfield_apply_finset_sum B Finset.univ (F := fun a y => dz a f y * G.E0.coeff a y)
        (fun a _ => (hdz_diff a).mul (he_diff a))]
      have hterm : ∀ a : Fin N,
          B.apply (fun y => dz a f y * G.E0.coeff a y) w =
            ((∑ c : Fin N, dz c (dz a f) w * B.hol w c) +
              ∑ c : Fin N, dzbar c (dz a f) w * conj (B.hol w c)) * G.E0 w a +
              dz a f w * B.apply (G.E0.coeff a) w := by
        intro a
        rw [cvfield_apply_mul B (hdz_diff a) (he_diff a)]
        have hwirt := hB_wirt (dz a f) ((hdz_smooth a).of_le (by simp)) w (Set.mem_univ w)
        have hcoord : ∀ c : Fin N, B.apply (fun u => u c) w = B.hol w c :=
          fun c => apply_coord_eq_hol B c w
        simp only [hcoord] at hwirt
        have hwirt' : B.apply (dz a f) w =
            (∑ c : Fin N, dz c (dz a f) w * B.hol w c) +
              ∑ c : Fin N, dzbar c (dz a f) w * conj (B.hol w c) := by
          rw [hwirt]
          congr 1 <;> refine Finset.sum_congr rfl fun c _ => mul_comm _ _
        rw [hwirt']
        rfl
      simp only [hterm, Finset.sum_add_distrib]
    change dAt f w ((E0c.bracket B).hol w) = _
    rw [hlhs, hE0_leib, hB_leib]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have step3 : ∀ (j : Fin (N - 1)) (w : Cn N),
      dAt (cplx (G.s j)) w ((E0c.bracket B).hol w) =
        G.E0.apply (fun y => dAt (cplx (G.s j)) y (B.hol y)) w +
          leviAt (cplx (G.s j)) w (G.E0 w) (B.hol w) := by
    intro j w
    rw [step2 j w]
    have hdE0 : (fun y => dAt (cplx (G.s j)) y (G.E0 y)) = 0 := funext ((frame G).1.2 j)
    have hB0 : B.apply (fun y => dAt (cplx (G.s j)) y (G.E0 y)) w = 0 := by
      rw [hdE0, cvfield_apply_zero]; rfl
    have hf2 : ContDiffAt ℝ 2 (cplx (G.s j)) w :=
      (Complex.ofRealCLM.contDiff.comp (G.contDiff_s (k := 2) j)).contDiffAt
    have hsplit :
        (∑ a : Fin N,
          ((∑ c : Fin N, dz c (dz a (cplx (G.s j))) w * B.hol w c) +
            ∑ c : Fin N, dzbar c (dz a (cplx (G.s j))) w * conj (B.hol w c)) * G.E0 w a) =
        (∑ a : Fin N, ∑ c : Fin N, dz c (dz a (cplx (G.s j))) w * B.hol w c * G.E0 w a) +
          ∑ a : Fin N, ∑ c : Fin N, dzbar c (dz a (cplx (G.s j))) w * conj (B.hol w c) *
            G.E0 w a := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have hsymm :
        (∑ a : Fin N, ∑ c : Fin N, dz c (dz a (cplx (G.s j))) w * B.hol w c * G.E0 w a) =
          ∑ a : Fin N, ∑ c : Fin N, dz c (dz a (cplx (G.s j))) w * G.E0 w c * B.hol w a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [dz_comm hf2 c a]
      ring
    have hlevi :
        (∑ a : Fin N, ∑ c : Fin N, dzbar c (dz a (cplx (G.s j))) w * conj (B.hol w c) *
          G.E0 w a) = leviAt (cplx (G.s j)) w (G.E0 w) (B.hol w) := by
      rw [leviAt_def]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [dz_dzbar_comm hf2 a c]
      ring
    rw [hB0, hsplit, hsymm, hlevi]
    ring
  have step4 : ∀ (j : Fin (N - 1)) (w : Cn N),
      dAt (cplx (G.s j)) w ((E0c.bracket B).hol w) =
        Complex.I * Dν j w +
          conj ((β₁ w : ℂ) + Complex.I * (β₂ w : ℂ)) * (G.lam j w : ℂ) := by
    intro j w
    rw [step3 j w]
    have hnu_eq : cplx (ν B j) = fun y => -Complex.I * dAt (cplx (G.s j)) y (B.hol y) := by
      funext y
      rw [step1.2 j y]
      calc
        cplx (ν B j) y = (-(Complex.I * Complex.I)) * cplx (ν B j) y := by simp
        _ = -Complex.I * (Complex.I * cplx (ν B j) y) := by ring
    have hd_diff : DifferentiableAt ℝ (fun y => dAt (cplx (G.s j)) y (B.hol y)) w := by
      have hf_smooth : ContDiffOn ℝ ∞ (cplx (G.s j)) Set.univ :=
        (Complex.ofRealCLM.contDiff.comp (G.contDiff_s j)).contDiffOn
      change DifferentiableAt ℝ (fun y => ∑ a : Fin N, dz a (cplx (G.s j)) y * B.hol.coeff a y) w
      refine DifferentiableAt.fun_sum fun a _ => ?_
      have h1 : DifferentiableAt ℝ (dz a (cplx (G.s j))) w :=
        ((hf_smooth.dz isOpen_univ a).contDiffAt Filter.univ_mem).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (B.hol.coeff a) w :=
        (((VField.contDiffOn_iff_coeff B.hol Set.univ).mp hB_smooth.1 a).contDiffAt
          Filter.univ_mem).differentiableAt (by simp)
      exact h1.mul h2
    have hnu_diff : DifferentiableAt ℝ (cplx (ν B j)) w := by
      rw [hnu_eq]
      exact hd_diff.const_mul (-Complex.I)
    have hE0_term : G.E0.apply (fun y => dAt (cplx (G.s j)) y (B.hol y)) w =
        Complex.I * G.E0.apply (cplx (ν B j)) w := by
      have hfn : (fun y => dAt (cplx (G.s j)) y (B.hol y)) =
          fun y => Complex.I * cplx (ν B j) y := funext (step1.2 j)
      rw [hfn, VField.apply_eq_dzDir, dzDir_const_mul Complex.I hnu_diff, ← VField.apply_eq_dzDir]
    have hlevi := congrArg (leviAt (cplx (G.s j)) w (G.E0 w)) (hβ w)
    rw [leviAt_add_right, leviAt_finset_sum_right, leviAt_smul_right, ← G.coe_lam j w] at hlevi
    have hsum_mu :
        (∑ b : Fin (N - 1),
          leviAt (cplx (G.s j)) w (G.E0 w) (dAt (cplx (G.s b)) w (B.hol w) • G.E b w)) =
        -Complex.I * ∑ b : Fin (N - 1), G.mu j b w * (ν B b w : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [leviAt_smul_right, step1.2 b w]
      change conj (Complex.I * (ν B b w : ℂ)) * G.mu j b w = _
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hsum_mu] at hlevi
    rw [hE0_term, hlevi]
    dsimp only [Dν]
    ring
  have step5 : ∀ (j : Fin (N - 1)) (w : Cn N),
      (E0c.bracket B).hol w = B₁.hol w + Complex.I • B₂.hol w ∧
      dAt (cplx (G.s j)) w ((E0c.bracket B).hol w) =
        Complex.I * (ν B₁ j w : ℂ) - (ν B₂ j w : ℂ) := by
    intro j w
    have hI_div : Complex.I * ((1 : ℂ) / (2 * Complex.I)) = 1 / 2 := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
    have hhol : (E0c.bracket B).hol w = B₁.hol w + Complex.I • B₂.hol w := by
      apply Cn.ext
      intro a
      have he_diff : DifferentiableAt ℝ (G.E0.coeff a) w :=
        (((VField.contDiffOn_iff_coeff G.E0 Set.univ).mp G.contDiffOn_E0 a).contDiffAt
          Filter.univ_mem).differentiableAt (by simp)
      have hre_coeff : (reField G.E0).hol.coeff a = fun y => (1 / 2 : ℂ) * G.E0.coeff a y := by
        funext y
        simp [VField.coeff_apply, Complex.real_smul]
      have him_coeff : (imField G.E0).hol.coeff a =
          fun y => ((1 : ℂ) / (2 * Complex.I)) * G.E0.coeff a y := by
        funext y
        simp [VField.coeff_apply]
      change (E0c.apply (B.hol.coeff a) w - B.apply (E0c.hol.coeff a) w) =
        ((reField G.E0).apply (B.hol.coeff a) w - B.apply ((reField G.E0).hol.coeff a) w) +
          Complex.I * ((imField G.E0).apply (B.hol.coeff a) w -
            B.apply ((imField G.E0).hol.coeff a) w)
      rw [CVField.apply_ofHol, CVField.ofHol_hol, reField_apply, imField_apply,
        hre_coeff, him_coeff, cvfield_apply_const_mul B _ he_diff,
        cvfield_apply_const_mul B _ he_diff]
      linear_combination
        (G.E0.apply (B.hol.coeff a) w - G.E0.applyBar (B.hol.coeff a) w -
          B.apply (G.E0.coeff a) w) * hI_div.symm
    refine ⟨hhol, ?_⟩
    have hre_sm : (reField G.E0).SmoothOn Set.univ := smoothOn_reField G.contDiffOn_E0
    have him_sm : (imField G.E0).SmoothOn Set.univ := smoothOn_imField G.contDiffOn_E0
    have hB1_real : IsRealOn Set.univ B₁ :=
      ((isRealField_reField G.E0).isRealOn Set.univ).bracket isOpen_univ hB_real
    have hB2_real : IsRealOn Set.univ B₂ :=
      ((isRealField_imField G.E0).isRealOn Set.univ).bracket isOpen_univ hB_real
    have hB1_s : ∀ (k : Fin (N - 1)) (z : Cn N), B₁.apply (cplx (G.s k)) z = 0 :=
      fun k z => bracket_apply_s_zero G hre_sm hB_smooth
        (fun u => (reField_imField_apply_s_zero G k u).1) (hBs k) z
    have hB2_s : ∀ (k : Fin (N - 1)) (z : Cn N), B₂.apply (cplx (G.s k)) z = 0 :=
      fun k z => bracket_apply_s_zero G him_sm hB_smooth
        (fun u => (reField_imField_apply_s_zero G k u).2) (hBs k) z
    have hd1 := (dAt_hol_eq_I_mul_nu G hB1_real hB1_s j w).2
    have hd2 := (dAt_hol_eq_I_mul_nu G hB2_real hB2_s j w).2
    rw [hhol, dAt_eq_dzDir, dzDir_add_dir, dzDir_smul_dir, ← dAt_eq_dzDir, ← dAt_eq_dzDir,
      hd1, hd2]
    dsimp only [ν]
    calc
      Complex.I * (ν B₁ j w : ℂ) + Complex.I * (Complex.I * (ν B₂ j w : ℂ))
          = Complex.I * (ν B₁ j w : ℂ) + (Complex.I * Complex.I) * (ν B₂ j w : ℂ) := by ring
      _ = Complex.I * (ν B₁ j w : ℂ) - (ν B₂ j w : ℂ) := by
          rw [Complex.I_mul_I]; ring
  have step6 : ∀ (j : Fin (N - 1)) (w : Cn N),
      ν B₁ j w = (Dν j w).re - β₂ w * G.lam j w ∧
      ν B₂ j w = (Dν j w).im - β₁ w * G.lam j w := by
    intro j w
    have heq : Complex.I * (ν B₁ j w : ℂ) - (ν B₂ j w : ℂ) =
        Complex.I * Dν j w +
          conj ((β₁ w : ℂ) + Complex.I * (β₂ w : ℂ)) * (G.lam j w : ℂ) :=
      (step5 j w).2.symm.trans (step4 j w)
    have hmul := congrArg (fun z : ℂ => -Complex.I * z) heq
    have hlhs : -Complex.I * (Complex.I * (ν B₁ j w : ℂ) - (ν B₂ j w : ℂ)) =
        (ν B₁ j w : ℂ) + Complex.I * (ν B₂ j w : ℂ) := by
      calc
        -Complex.I * (Complex.I * (ν B₁ j w : ℂ) - (ν B₂ j w : ℂ))
            = (-(Complex.I * Complex.I)) * (ν B₁ j w : ℂ) + Complex.I * (ν B₂ j w : ℂ) := by ring
        _ = (ν B₁ j w : ℂ) + Complex.I * (ν B₂ j w : ℂ) := by simp
    have hrhs :
        -Complex.I * (Complex.I * Dν j w +
          conj ((β₁ w : ℂ) + Complex.I * (β₂ w : ℂ)) * (G.lam j w : ℂ)) =
        Dν j w + (-(β₂ w : ℂ) - Complex.I * (β₁ w : ℂ)) * (G.lam j w : ℂ) := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      calc
        -Complex.I * (Complex.I * Dν j w + ((β₁ w : ℂ) + -Complex.I * (β₂ w : ℂ)) * (G.lam j w : ℂ))
            = (-(Complex.I * Complex.I)) * Dν j w +
                ((Complex.I * Complex.I) * (β₂ w : ℂ) - Complex.I * (β₁ w : ℂ)) *
                  (G.lam j w : ℂ) := by ring
        _ = Dν j w + (-(β₂ w : ℂ) - Complex.I * (β₁ w : ℂ)) * (G.lam j w : ℂ) := by
            rw [Complex.I_mul_I]; ring
    rw [hlhs, hrhs] at hmul
    have hre := congrArg Complex.re hmul
    have him := congrArg Complex.im hmul
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    exact ⟨by linarith, by linarith⟩
  exact ⟨step1.1, step6⟩

end Catlin.DF78
