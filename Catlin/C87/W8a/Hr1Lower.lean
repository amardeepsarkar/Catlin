import Catlin.C87.W8a.LWData
import Catlin.C87.W8a.TaylorBounds
import Catlin.C87.W8a.LeviTransfer

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87.W8

section Helpers

private theorem two_re_eq_add_conj (w : ℂ) :
    2 * (w.re : ℂ) = w + conj w := by
  apply Complex.ext
  · simp; ring
  · simp

private theorem norm_sq_eq_mul_conj (w : ℂ) :
    (‖w‖ : ℂ) ^ 2 = w * conj w := by
  have h := Complex.mul_conj w
  rw [Complex.normSq_eq_norm_sq] at h
  simpa using h.symm

private theorem contDiff_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => z k) :=
  ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff

private theorem contDiff_conj_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => conj (z k)) :=
  Complex.conjCLE.contDiff.comp (contDiff_coord k)

private theorem contDiff_two_re {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => 2 * ((z k).re : ℂ)) := by
  have heq : (fun z : Cn n => 2 * ((z k).re : ℂ)) =
      (fun z => z k) + (fun z => conj (z k)) :=
    funext fun z => two_re_eq_add_conj (z k)
  rw [heq]
  exact (contDiff_coord k).add (contDiff_conj_coord k)

private theorem contDiff_normSq_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => (‖z k‖ : ℂ) ^ 2) := by
  have heq : (fun z : Cn n => (‖z k‖ : ℂ) ^ 2) =
      (fun z => z k) * (fun z => conj (z k)) :=
    funext fun z => norm_sq_eq_mul_conj (z k)
  rw [heq]
  exact (contDiff_coord k).mul (contDiff_conj_coord k)

private theorem dz_conj_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz j (fun w : Cn n => conj (w k)) z = 0 := by
  rw [← conj_dzbar j (fun w => w k) z, dzbar_coord, map_zero]

private theorem dzbar_conj_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar j (fun w : Cn n => conj (w k)) z = if k = j then 1 else 0 := by
  rw [← conj_dz j (fun w => w k) z, dz_coord]
  split_ifs <;> simp

private theorem dz_two_re {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz j (fun w : Cn n => 2 * ((w k).re : ℂ)) z = if k = j then 1 else 0 := by
  have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) =
      (fun w => w k) + (fun w => conj (w k)) :=
    funext fun w => two_re_eq_add_conj (w k)
  rw [heq, dz_add j ((contDiff_coord k).differentiable (by simp) z)
    ((contDiff_conj_coord k).differentiable (by simp) z), dz_coord, dz_conj_coord, add_zero]

private theorem dzbar_two_re {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar j (fun w : Cn n => 2 * ((w k).re : ℂ)) z = if k = j then 1 else 0 := by
  have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) =
      (fun w => w k) + (fun w => conj (w k)) :=
    funext fun w => two_re_eq_add_conj (w k)
  rw [heq, dzbar_add j ((contDiff_coord k).differentiable (by simp) z)
    ((contDiff_conj_coord k).differentiable (by simp) z), dzbar_coord, dzbar_conj_coord, zero_add]

private theorem dz_normSq_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz j (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) z = if k = j then conj (z k) else 0 := by
  simp_rw [norm_sq_eq_mul_conj]
  rw [dz_mul ((contDiff_coord k).differentiable (by simp) z)
    ((contDiff_conj_coord k).differentiable (by simp) z) j, dz_coord, dz_conj_coord]
  simp

private theorem dzbar_normSq_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar j (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) z = if k = j then z k else 0 := by
  simp_rw [norm_sq_eq_mul_conj]
  rw [dzbar_mul ((contDiff_coord k).differentiable (by simp) z)
    ((contDiff_conj_coord k).differentiable (by simp) z) j, dzbar_coord, dzbar_conj_coord]
  simp

private theorem cplx_eventuallyEq_of_eqOn {n : ℕ} {f g : Cn n → ℝ}
    (h : Set.EqOn f g (unitPolydisc n)) {w : Cn n} (hw : w ∈ unitPolydisc n) :
    cplx f =ᶠ[nhds w] cplx g := by
  filter_upwards [isOpen_unitPolydisc.mem_nhds hw] with z hz
  simp [cplx, h hz]

private theorem dReal_congr_unitPolydisc {n : ℕ} {f g : Cn n → ℝ}
    (h : Set.EqOn f g (unitPolydisc n)) (u : Cn n) :
    dReal f 0 u = dReal g 0 u := by
  simp only [dReal, dAt_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dz_congr_of_eventuallyEq (cplx_eventuallyEq_of_eqOn h zero_mem_unitPolydisc) k]

private theorem hessianDiag_congr_unitPolydisc {n : ℕ} {f g : Cn n → ℝ}
    (h : Set.EqOn f g (unitPolydisc n)) (u : Cn n) :
    hessianDiag f 0 u = hessianDiag g 0 u := by
  have hbar : ∀ b : Fin n, dzbar b (cplx f) =ᶠ[nhds 0] dzbar b (cplx g) := by
    intro b
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    exact dzbar_congr_of_eventuallyEq (cplx_eventuallyEq_of_eqOn h hw) b
  have hhess : hessian f 0 u u = hessian g 0 u u := by
    simp only [hessian, leviAt_def]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [dz_congr_of_eventuallyEq (hbar b) a]
  exact congrArg Complex.re hhess

private theorem conj_dz_dzbar {n : ℕ} {f : Cn n → ℝ} {z : Cn n} (hf : ContDiffAt ℝ 2 f z)
    (a b : Fin n) :
    conj (dz b (dzbar a (cplx f)) z) = dz a (dzbar b (cplx f)) z := by
  have hfc : ContDiffAt ℝ 2 (cplx f) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hf
  have hcplx : (fun w => conj (cplx f w)) = cplx f := by
    funext w
    simp [cplx]
  rw [dz_dzbar_comm hfc b a, conj_dzbar,
    show (fun x => conj (dz b (cplx f) x)) = dzbar b (cplx f) from by
      funext y
      rw [conj_dz, hcplx]]

private theorem hessian_e_e {n : ℕ} (f : Cn n → ℝ) (z : Cn n) (a b : Fin n) :
    hessian f z (Cn.e a) (Cn.e b) = dz a (dzbar b (cplx f)) z := by
  simp only [hessian, leviAt_def, Cn.e_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb
      simp [hkb]
    · intro hb
      exact (hb (Finset.mem_univ b)).elim
  · intro j _ hja
    simp [hja]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

private theorem dReal_r₁_zero {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) (u : Cn n) :
    dReal D.r₁ 0 u = u ⟨0, S.n_pos⟩ := by
  let j₀ : Fin n := ⟨0, S.n_pos⟩
  let Q1 : Cn n → ℂ := fun z => 2 * ((z j₀).re : ℂ)
  let Q2Term : Fin n → Cn n → ℂ :=
    fun k z => if 1 ≤ k.val ∧ k.val ≤ D.p then (‖z k‖ : ℂ) ^ 2 else 0
  let Q2 : Cn n → ℂ := fun z => ∑ k : Fin n, Q2Term k z
  let Q : Cn n → ℂ := fun z => Q1 z + Q2 z
  have hQ1_cd : ContDiff ℝ ∞ Q1 := contDiff_two_re j₀
  have hQ2Term_cd : ∀ k : Fin n, ContDiff ℝ ∞ (Q2Term k) := fun k => by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ D.p
    · simpa [Q2Term, hk] using contDiff_normSq_coord k
    · simpa [Q2Term, hk] using contDiff_const
  have hQ2_cd : ContDiff ℝ ∞ Q2 := ContDiff.sum fun k _ => hQ2Term_cd k
  have hQ_cd : ContDiff ℝ ∞ Q := hQ1_cd.add hQ2_cd
  have hr1_eq : cplx D.r₁ =ᶠ[nhds 0] (Q + cplx D.R₁) := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with z hz
    have hd := D.r₁_decomp z hz
    change ((D.r₁ z : ℝ) : ℂ) = Q z + (D.R₁ z : ℂ)
    rw [hd]
    simp only [Q, Q1, Q2, Q2Term]
    push_cast
    have hsum : (∑ k : Fin n, ((if 1 ≤ k.val ∧ k.val ≤ D.p then ‖z k‖ ^ 2 else 0 : ℝ) : ℂ)) =
        ∑ k : Fin n, (if 1 ≤ k.val ∧ k.val ≤ D.p then (‖z k‖ : ℂ) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ D.p <;> simp [hk]
    rw [hsum]
  have hR1_diff : DifferentiableAt ℝ (cplx D.R₁) 0 :=
    (D.smooth_R₁.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
      (by simp)
  have hdz_r1 : ∀ k : Fin n, dz k (cplx D.r₁) 0 = if k = j₀ then 1 else 0 := by
    intro k
    have hQ2_dz : dz k Q2 0 = 0 := by
      change dz k (fun w => ∑ i : Fin n, Q2Term i w) 0 = 0
      rw [dz_finset_sum Finset.univ (fun i _ => (hQ2Term_cd i).differentiable (by simp) 0) k]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : 1 ≤ i.val ∧ i.val ≤ D.p
      · have heq : Q2Term i = fun w => (‖w i‖ : ℂ) ^ 2 := by
          funext w; simp [Q2Term, hi]
        rw [heq, dz_normSq_coord]
        simp
      · have heq : Q2Term i = fun _ => (0 : ℂ) := by
          funext w; simp [Q2Term, hi]
        rw [heq, dz_const]
    have hQ_dz : dz k Q 0 = if k = j₀ then 1 else 0 := by
      change dz k (Q1 + Q2) 0 = _
      rw [dz_add k (hQ1_cd.differentiable (by simp) 0) (hQ2_cd.differentiable (by simp) 0),
        hQ2_dz, add_zero]
      change dz k (fun w : Cn n => 2 * ((w j₀).re : ℂ)) 0 = _
      simp only [dz_two_re, eq_comm]
    rw [dz_congr_of_eventuallyEq hr1_eq k,
      dz_add k (hQ_cd.differentiable (by simp) 0) hR1_diff,
      hQ_dz, D.dz_R₁_zero k, add_zero]
  simp only [dReal, dAt_def]
  rw [Finset.sum_eq_single j₀]
  · simp [hdz_r1 j₀]
    rfl
  · intro k _ hkj
    simp [hdz_r1 k, hkj]
  · intro hj
    exact (hj (Finset.mem_univ j₀)).elim

private theorem dz_dzbar_r₁_zero_of_ge_one {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n}
    {δ : ℝ} {P : Set (Cn n)} (D : LWData S K a δ P)
    {j k : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ D.p) (hk1 : 1 ≤ k.val) :
    dz k (dzbar j (cplx D.r₁)) 0 = (if k = j then 1 else 0) ∧
    dz j (dzbar k (cplx D.r₁)) 0 = (if j = k then 1 else 0) := by
  let j₀ : Fin n := ⟨0, S.n_pos⟩
  let Q1 : Cn n → ℂ := fun z => 2 * ((z j₀).re : ℂ)
  let Q2Term : Fin n → Cn n → ℂ :=
    fun i z => if 1 ≤ i.val ∧ i.val ≤ D.p then (‖z i‖ : ℂ) ^ 2 else 0
  let Q2 : Cn n → ℂ := fun z => ∑ i : Fin n, Q2Term i z
  let Q : Cn n → ℂ := fun z => Q1 z + Q2 z
  have hQ1_cd : ContDiff ℝ ∞ Q1 := contDiff_two_re j₀
  have hQ2Term_cd : ∀ i : Fin n, ContDiff ℝ ∞ (Q2Term i) := fun i => by
    by_cases hi : 1 ≤ i.val ∧ i.val ≤ D.p
    · simpa [Q2Term, hi] using contDiff_normSq_coord i
    · simpa [Q2Term, hi] using contDiff_const
  have hQ2_cd : ContDiff ℝ ∞ Q2 := ContDiff.sum fun i _ => hQ2Term_cd i
  have hQ_cd : ContDiff ℝ ∞ Q := hQ1_cd.add hQ2_cd
  have hr1_eq_on : ∀ z ∈ unitPolydisc n, cplx D.r₁ z = Q z + cplx D.R₁ z := by
    intro z hz
    have hd := D.r₁_decomp z hz
    change ((D.r₁ z : ℝ) : ℂ) = Q z + (D.R₁ z : ℂ)
    rw [hd]
    simp only [Q, Q1, Q2, Q2Term]
    push_cast
    have hsum : (∑ i : Fin n, ((if 1 ≤ i.val ∧ i.val ≤ D.p then ‖z i‖ ^ 2 else 0 : ℝ) : ℂ)) =
        ∑ i : Fin n, (if 1 ≤ i.val ∧ i.val ≤ D.p then (‖z i‖ : ℂ) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 1 ≤ i.val ∧ i.val ≤ D.p <;> simp [hi]
    rw [hsum]
  have hbar_eq : dzbar j (cplx D.r₁) =ᶠ[nhds 0] dzbar j Q + dzbar j (cplx D.R₁) := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    have hloc : cplx D.r₁ =ᶠ[nhds w] Q + cplx D.R₁ := by
      filter_upwards [isOpen_unitPolydisc.mem_nhds hw] with z hz
      exact hr1_eq_on z hz
    rw [dzbar_congr_of_eventuallyEq hloc j]
    exact dzbar_add j (hQ_cd.differentiable (by simp) w)
      ((D.smooth_R₁.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds hw)).differentiableAt (by simp))
  have hbar_Q_eq : dzbar j Q = fun w => w j := by
    funext w
    have hQ1_bar : dzbar j Q1 w = 0 := by
      have hne : j₀ ≠ j := by
        intro h
        have := congrArg Fin.val h
        dsimp [j₀] at this
        omega
      change dzbar j (fun z : Cn n => 2 * ((z j₀).re : ℂ)) w = 0
      rw [dzbar_two_re, ite_eq_right_iff]
      intro h
      exact (hne h).elim
    have hQ2_bar : dzbar j Q2 w = w j := by
      change dzbar j (fun z => ∑ i : Fin n, Q2Term i z) w = w j
      rw [dzbar_finset_sum Finset.univ (fun i _ => (hQ2Term_cd i).differentiable (by simp) w) j]
      have hterm : ∀ i : Fin n, dzbar j (Q2Term i) w = if i = j then w j else 0 := by
        intro i
        by_cases hi : 1 ≤ i.val ∧ i.val ≤ D.p
        · have heq : Q2Term i = fun z => (‖z i‖ : ℂ) ^ 2 := by
            funext z; simp [Q2Term, hi]
          rw [heq, dzbar_normSq_coord]
          split_ifs with hij
          · subst hij; rfl
          · rfl
        · have heq : Q2Term i = fun _ => (0 : ℂ) := by
            funext z; simp [Q2Term, hi]
          have hij : i ≠ j := by
            intro h
            subst h
            exact hi ⟨hj1, hjp⟩
          rw [heq, dzbar_const]
          simp [hij]
      simp_rw [hterm]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro hjmem
        exact (hjmem (Finset.mem_univ j)).elim
    change dzbar j (Q1 + Q2) w = w j
    rw [dzbar_add j (hQ1_cd.differentiable (by simp) w) (hQ2_cd.differentiable (by simp) w),
      hQ1_bar, hQ2_bar, zero_add]
  have hbar_R1_diff : DifferentiableAt ℝ (dzbar j (cplx D.R₁)) 0 :=
    (((D.smooth_R₁.cplx.dzbar isOpen_unitPolydisc j).contDiffAt
      (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp))
  have hR1_zero : dz k (dzbar j (cplx D.R₁)) 0 = 0 := by
    rcases le_or_gt j k with hjk | hkj
    · exact D.dz_dzbar_R₁_zero j k hj1 hjp hjk
    · have hkp : k.val ≤ D.p := by
        have := Fin.lt_def.mp hkj
        omega
      have hsym := D.dz_dzbar_R₁_zero k j hk1 hkp hkj.le
      have hR1_c2 : ContDiffAt ℝ 2 D.R₁ 0 :=
        (D.smooth_R₁.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le
          (by norm_num)
      rw [← conj_dz_dzbar hR1_c2 k j, hsym, map_zero]
  have h1 : dz k (dzbar j (cplx D.r₁)) 0 = if k = j then 1 else 0 := by
    rw [dz_congr_of_eventuallyEq hbar_eq k, hbar_Q_eq,
      dz_add k ((contDiff_coord j).differentiable (by simp) 0) hbar_R1_diff]
    simp only [dz_coord, hR1_zero, add_zero, eq_comm]
  have hr1_c2 : ContDiffAt ℝ 2 D.r₁ 0 :=
    (D.smooth_r₁.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le (by norm_num)
  have h2 : dz j (dzbar k (cplx D.r₁)) 0 = if j = k then 1 else 0 := by
    rw [← conj_dz_dzbar hr1_c2 j k, h1]
    by_cases hjk : j = k <;> simp [hjk, eq_comm]
  exact ⟨h1, h2⟩

end Helpers

/-- [c87:aux:W8-Hr1] Repaired lower bound on `Hr₁(w; t)` on `𝔻ⁿ` from boundary Levi pseudoconvexity at `0` and Taylor continuity. -/
theorem Hr1Lower {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}
    (D : LWData S K a δ P) :
    let C_H : ℝ := 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * K.C_N
    let C₅ : ℝ := 7 * C_H ^ 2
    ∀ w ∈ unitPolydisc n, ∀ t : Cn n,
      (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) -
          C₅ * ‖dReal D.r₁ w t‖ * ‖t‖ - C₅ * ‖w‖ * ‖t‖ ^ 2 ≤
        hessianDiag D.r₁ w t := by
  intro C_H C₅ w hw t
  let j₀ : Fin n := ⟨0, S.n_pos⟩
  have hstep1 : ∀ a b : Fin n, 1 ≤ a.val → a.val ≤ D.p → 1 ≤ b.val → b.val ≤ D.p →
      hessian D.r₁ 0 (Cn.e a) (Cn.e b) = if a = b then 1 else 0 := by
    intro a b ha1 hap hb1 _
    rw [hessian_e_e]
    exact (dz_dzbar_r₁_zero_of_ge_one D ha1 hap hb1).2
  have hstep2 : ∀ a b : Fin n, 1 ≤ a.val → a.val ≤ D.p → D.p + 1 ≤ b.val →
      hessian D.r₁ 0 (Cn.e a) (Cn.e b) = 0 ∧ hessian D.r₁ 0 (Cn.e b) (Cn.e a) = 0 := by
    intro a b ha1 hap hb
    have hb1 : 1 ≤ b.val := by omega
    have hne : a ≠ b := by
      intro h
      subst h
      omega
    have hne' : b ≠ a := hne.symm
    have hzz := dz_dzbar_r₁_zero_of_ge_one D ha1 hap hb1
    rw [hessian_e_e, hessian_e_e]
    exact ⟨by simpa [hne] using hzz.2, by simpa [hne'] using hzz.1⟩
  let t₀ : Cn n := t j₀ • Cn.e j₀
  let t' : Cn n := Cn.mk fun j => if 1 ≤ j.val ∧ j.val ≤ D.p then t j else 0
  let t'' : Cn n := Cn.mk fun j => if D.p + 1 ≤ j.val then t j else 0
  have ht_split : t = t₀ + (t' + t'') := by
    apply Cn.ext
    intro j
    simp only [PiLp.add_apply, t₀, PiLp.smul_apply, smul_eq_mul, Cn.e_apply, t', t'', Cn.mk]
    by_cases hj0 : j = j₀
    · subst hj0
      have h0 : ¬ (1 ≤ j₀.val ∧ j₀.val ≤ D.p) := by dsimp [j₀]; omega
      have h1 : ¬ (D.p + 1 ≤ j₀.val) := by dsimp [j₀]; omega
      simp [h0, h1]
    · have hj_pos : 1 ≤ j.val := by
        have : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
        omega
      by_cases hjp : j.val ≤ D.p
      · have h1 : ¬ (D.p + 1 ≤ j.val) := by omega
        simp [hj0, hj_pos, hjp, h1]
      · have h1 : ¬ (1 ≤ j.val ∧ j.val ≤ D.p) := fun h => hjp h.2
        have h2 : D.p + 1 ≤ j.val := by omega
        simp [hj0, h1, h2]
  have hstep3 :
      hessianDiag D.r₁ 0 (t' + t'') =
        (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
          hessianDiag D.r₁ 0 t'' := by
    have ht'_t' : hessian D.r₁ 0 t' t' =
        ∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ((‖t j‖ ^ 2 : ℝ) : ℂ) else 0 := by
      simp only [hessian, leviAt_def]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · have hta : t' a = t a := by simp [t', ha]
        rw [hta]
        rw [Finset.sum_eq_single a]
        · have he : dz a (dzbar a (cplx D.r₁)) 0 = 1 := by
            rw [← hessian_e_e, hstep1 a a ha.1 ha.2 ha.1 ha.2]
            simp
          rw [he, one_mul, hta, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro b _ hba
          by_cases hb : 1 ≤ b.val ∧ b.val ≤ D.p
          · have he : dz a (dzbar b (cplx D.r₁)) 0 = 0 := by
              rw [← hessian_e_e, hstep1 a b ha.1 ha.2 hb.1 hb.2]
              simp [hba.symm]
            simp [he]
          · have htb : t' b = 0 := by simp [t', hb]
            simp [htb]
        · intro ha_mem
          exact (ha_mem (Finset.mem_univ a)).elim
      · have hta : t' a = 0 := by simp [t', ha]
        simp [hta]
    have ht'_t'' : hessian D.r₁ 0 t' t'' = 0 := by
      simp only [hessian, leviAt_def]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases ha : 1 ≤ a.val ∧ a.val ≤ D.p
      · by_cases hb : D.p + 1 ≤ b.val
        · have he : dz a (dzbar b (cplx D.r₁)) 0 = 0 := by
            rw [← hessian_e_e]
            exact (hstep2 a b ha.1 ha.2 hb).1
          simp [he]
        · have htb : t'' b = 0 := by simp [t'', hb]
          simp [htb]
      · have hta : t' a = 0 := by simp [t', ha]
        simp [hta]
    have ht''_t' : hessian D.r₁ 0 t'' t' = 0 := by
      have hr1_c2 : ContDiffAt ℝ 2 D.r₁ 0 :=
        (D.smooth_r₁.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le
          (by norm_num)
      rw [hessian_conj_symm hr1_c2 t' t'', ht'_t'', map_zero]
    have hhex : hessian D.r₁ 0 (t' + t'') (t' + t'') =
        hessian D.r₁ 0 t' t' + hessian D.r₁ 0 t'' t'' := by
      rw [hessian_add_left, hessian_add_right, hessian_add_right, ht'_t'', ht''_t']
      ring
    unfold hessianDiag
    change (hessian D.r₁ 0 (t' + t'') (t' + t'')).re = _
    rw [hhex, Complex.add_re, ht'_t', Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 1 ≤ j.val ∧ j.val ≤ D.p
    · simp only [hj, and_self, ↓reduceIte, Complex.ofReal_re]
    · simp only [hj, ↓reduceIte, Complex.zero_re]
  have hstep4 : 0 ≤ hessianDiag D.r₁ 0 t'' := by
    let r₁' : Cn n → ℝ := fun z => D.h_ψ z * S.r (D.ψ z)
    have hr₁_eqOn : Set.EqOn D.r₁ r₁' (unitPolydisc n) := fun z hz => D.r₁_eq_mul z hz
    have hlevi := (leviTransfer S isOpen_unitPolydisc D.hol_ψ D.mapsTo_ψ
      (D.smooth_h_ψ.of_le (by norm_num)) D.h_ψ_pos).1 0 zero_mem_unitPolydisc t''
    have hr1'_zero : r₁' 0 = 0 := by
      rw [← hr₁_eqOn zero_mem_unitPolydisc, D.r₁_zero]
    have hdr1'_zero : dReal r₁' 0 t'' = 0 := by
      rw [← dReal_congr_unitPolydisc hr₁_eqOn t'', dReal_r₁_zero]
      have hnot : ¬ (D.p + 1 ≤ j₀.val) := by dsimp [j₀]; omega
      simp [t'', j₀, hnot]
    have hdiag_ge : 0 ≤ hessianDiag r₁' 0 t'' := hlevi hr1'_zero hdr1'_zero
    rwa [hessianDiag_congr_unitPolydisc hr₁_eqOn t'']
  have htaylor : ∀ {u u' : Cn n}, u ∈ unitPolydisc n → u' ∈ unitPolydisc n → ∀ s v : Cn n,
      |D.r₁ u - D.r₁ u'| ≤ C_H * ‖u - u'‖ ∧
      ‖dReal D.r₁ u v‖ ≤ C_H * ‖v‖ ∧
      ‖dReal D.r₁ u v - dReal D.r₁ u' v‖ ≤ C_H * ‖u - u'‖ * ‖v‖ ∧
      ‖hessian D.r₁ u s v‖ ≤ C_H * ‖s‖ * ‖v‖ ∧
      ‖hessian D.r₁ u s v - hessian D.r₁ u' s v‖ ≤ C_H * ‖u - u'‖ * ‖s‖ * ‖v‖ :=
    taylorBounds (D.smooth_r₁.of_le (by norm_num)) K.one_le_C_N D.wirt_r₁_le
  have ht0_norm : ‖t₀‖ = ‖t j₀‖ := by
    have hsq : ‖t₀‖ ^ 2 = ‖t j₀‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j₀]
      · simp [t₀, Cn.e]
      · intro j _ hne
        simp [t₀, Cn.e, hne]
      · intro hj
        exact (hj (Finset.mem_univ j₀)).elim
    nlinarith [norm_nonneg t₀, norm_nonneg (t j₀)]
  have ht0_le : ‖t j₀‖ ≤ ‖t‖ := by
    have hsq : ‖t j₀‖ ^ 2 ≤ ‖t‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (‖t j‖)) (Finset.mem_univ j₀)
    nlinarith [norm_nonneg (t j₀), norm_nonneg t]
  have hu_le : ‖t' + t''‖ ≤ ‖t‖ := by
    have hsq : ‖t' + t''‖ ^ 2 ≤ ‖t‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [PiLp.add_apply, t', t'', Cn.mk]
      by_cases hj1 : 1 ≤ j.val ∧ j.val ≤ D.p
      · have h2 : ¬ (D.p + 1 ≤ j.val) := by omega
        simp [hj1, h2]
      · by_cases hj2 : D.p + 1 ≤ j.val
        · simp [hj1, hj2]
        · simp [hj1, hj2]
    nlinarith [norm_nonneg (t' + t''), norm_nonneg t]
  have hCH_nonneg : 0 ≤ C_H := by
    have hC := K.C_N_pos
    dsimp [C_H]
    positivity
  have hstep5 :
      (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) -
          3 * C_H * ‖t j₀‖ * ‖t‖ ≤
        hessianDiag D.r₁ 0 t := by
    have hr1_c2 : ContDiffAt ℝ 2 D.r₁ 0 :=
      (D.smooth_r₁.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le
        (by norm_num)
    have hexp : hessianDiag D.r₁ 0 t =
        hessianDiag D.r₁ 0 t₀ + 2 * (hessian D.r₁ 0 t₀ (t' + t'')).re +
          hessianDiag D.r₁ 0 (t' + t'') := by
      have h1 : hessian D.r₁ 0 t t =
          hessian D.r₁ 0 t₀ t₀ +
            (hessian D.r₁ 0 t₀ (t' + t'') + conj (hessian D.r₁ 0 t₀ (t' + t''))) +
            hessian D.r₁ 0 (t' + t'') (t' + t'') := by
        conv_lhs => rw [ht_split]
        rw [hessian_add_left, hessian_add_right D.r₁ 0 t₀ t₀ (t' + t''),
          hessian_add_right D.r₁ 0 (t' + t'') t₀ (t' + t''),
          hessian_conj_symm hr1_c2 t₀ (t' + t'')]
        ring
      have hre : (hessian D.r₁ 0 t₀ (t' + t'') + conj (hessian D.r₁ 0 t₀ (t' + t''))).re =
          2 * (hessian D.r₁ 0 t₀ (t' + t'')).re := by
        simp [Complex.add_re, Complex.conj_re]; ring
      change (hessian D.r₁ 0 t t).re =
        (hessian D.r₁ 0 t₀ t₀).re + 2 * (hessian D.r₁ 0 t₀ (t' + t'')).re +
          (hessian D.r₁ 0 (t' + t'') (t' + t'')).re
      rw [h1, Complex.add_re, Complex.add_re, hre]
    have hb1 : - (C_H * ‖t j₀‖ * ‖t‖) ≤ hessianDiag D.r₁ 0 t₀ := by
      have htb := (htaylor zero_mem_unitPolydisc zero_mem_unitPolydisc t₀ t₀).2.2.2.1
      have hre : |hessianDiag D.r₁ 0 t₀| ≤ ‖hessian D.r₁ 0 t₀ t₀‖ :=
        Complex.abs_re_le_norm _
      have hmul : C_H * ‖t₀‖ * ‖t₀‖ ≤ C_H * ‖t j₀‖ * ‖t‖ := by
        rw [ht0_norm]
        exact mul_le_mul_of_nonneg_left ht0_le (mul_nonneg hCH_nonneg (norm_nonneg _))
      linarith [(abs_le.mp (hre.trans htb)).1]
    have hb2 : - (2 * C_H * ‖t j₀‖ * ‖t‖) ≤ 2 * (hessian D.r₁ 0 t₀ (t' + t'')).re := by
      have htb := (htaylor zero_mem_unitPolydisc zero_mem_unitPolydisc t₀ (t' + t'')).2.2.2.1
      have hre : |(hessian D.r₁ 0 t₀ (t' + t'')).re| ≤ ‖hessian D.r₁ 0 t₀ (t' + t'')‖ :=
        Complex.abs_re_le_norm _
      have hmul : C_H * ‖t₀‖ * ‖t' + t''‖ ≤ C_H * ‖t j₀‖ * ‖t‖ := by
        rw [ht0_norm]
        exact mul_le_mul_of_nonneg_left hu_le (mul_nonneg hCH_nonneg (norm_nonneg _))
      linarith [(abs_le.mp (hre.trans htb)).1]
    linarith [hexp, hstep3, hstep4, hb1, hb2]
  have hstep6 :
      ‖t j₀‖ ≤ ‖dReal D.r₁ w t‖ + C_H * ‖w‖ * ‖t‖ ∧
      hessianDiag D.r₁ 0 t - C_H * ‖w‖ * ‖t‖ ^ 2 ≤ hessianDiag D.r₁ w t := by
    have htb := htaylor hw zero_mem_unitPolydisc t t
    have hd_lip : ‖dReal D.r₁ w t - dReal D.r₁ 0 t‖ ≤ C_H * ‖w‖ * ‖t‖ := by
      simpa [sub_zero] using htb.2.2.1
    have hd_tri : ‖dReal D.r₁ 0 t‖ ≤ ‖dReal D.r₁ w t‖ + C_H * ‖w‖ * ‖t‖ := by
      calc ‖dReal D.r₁ 0 t‖
          = ‖dReal D.r₁ w t - (dReal D.r₁ w t - dReal D.r₁ 0 t)‖ := by ring_nf
        _ ≤ ‖dReal D.r₁ w t‖ + ‖dReal D.r₁ w t - dReal D.r₁ 0 t‖ := norm_sub_le _ _
        _ ≤ ‖dReal D.r₁ w t‖ + C_H * ‖w‖ * ‖t‖ := add_le_add le_rfl hd_lip
    have h1 : ‖t j₀‖ ≤ ‖dReal D.r₁ w t‖ + C_H * ‖w‖ * ‖t‖ := by
      rwa [← dReal_r₁_zero D t]
    have hh_lip : ‖hessian D.r₁ w t t - hessian D.r₁ 0 t t‖ ≤ C_H * ‖w‖ * ‖t‖ ^ 2 := by
      simpa [sub_zero, sq, mul_assoc] using htb.2.2.2.2
    have hh_re : |hessianDiag D.r₁ w t - hessianDiag D.r₁ 0 t| ≤ C_H * ‖w‖ * ‖t‖ ^ 2 := by
      have hre : |(hessian D.r₁ w t t - hessian D.r₁ 0 t t).re| ≤
          ‖hessian D.r₁ w t t - hessian D.r₁ 0 t t‖ := Complex.abs_re_le_norm _
      have hre' : |hessianDiag D.r₁ w t - hessianDiag D.r₁ 0 t| ≤
          ‖hessian D.r₁ w t t - hessian D.r₁ 0 t t‖ := by
        simpa [hessianDiag, Complex.sub_re] using hre
      exact hre'.trans hh_lip
    have h2 : hessianDiag D.r₁ 0 t - C_H * ‖w‖ * ‖t‖ ^ 2 ≤ hessianDiag D.r₁ w t := by
      linarith [(abs_le.mp hh_re).1]
    exact ⟨h1, h2⟩
  have hstep7 :
      (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) -
          C₅ * ‖dReal D.r₁ w t‖ * ‖t‖ - C₅ * ‖w‖ * ‖t‖ ^ 2 ≤
        hessianDiag D.r₁ w t := by
    have hn_rpow : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast S.one_le_n) (by norm_num)
    have hCH_ge_two : 2 ≤ C_H := by
      dsimp [C_H]
      nlinarith [K.one_le_C_N]
    have h3CH_le : 3 * C_H ≤ C₅ := by
      dsimp [C₅]
      nlinarith
    have hquad_le : 3 * C_H ^ 2 + C_H ≤ C₅ := by
      dsimp [C₅]
      nlinarith
    have hprod1 : 3 * C_H * ‖t j₀‖ * ‖t‖ ≤
        3 * C_H * ‖dReal D.r₁ w t‖ * ‖t‖ + 3 * C_H ^ 2 * ‖w‖ * ‖t‖ ^ 2 := by
      have hle : 3 * C_H * ‖t‖ * ‖t j₀‖ ≤ 3 * C_H * ‖t‖ * (‖dReal D.r₁ w t‖ + C_H * ‖w‖ * ‖t‖) :=
        mul_le_mul_of_nonneg_left hstep6.1 (mul_nonneg (by positivity) (norm_nonneg t))
      linarith
    have hterm1 : 3 * C_H * ‖dReal D.r₁ w t‖ * ‖t‖ ≤ C₅ * ‖dReal D.r₁ w t‖ * ‖t‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3CH_le (norm_nonneg _)) (norm_nonneg _)
    have hterm2 : (3 * C_H ^ 2 + C_H) * ‖w‖ * ‖t‖ ^ 2 ≤ C₅ * ‖w‖ * ‖t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hquad_le (norm_nonneg _)) (sq_nonneg _)
    linarith [hstep5, hstep6.2, hprod1, hterm1, hterm2]
  exact hstep7

end Catlin.C87.W8
