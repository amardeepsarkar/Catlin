import Catlin.C87.W7a1.ApproxBoundarySystem
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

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

private theorem dz_dzbar_normSq_coord {n : ℕ} (l j k : Fin n) (z : Cn n) :
    dz l (dzbar j (fun w : Cn n => (‖w k‖ : ℂ) ^ 2)) z =
      if k = j ∧ k = l then 1 else 0 := by
  have heq : dzbar j (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) =
      fun w => if k = j then w k else 0 := by
    funext w
    exact dzbar_normSq_coord j k w
  rw [heq]
  by_cases hkj : k = j
  · simp [hkj]
  · simp [hkj]

private theorem wirt_zero_fn {n : ℕ} (α β : Fin n → ℕ) (x : Cn n) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) x = 0 := by
  have h := congrFun (wirt_const_mul α β (0 : ℂ) (fun _ : Cn n => (1 : ℂ))) x
  simpa using h

private theorem exists_pos_of_one_le_midxAbs {n : ℕ} {α : Fin n → ℕ} (hα : 1 ≤ midxAbs α) :
    ∃ l : Fin n, 1 ≤ α l := by
  by_contra h
  push Not at h
  have h0 : midxAbs α = 0 := Finset.sum_eq_zero fun l _ => Nat.lt_one_iff.mp (h l)
  omega

private theorem midx_eq_sub_add_single {n : ℕ} (α : Fin n → ℕ) {l : Fin n} (hl : 1 ≤ α l) :
    (fun i => if i = l then α l - 1 else α i) + Pi.single l 1 = α := by
  funext i
  by_cases hi : i = l
  · subst hi; simp; omega
  · simp [hi]

private theorem wirt_hol_two_re_zero {n : ℕ} (k : Fin n) (α : Fin n → ℕ)
    (hαk : α k = 0) (hα1 : 1 ≤ midxAbs α) (x : Cn n) :
    wirt α 0 (fun w : Cn n => 2 * ((w k).re : ℂ)) x = 0 := by
  obtain ⟨l, hl⟩ := exists_pos_of_one_le_midxAbs hα1
  have hlk : l ≠ k := by
    intro heq
    subst heq
    omega
  set α' : Fin n → ℕ := fun i => if i = l then α l - 1 else α i
  have heq : α' + Pi.single l 1 = α := midx_eq_sub_add_single α hl
  rw [← heq, ← wirt_dz l α' 0 (SmoothNear.of_contDiff (contDiff_two_re k) x)]
  have hdz : dz l (fun w : Cn n => 2 * ((w k).re : ℂ)) = fun _ => 0 := by
    funext w
    rw [dz_two_re, ite_eq_right_iff]
    intro h
    exact (hlk h.symm).elim
  rw [hdz, wirt_zero_fn]

private theorem wirt_hol_normSq_coord_zero {n : ℕ} (k : Fin n) (α : Fin n → ℕ)
    (hα1 : 1 ≤ midxAbs α) :
    wirt α 0 (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) 0 = 0 := by
  obtain ⟨l, hl⟩ := exists_pos_of_one_le_midxAbs hα1
  set α' : Fin n → ℕ := fun i => if i = l then α l - 1 else α i
  have heq : α' + Pi.single l 1 = α := midx_eq_sub_add_single α hl
  rw [← heq, ← wirt_dz l α' 0 (SmoothNear.of_contDiff (contDiff_normSq_coord k) 0)]
  by_cases hlk : l = k
  · have hdz : dz l (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) = fun w => conj (w k) := by
      funext w
      rw [dz_normSq_coord, ite_eq_left_iff]
      intro h
      exact (h hlk.symm).elim
    rw [hdz]
    by_cases hα' : 1 ≤ midxAbs α'
    · obtain ⟨m, hm⟩ := exists_pos_of_one_le_midxAbs hα'
      set α'' : Fin n → ℕ := fun i => if i = m then α' m - 1 else α' i
      have heq' : α'' + Pi.single m 1 = α' := midx_eq_sub_add_single α' hm
      rw [← heq', ← wirt_dz m α'' 0 (SmoothNear.of_contDiff (contDiff_conj_coord k) 0)]
      have hdz2 : dz m (fun w : Cn n => conj (w k)) = fun _ => 0 := by
        funext w
        exact dz_conj_coord m k w
      rw [hdz2, wirt_zero_fn]
    · have hsum : midxAbs α' = 0 := by omega
      have hfn0 : α' = 0 := funext fun i => Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
      rw [hfn0, wirt_zero]
      simp
  · have hdz : dz l (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) = fun _ => 0 := by
      funext w
      rw [dz_normSq_coord, ite_eq_right_iff]
      intro h
      exact (hlk h.symm).elim
    rw [hdz, wirt_zero_fn]

private theorem dz_dzbar_cplx_eq_conj {n : ℕ} {r : Cn n → ℝ} (hr : SmoothNear (cplx r) 0)
    (a b : Fin n) :
    dz a (dzbar b (cplx r)) 0 = conj (dz b (dzbar a (cplx r)) 0) := by
  rw [← wirt_unitMidx_left a (dzbar b (cplx r)), ← wirt_single_bar_eq]
  rw [← wirt_unitMidx_left b (dzbar a (cplx r)), ← wirt_single_bar_eq]
  rw [conj_wirt (unitMidx b) (unitMidx a) hr]
  simp [cplx]

/-- [c87:aux:W7a-jets-at-zero] Origin values and low-order Wirtinger jets of `r_1`, `r_k`, and
`a^i_1` for an approximate boundary system `ℬ_v`. -/
theorem jetsAtZero {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (sys : ApproxBoundarySystem S B p v) :
    (sys.r1 0 = 0 ∧
      dz ⟨0, S.n_pos⟩ (cplx sys.r1) 0 = 1 ∧
      ∀ j : Fin n, 1 ≤ j.val → dz j (cplx sys.r1) 0 = 0) ∧
    (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
      wirt α 0 (cplx sys.r1) 0 = 0) ∧
    (∀ j k : Fin n, 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
      dz k (dzbar j (cplx sys.r1)) 0 = if k = j then 1 else 0) ∧
    (∀ j l : Fin n, 1 ≤ j.val → j.val ≤ p → p + 1 ≤ l.val →
      dz l (dzbar j (cplx sys.r1)) 0 = 0 ∧ dz j (dzbar l (cplx sys.r1)) 0 = 0) ∧
    (∀ i : Fin n, 1 ≤ i.val → i.val < v →
      (sys.L i).coeff ⟨0, S.n_pos⟩ 0 = 0) ∧
    (∀ k l : Fin n, p + 1 ≤ k.val → k.val < v → k ≤ l →
      dz l (cplx (sys.rSys k)) 0 = if k = l then 1 else 0) := by
  let Q1 : Cn n → ℂ := fun z => 2 * ((z ⟨0, S.n_pos⟩).re : ℂ)
  let Q2Term : Fin n → Cn n → ℂ :=
    fun k z => if 1 ≤ k.val ∧ k.val ≤ p then (‖z k‖ : ℂ) ^ 2 else 0
  let Q2 : Cn n → ℂ := fun z => ∑ k : Fin n, Q2Term k z
  let Q : Cn n → ℂ := fun z => Q1 z + Q2 z
  have hQ1_cd : ContDiff ℝ ∞ Q1 := contDiff_two_re ⟨0, S.n_pos⟩
  have hQ2Term_cd : ∀ k : Fin n, ContDiff ℝ ∞ (Q2Term k) := fun k => by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · simpa [Q2Term, hk] using contDiff_normSq_coord k
    · simpa [Q2Term, hk] using contDiff_const
  have hQ2_cd : ContDiff ℝ ∞ Q2 :=
    ContDiff.sum fun k _ => hQ2Term_cd k
  have hQ_cd : ContDiff ℝ ∞ Q := hQ1_cd.add hQ2_cd
  have hR1_cd : ContDiffOn ℝ ∞ (cplx sys.R₁) (unitPolydisc n) := sys.cl_v_smooth.cplx
  have hR1_sm : SmoothNear (cplx sys.R₁) 0 :=
    SmoothNear.of_contDiffOn hR1_cd isOpen_unitPolydisc zero_mem_unitPolydisc
  have hr1_sm : SmoothNear (cplx sys.r1) 0 :=
    SmoothNear.of_contDiffOn sys.smooth_r1.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
  have hr1_eq : cplx sys.r1 =ᶠ[nhds 0] (Q + cplx sys.R₁) := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with z hz
    have hcl := sys.cl_v_eq z hz
    change ((sys.rSys ⟨0, S.n_pos⟩ z : ℝ) : ℂ) = Q z + (sys.R₁ z : ℂ)
    rw [hcl]
    simp only [Q, Q1, Q2, Q2Term]
    push_cast
    have hsum : (∑ x : Fin n, ((if 1 ≤ x.val ∧ x.val ≤ p then ‖z x‖ ^ 2 else 0 : ℝ) : ℂ)) =
        ∑ k : Fin n, (if 1 ≤ k.val ∧ k.val ≤ p then (‖z k‖ : ℂ) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p <;> simp [hk]
    rw [hsum]
  have hr1_dz_dzbar : ∀ j l : Fin n, 1 ≤ j.val → j.val ≤ p →
      dz l (dzbar j (cplx sys.r1)) 0 =
        (if l = j then 1 else 0) + dz l (dzbar j (cplx sys.R₁)) 0 := by
    intro j l hj1 hjp
    have hbar_eq : dzbar j (cplx sys.r1) =ᶠ[nhds 0] dzbar j (Q + cplx sys.R₁) :=
      dzbarDir_eventuallyEq hr1_eq (Cn.e j)
    have hbar_add : dzbar j (Q + cplx sys.R₁) =ᶠ[nhds 0] dzbar j Q + dzbar j (cplx sys.R₁) := by
      filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
      exact dzbar_add j (hQ_cd.differentiable (by simp) w)
        ((hR1_cd.contDiffAt (isOpen_unitPolydisc.mem_nhds hw)).differentiableAt (by simp))
    have hbar_Q_cd : ContDiff ℝ ∞ (dzbar j Q) :=
      contDiffOn_univ.mp ((hQ_cd.contDiffOn).dzbar isOpen_univ j)
    have hbar_R1_sm : SmoothNear (dzbar j (cplx sys.R₁)) 0 := hR1_sm.dzbar j
    have hbar_Q1_eq : dzbar j Q1 = fun _ => (0 : ℂ) := by
      funext w
      have hne : (⟨0, S.n_pos⟩ : Fin n) ≠ j := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      change dzbar j (fun z : Cn n => 2 * ((z ⟨0, S.n_pos⟩).re : ℂ)) w = 0
      rw [dzbar_two_re, ite_eq_right_iff]
      intro h
      exact (hne h).elim
    have hbar_Q_eq : dzbar j Q = dzbar j Q2 := by
      funext w
      change dzbar j (Q1 + Q2) w = dzbar j Q2 w
      rw [dzbar_add j (hQ1_cd.differentiable (by simp) w) (hQ2_cd.differentiable (by simp) w),
        hbar_Q1_eq, zero_add]
    have hbar_Q2_eq : dzbar j Q2 = fun w => ∑ m : Fin n, dzbar j (Q2Term m) w := by
      funext w
      exact dzbar_finset_sum Finset.univ
        (fun m _ => (hQ2Term_cd m).differentiable (by simp) w) j
    have hQ_val : dz l (dzbar j Q) 0 = if l = j then 1 else 0 := by
      rw [hbar_Q_eq, hbar_Q2_eq,
        dz_finset_sum Finset.univ (fun m _ =>
          ((contDiffOn_univ.mp ((hQ2Term_cd m).contDiffOn.dzbar isOpen_univ j)).differentiable
            (by simp) 0)) l]
      have hterm : ∀ m : Fin n, dz l (dzbar j (Q2Term m)) 0 =
          if m = j ∧ m = l then 1 else 0 := by
        intro m
        by_cases hm : 1 ≤ m.val ∧ m.val ≤ p
        · have heq : Q2Term m = fun w => (‖w m‖ : ℂ) ^ 2 := by
            funext w; simp [Q2Term, hm]
          rw [heq, dz_dzbar_normSq_coord]
        · have heq : Q2Term m = fun _ => (0 : ℂ) := by
            funext w; simp [Q2Term, hm]
          have hdzb : dzbar j (fun _ : Cn n => (0 : ℂ)) = fun _ => 0 := by
            funext w; exact dzbar_const j 0 w
          rw [heq, hdzb, dz_const]
          have hmj : m ≠ j := by
            intro h; subst h; exact hm ⟨hj1, hjp⟩
          simp [hmj]
      simp_rw [hterm]
      rw [Finset.sum_eq_single j]
      · simp [eq_comm]
      · intro m _ hmj
        simp [hmj]
      · intro hjmem
        exact (hjmem (Finset.mem_univ j)).elim
    rw [dz_congr_of_eventuallyEq (hbar_eq.trans hbar_add) l,
      dz_add l (hbar_Q_cd.differentiable (by simp) 0)
        (hbar_R1_sm.contDiffAt.differentiableAt (by simp)),
      hQ_val]
  -- Step 1: Items (1) and (2) from the decomposition of `r_1` in (v) and (v-a).
  have h12 :
      (sys.r1 0 = 0 ∧
        dz ⟨0, S.n_pos⟩ (cplx sys.r1) 0 = 1 ∧
        ∀ j : Fin n, 1 ≤ j.val → dz j (cplx sys.r1) 0 = 0) ∧
      (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
        wirt α 0 (cplx sys.r1) 0 = 0) := by
    have hdz_Q : ∀ j : Fin n, dz j Q 0 = if (⟨0, S.n_pos⟩ : Fin n) = j then 1 else 0 := by
      intro j
      have hQ2_dz : dz j Q2 0 = 0 := by
        change dz j (fun w => ∑ k : Fin n, Q2Term k w) 0 = 0
        rw [dz_finset_sum Finset.univ
          (fun k _ => (hQ2Term_cd k).differentiable (by simp) 0) j]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
        · have heq : Q2Term k = fun w => (‖w k‖ : ℂ) ^ 2 := by
            funext w; simp [Q2Term, hk]
          rw [heq, dz_normSq_coord]
          simp
        · have heq : Q2Term k = fun _ => (0 : ℂ) := by
            funext w; simp [Q2Term, hk]
          rw [heq, dz_const]
      change dz j (Q1 + Q2) 0 = _
      rw [dz_add j (hQ1_cd.differentiable (by simp) 0) (hQ2_cd.differentiable (by simp) 0),
        hQ2_dz, add_zero]
      exact dz_two_re j ⟨0, S.n_pos⟩ 0
    have hdz_r1 : ∀ j : Fin n, dz j (cplx sys.r1) 0 = if (⟨0, S.n_pos⟩ : Fin n) = j then 1 else 0 := by
      intro j
      rw [dz_congr_of_eventuallyEq hr1_eq j,
        dz_add j (hQ_cd.differentiable (by simp) 0) (hR1_sm.contDiffAt.differentiableAt (by simp)),
        hdz_Q j, sys.dz_R1_zero j, add_zero]
    refine ⟨⟨sys.r1_zero_eq_zero, ?_, ?_⟩, ?_⟩
    · simpa using hdz_r1 ⟨0, S.n_pos⟩
    · intro j hj1
      have hne : (⟨0, S.n_pos⟩ : Fin n) ≠ j := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      simpa [hne] using hdz_r1 j
    · intro α hα0 hα1 hαT
      rw [wirt_congr_of_eventuallyEq α 0 hr1_eq]
      rw [wirt_add_on α 0 (hQ_cd.contDiffOn) hR1_cd isOpen_unitPolydisc (by simp)
        zero_mem_unitPolydisc]
      have hQ1_wirt : wirt α 0 Q1 0 = 0 := wirt_hol_two_re_zero ⟨0, S.n_pos⟩ α hα0 hα1 0
      have hQ2_wirt : wirt α 0 Q2 0 = 0 := by
        change wirt α 0 (fun w => ∑ k : Fin n, Q2Term k w) 0 = 0
        rw [wirt_sum_on α 0 Finset.univ (fun k _ => (hQ2Term_cd k).contDiffOn)
          isOpen_unitPolydisc (by simp) zero_mem_unitPolydisc]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
        · have heq : Q2Term k = fun w => (‖w k‖ : ℂ) ^ 2 := by
            funext w; simp [Q2Term, hk]
          rw [heq]
          exact wirt_hol_normSq_coord_zero k α hα1
        · have heq : Q2Term k = fun _ => (0 : ℂ) := by
            funext w; simp [Q2Term, hk]
          rw [heq, wirt_zero_fn]
      have hQ_wirt : wirt α 0 Q 0 = 0 := by
        change wirt α 0 (Q1 + Q2) 0 = 0
        rw [wirt_add_on α 0 hQ1_cd.contDiffOn hQ2_cd.contDiffOn isOpen_unitPolydisc (by simp)
          zero_mem_unitPolydisc, hQ1_wirt, hQ2_wirt, add_zero]
      rw [hQ_wirt, sys.cl_v_a α hα0 hα1 hαT, add_zero]
  -- Step 2: Item (3) from (v-b), (v-c) with `α = e_k`, and conjugation for `k < j`.
  have h3 :
      ∀ j k : Fin n, 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
        dz k (dzbar j (cplx sys.r1)) 0 = if k = j then 1 else 0 := by
    have hR1_gt : ∀ j k : Fin n, 1 ≤ j.val → j.val ≤ p → j < k →
        dz k (dzbar j (cplx sys.R₁)) 0 = 0 := by
      intro j k hj1 hjp hjk
      have hT : midxAbs (unitMidx k) ≤ S.T - 1 := by
        have := S.two_le_T
        rw [midxAbs_unitMidx]
        omega
      have hzero : ∀ i : Fin n, i ≤ j → unitMidx k i = 0 := fun i hij =>
        unitMidx_ne (ne_of_lt (lt_of_le_of_lt hij hjk))
      have hc := sys.cl_v_c j (unitMidx k) hj1 hjp hT hzero
      simpa [wirt_unitMidx_left] using hc
    intro j k hj1 hjp hk1 hkp
    have hR1_jk : dz k (dzbar j (cplx sys.R₁)) 0 = 0 := by
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact hR1_gt j k hj1 hjp hjk
      · exact sys.cl_v_b j hj1 hjp
      · rw [dz_dzbar_cplx_eq_conj hR1_sm k j, hR1_gt k j hk1 hkp hkj, map_zero]
    rw [hr1_dz_dzbar j k hj1 hjp, hR1_jk, add_zero]
  -- Step 3: Item (4) from (v-c) with `α = e_l` and conjugation for `(r_1)_{j l̄}`.
  have h4 :
      ∀ j l : Fin n, 1 ≤ j.val → j.val ≤ p → p + 1 ≤ l.val →
        dz l (dzbar j (cplx sys.r1)) 0 = 0 ∧ dz j (dzbar l (cplx sys.r1)) 0 = 0 := by
    intro j l hj1 hjp hlp
    have hjl : j < l := by change j.val < l.val; omega
    have h1 : dz l (dzbar j (cplx sys.r1)) 0 = 0 := by
      have hT : midxAbs (unitMidx l) ≤ S.T - 1 := by
        have := S.two_le_T
        rw [midxAbs_unitMidx]
        omega
      have hzero : ∀ i : Fin n, i ≤ j → unitMidx l i = 0 := fun i hij =>
        unitMidx_ne (ne_of_lt (lt_of_le_of_lt hij hjl))
      have hR1_jl : dz l (dzbar j (cplx sys.R₁)) 0 = 0 := by
        simpa [wirt_unitMidx_left] using sys.cl_v_c j (unitMidx l) hj1 hjp hT hzero
      have hlj : l ≠ j := ne_of_gt hjl
      rw [hr1_dz_dzbar j l hj1 hjp, hR1_jl, add_zero]
      simp [hlj]
    refine ⟨h1, ?_⟩
    rw [dz_dzbar_cplx_eq_conj hr1_sm j l, h1, map_zero]
  -- Step 4: Item (5) from `L_i r_1 ≡ 0` in (ix) evaluated at `0` together with item (1).
  have h5 :
      ∀ i : Fin n, 1 ≤ i.val → i.val < v →
        (sys.L i).coeff ⟨0, S.n_pos⟩ 0 = 0 := by
    intro i hi1 hiv
    have hlt : (⟨0, S.n_pos⟩ : Fin n) < i := hi1
    have happ := sys.cl_ix_tang i ⟨0, S.n_pos⟩ hi1 hiv (Or.inl rfl) hlt 0 zero_mem_unitPolydisc
    change (sys.L i).apply (cplx sys.r1) 0 = 0 at happ
    rw [VField.apply_def] at happ
    rw [Finset.sum_eq_single ⟨0, S.n_pos⟩] at happ
    · rw [h12.1.2.1, mul_one] at happ
      exact happ
    · intro l _ hl0
      have hl1 : 1 ≤ l.val := by
        have hne : l.val ≠ 0 := fun h => hl0 (Fin.ext h)
        omega
      rw [h12.1.2.2 l hl1, mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  -- Step 5: Item (6) from `r_k = 2 Re z_k + R_k` in (vi), (vi-b), and (vi-a) with `α = e_l`.
  have h6 :
      ∀ k l : Fin n, p + 1 ≤ k.val → k.val < v → k ≤ l →
        dz l (cplx (sys.rSys k)) 0 = if k = l then 1 else 0 := by
    intro k l hk1 hkv hkl
    have hRk_cd : ContDiffOn ℝ ∞ (cplx (sys.Rk k)) (unitPolydisc n) :=
      (sys.cl_vi_smooth k hk1 hkv).cplx
    have hRk_sm : SmoothNear (cplx (sys.Rk k)) 0 :=
      SmoothNear.of_contDiffOn hRk_cd isOpen_unitPolydisc zero_mem_unitPolydisc
    have hrk_eq : cplx (sys.rSys k) =ᶠ[nhds 0]
        (fun w : Cn n => 2 * ((w k).re : ℂ)) + cplx (sys.Rk k) := by
      filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
      have hcl := sys.cl_vi_eq k hk1 hkv w hw
      change ((sys.rSys k w : ℝ) : ℂ) = 2 * ((w k).re : ℂ) + (sys.Rk k w : ℂ)
      rw [hcl]
      push_cast
      rfl
    have hRk_dz : dz l (cplx (sys.Rk k)) 0 = 0 := by
      rcases eq_or_lt_of_le hkl with rfl | hkl_lt
      · exact sys.cl_vi_b k hk1 hkv
      · have h1 : 1 ≤ midxAbs (unitMidx l) := by simp
        have hT : midxAbs (unitMidx l) ≤ S.T := by
          rw [midxAbs_unitMidx]
          exact S.one_le_T
        have hzero : ∀ i : Fin n, i ≤ k → unitMidx l i = 0 := fun i hik =>
          unitMidx_ne (ne_of_lt (lt_of_le_of_lt hik hkl_lt))
        have hc := sys.cl_vi_a k hk1 hkv (unitMidx l) h1 hT hzero
        simpa [wirt_unitMidx_left] using hc
    rw [dz_congr_of_eventuallyEq hrk_eq l,
      dz_add l ((contDiff_two_re k).differentiable (by simp) 0)
        (hRk_sm.contDiffAt.differentiableAt (by simp)),
      dz_two_re l k 0, hRk_dz, add_zero]
  exact ⟨h12.1, h12.2, h3, h4, h5, h6⟩

end Catlin.C87
