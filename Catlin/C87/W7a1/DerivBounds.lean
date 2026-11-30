import Catlin.C87.W7a1.ApproxBoundarySystem
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

private theorem cplx_two_re_eq {n : ℕ} (k : Fin n) :
    cplx (fun w : Cn n => 2 * (w k).re) = fun w : Cn n => w k + conj (w k) := by
  funext w
  apply Complex.ext
  · simp [cplx]
    ring
  · simp [cplx]

private theorem cplx_norm_sq_eq {n : ℕ} (k : Fin n) :
    cplx (fun w : Cn n => ‖w k‖ ^ 2) = fun w : Cn n => w k * conj (w k) := by
  funext w
  rw [cplx_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem contDiff_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun w : Cn n => w k) :=
  ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff

private theorem contDiff_conj_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun w : Cn n => conj (w k)) :=
  Complex.conjCLE.contDiff.comp (contDiff_coord k)

private theorem contDiff_two_re_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (cplx (fun w : Cn n => 2 * (w k).re)) := by
  rw [cplx_two_re_eq]
  exact (contDiff_coord k).add (contDiff_conj_coord k)

private theorem contDiff_norm_sq_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (cplx (fun w : Cn n => ‖w k‖ ^ 2)) := by
  rw [cplx_norm_sq_eq]
  exact (contDiff_coord k).mul (contDiff_conj_coord k)

private theorem smoothNear_coord {n : ℕ} (k : Fin n) (z : Cn n) :
    SmoothNear (fun w : Cn n => w k) z :=
  SmoothNear.of_contDiff (contDiff_coord k) z

private theorem smoothNear_conj_coord {n : ℕ} (k : Fin n) (z : Cn n) :
    SmoothNear (fun w : Cn n => conj (w k)) z :=
  (smoothNear_coord k z).conj

private theorem smoothNear_two_re_coord {n : ℕ} (k : Fin n) (z : Cn n) :
    SmoothNear (cplx (fun w : Cn n => 2 * (w k).re)) z :=
  SmoothNear.of_contDiff (contDiff_two_re_coord k) z

private theorem exists_add_single_of_ne_zero {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    ∃ (j : Fin n) (α' : Fin n → ℕ), α = α' + Pi.single j 1 := by
  have hex : ∃ j : Fin n, α j ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun i => if i = j then α i - 1 else α i, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
    omega
  · simp [Pi.add_apply, hij]

private theorem wirt_zero_fn {n : ℕ} (α β : Fin n → ℕ) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) = fun _ => 0 := by
  have h := wirtDir_const_mul (fun j : Fin n => (Cn.e j : Cn n)) α β 0 (fun _ : Cn n => (1 : ℂ))
  simpa [wirt] using h

private theorem wirt_const_eq {n : ℕ} (α β : Fin n → ℕ) (c : ℂ) (z : Cn n) :
    wirt α β (fun _ : Cn n => c) z = if α = 0 ∧ β = 0 then c else 0 := by
  by_cases hα : α = 0
  · by_cases hβ : β = 0
    · subst hα; subst hβ
      simp [wirt_zero]
    · obtain ⟨j, β', hβeq⟩ := exists_add_single_of_ne_zero hβ
      have h0 : wirt α β (fun _ : Cn n => c) z = 0 := by
        rw [hβeq, ← wirt_dzbar j α β' (SmoothNear.const c z)]
        have hdzb : dzbar j (fun _ : Cn n => c) = fun _ => 0 :=
          funext fun w => dzbarDir_const (Cn.e j) c w
        rw [hdzb, wirt_zero_fn]
      simp [hβ, h0]
  · obtain ⟨j, α', hαeq⟩ := exists_add_single_of_ne_zero hα
    have h0 : wirt α β (fun _ : Cn n => c) z = 0 := by
      rw [hαeq, ← wirt_dz j α' β (SmoothNear.const c z)]
      have hdz : dz j (fun _ : Cn n => c) = fun _ => 0 :=
        funext fun w => dzDir_const (Cn.e j) c w
      rw [hdz, wirt_zero_fn]
    simp [hα, h0]

private theorem wirt_coord_eq {n : ℕ} (α β : Fin n → ℕ) (k : Fin n) (z : Cn n) :
    wirt α β (fun w : Cn n => w k) z =
      if β = 0 then (if α = 0 then z k else if α = Pi.single k 1 then 1 else 0) else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    by_cases hα : α = 0
    · subst hα
      simp [wirt_zero]
    · obtain ⟨j, α', hαeq⟩ := exists_add_single_of_ne_zero hα
      have hw : wirt α 0 (fun w : Cn n => w k) z =
          if α' = 0 then (if k = j then (1 : ℂ) else 0) else 0 := by
        rw [hαeq, ← wirt_dz j α' 0 (smoothNear_coord k z)]
        have hdz : dz j (fun w : Cn n => w k) = fun _ => if k = j then (1 : ℂ) else 0 :=
          funext fun w => dz_coord j k w
        rw [hdz, wirt_const_eq]
        simp
      by_cases hα' : α' = 0
      · subst hα'
        simp only [zero_add] at hαeq
        by_cases hkj : k = j
        · subst hkj
          rw [hw]
          simp [hαeq]
        · have hne : (Pi.single j 1 : Fin n → ℕ) ≠ Pi.single k 1 := by
            intro hpk
            have hval := congrFun hpk k
            simp [Pi.single_eq_of_ne hkj] at hval
          rw [hw]
          simp [hαeq, hkj, hne]
      · have hne : α' + Pi.single j 1 ≠ Pi.single k 1 := by
          obtain ⟨i, α'', hi⟩ := exists_add_single_of_ne_zero hα'
          have hi0 : α' i ≠ 0 := by
            have := congrFun hi i
            simp at this
            omega
          intro hpk
          have hi_eq := congrFun hpk i
          have hj_eq := congrFun hpk j
          simp only [Pi.add_apply] at hi_eq hj_eq
          by_cases hij : i = j
          · subst hij
            by_cases hik : i = k
            · subst hik; simp at hj_eq; omega
            · simp [Pi.single_eq_of_ne hik] at hj_eq
          · by_cases hik : i = k
            · subst hik; simp [Pi.single_eq_of_ne (Ne.symm hij)] at hj_eq
            · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik] at hi_eq
              exact hi0 hi_eq
        rw [hw]
        simp [hαeq, hα', hne]
  · obtain ⟨j, β', hβeq⟩ := exists_add_single_of_ne_zero hβ
    have h0 : wirt α β (fun w : Cn n => w k) z = 0 := by
      rw [hβeq, ← wirt_dzbar j α β' (smoothNear_coord k z)]
      have hdzb : dzbar j (fun w : Cn n => w k) = fun _ => 0 :=
        funext fun w => dzbar_coord j k w
      rw [hdzb, wirt_zero_fn]
    simp [hβ, h0]

private theorem wirt_coord_eq_zero_of_beta_ne {n : ℕ} {α β : Fin n → ℕ} (hβ : β ≠ 0)
    (k : Fin n) (z : Cn n) :
    wirt α β (fun w : Cn n => w k) z = 0 := by
  simp [wirt_coord_eq, hβ]

private theorem norm_wirt_coord_le {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} (hz : z ∈ unitPolydisc n) :
    ‖wirt α β (fun w : Cn n => w k) z‖ ≤ 1 := by
  rw [wirt_coord_eq]
  split_ifs
  · exact (hz k).le
  · simp
  · simp
  · simp

private theorem wirt_conj_coord_eq_zero_of_alpha_ne {n : ℕ} {α β : Fin n → ℕ} (hα : α ≠ 0)
    (k : Fin n) (z : Cn n) :
    wirt α β (fun w : Cn n => conj (w k)) z = 0 := by
  rw [wirt_conj α β (smoothNear_coord k z), wirt_coord_eq_zero_of_beta_ne hα, map_zero]

private theorem norm_wirt_conj_coord_le {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} (hz : z ∈ unitPolydisc n) :
    ‖wirt α β (fun w : Cn n => conj (w k)) z‖ ≤ 1 := by
  rw [wirt_conj α β (smoothNear_coord k z), Complex.norm_conj]
  exact norm_wirt_coord_le β α k hz

private theorem norm_wirt_two_re_coord_le {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} (hz : z ∈ unitPolydisc n) :
    ‖wirt α β (cplx (fun w : Cn n => 2 * (w k).re)) z‖ ≤ 2 := by
  rw [cplx_two_re_eq]
  change ‖wirt α β ((fun w : Cn n => w k) + (fun w : Cn n => conj (w k))) z‖ ≤ 2
  rw [wirt_add α β (smoothNear_coord k z) (smoothNear_conj_coord k z)]
  have h1 := norm_wirt_coord_le α β k hz
  have h2 := norm_wirt_conj_coord_le α β k hz
  exact (norm_add_le _ _).trans (by linarith)

private theorem wirt_norm_sq_coord_eq {n : ℕ} (α β : Fin n → ℕ) (k : Fin n) (z : Cn n) :
    wirt α β (cplx (fun w : Cn n => ‖w k‖ ^ 2)) z =
      wirt α 0 (fun w : Cn n => w k) z * wirt 0 β (fun w : Cn n => conj (w k)) z := by
  rw [cplx_norm_sq_eq]
  change wirt α β ((fun w : Cn n => w k) * (fun w : Cn n => conj (w k))) z = _
  rw [wirt_mul α β (smoothNear_coord k z) (smoothNear_conj_coord k z)]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro ν _ hν
      rw [wirt_coord_eq_zero_of_beta_ne hν]
      ring
    · intro h0
      exact False.elim (h0 (Finset.mem_Iic.mpr fun _ => Nat.zero_le _))
  · intro μ hμ hμα
    have hsub_ne : α - μ ≠ 0 := by
      intro hsub
      have hle : μ ≤ α := Finset.mem_Iic.mp hμ
      apply hμα
      funext i
      have hi1 : μ i ≤ α i := hle i
      have hi2 : α i - μ i = 0 := congrFun hsub i
      omega
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [wirt_conj_coord_eq_zero_of_alpha_ne hsub_ne]
    ring
  · intro hα
    exact False.elim (hα (Finset.mem_Iic.mpr le_rfl))

private theorem norm_wirt_norm_sq_coord_le {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} (hz : z ∈ unitPolydisc n) :
    ‖wirt α β (cplx (fun w : Cn n => ‖w k‖ ^ 2)) z‖ ≤ 1 := by
  rw [wirt_norm_sq_coord_eq, norm_mul]
  simpa only [one_mul] using
    mul_le_mul (norm_wirt_coord_le α 0 k hz) (norm_wirt_conj_coord_le 0 β k hz)
      (norm_nonneg _) zero_le_one

private noncomputable def termSq {n : ℕ} (p : ℕ) (k : Fin n) (w : Cn n) : ℂ :=
  if 1 ≤ k.val ∧ k.val ≤ p then cplx (fun u : Cn n => ‖u k‖ ^ 2) w else 0

private theorem contDiff_termSq {n : ℕ} (p : ℕ) (k : Fin n) :
    ContDiff ℝ ∞ (termSq p k) := by
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
  · have heq : termSq p k = cplx (fun u : Cn n => ‖u k‖ ^ 2) :=
      funext fun w => by simp [termSq, hk]
    rw [heq]
    exact contDiff_norm_sq_coord k
  · have heq : termSq p k = fun _ => 0 :=
      funext fun w => by simp [termSq, hk]
    rw [heq]
    exact contDiff_const

private theorem norm_wirt_termSq_le {n : ℕ} (p : ℕ) (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} (hz : z ∈ unitPolydisc n) :
    ‖wirt α β (termSq p k) z‖ ≤ 1 := by
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
  · have heq : termSq p k = cplx (fun u : Cn n => ‖u k‖ ^ 2) :=
      funext fun w => by simp [termSq, hk]
    rw [heq]
    exact norm_wirt_norm_sq_coord_le α β k hz
  · have heq : termSq p k = fun _ => 0 :=
      funext fun w => by simp [termSq, hk]
    rw [heq, wirt_zero_fn]
    simp

/-- [c87:aux:W7a-derivative-bounds] On `𝔻ⁿ`, all Wirtinger derivatives `D^α D̄^β` of `r_1` and of
`r_k` (`p + 2 ≤ k ≤ v`) are bounded in modulus by `B_{|α+β|} = C_{|α+β|} + n + 2`. -/
theorem derivBounds {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (sys : ApproxBoundarySystem S B p v)
    (α β : Fin n → ℕ) {z : Cn n} (hz : z ∈ unitPolydisc n) :
    let Bk : ℕ → ℝ := fun k => B.C k + (n : ℝ) + 2
    ‖wirt α β (cplx sys.r1) z‖ ≤ Bk (midxAbs α + midxAbs β) ∧
    ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      ‖wirt α β (cplx (sys.rSys k)) z‖ ≤ Bk (midxAbs α + midxAbs β) := by
  let Q : Cn n → ℝ := fun w =>
    2 * (w ⟨0, S.n_pos⟩).re + ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0
  have hQ_eq : cplx Q =
      cplx (fun w : Cn n => 2 * (w ⟨0, S.n_pos⟩).re) +
        (fun w : Cn n => ∑ k : Fin n, termSq p k w) := by
    funext w
    simp only [Q, cplx, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [termSq, *]
  have hsum_smooth : SmoothNear (fun w : Cn n => ∑ k : Fin n, termSq p k w) z :=
    SmoothNear.of_contDiff (ContDiff.sum fun k _ => contDiff_termSq p k) z
  have hQ_smooth : SmoothNear (cplx Q) z := by
    rw [hQ_eq]
    exact (smoothNear_two_re_coord ⟨0, S.n_pos⟩ z).add hsum_smooth
  have hstep1 :
      ‖wirt α β (cplx Q) z‖ ≤ (n : ℝ) + 2 ∧
      ∀ k : Fin n, ‖wirt α β (cplx (fun w : Cn n => 2 * (w k).re)) z‖ ≤ (n : ℝ) + 2 := by
    refine ⟨?_, fun k => (norm_wirt_two_re_coord_le α β k hz).trans (by linarith)⟩
    rw [hQ_eq, wirt_add α β (smoothNear_two_re_coord ⟨0, S.n_pos⟩ z) hsum_smooth]
    rw [wirt_sum_on α β Finset.univ (fun k _ => (contDiff_termSq p k).contDiffOn)
      isOpen_univ (by simp) (Set.mem_univ z)]
    have h1 : ‖wirt α β (cplx (fun w : Cn n => 2 * (w ⟨0, S.n_pos⟩).re)) z‖ ≤ 2 :=
      norm_wirt_two_re_coord_le α β ⟨0, S.n_pos⟩ hz
    have h2 : ‖∑ k : Fin n, wirt α β (termSq p k) z‖ ≤ (n : ℝ) := by
      calc ‖∑ k : Fin n, wirt α β (termSq p k) z‖
          ≤ ∑ k : Fin n, ‖wirt α β (termSq p k) z‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => norm_wirt_termSq_le p α β k hz
        _ = (n : ℝ) := by simp
    exact (norm_add_le _ _).trans (by linarith)
  have hstep2 :
      ‖wirt α β (cplx sys.r1) z‖ ≤ B.C (midxAbs α + midxAbs β) + (n : ℝ) + 2 ∧
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        ‖wirt α β (cplx (sys.rSys k)) z‖ ≤ B.C (midxAbs α + midxAbs β) + (n : ℝ) + 2 := by
    refine ⟨?_, fun k hk1 hkv => ?_⟩
    · have hev : cplx sys.r1 =ᶠ[nhds z] cplx Q + cplx sys.R₁ := by
        filter_upwards [isOpen_unitPolydisc.mem_nhds hz] with w hw
        change ((sys.rSys ⟨0, S.n_pos⟩ w : ℝ) : ℂ) = (Q w : ℂ) + (sys.R₁ w : ℂ)
        rw [sys.cl_v_eq w hw]
        simp [Q]
      have hR1_smooth : SmoothNear (cplx sys.R₁) z :=
        SmoothNear.of_contDiffOn sys.cl_v_smooth.cplx isOpen_unitPolydisc hz
      rw [wirt_congr_of_eventuallyEq α β hev, wirt_add α β hQ_smooth hR1_smooth]
      have hQ := hstep1.1
      have hR1 := sys.cl_v_d α β z hz
      exact (norm_add_le _ _).trans (by linarith)
    · have hev : cplx (sys.rSys k) =ᶠ[nhds z]
          cplx (fun w : Cn n => 2 * (w k).re) + cplx (sys.Rk k) := by
        filter_upwards [isOpen_unitPolydisc.mem_nhds hz] with w hw
        change ((sys.rSys k w : ℝ) : ℂ) =
          ((2 * (w k).re : ℝ) : ℂ) + (sys.Rk k w : ℂ)
        rw [sys.cl_vi_eq k hk1 hkv w hw]
        simp
      have hRk_smooth : SmoothNear (cplx (sys.Rk k)) z :=
        SmoothNear.of_contDiffOn (sys.cl_vi_smooth k hk1 hkv).cplx isOpen_unitPolydisc hz
      rw [wirt_congr_of_eventuallyEq α β hev,
        wirt_add α β (smoothNear_two_re_coord k z) hRk_smooth]
      have hre := hstep1.2 k
      have hRk := sys.cl_vi_c k hk1 hkv α β z hz
      exact (norm_add_le _ _).trans (by linarith)
  exact hstep2

end Catlin.C87
