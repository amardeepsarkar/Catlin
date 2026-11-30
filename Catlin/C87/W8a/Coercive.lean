import Catlin.C87.W8a.LWData
import Catlin.C87.W8a.TaylorBounds
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W8

section CoerciveHelpers

open scoped ContDiff ComplexConjugate

private def coerciveEmb {n d : ℕ} (hd : d ≤ n) (i : Fin d) : Fin n :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩

private theorem coerciveEmb_inj {n d : ℕ} {hd : d ≤ n} {i j : Fin d}
    (h : coerciveEmb hd i = coerciveEmb hd j) : i = j :=
  Fin.ext (congrArg (fun x : Fin n => x.val) h)

private theorem coerciveEmb_eq_iff {n d : ℕ} (hd : d ≤ n) (i j : Fin d) :
    coerciveEmb hd i = coerciveEmb hd j ↔ i = j :=
  ⟨coerciveEmb_inj, congrArg (coerciveEmb hd)⟩

private def coerciveProjE {n d : ℕ} (hd : d ≤ n) (t : Cn n) : Cn d :=
  Cn.mk fun i : Fin d => t (coerciveEmb hd i)

private noncomputable def coerciveLambda {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n}
    {δ : ℝ} {P : Set (Cn n)} (D : LWData S K a δ P) (w t : Cn n) : Cn S.d :=
  Cn.mk fun i : Fin S.d =>
    if i.val = 0 then dReal D.r₁ w t
    else if i.val ≤ D.p then t (coerciveEmb S.d_le_n i)
    else dReal (D.rk (coerciveEmb S.d_le_n i)) w t

private noncomputable def coerciveN {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n}
    {δ : ℝ} {P : Set (Cn n)} (D : LWData S K a δ P) (i j : Fin S.d) : ℂ :=
  if D.p + 1 ≤ i.val ∧ j.val < i.val then
    dz (coerciveEmb S.d_le_n j) (cplx (D.Rk (coerciveEmb S.d_le_n i))) 0
  else 0

private noncomputable def coerciveT {d : ℕ} (N : Fin d → Fin d → ℂ) (v : Cn d) : Cn d :=
  Cn.mk fun i => ∑ j : Fin d, N i j * v j

private theorem sum_emb_eq_sum_filter {n d : ℕ} (hd : d ≤ n) (g : Fin n → ℝ) :
    (∑ i : Fin d, g (coerciveEmb hd i)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < d), g j := by
  refine Finset.sum_bij (fun i _ => coerciveEmb hd i) ?_ ?_ ?_ ?_
  · intro i _
    simp [coerciveEmb, i.isLt]
  · intro _ _ _ _ h
    exact coerciveEmb_inj h
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _
    rfl

private theorem norm_coerciveProjE {n : ℕ} {S : Setting n} {t : Cn n} (ht : t ∈ S.E) :
    ‖coerciveProjE S.d_le_n t‖ = ‖t‖ := by
  have hsq : ‖coerciveProjE S.d_le_n t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ i : Fin S.d, ‖t (coerciveEmb S.d_le_n i)‖ ^ 2) = ∑ j : Fin n, ‖t j‖ ^ 2
    rw [sum_emb_eq_sum_filter S.d_le_n (fun j => ‖t j‖ ^ 2)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < S.d)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < S.d), ‖t j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hge : S.d ≤ j.val := Nat.le_of_not_lt hj.2
      rw [mem_planeE.mp ht j hge]
      simp
    rw [hzero, add_zero]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg t), hsq]

private theorem coerciveLambda_norm_sq {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n}
    {δ : ℝ} {P : Set (Cn n)} (D : LWData S K a δ P) (w t : Cn n) :
    ‖coerciveLambda D w t‖ ^ 2 =
      ‖dReal D.r₁ w t‖ ^ 2 +
        (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
        ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hsplit : ∀ i : Fin S.d,
      ‖coerciveLambda D w t i‖ ^ 2 =
        (if i.val = 0 then ‖dReal D.r₁ w t‖ ^ 2 else 0) +
        (if 1 ≤ i.val ∧ i.val ≤ D.p then ‖t (coerciveEmb S.d_le_n i)‖ ^ 2 else 0) +
        (if D.p + 1 ≤ i.val then ‖dReal (D.rk (coerciveEmb S.d_le_n i)) w t‖ ^ 2 else 0) := by
    intro i
    change ‖if i.val = 0 then dReal D.r₁ w t
        else if i.val ≤ D.p then t (coerciveEmb S.d_le_n i)
        else dReal (D.rk (coerciveEmb S.d_le_n i)) w t‖ ^ 2 = _
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hp : i.val ≤ D.p
      · have h1 : 1 ≤ i.val ∧ i.val ≤ D.p := ⟨by omega, hp⟩
        have hnot2 : ¬ (D.p + 1 ≤ i.val) := by omega
        simp [h0, hp, h1, hnot2]
      · have h2 : D.p + 1 ≤ i.val := by omega
        simp [h0, hp, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hterm1 : (∑ i : Fin S.d, if i.val = 0 then ‖dReal D.r₁ w t‖ ^ 2 else 0) =
      ‖dReal D.r₁ w t‖ ^ 2 := by
    rw [Finset.sum_eq_single ⟨0, S.one_le_d⟩]
    · simp
    · intro i _ hne
      have hne' : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hne']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hterm2 :
      (∑ i : Fin S.d,
          if 1 ≤ i.val ∧ i.val ≤ D.p then ‖t (coerciveEmb S.d_le_n i)‖ ^ 2 else 0) =
        ∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0 := by
    change (∑ i : Fin S.d,
      (fun j : Fin n => if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) (coerciveEmb S.d_le_n i)) = _
    rw [sum_emb_eq_sum_filter S.d_le_n
      (fun j => if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < S.d)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < S.d),
        (if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hpd : D.p + 1 ≤ S.d := D.p_add_one_le_d
      have hnot : ¬ (1 ≤ j.val ∧ j.val ≤ D.p) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    rw [hzero, add_zero]
  have hterm3 :
      (∑ i : Fin S.d,
          if D.p + 1 ≤ i.val then ‖dReal (D.rk (coerciveEmb S.d_le_n i)) w t‖ ^ 2 else 0) =
        ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 := by
    change (∑ i : Fin S.d,
      (fun k : Fin n => if D.p + 1 ≤ k.val then ‖dReal (D.rk k) w t‖ ^ 2 else 0)
        (coerciveEmb S.d_le_n i)) = _
    rw [sum_emb_eq_sum_filter S.d_le_n
      (fun k => if D.p + 1 ≤ k.val then ‖dReal (D.rk k) w t‖ ^ 2 else 0)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp [LWData.I, mem_indexSetI, and_comm]
  rw [hterm1, hterm2, hterm3]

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

private theorem dz_two_re {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz j (fun w : Cn n => 2 * ((w k).re : ℂ)) z = if k = j then 1 else 0 := by
  have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) =
      (fun w => w k) + (fun w => conj (w k)) :=
    funext fun w => two_re_eq_add_conj (w k)
  rw [heq, dz_add j ((contDiff_coord k).differentiable (by simp) z)
    ((contDiff_conj_coord k).differentiable (by simp) z), dz_coord, dz_conj_coord, add_zero]

private theorem dz_normSq_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz j (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) z = if k = j then conj (z k) else 0 := by
  simp_rw [norm_sq_eq_mul_conj]
  rw [dz_mul ((contDiff_coord k).differentiable (by simp) z)
    ((contDiff_conj_coord k).differentiable (by simp) z) j, dz_coord, dz_conj_coord]
  simp

private theorem dz_sum {n : ℕ} {ι : Type*} [DecidableEq ι] (j : Fin n) (s : Finset ι)
    {F : ι → Cn n → ℂ} {x : Cn n} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    dz j (fun w => ∑ i ∈ s, F i w) x = ∑ i ∈ s, dz j (F i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_diff : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun w => ∑ i ∈ s, F i w) x :=
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    change dz j (F a + fun w => ∑ i ∈ s, F i w) x = _
    rw [dz_add j ha_diff hs_diff, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private theorem dz_r₁_zero {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) (j : Fin n) :
    dz j (cplx D.r₁) 0 = if j.val = 0 then 1 else 0 := by
  let g1 : Cn n → ℂ := fun w => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ)
  let g2 : Cn n → ℂ := fun w => ∑ i : Fin n, if 1 ≤ i.val ∧ i.val ≤ D.p then (‖w i‖ : ℂ) ^ 2 else 0
  have hev : cplx D.r₁ =ᶠ[nhds (0 : Cn n)] (g1 + g2 + cplx D.R₁) := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    have hr := D.r₁_decomp w hw
    simp only [cplx_apply, Pi.add_apply, g1, g2]
    rw [hr]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
    refine congrArg (fun x => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ) + x + (D.R₁ w : ℂ)) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hg1_diff : DifferentiableAt ℝ g1 0 :=
    (contDiff_two_re ⟨0, S.n_pos⟩).differentiable (by simp) 0
  have hg2_diff : DifferentiableAt ℝ g2 0 := by
    refine DifferentiableAt.fun_sum fun i _ => ?_
    by_cases hi : 1 ≤ i.val ∧ i.val ≤ D.p
    · simp only [hi, and_self, ↓reduceIte]
      exact (contDiff_normSq_coord i).differentiable (by simp) 0
    · simp only [hi, ↓reduceIte]
      exact differentiableAt_const (0 : ℂ)
  have hR1_diff : DifferentiableAt ℝ (cplx D.R₁) 0 :=
    (D.smooth_R₁.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
      (by simp)
  rw [dz_congr_of_eventuallyEq hev j, dz_add j (hg1_diff.add hg2_diff) hR1_diff,
    dz_add j hg1_diff hg2_diff]
  have h1 : dz j g1 0 = if j.val = 0 then 1 else 0 := by
    rw [dz_two_re j ⟨0, S.n_pos⟩ 0]
    by_cases hj : j.val = 0
    · have heq : (⟨0, S.n_pos⟩ : Fin n) = j := Fin.ext hj.symm
      simp [hj, heq]
    · have hne : (⟨0, S.n_pos⟩ : Fin n) ≠ j := fun h => hj (congrArg Fin.val h).symm
      simp [hj, hne]
  have h2 : dz j g2 0 = 0 := by
    change dz j (fun w => ∑ i : Fin n, if 1 ≤ i.val ∧ i.val ≤ D.p then (‖w i‖ : ℂ) ^ 2 else 0) 0 = 0
    rw [dz_sum j Finset.univ fun i _ => by
      by_cases hi : 1 ≤ i.val ∧ i.val ≤ D.p
      · simp only [hi, and_self, ↓reduceIte]
        exact (contDiff_normSq_coord i).differentiable (by simp) 0
      · simp only [hi, ↓reduceIte]
        exact differentiableAt_const (0 : ℂ)]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : 1 ≤ i.val ∧ i.val ≤ D.p
    · simp [hi, dz_normSq_coord j i 0]
    · simp [hi]
  rw [h1, h2, D.dz_R₁_zero j, add_zero, add_zero]

private theorem dz_rk_zero {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) {k : Fin n} (hk1 : D.p + 1 ≤ k.val)
    (hk2 : k.val < S.d) (j : Fin n) :
    dz j (cplx (D.rk k)) 0 = (if k = j then 1 else 0) + dz j (cplx (D.Rk k)) 0 := by
  let g1 : Cn n → ℂ := fun w => 2 * ((w k).re : ℂ)
  have hev : cplx (D.rk k) =ᶠ[nhds (0 : Cn n)] (g1 + cplx (D.Rk k)) := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    have hr := D.rk_decomp k hk1 hk2 w hw
    simp only [cplx_apply, Pi.add_apply, g1]
    rw [hr]
    push_cast
    ring
  have hg1_diff : DifferentiableAt ℝ g1 0 :=
    (contDiff_two_re k).differentiable (by simp) 0
  have hRk_diff : DifferentiableAt ℝ (cplx (D.Rk k)) 0 :=
    ((D.smooth_Rk hk1 hk2).cplx.contDiffAt
      (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp)
  rw [dz_congr_of_eventuallyEq hev j, dz_add j hg1_diff hRk_diff, dz_two_re j k 0]

private theorem dReal_on_planeE {n : ℕ} {S : Setting n} (f : Cn n → ℝ) (w : Cn n)
    {t : Cn n} (ht : t ∈ S.E) :
    dReal f w t =
      ∑ j : Fin S.d, dz (coerciveEmb S.d_le_n j) (cplx f) w * t (coerciveEmb S.d_le_n j) := by
  rw [dReal, dAt_def]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin n => m.val < S.d)]
  have hzero : ∑ m ∈ Finset.univ.filter (fun m : Fin n => ¬ m.val < S.d),
      dz m (cplx f) w * t m = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_filter] at hm
    rw [mem_planeE.mp ht m (Nat.le_of_not_lt hm.2), mul_zero]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun j _ => coerciveEmb S.d_le_n j) ?_ ?_ ?_ ?_
  · intro j _
    simp [coerciveEmb, j.isLt]
  · intro _ _ _ _ h
    exact coerciveEmb_inj h
  · intro m hm
    rw [Finset.mem_filter] at hm
    exact ⟨⟨m.val, hm.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _
    rfl

private theorem coerciveT_add {d : ℕ} (N : Fin d → Fin d → ℂ) (u v : Cn d) :
    coerciveT N (u + v) = coerciveT N u + coerciveT N v := by
  apply Cn.ext; intro i
  simp [coerciveT, mul_add, Finset.sum_add_distrib]

private theorem coerciveT_iterate_add {d : ℕ} (N : Fin d → Fin d → ℂ) :
    ∀ (k : ℕ) (u v : Cn d),
      (coerciveT N)^[k] (u + v) = (coerciveT N)^[k] u + (coerciveT N)^[k] v
  | 0, _, _ => rfl
  | k + 1, u, v => by
    simp only [Function.iterate_succ_apply']
    rw [coerciveT_iterate_add N k u v, coerciveT_add]

private theorem coerciveT_iterate_zero_lt {d : ℕ} {N : Fin d → Fin d → ℂ}
    (hN : ∀ i j : Fin d, i ≤ j → N i j = 0) :
    ∀ (k : ℕ) (v : Cn d) (i : Fin d), i.val < k → ((coerciveT N)^[k] v) i = 0
  | 0, _, i, hi => by omega
  | k + 1, v, i, hi => by
    rw [Function.iterate_succ_apply']
    change ∑ j : Fin d, N i j * ((coerciveT N)^[k] v) j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i ≤ j
    · rw [hN i j hij, zero_mul]
    · have hlt : j.val < k := by
        have hij' : j.val < i.val := Nat.lt_of_not_le hij
        omega
      rw [coerciveT_iterate_zero_lt hN k v j hlt, mul_zero]

private theorem coerciveT_iterate_eq_zero {d : ℕ} {N : Fin d → Fin d → ℂ}
    (hN : ∀ i j : Fin d, i ≤ j → N i j = 0) (v : Cn d) :
    (coerciveT N)^[d] v = 0 := by
  apply Cn.ext; intro i
  exact coerciveT_iterate_zero_lt hN d v i i.isLt

private theorem eq_sum_coerciveT_iterate {d : ℕ} {N : Fin d → Fin d → ℂ}
    (hN : ∀ i j : Fin d, i ≤ j → N i j = 0) {x y : Cn d} (hxy : y = x + coerciveT N x) :
    x = ∑ k ∈ Finset.range d, ((-1 : ℂ) ^ k) • ((coerciveT N)^[k] y) := by
  have hterm : ∀ k : ℕ, ((-1 : ℂ) ^ k) • ((coerciveT N)^[k] y) =
      ((-1 : ℂ) ^ k) • ((coerciveT N)^[k] x) -
      ((-1 : ℂ) ^ (k + 1)) • ((coerciveT N)^[k + 1] x) := by
    intro k
    rw [hxy, coerciveT_iterate_add, smul_add, Function.iterate_succ_apply]
    have hpow : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by
      rw [pow_succ]; ring
    rw [hpow, neg_smul, sub_neg_eq_add]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun k => ((-1 : ℂ) ^ k) • ((coerciveT N)^[k] x)) d]
  simp [coerciveT_iterate_eq_zero hN x]

private theorem norm_coerciveT_le {d : ℕ} {N : Fin d → Fin d → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hN : ∀ i j : Fin d, ‖N i j‖ ≤ B) (v : Cn d) :
    ‖coerciveT N v‖ ≤ (d : ℝ) * B * ‖v‖ := by
  have hsq : ‖coerciveT N v‖ ^ 2 ≤ ((d : ℝ) * B * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hrow : ∀ i : Fin d, ‖(coerciveT N v) i‖ ^ 2 ≤ (d : ℝ) * B ^ 2 * ‖v‖ ^ 2 := by
      intro i
      change ‖∑ j : Fin d, N i j * v j‖ ^ 2 ≤ _
      have h1 : ‖∑ j : Fin d, N i j * v j‖ ≤ B * ∑ j : Fin d, ‖v j‖ := by
        calc ‖∑ j : Fin d, N i j * v j‖
            ≤ ∑ j : Fin d, ‖N i j * v j‖ := norm_sum_le _ _
          _ = ∑ j : Fin d, ‖N i j‖ * ‖v j‖ := by simp_rw [norm_mul]
          _ ≤ ∑ j : Fin d, B * ‖v j‖ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hN i j) (norm_nonneg _)
          _ = B * ∑ j : Fin d, ‖v j‖ := (Finset.mul_sum _ _ _).symm
      have hcs : (∑ j : Fin d, ‖v j‖) ^ 2 ≤ (d : ℝ) * ‖v‖ ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun j => ‖v j‖)
        simpa [PiLp.norm_sq_eq_of_L2] using h
      calc ‖∑ j : Fin d, N i j * v j‖ ^ 2
          ≤ (B * ∑ j : Fin d, ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = B ^ 2 * (∑ j : Fin d, ‖v j‖) ^ 2 := by ring
        _ ≤ B ^ 2 * ((d : ℝ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg B)
        _ = (d : ℝ) * B ^ 2 * ‖v‖ ^ 2 := by ring
    calc ∑ i : Fin d, ‖(coerciveT N v) i‖ ^ 2
        ≤ ∑ _i : Fin d, ((d : ℝ) * B ^ 2 * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (d : ℝ) * ((d : ℝ) * B ^ 2 * ‖v‖ ^ 2) := by simp
      _ = ((d : ℝ) * B * ‖v‖) ^ 2 := by ring
  have hnonneg : 0 ≤ (d : ℝ) * B * ‖v‖ := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hsq

private theorem norm_coerciveT_iterate_le {d : ℕ} {N : Fin d → Fin d → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hN : ∀ i j : Fin d, ‖N i j‖ ≤ B) (k : ℕ) (v : Cn d) :
    ‖(coerciveT N)^[k] v‖ ≤ ((d : ℝ) * B) ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖coerciveT N ((coerciveT N)^[k] v)‖
        ≤ (d : ℝ) * B * ‖(coerciveT N)^[k] v‖ := norm_coerciveT_le hB hN _
      _ ≤ (d : ℝ) * B * (((d : ℝ) * B) ^ k * ‖v‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((d : ℝ) * B) ^ (k + 1) * ‖v‖ := by ring

end CoerciveHelpers

/-- [c87:aux:W8-coercive] Uniform coercivity of `‖∂r₁(w)(t)‖² + ∑_{j=2}^{p+1} ‖t_j‖² + ∑_{k ∈ I} ‖∂r_k(w)(t)‖²` on the `d`-plane `E` for `‖w‖ ≤ w₀`. -/
theorem coercive {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}
    (D : LWData S K a δ P) :
    let C_H : ℝ := 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * K.C_N
    let C_L : ℝ := (S.d : ℝ) * (2 * (S.d : ℝ) * K.C_N) ^ (S.d - 1)
    let c₀ : ℝ := 1 / (4 * C_L ^ 2)
    let w₀ : ℝ := 1 / (2 * Real.sqrt S.d * C_H * C_L)
    ∀ w ∈ unitPolydisc n, ‖w‖ ≤ w₀ → ∀ t ∈ S.E,
      c₀ * ‖t‖ ^ 2 ≤
        ‖dReal D.r₁ w t‖ ^ 2 +
          (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
          ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 := by
  intro C_H C_L c₀ w₀
  let projE := coerciveProjE S.d_le_n
  let Λ := coerciveLambda D
  let N := coerciveN D
  let T := coerciveT N
  have hnorm_sq : ∀ w t : Cn n,
      ‖Λ w t‖ ^ 2 =
        ‖dReal D.r₁ w t‖ ^ 2 +
          (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
          ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 :=
    coerciveLambda_norm_sq D
  have step1 :
      (∀ i j : Fin S.d, i ≤ j → N i j = 0) ∧
      (∀ i j : Fin S.d, ‖N i j‖ ≤ 2 * K.C_N) ∧
      (∀ t ∈ S.E, Λ 0 t = projE t + T (projE t)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have hij' : ¬ j.val < i.val := not_lt_of_ge hij
      simp [N, coerciveN, hij']
    · intro i j
      dsimp [N, coerciveN]
      split_ifs with hij
      · have hk1 : D.p + 1 ≤ (coerciveEmb S.d_le_n i).val := hij.1
        have hk2 : (coerciveEmb S.d_le_n i).val < S.d := i.isLt
        have hne : coerciveEmb S.d_le_n i ≠ coerciveEmb S.d_le_n j := by
          intro heq
          have hv := congrArg Fin.val heq
          change i.val = j.val at hv
          omega
        have hdz := dz_rk_zero D hk1 hk2 (coerciveEmb S.d_le_n j)
        simp only [hne, ↓reduceIte, zero_add] at hdz
        rw [← hdz]
        have hle := D.norm_dz_rk_le hk1 hk2 (coerciveEmb S.d_le_n j) zero_mem_unitPolydisc
        linarith [K.C_N_pos]
      · simp only [norm_zero]
        linarith [K.C_N_pos]
    · intro t ht
      apply Cn.ext
      intro i
      change Λ 0 t i = projE t i + T (projE t) i
      by_cases h0 : i.val = 0
      · have hnot : ¬ (D.p + 1 ≤ i.val) := by omega
        have hT0 : T (projE t) i = 0 := by
          change ∑ j : Fin S.d, N i j * projE t j = 0
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [N, coerciveN, hnot]
        have hd1 : dReal D.r₁ 0 t = t ⟨0, S.n_pos⟩ := by
          rw [dReal_on_planeE D.r₁ 0 ht]
          rw [Finset.sum_eq_single ⟨0, S.one_le_d⟩]
          · simp [dz_r₁_zero, coerciveEmb]
          · intro j _ hne
            have hne' : (coerciveEmb S.d_le_n j).val ≠ 0 := by
              intro hv
              exact hne (Fin.ext hv)
            simp [dz_r₁_zero, hne']
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        have hproj : projE t i = t ⟨0, S.n_pos⟩ := by
          have heq_coord : coerciveEmb S.d_le_n i = ⟨0, S.n_pos⟩ := Fin.ext h0
          simp [projE, coerciveProjE, heq_coord]
        have hΛ0 : Λ 0 t i = dReal D.r₁ 0 t := by
          simp [Λ, coerciveLambda, h0]
        rw [hΛ0, hd1, hproj, hT0, add_zero]
      · by_cases hp : i.val ≤ D.p
        · have hnot : ¬ (D.p + 1 ≤ i.val) := by omega
          have hT0 : T (projE t) i = 0 := by
            change ∑ j : Fin S.d, N i j * projE t j = 0
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [N, coerciveN, hnot]
          have hΛ0 : Λ 0 t i = t (coerciveEmb S.d_le_n i) := by
            simp [Λ, coerciveLambda, h0, hp]
          have hproj : projE t i = t (coerciveEmb S.d_le_n i) := rfl
          rw [hΛ0, hproj, hT0, add_zero]
        · have hk1 : D.p + 1 ≤ (coerciveEmb S.d_le_n i).val := by
            change D.p + 1 ≤ i.val; omega
          have hk2 : (coerciveEmb S.d_le_n i).val < S.d := i.isLt
          have hΛ0 : Λ 0 t i = dReal (D.rk (coerciveEmb S.d_le_n i)) 0 t := by
            simp [Λ, coerciveLambda, h0, hp]
          have hproj : projE t i = t (coerciveEmb S.d_le_n i) := rfl
          have hT_eq : T (projE t) i = ∑ j : Fin S.d, N i j * t (coerciveEmb S.d_le_n j) := rfl
          rw [hΛ0, hproj, hT_eq, dReal_on_planeE (D.rk (coerciveEmb S.d_le_n i)) 0 ht]
          have hdiag : t (coerciveEmb S.d_le_n i) =
              ∑ j : Fin S.d, (if i = j then (1 : ℂ) else 0) * t (coerciveEmb S.d_le_n j) := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji
              simp [hji.symm]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          conv_rhs => rw [hdiag, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← add_mul]
          congr 1
          rw [dz_rk_zero D hk1 hk2 (coerciveEmb S.d_le_n j)]
          simp only [coerciveEmb_eq_iff S.d_le_n i j]
          congr 1
          dsimp [N, coerciveN]
          by_cases hjlt : j.val < i.val
          · have hge : D.p + 1 ≤ i.val := by omega
            simp [hge, hjlt]
          · have hij_le : coerciveEmb S.d_le_n i ≤ coerciveEmb S.d_le_n j := by
              change i.val ≤ j.val; omega
            have hnot : ¬ (D.p + 1 ≤ i.val ∧ j.val < i.val) := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
            exact D.dz_Rk_zero (coerciveEmb S.d_le_n i) (coerciveEmb S.d_le_n j) hk1 hk2 hij_le
  have step2 : ∀ t ∈ S.E, ‖t‖ ≤ C_L * ‖Λ 0 t‖ := by
    intro t ht
    obtain ⟨hN_tri, hN_bound, hΛ0⟩ := step1
    have hinv := eq_sum_coerciveT_iterate hN_tri (hΛ0 t ht)
    have hnorm_sum : ‖projE t‖ ≤
        ∑ k ∈ Finset.range S.d, (2 * (S.d : ℝ) * K.C_N) ^ k * ‖Λ 0 t‖ := by
      calc ‖projE t‖
          = ‖∑ k ∈ Finset.range S.d, ((-1 : ℂ) ^ k) • (T^[k] (Λ 0 t))‖ := by
            rw [← hinv]
        _ ≤ ∑ k ∈ Finset.range S.d, ‖((-1 : ℂ) ^ k) • (T^[k] (Λ 0 t))‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range S.d, ‖T^[k] (Λ 0 t)‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        _ ≤ ∑ k ∈ Finset.range S.d, ((S.d : ℝ) * (2 * K.C_N)) ^ k * ‖Λ 0 t‖ :=
            Finset.sum_le_sum fun k _ =>
              norm_coerciveT_iterate_le (by linarith [K.C_N_pos]) hN_bound k (Λ 0 t)
        _ = ∑ k ∈ Finset.range S.d, (2 * (S.d : ℝ) * K.C_N) ^ k * ‖Λ 0 t‖ := by
            refine Finset.sum_congr rfl fun k _ => by ring
    have hbase : 1 ≤ 2 * (S.d : ℝ) * K.C_N := by
      have hd1 : (1 : ℝ) ≤ S.d := by exact_mod_cast S.one_le_d
      have hCN1 : 1 ≤ K.C_N := K.one_le_C_N
      nlinarith
    have hgeom : (∑ k ∈ Finset.range S.d, (2 * (S.d : ℝ) * K.C_N) ^ k) ≤ C_L := by
      calc ∑ k ∈ Finset.range S.d, (2 * (S.d : ℝ) * K.C_N) ^ k
          ≤ ∑ _k ∈ Finset.range S.d, (2 * (S.d : ℝ) * K.C_N) ^ (S.d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_range] at hk
            exact pow_le_pow_right₀ hbase (by omega)
        _ = C_L := by
            simp [C_L, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← norm_coerciveProjE ht]
    calc ‖projE t‖
        ≤ ∑ k ∈ Finset.range S.d, (2 * (S.d : ℝ) * K.C_N) ^ k * ‖Λ 0 t‖ := hnorm_sum
      _ = (∑ k ∈ Finset.range S.d, (2 * (S.d : ℝ) * K.C_N) ^ k) * ‖Λ 0 t‖ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C_L * ‖Λ 0 t‖ := mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
  have step3 : ∀ w ∈ unitPolydisc n, ∀ t : Cn n,
      ‖Λ w t - Λ 0 t‖ ≤ Real.sqrt S.d * C_H * ‖w‖ * ‖t‖ := by
    intro w hw t
    have hC_H_nonneg : 0 ≤ C_H := by
      dsimp [C_H]
      have hCN : 0 ≤ K.C_N := K.C_N_pos.le
      positivity
    have hcomp : ∀ i : Fin S.d, ‖(Λ w t - Λ 0 t) i‖ ≤ C_H * ‖w‖ * ‖t‖ := by
      intro i
      change ‖Λ w t i - Λ 0 t i‖ ≤ C_H * ‖w‖ * ‖t‖
      by_cases h0 : i.val = 0
      · have htb := taylorBounds (D.smooth_r₁.of_le (by simp)) K.one_le_C_N D.wirt_r₁_le
          hw zero_mem_unitPolydisc t t
        have hsub := htb.2.2.1
        simp only [sub_zero] at hsub
        simpa [Λ, coerciveLambda, h0] using hsub
      · by_cases hp : i.val ≤ D.p
        · have hnonneg : 0 ≤ C_H * ‖w‖ * ‖t‖ := by positivity
          simpa [Λ, coerciveLambda, h0, hp] using hnonneg
        · have hk1 : D.p + 1 ≤ (coerciveEmb S.d_le_n i).val := by
            change D.p + 1 ≤ i.val; omega
          have hk2 : (coerciveEmb S.d_le_n i).val < S.d := i.isLt
          have htb := taylorBounds
            ((D.smooth_rk (coerciveEmb S.d_le_n i) hk1 hk2).of_le (by simp))
            K.one_le_C_N (D.wirt_rk_le (coerciveEmb S.d_le_n i) hk1 hk2)
            hw zero_mem_unitPolydisc t t
          have hsub := htb.2.2.1
          simp only [sub_zero] at hsub
          simpa [Λ, coerciveLambda, h0, hp] using hsub
    have hsq : ‖Λ w t - Λ 0 t‖ ^ 2 ≤ (Real.sqrt S.d * C_H * ‖w‖ * ‖t‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin S.d, ‖(Λ w t - Λ 0 t) i‖ ^ 2
          ≤ ∑ _i : Fin S.d, (C_H * ‖w‖ * ‖t‖) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
        _ = (S.d : ℝ) * (C_H * ‖w‖ * ‖t‖) ^ 2 := by simp
        _ = (Real.sqrt S.d) ^ 2 * (C_H * ‖w‖ * ‖t‖) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg S.d)]
        _ = (Real.sqrt S.d * C_H * ‖w‖ * ‖t‖) ^ 2 := by ring
    have hnonneg : 0 ≤ Real.sqrt S.d * C_H * ‖w‖ * ‖t‖ := by positivity
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hsq
  have step4 : ∀ w ∈ unitPolydisc n, ‖w‖ ≤ w₀ → ∀ t ∈ S.E,
      c₀ * ‖t‖ ^ 2 ≤ ‖Λ w t‖ ^ 2 := by
    intro w hw hwle t ht
    have hd_pos : (0 : ℝ) < S.d := by exact_mod_cast S.one_le_d
    have hsqrt_d_pos : 0 < Real.sqrt S.d := Real.sqrt_pos.mpr hd_pos
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast S.n_pos
    have hCN_pos : 0 < K.C_N := K.C_N_pos
    have hC_H_pos : 0 < C_H := by
      dsimp [C_H]
      positivity
    have hbase : 1 ≤ 2 * (S.d : ℝ) * K.C_N := by
      have hd1 : (1 : ℝ) ≤ S.d := by exact_mod_cast S.one_le_d
      have hCN1 : 1 ≤ K.C_N := K.one_le_C_N
      nlinarith
    have hC_L_pos : 0 < C_L := by
      dsimp [C_L]
      exact mul_pos hd_pos (pow_pos (lt_of_lt_of_le zero_lt_one hbase) _)
    have h2 : ‖t‖ ≤ C_L * ‖Λ 0 t‖ := step2 t ht
    have h3 : ‖Λ w t - Λ 0 t‖ ≤ Real.sqrt S.d * C_H * ‖w‖ * ‖t‖ := step3 w hw t
    have hprod_le : Real.sqrt S.d * C_H * ‖w‖ ≤ 1 / (2 * C_L) := by
      calc Real.sqrt S.d * C_H * ‖w‖
          ≤ Real.sqrt S.d * C_H * w₀ :=
            mul_le_mul_of_nonneg_left hwle (mul_nonneg hsqrt_d_pos.le hC_H_pos.le)
        _ = 1 / (2 * C_L) := by
            dsimp [w₀]
            field_simp
    have hdiff_le : ‖Λ w t - Λ 0 t‖ ≤ 1 / (2 * C_L) * ‖t‖ :=
      h3.trans (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg t))
    have htri : ‖Λ 0 t‖ ≤ ‖Λ w t‖ + ‖Λ w t - Λ 0 t‖ := by
      calc ‖Λ 0 t‖
          = ‖Λ w t - (Λ w t - Λ 0 t)‖ := by abel_nf
        _ ≤ ‖Λ w t‖ + ‖Λ w t - Λ 0 t‖ := norm_sub_le _ _
    have hlower : ‖t‖ / (2 * C_L) ≤ ‖Λ w t‖ := by
      have hinv : ‖t‖ / C_L ≤ ‖Λ 0 t‖ := (div_le_iff₀' hC_L_pos).mpr h2
      have hsub : ‖t‖ / C_L - 1 / (2 * C_L) * ‖t‖ ≤ ‖Λ w t‖ := by linarith
      have heq : ‖t‖ / C_L - 1 / (2 * C_L) * ‖t‖ = ‖t‖ / (2 * C_L) := by
        field_simp; ring
      linarith
    have hsq : (‖t‖ / (2 * C_L)) ^ 2 ≤ ‖Λ w t‖ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg t) (by positivity)) hlower 2
    calc c₀ * ‖t‖ ^ 2
        = (‖t‖ / (2 * C_L)) ^ 2 := by
          dsimp [c₀]; field_simp; ring
      _ ≤ ‖Λ w t‖ ^ 2 := hsq
  intro w hw hwle t ht
  rw [← hnorm_sq w t]
  exact step4 w hw hwle t ht

end Catlin.C87.W8
