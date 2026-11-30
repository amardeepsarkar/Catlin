import Catlin.C87.W6a.Setting
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.CauchyEstimates

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87.W6

private def idxToMidx {q : ℕ} : ∀ {k : ℕ}, (Fin k → Fin q) → (Fin q → ℕ)
  | 0, _ => 0
  | _ + 1, idx => idxToMidx (Fin.tail idx) + Pi.single (idx 0) 1

private theorem midxAbs_idxToMidx {q : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin q), midxAbs (idxToMidx idx) = k
  | 0, _ => midxAbs_zero
  | _ + 1, idx => by
    simp only [idxToMidx, midxAbs_add_single, midxAbs_idxToMidx (Fin.tail idx)]

private theorem multilinear_expand_cn {q d k : ℕ}
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin k => Cn q) (Cn d))
    (v : Fin k → Cn q) :
    M v =
      ∑ idx : Fin k → Fin q,
        (∏ l : Fin k, v l (idx l)) • M (fun l => Cn.e (idx l)) := by
  have hv : v = fun l => ∑ i : Fin q, (v l i) • (Cn.e i : Cn q) :=
    funext fun l => Cn.eq_sum_smul_e (v l)
  conv_lhs => rw [hv]
  change M.toMultilinearMap (fun l => ∑ i : Fin q, (v l i) • (Cn.e i : Cn q)) = _
  rw [M.toMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  exact M.toMultilinearMap.map_smul_univ (fun l => v l (idx l)) (fun l => Cn.e (idx l))

private theorem iteratedFDeriv_cnBasis_eq_wirt {q d : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {H : Cn q → Cn d} (hH : DifferentiableOn ℂ H U) :
    ∀ (k : ℕ) (idx : Fin k → Fin q), ∀ x ∈ U,
      iteratedFDeriv ℂ k H x (fun l => Cn.e (idx l)) =
        Cn.mk fun s => wirt (idxToMidx idx) 0 (fun y => H y s) x
  | 0, idx, x, _ => by
    apply Cn.ext
    intro s
    rw [iteratedFDeriv_zero_apply]
    change H x s = wirt 0 0 (fun y => H y s) x
    rw [wirt_zero]
  | k + 1, idx, x, hx => by
    have hHx : ContDiffAt ℂ (k + 1 : ℕ) H x :=
      (hH.contDiffOn_complex hU (by simp)).contDiffAt (hU.mem_nhds hx)
    have hdf : DifferentiableAt ℂ (iteratedFDeriv ℂ k H) x :=
      hHx.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    have hstep := hdf.iteratedFDeriv_succ_apply_left'
      (m := fun l : Fin (k + 1) => (Cn.e (idx l) : Cn q))
    have htail : Fin.tail (fun l : Fin (k + 1) => (Cn.e (idx l) : Cn q)) =
        fun l : Fin k => (Cn.e (Fin.tail idx l) : Cn q) := rfl
    rw [htail] at hstep
    rw [hstep]
    let G : Cn q → Cn d :=
      fun y => Cn.mk fun s => wirt (idxToMidx (Fin.tail idx)) 0 (fun z => H z s) y
    have hev : (fun y => iteratedFDeriv ℂ k H y (fun l => Cn.e (Fin.tail idx l))) =ᶠ[nhds x] G := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact iteratedFDeriv_cnBasis_eq_wirt hU hH k (Fin.tail idx) y hy
    rw [hev.fderiv_eq]
    have hHs : ∀ s : Fin d, DifferentiableOn ℂ (fun z => H z s) U := fun s z hz =>
      (differentiableAt_complex_cn_iff.mp (hH.differentiableAt (hU.mem_nhds hz)) s).differentiableWithinAt
    have hGs : ∀ s : Fin d, DifferentiableOn ℂ (fun y => G y s) U := fun s =>
      differentiableOn_wirt_holomorphic hU (hHs s) (idxToMidx (Fin.tail idx))
    have hG_at : DifferentiableAt ℂ G x :=
      differentiableAt_complex_cn_iff.mpr fun s => (hGs s).differentiableAt (hU.mem_nhds hx)
    apply Cn.ext
    intro s
    rw [fderiv_complex_coord hG_at (Cn.e (idx 0)) s]
    change dz (idx 0) (wirt (idxToMidx (Fin.tail idx)) 0 (fun z => H z s)) x =
      wirt (idxToMidx (Fin.tail idx) + Pi.single (idx 0) 1) 0 (fun z => H z s) x
    exact dz_wirt (idx 0) ((hHs s).contDiffOn_real hU (by simp)) hU hx

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hga

private theorem prod_rpow_eq_rpow_sum {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, ρ ^ f i) = ρ ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.rpow_add hρ, ih]

private theorem sum_partSize_eq {m : ℕ} (p : OrderedFinpartition m) :
    (∑ l : Fin p.length, p.partSize l) = m := by
  simpa using Fintype.card_congr p.equivSigma

private def partIdx {N : ℕ} (j : Fin N) (c : OrderedFinpartition (j.val + 1))
    (l : Fin c.length) : Fin N :=
  ⟨c.partSize l - 1, by
    have hpos := c.partSize_pos l
    have hle := c.partSize_le l
    have hj := j.isLt
    omega⟩

private noncomputable def chainTermConst (q N : ℕ) (A : ℝ) (C : Fin N → ℝ)
    (j : Fin N) (c : OrderedFinpartition (j.val + 1)) : ℝ :=
  ∑ _idx : Fin c.length → Fin q,
    max A 0 * ∏ l : Fin c.length, max (C (partIdx j c l)) 0

private noncomputable def chainConst (q N : ℕ) (A : ℝ) (C : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, ∑ c : OrderedFinpartition (j.val + 1), chainTermConst q N A C j c

private theorem chainTermConst_nonneg (q N : ℕ) (A : ℝ) (C : Fin N → ℝ)
    (j : Fin N) (c : OrderedFinpartition (j.val + 1)) :
    0 ≤ chainTermConst q N A C j c :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun _ _ => le_max_right _ _)

/-- [c87:aux:W6-chain] Holomorphic Faà di Bruno estimate: jet bounds on `H` and derivative bounds on `γ` imply `|(H ∘ γ)^{(j)}(0)| ≤ C' ρ^{N - j + θ'}` for `1 ≤ j ≤ N`, with `C'` depending only on `(A, C_1, …, C_N, q, N)`. -/
theorem chain (q N : ℕ) (A : ℝ) (C : Fin N → ℝ) :
    ∃ C' : ℝ,
      ∀ {d : ℕ} {ρ c : ℝ} (θ' : ℝ), 0 < ρ → 0 < c →
        ∀ (H : Cn q → Cn d) (γ : ℂ → Cn q),
          DifferentiableOn ℂ H (Metric.ball (0 : Cn q) ρ) →
          H 0 = 0 →
          (∀ α : Fin q → ℕ, midxAbs α ≤ N →
            ‖Cn.mk fun l => wirt α 0 (fun x => H x l) 0‖ ≤
              A * ρ ^ ((N : ℝ) - (midxAbs α : ℝ) + θ')) →
          DifferentiableOn ℂ γ (disc (c * ρ)) →
          Set.MapsTo γ (disc (c * ρ)) (Metric.ball (0 : Cn q) ρ) →
          γ 0 = 0 →
          (∀ j : Fin N,
            ‖iteratedDeriv (j.val + 1) γ 0‖ ≤ C j * ρ ^ (1 - ((j.val + 1 : ℕ) : ℤ))) →
          ∀ j : Fin N,
            ‖iteratedDeriv (j.val + 1) (H ∘ γ) 0‖ ≤
              C' * ρ ^ ((N : ℝ) - ((j.val + 1 : ℕ) : ℝ) + θ') := by
  refine ⟨chainConst q N A C, ?_⟩
  intro d ρ c θ' hρ hc H γ hH _hH0 hH_jet hγ _hmaps hγ0 hγ_jet j
  -- Step 1: Expand (H ∘ γ)^{(j+1)}(0) via Faà di Bruno and multilinear Wirtinger coordinates.
  have step1 :
      iteratedDeriv (j.val + 1) (H ∘ γ) 0 =
        ∑ p : OrderedFinpartition (j.val + 1),
          ∑ idx : Fin p.length → Fin q,
            (∏ l : Fin p.length, iteratedDeriv (p.partSize l) γ 0 (idx l)) •
              (Cn.mk fun s => wirt (idxToMidx idx) 0 (fun x => H x s) 0) := by
    have h0_ball : (0 : Cn q) ∈ Metric.ball (0 : Cn q) ρ := Metric.mem_ball_self hρ
    have h0_disc : (0 : ℂ) ∈ disc (c * ρ) := Metric.mem_ball_self (mul_pos hc hρ)
    have hH_cd : ContDiffAt ℂ (j.val + 1 : ℕ) H (γ 0) := by
      rw [hγ0]
      exact (hH.contDiffOn_complex Metric.isOpen_ball (by simp)).contDiffAt
        (Metric.isOpen_ball.mem_nhds h0_ball)
    have hγ_cd : ContDiffAt ℂ (j.val + 1 : ℕ) γ 0 :=
      (hγ.contDiffOn (isOpen_disc (c * ρ))).contDiffAt
        ((isOpen_disc (c * ρ)).mem_nhds h0_disc)
    rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hH_cd hγ_cd le_rfl, hγ0]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [multilinear_expand_cn]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [iteratedFDeriv_cnBasis_eq_wirt Metric.isOpen_ball hH p.length idx 0 h0_ball]
  -- Step 2: Bound each term using the jet estimates on H and γ and ∑_l (1 - j_l) = |α| - (j + 1).
  have step2 :
      ∀ (p : OrderedFinpartition (j.val + 1)) (idx : Fin p.length → Fin q),
        ‖(∏ l : Fin p.length, iteratedDeriv (p.partSize l) γ 0 (idx l)) •
            (Cn.mk fun s => wirt (idxToMidx idx) 0 (fun x => H x s) 0)‖ ≤
          (max A 0 * ∏ l : Fin p.length, max (C (partIdx j p l)) 0) *
            ρ ^ ((N : ℝ) - ((j.val + 1 : ℕ) : ℝ) + θ') := by
    intro p idx
    rw [norm_smul, norm_prod]
    have hα_abs : midxAbs (idxToMidx idx) = p.length := midxAbs_idxToMidx idx
    have hα_le : midxAbs (idxToMidx idx) ≤ N := by
      rw [hα_abs]
      have h1 := p.length_le
      have h2 := j.isLt
      omega
    have hH_bound :
        ‖Cn.mk fun s => wirt (idxToMidx idx) 0 (fun x => H x s) 0‖ ≤
          max A 0 * ρ ^ ((N : ℝ) - (p.length : ℝ) + θ') := by
      have h1 := hH_jet (idxToMidx idx) hα_le
      rw [hα_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left A 0) (Real.rpow_nonneg hρ.le _))
    have hγ_factor : ∀ l : Fin p.length,
        ‖iteratedDeriv (p.partSize l) γ 0 (idx l)‖ ≤
          max (C (partIdx j p l)) 0 * ρ ^ ((1 : ℝ) - (p.partSize l : ℝ)) := by
      intro l
      have hpart_eq : (partIdx j p l).val + 1 = p.partSize l := by
        dsimp [partIdx]
        have := p.partSize_pos l
        omega
      have hcoord : ‖iteratedDeriv (p.partSize l) γ 0 (idx l)‖ ≤
          ‖iteratedDeriv (p.partSize l) γ 0‖ :=
        PiLp.norm_apply_le (iteratedDeriv (p.partSize l) γ 0) (idx l)
      have hjet := hγ_jet (partIdx j p l)
      rw [hpart_eq] at hjet
      have hpow : ρ ^ (1 - ((p.partSize l : ℕ) : ℤ)) = ρ ^ ((1 : ℝ) - (p.partSize l : ℝ)) := by
        rw [← Real.rpow_intCast]
        congr 1
        push_cast
        ring
      rw [hpow] at hjet
      exact (hcoord.trans hjet).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρ.le _))
    have hγ_prod :
        (∏ l : Fin p.length, ‖iteratedDeriv (p.partSize l) γ 0 (idx l)‖) ≤
          (∏ l : Fin p.length, max (C (partIdx j p l)) 0) *
            ρ ^ ((p.length : ℝ) - ((j.val + 1 : ℕ) : ℝ)) := by
      calc ∏ l : Fin p.length, ‖iteratedDeriv (p.partSize l) γ 0 (idx l)‖
          ≤ ∏ l : Fin p.length,
              (max (C (partIdx j p l)) 0 * ρ ^ ((1 : ℝ) - (p.partSize l : ℝ))) :=
            prod_le_prod_nonneg Finset.univ (fun _ _ => norm_nonneg _) fun l _ => hγ_factor l
        _ = (∏ l : Fin p.length, max (C (partIdx j p l)) 0) *
              (∏ l : Fin p.length, ρ ^ ((1 : ℝ) - (p.partSize l : ℝ))) :=
            Finset.prod_mul_distrib
        _ = (∏ l : Fin p.length, max (C (partIdx j p l)) 0) *
              ρ ^ (∑ l : Fin p.length, ((1 : ℝ) - (p.partSize l : ℝ))) := by
            rw [prod_rpow_eq_rpow_sum hρ]
        _ = (∏ l : Fin p.length, max (C (partIdx j p l)) 0) *
              ρ ^ ((p.length : ℝ) - ((j.val + 1 : ℕ) : ℝ)) := by
            congr 2
            have hsum_nat : (∑ l : Fin p.length, (p.partSize l : ℝ)) = ((j.val + 1 : ℕ) : ℝ) := by
              exact_mod_cast sum_partSize_eq p
            simp [Finset.sum_sub_distrib, hsum_nat]
    calc (∏ l : Fin p.length, ‖iteratedDeriv (p.partSize l) γ 0 (idx l)‖) *
            ‖Cn.mk fun s => wirt (idxToMidx idx) 0 (fun x => H x s) 0‖
        ≤ ((∏ l : Fin p.length, max (C (partIdx j p l)) 0) *
              ρ ^ ((p.length : ℝ) - ((j.val + 1 : ℕ) : ℝ))) *
            (max A 0 * ρ ^ ((N : ℝ) - (p.length : ℝ) + θ')) :=
          mul_le_mul hγ_prod hH_bound (norm_nonneg _)
            (mul_nonneg (Finset.prod_nonneg fun _ _ => le_max_right _ _) (Real.rpow_nonneg hρ.le _))
      _ = (max A 0 * ∏ l : Fin p.length, max (C (partIdx j p l)) 0) *
            (ρ ^ ((p.length : ℝ) - ((j.val + 1 : ℕ) : ℝ)) *
              ρ ^ ((N : ℝ) - (p.length : ℝ) + θ')) := by
          ring
      _ = (max A 0 * ∏ l : Fin p.length, max (C (partIdx j p l)) 0) *
            ρ ^ ((N : ℝ) - ((j.val + 1 : ℕ) : ℝ) + θ') := by
          rw [← Real.rpow_add hρ]
          congr 2
          ring
  rw [step1]
  calc ‖∑ p : OrderedFinpartition (j.val + 1),
          ∑ idx : Fin p.length → Fin q,
            (∏ l : Fin p.length, iteratedDeriv (p.partSize l) γ 0 (idx l)) •
              (Cn.mk fun s => wirt (idxToMidx idx) 0 (fun x => H x s) 0)‖
      ≤ ∑ p : OrderedFinpartition (j.val + 1),
          ‖∑ idx : Fin p.length → Fin q,
            (∏ l : Fin p.length, iteratedDeriv (p.partSize l) γ 0 (idx l)) •
              (Cn.mk fun s => wirt (idxToMidx idx) 0 (fun x => H x s) 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p : OrderedFinpartition (j.val + 1),
          ∑ idx : Fin p.length → Fin q,
            ‖(∏ l : Fin p.length, iteratedDeriv (p.partSize l) γ 0 (idx l)) •
                (Cn.mk fun s => wirt (idxToMidx idx) 0 (fun x => H x s) 0)‖ :=
        Finset.sum_le_sum fun p _ => norm_sum_le _ _
    _ ≤ ∑ p : OrderedFinpartition (j.val + 1),
          ∑ _idx : Fin p.length → Fin q,
            (max A 0 * ∏ l : Fin p.length, max (C (partIdx j p l)) 0) *
              ρ ^ ((N : ℝ) - ((j.val + 1 : ℕ) : ℝ) + θ') :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun idx _ => step2 p idx
    _ = (∑ p : OrderedFinpartition (j.val + 1), chainTermConst q N A C j p) *
          ρ ^ ((N : ℝ) - ((j.val + 1 : ℕ) : ℝ) + θ') := by
        simp only [chainTermConst, Finset.sum_mul]
    _ ≤ chainConst q N A C * ρ ^ ((N : ℝ) - ((j.val + 1 : ℕ) : ℝ) + θ') := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hρ.le _)
        exact Finset.single_le_sum
          (f := fun j' => ∑ p : OrderedFinpartition (j'.val + 1), chainTermConst q N A C j' p)
          (fun j' _ => Finset.sum_nonneg fun p _ => chainTermConst_nonneg q N A C j' p)
          (Finset.mem_univ j)

end Catlin.C87.W6
