import Catlin.C87.W6a.GoodSet
import Catlin.Cited.AnalyticGerms

set_option autoImplicit false

open scoped Topology
open Catlin

namespace Catlin.C87.W6

private noncomputable def extractStrictMono {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ m ≥ N, P m) : ℕ → ℕ
  | 0 => Classical.choose (h 0)
  | k + 1 => Classical.choose (h (extractStrictMono h k + 1))

private theorem extractStrictMono_spec {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ m ≥ N, P m) :
    StrictMono (extractStrictMono h) ∧ ∀ k, P (extractStrictMono h k) := by
  refine ⟨strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
  · have hspec := Classical.choose_spec (h (extractStrictMono h k + 1))
    exact Nat.lt_of_succ_le hspec.1
  · cases k with
    | zero => exact (Classical.choose_spec (h 0)).2
    | succ k => exact (Classical.choose_spec (h (extractStrictMono h k + 1))).2

/-- [c87:aux:W6-exclusion] For `a` near a good parameter `a⁰` (`q ≥ 2`), all nonzero points of `V ∩ S_a` near `0` lie in the union of the directional neighbourhoods `U_{y_i}`. -/
theorem exclusion {n q : ℕ} (hq2 : 2 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) (hadm : admissibleCoords q V)
    (cd : CoverData n q V) {a₀ : Cn (Nq n q)} (ha₀ : a₀ ∈ goodSet V cd)
    {D : ℕ} {y : Fin D → ProjCn n}
    (hy_eq : projOfSet (planeSubspace a₀ : Set (Cn n)) ∩
      projOfSet (tangentCone (V.purePart q)) = Set.range y)
    {t_y : Fin D → Cn (q - 1)} {u_y : Fin D → Cn (n - q)}
    (hne_y : ∀ i : Fin D, joinTU (n := n) (q := q) (t_y i) 1 (u_y i) ≠ 0)
    (hy_mk : ∀ i : Fin D,
      ProjCn.mk (joinTU (n := n) (q := q) (t_y i) 1 (u_y i)) (hne_y i) = y i)
    {ε₁ b δ₁ : Fin D → ℝ}
    (hpos : ∀ i : Fin D, 0 < ε₁ i ∧ 0 < b i ∧ 0 < δ₁ i)
    {repV : Set (Cn n)} (hrepV : SetGerm.ofSet repV = V) :
    let U_y : Fin D → Set (Cn n) := fun i =>
      {z : Cn n |
        0 < ‖z ⟨q - 1, by omega⟩‖ ∧
        ‖z ⟨q - 1, by omega⟩‖ < δ₁ i ∧
        ‖kappaT q z - t_y i‖ < ε₁ i ∧
        ‖kappaU q z - u_y i‖ < b i}
    ∃ σ₂ ρ₂ : ℝ, 0 < σ₂ ∧ 0 < ρ₂ ∧
      ∀ a ∈ Metric.ball a₀ σ₂,
        ((repV ∩ (planeChart (by omega) a : Set (Cn n)) ∩
            Metric.ball (0 : Cn n) ρ₂) \ {(0 : Cn n)}) ⊆
          ⋃ i : Fin D, U_y i := by
  intro U_y
  let _ := hadm
  by_contra hnot
  let repVlt : Set (Cn n) := (V.lowerPart q).rep
  have hq1 : 1 ≤ q := by omega
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hq_le⟩
  -- Step 1: Negation sequence, decomposition V = V_q ⊔ V_{<q}, subsequence in one part,
  -- and unit-sphere convergence w_ν = z_ν / |z_ν| → w with |w| = 1.
  have hstep1 :
      ∃ (a : ℕ → Cn (Nq n q)) (z : ℕ → Cn n) (w : Cn n),
        Filter.Tendsto a Filter.atTop (𝓝 a₀) ∧
        Filter.Tendsto z Filter.atTop (𝓝 (0 : Cn n)) ∧
        (∀ ν, z ν ∈ (planeChart (by omega : 1 ≤ q) (a ν) : Set (Cn n))) ∧
        (∀ ν, z ν ≠ 0) ∧
        (∀ ν, z ν ∉ ⋃ i : Fin D, U_y i) ∧
        ((∀ ν, z ν ∈ cd.repVq) ∨ (∀ ν, z ν ∈ repVlt)) ∧
        ‖w‖ = 1 ∧
        Filter.Tendsto (fun ν => ((‖z ν‖⁻¹ : ℝ) : ℂ) • z ν) Filter.atTop (𝓝 w) := by
    have hseq : ∀ ν : ℕ,
        ∃ (a : Cn (Nq n q)) (z : Cn n),
          a ∈ Metric.ball a₀ (1 / ((ν : ℝ) + 1)) ∧
          z ∈ repV ∧
          z ∈ (planeChart (by omega : 1 ≤ q) a : Set (Cn n)) ∧
          z ∈ Metric.ball (0 : Cn n) (1 / ((ν : ℝ) + 1)) ∧
          z ≠ 0 ∧
          z ∉ ⋃ i : Fin D, U_y i := by
      intro ν
      by_contra hν
      apply hnot
      refine ⟨1 / ((ν : ℝ) + 1), 1 / ((ν : ℝ) + 1), by positivity, by positivity, ?_⟩
      intro a ha z hz
      by_contra hzU
      apply hν
      exact ⟨a, z, ha, hz.1.1.1, hz.1.1.2, hz.1.2, hz.2, hzU⟩
    let a₀_seq : ℕ → Cn (Nq n q) := fun ν => Classical.choose (hseq ν)
    let z₀_seq : ℕ → Cn n := fun ν => Classical.choose (Classical.choose_spec (hseq ν))
    have hspec : ∀ ν : ℕ,
        a₀_seq ν ∈ Metric.ball a₀ (1 / ((ν : ℝ) + 1)) ∧
        z₀_seq ν ∈ repV ∧
        z₀_seq ν ∈ (planeChart (by omega : 1 ≤ q) (a₀_seq ν) : Set (Cn n)) ∧
        z₀_seq ν ∈ Metric.ball (0 : Cn n) (1 / ((ν : ℝ) + 1)) ∧
        z₀_seq ν ≠ 0 ∧
        z₀_seq ν ∉ ⋃ i : Fin D, U_y i :=
      fun ν => Classical.choose_spec (Classical.choose_spec (hseq ν))
    have ha₀_lim : Filter.Tendsto a₀_seq Filter.atTop (𝓝 a₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun ν hν => ?_⟩
      have hle : (1 : ℝ) / ((ν : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hν 1)
      exact lt_trans (Metric.mem_ball.mp (hspec ν).1) (hle.trans_lt hN)
    have hz₀_lim : Filter.Tendsto z₀_seq Filter.atTop (𝓝 (0 : Cn n)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun ν hν => ?_⟩
      have hle : (1 : ℝ) / ((ν : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hν 1)
      exact lt_trans (Metric.mem_ball.mp (hspec ν).2.2.2.1) (hle.trans_lt hN)
    have hsplit : V = V.purePart q ⊔ V.lowerPart q :=
      (Cited.analyticGerms_purePart_lowerPart hV).1
    have hgerm_eq : (SetGerm.ofSet repV : SetGerm0 n) = SetGerm.ofSet (cd.repVq ∪ repVlt) := by
      rw [hrepV, SetGerm.ofSet_union, cd.germ_repVq, SetGerm.ofSet_rep, ← hsplit]
    have hev_union : ∀ᶠ ν in Filter.atTop, z₀_seq ν ∈ cd.repVq ∨ z₀_seq ν ∈ repVlt := by
      refine (hz₀_lim.eventually (SetGerm.ofSet_eq_iff.mp hgerm_eq)).mono fun ν hν => ?_
      change z₀_seq ν ∈ cd.repVq ∪ repVlt
      dsimp only at hν
      rw [← hν]
      exact (hspec ν).2.1
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_union
    have hbranch_seq :
        ∃ (φ₁ : ℕ → ℕ), StrictMono φ₁ ∧
          ((∀ k, z₀_seq (φ₁ k) ∈ cd.repVq) ∨ (∀ k, z₀_seq (φ₁ k) ∈ repVlt)) := by
      by_cases hfreq : ∀ M : ℕ, ∃ m ≥ M, z₀_seq m ∈ cd.repVq
      · exact ⟨extractStrictMono hfreq, (extractStrictMono_spec hfreq).1,
          Or.inl (extractStrictMono_spec hfreq).2⟩
      · obtain ⟨M₁, hM₁⟩ := Classical.not_forall.mp hfreq
        let M₂ : ℕ := max N₀ M₁
        refine ⟨fun k => k + M₂, fun i j hij => Nat.add_lt_add_right hij M₂, Or.inr fun k => ?_⟩
        have hgeN₀ : N₀ ≤ k + M₂ := le_trans (le_max_left N₀ M₁) (Nat.le_add_left M₂ k)
        have hgeM₁ : M₁ ≤ k + M₂ := le_trans (le_max_right N₀ M₁) (Nat.le_add_left M₂ k)
        rcases hN₀ (k + M₂) hgeN₀ with hVq | hVlt
        · exact False.elim (hM₁ ⟨k + M₂, hgeM₁, hVq⟩)
        · exact hVlt
    obtain ⟨φ₁, hφ₁_mono, hφ₁_branch⟩ := hbranch_seq
    let a₁ : ℕ → Cn (Nq n q) := a₀_seq ∘ φ₁
    let z₁ : ℕ → Cn n := z₀_seq ∘ φ₁
    let w₁ : ℕ → Cn n := fun k => ((‖z₁ k‖⁻¹ : ℝ) : ℂ) • z₁ k
    have hw₁_sphere : ∀ k, w₁ k ∈ Metric.sphere (0 : Cn n) 1 := by
      intro k
      rw [mem_sphere_zero_iff_norm]
      have hpos_norm : 0 < ‖z₁ k‖ := norm_pos_iff.mpr (hspec (φ₁ k)).2.2.2.2.1
      simp [w₁, norm_smul, inv_mul_cancel₀ hpos_norm.ne']
    obtain ⟨w, hw_sphere, ψ, hψ_mono, hw_lim⟩ :=
      (isCompact_sphere (0 : Cn n) 1).tendsto_subseq hw₁_sphere
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sphere
    refine ⟨a₁ ∘ ψ, z₁ ∘ ψ, w,
      (ha₀_lim.comp hφ₁_mono.tendsto_atTop).comp hψ_mono.tendsto_atTop,
      (hz₀_lim.comp hφ₁_mono.tendsto_atTop).comp hψ_mono.tendsto_atTop,
      fun k => (hspec (φ₁ (ψ k))).2.2.1,
      fun k => (hspec (φ₁ (ψ k))).2.2.2.2.1,
      fun k => (hspec (φ₁ (ψ k))).2.2.2.2.2,
      ?_, hw_norm, hw_lim⟩
    rcases hφ₁_branch with hVq | hVlt
    · exact Or.inl fun k => hVq (ψ k)
    · exact Or.inr fun k => hVlt (ψ k)
  obtain ⟨a, z, w, ha_lim, hz_lim, hzS, hz_ne, hz_notU, hz_branch, hw_norm, hw_lim⟩ := hstep1
  -- Step 2: w ∈ S_{a₀} (limit of linear equations of S_{a_ν}) and w ∈ C_0 V_q or w ∈ C_0 V_{<q}.
  have hstep2 :
      w ∈ (planeSubspace a₀ : Set (Cn n)) ∧
      (w ∈ tangentCone (V.purePart q) ∨ w ∈ tangentCone (V.lowerPart q)) := by
    have hwS : w ∈ (planeSubspace a₀ : Set (Cn n)) := by
      rw [SetLike.mem_coe, mem_planeSubspace_iff hq1 hq_le]
      intro i
      let w_seq : ℕ → Cn n := fun ν => ((‖z ν‖⁻¹ : ℝ) : ℂ) • z ν
      have heq_seq : ∀ ν,
          w_seq ν ⟨i.val, by omega⟩ =
            ∑ j : Fin (n + 1 - q),
              planeCoeff (a ν) i j * w_seq ν ⟨q - 1 + j.val, by omega⟩ := by
        intro ν
        have hw_mem : w_seq ν ∈ (planeChart (by omega : 1 ≤ q) (a ν) : Set (Cn n)) :=
          (planeChart (by omega : 1 ≤ q) (a ν)).subspace.smul_mem _ (hzS ν)
        exact (mem_planeChart_iff hq1 hq_le (a ν) (w_seq ν)).mp hw_mem i
      have hL_lim : Filter.Tendsto (fun ν => w_seq ν ⟨i.val, by omega⟩) Filter.atTop
          (𝓝 (w ⟨i.val, by omega⟩)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) ⟨i.val, by omega⟩).continuousAt.tendsto).comp
          hw_lim
      have hR_lim : Filter.Tendsto
          (fun ν => ∑ j : Fin (n + 1 - q),
            planeCoeff (a ν) i j * w_seq ν ⟨q - 1 + j.val, by omega⟩)
          Filter.atTop
          (𝓝 (∑ j : Fin (n + 1 - q),
            planeCoeff a₀ i j * w ⟨q - 1 + j.val, by omega⟩)) := by
        refine tendsto_finsetSum Finset.univ fun j _ => Filter.Tendsto.mul ?_ ?_
        · exact ((PiLp.continuous_apply 2 (fun _ : Fin (Nq n q) => ℂ)
            (finProdFinEquiv (i, j))).continuousAt.tendsto).comp ha_lim
        · exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ)
            ⟨q - 1 + j.val, by omega⟩).continuousAt.tendsto).comp hw_lim
      exact tendsto_nhds_unique hL_lim (hR_lim.congr fun ν => (heq_seq ν).symm)
    refine ⟨hwS, ?_⟩
    rcases hz_branch with hVq | hVlt
    · left
      rw [← cd.germ_repVq, tangentCone_ofSet]
      exact ⟨z, fun ν => ((‖z ν‖⁻¹ : ℝ) : ℂ), hVq, hz_lim, hw_lim⟩
    · right
      have hrep_lt : SetGerm.ofSet repVlt = V.lowerPart q := SetGerm.ofSet_rep (V.lowerPart q)
      rw [← hrep_lt, tangentCone_ofSet]
      exact ⟨z, fun ν => ((‖z ν‖⁻¹ : ℝ) : ℂ), hVlt, hz_lim, hw_lim⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    norm_num at hw_norm
  -- Step 3: Second case contradicts (G1); in first case [w] = y_i for some i and w_q ≠ 0 by (G2).
  have hstep3 :
      w ∈ tangentCone (V.purePart q) ∧
      ∃ i : Fin D, ProjCn.mk w hw_ne = y i ∧ w ⟨q - 1, by omega⟩ ≠ 0 := by
    have hw_Vq : w ∈ tangentCone (V.purePart q) := by
      rcases hstep2.2 with hVq | hVlt
      · exact hVq
      · exact False.elim (hw_ne (Set.mem_singleton_iff.mp (ha₀.1 ⟨hstep2.1, hVlt⟩)))
    have hy_mem : ProjCn.mk w hw_ne ∈
        projOfSet (planeSubspace a₀ : Set (Cn n)) ∩
          projOfSet (tangentCone (V.purePart q)) :=
      ⟨⟨w, hw_ne, hstep2.1, rfl⟩, ⟨w, hw_ne, hw_Vq, rfl⟩⟩
    rw [hy_eq] at hy_mem
    obtain ⟨i, hi⟩ := Set.mem_range.mp hy_mem
    have hwq_ne : w ⟨q - 1, by omega⟩ ≠ 0 := by
      intro hwq0
      apply hw_ne
      apply Set.mem_singleton_iff.mp
      apply ha₀.2.1
      refine ⟨hstep2.1, hw_Vq, ?_⟩
      simp [hcond, hwq0]
    exact ⟨hw_Vq, i, hi.symm, hwq_ne⟩
  -- Step 4: For large ν, z_{ν,q} ≠ 0, κ(z_ν) = κ(w_ν) → κ(w) = (t^i, 1, u^i), and z_{ν,q} → 0,
  -- giving z_ν ∈ U_{y_i}, contradiction.
  have hstep4 : False := by
    obtain ⟨_, i, hmk_w, hwq_ne⟩ := hstep3
    have hmk_eq : ProjCn.mk w hw_ne =
        ProjCn.mk (joinTU (n := n) (q := q) (t_y i) 1 (u_y i)) (hne_y i) :=
      hmk_w.trans (hy_mk i).symm
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk_eq
    have hα_vec : (α : ℂ) • joinTU (n := n) (q := q) (t_y i) 1 (u_y i) = w := hα
    have hα_q : w ⟨q - 1, by omega⟩ = (α : ℂ) := by
      have hq_coord := congrArg (fun v : Cn n => v ⟨q - 1, by omega⟩) hα_vec
      simpa [joinTU, hcond, PiLp.smul_apply, smul_eq_mul] using hq_coord.symm
    have hkappaT_w : kappaT q w = t_y i := by
      apply Cn.ext
      intro j
      have hj_coord := congrArg (fun v : Cn n => v ⟨j.val, by omega⟩) hα_vec
      have hwj : w ⟨j.val, by omega⟩ = (α : ℂ) * t_y i j := by
        simpa [joinTU, hcond, j.isLt, PiLp.smul_apply, smul_eq_mul] using hj_coord.symm
      rw [kappaT, dite_eq_left hcond, Cn.mk_apply, hwj, hα_q]
      exact mul_div_cancel_left₀ (t_y i j) α.ne_zero
    have hkappaU_w : kappaU q w = u_y i := by
      apply Cn.ext
      intro l
      have hl_coord := congrArg (fun v : Cn n => v ⟨q + l.val, by omega⟩) hα_vec
      have h1 : ¬ (q + l.val < q - 1) := by omega
      have h2 : ¬ (q + l.val = q - 1) := by omega
      have h3 : (⟨q + l.val - q, by omega⟩ : Fin (n - q)) = l := Fin.ext (by dsimp; omega)
      have hwl : w ⟨q + l.val, by omega⟩ = (α : ℂ) * u_y i l := by
        rw [← hl_coord, PiLp.smul_apply, smul_eq_mul, joinTU, dite_eq_left hcond, Cn.mk_apply,
          dite_eq_right h1, dite_eq_right h2, h3]
      rw [kappaU, dite_eq_left hcond, Cn.mk_apply, hwl, hα_q]
      exact mul_div_cancel_left₀ (u_y i l) α.ne_zero
    let w_seq : ℕ → Cn n := fun ν => ((‖z ν‖⁻¹ : ℝ) : ℂ) • z ν
    have hkappaT_scale : ∀ ν, kappaT q (w_seq ν) = kappaT q (z ν) := by
      intro ν
      have hc : (((‖z ν‖⁻¹ : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hz_ne ν)))
      apply Cn.ext
      intro j
      simp only [kappaT, dite_eq_left hcond, Cn.mk_apply]
      simp only [w_seq, PiLp.smul_apply, smul_eq_mul]
      exact mul_div_mul_left _ _ hc
    have hkappaU_scale : ∀ ν, kappaU q (w_seq ν) = kappaU q (z ν) := by
      intro ν
      have hc : (((‖z ν‖⁻¹ : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hz_ne ν)))
      apply Cn.ext
      intro l
      simp only [kappaU, dite_eq_left hcond, Cn.mk_apply]
      simp only [w_seq, PiLp.smul_apply, smul_eq_mul]
      exact mul_div_mul_left _ _ hc
    have hwq_lim : Filter.Tendsto (fun ν => w_seq ν ⟨q - 1, by omega⟩) Filter.atTop
        (𝓝 (w ⟨q - 1, by omega⟩)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) ⟨q - 1, by omega⟩).continuousAt.tendsto).comp
        hw_lim
    have hzq_pos_ev : ∀ᶠ ν in Filter.atTop, 0 < ‖z ν ⟨q - 1, by omega⟩‖ := by
      refine (hwq_lim.eventually (isOpen_ne.mem_nhds hwq_ne)).mono fun ν hν => ?_
      have hzq_ne : z ν ⟨q - 1, by omega⟩ ≠ 0 := by
        intro h0
        apply hν
        simp [w_seq, h0]
      exact norm_pos_iff.mpr hzq_ne
    have hzq_lt_ev : ∀ᶠ ν in Filter.atTop, ‖z ν ⟨q - 1, by omega⟩‖ < δ₁ i := by
      have hcoord : Filter.Tendsto (fun ν => z ν ⟨q - 1, by omega⟩) Filter.atTop
          (𝓝 ((0 : Cn n) ⟨q - 1, by omega⟩)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) ⟨q - 1, by omega⟩).continuousAt.tendsto).comp
          hz_lim
      have hnorm_lim : Filter.Tendsto (fun ν => ‖z ν ⟨q - 1, by omega⟩‖) Filter.atTop (𝓝 0) := by
        simpa only [PiLp.zero_apply, norm_zero] using hcoord.norm
      exact hnorm_lim.eventually (isOpen_Iio.mem_nhds (hpos i).2.2)
    have hT_cont : ContinuousAt (kappaT q) w := by
      have heq : kappaT q = WithLp.toLp 2 ∘ fun x : Cn n =>
          fun j : Fin (q - 1) => x ⟨j.val, by omega⟩ / x ⟨q - 1, by omega⟩ := by
        funext x; apply Cn.ext; intro j; simp [kappaT, hcond]
      rw [heq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (q - 1) => ℂ)).continuousAt.comp ?_
      rw [continuousAt_pi]
      intro j
      exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) ⟨j.val, by omega⟩).continuousAt.div
        (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) ⟨q - 1, by omega⟩).continuousAt hwq_ne
    have hU_cont : ContinuousAt (kappaU q) w := by
      have heq : kappaU q = WithLp.toLp 2 ∘ fun x : Cn n =>
          fun l : Fin (n - q) => x ⟨q + l.val, by omega⟩ / x ⟨q - 1, by omega⟩ := by
        funext x; apply Cn.ext; intro l; simp [kappaU, hcond]
      rw [heq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (n - q) => ℂ)).continuousAt.comp ?_
      rw [continuousAt_pi]
      intro l
      exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) ⟨q + l.val, by omega⟩).continuousAt.div
        (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) ⟨q - 1, by omega⟩).continuousAt hwq_ne
    have hT_lim : Filter.Tendsto (fun ν => kappaT q (z ν)) Filter.atTop (𝓝 (t_y i)) := by
      have h1 : Filter.Tendsto (fun ν => kappaT q (w_seq ν)) Filter.atTop (𝓝 (kappaT q w)) :=
        hT_cont.tendsto.comp hw_lim
      simpa only [hkappaT_scale, hkappaT_w] using h1
    have hU_lim : Filter.Tendsto (fun ν => kappaU q (z ν)) Filter.atTop (𝓝 (u_y i)) := by
      have h1 : Filter.Tendsto (fun ν => kappaU q (w_seq ν)) Filter.atTop (𝓝 (kappaU q w)) :=
        hU_cont.tendsto.comp hw_lim
      simpa only [hkappaU_scale, hkappaU_w] using h1
    have hT_ev : ∀ᶠ ν in Filter.atTop, ‖kappaT q (z ν) - t_y i‖ < ε₁ i := by
      refine (hT_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hpos i).1))).mono
        fun ν hν => ?_
      exact mem_ball_iff_norm.mp hν
    have hU_ev : ∀ᶠ ν in Filter.atTop, ‖kappaU q (z ν) - u_y i‖ < b i := by
      refine (hU_lim.eventually
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hpos i).2.1))).mono fun ν hν => ?_
      exact mem_ball_iff_norm.mp hν
    obtain ⟨ν, h1, h2, h3, h4⟩ :=
      (hzq_pos_ev.and (hzq_lt_ev.and (hT_ev.and hU_ev))).exists
    exact hz_notU ν (Set.mem_iUnion.mpr ⟨i, h1, h2, h3, h4⟩)
  exact hstep4

end Catlin.C87.W6
