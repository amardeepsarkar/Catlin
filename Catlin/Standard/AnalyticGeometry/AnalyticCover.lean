import Mathlib
import Catlin.C87.W6a.GoodSet
import Catlin.Standard.Holomorphic.AnalyticZeroSets

/-!
# Catlin.Standard.AnalyticGeometry.AnalyticCover

Supporting infrastructure for `found:analytic-cover` (`Catlin.Cited.analyticCover`) and its
downstream users (`c87:def:W6-good-set`, `Catlin.C87.W6.CoverData`, `c87:aux:W6-sheets`,
`c87:prop:3.1`):

1. **Coordinate & Polydisc Infrastructure (`projFirst`, `projRest`, `combineCoords`, `polydisc`,
   `cylinderSet`):**
   - Left/right inverse identities `projFirst_combineCoords` and `projRest_combineCoords` for
     `q ≤ n`, injectivity of `combineCoords`, and Euclidean norm decomposition
     `‖z‖^2 = ‖projFirst q z‖^2 + ‖projRest q z‖^2`.
   - `combineCoordsLeftCLM` / `combineCoordsRightCLM`, holomorphy of graph embeddings
     `u ↦ combineCoords u (g u)`, convexity/connectedness of polydiscs, open/dense/connected
     nonvanishing locus `{w' ∈ polydisc r' | d w' ≠ 0}`, and `cylinderSet` containment in balls.
2. **Analytic Sets, Closedness & Germs:**
   - Relative closedness `isAnalyticSet_isClosed_subtype` and `isAnalyticSet_closure_inter` from
     `IsAnalyticSet`.
   - Germ-level isolation `V ⊓ SetGerm.ofSet L_q = SetGerm.ofSet {0}` from local isolation or
     cone estimates, and equivalence of `IsProperMap` across `{z ∈ repV | projFirst q z ∈ U'}`
     and `repV`.
3. **Derivations from Local Graph Decomposition:**
   - Pairwise disjointness of distinct holomorphic sheet graphs.
   - `IsEvenlyCovered` with discrete fiber `Fin μ`, `IsCoveringMap` on `V_reg → U'_reg`, fiber
     equivalences `≃ Fin μ` and cardinality `Nat.card = μ`, and restriction `IsCoveringMap` to
     arbitrary subsets `B ⊆ U'_reg` (for `c87:aux:W6-sheets` Step 2).
   - Local single-sheet graph neighborhoods, `IsComplexManifoldAt q V_reg z` and
     `IsComplexManifoldAt q repV z`, and explicit holomorphic inverse charts for `projFirst q`
     (local biholomorphism of complex manifolds, serving `c87:aux:W6-sheets` Step 5).
   - Surjectivity `projFirst q '' repV = polydisc r'` from `IsProperMap` + density + `1 ≤ μ`.
4. **Complete `q = n` Proof (`analyticCover_eq_n`):**
   - Unconditional `0`-`sorry` proof of the trivial boundary case `q = n` (`1 ≤ n`, `V = (ℂⁿ, 0)`,
     `π = id`, `μ = 1`, `d = 1`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6

namespace Catlin.Standard.AnalyticGeometry.AnalyticCover

/-! ### 1. Coordinate projections, `combineCoords`, polydiscs, and cylinders -/

section CoordsAndPolydiscs

@[simp] theorem projFirst_combineCoords {n q : ℕ} (hqn : q ≤ n) (u : Cn q) (v : Cn (n - q)) :
    projFirst q (combineCoords u v) = u := by
  apply Cn.ext
  intro i
  have hin : i.val < n := lt_of_lt_of_le i.isLt hqn
  simp [projFirst, combineCoords, hin]

@[simp] theorem projRest_combineCoords {n q : ℕ} (u : Cn q) (v : Cn (n - q)) :
    projRest q (combineCoords u v) = v := by
  apply Cn.ext
  intro j
  simp [projRest, combineCoords]

theorem combineCoords_injective {n q : ℕ} (hqn : q ≤ n) :
    Function.Injective (fun p : Cn q × Cn (n - q) => combineCoords p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  have h1 := congrArg (projFirst q) heq
  have h2 := congrArg (projRest q) heq
  rw [projFirst_combineCoords hqn, projFirst_combineCoords hqn] at h1
  rw [projRest_combineCoords, projRest_combineCoords] at h2
  exact Prod.ext h1 h2

theorem combineCoords_eq_iff {n q : ℕ} (hqn : q ≤ n) {u₁ u₂ : Cn q} {v₁ v₂ : Cn (n - q)} :
    combineCoords u₁ v₁ = combineCoords u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have hp := combineCoords_injective hqn
      (show (fun p : Cn q × Cn (n - q) => combineCoords p.1 p.2) (u₁, v₁) =
        (fun p : Cn q × Cn (n - q) => combineCoords p.1 p.2) (u₂, v₂) from h)
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp] theorem projFirst_self {n : ℕ} (z : Cn n) : projFirst n z = z := by
  apply Cn.ext
  intro i
  change (if h : i.val < n then z ⟨i.val, h⟩ else 0) = z i
  split_ifs with h
  · rfl
  · exact (h i.isLt).elim

theorem norm_sq_eq_projFirst_add_projRest {n q : ℕ} (hqn : q ≤ n) (z : Cn n) :
    ‖z‖ ^ 2 = ‖projFirst q z‖ ^ 2 + ‖projRest q z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hsplit : (∑ k : Fin n, ‖z k‖ ^ 2) =
      (∑ i : Fin q, ‖z ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩‖ ^ 2) +
        ∑ j : Fin (n - q), ‖z ⟨q + j.val, by omega⟩‖ ^ 2 := by
    let e : Fin q ⊕ Fin (n - q) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hqn))
    rw [← Fintype.sum_equiv e (fun idx => ‖z (e idx)‖ ^ 2) (fun k => ‖z k‖ ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
    · have hi : e (Sum.inl i) = ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩ := Fin.ext (by simp [e])
      rw [hi]
    · have hj : e (Sum.inr j) = ⟨q + j.val, by omega⟩ := Fin.ext (by simp [e])
      rw [hj]
  rw [hsplit]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < n := lt_of_lt_of_le i.isLt hqn
  change ‖z ⟨i.val, hi⟩‖ ^ 2 = ‖if h : i.val < n then z ⟨i.val, h⟩ else 0‖ ^ 2
  simp [hi]

theorem norm_projFirst_le {n q : ℕ} (hqn : q ≤ n) (z : Cn n) :
    ‖projFirst q z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_projFirst_add_projRest hqn z]
  linarith [sq_nonneg ‖projRest q z‖]

theorem norm_projRest_le {n q : ℕ} (hqn : q ≤ n) (z : Cn n) :
    ‖projRest q z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_projFirst_add_projRest hqn z]
  linarith [sq_nonneg ‖projFirst q z‖]

/-- Continuous `ℂ`-linear inclusion of the first `q` coordinates `u ↦ combineCoords u 0`. -/
noncomputable def combineCoordsLeftCLM (n q : ℕ) : Cn q →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => combineCoords u 0
      map_add' := fun u₁ u₂ => by
        apply Cn.ext; intro k
        simp only [combineCoords, PiLp.add_apply, Cn.mk_apply, PiLp.zero_apply]
        split_ifs <;> simp
      map_smul' := fun c u => by
        apply Cn.ext; intro k
        simp only [combineCoords, PiLp.smul_apply, smul_eq_mul, Cn.mk_apply, PiLp.zero_apply,
          RingHom.id_apply]
        split_ifs <;> simp }

/-- Continuous `ℂ`-linear inclusion of the last `n - q` coordinates `v ↦ combineCoords 0 v`. -/
noncomputable def combineCoordsRightCLM (n q : ℕ) : Cn (n - q) →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => combineCoords 0 v
      map_add' := fun v₁ v₂ => by
        apply Cn.ext; intro k
        simp only [combineCoords, PiLp.add_apply, Cn.mk_apply, PiLp.zero_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        apply Cn.ext; intro k
        simp only [combineCoords, PiLp.smul_apply, smul_eq_mul, Cn.mk_apply, PiLp.zero_apply,
          RingHom.id_apply]
        split_ifs <;> simp }

theorem combineCoords_eq_left_add_right {n q : ℕ} (u : Cn q) (v : Cn (n - q)) :
    combineCoords u v = combineCoordsLeftCLM n q u + combineCoordsRightCLM n q v := by
  apply Cn.ext
  intro k
  change combineCoords u v k = combineCoords u 0 k + combineCoords 0 v k
  simp only [combineCoords, Cn.mk_apply, PiLp.zero_apply]
  split_ifs <;> simp

theorem continuous_combineCoords {n q : ℕ} :
    Continuous (fun p : Cn q × Cn (n - q) => combineCoords p.1 p.2) := by
  have heq : (fun p : Cn q × Cn (n - q) => combineCoords p.1 p.2) =
      fun p => combineCoordsLeftCLM n q p.1 + combineCoordsRightCLM n q p.2 := by
    funext p; exact combineCoords_eq_left_add_right p.1 p.2
  rw [heq]
  exact ((combineCoordsLeftCLM n q).continuous.comp continuous_fst).add
    ((combineCoordsRightCLM n q).continuous.comp continuous_snd)

theorem differentiableOn_combineCoords {n q : ℕ} {N : Set (Cn q)} {g : Cn q → Cn (n - q)}
    (hg : DifferentiableOn ℂ g N) :
    DifferentiableOn ℂ (fun u => combineCoords u (g u)) N := by
  have heq : (fun u => combineCoords u (g u)) =
      fun u => combineCoordsLeftCLM n q u + combineCoordsRightCLM n q (g u) := by
    funext u; exact combineCoords_eq_left_add_right u (g u)
  rw [heq]
  exact (combineCoordsLeftCLM n q).differentiable.differentiableOn.add
    ((combineCoordsRightCLM n q).differentiable.comp_differentiableOn hg)

theorem cylinderSet_eq_polydisc_of_eq {n : ℕ} (r' : Fin n → ℝ) (r'' : Fin (n - n) → ℝ) :
    cylinderSet (polydisc r') (polydisc r'') = polydisc r' := by
  ext z
  simp only [cylinderSet, Set.mem_ofPred_eq, projFirst_self, and_iff_left_iff_imp]
  intro _ j
  exact Fin.elim0 (Fin.cast (Nat.sub_self n) j)

theorem cylinderSet_polydisc_subset_ball {n q : ℕ} (hqn : q ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    let r : ℝ := ρ / (2 * (n + 1 : ℝ))
    cylinderSet (polydisc (fun _ : Fin q => r)) (polydisc (fun _ : Fin (n - q) => r)) ⊆
      Metric.ball (0 : Cn n) ρ := by
  intro r z hz
  rw [Metric.mem_ball, dist_zero_right]
  have hr_pos : 0 < r := by positivity
  have h1 : ‖projFirst q z‖ ^ 2 ≤ (q : ℝ) * r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin q, ‖projFirst q z i‖ ^ 2
        ≤ ∑ _i : Fin q, r ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : ‖projFirst q z i‖ < r := hz.1 i
          nlinarith [norm_nonneg (projFirst q z i)]
      _ = (q : ℝ) * r ^ 2 := by simp
  have h2 : ‖projRest q z‖ ^ 2 ≤ ((n - q : ℕ) : ℝ) * r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ j : Fin (n - q), ‖projRest q z j‖ ^ 2
        ≤ ∑ _j : Fin (n - q), r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : ‖projRest q z j‖ < r := hz.2 j
          nlinarith [norm_nonneg (projRest q z j)]
      _ = ((n - q : ℕ) : ℝ) * r ^ 2 := by simp
  have hsq : ‖z‖ ^ 2 < ρ ^ 2 := by
    rw [norm_sq_eq_projFirst_add_projRest hqn z]
    have hqn_real : (q : ℝ) + ((n - q : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hqn
    calc
      ‖projFirst q z‖ ^ 2 + ‖projRest q z‖ ^ 2
        ≤ (q : ℝ) * r ^ 2 + ((n - q : ℕ) : ℝ) * r ^ 2 := add_le_add h1 h2
      _ = (n : ℝ) * r ^ 2 := by rw [← add_mul, hqn_real]
      _ < 4 * ((n : ℝ) + 1) ^ 2 * r ^ 2 := by
          have hn1 : (n : ℝ) < 4 * ((n : ℝ) + 1) ^ 2 := by
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith
          exact mul_lt_mul_of_pos_right hn1 (sq_pos_of_pos hr_pos)
      _ = ρ ^ 2 := by
          dsimp only [r]
          have hden : (n : ℝ) + 1 ≠ 0 := by positivity
          have hpow : (2 * ((n : ℝ) + 1)) ^ 2 = 4 * ((n : ℝ) + 1) ^ 2 := by ring
          rw [div_pow, hpow]
          field_simp [hden]
  exact (sq_lt_sq₀ (norm_nonneg z) hρ.le).mp hsq

theorem convex_polydisc {m : ℕ} (r : Fin m → ℝ) : Convex ℝ (polydisc r) := by
  have heq : polydisc r = ⋂ i : Fin m, {w : Cn m | ‖w i‖ < r i} := by
    ext w; simp [polydisc]
  rw [heq]
  refine convex_iInter fun i => ?_
  intro x hx y hy a b ha hb hab
  change ‖(a • x + b • y) i‖ < r i
  have hcoord : (a • x + b • y) i = a • x i + b • y i := by
    simp [PiLp.add_apply, PiLp.smul_apply]
  rw [hcoord]
  have hnorm_a : ‖(a : ℝ) • x i‖ = a * ‖x i‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha]
  have hnorm_b : ‖(b : ℝ) • y i‖ = b * ‖y i‖ := by
    rw [norm_smul, Real.norm_of_nonneg hb]
  calc
    ‖a • x i + b • y i‖ ≤ ‖a • x i‖ + ‖b • y i‖ := norm_add_le _ _
    _ = a * ‖x i‖ + b * ‖y i‖ := by rw [hnorm_a, hnorm_b]
    _ < a * r i + b * r i := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy
      · have h1 : a * ‖x i‖ < a * r i := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * ‖y i‖ ≤ b * r i := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
        linarith
    _ = r i := by rw [← add_mul, hab, one_mul]

theorem isConnected_polydisc {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 < r i) :
    IsConnected (polydisc r) :=
  ⟨⟨0, zero_mem_polydisc hr⟩, (convex_polydisc r).isPreconnected⟩

theorem polydisc_nonvanishing_open_dense_connected {q : ℕ} {r' : Fin q → ℝ}
    (hr' : ∀ i, 0 < r' i) {d : Cn q → ℂ} (hd : DifferentiableOn ℂ d (polydisc r'))
    (hne : ∃ w' ∈ polydisc r', d w' ≠ 0) :
    let U'_reg : Set (Cn q) := {w' ∈ polydisc r' | d w' ≠ 0}
    IsOpen U'_reg ∧ polydisc r' ⊆ closure U'_reg ∧ IsConnected U'_reg :=
  Catlin.Standard.Holomorphic.holomorphic_zero_set_compl_open_dense_connected
    (isOpen_polydisc r') (isConnected_polydisc hr') hd hne

end CoordsAndPolydiscs

/-! ### 2. Analytic sets, relative closedness, and germs -/

section AnalyticClosedAndGerms

theorem isAnalyticSet_isClosed_subtype {n : ℕ} {U X : Set (Cn n)} (hAna : IsAnalyticSet U X) :
    IsClosed ({x : U | x.1 ∈ X} : Set U) := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨p, hpU⟩ hpNot
  obtain ⟨W, hWo, hpW, hWU, k, f, hf, hXW⟩ := hAna.2.2 p hpU
  have hnotall : ¬ ∀ i, f i p = 0 := by
    intro hall
    have hpX : p ∈ X ∩ W := by rw [hXW]; exact ⟨hpW, hall⟩
    exact hpNot hpX.1
  obtain ⟨i, hfi_ne⟩ := Classical.not_forall.mp hnotall
  let V_amb : Set (Cn n) := {z ∈ W | f i z ≠ 0}
  have hV_amb_open : IsOpen V_amb :=
    (hf i).continuousOn.isOpen_inter_preimage hWo isOpen_ne
  refine ⟨Subtype.val ⁻¹' V_amb, ?_, hV_amb_open.preimage continuous_subtype_val, ⟨hpW, hfi_ne⟩⟩
  rintro ⟨z, _⟩ ⟨hzW, hfz_ne⟩ hzX
  have hzXW : z ∈ X ∩ W := ⟨hzX, hzW⟩
  rw [hXW] at hzXW
  exact hfz_ne (hzXW.2 i)

theorem isAnalyticSet_closure_inter {n : ℕ} {U X : Set (Cn n)} (hAna : IsAnalyticSet U X) :
    closure X ∩ U = X := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzcl, hzU⟩
    by_contra hzX
    obtain ⟨W, hWo, hzW, _, k, f, hf, hXW⟩ := hAna.2.2 z hzU
    have hnotall : ¬ ∀ i, f i z = 0 := by
      intro hall
      have hzXW : z ∈ X ∩ W := by rw [hXW]; exact ⟨hzW, hall⟩
      exact hzX hzXW.1
    obtain ⟨i, hfi_ne⟩ := Classical.not_forall.mp hnotall
    have hV_open : IsOpen {w ∈ W | f i w ≠ 0} :=
      (hf i).continuousOn.isOpen_inter_preimage hWo isOpen_ne
    obtain ⟨w, ⟨hwW, hfw_ne⟩, hwX⟩ := mem_closure_iff.mp hzcl _ hV_open ⟨hzW, hfi_ne⟩
    have hm : w ∈ X ∩ W := ⟨hwX, hwW⟩
    rw [hXW] at hm
    exact hfw_ne (hm.2 i)
  · exact Set.subset_inter subset_closure hAna.2.1

theorem isolated_zero_inter_lq_of_nhd {n q : ℕ} {V : SetGerm0 n} {S : Set (Cn n)}
    (hS : SetGerm.ofSet S = V) {W₀ : Set (Cn n)} (hW₀o : IsOpen W₀) (h0W₀ : (0 : Cn n) ∈ W₀)
    (hIso : S ∩ (coordKernelLq n q : Set (Cn n)) ∩ W₀ = {(0 : Cn n)}) :
    V ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)} := by
  rw [← hS, ← SetGerm.ofSet_inter, SetGerm.ofSet_eq_iff_nhd]
  refine ⟨W₀, hW₀o, h0W₀, ?_⟩
  rw [hIso]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨h, h ▸ h0W₀⟩, fun h => h.1⟩

theorem isolated_zero_inter_lq_of_coneBound {n q : ℕ} {V : SetGerm0 n}
    {S : Set (Cn n)} (hS : SetGerm.ofSet S = V) (h0S : (0 : Cn n) ∈ S)
    {ρ C : ℝ} (hρ : 0 < ρ)
    (hEst : ∀ z ∈ S ∩ Metric.ball (0 : Cn n) ρ, ‖projRest q z‖ ≤ C * ‖projFirst q z‖) :
    V ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)} := by
  refine isolated_zero_inter_lq_of_nhd hS Metric.isOpen_ball (Metric.mem_ball_self hρ) ?_
  ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hzS, hzL⟩, hzB⟩
    have hpf : projFirst q z = 0 := by simpa [coordKernelLq] using hzL
    have hpr_le := hEst z ⟨hzS, hzB⟩
    rw [hpf, norm_zero, mul_zero] at hpr_le
    have hpr : projRest q z = 0 := norm_eq_zero.mp (le_antisymm hpr_le (norm_nonneg _))
    rw [← combineCoords_proj (q := q) z, hpf, hpr]
    apply Cn.ext; intro k
    simp [combineCoords]
  · rintro rfl
    exact ⟨⟨h0S, (coordKernelLq n q).zero_mem⟩, Metric.mem_ball_self hρ⟩

theorem isProperMap_rep_iff {n q : ℕ} {r' : Fin q → ℝ} {r'' : Fin (n - q) → ℝ}
    {repV : Set (Cn n)} (hsub : repV ⊆ cylinderSet (polydisc r') (polydisc r'')) :
    IsProperMap
        (fun x : {z ∈ repV | projFirst q z ∈ polydisc r'} =>
          (⟨projFirst q x.1, x.2.2⟩ : polydisc r')) ↔
      IsProperMap
        (fun x : repV => (⟨projFirst q x.1, (hsub x.2).1⟩ : polydisc r')) := by
  let e : repV ≃ₜ {z ∈ repV | projFirst q z ∈ polydisc r'} :=
    { toFun := fun x => ⟨x.1, x.2, (hsub x.2).1⟩
      invFun := fun x => ⟨x.1, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  constructor
  · intro h
    exact h.comp e.isProperMap
  · intro h
    exact h.comp e.symm.isProperMap

end AnalyticClosedAndGerms


/-! ### 3. Consequences of local graph decomposition -/

section LocalGraphsConsequences

theorem localGraphs_pairwiseDisjoint {n q μ : ℕ} (hqn : q ≤ n)
    {N : Set (Cn q)} {g : Fin μ → Cn q → Cn (n - q)}
    (hinj : ∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) :
    Pairwise (fun l₁ l₂ : Fin μ =>
      Disjoint
        {z : Cn n | ∃ u ∈ N, combineCoords u (g l₁ u) = z}
        {z : Cn n | ∃ u ∈ N, combineCoords u (g l₂ u) = z}) := by
  intro l₁ l₂ hne
  rw [Set.disjoint_left]
  rintro z ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
  have heq_coords := (combineCoords_eq_iff hqn).mp hEq.symm
  rcases heq_coords with ⟨hu_eq, hg_eq⟩
  subst hu_eq
  exact hinj l₁ l₂ hne u₁ hu₁ hg_eq

theorem localGraphs_isEvenlyCovered {n q μ : ℕ} (hqn : q ≤ n)
    {U' : Set (Cn q)} {U'' : Set (Cn (n - q))}
    (_hU'o : IsOpen U') (_hU''o : IsOpen U'')
    {repV : Set (Cn n)} (hrep_sub : repV ⊆ cylinderSet U' U'')
    {d : Cn q → ℂ} (_hd_cont : ContinuousOn d U')
    (hGraphs :
      ∀ w' ∈ U', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ U' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, ContinuousOn (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV ∩ cylinderSet N U'' =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) :
    let U'_reg : Set (Cn q) := {w' ∈ U' | d w' ≠ 0}
    let V_reg : Set (Cn n) := {z ∈ repV | projFirst q z ∈ U'_reg}
    let π_reg : V_reg → U'_reg := fun x => ⟨projFirst q x.1, x.2.2⟩
    (∀ w' : U'_reg, IsEvenlyCovered π_reg w' (Fin μ)) ∧
    IsCoveringMap π_reg ∧
    (∀ w' : U'_reg, Nonempty ((π_reg ⁻¹' {w'}) ≃ Fin μ)) ∧
    (∀ w' : U'_reg, Nat.card (π_reg ⁻¹' {w'}) = μ) := by
  intro U'_reg V_reg π_reg
  have hπ_cont : Continuous π_reg :=
    ((projFirst q).continuous.comp continuous_subtype_val).subtype_mk _
  have hEven : ∀ w' : U'_reg, IsEvenlyCovered π_reg w' (Fin μ) := by
    rintro ⟨w'₀, hw'₀U', hw'₀ne⟩
    obtain ⟨N, hNo, hw'₀N, hNU', g, hg_cont, _, hg_inj, hrep_eq⟩ :=
      hGraphs w'₀ hw'₀U' hw'₀ne
    let N_sub : Set U'_reg := Subtype.val ⁻¹' N
    have hN_sub_open : IsOpen N_sub := hNo.preimage continuous_subtype_val
    have hw'_in_N_sub : (⟨w'₀, hw'₀U', hw'₀ne⟩ : U'_reg) ∈ N_sub := hw'₀N
    have hpre_open : IsOpen (π_reg ⁻¹' N_sub) := hN_sub_open.preimage hπ_cont
    have hmem_graphs : ∀ x : π_reg ⁻¹' N_sub,
        ∃ l : Fin μ, projFirst q x.1.1 ∈ N ∧
          combineCoords (projFirst q x.1.1) (g l (projFirst q x.1.1)) = x.1.1 := by
      intro x
      have hx_rep : x.1.1 ∈ repV := x.1.2.1
      have hx_N : projFirst q x.1.1 ∈ N := x.2
      have hx_U'' : projRest q x.1.1 ∈ U'' := (hrep_sub hx_rep).2
      have hx_in : x.1.1 ∈ repV ∩ cylinderSet N U'' := ⟨hx_rep, hx_N, hx_U''⟩
      rw [hrep_eq] at hx_in
      obtain ⟨_, ⟨l, rfl⟩, u, _, hcomb⟩ := hx_in
      have hu_eq : u = projFirst q x.1.1 := by
        have := congrArg (projFirst q) hcomb
        simpa [projFirst_combineCoords hqn] using this
      subst hu_eq
      exact ⟨l, hx_N, hcomb⟩
    have hl_uniq : ∀ {u : Cn q} (_hu : u ∈ N) {l₁ l₂ : Fin μ},
        combineCoords u (g l₁ u) = combineCoords u (g l₂ u) → l₁ = l₂ := by
      intro u hu l₁ l₂ heq
      by_contra hne
      exact hg_inj l₁ l₂ hne u hu ((combineCoords_eq_iff hqn).mp heq).2
    let idxOf : π_reg ⁻¹' N_sub → Fin μ := fun x => Classical.choose (hmem_graphs x)
    have hidxOf_spec : ∀ x : π_reg ⁻¹' N_sub,
        combineCoords (projFirst q x.1.1) (g (idxOf x) (projFirst q x.1.1)) = x.1.1 :=
      fun x => (Classical.choose_spec (hmem_graphs x)).2
    have hidxOf_eq_iff : ∀ (x : π_reg ⁻¹' N_sub) (l : Fin μ),
        idxOf x = l ↔ projRest q x.1.1 = g l (projFirst q x.1.1) := by
      intro x l
      constructor
      · rintro rfl
        have := congrArg (projRest q) (hidxOf_spec x)
        simpa [projRest_combineCoords] using this.symm
      · intro hrest
        have heq : combineCoords (projFirst q x.1.1) (g (idxOf x) (projFirst q x.1.1)) =
            combineCoords (projFirst q x.1.1) (g l (projFirst q x.1.1)) := by
          rw [hidxOf_spec x, ← hrest, combineCoords_proj]
        exact hl_uniq x.2 heq
    have hidxOf_cont : Continuous idxOf := by
      rw [continuous_discrete_rng]
      intro l₀
      have hclosed_slice : ∀ l : Fin μ,
          IsClosed ({x : π_reg ⁻¹' N_sub | idxOf x = l} : Set (π_reg ⁻¹' N_sub)) := by
        intro l
        have heq_set : {x : π_reg ⁻¹' N_sub | idxOf x = l} =
            {x : π_reg ⁻¹' N_sub | projRest q x.1.1 = g l (projFirst q x.1.1)} := by
          ext x; exact hidxOf_eq_iff x l
        rw [heq_set]
        have hcontL : Continuous (fun x : π_reg ⁻¹' N_sub => projRest q x.1.1) :=
          (projRest q).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
        have hcontPF : Continuous (fun x : π_reg ⁻¹' N_sub => projFirst q x.1.1) :=
          (projFirst q).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
        have hcontR : Continuous (fun x : π_reg ⁻¹' N_sub => g l (projFirst q x.1.1)) :=
          (hg_cont l).comp_continuous hcontPF (fun x => x.2)
        exact isClosed_eq hcontL hcontR
      have hcompl : ({x : π_reg ⁻¹' N_sub | idxOf x = l₀})ᶜ =
          ⋃ l ∈ Finset.univ.erase l₀, {x : π_reg ⁻¹' N_sub | idxOf x = l} := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase,
          Finset.mem_univ, and_true, exists_prop]
        constructor
        · intro hne; exact ⟨idxOf x, hne, rfl⟩
        · rintro ⟨l, hne, rfl⟩; exact hne
      rw [← isClosed_compl_iff]
      change IsClosed (({x : π_reg ⁻¹' N_sub | idxOf x = l₀})ᶜ)
      rw [hcompl]
      exact isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => hclosed_slice l
    let mkPt : N_sub × Fin μ → π_reg ⁻¹' N_sub := fun p =>
      let u := p.1.1.1
      let huN : u ∈ N := p.1.2
      let l := p.2
      let z := combineCoords u (g l u)
      have hz_in : z ∈ repV ∩ cylinderSet N U'' := by
        rw [hrep_eq]
        exact Set.mem_iUnion.mpr ⟨l, u, huN, rfl⟩
      have hz_reg : z ∈ V_reg := by
        refine ⟨hz_in.1, ?_⟩
        have hpf : projFirst q z = u := projFirst_combineCoords hqn u (g l u)
        rw [hpf]
        exact hNU' huN
      have hz_pre : (⟨z, hz_reg⟩ : V_reg) ∈ π_reg ⁻¹' N_sub := by
        change projFirst q z ∈ N
        rw [projFirst_combineCoords hqn]
        exact huN
      ⟨⟨z, hz_reg⟩, hz_pre⟩
    have hmkPt_cont : Continuous mkPt := by
      rw [continuous_iff_continuousAt]
      rintro ⟨uN, l⟩
      have hslice_cont : Continuous (fun y : N_sub =>
          combineCoords y.1.1 (g l y.1.1)) := by
        have hy_u : Continuous (fun y : N_sub => y.1.1) :=
          continuous_subtype_val.comp continuous_subtype_val
        have hgl_y : Continuous (fun y : N_sub => g l y.1.1) :=
          (hg_cont l).comp_continuous hy_u (fun y => y.2)
        exact continuous_combineCoords.comp (hy_u.prodMk hgl_y)
      have hfst_cont : Continuous (fun y : N_sub => (mkPt (y, l) : π_reg ⁻¹' N_sub)) :=
        (hslice_cont.subtype_mk _).subtype_mk _
      have hnhds : (Set.univ ×ˢ ({l} : Set (Fin μ)) : Set (N_sub × Fin μ)) ∈ 𝓝 (uN, l) :=
        IsOpen.mem_nhds
          (isOpen_univ.prod (discreteTopology_iff_isOpen_singleton.mp inferInstance l))
          ⟨trivial, rfl⟩
      refine ContinuousAt.congr (f := fun p : N_sub × Fin μ => mkPt (p.1, l))
        (hfst_cont.comp continuous_fst).continuousAt ?_
      filter_upwards [hnhds] with p hp
      have hpl : p.2 = l := hp.2
      exact congrArg (fun l' => mkPt (p.1, l')) hpl.symm
    let H : (π_reg ⁻¹' N_sub) ≃ₜ N_sub × Fin μ :=
      { toFun := fun x => (⟨π_reg x.1, x.2⟩, idxOf x)
        invFun := mkPt
        left_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext
          exact hidxOf_spec x
        right_inv := fun ⟨⟨⟨u, hu_reg⟩, huN⟩, l⟩ => by
          apply Prod.ext
          · apply Subtype.ext; apply Subtype.ext
            exact projFirst_combineCoords hqn u (g l u)
          · have hrest : projRest q (mkPt (⟨⟨u, hu_reg⟩, huN⟩, l)).1.1 =
                g l (projFirst q (mkPt (⟨⟨u, hu_reg⟩, huN⟩, l)).1.1) := by
              change projRest q (combineCoords u (g l u)) =
                g l (projFirst q (combineCoords u (g l u)))
              rw [projFirst_combineCoords hqn, projRest_combineCoords]
            exact (hidxOf_eq_iff (mkPt (⟨⟨u, hu_reg⟩, huN⟩, l)) l).mpr hrest
        continuous_toFun := ((hπ_cont.comp continuous_subtype_val).subtype_mk _).prodMk hidxOf_cont
        continuous_invFun := hmkPt_cont }
    refine ⟨inferInstance, N_sub, hw'_in_N_sub, hN_sub_open, hpre_open, H, fun x => rfl⟩
  have hCov : IsCoveringMap π_reg := fun w' => (hEven w').to_isEvenlyCovered_preimage
  have hEquiv : ∀ w' : U'_reg, Nonempty ((π_reg ⁻¹' {w'}) ≃ Fin μ) := fun w' =>
    ⟨(hEven w').fiberHomeomorph.toEquiv.symm⟩
  have hCard : ∀ w' : U'_reg, Nat.card (π_reg ⁻¹' {w'}) = μ := fun w' => by
    obtain ⟨e⟩ := hEquiv w'
    rw [Nat.card_congr e, Nat.card_fin]
  exact ⟨hEven, hCov, hEquiv, hCard⟩

theorem localGraphs_isCoveringMap_restrict {n q μ : ℕ} (hqn : q ≤ n)
    {U' : Set (Cn q)} {U'' : Set (Cn (n - q))}
    (_hU'o : IsOpen U') (_hU''o : IsOpen U'')
    {repV : Set (Cn n)} (hrep_sub : repV ⊆ cylinderSet U' U'')
    {d : Cn q → ℂ} (hd_cont : ContinuousOn d U')
    (hGraphs :
      ∀ w' ∈ U', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ U' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, ContinuousOn (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV ∩ cylinderSet N U'' =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z})
    {B : Set (Cn q)} (hBU' : B ⊆ {w' ∈ U' | d w' ≠ 0}) :
    let V_B : Set (Cn n) := {z ∈ repV | projFirst q z ∈ B}
    let π_B : V_B → B := fun x => ⟨projFirst q x.1, x.2.2⟩
    IsCoveringMap π_B ∧
    (∀ w' : B, Nonempty ((π_B ⁻¹' {w'}) ≃ Fin μ)) ∧
    (∀ w' : B, Nat.card (π_B ⁻¹' {w'}) = μ) := by
  intro V_B π_B
  let U'_reg : Set (Cn q) := {w' ∈ U' | d w' ≠ 0}
  let V_reg : Set (Cn n) := {z ∈ repV | projFirst q z ∈ U'_reg}
  let π_reg : V_reg → U'_reg := fun x => ⟨projFirst q x.1, x.2.2⟩
  have hMain := localGraphs_isEvenlyCovered hqn _hU'o _hU''o hrep_sub hd_cont hGraphs
  let B_sub : Set U'_reg := Subtype.val ⁻¹' B
  have hEvenB : ∀ w' : B, IsEvenlyCovered π_B w' (Fin μ) := by
    intro w'
    let w'_reg : U'_reg := ⟨w'.1, hBU' w'.2⟩
    have hE := (hMain.1 w'_reg).restrictPreimage B_sub w'.2
    let eDom : ↑(π_reg ⁻¹' B_sub) ≃ₜ V_B :=
      { toFun := fun x => ⟨(x.1.1 : Cn n), x.1.2.1, x.2⟩
        invFun := fun x => ⟨⟨(x.1 : Cn n), x.2.1, hBU' x.2.2⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
    let eCod : B_sub ≃ₜ B :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, hBU' y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have hE1 := hE.comp_homeomorph eDom.symm
    have hE2 := hE1.homeomorph_comp eCod
    have hEq_fn : (eCod ∘ B_sub.restrictPreimage π_reg ∘ eDom.symm) = π_B := by
      ext x; rfl
    rw [hEq_fn] at hE2
    exact hE2
  have hCovB : IsCoveringMap π_B := fun w' => (hEvenB w').to_isEvenlyCovered_preimage
  have hEquivB : ∀ w' : B, Nonempty ((π_B ⁻¹' {w'}) ≃ Fin μ) := fun w' =>
    ⟨(hEvenB w').fiberHomeomorph.toEquiv.symm⟩
  have hCardB : ∀ w' : B, Nat.card (π_B ⁻¹' {w'}) = μ := fun w' => by
    obtain ⟨e⟩ := hEquivB w'
    rw [Nat.card_congr e, Nat.card_fin]
  exact ⟨hCovB, hEquivB, hCardB⟩


theorem localGraphs_localBiholomorph {n q μ : ℕ} (hqn : q ≤ n)
    {U' : Set (Cn q)} {U'' : Set (Cn (n - q))}
    (_hU'o : IsOpen U') (hU''o : IsOpen U'')
    {repV : Set (Cn n)} (hrep_sub : repV ⊆ cylinderSet U' U'')
    {d : Cn q → ℂ} (_hd_cont : ContinuousOn d U')
    (hGraphs :
      ∀ w' ∈ U', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ U' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV ∩ cylinderSet N U'' =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) :
    let U'_reg : Set (Cn q) := {w' ∈ U' | d w' ≠ 0}
    let V_reg : Set (Cn n) := {z ∈ repV | projFirst q z ∈ U'_reg}
    ∀ z ∈ V_reg,
      IsComplexManifoldAt q V_reg z ∧
      IsComplexManifoldAt q repV z ∧
      ∃ (W : Set (Cn n)) (O : Set (Cn q)) (W'' : Set (Cn (n - q)))
        (φ : Cn q → Cn n) (ϕ : Cn q → Cn (n - q)),
        IsOpen W ∧ z ∈ W ∧ W = cylinderSet O W'' ∧ W ⊆ cylinderSet U' U'' ∧
        IsOpen O ∧ projFirst q z ∈ O ∧ O ⊆ U'_reg ∧
        IsOpen W'' ∧ projRest q z ∈ W'' ∧ W'' ⊆ U'' ∧
        DifferentiableOn ℂ ϕ O ∧ (∀ u ∈ O, ϕ u ∈ W'') ∧
        DifferentiableOn ℂ φ O ∧ (∀ u ∈ O, φ u = combineCoords u (ϕ u)) ∧
        φ '' O = V_reg ∩ W ∧ V_reg ∩ W = repV ∩ W ∧
        repV ∩ cylinderSet O W'' =
          {w : Cn n | projFirst q w ∈ O ∧ projRest q w = ϕ (projFirst q w)} ∧
        (∀ u ∈ O, projFirst q (φ u) = u) ∧
        (∀ w ∈ V_reg ∩ W, φ (projFirst q w) = w) := by
  intro U'_reg V_reg z hz_reg
  have hz_rep : z ∈ repV := hz_reg.1
  have hz_U' : projFirst q z ∈ U' := hz_reg.2.1
  have hz_d : d (projFirst q z) ≠ 0 := hz_reg.2.2
  have hz_U'' : projRest q z ∈ U'' := (hrep_sub hz_rep).2
  obtain ⟨N, hNo, hw'N, hNU', g, hg_diff, _, hg_inj, hrep_eq⟩ :=
    hGraphs (projFirst q z) hz_U' hz_d
  have hz_in_NU'' : z ∈ repV ∩ cylinderSet N U'' := ⟨hz_rep, hw'N, hz_U''⟩
  rw [hrep_eq] at hz_in_NU''
  obtain ⟨_, ⟨l₀, rfl⟩, u₀, _, hcomb₀⟩ := hz_in_NU''
  have hu₀_eq : u₀ = projFirst q z := by
    have := congrArg (projFirst q) hcomb₀
    simpa [projFirst_combineCoords hqn] using this
  subst hu₀_eq
  have hgl₀_eq : g l₀ (projFirst q z) = projRest q z := by
    have := congrArg (projRest q) hcomb₀
    simpa [projRest_combineCoords] using this
  let rad : Fin μ → ℝ := fun l => ‖g l (projFirst q z) - g l₀ (projFirst q z)‖ / 2
  have hrad_pos : ∀ l : Fin μ, l ≠ l₀ → 0 < rad l := by
    intro l hl
    have hne := hg_inj l l₀ hl (projFirst q z) hw'N
    have hnorm : 0 < ‖g l (projFirst q z) - g l₀ (projFirst q z)‖ := norm_sub_pos_iff.mpr hne
    dsimp only [rad]
    linarith
  have hOl_ex : ∀ l : Fin μ, ∃ O_l : Set (Cn q),
      IsOpen O_l ∧ projFirst q z ∈ O_l ∧ O_l ⊆ N ∧
      (l ≠ l₀ → ∀ u ∈ O_l, ‖g l u - g l (projFirst q z)‖ < rad l) := by
    intro l
    by_cases hl : l = l₀
    · exact ⟨N, hNo, hw'N, Set.Subset.rfl, fun h => (h hl).elim⟩
    · have hc : ContinuousWithinAt (g l) N (projFirst q z) :=
        (hg_diff l).continuousOn.continuousWithinAt hw'N
      have hnhd : g l ⁻¹' Metric.ball (g l (projFirst q z)) (rad l) ∈ 𝓝[N] (projFirst q z) :=
        hc.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ (hrad_pos l hl))
      rw [nhdsWithin_eq_nhds.mpr (hNo.mem_nhds hw'N)] at hnhd
      obtain ⟨T, hT_sub, hTo, hTz⟩ := mem_nhds_iff.mp hnhd
      refine ⟨T ∩ N, hTo.inter hNo, ⟨hTz, hw'N⟩, Set.inter_subset_right, fun _ u hu => ?_⟩
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp (hT_sub hu.1)
  choose O_l hO_l_open hO_l_mem hO_l_sub hO_l_rad using hOl_ex
  let W'' : Set (Cn (n - q)) :=
    U'' ∩ ⋂ (l : Fin μ) (_ : l ≠ l₀), Metric.ball (g l₀ (projFirst q z)) (rad l)
  have hW''_open : IsOpen W'' :=
    hU''o.inter (isOpen_iInter_of_finite fun l =>
      isOpen_iInter_of_finite fun _ => Metric.isOpen_ball)
  have hW''_sub : W'' ⊆ U'' := Set.inter_subset_left
  have hW''_mem : projRest q z ∈ W'' := by
    refine ⟨hz_U'', ?_⟩
    simp only [Set.mem_iInter, Metric.mem_ball, hgl₀_eq, dist_self]
    exact fun l hl => hrad_pos l hl
  let O_pre : Set (Cn q) := N ∩ ⋂ l : Fin μ, O_l l
  have hO_pre_open : IsOpen O_pre := hNo.inter (isOpen_iInter_of_finite fun l => hO_l_open l)
  have hO_pre_mem : projFirst q z ∈ O_pre :=
    ⟨hw'N, Set.mem_iInter.mpr fun l => hO_l_mem l⟩
  have hO_pre_sub : O_pre ⊆ N := Set.inter_subset_left
  let O : Set (Cn q) := {u ∈ O_pre | g l₀ u ∈ W''}
  have hO_open : IsOpen O :=
    ((hg_diff l₀).continuousOn.mono hO_pre_sub).isOpen_inter_preimage hO_pre_open hW''_open
  have hO_mem : projFirst q z ∈ O := ⟨hO_pre_mem, by simpa [hgl₀_eq] using hW''_mem⟩
  have hO_sub_N : O ⊆ N := fun _ hu => hO_pre_sub hu.1
  have hO_sub_U'reg : O ⊆ U'_reg := hO_sub_N.trans hNU'
  let W : Set (Cn n) := cylinderSet O W''
  have hW_open : IsOpen W := isOpen_cylinderSet hO_open hW''_open
  have hz_W : z ∈ W := ⟨hO_mem, hW''_mem⟩
  have hW_sub : W ⊆ cylinderSet U' U'' := fun w hw =>
    ⟨(hO_sub_U'reg hw.1).1, hW''_sub hw.2⟩
  let ϕ : Cn q → Cn (n - q) := g l₀
  let φ : Cn q → Cn n := fun u => combineCoords u (ϕ u)
  have hϕ_diff : DifferentiableOn ℂ ϕ O := (hg_diff l₀).mono hO_sub_N
  have hφ_diff : DifferentiableOn ℂ φ O := differentiableOn_combineCoords hϕ_diff
  have hVreg_eq_rep : V_reg ∩ W = repV ∩ W := by
    ext w
    simp only [Set.mem_inter_iff, V_reg, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hw_rep, _⟩, hwW⟩; exact ⟨hw_rep, hwW⟩
    · rintro ⟨hw_rep, hwW⟩; exact ⟨⟨hw_rep, hO_sub_U'reg hwW.1⟩, hwW⟩
  have hrep_cyl_eq : repV ∩ cylinderSet O W'' =
      {w : Cn n | projFirst q w ∈ O ∧ projRest q w = ϕ (projFirst q w)} := by
    ext w
    constructor
    · rintro ⟨hw_rep, hwO, hwW''⟩
      have hw_in : w ∈ repV ∩ cylinderSet N U'' := ⟨hw_rep, hO_sub_N hwO, hW''_sub hwW''⟩
      rw [hrep_eq] at hw_in
      obtain ⟨_, ⟨l, rfl⟩, u, _, hcomb⟩ := hw_in
      have hu_eq : u = projFirst q w := by
        have := congrArg (projFirst q) hcomb
        simpa [projFirst_combineCoords hqn] using this
      subst hu_eq
      have hgl_eq : g l (projFirst q w) = projRest q w := by
        have := congrArg (projRest q) hcomb
        simpa [projRest_combineCoords] using this
      have hl_eq : l = l₀ := by
        by_contra hl_ne
        have h1 : ‖g l (projFirst q w) - g l (projFirst q z)‖ < rad l :=
          hO_l_rad l hl_ne (projFirst q w) (Set.mem_iInter.mp hwO.1.2 l)
        have h2_mem : projRest q w ∈ Metric.ball (g l₀ (projFirst q z)) (rad l) := by
          have := Set.mem_iInter.mp hwW''.2 l
          exact Set.mem_iInter.mp this hl_ne
        have h2 : ‖g l (projFirst q w) - g l₀ (projFirst q z)‖ < rad l := by
          rw [hgl_eq, ← dist_eq_norm]; exact Metric.mem_ball.mp h2_mem
        have htri : ‖g l (projFirst q z) - g l₀ (projFirst q z)‖ ≤
            ‖g l (projFirst q z) - g l (projFirst q w)‖ +
              ‖g l (projFirst q w) - g l₀ (projFirst q z)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h1' : ‖g l (projFirst q z) - g l (projFirst q w)‖ < rad l := by
          simpa only [norm_sub_rev] using h1
        have hsum : ‖g l (projFirst q z) - g l₀ (projFirst q z)‖ < rad l + rad l := by linarith
        have hrad2 : rad l + rad l = ‖g l (projFirst q z) - g l₀ (projFirst q z)‖ := by
          dsimp only [rad]; ring
        linarith
      subst hl_eq
      exact ⟨hwO, hgl_eq.symm⟩
    · rintro ⟨hwO, hrest⟩
      refine ⟨?_, hwO, ?_⟩
      · have hrest' : projRest q w = g l₀ (projFirst q w) := hrest
        have hcomb : combineCoords (projFirst q w) (g l₀ (projFirst q w)) = w := by
          rw [← hrest', combineCoords_proj]
        have hw_in : w ∈ ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z} :=
          Set.mem_iUnion.mpr ⟨l₀, projFirst q w, hO_sub_N hwO, hcomb⟩
        rw [← hrep_eq] at hw_in
        exact hw_in.1
      · rw [hrest]
        exact hwO.2
  have himg : φ '' O = V_reg ∩ W := by
    rw [hVreg_eq_rep]
    change φ '' O = repV ∩ cylinderSet O W''
    rw [hrep_cyl_eq]
    ext w
    constructor
    · rintro ⟨u, huO, rfl⟩
      exact ⟨by simp [φ, projFirst_combineCoords hqn, huO],
        by simp [φ, projFirst_combineCoords hqn, projRest_combineCoords, ϕ]⟩
    · rintro ⟨hwO, hrest⟩
      refine ⟨projFirst q w, hwO, ?_⟩
      have hrest' : projRest q w = g l₀ (projFirst q w) := hrest
      change combineCoords (projFirst q w) (g l₀ (projFirst q w)) = w
      rw [← hrest', combineCoords_proj]
  have hleft : ∀ u ∈ O, projFirst q (φ u) = u := fun u _ =>
    projFirst_combineCoords hqn u (ϕ u)
  have hright : ∀ w ∈ V_reg ∩ W, φ (projFirst q w) = w := by
    intro w hw
    rw [hVreg_eq_rep] at hw
    have hw' : w ∈ repV ∩ cylinderSet O W'' := hw
    rw [hrep_cyl_eq] at hw'
    change combineCoords (projFirst q w) (ϕ (projFirst q w)) = w
    rw [← hw'.2, combineCoords_proj]
  have hManVreg : IsComplexManifoldAt q V_reg z :=
    ⟨hz_reg, W, O, φ, projFirst q, hW_open, hz_W, hO_open, hφ_diff,
      (projFirst q).differentiable.differentiableOn, himg, hleft⟩
  have hManRep : IsComplexManifoldAt q repV z :=
    ⟨hz_rep, W, O, φ, projFirst q, hW_open, hz_W, hO_open, hφ_diff,
      (projFirst q).differentiable.differentiableOn, himg.trans hVreg_eq_rep, hleft⟩
  exact ⟨hManVreg, hManRep, W, O, W'', φ, ϕ, hW_open, hz_W, rfl, hW_sub, hO_open, hO_mem,
    hO_sub_U'reg, hW''_open, hW''_mem, hW''_sub, hϕ_diff, fun _ hu => hu.2, hφ_diff,
    fun _ _ => rfl, himg, hVreg_eq_rep, hrep_cyl_eq, hleft, hright⟩

theorem localGraphs_projFirst_image {n q μ : ℕ} (hqn : q ≤ n)
    {r' : Fin q → ℝ} (hr' : ∀ i, 0 < r' i) {r'' : Fin (n - q) → ℝ}
    (hμ : 1 ≤ μ) {repV : Set (Cn n)}
    (hrep_sub : repV ⊆ cylinderSet (polydisc r') (polydisc r''))
    (hProper : IsProperMap (fun x : repV => (⟨projFirst q x.1, (hrep_sub x.2).1⟩ : polydisc r')))
    {d : Cn q → ℂ} (hd_holo : DifferentiableOn ℂ d (polydisc r'))
    (hd_ne : ∃ w' ∈ polydisc r', d w' ≠ 0)
    (hGraphs :
      ∀ w' ∈ polydisc r', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV ∩ cylinderSet N (polydisc r'') =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) :
    projFirst q '' repV = polydisc r' := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (hrep_sub hz).1
  · intro w' hw'U'
    let π_V : repV → polydisc r' := fun x => ⟨projFirst q x.1, (hrep_sub x.2).1⟩
    have hRange_closed : IsClosed (Set.range π_V) := hProper.isClosed_range
    have hDense := (polydisc_nonvanishing_open_dense_connected hr' hd_holo hd_ne).2.1
    have hReg_sub : (Subtype.val ⁻¹' {u ∈ polydisc r' | d u ≠ 0} : Set (polydisc r')) ⊆
        Set.range π_V := by
      rintro ⟨u, huU'⟩ ⟨_, hdu⟩
      obtain ⟨N, _, huN, _, g, _, _, _, hrep_eq⟩ := hGraphs u huU' hdu
      let l0 : Fin μ := ⟨0, hμ⟩
      let z := combineCoords u (g l0 u)
      have hz_in : z ∈ repV ∩ cylinderSet N (polydisc r'') := by
        rw [hrep_eq]
        exact Set.mem_iUnion.mpr ⟨l0, u, huN, rfl⟩
      refine ⟨⟨z, hz_in.1⟩, ?_⟩
      ext1
      exact projFirst_combineCoords hqn u (g l0 u)
    have hw'_cl : (⟨w', hw'U'⟩ : polydisc r') ∈
        closure (Subtype.val ⁻¹' {u ∈ polydisc r' | d u ≠ 0} : Set (polydisc r')) := by
      rw [mem_closure_iff]
      intro U hUo hw'U
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
      obtain ⟨v, hvV, hvd⟩ := mem_closure_iff.mp (hDense hw'U') V hVo hw'U
      exact ⟨⟨v, hvd.1⟩, hvV, hvd⟩
    have hw'_range : (⟨w', hw'U'⟩ : polydisc r') ∈ Set.range π_V :=
      hRange_closed.closure_subset_iff.mpr hReg_sub hw'_cl
    obtain ⟨⟨z, hz_rep⟩, hz_eq⟩ := hw'_range
    exact ⟨z, hz_rep, congrArg Subtype.val hz_eq⟩

end LocalGraphsConsequences

/-! ### 4. Complete `q = n` case (`analyticCover_eq_n`) -/

section EqNCase

theorem analyticCover_eq_n {n : ℕ} (_hn : 1 ≤ n) {V : SetGerm0 n} (hV : V.IsPureVarietyGerm n)
    {W₀ : Set (Cn n)} (hW₀ : W₀ ∈ 𝓝 (0 : Cn n)) :
    ∃ (r' : Fin n → ℝ) (r'' : Fin (n - n) → ℝ) (repV : Set (Cn n)) (μ : ℕ) (d : Cn n → ℂ),
      (∀ i : Fin n, 0 < r' i) ∧
      (∀ j : Fin (n - n), 0 < r'' j) ∧
      IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV ∧
      IsClosed ({x : cylinderSet (polydisc r') (polydisc r'') | x.1 ∈ repV} :
        Set (cylinderSet (polydisc r') (polydisc r''))) ∧
      SetGerm.ofSet repV = V ∧
      cylinderSet (polydisc r') (polydisc r'') ⊆ W₀ ∧
      1 ≤ μ ∧
      DifferentiableOn ℂ d (polydisc r') ∧
      (∃ w' ∈ polydisc r', d w' ≠ 0) ∧
      (let U' : Set (Cn n) := polydisc r'
       let U'' : Set (Cn (n - n)) := polydisc r''
       let U'_reg : Set (Cn n) := {w' ∈ U' | d w' ≠ 0}
       let V_cyl : Set (Cn n) := {z ∈ repV | projFirst n z ∈ U'}
       let V_reg : Set (Cn n) := {z ∈ repV | projFirst n z ∈ U'_reg}
       let π_V : V_cyl → U' := fun x => ⟨projFirst n x.1, x.2.2⟩
       let π_reg : V_reg → U'_reg := fun x => ⟨projFirst n x.1, x.2.2⟩
       IsProperMap π_V ∧
       repV ∩ {z : Cn n | projFirst n z = 0} = {(0 : Cn n)} ∧
       (∀ w' ∈ U', d w' ≠ 0 →
         ∃ N : Set (Cn n), IsOpen N ∧ w' ∈ N ∧ N ⊆ U' \ {u : Cn n | d u = 0} ∧
           ∃ g : Fin μ → Cn n → Cn (n - n),
             (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
             (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ U'') ∧
             (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
             repV ∩ cylinderSet N U'' =
               ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) ∧
       IsCoveringMap π_reg ∧
       (∀ w' : U'_reg, Nonempty ((π_reg ⁻¹' {w'}) ≃ Fin μ)) ∧
       (∀ z ∈ V_reg,
         IsComplexManifoldAt n V_reg z ∧
         ∃ (W : Set (Cn n)) (O : Set (Cn n)) (φ : Cn n → Cn n),
           IsOpen W ∧ z ∈ W ∧ IsOpen O ∧ projFirst n z ∈ O ∧ O ⊆ U'_reg ∧
           DifferentiableOn ℂ φ O ∧
           φ '' O = V_reg ∩ W ∧
           (∀ u ∈ O, projFirst n (φ u) = u) ∧
           (∀ w ∈ V_reg ∩ W, φ (projFirst n w) = w))) := by
  have hV_top : V = ⊤ := (SetGerm.isVarietyGerm_self_iff_eq_top V).mp hV.1
  obtain ⟨ρ, hρ_pos, hballW₀⟩ := Metric.mem_nhds_iff.mp hW₀
  let r : ℝ := ρ / (2 * (n + 1 : ℝ))
  have hr_pos : 0 < r := by positivity
  let r' : Fin n → ℝ := fun _ => r
  let r'' : Fin (n - n) → ℝ := fun _ => 1
  let repV : Set (Cn n) := polydisc r'
  let d : Cn n → ℂ := fun _ => 1
  have hr'_pos : ∀ i : Fin n, 0 < r' i := fun _ => hr_pos
  have hr''_pos : ∀ j : Fin (n - n), 0 < r'' j := fun j => Fin.elim0 (Fin.cast (Nat.sub_self n) j)
  have hCyl_eq : cylinderSet (polydisc r') (polydisc r'') = polydisc r' :=
    cylinderSet_eq_polydisc_of_eq r' r''
  have hAna : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV := by
    rw [hCyl_eq]
    exact isAnalyticSet_self (isOpen_polydisc r')
  have hClosed : IsClosed ({x : cylinderSet (polydisc r') (polydisc r'') | x.1 ∈ repV} :
      Set (cylinderSet (polydisc r') (polydisc r''))) :=
    isAnalyticSet_isClosed_subtype hAna
  have hGerm : SetGerm.ofSet repV = V := by
    rw [hV_top]
    change SetGerm.ofSet repV = SetGerm.ofSet Set.univ
    rw [SetGerm.ofSet_eq_iff_nhd]
    exact ⟨polydisc r', isOpen_polydisc r', zero_mem_polydisc hr'_pos, by simp [repV]⟩
  have hSubW₀ : cylinderSet (polydisc r') (polydisc r'') ⊆ W₀ := by
    rw [hCyl_eq, ← cylinderSet_eq_polydisc_of_eq r' (fun _ : Fin (n - n) => r)]
    exact (cylinderSet_polydisc_subset_ball le_rfl hρ_pos).trans hballW₀
  have hd_holo : DifferentiableOn ℂ d (polydisc r') := differentiableOn_const 1
  have hd_ne : ∃ w' ∈ polydisc r', d w' ≠ 0 :=
    ⟨0, zero_mem_polydisc hr'_pos, one_ne_zero⟩
  have hProper : IsProperMap
      (fun x : {z ∈ repV | projFirst n z ∈ polydisc r'} =>
        (⟨projFirst n x.1, x.2.2⟩ : polydisc r')) := by
    let eHomeo : {z ∈ repV | projFirst n z ∈ polydisc r'} ≃ₜ polydisc r' :=
      { toFun := fun x => ⟨projFirst n x.1, x.2.2⟩
        invFun := fun y => ⟨y.1, y.2, by rw [projFirst_self]; exact y.2⟩
        left_inv := fun x => by ext1; simp [projFirst_self]
        right_inv := fun y => by ext1; simp [projFirst_self]
        continuous_toFun := ((projFirst n).continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    exact eHomeo.isProperMap
  have hFiber0 : repV ∩ {z : Cn n | projFirst n z = 0} = {(0 : Cn n)} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, projFirst_self, Set.mem_singleton_iff,
      and_iff_right_iff_imp]
    rintro rfl
    exact zero_mem_polydisc hr'_pos
  have hGraphs :
      ∀ w' ∈ polydisc r', d w' ≠ 0 →
        ∃ N : Set (Cn n), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn n | d u = 0} ∧
          ∃ g : Fin 1 → Cn n → Cn (n - n),
            (∀ l : Fin 1, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin 1, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
            (∀ l₁ l₂ : Fin 1, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV ∩ cylinderSet N (polydisc r'') =
              ⋃ l : Fin 1, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z} := by
    intro w' hw' _
    refine ⟨polydisc r', isOpen_polydisc r', hw', fun u hu => ⟨hu, one_ne_zero⟩,
      fun _ _ => 0, fun _ => differentiableOn_const 0,
      fun _ _ _ j => Fin.elim0 (Fin.cast (Nat.sub_self n) j),
      fun l₁ l₂ hne => (hne (Subsingleton.elim l₁ l₂)).elim, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, cylinderSet, Set.mem_ofPred_eq, projFirst_self, repV]
    constructor
    · rintro ⟨hz, _, _⟩
      refine Set.mem_iUnion.mpr ⟨0, z, hz, ?_⟩
      apply Cn.ext; intro k
      simp [combineCoords]
    · intro hzU
      obtain ⟨l, u, hu, hcomb⟩ := Set.mem_iUnion.mp hzU
      have hcomb_eq : combineCoords u (0 : Cn (n - n)) = u := by
        apply Cn.ext; intro k
        simp [combineCoords]
      have hz_eq : z = u := by rw [← hcomb, hcomb_eq]
      subst hz_eq
      exact ⟨hu, hu, fun j => Fin.elim0 (Fin.cast (Nat.sub_self n) j)⟩
  have hCovAll := localGraphs_isEvenlyCovered le_rfl (isOpen_polydisc r') (isOpen_polydisc r'')
    hAna.2.1 hd_holo.continuousOn (fun w' hw' hdw' => by
      obtain ⟨N, hNo, hw'N, hNU', g, hg_diff, hg_mem, hg_inj, hrep_eq⟩ := hGraphs w' hw' hdw'
      exact ⟨N, hNo, hw'N, hNU', g, fun l => (hg_diff l).continuousOn, hg_mem, hg_inj, hrep_eq⟩)
  have hBihol := localGraphs_localBiholomorph le_rfl (isOpen_polydisc r') (isOpen_polydisc r'')
    hAna.2.1 hd_holo.continuousOn hGraphs
  refine ⟨r', r'', repV, 1, d, hr'_pos, hr''_pos, hAna, hClosed, hGerm, hSubW₀, le_rfl,
    hd_holo, hd_ne, hProper, hFiber0, hGraphs, hCovAll.2.1, hCovAll.2.2.1, fun z hz => ?_⟩
  obtain ⟨hMan, _, W, O, _, φ, _, hWo, hzW, _, _, hOo, hpfO, hOU', _, _, _, _, _,
    hφ_diff, _, himg, _, _, hleft, hright⟩ := hBihol z hz
  exact ⟨hMan, W, O, φ, hWo, hzW, hOo, hpfO, hOU', hφ_diff, himg, hleft, hright⟩

end EqNCase


/-! ### 5. Shrinking analytic cover polydiscs into arbitrary neighbourhoods -/

section ShrinkCover

theorem polydisc_subset_ball_uniform {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    polydisc (fun _ : Fin m => δ / (m + 1 : ℝ)) ⊆ Metric.ball (0 : Cn m) δ := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right]
  have hr_pos : 0 < δ / (m + 1 : ℝ) := by positivity
  have hsum : ∑ i : Fin m, ‖w i‖ ^ 2 ≤ (m : ℝ) * (δ / (m + 1 : ℝ)) ^ 2 := by
    calc
      ∑ i : Fin m, ‖w i‖ ^ 2 ≤ ∑ _i : Fin m, (δ / (m + 1 : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : ‖w i‖ < δ / (m + 1 : ℝ) := hw i
        nlinarith [norm_nonneg (w i)]
      _ = (m : ℝ) * (δ / (m + 1 : ℝ)) ^ 2 := by simp
  have hsq : ‖w‖ ^ 2 < δ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin m, ‖w i‖ ^ 2 ≤ (m : ℝ) * (δ / (m + 1 : ℝ)) ^ 2 := hsum
      _ < ((m : ℝ) + 1) ^ 2 * (δ / (m + 1 : ℝ)) ^ 2 := by
        have hm1 : (m : ℝ) < ((m : ℝ) + 1) ^ 2 := by
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith
        exact mul_lt_mul_of_pos_right hm1 (sq_pos_of_pos hr_pos)
      _ = δ ^ 2 := by
        have hden : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden]
  exact (sq_lt_sq₀ (norm_nonneg w) hδ.le).mp hsq

theorem analyticCover_shrink {n q μ : ℕ} (hqn : q ≤ n)
    {r' : Fin q → ℝ} {r'' : Fin (n - q) → ℝ}
    (hr' : ∀ i : Fin q, 0 < r' i) (hr'' : ∀ j : Fin (n - q), 0 < r'' j)
    {repV : Set (Cn n)}
    (hAna : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV)
    (h0repV : (0 : Cn n) ∈ repV)
    (_hμ : 1 ≤ μ) {d : Cn q → ℂ}
    (hd_holo : DifferentiableOn ℂ d (polydisc r'))
    (hd_ne : ∃ w' ∈ polydisc r', d w' ≠ 0)
    (hProper : IsProperMap (fun x : repV => (⟨projFirst q x.1, (hAna.2.1 x.2).1⟩ : polydisc r')))
    (hFiber0 : repV ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)})
    (hGraphs :
      ∀ w' ∈ polydisc r', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV ∩ cylinderSet N (polydisc r'') =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z})
    {W₀ : Set (Cn n)} (hW₀ : W₀ ∈ 𝓝 (0 : Cn n)) :
    ∃ (r'₁ : Fin q → ℝ) (r''₁ : Fin (n - q) → ℝ),
      (∀ i : Fin q, 0 < r'₁ i) ∧
      (∀ j : Fin (n - q), 0 < r''₁ j) ∧
      (∀ i : Fin q, r'₁ i ≤ r' i) ∧
      (∀ j : Fin (n - q), r''₁ j ≤ r'' j) ∧
      cylinderSet (polydisc r'₁) (polydisc r''₁) ⊆ W₀ ∧
      let repV₁ : Set (Cn n) := repV ∩ cylinderSet (polydisc r'₁) (polydisc r''₁)
      IsAnalyticSet (cylinderSet (polydisc r'₁) (polydisc r''₁)) repV₁ ∧
      (SetGerm.ofSet repV₁ : SetGerm0 n) = SetGerm.ofSet repV ∧
      (∃ w' ∈ polydisc r'₁, d w' ≠ 0) ∧
      IsProperMap (fun x : repV₁ => (⟨projFirst q x.1, x.2.2.1⟩ : polydisc r'₁)) ∧
      repV₁ ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} ∧
      (∀ w' ∈ polydisc r'₁, d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r'₁ \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r''₁) ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV₁ ∩ cylinderSet N (polydisc r''₁) =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) := by
  obtain ⟨ρ, hρ_pos, hballW₀⟩ := Metric.mem_nhds_iff.mp hW₀
  let r₀ : ℝ := ρ / (2 * (n + 1 : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  let r''₁ : Fin (n - q) → ℝ := fun j => min (r'' j) r₀
  have hr''₁_pos : ∀ j : Fin (n - q), 0 < r''₁ j := fun j => lt_min (hr'' j) hr₀_pos
  have hr''₁_le : ∀ j : Fin (n - q), r''₁ j ≤ r'' j := fun j => min_le_left _ _
  have hr''₁_le_r₀ : ∀ j : Fin (n - q), r''₁ j ≤ r₀ := fun j => min_le_right _ _
  let π : repV → polydisc r' := fun x => ⟨projFirst q x.1, (hAna.2.1 x.2).1⟩
  let F : Set repV := {x : repV | ∃ j : Fin (n - q), r''₁ j ≤ ‖projRest q x.1 j‖}
  have hF_closed : IsClosed F := by
    have hEq : F = ⋃ j : Fin (n - q), {x : repV | r''₁ j ≤ ‖projRest q x.1 j‖} := by
      ext x; simp [F]
    rw [hEq]
    refine isClosed_iUnion_of_finite fun j => ?_
    have hcont : Continuous (fun x : repV => ‖projRest q x.1 j‖) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp
        ((projRest q).continuous.comp continuous_subtype_val)).norm
    exact isClosed_le continuous_const hcont
  have hπF_closed : IsClosed (π '' F) := hProper.isClosedMap F hF_closed
  let zeroU' : polydisc r' := ⟨0, zero_mem_polydisc hr'⟩
  have hzero_not_mem : zeroU' ∉ π '' F := by
    rintro ⟨⟨x, hx_rep⟩, hxF, hx_eq⟩
    have hx_pf : projFirst q x = 0 := congrArg Subtype.val hx_eq
    have hx_mem : x ∈ repV ∩ {z : Cn n | projFirst q z = 0} := ⟨hx_rep, hx_pf⟩
    rw [hFiber0] at hx_mem
    have hx0 : x = 0 := hx_mem
    obtain ⟨j, hj⟩ := hxF
    have hj0 : r''₁ j ≤ ‖projRest q x j‖ := hj
    rw [hx0, map_zero] at hj0
    simp only [PiLp.zero_apply, norm_zero] at hj0
    linarith [hr''₁_pos j]
  have hcompl_open : IsOpen ((π '' F)ᶜ) := hπF_closed.isOpen_compl
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hcompl_open zeroU' hzero_not_mem
  let r'₁ : Fin q → ℝ := fun i => min (r' i) (min r₀ (δ / (q + 1 : ℝ)))
  have hr'₁_pos : ∀ i : Fin q, 0 < r'₁ i := fun i =>
    lt_min (hr' i) (lt_min hr₀_pos (by positivity))
  have hr'₁_le : ∀ i : Fin q, r'₁ i ≤ r' i := fun i => min_le_left _ _
  have hr'₁_le_r₀ : ∀ i : Fin q, r'₁ i ≤ r₀ := fun i => (min_le_right _ _).trans (min_le_left _ _)
  have hr'₁_le_δ : ∀ i : Fin q, r'₁ i ≤ δ / (q + 1 : ℝ) := fun i =>
    (min_le_right _ _).trans (min_le_right _ _)
  have hU'₁_sub_U' : polydisc r'₁ ⊆ polydisc r' := fun u hu i =>
    lt_of_lt_of_le (hu i) (hr'₁_le i)
  have hU''₁_sub_U'' : polydisc r''₁ ⊆ polydisc r'' := fun v hv j =>
    lt_of_lt_of_le (hv j) (hr''₁_le j)
  have hCyl_sub_W₀ : cylinderSet (polydisc r'₁) (polydisc r''₁) ⊆ W₀ := by
    intro z hz
    refine hballW₀ (cylinderSet_polydisc_subset_ball hqn hρ_pos ?_)
    exact ⟨fun i => lt_of_lt_of_le (hz.1 i) (hr'₁_le_r₀ i),
      fun j => lt_of_lt_of_le (hz.2 j) (hr''₁_le_r₀ j)⟩
  have hU'₁_avoid : ∀ u (hu : u ∈ polydisc r'₁), (⟨u, hU'₁_sub_U' hu⟩ : polydisc r') ∉ π '' F := by
    intro u hu
    have hu_ball : u ∈ Metric.ball (0 : Cn q) δ :=
      polydisc_subset_ball_uniform hδ_pos (fun i => lt_of_lt_of_le (hu i) (hr'₁_le_δ i))
    have hu_sub_ball : (⟨u, hU'₁_sub_U' hu⟩ : polydisc r') ∈ Metric.ball zeroU' δ := by
      simpa [Metric.mem_ball, Subtype.dist_eq, zeroU'] using hu_ball
    exact hball_sub hu_sub_ball
  have hRep_pull : ∀ z ∈ repV, projFirst q z ∈ polydisc r'₁ → projRest q z ∈ polydisc r''₁ := by
    intro z hz_rep hz_pf j
    by_contra hnot
    have hle : r''₁ j ≤ ‖projRest q z j‖ := not_lt.mp hnot
    exact hU'₁_avoid (projFirst q z) hz_pf ⟨⟨z, hz_rep⟩, ⟨j, hle⟩, rfl⟩
  let repV₁ : Set (Cn n) := repV ∩ cylinderSet (polydisc r'₁) (polydisc r''₁)
  have hCyl₁_open : IsOpen (cylinderSet (polydisc r'₁) (polydisc r''₁)) :=
    isOpen_cylinderSet (isOpen_polydisc r'₁) (isOpen_polydisc r''₁)
  have hCyl₁_sub_Cyl : cylinderSet (polydisc r'₁) (polydisc r''₁) ⊆
      cylinderSet (polydisc r') (polydisc r'') := fun z hz =>
    ⟨hU'₁_sub_U' hz.1, hU''₁_sub_U'' hz.2⟩
  have hAna₁ : IsAnalyticSet (cylinderSet (polydisc r'₁) (polydisc r''₁)) repV₁ :=
    hAna.mono_open hCyl₁_open hCyl₁_sub_Cyl
  have hGerm₁ : (SetGerm.ofSet repV₁ : SetGerm0 n) = SetGerm.ofSet repV := by
    rw [SetGerm.ofSet_eq_iff_nhd]
    refine ⟨cylinderSet (polydisc r'₁) (polydisc r''₁), hCyl₁_open,
      ⟨by simp [zero_mem_polydisc hr'₁_pos], by simp [zero_mem_polydisc hr''₁_pos]⟩, ?_⟩
    simp [repV₁, Set.inter_assoc]
  have hd_ne₁ : ∃ w' ∈ polydisc r'₁, d w' ≠ 0 := by
    have hDense := (polydisc_nonvanishing_open_dense_connected hr' hd_holo hd_ne).2.1
    have h0U'₁ : (0 : Cn q) ∈ polydisc r'₁ := zero_mem_polydisc hr'₁_pos
    obtain ⟨w', hw'U'₁, _, hdw'⟩ :=
      mem_closure_iff.mp (hDense (hU'₁_sub_U' h0U'₁)) (polydisc r'₁) (isOpen_polydisc r'₁) h0U'₁
    exact ⟨w', hw'U'₁, hdw'⟩
  have hProper₁ : IsProperMap
      (fun x : repV₁ => (⟨projFirst q x.1, x.2.2.1⟩ : polydisc r'₁)) := by
    let U'₁_sub : Set (polydisc r') := Subtype.val ⁻¹' polydisc r'₁
    let π_res := U'₁_sub.restrictPreimage π
    have hClosed_res : IsClosedMap π_res := hProper.isClosedMap.restrictPreimage U'₁_sub
    have hCont_res : Continuous π_res :=
      (hProper.continuous.comp continuous_subtype_val).subtype_mk _
    have hFib_res : ∀ y : U'₁_sub, IsCompact (π_res ⁻¹' {y}) := by
      intro y
      let eFib : (π_res ⁻¹' {y}) ≃ₜ (π ⁻¹' {y.1}) :=
        { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
          invFun := fun x => ⟨⟨x.1, by
            change projFirst q x.1.1 ∈ polydisc r'₁
            have hx : π x.1 = y.1 := x.2
            have hx' : projFirst q x.1.1 = y.1.1 := congrArg Subtype.val hx
            rw [hx']; exact y.2⟩, Subtype.ext x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      have hcomp_fib : IsCompact (Set.univ : Set (π ⁻¹' {y.1})) :=
        isCompact_iff_isCompact_univ.mp (hProper.isCompact_preimage isCompact_singleton)
      rw [isCompact_iff_isCompact_univ, ← Set.range_eq_univ.mpr eFib.symm.surjective,
        ← Set.image_univ]
      exact hcomp_fib.image eFib.symm.continuous
    have hProper_res : IsProperMap π_res :=
      isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hCont_res, hClosed_res, hFib_res⟩
    let eDom : repV₁ ≃ₜ ↑(π ⁻¹' U'₁_sub) :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2.1⟩
        invFun := fun x => ⟨x.1.1, x.1.2, x.2, hRep_pull x.1.1 x.1.2 x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let eCod : U'₁_sub ≃ₜ polydisc r'₁ :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, hU'₁_sub_U' y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have hEq_fn : (fun x : repV₁ => (⟨projFirst q x.1, x.2.2.1⟩ : polydisc r'₁)) =
        eCod ∘ π_res ∘ eDom := by
      ext x; rfl
    rw [hEq_fn]
    exact (eCod.isProperMap.comp hProper_res).comp eDom.isProperMap
  have hFiber0₁ : repV₁ ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} := by
    apply Set.Subset.antisymm
    · intro z ⟨hz₁, hpf⟩
      have hz : z ∈ repV ∩ {z : Cn n | projFirst q z = 0} := ⟨hz₁.1, hpf⟩
      rwa [hFiber0] at hz
    · rw [Set.singleton_subset_iff]
      exact ⟨⟨h0repV, by simp [zero_mem_polydisc hr'₁_pos], by simp [zero_mem_polydisc hr''₁_pos]⟩, map_zero _⟩
  have hGraphs₁ :
      ∀ w' ∈ polydisc r'₁, d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r'₁ \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r''₁) ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV₁ ∩ cylinderSet N (polydisc r''₁) =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z} := by
    intro w' hw'U'₁ hdw'
    obtain ⟨N, hNo, hw'N, hNU', g, hg_diff, _, hg_inj, hrep_eq⟩ :=
      hGraphs w' (hU'₁_sub_U' hw'U'₁) hdw'
    let N₁ : Set (Cn q) := N ∩ polydisc r'₁
    have hN₁o : IsOpen N₁ := hNo.inter (isOpen_polydisc r'₁)
    have hw'N₁ : w' ∈ N₁ := ⟨hw'N, hw'U'₁⟩
    have hN₁_sub : N₁ ⊆ polydisc r'₁ \ {u : Cn q | d u = 0} := fun u ⟨huN, huU'₁⟩ =>
      ⟨huU'₁, (hNU' huN).2⟩
    have hg_diff₁ : ∀ l : Fin μ, DifferentiableOn ℂ (g l) N₁ := fun l =>
      (hg_diff l).mono Set.inter_subset_left
    have hg_mem₁ : ∀ l : Fin μ, ∀ u ∈ N₁, g l u ∈ polydisc r''₁ := by
      intro l u ⟨huN, huU'₁⟩
      let z := combineCoords u (g l u)
      have hz_in : z ∈ repV ∩ cylinderSet N (polydisc r'') := by
        rw [hrep_eq]
        exact Set.mem_iUnion.mpr ⟨l, u, huN, rfl⟩
      have hpf : projFirst q z = u := projFirst_combineCoords hqn u (g l u)
      have hpr : projRest q z = g l u := projRest_combineCoords u (g l u)
      rw [← hpr]
      exact hRep_pull z hz_in.1 (hpf ▸ huU'₁)
    have hg_inj₁ : ∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N₁, g l₁ u ≠ g l₂ u :=
      fun l₁ l₂ hl u hu => hg_inj l₁ l₂ hl u hu.1
    have hrep_eq₁ : repV₁ ∩ cylinderSet N₁ (polydisc r''₁) =
        ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N₁, combineCoords u (g l u) = z} := by
      ext z
      constructor
      · rintro ⟨⟨hz_rep, _⟩, hzN₁, _⟩
        have hz_in : z ∈ repV ∩ cylinderSet N (polydisc r'') :=
          ⟨hz_rep, hzN₁.1, (hAna.2.1 hz_rep).2⟩
        rw [hrep_eq] at hz_in
        obtain ⟨_, ⟨l, rfl⟩, u, _, rfl⟩ := hz_in
        have hpf : projFirst q (combineCoords u (g l u)) = u :=
          projFirst_combineCoords hqn u (g l u)
        rw [hpf] at hzN₁
        exact Set.mem_iUnion.mpr ⟨l, u, hzN₁, rfl⟩
      · intro hzU
        obtain ⟨l, u, huN₁, rfl⟩ := Set.mem_iUnion.mp hzU
        have hz_in : combineCoords u (g l u) ∈ repV ∩ cylinderSet N (polydisc r'') := by
          rw [hrep_eq]
          exact Set.mem_iUnion.mpr ⟨l, u, huN₁.1, rfl⟩
        have hpf : projFirst q (combineCoords u (g l u)) = u :=
          projFirst_combineCoords hqn u (g l u)
        have hpr : projRest q (combineCoords u (g l u)) = g l u :=
          projRest_combineCoords u (g l u)
        refine ⟨⟨hz_in.1, by rw [hpf]; exact huN₁.2, by rw [hpr]; exact hg_mem₁ l u huN₁⟩,
          by rw [hpf]; exact huN₁, by rw [hpr]; exact hg_mem₁ l u huN₁⟩
    exact ⟨N₁, hN₁o, hw'N₁, hN₁_sub, g, hg_diff₁, hg_mem₁, hg_inj₁, hrep_eq₁⟩
  exact ⟨r'₁, r''₁, hr'₁_pos, hr''₁_pos, hr'₁_le, hr''₁_le, hCyl_sub_W₀,
    hAna₁, hGerm₁, hd_ne₁, hProper₁, hFiber0₁, hGraphs₁⟩

end ShrinkCover


end Catlin.Standard.AnalyticGeometry.AnalyticCover

