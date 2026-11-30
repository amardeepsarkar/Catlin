import Catlin.Standard.Calculus.Taylor

/-!
# Taylor's formula with remainder, Wirtinger form (`found:taylor-wirtinger`)

Multivariable Wirtinger Taylor formula with `ℓ^∞` remainder estimate on open subsets of `ℂ^N`
(blueprint leaf `found:taylor-wirtinger`, Chapter W7a Foundations), derived from the shared
multivariable Taylor engine in `Catlin.Standard.Calculus.Taylor`.

* `Catlin.Cited.cnSupNorm`: the `ℓ^∞` coordinate norm `|w|_∞ = max_j ‖w j‖` on `ℂ^N = Cn N`.
* `Catlin.Cited.wirtSegSup`: the segment supremum
  `S_k = max_{|α|+|β|=k} sup_{u ∈ [z₀, z]} ‖D^α D̄^β f(u)‖`, proved equal to
  `sup_{u ∈ [z₀, z]} max_{|α|+|β|=k} ‖D^α D̄^β f(u)‖` (`wirtSegSup_eq_sSup_maxWirtNorm`).
* `Catlin.Cited.taylorWirtinger`: canonical statement of `found:taylor-wirtinger`.
* Downstream corollaries tailored to the two users in W7a:
  - `c87:lem:5.1`: `taylorWirtinger_of_bound`, `taylorWirtinger_zero_of_bound`, coordinate-subspace
    slice calculus (`coordEmbedCLM`, `midxExtend`, `wirt_comp_coordEmbedCLM`,
    `taylorWirtinger_coordEmbed_of_bound`), and term-count bound `card_biMidxLe_le`.
  - `c87:aux:W7a-uniform-from-jets`: polydisc openness/convexity (`isOpen_polydisc`,
    `convex_polydisc`, `segment_subset_polydisc`), finite-regularity iterated Wirtinger composition
    (`wirt_wirt_of_contDiffOn`), shifted-jet Taylor bound (`taylorWirtinger_wirt_of_bound`),
    exponential series bound (`sum_biMidxLe_pow_div_midxFact_le_exp`), and combined uniform estimate
    (`taylorWirtinger_wirt_norm_le_exp`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-! ### 1. Coordinate `ℓ^∞` norm and polydiscs on `ℂ^N` -/

/-- The `ℓ^∞` coordinate norm `|w|_∞ = max_j ‖w j‖` on `ℂ^N = Cn N` (`0` when `N = 0`). -/
noncomputable def cnSupNorm {N : ℕ} (w : Cn N) : ℝ :=
  (((Finset.univ : Finset (Fin N)).sup fun j => ‖w j‖₊ : NNReal) : ℝ)

theorem cnSupNorm_nonneg {N : ℕ} (w : Cn N) : 0 ≤ cnSupNorm w :=
  NNReal.coe_nonneg _

theorem norm_coord_le_cnSupNorm {N : ℕ} (w : Cn N) (j : Fin N) :
    ‖w j‖ ≤ cnSupNorm w := by
  unfold cnSupNorm
  exact_mod_cast Finset.le_sup (f := fun i : Fin N => ‖w i‖₊) (Finset.mem_univ j)

theorem cnSupNorm_le_iff {N : ℕ} {w : Cn N} {B : ℝ} (hB : 0 ≤ B) :
    cnSupNorm w ≤ B ↔ ∀ j : Fin N, ‖w j‖ ≤ B := by
  unfold cnSupNorm
  rw [← NNReal.coe_mk B hB, NNReal.coe_le_coe, Finset.sup_le_iff]
  constructor
  · intro h j
    exact_mod_cast h j (Finset.mem_univ j)
  · intro h j _
    exact_mod_cast h j

@[simp] theorem cnSupNorm_zero (N : ℕ) : cnSupNorm (0 : Cn N) = 0 := by
  apply le_antisymm
  · rw [cnSupNorm_le_iff le_rfl]
    intro j
    simp
  · exact cnSupNorm_nonneg 0

@[simp] theorem cnSupNorm_zero_dim (w : Cn 0) : cnSupNorm w = 0 := by
  unfold cnSupNorm
  simp

@[simp] theorem cnSupNorm_neg {N : ℕ} (w : Cn N) : cnSupNorm (-w) = cnSupNorm w := by
  unfold cnSupNorm
  congr 1
  refine Finset.sup_congr rfl fun j _ => ?_
  simp

theorem cnSupNorm_sub_comm {N : ℕ} (z z₀ : Cn N) :
    cnSupNorm (z - z₀) = cnSupNorm (z₀ - z) := by
  rw [← cnSupNorm_neg (z - z₀), neg_sub]

theorem cnSupNorm_smul {N : ℕ} (c : ℂ) (w : Cn N) :
    cnSupNorm (c • w) = ‖c‖ * cnSupNorm w := by
  apply le_antisymm
  · rw [cnSupNorm_le_iff (mul_nonneg (norm_nonneg c) (cnSupNorm_nonneg w))]
    intro j
    calc ‖(c • w) j‖ = ‖c‖ * ‖w j‖ := by simp
      _ ≤ ‖c‖ * cnSupNorm w :=
          mul_le_mul_of_nonneg_left (norm_coord_le_cnSupNorm w j) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hc_pos,
        cnSupNorm_le_iff (div_nonneg (cnSupNorm_nonneg (c • w)) hc_pos.le)]
      intro j
      rw [le_div_iff₀' hc_pos]
      simpa using norm_coord_le_cnSupNorm (c • w) j

theorem cnSupNorm_add_le {N : ℕ} (u v : Cn N) :
    cnSupNorm (u + v) ≤ cnSupNorm u + cnSupNorm v := by
  rw [cnSupNorm_le_iff (add_nonneg (cnSupNorm_nonneg u) (cnSupNorm_nonneg v))]
  intro j
  calc ‖(u + v) j‖ = ‖u j + v j‖ := rfl
    _ ≤ ‖u j‖ + ‖v j‖ := norm_add_le _ _
    _ ≤ cnSupNorm u + cnSupNorm v :=
        add_le_add (norm_coord_le_cnSupNorm u j) (norm_coord_le_cnSupNorm v j)

theorem cnSupNorm_le_norm {N : ℕ} (w : Cn N) : cnSupNorm w ≤ ‖w‖ := by
  rw [cnSupNorm_le_iff (norm_nonneg w)]
  intro j
  exact PiLp.norm_apply_le w j

theorem norm_wirtMonomial_le_pow {N : ℕ} (α β : Fin N → ℕ) {w : Cn N} {η : ℝ}
    (hη : ∀ j : Fin N, ‖w j‖ ≤ η) :
    ‖wirtMonomial α β w‖ ≤ η ^ (midxAbs α + midxAbs β) := by
  rw [norm_wirtMonomial_eq]
  calc (∏ j : Fin N, ‖w j‖ ^ (α j + β j))
      ≤ ∏ j : Fin N, η ^ (α j + β j) := by
        gcongr with j
        exact hη j
    _ = η ^ (midxAbs α + midxAbs β) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
        rfl

theorem norm_wirtMonomial_le_cnSupNorm_pow {N : ℕ} (α β : Fin N → ℕ) (w : Cn N) :
    ‖wirtMonomial α β w‖ ≤ cnSupNorm w ^ (midxAbs α + midxAbs β) :=
  norm_wirtMonomial_le_pow α β (norm_coord_le_cnSupNorm w)

/-- The open polydisc `{z ∈ ℂ^N : ∀ j, ‖z j‖ < R}` (`R · Δ^N` in W7a) is open. -/
theorem isOpen_polydisc {N : ℕ} (R : ℝ) :
    IsOpen {z : Cn N | ∀ j : Fin N, ‖z j‖ < R} := by
  have heq : {z : Cn N | ∀ j : Fin N, ‖z j‖ < R} =
      ⋂ j : Fin N, {z : Cn N | ‖z j‖ < R} := by
    ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (((EuclideanSpace.proj j : Cn N →L[ℂ] ℂ).restrictScalars ℝ).continuous.norm)
      continuous_const

/-- The open polydisc `{z ∈ ℂ^N : ∀ j, ‖z j‖ < R}` is convex over `ℝ`. -/
theorem convex_polydisc {N : ℕ} (R : ℝ) :
    Convex ℝ {z : Cn N | ∀ j : Fin N, ‖z j‖ < R} := by
  intro x hx y hy a b ha hb hab j
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    subst ha0; subst hb1
    simpa using hy j
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hcoord : (a • x + b • y) j = a • x j + b • y j := rfl
    rw [hcoord]
    calc ‖a • x j + b • y j‖
        ≤ ‖a • x j‖ + ‖b • y j‖ := norm_add_le _ _
      _ = a * ‖x j‖ + b * ‖y j‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * R + b * R :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx j) ha_pos)
            (mul_le_mul_of_nonneg_left (hy j).le hb)
      _ = R := by linear_combination R * hab

/-- Any segment between two points of the open polydisc `{∀ j, ‖z j‖ < R}` stays inside it. -/
theorem segment_subset_polydisc {N : ℕ} {R : ℝ} {z₀ z : Cn N}
    (hz₀ : ∀ j : Fin N, ‖z₀ j‖ < R) (hz : ∀ j : Fin N, ‖z j‖ < R) :
    segment ℝ z₀ z ⊆ {u : Cn N | ∀ j : Fin N, ‖u j‖ < R} :=
  (convex_polydisc R).segment_subset hz₀ hz

/-! ### 2. Segment Wirtinger supremum `S_{m+1}` and primary theorem `taylorWirtinger` -/

/-- `S_k = max_{|α|+|β|=k} sup_{u ∈ [z₀, z]} ‖D^α D̄^β f(u)‖` on the segment `[z₀, z] ⊆ ℂ^N`
(`0` when `{|α| + |β| = k}` is empty, e.g. `N = 0` and `k ≥ 1`). -/
noncomputable def wirtSegSup {N : ℕ} (k : ℕ) (f : Cn N → ℂ) (z₀ z : Cn N) : ℝ :=
  (((biMidxEq N k).sup fun p =>
    Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z)) : NNReal) : ℝ)

theorem wirtSegSup_nonneg {N k : ℕ} (f : Cn N → ℂ) (z₀ z : Cn N) :
    0 ≤ wirtSegSup k f z₀ z :=
  NNReal.coe_nonneg _

theorem norm_wirt_le_wirtSegSup {N m : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    {z₀ z u : Cn N} (hseg : segment ℝ z₀ z ⊆ U) (hu : u ∈ segment ℝ z₀ z)
    {α β : Fin N → ℕ} (hαβ : midxAbs α + midxAbs β = m + 1) :
    ‖wirt α β f u‖ ≤ wirtSegSup (m + 1) f z₀ z := by
  have hbdd := bddAbove_wirt_on_segment hU hf hseg hαβ
  have hle_sup : ‖wirt α β f u‖ ≤ sSup ((fun v => ‖wirt α β f v‖) '' segment ℝ z₀ z) :=
    le_csSup hbdd ⟨u, hu, rfl⟩
  have hsup_nn : 0 ≤ sSup ((fun v => ‖wirt α β f v‖) '' segment ℝ z₀ z) :=
    (norm_nonneg _).trans hle_sup
  have hmem : (α, β) ∈ biMidxEq N (m + 1) := mem_biMidxEq.mpr hαβ
  have hnn : Real.toNNReal (sSup ((fun v => ‖wirt α β f v‖) '' segment ℝ z₀ z)) ≤
      (biMidxEq N (m + 1)).sup fun p =>
        Real.toNNReal (sSup ((fun v => ‖wirt p.1 p.2 f v‖) '' segment ℝ z₀ z)) :=
    Finset.le_sup (f := fun p : (Fin N → ℕ) × (Fin N → ℕ) =>
      Real.toNNReal (sSup ((fun v => ‖wirt p.1 p.2 f v‖) '' segment ℝ z₀ z))) hmem
  have hcoe : (Real.toNNReal (sSup ((fun v => ‖wirt α β f v‖) '' segment ℝ z₀ z)) : ℝ) ≤
      wirtSegSup (m + 1) f z₀ z := by
    exact_mod_cast hnn
  rw [Real.coe_toNNReal _ hsup_nn] at hcoe
  exact hle_sup.trans hcoe

theorem wirtSegSup_le_of_bound {N k : ℕ} (f : Cn N → ℂ) {z₀ z : Cn N} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ segment ℝ z₀ z, ∀ α β : Fin N → ℕ,
      midxAbs α + midxAbs β = k → ‖wirt α β f u‖ ≤ M) :
    wirtSegSup k f z₀ z ≤ M := by
  unfold wirtSegSup
  rw [← NNReal.coe_mk M hM0, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro p hp
  rw [mem_biMidxEq] at hp
  have hsup_le : sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z) ≤ M := by
    refine csSup_le ⟨_, ⟨z₀, left_mem_segment ℝ z₀ z, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hM u hu p.1 p.2 hp
  exact Real.toNNReal_le_iff_le_coe.mpr hsup_le

/-- Commutation of finite maximum and segment supremum:
`max_{|α|+|β|=m+1} sup_{[z₀, z]} ‖D^α D̄^β f‖ = sup_{[z₀, z]} max_{|α|+|β|=m+1} ‖D^α D̄^β f‖`. -/
theorem wirtSegSup_eq_sSup_maxWirtNorm {N m : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    {z₀ z : Cn N} (hseg : segment ℝ z₀ z ⊆ U) :
    wirtSegSup (m + 1) f z₀ z =
      sSup ((fun u => maxWirtNorm (m + 1) f u) '' segment ℝ z₀ z) := by
  set S := sSup ((fun u => maxWirtNorm (m + 1) f u) '' segment ℝ z₀ z)
  have hbddS := bddAbove_maxWirtNorm_on_segment hU hf hseg
  have hS_nn : 0 ≤ S :=
    (maxWirtNorm_nonneg f z₀).trans (le_csSup hbddS ⟨z₀, left_mem_segment ℝ z₀ z, rfl⟩)
  apply le_antisymm
  · refine wirtSegSup_le_of_bound f hS_nn fun u hu α β hαβ => ?_
    exact (le_maxWirtNorm f u hαβ).trans (le_csSup hbddS ⟨u, hu, rfl⟩)
  · refine csSup_le ⟨_, ⟨z₀, left_mem_segment ℝ z₀ z, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    unfold maxWirtNorm
    rw [← NNReal.coe_mk (wirtSegSup (m + 1) f z₀ z) (wirtSegSup_nonneg f z₀ z),
      NNReal.coe_le_coe, Finset.sup_le_iff]
    intro p hp
    rw [mem_biMidxEq] at hp
    exact_mod_cast norm_wirt_le_wirtSegSup hU hf hseg hu hp

/-- [found:taylor-wirtinger] Taylor's formula with remainder, Wirtinger form.
Let `U ⊆ ℂ^N` be open, `f ∈ C^{m+1}(U)`, and `z₀, z ∈ ℂ^N` such that the segment `[z₀, z]` lies
in `U`. Then
`‖f z - ∑_{|α|+|β| ≤ m} (D^α D̄^β f z₀ / (α! β!)) (z - z₀)^α conj(z - z₀)^β‖ ≤ ((2N)^{m+1} / (m+1)!) S_{m+1} |z - z₀|_∞^{m+1}`,
where `S_{m+1} = wirtSegSup (m + 1) f z₀ z = max_{|α|+|β|=m+1} sup_{[z₀, z]} ‖D^α D̄^β f‖` and
`|z - z₀|_∞ = cnSupNorm (z - z₀) = max_j ‖(z - z₀) j‖`.
Reference: Hörmander, *The Analysis of Linear Partial Differential Operators I*, (1.1.7). -/
theorem taylorWirtinger {N m : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    {z₀ z : Cn N} (hseg : segment ℝ z₀ z ⊆ U) :
    ‖f z - ∑ p ∈ biMidxLe N m,
        (wirt p.1 p.2 f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          wirtMonomial p.1 p.2 (z - z₀)‖ ≤
      ((2 * N : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        wirtSegSup (m + 1) f z₀ z * cnSupNorm (z - z₀) ^ (m + 1) := by
  have h := wirt_taylor_sup_bound_at (n := N) (N := m) hU hf hseg
    (cnSupNorm_nonneg (z - z₀)) (norm_coord_le_cnSupNorm (z - z₀))
    (fun u hu α β hαβ => norm_wirt_le_wirtSegSup hU hf hseg hu hαβ)
  rwa [toFn_wirtTaylorPoly, wirtTaylorConst] at h

/-! ### 3. Direct and bound-driven corollaries of `taylorWirtinger` -/

/-- Additive decomposition form `f z = ∑_{|α|+|β|≤m} ... + rem` of `Catlin.Cited.taylorWirtinger`. -/
theorem taylorWirtinger_exists_rem {N m : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    {z₀ z : Cn N} (hseg : segment ℝ z₀ z ⊆ U) :
    ∃ rem : ℂ,
      f z = (∑ p ∈ biMidxLe N m,
          (wirt p.1 p.2 f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            wirtMonomial p.1 p.2 (z - z₀)) + rem ∧
      ‖rem‖ ≤ ((2 * N : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        wirtSegSup (m + 1) f z₀ z * cnSupNorm (z - z₀) ^ (m + 1) :=
  ⟨f z - _, (add_sub_cancel _ _).symm, taylorWirtinger hU hf hseg⟩

/-- Polynomial form of `Catlin.Cited.taylorWirtinger` in terms of `wirtTaylorPoly m f z₀`. -/
theorem taylorWirtinger_poly {N m : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    {z₀ z : Cn N} (hseg : segment ℝ z₀ z ⊆ U) :
    ‖f z - Catlin.Poly.toFn (wirtTaylorPoly m f z₀) (z - z₀)‖ ≤
      ((2 * N : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        wirtSegSup (m + 1) f z₀ z * cnSupNorm (z - z₀) ^ (m + 1) := by
  rw [toFn_wirtTaylorPoly]
  exact taylorWirtinger hU hf hseg

/-- Convex-domain specialization of `Catlin.Cited.taylorWirtinger`. -/
theorem taylorWirtinger_convex {N m : ℕ} {U : Set (Cn N)} (hU : IsOpen U) (hconv : Convex ℝ U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    {z₀ z : Cn N} (hz₀ : z₀ ∈ U) (hz : z ∈ U) :
    ‖f z - ∑ p ∈ biMidxLe N m,
        (wirt p.1 p.2 f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          wirtMonomial p.1 p.2 (z - z₀)‖ ≤
      ((2 * N : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        wirtSegSup (m + 1) f z₀ z * cnSupNorm (z - z₀) ^ (m + 1) :=
  taylorWirtinger hU hf (hconv.segment_subset hz₀ hz)

/-- Quantitative `sSup`-free version of `Catlin.Cited.taylorWirtinger` given explicit bounds
`∀ j, ‖(z - z₀) j‖ ≤ η` and `‖D^α D̄^β f u‖ ≤ M` along `[z₀, z]` for `|α| + |β| = m + 1`. -/
theorem taylorWirtinger_of_bound {N m : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    {z₀ z : Cn N} (hseg : segment ℝ z₀ z ⊆ U)
    {η M : ℝ} (hη0 : 0 ≤ η) (hη : ∀ j : Fin N, ‖(z - z₀) j‖ ≤ η)
    (hM : ∀ u ∈ segment ℝ z₀ z, ∀ α β : Fin N → ℕ,
      midxAbs α + midxAbs β = m + 1 → ‖wirt α β f u‖ ≤ M) :
    ‖f z - ∑ p ∈ biMidxLe N m,
        (wirt p.1 p.2 f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          wirtMonomial p.1 p.2 (z - z₀)‖ ≤
      ((2 * N : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * M * η ^ (m + 1) := by
  have h := wirt_taylor_sup_bound_at (n := N) (N := m) hU hf hseg hη0 hη hM
  rwa [toFn_wirtTaylorPoly, wirtTaylorConst] at h

/-- Origin-centered (`z₀ = 0`) specialization of `taylorWirtinger_of_bound`. -/
theorem taylorWirtinger_zero_of_bound {N m : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    {z : Cn N} (hseg : segment ℝ (0 : Cn N) z ⊆ U)
    {η M : ℝ} (hη0 : 0 ≤ η) (hη : ∀ j : Fin N, ‖z j‖ ≤ η)
    (hM : ∀ u ∈ segment ℝ (0 : Cn N) z, ∀ α β : Fin N → ℕ,
      midxAbs α + midxAbs β = m + 1 → ‖wirt α β f u‖ ≤ M) :
    ‖f z - ∑ p ∈ biMidxLe N m,
        (wirt p.1 p.2 f 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          wirtMonomial p.1 p.2 z‖ ≤
      ((2 * N : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * M * η ^ (m + 1) := by
  have h := taylorWirtinger_of_bound hU hf hseg hη0 (by simpa using hη) hM
  simpa only [sub_zero] using h

/-- Cardinality bound `#(biMidxLe N m) ≤ (m + 1)^{2N}` for pigeonhole steps (e.g. `c87:lem:5.1`
Step 5). -/
theorem card_biMidxLe_le (N m : ℕ) :
    (biMidxLe N m).card ≤ (m + 1) ^ (2 * N) := by
  have hmidx : (midxLe (Fin N) m).card ≤ (m + 1) ^ N := by
    calc (midxLe (Fin N) m).card
        ≤ (Fintype.piFinset fun _ : Fin N => Finset.range (m + 1)).card :=
          Finset.card_filter_le _ _
      _ = (m + 1) ^ N := by simp [Fintype.card_piFinset]
  calc (biMidxLe N m).card
      ≤ (midxLe (Fin N) m ×ˢ midxLe (Fin N) m).card := Finset.card_filter_le _ _
    _ = (midxLe (Fin N) m).card * (midxLe (Fin N) m).card := Finset.card_product _ _
    _ ≤ (m + 1) ^ N * (m + 1) ^ N := Nat.mul_le_mul hmidx hmidx
    _ = (m + 1) ^ (2 * N) := by rw [← pow_add, two_mul]

/-! ### 4. Coordinate-subspace / tail-slice Wirtinger Taylor calculus (`c87:lem:5.1`) -/

/-- Continuous `ℂ`-linear isometric coordinate embedding `ℂ^q →L[ℂ] ℂ^n` along `e : Fin q ↪ Fin n`,
placing `ζ i` in coordinate `e i` and `0` elsewhere (e.g. `(0, ζ) ∈ ℂ^{n-q} × ℂ^q` in
`c87:lem:5.1`). -/
noncomputable def coordEmbedCLM {q n : ℕ} (e : Fin q ↪ Fin n) : Cn q →L[ℂ] Cn n :=
  ∑ i : Fin q, (EuclideanSpace.proj i : Cn q →L[ℂ] ℂ).smulRight (Cn.e (e i))

private theorem coordEmbedCLM_apply_sum {q n : ℕ} (e : Fin q ↪ Fin n) (ζ : Cn q) (k : Fin n) :
    coordEmbedCLM e ζ k = ∑ j : Fin q, ζ j * (Cn.e (e j) : Cn n) k := by
  change (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) (coordEmbedCLM e ζ) = _
  simp only [coordEmbedCLM, sum_apply, ContinuousLinearMap.smulRight_apply, map_sum]
  rfl

@[simp] theorem coordEmbedCLM_apply_embed {q n : ℕ} (e : Fin q ↪ Fin n) (ζ : Cn q) (i : Fin q) :
    coordEmbedCLM e ζ (e i) = ζ i := by
  rw [coordEmbedCLM_apply_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : e i ≠ e j := fun h => hji (e.injective h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem coordEmbedCLM_apply_of_forall_ne {q n : ℕ} (e : Fin q ↪ Fin n) (ζ : Cn q) {k : Fin n}
    (hk : ∀ i : Fin q, k ≠ e i) :
    coordEmbedCLM e ζ k = 0 := by
  rw [coordEmbedCLM_apply_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [hk i]

@[simp] theorem coordEmbedCLM_e {q n : ℕ} (e : Fin q ↪ Fin n) (i : Fin q) :
    coordEmbedCLM e (Cn.e i) = Cn.e (e i) := by
  apply Cn.ext
  intro k
  by_cases hk : ∃ j : Fin q, k = e j
  · rcases hk with ⟨j, rfl⟩
    rw [coordEmbedCLM_apply_embed, Cn.e_apply, Cn.e_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : e j ≠ e i := fun h => hji (e.injective h)
      simp [hji, hne]
  · push Not at hk
    rw [coordEmbedCLM_apply_of_forall_ne e _ hk]
    simp [hk i]

@[simp] theorem norm_coordEmbedCLM {q n : ℕ} (e : Fin q ↪ Fin n) (ζ : Cn q) :
    ‖coordEmbedCLM e ζ‖ = ‖ζ‖ := by
  have hsq : ‖coordEmbedCLM e ζ‖ ^ 2 = ‖ζ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coordEmbedCLM_apply_embed]
    · intro k _ hk
      have hne : ∀ i : Fin q, k ≠ e i := by
        intro i hki
        exact hk (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hki.symm⟩)
      rw [coordEmbedCLM_apply_of_forall_ne e ζ hne]
      simp
  nlinarith [norm_nonneg (coordEmbedCLM e ζ), norm_nonneg ζ]

@[simp] theorem cnSupNorm_coordEmbedCLM {q n : ℕ} (e : Fin q ↪ Fin n) (ζ : Cn q) :
    cnSupNorm (coordEmbedCLM e ζ) = cnSupNorm ζ := by
  apply le_antisymm
  · rw [cnSupNorm_le_iff (cnSupNorm_nonneg ζ)]
    intro k
    by_cases hk : ∃ i : Fin q, k = e i
    · rcases hk with ⟨i, rfl⟩
      rw [coordEmbedCLM_apply_embed]
      exact norm_coord_le_cnSupNorm ζ i
    · push Not at hk
      rw [coordEmbedCLM_apply_of_forall_ne e ζ hk, norm_zero]
      exact cnSupNorm_nonneg ζ
  · rw [cnSupNorm_le_iff (cnSupNorm_nonneg (coordEmbedCLM e ζ))]
    intro i
    rw [← coordEmbedCLM_apply_embed e ζ i]
    exact norm_coord_le_cnSupNorm (coordEmbedCLM e ζ) (e i)

/-- Extension by zero of a multi-index `α : Fin q → ℕ` along `e : Fin q ↪ Fin n`. -/
def midxExtend {q n : ℕ} (e : Fin q ↪ Fin n) (α : Fin q → ℕ) : Fin n → ℕ :=
  ∑ i : Fin q, Pi.single (e i) (α i)

@[simp] theorem midxExtend_apply_embed {q n : ℕ} (e : Fin q ↪ Fin n) (α : Fin q → ℕ) (i : Fin q) :
    midxExtend e α (e i) = α i := by
  simp only [midxExtend, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : e j ≠ e i := fun h => hji (e.injective h)
    exact Pi.single_eq_of_ne' hne _
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem midxExtend_apply_of_forall_ne {q n : ℕ} (e : Fin q ↪ Fin n) (α : Fin q → ℕ) {k : Fin n}
    (hk : ∀ i : Fin q, k ≠ e i) :
    midxExtend e α k = 0 := by
  simp only [midxExtend, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact Pi.single_eq_of_ne (hk i) _

@[simp] theorem midxExtend_zero {q n : ℕ} (e : Fin q ↪ Fin n) :
    midxExtend e 0 = 0 := by
  funext k
  simp [midxExtend]

theorem midxExtend_add {q n : ℕ} (e : Fin q ↪ Fin n) (α β : Fin q → ℕ) :
    midxExtend e (α + β) = midxExtend e α + midxExtend e β := by
  funext k
  simp only [midxExtend, Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hk : k = e i
  · subst hk; simp
  · simp [Pi.single_eq_of_ne hk]

theorem midxExtend_single {q n : ℕ} (e : Fin q ↪ Fin n) (i : Fin q) (m : ℕ) :
    midxExtend e (Pi.single i m) = Pi.single (e i) m := by
  funext k
  by_cases hk : ∃ j : Fin q, k = e j
  · rcases hk with ⟨j, rfl⟩
    rw [midxExtend_apply_embed]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : e j ≠ e i := fun h => hji (e.injective h)
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
  · push Not at hk
    rw [midxExtend_apply_of_forall_ne e _ hk, Pi.single_eq_of_ne (hk i)]

@[simp] theorem midxAbs_midxExtend {q n : ℕ} (e : Fin q ↪ Fin n) (α : Fin q → ℕ) :
    midxAbs (midxExtend e α) = midxAbs α := by
  unfold midxAbs
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => midxExtend_apply_embed e α i
  · intro k _ hk
    refine midxExtend_apply_of_forall_ne e α fun i hki => ?_
    exact hk (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hki.symm⟩)

@[simp] theorem midxFact_midxExtend {q n : ℕ} (e : Fin q ↪ Fin n) (α : Fin q → ℕ) :
    midxFact (midxExtend e α) = midxFact α := by
  unfold midxFact
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => by rw [midxExtend_apply_embed]
  · intro k _ hk
    have hz : midxExtend e α k = 0 := by
      refine midxExtend_apply_of_forall_ne e α fun i hki => ?_
      exact hk (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hki.symm⟩)
    simp [hz]

@[simp] theorem wirtMonomial_midxExtend {q n : ℕ} (e : Fin q ↪ Fin n) (α β : Fin q → ℕ)
    (ζ : Cn q) :
    wirtMonomial (midxExtend e α) (midxExtend e β) (coordEmbedCLM e ζ) =
      wirtMonomial α β ζ := by
  unfold wirtMonomial
  congr 1
  · rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => by
        rw [coordEmbedCLM_apply_embed, midxExtend_apply_embed]
    · intro k _ hk
      have hz : midxExtend e α k = 0 := by
        refine midxExtend_apply_of_forall_ne e α fun i hki => ?_
        exact hk (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hki.symm⟩)
      simp [hz]
  · rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => by
        rw [coordEmbedCLM_apply_embed, midxExtend_apply_embed]
    · intro k _ hk
      have hz : midxExtend e β k = 0 := by
        refine midxExtend_apply_of_forall_ne e β fun i hki => ?_
        exact hk (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hki.symm⟩)
      simp [hz]

theorem dz_comp_coordEmbedCLM {q n : ℕ} (e : Fin q ↪ Fin n) {F : Cn n → ℂ} {ζ : Cn q}
    (hF : DifferentiableAt ℝ F (coordEmbedCLM e ζ)) (i : Fin q) :
    dz i (fun w => F (coordEmbedCLM e w)) ζ = dz (e i) F (coordEmbedCLM e ζ) := by
  let L : Cn q →L[ℝ] Cn n := (coordEmbedCLM e).restrictScalars ℝ
  have hfderiv : ∀ v : Cn q,
      fderiv ℝ (fun w => F (coordEmbedCLM e w)) ζ v =
        fderiv ℝ F (coordEmbedCLM e ζ) (coordEmbedCLM e v) := by
    intro v
    have hcomp : HasFDerivAt (fun w => F (coordEmbedCLM e w))
        ((fderiv ℝ F (coordEmbedCLM e ζ)).comp L) ζ :=
      hF.hasFDerivAt.comp ζ L.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  simp only [dz, dzDir, hfderiv, map_smul, coordEmbedCLM_e]

theorem dzbar_comp_coordEmbedCLM {q n : ℕ} (e : Fin q ↪ Fin n) {F : Cn n → ℂ} {ζ : Cn q}
    (hF : DifferentiableAt ℝ F (coordEmbedCLM e ζ)) (i : Fin q) :
    dzbar i (fun w => F (coordEmbedCLM e w)) ζ = dzbar (e i) F (coordEmbedCLM e ζ) := by
  let L : Cn q →L[ℝ] Cn n := (coordEmbedCLM e).restrictScalars ℝ
  have hfderiv : ∀ v : Cn q,
      fderiv ℝ (fun w => F (coordEmbedCLM e w)) ζ v =
        fderiv ℝ F (coordEmbedCLM e ζ) (coordEmbedCLM e v) := by
    intro v
    have hcomp : HasFDerivAt (fun w => F (coordEmbedCLM e w))
        ((fderiv ℝ F (coordEmbedCLM e ζ)).comp L) ζ :=
      hF.hasFDerivAt.comp ζ L.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  simp only [dzbar, dzbarDir, hfderiv, map_smul, coordEmbedCLM_e]

private theorem exists_pos_of_midxAbs_eq_succ {q k : ℕ} {α : Fin q → ℕ}
    (h : midxAbs α = k + 1) : ∃ i : Fin q, 1 ≤ α i := by
  by_contra hall
  push Not at hall
  have h0 : midxAbs α = 0 :=
    Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.mp (hall i)
  omega

private theorem wirt_comp_coordEmbedCLM_aux {q n : ℕ} (e : Fin q ↪ Fin n) :
    ∀ (k : ℕ) {α β : Fin q → ℕ}, midxAbs α + midxAbs β = k →
      ∀ {U : Set (Cn n)}, IsOpen U →
      ∀ {F : Cn n → ℂ}, ContDiffOn ℝ (k : ℕ) F U →
      ∀ {ζ : Cn q}, coordEmbedCLM e ζ ∈ U →
        wirt α β (fun w => F (coordEmbedCLM e w)) ζ =
          wirt (midxExtend e α) (midxExtend e β) F (coordEmbedCLM e ζ)
  | 0, α, β, hk, _, _, F, _, ζ, _ => by
    have hα0 : α = 0 := funext fun i => by
      have : α i ≤ midxAbs α :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
      change α i = 0
      omega
    have hβ0 : β = 0 := funext fun i => by
      have : β i ≤ midxAbs β :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (β j)) (Finset.mem_univ i)
      change β i = 0
      omega
    subst hα0; subst hβ0
    simp
  | k + 1, α, β, hk, U, hU, F, hF, ζ, hζ => by
    let L : Cn q →L[ℝ] Cn n := (coordEmbedCLM e).restrictScalars ℝ
    set V : Set (Cn q) := coordEmbedCLM e ⁻¹' U
    have hV : IsOpen V := hU.preimage L.continuous
    have hζV : ζ ∈ V := hζ
    have hg_cd : ContDiffOn ℝ (k + 1 : ℕ) (fun w => F (coordEmbedCLM e w)) V :=
      hF.comp L.contDiff.contDiffOn (fun _ hw => hw)
    by_cases hα_pos : 0 < midxAbs α
    · obtain ⟨i, hi⟩ := exists_pos_of_midxAbs_eq_succ (k := midxAbs α - 1)
        (Nat.sub_add_cancel hα_pos).symm
      set α' : Fin q → ℕ := α - Pi.single i 1
      have hα_eq : α = α' + Pi.single i 1 := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [α']; omega
        · simp [α', Pi.single_eq_of_ne hji]
      have hk' : midxAbs α' + midxAbs β = k := by
        have := midxAbs_add_single α' i
        rw [← hα_eq] at this
        omega
      rw [hα_eq, ← dz_wirt i (by rwa [hk'] : ContDiffOn ℝ (midxAbs α' + midxAbs β + 1 : ℕ) _ V)
        hV hζV]
      have hev : wirt α' β (fun w => F (coordEmbedCLM e w)) =ᶠ[nhds ζ]
          fun w => wirt (midxExtend e α') (midxExtend e β) F (coordEmbedCLM e w) := by
        filter_upwards [hV.mem_nhds hζV] with w hw
        exact wirt_comp_coordEmbedCLM_aux e k hk' hU (hF.of_le (by norm_cast; omega)) hw
      rw [dz_congr_of_eventuallyEq hev i]
      have hF_wirt_cd : ContDiffOn ℝ (1 : ℕ) (wirt (midxExtend e α') (midxExtend e β) F) U := by
        refine wirt_contDiffOn (r := 1) ?_ hU
        rw [midxAbs_midxExtend, midxAbs_midxExtend, hk']
        convert hF using 2; omega
      have hF_diff : DifferentiableAt ℝ (wirt (midxExtend e α') (midxExtend e β) F)
          (coordEmbedCLM e ζ) :=
        (hF_wirt_cd.contDiffAt (hU.mem_nhds hζ)).differentiableAt (by simp)
      rw [dz_comp_coordEmbedCLM e hF_diff i, dz_wirt (e i)
        (by rw [midxAbs_midxExtend, midxAbs_midxExtend, hk']; exact hF) hU hζ,
        ← midxExtend_single, ← midxExtend_add]
    · have hα0 : midxAbs α = 0 := by omega
      have hβ_eq_succ : midxAbs β = k + 1 := by omega
      obtain ⟨i, hi⟩ := exists_pos_of_midxAbs_eq_succ hβ_eq_succ
      set β' : Fin q → ℕ := β - Pi.single i 1
      have hβ_eq : β = β' + Pi.single i 1 := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [β']; omega
        · simp [β', Pi.single_eq_of_ne hji]
      have hk' : midxAbs α + midxAbs β' = k := by
        have := midxAbs_add_single β' i
        rw [← hβ_eq] at this
        omega
      rw [hβ_eq, ← dzbar_wirt i (by rwa [hk'] : ContDiffOn ℝ (midxAbs α + midxAbs β' + 1 : ℕ) _ V)
        hV hζV]
      have hev : wirt α β' (fun w => F (coordEmbedCLM e w)) =ᶠ[nhds ζ]
          fun w => wirt (midxExtend e α) (midxExtend e β') F (coordEmbedCLM e w) := by
        filter_upwards [hV.mem_nhds hζV] with w hw
        exact wirt_comp_coordEmbedCLM_aux e k hk' hU (hF.of_le (by norm_cast; omega)) hw
      rw [dzbar_congr_of_eventuallyEq hev i]
      have hF_wirt_cd : ContDiffOn ℝ (1 : ℕ) (wirt (midxExtend e α) (midxExtend e β') F) U := by
        refine wirt_contDiffOn (r := 1) ?_ hU
        rw [midxAbs_midxExtend, midxAbs_midxExtend, hk']
        convert hF using 2; omega
      have hF_diff : DifferentiableAt ℝ (wirt (midxExtend e α) (midxExtend e β') F)
          (coordEmbedCLM e ζ) :=
        (hF_wirt_cd.contDiffAt (hU.mem_nhds hζ)).differentiableAt (by simp)
      rw [dzbar_comp_coordEmbedCLM e hF_diff i, dzbar_wirt (e i)
        (by rw [midxAbs_midxExtend, midxAbs_midxExtend, hk']; exact hF) hU hζ,
        ← midxExtend_single, ← midxExtend_add]

/-- Iterated Wirtinger derivative of a coordinate-subspace restriction `w ↦ F (coordEmbedCLM e w)`
equals the extended multi-index Wirtinger derivative of `F` at `coordEmbedCLM e ζ`. -/
theorem wirt_comp_coordEmbedCLM {q n : ℕ} (e : Fin q ↪ Fin n) (α β : Fin q → ℕ)
    {U : Set (Cn n)} (hU : IsOpen U)
    {F : Cn n → ℂ} (hF : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) F U)
    {ζ : Cn q} (hζ : coordEmbedCLM e ζ ∈ U) :
    wirt α β (fun w => F (coordEmbedCLM e w)) ζ =
      wirt (midxExtend e α) (midxExtend e β) F (coordEmbedCLM e ζ) :=
  wirt_comp_coordEmbedCLM_aux e (midxAbs α + midxAbs β) rfl hU hF hζ

/-- Tail-slice / coordinate-subspace Taylor formula around `0` (tailored directly to `c87:lem:5.1`
Step 2, where `g(ζ) = r₁(0, ζ)` on `ℂ^q` is expanded up to order `m` with pure-tail multi-indices
`midxExtend e α`, `midxExtend e β`). -/
theorem taylorWirtinger_coordEmbed_of_bound {q n m : ℕ} (e : Fin q ↪ Fin n)
    {U : Set (Cn n)} (hU : IsOpen U)
    {F : Cn n → ℂ} (hF : ContDiffOn ℝ (m + 1 : ℕ) F U)
    {ζ : Cn q} (hseg : ∀ u ∈ segment ℝ (0 : Cn q) ζ, coordEmbedCLM e u ∈ U)
    {η M : ℝ} (hη0 : 0 ≤ η) (hη : ∀ i : Fin q, ‖ζ i‖ ≤ η)
    (hM : ∀ u ∈ segment ℝ (0 : Cn q) ζ, ∀ α β : Fin q → ℕ,
      midxAbs α + midxAbs β = m + 1 →
        ‖wirt (midxExtend e α) (midxExtend e β) F (coordEmbedCLM e u)‖ ≤ M) :
    ‖F (coordEmbedCLM e ζ) - ∑ p ∈ biMidxLe q m,
        (wirt (midxExtend e p.1) (midxExtend e p.2) F 0 /
          ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) * wirtMonomial p.1 p.2 ζ‖ ≤
      ((2 * q : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * M * η ^ (m + 1) := by
  let L : Cn q →L[ℝ] Cn n := (coordEmbedCLM e).restrictScalars ℝ
  set V : Set (Cn q) := coordEmbedCLM e ⁻¹' U
  have hV : IsOpen V := hU.preimage L.continuous
  have hg : ContDiffOn ℝ (m + 1 : ℕ) (fun w => F (coordEmbedCLM e w)) V :=
    hF.comp L.contDiff.contDiffOn (fun _ hw => hw)
  have h0_mem : coordEmbedCLM e (0 : Cn q) ∈ U := hseg 0 (left_mem_segment ℝ 0 ζ)
  have hmain := taylorWirtinger_zero_of_bound (M := M) hV hg hseg hη0 hη fun u hu α β hαβ => by
    rw [wirt_comp_coordEmbedCLM e α β hU (by rwa [hαβ]) (hseg u hu)]
    exact hM u hu α β hαβ
  have hsum : (∑ p ∈ biMidxLe q m,
      (wirt p.1 p.2 (fun w => F (coordEmbedCLM e w)) 0 /
        ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) * wirtMonomial p.1 p.2 ζ) =
      ∑ p ∈ biMidxLe q m,
        (wirt (midxExtend e p.1) (midxExtend e p.2) F 0 /
          ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) * wirtMonomial p.1 p.2 ζ := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_biMidxLe] at hp
    have hw := wirt_comp_coordEmbedCLM e p.1 p.2 hU
      (hF.of_le (by norm_cast; omega)) h0_mem
    rw [map_zero] at hw
    rw [hw]
  rwa [hsum] at hmain

/-! ### 5. Shifted-jet Taylor expansion and exponential bound (`c87:aux:W7a-uniform-from-jets`) -/

private theorem wirt_wirt_of_contDiffOn_aux {N : ℕ} :
    ∀ (k : ℕ) {μ ν : Fin N → ℕ}, midxAbs μ + midxAbs ν = k →
      ∀ (α β : Fin N → ℕ) {U : Set (Cn N)}, IsOpen U →
      ∀ {f : Cn N → ℂ}, ContDiffOn ℝ ((midxAbs α + midxAbs β) + k : ℕ) f U →
      ∀ {x : Cn N}, x ∈ U →
        wirt μ ν (wirt α β f) x = wirt (α + μ) (β + ν) f x
  | 0, μ, ν, hk, α, β, _, _, f, _, x, _ => by
    have hμ0 : μ = 0 := funext fun i => by
      have : μ i ≤ midxAbs μ :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
      change μ i = 0
      omega
    have hν0 : ν = 0 := funext fun i => by
      have : ν i ≤ midxAbs ν :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (ν j)) (Finset.mem_univ i)
      change ν i = 0
      omega
    subst hμ0; subst hν0
    simp
  | k + 1, μ, ν, hk, α, β, U, hU, f, hf, x, hx => by
    have hwirt_cd : ContDiffOn ℝ (k + 1 : ℕ) (wirt α β f) U := by
      refine wirt_contDiffOn (r := k + 1) ?_ hU
      convert hf using 2; omega
    by_cases hμ_pos : 0 < midxAbs μ
    · obtain ⟨i, hi⟩ := exists_pos_of_midxAbs_eq_succ (k := midxAbs μ - 1)
        (Nat.sub_add_cancel hμ_pos).symm
      set μ' : Fin N → ℕ := μ - Pi.single i 1
      have hμ_eq : μ = μ' + Pi.single i 1 := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [μ']; omega
        · simp [μ', Pi.single_eq_of_ne hji]
      have hk' : midxAbs μ' + midxAbs ν = k := by
        have := midxAbs_add_single μ' i
        rw [← hμ_eq] at this
        omega
      rw [hμ_eq, ← dz_wirt i (by rwa [hk']) hU hx]
      have hev : wirt μ' ν (wirt α β f) =ᶠ[nhds x] wirt (α + μ') (β + ν) f := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact wirt_wirt_of_contDiffOn_aux k hk' α β hU (hf.of_le (by norm_cast; omega)) hy
      rw [dz_congr_of_eventuallyEq hev i, dz_wirt i ?_ hU hx]
      · have hassoc : (α + μ') + Pi.single i 1 = α + (μ' + Pi.single i 1) := by
          funext j; simp [add_assoc]
        rw [hassoc]
      · have htot : midxAbs (α + μ') + midxAbs (β + ν) + 1 = (midxAbs α + midxAbs β) + (k + 1) := by
          have h1 : midxAbs (α + μ') = midxAbs α + midxAbs μ' := by
            simp [midxAbs, Finset.sum_add_distrib]
          have h2 : midxAbs (β + ν) = midxAbs β + midxAbs ν := by
            simp [midxAbs, Finset.sum_add_distrib]
          omega
        rwa [htot]
    · have hμ0 : midxAbs μ = 0 := by omega
      have hν_eq_succ : midxAbs ν = k + 1 := by omega
      obtain ⟨i, hi⟩ := exists_pos_of_midxAbs_eq_succ hν_eq_succ
      set ν' : Fin N → ℕ := ν - Pi.single i 1
      have hν_eq : ν = ν' + Pi.single i 1 := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [ν']; omega
        · simp [ν', Pi.single_eq_of_ne hji]
      have hk' : midxAbs μ + midxAbs ν' = k := by
        have := midxAbs_add_single ν' i
        rw [← hν_eq] at this
        omega
      rw [hν_eq, ← dzbar_wirt i (by rwa [hk']) hU hx]
      have hev : wirt μ ν' (wirt α β f) =ᶠ[nhds x] wirt (α + μ) (β + ν') f := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact wirt_wirt_of_contDiffOn_aux k hk' α β hU (hf.of_le (by norm_cast; omega)) hy
      rw [dzbar_congr_of_eventuallyEq hev i, dzbar_wirt i ?_ hU hx]
      · have hassoc : (β + ν') + Pi.single i 1 = β + (ν' + Pi.single i 1) := by
          funext j; simp [add_assoc]
        rw [hassoc]
      · have htot : midxAbs (α + μ) + midxAbs (β + ν') + 1 = (midxAbs α + midxAbs β) + (k + 1) := by
          have h1 : midxAbs (α + μ) = midxAbs α + midxAbs μ := by
            simp [midxAbs, Finset.sum_add_distrib]
          have h2 : midxAbs (β + ν') = midxAbs β + midxAbs ν' := by
            simp [midxAbs, Finset.sum_add_distrib]
          omega
        rwa [htot]

/-- Finite-regularity composition of Wirtinger multi-index operators:
`D^μ D̄^ν (D^α D̄^β f) = D^{α+μ} D̄^{β+ν} f` for `f ∈ C^{|α|+|β|+|μ|+|ν|}(U)`. -/
theorem wirt_wirt_of_contDiffOn {N : ℕ} (μ ν α β : Fin N → ℕ) {f : Cn N → ℂ} {U : Set (Cn N)}
    (hf : ContDiffOn ℝ ((midxAbs α + midxAbs β) + (midxAbs μ + midxAbs ν) : ℕ) f U)
    (hU : IsOpen U) {x : Cn N} (hx : x ∈ U) :
    wirt μ ν (wirt α β f) x = wirt (α + μ) (β + ν) f x :=
  wirt_wirt_of_contDiffOn_aux (midxAbs μ + midxAbs ν) rfl α β hU hf hx

/-- Taylor expansion of an iterated Wirtinger derivative `h = D^α D̄^β f` up to order `m` around `z₀`,
rewriting jets and remainder derivatives directly as `D^{α+μ} D̄^{β+κ} f` (`c87:aux:W7a-uniform-from-jets`
Step 2). -/
theorem taylorWirtinger_wirt_of_bound {N m : ℕ} (α β : Fin N → ℕ)
    {U : Set (Cn N)} (hU : IsOpen U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ ((midxAbs α + midxAbs β) + (m + 1) : ℕ) f U)
    {z₀ z : Cn N} (hseg : segment ℝ z₀ z ⊆ U)
    {η M : ℝ} (hη0 : 0 ≤ η) (hη : ∀ j : Fin N, ‖(z - z₀) j‖ ≤ η)
    (hM : ∀ u ∈ segment ℝ z₀ z, ∀ μ κ : Fin N → ℕ,
      midxAbs μ + midxAbs κ = m + 1 → ‖wirt (α + μ) (β + κ) f u‖ ≤ M) :
    ‖wirt α β f z - ∑ p ∈ biMidxLe N m,
        (wirt (α + p.1) (β + p.2) f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          wirtMonomial p.1 p.2 (z - z₀)‖ ≤
      ((2 * N : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * M * η ^ (m + 1) := by
  have hh : ContDiffOn ℝ (m + 1 : ℕ) (wirt α β f) U := by
    refine wirt_contDiffOn (r := m + 1) ?_ hU
    convert hf using 2; omega
  have hz₀U : z₀ ∈ U := hseg (left_mem_segment ℝ z₀ z)
  have hmain := taylorWirtinger_of_bound (M := M) hU hh hseg hη0 hη fun u hu μ κ hμκ => by
    rw [wirt_wirt_of_contDiffOn μ κ α β (by rwa [hμκ]) hU (hseg hu)]
    exact hM u hu μ κ hμκ
  have hsum : (∑ p ∈ biMidxLe N m,
      (wirt p.1 p.2 (wirt α β f) z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
        wirtMonomial p.1 p.2 (z - z₀)) =
      ∑ p ∈ biMidxLe N m,
        (wirt (α + p.1) (β + p.2) f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          wirtMonomial p.1 p.2 (z - z₀) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_biMidxLe] at hp
    rw [wirt_wirt_of_contDiffOn p.1 p.2 α β (hf.of_le (by norm_cast; omega)) hU hz₀U]
  rwa [hsum] at hmain

/-- Exact multinomial partial-sum identity:
`∑_{|μ|+|κ| ≤ m} η^{|μ|+|κ|} / (μ! κ!) = ∑_{j=0}^m (2 N η)^j / j!`. -/
theorem sum_biMidxLe_pow_div_midxFact_eq (N m : ℕ) (η : ℝ) :
    (∑ p ∈ biMidxLe N m,
        η ^ (midxAbs p.1 + midxAbs p.2) / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) =
      ∑ j ∈ Finset.range (m + 1), (2 * N * η) ^ j / (j.factorial : ℝ) := by
  rw [sum_biMidxLe_eq_sum_range (fun μ κ =>
    η ^ (midxAbs μ + midxAbs κ) / ((midxFact μ : ℝ) * (midxFact κ : ℝ)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : (∑ p ∈ biMidxEq N j,
      η ^ (midxAbs p.1 + midxAbs p.2) / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) =
      η ^ j * ∑ p ∈ biMidxEq N j, (1 : ℝ) / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_biMidxEq] at hp
    rw [hp]
    ring
  rw [hinner, sum_biMidxEq_inv_midxFact, ← mul_div_assoc, ← mul_pow]
  ring

/-- Exponential majorant `∑_{|μ|+|κ| ≤ m} η^{|μ|+|κ|} / (μ! κ!) ≤ exp (2 N η)` for `0 ≤ η`
(`c87:aux:W7a-uniform-from-jets` Step 3). -/
theorem sum_biMidxLe_pow_div_midxFact_le_exp (N m : ℕ) {η : ℝ} (hη0 : 0 ≤ η) :
    (∑ p ∈ biMidxLe N m,
        η ^ (midxAbs p.1 + midxAbs p.2) / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) ≤
      Real.exp (2 * N * η) := by
  rw [sum_biMidxLe_pow_div_midxFact_eq]
  exact Real.sum_le_exp_of_nonneg (by positivity) (m + 1)

/-- Combined jet + remainder bound for `D^α D̄^β f(z)` (`c87:aux:W7a-uniform-from-jets` Steps 2–3):
if `‖D^{α+μ} D̄^{β+κ} f z₀‖ ≤ K₀` for `|μ| + |κ| ≤ m` and `‖D^{α+μ} D̄^{β+κ} f u‖ ≤ K₁` along
`[z₀, z]` for `|μ| + |κ| = m + 1`, with `∀ j, ‖(z - z₀) j‖ ≤ η`, then
`‖D^α D̄^β f z‖ ≤ K₀ * exp (2 N η) + ((2N)^{m+1} / (m+1)!) * K₁ * η^{m+1}`. -/
theorem taylorWirtinger_wirt_norm_le_exp {N m : ℕ} (α β : Fin N → ℕ)
    {U : Set (Cn N)} (hU : IsOpen U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ ((midxAbs α + midxAbs β) + (m + 1) : ℕ) f U)
    {z₀ z : Cn N} (hseg : segment ℝ z₀ z ⊆ U)
    {η K₀ K₁ : ℝ} (hη0 : 0 ≤ η) (hη : ∀ j : Fin N, ‖(z - z₀) j‖ ≤ η)
    (hK₀ : 0 ≤ K₀)
    (hjet : ∀ μ κ : Fin N → ℕ,
      midxAbs μ + midxAbs κ ≤ m → ‖wirt (α + μ) (β + κ) f z₀‖ ≤ K₀)
    (hrem : ∀ u ∈ segment ℝ z₀ z, ∀ μ κ : Fin N → ℕ,
      midxAbs μ + midxAbs κ = m + 1 → ‖wirt (α + μ) (β + κ) f u‖ ≤ K₁) :
    ‖wirt α β f z‖ ≤
      K₀ * Real.exp (2 * N * η) +
        ((2 * N : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * K₁ * η ^ (m + 1) := by
  set S : ℂ := ∑ p ∈ biMidxLe N m,
    (wirt (α + p.1) (β + p.2) f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
      wirtMonomial p.1 p.2 (z - z₀)
  have hrem_le := taylorWirtinger_wirt_of_bound α β hU hf hseg hη0 hη hrem
  have hS_le : ‖S‖ ≤ K₀ * Real.exp (2 * N * η) := by
    calc ‖S‖
        ≤ ∑ p ∈ biMidxLe N m,
            ‖(wirt (α + p.1) (β + p.2) f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
              wirtMonomial p.1 p.2 (z - z₀)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ biMidxLe N m,
            K₀ * (η ^ (midxAbs p.1 + midxAbs p.2) /
              ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [mem_biMidxLe] at hp
          simp only [norm_mul, norm_div, Complex.norm_natCast]
          have h1 := hjet p.1 p.2 hp
          have h2 := norm_wirtMonomial_le_pow p.1 p.2 hη
          have hden_pos : 0 < (midxFact p.1 : ℝ) * (midxFact p.2 : ℝ) :=
            mul_pos (by exact_mod_cast midxFact_pos p.1) (by exact_mod_cast midxFact_pos p.2)
          calc (‖wirt (α + p.1) (β + p.2) f z₀‖ / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) *
                ‖wirtMonomial p.1 p.2 (z - z₀)‖
              ≤ (K₀ / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) *
                  η ^ (midxAbs p.1 + midxAbs p.2) :=
                mul_le_mul (div_le_div_of_nonneg_right h1 hden_pos.le) h2
                  (norm_nonneg _) (div_nonneg hK₀ hden_pos.le)
            _ = K₀ * (η ^ (midxAbs p.1 + midxAbs p.2) /
                  ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) := by ring
      _ = K₀ * ∑ p ∈ biMidxLe N m,
            η ^ (midxAbs p.1 + midxAbs p.2) / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ K₀ * Real.exp (2 * N * η) :=
          mul_le_mul_of_nonneg_left (sum_biMidxLe_pow_div_midxFact_le_exp N m hη0) hK₀
  calc ‖wirt α β f z‖
      = ‖S + (wirt α β f z - S)‖ := by rw [add_sub_cancel]
    _ ≤ ‖S‖ + ‖wirt α β f z - S‖ := norm_add_le _ _
    _ ≤ K₀ * Real.exp (2 * N * η) +
          ((2 * N : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * K₁ * η ^ (m + 1) :=
        add_le_add hS_le hrem_le

end Catlin.Cited
