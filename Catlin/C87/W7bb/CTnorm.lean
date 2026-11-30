import Catlin.C87.W7a1.Notation
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.WirtingerChain

/-!
# Catlin.C87.W7bb.CTnorm

Holomorphic `C^T(K)` supremum seminorms, coordinate `ℓ^∞` norms, closed polydiscs `P̄_ρ`, and
first-derivative seminorms `[f]_{1, ρ}` for Chapter W7bb (Catlin 1987, §7 (II): Theorems 7.3 and
7.4, blueprint convention `c87:aux:W7b-CT-norm`):

* `W7b.supNorm`: the coordinate `ℓ^∞` norm `|z|_∞ = max_j ‖z j‖` on `ℂⁿ = Cn n`
  (`rfl`-aligned with `Catlin.Cited.cnSupNorm`).
* `W7b.polydisc ρ` (`P_ρ`) and `W7b.closedPolydisc ρ` (`P̄_ρ = {|z|_∞ ≤ ρ}`), `rfl`-aligned with
  `Catlin.C87.polydiscR n ρ` and `Catlin.C87.closedPolydiscR n ρ`, together with compactness,
  convexity, and inclusion lemmas.
* `Catlin.C87.W7b.CTnorm`: primary convention node `‖f‖_{C^T(K)} = max_{1 ≤ i ≤ n} max_{|ν| ≤ T}
  sup_{z ∈ K} ‖∂_z^ν f_i(z)‖` for maps `f : ℂⁿ → ℂⁿ` on `K ⊆ ℂⁿ`, with `CTnormPolydisc`,
  `C1seminorm` (`[f]_{1, ρ}`), and scalar companions `CTnormScalar` / `fullCTnormScalar`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.C87 Catlin.Standard.Calculus

namespace Catlin.C87.W7b

/-! ### 1. Coordinate `ℓ^∞` norm `|z|_∞` and closed polydiscs `P̄_ρ` -/

/-- Coordinate `ℓ^∞` norm `|z|_∞ := max_j ‖z j‖` on `ℂⁿ = Cn n` (`0` when `n = 0`), re-exporting
`Catlin.Cited.cnSupNorm` from `Catlin.Cited.TaylorWirtinger` (`c87:aux:W7b-CT-norm`). -/
noncomputable abbrev supNorm {n : ℕ} (z : Cn n) : ℝ :=
  Catlin.Cited.cnSupNorm z

/-- Open polydisc `P_ρ = {z ∈ ℂⁿ : ∀ j, ‖z j‖ < ρ}` (`rfl`-aligned with `polydiscR n ρ`). -/
abbrev polydisc (n : ℕ) (ρ : ℝ) : Set (Cn n) :=
  polydiscR n ρ

/-- Closed polydisc `P̄_ρ = {z ∈ ℂⁿ : ∀ j, ‖z j‖ ≤ ρ}` (`rfl`-aligned with `closedPolydiscR n ρ`). -/
abbrev closedPolydisc (n : ℕ) (ρ : ℝ) : Set (Cn n) :=
  closedPolydiscR n ρ

section PolydiscAndSupNormAPI

variable {n : ℕ}

theorem mem_closedPolydiscR_iff_supNorm_le {ρ : ℝ} (hρ : 0 ≤ ρ) {z : Cn n} :
    z ∈ closedPolydiscR n ρ ↔ supNorm z ≤ ρ :=
  (Catlin.Cited.cnSupNorm_le_iff hρ).symm

theorem supNorm_le_of_mem_closedPolydiscR {ρ : ℝ} (hρ : 0 ≤ ρ) {z : Cn n}
    (hz : z ∈ closedPolydiscR n ρ) : supNorm z ≤ ρ :=
  (mem_closedPolydiscR_iff_supNorm_le hρ).mp hz

theorem zero_mem_closedPolydiscR {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Cn n) ∈ closedPolydiscR n ρ := by
  intro j
  simpa using hρ

theorem nonempty_closedPolydiscR {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (closedPolydiscR n ρ).Nonempty :=
  ⟨0, zero_mem_closedPolydiscR hρ⟩

theorem closedPolydiscR_eq_empty_of_neg (hn : 0 < n) {ρ : ℝ} (hρ : ρ < 0) :
    closedPolydiscR n ρ = ∅ := by
  ext z
  simp only [mem_closedPolydiscR, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨⟨0, hn⟩, not_le_of_gt (lt_of_lt_of_le hρ (norm_nonneg _))⟩

@[simp] theorem closedPolydiscR_dim_zero (ρ : ℝ) :
    closedPolydiscR 0 ρ = Set.univ := by
  ext z
  simp [closedPolydiscR]

theorem closedPolydiscR_mono {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    closedPolydiscR n ρ₁ ⊆ closedPolydiscR n ρ₂ :=
  fun _ hz j => (hz j).trans hρ

theorem closedPolydiscR_subset_polydiscR_of_lt {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) :
    closedPolydiscR n ρ₁ ⊆ polydiscR n ρ₂ :=
  fun _ hz j => lt_of_le_of_lt (hz j) hρ

theorem convex_closedPolydiscR (ρ : ℝ) : Convex ℝ (closedPolydiscR n ρ) := by
  intro x hx y hy a b ha hb hab j
  have hcoord : (a • x + b • y) j = a • x j + b • y j := rfl
  rw [hcoord]
  calc ‖a • x j + b • y j‖
      ≤ ‖a • x j‖ + ‖b • y j‖ := norm_add_le _ _
    _ = a * ‖x j‖ + b * ‖y j‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ρ + b * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
          (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = ρ := by linear_combination ρ * hab

theorem norm_le_sqrt_mul_supNorm (z : Cn n) :
    ‖z‖ ≤ Real.sqrt (n : ℝ) * supNorm z := by
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * supNorm z) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc (∑ j : Fin n, ‖z j‖ ^ 2)
        ≤ ∑ _ : Fin n, supNorm z ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _)
            (Catlin.Cited.norm_coord_le_cnSupNorm z j) 2
      _ = (n : ℝ) * supNorm z ^ 2 := by simp
  have hnn : 0 ≤ Real.sqrt (n : ℝ) * supNorm z :=
    mul_nonneg (Real.sqrt_nonneg _) (Catlin.Cited.cnSupNorm_nonneg z)
  nlinarith [norm_nonneg z]

theorem isBounded_closedPolydiscR (ρ : ℝ) :
    Bornology.IsBounded (closedPolydiscR n ρ) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Cn n)]
  refine ⟨Real.sqrt (n : ℝ) * max ρ 0, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz' : z ∈ closedPolydiscR n (max ρ 0) :=
    closedPolydiscR_mono (le_max_left ρ 0) hz
  have hsup : supNorm z ≤ max ρ 0 :=
    supNorm_le_of_mem_closedPolydiscR (le_max_right ρ 0) hz'
  exact (norm_le_sqrt_mul_supNorm z).trans
    (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _))

/-- Every closed polydisc `closedPolydiscR n ρ` is compact in `ℂⁿ`. -/
theorem isCompact_closedPolydiscR (ρ : ℝ) :
    IsCompact (closedPolydiscR n ρ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_closedPolydiscR ρ)
    (isBounded_closedPolydiscR ρ)

theorem supNorm_sub_le (u v : Cn n) :
    supNorm (u - v) ≤ supNorm u + supNorm v := by
  simpa [sub_eq_add_neg] using Catlin.Cited.cnSupNorm_add_le u (-v)

end PolydiscAndSupNormAPI

/-! ### 2. Primary convention `CTnorm` and companions -/

/-- [c87:aux:W7b-CT-norm] Holomorphic `C^T(K)` supremum seminorm
`‖f‖_{C^T(K)} := max_{1 ≤ i ≤ n} max_{|ν| ≤ T} sup_{z ∈ K} ‖∂_z^ν f_i(z)‖` of a map
`f : ℂⁿ → ℂⁿ` on a set `K ⊆ ℂⁿ` (Catlin 1987, §7, Convention 31.1). -/
noncomputable def CTnorm {n : ℕ} (T : ℕ) (K : Set (Cn n)) (f : Cn n → Cn n) : ℝ :=
  (((Finset.univ : Finset (Fin n)).sup fun i =>
    (midxLe (Fin n) T).sup fun ν =>
      Real.toNNReal (sSup ((fun z => ‖wirt ν 0 (fun w => f w i) z‖) '' K)) : NNReal) : ℝ)

/-- Closed-polydisc specialization `‖f‖_{C^T(P̄_ρ)}` of `CTnorm`. -/
noncomputable abbrev CTnormPolydisc {n : ℕ} (T : ℕ) (ρ : ℝ) (f : Cn n → Cn n) : ℝ :=
  CTnorm T (closedPolydiscR n ρ) f

/-- First-order holomorphic Jacobian supremum `[f]_{1, K} := max_{i, j} sup_{z ∈ K} ‖∂_{z_j} f_i(z)‖`
appearing in `c87:aux:W7b-near-id-comp`(d) and `c87:aux:W7b-tower-domains`(e). -/
noncomputable def C1seminorm {n : ℕ} (K : Set (Cn n)) (f : Cn n → Cn n) : ℝ :=
  (((Finset.univ : Finset (Fin n)).sup fun i =>
    (Finset.univ : Finset (Fin n)).sup fun j =>
      Real.toNNReal (sSup ((fun z => ‖dz j (fun w => f w i) z‖) '' K)) : NNReal) : ℝ)

/-- Closed-polydisc specialization `[f]_{1, ρ} := C1seminorm (P̄_ρ) f`. -/
noncomputable abbrev C1seminormPolydisc {n : ℕ} (ρ : ℝ) (f : Cn n → Cn n) : ℝ :=
  C1seminorm (closedPolydiscR n ρ) f

/-- Scalar holomorphic `C^T(K)` seminorm `max_{|ν| ≤ T} sup_{z ∈ K} ‖∂_z^ν g(z)‖`. -/
noncomputable def CTnormScalar {n : ℕ} (T : ℕ) (K : Set (Cn n)) (g : Cn n → ℂ) : ℝ :=
  (((midxLe (Fin n) T).sup fun ν =>
    Real.toNNReal (sSup ((fun z => ‖wirt ν 0 g z‖) '' K)) : NNReal) : ℝ)

/-- Full Wirtinger `C^T(K)` seminorm `max_{|α|+|β| ≤ T} sup_{z ∈ K} ‖D^α D̄^β g(z)‖` for scalar
functions `g : ℂⁿ → ℂ` (used for real smooth `f` via `cplx f` in `c87:aux:W7b-N1` and
`c87:aux:W7b-N2`). -/
noncomputable def fullCTnormScalar {n : ℕ} (T : ℕ) (K : Set (Cn n)) (g : Cn n → ℂ) : ℝ :=
  (((biMidxLe n T).sup fun p =>
    Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 g z‖) '' K)) : NNReal) : ℝ)

/-! ### 3. Basic & structural API for `CTnorm`, `C1seminorm`, and scalar companions -/

section CTnormAPI

variable {n : ℕ}

theorem CTnorm_nonneg (T : ℕ) (K : Set (Cn n)) (f : Cn n → Cn n) :
    0 ≤ CTnorm T K f :=
  NNReal.coe_nonneg _

theorem C1seminorm_nonneg (K : Set (Cn n)) (f : Cn n → Cn n) :
    0 ≤ C1seminorm K f :=
  NNReal.coe_nonneg _

theorem CTnormScalar_nonneg (T : ℕ) (K : Set (Cn n)) (g : Cn n → ℂ) :
    0 ≤ CTnormScalar T K g :=
  NNReal.coe_nonneg _

theorem fullCTnormScalar_nonneg (T : ℕ) (K : Set (Cn n)) (g : Cn n → ℂ) :
    0 ≤ fullCTnormScalar T K g :=
  NNReal.coe_nonneg _

@[simp] theorem CTnorm_empty (T : ℕ) (f : Cn n → Cn n) :
    CTnorm T ∅ f = 0 := by
  simp [CTnorm]

@[simp] theorem CTnorm_dim_zero (T : ℕ) (K : Set (Cn 0)) (f : Cn 0 → Cn 0) :
    CTnorm T K f = 0 := by
  simp [CTnorm]

@[simp] theorem C1seminorm_empty (f : Cn n → Cn n) :
    C1seminorm ∅ f = 0 := by
  simp [C1seminorm]

@[simp] theorem C1seminorm_dim_zero (K : Set (Cn 0)) (f : Cn 0 → Cn 0) :
    C1seminorm K f = 0 := by
  simp [C1seminorm]

private theorem wirt_zero_fn (ν β : Fin n → ℕ) :
    wirt ν β (0 : Cn n → ℂ) = 0 := by
  have hbar : ∀ l : _root_.List (Fin n),
      l.foldr (fun j g => (dzbarDir (Cn.e j))^[β j] g) (0 : Cn n → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a tail ih =>
      simp only [_root_.List.foldr_cons, ih]
      induction (β a) with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk]
        funext x
        simp [dzbarDir]
  have hhol : ∀ l : _root_.List (Fin n),
      l.foldr (fun j g => (dzDir (Cn.e j))^[ν j] g) (0 : Cn n → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a tail ih =>
      simp only [_root_.List.foldr_cons, ih]
      induction (ν a) with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk]
        funext x
        simp [dzDir]
  change (List.finRange n).foldr _ ((List.finRange n).foldr _ (0 : Cn n → ℂ)) = 0
  rw [hbar, hhol]

/-- Upper bound criterion for `CTnorm T K f`: needs no smoothness or compactness hypotheses. -/
theorem CTnorm_le_of_bound {T : ℕ} {K : Set (Cn n)} {f : Cn n → Cn n} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ i : Fin n, ∀ ν : Fin n → ℕ, midxAbs ν ≤ T →
      ∀ z ∈ K, ‖wirt ν 0 (fun w => f w i) z‖ ≤ M) :
    CTnorm T K f ≤ M := by
  unfold CTnorm
  rw [← NNReal.coe_mk M hM0, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [Finset.sup_le_iff]
  intro ν hν
  rw [mem_midxLe] at hν
  apply Real.toNNReal_le_iff_le_coe.mpr
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simpa using hM0
  · refine csSup_le ⟨_, ⟨z₀, hz₀, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hM i ν hν z hz

@[simp] theorem CTnorm_zero (T : ℕ) (K : Set (Cn n)) :
    CTnorm T K (0 : Cn n → Cn n) = 0 := by
  refine le_antisymm (CTnorm_le_of_bound le_rfl fun i ν _ z _ => ?_) (CTnorm_nonneg T K 0)
  have h0 : (fun w : Cn n => (0 : Cn n → Cn n) w i) = (0 : Cn n → ℂ) := rfl
  rw [h0, wirt_zero_fn]
  simp

/-- Upper bound criterion for `C1seminorm K f`. -/
theorem C1seminorm_le_of_bound {K : Set (Cn n)} {f : Cn n → Cn n} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ i j : Fin n, ∀ z ∈ K, ‖dz j (fun w => f w i) z‖ ≤ M) :
    C1seminorm K f ≤ M := by
  unfold C1seminorm
  rw [← NNReal.coe_mk M hM0, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [Finset.sup_le_iff]
  intro j _
  apply Real.toNNReal_le_iff_le_coe.mpr
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simpa using hM0
  · refine csSup_le ⟨_, ⟨z₀, hz₀, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hM i j z hz

/-- Monotonicity of `CTnorm` in the derivative order `T` (unconditional). -/
theorem CTnorm_mono_deg {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (K : Set (Cn n)) (f : Cn n → Cn n) :
    CTnorm T₁ K f ≤ CTnorm T₂ K f := by
  unfold CTnorm
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i hi
  refine le_trans (Finset.sup_mono fun ν hν => ?_)
    (Finset.le_sup (f := fun k : Fin n =>
      (midxLe (Fin n) T₂).sup fun ν =>
        Real.toNNReal (sSup ((fun z => ‖wirt ν 0 (fun w => f w k) z‖) '' K))) hi)
  rw [mem_midxLe] at hν ⊢
  exact hν.trans hT

/-- `[f]_{1, K} ≤ ‖f‖_{C^1(K)}` holds unconditionally (for all `K` and `f`). -/
theorem C1seminorm_le_CTnorm_one (K : Set (Cn n)) (f : Cn n → Cn n) :
    C1seminorm K f ≤ CTnorm 1 K f := by
  unfold C1seminorm CTnorm
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i hi
  rw [Finset.sup_le_iff]
  intro j _
  have hmem : unitMidx j ∈ midxLe (Fin n) 1 := by
    rw [mem_midxLe, midxAbs_unitMidx]
  have hw : (fun z => ‖dz j (fun w => f w i) z‖) =
      (fun z => ‖wirt (unitMidx j) 0 (fun w => f w i) z‖) := by
    funext z
    rw [wirt_unitMidx_left]
  rw [hw]
  refine le_trans
    (Finset.le_sup (f := fun ν : Fin n → ℕ =>
      Real.toNNReal (sSup ((fun z => ‖wirt ν 0 (fun w => f w i) z‖) '' K))) hmem)
    (Finset.le_sup (f := fun k : Fin n =>
      (midxLe (Fin n) 1).sup fun ν =>
        Real.toNNReal (sSup ((fun z => ‖wirt ν 0 (fun w => f w k) z‖) '' K))) hi)

/-- `[f]_{1, K} ≤ ‖f‖_{C^T(K)}` for every `1 ≤ T` (`c87:aux:W7b-near-id-comp` (d)). -/
theorem C1seminorm_le_CTnorm {T : ℕ} (hT : 1 ≤ T) (K : Set (Cn n)) (f : Cn n → Cn n) :
    C1seminorm K f ≤ CTnorm T K f :=
  (C1seminorm_le_CTnorm_one K f).trans (CTnorm_mono_deg hT K f)

/-- Pointwise evaluation bound `‖∂_z^ν f_i(z)‖ ≤ CTnorm T K f` from `BddAbove`. -/
theorem norm_wirt_le_CTnorm_of_bddAbove {T : ℕ} {K : Set (Cn n)} {f : Cn n → Cn n}
    {i : Fin n} {ν : Fin n → ℕ} (hν : midxAbs ν ≤ T)
    (hbdd : BddAbove ((fun z => ‖wirt ν 0 (fun w => f w i) z‖) '' K))
    {z : Cn n} (hz : z ∈ K) :
    ‖wirt ν 0 (fun w => f w i) z‖ ≤ CTnorm T K f := by
  have hle_sup : ‖wirt ν 0 (fun w => f w i) z‖ ≤
      sSup ((fun u => ‖wirt ν 0 (fun w => f w i) u‖) '' K) :=
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hsup_nn : 0 ≤ sSup ((fun u => ‖wirt ν 0 (fun w => f w i) u‖) '' K) :=
    (norm_nonneg _).trans hle_sup
  have hmem : ν ∈ midxLe (Fin n) T := mem_midxLe.mpr hν
  have h1 : Real.toNNReal (sSup ((fun u => ‖wirt ν 0 (fun w => f w i) u‖) '' K)) ≤
      (midxLe (Fin n) T).sup fun μ =>
        Real.toNNReal (sSup ((fun u => ‖wirt μ 0 (fun w => f w i) u‖) '' K)) :=
    Finset.le_sup (f := fun μ : Fin n → ℕ =>
      Real.toNNReal (sSup ((fun u => ‖wirt μ 0 (fun w => f w i) u‖) '' K))) hmem
  have h2 : ((midxLe (Fin n) T).sup fun μ =>
        Real.toNNReal (sSup ((fun u => ‖wirt μ 0 (fun w => f w i) u‖) '' K))) ≤
      (Finset.univ : Finset (Fin n)).sup fun k =>
        (midxLe (Fin n) T).sup fun μ =>
          Real.toNNReal (sSup ((fun u => ‖wirt μ 0 (fun w => f w k) u‖) '' K)) :=
    Finset.le_sup (f := fun k : Fin n =>
      (midxLe (Fin n) T).sup fun μ =>
        Real.toNNReal (sSup ((fun u => ‖wirt μ 0 (fun w => f w k) u‖) '' K))) (Finset.mem_univ i)
  have hcoe : (Real.toNNReal (sSup ((fun u => ‖wirt ν 0 (fun w => f w i) u‖) '' K)) : ℝ) ≤
      CTnorm T K f := by
    exact_mod_cast h1.trans h2
  rw [Real.coe_toNNReal _ hsup_nn] at hcoe
  exact hle_sup.trans hcoe

theorem bddAbove_wirt_image_of_contDiffOn {K U : Set (Cn n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {g : Cn n → ℂ} {ν β : Fin n → ℕ}
    (hg : ContDiffOn ℝ (midxAbs ν + midxAbs β : ℕ) g U) :
    BddAbove ((fun z => ‖wirt ν β g z‖) '' K) := by
  have hcd : ContDiffOn ℝ (0 : ℕ) (wirt ν β g) U := by
    refine wirt_contDiffOn (r := 0) ?_ hU
    simpa using hg
  have hcont : ContinuousOn (fun z => ‖wirt ν β g z‖) K :=
    (hcd.continuousOn.mono hKU).norm
  exact (hK.image_of_continuousOn hcont).bddAbove

/-- Pointwise evaluation bound `‖∂_z^ν f_i(z)‖ ≤ CTnorm T K f` for `C^T` maps on an open
superset `U ⊇ K` of a compact set `K`. -/
theorem norm_wirt_le_CTnorm_of_contDiffOn {T : ℕ} {K U : Set (Cn n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : Cn n → Cn n}
    (hf : ContDiffOn ℝ (T : ℕ) f U)
    {i : Fin n} {ν : Fin n → ℕ} (hν : midxAbs ν ≤ T) {z : Cn n} (hz : z ∈ K) :
    ‖wirt ν 0 (fun w => f w i) z‖ ≤ CTnorm T K f := by
  have hfi : ContDiffOn ℝ (T : ℕ) (fun w => f w i) U :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hf
  have hfi' : ContDiffOn ℝ (midxAbs ν + midxAbs (0 : Fin n → ℕ) : ℕ) (fun w => f w i) U := by
    refine hfi.of_le ?_
    simp [hν]
  exact norm_wirt_le_CTnorm_of_bddAbove hν
    (bddAbove_wirt_image_of_contDiffOn hK hU hKU hfi') hz

/-- Pointwise evaluation bound `‖∂_z^ν f_i(z)‖ ≤ CTnorm T K f` for holomorphic maps on an open
superset `U ⊇ K` of a compact set `K`. -/
theorem norm_wirt_le_CTnorm_of_differentiableOn {T : ℕ} {K U : Set (Cn n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : Cn n → Cn n} (hf : DifferentiableOn ℂ f U)
    {i : Fin n} {ν : Fin n → ℕ} (hν : midxAbs ν ≤ T) {z : Cn n} (hz : z ∈ K) :
    ‖wirt ν 0 (fun w => f w i) z‖ ≤ CTnorm T K f :=
  norm_wirt_le_CTnorm_of_contDiffOn hK hU hKU
    ((hf.contDiffOn_real hU le_rfl).of_le (by simp)) hν hz

/-- Pointwise evaluation bound `‖∂_z^ν f_i(z)‖ ≤ CTnorm T K f` for entire holomorphic maps
(`Differentiable ℂ f`) on any compact set `K ⊆ ℂⁿ`. -/
theorem norm_wirt_le_CTnorm {T : ℕ} {K : Set (Cn n)} (hK : IsCompact K)
    {f : Cn n → Cn n} (hf : Differentiable ℂ f)
    {i : Fin n} {ν : Fin n → ℕ} (hν : midxAbs ν ≤ T) {z : Cn n} (hz : z ∈ K) :
    ‖wirt ν 0 (fun w => f w i) z‖ ≤ CTnorm T K f :=
  norm_wirt_le_CTnorm_of_differentiableOn hK isOpen_univ (Set.subset_univ K)
    hf.differentiableOn hν hz

/-- Closed-polydisc evaluation bound `‖∂_z^ν f_i(z)‖ ≤ CTnorm T (P̄_ρ) f` for entire holomorphic
maps `f : ℂⁿ → ℂⁿ`. -/
theorem norm_wirt_le_CTnorm_closedPolydiscR {T : ℕ} {ρ : ℝ}
    {f : Cn n → Cn n} (hf : Differentiable ℂ f)
    {i : Fin n} {ν : Fin n → ℕ} (hν : midxAbs ν ≤ T)
    {z : Cn n} (hz : z ∈ closedPolydiscR n ρ) :
    ‖wirt ν 0 (fun w => f w i) z‖ ≤ CTnorm T (closedPolydiscR n ρ) f :=
  norm_wirt_le_CTnorm (isCompact_closedPolydiscR ρ) hf hν hz

/-- Order-`0` consequence: `|f(z)|_∞ ≤ ‖f‖_{C^T(K)}` for `z ∈ K` when `K` is compact and `f` is
continuous on `K`. -/
theorem supNorm_apply_le_CTnorm (T : ℕ) {K : Set (Cn n)} (hK : IsCompact K)
    {f : Cn n → Cn n} (hf : ContinuousOn f K) {z : Cn n} (hz : z ∈ K) :
    supNorm (f z) ≤ CTnorm T K f := by
  rw [Catlin.Cited.cnSupNorm_le_iff (CTnorm_nonneg T K f)]
  intro i
  have hcont : ContinuousOn (fun u => ‖wirt 0 0 (fun w => f w i) u‖) K := by
    simp only [wirt_zero]
    exact (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).continuous.comp_continuousOn hf).norm
  have hbdd : BddAbove ((fun u => ‖wirt 0 0 (fun w => f w i) u‖) '' K) :=
    (hK.image_of_continuousOn hcont).bddAbove
  simpa [wirt_zero] using
    norm_wirt_le_CTnorm_of_bddAbove (T := T) (ν := 0) (by simp) hbdd hz

/-- Near-identity displacement bound (`c87:aux:W7b-near-id-comp` (a)): for any continuous map
`G : ℂⁿ → ℂⁿ` and `w ∈ P̄_ρ`, `|G(w) - w|_∞ ≤ ‖G - id‖_{C^T(P̄_ρ)}` and
`G(w) ∈ P̄_{ρ + ‖G - id‖_{C^T(P̄_ρ)}}`. -/
theorem supNorm_sub_id_le_CTnorm_closedPolydiscR (T : ℕ) {ρ : ℝ}
    {G : Cn n → Cn n} (hG : Continuous G) {w : Cn n} (hw : w ∈ closedPolydiscR n ρ) :
    supNorm (G w - w) ≤ CTnorm T (closedPolydiscR n ρ) (G - id) ∧
    G w ∈ closedPolydiscR n (ρ + CTnorm T (closedPolydiscR n ρ) (G - id)) := by
  have hsub : supNorm (G w - w) ≤ CTnorm T (closedPolydiscR n ρ) (G - id) :=
    supNorm_apply_le_CTnorm T (isCompact_closedPolydiscR ρ)
      (hG.sub continuous_id).continuousOn hw
  refine ⟨hsub, fun j => ?_⟩
  have h1 : ‖G w j - w j‖ ≤ supNorm (G w - w) :=
    Catlin.Cited.norm_coord_le_cnSupNorm (G w - w) j
  have h2 : ‖G w j‖ ≤ ‖w j‖ + ‖G w j - w j‖ := by
    calc ‖G w j‖ = ‖w j + (G w j - w j)‖ := by ring_nf
      _ ≤ ‖w j‖ + ‖G w j - w j‖ := norm_add_le _ _
  linarith [hw j]

/-- Pointwise evaluation bound `‖∂_{z_j} f_i(z)‖ ≤ C1seminorm K f` for holomorphic maps on an open
superset `U ⊇ K` of a compact set `K`. -/
theorem norm_dz_le_C1seminorm_of_differentiableOn {K U : Set (Cn n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : Cn n → Cn n} (hf : DifferentiableOn ℂ f U)
    (i j : Fin n) {z : Cn n} (hz : z ∈ K) :
    ‖dz j (fun w => f w i) z‖ ≤ C1seminorm K f := by
  have hcd : ContDiffOn ℝ ∞ f U := hf.contDiffOn_real hU le_rfl
  have hfi : ContDiffOn ℝ ∞ (fun w => f w i) U :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hcd
  have hcont : ContinuousOn (fun u => ‖dz j (fun w => f w i) u‖) K :=
    ((hfi.dz hU j).continuousOn.mono hKU).norm
  have hbdd : BddAbove ((fun u => ‖dz j (fun w => f w i) u‖) '' K) :=
    (hK.image_of_continuousOn hcont).bddAbove
  have hle_sup : ‖dz j (fun w => f w i) z‖ ≤ sSup ((fun u => ‖dz j (fun w => f w i) u‖) '' K) :=
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hsup_nn : 0 ≤ sSup ((fun u => ‖dz j (fun w => f w i) u‖) '' K) :=
    (norm_nonneg _).trans hle_sup
  have h1 : Real.toNNReal (sSup ((fun u => ‖dz j (fun w => f w i) u‖) '' K)) ≤
      (Finset.univ : Finset (Fin n)).sup fun l =>
        Real.toNNReal (sSup ((fun u => ‖dz l (fun w => f w i) u‖) '' K)) :=
    Finset.le_sup (f := fun l : Fin n =>
      Real.toNNReal (sSup ((fun u => ‖dz l (fun w => f w i) u‖) '' K))) (Finset.mem_univ j)
  have h2 : ((Finset.univ : Finset (Fin n)).sup fun l =>
        Real.toNNReal (sSup ((fun u => ‖dz l (fun w => f w i) u‖) '' K))) ≤
      (Finset.univ : Finset (Fin n)).sup fun k =>
        (Finset.univ : Finset (Fin n)).sup fun l =>
          Real.toNNReal (sSup ((fun u => ‖dz l (fun w => f w k) u‖) '' K)) :=
    Finset.le_sup (f := fun k : Fin n =>
      (Finset.univ : Finset (Fin n)).sup fun l =>
        Real.toNNReal (sSup ((fun u => ‖dz l (fun w => f w k) u‖) '' K))) (Finset.mem_univ i)
  have hcoe : (Real.toNNReal (sSup ((fun u => ‖dz j (fun w => f w i) u‖) '' K)) : ℝ) ≤
      C1seminorm K f := by
    exact_mod_cast h1.trans h2
  rw [Real.coe_toNNReal _ hsup_nn] at hcoe
  exact hle_sup.trans hcoe

/-- Triangle inequality `‖f + g‖_{C^T(K)} ≤ ‖f‖_{C^T(K)} + ‖g‖_{C^T(K)}` for `C^T` maps on an open
superset `U ⊇ K` of a compact set `K`. -/
theorem CTnorm_add_le_of_contDiffOn {T : ℕ} {K U : Set (Cn n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f g : Cn n → Cn n}
    (hf : ContDiffOn ℝ (T : ℕ) f U) (hg : ContDiffOn ℝ (T : ℕ) g U) :
    CTnorm T K (f + g) ≤ CTnorm T K f + CTnorm T K g := by
  refine CTnorm_le_of_bound (add_nonneg (CTnorm_nonneg T K f) (CTnorm_nonneg T K g)) ?_
  intro i ν hν z hz
  have hfi : ContDiffOn ℝ (midxAbs ν + midxAbs (0 : Fin n → ℕ) : ℕ) (fun w => f w i) U :=
    (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hf).of_le
      (by simp [hν])
  have hgi : ContDiffOn ℝ (midxAbs ν + midxAbs (0 : Fin n → ℕ) : ℕ) (fun w => g w i) U :=
    (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hg).of_le
      (by simp [hν])
  have hadd_eq : (fun w => (f + g) w i) = fun w => f w i - (-g w i) := by
    funext w; simp [sub_neg_eq_add]
  have hngi : ContDiffOn ℝ (midxAbs ν + midxAbs (0 : Fin n → ℕ) : ℕ) (fun w => -g w i) U :=
    hgi.neg
  have h0cd : ContDiffOn ℝ (midxAbs ν + midxAbs (0 : Fin n → ℕ) : ℕ) (fun _ : Cn n => (0 : ℂ)) U :=
    contDiffOn_const (c := (0 : ℂ))
  have hsub1 := wirt_sub (α := ν) (β := 0) hfi hngi hU (hKU hz)
  have hsub2 := wirt_sub (α := ν) (β := 0) h0cd hgi hU (hKU hz)
  have h0fn : (fun _ : Cn n => (0 : ℂ)) = (0 : Cn n → ℂ) := rfl
  rw [h0fn, wirt_zero_fn] at hsub2
  have hneg : wirt ν 0 (fun w => -g w i) z = -wirt ν 0 (fun w => g w i) z := by
    simpa using hsub2
  have hw_add : wirt ν 0 (fun w => (f + g) w i) z =
      wirt ν 0 (fun w => f w i) z + wirt ν 0 (fun w => g w i) z := by
    rw [hadd_eq, hsub1, hneg, sub_neg_eq_add]
  rw [hw_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_wirt_le_CTnorm_of_contDiffOn hK hU hKU hf hν hz)
      (norm_wirt_le_CTnorm_of_contDiffOn hK hU hKU hg hν hz))

/-- Triangle inequality `‖f + g‖_{C^T(K)} ≤ ‖f‖_{C^T(K)} + ‖g‖_{C^T(K)}` for entire holomorphic
maps on a compact set `K ⊆ ℂⁿ`. -/
theorem CTnorm_add_le {T : ℕ} {K : Set (Cn n)} (hK : IsCompact K)
    {f g : Cn n → Cn n} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    CTnorm T K (f + g) ≤ CTnorm T K f + CTnorm T K g :=
  CTnorm_add_le_of_contDiffOn hK isOpen_univ (Set.subset_univ K)
    ((hf.differentiableOn.contDiffOn_real isOpen_univ le_rfl).of_le (by simp))
    ((hg.differentiableOn.contDiffOn_real isOpen_univ le_rfl).of_le (by simp))

/-- Set monotonicity `‖f‖_{C^T(K₁)} ≤ ‖f‖_{C^T(K₂)}` when `K₁ ⊆ K₂`, `K₂` is compact, and `f` is
`C^T` on an open superset `U ⊇ K₂`. -/
theorem CTnorm_mono_set_of_contDiffOn {T : ℕ} {K₁ K₂ U : Set (Cn n)}
    (h12 : K₁ ⊆ K₂) (hK₂ : IsCompact K₂) (hU : IsOpen U) (hK₂U : K₂ ⊆ U)
    {f : Cn n → Cn n} (hf : ContDiffOn ℝ (T : ℕ) f U) :
    CTnorm T K₁ f ≤ CTnorm T K₂ f :=
  CTnorm_le_of_bound (CTnorm_nonneg T K₂ f) fun _ _ hν _ hz =>
    norm_wirt_le_CTnorm_of_contDiffOn hK₂ hU hK₂U hf hν (h12 hz)

/-- Set monotonicity `‖f‖_{C^T(K₁)} ≤ ‖f‖_{C^T(K₂)}` for entire holomorphic maps when `K₁ ⊆ K₂`
and `K₂` is compact. -/
theorem CTnorm_mono_set {T : ℕ} {K₁ K₂ : Set (Cn n)} (h12 : K₁ ⊆ K₂) (hK₂ : IsCompact K₂)
    {f : Cn n → Cn n} (hf : Differentiable ℂ f) :
    CTnorm T K₁ f ≤ CTnorm T K₂ f :=
  CTnorm_mono_set_of_contDiffOn h12 hK₂ isOpen_univ (Set.subset_univ K₂)
    ((hf.differentiableOn.contDiffOn_real isOpen_univ le_rfl).of_le (by simp))

/-- Mean-value / Lipschitz inequality on convex closed polydiscs (`c87:aux:W7b-near-id-comp` (d)):
for any holomorphic map `f : ℂⁿ → ℂⁿ` and `u, w ∈ P̄_ρ`,
`|f(u) - f(w)|_∞ ≤ n · [f]_{1, ρ} · |u - w|_∞`. -/
theorem supNorm_sub_le_C1seminorm_closedPolydiscR {ρ : ℝ}
    {f : Cn n → Cn n} (hf : Differentiable ℂ f)
    {u w : Cn n} (hu : u ∈ closedPolydiscR n ρ) (hw : w ∈ closedPolydiscR n ρ) :
    supNorm (f u - f w) ≤ (n : ℝ) * C1seminorm (closedPolydiscR n ρ) f * supNorm (u - w) := by
  have hRHS_nn : 0 ≤ (n : ℝ) * C1seminorm (closedPolydiscR n ρ) f * supNorm (u - w) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (C1seminorm_nonneg _ f))
      (Catlin.Cited.cnSupNorm_nonneg (u - w))
  rw [Catlin.Cited.cnSupNorm_le_iff hRHS_nn]
  intro i
  let fi : Cn n → ℂ := fun z => f z i
  have hfi : Differentiable ℂ fi :=
    (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp hf
  have hseg : segment ℝ w u ⊆ closedPolydiscR n ρ :=
    (convex_closedPolydiscR ρ).segment_subset hw hu
  let γ : ℝ → Cn n := fun t => w + t • (u - w)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closedPolydiscR n ρ := fun t ht =>
    hseg (add_smul_sub_mem_segment ht)
  have hderiv_bound : ∀ x ∈ closedPolydiscR n ρ,
      ‖fderiv ℝ fi x (u - w)‖ ≤
        (n : ℝ) * C1seminorm (closedPolydiscR n ρ) f * supNorm (u - w) := by
    intro x hx
    have hfx_c : DifferentiableAt ℂ fi x := hfi x
    have hfderiv_eq : fderiv ℝ fi x (u - w) = ∑ j : Fin n, dz j fi x * (u - w) j := by
      have h1 : fderiv ℝ fi x (u - w) = fderiv ℂ fi x (u - w) :=
        congrArg (fun L : Cn n →L[ℝ] ℂ => L (u - w))
          (hfx_c.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [h1]
      conv_lhs => rw [Cn.eq_sum_smul_e (u - w)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      congr 1
      exact (dzDir_of_differentiableAt_complex hfx_c (Cn.e j)).symm
    rw [hfderiv_eq]
    calc ‖∑ j : Fin n, dz j fi x * (u - w) j‖
        ≤ ∑ j : Fin n, ‖dz j fi x * (u - w) j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖dz j fi x‖ * ‖(u - w) j‖ := by
          refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ _ : Fin n, C1seminorm (closedPolydiscR n ρ) f * supNorm (u - w) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul
            (norm_dz_le_C1seminorm_of_differentiableOn (isCompact_closedPolydiscR ρ)
              isOpen_univ (Set.subset_univ _) hf.differentiableOn i j hx)
            (Catlin.Cited.norm_coord_le_cnSupNorm (u - w) j)
            (norm_nonneg _) (C1seminorm_nonneg _ f)
      _ = (n : ℝ) * C1seminorm (closedPolydiscR n ρ) f * supNorm (u - w) := by
          simp [mul_assoc]
  have hcomp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => fi (γ s)) (fderiv ℝ fi (γ t) (u - w)) t := by
    intro t _
    have hγt : HasDerivAt γ (u - w) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (u - w)).const_add w
    have hfiR : DifferentiableAt ℝ fi (γ t) :=
      ((hfi (γ t)).hasFDerivAt.restrictScalars ℝ).differentiableAt
    exact HasFDerivAt.comp_hasDerivAt t hfiR.hasFDerivAt hγt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => fi (γ s))
    (f' := fun t : ℝ => fderiv ℝ fi (γ t) (u - w))
    (C := (n : ℝ) * C1seminorm (closedPolydiscR n ρ) f * supNorm (u - w))
    (s := Set.Icc (0 : ℝ) 1)
    (fun t ht => (hcomp_deriv t ht).hasDerivWithinAt)
    (fun t ht => hderiv_bound (γ t) (hγ_mem t ht))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hγ0 : fi (γ 0) = f w i := by simp [γ, fi]
  have hγ1 : fi (γ 1) = f u i := by simp [γ, fi]
  simpa [hγ0, hγ1] using hmv

end CTnormAPI

end Catlin.C87.W7b
