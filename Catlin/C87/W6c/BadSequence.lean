import Catlin.C87.W6c.Thm34Setting
import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.C87.W6c.BadSequence

Contradiction sequences for the proof of Catlin's Theorem 3.4
(blueprint definition `c87:def:W6-bad-sequence`; Catlin 1987, §3, pp. 148–149).

* `hasJacMinorGe g x₀ c₀`: at `x₀ ∈ ℂ^q`, some `q × q` minor of the `n × q` complex Jacobian
  matrix `holJacMatrix g x₀` (`(∂g_i / ∂x_ν (x₀))`) has modulus at least `c₀`, indexed by a
  strictly increasing row map `ι : Fin q → Fin n`.
* Primary structure `Catlin.C87.W6.badSequence S σ g` (`k : ℕ` representing mathematical index
  `k + 1 ≥ 1`): `σ k ∈ Set.Ioc 0 (1 / (k + 1))`, `g k` is holomorphic on `B^q(0, σ k)` and maps it
  into `B(0, 1 / (k + 1)) ∩ S.U₀`, `‖fderiv ℂ (g k) x‖ ≤ S.C₀` on `B^q(0, σ k)`, `hasJacMinorGe
  (g k) 0 S.c₀`, and `sup_{B^q(0, σ k)} |S.r ∘ g k| < (σ k) ^ (2 * S.T' + S.ε) / (k + 1)`
  (with explicit `BddAbove` to rule out `Real.sSup` junk on unbounded sets).
* API: subsequence invariance (`badSequence.subseq`), limits `σ k → 0` and `g k 0 → 0`, real
  mean-value bound, `2N + η₀` contact bound for `c87:prop:W6-reduction` Step 1, `1`-indexed shift
  constructor `badSequence.of_one_le`, and negation bridges `exists_badSequence_of_not_bound` /
  `exists_badSequence_of_not_bound_nhds` for Step 1 of `c87:thm:3.4`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-! ### `q × q` complex Jacobian minors (`hasJacMinorGe`) -/

/-- At `x₀ ∈ ℂ^q`, `g : ℂ^q → ℂ^n` has a `q × q` complex Jacobian minor of modulus `≥ c₀` if
`c₀ ≤ ‖det ((∂g_{ι μ} / ∂x_ν (x₀))_{μ,ν})‖` for some strictly increasing `ι : Fin q → Fin n`
(blueprint `c87:def:W6-bad-sequence`, `c87:def:3.11`, `c87:thm:3.4`). -/
def hasJacMinorGe {q n : ℕ} (g : Cn q → Cn n) (x₀ : Cn q) (c₀ : ℝ) : Prop :=
  ∃ ι : Fin q → Fin n, StrictMono ι ∧ c₀ ≤ ‖((holJacMatrix g x₀).submatrix ι id).det‖

section JacMinorAPI

theorem hasJacMinorGe_mono {q n : ℕ} {g : Cn q → Cn n} {x₀ : Cn q} {c₀ c₁ : ℝ}
    (hc : c₁ ≤ c₀) (h : hasJacMinorGe g x₀ c₀) : hasJacMinorGe g x₀ c₁ := by
  obtain ⟨ι, hmono, hle⟩ := h
  exact ⟨ι, hmono, le_trans hc hle⟩

@[simp] theorem hasJacMinorGe_zero_q {n : ℕ} (g : Cn 0 → Cn n) (x₀ : Cn 0) (c₀ : ℝ) :
    hasJacMinorGe g x₀ c₀ ↔ c₀ ≤ 1 := by
  constructor
  · rintro ⟨ι, _, hle⟩
    simpa [Matrix.det_isEmpty] using hle
  · intro hc
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    simpa [Matrix.det_isEmpty] using hc

theorem not_hasJacMinorGe_of_gt {q n : ℕ} (hqn : n < q) (g : Cn q → Cn n)
    (x₀ : Cn q) (c₀ : ℝ) : ¬ hasJacMinorGe g x₀ c₀ := by
  rintro ⟨ι, hmono, _⟩
  have hcard : Fintype.card (Fin q) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective ι hmono.injective
  simp only [Fintype.card_fin] at hcard
  omega

private theorem le_strictMono_fin {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) :
    ∀ i : Fin m, i ≤ f i := by
  rintro ⟨k, hk⟩
  induction k with
  | zero =>
    show 0 ≤ (f ⟨0, hk⟩).val
    exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have h1 : (⟨k, hk'⟩ : Fin m) ≤ f ⟨k, hk'⟩ := ih hk'
    have h2 : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := hf (Nat.lt_succ_self k)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)

/-- The unique strictly increasing map `Fin n → Fin n` is `id`. -/
theorem strictMono_fin_self_eq_id {n : ℕ} {ι : Fin n → Fin n} (hmono : StrictMono ι) :
    ι = id := by
  funext j
  have hle1 : j ≤ ι j := le_strictMono_fin hmono j
  let ι' : Fin n → Fin n := fun i => (ι i.rev).rev
  have hmono' : StrictMono ι' := fun a b hab =>
    Fin.rev_lt_rev.mpr (hmono (Fin.rev_lt_rev.mpr hab))
  have hrev : j.rev ≤ ι' j.rev := le_strictMono_fin hmono' j.rev
  dsimp [ι'] at hrev
  rw [Fin.rev_rev] at hrev
  have hle2 : ι j ≤ j := Fin.rev_le_rev.mp hrev
  exact le_antisymm hle2 hle1

@[simp] theorem hasJacMinorGe_self_iff {n : ℕ} (g : Cn n → Cn n) (x₀ : Cn n) (c₀ : ℝ) :
    hasJacMinorGe g x₀ c₀ ↔ c₀ ≤ ‖(holJacMatrix g x₀).det‖ := by
  constructor
  · rintro ⟨ι, hmono, hle⟩
    rw [strictMono_fin_self_eq_id hmono, Matrix.submatrix_id_id] at hle
    exact hle
  · intro hle
    refine ⟨id, strictMono_id, ?_⟩
    simpa using hle

/-- Reordering an injective `q`-tuple of row indices into strictly increasing order preserves
`‖det (M.submatrix ι id)‖`. -/
theorem hasJacMinorGe_iff_exists_injective {q n : ℕ} (g : Cn q → Cn n) (x₀ : Cn q) (c₀ : ℝ) :
    hasJacMinorGe g x₀ c₀ ↔
      ∃ ι : Fin q → Fin n,
        Function.Injective ι ∧ c₀ ≤ ‖((holJacMatrix g x₀).submatrix ι id).det‖ := by
  constructor
  · rintro ⟨ι, hmono, hle⟩
    exact ⟨ι, hmono.injective, hle⟩
  · rintro ⟨ι, hinj, hle⟩
    set M := holJacMatrix g x₀
    let s : Finset (Fin n) := Finset.univ.image ι
    have hs : s.card = q := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let e : Fin q ↪o Fin n := s.orderEmbOfFin hs
    let fSub : Fin q → s := fun μ => ⟨ι μ, Finset.mem_image_of_mem ι (Finset.mem_univ μ)⟩
    have hf_inj : Function.Injective fSub := fun μ₁ μ₂ h => hinj (congrArg Subtype.val h)
    have hf_bij : Function.Bijective fSub := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hf_inj, ?_⟩
      rw [Fintype.card_coe, hs, Fintype.card_fin]
    let ef : Fin q ≃ s := Equiv.ofBijective fSub hf_bij
    let eg : Fin q ≃ s := (s.orderIsoOfFin hs).toEquiv
    let π : Equiv.Perm (Fin q) := ef.trans eg.symm
    have hπ : ∀ μ : Fin q, e (π μ) = ι μ := by
      intro μ
      have hval : (eg (π μ) : Fin n) = (ef μ : Fin n) := by
        simp [π]
      exact hval
    have hsub : M.submatrix ι id = (M.submatrix e id).submatrix π id := by
      ext μ ν
      simp [hπ μ]
    have hdet : ((M.submatrix e id).submatrix π id).det =
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (M.submatrix e id).det := by
      simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute π (M.submatrix e id)
    have hsign_norm : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    refine ⟨e, e.strictMono, ?_⟩
    have hnorm_eq : ‖(M.submatrix ι id).det‖ = ‖(M.submatrix e id).det‖ := by
      rw [hsub, hdet, norm_mul, hsign_norm, one_mul]
    linarith

/-- When `0 < c₀`, any row map `ι : Fin q → Fin n` with `c₀ ≤ ‖det (M.submatrix ι id)‖` is
automatically injective (otherwise two rows coincide and `det = 0`), so `StrictMono` is free. -/
theorem hasJacMinorGe_iff_exists_submatrix {q n : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (g : Cn q → Cn n) (x₀ : Cn q) :
    hasJacMinorGe g x₀ c₀ ↔
      ∃ ι : Fin q → Fin n, c₀ ≤ ‖((holJacMatrix g x₀).submatrix ι id).det‖ := by
  rw [hasJacMinorGe_iff_exists_injective]
  constructor
  · rintro ⟨ι, _, hle⟩
    exact ⟨ι, hle⟩
  · rintro ⟨ι, hle⟩
    refine ⟨ι, ?_, hle⟩
    intro μ₁ μ₂ heq
    by_contra hne
    have hzero : ((holJacMatrix g x₀).submatrix ι id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext ν; simp [heq])
    rw [hzero, norm_zero] at hle
    linarith

theorem holJacMatrix_congr_of_eventuallyEq {q n : ℕ} {g₁ g₂ : Cn q → Cn n} {x₀ : Cn q}
    (h : g₁ =ᶠ[𝓝 x₀] g₂) : holJacMatrix g₁ x₀ = holJacMatrix g₂ x₀ := by
  ext i j
  have hi : (fun x => g₁ x i) =ᶠ[𝓝 x₀] (fun x => g₂ x i) :=
    h.mono fun x hx => congrArg (fun v : Cn n => v i) hx
  simp only [holJacMatrix_apply, dz, dzDir, hi.fderiv_eq]

theorem hasJacMinorGe_congr_of_eventuallyEq {q n : ℕ} {g₁ g₂ : Cn q → Cn n} {x₀ : Cn q}
    (h : g₁ =ᶠ[𝓝 x₀] g₂) (c₀ : ℝ) :
    hasJacMinorGe g₁ x₀ c₀ ↔ hasJacMinorGe g₂ x₀ c₀ := by
  simp only [hasJacMinorGe, holJacMatrix_congr_of_eventuallyEq h]

end JacMinorAPI

/-! ### Complex vs. real Fréchet derivative operator norm on `ℂ^q → ℂ^n` -/

/-- At a complex-differentiable point, `fderiv ℝ g x` is `(fderiv ℂ g x).restrictScalars ℝ` and
has the exact same operator norm. -/
theorem norm_fderiv_real_eq_of_differentiableAt_complex {q n : ℕ} {g : Cn q → Cn n} {x : Cn q}
    (hg : DifferentiableAt ℂ g x) : ‖fderiv ℝ g x‖ = ‖fderiv ℂ g x‖ := by
  have hf : fderiv ℝ g x = (fderiv ℂ g x).restrictScalars ℝ :=
    (hg.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hf, ContinuousLinearMap.norm_restrictScalars]

/-! ### Primary definition `Catlin.C87.W6.badSequence` -/

/-- [c87:def:W6-bad-sequence] A contradiction sequence `(σ_k, g_k)` (`k : ℕ`, representing
mathematical index `k + 1 ≥ 1`) for the standing Theorem 3.4 data `S : thm34Setting n q`:
`σ_k ∈ Set.Ioc 0 (1 / (k + 1))` and `g_k : B^q(0, σ_k) → B(0, 1 / (k + 1)) ∩ S.U₀` is holomorphic
with `‖dg_k‖ ≤ S.C₀` on `B^q(0, σ_k)`, a `q × q` minor of `dg_k(0)` of modulus `≥ S.c₀`, and
`sup_{B^q(0, σ_k)} |S.r ∘ g_k| < σ_k ^ (2 * S.T' + S.ε) / (k + 1)`. -/
structure badSequence {n q : ℕ} (S : thm34Setting n q) (σ : ℕ → ℝ)
    (g : ℕ → Cn q → Cn n) : Prop where
  /-- Radius bound `σ_k ∈ (0, 1 / (k + 1)]` for all `k : ℕ`. -/
  σ_mem : ∀ k : ℕ, σ k ∈ Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1))
  /-- `g_k` is holomorphic on `B^q(0, σ_k)`. -/
  holo : ∀ k : ℕ, DifferentiableOn ℂ (g k) (Metric.ball (0 : Cn q) (σ k))
  /-- `g_k` maps `B^q(0, σ_k)` into `B(0, 1 / (k + 1)) ∩ S.U₀`. -/
  mapsTo : ∀ k : ℕ,
    Set.MapsTo (g k) (Metric.ball (0 : Cn q) (σ k))
      (Metric.ball (0 : Cn n) (1 / ((k : ℝ) + 1)) ∩ S.U₀)
  /-- Operator-norm derivative bound `‖dg_k(x)‖ ≤ S.C₀` for all `x ∈ B^q(0, σ_k)`. -/
  norm_fderiv_le : ∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (σ k), ‖fderiv ℂ (g k) x‖ ≤ S.C₀
  /-- At `0`, `dg_k(0)` has a `q × q` minor of modulus `≥ S.c₀`. -/
  minor_ge : ∀ k : ℕ, hasJacMinorGe (g k) 0 S.c₀
  /-- `|S.r ∘ g_k|` is bounded above on `B^q(0, σ_k)` (avoiding `Real.sSup = 0` on unbounded sets). -/
  bddAbove_r : ∀ k : ℕ, BddAbove ((fun x => |S.r (g k x)|) '' Metric.ball (0 : Cn q) (σ k))
  /-- Contact upper bound `sup_{B^q(0, σ_k)} |S.r ∘ g_k| < σ_k ^ (2 * S.T' + S.ε) / (k + 1)`. -/
  sSup_r_lt : ∀ k : ℕ,
    sSup ((fun x => |S.r (g k x)|) '' Metric.ball (0 : Cn q) (σ k)) <
      (σ k) ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1)

namespace badSequence

variable {n q : ℕ} {S : thm34Setting n q} {σ : ℕ → ℝ} {g : ℕ → Cn q → Cn n}

/-- Flat `∀ k : ℕ` unfolding characterization of `badSequence`. -/
theorem iff_forall :
    badSequence S σ g ↔
      ∀ k : ℕ,
        σ k ∈ Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) ∧
        DifferentiableOn ℂ (g k) (Metric.ball (0 : Cn q) (σ k)) ∧
        Set.MapsTo (g k) (Metric.ball (0 : Cn q) (σ k))
          (Metric.ball (0 : Cn n) (1 / ((k : ℝ) + 1)) ∩ S.U₀) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (σ k), ‖fderiv ℂ (g k) x‖ ≤ S.C₀) ∧
        hasJacMinorGe (g k) 0 S.c₀ ∧
        BddAbove ((fun x => |S.r (g k x)|) '' Metric.ball (0 : Cn q) (σ k)) ∧
        sSup ((fun x => |S.r (g k x)|) '' Metric.ball (0 : Cn q) (σ k)) <
          (σ k) ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1) :=
  ⟨fun h k => ⟨h.σ_mem k, h.holo k, h.mapsTo k, h.norm_fderiv_le k, h.minor_ge k,
      h.bddAbove_r k, h.sSup_r_lt k⟩,
   fun h => ⟨fun k => (h k).1, fun k => (h k).2.1, fun k => (h k).2.2.1,
      fun k => (h k).2.2.2.1, fun k => (h k).2.2.2.2.1, fun k => (h k).2.2.2.2.2.1,
      fun k => (h k).2.2.2.2.2.2⟩⟩

theorem σ_pos (h : badSequence S σ g) (k : ℕ) : 0 < σ k :=
  (h.σ_mem k).1

theorem σ_nonneg (h : badSequence S σ g) (k : ℕ) : 0 ≤ σ k :=
  (h.σ_pos k).le

theorem σ_le_inv (h : badSequence S σ g) (k : ℕ) : σ k ≤ 1 / ((k : ℝ) + 1) :=
  (h.σ_mem k).2

theorem σ_le_one (h : badSequence S σ g) (k : ℕ) : σ k ≤ 1 := by
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)
  exact le_trans (h.σ_le_inv k) h1

theorem zero_mem_ball (h : badSequence S σ g) (k : ℕ) :
    (0 : Cn q) ∈ Metric.ball (0 : Cn q) (σ k) :=
  Metric.mem_ball_self (h.σ_pos k)

private theorem tendsto_one_div_add_one :
    Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) := by
  have hlim : Filter.Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  refine hlim.congr fun k => ?_
  push_cast
  rw [one_div]

theorem tendsto_σ (h : badSequence S σ g) : Filter.Tendsto σ Filter.atTop (𝓝 (0 : ℝ)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_one
    (fun k => h.σ_nonneg k) (fun k => h.σ_le_inv k)

theorem differentiableAt (h : badSequence S σ g) (k : ℕ) {x : Cn q}
    (hx : x ∈ Metric.ball (0 : Cn q) (σ k)) : DifferentiableAt ℂ (g k) x :=
  (h.holo k).differentiableAt (Metric.isOpen_ball.mem_nhds hx)

theorem differentiableAt_zero (h : badSequence S σ g) (k : ℕ) :
    DifferentiableAt ℂ (g k) 0 :=
  h.differentiableAt k (h.zero_mem_ball k)

theorem mapsTo_ball (h : badSequence S σ g) (k : ℕ) :
    Set.MapsTo (g k) (Metric.ball (0 : Cn q) (σ k))
      (Metric.ball (0 : Cn n) (1 / ((k : ℝ) + 1))) :=
  fun _ hx => ((h.mapsTo k) hx).1

theorem mapsTo_U₀ (h : badSequence S σ g) (k : ℕ) :
    Set.MapsTo (g k) (Metric.ball (0 : Cn q) (σ k)) S.U₀ :=
  fun _ hx => ((h.mapsTo k) hx).2

theorem eval_zero_mem_ball (h : badSequence S σ g) (k : ℕ) :
    g k 0 ∈ Metric.ball (0 : Cn n) (1 / ((k : ℝ) + 1)) :=
  h.mapsTo_ball k (h.zero_mem_ball k)

theorem eval_zero_mem_U₀ (h : badSequence S σ g) (k : ℕ) : g k 0 ∈ S.U₀ :=
  h.mapsTo_U₀ k (h.zero_mem_ball k)

theorem norm_eval_zero_lt (h : badSequence S σ g) (k : ℕ) :
    ‖g k 0‖ < 1 / ((k : ℝ) + 1) := by
  simpa [mem_ball_zero_iff] using h.eval_zero_mem_ball k

theorem tendsto_eval_zero (h : badSequence S σ g) :
    Filter.Tendsto (fun k : ℕ => g k 0) Filter.atTop (𝓝 (0 : Cn n)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_one
    (fun k => norm_nonneg (g k 0)) (fun k => (h.norm_eval_zero_lt k).le)

theorem norm_fderiv_zero_le (h : badSequence S σ g) (k : ℕ) :
    ‖fderiv ℂ (g k) 0‖ ≤ S.C₀ :=
  h.norm_fderiv_le k 0 (h.zero_mem_ball k)

theorem norm_fderiv_real_le (h : badSequence S σ g) (k : ℕ) {x : Cn q}
    (hx : x ∈ Metric.ball (0 : Cn q) (σ k)) : ‖fderiv ℝ (g k) x‖ ≤ S.C₀ := by
  rw [norm_fderiv_real_eq_of_differentiableAt_complex (h.differentiableAt k hx)]
  exact h.norm_fderiv_le k x hx

/-- Mean-value displacement bound `‖g_k(x) - g_k(0)‖ ≤ S.C₀ * ‖x‖` on `B^q(0, σ_k)`. -/
theorem norm_sub_eval_zero_le (h : badSequence S σ g) (k : ℕ) {x : Cn q}
    (hx : x ∈ Metric.ball (0 : Cn q) (σ k)) : ‖g k x - g k 0‖ ≤ S.C₀ * ‖x‖ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Metric.ball (0 : Cn q) (σ k))
    (fun y hy => (h.differentiableAt k hy).restrictScalars ℝ)
    (fun y hy => h.norm_fderiv_real_le k hy) (convex_ball (0 : Cn q) (σ k))
    (h.zero_mem_ball k) hx
  simpa using hmvt

theorem abs_r_le_sSup (h : badSequence S σ g) (k : ℕ) {x : Cn q}
    (hx : x ∈ Metric.ball (0 : Cn q) (σ k)) :
    |S.r (g k x)| ≤ sSup ((fun y => |S.r (g k y)|) '' Metric.ball (0 : Cn q) (σ k)) :=
  le_csSup (h.bddAbove_r k) ⟨x, hx, rfl⟩

theorem abs_r_lt (h : badSequence S σ g) (k : ℕ) {x : Cn q}
    (hx : x ∈ Metric.ball (0 : Cn q) (σ k)) :
    |S.r (g k x)| < (σ k) ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1) :=
  lt_of_le_of_lt (h.abs_r_le_sSup k hx) (h.sSup_r_lt k)

theorem abs_r_zero_lt (h : badSequence S σ g) (k : ℕ) :
    |S.r (g k 0)| < (σ k) ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1) :=
  h.abs_r_lt k (h.zero_mem_ball k)

/-- Pointwise bound `|S.r (g_k x)| ≤ σ_k ^ (2N + η₀)` on `B^q(0, σ_k)` used in Step 1 of
`c87:prop:W6-reduction`. -/
theorem abs_r_le_two_mul_N_add_η₀ (h : badSequence S σ g) (k : ℕ) {x : Cn q}
    (hx : x ∈ Metric.ball (0 : Cn q) (σ k)) :
    |S.r (g k x)| ≤ (σ k) ^ ((2 * S.N : ℝ) + S.η₀) := by
  have h1 : |S.r (g k x)| ≤ (σ k) ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1) :=
    (h.abs_r_lt k hx).le
  have hdiv : (σ k) ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1) ≤ (σ k) ^ (2 * S.T' + S.ε) :=
    div_le_self (Real.rpow_nonneg (h.σ_nonneg k) _) (by linarith [k.cast_nonneg (α := ℝ)])
  have hrpow : (σ k) ^ (2 * S.T' + S.ε) ≤ (σ k) ^ ((2 * S.N : ℝ) + S.η₀) :=
    Real.rpow_le_rpow_of_exponent_ge (h.σ_pos k) (h.σ_le_one k) S.two_mul_N_add_η₀_le
  exact le_trans h1 (le_trans hdiv hrpow)

/-- Subsequence closure: for any strictly increasing `φ : ℕ → ℕ`, `(σ ∘ φ, g ∘ φ)` is again a
`badSequence`. -/
theorem subseq (h : badSequence S σ g) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    badSequence S (σ ∘ φ) (g ∘ φ) where
  σ_mem k := by
    have hk : ((k : ℝ) + 1) ≤ ((φ k : ℝ) + 1) := by
      exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1
    have hinv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk
    exact ⟨h.σ_pos (φ k), le_trans (h.σ_le_inv (φ k)) hinv⟩
  holo k := h.holo (φ k)
  mapsTo k x hx := by
    have hk : ((k : ℝ) + 1) ≤ ((φ k : ℝ) + 1) := by
      exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1
    have hinv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk
    obtain ⟨hb, hU⟩ := (h.mapsTo (φ k)) hx
    exact ⟨Metric.ball_subset_ball hinv hb, hU⟩
  norm_fderiv_le k := h.norm_fderiv_le (φ k)
  minor_ge k := h.minor_ge (φ k)
  bddAbove_r k := h.bddAbove_r (φ k)
  sSup_r_lt k := by
    have hk : ((k : ℝ) + 1) ≤ ((φ k : ℝ) + 1) := by
      exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1
    have hdiv :
        (σ (φ k)) ^ (2 * S.T' + S.ε) / ((φ k : ℝ) + 1) ≤
          (σ (φ k)) ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (h.σ_nonneg (φ k)) _) (by positivity) hk
    exact lt_of_lt_of_le (h.sSup_r_lt (φ k)) hdiv

/-- Build a `0`-indexed `badSequence S (fun k => σ' (k + 1)) (fun k => g' (k + 1))` from a
`1`-indexed sequence satisfying the `1 / k` bounds for all `k ≥ 1`. -/
theorem of_one_le {σ' : ℕ → ℝ} {g' : ℕ → Cn q → Cn n}
    (h : ∀ k : ℕ, 1 ≤ k →
      σ' k ∈ Set.Ioc (0 : ℝ) (1 / (k : ℝ)) ∧
      DifferentiableOn ℂ (g' k) (Metric.ball (0 : Cn q) (σ' k)) ∧
      Set.MapsTo (g' k) (Metric.ball (0 : Cn q) (σ' k))
        (Metric.ball (0 : Cn n) (1 / (k : ℝ)) ∩ S.U₀) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (σ' k), ‖fderiv ℂ (g' k) x‖ ≤ S.C₀) ∧
      hasJacMinorGe (g' k) 0 S.c₀ ∧
      BddAbove ((fun x => |S.r (g' k x)|) '' Metric.ball (0 : Cn q) (σ' k)) ∧
      sSup ((fun x => |S.r (g' k x)|) '' Metric.ball (0 : Cn q) (σ' k)) <
        (σ' k) ^ (2 * S.T' + S.ε) / (k : ℝ)) :
    badSequence S (fun k => σ' (k + 1)) (fun k => g' (k + 1)) := by
  rw [iff_forall]
  intro k
  have hk := h (k + 1) (Nat.le_add_left 1 k)
  push_cast at hk
  exact hk

end badSequence

/-! ### Negation bridges producing `badSequence` (Step 1 of `c87:thm:3.4`) -/

/-- If the quantitative contact lower bound of Theorem 3.4 fails at `z₀ = 0` for `S`, testing
`c_* = σ_* = 1 / (k + 1)` on precompact balls inside `S.U₀` produces a `badSequence` (with
`BddAbove` guaranteed automatically by compactness of closed balls in `ℂⁿ`). -/
theorem exists_badSequence_of_not_bound {n q : ℕ} (S : thm34Setting n q)
    (hnot : ¬ ∃ (c_star σ_star : ℝ) (U_star : Set (Cn n)),
      0 < c_star ∧ 0 < σ_star ∧ IsOpen U_star ∧ (0 : Cn n) ∈ U_star ∧ U_star ⊆ S.U₀ ∧
        ∀ σ ∈ Set.Ioc (0 : ℝ) σ_star, ∀ g : Cn q → Cn n,
          DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ) →
          Set.MapsTo g (Metric.ball (0 : Cn q) σ) U_star →
          (∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ S.C₀) →
          hasJacMinorGe g 0 S.c₀ →
          c_star * σ ^ (2 * S.T' + S.ε) ≤
            sSup ((fun x => |S.r (g x)|) '' Metric.ball (0 : Cn q) σ)) :
    ∃ (σ : ℕ → ℝ) (g : ℕ → Cn q → Cn n), badSequence S σ g := by
  obtain ⟨r₀, hr₀, hball_U₀⟩ := Metric.isOpen_iff.mp S.isOpen_U₀ 0 S.zero_mem_U₀
  let ρ₀ : ℝ := r₀ / 2
  have hρ₀ : 0 < ρ₀ := half_pos hr₀
  have hcb_U₀ : Metric.closedBall (0 : Cn n) ρ₀ ⊆ S.U₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball_U₀
  have hcont_abs : ContinuousOn (fun z : Cn n => |S.r z|) (Metric.closedBall (0 : Cn n) ρ₀) :=
    continuous_abs.comp_continuousOn (S.smooth_r.continuousOn.mono hcb_U₀)
  have hbdd_cb : BddAbove ((fun z : Cn n => |S.r z|) '' Metric.closedBall (0 : Cn n) ρ₀) :=
    (isCompact_closedBall (0 : Cn n) ρ₀).bddAbove_image hcont_abs
  obtain ⟨M_r, hM_r⟩ := hbdd_cb
  have hex : ∀ k : ℕ, ∃ (σk : ℝ) (gk : Cn q → Cn n),
      σk ∈ Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) ∧
      DifferentiableOn ℂ gk (Metric.ball (0 : Cn q) σk) ∧
      Set.MapsTo gk (Metric.ball (0 : Cn q) σk)
        (Metric.ball (0 : Cn n) (1 / ((k : ℝ) + 1)) ∩ S.U₀) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) σk, ‖fderiv ℂ gk x‖ ≤ S.C₀) ∧
      hasJacMinorGe gk 0 S.c₀ ∧
      BddAbove ((fun x => |S.r (gk x)|) '' Metric.ball (0 : Cn q) σk) ∧
      sSup ((fun x => |S.r (gk x)|) '' Metric.ball (0 : Cn q) σk) <
        σk ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1) := by
    intro k
    let invk : ℝ := 1 / ((k : ℝ) + 1)
    have hinvk : 0 < invk := by positivity
    let Uk : Set (Cn n) := Metric.ball (0 : Cn n) (min invk ρ₀)
    have hUk_open : IsOpen Uk := Metric.isOpen_ball
    have h0_Uk : (0 : Cn n) ∈ Uk := Metric.mem_ball_self (lt_min hinvk hρ₀)
    have hUk_ball : Uk ⊆ Metric.ball (0 : Cn n) invk :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hUk_cb : Uk ⊆ Metric.closedBall (0 : Cn n) ρ₀ :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans Metric.ball_subset_closedBall
    have hUk_U₀ : Uk ⊆ S.U₀ := hUk_cb.trans hcb_U₀
    by_contra hno
    apply hnot
    refine ⟨invk, invk, Uk, hinvk, hinvk, hUk_open, h0_Uk, hUk_U₀, ?_⟩
    intro σk hσk gk hholo hmaps hnorm hminor
    by_contra hlt_not
    have hlt : sSup ((fun x => |S.r (gk x)|) '' Metric.ball (0 : Cn q) σk) <
        invk * σk ^ (2 * S.T' + S.ε) := lt_of_not_ge hlt_not
    have hbdd_k : BddAbove ((fun x => |S.r (gk x)|) '' Metric.ball (0 : Cn q) σk) := by
      refine ⟨M_r, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hM_r ⟨gk x, hUk_cb (hmaps hx), rfl⟩
    have hmaps' : Set.MapsTo gk (Metric.ball (0 : Cn q) σk)
        (Metric.ball (0 : Cn n) invk ∩ S.U₀) :=
      fun x hx => ⟨hUk_ball (hmaps hx), hUk_U₀ (hmaps hx)⟩
    have hlt' : sSup ((fun x => |S.r (gk x)|) '' Metric.ball (0 : Cn q) σk) <
        σk ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1) := by
      have heq : invk * σk ^ (2 * S.T' + S.ε) = σk ^ (2 * S.T' + S.ε) / ((k : ℝ) + 1) := by
        dsimp [invk]; ring
      rwa [heq] at hlt
    exact hno ⟨σk, gk, hσk, hholo, hmaps', hnorm, hminor, hbdd_k, hlt'⟩
  refine ⟨fun k => Classical.choose (hex k),
    fun k => Classical.choose (Classical.choose_spec (hex k)), ?_⟩
  rw [badSequence.iff_forall]
  intro k
  exact Classical.choose_spec (Classical.choose_spec (hex k))

/-- Filter-neighbourhood (`U_* ∈ 𝓝 0`) variant of `exists_badSequence_of_not_bound`. -/
theorem exists_badSequence_of_not_bound_nhds {n q : ℕ} (S : thm34Setting n q)
    (hnot : ¬ ∃ (c_star σ_star : ℝ) (U_star : Set (Cn n)),
      0 < c_star ∧ 0 < σ_star ∧ U_star ∈ 𝓝 (0 : Cn n) ∧
        ∀ σ ∈ Set.Ioc (0 : ℝ) σ_star, ∀ g : Cn q → Cn n,
          DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ) →
          Set.MapsTo g (Metric.ball (0 : Cn q) σ) U_star →
          (∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ S.C₀) →
          hasJacMinorGe g 0 S.c₀ →
          c_star * σ ^ (2 * S.T' + S.ε) ≤
            sSup ((fun x => |S.r (g x)|) '' Metric.ball (0 : Cn q) σ)) :
    ∃ (σ : ℕ → ℝ) (g : ℕ → Cn q → Cn n), badSequence S σ g := by
  apply exists_badSequence_of_not_bound S
  rintro ⟨c_star, σ_star, U_star, hc, hσ, hopen, h0, _, hbound⟩
  exact hnot ⟨c_star, σ_star, U_star, hc, hσ, hopen.mem_nhds h0, hbound⟩

end Catlin.C87.W6
