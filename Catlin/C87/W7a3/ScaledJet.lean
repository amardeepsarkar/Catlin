import Catlin.C87.W7a1.Notation
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Cited.LeibnizWirtinger

/-!
# Catlin.C87.W7a3.ScaledJet

Scaled jet bounds at the origin `0 ∈ ℂⁿ` (blueprint definition `c87:def:W7a-scaled-jet`,
Catlin 1987, §6, p. 164):

* `IsScaleVec d`: coordinate scale vector `d = (d_1, …, d_n)` with `0 < d_j ≤ 1` for all `j`.
* `scaleProd d ν = ∏_j d_j^{ν_j}` (`d^ν`) and `scaleInvProd d ν = ∏_j d_j^{-ν_j}` (`d^{-ν}`).
* `ScaledJet d N A K` (`𝓙^N_d(A; K)`): the set of complex-valued functions `f : Cn n → ℂ` smooth
  on an open neighbourhood of `0` (`SmoothNear f 0`) satisfying
  `‖D^α D̄^β f(0)‖ ≤ K A d^{-(α+β)}` whenever `|α| + |β| ≤ N`.
* Foundational API: scale-product identities and monotonicity, `wirt_const`, constructors from
  `ContDiffOn`, parameter monotonicity/rescaling, ordinary origin bounds, and algebraic/differential
  closure (`add`, `sub`, `neg`, `const_mul`, `smul`, `conjFn`, `re`, `im`, `mul`, `dz`, `dzbar`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

/-! ### 1. Scale vectors and multi-index scale products `d^ν`, `d^{-ν}` -/

/-- A scale vector `d = (d_1, …, d_n)` on `ℂⁿ`: every coordinate scale satisfies `0 < d_j ≤ 1`
(`c87:def:W7a-scaled-jet`). -/
def IsScaleVec {n : ℕ} (d : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, 0 < d j ∧ d j ≤ 1

/-- Positive multi-index scale product `d^ν = ∏_j d_j^{ν_j}`
(`c87:aux:W7a-dilation-equivariance`). -/
def scaleProd {n : ℕ} (d : Fin n → ℝ) (ν : Fin n → ℕ) : ℝ :=
  ∏ j : Fin n, d j ^ ν j

/-- Inverse multi-index scale product `d^{-ν} = ∏_j d_j^{-ν_j}` (`c87:def:W7a-scaled-jet`). -/
noncomputable def scaleInvProd {n : ℕ} (d : Fin n → ℝ) (ν : Fin n → ℕ) : ℝ :=
  ∏ j : Fin n, (d j)⁻¹ ^ ν j

section ScaleVecAPI

variable {n : ℕ}

private theorem finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hs_nn hga

theorem IsScaleVec.pos {d : Fin n → ℝ} (hd : IsScaleVec d) (j : Fin n) : 0 < d j :=
  (hd j).1

theorem IsScaleVec.nonneg {d : Fin n → ℝ} (hd : IsScaleVec d) (j : Fin n) : 0 ≤ d j :=
  (hd j).1.le

theorem IsScaleVec.ne_zero {d : Fin n → ℝ} (hd : IsScaleVec d) (j : Fin n) : d j ≠ 0 :=
  (hd j).1.ne'

theorem IsScaleVec.le_one {d : Fin n → ℝ} (hd : IsScaleVec d) (j : Fin n) : d j ≤ 1 :=
  (hd j).2

theorem IsScaleVec.one_le_inv {d : Fin n → ℝ} (hd : IsScaleVec d) (j : Fin n) : 1 ≤ (d j)⁻¹ :=
  (one_le_inv₀ (hd.pos j)).mpr (hd.le_one j)

theorem isScaleVec_const {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    IsScaleVec (fun _ : Fin n => c) :=
  fun _ => ⟨hc_pos, hc_le⟩

theorem isScaleVec_ones : IsScaleVec (fun _ : Fin n => (1 : ℝ)) :=
  isScaleVec_const zero_lt_one le_rfl

@[simp] theorem isScaleVec_dim_zero (d : Fin 0 → ℝ) : IsScaleVec d :=
  fun j => Fin.elim0 j

@[simp] theorem scaleProd_zero (d : Fin n → ℝ) : scaleProd d 0 = 1 := by
  simp [scaleProd]

@[simp] theorem scaleProd_dim_zero (d : Fin 0 → ℝ) (ν : Fin 0 → ℕ) : scaleProd d ν = 1 := by
  simp [scaleProd]

theorem scaleProd_add (d : Fin n → ℝ) (μ ν : Fin n → ℕ) :
    scaleProd d (μ + ν) = scaleProd d μ * scaleProd d ν := by
  simp only [scaleProd, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem scaleProd_add_comm (d : Fin n → ℝ) (α β : Fin n → ℕ) :
    scaleProd d (α + β) = scaleProd d (β + α) := by
  rw [add_comm]

@[simp] theorem scaleProd_unitMidx (d : Fin n → ℝ) (k : Fin n) :
    scaleProd d (unitMidx k) = d k := by
  unfold scaleProd unitMidx
  rw [Finset.prod_eq_single k]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

@[simp] theorem scaleProd_ones (ν : Fin n → ℕ) : scaleProd (fun _ : Fin n => (1 : ℝ)) ν = 1 := by
  simp [scaleProd]

theorem scaleProd_pos {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 < d j) (ν : Fin n → ℕ) :
    0 < scaleProd d ν :=
  Finset.prod_pos fun j _ => pow_pos (hd j) (ν j)

theorem scaleProd_nonneg {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j) (ν : Fin n → ℕ) :
    0 ≤ scaleProd d ν :=
  Finset.prod_nonneg fun j _ => pow_nonneg (hd j) (ν j)

theorem scaleProd_le_one {d : Fin n → ℝ} (hd : IsScaleVec d) (ν : Fin n → ℕ) :
    scaleProd d ν ≤ 1 := by
  calc scaleProd d ν
      = ∏ j : Fin n, d j ^ ν j := rfl
    _ ≤ ∏ _ : Fin n, (1 : ℝ) :=
        finset_prod_le_prod_of_nonneg Finset.univ
          (fun j _ => pow_nonneg (hd.nonneg j) _)
          (fun j _ => pow_le_one₀ (hd.nonneg j) (hd.le_one j))
    _ = 1 := by simp

theorem scaleInvProd_eq_inv_scaleProd (d : Fin n → ℝ) (ν : Fin n → ℕ) :
    scaleInvProd d ν = (scaleProd d ν)⁻¹ := by
  simp only [scaleInvProd, scaleProd, inv_pow, Finset.prod_inv_distrib]

theorem scaleInvProd_eq_prod_inv_pow (d : Fin n → ℝ) (ν : Fin n → ℕ) :
    scaleInvProd d ν = ∏ j : Fin n, (d j ^ ν j)⁻¹ := by
  simp only [scaleInvProd, inv_pow]

theorem scaleInvProd_eq_prod_zpow (d : Fin n → ℝ) (ν : Fin n → ℕ) :
    scaleInvProd d ν = ∏ j : Fin n, (d j) ^ (-(ν j : ℤ)) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem scaleInvProd_eq_prod_rpow {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j) (ν : Fin n → ℕ) :
    scaleInvProd d ν = ∏ j : Fin n, Real.rpow (d j) (-(ν j : ℝ)) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  change (d j)⁻¹ ^ ν j = (d j) ^ (-(ν j : ℝ))
  rw [Real.rpow_neg (hd j), Real.rpow_natCast, inv_pow]

@[simp] theorem scaleInvProd_zero (d : Fin n → ℝ) : scaleInvProd d 0 = 1 := by
  simp [scaleInvProd]

@[simp] theorem scaleInvProd_dim_zero (d : Fin 0 → ℝ) (ν : Fin 0 → ℕ) :
    scaleInvProd d ν = 1 := by
  simp [scaleInvProd]

theorem scaleInvProd_add (d : Fin n → ℝ) (μ ν : Fin n → ℕ) :
    scaleInvProd d (μ + ν) = scaleInvProd d μ * scaleInvProd d ν := by
  simp only [scaleInvProd, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem scaleInvProd_add_comm (d : Fin n → ℝ) (α β : Fin n → ℕ) :
    scaleInvProd d (α + β) = scaleInvProd d (β + α) := by
  rw [add_comm]

@[simp] theorem scaleInvProd_unitMidx (d : Fin n → ℝ) (k : Fin n) :
    scaleInvProd d (unitMidx k) = (d k)⁻¹ := by
  rw [scaleInvProd_eq_inv_scaleProd, scaleProd_unitMidx]

@[simp] theorem scaleInvProd_ones (ν : Fin n → ℕ) :
    scaleInvProd (fun _ : Fin n => (1 : ℝ)) ν = 1 := by
  simp [scaleInvProd]

theorem scaleInvProd_pos {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 < d j) (ν : Fin n → ℕ) :
    0 < scaleInvProd d ν :=
  Finset.prod_pos fun j _ => pow_pos (inv_pos.mpr (hd j)) (ν j)

theorem scaleInvProd_nonneg {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j) (ν : Fin n → ℕ) :
    0 ≤ scaleInvProd d ν :=
  Finset.prod_nonneg fun j _ => pow_nonneg (inv_nonneg.mpr (hd j)) (ν j)

theorem one_le_scaleInvProd {d : Fin n → ℝ} (hd : IsScaleVec d) (ν : Fin n → ℕ) :
    1 ≤ scaleInvProd d ν := by
  calc (1 : ℝ)
      = ∏ _ : Fin n, (1 : ℝ) := by simp
    _ ≤ ∏ j : Fin n, (d j)⁻¹ ^ ν j :=
        finset_prod_le_prod_of_nonneg Finset.univ
          (fun _ _ => zero_le_one)
          (fun j _ => one_le_pow₀ (hd.one_le_inv j))

theorem scaleProd_mul_scaleInvProd {d : Fin n → ℝ} (hd : ∀ j : Fin n, d j ≠ 0) (ν : Fin n → ℕ) :
    scaleProd d ν * scaleInvProd d ν = 1 := by
  rw [scaleInvProd_eq_inv_scaleProd, mul_inv_cancel₀]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero (ν j) (hd j)

theorem scaleInvProd_anti {d₁ d₂ : Fin n → ℝ} (hd₁ : ∀ j : Fin n, 0 < d₁ j)
    (hle : ∀ j : Fin n, d₁ j ≤ d₂ j) (ν : Fin n → ℕ) :
    scaleInvProd d₂ ν ≤ scaleInvProd d₁ ν :=
  finset_prod_le_prod_of_nonneg Finset.univ
    (fun j _ => pow_nonneg (inv_nonneg.mpr ((hd₁ j).le.trans (hle j))) _)
    (fun j _ =>
      pow_le_pow_left₀ (inv_nonneg.mpr ((hd₁ j).le.trans (hle j))) (inv_anti₀ (hd₁ j) (hle j)) _)

end ScaleVecAPI

/-! ### 2. Scaled jet class `ScaledJet` (`𝓙^N_d(A; K)`) -/

/-- [c87:def:W7a-scaled-jet] The scaled jet class `𝓙^N_d(A; K)` of complex-valued functions
smooth on an open neighbourhood of `0 ∈ ℂⁿ` satisfying `‖D^α D̄^β f(0)‖ ≤ K A d^{-(α+β)}` for all
`α, β : Fin n → ℕ` with `|α| + |β| ≤ N` (Catlin 1987, §6, p. 164). -/
def ScaledJet {n : ℕ} (d : Fin n → ℝ) (N : ℕ) (A K : ℝ) : Set (Cn n → ℂ) :=
  {f : Cn n → ℂ |
    SmoothNear f 0 ∧
    ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
      ‖wirt α β f 0‖ ≤ K * A * scaleInvProd d (α + β)}

/-! ### 3. API for `ScaledJet` -/

section ScaledJetAPI

variable {n : ℕ}

/-- Pointwise Wirtinger derivative of a constant function `fun _ : Cn n => c`. -/
theorem wirt_const_apply (α β : Fin n → ℕ) (c : ℂ) (x : Cn n) :
    wirt α β (fun _ : Cn n => c) x = if α = 0 ∧ β = 0 then c else 0 := by
  by_cases hab : α = 0 ∧ β = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp
  · simp only [hab, ↓reduceIte]
    have hpos : 0 < midxAbs α + midxAbs β := by
      by_contra hnp
      have hz : midxAbs α = 0 ∧ midxAbs β = 0 := by omega
      have hα0 : α = 0 := funext fun j => Finset.sum_eq_zero_iff.mp hz.1 j (Finset.mem_univ j)
      have hβ0 : β = 0 := funext fun j => Finset.sum_eq_zero_iff.mp hz.2 j (Finset.mem_univ j)
      exact hab ⟨hα0, hβ0⟩
    exact Catlin.Cited.leibnizWirtinger_wirt_const_eq_zero c hpos x

/-- Exact Wirtinger derivative of a constant function `fun _ : Cn n => c`. -/
theorem wirt_const (α β : Fin n → ℕ) (c : ℂ) :
    wirt α β (fun _ : Cn n => c) =
      if α = 0 ∧ β = 0 then (fun _ : Cn n => c) else (0 : Cn n → ℂ) := by
  funext x
  rw [wirt_const_apply]
  by_cases hab : α = 0 ∧ β = 0 <;> simp [hab]

@[simp] theorem mem_ScaledJet_iff {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f : Cn n → ℂ} :
    f ∈ ScaledJet d N A K ↔
      SmoothNear f 0 ∧
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
        ‖wirt α β f 0‖ ≤ K * A * scaleInvProd d (α + β) :=
  Iff.rfl

namespace ScaledJet

theorem smoothNear {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) : SmoothNear f 0 :=
  hf.1

theorem norm_wirt_le {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) {α β : Fin n → ℕ} (h : midxAbs α + midxAbs β ≤ N) :
    ‖wirt α β f 0‖ ≤ K * A * scaleInvProd d (α + β) :=
  hf.2 α β h

theorem norm_eval_zero_le {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) : ‖f 0‖ ≤ K * A := by
  have h0 := hf.2 0 0 (by simp)
  simpa using h0

/-- Construct membership in `ScaledJet` from smoothness on an explicit open neighbourhood `U ∋ 0`. -/
theorem of_contDiffOn {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (h0 : (0 : Cn n) ∈ U)
    (hjet : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
      ‖wirt α β f 0‖ ≤ K * A * scaleInvProd d (α + β)) :
    f ∈ ScaledJet d N A K :=
  ⟨SmoothNear.of_contDiffOn hf hU h0, hjet⟩

/-- Construct membership of `cplx r` in `ScaledJet` for a real function `r` smooth on `U ∋ 0`. -/
theorem cplx_of_contDiffOn {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {r : Cn n → ℝ} {U : Set (Cn n)}
    (hr : ContDiffOn ℝ ∞ r U) (hU : IsOpen U) (h0 : (0 : Cn n) ∈ U)
    (hjet : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
      ‖wirt α β (cplx r) 0‖ ≤ K * A * scaleInvProd d (α + β)) :
    cplx r ∈ ScaledJet d N A K :=
  of_contDiffOn hr.cplx hU h0 hjet

/-- Germ invariance at `0`: `ScaledJet` depends only on smoothness near `0` and the germ at `0`. -/
theorem congr_of_eventuallyEq {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) (hg : SmoothNear g 0) (heq : f =ᶠ[nhds (0 : Cn n)] g) :
    g ∈ ScaledJet d N A K := by
  refine ⟨hg, fun α β hN => ?_⟩
  rw [← wirt_congr_of_eventuallyEq α β heq]
  exact hf.2 α β hN

/-- Constant function membership `(fun _ => c) ∈ 𝓙^N_d(A; K)` when `‖c‖ ≤ K A` and `0 ≤ K A`. -/
theorem const_mem {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j) (N : ℕ) {A K : ℝ}
    (hKA : 0 ≤ K * A) (c : ℂ) (hc : ‖c‖ ≤ K * A) :
    (fun _ : Cn n => c) ∈ ScaledJet d N A K := by
  refine ⟨SmoothNear.const c 0, fun α β _ => ?_⟩
  rw [wirt_const_apply]
  by_cases hab : α = 0 ∧ β = 0
  · rcases hab with ⟨rfl, rfl⟩
    simpa using hc
  · simp only [hab, ↓reduceIte, norm_zero]
    exact mul_nonneg hKA (scaleInvProd_nonneg hd (α + β))

theorem zero_mem {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j) (N : ℕ) {A K : ℝ}
    (hKA : 0 ≤ K * A) :
    (0 : Cn n → ℂ) ∈ ScaledJet d N A K :=
  const_mem hd N hKA 0 (by simpa using hKA)

/-- Order monotonicity `𝓙^N_d(A; K) ⊆ 𝓙^{N'}_d(A; K)` for `N' ≤ N`. -/
theorem mono_order {d : Fin n → ℝ} {N' N : ℕ} (hN : N' ≤ N) (A K : ℝ) :
    ScaledJet d N A K ⊆ ScaledJet d N' A K :=
  fun _ hf => ⟨hf.1, fun α β hle => hf.2 α β (hle.trans hN)⟩

/-- Full monotonicity `𝓙^N_d(A; K) ⊆ 𝓙^{N'}_d(A'; K')` for `N' ≤ N`, `A ≤ A'`, `K ≤ K'`
(`c87:aux:W7a-jet-calculus` (1)). -/
theorem mono {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j)
    {N' N : ℕ} (hN : N' ≤ N) {A A' K K' : ℝ}
    (hK_nn : 0 ≤ K) (hA'_nn : 0 ≤ A') (hA : A ≤ A') (hK : K ≤ K') :
    ScaledJet d N A K ⊆ ScaledJet d N' A' K' := by
  intro f hf
  refine ⟨hf.1, fun α β hle => ?_⟩
  have hKA : K * A ≤ K' * A' := by
    calc K * A ≤ K * A' := mul_le_mul_of_nonneg_left hA hK_nn
      _ ≤ K' * A' := mul_le_mul_of_nonneg_right hK hA'_nn
  exact (hf.2 α β (hle.trans hN)).trans
    (mul_le_mul_of_nonneg_right hKA (scaleInvProd_nonneg hd (α + β)))

/-- Rescaling identity `𝓙^N_d(c A; K) = 𝓙^N_d(A; c K)` (`c87:aux:W7a-jet-calculus` (1)). -/
theorem rescale (d : Fin n → ℝ) (N : ℕ) (c A K : ℝ) :
    ScaledJet d N (c * A) K = ScaledJet d N A (c * K) := by
  ext f
  simp only [mem_ScaledJet_iff]
  have hmul : K * (c * A) = c * K * A := by ring
  rw [hmul]

/-- Ordinary origin jet bounds `‖D^α D̄^β f(0)‖ ≤ K` (`|α| + |β| ≤ N`) imply
`f ∈ 𝓙^N_d(1; K)` whenever `d` is a scale vector and `0 ≤ K`
(`c87:aux:W7a-jet-calculus` (6)). -/
theorem of_origin_bound {d : Fin n → ℝ} (hd : IsScaleVec d) {N : ℕ} {K : ℝ} (hK : 0 ≤ K)
    {f : Cn n → ℂ} (hf : SmoothNear f 0)
    (hbound : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N → ‖wirt α β f 0‖ ≤ K) :
    f ∈ ScaledJet d N 1 K := by
  refine ⟨hf, fun α β hle => ?_⟩
  calc ‖wirt α β f 0‖ ≤ K := hbound α β hle
    _ = K * 1 * 1 := by ring
    _ ≤ K * 1 * scaleInvProd d (α + β) :=
      mul_le_mul_of_nonneg_left (one_le_scaleInvProd hd (α + β)) (by linarith)

/-- Sum rule: `f ∈ 𝓙^N_d(A; K)` and `g ∈ 𝓙^N_d(A; K')` imply `f + g ∈ 𝓙^N_d(A; K + K')`
(`c87:aux:W7a-jet-calculus` (2)). -/
theorem add {d : Fin n → ℝ} {N : ℕ} {A K K' : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) (hg : g ∈ ScaledJet d N A K') :
    (f + g) ∈ ScaledJet d N A (K + K') := by
  refine ⟨hf.1.add hg.1, fun α β hle => ?_⟩
  rw [wirt_add α β hf.1 hg.1]
  calc ‖wirt α β f 0 + wirt α β g 0‖
      ≤ ‖wirt α β f 0‖ + ‖wirt α β g 0‖ := norm_add_le _ _
    _ ≤ K * A * scaleInvProd d (α + β) + K' * A * scaleInvProd d (α + β) :=
        add_le_add (hf.2 α β hle) (hg.2 α β hle)
    _ = (K + K') * A * scaleInvProd d (α + β) := by ring

/-- Scalar multiplication rule: `f ∈ 𝓙^N_d(A; K)` implies `(fun z => c * f z) ∈ 𝓙^N_d(A; ‖c‖ * K)`
(`c87:aux:W7a-jet-calculus` (2)). -/
theorem const_mul {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} (c : ℂ) {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) :
    (fun z => c * f z) ∈ ScaledJet d N A (‖c‖ * K) := by
  refine ⟨hf.1.const_mul c, fun α β hle => ?_⟩
  rw [wirt_const_mul α β c f]
  change ‖c * wirt α β f 0‖ ≤ _
  rw [norm_mul]
  calc ‖c‖ * ‖wirt α β f 0‖
      ≤ ‖c‖ * (K * A * scaleInvProd d (α + β)) :=
        mul_le_mul_of_nonneg_left (hf.2 α β hle) (norm_nonneg c)
    _ = (‖c‖ * K) * A * scaleInvProd d (α + β) := by ring

/-- `ℂ`-scalar action variant `c • f ∈ 𝓙^N_d(A; ‖c‖ * K)`. -/
theorem smul {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} (c : ℂ) {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) :
    (c • f) ∈ ScaledJet d N A (‖c‖ * K) :=
  const_mul c hf

theorem neg {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) :
    (-f) ∈ ScaledJet d N A K := by
  have h := const_mul (-1 : ℂ) hf
  have hfn : (fun z => (-1 : ℂ) * f z) = -f := by funext z; simp
  have h1 : ‖(-1 : ℂ)‖ * K = K := by simp
  rwa [hfn, h1] at h

theorem sub {d : Fin n → ℝ} {N : ℕ} {A K K' : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) (hg : g ∈ ScaledJet d N A K') :
    (f - g) ∈ ScaledJet d N A (K + K') := by
  rw [sub_eq_add_neg]
  exact add hf (neg hg)

/-- Conjugation rule: `f ∈ 𝓙^N_d(A; K)` implies `(fun z => conj (f z)) ∈ 𝓙^N_d(A; K)`
(`c87:aux:W7a-jet-calculus` (3)). -/
theorem conjFn {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) :
    (fun z => conj (f z)) ∈ ScaledJet d N A K := by
  refine ⟨hf.1.conj, fun α β hle => ?_⟩
  rw [wirt_conj α β hf.1, Complex.norm_conj, scaleInvProd_add_comm]
  exact hf.2 β α (by omega)

/-- Real-part rule: `f ∈ 𝓙^N_d(A; K)` implies `cplx (fun z => (f z).re) ∈ 𝓙^N_d(A; K)`
(`c87:aux:W7a-jet-calculus` (3)). -/
theorem re {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) :
    cplx (fun z => (f z).re) ∈ ScaledJet d N A K := by
  have heq : cplx (fun z => (f z).re) =
      fun z => ((1 / 2 : ℂ)) * (f + fun w => conj (f w)) z := by
    funext z
    (apply Complex.ext <;> simp [cplx]); ring
  rw [heq]
  have hsum := add hf (conjFn hf)
  have hcm := const_mul (1 / 2 : ℂ) hsum
  have hnorm : ‖(1 / 2 : ℂ)‖ * (K + K) = K := by norm_num; ring
  rwa [hnorm] at hcm

/-- Imaginary-part rule: `f ∈ 𝓙^N_d(A; K)` implies `cplx (fun z => (f z).im) ∈ 𝓙^N_d(A; K)`
(`c87:aux:W7a-jet-calculus` (3)). -/
theorem im {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d N A K) :
    cplx (fun z => (f z).im) ∈ ScaledJet d N A K := by
  have heq : cplx (fun z => (f z).im) =
      fun z => (-(Complex.I / 2)) * (f - fun w => conj (f w)) z := by
    funext z
    (apply Complex.ext <;> simp [cplx]); ring
  rw [heq]
  have hdiff := sub hf (conjFn hf)
  have hcm := const_mul (-(Complex.I / 2)) hdiff
  have hnorm : ‖-(Complex.I / 2)‖ * (K + K) = K := by
    rw [norm_neg, norm_div, Complex.norm_I]
    norm_num
    ring
  rwa [hnorm] at hcm

private theorem midxAbs_add_eq (α β : Fin n → ℕ) : midxAbs (α + β) = midxAbs α + midxAbs β := by
  simp [midxAbs, Finset.sum_add_distrib]

/-- Product rule: `f ∈ 𝓙^N_d(A; K)` and `g ∈ 𝓙^N_d(B; K')` imply
`f * g ∈ 𝓙^N_d(A * B; 2^N * K * K')` (`c87:aux:W7a-jet-calculus` (4)). -/
theorem mul {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j) {N : ℕ} {A B K K' : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    {f g : Cn n → ℂ} (hf : f ∈ ScaledJet d N A K) (hg : g ∈ ScaledJet d N B K') :
    (f * g) ∈ ScaledJet d N (A * B) (2 ^ N * K * K') := by
  refine ⟨hf.1.mul hg.1, fun α β hle => ?_⟩
  rw [wirt_mul α β hf.1 hg.1]
  have hterm : ∀ μ ∈ Finset.Iic α, ∀ κ ∈ Finset.Iic β,
      ‖(midxChoose α μ : ℂ) * (midxChoose β κ : ℂ) * wirt μ κ f 0 * wirt (α - μ) (β - κ) g 0‖ ≤
        (midxChoose α μ * midxChoose β κ : ℕ) *
          (K * K' * (A * B) * scaleInvProd d (α + β)) := by
    intro μ hμ κ hκ
    have hμα : μ ≤ α := Finset.mem_Iic.mp hμ
    have hκβ : κ ≤ β := Finset.mem_Iic.mp hκ
    have hsplit_α : μ + (α - μ) = α := by
      funext j; exact Nat.add_sub_of_le (hμα j)
    have hsplit_β : κ + (β - κ) = β := by
      funext j; exact Nat.add_sub_of_le (hκβ j)
    have hle1 : midxAbs μ + midxAbs κ ≤ N := by
      have h1 : midxAbs μ ≤ midxAbs α := Finset.sum_le_sum fun j _ => hμα j
      have h2 : midxAbs κ ≤ midxAbs β := Finset.sum_le_sum fun j _ => hκβ j
      omega
    have hle2 : midxAbs (α - μ) + midxAbs (β - κ) ≤ N := by
      have h1 : midxAbs (α - μ) ≤ midxAbs α := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : midxAbs (β - κ) ≤ midxAbs β := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      omega
    have hprod_norm :
        ‖wirt μ κ f 0‖ * ‖wirt (α - μ) (β - κ) g 0‖ ≤
          (K * A * scaleInvProd d (μ + κ)) *
            (K' * B * scaleInvProd d ((α - μ) + (β - κ))) :=
      mul_le_mul (hf.2 μ κ hle1) (hg.2 (α - μ) (β - κ) hle2) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hK hA) (scaleInvProd_nonneg hd _))
    have hscale :
        scaleInvProd d (μ + κ) * scaleInvProd d ((α - μ) + (β - κ)) =
          scaleInvProd d (α + β) := by
      rw [← scaleInvProd_add]
      congr 1
      funext j
      have hja := congrFun hsplit_α j
      have hjb := congrFun hsplit_β j
      simp only [Pi.add_apply] at hja hjb ⊢
      omega
    simp only [norm_mul, Complex.norm_natCast, Nat.cast_mul]
    calc (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) * ‖wirt μ κ f 0‖ *
            ‖wirt (α - μ) (β - κ) g 0‖
        = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
            (‖wirt μ κ f 0‖ * ‖wirt (α - μ) (β - κ) g 0‖) := by ring
      _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
            ((K * A * scaleInvProd d (μ + κ)) *
              (K' * B * scaleInvProd d ((α - μ) + (β - κ)))) :=
          mul_le_mul_of_nonneg_left hprod_norm (by positivity)
      _ = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
            (K * K' * (A * B) *
              (scaleInvProd d (μ + κ) * scaleInvProd d ((α - μ) + (β - κ)))) := by ring
      _ = ((midxChoose α μ : ℝ) * (midxChoose β κ : ℝ)) *
            (K * K' * (A * B) * scaleInvProd d (α + β)) := by rw [hscale]
  have hsum_norm :
      ‖∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
          (midxChoose α μ : ℂ) * (midxChoose β κ : ℂ) * wirt μ κ f 0 *
            wirt (α - μ) (β - κ) g 0‖ ≤
        ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
          ((midxChoose α μ * midxChoose β κ : ℕ) : ℝ) *
            (K * K' * (A * B) * scaleInvProd d (α + β)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ hμ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ hκ => hterm μ hμ κ hκ)
  have hbinom :
      (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
        ((midxChoose α μ * midxChoose β κ : ℕ) : ℝ)) =
        (2 : ℝ) ^ (midxAbs α + midxAbs β) := by
    have hnat := sum_Iic_midxChoose_mul α β
    exact_mod_cast hnat
  have h2pow : (2 : ℝ) ^ (midxAbs α + midxAbs β) ≤ (2 : ℝ) ^ N :=
    pow_le_pow_right₀ (by norm_num) hle
  have hnonneg_tail : 0 ≤ K * K' * (A * B) * scaleInvProd d (α + β) :=
    mul_nonneg (mul_nonneg (mul_nonneg hK hK') (mul_nonneg hA hB))
      (scaleInvProd_nonneg hd (α + β))
  calc ‖∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
          (midxChoose α μ : ℂ) * (midxChoose β κ : ℂ) * wirt μ κ f 0 *
            wirt (α - μ) (β - κ) g 0‖
      ≤ (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
          ((midxChoose α μ * midxChoose β κ : ℕ) : ℝ)) *
            (K * K' * (A * B) * scaleInvProd d (α + β)) := by
        simpa [Finset.sum_mul] using hsum_norm
    _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) *
          (K * K' * (A * B) * scaleInvProd d (α + β)) := by rw [hbinom]
    _ ≤ (2 : ℝ) ^ N * (K * K' * (A * B) * scaleInvProd d (α + β)) :=
        mul_le_mul_of_nonneg_right h2pow hnonneg_tail
    _ = (2 ^ N * K * K') * (A * B) * scaleInvProd d (α + β) := by ring

/-- Holomorphic derivative rule: `f ∈ 𝓙^{N+1}_d(A; K)` implies
`∂_{z_k} f ∈ 𝓙^N_d(A / d_k; K)` (`c87:aux:W7a-jet-calculus` (5)). -/
theorem dz {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} (k : Fin n) {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d (N + 1) A K) :
    Catlin.dz k f ∈ ScaledJet d N (A / d k) K := by
  refine ⟨hf.1.dz k, fun α β hle => ?_⟩
  rw [wirt_dz k α β hf.1]
  change ‖wirt (α + unitMidx k) β f 0‖ ≤ _
  have hord : midxAbs (α + unitMidx k) + midxAbs β ≤ N + 1 := by
    rw [midxAbs_add_eq, midxAbs_unitMidx]
    omega
  have hadd : α + unitMidx k + β = (α + β) + unitMidx k := by
    funext j; simp [Pi.add_apply]; omega
  calc ‖wirt (α + unitMidx k) β f 0‖
      ≤ K * A * scaleInvProd d (α + unitMidx k + β) := hf.2 (α + unitMidx k) β hord
    _ = K * A * (scaleInvProd d (α + β) * (d k)⁻¹) := by
        rw [hadd, scaleInvProd_add, scaleInvProd_unitMidx]
    _ = K * (A / d k) * scaleInvProd d (α + β) := by
        rw [div_eq_mul_inv]; ring

/-- Antiholomorphic derivative rule: `f ∈ 𝓙^{N+1}_d(A; K)` implies
`∂_{z̄_k} f ∈ 𝓙^N_d(A / d_k; K)` (`c87:aux:W7a-jet-calculus` (5)). -/
theorem dzbar {d : Fin n → ℝ} {N : ℕ} {A K : ℝ} (k : Fin n) {f : Cn n → ℂ}
    (hf : f ∈ ScaledJet d (N + 1) A K) :
    Catlin.dzbar k f ∈ ScaledJet d N (A / d k) K := by
  refine ⟨hf.1.dzbar k, fun α β hle => ?_⟩
  rw [wirt_dzbar k α β hf.1]
  change ‖wirt α (β + unitMidx k) f 0‖ ≤ _
  have hord : midxAbs α + midxAbs (β + unitMidx k) ≤ N + 1 := by
    rw [midxAbs_add_eq, midxAbs_unitMidx]
    omega
  have hadd : α + (β + unitMidx k) = (α + β) + unitMidx k := by
    funext j; simp [Pi.add_apply]; omega
  calc ‖wirt α (β + unitMidx k) f 0‖
      ≤ K * A * scaleInvProd d (α + (β + unitMidx k)) := hf.2 α (β + unitMidx k) hord
    _ = K * A * (scaleInvProd d (α + β) * (d k)⁻¹) := by
        rw [hadd, scaleInvProd_add, scaleInvProd_unitMidx]
    _ = K * (A / d k) * scaleInvProd d (α + β) := by
        rw [div_eq_mul_inv]; ring

end ScaledJet

end ScaledJetAPI

end Catlin.C87
