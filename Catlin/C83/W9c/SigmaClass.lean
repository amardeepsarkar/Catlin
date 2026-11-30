import Catlin.C83.W9a.TangentialNorm

/-!
# Catlin.C83.W9c.SigmaClass

Iterated tangential and full-chart partial derivatives `partialTangentialMidx`, `partialChartMidx`,
and the class `Catlin.C83.W9.sigmaClass` (`𝒞(σ, Λ₀, M, N)`) of `σ`-scaled `C_c^∞(ℝ^{2n})`
multipliers supported in a tangential cylinder `B_{Λ₀ σ}(x₀') × ℝ` (Definition 21.5, blueprint
`c83:aux:W9-sigma-class`).

## Main declarations

* `tanMultiOrder β` (`|β| = ∑_i β_i`) and `chartMultiOrder γ` (`|γ| = ∑_μ γ_μ`).
* `partialTangentialMidx β ψ` (`∂_{x'}^β ψ`) and `partialChartMidx γ ψ` (`∂_y^γ ψ`), with exact
  coordinate-power specialization `partialTangentialMidx_single` (`∂_{x'}^{m e_j} = ∂_{x_j}^m`,
  for `c83:aux:W9-mult-rho` Step 2), smoothness preservation, and support containment
  `tsupport_partialTangentialMidx_subset`.
* Primary blueprint node `Catlin.C83.W9.sigmaClass σ Λ₀ M N` (`[c83:aux:W9-sigma-class]`),
  together with real-valued companion `sigmaClassReal` and entrywise matrix companion
  `sigmaClassMatrix`.
* Complete API: `zero_mem_sigmaClass`, parameter monotonicities (`sigmaClass_mono_M`,
  `sigmaClass_mono_Λ₀`, `sigmaClass_anti_N`), `rpow` bridge `norm_partialTangentialMidx_le_rpow`,
  pointwise sup bound `norm_le_of_mem_sigmaClass`, slice support containment
  `tsupport_slice_subset_ball`, and out-of-range `= ∅` lemmas.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff BigOperators

namespace Catlin.C83.W9

/-! ## 1. Iterated tangential and full-chart partial derivatives -/

section MultiIndexDerivatives

variable {d n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Order `|β| = ∑_{i < d} β_i` of a tangential multi-index `β : Fin d → ℕ`. -/
def tanMultiOrder (β : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, β i

/-- Order `|γ| = ∑_{μ < 2n} γ_μ` of a full-chart multi-index `γ : Fin (2 * n) → ℕ`. -/
def chartMultiOrder (γ : Fin (2 * n) → ℕ) : ℕ :=
  ∑ μ : Fin (2 * n), γ μ

@[simp] theorem tanMultiOrder_zero : tanMultiOrder (0 : Fin d → ℕ) = 0 := by
  simp [tanMultiOrder]

@[simp] theorem tanMultiOrder_single (i : Fin d) (k : ℕ) :
    tanMultiOrder (Pi.single i k) = k := by
  simp [tanMultiOrder]

@[simp] theorem chartMultiOrder_zero : chartMultiOrder (0 : Fin (2 * n) → ℕ) = 0 := by
  simp [chartMultiOrder]

@[simp] theorem chartMultiOrder_single (μ : Fin (2 * n)) (k : ℕ) :
    chartMultiOrder (Pi.single μ k) = k := by
  simp [chartMultiOrder]

/-- Iterated tangential partial derivative `∂_{x'}^β ψ` on `ℝ^d × ℝ` (`c83:aux:W9-sigma-class`). -/
noncomputable def partialTangentialMidx (β : Fin d → ℕ)
    (ψ : C87.TangentialSpace d × ℝ → F) : C87.TangentialSpace d × ℝ → F :=
  (List.finRange d).foldr (fun i g => (C87.partialTangential i)^[β i] g) ψ

/-- Iterated full-chart partial derivative `∂_y^γ ψ` on `ChartSpace n = ℝ^{2n-1} × ℝ`. -/
noncomputable def partialChartMidx (γ : Fin (2 * n) → ℕ)
    (ψ : C87.ChartSpace n → F) : C87.ChartSpace n → F :=
  (List.finRange (2 * n)).foldr (fun μ g => (C87.partialChart μ)^[γ μ] g) ψ

private theorem foldr_iterate_zero (l : List (Fin d))
    (ψ : C87.TangentialSpace d × ℝ → F) :
    l.foldr (fun i g => (C87.partialTangential i)^[(0 : Fin d → ℕ) i] g) ψ = ψ := by
  induction l with
  | nil => rfl
  | cons a tl ih => exact ih

@[simp] theorem partialTangentialMidx_zero (ψ : C87.TangentialSpace d × ℝ → F) :
    partialTangentialMidx (0 : Fin d → ℕ) ψ = ψ :=
  foldr_iterate_zero (List.finRange d) ψ

private theorem foldr_chart_iterate_zero (l : List (Fin (2 * n)))
    (ψ : C87.ChartSpace n → F) :
    l.foldr (fun μ g => (C87.partialChart μ)^[(0 : Fin (2 * n) → ℕ) μ] g) ψ = ψ := by
  induction l with
  | nil => rfl
  | cons a tl ih => exact ih

@[simp] theorem partialChartMidx_zero (ψ : C87.ChartSpace n → F) :
    partialChartMidx (0 : Fin (2 * n) → ℕ) ψ = ψ :=
  foldr_chart_iterate_zero (List.finRange (2 * n)) ψ

@[simp] theorem partialTangential_zero_fn (i : Fin d) :
    C87.partialTangential i (0 : C87.TangentialSpace d × ℝ → F) = 0 := by
  funext y
  change fderiv ℝ (fun _ : C87.TangentialSpace d × ℝ => (0 : F)) y (C87.tangentialUnit i) = 0
  simp

private theorem iterate_partialTangential_zero_fn (i : Fin d) (k : ℕ) :
    (C87.partialTangential i)^[k] (0 : C87.TangentialSpace d × ℝ → F) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

@[simp] theorem partialTangentialMidx_zero_fn (β : Fin d → ℕ) :
    partialTangentialMidx β (0 : C87.TangentialSpace d × ℝ → F) = 0 := by
  unfold partialTangentialMidx
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons i tl ih => simp [ih, iterate_partialTangential_zero_fn]

private theorem foldr_single_notMem (i : Fin d) (k : ℕ) :
    ∀ (l : List (Fin d)), i ∉ l →
      ∀ (ψ : C87.TangentialSpace d × ℝ → F),
        l.foldr (fun j g => (C87.partialTangential j)^[(Pi.single i k : Fin d → ℕ) j] g) ψ = ψ
  | [], _, _ => rfl
  | j :: tl, hnot, ψ => by
      have hne : j ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
      have htl : i ∉ tl := fun h => hnot (List.mem_cons_of_mem j h)
      simp [Pi.single_eq_of_ne hne, foldr_single_notMem i k tl htl ψ]

private theorem foldr_single_mem_nodup (i : Fin d) (k : ℕ) :
    ∀ (l : List (Fin d)), l.Nodup → i ∈ l →
      ∀ (ψ : C87.TangentialSpace d × ℝ → F),
        l.foldr (fun j g => (C87.partialTangential j)^[(Pi.single i k : Fin d → ℕ) j] g) ψ =
          (C87.partialTangential i)^[k] ψ
  | [], _, hmem, _ => nomatch hmem
  | j :: tl, hnd, hmem, ψ => by
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [foldr_single_notMem i k tl hnd.1 ψ]
      · have hne : j ≠ i := fun h => hnd.1 (h ▸ htl)
        simp [Pi.single_eq_of_ne hne, foldr_single_mem_nodup i k tl hnd.2 htl ψ]

/-- Along a single coordinate multi-index `k • e_i`, `partialTangentialMidx (Pi.single i k) ψ`
is the `k`-fold iterate `(∂_{x_i})^k ψ` (`c83:aux:W9-mult-rho` Step 2). -/
@[simp] theorem partialTangentialMidx_single (i : Fin d) (k : ℕ)
    (ψ : C87.TangentialSpace d × ℝ → F) :
    partialTangentialMidx (Pi.single i k) ψ = (C87.partialTangential i)^[k] ψ :=
  foldr_single_mem_nodup i k (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i) ψ

theorem partialTangentialMidx_single_one (i : Fin d)
    (ψ : C87.TangentialSpace d × ℝ → F) :
    partialTangentialMidx (Pi.single i 1) ψ = C87.partialTangential i ψ := by
  simp

theorem contDiff_partialTangential (i : Fin d) {g : C87.TangentialSpace d × ℝ → F}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (C87.partialTangential i g) := by
  change ContDiff ℝ ∞ (fun y => fderiv ℝ g y (C87.tangentialUnit i))
  exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_iterate_partialTangential (i : Fin d) (k : ℕ)
    {g : C87.TangentialSpace d × ℝ → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ ((C87.partialTangential i)^[k] g) := by
  induction k generalizing g with
  | zero => exact hg
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_partialTangential i (ih hg)

theorem contDiff_partialTangentialMidx (β : Fin d → ℕ)
    {ψ : C87.TangentialSpace d × ℝ → F} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (partialTangentialMidx β ψ) := by
  unfold partialTangentialMidx
  generalize List.finRange d = l
  induction l with
  | nil => exact hψ
  | cons i tl ih => exact contDiff_iterate_partialTangential i (β i) ih

theorem contDiff_partialChart (μ : Fin (2 * n)) {g : C87.ChartSpace n → F}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (C87.partialChart μ g) := by
  change ContDiff ℝ ∞ (fun y => fderiv ℝ g y (C87.chartBasisVec n μ))
  exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem tsupport_partialTangential_subset (i : Fin d)
    (g : C87.TangentialSpace d × ℝ → F) :
    tsupport (C87.partialTangential i g) ⊆ tsupport g := by
  intro y hy
  by_contra hnot
  have hopen : IsOpen (tsupport g)ᶜ := isClosed_tsupport g |>.isOpen_compl
  have hev0 : C87.partialTangential i g =ᶠ[nhds y] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with w hw
    have hg0 : g =ᶠ[nhds w] (fun _ => (0 : F)) := by
      filter_upwards [hopen.mem_nhds hw] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    change fderiv ℝ g w (C87.tangentialUnit i) = 0
    rw [hg0.fderiv_eq]
    simp
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev0) hy

theorem tsupport_iterate_partialTangential_subset (i : Fin d) (k : ℕ)
    (g : C87.TangentialSpace d × ℝ → F) :
    tsupport ((C87.partialTangential i)^[k] g) ⊆ tsupport g := by
  induction k generalizing g with
  | zero => exact Set.Subset.rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (tsupport_partialTangential_subset i _).trans (ih g)

theorem tsupport_partialTangentialMidx_subset (β : Fin d → ℕ)
    (ψ : C87.TangentialSpace d × ℝ → F) :
    tsupport (partialTangentialMidx β ψ) ⊆ tsupport ψ := by
  unfold partialTangentialMidx
  generalize List.finRange d = l
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i tl ih => exact (tsupport_iterate_partialTangential_subset i (β i) _).trans ih

theorem hasCompactSupport_partialTangentialMidx (β : Fin d → ℕ)
    {ψ : C87.TangentialSpace d × ℝ → F} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (partialTangentialMidx β ψ) :=
  HasCompactSupport.of_support_subset_isCompact hψ
    (subset_tsupport _ |>.trans (tsupport_partialTangentialMidx_subset β ψ))

theorem tsupport_partialChart_subset (μ : Fin (2 * n)) (g : C87.ChartSpace n → F) :
    tsupport (C87.partialChart μ g) ⊆ tsupport g := by
  intro y hy
  by_contra hnot
  have hopen : IsOpen (tsupport g)ᶜ := isClosed_tsupport g |>.isOpen_compl
  have hev0 : C87.partialChart μ g =ᶠ[nhds y] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with w hw
    have hg0 : g =ᶠ[nhds w] (fun _ => (0 : F)) := by
      filter_upwards [hopen.mem_nhds hw] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    change fderiv ℝ g w (C87.chartBasisVec n μ) = 0
    rw [hg0.fderiv_eq]
    simp
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev0) hy

theorem hasCompactSupport_partialChart (μ : Fin (2 * n))
    {g : C87.ChartSpace n → F} (hg : HasCompactSupport g) :
    HasCompactSupport (C87.partialChart μ g) :=
  HasCompactSupport.of_support_subset_isCompact hg
    (subset_tsupport _ |>.trans (tsupport_partialChart_subset μ g))

theorem clm_comp_partialTangential (L : E →L[ℝ] F) (i : Fin d)
    {g : C87.TangentialSpace d × ℝ → E} (hg : ContDiff ℝ ∞ g) :
    C87.partialTangential i (fun y => L (g y)) = fun y => L (C87.partialTangential i g y) := by
  funext y
  have hd : DifferentiableAt ℝ g y := hg.differentiable (by simp) y
  change fderiv ℝ (L ∘ g) y (C87.tangentialUnit i) = L (fderiv ℝ g y (C87.tangentialUnit i))
  rw [fderiv_comp y L.differentiableAt hd, L.fderiv, ContinuousLinearMap.comp_apply]

theorem clm_comp_iterate_partialTangential (L : E →L[ℝ] F) (i : Fin d) (k : ℕ)
    {g : C87.TangentialSpace d × ℝ → E} (hg : ContDiff ℝ ∞ g) :
    (C87.partialTangential i)^[k] (fun y => L (g y)) =
      fun y => L ((C87.partialTangential i)^[k] g y) := by
  induction k generalizing g with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hg,
        clm_comp_partialTangential L i (contDiff_iterate_partialTangential i m hg)]

theorem clm_comp_partialTangentialMidx (L : E →L[ℝ] F) (β : Fin d → ℕ)
    {ψ : C87.TangentialSpace d × ℝ → E} (hψ : ContDiff ℝ ∞ ψ) :
    partialTangentialMidx β (fun y => L (ψ y)) =
      fun y => L (partialTangentialMidx β ψ y) := by
  unfold partialTangentialMidx
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons i tl ih =>
      have hsm : ContDiff ℝ ∞
          (tl.foldr (fun j g => (C87.partialTangential j)^[β j] g) ψ) := by
        clear ih
        induction tl with
        | nil => exact hψ
        | cons j tl' ih' => exact contDiff_iterate_partialTangential j (β j) ih'
      simp only [List.foldr_cons]
      rw [ih, clm_comp_iterate_partialTangential L i (β i) hsm]

theorem partialTangential_add (i : Fin d)
    {f g : C87.TangentialSpace d × ℝ → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    C87.partialTangential i (fun y => f y + g y) =
      fun y => C87.partialTangential i f y + C87.partialTangential i g y := by
  funext y
  have hdf : DifferentiableAt ℝ f y := hf.differentiable (by simp) y
  have hdg : DifferentiableAt ℝ g y := hg.differentiable (by simp) y
  change fderiv ℝ (f + g) y (C87.tangentialUnit i) =
    fderiv ℝ f y (C87.tangentialUnit i) + fderiv ℝ g y (C87.tangentialUnit i)
  rw [(hdf.hasFDerivAt.add hdg.hasFDerivAt).fderiv]
  rfl

theorem iterate_partialTangential_add (i : Fin d) (k : ℕ)
    {f g : C87.TangentialSpace d × ℝ → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (C87.partialTangential i)^[k] (fun y => f y + g y) =
      fun y => (C87.partialTangential i)^[k] f y + (C87.partialTangential i)^[k] g y := by
  induction k generalizing f g with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih hf hg,
        partialTangential_add i (contDiff_iterate_partialTangential i m hf)
          (contDiff_iterate_partialTangential i m hg)]

theorem partialTangentialMidx_add (β : Fin d → ℕ)
    {f g : C87.TangentialSpace d × ℝ → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialTangentialMidx β (fun y => f y + g y) =
      fun y => partialTangentialMidx β f y + partialTangentialMidx β g y := by
  unfold partialTangentialMidx
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons i tl ih =>
      have hsm_f : ContDiff ℝ ∞
          (tl.foldr (fun j h => (C87.partialTangential j)^[β j] h) f) := by
        clear ih
        induction tl with
        | nil => exact hf
        | cons j tl' ih' => exact contDiff_iterate_partialTangential j (β j) ih'
      have hsm_g : ContDiff ℝ ∞
          (tl.foldr (fun j h => (C87.partialTangential j)^[β j] h) g) := by
        clear ih hsm_f
        induction tl with
        | nil => exact hg
        | cons j tl' ih' => exact contDiff_iterate_partialTangential j (β j) ih'
      simp only [List.foldr_cons]
      rw [ih, iterate_partialTangential_add i (β i) hsm_f hsm_g]

/-- Ordered sequence of tangential partial derivatives along `w : List (Fin d)`. -/
noncomputable def partialTangentialList (w : List (Fin d))
    (b : C87.TangentialSpace d × ℝ → F) : C87.TangentialSpace d × ℝ → F :=
  w.foldr C87.partialTangential b

theorem contDiff_partialTangentialList (w : List (Fin d))
    {b : C87.TangentialSpace d × ℝ → F} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (partialTangentialList w b) := by
  induction w with
  | nil => exact hb
  | cons i tl ih => exact contDiff_partialTangential i ih

theorem tsupport_partialTangentialList_subset (w : List (Fin d))
    (b : C87.TangentialSpace d × ℝ → F) :
    tsupport (partialTangentialList w b) ⊆ tsupport b := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons i tl ih => exact (tsupport_partialTangential_subset i _).trans ih

theorem partialTangential_mul (i : Fin d)
    {b ψ : C87.TangentialSpace d × ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (hψ : ContDiff ℝ ∞ ψ) :
    C87.partialTangential i (fun y => b y * ψ y) =
      fun y => C87.partialTangential i b y * ψ y + b y * C87.partialTangential i ψ y := by
  funext y
  have hdb : DifferentiableAt ℝ b y := hb.differentiable (by simp) y
  have hdψ : DifferentiableAt ℝ ψ y := hψ.differentiable (by simp) y
  change fderiv ℝ (b * ψ) y (C87.tangentialUnit i) =
    C87.partialTangential i b y * ψ y + b y * C87.partialTangential i ψ y
  rw [(hdb.hasFDerivAt.mul hdψ.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, C87.partialTangential, smul_eq_mul]
  ring

private noncomputable def foldMidxAux (l : List (Fin d)) (α : Fin d → ℕ)
    (f : C87.TangentialSpace d × ℝ → ℂ) : C87.TangentialSpace d × ℝ → ℂ :=
  l.foldr (fun j g => (C87.partialTangential j)^[α j] g) f

private theorem contDiff_foldMidxAux (l : List (Fin d)) (α : Fin d → ℕ)
    {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (foldMidxAux l α f) := by
  induction l with
  | nil => exact hf
  | cons j tl ih => exact contDiff_iterate_partialTangential j (α j) ih

private theorem foldMidxAux_add (l : List (Fin d)) (α : Fin d → ℕ)
    {f g : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    foldMidxAux l α (fun y => f y + g y) =
      fun y => foldMidxAux l α f y + foldMidxAux l α g y := by
  induction l with
  | nil => rfl
  | cons j tl ih =>
      change (C87.partialTangential j)^[α j] (foldMidxAux tl α (fun y => f y + g y)) =
        fun y => (C87.partialTangential j)^[α j] (foldMidxAux tl α f) y +
          (C87.partialTangential j)^[α j] (foldMidxAux tl α g) y
      rw [ih, iterate_partialTangential_add j (α j)
        (contDiff_foldMidxAux tl α hf) (contDiff_foldMidxAux tl α hg)]

private theorem foldMidxAux_congr_of_mem {l : List (Fin d)} {α₁ α₂ : Fin d → ℕ}
    (h : ∀ j ∈ l, α₁ j = α₂ j) (f : C87.TangentialSpace d × ℝ → ℂ) :
    foldMidxAux l α₁ f = foldMidxAux l α₂ f := by
  induction l with
  | nil => rfl
  | cons j tl ih =>
      change (C87.partialTangential j)^[α₁ j] (foldMidxAux tl α₁ f) =
        (C87.partialTangential j)^[α₂ j] (foldMidxAux tl α₂ f)
      rw [h j List.mem_cons_self, ih fun r hr => h r (List.mem_cons_of_mem j hr)]

private theorem map_sum_congr_of_mem {l : List (Fin d)} {α₁ α₂ : Fin d → ℕ}
    (h : ∀ j ∈ l, α₁ j = α₂ j) :
    (l.map α₁).sum = (l.map α₂).sum := by
  induction l with
  | nil => rfl
  | cons j tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h j List.mem_cons_self, ih fun r hr => h r (List.mem_cons_of_mem j hr)]

private theorem norm_foldMidxAux_mul_le (l : List (Fin d)) (hl : l.Nodup) :
    ∀ (α : Fin d → ℕ) {b ψ : C87.TangentialSpace d × ℝ → ℂ},
      ContDiff ℝ ∞ b → ContDiff ℝ ∞ ψ →
      ∀ {σ B M : ℝ}, σ ∈ Set.Ioc 0 1 → 0 ≤ B → 0 ≤ M →
      (∀ w : List (Fin d), w.length ≤ (l.map α).sum →
        ∀ y, ‖partialTangentialList w b y‖ ≤ B) →
      (∀ γ : Fin d → ℕ, (∀ j ∈ l, γ j ≤ α j) →
        ∀ y, ‖foldMidxAux l γ ψ y‖ ≤ M * (σ ^ (l.map γ).sum)⁻¹) →
      ∀ (y : C87.TangentialSpace d × ℝ),
      ‖foldMidxAux l α (fun z => b z * ψ z) y‖ ≤
        (2 : ℝ) ^ (l.map α).sum * B * M * (σ ^ (l.map α).sum)⁻¹ := by
  induction l using List.reverseRecOn with
  | nil =>
      intro α b ψ _ _ σ B M _ hB _ hbd_b hbd_ψ y
      have hb0 := hbd_b [] (by simp) y
      have hψ0 := hbd_ψ α (fun _ h => nomatch h) y
      simp only [foldMidxAux, List.foldr_nil, List.map_nil, List.sum_nil, pow_zero, inv_one,
        one_mul, mul_one, norm_mul] at hb0 hψ0 ⊢
      exact mul_le_mul hb0 hψ0 (norm_nonneg _) hB
  | append_singleton init i ih_init =>
      have hnot_mem : i ∉ init := by
        rw [List.nodup_append] at hl
        intro him
        exact hl.2.2 i him i (List.mem_singleton_self i) rfl
      have hnd_init : init.Nodup := (List.nodup_append.mp hl).1
      have ih := ih_init hnd_init
      intro α
      suffices hstep : ∀ (k : ℕ) (α' : Fin d → ℕ), α' i = k →
          (∀ j ∈ init, α' j = α j) →
          ∀ {b ψ : C87.TangentialSpace d × ℝ → ℂ},
            ContDiff ℝ ∞ b → ContDiff ℝ ∞ ψ →
            ∀ {σ B M : ℝ}, σ ∈ Set.Ioc 0 1 → 0 ≤ B → 0 ≤ M →
            (∀ w : List (Fin d), w.length ≤ ((init ++ [i]).map α').sum →
              ∀ y, ‖partialTangentialList w b y‖ ≤ B) →
            (∀ γ : Fin d → ℕ, (∀ j ∈ init ++ [i], γ j ≤ α' j) →
              ∀ y, ‖foldMidxAux (init ++ [i]) γ ψ y‖ ≤ M * (σ ^ ((init ++ [i]).map γ).sum)⁻¹) →
            ∀ (y : C87.TangentialSpace d × ℝ),
            ‖foldMidxAux (init ++ [i]) α' (fun z => b z * ψ z) y‖ ≤
              (2 : ℝ) ^ ((init ++ [i]).map α').sum * B * M *
                (σ ^ ((init ++ [i]).map α').sum)⁻¹ by
        intro b ψ hb hψ σ B M hσ hB hM hbd_b hbd_ψ y
        exact hstep (α i) α rfl (fun _ _ => rfl) hb hψ hσ hB hM hbd_b hbd_ψ y
      intro k
      induction k with
      | zero =>
          intro α' hα'0 _ b ψ hb hψ σ B M hσ hB hM hbd_b hbd_ψ y
          have hsum_eq : ((init ++ [i]).map α').sum = (init.map α').sum := by
            simp [hα'0]
          have hfold_eq : foldMidxAux (init ++ [i]) α' (fun z => b z * ψ z) =
              foldMidxAux init α' (fun z => b z * ψ z) := by
            simp [foldMidxAux, List.foldr_append, hα'0]
          rw [hsum_eq, hfold_eq]
          refine ih α' hb hψ hσ hB hM (fun w hw => hbd_b w (hsum_eq ▸ hw)) (fun γ hγ z => ?_) y
          classical
          let γ₀ : Fin d → ℕ := Function.update γ i 0
          have hγ₀_init : ∀ j ∈ init, γ₀ j = γ j := fun j hj =>
            Function.update_of_ne (fun heq : j = i => hnot_mem (heq ▸ hj)) 0 γ
          have hγ₀_le : ∀ j ∈ init ++ [i], γ₀ j ≤ α' j := by
            intro j hj
            rcases List.mem_append.mp hj with hj_in | hj_i
            · rw [hγ₀_init j hj_in]
              exact hγ j hj_in
            · rw [List.mem_singleton.mp hj_i]
              simp [γ₀, hα'0]
          have hf_eq : foldMidxAux init γ ψ = foldMidxAux (init ++ [i]) γ₀ ψ := by
            rw [← foldMidxAux_congr_of_mem hγ₀_init ψ]
            simp [foldMidxAux, List.foldr_append, γ₀]
          have hs_eq : (init.map γ).sum = ((init ++ [i]).map γ₀).sum := by
            rw [← map_sum_congr_of_mem hγ₀_init]
            simp [γ₀]
          rw [hf_eq, hs_eq]
          exact hbd_ψ γ₀ hγ₀_le z
      | succ m ihm =>
          intro α' hα's hα'_init b ψ hb hψ σ B M hσ hB hM hbd_b hbd_ψ y
          classical
          let α₀ : Fin d → ℕ := Function.update α' i m
          have hα₀_i : α₀ i = m := Function.update_self i m α'
          have hα₀_init : ∀ j ∈ init, α₀ j = α' j := fun j hj =>
            Function.update_of_ne (fun heq : j = i => hnot_mem (heq ▸ hj)) m α'
          have hsum_succ : ((init ++ [i]).map α').sum = ((init ++ [i]).map α₀).sum + 1 := by
            simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              hα's, hα₀_i]
            rw [map_sum_congr_of_mem hα₀_init]
            omega
          have hsplit : foldMidxAux (init ++ [i]) α' (fun z => b z * ψ z) y =
              foldMidxAux (init ++ [i]) α₀ (fun z => C87.partialTangential i b z * ψ z) y +
                foldMidxAux (init ++ [i]) α₀ (fun z => b z * C87.partialTangential i ψ z) y := by
            have h1 : foldMidxAux (init ++ [i]) α' (fun z => b z * ψ z) =
                foldMidxAux init α'
                  ((C87.partialTangential i)^[m + 1] (fun z => b z * ψ z)) := by
              simp [foldMidxAux, List.foldr_append, hα's]
            have h2 : (C87.partialTangential i)^[m + 1] (fun z => b z * ψ z) =
                fun z => (C87.partialTangential i)^[m]
                    (fun w => C87.partialTangential i b w * ψ w) z +
                  (C87.partialTangential i)^[m]
                    (fun w => b w * C87.partialTangential i ψ w) z := by
              rw [Function.iterate_succ_apply, partialTangential_mul i hb hψ,
                iterate_partialTangential_add i m
                  ((contDiff_partialTangential i hb).mul hψ)
                  (hb.mul (contDiff_partialTangential i hψ))]
            rw [h1, h2, ← foldMidxAux_congr_of_mem hα₀_init,
              foldMidxAux_add init α₀
                (contDiff_iterate_partialTangential i m ((contDiff_partialTangential i hb).mul hψ))
                (contDiff_iterate_partialTangential i m (hb.mul (contDiff_partialTangential i hψ)))]
            simp [foldMidxAux, List.foldr_append, hα₀_i]
          have ht1 : ‖foldMidxAux (init ++ [i]) α₀
              (fun z => C87.partialTangential i b z * ψ z) y‖ ≤
              (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
            have hb1 := ihm α₀ hα₀_i (fun j hj => (hα₀_init j hj).trans (hα'_init j hj))
              (contDiff_partialTangential i hb) hψ hσ hB hM
              (fun w hw z => by
                have hpl : partialTangentialList w (C87.partialTangential i b) =
                    partialTangentialList (w ++ [i]) b := by
                  simp [partialTangentialList, List.foldr_append]
                rw [hpl]
                exact hbd_b (w ++ [i]) (by rw [List.length_append, List.length_singleton, hsum_succ]; omega) z)
              (fun γ hγ z => hbd_ψ γ (fun j hj => by
                rcases List.mem_append.mp hj with hj_in | hj_i
                · exact (hγ j hj).trans (by rw [hα₀_init j hj_in])
                · rcases List.mem_singleton.mp hj_i with rfl
                  have := hγ j hj
                  omega) z) y
            have hσ_pos : 0 < σ := hσ.1
            have hσ_inv_le : (σ ^ ((init ++ [i]).map α₀).sum)⁻¹ ≤
                (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
              rw [inv_le_inv₀ (pow_pos hσ_pos _) (pow_pos hσ_pos _), pow_succ]
              exact mul_le_of_le_one_right (pow_nonneg hσ_pos.le _) hσ.2
            exact hb1.trans (mul_le_mul_of_nonneg_left hσ_inv_le (by positivity))
          have ht2 : ‖foldMidxAux (init ++ [i]) α₀
              (fun z => b z * C87.partialTangential i ψ z) y‖ ≤
              (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
            have hσ_pos : 0 < σ := hσ.1
            have hb2 := ihm α₀ hα₀_i (fun j hj => (hα₀_init j hj).trans (hα'_init j hj))
              hb (contDiff_partialTangential i hψ) hσ hB
              (mul_nonneg hM (inv_nonneg.mpr hσ_pos.le))
              (fun w hw z => hbd_b w (by rw [hsum_succ]; omega) z)
              (fun γ hγ z => by
                let γ₁ : Fin d → ℕ := Function.update γ i (γ i + 1)
                have hγ₁_init : ∀ j ∈ init, γ₁ j = γ j := fun j hj =>
                  Function.update_of_ne (fun heq : j = i => hnot_mem (heq ▸ hj)) _ γ
                have hγ₁_le : ∀ j ∈ init ++ [i], γ₁ j ≤ α' j := by
                  intro j hj
                  rcases List.mem_append.mp hj with hj_in | hj_i
                  · rw [hγ₁_init j hj_in, ← hα₀_init j hj_in]
                    exact hγ j hj
                  · rcases List.mem_singleton.mp hj_i with rfl
                    have := hγ j hj
                    simp only [γ₁, Function.update_self, hα's]
                    rw [hα₀_i] at this
                    omega
                have hf_eq : foldMidxAux (init ++ [i]) γ (C87.partialTangential i ψ) =
                    foldMidxAux (init ++ [i]) γ₁ ψ := by
                  have h1 : foldMidxAux (init ++ [i]) γ (C87.partialTangential i ψ) =
                      foldMidxAux init γ ((C87.partialTangential i)^[γ i] (C87.partialTangential i ψ)) := by
                    simp [foldMidxAux, List.foldr_append]
                  have h2 : foldMidxAux (init ++ [i]) γ₁ ψ =
                      foldMidxAux init γ₁ ((C87.partialTangential i)^[γ i + 1] ψ) := by
                    simp [foldMidxAux, List.foldr_append, γ₁]
                  rw [h1, h2, ← Function.iterate_succ_apply]
                  exact foldMidxAux_congr_of_mem (fun j hj => (hγ₁_init j hj).symm) _
                have hs_eq : ((init ++ [i]).map γ₁).sum = ((init ++ [i]).map γ).sum + 1 := by
                  simp only [List.map_append, List.sum_append, List.map_singleton,
                    List.sum_singleton, γ₁, Function.update_self]
                  rw [map_sum_congr_of_mem hγ₁_init]
                  omega
                rw [hf_eq]
                calc ‖foldMidxAux (init ++ [i]) γ₁ ψ z‖
                    ≤ M * (σ ^ ((init ++ [i]).map γ₁).sum)⁻¹ := hbd_ψ γ₁ hγ₁_le z
                  _ = M * σ⁻¹ * (σ ^ ((init ++ [i]).map γ).sum)⁻¹ := by
                      rw [hs_eq, pow_succ, mul_inv]
                      ring) y
            calc ‖foldMidxAux (init ++ [i]) α₀ (fun z => b z * C87.partialTangential i ψ z) y‖
                ≤ (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * (M * σ⁻¹) *
                    (σ ^ ((init ++ [i]).map α₀).sum)⁻¹ := hb2
              _ = (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                    (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
                  rw [pow_succ, mul_inv]
                  ring
          rw [hsplit, hsum_succ]
          calc ‖foldMidxAux (init ++ [i]) α₀ (fun z => C87.partialTangential i b z * ψ z) y +
                foldMidxAux (init ++ [i]) α₀ (fun z => b z * C87.partialTangential i ψ z) y‖
              ≤ ‖foldMidxAux (init ++ [i]) α₀ (fun z => C87.partialTangential i b z * ψ z) y‖ +
                  ‖foldMidxAux (init ++ [i]) α₀ (fun z => b z * C87.partialTangential i ψ z) y‖ :=
                norm_add_le _ _
            _ ≤ (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                    (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ +
                  (2 : ℝ) ^ ((init ++ [i]).map α₀).sum * B * M *
                    (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := add_le_add ht1 ht2
            _ = (2 : ℝ) ^ (((init ++ [i]).map α₀).sum + 1) * B * M *
                    (σ ^ (((init ++ [i]).map α₀).sum + 1))⁻¹ := by
                rw [pow_succ]
                ring

private theorem finRange_map_sum_eq_tanMultiOrder (β : Fin d → ℕ) :
    ((List.finRange d).map β).sum = tanMultiOrder β := by
  simp [tanMultiOrder, Fin.univ_def, Finset.sum]

/-- All-order tangential Leibniz estimate (`c83:aux:W9-cutoff-chain` Step 7): if `b, ψ` are smooth,
`σ ∈ (0, 1]`, all iterated tangential partials of `b` up to order `|β|` have norm `≤ B`, and
`‖∂_{x'}^γ ψ(y)‖ ≤ M σ^{-|γ|}` for `|γ| ≤ |β|`, then
`‖∂_{x'}^β (b · ψ)(y)‖ ≤ 2^{|β|} B M σ^{-|β|}`. -/
theorem norm_partialTangentialMidx_mul_le (β : Fin d → ℕ)
    {b ψ : C87.TangentialSpace d × ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (hψ : ContDiff ℝ ∞ ψ)
    {σ B M : ℝ} (hσ : σ ∈ Set.Ioc 0 1) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hbd_b : ∀ w : List (Fin d), w.length ≤ tanMultiOrder β →
      ∀ y, ‖partialTangentialList w b y‖ ≤ B)
    (hbd_ψ : ∀ γ : Fin d → ℕ, tanMultiOrder γ ≤ tanMultiOrder β →
      ∀ y, ‖partialTangentialMidx γ ψ y‖ ≤ M * (σ ^ tanMultiOrder γ)⁻¹)
    (y : C87.TangentialSpace d × ℝ) :
    ‖partialTangentialMidx β (fun z => b z * ψ z) y‖ ≤
      (2 : ℝ) ^ tanMultiOrder β * B * M * (σ ^ tanMultiOrder β)⁻¹ := by
  have hsum : ((List.finRange d).map β).sum = tanMultiOrder β :=
    finRange_map_sum_eq_tanMultiOrder β
  rw [← hsum]
  exact norm_foldMidxAux_mul_le (List.finRange d) (List.nodup_finRange d) β hb hψ hσ hB hM
    (fun w hw => hbd_b w (hsum ▸ hw))
    (fun γ hγ z => by
      have hγ_sum : ((List.finRange d).map γ).sum = tanMultiOrder γ :=
        finRange_map_sum_eq_tanMultiOrder γ
      have hle : tanMultiOrder γ ≤ tanMultiOrder β :=
        Finset.sum_le_sum fun j _ => hγ j (List.mem_finRange j)
      rw [hγ_sum]
      exact hbd_ψ γ hle z) y

end MultiIndexDerivatives

/-! ## 2. Primary node `sigmaClass` (`c83:aux:W9-sigma-class`) and companions -/

/-- [c83:aux:W9-sigma-class] Set `𝒞(σ, Λ₀, M, N)` of `σ`-scaled functions `ψ ∈ C_c^∞(ℝ^{2n})`
for `σ ∈ (0, 1]`, `Λ₀ ≥ 1`, `M > 0`, `N ∈ ℕ` (`n ≥ 1`): `ψ` is smooth and compactly supported,
there exists `x₀' ∈ ℝ^{2n-1}` with `supp ψ ⊆ B_{Λ₀ σ}(x₀') × ℝ`, and
`‖∂_{x'}^β ψ(y)‖ ≤ M σ^{-|β|}` for all `|β| ≤ N` (Definition 21.5). -/
def sigmaClass {n : ℕ} (σ Λ₀ M : ℝ) (N : ℕ) : Set (C87.ChartSpace n → ℂ) :=
  {ψ | 1 ≤ n ∧ σ ∈ Set.Ioc 0 1 ∧ 1 ≤ Λ₀ ∧ 0 < M ∧
    ContDiff ℝ ∞ ψ ∧
    HasCompactSupport ψ ∧
    (∃ x₀' : C87.TangentialSpace (2 * n - 1),
      tsupport ψ ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ) ∧
    ∀ β : Fin (2 * n - 1) → ℕ, tanMultiOrder β ≤ N →
      ∀ y : C87.ChartSpace n,
        ‖partialTangentialMidx β ψ y‖ ≤ M * (σ ^ tanMultiOrder β)⁻¹}

/-- Real-valued companion of `Catlin.C83.W9.sigmaClass` (`c83:aux:W9-cutoff-chain`). -/
def sigmaClassReal {n : ℕ} (σ Λ₀ M : ℝ) (N : ℕ) : Set (C87.ChartSpace n → ℝ) :=
  {ψ | 1 ≤ n ∧ σ ∈ Set.Ioc 0 1 ∧ 1 ≤ Λ₀ ∧ 0 < M ∧
    ContDiff ℝ ∞ ψ ∧
    HasCompactSupport ψ ∧
    (∃ x₀' : C87.TangentialSpace (2 * n - 1),
      tsupport ψ ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ) ∧
    ∀ β : Fin (2 * n - 1) → ℕ, tanMultiOrder β ≤ N →
      ∀ y : C87.ChartSpace n,
        ‖partialTangentialMidx β ψ y‖ ≤ M * (σ ^ tanMultiOrder β)⁻¹}

/-- Entrywise matrix-valued companion of `Catlin.C83.W9.sigmaClass` (`c83:aux:W9-sigma-class`,
`c83:aux:W9-mult-rho-uniform`). -/
def sigmaClassMatrix {n : ℕ} {I₁ I₂ : Type*} (σ Λ₀ M : ℝ) (N : ℕ) :
    Set (C87.ChartSpace n → Matrix I₁ I₂ ℂ) :=
  {Ψ | 1 ≤ n ∧ σ ∈ Set.Ioc 0 1 ∧ 1 ≤ Λ₀ ∧ 0 < M ∧
    ∀ a : I₁, ∀ b : I₂, (fun y => Ψ y a b) ∈ sigmaClass σ Λ₀ M N}

/-! ## 3. Basic API, `rpow` bridge, monotonicity, and degenerate cases -/

section SigmaClassAPI

variable {n : ℕ} {σ Λ₀ M : ℝ} {N : ℕ}

theorem mem_sigmaClass_iff {ψ : C87.ChartSpace n → ℂ} :
    ψ ∈ sigmaClass σ Λ₀ M N ↔
      1 ≤ n ∧ σ ∈ Set.Ioc 0 1 ∧ 1 ≤ Λ₀ ∧ 0 < M ∧
        ContDiff ℝ ∞ ψ ∧
        HasCompactSupport ψ ∧
        (∃ x₀' : C87.TangentialSpace (2 * n - 1),
          tsupport ψ ⊆ Metric.ball x₀' (Λ₀ * σ) ×ˢ Set.univ) ∧
        ∀ β : Fin (2 * n - 1) → ℕ, tanMultiOrder β ≤ N →
          ∀ y : C87.ChartSpace n,
            ‖partialTangentialMidx β ψ y‖ ≤ M * (σ ^ tanMultiOrder β)⁻¹ :=
  Iff.rfl

theorem mem_sigmaClassMatrix_iff {I₁ I₂ : Type*}
    (hn : 1 ≤ n) (hσ : σ ∈ Set.Ioc 0 1) (hΛ₀ : 1 ≤ Λ₀) (hM : 0 < M)
    {Ψ : C87.ChartSpace n → Matrix I₁ I₂ ℂ} :
    Ψ ∈ sigmaClassMatrix σ Λ₀ M N ↔
      ∀ a : I₁, ∀ b : I₂, (fun y => Ψ y a b) ∈ sigmaClass σ Λ₀ M N :=
  ⟨fun h => h.2.2.2.2, fun h => ⟨hn, hσ, hΛ₀, hM, h⟩⟩

/-- Real `rpow` reformulation `M * (σ ^ |β|)⁻¹ = M * σ ^ (-(|β| : ℝ))` for `ψ ∈ sigmaClass`. -/
theorem norm_partialTangentialMidx_le_rpow {ψ : C87.ChartSpace n → ℂ}
    (hψ : ψ ∈ sigmaClass σ Λ₀ M N) {β : Fin (2 * n - 1) → ℕ}
    (hβ : tanMultiOrder β ≤ N) (y : C87.ChartSpace n) :
    ‖partialTangentialMidx β ψ y‖ ≤ M * σ ^ (-(tanMultiOrder β : ℝ)) := by
  have hσ0 : 0 ≤ σ := hψ.2.1.1.le
  rw [Real.rpow_neg hσ0, Real.rpow_natCast]
  exact hψ.2.2.2.2.2.2.2 β hβ y

/-- Pointwise `L^∞` bound `‖ψ y‖ ≤ M` (`|β| = 0` specialization, `c83:aux:W9-mult-rho-uniform`
Step 4). -/
theorem norm_le_of_mem_sigmaClass {ψ : C87.ChartSpace n → ℂ}
    (hψ : ψ ∈ sigmaClass σ Λ₀ M N) (y : C87.ChartSpace n) :
    ‖ψ y‖ ≤ M := by
  have hb := hψ.2.2.2.2.2.2.2 0 (by simp) y
  simpa using hb

/-- Slice topological support `supp(ψ(·, t)) ⊆ B_{Λ₀ σ}(x₀')` (`c83:aux:W9-mult-rho` Step 1). -/
theorem tsupport_slice_subset_ball {F : Type*} [Zero F] {ψ : C87.ChartSpace n → F}
    {x₀' : C87.TangentialSpace (2 * n - 1)} {R : ℝ}
    (hsupp : tsupport ψ ⊆ Metric.ball x₀' R ×ˢ Set.univ) (t : ℝ) :
    tsupport (fun x' : C87.TangentialSpace (2 * n - 1) => ψ (x', t)) ⊆ Metric.ball x₀' R := by
  have hcont : Continuous (fun x' : C87.TangentialSpace (2 * n - 1) => (x', t)) :=
    continuous_id.prodMk continuous_const
  intro x' hx'
  have hmem : (x', t) ∈ tsupport ψ :=
    (tsupport_comp_subset_preimage ψ hcont) hx'
  exact (hsupp hmem).1

/-- Coercion from `ℝ` to `ℂ` sends `sigmaClassReal` into `sigmaClass`. -/
theorem ofReal_mem_sigmaClass {ψ : C87.ChartSpace n → ℝ}
    (hψ : ψ ∈ sigmaClassReal σ Λ₀ M N) :
    (fun y => (ψ y : ℂ)) ∈ sigmaClass σ Λ₀ M N := by
  rcases hψ with ⟨hn, hσ, hΛ₀, hM, hsm, hcs, ⟨x₀', hsupp⟩, hbd⟩
  have hcomp_sm : ContDiff ℝ ∞ (fun y => (ψ y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hsm
  have hsupp_eq : Function.support (fun y => (ψ y : ℂ)) = Function.support ψ := by
    ext y
    simp
  have htsupp_eq : tsupport (fun y => (ψ y : ℂ)) = tsupport ψ := by
    simp [tsupport, hsupp_eq]
  have hcs' : HasCompactSupport (fun y => (ψ y : ℂ)) := by
    rwa [HasCompactSupport, htsupp_eq]
  refine ⟨hn, hσ, hΛ₀, hM, hcomp_sm, hcs', ⟨x₀', htsupp_eq.symm ▸ hsupp⟩, ?_⟩
  intro β hβ y
  have hcomm :=
    clm_comp_partialTangentialMidx Complex.ofRealCLM β hsm
  have happ : partialTangentialMidx β (fun w => (ψ w : ℂ)) y =
      Complex.ofRealCLM (partialTangentialMidx β ψ y) := congrFun hcomm y
  rw [happ]
  simpa using hbd β hβ y

/-- `0 ∈ sigmaClass σ Λ₀ M N` whenever the parameter ranges hold. -/
theorem zero_mem_sigmaClass (hn : 1 ≤ n) (hσ : σ ∈ Set.Ioc 0 1) (hΛ₀ : 1 ≤ Λ₀) (hM : 0 < M) :
    (0 : C87.ChartSpace n → ℂ) ∈ sigmaClass σ Λ₀ M N := by
  refine ⟨hn, hσ, hΛ₀, hM, contDiff_const, HasCompactSupport.zero, ⟨0, by simp⟩, ?_⟩
  intro β _ y
  rw [partialTangentialMidx_zero_fn, Pi.zero_apply, norm_zero]
  have hσ_pos : 0 < σ := hσ.1
  positivity

/-- `0 ∈ sigmaClassReal σ Λ₀ M N` whenever the parameter ranges hold. -/
theorem zero_mem_sigmaClassReal (hn : 1 ≤ n) (hσ : σ ∈ Set.Ioc 0 1) (hΛ₀ : 1 ≤ Λ₀) (hM : 0 < M) :
    (0 : C87.ChartSpace n → ℝ) ∈ sigmaClassReal σ Λ₀ M N := by
  refine ⟨hn, hσ, hΛ₀, hM, contDiff_const, HasCompactSupport.zero, ⟨0, by simp⟩, ?_⟩
  intro β _ y
  rw [partialTangentialMidx_zero_fn, Pi.zero_apply, norm_zero]
  have hσ_pos : 0 < σ := hσ.1
  positivity

/-- `0 ∈ sigmaClassMatrix σ Λ₀ M N` whenever the parameter ranges hold. -/
theorem zero_mem_sigmaClassMatrix {I₁ I₂ : Type*}
    (hn : 1 ≤ n) (hσ : σ ∈ Set.Ioc 0 1) (hΛ₀ : 1 ≤ Λ₀) (hM : 0 < M) :
    (0 : C87.ChartSpace n → Matrix I₁ I₂ ℂ) ∈ sigmaClassMatrix σ Λ₀ M N :=
  ⟨hn, hσ, hΛ₀, hM, fun _ _ => zero_mem_sigmaClass hn hσ hΛ₀ hM⟩

/-- Monotonicity in `M`: `M₁ ≤ M₂ ⟹ 𝒞(σ, Λ₀, M₁, N) ⊆ 𝒞(σ, Λ₀, M₂, N)`
(`c83:aux:W9-mult-rho-uniform` Step 1). -/
theorem sigmaClass_mono_M {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    sigmaClass (n := n) σ Λ₀ M₁ N ⊆ sigmaClass (n := n) σ Λ₀ M₂ N := by
  rintro ψ ⟨hn, hσ, hΛ₀, hM₁, hsm, hcs, hsupp, hbd⟩
  refine ⟨hn, hσ, hΛ₀, hM₁.trans_le hM, hsm, hcs, hsupp, fun β hβ y => ?_⟩
  have hσ_pos : 0 < σ := hσ.1
  exact (hbd β hβ y).trans (mul_le_mul_of_nonneg_right hM (by positivity))

/-- Monotonicity in `Λ₀`: `Λ₁ ≤ Λ₂ ⟹ 𝒞(σ, Λ₁, M, N) ⊆ 𝒞(σ, Λ₂, M, N)`. -/
theorem sigmaClass_mono_Λ₀ {Λ₁ Λ₂ : ℝ} (hΛ : Λ₁ ≤ Λ₂) :
    sigmaClass (n := n) σ Λ₁ M N ⊆ sigmaClass (n := n) σ Λ₂ M N := by
  rintro ψ ⟨hn, hσ, hΛ₁, hM, hsm, hcs, ⟨x₀', hsupp⟩, hbd⟩
  refine ⟨hn, hσ, hΛ₁.trans hΛ, hM, hsm, hcs, ⟨x₀', ?_⟩, hbd⟩
  exact hsupp.trans (Set.prod_mono_left
    (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hΛ hσ.1.le)))

/-- Antitonicity in `N`: `N₂ ≤ N₁ ⟹ 𝒞(σ, Λ₀, M, N₁) ⊆ 𝒞(σ, Λ₀, M, N₂)`. -/
theorem sigmaClass_anti_N {N₁ N₂ : ℕ} (hN : N₂ ≤ N₁) :
    sigmaClass (n := n) σ Λ₀ M N₁ ⊆ sigmaClass (n := n) σ Λ₀ M N₂ := by
  rintro ψ ⟨hn, hσ, hΛ₀, hM, hsm, hcs, hsupp, hbd⟩
  exact ⟨hn, hσ, hΛ₀, hM, hsm, hcs, hsupp, fun β hβ => hbd β (hβ.trans hN)⟩

theorem sigmaClassMatrix_mono_M {I₁ I₂ : Type*} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    sigmaClassMatrix (n := n) (I₁ := I₁) (I₂ := I₂) σ Λ₀ M₁ N ⊆
      sigmaClassMatrix (n := n) (I₁ := I₁) (I₂ := I₂) σ Λ₀ M₂ N := by
  rintro Ψ ⟨hn, hσ, hΛ₀, hM₁, hbd⟩
  exact ⟨hn, hσ, hΛ₀, hM₁.trans_le hM, fun a b => sigmaClass_mono_M hM (hbd a b)⟩

theorem sigmaClassMatrix_anti_N {I₁ I₂ : Type*} {N₁ N₂ : ℕ} (hN : N₂ ≤ N₁) :
    sigmaClassMatrix (n := n) (I₁ := I₁) (I₂ := I₂) σ Λ₀ M N₁ ⊆
      sigmaClassMatrix (n := n) (I₁ := I₁) (I₂ := I₂) σ Λ₀ M N₂ := by
  rintro Ψ ⟨hn, hσ, hΛ₀, hM, hbd⟩
  exact ⟨hn, hσ, hΛ₀, hM, fun a b => sigmaClass_anti_N hN (hbd a b)⟩

/-! ### Degenerate / out-of-range emptiness lemmas -/

theorem sigmaClass_eq_empty_of_dim_zero (σ Λ₀ M : ℝ) (N : ℕ) :
    sigmaClass (n := 0) σ Λ₀ M N = ∅ := by
  ext ψ
  simp [sigmaClass]

theorem sigmaClass_eq_empty_of_σ_nonpos (hσ : σ ≤ 0) :
    sigmaClass (n := n) σ Λ₀ M N = ∅ := by
  ext ψ
  simp only [sigmaClass, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, ⟨hpos, _⟩, _⟩
  exact not_lt_of_ge hσ hpos

theorem sigmaClass_eq_empty_of_one_lt_σ (hσ : 1 < σ) :
    sigmaClass (n := n) σ Λ₀ M N = ∅ := by
  ext ψ
  simp only [sigmaClass, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, ⟨_, hle⟩, _⟩
  exact not_lt_of_ge hle hσ

theorem sigmaClass_eq_empty_of_Λ₀_lt_one (hΛ : Λ₀ < 1) :
    sigmaClass (n := n) σ Λ₀ M N = ∅ := by
  ext ψ
  simp only [sigmaClass, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, hge, _⟩
  exact not_lt_of_ge hge hΛ

theorem sigmaClass_eq_empty_of_M_nonpos (hM : M ≤ 0) :
    sigmaClass (n := n) σ Λ₀ M N = ∅ := by
  ext ψ
  simp only [sigmaClass, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, hpos, _⟩
  exact not_lt_of_ge hM hpos

/-- Complex conjugation preserves `sigmaClass σ Λ₀ M N`. -/
theorem conj_mem_sigmaClass {ψ : C87.ChartSpace n → ℂ}
    (hψ : ψ ∈ sigmaClass σ Λ₀ M N) :
    (fun y => starRingEnd ℂ (ψ y)) ∈ sigmaClass σ Λ₀ M N := by
  rcases hψ with ⟨hn, hσ, hΛ₀, hM, hsm, hcs, ⟨x₀', hsupp⟩, hbd⟩
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hcomp_sm : ContDiff ℝ ∞ (fun y => starRingEnd ℂ (ψ y)) :=
    L.contDiff.comp hsm
  have hsupp_eq : Function.support (fun y => starRingEnd ℂ (ψ y)) = Function.support ψ := by
    ext y
    simp
  have htsupp_eq : tsupport (fun y => starRingEnd ℂ (ψ y)) = tsupport ψ := by
    simp [tsupport, hsupp_eq]
  have hcs' : HasCompactSupport (fun y => starRingEnd ℂ (ψ y)) := by
    rwa [HasCompactSupport, htsupp_eq]
  refine ⟨hn, hσ, hΛ₀, hM, hcomp_sm, hcs', ⟨x₀', htsupp_eq.symm ▸ hsupp⟩, fun β hβ y => ?_⟩
  have hcomm := clm_comp_partialTangentialMidx L β hsm
  have happ : partialTangentialMidx β (fun w => starRingEnd ℂ (ψ w)) y =
      starRingEnd ℂ (partialTangentialMidx β ψ y) := congrFun hcomm y
  rw [happ, RingHomIsometric.norm_map]
  exact hbd β hβ y

/-- Conjugate transposition preserves `sigmaClassMatrix σ Λ₀ M N` (`c83:aux:W9-cutoff-chain`,
`c83:aux:W9-amp-pairing` Step 4). -/
theorem conjTranspose_mem_sigmaClassMatrix {I₁ I₂ : Type*}
    {Ψ : C87.ChartSpace n → Matrix I₁ I₂ ℂ}
    (hΨ : Ψ ∈ sigmaClassMatrix (n := n) σ Λ₀ M N) :
    (fun y => (Ψ y).conjTranspose) ∈ sigmaClassMatrix (n := n) σ Λ₀ M N :=
  ⟨hΨ.1, hΨ.2.1, hΨ.2.2.1, hΨ.2.2.2.1, fun a b => conj_mem_sigmaClass (hΨ.2.2.2.2 b a)⟩

/-- Multiplication of `ψ ∈ sigmaClass σ Λ₀ M N` by a smooth function `b` with iterated tangential
partials up to order `N` bounded by `B > 0` lands in `sigmaClass σ Λ₀ (2^N * B * M) N`
(`c83:aux:W9-cutoff-chain` Step 7). -/
theorem mul_mem_sigmaClass {b ψ : C87.ChartSpace n → ℂ} {B : ℝ}
    (hb : ContDiff ℝ ∞ b) (hB : 0 < B)
    (hbd_b : ∀ w : List (Fin (2 * n - 1)), w.length ≤ N →
      ∀ y : C87.ChartSpace n, ‖partialTangentialList w b y‖ ≤ B)
    (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M N) :
    (fun y => b y * ψ y) ∈ sigmaClass (n := n) σ Λ₀ ((2 : ℝ) ^ N * B * M) N := by
  rcases hψ with ⟨hn, hσ, hΛ₀, hM, hsm, hcs, ⟨x₀', hsupp⟩, hbd⟩
  have htsupp_sub : tsupport (fun y => b y * ψ y) ⊆ tsupport ψ := by
    refine closure_mono fun y hy => ?_
    rw [Function.mem_support] at hy ⊢
    intro h0
    exact hy (by simp [h0])
  have hcs' : HasCompactSupport (fun y => b y * ψ y) :=
    HasCompactSupport.of_support_subset_isCompact hcs
      ((subset_tsupport _).trans htsupp_sub)
  refine ⟨hn, hσ, hΛ₀, by positivity, hb.mul hsm, hcs', ⟨x₀', htsupp_sub.trans hsupp⟩,
    fun β hβ y => ?_⟩
  have h1 := norm_partialTangentialMidx_mul_le β hb hsm hσ hB.le hM.le
    (fun w hw => hbd_b w (hw.trans hβ)) (fun γ hγ => hbd γ (hγ.trans hβ)) y
  have hpow : (2 : ℝ) ^ tanMultiOrder β ≤ (2 : ℝ) ^ N :=
    pow_le_pow_right₀ (by norm_num) hβ
  have hσ_pos : 0 < σ := hσ.1
  calc ‖partialTangentialMidx β (fun z => b z * ψ z) y‖
      ≤ (2 : ℝ) ^ tanMultiOrder β * B * M * (σ ^ tanMultiOrder β)⁻¹ := h1
    _ ≤ (2 : ℝ) ^ N * B * M * (σ ^ tanMultiOrder β)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow hB.le) hM.le)
          (by positivity)

/-- Scalar multiplication of a constant `c : ℂ` (`‖c‖ ≤ B`, `B > 0`) by `ψ ∈ sigmaClass`
lands in `sigmaClass σ Λ₀ (B * M) N`. -/
theorem const_mul_mem_sigmaClass {ψ : C87.ChartSpace n → ℂ}
    (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M N) (c : ℂ) {B : ℝ} (hB : 0 < B) (hc : ‖c‖ ≤ B) :
    (fun y => c * ψ y) ∈ sigmaClass (n := n) σ Λ₀ (B * M) N := by
  rcases hψ with ⟨hn, hσ, hΛ₀, hM, hsm, hcs, ⟨x₀', hsupp⟩, hbd⟩
  let L : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have htsupp_sub : tsupport (fun y => c * ψ y) ⊆ tsupport ψ := by
    refine closure_mono fun y hy => ?_
    rw [Function.mem_support] at hy ⊢
    intro h0
    exact hy (by simp [h0])
  have hcs' : HasCompactSupport (fun y => c * ψ y) :=
    HasCompactSupport.of_support_subset_isCompact hcs
      ((subset_tsupport _).trans htsupp_sub)
  refine ⟨hn, hσ, hΛ₀, mul_pos hB hM, L.contDiff.comp hsm, hcs',
    ⟨x₀', htsupp_sub.trans hsupp⟩, fun β hβ y => ?_⟩
  have hcomm := clm_comp_partialTangentialMidx L β hsm
  have happ : partialTangentialMidx β (fun w => c * ψ w) y =
      c * partialTangentialMidx β ψ y := congrFun hcomm y
  rw [happ, norm_mul]
  have hσ_pos : 0 < σ := hσ.1
  calc ‖c‖ * ‖partialTangentialMidx β ψ y‖
      ≤ B * (M * (σ ^ tanMultiOrder β)⁻¹) :=
        mul_le_mul hc (hbd β hβ y) (norm_nonneg _) hB.le
    _ = B * M * (σ ^ tanMultiOrder β)⁻¹ := by ring

/-- Scalar multiplication of a constant matrix `C` (`‖C a b‖ ≤ B`, `B > 0`) by `ψ ∈ sigmaClassReal`
lands in `sigmaClassMatrix σ Λ₀ (B * M) N`. -/
theorem const_smul_mem_sigmaClassMatrix {I₁ I₂ : Type*}
    {ψ : C87.ChartSpace n → ℝ} (hψ : ψ ∈ sigmaClassReal (n := n) σ Λ₀ M N)
    (C : Matrix I₁ I₂ ℂ) {B : ℝ} (hB : 0 < B) (hC : ∀ a b, ‖C a b‖ ≤ B) :
    (fun y => (ψ y : ℂ) • C) ∈ sigmaClassMatrix (n := n) σ Λ₀ (B * M) N := by
  have hψc : (fun y => (ψ y : ℂ)) ∈ sigmaClass (n := n) σ Λ₀ M N := ofReal_mem_sigmaClass hψ
  refine ⟨hψ.1, hψ.2.1, hψ.2.2.1, mul_pos hB hψ.2.2.2.1, fun a b => ?_⟩
  have hmul : (fun y => ((ψ y : ℂ) • C) a b) = fun y => C a b * (ψ y : ℂ) := by
    funext y
    simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [hmul]
  exact const_mul_mem_sigmaClass hψc (C a b) hB (hC a b)

theorem sigmaClassMatrix_eq_empty_of_dim_zero {I₁ I₂ : Type*} (σ Λ₀ M : ℝ) (N : ℕ) :
    sigmaClassMatrix (n := 0) (I₁ := I₁) (I₂ := I₂) σ Λ₀ M N = ∅ := by
  ext Ψ
  simp [sigmaClassMatrix]

end SigmaClassAPI

end Catlin.C83.W9
