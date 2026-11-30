import Catlin.C87.W6c.Thm34Setting
import Catlin.C87.W6c.JetVanish
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Algebra.CompactnessNorms
import Catlin.Cited.CompactnessNorms

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.Standard.Calculus Catlin.Standard.Algebra

namespace Catlin.C87.W6

/-! ### Private helpers for Step 2 (`jetVanish` → Wirtinger vanishing on `Cn q`) -/

private noncomputable def realToCn (q : ℕ) : EuclideanSpace ℝ (Fin (q + q)) ≃ₗᵢ[ℝ] Cn q where
  toFun y := Cn.mk fun j =>
    (y (finSumFinEquiv (Sum.inl j)) : ℂ) + Complex.I * (y (finSumFinEquiv (Sum.inr j)) : ℂ)
  invFun z := WithLp.toLp 2 fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl j => (z j).re
    | Sum.inr j => (z j).im
  map_add' y₁ y₂ := by
    apply Cn.ext
    intro j
    simp [PiLp.add_apply]
    ring
  map_smul' r y := by
    apply Cn.ext
    intro j
    simp [PiLp.smul_apply, Complex.real_smul]
    ring
  left_inv y := by
    apply (WithLp.equiv 2 (Fin (q + q) → ℝ)).injective
    ext i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    change (match finSumFinEquiv.symm (finSumFinEquiv s) with
      | Sum.inl j => ((y (finSumFinEquiv (Sum.inl j)) : ℂ) +
          Complex.I * (y (finSumFinEquiv (Sum.inr j)) : ℂ)).re
      | Sum.inr j => ((y (finSumFinEquiv (Sum.inl j)) : ℂ) +
          Complex.I * (y (finSumFinEquiv (Sum.inr j)) : ℂ)).im) = y (finSumFinEquiv s)
    rw [Equiv.symm_apply_apply]
    cases s <;> simp
  right_inv z := by
    apply Cn.ext
    intro j
    let s₁ : Fin q ⊕ Fin q := Sum.inl j
    let s₂ : Fin q ⊕ Fin q := Sum.inr j
    change ((match finSumFinEquiv.symm (finSumFinEquiv s₁) with
        | Sum.inl k => (z k).re
        | Sum.inr k => (z k).im : ℝ) : ℂ) +
      Complex.I * ((match finSumFinEquiv.symm (finSumFinEquiv s₂) with
        | Sum.inl k => (z k).re
        | Sum.inr k => (z k).im : ℝ) : ℂ) = z j
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    dsimp [s₁, s₂]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (z j)
  norm_map' y := by
    change ‖Cn.mk fun j : Fin q =>
        (y (finSumFinEquiv (Sum.inl j)) : ℂ) +
          Complex.I * (y (finSumFinEquiv (Sum.inr j)) : ℂ)‖ = ‖y‖
    have hsq : ‖Cn.mk fun j : Fin q =>
        (y (finSumFinEquiv (Sum.inl j)) : ℂ) +
          Complex.I * (y (finSumFinEquiv (Sum.inr j)) : ℂ)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Equiv.sum_comp finSumFinEquiv (fun i => ‖y i‖ ^ 2),
        Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Cn.mk_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : ((y (finSumFinEquiv (Sum.inl j)) : ℂ) +
          Complex.I * (y (finSumFinEquiv (Sum.inr j)) : ℂ)).re =
          y (finSumFinEquiv (Sum.inl j)) := by simp
      have him : ((y (finSumFinEquiv (Sum.inl j)) : ℂ) +
          Complex.I * (y (finSumFinEquiv (Sum.inr j)) : ℂ)).im =
          y (finSumFinEquiv (Sum.inr j)) := by simp
      rw [hre, him, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem realToCn_single_inl {q : ℕ} (j : Fin q) :
    realToCn q (EuclideanSpace.single (finSumFinEquiv (Sum.inl j : Fin q ⊕ Fin q)) 1) =
      Cn.e j := by
  apply Cn.ext
  intro k
  let idx : Fin (q + q) := finSumFinEquiv (Sum.inl j : Fin q ⊕ Fin q)
  let l₁ : Fin (q + q) := finSumFinEquiv (Sum.inl k : Fin q ⊕ Fin q)
  let l₂ : Fin (q + q) := finSumFinEquiv (Sum.inr k : Fin q ⊕ Fin q)
  have hl₁ : l₁ = idx ↔ k = j := (finSumFinEquiv.injective.comp Sum.inl_injective).eq_iff
  have hl₂ : l₂ ≠ idx := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
  change (((Pi.single idx (1 : ℝ) : Fin (q + q) → ℝ) l₁ : ℝ) : ℂ) +
    Complex.I * (((Pi.single idx (1 : ℝ) : Fin (q + q) → ℝ) l₂ : ℝ) : ℂ) = (Cn.e j : Cn q) k
  rw [Pi.single_apply, Pi.single_apply, Cn.e_apply]
  by_cases hkj : k = j <;> simp [hl₁, hl₂, hkj]

private theorem realToCn_single_inr {q : ℕ} (j : Fin q) :
    realToCn q (EuclideanSpace.single (finSumFinEquiv (Sum.inr j : Fin q ⊕ Fin q)) 1) =
      Complex.I • Cn.e j := by
  apply Cn.ext
  intro k
  let idx : Fin (q + q) := finSumFinEquiv (Sum.inr j : Fin q ⊕ Fin q)
  let l₁ : Fin (q + q) := finSumFinEquiv (Sum.inl k : Fin q ⊕ Fin q)
  let l₂ : Fin (q + q) := finSumFinEquiv (Sum.inr k : Fin q ⊕ Fin q)
  have hl₁ : l₁ ≠ idx := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have hl₂ : l₂ = idx ↔ k = j := (finSumFinEquiv.injective.comp Sum.inr_injective).eq_iff
  change (((Pi.single idx (1 : ℝ) : Fin (q + q) → ℝ) l₁ : ℝ) : ℂ) +
    Complex.I * (((Pi.single idx (1 : ℝ) : Fin (q + q) → ℝ) l₂ : ℝ) : ℂ) =
      (Complex.I • (Cn.e j : Cn q)) k
  rw [Pi.single_apply, Pi.single_apply, PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
  by_cases hkj : k = j <;> simp [hl₁, hl₂, hkj]

private theorem realPartDeriv_rdir_comp {q : ℕ} {U : Set (Cn q)}
    (hU : IsOpen U) (h0U : (0 : Cn q) ∈ U)
    {f : Cn q → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (i : Fin (q + q)) (δ : Fin (q + q) → ℕ) :
    realPartDeriv δ ((rdir (realToCn q (EuclideanSpace.single i 1)) f) ∘ realToCn q) 0 =
      realPartDeriv (δ + Pi.single i 1) (f ∘ realToCn q) 0 := by
  let L : EuclideanSpace ℝ (Fin (q + q)) →L[ℝ] Cn q :=
    (realToCn q).toLinearIsometry.toContinuousLinearMap
  let U' : Set (EuclideanSpace ℝ (Fin (q + q))) := (realToCn q) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (realToCn q).continuous
  have h0U' : (0 : EuclideanSpace ℝ (Fin (q + q))) ∈ U' := by
    change realToCn q 0 ∈ U
    rw [map_zero]
    exact h0U
  have hfL : ContDiffOn ℝ ∞ (f ∘ realToCn q) U' :=
    hf.comp L.contDiff.contDiffOn (fun _ hy => hy)
  have hev : ((rdir (realToCn q (EuclideanSpace.single i 1)) f) ∘ realToCn q) =ᶠ[𝓝 0]
      realPartial i (f ∘ realToCn q) := by
    filter_upwards [hU'.mem_nhds h0U'] with y hy
    have hfy : DifferentiableAt ℝ f (L y) :=
      (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (f ∘ L) ((fderiv ℝ f (L y)).comp L) y :=
      hfy.hasFDerivAt.comp y L.hasFDerivAt
    change fderiv ℝ f (L y) (L (EuclideanSpace.single i 1)) =
      fderiv ℝ (f ∘ L) y (EuclideanSpace.single i 1)
    rw [hcomp.fderiv]
    rfl
  rw [realPartDeriv_eq_foldOp, realPartDeriv_eq_foldOp]
  rw [(foldOp_eventuallyEq_nhds (realFirstOrderOps (q + q)) δ
    (List.finRange (q + q)) hev).self_of_nhds]
  rw [realPartial_eq_op i (f ∘ realToCn q)]
  rw [← comm_foldOp (realFirstOrderOps (q + q) i) (realFirstOrderOps (q + q)) δ
    (List.finRange (q + q)) (hfL.of_le (WithTop.coe_le_coe.mpr le_top)) hU' 0 h0U']
  exact apply_foldOp (realFirstOrderOps (q + q)) δ (List.finRange (q + q))
    (List.nodup_finRange (q + q)) (List.mem_finRange i)
    (hfL.of_le (WithTop.coe_le_coe.mpr le_top)) hU' 0 h0U'

private theorem wirt_zero_of_realPartDeriv_zero {q : ℕ} {U : Set (Cn q)}
    (hU : IsOpen U) (h0U : (0 : Cn q) ∈ U) :
    ∀ (m : ℕ) {f : Cn q → ℂ},
      ContDiffOn ℝ ∞ f U →
      (∀ δ : Fin (q + q) → ℕ, midxAbs δ ≤ m → realPartDeriv δ (f ∘ realToCn q) 0 = 0) →
      ∀ α β : Fin q → ℕ, midxAbs α + midxAbs β ≤ m → wirt α β f 0 = 0
  | 0, f, _, hvan, α, β, hαβ => by
    have hα0 : α = 0 := by
      ext j
      rw [Pi.zero_apply]
      have := Finset.single_le_sum (fun k _ => Nat.zero_le (α k)) (Finset.mem_univ j)
      unfold midxAbs at hαβ
      omega
    have hβ0 : β = 0 := by
      ext j
      rw [Pi.zero_apply]
      have := Finset.single_le_sum (fun k _ => Nat.zero_le (β k)) (Finset.mem_univ j)
      unfold midxAbs at hαβ
      omega
    subst hα0 hβ0
    have h0 := hvan 0 (by simp [midxAbs])
    simpa [realPartDeriv_zero] using h0
  | m + 1, f, hf, hvan, α, β, hαβ => by
    rcases Nat.lt_or_eq_of_le hαβ with hlt | heq
    · exact wirt_zero_of_realPartDeriv_zero hU h0U m hf
        (fun δ hδ => hvan δ (by omega)) α β (by omega)
    · have hrdir_van : ∀ (i : Fin (q + q)) (μ ν : Fin q → ℕ),
          midxAbs μ + midxAbs ν ≤ m →
          wirt μ ν (rdir (realToCn q (EuclideanSpace.single i 1)) f) 0 = 0 := by
        intro i μ ν hμν
        refine wirt_zero_of_realPartDeriv_zero hU h0U m
          (rdir_contDiffOn_top hf hU _) (fun δ hδ => ?_) μ ν hμν
        rw [realPartDeriv_rdir_comp hU h0U hf i δ]
        exact hvan (δ + Pi.single i 1) (by rw [midxAbs_add_single]; omega)
      have hrdir_comm : ∀ (v : Cn q) (μ ν : Fin q → ℕ),
          rdir v (wirt μ ν f) 0 = wirt μ ν (rdir v f) 0 := by
        intro v μ ν
        let op_v : FirstOrderOp (Cn q) := ⟨1, v, 0, 0⟩
        have hop : ∀ g : Cn q → ℂ, op_v.apply g = rdir v g := by
          intro g
          funext x
          simp [op_v, FirstOrderOp.apply]
        rw [wirt_eq_foldOp, wirt_eq_foldOp, ← hop, ← hop]
        exact comm_foldOp op_v (wirtFirstOrderOps q) (Sum.elim μ ν) (enumSum q)
          (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hU 0 h0U
      by_cases hα_pos : ∃ j : Fin q, 1 ≤ α j
      · obtain ⟨j, hj⟩ := hα_pos
        let α' : Fin q → ℕ := α - Pi.single j 1
        have hα_eq : α = α' + Pi.single j 1 := by
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [α']; omega
          · simp [α', Pi.single_eq_of_ne hkj]
        have hdeg' : midxAbs α' + midxAbs β ≤ m := by
          have := midxAbs_add_single α' j
          rw [← hα_eq] at this
          omega
        rw [hα_eq, ← dz_wirt j (hf.of_le (by simp)) hU h0U]
        unfold dz dzDir
        change (1 / 2 : ℂ) * (rdir (Cn.e j) (wirt α' β f) 0 -
          Complex.I * rdir (Complex.I • Cn.e j) (wirt α' β f) 0) = 0
        rw [hrdir_comm (Cn.e j) α' β, hrdir_comm (Complex.I • Cn.e j) α' β,
          ← realToCn_single_inr j, ← realToCn_single_inl j,
          hrdir_van _ α' β hdeg', hrdir_van _ α' β hdeg']
        simp
      · push Not at hα_pos
        have hα0 : midxAbs α = 0 :=
          Finset.sum_eq_zero fun j _ => Nat.lt_one_iff.mp (hα_pos j)
        have hβ_pos : ∃ j : Fin q, 1 ≤ β j := by
          by_contra hβ_all
          push Not at hβ_all
          have hβ0 : midxAbs β = 0 :=
            Finset.sum_eq_zero fun j _ => Nat.lt_one_iff.mp (hβ_all j)
          omega
        obtain ⟨j, hj⟩ := hβ_pos
        let β' : Fin q → ℕ := β - Pi.single j 1
        have hβ_eq : β = β' + Pi.single j 1 := by
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [β']; omega
          · simp [β', Pi.single_eq_of_ne hkj]
        have hdeg' : midxAbs α + midxAbs β' ≤ m := by
          have := midxAbs_add_single β' j
          rw [← hβ_eq] at this
          omega
        rw [hβ_eq, ← dzbar_wirt j (hf.of_le (by simp)) hU h0U]
        unfold dzbar dzbarDir
        change (1 / 2 : ℂ) * (rdir (Cn.e j) (wirt α β' f) 0 +
          Complex.I * rdir (Complex.I • Cn.e j) (wirt α β' f) 0) = 0
        rw [hrdir_comm (Cn.e j) α β', hrdir_comm (Complex.I • Cn.e j) α β',
          ← realToCn_single_inr j, ← realToCn_single_inl j,
          hrdir_van _ α β' hdeg', hrdir_van _ α β' hdeg']
        simp

private theorem wirt_eq_zero_of_bound {q k : ℕ} {U : Set (Cn q)}
    (hU : IsOpen U) (h0U : (0 : Cn q) ∈ U)
    {v : Cn q → ℂ} (hv : ContDiffOn ℝ ∞ v U)
    {C : ℝ} (hbound : ∀ x ∈ U, ‖v x‖ ≤ C * ‖x‖ ^ k) :
    ∀ α β : Fin q → ℕ, midxAbs α + midxAbs β < k → wirt α β v 0 = 0 := by
  rcases k with _ | m
  · intro _ _ hlt
    omega
  · let L : EuclideanSpace ℝ (Fin (q + q)) →L[ℝ] Cn q :=
      (realToCn q).toLinearIsometry.toContinuousLinearMap
    let U' : Set (EuclideanSpace ℝ (Fin (q + q))) := (realToCn q) ⁻¹' U
    have hU' : IsOpen U' := hU.preimage (realToCn q).continuous
    have h0U' : (0 : EuclideanSpace ℝ (Fin (q + q))) ∈ U' := by
      change realToCn q 0 ∈ U
      rw [map_zero]
      exact h0U
    have hu_smooth : SmoothNear (v ∘ realToCn q) 0 :=
      ⟨U', hU', h0U', hv.comp L.contDiff.contDiffOn (fun _ hy => hy)⟩
    have hu_bound : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (q + q))),
        ‖(v ∘ realToCn q) y‖ ≤ C * ‖y‖ ^ (m + 1) := by
      filter_upwards [hU'.mem_nhds h0U'] with y hy
      simpa [Function.comp_apply, (realToCn q).norm_map] using hbound (realToCn q y) hy
    have hjet := jetVanish hu_smooth hu_bound
    intro α β hlt
    exact wirt_zero_of_realPartDeriv_zero hU h0U m hv
      (fun δ hδ => hjet δ (by omega)) α β (by omega)

/-- [c87:aux:W6-finite-jet] Uniform bounds on jets of order `≤ 2N` at `0` for `r ∘ g`, `h_w ∘ g`, and the Gram difference of `(F_w ∘ g, G_w ∘ g)` on holomorphic polynomial maps `g` of degree `< M`. -/
theorem finiteJet {n q : ℕ} (S : thm34Setting n q)
    {ρ_D C_D : ℝ}
    {h : Cn n → Poly (Fin n)}
    {F G :
      Cn n →
        Fin (((midxLe (Fin n) (2 * S.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card) →
          Poly (Fin n)}
    (hDecomp :
      let d_K : ℕ := ((midxLe (Fin n) (2 * S.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
      let J : Cn n → Cn n → ℂ := fun w z =>
        Poly.toFn (wirtTaylorPoly (2 * S.K) (cplx S.r) w) (z - w)
      let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
      let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F w j) z
      let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G w j) z
      0 < ρ_D ∧ 0 < C_D ∧
      (∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D,
        Poly.IsHolomorphic (h w) ∧ (h w).totalDegree ≤ 2 * S.K ∧
        (∀ j : Fin d_K, Poly.IsHolomorphic (F w j) ∧ (F w j).totalDegree ≤ 2 * S.K - 1) ∧
        (∀ j : Fin d_K, Poly.IsHolomorphic (G w j) ∧ (G w j).totalDegree ≤ 2 * S.K - 1) ∧
        (∀ z : Cn n,
          J w z = ((S.r w + 2 * (hw w z).re + ‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ z : Cn n, ‖z - w‖ ≤ ρ_D → ‖cplx S.r z - J w z‖ ≤ C_D * ‖z - w‖ ^ (2 * S.K + 1)) ∧
        hw w w = 0 ∧ Fw w w = 0 ∧ Gw w w = 0 ∧
        (∀ ξ : Cn n, dAt (hw w) w ξ = dAt (cplx S.r) w ξ) ∧
        (∀ g : Cn q → Cn n,
          (∃ V : Set (Cn q), IsOpen V ∧ (0 : Cn q) ∈ V ∧ DifferentiableOn ℂ g V) →
          g 0 = w →
          (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.K →
            wirt α 0 (fun x => J w (g x)) 0 = wirt α 0 (fun x => hw w (g x)) 0) ∧
          (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
            midxAbs α + midxAbs β ≤ 2 * S.K →
            wirt α β (fun x => J w (g x)) 0 =
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Fw w (g x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Fw w (g x) j) 0) -
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Gw w (g x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Gw w (g x) j) 0)))) ∧
      (∀ α β : Fin n → ℕ,
        ContinuousOn (fun w => Poly.zcoeff (h w) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (F w j) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (G w j) α β) (Metric.closedBall (0 : Cn n) ρ_D)))
    (M : ℕ) {C' A' θ : ℝ} (hC' : 1 ≤ C') (hA' : 0 < A') (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    let d_K : ℕ := ((midxLe (Fin n) (2 * S.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
    let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
    let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F w j) z
    let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G w j) z
    ∃ C ρ_J : ℝ, 0 < C ∧ 0 < ρ_J ∧
      ∀ ρ ∈ Set.Ioc (0 : ℝ) ρ_J, ∀ g : Cn q → Cn n,
        (∃ p : Fin n → Poly (Fin q),
          (∀ i : Fin n, Poly.IsHolomorphic (p i) ∧ (p i).totalDegree < M) ∧
          ∀ x ∈ Metric.ball (0 : Cn q) ρ, g x = Cn.mk fun i => Poly.toFn (p i) x) →
        g 0 ∈ Metric.ball (0 : Cn n) ρ_J →
        (∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖fderiv ℂ g x‖ ≤ C') →
        (∀ x ∈ Metric.ball (0 : Cn q) ρ, |S.r (g x)| ≤ A' * ρ ^ ((2 * S.N : ℝ) + θ)) →
        let w : Cn n := g 0
        let P : Cn q → Cn d_K := fun x => Fw w (g x)
        let Q : Cn q → Cn d_K := fun x => Gw w (g x)
        (∀ α β : Fin q → ℕ, midxAbs α + midxAbs β ≤ 2 * S.N →
          ‖wirt α β (fun x => cplx S.r (g x)) 0‖ ≤
            C * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ))) ∧
        (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.N →
          ‖wirt α 0 (fun x => hw w (g x)) 0‖ ≤
            C * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ))) ∧
        (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
          midxAbs α + midxAbs β ≤ 2 * S.N →
          ‖hermInner (Cn.mk fun j => wirt α 0 (fun x => P x j) 0)
              (Cn.mk fun j => wirt β 0 (fun x => P x j) 0) -
            hermInner (Cn.mk fun j => wirt α 0 (fun x => Q x j) 0)
              (Cn.mk fun j => wirt β 0 (fun x => Q x j) 0)‖ ≤
            C * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ))) := by
  intro d_K hw Fw Gw
  let J : Cn n → Cn n → ℂ := fun w z =>
    Poly.toFn (wirtTaylorPoly (2 * S.K) (cplx S.r) w) (z - w)
  obtain ⟨hρ_D, hC_D, hDecomp_main, _, _, _⟩ := hDecomp
  obtain ⟨ρ_U, hρ_U_pos, hρ_U_sub⟩ := Metric.isOpen_iff.mp S.isOpen_U₀ 0 S.zero_mem_U₀
  let d : ℕ := 2 * S.K * (M - 1)
  obtain ⟨C_norm, hC_norm_pos, h_wirt_ball⟩ :=
    Catlin.Cited.compactnessNorms_wirt_ball_radius d q
  let C'' : ℝ := A' + C_D * C' ^ (2 * S.K + 1)
  let C : ℝ := C_norm * C''
  let ρ_J : ℝ := min 1 (min (ρ_D / C') (ρ_U / (C' + 1)))
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'
  have hC''_pos : 0 < C'' := by
    dsimp [C'']
    positivity
  have hC_pos : 0 < C := mul_pos hC_norm_pos hC''_pos
  have hρ_J_pos : 0 < ρ_J := by
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact div_pos hρ_D hC'_pos
    · exact div_pos hρ_U_pos (by linarith)
  refine ⟨C, ρ_J, hC_pos, hρ_J_pos, ?_⟩
  intro ρ hρ g hp_exists hw_ball hdg hrg w P Q
  obtain ⟨p, hp_holo_deg, hg_eq⟩ := hp_exists
  -- Step 1: |g(x) - w| ≤ C'|x|, |g(x) - w| ≤ ρ_D, g(B_ρ) ⊆ U₀, and
  -- |(r - J_w)(g(x))| ≤ C_D C'^{2K+1} |x|^{2K+1}.
  have step1 :
      DifferentiableOn ℂ g (Metric.ball (0 : Cn q) ρ) ∧
      w ∈ Metric.closedBall (0 : Cn n) ρ_D ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ, g x ∈ S.U₀) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ,
        ‖g x - w‖ ≤ C' * ‖x‖ ∧
        ‖g x - w‖ ≤ ρ_D ∧
        ‖cplx S.r (g x) - J w (g x)‖ ≤ C_D * C' ^ (2 * S.K + 1) * ‖x‖ ^ (2 * S.K + 1)) := by
    let g_poly : Cn q → Cn n := fun x => Cn.mk fun i => Poly.toFn (p i) x
    have hg_poly_diff : Differentiable ℂ g_poly := fun x =>
      differentiableAt_complex_cn_iff.mpr fun i => (hp_holo_deg i).1.differentiable_toFn x
    have hg_diffOn : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) ρ) :=
      hg_poly_diff.differentiableOn.congr hg_eq
    have hρ_J_le_divD : ρ_J ≤ ρ_D / C' := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_J_le_divU : ρ_J ≤ ρ_U / (C' + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hdivD_le : ρ_D / C' ≤ ρ_D := div_le_self hρ_D.le hC'
    have hw_lt : ‖w‖ < ρ_J := by simpa [w, Metric.mem_ball, dist_zero_right] using hw_ball
    have hw_mem_D : w ∈ Metric.closedBall (0 : Cn n) ρ_D := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hw_lt.le.trans (hρ_J_le_divD.trans hdivD_le)
    obtain ⟨_, _, _, _, _, hrem_w, _, _, _, _, _⟩ := hDecomp_main w hw_mem_D
    have hdiff_at : ∀ y ∈ Metric.ball (0 : Cn q) ρ, DifferentiableAt ℂ g y := fun y hy =>
      hg_diffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hy)
    have hfderiv_real : ∀ y ∈ Metric.ball (0 : Cn q) ρ, ‖fderiv ℝ g y‖ ≤ C' := by
      intro y hy
      have hEq : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ :=
        ((hdiff_at y hy).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hEq, ContinuousLinearMap.norm_restrictScalars]
      exact hdg y hy
    have h_mvi : ∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖g x - w‖ ≤ C' * ‖x‖ := by
      intro x hx
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := Metric.ball (0 : Cn q) ρ)
        (fun y hy => (hdiff_at y hy).restrictScalars ℝ)
        hfderiv_real (convex_ball (0 : Cn q) ρ) (Metric.mem_ball_self hρ.1) hx
      simpa [w] using hmvt
    refine ⟨hg_diffOn, hw_mem_D, ?_, ?_⟩
    · intro x hx
      have hx_lt : ‖x‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hsub : ‖g x - w‖ ≤ C' * ‖x‖ := h_mvi x hx
      have hC1_pos : 0 < C' + 1 := by linarith
      have hmul_U : (C' + 1) * ρ_J ≤ ρ_U := by
        calc (C' + 1) * ρ_J ≤ (C' + 1) * (ρ_U / (C' + 1)) :=
              mul_le_mul_of_nonneg_left hρ_J_le_divU hC1_pos.le
          _ = ρ_U := mul_div_cancel₀ ρ_U hC1_pos.ne'
      have htri_gx : ‖g x‖ ≤ ‖g x - w‖ + ‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (g x - w) w
      have hC'x : C' * ‖x‖ ≤ C' * ρ_J :=
        mul_le_mul_of_nonneg_left (hx_lt.le.trans hρ.2) hC'_pos.le
      have hnorm_gx : ‖g x‖ < ρ_U := by linarith
      exact hρ_U_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_gx)
    · intro x hx
      have hx_lt : ‖x‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hsub : ‖g x - w‖ ≤ C' * ‖x‖ := h_mvi x hx
      have hle_D : ‖g x - w‖ ≤ ρ_D := by
        calc ‖g x - w‖ ≤ C' * ‖x‖ := hsub
          _ ≤ C' * ρ_J := mul_le_mul_of_nonneg_left (hx_lt.le.trans hρ.2) hC'_pos.le
          _ ≤ C' * (ρ_D / C') := mul_le_mul_of_nonneg_left hρ_J_le_divD hC'_pos.le
          _ = ρ_D := mul_div_cancel₀ ρ_D hC'_pos.ne'
      have hrem_D := hrem_w (g x) hle_D
      have hrem_x : ‖cplx S.r (g x) - J w (g x)‖ ≤
          C_D * C' ^ (2 * S.K + 1) * ‖x‖ ^ (2 * S.K + 1) := by
        calc ‖cplx S.r (g x) - J w (g x)‖
            ≤ C_D * ‖g x - w‖ ^ (2 * S.K + 1) := hrem_D
          _ ≤ C_D * (C' * ‖x‖) ^ (2 * S.K + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsub _) hC_D.le
          _ = C_D * C' ^ (2 * S.K + 1) * ‖x‖ ^ (2 * S.K + 1) := by rw [mul_pow]; ring
      exact ⟨hsub, hle_D, hrem_x⟩
  -- Step 2: Derivatives of order ≤ 2K of (r - J_w) ∘ g vanish at 0, so
  -- wirt α β (r ∘ g) 0 = wirt α β (J_w ∘ g) 0 for |α| + |β| ≤ 2K.
  have step2 :
      ∀ α β : Fin q → ℕ, midxAbs α + midxAbs β ≤ 2 * S.K →
        wirt α β (fun x => cplx S.r (g x)) 0 = wirt α β (fun x => J w (g x)) 0 := by
    let B_q : Set (Cn q) := Metric.ball (0 : Cn q) ρ
    have hBq_open : IsOpen B_q := Metric.isOpen_ball
    have h0Bq : (0 : Cn q) ∈ B_q := Metric.mem_ball_self hρ.1
    have hg_smooth : ContDiffOn ℝ ∞ g B_q :=
      step1.1.contDiffOn_real hBq_open le_rfl
    let f₁ : Cn q → ℂ := fun x => cplx S.r (g x)
    let f₂ : Cn q → ℂ := fun x => J w (g x)
    have hf₁_smooth : ContDiffOn ℝ ∞ f₁ B_q :=
      S.smooth_r.cplx.comp hg_smooth step1.2.2.1
    have hf₂_smooth : ContDiffOn ℝ ∞ f₂ B_q :=
      (contDiff_poly_toFn (wirtTaylorPoly (2 * S.K) (cplx S.r) w)).contDiffOn.comp
        (hg_smooth.sub contDiffOn_const) (Set.mapsTo_univ _ _)
    have hvan := wirt_eq_zero_of_bound (k := 2 * S.K + 1) hBq_open h0Bq
      (hf₁_smooth.sub hf₂_smooth)
      (C := C_D * C' ^ (2 * S.K + 1))
      (fun x hx => (step1.2.2.2 x hx).2.2)
    intro α β hαβ
    have h0 : wirt α β (fun x => f₁ x - f₂ x) 0 = 0 := hvan α β (by omega)
    rw [wirt_sub (hf₁_smooth.of_le (by simp)) (hf₂_smooth.of_le (by simp)) hBq_open h0Bq] at h0
    exact sub_eq_zero.mp h0
  -- Step 3: J_w ∘ g agrees on B_ρ with a polynomial p_J of degree ≤ d = 2K(M - 1) and
  -- |J_w(g(x))| ≤ C'' ρ^{2N + θ} on B_ρ.
  let p_J : Poly (Fin q) :=
    compPoly (wirtTaylorPoly (2 * S.K) (cplx S.r) w) (fun i => p i - MvPolynomial.C (w i))
  have step3 :
      p_J.totalDegree ≤ d ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ, J w (g x) = Poly.toFn p_J x) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖J w (g x)‖ ≤ C'' * ρ ^ ((2 * S.N : ℝ) + θ)) := by
    have hM_pos : 1 ≤ M := by
      have h0 := (hp_holo_deg ⟨0, S.n_pos⟩).2
      omega
    have hP_deg : ∀ i : Fin n, (p i - MvPolynomial.C (w i)).totalDegree ≤ M - 1 := by
      intro i
      have hi : (p i).totalDegree ≤ M - 1 := by
        have := (hp_holo_deg i).2
        omega
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hi ?_)
      rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    have hp_J_deg : p_J.totalDegree ≤ d :=
      totalDegree_compPoly_le (totalDegree_wirtTaylorPoly_le (2 * S.K) (cplx S.r) w) hP_deg
    have hp_J_eq : ∀ x ∈ Metric.ball (0 : Cn q) ρ, J w (g x) = Poly.toFn p_J x := by
      intro x hx
      dsimp [p_J, J]
      rw [toFn_compPoly]
      congr 1
      apply Cn.ext
      intro i
      rw [hg_eq x hx]
      simp [Poly.toFn, Poly.zeval]
    have hp_J_bound : ∀ x ∈ Metric.ball (0 : Cn q) ρ,
        ‖J w (g x)‖ ≤ C'' * ρ ^ ((2 * S.N : ℝ) + θ) := by
      intro x hx
      have htri : ‖J w (g x)‖ ≤ ‖cplx S.r (g x)‖ + ‖cplx S.r (g x) - J w (g x)‖ := by
        calc ‖J w (g x)‖
            = ‖cplx S.r (g x) - (cplx S.r (g x) - J w (g x))‖ := congrArg norm (by ring)
          _ ≤ ‖cplx S.r (g x)‖ + ‖cplx S.r (g x) - J w (g x)‖ := norm_sub_le _ _
      have hr_bound : ‖cplx S.r (g x)‖ ≤ A' * ρ ^ ((2 * S.N : ℝ) + θ) := by
        simpa [cplx, Complex.norm_real, Real.norm_eq_abs] using hrg x hx
      have hx_le : ‖x‖ ≤ ρ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
      have hrem_ρ : ‖cplx S.r (g x) - J w (g x)‖ ≤
          C_D * C' ^ (2 * S.K + 1) * ρ ^ (2 * S.K + 1) :=
        (step1.2.2.2 x hx).2.2.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx_le _) (by positivity))
      have hρ_le_one : ρ ≤ 1 := hρ.2.trans (min_le_left _ _)
      have hexp_le : (2 * S.N : ℝ) + θ ≤ ((2 * S.K + 1 : ℕ) : ℝ) := by
        have hNK : (2 * S.N : ℝ) ≤ (2 * S.K : ℝ) := by exact_mod_cast S.two_mul_N_le_two_mul_K
        push_cast
        linarith [hθ.2]
      have hpow_le : ρ ^ (2 * S.K + 1) ≤ ρ ^ ((2 * S.N : ℝ) + θ) := by
        rw [← Real.rpow_natCast ρ (2 * S.K + 1)]
        exact Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ_le_one hexp_le
      have hrem_rpow : ‖cplx S.r (g x) - J w (g x)‖ ≤
          C_D * C' ^ (2 * S.K + 1) * ρ ^ ((2 * S.N : ℝ) + θ) :=
        hrem_ρ.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      calc ‖J w (g x)‖
          ≤ ‖cplx S.r (g x)‖ + ‖cplx S.r (g x) - J w (g x)‖ := htri
        _ ≤ A' * ρ ^ ((2 * S.N : ℝ) + θ) +
            C_D * C' ^ (2 * S.K + 1) * ρ ^ ((2 * S.N : ℝ) + θ) :=
            add_le_add hr_bound hrem_rpow
        _ = C'' * ρ ^ ((2 * S.N : ℝ) + θ) := by dsimp [C'']; ring
    exact ⟨hp_J_deg, hp_J_eq, hp_J_bound⟩
  -- Step 4: Rescaled norm-equivalence bound on B_ρ gives
  -- |wirt α β (J_w ∘ g) 0| ≤ C ρ^{2N + θ - |α| - |β|}.
  have step4 :
      ∀ α β : Fin q → ℕ,
        ‖wirt α β (fun x => J w (g x)) 0‖ ≤
          C * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ)) := by
    intro α β
    have hb := (h_wirt_ball hρ.1 p_J step3.1 (fun x => J w (g x)) step3.2.1 step3.2.2 α β).2
    have hrpow : ρ ^ ((2 * S.N : ℝ) + θ) * ρ ^ (-(midxAbs α : ℝ) - (midxAbs β : ℝ)) =
        ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ)) := by
      rw [← Real.rpow_add hρ.1]
      congr 1
      ring
    calc ‖wirt α β (fun x => J w (g x)) 0‖
        ≤ C_norm * (C'' * ρ ^ ((2 * S.N : ℝ) + θ)) * ρ ^ (-(midxAbs α : ℝ) - (midxAbs β : ℝ)) := hb
      _ = C * (ρ ^ ((2 * S.N : ℝ) + θ) * ρ ^ (-(midxAbs α : ℝ) - (midxAbs β : ℝ))) := by
          dsimp [C]; ring
      _ = C * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ)) := by
          rw [hrpow]
  -- Step 5: Main estimate from Steps 2--4, and consequences for h_w ∘ g and Gram difference
  -- of (F_w ∘ g, G_w ∘ g) from hDecomp(c) since 2N ≤ 2K.
  have step5 :
      (∀ α β : Fin q → ℕ, midxAbs α + midxAbs β ≤ 2 * S.N →
        ‖wirt α β (fun x => cplx S.r (g x)) 0‖ ≤
          C * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ))) ∧
      (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.N →
        ‖wirt α 0 (fun x => hw w (g x)) 0‖ ≤
          C * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ))) ∧
      (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
        midxAbs α + midxAbs β ≤ 2 * S.N →
        ‖hermInner (Cn.mk fun j => wirt α 0 (fun x => P x j) 0)
            (Cn.mk fun j => wirt β 0 (fun x => P x j) 0) -
          hermInner (Cn.mk fun j => wirt α 0 (fun x => Q x j) 0)
            (Cn.mk fun j => wirt β 0 (fun x => Q x j) 0)‖ ≤
          C * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ))) := by
    have hNK : 2 * S.N ≤ 2 * S.K := S.two_mul_N_le_two_mul_K
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hDc_w⟩ := hDecomp_main w step1.2.1
    have hDc := hDc_w g
      ⟨Metric.ball (0 : Cn q) ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ.1, step1.1⟩ rfl
    refine ⟨?_, ?_, ?_⟩
    · intro α β hαβ
      rw [step2 α β (hαβ.trans hNK)]
      exact step4 α β
    · intro α hα1 hαN
      rw [← hDc.1 α hα1 (hαN.trans hNK)]
      have h4 := step4 α 0
      simpa [midxAbs_zero] using h4
    · intro α β hα1 hβ1 hαβN
      have hgram := hDc.2 α β hα1 hβ1 (hαβN.trans hNK)
      dsimp [P, Q]
      rw [← hgram]
      exact step4 α β
  exact step5

end Catlin.C87.W6
