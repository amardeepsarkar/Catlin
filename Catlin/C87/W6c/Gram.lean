import Catlin.C87.W6c.Thm34Setting
import Catlin.C87.W6c.FiniteJet
import Catlin.C87.W6c.Lem35
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87.W6

private theorem midx_eq_zero_of_midxAbs_eq_zero {q : ℕ} {α : Fin q → ℕ}
    (h : midxAbs α = 0) : α = 0 := by
  ext j
  rw [Pi.zero_apply]
  have hj := Finset.single_le_sum (fun k _ => Nat.zero_le (α k)) (Finset.mem_univ j)
  unfold midxAbs at h
  omega

private theorem cn_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι) (v : ι → Cn d) (j : Fin d) :
    (∑ k ∈ s, v k) j = ∑ k ∈ s, v k j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private theorem unitary_apply_coord {d : ℕ} (U : Cn d ≃ₗᵢ[ℂ] Cn d) (v : Cn d) (j : Fin d) :
    U v j = ∑ k : Fin d, U (Cn.e k) j * v k := by
  conv_lhs => rw [Cn.eq_sum_smul_e v]
  rw [map_sum, cn_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

private theorem hermInner_real_smul_smul {d : ℕ} (s₁ s₂ : ℝ) (x y : Cn d) :
    hermInner ((s₁ : ℂ) • x) ((s₂ : ℂ) • y) = ((s₁ * s₂ : ℝ) : ℂ) * hermInner x y := by
  simp only [hermInner_eq_inner_symm, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring

private theorem wirt_poly_comp_sub_unitary {n q d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : Cn q → Cn n} (pPoly : Fin n → Poly (Fin q))
    (hg_eq : ∀ x ∈ Metric.ball (0 : Cn q) ρ, g x = Cn.mk fun i => Poly.toFn (pPoly i) x)
    (F_w G_w : Fin d → Poly (Fin n)) (U : Cn d ≃ₗᵢ[ℂ] Cn d) (α : Fin q → ℕ) :
    let P : Cn q → Cn d := fun x => Cn.mk fun j => Poly.toFn (F_w j) (g x)
    let Q : Cn q → Cn d := fun x => Cn.mk fun j => Poly.toFn (G_w j) (g x)
    Cn.mk (fun j => wirt α 0 (fun x => (P x - U (Q x)) j) 0) =
      (Cn.mk fun j => wirt α 0 (fun x => P x j) 0) -
        U (Cn.mk fun j => wirt α 0 (fun x => Q x j) 0) := by
  intro P Q
  let B : Set (Cn q) := Metric.ball (0 : Cn q) ρ
  have hB_open : IsOpen B := Metric.isOpen_ball
  have h0B : (0 : Cn q) ∈ B := Metric.mem_ball_self hρ
  let g_poly : Cn q → Cn n := fun x => Cn.mk fun i => Poly.toFn (pPoly i) x
  have hg_poly_eq : g_poly = fun x =>
      ∑ i : Fin n, (((1 : ℂ →L[ℂ] ℂ).smulRight (Cn.e i : Cn n)).restrictScalars ℝ)
        (Poly.toFn (pPoly i) x) := by
    funext x
    simpa using Cn.eq_sum_smul_e (g_poly x)
  have hg_poly_cd : ContDiff ℝ ∞ g_poly := by
    rw [hg_poly_eq]
    exact ContDiff.sum fun i _ =>
      (((1 : ℂ →L[ℂ] ℂ).smulRight (Cn.e i : Cn n)).restrictScalars ℝ).contDiff.comp
        (contDiff_poly_toFn (pPoly i))
  have hcomp_cd : ∀ p_n : Poly (Fin n), ContDiffOn ℝ ∞ (fun x => Poly.toFn p_n (g x)) B := by
    intro p_n
    exact (((contDiff_poly_toFn p_n).comp hg_poly_cd).contDiffOn).congr
      (fun x hx => congrArg (Poly.toFn p_n) (hg_eq x hx))
  apply Cn.ext
  intro j
  let f₁ : Cn q → ℂ := fun x => P x j
  let f₂ : Cn q → ℂ := fun x => ∑ k : Fin d, U (Cn.e k) j * Q x k
  have hf₁_cd : ContDiffOn ℝ ∞ f₁ B := hcomp_cd (F_w j)
  have hterm_cd : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      ContDiffOn ℝ ∞ (fun x => U (Cn.e k) j * Q x k) B :=
    fun k _ => contDiffOn_const.mul (hcomp_cd (G_w k))
  have hf₂_cd : ContDiffOn ℝ ∞ f₂ B := ContDiffOn.sum hterm_cd
  have hf₁_sn : SmoothNear f₁ 0 := ⟨B, hB_open, h0B, hf₁_cd⟩
  have hf₂_sn : SmoothNear f₂ 0 := ⟨B, hB_open, h0B, hf₂_cd⟩
  have hfun_eq : (fun x => (P x - U (Q x)) j) = f₁ - f₂ := by
    funext x
    change P x j - U (Q x) j = f₁ x - f₂ x
    rw [unitary_apply_coord U (Q x) j]
  change wirt α 0 (fun x => (P x - U (Q x)) j) 0 =
    ((Cn.mk fun k => wirt α 0 (fun x => P x k) 0) -
      U (Cn.mk fun k => wirt α 0 (fun x => Q x k) 0)) j
  rw [hfun_eq, Catlin.wirt_sub α 0 hf₁_sn hf₂_sn,
    Catlin.wirt_sum_on α 0 Finset.univ hterm_cd hB_open (by simp) h0B]
  change wirt α 0 f₁ 0 - ∑ k : Fin d, wirt α 0 (fun x => U (Cn.e k) j * Q x k) 0 =
    wirt α 0 (fun x => P x j) 0 - U (Cn.mk fun k => wirt α 0 (fun x => Q x k) 0) j
  rw [unitary_apply_coord U (Cn.mk fun k => wirt α 0 (fun x => Q x k) 0) j]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrFun (Catlin.wirt_const_mul α 0 (U (Cn.e k) j) (fun x => Q x k)) 0

/-- [c87:aux:W6-gram] Gram matching for jets of `(F_w ∘ g, G_w ∘ g)`: there is a unitary `U ∈ U(d_K)` bounding `‖∂^α((F_w - U G_w) ∘ g)(0)‖` by `4^p C ρ^{N - |α| + θ / 2}` for `0 ≤ |α| ≤ N`. -/
theorem gram {n q : ℕ} (S : thm34Setting n q)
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
    let p : ℕ := ((midxLe (Fin q) S.N).filter fun α => 1 ≤ midxAbs α).card
    let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
    let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F w j) z
    let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G w j) z
    ∃ C_FJ ρ_J : ℝ, 0 < C_FJ ∧ 0 < ρ_J ∧
      ∀ ρ ∈ Set.Ioc (0 : ℝ) ρ_J, ∀ g : Cn q → Cn n,
        (∃ pPoly : Fin n → Poly (Fin q),
          (∀ i : Fin n, Poly.IsHolomorphic (pPoly i) ∧ (pPoly i).totalDegree < M) ∧
          ∀ x ∈ Metric.ball (0 : Cn q) ρ, g x = Cn.mk fun i => Poly.toFn (pPoly i) x) →
        g 0 ∈ Metric.ball (0 : Cn n) ρ_J →
        (∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖fderiv ℂ g x‖ ≤ C') →
        (∀ x ∈ Metric.ball (0 : Cn q) ρ, |S.r (g x)| ≤ A' * ρ ^ ((2 * S.N : ℝ) + θ)) →
        let w : Cn n := g 0
        let P : Cn q → Cn d_K := fun x => Fw w (g x)
        let Q : Cn q → Cn d_K := fun x => Gw w (g x)
        ((∀ α β : Fin q → ℕ, midxAbs α + midxAbs β ≤ 2 * S.N →
            ‖wirt α β (fun x => cplx S.r (g x)) 0‖ ≤
              C_FJ * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ))) ∧
          (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.N →
            ‖wirt α 0 (fun x => hw w (g x)) 0‖ ≤
              C_FJ * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ))) ∧
          (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
            midxAbs α + midxAbs β ≤ 2 * S.N →
            ‖hermInner (Cn.mk fun j => wirt α 0 (fun x => P x j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => P x j) 0) -
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Q x j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Q x j) 0)‖ ≤
              C_FJ * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ)))) ∧
        (∃ U : Cn d_K ≃ₗᵢ[ℂ] Cn d_K,
          ∀ α : Fin q → ℕ, midxAbs α ≤ S.N →
            ‖Cn.mk fun j => wirt α 0 (fun x => (Fw w (g x) - U (Gw w (g x))) j) 0‖ ≤
              ((4 : ℝ) ^ p * C_FJ) * ρ ^ ((S.N : ℝ) - (midxAbs α : ℝ) + θ / 2)) := by
  intro d_K p hw Fw Gw
  obtain ⟨C₀, ρ_J₀, hC₀_pos, hρ_J₀_pos, hFJ₀⟩ := finiteJet S hDecomp M hC' hA' hθ
  obtain ⟨hρ_D_pos, _, hDecomp_main, _, _, _⟩ := hDecomp
  let C_FJ : ℝ := max C₀ 1
  let ρ_J : ℝ := min ρ_J₀ ρ_D
  have hC_FJ_pos : 0 < C_FJ := hC₀_pos.trans_le (le_max_left C₀ 1)
  have hρ_J_pos : 0 < ρ_J := lt_min hρ_J₀_pos hρ_D_pos
  refine ⟨C_FJ, ρ_J, hC_FJ_pos, hρ_J_pos, ?_⟩
  intro ρ hρ g hpPoly hg0 hdg hrg w P Q
  have hρ_J₀ : ρ ∈ Set.Ioc (0 : ℝ) ρ_J₀ := ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩
  have hg0_J₀ : g 0 ∈ Metric.ball (0 : Cn n) ρ_J₀ :=
    Metric.ball_subset_ball (min_le_left _ _) hg0
  have hw_closedBall : w ∈ Metric.closedBall (0 : Cn n) ρ_D :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hg0)
  obtain ⟨hFJ_r, hFJ_h, hFJ_PQ⟩ := hFJ₀ ρ hρ_J₀ g hpPoly hg0_J₀ hdg hrg
  have hFJ :
      (∀ α β : Fin q → ℕ, midxAbs α + midxAbs β ≤ 2 * S.N →
        ‖wirt α β (fun x => cplx S.r (g x)) 0‖ ≤
          C_FJ * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ))) ∧
      (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.N →
        ‖wirt α 0 (fun x => hw w (g x)) 0‖ ≤
          C_FJ * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ))) ∧
      (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
        midxAbs α + midxAbs β ≤ 2 * S.N →
        ‖hermInner (Cn.mk fun j => wirt α 0 (fun x => P x j) 0)
            (Cn.mk fun j => wirt β 0 (fun x => P x j) 0) -
          hermInner (Cn.mk fun j => wirt α 0 (fun x => Q x j) 0)
            (Cn.mk fun j => wirt β 0 (fun x => Q x j) 0)‖ ≤
          C_FJ * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β hαβ
      exact (hFJ_r α β hαβ).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (Real.rpow_nonneg hρ.1.le _))
    · intro α hα1 hαN
      exact (hFJ_h α hα1 hαN).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (Real.rpow_nonneg hρ.1.le _))
    · intro α β hα1 hβ1 hαβ
      exact (hFJ_PQ α β hα1 hβ1 hαβ).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (Real.rpow_nonneg hρ.1.le _))
  -- Step 1: For α = 0, (F_w - U G_w)(g(0)) = 0 for every U by Lemma decomp(b).
  have step1 :
      ∀ U : Cn d_K ≃ₗᵢ[ℂ] Cn d_K, ∀ α : Fin q → ℕ, midxAbs α = 0 →
        Cn.mk (fun j => wirt α 0 (fun x => (Fw w (g x) - U (Gw w (g x))) j) 0) = 0 := by
    intro U α hα0
    have hα : α = 0 := midx_eq_zero_of_midxAbs_eq_zero hα0
    subst hα
    obtain ⟨_, _, _, _, _, _, _, hFw0, hGw0, _, _⟩ := hDecomp_main w hw_closedBall
    have hFw0' : Fw w w = 0 := hFw0
    have hGw0' : Gw w w = 0 := hGw0
    have hFG0 : Fw w w - U (Gw w w) = 0 := by rw [hFw0', hGw0', map_zero, sub_self]
    apply Cn.ext
    intro j
    change wirt 0 0 (fun x => (Fw w (g x) - U (Gw w (g x))) j) 0 = (0 : Cn d_K) j
    rw [wirt_zero]
    change (Fw w w - U (Gw w w)) j = (0 : Cn d_K) j
    rw [hFG0]
  -- Step 2: Rescaled jets E_α := ρ^{|α| - N} ∂^α P(0), F_α := ρ^{|α| - N} ∂^α Q(0)
  -- (1 ≤ |α| ≤ N) satisfy |⟨E_α, E_β⟩ - ⟨F_α, F_β⟩| ≤ C_FJ ρ^θ.
  let idxSet : Finset (Fin q → ℕ) := (midxLe (Fin q) S.N).filter fun α => 1 ≤ midxAbs α
  let dP : (Fin q → ℕ) → Cn d_K := fun α => Cn.mk fun j => wirt α 0 (fun x => P x j) 0
  let dQ : (Fin q → ℕ) → Cn d_K := fun α => Cn.mk fun j => wirt α 0 (fun x => Q x j) 0
  let Evec : (Fin q → ℕ) → Cn d_K := fun α =>
    ((ρ ^ ((midxAbs α : ℝ) - (S.N : ℝ)) : ℝ) : ℂ) • dP α
  let Fvec : (Fin q → ℕ) → Cn d_K := fun α =>
    ((ρ ^ ((midxAbs α : ℝ) - (S.N : ℝ)) : ℝ) : ℂ) • dQ α
  let E : Fin p → Cn d_K := fun i => Evec (idxSet.equivFin.symm i).1
  let F_gram : Fin p → Cn d_K := fun i => Fvec (idxSet.equivFin.symm i).1
  have step2 :
      ∀ i j : Fin p,
        ‖hermInner (E i) (E j) - hermInner (F_gram i) (F_gram j)‖ ≤ C_FJ * ρ ^ θ := by
    intro i j
    let α : Fin q → ℕ := (idxSet.equivFin.symm i).1
    let β : Fin q → ℕ := (idxSet.equivFin.symm j).1
    have hα_mem : α ∈ idxSet := (idxSet.equivFin.symm i).2
    have hβ_mem : β ∈ idxSet := (idxSet.equivFin.symm j).2
    have hα_le : midxAbs α ≤ S.N := mem_midxLe.mp (Finset.mem_filter.mp hα_mem).1
    have hα_ge : 1 ≤ midxAbs α := (Finset.mem_filter.mp hα_mem).2
    have hβ_le : midxAbs β ≤ S.N := mem_midxLe.mp (Finset.mem_filter.mp hβ_mem).1
    have hβ_ge : 1 ≤ midxAbs β := (Finset.mem_filter.mp hβ_mem).2
    let sα : ℝ := ρ ^ ((midxAbs α : ℝ) - (S.N : ℝ))
    let sβ : ℝ := ρ ^ ((midxAbs β : ℝ) - (S.N : ℝ))
    have hs_nn : 0 ≤ sα * sβ :=
      mul_nonneg (Real.rpow_nonneg hρ.1.le _) (Real.rpow_nonneg hρ.1.le _)
    have hdiff : hermInner (E i) (E j) - hermInner (F_gram i) (F_gram j) =
        ((sα * sβ : ℝ) : ℂ) * (hermInner (dP α) (dP β) - hermInner (dQ α) (dQ β)) := by
      change hermInner ((sα : ℂ) • dP α) ((sβ : ℂ) • dP β) -
          hermInner ((sα : ℂ) • dQ α) ((sβ : ℂ) • dQ β) = _
      rw [hermInner_real_smul_smul, hermInner_real_smul_smul, ← mul_sub]
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nn]
    have hPQ := hFJ.2.2 α β hα_ge hβ_ge (by omega)
    have hrpow :
        (sα * sβ) * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ)) = ρ ^ θ := by
      dsimp [sα, sβ]
      rw [← Real.rpow_add hρ.1, ← Real.rpow_add hρ.1]
      congr 1
      ring
    calc (sα * sβ) * ‖hermInner (dP α) (dP β) - hermInner (dQ α) (dQ β)‖
        ≤ (sα * sβ) * (C_FJ * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ))) :=
          mul_le_mul_of_nonneg_left hPQ hs_nn
      _ = C_FJ * ((sα * sβ) * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ) - (midxAbs β : ℝ))) := by
          ring
      _ = C_FJ * ρ ^ θ := by rw [hrpow]
  -- Step 3: Lemma 3.5 gives U with ‖E_α - U F_α‖ ≤ 4^p √(C_FJ ρ^θ) ≤ 4^p C_FJ ρ^{θ/2};
  -- multiply by ρ^{N - |α|} and use ∂^α((F_w - U G_w) ∘ g) = ∂^α P - U ∂^α Q.
  have step3 :
      ∃ U : Cn d_K ≃ₗᵢ[ℂ] Cn d_K,
        ∀ α : Fin q → ℕ, midxAbs α ≤ S.N →
          ‖Cn.mk fun j => wirt α 0 (fun x => (Fw w (g x) - U (Gw w (g x))) j) 0‖ ≤
            ((4 : ℝ) ^ p * C_FJ) * ρ ^ ((S.N : ℝ) - (midxAbs α : ℝ) + θ / 2) := by
    let δ : ℝ := C_FJ * ρ ^ θ
    have hδ_nn : 0 ≤ δ := mul_nonneg hC_FJ_pos.le (Real.rpow_nonneg hρ.1.le θ)
    obtain ⟨U, hU⟩ := Catlin.C87.lem35 E F_gram hδ_nn step2
    have hsqrt_δ : Real.sqrt δ ≤ C_FJ * ρ ^ (θ / 2) := by
      have hrhs_nn : 0 ≤ C_FJ * ρ ^ (θ / 2) :=
        mul_nonneg hC_FJ_pos.le (Real.rpow_nonneg hρ.1.le _)
      have h1_le : 1 ≤ C_FJ := le_max_right C₀ 1
      have hC_sq : C_FJ ≤ C_FJ ^ 2 := by nlinarith
      have hrpow_sq : ρ ^ θ = (ρ ^ (θ / 2)) ^ 2 := by
        calc ρ ^ θ = ρ ^ (θ / 2 + θ / 2) := congrArg (ρ ^ ·) (by ring)
          _ = ρ ^ (θ / 2) * ρ ^ (θ / 2) := Real.rpow_add hρ.1 (θ / 2) (θ / 2)
          _ = (ρ ^ (θ / 2)) ^ 2 := (sq _).symm
      have hδ_le_sq : δ ≤ (C_FJ * ρ ^ (θ / 2)) ^ 2 := by
        calc δ = C_FJ * ρ ^ θ := rfl
          _ ≤ C_FJ ^ 2 * ρ ^ θ :=
              mul_le_mul_of_nonneg_right hC_sq (Real.rpow_nonneg hρ.1.le θ)
          _ = (C_FJ * ρ ^ (θ / 2)) ^ 2 := by rw [hrpow_sq]; ring
      calc Real.sqrt δ ≤ Real.sqrt ((C_FJ * ρ ^ (θ / 2)) ^ 2) := Real.sqrt_le_sqrt hδ_le_sq
        _ = C_FJ * ρ ^ (θ / 2) := Real.sqrt_sq hrhs_nn
    refine ⟨U, fun α hαN => ?_⟩
    by_cases hα0 : midxAbs α = 0
    · rw [step1 U α hα0, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hC_FJ_pos.le) (Real.rpow_nonneg hρ.1.le _)
    · have hα1 : 1 ≤ midxAbs α := Nat.one_le_iff_ne_zero.mpr hα0
      have hα_mem : α ∈ idxSet := Finset.mem_filter.mpr ⟨mem_midxLe.mpr hαN, hα1⟩
      let i : Fin p := idxSet.equivFin ⟨α, hα_mem⟩
      have hi_val : (idxSet.equivFin.symm i).1 = α :=
        congrArg Subtype.val (idxSet.equivFin.symm_apply_apply ⟨α, hα_mem⟩)
      have hEU : ‖Evec α - U (Fvec α)‖ ≤ (4 : ℝ) ^ p * (C_FJ * ρ ^ (θ / 2)) := by
        have hi_bound := hU i
        have hEi : E i = Evec α := congrArg Evec hi_val
        have hFi : F_gram i = Fvec α := congrArg Fvec hi_val
        rw [hEi, hFi] at hi_bound
        exact hi_bound.trans (mul_le_mul_of_nonneg_left hsqrt_δ (by positivity))
      obtain ⟨pPoly, _, hg_eq⟩ := hpPoly
      have hlin :
          Cn.mk (fun j => wirt α 0 (fun x => (Fw w (g x) - U (Gw w (g x))) j) 0) =
            dP α - U (dQ α) :=
        wirt_poly_comp_sub_unitary hρ.1 pPoly hg_eq (F w) (G w) U α
      let s_pos : ℝ := ρ ^ ((S.N : ℝ) - (midxAbs α : ℝ))
      let s_neg : ℝ := ρ ^ ((midxAbs α : ℝ) - (S.N : ℝ))
      have hs_pos_nn : 0 ≤ s_pos := Real.rpow_nonneg hρ.1.le _
      have hs_mul : s_pos * s_neg = 1 := by
        dsimp [s_pos, s_neg]
        rw [← Real.rpow_add hρ.1]
        have hexp : ((S.N : ℝ) - (midxAbs α : ℝ)) + ((midxAbs α : ℝ) - (S.N : ℝ)) = 0 := by ring
        rw [hexp, Real.rpow_zero]
      have hrescale : dP α - U (dQ α) = (s_pos : ℂ) • (Evec α - U (Fvec α)) := by
        have hEF : Evec α - U (Fvec α) = (s_neg : ℂ) • (dP α - U (dQ α)) := by
          change (s_neg : ℂ) • dP α - U ((s_neg : ℂ) • dQ α) =
            (s_neg : ℂ) • (dP α - U (dQ α))
          rw [map_smul, ← smul_sub (s_neg : ℂ) (dP α) (U (dQ α))]
        rw [hEF, smul_smul, ← Complex.ofReal_mul, hs_mul, Complex.ofReal_one, one_smul]
      have hrpow_comb :
          s_pos * ρ ^ (θ / 2) = ρ ^ ((S.N : ℝ) - (midxAbs α : ℝ) + θ / 2) := by
        dsimp [s_pos]
        rw [← Real.rpow_add hρ.1]
      rw [hlin, hrescale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos_nn]
      calc s_pos * ‖Evec α - U (Fvec α)‖
          ≤ s_pos * ((4 : ℝ) ^ p * (C_FJ * ρ ^ (θ / 2))) :=
            mul_le_mul_of_nonneg_left hEU hs_pos_nn
        _ = ((4 : ℝ) ^ p * C_FJ) * (s_pos * ρ ^ (θ / 2)) := by ring
        _ = ((4 : ℝ) ^ p * C_FJ) * ρ ^ ((S.N : ℝ) - (midxAbs α : ℝ) + θ / 2) := by
            rw [hrpow_comb]
  exact ⟨hFJ, step3⟩

end Catlin.C87.W6
