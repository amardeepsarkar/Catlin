import Catlin.C87.W6c.Thm34Setting
import Catlin.C87.W6a.IdealType
import Catlin.C87.W6c.Gram
import Catlin.C87.W6c.SliceCurve
import Catlin.C87.W6c.Chain
import Catlin.C87.W6c.CurveJets
import Catlin.Cited.Grassmannian
import Catlin.Cited.CompactnessNorms
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Polynomials.PolyDomain
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87.W6

private noncomputable def linearPoly {n : ℕ} (ω : Cn n →ₗ[ℂ] ℂ) : Poly (Fin n) :=
  ∑ j : Fin n, MvPolynomial.C (ω (Cn.e j)) * Poly.z j

private theorem toFn_linearPoly {n : ℕ} (ω : Cn n →ₗ[ℂ] ℂ) (z : Cn n) :
    Poly.toFn (linearPoly ω) z = ω z := by
  unfold Poly.toFn linearPoly
  simp only [Poly.zeval, map_sum, map_mul, MvPolynomial.eval_C]
  have hz_eval : ∀ j : Fin n,
      MvPolynomial.eval (Sum.elim (fun k => z k) fun k => starRingEnd ℂ (z k))
        (Poly.z j : Poly (Fin n)) = z j := fun j => by
    change Poly.zeval (Poly.z j) (fun k => z k) = z j
    simp
  simp_rw [hz_eval]
  conv_rhs => rw [Cn.eq_sum_smul_e z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem isHolomorphic_linearPoly {n : ℕ} (ω : Cn n →ₗ[ℂ] ℂ) :
    Poly.IsHolomorphic (linearPoly ω) :=
  Poly.isHolomorphic_sum Finset.univ fun j _ =>
    (Poly.isHolomorphic_C _).mul (Poly.isHolomorphic_z j)

private theorem totalDegree_linearPoly_le {n : ℕ} (ω : Cn n →ₗ[ℂ] ℂ) :
    (linearPoly ω).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun j _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X (Sum.inl j)).le

private noncomputable def shiftedLinearPoly {n : ℕ} (ω : Cn n →ₗ[ℂ] ℂ) (w₀ : Cn n) : Poly (Fin n) :=
  linearPoly ω - MvPolynomial.C (ω w₀)

private theorem toFn_shiftedLinearPoly {n : ℕ} (ω : Cn n →ₗ[ℂ] ℂ) (w₀ z : Cn n) :
    Poly.toFn (shiftedLinearPoly ω w₀) z = ω (z - w₀) := by
  unfold Poly.toFn shiftedLinearPoly
  simp only [Poly.zeval, map_sub, MvPolynomial.eval_C]
  have hlin : MvPolynomial.eval (Sum.elim (fun j => z j) fun j => starRingEnd ℂ (z j))
      (linearPoly ω) = Poly.toFn (linearPoly ω) z := rfl
  rw [hlin, toFn_linearPoly]

private theorem isHolomorphic_shiftedLinearPoly {n : ℕ} (ω : Cn n →ₗ[ℂ] ℂ) (w₀ : Cn n) :
    Poly.IsHolomorphic (shiftedLinearPoly ω w₀) :=
  (isHolomorphic_linearPoly ω).sub (Poly.isHolomorphic_C _)

private theorem totalDegree_shiftedLinearPoly_le {n : ℕ} (ω : Cn n →ₗ[ℂ] ℂ) (w₀ : Cn n) :
    (shiftedLinearPoly ω w₀).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_linearPoly_le ω) ?_)
  rw [MvPolynomial.totalDegree_C]
  exact Nat.zero_le 1

private noncomputable def diffGramPoly {n d : ℕ} (U : Cn d ≃ₗᵢ[ℂ] Cn d)
    (F₀ G₀ : Fin d → Poly (Fin n)) (j : Fin d) : Poly (Fin n) :=
  F₀ j - ∑ m : Fin d, MvPolynomial.C (clmMatrix U.toLinearIsometry.toContinuousLinearMap j m) * G₀ m

private theorem toFn_diffGramPoly {n d : ℕ} (U : Cn d ≃ₗᵢ[ℂ] Cn d)
    (F₀ G₀ : Fin d → Poly (Fin n)) (j : Fin d) (z : Cn n) :
    Poly.toFn (diffGramPoly U F₀ G₀ j) z =
      Poly.toFn (F₀ j) z - (U (Cn.mk fun m => Poly.toFn (G₀ m) z)) j := by
  unfold Poly.toFn diffGramPoly
  simp only [Poly.zeval, map_sub, map_sum, map_mul, MvPolynomial.eval_C]
  congr 1
  change (∑ m : Fin d, clmMatrix U.toLinearIsometry.toContinuousLinearMap j m *
      (Cn.mk fun k => Poly.toFn (G₀ k) z) m) = _
  exact (clm_apply_eq_sum_clmMatrix U.toLinearIsometry.toContinuousLinearMap
    (Cn.mk fun k => Poly.toFn (G₀ k) z) j).symm

private theorem isHolomorphic_diffGramPoly {n d : ℕ} (U : Cn d ≃ₗᵢ[ℂ] Cn d)
    {F₀ G₀ : Fin d → Poly (Fin n)} (hF : ∀ m, Poly.IsHolomorphic (F₀ m))
    (hG : ∀ m, Poly.IsHolomorphic (G₀ m)) (j : Fin d) :
    Poly.IsHolomorphic (diffGramPoly U F₀ G₀ j) :=
  (hF j).sub (Poly.isHolomorphic_sum Finset.univ fun m _ =>
    (Poly.isHolomorphic_C _).mul (hG m))

private theorem totalDegree_diffGramPoly_le {n d : ℕ} (U : Cn d ≃ₗᵢ[ℂ] Cn d)
    {F₀ G₀ : Fin d → Poly (Fin n)} {deg : ℕ}
    (hF : ∀ m, (F₀ m).totalDegree ≤ deg) (hG : ∀ m, (G₀ m).totalDegree ≤ deg) (j : Fin d) :
    (diffGramPoly U F₀ G₀ j).totalDegree ≤ deg := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (hF j) ?_)
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun m _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact hG m

private theorem zcoeff_diffGramPoly {n d : ℕ} (U : Cn d ≃ₗᵢ[ℂ] Cn d)
    (F₀ G₀ : Fin d → Poly (Fin n)) (j : Fin d) (α β : Fin n → ℕ) :
    Poly.zcoeff (diffGramPoly U F₀ G₀ j) α β =
      Poly.zcoeff (F₀ j) α β -
        ∑ m : Fin d, clmMatrix U.toLinearIsometry.toContinuousLinearMap j m *
          Poly.zcoeff (G₀ m) α β := by
  classical
  unfold diffGramPoly Poly.zcoeff
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_C_mul]

private theorem differentiableOn_iteratedDeriv_disc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Set ℂ} (hD : IsOpen D) :
    ∀ (m : ℕ) {φ : ℂ → E}, DifferentiableOn ℂ φ D → DifferentiableOn ℂ (iteratedDeriv m φ) D
  | 0, _, hφ => hφ
  | m + 1, _, hφ => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_disc hD m hφ).deriv hD

private theorem iteratedDeriv_cn_apply {d : ℕ} {D : Set ℂ} (hD : IsOpen D) :
    ∀ (m : ℕ) (i : Fin d) {φ : ℂ → Cn d}, DifferentiableOn ℂ φ D →
      ∀ s ∈ D, (iteratedDeriv m φ s) i = iteratedDeriv m (fun t => φ t i) s
  | 0, _, _, _, _, _ => rfl
  | m + 1, i, φ, hφ, s, hs => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : (fun t => iteratedDeriv m (fun u => φ u i) t) =ᶠ[𝓝 s]
        fun t => (EuclideanSpace.proj i : Cn d →L[ℂ] ℂ) (iteratedDeriv m φ t) :=
      Filter.eventually_of_mem (hD.mem_nhds hs) fun t ht =>
        (iteratedDeriv_cn_apply hD m i hφ t ht).symm
    rw [hev.deriv_eq]
    have hdiff_s : DifferentiableAt ℂ (iteratedDeriv m φ) s :=
      (differentiableOn_iteratedDeriv_disc hD m hφ).differentiableAt (hD.mem_nhds hs)
    exact ((EuclideanSpace.proj i : Cn d →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt s
      hdiff_s.hasDerivAt).deriv.symm

private theorem iteratedDeriv_zero_fun :
    ∀ (j : ℕ) (x : ℂ), iteratedDeriv j (fun _ : ℂ => (0 : ℂ)) x = 0
  | 0, _ => by simp
  | j + 1, x => by
    rw [iteratedDeriv_succ]
    have h0 : iteratedDeriv j (fun _ : ℂ => (0 : ℂ)) = fun _ : ℂ => (0 : ℂ) :=
      funext (iteratedDeriv_zero_fun j)
    rw [h0, deriv_const]

/-- [c87:prop:W6-331] Limiting Gram unitary `U₀ ∈ U(d_K)` chosen before `S` such that the ideal `I = (h_0, F_0 - U_0 G_0)` satisfies `mult(I_S) ≥ N + 1` on the dense open set `𝒪 = {S ∈ Gr(n - q + 1, n) : dim(S ∩ (ℂ^q × 0)) = 1}`. -/
theorem colength331 {n q : ℕ} (S : thm34Setting n q) (hq : q ≤ n - 1)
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
        (∀ g₀ : Cn q → Cn n,
          (∃ V : Set (Cn q), IsOpen V ∧ (0 : Cn q) ∈ V ∧ DifferentiableOn ℂ g₀ V) →
          g₀ 0 = w →
          (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.K →
            wirt α 0 (fun x => J w (g₀ x)) 0 = wirt α 0 (fun x => hw w (g₀ x)) 0) ∧
          (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
            midxAbs α + midxAbs β ≤ 2 * S.K →
            wirt α β (fun x => J w (g₀ x)) 0 =
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Fw w (g₀ x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Fw w (g₀ x) j) 0) -
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Gw w (g₀ x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Gw w (g₀ x) j) 0)))) ∧
      (∀ α β : Fin n → ℕ,
        ContinuousOn (fun w => Poly.zcoeff (h w) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (F w j) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (G w j) α β) (Metric.closedBall (0 : Cn n) ρ_D)))
    {B_inf : Matrix (Fin q) (Fin q) ℂ} (hB_inf : IsUnit B_inf)
    {ρ : ℕ → ℝ} (hρ_pos : ∀ k : ℕ, 0 < ρ k)
    (hρ_lim : Filter.Tendsto ρ Filter.atTop (𝓝 (0 : ℝ)))
    {M₂ : ℕ} {g_hat : ℕ → Cn q → Cn n} {w : ℕ → Cn n} {C : ℝ} (hC : 0 < C)
    (hg_poly : ∀ k : ℕ,
      ∃ p : Fin n → Poly (Fin q),
        (∀ i : Fin n, Poly.IsHolomorphic (p i) ∧ (p i).totalDegree < M₂) ∧
        ∀ x ∈ Metric.ball (0 : Cn q) (ρ k), g_hat k x = Cn.mk fun i => Poly.toFn (p i) x)
    (hR1 : ∀ k : ℕ, g_hat k 0 = w k ∧ w k ∈ frontier S.Ω)
    (hw_lim : Filter.Tendsto w Filter.atTop (𝓝 (0 : Cn n)))
    (hR2 :
      let A_inf : Matrix (Fin n) (Fin q) ℂ :=
        Matrix.of fun i j => if hi : i.val < q then B_inf ⟨i.val, hi⟩ j else 0
      Filter.Tendsto
        (fun k =>
          sSup ((fun x => ‖fderiv ℂ (g_hat k) x - matrixToCLM A_inf‖) ''
            Metric.ball (0 : Cn q) (ρ k)))
        Filter.atTop (𝓝 (0 : ℝ)))
    (hR3 : ∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
      |S.r (g_hat k x)| ≤ C * (ρ k) ^ ((2 * S.N : ℝ) + S.η₀ / 4))
    (hR4 : ∀ k : ℕ, ∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S.N →
      wirt α 0 (fun x => Poly.toFn (h (w k)) (g_hat k x)) 0 = 0)
    (hR5 : ∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k), ‖fderiv ℂ (g_hat k) x‖ ≤ 3 * S.C₀) :
    let d_K : ℕ := ((midxLe (Fin n) (2 * S.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
    let η : ℝ := S.η₀ / 4
    let Fw : Cn n → Cn n → Cn d_K := fun w₀ z => Cn.mk fun j => Poly.toFn (F w₀ j) z
    let Gw : Cn n → Cn n → Cn d_K := fun w₀ z => Cn.mk fun j => Poly.toFn (G w₀ j) z
    let 𝒪 : Set (Gr (n + 1 - q) n) :=
      {S_plane | Module.finrank ℂ ↥(S_plane.subspace ⊓ (Gr.stdPlane S.hq_le).subspace) = 1}
    let I : (Cn d_K ≃ₗᵢ[ℂ] Cn d_K) → Ideal (HoloGerm n) := fun U₀ =>
      Ideal.span {g : HoloGerm n |
        (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(Poly.toFn (h 0)) ∨
        ∃ j : Fin d_K,
          (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
            ↑(fun z : Cn n => Poly.toFn (F 0 j) z - (U₀ (Gw 0 z)) j)}
    IsOpen 𝒪 ∧ Dense 𝒪 ∧
    (∃ U₀ : Cn d_K ≃ₗᵢ[ℂ] Cn d_K,
      ∀ S_plane ∈ 𝒪, ((S.N + 1 : ℕ) : ℕ∞) ≤ idealMult (sliceIdealGr (I U₀) S_plane)) ∧
    (∀ (U_seq : ℕ → (Cn d_K ≃ₗᵢ[ℂ] Cn d_K)) (C_G : ℝ) (k_G : ℕ) (φ : ℕ → ℕ)
      (U₀ : Cn d_K ≃ₗᵢ[ℂ] Cn d_K),
      (∀ k : ℕ, k_G ≤ k → ∀ α : Fin q → ℕ, midxAbs α ≤ S.N →
        ‖Cn.mk fun j => wirt α 0 (fun x => (Fw (w k) (g_hat k x) - U_seq k (Gw (w k) (g_hat k x))) j) 0‖ ≤
          C_G * (ρ k) ^ ((S.N : ℝ) - (midxAbs α : ℝ) + η / 2)) →
      StrictMono φ →
      Filter.Tendsto (fun k => (U_seq (φ k)).toLinearIsometry.toContinuousLinearMap)
        Filter.atTop (𝓝 U₀.toLinearIsometry.toContinuousLinearMap) →
      ∀ S_plane ∈ 𝒪, ((S.N + 1 : ℕ) : ℕ∞) ≤ idealMult (sliceIdealGr (I U₀) S_plane)) := by
  intro d_K η Fw Gw 𝒪 I
  -- Step 1: 𝒪 = U_L for L = ℂ^q × 0, s = n - q + 1, s + q - n = 1; it is open and dense.
  have step1 : IsOpen 𝒪 ∧ Dense 𝒪 := by
    have hsum : n ≤ (n + 1 - q) + q := by omega
    have hdiff : (n + 1 - q) + q - n = 1 := by omega
    have hg := Catlin.Cited.grassmannian.2.2.2.2.1 (Gr.stdPlane S.hq_le) hsum
    rw [hdiff] at hg
    exact ⟨hg.1, hg.2.1⟩
  -- Main implication from any Gram-convergent subsequence (Steps 2-6).
  have hFromSubseq :
      ∀ (U_seq : ℕ → (Cn d_K ≃ₗᵢ[ℂ] Cn d_K)) (C_G : ℝ) (k_G : ℕ) (φ : ℕ → ℕ)
        (U₀ : Cn d_K ≃ₗᵢ[ℂ] Cn d_K),
        (∀ k : ℕ, k_G ≤ k → ∀ α : Fin q → ℕ, midxAbs α ≤ S.N →
          ‖Cn.mk fun j => wirt α 0 (fun x => (Fw (w k) (g_hat k x) - U_seq k (Gw (w k) (g_hat k x))) j) 0‖ ≤
            C_G * (ρ k) ^ ((S.N : ℝ) - (midxAbs α : ℝ) + η / 2)) →
        StrictMono φ →
        Filter.Tendsto (fun k => (U_seq (φ k)).toLinearIsometry.toContinuousLinearMap)
          Filter.atTop (𝓝 U₀.toLinearIsometry.toContinuousLinearMap) →
        ∀ S_plane ∈ 𝒪, ((S.N + 1 : ℕ) : ℕ∞) ≤ idealMult (sliceIdealGr (I U₀) S_plane) := by
    intro U_seq C_G k_G φ U₀ hGram hφ_mono hU_lim S_plane hS_plane
    by_cases hN : 1 ≤ S.N
    · -- Step 2: Fix S ∈ 𝒪, linear forms ω₁,…,ω_{q-1} with S = {ω=0}, and ℓ nonzero on S ∩ (ℂ^q × 0);
      -- (ω, ℓ)|_{ℂ^q × 0} is an isomorphism; complete them to coordinates y with y₁ = ℓ.
      have step2 :
          ∃ (ωForms : Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ)) (ℓ : Cn n →ₗ[ℂ] ℂ) (y : Cn n ≃L[ℂ] Cn n),
            (∀ z ∈ S_plane.subspace, ∀ i : Fin (q - 1), ωForms i z = 0) ∧
            (∀ ℓ' : Cn n →ₗ[ℂ] ℂ, (∀ z ∈ S_plane.subspace, ℓ' z = 0) →
              ∃ c : Fin (q - 1) → ℂ, ∀ z : Cn n, ℓ' z = ∑ i : Fin (q - 1), c i * ωForms i z) ∧
            Function.Bijective
              (((WithLp.linearEquiv 2 ℂ (Fin q → ℂ)).symm.toLinearMap.comp
                (LinearMap.pi fun μ : Fin q =>
                  if hμ : μ.val < q - 1 then ωForms ⟨μ.val, hμ⟩ else ℓ)).domRestrict
                (Gr.stdPlane S.hq_le).subspace) ∧
            (∀ z : Cn n, (y z) ⟨0, S.n_pos⟩ = ℓ z) := by
        let L : Submodule ℂ (Cn n) := (Gr.stdPlane S.hq_le).subspace
        have hfin_Cn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
        have hfinQ : Module.finrank ℂ (Cn n ⧸ S_plane.subspace) = q - 1 := by
          have hadd := Submodule.finrank_quotient_add_finrank S_plane.subspace
          rw [S_plane.finrank_eq, hfin_Cn] at hadd
          have hq_le := S.hq_le
          have hq_pos := S.hq_pos
          omega
        let eQ : (Cn n ⧸ S_plane.subspace) ≃ₗ[ℂ] (Fin (q - 1) → ℂ) :=
          LinearEquiv.ofFinrankEq (Cn n ⧸ S_plane.subspace) (Fin (q - 1) → ℂ) (by simp [hfinQ])
        let ωForms : Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ) :=
          fun i => (LinearMap.proj i).comp (eQ.toLinearMap.comp S_plane.subspace.mkQ)
        have hω_van : ∀ z ∈ S_plane.subspace, ∀ i : Fin (q - 1), ωForms i z = 0 := by
          intro z hz i
          simp only [ωForms, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply,
            LinearMap.proj_apply]
          rw [(Submodule.Quotient.mk_eq_zero S_plane.subspace).mpr hz, map_zero, Pi.zero_apply]
        have hω_span : ∀ ℓ' : Cn n →ₗ[ℂ] ℂ, (∀ z ∈ S_plane.subspace, ℓ' z = 0) →
            ∃ c : Fin (q - 1) → ℂ, ∀ z : Cn n, ℓ' z = ∑ i : Fin (q - 1), c i * ωForms i z := by
          intro ℓ' hℓ'
          have hker : S_plane.subspace ≤ LinearMap.ker ℓ' := fun z hz => hℓ' z hz
          let ℓbar : (Cn n ⧸ S_plane.subspace) →ₗ[ℂ] ℂ := S_plane.subspace.liftQ ℓ' hker
          refine ⟨fun i => ℓbar (eQ.symm (Pi.single i 1)), fun z => ?_⟩
          have hv : eQ (S_plane.subspace.mkQ z) =
              ∑ i : Fin (q - 1), ωForms i z • Pi.single (i : Fin (q - 1)) (1 : ℂ) := by
            ext j
            simp [ωForms, Finset.sum_apply, Pi.single_apply]
          calc
            ℓ' z = ℓbar (S_plane.subspace.mkQ z) := rfl
            _ = ℓbar (eQ.symm (eQ (S_plane.subspace.mkQ z))) := by rw [eQ.symm_apply_apply]
            _ = ℓbar (eQ.symm (∑ i : Fin (q - 1), ωForms i z • Pi.single i (1 : ℂ))) := by rw [hv]
            _ = ∑ i : Fin (q - 1), ωForms i z * ℓbar (eQ.symm (Pi.single i 1)) := by
              simp [map_sum, map_smul, smul_eq_mul]
            _ = ∑ i : Fin (q - 1), ℓbar (eQ.symm (Pi.single i 1)) * ωForms i z := by
              refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hpos_inter : 0 < Module.finrank ℂ ↥(S_plane.subspace ⊓ L) := by
          change Module.finrank ℂ ↥(S_plane.subspace ⊓ L) = 1 at hS_plane
          rw [hS_plane]
          exact Nat.one_pos
        obtain ⟨v₀', hv₀'⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos_inter
        let v₀ : Cn n := v₀'.1
        have hv₀_ne : v₀ ≠ 0 := fun h => hv₀' (Subtype.ext h)
        have hnorm_sq_ne : ((‖v₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀_ne)
        let ℓ : Cn n →ₗ[ℂ] ℂ := (((‖v₀‖ ^ 2 : ℝ) : ℂ)⁻¹) • (innerSL ℂ v₀).toLinearMap
        have hℓ_v₀ : ℓ v₀ = 1 := by
          simp only [ℓ, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
            smul_eq_mul]
          rw [inner_self_eq_norm_sq_to_K]
          push_cast at hnorm_sq_ne ⊢
          exact inv_mul_cancel₀ hnorm_sq_ne
        let projForms : Cn n →ₗ[ℂ] Cn q :=
          (WithLp.linearEquiv 2 ℂ (Fin q → ℂ)).symm.toLinearMap.comp
            (LinearMap.pi fun μ : Fin q =>
              if hμ : μ.val < q - 1 then ωForms ⟨μ.val, hμ⟩ else ℓ)
        have hfinL : Module.finrank ℂ L = q := (Gr.stdPlane S.hq_le).finrank_eq
        have hfinCq : Module.finrank ℂ (Cn q) = q := by simp [Cn]
        have hproj_inj : Function.Injective (projForms.domRestrict L) := by
          rw [injective_iff_map_eq_zero]
          rintro ⟨z, hzL⟩ hz_eq
          apply Subtype.ext
          have hωz : ∀ i : Fin (q - 1), ωForms i z = 0 := by
            intro i
            have hi : (projForms z) ⟨i.val, by have := i.isLt; omega⟩ = 0 := by
              have h0 : (projForms.domRestrict L) ⟨z, hzL⟩ = 0 := hz_eq
              exact congrArg (fun u : Cn q => u ⟨i.val, by have := i.isLt; omega⟩) h0
            simpa [projForms, i.isLt] using hi
          have hzS : z ∈ S_plane.subspace := by
            have heqz : eQ (S_plane.subspace.mkQ z) = 0 := by
              ext i
              exact hωz i
            exact (Submodule.Quotient.mk_eq_zero S_plane.subspace).mp (eQ.map_eq_zero_iff.mp heqz)
          have hz_inter :
              (⟨z, ⟨hzS, hzL⟩⟩ : ↥(S_plane.subspace ⊓ L)) ∈
                Submodule.span ℂ ({v₀'} : Set ↥(S_plane.subspace ⊓ L)) := by
            have hspan_top :
                Submodule.span ℂ ({v₀'} : Set ↥(S_plane.subspace ⊓ L)) = ⊤ := by
              apply Submodule.eq_top_of_finrank_eq
              rw [finrank_span_singleton hv₀']
              exact hS_plane.symm
            rw [hspan_top]
            trivial
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz_inter
          have hzc : z = c • v₀ := (congrArg (fun x : ↥(S_plane.subspace ⊓ L) => (x : Cn n)) hc).symm
          have hℓz : ℓ z = 0 := by
            have hlast : (projForms z) ⟨q - 1, by have := S.hq_pos; omega⟩ = 0 := by
              have h0 : (projForms.domRestrict L) ⟨z, hzL⟩ = 0 := hz_eq
              exact congrArg (fun u : Cn q => u ⟨q - 1, by have := S.hq_pos; omega⟩) h0
            have hnlt : ¬ (q - 1 < q - 1) := lt_irrefl _
            simpa [projForms, hnlt] using hlast
          rw [hzc, map_smul, smul_eq_mul, hℓ_v₀, mul_one] at hℓz
          change z = 0
          rw [hzc, hℓz, zero_smul]
        have hproj_bij : Function.Bijective (projForms.domRestrict L) :=
          ⟨hproj_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (hfinL.trans hfinCq.symm)).mp hproj_inj⟩
        have hℓ_surj : LinearMap.range ℓ = ⊤ := by
          rw [eq_top_iff]
          intro c _
          exact ⟨c • v₀, by simp [map_smul, hℓ_v₀]⟩
        have hker_fin : Module.finrank ℂ (LinearMap.ker ℓ) = n - 1 := by
          have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
          rw [hℓ_surj, finrank_top, hfin_Cn] at hrk
          simp only [Module.finrank_self] at hrk
          have hn1 := S.one_le_n
          omega
        let eKer : LinearMap.ker ℓ ≃ₗ[ℂ] (Fin (n - 1) → ℂ) :=
          LinearEquiv.ofFinrankEq (LinearMap.ker ℓ) (Fin (n - 1) → ℂ) (by simp [hker_fin])
        have hsub_mem : ∀ z : Cn n, z - ℓ z • v₀ ∈ LinearMap.ker ℓ := by
          intro z
          simp [LinearMap.mem_ker, hℓ_v₀]
        let y_lin : Cn n ≃ₗ[ℂ] Cn n :=
          { toFun := fun z => Cn.mk fun i : Fin n =>
              if h0 : i.val = 0 then ℓ z else eKer ⟨z - ℓ z • v₀, hsub_mem z⟩ ⟨i.val - 1, by omega⟩
            map_add' := fun z₁ z₂ => by
              apply Cn.ext
              intro i
              by_cases h0 : i.val = 0
              · simp [h0]
              · have hsum : (⟨(z₁ + z₂) - ℓ (z₁ + z₂) • v₀, hsub_mem (z₁ + z₂)⟩ : LinearMap.ker ℓ) =
                    ⟨z₁ - ℓ z₁ • v₀, hsub_mem z₁⟩ + ⟨z₂ - ℓ z₂ • v₀, hsub_mem z₂⟩ := by
                  apply Subtype.ext
                  simp [map_add, add_smul]
                  abel
                simp only [PiLp.add_apply, h0, ↓reduceDIte]
                rw [hsum, map_add, Pi.add_apply]
            map_smul' := fun c z => by
              apply Cn.ext
              intro i
              by_cases h0 : i.val = 0
              · simp [h0]
              · have hsm : (⟨c • z - ℓ (c • z) • v₀, hsub_mem (c • z)⟩ : LinearMap.ker ℓ) =
                    c • ⟨z - ℓ z • v₀, hsub_mem z⟩ := by
                  apply Subtype.ext
                  simp [map_smul, smul_sub, smul_smul]
                simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, h0, ↓reduceDIte]
                rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul]
            invFun := fun u =>
              u ⟨0, S.n_pos⟩ • v₀ +
                (eKer.symm (fun j : Fin (n - 1) => u ⟨j.val + 1, by omega⟩) : Cn n)
            left_inv := fun z => by
              have hfun : (fun j : Fin (n - 1) =>
                  if h0 : (j.val + 1 : ℕ) = 0 then ℓ z
                  else eKer ⟨z - ℓ z • v₀, hsub_mem z⟩ ⟨(j.val + 1) - 1, by omega⟩) =
                  eKer ⟨z - ℓ z • v₀, hsub_mem z⟩ := by
                ext j
                simp
              dsimp only
              simp only [↓reduceDIte]
              rw [hfun, eKer.symm_apply_apply]
              simp
            right_inv := fun u => by
              apply Cn.ext
              intro i
              let k_vec : LinearMap.ker ℓ :=
                eKer.symm (fun j : Fin (n - 1) => u ⟨j.val + 1, by omega⟩)
              have hkℓ : ℓ (k_vec : Cn n) = 0 := k_vec.2
              have hℓ_inv : ℓ (u ⟨0, S.n_pos⟩ • v₀ + (k_vec : Cn n)) = u ⟨0, S.n_pos⟩ := by
                simp [map_add, map_smul, hℓ_v₀, hkℓ]
              have hsub_inv : (⟨(u ⟨0, S.n_pos⟩ • v₀ + (k_vec : Cn n)) -
                    ℓ (u ⟨0, S.n_pos⟩ • v₀ + (k_vec : Cn n)) • v₀,
                  hsub_mem _⟩ : LinearMap.ker ℓ) = k_vec := by
                apply Subtype.ext
                simp [hℓ_inv]
              by_cases h0 : i.val = 0
              · have hi0 : i = ⟨0, S.n_pos⟩ := Fin.ext h0
                simp only [h0, ↓reduceDIte]
                change ℓ (u ⟨0, S.n_pos⟩ • v₀ + (k_vec : Cn n)) = u i
                rw [hℓ_inv, hi0]
              · have hi1 : (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i := by
                  apply Fin.ext
                  dsimp
                  omega
                simp only [h0, ↓reduceDIte]
                change (eKer ⟨(u ⟨0, S.n_pos⟩ • v₀ + (k_vec : Cn n)) -
                    ℓ (u ⟨0, S.n_pos⟩ • v₀ + (k_vec : Cn n)) • v₀, hsub_mem _⟩)
                    ⟨i.val - 1, by omega⟩ = u i
                rw [hsub_inv]
                simp only [k_vec, eKer.apply_symm_apply, hi1] }
        let y : Cn n ≃L[ℂ] Cn n := y_lin.toContinuousLinearEquiv
        refine ⟨ωForms, ℓ, y, hω_van, hω_span, hproj_bij, fun z => ?_⟩
        change (y_lin z) ⟨0, S.n_pos⟩ = ℓ z
        simp [y_lin]
      obtain ⟨ωForms, ℓ, y, hω_van, hω_span, hproj, hy0⟩ := step2
      -- Step 3: Slice curve γ_k and Γ_k = g_hat_k ∘ γ_k along reindexed subsequence ψ k = φ (k + k₀).
      have step3 :
          ∃ (c_S : ℝ) (k₀ : ℕ) (C_slice : ℕ → ℝ) (γ' : ℕ → ℂ → Cn q),
            0 < c_S ∧
            k_G ≤ k₀ ∧
            (∀ k : ℕ, w (φ (k + k₀)) ∈ Metric.closedBall (0 : Cn n) ρ_D) ∧
            (∀ k : ℕ,
              let ψk := φ (k + k₀)
              let Γk := g_hat ψk ∘ γ' k
              DifferentiableOn ℂ (γ' k) (disc (c_S * ρ ψk)) ∧
              Set.MapsTo (γ' k) (disc (c_S * ρ ψk)) (Metric.ball (0 : Cn q) (ρ ψk)) ∧
              γ' k 0 = 0 ∧
              (∀ t ∈ disc (c_S * ρ ψk), ∀ i : Fin (q - 1), ωForms i (Γk t - w ψk) = 0) ∧
              (∀ t ∈ disc (c_S * ρ ψk), ℓ (Γk t - w ψk) = t) ∧
              (∀ j : ℕ, 1 ≤ j → ‖iteratedDeriv j (γ' k) 0‖ ≤ C_slice j * (ρ ψk) ^ (1 - (j : ℤ))) ∧
              (∀ t ∈ disc (c_S * ρ ψk), ‖Γk t - w ψk‖ ≤ 3 * S.C₀ * ρ ψk)) := by
        have hholo : ∀ k : ℕ, DifferentiableOn ℂ (g_hat k) (Metric.ball (0 : Cn q) (ρ k)) := by
          intro k
          obtain ⟨p, hp, hg_eq⟩ := hg_poly k
          have hp_diff : Differentiable ℂ (fun x : Cn q => Cn.mk fun i => Poly.toFn (p i) x) :=
            fun x => differentiableAt_complex_cn_iff.mpr fun i => (hp i).1.differentiable_toFn x
          exact hp_diff.differentiableOn.congr hg_eq
        obtain ⟨c_S, k_S, C_slice, hc_S, hslice⟩ :=
          sliceCurve S.hq_pos S.hq_le hρ_pos hρ_lim w hB_inf hholo (fun k => (hR1 k).1) hR5 hR2
            ωForms ℓ hproj
        have hw_ev : ∀ᶠ k : ℕ in Filter.atTop, w k ∈ Metric.closedBall (0 : Cn n) ρ_D :=
          hw_lim.eventually (Metric.closedBall_mem_nhds 0 hDecomp.1)
        obtain ⟨k_D, hk_D⟩ := Filter.eventually_atTop.mp hw_ev
        let k₀ : ℕ := max (max k_G k_S) k_D
        have hkG_le : k_G ≤ k₀ := le_trans (le_max_left _ _) (le_max_left _ _)
        have hkS_le : k_S ≤ k₀ := le_trans (le_max_right _ _) (le_max_left _ _)
        have hkD_le : k_D ≤ k₀ := le_max_right _ _
        have hγ_exists : ∀ k : ℕ,
            let ψk := φ (k + k₀)
            ∃ γ : ℂ → Cn q,
              let Γ := g_hat ψk ∘ γ
              DifferentiableOn ℂ γ (disc (c_S * ρ ψk)) ∧
              Set.MapsTo γ (disc (c_S * ρ ψk)) (Metric.ball (0 : Cn q) (ρ ψk)) ∧
              γ 0 = 0 ∧
              (∀ t ∈ disc (c_S * ρ ψk), ∀ i : Fin (q - 1), ωForms i (g_hat ψk (γ t) - w ψk) = 0) ∧
              (∀ t ∈ disc (c_S * ρ ψk), ℓ (g_hat ψk (γ t) - w ψk) = t) ∧
              (∀ j : ℕ, 1 ≤ j → ‖iteratedDeriv j γ 0‖ ≤ C_slice j * (ρ ψk) ^ (1 - (j : ℤ))) ∧
              (∀ t ∈ disc (c_S * ρ ψk), ‖Γ t - w ψk‖ ≤ 3 * S.C₀ * ρ ψk) := by
          intro k
          have hkS_ψ : k_S ≤ φ (k + k₀) :=
            hkS_le.trans (le_trans (Nat.le_add_left k₀ k) (hφ_mono.id_le (k + k₀)))
          exact hslice (φ (k + k₀)) hkS_ψ
        refine ⟨c_S, k₀, C_slice, fun k => Classical.choose (hγ_exists k), hc_S, hkG_le, ?_, fun k => ?_⟩
        · intro k
          have hkD_ψ : k_D ≤ φ (k + k₀) :=
            hkD_le.trans (le_trans (Nat.le_add_left k₀ k) (hφ_mono.id_le (k + k₀)))
          exact hk_D _ hkD_ψ
        · exact Classical.choose_spec (hγ_exists k)
      obtain ⟨c_S, k₀, C_slice, γ', hc_S, hk₀_G, hw_ball, hγ'⟩ := step3
      let ψ : ℕ → ℕ := fun k => φ (k + k₀)
      have hshift_mono : StrictMono (fun k : ℕ => k + k₀) := fun _ _ hab => Nat.add_lt_add_right hab k₀
      let s : ℕ := (d_K + 1) + (q - 1)
      -- Step 4: Construct f_{k,l} and f_{0,l} of degree ≤ 2K vanishing at w_k with coeff convergence.
      have step4 :
          ∃ (fk : ℕ → Fin s → Poly (Fin n)) (f₀ : Fin s → Poly (Fin n)),
            (∀ (k : ℕ) (l : Fin s), Poly.IsHolomorphic (fk k l) ∧ (fk k l).totalDegree ≤ 2 * S.K) ∧
            (∀ l : Fin s, Poly.IsHolomorphic (f₀ l) ∧ (f₀ l).totalDegree ≤ 2 * S.K) ∧
            (∀ (l : Fin s) (α β : Fin n → ℕ),
              Filter.Tendsto (fun k => Poly.zcoeff (fk k l) α β) Filter.atTop
                (𝓝 (Poly.zcoeff (f₀ l) α β))) ∧
            (∀ (k : ℕ) (l : Fin s), Poly.toFn (fk k l) (w (ψ k)) = 0) ∧
            (∀ (k : ℕ) (j : Fin d_K) (z : Cn n),
              Poly.toFn (fk k (Fin.castAdd (q - 1) (Fin.castAdd 1 j))) z =
                Fw (w (ψ k)) z j - (U_seq (ψ k) (Gw (w (ψ k)) z)) j) ∧
            (∀ (k : ℕ) (z : Cn n),
              Poly.toFn (fk k (Fin.castAdd (q - 1) (Fin.natAdd d_K 0))) z =
                Poly.toFn (h (w (ψ k))) z) ∧
            (∀ (k : ℕ) (i : Fin (q - 1)) (z : Cn n),
              Poly.toFn (fk k (Fin.natAdd (d_K + 1) i)) z = ωForms i (z - w (ψ k))) ∧
            sliceIdealGr (I U₀) S_plane ≤
              Ideal.span {g : HoloGerm n |
                ∃ l : Fin s, (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(Poly.toFn (f₀ l))} := by
        let fk_head : ℕ → Fin (d_K + 1) → Poly (Fin n) := fun k =>
          Fin.addCases (fun j => diffGramPoly (U_seq (ψ k)) (F (w (ψ k))) (G (w (ψ k))) j)
            (fun _ => h (w (ψ k)))
        let f₀_head : Fin (d_K + 1) → Poly (Fin n) :=
          Fin.addCases (fun j => diffGramPoly U₀ (F 0) (G 0) j) (fun _ => h 0)
        let fk : ℕ → Fin s → Poly (Fin n) := fun k =>
          Fin.addCases (fk_head k) (fun i => shiftedLinearPoly (ωForms i) (w (ψ k)))
        let f₀ : Fin s → Poly (Fin n) :=
          Fin.addCases f₀_head (fun i => linearPoly (ωForms i))
        have h0D : (0 : Cn n) ∈ Metric.closedBall (0 : Cn n) ρ_D :=
          Metric.mem_closedBall_self hDecomp.1.le
        have h1_le_2K : 1 ≤ 2 * S.K := by have := S.one_le_K; omega
        have h2K1_le_2K : 2 * S.K - 1 ≤ 2 * S.K := Nat.sub_le _ _
        have hfk_hd : ∀ (k : ℕ) (l : Fin s),
            Poly.IsHolomorphic (fk k l) ∧ (fk k l).totalDegree ≤ 2 * S.K := by
          intro k l
          have hdec := hDecomp.2.2.1 (w (ψ k)) (hw_ball k)
          refine Fin.addCases (fun l₁ => ?_) (fun i => ?_) l
          · refine Fin.addCases (fun j => ?_) (fun _ => ?_) l₁
            · simp only [fk, fk_head, Fin.addCases_left]
              exact ⟨isHolomorphic_diffGramPoly (U_seq (ψ k))
                (fun m => (hdec.2.2.1 m).1) (fun m => (hdec.2.2.2.1 m).1) j,
                (totalDegree_diffGramPoly_le (U_seq (ψ k))
                  (fun m => (hdec.2.2.1 m).2) (fun m => (hdec.2.2.2.1 m).2) j).trans h2K1_le_2K⟩
            · simp only [fk, fk_head, Fin.addCases_left, Fin.addCases_right]
              exact ⟨hdec.1, hdec.2.1⟩
          · simp only [fk, Fin.addCases_right]
            exact ⟨isHolomorphic_shiftedLinearPoly (ωForms i) (w (ψ k)),
              (totalDegree_shiftedLinearPoly_le (ωForms i) (w (ψ k))).trans h1_le_2K⟩
        have hf₀_hd : ∀ l : Fin s,
            Poly.IsHolomorphic (f₀ l) ∧ (f₀ l).totalDegree ≤ 2 * S.K := by
          intro l
          have hdec := hDecomp.2.2.1 0 h0D
          refine Fin.addCases (fun l₁ => ?_) (fun i => ?_) l
          · refine Fin.addCases (fun j => ?_) (fun _ => ?_) l₁
            · simp only [f₀, f₀_head, Fin.addCases_left]
              exact ⟨isHolomorphic_diffGramPoly U₀
                (fun m => (hdec.2.2.1 m).1) (fun m => (hdec.2.2.2.1 m).1) j,
                (totalDegree_diffGramPoly_le U₀
                  (fun m => (hdec.2.2.1 m).2) (fun m => (hdec.2.2.2.1 m).2) j).trans h2K1_le_2K⟩
            · simp only [f₀, f₀_head, Fin.addCases_left, Fin.addCases_right]
              exact ⟨hdec.1, hdec.2.1⟩
          · simp only [f₀, Fin.addCases_right]
            exact ⟨isHolomorphic_linearPoly (ωForms i),
              (totalDegree_linearPoly_le (ωForms i)).trans h1_le_2K⟩
        have hψ_top : Filter.Tendsto ψ Filter.atTop Filter.atTop :=
          (hφ_mono.comp hshift_mono).tendsto_atTop
        have hw'_lim : Filter.Tendsto (fun k => w (ψ k)) Filter.atTop (𝓝 (0 : Cn n)) :=
          hw_lim.comp hψ_top
        have h0_nhds : Metric.closedBall (0 : Cn n) ρ_D ∈ 𝓝 (0 : Cn n) :=
          Metric.closedBall_mem_nhds 0 hDecomp.1
        have hU'_lim : Filter.Tendsto
            (fun k => clmMatrix (U_seq (ψ k)).toLinearIsometry.toContinuousLinearMap)
            Filter.atTop (𝓝 (clmMatrix U₀.toLinearIsometry.toContinuousLinearMap)) :=
          Catlin.Cited.compactnessNorms_clmMatrix_tendsto
            (hU_lim.comp (Filter.tendsto_add_atTop_nat k₀))
        have hcoeff_lim : ∀ (l : Fin s) (α β : Fin n → ℕ),
            Filter.Tendsto (fun k => Poly.zcoeff (fk k l) α β) Filter.atTop
              (𝓝 (Poly.zcoeff (f₀ l) α β)) := by
          intro l α β
          refine Fin.addCases (fun l₁ => ?_) (fun i => ?_) l
          · refine Fin.addCases (fun j => ?_) (fun _ => ?_) l₁
            · simp only [fk, fk_head, f₀, f₀_head, Fin.addCases_left, zcoeff_diffGramPoly]
              have hF_lim : Filter.Tendsto (fun k => Poly.zcoeff (F (w (ψ k)) j) α β) Filter.atTop
                  (𝓝 (Poly.zcoeff (F 0 j) α β)) :=
                ((hDecomp.2.2.2.2.1 j α β).continuousAt h0_nhds).tendsto.comp hw'_lim
              have hG_lim : ∀ m : Fin d_K,
                  Filter.Tendsto (fun k => Poly.zcoeff (G (w (ψ k)) m) α β) Filter.atTop
                    (𝓝 (Poly.zcoeff (G 0 m) α β)) := fun m =>
                ((hDecomp.2.2.2.2.2 m α β).continuousAt h0_nhds).tendsto.comp hw'_lim
              have hU_entry : ∀ m : Fin d_K,
                  Filter.Tendsto
                    (fun k => clmMatrix (U_seq (ψ k)).toLinearIsometry.toContinuousLinearMap j m)
                    Filter.atTop
                    (𝓝 (clmMatrix U₀.toLinearIsometry.toContinuousLinearMap j m)) := fun m =>
                (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hU'_lim j) m)
              exact hF_lim.sub (tendsto_finsetSum Finset.univ fun m _ =>
                (hU_entry m).mul (hG_lim m))
            · simp only [fk, fk_head, f₀, f₀_head, Fin.addCases_left, Fin.addCases_right]
              exact ((hDecomp.2.2.2.1 α β).continuousAt h0_nhds).tendsto.comp hw'_lim
          · simp only [fk, f₀, Fin.addCases_right, shiftedLinearPoly, Poly.zcoeff_sub]
            have hω_cont : Continuous (ωForms i) := (ωForms i).continuous_of_finiteDimensional
            have hω_at0 : Filter.Tendsto (fun z : Cn n => ωForms i z) (𝓝 (0 : Cn n)) (𝓝 (0 : ℂ)) := by
              have h := (hω_cont.continuousAt (x := (0 : Cn n))).tendsto
              rw [map_zero] at h
              exact h
            have hω_lim : Filter.Tendsto (fun k => ωForms i (w (ψ k))) Filter.atTop (𝓝 (0 : ℂ)) :=
              hω_at0.comp hw'_lim
            have hc_lim : Filter.Tendsto
                (fun k => Poly.zcoeff (MvPolynomial.C (ωForms i (w (ψ k))) : Poly (Fin n)) α β)
                Filter.atTop (𝓝 (0 : ℂ)) := by
              simp only [Poly.zcoeff_C]
              split_ifs
              · exact hω_lim
              · exact tendsto_const_nhds
            have hsub := (tendsto_const_nhds (x := Poly.zcoeff (linearPoly (ωForms i)) α β)).sub hc_lim
            rw [sub_zero] at hsub
            exact hsub
        have hfk_vanish : ∀ (k : ℕ) (l : Fin s), Poly.toFn (fk k l) (w (ψ k)) = 0 := by
          intro k l
          have hdec := hDecomp.2.2.1 (w (ψ k)) (hw_ball k)
          refine Fin.addCases (fun l₁ => ?_) (fun i => ?_) l
          · refine Fin.addCases (fun j => ?_) (fun _ => ?_) l₁
            · simp only [fk, fk_head, Fin.addCases_left]
              rw [toFn_diffGramPoly]
              have hF0 : Poly.toFn (F (w (ψ k)) j) (w (ψ k)) = 0 :=
                congrArg (fun v : Cn d_K => v j) hdec.2.2.2.2.2.2.2.1
              have hG0 : (Cn.mk fun m => Poly.toFn (G (w (ψ k)) m) (w (ψ k))) = 0 :=
                hdec.2.2.2.2.2.2.2.2.1
              rw [hF0, hG0, map_zero]
              simp
            · simp only [fk, fk_head, Fin.addCases_left, Fin.addCases_right]
              exact hdec.2.2.2.2.2.2.1
          · simp only [fk, Fin.addCases_right]
            rw [toFn_shiftedLinearPoly, sub_self, map_zero]
        have hI_le : sliceIdealGr (I U₀) S_plane ≤
            Ideal.span {g : HoloGerm n |
              ∃ l : Fin s, (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(Poly.toFn (f₀ l))} := by
          let J₀ : Ideal (HoloGerm n) :=
            Ideal.span {g : HoloGerm n |
              ∃ l : Fin s, (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(Poly.toFn (f₀ l))}
          change I U₀ ⊔ Ideal.span (vanishingLinearForms S_plane.subspace) ≤ J₀
          refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
          · rintro g (hg | ⟨j, hj⟩)
            · refine Ideal.subset_span ⟨Fin.castAdd (q - 1) (Fin.natAdd d_K (0 : Fin 1)), ?_⟩
              simpa [f₀, f₀_head] using hg
            · refine Ideal.subset_span ⟨Fin.castAdd (q - 1) (Fin.castAdd 1 j), ?_⟩
              rw [hj]
              simp only [f₀, f₀_head, Fin.addCases_left]
              congr 1
              funext z
              exact (toFn_diffGramPoly U₀ (F 0) (G 0) j z).symm
          · rintro g ⟨ℓ', hℓ', rfl⟩
            obtain ⟨c, hc⟩ := hω_span ℓ' hℓ'
            have hg_mem : ∀ i : Fin (q - 1), HoloGerm.ofLinear (ωForms i) ∈ J₀ := by
              intro i
              refine Ideal.subset_span ⟨Fin.natAdd (d_K + 1) i, ?_⟩
              simp only [f₀, Fin.addCases_right]
              change (↑(fun z : Cn n => ωForms i z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
                ↑(Poly.toFn (linearPoly (ωForms i)))
              exact congrArg (fun φ : Cn n → ℂ => (↑φ : Filter.Germ (𝓝 (0 : Cn n)) ℂ))
                (funext fun z => (toFn_linearPoly (ωForms i) z).symm)
            have hsum_eq : HoloGerm.ofLinear ℓ' =
                ∑ i : Fin (q - 1), algebraMap ℂ (HoloGerm n) (c i) * HoloGerm.ofLinear (ωForms i) := by
              apply Subtype.ext
              rw [AddSubmonoidClass.coe_finsetSum]
              have hcoe : ∀ (T : Finset (Fin (q - 1))),
                  (∑ i ∈ T, ((algebraMap ℂ (HoloGerm n) (c i) * HoloGerm.ofLinear (ωForms i) :
                    HoloGerm n) : Filter.Germ (𝓝 (0 : Cn n)) ℂ)) =
                  ↑(fun z : Cn n => ∑ i ∈ T, c i * ωForms i z) := by
                intro T
                classical
                induction T using Finset.induction_on with
                | empty =>
                  simp only [Finset.sum_empty]
                  rfl
                | insert a T ha ih =>
                  rw [Finset.sum_insert ha, ih]
                  have hmul : ((algebraMap ℂ (HoloGerm n) (c a) * HoloGerm.ofLinear (ωForms a) :
                      HoloGerm n) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
                      ↑(fun z : Cn n => c a * ωForms a z) := rfl
                  rw [hmul]
                  have hsum_ins : (fun z : Cn n => ∑ i ∈ insert a T, c i * ωForms i z) =
                      fun z => c a * ωForms a z + ∑ i ∈ T, c i * ωForms i z := by
                    funext z
                    exact Finset.sum_insert ha
                  rw [hsum_ins]
                  rfl
              rw [hcoe Finset.univ]
              change (↑(fun z : Cn n => ℓ' z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
                ↑(fun z : Cn n => ∑ i : Fin (q - 1), c i * ωForms i z)
              exact congrArg (fun φ : Cn n → ℂ => (↑φ : Filter.Germ (𝓝 (0 : Cn n)) ℂ))
                (funext hc)
            rw [hsum_eq]
            exact J₀.sum_mem fun i _ => J₀.mul_mem_left _ (hg_mem i)
        refine ⟨fk, f₀, hfk_hd, hf₀_hd, hcoeff_lim, hfk_vanish, ?_, ?_, ?_, hI_le⟩
        · intro k j z
          simp only [fk, fk_head, Fin.addCases_left]
          exact toFn_diffGramPoly (U_seq (ψ k)) (F (w (ψ k))) (G (w (ψ k))) j z
        · intro k z
          simp only [fk, fk_head, Fin.addCases_left, Fin.addCases_right]
        · intro k i z
          simp only [fk, Fin.addCases_right]
          exact toFn_shiftedLinearPoly (ωForms i) (w (ψ k)) z
      obtain ⟨fk, f₀, hfk, hf₀, hcoeff_lim, hfk_vanish, hfk_gram, hfk_h, hfk_ω, hI_le⟩ := step4
      -- Step 5: Curve jet bounds for all three groups of f_{k,l}.
      have step5 :
          ∃ C_f : ℝ,
            ∀ (k : ℕ) (l : Fin s) (j : ℕ), 1 ≤ j → j ≤ S.N →
              ‖iteratedDeriv j (fun t => Poly.toFn (fk k l) (g_hat (ψ k) (γ' k t))) 0‖ ≤
                C_f * (ρ (ψ k)) ^ ((S.N : ℝ) - (j : ℝ) + η / 2) := by
        let C_fin : Fin S.N → ℝ := fun j => C_slice (j.val + 1)
        obtain ⟨C'_1, hchain1⟩ := chain q S.N C_G C_fin
        obtain ⟨C'_2, hchain2⟩ := chain q S.N 0 C_fin
        let C_f : ℝ := max (max C'_1 C'_2) 1
        have hC_f_nn : 0 ≤ C_f := le_trans zero_le_one (le_max_right _ _)
        refine ⟨C_f, fun k l j hj1 hjN => ?_⟩
        have hg_holo : DifferentiableOn ℂ (g_hat (ψ k)) (Metric.ball (0 : Cn q) (ρ (ψ k))) := by
          obtain ⟨p, hp, hg_eq⟩ := hg_poly (ψ k)
          have hp_diff : Differentiable ℂ (fun x : Cn q => Cn.mk fun i => Poly.toFn (p i) x) :=
            fun x => differentiableAt_complex_cn_iff.mpr fun i => (hp i).1.differentiable_toFn x
          exact hp_diff.differentiableOn.congr hg_eq
        have hdec := hDecomp.2.2.1 (w (ψ k)) (hw_ball k)
        obtain ⟨hγ_diff, hγ_maps, hγ_0, hΓ_ω, _, hγ_deriv, _⟩ := hγ' k
        have hγ_deriv_fin : ∀ r : Fin S.N,
            ‖iteratedDeriv (r.val + 1) (γ' k) 0‖ ≤
              C_fin r * (ρ (ψ k)) ^ (1 - ((r.val + 1 : ℕ) : ℤ)) :=
          fun r => hγ_deriv (r.val + 1) (Nat.succ_pos r.val)
        have h0_disc : (0 : ℂ) ∈ disc (c_S * ρ (ψ k)) :=
          Metric.mem_ball_self (mul_pos hc_S (hρ_pos (ψ k)))
        let rIdx : Fin S.N := ⟨j - 1, by omega⟩
        have hrIdx_val : rIdx.val + 1 = j := by dsimp [rIdx]; omega
        refine Fin.addCases (fun l₁ => ?_) (fun i => ?_) l
        · refine Fin.addCases (fun m => ?_) (fun idx1 => ?_) l₁
          · let H₁ : Cn q → Cn d_K :=
              fun x => Fw (w (ψ k)) (g_hat (ψ k) x) - U_seq (ψ k) (Gw (w (ψ k)) (g_hat (ψ k) x))
            have hFw_diff : Differentiable ℂ (Fw (w (ψ k))) := fun z =>
              differentiableAt_complex_cn_iff.mpr fun a => (hdec.2.2.1 a).1.differentiable_toFn z
            have hGw_diff : Differentiable ℂ (Gw (w (ψ k))) := fun z =>
              differentiableAt_complex_cn_iff.mpr fun a => (hdec.2.2.2.1 a).1.differentiable_toFn z
            have hH₁_diff : DifferentiableOn ℂ H₁ (Metric.ball (0 : Cn q) (ρ (ψ k))) :=
              (hFw_diff.differentiableOn.comp hg_holo (Set.mapsTo_univ _ _)).sub
                (((U_seq (ψ k)).toLinearIsometry.toContinuousLinearMap.differentiable.differentiableOn).comp
                  (hGw_diff.differentiableOn.comp hg_holo (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _))
            have hH₁_0 : H₁ 0 = 0 := by
              have hFw0 : Fw (w (ψ k)) (w (ψ k)) = 0 := hdec.2.2.2.2.2.2.2.1
              have hGw0 : Gw (w (ψ k)) (w (ψ k)) = 0 := hdec.2.2.2.2.2.2.2.2.1
              simp only [H₁, (hR1 (ψ k)).1]
              rw [hFw0, hGw0, map_zero, sub_zero]
            have hH₁_jet : ∀ α : Fin q → ℕ, midxAbs α ≤ S.N →
                ‖Cn.mk fun a => wirt α 0 (fun x => H₁ x a) 0‖ ≤
                  C_G * (ρ (ψ k)) ^ ((S.N : ℝ) - (midxAbs α : ℝ) + η / 2) := by
              intro α hα
              have hψk_ge : k_G ≤ ψ k :=
                hk₀_G.trans (le_trans (Nat.le_add_left k₀ k) (hφ_mono.id_le (k + k₀)))
              exact hGram (ψ k) hψk_ge α hα
            have hch := hchain1 (η / 2) (hρ_pos (ψ k)) hc_S H₁ (γ' k) hH₁_diff hH₁_0 hH₁_jet
              hγ_diff hγ_maps hγ_0 hγ_deriv_fin rIdx
            rw [hrIdx_val] at hch
            have hcomp_diff : DifferentiableOn ℂ (H₁ ∘ γ' k) (disc (c_S * ρ (ψ k))) :=
              hH₁_diff.comp hγ_diff hγ_maps
            have hfun_eq : (fun t => Poly.toFn (fk k (Fin.castAdd (q - 1) (Fin.castAdd 1 m)))
                (g_hat (ψ k) (γ' k t))) = fun t => (H₁ ∘ γ' k) t m := by
              funext t
              exact hfk_gram k m (g_hat (ψ k) (γ' k t))
            rw [hfun_eq, ← iteratedDeriv_cn_apply (isOpen_disc _) j m hcomp_diff 0 h0_disc]
            have hcoord : ‖(iteratedDeriv j (H₁ ∘ γ' k) 0) m‖ ≤ ‖iteratedDeriv j (H₁ ∘ γ' k) 0‖ :=
              PiLp.norm_apply_le _ m
            exact (hcoord.trans hch).trans
              (mul_le_mul_of_nonneg_right
                ((le_max_left C'_1 C'_2).trans (le_max_left _ _))
                (Real.rpow_nonneg (hρ_pos (ψ k)).le _))
          · have hidx0 : idx1 = 0 := Subsingleton.elim idx1 0
            subst hidx0
            let H₂ : Cn q → Cn 1 :=
              fun x => Cn.mk fun _ => Poly.toFn (h (w (ψ k))) (g_hat (ψ k) x)
            have hh_diff : Differentiable ℂ (Poly.toFn (h (w (ψ k)))) :=
              hdec.1.differentiable_toFn
            have hh_comp : DifferentiableOn ℂ (fun x => Poly.toFn (h (w (ψ k))) (g_hat (ψ k) x))
                (Metric.ball (0 : Cn q) (ρ (ψ k))) :=
              hh_diff.differentiableOn.comp hg_holo (Set.mapsTo_univ _ _)
            have hH₂_diff : DifferentiableOn ℂ H₂ (Metric.ball (0 : Cn q) (ρ (ψ k))) := by
              intro x hx
              refine (differentiableAt_complex_cn_iff.mpr fun _ => ?_).differentiableWithinAt
              exact (hh_comp x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
            have hH₂_0 : H₂ 0 = 0 := by
              apply Cn.ext
              intro _
              simp only [H₂, (hR1 (ψ k)).1, hdec.2.2.2.2.2.2.1, PiLp.zero_apply]
            have hH₂_jet : ∀ α : Fin q → ℕ, midxAbs α ≤ S.N →
                ‖Cn.mk fun a => wirt α 0 (fun x => H₂ x a) 0‖ ≤
                  0 * (ρ (ψ k)) ^ ((S.N : ℝ) - (midxAbs α : ℝ) + η / 2) := by
              intro α hα
              have h0 : wirt α 0 (fun x => Poly.toFn (h (w (ψ k))) (g_hat (ψ k) x)) 0 = 0 :=
                hR4 (ψ k) α (by omega)
              have hvec : (Cn.mk fun a : Fin 1 => wirt α 0 (fun x => H₂ x a) 0) = 0 := by
                apply Cn.ext
                intro _
                simpa [H₂] using h0
              rw [hvec, norm_zero, zero_mul]
            have hch := hchain2 (η / 2) (hρ_pos (ψ k)) hc_S H₂ (γ' k) hH₂_diff hH₂_0 hH₂_jet
              hγ_diff hγ_maps hγ_0 hγ_deriv_fin rIdx
            rw [hrIdx_val] at hch
            have hcomp_diff : DifferentiableOn ℂ (H₂ ∘ γ' k) (disc (c_S * ρ (ψ k))) :=
              hH₂_diff.comp hγ_diff hγ_maps
            have hfun_eq : (fun t => Poly.toFn (fk k (Fin.castAdd (q - 1) (Fin.natAdd d_K 0)))
                (g_hat (ψ k) (γ' k t))) = fun t => (H₂ ∘ γ' k) t 0 := by
              funext t
              exact hfk_h k (g_hat (ψ k) (γ' k t))
            rw [hfun_eq, ← iteratedDeriv_cn_apply (isOpen_disc _) j 0 hcomp_diff 0 h0_disc]
            have hcoord : ‖(iteratedDeriv j (H₂ ∘ γ' k) 0) 0‖ ≤ ‖iteratedDeriv j (H₂ ∘ γ' k) 0‖ :=
              PiLp.norm_apply_le _ 0
            exact (hcoord.trans hch).trans
              (mul_le_mul_of_nonneg_right
                ((le_max_right C'_1 C'_2).trans (le_max_left _ _))
                (Real.rpow_nonneg (hρ_pos (ψ k)).le _))
        · have hev : (fun t => Poly.toFn (fk k (Fin.natAdd (d_K + 1) i))
              (g_hat (ψ k) (γ' k t))) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
            filter_upwards [(isOpen_disc _).mem_nhds h0_disc] with t ht
            rw [hfk_ω k i (g_hat (ψ k) (γ' k t))]
            exact hΓ_ω t ht i
          rw [hev.iteratedDeriv_eq j, iteratedDeriv_zero_fun j 0, norm_zero]
          exact mul_nonneg hC_f_nn (Real.rpow_nonneg (hρ_pos (ψ k)).le _)
      obtain ⟨C_f, hfk_jet⟩ := step5
      -- Step 6: Apply Proposition curveJets with θ' = η / 2.
      have step6 : ((S.N + 1 : ℕ) : ℕ∞) ≤ idealMult (sliceIdealGr (I U₀) S_plane) := by
        have hη2 : 0 < η / 2 := by dsimp [η]; linarith [S.η₀_pos]
        have hρ'_lim : Filter.Tendsto (fun k => ρ (ψ k)) Filter.atTop (𝓝 (0 : ℝ)) :=
          hρ_lim.comp ((hφ_mono.comp hshift_mono).tendsto_atTop)
        have hw'_lim : Filter.Tendsto (fun k => w (ψ k)) Filter.atTop (𝓝 (0 : Cn n)) :=
          hw_lim.comp ((hφ_mono.comp hshift_mono).tendsto_atTop)
        have hΓ_holo : ∀ k : ℕ,
            DifferentiableOn ℂ (fun t => g_hat (ψ k) (γ' k t)) (disc (c_S * ρ (ψ k))) := by
          intro k
          obtain ⟨p, hp, hg_eq⟩ := hg_poly (ψ k)
          have hp_diff : Differentiable ℂ (fun x : Cn q => Cn.mk fun i => Poly.toFn (p i) x) :=
            fun x => differentiableAt_complex_cn_iff.mpr fun i => (hp i).1.differentiable_toFn x
          have hg_diff := hp_diff.differentiableOn.congr hg_eq
          exact hg_diff.comp (hγ' k).1 (hγ' k).2.1
        have hΓ_zero : ∀ k : ℕ, g_hat (ψ k) (γ' k 0) = w (ψ k) := by
          intro k
          rw [(hγ' k).2.2.1, (hR1 (ψ k)).1]
        have hΓ_y1 : ∀ k : ℕ, ∀ t ∈ disc (c_S * ρ (ψ k)),
            (y (g_hat (ψ k) (γ' k t) - w (ψ k))) ⟨0, S.n_pos⟩ = t := fun k t ht => by
          rw [hy0]
          exact (hγ' k).2.2.2.2.1 t ht
        have hcj := curveJets S.one_le_n hN hη2 hc_S (fun k => hρ_pos (ψ k)) hρ'_lim hw'_lim y
          hΓ_holo hΓ_zero (fun k => (hγ' k).2.2.2.2.2.2) hΓ_y1 hfk hf₀ hcoeff_lim hfk_vanish hfk_jet
        exact hcj.trans (idealMult_anti hI_le)
      exact step6
    · have hN0 : S.N = 0 := by omega
      rw [hN0]
      change ((1 : ℕ) : ℕ∞) ≤ idealMult (sliceIdealGr (I U₀) S_plane)
      have h1_eq : ((1 : ℕ) : ℕ∞) = 1 := rfl
      rw [h1_eq, ← idealMult_maxIdeal n]
      apply idealMult_anti
      change I U₀ ⊔ Ideal.span (vanishingLinearForms S_plane.subspace) ≤ maxIdeal n
      refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro g (hg | ⟨j, hj⟩)
        · rw [SetLike.mem_coe, mem_maxIdeal_iff]
          have h0D : (0 : Cn n) ∈ Metric.closedBall (0 : Cn n) ρ_D :=
            Metric.mem_closedBall_self hDecomp.1.le
          have hh0 : Poly.toFn (h 0) 0 = 0 := (hDecomp.2.2.1 0 h0D).2.2.2.2.2.2.1
          change g.1.value = 0
          rw [hg]
          exact hh0
        · rw [SetLike.mem_coe, mem_maxIdeal_iff]
          have h0D : (0 : Cn n) ∈ Metric.closedBall (0 : Cn n) ρ_D :=
            Metric.mem_closedBall_self hDecomp.1.le
          have hF0 : Fw 0 0 = 0 := (hDecomp.2.2.1 0 h0D).2.2.2.2.2.2.2.1
          have hG0 : Gw 0 0 = 0 := (hDecomp.2.2.1 0 h0D).2.2.2.2.2.2.2.2.1
          change g.1.value = 0
          rw [hj]
          change Poly.toFn (F 0 j) 0 - (U₀ (Gw 0 0)) j = 0
          have hFj : Poly.toFn (F 0 j) 0 = 0 := congrArg (fun v : Cn d_K => v j) hF0
          rw [hFj, hG0, map_zero]
          simp
      · rintro g ⟨ℓ, _, rfl⟩
        rw [SetLike.mem_coe, mem_maxIdeal_iff]
        change ℓ 0 = 0
        exact map_zero ℓ
  have hExists :
      ∃ U₀ : Cn d_K ≃ₗᵢ[ℂ] Cn d_K,
        ∀ S_plane ∈ 𝒪, ((S.N + 1 : ℕ) : ℕ∞) ≤ idealMult (sliceIdealGr (I U₀) S_plane) := by
    have hC' : (1 : ℝ) ≤ 3 * S.C₀ := by linarith [S.one_le_C₀]
    have hθ : η ∈ Set.Ioc (0 : ℝ) 1 := by
      dsimp [η]
      exact ⟨by linarith [S.η₀_pos], by linarith [S.η₀_le_one]⟩
    obtain ⟨C_FJ, ρ_J, hC_FJ, hρ_J, hgram⟩ := gram S hDecomp M₂ hC' hC hθ
    have hρ_ev : ∀ᶠ k : ℕ in Filter.atTop, ρ k ≤ ρ_J :=
      (hρ_lim.eventually (Metric.ball_mem_nhds 0 hρ_J)).mono fun _ hx =>
        (le_abs_self _).trans (by simpa [Metric.mem_ball, dist_zero_right] using hx.le)
    have hw_ev : ∀ᶠ k : ℕ in Filter.atTop, w k ∈ Metric.ball (0 : Cn n) ρ_J :=
      hw_lim.eventually (Metric.ball_mem_nhds 0 hρ_J)
    obtain ⟨k_G, hk_G⟩ := Filter.eventually_atTop.mp (hρ_ev.and hw_ev)
    have hU_exists : ∀ k : ℕ, ∃ U : Cn d_K ≃ₗᵢ[ℂ] Cn d_K,
        k_G ≤ k →
          ∀ α : Fin q → ℕ, midxAbs α ≤ S.N →
            ‖Cn.mk fun j =>
                wirt α 0 (fun x => (Fw (w k) (g_hat k x) - U (Gw (w k) (g_hat k x))) j) 0‖ ≤
              ((4 : ℝ) ^ ((midxLe (Fin q) S.N).filter fun α => 1 ≤ midxAbs α).card * C_FJ) *
                (ρ k) ^ ((S.N : ℝ) - (midxAbs α : ℝ) + η / 2) := by
      intro k
      by_cases hk : k_G ≤ k
      · obtain ⟨hρk_le, hwk_ball⟩ := hk_G k hk
        have hgk0_ball : g_hat k 0 ∈ Metric.ball (0 : Cn n) ρ_J := by
          simpa [(hR1 k).1] using hwk_ball
        have hg_res := (hgram (ρ k) ⟨hρ_pos k, hρk_le⟩ (g_hat k) (hg_poly k) hgk0_ball
          (hR5 k) (hR3 k)).2
        obtain ⟨U, hU⟩ := hg_res
        refine ⟨U, fun _ α hα => ?_⟩
        simpa [(hR1 k).1] using hU α hα
      · exact ⟨LinearIsometryEquiv.refl ℂ (Cn d_K), fun h => absurd h hk⟩
    let U_seq : ℕ → (Cn d_K ≃ₗᵢ[ℂ] Cn d_K) := fun k => Classical.choose (hU_exists k)
    obtain ⟨U₀, φ, hφ_mono, hU_lim⟩ := Catlin.Cited.compactnessNorms_unitaryEquiv_subseq U_seq
    refine ⟨U₀, hFromSubseq U_seq
      ((4 : ℝ) ^ ((midxLe (Fin q) S.N).filter fun α => 1 ≤ midxAbs α).card * C_FJ)
      k_G φ U₀ (fun k hk => Classical.choose_spec (hU_exists k) hk) hφ_mono hU_lim⟩
  exact ⟨step1.1, step1.2, hExists, hFromSubseq⟩

end Catlin.C87.W6
