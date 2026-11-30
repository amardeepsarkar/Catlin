import Catlin.C83.W9c.AmpConstants
import Catlin.C83.W9c.FourierBasic
import Catlin.C83.W9c.MultRho

set_option autoImplicit false

open Catlin
open scoped ENNReal BigOperators

namespace Catlin.C83.W9

private theorem memLp_mul_of_mem_sigmaClass {n : ℕ} {σ Λ₀ M : ℝ} {N : ℕ}
    {ψ : C87.ChartSpace n → ℂ} (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M N)
    {f : C87.ChartSpace n → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    MeasureTheory.MemLp (fun y => ψ y * f y) 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  have hm : MeasureTheory.AEStronglyMeasurable (fun y => ψ y * f y)
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    hψ.2.2.2.2.1.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hM0 : 0 ≤ M := hψ.2.2.2.1.le
  have hbd : ∀ y, ‖ψ y * f y‖ₑ ≤ ‖(M : ℂ) * f y‖ₑ := by
    intro y
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (norm_le_of_mem_sigmaClass hψ y) (norm_nonneg _)
  have hle : MeasureTheory.eLpNorm (fun y => ψ y * f y) 2
        (MeasureTheory.volume.restrict (HalfSpace n)) ≤
      MeasureTheory.eLpNorm (fun y => (M : ℂ) * f y) 2
        (MeasureTheory.volume.restrict (HalfSpace n)) :=
    MeasureTheory.eLpNorm_mono_enorm hm hbd
  exact hle.trans_lt (hf.const_mul (M : ℂ))

private theorem memLp_finset_sum {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {ι : Type*}
    (S : Finset ι) (H : ι → α → ℂ)
    (hH : ∀ b ∈ S, MeasureTheory.MemLp (H b) 2 μ) :
    MeasureTheory.MemLp (fun y => ∑ b ∈ S, H b y) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.MemLp.zero'
  | @insert b S' hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hH b (Finset.mem_insert_self b S')).add
        (ih fun c hc => hH c (Finset.mem_insert_of_mem hc))

/-- [c83:aux:W9-mult-rho-uniform] Uniform `σ`-scaled multiplier bound for `Ψ` in `⋂_N 𝒞(σ, Λ₀, M_N, N)` and `0 ≤ s' ≤ s`: `|||Ψ f|||_{s'} ≤ K_s (|||f|||_{s'} + σ^{-s'} |||f|||_0)` whenever `|||f|||_{s'} < ∞`, and `|||Ψ f|||_0 ≤ d_{pq} M_0 |||f|||_0`. -/
theorem multRhoUniform {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) {σ s : ℝ} (hs : 0 ≤ s) :
    ∀ {p₁ q₁ p₂ q₂ : ℕ},
      Fintype.card (FormIdx n p₁ q₁) ≤ ac.dpq →
      Fintype.card (FormIdx n p₂ q₂) ≤ ac.dpq →
      ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p₁ q₁) (FormIdx n p₂ q₂) ℂ},
        (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
        ∀ {f : ChartVec n p₂ q₂},
          (∀ b, MeasureTheory.MemLp (f b) 2 (MeasureTheory.volume.restrict (HalfSpace n))) →
          (∀ {s' : ℝ}, 0 ≤ s' → s' ≤ s → vecTangentialNorm s' f < ⊤ →
            vecTangentialNorm s' (fun a y => (Ψ y).mulVec (fun b => f b y) a) ≤
              ENNReal.ofReal (ampConstKs n p q ac.M ac.Lambda0 s) *
                (vecTangentialNorm s' f + ENNReal.ofReal (σ ^ (-s')) * vecTangentialNorm 0 f)) ∧
          vecTangentialNorm 0 (fun a y => (Ψ y).mulVec (fun b => f b y) a) ≤
            ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0) * vecTangentialNorm 0 f := by
  intro p₁ q₁ p₂ q₂ hcard₁ hcard₂ Ψ hΨ f hf
  have _ := hs
  have hΨ0 : Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M 0) 0 := hΨ 0
  have hn : 1 ≤ n := hΨ0.1
  have hσ0 : 0 < σ := hΨ0.2.1.1
  have hΛ₀ : 0 ≤ ac.Lambda0 := (by linarith [hΨ0.2.2.1] : 0 ≤ ac.Lambda0)
  refine ⟨?_, ?_⟩
  · intro s' hs'0 hs's hfs'
    -- Step 1: `N_{s'} ≤ N_s`, so `Ψ ∈ 𝒞(σ, Λ₀, M*_s, N_{s'})` entrywise.
    have step1 :
        Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ampConstMStar ac.M n s)
          (multRhoOrder n s') := by
      have hM_le : ac.M (multRhoOrder n s') ≤ ampConstMStar ac.M n s :=
        le_ampConstMStar ac.M n s (multRhoOrder_mono n hs's)
      exact sigmaClassMatrix_mono_M hM_le (hΨ (multRhoOrder n s'))
    -- Step 2: `C_A(τ) ≤ C*_A(s)` for `τ ∈ {0, s'}`.
    have step2 :
        multRhoConstCA n ac.Lambda0 (multRhoOrder n s') 0 ≤ ampConstCAStar n ac.Lambda0 s ∧
        multRhoConstCA n ac.Lambda0 (multRhoOrder n s') s' ≤ ampConstCAStar n ac.Lambda0 s :=
      ⟨multRhoConstCA_le_ampConstCAStar hn hΛ₀ hs'0 hs's (Or.inl rfl),
        multRhoConstCA_le_ampConstCAStar hn hΛ₀ hs'0 hs's (Or.inr rfl)⟩
    -- Step 3: Apply `multRho` and dominate constants by `K_s`.
    have step3 :
        vecTangentialNorm s' (fun a y => (Ψ y).mulVec (fun b => f b y) a) ≤
          ENNReal.ofReal ((ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s *
              ampConstCAStar n ac.Lambda0 s) *
            (vecTangentialNorm s' f + ENNReal.ofReal (σ ^ (-s')) * vecTangentialNorm 0 f) := by
      have hm := (multRho (n := n) (s := s') (σ := σ) (Λ₀ := ac.Lambda0)
        (M := ampConstMStar ac.M n s) hs'0).2 hcard₁ hcard₂ step1 hf hfs'
      have h2_le : (2 : ℝ) ^ s' ≤ (2 : ℝ) ^ s :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs's
      have hMStar_nn : 0 ≤ ampConstMStar ac.M n s := (ampConstMStar_pos ac.M_pos n s).le
      have hCAStar_nn : 0 ≤ ampConstCAStar n ac.Lambda0 s :=
        (ampConstCAStar_pos hn ac.Lambda0_pos s).le
      have hpref_le :
          ENNReal.ofReal ((dpqW9 n p q : ℝ) * (2 : ℝ) ^ s' * ampConstMStar ac.M n s) ≤
            ENNReal.ofReal ((ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s) := by
        refine ENNReal.ofReal_le_ofReal ?_
        change (ac.dpq : ℝ) * (2 : ℝ) ^ s' * ampConstMStar ac.M n s ≤
          (ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s
        gcongr
      have hCA0_le :
          ENNReal.ofReal (multRhoConstCA n ac.Lambda0 (multRhoOrder n s') 0) ≤
            ENNReal.ofReal (ampConstCAStar n ac.Lambda0 s) :=
        ENNReal.ofReal_le_ofReal step2.1
      have hCAs'_le :
          ENNReal.ofReal (multRhoConstCA n ac.Lambda0 (multRhoOrder n s') s' * σ ^ (-s')) ≤
            ENNReal.ofReal (ampConstCAStar n ac.Lambda0 s) * ENNReal.ofReal (σ ^ (-s')) := by
        rw [ENNReal.ofReal_mul' (Real.rpow_nonneg hσ0.le (-s'))]
        gcongr
        exact step2.2
      calc vecTangentialNorm s' (fun a y => (Ψ y).mulVec (fun b => f b y) a)
          ≤ ENNReal.ofReal ((dpqW9 n p q : ℝ) * (2 : ℝ) ^ s' * ampConstMStar ac.M n s) *
              (ENNReal.ofReal (multRhoConstCA n ac.Lambda0 (multRhoOrder n s') 0) *
                  vecTangentialNorm s' f +
                ENNReal.ofReal (multRhoConstCA n ac.Lambda0 (multRhoOrder n s') s' * σ ^ (-s')) *
                  vecTangentialNorm 0 f) := hm
        _ ≤ ENNReal.ofReal ((ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s) *
              (ENNReal.ofReal (ampConstCAStar n ac.Lambda0 s) * vecTangentialNorm s' f +
                (ENNReal.ofReal (ampConstCAStar n ac.Lambda0 s) * ENNReal.ofReal (σ ^ (-s'))) *
                  vecTangentialNorm 0 f) := by
            gcongr
        _ = (ENNReal.ofReal ((ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s) *
              ENNReal.ofReal (ampConstCAStar n ac.Lambda0 s)) *
              (vecTangentialNorm s' f + ENNReal.ofReal (σ ^ (-s')) * vecTangentialNorm 0 f) := by
            ring
        _ = ENNReal.ofReal ((ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s *
              ampConstCAStar n ac.Lambda0 s) *
              (vecTangentialNorm s' f + ENNReal.ofReal (σ ^ (-s')) * vecTangentialNorm 0 f) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
    have hKs_le :
        (ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s * ampConstCAStar n ac.Lambda0 s ≤
          ampConstKs n p q ac.M ac.Lambda0 s := by
      have hMStar_nn : 0 ≤ ampConstMStar ac.M n s := (ampConstMStar_pos ac.M_pos n s).le
      have hCAStar_nn : 0 ≤ ampConstCAStar n ac.Lambda0 s :=
        (ampConstCAStar_pos hn ac.Lambda0_pos s).le
      have hprod_nn :
          0 ≤ (ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s * ampConstCAStar n ac.Lambda0 s :=
        by positivity
      unfold ampConstKs
      calc (ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s * ampConstCAStar n ac.Lambda0 s
          ≤ 2 * ((ac.dpq : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s *
              ampConstCAStar n ac.Lambda0 s) := by linarith
        _ = 2 * (dpqW9 n p q : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s *
              ampConstCAStar n ac.Lambda0 s := by
            change 2 * ((dpqW9 n p q : ℝ) * (2 : ℝ) ^ s * ampConstMStar ac.M n s *
              ampConstCAStar n ac.Lambda0 s) = _
            ring
    refine step3.trans ?_
    gcongr
  · -- Step 4: `|Ψ_{ab}| ≤ M_0` entrywise and `|||·|||_0 = ‖·‖_{L²(ℍ)}`.
    have hM0_nn : 0 ≤ ac.M 0 := (ac.M_pos 0).le
    have hmem_row : ∀ a : FormIdx n p₁ q₁,
        MeasureTheory.MemLp (fun y => (Ψ y).mulVec (fun b => f b y) a) 2
          (MeasureTheory.volume.restrict (HalfSpace n)) := by
      intro a
      have hmulVec : (fun y => (Ψ y).mulVec (fun b => f b y) a) =
          fun y => ∑ b : FormIdx n p₂ q₂, Ψ y a b * f b y := by
        funext y; rfl
      rw [hmulVec]
      exact memLp_finset_sum Finset.univ (fun b y => Ψ y a b * f b y)
        fun b _ => memLp_mul_of_mem_sigmaClass (hΨ0.2.2.2.2 a b) (hf b)
    have hfb0 : ∀ b : FormIdx n p₂ q₂,
        C87.flatNormSqENN (f b) = scalarTangentialNormSq 0 (f b) :=
      fun b => ((fourierBasic (n := n) 0 0 0).1 (f b) (hf b)).2.2.2
    have hrow0 : ∀ a : FormIdx n p₁ q₁,
        C87.flatNormSqENN (fun y => (Ψ y).mulVec (fun b => f b y) a) =
          scalarTangentialNormSq 0 (fun y => (Ψ y).mulVec (fun b => f b y) a) :=
      fun a => ((fourierBasic (n := n) 0 0 0).1 _ (hmem_row a)).2.2.2
    have hm_row : ∀ a : FormIdx n p₁ q₁,
        AEMeasurable (fun y : C87.ChartSpace n =>
            ENNReal.ofReal (‖(Ψ y).mulVec (fun b => f b y) a‖ ^ 2))
          (MeasureTheory.volume.restrict (HalfSpace n)) :=
      fun a => ((hmem_row a).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
    have hm_f : ∀ b : FormIdx n p₂ q₂,
        AEMeasurable (fun y : C87.ChartSpace n => ENNReal.ofReal (‖f b y‖ ^ 2))
          (MeasureTheory.volume.restrict (HalfSpace n)) :=
      fun b => ((hf b).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
    have hsq_vec :
        vecTangentialNormSq 0 (fun a y => (Ψ y).mulVec (fun b => f b y) a) ≤
          ENNReal.ofReal (((ac.dpq : ℝ) * ac.M 0) ^ 2) * vecTangentialNormSq 0 f := by
      unfold vecTangentialNormSq
      simp_rw [← hrow0, ← hfb0]
      unfold C87.flatNormSqENN
      change (∑ a : FormIdx n p₁ q₁, ∫⁻ y, ENNReal.ofReal (‖(Ψ y).mulVec (fun b => f b y) a‖ ^ 2)
          ∂(MeasureTheory.volume.restrict (HalfSpace n))) ≤
        ENNReal.ofReal (((ac.dpq : ℝ) * ac.M 0) ^ 2) *
          ∑ b : FormIdx n p₂ q₂, ∫⁻ y, ENNReal.ofReal (‖f b y‖ ^ 2)
            ∂(MeasureTheory.volume.restrict (HalfSpace n))
      rw [← MeasureTheory.lintegral_finsetSum' Finset.univ (fun a _ => hm_row a),
        ← MeasureTheory.lintegral_finsetSum' Finset.univ (fun b _ => hm_f b),
        ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.lintegral_mono fun y => ?_
      have hpt :
          ∑ a : FormIdx n p₁ q₁, ‖(Ψ y).mulVec (fun b => f b y) a‖ ^ 2 ≤
            ((ac.dpq : ℝ) * ac.M 0) ^ 2 * ∑ b : FormIdx n p₂ q₂, ‖f b y‖ ^ 2 :=
        sum_norm_sq_mulVec_le_of_card_le hcard₁ hcard₂ (Ψ y)
          (fun a b => norm_le_of_mem_sigmaClass (hΨ0.2.2.2.2 a b) y) (fun b => f b y)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hpt
    have hrpow :
        (ENNReal.ofReal (((ac.dpq : ℝ) * ac.M 0) ^ 2)) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0) := by
      rw [ENNReal.ofReal_pow (mul_nonneg (Nat.cast_nonneg _) hM0_nn),
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    calc vecTangentialNorm 0 (fun a y => (Ψ y).mulVec (fun b => f b y) a)
        = (vecTangentialNormSq 0 (fun a y => (Ψ y).mulVec (fun b => f b y) a)) ^ (1 / 2 : ℝ) := rfl
      _ ≤ (ENNReal.ofReal (((ac.dpq : ℝ) * ac.M 0) ^ 2) * vecTangentialNormSq 0 f) ^
            (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsq_vec (by norm_num)
      _ = (ENNReal.ofReal (((ac.dpq : ℝ) * ac.M 0) ^ 2)) ^ (1 / 2 : ℝ) *
            (vecTangentialNormSq 0 f) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0) * vecTangentialNorm 0 f := by
          rw [hrpow]; rfl

end Catlin.C83.W9
