import Catlin.C83.W9c.AmpConstants
import Catlin.C83.W9c.AmpConsequences
import Catlin.C83.W9c.Commutator
import Catlin.C83.W9c.MultFixed
import Catlin.C83.W9c.Ptestforms
import Catlin.C83.W9c.FourierBasic
import Catlin.Cited.ChangeOfVariables
import Catlin.Standard.Calculus.HalfSpaceDivergence
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9FourierBasicDuality
import Catlin.Standard.FourierSobolev.W9FourierBasicShift
import Catlin.Standard.FourierSobolev.W9FourierBasicSmooth

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal BigOperators Topology

namespace Catlin.C83.W9

section AmpPairingHelpers

/-! ## 1. Norm, Cauchy-Schwarz, and `S₂` contraction helpers -/

private lemma ap_ofReal_sq_rpow_half {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal (r ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal r := by
  rw [ENNReal.ofReal_pow hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma ap_vecTangentialNorm_mono {n p' q' : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (f : ChartVec n p' q') :
    vecTangentialNorm s₁ f ≤ vecTangentialNorm s₂ f := by
  unfold vecTangentialNorm vecTangentialNormSq
  refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  exact scalarTangentialNormSq_mono hs (f a)

private lemma ap_scalarTangentialNorm_lt_top_of_vec {n p' q' : ℕ} {s : ℝ}
    {f : ChartVec n p' q'} (hf : vecTangentialNorm s f < ⊤) (a : FormIdx n p' q') :
    scalarTangentialNorm s (f a) < ⊤ := by
  have hsq_top : vecTangentialNormSq s f < ⊤ := by
    have hpow : vecTangentialNorm s f ^ 2 = vecTangentialNormSq s f := by
      unfold vecTangentialNorm
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [← hpow]
    exact ENNReal.pow_lt_top hf
  have ha_sq : scalarTangentialNormSq s (f a) < ⊤ :=
    lt_of_le_of_lt
      (Finset.single_le_sum (f := fun b => scalarTangentialNormSq s (f b))
        (fun _ _ => zero_le) (Finset.mem_univ a))
      hsq_top
  rw [← sq_scalarTangentialNorm s (f a)] at ha_sq
  by_contra hnot
  rw [not_lt, top_le_iff] at hnot
  rw [hnot] at ha_sq
  simp at ha_sq

private lemma ap_vecTangentialNorm_lt_top {n p' q' : ℕ} (s : ℝ) (f : ChartVec n p' q')
    (hf : ∀ a, scalarTangentialNorm s (f a) < ⊤) :
    vecTangentialNorm s f < ⊤ := by
  have hsq : vecTangentialNormSq s f < ⊤ := by
    unfold vecTangentialNormSq
    refine ENNReal.sum_lt_top.mpr fun a _ => ?_
    rw [← sq_scalarTangentialNorm s (f a)]
    exact ENNReal.pow_lt_top (hf a)
  unfold vecTangentialNorm
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq.ne

private lemma ap_vecTangentialNorm_le_of_componentwise {n p' q' : ℕ} (s₁ s₂ C : ℝ)
    (hC : 0 ≤ C) (f g : ChartVec n p' q')
    (h : ∀ a : FormIdx n p' q',
      scalarTangentialNorm s₁ (f a) ≤ ENNReal.ofReal C * scalarTangentialNorm s₂ (g a)) :
    vecTangentialNorm s₁ f ≤ ENNReal.ofReal C * vecTangentialNorm s₂ g := by
  have hsq : vecTangentialNormSq s₁ f ≤ ENNReal.ofReal C ^ 2 * vecTangentialNormSq s₂ g := by
    unfold vecTangentialNormSq
    calc ∑ a : FormIdx n p' q', scalarTangentialNormSq s₁ (f a)
        = ∑ a : FormIdx n p' q', scalarTangentialNorm s₁ (f a) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => (sq_scalarTangentialNorm s₁ (f a)).symm
      _ ≤ ∑ a : FormIdx n p' q', (ENNReal.ofReal C * scalarTangentialNorm s₂ (g a)) ^ 2 :=
            Finset.sum_le_sum fun a _ => pow_le_pow_left' (h a) 2
      _ = ∑ a : FormIdx n p' q', ENNReal.ofReal C ^ 2 * scalarTangentialNormSq s₂ (g a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mul_pow, sq_scalarTangentialNorm s₂ (g a)]
      _ = ENNReal.ofReal C ^ 2 * ∑ a : FormIdx n p' q', scalarTangentialNormSq s₂ (g a) := by
            rw [Finset.mul_sum]
  calc vecTangentialNorm s₁ f
      = (vecTangentialNormSq s₁ f) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (ENNReal.ofReal C ^ 2 * vecTangentialNormSq s₂ g) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq (by positivity)
    _ = (ENNReal.ofReal C ^ 2) ^ (1 / 2 : ℝ) * (vecTangentialNormSq s₂ g) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal C * vecTangentialNorm s₂ g := by
          rw [← ENNReal.ofReal_pow hC, ap_ofReal_sq_rpow_half hC]
          rfl

private lemma ap_ennreal_sum_mul_le {ι : Type*} (S : Finset ι) (x y : ι → ℝ≥0∞)
    (hx : ∀ a ∈ S, x a < ⊤) (hy : ∀ a ∈ S, y a < ⊤) :
    ∑ a ∈ S, x a * y a ≤
      (∑ a ∈ S, x a ^ 2) ^ (1 / 2 : ℝ) * (∑ a ∈ S, y a ^ 2) ^ (1 / 2 : ℝ) := by
  let xr : ι → ℝ := fun a => (x a).toReal
  let yr : ι → ℝ := fun a => (y a).toReal
  have hxr_nn : ∀ a, 0 ≤ xr a := fun _ => ENNReal.toReal_nonneg
  have hyr_nn : ∀ a, 0 ≤ yr a := fun _ => ENNReal.toReal_nonneg
  have hx_eq : ∀ a ∈ S, x a = ENNReal.ofReal (xr a) := fun a ha =>
    (ENNReal.ofReal_toReal (hx a ha).ne).symm
  have hy_eq : ∀ a ∈ S, y a = ENNReal.ofReal (yr a) := fun a ha =>
    (ENNReal.ofReal_toReal (hy a ha).ne).symm
  let A : ℝ := ∑ a ∈ S, xr a ^ 2
  let B : ℝ := ∑ a ∈ S, yr a ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs_sq : (∑ a ∈ S, xr a * yr a) ^ 2 ≤ A * B :=
    Finset.sum_mul_sq_le_sq_mul_sq S xr yr
  have hcs : ∑ a ∈ S, xr a * yr a ≤ Real.sqrt A * Real.sqrt B := by
    calc ∑ a ∈ S, xr a * yr a
        ≤ Real.sqrt ((∑ a ∈ S, xr a * yr a) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hcs_sq
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nn B
  have hL : ∑ a ∈ S, x a * y a = ENNReal.ofReal (∑ a ∈ S, xr a * yr a) := by
    calc ∑ a ∈ S, x a * y a
        = ∑ a ∈ S, ENNReal.ofReal (xr a * yr a) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hx_eq a ha, hy_eq a ha, ENNReal.ofReal_mul (hxr_nn a)]
      _ = ENNReal.ofReal (∑ a ∈ S, xr a * yr a) :=
            (ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (hxr_nn a) (hyr_nn a)).symm
  have hRA : (∑ a ∈ S, x a ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt A) := by
    have hsum : ∑ a ∈ S, x a ^ 2 = ENNReal.ofReal A := by
      calc ∑ a ∈ S, x a ^ 2
          = ∑ a ∈ S, ENNReal.ofReal (xr a ^ 2) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [hx_eq a ha, ENNReal.ofReal_pow (hxr_nn a)]
        _ = ENNReal.ofReal A := (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
    rw [hsum, ← Real.sq_sqrt hA_nn, ap_ofReal_sq_rpow_half (Real.sqrt_nonneg A), Real.sq_sqrt hA_nn]
  have hRB : (∑ a ∈ S, y a ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt B) := by
    have hsum : ∑ a ∈ S, y a ^ 2 = ENNReal.ofReal B := by
      calc ∑ a ∈ S, y a ^ 2
          = ∑ a ∈ S, ENNReal.ofReal (yr a ^ 2) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [hy_eq a ha, ENNReal.ofReal_pow (hyr_nn a)]
        _ = ENNReal.ofReal B := (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
    rw [hsum, ← Real.sq_sqrt hB_nn, ap_ofReal_sq_rpow_half (Real.sqrt_nonneg B), Real.sq_sqrt hB_nn]
  rw [hL, hRA, hRB, ← ENNReal.ofReal_mul (Real.sqrt_nonneg A)]
  exact ENNReal.ofReal_le_ofReal hcs

private lemma ap_norm_vecIntegral_le {n p' q' : ℕ} (a s₁ s₂ : ℝ)
    (f g : ChartVec n p' q')
    (hf_mem : ∀ j, MeasureTheory.MemLp (f j) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hg_mem : ∀ j, MeasureTheory.MemLp (g j) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hf_fin : vecTangentialNorm a f < ⊤) (hg_fin : vecTangentialNorm (-a) g < ⊤)
    (hf_bd : vecTangentialNorm a f ≤ ENNReal.ofReal s₁)
    (hg_bd : vecTangentialNorm (-a) g ≤ ENNReal.ofReal s₂)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    ‖∫ y in HalfSpace n, ∑ j : FormIdx n p' q', f j y * starRingEnd ℂ (g j y)‖ ≤ s₁ * s₂ := by
  have hint : ∀ j ∈ (Finset.univ : Finset (FormIdx n p' q')),
      MeasureTheory.IntegrableOn (fun y => f j y * starRingEnd ℂ (g j y))
        (HalfSpace n) MeasureTheory.volume := fun j _ =>
    Catlin.Standard.FourierSobolev.W9FourierBasicDuality.integrable_mul_conj (hf_mem j) (hg_mem j)
  have hsum_int :
      (∫ y in HalfSpace n, ∑ j : FormIdx n p' q', f j y * starRingEnd ℂ (g j y)) =
        ∑ j : FormIdx n p' q', ∫ y in HalfSpace n, f j y * starRingEnd ℂ (g j y) := by
    simpa using MeasureTheory.integral_finsetSum Finset.univ hint
  have henn :
      ENNReal.ofReal
          ‖∫ y in HalfSpace n, ∑ j : FormIdx n p' q', f j y * starRingEnd ℂ (g j y)‖ ≤
        ENNReal.ofReal (s₁ * s₂) := by
    calc ENNReal.ofReal
            ‖∫ y in HalfSpace n, ∑ j : FormIdx n p' q', f j y * starRingEnd ℂ (g j y)‖
        ≤ ENNReal.ofReal
            (∑ j : FormIdx n p' q', ‖∫ y in HalfSpace n, f j y * starRingEnd ℂ (g j y)‖) := by
            rw [hsum_int]
            exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ = ∑ j : FormIdx n p' q',
            ENNReal.ofReal ‖∫ y in HalfSpace n, f j y * starRingEnd ℂ (g j y)‖ :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
      _ ≤ ∑ j : FormIdx n p' q',
            scalarTangentialNorm a (f j) * scalarTangentialNorm (-a) (g j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact ((fourierBasic (n := n) 0 0 0).2.2.1 (f j) (g j)
              (hf_mem j) (hg_mem j)).1 a |>.1
      _ ≤ vecTangentialNorm a f * vecTangentialNorm (-a) g := by
            have hcs := ap_ennreal_sum_mul_le Finset.univ
              (fun j => scalarTangentialNorm a (f j)) (fun j => scalarTangentialNorm (-a) (g j))
              (fun j _ => ap_scalarTangentialNorm_lt_top_of_vec hf_fin j)
              (fun j _ => ap_scalarTangentialNorm_lt_top_of_vec hg_fin j)
            refine hcs.trans_eq ?_
            congr 1 <;> [change (∑ j, scalarTangentialNorm a (f j) ^ 2) ^ (1 / 2 : ℝ) = _;
              change (∑ j, scalarTangentialNorm (-a) (g j) ^ 2) ^ (1 / 2 : ℝ) = _] <;>
              · simp_rw [sq_scalarTangentialNorm]
                rfl
      _ ≤ ENNReal.ofReal s₁ * ENNReal.ofReal s₂ := mul_le_mul hf_bd hg_bd zero_le zero_le
      _ = ENNReal.ofReal (s₁ * s₂) := (ENNReal.ofReal_mul hs₁).symm
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hs₁ hs₂)).mp henn

private lemma ap_normalIdx_eq_lastCoordIdx {n : ℕ} (S : Setting n) :
    S.normalIdx = lastCoordIdx S.hn := rfl

private lemma ap_scalarTangentialNormSq_const_mul {n : ℕ} (s : ℝ) (c : ℂ)
    (f : C87.ChartSpace n → ℂ) (hc : ‖c‖ = 1) :
    scalarTangentialNormSq s (fun y => c * f y) = scalarTangentialNormSq s f := by
  classical
  unfold scalarTangentialNormSq
  refine MeasureTheory.lintegral_congr fun t => ?_
  by_cases hg : MeasureTheory.MemLp (fun x' => f (x', t)) 2 MeasureTheory.volume
  · have hcg : MeasureTheory.MemLp (fun x' => c * f (x', t)) 2 MeasureTheory.volume :=
      hg.const_mul c
    rw [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hcg s,
      Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hg s]
    have hlp : hcg.toLp (fun x' => c * f (x', t)) = c • hg.toLp (fun x' => f (x', t)) := by
      apply MeasureTheory.Lp.ext
      filter_upwards [hcg.coeFn_toLp, MeasureTheory.Lp.coeFn_smul c (hg.toLp _), hg.coeFn_toLp]
        with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    have hfour :
        ((C87.fourier (2 * n - 1) (hcg.toLp (fun x' => c * f (x', t))) :
          C87.TangentialSpace (2 * n - 1) → ℂ)) =ᵐ[MeasureTheory.volume]
          fun ξ => c * (C87.fourier (2 * n - 1) (hg.toLp (fun x' => f (x', t))) :
            C87.TangentialSpace (2 * n - 1) → ℂ) ξ := by
      rw [hlp, map_smul]
      filter_upwards [MeasureTheory.Lp.coeFn_smul c (C87.fourier (2 * n - 1) (hg.toLp _))]
        with ξ hξ
      simpa [smul_eq_mul] using hξ
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hfour] with ξ hξ
    rw [hξ, norm_mul, hc, one_mul]
  · have hnot : ¬ MeasureTheory.MemLp (fun x' => c * f (x', t)) 2 MeasureTheory.volume := by
      intro hcg
      apply hg
      have hne : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; norm_num at hc
      have hinv := hcg.const_mul c⁻¹
      have heq : (fun x' => c⁻¹ * (c * f (x', t))) = fun x' => f (x', t) := by
        funext x'
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rwa [heq] at hinv
    simp [sliceTangentialNormSq, hg, hnot]

private lemma ap_vecTangentialNorm_normalMatrixS2_le {n p q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (s : ℝ) (G : ChartVec n p q) :
    vecTangentialNorm s (fun a y => (normalMatrixS2 n p q).mulVec (fun b => G b y) a) ≤
      vecTangentialNorm s G := by
  classical
  let GN : ChartVec n p (q - 1) := fun a y => (normalMatrixS2 n p q).mulVec (fun b => G b y) a
  let sub : Finset (FormIdx n p (q - 1)) :=
    Finset.univ.filter fun a => lastCoordIdx hn ∉ a.2.1
  have hsum_eq : vecTangentialNormSq s GN = ∑ a ∈ sub, scalarTangentialNormSq s (GN a) := by
    unfold vecTangentialNormSq
    symm
    refine Finset.sum_subset (Finset.subset_univ sub) fun a _ ha => ?_
    rcases a with ⟨I, K⟩
    have hmem : lastCoordIdx hn ∈ K.1 := by simpa [sub] using ha
    have hGN0 : GN (I, K) = 0 := by
      funext y
      change (normalMatrixS2 n p q).mulVec (fun b => G b y) (I, K) = 0
      rw [mulVec_normalMatrixS2 hn hq]
      simp [hmem]
    rw [hGN0]
    simp
  let emb : {x // x ∈ sub} → FormIdx n p q := fun a =>
    have hnot : lastCoordIdx hn ∉ a.1.2.1 := (Finset.mem_filter.mp a.2).2
    (a.1.1, ⟨Insert.insert (lastCoordIdx hn) a.1.2.1, by
      rw [Finset.card_insert_of_notMem hnot, a.1.2.2, Nat.sub_add_cancel hq]⟩)
  have heval : ∀ a ∈ sub.attach,
      scalarTangentialNormSq s (GN a.1) = scalarTangentialNormSq s (G (emb a)) := by
    rintro ⟨⟨I, K⟩, ha⟩ _
    have hnot : lastCoordIdx hn ∉ K.1 := (Finset.mem_filter.mp ha).2
    have hGN_eq : GN (I, K) = fun y => (-1 : ℂ) ^ (p + q) * G (emb ⟨(I, K), ha⟩) y := by
      funext y
      change (normalMatrixS2 n p q).mulVec (fun b => G b y) (I, K) = _
      rw [mulVec_normalMatrixS2 hn hq]
      simp [hnot, emb]
    rw [hGN_eq]
    exact ap_scalarTangentialNormSq_const_mul s _ _ (by simp)
  have hinj : Set.InjOn emb ↑sub.attach := by
    rintro ⟨⟨I₁, K₁⟩, h₁⟩ _ ⟨⟨I₂, K₂⟩, h₂⟩ _ heq
    have hnot₁ : lastCoordIdx hn ∉ K₁.1 := (Finset.mem_filter.mp h₁).2
    have hnot₂ : lastCoordIdx hn ∉ K₂.1 := (Finset.mem_filter.mp h₂).2
    have hI : I₁ = I₂ := congrArg Prod.fst heq
    have hJ : Insert.insert (lastCoordIdx hn) K₁.1 = Insert.insert (lastCoordIdx hn) K₂.1 :=
      congrArg (fun x : FormIdx n p q => x.2.1) heq
    have hK : K₁.1 = K₂.1 := by
      have her := congrArg (fun u : Finset (Fin n) => u.erase (lastCoordIdx hn)) hJ
      rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at her
    subst hI
    exact Subtype.ext (Prod.ext rfl (Subtype.ext hK))
  have hsq_le : vecTangentialNormSq s GN ≤ vecTangentialNormSq s G := by
    let t : Finset (FormIdx n p q) := sub.attach.image emb
    have himg : ∑ a ∈ sub.attach, scalarTangentialNormSq s (G (emb a)) =
        ∑ b ∈ t, scalarTangentialNormSq s (G b) := by
      dsimp only [t]
      exact (Finset.sum_image (f := fun b => scalarTangentialNormSq s (G b))
        (fun x hx y hy hxy => hinj hx hy hxy)).symm
    calc vecTangentialNormSq s GN
        = ∑ a ∈ sub, scalarTangentialNormSq s (GN a) := hsum_eq
      _ = ∑ a ∈ sub.attach, scalarTangentialNormSq s (GN a.1) := (Finset.sum_attach sub _).symm
      _ = ∑ a ∈ sub.attach, scalarTangentialNormSq s (G (emb a)) := Finset.sum_congr rfl heval
      _ = ∑ b ∈ t, scalarTangentialNormSq s (G b) := himg
      _ ≤ ∑ b : FormIdx n p q, scalarTangentialNormSq s (G b) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
      _ = vecTangentialNormSq s G := rfl
  exact ENNReal.rpow_le_rpow hsq_le (by positivity)

/-! ## 2. Smoothness, Seeley extension, and half-space derivative helpers -/

private lemma ap_smoothOnHalfSpaceW9_of_contDiff {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : C87.ChartSpace n → F} (hf : ContDiff ℝ ∞ f) :
    SmoothOnHalfSpaceW9 Set.univ f := by
  intro k
  refine ⟨(hf.of_le (by simp)).contDiffOn, hf.continuous.continuousOn, fun m _ _ => ?_⟩
  exact ⟨iteratedFDeriv ℝ m f, (hf.continuous_iteratedFDeriv (by simp)).continuousOn, fun _ _ => rfl⟩

private lemma ap_smoothOnHalfSpaceW9_congr_halfSpace {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : C87.ChartSpace n → F}
    (heq : Set.EqOn f g (HalfSpace n)) (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    SmoothOnHalfSpaceW9 Set.univ g := by
  intro k
  obtain ⟨hcd, hcont, hder⟩ := hf k
  have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = HalfSpaceOpen n := Set.univ_inter _
  have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) = HalfSpace n := by
    rw [Set.univ_inter, closure_halfSpaceOpen_eq_closed (2 * n - 1)]
  refine ⟨?_, ?_, fun m hm1 hmk => ?_⟩
  · rw [hopen] at hcd ⊢
    exact hcd.congr fun y hy => (heq (C87.halfSpaceOpen_subset_closed (2 * n - 1) hy)).symm
  · rw [hclosed] at hcont ⊢
    exact hcont.congr fun y hy => (heq hy).symm
  · obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
    refine ⟨Dm, hDm_cont, fun y hy => ?_⟩
    rw [hopen] at hy
    have hloc : f =ᶠ[𝓝 y] g :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨HalfSpaceOpen n, (C87.isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy,
          fun w hw => heq (C87.halfSpaceOpen_subset_closed (2 * n - 1) hw)⟩
    rw [hDm_eq y (hopen ▸ hy), (hloc.iteratedFDeriv ℝ m).eq_of_nhds]

private lemma ap_exists_contDiff_eqOn_halfSpace {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    ∃ G : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ G ∧ Set.EqOn G f (HalfSpace n) := by
  have hf_hs : Catlin.Standard.FourierSobolev.SmoothHalfSpace f := by
    intro k
    obtain ⟨hcd, hcont, hder⟩ := hf k
    have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
      ext y; simp [C87.halfSpaceOpen]
    have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) =
        Set.univ ×ˢ Set.Iic (0 : ℝ) := by
      rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)]
      ext y; simp [C87.halfSpaceClosed]
    refine ⟨by rwa [← hopen], by rwa [← hclosed], fun m hm1 hmk => ?_⟩
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
    exact ⟨Dm, by rwa [← hclosed], fun y hy => hDm_eq y (hopen ▸ hy)⟩
  obtain ⟨G, hG_cd, hG_eq⟩ := Catlin.Standard.FourierSobolev.seeley_prod hf_hs
  exact ⟨G, hG_cd, fun y hy => hG_eq ⟨Set.mem_univ _, hy⟩⟩

private lemma ap_smoothOnHalfSpaceW9_add {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hg : SmoothOnHalfSpaceW9 Set.univ g) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => f y + g y) := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  obtain ⟨Gg, hGg_cd, hGg_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hg
  exact ap_smoothOnHalfSpaceW9_congr_halfSpace
    (fun y hy => by simp [hGf_eq hy, hGg_eq hy])
    (ap_smoothOnHalfSpaceW9_of_contDiff (hGf_cd.add hGg_cd))

private lemma ap_smoothOnHalfSpaceW9_sub {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hg : SmoothOnHalfSpaceW9 Set.univ g) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => f y - g y) := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  obtain ⟨Gg, hGg_cd, hGg_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hg
  exact ap_smoothOnHalfSpaceW9_congr_halfSpace
    (fun y hy => by simp [hGf_eq hy, hGg_eq hy])
    (ap_smoothOnHalfSpaceW9_of_contDiff (hGf_cd.sub hGg_cd))

private lemma ap_smoothOnHalfSpaceW9_mul {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hg : SmoothOnHalfSpaceW9 Set.univ g) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => f y * g y) := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  obtain ⟨Gg, hGg_cd, hGg_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hg
  exact ap_smoothOnHalfSpaceW9_congr_halfSpace
    (fun y hy => by simp [hGf_eq hy, hGg_eq hy])
    (ap_smoothOnHalfSpaceW9_of_contDiff (hGf_cd.mul hGg_cd))

private lemma ap_smoothOnHalfSpaceW9_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {F : ι → C87.ChartSpace n → ℂ} (hF : ∀ i ∈ S, SmoothOnHalfSpaceW9 Set.univ (F i)) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => ∑ i ∈ S, F i y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using ap_smoothOnHalfSpaceW9_of_contDiff
      (contDiff_const : ContDiff ℝ ∞ (fun _ : C87.ChartSpace n => (0 : ℂ)))
  | @insert i S' hi ih =>
    have h1 := hF i (Finset.mem_insert_self i S')
    have h2 := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using ap_smoothOnHalfSpaceW9_add h1 h2

private lemma ap_contDiff_tildeChiMul_of_open {n : ℕ} {φ : C87.ChartSpace n → ℝ}
    {U : Set (C87.ChartSpace n)} {b : C87.ChartSpace n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hU : IsOpen U) (hsupp : tsupport φ ⊆ U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiff ℝ ∞ (fun y => (φ y : ℂ) * b y) := by
  have heq : (fun y => (φ y : ℂ) * b y) = tildeChiMul φ b := rfl
  rw [heq]
  exact contDiff_tildeChiMul hφ hU hsupp hb

private lemma ap_hasCompactSupport_mul_left {n : ℕ} {φ : C87.ChartSpace n → ℝ}
    (hφ : HasCompactSupport φ) (b : C87.ChartSpace n → ℂ) :
    HasCompactSupport (fun y => (φ y : ℂ) * b y) := by
  have heq : (fun y => (φ y : ℂ) * b y) = tildeChiMul φ b := rfl
  rw [heq]
  exact hasCompactSupport_tildeChiMul hφ b

private lemma ap_smoothOnHalfSpaceW9_mul_contDiffOn_of_tsupport {n : ℕ}
    {U : Set (C87.ChartSpace n)} (hU : IsOpen U) {b f : C87.ChartSpace n → ℂ}
    (hb : ContDiffOn ℝ ∞ b U) (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_cs : HasCompactSupport f) (hf_sub : tsupport f ⊆ U) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => b y * f y) ∧
      HasCompactSupport (fun y => b y * f y) ∧
      tsupport (fun y => b y * f y) ⊆ tsupport f := by
  obtain ⟨χ, hχ_sm, _, hχ_sub, -, hχ_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hf_cs.isCompact hU hf_sub
  have hχb_cd : ContDiff ℝ ∞ (fun y => (χ y : ℂ) * b y) :=
    ap_contDiff_tildeChiMul_of_open hχ_sm hU hχ_sub hb
  have heq : (fun y => b y * f y) = fun y => ((χ y : ℂ) * b y) * f y := by
    funext y
    by_cases hy : y ∈ tsupport f
    · simp [hχ_one y hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hts : tsupport (fun y => b y * f y) ⊆ tsupport f := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport f)
    rw [Function.mem_support] at hy
    by_contra hnot
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])
  have hcs : HasCompactSupport (fun y => b y * f y) :=
    HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact ((subset_tsupport _).trans hts)
  rw [heq]
  exact ⟨ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hχb_cd) hf_sm,
    heq ▸ hcs, heq ▸ hts⟩

private lemma ap_fderivHalfSpace_congr_halfSpace {n : ℕ} {f₁ f₂ : C87.ChartSpace n → ℂ}
    (hf₁ : SmoothOnHalfSpaceW9 Set.univ f₁) (heq : Set.EqOn f₁ f₂ (HalfSpace n))
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    fderivHalfSpace f₁ y = fderivHalfSpace f₂ y := by
  obtain ⟨G, hG_cd, hG_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf₁
  have h1 := fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
    (fun _ hw => hG_eq hw.2) (Set.mem_univ y) hy
  have h2 := fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
    (fun _ hw => (hG_eq hw.2).trans (heq hw.2)) (Set.mem_univ y) hy
  rw [h1, h2]

private lemma ap_smoothOnHalfSpaceW9_partialNormalH {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    SmoothOnHalfSpaceW9 Set.univ (partialNormalH f) := by
  obtain ⟨G, hG_cd, hG_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  have hG_deriv_cd : ContDiff ℝ ∞ (C87.partialNormal G) :=
    (hG_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ap_smoothOnHalfSpaceW9_congr_halfSpace (fun y hy => ?_)
    (ap_smoothOnHalfSpaceW9_of_contDiff hG_deriv_cd)
  have hfe := fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
    (fun _ hw => hG_eq hw.2) (Set.mem_univ y) hy
  exact (congrArg (fun T : C87.ChartSpace n →L[ℝ] ℂ => T (0, 1)) hfe).symm

private lemma ap_smoothOnHalfSpaceW9_partialTangentialH {n : ℕ} (i : Fin (2 * n - 1))
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    SmoothOnHalfSpaceW9 Set.univ (partialTangentialH i f) := by
  obtain ⟨G, hG_cd, hG_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  have hG_deriv_cd : ContDiff ℝ ∞ (C87.partialTangential i G) :=
    (hG_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ap_smoothOnHalfSpaceW9_congr_halfSpace (fun y hy => ?_)
    (ap_smoothOnHalfSpaceW9_of_contDiff hG_deriv_cd)
  have hfe := fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
    (fun _ hw => hG_eq hw.2) (Set.mem_univ y) hy
  exact (congrArg (fun T : C87.ChartSpace n →L[ℝ] ℂ => T (C87.tangentialUnit i)) hfe).symm

private lemma ap_partialNormalH_add {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hg : SmoothOnHalfSpaceW9 Set.univ g)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialNormalH (fun w => f w + g w) y = partialNormalH f y + partialNormalH g y := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  obtain ⟨Gg, hGg_cd, hGg_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hg
  have h1 : fderivHalfSpace (fun w => f w + g w) y = fderiv ℝ (fun w => Gf w + Gg w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ ((hGf_cd.add hGg_cd).of_le (by simp)).contDiffOn
      (fun _ hw => by simp [hGf_eq hw.2, hGg_eq hw.2]) (Set.mem_univ y) hy
  have h2 : fderivHalfSpace f y = fderiv ℝ Gf y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hGf_cd.of_le (by simp)).contDiffOn
      (fun _ hw => hGf_eq hw.2) (Set.mem_univ y) hy
  have h3 : fderivHalfSpace g y = fderiv ℝ Gg y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hGg_cd.of_le (by simp)).contDiffOn
      (fun _ hw => hGg_eq hw.2) (Set.mem_univ y) hy
  have hfun : (fun w => Gf w + Gg w) = Gf + Gg := rfl
  simp only [partialNormalH, h1, h2, h3, hfun]
  rw [fderiv_add (hGf_cd.differentiable (by simp) y) (hGg_cd.differentiable (by simp) y)]
  rfl

private lemma ap_partialNormalH_const_mul {n : ℕ} (c : ℂ) {f : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialNormalH (fun w => c * f w) y = c * partialNormalH f y := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  have h1 : fderivHalfSpace (fun w => c * f w) y = fderiv ℝ (fun w => c * Gf w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ ((contDiff_const.mul hGf_cd).of_le (by simp)).contDiffOn
      (fun _ hw => by simp [hGf_eq hw.2]) (Set.mem_univ y) hy
  have h2 : fderivHalfSpace f y = fderiv ℝ Gf y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hGf_cd.of_le (by simp)).contDiffOn
      (fun _ hw => hGf_eq hw.2) (Set.mem_univ y) hy
  simp only [partialNormalH, h1, h2]
  rw [fderiv_const_mul (hGf_cd.differentiable (by simp) y)]
  simp

private lemma ap_partialNormalH_sub {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hg : SmoothOnHalfSpaceW9 Set.univ g)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialNormalH (fun w => f w - g w) y = partialNormalH f y - partialNormalH g y := by
  have hg_neg : SmoothOnHalfSpaceW9 Set.univ (fun w => (-1 : ℂ) * g w) :=
    ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff contDiff_const) hg
  have heq : (fun w => f w - g w) = (fun w => f w + (-1 : ℂ) * g w) := by
    funext w; ring
  rw [heq, ap_partialNormalH_add hf hg_neg hy, ap_partialNormalH_const_mul (-1) hg hy]
  ring

private lemma ap_partialNormalH_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {F : ι → C87.ChartSpace n → ℂ} (hF : ∀ i ∈ S, SmoothOnHalfSpaceW9 Set.univ (F i))
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialNormalH (fun w => ∑ i ∈ S, F i w) y = ∑ i ∈ S, partialNormalH (F i) y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : C87.ChartSpace n => (0 : ℂ)) = 0 := rfl
    simp [h0]
  | @insert i S' hi ih =>
    have h1 := hF i (Finset.mem_insert_self i S')
    have h2 : SmoothOnHalfSpaceW9 Set.univ (fun w => ∑ j ∈ S', F j w) :=
      ap_smoothOnHalfSpaceW9_sum S' fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [ap_partialNormalH_add h1 h2 hy, ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]

private lemma ap_partialTangentialH_add {n : ℕ} (i : Fin (2 * n - 1))
    {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hg : SmoothOnHalfSpaceW9 Set.univ g)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialTangentialH i (fun w => f w + g w) y =
      partialTangentialH i f y + partialTangentialH i g y := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  obtain ⟨Gg, hGg_cd, hGg_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hg
  have h1 : fderivHalfSpace (fun w => f w + g w) y = fderiv ℝ (fun w => Gf w + Gg w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ ((hGf_cd.add hGg_cd).of_le (by simp)).contDiffOn
      (fun _ hw => by simp [hGf_eq hw.2, hGg_eq hw.2]) (Set.mem_univ y) hy
  have h2 : fderivHalfSpace f y = fderiv ℝ Gf y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hGf_cd.of_le (by simp)).contDiffOn
      (fun _ hw => hGf_eq hw.2) (Set.mem_univ y) hy
  have h3 : fderivHalfSpace g y = fderiv ℝ Gg y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hGg_cd.of_le (by simp)).contDiffOn
      (fun _ hw => hGg_eq hw.2) (Set.mem_univ y) hy
  have hfun : (fun w => Gf w + Gg w) = Gf + Gg := rfl
  simp only [partialTangentialH, h1, h2, h3, hfun]
  rw [fderiv_add (hGf_cd.differentiable (by simp) y) (hGg_cd.differentiable (by simp) y)]
  rfl

private lemma ap_partialTangentialH_const_mul {n : ℕ} (i : Fin (2 * n - 1)) (c : ℂ)
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialTangentialH i (fun w => c * f w) y = c * partialTangentialH i f y := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  have h1 : fderivHalfSpace (fun w => c * f w) y = fderiv ℝ (fun w => c * Gf w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ ((contDiff_const.mul hGf_cd).of_le (by simp)).contDiffOn
      (fun _ hw => by simp [hGf_eq hw.2]) (Set.mem_univ y) hy
  have h2 : fderivHalfSpace f y = fderiv ℝ Gf y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hGf_cd.of_le (by simp)).contDiffOn
      (fun _ hw => hGf_eq hw.2) (Set.mem_univ y) hy
  simp only [partialTangentialH, h1, h2]
  rw [fderiv_const_mul (hGf_cd.differentiable (by simp) y)]
  simp

private lemma ap_partialNormalH_mul_contDiff {n : ℕ} {b h : C87.ChartSpace n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hh : SmoothOnHalfSpaceW9 Set.univ h)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialNormalH (fun w => b w * h w) y =
      C87.partialNormal b y * h y + b y * partialNormalH h y := by
  obtain ⟨G, hG_cd, hG_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hh
  have hf1 : fderivHalfSpace (fun w => b w * h w) y = fderiv ℝ (fun w => b w * G w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ ((hb.mul hG_cd).of_le (by simp)).contDiffOn
      (fun _ hw => by simp [hG_eq hw.2]) (Set.mem_univ y) hy
  have hf2 : fderivHalfSpace h y = fderiv ℝ G y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
      (fun _ hw => hG_eq hw.2) (Set.mem_univ y) hy
  have hfun : (fun w => b w * G w) = b * G := rfl
  have hmul := fderiv_mul (hb.differentiable (by simp) y) (hG_cd.differentiable (by simp) y)
  simp only [partialNormalH, C87.partialNormal, hf1, hf2, hfun, hmul, add_apply,
    smul_apply, smul_eq_mul, hG_eq hy]
  ring

private lemma ap_partialTangentialH_mul_contDiff {n : ℕ} (i : Fin (2 * n - 1))
    {b h : C87.ChartSpace n → ℂ} (hb : ContDiff ℝ ∞ b) (hh : SmoothOnHalfSpaceW9 Set.univ h)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialTangentialH i (fun w => b w * h w) y =
      C87.partialTangential i b y * h y + b y * partialTangentialH i h y := by
  obtain ⟨G, hG_cd, hG_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hh
  have hf1 : fderivHalfSpace (fun w => b w * h w) y = fderiv ℝ (fun w => b w * G w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ ((hb.mul hG_cd).of_le (by simp)).contDiffOn
      (fun _ hw => by simp [hG_eq hw.2]) (Set.mem_univ y) hy
  have hf2 : fderivHalfSpace h y = fderiv ℝ G y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
      (fun _ hw => hG_eq hw.2) (Set.mem_univ y) hy
  have hfun : (fun w => b w * G w) = b * G := rfl
  have hmul := fderiv_mul (hb.differentiable (by simp) y) (hG_cd.differentiable (by simp) y)
  simp only [partialTangentialH, C87.partialTangential, hf1, hf2, hfun, hmul,
    add_apply, smul_apply, smul_eq_mul, hG_eq hy]
  ring

private lemma ap_partialNormalH_eq_zero_of_notMem_tsupport {n : ℕ} {f : C87.ChartSpace n → ℂ}
    {y : C87.ChartSpace n} (hyH : y ∈ HalfSpace n) (hy : y ∉ tsupport f) :
    partialNormalH f y = 0 := by
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have heq : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ)) f ((tsupport f)ᶜ ∩ HalfSpace n) :=
    fun _ hw => (image_eq_zero_of_notMem_tsupport hw.1).symm
  have hfd := fderivHalfSpace_eq_of_ext hopen contDiffOn_const heq hy hyH
  simp [partialNormalH, hfd]

private lemma ap_partialTangentialH_eq_zero_of_notMem_tsupport {n : ℕ} (i : Fin (2 * n - 1))
    {f : C87.ChartSpace n → ℂ} {y : C87.ChartSpace n} (hyH : y ∈ HalfSpace n)
    (hy : y ∉ tsupport f) :
    partialTangentialH i f y = 0 := by
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have heq : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ)) f ((tsupport f)ᶜ ∩ HalfSpace n) :=
    fun _ hw => (image_eq_zero_of_notMem_tsupport hw.1).symm
  have hfd := fderivHalfSpace_eq_of_ext hopen contDiffOn_const heq hy hyH
  simp [partialTangentialH, hfd]

private lemma ap_contDiff_commSymbol2_of_compact {n p q : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (ops : NormalAlgebraMatrixData n p q)
    (hops : ops.SmoothOn (sys.Ψ '' sys.Uc)) {φ : C87.ChartSpace n → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ sys.Ψ '' sys.Uc) :
    (∀ a b, ContDiff ℝ ∞ (fun y => commSymbol2 sys ops φ y a b)) ∧
      (∀ a b, tsupport (fun y => commSymbol2 sys ops φ y a b) ⊆ tsupport φ) ∧
      (∀ a b, HasCompactSupport (fun y => commSymbol2 sys ops φ y a b)) := by
  have hpn_cd : ContDiff ℝ ∞ (C87.partialNormal φ) :=
    (hφ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpt_cd : ∀ i : Fin (2 * n - 1), ContDiff ℝ ∞ (C87.partialTangential i φ) := fun i =>
    (hφ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpn_sub : tsupport (C87.partialNormal φ) ⊆ tsupport φ := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport φ)
    rw [Function.mem_support] at hy
    by_contra hy_not
    have hev : φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy_not] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    exact hy (by simp [C87.partialNormal, hev.fderiv_eq])
  have hpt_sub : ∀ i : Fin (2 * n - 1), tsupport (C87.partialTangential i φ) ⊆ tsupport φ := by
    intro i
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport φ)
    rw [Function.mem_support] at hy
    by_contra hy_not
    have hev : φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy_not] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    exact hy (by simp [C87.partialTangential, hev.fderiv_eq])
  have hts : ∀ a b, tsupport (fun y => commSymbol2 sys ops φ y a b) ⊆ tsupport φ := by
    intro a b
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport φ)
    rw [Function.mem_support] at hy
    by_contra hy_not
    have hpn0 : C87.partialNormal φ y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy_not (hpn_sub h))
    have hpt0 : ∀ i, C87.partialTangential i φ y = 0 := fun i =>
      image_eq_zero_of_notMem_tsupport (fun h => hy_not (hpt_sub i h))
    apply hy
    simp [commSymbol2, hpn0, hpt0]
  refine ⟨fun a b => ?_, hts, fun a b => ?_⟩
  · have h0 : ContDiff ℝ ∞
        (fun y => ((C87.partialNormal φ y : ℝ) : ℂ) *
          ((sys.aFn y : ℂ) * normalMatrixS2 n p q a b)) :=
      ap_contDiff_tildeChiMul_of_open hpn_cd sys.isOpen_image (hpn_sub.trans hφ_sub)
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mul contDiffOn_const)
    have hsum : ContDiff ℝ ∞
        (fun y => ∑ i : Fin (2 * n - 1),
          ((C87.partialTangential i φ y : ℝ) : ℂ) * ops.D2 i y a b) :=
      ContDiff.sum fun i _ =>
        ap_contDiff_tildeChiMul_of_open (hpt_cd i) sys.isOpen_image
          ((hpt_sub i).trans hφ_sub) (hops.2.2.1 i a b)
    have heq : (fun y => commSymbol2 sys ops φ y a b) =
        fun y =>
          ((C87.partialNormal φ y : ℝ) : ℂ) * ((sys.aFn y : ℂ) * normalMatrixS2 n p q a b) +
            ∑ i : Fin (2 * n - 1),
              ((C87.partialTangential i φ y : ℝ) : ℂ) * ops.D2 i y a b := by
      funext y
      simp only [commSymbol2, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring_nf
    rw [heq]
    exact h0.add hsum
  · exact HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact
      ((subset_tsupport _).trans (hts a b))

/-! ## 3. Schwartz representation, `tangentialBessel` linearity, and half-space IBP -/

section SchwartzAndBessel

open scoped FourierTransform LineDeriv SchwartzMap

private lemma ap_exists_schwartz_eqOn_halfSpace {n : ℕ}
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f)
    (hK : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    ∃ G : 𝓢(C87.ChartSpace n, ℂ), Set.EqOn f (G : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  obtain ⟨F₀, hF₀_cd, hF₀_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf
  obtain ⟨K, hKc, hKvan⟩ := hK
  obtain ⟨χ, hχ_sm, hχ_supp, -, -, hχ_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKc isOpen_univ
      (Set.subset_univ K)
  let F : C87.ChartSpace n → ℂ := fun y => (χ y : ℂ) * F₀ y
  have hF_sm : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp hχ_sm).mul hF₀_cd
  have hF_supp : HasCompactSupport F := (hχ_supp.comp_left Complex.ofReal_zero).mul_right
  refine ⟨hF_supp.toSchwartzMap hF_sm, fun y hy => ?_⟩
  have hF₀y : F₀ y = f y := hF₀_eq hy
  change f y = (χ y : ℂ) * F₀ y
  by_cases hyK : y ∈ K
  · rw [hχ_one y hyK, hF₀y, Complex.ofReal_one, one_mul]
  · have hfy : f y = 0 := hKvan y hy hyK
    rw [hF₀y, hfy, mul_zero]

private lemma ap_hasTemperateGrowth_besselSymbol {d : ℕ} (s : ℝ) :
    (besselSymbol s : C87.TangentialSpace d → ℂ).HasTemperateGrowth := by
  have h :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_japaneseBracket'_rpow
      (H := C87.TangentialSpace d) s
  have heq : (besselSymbol s : C87.TangentialSpace d → ℂ) =
      fun ξ => ((Catlin.Standard.FourierSobolev.TangentialMultiplier.japaneseBracket' ξ ^ s :
        ℝ) : ℂ) := by
    funext ξ
    exact besselSymbol_eq_japaneseBracket s ξ
  rwa [heq]

private lemma ap_sliceBessel_eq_unitaryFourierMultCLM {d : ℕ} (s : ℝ)
    (gS : 𝓢(C87.TangentialSpace d, ℂ)) :
    sliceBessel s (gS : C87.TangentialSpace d → ℂ) =
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM
        (besselSymbol s) gS : C87.TangentialSpace d → ℂ) := by
  classical
  have hg2 : MeasureTheory.MemLp (gS : C87.TangentialSpace d → ℂ) 2 MeasureTheory.volume :=
    gS.memLp 2
  have hg1 : MeasureTheory.Integrable (gS : C87.TangentialSpace d → ℂ) MeasureTheory.volume :=
    gS.integrable
  have hm : (besselSymbol s : C87.TangentialSpace d → ℂ).HasTemperateGrowth :=
    ap_hasTemperateGrowth_besselSymbol s
  let hS : 𝓢(C87.TangentialSpace d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (besselSymbol s) (C87.fourierSchwartz d gS)
  have hSeq : (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ) =
      (hS : C87.TangentialSpace d → ℂ) := by
    funext ξ
    change besselSymbol s ξ * C87.fourierIntegralRd (fun x => gS x) ξ = hS ξ
    rw [← C87.fourierSchwartz_apply_eq_integral gS ξ]
    simp [hS, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  have hh1 : MeasureTheory.Integrable
      (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ) MeasureTheory.volume := by
    rw [hSeq]
    exact hS.integrable
  funext x'
  unfold sliceBessel
  simp only [hg2, ↓reduceDIte, hg1, hh1, and_self, ↓reduceIte]
  have hinv : ∀ (h : C87.TangentialSpace d → ℂ) (x : C87.TangentialSpace d),
      C87.fourierInvIntegralRd h x =
        Catlin.Standard.FourierSobolev.unitaryFourierInvIntegral h x := fun h x => by
    unfold C87.fourierInvIntegralRd Catlin.Standard.FourierSobolev.unitaryFourierInvIntegral
      C87.fourierScale Catlin.Standard.FourierSobolev.unitaryScale
    rw [finrank_euclideanSpace_fin]
  have hfor : ∀ (g : C87.TangentialSpace d → ℂ) (ξ : C87.TangentialSpace d),
      C87.fourierIntegralRd g ξ =
        Catlin.Standard.FourierSobolev.unitaryFourierIntegral g ξ := fun g ξ => by
    unfold C87.fourierIntegralRd Catlin.Standard.FourierSobolev.unitaryFourierIntegral
      C87.fourierScale Catlin.Standard.FourierSobolev.unitaryScale
    rw [finrank_euclideanSpace_fin]
  rw [hinv]
  have h1 : (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ) =
      fun ξ => besselSymbol s ξ *
        Catlin.Standard.FourierSobolev.unitaryFourierIntegral (gS : _ → ℂ) ξ := by
    funext ξ; rw [hfor]
  rw [h1]
  exact Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultFn_schwartz
    hm gS x'

private lemma ap_tangentialBessel_schwartz {n : ℕ} (s : ℝ) (G : 𝓢(C87.ChartSpace n, ℂ)) :
    tangentialBessel s (G : C87.ChartSpace n → ℂ) =
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
        (besselSymbol s) G : C87.ChartSpace n → ℂ) := by
  funext ⟨x', t⟩
  have hm : (besselSymbol s : C87.TangentialSpace (2 * n - 1) → ℂ).HasTemperateGrowth :=
    ap_hasTemperateGrowth_besselSymbol s
  let gt : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
      (C87.TangentialSpace (2 * n - 1)) t G
  have hgt : (gt : C87.TangentialSpace (2 * n - 1) → ℂ) = fun x => G (x, t) := rfl
  change sliceBessel s (fun x => G (x, t)) x' =
    (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
      (besselSymbol s) G : C87.ChartSpace n → ℂ) (x', t)
  rw [← hgt, ap_sliceBessel_eq_unitaryFourierMultCLM s gt,
    ← Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM
      hm G t]
  rfl

private lemma ap_tangentialBessel_eqOn_schwartz {n : ℕ} (s : ℝ)
    {f : C87.ChartSpace n → ℂ} (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (tangentialBessel s f) (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  obtain ⟨G, hG⟩ := ap_exists_schwartz_eqOn_halfSpace hf_sm hf_K
  refine ⟨Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
    (besselSymbol s) G, fun y hy => ?_⟩
  rw [eqOn_tangentialBessel_halfSpace s hG hy, ap_tangentialBessel_schwartz]

private lemma ap_memLp_halfSpace_of_vanish {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  obtain ⟨K, hKc, hKvan⟩ := hf_K
  have hcont : ContinuousOn f (HalfSpace n) := by
    simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hf_sm 0).2.1
  have hmeas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    hcont.aestronglyMeasurable (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hHK : IsCompact (HalfSpace n ∩ K) :=
    hKc.inter_left (C87.isClosed_halfSpaceClosed (2 * n - 1))
  have hi1 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
      (HalfSpace n ∩ K) MeasureTheory.volume :=
    ((hcont.norm.pow 2).mono Set.inter_subset_left).integrableOn_compact hHK
  have hi2 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
      (HalfSpace n \ K) MeasureTheory.volume := by
    refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
      (s := HalfSpace n \ K)).congr_fun (fun y hy => ?_)
      ((C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet.diff hKc.isClosed.measurableSet)
    simp [hKvan y hy.1 hy.2]
  change MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2) (HalfSpace n) MeasureTheory.volume
  rw [← Set.inter_union_sdiff (HalfSpace n) K]
  exact hi1.union hi2

private lemma ap_tangentialBessel_memLp {n : ℕ} (s : ℝ) {f : C87.ChartSpace n → ℂ}
    (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    MeasureTheory.MemLp (tangentialBessel s f) 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  obtain ⟨U, hU⟩ := ap_tangentialBessel_eqOn_schwartz s hf_sm hf_K
  have hmeas : MeasureTheory.AEStronglyMeasurable (tangentialBessel s f)
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    ((U.continuous.continuousOn).congr (fun _ hy => hU hy)).aestronglyMeasurable
      (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
  have hf_mem := ap_memLp_halfSpace_of_vanish hf_sm hf_K
  have hs_fin := ((fourierBasic (n := n) 0 0 0).2.2.2 f hf_sm hf_K).2.2.2.2.1 s
  exact Catlin.Standard.FourierSobolev.W9FourierBasicDuality.memLp_tangentialBessel
    hf_mem s hs_fin hmeas

private lemma ap_tangentialBessel_add_halfSpace {n : ℕ} (s : ℝ) {f₁ f₂ : C87.ChartSpace n → ℂ}
    (hf₁_sm : SmoothOnHalfSpaceW9 Set.univ f₁)
    (hf₁_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f₁ y = 0)
    (hf₂_sm : SmoothOnHalfSpaceW9 Set.univ f₂)
    (hf₂_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f₂ y = 0) :
    Set.EqOn (tangentialBessel s (fun y => f₁ y + f₂ y))
      (fun y => tangentialBessel s f₁ y + tangentialBessel s f₂ y) (HalfSpace n) := by
  obtain ⟨G₁, hG₁⟩ := ap_exists_schwartz_eqOn_halfSpace hf₁_sm hf₁_K
  obtain ⟨G₂, hG₂⟩ := ap_exists_schwartz_eqOn_halfSpace hf₂_sm hf₂_K
  have hadd : Set.EqOn (fun y => f₁ y + f₂ y) ((G₁ + G₂ : 𝓢(C87.ChartSpace n, ℂ)) : _ → ℂ)
      (HalfSpace n) := fun y hy => by simp [hG₁ hy, hG₂ hy]
  intro y hy
  dsimp only
  rw [eqOn_tangentialBessel_halfSpace s hadd hy, eqOn_tangentialBessel_halfSpace s hG₁ hy,
    eqOn_tangentialBessel_halfSpace s hG₂ hy, ap_tangentialBessel_schwartz,
    ap_tangentialBessel_schwartz, ap_tangentialBessel_schwartz, map_add]
  rfl

private lemma ap_tangentialBessel_sub_halfSpace {n : ℕ} (s : ℝ) {f₁ f₂ : C87.ChartSpace n → ℂ}
    (hf₁_sm : SmoothOnHalfSpaceW9 Set.univ f₁)
    (hf₁_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f₁ y = 0)
    (hf₂_sm : SmoothOnHalfSpaceW9 Set.univ f₂)
    (hf₂_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f₂ y = 0) :
    Set.EqOn (tangentialBessel s (fun y => f₁ y - f₂ y))
      (fun y => tangentialBessel s f₁ y - tangentialBessel s f₂ y) (HalfSpace n) := by
  obtain ⟨G₁, hG₁⟩ := ap_exists_schwartz_eqOn_halfSpace hf₁_sm hf₁_K
  obtain ⟨G₂S, hG₂S⟩ := ap_exists_schwartz_eqOn_halfSpace hf₂_sm hf₂_K
  have hsub : Set.EqOn (fun y => f₁ y - f₂ y) ((G₁ - G₂S : 𝓢(C87.ChartSpace n, ℂ)) : _ → ℂ)
      (HalfSpace n) := fun y hy => by simp [hG₁ hy, hG₂S hy]
  intro y hy
  dsimp only
  rw [eqOn_tangentialBessel_halfSpace s hsub hy, eqOn_tangentialBessel_halfSpace s hG₁ hy,
    eqOn_tangentialBessel_halfSpace s hG₂S hy, ap_tangentialBessel_schwartz,
    ap_tangentialBessel_schwartz, ap_tangentialBessel_schwartz, map_sub]
  rfl

private lemma ap_tangentialBessel_const_mul_halfSpace {n : ℕ} (s : ℝ) (c : ℂ)
    {f : C87.ChartSpace n → ℂ} (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    Set.EqOn (tangentialBessel s (fun y => c * f y))
      (fun y => c * tangentialBessel s f y) (HalfSpace n) := by
  obtain ⟨G, hG⟩ := ap_exists_schwartz_eqOn_halfSpace hf_sm hf_K
  have hsmul : Set.EqOn (fun y => c * f y) ((c • G : 𝓢(C87.ChartSpace n, ℂ)) : _ → ℂ)
      (HalfSpace n) := fun y hy => by simp [hG hy]
  intro y hy
  dsimp only
  rw [eqOn_tangentialBessel_halfSpace s hsmul hy, eqOn_tangentialBessel_halfSpace s hG hy,
    ap_tangentialBessel_schwartz, ap_tangentialBessel_schwartz, map_smul]
  rfl

private lemma ap_tangentialBessel_sum_halfSpace {n : ℕ} (s : ℝ) {ι : Type*} (S : Finset ι)
    {F : ι → C87.ChartSpace n → ℂ}
    (hF_sm : ∀ i ∈ S, SmoothOnHalfSpaceW9 Set.univ (F i))
    (hF_K : ∀ i ∈ S, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → F i y = 0) :
    Set.EqOn (tangentialBessel s (fun y => ∑ i ∈ S, F i y))
      (fun y => ∑ i ∈ S, tangentialBessel s (F i) y) (HalfSpace n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro y hy
    have h0 := (ap_tangentialBessel_const_mul_halfSpace s 0 (ap_smoothOnHalfSpaceW9_of_contDiff
      (contDiff_const : ContDiff ℝ ∞ (fun _ : C87.ChartSpace n => (0 : ℂ))))
      ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩ hy)
    simpa using h0
  | @insert i S' hi ih =>
    have h1_sm := hF_sm i (Finset.mem_insert_self i S')
    have h1_K := hF_K i (Finset.mem_insert_self i S')
    have h2_sm : SmoothOnHalfSpaceW9 Set.univ (fun y => ∑ j ∈ S', F j y) :=
      ap_smoothOnHalfSpaceW9_sum S' fun j hj => hF_sm j (Finset.mem_insert_of_mem hj)
    have h2_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → (∑ j ∈ S', F j y) = 0 := by
      choose K hKc hKvan using fun j (hj : j ∈ S') => hF_K j (Finset.mem_insert_of_mem hj)
      refine ⟨⋃ j ∈ S'.attach, K j.1 j.2,
        S'.attach.isCompact_biUnion (fun j _ => hKc j.1 j.2), fun y hy hy_not => ?_⟩
      refine Finset.sum_eq_zero fun j hj => hKvan j hj y hy ?_
      intro hyK
      apply hy_not
      exact Set.mem_iUnion₂.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, hyK⟩
    intro y hy
    dsimp only
    simp only [Finset.sum_insert hi]
    rw [ap_tangentialBessel_add_halfSpace s h1_sm h1_K h2_sm h2_K hy]
    dsimp only
    rw [ih (fun j hj => hF_sm j (Finset.mem_insert_of_mem hj))
        (fun j hj => hF_K j (Finset.mem_insert_of_mem hj)) hy]

private lemma ap_tangentialBessel_partialNormalH_comm {n : ℕ} (s : ℝ)
    {f : C87.ChartSpace n → ℂ} (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    Set.EqOn (partialNormalH (tangentialBessel s f))
      (tangentialBessel s (partialNormalH f)) (HalfSpace n) := by
  have hfb := ((fourierBasic (n := n) s 0 0).2.2.2 f hf_sm hf_K).2.2.2.1 1 0
  have hfold : ∀ (l : List (Fin (2 * n - 1))) (h : C87.ChartSpace n → ℂ),
      l.foldr (fun i h => (partialTangentialH i)^[0] h) h = h := by
    intro l h
    induction l with
    | nil => rfl
    | cons _ _ _ => simp
  intro y hy
  have hy' := hfb hy
  simpa [hfold] using hy'

private lemma ap_tangentialBessel_partialTangentialH_comm {n : ℕ} (s : ℝ) (i : Fin (2 * n - 1))
    {f : C87.ChartSpace n → ℂ} (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    Set.EqOn (partialTangentialH i (tangentialBessel s f))
      (tangentialBessel s (partialTangentialH i f)) (HalfSpace n) := by
  obtain ⟨G, hG⟩ := ap_exists_schwartz_eqOn_halfSpace hf_sm hf_K
  have hm : (besselSymbol (d := 2 * n - 1) s).HasTemperateGrowth :=
    ap_hasTemperateGrowth_besselSymbol s
  let T := Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
    (besselSymbol (d := 2 * n - 1) s)
  have hΛf_eq : Set.EqOn (tangentialBessel s f) (T G : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun y hy => by rw [eqOn_tangentialBessel_halfSpace s hG hy, ap_tangentialBessel_schwartz]
  have hG_deriv : Set.EqOn (partialTangentialH i f)
      (C87.partialTangential i (G : C87.ChartSpace n → ℂ)) (HalfSpace n) := fun y hy => by
    have hfd : fderivHalfSpace f y = fderiv ℝ (G : C87.ChartSpace n → ℂ) y :=
      fderivHalfSpace_eq_of_ext isOpen_univ ((G.smooth 1).contDiffOn)
        (fun _ hw => (hG hw.2).symm) (Set.mem_univ y) hy
    simp [partialTangentialH, C87.partialTangential, hfd]
  have hTG_deriv : (C87.partialTangential i (G : C87.ChartSpace n → ℂ)) =
      (⇑(∂_{C87.tangentialUnit i} G : 𝓢(C87.ChartSpace n, ℂ))) := by
    funext w
    change (fderiv ℝ (G : C87.ChartSpace n → ℂ) w) (C87.tangentialUnit i) = _
    exact (SchwartzMap.lineDerivOp_apply_eq_fderiv (C87.tangentialUnit i) G w).symm
  intro y hy
  have hfd1 : fderivHalfSpace (tangentialBessel s f) y =
      fderiv ℝ (T G : C87.ChartSpace n → ℂ) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (((T G).smooth 1).contDiffOn)
      (fun _ hw => (hΛf_eq hw.2).symm) (Set.mem_univ y) hy
  have hL : partialTangentialH i (tangentialBessel s f) y =
      (⇑(∂_{C87.tangentialUnit i} (T G) : 𝓢(C87.ChartSpace n, ℂ))) y := by
    change fderivHalfSpace (tangentialBessel s f) y (C87.tangentialUnit i) = _
    rw [hfd1]
    exact (SchwartzMap.lineDerivOp_apply_eq_fderiv (C87.tangentialUnit i) (T G) y).symm
  rw [hL, Catlin.Standard.FourierSobolev.TangentialMultiplier.lineDerivOp_tangentialMultCLM hm,
    ← ap_tangentialBessel_schwartz]
  refine (eqOn_tangentialBessel_halfSpace s ?_ hy).symm
  intro w hw
  rw [hG_deriv hw, hTG_deriv]

private lemma ap_commBessel_eqOn_schwartz {n : ℕ} (s : ℝ)
    {b f : C87.ChartSpace n → ℂ} (hb_cd : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b)
    (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (commBessel s b f) (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  obtain ⟨F, hF⟩ := ap_exists_schwartz_eqOn_halfSpace hf_sm hf_K
  let bF := Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hb_cd hb_supp F
  let T1 := Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
    (besselSymbol (d := 2 * n - 1) s) bF
  let T2 := Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
    (besselSymbol (d := 2 * n - 1) s) F
  let U : 𝓢(C87.ChartSpace n, ℂ) :=
    T1 - Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hb_cd hb_supp T2
  refine ⟨U, fun y hy => ?_⟩
  have hbF_eq : Set.EqOn (fun w => b w * f w) (bF : C87.ChartSpace n → ℂ) (HalfSpace n) :=
    fun w hw => by simp [bF, hF hw]
  have h1 : tangentialBessel s (fun w => b w * f w) y = (T1 : C87.ChartSpace n → ℂ) y := by
    rw [eqOn_tangentialBessel_halfSpace s hbF_eq hy, ap_tangentialBessel_schwartz]
  have h2 : tangentialBessel s f y = (T2 : C87.ChartSpace n → ℂ) y := by
    rw [eqOn_tangentialBessel_halfSpace s hF hy, ap_tangentialBessel_schwartz]
  change tangentialBessel s (fun w => b w * f w) y - b y * tangentialBessel s f y =
    (T1 : C87.ChartSpace n → ℂ) y -
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hb_cd hb_supp T2 :
        C87.ChartSpace n → ℂ) y
  rw [h1, h2]
  simp

private lemma ap_commBessel_smooth_and_memLp {n : ℕ} (hn : 1 ≤ n) (s : ℝ)
    {b f : C87.ChartSpace n → ℂ} (hb_cd : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b)
    (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    SmoothOnHalfSpaceW9 Set.univ (commBessel s b f) ∧
      MeasureTheory.MemLp (commBessel s b f) 2 (MeasureTheory.volume.restrict (HalfSpace n)) ∧
      (∀ m : ℝ, scalarTangentialNorm m (commBessel s b f) < ⊤) := by
  obtain ⟨U, hU⟩ := ap_commBessel_eqOn_schwartz s hb_cd hb_supp hf_sm hf_K
  have hsm := ap_smoothOnHalfSpaceW9_congr_halfSpace (fun y hy => (hU hy).symm)
    (ap_smoothOnHalfSpaceW9_of_contDiff (U.smooth ⊤))
  have hmem : MeasureTheory.MemLp (commBessel s b f) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
    have hbf_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => b w * f w) :=
      ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hb_cd) hf_sm
    have hbf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → b y * f y = 0 := by
      refine ⟨tsupport b, hb_supp.isCompact, fun y _ hyK => ?_⟩
      simp [image_eq_zero_of_notMem_tsupport hyK]
    have ht1 : MeasureTheory.MemLp (tangentialBessel s (fun w => b w * f w)) 2
        (MeasureTheory.volume.restrict (HalfSpace n)) :=
      ap_tangentialBessel_memLp s hbf_sm hbf_K
    have hg : MeasureTheory.MemLp (tangentialBessel s f) 2
        (MeasureTheory.volume.restrict (HalfSpace n)) :=
      ap_tangentialBessel_memLp s hf_sm hf_K
    obtain ⟨C0, hC0⟩ := hb_supp.isCompact.exists_bound_of_continuousOn hb_cd.continuous.continuousOn
    let C : ℝ := max C0 0
    have hC_nn : 0 ≤ C := le_max_right C0 0
    have hb_bd : ∀ y, ‖b y‖ ≤ C := fun y => by
      by_cases hyK : y ∈ tsupport b
      · exact (hC0 y hyK).trans (le_max_left C0 0)
      · rw [image_eq_zero_of_notMem_tsupport hyK, norm_zero]
        exact hC_nn
    have hm : MeasureTheory.AEStronglyMeasurable (fun y => b y * tangentialBessel s f y)
        (MeasureTheory.volume.restrict (HalfSpace n)) :=
      hb_cd.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
    have ht2 : MeasureTheory.MemLp (fun y => b y * tangentialBessel s f y) 2
        (MeasureTheory.volume.restrict (HalfSpace n)) := by
      refine MeasureTheory.memLp_iff.mpr
        ((MeasureTheory.eLpNorm_mono hm fun y => ?_).trans_lt
          (hg.const_mul (C : ℂ)).eLpNorm_lt_top)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_nn]
      exact mul_le_mul_of_nonneg_right (hb_bd y) (norm_nonneg _)
    exact ht1.sub ht2
  have hfin : ∀ m : ℝ, scalarTangentialNorm m (commBessel s b f) < ⊤ := fun m => by
    obtain ⟨K, hKc, hKvan⟩ := hf_K
    have hKH : IsCompact (K ∩ HalfSpace n) :=
      hKc.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1))
    have hcomm := (commutator (n := n) hn s m).1 b hb_cd hb_supp
    have hbd := hcomm.2 f hf_sm ⟨K ∩ HalfSpace n, hKH, Set.inter_subset_right, fun y hyH hyK =>
      hKvan y hyH fun h => hyK ⟨h, hyH⟩⟩
    have hf_fin := ((fourierBasic (n := n) 0 0 0).2.2.2 f hf_sm ⟨K, hKc, hKvan⟩).2.2.2.2.1 (s + m - 1)
    exact lt_of_le_of_lt hbd (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin)
  exact ⟨hsm, hmem, hfin⟩

private lemma ap_integrableOn_halfSpace_of_continuousOn_vanish {n : ℕ}
    {h : C87.ChartSpace n → ℂ} (hcont : ContinuousOn h (HalfSpace n))
    {K : Set (C87.ChartSpace n)} (hK : IsCompact K)
    (hvan : ∀ y ∈ HalfSpace n, y ∉ K → h y = 0) :
    MeasureTheory.IntegrableOn h (HalfSpace n) MeasureTheory.volume := by
  have hHK : IsCompact (HalfSpace n ∩ K) :=
    hK.inter_left (C87.isClosed_halfSpaceClosed (2 * n - 1))
  have hi1 : MeasureTheory.IntegrableOn h (HalfSpace n ∩ K) MeasureTheory.volume :=
    (hcont.mono Set.inter_subset_left).integrableOn_compact hHK
  have hi2 : MeasureTheory.IntegrableOn h (HalfSpace n \ K) MeasureTheory.volume := by
    refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
      (s := HalfSpace n \ K)).congr_fun (fun y hy => (hvan y hy.1 hy.2).symm)
      ((C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet.diff hK.isClosed.measurableSet)
  change MeasureTheory.IntegrableOn h (HalfSpace n) MeasureTheory.volume
  rw [← Set.inter_union_sdiff (HalfSpace n) K]
  exact hi1.union hi2

private lemma ap_setIntegral_halfSpaceOpen_eq_halfSpace {n : ℕ} (F : C87.ChartSpace n → ℂ) :
    (∫ y in HalfSpaceOpen n, F y) = ∫ y in HalfSpace n, F y := by
  have h1 : HalfSpaceOpen n =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C87.halfSpaceOpen]
  have h2 : HalfSpace n =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic (0 : ℝ) := by
    ext y; simp [C87.halfSpaceClosed]
  have hμ : (MeasureTheory.volume.restrict (HalfSpaceOpen n) :
        MeasureTheory.Measure (C87.ChartSpace n)) =
      MeasureTheory.volume.restrict (HalfSpace n) := by
    rw [h1, h2, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
      ← MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Iio_ae_eq_Iic]
  change ∫ y, F y ∂(MeasureTheory.volume.restrict (HalfSpaceOpen n)) =
    ∫ y, F y ∂(MeasureTheory.volume.restrict (HalfSpace n))
  rw [hμ]

private lemma ap_ibp_partialNormalH {n : ℕ} {f Y : C87.ChartSpace n → ℂ}
    (hf_sm : SmoothOnHalfSpaceW9 Set.univ f) (hf_cs : HasCompactSupport f)
    (hY_sm : SmoothOnHalfSpaceW9 Set.univ Y)
    (hY_bdry : ∀ x' : C87.TangentialSpace (2 * n - 1), Y (x', 0) = 0) :
    (∫ y in HalfSpace n, f y * starRingEnd ℂ (partialNormalH Y y)) =
      -(∫ y in HalfSpace n, partialNormalH f y * starRingEnd ℂ (Y y)) := by
  obtain ⟨F, hF_cd, hF_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hf_sm
  obtain ⟨Z, hZ_cd, hZ_eq⟩ := ap_exists_contDiff_eqOn_halfSpace hY_sm
  let g : C87.ChartSpace n → ℂ := fun y => F y * starRingEnd ℂ (Z y)
  have hZc_cd : ContDiff ℝ ∞ (fun y => starRingEnd ℂ (Z y)) :=
    Complex.conjCLE.contDiff.comp hZ_cd
  have hg_cd : ContDiff ℝ ∞ g := hF_cd.mul hZc_cd
  have hg_zero : ∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ tsupport f → g y = 0 := by
    intro y hy hyK
    have hfy0 : f y = 0 := image_eq_zero_of_notMem_tsupport hyK
    have hFy0 : F y = 0 := (hF_eq hy).trans hfy0
    simp [g, hFy0]
  have hdiv := Catlin.Standard.Calculus.HalfSpaceDivergence.halfSpace_divergence g
    Set.univ (tsupport f) isOpen_univ hf_cs.isCompact (fun _ _ => Set.mem_univ _)
    (hg_cd.of_le (by simp)).contDiffOn hg_zero
  have hbdry0 : ∀ x' : C87.TangentialSpace (2 * n - 1), g (x', 0) = 0 := fun x' => by
    have hmem : ((x', (0 : ℝ)) : C87.ChartSpace n) ∈ HalfSpace n := show (0 : ℝ) ≤ 0 from le_rfl
    have hZ0 : Z (x', 0) = 0 := (hZ_eq hmem).trans (hY_bdry x')
    simp [g, hZ0]
  have htot0 : (∫ y in HalfSpaceOpen n, C87.partialNormal g y) = 0 := by
    rw [hdiv.2.2]
    simp [hbdry0]
  have hg_deriv : ∀ y ∈ HalfSpace n,
      C87.partialNormal g y =
        partialNormalH f y * starRingEnd ℂ (Y y) + f y * starRingEnd ℂ (partialNormalH Y y) := by
    intro y hy
    have hF_d : DifferentiableAt ℝ F y := hF_cd.differentiable (by simp) y
    have hZc_d : DifferentiableAt ℝ (fun w => starRingEnd ℂ (Z w)) y :=
      hZc_cd.differentiable (by simp) y
    have hZ_d : DifferentiableAt ℝ Z y := hZ_cd.differentiable (by simp) y
    have hmul : fderiv ℝ g y =
        F y • fderiv ℝ (fun w => starRingEnd ℂ (Z w)) y +
          starRingEnd ℂ (Z y) • fderiv ℝ F y := fderiv_mul hF_d hZc_d
    have hconj_deriv : fderiv ℝ (fun w => starRingEnd ℂ (Z w)) y (0, 1) =
        starRingEnd ℂ (C87.partialNormal Z y) := by
      have hcomp := (Complex.conjCLE.hasFDerivAt.comp y hZ_d.hasFDerivAt).fderiv
      change fderiv ℝ (Complex.conjCLE ∘ Z) y (0, 1) = _
      rw [hcomp]
      rfl
    have hpnF : C87.partialNormal F y = partialNormalH f y := by
      have hfd : fderivHalfSpace f y = fderiv ℝ F y :=
        fderivHalfSpace_eq_of_ext isOpen_univ (hF_cd.of_le (by simp)).contDiffOn
          (fun _ hw => hF_eq hw.2) (Set.mem_univ y) hy
      simp [C87.partialNormal, partialNormalH, hfd]
    have hpnZ : C87.partialNormal Z y = partialNormalH Y y := by
      have hfd : fderivHalfSpace Y y = fderiv ℝ Z y :=
        fderivHalfSpace_eq_of_ext isOpen_univ (hZ_cd.of_le (by simp)).contDiffOn
          (fun _ hw => hZ_eq hw.2) (Set.mem_univ y) hy
      simp [C87.partialNormal, partialNormalH, hfd]
    change (fderiv ℝ g y) (0, 1) = _
    rw [hmul]
    change (F y • fderiv ℝ (fun w => starRingEnd ℂ (Z w)) y) (0, 1) +
        (starRingEnd ℂ (Z y) • fderiv ℝ F y) (0, 1) = _
    change F y * (fderiv ℝ (fun w => starRingEnd ℂ (Z w)) y (0, 1)) +
        starRingEnd ℂ (Z y) * (fderiv ℝ F y (0, 1)) = _
    rw [hconj_deriv, hF_eq hy, hZ_eq hy]
    change f y * starRingEnd ℂ (C87.partialNormal Z y) +
        starRingEnd ℂ (Y y) * C87.partialNormal F y = _
    rw [hpnZ, hpnF]
    ring
  have hf_cont : ContinuousOn f (HalfSpace n) := by
    simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hf_sm 0).2.1
  have hpnf_sm := ap_smoothOnHalfSpaceW9_partialNormalH hf_sm
  have hpnf_cont : ContinuousOn (partialNormalH f) (HalfSpace n) := by
    simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hpnf_sm 0).2.1
  have hY_cont : ContinuousOn Y (HalfSpace n) := by
    simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hY_sm 0).2.1
  have hpnY_sm := ap_smoothOnHalfSpaceW9_partialNormalH hY_sm
  have hpnY_cont : ContinuousOn (partialNormalH Y) (HalfSpace n) := by
    simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hpnY_sm 0).2.1
  have hint1 : MeasureTheory.IntegrableOn (fun y => partialNormalH f y * starRingEnd ℂ (Y y))
      (HalfSpace n) MeasureTheory.volume :=
    ap_integrableOn_halfSpace_of_continuousOn_vanish
      (hpnf_cont.mul (Complex.conjCLE.continuous.comp_continuousOn hY_cont))
      hf_cs.isCompact fun y hyH hyK => by
        simp [ap_partialNormalH_eq_zero_of_notMem_tsupport hyH hyK]
  have hint2 : MeasureTheory.IntegrableOn (fun y => f y * starRingEnd ℂ (partialNormalH Y y))
      (HalfSpace n) MeasureTheory.volume :=
    ap_integrableOn_halfSpace_of_continuousOn_vanish
      (hf_cont.mul (Complex.conjCLE.continuous.comp_continuousOn hpnY_cont))
      hf_cs.isCompact fun y _ hyK => by
        simp [image_eq_zero_of_notMem_tsupport hyK]
  have hint1_op : MeasureTheory.IntegrableOn (fun y => partialNormalH f y * starRingEnd ℂ (Y y))
      (HalfSpaceOpen n) MeasureTheory.volume :=
    hint1.mono_set (C87.halfSpaceOpen_subset_closed (2 * n - 1))
  have hint2_op : MeasureTheory.IntegrableOn (fun y => f y * starRingEnd ℂ (partialNormalH Y y))
      (HalfSpaceOpen n) MeasureTheory.volume :=
    hint2.mono_set (C87.halfSpaceOpen_subset_closed (2 * n - 1))
  have heq_open :
      (∫ y in HalfSpaceOpen n, C87.partialNormal g y) =
        ∫ y in HalfSpaceOpen n,
          partialNormalH f y * starRingEnd ℂ (Y y) + f y * starRingEnd ℂ (partialNormalH Y y) :=
    MeasureTheory.setIntegral_congr_fun (C87.isOpen_halfSpaceOpen (2 * n - 1)).measurableSet
      fun y hy => hg_deriv y (C87.halfSpaceOpen_subset_closed (2 * n - 1) hy)
  rw [heq_open, MeasureTheory.integral_add hint1_op hint2_op,
    ap_setIntegral_halfSpaceOpen_eq_halfSpace, ap_setIntegral_halfSpaceOpen_eq_halfSpace] at htot0
  exact eq_neg_of_add_eq_zero_right htot0

end SchwartzAndBessel

/-! ## 4. Chart integral, `DpqW9`, and `chartD2` Leibniz helpers -/

private lemma ap_memLp_of_smoothOnHalfSpaceW9 {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf_sm : SmoothOnHalfSpaceW9 Set.univ f) (hf_cs : HasCompactSupport f) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  have hcont : ContinuousOn f (HalfSpace n) := by
    simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hf_sm 0).2.1
  have hmeas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    hcont.aestronglyMeasurable (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  let K : Set (C87.ChartSpace n) := tsupport f
  have hHK : IsCompact (HalfSpace n ∩ K) :=
    hf_cs.isCompact.inter_left (C87.isClosed_halfSpaceClosed (2 * n - 1))
  have hi1 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
      (HalfSpace n ∩ K) MeasureTheory.volume :=
    ((hcont.norm.pow 2).mono Set.inter_subset_left).integrableOn_compact hHK
  have hi2 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
      (HalfSpace n \ K) MeasureTheory.volume := by
    refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
      (s := HalfSpace n \ K)).congr_fun (fun y hy => ?_)
      ((C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet.diff
        (isClosed_tsupport f).measurableSet)
    simp [image_eq_zero_of_notMem_tsupport hy.2]
  change MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2) (HalfSpace n) MeasureTheory.volume
  rw [← Set.inter_union_sdiff (HalfSpace n) K]
  exact hi1.union hi2

private lemma ap_sum_range_two_mul_eq (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), g i = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

private lemma ap_cnToChart_norm_sq {n : ℕ} (hn : 1 ≤ n) (v : Cn n) :
    ‖(C87.cnToChartCLE hn v).1‖ ^ 2 + ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  set g : ℕ → ℝ := fun m => if h : m / 2 < n then
      (if m % 2 = 0 then (v ⟨m / 2, h⟩).re ^ 2 else (v ⟨m / 2, h⟩).im ^ 2) else 0
  have h1 : ‖(C87.cnToChartCLE hn v).1‖ ^ 2 = ∑ m ∈ Finset.range (2 * n - 1), g m := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα : α.val / 2 < n := by have := α.isLt; omega
    simp only [g, hα, ↓reduceDIte]
    by_cases hm : α.val % 2 = 0
    · simp [C87.cnToChartCLE, C87.cnToChartLinearEquiv, hm, sq_abs]
    · simp [C87.cnToChartCLE, C87.cnToChartLinearEquiv, hm, sq_abs]
  have h2 : ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = g (2 * n - 1) := by
    have hlt : (2 * n - 1) / 2 < n := by omega
    have hodd : ¬ (2 * n - 1) % 2 = 0 := by omega
    have hk : (⟨(2 * n - 1) / 2, hlt⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by simp only; omega)
    simp only [g, hlt, ↓reduceDIte, hodd, ↓reduceIte, hk]
    simp [C87.cnToChartCLE, C87.cnToChartLinearEquiv, sq_abs]
  have h3 : ‖v‖ ^ 2 = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun k => g (2 * k) + g (2 * k + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : (2 * k.val) / 2 < n := by have := k.isLt; omega
    have hk2 : (2 * k.val + 1) / 2 < n := by have := k.isLt; omega
    have he1 : (⟨(2 * k.val) / 2, hk1⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    have he2 : (⟨(2 * k.val + 1) / 2, hk2⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    have hm1 : (2 * k.val) % 2 = 0 := by omega
    have hm2 : ¬ (2 * k.val + 1) % 2 = 0 := by omega
    simp only [g, hk1, hk2, ↓reduceDIte, he1, he2, hm1, hm2, ↓reduceIte]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, h2, h3, ← Finset.sum_range_succ, show 2 * n - 1 + 1 = 2 * n by omega,
    ap_sum_range_two_mul_eq]

private lemma ap_integral_set_eq_chart {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {A : Set (Cn n)} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ sys.Uc) (I : Cn n → ℂ) :
    (∫ z in A, I z ∂S.dVg) =
      ∫ y in sys.Ψ '' A, I (sys.Ψinv y) * (sys.tildeKappa y : ℂ) := by
  have hmp : MeasureTheory.MeasurePreserving (C87.cnToChartCLE S.hn)
      (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) MeasureTheory.volume :=
    Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq _ (ap_cnToChart_norm_sq S.hn)
  have hκmeas : AEMeasurable (fun x => ENNReal.ofReal (S.kappa x))
      ((MeasureTheory.volume : MeasureTheory.Measure (Cn n)).restrict A) := by
    have hc : ContinuousOn S.kappa A :=
      S.contDiffOn_kappa.continuousOn.mono (hA_sub.trans sys.Uc_sub_Nhd)
    exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable hA_meas
  have hκnn : ∀ x ∈ A, 0 ≤ S.kappa x := fun x hx =>
    (S.kappa_pos (sys.Uc_sub_Nhd (hA_sub hx))).le
  have : (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).IsAddHaarMeasure)
  exact Catlin.Cited.changeOfVariables_withDensity_equiv_complex
    (μE := (MeasureTheory.volume : MeasureTheory.Measure (Cn n)))
    (μF := (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
    (C87.cnToChartCLE S.hn) hmp sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
    sys.mapsTo_Ψ sys.mapsTo_Ψinv sys.left_inv (fun y hy => sys.right_inv hy)
    hA_meas hA_sub hκmeas hκnn I

private lemma ap_untildifyForm_apply_of_mem {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q') {z : Cn n} (hz : z ∈ sys.Uc) :
    untildifyForm sys f z =
      sys.ofCoeff (PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) z := by
  unfold untildifyForm
  split_ifs
  rfl

private lemma ap_untildifyForm_apply_of_notMem {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q') {z : Cn n} (hz : z ∉ sys.Uc) :
    untildifyForm sys f z = 0 := by
  unfold untildifyForm
  split_ifs
  rfl

private lemma ap_coeffIJ_untildifyForm {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q') {z : Cn n} (hz : z ∈ sys.Uc)
    (I : MultiIdx n p') (J : MultiIdx n q') :
    sys.coeffIJ (untildifyForm sys f) I J z = f (I, J) (sys.Ψ z) := by
  change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z) (untildifyForm sys f z)) I J = _
  rw [ap_untildifyForm_apply_of_mem sys f hz]
  change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z)
    (C87.ofFrameCoeff (fun b => sys.L b z)
      (PQForm.ofCoeff (fun I' J' w => f (I', J') (sys.Ψ w)) z))) I J = _
  rw [C87.frameCoeff_ofFrameCoeff (sys.orthonormal_L hz).det_frameMatrix_ne_zero]
  exact congrFun (PQForm.coeff_ofCoeff (fun I' J' w => f (I', J') (sys.Ψ w)) I J) z

private lemma ap_tildeVec_untildifyForm {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q') (a : FormIdx n p' q')
    {y : C87.ChartSpace n} (hyUc : y ∈ sys.Ψ '' sys.Uc) (hy_le : y.2 ≤ 0) :
    tildeVec sys (untildifyForm sys f) a y = f a y := by
  rcases a with ⟨I, J⟩
  have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
  have hdef : tildeVec sys (untildifyForm sys f) (I, J) y =
      sys.coeffIJ (untildifyForm sys f) I J (sys.Ψinv y) := by
    unfold tildeVec tildeCoeff
    split_ifs with h
    · rfl
    · exact absurd ⟨hyUc, hy_le⟩ h
  rw [hdef, ap_coeffIJ_untildifyForm sys f hzUc I J, sys.right_inv hyUc]

private lemma ap_tildeVec_eq_of_mem {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (u : PQForm n p' q') (a : FormIdx n p' q')
    {y : C87.ChartSpace n} (hyUc : y ∈ sys.Ψ '' sys.Uc) (hy_le : y.2 ≤ 0) :
    tildeVec sys u a y = sys.coeffIJ u a.1 a.2 (sys.Ψinv y) := by
  unfold tildeVec tildeCoeff
  split_ifs with h
  · rfl
  · exact absurd ⟨hyUc, hy_le⟩ h

private lemma ap_tildeVec_eq_zero_of_notMem {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (u : PQForm n p' q') (a : FormIdx n p' q')
    {y : C87.ChartSpace n} (hyUc : y ∉ sys.Ψ '' sys.Uc) :
    tildeVec sys u a y = 0 := by
  unfold tildeVec tildeCoeff
  split_ifs with h
  · exact absurd h.1 hyUc
  · rfl

private lemma ap_smoothUpToBoundaryW9_mono {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω O O' : Set (Cn n)} (hsub : O' ⊆ O)
    {f : Cn n → F} (hf : SmoothUpToBoundaryW9 Ω O f) :
    SmoothUpToBoundaryW9 Ω O' f := by
  intro k
  obtain ⟨hcd, hcont, hder⟩ := hf k
  refine ⟨hcd.mono (Set.inter_subset_inter_left Ω hsub),
    hcont.mono (Set.inter_subset_inter_left (closure Ω) hsub), fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
  exact ⟨Dm, hDm_cont.mono (Set.inter_subset_inter_left (closure Ω) hsub),
    fun z hz => hDm_eq z ⟨hsub hz.1, hz.2⟩⟩

private lemma ap_vartheta_eq_zero_of_notMem {n p q : ℕ} (S : Setting n)
    {K : Set (Cn n)} (hK : IsClosed K) {u : PQForm n p q}
    (hzero : ∀ z ∈ closure S.Ω, z ∉ K → u z = 0)
    {z : Cn n} (hzΩ : z ∈ S.Ω) (hzK : z ∉ K) :
    S.vartheta u z = 0 := by
  cases q with
  | zero =>
    rw [S.vartheta_zero_deg]; rfl
  | succ r =>
    let tildeH : PQForm n p (r + 1) := fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
    have hopen : IsOpen (S.Ω ∩ Kᶜ) := S.isOpen_Ω.inter hK.isOpen_compl
    have hzU : z ∈ S.Ω ∩ Kᶜ := ⟨hzΩ, hzK⟩
    have hdz0 : ∀ I K' k, dzLim S.Ω k (PQForm.prependBar tildeH I k K') z = 0 := by
      intro I K' k
      rw [dzLim_eq_of_mem_open S.isOpen_Ω _ _ hzΩ]
      have hev : PQForm.prependBar tildeH I k K' =ᶠ[𝓝 z] 0 := by
        filter_upwards [hopen.mem_nhds hzU] with w hw
        have hw0 : u w = 0 := hzero w (subset_closure hw.1) hw.2
        have htH0 : tildeH w = 0 := by simp [tildeH, hw0, metricSharp_zero]
        by_cases hk : k ∈ K'.1
        · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, htH0, hk]
        · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, htH0,
            formCoeffExt_of_notMem _ hk]
      simp [dz, dzDir, hev.fderiv_eq]
    unfold Setting.vartheta
    have hinner0 : (FormFiber.ofCoeff fun I K' =>
        -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K') z) =
        (0 : FormFiber n p r) := by
      apply FormFiber.ext
      intro I K'
      simp [hdz0]
    rw [hinner0, metricFlat_zero, smul_zero]

private lemma ap_chartD2_mul_contDiff {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (ops : NormalAlgebraMatrixData n p q) {φ : C87.ChartSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h : ChartVec n p q) (hh : ∀ b, SmoothOnHalfSpaceW9 Set.univ (h b))
    (a : FormIdx n p (q - 1)) {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    chartD2 sys ops (fun b w => (φ w : ℂ) * h b w) a y =
      (commSymbol2 sys ops φ y).mulVec (fun b => h b y) a +
        (φ y : ℂ) * chartD2 sys ops h a y := by
  have hφc : ContDiff ℝ ∞ (fun w => (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hpn_φ : C87.partialNormal (fun w => (φ w : ℂ)) y =
      ((C87.partialNormal φ y : ℝ) : ℂ) := by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hφ.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ φ) y (0, 1) = _
    rw [hcomp]
    rfl
  have hpt_φ : ∀ i : Fin (2 * n - 1),
      C87.partialTangential i (fun w => (φ w : ℂ)) y =
        ((C87.partialTangential i φ y : ℝ) : ℂ) := fun i => by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hφ.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ φ) y (C87.tangentialUnit i) = _
    rw [hcomp]
    rfl
  have hpn : ∀ b, partialNormalH (fun w => (φ w : ℂ) * h b w) y =
      ((C87.partialNormal φ y : ℝ) : ℂ) * h b y + (φ y : ℂ) * partialNormalH (h b) y := fun b => by
    rw [ap_partialNormalH_mul_contDiff hφc (hh b) hy, hpn_φ]
  have hpt : ∀ i b, partialTangentialH i (fun w => (φ w : ℂ) * h b w) y =
      ((C87.partialTangential i φ y : ℝ) : ℂ) * h b y + (φ y : ℂ) * partialTangentialH i (h b) y :=
    fun i b => by rw [ap_partialTangentialH_mul_contDiff i hφc (hh b) hy, hpt_φ i]
  have hcm_entry : ∀ b, commSymbol2 sys ops φ y a b =
      (sys.aFn y : ℂ) * ((C87.partialNormal φ y : ℝ) : ℂ) * normalMatrixS2 n p q a b +
        ∑ i : Fin (2 * n - 1), ((C87.partialTangential i φ y : ℝ) : ℂ) * ops.D2 i y a b := fun b => by
    simp only [commSymbol2, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
  have hcomm_vec : (commSymbol2 sys ops φ y).mulVec (fun b => h b y) a =
      (sys.aFn y : ℂ) * ∑ b : FormIdx n p q,
          normalMatrixS2 n p q a b * (((C87.partialNormal φ y : ℝ) : ℂ) * h b y) +
        ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
          ops.D2 i y a b * (((C87.partialTangential i φ y : ℝ) : ℂ) * h b y) := by
    simp only [Matrix.mulVec, dotProduct, hcm_entry, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hcomm_vec]
  simp only [chartD2, Matrix.mulVec, dotProduct, hpn, hpt]
  simp only [mul_add, Finset.sum_add_distrib]
  have hS2 :
      (sys.aFn y : ℂ) * ∑ b : FormIdx n p q,
          normalMatrixS2 n p q a b * ((φ y : ℂ) * partialNormalH (h b) y) =
        (φ y : ℂ) * ((sys.aFn y : ℂ) *
          ∑ b : FormIdx n p q, normalMatrixS2 n p q a b * partialNormalH (h b) y) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hD2 :
      (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
          ops.D2 i y a b * ((φ y : ℂ) * partialTangentialH i (h b) y)) =
        (φ y : ℂ) * ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
          ops.D2 i y a b * partialTangentialH i (h b) y := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hD20 :
      (∑ b : FormIdx n p q, ops.D2_0 y a b * ((φ y : ℂ) * h b y)) =
        (φ y : ℂ) * ∑ b : FormIdx n p q, ops.D2_0 y a b * h b y := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hS2, hD2, hD20]
  ring

/-! ## 5. Support, cutoff-chain, and chart `L²`-pairing helpers -/

private lemma ap_scalarTangentialNorm_congr_halfSpace {n : ℕ} (s : ℝ)
    {f₁ f₂ : C87.ChartSpace n → ℂ} (heq : Set.EqOn f₁ f₂ (HalfSpace n)) :
    scalarTangentialNorm s f₁ = scalarTangentialNorm s f₂ := by
  unfold scalarTangentialNorm
  rw [scalarTangentialNormSq_congr_halfSpace s heq]

private lemma ap_vecTangentialNorm_congr_halfSpace {n p' q' : ℕ} (s : ℝ)
    {f₁ f₂ : ChartVec n p' q'} (heq : ∀ a, Set.EqOn (f₁ a) (f₂ a) (HalfSpace n)) :
    vecTangentialNorm s f₁ = vecTangentialNorm s f₂ := by
  unfold vecTangentialNorm vecTangentialNormSq
  congr 1
  refine Finset.sum_congr rfl fun a _ => scalarTangentialNormSq_congr_halfSpace s (heq a)

private lemma ap_memLp_finset_sum {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {ι : Type*} (S : Finset ι) (F : ι → α → ℂ)
    (hF : ∀ i ∈ S, MeasureTheory.MemLp (F i) 2 μ) :
    MeasureTheory.MemLp (fun y => ∑ i ∈ S, F i y) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun y : α => ∑ i ∈ (∅ : Finset ι), F i y) = 0 := by funext _; simp
    rw [h0]
    exact MeasureTheory.MemLp.zero
  | @insert i S' hi ih =>
    have h1 := hF i (Finset.mem_insert_self i S')
    have h2 := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hadd : (fun y => ∑ j ∈ insert i S', F j y) = fun y => (F i + fun z => ∑ j ∈ S', F j z) y := by
      funext y
      simp [Finset.sum_insert hi]
    rw [hadd]
    exact h1.add h2

private lemma ap_tildeChi_eq_one_of_mem_tsupport_tildeZeta {n p q m : ℕ}
    {fs : familyStanding n p q} {ac : admissibleConstants fs m} {σ : ℝ}
    (ao : ampObjects ac σ) {k : ℕ} (hk : k ≤ m) {y : C87.ChartSpace n}
    (hy : y ∈ tsupport (ao.tildeZetaFn k)) :
    ac.tildeChi y = 1 := by
  have hth : ac.theta y = 1 := ao.theta_eq_one_on_tsupport_tildeZeta hk hy
  have hth_mem : y ∈ tsupport ac.theta :=
    subset_tsupport ac.theta (Function.mem_support.mpr (by rw [hth]; exact one_ne_zero))
  have hchi : ac.chi y = 1 := ac.chi_eq_one y hth_mem
  have hchi_mem : y ∈ tsupport ac.chi :=
    subset_tsupport ac.chi (Function.mem_support.mpr (by rw [hchi]; exact one_ne_zero))
  exact ac.tildeChi_eq_one y hchi_mem

private lemma ap_tildeZeta_prev_eq_one {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {y : C87.ChartSpace n}
    (hy : y ∈ tsupport (ao.tildeZetaFn k)) :
    ao.tildeZetaFn (k - 1) y = 1 := by
  classical
  let sys := fs.st.stdSys
  obtain ⟨U, _, hU_sub, hU_one⟩ := ao.zeta_nested k hk1 hkm
  have hK_Uc : tsupport (ao.zeta k) ⊆ sys.Uc :=
    (ao.tsupport_zeta_sub k hkm).trans ao.hσ.shellS_subset_Uc
  have hK_comp : IsCompact (sys.Ψ '' tsupport (ao.zeta k)) :=
    (ao.compactSupport_zeta k hkm).isCompact.image_of_continuousOn
      (sys.smooth_Ψ.continuousOn.mono hK_Uc)
  have hsupp : Function.support (ao.tildeZetaFn k) ⊆ sys.Ψ '' tsupport (ao.zeta k) := by
    intro w hw
    rw [Function.mem_support] at hw
    by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
    · have hne : ao.zeta k (sys.Ψinv w) ≠ 0 := by
        have hw' : (if w ∈ sys.Ψ '' sys.Uc then ao.zeta k (sys.Ψinv w) else 0) ≠ 0 := hw
        split_ifs at hw'
        exact hw'
      exact ⟨sys.Ψinv w, subset_tsupport (ao.zeta k) (Function.mem_support.mpr hne),
        sys.right_inv hwUc⟩
    · refine absurd ?_ hw
      change (if w ∈ sys.Ψ '' sys.Uc then ao.zeta k (sys.Ψinv w) else 0) = 0
      split_ifs
      rfl
  have hts : tsupport (ao.tildeZetaFn k) ⊆ sys.Ψ '' tsupport (ao.zeta k) :=
    closure_minimal hsupp hK_comp.isClosed
  obtain ⟨z, hzK, rfl⟩ := hts hy
  have hzUc : z ∈ sys.Uc := hK_Uc hzK
  have hyUc : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hzUc, rfl⟩
  change (if sys.Ψ z ∈ sys.Ψ '' sys.Uc then ao.zeta (k - 1) (sys.Ψinv (sys.Ψ z)) else 0) = 1
  split_ifs
  rw [sys.left_inv z hzUc]
  exact hU_one z (hU_sub hzK)

private lemma ap_contDiff_kInvZeta {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk : k ≤ m) :
    ContDiff ℝ ∞ (fun y => ((fs.st.stdSys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℂ)) ∧
      ContDiff ℝ ∞ (fun y => (fs.st.stdSys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y) := by
  let sys := fs.st.stdSys
  have htz_cd : ContDiff ℝ ∞ (ao.tildeZetaFn k) :=
    (ao.tildeZeta_mem_sigmaClass k hk 0).2.2.2.2.1
  have htz_sub : tsupport (ao.tildeZetaFn k) ⊆ sys.Ψ '' sys.Uc :=
    (ao.tsupport_tildeZeta_sub_shellS hk).trans (Set.image_mono ao.hσ.shellS_subset_Uc)
  have hkR_inv : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y)⁻¹) (sys.Ψ '' sys.Uc) :=
    sys.contDiffOn_tildeKappa.inv fun y hy => (sys.tildeKappa_pos hy).ne'
  have hk_inv0 : ContDiffOn ℝ ∞ (fun y => (((sys.tildeKappa y)⁻¹ : ℝ) : ℂ)) (sys.Ψ '' sys.Uc) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hkR_inv
  have hk_inv : ContDiffOn ℝ ∞ (fun y => ((sys.tildeKappa y)⁻¹ : ℂ)) (sys.Ψ '' sys.Uc) := by
    simpa only [Complex.ofReal_inv] using hk_inv0
  have hcdC : ContDiff ℝ ∞ (fun y => ((sys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℂ)) := by
    have heq : (fun y => ((sys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℂ)) =
        tildeChiMul (ao.tildeZetaFn k) (fun y => ((sys.tildeKappa y)⁻¹ : ℂ)) := by
      funext y
      simp [tildeChiMul]
      ring
    rw [heq]
    exact ap_contDiff_tildeChiMul_of_open htz_cd sys.isOpen_image htz_sub hk_inv
  have hcdR : ContDiff ℝ ∞ (fun y => (sys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y) := by
    have heq : (fun y => (sys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y) =
        fun y => Complex.reCLM ((sys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℂ) := by
      funext y
      simp
    rw [heq]
    exact Complex.reCLM.contDiff.comp hcdC
  exact ⟨hcdC, hcdR⟩

private lemma ap_zeta_commBessel_tildeChiMul_eqOn {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} (s : ℝ) (b h ζ : C87.ChartSpace n → ℂ)
    (hh : ∀ w ∈ HalfSpace n, ac.tildeChi w ≠ 1 → h w = 0)
    (hζ : ∀ w ∈ HalfSpace n, ac.tildeChi w ≠ 1 → ζ w = 0) :
    Set.EqOn (fun y => ζ y * commBessel s b h y)
      (fun y => ζ y * commBessel s (tildeChiMul ac.tildeChi b) h y) (HalfSpace n) := by
  have hmul : Set.EqOn (fun w => tildeChiMul ac.tildeChi b w * h w) (fun w => b w * h w)
      (HalfSpace n) := by
    intro w hw
    by_cases h1 : ac.tildeChi w = 1
    · simp [tildeChiMul, h1]
    · simp [hh w hw h1]
  intro y hy
  dsimp only
  by_cases h1 : ac.tildeChi y = 1
  · unfold commBessel
    rw [eqOn_tangentialBessel_halfSpace s hmul hy]
    simp [tildeChiMul, h1]
  · simp [hζ y hy h1]

private lemma ap_commBesselMatrix_eq_sum {n p₁ q₁ p₂ q₂ : ℕ} (s : ℝ)
    (B : C87.ChartSpace n → Matrix (FormIdx n p₁ q₁) (FormIdx n p₂ q₂) ℂ)
    (f : ChartVec n p₂ q₂) (a : FormIdx n p₁ q₁) (y : C87.ChartSpace n) :
    commBesselMatrix s B f a y = ∑ b : FormIdx n p₂ q₂, commBessel s (fun w => B w a b) (f b) y :=
  rfl

private lemma ap_partialNormalH_eq_zero_of_vanish {n : ℕ} {K : Set (C87.ChartSpace n)}
    (hK : IsClosed K) {f : C87.ChartSpace n → ℂ}
    (hvan : ∀ y ∈ HalfSpace n, y ∉ K → f y = 0)
    {y : C87.ChartSpace n} (hyH : y ∈ HalfSpace n) (hyK : y ∉ K) :
    partialNormalH f y = 0 := by
  have hopen : IsOpen Kᶜ := hK.isOpen_compl
  have heq : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ)) f (Kᶜ ∩ HalfSpace n) :=
    fun x hw => (hvan x hw.2 hw.1).symm
  have hfd := fderivHalfSpace_eq_of_ext hopen contDiffOn_const heq hyK hyH
  simp [partialNormalH, hfd]

private lemma ap_partialTangentialH_eq_zero_of_vanish {n : ℕ} (i : Fin (2 * n - 1))
    {K : Set (C87.ChartSpace n)} (hK : IsClosed K) {f : C87.ChartSpace n → ℂ}
    (hvan : ∀ y ∈ HalfSpace n, y ∉ K → f y = 0)
    {y : C87.ChartSpace n} (hyH : y ∈ HalfSpace n) (hyK : y ∉ K) :
    partialTangentialH i f y = 0 := by
  have hopen : IsOpen Kᶜ := hK.isOpen_compl
  have heq : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ)) f (Kᶜ ∩ HalfSpace n) :=
    fun x hw => (hvan x hw.2 hw.1).symm
  have hfd := fderivHalfSpace_eq_of_ext hopen contDiffOn_const heq hyK hyH
  simp [partialTangentialH, hfd]

private lemma ap_chartD2_eqOn_tildeChi {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} (_hV_Uc : fs.st.V ⊆ fs.st.stdSys.Uc)
    {h : ChartVec n p q}
    (hh_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (h b))
    (hh_van : ∀ b, ∀ y ∈ HalfSpace n, y ∉ tsupport ac.chi → h b y = 0) (a : FormIdx n p (q - 1)) :
    let sys := fs.st.stdSys
    let tilde_a : C87.ChartSpace n → ℂ := tildeChiMul ac.tildeChi (fun w => (sys.aFn w : ℂ))
    let tilde_D2 : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
      fun i => tildeChiMulMatrix ac.tildeChi (ac.ops.D2 i)
    let tilde_D2_0 : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
      tildeChiMulMatrix ac.tildeChi ac.ops.D2_0
    let F : C87.ChartSpace n → ℂ := fun y =>
      tilde_a y * (normalMatrixS2 n p q).mulVec (fun b => partialNormalH (h b) y) a +
        (∑ i : Fin (2 * n - 1), (tilde_D2 i y).mulVec (fun b => partialTangentialH i (h b) y) a) +
        (tilde_D2_0 y).mulVec (fun b => h b y) a
    Set.EqOn (chartD2 sys ac.ops h a) F (HalfSpace n) ∧
      SmoothOnHalfSpaceW9 Set.univ F ∧
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → F y = 0) := by
  intro sys tilde_a tilde_D2 tilde_D2_0 F
  have hfa_on : ContDiffOn ℝ ∞ (fun w => (sys.aFn w : ℂ)) (sys.Ψ '' sys.Uc) := by
    change ContDiffOn ℝ ∞ (Complex.ofRealCLM ∘ sys.aFn) (sys.Ψ '' sys.Uc)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn
  have hta_cd : ContDiff ℝ ∞ tilde_a := ac.contDiff_tildeChiMul_of_Uc hfa_on
  have htD2_cd : ∀ i a' b', ContDiff ℝ ∞ (fun y => tilde_D2 i y a' b') := fun i a' b' =>
    ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.1 i a' b')
  have htD20_cd : ∀ a' b', ContDiff ℝ ∞ (fun y => tilde_D2_0 y a' b') := fun a' b' =>
    ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.2.1 a' b')
  have hpnh_van : ∀ b, ∀ y ∈ HalfSpace n, y ∉ tsupport ac.chi → partialNormalH (h b) y = 0 :=
    fun b y hyH hyK => ap_partialNormalH_eq_zero_of_vanish (isClosed_tsupport ac.chi)
      (hh_van b) hyH hyK
  have hpth_van : ∀ i b, ∀ y ∈ HalfSpace n, y ∉ tsupport ac.chi →
      partialTangentialH i (h b) y = 0 :=
    fun i b y hyH hyK => ap_partialTangentialH_eq_zero_of_vanish i (isClosed_tsupport ac.chi)
      (hh_van b) hyH hyK
  refine ⟨fun y hyH => ?_, ?_, ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun y hyH hyK => ?_⟩⟩
  · by_cases hyC : y ∈ tsupport ac.chi
    · have htc : ac.tildeChi y = 1 := ac.tildeChi_eq_one y hyC
      simp only [chartD2, F, tilde_a, tilde_D2, tilde_D2_0, tildeChiMulMatrix, tildeChiMul, htc,
        Complex.ofReal_one, one_mul, Matrix.mulVec, dotProduct]
    · simp only [chartD2, F, Matrix.mulVec, dotProduct, hh_van _ y hyH hyC,
        hpnh_van _ y hyH hyC, hpth_van _ _ y hyH hyC, mul_zero, Finset.sum_const_zero, add_zero]
  · have ht1 : SmoothOnHalfSpaceW9 Set.univ
        (fun y => tilde_a y * (normalMatrixS2 n p q).mulVec (fun b => partialNormalH (h b) y) a) := by
      refine ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hta_cd) ?_
      refine ap_smoothOnHalfSpaceW9_sum Finset.univ fun b _ => ?_
      exact ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff contDiff_const)
        (ap_smoothOnHalfSpaceW9_partialNormalH (hh_sm b))
    have ht2 : SmoothOnHalfSpaceW9 Set.univ
        (fun y => ∑ i : Fin (2 * n - 1),
          (tilde_D2 i y).mulVec (fun b => partialTangentialH i (h b) y) a) := by
      refine ap_smoothOnHalfSpaceW9_sum Finset.univ fun i _ => ?_
      refine ap_smoothOnHalfSpaceW9_sum Finset.univ fun b _ => ?_
      exact ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff (htD2_cd i a b))
        (ap_smoothOnHalfSpaceW9_partialTangentialH i (hh_sm b))
    have ht3 : SmoothOnHalfSpaceW9 Set.univ
        (fun y => (tilde_D2_0 y).mulVec (fun b => h b y) a) := by
      refine ap_smoothOnHalfSpaceW9_sum Finset.univ fun b _ => ?_
      exact ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff (htD20_cd a b)) (hh_sm b)
    exact ap_smoothOnHalfSpaceW9_add (ap_smoothOnHalfSpaceW9_add ht1 ht2) ht3
  · simp only [F, Matrix.mulVec, dotProduct, hh_van _ y hyH hyK, hpnh_van _ y hyH hyK,
      hpth_van _ _ y hyH hyK, mul_zero, Finset.sum_const_zero, add_zero]

private lemma ap_l2Inner_chart_sub {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (v w₁ w₂ : PQForm n p' q')
    {K : Set (Cn n)} (hK_sub : K ⊆ sys.Uc)
    (hw₁_van : ∀ z ∈ S.Ω, z ∉ K → w₁ z = 0)
    (hw₂_van : ∀ z ∈ S.Ω, z ∉ K → w₂ z = 0)
    (R : ChartVec n p' q')
    (hR_eq : ∀ a : FormIdx n p' q',
      Set.EqOn (fun y => tildeVec sys w₁ a y - tildeVec sys w₂ a y) (R a) (HalfSpaceOpen n))
    (hR_zero : ∀ a : FormIdx n p' q', ∀ y ∈ HalfSpaceOpen n, y ∉ sys.Ψ '' sys.Uc → R a y = 0) :
    S.l2Inner v (w₁ - w₂) =
      ∫ y in HalfSpace n, ∑ a : FormIdx n p' q',
        tildeVec sys v a y * starRingEnd ℂ (R a y) * (sys.tildeKappa y : ℂ) := by
  have hΩUc_meas : MeasurableSet (S.Ω ∩ sys.Uc) :=
    (S.isOpen_Ω.inter sys.isOpen_Uc).measurableSet
  have hsub : S.l2Inner v (w₁ - w₂) =
      ∫ z in S.Ω ∩ sys.Uc, S.fiberInner z (v z) ((w₁ - w₂) z) ∂S.dVg := by
    unfold Setting.l2Inner
    rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet,
      ← MeasureTheory.integral_indicator hΩUc_meas]
    congr 1
    funext z
    by_cases hzΩ : z ∈ S.Ω
    · by_cases hzUc : z ∈ sys.Uc
      · simp [hzΩ, hzUc]
      · have hzK : z ∉ K := fun h => hzUc (hK_sub h)
        have h0 : (w₁ - w₂) z = 0 := by
          change w₁ z - w₂ z = 0
          rw [hw₁_van z hzΩ hzK, hw₂_van z hzΩ hzK, sub_zero]
        have hzero : S.fiberInner z (v z) ((w₁ - w₂) z) = 0 := by
          rw [h0]
          exact C87.fiberMetricInner_zero_right (S.G z) (v z)
        simp only [Set.mem_inter_iff, hzΩ, hzUc, and_false, Set.indicator_of_mem,
          Set.indicator_of_notMem, not_false_eq_true]
        exact hzero
    · simp [hzΩ]
  rw [hsub, ap_integral_set_eq_chart sys hΩUc_meas Set.inter_subset_right]
  have hΨ_op_eq : sys.Ψ '' (S.Ω ∩ sys.Uc) = sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzΩ, hzUc⟩, rfl⟩
      refine ⟨⟨z, hzUc, rfl⟩, ?_⟩
      change (sys.Ψ z).2 < 0
      rw [sys.last_eq_r z hzUc]
      exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc)).mp hzΩ
    · rintro ⟨hyUc, hyOp⟩
      have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
      have hzΩ : sys.Ψinv y ∈ S.Ω := by
        refine (S.isDefining_r.mem_iff (sys.Ψinv y) (sys.Uc_sub_Vr hzUc)).mpr ?_
        rw [← sys.last_eq_r (sys.Ψinv y) hzUc, sys.right_inv hyUc]
        exact hyOp
      exact ⟨sys.Ψinv y, ⟨hzΩ, hzUc⟩, sys.right_inv hyUc⟩
  have hΨ_op_meas : MeasurableSet (sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n) :=
    (sys.isOpen_image.inter (C87.isOpen_halfSpaceOpen (2 * n - 1))).measurableSet
  have heq_chart :
      (∫ y in sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n,
        S.fiberInner (sys.Ψinv y) (v (sys.Ψinv y)) ((w₁ - w₂) (sys.Ψinv y)) *
          (sys.tildeKappa y : ℂ)) =
      ∫ y in HalfSpaceOpen n, ∑ a : FormIdx n p' q',
        tildeVec sys v a y * starRingEnd ℂ (R a y) * (sys.tildeKappa y : ℂ) := by
    rw [← MeasureTheory.integral_indicator hΨ_op_meas,
      ← MeasureTheory.integral_indicator (C87.isOpen_halfSpaceOpen (2 * n - 1)).measurableSet]
    congr 1
    funext y
    by_cases hyOp : y ∈ HalfSpaceOpen n
    · by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
      · have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
        have hy_le : y.2 ≤ 0 := le_of_lt hyOp
        simp only [Set.mem_inter_iff, hyUc, hyOp, and_self, Set.indicator_of_mem]
        rw [sys.fiberInner_eq_orthoInner v (w₁ - w₂) hzUc]
        have hfc_sub : sys.formCoeff (w₁ - w₂) (sys.Ψinv y) =
            sys.formCoeff w₁ (sys.Ψinv y) - sys.formCoeff w₂ (sys.Ψinv y) := by
          change C87.frameCoeff (fun b => sys.L b (sys.Ψinv y)) (w₁ (sys.Ψinv y) - w₂ (sys.Ψinv y)) =
            C87.frameCoeff (fun b => sys.L b (sys.Ψinv y)) (w₁ (sys.Ψinv y)) -
              C87.frameCoeff (fun b => sys.L b (sys.Ψinv y)) (w₂ (sys.Ψinv y))
          have hneg : C87.frameCoeff (fun b => sys.L b (sys.Ψinv y)) (-w₂ (sys.Ψinv y)) =
              -C87.frameCoeff (fun b => sys.L b (sys.Ψinv y)) (w₂ (sys.Ψinv y)) := by
            simpa using C87.frameCoeff_smul (fun b => sys.L b (sys.Ψinv y)) (-1 : ℂ) (w₂ (sys.Ψinv y))
          rw [sub_eq_add_neg, C87.frameCoeff_add, hneg, sub_eq_add_neg]
        rw [hfc_sub]
        unfold C87.orthoInner
        have hsum_eq :
            (∑ I : MultiIdx n p', ∑ J : MultiIdx n q',
              FormFiber.coeff (sys.formCoeff v (sys.Ψinv y)) I J *
                starRingEnd ℂ (FormFiber.coeff (sys.formCoeff w₁ (sys.Ψinv y) -
                  sys.formCoeff w₂ (sys.Ψinv y)) I J)) =
            ∑ a : FormIdx n p' q', tildeVec sys v a y * starRingEnd ℂ (R a y) := by
          rw [← Fintype.sum_prod_type']
          refine Finset.sum_congr rfl fun a _ => ?_
          rcases a with ⟨I, J⟩
          dsimp only
          rw [FormFiber.coeff_sub, map_sub]
          change sys.coeffIJ v I J (sys.Ψinv y) *
              (starRingEnd ℂ (sys.coeffIJ w₁ I J (sys.Ψinv y)) -
                starRingEnd ℂ (sys.coeffIJ w₂ I J (sys.Ψinv y))) =
            tildeVec sys v (I, J) y * starRingEnd ℂ (R (I, J) y)
          rw [← ap_tildeVec_eq_of_mem sys v (I, J) hyUc hy_le,
            ← ap_tildeVec_eq_of_mem sys w₁ (I, J) hyUc hy_le,
            ← ap_tildeVec_eq_of_mem sys w₂ (I, J) hyUc hy_le, ← map_sub]
          exact congrArg (fun z => tildeVec sys v (I, J) y * starRingEnd ℂ z)
            (hR_eq (I, J) hyOp)
        rw [hsum_eq, Finset.sum_mul]
      · simp only [Set.mem_inter_iff, hyUc, hyOp, false_and, Set.indicator_of_notMem, not_false_eq_true,
          Set.indicator_of_mem]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [hR_zero a y hyOp hyUc]
    · simp [hyOp]
  rw [hΨ_op_eq, heq_chart, ap_setIntegral_halfSpaceOpen_eq_halfSpace]

private lemma ap_ampPairing_chart_comm {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    (hkm : k ≤ m) (hV_Uc : fs.st.V ⊆ fs.st.stdSys.Uc) (s : ℝ)
    (G : ChartVec n p q) (hG_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (G b))
    (hG_van : ∀ b y, y ∉ tsupport ac.chi → G b y = 0)
    (hG_K : ∀ b, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
      ∀ y ∈ HalfSpace n, y ∉ K → G b y = 0)
    (GN : ChartVec n p (q - 1))
    (hGN_eq : GN = fun a y => (normalMatrixS2 n p q).mulVec (fun b => G b y) a)
    (hGN_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (GN a))
    (hGN_van : ∀ a y, y ∉ tsupport ac.chi → GN a y = 0)
    (hGN_K : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
      ∀ y ∈ HalfSpace n, y ∉ K → GN a y = 0)
    (ΛG : ChartVec n p q) (hΛG_eq : ΛG = fun b y => tangentialBessel s (G b) y)
    (gv : ChartVec n p (q - 1))
    (hgv_zero_out : ∀ a w, w ∉ tsupport (ao.tildeZetaFn k) → gv a w = 0)
    (tilde_a : C87.ChartSpace n → ℂ)
    (hta_eq : tilde_a = tildeChiMul ac.tildeChi (fun w => (fs.st.stdSys.aFn w : ℂ)))
    (hta_cd : ContDiff ℝ ∞ tilde_a)
    (tilde_D2 : Fin (2 * n - 1) → C87.ChartSpace n →
      Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (htD2_eq : tilde_D2 = fun i => tildeChiMulMatrix ac.tildeChi (ac.ops.D2 i))
    (htD2_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => tilde_D2 i y a b))
    (tilde_D2_0 : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (htD20_eq : tilde_D2_0 = tildeChiMulMatrix ac.tildeChi ac.ops.D2_0)
    (htD20_cd : ∀ a b, ContDiff ℝ ∞ (fun y => tilde_D2_0 y a b))
    (b2_a : C87.ChartSpace n → ℂ)
    (hb2_eq : b2_a = tildeChiMul ac.tildeChi
      (fun w => ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ)))
    {a : FormIdx n p (q - 1)} {y : C87.ChartSpace n} (hyH : y ∈ HalfSpace n) :
    gv a y * starRingEnd ℂ
        (chartD2 fs.st.stdSys ac.ops ΛG a y -
          tangentialBessel s (chartD2 fs.st.stdSys ac.ops G a) y) =
      - (∑ i : Fin (2 * n - 1), gv a y * starRingEnd ℂ
          (commBesselMatrix s (tilde_D2 i) (fun b => partialTangentialH i (G b)) a y)) -
      gv a y * starRingEnd ℂ (commBesselMatrix s tilde_D2_0 G a y) -
      gv a y * starRingEnd ℂ (partialNormalH (commBessel s tilde_a (GN a)) y) +
      gv a y * starRingEnd ℂ (commBessel s b2_a (GN a) y) := by
  have hcdG_eq := ap_chartD2_eqOn_tildeChi hV_Uc hG_sm (fun b w _ hw => hG_van b w hw) a
  have hstep6 :
      gv a y * starRingEnd ℂ (chartD2 fs.st.stdSys ac.ops ΛG a y -
          tangentialBessel s (chartD2 fs.st.stdSys ac.ops G a) y) =
        - (∑ i : Fin (2 * n - 1), gv a y * starRingEnd ℂ
            (commBesselMatrix s (tilde_D2 i) (fun b => partialTangentialH i (G b)) a y)) -
        gv a y * starRingEnd ℂ (commBesselMatrix s tilde_D2_0 G a y) -
        gv a y * starRingEnd ℂ (commBessel s tilde_a (partialNormalH (GN a)) y) := by
    by_cases hy_tz : y ∈ tsupport (ao.tildeZetaFn k)
    · have htc : ac.tildeChi y = 1 := ap_tildeChi_eq_one_of_mem_tsupport_tildeZeta ao hkm hy_tz
      have ha_y : (fs.st.stdSys.aFn y : ℂ) = tilde_a y := by
        rw [hta_eq]; simp [tildeChiMul, htc]
      have hD2_y : ∀ i, ac.ops.D2 i y = tilde_D2 i y := fun i => by
        rw [htD2_eq]; ext a' b'; simp [tildeChiMulMatrix, htc]
      have hD20_y : ac.ops.D2_0 y = tilde_D2_0 y := by
        rw [htD20_eq]; ext a' b'; simp [tildeChiMulMatrix, htc]
      have hpnh_ΛG : ∀ b, partialNormalH (ΛG b) y = tangentialBessel s (partialNormalH (G b)) y :=
        fun b => by rw [hΛG_eq]; exact ap_tangentialBessel_partialNormalH_comm s (hG_sm b) (hG_K b) hyH
      have hpth_ΛG : ∀ i b, partialTangentialH i (ΛG b) y =
          tangentialBessel s (partialTangentialH i (G b)) y := fun i b => by
        rw [hΛG_eq]; exact ap_tangentialBessel_partialTangentialH_comm s i (hG_sm b) (hG_K b) hyH
      have hpnh_G_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (partialNormalH (G b)) := fun b =>
        ap_smoothOnHalfSpaceW9_partialNormalH (hG_sm b)
      have hpnh_G_K : ∀ b, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
          ∀ w ∈ HalfSpace n, w ∉ K → partialNormalH (G b) w = 0 := fun b =>
        ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w hwH hwK =>
          ap_partialNormalH_eq_zero_of_vanish (isClosed_tsupport ac.chi) (fun z _ hz => hG_van b z hz)
            hwH hwK⟩
      have hpth_G_sm : ∀ i b, SmoothOnHalfSpaceW9 Set.univ (partialTangentialH i (G b)) :=
        fun i b => ap_smoothOnHalfSpaceW9_partialTangentialH i (hG_sm b)
      have hGN_pnh_eq : ∀ w ∈ HalfSpace n,
          (normalMatrixS2 n p q).mulVec (fun b => partialNormalH (G b) w) a =
            partialNormalH (GN a) w := fun w hwH => by
        change (∑ b : FormIdx n p q, normalMatrixS2 n p q a b * partialNormalH (G b) w) = _
        rw [hGN_eq]
        symm
        have h1 := ap_partialNormalH_sum Finset.univ (F := fun b z => normalMatrixS2 n p q a b * G b z)
          (fun b _ => ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff contDiff_const) (hG_sm b))
          hwH
        have h2 : ∀ b ∈ (Finset.univ : Finset (FormIdx n p q)),
            partialNormalH (fun z => normalMatrixS2 n p q a b * G b z) w =
              normalMatrixS2 n p q a b * partialNormalH (G b) w := fun b _ =>
          ap_partialNormalH_const_mul _ (hG_sm b) hwH
        simpa [Matrix.mulVec, dotProduct, h2] using h1
      have hΛ_GN_pnh :
          (∑ b : FormIdx n p q, normalMatrixS2 n p q a b * tangentialBessel s (partialNormalH (G b)) y) =
            tangentialBessel s (partialNormalH (GN a)) y := by
        have hsum := ap_tangentialBessel_sum_halfSpace s Finset.univ
          (F := fun b z => normalMatrixS2 n p q a b * partialNormalH (G b) z)
          (fun b _ => ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff contDiff_const)
            (hpnh_G_sm b))
          (fun b _ => ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w hwH hwK => by
            simp [ap_partialNormalH_eq_zero_of_vanish (isClosed_tsupport ac.chi)
              (fun z _ hz => hG_van b z hz) hwH hwK]⟩) hyH
        have hcm : ∀ b, tangentialBessel s (fun z => normalMatrixS2 n p q a b * partialNormalH (G b) z) y =
            normalMatrixS2 n p q a b * tangentialBessel s (partialNormalH (G b)) y := fun b =>
          ap_tangentialBessel_const_mul_halfSpace s _ (hpnh_G_sm b) (hpnh_G_K b) hyH
        have heq_s2 : Set.EqOn (fun w => ∑ b : FormIdx n p q, normalMatrixS2 n p q a b * partialNormalH (G b) w)
            (partialNormalH (GN a)) (HalfSpace n) := fun w hwH => hGN_pnh_eq w hwH
        rw [← eqOn_tangentialBessel_halfSpace s heq_s2 hyH, hsum]
        exact Finset.sum_congr rfl fun b _ => (hcm b).symm
      have hcdG_Λ : tangentialBessel s (chartD2 fs.st.stdSys ac.ops G a) y =
          tangentialBessel s (fun w => tilde_a w * partialNormalH (GN a) w) y +
          (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            tangentialBessel s (fun w => tilde_D2 i w a b * partialTangentialH i (G b) w) y) +
          (∑ b : FormIdx n p q,
            tangentialBessel s (fun w => tilde_D2_0 w a b * G b w) y) := by
        have heq_G : Set.EqOn (chartD2 fs.st.stdSys ac.ops G a)
            (fun w => (tilde_a w * partialNormalH (GN a) w) +
              (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
                tilde_D2 i w a b * partialTangentialH i (G b) w) +
              (∑ b : FormIdx n p q, tilde_D2_0 w a b * G b w)) (HalfSpace n) := by
          intro w hwH
          have h1 := hcdG_eq.1 hwH
          dsimp only at h1
          have htD2_i : ∀ i, tildeChiMulMatrix ac.tildeChi (ac.ops.D2 i) = tilde_D2 i :=
            fun i => (congrFun htD2_eq i).symm
          rw [h1, hGN_pnh_eq w hwH, ← hta_eq, ← htD20_eq]
          simp only [htD2_i, Matrix.mulVec, dotProduct]
        have hsm1 : SmoothOnHalfSpaceW9 Set.univ (fun w => tilde_a w * partialNormalH (GN a) w) :=
          ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hta_cd)
            (ap_smoothOnHalfSpaceW9_partialNormalH (hGN_sm a))
        have hK1 : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
            ∀ w ∈ HalfSpace n, w ∉ K → tilde_a w * partialNormalH (GN a) w = 0 :=
          ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w hwH hwK => by
            simp [ap_partialNormalH_eq_zero_of_vanish (isClosed_tsupport ac.chi)
              (fun z _ hz => hGN_van a z hz) hwH hwK]⟩
        have hsm2i : ∀ i : Fin (2 * n - 1), SmoothOnHalfSpaceW9 Set.univ
            (fun w => ∑ b : FormIdx n p q, tilde_D2 i w a b * partialTangentialH i (G b) w) := fun i =>
          ap_smoothOnHalfSpaceW9_sum Finset.univ fun b _ =>
            ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff (htD2_cd i a b)) (hpth_G_sm i b)
        have hK2i : ∀ i : Fin (2 * n - 1), ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
            ∀ w ∈ HalfSpace n, w ∉ K →
              (∑ b : FormIdx n p q, tilde_D2 i w a b * partialTangentialH i (G b) w) = 0 := fun i =>
          ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w hwH hwK =>
            Finset.sum_eq_zero fun b _ => by
              simp [ap_partialTangentialH_eq_zero_of_vanish i (isClosed_tsupport ac.chi)
                (fun z _ hz => hG_van b z hz) hwH hwK]⟩
        have hsm2 : SmoothOnHalfSpaceW9 Set.univ
            (fun w => ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
              tilde_D2 i w a b * partialTangentialH i (G b) w) :=
          ap_smoothOnHalfSpaceW9_sum Finset.univ fun i _ => hsm2i i
        have hK2 : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
            ∀ w ∈ HalfSpace n, w ∉ K →
              (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
                tilde_D2 i w a b * partialTangentialH i (G b) w) = 0 :=
          ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w hwH hwK =>
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => by
              simp [ap_partialTangentialH_eq_zero_of_vanish i (isClosed_tsupport ac.chi)
                (fun z _ hz => hG_van b z hz) hwH hwK]⟩
        have hsm3 : SmoothOnHalfSpaceW9 Set.univ
            (fun w => ∑ b : FormIdx n p q, tilde_D2_0 w a b * G b w) :=
          ap_smoothOnHalfSpaceW9_sum Finset.univ fun b _ =>
            ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff (htD20_cd a b)) (hG_sm b)
        have hK3 : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
            ∀ w ∈ HalfSpace n, w ∉ K →
              (∑ b : FormIdx n p q, tilde_D2_0 w a b * G b w) = 0 :=
          ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w _ hwK =>
            Finset.sum_eq_zero fun b _ => by simp [hG_van b w hwK]⟩
        have hsm12 := ap_smoothOnHalfSpaceW9_add hsm1 hsm2
        have hK12 : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
            ∀ w ∈ HalfSpace n, w ∉ K →
              tilde_a w * partialNormalH (GN a) w +
                ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
                  tilde_D2 i w a b * partialTangentialH i (G b) w = 0 := by
          obtain ⟨Ka, hKac, hKavan⟩ := hK1
          obtain ⟨Kb, hKbc, hKbvan⟩ := hK2
          refine ⟨Ka ∪ Kb, hKac.union hKbc, fun w hwH hwK => ?_⟩
          rw [hKavan w hwH (fun h => hwK (Or.inl h)), hKbvan w hwH (fun h => hwK (Or.inr h)), add_zero]
        rw [eqOn_tangentialBessel_halfSpace s heq_G hyH]
        rw [ap_tangentialBessel_add_halfSpace s hsm12 hK12 hsm3 hK3 hyH]
        dsimp only
        rw [ap_tangentialBessel_add_halfSpace s hsm1 hK1 hsm2 hK2 hyH]
        dsimp only
        have hsum2 := ap_tangentialBessel_sum_halfSpace s Finset.univ
          (F := fun i w => ∑ b : FormIdx n p q, tilde_D2 i w a b * partialTangentialH i (G b) w)
          (fun i _ => hsm2i i) (fun i _ => hK2i i) hyH
        have hsum2b : ∀ i : Fin (2 * n - 1),
            tangentialBessel s
              (fun w => ∑ b : FormIdx n p q, tilde_D2 i w a b * partialTangentialH i (G b) w) y =
            ∑ b : FormIdx n p q,
              tangentialBessel s (fun w => tilde_D2 i w a b * partialTangentialH i (G b) w) y :=
          fun i => ap_tangentialBessel_sum_halfSpace s Finset.univ
            (F := fun b w => tilde_D2 i w a b * partialTangentialH i (G b) w)
            (fun b _ => ap_smoothOnHalfSpaceW9_mul
              (ap_smoothOnHalfSpaceW9_of_contDiff (htD2_cd i a b)) (hpth_G_sm i b))
            (fun b _ => ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w hwH hwK => by
              simp [ap_partialTangentialH_eq_zero_of_vanish i (isClosed_tsupport ac.chi)
                (fun z _ hz => hG_van b z hz) hwH hwK]⟩) hyH
        have hsum3 := ap_tangentialBessel_sum_halfSpace s Finset.univ
          (F := fun b w => tilde_D2_0 w a b * G b w)
          (fun b _ => ap_smoothOnHalfSpaceW9_mul
            (ap_smoothOnHalfSpaceW9_of_contDiff (htD20_cd a b)) (hG_sm b))
          (fun b _ => ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w _ hwK => by
            simp [hG_van b w hwK]⟩) hyH
        dsimp only at hsum2 hsum3
        rw [hsum2, hsum3]
        congr 1
        congr 1
        exact Finset.sum_congr rfl fun i _ => hsum2b i
      have hdiff_cd : chartD2 fs.st.stdSys ac.ops ΛG a y - tangentialBessel s (chartD2 fs.st.stdSys ac.ops G a) y =
          - (∑ i : Fin (2 * n - 1),
              commBesselMatrix s (tilde_D2 i) (fun b => partialTangentialH i (G b)) a y) -
            commBesselMatrix s tilde_D2_0 G a y -
            commBessel s tilde_a (partialNormalH (GN a)) y := by
        have hcdΛ : chartD2 fs.st.stdSys ac.ops ΛG a y =
            tilde_a y * tangentialBessel s (partialNormalH (GN a)) y +
            (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
              tilde_D2 i y a b * tangentialBessel s (partialTangentialH i (G b)) y) +
            (∑ b : FormIdx n p q, tilde_D2_0 y a b * tangentialBessel s (G b) y) := by
          have hΛG_y : ∀ b, ΛG b y = tangentialBessel s (G b) y := fun b =>
            congrFun (congrFun hΛG_eq b) y
          simp only [chartD2, Matrix.mulVec, dotProduct, ha_y, hD2_y, hD20_y, hpnh_ΛG, hpth_ΛG,
            hΛG_y]
          rw [← hΛ_GN_pnh]
        rw [hcdΛ, hcdG_Λ]
        simp only [ap_commBesselMatrix_eq_sum, commBessel]
        simp_rw [Finset.sum_sub_distrib]
        ring
      rw [hdiff_cd]
      simp only [map_sub, map_neg, map_sum, mul_sub, mul_neg, Finset.mul_sum]
    · simp [hgv_zero_out a y hy_tz]
  have hstep8 : commBessel s tilde_a (partialNormalH (GN a)) y =
      partialNormalH (commBessel s tilde_a (GN a)) y -
        commBessel s (C87.partialNormal tilde_a) (GN a) y := by
    have hprod_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => tilde_a w * GN a w) :=
      ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hta_cd) (hGN_sm a)
    have hprod_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ w ∈ HalfSpace n, w ∉ K → tilde_a w * GN a w = 0 :=
      ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w _ hw => by
        rw [hGN_van a w hw, mul_zero]⟩
    have hpn_prod : Set.EqOn (partialNormalH (fun w => tilde_a w * GN a w))
        (fun w => C87.partialNormal tilde_a w * GN a w + tilde_a w * partialNormalH (GN a) w)
        (HalfSpace n) := fun w hw => ap_partialNormalH_mul_contDiff hta_cd (hGN_sm a) hw
    have hterm1_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => C87.partialNormal tilde_a w * GN a w) :=
      ap_smoothOnHalfSpaceW9_mul
        (ap_smoothOnHalfSpaceW9_of_contDiff ((hta_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))
        (hGN_sm a)
    have hterm1_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ w ∈ HalfSpace n, w ∉ K → C87.partialNormal tilde_a w * GN a w = 0 :=
      ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w _ hw => by
        rw [hGN_van a w hw, mul_zero]⟩
    have hterm2_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => tilde_a w * partialNormalH (GN a) w) :=
      ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hta_cd)
        (ap_smoothOnHalfSpaceW9_partialNormalH (hGN_sm a))
    have hterm2_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ w ∈ HalfSpace n, w ∉ K → tilde_a w * partialNormalH (GN a) w = 0 :=
      ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w hwH hwK => by
        simp [ap_partialNormalH_eq_zero_of_vanish (isClosed_tsupport ac.chi)
          (fun z _ hz => hGN_van a z hz) hwH hwK]⟩
    have hΛ_GN_sm : SmoothOnHalfSpaceW9 Set.univ (tangentialBessel s (GN a)) :=
      ((fourierBasic (n := n) s 0 0).2.2.2 (GN a) (hGN_sm a) (hGN_K a)).1
    have hΛ_prod_sm : SmoothOnHalfSpaceW9 Set.univ
        (tangentialBessel s (fun w => tilde_a w * GN a w)) :=
      ((fourierBasic (n := n) s 0 0).2.2.2 (fun w => tilde_a w * GN a w) hprod_sm hprod_K).1
    have htaΛ_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => tilde_a w * tangentialBessel s (GN a) w) :=
      ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hta_cd) hΛ_GN_sm
    change commBessel s tilde_a (partialNormalH (GN a)) y =
      partialNormalH (fun w => tangentialBessel s (fun z => tilde_a z * GN a z) w -
        tilde_a w * tangentialBessel s (GN a) w) y -
        commBessel s (C87.partialNormal tilde_a) (GN a) y
    rw [ap_partialNormalH_sub hΛ_prod_sm htaΛ_sm hyH,
      ap_tangentialBessel_partialNormalH_comm s hprod_sm hprod_K hyH,
      eqOn_tangentialBessel_halfSpace s hpn_prod hyH,
      ap_tangentialBessel_add_halfSpace s hterm1_sm hterm1_K hterm2_sm hterm2_K hyH,
      ap_partialNormalH_mul_contDiff hta_cd hΛ_GN_sm hyH,
      ap_tangentialBessel_partialNormalH_comm s (hGN_sm a) (hGN_K a) hyH]
    unfold commBessel
    ring
  have hb1_eq_b2 : ∀ w, ac.tildeChi w = 1 → C87.partialNormal tilde_a w = b2_a w := by
    intro w htc
    have hw_tc : w ∈ tsupport ac.tildeChi :=
      subset_tsupport ac.tildeChi (Function.mem_support.mpr (by rw [htc]; exact one_ne_zero))
    have hw_im : w ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ac.tsupport_tildeChi_sub_Uc hw_tc
    have hfa_cdOn : ContDiffOn ℝ ∞ (fun z => (fs.st.stdSys.aFn z : ℂ)) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) := by
      change ContDiffOn ℝ ∞ (Complex.ofRealCLM ∘ fs.st.stdSys.aFn) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn fs.st.stdSys.contDiffOn_aFn
    have hfa_diff : DifferentiableAt ℝ (fun z => (fs.st.stdSys.aFn z : ℂ)) w :=
      (hfa_cdOn.differentiableOn (by simp) w hw_im).differentiableAt
        (fs.st.stdSys.isOpen_image.mem_nhds hw_im)
    have hfc_cd : ContDiff ℝ ∞ (fun z => (ac.tildeChi z : ℂ)) := by
      change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ac.tildeChi)
      exact Complex.ofRealCLM.contDiff.comp ac.smooth_tildeChi
    have hfc_diff : DifferentiableAt ℝ (fun z => (ac.tildeChi z : ℂ)) w :=
      hfc_cd.differentiable (by simp) w
    have hta_eq' : tilde_a = (fun z => (ac.tildeChi z : ℂ)) * (fun z => (fs.st.stdSys.aFn z : ℂ)) :=
      hta_eq
    have hmul := fderiv_mul hfc_diff hfa_diff
    have hfc_fd : fderiv ℝ (fun z => (ac.tildeChi z : ℂ)) w = 0 := by
      have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp w
        ((ac.smooth_tildeChi.differentiable (by simp) w).hasFDerivAt)).fderiv
      change fderiv ℝ (Complex.ofRealCLM ∘ ac.tildeChi) w = 0
      rw [hcomp, ac.fderiv_tildeChi_eq_zero_of_eq_one htc, ContinuousLinearMap.comp_zero]
    have hpn_fa : C87.partialNormal (fun z => (fs.st.stdSys.aFn z : ℂ)) w =
        ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ) := by
      have hfaR_diff : DifferentiableAt ℝ fs.st.stdSys.aFn w :=
        (fs.st.stdSys.contDiffOn_aFn.differentiableOn (by simp) w hw_im).differentiableAt
          (fs.st.stdSys.isOpen_image.mem_nhds hw_im)
      have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp w hfaR_diff.hasFDerivAt).fderiv
      change fderiv ℝ (Complex.ofRealCLM ∘ fs.st.stdSys.aFn) w (0, 1) = _
      rw [hcomp]
      rfl
    change (fderiv ℝ tilde_a w) (0, 1) = b2_a w
    rw [hta_eq', hmul]
    change (ac.tildeChi w : ℂ) * ((fderiv ℝ (fun z => (fs.st.stdSys.aFn z : ℂ)) w) (0, 1)) +
        (fs.st.stdSys.aFn w : ℂ) * ((fderiv ℝ (fun z => (ac.tildeChi z : ℂ)) w) (0, 1)) = _
    rw [hfc_fd, zero_apply, mul_zero, add_zero]
    change (ac.tildeChi w : ℂ) * C87.partialNormal (fun z => (fs.st.stdSys.aFn z : ℂ)) w = _
    rw [hpn_fa, htc, Complex.ofReal_one, one_mul, hb2_eq]
    simp [tildeChiMul, htc]
  have hgv_van : ∀ w, ac.tildeChi w ≠ 1 → gv a w = 0 := fun w hw =>
    hgv_zero_out a w fun hm => hw (ap_tildeChi_eq_one_of_mem_tsupport_tildeZeta ao hkm hm)
  have hcomm_b12 : gv a y * starRingEnd ℂ (commBessel s (C87.partialNormal tilde_a) (GN a) y) =
      gv a y * starRingEnd ℂ (commBessel s b2_a (GN a) y) := by
    have hmul_eq : Set.EqOn (fun w => C87.partialNormal tilde_a w * GN a w)
        (fun w => b2_a w * GN a w) (HalfSpace n) := by
      intro w _
      dsimp only
      by_cases htc : ac.tildeChi w = 1
      · rw [hb1_eq_b2 w htc]
      · have hnot : w ∉ tsupport ac.chi := fun h => htc (ac.tildeChi_eq_one w h)
        simp [hGN_van a w hnot]
    by_cases htc_y : ac.tildeChi y = 1
    · unfold commBessel
      rw [eqOn_tangentialBessel_halfSpace s hmul_eq hyH, hb1_eq_b2 y htc_y]
    · simp [hgv_van y htc_y]
  rw [hstep6, hstep8, map_sub, mul_sub, hcomm_b12]
  ring

private lemma ap_ampPairing_I10_I11 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hn : 1 ≤ n) (uNorm : ℝ) (huNorm_nn : 0 ≤ uNorm) (hν_nn : 0 ≤ ao.nuW)
    (hσ_inv_pow : (σ ^ k)⁻¹ ≤ (σ ^ (k + 1))⁻¹)
    (a0 a1 : ℝ) (ha0 : a0 = ((k - 1 : ℕ) : ℝ) * fs.st.ε)
    (ha1 : a1 = ((k - 1 : ℕ) : ℝ) * fs.st.ε - 1)
    (hcs_a0 : -a0 + c.s = fs.st.ε) (hcs_a1 : c.s + (-a1) - 1 = fs.st.ε)
    (hε_sub_le : fs.st.ε - 1 ≤ fs.st.ε)
    (hbetaG_nn : 0 ≤ c.betaG) (hCk3_nn : 0 ≤ c.Ck3) (hCk4_nn : 0 ≤ c.Ck4)
    (hGamma_nn : 0 ≤ c.GammaStar)
    (tilde_a : C87.ChartSpace n → ℂ)
    (hta_eq : tilde_a = tildeChiMul ac.tildeChi (fun w => (fs.st.stdSys.aFn w : ℂ)))
    (hta_cd : ContDiff ℝ ∞ tilde_a) (hta_cs : HasCompactSupport tilde_a)
    (b2_a : C87.ChartSpace n → ℂ)
    (hb2_eq : b2_a = tildeChiMul ac.tildeChi
      (fun w => ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ)))
    (hb2_cd : ContDiff ℝ ∞ b2_a) (hb2_cs : HasCompactSupport b2_a)
    (GN : ChartVec n p (q - 1)) (hGN_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (GN a))
    (hGN_van : ∀ a y, y ∉ tsupport ac.chi → GN a y = 0)
    (hGN_K : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
      ∀ y ∈ HalfSpace n, y ∉ K → GN a y = 0)
    (hGN_K_sub : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
      ∀ y ∈ HalfSpace n, y ∉ K → GN a y = 0)
    (hGN_bdry : ∀ a x', GN a (x', 0) = 0)
    (hGN_norm : vecTangentialNorm fs.st.ε GN ≤ ENNReal.ofReal (c.betaG * uNorm))
    (gv : ChartVec n p (q - 1))
    (hgv_mem : ∀ a, MeasureTheory.MemLp (gv a) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hgv_cs : ∀ a, HasCompactSupport (gv a))
    (hgv_bd : vecTangentialNorm a0 gv ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW))
    (hpn_gv_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (partialNormalH (gv a)))
    (hpn_gv_bd : vecTangentialNorm a1 (fun a => partialNormalH (gv a)) ≤
      ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW)) :
    let Y : ChartVec n p (q - 1) := fun a => commBessel c.s tilde_a (GN a)
    let commB11 : ChartVec n p (q - 1) := fun a => commBessel c.s b2_a (GN a)
    (∀ a, SmoothOnHalfSpaceW9 Set.univ (Y a) ∧
        MeasureTheory.MemLp (Y a) 2 (MeasureTheory.volume.restrict (HalfSpace n)) ∧
        (∀ m' : ℝ, scalarTangentialNorm m' (Y a) < ⊤)) ∧
      (∀ a x', Y a (x', 0) = 0) ∧
      (∀ a, MeasureTheory.MemLp (partialNormalH (gv a)) 2
        (MeasureTheory.volume.restrict (HalfSpace n))) ∧
      ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1),
          partialNormalH (gv a) y * starRingEnd ℂ (Y a y)‖ ≤
        c.betaG * (c.GammaStar * c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm ∧
      (∀ a, MeasureTheory.MemLp (commB11 a) 2
        (MeasureTheory.volume.restrict (HalfSpace n))) ∧
      ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1),
          gv a y * starRingEnd ℂ (commB11 a y)‖ ≤
        c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by
  let Y : ChartVec n p (q - 1) := fun a => commBessel c.s tilde_a (GN a)
  have hY_props : ∀ a, SmoothOnHalfSpaceW9 Set.univ (Y a) ∧
      MeasureTheory.MemLp (Y a) 2 (MeasureTheory.volume.restrict (HalfSpace n)) ∧
      (∀ m' : ℝ, scalarTangentialNorm m' (Y a) < ⊤) := fun a =>
    ap_commBessel_smooth_and_memLp hn c.s hta_cd hta_cs (hGN_sm a) (hGN_K a)
  have hY_bdry : ∀ a x', Y a (x', 0) = 0 := fun a x' => by
    have hprod_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => tilde_a w * GN a w) :=
      ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hta_cd) (hGN_sm a)
    have hprod_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ w ∈ HalfSpace n, w ∉ K → tilde_a w * GN a w = 0 :=
      ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun w _ hw => by
        rw [hGN_van a w hw, mul_zero]⟩
    have h1 := ((fourierBasic (n := n) c.s 0 0).2.2.2 (fun w => tilde_a w * GN a w)
      hprod_sm hprod_K).2.2.2.2.2.2.2 (fun x'' => by rw [hGN_bdry a x'', mul_zero]) x'
    have h2 := ((fourierBasic (n := n) c.s 0 0).2.2.2 (GN a) (hGN_sm a) (hGN_K a)).2.2.2.2.2.2.2
      (hGN_bdry a) x'
    change tangentialBessel c.s (fun w => tilde_a w * GN a w) (x', 0) -
        tilde_a (x', 0) * tangentialBessel c.s (GN a) (x', 0) = 0
    rw [h1, h2, mul_zero, sub_zero]
  have hpn_gv_mem : ∀ a, MeasureTheory.MemLp (partialNormalH (gv a)) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ap_memLp_halfSpace_of_vanish (hpn_gv_sm a)
      ⟨tsupport (gv a), (hgv_cs a).isCompact, fun y hyH hyK =>
        ap_partialNormalH_eq_zero_of_notMem_tsupport hyH hyK⟩
  have hY_bd : vecTangentialNorm (-a1) Y ≤ ENNReal.ofReal (c.GammaStar * (c.betaG * uNorm)) := by
    have hcm := (commutator hn c.s (-a1)).1 tilde_a hta_cd hta_cs
    have h1_dpq : (1 : ℝ) ≤ (ac.dpq : ℝ) := by exact_mod_cast ac.dpq_pos
    have hcg_nn : 0 ≤ commGamma c.s (-a1) tilde_a := commGamma_nonneg _ _ _
    have hpre_nn : 0 ≤ |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a1|) / 2 : ℝ) *
        commGamma c.s (-a1) tilde_a :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)) hcg_nn
    have hgam_le : |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a1|) / 2 : ℝ) *
        commGamma c.s (-a1) tilde_a ≤ c.GammaStar := by
      have hle_br : |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a1|) / 2 : ℝ) *
          commGamma c.s (-a1) tilde_a ≤
            ac.gammaBracketScalar c.s (-a1) (fun w => (fs.st.stdSys.aFn w : ℂ)) := by
        have hpre_nn' := hpre_nn
        rw [hta_eq] at hpre_nn' ⊢
        dsimp [admissibleConstants.gammaBracketScalar]
        calc |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a1|) / 2 : ℝ) *
              commGamma c.s (-a1) (tildeChiMul ac.tildeChi (fun w => (fs.st.stdSys.aFn w : ℂ)))
            = 1 * (|c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a1|) / 2 : ℝ) *
                commGamma c.s (-a1) (tildeChiMul ac.tildeChi (fun w => (fs.st.stdSys.aFn w : ℂ)))) :=
                (one_mul _).symm
          _ ≤ (ac.dpq : ℝ) * (|c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a1|) / 2 : ℝ) *
                commGamma c.s (-a1) (tildeChiMul ac.tildeChi (fun w => (fs.st.stdSys.aFn w : ℂ)))) :=
              mul_le_mul_of_nonneg_right h1_dpq hpre_nn'
          _ = (ac.dpq : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a1|) / 2 : ℝ) *
                commGamma c.s (-a1) (tildeChiMul ac.tildeChi (fun w => (fs.st.stdSys.aFn w : ℂ))) := by ring
      refine hle_br.trans ((le_ampConstGammaAt_aFn ac c.s (-a1)).trans ?_)
      exact ampConstGammaAt_le_GammaStar ac k c.s (Or.inr (Or.inr (by rw [ha1]; ring)))
    calc vecTangentialNorm (-a1) Y
        ≤ ENNReal.ofReal (|c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a1|) / 2 : ℝ) *
            commGamma c.s (-a1) tilde_a) * vecTangentialNorm (c.s + (-a1) - 1) GN := by
          refine ap_vecTangentialNorm_le_of_componentwise (-a1) (c.s + (-a1) - 1) _ hpre_nn
            Y GN fun a => hcm.2 (GN a) (hGN_sm a) (hGN_K_sub a)
      _ ≤ ENNReal.ofReal c.GammaStar * vecTangentialNorm fs.st.ε GN := by
          rw [hcs_a1]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hgam_le) zero_le
      _ ≤ ENNReal.ofReal c.GammaStar * ENNReal.ofReal (c.betaG * uNorm) :=
          mul_le_mul_of_nonneg_left hGN_norm zero_le
      _ = ENNReal.ofReal (c.GammaStar * (c.betaG * uNorm)) := (ENNReal.ofReal_mul hGamma_nn).symm
  have hI10_bd :
      ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1),
          partialNormalH (gv a) y * starRingEnd ℂ (Y a y)‖ ≤
        c.betaG * (c.GammaStar * c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by
    have hσ_pos := ao.hσ.σ_pos
    have h1 := ap_norm_vecIntegral_le a1 _ _ (fun a => partialNormalH (gv a)) Y hpn_gv_mem
      (fun a => (hY_props a).2.1) (hpn_gv_bd.trans_lt ENNReal.ofReal_lt_top)
      (hY_bd.trans_lt ENNReal.ofReal_lt_top) hpn_gv_bd hY_bd
      (mul_nonneg (mul_nonneg hCk4_nn (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))) hν_nn)
      (mul_nonneg hGamma_nn (mul_nonneg hbetaG_nn huNorm_nn))
    refine h1.trans_eq ?_
    ring
  let commB11 : ChartVec n p (q - 1) := fun a => commBessel c.s b2_a (GN a)
  have hcommB11_mem : ∀ a, MeasureTheory.MemLp (commB11 a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    (ap_commBessel_smooth_and_memLp hn c.s hb2_cd hb2_cs (hGN_sm a) (hGN_K a)).2.1
  have hcommB11_bd : vecTangentialNorm (-a0) commB11 ≤
      ENNReal.ofReal (c.GammaStar * (c.betaG * uNorm)) := by
    have hcm := (commutator hn c.s (-a0)).1 b2_a hb2_cd hb2_cs
    have h1_dpq : (1 : ℝ) ≤ (ac.dpq : ℝ) := by exact_mod_cast ac.dpq_pos
    have hcs_eq : c.s + (-a0) - 1 = fs.st.ε - 1 := by linarith [hcs_a0]
    have hcg_nn : 0 ≤ commGamma c.s (-a0) b2_a := commGamma_nonneg _ _ _
    have hpre_nn : 0 ≤ |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
        commGamma c.s (-a0) b2_a :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)) hcg_nn
    have hgam_le : |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
        commGamma c.s (-a0) b2_a ≤ c.GammaStar := by
      have hle_br : |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
          commGamma c.s (-a0) b2_a ≤
            ac.gammaBracketScalar c.s (-a0)
              (fun w => ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ)) := by
        have hpre_nn' := hpre_nn
        rw [hb2_eq] at hpre_nn' ⊢
        dsimp [admissibleConstants.gammaBracketScalar]
        calc |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
              commGamma c.s (-a0) (tildeChiMul ac.tildeChi
                (fun w => ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ)))
            = 1 * (|c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
                commGamma c.s (-a0) (tildeChiMul ac.tildeChi
                  (fun w => ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ)))) := (one_mul _).symm
          _ ≤ (ac.dpq : ℝ) * (|c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
                commGamma c.s (-a0) (tildeChiMul ac.tildeChi
                  (fun w => ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ)))) :=
              mul_le_mul_of_nonneg_right h1_dpq hpre_nn'
          _ = (ac.dpq : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
                commGamma c.s (-a0) (tildeChiMul ac.tildeChi
                  (fun w => ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ))) := by ring
      refine hle_br.trans ((le_ampConstGammaAt_partialNormal_aFn ac c.s (-a0)).trans ?_)
      exact ampConstGammaAt_le_GammaStar ac k c.s (Or.inr (Or.inl (by rw [ha0])))
    calc vecTangentialNorm (-a0) commB11
        ≤ ENNReal.ofReal (|c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
            commGamma c.s (-a0) b2_a) * vecTangentialNorm (c.s + (-a0) - 1) GN := by
          refine ap_vecTangentialNorm_le_of_componentwise (-a0) (c.s + (-a0) - 1) _ hpre_nn
            commB11 GN fun a => hcm.2 (GN a) (hGN_sm a) (hGN_K_sub a)
      _ ≤ ENNReal.ofReal c.GammaStar * vecTangentialNorm fs.st.ε GN := by
          rw [hcs_eq]
          exact mul_le_mul (ENNReal.ofReal_le_ofReal hgam_le)
            (ap_vecTangentialNorm_mono hε_sub_le GN) zero_le zero_le
      _ ≤ ENNReal.ofReal c.GammaStar * ENNReal.ofReal (c.betaG * uNorm) :=
          mul_le_mul_of_nonneg_left hGN_norm zero_le
      _ = ENNReal.ofReal (c.GammaStar * (c.betaG * uNorm)) := (ENNReal.ofReal_mul hGamma_nn).symm
  have hI11_bd :
      ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (commB11 a y)‖ ≤
        c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by
    have hσ_pos := ao.hσ.σ_pos
    have h1 := ap_norm_vecIntegral_le a0 _ _ gv commB11 hgv_mem hcommB11_mem
      (hgv_bd.trans_lt ENNReal.ofReal_lt_top)
      (hcommB11_bd.trans_lt ENNReal.ofReal_lt_top) hgv_bd hcommB11_bd
      (mul_nonneg (mul_nonneg hCk3_nn (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))) hν_nn)
      (mul_nonneg hGamma_nn (mul_nonneg hbetaG_nn huNorm_nn))
    refine h1.trans ?_
    have hc : 0 ≤ c.betaG * (c.GammaStar * c.Ck3) :=
      mul_nonneg hbetaG_nn (mul_nonneg hGamma_nn hCk3_nn)
    have hnu_u : 0 ≤ ao.nuW * uNorm := mul_nonneg hν_nn huNorm_nn
    calc c.Ck3 * (σ ^ k)⁻¹ * ao.nuW * (c.GammaStar * (c.betaG * uNorm))
        = (c.betaG * (c.GammaStar * c.Ck3)) * (σ ^ k)⁻¹ * (ao.nuW * uNorm) := by ring
      _ ≤ (c.betaG * (c.GammaStar * c.Ck3)) * (σ ^ (k + 1))⁻¹ * (ao.nuW * uNorm) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_inv_pow hc) hnu_u
      _ = c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by ring
  exact ⟨hY_props, hY_bdry, hpn_gv_mem, hI10_bd, hcommB11_mem, hI11_bd⟩

private lemma ap_integrableOn_finset_sum {n : ℕ} {ι : Type*} (S' : Finset ι)
    (F : ι → C87.ChartSpace n → ℂ)
    (hF : ∀ i ∈ S', MeasureTheory.IntegrableOn (F i) (HalfSpace n) MeasureTheory.volume) :
    MeasureTheory.IntegrableOn (fun y => ∑ i ∈ S', F i y) (HalfSpace n) MeasureTheory.volume := by
  classical
  induction S' using Finset.induction_on with
  | empty =>
    have h0 : (fun y : C87.ChartSpace n => ∑ i ∈ (∅ : Finset ι), F i y) = 0 := by
      funext _; simp
    rw [h0]
    exact MeasureTheory.integrableOn_zero
  | @insert j T hj ih =>
    have h1 := hF j (Finset.mem_insert_self j T)
    have h2 := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hadd : (fun y => ∑ i ∈ insert j T, F i y) = (F j + fun y => ∑ i ∈ T, F i y) := by
      funext y; simp [Finset.sum_insert hj]
    rw [hadd]
    exact h1.add h2

private lemma ap_ampPairing_combine {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hn : 1 ≤ n) (uNorm : ℝ)
    (w₁ w₂ : PQForm n p (q - 1)) (R : ChartVec n p (q - 1))
    (hl2_eq : fs.st.S.l2Inner ao.v (w₁ - w₂) =
      ∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1),
        ao.tildev a y * starRingEnd ℂ (R a y) * (fs.st.stdSys.tildeKappa y : ℂ))
    (C_inv_term : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ)
    (V1 : ChartVec n p q)
    (hV1_mem : ∀ b, MeasureTheory.MemLp (V1 b) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (ΛG : ChartVec n p q)
    (hΛG_mem : ∀ b, MeasureTheory.MemLp (ΛG b) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (gv : ChartVec n p (q - 1))
    (hgv_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (gv a))
    (hgv_cs : ∀ a, HasCompactSupport (gv a))
    (hgv_mem : ∀ a, MeasureTheory.MemLp (gv a) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (ΛN3u : ChartVec n p (q - 1))
    (hΛN3u_mem : ∀ a, MeasureTheory.MemLp (ΛN3u a) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (comm_i : Fin (2 * n - 1) → ChartVec n p (q - 1))
    (hcomm_i_mem : ∀ i a, MeasureTheory.MemLp (comm_i i a) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (comm0 : ChartVec n p (q - 1))
    (hcomm0_mem : ∀ a, MeasureTheory.MemLp (comm0 a) 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (Y : ChartVec n p (q - 1))
    (hY_props : ∀ a, SmoothOnHalfSpaceW9 Set.univ (Y a) ∧
      MeasureTheory.MemLp (Y a) 2 (MeasureTheory.volume.restrict (HalfSpace n)) ∧
      (∀ m' : ℝ, scalarTangentialNorm m' (Y a) < ⊤))
    (hY_bdry : ∀ a x', Y a (x', 0) = 0)
    (hpn_gv_mem : ∀ a, MeasureTheory.MemLp (partialNormalH (gv a)) 2
      (MeasureTheory.volume.restrict (HalfSpace n)))
    (commB11 : ChartVec n p (q - 1))
    (hcommB11_mem : ∀ a, MeasureTheory.MemLp (commB11 a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)))
    (hR_split : ∀ a, ∀ y ∈ HalfSpace n,
      ao.tildev a y * starRingEnd ℂ (R a y) * (fs.st.stdSys.tildeKappa y : ℂ) =
        C_inv_term a y +
        gv a y * starRingEnd ℂ (ΛN3u a y) -
        (∑ i : Fin (2 * n - 1), gv a y * starRingEnd ℂ (comm_i i a y)) -
        gv a y * starRingEnd ℂ (comm0 a y) -
        gv a y * starRingEnd ℂ (partialNormalH (Y a) y) +
        gv a y * starRingEnd ℂ (commB11 a y))
    (hterm1_id : ∀ y,
      (∑ a : FormIdx n p (q - 1), C_inv_term a y) =
        ∑ b : FormIdx n p q, V1 b y * starRingEnd ℂ (ΛG b y))
    (hI1_bd : ‖∫ y in HalfSpace n, ∑ b : FormIdx n p q, V1 b y * starRingEnd ℂ (ΛG b y)‖ ≤
      c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW * (c.betaG * uNorm))
    (hI3_bd : ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (ΛN3u a y)‖ ≤
      c.beta3 * c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm)
    (hI70_bd : ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (comm0 a y)‖ ≤
      c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm)
    (hI7i_bd : ∀ i : Fin (2 * n - 1),
      ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (comm_i i a y)‖ ≤
        c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm)
    (hI10_bd : ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1),
        partialNormalH (gv a) y * starRingEnd ℂ (Y a y)‖ ≤
      c.betaG * (c.GammaStar * c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm)
    (hI11_bd : ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (commB11 a y)‖ ≤
      c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm) :
    ‖fs.st.S.l2Inner ao.v (w₁ - w₂)‖ ≤
      c.Ck7 * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by
  let term1_int : C87.ChartSpace n → ℂ := fun y =>
    ∑ b : FormIdx n p q, V1 b y * starRingEnd ℂ (ΛG b y)
  let term3_int : C87.ChartSpace n → ℂ := fun y =>
    ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (ΛN3u a y)
  let term7i_int : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i y =>
    ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (comm_i i a y)
  let term70_int : C87.ChartSpace n → ℂ := fun y =>
    ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (comm0 a y)
  let term9_int : C87.ChartSpace n → ℂ := fun y =>
    ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (partialNormalH (Y a) y)
  let term10_int : C87.ChartSpace n → ℂ := fun y =>
    ∑ a : FormIdx n p (q - 1), partialNormalH (gv a) y * starRingEnd ℂ (Y a y)
  let term11_int : C87.ChartSpace n → ℂ := fun y =>
    ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (commB11 a y)
  have hint1 : MeasureTheory.IntegrableOn term1_int (HalfSpace n) MeasureTheory.volume :=
    ap_integrableOn_finset_sum Finset.univ (fun b y => V1 b y * starRingEnd ℂ (ΛG b y)) fun b _ =>
      Catlin.Standard.FourierSobolev.W9FourierBasicDuality.integrable_mul_conj (hV1_mem b) (hΛG_mem b)
  have hint3 : MeasureTheory.IntegrableOn term3_int (HalfSpace n) MeasureTheory.volume :=
    ap_integrableOn_finset_sum Finset.univ (fun a y => gv a y * starRingEnd ℂ (ΛN3u a y)) fun a _ =>
      Catlin.Standard.FourierSobolev.W9FourierBasicDuality.integrable_mul_conj (hgv_mem a) (hΛN3u_mem a)
  have hint7i : ∀ i, MeasureTheory.IntegrableOn (term7i_int i) (HalfSpace n) MeasureTheory.volume := fun i =>
    ap_integrableOn_finset_sum Finset.univ (fun a y => gv a y * starRingEnd ℂ (comm_i i a y)) fun a _ =>
      Catlin.Standard.FourierSobolev.W9FourierBasicDuality.integrable_mul_conj (hgv_mem a) (hcomm_i_mem i a)
  have hint70 : MeasureTheory.IntegrableOn term70_int (HalfSpace n) MeasureTheory.volume :=
    ap_integrableOn_finset_sum Finset.univ (fun a y => gv a y * starRingEnd ℂ (comm0 a y)) fun a _ =>
      Catlin.Standard.FourierSobolev.W9FourierBasicDuality.integrable_mul_conj (hgv_mem a) (hcomm0_mem a)
  have hint9a : ∀ a, MeasureTheory.IntegrableOn (fun y => gv a y * starRingEnd ℂ (partialNormalH (Y a) y))
      (HalfSpace n) MeasureTheory.volume := fun a => by
    have hgv_cont : ContinuousOn (gv a) (HalfSpace n) := by
      have hc := (hgv_sm a 0).2.1
      rwa [Set.univ_inter, closure_halfSpaceOpen_eq_closed] at hc
    have hpnY_sm := ap_smoothOnHalfSpaceW9_partialNormalH (hY_props a).1
    have hpnY_cont : ContinuousOn (partialNormalH (Y a)) (HalfSpace n) := by
      have hc := (hpnY_sm 0).2.1
      rwa [Set.univ_inter, closure_halfSpaceOpen_eq_closed] at hc
    exact ap_integrableOn_halfSpace_of_continuousOn_vanish
      (hgv_cont.mul (Complex.conjCLE.continuous.comp_continuousOn hpnY_cont))
      (hgv_cs a).isCompact fun y _ hyK => by simp [image_eq_zero_of_notMem_tsupport hyK]
  have hint9 : MeasureTheory.IntegrableOn term9_int (HalfSpace n) MeasureTheory.volume :=
    ap_integrableOn_finset_sum Finset.univ
      (fun a y => gv a y * starRingEnd ℂ (partialNormalH (Y a) y)) fun a _ => hint9a a
  have hint10a : ∀ a, MeasureTheory.IntegrableOn (fun y => partialNormalH (gv a) y * starRingEnd ℂ (Y a y))
      (HalfSpace n) MeasureTheory.volume := fun a =>
    Catlin.Standard.FourierSobolev.W9FourierBasicDuality.integrable_mul_conj
      (hpn_gv_mem a) (hY_props a).2.1
  have hint11 : MeasureTheory.IntegrableOn term11_int (HalfSpace n) MeasureTheory.volume :=
    ap_integrableOn_finset_sum Finset.univ (fun a y => gv a y * starRingEnd ℂ (commB11 a y)) fun a _ =>
      Catlin.Standard.FourierSobolev.W9FourierBasicDuality.integrable_mul_conj (hgv_mem a) (hcommB11_mem a)
  have hI9_eq : (∫ y in HalfSpace n, term9_int y) = - ∫ y in HalfSpace n, term10_int y := by
    have h9_sum : (∫ y in HalfSpace n, term9_int y) =
        ∑ a : FormIdx n p (q - 1), ∫ y in HalfSpace n, gv a y * starRingEnd ℂ (partialNormalH (Y a) y) :=
      MeasureTheory.integral_finsetSum Finset.univ (fun a _ => hint9a a)
    have h10_sum : (∫ y in HalfSpace n, term10_int y) =
        ∑ a : FormIdx n p (q - 1), ∫ y in HalfSpace n, partialNormalH (gv a) y * starRingEnd ℂ (Y a y) :=
      MeasureTheory.integral_finsetSum Finset.univ (fun a _ => hint10a a)
    rw [h9_sum, h10_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact ap_ibp_partialNormalH (hgv_sm a) (hgv_cs a) (hY_props a).1 (hY_bdry a)
  have hcongr_int :
      (∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1),
        ao.tildev a y * starRingEnd ℂ (R a y) * (fs.st.stdSys.tildeKappa y : ℂ)) =
      ∫ y in HalfSpace n,
        (((term1_int y + term3_int y) - (∑ i : Fin (2 * n - 1), term7i_int i y)) - term70_int y) -
          term9_int y + term11_int y := by
    refine MeasureTheory.setIntegral_congr_fun
      (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet fun y hyH => ?_
    simp_rw [hR_split _ y hyH]
    rw [Finset.sum_add_distrib]
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib]
    have h_i_swap :
        (∑ a : FormIdx n p (q - 1), ∑ i : Fin (2 * n - 1),
          gv a y * starRingEnd ℂ (comm_i i a y)) =
        ∑ i : Fin (2 * n - 1), term7i_int i y := by
      rw [Finset.sum_comm]
    rw [hterm1_id y, h_i_swap]
  have hint7sum : MeasureTheory.IntegrableOn (fun y => ∑ i : Fin (2 * n - 1), term7i_int i y)
      (HalfSpace n) MeasureTheory.volume :=
    ap_integrableOn_finset_sum Finset.univ term7i_int fun i _ => hint7i i
  have h13 : MeasureTheory.IntegrableOn (fun y => term1_int y + term3_int y)
      (HalfSpace n) MeasureTheory.volume := hint1.add hint3
  have h13_7 : MeasureTheory.IntegrableOn (fun y => (term1_int y + term3_int y) -
      (∑ i : Fin (2 * n - 1), term7i_int i y)) (HalfSpace n) MeasureTheory.volume :=
    h13.sub hint7sum
  have h13_70 : MeasureTheory.IntegrableOn (fun y => ((term1_int y + term3_int y) -
      (∑ i : Fin (2 * n - 1), term7i_int i y)) - term70_int y)
      (HalfSpace n) MeasureTheory.volume := h13_7.sub hint70
  have h13_79 : MeasureTheory.IntegrableOn (fun y => (((term1_int y + term3_int y) -
      (∑ i : Fin (2 * n - 1), term7i_int i y)) - term70_int y) - term9_int y)
      (HalfSpace n) MeasureTheory.volume := h13_70.sub hint9
  have hdecomp : fs.st.S.l2Inner ao.v (w₁ - w₂) =
      (∫ y in HalfSpace n, term1_int y) +
      (∫ y in HalfSpace n, term3_int y) -
      (∑ i : Fin (2 * n - 1), ∫ y in HalfSpace n, term7i_int i y) -
      (∫ y in HalfSpace n, term70_int y) +
      (∫ y in HalfSpace n, term10_int y) +
      (∫ y in HalfSpace n, term11_int y) := by
    rw [hl2_eq, hcongr_int,
      MeasureTheory.integral_add h13_79 hint11,
      MeasureTheory.integral_sub h13_70 hint9,
      MeasureTheory.integral_sub h13_7 hint70,
      MeasureTheory.integral_sub h13 hint7sum,
      MeasureTheory.integral_add hint1 hint3,
      MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint7i i),
      hI9_eq]
    ring
  have htri :
      ‖fs.st.S.l2Inner ao.v (w₁ - w₂)‖ ≤
        ‖∫ y in HalfSpace n, term1_int y‖ +
        ‖∫ y in HalfSpace n, term3_int y‖ +
        (∑ i : Fin (2 * n - 1), ‖∫ y in HalfSpace n, term7i_int i y‖) +
        ‖∫ y in HalfSpace n, term70_int y‖ +
        ‖∫ y in HalfSpace n, term10_int y‖ +
        ‖∫ y in HalfSpace n, term11_int y‖ := by
    rw [hdecomp]
    calc ‖(∫ y in HalfSpace n, term1_int y) + (∫ y in HalfSpace n, term3_int y) -
            (∑ i : Fin (2 * n - 1), ∫ y in HalfSpace n, term7i_int i y) -
            (∫ y in HalfSpace n, term70_int y) + (∫ y in HalfSpace n, term10_int y) +
            (∫ y in HalfSpace n, term11_int y)‖
        ≤ ‖(∫ y in HalfSpace n, term1_int y) + (∫ y in HalfSpace n, term3_int y) -
            (∑ i : Fin (2 * n - 1), ∫ y in HalfSpace n, term7i_int i y) -
            (∫ y in HalfSpace n, term70_int y) + (∫ y in HalfSpace n, term10_int y)‖ +
            ‖∫ y in HalfSpace n, term11_int y‖ := norm_add_le _ _
      _ ≤ ‖(∫ y in HalfSpace n, term1_int y) + (∫ y in HalfSpace n, term3_int y) -
            (∑ i : Fin (2 * n - 1), ∫ y in HalfSpace n, term7i_int i y) -
            (∫ y in HalfSpace n, term70_int y)‖ + ‖∫ y in HalfSpace n, term10_int y‖ +
            ‖∫ y in HalfSpace n, term11_int y‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖(∫ y in HalfSpace n, term1_int y) + (∫ y in HalfSpace n, term3_int y) -
            (∑ i : Fin (2 * n - 1), ∫ y in HalfSpace n, term7i_int i y)‖ +
            ‖∫ y in HalfSpace n, term70_int y‖ + ‖∫ y in HalfSpace n, term10_int y‖ +
            ‖∫ y in HalfSpace n, term11_int y‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ ‖(∫ y in HalfSpace n, term1_int y) + (∫ y in HalfSpace n, term3_int y)‖ +
            ‖∑ i : Fin (2 * n - 1), ∫ y in HalfSpace n, term7i_int i y‖ +
            ‖∫ y in HalfSpace n, term70_int y‖ + ‖∫ y in HalfSpace n, term10_int y‖ +
            ‖∫ y in HalfSpace n, term11_int y‖ :=
          add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ‖∫ y in HalfSpace n, term1_int y‖ + ‖∫ y in HalfSpace n, term3_int y‖ +
            (∑ i : Fin (2 * n - 1), ‖∫ y in HalfSpace n, term7i_int i y‖) +
            ‖∫ y in HalfSpace n, term70_int y‖ + ‖∫ y in HalfSpace n, term10_int y‖ +
            ‖∫ y in HalfSpace n, term11_int y‖ :=
          add_le_add (add_le_add (add_le_add
            (add_le_add (norm_add_le _ _) (norm_sum_le _ _)) le_rfl) le_rfl) le_rfl
  have hsum_7i :
      (∑ i : Fin (2 * n - 1), ‖∫ y in HalfSpace n, term7i_int i y‖) ≤
        ((2 * n - 1 : ℕ) : ℝ) * (c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm) := by
    calc (∑ i : Fin (2 * n - 1), ‖∫ y in HalfSpace n, term7i_int i y‖)
        ≤ ∑ _i : Fin (2 * n - 1), c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm :=
          Finset.sum_le_sum fun i _ => hI7i_bd i
      _ = ((2 * n - 1 : ℕ) : ℝ) * (c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have h2n_cast : ((2 * n - 1 : ℕ) : ℝ) + 2 = 2 * (n : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  refine htri.trans ?_
  calc ‖∫ y in HalfSpace n, term1_int y‖ + ‖∫ y in HalfSpace n, term3_int y‖ +
          (∑ i : Fin (2 * n - 1), ‖∫ y in HalfSpace n, term7i_int i y‖) +
          ‖∫ y in HalfSpace n, term70_int y‖ + ‖∫ y in HalfSpace n, term10_int y‖ +
          ‖∫ y in HalfSpace n, term11_int y‖
      ≤ c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW * (c.betaG * uNorm) +
          c.beta3 * c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm +
          ((2 * n - 1 : ℕ) : ℝ) * (c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm) +
          c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm +
          c.betaG * (c.GammaStar * c.Ck4) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm +
          c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by
          exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hI1_bd hI3_bd) hsum_7i) hI70_bd)
            hI10_bd) hI11_bd
    _ = (c.betaG * (c.Ck2 + (((2 * n - 1 : ℕ) : ℝ) + 2) * c.GammaStar * c.Ck3 +
            c.GammaStar * c.Ck4) + c.beta3 * c.Ck3) *
          (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by ring
    _ = c.Ck7 * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by
          rw [h2n_cast]
          dsimp [ampConstants.Ck7, ampConstCk7]

end AmpPairingHelpers

/-- [c83:aux:W9-amp-pairing] Under `IH(k - 1, C_{k-1})` for `1 ≤ k ≤ m`, with `u = P W`, `|||u|||_ε < ∞` and `|(v, [ϑ, P^*] u)_g| ≤ C_{k,7} σ^{-(k+1)} ν_W |||u|||_ε`. -/
theorem ampPairing {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hIH : ao.IH (k - 1) Cprev) :
    let u := ao.PW c.s k
    tangentialNorm fs.st.stdSys fs.st.ε u < ⊤ ∧
      ‖fs.st.S.l2Inner ao.v
          (fs.st.S.vartheta (ao.PStar c.s k u) - ao.PStar c.s k (fs.st.S.vartheta u))‖ ≤
        c.Ck7 * (σ ^ (k + 1))⁻¹ * ao.nuW * tangentialNormReal fs.st.stdSys fs.st.ε u := by
  intro u
  have hn : 1 ≤ n := fs.st.S.hn
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  have hk_prev : k - 1 ≤ m := Nat.le_trans (Nat.sub_le k 1) hkm
  have hs_pos : 0 < c.s := c.s_pos
  have hε_pos : 0 < fs.st.ε := fs.st.ε_pos
  have hε_le : fs.st.ε ≤ 1 := epsLeOne.2 fs.st
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hσ_inv_pow : (σ ^ k)⁻¹ ≤ (σ ^ (k + 1))⁻¹ := by
    have hpow_pos : 0 < σ ^ (k + 1) := pow_pos hσ_pos (k + 1)
    have hpow_le : σ ^ (k + 1) ≤ σ ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hσ_pos.le k) hσ_le
    exact (inv_le_inv₀ (pow_pos hσ_pos k) hpow_pos).mpr hpow_le
  have hν_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hPt := Ptestforms ao
  have hAC := ampConsequences c ao hIH
  rcases fs.st.subelliptic_V with ⟨-, -, hq1, -, -, -, hV_open, hV_Uc, -⟩
  have hS_open : IsOpen (fs.shellS σ) := isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ
  have hS_Uc : fs.shellS σ ⊆ fs.st.stdSys.Uc := ao.hσ.shellS_subset_Uc
  have hchi_Uc : tsupport ac.chi ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
    ac.tsupport_chi_sub_V.trans (Set.image_mono hV_Uc)
  have htz_Uc : tsupport (ao.tildeZetaFn k) ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
    (ao.tsupport_tildeZeta_sub_shellS hkm).trans (Set.image_mono hS_Uc)
  have hchi_cdC : ContDiff ℝ ∞ (fun y => (ac.chi y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ac.smooth_chi
  have hchi_csC : HasCompactSupport (fun y => (ac.chi y : ℂ)) :=
    ac.compactSupport_chi.comp_left Complex.ofReal_zero
  -- Smoothness and chart representation of `u = P W`
  let gW : ChartVec n p q := fun a => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a
  have hgW_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (gW a) := fun a =>
    ((hPt.1 hs_pos.le hk1 hkm).1 a).1
  have hgW_cs : ∀ a, HasCompactSupport (gW a) := fun a =>
    ((hPt.1 hs_pos.le hk1 hkm).1 a).2
  have hgW_K : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
      ∀ y ∈ HalfSpace n, y ∉ K → gW a y = 0 := fun a =>
    ⟨tsupport (gW a), (hgW_cs a).isCompact, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
  let utilde : ChartVec n p q := ao.opP c.s k ao.tildeW
  have hutilde_eq_op : ∀ a y, utilde a y = (ac.chi y : ℂ) * tangentialBessel c.s (gW a) y := by
    intro a y
    have hg : (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildeW a w) = gW a := by
      funext w
      exact (tildeVec_zetaForm fs.st.stdSys (ao.zeta k) ao.W a w).symm
    change (ac.chi y : ℂ) * tangentialBessel c.s (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildeW a w) y = _
    rw [hg]
  have hu_tilde_eq : ∀ a, Set.EqOn (tildeVec fs.st.stdSys u a) (utilde a) (HalfSpace n) := by
    intro a y hyH
    by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
    · exact ap_tildeVec_untildifyForm fs.st.stdSys utilde a hyUc hyH
    · have hnot : y ∉ tsupport ac.chi := fun h => hyUc (hchi_Uc h)
      rw [ap_tildeVec_eq_zero_of_notMem fs.st.stdSys u a hyUc, hutilde_eq_op, image_eq_zero_of_notMem_tsupport hnot,
        Complex.ofReal_zero, zero_mul]
  have hΛW_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (tangentialBessel c.s (gW a)) := fun a =>
    ((fourierBasic (n := n) c.s 0 0).2.2.2 (gW a) (hgW_sm a) (hgW_K a)).1
  have hutilde_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (utilde a) := fun a => by
    have heq : utilde a = fun y => (ac.chi y : ℂ) * tangentialBessel c.s (gW a) y :=
      funext (hutilde_eq_op a)
    rw [heq]
    exact ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hchi_cdC) (hΛW_sm a)
  have hutilde_van : ∀ a, ∀ y, y ∉ tsupport ac.chi → utilde a y = 0 := fun a y hy => by
    rw [hutilde_eq_op, image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul]
  have hutilde_cs : ∀ a, HasCompactSupport (utilde a) := fun a =>
    HasCompactSupport.of_support_subset_isCompact ac.compactSupport_chi.isCompact fun y hy => by
      by_contra hnot
      exact hy (hutilde_van a y hnot)
  have hutilde_mem : ∀ a, MeasureTheory.MemLp (utilde a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ap_memLp_of_smoothOnHalfSpaceW9 (hutilde_sm a) (hutilde_cs a)
  have hutilde_fin : ∀ r : ℝ, ∀ a, scalarTangentialNorm r (utilde a) < ⊤ := fun r a => by
    have hΛ_mem := ap_tangentialBessel_memLp c.s (hgW_sm a) (hgW_K a)
    have hmf := (multFixed hn r).1 (fun y => (ac.chi y : ℂ)) hchi_cdC hchi_csC
    have hgW_mem := ap_memLp_halfSpace_of_vanish (hgW_sm a) (hgW_K a)
    have hgW_fin := ((fourierBasic (n := n) 0 0 0).2.2.2 (gW a) (hgW_sm a) (hgW_K a)).2.2.2.2.1
    have hsh : scalarTangentialNorm r (tangentialBessel c.s (gW a)) =
        scalarTangentialNorm (r + c.s) (gW a) :=
      ((fourierBasic (n := n) 0 r c.s).1 (gW a) hgW_mem).1 (hgW_fin c.s)
    have hΛ_fin : scalarTangentialNorm r (tangentialBessel c.s (gW a)) < ⊤ := by
      rw [hsh]
      exact hgW_fin (r + c.s)
    have heq : utilde a = fun y => (ac.chi y : ℂ) * tangentialBessel c.s (gW a) y :=
      funext (hutilde_eq_op a)
    rw [heq]
    exact lt_of_le_of_lt (hmf.2 _ hΛ_mem) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΛ_fin)
  have hu_tan_eq : tangentialNorm fs.st.stdSys fs.st.ε u = vecTangentialNorm fs.st.ε utilde := by
    have hsum : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          scalarTangentialNormSq fs.st.ε (tildeCoeff fs.st.stdSys u I J)) =
        ∑ a : FormIdx n p q, scalarTangentialNormSq fs.st.ε (tildeVec fs.st.stdSys u a) :=
      (Fintype.sum_prod_type
        (fun a : FormIdx n p q => scalarTangentialNormSq fs.st.ε (tildeVec fs.st.stdSys u a))).symm
    have heq : tangentialNorm fs.st.stdSys fs.st.ε u = vecTangentialNorm fs.st.ε (tildeVec fs.st.stdSys u) := by
      unfold tangentialNorm tangentialNormSq vecTangentialNorm vecTangentialNormSq
      rw [hsum]
    rw [heq]
    exact ap_vecTangentialNorm_congr_halfSpace fs.st.ε hu_tilde_eq
  have hu_fin : tangentialNorm fs.st.stdSys fs.st.ε u < ⊤ := by
    rw [hu_tan_eq]
    exact ap_vecTangentialNorm_lt_top fs.st.ε utilde (hutilde_fin fs.st.ε)
  refine ⟨hu_fin, ?_⟩
  let uNorm : ℝ := tangentialNormReal fs.st.stdSys fs.st.ε u
  have huNorm_nn : 0 ≤ uNorm := ENNReal.toReal_nonneg
  have huNorm_eq : ENNReal.ofReal uNorm = vecTangentialNorm fs.st.ε utilde := by
    dsimp [uNorm, tangentialNormReal]
    rw [ENNReal.ofReal_toReal hu_fin.ne, hu_tan_eq]
  -- Step 1: `G = χ κ̃ ũ`, `G_N(x', 0) = 0`, and `|||G|||_ε ≤ β_G |||u|||_ε`
  let chiK : C87.ChartSpace n → ℂ := fun y => ((ac.chi y * fs.st.stdSys.tildeKappa y : ℝ) : ℂ)
  have hchiK_cd : ContDiff ℝ ∞ chiK := by
    have hk_on : ContDiffOn ℝ ∞ (fun y => (fs.st.stdSys.tildeKappa y : ℂ)) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn fs.st.stdSys.contDiffOn_tildeKappa
    have heq : chiK = fun y => (ac.chi y : ℂ) * (fs.st.stdSys.tildeKappa y : ℂ) := by
      funext y; simp [chiK]
    rw [heq]
    exact ap_contDiff_tildeChiMul_of_open ac.smooth_chi fs.st.stdSys.isOpen_image hchi_Uc hk_on
  have hchiK_cs : HasCompactSupport chiK := by
    have heq : chiK = fun y => (ac.chi y : ℂ) * (fs.st.stdSys.tildeKappa y : ℂ) := by
      funext y; simp [chiK]
    rw [heq]
    exact ap_hasCompactSupport_mul_left ac.compactSupport_chi _
  have hchiK_van : ∀ y, y ∉ tsupport ac.chi → chiK y = 0 := fun y hy => by
    simp [chiK, image_eq_zero_of_notMem_tsupport hy]
  let G : ChartVec n p q := fun a y => chiK y * utilde a y
  have hG_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (G a) := fun a =>
    ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hchiK_cd) (hutilde_sm a)
  have hG_van : ∀ a, ∀ y, y ∉ tsupport ac.chi → G a y = 0 := fun a y hy => by
    simp [G, hchiK_van y hy]
  have hG_cs : ∀ a, HasCompactSupport (G a) := fun a =>
    HasCompactSupport.of_support_subset_isCompact ac.compactSupport_chi.isCompact fun y hy => by
      by_contra hnot
      exact hy (hG_van a y hnot)
  have hG_K : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
      ∀ y ∈ HalfSpace n, y ∉ K → G a y = 0 := fun a =>
    ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun y _ hy => hG_van a y hy⟩
  have hG_K_sub : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
      ∀ y ∈ HalfSpace n, y ∉ K → G a y = 0 := fun a =>
    ⟨tsupport ac.chi ∩ HalfSpace n,
      ac.compactSupport_chi.isCompact.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1)),
      Set.inter_subset_right, fun y hyH hyK => hG_van a y fun hc => hyK ⟨hc, hyH⟩⟩
  have hG_fin : ∀ r : ℝ, ∀ a, scalarTangentialNorm r (G a) < ⊤ := fun r a =>
    ((fourierBasic (n := n) 0 0 0).2.2.2 (G a) (hG_sm a) (hG_K a)).2.2.2.2.1 r
  have hG_bdry : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      fs.st.S.normalIdx ∈ J.1 → ∀ x' : C87.TangentialSpace (2 * n - 1), G (I, J) (x', 0) = 0 := by
    intro I J hJ x'
    have hPW_mem := (hPt.1 hs_pos.le hk1 hkm).2.2.1
    have hcoeff0 := ((mem_DpqW9_iff_sys fs.st.stdSys hV_Uc u).mp hPW_mem).2.2.2.2
    have hu_zero : ∀ x'' : C87.TangentialSpace (2 * n - 1), utilde (I, J) (x'', 0) = 0 := by
      intro x''
      let y := (x'', (0 : ℝ))
      have hyH : y ∈ HalfSpace n := show y.2 ≤ 0 from le_rfl
      by_cases hyV : y ∈ fs.st.stdSys.Ψ '' fs.st.V
      · obtain ⟨z, hzV, hzy⟩ := hyV
        have hzUc : z ∈ fs.st.stdSys.Uc := hV_Uc hzV
        have hzfr : z ∈ frontier fs.st.S.Ω := by
          refine (fs.st.S.mem_frontier_iff_of_mem_Vr (fs.st.stdSys.Uc_sub_Vr hzUc)).mpr ?_
          rw [← fs.st.stdSys.last_eq_r z hzUc, hzy]
        have hcz := hcoeff0 z ⟨hzfr, hzV⟩ I J hJ
        have htz : tildeVec fs.st.stdSys u (I, J) y = 0 := by
          rw [← hzy]
          change tildeCoeff fs.st.stdSys u I J (fs.st.stdSys.Ψ z) = 0
          unfold tildeCoeff
          have hyUc' : fs.st.stdSys.Ψ z ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ⟨z, hzUc, rfl⟩
          have hy_le : (fs.st.stdSys.Ψ z).2 ≤ 0 := by
            rw [fs.st.stdSys.last_eq_r z hzUc]
            exact ((fs.st.S.mem_frontier_iff_of_mem_Vr (fs.st.stdSys.Uc_sub_Vr hzUc)).mp hzfr).le
          simp only [hyUc', hy_le, and_self, ↓reduceIte, fs.st.stdSys.left_inv z hzUc]
          exact hcz
        rw [← hu_tilde_eq (I, J) hyH, htz]
      · have hy_not : y ∉ tsupport ac.chi := fun hc => hyV (ac.tsupport_chi_sub_V hc)
        exact hutilde_van (I, J) y hy_not
    simp [G, hu_zero x']
  let GN : ChartVec n p (q - 1) := fun a y => (normalMatrixS2 n p q).mulVec (fun b => G b y) a
  have hGN_bdry : ∀ a x', GN a (x', 0) = 0 := fun a x' =>
    congrFun (mulVec_normalMatrixS2_eq_zero_of_normal_zero hn (c := fun b => G b (x', 0))
      fun I J hJ => hG_bdry I J (by simpa [ap_normalIdx_eq_lastCoordIdx fs.st.S] using hJ) x') a
  have hGN_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (GN a) := fun a =>
    ap_smoothOnHalfSpaceW9_sum Finset.univ fun b _ =>
      ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff contDiff_const) (hG_sm b)
  have hGN_van : ∀ a, ∀ y, y ∉ tsupport ac.chi → GN a y = 0 := fun a y hy => by
    dsimp [GN, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun b _ => by simp [hG_van b y hy]
  have hGN_cs : ∀ a, HasCompactSupport (GN a) := fun a =>
    HasCompactSupport.of_support_subset_isCompact ac.compactSupport_chi.isCompact fun y hy => by
      by_contra hnot
      exact hy (hGN_van a y hnot)
  have hGN_K : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
      ∀ y ∈ HalfSpace n, y ∉ K → GN a y = 0 := fun a =>
    ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun y _ hy => hGN_van a y hy⟩
  have hGN_K_sub : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
      ∀ y ∈ HalfSpace n, y ∉ K → GN a y = 0 := fun a =>
    ⟨tsupport ac.chi ∩ HalfSpace n,
      ac.compactSupport_chi.isCompact.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1)),
      Set.inter_subset_right, fun y hyH hyK => hGN_van a y fun hc => hyK ⟨hc, hyH⟩⟩
  have hbetaG_nn : 0 ≤ c.betaG := ampConstBetaG_nonneg ac
  have hG_norm : vecTangentialNorm fs.st.ε G ≤ ENNReal.ofReal (c.betaG * uNorm) := by
    have hchiK_eq : tildeChiMul ac.tildeChi chiK = chiK := by
      funext y
      by_cases hy : y ∈ tsupport ac.chi
      · simp [tildeChiMul, ac.tildeChi_eq_one y hy]
      · simp [tildeChiMul, hchiK_van y hy]
    have hmf := (multFixed hn fs.st.ε).1 chiK hchiK_cd hchiK_cs
    have h1_dpq : (1 : ℝ) ≤ (ac.dpq : ℝ) := by exact_mod_cast ac.dpq_pos
    have hcoeff_le : (2 : ℝ) ^ (|fs.st.ε| / 2 : ℝ) * multBeta fs.st.ε chiK ≤ c.betaG := by
      have hmb_nn : 0 ≤ multBeta fs.st.ε chiK := multBeta_nonneg fs.st.ε chiK
      have hpow_nn : 0 ≤ (2 : ℝ) ^ (|fs.st.ε| / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
      calc (2 : ℝ) ^ (|fs.st.ε| / 2 : ℝ) * multBeta fs.st.ε chiK
          = 1 * ((2 : ℝ) ^ (|fs.st.ε| / 2 : ℝ) * multBeta fs.st.ε chiK) := (one_mul _).symm
        _ ≤ (ac.dpq : ℝ) * ((2 : ℝ) ^ (|fs.st.ε| / 2 : ℝ) * multBeta fs.st.ε chiK) :=
            mul_le_mul_of_nonneg_right h1_dpq (mul_nonneg hpow_nn hmb_nn)
        _ = c.betaG := by
            dsimp [ampConstants.betaG, ampConstBetaG, admissibleConstants.betaBracketScalar]
            rw [← mul_assoc, ← hchiK_eq]
    calc vecTangentialNorm fs.st.ε G
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (|fs.st.ε| / 2 : ℝ) * multBeta fs.st.ε chiK) * vecTangentialNorm fs.st.ε utilde := by
            refine ap_vecTangentialNorm_le_of_componentwise fs.st.ε fs.st.ε _
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (multBeta_nonneg _ _)) G utilde fun a => ?_
            exact hmf.2 (utilde a) (hutilde_mem a)
      _ ≤ ENNReal.ofReal c.betaG * ENNReal.ofReal uNorm := by
            rw [huNorm_eq]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoeff_le) zero_le
      _ = ENNReal.ofReal (c.betaG * uNorm) := (ENNReal.ofReal_mul hbetaG_nn).symm
  have hGN_norm : vecTangentialNorm fs.st.ε GN ≤ ENNReal.ofReal (c.betaG * uNorm) :=
    (ap_vecTangentialNorm_normalMatrixS2_le hn hq1 fs.st.ε G).trans hG_norm
  -- Step 2: Algebraic expansion of `[𝒟₂, P^*] ũ`
  let kInvZeta : C87.ChartSpace n → ℝ := fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * ao.tildeZetaFn k w
  obtain ⟨hkInvZeta_cdC, hkInvZeta_cdR⟩ := ap_contDiff_kInvZeta ao hkm
  have hkInvZeta_van : ∀ y, y ∉ tsupport (ao.tildeZetaFn k) → kInvZeta y = 0 := fun y hy => by
    simp [kInvZeta, image_eq_zero_of_notMem_tsupport hy]
  have hkInvZeta_ts : tsupport kInvZeta ⊆ tsupport (ao.tildeZetaFn k) := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
    rw [Function.mem_support] at hy
    by_contra hnot
    exact hy (hkInvZeta_van y hnot)
  have hkInvZeta_cs : HasCompactSupport kInvZeta := by
    have heq : kInvZeta = fun y => ao.tildeZetaFn k y * (fs.st.stdSys.tildeKappa y)⁻¹ := by
      funext y; simp [kInvZeta, mul_comm]
    rw [heq]
    have htz_cs : HasCompactSupport (ao.tildeZetaFn k) :=
      (ao.tildeZeta_mem_sigmaClass k hkm 0).2.2.2.2.2.1
    exact htz_cs.mul_right
  let ΛG : ChartVec n p q := fun b y => tangentialBessel c.s (G b) y
  have hΛG_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (ΛG b) := fun b =>
    ((fourierBasic (n := n) c.s 0 0).2.2.2 (G b) (hG_sm b) (hG_K b)).1
  have hΛG_mem : ∀ b, MeasureTheory.MemLp (ΛG b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun b =>
    ap_tangentialBessel_memLp c.s (hG_sm b) (hG_K b)
  let fPStar : ChartVec n p q := ao.opPStar c.s k utilde
  have hfPStar_eq : ∀ b y, fPStar b y = (kInvZeta y : ℂ) * ΛG b y := fun _ _ => rfl
  let w₁ : PQForm n p (q - 1) := fs.st.S.vartheta (ao.PStar c.s k u)
  let w₂ : PQForm n p (q - 1) := ao.PStar c.s k (fs.st.S.vartheta u)
  let R : ChartVec n p (q - 1) := fun a y =>
    chartD2 fs.st.stdSys ac.ops fPStar a y - ao.opPStar c.s k (chartD2 fs.st.stdSys ac.ops utilde) a y
  have hPStar_u_tilde : ∀ b, Set.EqOn (tildeVec fs.st.stdSys (ao.PStar c.s k u) b) (fPStar b) (HalfSpace n) := by
    intro b y hyH
    have heq_in : Set.EqOn (fun w => ((ac.chi w * fs.st.stdSys.tildeKappa w : ℝ) : ℂ) * tildeVec fs.st.stdSys u b w)
        (fun w => chiK w * utilde b w) (HalfSpace n) := by
      intro w hwH
      simp [chiK, hu_tilde_eq b hwH]
    by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
    · change tildeVec fs.st.stdSys (untildifyForm fs.st.stdSys (ao.opPStar c.s k (tildeVec fs.st.stdSys u))) b y = fPStar b y
      rw [ap_tildeVec_untildifyForm fs.st.stdSys _ b hyUc hyH]
      simp only [ampObjects.opPStar, chartOpPStar]
      rw [eqOn_tangentialBessel_halfSpace c.s heq_in hyH]
      rfl
    · have hnot : y ∉ tsupport (ao.tildeZetaFn k) := fun h => hyUc (htz_Uc h)
      rw [ap_tildeVec_eq_zero_of_notMem fs.st.stdSys _ b hyUc]
      simp [fPStar, ampObjects.opPStar, chartOpPStar, image_eq_zero_of_notMem_tsupport hnot]
  let Ku : Set (Cn n) := fs.st.stdSys.Ψinv '' tsupport (ao.tildeZetaFn k)
  have hKu_sub : Ku ⊆ fs.st.stdSys.Uc := fun _ ⟨w, hw, hzw⟩ => hzw ▸ fs.st.stdSys.mapsTo_Ψinv (htz_Uc hw)
  have hPStar_van_out : ∀ {q' : ℕ} (F : PQForm n p q') {z' : Cn n}, z' ∉ Ku →
      ao.PStar c.s k F z' = 0 := by
    intro q' F z' hz'Ku
    by_cases hzUc : z' ∈ fs.st.stdSys.Uc
    · have hnot : fs.st.stdSys.Ψ z' ∉ tsupport (ao.tildeZetaFn k) := fun hm =>
        hz'Ku ⟨fs.st.stdSys.Ψ z', hm, fs.st.stdSys.left_inv z' hzUc⟩
      have hf0 : ∀ I J, chartOpPStar fs.st.stdSys ac.chi (ao.tildeZetaFn k) c.s (tildeVec fs.st.stdSys F)
          (I, J) (fs.st.stdSys.Ψ z') = 0 := fun I J => by
        simp only [chartOpPStar, image_eq_zero_of_notMem_tsupport hnot, mul_zero,
          Complex.ofReal_zero, zero_mul]
      have h0_eq : (PQForm.ofCoeff fun I J w =>
          chartOpPStar fs.st.stdSys ac.chi (ao.tildeZetaFn k) c.s (tildeVec fs.st.stdSys F) (I, J) (fs.st.stdSys.Ψ w)) z' =
          0 := by
        apply FormFiber.ext
        intro I J
        change PQForm.coeff (PQForm.ofCoeff fun I' J' w =>
          chartOpPStar fs.st.stdSys ac.chi (ao.tildeZetaFn k) c.s (tildeVec fs.st.stdSys F) (I', J') (fs.st.stdSys.Ψ w)) I J z' = 0
        rw [congrFun (PQForm.coeff_ofCoeff _ I J) z']
        exact hf0 I J
      rw [ampObjects.PStar, formOpPStar, ap_untildifyForm_apply_of_mem fs.st.stdSys _ hzUc]
      change C87.ofFrameCoeff (fun b => fs.st.stdSys.L b z') _ = 0
      rw [h0_eq, ← C87.frameCoeff_zero (fun b => fs.st.stdSys.L b z'),
        C87.ofFrameCoeff_frameCoeff (fs.st.stdSys.orthonormal_L hzUc).det_frameMatrix_ne_zero]
      rw [C87.frameCoeff_zero]
    · exact ap_untildifyForm_apply_of_notMem fs.st.stdSys _ hzUc
  have hR_eq : ∀ a, Set.EqOn (fun y => tildeVec fs.st.stdSys w₁ a y - tildeVec fs.st.stdSys w₂ a y) (R a)
      (HalfSpaceOpen n) := by
    intro a y hyOp
    have hyH : y ∈ HalfSpace n := C87.halfSpaceOpen_subset_closed (2 * n - 1) hyOp
    have hw₁_eq : tildeVec fs.st.stdSys w₁ a y = chartD2 fs.st.stdSys ac.ops fPStar a y := by
      by_cases hyS : y ∈ fs.st.stdSys.Ψ '' fs.shellS σ
      · obtain ⟨z, hzS, rfl⟩ := hyS
        have hzUc : z ∈ fs.st.stdSys.Uc := hS_Uc hzS
        have hzcl : z ∈ closure fs.st.S.Ω := by
          rw [fs.st.S.mem_closure_iff_of_mem_Vr (fs.st.stdSys.Uc_sub_Vr hzUc), ← fs.st.stdSys.last_eq_r z hzUc]
          exact hyH
        have hPStar_mem := (hPt.1 hs_pos.le hk1 hkm).2.2.2.1
        have hPStar_sm : SmoothUpToBoundaryW9 fs.st.S.Ω (fs.shellS σ) (ao.PStar c.s k u) :=
          ap_smoothUpToBoundaryW9_mono (Set.subset_univ _) hPStar_mem.2.2.1
        have h2 := ao.normal_algebra.vartheta_eq_chartD2 (fs.shellS σ) hS_open hS_Uc
          (ao.PStar c.s k u) hPStar_sm (fs.st.stdSys.Ψ z) ⟨z, ⟨hzS, hzcl⟩, rfl⟩ a
        have hw₁_t : tildeVec fs.st.stdSys w₁ a (fs.st.stdSys.Ψ z) = tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PStar c.s k u)) a (fs.st.stdSys.Ψ z) :=
          rfl
        rw [hw₁_t, h2]
        have hfP_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (fPStar b) := fun b => by
          have hkC : ContDiff ℝ ∞ (fun w => (kInvZeta w : ℂ)) :=
            Complex.ofRealCLM.contDiff.comp hkInvZeta_cdR
          have heq : fPStar b = fun w => (kInvZeta w : ℂ) * ΛG b w := funext (hfPStar_eq b)
          rw [heq]
          exact ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff hkC) (hΛG_sm b)
        have htv_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.PStar c.s k u) b) := fun b =>
          ap_smoothOnHalfSpaceW9_congr_halfSpace (fun w hw => (hPStar_u_tilde b hw).symm) (hfP_sm b)
        simp only [chartD2]
        have hpn_eq : ∀ b, partialNormalH (tildeVec fs.st.stdSys (ao.PStar c.s k u) b) (fs.st.stdSys.Ψ z) =
            partialNormalH (fPStar b) (fs.st.stdSys.Ψ z) := fun b => by
          have hfd := ap_fderivHalfSpace_congr_halfSpace (htv_sm b) (hPStar_u_tilde b) hyH
          simp [partialNormalH, hfd]
        have hpt_eq : ∀ i b, partialTangentialH i (tildeVec fs.st.stdSys (ao.PStar c.s k u) b) (fs.st.stdSys.Ψ z) =
            partialTangentialH i (fPStar b) (fs.st.stdSys.Ψ z) := fun i b => by
          have hfd := ap_fderivHalfSpace_congr_halfSpace (htv_sm b) (hPStar_u_tilde b) hyH
          simp [partialTangentialH, hfd]
        simp_rw [hpn_eq, hpt_eq]
        congr 1
        · congr 1
          funext b
          exact hPStar_u_tilde b hyH
      · have hy_not_tz : y ∉ tsupport (ao.tildeZetaFn k) := fun h =>
          hyS (ao.tsupport_tildeZeta_sub_shellS hkm h)
        have hfP_van : ∀ b, ∀ w ∈ HalfSpace n, w ∉ tsupport (ao.tildeZetaFn k) → fPStar b w = 0 :=
          fun b w _ hw => by simp [hfPStar_eq, hkInvZeta_van w hw]
        have hfP_pnh0 : ∀ b, partialNormalH (fPStar b) y = 0 := fun b =>
          ap_partialNormalH_eq_zero_of_vanish (isClosed_tsupport _) (hfP_van b) hyH hy_not_tz
        have hfP_pth0 : ∀ i b, partialTangentialH i (fPStar b) y = 0 := fun i b =>
          ap_partialTangentialH_eq_zero_of_vanish i (isClosed_tsupport _) (hfP_van b) hyH hy_not_tz
        have hcd0 : chartD2 fs.st.stdSys ac.ops fPStar a y = 0 := by
          simp [chartD2, Matrix.mulVec, dotProduct, hfP_van _ y hyH hy_not_tz, hfP_pnh0, hfP_pth0]
        rw [hcd0]
        by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
        · have hzUc : fs.st.stdSys.Ψinv y ∈ fs.st.stdSys.Uc := fs.st.stdSys.mapsTo_Ψinv hyUc
          have hzΩ : fs.st.stdSys.Ψinv y ∈ fs.st.S.Ω := by
            refine (fs.st.S.isDefining_r.mem_iff (fs.st.stdSys.Ψinv y) (fs.st.stdSys.Uc_sub_Vr hzUc)).mpr ?_
            rw [← fs.st.stdSys.last_eq_r (fs.st.stdSys.Ψinv y) hzUc, fs.st.stdSys.right_inv hyUc]
            exact hyOp
          have hKz_comp : IsCompact Ku :=
            ((ao.tildeZeta_mem_sigmaClass k hkm 0).2.2.2.2.2.1.isCompact).image_of_continuousOn
              (fs.st.stdSys.smooth_Ψinv.continuousOn.mono htz_Uc)
          have hz_not_Kz : fs.st.stdSys.Ψinv y ∉ Ku := fun ⟨w, hw, hwy⟩ =>
            hy_not_tz (by
              have hweq : fs.st.stdSys.Ψ (fs.st.stdSys.Ψinv w) = fs.st.stdSys.Ψ (fs.st.stdSys.Ψinv y) := congrArg fs.st.stdSys.Ψ hwy
              rw [fs.st.stdSys.right_inv (htz_Uc hw), fs.st.stdSys.right_inv hyUc] at hweq
              exact hweq ▸ hw)
          have hw₁0 := ap_vartheta_eq_zero_of_notMem fs.st.S hKz_comp.isClosed
            (fun z' _ hz' => hPStar_van_out u hz') hzΩ hz_not_Kz
          rw [ap_tildeVec_eq_of_mem fs.st.stdSys w₁ a hyUc hyH]
          change FormFiber.coeff (C87.frameCoeff (fun b => fs.st.stdSys.L b (fs.st.stdSys.Ψinv y))
            (fs.st.S.vartheta (ao.PStar c.s k u) (fs.st.stdSys.Ψinv y))) a.1 a.2 = 0
          rw [hw₁0, C87.frameCoeff_zero]
          simp
        · exact ap_tildeVec_eq_zero_of_notMem fs.st.stdSys w₁ a hyUc
    have hw₂_eq : tildeVec fs.st.stdSys w₂ a y = ao.opPStar c.s k (chartD2 fs.st.stdSys ac.ops utilde) a y := by
      have hϑ_eq : ∀ b, Set.EqOn (fun w => chiK w * tildeVec fs.st.stdSys (fs.st.S.vartheta u) b w)
          (fun w => chiK w * chartD2 fs.st.stdSys ac.ops utilde b w) (HalfSpace n) := by
        intro b w hwH
        by_cases hwC : w ∈ tsupport ac.chi
        · have hwV : w ∈ fs.st.stdSys.Ψ '' fs.st.V := ac.tsupport_chi_sub_V hwC
          obtain ⟨z, hzV, rfl⟩ := hwV
          have hzUc : z ∈ fs.st.stdSys.Uc := hV_Uc hzV
          have hzcl : z ∈ closure fs.st.S.Ω := by
            rw [fs.st.S.mem_closure_iff_of_mem_Vr (fs.st.stdSys.Uc_sub_Vr hzUc), ← fs.st.stdSys.last_eq_r z hzUc]
            exact hwH
          have hu_mem := (hPt.1 hs_pos.le hk1 hkm).2.2.1
          have hu_sm : SmoothUpToBoundaryW9 fs.st.S.Ω fs.st.V u :=
            ap_smoothUpToBoundaryW9_mono (Set.subset_univ _) hu_mem.2.2.1
          have h2 := ao.normal_algebra.vartheta_eq_chartD2 fs.st.V hV_open hV_Uc u hu_sm
            (fs.st.stdSys.Ψ z) ⟨z, ⟨hzV, hzcl⟩, rfl⟩ b
          have htv_eq : tildeVec fs.st.stdSys (fs.st.S.vartheta u) b (fs.st.stdSys.Ψ z) = chartD2 fs.st.stdSys ac.ops (tildeVec fs.st.stdSys u) b (fs.st.stdSys.Ψ z) :=
            h2
          have hcd_eq : chartD2 fs.st.stdSys ac.ops (tildeVec fs.st.stdSys u) b (fs.st.stdSys.Ψ z) =
              chartD2 fs.st.stdSys ac.ops utilde b (fs.st.stdSys.Ψ z) := by
            have hu_sm' : ∀ c', SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys u c') := fun c' =>
              ap_smoothOnHalfSpaceW9_congr_halfSpace (fun w' hw' => (hu_tilde_eq c' hw').symm)
                (hutilde_sm c')
            simp only [chartD2]
            have hpn_eq : ∀ c', partialNormalH (tildeVec fs.st.stdSys u c') (fs.st.stdSys.Ψ z) =
                partialNormalH (utilde c') (fs.st.stdSys.Ψ z) := fun c' => by
              have hfd := ap_fderivHalfSpace_congr_halfSpace (hu_sm' c') (hu_tilde_eq c') hwH
              simp [partialNormalH, hfd]
            have hpt_eq : ∀ i c', partialTangentialH i (tildeVec fs.st.stdSys u c') (fs.st.stdSys.Ψ z) =
                partialTangentialH i (utilde c') (fs.st.stdSys.Ψ z) := fun i c' => by
              have hfd := ap_fderivHalfSpace_congr_halfSpace (hu_sm' c') (hu_tilde_eq c') hwH
              simp [partialTangentialH, hfd]
            simp_rw [hpn_eq, hpt_eq]
            congr 1
            · congr 1
              funext c'
              exact hu_tilde_eq c' hwH
          dsimp only
          rw [htv_eq, hcd_eq]
        · simp [hchiK_van w hwC]
      by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
      · change tildeVec fs.st.stdSys (untildifyForm fs.st.stdSys (ao.opPStar c.s k (tildeVec fs.st.stdSys (fs.st.S.vartheta u)))) a y = _
        rw [ap_tildeVec_untildifyForm fs.st.stdSys _ a hyUc hyH]
        simp only [ampObjects.opPStar, chartOpPStar]
        rw [eqOn_tangentialBessel_halfSpace c.s (hϑ_eq a) hyH]
      · have hnot : y ∉ tsupport (ao.tildeZetaFn k) := fun h => hyUc (htz_Uc h)
        rw [ap_tildeVec_eq_zero_of_notMem fs.st.stdSys w₂ a hyUc]
        simp [ampObjects.opPStar, chartOpPStar, image_eq_zero_of_notMem_tsupport hnot]
    dsimp [R]
    rw [hw₁_eq, hw₂_eq]
  have hR_zero : ∀ a, ∀ y ∈ HalfSpaceOpen n, y ∉ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc → R a y = 0 := by
    intro a y hyOp hyUc
    have hyH : y ∈ HalfSpace n := C87.halfSpaceOpen_subset_closed (2 * n - 1) hyOp
    have hnot : y ∉ tsupport (ao.tildeZetaFn k) := fun h => hyUc (htz_Uc h)
    have hfP_van : ∀ b, ∀ w ∈ HalfSpace n, w ∉ tsupport (ao.tildeZetaFn k) → fPStar b w = 0 :=
      fun b w _ hw => by simp [hfPStar_eq, hkInvZeta_van w hw]
    have hcd0 : chartD2 fs.st.stdSys ac.ops fPStar a y = 0 := by
      have hp0 := fun b => ap_partialNormalH_eq_zero_of_vanish (isClosed_tsupport _) (hfP_van b) hyH hnot
      have ht0 := fun i b => ap_partialTangentialH_eq_zero_of_vanish i (isClosed_tsupport _)
        (hfP_van b) hyH hnot
      simp [chartD2, Matrix.mulVec, dotProduct, hfP_van _ y hyH hnot, hp0, ht0]
    have hop0 : ao.opPStar c.s k (chartD2 fs.st.stdSys ac.ops utilde) a y = 0 := by
      simp [ampObjects.opPStar, chartOpPStar, image_eq_zero_of_notMem_tsupport hnot]
    dsimp [R]
    rw [hcd0, hop0, sub_zero]
  have hw₁_van : ∀ z ∈ fs.st.S.Ω, z ∉ Ku → w₁ z = 0 := by
    intro z hzΩ hzKu
    have hKz_comp : IsCompact Ku :=
      ((ao.tildeZeta_mem_sigmaClass k hkm 0).2.2.2.2.2.1.isCompact).image_of_continuousOn
        (fs.st.stdSys.smooth_Ψinv.continuousOn.mono htz_Uc)
    exact ap_vartheta_eq_zero_of_notMem fs.st.S hKz_comp.isClosed (fun z' _ hz' => hPStar_van_out u hz')
      hzΩ hzKu
  have hw₂_van : ∀ z ∈ fs.st.S.Ω, z ∉ Ku → w₂ z = 0 := fun z _ hzKu =>
    hPStar_van_out (fs.st.S.vartheta u) hzKu
  -- Step 3: Expand `R` on `HalfSpace n` and convert `S.l2Inner` to `HalfSpace n` integral
  have hl2_eq : fs.st.S.l2Inner ao.v (w₁ - w₂) =
      ∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1),
        ao.tildev a y * starRingEnd ℂ (R a y) * (fs.st.stdSys.tildeKappa y : ℂ) :=
    ap_l2Inner_chart_sub fs.st.stdSys ao.v w₁ w₂ hKu_sub hw₁_van hw₂_van R hR_eq hR_zero
  -- Define all cleanly localized pieces on `HalfSpace n`:
  let tilde_a : C87.ChartSpace n → ℂ := tildeChiMul ac.tildeChi (fun w => (fs.st.stdSys.aFn w : ℂ))
  let tilde_D2 : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun i => tildeChiMulMatrix ac.tildeChi (ac.ops.D2 i)
  let tilde_D2_0 : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    tildeChiMulMatrix ac.tildeChi ac.ops.D2_0
  have hfa_on : ContDiffOn ℝ ∞ (fun w => (fs.st.stdSys.aFn w : ℂ)) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) := by
    change ContDiffOn ℝ ∞ (Complex.ofRealCLM ∘ fs.st.stdSys.aFn) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn fs.st.stdSys.contDiffOn_aFn
  have hta_cd : ContDiff ℝ ∞ tilde_a := ac.contDiff_tildeChiMul_of_Uc hfa_on
  have hta_cs : HasCompactSupport tilde_a := hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have htD2_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => tilde_D2 i y a b) := fun i a b =>
    ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.1 i a b)
  have htD2_cs : ∀ i a b, HasCompactSupport (fun y => tilde_D2 i y a b) := fun i a b =>
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have htD20_cd : ∀ a b, ContDiff ℝ ∞ (fun y => tilde_D2_0 y a b) := fun a b =>
    ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.2.1 a b)
  have htD20_cs : ∀ a b, HasCompactSupport (fun y => tilde_D2_0 y a b) := fun a b =>
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  let b2_a : C87.ChartSpace n → ℂ :=
    tildeChiMul ac.tildeChi (fun w => ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ))
  have hb2_cd : ContDiff ℝ ∞ b2_a := by
    have hpna_on : ContDiffOn ℝ ∞ (fun w => ((C87.partialNormal fs.st.stdSys.aFn w : ℝ) : ℂ)) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) := by
      change ContDiffOn ℝ ∞ (Complex.ofRealCLM ∘ C87.partialNormal fs.st.stdSys.aFn) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((fs.st.stdSys.contDiffOn_aFn.fderiv_of_isOpen fs.st.stdSys.isOpen_image (by simp)).clm_apply contDiffOn_const)
    exact ac.contDiff_tildeChiMul_of_Uc hpna_on
  have hb2_cs : HasCompactSupport b2_a := hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have hN3_cd : ∀ a b, ContDiff ℝ ∞ (fun y => ampMatrixN3_2 ac y a b) := by
    intro a b
    have hchiK_re_eq : (fun y => Complex.reCLM (chiK y)) = fun y => ac.chi y * fs.st.stdSys.tildeKappa y := by
      funext y; simp [chiK]
    have hchiK_re_cd : ContDiff ℝ ∞ (fun y => ac.chi y * fs.st.stdSys.tildeKappa y) := by
      rw [← hchiK_re_eq]
      exact Complex.reCLM.contDiff.comp hchiK_cd
    have hchiK_re_cs : HasCompactSupport (fun y => ac.chi y * fs.st.stdSys.tildeKappa y) := by
      rw [← hchiK_re_eq]
      exact hchiK_cs.comp_left Complex.reCLM.map_zero
    have hchiK_sub : tsupport (fun y => ac.chi y * fs.st.stdSys.tildeKappa y) ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := by
      refine (closure_minimal (fun y hy => ?_) (isClosed_tsupport ac.chi)).trans hchi_Uc
      rw [Function.mem_support] at hy
      by_contra hnot
      exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact (ap_contDiff_commSymbol2_of_compact fs.st.stdSys ac.ops ac.smooth_ops hchiK_re_cd hchiK_re_cs
      hchiK_sub).1 a b
  have hN3_cs : ∀ a b, HasCompactSupport (fun y => ampMatrixN3_2 ac y a b) := by
    intro a b
    refine HasCompactSupport.of_support_subset_isCompact ac.compactSupport_chi.isCompact fun y hy => ?_
    by_contra hnot
    have hpn0 : C87.partialNormal (fun w => ac.chi w * fs.st.stdSys.tildeKappa w) y = 0 := by
      have hev : (fun w => ac.chi w * fs.st.stdSys.tildeKappa w) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport ac.chi).isOpen_compl.mem_nhds hnot] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      simp [C87.partialNormal, hev.fderiv_eq]
    have hpt0 : ∀ i, C87.partialTangential i (fun w => ac.chi w * fs.st.stdSys.tildeKappa w) y = 0 := fun i => by
      have hev : (fun w => ac.chi w * fs.st.stdSys.tildeKappa w) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport ac.chi).isOpen_compl.mem_nhds hnot] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      simp [C87.partialTangential, hev.fderiv_eq]
    apply hy
    simp [ampMatrixN3_2, commSymbol2, Matrix.add_apply, hpn0, hpt0]
  -- Algebraic identity on `HalfSpace n` for `R` via `ap_chartD2_mul_contDiff` and Steps 6 & 8:
  let N3u : ChartVec n p (q - 1) := fun a w => (ampMatrixN3_2 ac w).mulVec (fun b => utilde b w) a
  have hN3u_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (N3u a) := fun a =>
    ap_smoothOnHalfSpaceW9_sum Finset.univ fun b _ =>
      ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff (hN3_cd a b)) (hutilde_sm b)
  have hN3u_K : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
      ∀ y ∈ HalfSpace n, y ∉ K → N3u a y = 0 := fun a =>
    ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun y _ hy => by
      dsimp [N3u, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun b _ => by simp [hutilde_van b y hy]⟩
  have hN3u_mem : ∀ a, MeasureTheory.MemLp (N3u a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ap_memLp_of_smoothOnHalfSpaceW9 (hN3u_sm a) (HasCompactSupport.of_support_subset_isCompact
      ac.compactSupport_chi.isCompact fun y hy => by
        by_contra hnot
        apply hy
        dsimp [N3u, Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun b _ => by simp [hutilde_van b y hnot])
  let gv : ChartVec n p (q - 1) := fun a => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a
  have hgv_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (gv a) := fun a =>
    ((hPt.1 hs_pos.le hk1 hkm).2.1 a).1
  have hgv_cs : ∀ a, HasCompactSupport (gv a) := fun a =>
    ((hPt.1 hs_pos.le hk1 hkm).2.1 a).2
  have hgv_mem : ∀ a, MeasureTheory.MemLp (gv a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ap_memLp_of_smoothOnHalfSpaceW9 (hgv_sm a) (hgv_cs a)
  have hgv_fin : ∀ r : ℝ, ∀ a, scalarTangentialNorm r (gv a) < ⊤ := fun r a =>
    ((fourierBasic (n := n) 0 0 0).2.2.2 (gv a) (hgv_sm a)
      ⟨tsupport (gv a), (hgv_cs a).isCompact, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩).2.2.2.2.1 r
  have hgv_van : ∀ a, ∀ w, ac.tildeChi w ≠ 1 → gv a w = 0 := fun a w hw => by
    have hnot : w ∉ tsupport (ao.tildeZetaFn k) := fun hm =>
      hw (ap_tildeChi_eq_one_of_mem_tsupport_tildeZeta ao hkm hm)
    have h0_tz : tildeZeta fs.st.stdSys (ao.zeta k) w = 0 :=
      image_eq_zero_of_notMem_tsupport (f := ao.tildeZetaFn k) hnot
    simp [gv, ampObjects.zetaForm, tildeVec_zetaForm, h0_tz]
  -- Expand `(chartD2 fPStar - P^* chartD2 utilde) a y` for `y ∈ HalfSpace n`
  have hcdG_eq := fun a => ap_chartD2_eqOn_tildeChi hV_Uc hG_sm (fun b w _ hw => hG_van b w hw) a
  have hcdu_eq := fun a => ap_chartD2_eqOn_tildeChi hV_Uc hutilde_sm
    (fun b w _ hw => hutilde_van b w hw) a
  have hR_split : ∀ a, ∀ y ∈ HalfSpace n,
      ao.tildev a y * starRingEnd ℂ (R a y) * (fs.st.stdSys.tildeKappa y : ℂ) =
        ao.tildev a y * starRingEnd ℂ ((commSymbol2 fs.st.stdSys ac.ops kInvZeta y).mulVec (fun b => ΛG b y) a) *
          (fs.st.stdSys.tildeKappa y : ℂ) +
        gv a y * starRingEnd ℂ (tangentialBessel c.s (N3u a) y) -
        (∑ i : Fin (2 * n - 1), gv a y * starRingEnd ℂ
          (commBesselMatrix c.s (tilde_D2 i) (fun b => partialTangentialH i (G b)) a y)) -
        gv a y * starRingEnd ℂ (commBesselMatrix c.s tilde_D2_0 G a y) -
        gv a y * starRingEnd ℂ (partialNormalH (commBessel c.s tilde_a (GN a)) y) +
        gv a y * starRingEnd ℂ (commBessel c.s b2_a (GN a) y) := by
    intro a y hyH
    have hstep2_pt : R a y =
        (commSymbol2 fs.st.stdSys ac.ops kInvZeta y).mulVec (fun b => ΛG b y) a +
        (kInvZeta y : ℂ) * (chartD2 fs.st.stdSys ac.ops ΛG a y - tangentialBessel c.s (chartD2 fs.st.stdSys ac.ops G a) y) +
        (kInvZeta y : ℂ) * tangentialBessel c.s (N3u a) y := by
      have hfP_fun : fPStar = fun b w => (kInvZeta w : ℂ) * ΛG b w := by
        funext b w; exact hfPStar_eq b w
      have h1 : chartD2 fs.st.stdSys ac.ops fPStar a y =
          (commSymbol2 fs.st.stdSys ac.ops kInvZeta y).mulVec (fun b => ΛG b y) a +
            (kInvZeta y : ℂ) * chartD2 fs.st.stdSys ac.ops ΛG a y := by
        have hkInvZeta_cdR' : ContDiff ℝ ∞ kInvZeta := hkInvZeta_cdR
        have hraw := ap_chartD2_mul_contDiff fs.st.stdSys ac.ops hkInvZeta_cdR' ΛG hΛG_sm a hyH
        simpa [← hfP_fun] using hraw
      have h3 : Set.EqOn (fun w => ((ac.chi w * fs.st.stdSys.tildeKappa w : ℝ) : ℂ) * chartD2 fs.st.stdSys ac.ops utilde a w)
          (fun w => chartD2 fs.st.stdSys ac.ops G a w - N3u a w) (HalfSpace n) := by
        intro w hwH
        have hchiK_re : (fun z => ac.chi z * fs.st.stdSys.tildeKappa z) = fun z => Complex.reCLM (chiK z) := by
          funext z; simp [chiK]
        have hchiK_re_cd : ContDiff ℝ ∞ (fun z => ac.chi z * fs.st.stdSys.tildeKappa z) := by
          rw [hchiK_re]; exact Complex.reCLM.contDiff.comp hchiK_cd
        have hchG := ap_chartD2_mul_contDiff fs.st.stdSys ac.ops hchiK_re_cd utilde hutilde_sm a hwH
        have hG_eq : (fun b z => ((ac.chi z * fs.st.stdSys.tildeKappa z : ℝ) : ℂ) * utilde b z) = G := by
          funext b z; simp [G, chiK]
        rw [hG_eq] at hchG
        change ((ac.chi w * fs.st.stdSys.tildeKappa w : ℝ) : ℂ) * chartD2 fs.st.stdSys ac.ops utilde a w =
          chartD2 fs.st.stdSys ac.ops G a w - (ampMatrixN3_2 ac w).mulVec (fun b => utilde b w) a
        rw [hchG]
        simp [ampMatrixN3_2]
      have hcdu_sm := (hcdu_eq a).2.1
      have hcdu_K := (hcdu_eq a).2.2
      have hcdG_sm := (hcdG_eq a).2.1
      have hcdG_K := (hcdG_eq a).2.2
      have hcdG_sm' : SmoothOnHalfSpaceW9 Set.univ (chartD2 fs.st.stdSys ac.ops G a) :=
        ap_smoothOnHalfSpaceW9_congr_halfSpace (fun w hw => ((hcdG_eq a).1 hw).symm) hcdG_sm
      have hcdG_K' : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
          ∀ w ∈ HalfSpace n, w ∉ K → chartD2 fs.st.stdSys ac.ops G a w = 0 := by
        obtain ⟨K, hKc, hKvan⟩ := hcdG_K
        exact ⟨K, hKc, fun w hwH hwK => by rw [(hcdG_eq a).1 hwH, hKvan w hwH hwK]⟩
      have h4 : tangentialBessel c.s
          (fun w => ((ac.chi w * fs.st.stdSys.tildeKappa w : ℝ) : ℂ) * chartD2 fs.st.stdSys ac.ops utilde a w) y =
          tangentialBessel c.s (chartD2 fs.st.stdSys ac.ops G a) y - tangentialBessel c.s (N3u a) y := by
        rw [eqOn_tangentialBessel_halfSpace c.s h3 hyH,
          ap_tangentialBessel_sub_halfSpace c.s hcdG_sm' hcdG_K' (hN3u_sm a) (hN3u_K a) hyH]
      dsimp [R, ampObjects.opPStar, chartOpPStar]
      rw [h1, h4]
      ring
    have hconj_kInv : ∀ Z : ℂ,
        ao.tildev a y * starRingEnd ℂ ((kInvZeta y : ℂ) * Z) * (fs.st.stdSys.tildeKappa y : ℂ) =
          gv a y * starRingEnd ℂ Z := by
      intro Z
      rw [map_mul, Complex.conj_ofReal]
      by_cases hy_tz : y ∈ tsupport (ao.tildeZetaFn k)
      · have hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := htz_Uc hy_tz
        have hkne : (fs.st.stdSys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fs.st.stdSys.tildeKappa_pos hyUc).ne'
        have hgv_eq : gv a y = (ao.tildeZetaFn k y : ℂ) * ao.tildev a y := by
          dsimp only [gv, ampObjects.zetaForm, ampObjects.tildeZetaFn, ampObjects.tildev]
          exact tildeVec_zetaForm fs.st.stdSys (ao.zeta k) ao.v a y
        calc ao.tildev a y * ((kInvZeta y : ℂ) * starRingEnd ℂ Z) * (fs.st.stdSys.tildeKappa y : ℂ)
            = ao.tildev a y * (((fs.st.stdSys.tildeKappa y : ℂ)⁻¹ * (ao.tildeZetaFn k y : ℂ)) *
                starRingEnd ℂ Z) * (fs.st.stdSys.tildeKappa y : ℂ) := by
                  simp [kInvZeta]
          _ = ((ao.tildeZetaFn k y : ℂ) * ao.tildev a y) * starRingEnd ℂ Z *
                ((fs.st.stdSys.tildeKappa y : ℂ) * (fs.st.stdSys.tildeKappa y : ℂ)⁻¹) := by ring
          _ = gv a y * starRingEnd ℂ Z * 1 := by rw [hgv_eq, mul_inv_cancel₀ hkne]
          _ = gv a y * starRingEnd ℂ Z := mul_one _
      · have h0_tz : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 :=
          image_eq_zero_of_notMem_tsupport (f := ao.tildeZetaFn k) hy_tz
        have hk0 : kInvZeta y = 0 := hkInvZeta_van y hy_tz
        simp [gv, ampObjects.zetaForm, tildeVec_zetaForm, hk0, h0_tz]
    rw [hstep2_pt]
    simp only [map_add, mul_add, add_mul]
    rw [hconj_kInv, hconj_kInv]
    have hstep68 := ap_ampPairing_chart_comm ao hkm hV_Uc c.s G hG_sm hG_van hG_K GN rfl hGN_sm hGN_van
      hGN_K ΛG rfl gv (fun a w hw => by
        have h0_tz : tildeZeta fs.st.stdSys (ao.zeta k) w = 0 :=
          image_eq_zero_of_notMem_tsupport (f := ao.tildeZetaFn k) hw
        simp [gv, ampObjects.zetaForm, tildeVec_zetaForm, h0_tz])
      tilde_a rfl hta_cd tilde_D2 rfl htD2_cd tilde_D2_0 rfl htD20_cd b2_a rfl (a := a) hyH
    rw [hstep68]
    ring
  -- Constants and Sobolev order arithmetic
  let a0 : ℝ := ((k - 1 : ℕ) : ℝ) * fs.st.ε
  let a1 : ℝ := ((k - 1 : ℕ) : ℝ) * fs.st.ε - 1
  have hcs_a0 : -a0 + c.s = fs.st.ε := by
    dsimp [a0, ampConstants.s]
    cases k with
    | zero => omega
    | succ j => simp; ring
  have hcs_a1 : c.s + (-a1) - 1 = fs.st.ε := by
    dsimp [a1, ampConstants.s]
    cases k with
    | zero => omega
    | succ j => simp; ring
  have hε_sub_le : fs.st.ε - 1 ≤ fs.st.ε := by linarith
  have hCk2_nn : 0 ≤ c.Ck2 := c.Ck2_pos.le
  have hCk3_nn : 0 ≤ c.Ck3 := c.Ck3_nonneg
  have hCk4_nn : 0 ≤ c.Ck4 := c.Ck4_pos.le
  have hGamma_nn : 0 ≤ c.GammaStar := ampConstGammaStar_nonneg ac k c.s
  have hbeta3_nn : 0 ≤ c.beta3 := ampConstBeta3_nonneg ac
  -- Step 5 & common bound for `gv`: `vecTangentialNorm a0 gv ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW)`
  have hgv_bd : vecTangentialNorm a0 gv ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    let IdM : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ :=
      fun _ => (1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ)
    have hId_cd : ∀ a b, ContDiffOn ℝ ∞ (fun y => IdM y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) := fun _ _ =>
      contDiffOn_const
    have hId_beta : ac.betaBracketMatrix c.s IdM ≤ c.betaStar :=
      le_ampConstBetaStar_id_pred ac c.s
    have hraw := hAC.2.2.2.1 ac.card_formIdx_pred_le_dpq IdM hId_cd hId_beta
    simpa [IdM, gv, Matrix.one_mulVec] using hraw
  have hgv_a0_fin : vecTangentialNorm a0 gv < ⊤ := hgv_bd.trans_lt ENNReal.ofReal_lt_top
  -- Step 4: `I₁`
  let C_inv : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    commSymbol2 fs.st.stdSys ac.ops kInvZeta
  let M_adj : C87.ChartSpace n → Matrix (FormIdx n p q) (FormIdx n p (q - 1)) ℂ :=
    fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) • (C_inv y).conjTranspose
  have hM_sigma : ∀ N : ℕ, M_adj ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N :=
    ao.kappaAdj_commSymbol2_kappaInv_tildeZeta_mem_sigmaClass k hkm
  let gv_prev : ChartVec n p (q - 1) := fun a => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) a
  have hgv_prev_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (gv_prev a) := fun a => by
    by_cases h0 : k - 1 = 0
    · simpa [gv_prev, h0] using (hPt.2.2.1 a).1
    · have hk1' : 1 ≤ k - 1 := Nat.one_le_iff_ne_zero.mpr h0
      exact ((hPt.1 hs_pos.le hk1' hk_prev).2.1 a).1
  have hgv_prev_cs : ∀ a, HasCompactSupport (gv_prev a) := fun a => by
    by_cases h0 : k - 1 = 0
    · simpa [gv_prev, h0] using (hPt.2.2.1 a).2
    · have hk1' : 1 ≤ k - 1 := Nat.one_le_iff_ne_zero.mpr h0
      exact ((hPt.1 hs_pos.le hk1' hk_prev).2.1 a).2
  have hM_cd : ∀ b a, ContDiff ℝ ∞ (fun y => M_adj y b a) := fun b a =>
    (hM_sigma 0).2.2.2.2 b a |>.2.2.2.2.1
  have hM_cs : ∀ b a, HasCompactSupport (fun y => M_adj y b a) := fun b a =>
    (hM_sigma 0).2.2.2.2 b a |>.2.2.2.2.2.1
  let V1 : ChartVec n p q := fun b y =>
    ((σ⁻¹ : ℝ) : ℂ) * (M_adj y).mulVec (fun a => gv_prev a y) b
  have hV1_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (V1 b) := fun b =>
    ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff contDiff_const)
      (ap_smoothOnHalfSpaceW9_sum Finset.univ fun a _ =>
        ap_smoothOnHalfSpaceW9_mul (ap_smoothOnHalfSpaceW9_of_contDiff (hM_cd b a)) (hgv_prev_sm a))
  have hV1_cs : ∀ b, HasCompactSupport (V1 b) := fun b => by
    have hcs_sum : ∀ S' : Finset (FormIdx n p (q - 1)),
        HasCompactSupport (fun y => ∑ a ∈ S', M_adj y b a * gv_prev a y) := by
      intro S'
      induction S' using Finset.induction_on with
      | empty =>
        have h0 : (fun y : C87.ChartSpace n =>
            ∑ a ∈ (∅ : Finset (FormIdx n p (q - 1))), M_adj y b a * gv_prev a y) = 0 := by
          funext _; simp
        rw [h0]
        exact HasCompactSupport.zero
      | @insert a T ha ih =>
        have hadd : (fun y => ∑ x ∈ insert a T, M_adj y b x * gv_prev x y) =
            (fun y => M_adj y b a * gv_prev a y) + fun y => ∑ x ∈ T, M_adj y b x * gv_prev x y := by
          funext y; simp [Finset.sum_insert ha]
        rw [hadd]
        exact ((hM_cs b a).mul_right).add ih
    exact (hcs_sum Finset.univ).mul_left
  have hV1_mem : ∀ b, MeasureTheory.MemLp (V1 b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun b =>
    ap_memLp_of_smoothOnHalfSpaceW9 (hV1_sm b) (hV1_cs b)
  have hV1_bd : vecTangentialNorm a0 V1 ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
    (hAC.2.1 ac.card_formIdx_curr_le_dpq hM_sigma).2 le_rfl
  have hΛG_a0_bd : vecTangentialNorm (-a0) ΛG ≤ ENNReal.ofReal (c.betaG * uNorm) := by
    refine le_trans ?_ hG_norm
    have h1 := ap_vecTangentialNorm_le_of_componentwise (-a0) fs.st.ε 1 zero_le_one ΛG G fun b => by
      rw [ENNReal.ofReal_one, one_mul]
      have hGb_mem := ap_memLp_halfSpace_of_vanish (hG_sm b) (hG_K b)
      have hsh := ((fourierBasic (n := n) 0 (-a0) c.s).1 (G b) hGb_mem).1 (hG_fin c.s b)
      change scalarTangentialNorm (-a0) (ΛG b) ≤ scalarTangentialNorm fs.st.ε (G b)
      rw [hsh, hcs_a0]
    rwa [ENNReal.ofReal_one, one_mul] at h1
  have hterm1_id : ∀ y,
      (∑ a : FormIdx n p (q - 1),
        ao.tildev a y * starRingEnd ℂ ((C_inv y).mulVec (fun b => ΛG b y) a) *
          (fs.st.stdSys.tildeKappa y : ℂ)) =
      ∑ b : FormIdx n p q, V1 b y * starRingEnd ℂ (ΛG b y) := by
    intro y
    by_cases hy_tz : y ∈ tsupport (ao.tildeZetaFn k)
    · have hprev1 : tildeZeta fs.st.stdSys (ao.zeta (k - 1)) y = 1 :=
        ap_tildeZeta_prev_eq_one ao hk1 hkm hy_tz
      have hgv_prev_eq : ∀ a, gv_prev a y = ao.tildev a y := fun a => by
        simp [gv_prev, ampObjects.zetaForm, tildeVec_zetaForm, hprev1, ampObjects.tildev]
      have hσ_c : ((σ⁻¹ : ℝ) : ℂ) * (σ : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hσ_pos.ne', Complex.ofReal_one]
      simp only [V1, M_adj, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.conjTranspose_apply,
        smul_eq_mul, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, hgv_prev_eq]
      simp_rw [← starRingEnd_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      have hmul_σ : ((σ⁻¹ : ℝ) : ℂ) * ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) = (fs.st.stdSys.tildeKappa y : ℂ) := by
        calc ((σ⁻¹ : ℝ) : ℂ) * ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ)
            = (fs.st.stdSys.tildeKappa y : ℂ) * (((σ⁻¹ : ℝ) : ℂ) * (σ : ℂ)) := by
                push_cast; ring
          _ = (fs.st.stdSys.tildeKappa y : ℂ) := by rw [hσ_c, mul_one]
      calc ao.tildev a y * (starRingEnd ℂ (C_inv y a b) * starRingEnd ℂ (ΛG b y)) * (fs.st.stdSys.tildeKappa y : ℂ)
          = ao.tildev a y * (starRingEnd ℂ (C_inv y a b) * starRingEnd ℂ (ΛG b y)) *
              (((σ⁻¹ : ℝ) : ℂ) * ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ)) := by rw [hmul_σ]
        _ = ((σ⁻¹ : ℝ) : ℂ) * (((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) *
              starRingEnd ℂ (C_inv y a b) * ao.tildev a y) * starRingEnd ℂ (ΛG b y) := by ring
    · have hC0 : C_inv y = 0 := by
        ext a b
        have hts := (ap_contDiff_commSymbol2_of_compact fs.st.stdSys ac.ops ac.smooth_ops hkInvZeta_cdR
          hkInvZeta_cs (hkInvZeta_ts.trans htz_Uc)).2.1 a b
        exact image_eq_zero_of_notMem_tsupport (f := fun w => C_inv w a b)
          fun hm => hy_tz (hkInvZeta_ts (hts hm))
      simp [V1, M_adj, hC0]
  have hI1_bd : ‖∫ y in HalfSpace n, ∑ b : FormIdx n p q, V1 b y * starRingEnd ℂ (ΛG b y)‖ ≤
      c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW * (c.betaG * uNorm) :=
    ap_norm_vecIntegral_le a0 _ _ V1 ΛG hV1_mem hΛG_mem (hV1_bd.trans_lt ENNReal.ofReal_lt_top)
      (hΛG_a0_bd.trans_lt ENNReal.ofReal_lt_top) hV1_bd hΛG_a0_bd (by positivity)
      (mul_nonneg hbetaG_nn huNorm_nn)
  -- Step 5: `I₃`
  let ΛN3u : ChartVec n p (q - 1) := fun a y => tangentialBessel c.s (N3u a) y
  have hΛN3u_mem : ∀ a, MeasureTheory.MemLp (ΛN3u a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ap_tangentialBessel_memLp c.s (hN3u_sm a) (hN3u_K a)
  have hN3u_bd : vecTangentialNorm fs.st.ε N3u ≤ ENNReal.ofReal (c.beta3 * uNorm) := by
    have hN3_tc : tildeChiMulMatrix ac.tildeChi (ampMatrixN3_2 ac) = ampMatrixN3_2 ac := by
      funext y a b
      by_cases hyC : y ∈ tsupport ac.chi
      · simp [tildeChiMulMatrix, ac.tildeChi_eq_one y hyC]
      · have h0 : ampMatrixN3_2 ac y a b = 0 := by
          have hev : (fun w => ac.chi w * fs.st.stdSys.tildeKappa w) =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport ac.chi).isOpen_compl.mem_nhds hyC] with w hw
            simp [image_eq_zero_of_notMem_tsupport hw]
          have hpn0 : C87.partialNormal (fun w => ac.chi w * fs.st.stdSys.tildeKappa w) y = 0 := by
            simp [C87.partialNormal, hev.fderiv_eq]
          have hpt0 : ∀ i, C87.partialTangential i (fun w => ac.chi w * fs.st.stdSys.tildeKappa w) y = 0 :=
            fun i => by simp [C87.partialTangential, hev.fderiv_eq]
          simp [ampMatrixN3_2, commSymbol2, Matrix.add_apply, hpn0, hpt0]
        simp [tildeChiMulMatrix, h0]
    have hmf := (multFixed hn fs.st.ε).2 ac.card_formIdx_pred_le_dpq ac.card_formIdx_curr_le_dpq
      (ampMatrixN3_2 ac) hN3_cd hN3_cs
    have hN3_beta3 : ac.betaBracketMatrix fs.st.ε (ampMatrixN3_2 ac) ≤ c.beta3 := le_max_right _ _
    have hN3_eq_br : (dpqW9 n p q : ℝ) * (2 : ℝ) ^ (|fs.st.ε| / 2 : ℝ) *
        multBetaMatrix fs.st.ε (ampMatrixN3_2 ac) = ac.betaBracketMatrix fs.st.ε (ampMatrixN3_2 ac) := by
      unfold admissibleConstants.betaBracketMatrix admissibleConstants.dpq
      rw [hN3_tc]
    calc vecTangentialNorm fs.st.ε N3u
        ≤ ENNReal.ofReal ((dpqW9 n p q : ℝ) * (2 : ℝ) ^ (|fs.st.ε| / 2 : ℝ) *
            multBetaMatrix fs.st.ε (ampMatrixN3_2 ac)) * vecTangentialNorm fs.st.ε utilde :=
            hmf.2 utilde hutilde_mem
      _ ≤ ENNReal.ofReal c.beta3 * ENNReal.ofReal uNorm := by
            rw [hN3_eq_br, huNorm_eq]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hN3_beta3) zero_le
      _ = ENNReal.ofReal (c.beta3 * uNorm) := (ENNReal.ofReal_mul hbeta3_nn).symm
  have hΛN3u_bd : vecTangentialNorm (-a0) ΛN3u ≤ ENNReal.ofReal (c.beta3 * uNorm) := by
    refine le_trans ?_ hN3u_bd
    have h1 := ap_vecTangentialNorm_le_of_componentwise (-a0) fs.st.ε 1 zero_le_one ΛN3u N3u fun a => by
      rw [ENNReal.ofReal_one, one_mul]
      have hN3_fin := ((fourierBasic (n := n) 0 0 0).2.2.2 (N3u a) (hN3u_sm a) (hN3u_K a)).2.2.2.2.1 c.s
      have hsh := ((fourierBasic (n := n) 0 (-a0) c.s).1 (N3u a) (hN3u_mem a)).1 hN3_fin
      change scalarTangentialNorm (-a0) (ΛN3u a) ≤ scalarTangentialNorm fs.st.ε (N3u a)
      rw [hsh, hcs_a0]
    rwa [ENNReal.ofReal_one, one_mul] at h1
  have hI3_bd : ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (ΛN3u a y)‖ ≤
      c.beta3 * c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by
    have h1 := ap_norm_vecIntegral_le a0 _ _ gv ΛN3u hgv_mem hΛN3u_mem hgv_a0_fin
      (hΛN3u_bd.trans_lt ENNReal.ofReal_lt_top) hgv_bd hΛN3u_bd (by positivity)
      (mul_nonneg hbeta3_nn huNorm_nn)
    refine h1.trans ?_
    have hring : c.Ck3 * (σ ^ k)⁻¹ * ao.nuW * (c.beta3 * uNorm) =
        c.beta3 * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW * uNorm := by ring
    rw [hring]
    have hc : 0 ≤ c.beta3 * c.Ck3 := mul_nonneg hbeta3_nn hCk3_nn
    have hnu_u : 0 ≤ ao.nuW * uNorm := mul_nonneg hν_nn huNorm_nn
    calc c.beta3 * c.Ck3 * (σ ^ k)⁻¹ * ao.nuW * uNorm
        = (c.beta3 * c.Ck3) * (σ ^ k)⁻¹ * (ao.nuW * uNorm) := by ring
      _ ≤ (c.beta3 * c.Ck3) * (σ ^ (k + 1))⁻¹ * (ao.nuW * uNorm) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_inv_pow hc) hnu_u
      _ = c.beta3 * c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by ring
  -- Step 7: Tangential & zero-order commutators
  let comm0 : ChartVec n p (q - 1) := commBesselMatrix c.s tilde_D2_0 G
  have hcomm0_mem : ∀ a, MeasureTheory.MemLp (comm0 a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun a =>
    ap_memLp_finset_sum Finset.univ _ fun b _ =>
      (ap_commBessel_smooth_and_memLp hn c.s (htD20_cd a b) (htD20_cs a b) (hG_sm b) (hG_K b)).2.1
  have hcomm0_bd : vecTangentialNorm (-a0) comm0 ≤ ENNReal.ofReal (c.GammaStar * (c.betaG * uNorm)) := by
    have hcm := (commutator hn c.s (-a0)).2 ac.card_formIdx_pred_le_dpq ac.card_formIdx_curr_le_dpq
      tilde_D2_0 htD20_cd htD20_cs
    have hbd := hcm.2 G hG_sm hG_K_sub
    have hcs_eq : c.s + (-a0) - 1 = fs.st.ε - 1 := by linarith [hcs_a0]
    have hgam_le : (dpqW9 n p q : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
        commGammaMatrix c.s (-a0) tilde_D2_0 ≤ c.GammaStar := by
      have h1 : (dpqW9 n p q : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
          commGammaMatrix c.s (-a0) tilde_D2_0 = ac.gammaBracketMatrix c.s (-a0) ac.ops.D2_0 := rfl
      rw [h1]
      exact (le_ampConstGammaAt_D2_0 ac c.s (-a0)).trans
        (ampConstGammaAt_le_GammaStar ac k c.s (Or.inr (Or.inl rfl)))
    calc vecTangentialNorm (-a0) comm0
        ≤ ENNReal.ofReal ((dpqW9 n p q : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
            commGammaMatrix c.s (-a0) tilde_D2_0) * vecTangentialNorm (c.s + (-a0) - 1) G := hbd
      _ ≤ ENNReal.ofReal c.GammaStar * vecTangentialNorm fs.st.ε G := by
            rw [hcs_eq]
            exact mul_le_mul (ENNReal.ofReal_le_ofReal hgam_le)
              (ap_vecTangentialNorm_mono hε_sub_le G) zero_le zero_le
      _ ≤ ENNReal.ofReal c.GammaStar * ENNReal.ofReal (c.betaG * uNorm) :=
            mul_le_mul_of_nonneg_left hG_norm zero_le
      _ = ENNReal.ofReal (c.GammaStar * (c.betaG * uNorm)) := (ENNReal.ofReal_mul hGamma_nn).symm
  have hI70_bd : ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (comm0 a y)‖ ≤
      c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by
    have h1 := ap_norm_vecIntegral_le a0 _ _ gv comm0 hgv_mem hcomm0_mem hgv_a0_fin
      (hcomm0_bd.trans_lt ENNReal.ofReal_lt_top) hgv_bd hcomm0_bd (by positivity)
      (mul_nonneg hGamma_nn (mul_nonneg hbetaG_nn huNorm_nn))
    refine h1.trans ?_
    have hc : 0 ≤ c.betaG * (c.GammaStar * c.Ck3) :=
      mul_nonneg hbetaG_nn (mul_nonneg hGamma_nn hCk3_nn)
    have hnu_u : 0 ≤ ao.nuW * uNorm := mul_nonneg hν_nn huNorm_nn
    calc c.Ck3 * (σ ^ k)⁻¹ * ao.nuW * (c.GammaStar * (c.betaG * uNorm))
        = (c.betaG * (c.GammaStar * c.Ck3)) * (σ ^ k)⁻¹ * (ao.nuW * uNorm) := by ring
      _ ≤ (c.betaG * (c.GammaStar * c.Ck3)) * (σ ^ (k + 1))⁻¹ * (ao.nuW * uNorm) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_inv_pow hc) hnu_u
      _ = c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by ring
  let comm_i : Fin (2 * n - 1) → ChartVec n p (q - 1) := fun i =>
    commBesselMatrix c.s (tilde_D2 i) (fun b => partialTangentialH i (G b))
  have hpthG_sm : ∀ i b, SmoothOnHalfSpaceW9 Set.univ (partialTangentialH i (G b)) := fun i b =>
    ap_smoothOnHalfSpaceW9_partialTangentialH i (hG_sm b)
  have hpthG_van : ∀ i b, ∀ y ∈ HalfSpace n, y ∉ tsupport ac.chi →
      partialTangentialH i (G b) y = 0 := fun i b y hyH hyK =>
    ap_partialTangentialH_eq_zero_of_vanish i (isClosed_tsupport ac.chi)
      (fun w _ hw => hG_van b w hw) hyH hyK
  have hpthG_K : ∀ i b, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
      ∀ y ∈ HalfSpace n, y ∉ K → partialTangentialH i (G b) y = 0 := fun i b =>
    ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, hpthG_van i b⟩
  have hpthG_K_sub : ∀ i b, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
      ∀ y ∈ HalfSpace n, y ∉ K → partialTangentialH i (G b) y = 0 := fun i b =>
    ⟨tsupport ac.chi ∩ HalfSpace n,
      ac.compactSupport_chi.isCompact.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1)),
      Set.inter_subset_right, fun y hyH hyK => hpthG_van i b y hyH fun hc => hyK ⟨hc, hyH⟩⟩
  have hcomm_i_mem : ∀ i a, MeasureTheory.MemLp (comm_i i a) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun i a =>
    ap_memLp_finset_sum Finset.univ _ fun b _ =>
      (ap_commBessel_smooth_and_memLp hn c.s (htD2_cd i a b) (htD2_cs i a b)
        (hpthG_sm i b) (hpthG_K i b)).2.1
  have hcomm_i_bd : ∀ i, vecTangentialNorm (-a0) (comm_i i) ≤
      ENNReal.ofReal (c.GammaStar * (c.betaG * uNorm)) := fun i => by
    have hcm := (commutator hn c.s (-a0)).2 ac.card_formIdx_pred_le_dpq ac.card_formIdx_curr_le_dpq
      (tilde_D2 i) (htD2_cd i) (htD2_cs i)
    have hbd := hcm.2 (fun b => partialTangentialH i (G b)) (hpthG_sm i) (hpthG_K_sub i)
    have hcs_eq : c.s + (-a0) - 1 = fs.st.ε - 1 := by linarith [hcs_a0]
    have hgam_le : (dpqW9 n p q : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
        commGammaMatrix c.s (-a0) (tilde_D2 i) ≤ c.GammaStar := by
      have h1 : (dpqW9 n p q : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
          commGammaMatrix c.s (-a0) (tilde_D2 i) = ac.gammaBracketMatrix c.s (-a0) (ac.ops.D2 i) := rfl
      rw [h1]
      exact (le_ampConstGammaAt_D2 ac c.s (-a0) i).trans
        (ampConstGammaAt_le_GammaStar ac k c.s (Or.inr (Or.inl rfl)))
    have hpth_bd : vecTangentialNorm (fs.st.ε - 1) (fun b => partialTangentialH i (G b)) ≤
        vecTangentialNorm fs.st.ε G := by
      have h1 := ap_vecTangentialNorm_le_of_componentwise (fs.st.ε - 1) fs.st.ε 1 zero_le_one
          (fun b => partialTangentialH i (G b)) G fun b => by
        have hfb := (((fourierBasic (n := n) 0 fs.st.ε 0).2.1 (G b) (hG_sm b) (hG_K b)).1 i).1
        rwa [ENNReal.ofReal_one, one_mul]
      rwa [ENNReal.ofReal_one, one_mul] at h1
    calc vecTangentialNorm (-a0) (comm_i i)
        ≤ ENNReal.ofReal ((dpqW9 n p q : ℝ) * |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |-a0|) / 2 : ℝ) *
            commGammaMatrix c.s (-a0) (tilde_D2 i)) *
            vecTangentialNorm (c.s + (-a0) - 1) (fun b => partialTangentialH i (G b)) := hbd
      _ ≤ ENNReal.ofReal c.GammaStar * vecTangentialNorm fs.st.ε G := by
            rw [hcs_eq]
            exact mul_le_mul (ENNReal.ofReal_le_ofReal hgam_le) hpth_bd zero_le zero_le
      _ ≤ ENNReal.ofReal c.GammaStar * ENNReal.ofReal (c.betaG * uNorm) :=
            mul_le_mul_of_nonneg_left hG_norm zero_le
      _ = ENNReal.ofReal (c.GammaStar * (c.betaG * uNorm)) := (ENNReal.ofReal_mul hGamma_nn).symm
  have hI7i_bd : ∀ i : Fin (2 * n - 1),
      ‖∫ y in HalfSpace n, ∑ a : FormIdx n p (q - 1), gv a y * starRingEnd ℂ (comm_i i a y)‖ ≤
        c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := fun i => by
    have h1 := ap_norm_vecIntegral_le a0 _ _ gv (comm_i i) hgv_mem (hcomm_i_mem i) hgv_a0_fin
      ((hcomm_i_bd i).trans_lt ENNReal.ofReal_lt_top) hgv_bd (hcomm_i_bd i) (by positivity)
      (mul_nonneg hGamma_nn (mul_nonneg hbetaG_nn huNorm_nn))
    refine h1.trans ?_
    have hc : 0 ≤ c.betaG * (c.GammaStar * c.Ck3) :=
      mul_nonneg hbetaG_nn (mul_nonneg hGamma_nn hCk3_nn)
    have hnu_u : 0 ≤ ao.nuW * uNorm := mul_nonneg hν_nn huNorm_nn
    calc c.Ck3 * (σ ^ k)⁻¹ * ao.nuW * (c.GammaStar * (c.betaG * uNorm))
        = (c.betaG * (c.GammaStar * c.Ck3)) * (σ ^ k)⁻¹ * (ao.nuW * uNorm) := by ring
      _ ≤ (c.betaG * (c.GammaStar * c.Ck3)) * (σ ^ (k + 1))⁻¹ * (ao.nuW * uNorm) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_inv_pow hc) hnu_u
      _ = c.betaG * (c.GammaStar * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW * uNorm := by ring
  -- Steps 8–11: `Y := [Λ^s, tilde_a] GN`, IBP, `‖I₁₀‖`, and `‖I₁₁‖`
  have hpn_gv_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (partialNormalH (gv a)) := fun a =>
    ap_smoothOnHalfSpaceW9_partialNormalH (hgv_sm a)
  have hpn_gv_bd : vecTangentialNorm a1 (fun a => partialNormalH (gv a)) ≤
      ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
    hAC.2.2.2.2.2
  let Y : ChartVec n p (q - 1) := fun a => commBessel c.s tilde_a (GN a)
  let commB11 : ChartVec n p (q - 1) := fun a => commBessel c.s b2_a (GN a)
  obtain ⟨hY_props, hY_bdry, hpn_gv_mem, hI10_bd, hcommB11_mem, hI11_bd⟩ :=
    ap_ampPairing_I10_I11 c ao hn uNorm huNorm_nn hν_nn hσ_inv_pow a0 a1 rfl rfl hcs_a0 hcs_a1
      hε_sub_le hbetaG_nn hCk3_nn hCk4_nn hGamma_nn tilde_a rfl hta_cd hta_cs b2_a rfl hb2_cd
      hb2_cs GN hGN_sm hGN_van hGN_K hGN_K_sub hGN_bdry hGN_norm gv hgv_mem hgv_cs
      hgv_bd hpn_gv_sm hpn_gv_bd
  exact ap_ampPairing_combine c ao hn uNorm w₁ w₂ R hl2_eq
    (fun a y => ao.tildev a y * starRingEnd ℂ ((C_inv y).mulVec (fun b => ΛG b y) a) *
      (fs.st.stdSys.tildeKappa y : ℂ))
    V1 hV1_mem ΛG hΛG_mem gv hgv_sm hgv_cs hgv_mem ΛN3u hΛN3u_mem comm_i hcomm_i_mem
    comm0 hcomm0_mem Y hY_props hY_bdry hpn_gv_mem commB11 hcommB11_mem
    hR_split hterm1_id hI1_bd hI3_bd hI70_bd hI7i_bd hI10_bd hI11_bd

end Catlin.C83.W9
