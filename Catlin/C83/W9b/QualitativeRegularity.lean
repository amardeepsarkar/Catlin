import Catlin.C83.W9a.Standing
import Catlin.C83.W9a.DomAdjoint
import Catlin.Cited.W9KohnNirenberg
import Catlin.Cited.W9SobolevEmbedding
import Catlin.Cited.SmoothUrysohn
import Catlin.Standard.DbarTheory.W9Friedrichs
import Catlin.Standard.Calculus.FundamentalLemma

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate Topology MeasureTheory

namespace Catlin.C83.W9

section QualitativeHelpers

private lemma memHsOn_iff_inHsOn {n : ℕ} (Ω : Set (Cn n)) (s : ℝ) (f : Cn n → ℂ) :
    Standard.FourierSobolev.W9KohnNirenberg.MemHsOn Ω s f ↔
      Standard.FourierSobolev.InHsOn Ω s f := by
  unfold Standard.FourierSobolev.W9KohnNirenberg.MemHsOn
    Standard.FourierSobolev.W9KohnNirenberg.MemHs
    Standard.FourierSobolev.W9KohnNirenberg.sobolevNormSq
    Standard.FourierSobolev.InHsOn
    Standard.FourierSobolev.InHs
    Standard.FourierSobolev.sobolevNormSq
    Standard.FourierSobolev.sobolevWeight
  rfl

private lemma qr_dVg_ac_volume {n : ℕ} (S : Setting n) :
    S.dVg.restrict S.Ω ≪ MeasureTheory.volume.restrict S.Ω :=
  Catlin.Standard.DbarTheory.W9Friedrichs.metricMeasure_restrict_ac_volume S.isOpen_Ω S.kappa

private lemma qr_volume_ac_dVg {n : ℕ} (S : Setting n) :
    MeasureTheory.volume.restrict S.Ω ≪ S.dVg.restrict S.Ω :=
  Catlin.Standard.DbarTheory.W9Friedrichs.volume_restrict_ac_metricMeasure S.isOpen_Ω
    S.continuousOn_kappa_closure (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))

private lemma qr_memL2Form_congr_ae {n p q : ℕ} {S : Setting n} {u w : PQForm n p q}
    (h : u =ᵐ[S.dVg.restrict S.Ω] w) (hu : MemL2Form S u) : MemL2Form S w := by
  refine ⟨hu.1.congr h, ?_⟩
  have heq : (fun z => S.fiberNormSq z (u z)) =ᵐ[S.dVg.restrict S.Ω]
      fun z => S.fiberNormSq z (w z) :=
    h.mono fun z hz => by simp [hz]
  exact (MeasureTheory.integrable_congr heq).mp hu.2

private lemma qr_isWeakDbar_congr_ae_left {n p q : ℕ} {S : Setting n}
    {u₁ u₂ : PQForm n p q} {g : PQForm n p (q + 1)}
    (h : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (h1 : IsWeakDbar S u₁ g) : IsWeakDbar S u₂ g := by
  have hvol : u₁ =ᵐ[MeasureTheory.volume.restrict S.Ω] u₂ := (qr_volume_ac_dVg S).ae_eq h
  refine ⟨qr_memL2Form_congr_ae h h1.1, h1.2.1, fun I J ψ hψ => ?_⟩
  rw [h1.2.2 I J ψ hψ]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine MeasureTheory.setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
  filter_upwards [(MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mp hvol]
    with z hz hzΩ
  change PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z =
    PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z
  simp [PQForm.coeff, hz hzΩ]

private lemma qr_isDbarStar_congr_ae {n p q : ℕ} {S : Setting n} (hq : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (hw : w₁ =ᵐ[S.dVg.restrict S.Ω] w₂)
    (h1 : IsDbarStar S u₁ w₁) : IsDbarStar S u₂ w₂ := by
  obtain ⟨hqn, hu1, hrest⟩ := h1
  simp only [hq, ↓reduceIte] at hrest
  refine ⟨hqn, qr_memL2Form_congr_ae hu hu1, ?_⟩
  simp only [hq, ↓reduceIte]
  refine ⟨qr_memL2Form_congr_ae hw hrest.1, fun v g hvg => ?_⟩
  rw [← Standard.FourierSobolev.W9KohnNirenberg.l2Inner_congr_right hu,
    ← Standard.FourierSobolev.W9KohnNirenberg.l2Inner_congr_right hw]
  exact hrest.2 v g hvg

private lemma qr_ckInterClosureW9_congr {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {f g : E → F}
    (heq : Set.EqOn f g (O ∩ closure I)) (hf : CkInterClosureW9 k I O f) :
    CkInterClosureW9 k I O g := by
  have heq_open : Set.EqOn f g (O ∩ I) := fun x hx => heq ⟨hx.1, subset_closure hx.2⟩
  refine ⟨hf.1.congr fun x hx => (heq_open hx).symm,
    hf.2.1.congr fun x hx => (heq hx).symm, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf.2.2 m hm1 hmk
  refine ⟨Dm, hDm_cont, fun x hx => ?_⟩
  have hloc : f =ᶠ[𝓝 x] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, (hO.inter hI).mem_nhds hx, heq_open⟩
  rw [hDm_eq x hx, (hloc.iteratedFDeriv ℝ m).eq_of_nhds]

private lemma qr_smoothUpToBoundaryW9_congr {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) {f g : Cn n → F}
    (heq : Set.EqOn f g (O ∩ closure Ω)) (hf : SmoothUpToBoundaryW9 Ω O f) :
    SmoothUpToBoundaryW9 Ω O g :=
  fun k => qr_ckInterClosureW9_congr hΩ hO heq (hf k)

private lemma qr_ckInterClosureW9_of_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k l : ℕ} (hkl : k ≤ l) {I O : Set E} {f : E → F}
    (hf : CkInterClosureW9 l I O f) : CkInterClosureW9 k I O f :=
  ⟨hf.1.of_le (by exact_mod_cast hkl), hf.2.1, fun m hm1 hmk => hf.2.2 m hm1 (hmk.trans hkl)⟩

private lemma qr_ckInterClosureW9_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {f g : E → F}
    (hf : CkInterClosureW9 k I O f) (hg : CkInterClosureW9 k I O g) :
    CkInterClosureW9 k I O (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun m hm1 hmk => ?_⟩
  obtain ⟨Df, hDf_cont, hDf_eq⟩ := hf.2.2 m hm1 hmk
  obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨fun x => Df x + Dg x, hDf_cont.add hDg_cont, fun x hx => ?_⟩
  have hf_m : ContDiffAt ℝ m f x :=
    (hf.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by exact_mod_cast hmk)
  have hg_m : ContDiffAt ℝ m g x :=
    (hg.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by exact_mod_cast hmk)
  change Df x + Dg x = iteratedFDeriv ℝ m (f + g) x
  rw [hDf_eq x hx, hDg_eq x hx, iteratedFDeriv_add_apply hf_m hg_m]

private lemma qr_ckInterClosureW9_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {f : E → F}
    (hf : CkInterClosureW9 (k + 1) I O f) :
    ∃ D₁ : E → (E →L[ℝ] F),
      (∀ x ∈ O ∩ I, D₁ x = fderiv ℝ f x) ∧
      CkInterClosureW9 k I O D₁ := by
  obtain ⟨D1raw, hD1_cont, hD1_eq⟩ := hf.2.2 1 le_rfl (by omega)
  let D₁ : E → (E →L[ℝ] F) := fun x => continuousMultilinearCurryFin1 ℝ E F (D1raw x)
  have hD₁_eq : ∀ x ∈ O ∩ I, D₁ x = fderiv ℝ f x := by
    intro x hx
    ext1 v
    rw [continuousMultilinearCurryFin1_apply, hD1_eq x hx, iteratedFDeriv_one_apply]
    rfl
  have hD₁_cd : ContDiffOn ℝ k D₁ (O ∩ I) :=
    (hf.1.fderiv_of_isOpen (hO.inter hI) (by simp)).congr hD₁_eq
  have hD₁_cont : ContinuousOn D₁ (O ∩ closure I) :=
    (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn hD1_cont
  refine ⟨D₁, hD₁_eq, hD₁_cd, hD₁_cont, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm1, hDm1_cont, hDm1_eq⟩ := hf.2.2 (m + 1) (by omega) (by omega)
  let Dm : E → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) (E →L[ℝ] F) :=
    fun x => continuousMultilinearCurryRightEquiv' ℝ m E F (Dm1 x)
  refine ⟨Dm, (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn hDm1_cont,
    fun x hx => ?_⟩
  have hev : D₁ =ᶠ[𝓝 x] fderiv ℝ f :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, (hO.inter hI).mem_nhds hx, hD₁_eq⟩
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  have hcomp := congrArg (continuousMultilinearCurryRightEquiv' ℝ m E F) (hDm1_eq x hx)
  change Dm x = continuousMultilinearCurryRightEquiv' ℝ m E F (iteratedFDeriv ℝ (m + 1) f x) at hcomp
  rw [hcomp, iteratedFDeriv_succ_eq_comp_right]
  simp

private lemma qr_ckInterClosureW9_bilinear {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) :
    ∀ k : ℕ, ∀ {G₁ G₂ G₃ : Type}
      [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
      (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {f₁ : E → G₁} {f₂ : E → G₂},
      CkInterClosureW9 k I O f₁ → CkInterClosureW9 k I O f₂ →
      CkInterClosureW9 k I O (fun x => B (f₁ x) (f₂ x)) := by
  intro k
  induction k with
  | zero =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B f₁ f₂ hf₁ hf₂
    refine ⟨(B.contDiff.comp_contDiffOn hf₁.1).clm_apply hf₂.1,
      (B.continuous.comp_continuousOn hf₁.2.1).clm_apply hf₂.2.1, fun m hm1 hmk => ?_⟩
    omega
  | succ k ih =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B f₁ f₂ hf₁ hf₂
    have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun x => B (f₁ x) (f₂ x)) (O ∩ I) :=
      (B.contDiff.comp_contDiffOn hf₁.1).clm_apply hf₂.1
    have hcont : ContinuousOn (fun x => B (f₁ x) (f₂ x)) (O ∩ closure I) :=
      (B.continuous.comp_continuousOn hf₁.2.1).clm_apply hf₂.2.1
    refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hm'k : m' ≤ k := by omega
    obtain ⟨D₁, hD₁_eq, hD₁_ck⟩ := qr_ckInterClosureW9_fderiv hI hO hf₁
    obtain ⟨D₂, hD₂_eq, hD₂_ck⟩ := qr_ckInterClosureW9_fderiv hI hO hf₂
    let B₁ : G₁ →L[ℝ] (E →L[ℝ] G₂) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₂ G₃).comp B
    let B₂ : G₂ →L[ℝ] (E →L[ℝ] G₁) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₁ G₃).comp B.flip
    have hterm1 : CkInterClosureW9 k I O (fun x => B₁ (f₁ x) (D₂ x)) :=
      ih B₁ (qr_ckInterClosureW9_of_le (Nat.le_succ k) hf₁) hD₂_ck
    have hterm2 : CkInterClosureW9 k I O (fun x => B₂ (f₂ x) (D₁ x)) :=
      ih B₂ (qr_ckInterClosureW9_of_le (Nat.le_succ k) hf₂) hD₁_ck
    have hsum : CkInterClosureW9 k I O (fun x => B₁ (f₁ x) (D₂ x) + B₂ (f₂ x) (D₁ x)) :=
      qr_ckInterClosureW9_add hI hO hterm1 hterm2
    have hsum_eq : ∀ x ∈ O ∩ I,
        B₁ (f₁ x) (D₂ x) + B₂ (f₂ x) (D₁ x) = fderiv ℝ (fun y => B (f₁ y) (f₂ y)) x := by
      intro x hx
      have hd₁ : HasFDerivAt f₁ (D₁ x) x := by
        rw [hD₁_eq x hx]
        exact ((hf₁.1.differentiableOn (by simp)) x hx).differentiableAt ((hO.inter hI).mem_nhds hx)
          |>.hasFDerivAt
      have hd₂ : HasFDerivAt f₂ (D₂ x) x := by
        rw [hD₂_eq x hx]
        exact ((hf₂.1.differentiableOn (by simp)) x hx).differentiableAt ((hO.inter hI).mem_nhds hx)
          |>.hasFDerivAt
      have hB := (B.isBoundedBilinearMap.hasFDerivAt (f₁ x, f₂ x)).comp x (hd₁.prodMk hd₂)
      have hB_eq : (fun y => B (f₁ y) (f₂ y)) = (fun p : G₁ × G₂ => B p.1 p.2) ∘ fun y => (f₁ y, f₂ y) :=
        rfl
      rw [← hB_eq] at hB
      rw [hB.fderiv]
      ext v
      simp [B₁, B₂]
    cases m' with
    | zero =>
      refine ⟨fun x => (continuousMultilinearCurryRightEquiv' ℝ 0 E G₃).symm
          ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] G₃)).symm
            (B₁ (f₁ x) (D₂ x) + B₂ (f₂ x) (D₁ x))), ?_, fun x hx => ?_⟩
      · exact (continuousMultilinearCurryRightEquiv' ℝ 0 E G₃).symm.continuous.comp_continuousOn
          ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] G₃)).symm.continuous.comp_continuousOn hsum.2.1)
      · dsimp only
        rw [hsum_eq x hx, iteratedFDeriv_succ_eq_comp_right]
        rfl
    | succ r =>
      obtain ⟨Dr, hDr_cont, hDr_eq⟩ := hsum.2.2 (r + 1) (by omega) hm'k
      refine ⟨fun x => (continuousMultilinearCurryRightEquiv' ℝ (r + 1) E G₃).symm (Dr x), ?_,
        fun x hx => ?_⟩
      · exact (continuousMultilinearCurryRightEquiv' ℝ (r + 1) E G₃).symm.continuous.comp_continuousOn
          hDr_cont
      · dsimp only
        have hev : (fun y => B₁ (f₁ y) (D₂ y) + B₂ (f₂ y) (D₁ y)) =ᶠ[𝓝 x]
            fderiv ℝ (fun y => B (f₁ y) (f₂ y)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, (hO.inter hI).mem_nhds hx, hsum_eq⟩
        rw [hDr_eq x hx, (hev.iteratedFDeriv ℝ (r + 1)).eq_of_nhds]
        conv_rhs => rw [iteratedFDeriv_succ_eq_comp_right]
        rfl

private lemma qr_smoothUpToBoundaryW9_bilinear {n : ℕ} {G₁ G₂ G₃ : Type}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {f₁ : Cn n → G₁} {f₂ : Cn n → G₂}
    (hf₁ : SmoothUpToBoundaryW9 Ω O f₁) (hf₂ : SmoothUpToBoundaryW9 Ω O f₂) :
    SmoothUpToBoundaryW9 Ω O (fun z => B (f₁ z) (f₂ z)) :=
  fun k => qr_ckInterClosureW9_bilinear hΩ hO k B (hf₁ k) (hf₂ k)

private lemma qr_smoothUpToBoundaryW9_mul {n : ℕ} {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    {f₁ f₂ : Cn n → ℂ} (hf₁ : SmoothUpToBoundaryW9 Ω O f₁) (hf₂ : SmoothUpToBoundaryW9 Ω O f₂) :
    SmoothUpToBoundaryW9 Ω O (fun z => f₁ z * f₂ z) :=
  qr_smoothUpToBoundaryW9_bilinear hΩ hO (ContinuousLinearMap.mul ℝ ℂ) hf₁ hf₂

private lemma qr_smoothUpToBoundaryW9_of_contDiffOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hO : IsOpen O) {f : Cn n → F} (hf : ContDiffOn ℝ ∞ f O) :
    SmoothUpToBoundaryW9 Ω O f := by
  intro k
  refine ⟨(hf.of_le (by simp)).mono Set.inter_subset_left, hf.continuousOn.mono Set.inter_subset_left,
    fun m _ _ => ?_⟩
  refine ⟨iteratedFDeriv ℝ m f,
    (ContinuousOn.continuousOn_iteratedFDeriv hf hO (by simp)).mono Set.inter_subset_left,
    fun _ _ => rfl⟩

private lemma qr_smoothUpToBoundaryW9_linear {n : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) (T : F →L[ℝ] G) {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 Ω O f) :
    SmoothUpToBoundaryW9 Ω O (fun z => T (f z)) := by
  intro k
  obtain ⟨hcd, hcont, hder⟩ := hf k
  refine ⟨T.contDiff.comp_contDiffOn hcd, T.continuous.comp_continuousOn hcont, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
  refine ⟨fun z => T.compContinuousMultilinearMap (Dm z),
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => Cn n) F G T).continuous.comp_continuousOn
      hDm_cont, fun z hz => ?_⟩
  have hev : (fun w => T (f w)) = T ∘ f := rfl
  have hf_at : ContDiffAt ℝ k f z := hcd.contDiffAt ((hO.inter hΩ).mem_nhds hz)
  change T.compContinuousMultilinearMap (Dm z) = iteratedFDeriv ℝ m (fun w => T (f w)) z
  rw [hDm_eq z hz, hev, T.iteratedFDeriv_comp_left (hf_at.of_le (by exact_mod_cast hmk)) le_rfl]

private lemma qr_smoothUpToBoundaryW9_add {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) {f g : Cn n → F}
    (hf : SmoothUpToBoundaryW9 Ω O f) (hg : SmoothUpToBoundaryW9 Ω O g) :
    SmoothUpToBoundaryW9 Ω O (fun z => f z + g z) :=
  fun k => qr_ckInterClosureW9_add hΩ hO (hf k) (hg k)

private lemma qr_smoothUpToBoundaryW9_sum {n : ℕ} {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) (s : Finset ι)
    {Ffn : ι → Cn n → F} (hF : ∀ i ∈ s, SmoothUpToBoundaryW9 Ω O (Ffn i)) :
    SmoothUpToBoundaryW9 Ω O (fun z => ∑ i ∈ s, Ffn i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact SmoothUpToBoundaryW9.zero Ω O
  | insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, Ffn i z) = fun z => Ffn a z + ∑ i ∈ s, Ffn i z := by
      funext z; exact Finset.sum_insert ha
    rw [heq]
    exact qr_smoothUpToBoundaryW9_add hΩ hO (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma qr_smoothUpToBoundaryW9_ofCoeff {n r s : ℕ}
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    {c : MultiIdx n r → MultiIdx n s → Cn n → ℂ}
    (hc : ∀ I K, SmoothUpToBoundaryW9 Ω O (c I K)) :
    SmoothUpToBoundaryW9 Ω O (PQForm.ofCoeff c) := by
  have heq : PQForm.ofCoeff c = fun z => ∑ I : MultiIdx n r, ∑ K : MultiIdx n s,
      ((ContinuousLinearMap.id ℝ ℂ).smulRight
        (EuclideanSpace.single (I, K) 1 : FormFiber n r s)) (c I K z) := by
    funext z
    exact Catlin.Standard.Algebra.formFiber_eq_sum_single (PQForm.ofCoeff c z)
  rw [heq]
  exact qr_smoothUpToBoundaryW9_sum hΩ hO Finset.univ fun I _ =>
    qr_smoothUpToBoundaryW9_sum hΩ hO Finset.univ fun K _ =>
      qr_smoothUpToBoundaryW9_linear hΩ hO _ (hc I K)

private lemma qr_smoothUpToBoundaryW9_coeff {n r s : ℕ}
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    {u : PQForm n r s} (hu : SmoothUpToBoundaryW9 Ω O u) (I : MultiIdx n r) (K : MultiIdx n s) :
    SmoothUpToBoundaryW9 Ω O (PQForm.coeff u I K) := by
  let Pr : FormFiber n r s →L[ℝ] ℂ :=
    (EuclideanSpace.proj ((I, K) : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).restrictScalars ℝ
  exact qr_smoothUpToBoundaryW9_linear hΩ hO Pr hu

private lemma qr_smoothUpToBoundaryW9_fderivLim {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 Ω O f) :
    SmoothUpToBoundaryW9 Ω O (fderivLim Ω f) := by
  intro k
  obtain ⟨D₁, hD₁_eq, hD₁_ck⟩ := qr_ckInterClosureW9_fderiv hΩ hO (hf (k + 1))
  have heq : Set.EqOn D₁ (fderivLim Ω f) (O ∩ closure Ω) := by
    intro z hz
    have hΩO : 𝓝[O ∩ Ω] z = 𝓝[Ω] z :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz.1))
    have ht : Filter.Tendsto D₁ (𝓝[O ∩ Ω] z) (𝓝 (D₁ z)) :=
      ((hD₁_ck.2.1 z hz).mono (Set.inter_subset_inter_right O subset_closure)).tendsto
    have hev : D₁ =ᶠ[𝓝[O ∩ Ω] z] fderiv ℝ f :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ Ω, self_mem_nhdsWithin, hD₁_eq⟩
    exact (fderivLim_eq_of_tendsto hz.2 ((hΩO ▸ ht).congr' (hΩO ▸ hev))).symm
  exact qr_ckInterClosureW9_congr hΩ hO heq hD₁_ck

private lemma qr_smoothUpToBoundaryW9_dzLim {n : ℕ} {Ω O : Set (Cn n)}
    (hΩ : IsOpen Ω) (hO : IsOpen O) (j : Fin n) {f : Cn n → ℂ}
    (hf : SmoothUpToBoundaryW9 Ω O f) :
    SmoothUpToBoundaryW9 Ω O (dzLim Ω j f) := by
  let T : (Cn n →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ((1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (Cn.e j) -
      Complex.I • ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e j))).restrictScalars ℝ
  have heq : dzLim Ω j f = fun z => T (fderivLim Ω f z) := by
    funext z
    simp [T, dzLim, sub_eq_add_neg]
    ring
  rw [heq]
  exact qr_smoothUpToBoundaryW9_linear hΩ hO T (qr_smoothUpToBoundaryW9_fderivLim hΩ hO hf)

private lemma qr_smoothUpToBoundaryW9_dzbarLim {n : ℕ} {Ω O : Set (Cn n)}
    (hΩ : IsOpen Ω) (hO : IsOpen O) (j : Fin n) {f : Cn n → ℂ}
    (hf : SmoothUpToBoundaryW9 Ω O f) :
    SmoothUpToBoundaryW9 Ω O (dzbarLim Ω j f) := by
  let T : (Cn n →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ((1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (Cn.e j) +
      Complex.I • ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e j))).restrictScalars ℝ
  have heq : dzbarLim Ω j f = fun z => T (fderivLim Ω f z) := by
    funext z
    simp [T, dzbarLim]
    ring
  rw [heq]
  exact qr_smoothUpToBoundaryW9_linear hΩ hO T (qr_smoothUpToBoundaryW9_fderivLim hΩ hO hf)

private lemma qr_smoothUpToBoundaryW9_dbar {n p q : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) {u : PQForm n p q}
    (hu : SmoothUpToBoundaryW9 S.Ω O u) :
    SmoothUpToBoundaryW9 S.Ω O (S.dbar u) := by
  unfold Setting.dbar
  refine qr_smoothUpToBoundaryW9_ofCoeff S.isOpen_Ω hO fun I J => ?_
  refine qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
    (qr_smoothUpToBoundaryW9_of_contDiffOn hO contDiffOn_const) ?_
  refine qr_smoothUpToBoundaryW9_sum S.isOpen_Ω hO J.1.attach fun k _ => ?_
  refine qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
    (qr_smoothUpToBoundaryW9_of_contDiffOn hO contDiffOn_const) ?_
  exact qr_smoothUpToBoundaryW9_dzbarLim S.isOpen_Ω hO k.1
    (qr_smoothUpToBoundaryW9_coeff S.isOpen_Ω hO hu I (MultiIdx.erase J k.1 k.2))

private lemma qr_smoothUpToBoundaryW9_dbarPred {n p q : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) {v : PQForm n p (q - 1)}
    (hv : SmoothUpToBoundaryW9 S.Ω O v) :
    SmoothUpToBoundaryW9 S.Ω O (S.dbarPred v) := by
  unfold Setting.dbarPred
  refine qr_smoothUpToBoundaryW9_ofCoeff S.isOpen_Ω hO fun I J => ?_
  refine qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
    (qr_smoothUpToBoundaryW9_of_contDiffOn hO contDiffOn_const) ?_
  refine qr_smoothUpToBoundaryW9_sum S.isOpen_Ω hO J.1.attach fun k _ => ?_
  refine qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
    (qr_smoothUpToBoundaryW9_of_contDiffOn hO contDiffOn_const) ?_
  exact qr_smoothUpToBoundaryW9_dzbarLim S.isOpen_Ω hO k.1
    (qr_smoothUpToBoundaryW9_coeff S.isOpen_Ω hO hv I (MultiIdx.erasePred J k.1 k.2))

private lemma qr_smoothUpToBoundaryW9_vartheta {n p q : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_Nhd : O ⊆ S.Nhd) {u : PQForm n p q}
    (hu : SmoothUpToBoundaryW9 S.Ω O u) :
    SmoothUpToBoundaryW9 S.Ω O (S.vartheta u) := by
  cases q with
  | zero =>
    rw [S.vartheta_zero_deg]
    exact SmoothUpToBoundaryW9.zero S.Ω O
  | succ r =>
    let tildeH : PQForm n p (r + 1) := fun z => (S.kappa z : ℂ) • metricSharp (S.G z) (u z)
    have hκ : SmoothUpToBoundaryW9 S.Ω O (fun z => (S.kappa z : ℂ)) :=
      qr_smoothUpToBoundaryW9_of_contDiffOn hO
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa).mono hO_Nhd)
    have hκinv : SmoothUpToBoundaryW9 S.Ω O (fun z => ((S.kappa z)⁻¹ : ℂ)) := by
      refine qr_smoothUpToBoundaryW9_of_contDiffOn hO ?_
      have hc : ContDiffOn ℝ ∞ (fun z => ((S.kappa z : ℂ)⁻¹)) O :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa).mono hO_Nhd).inv
          fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos (hO_Nhd hz)).ne'
      simpa [Complex.ofReal_inv] using hc
    have hinvG : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ a b) O := fun a b =>
      (S.contDiffOn_inv_G a b).mono hO_Nhd
    have hG : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => S.G z a b) O := fun a b =>
      (S.smooth_G a b).mono hO_Nhd
    have hsharp : SmoothUpToBoundaryW9 S.Ω O (fun z => metricSharp (S.G z) (u z)) := by
      have heq : (fun z => metricSharp (S.G z) (u z)) = PQForm.ofCoeff fun I K z =>
          ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (r + 1),
            PQForm.coeff u I' K' z *
              ((((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
                (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) := by
        funext z
        apply FormFiber.ext
        intro I K
        change FormFiber.coeff (metricSharp (S.G z) (u z)) I K =
          PQForm.coeff (PQForm.ofCoeff fun I K z =>
            ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (r + 1),
              PQForm.coeff u I' K' z *
                ((((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
                  (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det)) I K z
        rw [PQForm.coeff_ofCoeff]
        simp only [metricSharp, C87.exteriorMap, FormFiber.coeff_ofCoeff, PQForm.coeff_apply]
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
      rw [heq]
      refine qr_smoothUpToBoundaryW9_ofCoeff S.isOpen_Ω hO fun I K =>
        qr_smoothUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun I' _ =>
        qr_smoothUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun K' _ => ?_
      refine qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
        (qr_smoothUpToBoundaryW9_coeff S.isOpen_Ω hO hu I' K') ?_
      refine qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
        (qr_smoothUpToBoundaryW9_of_contDiffOn hO ?_)
        (qr_smoothUpToBoundaryW9_of_contDiffOn hO ?_)
      · have hd : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin p),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin p, (S.G z)⁻¹ (I.toTuple k) (I'.toTuple (σ k)) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hd]
        exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hinvG _ _)
      · have hd : (fun z => (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin (r + 1)),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin (r + 1), (S.G z)⁻¹ (K'.toTuple (σ k)) (K.toTuple k) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hd]
        exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hinvG _ _)
    have htH : SmoothUpToBoundaryW9 S.Ω O tildeH :=
      qr_smoothUpToBoundaryW9_bilinear S.isOpen_Ω hO
        (ContinuousLinearMap.lsmul ℝ ℂ (E := FormFiber n p (r + 1))) hκ hsharp
    have hpre : ∀ (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n r),
        SmoothUpToBoundaryW9 S.Ω O (PQForm.prependBar tildeH I k K) := by
      intro I k K
      classical
      by_cases hk : k ∈ K.1
      · have heq : PQForm.prependBar tildeH I k K = 0 := by
          funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        rw [heq]
        exact SmoothUpToBoundaryW9.zero S.Ω O
      · have heq : PQForm.prependBar tildeH I k K =
            fun z => wedgeSign K.1 k * PQForm.coeff tildeH I (MultiIdx.insert k K hk) z := by
          funext z
          simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
            formCoeffExt_of_notMem _ hk]
        rw [heq]
        exact qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
          (qr_smoothUpToBoundaryW9_of_contDiffOn hO contDiffOn_const)
          (qr_smoothUpToBoundaryW9_coeff S.isOpen_Ω hO htH I (MultiIdx.insert k K hk))
    have hinner : SmoothUpToBoundaryW9 S.Ω O fun z =>
        (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z :
          FormFiber n p r) := by
      change SmoothUpToBoundaryW9 S.Ω O (PQForm.ofCoeff fun I K z =>
        -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z)
      refine qr_smoothUpToBoundaryW9_ofCoeff S.isOpen_Ω hO fun I K => ?_
      refine qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
        (qr_smoothUpToBoundaryW9_of_contDiffOn hO contDiffOn_const) ?_
      exact qr_smoothUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun k _ =>
        qr_smoothUpToBoundaryW9_dzLim S.isOpen_Ω hO k (hpre I k K)
    have hflat : SmoothUpToBoundaryW9 S.Ω O (fun z =>
        metricFlat (S.G z) (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z)) := by
      let c : PQForm n p r := fun z => FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z
      have heq : (fun z => metricFlat (S.G z) (c z)) = PQForm.ofCoeff fun I K z =>
          ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n r,
            PQForm.coeff c I' K' z *
              (((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
                ((S.G z).submatrix K'.toTuple K.toTuple).det) := by
        funext z
        apply FormFiber.ext
        intro I K
        change FormFiber.coeff (metricFlat (S.G z) (c z)) I K =
          PQForm.coeff (PQForm.ofCoeff fun I K z =>
            ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n r,
              PQForm.coeff c I' K' z *
                (((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
                  ((S.G z).submatrix K'.toTuple K.toTuple).det)) I K z
        rw [PQForm.coeff_ofCoeff]
        simp only [metricFlat, C87.exteriorMap, FormFiber.coeff_ofCoeff, PQForm.coeff_apply]
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
      change SmoothUpToBoundaryW9 S.Ω O (fun z => metricFlat (S.G z) (c z))
      rw [heq]
      refine qr_smoothUpToBoundaryW9_ofCoeff S.isOpen_Ω hO fun I K =>
        qr_smoothUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun I' _ =>
        qr_smoothUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun K' _ => ?_
      refine qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
        (qr_smoothUpToBoundaryW9_coeff S.isOpen_Ω hO hinner I' K') ?_
      refine qr_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
        (qr_smoothUpToBoundaryW9_of_contDiffOn hO ?_)
        (qr_smoothUpToBoundaryW9_of_contDiffOn hO ?_)
      · have hd : (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin p),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin p, S.G z (I.toTuple k) (I'.toTuple (σ k)) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hd]
        exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hG _ _)
      · have hd : (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin r),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin r, S.G z (K'.toTuple (σ k)) (K.toTuple k) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hd]
        exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hG _ _)
    exact qr_smoothUpToBoundaryW9_bilinear S.isOpen_Ω hO
      (ContinuousLinearMap.lsmul ℝ ℂ (E := FormFiber n p r)) hκinv hflat

private lemma qr_dbarPred_eq_of_eqOn_open {n p q : ℕ} (S : Setting n)
    {v v' : PQForm n p (q - 1)} (heq : ∀ z ∈ S.Ω, v' z = v z) :
    ∀ z ∈ S.Ω, S.dbarPred v' z = S.dbarPred v z := by
  intro z hz
  apply FormFiber.ext
  intro I J
  simp only [FormFiber.coeff, Setting.dbarPred, PQForm.ofCoeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [dzbarLim_eq_of_mem_open S.isOpen_Ω k.1 _ hz,
    dzbarLim_eq_of_mem_open S.isOpen_Ω k.1 _ hz]
  have hev : PQForm.coeff v' I (MultiIdx.erasePred J k.1 k.2) =ᶠ[𝓝 z]
      PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2) := by
    filter_upwards [S.isOpen_Ω.mem_nhds hz] with w hw
    simp [PQForm.coeff, heq w hw]
  simp [dzbar, dzbarDir, hev.fderiv_eq]

private lemma qr_dzLim_eq_of_eqOn_open {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (k : Fin n)
    {f g : Cn n → ℂ} {z : Cn n} (hz : z ∈ Ω) (heq : ∀ w ∈ Ω, f w = g w) :
    dzLim Ω k f z = dzLim Ω k g z := by
  rw [dzLim_eq_of_mem_open hΩ k f hz, dzLim_eq_of_mem_open hΩ k g hz]
  have hev : f =ᶠ[𝓝 z] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hz, heq⟩
  simp [dz, dzDir, hev.fderiv_eq]

private lemma qr_vartheta_eq_of_eqOn_open {n p q : ℕ} (S : Setting n)
    {v v' : PQForm n p q} (heq : ∀ z ∈ S.Ω, v' z = v z) :
    ∀ z ∈ S.Ω, S.vartheta v' z = S.vartheta v z := by
  intro z hz
  cases q with
  | zero => simp
  | succ r =>
    have hform : (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar
            (fun x => (S.kappa x : ℂ) • metricSharp (S.G x) (v' x)) I k K) z :
          FormFiber n p (r + 1 - 1)) =
        FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar
            (fun x => (S.kappa x : ℂ) • metricSharp (S.G x) (v x)) I k K) z := by
      apply FormFiber.ext
      intro I K
      simp only [FormFiber.coeff_ofCoeff]
      refine congrArg (-koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
      exact qr_dzLim_eq_of_eqOn_open S.isOpen_Ω k hz fun w hw => by
        simp only [PQForm.prependBar, FormFiber.prependBar]
        rw [heq w hw]
    unfold Setting.vartheta
    exact congrArg (fun f : FormFiber n p (r + 1 - 1) =>
      ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) f) hform

private lemma qr_dbar_eq_zero_of_isWeakDbar_zero {n p q : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ S.Ω)
    {u : PQForm n p q} (hW : IsWeakDbar S u 0) (hu_sm : SmoothUpToBoundaryW9 S.Ω O u) :
    ∀ z ∈ O, S.dbar u z = 0 := by
  have hd_sm : SmoothUpToBoundaryW9 S.Ω O (S.dbar u) := qr_smoothUpToBoundaryW9_dbar S hO hu_sm
  have hu_cd : ContDiffOn ℝ ∞ u O := by
    have hOO : O ∩ S.Ω = O := Set.inter_eq_left.mpr hO_sub
    simpa [hOO] using hu_sm.contDiffOn_inter
  intro z hz
  apply FormFiber.ext
  intro I J
  have hd_cont : ContinuousOn (PQForm.coeff (S.dbar u) I J) O := by
    have hOO : O ∩ closure S.Ω = O := Set.inter_eq_left.mpr (hO_sub.trans subset_closure)
    simpa [hOO] using (qr_smoothUpToBoundaryW9_coeff S.isOpen_Ω hO hd_sm I J).continuousOn
  have heq0 := Catlin.Standard.Calculus.FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_eq_zero_cplx
    (μ := MeasureTheory.volume) hO hd_cont fun ψ hψ hψc hψ_sub => ?_
  · exact heq0 hz
  have hψ_Ω : C87.IsTestFnOn S.Ω ψ := ⟨hψ, hψc, hψ_sub.trans hO_sub⟩
  have hweak := hW.2.2 I J ψ hψ_Ω
  simp only [PQForm.coeff_zero, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero] at hweak
  have hts_dzbar : ∀ k : Fin n, tsupport (dzbar k ψ) ⊆ O := fun k => by
    have hsub : Function.support (dzbar k ψ) ⊆ tsupport ψ := by
      intro w hw
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd0 : fderiv ℝ ψ w = 0 := by
        rw [hev.fderiv_eq]
        simp
      apply hw
      simp [dzbar, dzbarDir, hfd0]
    exact (closure_minimal hsub (isClosed_tsupport ψ)).trans hψ_sub
  have hibp : ∀ k : {i // i ∈ J.1},
      (∫ w in S.Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) w * dzbar k.1 ψ w) =
        -∫ w in O, dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w := by
    intro k
    have h_sΩ : (∫ w in S.Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) w * dzbar k.1 ψ w) =
        ∫ w, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) w * dzbar k.1 ψ w := by
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have h0 : dzbar k.1 ψ w = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hw (hO_sub (hts_dzbar k.1 hm))
      simp [h0]
    have h_O : (∫ w in O, dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w) =
        ∫ w, dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w := by
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have h0 : ψ w = 0 := image_eq_zero_of_notMem_tsupport fun hm => hw (hψ_sub hm)
      simp [h0]
    rw [h_sΩ, h_O]
    have hf_c1 : ContDiffOn ℝ 1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) O :=
      ((PQForm.contDiffOn_iff_coeff u O).mp hu_cd I (MultiIdx.erase J k.1 k.2)).of_le (by simp)
    have h1 := CConvexGromov.integral_dbarPartial_mul_eq_neg hO hf_c1 ⟨hψ, hψc, hψ_sub⟩ k.1
    have hdz1 : CConvexGromov.dbarPartial k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) =
        dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) :=
      funext fun w => (dzbar_eq_dbarPartial k.1 _ w).symm
    have hdz2 : CConvexGromov.dbarPartial k.1 ψ = dzbar k.1 ψ :=
      funext fun w => (dzbar_eq_dbarPartial k.1 ψ w).symm
    rw [hdz1, hdz2] at h1
    rw [h1, neg_neg]
  have hint : ∀ k ∈ J.1.attach, MeasureTheory.IntegrableOn
      (fun w => wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w) O
      MeasureTheory.volume := by
    intro k _
    have hc_cd : ContDiffOn ℝ ∞ (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) O :=
      (PQForm.contDiffOn_iff_coeff u O).mp hu_cd I (MultiIdx.erase J k.1 k.2)
    have hfd_cont : ContinuousOn (fderiv ℝ (PQForm.coeff u I (MultiIdx.erase J k.1 k.2))) O :=
      hc_cd.continuousOn_fderiv_of_isOpen hO (by simp)
    have hdz_cont : ContinuousOn (dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2))) O := by
      let T : (Cn n →L[ℝ] ℂ) →L[ℝ] ℂ :=
        ((1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (Cn.e k.1) +
          Complex.I • ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e k.1))).restrictScalars ℝ
      have heq : dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) =
          fun w => T (fderiv ℝ (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w) := by
        funext w
        simp [T, dzbar, dzbarDir]
        ring
      rw [heq]
      exact T.continuous.comp_continuousOn hfd_cont
    have hprod_cont : ContinuousOn
        (fun w => wedgeSign J.1 k.1 *
          dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w) O :=
      (continuousOn_const.mul hdz_cont).mul hψ.continuous.continuousOn
    have hiK : MeasureTheory.IntegrableOn
        (fun w => wedgeSign J.1 k.1 *
          dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w)
        (tsupport ψ) MeasureTheory.volume :=
      (hprod_cont.mono hψ_sub).integrableOn_compact hψc.isCompact
    have hiD : MeasureTheory.IntegrableOn
        (fun w => wedgeSign J.1 k.1 *
          dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w)
        (O \ tsupport ψ) MeasureTheory.volume := by
      refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
        (s := O \ tsupport ψ)).congr_fun ?_
        (hO.sdiff (isClosed_tsupport ψ)).measurableSet
      intro w hw
      simp [image_eq_zero_of_notMem_tsupport hw.2]
    have hunion : tsupport ψ ∪ (O \ tsupport ψ) = O := Set.union_sdiff_cancel hψ_sub
    rw [← hunion]
    exact hiK.union hiD
  have hprod : ∀ w ∈ O, PQForm.coeff (S.dbar u) I J w * ψ w =
      koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w := by
    intro w hw
    have hdb := congrArg (fun f : FormFiber n p (q + 1) => FormFiber.coeff f I J)
      (S.dbar_eq_dbarCoord_of_mem_open u (hO_sub hw))
    change PQForm.coeff (S.dbar u) I J w = PQForm.coeff (C87.dbarCoord u) I J w at hdb
    rw [hdb, C87.dbarCoord_coeff, mul_assoc, Finset.sum_mul]
  rw [MeasureTheory.setIntegral_congr_fun hO.measurableSet hprod,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint]
  have hweak' : koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      (-∫ w in O, dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w) = 0 := by
    have h0 := hweak.symm
    have hsub : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ w in S.Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) w * dzbar k.1 ψ w) =
        ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          (-∫ w in O, dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w) :=
      Finset.sum_congr rfl fun k _ => by rw [hibp k]
    rw [hsub] at h0
    exact neg_eq_zero.mp h0
  have hterm : ∑ k ∈ J.1.attach,
      (∫ w in O, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w) =
      -(∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        (-∫ w in O, dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : (fun w => wedgeSign J.1 k.1 *
          dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w) =
        fun w => wedgeSign J.1 k.1 *
          (dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) w * ψ w) := by
      funext w; ring
    rw [hmul, MeasureTheory.integral_const_mul]
    ring
  rw [hterm, mul_neg, hweak', neg_zero]

end QualitativeHelpers

/-- [c83:aux:W9-qualitative] Qualitative smoothness up to `U ∩ Ω̄`, pointwise boundary differential equations, normal-component vanishing on `bΩ ∩ U`, and orthogonality `(v, ϑ_g ϕ)_g = 0` on `𝒟^{p,q}(U)` where `F = 0` on `U ∩ Ω` (`U ⊆ V` open). -/
theorem qualitativeRegularity {n p q : ℕ} (st : standing n p q)
    {F W : PQForm n p q} {v : PQForm n p (q - 1)}
    (hF_smooth : ContDiffOn ℝ ∞ F st.S.Ω)
    (hF_closed : IsWeakDbar st.S F 0)
    (hW_closed : IsWeakDbar st.S W 0)
    (hW_star : IsDbarStar st.S W v)
    (hvar : ∀ ϕ ∈ DomQ st.S p q, st.S.l2Inner v (st.S.dbarStar ϕ) = st.S.l2Inner F ϕ)
    (hv_smooth : ContDiffOn ℝ ∞ v st.S.Ω)
    (hv_eqs : ∀ z ∈ st.S.Ω, st.S.dbarPred v z = F z ∧ st.S.vartheta v z = 0)
    {U : Set (Cn n)} (hU_open : IsOpen U) (hUV : U ⊆ st.V)
    (hF_zero : ∀ z ∈ U ∩ st.S.Ω, F z = 0) :
    ∃ (W' : PQForm n p q) (v' : PQForm n p (q - 1)),
      (W' =ᵐ[st.S.dVg.restrict st.S.Ω] W) ∧
      (∀ z ∈ st.S.Ω, v' z = v z) ∧
      IsWeakDbar st.S W' 0 ∧
      IsDbarStar st.S W' v' ∧
      SmoothUpToBoundaryW9 st.S.Ω U W' ∧
      SmoothUpToBoundaryW9 st.S.Ω U v' ∧
      (∀ z ∈ U ∩ closure st.S.Ω,
        st.S.dbar W' z = 0 ∧
          st.S.vartheta W' z = v' z ∧
          st.S.dbarPred v' z = 0 ∧
          st.S.vartheta v' z = 0) ∧
      (∀ z ∈ frontier st.S.Ω ∩ U, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        st.S.normalIdx ∈ J.1 → st.stdSys.coeffIJ W' I J z = 0) ∧
      (∀ ϕ ∈ DpqW9 st.S U p q, st.S.l2Inner v' (st.S.vartheta ϕ) = 0) := by
  classical
  let _ := hF_smooth
  -- Step 1: For compact `K ⊆ U` and `s > 0`, build a nested `C_c^∞(U)` cutoff chain
  -- `ζ 0, …, ζ l₀` with `2 l₀ ε ≥ s`, `ζ l = 1` on `supp (ζ (l + 1))`, and `ζ l₀ = 1` on `K`.
  have step1 : ∀ (K : Set (Cn n)) (s : ℝ), IsCompact K → K ⊆ U → 0 < s →
      ∃ (l₀ : ℕ) (ζ : ℕ → Cn n → ℂ),
        s ≤ 2 * (l₀ : ℝ) * st.ε ∧
        (∀ l ≤ l₀, C87.IsTestFnOn U (ζ l)) ∧
        (∀ l < l₀, ∀ z ∈ tsupport (ζ (l + 1)), ζ l z = 1) ∧
        (∀ z ∈ K, ζ l₀ z = 1) := by
    intro K s hK_comp hKU _
    have hε : 0 < st.ε := st.ε_pos
    obtain ⟨l₀, hl₀⟩ := exists_nat_gt (s / (2 * st.ε))
    have hs_le : s ≤ 2 * (l₀ : ℝ) * st.ε := by
      have h1 : s < (l₀ : ℝ) * (2 * st.ε) := (div_lt_iff₀ (by positivity)).mp hl₀
      linarith
    let stepNext :
        (arg : {C : Set (Cn n) // IsCompact C ∧ C ⊆ U}) →
          {χ : Cn n → ℂ // C87.IsTestFnOn U χ ∧ ∀ z ∈ arg.1, χ z = 1} :=
      fun ⟨C, hC_comp, hCU⟩ =>
        let ex := Catlin.Cited.smoothUrysohn_cn_cplx hC_comp hU_open hCU
        let χ := ex.choose
        let hsp := ex.choose_spec
        let V := hsp.2.2.2.2.2.choose
        let hV := hsp.2.2.2.2.2.choose_spec
        ⟨χ, ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩, fun z hz => hV.2.2 z (hV.2.1 hz)⟩
    let chain : ℕ → {χ : Cn n → ℂ // C87.IsTestFnOn U χ} :=
      Nat.rec
        (let r0 := stepNext ⟨K, hK_comp, hKU⟩; ⟨r0.1, r0.2.1⟩)
        (fun _ prev =>
          let r := stepNext ⟨tsupport prev.1, prev.2.2.1.isCompact, prev.2.2.2⟩
          ⟨r.1, r.2.1⟩)
    let ζ : ℕ → Cn n → ℂ := fun l => (chain (l₀ - l)).1
    refine ⟨l₀, ζ, hs_le, fun l _ => (chain (l₀ - l)).2, fun l hl z hz => ?_, fun z hz => ?_⟩
    · have hsub : l₀ - l = (l₀ - (l + 1)) + 1 := by omega
      dsimp only [ζ]
      rw [hsub]
      let prev := chain (l₀ - (l + 1))
      change (stepNext ⟨tsupport prev.1, prev.2.2.1.isCompact, prev.2.2.2⟩).1 z = 1
      exact (stepNext ⟨tsupport prev.1, prev.2.2.1.isCompact, prev.2.2.2⟩).2.2 z hz
    · have hsub : l₀ - l₀ = 0 := Nat.sub_self l₀
      dsimp only [ζ]
      rw [hsub]
      change (stepNext ⟨K, hK_comp, hKU⟩).1 z = 1
      exact (stepNext ⟨K, hK_comp, hKU⟩).2.2 z hz
  -- Step 2: Subelliptic estimate restricts to open `U ⊆ st.V`.
  have step2 : SubellipticOnOpen st.S st.stdSys U p q st.ε st.Csub :=
    st.subelliptic_V.2.mono_open hU_open hUV
  -- Step 3: Iterated Kohn–Nirenberg bootstrap `ζ l • W ∈ H^{2 l ε}(Ω)` for `0 ≤ l ≤ l₀`.
  have step3 : ∀ (l₀ : ℕ) (ζ : ℕ → Cn n → ℂ),
      (∀ l ≤ l₀, C87.IsTestFnOn U (ζ l)) →
      (∀ l < l₀, ∀ z ∈ tsupport (ζ (l + 1)), ζ l z = 1) →
      ∀ l ≤ l₀,
        Standard.FourierSobolev.W9KohnNirenberg.MemHsFormOn st.S.Ω (2 * (l : ℝ) * st.ε)
          (fun z => ζ l z • W z) := by
    intro l₀ ζ hζ hζ_eq
    exact Catlin.Cited.w9KohnNirenberg_iterated_of_F_zero st.S st.stdSys step2 hF_closed.1
      hF_zero hW_closed hW_star hvar l₀ ζ hζ hζ_eq
  -- Step 4: Sobolev embedding up to the boundary on compactly supported subsets of `U` and
  -- countable patching produce `W' =ᵐ W` with `SmoothUpToBoundaryW9 st.S.Ω U W'`.
  have step4 : ∃ W' : PQForm n p q,
      (W' =ᵐ[st.S.dVg.restrict st.S.Ω] W) ∧ SmoothUpToBoundaryW9 st.S.Ω U W' := by
    have hlocal : ∀ z₀ ∈ U, ∃ (B : Set (Cn n)) (w : PQForm n p q),
        IsOpen B ∧ z₀ ∈ B ∧ B ⊆ U ∧
        SmoothUpToBoundaryW9 st.S.Ω B w ∧
        (w =ᵐ[MeasureTheory.volume.restrict (B ∩ st.S.Ω)] W) := by
      intro z₀ hz₀
      obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
      let r : ℝ := R / 2
      have hr_pos : 0 < r := half_pos hR_pos
      let K : Set (Cn n) := Metric.closedBall z₀ r
      let B : Set (Cn n) := Metric.ball z₀ r
      have hKU : K ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
      have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hKU
      have hK_comp : IsCompact K := isCompact_closedBall z₀ r
      have hB_open : IsOpen B := Metric.isOpen_ball
      have hz₀B : z₀ ∈ B := Metric.mem_ball_self hr_pos
      have hW_hs : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (k : ℕ),
          ∃ s : ℝ, (k : ℝ) + (n : ℝ) < s ∧
            Standard.FourierSobolev.InHsOn (B ∩ st.S.Ω) s (PQForm.coeff W I J) := by
        intro I J k
        let s₀ : ℝ := (k : ℝ) + (n : ℝ) + 1
        have hs₀_pos : 0 < s₀ := by positivity
        obtain ⟨l₀, ζ, hs_le, hζ, hζ_eq, hζ_K⟩ := step1 K s₀ hK_comp hKU hs₀_pos
        have hmem := step3 l₀ ζ hζ hζ_eq l₀ le_rfl I J
        have hmem_B : Standard.FourierSobolev.W9KohnNirenberg.MemHsOn (B ∩ st.S.Ω)
            (2 * (l₀ : ℝ) * st.ε) (PQForm.coeff (fun z => ζ l₀ z • W z) I J) :=
          Standard.FourierSobolev.W9KohnNirenberg.memHsOn_mono_set Set.inter_subset_right hmem
        have hae_eq : PQForm.coeff (fun z => ζ l₀ z • W z) I J =ᵐ[
            MeasureTheory.volume.restrict (B ∩ st.S.Ω)] PQForm.coeff W I J := by
          refine MeasureTheory.ae_restrict_of_forall_mem (hB_open.inter st.S.isOpen_Ω).measurableSet
            fun z hz => ?_
          have hzK : z ∈ K := Metric.ball_subset_closedBall hz.1
          change ζ l₀ z * PQForm.coeff W I J z = PQForm.coeff W I J z
          rw [hζ_K z hzK, one_mul]
        have hmem_W := (Standard.FourierSobolev.W9KohnNirenberg.memHsOn_congr_ae hae_eq).mp hmem_B
        refine ⟨2 * (l₀ : ℝ) * st.ε, by linarith, ?_⟩
        exact (memHsOn_iff_inHsOn (B ∩ st.S.Ω) (2 * (l₀ : ℝ) * st.ε) (PQForm.coeff W I J)).mp hmem_W
      obtain ⟨w, hw_ae, hw_sm⟩ :=
        Catlin.Cited.w9SobolevEmbedding_pqForm_smoothUpToBoundary st.S.isOpen_Ω hB_open hW_hs
      exact ⟨B, w, hB_open, hz₀B, hBU, hw_sm, hw_ae⟩
    choose B_loc w_loc hB_open hz_B hBU hw_sm hw_ae using hlocal
    let W' : PQForm n p q := fun z => if hz : z ∈ U then w_loc z hz z else W z
    have hW'_eq_cl : ∀ (z₀ : Cn n) (hz₀ : z₀ ∈ U),
        Set.EqOn W' (w_loc z₀ hz₀) (B_loc z₀ hz₀ ∩ closure st.S.Ω) := by
      intro z₀ hz₀ y ⟨hyB₀, hycl⟩
      have hyU : y ∈ U := hBU z₀ hz₀ hyB₀
      let O : Set (Cn n) := B_loc z₀ hz₀ ∩ B_loc y hyU
      have hO_open : IsOpen O := (hB_open z₀ hz₀).inter (hB_open y hyU)
      have hyOcl : y ∈ O ∩ closure st.S.Ω := ⟨⟨hyB₀, hz_B y hyU⟩, hycl⟩
      have hae_O : w_loc z₀ hz₀ =ᵐ[MeasureTheory.volume.restrict (O ∩ st.S.Ω)]
          w_loc y hyU := by
        have h1 : w_loc z₀ hz₀ =ᵐ[MeasureTheory.volume.restrict (O ∩ st.S.Ω)] W :=
          MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono
            (Set.inter_subset_inter_left st.S.Ω Set.inter_subset_left) le_rfl) (hw_ae z₀ hz₀)
        have h2 : w_loc y hyU =ᵐ[MeasureTheory.volume.restrict (O ∩ st.S.Ω)] W :=
          MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono
            (Set.inter_subset_inter_left st.S.Ω Set.inter_subset_right) le_rfl) (hw_ae y hyU)
        exact h1.trans h2.symm
      have heq_O_open : Set.EqOn (w_loc z₀ hz₀) (w_loc y hyU) (O ∩ st.S.Ω) :=
        MeasureTheory.Measure.eqOn_open_of_ae_eq hae_O (hO_open.inter st.S.isOpen_Ω)
          ((hw_sm z₀ hz₀).continuousOn.mono (Set.inter_subset_inter Set.inter_subset_left subset_closure))
          ((hw_sm y hyU).continuousOn.mono (Set.inter_subset_inter Set.inter_subset_right subset_closure))
      have hne : (𝓝[O ∩ st.S.Ω] y).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (hO_open.inter_closure hyOcl)
      have hΩO : O ∩ st.S.Ω ⊆ B_loc z₀ hz₀ ∩ closure st.S.Ω :=
        Set.inter_subset_inter Set.inter_subset_left subset_closure
      have hΩO' : O ∩ st.S.Ω ⊆ B_loc y hyU ∩ closure st.S.Ω :=
        Set.inter_subset_inter Set.inter_subset_right subset_closure
      have ht1 : Filter.Tendsto (w_loc z₀ hz₀) (𝓝[O ∩ st.S.Ω] y) (𝓝 (w_loc z₀ hz₀ y)) :=
        (((hw_sm z₀ hz₀).continuousOn y ⟨hyB₀, hycl⟩).mono hΩO).tendsto
      have ht2 : Filter.Tendsto (w_loc y hyU) (𝓝[O ∩ st.S.Ω] y) (𝓝 (w_loc y hyU y)) :=
        (((hw_sm y hyU).continuousOn y ⟨hz_B y hyU, hycl⟩).mono hΩO').tendsto
      have heq_y : w_loc z₀ hz₀ y = w_loc y hyU y :=
        tendsto_nhds_unique ht1 (ht2.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨O ∩ st.S.Ω, self_mem_nhdsWithin, fun z hz => (heq_O_open hz).symm⟩))
      simp only [W', hyU, ↓reduceDIte]
      exact heq_y.symm
    have hW'_sm : SmoothUpToBoundaryW9 st.S.Ω U W' := by
      intro k
      have hcd : ContDiffOn ℝ k W' (U ∩ st.S.Ω) := by
        intro z hz
        have hloc : ContDiffWithinAt ℝ k W' (B_loc z hz.1 ∩ st.S.Ω) z :=
          ((hw_sm z hz.1 k).1 z ⟨hz_B z hz.1, hz.2⟩).congr
            (fun y hy => hW'_eq_cl z hz.1 ⟨hy.1, subset_closure hy.2⟩)
            (hW'_eq_cl z hz.1 ⟨hz_B z hz.1, subset_closure hz.2⟩)
        exact (contDiffWithinAt_inter ((hB_open z hz.1).inter st.S.isOpen_Ω |>.mem_nhds
          ⟨hz_B z hz.1, hz.2⟩)).mp (hloc.mono Set.inter_subset_right)
      have hcont : ContinuousOn W' (U ∩ closure st.S.Ω) := by
        intro z hz
        have hc := ((hw_sm z hz.1).continuousOn z ⟨hz_B z hz.1, hz.2⟩)
        have hc' : ContinuousWithinAt (w_loc z hz.1) (U ∩ closure st.S.Ω) z :=
          (continuousWithinAt_inter ((hB_open z hz.1).mem_nhds (hz_B z hz.1))).mp
            (hc.mono fun y hy => ⟨hy.2, hy.1.2⟩)
        have hev : w_loc z hz.1 =ᶠ[𝓝[U ∩ closure st.S.Ω] z] W' := by
          filter_upwards [inter_mem_nhdsWithin (U ∩ closure st.S.Ω)
            ((hB_open z hz.1).mem_nhds (hz_B z hz.1))] with y hy
          exact (hW'_eq_cl z hz.1 ⟨hy.2, hy.1.2⟩).symm
        exact hc'.congr_of_eventuallyEq hev.symm (hW'_eq_cl z hz.1 ⟨hz_B z hz.1, hz.2⟩)
      refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
      have hDm_ex : ∀ (z₀ : Cn n) (hz₀ : z₀ ∈ U),
          ∃ Dm : Cn n → ContinuousMultilinearMap ℝ (fun _ : Fin m => Cn n) (FormFiber n p q),
            ContinuousOn Dm (B_loc z₀ hz₀ ∩ closure st.S.Ω) ∧
            ∀ x ∈ B_loc z₀ hz₀ ∩ st.S.Ω, Dm x = iteratedFDeriv ℝ m (w_loc z₀ hz₀) x :=
        fun z₀ hz₀ => (hw_sm z₀ hz₀ k).2.2 m hm1 hmk
      choose Dm_loc hDm_cont hDm_eq using hDm_ex
      let Dm : Cn n → ContinuousMultilinearMap ℝ (fun _ : Fin m => Cn n) (FormFiber n p q) :=
        fun z => if hz : z ∈ U then Dm_loc z hz z else 0
      have hDm_eq_cl : ∀ (z₀ : Cn n) (hz₀ : z₀ ∈ U),
          Set.EqOn Dm (Dm_loc z₀ hz₀) (B_loc z₀ hz₀ ∩ closure st.S.Ω) := by
        intro z₀ hz₀ y ⟨hyB₀, hycl⟩
        have hyU : y ∈ U := hBU z₀ hz₀ hyB₀
        let O : Set (Cn n) := B_loc z₀ hz₀ ∩ B_loc y hyU
        have hO_open : IsOpen O := (hB_open z₀ hz₀).inter (hB_open y hyU)
        have hyOcl : y ∈ O ∩ closure st.S.Ω := ⟨⟨hyB₀, hz_B y hyU⟩, hycl⟩
        have heq_w_O : Set.EqOn (w_loc z₀ hz₀) (w_loc y hyU) (O ∩ st.S.Ω) := fun x hx => by
          rw [← hW'_eq_cl z₀ hz₀ ⟨hx.1.1, subset_closure hx.2⟩,
            hW'_eq_cl y hyU ⟨hx.1.2, subset_closure hx.2⟩]
        have heq_D_O : Set.EqOn (Dm_loc z₀ hz₀) (Dm_loc y hyU) (O ∩ st.S.Ω) := by
          intro x hx
          have hloc : w_loc z₀ hz₀ =ᶠ[𝓝 x] w_loc y hyU :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨O ∩ st.S.Ω, (hO_open.inter st.S.isOpen_Ω).mem_nhds hx, heq_w_O⟩
          rw [hDm_eq z₀ hz₀ x ⟨hx.1.1, hx.2⟩, hDm_eq y hyU x ⟨hx.1.2, hx.2⟩,
            (hloc.iteratedFDeriv ℝ m).eq_of_nhds]
        have hne : (𝓝[O ∩ st.S.Ω] y).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (hO_open.inter_closure hyOcl)
        have hΩO : O ∩ st.S.Ω ⊆ B_loc z₀ hz₀ ∩ closure st.S.Ω :=
          Set.inter_subset_inter Set.inter_subset_left subset_closure
        have hΩO' : O ∩ st.S.Ω ⊆ B_loc y hyU ∩ closure st.S.Ω :=
          Set.inter_subset_inter Set.inter_subset_right subset_closure
        have ht1 : Filter.Tendsto (Dm_loc z₀ hz₀) (𝓝[O ∩ st.S.Ω] y) (𝓝 (Dm_loc z₀ hz₀ y)) :=
          ((hDm_cont z₀ hz₀ y ⟨hyB₀, hycl⟩).mono hΩO).tendsto
        have ht2 : Filter.Tendsto (Dm_loc y hyU) (𝓝[O ∩ st.S.Ω] y) (𝓝 (Dm_loc y hyU y)) :=
          ((hDm_cont y hyU y ⟨hz_B y hyU, hycl⟩).mono hΩO').tendsto
        have heq_y : Dm_loc z₀ hz₀ y = Dm_loc y hyU y :=
          tendsto_nhds_unique ht1 (ht2.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨O ∩ st.S.Ω, self_mem_nhdsWithin, fun z hz => (heq_D_O hz).symm⟩))
        simp only [Dm, hyU, ↓reduceDIte]
        exact heq_y.symm
      refine ⟨Dm, ?_, fun x hx => ?_⟩
      · intro z hz
        have hc := hDm_cont z hz.1 z ⟨hz_B z hz.1, hz.2⟩
        have hc' : ContinuousWithinAt (Dm_loc z hz.1) (U ∩ closure st.S.Ω) z :=
          (continuousWithinAt_inter ((hB_open z hz.1).mem_nhds (hz_B z hz.1))).mp
            (hc.mono fun y hy => ⟨hy.2, hy.1.2⟩)
        have hev : Dm_loc z hz.1 =ᶠ[𝓝[U ∩ closure st.S.Ω] z] Dm := by
          filter_upwards [inter_mem_nhdsWithin (U ∩ closure st.S.Ω)
            ((hB_open z hz.1).mem_nhds (hz_B z hz.1))] with y hy
          exact (hDm_eq_cl z hz.1 ⟨hy.2, hy.1.2⟩).symm
        exact hc'.congr_of_eventuallyEq hev.symm (hDm_eq_cl z hz.1 ⟨hz_B z hz.1, hz.2⟩)
      · have hloc : W' =ᶠ[𝓝 x] w_loc x hx.1 :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨B_loc x hx.1 ∩ st.S.Ω,
              ((hB_open x hx.1).inter st.S.isOpen_Ω).mem_nhds ⟨hz_B x hx.1, hx.2⟩,
              fun y hy => hW'_eq_cl x hx.1 ⟨hy.1, subset_closure hy.2⟩⟩
        rw [hDm_eq_cl x hx.1 ⟨hz_B x hx.1, subset_closure hx.2⟩,
          hDm_eq x hx.1 x ⟨hz_B x hx.1, hx.2⟩, (hloc.iteratedFDeriv ℝ m).eq_of_nhds]
    have hW'_ae : W' =ᵐ[st.S.dVg.restrict st.S.Ω] W := by
      refine (qr_dVg_ac_volume st.S).ae_eq ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' st.S.isOpen_Ω.measurableSet]
      let fam : {z : Cn n // z ∈ U} → Set (Cn n) := fun p => B_loc p.1 p.2
      obtain ⟨T, hTc, hT_eq⟩ :=
        TopologicalSpace.isOpen_iUnion_countable fam fun p => hB_open p.1 p.2
      have hU_sub : U ⊆ ⋃ p ∈ T, fam p := by
        rw [hT_eq]
        intro z hz
        exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hz_B z hz⟩
      have h_ae_T : ∀ᵐ z ∂MeasureTheory.volume, ∀ p : T, z ∈ fam p.1 ∩ st.S.Ω → W' z = W z := by
        have : Countable T := hTc.to_subtype
        refine MeasureTheory.ae_all_iff.mpr fun p => ?_
        have hpae := (MeasureTheory.ae_restrict_iff'
          ((hB_open p.1.1 p.1.2).inter st.S.isOpen_Ω).measurableSet).mp (hw_ae p.1.1 p.1.2)
        filter_upwards [hpae] with z hz hzp
        rw [hW'_eq_cl p.1.1 p.1.2 ⟨hzp.1, subset_closure hzp.2⟩, hz hzp]
      filter_upwards [h_ae_T] with z hz hzΩ
      by_cases hzU : z ∈ U
      · obtain ⟨p, hpT, hzp⟩ := Set.mem_iUnion₂.mp (hU_sub hzU)
        exact hz ⟨p, hpT⟩ ⟨hzp, hzΩ⟩
      · simp [W', hzU]
    exact ⟨W', hW'_ae, hW'_sm⟩
  obtain ⟨W', hW'_ae, hW'_sm⟩ := step4
  -- Step 5: `IsWeakDbar st.S W' 0`, hence `∂̄ W' = 0` on `U ∩ Ω` and by continuity on `U ∩ Ω̄`.
  have step5 : IsWeakDbar st.S W' 0 ∧ ∀ z ∈ U ∩ closure st.S.Ω, st.S.dbar W' z = 0 := by
    have hW'_closed : IsWeakDbar st.S W' 0 :=
      qr_isWeakDbar_congr_ae_left hW'_ae.symm hW_closed
    have hUO_open : IsOpen (U ∩ st.S.Ω) := hU_open.inter st.S.isOpen_Ω
    have hdb_open : ∀ z ∈ U ∩ st.S.Ω, st.S.dbar W' z = 0 :=
      qr_dbar_eq_zero_of_isWeakDbar_zero st.S hUO_open Set.inter_subset_right hW'_closed
        (hW'_sm.mono_open Set.inter_subset_left)
    have hdb_sm : SmoothUpToBoundaryW9 st.S.Ω U (st.S.dbar W') :=
      qr_smoothUpToBoundaryW9_dbar st.S hU_open hW'_sm
    refine ⟨hW'_closed, fun z hz => ?_⟩
    have hne : (𝓝[U ∩ st.S.Ω] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hU_open.inter_closure hz)
    have ht : Filter.Tendsto (st.S.dbar W') (𝓝[U ∩ st.S.Ω] z) (𝓝 (st.S.dbar W' z)) :=
      ((hdb_sm.continuousOn z hz).mono (Set.inter_subset_inter_right U subset_closure)).tendsto
    have ht0 : Filter.Tendsto (st.S.dbar W') (𝓝[U ∩ st.S.Ω] z) (𝓝 (0 : FormFiber n p (q + 1))) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨U ∩ st.S.Ω, self_mem_nhdsWithin, fun w hw => (hdb_open w hw).symm⟩)
    exact tendsto_nhds_unique ht ht0
  -- Step 6: Lemma 19.15 (`domAdjoint`) on `U` gives `v = ∂̄*_g W' = ϑ_g W'` a.e. on `U ∩ Ω` and
  -- normal-component vanishing `W'_{IJ} = 0` on `bΩ ∩ U` (`n ∈ J`).
  have hU_Uc : U ⊆ st.stdSys.Uc := by
    obtain ⟨_, _, _, _, _, _, hV_Uc, _⟩ := st.subelliptic_V.2
    exact hUV.trans hV_Uc
  have step6 : IsDbarStar st.S W' v ∧
      (v =ᵐ[st.S.dVg.restrict (U ∩ st.S.Ω)] st.S.vartheta W') ∧
      (∀ z ∈ frontier st.S.Ω ∩ U, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        st.S.normalIdx ∈ J.1 → st.stdSys.coeffIJ W' I J z = 0) := by
    have hW'_star_v : IsDbarStar st.S W' v :=
      qr_isDbarStar_congr_ae st.hq_pos hW'_ae.symm Filter.EventuallyEq.rfl hW_star
    have hW'_domStar : W' ∈ DomDbarStar st.S p q := ⟨v, hW'_star_v⟩
    have hstar_ae_v : st.S.dbarStar W' =ᵐ[st.S.dVg.restrict st.S.Ω] v :=
      Standard.FourierSobolev.W9KohnNirenberg.isDbarStar_unique_ae
        (st.S.dbarStar_spec hW'_domStar) hW'_star_v
    obtain ⟨hdom_ae, hbdry⟩ :=
      (domAdjoint st.S st.stdSys (bidegreeParameter.of_validBidegree st.validBidegree)).2.1
        hU_open hU_Uc W' hW'_domStar hW'_sm
    have hstar_ae_UO : st.S.dbarStar W' =ᵐ[st.S.dVg.restrict (U ∩ st.S.Ω)] v :=
      MeasureTheory.ae_mono
        (MeasureTheory.Measure.restrict_mono Set.inter_subset_right le_rfl) hstar_ae_v
    exact ⟨hW'_star_v, hstar_ae_UO.symm.trans hdom_ae, hbdry⟩
  -- Step 7: Extending `v` by `ϑ_g W'` off `Ω` yields `v'` smooth on `U ∩ Ω̄` with
  -- `ϑ_g W' = v'`, `∂̄ v' = 0`, `ϑ_g v' = 0` on `U ∩ Ω̄`.
  have step7 : ∃ v' : PQForm n p (q - 1),
      (∀ z ∈ st.S.Ω, v' z = v z) ∧
      IsDbarStar st.S W' v' ∧
      SmoothUpToBoundaryW9 st.S.Ω U v' ∧
      (∀ z ∈ U ∩ closure st.S.Ω,
        st.S.vartheta W' z = v' z ∧ st.S.dbarPred v' z = 0 ∧ st.S.vartheta v' z = 0) := by
    let v' : PQForm n p (q - 1) := fun z => if z ∈ st.S.Ω then v z else st.S.vartheta W' z
    have hv'_eq : ∀ z ∈ st.S.Ω, v' z = v z := fun z hz => by simp [v', hz]
    have hv'_ae : v =ᵐ[st.S.dVg.restrict st.S.Ω] v' := by
      refine MeasureTheory.ae_restrict_of_forall_mem st.S.isOpen_Ω.measurableSet fun z hz => ?_
      exact (hv'_eq z hz).symm
    have hW'_star_v' : IsDbarStar st.S W' v' :=
      qr_isDbarStar_congr_ae st.hq_pos Filter.EventuallyEq.rfl hv'_ae step6.1
    have hU_Nhd : U ⊆ st.S.Nhd := hU_Uc.trans st.stdSys.Uc_sub_Nhd
    have hthW'_sm : SmoothUpToBoundaryW9 st.S.Ω U (st.S.vartheta W') :=
      qr_smoothUpToBoundaryW9_vartheta st.S hU_open hU_Nhd hW'_sm
    have hUO_open : IsOpen (U ∩ st.S.Ω) := hU_open.inter st.S.isOpen_Ω
    have hv_ae_vol : v =ᵐ[MeasureTheory.volume.restrict (U ∩ st.S.Ω)] st.S.vartheta W' := by
      have hvol : MeasureTheory.volume.restrict (U ∩ st.S.Ω) ≪ st.S.dVg.restrict (U ∩ st.S.Ω) := by
        have h1 := qr_volume_ac_dVg st.S
        refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
        rw [MeasureTheory.Measure.restrict_apply hs]
        have hs' : MeasurableSet (s ∩ (U ∩ st.S.Ω)) := hs.inter hUO_open.measurableSet
        have h_sub : (st.S.dVg.restrict st.S.Ω) (s ∩ (U ∩ st.S.Ω)) = 0 := by
          rw [MeasureTheory.Measure.restrict_apply hs', Set.inter_assoc,
            Set.inter_eq_left.mpr Set.inter_subset_right]
          rwa [MeasureTheory.Measure.restrict_apply hs] at h0
        have hvol0 := h1 h_sub
        rw [MeasureTheory.Measure.restrict_apply hs', Set.inter_assoc,
          Set.inter_eq_left.mpr Set.inter_subset_right] at hvol0
        exact hvol0
      exact hvol.ae_eq step6.2.1
    have hv_eq_th_open : Set.EqOn v (st.S.vartheta W') (U ∩ st.S.Ω) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hv_ae_vol hUO_open
        (hv_smooth.continuousOn.mono Set.inter_subset_right)
        (hthW'_sm.continuousOn.mono (Set.inter_subset_inter_right U subset_closure))
    have hth_eq_v'_cl : Set.EqOn (st.S.vartheta W') v' (U ∩ closure st.S.Ω) := by
      intro z hz
      by_cases hzΩ : z ∈ st.S.Ω
      · rw [hv'_eq z hzΩ]
        exact (hv_eq_th_open ⟨hz.1, hzΩ⟩).symm
      · simp [v', hzΩ]
    have hv'_sm : SmoothUpToBoundaryW9 st.S.Ω U v' :=
      qr_smoothUpToBoundaryW9_congr st.S.isOpen_Ω hU_open hth_eq_v'_cl hthW'_sm
    have hdb_v'_sm : SmoothUpToBoundaryW9 st.S.Ω U (st.S.dbarPred v') :=
      qr_smoothUpToBoundaryW9_dbarPred st.S hU_open hv'_sm
    have hth_v'_sm : SmoothUpToBoundaryW9 st.S.Ω U (st.S.vartheta v') :=
      qr_smoothUpToBoundaryW9_vartheta st.S hU_open hU_Nhd hv'_sm
    have hdb_v'_open : ∀ z ∈ U ∩ st.S.Ω, st.S.dbarPred v' z = 0 := by
      intro z hz
      rw [qr_dbarPred_eq_of_eqOn_open st.S hv'_eq z hz.2, (hv_eqs z hz.2).1, hF_zero z hz]
    have hth_v'_open : ∀ z ∈ U ∩ st.S.Ω, st.S.vartheta v' z = 0 := by
      intro z hz
      rw [qr_vartheta_eq_of_eqOn_open st.S hv'_eq z hz.2, (hv_eqs z hz.2).2]
    refine ⟨v', hv'_eq, hW'_star_v', hv'_sm, fun z hz => ?_⟩
    have hne : (𝓝[U ∩ st.S.Ω] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hU_open.inter_closure hz)
    have hdb_z : st.S.dbarPred v' z = 0 := by
      have ht : Filter.Tendsto (st.S.dbarPred v') (𝓝[U ∩ st.S.Ω] z) (𝓝 (st.S.dbarPred v' z)) :=
        ((hdb_v'_sm.continuousOn z hz).mono (Set.inter_subset_inter_right U subset_closure)).tendsto
      have ht0 : Filter.Tendsto (st.S.dbarPred v') (𝓝[U ∩ st.S.Ω] z) (𝓝 (0 : FormFiber n p q)) :=
        tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U ∩ st.S.Ω, self_mem_nhdsWithin, fun w hw => (hdb_v'_open w hw).symm⟩)
      exact tendsto_nhds_unique ht ht0
    have hth_z : st.S.vartheta v' z = 0 := by
      have ht : Filter.Tendsto (st.S.vartheta v') (𝓝[U ∩ st.S.Ω] z) (𝓝 (st.S.vartheta v' z)) :=
        ((hth_v'_sm.continuousOn z hz).mono (Set.inter_subset_inter_right U subset_closure)).tendsto
      have ht0 : Filter.Tendsto (st.S.vartheta v') (𝓝[U ∩ st.S.Ω] z)
          (𝓝 (0 : FormFiber n p (q - 1 - 1))) :=
        tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U ∩ st.S.Ω, self_mem_nhdsWithin, fun w hw => (hth_v'_open w hw).symm⟩)
      exact tendsto_nhds_unique ht ht0
    exact ⟨hth_eq_v'_cl hz, hdb_z, hth_z⟩
  obtain ⟨v', hv'_eq, hW'_star_v', hv'_sm, hv'_eqs⟩ := step7
  -- Step 8: For `ϕ ∈ 𝒟^{p,q}(U)`, `ϕ ∈ DomQ` and `∂̄*_g ϕ = ϑ_g ϕ`, so `(v', ϑ_g ϕ)_g = (F, ϕ)_g = 0`.
  have step8 : ∀ ϕ ∈ DpqW9 st.S U p q, st.S.l2Inner v' (st.S.vartheta ϕ) = 0 := by
    intro ϕ hϕ
    obtain ⟨hϕ_domQ, _, _, hϕ_star⟩ :=
      (domAdjoint st.S st.stdSys (bidegreeParameter.of_validBidegree st.validBidegree)).2.2
        hU_Uc ϕ hϕ
    have hv'_ae : v' =ᵐ[st.S.dVg.restrict st.S.Ω] v :=
      MeasureTheory.ae_restrict_of_forall_mem st.S.isOpen_Ω.measurableSet hv'_eq
    rw [Standard.FourierSobolev.W9KohnNirenberg.l2Inner_congr_left hv'_ae,
      Standard.FourierSobolev.W9KohnNirenberg.l2Inner_congr_right hϕ_star.symm,
      hvar ϕ hϕ_domQ]
    obtain ⟨K, _, hK_sub, hK_van⟩ := hϕ.2.2.2.1
    unfold Setting.l2Inner Setting.fiberInner
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hzΩ => ?_
    by_cases hzU : z ∈ U
    · simp [hF_zero z ⟨hzU, hzΩ⟩, C87.fiberMetricInner]
    · have hzK : z ∉ K := fun hm => hzU (hK_sub hm).1
      have hϕ0 : ϕ z = 0 := hK_van z (subset_closure hzΩ) hzK
      simp [hϕ0, C87.fiberMetricInner]
  exact ⟨W', v', hW'_ae, hv'_eq, step5.1, hW'_star_v', hW'_sm, hv'_sm,
    fun z hz => ⟨step5.2 z hz, (hv'_eqs z hz).1, (hv'_eqs z hz).2.1, (hv'_eqs z hz).2.2⟩,
    step6.2.2, step8⟩

end Catlin.C83.W9
