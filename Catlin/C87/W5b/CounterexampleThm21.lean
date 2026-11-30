import Catlin.C87.W5a.Q
import Catlin.C87.W5a.FormalAdjointUnique
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.Calculus.LebesgueBalls

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

/-- First `m` indices `{0, ..., m - 1}` in `Fin n` as a `MultiIdx n m`. -/
private def firstIdx {n m : ℕ} (hm : m ≤ n) : MultiIdx n m :=
  ⟨Finset.univ.map (Fin.castLEEmb hm), by simp⟩

/-- Elementary `(p, q)`-form `f dz_{I₀} ∧ dz̄_{J₀}` with a single nonzero real scalar coefficient `f`. -/
private def basisForm {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℝ) : PQForm n p q :=
  PQForm.ofCoeff fun I J z => if I = I₀ ∧ J = J₀ then cplx f z else 0

@[simp] private theorem basisForm_apply {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℝ) (z : Cn n) (I : MultiIdx n p) (J : MultiIdx n q) :
    (basisForm I₀ J₀ f z) (I, J) = if I = I₀ ∧ J = J₀ then cplx f z else 0 := rfl

@[simp] private theorem basisForm_ofLp {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℝ) (z : Cn n) (I : MultiIdx n p) (J : MultiIdx n q) :
    (basisForm I₀ J₀ f z).ofLp (I, J) = if I = I₀ ∧ J = J₀ then cplx f z else 0 := rfl

@[simp] private theorem basisForm_coeff {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℝ) (I : MultiIdx n p) (J : MultiIdx n q) (z : Cn n) :
    PQForm.coeff (basisForm I₀ J₀ f) I J z = if I = I₀ ∧ J = J₀ then cplx f z else 0 := rfl

/-- Oscillatory real weight `λ_N(z) = -1/2 cos(N x₁)`. -/
private noncomputable def lamFn {n : ℕ} (idx0 : Fin n) (N : ℝ) (z : Cn n) : ℝ :=
  -(1 / 2 : ℝ) * Real.cos (N * (z idx0).re)

/-- Oscillatory scalar profile `f_N(z) = χ(z) (1 + N⁻¹ cos(N x₁))`. -/
private noncomputable def fNFn {n : ℕ} (idx0 : Fin n) (χ : Cn n → ℝ) (N : ℝ) (z : Cn n) : ℝ :=
  χ z * (1 + N⁻¹ * Real.cos (N * (z idx0).re))

private theorem dVg_eq_volume_of_G_eq_one {n : ℕ} (S : Setting n) (hG : ∀ z, S.G z = 1) :
    S.dVg = MeasureTheory.volume := by
  unfold Setting.dVg Setting.kappa
  simp only [hG, metricDensity_one, ENNReal.ofReal_one]
  exact MeasureTheory.withDensity_one

private theorem fiberInner_eq_orthoInner_of_G_eq_one {n p q : ℕ} (S : Setting n)
    (hG : ∀ z, S.G z = 1) (z : Cn n) (f h : FormFiber n p q) :
    S.fiberInner z f h = orthoInner f h := by
  rw [Setting.fiberInner, hG z, fiberMetricInner_eq_orthoInner_frameCoeff isOrthonormalAt_one_coord,
    frameCoeff_coord, frameCoeff_coord]

private theorem fiberNormSq_eq_norm_sq_of_G_eq_one {n p q : ℕ} (S : Setting n)
    (hG : ∀ z, S.G z = 1) (z : Cn n) (f : FormFiber n p q) :
    S.fiberNormSq z f = ‖f‖ ^ 2 := by
  rw [Setting.fiberNormSq, hG z, fiberMetricNormSq_eq_norm_sq_frameCoeff isOrthonormalAt_one_coord,
    frameCoeff_coord]

private theorem hqForm_eq_of_G_eq_one {n p q : ℕ} (S : Setting n) (hG : ∀ z, S.G z = 1)
    (lam : Cn n → ℝ) (u : PQForm n p q) (z : Cn n) :
    S.HqForm lam u z = HqOfMatrix (leviMatrixAt lam Cn.e z) (u z) := by
  simp [Setting.HqForm, Setting.Hq, HqMetric, hG z, canonicalFrame_one, Hq_coord]

private theorem leviMatrixAt_coord {n : ℕ} (lam : Cn n → ℝ) (z : Cn n) (j k : Fin n) :
    leviMatrixAt lam Cn.e z j k = dz j (dzbar k (cplx lam)) z := by
  simp only [leviMatrixAt, Matrix.of_apply, leviAt_def]
  rw [Fintype.sum_eq_single j]
  · rw [Fintype.sum_eq_single k]
    · simp
    · intro b hb
      simp [hb]
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]

private theorem orthoInner_symm {n p q : ℕ} (f h : FormFiber n p q) :
    orthoInner h f = conj (orthoInner f h) := by
  unfold orthoInner
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring

private theorem orthoInner_sum_right {n p q : ℕ} {ι : Type*} (s : Finset ι)
    (f : FormFiber n p q) (g : ι → FormFiber n p q) :
    orthoInner f (∑ i ∈ s, g i) = ∑ i ∈ s, orthoInner f (g i) := by
  unfold orthoInner
  have hcoeff : ∀ I J, FormFiber.coeff (∑ i ∈ s, g i) I J = ∑ i ∈ s, FormFiber.coeff (g i) I J := by
    intro I J
    simp only [FormFiber.coeff_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [hcoeff, map_sum, Finset.mul_sum]
  calc (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ i ∈ s,
        FormFiber.coeff f I J * conj (FormFiber.coeff (g i) I J))
      = ∑ I : MultiIdx n p, ∑ i ∈ s, ∑ J : MultiIdx n q,
          FormFiber.coeff f I J * conj (FormFiber.coeff (g i) I J) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          FormFiber.coeff f I J * conj (FormFiber.coeff (g i) I J) :=
        Finset.sum_comm

private theorem orthoInner_createBarCoeff_right {n p q : ℕ} (j : Fin n)
    (f : FormFiber n p (q + 1)) (g : FormFiber n p q) :
    orthoInner f (createBarCoeff j g) = orthoInner (annihilateBarCoeff j f) g := by
  rw [orthoInner_symm, orthoInner_createBarCoeff_left, ← orthoInner_symm]

private theorem dbarCoord_eq_sum_createBarCoeff {n p r : ℕ} (g : PQForm n p r) (z : Cn n) :
    dbarCoord g z =
      ∑ k : Fin n, createBarCoeff k (FormFiber.ofCoeff fun I K => dzbar k (PQForm.coeff g I K) z) := by
  apply FormFiber.ext
  intro I J
  rw [FormFiber.coeff_apply, ← PQForm.coeff_apply, dbarCoord_coeff]
  simp only [FormFiber.coeff_apply, WithLp.ofLp_sum, Finset.sum_apply, createBarCoeff]
  have hattach :
      (∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff g I (MultiIdx.erase J k.1 k.2)) z) =
      ∑ k : Fin n,
        if hk : k ∈ J.1 then
          wedgeSign J.1 k * dzbar k (PQForm.coeff g I (MultiIdx.erase J k hk)) z
        else 0 := by
    let term : Fin n → ℂ := fun k =>
      if hk : k ∈ J.1 then
        wedgeSign J.1 k * dzbar k (PQForm.coeff g I (MultiIdx.erase J k hk)) z
      else 0
    change _ = ∑ k : Fin n, term k
    rw [← Finset.sum_subset (Finset.subset_univ J.1) (fun k _ hk => by simp [term, hk]),
      ← Finset.sum_attach J.1 term]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [term, k.2]
  rw [hattach, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ J.1
  · simp [hk, mul_assoc]
  · simp [hk]

private theorem tsupport_fderiv_dir_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → F) (v : E) :
    tsupport (fun z => fderiv ℝ φ z v) ⊆ tsupport φ := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport φ)
  by_contra hnot
  have hev : φ =ᶠ[nhds z] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  apply hz
  dsimp only
  rw [hev.fderiv_eq]
  simp

private theorem tsupport_prependBar_subset {n p q : ℕ} (u : PQForm n p q)
    (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n (q - 1)) :
    tsupport (PQForm.prependBar u I k K) ⊆ tsupport u := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport u)
  by_contra hnot
  have hu0 : u z = 0 := image_eq_zero_of_notMem_tsupport hnot
  apply hz
  change FormFiber.prependBar (u z) I k K = 0
  rw [hu0]
  cases q with
  | zero => simp [FormFiber.prependBar, prependCoeff]
  | succ r =>
    simp only [FormFiber.prependBar, prependCoeff_succ]
    by_cases hk : k ∈ K.1
    · simp [formCoeffExt_of_mem _ hk]
    · simp [formCoeffExt_of_notMem _ hk]

private theorem contDiff_prependBar {n p q : ℕ} {u : PQForm n p q} (hu : ContDiff ℝ ∞ u)
    (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n (q - 1)) :
    ContDiff ℝ ∞ (PQForm.prependBar u I k K) := by
  cases q with
  | zero =>
    have h0 : PQForm.prependBar u I k K = fun _ => 0 := by
      funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff]
    rw [h0]
    exact contDiff_const
  | succ r =>
    by_cases hk : k ∈ K.1
    · have h0 : PQForm.prependBar u I k K = fun _ => 0 := by
        funext z
        simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hk]
      rw [h0]
      exact contDiff_const
    · have heq : PQForm.prependBar u I k K =
          fun z => wedgeSign K.1 k *
            ((EuclideanSpace.proj (I, MultiIdx.insert k K hk) : FormFiber n p (r + 1) →L[ℂ] ℂ).restrictScalars ℝ)
              (u z) := by
        funext z
        simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
          formCoeffExt_of_notMem _ hk, FormFiber.coeff_apply]
      rw [heq]
      exact contDiff_const.mul
        (((EuclideanSpace.proj (I, MultiIdx.insert k K hk) : FormFiber n p (r + 1) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hu)

private theorem integrable_compact_continuousAt_of_open {n : ℕ} {F_val : Type*}
    [NormedAddCommGroup F_val] [NormedSpace ℝ F_val]
    {U' : Set (Cn n)} (hU' : IsOpen U')
    {K : Set (Cn n)} (hK : IsCompact K) (hKU' : K ⊆ U') (hKcl : IsClosed K)
    {F : Cn n → F_val} (hF_cont : ContinuousOn F U') (hF_zero : ∀ z, z ∉ K → F z = 0) :
    MeasureTheory.Integrable F MeasureTheory.volume := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ K
    · exact hF_cont.continuousAt (hU'.mem_nhds (hKU' hz))
    · have hev : F =ᶠ[nhds z] 0 := by
        filter_upwards [hKcl.isOpen_compl.mem_nhds hz] with w hw
        exact hF_zero w hw
      exact continuousAt_const.congr hev.symm
  · exact hK.of_isClosed_subset isClosed_closure (closure_minimal (fun z hz => by
      by_contra hnot; exact hz (hF_zero z hnot)) hKcl)

private theorem integral_mul_fderiv_dir_of_compactSupport {n : ℕ}
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
    {φ : Cn n → 𝕜} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    {U' : Set (Cn n)} (hU' : IsOpen U') (hφ_ts : tsupport φ ⊆ U')
    {h : Cn n → 𝕜} (hh_cd : ContDiffOn ℝ ∞ h U') (v : Cn n) :
    ∫ z : Cn n, φ z * fderiv ℝ h z v = - ∫ z : Cn n, fderiv ℝ φ z v * h z := by
  have hK : IsCompact (tsupport φ) := hφ_cs
  have hKcl : IsClosed (tsupport φ) := isClosed_tsupport φ
  have hh_fderiv_cont : ContinuousOn (fun z => fderiv ℝ h z v) U' :=
    (hh_cd.continuousOn_fderiv_of_isOpen hU' (by simp)).clm_apply continuousOn_const
  have hφ_fderiv_cont : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfg : MeasureTheory.Integrable (fun z => φ z * h z) MeasureTheory.volume :=
    integrable_compact_continuousAt_of_open hU' hK hφ_ts hKcl
      (hφ_cd.continuous.continuousOn.mul hh_cd.continuousOn)
      fun z hz => by have h0 := image_eq_zero_of_notMem_tsupport hz; simp [h0]
  have hfg' : MeasureTheory.Integrable (fun z => φ z * fderiv ℝ h z v) MeasureTheory.volume :=
    integrable_compact_continuousAt_of_open hU' hK hφ_ts hKcl
      (hφ_cd.continuous.continuousOn.mul hh_fderiv_cont)
      fun z hz => by have h0 := image_eq_zero_of_notMem_tsupport hz; simp [h0]
  have hf'g : MeasureTheory.Integrable (fun z => fderiv ℝ φ z v * h z) MeasureTheory.volume :=
    integrable_compact_continuousAt_of_open hU' hK hφ_ts hKcl
      (hφ_fderiv_cont.continuousOn.mul hh_cd.continuousOn)
      fun z hz => by
        have hnot : z ∉ tsupport (fun w => fderiv ℝ φ w v) := fun hm =>
          hz (tsupport_fderiv_dir_subset φ v hm)
        have h0 := image_eq_zero_of_notMem_tsupport hnot
        simp [h0]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hf'g hfg' hfg
    (fun z _ => hφ_cd.differentiable (by simp) z)
    (fun z hz => (hh_cd.differentiableOn (by simp)).differentiableAt (hU'.mem_nhds (hφ_ts hz)))

private theorem integral_mul_conj_dzbar_eq {n : ℕ} (S : Setting n)
    {φ : Cn n → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    (hφ_ts : tsupport φ ⊆ S.Ω)
    {U' : Set (Cn n)} (hU' : IsOpen U') (hΩU' : closure S.Ω ⊆ U')
    {g : Cn n → ℂ} (hg_cd : ContDiffOn ℝ ∞ g U') (k : Fin n) :
    ∫ z in S.Ω, φ z * conj (dzbar k g z) = ∫ z in S.Ω, (- dz k φ z) * conj (g z) := by
  let h : Cn n → ℂ := fun z => conj (g z)
  have hh_cd : ContDiffOn ℝ ∞ h U' := Complex.conjCLE.contDiff.comp_contDiffOn hg_cd
  have hφU' : tsupport φ ⊆ U' := hφ_ts.trans (subset_closure.trans hΩU')
  have hK : IsCompact (tsupport φ) := hφ_cs
  have hKcl : IsClosed (tsupport φ) := isClosed_tsupport φ
  have hh_fderiv_cont : ∀ v : Cn n, ContinuousOn (fun z => fderiv ℝ h z v) U' := fun v =>
    (hh_cd.continuousOn_fderiv_of_isOpen hU' (by simp)).clm_apply continuousOn_const
  have hφ_fderiv_cont : ∀ v : Cn n, Continuous (fun z => fderiv ℝ φ z v) := fun v =>
    (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint_fg' : ∀ v : Cn n,
      MeasureTheory.Integrable (fun z => φ z * fderiv ℝ h z v) MeasureTheory.volume := fun v =>
    integrable_compact_continuousAt_of_open hU' hK hφU' hKcl
      (hφ_cd.continuous.continuousOn.mul (hh_fderiv_cont v))
      fun z hz => by have h0 := image_eq_zero_of_notMem_tsupport hz; simp [h0]
  have hint_f'g : ∀ v : Cn n,
      MeasureTheory.Integrable (fun z => fderiv ℝ φ z v * h z) MeasureTheory.volume := fun v =>
    integrable_compact_continuousAt_of_open hU' hK hφU' hKcl
      ((hφ_fderiv_cont v).continuousOn.mul hh_cd.continuousOn)
      fun z hz => by
        have hnot : z ∉ tsupport (fun w => fderiv ℝ φ w v) := fun hm =>
          hz (tsupport_fderiv_dir_subset φ v hm)
        have h0 := image_eq_zero_of_notMem_tsupport hnot
        simp [h0]
  have h1 := integral_mul_fderiv_dir_of_compactSupport hφ_cd hφ_cs hU' hφU' hh_cd (Cn.e k)
  have h2 := integral_mul_fderiv_dir_of_compactSupport hφ_cd hφ_cs hU' hφU' hh_cd (Complex.I • Cn.e k)
  have hlhs_eq : (∫ z in S.Ω, φ z * conj (dzbar k g z)) =
      ∫ z : Cn n, φ z * dz k h z := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [conj_dzbar]
    · intro z hz
      have hzφ : z ∉ tsupport φ := fun hm => hz (hφ_ts hm)
      have h0 := image_eq_zero_of_notMem_tsupport hzφ
      simp [h0]
  have hrhs_eq : (∫ z in S.Ω, (- dz k φ z) * conj (g z)) =
      ∫ z : Cn n, (- dz k φ z) * h z := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    have hzφ : z ∉ tsupport φ := fun hm => hz (hφ_ts hm)
    have hdz0 : dz k φ z = 0 := by
      have hev : φ =ᶠ[nhds z] 0 := by
        filter_upwards [hKcl.isOpen_compl.mem_nhds hzφ] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      simp [dz, dzDir, hev.fderiv_eq]
    simp [hdz0]
  rw [hlhs_eq, hrhs_eq]
  have hfun1 : (fun z => φ z * dz k h z) =
      (fun z => (1 / 2 : ℂ) * (φ z * fderiv ℝ h z (Cn.e k)) +
        (-(1 / 2 : ℂ) * Complex.I) * (φ z * fderiv ℝ h z (Complex.I • Cn.e k))) := by
    funext z
    simp only [dz, dzDir]
    ring
  have hfun2 : (fun z => (- dz k φ z) * h z) =
      (fun z => (-(1 / 2 : ℂ)) * (fderiv ℝ φ z (Cn.e k) * h z) +
        ((1 / 2 : ℂ) * Complex.I) * (fderiv ℝ φ z (Complex.I • Cn.e k) * h z)) := by
    funext z
    simp only [dz, dzDir]
    ring
  rw [hfun1, hfun2]
  rw [MeasureTheory.integral_add
      ((hint_fg' (Cn.e k)).const_mul _) ((hint_fg' (Complex.I • Cn.e k)).const_mul _),
    MeasureTheory.integral_add
      ((hint_f'g (Cn.e k)).const_mul _) ((hint_f'g (Complex.I • Cn.e k)).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    h1, h2]
  ring

private theorem step2_compact_ibp {n p q : ℕ} (S : Setting n) (hG : ∀ z, S.G z = 1)
    (hq_pos : 1 ≤ q) (hq_le : q ≤ n) {V : Set (Cn n)}
    (u : PQForm n p q) (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    (hu_ts : tsupport u ⊆ V ∩ S.Ω) :
    ∃ w : PQForm n p (q - 1),
      IsFormalAdjoint S u w ∧
      (∀ I K z, PQForm.coeff w I K z =
        (-koszulSign p) * ∑ k : Fin n, dz k (PQForm.prependBar u I k K) z) ∧
      (∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v →
        S.l2Inner u (dbarPred S v) = S.l2Inner w v) := by
  let w : PQForm n p (q - 1) := PQForm.ofCoeff fun I K z =>
    (-koszulSign p) * ∑ k : Fin n, dz k (PQForm.prependBar u I k K) z
  have hw_cd : ContDiff ℝ ∞ w := by
    rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
    intro I K
    rw [contDiffOn_univ]
    change ContDiff ℝ ∞ fun z =>
      (-koszulSign p) * ∑ k : Fin n, dz k (PQForm.prependBar u I k K) z
    refine contDiff_const.mul (ContDiff.sum fun k _ => ?_)
    rw [← contDiffOn_univ]
    exact (contDiff_prependBar hu_cd I k K).contDiffOn.dz isOpen_univ k
  have hibp : ∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v →
      S.l2Inner u (dbarPred S v) = S.l2Inner w v := by
    intro v hv
    obtain ⟨r, hqr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    subst hqr
    obtain ⟨U', g, hU', hΩU', hg_cd, hg_eq⟩ := smoothOnClosure_iff.mp hv
    have hu_Ω : tsupport u ⊆ S.Ω := hu_ts.trans Set.inter_subset_right
    have hdv_eq : ∀ z ∈ S.Ω,
        S.fiberInner z (u z) (dbarPred S v z) =
          ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
            koszulSign p * (PQForm.prependBar u I k K z *
              conj (dzbar k (PQForm.coeff g I K) z)) := by
      intro z hz
      rw [fiberInner_eq_orthoInner_of_G_eq_one S hG]
      have hdbar : dbarPred S v z = dbarCoord g z := by
        rw [dbarPred_succ]
        exact dbar_eq_dbarCoord_of_ext S hU' (hg_cd.of_le (by simp))
          (hg_eq.mono Set.inter_subset_right) ⟨hΩU' (subset_closure hz), subset_closure hz⟩
      rw [hdbar, dbarCoord_eq_sum_createBarCoeff, orthoInner_sum_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [orthoInner_createBarCoeff_right]
      unfold orthoInner annihilateBarCoeff
      simp only [FormFiber.coeff_ofCoeff, PQForm.prependBar_apply]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => by ring
    have hterm_int : ∀ (k : Fin n) (I : MultiIdx n p) (K : MultiIdx n r),
        MeasureTheory.IntegrableOn
          (fun z => koszulSign p *
            (PQForm.prependBar u I k K z * conj (dzbar k (PQForm.coeff g I K) z)))
          S.Ω MeasureTheory.volume := by
      intro k I K
      have hφ_cd := contDiff_prependBar hu_cd I k K
      have hφ_ts : tsupport (PQForm.prependBar u I k K) ⊆ S.Ω :=
        (tsupport_prependBar_subset u I k K).trans hu_Ω
      have hφ_cs : HasCompactSupport (PQForm.prependBar u I k K) :=
        hu_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_prependBar_subset u I k K)
      have hcd_g : ContDiffOn ℝ ∞ (fun z => conj (dzbar k (PQForm.coeff g I K) z)) U' :=
        Complex.conjCLE.contDiff.comp_contDiffOn
          (((contDiffOn_piLp (𝕜 := ℝ) 2).mp hg_cd (I, K)).dzbar hU' k)
      refine (integrable_compact_continuousAt_of_open hU' hφ_cs
        (hφ_ts.trans (subset_closure.trans hΩU')) (isClosed_tsupport _)
        (continuousOn_const.mul (hφ_cd.continuous.continuousOn.mul hcd_g.continuousOn))
        fun z hz => by
          have h0 := image_eq_zero_of_notMem_tsupport hz
          change (u z).prependBar I k K = 0 at h0
          simp [h0]).integrableOn
    have hsum_int : ∀ (k : Fin n) (I : MultiIdx n p),
        MeasureTheory.IntegrableOn
          (fun z => ∑ K : MultiIdx n r, koszulSign p *
            (PQForm.prependBar u I k K z * conj (dzbar k (PQForm.coeff g I K) z)))
          S.Ω MeasureTheory.volume := fun k I =>
      MeasureTheory.integrable_finsetSum Finset.univ fun K _ => hterm_int k I K
    have hsum_int2 : ∀ k : Fin n,
        MeasureTheory.IntegrableOn
          (fun z => ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, koszulSign p *
            (PQForm.prependBar u I k K z * conj (dzbar k (PQForm.coeff g I K) z)))
          S.Ω MeasureTheory.volume := fun k =>
      MeasureTheory.integrable_finsetSum Finset.univ fun I _ => hsum_int k I
    unfold Setting.l2Inner
    rw [dVg_eq_volume_of_G_eq_one S hG,
      MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet hdv_eq,
      MeasureTheory.integral_finsetSum _ fun k _ => hsum_int2 k]
    have hstep_sum :
        (∑ k : Fin n, ∫ z in S.Ω, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
          koszulSign p * (PQForm.prependBar u I k K z * conj (dzbar k (PQForm.coeff g I K) z))) =
        ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
          koszulSign p * ∫ z in S.Ω,
            PQForm.prependBar u I k K z * conj (dzbar k (PQForm.coeff g I K) z) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun I _ => hsum_int k I]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun K _ => hterm_int k I K]
      refine Finset.sum_congr rfl fun K _ => MeasureTheory.integral_const_mul _ _
    rw [hstep_sum]
    have hibp_term : ∀ (k : Fin n) (I : MultiIdx n p) (K : MultiIdx n r),
        (∫ z in S.Ω, PQForm.prependBar u I k K z * conj (dzbar k (PQForm.coeff g I K) z)) =
          ∫ z in S.Ω, (- dz k (PQForm.prependBar u I k K) z) * conj (PQForm.coeff g I K z) := by
      intro k I K
      exact integral_mul_conj_dzbar_eq S (contDiff_prependBar hu_cd I k K)
        (hu_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_prependBar_subset u I k K))
        ((tsupport_prependBar_subset u I k K).trans hu_Ω)
        hU' hΩU' ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hg_cd (I, K)) k
    simp_rw [hibp_term]
    have hw_term_int : ∀ (k : Fin n) (I : MultiIdx n p) (K : MultiIdx n r),
        MeasureTheory.IntegrableOn
          (fun z => (-koszulSign p) * dz k (PQForm.prependBar u I k K) z *
            conj (PQForm.coeff g I K z))
          S.Ω MeasureTheory.volume := by
      intro k I K
      have hφ_cd := contDiff_prependBar hu_cd I k K
      have hdz_cd : ContDiff ℝ ∞ (dz k (PQForm.prependBar u I k K)) := by
        rw [← contDiffOn_univ]
        exact hφ_cd.contDiffOn.dz isOpen_univ k
      have hdz_ts : tsupport (dz k (PQForm.prependBar u I k K)) ⊆ S.Ω := by
        refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport _)).trans
          ((tsupport_prependBar_subset u I k K).trans hu_Ω)
        by_contra hnot
        have hev : PQForm.prependBar u I k K =ᶠ[nhds z] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        apply hz
        simp [dz, dzDir, hev.fderiv_eq]
      have hdz_cs : HasCompactSupport (dz k (PQForm.prependBar u I k K)) :=
        (hu_cs.of_isClosed_subset (isClosed_tsupport _)
          (tsupport_prependBar_subset u I k K)).of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun z hz => by
            by_contra hnot
            have hev : PQForm.prependBar u I k K =ᶠ[nhds z] 0 := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
              exact image_eq_zero_of_notMem_tsupport hy
            apply hz
            simp [dz, dzDir, hev.fderiv_eq]) (isClosed_tsupport _))
      have hcd_g : ContDiffOn ℝ ∞ (fun z => conj (PQForm.coeff g I K z)) U' :=
        Complex.conjCLE.contDiff.comp_contDiffOn ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hg_cd (I, K))
      refine (integrable_compact_continuousAt_of_open hU' hdz_cs
        (hdz_ts.trans (subset_closure.trans hΩU')) (isClosed_tsupport _)
        ((continuousOn_const.mul hdz_cd.continuous.continuousOn).mul hcd_g.continuousOn)
        fun z hz => by
          have h0 := image_eq_zero_of_notMem_tsupport hz
          simp [h0]).integrableOn
    have hrhs_pull :
        (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
          koszulSign p * ∫ z in S.Ω,
            (- dz k (PQForm.prependBar u I k K) z) * conj (PQForm.coeff g I K z)) =
        ∫ z in S.Ω, S.fiberInner z (w z) (v z) := by
      have hpull1 :
          (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
            koszulSign p * ∫ z in S.Ω,
              (- dz k (PQForm.prependBar u I k K) z) * conj (PQForm.coeff g I K z)) =
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ k : Fin n,
            ∫ z in S.Ω, (-koszulSign p) * dz k (PQForm.prependBar u I k K) z *
              conj (PQForm.coeff g I K z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun k _ => ?_
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => by ring
      rw [hpull1]
      have hsum_k : ∀ (I : MultiIdx n p) (K : MultiIdx n r),
          (∑ k : Fin n, ∫ z in S.Ω,
            (-koszulSign p) * dz k (PQForm.prependBar u I k K) z *
              conj (PQForm.coeff g I K z)) =
          ∫ z in S.Ω, ∑ k : Fin n,
            (-koszulSign p) * dz k (PQForm.prependBar u I k K) z *
              conj (PQForm.coeff g I K z) := fun I K =>
        (MeasureTheory.integral_finsetSum _ fun k _ => hw_term_int k I K).symm
      simp_rw [hsum_k]
      have hsum_K : ∀ I : MultiIdx n p,
          (∑ K : MultiIdx n r, ∫ z in S.Ω, ∑ k : Fin n,
            (-koszulSign p) * dz k (PQForm.prependBar u I k K) z *
              conj (PQForm.coeff g I K z)) =
          ∫ z in S.Ω, ∑ K : MultiIdx n r, ∑ k : Fin n,
            (-koszulSign p) * dz k (PQForm.prependBar u I k K) z *
              conj (PQForm.coeff g I K z) := fun I =>
        (MeasureTheory.integral_finsetSum _ fun K _ =>
          MeasureTheory.integrable_finsetSum _ fun k _ => hw_term_int k I K).symm
      simp_rw [hsum_K]
      rw [← MeasureTheory.integral_finsetSum _ fun I _ =>
        MeasureTheory.integrable_finsetSum _ fun K _ =>
          MeasureTheory.integrable_finsetSum _ fun k _ => hw_term_int k I K]
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      rw [fiberInner_eq_orthoInner_of_G_eq_one S hG]
      unfold orthoInner
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
      have hgv : PQForm.coeff g I K z = PQForm.coeff v I K z :=
        congrArg (fun f : FormFiber n p r => f (I, K)) (hg_eq (subset_closure hz))
      rw [hgv, ← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    exact hrhs_pull
  refine ⟨w, ⟨hq_pos, hq_le, (SmoothOnClosure.of_contDiff S.Ω hu_cd).ckOnClosure 1,
    (SmoothOnClosure.of_contDiff S.Ω hw_cd).ckOnClosure 0, fun v hv _ => hibp v hv⟩,
    fun I K z => rfl, hibp⟩

private theorem norm_sq_sum_of_unique_nonzero {ι : Type*} (s : Finset ι) (F : ι → ℂ)
    (huniq : ∀ a ∈ s, ∀ b ∈ s, F a ≠ 0 → F b ≠ 0 → a = b) :
    ‖∑ a ∈ s, F a‖ ^ 2 = ∑ a ∈ s, ‖F a‖ ^ 2 := by
  by_cases hzero : ∀ a ∈ s, F a = 0
  · have hs0 : (∑ a ∈ s, F a) = 0 := Finset.sum_eq_zero hzero
    have hs1 : (∑ a ∈ s, ‖F a‖ ^ 2) = 0 := Finset.sum_eq_zero fun a ha => by simp [hzero a ha]
    rw [hs0, hs1, norm_zero, sq, mul_zero]
  · push Not at hzero
    obtain ⟨a₀, ha₀, hFa₀⟩ := hzero
    rw [Finset.sum_eq_single a₀ (fun b hb hba => by
      by_contra hFb
      exact hba (huniq b hb a₀ ha₀ hFb hFa₀)) (fun h => absurd ha₀ h)]
    symm
    exact Finset.sum_eq_single a₀ (fun b hb hba => by
      have hFb : F b = 0 := by
        by_contra hne
        exact hba (huniq b hb a₀ ha₀ hne hFa₀)
      simp [hFb]) (fun h => absurd ha₀ h)

private theorem dz_zero_fn {n : ℕ} (k : Fin n) (z : Cn n) :
    dz k (0 : Cn n → ℂ) z = 0 := by
  have h0 : (0 : Cn n → ℂ) = fun _ => 0 := rfl
  rw [h0]; simp [dz, dzDir]

private theorem dzbar_zero_fn {n : ℕ} (k : Fin n) (z : Cn n) :
    dzbar k (0 : Cn n → ℂ) z = 0 := by
  have h0 : (0 : Cn n → ℂ) = fun _ => 0 := rfl
  rw [h0]; simp [dzbar, dzbarDir]

private theorem norm_sq_dbarCoord_basisForm {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℝ) (z : Cn n) :
    ‖dbarCoord (basisForm I₀ J₀ f) z‖ ^ 2 =
      ∑ k : Fin n, if k ∉ J₀.1 then ‖dzbar k (cplx f) z‖ ^ 2 else 0 := by
  let u := basisForm I₀ J₀ f
  rw [FormFiber.norm_sq_eq]
  have hI_coeff : ∀ I : MultiIdx n p, I ≠ I₀ →
      ∀ J : MultiIdx n (q + 1), PQForm.coeff (dbarCoord u) I J z = 0 := by
    intro I hI J
    rw [dbarCoord_coeff]
    have hcoeff0 : ∀ K : MultiIdx n q, PQForm.coeff u I K = 0 := fun K => by
      funext w
      change PQForm.coeff (basisForm I₀ J₀ f) I K w = 0
      rw [basisForm_coeff]
      simp [hI]
    simp [hcoeff0, dzbar_zero_fn]
  have hsumI :
      (∑ I : MultiIdx n p, ∑ J : MultiIdx n (q + 1),
        ‖FormFiber.coeff (dbarCoord u z) I J‖ ^ 2) =
      ∑ J : MultiIdx n (q + 1), ‖PQForm.coeff (dbarCoord u) I₀ J z‖ ^ 2 := by
    rw [Fintype.sum_eq_single I₀]
    · refine Finset.sum_congr rfl fun J _ => rfl
    · intro I hI
      refine Finset.sum_eq_zero fun J _ => ?_
      change ‖PQForm.coeff (dbarCoord u) I J z‖ ^ 2 = 0
      rw [hI_coeff I hI J, norm_zero, sq, mul_zero]
  rw [hsumI]
  have hJ_split : ∀ J : MultiIdx n (q + 1),
      ‖PQForm.coeff (dbarCoord u) I₀ J z‖ ^ 2 =
        ∑ k ∈ J.1.attach,
          if J.1.erase k.1 = J₀.1 then ‖dzbar k.1 (cplx f) z‖ ^ 2 else 0 := by
    intro J
    rw [dbarCoord_coeff, norm_mul, norm_koszulSign, one_mul,
      norm_sq_sum_of_unique_nonzero J.1.attach _ (fun a _ b _ ha hb => by
        have ha_eq : MultiIdx.erase J a.1 a.2 = J₀ := by
          by_contra hne
          apply ha
          have hc0 : PQForm.coeff u I₀ (MultiIdx.erase J a.1 a.2) = 0 := by
            funext w
            change PQForm.coeff (basisForm I₀ J₀ f) I₀ (MultiIdx.erase J a.1 a.2) w = 0
            rw [basisForm_coeff]
            simp [hne]
          simp [hc0, dzbar_zero_fn]
        have hb_eq : MultiIdx.erase J b.1 b.2 = J₀ := by
          by_contra hne
          apply hb
          have hc0 : PQForm.coeff u I₀ (MultiIdx.erase J b.1 b.2) = 0 := by
            funext w
            change PQForm.coeff (basisForm I₀ J₀ f) I₀ (MultiIdx.erase J b.1 b.2) w = 0
            rw [basisForm_coeff]
            simp [hne]
          simp [hc0, dzbar_zero_fn]
        by_contra hne
        have hba : b.1 ∈ (MultiIdx.erase J a.1 a.2).1 :=
          Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), b.2⟩
        rw [ha_eq] at hba
        have hb_not : b.1 ∉ J₀.1 := by rw [← hb_eq]; exact MultiIdx.notMem_erase J b.1 b.2
        exact hb_not hba)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : J.1.erase k.1 = J₀.1
    · have hk' : MultiIdx.erase J k.1 k.2 = J₀ := MultiIdx.ext hk
      have hc : PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2) = cplx f := by
        funext w
        change PQForm.coeff (basisForm I₀ J₀ f) I₀ (MultiIdx.erase J k.1 k.2) w = cplx f w
        rw [basisForm_coeff]
        simp [hk']
      simp [hk, hc, norm_wedgeSign]
    · have hk' : MultiIdx.erase J k.1 k.2 ≠ J₀ := fun h => hk (congrArg Subtype.val h)
      have hc0 : PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2) = 0 := by
        funext w
        change PQForm.coeff (basisForm I₀ J₀ f) I₀ (MultiIdx.erase J k.1 k.2) w = 0
        rw [basisForm_coeff]
        simp [hk']
      simp [hk, hc0, dzbar_zero_fn]
  simp_rw [hJ_split]
  rw [MultiIdx.sum_attach_eq_sum_insert (fun k J _ =>
    if J.1.erase k = J₀.1 then ‖dzbar k (cplx f) z‖ ^ 2 else 0), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single J₀]
  · by_cases hk : k ∉ J₀.1
    · simp [hk, Finset.erase_insert hk]
    · simp [hk]
  · intro K hK
    by_cases hk : k ∈ K.1
    · simp [hk]
    · have hne : K.1 ≠ J₀.1 := fun h => hK (MultiIdx.ext h)
      simp [hk, Finset.erase_insert hk, hne]

private theorem dz_const_mul_fn {n : ℕ} (c : ℂ) {f : Cn n → ℂ} (k : Fin n) (z : Cn n)
    (hf : DifferentiableAt ℝ f z) :
    dz k (fun x => c * f x) z = c * dz k f z := by
  have hfn : (fun x => c * f x) = c • f := rfl
  simp only [dz, dzDir, hfn]
  rw [fderiv_const_smul hf]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem norm_sq_w_basisForm {n p r : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n (r + 1))
    {f : Cn n → ℝ} (hf_diff : ∀ z, DifferentiableAt ℝ f z) (w : PQForm n p r)
    (hw : ∀ I K z, PQForm.coeff w I K z =
      (-koszulSign p) * ∑ k : Fin n, dz k (PQForm.prependBar (basisForm I₀ J₀ f) I k K) z)
    (z : Cn n) :
    ‖w z‖ ^ 2 = ∑ k : Fin n, if k ∈ J₀.1 then ‖dz k (cplx f) z‖ ^ 2 else 0 := by
  rw [FormFiber.norm_sq_eq]
  have hprep_eq : ∀ I K k,
      PQForm.prependBar (basisForm I₀ J₀ f) I k K =
        if I = I₀ ∧ k ∉ K.1 ∧ Insert.insert k K.1 = J₀.1 then
          fun x => wedgeSign K.1 k * cplx f x
        else 0 := by
    intro I K k
    funext x
    simp only [PQForm.prependBar_apply, FormFiber.prependBar, prependCoeff_succ]
    by_cases hk : k ∈ K.1
    · simp [hk]
    · simp only [formCoeffExt_of_notMem _ hk]
      by_cases hI : I = I₀
      · by_cases hJ : Insert.insert k K.1 = J₀.1
        · have hJ' : MultiIdx.insert k K hk = J₀ := MultiIdx.ext hJ
          change wedgeSign K.1 k * PQForm.coeff (basisForm I₀ J₀ f) I (MultiIdx.insert k K hk) x = _
          rw [basisForm_coeff]
          simp [hI, hk, hJ, hJ']
        · have hJ' : MultiIdx.insert k K hk ≠ J₀ := fun h => hJ (congrArg Subtype.val h)
          change wedgeSign K.1 k * PQForm.coeff (basisForm I₀ J₀ f) I (MultiIdx.insert k K hk) x = _
          rw [basisForm_coeff]
          simp [hI, hk, hJ, hJ']
      · change wedgeSign K.1 k * PQForm.coeff (basisForm I₀ J₀ f) I (MultiIdx.insert k K hk) x = _
        rw [basisForm_coeff]
        simp [hI]
  have hI_zero : ∀ I : MultiIdx n p, I ≠ I₀ → ∀ K : MultiIdx n r, PQForm.coeff w I K z = 0 := by
    intro I hI K
    rw [hw]
    have h0 : ∀ k : Fin n, PQForm.prependBar (basisForm I₀ J₀ f) I k K = 0 := fun k => by
      rw [hprep_eq]; simp [hI]
    simp [h0, dz_zero_fn]
  rw [Fintype.sum_eq_single I₀ (fun I hI => Finset.sum_eq_zero fun K _ => by
    change ‖PQForm.coeff w I K z‖ ^ 2 = 0
    rw [hI_zero I hI K, norm_zero, sq, mul_zero])]
  have hK_split : ∀ K : MultiIdx n r,
      ‖FormFiber.coeff (w z) I₀ K‖ ^ 2 =
        ∑ k : Fin n, if k ∉ K.1 ∧ Insert.insert k K.1 = J₀.1 then ‖dz k (cplx f) z‖ ^ 2 else 0 := by
    intro K
    change ‖PQForm.coeff w I₀ K z‖ ^ 2 = _
    rw [hw, norm_mul, norm_neg, norm_koszulSign, one_mul,
      norm_sq_sum_of_unique_nonzero Finset.univ _ (fun a _ b _ ha hb => by
        have ha' : a ∉ K.1 ∧ Insert.insert a K.1 = J₀.1 := by
          by_contra hnot
          apply ha
          have h0 : PQForm.prependBar (basisForm I₀ J₀ f) I₀ a K = 0 := by
            rw [hprep_eq]; simp [hnot]
          rw [h0, dz_zero_fn]
        have hb' : b ∉ K.1 ∧ Insert.insert b K.1 = J₀.1 := by
          by_contra hnot
          apply hb
          have h0 : PQForm.prependBar (basisForm I₀ J₀ f) I₀ b K = 0 := by
            rw [hprep_eq]; simp [hnot]
          rw [h0, dz_zero_fn]
        have haJ : a ∈ Insert.insert b K.1 := by
          rw [hb'.2, ← ha'.2]
          exact Finset.mem_insert_self a K.1
        exact (Finset.mem_insert.mp haJ).resolve_right ha'.1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∉ K.1 ∧ Insert.insert k K.1 = J₀.1
    · have hfn : PQForm.prependBar (basisForm I₀ J₀ f) I₀ k K =
          fun x => wedgeSign K.1 k * cplx f x := by
        rw [hprep_eq]; simp [hk]
      have hcplx_diff : DifferentiableAt ℝ (cplx f) z :=
        Complex.ofRealCLM.differentiableAt.comp z (hf_diff z)
      rw [ite_eq_left_iff.mpr (fun h => absurd hk h), hfn,
        dz_const_mul_fn (wedgeSign K.1 k) k z hcplx_diff,
        norm_mul, norm_wedgeSign, one_mul]
    · have h0 : PQForm.prependBar (basisForm I₀ J₀ f) I₀ k K = 0 := by
        rw [hprep_eq]; simp [hk]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hk), h0, dz_zero_fn, norm_zero, sq, mul_zero]
  simp_rw [hK_split]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ J₀.1
  · simp only [hk, ↓reduceIte]
    let K₀ : MultiIdx n r := MultiIdx.erase J₀ k hk
    rw [Fintype.sum_eq_single K₀]
    · have h1 : k ∉ K₀.1 := MultiIdx.notMem_erase J₀ k hk
      have h2 : Insert.insert k K₀.1 = J₀.1 := Finset.insert_erase hk
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨h1, h2⟩ h)]
    · intro K hK
      have hnot : ¬ (k ∉ K.1 ∧ Insert.insert k K.1 = J₀.1) := by
        rintro ⟨hkK, hins⟩
        apply hK
        apply MultiIdx.ext
        rw [← Finset.erase_insert hkK, hins]
        rfl
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun K _ => ?_
    have hnot : ¬ (k ∉ K.1 ∧ Insert.insert k K.1 = J₀.1) := by
      rintro ⟨_, hins⟩
      apply hk
      rw [← hins]
      exact Finset.mem_insert_self k K.1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]

private theorem norm_sq_dz_cplx {n : ℕ} {f : Cn n → ℝ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (k : Fin n) :
    ‖dz k (cplx f) z‖ ^ 2 =
      (1 / 4 : ℝ) * (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2) := by
  have hcomp : ∀ v : Cn n, fderiv ℝ (cplx f) z v = (fderiv ℝ f z v : ℂ) := fun v => by
    have hc := fderiv_comp z Complex.ofRealCLM.differentiableAt hf
    rw [Complex.ofRealCLM.fderiv] at hc
    exact congrArg (fun T : Cn n →L[ℝ] ℂ => T v) hc
  simp only [dz, dzDir, hcomp]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

private theorem norm_sq_dzbar_cplx {n : ℕ} {f : Cn n → ℝ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (k : Fin n) :
    ‖dzbar k (cplx f) z‖ ^ 2 =
      (1 / 4 : ℝ) * (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2) := by
  have hcomp : ∀ v : Cn n, fderiv ℝ (cplx f) z v = (fderiv ℝ f z v : ℂ) := fun v => by
    have hc := fderiv_comp z Complex.ofRealCLM.differentiableAt hf
    rw [Complex.ofRealCLM.fderiv] at hc
    exact congrArg (fun T : Cn n →L[ℝ] ℂ => T v) hc
  simp only [dzbar, dzbarDir, hcomp]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

private theorem step3_basisForm {n p q : ℕ} (S : Setting n) (hG : ∀ z, S.G z = 1)
    (hq_pos : 1 ≤ q) (hq_le : q ≤ n) {V : Set (Cn n)}
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℝ) (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    (hf_ts : tsupport f ⊆ V ∩ S.Ω) :
    basisForm I₀ J₀ f ∈ Dpq S V p q ∧
    SupportedInClosure S.Ω (V ∩ S.Ω) (basisForm I₀ J₀ f) ∧
    S.l2NormSq (basisForm I₀ J₀ f) = ∫ z in S.Ω, f z ^ 2 ∧
    Q S (basisForm I₀ J₀ f) = (1 / 4 : ℝ) *
      ∫ z in S.Ω, ∑ k : Fin n,
        (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2) := by
  let u := basisForm I₀ J₀ f
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
    intro I J
    rw [contDiffOn_univ]
    change ContDiff ℝ ∞ fun z => if I = I₀ ∧ J = J₀ then cplx f z else 0
    by_cases hIJ : I = I₀ ∧ J = J₀
    · have hfn : (fun z => if I = I₀ ∧ J = J₀ then cplx f z else 0) =
          fun z => Complex.ofRealCLM (f z) := funext fun z => by simp [hIJ, cplx]
      rw [hfn]
      exact Complex.ofRealCLM.contDiff.comp hf_cd
    · have hfn : (fun z => if I = I₀ ∧ J = J₀ then cplx f z else 0) =
          fun _ => (0 : ℂ) := funext fun z => by simp [hIJ]
      rw [hfn]
      exact contDiff_const
  have hu_ts : tsupport u ⊆ V ∩ S.Ω := by
    refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport f)).trans hf_ts
    by_contra hnot
    have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hz
    apply FormFiber.ext
    intro I J
    change PQForm.coeff u I J z = 0
    rw [basisForm_coeff]
    by_cases hIJ : I = I₀ ∧ J = J₀ <;> simp [hIJ, hf0]
  have hu_cs : HasCompactSupport u :=
    hf_cs.of_isClosed_subset (isClosed_tsupport u)
      (closure_minimal (fun z hz => by
        by_contra hnot
        have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport hnot
        apply hz
        apply FormFiber.ext
        intro I J
        change PQForm.coeff u I J z = 0
        rw [basisForm_coeff]
        by_cases hIJ : I = I₀ ∧ J = J₀ <;> simp [hIJ, hf0]) (isClosed_tsupport f))
  have hu_supp : SupportedInClosure S.Ω (V ∩ S.Ω) u :=
    (closure_mono fun z hz => hz.2).trans hu_ts
  obtain ⟨w, hw_adj, hw_coeff, hw_ibp⟩ :=
    step2_compact_ibp S hG hq_pos hq_le u hu_cd hu_cs hu_ts
  have hu_Dpq : u ∈ Dpq S V p q :=
    ⟨hq_pos, hq_le, SmoothOnClosure.of_contDiff S.Ω hu_cd, hu_supp.mono Set.inter_subset_left,
      w, hw_adj, hw_ibp⟩
  have hfa_eq : Set.EqOn (formalAdjoint S u) w (closure S.Ω) :=
    formalAdjointUnique S (formalAdjoint_spec ⟨w, hw_adj⟩) hw_adj
  have hl2 : S.l2NormSq u = ∫ z in S.Ω, f z ^ 2 := by
    unfold Setting.l2NormSq
    rw [dVg_eq_volume_of_G_eq_one S hG]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    rw [fiberNormSq_eq_norm_sq_of_G_eq_one S hG, FormFiber.norm_sq_eq,
      Fintype.sum_eq_single I₀ (fun I hI => Finset.sum_eq_zero fun J _ => by
        change ‖PQForm.coeff u I J z‖ ^ 2 = 0
        rw [basisForm_coeff]
        simp [hI]),
      Fintype.sum_eq_single J₀ (fun J hJ => by
        change ‖PQForm.coeff u I₀ J z‖ ^ 2 = 0
        rw [basisForm_coeff]
        simp [hJ])]
    change ‖PQForm.coeff u I₀ J₀ z‖ ^ 2 = f z ^ 2
    rw [basisForm_coeff]
    simp only [and_self, ↓reduceIte, cplx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdbar_norm : S.l2NormSq (dbar S u) =
      ∫ z in S.Ω, ∑ k : Fin n, if k ∉ J₀.1 then
        (1 / 4 : ℝ) * (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2)
      else 0 := by
    unfold Setting.l2NormSq
    rw [dVg_eq_volume_of_G_eq_one S hG]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    rw [fiberNormSq_eq_norm_sq_of_G_eq_one S hG,
      dbar_eq_dbarCoord_of_contDiffOn S isOpen_univ (hu_cd.contDiffOn.of_le (by simp)) (Set.mem_univ z),
      norm_sq_dbarCoord_basisForm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∉ J₀.1
    · simp [hk, norm_sq_dzbar_cplx (hf_cd.differentiable (by simp) z) k]
    · simp [hk]
  have hfa_norm : S.l2NormSq (formalAdjoint S u) =
      ∫ z in S.Ω, ∑ k : Fin n, if k ∈ J₀.1 then
        (1 / 4 : ℝ) * (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2)
      else 0 := by
    obtain ⟨r, hqr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    subst hqr
    unfold Setting.l2NormSq
    rw [dVg_eq_volume_of_G_eq_one S hG]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    rw [hfa_eq (subset_closure hz), fiberNormSq_eq_norm_sq_of_G_eq_one S hG,
      norm_sq_w_basisForm I₀ J₀ (hf_cd.differentiable (by simp)) w hw_coeff z]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ J₀.1
    · simp [hk, norm_sq_dz_cplx (hf_cd.differentiable (by simp) z) k]
    · simp [hk]
  have hint_fn : ∀ (P : Fin n → Prop) [DecidablePred P],
      MeasureTheory.IntegrableOn
        (fun z => ∑ k : Fin n, if P k then
          (1 / 4 : ℝ) * (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2)
        else 0) S.Ω MeasureTheory.volume := by
    intro P _
    refine MeasureTheory.integrable_finsetSum Finset.univ fun k _ => ?_
    by_cases hk : P k
    · simp only [hk, ↓reduceIte]
      have hcont : Continuous fun z =>
          (1 / 4 : ℝ) * (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2) :=
        continuous_const.mul
          ((((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).add
            (((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2))
      have hcs : HasCompactSupport fun z =>
          (1 / 4 : ℝ) * (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2) :=
        hf_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => by
          by_contra hnot
          have h01 : fderiv ℝ f z (Cn.e k) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun w => fderiv ℝ f w (Cn.e k))
              fun hm => hnot (tsupport_fderiv_dir_subset f (Cn.e k) hm)
          have h02 : fderiv ℝ f z (Complex.I • Cn.e k) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun w => fderiv ℝ f w (Complex.I • Cn.e k))
              fun hm => hnot (tsupport_fderiv_dir_subset f (Complex.I • Cn.e k) hm)
          apply hz; simp [h01, h02]) (isClosed_tsupport f))
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    · simp [hk]
  have hQ : Q S u = (1 / 4 : ℝ) *
      ∫ z in S.Ω, ∑ k : Fin n,
        (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2) := by
    unfold Q
    rw [hdbar_norm, hfa_norm, ← MeasureTheory.integral_add (hint_fn _) (hint_fn _),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ J₀.1 <;> simp [hk]
  exact ⟨hu_Dpq, hu_supp, hl2, hQ⟩

private theorem step4_cutoff {n : ℕ} (S : Setting n) {V : Set (Cn n)}
    (hV_open : IsOpen V) (hV_nonempty : (V ∩ S.Ω).Nonempty) :
    ∃ χ : Cn n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∩ S.Ω ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ 0 < ∫ z in S.Ω, χ z ^ 2 := by
  obtain ⟨z₀, hz₀⟩ := hV_nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hV_open.inter S.isOpen_Ω) z₀ hz₀
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, hχ_bnd, W, -, hW_sub, hW_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_ball z₀ (show δ / 2 < δ by linarith)
  have hχ_ts_VΩ : tsupport χ ⊆ V ∩ S.Ω := hχ_ts.trans hball
  have hχ_sq_cs : HasCompactSupport (fun z => χ z ^ 2) := by
    refine hχ_cs.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun z hz => ?_) (isClosed_tsupport _))
    by_contra hnot
    have h0 := image_eq_zero_of_notMem_tsupport hnot
    simp [h0] at hz
  have hpos : 0 < ∫ z in S.Ω, χ z ^ 2 := by
    have hvol_pos : 0 < MeasureTheory.volume.real (Metric.ball z₀ (δ / 2)) := by
      rw [Catlin.Standard.Calculus.LebesgueBalls.cn_volumeReal_ball_of_pos z₀ (by positivity)]
      exact mul_pos (Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol_pos n) (by positivity)
    have hsub : Metric.ball z₀ (δ / 2) ⊆ S.Ω :=
      (Metric.ball_subset_ball (by linarith)).trans (hball.trans Set.inter_subset_right)
    have hint : MeasureTheory.IntegrableOn (fun z => χ z ^ 2) S.Ω MeasureTheory.volume :=
      ((hχ_cd.continuous.pow 2).integrable_of_hasCompactSupport hχ_sq_cs).integrableOn
    have hconst : MeasureTheory.volume.real (Metric.ball z₀ (δ / 2)) =
        ∫ _ in Metric.ball z₀ (δ / 2), (1 : ℝ) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have hball_eq : (∫ _ in Metric.ball z₀ (δ / 2), (1 : ℝ)) =
        ∫ z in Metric.ball z₀ (δ / 2), χ z ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      rw [hW_one z (hW_sub (Metric.ball_subset_closedBall hz))]
      norm_num
    have hle : (∫ z in Metric.ball z₀ (δ / 2), χ z ^ 2) ≤ ∫ z in S.Ω, χ z ^ 2 :=
      MeasureTheory.setIntegral_mono_set hint
        (Filter.Eventually.of_forall fun z => sq_nonneg (χ z))
        (MeasureTheory.ae_of_all _ fun z hz => hsub hz)
    linarith
  exact ⟨χ, hχ_cd, hχ_cs, hχ_ts_VΩ, hχ_bnd, hpos⟩

private theorem re_e_apply {n : ℕ} (idx0 k : Fin n) :
    ((Cn.e k : Cn n) idx0).re = if k = idx0 then 1 else 0 := by
  by_cases hk : k = idx0
  · subst hk; simp
  · simp [Ne.symm hk, hk]

private theorem re_I_smul_e_apply {n : ℕ} (idx0 k : Fin n) :
    ((Complex.I • (Cn.e k : Cn n)) idx0).re = 0 := by
  by_cases hk : k = idx0
  · subst hk; simp
  · simp [Ne.symm hk]

private theorem fderiv_comp_re {n : ℕ} (idx0 : Fin n) {ψ : ℝ → ℝ} {ψ' : ℝ} {z : Cn n}
    (hψ : HasDerivAt ψ ψ' (z idx0).re) (v : Cn n) :
    fderiv ℝ (fun w : Cn n => ψ (w idx0).re) z v = ψ' * (v idx0).re := by
  let π : Cn n →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj idx0 : Cn n →L[ℂ] ℂ).restrictScalars ℝ)
  have hcomp : HasFDerivAt (fun w : Cn n => ψ (π w))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ψ').comp π) z :=
    hψ.hasFDerivAt.comp z π.hasFDerivAt
  have hfun : (fun w : Cn n => ψ (w idx0).re) = fun w => ψ (π w) := rfl
  rw [hfun, hcomp.fderiv]
  simp [π, mul_comm]

private theorem fderiv_cplx_comp_re {n : ℕ} (idx0 : Fin n) {ψ : ℝ → ℝ} {ψ' : ℝ} {z : Cn n}
    (hψ : HasDerivAt ψ ψ' (z idx0).re) (v : Cn n) :
    fderiv ℝ (cplx fun w : Cn n => ψ (w idx0).re) z v = ((ψ' * (v idx0).re : ℝ) : ℂ) := by
  let π : Cn n →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj idx0 : Cn n →L[ℂ] ℂ).restrictScalars ℝ)
  have hf1 : HasFDerivAt (fun w : Cn n => ψ (π w))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ψ').comp π) z :=
    hψ.hasFDerivAt.comp z π.hasFDerivAt
  have hf2 : HasFDerivAt (cplx fun w : Cn n => ψ (w idx0).re)
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ψ').comp π)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hf1
  rw [hf2.fderiv]
  simp [π, mul_comm]

private theorem step5_hqForm {n p q : ℕ} (S : Setting n) (hG : ∀ z, S.G z = 1)
    (hq_pos : 1 ≤ q) (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (idx0 : Fin n)
    (hidx0 : idx0 ∈ J₀.1) (χ : Cn n → ℝ) (N : ℝ) (z : Cn n) :
    S.HqForm (lamFn idx0 N) (basisForm I₀ J₀ (fNFn idx0 χ N)) z =
      (N ^ 2 / 8 * Real.cos (N * (z idx0).re)) * fNFn idx0 χ N z ^ 2 := by
  have hdzbar : ∀ k : Fin n,
      dzbar k (cplx (lamFn idx0 N)) =
        if k = idx0 then cplx fun w => 1 / 4 * N * Real.sin (N * (w idx0).re) else 0 := by
    intro k
    funext w
    have hψ0 : HasDerivAt (fun t => -(1 / 2 : ℝ) * Real.cos (N * t))
        (1 / 2 * N * Real.sin (N * (w idx0).re)) (w idx0).re := by
      have h1 : HasDerivAt (fun t : ℝ => N * t) N (w idx0).re := by
        simpa using (hasDerivAt_id (w idx0).re).const_mul N
      have h2 : HasDerivAt (fun t => -(1 / 2 : ℝ) * Real.cos (N * t))
          (-(1 / 2 : ℝ) * (-Real.sin (N * (w idx0).re) * N)) (w idx0).re := by
        simpa only [Function.comp_def] using
          ((Real.hasDerivAt_cos (N * (w idx0).re)).comp (w idx0).re h1).const_mul (-(1 / 2 : ℝ))
      convert h2 using 1
      ring
    have hf1 := fderiv_cplx_comp_re idx0 hψ0 (Cn.e k)
    have hf2 := fderiv_cplx_comp_re idx0 hψ0 (Complex.I • Cn.e k)
    change dzbar k (cplx fun y => -(1 / 2 : ℝ) * Real.cos (N * (y idx0).re)) w = _
    simp only [dzbar, dzbarDir, hf1, hf2, re_e_apply, re_I_smul_e_apply]
    by_cases hk : k = idx0
    · simp only [hk, ↓reduceIte, cplx]
      push_cast
      ring
    · simp [hk]
  have hlevi : ∀ j k : Fin n,
      leviMatrixAt (lamFn idx0 N) Cn.e z j k =
        if j = idx0 ∧ k = idx0 then
          ((N ^ 2 / 8 * Real.cos (N * (z idx0).re) : ℝ) : ℂ)
        else 0 := by
    intro j k
    rw [leviMatrixAt_coord, hdzbar k]
    by_cases hk : k = idx0
    · simp only [hk, ↓reduceIte, and_true]
      have hψ1 : HasDerivAt (fun t => 1 / 4 * N * Real.sin (N * t))
          (1 / 4 * N ^ 2 * Real.cos (N * (z idx0).re)) (z idx0).re := by
        have h1 : HasDerivAt (fun t : ℝ => N * t) N (z idx0).re := by
          simpa using (hasDerivAt_id (z idx0).re).const_mul N
        have h2 : HasDerivAt (fun t => 1 / 4 * N * Real.sin (N * t))
            (1 / 4 * N * (Real.cos (N * (z idx0).re) * N)) (z idx0).re := by
          simpa only [Function.comp_def] using
            ((Real.hasDerivAt_sin (N * (z idx0).re)).comp (z idx0).re h1).const_mul (1 / 4 * N)
        convert h2 using 1
        ring
      have hf1 := fderiv_cplx_comp_re idx0 hψ1 (Cn.e j)
      have hf2 := fderiv_cplx_comp_re idx0 hψ1 (Complex.I • Cn.e j)
      simp only [dz, dzDir, hf1, hf2, re_e_apply, re_I_smul_e_apply]
      by_cases hj : j = idx0
      · simp only [hj, ↓reduceIte]
        push_cast
        ring
      · simp [hj]
    · simp [hk, dz_zero_fn]
  rw [hqForm_eq_of_G_eq_one S hG]
  unfold HqOfMatrix
  simp_rw [hlevi]
  have hsum_jk : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
      (∑ j : Fin n, ∑ k : Fin n,
        (if j = idx0 ∧ k = idx0 then ((N ^ 2 / 8 * Real.cos (N * (z idx0).re) : ℝ) : ℂ) else 0) *
          (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I j K *
          conj ((basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I k K)) =
      ((N ^ 2 / 8 * Real.cos (N * (z idx0).re) : ℝ) : ℂ) *
        (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I idx0 K *
        conj ((basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I idx0 K) := by
    intro I K
    rw [Fintype.sum_eq_single idx0 (fun j hj => Finset.sum_eq_zero fun k _ => by simp [hj]),
      Fintype.sum_eq_single idx0 (fun k hk => by simp [hk])]
    simp
  simp_rw [hsum_jk]
  obtain ⟨r, hqr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  subst hqr
  let K₀ : MultiIdx n r := MultiIdx.erase J₀ idx0 hidx0
  have hI0 : ∀ I : MultiIdx n p, I ≠ I₀ → ∀ K : MultiIdx n r,
      (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I idx0 K = 0 := by
    intro I hI K
    simp only [FormFiber.prependBar, prependCoeff_succ]
    by_cases hk : idx0 ∈ K.1
    · simp [formCoeffExt_of_mem _ hk]
    · simp only [formCoeffExt_of_notMem _ hk]
      change wedgeSign K.1 idx0 * PQForm.coeff (basisForm I₀ J₀ (fNFn idx0 χ N)) I (MultiIdx.insert idx0 K hk) z = 0
      rw [basisForm_coeff]
      simp [hI]
  have hK0 : ∀ K : MultiIdx n r, K ≠ K₀ →
      (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I₀ idx0 K = 0 := by
    intro K hK
    simp only [FormFiber.prependBar, prependCoeff_succ]
    by_cases hk : idx0 ∈ K.1
    · simp [formCoeffExt_of_mem _ hk]
    · simp only [formCoeffExt_of_notMem _ hk]
      have hne : MultiIdx.insert idx0 K hk ≠ J₀ := by
        intro heq
        apply hK
        apply MultiIdx.ext
        rw [← Finset.erase_insert hk]
        exact congrArg (fun M : MultiIdx n (r + 1) => M.1.erase idx0) heq
      change wedgeSign K.1 idx0 * PQForm.coeff (basisForm I₀ J₀ (fNFn idx0 χ N)) I₀ (MultiIdx.insert idx0 K hk) z = 0
      rw [basisForm_coeff]
      simp [hne]
  have hsum_I : ∀ I : MultiIdx n p, I ≠ I₀ →
      (∑ K : MultiIdx n (r.succ - 1),
        ((N ^ 2 / 8 * Real.cos (N * (z idx0).re) : ℝ) : ℂ) *
          (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I idx0 K *
          conj ((basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I idx0 K)) = 0 := by
    intro I hI
    refine Finset.sum_eq_zero fun K _ => ?_
    have hz : (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I idx0 K = 0 := hI0 I hI K
    simp [hz]
  have hsum_K : ∀ K : MultiIdx n (r.succ - 1), K ≠ K₀ →
      ((N ^ 2 / 8 * Real.cos (N * (z idx0).re) : ℝ) : ℂ) *
        (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I₀ idx0 K *
        conj ((basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I₀ idx0 K) = 0 := by
    intro K hK
    have hz : (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I₀ idx0 K = 0 := hK0 K hK
    simp [hz]
  rw [Fintype.sum_eq_single I₀ hsum_I]
  refine Eq.trans
    (congrArg Complex.re (Fintype.sum_eq_single (K₀ : MultiIdx n (r.succ - 1)) hsum_K)) ?_
  have hprep_val : (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I₀ idx0 (K₀ : MultiIdx n (r.succ - 1)) =
      wedgeSign K₀.1 idx0 * (fNFn idx0 χ N z : ℂ) := by
    have hk : idx0 ∉ K₀.1 := MultiIdx.notMem_erase J₀ idx0 hidx0
    have hins : MultiIdx.insert idx0 K₀ hk = J₀ := MultiIdx.insert_erase J₀ idx0 hidx0 hk
    change (basisForm I₀ J₀ (fNFn idx0 χ N) z).prependBar I₀ idx0 K₀ = _
    simp only [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hk]
    change wedgeSign K₀.1 idx0 * PQForm.coeff (basisForm I₀ J₀ (fNFn idx0 χ N)) I₀ (MultiIdx.insert idx0 K₀ hk) z = _
    rw [hins, basisForm_coeff]
    simp [cplx]
  rw [hprep_val]
  have hprod : (wedgeSign K₀.1 idx0 * (fNFn idx0 χ N z : ℂ)) *
      conj (wedgeSign K₀.1 idx0 * (fNFn idx0 χ N z : ℂ)) = ((fNFn idx0 χ N z ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, conj_wedgeSign, Complex.conj_ofReal]
    have hw := wedgeSign_mul_self K₀.1 idx0
    calc wedgeSign K₀.1 idx0 * (fNFn idx0 χ N z : ℂ) * (wedgeSign K₀.1 idx0 * (fNFn idx0 χ N z : ℂ))
        = (wedgeSign K₀.1 idx0 * wedgeSign K₀.1 idx0) * ((fNFn idx0 χ N z : ℂ) * (fNFn idx0 χ N z : ℂ)) := by ring
      _ = ((fNFn idx0 χ N z ^ 2 : ℝ) : ℂ) := by rw [hw, one_mul]; push_cast; ring
  rw [mul_assoc, hprod, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem integrableOn_chi_sq_mul {n : ℕ} (S : Setting n) {χ g : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hg : Continuous g) :
    MeasureTheory.IntegrableOn (fun z => χ z ^ 2 * g z) S.Ω MeasureTheory.volume := by
  have hcont : Continuous fun z => χ z ^ 2 * g z := (hχ_cd.continuous.pow 2).mul hg
  have hcs : HasCompactSupport fun z => χ z ^ 2 * g z := by
    refine hχ_cs.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun z hz => ?_) (isClosed_tsupport _))
    by_contra hnot
    have h0 := image_eq_zero_of_notMem_tsupport hnot
    simp [h0] at hz
  exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn

private theorem step6_expand {n p q : ℕ} (S : Setting n) (hG : ∀ z, S.G z = 1)
    (hq_pos : 1 ≤ q) (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (idx0 : Fin n)
    (hidx0 : idx0 ∈ J₀.1) (χ : Cn n → ℝ) (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    {N : ℝ} (hN : 1 ≤ N) :
    let a : ℕ → ℝ := fun m => ∫ z in S.Ω, χ z ^ 2 * Real.cos ((m : ℝ) * N * (z idx0).re)
    let A : ℝ := ∫ z in S.Ω, χ z ^ 2
    ∫ z in S.Ω, S.HqForm (lamFn idx0 N) (basisForm I₀ J₀ (fNFn idx0 χ N)) z ∂S.dVg =
      N ^ 2 / 8 * a 1 + N / 8 * (A + a 2) +
        1 / 8 * ∫ z in S.Ω, χ z ^ 2 * Real.cos (N * (z idx0).re) ^ 3 := by
  intro a A
  have hN0 : N ≠ 0 := by linarith
  have hcont_re : Continuous fun z : Cn n => (z idx0).re :=
    Complex.continuous_re.comp (EuclideanSpace.proj idx0 : Cn n →L[ℂ] ℂ).continuous
  have hcont_cos : ∀ m : ℕ, Continuous fun z : Cn n => Real.cos ((m : ℝ) * N * (z idx0).re) :=
    fun m => Real.continuous_cos.comp (continuous_const.mul hcont_re)
  have hcont_cos3 : Continuous fun z : Cn n => Real.cos (N * (z idx0).re) ^ 3 :=
    (Real.continuous_cos.comp (continuous_const.mul hcont_re)).pow 3
  let f1 : Cn n → ℝ := fun z => (N ^ 2 / 8) * (χ z ^ 2 * Real.cos (((1 : ℕ) : ℝ) * N * (z idx0).re))
  let fA : Cn n → ℝ := fun z => (N / 8) * (χ z ^ 2 * (1 : ℝ))
  let f2 : Cn n → ℝ := fun z => (N / 8) * (χ z ^ 2 * Real.cos (((2 : ℕ) : ℝ) * N * (z idx0).re))
  let f3 : Cn n → ℝ := fun z => (1 / 8 : ℝ) * (χ z ^ 2 * Real.cos (N * (z idx0).re) ^ 3)
  have hint1 : MeasureTheory.IntegrableOn f1 S.Ω MeasureTheory.volume :=
    (integrableOn_chi_sq_mul S hχ_cd hχ_cs (hcont_cos 1)).const_mul _
  have hintA : MeasureTheory.IntegrableOn fA S.Ω MeasureTheory.volume :=
    (integrableOn_chi_sq_mul S hχ_cd hχ_cs continuous_const).const_mul _
  have hint2 : MeasureTheory.IntegrableOn f2 S.Ω MeasureTheory.volume :=
    (integrableOn_chi_sq_mul S hχ_cd hχ_cs (hcont_cos 2)).const_mul _
  have hint3 : MeasureTheory.IntegrableOn f3 S.Ω MeasureTheory.volume :=
    (integrableOn_chi_sq_mul S hχ_cd hχ_cs hcont_cos3).const_mul _
  have hint1A : MeasureTheory.IntegrableOn (fun z => f1 z + fA z) S.Ω MeasureTheory.volume :=
    hint1.add hintA
  have hint1A2 : MeasureTheory.IntegrableOn (fun z => f1 z + fA z + f2 z) S.Ω MeasureTheory.volume :=
    hint1A.add hint2
  rw [dVg_eq_volume_of_G_eq_one S hG]
  have hcongr :
      (∫ z in S.Ω, S.HqForm (lamFn idx0 N) (basisForm I₀ J₀ (fNFn idx0 χ N)) z) =
      ∫ z in S.Ω, f1 z + fA z + f2 z + f3 z := by
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    rw [step5_hqForm S hG hq_pos I₀ J₀ idx0 hidx0 χ N z]
    have h2 : Real.cos (((2 : ℕ) : ℝ) * N * (z idx0).re) =
        2 * Real.cos (N * (z idx0).re) ^ 2 - 1 := by
      push_cast
      rw [mul_assoc, Real.cos_two_mul]
    simp only [f1, fA, f2, f3, fNFn, Nat.cast_one, one_mul, mul_one]
    rw [h2]
    field_simp
    ring
  rw [hcongr,
    MeasureTheory.integral_add hint1A2 hint3,
    MeasureTheory.integral_add hint1A hint2,
    MeasureTheory.integral_add hint1 hintA]
  simp only [f1, fA, f2, f3, MeasureTheory.integral_const_mul, mul_one]
  change N ^ 2 / 8 * a 1 + N / 8 * A + N / 8 * a 2 + 1 / 8 * _ = _
  ring

private theorem step7_lower {n p q : ℕ} (S : Setting n) (hG : ∀ z, S.G z = 1)
    (hq_pos : 1 ≤ q) (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (idx0 : Fin n)
    (hidx0 : idx0 ∈ J₀.1) (χ : Cn n → ℝ) (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_ts : tsupport χ ⊆ S.Ω) {N : ℝ} (hN : 1 ≤ N) :
    let A : ℝ := ∫ z in S.Ω, χ z ^ 2
    let A₂ : ℝ := ∫ z in S.Ω,
      |fderiv ℝ (fun y => fderiv ℝ (fun w => χ w ^ 2) y (Cn.e idx0)) z (Cn.e idx0)|
    N / 8 * A - 1 / 4 * (A₂ + A) ≤
      ∫ z in S.Ω, S.HqForm (lamFn idx0 N) (basisForm I₀ J₀ (fNFn idx0 χ N)) z ∂S.dVg := by
  intro A A₂
  have hN0 : N ≠ 0 := by linarith
  let φ : Cn n → ℝ := fun z => χ z ^ 2
  let d₁φ : Cn n → ℝ := fun z => fderiv ℝ φ z (Cn.e idx0)
  let d₂φ : Cn n → ℝ := fun z => fderiv ℝ d₁φ z (Cn.e idx0)
  have hφ_cd : ContDiff ℝ ∞ φ := hχ_cd.pow 2
  have hφ_ts : tsupport φ ⊆ S.Ω := by
    refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport _)).trans hχ_ts
    by_contra hnot
    have h0 := image_eq_zero_of_notMem_tsupport hnot
    simp [φ, h0] at hz
  have hφ_cs : HasCompactSupport φ := hχ_cs.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun z hz => by
      by_contra hnot
      have h0 := image_eq_zero_of_notMem_tsupport hnot
      simp [φ, h0] at hz) (isClosed_tsupport χ))
  have hd₁_cd : ContDiff ℝ ∞ d₁φ := by
    rw [← contDiffOn_univ]
    exact (hφ_cd.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)).clm_apply contDiffOn_const
  have hd₁_ts : tsupport d₁φ ⊆ S.Ω := (tsupport_fderiv_dir_subset φ (Cn.e idx0)).trans hφ_ts
  have hd₁_cs : HasCompactSupport d₁φ :=
    hφ_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_dir_subset φ (Cn.e idx0))
  have hd₂_cd : ContDiff ℝ ∞ d₂φ := by
    rw [← contDiffOn_univ]
    exact (hd₁_cd.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)).clm_apply contDiffOn_const
  have hd₂_ts : tsupport d₂φ ⊆ S.Ω := (tsupport_fderiv_dir_subset d₁φ (Cn.e idx0)).trans hd₁_ts
  have hd₂_cs : HasCompactSupport d₂φ :=
    hd₁_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_dir_subset d₁φ (Cn.e idx0))
  have ha_bnd : ∀ m : ℕ, 1 ≤ m →
      |∫ z in S.Ω, χ z ^ 2 * Real.cos ((m : ℝ) * N * (z idx0).re)| ≤ A₂ / ((m : ℝ) * N) ^ 2 := by
    intro m hm
    let om : ℝ := (m : ℝ) * N
    have hom_pos : 0 < om := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
    let s_fn : Cn n → ℝ := fun z => Real.sin (om * (z idx0).re)
    let c_fn : Cn n → ℝ := fun z => Real.cos (om * (z idx0).re)
    have hs_cd : ContDiff ℝ ∞ s_fn :=
      Real.contDiff_sin.comp (contDiff_const.mul
        ((Complex.reCLM.comp ((EuclideanSpace.proj idx0 : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff))
    have hc_cd : ContDiff ℝ ∞ c_fn :=
      Real.contDiff_cos.comp (contDiff_const.mul
        ((Complex.reCLM.comp ((EuclideanSpace.proj idx0 : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff))
    have hs_deriv : ∀ z, fderiv ℝ s_fn z (Cn.e idx0) = om * c_fn z := fun z => by
      have hψ : HasDerivAt (fun t => Real.sin (om * t)) (om * Real.cos (om * (z idx0).re)) (z idx0).re := by
        have h1 : HasDerivAt (fun t : ℝ => om * t) om (z idx0).re := by
          simpa using (hasDerivAt_id (z idx0).re).const_mul om
        have h2 : HasDerivAt (fun t => Real.sin (om * t)) (Real.cos (om * (z idx0).re) * om) (z idx0).re := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_sin (om * (z idx0).re)).comp (z idx0).re h1
        convert h2 using 1
        ring
      simpa [s_fn, c_fn, re_e_apply] using fderiv_comp_re idx0 hψ (Cn.e idx0)
    have hc_deriv : ∀ z, fderiv ℝ c_fn z (Cn.e idx0) = -om * s_fn z := fun z => by
      have hψ : HasDerivAt (fun t => Real.cos (om * t)) (-om * Real.sin (om * (z idx0).re)) (z idx0).re := by
        have h1 : HasDerivAt (fun t : ℝ => om * t) om (z idx0).re := by
          simpa using (hasDerivAt_id (z idx0).re).const_mul om
        have h2 : HasDerivAt (fun t => Real.cos (om * t)) (-Real.sin (om * (z idx0).re) * om) (z idx0).re := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_cos (om * (z idx0).re)).comp (z idx0).re h1
        convert h2 using 1
        ring
      simpa [s_fn, c_fn, re_e_apply] using fderiv_comp_re idx0 hψ (Cn.e idx0)
    have hibp1 := integral_mul_fderiv_dir_of_compactSupport hφ_cd hφ_cs isOpen_univ
      (Set.subset_univ _) hs_cd.contDiffOn (Cn.e idx0)
    have hibp2 := integral_mul_fderiv_dir_of_compactSupport hd₁_cd hd₁_cs isOpen_univ
      (Set.subset_univ _) hc_cd.contDiffOn (Cn.e idx0)
    have h1 : om * ∫ z : Cn n, φ z * c_fn z = - ∫ z : Cn n, d₁φ z * s_fn z := by
      rw [← MeasureTheory.integral_const_mul]
      refine Eq.trans (congrArg (MeasureTheory.integral MeasureTheory.volume) (funext fun z => ?_)) hibp1
      rw [hs_deriv z]
      ring
    have h2 : -om * ∫ z : Cn n, d₁φ z * s_fn z = - ∫ z : Cn n, d₂φ z * c_fn z := by
      rw [← MeasureTheory.integral_const_mul]
      refine Eq.trans (congrArg (MeasureTheory.integral MeasureTheory.volume) (funext fun z => ?_)) hibp2
      rw [hc_deriv z]
      ring
    have heq_full : om ^ 2 * ∫ z : Cn n, φ z * c_fn z = - ∫ z : Cn n, d₂φ z * c_fn z := by
      calc om ^ 2 * ∫ z : Cn n, φ z * c_fn z
          = om * (om * ∫ z : Cn n, φ z * c_fn z) := by ring
        _ = -om * ∫ z : Cn n, d₁φ z * s_fn z := by rw [h1]; ring
        _ = - ∫ z : Cn n, d₂φ z * c_fn z := h2
    have hset1 : (∫ z in S.Ω, φ z * c_fn z) = ∫ z : Cn n, φ z * c_fn z :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have hnot : z ∉ tsupport φ := fun hm => hz (hφ_ts hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hset2 : (∫ z in S.Ω, d₂φ z * c_fn z) = ∫ z : Cn n, d₂φ z * c_fn z :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have hnot : z ∉ tsupport d₂φ := fun hm => hz (hd₂_ts hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hbound_int : |∫ z in S.Ω, d₂φ z * c_fn z| ≤ A₂ := by
      calc |∫ z in S.Ω, d₂φ z * c_fn z|
          = ‖∫ z in S.Ω, d₂φ z * c_fn z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in S.Ω, ‖d₂φ z * c_fn z‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ z in S.Ω, |d₂φ z| := by
            refine MeasureTheory.setIntegral_mono_on ?_ ?_ S.isOpen_Ω.measurableSet fun z _ => ?_
            · exact ((hd₂_cd.continuous.mul hc_cd.continuous).norm.integrable_of_hasCompactSupport
                (hd₂_cs.of_isClosed_subset (isClosed_tsupport _)
                  (closure_minimal (fun w hw => by
                    by_contra hnot
                    have h0 := image_eq_zero_of_notMem_tsupport hnot
                    simp [h0] at hw) (isClosed_tsupport d₂φ)))).integrableOn
            · exact (hd₂_cd.continuous.abs.integrable_of_hasCompactSupport
                (hd₂_cs.comp_left abs_zero)).integrableOn
            · rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hmul_bnd : om ^ 2 * |∫ z in S.Ω, φ z * c_fn z| ≤ A₂ := by
      have habs : om ^ 2 * |∫ z in S.Ω, φ z * c_fn z| = |om ^ 2 * ∫ z in S.Ω, φ z * c_fn z| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg om)]
      rw [habs, hset1, heq_full, ← hset2, abs_neg]
      exact hbound_int
    exact (le_div_iff₀ (sq_pos_of_pos hom_pos)).mpr (by linarith)
  have hA_nonneg : 0 ≤ A := MeasureTheory.integral_nonneg fun z => sq_nonneg (χ z)
  have hA₂_nonneg : 0 ≤ A₂ := MeasureTheory.integral_nonneg fun z => abs_nonneg _
  have ha1 := ha_bnd 1 (by omega)
  have ha2 := ha_bnd 2 (by omega)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at ha1 ha2
  have hcos3_bnd : |∫ z in S.Ω, χ z ^ 2 * Real.cos (N * (z idx0).re) ^ 3| ≤ A := by
    have hcont3 : Continuous fun z : Cn n => Real.cos (N * (z idx0).re) ^ 3 :=
      (Real.continuous_cos.comp (continuous_const.mul
        (Complex.continuous_re.comp (EuclideanSpace.proj idx0 : Cn n →L[ℂ] ℂ).continuous))).pow 3
    calc |∫ z in S.Ω, χ z ^ 2 * Real.cos (N * (z idx0).re) ^ 3|
        = ‖∫ z in S.Ω, χ z ^ 2 * Real.cos (N * (z idx0).re) ^ 3‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z in S.Ω, ‖χ z ^ 2 * Real.cos (N * (z idx0).re) ^ 3‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ z in S.Ω, χ z ^ 2 := by
          refine MeasureTheory.setIntegral_mono_on ?_ ?_ S.isOpen_Ω.measurableSet fun z _ => ?_
          · exact ((hφ_cd.continuous.mul hcont3).norm.integrable_of_hasCompactSupport
              (hφ_cs.of_isClosed_subset (isClosed_tsupport _)
                (closure_minimal (fun w hw => by
                  by_contra hnot
                  have h0 := image_eq_zero_of_notMem_tsupport hnot
                  simp [h0] at hw) (isClosed_tsupport φ)))).integrableOn
          · exact (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cs).integrableOn
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (χ z)), abs_pow]
            exact mul_le_of_le_one_right (sq_nonneg _)
              (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  have ha1_lower : -(A₂ / 8) ≤ N ^ 2 / 8 * ∫ z in S.Ω, χ z ^ 2 * Real.cos (1 * N * (z idx0).re) := by
    have h := (abs_le.mp ha1).1
    have hmul : -(N ^ 2 / 8 * (A₂ / N ^ 2)) ≤
        N ^ 2 / 8 * ∫ z in S.Ω, χ z ^ 2 * Real.cos (N * (z idx0).re) := by
      nlinarith [sq_nonneg N]
    have heq : N ^ 2 / 8 * (A₂ / N ^ 2) = A₂ / 8 := by field_simp
    simpa [one_mul, heq] using hmul
  have ha2_lower : -(A₂ / 8) ≤ N / 8 * ∫ z in S.Ω, χ z ^ 2 * Real.cos ((2 : ℕ) * N * (z idx0).re) := by
    have h := (abs_le.mp ha2).1
    have h1 : N / 8 * (A₂ / (2 * N) ^ 2) ≤ A₂ / 8 := by
      have hdiv : N / 8 * (A₂ / (2 * N) ^ 2) = A₂ / (32 * N) := by field_simp; ring
      rw [hdiv]
      have h32 : 8 * A₂ ≤ 32 * N * A₂ := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : -(N / 8 * (A₂ / (2 * N) ^ 2)) ≤
        N / 8 * ∫ z in S.Ω, χ z ^ 2 * Real.cos (2 * N * (z idx0).re) := by
      nlinarith
    push_cast
    linarith
  have hc3_lower : -(A / 4) ≤ 1 / 8 * ∫ z in S.Ω, χ z ^ 2 * Real.cos (N * (z idx0).re) ^ 3 := by
    have h := (abs_le.mp hcos3_bnd).1
    linarith
  rw [step6_expand S hG hq_pos I₀ J₀ idx0 hidx0 χ hχ_cd hχ_cs hN]
  linarith

private theorem step8_upper {n p q : ℕ} (S : Setting n) (hG : ∀ z, S.G z = 1)
    (hq_pos : 1 ≤ q) (hq_le : q ≤ n) {V : Set (Cn n)}
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (idx0 : Fin n)
    (χ : Cn n → ℝ) (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_ts : tsupport χ ⊆ V ∩ S.Ω) {N : ℝ} (hN : 1 ≤ N) :
    let A : ℝ := ∫ z in S.Ω, χ z ^ 2
    let G₀ : ℝ := ∫ z in S.Ω, ∑ k : Fin n,
      (fderiv ℝ χ z (Cn.e k) ^ 2 + fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2)
    ContDiff ℝ ∞ (fNFn idx0 χ N) ∧
    HasCompactSupport (fNFn idx0 χ N) ∧
    tsupport (fNFn idx0 χ N) ⊆ V ∩ S.Ω ∧
    Q S (basisForm I₀ J₀ (fNFn idx0 χ N)) ≤ 2 * G₀ + 1 / 2 * A ∧
    S.l2NormSq (basisForm I₀ J₀ (fNFn idx0 χ N)) ≤ 4 * A := by
  intro A G₀
  have hN0 : N ≠ 0 := by linarith
  let gN : Cn n → ℝ := fun z => 1 + N⁻¹ * Real.cos (N * (z idx0).re)
  have hgN_cd : ContDiff ℝ ∞ gN :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul
      ((Complex.reCLM.comp ((EuclideanSpace.proj idx0 : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff))))
  have hf_cd : ContDiff ℝ ∞ (fNFn idx0 χ N) := hχ_cd.mul hgN_cd
  have hf_ts_χ : tsupport (fNFn idx0 χ N) ⊆ tsupport χ := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
    by_contra hnot
    have h0 := image_eq_zero_of_notMem_tsupport hnot
    simp [fNFn, h0] at hz
  have hf_ts : tsupport (fNFn idx0 χ N) ⊆ V ∩ S.Ω := hf_ts_χ.trans hχ_ts
  have hf_cs : HasCompactSupport (fNFn idx0 χ N) :=
    hχ_cs.of_isClosed_subset (isClosed_tsupport _) hf_ts_χ
  obtain ⟨-, -, hl2_eq, hQ_eq⟩ :=
    step3_basisForm S hG hq_pos hq_le I₀ J₀ (fNFn idx0 χ N) hf_cd hf_cs hf_ts
  have hgN_bnd : ∀ z, |gN z| ≤ 2 := fun z => by
    have hinv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
    have hcos := Real.abs_cos_le_one (N * (z idx0).re)
    calc |1 + N⁻¹ * Real.cos (N * (z idx0).re)|
        ≤ |1| + |N⁻¹ * Real.cos (N * (z idx0).re)| := abs_add_le _ _
      _ = 1 + N⁻¹ * |Real.cos (N * (z idx0).re)| := by
          rw [abs_one, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
      _ ≤ 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  have hgN_sq_bnd : ∀ z, gN z ^ 2 ≤ 4 := fun z => by
    have := abs_le.mp (hgN_bnd z)
    nlinarith
  have hχ_sq_cs : HasCompactSupport fun w => χ w ^ 2 :=
    hχ_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun w hw => by
      by_contra hnot
      have h0 := image_eq_zero_of_notMem_tsupport hnot
      simp [h0] at hw) (isClosed_tsupport _))
  have hl2_le : S.l2NormSq (basisForm I₀ J₀ (fNFn idx0 χ N)) ≤ 4 * A := by
    rw [hl2_eq]
    have h4 : 4 * A = ∫ z in S.Ω, 4 * χ z ^ 2 := (MeasureTheory.integral_const_mul 4 _).symm
    rw [h4]
    refine MeasureTheory.setIntegral_mono_on ?_ ?_ S.isOpen_Ω.measurableSet fun z _ => ?_
    · exact ((hf_cd.continuous.pow 2).integrable_of_hasCompactSupport
        (hf_cs.of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun w hw => by
            by_contra hnot
            have h0 := image_eq_zero_of_notMem_tsupport hnot
            simp [h0] at hw) (isClosed_tsupport _)))).integrableOn
    · exact (((hχ_cd.continuous.pow 2).integrable_of_hasCompactSupport
        hχ_sq_cs).const_mul 4).integrableOn
    · change (χ z * gN z) ^ 2 ≤ 4 * χ z ^ 2
      rw [mul_pow]
      nlinarith [sq_nonneg (χ z), hgN_sq_bnd z]
  have hfderiv_mul : ∀ (z v : Cn n),
      fderiv ℝ (fNFn idx0 χ N) z v =
        gN z * fderiv ℝ χ z v - χ z * Real.sin (N * (z idx0).re) * (v idx0).re := by
    intro z v
    have hψ : HasDerivAt (fun t => 1 + N⁻¹ * Real.cos (N * t))
        (-Real.sin (N * (z idx0).re)) (z idx0).re := by
      have h1 : HasDerivAt (fun t : ℝ => N * t) N (z idx0).re := by
        simpa using (hasDerivAt_id (z idx0).re).const_mul N
      have h2 : HasDerivAt (fun t => 1 + N⁻¹ * Real.cos (N * t))
          (N⁻¹ * (-Real.sin (N * (z idx0).re) * N)) (z idx0).re := by
        simpa only [Function.comp_def] using
          (((Real.hasDerivAt_cos (N * (z idx0).re)).comp (z idx0).re h1).const_mul N⁻¹).const_add 1
      convert h2 using 1
      field_simp
    have hgN_fderiv : fderiv ℝ gN z v = -Real.sin (N * (z idx0).re) * (v idx0).re :=
      fderiv_comp_re idx0 hψ v
    have hmul : HasFDerivAt (fun w => χ w * gN w)
        (χ z • fderiv ℝ gN z + gN z • fderiv ℝ χ z) z :=
      (hχ_cd.differentiable (by simp) z).hasFDerivAt.mul
        (hgN_cd.differentiable (by simp) z).hasFDerivAt
    have hfn : fNFn idx0 χ N = fun w => χ w * gN w := rfl
    rw [hfn, hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hgN_fderiv]
    ring
  have hQ_le : Q S (basisForm I₀ J₀ (fNFn idx0 χ N)) ≤ 2 * G₀ + 1 / 2 * A := by
    rw [hQ_eq]
    have hpw : ∀ z : Cn n,
        (∑ k : Fin n,
          (fderiv ℝ (fNFn idx0 χ N) z (Cn.e k) ^ 2 +
            fderiv ℝ (fNFn idx0 χ N) z (Complex.I • Cn.e k) ^ 2)) ≤
        8 * (∑ k : Fin n,
          (fderiv ℝ χ z (Cn.e k) ^ 2 + fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2)) + 2 * χ z ^ 2 := by
      intro z
      have hI : ∀ k : Fin n,
          fderiv ℝ (fNFn idx0 χ N) z (Complex.I • Cn.e k) ^ 2 ≤
            8 * fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2 := fun k => by
        rw [hfderiv_mul, re_I_smul_e_apply]
        simp only [mul_zero, sub_zero, mul_pow]
        nlinarith [sq_nonneg (fderiv ℝ χ z (Complex.I • Cn.e k)), hgN_sq_bnd z]
      have hE : ∀ k : Fin n,
          fderiv ℝ (fNFn idx0 χ N) z (Cn.e k) ^ 2 ≤
            8 * fderiv ℝ χ z (Cn.e k) ^ 2 + if k = idx0 then 2 * χ z ^ 2 else 0 := fun k => by
        rw [hfderiv_mul, re_e_apply]
        by_cases hk : k = idx0
        · simp only [hk, ↓reduceIte, mul_one]
          have hsin2 : Real.sin (N * (z idx0).re) ^ 2 ≤ 1 := by
            have := Real.sin_sq_add_cos_sq (N * (z idx0).re)
            linarith [sq_nonneg (Real.cos (N * (z idx0).re))]
          have hsq : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
            nlinarith [sq_nonneg (a + b)]
          calc (gN z * fderiv ℝ χ z (Cn.e idx0) - χ z * Real.sin (N * (z idx0).re)) ^ 2
              ≤ 2 * (gN z * fderiv ℝ χ z (Cn.e idx0)) ^ 2 +
                  2 * (χ z * Real.sin (N * (z idx0).re)) ^ 2 := hsq _ _
            _ ≤ 8 * fderiv ℝ χ z (Cn.e idx0) ^ 2 + 2 * χ z ^ 2 := by
                rw [mul_pow, mul_pow]
                nlinarith [sq_nonneg (fderiv ℝ χ z (Cn.e idx0)), hgN_sq_bnd z,
                  sq_nonneg (χ z), hsin2]
        · simp only [hk, ↓reduceIte, mul_zero, sub_zero, add_zero, mul_pow]
          nlinarith [sq_nonneg (fderiv ℝ χ z (Cn.e k)), hgN_sq_bnd z]
      calc (∑ k : Fin n,
            (fderiv ℝ (fNFn idx0 χ N) z (Cn.e k) ^ 2 +
              fderiv ℝ (fNFn idx0 χ N) z (Complex.I • Cn.e k) ^ 2))
          ≤ ∑ k : Fin n,
              ((8 * fderiv ℝ χ z (Cn.e k) ^ 2 + if k = idx0 then 2 * χ z ^ 2 else 0) +
                8 * fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2) :=
            Finset.sum_le_sum fun k _ => add_le_add (hE k) (hI k)
        _ = 8 * (∑ k : Fin n,
              (fderiv ℝ χ z (Cn.e k) ^ 2 + fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2)) +
              2 * χ z ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
    have hint_lhs : MeasureTheory.IntegrableOn
        (fun z => ∑ k : Fin n,
          (fderiv ℝ (fNFn idx0 χ N) z (Cn.e k) ^ 2 +
            fderiv ℝ (fNFn idx0 χ N) z (Complex.I • Cn.e k) ^ 2))
        S.Ω MeasureTheory.volume := by
      refine MeasureTheory.integrable_finsetSum Finset.univ fun k _ => ?_
      have hcont : Continuous fun z =>
          fderiv ℝ (fNFn idx0 χ N) z (Cn.e k) ^ 2 +
            fderiv ℝ (fNFn idx0 χ N) z (Complex.I • Cn.e k) ^ 2 :=
        (((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).add
          (((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
      have hcs : HasCompactSupport fun z =>
          fderiv ℝ (fNFn idx0 χ N) z (Cn.e k) ^ 2 +
            fderiv ℝ (fNFn idx0 χ N) z (Complex.I • Cn.e k) ^ 2 :=
        hf_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => by
          by_contra hnot
          have h01 : fderiv ℝ (fNFn idx0 χ N) z (Cn.e k) = 0 :=
            image_eq_zero_of_notMem_tsupport
              (f := fun w => fderiv ℝ (fNFn idx0 χ N) w (Cn.e k))
              fun hm => hnot (tsupport_fderiv_dir_subset _ (Cn.e k) hm)
          have h02 : fderiv ℝ (fNFn idx0 χ N) z (Complex.I • Cn.e k) = 0 :=
            image_eq_zero_of_notMem_tsupport
              (f := fun w => fderiv ℝ (fNFn idx0 χ N) w (Complex.I • Cn.e k))
              fun hm => hnot (tsupport_fderiv_dir_subset _ (Complex.I • Cn.e k) hm)
          apply hz; simp [h01, h02]) (isClosed_tsupport _))
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    have hint_G0 : MeasureTheory.IntegrableOn
        (fun z => ∑ k : Fin n,
          (fderiv ℝ χ z (Cn.e k) ^ 2 + fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2))
        S.Ω MeasureTheory.volume := by
      refine MeasureTheory.integrable_finsetSum Finset.univ fun k _ => ?_
      have hcont : Continuous fun z =>
          fderiv ℝ χ z (Cn.e k) ^ 2 + fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2 :=
        (((hχ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).add
          (((hχ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
      have hcs : HasCompactSupport fun z =>
          fderiv ℝ χ z (Cn.e k) ^ 2 + fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2 :=
        hχ_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => by
          by_contra hnot
          have h01 : fderiv ℝ χ z (Cn.e k) = 0 :=
            image_eq_zero_of_notMem_tsupport
              (f := fun w => fderiv ℝ χ w (Cn.e k))
              fun hm => hnot (tsupport_fderiv_dir_subset χ (Cn.e k) hm)
          have h02 : fderiv ℝ χ z (Complex.I • Cn.e k) = 0 :=
            image_eq_zero_of_notMem_tsupport
              (f := fun w => fderiv ℝ χ w (Complex.I • Cn.e k))
              fun hm => hnot (tsupport_fderiv_dir_subset χ (Complex.I • Cn.e k) hm)
          apply hz; simp [h01, h02]) (isClosed_tsupport χ))
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    have hint_A : MeasureTheory.IntegrableOn (fun z => χ z ^ 2) S.Ω MeasureTheory.volume :=
      ((hχ_cd.continuous.pow 2).integrable_of_hasCompactSupport hχ_sq_cs).integrableOn
    have hint_rhs : MeasureTheory.IntegrableOn
        (fun z => 8 * (∑ k : Fin n,
          (fderiv ℝ χ z (Cn.e k) ^ 2 + fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2)) + 2 * χ z ^ 2)
        S.Ω MeasureTheory.volume :=
      (hint_G0.const_mul 8).add (hint_A.const_mul 2)
    have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs S.isOpen_Ω.measurableSet
      fun z _ => hpw z
    rw [MeasureTheory.integral_add (hint_G0.const_mul 8) (hint_A.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    dsimp only [G₀, A]
    linarith
  exact ⟨hf_cd, hf_cs, hf_ts, hQ_le, hl2_le⟩

/-- [pde:prop:W5-counterexample] Counterexample on the Euclidean unit ball `Ω = {|z| < 1} ⊂ ℂⁿ` to Catlin's printed Theorem 2.1 without the boundary-neighbourhood `H_q(λ) ≥ 0` positivity hypothesis. -/
theorem counterexampleThm21 {n : ℕ} (S : Setting n)
    (hΩ : S.Ω = Metric.ball (0 : Cn n) 1)
    (hr : ∀ z : Cn n, S.r z = ‖z‖ ^ 2 - 1)
    (hG : ∀ z : Cn n, S.G z = 1)
    {p q : ℕ} (hp : p ≤ n) (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : Set (Cn n)} (hV_open : IsOpen V) (hV_nonempty : (V ∩ S.Ω).Nonempty)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ (lam : Cn n → ℝ) (u : PQForm n p q),
      ContDiff ℝ ∞ lam ∧
      (∀ z : Cn n, |lam z| ≤ 1 / 2) ∧
      u ∈ Dpq S V p q ∧
      SupportedInClosure S.Ω (V ∩ S.Ω) u ∧
      C₁ * Q S u + C₂ * S.l2NormSq u < ∫ z in S.Ω, S.HqForm lam u z ∂S.dVg ∧
      ∀ L : Fin n → VField n,
        C₁ * Q S u + C₂ * S.l2NormSq u <
          (∫ z in S.Ω, S.HqForm lam u z ∂S.dVg) +
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
              S.scalarNormSq ((L j).applyBar (formFrameCoeffIJ L u I J)) := by
  have _ := hΩ
  have _ := hr
  let idx0 : Fin n := ⟨0, Nat.lt_of_lt_of_le hq_pos hq_le⟩
  let I₀ : MultiIdx n p := firstIdx hp
  let J₀ : MultiIdx n q := firstIdx hq_le
  have hidx0 : idx0 ∈ J₀.1 := by
    simp only [J₀, firstIdx, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨⟨0, hq_pos⟩, ?_⟩
    rfl
  -- Step 1: Euclidean metric `G = I` gives `dV_g = dλ`, `orthoInner`, and coordinate `H_q`.
  have step1 :
      S.dVg = MeasureTheory.volume ∧
      (∀ z (f h : FormFiber n p q), S.fiberInner z f h = orthoInner f h) ∧
      (∀ z (f : FormFiber n p q), S.fiberNormSq z f = ‖f‖ ^ 2) ∧
      (∀ (lam : Cn n → ℝ) (u : PQForm n p q) (z : Cn n),
        S.HqForm lam u z = HqOfMatrix (leviMatrixAt lam Cn.e z) (u z)) ∧
      (∀ (lam : Cn n → ℝ) (z : Cn n) (j k : Fin n),
        leviMatrixAt lam Cn.e z j k = dz j (dzbar k (cplx lam)) z) :=
    ⟨dVg_eq_volume_of_G_eq_one S hG,
      fun z f h => fiberInner_eq_orthoInner_of_G_eq_one S hG z f h,
      fun z f => fiberNormSq_eq_norm_sq_of_G_eq_one S hG z f,
      fun lam u z => hqForm_eq_of_G_eq_one S hG lam u z,
      fun lam z j k => leviMatrixAt_coord lam z j k⟩
  -- Step 2: Compactly supported `C^∞` forms in `V ∩ Ω` lie in `𝒟^{p,q}(V)` with explicit `ϑ u`.
  have step2 :
      ∀ u : PQForm n p q, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ V ∩ S.Ω →
        ∃ w : PQForm n p (q - 1),
          IsFormalAdjoint S u w ∧
          (∀ I K z, PQForm.coeff w I K z =
            (-koszulSign p) * ∑ k : Fin n, dz k (PQForm.prependBar u I k K) z) ∧
          (∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v →
            S.l2Inner u (dbarPred S v) = S.l2Inner w v) :=
    fun u hu_cd hu_cs hu_ts => step2_compact_ibp S hG hq_pos hq_le u hu_cd hu_cs hu_ts
  -- Step 3: For `u = f dz_{I₀} ∧ dz̄_{J₀}`, compute `‖u‖²` and `Q(u, u) = 1/4 ‖∇f‖²`.
  have step3 :
      ∀ f : Cn n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ V ∩ S.Ω →
        basisForm I₀ J₀ f ∈ Dpq S V p q ∧
        SupportedInClosure S.Ω (V ∩ S.Ω) (basisForm I₀ J₀ f) ∧
        S.l2NormSq (basisForm I₀ J₀ f) = ∫ z in S.Ω, f z ^ 2 ∧
        Q S (basisForm I₀ J₀ f) = (1 / 4 : ℝ) *
          ∫ z in S.Ω, ∑ k : Fin n,
            (fderiv ℝ f z (Cn.e k) ^ 2 + fderiv ℝ f z (Complex.I • Cn.e k) ^ 2) :=
    fun f hf_cd hf_cs hf_ts => step3_basisForm S hG hq_pos hq_le I₀ J₀ f hf_cd hf_cs hf_ts
  -- Step 4: Fix `χ ∈ C_c^∞(V ∩ Ω; ℝ)` with `A = ∫ χ² > 0` and define `λ_N, f_N, u_N`.
  have step4 :
      ∃ χ : Cn n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∩ S.Ω ∧
        (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ 0 < ∫ z in S.Ω, χ z ^ 2 :=
    step4_cutoff S hV_open hV_nonempty
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, _, hA_pos⟩ := step4
  let A : ℝ := ∫ z in S.Ω, χ z ^ 2
  let A₂ : ℝ := ∫ z in S.Ω,
    |fderiv ℝ (fun y => fderiv ℝ (fun w => χ w ^ 2) y (Cn.e idx0)) z (Cn.e idx0)|
  let G₀ : ℝ := ∫ z in S.Ω, ∑ k : Fin n,
    (fderiv ℝ χ z (Cn.e k) ^ 2 + fderiv ℝ χ z (Complex.I • Cn.e k) ^ 2)
  -- Step 5: Compute `H_q(λ_N)(u_N) = (N²/8 cos(N x₁)) |f_N|²`.
  have step5 :
      ∀ N : ℝ, ∀ z : Cn n,
        S.HqForm (lamFn idx0 N) (basisForm I₀ J₀ (fNFn idx0 χ N)) z =
          (N ^ 2 / 8 * Real.cos (N * (z idx0).re)) * fNFn idx0 χ N z ^ 2 :=
    fun N z => step5_hqForm S hG hq_pos I₀ J₀ idx0 hidx0 χ N z
  -- Step 6: Expand `∫ H_q(λ_N)(u_N)` in terms of `a_m = ∫ χ² cos(m N x₁)`.
  have step6 :
      ∀ N : ℝ, 1 ≤ N →
        let a : ℕ → ℝ := fun m => ∫ z in S.Ω, χ z ^ 2 * Real.cos ((m : ℝ) * N * (z idx0).re)
        ∫ z in S.Ω, S.HqForm (lamFn idx0 N) (basisForm I₀ J₀ (fNFn idx0 χ N)) z ∂S.dVg =
          N ^ 2 / 8 * a 1 + N / 8 * (A + a 2) +
            1 / 8 * ∫ z in S.Ω, χ z ^ 2 * Real.cos (N * (z idx0).re) ^ 3 :=
    fun N hN => step6_expand S hG hq_pos I₀ J₀ idx0 hidx0 χ hχ_cd hχ_cs hN
  -- Step 7: Two integrations by parts in `x₁` give `∫ H_q(λ_N)(u_N) ≥ N/8 A - 1/4 (A₂ + A)`.
  have step7 :
      ∀ N : ℝ, 1 ≤ N →
        N / 8 * A - 1 / 4 * (A₂ + A) ≤
          ∫ z in S.Ω, S.HqForm (lamFn idx0 N) (basisForm I₀ J₀ (fNFn idx0 χ N)) z ∂S.dVg :=
    fun N hN => step7_lower S hG hq_pos I₀ J₀ idx0 hidx0 χ hχ_cd hχ_cs
      (hχ_ts.trans Set.inter_subset_right) hN
  -- Step 8: Upper bounds `Q(u_N, u_N) ≤ 2 G₀ + 1/2 A` and `‖u_N‖² ≤ 4 A`.
  have step8 :
      ∀ N : ℝ, 1 ≤ N →
        Q S (basisForm I₀ J₀ (fNFn idx0 χ N)) ≤ 2 * G₀ + 1 / 2 * A ∧
        S.l2NormSq (basisForm I₀ J₀ (fNFn idx0 χ N)) ≤ 4 * A :=
    fun N hN =>
      let ⟨_, _, _, hQ, hl2⟩ :=
        step8_upper S hG hq_pos hq_le I₀ J₀ idx0 χ hχ_cd hχ_cs hχ_ts hN
      ⟨hQ, hl2⟩
  -- Step 9: Choose `N` large enough and conclude all required properties.
  have step9 :
      ∃ N : ℝ, 1 ≤ N ∧
        ContDiff ℝ ∞ (lamFn idx0 N) ∧
        (∀ z : Cn n, |lamFn idx0 N z| ≤ 1 / 2) ∧
        ContDiff ℝ ∞ (fNFn idx0 χ N) ∧
        HasCompactSupport (fNFn idx0 χ N) ∧
        tsupport (fNFn idx0 χ N) ⊆ V ∩ S.Ω ∧
        C₁ * Q S (basisForm I₀ J₀ (fNFn idx0 χ N)) +
          C₂ * S.l2NormSq (basisForm I₀ J₀ (fNFn idx0 χ N)) <
          ∫ z in S.Ω, S.HqForm (lamFn idx0 N) (basisForm I₀ J₀ (fNFn idx0 χ N)) z ∂S.dVg := by
    have hA2_nn : 0 ≤ A₂ := MeasureTheory.integral_nonneg fun z => abs_nonneg _
    have hG0_nn : 0 ≤ G₀ := MeasureTheory.integral_nonneg fun z =>
      Finset.sum_nonneg fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    let B : ℝ := C₁ * (2 * G₀ + 1 / 2 * A) + C₂ * (4 * A) + 1 / 4 * (A₂ + A)
    have hB_nn : 0 ≤ B := by positivity
    let N : ℝ := 1 + (8 / A) * B
    have hN : 1 ≤ N := by
      have hdiv : 0 ≤ 8 / A * B := by positivity
      linarith
    obtain ⟨hf_cd, hf_cs, hf_ts, hQ_le, hl2_le⟩ :=
      step8_upper S hG hq_pos hq_le I₀ J₀ idx0 χ hχ_cd hχ_cs hχ_ts hN
    have hlam_cd : ContDiff ℝ ∞ (lamFn idx0 N) :=
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul
        ((Complex.reCLM.comp ((EuclideanSpace.proj idx0 : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff)))
    have hlam_bnd : ∀ z : Cn n, |lamFn idx0 N z| ≤ 1 / 2 := fun z => by
      simp only [lamFn, abs_mul, abs_neg]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
    have hlow := step7 N hN
    have hNA : N / 8 * A - 1 / 4 * (A₂ + A) =
        A / 8 + (C₁ * (2 * G₀ + 1 / 2 * A) + C₂ * (4 * A)) := by
      have hA_ne : A ≠ 0 := hA_pos.ne'
      simp only [N, B]
      field_simp
      ring
    have hstrict : C₁ * Q S (basisForm I₀ J₀ (fNFn idx0 χ N)) +
        C₂ * S.l2NormSq (basisForm I₀ J₀ (fNFn idx0 χ N)) <
        ∫ z in S.Ω, S.HqForm (lamFn idx0 N) (basisForm I₀ J₀ (fNFn idx0 χ N)) z ∂S.dVg := by
      have h1 : C₁ * Q S (basisForm I₀ J₀ (fNFn idx0 χ N)) ≤ C₁ * (2 * G₀ + 1 / 2 * A) :=
        mul_le_mul_of_nonneg_left hQ_le hC₁.le
      have h2 : C₂ * S.l2NormSq (basisForm I₀ J₀ (fNFn idx0 χ N)) ≤ C₂ * (4 * A) :=
        mul_le_mul_of_nonneg_left hl2_le hC₂.le
      linarith
    exact ⟨N, hN, hlam_cd, hlam_bnd, hf_cd, hf_cs, hf_ts, hstrict⟩
  obtain ⟨N, -, hlam_cd, hlam_bnd, hf_cd, hf_cs, hf_ts, hlt⟩ := step9
  obtain ⟨hu_Dpq, hu_supp, -, -⟩ := step3 (fNFn idx0 χ N) hf_cd hf_cs hf_ts
  refine ⟨lamFn idx0 N, basisForm I₀ J₀ (fNFn idx0 χ N),
    hlam_cd, hlam_bnd, hu_Dpq, hu_supp, hlt, fun L => ?_⟩
  have hB : 0 ≤ ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
      S.scalarNormSq ((L j).applyBar (formFrameCoeffIJ L (basisForm I₀ J₀ (fNFn idx0 χ N)) I J)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  exact lt_add_of_lt_of_nonneg hlt hB

end Catlin.C87
