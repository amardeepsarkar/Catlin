import Catlin.C87.W5a.SubellipticEstimate
import Catlin.C83.W9a.Subelliptic
import Catlin.C83.W9a.SmoothExtension
import Catlin.C87.W5b.DpqChar
import Catlin.C87.W5a.FormalAdjointUnique
import Catlin.Cited.SmoothUrysohn
import Catlin.Cited.W9Elliptic
import Catlin.Cited.Friedrichs

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C83.W9

open scoped ContDiff ComplexConjugate

private lemma isDefiningOn_of_boundaryChart {n : ℕ} (S87 : C87.Setting n) {z₀ : Cn n}
    (chart : C87.BoundaryChart S87 z₀) :
    IsDefiningOn S87.Ω chart.W S87.r where
  isOpen := chart.isOpen_W
  smooth := S87.isDef.smooth.contDiffOn
  dr_ne := fun z hz h0 => by
    have hpos := chart.adapted.normal_pos z hz
    have hcplx : fderiv ℝ (cplx S87.r) z = 0 := by
      have hcomp : cplx S87.r = (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ S87.r := rfl
      rw [hcomp]
      have hd : HasFDerivAt S87.r (fderiv ℝ S87.r z) z :=
        (S87.isDef.smooth.differentiable (by simp) z).hasFDerivAt
      rw [(Complex.ofRealCLM.hasFDerivAt.comp z hd).fderiv, h0]
      simp
    have hdz0 : ∀ a : Fin n, dz a (cplx S87.r) z = 0 := fun a => by
      simp [dz, dzDir, hcplx]
    have happ0 : (chart.L S87.normalIdx).apply (cplx S87.r) z = 0 := by
      simp [VField.apply_def, hdz0]
    rw [happ0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  mem_iff := fun z _ => S87.isDef.mem_iff z

private lemma smoothOnClosureW9_comp_clm {n : ℕ} {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (T : F₁ →L[ℝ] F₂) {f : Cn n → F₁}
    (hf : SmoothOnClosureW9 Ω f) :
    SmoothOnClosureW9 Ω (fun z => T (f z)) := by
  intro k
  obtain ⟨hcd, hcont, hder⟩ := hf k
  refine ⟨T.contDiff.comp_contDiffOn hcd, T.continuous.comp_continuousOn hcont, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
  let compL := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => Cn n) F₁ F₂ T
  refine ⟨fun z => compL (Dm z), compL.continuous.comp_continuousOn hDm_cont, fun z hz => ?_⟩
  have hcd_at : ContDiffAt ℝ k f z :=
    hcd.contDiffAt ((isOpen_univ.inter hΩ).mem_nhds hz)
  have hf_eq : (fun w => T (f w)) = T ∘ f := rfl
  rw [hf_eq, ContinuousLinearMap.iteratedFDeriv_comp_left T hcd_at (by exact_mod_cast hmk)]
  dsimp only
  rw [hDm_eq z hz]
  rfl

private lemma smoothOnClosure_of_smoothOnClosureW9 {n p q : ℕ} (S87 : C87.Setting n) {z₀ : Cn n}
    (chart : C87.BoundaryChart S87 z₀) {ϕ : PQForm n p q}
    (hsm : SmoothOnClosureW9 S87.Ω ϕ)
    (hsupp : VanishesOutsideCompactInClosure S87.Ω chart.V ϕ) :
    C87.SmoothOnClosure S87.Ω ϕ := by
  classical
  have hex : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ∃ G_IJ : Cn n → ℂ, ContDiff ℝ ∞ G_IJ ∧ Set.EqOn G_IJ (PQForm.coeff ϕ I J) (closure S87.Ω) := by
    intro I J
    let T : FormFiber n p q →L[ℝ] ℂ :=
      (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ
    have hsm_IJ : SmoothOnClosureW9 S87.Ω (PQForm.coeff ϕ I J) :=
      smoothOnClosureW9_comp_clm S87.isOpen_Ω T hsm
    have hsupp_IJ : VanishesOutsideCompactInClosure S87.Ω chart.V (PQForm.coeff ϕ I J) := by
      obtain ⟨K, hKc, hKsub, hvan⟩ := hsupp
      refine ⟨K, hKc, hKsub, fun z hzcl hzK => ?_⟩
      change FormFiber.coeff (ϕ z) I J = 0
      rw [hvan z hzcl hzK, FormFiber.coeff_zero]
    exact (smoothExtension S87 chart (PQForm.coeff ϕ I J) hsm_IJ hsupp_IJ).1
  let G : PQForm n p q := PQForm.ofCoeff fun I J => (hex I J).choose
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
    intro I J
    rw [contDiffOn_univ]
    exact (hex I J).choose_spec.1
  have hG_eq : Set.EqOn G ϕ (closure S87.Ω) := by
    intro z hzcl
    apply FormFiber.ext
    intro I J
    change (hex I J).choose z = PQForm.coeff ϕ I J z
    exact (hex I J).choose_spec.2 hzcl
  exact (C87.SmoothOnClosure.of_contDiff S87.Ω hG_cd).congr fun z hz => hG_eq hz.2

private lemma contDiffOn_det_submatrix {n r : ℕ} {U : Set (Cn n)}
    {A : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => A z j k) U)
    (α β : Fin r → Fin n) :
    ContDiffOn ℝ ∞ (fun z => ((A z).submatrix α β).det) U := by
  have heq : (fun z => ((A z).submatrix α β).det) =
      fun z => ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin r, A z (α (σ c)) (β c) := by
    funext z
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => hA (α (σ c)) (β c))

private lemma contDiffOn_exteriorMap {n p q : ℕ} {U : Set (Cn n)}
    {A B : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => A z j k) U)
    (hB : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => B z j k) U)
    {g : PQForm n p q} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => C87.exteriorMap (A z) (B z) (g z)) U := by
  rw [PQForm.contDiffOn_iff_coeff] at hg ⊢
  intro I J
  have heq : PQForm.coeff (fun z => C87.exteriorMap (A z) (B z) (g z)) I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        ((A z).submatrix I'.toTuple I.toTuple).det *
          ((B z).submatrix J'.toTuple J.toTuple).det *
          PQForm.coeff g I' J' z := by
    funext z
    change FormFiber.coeff (C87.exteriorMap (A z) (B z) (g z)) I J = _
    dsimp only [C87.exteriorMap]
    rw [FormFiber.coeff_ofCoeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
    change PQForm.coeff g I' J' z *
        ((A z).submatrix I'.toTuple I.toTuple).det *
        ((B z).submatrix J'.toTuple J.toTuple).det = _
    ring
  rw [heq]
  refine ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ => ?_
  exact ((contDiffOn_det_submatrix hA I'.toTuple I.toTuple).mul
    (contDiffOn_det_submatrix hB J'.toTuple J.toTuple)).mul (hg I' J')

private lemma cutoff_contDiff_eqOn {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set (Cn n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {g : Cn n → E} (hg : ContDiffOn ℝ ∞ g U) :
    ∃ g₀ : Cn n → E, ContDiff ℝ ∞ g₀ ∧ HasCompactSupport g₀ ∧ tsupport g₀ ⊆ U ∧
      (∀ z ∈ K, g₀ z = g z) ∧ (∀ z, g z = 0 → g₀ z = 0) := by
  classical
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, -, _, _, hKV, hχ_one⟩ := Catlin.Cited.smoothUrysohn_cn hK hU hKU
  let g₀ : Cn n → E := fun z => if z ∈ U then χ z • g z else 0
  have hg₀_cd : ContDiff ℝ ∞ g₀ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · have hev : g₀ =ᶠ[nhds z] fun y => χ y • g y := by
        filter_upwards [hU.mem_nhds hz] with y hy
        dsimp only [g₀]
        simp [hy]
      exact (hχ_cd.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hz))).congr_of_eventuallyEq hev
    · have hz_ts : z ∉ tsupport χ := fun hm => hz (hχ_ts hm)
      have hev : g₀ =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz_ts] with y hy
        have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        dsimp only [g₀]
        split_ifs <;> simp [hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hsupp_sub : Function.support g₀ ⊆ tsupport χ := by
    intro z hz
    by_contra hnot
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hz
    dsimp only [g₀]
    split_ifs <;> simp [hχ0]
  have hg₀_cs : HasCompactSupport g₀ :=
    hχ_cs.isCompact.of_isClosed_subset isClosed_closure (closure_minimal hsupp_sub (isClosed_tsupport χ))
  have hg₀_ts : tsupport g₀ ⊆ U :=
    (closure_minimal hsupp_sub (isClosed_tsupport χ)).trans hχ_ts
  refine ⟨g₀, hg₀_cd, hg₀_cs, hg₀_ts, fun z hz => ?_, fun z hgz => ?_⟩
  · dsimp only [g₀]
    rw [ite_eq_left_iff.mpr fun hn => absurd (hKU hz) hn, hχ_one z (hKV hz), one_smul]
  · dsimp only [g₀]
    split_ifs <;> simp [hgz]

private lemma orthoInner_smul_right_real {n p q : ℕ} (f h : FormFiber n p q) (c : ℝ) :
    C87.orthoInner f ((c : ℂ) • h) = (c : ℂ) * C87.orthoInner f h := by
  unfold C87.orthoInner
  simp only [FormFiber.coeff_smul, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring

private lemma metricSharp_smul {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (h : FormFiber n p q) :
    metricSharp G (c • h) = c • metricSharp G h := by
  apply FormFiber.ext
  intro I J
  simp only [metricSharp, C87.exteriorMap, FormFiber.coeff_smul, FormFiber.coeff_ofCoeff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

private lemma isFormalAdjoint_vartheta_of_smoothOnClosure {n p q : ℕ} (S87 : C87.Setting n)
    (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
    (z₀ : Cn n) (hz₀ : z₀ ∈ frontier S87.Ω)
    (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
    (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω)
    (hq1 : 1 ≤ q) (hqn : q ≤ n) {u : PQForm n p q}
    (hu : C87.SmoothOnClosure S87.Ω u) :
    let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
    C87.IsFormalAdjoint S87 u (S.vartheta u) := by
  classical
  dsimp only
  let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq1)
  obtain ⟨U', g_u, hU', hsub_u, hg_u, heq_u⟩ := C87.smoothOnClosure_iff.mp hu
  let U₀ : Set (Cn n) := U' ∩ S87.Nhd
  have hU₀ : IsOpen U₀ := hU'.inter S87.isOpen_Nhd
  have hsub₀ : closure S87.Ω ⊆ U₀ := Set.subset_inter hsub_u S87.closure_sub
  have hκ_cd : ContDiffOn ℝ ∞ S.kappa U₀ := S.contDiffOn_kappa.mono Set.inter_subset_right
  have hκ_c_cd : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) U₀ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hκ_cd
  have hκ_inv_cd : ContDiffOn ℝ ∞ (fun z => ((S.kappa z)⁻¹ : ℂ)) U₀ := by
    have h1 := Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hκ_cd.inv fun z hz => (S.kappa_pos hz.2).ne')
    refine h1.congr fun z _ => ?_
    simp [Complex.ofReal_inv]
  let tildeH_g : PQForm n p (s + 1) := fun z => (S.kappa z : ℂ) • metricSharp (S.G z) (g_u z)
  let tildeH_u : PQForm n p (s + 1) := fun z => (S.kappa z : ℂ) • metricSharp (S.G z) (u z)
  have htildeH_g_cd : ContDiffOn ℝ ∞ tildeH_g U₀ := by
    have hsharp : ContDiffOn ℝ ∞ (fun z => metricSharp (S.G z) (g_u z)) U₀ :=
      contDiffOn_exteriorMap
        (fun j k => (S.contDiffOn_inv_G k j).mono Set.inter_subset_right)
        (fun j k => (S.contDiffOn_inv_G j k).mono Set.inter_subset_right)
        (hg_u.mono Set.inter_subset_left)
    exact hκ_c_cd.smul hsharp
  have htildeH_eq : Set.EqOn tildeH_g tildeH_u (closure S87.Ω) := fun z hz => by
    simp only [tildeH_g, tildeH_u, heq_u hz]
  have hprepend_cd : ∀ (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n s),
      ContDiffOn ℝ ∞ (PQForm.prependBar tildeH_g I k K) U₀ := by
    intro I k K
    by_cases hk : k ∈ K.1
    · have h0 : PQForm.prependBar tildeH_g I k K = fun _ => 0 := by
        funext w
        simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
      rw [h0]
      exact contDiffOn_const
    · have h1 : PQForm.prependBar tildeH_g I k K =
          fun w => wedgeSign K.1 k * PQForm.coeff tildeH_g I (MultiIdx.insert k K hk) w := by
        funext w
        simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
        rw [formCoeffExt_of_notMem _ hk]
        rfl
      rw [h1]
      exact contDiffOn_const.mul ((PQForm.contDiffOn_iff_coeff tildeH_g U₀).mp htildeH_g_cd I _)
  let w_g : PQForm n p s := fun z =>
    ((S.kappa z)⁻¹ : ℂ) •
      metricFlat (S.G z)
        (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tildeH_g I k K) z)
  have hw_g_cd : ContDiffOn ℝ ∞ w_g U₀ := by
    let inner_g : PQForm n p s := PQForm.ofCoeff fun I K z =>
      -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tildeH_g I k K) z
    have hinner_cd : ContDiffOn ℝ ∞ inner_g U₀ := by
      rw [PQForm.contDiffOn_iff_coeff]
      intro I K
      exact contDiffOn_const.mul (ContDiffOn.sum fun k _ => (hprepend_cd I k K).dz hU₀ k)
    have hflat : ContDiffOn ℝ ∞ (fun z => metricFlat (S.G z) (inner_g z)) U₀ :=
      contDiffOn_exteriorMap
        (fun j k => (S.smooth_G k j).mono Set.inter_subset_right)
        (fun j k => (S.smooth_G j k).mono Set.inter_subset_right)
        hinner_cd
    exact hκ_inv_cd.smul hflat
  have hw_eq : Set.EqOn w_g (S.vartheta u) (closure S87.Ω) := by
    intro z hzcl
    have hzU₀ : z ∈ U₀ := hsub₀ hzcl
    change ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) (FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tildeH_g I k K) z) =
      ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) (FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH_u I k K) z)
    congr 2
    apply FormFiber.ext
    intro I K
    simp only [FormFiber.coeff_ofCoeff]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpeq : Set.EqOn (PQForm.prependBar tildeH_g I k K) (PQForm.prependBar tildeH_u I k K)
        (U₀ ∩ closure S.Ω) := fun w hw => by
      change FormFiber.prependBar (tildeH_g w) I k K = FormFiber.prependBar (tildeH_u w) I k K
      rw [htildeH_eq hw.2]
    have hfl := fderivLim_eq_of_ext S.isOpen_Ω hU₀
      ((hprepend_cd I k K).of_le (by simp)) hpeq hzU₀ hzcl
    simp only [dzLim, dz, dzDir, hfl]
  have hw_ck0 : C87.CkOnClosure 0 S87.Ω (S.vartheta u) :=
    ⟨U₀, w_g, hU₀, (Set.inter_subset_right).trans hsub₀, hw_g_cd.of_le (by simp),
      fun z hz => hw_eq hz.2⟩
  refine ⟨hq1, hqn, hu.ckOnClosure 1, hw_ck0, fun v hv_sm hv_supp => ?_⟩
  obtain ⟨Uv, gv, hUv, hsub_v, hgv, heq_v⟩ := C87.smoothOnClosure_iff.mp hv_sm
  let Kv := C87.supportInClosure S87.Ω v
  have hKv_cpt : IsCompact Kv := C87.isCompact_supportInClosure S87.isBounded_Ω v
  have hKv_sub : Kv ⊆ S87.Ω ∩ Uv := fun z hz => ⟨hv_supp hz, hsub_v (subset_closure (hv_supp hz))⟩
  obtain ⟨v₀, hv₀_cd, hv₀_cs, hv₀_ts, hv₀_eq_gv, hv₀_zero⟩ :=
    cutoff_contDiff_eqOn hKv_cpt (S87.isOpen_Ω.inter hUv) hKv_sub (hgv.mono Set.inter_subset_right)
  have hv₀_eq_v : Set.EqOn v₀ v (closure S87.Ω) := by
    intro z hzcl
    by_cases hzK : z ∈ Kv
    · rw [hv₀_eq_gv z hzK, heq_v hzcl]
    · have hv0 : v z = 0 := C87.eq_zero_of_notMem_supportInClosure hzcl hzK
      have hgv0 : gv z = 0 := by rw [heq_v hzcl, hv0]
      rw [hv₀_zero z hgv0, hv0]
  obtain ⟨H₀, hH₀_cd, hH₀_cs, _, hH₀_eq_g, _⟩ :=
    cutoff_contDiff_eqOn S.isCompact_closure hU₀ hsub₀ htildeH_g_cd
  have hH₀_eq_u : Set.EqOn H₀ tildeH_u (closure S87.Ω) := fun z hzcl =>
    (hH₀_eq_g z hzcl).trans (htildeH_eq hzcl)
  have hdbar_eq : ∀ z ∈ S87.Ω, C87.dbar S87 v z = C87.dbarCoord v₀ z := by
    intro z hz
    rw [C87.dbar_eq_dbarCoord_of_mem_open S87 v hz]
    apply FormFiber.ext
    intro I J
    simp only [FormFiber.coeff, C87.dbarCoord, PQForm.ofCoeff]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hev : PQForm.coeff v I (MultiIdx.erase J k.1 k.2) =ᶠ[nhds z]
        PQForm.coeff v₀ I (MultiIdx.erase J k.1 k.2) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨S87.Ω, S87.isOpen_Ω.mem_nhds hz, fun w hw => ?_⟩
      change FormFiber.coeff (v w) I _ = FormFiber.coeff (v₀ w) I _
      rw [hv₀_eq_v (subset_closure hw)]
    rw [dzbar_congr_of_eventuallyEq hev k.1]
  have hLHS_out : ∀ z, z ∉ S87.Ω → C87.orthoInner (C87.dbarCoord v₀ z) (H₀ z) = 0 := by
    intro z hz
    have hz_nts : z ∉ tsupport v₀ := fun hm => hz (hv₀_ts hm).1
    have hv₀_loc : v₀ =ᶠ[nhds z] 0 := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      exact ⟨(tsupport v₀)ᶜ, (isClosed_tsupport v₀).isOpen_compl.mem_nhds hz_nts,
        fun w hw => image_eq_zero_of_notMem_tsupport hw⟩
    have hdb0 : C87.dbarCoord v₀ z = 0 := by
      apply FormFiber.ext
      intro I J
      change koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v₀ I (MultiIdx.erase J k.1 k.2)) z = 0
      have hsum0 : ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v₀ I (MultiIdx.erase J k.1 k.2)) z = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hce : PQForm.coeff v₀ I (MultiIdx.erase J k.1 k.2) =ᶠ[nhds z] fun _ => 0 := by
          filter_upwards [hv₀_loc] with w hw
          change FormFiber.coeff (v₀ w) I _ = 0
          simp [hw]
        rw [dzbar_congr_of_eventuallyEq hce k.1, dzbar_const, mul_zero]
      rw [hsum0, mul_zero]
    rw [hdb0]
    simp [C87.orthoInner]
  have hRHS_out : ∀ z, z ∉ S87.Ω →
      C87.orthoInner (v₀ z) (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z) = 0 := by
    intro z hz
    have hz_nts : z ∉ tsupport v₀ := fun hm => hz (hv₀_ts hm).1
    have hv₀0 : v₀ z = 0 := image_eq_zero_of_notMem_tsupport hz_nts
    rw [hv₀0]
    simp [C87.orthoInner]
  have hLHS_in : ∀ z ∈ S87.Ω,
      (S.kappa z : ℂ) * S.fiberInner z (C87.dbar S87 v z) (u z) =
        C87.orthoInner (C87.dbarCoord v₀ z) (H₀ z) := by
    intro z hz
    rw [hdbar_eq z hz]
    unfold Setting.fiberInner
    rw [fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (S.sub_Nhd hz)),
      ← orthoInner_smul_right_real, hH₀_eq_u (subset_closure hz)]
  have hRHS_in : ∀ z ∈ S87.Ω,
      (S.kappa z : ℂ) * S.fiberInner z (v z) (S.vartheta u z) =
        C87.orthoInner (v₀ z) (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z) := by
    intro z hz
    have hvt_eq : S.vartheta u z =
        ((S.kappa z)⁻¹ : ℂ) •
          metricFlat (S.G z) (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z) := by
      change ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH_u I k K) z) =
        ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar H₀ I k K) z)
      congr 2
      apply FormFiber.ext
      intro I K
      simp only [FormFiber.coeff_ofCoeff]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dzLim_eq_of_mem_open S.isOpen_Ω k _ hz]
      have hev : PQForm.prependBar tildeH_u I k K =ᶠ[nhds z] PQForm.prependBar H₀ I k K := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨S87.Ω, S87.isOpen_Ω.mem_nhds hz, fun w hw => ?_⟩
        change FormFiber.prependBar (tildeH_u w) I k K = FormFiber.prependBar (H₀ w) I k K
        rw [hH₀_eq_u (subset_closure hw)]
      rw [dz_congr_of_eventuallyEq hev k]
    rw [hvt_eq, ← hv₀_eq_v (subset_closure hz)]
    unfold Setting.fiberInner
    rw [fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (S.sub_Nhd hz)),
      metricSharp_smul, metricSharp_metricFlat (S.isUnit_det_G (S.sub_Nhd hz))]
    have hsm : ((S.kappa z)⁻¹ : ℂ) •
        Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z =
        (((S.kappa z)⁻¹ : ℝ) : ℂ) •
          Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z := by
      simp [Complex.ofReal_inv]
    rw [hsm, orthoInner_smul_right_real, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (S.kappa_pos (S.sub_Nhd hz)).ne', Complex.ofReal_one, one_mul]
  have hS_l2_LHS : S.l2Inner (C87.dbar S87 v) u =
      ∫ z, C87.orthoInner (C87.dbarCoord v₀ z) (H₀ z) := by
    rw [Setting.l2Inner_ofC87]
    unfold C87.Setting.l2Inner
    rw [Catlin.Cited.setIntegral_dVg_eq S87, ← MeasureTheory.integral_const_mul]
    have hcongr : (∫ z in S87.Ω, ((2 : ℝ) ^ n : ℂ) * (S87.kappa z • S87.fiberInner z (C87.dbar S87 v z) (u z))) =
        ∫ z in S87.Ω, C87.orthoInner (C87.dbarCoord v₀ z) (H₀ z) := by
      refine MeasureTheory.setIntegral_congr_fun S87.isOpen_Ω.measurableSet fun z hz => ?_
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact hLHS_in z hz
    rw [hcongr, ← MeasureTheory.integral_indicator S87.isOpen_Ω.measurableSet]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ S87.Ω
    · simp [hz]
    · simp [hz, hLHS_out z hz]
  have hS_l2_RHS : S.l2Inner v (S.vartheta u) =
      ∫ z, C87.orthoInner (v₀ z) (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z) := by
    rw [Setting.l2Inner_ofC87]
    unfold C87.Setting.l2Inner
    rw [Catlin.Cited.setIntegral_dVg_eq S87, ← MeasureTheory.integral_const_mul]
    have hcongr : (∫ z in S87.Ω, ((2 : ℝ) ^ n : ℂ) * (S87.kappa z • S87.fiberInner z (v z) (S.vartheta u z))) =
        ∫ z in S87.Ω, C87.orthoInner (v₀ z) (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z) := by
      refine MeasureTheory.setIntegral_congr_fun S87.isOpen_Ω.measurableSet fun z hz => ?_
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact hRHS_in z hz
    rw [hcongr, ← MeasureTheory.integral_indicator S87.isOpen_Ω.measurableSet]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ S87.Ω
    · simp [hz]
    · simp [hz, hRHS_out z hz]
  have hS_eq : S.l2Inner (C87.dbar S87 v) u = S.l2Inner v (S.vartheta u) := by
    rw [hS_l2_LHS, hS_l2_RHS]
    exact Catlin.Standard.DbarTheory.W9Elliptic.integral_orthoInner_dbarCoord_eq_vartheta0
      hv₀_cd hv₀_cs hH₀_cd hH₀_cs
  have hS_conj : S.l2Inner u (C87.dbar S87 v) = S.l2Inner (S.vartheta u) v := by
    rw [S.l2Inner_symm (C87.dbar S87 v) u, hS_eq, ← S.l2Inner_symm v (S.vartheta u)]
  rw [Setting.l2Inner_ofC87, Setting.l2Inner_ofC87] at hS_conj
  have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  exact mul_left_cancel₀ h2n hS_conj

private lemma classicalEnergy_ofC87 {n p q : ℕ} (S87 : C87.Setting n)
    (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
    (z₀ : Cn n) (hz₀ : z₀ ∈ frontier S87.Ω)
    (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
    (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω)
    (hbideg : ValidBidegree n p q) {u : PQForm n p q}
    (hu : C87.SmoothOnClosure S87.Ω u) :
    let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
    S.classicalEnergy u = (2 : ℝ) ^ n * C87.energyE S87 u := by
  dsimp only
  let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
  have hS_dbar : S.l2NormSq (S.dbar u) = (2 : ℝ) ^ n * S87.l2NormSq (S.dbar u) :=
    Setting.l2NormSq_ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc (S.dbar u)
  have h_dbar_eq : S87.l2NormSq (S.dbar u) = S87.l2NormSq (C87.dbar S87 u) := by
    unfold C87.Setting.l2NormSq
    refine MeasureTheory.setIntegral_congr_fun S87.isOpen_Ω.measurableSet fun z hz => ?_
    rw [S.dbar_eq_dbarCoord_of_mem_open u hz, C87.dbar_eq_dbarCoord_of_mem_open S87 u hz]
  have hdbar : S.l2NormSq (S.dbar u) = (2 : ℝ) ^ n * S87.l2NormSq (C87.dbar S87 u) :=
    hS_dbar.trans (congrArg ((2 : ℝ) ^ n * ·) h_dbar_eq)
  have hfa : C87.IsFormalAdjoint S87 u (S.vartheta u) :=
    isFormalAdjoint_vartheta_of_smoothOnClosure S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
      hbideg.2.1 hbideg.2.2 hu
  have hadj : C87.HasFormalAdjoint S87 u := ⟨S.vartheta u, hfa⟩
  have hfa_eq : Set.EqOn (S.vartheta u) (C87.formalAdjoint S87 u) (closure S87.Ω) :=
    C87.formalAdjointUnique S87 hfa (C87.formalAdjoint_spec hadj)
  have hS_vt : S.l2NormSq (S.vartheta u) = (2 : ℝ) ^ n * S87.l2NormSq (S.vartheta u) :=
    Setting.l2NormSq_ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc (S.vartheta u)
  have h_vt_eq : S87.l2NormSq (S.vartheta u) = S87.l2NormSq (C87.formalAdjoint S87 u) := by
    unfold C87.Setting.l2NormSq
    refine MeasureTheory.setIntegral_congr_fun S87.isOpen_Ω.measurableSet fun z hz => ?_
    rw [hfa_eq (subset_closure hz)]
  have hvartheta : S.l2NormSq (S.vartheta u) = (2 : ℝ) ^ n * S87.l2NormSq (C87.formalAdjoint S87 u) :=
    hS_vt.trans (congrArg ((2 : ℝ) ^ n * ·) h_vt_eq)
  have hl2 : S.l2NormSq u = (2 : ℝ) ^ n * S87.l2NormSq u :=
    Setting.l2NormSq_ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc u
  change S.l2NormSq (S.dbar u) + S.l2NormSq (S.vartheta u) + S.l2NormSq u =
    (2 : ℝ) ^ n * (S87.l2NormSq (C87.dbar S87 u) + S87.l2NormSq (C87.formalAdjoint S87 u) + S87.l2NormSq u)
  rw [hdbar, hvartheta, hl2]
  ring

private lemma dpqW9_iff_dpq_ofBoundaryChart {n p q : ℕ} (S87 : C87.Setting n) {z₀ : Cn n}
    (hz₀ : z₀ ∈ frontier S87.Ω) (hbideg : ValidBidegree n p q)
    (chart : C87.BoundaryChart S87 z₀)
    (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
    (hr : IsDefiningOn S87.Ω chart.W S87.r) (hpsc : IsLeviPseudoconvex S87.Ω)
    (ϕ : PQForm n p q) :
    let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc
    ϕ ∈ DpqW9 S chart.V p q ↔ ϕ ∈ C87.Dpq S87 chart.V p q := by
  dsimp only
  let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc
  let sys := AdmissibleSystem.ofBoundaryChart (S := S) S87 chart rfl rfl
    Set.Subset.rfl (fun _ _ => rfl)
  have hL : ∀ z ∈ chart.W, (fun b => sys.L b z) = fun b => chart.L b z := by
    intro z hz
    have hdet : IsUnit (C87.frameMatrix fun j => chart.L j z).det :=
      (chart.adapted.orthonormal z hz).det_frameMatrix_ne_zero.isUnit
    exact dualFrameAt_dualCoframeAt hdet
  have hcoeff_eq : ∀ z ∈ chart.W, ∀ I J,
      sys.coeffIJ ϕ I J z = C87.formFrameCoeffIJ chart.L ϕ I J z := by
    intro z hz I J
    change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z) (ϕ z)) I J =
      FormFiber.coeff (C87.frameCoeff (fun b => chart.L b z) (ϕ z)) I J
    rw [hL z hz]
  have hst : C87.standingChart S87 chart p q :=
    C87.standingChart.of_bounds chart hbideg.1 hbideg.2.1 hbideg.2.2
  constructor
  · intro hϕ
    have hsys := (mem_DpqW9_iff_sys sys chart.V_sub_W ϕ).mp hϕ
    have hsm_w5 : C87.SmoothOnClosure S87.Ω ϕ :=
      smoothOnClosure_of_smoothOnClosureW9 S87 chart hsys.2.2.1 hsys.2.2.2.1
    have hsupp_w5 : C87.SupportedInClosure S87.Ω chart.V ϕ :=
      (vanishesOutsideCompactInClosure_iff_supportedInClosure S87.isBounded_Ω chart.V ϕ).mp hsys.2.2.2.1
    refine (C87.DpqChar S87 chart hst hsm_w5 hsupp_w5).1.mpr fun I J hmemJ z hz => ?_
    by_cases hzV : z ∈ chart.V
    · rw [← hcoeff_eq z hz.1 I J]
      exact hsys.2.2.2.2 z ⟨hz.2, hzV⟩ I J hmemJ
    · obtain ⟨K, _, hKsub, hvan⟩ := hsys.2.2.2.1
      have hznotK : z ∉ K := fun hzK => hzV (hKsub hzK).1
      have hϕ0 : ϕ z = 0 := hvan z (frontier_subset_closure hz.2) hznotK
      simp [C87.formFrameCoeffIJ, C87.formFrameCoeff, hϕ0]
  · intro hϕ
    have hsm_w5 : C87.SmoothOnClosure S87.Ω ϕ := C87.Dpq.smoothOnClosure hϕ
    have hsupp_w5 : C87.SupportedInClosure S87.Ω chart.V ϕ := C87.Dpq.supportedInClosure hϕ
    have hsm_w9 : SmoothOnClosureW9 S.Ω ϕ :=
      SmoothOnClosureW9.of_c87 S87.isOpen_Ω hsm_w5
    have hsupp_w9 : VanishesOutsideCompactInClosure S.Ω chart.V ϕ :=
      (vanishesOutsideCompactInClosure_iff_supportedInClosure S87.isBounded_Ω chart.V ϕ).mpr hsupp_w5
    have hcondB := (C87.DpqChar S87 chart hst hsm_w5 hsupp_w5).1.mp hϕ
    refine (mem_DpqW9_iff_sys sys chart.V_sub_W ϕ).mpr
      ⟨hbideg.2.1, hbideg.2.2, hsm_w9, hsupp_w9, fun z hz I J hmemJ => ?_⟩
    have hzW : z ∈ chart.W := chart.V_sub_W hz.2
    rw [hcoeff_eq z hzW I J]
    exact hcondB I J hmemJ z ⟨hzW, hz.1⟩

private lemma dpq_iff_dpqW9_toBoundaryChart {n p q : ℕ} (S87 : C87.Setting n) {z₀ : Cn n}
    (hz₀ : z₀ ∈ frontier S87.Ω) (hbideg : ValidBidegree n p q)
    (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
    (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
    (hr_eq : Set.EqOn r S87.r Vr) (hr : IsDefiningOn S87.Ω Vr r)
    (hpsc : IsLeviPseudoconvex S87.Ω)
    (sys' : AdmissibleSystem (Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc))
    {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀V' : z₀ ∈ V')
    (hcomp : IsCompact (closure V')) (hcl : closure V' ⊆ sys'.Uc)
    (u : PQForm n p q) :
    let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
    u ∈ C87.Dpq S87 V' p q ↔ u ∈ DpqW9 S V' p q := by
  dsimp only
  let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
  let chart' : C87.BoundaryChart S87 z₀ :=
    sys'.toBoundaryChart S87 hz₀ rfl rfl
      (fun _ hz => hr_eq (sys'.Uc_sub_Vr hz)) hV' hz₀V' hcomp hcl
  have hst : C87.standingChart S87 chart' p q :=
    C87.standingChart.of_bounds chart' hbideg.1 hbideg.2.1 hbideg.2.2
  have hV'_sub : V' ⊆ sys'.Uc := subset_closure.trans hcl
  constructor
  · intro hu
    have hsm_w5 : C87.SmoothOnClosure S87.Ω u := C87.Dpq.smoothOnClosure hu
    have hsupp_w5 : C87.SupportedInClosure S87.Ω V' u := C87.Dpq.supportedInClosure hu
    have hsm_w9 : SmoothOnClosureW9 S.Ω u :=
      SmoothOnClosureW9.of_c87 S87.isOpen_Ω hsm_w5
    have hsupp_w9 : VanishesOutsideCompactInClosure S.Ω V' u :=
      (vanishesOutsideCompactInClosure_iff_supportedInClosure S87.isBounded_Ω V' u).mpr hsupp_w5
    have hcondB := (C87.DpqChar S87 chart' hst hsm_w5 hsupp_w5).1.mp hu
    refine (mem_DpqW9_iff_sys sys' hV'_sub u).mpr
      ⟨hbideg.2.1, hbideg.2.2, hsm_w9, hsupp_w9, fun z hz I J hmemJ => ?_⟩
    exact hcondB I J hmemJ z ⟨hV'_sub hz.2, hz.1⟩
  · intro hu
    have hu_sys := (mem_DpqW9_iff_sys sys' hV'_sub u).mp hu
    have hsm_w5 : C87.SmoothOnClosure S87.Ω u :=
      smoothOnClosure_of_smoothOnClosureW9 S87 chart' hu_sys.2.2.1 hu_sys.2.2.2.1
    have hsupp_w5 : C87.SupportedInClosure S87.Ω V' u :=
      (vanishesOutsideCompactInClosure_iff_supportedInClosure S87.isBounded_Ω V' u).mp
        hu_sys.2.2.2.1
    refine (C87.DpqChar S87 chart' hst hsm_w5 hsupp_w5).1.mpr fun I J hmemJ z hz => ?_
    by_cases hzV' : z ∈ V'
    · exact hu_sys.2.2.2.2 z ⟨hz.2, hzV'⟩ I J hmemJ
    · obtain ⟨K, _, hKsub, hvan⟩ := hu_sys.2.2.2.1
      have hznotK : z ∉ K := fun hzK => hzV' (hKsub hzK).1
      have hu0 : u z = 0 := hvan z (frontier_subset_closure hz.2) hznotK
      simp [C87.formFrameCoeffIJ, C87.formFrameCoeff, hu0]

private lemma tildeCoeff_restrict_eq {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {Uc' : Set (Cn n)} (hopen : IsOpen Uc') (hz₀ : S.z₀ ∈ Uc') (hsub : Uc' ⊆ sys.Uc)
    {V' : Set (Cn n)} (hV'_sub : V' ⊆ Uc')
    {u : PQForm n p q} (hu_supp : VanishesOutsideCompactInClosure S.Ω V' u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    tildeCoeff (sys.restrict hopen hz₀ hsub) u I J = tildeCoeff sys u I J := by
  classical
  let sys' := sys.restrict hopen hz₀ hsub
  funext y
  change (if y ∈ sys'.Ψ '' sys'.Uc ∧ y.2 ≤ 0 then sys'.coeffIJ u I J (sys'.Ψinv y) else 0) =
    if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then sys.coeffIJ u I J (sys.Ψinv y) else 0
  split_ifs
  · rfl
  · next h1 h2 => exact absurd ⟨Set.image_mono hsub h1.1, h1.2⟩ h2
  · next h1 h2 =>
      obtain ⟨K, _, hKsub, hvan⟩ := hu_supp
      let z := sys.Ψinv y
      have hz_Uc : z ∈ sys.Uc := sys.mapsTo_Ψinv h2.1
      have hΨz : sys.Ψ z = y := sys.right_inv h2.1
      have hz_not_Uc' : z ∉ Uc' := fun hzUc' => h1 ⟨⟨z, hzUc', hΨz⟩, h2.2⟩
      have hz_not_V' : z ∉ V' := fun hzV' => hz_not_Uc' (hV'_sub hzV')
      have hz_not_K : z ∉ K := fun hzK => hz_not_V' (hKsub hzK).1
      have hz_cl : z ∈ closure S.Ω := by
        refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hz_Uc)).mpr ?_
        rw [← sys.last_eq_r z hz_Uc, hΨz]
        exact h2.2
      have hu0 : u z = 0 := hvan z hz_cl hz_not_K
      change 0 = FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) (u z)) I J
      rw [hu0, C87.frameCoeff_zero, FormFiber.coeff_zero]
  · rfl

private lemma tangentialNormSq_ofBoundaryChart_ofC87 {n p q : ℕ} (S87 : C87.Setting n) {z₀ : Cn n}
    (hz₀ : z₀ ∈ frontier S87.Ω) (chart : C87.BoundaryChart S87 z₀)
    (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
    (hr : IsDefiningOn S87.Ω chart.W S87.r) (hpsc : IsLeviPseudoconvex S87.Ω)
    (ε : ℝ) (ϕ : PQForm n p q) :
    let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc
    let sys := AdmissibleSystem.ofBoundaryChart (S := S) S87 chart rfl rfl
      Set.Subset.rfl (fun _ _ => rfl)
    tangentialNormSq sys ε ϕ = C87.tangentialSobolev chart ε ϕ :=
  tangentialNormSq_ofBoundaryChart_eq
    (S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc)
    S87 chart rfl rfl Set.Subset.rfl (fun _ _ => rfl) ε ϕ

/-- [c83:aux:W9-def-equiv] Equivalence between Chapter W5's subelliptic estimate in an admissible boundary chart `(W, V, Φ, L)` with constant `C` and Chapter W9's subelliptic estimate in an admissible system `(U_c, Ψ, ω)` with constant `C_sub = 2^{-n} C` (and converse constant `C = 2^n C_sub`). -/
theorem defEquiv {n p q : ℕ} (S87 : C87.Setting n) (z₀ : Cn n)
    (hz₀ : z₀ ∈ frontier S87.Ω) (hbideg : ValidBidegree n p q)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ (chart : C87.BoundaryChart S87 z₀) {C : ℝ},
      0 < C →
      (∀ u ∈ C87.Dpq S87 chart.V p q,
        C87.tangentialSobolev chart ε u ≤ ENNReal.ofReal (C * C87.energyE S87 u)) →
      ∃ hr : IsDefiningOn S87.Ω chart.W S87.r,
        ∀ (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
          (hpsc : IsLeviPseudoconvex S87.Ω),
          let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc
          let sys := AdmissibleSystem.ofBoundaryChart (S := S) S87 chart rfl rfl
            Set.Subset.rfl (fun _ _ => rfl)
          SubellipticOn S sys chart.V p q ε ((2 : ℝ) ^ (-(n : ℤ)) * C)) ∧
    (∀ (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
      (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
      (hr_eq : Set.EqOn r S87.r Vr) (hr : IsDefiningOn S87.Ω Vr r)
      (hpsc : IsLeviPseudoconvex S87.Ω),
      let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
      ∀ (sys : AdmissibleSystem S) {V : Set (Cn n)} {Csub : ℝ}
        (hsub : SubellipticOn S sys V p q ε Csub)
        {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀V' : z₀ ∈ V')
        (hcomp : IsCompact (closure V'))
        (hcl : closure V' ⊆ V ∩ S87.Nhd),
        let sys' : AdmissibleSystem S :=
          sys.restrict (sys.isOpen_Uc.inter S87.isOpen_Nhd)
            ⟨sys.z₀_mem_Uc, S87.closure_sub (frontier_subset_closure hz₀)⟩
            Set.inter_subset_left
        let chart' : C87.BoundaryChart S87 z₀ :=
          sys'.toBoundaryChart S87 hz₀ rfl rfl
            (fun z hz => hr_eq (sys'.Uc_sub_Vr hz))
            hV' hz₀V' hcomp
            (fun z hz => ⟨hsub.2.2.2.2.2.2.2.1 (hcl hz).1, (hcl hz).2⟩)
        C87.SubellipticEstimateInChart S87 chart' p q ε ∧
          ∀ u ∈ C87.Dpq S87 V' p q,
            C87.tangentialSobolev chart' ε u ≤
              ENNReal.ofReal (((2 : ℝ) ^ n * Csub) * C87.energyE S87 u)) := by
  -- Step 1 (Frames): orthonormality gives `dualFrameAt (dualCoframeAt L) = L` and `ω_n(X) = g_z(X, L_n)`.
  have step1 : ∀ {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n},
      C87.IsOrthonormalAt G L →
      dualFrameAt (dualCoframeAt L) = L ∧
        IsOrthonormalCoframeAt G (dualCoframeAt L) ∧
        ∀ X : Cn n, covectorPair (dualCoframeAt L S87.normalIdx) X =
          C87.metricInnerAt G X (L S87.normalIdx) := by
    intro G L hL
    have hdetL : IsUnit (C87.frameMatrix L).det := hL.det_frameMatrix_ne_zero.isUnit
    refine ⟨dualFrameAt_dualCoframeAt hdetL, isOrthonormalCoframeAt_dualCoframeAt hL, fun X => ?_⟩
    let A := C87.frameMatrix L
    have hm : A.transpose * G * A.map conj = 1 := (C87.isOrthonormalAt_iff_matrix G L).mp hL
    have hAT : IsUnit A.transpose.det := by
      rw [Matrix.det_transpose]
      exact hdetL
    have hGA : G * A.map conj = (A.transpose)⁻¹ := by
      calc G * A.map conj
          = (A.transpose)⁻¹ * (A.transpose * G * A.map conj) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAT, Matrix.one_mul]
        _ = (A.transpose)⁻¹ := by rw [hm, Matrix.mul_one]
    have hAinvT : (A.transpose)⁻¹ = (A⁻¹).transpose := (Matrix.transpose_nonsing_inv A).symm
    rw [hAinvT] at hGA
    calc covectorPair (dualCoframeAt L S87.normalIdx) X
        = ∑ j : Fin n, (A⁻¹) S87.normalIdx j * X j := rfl
      _ = ∑ j : Fin n, X j * (G * A.map conj) j S87.normalIdx := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : A⁻¹ S87.normalIdx j = (G * A.map conj) j S87.normalIdx := by
            simpa [Matrix.transpose_apply] using (congrFun (congrFun hGA j) S87.normalIdx).symm
          rw [hj, mul_comm]
      _ = ∑ j : Fin n, ∑ k : Fin n, G j k * X j * conj (L S87.normalIdx k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.map_apply, A, C87.frameMatrix]
          ring
      _ = C87.metricInnerAt G X (L S87.normalIdx) := rfl
  -- Step 2 (Adaptedness): strongly adapted frame ↔ `ω_n = ∂r / |∂r|_g`.
  have step2 :
      (∀ (chart : C87.BoundaryChart S87 z₀)
          (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
          (hr : IsDefiningOn S87.Ω chart.W S87.r) (hpsc : IsLeviPseudoconvex S87.Ω),
          ∀ z ∈ chart.W,
            IsAdaptedCoframeAt
              (Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc) z
              (fun a => (AdmissibleSystem.ofBoundaryChart
                (S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc)
                S87 chart rfl rfl Set.Subset.rfl (fun _ _ => rfl)).coframe a z)) ∧
      (∀ (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
          (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
          (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω),
          ∀ (sys : AdmissibleSystem
              (Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc))
            {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀V' : z₀ ∈ V')
            (hcomp : IsCompact (closure V')) (hcl : closure V' ⊆ sys.Uc)
            (hr_sys : Set.EqOn
              (Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc).r S87.r sys.Uc),
            C87.AdaptedFrame S87 sys.Uc
              (sys.toBoundaryChart S87 hz₀ rfl rfl hr_sys hV' hz₀V' hcomp hcl).L) := by
    refine ⟨fun chart D hD hΩ_sub hr hpsc z hz => ?_,
      fun D hD hΩ_sub Vr hz₀_Vr r hr hpsc sys V' hV' hz₀V' hcomp hcl hr_sys => ?_⟩
    · exact (AdmissibleSystem.ofBoundaryChart
        (S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc)
        S87 chart rfl rfl Set.Subset.rfl (fun _ _ => rfl)).isAdaptedCoframeAt hz
    · exact (sys.toBoundaryChart S87 hz₀ rfl rfl hr_sys hV' hz₀V' hcomp hcl).adapted
  -- Step 3 (Charts and systems): `isDefiningOn_of_boundaryChart` + `ofBoundaryChart` / `toBoundaryChart`.
  have step3 : ∀ (chart : C87.BoundaryChart S87 z₀), IsDefiningOn S87.Ω chart.W S87.r :=
    fun chart => isDefiningOn_of_boundaryChart S87 chart
  -- Step 4 (Tangential norms): exact equality of W9's `tangentialNormSq` and W5's `tangentialSobolev`.
  have step4_fwd : ∀ (chart : C87.BoundaryChart S87 z₀)
      (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
      (hr : IsDefiningOn S87.Ω chart.W S87.r) (hpsc : IsLeviPseudoconvex S87.Ω)
      (ϕ : PQForm n p q),
      let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc
      let sys := AdmissibleSystem.ofBoundaryChart (S := S) S87 chart rfl rfl
        Set.Subset.rfl (fun _ _ => rfl)
      tangentialNormSq sys ε ϕ = C87.tangentialSobolev chart ε ϕ :=
    fun chart D hD hΩ_sub hr hpsc ϕ =>
      tangentialNormSq_ofBoundaryChart_ofC87 S87 hz₀ chart D hD hΩ_sub hr hpsc ε ϕ
  have step4_bwd : ∀ (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
      (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
      (hr_eq : Set.EqOn r S87.r Vr) (hr : IsDefiningOn S87.Ω Vr r)
      (hpsc : IsLeviPseudoconvex S87.Ω),
      let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
      ∀ (sys : AdmissibleSystem S) {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀V' : z₀ ∈ V')
        (hcomp : IsCompact (closure V')) (hcl : closure V' ⊆ sys.Uc ∩ S87.Nhd)
        {u : PQForm n p q} (hu_supp : VanishesOutsideCompactInClosure S.Ω V' u),
        let sys' : AdmissibleSystem S :=
          sys.restrict (sys.isOpen_Uc.inter S87.isOpen_Nhd)
            ⟨sys.z₀_mem_Uc, S87.closure_sub (frontier_subset_closure hz₀)⟩
            Set.inter_subset_left
        let chart' : C87.BoundaryChart S87 z₀ :=
          sys'.toBoundaryChart S87 hz₀ rfl rfl
            (fun z hz => hr_eq (sys'.Uc_sub_Vr hz)) hV' hz₀V' hcomp hcl
        C87.tangentialSobolev chart' ε u = tangentialNormSq sys ε u := by
    intro D hD hΩ_sub Vr hz₀_Vr r hr_eq hr hpsc S sys V' hV' hz₀V' hcomp hcl u hu_supp sys' chart'
    have htan : C87.tangentialSobolev chart' ε u = tangentialNormSq sys' ε u :=
      tangentialNormSq_toBoundaryChart_eq sys' S87 hz₀ rfl rfl
        (fun z hz => hr_eq (sys'.Uc_sub_Vr hz)) hV' hz₀V' hcomp hcl ε u
    rw [htan]
    unfold tangentialNormSq
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [tildeCoeff_restrict_eq sys (sys.isOpen_Uc.inter S87.isOpen_Nhd)
      ⟨sys.z₀_mem_Uc, S87.closure_sub (frontier_subset_closure hz₀)⟩
      Set.inter_subset_left (subset_closure.trans hcl) hu_supp I J]
  -- Step 5 (Volume and `L²` norms): `‖w‖²_W9 = 2^n ‖w‖²_W5` and `S.dbar` agrees with `C87.dbar`.
  have step5 : ∀ (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
      (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
      (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω),
      let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
      (∀ (q' : ℕ) (w : PQForm n p q'), S.l2NormSq w = (2 : ℝ) ^ n * S87.l2NormSq w) ∧
      (∀ u : PQForm n p q,
        S.l2NormSq (S.dbar u) = (2 : ℝ) ^ n * S87.l2NormSq (C87.dbar S87 u)) := by
    intro D hD hΩ_sub Vr hz₀_Vr r hr hpsc
    let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
    refine ⟨fun q' w => Setting.l2NormSq_ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc w,
      fun u => ?_⟩
    have h1 := Setting.l2NormSq_ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc (S.dbar u)
    have h2 : S87.l2NormSq (S.dbar u) = S87.l2NormSq (C87.dbar S87 u) := by
      unfold C87.Setting.l2NormSq
      refine MeasureTheory.setIntegral_congr_fun S87.isOpen_Ω.measurableSet fun z hz => ?_
      rw [S.dbar_eq_dbarCoord_of_mem_open u hz, C87.dbar_eq_dbarCoord_of_mem_open S87 u hz]
    exact h1.trans (congrArg ((2 : ℝ) ^ n * ·) h2)
  -- Step 6 (Formal adjoints): `ϑ^{W9} u = ϑ^{W5} u` on `closure Ω`, hence `S.classicalEnergy u = 2^n * C87.energyE S87 u`.
  have step6 : ∀ (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
      (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
      (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω),
      let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
      ∀ {u : PQForm n p q}, C87.SmoothOnClosure S87.Ω u →
        S.classicalEnergy u = (2 : ℝ) ^ n * C87.energyE S87 u :=
    fun D hD hΩ_sub Vr hz₀_Vr r hr hpsc _ hu =>
      classicalEnergy_ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc hbideg hu
  -- Step 7 (Test-form spaces `D^{p,q}`): W9's `DpqW9` and W5's `C87.Dpq` coincide.
  have step7_fwd : ∀ (chart : C87.BoundaryChart S87 z₀)
      (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
      (hr : IsDefiningOn S87.Ω chart.W S87.r) (hpsc : IsLeviPseudoconvex S87.Ω)
      (ϕ : PQForm n p q),
      let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc
      ϕ ∈ DpqW9 S chart.V p q ↔ ϕ ∈ C87.Dpq S87 chart.V p q :=
    fun chart D hD hΩ_sub hr hpsc ϕ =>
      dpqW9_iff_dpq_ofBoundaryChart S87 hz₀ hbideg chart D hD hΩ_sub hr hpsc ϕ
  have step7_bwd : ∀ (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
      (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
      (hr_eq : Set.EqOn r S87.r Vr) (hr : IsDefiningOn S87.Ω Vr r)
      (hpsc : IsLeviPseudoconvex S87.Ω),
      let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
      ∀ (sys' : AdmissibleSystem S),
        ∀ {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀V' : z₀ ∈ V')
          (hcomp : IsCompact (closure V')) (hcl : closure V' ⊆ sys'.Uc)
          (u : PQForm n p q),
          u ∈ C87.Dpq S87 V' p q ↔ u ∈ DpqW9 S V' p q :=
    fun D hD hΩ_sub Vr hz₀_Vr r hr_eq hr hpsc sys' V' hV' hz₀V' hcomp hcl u =>
      dpq_iff_dpqW9_toBoundaryChart S87 hz₀ hbideg D hD hΩ_sub Vr hz₀_Vr r hr_eq hr hpsc
        sys' hV' hz₀V' hcomp hcl u
  -- Step 8: Part (a) — W5 estimate implies W9 estimate with `C_sub = 2^{-n} C`.
  have step8 : ∀ (chart : C87.BoundaryChart S87 z₀) {C : ℝ},
      0 < C →
      (∀ u ∈ C87.Dpq S87 chart.V p q,
        C87.tangentialSobolev chart ε u ≤ ENNReal.ofReal (C * C87.energyE S87 u)) →
      ∃ hr : IsDefiningOn S87.Ω chart.W S87.r,
        ∀ (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
          (hpsc : IsLeviPseudoconvex S87.Ω),
          let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc
          let sys := AdmissibleSystem.ofBoundaryChart (S := S) S87 chart rfl rfl
            Set.Subset.rfl (fun _ _ => rfl)
          SubellipticOn S sys chart.V p q ε ((2 : ℝ) ^ (-(n : ℤ)) * C) := by
    intro chart C hC hest
    refine ⟨step3 chart, fun D hD hΩ_sub hpsc => ?_⟩
    dsimp only
    let hr := step3 chart
    let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S87.r hr hpsc
    let sys := AdmissibleSystem.ofBoundaryChart (S := S) S87 chart rfl rfl
      Set.Subset.rfl (fun _ _ => rfl)
    refine ⟨chart.z₀_mem_V, hbideg.1, hbideg.2.1, hbideg.2.2, hε,
      mul_pos (zpow_pos (by norm_num) _) hC, chart.isOpen_V, chart.V_sub_W, fun ϕ hϕ => ?_⟩
    have hϕ_w5 : ϕ ∈ C87.Dpq S87 chart.V p q :=
      (step7_fwd chart D hD hΩ_sub hr hpsc ϕ).mp hϕ
    have hest_ϕ := hest ϕ hϕ_w5
    have htn : tangentialNormSq sys ε ϕ = C87.tangentialSobolev chart ε ϕ :=
      step4_fwd chart D hD hΩ_sub hr hpsc ϕ
    have hen : S.classicalEnergy ϕ = (2 : ℝ) ^ n * C87.energyE S87 ϕ :=
      step6 D hD hΩ_sub chart.W chart.z₀_mem_W S87.r hr hpsc (C87.Dpq.smoothOnClosure hϕ_w5)
    have hconst : ((2 : ℝ) ^ (-(n : ℤ)) * C) * S.classicalEnergy ϕ = C * C87.energyE S87 ϕ := by
      rw [hen]
      have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
        rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
      calc ((2 : ℝ) ^ (-(n : ℤ)) * C) * ((2 : ℝ) ^ n * C87.energyE S87 ϕ)
          = ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) * (C * C87.energyE S87 ϕ) := by ring
        _ = C * C87.energyE S87 ϕ := by rw [hpow, one_mul]
    rw [htn, hconst]
    exact hest_ϕ
  -- Step 9: Part (b) — W9 estimate implies W5 estimate in `chart'` with `C = 2^n C_sub`.
  have step9 : ∀ (D : ℝ) (hD : 0 < D) (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D)
      (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
      (hr_eq : Set.EqOn r S87.r Vr) (hr : IsDefiningOn S87.Ω Vr r)
      (hpsc : IsLeviPseudoconvex S87.Ω),
      let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
      ∀ (sys : AdmissibleSystem S) {V : Set (Cn n)} {Csub : ℝ}
        (hsub : SubellipticOn S sys V p q ε Csub)
        {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀V' : z₀ ∈ V')
        (hcomp : IsCompact (closure V'))
        (hcl : closure V' ⊆ V ∩ S87.Nhd),
        let sys' : AdmissibleSystem S :=
          sys.restrict (sys.isOpen_Uc.inter S87.isOpen_Nhd)
            ⟨sys.z₀_mem_Uc, S87.closure_sub (frontier_subset_closure hz₀)⟩
            Set.inter_subset_left
        let chart' : C87.BoundaryChart S87 z₀ :=
          sys'.toBoundaryChart S87 hz₀ rfl rfl
            (fun z hz => hr_eq (sys'.Uc_sub_Vr hz))
            hV' hz₀V' hcomp
            (fun z hz => ⟨hsub.2.2.2.2.2.2.2.1 (hcl hz).1, (hcl hz).2⟩)
        C87.SubellipticEstimateInChart S87 chart' p q ε ∧
          ∀ u ∈ C87.Dpq S87 V' p q,
            C87.tangentialSobolev chart' ε u ≤
              ENNReal.ofReal (((2 : ℝ) ^ n * Csub) * C87.energyE S87 u) := by
    intro D hD hΩ_sub Vr hz₀_Vr r hr_eq hr hpsc S sys V Csub hsub V' hV' hz₀V' hcomp hcl sys' chart'
    have hest' : ∀ u ∈ C87.Dpq S87 V' p q,
        C87.tangentialSobolev chart' ε u ≤
          ENNReal.ofReal (((2 : ℝ) ^ n * Csub) * C87.energyE S87 u) := by
      intro u hu
      have hcl' : closure V' ⊆ sys'.Uc :=
        fun z hz => ⟨hsub.2.2.2.2.2.2.2.1 (hcl hz).1, (hcl hz).2⟩
      have hu_w9_V' : u ∈ DpqW9 S V' p q :=
        (step7_bwd D hD hΩ_sub Vr hz₀_Vr r hr_eq hr hpsc sys'
          hV' hz₀V' hcomp hcl' u).mp hu
      have hu_w9_V : u ∈ DpqW9 S V p q :=
        DpqW9.mono (subset_closure.trans (hcl.trans Set.inter_subset_left)) hu_w9_V'
      have hest_sys := hsub.2.2.2.2.2.2.2.2 u hu_w9_V
      have htn : C87.tangentialSobolev chart' ε u = tangentialNormSq sys ε u :=
        step4_bwd D hD hΩ_sub Vr hz₀_Vr r hr_eq hr hpsc sys hV' hz₀V' hcomp
          (fun z hz => ⟨hsub.2.2.2.2.2.2.2.1 (hcl hz).1, (hcl hz).2⟩) hu_w9_V'.2.2.2.1
      have hen : S.classicalEnergy u = (2 : ℝ) ^ n * C87.energyE S87 u :=
        step6 D hD hΩ_sub Vr hz₀_Vr r hr hpsc (C87.Dpq.smoothOnClosure hu)
      have hconst : Csub * S.classicalEnergy u = ((2 : ℝ) ^ n * Csub) * C87.energyE S87 u := by
        rw [hen]
        ring
      rw [htn, ← hconst]
      exact hest_sys
    refine ⟨⟨hbideg.1, hbideg.2.1, hbideg.2.2, hε, (2 : ℝ) ^ n * Csub,
      mul_pos (by positivity) hsub.2.2.2.2.2.1, hest'⟩, hest'⟩
  exact ⟨step8, step9⟩

end Catlin.C83.W9
