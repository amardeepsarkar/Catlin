import Catlin.C83.W9c.AmpObjects
import Catlin.C83.W9c.FourierBasic
import Catlin.Cited.ChangeOfVariables

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal BigOperators Topology

namespace Catlin.C83.W9

/-! ## Private helpers for `Ptestforms` -/

section PtestformsHelpers

private lemma pt_isOpen_image_of_subset {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) :
    IsOpen (sys.Ψ '' O) := by
  have heq : sys.Ψ '' O = sys.Ψ '' sys.Uc ∩ sys.Ψinv ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨z, hzO, rfl⟩
      refine ⟨⟨z, hO_sub hzO, rfl⟩, ?_⟩
      change sys.Ψinv (sys.Ψ z) ∈ O
      rwa [sys.left_inv z (hO_sub hzO)]
    · rintro ⟨⟨z, hzUc, rfl⟩, hyO⟩
      refine ⟨z, ?_, rfl⟩
      change sys.Ψinv (sys.Ψ z) ∈ O at hyO
      rwa [sys.left_inv z hzUc] at hyO
  rw [heq]
  exact sys.smooth_Ψinv.continuousOn.isOpen_inter_preimage sys.isOpen_image hO

private lemma pt_ckInterClosureW9_congr {E F : Type*}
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

private lemma pt_ckInterClosureW9_of_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k l : ℕ} (hkl : k ≤ l) {I O : Set E} {f : E → F}
    (hf : CkInterClosureW9 l I O f) : CkInterClosureW9 k I O f :=
  ⟨hf.1.of_le (by exact_mod_cast hkl), hf.2.1, fun m hm1 hmk => hf.2.2 m hm1 (hmk.trans hkl)⟩

private lemma pt_ckInterClosureW9_add {E F : Type*}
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

private lemma pt_ckInterClosureW9_fderiv {E F : Type*}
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

private lemma pt_ckInterClosureW9_bilinear {E : Type}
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
    obtain ⟨D₁, hD₁_eq, hD₁_ck⟩ := pt_ckInterClosureW9_fderiv hI hO hf₁
    obtain ⟨D₂, hD₂_eq, hD₂_ck⟩ := pt_ckInterClosureW9_fderiv hI hO hf₂
    let B₁ : G₁ →L[ℝ] (E →L[ℝ] G₂) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₂ G₃).comp B
    let B₂ : G₂ →L[ℝ] (E →L[ℝ] G₁) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₁ G₃).comp B.flip
    have hterm1 : CkInterClosureW9 k I O (fun x => B₁ (f₁ x) (D₂ x)) :=
      ih B₁ (pt_ckInterClosureW9_of_le (Nat.le_succ k) hf₁) hD₂_ck
    have hterm2 : CkInterClosureW9 k I O (fun x => B₂ (f₂ x) (D₁ x)) :=
      ih B₂ (pt_ckInterClosureW9_of_le (Nat.le_succ k) hf₂) hD₁_ck
    have hsum : CkInterClosureW9 k I O (fun x => B₁ (f₁ x) (D₂ x) + B₂ (f₂ x) (D₁ x)) :=
      pt_ckInterClosureW9_add hI hO hterm1 hterm2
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
      have hB_eq : (fun y => B (f₁ y) (f₂ y)) =
          (fun p : G₁ × G₂ => B p.1 p.2) ∘ fun y => (f₁ y, f₂ y) := rfl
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

private lemma pt_smoothUpToBoundaryW9_of_contDiffOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hO : IsOpen O) {f : Cn n → F} (hf : ContDiffOn ℝ ∞ f O) :
    SmoothUpToBoundaryW9 Ω O f := by
  intro k
  refine ⟨(hf.of_le (by simp)).mono Set.inter_subset_left, hf.continuousOn.mono Set.inter_subset_left,
    fun m _ _ => ?_⟩
  refine ⟨iteratedFDeriv ℝ m f,
    (ContinuousOn.continuousOn_iteratedFDeriv hf hO (by simp)).mono Set.inter_subset_left,
    fun _ _ => rfl⟩

private lemma pt_smoothUpToBoundaryW9_bilinear {n : ℕ} {G₁ G₂ G₃ : Type}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {f₁ : Cn n → G₁} {f₂ : Cn n → G₂}
    (hf₁ : SmoothUpToBoundaryW9 Ω O f₁) (hf₂ : SmoothUpToBoundaryW9 Ω O f₂) :
    SmoothUpToBoundaryW9 Ω O (fun z => B (f₁ z) (f₂ z)) :=
  fun k => pt_ckInterClosureW9_bilinear hΩ hO k B (hf₁ k) (hf₂ k)

private lemma pt_smoothUpToBoundaryW9_mul {n : ℕ} {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    {f₁ f₂ : Cn n → ℂ} (hf₁ : SmoothUpToBoundaryW9 Ω O f₁) (hf₂ : SmoothUpToBoundaryW9 Ω O f₂) :
    SmoothUpToBoundaryW9 Ω O (fun z => f₁ z * f₂ z) :=
  pt_smoothUpToBoundaryW9_bilinear hΩ hO (ContinuousLinearMap.mul ℝ ℂ) hf₁ hf₂

private lemma pt_smoothUpToBoundaryW9_linear {n : ℕ} {F G : Type*}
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

private lemma pt_smoothUpToBoundaryW9_sum {n : ℕ} {ι F : Type*}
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
    intro k
    exact pt_ckInterClosureW9_add hΩ hO (hF a (Finset.mem_insert_self a s) k)
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) k)

private lemma pt_smoothUpToBoundaryW9_coeffIJ {n r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n r s} (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (I : MultiIdx n r) (J : MultiIdx n s) :
    SmoothUpToBoundaryW9 S.Ω O (sys.coeffIJ u I J) := by
  have hLa : ∀ (a i : Fin n), ContDiffOn ℝ ∞ (fun z => sys.L a z i) O := fun a i =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L a) i).mono hO_sub
  have huIJ : ∀ (I' : MultiIdx n r) (J' : MultiIdx n s),
      SmoothUpToBoundaryW9 S.Ω O (PQForm.coeff u I' J') := by
    intro I' J'
    let Pr : FormFiber n r s →L[ℝ] ℂ :=
      (EuclideanSpace.proj ((I', J') : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).restrictScalars ℝ
    exact pt_smoothUpToBoundaryW9_linear S.isOpen_Ω hO Pr hu
  have hdet1 : ∀ I' : MultiIdx n r, SmoothUpToBoundaryW9 S.Ω O
      (fun z => ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det) := by
    intro I'
    have heq : (fun z => ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, sys.L (I.toTuple k) z (I'.toTuple (σ k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [C87.frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine pt_smoothUpToBoundaryW9_of_contDiffOn hO ?_
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hLa _ _)
  have hdet2 : ∀ J' : MultiIdx n s, SmoothUpToBoundaryW9 S.Ω O
      (fun z => (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix J'.toTuple J.toTuple).det) := by
    intro J'
    have heq : (fun z => (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin s, conj (sys.L (J.toTuple k) z (J'.toTuple (σ k))) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [C87.frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine pt_smoothUpToBoundaryW9_of_contDiffOn hO ?_
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => Complex.conjCLE.contDiff.comp_contDiffOn (hLa _ _))
  have hc : sys.coeffIJ u I J =
      fun z => ∑ I' : MultiIdx n r, ∑ J' : MultiIdx n s,
        PQForm.coeff u I' J' z *
          ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [hc]
  refine pt_smoothUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun I' _ =>
    pt_smoothUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun J' _ => ?_
  exact pt_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
    (pt_smoothUpToBoundaryW9_mul S.isOpen_Ω hO (huIJ I' J') (hdet1 I')) (hdet2 J')

private lemma pt_ckInterClosureW9_univ_of_vanish {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {I O K : Set E} (hI : IsOpen I) (hO : IsOpen O)
    (hK_closed : IsClosed K) (hKO : K ⊆ O) {f : E → F}
    (hf : CkInterClosureW9 k I O f) (hvan : ∀ x, x ∉ K → f x = 0) :
    CkInterClosureW9 k I Set.univ f := by
  classical
  have hK_compl_open : IsOpen Kᶜ := hK_closed.isOpen_compl
  have hcd : ContDiffOn ℝ k f (Set.univ ∩ I) := by
    have hcov : Set.univ ∩ I = (O ∩ I) ∪ (Kᶜ ∩ I) := by
      ext x
      constructor
      · rintro ⟨_, hxI⟩
        by_cases hxK : x ∈ K
        · exact Or.inl ⟨hKO hxK, hxI⟩
        · exact Or.inr ⟨hxK, hxI⟩
      · rintro (⟨_, hxI⟩ | ⟨_, hxI⟩) <;> exact ⟨Set.mem_univ _, hxI⟩
    have h2 : ContDiffOn ℝ k f (Kᶜ ∩ I) :=
      (contDiffOn_const (c := (0 : F))).congr fun x hx => hvan x hx.1
    rw [hcov]
    exact hf.1.union_of_isOpen h2 (hO.inter hI) (hK_compl_open.inter hI)
  have hcont : ContinuousOn f (Set.univ ∩ closure I) := by
    intro x hx
    by_cases hxO : x ∈ O
    · have hc : ContinuousWithinAt f (closure I ∩ O) x :=
        (hf.2.1 x ⟨hxO, hx.2⟩).mono fun y hy => ⟨hy.2, hy.1⟩
      have hc' : ContinuousWithinAt f (closure I) x :=
        (continuousWithinAt_inter (hO.mem_nhds hxO)).mp hc
      simpa [Set.univ_inter] using hc'
    · have hxK : x ∉ K := fun h => hxO (hKO h)
      have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_compl_open.mem_nhds hxK] with y hy
        exact hvan y hy
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
  obtain ⟨DmO, hDmO_cont, hDmO_eq⟩ := hf.2.2 m hm1 hmk
  have hDmO_zero : ∀ x ∈ (O ∩ Kᶜ) ∩ closure I, DmO x = 0 := by
    intro x hx
    have hU_open : IsOpen (O ∩ Kᶜ) := hO.inter hK_compl_open
    have hne : (𝓝[(O ∩ Kᶜ) ∩ I] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hU_open.inter_closure hx)
    have ht : Filter.Tendsto DmO (𝓝[(O ∩ Kᶜ) ∩ I] x) (𝓝 (DmO x)) :=
      ((hDmO_cont x ⟨hx.1.1, hx.2⟩).mono (Set.inter_subset_inter Set.inter_subset_left subset_closure)).tendsto
    have hev : DmO =ᶠ[𝓝[(O ∩ Kᶜ) ∩ I] x] 0 := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hDmO_eq y ⟨hy.1.1, hy.2⟩]
      have hloc : f =ᶠ[𝓝 y] (0 : E → F) := by
        filter_upwards [hK_compl_open.mem_nhds hy.1.2] with z hz
        exact hvan z hz
      rw [(hloc.iteratedFDeriv ℝ m).eq_of_nhds]
      have h0 : (0 : E → F) = fun _ => 0 := rfl
      rw [h0]
      exact congrFun (iteratedFDeriv_const_of_ne (by omega) (0 : F)) y
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
  let Dm : E → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F :=
    fun x => if x ∈ K then DmO x else 0
  have hDm_eq_O : Set.EqOn Dm DmO (O ∩ closure I) := by
    intro x hx
    dsimp only [Dm]
    split_ifs with hxK
    · rfl
    · exact (hDmO_zero x ⟨⟨hx.1, hxK⟩, hx.2⟩).symm
  refine ⟨Dm, ?_, fun x hx => ?_⟩
  · intro x hx
    by_cases hxO : x ∈ O
    · have hc : ContinuousWithinAt DmO (closure I ∩ O) x :=
        (hDmO_cont x ⟨hxO, hx.2⟩).mono fun y hy => ⟨hy.2, hy.1⟩
      have hc' : ContinuousWithinAt DmO (closure I) x :=
        (continuousWithinAt_inter (hO.mem_nhds hxO)).mp hc
      have hev : DmO =ᶠ[𝓝[closure I] x] Dm := by
        filter_upwards [inter_mem_nhdsWithin (closure I) (hO.mem_nhds hxO)] with y hy
        exact (hDm_eq_O ⟨hy.2, hy.1⟩).symm
      simpa [Set.univ_inter] using hc'.congr_of_eventuallyEq hev.symm (hDm_eq_O ⟨hxO, hx.2⟩)
    · have hxK : x ∉ K := fun h => hxO (hKO h)
      have hev : Dm =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_compl_open.mem_nhds hxK] with y hy
        have hy' : y ∉ K := hy
        simp [Dm, hy']
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · by_cases hxK : x ∈ K
    · simp only [Dm, hxK, ↓reduceIte]
      exact hDmO_eq x ⟨hKO hxK, hx.2⟩
    · simp only [Dm, hxK, ↓reduceIte]
      have hloc : f =ᶠ[𝓝 x] (0 : E → F) := by
        filter_upwards [hK_compl_open.mem_nhds hxK] with y hy
        exact hvan y hy
      rw [(hloc.iteratedFDeriv ℝ m).eq_of_nhds]
      have h0 : (0 : E → F) = fun _ => 0 := rfl
      rw [h0]
      exact (congrFun (iteratedFDeriv_const_of_ne (by omega) (0 : F)) x).symm

private lemma pt_smoothUpToBoundaryW9_zetaForm {n p' q' : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) {ζ : Cn n → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {u : PQForm n p' q'} (hu : SmoothUpToBoundaryW9 S.Ω O u) :
    SmoothUpToBoundaryW9 S.Ω O (W9.zetaForm ζ u) := by
  have hζc : SmoothUpToBoundaryW9 S.Ω O (fun z => (ζ z : ℂ)) :=
    pt_smoothUpToBoundaryW9_of_contDiffOn hO ((Complex.ofRealCLM.contDiff.comp hζ).contDiffOn)
  exact pt_smoothUpToBoundaryW9_bilinear S.isOpen_Ω hO
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] FormFiber n p' q' →L[ℝ] FormFiber n p' q')
    hζc hu

private lemma pt_smoothUpToBoundaryW9_exists_derivs {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (j : ℕ) :
    ∃ Dj : Cn n → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cn n) F,
      ContinuousOn Dj (O ∩ closure S.Ω) ∧
      ∀ z ∈ O ∩ S.Ω, Dj z = iteratedFDeriv ℝ j f z := by
  cases j with
  | zero =>
    refine ⟨fun z => (continuousMultilinearCurryFin0 ℝ (Cn n) F).symm (f z), ?_, ?_⟩
    · exact (continuousMultilinearCurryFin0 ℝ (Cn n) F).symm.continuous.comp_continuousOn
        hf.continuousOn
    · intro z _
      rfl
  | succ j' =>
    exact (hf (j' + 1)).2.2 (j' + 1) (by omega) le_rfl

private noncomputable def pt_extSeries {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (z : Cn n) :
    FormalMultilinearSeries ℝ (Cn n) F :=
  fun j => (pt_smoothUpToBoundaryW9_exists_derivs S hf j).choose z

private lemma pt_extSeries_continuousOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (j : ℕ) :
    ContinuousOn (fun z => pt_extSeries S hf z j) (O ∩ closure S.Ω) :=
  (pt_smoothUpToBoundaryW9_exists_derivs S hf j).choose_spec.1

private lemma pt_extSeries_eq {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (j : ℕ) {z : Cn n} (hz : z ∈ O ∩ S.Ω) :
    pt_extSeries S hf z j = ftaylorSeries ℝ f z j :=
  (pt_smoothUpToBoundaryW9_exists_derivs S hf j).choose_spec.2 z hz

private noncomputable def pt_chartPushDeriv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) (sys : AdmissibleSystem S) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (m : ℕ) (y : C87.ChartSpace n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => C87.ChartSpace n) F :=
  (pt_extSeries S hf (sys.Ψinv y)).taylorComp (ftaylorSeries ℝ sys.Ψinv y) m

private lemma pt_smoothOnHalfSpaceW9_comp_Ψinv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) (sys : AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O)
    (hO_sub : O ⊆ sys.Uc) {f : Cn n → F} (hf : SmoothUpToBoundaryW9 S.Ω O f) :
    SmoothOnHalfSpaceW9 (sys.Ψ '' O) (fun y => f (sys.Ψinv y)) := by
  let U := sys.Ψ '' O
  have hU_open : IsOpen U := pt_isOpen_image_of_subset sys hO hO_sub
  have hU_sub : U ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hmaps_cl : Set.MapsTo sys.Ψinv (U ∩ closure (C87.halfSpaceOpen (2 * n - 1)))
      (O ∩ closure S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hycl⟩
    rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)] at hycl
    have hzq : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hO_sub hzO)
    refine ⟨by rw [hzq]; exact hzO, ?_⟩
    rw [hzq]
    refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr (hO_sub hzO))).mpr ?_
    rw [← sys.last_eq_r z (hO_sub hzO)]
    exact hycl
  have hmaps_op : Set.MapsTo sys.Ψinv (U ∩ C87.halfSpaceOpen (2 * n - 1)) (O ∩ S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hyop⟩
    have hzq : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hO_sub hzO)
    refine ⟨by rw [hzq]; exact hzO, ?_⟩
    rw [hzq]
    refine (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mpr ?_
    rw [← sys.last_eq_r z (hO_sub hzO)]
    exact hyop
  have hΨinv_cd : ContDiffOn ℝ ∞ sys.Ψinv (U ∩ C87.halfSpaceOpen (2 * n - 1)) :=
    sys.smooth_Ψinv.mono (Set.inter_subset_left.trans hU_sub)
  have hΨinv_cont : ContinuousOn sys.Ψinv (U ∩ closure (C87.halfSpaceOpen (2 * n - 1))) :=
    sys.smooth_Ψinv.continuousOn.mono (Set.inter_subset_left.trans hU_sub)
  intro k
  refine ⟨(hf.contDiffOn_inter.comp hΨinv_cd hmaps_op).of_le (by simp),
    hf.continuousOn.comp hΨinv_cont hmaps_cl, fun m _ _ => ?_⟩
  refine ⟨pt_chartPushDeriv S sys hf m, ?_, fun y hy => ?_⟩
  · change ContinuousOn
      (fun y => ∑ c : OrderedFinpartition m,
        (pt_extSeries S hf (sys.Ψinv y)).compAlongOrderedFinpartition
          (ftaylorSeries ℝ sys.Ψinv y) c)
      (U ∩ closure (C87.halfSpaceOpen (2 * n - 1)))
    refine continuousOn_finsetSum Finset.univ fun c _ => ?_
    let B := c.compAlongOrderedFinpartitionL ℝ (C87.ChartSpace n) (Cn n) F
    change ContinuousOn
      ((fun p : ((Cn n) [×c.length]→L[ℝ] F) ×
          (∀ i : Fin c.length, (C87.ChartSpace n) [×c.partSize i]→L[ℝ] Cn n) => B p.1 p.2) ∘
        fun y => (pt_extSeries S hf (sys.Ψinv y) c.length,
          fun i => ftaylorSeries ℝ sys.Ψinv y (c.partSize i)))
      (U ∩ closure (C87.halfSpaceOpen (2 * n - 1)))
    refine B.continuous_uncurry_of_multilinear.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact (pt_extSeries_continuousOn S hf c.length).comp hΨinv_cont hmaps_cl
    · refine continuousOn_pi.2 fun i => ?_
      exact (ContinuousOn.continuousOn_iteratedFDeriv (sys.smooth_Ψinv.mono hU_sub) hU_open
        (WithTop.coe_le_coe.mpr le_top)).mono Set.inter_subset_left
  · have hΨinv_at : ContDiffAt ℝ ∞ sys.Ψinv y :=
      sys.smooth_Ψinv.contDiffAt (sys.isOpen_image.mem_nhds (hU_sub hy.1))
    have hzΩ : sys.Ψinv y ∈ O ∩ S.Ω := hmaps_op hy
    have hf_at : ContDiffAt ℝ ∞ f (sys.Ψinv y) :=
      hf.contDiffOn_inter.contDiffAt ((hO.inter S.isOpen_Ω).mem_nhds hzΩ)
    have hcomp := iteratedFDeriv_comp (i := m) hf_at hΨinv_at (WithTop.coe_le_coe.mpr le_top)
    have hq_fun : pt_extSeries S hf (sys.Ψinv y) = ftaylorSeries ℝ f (sys.Ψinv y) :=
      funext fun j => pt_extSeries_eq S hf j hzΩ
    change (pt_extSeries S hf (sys.Ψinv y)).taylorComp (ftaylorSeries ℝ sys.Ψinv y) m =
      iteratedFDeriv ℝ m (f ∘ sys.Ψinv) y
    rw [hq_fun, ← hcomp]

private lemma pt_tildeVec_smooth_of_vanish {n p' q' : ℕ} (S : Setting n)
    (sys : AdmissibleSystem S) {O K : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (hK_comp : IsCompact K) (hKO : K ⊆ O) {u : PQForm n p' q'}
    (hu : SmoothUpToBoundaryW9 S.Ω O u) (hvan : ∀ z ∈ closure S.Ω, z ∉ K → u z = 0)
    (a : FormIdx n p' q') :
    SmoothOnHalfSpaceW9 Set.univ (tildeVec sys u a) ∧
      HasCompactSupport (tildeVec sys u a) ∧
      tsupport (tildeVec sys u a) ⊆ sys.Ψ '' K := by
  let K' : Set (C87.ChartSpace n) := sys.Ψ '' K
  have hK'_comp : IsCompact K' :=
    hK_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hKO.trans hO_sub))
  have hK'_sub : K' ⊆ sys.Ψ '' O := Set.image_mono hKO
  have hvan_chart : ∀ y, y ∉ K' → tildeVec sys u a y = 0 := by
    intro y hyK'
    rcases a with ⟨I, J⟩
    unfold tildeVec tildeCoeff
    by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
    · simp only [hy, and_self, ↓reduceIte]
      have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
      have hzcl : sys.Ψinv y ∈ closure S.Ω := by
        refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr ?_
        rw [sys.r_Ψinv hy.1]
        exact hy.2
      have hznotK : sys.Ψinv y ∉ K := fun hzK =>
        hyK' ⟨sys.Ψinv y, hzK, sys.right_inv hy.1⟩
      have hu0 : u (sys.Ψinv y) = 0 := hvan (sys.Ψinv y) hzcl hznotK
      simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff, hu0]
    · simp only [hy, ↓reduceIte]
  have hts : tsupport (tildeVec sys u a) ⊆ K' := by
    refine closure_minimal (fun y hy => ?_) hK'_comp.isClosed
    rw [Function.mem_support] at hy
    by_contra hyK'
    exact hy (hvan_chart y hyK')
  have hcs : HasCompactSupport (tildeVec sys u a) :=
    HasCompactSupport.of_support_subset_isCompact hK'_comp ((subset_tsupport _).trans hts)
  have hc_sm : SmoothUpToBoundaryW9 S.Ω O (sys.coeffIJ u a.1 a.2) :=
    pt_smoothUpToBoundaryW9_coeffIJ S sys hO hO_sub hu a.1 a.2
  have h_pull : SmoothOnHalfSpaceW9 (sys.Ψ '' O)
      (fun y => sys.coeffIJ u a.1 a.2 (sys.Ψinv y)) :=
    pt_smoothOnHalfSpaceW9_comp_Ψinv S sys hO hO_sub hc_sm
  have h_eq : Set.EqOn (fun y => sys.coeffIJ u a.1 a.2 (sys.Ψinv y)) (tildeVec sys u a)
      ((sys.Ψ '' O) ∩ closure (C87.halfSpaceOpen (2 * n - 1))) := by
    intro y hy
    rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)] at hy
    have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hy.1
    rcases a with ⟨I, J⟩
    simp only [tildeVec, tildeCoeff, hyUc, show y.2 ≤ 0 from hy.2, and_self, ↓reduceIte]
  have h_open : IsOpen (sys.Ψ '' O) := pt_isOpen_image_of_subset sys hO hO_sub
  have h_sm : SmoothOnHalfSpaceW9 Set.univ (tildeVec sys u a) := fun k =>
    pt_ckInterClosureW9_univ_of_vanish (C87.isOpen_halfSpaceOpen (2 * n - 1)) h_open
      hK'_comp.isClosed hK'_sub (pt_ckInterClosureW9_congr (C87.isOpen_halfSpaceOpen (2 * n - 1))
        h_open h_eq (h_pull k)) hvan_chart
  exact ⟨h_sm, hcs, hts⟩

private lemma pt_zetaForm_mem_DpqW9 {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hq1 : 1 ≤ q) (hqn : q ≤ n) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n p q} (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (hnorm : ∀ z ∈ frontier S.Ω ∩ O, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      S.normalIdx ∈ J.1 → sys.coeffIJ u I J z = 0)
    {ζ : Cn n → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ O) :
    W9.zetaForm ζ u ∈ DpqW9 S O p q := by
  rw [mem_DpqW9_iff_sys sys hO_sub]
  have hsm_O : SmoothUpToBoundaryW9 S.Ω O (W9.zetaForm ζ u) :=
    pt_smoothUpToBoundaryW9_zetaForm S hO hζ_cd hu
  have hvan : ∀ z, z ∉ tsupport ζ → W9.zetaForm ζ u z = 0 := by
    intro z hz
    simp [W9.zetaForm, image_eq_zero_of_notMem_tsupport hz]
  have hsm_univ : SmoothOnClosureW9 S.Ω (W9.zetaForm ζ u) := fun k =>
    pt_ckInterClosureW9_univ_of_vanish S.isOpen_Ω hO (isClosed_tsupport ζ) hζ_sub (hsm_O k) hvan
  refine ⟨hq1, hqn, hsm_univ, ?_, fun z hz I J hmemJ => ?_⟩
  · refine ⟨tsupport ζ ∩ closure S.Ω, hζ_cs.isCompact.inter_right isClosed_closure,
      Set.inter_subset_inter_left (closure S.Ω) hζ_sub, fun z hzcl hzK => ?_⟩
    exact hvan z (fun h => hzK ⟨h, hzcl⟩)
  · have hcoeff : sys.coeffIJ (W9.zetaForm ζ u) I J z = (ζ z : ℂ) * sys.coeffIJ u I J z := by
      simp only [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
      change FormFiber.coeff (C87.frameCoeff _ ((ζ z : ℂ) • u z)) I J = _
      rw [C87.frameCoeff_smul]
      rfl
    rw [hcoeff, hnorm z hz I J hmemJ, mul_zero]

private lemma pt_smoothOnHalfSpaceW9_of_contDiff {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : C87.ChartSpace n → F} (hf : ContDiff ℝ ∞ f) :
    SmoothOnHalfSpaceW9 Set.univ f := by
  intro k
  refine ⟨(hf.of_le (by simp)).contDiffOn, hf.continuous.continuousOn, fun m _ _ => ?_⟩
  exact ⟨iteratedFDeriv ℝ m f, (hf.continuous_iteratedFDeriv (by simp)).continuousOn,
    fun _ _ => rfl⟩

private lemma pt_smoothOnHalfSpaceW9_mul {n : ℕ} {f₁ f₂ : C87.ChartSpace n → ℂ}
    (hf₁ : SmoothOnHalfSpaceW9 Set.univ f₁) (hf₂ : SmoothOnHalfSpaceW9 Set.univ f₂) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => f₁ y * f₂ y) :=
  fun k => pt_ckInterClosureW9_bilinear (C87.isOpen_halfSpaceOpen (2 * n - 1)) isOpen_univ k
    (ContinuousLinearMap.mul ℝ ℂ) (hf₁ k) (hf₂ k)

private lemma pt_smoothHalfSpace_of_smoothOnHalfSpaceW9 {n : ℕ}
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    Catlin.Standard.FourierSobolev.SmoothHalfSpace f := by
  intro k
  obtain ⟨hcd, hcont, hder⟩ := hf k
  have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C87.halfSpaceOpen]
  have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) =
      Set.univ ×ˢ Set.Iic (0 : ℝ) := by
    rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)]
    ext y; simp [C87.halfSpaceClosed]
  refine ⟨?_, ?_, ?_⟩
  · rwa [← hopen]
  · rwa [← hclosed]
  · intro m hm1 hmk
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
    refine ⟨Dm, ?_, ?_⟩
    · rwa [← hclosed]
    · intro y hy
      exact hDm_eq y (hopen ▸ hy)

private lemma pt_exists_contDiff_eqOn_halfSpace {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    ∃ G : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ G ∧ Set.EqOn G f (HalfSpace n) := by
  obtain ⟨G, hG_cd, hG_eq⟩ :=
    Catlin.Standard.FourierSobolev.seeley_prod (pt_smoothHalfSpace_of_smoothOnHalfSpaceW9 hf)
  refine ⟨G, hG_cd, fun y hy => hG_eq ⟨Set.mem_univ _, hy⟩⟩

private lemma pt_contDiffOn_ofCoeff {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {c : PQForm n p' q'} (hc : ContDiffOn ℝ ∞ c sys.Uc) :
    ContDiffOn ℝ ∞ (sys.ofCoeff c) sys.Uc := by
  rw [PQForm.contDiffOn_iff_coeff]
  intro I J
  have hω : ∀ a i : Fin n, ContDiffOn ℝ ∞ (fun z => sys.coframe a z i) sys.Uc := fun a i =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_coframe a) i
  have hcIJ : ∀ (I' : MultiIdx n p') (J' : MultiIdx n q'),
      ContDiffOn ℝ ∞ (PQForm.coeff c I' J') sys.Uc := fun I' J' =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hc (I', J')
  have hdet1 : ∀ I' : MultiIdx n p',
      ContDiffOn ℝ ∞
        (fun z => ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det)
        sys.Uc := by
    intro I'
    have heq :
        (fun z => ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p'),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin p', sys.coframe (I'.toTuple (σ k)) z (I.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [coframeMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hω _ _)
  have hdet2 : ∀ J' : MultiIdx n q',
      ContDiffOn ℝ ∞
        (fun z => (((coframeMatrix (fun a => sys.coframe a z)).map conj).submatrix
          J'.toTuple J.toTuple).det) sys.Uc := by
    intro J'
    have heq :
        (fun z => (((coframeMatrix (fun a => sys.coframe a z)).map conj).submatrix
            J'.toTuple J.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin q'),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin q', conj (sys.coframe (J'.toTuple (σ k)) z (J.toTuple k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [coframeMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => Complex.conjCLE.contDiff.comp_contDiffOn (hω _ _))
  have hsum_cd : ContDiffOn ℝ ∞
      (fun z => ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
        PQForm.coeff c I' J' z *
          ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det *
          (((coframeMatrix (fun a => sys.coframe a z)).map conj).submatrix
            J'.toTuple J.toTuple).det) sys.Uc :=
    ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
      ((hcIJ I' J').mul (hdet1 I')).mul (hdet2 J')
  refine hsum_cd.congr fun z hz => ?_
  have hdet_ne : (coframeMatrix (fun a => sys.coframe a z)).det ≠ 0 :=
    (sys.orthonormal_coframe z hz).det_coframeMatrix_ne_zero
  have hinv_eq : (C87.frameMatrix (fun a => sys.L a z))⁻¹ =
      coframeMatrix (fun a => sys.coframe a z) := by
    change (C87.frameMatrix (dualFrameAt (fun a => sys.coframe a z)))⁻¹ = _
    rw [frameMatrix_dualFrameAt, Matrix.nonsing_inv_nonsing_inv _ hdet_ne.isUnit]
  change FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z) (c z)) I J = _
  simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, hinv_eq]
  rfl

private lemma pt_untildifyForm_apply_of_mem {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q') {z : Cn n} (hz : z ∈ sys.Uc) :
    untildifyForm sys f z =
      sys.ofCoeff (PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) z := by
  unfold untildifyForm
  split_ifs
  rfl

private lemma pt_untildifyForm_apply_of_notMem {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q') {z : Cn n} (hz : z ∉ sys.Uc) :
    untildifyForm sys f z = 0 := by
  unfold untildifyForm
  split_ifs
  rfl

private lemma pt_coeffIJ_untildifyForm {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q') {z : Cn n} (hz : z ∈ sys.Uc)
    (I : MultiIdx n p') (J : MultiIdx n q') :
    sys.coeffIJ (untildifyForm sys f) I J z = f (I, J) (sys.Ψ z) := by
  change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z) (untildifyForm sys f z)) I J = _
  rw [pt_untildifyForm_apply_of_mem sys f hz]
  change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z)
    (C87.ofFrameCoeff (fun b => sys.L b z)
      (PQForm.ofCoeff (fun I' J' w => f (I', J') (sys.Ψ w)) z))) I J = _
  rw [C87.frameCoeff_ofFrameCoeff (sys.orthonormal_L hz).det_frameMatrix_ne_zero]
  exact congrFun (PQForm.coeff_ofCoeff (fun I' J' w => f (I', J') (sys.Ψ w)) I J) z

private lemma pt_tildeVec_untildifyForm {n p' q' : ℕ} {S : Setting n}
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
  rw [hdef, pt_coeffIJ_untildifyForm sys f hzUc I J, sys.right_inv hyUc]

private lemma pt_tildeVec_eq_of_mem {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (u : PQForm n p' q') (a : FormIdx n p' q')
    {y : C87.ChartSpace n} (hyUc : y ∈ sys.Ψ '' sys.Uc) (hy_le : y.2 ≤ 0) :
    tildeVec sys u a y = sys.coeffIJ u a.1 a.2 (sys.Ψinv y) := by
  unfold tildeVec tildeCoeff
  split_ifs with h
  · rfl
  · exact absurd ⟨hyUc, hy_le⟩ h

private lemma pt_tildeVec_eq_zero_of_notMem {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (u : PQForm n p' q') (a : FormIdx n p' q')
    {y : C87.ChartSpace n} (hyUc : y ∉ sys.Ψ '' sys.Uc) :
    tildeVec sys u a y = 0 := by
  unfold tildeVec tildeCoeff
  split_ifs with h
  · exact absurd h.1 hyUc
  · rfl

private lemma pt_untildifyForm_mem_DpqW9 {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hq1 : 1 ≤ q) (hqn : q ≤ n) {O : Set (Cn n)} (_hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (f : ChartVec n p q)
    (hf_sm : ∀ a : FormIdx n p q, SmoothOnHalfSpaceW9 Set.univ (f a))
    {Kc : Set (C87.ChartSpace n)} (hKc_comp : IsCompact Kc) (hKc_sub : Kc ⊆ sys.Ψ '' O)
    (hf_van : ∀ a : FormIdx n p q, ∀ y, y ∉ Kc → f a y = 0)
    (hf_norm : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      S.normalIdx ∈ J.1 → ∀ x' : C87.TangentialSpace (2 * n - 1), f (I, J) (x', 0) = 0) :
    untildifyForm sys f ∈ DpqW9 S O p q := by
  classical
  rw [mem_DpqW9_iff_sys sys hO_sub]
  have hex : ∀ a : FormIdx n p q,
      ∃ G : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ G ∧ Set.EqOn G (f a) (HalfSpace n) :=
    fun a => pt_exists_contDiff_eqOn_halfSpace (hf_sm a)
  let cExt' : PQForm n p q := PQForm.ofCoeff fun I J z => (hex (I, J)).choose (sys.Ψ z)
  let uExt : PQForm n p q := sys.ofCoeff cExt'
  have hcExt'_cd : ContDiffOn ℝ ∞ cExt' sys.Uc := by
    rw [PQForm.contDiffOn_iff_coeff]
    intro I J
    have hcoeff : PQForm.coeff cExt' I J = fun z => (hex (I, J)).choose (sys.Ψ z) :=
      PQForm.coeff_ofCoeff _ I J
    rw [hcoeff]
    exact (hex (I, J)).choose_spec.1.comp_contDiffOn sys.smooth_Ψ
  have huExt_cd : ContDiffOn ℝ ∞ uExt sys.Uc := pt_contDiffOn_ofCoeff sys hcExt'_cd
  have huExt_sm : SmoothUpToBoundaryW9 S.Ω sys.Uc uExt :=
    pt_smoothUpToBoundaryW9_of_contDiffOn sys.isOpen_Uc huExt_cd
  have heq_cl : Set.EqOn uExt (untildifyForm sys f) (sys.Uc ∩ closure S.Ω) := by
    intro z ⟨hzUc, hzcl⟩
    have hyH : sys.Ψ z ∈ HalfSpace n := by
      change (sys.Ψ z).2 ≤ 0
      rw [sys.last_eq_r z hzUc]
      exact (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mp hzcl
    have hc_eq : cExt' z = PQForm.ofCoeff (fun I J w => f (I, J) (sys.Ψ w)) z := by
      apply FormFiber.ext
      intro I J
      rw [show FormFiber.coeff (cExt' z) I J = PQForm.coeff cExt' I J z from rfl,
        congrFun (PQForm.coeff_ofCoeff _ I J) z]
      change (hex (I, J)).choose (sys.Ψ z) =
        PQForm.coeff (PQForm.ofCoeff (fun I J w => f (I, J) (sys.Ψ w))) I J z
      rw [congrFun (PQForm.coeff_ofCoeff _ I J) z]
      exact (hex (I, J)).choose_spec.2 hyH
    rw [pt_untildifyForm_apply_of_mem sys f hzUc]
    exact congrArg (C87.ofFrameCoeff (fun a => sys.L a z)) hc_eq
  have hsm_Uc : SmoothUpToBoundaryW9 S.Ω sys.Uc (untildifyForm sys f) := fun k =>
    pt_ckInterClosureW9_congr S.isOpen_Ω sys.isOpen_Uc heq_cl (huExt_sm k)
  let Kz : Set (Cn n) := sys.Ψinv '' Kc
  have hKc_Uc : Kc ⊆ sys.Ψ '' sys.Uc := hKc_sub.trans (Set.image_mono hO_sub)
  have hKz_comp : IsCompact Kz :=
    hKc_comp.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hKc_Uc)
  have hKz_O : Kz ⊆ O := by
    rintro z ⟨y, hyKc, rfl⟩
    rcases hKc_sub hyKc with ⟨z₀, hz₀O, hyz₀⟩
    rw [← hyz₀, sys.left_inv z₀ (hO_sub hz₀O)]
    exact hz₀O
  have hKz_Uc : Kz ⊆ sys.Uc := hKz_O.trans hO_sub
  have hvan_z : ∀ z, z ∉ Kz → untildifyForm sys f z = 0 := by
    intro z hzKz
    by_cases hzUc : z ∈ sys.Uc
    · have hyKc : sys.Ψ z ∉ Kc := fun hy =>
        hzKz ⟨sys.Ψ z, hy, sys.left_inv z hzUc⟩
      have hc0 : (PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) z = 0 := by
        apply FormFiber.ext
        intro I J
        change PQForm.coeff (PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) I J z = 0
        rw [congrFun (PQForm.coeff_ofCoeff _ I J) z]
        exact hf_van (I, J) (sys.Ψ z) hyKc
      rw [pt_untildifyForm_apply_of_mem sys f hzUc]
      change C87.ofFrameCoeff (fun a => sys.L a z)
        ((PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) z) = 0
      rw [hc0]
      apply FormFiber.ext
      intro I J
      simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_zero,
        zero_mul, Finset.sum_const_zero]
    · exact pt_untildifyForm_apply_of_notMem sys f hzUc
  have hsm_univ : SmoothOnClosureW9 S.Ω (untildifyForm sys f) := fun k =>
    pt_ckInterClosureW9_univ_of_vanish S.isOpen_Ω sys.isOpen_Uc hKz_comp.isClosed hKz_Uc
      (hsm_Uc k) hvan_z
  refine ⟨hq1, hqn, hsm_univ, ?_, fun z hz I J hmemJ => ?_⟩
  · refine ⟨Kz ∩ closure S.Ω, hKz_comp.inter_right isClosed_closure,
      Set.inter_subset_inter_left (closure S.Ω) hKz_O, fun z hzcl hzK => ?_⟩
    exact hvan_z z (fun h => hzK ⟨h, hzcl⟩)
  · have hzUc : z ∈ sys.Uc := hO_sub hz.2
    have hΨ2 : (sys.Ψ z).2 = 0 := by
      rw [sys.last_eq_r z hzUc]
      exact (S.mem_frontier_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mp hz.1
    rw [pt_coeffIJ_untildifyForm sys f hzUc I J,
      show sys.Ψ z = ((sys.Ψ z).1, (0 : ℝ)) from Prod.ext rfl hΨ2]
    exact hf_norm I J hmemJ (sys.Ψ z).1

private lemma pt_contDiff_tildeZeta {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc) {ζ : Cn n → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ O) :
    ContDiff ℝ ∞ (tildeZeta sys ζ) := by
  let K' : Set (C87.ChartSpace n) := sys.Ψ '' tsupport ζ
  have hK_Uc : tsupport ζ ⊆ sys.Uc := hζ_sub.trans hO_sub
  have hK'_comp : IsCompact K' :=
    hζ_cs.isCompact.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK_Uc)
  have hcov : sys.Ψ '' sys.Uc ∪ K'ᶜ = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hy : y ∈ K'
    · exact Or.inl (Set.image_mono hK_Uc hy)
    · exact Or.inr hy
  have h1 : ContDiffOn ℝ ∞ (tildeZeta sys ζ) (sys.Ψ '' sys.Uc) :=
    (hζ_cd.comp_contDiffOn sys.smooth_Ψinv).congr fun y hy => by
      simp [tildeZeta, hy]
  have h2 : ContDiffOn ℝ ∞ (tildeZeta sys ζ) K'ᶜ :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun y hy => by
      by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
      · have hznot : sys.Ψinv y ∉ tsupport ζ := fun h =>
          hy ⟨sys.Ψinv y, h, sys.right_inv hyUc⟩
        simp [tildeZeta, hyUc, image_eq_zero_of_notMem_tsupport hznot]
      · simp [tildeZeta, hyUc]
  exact contDiff_of_contDiffOn_union_of_isOpen h1 h2 hcov sys.isOpen_image
    hK'_comp.isClosed.isOpen_compl

private lemma pt_sum_range_two_mul_eq (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), g i = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

private lemma pt_cnToChart_norm_sq {n : ℕ} (hn : 1 ≤ n) (v : Cn n) :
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
    pt_sum_range_two_mul_eq]

private lemma pt_integral_set_eq_chart {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {A : Set (Cn n)} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ sys.Uc) (I : Cn n → ℂ) :
    (∫ z in A, I z ∂S.dVg) =
      ∫ y in sys.Ψ '' A, I (sys.Ψinv y) * (sys.tildeKappa y : ℂ) := by
  have hmp : MeasureTheory.MeasurePreserving (C87.cnToChartCLE S.hn)
      (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) MeasureTheory.volume :=
    Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq _ (pt_cnToChart_norm_sq S.hn)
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

private lemma pt_integrableOn_halfSpace_of_continuousOn_compactSupport {n : ℕ}
    {h : C87.ChartSpace n → ℂ} (hcont : ContinuousOn h (HalfSpace n))
    (hcs : HasCompactSupport h) :
    MeasureTheory.IntegrableOn h (HalfSpace n) MeasureTheory.volume := by
  let K : Set (C87.ChartSpace n) := tsupport h
  have hHK : IsCompact (HalfSpace n ∩ K) :=
    hcs.isCompact.inter_left (C87.isClosed_halfSpaceClosed (2 * n - 1))
  have hi1 : MeasureTheory.IntegrableOn h (HalfSpace n ∩ K) MeasureTheory.volume :=
    (hcont.mono Set.inter_subset_left).integrableOn_compact hHK
  have hi2 : MeasureTheory.IntegrableOn h (HalfSpace n \ K) MeasureTheory.volume := by
    refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
      (s := HalfSpace n \ K)).congr_fun (fun y hy => ?_)
      ((C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet.diff
        (isClosed_tsupport h).measurableSet)
    exact (image_eq_zero_of_notMem_tsupport hy.2).symm
  rw [← Set.inter_union_sdiff (HalfSpace n) K]
  exact hi1.union hi2

private lemma pt_memLp_two_halfSpace_of_continuousOn_compactSupport {n : ℕ}
    {h : C87.ChartSpace n → ℂ} (hcont : ContinuousOn h (HalfSpace n))
    (hcs : HasCompactSupport h) :
    MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable h
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    hcont.aestronglyMeasurable (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  let K : Set (C87.ChartSpace n) := tsupport h
  have hHK : IsCompact (HalfSpace n ∩ K) :=
    hcs.isCompact.inter_left (C87.isClosed_halfSpaceClosed (2 * n - 1))
  have hsq_cont : ContinuousOn (fun y => ‖h y‖ ^ 2) (HalfSpace n) :=
    (hcont.norm).pow 2
  have hi1 : MeasureTheory.IntegrableOn (fun y => ‖h y‖ ^ 2)
      (HalfSpace n ∩ K) MeasureTheory.volume :=
    (hsq_cont.mono Set.inter_subset_left).integrableOn_compact hHK
  have hi2 : MeasureTheory.IntegrableOn (fun y => ‖h y‖ ^ 2)
      (HalfSpace n \ K) MeasureTheory.volume := by
    refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
      (s := HalfSpace n \ K)).congr_fun (fun y hy => ?_)
      ((C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet.diff
        (isClosed_tsupport h).measurableSet)
    simp [image_eq_zero_of_notMem_tsupport hy.2]
  change MeasureTheory.IntegrableOn (fun y => ‖h y‖ ^ 2) (HalfSpace n) MeasureTheory.volume
  rw [← Set.inter_union_sdiff (HalfSpace n) K]
  exact hi1.union hi2

private lemma pt_setIntegral_halfSpaceOpen_eq_halfSpace {n : ℕ}
    (F : C87.ChartSpace n → ℂ) :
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

end PtestformsHelpers

/-- [c83:aux:W9-P-testforms] For `s ≥ 0` and `1 ≤ k ≤ m`, `ζ̃_k W̃, ζ̃_k ṽ ∈ C_c^∞(ℍ)`, `P W ∈ 𝒟^{p,q}(V)`, `P^* P W ∈ 𝒟^{p,q}(S_σ)`, `(P u, w)_g = (u, P^* w)_g` for smooth compactly supported chart forms supported in `Ψ(B_{2 R₁})`, and `ζ₀ W, ζ₀² W ∈ 𝒟^{p,q}(S_σ)`. -/
theorem Ptestforms {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ) :
    (∀ {s : ℝ} {k : ℕ}, 0 ≤ s → 1 ≤ k → k ≤ m →
      (∀ a : FormIdx n p q,
        SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a) ∧
          HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a)) ∧
      (∀ a : FormIdx n p (q - 1),
        SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a) ∧
          HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a)) ∧
      ao.PW s k ∈ DpqW9 fs.st.S fs.st.V p q ∧
      ao.PStar s k (ao.PW s k) ∈ DpqW9 fs.st.S (fs.shellS σ) p q ∧
      ∀ {p' q' : ℕ} (u w : PQForm n p' q'),
        (∀ a : FormIdx n p' q',
          SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k u) a) ∧
            HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm k u) a)) →
        (∀ a : FormIdx n p' q',
          SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys w a) ∧
            HasCompactSupport (tildeVec fs.st.stdSys w a) ∧
            tsupport (tildeVec fs.st.stdSys w a) ⊆
              fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * fs.st.R1)) →
        fs.st.S.l2Inner (formOpP fs.st.stdSys ac.chi (ao.tildeZetaFn k) s u) w =
          fs.st.S.l2Inner u (ao.PStar s k w)) ∧
    (∀ a : FormIdx n p q,
      SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm 0 ao.W) a) ∧
        HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm 0 ao.W) a)) ∧
    (∀ a : FormIdx n p (q - 1),
      SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm 0 ao.v) a) ∧
        HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm 0 ao.v) a)) ∧
    ao.zetaForm 0 ao.W ∈ DpqW9 fs.st.S (fs.shellS σ) p q ∧
    W9.zetaForm (fun z => (ao.zeta 0 z) ^ 2) ao.W ∈ DpqW9 fs.st.S (fs.shellS σ) p q := by
  have hS_open : IsOpen (fs.shellS σ) :=
    isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ
  have hS_sub : fs.shellS σ ⊆ fs.st.stdSys.Uc := ao.hσ.shellS_subset_Uc
  -- Step 1: `W`, `v` are smooth on `S_σ ∩ Ω̄` and `ζ_k ∈ C_c^∞(S_σ)`, so `ζ̃_k W̃, ζ̃_k ṽ ∈ C_c^∞(ℍ)`
  -- and `(ζ̃_k W̃)_{IJ}(·, 0) = 0` for `n ∈ J` (`0 ≤ k ≤ m`).
  have step1 : ∀ {k : ℕ}, k ≤ m →
      (∀ a : FormIdx n p q,
        SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a) ∧
          HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a)) ∧
      (∀ a : FormIdx n p (q - 1),
        SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a) ∧
          HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a)) ∧
      (∀ (I : MultiIdx n p) (J : MultiIdx n q),
        fs.st.S.normalIdx ∈ J.1 →
          ∀ x' : C87.TangentialSpace (2 * n - 1),
            tildeVec fs.st.stdSys (ao.zetaForm k ao.W) (I, J) (x', 0) = 0) := by
    intro k hk
    have hζ_sm := ao.smooth_zeta k hk
    have hζ_cs := ao.compactSupport_zeta k hk
    have hζ_sub := ao.tsupport_zeta_sub k hk
    have hW_sm : SmoothUpToBoundaryW9 fs.st.S.Ω (fs.shellS σ) (ao.zetaForm k ao.W) :=
      pt_smoothUpToBoundaryW9_zetaForm fs.st.S hS_open hζ_sm ao.smooth_W_shell
    have hv_sm : SmoothUpToBoundaryW9 fs.st.S.Ω (fs.shellS σ) (ao.zetaForm k ao.v) :=
      pt_smoothUpToBoundaryW9_zetaForm fs.st.S hS_open hζ_sm ao.smooth_v_shell
    have hW_van : ∀ z ∈ closure fs.st.S.Ω, z ∉ tsupport (ao.zeta k) →
        ao.zetaForm k ao.W z = 0 := fun z _ hz => by
      simp [ampObjects.zetaForm, W9.zetaForm, image_eq_zero_of_notMem_tsupport hz]
    have hv_van : ∀ z ∈ closure fs.st.S.Ω, z ∉ tsupport (ao.zeta k) →
        ao.zetaForm k ao.v z = 0 := fun z _ hz => by
      simp [ampObjects.zetaForm, W9.zetaForm, image_eq_zero_of_notMem_tsupport hz]
    refine ⟨fun a => ?_, fun a => ?_, fun I J hmemJ x' => ?_⟩
    · exact ⟨(pt_tildeVec_smooth_of_vanish fs.st.S fs.st.stdSys hS_open hS_sub hζ_cs.isCompact
          hζ_sub hW_sm hW_van a).1,
        (pt_tildeVec_smooth_of_vanish fs.st.S fs.st.stdSys hS_open hS_sub hζ_cs.isCompact
          hζ_sub hW_sm hW_van a).2.1⟩
    · exact ⟨(pt_tildeVec_smooth_of_vanish fs.st.S fs.st.stdSys hS_open hS_sub hζ_cs.isCompact
          hζ_sub hv_sm hv_van a).1,
        (pt_tildeVec_smooth_of_vanish fs.st.S fs.st.stdSys hS_open hS_sub hζ_cs.isCompact
          hζ_sub hv_sm hv_van a).2.1⟩
    · simp only [tildeVec, tildeCoeff]
      split_ifs with hy
      · have hzUc : fs.st.stdSys.Ψinv (x', 0) ∈ fs.st.stdSys.Uc :=
          fs.st.stdSys.mapsTo_Ψinv hy.1
        have hzr : fs.st.S.r (fs.st.stdSys.Ψinv (x', 0)) = 0 := by
          rw [fs.st.stdSys.r_Ψinv hy.1]
        have hzfr : fs.st.stdSys.Ψinv (x', 0) ∈ frontier fs.st.S.Ω :=
          (fs.st.S.mem_frontier_iff_of_mem_Vr (fs.st.stdSys.Uc_sub_Vr hzUc)).mpr hzr
        by_cases hzs : fs.st.stdSys.Ψinv (x', 0) ∈ fs.shellS σ
        · have hcoeff : fs.st.stdSys.coeffIJ (ao.zetaForm k ao.W) I J (fs.st.stdSys.Ψinv (x', 0)) =
              (ao.zeta k (fs.st.stdSys.Ψinv (x', 0)) : ℂ) *
                fs.st.stdSys.coeffIJ ao.W I J (fs.st.stdSys.Ψinv (x', 0)) := by
            simp only [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, ampObjects.zetaForm]
            change FormFiber.coeff (C87.frameCoeff _ ((ao.zeta k _ : ℂ) • ao.W _)) I J = _
            rw [C87.frameCoeff_smul]
            rfl
          rw [hcoeff, ao.normal_vanish_W_shell _ ⟨hzfr, hzs⟩ I J hmemJ, mul_zero]
        · have hznot : fs.st.stdSys.Ψinv (x', 0) ∉ tsupport (ao.zeta k) :=
            fun h => hzs (hζ_sub h)
          have h0 : ao.zetaForm k ao.W (fs.st.stdSys.Ψinv (x', 0)) = 0 := by
            simp [ampObjects.zetaForm, W9.zetaForm, image_eq_zero_of_notMem_tsupport hznot]
          simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff, h0]
      · rfl
  -- Step 2: `Λ^s (ζ̃_k W̃)` is smooth on `ℍ` with vanishing normal components at `t = 0`;
  -- multiplying by `χ` gives an element of `C_c^∞(ℍ)` supported in `supp χ ⊆ Ψ(B_{2 R₁}) ⊆ Ψ(V)`.
  have step2 : ∀ {s : ℝ} {k : ℕ}, 0 ≤ s → 1 ≤ k → k ≤ m →
      ∀ a : FormIdx n p q,
        SmoothOnHalfSpaceW9 Set.univ
            (chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW a) ∧
          HasCompactSupport (chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW a) ∧
          tsupport (chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW a) ⊆ tsupport ac.chi ∧
          (fs.st.S.normalIdx ∈ a.2.1 →
            ∀ x' : C87.TangentialSpace (2 * n - 1),
              chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW a (x', 0) = 0) := by
    intro s k _ _ hkm a
    let g : C87.ChartSpace n → ℂ := tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a
    have hg_eq : (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildeW a w) = g := by
      funext w
      exact (tildeVec_zetaForm fs.st.stdSys (ao.zeta k) ao.W a w).symm
    obtain ⟨hg_sm, hg_cs⟩ := (step1 hkm).1 a
    have hg_supp : ∃ K : Set (C87.ChartSpace n),
        IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → g y = 0 :=
      ⟨tsupport g, hg_cs.isCompact, fun y _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    have hfb := (fourierBasic (n := n) s 0 0).2.2.2 g hg_sm hg_supp
    have hΛ_sm : SmoothOnHalfSpaceW9 Set.univ (tangentialBessel s g) := hfb.1
    have hΛ_zero := hfb.2.2.2.2.2.2.2
    have hchi_sm : SmoothOnHalfSpaceW9 Set.univ (fun y => (ac.chi y : ℂ)) :=
      pt_smoothOnHalfSpaceW9_of_contDiff (Complex.ofRealCLM.contDiff.comp ac.smooth_chi)
    have hP_eq : chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW a =
        fun y => (ac.chi y : ℂ) * tangentialBessel s g y := by
      funext y
      simp only [chartOpP, hg_eq]
    have hP_sm : SmoothOnHalfSpaceW9 Set.univ
        (chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW a) := by
      rw [hP_eq]
      exact pt_smoothOnHalfSpaceW9_mul hchi_sm hΛ_sm
    have hP_ts : tsupport (chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW a) ⊆ tsupport ac.chi := by
      refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ac.chi)
      rw [Function.mem_support] at hy
      by_contra hnot
      apply hy
      simp [chartOpP, image_eq_zero_of_notMem_tsupport hnot]
    have hP_cs : HasCompactSupport (chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW a) :=
      HasCompactSupport.of_support_subset_isCompact ac.compactSupport_chi.isCompact
        ((subset_tsupport _).trans hP_ts)
    refine ⟨hP_sm, hP_cs, hP_ts, fun hmem x' => ?_⟩
    rcases a with ⟨I, J⟩
    have hg_zero : ∀ x'' : C87.TangentialSpace (2 * n - 1), g (x'', 0) = 0 :=
      (step1 hkm).2.2 I J hmem
    rw [hP_eq]
    dsimp only
    rw [hΛ_zero hg_zero x', mul_zero]
  -- Step 3: Hence `P W ∈ 𝒟^{p,q}(V)` and `P^* P W ∈ 𝒟^{p,q}(S_σ)`.
  have step3 : ∀ {s : ℝ} {k : ℕ}, 0 ≤ s → 1 ≤ k → k ≤ m →
      ao.PW s k ∈ DpqW9 fs.st.S fs.st.V p q ∧
        ao.PStar s k (ao.PW s k) ∈ DpqW9 fs.st.S (fs.shellS σ) p q := by
    intro s k hs hk1 hkm
    obtain ⟨_, _, _, _, _, _, hV_open, hV_Uc, _⟩ := fs.st.subelliptic_V
    have hPW : ao.PW s k ∈ DpqW9 fs.st.S fs.st.V p q := by
      refine pt_untildifyForm_mem_DpqW9 fs.st.S fs.st.stdSys fs.st.hq_pos fs.st.hq_le
        hV_open hV_Uc (chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW)
        (fun a => (step2 hs hk1 hkm a).1) ac.compactSupport_chi.isCompact
        ac.tsupport_chi_sub_V (fun a y hy => ?_) (fun I J hmem x' =>
          (step2 hs hk1 hkm (I, J)).2.2.2 hmem x')
      simp [chartOpP, image_eq_zero_of_notMem_tsupport hy]
    refine ⟨hPW, ?_⟩
    let fP := chartOpP ac.chi (ao.tildeZetaFn k) s ao.tildeW
    have hPW_tilde_eq : ∀ a : FormIdx n p q,
        Set.EqOn (tildeVec fs.st.stdSys (ao.PW s k) a) (fP a) (HalfSpace n) := by
      intro a y hyH
      by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
      · exact pt_tildeVec_untildifyForm fs.st.stdSys fP a hyUc hyH
      · have hnot : y ∉ tsupport ac.chi := fun h =>
          hyUc ((ac.tsupport_chi_sub_V.trans (Set.image_mono hV_Uc)) h)
        have h1 : tildeVec fs.st.stdSys (ao.PW s k) a y = 0 := by
          rcases a with ⟨I, J⟩
          unfold tildeVec tildeCoeff
          split_ifs with h
          · exact absurd h.1 hyUc
          · rfl
        have h2 : fP a y = 0 := by
          simp [fP, chartOpP, image_eq_zero_of_notMem_tsupport hnot]
        rw [h1, h2]
    have hPW_tilde_sm : ∀ a : FormIdx n p q,
        SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.PW s k) a) := fun a k' =>
      pt_ckInterClosureW9_congr (C87.isOpen_halfSpaceOpen (2 * n - 1)) isOpen_univ
        (fun y hy => by
          rw [Set.univ_inter, closure_halfSpaceOpen_eq_closed (2 * n - 1)] at hy
          exact (hPW_tilde_eq a hy).symm)
        ((step2 hs hk1 hkm a).1 k')
    have hchiKappa_cd : ContDiff ℝ ∞
        (fun w => ((ac.chi w * fs.st.stdSys.tildeKappa w : ℝ) : ℂ)) := by
      have heq : (fun w => ((ac.chi w * fs.st.stdSys.tildeKappa w : ℝ) : ℂ)) =
          tildeChiMul ac.chi (fun w => (fs.st.stdSys.tildeKappa w : ℂ)) := by
        funext w; simp [tildeChiMul]
      rw [heq]
      exact contDiff_tildeChiMul ac.smooth_chi fs.st.stdSys.isOpen_image
        (ac.tsupport_chi_sub_V.trans (Set.image_mono hV_Uc))
        (Complex.ofRealCLM.contDiff.comp_contDiffOn fs.st.stdSys.contDiffOn_tildeKappa)
    have htz_cd : ContDiff ℝ ∞ (ao.tildeZetaFn k) :=
      pt_contDiff_tildeZeta fs.st.stdSys hS_sub (ao.smooth_zeta k hkm)
        (ao.compactSupport_zeta k hkm) (ao.tsupport_zeta_sub k hkm)
    have htzKappa_cd : ContDiff ℝ ∞
        (fun y => (((fs.st.stdSys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℝ) : ℂ)) := by
      have heq : (fun y => (((fs.st.stdSys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℝ) : ℂ)) =
          tildeChiMul (ao.tildeZetaFn k) (fun y => Complex.ofReal ((fs.st.stdSys.tildeKappa y)⁻¹)) := by
        funext y; simp [tildeChiMul]; ring
      rw [heq]
      have hk_inv : ContDiffOn ℝ ∞ (fun y => Complex.ofReal ((fs.st.stdSys.tildeKappa y)⁻¹))
          (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          (fs.st.stdSys.contDiffOn_tildeKappa.inv fun y hy => (fs.st.stdSys.tildeKappa_pos hy).ne')
      exact contDiff_tildeChiMul htz_cd fs.st.stdSys.isOpen_image
        ((ao.tsupport_tildeZeta_sub_shellS hkm).trans (Set.image_mono hS_sub)) hk_inv
    let fStar := chartOpPStar fs.st.stdSys ac.chi (ao.tildeZetaFn k) s
      (tildeVec fs.st.stdSys (ao.PW s k))
    have hfStar_sm : ∀ a : FormIdx n p q, SmoothOnHalfSpaceW9 Set.univ (fStar a) := by
      intro a
      let h : C87.ChartSpace n → ℂ := fun w =>
        ((ac.chi w * fs.st.stdSys.tildeKappa w : ℝ) : ℂ) * tildeVec fs.st.stdSys (ao.PW s k) a w
      have hh_sm : SmoothOnHalfSpaceW9 Set.univ h :=
        pt_smoothOnHalfSpaceW9_mul (pt_smoothOnHalfSpaceW9_of_contDiff hchiKappa_cd)
          (hPW_tilde_sm a)
      have hh_supp : ∃ K : Set (C87.ChartSpace n),
          IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → h y = 0 :=
        ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun y _ hy => by
          simp [h, image_eq_zero_of_notMem_tsupport hy]⟩
      have hΛh_sm : SmoothOnHalfSpaceW9 Set.univ (tangentialBessel s h) :=
        ((fourierBasic (n := n) s 0 0).2.2.2 h hh_sm hh_supp).1
      exact pt_smoothOnHalfSpaceW9_mul (pt_smoothOnHalfSpaceW9_of_contDiff htzKappa_cd) hΛh_sm
    have hfStar_van : ∀ a : FormIdx n p q, ∀ y, y ∉ tsupport (ao.tildeZetaFn k) → fStar a y = 0 := by
      intro a y hy
      simp [fStar, chartOpPStar, image_eq_zero_of_notMem_tsupport hy]
    have hfStar_norm : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        fs.st.S.normalIdx ∈ J.1 →
          ∀ x' : C87.TangentialSpace (2 * n - 1), fStar (I, J) (x', 0) = 0 := by
      intro I J hmem x'
      let h : C87.ChartSpace n → ℂ := fun w =>
        ((ac.chi w * fs.st.stdSys.tildeKappa w : ℝ) : ℂ) *
          tildeVec fs.st.stdSys (ao.PW s k) (I, J) w
      have hh_zero : ∀ x'' : C87.TangentialSpace (2 * n - 1), h (x'', 0) = 0 := by
        intro x''
        have hyH : ((x'', (0 : ℝ)) : C87.ChartSpace n) ∈ HalfSpace n := show (0 : ℝ) ≤ 0 from le_rfl
        have heq := hPW_tilde_eq (I, J) hyH
        have hf0 := (step2 hs hk1 hkm (I, J)).2.2.2 hmem x''
        dsimp only [h]
        rw [heq]
        change _ * fP (I, J) (x'', 0) = 0
        rw [show fP (I, J) (x'', 0) = 0 from hf0, mul_zero]
      have hΛ0 := ((fourierBasic (n := n) s 0 0).2.2.2 h
        (pt_smoothOnHalfSpaceW9_mul (pt_smoothOnHalfSpaceW9_of_contDiff hchiKappa_cd)
          (hPW_tilde_sm (I, J)))
        ⟨tsupport ac.chi, ac.compactSupport_chi.isCompact, fun y _ hy => by
          simp [h, image_eq_zero_of_notMem_tsupport hy]⟩).2.2.2.2.2.2.2 hh_zero x'
      change (((fs.st.stdSys.tildeKappa (x', 0))⁻¹ * ao.tildeZetaFn k (x', 0) : ℝ) : ℂ) *
          tangentialBessel s h (x', 0) = 0
      rw [hΛ0, mul_zero]
    have htz_comp : IsCompact (tsupport (ao.tildeZetaFn k)) := by
      let K' := fs.st.stdSys.Ψ '' tsupport (ao.zeta k)
      have hK_Uc : tsupport (ao.zeta k) ⊆ fs.st.stdSys.Uc :=
        (ao.tsupport_zeta_sub k hkm).trans hS_sub
      have hK'_comp : IsCompact K' :=
        (ao.compactSupport_zeta k hkm).isCompact.image_of_continuousOn
          (fs.st.stdSys.smooth_Ψ.continuousOn.mono hK_Uc)
      have hsub : Function.support (ao.tildeZetaFn k) ⊆ K' := by
        intro y hy
        rw [Function.mem_support] at hy
        by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
        · have hne : ao.zeta k (fs.st.stdSys.Ψinv y) ≠ 0 := by
            simpa [ampObjects.tildeZetaFn, tildeZeta, hyUc] using hy
          exact ⟨fs.st.stdSys.Ψinv y, subset_tsupport _ (Function.mem_support.mpr hne),
            fs.st.stdSys.right_inv hyUc⟩
        · exact absurd (by simp [ampObjects.tildeZetaFn, tildeZeta, hyUc]) hy
      exact hK'_comp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsub hK'_comp.isClosed)
    exact pt_untildifyForm_mem_DpqW9 fs.st.S fs.st.stdSys fs.st.hq_pos fs.st.hq_le
      hS_open hS_sub fStar hfStar_sm htz_comp (ao.tsupport_tildeZeta_sub_shellS hkm)
      hfStar_van hfStar_norm
  -- Step 4: `(P u, w)_g = (u, P^* w)_g` via `dV_g = κ̃ dy`, orthonormal frame, and symmetry of `Λ^s`.
  have step4 : ∀ {s : ℝ} {k : ℕ}, 0 ≤ s → 1 ≤ k → k ≤ m →
      ∀ {p' q' : ℕ} (u w : PQForm n p' q'),
        (∀ a : FormIdx n p' q',
          SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k u) a) ∧
            HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm k u) a)) →
        (∀ a : FormIdx n p' q',
          SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys w a) ∧
            HasCompactSupport (tildeVec fs.st.stdSys w a) ∧
            tsupport (tildeVec fs.st.stdSys w a) ⊆
              fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * fs.st.R1)) →
        fs.st.S.l2Inner (formOpP fs.st.stdSys ac.chi (ao.tildeZetaFn k) s u) w =
          fs.st.S.l2Inner u (ao.PStar s k w) := by
    intro s k _ _ hkm p' q' u w hu hw
    let sys := fs.st.stdSys
    let S := fs.st.S
    let f : ChartVec n p' q' := fun a => tildeVec sys (ao.zetaForm k u) a
    let g : ChartVec n p' q' := fun a y =>
      ((ac.chi y * sys.tildeKappa y : ℝ) : ℂ) * tildeVec sys w a y
    have hf_eq : ∀ a y, (ao.tildeZetaFn k y : ℂ) * tildeVec sys u a y = f a y := fun a y =>
      (tildeVec_zetaForm sys (ao.zeta k) u a y).symm
    obtain ⟨_, _, _, _, _, _, _, hV_Uc, _⟩ := fs.st.subelliptic_V
    have hchi_Uc : tsupport ac.chi ⊆ sys.Ψ '' sys.Uc :=
      ac.tsupport_chi_sub_V.trans (Set.image_mono hV_Uc)
    have hchiKappa_cd : ContDiff ℝ ∞ (fun w => ((ac.chi w * sys.tildeKappa w : ℝ) : ℂ)) := by
      have heq : (fun w => ((ac.chi w * sys.tildeKappa w : ℝ) : ℂ)) =
          tildeChiMul ac.chi (fun w => (sys.tildeKappa w : ℂ)) := by
        funext w; simp [tildeChiMul]
      rw [heq]
      exact contDiff_tildeChiMul ac.smooth_chi sys.isOpen_image hchi_Uc
        (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa)
    have hf_supp : ∀ a, ∃ K : Set (C87.ChartSpace n),
        IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f a y = 0 := fun a =>
      ⟨tsupport (f a), (hu a).2.isCompact, fun y _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    have hg_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (g a) := fun a =>
      pt_smoothOnHalfSpaceW9_mul (pt_smoothOnHalfSpaceW9_of_contDiff hchiKappa_cd) (hw a).1
    have hg_cs : ∀ a, HasCompactSupport (g a) := fun a =>
      HasCompactSupport.of_support_subset_isCompact ac.compactSupport_chi.isCompact
        (fun y hy => by
          rw [Function.mem_support] at hy
          by_contra hnot
          apply hy
          simp [g, image_eq_zero_of_notMem_tsupport hnot])
    have hg_supp : ∀ a, ∃ K : Set (C87.ChartSpace n),
        IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → g a y = 0 := fun a =>
      ⟨tsupport (g a), (hg_cs a).isCompact, fun y _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    have hfb_f := fun a => (fourierBasic (n := n) s 0 0).2.2.2 (f a) (hu a).1 (hf_supp a)
    have hfb_g := fun a => (fourierBasic (n := n) s 0 0).2.2.2 (g a) (hg_sm a) (hg_supp a)
    have hΩUc_meas : MeasurableSet (S.Ω ∩ sys.Uc) := (S.isOpen_Ω.inter sys.isOpen_Uc).measurableSet
    have hΨΩUc_eq : sys.Ψ '' (S.Ω ∩ sys.Uc) = sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n := by
      simpa [HalfSpaceOpen, C87.halfSpaceOpen] using sys.image_inter_Ω
    have hH_op_meas : MeasurableSet (HalfSpaceOpen n) :=
      (C87.isOpen_halfSpaceOpen (2 * n - 1)).measurableSet
    have hΨ_op_meas : MeasurableSet (sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n) :=
      (sys.isOpen_image.inter (C87.isOpen_halfSpaceOpen (2 * n - 1))).measurableSet
    let Pu := formOpP sys ac.chi (ao.tildeZetaFn k) s u
    let PSw := ao.PStar s k w
    have hlhs : S.l2Inner Pu w =
        ∑ a : FormIdx n p' q', ∫ y in HalfSpace n,
          tangentialBessel s (f a) y * starRingEnd ℂ (g a y) := by
      have hsub : S.l2Inner Pu w =
          ∫ z in S.Ω ∩ sys.Uc, S.fiberInner z (Pu z) (w z) ∂S.dVg := by
        unfold Setting.l2Inner
        rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet,
          ← MeasureTheory.integral_indicator hΩUc_meas]
        congr 1
        funext z
        by_cases hzΩ : z ∈ S.Ω
        · by_cases hzUc : z ∈ sys.Uc
          · simp [hzΩ, hzUc]
          · have hPu0 : Pu z = 0 := pt_untildifyForm_apply_of_notMem sys _ hzUc
            simp [hzΩ, hzUc, hPu0, Setting.fiberInner, C87.fiberMetricInner_zero_left]
        · simp [hzΩ]
      rw [hsub, pt_integral_set_eq_chart sys hΩUc_meas Set.inter_subset_right, hΨΩUc_eq]
      have hint_eq : (∫ y in sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n,
            S.fiberInner (sys.Ψinv y) (Pu (sys.Ψinv y)) (w (sys.Ψinv y)) * (sys.tildeKappa y : ℂ)) =
          ∫ y in sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n,
            ∑ a : FormIdx n p' q', tangentialBessel s (f a) y * starRingEnd ℂ (g a y) := by
        refine MeasureTheory.setIntegral_congr_fun
          (sys.isOpen_image.inter (C87.isOpen_halfSpaceOpen (2 * n - 1))).measurableSet fun y hy => ?_
        have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
        have hy_le : y.2 ≤ 0 := le_of_lt hy.2
        rw [sys.fiberInner_eq_orthoInner _ _ hzUc]
        change C87.orthoInner (sys.formCoeff Pu (sys.Ψinv y)) (sys.formCoeff w (sys.Ψinv y)) *
            (sys.tildeKappa y : ℂ) = _
        unfold C87.orthoInner
        rw [Finset.sum_mul]
        simp_rw [Finset.sum_mul]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        have h1 : FormFiber.coeff (sys.formCoeff Pu (sys.Ψinv y)) I J =
            (ac.chi y : ℂ) * tangentialBessel s (f (I, J)) y := by
          change sys.coeffIJ Pu I J (sys.Ψinv y) = _
          simp only [Pu, formOpP]
          rw [pt_coeffIJ_untildifyForm sys _ hzUc I J, sys.right_inv hy.1]
          simp only [chartOpP]
          congr 2
          funext w'
          exact hf_eq (I, J) w'
        have h2 : FormFiber.coeff (sys.formCoeff w (sys.Ψinv y)) I J = tildeVec sys w (I, J) y := by
          change sys.coeffIJ w I J (sys.Ψinv y) = _
          exact (pt_tildeVec_eq_of_mem sys w (I, J) hy.1 hy_le).symm
        rw [h1, h2]
        simp only [g, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      have hext : (∫ y in sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n,
            ∑ a : FormIdx n p' q', tangentialBessel s (f a) y * starRingEnd ℂ (g a y)) =
          ∫ y in HalfSpaceOpen n,
            ∑ a : FormIdx n p' q', tangentialBessel s (f a) y * starRingEnd ℂ (g a y) := by
        rw [← MeasureTheory.integral_indicator hΨ_op_meas,
          ← MeasureTheory.integral_indicator hH_op_meas]
        congr 1
        funext y
        by_cases hyH : y ∈ HalfSpaceOpen n
        · by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
          · simp [hyH, hyUc]
          · have hg0 : ∀ a, g a y = 0 := fun a => by
              simp [g, pt_tildeVec_eq_zero_of_notMem sys w a hyUc]
            simp [hyH, hyUc, hg0]
        · simp [hyH]
      have hint_term : ∀ a ∈ (Finset.univ : Finset (FormIdx n p' q')),
          MeasureTheory.IntegrableOn (fun y => tangentialBessel s (f a) y * starRingEnd ℂ (g a y))
            (HalfSpace n) MeasureTheory.volume := by
        intro a _
        have hc1 : ContinuousOn (tangentialBessel s (f a)) (HalfSpace n) := by
          simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using ((hfb_f a).1 0).2.1
        have hc2 : ContinuousOn (g a) (HalfSpace n) := by
          simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using ((hg_sm a) 0).2.1
        have hcs_prod : HasCompactSupport (fun y => tangentialBessel s (f a) y * starRingEnd ℂ (g a y)) :=
          HasCompactSupport.of_support_subset_isCompact (hg_cs a).isCompact fun y hy => by
            rw [Function.mem_support] at hy
            by_contra hnot
            apply hy
            simp [image_eq_zero_of_notMem_tsupport hnot]
        exact pt_integrableOn_halfSpace_of_continuousOn_compactSupport
          (hc1.mul (Complex.conjCLE.continuous.comp_continuousOn hc2)) hcs_prod
      rw [hint_eq, hext, pt_setIntegral_halfSpaceOpen_eq_halfSpace,
        MeasureTheory.integral_finsetSum _ hint_term]
    have hrhs : S.l2Inner u PSw =
        ∑ a : FormIdx n p' q', ∫ y in HalfSpace n,
          f a y * starRingEnd ℂ (tangentialBessel s (g a) y) := by
      have hsub : S.l2Inner u PSw =
          ∫ z in S.Ω ∩ sys.Uc, S.fiberInner z (u z) (PSw z) ∂S.dVg := by
        unfold Setting.l2Inner
        rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet,
          ← MeasureTheory.integral_indicator hΩUc_meas]
        congr 1
        funext z
        by_cases hzΩ : z ∈ S.Ω
        · by_cases hzUc : z ∈ sys.Uc
          · simp [hzΩ, hzUc]
          · have hPSw0 : PSw z = 0 := pt_untildifyForm_apply_of_notMem sys _ hzUc
            simp [hzΩ, hzUc, hPSw0, Setting.fiberInner, C87.fiberMetricInner_zero_right]
        · simp [hzΩ]
      rw [hsub, pt_integral_set_eq_chart sys hΩUc_meas Set.inter_subset_right, hΨΩUc_eq]
      have hint_eq : (∫ y in sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n,
            S.fiberInner (sys.Ψinv y) (u (sys.Ψinv y)) (PSw (sys.Ψinv y)) * (sys.tildeKappa y : ℂ)) =
          ∫ y in sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n,
            ∑ a : FormIdx n p' q', f a y * starRingEnd ℂ (tangentialBessel s (g a) y) := by
        refine MeasureTheory.setIntegral_congr_fun
          (sys.isOpen_image.inter (C87.isOpen_halfSpaceOpen (2 * n - 1))).measurableSet fun y hy => ?_
        have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
        have hy_le : y.2 ≤ 0 := le_of_lt hy.2
        have hκ_pos : 0 < sys.tildeKappa y := sys.tildeKappa_pos hy.1
        rw [sys.fiberInner_eq_orthoInner _ _ hzUc]
        change C87.orthoInner (sys.formCoeff u (sys.Ψinv y)) (sys.formCoeff PSw (sys.Ψinv y)) *
            (sys.tildeKappa y : ℂ) = _
        unfold C87.orthoInner
        rw [Finset.sum_mul]
        simp_rw [Finset.sum_mul]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        have h1 : FormFiber.coeff (sys.formCoeff u (sys.Ψinv y)) I J = tildeVec sys u (I, J) y := by
          change sys.coeffIJ u I J (sys.Ψinv y) = _
          exact (pt_tildeVec_eq_of_mem sys u (I, J) hy.1 hy_le).symm
        have h2 : FormFiber.coeff (sys.formCoeff PSw (sys.Ψinv y)) I J =
            (((sys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℝ) : ℂ) *
              tangentialBessel s (g (I, J)) y := by
          change sys.coeffIJ PSw I J (sys.Ψinv y) = _
          simp only [PSw, ampObjects.PStar, formOpPStar]
          rw [pt_coeffIJ_untildifyForm sys _ hzUc I J, sys.right_inv hy.1]
          simp only [chartOpPStar]
          dsimp only [g, sys]
        rw [h1, h2]
        simp only [map_mul, Complex.conj_ofReal]
        simp only [Complex.ofReal_mul, Complex.ofReal_inv]
        have hκ_ne : (sys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
        calc tildeVec sys u (I, J) y *
              (((sys.tildeKappa y : ℂ)⁻¹ * (ao.tildeZetaFn k y : ℂ)) *
                starRingEnd ℂ (tangentialBessel s (g (I, J)) y)) * (sys.tildeKappa y : ℂ)
            = ((ao.tildeZetaFn k y : ℂ) * tildeVec sys u (I, J) y) *
                starRingEnd ℂ (tangentialBessel s (g (I, J)) y) *
                ((sys.tildeKappa y : ℂ) * (sys.tildeKappa y : ℂ)⁻¹) := by ring
          _ = f (I, J) y * starRingEnd ℂ (tangentialBessel s (g (I, J)) y) * 1 := by
                rw [hf_eq (I, J) y, mul_inv_cancel₀ hκ_ne]
          _ = f (I, J) y * starRingEnd ℂ (tangentialBessel s (g (I, J)) y) := mul_one _
      have hext : (∫ y in sys.Ψ '' sys.Uc ∩ HalfSpaceOpen n,
            ∑ a : FormIdx n p' q', f a y * starRingEnd ℂ (tangentialBessel s (g a) y)) =
          ∫ y in HalfSpaceOpen n,
            ∑ a : FormIdx n p' q', f a y * starRingEnd ℂ (tangentialBessel s (g a) y) := by
        rw [← MeasureTheory.integral_indicator hΨ_op_meas,
          ← MeasureTheory.integral_indicator hH_op_meas]
        congr 1
        funext y
        by_cases hyH : y ∈ HalfSpaceOpen n
        · by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
          · simp [hyH, hyUc]
          · have hf0 : ∀ a, f a y = 0 := fun a => by
              simp [f, pt_tildeVec_eq_zero_of_notMem sys (ao.zetaForm k u) a hyUc]
            simp [hyH, hyUc, hf0]
        · simp [hyH]
      have hint_term : ∀ a ∈ (Finset.univ : Finset (FormIdx n p' q')),
          MeasureTheory.IntegrableOn (fun y => f a y * starRingEnd ℂ (tangentialBessel s (g a) y))
            (HalfSpace n) MeasureTheory.volume := by
        intro a _
        have hc1 : ContinuousOn (f a) (HalfSpace n) := by
          simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using ((hu a).1 0).2.1
        have hc2 : ContinuousOn (tangentialBessel s (g a)) (HalfSpace n) := by
          simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using ((hfb_g a).1 0).2.1
        have hcs_prod : HasCompactSupport (fun y => f a y * starRingEnd ℂ (tangentialBessel s (g a) y)) :=
          HasCompactSupport.of_support_subset_isCompact (hu a).2.isCompact fun y hy => by
            rw [Function.mem_support] at hy
            by_contra hnot
            have hfy0 : f a y = 0 := image_eq_zero_of_notMem_tsupport hnot
            exact hy (by simp [hfy0])
        exact pt_integrableOn_halfSpace_of_continuousOn_compactSupport
          (hc1.mul (Complex.conjCLE.continuous.comp_continuousOn hc2)) hcs_prod
      rw [hint_eq, hext, pt_setIntegral_halfSpaceOpen_eq_halfSpace,
        MeasureTheory.integral_finsetSum _ hint_term]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc_f : ContinuousOn (f a) (HalfSpace n) := by
      simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using ((hu a).1 0).2.1
    have hc_g : ContinuousOn (g a) (HalfSpace n) := by
      simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using ((hg_sm a) 0).2.1
    have hc_Λf : ContinuousOn (tangentialBessel s (f a)) (HalfSpace n) := by
      simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using ((hfb_f a).1 0).2.1
    have hc_Λg : ContinuousOn (tangentialBessel s (g a)) (HalfSpace n) := by
      simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using ((hfb_g a).1 0).2.1
    have hmlp_f := pt_memLp_two_halfSpace_of_continuousOn_compactSupport hc_f (hu a).2
    have hmlp_g := pt_memLp_two_halfSpace_of_continuousOn_compactSupport hc_g (hg_cs a)
    have hfin_f : scalarTangentialNorm s (f a) < ⊤ := (hfb_f a).2.2.2.2.1 s
    have hfin_g : scalarTangentialNorm s (g a) < ⊤ := (hfb_g a).2.2.2.2.1 s
    have hasm_f : MeasureTheory.AEStronglyMeasurable (tangentialBessel s (f a))
        (MeasureTheory.volume.restrict (HalfSpace n)) :=
      hc_Λf.aestronglyMeasurable (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
    have hasm_g : MeasureTheory.AEStronglyMeasurable (tangentialBessel s (g a))
        (MeasureTheory.volume.restrict (HalfSpace n)) :=
      hc_Λg.aestronglyMeasurable (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
    exact ((fourierBasic (n := n) s 0 0).2.2.1 (f a) (g a) hmlp_f hmlp_g).2
      hfin_f hfin_g |>.2 hasm_f hasm_g
  -- Step 5: `ζ₀ W, ζ₀² W ∈ 𝒟^{p,q}(S_σ)`.
  have step5 :
      ao.zetaForm 0 ao.W ∈ DpqW9 fs.st.S (fs.shellS σ) p q ∧
        W9.zetaForm (fun z => (ao.zeta 0 z) ^ 2) ao.W ∈ DpqW9 fs.st.S (fs.shellS σ) p q := by
    have hk0 : 0 ≤ m := Nat.zero_le m
    have hζ0_sm := ao.smooth_zeta 0 hk0
    have hζ0_cs := ao.compactSupport_zeta 0 hk0
    have hζ0_sub := ao.tsupport_zeta_sub 0 hk0
    have hζsq_sm : ContDiff ℝ ∞ (fun z => (ao.zeta 0 z) ^ 2) := hζ0_sm.pow 2
    have hζsq_sub : tsupport (fun z => (ao.zeta 0 z) ^ 2) ⊆ tsupport (ao.zeta 0) := by
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
      rw [Function.mem_support] at hz
      exact subset_tsupport _ (Function.mem_support.mpr fun h0 => hz (by simp [h0]))
    have hζsq_cs : HasCompactSupport (fun z => (ao.zeta 0 z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hζ0_cs.isCompact
        ((subset_tsupport _).trans hζsq_sub)
    refine ⟨?_, ?_⟩
    · exact pt_zetaForm_mem_DpqW9 fs.st.S fs.st.stdSys fs.st.hq_pos fs.st.hq_le hS_open hS_sub
        ao.smooth_W_shell ao.normal_vanish_W_shell hζ0_sm hζ0_cs hζ0_sub
    · exact pt_zetaForm_mem_DpqW9 fs.st.S fs.st.stdSys fs.st.hq_pos fs.st.hq_le hS_open hS_sub
        ao.smooth_W_shell ao.normal_vanish_W_shell hζsq_sm hζsq_cs (hζsq_sub.trans hζ0_sub)
  refine ⟨fun {s k} hs hk1 hkm => ?_, (step1 (Nat.zero_le m)).1, (step1 (Nat.zero_le m)).2.1,
    step5.1, step5.2⟩
  obtain ⟨hW, hv, _⟩ := step1 hkm
  obtain ⟨hPW, hPPW⟩ := step3 hs hk1 hkm
  exact ⟨hW, hv, hPW, hPPW, fun u w hu hw => step4 hs hk1 hkm u w hu hw⟩

end Catlin.C83.W9
