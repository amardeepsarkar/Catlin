import Catlin.C83.W9a.Subelliptic
import Catlin.C83.W9a.BidegreeParameter
import Catlin.C83.W9a.FrameTheta
import Catlin.Cited.W9Friedrichs
import Catlin.Cited.SmoothUrysohn
import Catlin.Cited.W9Seeley
import Catlin.Cited.FundamentalLemma
import Catlin.Standard.FourierSobolev.W9KohnNirenberg

set_option autoImplicit false

open scoped ContDiff ComplexConjugate BigOperators Topology
open Catlin

namespace Catlin.C83.W9

section DomAdjointHelpers

variable {n p q : ℕ}

private lemma da_isOpen_image_of_subset {S : Setting n} (sys : AdmissibleSystem S)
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

private lemma da_mapsTo_Ψinv_cl {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc) :
    Set.MapsTo sys.Ψinv ({y : C87.ChartSpace n | y.2 ≤ 0} ∩ sys.Ψ '' O) (O ∩ closure S.Ω) := by
  rintro y ⟨hy_le, ⟨z, hzO, rfl⟩⟩
  have hzUc : z ∈ sys.Uc := hO_sub hzO
  have hzq : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z hzUc
  refine ⟨by rw [hzq]; exact hzO, ?_⟩
  rw [hzq]
  refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr ?_
  rw [← sys.last_eq_r z hzUc]
  exact hy_le

private lemma da_mapsTo_Ψinv_op {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc) :
    Set.MapsTo sys.Ψinv ({y : C87.ChartSpace n | y.2 < 0} ∩ sys.Ψ '' O) (O ∩ S.Ω) := by
  rintro y ⟨hy_lt, ⟨z, hzO, rfl⟩⟩
  have hzUc : z ∈ sys.Uc := hO_sub hzO
  have hzq : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z hzUc
  refine ⟨by rw [hzq]; exact hzO, ?_⟩
  rw [hzq]
  refine (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc)).mpr ?_
  rw [← sys.last_eq_r z hzUc]
  exact hy_lt

private lemma da_ckInterClosureW9_of_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k l : ℕ} (hkl : k ≤ l) {I O : Set E} {f : E → F}
    (hf : CkInterClosureW9 l I O f) : CkInterClosureW9 k I O f := by
  refine ⟨hf.1.of_le (by exact_mod_cast hkl), hf.2.1, fun m hm1 hmk => ?_⟩
  exact hf.2.2 m hm1 (hmk.trans hkl)

private lemma da_ckInterClosureW9_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {f g : E → F}
    (hf : CkInterClosureW9 k I O f) (hg : CkInterClosureW9 k I O g) :
    CkInterClosureW9 k I O (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun m hm1 hmk => ?_⟩
  obtain ⟨Df, hDf_cont, hDf_eq⟩ := hf.2.2 m hm1 hmk
  obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨fun x => Df x + Dg x, hDf_cont.add hDg_cont, fun x hx => ?_⟩
  have hf_at : ContDiffAt ℝ k f x :=
    hf.1.contDiffAt ((hO.inter hI).mem_nhds hx)
  have hg_at : ContDiffAt ℝ k g x :=
    hg.1.contDiffAt ((hO.inter hI).mem_nhds hx)
  have hf_m : ContDiffAt ℝ m f x := hf_at.of_le (by exact_mod_cast hmk)
  have hg_m : ContDiffAt ℝ m g x := hg_at.of_le (by exact_mod_cast hmk)
  change Df x + Dg x = iteratedFDeriv ℝ m (f + g) x
  rw [hDf_eq x hx, hDg_eq x hx, iteratedFDeriv_add_apply hf_m hg_m]

private lemma da_ckInterClosureW9_fderiv {E F : Type*}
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
  have hD₁_cd : ContDiffOn ℝ k D₁ (O ∩ I) := by
    have hfd : ContDiffOn ℝ k (fderiv ℝ f) (O ∩ I) :=
      hf.1.fderiv_of_isOpen (hO.inter hI) (by simp)
    exact hfd.congr hD₁_eq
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

private lemma da_ckInterClosureW9_bilinear {E : Type}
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
    obtain ⟨D₁, hD₁_eq, hD₁_ck⟩ := da_ckInterClosureW9_fderiv hI hO hf₁
    obtain ⟨D₂, hD₂_eq, hD₂_ck⟩ := da_ckInterClosureW9_fderiv hI hO hf₂
    let B₁ : G₁ →L[ℝ] (E →L[ℝ] G₂) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₂ G₃).comp B
    let B₂ : G₂ →L[ℝ] (E →L[ℝ] G₁) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₁ G₃).comp B.flip
    have hterm1 : CkInterClosureW9 k I O (fun x => B₁ (f₁ x) (D₂ x)) :=
      ih B₁ (da_ckInterClosureW9_of_le (Nat.le_succ k) hf₁) hD₂_ck
    have hterm2 : CkInterClosureW9 k I O (fun x => B₂ (f₂ x) (D₁ x)) :=
      ih B₂ (da_ckInterClosureW9_of_le (Nat.le_succ k) hf₂) hD₁_ck
    have hsum : CkInterClosureW9 k I O (fun x => B₁ (f₁ x) (D₂ x) + B₂ (f₂ x) (D₁ x)) :=
      da_ckInterClosureW9_add hI hO hterm1 hterm2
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

private lemma da_smoothUpToBoundaryW9_bilinear {G₁ G₂ G₃ : Type}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {f₁ : Cn n → G₁} {f₂ : Cn n → G₂}
    (hf₁ : SmoothUpToBoundaryW9 Ω O f₁) (hf₂ : SmoothUpToBoundaryW9 Ω O f₂) :
    SmoothUpToBoundaryW9 Ω O (fun z => B (f₁ z) (f₂ z)) :=
  fun k => da_ckInterClosureW9_bilinear hΩ hO k B (hf₁ k) (hf₂ k)

private lemma da_smoothUpToBoundaryW9_mul {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    {f₁ f₂ : Cn n → ℂ} (hf₁ : SmoothUpToBoundaryW9 Ω O f₁) (hf₂ : SmoothUpToBoundaryW9 Ω O f₂) :
    SmoothUpToBoundaryW9 Ω O (fun z => f₁ z * f₂ z) :=
  da_smoothUpToBoundaryW9_bilinear hΩ hO (ContinuousLinearMap.mul ℝ ℂ) hf₁ hf₂

private lemma da_smoothUpToBoundaryW9_of_contDiffOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hO : IsOpen O) {f : Cn n → F} (hf : ContDiffOn ℝ ∞ f O) :
    SmoothUpToBoundaryW9 Ω O f := by
  intro k
  have hOcl : O ∩ closure Ω ⊆ O := Set.inter_subset_left
  have hOop : O ∩ Ω ⊆ O := Set.inter_subset_left
  refine ⟨(hf.of_le (by simp)).mono hOop, hf.continuousOn.mono hOcl, fun m _ _ => ?_⟩
  exact ⟨iteratedFDeriv ℝ m f, (ContinuousOn.continuousOn_iteratedFDeriv hf hO (by simp)).mono hOcl,
    fun _ _ => rfl⟩

private lemma da_smoothUpToBoundaryW9_linear {F G : Type*}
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
  change T.compContinuousMultilinearMap (Dm z) = iteratedFDeriv ℝ m (fun z => T (f z)) z
  rw [hDm_eq z hz, hev, T.iteratedFDeriv_comp_left (hf_at.of_le (by exact_mod_cast hmk)) le_rfl]

private lemma da_smoothUpToBoundaryW9_sum {ι F : Type*}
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
    exact da_ckInterClosureW9_add hΩ hO (hF a (Finset.mem_insert_self a s) k)
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) k)

private lemma da_smoothUpToBoundaryW9_coeffIJ {r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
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
    exact da_smoothUpToBoundaryW9_linear S.isOpen_Ω hO Pr hu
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
    refine da_smoothUpToBoundaryW9_of_contDiffOn hO ?_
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
    refine da_smoothUpToBoundaryW9_of_contDiffOn hO ?_
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => Complex.conjCLE.contDiff.comp_contDiffOn (hLa _ _))
  have hc : sys.coeffIJ u I J =
      fun z => ∑ I' : MultiIdx n r, ∑ J' : MultiIdx n s,
        PQForm.coeff u I' J' z *
          ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [hc]
  refine da_smoothUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun I' _ =>
    da_smoothUpToBoundaryW9_sum S.isOpen_Ω hO Finset.univ fun J' _ => ?_
  exact da_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
    (da_smoothUpToBoundaryW9_mul S.isOpen_Ω hO (huIJ I' J') (hdet1 I')) (hdet2 J')

private lemma da_smoothUpToBoundaryW9_prependNormal (S : Setting n) (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (hq : 1 ≤ q) {u : PQForm n p q} (hu : SmoothUpToBoundaryW9 S.Ω O u)
    (I : MultiIdx n p) (K : MultiIdx n (q - 1)) :
    SmoothUpToBoundaryW9 S.Ω O (C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K) := by
  classical
  by_cases hj : S.normalIdx ∈ K.1
  · have heq : C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K = (0 : Cn n → ℂ) := by
      funext z; exact prependCoeff_of_mem _ hj
    rw [heq]
    exact SmoothUpToBoundaryW9.zero S.Ω O
  · have heq : C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K =
        fun z => wedgeSign K.1 S.normalIdx *
          sys.coeffIJ u I (MultiIdx.insertPred hq S.normalIdx K hj) z := by
      funext z; exact prependCoeff_of_notMem hq _ hj
    rw [heq]
    exact da_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
      (da_smoothUpToBoundaryW9_of_contDiffOn hO contDiffOn_const)
      (da_smoothUpToBoundaryW9_coeffIJ S sys hO hO_sub hu I (MultiIdx.insertPred hq S.normalIdx K hj))

private lemma da_smoothUpToBoundaryW9_exists_derivs {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} {f : Cn n → F} (hf_sm : SmoothUpToBoundaryW9 Ω O f) (j : ℕ) :
    ∃ Dj : Cn n → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cn n) F,
      ContinuousOn Dj (O ∩ closure Ω) ∧
      ∀ z ∈ O ∩ Ω, Dj z = iteratedFDeriv ℝ j f z := by
  cases j with
  | zero =>
    refine ⟨fun z => (continuousMultilinearCurryFin0 ℝ (Cn n) F).symm (f z), ?_, ?_⟩
    · exact (continuousMultilinearCurryFin0 ℝ (Cn n) F).symm.continuous.comp_continuousOn
        hf_sm.continuousOn
    · intro z _; rfl
  | succ j' =>
    exact (hf_sm (j' + 1)).2.2 (j' + 1) (by omega) le_rfl

private noncomputable def da_smoothExtSeries {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} {f : Cn n → F} (hf_sm : SmoothUpToBoundaryW9 Ω O f) (z : Cn n) :
    FormalMultilinearSeries ℝ (Cn n) F :=
  fun j => (da_smoothUpToBoundaryW9_exists_derivs hf_sm j).choose z

private lemma da_exists_contDiff_eqOn_of_smoothUpToBoundaryW9 (S : Setting n)
    (sys : AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Cn n → F} (hf_sm : SmoothUpToBoundaryW9 S.Ω O f)
    (hf_supp : VanishesOutsideCompactInClosure S.Ω O f) :
    ∃ G : Cn n → F, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ O ∧
      Set.EqOn G f (closure S.Ω) := by
  classical
  obtain ⟨K, hK_comp, hK_sub, hK_van⟩ := hf_supp
  let H₀ : Set (C87.ChartSpace n) := {y : C87.ChartSpace n | y.2 < 0}
  let H₁ : Set (C87.ChartSpace n) := {y : C87.ChartSpace n | y.2 ≤ 0}
  let U_O : Set (C87.ChartSpace n) := sys.Ψ '' O
  let K' : Set (C87.ChartSpace n) := sys.Ψ '' K
  have hH₀_open : IsOpen H₀ := isOpen_lt continuous_snd continuous_const
  have hUO_open : IsOpen U_O := da_isOpen_image_of_subset sys hO hO_sub
  have hUO_sub : U_O ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hK_sub_O : K ⊆ O := hK_sub.trans Set.inter_subset_left
  have hK_sub_Uc : K ⊆ sys.Uc := hK_sub_O.trans hO_sub
  have hK'_comp : IsCompact K' :=
    hK_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK_sub_Uc)
  have hK'_closed : IsClosed K' := hK'_comp.isClosed
  have hK'_sub_UO : K' ⊆ U_O := Set.image_mono hK_sub_O
  have hMaps_cl : Set.MapsTo sys.Ψinv (H₁ ∩ U_O) (O ∩ closure S.Ω) :=
    da_mapsTo_Ψinv_cl sys hO_sub
  have hMaps_int : Set.MapsTo sys.Ψinv (H₀ ∩ U_O) (O ∩ S.Ω) :=
    da_mapsTo_Ψinv_op sys hO_sub
  let Fp : C87.ChartSpace n → F := fun y => if y ∈ U_O then f (sys.Ψinv y) else 0
  have hFp_eq : (∀ y ∈ U_O, Fp y = f (sys.Ψinv y)) ∧ (∀ y ∈ H₁, y ∉ K' → Fp y = 0) := by
    refine ⟨fun y hy => by simp [Fp, hy], fun y hyH₁ hyK' => ?_⟩
    by_cases hyO : y ∈ U_O
    · simp only [Fp, hyO, ↓reduceIte]
      have hzcl : sys.Ψinv y ∈ closure S.Ω := (hMaps_cl ⟨hyH₁, hyO⟩).2
      have hznotK : sys.Ψinv y ∉ K := by
        intro hzK
        apply hyK'
        exact ⟨sys.Ψinv y, hzK, sys.right_inv (hUO_sub hyO)⟩
      exact hK_van (sys.Ψinv y) hzcl hznotK
    · simp [Fp, hyO]
  have hFp_cd : ContDiffOn ℝ ∞ Fp H₀ := by
    have h1 : ContDiffOn ℝ ∞ Fp (H₀ ∩ U_O) := by
      have hcomp : ContDiffOn ℝ ∞ (f ∘ sys.Ψinv) (H₀ ∩ U_O) :=
        hf_sm.contDiffOn_inter.comp (sys.smooth_Ψinv.mono (Set.inter_subset_right.trans hUO_sub))
          hMaps_int
      exact hcomp.congr fun y hy => hFp_eq.1 y hy.2
    have h2 : ContDiffOn ℝ ∞ Fp (H₀ ∩ K'ᶜ) := by
      refine (contDiffOn_const (c := (0 : F))).congr fun y hy => ?_
      exact hFp_eq.2 y (show y.2 ≤ 0 from le_of_lt hy.1) hy.2
    have hcov : H₀ = (H₀ ∩ U_O) ∪ (H₀ ∩ K'ᶜ) := by
      ext y
      constructor
      · intro hy
        by_cases hyK' : y ∈ K'
        · exact Or.inl ⟨hy, hK'_sub_UO hyK'⟩
        · exact Or.inr ⟨hy, hyK'⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    rw [hcov]
    exact h1.union_of_isOpen h2 (hH₀_open.inter hUO_open) (hH₀_open.inter hK'_closed.isOpen_compl)
  have hFp_cont : ContinuousOn Fp H₁ := by
    intro y hyH₁
    by_cases hyO : y ∈ U_O
    · have hcomp : ContinuousOn (f ∘ sys.Ψinv) (H₁ ∩ U_O) :=
        hf_sm.continuousOn.comp (sys.smooth_Ψinv.continuousOn.mono (Set.inter_subset_right.trans hUO_sub))
          hMaps_cl
      have hcwa : ContinuousWithinAt (f ∘ sys.Ψinv) H₁ y :=
        (continuousWithinAt_inter (hUO_open.mem_nhds hyO)).mp (hcomp.continuousWithinAt ⟨hyH₁, hyO⟩)
      have hev : Fp =ᶠ[𝓝[H₁] y] (f ∘ sys.Ψinv) := by
        filter_upwards [inter_mem_nhdsWithin H₁ (hUO_open.mem_nhds hyO)] with w hw
        exact hFp_eq.1 w hw.2
      exact hcwa.congr_of_eventuallyEq hev (hFp_eq.1 y hyO)
    · have hyK' : y ∉ K' := fun h => hyO (hK'_sub_UO h)
      have hev : Fp =ᶠ[𝓝[H₁] y] fun _ => (0 : F) := by
        filter_upwards [inter_mem_nhdsWithin H₁ (hK'_closed.isOpen_compl.mem_nhds hyK')] with w hw
        exact hFp_eq.2 w hw.1 hw.2
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (hFp_eq.2 y hyH₁ hyK')
  have hFp_derivs : ∀ m : ℕ, 1 ≤ m →
      ∃ Dm : C87.ChartSpace n →
          ContinuousMultilinearMap ℝ (fun _ : Fin m => C87.ChartSpace n) F,
        ContinuousOn Dm H₁ ∧
        ∀ y : C87.ChartSpace n, y.2 < 0 → Dm y = iteratedFDeriv ℝ m Fp y := by
    intro m _
    let Dm₁ : C87.ChartSpace n → ContinuousMultilinearMap ℝ (fun _ : Fin m => C87.ChartSpace n) F :=
      fun y => (da_smoothExtSeries hf_sm (sys.Ψinv y)).taylorComp (ftaylorSeries ℝ sys.Ψinv y) m
    have hDm₁_cont : ContinuousOn Dm₁ (H₁ ∩ U_O) := by
      change ContinuousOn
        (fun y => ∑ c : OrderedFinpartition m,
          (da_smoothExtSeries hf_sm (sys.Ψinv y)).compAlongOrderedFinpartition
            (ftaylorSeries ℝ sys.Ψinv y) c) (H₁ ∩ U_O)
      refine continuousOn_finsetSum Finset.univ fun c _ => ?_
      let B := c.compAlongOrderedFinpartitionL ℝ (C87.ChartSpace n) (Cn n) F
      change ContinuousOn
        ((fun p : ((Cn n) [×c.length]→L[ℝ] F) ×
            (∀ i : Fin c.length, (C87.ChartSpace n) [×c.partSize i]→L[ℝ] Cn n) => B p.1 p.2) ∘
          fun y => (da_smoothExtSeries hf_sm (sys.Ψinv y) c.length,
            fun i => ftaylorSeries ℝ sys.Ψinv y (c.partSize i)))
        (H₁ ∩ U_O)
      refine B.continuous_uncurry_of_multilinear.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
      · exact ((da_smoothUpToBoundaryW9_exists_derivs hf_sm c.length).choose_spec.1).comp
          (sys.smooth_Ψinv.continuousOn.mono (Set.inter_subset_right.trans hUO_sub)) hMaps_cl
      · refine continuousOn_pi.mpr fun i => ?_
        exact (ContinuousOn.continuousOn_iteratedFDeriv sys.smooth_Ψinv sys.isOpen_image
          (by simp)).mono (Set.inter_subset_right.trans hUO_sub)
    have hDm₁_eq : ∀ y ∈ H₀ ∩ U_O, Dm₁ y = iteratedFDeriv ℝ m Fp y := by
      intro y hy
      have hΨinv_at : ContDiffAt ℝ ∞ sys.Ψinv y :=
        sys.smooth_Ψinv.contDiffAt (sys.isOpen_image.mem_nhds (hUO_sub hy.2))
      have hzOΩ : sys.Ψinv y ∈ O ∩ S.Ω := hMaps_int hy
      have hf_at : ContDiffAt ℝ ∞ f (sys.Ψinv y) :=
        hf_sm.contDiffOn_inter.contDiffAt ((hO.inter S.isOpen_Ω).mem_nhds hzOΩ)
      have hcomp := iteratedFDeriv_comp (i := m) hf_at hΨinv_at (WithTop.coe_le_coe.mpr le_top)
      have hq_fun : da_smoothExtSeries hf_sm (sys.Ψinv y) = ftaylorSeries ℝ f (sys.Ψinv y) :=
        funext fun j => (da_smoothUpToBoundaryW9_exists_derivs hf_sm j).choose_spec.2 _ hzOΩ
      have hF_ev : Fp =ᶠ[𝓝 y] (f ∘ sys.Ψinv) := by
        filter_upwards [hUO_open.mem_nhds hy.2] with w hw
        exact hFp_eq.1 w hw
      rw [(hF_ev.iteratedFDeriv ℝ m).eq_of_nhds, hcomp]
      change (da_smoothExtSeries hf_sm (sys.Ψinv y)).taylorComp (ftaylorSeries ℝ sys.Ψinv y) m = _
      rw [hq_fun]
    have hDm₁_zero : ∀ w ∈ H₁ ∩ U_O, w ∉ K' → Dm₁ w = 0 := by
      intro w hw hwK'
      have hU_open : IsOpen (U_O \ K') := hUO_open.sdiff hK'_closed
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open w ⟨hw.2, hwK'⟩
      let γ : ℝ → C87.ChartSpace n := fun t => (w.1, w.2 - t)
      have hγ_cont : Continuous γ := continuous_const.prodMk (continuous_const.sub continuous_id)
      have hγ_mem : ∀ t ∈ Set.Ioo (0 : ℝ) δ, γ t ∈ U_O \ K' ∧ γ t ∈ H₀ := by
        intro t ht
        have hdist : dist (γ t) w < δ := by
          rw [Prod.dist_eq]
          simp only [γ, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht.1]
          exact max_lt hδ ht.2
        have hw2 : w.2 ≤ 0 := hw.1
        refine ⟨hball hdist, ?_⟩
        change w.2 - t < 0
        linarith [hw2, ht.1]
      have hγ_tend : Filter.Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[H₁ ∩ U_O] w) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hγ0 : γ 0 = w := by ext <;> simp [γ]
          have hγ_nhds : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝 w) := by
            simpa [hγ0] using hγ_cont.continuousAt (x := (0 : ℝ)) |>.tendsto
          exact hγ_nhds.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
          obtain ⟨htU, htH₀⟩ := hγ_mem t ht
          exact ⟨show (γ t).2 ≤ 0 from le_of_lt htH₀, htU.1⟩
      have hDm₁_tend : Filter.Tendsto (Dm₁ ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 (Dm₁ w)) :=
        ((hDm₁_cont w hw).tendsto).comp hγ_tend
      have hDm₁_ev0 : (Dm₁ ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        obtain ⟨htU, htH₀⟩ := hγ_mem t ht
        rw [Function.comp_apply, hDm₁_eq (γ t) ⟨htH₀, htU.1⟩]
        have hF_ev0 : Fp =ᶠ[𝓝 (γ t)] (0 : C87.ChartSpace n → F) := by
          filter_upwards [(hH₀_open.sdiff hK'_closed).mem_nhds ⟨htH₀, htU.2⟩] with u hu
          exact hFp_eq.2 u (show u.2 ≤ 0 from le_of_lt hu.1) hu.2
        rw [(hF_ev0.iteratedFDeriv ℝ m).eq_of_nhds]
        have h0 : (0 : C87.ChartSpace n → F) = fun _ => 0 := rfl
        rw [h0]
        exact congrFun (iteratedFDeriv_const_of_ne (by omega) (0 : F)) (γ t)
      have h0_tend : Filter.Tendsto (Dm₁ ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr' hDm₁_ev0.symm
      exact tendsto_nhds_unique hDm₁_tend h0_tend
    let Dm : C87.ChartSpace n →
        ContinuousMultilinearMap ℝ (fun _ : Fin m => C87.ChartSpace n) F :=
      fun y => if y ∈ U_O then Dm₁ y else 0
    refine ⟨Dm, ?_, ?_⟩
    · intro y hyH₁
      by_cases hyO : y ∈ U_O
      · have hcwa : ContinuousWithinAt Dm₁ H₁ y :=
          (continuousWithinAt_inter (hUO_open.mem_nhds hyO)).mp (hDm₁_cont.continuousWithinAt ⟨hyH₁, hyO⟩)
        have hev : Dm =ᶠ[𝓝[H₁] y] Dm₁ := by
          filter_upwards [inter_mem_nhdsWithin H₁ (hUO_open.mem_nhds hyO)] with w hw
          simp [Dm, hw.2]
        exact hcwa.congr_of_eventuallyEq hev (by simp [Dm, hyO])
      · have hyK' : y ∉ K' := fun h => hyO (hK'_sub_UO h)
        have hDm_zero : ∀ w ∈ H₁ ∩ K'ᶜ, Dm w = 0 := by
          intro w hw
          change (if w ∈ U_O then Dm₁ w else 0) = 0
          split_ifs with hwO
          · exact hDm₁_zero w ⟨hw.1, hwO⟩ hw.2
          · rfl
        have hev : Dm =ᶠ[𝓝[H₁] y] fun _ => 0 := by
          filter_upwards [inter_mem_nhdsWithin H₁ (hK'_closed.isOpen_compl.mem_nhds hyK')] with w hw
          exact hDm_zero w hw
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (hDm_zero y ⟨hyH₁, hyK'⟩)
    · intro y hyH₀
      by_cases hyO : y ∈ U_O
      · simp only [Dm, hyO, ↓reduceIte]
        exact hDm₁_eq y ⟨hyH₀, hyO⟩
      · have hyK' : y ∉ K' := fun h => hyO (hK'_sub_UO h)
        simp only [Dm, hyO, ↓reduceIte]
        have hF_ev0 : Fp =ᶠ[𝓝 y] (0 : C87.ChartSpace n → F) := by
          filter_upwards [(hH₀_open.sdiff hK'_closed).mem_nhds ⟨hyH₀, hyK'⟩] with w hw
          exact hFp_eq.2 w (show w.2 ≤ 0 from le_of_lt hw.1) hw.2
        rw [(hF_ev0.iteratedFDeriv ℝ m).eq_of_nhds]
        have h0 : (0 : C87.ChartSpace n → F) = fun _ => 0 := rfl
        rw [h0]
        exact (congrFun (iteratedFDeriv_const_of_ne (by omega) (0 : F)) y).symm
  obtain ⟨Ftilde, hFtilde_cd, hFtilde_eq⟩ := Catlin.Cited.w9Seeley (2 * n - 1) hFp_cd hFp_cont hFp_derivs
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, -, V', _, hK'_V', hχ_one⟩ :=
    Catlin.Cited.smoothUrysohn_chartSpace hK'_comp hUO_open hK'_sub_UO
  let K_cn : Set (Cn n) := sys.Ψinv '' tsupport χ
  let G : Cn n → F := fun z => if z ∈ O then χ (sys.Ψ z) • Ftilde (sys.Ψ z) else 0
  have hK_cn_comp : IsCompact K_cn :=
    hχ_cs.isCompact.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono (hχ_ts.trans hUO_sub))
  have hK_cn_sub_O : K_cn ⊆ O := by
    rintro z ⟨y, hy, rfl⟩
    have hyO : y ∈ U_O := hχ_ts hy
    obtain ⟨w, hwO, rfl⟩ := hyO
    rwa [sys.left_inv w (hO_sub hwO)]
  have hG_cd : ContDiff ℝ ∞ G := by
    have hcov : O ∪ K_cnᶜ = Set.univ := by
      ext z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hz : z ∈ K_cn
      · exact Or.inl (hK_cn_sub_O hz)
      · exact Or.inr hz
    have hG_O : ContDiffOn ℝ ∞ G O := by
      have hprod : ContDiffOn ℝ ∞ (fun z => χ (sys.Ψ z) • Ftilde (sys.Ψ z)) O :=
        (hχ_cd.comp_contDiffOn (sys.smooth_Ψ.mono hO_sub)).smul
          (hFtilde_cd.comp_contDiffOn (sys.smooth_Ψ.mono hO_sub))
      exact hprod.congr fun z hz => by simp [G, hz]
    have hG_compl : ContDiffOn ℝ ∞ G K_cnᶜ := by
      refine (contDiffOn_const (c := (0 : F))).congr fun z hz => ?_
      change (if z ∈ O then χ (sys.Ψ z) • Ftilde (sys.Ψ z) else 0) = 0
      split_ifs with hzO
      · have hnot : sys.Ψ z ∉ tsupport χ := fun hm => hz ⟨sys.Ψ z, hm, sys.left_inv z (hO_sub hzO)⟩
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
      · rfl
    exact contDiff_of_contDiffOn_union_of_isOpen hG_O hG_compl hcov hO hK_cn_comp.isClosed.isOpen_compl
  have hG_ts : tsupport G ⊆ K_cn := by
    refine closure_minimal (fun z hz => ?_) hK_cn_comp.isClosed
    by_contra hzK
    apply hz
    change (if z ∈ O then χ (sys.Ψ z) • Ftilde (sys.Ψ z) else 0) = 0
    split_ifs with hzO
    · have hnot : sys.Ψ z ∉ tsupport χ := fun hm => hzK ⟨sys.Ψ z, hm, sys.left_inv z (hO_sub hzO)⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
    · rfl
  have hG_cs : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact hK_cn_comp (subset_closure.trans hG_ts)
  have hG_eq : Set.EqOn G f (closure S.Ω) := by
    intro z hzcl
    by_cases hzO : z ∈ O
    · have hyO : sys.Ψ z ∈ U_O := ⟨z, hzO, rfl⟩
      have hyH₁ : sys.Ψ z ∈ H₁ := by
        change (sys.Ψ z).2 ≤ 0
        rw [sys.last_eq_r z (hO_sub hzO)]
        exact (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr (hO_sub hzO))).mp hzcl
      have hFt : Ftilde (sys.Ψ z) = f z := by
        rw [hFtilde_eq hyH₁, hFp_eq.1 (sys.Ψ z) hyO, sys.left_inv z (hO_sub hzO)]
      change (if z ∈ O then χ (sys.Ψ z) • Ftilde (sys.Ψ z) else 0) = f z
      rw [ite_eq_left_iff.mpr fun hn => absurd hzO hn, hFt]
      by_cases hzK : z ∈ K
      · rw [hχ_one (sys.Ψ z) (hK'_V' ⟨z, hzK, rfl⟩), one_smul]
      · rw [hK_van z hzcl hzK, smul_zero]
    · have hznotK : z ∉ K := fun hzK => hzO (hK_sub_O hzK)
      change (if z ∈ O then χ (sys.Ψ z) • Ftilde (sys.Ψ z) else 0) = f z
      rw [ite_eq_right_iff.mpr fun h => absurd h hzO]
      exact (hK_van z hzcl hznotK).symm
  exact ⟨G, hG_cd, hG_cs, hG_ts.trans hK_cn_sub_O, hG_eq⟩

private lemma da_isWeakDbarPred_of_eqOn_closure {r : ℕ} (S : Setting n)
    {v G : PQForm n p (r - 1)} (hG_sm : ContDiff ℝ ∞ G) (heq : Set.EqOn G v (closure S.Ω)) :
    IsWeakDbarPred S v (S.dbarPred v) := by
  have hG_weak := Catlin.Cited.w9Friedrichs_isWeakDbarPred_of_c87SmoothOnClosure S
    (C87.SmoothOnClosure.of_contDiff S.Ω hG_sm)
  have heq_Ω : Set.EqOn G v S.Ω := heq.mono subset_closure
  have hdbar_eq : Set.EqOn (S.dbarPred G) (S.dbarPred v) S.Ω := by
    intro z hz
    cases r with
    | zero =>
      rw [S.dbarPred_zero_deg, S.dbarPred_zero_deg]
    | succ s =>
      apply FormFiber.ext
      intro I J
      change koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff G I (MultiIdx.erase J k.1 k.2)) z =
        koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff v I (MultiIdx.erase J k.1 k.2)) z
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dzbarLim_eq_of_mem_open S.isOpen_Ω _ _ hz, dzbarLim_eq_of_mem_open S.isOpen_Ω _ _ hz]
      have hloc : PQForm.coeff G I (MultiIdx.erase J k.1 k.2) =ᶠ[𝓝 z]
          PQForm.coeff v I (MultiIdx.erase J k.1 k.2) := by
        filter_upwards [S.isOpen_Ω.mem_nhds hz] with w hw
        exact congrArg (fun f : FormFiber n p s => FormFiber.coeff f I (MultiIdx.erase J k.1 k.2))
          (heq_Ω hw)
      simp [dzbar, dzbarDir, hloc.fderiv_eq]
  have hv_m : MemL2Form S v := by
    refine ⟨?_, ?_⟩
    · exact hG_weak.1.1.congr ((MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mpr
        (Filter.Eventually.of_forall fun z hz => heq_Ω hz))
    · exact hG_weak.1.2.congr_fun (fun z hz => by dsimp only; rw [heq_Ω hz])
        S.isOpen_Ω.measurableSet
  have hdv_m : MemL2Form S (S.dbarPred v) := by
    refine ⟨?_, ?_⟩
    · exact hG_weak.2.1.1.congr ((MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mpr
        (Filter.Eventually.of_forall fun z hz => hdbar_eq hz))
    · exact hG_weak.2.1.2.congr_fun (fun z hz => by dsimp only; rw [hdbar_eq hz])
        S.isOpen_Ω.measurableSet
  refine ⟨hv_m, hdv_m, fun I J ψ hψ => ?_⟩
  have h1 : (∫ z in S.Ω, PQForm.coeff (S.dbarPred v) I J z * ψ z) =
      ∫ z in S.Ω, PQForm.coeff (S.dbarPred G) I J z * ψ z := by
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    rw [show PQForm.coeff (S.dbarPred v) I J z = PQForm.coeff (S.dbarPred G) I J z from
      congrArg (fun f : FormFiber n p r => FormFiber.coeff f I J) (hdbar_eq hz).symm]
  have h2 : ∀ k ∈ J.1.attach,
      (∫ z in S.Ω, PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2) z * dzbar k.1 ψ z) =
        ∫ z in S.Ω, PQForm.coeff G I (MultiIdx.erasePred J k.1 k.2) z * dzbar k.1 ψ z := by
    intro k _
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    rw [show PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2) z =
        PQForm.coeff G I (MultiIdx.erasePred J k.1 k.2) z from
      congrArg (fun f : FormFiber n p (r - 1) => FormFiber.coeff f I (MultiIdx.erasePred J k.1 k.2))
        (heq_Ω hz).symm]
  rw [h1, hG_weak.2.2 I J ψ hψ]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [h2 k hk]

private lemma da_contDiffOn_metricSharp {r s : ℕ} (S : Setting n)
    {U : Set (Cn n)} (hU_sub : U ⊆ S.Nhd) {u : PQForm n r s} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fun z => metricSharp (S.G z) (u z)) U := by
  have hinvG : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ a b) U := fun a b =>
    (S.contDiffOn_inv_G a b).mono hU_sub
  rw [PQForm.contDiffOn_iff_coeff]
  intro I K
  have hcoeff : PQForm.coeff (fun z => metricSharp (S.G z) (u z)) I K =
      fun z => ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
        PQForm.coeff u I' K' z *
          ((((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
            (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) := by
    funext z
    simp only [PQForm.coeff_apply, metricSharp, C87.exteriorMap, FormFiber.ofLp_ofCoeff, FormFiber.coeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
  rw [hcoeff]
  refine ContDiffOn.sum fun I' _ => ContDiffOn.sum fun K' _ => ?_
  have huI'K' : ContDiffOn ℝ ∞ (PQForm.coeff u I' K') U := (PQForm.contDiffOn_iff_coeff u U).mp hu I' K'
  have hdet1 : ContDiffOn ℝ ∞
      (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) U := by
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, (S.G z)⁻¹ (I.toTuple k) (I'.toTuple (σ k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hinvG _ _)
  have hdet2 : ContDiffOn ℝ ∞ (fun z => (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) U := by
    have heq : (fun z => (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin s, (S.G z)⁻¹ (K'.toTuple (σ k)) (K.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hinvG _ _)
  exact huI'K'.mul (hdet1.mul hdet2)

private lemma da_continuousOn_formFiber_of_coeff {r s : ℕ} {V : Set (Cn n)}
    {v : Cn n → FormFiber n r s}
    (h : ∀ I K, ContinuousOn (fun z => FormFiber.coeff (v z) I K) V) :
    ContinuousOn v V := by
  have hv : v = fun z => WithLp.toLp 2 (fun IJ : FormIdx n r s => FormFiber.coeff (v z) IJ.1 IJ.2) := by
    funext z; rfl
  rw [hv]
  exact (PiLp.continuous_toLp 2 (fun _ : FormIdx n r s => ℂ)).comp_continuousOn
    (continuousOn_pi.mpr fun IJ => h IJ.1 IJ.2)

private lemma da_continuousOn_metricFlat {r s : ℕ} (S : Setting n)
    {V : Set (Cn n)} (hV_sub : V ⊆ S.Nhd) {c : PQForm n r s} (hc : ContinuousOn c V) :
    ContinuousOn (fun z => metricFlat (S.G z) (c z)) V := by
  have hG : ∀ a b : Fin n, ContinuousOn (fun z => S.G z a b) V := fun a b =>
    ((S.smooth_G a b).continuousOn).mono hV_sub
  refine da_continuousOn_formFiber_of_coeff fun I K => ?_
  have hcoeff : (fun z => FormFiber.coeff (metricFlat (S.G z) (c z)) I K) =
      fun z => ∑ I' : MultiIdx n r, ∑ K' : MultiIdx n s,
        PQForm.coeff c I' K' z *
          (((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
            ((S.G z).submatrix K'.toTuple K.toTuple).det) := by
    funext z
    simp only [metricFlat, C87.exteriorMap, FormFiber.coeff, PQForm.coeff_apply, FormFiber.ofLp_ofCoeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
  rw [hcoeff]
  refine continuousOn_finsetSum Finset.univ fun I' _ =>
    continuousOn_finsetSum Finset.univ fun K' _ => ?_
  have hcI'K' : ContinuousOn (PQForm.coeff c I' K') V :=
    (EuclideanSpace.proj ((I', K') : FormIdx n r s) : FormFiber n r s →L[ℂ] ℂ).continuous.comp_continuousOn hc
  have hdet1 : ContinuousOn (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) V := by
    have heq : (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, S.G z (I.toTuple k) (I'.toTuple (σ k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ => hG _ _)
  have hdet2 : ContinuousOn (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) V := by
    have heq : (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin s, S.G z (K'.toTuple (σ k)) (K.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ => hG _ _)
  exact hcI'K'.mul (hdet1.mul hdet2)

private lemma da_contDiffOn_prependBar {r : ℕ}
    {U : Set (Cn n)} {v : PQForm n p (r + 1)} (hv : ContDiffOn ℝ ∞ v U)
    (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n r) :
    ContDiffOn ℝ ∞ (PQForm.prependBar v I k K) U := by
  classical
  by_cases hk : k ∈ K.1
  · have heq : PQForm.prependBar v I k K = (0 : Cn n → ℂ) := by
      funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
    rw [heq]
    exact contDiffOn_const
  · have heq : PQForm.prependBar v I k K =
        fun z => wedgeSign K.1 k * PQForm.coeff v I (MultiIdx.insert k K hk) z := by
      funext z
      simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hk]
    rw [heq]
    exact contDiffOn_const.mul ((PQForm.contDiffOn_iff_coeff v U).mp hv I (MultiIdx.insert k K hk))

private lemma da_continuousOn_vartheta_open (S : Setting n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ S.Nhd)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u U) :
    ContinuousOn (S.vartheta u) U := by
  cases q with
  | zero =>
    rw [S.vartheta_zero_deg]
    exact continuousOn_const
  | succ r =>
    let tildeH : PQForm n p (r + 1) := fun z => (S.kappa z : ℂ) • metricSharp (S.G z) (u z)
    have hk : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) U :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa).mono hU_sub
    have htH : ContDiffOn ℝ ∞ tildeH U := hk.smul (da_contDiffOn_metricSharp S hU_sub hu)
    have hkinv : ContinuousOn (fun z => ((S.kappa z)⁻¹ : ℂ)) U := by
      have hr : ContinuousOn (fun z => (S.kappa z)⁻¹) U :=
        (S.contDiffOn_kappa.continuousOn.mono hU_sub).inv₀ fun z hz => (S.kappa_pos (hU_sub hz)).ne'
      simpa [Function.comp_def] using Complex.ofRealCLM.continuous.comp_continuousOn hr
    let innerForm : PQForm n p r := fun z =>
      FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z
    have hinner : ContinuousOn innerForm U := by
      refine da_continuousOn_formFiber_of_coeff fun I K => ?_
      have heq : (fun z => FormFiber.coeff (innerForm z) I K) =
          fun z => -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z :=
        funext fun z => FormFiber.coeff_ofCoeff _ I K
      rw [heq]
      refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ => ?_)
      have hpk := da_contDiffOn_prependBar htH I k K
      have hdz : ContDiffOn ℝ ∞ (dz k (PQForm.prependBar tildeH I k K)) U := by
        have hfd := hpk.fderiv_of_isOpen hU (m := ∞) (by simp)
        exact contDiffOn_const.mul
          ((hfd.clm_apply contDiffOn_const).sub (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const)))
      exact hdz.continuousOn.congr fun z hz => dzLim_eq_of_contDiffOn S.isOpen_Ω hU (hpk.of_le (by simp)) k hz
    exact hkinv.smul (da_continuousOn_metricFlat S hU_sub hinner)

private lemma da_continuousOn_vartheta_closure_of_eqOn (S : Setting n)
    {u G : PQForm n p q} (hG : ContDiff ℝ ∞ G) (heq : Set.EqOn G u (closure S.Ω)) :
    ContinuousOn (S.vartheta u) (closure S.Ω) := by
  have hcont_G : ContinuousOn (S.vartheta G) (closure S.Ω) :=
    (da_continuousOn_vartheta_open S S.isOpen_Nhd Set.Subset.rfl hG.contDiffOn).mono S.closure_sub_Nhd
  refine hcont_G.congr fun z hz => ?_
  cases q with
  | zero =>
    rw [S.vartheta_zero_deg, S.vartheta_zero_deg]
  | succ r =>
    let tildeHu : PQForm n p (r + 1) := fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
    let tildeHG : PQForm n p (r + 1) := fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (G w)
    have hG_tH : ContDiffOn ℝ ∞ tildeHG S.Nhd :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa)).smul
        (da_contDiffOn_metricSharp S Set.Subset.rfl hG.contDiffOn)
    have h_eq_tH : Set.EqOn tildeHG tildeHu (closure S.Ω) := fun w hw => by
      change (S.kappa w : ℂ) • metricSharp (S.G w) (G w) = (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
      rw [heq hw]
    have hdz_eq : ∀ I K k, dzLim S.Ω k (PQForm.prependBar tildeHu I k K) z =
        dzLim S.Ω k (PQForm.prependBar tildeHG I k K) z := by
      intro I K k
      have hpk : ContDiffOn ℝ ∞ (PQForm.prependBar tildeHG I k K) S.Nhd :=
        da_contDiffOn_prependBar hG_tH I k K
      have h_eq_pk : Set.EqOn (PQForm.prependBar tildeHG I k K) (PQForm.prependBar tildeHu I k K)
          (S.Nhd ∩ closure S.Ω) := fun w hw => by
        simp only [PQForm.prependBar, FormFiber.prependBar]
        rw [h_eq_tH hw.2]
      have hfd_eq : fderivLim S.Ω (PQForm.prependBar tildeHu I k K) z =
          fderivLim S.Ω (PQForm.prependBar tildeHG I k K) z := by
        rw [fderivLim_eq_of_ext S.isOpen_Ω S.isOpen_Nhd (hpk.of_le (by simp)) h_eq_pk
            (S.closure_sub_Nhd hz) hz,
          fderivLim_eq_of_contDiffOn S.isOpen_Ω S.isOpen_Nhd (hpk.of_le (by simp))
            (S.closure_sub_Nhd hz)]
      simp only [dzLim, hfd_eq]
    have hinner_eq : (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeHu I k K) z) =
        FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeHG I k K) z := by
      apply FormFiber.ext
      intro I K
      simp only [FormFiber.coeff_ofCoeff]
      rw [Finset.sum_congr rfl fun k _ => hdz_eq I K k]
    unfold Setting.vartheta
    exact congrArg (fun x => ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) x) hinner_eq

private lemma da_vartheta_eq_zero_of_notMem (S : Setting n) {K : Set (Cn n)} (hK : IsClosed K)
    {u : PQForm n p q} (hzero : ∀ z ∈ closure S.Ω, z ∉ K → u z = 0)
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

private lemma da_contDiffOn_basisForm {r : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (I : MultiIdx n p) (K : MultiIdx n r) :
    ContDiffOn ℝ ∞
      (sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then (1 : ℂ) else 0))
      sys.Uc := by
  let A : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z => C87.frameMatrix fun a => sys.L a z
  have hA : ∀ i a : Fin n, ContDiffOn ℝ ∞ (fun z => A z i a) sys.Uc := fun i a =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L a) i
  have hdet : ContDiffOn ℝ ∞ (fun z => (A z).det) sys.Uc := by
    have heq : (fun z => (A z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, A z (σ c) c := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => hA _ _)
  have hinv_entry : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ a b) sys.Uc := by
    intro a b
    have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate a b) sys.Uc := by
      have hdet' : (fun z => (A z).adjugate a b) =
          fun z => ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ c : Fin n, Matrix.updateRow (A z) b (Pi.single a 1) (σ c) c := by
        funext z; rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet']
      refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => ?_)
      by_cases hσ : σ c = b
      · have hfn : (fun z => Matrix.updateRow (A z) b (Pi.single a 1) (σ c) c) =
            fun _ => (Pi.single a (1 : ℂ) : Fin n → ℂ) c :=
          funext fun z => by rw [hσ, Matrix.updateRow_self]
        rw [hfn]; exact contDiffOn_const
      · have hfn : (fun z => Matrix.updateRow (A z) b (Pi.single a 1) (σ c) c) =
            fun z => A z (σ c) c :=
          funext fun z => congrFun (Matrix.updateRow_ne hσ) c
        rw [hfn]; exact hA (σ c) c
    have hinv : (fun z => (A z)⁻¹ a b) = fun z => ((A z).det)⁻¹ * (A z).adjugate a b := by
      funext z; simp [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [hinv]
    exact (hdet.inv fun z hz => (sys.orthonormal_L hz).det_frameMatrix_ne_zero).mul hadj
  rw [PQForm.contDiffOn_iff_coeff]
  intro I' K'
  have hdet1 : ContDiffOn ℝ ∞ (fun z => (((A z)⁻¹).submatrix I.toTuple I'.toTuple).det)
      sys.Uc := by
    have heq : (fun z => (((A z)⁻¹).submatrix I.toTuple I'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin p, (A z)⁻¹ (I.toTuple (σ k)) (I'.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hinv_entry _ _)
  have hdet2 : ContDiffOn ℝ ∞
      (fun z => ((((A z)⁻¹).map conj).submatrix K.toTuple K'.toTuple).det) sys.Uc := by
    have heq : (fun z => ((((A z)⁻¹).map conj).submatrix K.toTuple K'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, conj ((A z)⁻¹ (K.toTuple (σ k)) (K'.toTuple k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => Complex.conjCLE.contDiff.comp_contDiffOn (hinv_entry _ _))
  have hcoeff : PQForm.coeff
      (sys.ofCoeff (PQForm.ofCoeff fun I₁ K₁ _ => if I₁ = I ∧ K₁ = K then (1 : ℂ) else 0)) I' K' =
      fun z =>
        (((A z)⁻¹).submatrix I.toTuple I'.toTuple).det *
          ((((A z)⁻¹).map conj).submatrix K.toTuple K'.toTuple).det := by
    funext z
    change FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z)
      (FormFiber.ofCoeff fun I₁ K₁ => if I₁ = I ∧ K₁ = K then (1 : ℂ) else 0)) I' K' = _
    simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, A]
    rw [Fintype.sum_eq_single I (fun I₁ hI₁ => Finset.sum_eq_zero fun K₁ _ => by simp [hI₁])]
    rw [Fintype.sum_eq_single K (fun K₁ hK₁ => by simp [hK₁])]
    simp
  rw [hcoeff]
  exact hdet1.mul hdet2

private lemma da_contDiffOn_metricFlat_const {r s : ℕ} (S : Setting n)
    {U : Set (Cn n)} (hU : U ⊆ S.Nhd) (e : FormFiber n r s) :
    ContDiffOn ℝ ∞ (fun w => metricFlat (S.G w) e) U := by
  rw [PQForm.contDiffOn_iff_coeff]
  intro I' K'
  change ContDiffOn ℝ ∞ (fun w => ∑ I'' : MultiIdx n r, ∑ K'' : MultiIdx n s,
    FormFiber.coeff e I'' K'' *
      ((S.G w).transpose.submatrix I''.toTuple I'.toTuple).det *
      ((S.G w).submatrix K''.toTuple K'.toTuple).det) U
  refine ContDiffOn.sum fun I'' _ => ContDiffOn.sum fun K'' _ => ?_
  have hdet1 : ContDiffOn ℝ ∞ (fun w => ((S.G w).transpose.submatrix I''.toTuple I'.toTuple).det) U := by
    have heq : (fun w => ((S.G w).transpose.submatrix I''.toTuple I'.toTuple).det) =
        fun w => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin r, S.G w (I'.toTuple a) (I''.toTuple (σ a)) := by
      funext w; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun a _ => (S.smooth_G _ _).mono hU)
  have hdet2 : ContDiffOn ℝ ∞ (fun w => ((S.G w).submatrix K''.toTuple K'.toTuple).det) U := by
    have heq : (fun w => ((S.G w).submatrix K''.toTuple K'.toTuple).det) =
        fun w => ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ b : Fin s, S.G w (K''.toTuple (σ b)) (K'.toTuple b) := by
      funext w; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun b _ => (S.smooth_G _ _).mono hU)
  exact (contDiffOn_const.mul hdet1).mul hdet2

private lemma da_eqOn_zero_of_continuousOn_of_integral_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureTheory.MeasureSpace E] [BorelSpace E]
    [MeasureTheory.IsLocallyFiniteMeasure (MeasureTheory.volume : MeasureTheory.Measure E)]
    [(MeasureTheory.volume : MeasureTheory.Measure E).IsOpenPosMeasure]
    {U : Set E} (hU : IsOpen U) {G : E → ℝ} (hG_cont : ContinuousOn G U)
    (hG_nonneg : ∀ x ∈ U, 0 ≤ G x)
    (hG_int : MeasureTheory.IntegrableOn G U MeasureTheory.volume)
    (hG_zero : ∫ x in U, G x = 0) :
    ∀ x ∈ U, G x = 0 := by
  have hae : G =ᵐ[MeasureTheory.volume.restrict U] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      ((MeasureTheory.ae_restrict_iff' hU.measurableSet).mpr
        (Filter.Eventually.of_forall hG_nonneg)) hG_int).mp hG_zero
  intro x hx
  by_contra hne
  have hcontAt : ContinuousAt G x := hG_cont.continuousAt (hU.mem_nhds hx)
  have hev : ∀ᶠ y in nhds x, y ∈ U ∧ G y ≠ 0 :=
    Filter.inter_mem (hU.mem_nhds hx) (hcontAt.eventually (isOpen_ne.mem_nhds hne))
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hev
  have hV_ne : V.Nonempty := ⟨x, hxV⟩
  have hV_pos : 0 < MeasureTheory.volume V := hV_open.measure_pos MeasureTheory.volume hV_ne
  have hV_subU : V ⊆ U := fun y hy => (hV_sub hy).1
  have hV_zero : MeasureTheory.volume V = 0 := by
    have hsub : V ⊆ {y | G y ≠ 0} := fun y hy => (hV_sub hy).2
    have hV_rest_zero : MeasureTheory.volume.restrict U V = 0 :=
      MeasureTheory.measure_mono_null hsub hae
    rwa [MeasureTheory.Measure.restrict_apply hV_open.measurableSet,
      Set.inter_eq_left.mpr hV_subU] at hV_rest_zero
  exact hV_pos.ne' hV_zero

private noncomputable def da_csmulCLM (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SMulCommClass ℝ ℂ F] :
    ℂ →L[ℝ] F →L[ℝ] F :=
  LinearMap.mkContinuous₂
    { toFun := fun c =>
        { toFun := fun x => c • x
          map_add' := fun x y => smul_add c x y
          map_smul' := fun r x => smul_comm c r x }
      map_add' := fun c₁ c₂ => by ext x; simp [add_smul]
      map_smul' := fun r c => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        exact smul_assoc r c x }
    1
    fun c x => by simp [norm_smul]

private lemma da_coeffIJ_ofCoeff {r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (c : PQForm n r s) (I : MultiIdx n r) (J : MultiIdx n s) {z : Cn n} (hz : z ∈ sys.Uc) :
    sys.coeffIJ (sys.ofCoeff c) I J z = PQForm.coeff c I J z := by
  change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
    (C87.ofFrameCoeff (fun a => sys.L a z) (c z))) I J = FormFiber.coeff (c z) I J
  rw [C87.frameCoeff_ofFrameCoeff (sys.orthonormal_L hz).det_frameMatrix_ne_zero]

private lemma da_coeffIJ_smul {r s : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (a : Cn n → ℂ) (v : PQForm n r s) (I : MultiIdx n r) (J : MultiIdx n s) (z : Cn n) :
    sys.coeffIJ (fun w => a w • v w) I J z = a z * sys.coeffIJ v I J z := by
  change FormFiber.coeff (C87.frameCoeff (fun k => sys.L k z) (a z • v z)) I J = _
  rw [C87.frameCoeff_smul, FormFiber.coeff_smul]
  rfl

private lemma da_integrableOn_coeff_of_memL2Form (S : Setting n)
    {u : PQForm n p q} (hu : MemL2Form S u) (I : MultiIdx n p) (J : MultiIdx n q) :
    MeasureTheory.IntegrableOn (PQForm.coeff u I J) S.Ω MeasureTheory.volume := by
  rw [Catlin.Standard.FourierSobolev.W9KohnNirenberg.memL2Form_iff_memEuclidL2Form] at hu
  have hm : MeasureTheory.AEStronglyMeasurable (PQForm.coeff u I J)
      (MeasureTheory.volume.restrict S.Ω) :=
    (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
      hu.1
  have hl2 : MeasureTheory.IntegrableOn (fun z => ‖PQForm.coeff u I J z‖ ^ 2) S.Ω
      MeasureTheory.volume := by
    refine hu.2.mono' (hm.norm.pow 2) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖PQForm.coeff u I J z‖ ≤ ‖u z‖ := PiLp.norm_apply_le (u z) (I, J)
    exact sq_le_sq' (by linarith [norm_nonneg (PQForm.coeff u I J z)]) hle
  have hfin : MeasureTheory.volume S.Ω < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono subset_closure) S.isCompact_closure.measure_lt_top
  have hdom : MeasureTheory.IntegrableOn (fun z => 1 + ‖PQForm.coeff u I J z‖ ^ 2) S.Ω
      MeasureTheory.volume :=
    (MeasureTheory.integrableOn_const hfin.ne).add hl2
  refine hdom.mono' hm ?_
  filter_upwards with z
  nlinarith [sq_nonneg (‖PQForm.coeff u I J z‖ - 1), norm_nonneg (PQForm.coeff u I J z)]

end DomAdjointHelpers

/-- [c83:aux:W9-dom] Boundary normal-component characterization of smooth `(p,q)`-forms in `Dom(∂̄*_g)` with `∂̄*_g u = ϑ_g u`, and inclusion `𝒟^{p,q}(V) ⊆ Dom(∂̄) ∩ Dom(∂̄*_g)` for `V ⊆ U_c`. -/
theorem domAdjoint {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p q) :
    (∀ u : PQForm n p q,
      SmoothOnClosureW9 S.Ω u →
      VanishesOutsideCompactInClosure S.Ω sys.Uc u →
      (∀ z ∈ frontier S.Ω ∩ sys.Uc, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → sys.coeffIJ u I J z = 0) →
      u ∈ DomDbarStar S p q ∧
        IsDbarStar S u (S.vartheta u) ∧
        (S.dbarStar u =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] S.vartheta u)) ∧
    (∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
      ∀ u : PQForm n p q,
        u ∈ DomDbarStar S p q →
        SmoothUpToBoundaryW9 S.Ω O u →
        (S.dbarStar u =ᶠ[MeasureTheory.ae (S.dVg.restrict (O ∩ S.Ω))] S.vartheta u) ∧
          (∀ z ∈ frontier S.Ω ∩ O, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
            S.normalIdx ∈ J.1 → sys.coeffIJ u I J z = 0)) ∧
    (∀ {V : Set (Cn n)}, V ⊆ sys.Uc →
      ∀ u ∈ DpqW9 S V p q,
        u ∈ DomQ S p q ∧
          IsWeakDbar S u (S.dbar u) ∧
          IsDbarStar S u (S.vartheta u) ∧
          (S.dbarStar u =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] S.vartheta u)) := by
  have part1 :
      ∀ u : PQForm n p q,
        SmoothOnClosureW9 S.Ω u →
        VanishesOutsideCompactInClosure S.Ω sys.Uc u →
        (∀ z ∈ frontier S.Ω ∩ sys.Uc, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
          S.normalIdx ∈ J.1 → sys.coeffIJ u I J z = 0) →
        u ∈ DomDbarStar S p q ∧
          IsDbarStar S u (S.vartheta u) ∧
          (S.dbarStar u =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] S.vartheta u) := by
    intro u hu_sm hu_supp hu_bdry
    obtain ⟨Ku, hKu_comp, hKu_sub, hKu_van⟩ := hu_supp
    -- Step 1: Smooth Urysohn cutoff `χ ∈ C_c^∞(U_c)` equal to `1` near `supp u`.
    have step1 : ∃ (χ : Cn n → ℝ) (Vχ : Set (Cn n)),
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ sys.Uc ∧
        (∀ z : Cn n, 0 ≤ χ z ∧ χ z ≤ 1) ∧ IsOpen Vχ ∧ Ku ⊆ Vχ ∧ ∀ z ∈ Vχ, χ z = 1 := by
      obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, hχ_01, Vχ, hVχ_open, hKu_Vχ, hχ_one⟩ :=
        Catlin.Cited.smoothUrysohn_cn hKu_comp sys.isOpen_Uc (hKu_sub.trans Set.inter_subset_left)
      exact ⟨χ, Vχ, hχ_cd, hχ_cs, hχ_ts, hχ_01, hVχ_open, hKu_Vχ, hχ_one⟩
    obtain ⟨χ, Vχ, hχ_cd, hχ_cs, hχ_ts, hχ_01, hVχ_open, hKu_Vχ, hχ_one⟩ := step1
    let χc : Cn n → ℂ := Catlin.cplx χ
    -- Step 2: Cutoff Leibniz rule for `IsWeakDbarPred` and invariance `(g, u)_g = (g_cut, u)_g`.
    have step2 : ∀ (v : PQForm n p (q - 1)) (g : PQForm n p q),
        IsWeakDbarPred S v g →
        let v_cut : PQForm n p (q - 1) := fun z => χc z • v z
        let g_cut : PQForm n p q := fun z => χc z • g z +
          (PQForm.ofCoeff fun I₀ J w => koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 χc w * PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) w) z
        IsWeakDbarPred S v_cut g_cut ∧ S.l2Inner g u = S.l2Inner g_cut u := by
      intro v g hweak v_cut g_cut
      have hχc_cd : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ_cd
      have hχc_cs : HasCompactSupport χc := hχ_cs.comp_left Complex.ofReal_zero
      refine ⟨Catlin.Cited.w9Friedrichs_isWeakDbarPred_cutoff S hweak χc hχc_cd hχc_cs, ?_⟩
      unfold Setting.l2Inner
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      by_cases hzK : z ∈ Ku
      · have hzV : z ∈ Vχ := hKu_Vχ hzK
        have hχc_ev : χc =ᶠ[𝓝 z] (fun _ => (1 : ℂ)) := by
          filter_upwards [hVχ_open.mem_nhds hzV] with w hw
          simp [χc, Catlin.cplx, hχ_one w hw]
        have hχc1 : χc z = 1 := hχc_ev.eq_of_nhds
        have hdz0 : ∀ k : Fin n, dzbar k χc z = 0 := fun k => by
          simp [dzbar, dzbarDir, hχc_ev.fderiv_eq]
        have hgc_eq : g_cut z = g z := by
          dsimp only [g_cut]
          rw [hχc1, one_smul]
          have hzero : (PQForm.ofCoeff fun I₀ J w => koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 χc w *
                PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) w) z = 0 := by
            apply FormFiber.ext
            intro I₀ J
            change koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 χc z *
                PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) z = 0
            simp [hdz0]
          rw [hzero, add_zero]
        rw [hgc_eq]
      · have hu0 : u z = 0 := hKu_van z (subset_closure hz) hzK
        simp [Setting.fiberInner, hu0]
    -- Step 3: Friedrichs approximation of `χc • v` in `U_c`.
    have step3 : ∀ (v : PQForm n p (q - 1)) (g : PQForm n p q),
        IsWeakDbarPred S v g →
        ∃ φ_ν : ℕ → PQForm n p (q - 1),
          (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ sys.Uc ∧
            SmoothOnClosureW9 S.Ω (φ_ν ν) ∧ SmoothUpToBoundaryW9 S.Ω sys.Uc (φ_ν ν) ∧
            VanishesOutsideCompactInClosure S.Ω sys.Uc (φ_ν ν)) ∧
          Filter.Tendsto (fun ν => S.l2NormSq (φ_ν ν - fun z => χc z • v z)) Filter.atTop (𝓝 0) ∧
          Filter.Tendsto (fun ν => S.l2NormSq (S.dbarPred (φ_ν ν) -
            (fun z => χc z • g z +
              (PQForm.ofCoeff fun I₀ J w => koszulSign p * ∑ k ∈ J.1.attach,
                wedgeSign J.1 k.1 * dzbar k.1 χc w *
                  PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) w) z)))
            Filter.atTop (𝓝 0) := by
      intro v g hweak
      have hweak_cut := (step2 v g hweak).1
      have hχc_ts : tsupport χc ⊆ sys.Uc := by
        refine (closure_mono fun z hz => ?_).trans hχ_ts
        simpa [χc, Catlin.cplx] using hz
      have hχc_cs : HasCompactSupport χc := hχ_cs.comp_left Complex.ofReal_zero
      refine Catlin.Cited.w9Friedrichs_setting_pred S sys.isOpen_Uc hweak_cut
        ⟨tsupport χc, hχc_cs.isCompact, hχc_ts, ?_⟩
      rw [Filter.EventuallyEq,
        MeasureTheory.ae_restrict_iff'
          (S.isOpen_Ω.sdiff (isClosed_tsupport (f := χc))).measurableSet]
      refine Filter.Eventually.of_forall fun z hz => ?_
      have hχ0 : χc z = 0 := image_eq_zero_of_notMem_tsupport hz.2
      simp [hχ0]
    -- Step 4: Integration by parts `(∂̄ φ, u)_g = (φ, ϑ u)_g` for `φ ∈ C_c^∞(U_c)` via `frameTheta`.
    have step4 : ∀ φ : PQForm n p (q - 1),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ sys.Uc →
        S.l2Inner (S.dbarPred φ) u = S.l2Inner φ (S.vartheta u) := by
      intro φ hφ_cd hφ_cs hφ_ts
      obtain ⟨_, hgreen, htheta⟩ := frameTheta S sys hbideg
      dsimp only at hgreen htheta
      have hu_Uc : SmoothUpToBoundaryW9 S.Ω sys.Uc u := hu_sm.mono_open (Set.subset_univ _)
      have hφ_Uc : SmoothUpToBoundaryW9 S.Ω sys.Uc φ :=
        Catlin.Standard.DbarTheory.W9Friedrichs.smoothUpToBoundaryW9_of_contDiff
          S.isOpen_Ω sys.isOpen_Uc hφ_cd
      have hφ_supp : VanishesOutsideCompactInClosure S.Ω sys.Uc φ :=
        Catlin.Standard.DbarTheory.W9Friedrichs.vanishesOutsideCompactInClosure_of_hasCompactSupport
          S.Ω sys.Uc hφ_cs hφ_ts
      have hg := hgreen sys.isOpen_Uc Set.Subset.rfl u φ hu_Uc hφ_Uc (Or.inr hφ_supp)
      have hbdry_zero : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1))
          (x' : C87.TangentialSpace (2 * n - 1)),
          ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
            tildeCoeff sys φ I K (x', 0) *
            conj (open Classical in
              if (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0 then
                C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K (sys.Ψinv (x', 0))
              else 0) = 0 := by
        intro I K x'
        classical
        by_cases hy : (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0
        · simp only [hy, and_self, ↓reduceIte]
          have hprep0 : C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K (sys.Ψinv (x', 0)) = 0 := by
            change prependCoeff (fun J => sys.coeffIJ u I J (sys.Ψinv (x', 0))) S.normalIdx K = 0
            cases q with
            | zero => rfl
            | succ r =>
              by_cases hmem : S.normalIdx ∈ K.1
              · exact prependCoeff_of_mem _ hmem
              · rw [prependCoeff_of_notMem (by omega : 1 ≤ r + 1) _ hmem]
                let z := sys.Ψinv (x', 0)
                have hzUc : z ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
                have hz_fr : z ∈ frontier S.Ω := by
                  refine (S.mem_frontier_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr ?_
                  simpa [z] using sys.r_Ψinv hy.1
                rw [hu_bdry z ⟨hz_fr, hzUc⟩ I (MultiIdx.insertPred (by omega) S.normalIdx K hmem)
                  (MultiIdx.mem_insertPred_self _ _ _ _), mul_zero]
          simp [hprep0]
        · simp only [hy, ↓reduceIte, map_zero, mul_zero]
      have hsum0 : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ∫ x' : C87.TangentialSpace (2 * n - 1),
            ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
              tildeCoeff sys φ I K (x', 0) *
              conj (open Classical in
                if (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0 then
                  C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K (sys.Ψinv (x', 0))
                else 0)) = 0 := by
        refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun K _ => ?_
        simp only [hbdry_zero I K, MeasureTheory.integral_zero]
      rw [hg, hsum0, mul_zero, add_zero]
      have hth_eq := (htheta sys.isOpen_Uc Set.Subset.rfl u).2 hu_Uc
      unfold Setting.l2Inner
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ => ?_
      by_cases hzUc : z ∈ sys.Uc
      · rw [hth_eq z ⟨hzUc, subset_closure hzΩ⟩]
      · have hz_not : z ∉ tsupport φ := fun hm => hzUc (hφ_ts hm)
        have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
        simp [Setting.fiberInner, hφ0]
    have hu_l2 : MemL2Form S u :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
        hu_sm.continuousOn
    have htheta_l2 : MemL2Form S (S.vartheta u) := by
      obtain ⟨G, hG_cd, _, _, hG_eq⟩ :=
        da_exists_contDiff_eqOn_of_smoothUpToBoundaryW9 S sys sys.isOpen_Uc Set.Subset.rfl
          (hu_sm.mono_open (Set.subset_univ _)) ⟨Ku, hKu_comp, hKu_sub, hKu_van⟩
      exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
        (da_continuousOn_vartheta_closure_of_eqOn S hG_cd hG_eq)
    -- Step 5: Limit passage `(g, u)_g = (χc • v, ϑ u)_g = (v, ϑ u)_g`.
    have step5 : ∀ (v : PQForm n p (q - 1)) (g : PQForm n p q),
        IsWeakDbarPred S v g →
        S.l2Inner g u = S.l2Inner v (S.vartheta u) := by
      intro v g hweak
      obtain ⟨φ_ν, hφ_ν, hlim_v, hlim_g⟩ := step3 v g hweak
      have hweak_cut := (step2 v g hweak).1
      have hφ_m : ∀ ν, MemL2Form S (φ_ν ν) := fun ν =>
        Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous (hφ_ν ν).1.continuous
      have hdφ_m : ∀ ν, MemL2Form S (S.dbarPred (φ_ν ν)) := fun ν =>
        (da_isWeakDbarPred_of_eqOn_closure S (hφ_ν ν).1 fun _ _ => rfl).2.1
      have hl : Filter.Tendsto (fun ν => S.l2Inner (S.dbarPred (φ_ν ν)) u) Filter.atTop
          (𝓝 (S.l2Inner _ u)) :=
        Catlin.Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_left_of_tendsto_l2NormSq
          hdφ_m hweak_cut.2.1 hu_l2 hlim_g
      have hr : Filter.Tendsto (fun ν => S.l2Inner (φ_ν ν) (S.vartheta u)) Filter.atTop
          (𝓝 (S.l2Inner (fun z => χc z • v z) (S.vartheta u))) :=
        Catlin.Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_left_of_tendsto_l2NormSq
          hφ_m hweak_cut.1 htheta_l2 hlim_v
      have heq_ν : (fun ν => S.l2Inner (S.dbarPred (φ_ν ν)) u) =
          fun ν => S.l2Inner (φ_ν ν) (S.vartheta u) := funext fun ν =>
        step4 (φ_ν ν) (hφ_ν ν).1 (hφ_ν ν).2.1 (hφ_ν ν).2.2.1
      rw [heq_ν] at hl
      have hcut_eq : S.l2Inner _ u = S.l2Inner (fun z => χc z • v z) (S.vartheta u) :=
        tendsto_nhds_unique hl hr
      rw [(step2 v g hweak).2, hcut_eq]
      unfold Setting.l2Inner
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ => ?_
      by_cases hzK : z ∈ Ku
      · have hχ1 : χc z = 1 := by simp [χc, Catlin.cplx, hχ_one z (hKu_Vχ hzK)]
        dsimp only
        rw [hχ1, one_smul]
      · have hth0 : S.vartheta u z = 0 :=
          da_vartheta_eq_zero_of_notMem S hKu_comp.isClosed hKu_van hzΩ hzK
        simp [Setting.fiberInner, hth0]
    -- Step 6: `u ∈ Dom(∂̄*_g)` with `∂̄*_g u = ϑ u` and a.e. equality `dbarStar u = ϑ u`.
    have step6 : u ∈ DomDbarStar S p q ∧
        IsDbarStar S u (S.vartheta u) ∧
        (S.dbarStar u =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] S.vartheta u) := by
      have hstar : IsDbarStar S u (S.vartheta u) := by
        refine ⟨hbideg.2, hu_l2, ?_⟩
        split_ifs with hq1
        · exact ⟨htheta_l2, fun v g hweak => step5 v g hweak⟩
        · have hq0 : q = 0 := by omega
          subst hq0
          exact S.vartheta_zero_deg u
      have hdom : u ∈ DomDbarStar S p q := ⟨S.vartheta u, hstar⟩
      exact ⟨hdom, hstar,
        Catlin.Standard.FourierSobolev.W9KohnNirenberg.isDbarStar_unique_ae
          (S.dbarStar_spec hdom) hstar⟩
    exact step6
  have part2 :
      ∀ {O : Set (Cn n)}, IsOpen O → O ⊆ sys.Uc →
        ∀ u : PQForm n p q,
          u ∈ DomDbarStar S p q →
          SmoothUpToBoundaryW9 S.Ω O u →
          (S.dbarStar u =ᶠ[MeasureTheory.ae (S.dVg.restrict (O ∩ S.Ω))] S.vartheta u) ∧
            (∀ z ∈ frontier S.Ω ∩ O, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
              S.normalIdx ∈ J.1 → sys.coeffIJ u I J z = 0) := by
    intro O hO hO_sub u hu_dom hu_sm
    -- Step 7: Testing against `φ ∈ C_c^∞(O ∩ Ω)` gives `∂̄*_g u = ϑ u` a.e. on `O ∩ Ω`.
    have step7 : S.dbarStar u =ᶠ[MeasureTheory.ae (S.dVg.restrict (O ∩ S.Ω))] S.vartheta u := by
      by_cases hq1 : 1 ≤ q
      · obtain ⟨_, _, hstar_l2, hadj⟩ := by
          simpa [IsDbarStar, hq1] using S.dbarStar_spec hu_dom
        obtain ⟨_, hgreen, htheta⟩ := frameTheta S sys hbideg
        dsimp only at hgreen htheta
        let U : Set (Cn n) := O ∩ S.Ω
        have hU : IsOpen U := hO.inter S.isOpen_Ω
        have hU_sub_O : U ⊆ O := Set.inter_subset_left
        have hU_sub_Ω : U ⊆ S.Ω := Set.inter_subset_right
        have hth_eq := (htheta hO hO_sub u).2 hu_sm
        have hth_cont : ContinuousOn (S.vartheta u) U :=
          da_continuousOn_vartheta_open S hU (hU_sub_Ω.trans S.sub_Nhd) hu_sm.contDiffOn_inter
        let d : PQForm n p (q - 1) := S.dbarStar u - S.vartheta u
        have hcoeff : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
            (fun z => (S.kappa z : ℂ) * conj (PQForm.coeff d I K z)) =ᵐ[MeasureTheory.volume.restrict U] 0 := by
          intro I K
          let f₁ : Cn n → ℂ := fun z => (S.kappa z : ℂ) * conj (PQForm.coeff (S.dbarStar u) I K z)
          let f₂ : Cn n → ℂ := fun z => (S.kappa z : ℂ) * conj (PQForm.coeff (S.vartheta u) I K z)
          let f : Cn n → ℂ := fun z => f₁ z - f₂ z
          have hf_eq : (fun z => (S.kappa z : ℂ) * conj (PQForm.coeff d I K z)) = f := by
            funext z
            simp only [f, f₁, f₂, d, Pi.sub_apply, PQForm.coeff, PiLp.sub_apply, map_sub]
            ring
          rw [hf_eq]
          have hf₁_int : MeasureTheory.IntegrableOn f₁ S.Ω MeasureTheory.volume := by
            obtain ⟨_, κ₁, _, _, hκ⟩ :=
              Catlin.Standard.FourierSobolev.W9KohnNirenberg.kappa_bounds_closure S
            have hi := da_integrableOn_coeff_of_memL2Form S hstar_l2 I K
            have hm : MeasureTheory.AEStronglyMeasurable f₁ (MeasureTheory.volume.restrict S.Ω) :=
              (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
                ((S.continuousOn_kappa_closure.mono subset_closure).aestronglyMeasurable
                  S.isOpen_Ω.measurableSet)).mul
                (Complex.conjCLE.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable)
            refine (hi.norm.const_mul κ₁).mono' hm ?_
            filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (S.kappa_pos (S.sub_Nhd hz)).le,
              Complex.norm_conj]
            exact mul_le_mul_of_nonneg_right (hκ z (subset_closure hz)).2 (norm_nonneg _)
          have hf₂_cont : ContinuousOn f₂ U :=
            (Complex.ofRealCLM.continuous.comp_continuousOn
              (S.contDiffOn_kappa.continuousOn.mono (hU_sub_Ω.trans S.sub_Nhd))).mul
              (Complex.conjCLE.continuous.comp_continuousOn
                ((EuclideanSpace.proj (I, K) : FormFiber n p (q - 1) →L[ℂ] ℂ).continuous.comp_continuousOn
                  hth_cont))
          have hf_loc : MeasureTheory.LocallyIntegrableOn f U MeasureTheory.volume :=
            (hf₁_int.mono_set hU_sub_Ω).locallyIntegrableOn.sub
              (hf₂_cont.locallyIntegrableOn hU.measurableSet)
          have hreal : ∀ g : Cn n → ℝ,
              ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
              ∫ z, g z • f z = 0 := by
            intro g hg_cd hg_cs hg_ts
            let eIK : FormFiber n p (q - 1) :=
              FormFiber.ofCoeff fun I' K' => if (I', K') = (I, K) then 1 else 0
            let φ : PQForm n p (q - 1) := fun z => (g z : ℂ) • metricFlat (S.G z) eIK
            have hφ_cd : ContDiff ℝ ∞ φ := by
              rw [contDiff_iff_contDiffAt]
              intro z
              by_cases hz : z ∈ U
              · have hG_flat : ContDiffOn ℝ ∞ (fun w => metricFlat (S.G w) eIK) U :=
                  da_contDiffOn_metricFlat_const S (hU_sub_Ω.trans S.sub_Nhd) eIK
                exact ((Complex.ofRealCLM.contDiff.comp hg_cd).contDiffOn.smul hG_flat).contDiffAt
                  (hU.mem_nhds hz)
              · have hz_supp : z ∉ tsupport g := fun hm => hz (hg_ts hm)
                have hzero : φ =ᶠ[𝓝 z] 0 := by
                  filter_upwards [(isClosed_tsupport (f := g)).isOpen_compl.mem_nhds hz_supp]
                    with w hw
                  have hg0 : g w = 0 := image_eq_zero_of_notMem_tsupport hw
                  simp [φ, hg0]
                exact contDiffAt_const.congr_of_eventuallyEq hzero
            have hφ_cs : HasCompactSupport φ :=
              HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun z hz =>
                subset_closure fun h0 => hz (by simp [φ, h0])
            have hφ_ts : tsupport φ ⊆ U :=
              (closure_mono fun z hz => by intro h0; exact hz (by simp [φ, h0])).trans hg_ts
            have hweak := Catlin.Standard.FourierSobolev.W9KohnNirenberg.isWeakDbarPred_of_contDiff_compactSupport
              S hφ_cd hφ_cs (hφ_ts.trans hU_sub_Ω)
            have h1_adj := hadj φ (S.dbarPred φ) hweak
            have hφ_O : SmoothUpToBoundaryW9 S.Ω O φ :=
              Catlin.Standard.DbarTheory.W9Friedrichs.smoothUpToBoundaryW9_of_contDiff
                S.isOpen_Ω hO hφ_cd
            have hφ_supp : VanishesOutsideCompactInClosure S.Ω O φ :=
              Catlin.Standard.DbarTheory.W9Friedrichs.vanishesOutsideCompactInClosure_of_hasCompactSupport
                S.Ω O hφ_cs (hφ_ts.trans hU_sub_O)
            have hg_green := hgreen hO hO_sub u φ hu_sm hφ_O (Or.inr hφ_supp)
            have hbdry0 : (∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (q - 1),
                ∫ x' : C87.TangentialSpace (2 * n - 1),
                  ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                    tildeCoeff sys φ I' K' (x', 0) *
                    conj (open Classical in
                      if (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0 then
                        C87.formFrameCoeffPrependBar sys.L u I' S.normalIdx K' (sys.Ψinv (x', 0))
                      else 0)) = 0 := by
              refine Finset.sum_eq_zero fun I' _ => Finset.sum_eq_zero fun K' _ => ?_
              have hterm0 : ∀ x' : C87.TangentialSpace (2 * n - 1),
                  ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                    tildeCoeff sys φ I' K' (x', 0) *
                    conj (open Classical in
                      if (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0 then
                        C87.formFrameCoeffPrependBar sys.L u I' S.normalIdx K' (sys.Ψinv (x', 0))
                      else 0) = 0 := by
                intro x'
                classical
                by_cases hy : (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0
                · have hz_notΩ : sys.Ψinv (x', 0) ∉ S.Ω := by
                    intro hzΩ
                    have hr0 : S.r (sys.Ψinv (x', 0)) = 0 := sys.r_Ψinv hy.1
                    have hrneg := (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr (sys.mapsTo_Ψinv hy.1))).mp hzΩ
                    linarith
                  have hz_not : sys.Ψinv (x', 0) ∉ tsupport φ := fun hm => hz_notΩ (hU_sub_Ω (hφ_ts hm))
                  have hφ0 : φ (sys.Ψinv (x', 0)) = 0 := image_eq_zero_of_notMem_tsupport hz_not
                  have htc0 : tildeCoeff sys φ I' K' (x', 0) = 0 := by
                    simp [tildeCoeff, hy, AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ,
                      PQForm.coeff, C87.formFrameCoeff, hφ0, C87.frameCoeff_zero]
                  simp [htc0]
                · have htc0 : tildeCoeff sys φ I' K' (x', 0) = 0 := by
                    unfold tildeCoeff
                    exact ite_eq_right_iff.mpr fun h => absurd h hy
                  simp only [htc0, mul_zero, zero_mul]
              simp only [hterm0, MeasureTheory.integral_zero]
            have hl2_eq : S.l2Inner φ (S.dbarStar u) = S.l2Inner φ (S.vartheta u) := by
              rw [← h1_adj, hg_green, hbdry0, mul_zero, add_zero]
              unfold Setting.l2Inner
              refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ => ?_
              by_cases hzO : z ∈ O
              · dsimp only
                rw [← hth_eq z ⟨hzO, subset_closure hzΩ⟩]
              · have hz_not : z ∉ tsupport φ := fun hm => hzO (hU_sub_O (hφ_ts hm))
                have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
                simp [Setting.fiberInner, hφ0]
            have hfib : ∀ z ∈ S.Ω, ∀ w : PQForm n p (q - 1),
                S.fiberInner z (φ z) (w z) = (g z : ℂ) * conj (PQForm.coeff w I K z) := by
              intro z hz w
              have hzNhd : z ∈ S.Nhd := S.sub_Nhd hz
              change C87.fiberMetricInner (S.G z) ((g z : ℂ) • metricFlat (S.G z) eIK) (w z) = _
              rw [C87.fiberMetricInner_smul_left,
                C87.fiberMetricInner_symm (S.isHermitian_G hzNhd),
                fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G hzNhd),
                metricSharp_metricFlat (S.isUnit_det_G hzNhd)]
              have horth : conj (C87.orthoInner (w z) eIK) = conj (PQForm.coeff w I K z) := by
                unfold C87.orthoInner
                rw [Fintype.sum_eq_single I (fun I' hI' => Finset.sum_eq_zero fun K' _ => by
                  simp [eIK, FormFiber.coeff, hI']),
                  Fintype.sum_eq_single K (fun K' hK' => by simp [eIK, FormFiber.coeff, hK'])]
                simp [eIK, FormFiber.coeff]
              rw [horth]
            have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
                (MeasureTheory.volume.restrict S.Ω) :=
              ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable
                S.isOpen_Ω.measurableSet).ennreal_ofReal
            have hκ_top : ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω),
                ENNReal.ofReal (S.kappa z) < ⊤ :=
              Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
            have hset1 : ∫ z in S.Ω, f₁ z * (g z : ℂ) = S.l2Inner φ (S.dbarStar u) := by
              have hcongr : ∫ z in S.Ω, f₁ z * (g z : ℂ) =
                  ∫ z in S.Ω,
                    (ENNReal.ofReal (S.kappa z)).toReal •
                      S.fiberInner z (φ z) (S.dbarStar u z) := by
                refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
                rw [hfib z hz, ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le,
                  Complex.real_smul]
                simp only [f₁]
                ring
              rw [hcongr]
              exact (setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hκ_aem hκ_top
                (fun z => S.fiberInner z (φ z) (S.dbarStar u z)) S.isOpen_Ω.measurableSet).symm
            have hset2 : ∫ z in S.Ω, f₂ z * (g z : ℂ) = S.l2Inner φ (S.vartheta u) := by
              have hcongr : ∫ z in S.Ω, f₂ z * (g z : ℂ) =
                  ∫ z in S.Ω,
                    (ENNReal.ofReal (S.kappa z)).toReal •
                      S.fiberInner z (φ z) (S.vartheta u z) := by
                refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
                rw [hfib z hz, ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le,
                  Complex.real_smul]
                simp only [f₂]
                ring
              rw [hcongr]
              exact (setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hκ_aem hκ_top
                (fun z => S.fiberInner z (φ z) (S.vartheta u z)) S.isOpen_Ω.measurableSet).symm
            have hΩ_eq : ∫ z : Cn n, g z • f z =
                ∫ z in S.Ω, (f₁ z * (g z : ℂ) - f₂ z * (g z : ℂ)) := by
              rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_]
              · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
                simp only [f, Complex.real_smul]
                ring
              · have hg0 : g z = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
                  hz (hU_sub_Ω (hg_ts hm))
                simp [hg0]
            have hi1 : MeasureTheory.IntegrableOn (fun z => f₁ z * (g z : ℂ)) S.Ω MeasureTheory.volume := by
              obtain ⟨B, hB⟩ := hg_cd.continuous.bounded_above_of_compact_support hg_cs
              refine (hf₁_int.norm.const_mul B).mono'
                (hf₁_int.aestronglyMeasurable.mul
                  ((Complex.ofRealCLM.continuous.comp hg_cd.continuous).aestronglyMeasurable.mono_measure
                    MeasureTheory.Measure.restrict_le_self)) ?_
              filter_upwards with z
              rw [norm_mul, Complex.norm_real, mul_comm]
              exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
            have hi2 : MeasureTheory.IntegrableOn (fun z => f₂ z * (g z : ℂ)) S.Ω MeasureTheory.volume := by
              have hc : Continuous (fun z => f₂ z * (g z : ℂ)) := by
                rw [continuous_iff_continuousAt]
                intro z
                by_cases hz : z ∈ U
                · exact (hf₂_cont.mul
                    (Complex.ofRealCLM.continuous.comp hg_cd.continuous).continuousOn).continuousAt
                    (hU.mem_nhds hz)
                · have hz_not : z ∉ tsupport g := fun hm => hz (hg_ts hm)
                  have hev : (fun w => f₂ w * (g w : ℂ)) =ᶠ[𝓝 z] 0 := by
                    filter_upwards [(isClosed_tsupport (f := g)).isOpen_compl.mem_nhds hz_not]
                      with w hw
                    simp [image_eq_zero_of_notMem_tsupport hw]
                  exact continuousAt_const.congr_of_eventuallyEq hev
              have hcs : HasCompactSupport (fun z => f₂ z * (g z : ℂ)) :=
                HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun z hz =>
                  subset_closure fun hg0 => hz (by simp [hg0])
              exact (hc.integrable_of_hasCompactSupport hcs).integrableOn
            rw [hΩ_eq, MeasureTheory.integral_sub hi1 hi2, hset1, hset2, hl2_eq, sub_self]
          have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_loc hreal
          rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' hU.measurableSet]
          exact hae
        have hall : ∀ᵐ z ∂(MeasureTheory.volume.restrict U),
            ∀ IK : FormIdx n p (q - 1), PQForm.coeff d IK.1 IK.2 z = 0 := by
          rw [MeasureTheory.ae_all_iff]
          intro ⟨I, K⟩
          filter_upwards [hcoeff I K, MeasureTheory.ae_restrict_mem hU.measurableSet] with z hz hzU
          have hκ_ne : (S.kappa z : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (S.kappa_pos (S.sub_Nhd (hU_sub_Ω hzU))).ne'
          rcases mul_eq_zero.mp hz with h0 | h0
          · exact False.elim (hκ_ne h0)
          · exact star_eq_zero.mp (by simpa using h0)
        have hae_vol : S.dbarStar u =ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict U)] S.vartheta u := by
          filter_upwards [hall] with z hz
          rw [← sub_eq_zero]
          exact FormFiber.ext fun I K => hz (I, K)
        exact hae_vol.filter_mono
          (MeasureTheory.Measure.ae_le_iff_absolutelyContinuous.mpr
            ((MeasureTheory.withDensity_absolutelyContinuous MeasureTheory.volume _).restrict U))
      · have hq0 : q = 0 := by omega
        subst hq0
        rw [S.dbarStar_zero_deg, S.vartheta_zero_deg]
    -- Step 8: For every `φ` smooth on `Ω̄` with compact support in `O`, the boundary term in `frameTheta` vanishes.
    have step8 : ∀ φ : PQForm n p (q - 1),
        SmoothUpToBoundaryW9 S.Ω O φ →
        VanishesOutsideCompactInClosure S.Ω O φ →
        koszulSign p *
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
            ∫ x' : C87.TangentialSpace (2 * n - 1),
              ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                tildeCoeff sys φ I K (x', 0) *
                conj (open Classical in if (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0 then
                  C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K (sys.Ψinv (x', 0))
                else 0) = 0 := by
      intro φ hφ_sm hφ_supp
      by_cases hq1 : 1 ≤ q
      · obtain ⟨_, _, _, hadj⟩ := by
          simpa [IsDbarStar, hq1] using S.dbarStar_spec hu_dom
        obtain ⟨Φ, hΦ_cd, _, _, hΦ_eq⟩ :=
          da_exists_contDiff_eqOn_of_smoothUpToBoundaryW9 S sys hO hO_sub hφ_sm hφ_supp
        have hφ_weak : IsWeakDbarPred S φ (S.dbarPred φ) :=
          da_isWeakDbarPred_of_eqOn_closure S hΦ_cd hΦ_eq
        have h_adj_eq : S.l2Inner (S.dbarPred φ) u = S.l2Inner φ (S.dbarStar u) :=
          hadj φ (S.dbarPred φ) hφ_weak
        obtain ⟨_, hgreen, htheta⟩ := frameTheta S sys hbideg
        dsimp only at hgreen htheta
        have h_green := hgreen hO hO_sub u φ hu_sm hφ_sm (Or.inr hφ_supp)
        have hth_eq := (htheta hO hO_sub u).2 hu_sm
        obtain ⟨Kφ, _, hKφ_sub, hKφ_van⟩ := hφ_supp
        have hl2_star_theta : S.l2Inner φ (S.dbarStar u) = S.l2Inner φ (S.vartheta u) := by
          unfold Setting.l2Inner
          refine MeasureTheory.integral_congr_ae ?_
          have hstep7' : ∀ᵐ z ∂S.dVg, z ∈ O ∩ S.Ω → S.dbarStar u z = S.vartheta u z :=
            (MeasureTheory.ae_restrict_iff' (hO.inter S.isOpen_Ω).measurableSet).mp step7
          rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet]
          filter_upwards [hstep7'] with z hz7 hzΩ
          by_cases hzO : z ∈ O
          · rw [hz7 ⟨hzO, hzΩ⟩]
          · have hz_not : z ∉ Kφ := fun hm => hzO (hKφ_sub hm).1
            have hφ0 : φ z = 0 := hKφ_van z (subset_closure hzΩ) hz_not
            simp [Setting.fiberInner, hφ0]
        have hl2_congr_O : ∀ w : PQForm n p (q - 1),
            (∀ z ∈ O ∩ closure S.Ω, S.vartheta u z = w z) →
            S.l2Inner φ (S.vartheta u) = S.l2Inner φ w := by
          intro w hw
          unfold Setting.l2Inner
          refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ => ?_
          by_cases hzO : z ∈ O
          · rw [hw z ⟨hzO, subset_closure hzΩ⟩]
          · have hz_not : z ∉ Kφ := fun hm => hzO (hKφ_sub hm).1
            have hφ0 : φ z = 0 := hKφ_van z (subset_closure hzΩ) hz_not
            simp [Setting.fiberInner, hφ0]
        rw [h_adj_eq, hl2_star_theta, hl2_congr_O _ hth_eq] at h_green
        exact add_eq_left.mp h_green.symm
      · have hq0 : q = 0 := by omega
        subst hq0
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun I _ =>
          Finset.sum_eq_zero fun K _ => ?_)
        have hzero : ∀ x' : C87.TangentialSpace (2 * n - 1),
            ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
              tildeCoeff sys φ I K (x', 0) *
              conj (open Classical in
                if (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0 then
                  C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K (sys.Ψinv (x', 0))
                else 0) = 0 := by
          intro x'
          have hprep0 : C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K (sys.Ψinv (x', 0)) = 0 := rfl
          split_ifs <;> simp [hprep0]
        simp only [hzero, MeasureTheory.integral_zero]
    -- Step 9: Testing `φ̃_{IK} = χ ũ_{I,nK}` gives `∫ (a κ̃ χ |ũ_{I,nK}|²)(x', 0) dx' = 0`.
    have step9 : ∀ (hq : 1 ≤ q) (I : MultiIdx n p) (K : MultiIdx n (q - 1))
        (x'₀ : C87.TangentialSpace (2 * n - 1)), (x'₀, (0 : ℝ)) ∈ sys.Ψ '' O →
        ∃ χ : C87.ChartSpace n → ℝ,
          ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ sys.Ψ '' O ∧
          (∀ y, 0 ≤ χ y) ∧ 0 < χ (x'₀, 0) ∧
          (∫ x' : C87.TangentialSpace (2 * n - 1),
            sys.aFn (x', 0) * sys.tildeKappa (x', 0) * χ (x', 0) *
              ‖C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K (sys.Ψinv (x', 0))‖ ^ 2) = 0 := by
      intro hq I K x'₀ hy₀
      have hU_O : IsOpen (sys.Ψ '' O) := da_isOpen_image_of_subset sys hO hO_sub
      obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, hχ_01, Vχ, _, hK_Vχ, hχ_one⟩ :=
        Catlin.Cited.smoothUrysohn_chartSpace (isCompact_singleton (x := (x'₀, (0 : ℝ))))
          hU_O (Set.singleton_subset_iff.mpr hy₀)
      have hχ_pos : 0 < χ (x'₀, 0) := by
        rw [hχ_one (x'₀, 0) (hK_Vχ (Set.mem_singleton _))]
        norm_num
      let K_z : Set (Cn n) := sys.Ψinv '' tsupport χ
      have hK_z_comp : IsCompact K_z :=
        hχ_cs.isCompact.image_of_continuousOn
          (sys.smooth_Ψinv.continuousOn.mono (hχ_ts.trans (Set.image_mono hO_sub)))
      have hK_z_sub : K_z ⊆ O := by
        rintro _ ⟨y, hy, rfl⟩
        rcases hχ_ts hy with ⟨z, hzO, rfl⟩
        rwa [sys.left_inv z (hO_sub hzO)]
      let χ_cn : Cn n → ℂ := fun z => open Classical in if z ∈ O then ((χ (sys.Ψ z) : ℝ) : ℂ) else 0
      have hχcn_cd : ContDiff ℝ ∞ χ_cn := by
        have hO_cd : ContDiffOn ℝ ∞ χ_cn O := by
          have h1 : ContDiffOn ℝ ∞ (fun z => ((χ (sys.Ψ z) : ℝ) : ℂ)) O :=
            (Complex.ofRealCLM.contDiff.comp hχ_cd).comp_contDiffOn (sys.smooth_Ψ.mono hO_sub)
          exact h1.congr fun z hz => by classical simp [χ_cn, hz]
        have hC_cd : ContDiffOn ℝ ∞ χ_cn K_zᶜ := by
          refine (contDiffOn_const (c := (0 : ℂ))).congr fun z hz => ?_
          classical
          change (if z ∈ O then ((χ (sys.Ψ z) : ℝ) : ℂ) else 0) = 0
          split_ifs with hzO
          · have hnot : sys.Ψ z ∉ tsupport χ := fun hm =>
              hz ⟨sys.Ψ z, hm, sys.left_inv z (hO_sub hzO)⟩
            rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
          · rfl
        have hcov : O ∪ K_zᶜ = Set.univ := Set.eq_univ_iff_forall.mpr fun z => by
          by_cases hzK : z ∈ K_z
          · exact Or.inl (hK_z_sub hzK)
          · exact Or.inr hzK
        exact contDiff_of_contDiffOn_union_of_isOpen hO_cd hC_cd hcov hO hK_z_comp.isClosed.isOpen_compl
      let B : PQForm n p (q - 1) :=
        sys.ofCoeff (PQForm.ofCoeff fun I' K' _ => if I' = I ∧ K' = K then (1 : ℂ) else 0)
      have hB_sm : SmoothUpToBoundaryW9 S.Ω O B :=
        da_smoothUpToBoundaryW9_of_contDiffOn hO
          ((da_contDiffOn_basisForm S sys I K).mono hO_sub)
      let f_prep : Cn n → ℂ := C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K
      have hf_sm : SmoothUpToBoundaryW9 S.Ω O f_prep :=
        da_smoothUpToBoundaryW9_prependNormal S sys hO hO_sub hq hu_sm I K
      let φ : PQForm n p (q - 1) := fun z => (χ_cn z * f_prep z) • B z
      have hφ_sm : SmoothUpToBoundaryW9 S.Ω O φ :=
        da_smoothUpToBoundaryW9_bilinear S.isOpen_Ω hO
          (da_csmulCLM (FormFiber n p (q - 1)))
          (da_smoothUpToBoundaryW9_mul S.isOpen_Ω hO
            (da_smoothUpToBoundaryW9_of_contDiffOn hO hχcn_cd.contDiffOn) hf_sm)
          hB_sm
      have hφ_supp : VanishesOutsideCompactInClosure S.Ω O φ := by
        refine ⟨K_z ∩ closure S.Ω, hK_z_comp.inter_right isClosed_closure,
          Set.inter_subset_inter_left (closure S.Ω) hK_z_sub, fun z hzcl hzK => ?_⟩
        have hzKz : z ∉ K_z := fun h => hzK ⟨h, hzcl⟩
        have hχ0 : χ_cn z = 0 := by
          classical
          change (if z ∈ O then ((χ (sys.Ψ z) : ℝ) : ℂ) else 0) = 0
          split_ifs with hzO
          · have hnot : sys.Ψ z ∉ tsupport χ := fun hm =>
              hzKz ⟨sys.Ψ z, hm, sys.left_inv z (hO_sub hzO)⟩
            rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
          · rfl
        simp [φ, hχ0]
      have hbdry := step8 φ hφ_sm hφ_supp
      have htc_eq : ∀ (I' : MultiIdx n p) (K' : MultiIdx n (q - 1))
          (x' : C87.TangentialSpace (2 * n - 1)),
          ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
            tildeCoeff sys φ I' K' (x', 0) *
            conj (open Classical in
              if (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0 then
                C87.formFrameCoeffPrependBar sys.L u I' S.normalIdx K' (sys.Ψinv (x', 0))
              else 0) =
            if I' = I ∧ K' = K then
              ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) * χ (x', 0) *
                ‖f_prep (sys.Ψinv (x', 0))‖ ^ 2 : ℝ) : ℂ)
            else 0 := by
        intro I' K' x'
        classical
        by_cases hy : (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0
        · have hzUc : sys.Ψinv (x', 0) ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
          have hcoeff_B : sys.coeffIJ B I' K' (sys.Ψinv (x', 0)) =
              if I' = I ∧ K' = K then (1 : ℂ) else 0 := by
            rw [da_coeffIJ_ofCoeff S sys _ I' K' hzUc, PQForm.coeff_ofCoeff]
          have htc : tildeCoeff sys φ I' K' (x', 0) =
              if I' = I ∧ K' = K then χ_cn (sys.Ψinv (x', 0)) * f_prep (sys.Ψinv (x', 0)) else 0 := by
            unfold tildeCoeff
            rw [ite_eq_left_iff.mpr fun h => absurd hy h]
            have hsm : sys.coeffIJ φ I' K' (sys.Ψinv (x', 0)) =
                (χ_cn (sys.Ψinv (x', 0)) * f_prep (sys.Ψinv (x', 0))) *
                  sys.coeffIJ B I' K' (sys.Ψinv (x', 0)) :=
              da_coeffIJ_smul S sys (fun w => χ_cn w * f_prep w) B I' K' (sys.Ψinv (x', 0))
            rw [hsm, hcoeff_B]
            split_ifs with hIK
            · exact mul_one _
            · exact mul_zero _
          have hχ_match : χ_cn (sys.Ψinv (x', 0)) = ((χ (x', 0) : ℝ) : ℂ) := by
            dsimp only [χ_cn]
            split_ifs with hzO
            · rw [sys.right_inv hy.1]
            · have hnot : (x', 0) ∉ sys.Ψ '' O := by
                rintro ⟨z, hzO', hzy⟩
                apply hzO
                have hzi : sys.Ψinv (x', 0) = z := by rw [← hzy, sys.left_inv z (hO_sub hzO')]
                rwa [hzi]
              have hnot_supp : (x', 0) ∉ tsupport χ := fun hm => hnot (hχ_ts hm)
              rw [image_eq_zero_of_notMem_tsupport hnot_supp, Complex.ofReal_zero]
          rw [ite_eq_left_iff.mpr fun h => absurd hy h, htc]
          split_ifs with hIK
          · rcases hIK with ⟨rfl, rfl⟩
            rw [hχ_match]
            have hconj : f_prep (sys.Ψinv (x', 0)) * conj (f_prep (sys.Ψinv (x', 0))) =
                ((‖f_prep (sys.Ψinv (x', 0))‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc
              ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
                  (((χ (x', 0) : ℝ) : ℂ) * f_prep (sys.Ψinv (x', 0))) *
                  conj (f_prep (sys.Ψinv (x', 0)))
                = ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) * χ (x', 0) : ℝ) : ℂ) *
                    (f_prep (sys.Ψinv (x', 0)) * conj (f_prep (sys.Ψinv (x', 0)))) := by
                    push_cast; ring
              _ = ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) * χ (x', 0) *
                    ‖f_prep (sys.Ψinv (x', 0))‖ ^ 2 : ℝ) : ℂ) := by
                    rw [hconj]; push_cast; ring
          · simp only [mul_zero, zero_mul]
        · have hnotO : (x', 0) ∉ sys.Ψ '' O := fun ⟨z, hzO, hzy⟩ =>
            hy ⟨⟨z, hO_sub hzO, hzy⟩, by simp⟩
          have hnot_supp : (x', 0) ∉ tsupport χ := fun hm => hnotO (hχ_ts hm)
          have hχ0 : χ (x', 0) = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
          have htc0 : tildeCoeff sys φ I' K' (x', 0) = 0 := by
            unfold tildeCoeff
            exact ite_eq_right_iff.mpr fun h => absurd h hy
          rw [htc0, mul_zero, zero_mul, hχ0, mul_zero, zero_mul, Complex.ofReal_zero]
          split_ifs <;> rfl
      have hsum_eq : (∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (q - 1),
          ∫ x' : C87.TangentialSpace (2 * n - 1),
            ((sys.aFn (x', 0) * sys.tildeKappa (x', 0) : ℝ) : ℂ) *
              tildeCoeff sys φ I' K' (x', 0) *
              conj (open Classical in
                if (x', 0) ∈ sys.Ψ '' sys.Uc ∧ ((x', 0) : C87.ChartSpace n).2 ≤ 0 then
                  C87.formFrameCoeffPrependBar sys.L u I' S.normalIdx K' (sys.Ψinv (x', 0))
                else 0)) =
          ((∫ x' : C87.TangentialSpace (2 * n - 1),
            sys.aFn (x', 0) * sys.tildeKappa (x', 0) * χ (x', 0) *
              ‖f_prep (sys.Ψinv (x', 0))‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [htc_eq]
        rw [Finset.sum_eq_single I
          (fun I' _ hI' => Finset.sum_eq_zero fun K' _ => by
            simp only [hI', false_and, ↓reduceIte, MeasureTheory.integral_zero])
          (fun hi => absurd (Finset.mem_univ I) hi)]
        rw [Finset.sum_eq_single K
          (fun K' _ hK' => by simp only [hK', and_false, ↓reduceIte, MeasureTheory.integral_zero])
          (fun hk => absurd (Finset.mem_univ K) hk)]
        simp only [and_self, ↓reduceIte]
        exact integral_ofReal
      rw [hsum_eq] at hbdry
      have hkos_ne : koszulSign p ≠ 0 := fun h0 => by
        have h1 := norm_koszulSign p
        simp [h0] at h1
      have hreal0 : ((∫ x' : C87.TangentialSpace (2 * n - 1),
          sys.aFn (x', 0) * sys.tildeKappa (x', 0) * χ (x', 0) *
            ‖f_prep (sys.Ψinv (x', 0))‖ ^ 2 : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hbdry).resolve_left hkos_ne
      exact ⟨χ, hχ_cd, hχ_cs, hχ_ts, fun y => (hχ_01 y).1, hχ_pos,
        Complex.ofReal_eq_zero.mp hreal0⟩
    -- Step 10: Positivity and continuity yield `ũ_{I,nK}(x'₀, 0) = 0`, hence `u_{IJ} = 0` on `bΩ ∩ O` (`n ∈ J`).
    have step10 : ∀ z ∈ frontier S.Ω ∩ O, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → sys.coeffIJ u I J z = 0 := by
      intro z ⟨hz_fr, hzO⟩ I J hmem
      have hzUc : z ∈ sys.Uc := hO_sub hzO
      have hq : 1 ≤ q := J.2 ▸ Finset.card_pos.mpr ⟨S.normalIdx, hmem⟩
      let K : MultiIdx n (q - 1) := MultiIdx.erasePred J S.normalIdx hmem
      have hnot : S.normalIdx ∉ K.1 := MultiIdx.notMem_erasePred J S.normalIdx hmem
      let x'₀ : C87.TangentialSpace (2 * n - 1) := (sys.Ψ z).1
      have hy0_2 : (sys.Ψ z).2 = 0 := by
        rw [sys.last_eq_r z hzUc]
        exact (S.mem_frontier_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mp hz_fr
      have hy0_eq : (x'₀, (0 : ℝ)) = sys.Ψ z := Prod.ext rfl hy0_2.symm
      have hy₀ : (x'₀, (0 : ℝ)) ∈ sys.Ψ '' O := ⟨z, hzO, hy0_eq.symm⟩
      obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, hχ_nonneg, hχ_pos, hint0⟩ :=
        step9 hq I K x'₀ hy₀
      let U_slice : Set (C87.TangentialSpace (2 * n - 1)) := {x' | (x', (0 : ℝ)) ∈ sys.Ψ '' O}
      have hU_slice : IsOpen U_slice :=
        (da_isOpen_image_of_subset sys hO hO_sub).preimage (continuous_id.prodMk continuous_const)
      let f_prep : Cn n → ℂ := C87.formFrameCoeffPrependBar sys.L u I S.normalIdx K
      let G : C87.TangentialSpace (2 * n - 1) → ℝ := fun x' =>
        sys.aFn (x', 0) * sys.tildeKappa (x', 0) * χ (x', 0) * ‖f_prep (sys.Ψinv (x', 0))‖ ^ 2
      have hG_cont : ContinuousOn G U_slice := by
        have hmap_O : Set.MapsTo (fun x' : C87.TangentialSpace (2 * n - 1) => (x', (0 : ℝ)))
            U_slice (sys.Ψ '' O) := fun _ hx => hx
        have hmap_Uc : Set.MapsTo (fun x' : C87.TangentialSpace (2 * n - 1) => (x', (0 : ℝ)))
            U_slice (sys.Ψ '' sys.Uc) := hmap_O.mono_right (Set.image_mono hO_sub)
        have hmap_cl : Set.MapsTo (fun x' => sys.Ψinv (x', 0)) U_slice (O ∩ closure S.Ω) :=
          fun x' hx => da_mapsTo_Ψinv_cl sys hO_sub
            ⟨show ((x', (0 : ℝ)) : C87.ChartSpace n).2 ≤ 0 from le_rfl, hx⟩
        have hfa : ContinuousOn (fun x' => sys.aFn (x', 0)) U_slice :=
          sys.contDiffOn_aFn.continuousOn.comp
            (continuous_id.prodMk continuous_const).continuousOn hmap_Uc
        have hftk : ContinuousOn (fun x' => sys.tildeKappa (x', 0)) U_slice :=
          sys.contDiffOn_tildeKappa.continuousOn.comp
            (continuous_id.prodMk continuous_const).continuousOn hmap_Uc
        have hfχ : ContinuousOn (fun x' => χ (x', 0)) U_slice :=
          hχ_cd.continuous.continuousOn.comp
            (continuous_id.prodMk continuous_const).continuousOn (Set.mapsTo_univ _ _)
        have hfp_cont : ContinuousOn f_prep (O ∩ closure S.Ω) :=
          (da_smoothUpToBoundaryW9_prependNormal S sys hO hO_sub hq hu_sm I K 0).2.1
        have hΨinv_cont : ContinuousOn (fun x' => sys.Ψinv (x', 0)) U_slice :=
          sys.smooth_Ψinv.continuousOn.comp
            (continuous_id.prodMk continuous_const).continuousOn hmap_Uc
        have hff : ContinuousOn (fun x' => ‖f_prep (sys.Ψinv (x', 0))‖ ^ 2) U_slice :=
          ((hfp_cont.comp hΨinv_cont hmap_cl).norm).pow 2
        exact ((hfa.mul hftk).mul hfχ).mul hff
      have hG_nonneg : ∀ x' ∈ U_slice, 0 ≤ G x' := by
        intro x' hx'
        have hyUc : (x', (0 : ℝ)) ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hx'
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (sys.aFn_pos hyUc).le (sys.tildeKappa_pos hyUc).le)
            (hχ_nonneg _))
          (sq_nonneg _)
      let K_c : Set (C87.TangentialSpace (2 * n - 1)) :=
        (fun x' : C87.TangentialSpace (2 * n - 1) => (x', (0 : ℝ))) ⁻¹' tsupport χ
      have hK_c_comp : IsCompact K_c :=
        IsCompact.of_isClosed_subset
          (hχ_cs.isCompact.image continuous_fst)
          ((isClosed_tsupport (f := χ)).preimage (continuous_id.prodMk continuous_const))
          fun x' hx' => ⟨(x', 0), hx', rfl⟩
      have hK_c_sub : K_c ⊆ U_slice := fun x' hx' => hχ_ts hx'
      have hG_int : MeasureTheory.IntegrableOn G U_slice MeasureTheory.volume := by
        have hiK : MeasureTheory.IntegrableOn G K_c MeasureTheory.volume :=
          (hG_cont.mono hK_c_sub).integrableOn_compact hK_c_comp
        have hiD : MeasureTheory.IntegrableOn G (U_slice \ K_c) MeasureTheory.volume := by
          refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
            (s := U_slice \ K_c)).congr_fun ?_
            (hU_slice.sdiff hK_c_comp.isClosed).measurableSet
          intro x' hx'
          have hnot : (x', (0 : ℝ)) ∉ tsupport χ := hx'.2
          simp [G, image_eq_zero_of_notMem_tsupport hnot]
        have hunion : K_c ∪ (U_slice \ K_c) = U_slice := Set.union_sdiff_cancel hK_c_sub
        rw [← hunion]
        exact hiK.union hiD
      have hG_zero : ∫ x' in U_slice, G x' = 0 := by
        rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' => ?_]
        · exact hint0
        · have hnot : (x', (0 : ℝ)) ∉ tsupport χ := fun hm => hx' (hχ_ts hm)
          simp [G, image_eq_zero_of_notMem_tsupport hnot]
      have hG_x₀ := da_eqOn_zero_of_continuousOn_of_integral_nonneg
        hU_slice hG_cont hG_nonneg hG_int hG_zero x'₀ hy₀
      have hy₀Uc : (x'₀, (0 : ℝ)) ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hy₀
      have hcoeff_pos : 0 < sys.aFn (x'₀, 0) * sys.tildeKappa (x'₀, 0) * χ (x'₀, 0) :=
        mul_pos (mul_pos (sys.aFn_pos hy₀Uc) (sys.tildeKappa_pos hy₀Uc)) hχ_pos
      have hnorm0 : ‖f_prep (sys.Ψinv (x'₀, 0))‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hG_x₀).resolve_left hcoeff_pos.ne'
      have hf0 : f_prep (sys.Ψinv (x'₀, 0)) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      have hz_inv : sys.Ψinv (x'₀, 0) = z := by
        rw [hy0_eq, sys.left_inv z hzUc]
      rw [hz_inv] at hf0
      change prependCoeff (fun J' => sys.coeffIJ u I J' z) S.normalIdx K = 0 at hf0
      rw [prependCoeff_of_notMem hq _ hnot,
        MultiIdx.insertPred_erasePred J S.normalIdx hmem hq hnot] at hf0
      exact (mul_eq_zero.mp hf0).resolve_left (wedgeSign_ne_zero K.1 S.normalIdx)
    exact ⟨step7, step10⟩
  -- Step 11: Inclusion `𝒟^{p,q}(V) ⊆ Dom(∂̄) ∩ Dom(∂̄*_g)` with `∂̄*_g = ϑ_g` for `V ⊆ U_c`.
  have step11 :
      ∀ {V : Set (Cn n)}, V ⊆ sys.Uc →
        ∀ u ∈ DpqW9 S V p q,
          u ∈ DomQ S p q ∧
            IsWeakDbar S u (S.dbar u) ∧
            IsDbarStar S u (S.vartheta u) ∧
            (S.dbarStar u =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] S.vartheta u) := by
    intro V hV u hu
    obtain ⟨_, _, hu_sm, hu_suppV, hu_bdryV⟩ := (mem_DpqW9_iff_sys sys hV u).mp hu
    obtain ⟨K, hK_comp, hK_sub, hK_van⟩ := hu_suppV
    have hu_suppUc : VanishesOutsideCompactInClosure S.Ω sys.Uc u :=
      ⟨K, hK_comp, hK_sub.trans (Set.inter_subset_inter_left (closure S.Ω) hV), hK_van⟩
    have hu_bdryUc : ∀ z ∈ frontier S.Ω ∩ sys.Uc, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → sys.coeffIJ u I J z = 0 := by
      intro z hz I J hmem
      by_cases hzK : z ∈ K
      · exact hu_bdryV z ⟨hz.1, (hK_sub hzK).1⟩ I J hmem
      · have hu0 : u z = 0 := hK_van z (frontier_subset_closure hz.1) hzK
        simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff,
          C87.formFrameCoeff, hu0, C87.frameCoeff_zero]
    obtain ⟨hdom_star, hstar, hae⟩ := part1 u hu_sm hu_suppUc hu_bdryUc
    obtain ⟨G, hG_cd, _, _, hG_eq⟩ :=
      da_exists_contDiff_eqOn_of_smoothUpToBoundaryW9 S sys sys.isOpen_Uc Set.Subset.rfl
        (hu_sm.mono_open (Set.subset_univ _)) hu_suppUc
    have hweak : IsWeakDbar S u (S.dbar u) :=
      da_isWeakDbarPred_of_eqOn_closure (r := q + 1) S hG_cd hG_eq
    have hdom_dbar : u ∈ DomDbar S p q := ⟨S.dbar u, hweak⟩
    exact ⟨⟨hdom_dbar, hdom_star⟩, hweak, hstar, hae⟩
  exact ⟨part1, part2, step11⟩

end Catlin.C83.W9
