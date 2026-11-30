import Catlin.C87.W5a.Hq
import Catlin.C87.W5b.FrameOps
import Catlin.C87.W5b.FrameBracket
import Catlin.C87.W5b.HessianFrame
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open Catlin
open scoped ComplexConjugate

namespace Catlin.C87

private lemma contDiffOn_one_fderiv_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (v : E) :
    ContDiffOn ℝ 1 (fun w => fderiv ℝ f w v) U :=
  (hf.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const

private lemma contDiffOn_one_dz {n : ℕ} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (a : Fin n) :
    ContDiffOn ℝ 1 (dz a f) U := by
  have h1 := contDiffOn_one_fderiv_apply hU hf (Cn.e a)
  have h2 := contDiffOn_one_fderiv_apply hU hf (Complex.I • (Cn.e a : Cn n))
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul h2))

private lemma contDiffOn_one_dzbar {n : ℕ} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (b : Fin n) :
    ContDiffOn ℝ 1 (dzbar b f) U := by
  have h1 := contDiffOn_one_fderiv_apply hU hf (Cn.e b)
  have h2 := contDiffOn_one_fderiv_apply hU hf (Complex.I • (Cn.e b : Cn n))
  exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul h2))

private lemma contDiffOn_one_vfield_apply {n : ℕ} {X : VField n} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (X.apply f) U := by
  have hXa : ∀ a : Fin n, ContDiffOn ℝ 1 (fun z => X z a) U := fun a =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hX a
  have heq : X.apply f = fun z => ∑ a : Fin n, X z a * dz a f z := rfl
  rw [heq]
  exact ContDiffOn.sum fun a _ => (hXa a).mul (contDiffOn_one_dz hU hf a)

private lemma contDiffOn_one_vfield_applyBar {n : ℕ} {X : VField n} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (X.applyBar f) U := by
  have hXa : ∀ a : Fin n, ContDiffOn ℝ 1 (fun z => conj (X z a)) U := fun a =>
    Complex.conjCLE.contDiff.comp_contDiffOn ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hX a)
  have heq : X.applyBar f = fun z => ∑ a : Fin n, conj (X z a) * dzbar a f z := rfl
  rw [heq]
  exact ContDiffOn.sum fun a _ => (hXa a).mul (contDiffOn_one_dzbar hU hf a)

private lemma vfield_applyBar_sub {n : ℕ} (L : VField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L.applyBar (fun w => f w - g w) z = L.applyBar f z - L.applyBar g z := by
  have hsub : (fun w => f w - g w) = f + (fun w => (-1 : ℂ) * g w) := by
    funext w
    simp [Pi.add_apply]
    ring
  rw [hsub, L.applyBar_add hf (hg.const_mul (-1 : ℂ)), L.applyBar_const_mul]
  ring

/-- [pde:lem:weighted-commutator] Weighted commutator `[δ_j, L̄_k] v = φ_{j k̄} v + ∑_m α^m_{jk} δ_m v - ∑_m conj(α^m_{kj}) L̄_m v` on `W ∩ Ω̄` for `φ ∈ C^2(W ∩ Ω̄; ℝ)` and `v ∈ C^2(W ∩ Ω̄)`. -/
theorem weightedCommutator {n : ℕ} (S : Setting n) {W : Set (Cn n)} {L : Fin n → VField n}
    (hL : AdaptedFrame S W L)
    {φ : Cn n → ℝ} (hφ : CkUpToBoundary 2 S.Ω W φ)
    {v : Cn n → ℂ} (hv : CkUpToBoundary 2 S.Ω W v)
    (j k : Fin n) :
    let α : Fin n → Fin n → Fin n → Cn n → ℂ := fun j' k' m z =>
      ∑ a : Fin n,
        dualCoframeMatrix L z m a *
          ((CVField.ofHol (L j')).bracket (CVField.ofBar (L k'))).hol z a
    ∀ z ∈ W ∩ closure S.Ω,
      deltaScalar S L φ j (vfieldApplyBarClosure S.Ω (L k) v) z -
          vfieldApplyBarClosure S.Ω (L k) (deltaScalar S L φ j v) z =
        leviMatrixClosureAt S.Ω φ (fun a => L a z) z j k * v z +
          ∑ m : Fin n, α j k m z * deltaScalar S L φ m v z -
          ∑ m : Fin n, conj (α k j m z) * vfieldApplyBarClosure S.Ω (L m) v z := by
  intro α z hz
  obtain ⟨Uφ, gφ, hUφ_open, hUφ_sub, hgφ, heqφ⟩ := hφ
  obtain ⟨Uv, gv, hUv_open, hUv_sub, hgv, heqv⟩ := hv
  let U : Set (Cn n) := W ∩ (Uφ ∩ Uv)
  have hU_open : IsOpen U := hL.isOpen_W.inter (hUφ_open.inter hUv_open)
  have hUW : U ⊆ W := Set.inter_subset_left
  have hzU : z ∈ U := ⟨hz.1, hUφ_sub hz, hUv_sub hz⟩
  have hgφU : ContDiffOn ℝ 2 (cplx gφ) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hgφ.mono (Set.inter_subset_right.trans Set.inter_subset_left))
  have hgvU : ContDiffOn ℝ 2 gv U :=
    hgv.mono (Set.inter_subset_right.trans Set.inter_subset_right)
  have heq_φ : Set.EqOn (cplx gφ) (cplx φ) (U ∩ closure S.Ω) := fun w hw =>
    congrArg (fun r : ℝ => (r : ℂ)) (heqφ ⟨hUW hw.1, hw.2⟩)
  have heq_v : Set.EqOn gv v (U ∩ closure S.Ω) := fun w hw =>
    heqv ⟨hUW hw.1, hw.2⟩
  have hL1 : ∀ m : Fin n, ContDiffOn ℝ 1 (L m) U := fun m =>
    ((hL.smooth_L m).mono hUW).of_le (WithTop.coe_le_coe.mpr le_top)
  have hv_bar : ∀ m : Fin n,
      Set.EqOn ((L m).applyBar gv) (vfieldApplyBarClosure S.Ω (L m) v) (U ∩ closure S.Ω) :=
    fun m _ hw =>
      (vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω hU_open (L m)
        (hgvU.of_le (by norm_num)) heq_v hw.1 hw.2).symm
  have hφ_hol : ∀ m : Fin n,
      Set.EqOn ((L m).apply (cplx gφ)) (vfieldApplyClosure S.Ω (L m) (cplx φ))
        (U ∩ closure S.Ω) :=
    fun m _ hw =>
      (vfieldApplyClosure_eq_of_ext S.isOpen_Ω hU_open (L m)
        (hgφU.of_le (by norm_num)) heq_φ hw.1 hw.2).symm
  have hv_hol : ∀ m : Fin n,
      Set.EqOn ((L m).apply gv) (vfieldApplyClosure S.Ω (L m) v) (U ∩ closure S.Ω) :=
    fun m _ hw =>
      (vfieldApplyClosure_eq_of_ext S.isOpen_Ω hU_open (L m)
        (hgvU.of_le (by norm_num)) heq_v hw.1 hw.2).symm
  have hdelta_eq : ∀ m : Fin n,
      Set.EqOn (fun w => (L m).apply gv w - (L m).apply (cplx gφ) w * gv w)
        (deltaScalar S L φ m v) (U ∩ closure S.Ω) := by
    intro m w hw
    simp only [deltaScalar, ← hv_hol m hw, ← hφ_hol m hw, ← heq_v hw]
  have step1 :
      deltaScalar S L φ j (vfieldApplyBarClosure S.Ω (L k) v) z -
          vfieldApplyBarClosure S.Ω (L k) (deltaScalar S L φ j v) z =
        ((L j).apply ((L k).applyBar gv) z - (L k).applyBar ((L j).apply gv) z) +
          (L k).applyBar ((L j).apply (cplx gφ)) z * v z := by
    have hc_bar : ContDiffOn ℝ 1 ((L k).applyBar gv) U :=
      contDiffOn_one_vfield_applyBar hU_open (hL1 k) hgvU
    have hterm1 :
        vfieldApplyClosure S.Ω (L j) (vfieldApplyBarClosure S.Ω (L k) v) z =
          (L j).apply ((L k).applyBar gv) z :=
      vfieldApplyClosure_eq_of_ext S.isOpen_Ω hU_open (L j) hc_bar (hv_bar k) hzU hz.2
    have hc_j_v : ContDiffOn ℝ 1 ((L j).apply gv) U :=
      contDiffOn_one_vfield_apply hU_open (hL1 j) hgvU
    have hc_j_φ : ContDiffOn ℝ 1 ((L j).apply (cplx gφ)) U :=
      contDiffOn_one_vfield_apply hU_open (hL1 j) hgφU
    have hc_delta :
        ContDiffOn ℝ 1 (fun w => (L j).apply gv w - (L j).apply (cplx gφ) w * gv w) U :=
      hc_j_v.sub (hc_j_φ.mul (hgvU.of_le (by norm_num)))
    have hterm2 :
        vfieldApplyBarClosure S.Ω (L k) (deltaScalar S L φ j v) z =
          (L k).applyBar (fun w => (L j).apply gv w - (L j).apply (cplx gφ) w * gv w) z :=
      vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω hU_open (L k) hc_delta (hdelta_eq j) hzU hz.2
    have hdiff_v : DifferentiableAt ℝ gv z :=
      ((hgvU.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds hzU)
    have hdiff_jv : DifferentiableAt ℝ ((L j).apply gv) z :=
      (hc_j_v.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hzU)
    have hdiff_jφ : DifferentiableAt ℝ ((L j).apply (cplx gφ)) z :=
      (hc_j_φ.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hzU)
    have hprod :
        (L k).applyBar (fun w => (L j).apply gv w - (L j).apply (cplx gφ) w * gv w) z =
          (L k).applyBar ((L j).apply gv) z -
            ((L k).applyBar ((L j).apply (cplx gφ)) z * gv z +
              (L j).apply (cplx gφ) z * (L k).applyBar gv z) := by
      have hp_eq :
          (fun w => (L j).apply gv w - (L j).apply (cplx gφ) w * gv w) =
            fun w => (L j).apply gv w - ((L j).apply (cplx gφ) * gv) w := rfl
      rw [hp_eq, vfield_applyBar_sub (L k) hdiff_jv (hdiff_jφ.mul hdiff_v),
        (L k).applyBar_mul hdiff_jφ hdiff_v]
    have hδ_lhs :
        deltaScalar S L φ j (vfieldApplyBarClosure S.Ω (L k) v) z =
          (L j).apply ((L k).applyBar gv) z - (L j).apply (cplx gφ) z * (L k).applyBar gv z := by
      simp only [deltaScalar, hterm1, ← hφ_hol j ⟨hzU, hz.2⟩, ← hv_bar k ⟨hzU, hz.2⟩]
    rw [hδ_lhs, hterm2, hprod, heq_v ⟨hzU, hz.2⟩]
    ring
  have step2 :
      (L j).apply ((L k).applyBar gv) z - (L k).applyBar ((L j).apply gv) z =
        ∑ m : Fin n, α j k m z * (L m).apply gv z -
          ∑ m : Fin n, conj (α k j m z) * (L m).applyBar gv z := by
    have hX : (CVField.ofHol (L j)).SmoothOn U := ⟨(hL.smooth_L j).mono hUW, contDiffOn_const⟩
    have hY : (CVField.ofBar (L k)).SmoothOn U := ⟨contDiffOn_const, (hL.smooth_L k).mono hUW⟩
    have hcomm := CVField.bracket_apply_eq hU_open hX hY hzU (hgvU.contDiffAt (hU_open.mem_nhds hzU))
    simp only [CVField.apply_ofHol, CVField.apply_ofBar] at hcomm
    rw [← hcomm]
    have hbr := (frameBracket hL).2 j k z hz.1
    have hhol : ∀ a : Fin n,
        ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a =
          ∑ m : Fin n, α j k m z * L m z a := fun a => by
      simpa [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : Cn n => v a) hbr.1
    have hbar : ∀ a : Fin n,
        ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).bar z a =
          -∑ m : Fin n, α k j m z * L m z a := fun a => by
      simpa [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : Cn n => v a) hbr.2
    have hhol_eq :
        ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol.apply gv z =
          ∑ m : Fin n, α j k m z * (L m).apply gv z := by
      rw [VField.apply_def]
      simp_rw [hhol, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [VField.apply_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hbar_eq :
        ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).bar.applyBar gv z =
          -∑ m : Fin n, conj (α k j m z) * (L m).applyBar gv z := by
      rw [VField.applyBar_def]
      simp_rw [hbar, map_neg, map_sum, map_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [VField.applyBar_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [CVField.apply, hhol_eq, hbar_eq, sub_eq_add_neg]
  have step3 :
      (L k).applyBar ((L j).apply (cplx gφ)) z =
        leviMatrixClosureAt S.Ω φ (fun a => L a z) z j k -
          ∑ m : Fin n, α j k m z * (L m).apply (cplx gφ) z := by
    have hlevi :
        leviMatrixClosureAt S.Ω φ (fun a => L a z) z j k =
          leviAt (cplx gφ) z (L j z) (L k z) := by
      simp only [leviMatrixClosureAt, Matrix.of_apply, leviAt_def]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hbar_ext :
          Set.EqOn (dzbar b (cplx gφ)) (dzbarClosure S.Ω b (cplx φ)) (U ∩ closure S.Ω) :=
        fun w hw =>
          (dzbarClosure_eq_of_ext S.isOpen_Ω hU_open (hgφU.of_le (by norm_num)) heq_φ b
            hw.1 hw.2).symm
      have hdz_eq : dzClosure S.Ω a (dzbarClosure S.Ω b (cplx φ)) z = dz a (dzbar b (cplx gφ)) z :=
        dzClosure_eq_of_ext S.isOpen_Ω hU_open (contDiffOn_one_dzbar hU_open hgφU b) hbar_ext a
          hzU hz.2
      rw [hdz_eq]
    have hhess := (hessianFrame hL hU_open hUW).2.1 hgφU j k z hzU
    rw [hlevi, hhess]
    ring
  have step4 :
      (∑ m : Fin n, α j k m z * (L m).apply gv z -
          ∑ m : Fin n, conj (α k j m z) * (L m).applyBar gv z) +
        (leviMatrixClosureAt S.Ω φ (fun a => L a z) z j k -
          ∑ m : Fin n, α j k m z * (L m).apply (cplx gφ) z) * v z =
      leviMatrixClosureAt S.Ω φ (fun a => L a z) z j k * v z +
        ∑ m : Fin n, α j k m z * deltaScalar S L φ m v z -
        ∑ m : Fin n, conj (α k j m z) * vfieldApplyBarClosure S.Ω (L m) v z := by
    have hδm : ∀ m : Fin n,
        deltaScalar S L φ m v z = (L m).apply gv z - (L m).apply (cplx gφ) z * v z := by
      intro m
      rw [← hdelta_eq m ⟨hzU, hz.2⟩]
      dsimp only
      rw [heq_v ⟨hzU, hz.2⟩]
    have hbarm : ∀ m : Fin n,
        vfieldApplyBarClosure S.Ω (L m) v z = (L m).applyBar gv z :=
      fun m => (hv_bar m ⟨hzU, hz.2⟩).symm
    simp_rw [hδm, hbarm, mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
    have hassoc :
        (∑ m : Fin n, α j k m z * (L m).apply (cplx gφ) z * v z) =
          ∑ m : Fin n, α j k m z * ((L m).apply (cplx gφ) z * v z) :=
      Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
    rw [hassoc]
    ring
  rw [step1, step2, step3, step4]

end Catlin.C87
