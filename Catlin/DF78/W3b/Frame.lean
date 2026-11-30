import Catlin.DF78.W3b.GraphData
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.DF78

private theorem bracket_smoothOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {X Y : CVField N} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    (X.bracket Y).SmoothOn U := by
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  constructor
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hX.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.hol U).mp hY.1 k)).sub
      (hY.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 k))
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hXc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.bar U).mp hY.2 k)).sub
      (hYc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.bar U).mp hX.2 k))

private theorem cvfield_apply_zero {N : ℕ} (Z : CVField N) :
    Z.apply (0 : Cn N → ℂ) = 0 := by
  funext w
  have hdz : ∀ k : Fin N, dz k (0 : Cn N → ℂ) w = 0 := by
    intro k
    change dzDir (Cn.e k) (fun _ : Cn N => (0 : ℂ)) w = 0
    simp [dzDir]
  have hdzbar : ∀ k : Fin N, dzbar k (0 : Cn N → ℂ) w = 0 := by
    intro k
    change dzbarDir (Cn.e k) (fun _ : Cn N => (0 : ℂ)) w = 0
    simp [dzbarDir]
  simp [CVField.apply_def, hdz, hdzbar]

private theorem E0_mem_realTangent {N : ℕ} (G : GraphData N) {w : Cn N} (hw : w ∈ G.M) :
    G.E0 w ∈ Catlin.C84.realTangent G.M w := by
  rw [G.mem_realTangent_M_iff hw]
  intro j
  rw [Catlin.C84.fderiv_eq_two_re_dAt, G.dAt_s_E0 j w]
  simp

private theorem I_smul_E_mem_realTangent {N : ℕ} (G : GraphData N) {w : Cn N} (hw : w ∈ G.M)
    (b : Fin (N - 1)) :
    Complex.I • G.E b w ∈ Catlin.C84.realTangent G.M w := by
  rw [G.mem_realTangent_M_iff hw]
  intro j
  rw [Catlin.C84.fderiv_eq_two_re_dAt]
  have hd : dAt (cplx (G.s j)) w (Complex.I • G.E b w) =
      Complex.I * (if j = b then 1 else 0) := by
    rw [← Catlin.Cited.dAtCLM_apply, map_smul, Catlin.Cited.dAtCLM_apply, G.dAt_s_E j b w,
      smul_eq_mul]
  rw [hd]
  split_ifs <;> simp

/-- [df78:aux:W3-frame] Dual pairing, pointwise basis, bracket tangency, complex tangent span, and surjective normal map for generic graph data. -/
theorem frame {N : ℕ} (G : GraphData N) :
    ((∀ (j b : Fin (N - 1)) (w : Cn N),
        dAt (cplx (G.s j)) w (G.E b w) = if j = b then 1 else 0) ∧
      (∀ (j : Fin (N - 1)) (w : Cn N), dAt (cplx (G.s j)) w (G.E0 w) = 0)) ∧
    (∀ w : Cn N,
      LinearIndependent ℂ (fun i : Option (Fin (N - 1)) => G.frameByOption i w) ∧
        Submodule.span ℂ (Set.range fun i : Option (Fin (N - 1)) => G.frameByOption i w) = ⊤) ∧
    (∀ B ∈ iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N)),
      (∀ (j : Fin (N - 1)) (w : Cn N), B.apply (cplx (G.s j)) w = 0) ∧
        (∀ w ∈ G.M, B.hol w ∈ Catlin.C84.realTangent G.M w)) ∧
    (∀ w ∈ G.M, Submodule.span ℂ (Catlin.C84.realTangent G.M w : Set (Cn N)) = ⊤) ∧
    (∀ w ∈ G.M,
      (∀ X ∈ Catlin.C84.realTangent G.M w, ∀ j : Fin (N - 1),
        (-Complex.I * dAt (cplx (G.s j)) w X).im = 0) ∧
      Function.Surjective
        (fun (X : Catlin.C84.realTangent G.M w) (j : Fin (N - 1)) =>
          (-Complex.I * dAt (cplx (G.s j)) w X.1).re)) := by
  have step1 :
      (∀ (j b : Fin (N - 1)) (w : Cn N),
        dAt (cplx (G.s j)) w (G.E b w) = if j = b then 1 else 0) ∧
      (∀ (j : Fin (N - 1)) (w : Cn N), dAt (cplx (G.s j)) w (G.E0 w) = 0) :=
    ⟨G.dAt_s_E, G.dAt_s_E0⟩
  have step2 :
      ∀ w : Cn N,
        LinearIndependent ℂ (fun i : Option (Fin (N - 1)) => G.frameByOption i w) ∧
          Submodule.span ℂ (Set.range fun i : Option (Fin (N - 1)) => G.frameByOption i w) = ⊤ := by
    intro w
    have hli : LinearIndependent ℂ (fun i : Option (Fin (N - 1)) => G.frameByOption i w) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g none • G.E0 w + ∑ b : Fin (N - 1), g (some b) • G.E b w = 0 := by
        simpa [Fintype.sum_option, GraphData.frameByOption] using hg
      have hsome : ∀ j : Fin (N - 1), g (some j) = 0 := by
        intro j
        have happ := congrArg (Catlin.Cited.dAtCLM (cplx (G.s j)) w) hsum
        simp only [map_add, map_smul, map_sum, map_zero, Catlin.Cited.dAtCLM_apply,
          step1.2 j w, step1.1 j, smul_eq_mul, mul_zero, zero_add,
          mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at happ
        exact happ
      have hnone_smul : g none • G.E0 w = 0 := by
        have hsum0 : ∑ b : Fin (N - 1), g (some b) • G.E b w = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [hsome b]
        simpa [hsum0] using hsum
      have hnone : g none = 0 := by
        have hcoord := congrArg (fun u : Cn N => u G.lastIdx) hnone_smul
        simpa [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, G.E0_coord_lastIdx w] using hcoord
      intro i
      cases i with
      | none => exact hnone
      | some j => exact hsome j
    refine ⟨hli, Submodule.eq_top_of_finrank_eq ?_⟩
    rw [finrank_span_eq_card hli, Fintype.card_option, Fintype.card_fin, finrank_euclideanSpace_fin]
    have h2 := G.two_le
    omega
  have step3 :
      ∀ B ∈ iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N)),
        (∀ (j : Fin (N - 1)) (w : Cn N), B.apply (cplx (G.s j)) w = 0) ∧
          (∀ w ∈ G.M, B.hol w ∈ Catlin.C84.realTangent G.M w) := by
    let S : Set (CVField N) := {reField G.E0, imField G.E0}
    have hE0_apply : ∀ (j : Fin (N - 1)) (w : Cn N), G.E0.apply (cplx (G.s j)) w = 0 := by
      intro j w
      rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir, step1.2 j w]
    have hE0_bar : ∀ (j : Fin (N - 1)) (w : Cn N), G.E0.applyBar (cplx (G.s j)) w = 0 := by
      intro j w
      have hconj_s : (fun y : Cn N => conj (cplx (G.s j) y)) = cplx (G.s j) := by
        funext y
        exact Complex.conj_ofReal (G.s j y)
      have hc := VField.conj_apply G.E0 (cplx (G.s j)) w
      rw [hconj_s, hE0_apply j w, map_zero] at hc
      exact hc.symm
    have hbase : ∀ Y ∈ S,
        Y.SmoothOn Set.univ ∧ IsRealField Y ∧
          ∀ (j : Fin (N - 1)) (w : Cn N), Y.apply (cplx (G.s j)) w = 0 := by
      intro Y hY
      rcases hY with rfl | rfl
      · refine ⟨smoothOn_reField G.contDiffOn_E0, isRealField_reField G.E0, fun j w => ?_⟩
        rw [reField_apply, hE0_apply j w, hE0_bar j w]
        ring
      · refine ⟨smoothOn_imField G.contDiffOn_E0, isRealField_imField G.E0, fun j w => ?_⟩
        rw [imField_apply, hE0_apply j w, hE0_bar j w]
        ring
    have hind : ∀ B ∈ iteratedBrackets S,
        B.SmoothOn Set.univ ∧ IsRealField B ∧
          ∀ (j : Fin (N - 1)) (w : Cn N), B.apply (cplx (G.s j)) w = 0 := by
      refine iteratedBrackets_ind hbase ?_
      intro X hX B _ ⟨hB_sm, hB_real, hB_van⟩
      obtain ⟨hX_sm, hX_real, hX_van⟩ := hbase X hX
      refine ⟨bracket_smoothOn isOpen_univ hX_sm hB_sm, hX_real.bracket hB_real, fun j w => ?_⟩
      have hf2 : ContDiffAt ℝ 2 (cplx (G.s j)) w :=
        (Complex.ofRealCLM.contDiff.comp (G.contDiff_s (k := 2) j)).contDiffAt
      rw [CVField.bracket_apply_eq isOpen_univ hX_sm hB_sm (Set.mem_univ w) hf2]
      have hB0 : B.apply (cplx (G.s j)) = 0 := funext (hB_van j)
      have hX0 : X.apply (cplx (G.s j)) = 0 := funext (hX_van j)
      rw [hB0, hX0, cvfield_apply_zero, cvfield_apply_zero, sub_self]
    intro B hB
    obtain ⟨_, hB_real, hB_van⟩ := hind B hB
    refine ⟨hB_van, fun w hw => ?_⟩
    rw [G.mem_realTangent_M_iff hw]
    intro j
    have happ := (hB_real.isRealOn Set.univ).apply_cplx (Set.mem_univ w) (G.s j)
    rw [hB_van j w] at happ
    exact Complex.ofReal_eq_zero.mp happ.symm
  have step4 :
      ∀ w ∈ G.M, Submodule.span ℂ (Catlin.C84.realTangent G.M w : Set (Cn N)) = ⊤ := by
    intro w hw
    rw [eq_top_iff, ← (step2 w).2, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    cases i with
    | none =>
        exact Submodule.subset_span (E0_mem_realTangent G hw)
    | some b =>
        have hIE : Complex.I • G.E b w ∈
            Submodule.span ℂ (Catlin.C84.realTangent G.M w : Set (Cn N)) :=
          Submodule.subset_span (I_smul_E_mem_realTangent G hw b)
        have hsmul : (-Complex.I) • (Complex.I • G.E b w) = G.E b w := by
          rw [smul_smul]
          have hII : -Complex.I * Complex.I = 1 := by simp
          rw [hII, one_smul]
        change G.E b w ∈ Submodule.span ℂ (Catlin.C84.realTangent G.M w : Set (Cn N))
        rw [← hsmul]
        exact Submodule.smul_mem _ (-Complex.I) hIE
  have step5 :
      ∀ w ∈ G.M,
        (∀ X ∈ Catlin.C84.realTangent G.M w, ∀ j : Fin (N - 1),
          (-Complex.I * dAt (cplx (G.s j)) w X).im = 0) ∧
        Function.Surjective
          (fun (X : Catlin.C84.realTangent G.M w) (j : Fin (N - 1)) =>
            (-Complex.I * dAt (cplx (G.s j)) w X.1).re) := by
    intro w hw
    refine ⟨fun X hX j => ?_, fun ζ => ?_⟩
    · have hf0 : fderiv ℝ (G.s j) w X = 0 := (G.mem_realTangent_M_iff hw X).mp hX j
      rw [Catlin.C84.fderiv_eq_two_re_dAt] at hf0
      have hre : (dAt (cplx (G.s j)) w X).re = 0 := by linarith
      simp [Complex.mul_im, hre]
    · let Xvec : Cn N := ∑ b : Fin (N - 1), ζ b • (Complex.I • G.E b w)
      have hXmem : Xvec ∈ Catlin.C84.realTangent G.M w :=
        Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ (ζ b) (I_smul_E_mem_realTangent G hw b)
      refine ⟨⟨Xvec, hXmem⟩, ?_⟩
      funext j
      have hXeq : Xvec = ∑ b : Fin (N - 1), ((ζ b : ℂ) * Complex.I) • G.E b w := by
        refine Finset.sum_congr rfl fun b _ => ?_
        ext k
        simp [Complex.real_smul, mul_assoc]
      have hd : dAt (cplx (G.s j)) w Xvec = (ζ j : ℂ) * Complex.I := by
        rw [hXeq, ← Catlin.Cited.dAtCLM_apply, map_sum]
        simp only [map_smul, Catlin.Cited.dAtCLM_apply, step1.1 j, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hval : -Complex.I * dAt (cplx (G.s j)) w Xvec = (ζ j : ℂ) := by
        rw [hd]
        calc
          -Complex.I * ((ζ j : ℂ) * Complex.I) = (-(Complex.I * Complex.I)) * (ζ j : ℂ) := by ring
          _ = (ζ j : ℂ) := by simp
      simp [hval]
  exact ⟨step1, step2, step3, step4, step5⟩

end Catlin.DF78
