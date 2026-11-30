import Catlin.DF78.W3b.GraphData
import Catlin.DF78.W3b.Frame
import Catlin.DF78.W3b.Prop2
import Catlin.DF78.W3b.ConvexHomog
import Catlin.DF78.W3b.EpsLemma
import Catlin.DF78.W3b.NormalBracket
import Catlin.Cited.TangentDerivative
import Catlin.Cited.PolyOpenZero
import Catlin.Cited.WirtingerChainRule

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder
open Catlin

namespace Catlin.DF78

/-! ### Private helper lemmas for `prop4` -/

private noncomputable def prop4P {N : ℕ} (S_k : Finset (Fin (N - 1) → ℕ))
    (c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ)
    (t : Fin (N + 1) → ℝ) (v : Fin (N - 1) → ℝ) : ℝ :=
  ∑ α ∈ S_k, MvPolynomial.eval t (c α) * ∏ j : Fin (N - 1), v j ^ α j

private def prop4K {N : ℕ} (S_k : Finset (Fin (N - 1) → ℕ))
    (c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ)
    (t : Fin (N + 1) → ℝ) : Set (Fin (N - 1) → ℝ) :=
  {ξ | prop4P S_k c t ξ = 0}

private noncomputable def prop4Nu {N : ℕ} (G : GraphData N)
    (X : CVField N) (j : Fin (N - 1)) (w : Cn N) : ℝ :=
  (-Complex.I * dAt (cplx (G.s j)) w (X.hol w)).re

private theorem bracket_smoothOn_univ {N : ℕ} {X Y : CVField N}
    (hX : X.SmoothOn Set.univ) (hY : Y.SmoothOn Set.univ) :
    (X.bracket Y).SmoothOn Set.univ := by
  have hXc : X.conjugate.SmoothOn Set.univ := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn Set.univ := ⟨hY.2, hY.1⟩
  constructor
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hX.apply_contDiffOn isOpen_univ ((VField.contDiffOn_iff_coeff Y.hol Set.univ).mp hY.1 k)).sub
      (hY.apply_contDiffOn isOpen_univ ((VField.contDiffOn_iff_coeff X.hol Set.univ).mp hX.1 k))
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hXc.apply_contDiffOn isOpen_univ ((VField.contDiffOn_iff_coeff Y.bar Set.univ).mp hY.2 k)).sub
      (hYc.apply_contDiffOn isOpen_univ ((VField.contDiffOn_iff_coeff X.bar Set.univ).mp hX.2 k))

private theorem iteratedBrackets_E0_smooth_real {N : ℕ} (G : GraphData N) :
    ∀ B ∈ iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N)),
      B.SmoothOn Set.univ ∧ IsRealField B := by
  let S : Set (CVField N) := {reField G.E0, imField G.E0}
  have hbase : ∀ Y ∈ S, Y.SmoothOn Set.univ ∧ IsRealField Y := by
    intro Y hY
    rcases hY with rfl | rfl
    · exact ⟨smoothOn_reField G.contDiffOn_E0, isRealField_reField G.E0⟩
    · exact ⟨smoothOn_imField G.contDiffOn_E0, isRealField_imField G.E0⟩
  refine iteratedBrackets_ind hbase ?_
  intro X hX B _ ⟨hB_sm, hB_real⟩
  obtain ⟨hX_sm, hX_real⟩ := hbase X hX
  exact ⟨bracket_smoothOn_univ hX_sm hB_sm, hX_real.bracket hB_real⟩

private theorem E0_mem_crTangent {N : ℕ} (G : GraphData N) {w : Cn N} (hw : w ∈ G.M) :
    G.E0 w ∈ Catlin.C84.crTangent G.M w := by
  have hframe := (frame G).2.2.1
  have hre : (reField G.E0).hol w ∈ Catlin.C84.realTangent G.M w :=
    (hframe (reField G.E0) (mem_iteratedBrackets_of_mem (Set.mem_insert _ _))).2 w hw
  have him : (imField G.E0).hol w ∈ Catlin.C84.realTangent G.M w :=
    (hframe (imField G.E0) (mem_iteratedBrackets_of_mem (Set.mem_insert_of_mem _ rfl))).2 w hw
  have h1 : G.E0 w = (2 : ℝ) • (reField G.E0).hol w := by
    simp [reField_hol, smul_smul]
  have h2 : Complex.I • G.E0 w = (-2 : ℝ) • (imField G.E0).hol w := by
    apply Cn.ext
    intro k
    simp only [imField_hol, Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    calc
      Complex.I * G.E0 w k
          = -((1 : ℂ) / Complex.I) * G.E0 w k := by
            congr 1
            rw [eq_neg_iff_add_eq_zero]
            field_simp [hI]
            simp
      _ = ((-2 : ℝ) : ℂ) * ((1 : ℂ) / (2 * Complex.I) * G.E0 w k) := by
            push_cast
            ring
  refine ⟨?_, ?_⟩
  · rw [h1]; exact Submodule.smul_mem _ _ hre
  · rw [h2]; exact Submodule.smul_mem _ _ him

private theorem hasFDerivAt_finset_prod_univ {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {g : ι → E → ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun y => ∏ i ∈ s, g i y)
      (∑ i ∈ s, (∏ l ∈ s.erase i, g l x) • g' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hasFDerivAt_const (1 : ℝ) x : HasFDerivAt (fun _ : E => (1 : ℝ)) 0 x)
  | insert a s ha ih =>
    have ha_diff : HasFDerivAt (g a) (g' a) x := hg a (Finset.mem_insert_self a s)
    have hs_diff : HasFDerivAt (fun y => ∏ i ∈ s, g i y)
        (∑ i ∈ s, (∏ l ∈ s.erase i, g l x) • g' i) x :=
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hmul := ha_diff.mul hs_diff
    have hfn : (g a * fun y => ∏ i ∈ s, g i y) = fun y => ∏ i ∈ insert a s, g i y := by
      funext y; simp [Finset.prod_insert ha]
    rw [hfn] at hmul
    have hderiv :
        (∑ i ∈ insert a s, (∏ l ∈ (insert a s).erase i, g l x) • g' i) =
          g a x • (∑ i ∈ s, (∏ l ∈ s.erase i, g l x) • g' i) + (∏ i ∈ s, g i x) • g' a := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, add_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have ha' : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      have herase : (insert a s).erase i = insert a (s.erase i) := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hyi, rfl | hys⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyi, hys⟩
        · rintro (rfl | ⟨hyi, hys⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hyi, Or.inr hys⟩
      rw [herase, Finset.prod_insert ha', smul_smul, mul_comm (g a x)]
    rw [hderiv]
    exact hmul

private theorem hasFDerivAt_finset_prod_pow {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin d → E → ℝ} {f' : Fin d → E →L[ℝ] ℝ} {x : E}
    (hf : ∀ j : Fin d, HasFDerivAt (f j) (f' j) x) (α : Fin d → ℕ) :
    HasFDerivAt (fun y => ∏ j : Fin d, f j y ^ α j)
      (∑ j : Fin d, ((α j : ℝ) * f j x ^ (α j - 1) *
        ∏ l ∈ Finset.univ.erase j, f l x ^ α l) • f' j) x := by
  have hg : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun y => f j y ^ α j) (((α j : ℝ) * f j x ^ (α j - 1)) • f' j) x := by
    intro j _
    simpa [smul_smul] using (hf j).pow (α j)
  convert hasFDerivAt_finset_prod_univ Finset.univ hg using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_comm (∏ l ∈ Finset.univ.erase j, f l x ^ α l)]

private theorem contDiff_mvPoly_eval {m : ℕ} {k : WithTop ℕ∞} (p : MvPolynomial (Fin m) ℝ) :
    ContDiff ℝ k (fun t : Fin m → ℝ => MvPolynomial.eval t p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add p q hp hq =>
    have : (fun t : Fin m → ℝ => MvPolynomial.eval t (p + q)) =
        fun t => MvPolynomial.eval t p + MvPolynomial.eval t q := by
      funext t; simp
    rw [this]; exact hp.add hq
  | mul_X p l hp =>
    have : (fun t : Fin m → ℝ => MvPolynomial.eval t (p * MvPolynomial.X l)) =
        fun t => MvPolynomial.eval t p * t l := by
      funext t; simp
    rw [this]; exact hp.mul (contDiff_apply ℝ ℝ l)

private theorem dAt_cplx_const {N : ℕ} (c : ℝ) (w A : Cn N) :
    dAt (cplx fun _ : Cn N => c) w A = 0 := by
  simp [dAt_def, dz, dzDir]

private theorem leviAt_cplx_const {N : ℕ} (c : ℝ) (w A B : Cn N) :
    leviAt (cplx fun _ : Cn N => c) w A B = 0 := by
  have hdzbar : ∀ k : Fin N, dzbar k (cplx fun _ : Cn N => c) = 0 := by
    intro k; funext y; simp [dzbar, dzbarDir]
  simp [leviAt_def, hdzbar, dz, dzDir]

private theorem dAt_cplx_pow {N : ℕ} {u : Cn N → ℝ} {w : Cn N}
    (hu : DifferentiableAt ℝ u w) (m : ℕ) (A : Cn N) :
    dAt (cplx fun y => u y ^ m) w A = (m : ℂ) * (u w : ℂ) ^ (m - 1) * dAt (cplx u) w A := by
  induction m with
  | zero =>
    simpa using dAt_cplx_const (1 : ℝ) w A
  | succ m ih =>
    have hfn : cplx (fun y => u y ^ (m + 1)) = cplx u * cplx (fun y => u y ^ m) := by
      funext y; simp [cplx, pow_succ']
    have hu1 : DifferentiableAt ℝ (cplx u) w :=
      Complex.ofRealCLM.differentiableAt.comp w hu
    have hu2 : DifferentiableAt ℝ (cplx fun y => u y ^ m) w :=
      Complex.ofRealCLM.differentiableAt.comp w (hu.pow m)
    rw [hfn, dAt_mul hu1 hu2 A]
    simp only [cplx_apply]
    rw [ih]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ']
      push_cast
      ring

private theorem leviAt_cplx_pow {N : ℕ} {u : Cn N → ℝ} {w : Cn N}
    (hu : ContDiffAt ℝ 2 u w) (m : ℕ) (A B : Cn N) :
    leviAt (cplx fun y => u y ^ m) w A B =
      (m : ℂ) * (u w : ℂ) ^ (m - 1) * leviAt (cplx u) w A B +
        (m * (m - 1) : ℂ) * (u w : ℂ) ^ (m - 2) *
          dAt (cplx u) w A * conj (dAt (cplx u) w B) := by
  induction m with
  | zero =>
    simpa using leviAt_cplx_const (1 : ℝ) w A B
  | succ m ih =>
    have hfn : (fun y => u y ^ (m + 1)) = fun y => u y * u y ^ m := by
      funext y; rw [pow_succ']
    have hu_pow : ContDiffAt ℝ 2 (fun y => u y ^ m) w := hu.pow m
    have hu_diff : DifferentiableAt ℝ u w := hu.differentiableAt (by simp)
    rw [hfn, leviAt_cplx_mul hu hu_pow A B, ih,
      dAt_cplx_pow hu_diff m A, dAt_cplx_pow hu_diff m B]
    simp only [map_mul, Complex.conj_natCast, map_pow, Complex.conj_ofReal]
    rcases m with _ | _ | n
    · simp
    · simp; ring
    · simp only [Nat.add_sub_cancel, pow_succ']
      push_cast
      ring

private theorem differentiableAt_finset_prod {E ι 𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (s : Finset ι) {f : ι → E → 𝕜} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    DifferentiableAt 𝕜 (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have hfn : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; rw [Finset.prod_insert ha]
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem dAt_cplx_finset_prod {N : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {g : ι → Cn N → ℝ} {w : Cn N}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) w) (A : Cn N) :
    dAt (cplx fun y => ∏ i ∈ s, g i y) w A =
      ∑ i ∈ s, (∏ l ∈ s.erase i, (g l w : ℂ)) * dAt (cplx (g i)) w A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using dAt_cplx_const (1 : ℝ) w A
  | insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (g a) w := hg a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun y => ∏ i ∈ s, g i y) w :=
      differentiableAt_finset_prod s fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfn : cplx (fun y => ∏ i ∈ insert a s, g i y) =
        cplx (g a) * cplx (fun y => ∏ i ∈ s, g i y) := by
      funext y; simp [cplx, Finset.prod_insert ha]
    have ha_c : DifferentiableAt ℝ (cplx (g a)) w :=
      Complex.ofRealCLM.differentiableAt.comp w ha_diff
    have hs_c : DifferentiableAt ℝ (cplx fun y => ∏ i ∈ s, g i y) w :=
      Complex.ofRealCLM.differentiableAt.comp w hs_diff
    rw [hfn, dAt_mul ha_c hs_c A]
    simp only [cplx_apply]
    rw [ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]
    have hsum_s :
        ∑ i ∈ s, (∏ l ∈ (insert a s).erase i, (g l w : ℂ)) * dAt (cplx (g i)) w A =
          (g a w : ℂ) * ∑ i ∈ s, (∏ l ∈ s.erase i, (g l w : ℂ)) * dAt (cplx (g i)) w A := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have ha' : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      have herase : (insert a s).erase i = insert a (s.erase i) := by
        ext y; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hy1, hy2⟩ => hy2.imp id fun hy => ⟨hy1, hy⟩,
          fun h => h.elim (fun ha_y => ⟨ha_y ▸ hne, Or.inl ha_y⟩) fun ⟨hy1, hy2⟩ => ⟨hy1, Or.inr hy2⟩⟩
      rw [herase, Finset.prod_insert ha']
      ring
    rw [Finset.sum_insert ha, Finset.erase_insert ha, hsum_s]
    simp only [Complex.ofReal_prod]
    ring

private theorem leviAt_cplx_finset_prod {N : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {g : ι → Cn N → ℝ} {w : Cn N}
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) w) (A B : Cn N) :
    leviAt (cplx fun y => ∏ i ∈ s, g i y) w A B =
      (∑ i ∈ s, (∏ l ∈ s.erase i, (g l w : ℂ)) * leviAt (cplx (g i)) w A B) +
      (∑ i ∈ s, ∑ l ∈ s.erase i, (∏ m ∈ (s.erase i).erase l, (g m w : ℂ)) *
        dAt (cplx (g i)) w A * conj (dAt (cplx (g l)) w B)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using leviAt_cplx_const (1 : ℝ) w A B
  | insert a s ha ih =>
    have ha_cd : ContDiffAt ℝ 2 (g a) w := hg a (Finset.mem_insert_self a s)
    have hs_cd : ContDiffAt ℝ 2 (fun y => ∏ i ∈ s, g i y) w :=
      contDiffAt_prod fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have ha_diff : DifferentiableAt ℝ (g a) w := ha_cd.differentiableAt (by simp)
    have hs_diff : ∀ i ∈ s, DifferentiableAt ℝ (g i) w :=
      fun i hi => (hg i (Finset.mem_insert_of_mem hi)).differentiableAt (by simp)
    have hfn : (fun y => ∏ i ∈ insert a s, g i y) = fun y => g a y * ∏ i ∈ s, g i y := by
      funext y; rw [Finset.prod_insert ha]
    rw [hfn, leviAt_cplx_mul ha_cd hs_cd A B,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi),
      dAt_cplx_finset_prod s hs_diff A, dAt_cplx_finset_prod s hs_diff B]
    simp only [map_sum, map_mul, map_prod, Complex.conj_ofReal]
    have hterm1 :
        (∑ i ∈ insert a s, (∏ l ∈ (insert a s).erase i, (g l w : ℂ)) * leviAt (cplx (g i)) w A B) =
          (∏ i ∈ s, (g i w : ℂ)) * leviAt (cplx (g a)) w A B +
            (g a w : ℂ) * ∑ i ∈ s, (∏ l ∈ s.erase i, (g l w : ℂ)) * leviAt (cplx (g i)) w A B := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi => ?_)
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have ha' : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      have herase : (insert a s).erase i = insert a (s.erase i) := by
        ext y; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hy1, hy2⟩ => hy2.imp id fun hy => ⟨hy1, hy⟩,
          fun h => h.elim (fun ha_y => ⟨ha_y ▸ hne, Or.inl ha_y⟩) fun ⟨hy1, hy2⟩ => ⟨hy1, Or.inr hy2⟩⟩
      rw [herase, Finset.prod_insert ha']
      ring
    have hterm2 :
        (∑ i ∈ insert a s, ∑ l ∈ (insert a s).erase i,
          (∏ m ∈ ((insert a s).erase i).erase l, (g m w : ℂ)) *
            dAt (cplx (g i)) w A * conj (dAt (cplx (g l)) w B)) =
          (g a w : ℂ) *
            (∑ i ∈ s, ∑ l ∈ s.erase i,
              (∏ m ∈ (s.erase i).erase l, (g m w : ℂ)) *
                dAt (cplx (g i)) w A * conj (dAt (cplx (g l)) w B)) +
          dAt (cplx (g a)) w A *
            (∑ l ∈ s, (∏ m ∈ s.erase l, (g m w : ℂ)) * conj (dAt (cplx (g l)) w B)) +
          conj (dAt (cplx (g a)) w B) *
            (∑ i ∈ s, (∏ m ∈ s.erase i, (g m w : ℂ)) * dAt (cplx (g i)) w A) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have hsplit : ∀ i ∈ s,
          (∑ l ∈ (insert a s).erase i,
            (∏ m ∈ ((insert a s).erase i).erase l, (g m w : ℂ)) *
              dAt (cplx (g i)) w A * conj (dAt (cplx (g l)) w B)) =
            ((∏ m ∈ s.erase i, (g m w : ℂ)) * dAt (cplx (g i)) w A * conj (dAt (cplx (g a)) w B)) +
            (g a w : ℂ) * ∑ l ∈ s.erase i,
              (∏ m ∈ (s.erase i).erase l, (g m w : ℂ)) *
                dAt (cplx (g i)) w A * conj (dAt (cplx (g l)) w B) := by
        intro i hi
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        have ha' : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
        have herase : (insert a s).erase i = insert a (s.erase i) := by
          ext y; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hy1, hy2⟩ => hy2.imp id fun hy => ⟨hy1, hy⟩,
            fun h => h.elim (fun ha_y => ⟨ha_y ▸ hne, Or.inl ha_y⟩) fun ⟨hy1, hy2⟩ => ⟨hy1, Or.inr hy2⟩⟩
        rw [herase, Finset.sum_insert ha', Finset.erase_insert ha', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        have hne_al : a ≠ l := fun h => ha' (h ▸ hl)
        have ha'' : a ∉ (s.erase i).erase l := fun h => ha' (Finset.mem_of_mem_erase h)
        have herase2 : (insert a (s.erase i)).erase l = insert a ((s.erase i).erase l) := by
          ext y; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hy1, hy2⟩ => hy2.imp id fun hy => ⟨hy1, hy⟩,
            fun h => h.elim (fun ha_y => ⟨ha_y ▸ hne_al, Or.inl ha_y⟩) fun ⟨hy1, hy2⟩ => ⟨hy1, Or.inr hy2⟩⟩
        rw [herase2, Finset.prod_insert ha'']
        ring
      have hA :
          (∑ l ∈ s, (∏ m ∈ s.erase l, (g m w : ℂ)) * dAt (cplx (g a)) w A *
            conj (dAt (cplx (g l)) w B)) =
          dAt (cplx (g a)) w A * ∑ l ∈ s, (∏ m ∈ s.erase l, (g m w : ℂ)) *
            conj (dAt (cplx (g l)) w B) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      have hB :
          (∑ i ∈ s, (∏ m ∈ s.erase i, (g m w : ℂ)) * dAt (cplx (g i)) w A *
            conj (dAt (cplx (g a)) w B)) =
          conj (dAt (cplx (g a)) w B) * ∑ i ∈ s, (∏ m ∈ s.erase i, (g m w : ℂ)) *
            dAt (cplx (g i)) w A := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB]
      ring
    rw [hterm1, hterm2]
    simp only [Complex.ofReal_prod]
    ring

private theorem leviAt_add_left {N : ℕ} (f : Cn N → ℂ) (w ξ₁ ξ₂ η : Cn N) :
    leviAt f w (ξ₁ + ξ₂) η = leviAt f w ξ₁ η + leviAt f w ξ₂ η := by
  simp only [leviAt_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem leviAt_smul_left {N : ℕ} (f : Cn N → ℂ) (w : Cn N) (α : ℂ) (ξ η : Cn N) :
    leviAt f w (α • ξ) η = α * leviAt f w ξ η := by
  simp only [leviAt_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem leviAt_finset_sum_left {N : ℕ} {ι : Type*} (f : Cn N → ℂ) (w : Cn N)
    (s : Finset ι) (ξ : ι → Cn N) (η : Cn N) :
    leviAt f w (∑ i ∈ s, ξ i) η = ∑ i ∈ s, leviAt f w (ξ i) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leviAt_def]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, leviAt_add_left, ih]

private theorem leviAt_add_right {N : ℕ} (f : Cn N → ℂ) (w ξ η₁ η₂ : Cn N) :
    leviAt f w ξ (η₁ + η₂) = leviAt f w ξ η₁ + leviAt f w ξ η₂ := by
  simp only [leviAt_def, PiLp.add_apply, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem leviAt_smul_right {N : ℕ} (f : Cn N → ℂ) (w ξ : Cn N) (α : ℂ) (η : Cn N) :
    leviAt f w ξ (α • η) = conj α * leviAt f w ξ η := by
  simp only [leviAt_def, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem leviAt_finset_sum_right {N : ℕ} {ι : Type*} (f : Cn N → ℂ) (w ξ : Cn N)
    (s : Finset ι) (η : ι → Cn N) :
    leviAt f w ξ (∑ i ∈ s, η i) = ∑ i ∈ s, leviAt f w ξ (η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leviAt_def]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, leviAt_add_right, ih]

private theorem leviAt_conj_symm {N : ℕ} {r : Cn N → ℝ} {w : Cn N}
    (hr : ContDiffAt ℝ 2 r w) (A B : Cn N) :
    leviAt (cplx r) w B A = conj (leviAt (cplx r) w A B) := by
  have hH := complexHessian_isHermitian hr
  simp only [leviAt_def, map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hjk : conj (dz k (dzbar j (cplx r)) w) = dz j (dzbar k (cplx r)) w := by
    simpa [Matrix.conjTranspose_apply, RCLike.star_def, complexHessian_apply] using
      congrFun (congrFun hH j) k
  have hjk' := congrArg (starRingEnd ℂ) hjk
  simp only [Complex.conj_conj] at hjk'
  rw [hjk']
  ring

private theorem leviAt_cplx_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Cn N → ℝ) {w : Cn N} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) w) (A B : Cn N) :
    leviAt (cplx fun y => ∑ i ∈ s, f i y) w A B = ∑ i ∈ s, leviAt (cplx (f i)) w A B := by
  have hc : ∀ i ∈ s, ContDiffAt ℝ 2 (cplx (f i)) w :=
    fun i hi => Complex.ofRealCLM.contDiff.comp_contDiffAt w (hf i hi)
  have hdz : ∀ j k : Fin N,
      dz j (dzbar k (cplx fun y => ∑ i ∈ s, f i y)) w =
        ∑ i ∈ s, dz j (dzbar k (cplx (f i))) w := by
    intro j k
    have hev : dzbar k (cplx fun y => ∑ i ∈ s, f i y) =ᶠ[nhds w]
        fun y => ∑ i ∈ s, dzbar k (cplx (f i)) y := by
      have hall : ∀ᶠ y in nhds w, ∀ i ∈ s, DifferentiableAt ℝ (cplx (f i)) y := by
        rw [Filter.eventually_all_finset]
        intro i hi
        exact ((hc i hi).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
      filter_upwards [hall] with y hy
      have hfn : cplx (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, cplx (f i) z := by
        funext z; simp [cplx]
      rw [hfn]
      exact dzbar_finset_sum s hy k
    rw [dz_congr_of_eventuallyEq hev j]
    refine dz_finset_sum s (fun i hi => ?_) j
    exact differentiableAt_dzbar_of_contDiffAt_two (hc i hi) k
  simp only [leviAt_def, hdz, Finset.sum_mul]
  calc
    ∑ j : Fin N, ∑ k : Fin N,
        ∑ i ∈ s, dz j (dzbar k (cplx (f i))) w * A j * conj (B k)
      = ∑ j : Fin N, ∑ i ∈ s, ∑ k : Fin N,
          dz j (dzbar k (cplx (f i))) w * A j * conj (B k) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ j : Fin N, ∑ k : Fin N,
          dz j (dzbar k (cplx (f i))) w * A j * conj (B k) := Finset.sum_comm

private theorem vfield_apply_finset_sum {N : ℕ} {ι : Type*} (L : VField N) (s : Finset ι)
    (F : ι → Cn N → ℂ) {w : Cn N} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) w) :
    L.apply (fun y => ∑ i ∈ s, F i y) w = ∑ i ∈ s, L.apply (F i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.apply_const 0 w
  | insert a s ha ih =>
    have ha' : DifferentiableAt ℝ (F a) w := hF a (Finset.mem_insert_self a s)
    have hs' : DifferentiableAt ℝ (fun y => ∑ i ∈ s, F i y) w :=
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hfn : (fun y => ∑ i ∈ insert a s, F i y) = F a + fun y => ∑ i ∈ s, F i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [hfn, L.apply_add ha' hs', ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private theorem contDiff_dAt_cplx {N : ℕ} {f : Cn N → ℝ} {A : VField N}
    (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun w => dAt (cplx f) w (A w)) := by
  have hfn : (fun w => dAt (cplx f) w (A w)) =
      fun w => ∑ k : Fin N, dz k (cplx f) w * A w k := by
    funext w; rfl
  rw [hfn]
  refine ContDiff.sum fun k _ => ?_
  have hdz : ContDiff ℝ ∞ (dz k (cplx f)) :=
    contDiffOn_univ.mp (hf.contDiffOn.cplx.dz isOpen_univ k)
  have hAk : ContDiff ℝ ∞ (fun w => A w k) :=
    (contDiff_piLp (𝕜 := ℝ) 2).mp hA k
  exact hdz.mul hAk

private theorem contDiff_leviAt_cplx {N : ℕ} {f : Cn N → ℝ} {A B : VField N}
    (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun w => leviAt (cplx f) w (A w) (B w)) := by
  have hfn : (fun w => leviAt (cplx f) w (A w) (B w)) =
      fun w => ∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx f)) w * A w j * conj (B w k) := by
    funext w; rfl
  rw [hfn]
  refine ContDiff.sum fun j _ => ContDiff.sum fun k _ => ?_
  have hdzbar : ContDiff ℝ ∞ (dzbar k (cplx f)) :=
    contDiffOn_univ.mp (hf.contDiffOn.cplx.dzbar isOpen_univ k)
  have hdz : ContDiff ℝ ∞ (dz j (dzbar k (cplx f))) :=
    contDiffOn_univ.mp (hdzbar.contDiffOn.dz isOpen_univ j)
  have hAj : ContDiff ℝ ∞ (fun w => A w j) :=
    (contDiff_piLp (𝕜 := ℝ) 2).mp hA j
  have hBk : ContDiff ℝ ∞ (fun w => conj (B w k)) :=
    Complex.conjCLE.contDiff.comp ((contDiff_piLp (𝕜 := ℝ) 2).mp hB k)
  exact (hdz.mul hAj).mul hBk

private theorem contDiff_ray_bounded {N : ℕ} {f : Cn N → ℂ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → Cn N} (hγ : ContDiff ℝ 1 γ) :
    ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ‖f (γ ε)‖ ≤ M := by
  have hcont : ContinuousOn (fun s : ℝ => ‖f (γ s)‖) (Set.Icc 0 1) :=
    (hf.comp hγ).continuous.norm.continuousOn
  obtain ⟨c, _, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ hcont
  refine ⟨‖f (γ c)‖, norm_nonneg _, fun ε hε => hcmax ⟨hε.1.le, hε.2⟩⟩

private theorem contDiff_ray_lipschitz {N : ℕ} {f : Cn N → ℂ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → Cn N} (hγ : ContDiff ℝ 1 γ) :
    ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ‖f (γ ε) - f (γ 0)‖ ≤ M * ε := by
  let g : ℝ → ℂ := f ∘ γ
  have hg : ContDiff ℝ 1 g := hf.comp hγ
  have hcont : ContinuousOn (fun s : ℝ => ‖fderiv ℝ g s‖) (Set.Icc 0 1) :=
    (hg.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨c, _, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ hcont
  refine ⟨‖fderiv ℝ g c‖, norm_nonneg _, fun ε hε => ?_⟩
  have hbound := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun s _ => (hg.differentiable (by simp)).differentiableAt)
    (fun s hs => hcmax hs) (Set.left_mem_Icc.mpr zero_le_one) ⟨hε.1.le, hε.2⟩
  simpa [g, Real.norm_of_nonneg hε.1.le] using hbound

private theorem prod_smul_pow {ι : Type*} (s : Finset ι) (ε : ℝ) (v : ι → ℝ) (α : ι → ℕ) :
    (∏ j ∈ s, (ε * v j) ^ α j) = ε ^ (∑ j ∈ s, α j) * ∏ j ∈ s, v j ^ α j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      mul_pow, pow_add]
    ring

private theorem fderiv_mono_single {d : ℕ} (α : Fin d → ℕ) (v : Fin d → ℝ) (b : Fin d) :
    fderiv ℝ (fun u : Fin d → ℝ => ∏ j : Fin d, u j ^ α j) v (Pi.single b (1 : ℝ)) =
      (α b : ℝ) * v b ^ (α b - 1) * ∏ l ∈ Finset.univ.erase b, v l ^ α l := by
  have hf : ∀ j : Fin d,
      HasFDerivAt (fun u : Fin d → ℝ => u j)
        (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ) v := fun j =>
    (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt
  rw [(hasFDerivAt_finset_prod_pow hf α).fderiv, sum_apply]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hjb; simp [hjb]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ b))

private theorem fderiv_fderiv_mono_single {d : ℕ} (α : Fin d → ℕ) (v : Fin d → ℝ) (a b : Fin d) :
    fderiv ℝ (fun u : Fin d → ℝ =>
        fderiv ℝ (fun y : Fin d → ℝ => ∏ j : Fin d, y j ^ α j) u (Pi.single b (1 : ℝ)))
      v (Pi.single a (1 : ℝ)) =
      if a = b then
        (α b * (α b - 1) : ℝ) * v b ^ (α b - 2) *
          ∏ l ∈ Finset.univ.erase b, v l ^ α l
      else
        (α a * α b : ℝ) * v a ^ (α a - 1) * v b ^ (α b - 1) *
          ∏ m ∈ (Finset.univ.erase a).erase b, v m ^ α m := by
  let α' : Fin d → ℕ := Function.update α b (α b - 1)
  have hfn : (fun u : Fin d → ℝ =>
      fderiv ℝ (fun y : Fin d → ℝ => ∏ j : Fin d, y j ^ α j) u (Pi.single b (1 : ℝ))) =
      fun u => (α b : ℝ) * ∏ j : Fin d, u j ^ α' j := by
    funext u
    rw [fderiv_mono_single α u b]
    have hprod : ∏ j : Fin d, u j ^ α' j =
        u b ^ (α b - 1) * ∏ l ∈ Finset.univ.erase b, u l ^ α l := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => u j ^ α' j) (Finset.mem_univ b)]
      congr 1
      · simp [α']
      · refine Finset.prod_congr rfl fun l hl => ?_
        have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
        simp [α', Function.update_of_ne hlb]
    rw [hprod]
    ring
  rw [hfn]
  have hf_prod : DifferentiableAt ℝ (fun u : Fin d → ℝ => ∏ j : Fin d, u j ^ α' j) v :=
    differentiableAt_finset_prod Finset.univ fun j _ => (differentiableAt_apply j v).pow (α' j)
  rw [fderiv_const_mul hf_prod, smul_apply, smul_eq_mul, fderiv_mono_single α' v a]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have ha' : α' a = α a - 1 := by simp [α']
    have hprod : ∏ l ∈ Finset.univ.erase a, v l ^ α' l =
        ∏ l ∈ Finset.univ.erase a, v l ^ α l :=
      Finset.prod_congr rfl fun l hl => by
        simp [α', Function.update_of_ne (Finset.mem_erase.mp hl).1]
    rw [ha', hprod]
    rcases h : α a with _ | _ | k
    · simp
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring
  · simp only [hab, ↓reduceIte]
    have ha' : α' a = α a := by simp [α', Function.update_of_ne hab]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
    have hprod : ∏ l ∈ Finset.univ.erase a, v l ^ α' l =
        v b ^ (α b - 1) * ∏ m ∈ (Finset.univ.erase a).erase b, v m ^ α m := by
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) (fun l => v l ^ α' l) hb_mem]
      congr 1
      · simp [α']
      · refine Finset.prod_congr rfl fun m hm => ?_
        have hmb : m ≠ b := (Finset.mem_erase.mp hm).1
        simp [α', Function.update_of_ne hmb]
    rw [ha', hprod]
    ring

private theorem fderiv2_mono_single_symm {d : ℕ} (α : Fin d → ℕ) (v : Fin d → ℝ) (a b : Fin d) :
    fderiv ℝ (fun u : Fin d → ℝ =>
      fderiv ℝ (fun y : Fin d → ℝ => ∏ j : Fin d, y j ^ α j) u (Pi.single b (1 : ℝ))) v
      (Pi.single a (1 : ℝ)) =
    fderiv ℝ (fun u : Fin d → ℝ =>
      fderiv ℝ (fun y : Fin d → ℝ => ∏ j : Fin d, y j ^ α j) u (Pi.single a (1 : ℝ))) v
      (Pi.single b (1 : ℝ)) := by
  rw [fderiv_fderiv_mono_single α v a b, fderiv_fderiv_mono_single α v b a]
  by_cases hab : a = b
  · subst hab; rfl
  · have herase : (Finset.univ.erase a).erase b = (Finset.univ.erase b).erase a := by
      ext x; simp only [Finset.mem_erase]; tauto
    simp only [hab, Ne.symm hab, ↓reduceIte, herase]
    ring

private theorem fderiv_finset_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin d → ℝ) → ℝ) (v ξ : Fin d → ℝ)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) v) :
    fderiv ℝ (fun u => ∑ i ∈ s, F i u) v ξ = ∑ i ∈ s, fderiv ℝ (F i) v ξ := by
  have h : HasFDerivAt (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, fderiv ℝ (F i) v) v := by
    have hs := HasFDerivAt.sum fun i hi => (hF i hi).hasFDerivAt
    have hfn : (∑ i ∈ s, F i) = fun u => ∑ i ∈ s, F i u := by
      funext u; simp [Finset.sum_apply]
    rwa [hfn] at hs
  rw [h.fderiv, sum_apply]

private theorem bigO_pow_bound {p q : ℕ} (hpq : p ≤ q) {B : ℝ} (hB : 0 ≤ B)
    {f : ℝ → ℂ} (hf : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ‖f ε‖ ≤ B) :
    ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ‖(ε : ℂ) ^ q * f ε‖ ≤ B * ε ^ p := by
  intro ε hε
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hε.1.le]
  calc ε ^ q * ‖f ε‖
      ≤ ε ^ q * B := mul_le_mul_of_nonneg_left (hf ε hε) (pow_nonneg hε.1.le q)
    _ ≤ ε ^ p * B := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hε.1.le hε.2 hpq) hB
    _ = B * ε ^ p := mul_comm _ _

private theorem bigO_sum {ι : Type*} (s : Finset ι) (T : ι → ℝ → ℂ) (L : ι → ℂ) (p : ℕ)
    (hT : ∀ α ∈ s, ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ‖T α ε - (ε : ℂ) ^ p * L α‖ ≤ M * ε ^ (p + 1)) :
    ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖(∑ α ∈ s, T α ε) - (ε : ℂ) ^ p * ∑ α ∈ s, L α‖ ≤ M * ε ^ (p + 1) := by
  classical
  let M : ι → ℝ := fun α => if h : α ∈ s then (hT α h).choose else 0
  have hM_nn : ∀ α ∈ s, 0 ≤ M α := fun α hα => by
    dsimp [M]; split_ifs; exact (hT α hα).choose_spec.1
  have hM_bd : ∀ α ∈ s, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖T α ε - (ε : ℂ) ^ p * L α‖ ≤ M α * ε ^ (p + 1) := fun α hα ε hε => by
    dsimp [M]; split_ifs; exact (hT α hα).choose_spec.2 ε hε
  refine ⟨∑ α ∈ s, M α, Finset.sum_nonneg hM_nn, fun ε hε => ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ α ∈ s, (T α ε - (ε : ℂ) ^ p * L α)‖
      ≤ ∑ α ∈ s, ‖T α ε - (ε : ℂ) ^ p * L α‖ := norm_sum_le _ _
    _ ≤ ∑ α ∈ s, M α * ε ^ (p + 1) := Finset.sum_le_sum fun α hα => hM_bd α hα ε hε
    _ = (∑ α ∈ s, M α) * ε ^ (p + 1) := (Finset.sum_mul _ _ _).symm

private theorem norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)

private theorem norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le (a + b + c) d).trans (add_le_add (norm_add3_le a b c) le_rfl)

private theorem norm_add5_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e : E) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
  (norm_add_le (a + b + c + d) e).trans (add_le_add (norm_add4_le a b c d) le_rfl)

/-! ### Modular proof steps for `prop4` -/

private theorem prop4_step1 {N : ℕ} (G : GraphData N)
    (h4 : Catlin.C84.realTangent G.M 0 =
      Submodule.span ℝ
        ((fun B : CVField N => B.hol 0) ''
          iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N)))) :
    ∃ W : Set (Fin (N + 1) → ℝ),
      IsOpen W ∧ (0 : Fin (N + 1) → ℝ) ∈ W ∧
      ∀ t ∈ W, Catlin.C84.realTangent G.M (G.thetaInv (0, t)) =
        Submodule.span ℝ ((fun B : CVField N => B.hol (G.thetaInv (0, t))) ''
          iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N))) := by
  let S_br : Set (CVField N) := iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N))
  let φ : (Fin (N + 1) → ℝ) → Cn N := fun t => G.thetaInv (0, t)
  have hφ_mem_M : ∀ t : Fin (N + 1) → ℝ, φ t ∈ G.M :=
    fun t => (G.mem_M_iff_exists_thetaInv (φ t)).mpr ⟨t, rfl⟩
  have hφ_cd : ContDiff ℝ ∞ φ :=
    G.contDiff_thetaInv.comp (contDiff_const.prodMk contDiff_id)
  have step1a : ∃ B : Fin (N + 1) → CVField N,
      (∀ i : Fin (N + 1), B i ∈ S_br) ∧
      LinearIndependent ℝ (fun i : Fin (N + 1) => (B i).hol 0) := by
    obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
      exists_linearIndependent ℝ ((fun B : CVField N => B.hol 0) '' S_br)
    have : Finite b := hb_li.finite
    let _ : Fintype b := Fintype.ofFinite b
    have hcard : Fintype.card b = N + 1 := by
      have h1' := finrank_span_eq_card hb_li
      rw [Subtype.range_coe] at h1'
      have h2' : Submodule.span ℝ b = Catlin.C84.realTangent G.M 0 := by
        rw [hb_span, ← h4]
      rw [h2', G.finrank_realTangent_M G.zero_mem_M] at h1'
      exact h1'.symm
    let e : b ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hcard
    have hex : ∀ i : Fin (N + 1), ∃ B ∈ S_br, B.hol 0 = (e.symm i : Cn N) := fun i =>
      hb_sub (e.symm i).2
    choose B hB_mem hB_eq using hex
    refine ⟨B, hB_mem, ?_⟩
    have hcomp : (fun i : Fin (N + 1) => (B i).hol 0) = ((↑) : b → Cn N) ∘ e.symm := by
      funext i; exact hB_eq i
    rw [hcomp]
    exact hb_li.comp e.symm e.symm.injective
  obtain ⟨B, hB_mem, hB_li0⟩ := step1a
  let F : (Fin (N + 1) → ℝ) → Fin (N + 1) → Cn N :=
    fun t a => fderiv ℝ φ t (Pi.single a (1 : ℝ))
  have hF_t : ∀ (t : Fin (N + 1) → ℝ) (k a : Fin (N + 1)),
      fderiv ℝ (G.t k) (φ t) (F t a) = if k = a then 1 else 0 := by
    intro t k a
    have hcomp : G.t k ∘ φ = fun u : Fin (N + 1) → ℝ => u k := by
      funext u; exact G.t_thetaInv 0 u k
    have hg : DifferentiableAt ℝ (G.t k) (φ t) :=
      ((G.contDiff_t (k := ∞) k).differentiable (by simp)).differentiableAt
    have hf : DifferentiableAt ℝ φ t := (hφ_cd.differentiable (by simp)).differentiableAt
    have hchain := fderiv_comp t hg hf
    have hderiv_id : fderiv ℝ (G.t k ∘ φ) t =
        (ContinuousLinearMap.proj k : (Fin (N + 1) → ℝ) →L[ℝ] ℝ) := by
      rw [hcomp]
      exact (ContinuousLinearMap.proj k : (Fin (N + 1) → ℝ) →L[ℝ] ℝ).fderiv
    have hval := congrArg (fun L : (Fin (N + 1) → ℝ) →L[ℝ] ℝ => L (Pi.single a (1 : ℝ))) hchain
    rw [hderiv_id] at hval
    simpa [F, ContinuousLinearMap.comp_apply, Pi.single_apply, eq_comm] using hval.symm
  have step1b : ∀ t : Fin (N + 1) → ℝ,
      (∀ a : Fin (N + 1), F t a ∈ Catlin.C84.realTangent G.M (φ t)) ∧
      LinearIndependent ℝ (F t) ∧
      Submodule.span ℝ (Set.range (F t)) = Catlin.C84.realTangent G.M (φ t) := by
    intro t
    have hF_mem : ∀ a : Fin (N + 1), F t a ∈ Catlin.C84.realTangent G.M (φ t) := by
      intro a
      rw [G.mem_realTangent_M_iff (hφ_mem_M t)]
      intro j
      have hcomp : G.s j ∘ φ = (0 : (Fin (N + 1) → ℝ) → ℝ) := by
        funext u; exact G.s_thetaInv 0 u j
      have hg : DifferentiableAt ℝ (G.s j) (φ t) :=
        ((G.contDiff_s (k := ∞) j).differentiable (by simp)).differentiableAt
      have hf : DifferentiableAt ℝ φ t := (hφ_cd.differentiable (by simp)).differentiableAt
      have hchain := fderiv_comp t hg hf
      have h0 : fderiv ℝ (G.s j ∘ φ) t = 0 := by rw [hcomp]; simp
      have hval := congrArg (fun L : (Fin (N + 1) → ℝ) →L[ℝ] ℝ => L (Pi.single a (1 : ℝ))) hchain
      rw [h0] at hval
      simpa [F, ContinuousLinearMap.comp_apply] using hval.symm
    have hF_li : LinearIndependent ℝ (F t) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have happ := congrArg (fderiv ℝ (G.t a) (φ t)) hc
      simp only [map_sum, map_smul, smul_eq_mul, map_zero, hF_t t a, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at happ
      exact happ
    have hF_span : Submodule.span ℝ (Set.range (F t)) = Catlin.C84.realTangent G.M (φ t) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact hF_mem a
      · let F' : Fin (N + 1) → Catlin.C84.realTangent G.M (φ t) :=
          fun a => ⟨F t a, hF_mem a⟩
        have hF'_li : LinearIndependent ℝ F' := by
          rw [Fintype.linearIndependent_iff]
          intro c hc a
          have hc' : ∑ i : Fin (N + 1), c i • F t i = 0 := by
            simpa [F'] using congrArg Subtype.val hc
          exact (Fintype.linearIndependent_iff.mp hF_li) c hc' a
        have htop : Submodule.span ℝ (Set.range F') = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card hF'_li, Fintype.card_fin, G.finrank_realTangent_M (hφ_mem_M t)]
        intro x hx
        have hx' : (⟨x, hx⟩ : Catlin.C84.realTangent G.M (φ t)) ∈ Submodule.span ℝ (Set.range F') := by
          rw [htop]; trivial
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx'
        have hval : ∑ a : Fin (N + 1), c a • F t a = x := by
          simpa [F'] using congrArg Subtype.val hc
        rw [← hval]
        exact Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact ⟨hF_mem, hF_li, hF_span⟩
  let β : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    fun t i a => fderiv ℝ (G.t a) (φ t) ((B i).hol (φ t))
  have step1c :
      (∀ (t : Fin (N + 1) → ℝ) (i : Fin (N + 1)),
        (B i).hol (φ t) = ∑ a : Fin (N + 1), β t i a • F t a) ∧
      Continuous (fun t => (β t).det) := by
    refine ⟨fun t i => ?_, ?_⟩
    · have hB_tan : (B i).hol (φ t) ∈ Catlin.C84.realTangent G.M (φ t) :=
        ((frame G).2.2.1 (B i) (hB_mem i)).2 (φ t) (hφ_mem_M t)
      rw [← (step1b t).2.2, Submodule.mem_span_range_iff_exists_fun] at hB_tan
      obtain ⟨c, hc⟩ := hB_tan
      have hcoeff : ∀ b : Fin (N + 1), c b = β t i b := by
        intro b
        have happ := congrArg (fderiv ℝ (G.t b) (φ t)) hc
        simp only [map_sum, map_smul, smul_eq_mul, hF_t t b, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at happ
        exact happ
      rw [← hc]
      refine Finset.sum_congr rfl fun a _ => by rw [hcoeff a]
    · refine Continuous.matrix_det (continuous_matrix fun i a => ?_)
      have hdt : Continuous (fun w : Cn N => fderiv ℝ (G.t a) w) :=
        (G.contDiff_t (k := ∞) a).continuous_fderiv (by simp)
      have hB_sm : (B i).SmoothOn Set.univ :=
        (iteratedBrackets_E0_smooth_real G (B i) (hB_mem i)).1
      have hB_cont : Continuous (B i).hol := continuousOn_univ.mp (hB_sm.1.continuousOn)
      exact (hdt.comp hφ_cd.continuous).clm_apply (hB_cont.comp hφ_cd.continuous)
  let W : Set (Fin (N + 1) → ℝ) := {t | (β t).det ≠ 0}
  have hW_open : IsOpen W := isOpen_ne_fun step1c.2 continuous_const
  have hW_zero : (0 : Fin (N + 1) → ℝ) ∈ W := by
    change (β 0).det ≠ 0
    have hu : IsUnit (β 0) := by
      rw [← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
      intro c hc
      have hsum0 : ∑ i : Fin (N + 1), c i • (B i).hol 0 = 0 := by
        have hφ0 : φ 0 = 0 := G.thetaInv_zero
        calc ∑ i : Fin (N + 1), c i • (B i).hol 0
            = ∑ i : Fin (N + 1), c i • (B i).hol (φ 0) := by simp [hφ0]
          _ = ∑ i : Fin (N + 1), c i • ∑ a : Fin (N + 1), β 0 i a • F 0 a := by
              refine Finset.sum_congr rfl fun i _ => ?_; rw [step1c.1 0 i]
          _ = ∑ a : Fin (N + 1), (∑ i : Fin (N + 1), c i * β 0 i a) • F 0 a := by
              simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
          _ = ∑ a : Fin (N + 1), (0 : ℝ) • F 0 a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have ha := congrFun hc a
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
                Matrix.row_apply] at ha
              rw [ha]
          _ = 0 := by simp
      exact (Fintype.linearIndependent_iff.mp hB_li0) c hsum0
    exact ((Matrix.isUnit_iff_isUnit_det (β 0)).mp hu).ne_zero
  refine ⟨W, hW_open, hW_zero, fun t ht => ?_⟩
  apply le_antisymm
  · rw [← (step1b t).2.2, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have hdet : IsUnit (β t).det := Ne.isUnit ht
    have hFa : F t a = ∑ i : Fin (N + 1), (β t)⁻¹ a i • (B i).hol (φ t) := Eq.symm <| by
      calc ∑ i : Fin (N + 1), (β t)⁻¹ a i • (B i).hol (φ t)
          = ∑ i : Fin (N + 1), (β t)⁻¹ a i • ∑ b : Fin (N + 1), β t i b • F t b := by
            refine Finset.sum_congr rfl fun i _ => by rw [step1c.1 t i]
        _ = ∑ b : Fin (N + 1), (∑ i : Fin (N + 1), (β t)⁻¹ a i * β t i b) • F t b := by
            simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
        _ = ∑ b : Fin (N + 1), ((β t)⁻¹ * β t) a b • F t b := by
            refine Finset.sum_congr rfl fun b _ => ?_; simp [Matrix.mul_apply]
        _ = ∑ b : Fin (N + 1), (if a = b then (1 : ℝ) else 0) • F t b := by
            rw [Matrix.nonsing_inv_mul (β t) hdet]; simp [Matrix.one_apply]
        _ = F t a := by simp
    rw [hFa]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨B i, hB_mem i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    exact ((frame G).2.2.1 X hX).2 (φ t) (hφ_mem_M t)

private theorem prop4_step2 {N : ℕ} (G : GraphData N) {ψ : Cn N → ℝ} (hψ_poly : IsRealPoly ψ)
    (h1 : Catlin.C84.IsPshOn Set.univ ψ)
    (h2 : ∀ w ∈ G.M, ψ w = 0)
    (h3 : ∀ w ∈ G.M, leviAt (cplx ψ) w (G.E0 w) (G.E0 w) = 0)
    {W : Set (Fin (N + 1) → ℝ)}
    (hW_span : ∀ t ∈ W, Catlin.C84.realTangent G.M (G.thetaInv (0, t)) =
      Submodule.span ℝ ((fun B : CVField N => B.hol (G.thetaInv (0, t))) ''
        iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N)))) :
    ∀ t ∈ W, nullSpace ψ (G.thetaInv (0, t)) = ⊤ := by
  have hprop2 := (prop2 isOpen_univ hψ_poly.contDiff.contDiffOn h1 (Set.subset_univ _)
    G.isEmbeddedSubmanifold_M).2.2 G.E0 G.contDiffOn_E0
    (fun z hz =>
      ⟨((frame G).2.2.1 (reField G.E0)
        (mem_iteratedBrackets_of_mem (Set.mem_insert _ _))).2 z hz,
       ((frame G).2.2.1 (imField G.E0)
        (mem_iteratedBrackets_of_mem (Set.mem_insert_of_mem _ rfl))).2 z hz⟩)
    (fun z hz => Catlin.Cited.tangentDerivative_vfield_apply G.isEmbeddedSubmanifold_M hz
      (E0_mem_crTangent G hz)
      (((Complex.ofRealCLM.contDiff.comp (hψ_poly.contDiff (k := ∞))).differentiable
        (by simp)).differentiableAt)
      (fun w hw => by simp [cplx, h2 w hw]))
    h3
  intro t ht
  have hM : G.thetaInv (0, t) ∈ G.M :=
    (G.mem_M_iff_exists_thetaInv (G.thetaInv (0, t))).mpr ⟨t, rfl⟩
  rw [eq_top_iff, ← (frame G).2.2.2.1 (G.thetaInv (0, t)) hM, Submodule.span_le]
  intro X hX
  exact (hprop2.2 (G.thetaInv (0, t)) hM (hW_span t ht) X hX).1

private theorem prop4_step4 {N : ℕ} (G : GraphData N) {ψ : Cn N → ℝ}
    (h2 : ∀ w ∈ G.M, ψ w = 0)
    {W : Set (Fin (N + 1) → ℝ)} (hW_open : IsOpen W) (hW_zero : (0 : Fin (N + 1) → ℝ) ∈ W)
    (hstep2 : ∀ t ∈ W, nullSpace ψ (G.thetaInv (0, t)) = ⊤)
    {S : Finset (Fin (N - 1) → ℕ)}
    {c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ}
    (h_exp_uv : ∀ (u : Fin (N - 1) → ℝ) (v : Fin (N + 1) → ℝ),
      ψ (G.thetaInv (u, v)) = ∑ α ∈ S, MvPolynomial.eval v (c α) * ∏ j : Fin (N - 1), u j ^ α j)
    (h_exp_w : ∀ w : Cn N,
      ψ w = ∑ α ∈ S, MvPolynomial.eval (G.tVec w) (c α) * ∏ j : Fin (N - 1), G.s j w ^ α j)
    {k : ℕ} {α₀ : Fin (N - 1) → ℕ}
    (hα₀S : α₀ ∈ S) (hα₀deg : ∑ j : Fin (N - 1), α₀ j = k) (hα₀ne : c α₀ ≠ 0)
    (hmin : ∀ α ∈ S, (∑ j : Fin (N - 1), α j) < k → c α = 0) :
    2 ≤ k := by
  have hφ_mem_M : ∀ t : Fin (N + 1) → ℝ, G.thetaInv (0, t) ∈ G.M :=
    fun t => (G.mem_M_iff_exists_thetaInv (G.thetaInv (0, t))).mpr ⟨t, rfl⟩
  by_contra hk_lt
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · have hα₀_zero : α₀ = 0 := by
      funext j
      have hle : α₀ j ≤ ∑ i : Fin (N - 1), α₀ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [Pi.zero_apply]; omega
    have hc0_eval : ∀ t : Fin (N + 1) → ℝ, MvPolynomial.eval t (c 0) = 0 := by
      intro t
      have hψ0 : ψ (G.thetaInv (0, t)) = 0 := h2 _ (hφ_mem_M t)
      have hexp := h_exp_uv 0 t
      rw [hψ0] at hexp
      simp only [Pi.zero_apply] at hexp
      have hsum_eq :
          (∑ α ∈ S, MvPolynomial.eval t (c α) * ∏ j : Fin (N - 1), (0 : ℝ) ^ α j) =
            MvPolynomial.eval t (c 0) := by
        have h0S : (0 : Fin (N - 1) → ℕ) ∈ S := hα₀_zero ▸ hα₀S
        rw [Finset.sum_eq_single 0]
        · simp
        · intro α _ hαne
          have hne0 : ∃ j : Fin (N - 1), α j ≠ 0 := by
            by_contra hall; push Not at hall; exact hαne (funext hall)
          obtain ⟨j, hj⟩ := hne0
          have hprod0 : ∏ i : Fin (N - 1), (0 : ℝ) ^ α i = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
          simp [hprod0]
        · intro hnot0; exact False.elim (hnot0 h0S)
      rw [hsum_eq] at hexp
      exact hexp.symm
    have hc0 : c 0 = 0 := Catlin.Cited.polyOpenZero_of_eval_zero hc0_eval
    rw [hα₀_zero] at hα₀ne
    exact hα₀ne hc0
  · have hα₀_single : ∃ j₀ : Fin (N - 1), α₀ = Pi.single j₀ 1 := by
      have hpos : ∃ j₀ : Fin (N - 1), 0 < α₀ j₀ := by
        by_contra hall; push Not at hall
        have h0 : ∑ j : Fin (N - 1), α₀ j = 0 :=
          Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (hall j)
        omega
      obtain ⟨j₀, hj₀⟩ := hpos
      refine ⟨j₀, funext fun j => ?_⟩
      by_cases hj : j = j₀
      · subst hj
        have hle : α₀ j ≤ ∑ i : Fin (N - 1), α₀ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [Pi.single_eq_same]; omega
      · have hsum_ge := Finset.add_le_sum (s := Finset.univ) (f := α₀)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀) (Finset.mem_univ j) (Ne.symm hj)
        simp only [Pi.single_eq_of_ne hj]; omega
    obtain ⟨j₀, hj₀_eq⟩ := hα₀_single
    have hc_van : ∀ t ∈ W, MvPolynomial.eval t (c (Pi.single j₀ 1)) = 0 := by
      intro t ht
      let w := G.thetaInv (0, t)
      have hwM : w ∈ G.M := hφ_mem_M t
      have hfderiv_ψ : fderiv ℝ ψ w = 0 := by
        ext X
        have hXnull : X ∈ nullSpace ψ w := by rw [hstep2 t ht]; trivial
        rw [Catlin.C84.fderiv_eq_two_re_dAt, hXnull.1]; simp
      have h_term_fderiv : ∀ α ∈ S,
          HasFDerivAt
            (fun y : Cn N => MvPolynomial.eval (G.tVec y) (c α) * ∏ j : Fin (N - 1), G.s j y ^ α j)
            (if ∑ j : Fin (N - 1), α j = 1 then
              MvPolynomial.eval t (c α) •
                ∑ j : Fin (N - 1),
                  ((α j : ℝ) * ∏ l ∈ Finset.univ.erase j, (1 : ℝ)) • fderiv ℝ (G.s j) w
            else 0) w := by
        intro α hαS
        have hC_diff : DifferentiableAt ℝ (fun y : Cn N => MvPolynomial.eval (G.tVec y) (c α)) w :=
          (((contDiff_mvPoly_eval (c α)).comp (contDiff_pi.mpr fun l => G.contDiff_t (k := ∞) l)).differentiable
            (by simp)).differentiableAt
        have hs_diff : ∀ j : Fin (N - 1),
            HasFDerivAt (G.s j) (fderiv ℝ (G.s j) w) w := fun j =>
          ((G.contDiff_s (k := ∞) j).differentiable (by simp)).differentiableAt.hasFDerivAt
        have hprod_mul := hC_diff.hasFDerivAt.mul (hasFDerivAt_finset_prod_pow hs_diff α)
        have htw : G.tVec w = t := funext (G.t_thetaInv 0 t)
        by_cases hdeg : ∑ j : Fin (N - 1), α j = 1
        · simp only [hdeg, ↓reduceIte]
          have hM0 : ∏ j : Fin (N - 1), G.s j w ^ α j = 0 := by
            have hpos : ∃ j, 0 < α j := by
              by_contra hall; push Not at hall
              have : ∑ j, α j = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (hall j)
              omega
            obtain ⟨j, hj⟩ := hpos
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hwM j, hj.ne'])
          have hM'_eq :
              (∑ j : Fin (N - 1),
                ((α j : ℝ) * G.s j w ^ (α j - 1) *
                  ∏ l ∈ Finset.univ.erase j, G.s l w ^ α l) • fderiv ℝ (G.s j) w) =
              ∑ j : Fin (N - 1),
                ((α j : ℝ) * ∏ l ∈ Finset.univ.erase j, (1 : ℝ)) • fderiv ℝ (G.s j) w := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj0 : α j = 0
            · simp [hj0]
            · have hj1 : α j = 1 := by
                have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                omega
              have hl0 : ∀ l ∈ Finset.univ.erase j, α l = 0 := by
                intro l hl
                have hne : j ≠ l := (Finset.mem_erase.mp hl).1.symm
                have hle := Finset.add_le_sum (s := Finset.univ) (f := α)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ l) hne
                omega
              have hprod1 : ∏ l ∈ Finset.univ.erase j, G.s l w ^ α l =
                  ∏ l ∈ Finset.univ.erase j, (1 : ℝ) :=
                Finset.prod_congr rfl fun l hl => by simp [hl0 l hl]
              rw [hj1, hprod1]; simp
          rw [hM0, zero_smul, add_zero, htw, hM'_eq] at hprod_mul
          exact hprod_mul
        · simp only [hdeg, ↓reduceIte]
          have hlt_or_gt : (∑ j : Fin (N - 1), α j) < 1 ∨ 2 ≤ ∑ j : Fin (N - 1), α j := by omega
          rcases hlt_or_gt with hlt | hgt
          · have hcα0 : c α = 0 := hmin α hαS hlt
            have hfn0 : (fun y : Cn N => MvPolynomial.eval (G.tVec y) (c α) *
                ∏ j : Fin (N - 1), G.s j y ^ α j) = 0 := by funext y; simp [hcα0]
            rw [hfn0]; exact hasFDerivAt_const (0 : ℝ) w
          · have hM0 : ∏ j : Fin (N - 1), G.s j w ^ α j = 0 := by
              have hpos : ∃ j, 0 < α j := by
                by_contra hall; push Not at hall
                have : ∑ j, α j = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (hall j)
                omega
              obtain ⟨j, hj⟩ := hpos
              exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hwM j, hj.ne'])
            have hM'0 :
                (∑ j : Fin (N - 1),
                  ((α j : ℝ) * G.s j w ^ (α j - 1) *
                    ∏ l ∈ Finset.univ.erase j, G.s l w ^ α l) • fderiv ℝ (G.s j) w) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hj0 : α j = 0
              · simp [hj0]
              · by_cases hj2 : 2 ≤ α j
                · have : G.s j w ^ (α j - 1) = 0 := by rw [hwM j, zero_pow (by omega)]
                  simp [this]
                · have hj1 : α j = 1 := by omega
                  have hsum_erase : 1 ≤ ∑ l ∈ Finset.univ.erase j, α l := by
                    have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin (N - 1))) α
                      (Finset.mem_univ j)
                    omega
                  have hex_l : ∃ l ∈ Finset.univ.erase j, 0 < α l := by
                    by_contra hall; push Not at hall
                    have : ∑ l ∈ Finset.univ.erase j, α l = 0 :=
                      Finset.sum_eq_zero fun l hl => Nat.le_zero.mp (hall l hl)
                    omega
                  obtain ⟨l, hl, hαl⟩ := hex_l
                  have hprod0 : ∏ m ∈ Finset.univ.erase j, G.s m w ^ α m = 0 :=
                    Finset.prod_eq_zero hl (by rw [hwM l, zero_pow hαl.ne'])
                  simp [hprod0]
            rw [hM0, hM'0, smul_zero, zero_smul, add_zero] at hprod_mul
            exact hprod_mul
      have hψ_diff : HasFDerivAt ψ
          (∑ α ∈ S,
            if ∑ j : Fin (N - 1), α j = 1 then
              MvPolynomial.eval t (c α) •
                ∑ j : Fin (N - 1),
                  ((α j : ℝ) * ∏ l ∈ Finset.univ.erase j, (1 : ℝ)) • fderiv ℝ (G.s j) w
            else 0) w := by
        have hsum := HasFDerivAt.sum fun α hα => h_term_fderiv α hα
        have hfn : (∑ α ∈ S, fun y : Cn N =>
            MvPolynomial.eval (G.tVec y) (c α) * ∏ j : Fin (N - 1), G.s j y ^ α j) = ψ :=
          funext fun y => by simpa [Finset.sum_apply] using (h_exp_w y).symm
        rwa [hfn] at hsum
      have hfderiv_eq := hψ_diff.fderiv
      rw [hfderiv_ψ] at hfderiv_eq
      have hsingle : (∑ α ∈ S,
          if ∑ j : Fin (N - 1), α j = 1 then
            MvPolynomial.eval t (c α) •
              ∑ j : Fin (N - 1),
                ((α j : ℝ) * ∏ l ∈ Finset.univ.erase j, (1 : ℝ)) • fderiv ℝ (G.s j) w
          else 0) =
          ∑ j : Fin (N - 1),
            (if Pi.single j 1 ∈ S then MvPolynomial.eval t (c (Pi.single j 1)) else 0) •
              fderiv ℝ (G.s j) w := by
        have heach : ∀ α ∈ S,
            (if ∑ j : Fin (N - 1), α j = 1 then
              MvPolynomial.eval t (c α) •
                ∑ j : Fin (N - 1),
                  ((α j : ℝ) * ∏ l ∈ Finset.univ.erase j, (1 : ℝ)) • fderiv ℝ (G.s j) w
            else 0) =
            ∑ j : Fin (N - 1),
              (if α = Pi.single j 1 then MvPolynomial.eval t (c (Pi.single j 1)) else 0) •
                fderiv ℝ (G.s j) w := by
          intro α _
          by_cases hdeg : ∑ j : Fin (N - 1), α j = 1
          · simp only [hdeg, ↓reduceIte]
            have hpos : ∃ j₁ : Fin (N - 1), 0 < α j₁ := by
              by_contra hall; push Not at hall
              have : ∑ j, α j = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (hall j)
              omega
            obtain ⟨j₁, hj₁⟩ := hpos
            have hα_eq : α = Pi.single j₁ 1 := by
              funext j
              by_cases hj : j = j₁
              · subst hj
                have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                simp only [Pi.single_eq_same]; omega
              · have hadd := Finset.add_le_sum (s := Finset.univ) (f := α)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₁) (Finset.mem_univ j) (Ne.symm hj)
                simp only [Pi.single_eq_of_ne hj]; omega
            subst hα_eq
            simp only [Finset.prod_const_one, mul_one, Finset.smul_sum, smul_smul]
            rw [Finset.sum_eq_single j₁]
            · rw [Finset.sum_eq_single j₁]
              · simp
              · intro j _ hjj₁
                have hne : (Pi.single j₁ (1 : ℕ) : Fin (N - 1) → ℕ) ≠ Pi.single j 1 := by
                  intro heq
                  have h1 := congrFun heq j₁
                  simp [Pi.single_eq_of_ne hjj₁.symm] at h1
                simp [hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_univ j₁))
            · intro j _ hjj₁; simp [Pi.single_eq_of_ne hjj₁]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ j₁))
          · simp only [hdeg, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : α ≠ Pi.single j 1 := by
              intro heq; apply hdeg; rw [heq]; simp
            simp [hne]
        rw [Finset.sum_congr rfl heach, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        by_cases hjS : Pi.single j 1 ∈ S
        · simp only [hjS, ↓reduceIte]
          rw [Finset.sum_eq_single (Pi.single j 1)]
          · simp
          · intro α _ hne; simp [hne]
          · intro hnot; exact False.elim (hnot hjS)
        · simp only [hjS, ↓reduceIte]
          refine Finset.sum_eq_zero fun α hα => ?_
          have hne : α ≠ Pi.single j 1 := fun heq => hjS (heq ▸ hα)
          simp [hne]
      rw [hsingle] at hfderiv_eq
      have hli := (Fintype.linearIndependent_iff.mp (G.linearIndependent_fderiv_s w))
        (fun j => if Pi.single j 1 ∈ S then MvPolynomial.eval t (c (Pi.single j 1)) else 0)
        hfderiv_eq.symm j₀
      have hj₀S : Pi.single j₀ 1 ∈ S := hj₀_eq ▸ hα₀S
      simpa [hj₀S] using hli
    have hc0 := Catlin.Cited.polyOpenZero hW_open ⟨0, hW_zero⟩ hc_van
    rw [hj₀_eq] at hα₀ne
    exact hα₀ne hc0

private theorem prop4_step6 {N : ℕ} (G : GraphData N)
    (α : Fin (N - 1) → ℕ) (w A B : Cn N) :
    leviAt (cplx (fun y => ∏ j : Fin (N - 1), G.s j y ^ α j)) w A B =
      (∑ j : Fin (N - 1), (α j : ℂ) *
        ((G.s j w : ℂ) ^ (α j - 1) *
          ∏ m ∈ Finset.univ.erase j, (G.s m w : ℂ) ^ α m) *
        leviAt (cplx (G.s j)) w A B) +
      (∑ j : Fin (N - 1), (α j * (α j - 1) : ℂ) *
        ((G.s j w : ℂ) ^ (α j - 2) *
          ∏ m ∈ Finset.univ.erase j, (G.s m w : ℂ) ^ α m) *
        dAt (cplx (G.s j)) w A * conj (dAt (cplx (G.s j)) w B)) +
      (∑ j : Fin (N - 1), ∑ l ∈ Finset.univ.erase j, (α j * α l : ℂ) *
        ((G.s j w : ℂ) ^ (α j - 1) * (G.s l w : ℂ) ^ (α l - 1) *
          ∏ m ∈ (Finset.univ.erase j).erase l, (G.s m w : ℂ) ^ α m) *
        dAt (cplx (G.s j)) w A * conj (dAt (cplx (G.s l)) w B)) := by
  have hs_cd : ∀ j ∈ (Finset.univ : Finset (Fin (N - 1))),
      ContDiffAt ℝ 2 (fun y => G.s j y ^ α j) w := fun j _ =>
    ((G.contDiff_s (k := 2) j).contDiffAt).pow (α j)
  have hs_cd2 : ∀ j : Fin (N - 1), ContDiffAt ℝ 2 (G.s j) w :=
    fun j => (G.contDiff_s (k := 2) j).contDiffAt
  have hs_diff : ∀ j : Fin (N - 1), DifferentiableAt ℝ (G.s j) w :=
    fun j => (hs_cd2 j).differentiableAt (by simp)
  rw [leviAt_cplx_finset_prod Finset.univ hs_cd A B]
  have hfirst :
      (∑ j : Fin (N - 1),
        (∏ m ∈ Finset.univ.erase j, (G.s m w ^ α m : ℂ)) *
          leviAt (cplx fun y => G.s j y ^ α j) w A B) =
      (∑ j : Fin (N - 1), (α j : ℂ) *
        ((G.s j w : ℂ) ^ (α j - 1) *
          ∏ m ∈ Finset.univ.erase j, (G.s m w : ℂ) ^ α m) *
        leviAt (cplx (G.s j)) w A B) +
      (∑ j : Fin (N - 1), (α j * (α j - 1) : ℂ) *
        ((G.s j w : ℂ) ^ (α j - 2) *
          ∏ m ∈ Finset.univ.erase j, (G.s m w : ℂ) ^ α m) *
        dAt (cplx (G.s j)) w A * conj (dAt (cplx (G.s j)) w B)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [leviAt_cplx_pow (hs_cd2 j) (α j) A B]
    ring
  have hsecond :
      (∑ j : Fin (N - 1), ∑ l ∈ Finset.univ.erase j,
        (∏ m ∈ (Finset.univ.erase j).erase l, (G.s m w ^ α m : ℂ)) *
          dAt (cplx fun y => G.s j y ^ α j) w A *
          conj (dAt (cplx fun y => G.s l y ^ α l) w B)) =
      ∑ j : Fin (N - 1), ∑ l ∈ Finset.univ.erase j, (α j * α l : ℂ) *
        ((G.s j w : ℂ) ^ (α j - 1) * (G.s l w : ℂ) ^ (α l - 1) *
          ∏ m ∈ (Finset.univ.erase j).erase l, (G.s m w : ℂ) ^ α m) *
        dAt (cplx (G.s j)) w A * conj (dAt (cplx (G.s l)) w B) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [dAt_cplx_pow (hs_diff j) (α j) A, dAt_cplx_pow (hs_diff l) (α l) B]
    simp only [map_mul, Complex.conj_natCast, map_pow, Complex.conj_ofReal]
    ring
  simp only [Complex.ofReal_pow] at hfirst hsecond ⊢
  rw [hfirst, hsecond]

private theorem prop4P_hess_single {N : ℕ} (S_k : Finset (Fin (N - 1) → ℕ))
    (c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ)
    (t₀ : Fin (N + 1) → ℝ) (v : Fin (N - 1) → ℝ) (a b : Fin (N - 1)) :
    fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
      (Pi.single a (1 : ℝ)) =
      ∑ α ∈ S_k, MvPolynomial.eval t₀ (c α) *
        fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
          fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
            (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) := by
  have hfn : (fun u : Fin (N - 1) → ℝ => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) =
      fun u => ∑ α ∈ S_k, MvPolynomial.eval t₀ (c α) *
        fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
          (Pi.single b (1 : ℝ)) := by
    funext u
    have hdiff : ∀ α ∈ S_k,
        DifferentiableAt ℝ (fun y : Fin (N - 1) → ℝ =>
          MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), y m ^ α m) u := fun α _ =>
      (differentiableAt_finset_prod Finset.univ fun m _ =>
        (differentiableAt_apply m u).pow (α m)).const_mul _
    rw [show prop4P S_k c t₀ = fun y => ∑ α ∈ S_k,
        MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), y m ^ α m from rfl]
    rw [fderiv_finset_sum_apply S_k _ u (Pi.single b 1) hdiff]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hprod_diff : DifferentiableAt ℝ (fun y : Fin (N - 1) → ℝ =>
        ∏ m : Fin (N - 1), y m ^ α m) u :=
      differentiableAt_finset_prod Finset.univ fun m _ => (differentiableAt_apply m u).pow (α m)
    rw [fderiv_const_mul hprod_diff, smul_apply, smul_eq_mul]
  rw [hfn]
  have hmono_eq : ∀ α : Fin (N - 1) → ℕ,
      (fun u : Fin (N - 1) → ℝ =>
        fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
          (Pi.single b (1 : ℝ))) =
        fun u => (α b : ℝ) * u b ^ (α b - 1) * ∏ l ∈ Finset.univ.erase b, u l ^ α l :=
    fun α => funext fun u => fderiv_mono_single α u b
  have hdiff_mono : ∀ α : Fin (N - 1) → ℕ, DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
      fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
        (Pi.single b (1 : ℝ))) v := by
    intro α; rw [hmono_eq α]
    exact ((differentiableAt_apply b v).pow _).const_mul _ |>.mul
      (differentiableAt_finset_prod (Finset.univ.erase b) fun l _ => (differentiableAt_apply l v).pow _)
  have hdiff2 : ∀ α ∈ S_k,
      DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
        MvPolynomial.eval t₀ (c α) *
          fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
            (Pi.single b (1 : ℝ))) v := fun α _ => (hdiff_mono α).const_mul _
  rw [fderiv_finset_sum_apply S_k _ v (Pi.single a 1) hdiff2]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [fderiv_const_mul (hdiff_mono α), smul_apply, smul_eq_mul]

private theorem prop4_step7a {N : ℕ} (G : GraphData N) {ψ : Cn N → ℝ}
    {S : Finset (Fin (N - 1) → ℕ)}
    {c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ}
    (h_exp_w : ∀ w : Cn N,
      ψ w = ∑ α ∈ S, MvPolynomial.eval (G.tVec w) (c α) * ∏ j : Fin (N - 1), G.s j w ^ α j)
    {k : ℕ} (hk : 2 ≤ k)
    (hmin : ∀ α ∈ S, (∑ j : Fin (N - 1), α j) < k → c α = 0)
    (t₀ : Fin (N + 1) → ℝ) (v : Fin (N - 1) → ℝ) (a b : Fin (N - 1)) :
    let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
    let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
    ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)) -
        (ε : ℂ) ^ (k - 2) *
          (fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
            (Pi.single a (1 : ℝ)) : ℂ)‖ ≤ M * ε ^ (k - 1) := by
  intro S_k γ
  have hγ_cd : ContDiff ℝ ∞ γ :=
    G.contDiff_thetaInv.comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const)
  have hγ_cd1 : ContDiff ℝ 1 γ := hγ_cd.of_le (by simp)
  have hγ_s : ∀ (ε : ℝ) (j : Fin (N - 1)), G.s j (γ ε) = ε * v j := by
    intro ε j; simp [γ, G.s_thetaInv]
  have hγ_t : ∀ ε : ℝ, G.tVec (γ ε) = t₀ := by
    intro ε; funext l; exact G.t_thetaInv (ε • v) t₀ l
  have hC_cd : ∀ α : Fin (N - 1) → ℕ,
      ContDiff ℝ ∞ (fun y : Cn N => MvPolynomial.eval (G.tVec y) (c α)) := fun α =>
    (contDiff_mvPoly_eval (c α)).comp (contDiff_pi.mpr fun l => G.contDiff_t l)
  have hM_cd : ∀ α : Fin (N - 1) → ℕ,
      ContDiff ℝ ∞ (fun y : Cn N => ∏ j : Fin (N - 1), G.s j y ^ α j) := fun α =>
    contDiff_prod fun j _ => (G.contDiff_s j).pow (α j)
  have hE_cd : ∀ e : Fin (N - 1), ContDiff ℝ ∞ (G.E e) :=
    fun e => contDiffOn_univ.mp (G.contDiffOn_E e)
  have hψ_split : ∀ (w A B : Cn N),
      leviAt (cplx ψ) w A B = ∑ α ∈ S,
        leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α) *
          ∏ j : Fin (N - 1), G.s j y ^ α j) w A B := by
    intro w A B
    have hfn : ψ = fun y => ∑ α ∈ S,
        MvPolynomial.eval (G.tVec y) (c α) * ∏ j : Fin (N - 1), G.s j y ^ α j :=
      funext h_exp_w
    conv_lhs => rw [hfn]
    exact leviAt_cplx_finset_sum S _ (fun α _ =>
      ((hC_cd α).of_le (by simp) |>.mul ((hM_cd α).of_le (by simp))).contDiffAt) A B
  have h_mono_eval : ∀ (ε : ℝ) (α : Fin (N - 1) → ℕ),
      (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) =
        (ε : ℂ) ^ (∑ j : Fin (N - 1), α j) * ∏ j : Fin (N - 1), (v j : ℂ) ^ α j := by
    intro ε α
    have h1 : (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) =
        ((∏ j : Fin (N - 1), (ε * v j) ^ α j : ℝ) : ℂ) := by
      simp only [hγ_s, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_mul]
    rw [h1, prod_smul_pow]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod]
  have h_mono1_eval : ∀ (ε : ℝ) (α : Fin (N - 1) → ℕ) (j : Fin (N - 1)),
      (α j : ℂ) * ((G.s j (γ ε) : ℂ) ^ (α j - 1) *
        ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) =
        (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
          (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) := by
    intro ε α j
    by_cases hj0 : α j = 0
    · simp [hj0]
    · have hj1 : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr hj0
      have hdeg : (α j - 1) + ∑ m ∈ Finset.univ.erase j, α m = (∑ i : Fin (N - 1), α i) - 1 := by
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (N - 1))) α (Finset.mem_univ j)
        omega
      have hs1 : (G.s j (γ ε) : ℂ) ^ (α j - 1) =
          (ε : ℂ) ^ (α j - 1) * (v j : ℂ) ^ (α j - 1) := by
        rw [hγ_s]; push_cast; ring
      have hs2 : (∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) =
          (ε : ℂ) ^ (∑ m ∈ Finset.univ.erase j, α m) *
            ∏ m ∈ Finset.univ.erase j, (v m : ℂ) ^ α m := by
        have hreal : (∏ m ∈ Finset.univ.erase j, (G.s m (γ ε)) ^ α m) =
            ε ^ (∑ m ∈ Finset.univ.erase j, α m) * ∏ m ∈ Finset.univ.erase j, v m ^ α m := by
          simpa [hγ_s] using prod_smul_pow (Finset.univ.erase j) ε v α
        simpa [Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_mul] using
          congrArg (fun r : ℝ => (r : ℂ)) hreal
      rw [hs1, hs2, ← hdeg, pow_add]; push_cast; ring
  have h_mono2_diag_eval : ∀ (ε : ℝ) (α : Fin (N - 1) → ℕ) (j : Fin (N - 1)),
      (α j * (α j - 1) : ℂ) * ((G.s j (γ ε) : ℂ) ^ (α j - 2) *
        ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) =
        (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 2) *
          (((α j * (α j - 1) : ℝ) * v j ^ (α j - 2) *
            ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) := by
    intro ε α j
    by_cases hj2 : α j < 2
    · have h01 : α j = 0 ∨ α j = 1 := by omega
      rcases h01 with h | h <;> simp [h]
    · have hj2' : 2 ≤ α j := not_lt.mp hj2
      have hdeg : (α j - 2) + ∑ m ∈ Finset.univ.erase j, α m = (∑ i : Fin (N - 1), α i) - 2 := by
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (N - 1))) α (Finset.mem_univ j)
        omega
      have hs1 : (G.s j (γ ε) : ℂ) ^ (α j - 2) =
          (ε : ℂ) ^ (α j - 2) * (v j : ℂ) ^ (α j - 2) := by
        rw [hγ_s]; push_cast; ring
      have hs2 : (∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) =
          (ε : ℂ) ^ (∑ m ∈ Finset.univ.erase j, α m) *
            ∏ m ∈ Finset.univ.erase j, (v m : ℂ) ^ α m := by
        have hreal : (∏ m ∈ Finset.univ.erase j, (G.s m (γ ε)) ^ α m) =
            ε ^ (∑ m ∈ Finset.univ.erase j, α m) * ∏ m ∈ Finset.univ.erase j, v m ^ α m := by
          simpa [hγ_s] using prod_smul_pow (Finset.univ.erase j) ε v α
        simpa [Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_mul] using
          congrArg (fun r : ℝ => (r : ℂ)) hreal
      rw [hs1, hs2, ← hdeg, pow_add]; push_cast; ring
  have h_mono2_off_eval : ∀ (ε : ℝ) (α : Fin (N - 1) → ℕ) (j l : Fin (N - 1)),
      l ∈ Finset.univ.erase j →
      (α j * α l : ℂ) * ((G.s j (γ ε) : ℂ) ^ (α j - 1) * (G.s l (γ ε) : ℂ) ^ (α l - 1) *
        ∏ m ∈ (Finset.univ.erase j).erase l, (G.s m (γ ε) : ℂ) ^ α m) =
        (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 2) *
          (((α j * α l : ℝ) * v j ^ (α j - 1) * v l ^ (α l - 1) *
            ∏ m ∈ (Finset.univ.erase j).erase l, v m ^ α m : ℝ) : ℂ) := by
    intro ε α j l hl
    by_cases h0 : α j = 0 ∨ α l = 0
    · rcases h0 with h | h <;> simp [h]
    · push Not at h0
      have hj1 : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr h0.1
      have hl1 : 1 ≤ α l := Nat.one_le_iff_ne_zero.mpr h0.2
      have hdeg : (α j - 1) + (α l - 1) +
          ∑ m ∈ (Finset.univ.erase j).erase l, α m = (∑ i : Fin (N - 1), α i) - 2 := by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (N - 1))) α (Finset.mem_univ j)
        have h2 := Finset.add_sum_erase (Finset.univ.erase j) α hl
        omega
      have hs1 : (G.s j (γ ε) : ℂ) ^ (α j - 1) =
          (ε : ℂ) ^ (α j - 1) * (v j : ℂ) ^ (α j - 1) := by
        rw [hγ_s]; push_cast; ring
      have hs2 : (G.s l (γ ε) : ℂ) ^ (α l - 1) =
          (ε : ℂ) ^ (α l - 1) * (v l : ℂ) ^ (α l - 1) := by
        rw [hγ_s]; push_cast; ring
      have hs3 : (∏ m ∈ (Finset.univ.erase j).erase l, (G.s m (γ ε) : ℂ) ^ α m) =
          (ε : ℂ) ^ (∑ m ∈ (Finset.univ.erase j).erase l, α m) *
            ∏ m ∈ (Finset.univ.erase j).erase l, (v m : ℂ) ^ α m := by
        have hreal : (∏ m ∈ (Finset.univ.erase j).erase l, (G.s m (γ ε)) ^ α m) =
            ε ^ (∑ m ∈ (Finset.univ.erase j).erase l, α m) *
              ∏ m ∈ (Finset.univ.erase j).erase l, v m ^ α m := by
          simpa [hγ_s] using prod_smul_pow ((Finset.univ.erase j).erase l) ε v α
        simpa [Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_mul] using
          congrArg (fun r : ℝ => (r : ℂ)) hreal
      rw [hs1, hs2, hs3, ← hdeg, pow_add, pow_add]; push_cast; ring
  have h_M_dAt_E : ∀ (α : Fin (N - 1) → ℕ) (c_field : Fin (N - 1)) (ε : ℝ),
      dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E c_field (γ ε)) =
        (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
          (((α c_field : ℝ) * v c_field ^ (α c_field - 1) *
            ∏ m ∈ Finset.univ.erase c_field, v m ^ α m : ℝ) : ℂ) := by
    intro α c_field ε
    rw [dAt_cplx_finset_prod Finset.univ (fun j _ =>
      ((G.contDiff_s (k := ∞) j).pow (α j)).differentiable (by simp) |>.differentiableAt)]
    have hterm_dAt : ∀ i : Fin (N - 1),
        (∏ l ∈ Finset.univ.erase i, ((G.s l (γ ε) ^ α l : ℝ) : ℂ)) *
          dAt (cplx fun y => G.s i y ^ α i) (γ ε) (G.E c_field (γ ε)) =
        if i = c_field then
          (α c_field : ℂ) * ((G.s c_field (γ ε) : ℂ) ^ (α c_field - 1) *
            ∏ m ∈ Finset.univ.erase c_field, (G.s m (γ ε) : ℂ) ^ α m)
        else 0 := by
      intro i
      rw [dAt_cplx_pow (((G.contDiff_s (k := ∞) i).differentiable (by simp)).differentiableAt)
        (α i) (G.E c_field (γ ε)), G.dAt_s_E i c_field (γ ε)]
      by_cases hi : i = c_field
      · subst hi; simp [Complex.ofReal_pow]; ring
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ => hterm_dAt i, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    exact h_mono1_eval ε α c_field
  have h_M_levi_EE : ∀ (α : Fin (N - 1) → ℕ) (ε : ℝ),
      leviAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε)
          (G.E a (γ ε)) (G.E b (γ ε)) =
        (∑ j : Fin (N - 1),
          (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
            leviAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))) +
        (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 2) *
          (fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
            fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
              (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) : ℂ) := by
    intro α ε
    rw [prop4_step6 G α (γ ε) (G.E a (γ ε)) (G.E b (γ ε))]
    have hs1 :
        (∑ j : Fin (N - 1), (α j : ℂ) *
          ((G.s j (γ ε) : ℂ) ^ (α j - 1) *
            ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) *
          leviAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))) =
        ∑ j : Fin (N - 1),
          (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
            leviAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)) :=
      Finset.sum_congr rfl fun j _ => by rw [h_mono1_eval ε α j]
    have hdiag :
        (∑ j : Fin (N - 1), (α j * (α j - 1) : ℂ) *
          ((G.s j (γ ε) : ℂ) ^ (α j - 2) *
            ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) *
          dAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) *
          conj (dAt (cplx (G.s j)) (γ ε) (G.E b (γ ε)))) =
        if a = b then
          (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 2) *
            (((α b * (α b - 1) : ℝ) * v b ^ (α b - 2) *
              ∏ m ∈ Finset.univ.erase b, v m ^ α m : ℝ) : ℂ)
        else 0 := by
      simp only [G.dAt_s_E]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, map_one, mul_one]; exact h_mono2_diag_eval ε α a
        · intro j _ hja; simp [hja]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hja : j = a
        · subst hja; simp [hab]
        · simp [hja]
    have hoff :
        (∑ j : Fin (N - 1), ∑ l ∈ Finset.univ.erase j, (α j * α l : ℂ) *
          ((G.s j (γ ε) : ℂ) ^ (α j - 1) * (G.s l (γ ε) : ℂ) ^ (α l - 1) *
            ∏ m ∈ (Finset.univ.erase j).erase l, (G.s m (γ ε) : ℂ) ^ α m) *
          dAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) *
          conj (dAt (cplx (G.s l)) (γ ε) (G.E b (γ ε)))) =
        if a = b then 0 else
          (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 2) *
            (((α a * α b : ℝ) * v a ^ (α a - 1) * v b ^ (α b - 1) *
              ∏ m ∈ (Finset.univ.erase a).erase b, v m ^ α m : ℝ) : ℂ) := by
      simp only [G.dAt_s_E]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l hl => ?_
        by_cases hja : j = a
        · subst hja; simp [(Finset.mem_erase.mp hl).1]
        · simp [hja]
      · simp only [hab, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · have hb_mem : b ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
          rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, map_one, mul_one]
            exact h_mono2_off_eval ε α a b hb_mem
          · intro l _ hlb; simp [hlb]
          · intro hnot; exact False.elim (hnot hb_mem)
        · intro j _ hja
          refine Finset.sum_eq_zero fun l _ => by simp [hja]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
    rw [hs1, hdiag, hoff, fderiv_fderiv_mono_single α v a b]
    by_cases hab : a = b <;> simp [hab]
  have hP_hess_single :
      fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
        (Pi.single a (1 : ℝ)) =
        ∑ α ∈ S_k, MvPolynomial.eval t₀ (c α) *
          fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
            fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
              (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) := by
    have hfn : (fun u : Fin (N - 1) → ℝ => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) =
        fun u => ∑ α ∈ S_k, MvPolynomial.eval t₀ (c α) *
          fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
            (Pi.single b (1 : ℝ)) := by
      funext u
      have hdiff : ∀ α ∈ S_k,
          DifferentiableAt ℝ (fun y : Fin (N - 1) → ℝ =>
            MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), y m ^ α m) u := fun α _ =>
        (differentiableAt_finset_prod Finset.univ fun m _ =>
          (differentiableAt_apply m u).pow (α m)).const_mul _
      rw [show prop4P S_k c t₀ = fun y => ∑ α ∈ S_k,
          MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), y m ^ α m from rfl]
      rw [fderiv_finset_sum_apply S_k _ u (Pi.single b 1) hdiff]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hprod_diff : DifferentiableAt ℝ (fun y : Fin (N - 1) → ℝ =>
          ∏ m : Fin (N - 1), y m ^ α m) u :=
        differentiableAt_finset_prod Finset.univ fun m _ => (differentiableAt_apply m u).pow (α m)
      rw [fderiv_const_mul hprod_diff, smul_apply, smul_eq_mul]
    rw [hfn]
    have hmono_eq : ∀ α : Fin (N - 1) → ℕ,
        (fun u : Fin (N - 1) → ℝ =>
          fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
            (Pi.single b (1 : ℝ))) =
          fun u => (α b : ℝ) * u b ^ (α b - 1) * ∏ l ∈ Finset.univ.erase b, u l ^ α l :=
      fun α => funext fun u => fderiv_mono_single α u b
    have hdiff_mono : ∀ α : Fin (N - 1) → ℕ, DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
        fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
          (Pi.single b (1 : ℝ))) v := by
      intro α; rw [hmono_eq α]
      exact ((differentiableAt_apply b v).pow _).const_mul _ |>.mul
        (differentiableAt_finset_prod (Finset.univ.erase b) fun l _ => (differentiableAt_apply l v).pow _)
    have hdiff2 : ∀ α ∈ S_k,
        DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
          MvPolynomial.eval t₀ (c α) *
            fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
              (Pi.single b (1 : ℝ))) v := fun α _ => (hdiff_mono α).const_mul _
    rw [fderiv_finset_sum_apply S_k _ v (Pi.single a 1) hdiff2]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [fderiv_const_mul (hdiff_mono α), smul_apply, smul_eq_mul]
  have hterm : ∀ α ∈ S, ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α) *
          ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)) -
        (ε : ℂ) ^ (k - 2) *
          (if ∑ j : Fin (N - 1), α j = k then
            (MvPolynomial.eval t₀ (c α) *
              fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
                fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
                  (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) : ℂ)
          else 0)‖ ≤ M * ε ^ (k - 1) := by
    intro α hαS
    by_cases hlt : ∑ j : Fin (N - 1), α j < k
    · have hc0 : c α = 0 := hmin α hαS hlt
      have hfn0 : (fun y : Cn N => MvPolynomial.eval (G.tVec y) (c α) *
          ∏ j : Fin (N - 1), G.s j y ^ α j) = fun _ => 0 := by funext y; simp [hc0]
      refine ⟨0, le_rfl, fun ε _ => ?_⟩
      rw [hfn0, leviAt_cplx_const]
      have hne : ∑ j : Fin (N - 1), α j ≠ k := by omega
      simp [hne]
    · have hk_le : k ≤ ∑ j : Fin (N - 1), α j := not_lt.mp hlt
      have hdeg1_ge : k - 1 ≤ (∑ j : Fin (N - 1), α j) - 1 := by omega
      have hdeg_ge : k - 1 ≤ ∑ j : Fin (N - 1), α j := by omega
      have hC_cd2 : ∀ w, ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (G.tVec y) (c α)) w :=
        fun w => ((hC_cd α).of_le (by simp)).contDiffAt
      have hM_cd2 : ∀ w, ContDiffAt ℝ 2 (fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) w :=
        fun w => ((hM_cd α).of_le (by simp)).contDiffAt
      have hb_s : ∀ j : Fin (N - 1), ∃ B ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ‖((MvPolynomial.eval t₀ (c α) : ℂ) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ)) *
            leviAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))‖ ≤ B := by
        intro j
        obtain ⟨B0, hB0, hBb⟩ := contDiff_ray_bounded
          ((contDiff_leviAt_cplx (G.contDiff_s j) (hE_cd a) (hE_cd b)).of_le (by simp)) hγ_cd1
        refine ⟨‖(MvPolynomial.eval t₀ (c α) : ℂ) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ)‖ * B0,
          mul_nonneg (norm_nonneg _) hB0, fun ε hε => ?_⟩
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hBb ε hε) (norm_nonneg _)
      choose Bs hBs0 hBsb using hb_s
      have h_term1_rem : ∃ M1 ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ‖(MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
            (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
              (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
              leviAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))‖ ≤ M1 * ε ^ (k - 1) := by
        refine ⟨∑ j : Fin (N - 1), Bs j, Finset.sum_nonneg fun j _ => hBs0 j, fun ε hε => ?_⟩
        rw [Finset.mul_sum]
        calc ‖∑ j : Fin (N - 1), (MvPolynomial.eval t₀ (c α) : ℂ) *
                ((ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                  leviAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)))‖
            ≤ ∑ j : Fin (N - 1), ‖(ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
                ((MvPolynomial.eval t₀ (c α) : ℂ) *
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                  leviAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)))‖ := by
              refine (norm_sum_le _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun j _ => congrArg norm (by ring)
          _ ≤ ∑ j : Fin (N - 1), Bs j * ε ^ (k - 1) :=
              Finset.sum_le_sum fun j _ => bigO_pow_bound hdeg1_ge (hBs0 j) (hBsb j) ε hε
          _ = (∑ j : Fin (N - 1), Bs j) * ε ^ (k - 1) := (Finset.sum_mul _ _ _).symm
      obtain ⟨B_C, hBC0, hBCb⟩ := contDiff_ray_bounded
        ((contDiff_leviAt_cplx (hC_cd α) (hE_cd a) (hE_cd b)).of_le (by simp)) hγ_cd1
      have h_term2_rem : ∃ M2 ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ‖(∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
            leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
              (G.E a (γ ε)) (G.E b (γ ε))‖ ≤ M2 * ε ^ (k - 1) := by
        refine ⟨‖∏ j : Fin (N - 1), (v j : ℂ) ^ α j‖ * B_C,
          mul_nonneg (norm_nonneg _) hBC0, fun ε hε => ?_⟩
        rw [h_mono_eval, mul_assoc]
        have hf_bd : ∀ ε' ∈ Set.Ioc (0 : ℝ) 1,
            ‖(∏ j : Fin (N - 1), (v j : ℂ) ^ α j) *
              leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε')
                (G.E a (γ ε')) (G.E b (γ ε'))‖ ≤
              ‖∏ j : Fin (N - 1), (v j : ℂ) ^ α j‖ * B_C := fun ε' hε' => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hBCb ε' hε') (norm_nonneg _)
        exact bigO_pow_bound hdeg_ge (mul_nonneg (norm_nonneg _) hBC0) hf_bd ε hε
      obtain ⟨Bd1, hBd1_0, hBd1_b⟩ := contDiff_ray_bounded
        ((contDiff_dAt_cplx (hC_cd α) (hE_cd a)).of_le (by simp)) hγ_cd1
      obtain ⟨Bd2, hBd2_0, hBd2_b⟩ := contDiff_ray_bounded
        ((contDiff_dAt_cplx (hC_cd α) (hE_cd b)).of_le (by simp)) hγ_cd1
      have h_term3_rem : ∃ M3 ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ‖dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E a (γ ε)) *
            conj (dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε)
              (G.E b (γ ε)))‖ ≤ M3 * ε ^ (k - 1) := by
        let cb : ℂ := (((α b : ℝ) * v b ^ (α b - 1) *
          ∏ m ∈ Finset.univ.erase b, v m ^ α m : ℝ) : ℂ)
        refine ⟨Bd1 * ‖cb‖, mul_nonneg hBd1_0 (norm_nonneg _), fun ε hε => ?_⟩
        rw [h_M_dAt_E α b ε, map_mul, map_pow, Complex.conj_ofReal]
        have hcb : conj cb = cb := Complex.conj_ofReal _
        rw [show dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E a (γ ε)) *
            ((ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) * conj cb) =
            (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
              (dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E a (γ ε)) * cb) by
          rw [hcb]; ring]
        have hf_bd : ∀ ε' ∈ Set.Ioc (0 : ℝ) 1,
            ‖dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε') (G.E a (γ ε')) * cb‖ ≤
              Bd1 * ‖cb‖ := fun ε' hε' => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hBd1_b ε' hε') (norm_nonneg _)
        exact bigO_pow_bound hdeg1_ge (mul_nonneg hBd1_0 (norm_nonneg _)) hf_bd ε hε
      have h_term4_rem : ∃ M4 ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ‖conj (dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E b (γ ε))) *
            dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε)
              (G.E a (γ ε))‖ ≤ M4 * ε ^ (k - 1) := by
        let ca : ℂ := (((α a : ℝ) * v a ^ (α a - 1) *
          ∏ m ∈ Finset.univ.erase a, v m ^ α m : ℝ) : ℂ)
        refine ⟨Bd2 * ‖ca‖, mul_nonneg hBd2_0 (norm_nonneg _), fun ε hε => ?_⟩
        rw [h_M_dAt_E α a ε]
        rw [show conj (dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E b (γ ε))) *
            ((ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) * ca) =
            (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
              (conj (dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E b (γ ε))) * ca) by
          ring]
        have hf_bd : ∀ ε' ∈ Set.Ioc (0 : ℝ) 1,
            ‖conj (dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε') (G.E b (γ ε'))) * ca‖ ≤
              Bd2 * ‖ca‖ := fun ε' hε' => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (hBd2_b ε' hε') (norm_nonneg _)
        exact bigO_pow_bound hdeg1_ge (mul_nonneg hBd2_0 (norm_nonneg _)) hf_bd ε hε
      obtain ⟨M1, hM1_0, hM1_b⟩ := h_term1_rem
      obtain ⟨M2, hM2_0, hM2_b⟩ := h_term2_rem
      obtain ⟨M3, hM3_0, hM3_b⟩ := h_term3_rem
      obtain ⟨M4, hM4_0, hM4_b⟩ := h_term4_rem
      let L2 : ℂ := (MvPolynomial.eval t₀ (c α) : ℂ) *
        (fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
          fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
            (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) : ℂ)
      by_cases hdeg : ∑ j : Fin (N - 1), α j = k
      · refine ⟨M1 + M2 + M3 + M4, by linarith, fun ε hε => ?_⟩
        simp only [hdeg, ↓reduceIte]
        rw [leviAt_cplx_mul (hC_cd2 (γ ε)) (hM_cd2 (γ ε)) (G.E a (γ ε)) (G.E b (γ ε)),
          hγ_t ε, h_M_levi_EE α ε, hdeg]
        have hdiff_eq :
            ((MvPolynomial.eval t₀ (c α) : ℂ) *
                ((∑ j : Fin (N - 1), (ε : ℂ) ^ (k - 1) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                    leviAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))) +
                  (ε : ℂ) ^ (k - 2) *
                    (fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
                      fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
                        (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) : ℂ)) +
              ((∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
                leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                  (G.E a (γ ε)) (G.E b (γ ε))) +
              dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E a (γ ε)) *
                conj (dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε)
                  (G.E b (γ ε))) +
              conj (dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E b (γ ε))) *
                dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E a (γ ε))) -
            (ε : ℂ) ^ (k - 2) *
              ((MvPolynomial.eval t₀ (c α) *
                fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
                  fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
                    (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) : ℝ) : ℂ) =
            ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
              (ε : ℂ) ^ (k - 1) *
                (((α j : ℝ) * v j ^ (α j - 1) *
                  ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                leviAt (cplx (G.s j)) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))) +
            ((∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
              leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                (G.E a (γ ε)) (G.E b (γ ε))) +
            dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E a (γ ε)) *
              conj (dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε)
                (G.E b (γ ε))) +
            conj (dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E b (γ ε))) *
              dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E a (γ ε)) := by
          push_cast; ring
        have hM1' := hM1_b ε hε
        rw [hdeg] at hM1'
        simp only [Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_mul] at hM1' hdiff_eq ⊢
        rw [hdiff_eq]
        refine (norm_add4_le _ _ _ _).trans ?_
        refine (add_le_add (add_le_add (add_le_add hM1' (hM2_b ε hε)) (hM3_b ε hε))
          (hM4_b ε hε)).trans_eq ?_
        ring
      · have hdeg2_ge : k - 1 ≤ (∑ j : Fin (N - 1), α j) - 2 := by omega
        refine ⟨M1 + M2 + M3 + M4 + ‖L2‖, by positivity, fun ε hε => ?_⟩
        simp only [hdeg, ↓reduceIte, mul_zero, sub_zero]
        rw [leviAt_cplx_mul (hC_cd2 (γ ε)) (hM_cd2 (γ ε)) (G.E a (γ ε)) (G.E b (γ ε)),
          hγ_t ε, h_M_levi_EE α ε]
        have hL2_bd : ‖(MvPolynomial.eval t₀ (c α) : ℂ) *
            ((ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 2) *
              (fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
                fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
                  (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) : ℂ))‖ ≤ ‖L2‖ * ε ^ (k - 1) := by
          rw [show (MvPolynomial.eval t₀ (c α) : ℂ) *
              ((ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 2) *
                (fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
                  fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
                    (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) : ℂ)) =
              (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 2) * L2 by dsimp [L2]; ring]
          exact bigO_pow_bound hdeg2_ge (norm_nonneg _) (fun _ _ => le_rfl) ε hε
        simp only [Complex.ofReal_prod, Complex.ofReal_pow, mul_add]
        refine (norm_add5_le _ _ _ _ _).trans ?_
        refine (add_le_add (add_le_add (add_le_add (add_le_add (hM1_b ε hε) hL2_bd) (hM2_b ε hε))
          (hM3_b ε hε)) (hM4_b ε hε)).trans_eq ?_
        ring
  obtain ⟨M, hM0, hMb⟩ := bigO_sum S
    (fun α ε => leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α) *
      ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)))
    (fun α => if ∑ j : Fin (N - 1), α j = k then
      (MvPolynomial.eval t₀ (c α) *
        fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
          fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
            (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) : ℂ)
    else 0)
    (k - 2)
    (fun α hα =>
      let ⟨M', hM0', hMb'⟩ := hterm α hα
      have hk1 : (k - 2) + 1 = k - 1 := by omega
      ⟨M', hM0', fun ε hε => by rw [hk1]; exact hMb' ε hε⟩)
  refine ⟨M, hM0, fun ε hε => ?_⟩
  have hk1 : (k - 2) + 1 = k - 1 := by omega
  have hMb' := hMb ε hε
  rw [hk1, ← hψ_split (γ ε) (G.E a (γ ε)) (G.E b (γ ε))] at hMb'
  have hsum_L :
      (∑ α ∈ S, if ∑ j : Fin (N - 1), α j = k then
        (MvPolynomial.eval t₀ (c α) *
          fderiv ℝ (fun u : Fin (N - 1) → ℝ =>
            fderiv ℝ (fun y : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), y m ^ α m) u
              (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ)) : ℂ)
      else 0) =
      (fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
        (Pi.single a (1 : ℝ)) : ℂ) := by
    rw [← Finset.sum_filter, hP_hess_single, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ => ?_; push_cast; rfl
  rw [hsum_L] at hMb'
  exact hMb'

private theorem prop4_step7b {N : ℕ} (G : GraphData N) {ψ : Cn N → ℝ}
    {S : Finset (Fin (N - 1) → ℕ)}
    {c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ}
    (h_exp_w : ∀ w : Cn N,
      ψ w = ∑ α ∈ S, MvPolynomial.eval (G.tVec w) (c α) * ∏ j : Fin (N - 1), G.s j w ^ α j)
    {k : ℕ} (hk : 2 ≤ k)
    (hmin : ∀ α ∈ S, (∑ j : Fin (N - 1), α j) < k → c α = 0)
    (t₀ : Fin (N + 1) → ℝ) (v : Fin (N - 1) → ℝ) :
    let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
    let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
    ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      |(leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε))).re -
        ε ^ (k - 1) * fderiv ℝ (prop4P S_k c t₀) v (G.lamVec (G.thetaInv (0, t₀)))| ≤ M * ε ^ k := by
  intro S_k γ
  have hγ_cd : ContDiff ℝ ∞ γ :=
    G.contDiff_thetaInv.comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const)
  have hγ_cd1 : ContDiff ℝ 1 γ := hγ_cd.of_le (by simp)
  have hγ_zero : γ 0 = G.thetaInv (0, t₀) := by simp [γ]
  have hγ_s : ∀ (ε : ℝ) (j : Fin (N - 1)), G.s j (γ ε) = ε * v j := by
    intro ε j; simp [γ, G.s_thetaInv]
  have hγ_t : ∀ ε : ℝ, G.tVec (γ ε) = t₀ := by
    intro ε; funext l; exact G.t_thetaInv (ε • v) t₀ l
  have hC_cd : ∀ α : Fin (N - 1) → ℕ,
      ContDiff ℝ ∞ (fun y : Cn N => MvPolynomial.eval (G.tVec y) (c α)) := fun α =>
    (contDiff_mvPoly_eval (c α)).comp (contDiff_pi.mpr fun l => G.contDiff_t l)
  have hM_cd : ∀ α : Fin (N - 1) → ℕ,
      ContDiff ℝ ∞ (fun y : Cn N => ∏ j : Fin (N - 1), G.s j y ^ α j) := fun α =>
    contDiff_prod fun j _ => (G.contDiff_s j).pow (α j)
  have hE0_cd : ContDiff ℝ ∞ G.E0 := contDiffOn_univ.mp G.contDiffOn_E0
  have hψ_split : ∀ (w A B : Cn N),
      leviAt (cplx ψ) w A B = ∑ α ∈ S,
        leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α) *
          ∏ j : Fin (N - 1), G.s j y ^ α j) w A B := by
    intro w A B
    have hfn : ψ = fun y => ∑ α ∈ S,
        MvPolynomial.eval (G.tVec y) (c α) * ∏ j : Fin (N - 1), G.s j y ^ α j :=
      funext h_exp_w
    conv_lhs => rw [hfn]
    exact leviAt_cplx_finset_sum S _ (fun α _ =>
      ((hC_cd α).of_le (by simp) |>.mul ((hM_cd α).of_le (by simp))).contDiffAt) A B
  have h_mono_eval : ∀ (ε : ℝ) (α : Fin (N - 1) → ℕ),
      (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) =
        (ε : ℂ) ^ (∑ j : Fin (N - 1), α j) * ∏ j : Fin (N - 1), (v j : ℂ) ^ α j := by
    intro ε α
    have h1 : (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) =
        ((∏ j : Fin (N - 1), (ε * v j) ^ α j : ℝ) : ℂ) := by
      simp only [hγ_s, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_mul]
    rw [h1, prod_smul_pow]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod]
  have h_mono1_eval : ∀ (ε : ℝ) (α : Fin (N - 1) → ℕ) (j : Fin (N - 1)),
      (α j : ℂ) * ((G.s j (γ ε) : ℂ) ^ (α j - 1) *
        ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) =
        (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
          (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) := by
    intro ε α j
    by_cases hj0 : α j = 0
    · simp [hj0]
    · have hj1 : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr hj0
      have hdeg : (α j - 1) + ∑ m ∈ Finset.univ.erase j, α m = (∑ i : Fin (N - 1), α i) - 1 := by
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (N - 1))) α (Finset.mem_univ j)
        omega
      have hs1 : (G.s j (γ ε) : ℂ) ^ (α j - 1) =
          (ε : ℂ) ^ (α j - 1) * (v j : ℂ) ^ (α j - 1) := by rw [hγ_s]; push_cast; ring
      have hs2 : (∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) =
          (ε : ℂ) ^ (∑ m ∈ Finset.univ.erase j, α m) *
            ∏ m ∈ Finset.univ.erase j, (v m : ℂ) ^ α m := by
        have hreal : (∏ m ∈ Finset.univ.erase j, (G.s m (γ ε)) ^ α m) =
            ε ^ (∑ m ∈ Finset.univ.erase j, α m) * ∏ m ∈ Finset.univ.erase j, v m ^ α m := by
          simpa [hγ_s] using prod_smul_pow (Finset.univ.erase j) ε v α
        simpa [Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_mul] using
          congrArg (fun r : ℝ => (r : ℂ)) hreal
      rw [hs1, hs2, ← hdeg, pow_add]; push_cast; ring
  have h_M_dAt_E0 : ∀ (α : Fin (N - 1) → ℕ) (w : Cn N),
      dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) w (G.E0 w) = 0 := by
    intro α w
    rw [dAt_cplx_finset_prod Finset.univ (fun j _ =>
      ((G.contDiff_s (k := ∞) j).pow (α j)).differentiable (by simp) |>.differentiableAt)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dAt_cplx_pow (((G.contDiff_s (k := ∞) i).differentiable (by simp)).differentiableAt)
      (α i) (G.E0 w), G.dAt_s_E0 i w]
    simp
  have h_M_levi_E0E0 : ∀ (α : Fin (N - 1) → ℕ) (ε : ℝ),
      leviAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε)
          (G.E0 (γ ε)) (G.E0 (γ ε)) =
        ∑ j : Fin (N - 1),
          (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
            (G.lam j (γ ε) : ℂ) := by
    intro α ε
    rw [prop4_step6 G α (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε))]
    have h1_eq :
        (∑ j : Fin (N - 1), (α j : ℂ) *
          ((G.s j (γ ε) : ℂ) ^ (α j - 1) *
            ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) *
          leviAt (cplx (G.s j)) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε))) =
        ∑ j : Fin (N - 1),
          (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
            (G.lam j (γ ε) : ℂ) :=
      Finset.sum_congr rfl fun j _ => by rw [h_mono1_eval ε α j, ← G.coe_lam j (γ ε)]
    have h2_0 :
        (∑ j : Fin (N - 1), (α j * (α j - 1) : ℂ) *
          ((G.s j (γ ε) : ℂ) ^ (α j - 2) *
            ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) *
          dAt (cplx (G.s j)) (γ ε) (G.E0 (γ ε)) *
          conj (dAt (cplx (G.s j)) (γ ε) (G.E0 (γ ε)))) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [G.dAt_s_E0 j (γ ε)]
    have h3_0 :
        (∑ j : Fin (N - 1), ∑ l ∈ Finset.univ.erase j, (α j * α l : ℂ) *
          ((G.s j (γ ε) : ℂ) ^ (α j - 1) * (G.s l (γ ε) : ℂ) ^ (α l - 1) *
            ∏ m ∈ (Finset.univ.erase j).erase l, (G.s m (γ ε) : ℂ) ^ α m) *
          dAt (cplx (G.s j)) (γ ε) (G.E0 (γ ε)) *
          conj (dAt (cplx (G.s l)) (γ ε) (G.E0 (γ ε)))) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
        simp [G.dAt_s_E0 j (γ ε)]
    rw [h1_eq, h2_0, h3_0, add_zero, add_zero]
  have hP_fderiv_single : ∀ j : Fin (N - 1),
      fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) =
        ∑ α ∈ S_k, MvPolynomial.eval t₀ (c α) *
          ((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m) := by
    intro j
    have hdiff : ∀ α ∈ S_k,
        DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
          MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), u m ^ α m) v := fun α _ =>
      (differentiableAt_finset_prod Finset.univ fun m _ =>
        (differentiableAt_apply m v).pow (α m)).const_mul _
    rw [show prop4P S_k c t₀ = fun u => ∑ α ∈ S_k,
        MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), u m ^ α m from rfl]
    rw [fderiv_finset_sum_apply S_k _ v (Pi.single j 1) hdiff]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hprod_diff : DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
        ∏ m : Fin (N - 1), u m ^ α m) v :=
      differentiableAt_finset_prod Finset.univ fun m _ => (differentiableAt_apply m v).pow (α m)
    rw [fderiv_const_mul hprod_diff, smul_apply, smul_eq_mul, fderiv_mono_single α v j]
  have hterm : ∀ α ∈ S, ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α) *
          ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε)) -
        (ε : ℂ) ^ (k - 1) *
          (if ∑ j : Fin (N - 1), α j = k then
            (MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
              (((α j : ℝ) * v j ^ (α j - 1) *
                ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                (G.lam j (G.thetaInv (0, t₀)) : ℂ)
          else 0)‖ ≤ M * ε ^ k := by
    intro α hαS
    by_cases hlt : ∑ j : Fin (N - 1), α j < k
    · have hc0 : c α = 0 := hmin α hαS hlt
      have hfn0 : (fun y : Cn N => MvPolynomial.eval (G.tVec y) (c α) *
          ∏ j : Fin (N - 1), G.s j y ^ α j) = fun _ => 0 := by funext y; simp [hc0]
      refine ⟨0, le_rfl, fun ε _ => ?_⟩
      rw [hfn0, leviAt_cplx_const]
      have hne : ∑ j : Fin (N - 1), α j ≠ k := by omega
      simp [hne]
    · have hk_le : k ≤ ∑ j : Fin (N - 1), α j := not_lt.mp hlt
      have hdeg_ge : k ≤ ∑ j : Fin (N - 1), α j := hk_le
      have hC_cd2 : ∀ w, ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (G.tVec y) (c α)) w :=
        fun w => ((hC_cd α).of_le (by simp)).contDiffAt
      have hM_cd2 : ∀ w, ContDiffAt ℝ 2 (fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) w :=
        fun w => ((hM_cd α).of_le (by simp)).contDiffAt
      obtain ⟨B_C, hBC0, hBCb⟩ := contDiff_ray_bounded
        ((contDiff_leviAt_cplx (hC_cd α) hE0_cd hE0_cd).of_le (by simp)) hγ_cd1
      have h_term2_rem : ∃ M2 ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ‖(∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
            leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
              (G.E0 (γ ε)) (G.E0 (γ ε))‖ ≤ M2 * ε ^ k := by
        refine ⟨‖∏ j : Fin (N - 1), (v j : ℂ) ^ α j‖ * B_C,
          mul_nonneg (norm_nonneg _) hBC0, fun ε hε => ?_⟩
        rw [h_mono_eval, mul_assoc]
        have hf_bd : ∀ ε' ∈ Set.Ioc (0 : ℝ) 1,
            ‖(∏ j : Fin (N - 1), (v j : ℂ) ^ α j) *
              leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε')
                (G.E0 (γ ε')) (G.E0 (γ ε'))‖ ≤
              ‖∏ j : Fin (N - 1), (v j : ℂ) ^ α j‖ * B_C := fun ε' hε' => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hBCb ε' hε') (norm_nonneg _)
        exact bigO_pow_bound hdeg_ge (mul_nonneg (norm_nonneg _) hBC0) hf_bd ε hε
      obtain ⟨M2, hM2_0, hM2_b⟩ := h_term2_rem
      have hlam_cd : ∀ j : Fin (N - 1), ContDiff ℝ 1 (fun w => (G.lam j w : ℂ)) := by
        intro j
        have hcd : ContDiff ℝ ∞ (fun w => leviAt (cplx (G.s j)) w (G.E0 w) (G.E0 w)) :=
          contDiff_leviAt_cplx (G.contDiff_s j) hE0_cd hE0_cd
        have heq : (fun w => (G.lam j w : ℂ)) =
            fun w => leviAt (cplx (G.s j)) w (G.E0 w) (G.E0 w) :=
          funext fun w => G.coe_lam j w
        rw [heq]; exact hcd.of_le (by simp)
      by_cases hdeg : ∑ j : Fin (N - 1), α j = k
      · have h_lip : ∀ j : Fin (N - 1), ∃ L ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
            ‖(G.lam j (γ ε) : ℂ) - (G.lam j (G.thetaInv (0, t₀)) : ℂ)‖ ≤ L * ε := by
          intro j
          obtain ⟨L, hL0, hLb⟩ := contDiff_ray_lipschitz (hlam_cd j) hγ_cd1
          refine ⟨L, hL0, fun ε hε => ?_⟩
          simpa [hγ_zero] using hLb ε hε
        choose L hL0 hLb using h_lip
        let coeff : Fin (N - 1) → ℂ := fun j =>
          (MvPolynomial.eval t₀ (c α) : ℂ) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ)
        let M1 : ℝ := ∑ j : Fin (N - 1), ‖coeff j‖ * L j
        refine ⟨M1 + M2, add_nonneg (Finset.sum_nonneg fun j _ =>
            mul_nonneg (norm_nonneg _) (hL0 j)) hM2_0, fun ε hε => ?_⟩
        simp only [hdeg, ↓reduceIte]
        rw [leviAt_cplx_mul (hC_cd2 (γ ε)) (hM_cd2 (γ ε)) (G.E0 (γ ε)) (G.E0 (γ ε)),
          hγ_t ε, h_M_levi_E0E0 α ε, h_M_dAt_E0 α (γ ε), hdeg]
        have hdiff_eq :
            ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                (ε : ℂ) ^ (k - 1) *
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * (G.lam j (γ ε) : ℂ) +
              (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
                leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                  (G.E0 (γ ε)) (G.E0 (γ ε)) +
              dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E0 (γ ε)) * conj 0 +
              conj (dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E0 (γ ε))) * 0) -
            (ε : ℂ) ^ (k - 1) * ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
              (((α j : ℝ) * v j ^ (α j - 1) *
                ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                (G.lam j (G.thetaInv (0, t₀)) : ℂ)) =
            (∑ j : Fin (N - 1),
              (ε : ℂ) ^ (k - 1) *
                (coeff j * ((G.lam j (γ ε) : ℂ) - (G.lam j (G.thetaInv (0, t₀)) : ℂ)))) +
            (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
              leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                (G.E0 (γ ε)) (G.E0 (γ ε)) := by
          simp only [map_zero, mul_zero, add_zero]
          have hsum_d :
              ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (ε : ℂ) ^ (k - 1) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * (G.lam j (γ ε) : ℂ) -
                (ε : ℂ) ^ (k - 1) * ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                    (G.lam j (G.thetaInv (0, t₀)) : ℂ))) =
              ∑ j : Fin (N - 1),
                (ε : ℂ) ^ (k - 1) *
                  (coeff j * ((G.lam j (γ ε) : ℂ) - (G.lam j (G.thetaInv (0, t₀)) : ℂ))) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by dsimp [coeff]; ring
          have hreord :
              ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (ε : ℂ) ^ (k - 1) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * (G.lam j (γ ε) : ℂ) +
                (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
                  leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                    (G.E0 (γ ε)) (G.E0 (γ ε))) -
              (ε : ℂ) ^ (k - 1) * ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                (((α j : ℝ) * v j ^ (α j - 1) *
                  ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                  (G.lam j (G.thetaInv (0, t₀)) : ℂ)) =
              ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (ε : ℂ) ^ (k - 1) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * (G.lam j (γ ε) : ℂ) -
                (ε : ℂ) ^ (k - 1) * ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                    (G.lam j (G.thetaInv (0, t₀)) : ℂ))) +
              (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
                leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                  (G.E0 (γ ε)) (G.E0 (γ ε)) := by ring
          rw [hreord, hsum_d]
        simp only [Complex.ofReal_prod, Complex.ofReal_pow] at hdiff_eq ⊢
        rw [hdiff_eq]
        have h1_bd :
            ‖∑ j : Fin (N - 1), (ε : ℂ) ^ (k - 1) *
                (coeff j * ((G.lam j (γ ε) : ℂ) - (G.lam j (G.thetaInv (0, t₀)) : ℂ)))‖ ≤
              M1 * ε ^ k := by
          calc ‖∑ j : Fin (N - 1), (ε : ℂ) ^ (k - 1) *
                  (coeff j * ((G.lam j (γ ε) : ℂ) - (G.lam j (G.thetaInv (0, t₀)) : ℂ)))‖
              ≤ ∑ j : Fin (N - 1), ‖(ε : ℂ) ^ (k - 1) *
                  (coeff j * ((G.lam j (γ ε) : ℂ) - (G.lam j (G.thetaInv (0, t₀)) : ℂ)))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ j : Fin (N - 1), (‖coeff j‖ * L j) * ε ^ k := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hε.1.le]
                have hkpow : ε ^ (k - 1) * ε = ε ^ k := by
                  have hk1 : k = (k - 1) + 1 := by omega
                  conv_rhs => rw [hk1, pow_succ]
                calc ε ^ (k - 1) * (‖coeff j‖ * ‖(G.lam j (γ ε) : ℂ) -
                        (G.lam j (G.thetaInv (0, t₀)) : ℂ)‖)
                    ≤ ε ^ (k - 1) * (‖coeff j‖ * (L j * ε)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (hLb j ε hε) (norm_nonneg _))
                        (pow_nonneg hε.1.le _)
                  _ = (‖coeff j‖ * L j) * (ε ^ (k - 1) * ε) := by ring
                  _ = (‖coeff j‖ * L j) * ε ^ k := by rw [hkpow]
            _ = M1 * ε ^ k := (Finset.sum_mul _ _ _).symm
        exact ((norm_add_le _ _).trans (add_le_add h1_bd (hM2_b ε hε))).trans_eq (by ring)
      · have hdeg1_ge : k ≤ (∑ j : Fin (N - 1), α j) - 1 := by omega
        have h_bd : ∀ j : Fin (N - 1), ∃ B ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
            ‖(MvPolynomial.eval t₀ (c α) : ℂ) *
              (((α j : ℝ) * v j ^ (α j - 1) *
                ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * (G.lam j (γ ε) : ℂ)‖ ≤ B := by
          intro j
          obtain ⟨B0, hB0, hBb⟩ := contDiff_ray_bounded (hlam_cd j) hγ_cd1
          refine ⟨‖(MvPolynomial.eval t₀ (c α) : ℂ) *
              (((α j : ℝ) * v j ^ (α j - 1) *
                ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ)‖ * B0,
            mul_nonneg (norm_nonneg _) hB0, fun ε hε => ?_⟩
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hBb ε hε) (norm_nonneg _)
        choose Bs hBs0 hBsb using h_bd
        refine ⟨(∑ j : Fin (N - 1), Bs j) + M2,
          add_nonneg (Finset.sum_nonneg fun j _ => hBs0 j) hM2_0, fun ε hε => ?_⟩
        simp only [hdeg, ↓reduceIte, mul_zero, sub_zero]
        rw [leviAt_cplx_mul (hC_cd2 (γ ε)) (hM_cd2 (γ ε)) (G.E0 (γ ε)) (G.E0 (γ ε)),
          hγ_t ε, h_M_levi_E0E0 α ε, h_M_dAt_E0 α (γ ε)]
        simp only [map_zero, mul_zero, add_zero, Complex.ofReal_prod, Complex.ofReal_pow]
        have h1_bd :
            ‖(MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * (G.lam j (γ ε) : ℂ)‖ ≤
              (∑ j : Fin (N - 1), Bs j) * ε ^ k := by
          rw [Finset.mul_sum]
          calc ‖∑ j : Fin (N - 1), (MvPolynomial.eval t₀ (c α) : ℂ) *
                  ((ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * (G.lam j (γ ε) : ℂ))‖
              ≤ ∑ j : Fin (N - 1), ‖(ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
                  ((MvPolynomial.eval t₀ (c α) : ℂ) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * (G.lam j (γ ε) : ℂ))‖ := by
                refine (norm_sum_le _ _).trans_eq ?_
                exact Finset.sum_congr rfl fun j _ => congrArg norm (by ring)
            _ ≤ ∑ j : Fin (N - 1), Bs j * ε ^ k :=
                Finset.sum_le_sum fun j _ => bigO_pow_bound hdeg1_ge (hBs0 j) (hBsb j) ε hε
            _ = (∑ j : Fin (N - 1), Bs j) * ε ^ k := (Finset.sum_mul _ _ _).symm
        exact ((norm_add_le _ _).trans (add_le_add h1_bd (hM2_b ε hε))).trans_eq (by ring)
  obtain ⟨M, hM0, hMb⟩ := bigO_sum S
    (fun α ε => leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α) *
      ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε)))
    (fun α => if ∑ j : Fin (N - 1), α j = k then
      (MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
        (((α j : ℝ) * v j ^ (α j - 1) *
          ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * (G.lam j (G.thetaInv (0, t₀)) : ℂ)
    else 0)
    (k - 1)
    (fun α hα =>
      let ⟨M', hM0', hMb'⟩ := hterm α hα
      have hk1 : (k - 1) + 1 = k := by omega
      ⟨M', hM0', fun ε hε => by rw [hk1]; exact hMb' ε hε⟩)
  refine ⟨M, hM0, fun ε hε => ?_⟩
  have hk1 : (k - 1) + 1 = k := by omega
  have hMb' := hMb ε hε
  rw [hk1, ← hψ_split (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε))] at hMb'
  have hsum_L :
      (∑ α ∈ S, if ∑ j : Fin (N - 1), α j = k then
        (MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
          (((α j : ℝ) * v j ^ (α j - 1) *
            ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
            (G.lam j (G.thetaInv (0, t₀)) : ℂ)
      else 0) =
      (fderiv ℝ (prop4P S_k c t₀) v (G.lamVec (G.thetaInv (0, t₀))) : ℂ) := by
    rw [← Finset.sum_filter]
    have hP_lam : fderiv ℝ (prop4P S_k c t₀) v (G.lamVec (G.thetaInv (0, t₀))) =
        ∑ j : Fin (N - 1), G.lam j (G.thetaInv (0, t₀)) *
          fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) := by
      have hlam_eq : G.lamVec (G.thetaInv (0, t₀)) =
          ∑ j : Fin (N - 1), G.lam j (G.thetaInv (0, t₀)) • Pi.single j (1 : ℝ) := by
        ext j; simp [GraphData.lamVec, Pi.single_apply]
      conv_lhs => rw [hlam_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul]
    rw [hP_lam]
    simp_rw [hP_fderiv_single]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_L] at hMb'
  have hre :
      |(leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε))).re -
        ε ^ (k - 1) * fderiv ℝ (prop4P S_k c t₀) v (G.lamVec (G.thetaInv (0, t₀)))| =
      |(leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε)) -
        (ε : ℂ) ^ (k - 1) *
          (fderiv ℝ (prop4P S_k c t₀) v (G.lamVec (G.thetaInv (0, t₀))) : ℂ)).re| := by
    congr 1
    rw [Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans hMb'

private theorem prop4_step7c {N : ℕ} (G : GraphData N) {ψ : Cn N → ℝ}
    {S : Finset (Fin (N - 1) → ℕ)}
    {c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ}
    (h_exp_w : ∀ w : Cn N,
      ψ w = ∑ α ∈ S, MvPolynomial.eval (G.tVec w) (c α) * ∏ j : Fin (N - 1), G.s j w ^ α j)
    {k : ℕ} (hk : 2 ≤ k)
    (hmin : ∀ α ∈ S, (∑ j : Fin (N - 1), α j) < k → c α = 0)
    (t₀ : Fin (N + 1) → ℝ) (v : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
    let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
    ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E b (γ ε)) -
        (ε : ℂ) ^ (k - 1) *
          (∑ j : Fin (N - 1), G.mu j b (G.thetaInv (0, t₀)) *
            (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ) +
           ∑ α ∈ S_k, G.E0.apply (cplx (fun y => MvPolynomial.eval (G.tVec y) (c α)))
              (G.thetaInv (0, t₀)) *
            (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v
              (Pi.single b (1 : ℝ)) : ℂ))‖ ≤ M * ε ^ k := by
  intro S_k γ
  have hγ_cd : ContDiff ℝ ∞ γ :=
    G.contDiff_thetaInv.comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const)
  have hγ_cd1 : ContDiff ℝ 1 γ := hγ_cd.of_le (by simp)
  have hγ_zero : γ 0 = G.thetaInv (0, t₀) := by simp [γ]
  have hγ_s : ∀ (ε : ℝ) (j : Fin (N - 1)), G.s j (γ ε) = ε * v j := by
    intro ε j; simp [γ, G.s_thetaInv]
  have hγ_t : ∀ ε : ℝ, G.tVec (γ ε) = t₀ := by
    intro ε; funext l; exact G.t_thetaInv (ε • v) t₀ l
  have hC_cd : ∀ α : Fin (N - 1) → ℕ,
      ContDiff ℝ ∞ (fun y : Cn N => MvPolynomial.eval (G.tVec y) (c α)) := fun α =>
    (contDiff_mvPoly_eval (c α)).comp (contDiff_pi.mpr fun l => G.contDiff_t l)
  have hM_cd : ∀ α : Fin (N - 1) → ℕ,
      ContDiff ℝ ∞ (fun y : Cn N => ∏ j : Fin (N - 1), G.s j y ^ α j) := fun α =>
    contDiff_prod fun j _ => (G.contDiff_s j).pow (α j)
  have hE_cd : ∀ e : Fin (N - 1), ContDiff ℝ ∞ (G.E e) :=
    fun e => contDiffOn_univ.mp (G.contDiffOn_E e)
  have hE0_cd : ContDiff ℝ ∞ G.E0 := contDiffOn_univ.mp G.contDiffOn_E0
  have hψ_split : ∀ (w A B : Cn N),
      leviAt (cplx ψ) w A B = ∑ α ∈ S,
        leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α) *
          ∏ j : Fin (N - 1), G.s j y ^ α j) w A B := by
    intro w A B
    have hfn : ψ = fun y => ∑ α ∈ S,
        MvPolynomial.eval (G.tVec y) (c α) * ∏ j : Fin (N - 1), G.s j y ^ α j :=
      funext h_exp_w
    conv_lhs => rw [hfn]
    exact leviAt_cplx_finset_sum S _ (fun α _ =>
      ((hC_cd α).of_le (by simp) |>.mul ((hM_cd α).of_le (by simp))).contDiffAt) A B
  have h_mono_eval : ∀ (ε : ℝ) (α : Fin (N - 1) → ℕ),
      (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) =
        (ε : ℂ) ^ (∑ j : Fin (N - 1), α j) * ∏ j : Fin (N - 1), (v j : ℂ) ^ α j := by
    intro ε α
    have h1 : (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) =
        ((∏ j : Fin (N - 1), (ε * v j) ^ α j : ℝ) : ℂ) := by
      simp only [hγ_s, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_mul]
    rw [h1, prod_smul_pow]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod]
  have h_mono1_eval : ∀ (ε : ℝ) (α : Fin (N - 1) → ℕ) (j : Fin (N - 1)),
      (α j : ℂ) * ((G.s j (γ ε) : ℂ) ^ (α j - 1) *
        ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) =
        (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
          (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) := by
    intro ε α j
    by_cases hj0 : α j = 0
    · simp [hj0]
    · have hj1 : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr hj0
      have hdeg : (α j - 1) + ∑ m ∈ Finset.univ.erase j, α m = (∑ i : Fin (N - 1), α i) - 1 := by
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (N - 1))) α (Finset.mem_univ j)
        omega
      have hs1 : (G.s j (γ ε) : ℂ) ^ (α j - 1) =
          (ε : ℂ) ^ (α j - 1) * (v j : ℂ) ^ (α j - 1) := by rw [hγ_s]; push_cast; ring
      have hs2 : (∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) =
          (ε : ℂ) ^ (∑ m ∈ Finset.univ.erase j, α m) *
            ∏ m ∈ Finset.univ.erase j, (v m : ℂ) ^ α m := by
        have hreal : (∏ m ∈ Finset.univ.erase j, (G.s m (γ ε)) ^ α m) =
            ε ^ (∑ m ∈ Finset.univ.erase j, α m) * ∏ m ∈ Finset.univ.erase j, v m ^ α m := by
          simpa [hγ_s] using prod_smul_pow (Finset.univ.erase j) ε v α
        simpa [Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_mul] using
          congrArg (fun r : ℝ => (r : ℂ)) hreal
      rw [hs1, hs2, ← hdeg, pow_add]; push_cast; ring
  have h_M_dAt_E : ∀ (α : Fin (N - 1) → ℕ) (ε : ℝ),
      dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E b (γ ε)) =
        (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
          (((α b : ℝ) * v b ^ (α b - 1) * ∏ m ∈ Finset.univ.erase b, v m ^ α m : ℝ) : ℂ) := by
    intro α ε
    rw [dAt_cplx_finset_prod Finset.univ (fun j _ =>
      ((G.contDiff_s (k := ∞) j).pow (α j)).differentiable (by simp) |>.differentiableAt)]
    have hterm_dAt : ∀ i : Fin (N - 1),
        (∏ l ∈ Finset.univ.erase i, ((G.s l (γ ε) ^ α l : ℝ) : ℂ)) *
          dAt (cplx fun y => G.s i y ^ α i) (γ ε) (G.E b (γ ε)) =
        if i = b then
          (α b : ℂ) * ((G.s b (γ ε) : ℂ) ^ (α b - 1) *
            ∏ m ∈ Finset.univ.erase b, (G.s m (γ ε) : ℂ) ^ α m)
        else 0 := by
      intro i
      rw [dAt_cplx_pow (((G.contDiff_s (k := ∞) i).differentiable (by simp)).differentiableAt)
        (α i) (G.E b (γ ε)), G.dAt_s_E i b (γ ε)]
      by_cases hi : i = b
      · subst hi; simp [Complex.ofReal_pow]; ring
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ => hterm_dAt i, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    exact h_mono1_eval ε α b
  have h_M_dAt_E0 : ∀ (α : Fin (N - 1) → ℕ) (w : Cn N),
      dAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) w (G.E0 w) = 0 := by
    intro α w
    rw [dAt_cplx_finset_prod Finset.univ (fun j _ =>
      ((G.contDiff_s (k := ∞) j).pow (α j)).differentiable (by simp) |>.differentiableAt)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dAt_cplx_pow (((G.contDiff_s (k := ∞) i).differentiable (by simp)).differentiableAt)
      (α i) (G.E0 w), G.dAt_s_E0 i w]
    simp
  have h_M_levi_E0Eb : ∀ (α : Fin (N - 1) → ℕ) (ε : ℝ),
      leviAt (cplx fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε)
          (G.E0 (γ ε)) (G.E b (γ ε)) =
        ∑ j : Fin (N - 1),
          (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
            G.mu j b (γ ε) := by
    intro α ε
    rw [prop4_step6 G α (γ ε) (G.E0 (γ ε)) (G.E b (γ ε))]
    have h1_eq :
        (∑ j : Fin (N - 1), (α j : ℂ) *
          ((G.s j (γ ε) : ℂ) ^ (α j - 1) *
            ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) *
          leviAt (cplx (G.s j)) (γ ε) (G.E0 (γ ε)) (G.E b (γ ε))) =
        ∑ j : Fin (N - 1),
          (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
            G.mu j b (γ ε) :=
      Finset.sum_congr rfl fun j _ => by rw [h_mono1_eval ε α j]; rfl
    have h2_0 :
        (∑ j : Fin (N - 1), (α j * (α j - 1) : ℂ) *
          ((G.s j (γ ε) : ℂ) ^ (α j - 2) *
            ∏ m ∈ Finset.univ.erase j, (G.s m (γ ε) : ℂ) ^ α m) *
          dAt (cplx (G.s j)) (γ ε) (G.E0 (γ ε)) *
          conj (dAt (cplx (G.s j)) (γ ε) (G.E b (γ ε)))) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [G.dAt_s_E0 j (γ ε)]
    have h3_0 :
        (∑ j : Fin (N - 1), ∑ l ∈ Finset.univ.erase j, (α j * α l : ℂ) *
          ((G.s j (γ ε) : ℂ) ^ (α j - 1) * (G.s l (γ ε) : ℂ) ^ (α l - 1) *
            ∏ m ∈ (Finset.univ.erase j).erase l, (G.s m (γ ε) : ℂ) ^ α m) *
          dAt (cplx (G.s j)) (γ ε) (G.E0 (γ ε)) *
          conj (dAt (cplx (G.s l)) (γ ε) (G.E b (γ ε)))) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
        simp [G.dAt_s_E0 j (γ ε)]
    rw [h1_eq, h2_0, h3_0, add_zero, add_zero]
  have hP_fderiv_single : ∀ j : Fin (N - 1),
      fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) =
        ∑ α ∈ S_k, MvPolynomial.eval t₀ (c α) *
          ((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m) := by
    intro j
    have hdiff : ∀ α ∈ S_k,
        DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
          MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), u m ^ α m) v := fun α _ =>
      (differentiableAt_finset_prod Finset.univ fun m _ =>
        (differentiableAt_apply m v).pow (α m)).const_mul _
    rw [show prop4P S_k c t₀ = fun u => ∑ α ∈ S_k,
        MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), u m ^ α m from rfl]
    rw [fderiv_finset_sum_apply S_k _ v (Pi.single j 1) hdiff]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hprod_diff : DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
        ∏ m : Fin (N - 1), u m ^ α m) v :=
      differentiableAt_finset_prod Finset.univ fun m _ => (differentiableAt_apply m v).pow (α m)
    rw [fderiv_const_mul hprod_diff, smul_apply, smul_eq_mul, fderiv_mono_single α v j]
  have hterm : ∀ α ∈ S, ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α) *
          ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E0 (γ ε)) (G.E b (γ ε)) -
        (ε : ℂ) ^ (k - 1) *
          (if ∑ j : Fin (N - 1), α j = k then
            (MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
              (((α j : ℝ) * v j ^ (α j - 1) *
                ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (G.thetaInv (0, t₀)) +
            G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀)) *
              (((α b : ℝ) * v b ^ (α b - 1) *
                ∏ m ∈ Finset.univ.erase b, v m ^ α m : ℝ) : ℂ)
          else 0)‖ ≤ M * ε ^ k := by
    intro α hαS
    by_cases hlt : ∑ j : Fin (N - 1), α j < k
    · have hc0 : c α = 0 := hmin α hαS hlt
      have hfn0 : (fun y : Cn N => MvPolynomial.eval (G.tVec y) (c α) *
          ∏ j : Fin (N - 1), G.s j y ^ α j) = fun _ => 0 := by funext y; simp [hc0]
      refine ⟨0, le_rfl, fun ε _ => ?_⟩
      rw [hfn0, leviAt_cplx_const]
      have hne : ∑ j : Fin (N - 1), α j ≠ k := by omega
      simp [hne]
    · have hk_le : k ≤ ∑ j : Fin (N - 1), α j := not_lt.mp hlt
      have hdeg_ge : k ≤ ∑ j : Fin (N - 1), α j := hk_le
      have hC_cd2 : ∀ w, ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (G.tVec y) (c α)) w :=
        fun w => ((hC_cd α).of_le (by simp)).contDiffAt
      have hM_cd2 : ∀ w, ContDiffAt ℝ 2 (fun y => ∏ j : Fin (N - 1), G.s j y ^ α j) w :=
        fun w => ((hM_cd α).of_le (by simp)).contDiffAt
      obtain ⟨B_C, hBC0, hBCb⟩ := contDiff_ray_bounded
        ((contDiff_leviAt_cplx (hC_cd α) hE0_cd (hE_cd b)).of_le (by simp)) hγ_cd1
      have h_term2_rem : ∃ M2 ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ‖(∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
            leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
              (G.E0 (γ ε)) (G.E b (γ ε))‖ ≤ M2 * ε ^ k := by
        refine ⟨‖∏ j : Fin (N - 1), (v j : ℂ) ^ α j‖ * B_C,
          mul_nonneg (norm_nonneg _) hBC0, fun ε hε => ?_⟩
        rw [h_mono_eval, mul_assoc]
        have hf_bd : ∀ ε' ∈ Set.Ioc (0 : ℝ) 1,
            ‖(∏ j : Fin (N - 1), (v j : ℂ) ^ α j) *
              leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε')
                (G.E0 (γ ε')) (G.E b (γ ε'))‖ ≤
              ‖∏ j : Fin (N - 1), (v j : ℂ) ^ α j‖ * B_C := fun ε' hε' => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hBCb ε' hε') (norm_nonneg _)
        exact bigO_pow_bound hdeg_ge (mul_nonneg (norm_nonneg _) hBC0) hf_bd ε hε
      obtain ⟨M2, hM2_0, hM2_b⟩ := h_term2_rem
      have hmu_cd : ∀ j : Fin (N - 1), ContDiff ℝ 1 (fun w => G.mu j b w) :=
        fun j => (contDiff_leviAt_cplx (G.contDiff_s j) hE0_cd (hE_cd b)).of_le (by simp)
      have hE0C_cd : ContDiff ℝ 1
          (fun w => G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) w) := by
        have heq : (fun w => G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) w) =
            fun w => dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) w (G.E0 w) := by
          funext w; rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
        rw [heq]; exact (contDiff_dAt_cplx (hC_cd α) hE0_cd).of_le (by simp)
      have hE0C_eq : ∀ w,
          dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) w (G.E0 w) =
            G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) w :=
        fun w => by rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
      let c_b : ℂ := (((α b : ℝ) * v b ^ (α b - 1) *
        ∏ m ∈ Finset.univ.erase b, v m ^ α m : ℝ) : ℂ)
      by_cases hdeg : ∑ j : Fin (N - 1), α j = k
      · have h_lip_mu : ∀ j : Fin (N - 1), ∃ L ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
            ‖G.mu j b (γ ε) - G.mu j b (G.thetaInv (0, t₀))‖ ≤ L * ε := by
          intro j
          obtain ⟨L, hL0, hLb⟩ := contDiff_ray_lipschitz (hmu_cd j) hγ_cd1
          refine ⟨L, hL0, fun ε hε => ?_⟩
          simpa [hγ_zero] using hLb ε hε
        choose L_mu hLmu0 hLmub using h_lip_mu
        obtain ⟨L_E0, hLE0_0, hLE0_b⟩ := contDiff_ray_lipschitz hE0C_cd hγ_cd1
        have hLE0_b' : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
            ‖G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) -
              G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀))‖ ≤
              L_E0 * ε := fun ε hε => by simpa [hγ_zero] using hLE0_b ε hε
        let coeff : Fin (N - 1) → ℂ := fun j =>
          (MvPolynomial.eval t₀ (c α) : ℂ) *
            (((α j : ℝ) * v j ^ (α j - 1) * ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ)
        let M1 : ℝ := ∑ j : Fin (N - 1), ‖coeff j‖ * L_mu j
        let M3 : ℝ := ‖c_b‖ * L_E0
        refine ⟨M1 + M2 + M3, add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ =>
            mul_nonneg (norm_nonneg _) (hLmu0 j)) hM2_0) (mul_nonneg (norm_nonneg _) hLE0_0),
          fun ε hε => ?_⟩
        simp only [hdeg, ↓reduceIte]
        rw [leviAt_cplx_mul (hC_cd2 (γ ε)) (hM_cd2 (γ ε)) (G.E0 (γ ε)) (G.E b (γ ε)),
          hγ_t ε, h_M_levi_E0Eb α ε, h_M_dAt_E0 α (γ ε), h_M_dAt_E α ε, hE0C_eq (γ ε), hdeg]
        have hconj_cb : conj c_b = c_b := Complex.conj_ofReal _
        have hdiff_eq :
            ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                (ε : ℂ) ^ (k - 1) *
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (γ ε) +
              (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
                leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                  (G.E0 (γ ε)) (G.E b (γ ε)) +
              G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) *
                conj ((ε : ℂ) ^ (k - 1) * c_b) +
              conj (dAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) (G.E b (γ ε))) * 0) -
            (ε : ℂ) ^ (k - 1) *
              ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                (((α j : ℝ) * v j ^ (α j - 1) *
                  ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (G.thetaInv (0, t₀)) +
               G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀)) * c_b) =
            (∑ j : Fin (N - 1),
              (ε : ℂ) ^ (k - 1) * (coeff j * (G.mu j b (γ ε) - G.mu j b (G.thetaInv (0, t₀))))) +
            (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
              leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                (G.E0 (γ ε)) (G.E b (γ ε)) +
            (ε : ℂ) ^ (k - 1) * (c_b *
              (G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) -
                G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀)))) := by
          rw [map_mul, map_pow, Complex.conj_ofReal, hconj_cb]
          simp only [mul_zero, add_zero]
          have hsum_d :
              ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (ε : ℂ) ^ (k - 1) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (γ ε) -
                (ε : ℂ) ^ (k - 1) * ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                    G.mu j b (G.thetaInv (0, t₀)))) =
              ∑ j : Fin (N - 1),
                (ε : ℂ) ^ (k - 1) * (coeff j * (G.mu j b (γ ε) - G.mu j b (G.thetaInv (0, t₀)))) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by dsimp [coeff]; ring
          have hreord :
              ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (ε : ℂ) ^ (k - 1) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (γ ε) +
                (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
                  leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                    (G.E0 (γ ε)) (G.E b (γ ε)) +
                G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) *
                  ((ε : ℂ) ^ (k - 1) * c_b)) -
              (ε : ℂ) ^ (k - 1) *
                ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (G.thetaInv (0, t₀)) +
                 G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀)) * c_b) =
              ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (ε : ℂ) ^ (k - 1) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (γ ε) -
                (ε : ℂ) ^ (k - 1) * ((MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) *
                    G.mu j b (G.thetaInv (0, t₀)))) +
              (∏ j : Fin (N - 1), (G.s j (γ ε) : ℂ) ^ α j) *
                leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε)
                  (G.E0 (γ ε)) (G.E b (γ ε)) +
              (ε : ℂ) ^ (k - 1) * (c_b *
                (G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) -
                  G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀)))) := by ring
          rw [hreord, hsum_d]
        simp only [Complex.ofReal_prod, Complex.ofReal_pow] at hdiff_eq ⊢
        rw [hdiff_eq]
        have hkpow : ε ^ (k - 1) * ε = ε ^ k := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hk1, pow_succ]
        have h1_bd :
            ‖∑ j : Fin (N - 1), (ε : ℂ) ^ (k - 1) *
                (coeff j * (G.mu j b (γ ε) - G.mu j b (G.thetaInv (0, t₀))))‖ ≤ M1 * ε ^ k := by
          calc ‖∑ j : Fin (N - 1), (ε : ℂ) ^ (k - 1) *
                  (coeff j * (G.mu j b (γ ε) - G.mu j b (G.thetaInv (0, t₀))))‖
              ≤ ∑ j : Fin (N - 1), ‖(ε : ℂ) ^ (k - 1) *
                  (coeff j * (G.mu j b (γ ε) - G.mu j b (G.thetaInv (0, t₀))))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ j : Fin (N - 1), (‖coeff j‖ * L_mu j) * ε ^ k := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hε.1.le]
                calc ε ^ (k - 1) * (‖coeff j‖ * ‖G.mu j b (γ ε) - G.mu j b (G.thetaInv (0, t₀))‖)
                    ≤ ε ^ (k - 1) * (‖coeff j‖ * (L_mu j * ε)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (hLmub j ε hε) (norm_nonneg _))
                        (pow_nonneg hε.1.le _)
                  _ = (‖coeff j‖ * L_mu j) * (ε ^ (k - 1) * ε) := by ring
                  _ = (‖coeff j‖ * L_mu j) * ε ^ k := by rw [hkpow]
            _ = M1 * ε ^ k := (Finset.sum_mul _ _ _).symm
        have h3_bd :
            ‖(ε : ℂ) ^ (k - 1) * (c_b *
                (G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) -
                  G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α))
                    (G.thetaInv (0, t₀))))‖ ≤ M3 * ε ^ k := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hε.1.le]
          calc ε ^ (k - 1) * (‖c_b‖ * ‖G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) -
                  G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀))‖)
              ≤ ε ^ (k - 1) * (‖c_b‖ * (L_E0 * ε)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hLE0_b' ε hε) (norm_nonneg _))
                  (pow_nonneg hε.1.le _)
            _ = M3 * (ε ^ (k - 1) * ε) := by dsimp [M3]; ring
            _ = M3 * ε ^ k := by rw [hkpow]
        refine (norm_add3_le _ _ _).trans ?_
        refine (add_le_add (add_le_add h1_bd (hM2_b ε hε)) h3_bd).trans_eq ?_
        ring
      · have hdeg1_ge : k ≤ (∑ j : Fin (N - 1), α j) - 1 := by omega
        have h_bd : ∀ j : Fin (N - 1), ∃ B ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
            ‖(MvPolynomial.eval t₀ (c α) : ℂ) *
              (((α j : ℝ) * v j ^ (α j - 1) *
                ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (γ ε)‖ ≤ B := by
          intro j
          obtain ⟨B0, hB0, hBb⟩ := contDiff_ray_bounded (hmu_cd j) hγ_cd1
          refine ⟨‖(MvPolynomial.eval t₀ (c α) : ℂ) *
              (((α j : ℝ) * v j ^ (α j - 1) *
                ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ)‖ * B0,
            mul_nonneg (norm_nonneg _) hB0, fun ε hε => ?_⟩
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hBb ε hε) (norm_nonneg _)
        choose Bs hBs0 hBsb using h_bd
        obtain ⟨BE0, hBE0_0, hBE0_b⟩ := contDiff_ray_bounded hE0C_cd hγ_cd1
        refine ⟨(∑ j : Fin (N - 1), Bs j) + M2 + BE0 * ‖c_b‖,
          add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => hBs0 j) hM2_0)
            (mul_nonneg hBE0_0 (norm_nonneg _)), fun ε hε => ?_⟩
        simp only [hdeg, ↓reduceIte, mul_zero, sub_zero]
        rw [leviAt_cplx_mul (hC_cd2 (γ ε)) (hM_cd2 (γ ε)) (G.E0 (γ ε)) (G.E b (γ ε)),
          hγ_t ε, h_M_levi_E0Eb α ε, h_M_dAt_E0 α (γ ε), h_M_dAt_E α ε, hE0C_eq (γ ε)]
        simp only [mul_zero, add_zero, Complex.ofReal_prod, Complex.ofReal_pow]
        have h1_bd :
            ‖(MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
                (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
                  (((α j : ℝ) * v j ^ (α j - 1) *
                    ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (γ ε)‖ ≤
              (∑ j : Fin (N - 1), Bs j) * ε ^ k := by
          rw [Finset.mul_sum]
          calc ‖∑ j : Fin (N - 1), (MvPolynomial.eval t₀ (c α) : ℂ) *
                  ((ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (γ ε))‖
              ≤ ∑ j : Fin (N - 1), ‖(ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
                  ((MvPolynomial.eval t₀ (c α) : ℂ) *
                    (((α j : ℝ) * v j ^ (α j - 1) *
                      ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (γ ε))‖ := by
                refine (norm_sum_le _ _).trans_eq ?_
                exact Finset.sum_congr rfl fun j _ => congrArg norm (by ring)
            _ ≤ ∑ j : Fin (N - 1), Bs j * ε ^ k :=
                Finset.sum_le_sum fun j _ => bigO_pow_bound hdeg1_ge (hBs0 j) (hBsb j) ε hε
            _ = (∑ j : Fin (N - 1), Bs j) * ε ^ k := (Finset.sum_mul _ _ _).symm
        have h3_bd :
            ‖G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) *
                conj ((ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) * c_b)‖ ≤
              (BE0 * ‖c_b‖) * ε ^ k := by
          have hconj_cb : conj c_b = c_b := Complex.conj_ofReal _
          rw [map_mul, map_pow, Complex.conj_ofReal, hconj_cb]
          rw [show G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) *
                ((ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) * c_b) =
              (ε : ℂ) ^ ((∑ i : Fin (N - 1), α i) - 1) *
                (G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε) * c_b) by ring]
          have hf_bd : ∀ ε' ∈ Set.Ioc (0 : ℝ) 1,
              ‖G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (γ ε') * c_b‖ ≤
                BE0 * ‖c_b‖ := fun ε' hε' => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hBE0_b ε' hε') (norm_nonneg _)
          exact bigO_pow_bound hdeg1_ge (mul_nonneg hBE0_0 (norm_nonneg _)) hf_bd ε hε
        refine (norm_add3_le _ _ _).trans ?_
        refine (add_le_add (add_le_add h1_bd (hM2_b ε hε)) h3_bd).trans_eq ?_
        ring
  obtain ⟨M, hM0, hMb⟩ := bigO_sum S
    (fun α ε => leviAt (cplx fun y => MvPolynomial.eval (G.tVec y) (c α) *
      ∏ j : Fin (N - 1), G.s j y ^ α j) (γ ε) (G.E0 (γ ε)) (G.E b (γ ε)))
    (fun α => if ∑ j : Fin (N - 1), α j = k then
      (MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
        (((α j : ℝ) * v j ^ (α j - 1) *
          ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (G.thetaInv (0, t₀)) +
      G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀)) *
        (((α b : ℝ) * v b ^ (α b - 1) *
          ∏ m ∈ Finset.univ.erase b, v m ^ α m : ℝ) : ℂ)
    else 0)
    (k - 1)
    (fun α hα =>
      let ⟨M', hM0', hMb'⟩ := hterm α hα
      have hk1 : (k - 1) + 1 = k := by omega
      ⟨M', hM0', fun ε hε => by rw [hk1]; exact hMb' ε hε⟩)
  refine ⟨M, hM0, fun ε hε => ?_⟩
  have hk1 : (k - 1) + 1 = k := by omega
  have hMb' := hMb ε hε
  rw [hk1, ← hψ_split (γ ε) (G.E0 (γ ε)) (G.E b (γ ε))] at hMb'
  have hsum_L :
      (∑ α ∈ S, if ∑ j : Fin (N - 1), α j = k then
        (MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
          (((α j : ℝ) * v j ^ (α j - 1) *
            ∏ m ∈ Finset.univ.erase j, v m ^ α m : ℝ) : ℂ) * G.mu j b (G.thetaInv (0, t₀)) +
        G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀)) *
          (((α b : ℝ) * v b ^ (α b - 1) *
            ∏ m ∈ Finset.univ.erase b, v m ^ α m : ℝ) : ℂ)
      else 0) =
      (∑ j : Fin (N - 1), G.mu j b (G.thetaInv (0, t₀)) *
        (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ) +
       ∑ α ∈ S_k, G.E0.apply (cplx fun y => MvPolynomial.eval (G.tVec y) (c α))
          (G.thetaInv (0, t₀)) *
        (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v
          (Pi.single b (1 : ℝ)) : ℂ)) := by
    rw [← Finset.sum_filter, Finset.sum_add_distrib]
    congr 1
    · simp_rw [hP_fderiv_single]; push_cast
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun α _ => ?_; rw [fderiv_mono_single α v b]
  rw [hsum_L] at hMb'
  exact hMb'

private theorem prop4_step8 {N : ℕ} (G : GraphData N) {ψ : Cn N → ℝ}
    (h1 : Catlin.C84.IsPshOn Set.univ ψ)
    {S : Finset (Fin (N - 1) → ℕ)}
    {c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ}
    {k : ℕ} (hk : 2 ≤ k)
    (hstep7a : ∀ (t₀ : Fin (N + 1) → ℝ) (v : Fin (N - 1) → ℝ) (a b : Fin (N - 1)),
      let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
      let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
      ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        ‖leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)) -
          (ε : ℂ) ^ (k - 2) *
            (fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
              (Pi.single a (1 : ℝ)) : ℂ)‖ ≤ M * ε ^ (k - 1))
    (t₀ : Fin (N + 1) → ℝ) :
    let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
    let P := prop4P S_k c t₀
    let K := prop4K S_k c t₀
    (∀ v : Fin (N - 1) → ℝ,
      (Matrix.of fun a b : Fin (N - 1) =>
        fderiv ℝ (fun u => fderiv ℝ P u (Pi.single b (1 : ℝ))) v
          (Pi.single a (1 : ℝ))).PosSemidef) ∧
    (∃ S_K : Submodule ℝ (Fin (N - 1) → ℝ), (S_K : Set (Fin (N - 1) → ℝ)) = K) ∧
    (∀ ξ ∈ K,
      (∀ v : Fin (N - 1) → ℝ, fderiv ℝ P v ξ = 0) ∧
      (∀ v : Fin (N - 1) → ℝ,
        (Matrix.of fun a b : Fin (N - 1) =>
          fderiv ℝ (fun u => fderiv ℝ P u (Pi.single b (1 : ℝ))) v
            (Pi.single a (1 : ℝ))).mulVec ξ = 0)) ∧
    (∀ ζ : Fin (N - 1) → ℝ, (∀ v : Fin (N - 1) → ℝ, 0 ≤ fderiv ℝ P v ζ) → ζ ∈ K) ∧
    (∀ ζ : Fin (N - 1) → ℝ, (∀ v : Fin (N - 1) → ℝ, fderiv ℝ P v ζ = 0) → ζ ∈ K) := by
  intro S_k P K
  have hP_poly : ∃ p : MvPolynomial (Fin (N - 1)) ℝ, p.IsHomogeneous k ∧
      ∀ v : Fin (N - 1) → ℝ, P v = MvPolynomial.eval v p := by
    refine ⟨∑ α ∈ S_k, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α)
        (MvPolynomial.eval t₀ (c α)), ?_, ?_⟩
    · refine Finset.sum_induction _ (fun p : MvPolynomial (Fin (N - 1)) ℝ => p.IsHomogeneous k)
        (fun _ _ hp hq => hp.add hq) (MvPolynomial.isHomogeneous_zero (Fin (N - 1)) ℝ k)
        fun α hα => ?_
      apply MvPolynomial.isHomogeneous_monomial
      have hαdeg : ∑ j : Fin (N - 1), α j = k := (Finset.mem_filter.mp hα).2
      change ∑ i ∈ (Finsupp.equivFunOnFinite.symm α).support,
          (Finsupp.equivFunOnFinite.symm α) i = k
      rw [Finset.sum_subset (Finset.subset_univ _)]
      · simpa using hαdeg
      · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
    · intro v
      simp only [P, prop4P, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finsupp.prod_fintype _ _ (by simp)]; rfl
  have hHess : ∀ v : Fin (N - 1) → ℝ,
      (Matrix.of fun a b : Fin (N - 1) =>
        fderiv ℝ (fun u => fderiv ℝ P u (Pi.single b (1 : ℝ))) v
          (Pi.single a (1 : ℝ))).PosSemidef := by
    intro v
    let H : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
      Matrix.of fun a b : Fin (N - 1) =>
        fderiv ℝ (fun u => fderiv ℝ P u (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ))
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH_symm : H.IsHermitian := by
      ext a b
      dsimp only [Matrix.conjTranspose_apply, star_trivial, H, Matrix.of_apply, P]
      rw [prop4P_hess_single, prop4P_hess_single]
      exact Finset.sum_congr rfl fun α _ => congrArg _ (fderiv2_mono_single_symm α v b a)
    refine ⟨hH_symm, fun ξ => ?_⟩
    let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
    let q : ℝ → ℝ := fun ε =>
      (leviAt (cplx ψ) (γ ε) (∑ a : Fin (N - 1), (ξ a : ℂ) • G.E a (γ ε))
        (∑ b : Fin (N - 1), (ξ b : ℂ) • G.E b (γ ε))).re
    have hq_nonneg : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, 0 ≤ q ε :=
      ⟨1, one_pos, fun ε _ => h1.2 (γ ε) (Set.mem_univ _) _⟩
    have hq_eq : ∀ ε : ℝ,
        q ε = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          ξ a * ξ b * (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re := by
      intro ε
      simp only [q]
      rw [leviAt_finset_sum_left]
      simp only [leviAt_smul_left, leviAt_finset_sum_right, leviAt_smul_right,
        Complex.conj_ofReal, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc]
      have hreal : (ξ b : ℂ) * (ξ a : ℂ) = ((ξ a * ξ b : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, Complex.re_ofReal_mul]
    have h7a := hstep7a t₀ v
    choose M hM0 hMb using h7a
    have hq_approx : ∃ M_q : ℝ, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
        |q ε - ε ^ (k - 2) * (dotProduct (star ξ) (H.mulVec ξ))| ≤
          M_q * ε ^ ((k - 2) + 1) := by
      refine ⟨∑ a : Fin (N - 1), ∑ b : Fin (N - 1), |ξ a| * |ξ b| * M a b,
        1, one_pos, fun ε hε => ?_⟩
      have hk1 : (k - 2) + 1 = k - 1 := by omega
      have hdot : dotProduct (star ξ) (H.mulVec ξ) =
          ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), ξ a * ξ b * H a b := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hq_eq ε, hdot, hk1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ a : Fin (N - 1), (∑ b : Fin (N - 1), ξ a * ξ b *
              (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
              ε ^ (k - 2) * ∑ b : Fin (N - 1), ξ a * ξ b * H a b)|
          ≤ ∑ a : Fin (N - 1), |∑ b : Fin (N - 1), ξ a * ξ b *
              (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
              ε ^ (k - 2) * ∑ b : Fin (N - 1), ξ a * ξ b * H a b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Fin (N - 1), |∑ b : Fin (N - 1),
              (ξ a * ξ b) * ((leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
                ε ^ (k - 2) * H a b)| := by
            refine Finset.sum_congr rfl fun a _ => congrArg abs ?_
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun b _ => by ring
        _ ≤ ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
              |(ξ a * ξ b) * ((leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
                ε ^ (k - 2) * H a b)| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
              (|ξ a| * |ξ b|) * (M a b * ε ^ (k - 1)) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            have hre_le : |(leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
                ε ^ (k - 2) * H a b| ≤
                ‖leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)) -
                  (ε : ℂ) ^ (k - 2) * (H a b : ℂ)‖ := by
              have heq : (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
                  ε ^ (k - 2) * H a b =
                  (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)) -
                    (ε : ℂ) ^ (k - 2) * (H a b : ℂ)).re := by
                rw [Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
              rw [heq]; exact Complex.abs_re_le_norm _
            exact hre_le.trans (hMb a b ε hε)
        _ = (∑ a : Fin (N - 1), ∑ b : Fin (N - 1), |ξ a| * |ξ b| * M a b) * ε ^ (k - 1) := by
            simp_rw [Finset.sum_mul, mul_assoc]
    exact epsLemma.1 (k - 2) q (dotProduct (star ξ) (H.mulVec ξ)) hq_approx hq_nonneg
  have hc := convexHomog hk hP_poly hHess
  exact ⟨hHess, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

private theorem prop4_step10 {N : ℕ} (G : GraphData N) {ψ : Cn N → ℝ} (hψ_poly : IsRealPoly ψ)
    (h1 : Catlin.C84.IsPshOn Set.univ ψ)
    {S : Finset (Fin (N - 1) → ℕ)}
    {c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ}
    {k : ℕ} (hk : 2 ≤ k)
    (h7a : ∀ (t₀ : Fin (N + 1) → ℝ) (v : Fin (N - 1) → ℝ) (a b : Fin (N - 1)),
      let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
      let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
      ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        ‖leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)) -
          (ε : ℂ) ^ (k - 2) *
            (fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
              (Pi.single a (1 : ℝ)) : ℂ)‖ ≤ M * ε ^ (k - 1))
    (h7b : ∀ (t₀ : Fin (N + 1) → ℝ) (v : Fin (N - 1) → ℝ),
      let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
      let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
      ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        |(leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε))).re -
          ε ^ (k - 1) * fderiv ℝ (prop4P S_k c t₀) v (G.lamVec (G.thetaInv (0, t₀)))| ≤ M * ε ^ k)
    (h7c : ∀ (t₀ : Fin (N + 1) → ℝ) (v : Fin (N - 1) → ℝ) (b : Fin (N - 1)),
      let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
      let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
      ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        ‖leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E b (γ ε)) -
          (ε : ℂ) ^ (k - 1) *
            (∑ j : Fin (N - 1), G.mu j b (G.thetaInv (0, t₀)) *
              (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ) +
             ∑ α ∈ S_k, G.E0.apply (cplx (fun y => MvPolynomial.eval (G.tVec y) (c α)))
                (G.thetaInv (0, t₀)) *
              (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v
                (Pi.single b (1 : ℝ)) : ℂ))‖ ≤ M * ε ^ k)
    (t₀ : Fin (N + 1) → ℝ) (ξ : Fin (N - 1) → ℝ)
    (h8_ξ : ∀ v : Fin (N - 1) → ℝ,
      (Matrix.of fun a b : Fin (N - 1) =>
        fderiv ℝ (fun u => fderiv ℝ (prop4P (S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)) c t₀)
          u (Pi.single b (1 : ℝ))) v (Pi.single a (1 : ℝ))).mulVec ξ = 0)
    (h9 : ∀ v : Fin (N - 1) → ℝ,
      fderiv ℝ (prop4P (S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)) c t₀) v
        (G.lamVec (G.thetaInv (0, t₀))) = 0)
    (v : Fin (N - 1) → ℝ) :
    let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
    ∑ α ∈ S_k, G.E0.apply (cplx (fun y => MvPolynomial.eval (G.tVec y) (c α))) (G.thetaInv (0, t₀)) *
      (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v ξ : ℂ) =
    - ∑ j : Fin (N - 1),
        (∑ b : Fin (N - 1), G.mu j b (G.thetaInv (0, t₀)) * (ξ b : ℂ)) *
        (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ) := by
  intro S_k
  let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
  let A : ℝ → ℝ := fun ε => (leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε))).re
  let B : ℝ → ℂ := fun ε =>
    ∑ b : Fin (N - 1), (ξ b : ℂ) * leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E b (γ ε))
  let C : ℝ → ℝ := fun ε =>
    (leviAt (cplx ψ) (γ ε) (∑ a : Fin (N - 1), (ξ a : ℂ) • G.E a (γ ε))
      (∑ b : Fin (N - 1), (ξ b : ℂ) • G.E b (γ ε))).re
  let bTerm : Fin (N - 1) → ℂ := fun b =>
    ∑ j : Fin (N - 1), G.mu j b (G.thetaInv (0, t₀)) *
      (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ) +
     ∑ α ∈ S_k, G.E0.apply (cplx (fun y => MvPolynomial.eval (G.tVec y) (c α)))
        (G.thetaInv (0, t₀)) *
      (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v
        (Pi.single b (1 : ℝ)) : ℂ)
  let m₀ : ℂ := ∑ b : Fin (N - 1), (ξ b : ℂ) * bTerm b
  have hA : ∃ M ≥ 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, |A ε| ≤ M * ε ^ k := by
    obtain ⟨MA, hMA0, hMAb⟩ := h7b t₀ v
    refine ⟨MA, hMA0, 1, one_pos, fun ε hε => ?_⟩
    have h0 := hMAb ε hε
    rwa [h9 v, mul_zero, sub_zero] at h0
  have hB : ∃ M ≥ 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      ‖B ε - (ε : ℂ) ^ (k - 1) * m₀‖ ≤ M * ε ^ k := by
    have h7c' := h7c t₀ v
    choose Mb hMb0 hMbb using h7c'
    refine ⟨∑ b : Fin (N - 1), |ξ b| * Mb b,
      Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (hMb0 b), 1, one_pos, fun ε hε => ?_⟩
    simp only [B, m₀, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ b : Fin (N - 1), ((ξ b : ℂ) * leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E b (γ ε)) -
            (ε : ℂ) ^ (k - 1) * ((ξ b : ℂ) * bTerm b))‖
        ≤ ∑ b : Fin (N - 1), ‖(ξ b : ℂ) * (leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E b (γ ε)) -
            (ε : ℂ) ^ (k - 1) * bTerm b)‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun b _ => congrArg norm (by ring)
      _ ≤ ∑ b : Fin (N - 1), (|ξ b| * Mb b) * ε ^ k := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hMbb b ε hε) (abs_nonneg _)
      _ = (∑ b : Fin (N - 1), |ξ b| * Mb b) * ε ^ k := (Finset.sum_mul _ _ _).symm
  have hC : ∃ M ≥ 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, |C ε| ≤ M * ε ^ (k - 1) := by
    have h7a' := h7a t₀ v
    choose Ma hMa0 hMab using h7a'
    refine ⟨∑ a : Fin (N - 1), ∑ b : Fin (N - 1), |ξ a| * |ξ b| * Ma a b,
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hMa0 a b), 1, one_pos,
      fun ε hε => ?_⟩
    have hC_eq : C ε = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        ξ a * ξ b * (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re := by
      simp only [C]
      rw [leviAt_finset_sum_left]
      simp only [leviAt_smul_left, leviAt_finset_sum_right, leviAt_smul_right,
        Complex.conj_ofReal, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc]
      have hreal : (ξ b : ℂ) * (ξ a : ℂ) = ((ξ a * ξ b : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, Complex.re_ofReal_mul]
    have h_quad0 : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), ξ a * ξ b *
        fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
          (Pi.single a (1 : ℝ)) = 0 := by
      have hmul0 := h8_ξ v
      have hdot0 : dotProduct ξ ((Matrix.of fun a b : Fin (N - 1) =>
          fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
            (Pi.single a (1 : ℝ))).mulVec ξ) = 0 := by
        rw [hmul0, dotProduct_zero]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum] at hdot0
      rw [← hdot0]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hC_eq]
    have hC_sub :
        (∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          ξ a * ξ b * (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re) -
        ε ^ (k - 2) * (∑ a : Fin (N - 1), ∑ b : Fin (N - 1), ξ a * ξ b *
          fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
            (Pi.single a (1 : ℝ))) =
        ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), (ξ a * ξ b) *
          ((leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
            ε ^ (k - 2) * fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
              (Pi.single a (1 : ℝ))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hC_eq' : (∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        ξ a * ξ b * (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re) =
        ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), (ξ a * ξ b) *
          ((leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
            ε ^ (k - 2) * fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
              (Pi.single a (1 : ℝ))) := by
      rw [← hC_sub, h_quad0, mul_zero, sub_zero]
    rw [hC_eq']
    calc |∑ a : Fin (N - 1), ∑ b : Fin (N - 1), (ξ a * ξ b) *
            ((leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
              ε ^ (k - 2) * fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
                (Pi.single a (1 : ℝ)))|
        ≤ ∑ a : Fin (N - 1), |∑ b : Fin (N - 1), (ξ a * ξ b) * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), |(ξ a * ξ b) * _| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), (|ξ a| * |ξ b|) * (Ma a b * ε ^ (k - 1)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          have hre_le : |(leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
              ε ^ (k - 2) * fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
                (Pi.single a (1 : ℝ))| ≤
              ‖leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)) -
                (ε : ℂ) ^ (k - 2) *
                  (fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
                    (Pi.single a (1 : ℝ)) : ℂ)‖ := by
            have heq : (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε))).re -
                ε ^ (k - 2) * fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
                  (Pi.single a (1 : ℝ)) =
                (leviAt (cplx ψ) (γ ε) (G.E a (γ ε)) (G.E b (γ ε)) -
                  (ε : ℂ) ^ (k - 2) *
                    (fderiv ℝ (fun u => fderiv ℝ (prop4P S_k c t₀) u (Pi.single b (1 : ℝ))) v
                      (Pi.single a (1 : ℝ)) : ℂ)).re := by
              rw [Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
            rw [heq]; exact Complex.abs_re_le_norm _
          exact hre_le.trans (hMab a b ε hε)
      _ = (∑ a : Fin (N - 1), ∑ b : Fin (N - 1), |ξ a| * |ξ b| * Ma a b) * ε ^ (k - 1) := by
          simp_rw [Finset.sum_mul, mul_assoc]
  have hpos : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ τ : ℂ,
      0 ≤ ‖τ‖ ^ 2 * A ε + 2 * (τ * B ε).re + C ε := by
    refine ⟨1, one_pos, fun ε _ τ => ?_⟩
    let V := ∑ b : Fin (N - 1), (ξ b : ℂ) • G.E b (γ ε)
    have hpsh : 0 ≤ (leviAt (cplx ψ) (γ ε) (τ • G.E0 (γ ε) + V) (τ • G.E0 (γ ε) + V)).re :=
      h1.2 (γ ε) (Set.mem_univ _) (τ • G.E0 (γ ε) + V)
    have h11 : (leviAt (cplx ψ) (γ ε) (τ • G.E0 (γ ε)) (τ • G.E0 (γ ε))).re = ‖τ‖ ^ 2 * A ε := by
      rw [leviAt_smul_left, leviAt_smul_right]
      have hmul : τ * (conj τ * leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε))) =
          ((‖τ‖ ^ 2 : ℝ) : ℂ) * leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε)) := by
        rw [← mul_assoc, Complex.mul_conj']
        push_cast; rfl
      rw [hmul, Complex.re_ofReal_mul]
    have hB_eq : leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) V = B ε := by
      simp only [V, leviAt_finset_sum_right, leviAt_smul_right, Complex.conj_ofReal, B]
    have h12 : (leviAt (cplx ψ) (γ ε) (τ • G.E0 (γ ε)) V +
        leviAt (cplx ψ) (γ ε) V (τ • G.E0 (γ ε))).re = 2 * (τ * B ε).re := by
      have hψ2 : ContDiffAt ℝ 2 ψ (γ ε) := (hψ_poly.contDiff (k := 2)).contDiffAt
      rw [leviAt_conj_symm hψ2 (τ • G.E0 (γ ε)) V, Complex.add_conj,
        Complex.ofReal_re, leviAt_smul_left, hB_eq]
    rw [leviAt_add_left, leviAt_add_right, leviAt_add_right] at hpsh
    have hre : (leviAt (cplx ψ) (γ ε) (τ • G.E0 (γ ε)) (τ • G.E0 (γ ε)) +
        leviAt (cplx ψ) (γ ε) (τ • G.E0 (γ ε)) V +
        (leviAt (cplx ψ) (γ ε) V (τ • G.E0 (γ ε)) + leviAt (cplx ψ) (γ ε) V V)).re =
        ‖τ‖ ^ 2 * A ε + 2 * (τ * B ε).re + C ε := by
      have hre_split : (leviAt (cplx ψ) (γ ε) (τ • G.E0 (γ ε)) (τ • G.E0 (γ ε)) +
          leviAt (cplx ψ) (γ ε) (τ • G.E0 (γ ε)) V +
          (leviAt (cplx ψ) (γ ε) V (τ • G.E0 (γ ε)) + leviAt (cplx ψ) (γ ε) V V)).re =
          (leviAt (cplx ψ) (γ ε) (τ • G.E0 (γ ε)) (τ • G.E0 (γ ε))).re +
          (leviAt (cplx ψ) (γ ε) (τ • G.E0 (γ ε)) V +
            leviAt (cplx ψ) (γ ε) V (τ • G.E0 (γ ε))).re +
          (leviAt (cplx ψ) (γ ε) V V).re := by
        simp only [Complex.add_re]; ring
      rw [hre_split, h11, h12]
    rw [← hre]
    exact hpsh
  have hm0 : m₀ = 0 := epsLemma.2 k hk A B C m₀
    ⟨hA.choose, hA.choose_spec.2⟩ ⟨hB.choose, hB.choose_spec.2⟩ ⟨hC.choose, hC.choose_spec.2⟩ hpos
  have hsplit : m₀ =
      (∑ j : Fin (N - 1),
        (∑ b : Fin (N - 1), G.mu j b (G.thetaInv (0, t₀)) * (ξ b : ℂ)) *
        (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ)) +
      (∑ α ∈ S_k, G.E0.apply (cplx (fun y => MvPolynomial.eval (G.tVec y) (c α)))
        (G.thetaInv (0, t₀)) *
        (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v ξ : ℂ)) := by
    dsimp [m₀, bTerm]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hξ_eq : ξ = ∑ b : Fin (N - 1), ξ b • Pi.single b (1 : ℝ) := by
        ext b; simp [Pi.single_apply]
      have hfderiv_ξ : fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v ξ =
          ∑ b : Fin (N - 1), ξ b *
            fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v
              (Pi.single b (1 : ℝ)) := by
        conv_lhs => rw [hξ_eq, map_sum]
        refine Finset.sum_congr rfl fun b _ => by simp [smul_eq_mul]
      rw [hfderiv_ξ, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast; ring
  rw [hsplit] at hm0
  exact eq_neg_of_add_eq_zero_right hm0

private theorem prop4_step11 {N : ℕ} (G : GraphData N)
    {W : Set (Fin (N + 1) → ℝ)} (hW_open : IsOpen W)
    {S_k : Finset (Fin (N - 1) → ℕ)}
    {c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ}
    (h8_tan : ∀ t ∈ W, ∀ ξ ∈ prop4K S_k c t, ∀ v : Fin (N - 1) → ℝ,
      fderiv ℝ (prop4P S_k c t) v ξ = 0)
    (h8_zero : ∀ t ∈ W, ∀ ζ : Fin (N - 1) → ℝ,
      (∀ v : Fin (N - 1) → ℝ, fderiv ℝ (prop4P S_k c t) v ζ = 0) → ζ ∈ prop4K S_k c t)
    (hstep10 : ∀ t₀ ∈ W, ∀ ξ ∈ prop4K S_k c t₀, ∀ v : Fin (N - 1) → ℝ,
      ∑ α ∈ S_k, G.E0.apply (cplx (fun y => MvPolynomial.eval (G.tVec y) (c α)))
          (G.thetaInv (0, t₀)) *
        (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v ξ : ℂ) =
      - ∑ j : Fin (N - 1),
          (∑ b : Fin (N - 1), G.mu j b (G.thetaInv (0, t₀)) * (ξ b : ℂ)) *
          (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ))
    (ξ : (Fin (N + 1) → ℝ) → Fin (N - 1) → ℝ)
    (hξ_cd : ∀ j : Fin (N - 1), ContDiffOn ℝ 1 (fun t => ξ t j) W)
    (hξ_K : ∀ t ∈ W, ξ t ∈ prop4K S_k c t)
    (t₀ : Fin (N + 1) → ℝ) (ht₀ : t₀ ∈ W) :
    let Dξ : Fin (N - 1) → ℂ := fun j =>
      G.E0.apply (cplx (fun y => ξ (G.tVec y) j)) (G.thetaInv (0, t₀)) -
        ∑ b : Fin (N - 1), G.mu j b (G.thetaInv (0, t₀)) * (ξ t₀ b : ℂ)
    (fun j => (Dξ j).re) ∈ prop4K S_k c t₀ ∧ (fun j => (Dξ j).im) ∈ prop4K S_k c t₀ := by
  intro Dξ
  have hre_im : ∀ v : Fin (N - 1) → ℝ,
      fderiv ℝ (prop4P S_k c t₀) v (fun j => (Dξ j).re) = 0 ∧
      fderiv ℝ (prop4P S_k c t₀) v (fun j => (Dξ j).im) = 0 := by
    intro v
    let Ω : Set (Cn N) := G.tVec ⁻¹' W
    have ht_cd : ContDiff ℝ ∞ G.tVec := contDiff_pi.mpr fun l => G.contDiff_t l
    have hΩ_open : IsOpen Ω := hW_open.preimage ht_cd.continuous
    have hφ_in_Ω : G.thetaInv (0, t₀) ∈ Ω := by
      change G.tVec (G.thetaInv (0, t₀)) ∈ W
      have ht : G.tVec (G.thetaInv (0, t₀)) = t₀ := funext (G.t_thetaInv 0 t₀)
      rwa [ht]
    let d_mono : (Fin (N - 1) → ℕ) → Fin (N - 1) → ℝ := fun α j =>
      fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v (Pi.single j (1 : ℝ))
    let F : Cn N → ℝ := fun w =>
      ∑ α ∈ S_k, MvPolynomial.eval (G.tVec w) (c α) *
        ∑ j : Fin (N - 1), ξ (G.tVec w) j * d_mono α j
    have hF_zero : ∀ w ∈ Ω, F w = 0 := by
      intro w hw
      have htw : G.tVec w ∈ W := hw
      have htan := h8_tan (G.tVec w) htw (ξ (G.tVec w)) (hξ_K (G.tVec w) htw) v
      have hexpand : fderiv ℝ (prop4P S_k c (G.tVec w)) v (ξ (G.tVec w)) = F w := by
        have hdiff : ∀ α ∈ S_k,
            DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
              MvPolynomial.eval (G.tVec w) (c α) * ∏ m : Fin (N - 1), u m ^ α m) v := fun α _ =>
          (differentiableAt_finset_prod Finset.univ fun m _ =>
            (differentiableAt_apply m v).pow (α m)).const_mul _
        rw [show prop4P S_k c (G.tVec w) = fun u => ∑ α ∈ S_k,
            MvPolynomial.eval (G.tVec w) (c α) * ∏ m : Fin (N - 1), u m ^ α m from rfl]
        rw [fderiv_finset_sum_apply S_k _ v (ξ (G.tVec w)) hdiff]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hprod_diff : DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
            ∏ m : Fin (N - 1), u m ^ α m) v :=
          differentiableAt_finset_prod Finset.univ fun m _ => (differentiableAt_apply m v).pow (α m)
        rw [fderiv_const_mul hprod_diff, smul_apply, smul_eq_mul]
        congr 1
        have hξ_eq : ξ (G.tVec w) = ∑ j : Fin (N - 1), ξ (G.tVec w) j • Pi.single j (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [hξ_eq, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [d_mono, smul_eq_mul]
      rw [← hexpand, htan]
    have hE0F : G.E0.apply (cplx F) (G.thetaInv (0, t₀)) = 0 := by
      have hev : cplx F =ᶠ[nhds (G.thetaInv (0, t₀))] (0 : Cn N → ℂ) := by
        filter_upwards [hΩ_open.mem_nhds hφ_in_Ω] with w hw
        simp [cplx, hF_zero w hw]
      have hdz : ∀ k : Fin N, dz k (cplx F) (G.thetaInv (0, t₀)) = 0 := fun k => by
        rw [dz_congr_of_eventuallyEq hev k]
        simp [dz, dzDir]
      simp [VField.apply_def, hdz]
    have hC_diff : ∀ α : Fin (N - 1) → ℕ,
        DifferentiableAt ℝ (cplx fun y => MvPolynomial.eval (G.tVec y) (c α)) (G.thetaInv (0, t₀)) := by
      intro α
      have hcd := (contDiff_mvPoly_eval (c α)).comp ht_cd
      exact Complex.ofRealCLM.differentiableAt.comp _
        ((hcd.differentiable (by simp)).differentiableAt)
    have hξ_diff : ∀ j : Fin (N - 1),
        DifferentiableAt ℝ (cplx fun y => ξ (G.tVec y) j) (G.thetaInv (0, t₀)) := by
      intro j
      have h1 : ContDiffAt ℝ 1 (fun t => ξ t j) (G.tVec (G.thetaInv (0, t₀))) := by
        have ht_eq : G.tVec (G.thetaInv (0, t₀)) = t₀ := funext (G.t_thetaInv 0 t₀)
        rw [ht_eq]
        exact (hξ_cd j).contDiffAt (hW_open.mem_nhds ht₀)
      have h2 : ContDiffAt ℝ 1 (fun y => ξ (G.tVec y) j) (G.thetaInv (0, t₀)) :=
        h1.comp (G.thetaInv (0, t₀)) ((ht_cd.of_le (by simp)).contDiffAt)
      exact Complex.ofRealCLM.differentiableAt.comp _ (h2.differentiableAt (by simp))
    have hE0F_expand :
        G.E0.apply (cplx F) (G.thetaInv (0, t₀)) =
          ∑ j : Fin (N - 1), Dξ j * (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ) := by
      have hF_eq : cplx F = fun y => ∑ α ∈ S_k,
          cplx (fun w => MvPolynomial.eval (G.tVec w) (c α)) y *
            ∑ j : Fin (N - 1), ((d_mono α j : ℂ)) * cplx (fun w => ξ (G.tVec w) j) y := by
        funext y; simp [F, cplx, mul_comm]
      rw [hF_eq, vfield_apply_finset_sum G.E0 S_k
        (fun α y => cplx (fun w => MvPolynomial.eval (G.tVec w) (c α)) y *
          ∑ j : Fin (N - 1), (d_mono α j : ℂ) * cplx (fun w => ξ (G.tVec w) j) y)
        (fun α _ => (hC_diff α).mul (DifferentiableAt.fun_sum fun j _ =>
          (hξ_diff j).const_mul (d_mono α j : ℂ)))]
      have hterm_eq : ∀ α ∈ S_k,
          G.E0.apply (fun y => cplx (fun w => MvPolynomial.eval (G.tVec w) (c α)) y *
              ∑ j : Fin (N - 1), (d_mono α j : ℂ) * cplx (fun w => ξ (G.tVec w) j) y)
            (G.thetaInv (0, t₀)) =
          G.E0.apply (cplx fun w => MvPolynomial.eval (G.tVec w) (c α)) (G.thetaInv (0, t₀)) *
            (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v (ξ t₀) : ℂ) +
          (MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
            (d_mono α j : ℂ) *
              G.E0.apply (cplx fun w => ξ (G.tVec w) j) (G.thetaInv (0, t₀)) := by
        intro α _
        have hsum_diff : DifferentiableAt ℝ (fun y =>
            ∑ j : Fin (N - 1), (d_mono α j : ℂ) * cplx (fun w => ξ (G.tVec w) j) y)
            (G.thetaInv (0, t₀)) :=
          DifferentiableAt.fun_sum fun j _ => (hξ_diff j).const_mul _
        have hmul_fn :
            (fun y => cplx (fun w => MvPolynomial.eval (G.tVec w) (c α)) y *
              ∑ j : Fin (N - 1), (d_mono α j : ℂ) * cplx (fun w => ξ (G.tVec w) j) y) =
            (cplx fun w => MvPolynomial.eval (G.tVec w) (c α)) *
              (fun y => ∑ j : Fin (N - 1), (d_mono α j : ℂ) * cplx (fun w => ξ (G.tVec w) j) y) := rfl
        rw [hmul_fn, G.E0.apply_mul (hC_diff α) hsum_diff,
          vfield_apply_finset_sum G.E0 Finset.univ
            (fun j y => (d_mono α j : ℂ) * cplx (fun w => ξ (G.tVec w) j) y)
            (fun j _ => (hξ_diff j).const_mul _)]
        have ht_eq : G.tVec (G.thetaInv (0, t₀)) = t₀ := funext (G.t_thetaInv 0 t₀)
        have hC_val : cplx (fun w => MvPolynomial.eval (G.tVec w) (c α)) (G.thetaInv (0, t₀)) =
            (MvPolynomial.eval t₀ (c α) : ℂ) := by simp [cplx, ht_eq]
        have hξ_val : (∑ j : Fin (N - 1), (d_mono α j : ℂ) *
              cplx (fun w => ξ (G.tVec w) j) (G.thetaInv (0, t₀))) =
            (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v (ξ t₀) : ℂ) := by
          have hξ_eq : ξ t₀ = ∑ j : Fin (N - 1), ξ t₀ j • Pi.single j (1 : ℝ) := by
            ext j; simp [Pi.single_apply]
          conv_rhs => rw [hξ_eq, map_sum]
          simp only [Complex.ofReal_sum, cplx, ht_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [d_mono, mul_comm]
        have hconst_mul : ∀ j : Fin (N - 1),
            G.E0.apply (fun y => (d_mono α j : ℂ) * cplx (fun w => ξ (G.tVec w) j) y)
              (G.thetaInv (0, t₀)) =
            (d_mono α j : ℂ) * G.E0.apply (cplx fun w => ξ (G.tVec w) j) (G.thetaInv (0, t₀)) :=
          fun j => G.E0.apply_const_mul _ _ _
        simp_rw [hconst_mul]
        rw [hC_val, hξ_val]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, hstep10 t₀ ht₀ (ξ t₀) (hξ_K t₀ ht₀) v]
      have hP_fderiv_single : ∀ j : Fin (N - 1),
          fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) =
            ∑ α ∈ S_k, MvPolynomial.eval t₀ (c α) * d_mono α j := by
        intro j
        have hdiff : ∀ α ∈ S_k,
            DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
              MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), u m ^ α m) v := fun α _ =>
          (differentiableAt_finset_prod Finset.univ fun m _ =>
            (differentiableAt_apply m v).pow (α m)).const_mul _
        rw [show prop4P S_k c t₀ = fun u => ∑ α ∈ S_k,
            MvPolynomial.eval t₀ (c α) * ∏ m : Fin (N - 1), u m ^ α m from rfl]
        rw [fderiv_finset_sum_apply S_k _ v (Pi.single j 1) hdiff]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hprod_diff : DifferentiableAt ℝ (fun u : Fin (N - 1) → ℝ =>
            ∏ m : Fin (N - 1), u m ^ α m) v :=
          differentiableAt_finset_prod Finset.univ fun m _ => (differentiableAt_apply m v).pow (α m)
        rw [fderiv_const_mul hprod_diff, smul_apply, smul_eq_mul]
      have hsum2 :
          (∑ α ∈ S_k, (MvPolynomial.eval t₀ (c α) : ℂ) * ∑ j : Fin (N - 1),
              (d_mono α j : ℂ) * G.E0.apply (cplx fun w => ξ (G.tVec w) j) (G.thetaInv (0, t₀))) =
          ∑ j : Fin (N - 1), G.E0.apply (cplx fun w => ξ (G.tVec w) j) (G.thetaInv (0, t₀)) *
            (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hP_fderiv_single j, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by push_cast; ring
      rw [hsum2]
      simp only [Dξ, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hE0F] at hE0F_expand
    have hre_0 := congrArg Complex.re hE0F_expand
    have him_0 := congrArg Complex.im hE0F_expand
    simp only [Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, zero_add] at hre_0 him_0
    have hlin : ∀ (ζ : Fin (N - 1) → ℝ),
        fderiv ℝ (prop4P S_k c t₀) v ζ =
          ∑ j : Fin (N - 1), ζ j * fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) := by
      intro ζ
      have hζ_eq : ζ = ∑ j : Fin (N - 1), ζ j • Pi.single j (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hζ_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul]
    exact ⟨by rw [hlin, ← hre_0], by rw [hlin, ← him_0]⟩
  exact ⟨h8_zero t₀ ht₀ _ fun v => (hre_im v).1, h8_zero t₀ ht₀ _ fun v => (hre_im v).2⟩

private theorem prop4_step12 {N : ℕ} (G : GraphData N)
    {W : Set (Fin (N + 1) → ℝ)} (_hW_open : IsOpen W)
    {S_k : Finset (Fin (N - 1) → ℕ)}
    {c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ}
    (h8_sub : ∀ t ∈ W, ∃ S_K : Submodule ℝ (Fin (N - 1) → ℝ),
      (S_K : Set (Fin (N - 1) → ℝ)) = prop4K S_k c t)
    (h9_mem : ∀ t ∈ W, G.lamVec (G.thetaInv (0, t)) ∈ prop4K S_k c t)
    (hstep11 : ∀ (ξ : (Fin (N + 1) → ℝ) → Fin (N - 1) → ℝ),
      (∀ j : Fin (N - 1), ContDiffOn ℝ 1 (fun t => ξ t j) W) →
      (∀ t ∈ W, ξ t ∈ prop4K S_k c t) →
      ∀ t ∈ W,
        let Dξ : Fin (N - 1) → ℂ := fun j =>
          G.E0.apply (cplx (fun y => ξ (G.tVec y) j)) (G.thetaInv (0, t)) -
            ∑ b : Fin (N - 1), G.mu j b (G.thetaInv (0, t)) * (ξ t b : ℂ)
        (fun j => (Dξ j).re) ∈ prop4K S_k c t ∧
        (fun j => (Dξ j).im) ∈ prop4K S_k c t) :
    ∀ B ∈ iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N)),
      ∀ t ∈ W, (fun j : Fin (N - 1) => prop4Nu G B j (G.thetaInv (0, t))) ∈ prop4K S_k c t := by
  let S_gen : Set (CVField N) := {reField G.E0, imField G.E0}
  refine iteratedBrackets_ind (G := S_gen) (P := fun B => ∀ t ∈ W,
      (fun j : Fin (N - 1) => prop4Nu G B j (G.thetaInv (0, t))) ∈ prop4K S_k c t) ?_ ?_
  · intro Y hY t ht
    obtain ⟨S_K, hS_K⟩ := h8_sub t ht
    have hnu0 : (fun j : Fin (N - 1) => prop4Nu G Y j (G.thetaInv (0, t))) = 0 := by
      funext j
      rcases hY with rfl | rfl
      · have hd : dAt (cplx (G.s j)) (G.thetaInv (0, t)) ((reField G.E0).hol (G.thetaInv (0, t))) = 0 := by
          rw [reField_hol, Pi.smul_apply, ← Catlin.Cited.dAtCLM_apply,
            ContinuousLinearMap.map_smul_of_tower, Catlin.Cited.dAtCLM_apply, G.dAt_s_E0, smul_zero]
        unfold prop4Nu; rw [hd]; simp
      · have hd : dAt (cplx (G.s j)) (G.thetaInv (0, t)) ((imField G.E0).hol (G.thetaInv (0, t))) = 0 := by
          rw [imField_hol, Pi.smul_apply, ← Catlin.Cited.dAtCLM_apply, map_smul,
            Catlin.Cited.dAtCLM_apply, G.dAt_s_E0, smul_zero]
        unfold prop4Nu; rw [hd]; simp
    rw [hnu0, ← hS_K]
    exact S_K.zero_mem
  · intro X hX B hB hIH t ht
    obtain ⟨hB_sm, hB_real⟩ := iteratedBrackets_E0_smooth_real G B hB
    have hBs := ((frame G).2.2.1 B hB).1
    let ξ : (Fin (N + 1) → ℝ) → Fin (N - 1) → ℝ :=
      fun s j => prop4Nu G B j (G.thetaInv (0, s))
    have hnu_cd : ∀ j : Fin (N - 1), ContDiff ℝ ∞ (prop4Nu G B j) := by
      intro j
      have hB_hol_cd : ContDiff ℝ ∞ B.hol := contDiffOn_univ.mp hB_sm.1
      have hd_cd := contDiff_dAt_cplx (G.contDiff_s j) hB_hol_cd
      exact Complex.reCLM.contDiff.comp (contDiff_const.mul hd_cd)
    have hφ_cd : ContDiff ℝ ∞ (fun s : Fin (N + 1) → ℝ => G.thetaInv (0, s)) :=
      G.contDiff_thetaInv.comp (contDiff_const.prodMk contDiff_id)
    have hξ_cd : ∀ j : Fin (N - 1), ContDiffOn ℝ 1 (fun s => ξ s j) W := fun j =>
      ((hnu_cd j).comp hφ_cd).of_le (by simp) |>.contDiffOn
    have hDξ := hstep11 ξ hξ_cd hIH t ht
    let w := G.thetaInv (0, t)
    have hwM : w ∈ G.M := (G.mem_M_iff_exists_thetaInv w).mpr ⟨t, rfl⟩
    have hcongr_E0 : ∀ j : Fin (N - 1),
        G.E0.apply (cplx (fun y => ξ (G.tVec y) j)) w =
          G.E0.apply (cplx (prop4Nu G B j)) w := by
      intro j
      have hf1 : DifferentiableAt ℝ (cplx fun y => ξ (G.tVec y) j) w :=
        Complex.ofRealCLM.differentiableAt.comp w
          (((hnu_cd j).comp hφ_cd |>.comp (contDiff_pi.mpr fun l => G.contDiff_t l)).differentiable
            (by simp) |>.differentiableAt)
      have hf2 : DifferentiableAt ℝ (cplx (prop4Nu G B j)) w :=
        Complex.ofRealCLM.differentiableAt.comp w
          ((hnu_cd j).differentiable (by simp) |>.differentiableAt)
      refine Catlin.Cited.tangentDerivative_vfield_apply_congr G.isEmbeddedSubmanifold_M hwM
        (E0_mem_crTangent G hwM) hf1 hf2 (fun y hy => ?_)
      have hy_eq : G.thetaInv (0, G.tVec y) = y := by
        have hs0 : G.sVec y = 0 := funext hy
        calc G.thetaInv (0, G.tVec y) = G.thetaInv (G.sVec y, G.tVec y) := by rw [hs0]
          _ = G.thetaInv (G.theta y) := rfl
          _ = y := G.thetaInv_theta y
      simp [ξ, cplx, hy_eq]
    let β₁ : Cn N → ℝ := fun z => (B.hol z G.lastIdx).re
    let β₂ : Cn N → ℝ := fun z => (B.hol z G.lastIdx).im
    have hβ : ∀ z : Cn N,
        B.hol z =
          (∑ b : Fin (N - 1), dAt (cplx (G.s b)) z (B.hol z) • G.E b z) +
            ((β₁ z : ℂ) + Complex.I * (β₂ z : ℂ)) • G.E0 z := by
      intro z
      have hspan := (frame G).2.1 z |>.2
      have hz_mem : B.hol z ∈ Submodule.span ℂ
          (Set.range fun i : Option (Fin (N - 1)) => G.frameByOption i z) := by
        rw [hspan]; trivial
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz_mem
      have hsum : g none • G.E0 z + ∑ b : Fin (N - 1), g (some b) • G.E b z = B.hol z := by
        simpa [Fintype.sum_option, GraphData.frameByOption] using hg
      have hsome : ∀ j : Fin (N - 1), g (some j) = dAt (cplx (G.s j)) z (B.hol z) := by
        intro j
        have happ := congrArg (Catlin.Cited.dAtCLM (cplx (G.s j)) z) hsum
        simp only [map_add, map_smul, map_sum, Catlin.Cited.dAtCLM_apply, G.dAt_s_E0,
          G.dAt_s_E, smul_eq_mul, mul_zero, zero_add, mul_ite, mul_one,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at happ
        exact happ
      have hnone : g none = B.hol z G.lastIdx := by
        have hsum_last : (∑ b : Fin (N - 1), g (some b) • G.E b z) G.lastIdx = 0 := by
          have hmem : ∀ s : Finset (Fin (N - 1)), (∑ b ∈ s, g (some b) • G.E b z) G.lastIdx = 0 := fun s => by
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert b s hb ih =>
              rw [Finset.sum_insert hb, PiLp.add_apply, ih, add_zero, PiLp.smul_apply, smul_eq_mul,
                G.E_coord_lastIdx, mul_zero]
          exact hmem Finset.univ
        have hcoord := congrArg (fun u : Cn N => u G.lastIdx) hsum
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, G.E0_coord_lastIdx, mul_one,
          hsum_last, add_zero] at hcoord
        exact hcoord
      have hβ_eq : ((β₁ z : ℂ) + Complex.I * (β₂ z : ℂ)) = B.hol z G.lastIdx := by
        apply Complex.ext <;> simp [β₁, β₂]
      conv_lhs => rw [← hsum]
      rw [hnone, hβ_eq, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun b _ => by rw [hsome b]
    have hnb := (normalBracket G hB_sm (hB_real.isRealOn Set.univ) hBs hβ).2
    obtain ⟨S_K, hS_K⟩ := h8_sub t ht
    have hDν_re : (fun j : Fin (N - 1) =>
        (G.E0.apply (cplx (prop4Nu G B j)) w -
          ∑ b : Fin (N - 1), G.mu j b w * (prop4Nu G B b w : ℂ)).re) ∈ S_K := by
      have heq : (fun j : Fin (N - 1) =>
          (G.E0.apply (cplx (prop4Nu G B j)) w -
            ∑ b : Fin (N - 1), G.mu j b w * (prop4Nu G B b w : ℂ)).re) =
          fun j => (G.E0.apply (cplx (fun y => ξ (G.tVec y) j)) w -
            ∑ b : Fin (N - 1), G.mu j b w * (ξ t b : ℂ)).re := by
        funext j; rw [hcongr_E0 j]
      rw [← SetLike.mem_coe, heq, hS_K]; exact hDξ.1
    have hDν_im : (fun j : Fin (N - 1) =>
        (G.E0.apply (cplx (prop4Nu G B j)) w -
          ∑ b : Fin (N - 1), G.mu j b w * (prop4Nu G B b w : ℂ)).im) ∈ S_K := by
      have heq : (fun j : Fin (N - 1) =>
          (G.E0.apply (cplx (prop4Nu G B j)) w -
            ∑ b : Fin (N - 1), G.mu j b w * (prop4Nu G B b w : ℂ)).im) =
          fun j => (G.E0.apply (cplx (fun y => ξ (G.tVec y) j)) w -
            ∑ b : Fin (N - 1), G.mu j b w * (ξ t b : ℂ)).im := by
        funext j; rw [hcongr_E0 j]
      rw [← SetLike.mem_coe, heq, hS_K]; exact hDξ.2
    have hlam_K : G.lamVec w ∈ S_K := by rw [← SetLike.mem_coe, hS_K]; exact h9_mem t ht
    rcases hX with rfl | rfl
    · have heq : (fun j : Fin (N - 1) => prop4Nu G ((reField G.E0).bracket B) j w) =
          (fun j => (G.E0.apply (cplx (prop4Nu G B j)) w -
            ∑ b : Fin (N - 1), G.mu j b w * (prop4Nu G B b w : ℂ)).re) - β₂ w • G.lamVec w := by
        funext j
        exact (hnb j w).1
      rw [← hS_K, heq]
      exact S_K.sub_mem hDν_re (S_K.smul_mem (β₂ w) hlam_K)
    · have heq : (fun j : Fin (N - 1) => prop4Nu G ((imField G.E0).bracket B) j w) =
          (fun j => (G.E0.apply (cplx (prop4Nu G B j)) w -
            ∑ b : Fin (N - 1), G.mu j b w * (prop4Nu G B b w : ℂ)).im) - β₁ w • G.lamVec w := by
        funext j
        exact (hnb j w).2
      rw [← hS_K, heq]
      exact S_K.sub_mem hDν_im (S_K.smul_mem (β₁ w) hlam_K)

private theorem prop4_step13 {N : ℕ} (G : GraphData N)
    {W : Set (Fin (N + 1) → ℝ)} (hW_open : IsOpen W) (hW_zero : (0 : Fin (N + 1) → ℝ) ∈ W)
    (hW_span : ∀ t ∈ W, Catlin.C84.realTangent G.M (G.thetaInv (0, t)) =
      Submodule.span ℝ ((fun B : CVField N => B.hol (G.thetaInv (0, t))) ''
        iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N))))
    {S : Finset (Fin (N - 1) → ℕ)}
    {c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ}
    {k : ℕ} {α₀ : Fin (N - 1) → ℕ}
    (hα₀S : α₀ ∈ S) (hα₀deg : ∑ j : Fin (N - 1), α₀ j = k) (hα₀ne : c α₀ ≠ 0)
    (h8_sub : ∀ t ∈ W, ∃ S_K : Submodule ℝ (Fin (N - 1) → ℝ),
      (S_K : Set (Fin (N - 1) → ℝ)) = prop4K (S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)) c t)
    (hstep12 : ∀ B ∈ iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N)),
      ∀ t ∈ W, (fun j : Fin (N - 1) => prop4Nu G B j (G.thetaInv (0, t))) ∈
        prop4K (S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)) c t) :
    False := by
  let S_k := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
  have hP_zero : ∀ t ∈ W, ∀ ζ : Fin (N - 1) → ℝ, prop4P S_k c t ζ = 0 := by
    intro t ht ζ
    let w := G.thetaInv (0, t)
    have hwM : w ∈ G.M := (G.mem_M_iff_exists_thetaInv w).mpr ⟨t, rfl⟩
    obtain ⟨X, hX⟩ := (frame G).2.2.2.2 w hwM |>.2 ζ
    obtain ⟨S_K, hS_K⟩ := h8_sub t ht
    let Lν : Cn N →ₗ[ℝ] (Fin (N - 1) → ℝ) :=
      { toFun := fun v j => (-Complex.I * dAt (cplx (G.s j)) w v).re
        map_add' := fun u v => by
          funext j
          rw [← Catlin.Cited.dAtCLM_apply, map_add, Catlin.Cited.dAtCLM_apply,
            Catlin.Cited.dAtCLM_apply, mul_add, Complex.add_re]; rfl
        map_smul' := fun r v => by
          funext j
          have hr : (r • v : Cn N) = ((r : ℂ) • v) := by
            ext i; simp [Complex.real_smul]
          rw [hr, ← Catlin.Cited.dAtCLM_apply, map_smul, Catlin.Cited.dAtCLM_apply,
            smul_eq_mul]
          have hmul : -Complex.I * ((r : ℂ) * dAt (cplx (G.s j)) w v) =
              ((r : ℂ) * (-Complex.I * dAt (cplx (G.s j)) w v)) := by ring
          rw [hmul, Complex.re_ofReal_mul]; rfl }
    have h_mem_comap : X.1 ∈ S_K.comap Lν := by
      have hX_span : X.1 ∈ Submodule.span ℝ
          ((fun B : CVField N => B.hol w) ''
            iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N))) := by
        rw [← hW_span t ht]; exact X.2
      have hle : Submodule.span ℝ ((fun B : CVField N => B.hol w) ''
          iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N))) ≤
          S_K.comap Lν := by
        rw [Submodule.span_le]
        rintro _ ⟨B, hB, rfl⟩
        change Lν (B.hol w) ∈ S_K
        rw [← SetLike.mem_coe, hS_K]
        exact hstep12 B hB t ht
      exact hle hX_span
    have hζ_mem : ζ ∈ prop4K S_k c t := by
      rw [← hS_K, ← hX]
      exact h_mem_comap
    exact hζ_mem
  let P_poly : MvPolynomial (Fin (N - 1)) (MvPolynomial (Fin (N + 1)) ℝ) :=
    ∑ α ∈ S_k, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (c α)
  have hP_poly_eval : ∀ t ∈ W, ∀ v ∈ (Set.univ : Set (Fin (N - 1) → ℝ)),
      MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval t) P_poly) = 0 := by
    intro t ht v _
    have hev : MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval t) P_poly) =
        prop4P S_k c t v := by
      simp only [P_poly, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial, prop4P]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finsupp.prod_fintype _ _ (by simp)]; rfl
    rw [hev]
    exact hP_zero t ht v
  have hP_poly_zero : P_poly = 0 :=
    Catlin.Cited.polyOpenZero_param_coeff hW_open ⟨0, hW_zero⟩ isOpen_univ ⟨0, Set.mem_univ 0⟩
      hP_poly_eval
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin (N - 1)) (MvPolynomial (Fin (N + 1)) ℝ) =>
      Q.coeff (Finsupp.equivFunOnFinite.symm α₀)) hP_poly_zero
  have hα₀_Sk : α₀ ∈ S_k := Finset.mem_filter.mpr ⟨hα₀S, hα₀deg⟩
  have hcoeff_lhs :
      P_poly.coeff (Finsupp.equivFunOnFinite.symm α₀) = c α₀ := by
    simp only [P_poly, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single α₀]
    · simp [MvPolynomial.coeff_monomial]
    · intro α _ hne
      have hinj : Finsupp.equivFunOnFinite.symm α ≠ Finsupp.equivFunOnFinite.symm α₀ :=
        fun h => hne (Finsupp.equivFunOnFinite.symm.injective h)
      simp [MvPolynomial.coeff_monomial, hinj]
    · intro hnot; exact False.elim (hnot hα₀_Sk)
  rw [hcoeff_lhs, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact hα₀ne hcoeff

/-- [df78:prop:4] Diederich–Fornæss Proposition 4: global vanishing of a plurisubharmonic real polynomial from vanishing along a bracket-generated generic graph submanifold. -/
theorem prop4 {N : ℕ} (G : GraphData N) {ψ : Cn N → ℝ} (hψ_poly : IsRealPoly ψ)
    (h1 : Catlin.C84.IsPshOn Set.univ ψ)
    (h2 : ∀ w ∈ G.M, ψ w = 0)
    (h3 : ∀ w ∈ G.M, leviAt (cplx ψ) w (G.E0 w) (G.E0 w) = 0)
    (h4 : Catlin.C84.realTangent G.M 0 =
      Submodule.span ℝ
        ((fun B : CVField N => B.hol 0) ''
          iteratedBrackets ({reField G.E0, imField G.E0} : Set (CVField N)))) :
    ∀ w : Cn N, ψ w = 0 := by
  have step1 := prop4_step1 G h4
  obtain ⟨W, hW_open, hW_zero, hW_span⟩ := step1
  have step2 := prop4_step2 G hψ_poly h1 h2 h3 hW_span
  by_contra hnot
  push Not at hnot
  obtain ⟨w₀, hw₀⟩ := hnot
  obtain ⟨S, c, h_exp_uv, h_exp_w⟩ := G.exists_poly_expansion hψ_poly
  have step3 : ∃ k : ℕ,
      (∃ α ∈ S, (∑ j : Fin (N - 1), α j) = k ∧ c α ≠ 0) ∧
      (∀ α ∈ S, (∑ j : Fin (N - 1), α j) < k → c α = 0) := by
    classical
    let S₀ : Finset (Fin (N - 1) → ℕ) := S.filter (fun α => c α ≠ 0)
    have hS₀_ne : S₀.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have hc0 : ∀ α ∈ S, c α = 0 := by
        intro α hα
        by_contra hne
        have hmem : α ∈ S₀ := Finset.mem_filter.mpr ⟨hα, hne⟩
        rw [h_empty] at hmem
        exact Finset.notMem_empty α hmem
      have hψ0 : ψ w₀ = 0 := by
        rw [h_exp_w w₀]
        refine Finset.sum_eq_zero fun α hα => by simp [hc0 α hα]
      exact hw₀ hψ0
    let D : Finset ℕ := S₀.image (fun α => ∑ j : Fin (N - 1), α j)
    let k : ℕ := D.min' (hS₀_ne.image _)
    obtain ⟨α, hαS₀, hαdeg⟩ := Finset.mem_image.mp (Finset.min'_mem D (hS₀_ne.image _))
    obtain ⟨hαS, hαne⟩ := Finset.mem_filter.mp hαS₀
    refine ⟨k, ⟨α, hαS, hαdeg, hαne⟩, fun β hβS hβdeg => ?_⟩
    by_contra hβne
    have hk_le : k ≤ ∑ j : Fin (N - 1), β j :=
      Finset.min'_le D _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hβS, hβne⟩))
    omega
  obtain ⟨k, ⟨α₀, hα₀S, hα₀deg, hα₀ne⟩, hmin⟩ := step3
  have step4 := prop4_step4 G h2 hW_open hW_zero step2 h_exp_uv h_exp_w hα₀S hα₀deg hα₀ne hmin
  let S_k : Finset (Fin (N - 1) → ℕ) := S.filter (fun α => (∑ j : Fin (N - 1), α j) = k)
  have step5 :
      (∀ t : Fin (N + 1) → ℝ, ∃ p : MvPolynomial (Fin (N - 1)) ℝ,
        p.IsHomogeneous k ∧ ∀ v : Fin (N - 1) → ℝ, prop4P S_k c t v = MvPolynomial.eval v p) ∧
      (∀ w ξ : Cn N, 0 ≤ (leviAt (cplx ψ) w ξ ξ).re) := by
    refine ⟨fun t => ?_, fun w ξ => h1.2 w (Set.mem_univ w) ξ⟩
    refine ⟨∑ α ∈ S_k, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α)
        (MvPolynomial.eval t (c α)), ?_, ?_⟩
    · refine Finset.sum_induction _ (fun p : MvPolynomial (Fin (N - 1)) ℝ => p.IsHomogeneous k)
        (fun _ _ hp hq => hp.add hq) (MvPolynomial.isHomogeneous_zero (Fin (N - 1)) ℝ k)
        fun α hα => ?_
      apply MvPolynomial.isHomogeneous_monomial
      have hαdeg : ∑ j : Fin (N - 1), α j = k := (Finset.mem_filter.mp hα).2
      change ∑ i ∈ (Finsupp.equivFunOnFinite.symm α).support,
          (Finsupp.equivFunOnFinite.symm α) i = k
      rw [Finset.sum_subset (Finset.subset_univ _)]
      · simpa using hαdeg
      · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
    · intro v
      simp only [prop4P, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finsupp.prod_fintype _ _ (by simp)]; rfl
  have step6 := prop4_step6 G
  have step7a := prop4_step7a G h_exp_w step4 hmin
  have step7b := prop4_step7b G h_exp_w step4 hmin
  have step7c := prop4_step7c G h_exp_w step4 hmin
  have step7 := fun (t₀ : Fin (N + 1) → ℝ) (_ : t₀ ∈ W) (v : Fin (N - 1) → ℝ) =>
    And.intro (step7a t₀ v) (And.intro (step7b t₀ v) (step7c t₀ v))
  have step8 := fun t₀ (_ : t₀ ∈ W) => prop4_step8 G h1 step4 step7a t₀
  have step9 : ∀ t₀ ∈ W,
      G.lamVec (G.thetaInv (0, t₀)) ∈ prop4K S_k c t₀ ∧
      ∀ v : Fin (N - 1) → ℝ,
        fderiv ℝ (prop4P S_k c t₀) v (G.lamVec (G.thetaInv (0, t₀))) = 0 := by
    intro t₀ ht₀
    have hnonneg : ∀ v : Fin (N - 1) → ℝ,
        0 ≤ fderiv ℝ (prop4P S_k c t₀) v (G.lamVec (G.thetaInv (0, t₀))) := by
      intro v
      obtain ⟨M, _, hMb⟩ := step7b t₀ v
      let γ : ℝ → Cn N := fun ε => G.thetaInv (ε • v, t₀)
      let q : ℝ → ℝ := fun ε => (leviAt (cplx ψ) (γ ε) (G.E0 (γ ε)) (G.E0 (γ ε))).re
      have hk1 : (k - 1) + 1 = k := by omega
      exact epsLemma.1 (k - 1) q (fderiv ℝ (prop4P S_k c t₀) v (G.lamVec (G.thetaInv (0, t₀))))
        ⟨M, 1, one_pos, fun ε hε => by rw [hk1]; exact hMb ε hε⟩
        ⟨1, one_pos, fun ε _ => step5.2 (γ ε) (G.E0 (γ ε))⟩
    have hmem := (step8 t₀ ht₀).2.2.2.1 _ hnonneg
    exact ⟨hmem, ((step8 t₀ ht₀).2.2.1 _ hmem).1⟩
  have step10 : ∀ t₀ ∈ W, ∀ ξ ∈ prop4K S_k c t₀, ∀ v : Fin (N - 1) → ℝ,
      ∑ α ∈ S_k, G.E0.apply (cplx (fun y => MvPolynomial.eval (G.tVec y) (c α)))
          (G.thetaInv (0, t₀)) *
        (fderiv ℝ (fun u : Fin (N - 1) → ℝ => ∏ m : Fin (N - 1), u m ^ α m) v ξ : ℂ) =
      - ∑ j : Fin (N - 1),
          (∑ b : Fin (N - 1), G.mu j b (G.thetaInv (0, t₀)) * (ξ b : ℂ)) *
          (fderiv ℝ (prop4P S_k c t₀) v (Pi.single j (1 : ℝ)) : ℂ) :=
    fun t₀ ht₀ ξ hξ v => prop4_step10 G hψ_poly h1 step4 step7a step7b step7c
      t₀ ξ ((step8 t₀ ht₀).2.2.1 ξ hξ).2 (step9 t₀ ht₀).2 v
  have step11 := prop4_step11 G hW_open
    (fun t ht ξ hξ v => ((step8 t ht).2.2.1 ξ hξ).1 v)
    (fun t ht ζ hζ => (step8 t ht).2.2.2.2 ζ hζ)
    step10
  have step12 := prop4_step12 G hW_open
    (fun t ht => (step8 t ht).2.1)
    (fun t ht => (step9 t ht).1)
    step11
  have step13 := prop4_step13 G hW_open hW_zero hW_span hα₀S hα₀deg hα₀ne
    (fun t ht => (step8 t ht).2.1)
    step12
  exact step13.elim

end Catlin.DF78
