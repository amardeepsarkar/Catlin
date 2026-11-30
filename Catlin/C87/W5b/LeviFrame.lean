import Catlin.C87.W5a.AdaptedFrame
import Catlin.C87.W5a.Hq
import Catlin.C87.W5a.LeviPseudoconvexOn
import Catlin.C87.W5b.HessianFrame
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

private lemma applyBar_eq_zero_of_eqOn_zero {n : ℕ} (M : VField n) {W : Set (Cn n)}
    (hW : IsOpen W) {g : Cn n → ℂ} (hg : ∀ w ∈ W, g w = 0) {z : Cn n} (hz : z ∈ W) :
    M.applyBar g z = 0 := by
  have hev : g =ᶠ[nhds z] (fun _ => (0 : ℂ)) :=
    Filter.eventually_of_mem (hW.mem_nhds hz) hg
  have hdzbar : ∀ b : Fin n, dzbar b g z = 0 := fun b => by
    rw [dzbar_congr_of_eventuallyEq hev b]
    simp [dzbar, dzbarDir]
  simp [VField.applyBar_def, hdzbar]

private lemma dAt_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : Cn n → ℂ) (z : Cn n)
    (v : ι → Cn n) :
    dAt f z (∑ j ∈ s, v j) = ∑ j ∈ s, dAt f z (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dAt_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dAt_eq_dzDir, dzDir_add_dir,
      ← dAt_eq_dzDir, ← dAt_eq_dzDir, ih]

private lemma dAt_smul {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (c : ℂ) (v : Cn n) :
    dAt f z (c • v) = c * dAt f z v := by
  rw [dAt_eq_dzDir, dzDir_smul_dir, ← dAt_eq_dzDir]

private lemma leviAt_add_left {n : ℕ} (f : Cn n → ℂ) (z ξ₁ ξ₂ η : Cn n) :
    leviAt f z (ξ₁ + ξ₂) η = leviAt f z ξ₁ η + leviAt f z ξ₂ η := by
  simp only [leviAt_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma leviAt_add_right {n : ℕ} (f : Cn n → ℂ) (z ξ η₁ η₂ : Cn n) :
    leviAt f z ξ (η₁ + η₂) = leviAt f z ξ η₁ + leviAt f z ξ η₂ := by
  simp only [leviAt_def, PiLp.add_apply, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma leviAt_smul_left {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (c : ℂ) (ξ η : Cn n) :
    leviAt f z (c • ξ) η = c * leviAt f z ξ η := by
  simp only [leviAt_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma leviAt_smul_right {n : ℕ} (f : Cn n → ℂ) (z : Cn n) (c : ℂ) (ξ η : Cn n) :
    leviAt f z ξ (c • η) = conj c * leviAt f z ξ η := by
  simp only [leviAt_def, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma leviAt_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : Cn n → ℂ) (z : Cn n)
    (v : ι → Cn n) (η : Cn n) :
    leviAt f z (∑ j ∈ s, v j) η = ∑ j ∈ s, leviAt f z (v j) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leviAt_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, leviAt_add_left, ih]

private lemma leviAt_sum_right {n : ℕ} {ι : Type*} (t : Finset ι) (f : Cn n → ℂ) (z : Cn n)
    (ξ : Cn n) (w : ι → Cn n) :
    leviAt f z ξ (∑ k ∈ t, w k) = ∑ k ∈ t, leviAt f z ξ (w k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [leviAt_def]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, leviAt_add_right, ih]

private lemma leviAt_cplx_im_eq_zero {n : ℕ} {r : Cn n → ℝ} {z : Cn n}
    (hr : ContDiffAt ℝ 2 (cplx r) z) (ξ : Cn n) :
    (leviAt (cplx r) z ξ ξ).im = 0 := by
  have hconj : conj (leviAt (cplx r) z ξ ξ) = leviAt (cplx r) z ξ ξ := by
    simp only [leviAt_def, map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hcplx : (fun y => conj (cplx r y)) = cplx r := by
      funext y; simp [cplx]
    have hba : conj (dz b (dzbar a (cplx r)) z) = dz a (dzbar b (cplx r)) z := by
      rw [dz_dzbar_comm hr b a, conj_dzbar,
        show (fun x => conj (dz b (cplx r) x)) = dzbar b (cplx r) from by
          funext y; rw [conj_dz, hcplx]]
    rw [hba]
    ring
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- [pde:lem:levi-frame] Tangential Levi form identity `r_{L_j L̄_k} = ν_r α^n_{jk}` on `W` for `1 ≤ j, k ≤ n - 1` and positive semidefiniteness on `bΩ ∩ W` under Levi pseudoconvexity. -/
theorem leviFrame {n : ℕ} {S : Setting n} {W : Set (Cn n)} {L : Fin n → VField n}
    (hL : AdaptedFrame S W L) :
    let α : Fin n → Fin n → Fin n → Cn n → ℂ := fun j k m z =>
      ∑ a : Fin n,
        dualCoframeMatrix L z m a *
          ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a
    (∀ j k : Fin n, j ≠ S.normalIdx → k ≠ S.normalIdx → ∀ z ∈ W,
      leviMatrixInFrame S.r L z j k = (nu_r S L z : ℂ) * α j k S.normalIdx z) ∧
    (LeviPseudoconvexOn S W →
      ∀ z ∈ frontier S.Ω ∩ W, ∀ c : Fin n → ℂ,
        (∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
          leviMatrixInFrame S.r L z j k * c j * conj (c k)).im = 0 ∧
        0 ≤ (∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
          leviMatrixInFrame S.r L z j k * c j * conj (c k)).re) := by
  intro α
  have hr_smooth : ContDiffOn ℝ 2 (cplx S.r) W :=
    ((Complex.ofRealCLM.contDiff.comp S.isDef.smooth).contDiffOn).of_le (by simp)
  have step1 : ∀ (j k : Fin n) (z : Cn n), z ∈ W →
      leviMatrixInFrame S.r L z j k =
        (L k).applyBar ((L j).apply (cplx S.r)) z +
          ∑ m : Fin n, α j k m z * (L m).apply (cplx S.r) z := by
    have hhess := (hessianFrame hL hL.isOpen_W Set.Subset.rfl).2.1 hr_smooth
    intro j k z hz
    exact hhess j k z hz
  have step2 : ∀ j k : Fin n, j ≠ S.normalIdx → k ≠ S.normalIdx → ∀ z ∈ W,
      leviMatrixInFrame S.r L z j k = (nu_r S L z : ℂ) * α j k S.normalIdx z := by
    intro j k hj _ z hz
    rw [step1 j k z hz]
    have hbar0 : (L k).applyBar ((L j).apply (cplx S.r)) z = 0 :=
      applyBar_eq_zero_of_eqOn_zero (L k) hL.isOpen_W
        (fun w hw => hL.tangential j hj w hw) hz
    have hsum : (∑ m : Fin n, α j k m z * (L m).apply (cplx S.r) z) =
        α j k S.normalIdx z * (L S.normalIdx).apply (cplx S.r) z := by
      refine Finset.sum_eq_single S.normalIdx ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro m _ hm
      rw [hL.tangential m hm z hz, mul_zero]
    rw [hbar0, zero_add, hsum, hL.apply_normal_eq_nu_r hz, mul_comm]
  have step3 : LeviPseudoconvexOn S W →
      ∀ z ∈ frontier S.Ω ∩ W, ∀ c : Fin n → ℂ,
        (∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
          leviMatrixInFrame S.r L z j k * c j * conj (c k)).im = 0 ∧
        0 ≤ (∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
          leviMatrixInFrame S.r L z j k * c j * conj (c k)).re := by
    intro hpsc z hz c
    let s : Finset (Fin n) := Finset.univ.erase S.normalIdx
    let Lc : Cn n := ∑ j ∈ s, c j • L j z
    have htan : dAt (cplx S.r) z Lc = 0 := by
      change dAt (cplx S.r) z (∑ j ∈ s, c j • L j z) = 0
      rw [dAt_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_ne : j ≠ S.normalIdx := (Finset.mem_erase.mp hj).1
      rw [dAt_smul, dAt_eq_dzDir, ← VField.apply_eq_dzDir,
        hL.tangential j hj_ne z hz.2, mul_zero]
    have hsesq :
        (∑ j ∈ s, ∑ k ∈ s, leviMatrixInFrame S.r L z j k * c j * conj (c k)) =
          leviAt (cplx S.r) z Lc Lc := by
      change (∑ j ∈ s, ∑ k ∈ s, leviMatrixInFrame S.r L z j k * c j * conj (c k)) =
        leviAt (cplx S.r) z (∑ j ∈ s, c j • L j z) (∑ k ∈ s, c k • L k z)
      rw [leviAt_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [leviAt_smul_left, leviAt_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [leviAt_smul_right]
      change leviAt (cplx S.r) z (L j z) (L k z) * c j * conj (c k) =
        c j * (conj (c k) * leviAt (cplx S.r) z (L j z) (L k z))
      ring
    have hr_at : ContDiffAt ℝ 2 (cplx S.r) z :=
      ((Complex.ofRealCLM.contDiff.comp S.isDef.smooth).of_le (by simp)).contDiffAt
    rw [hsesq]
    exact ⟨leviAt_cplx_im_eq_zero hr_at Lc,
      (leviPseudoconvexOn_iff_frontier S W).mp hpsc z hz Lc htan⟩
  exact ⟨step2, step3⟩

end Catlin.C87
