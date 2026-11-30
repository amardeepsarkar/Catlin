import Catlin.C87.W5d.OneSidedC2
import Catlin.C87.W5a.ExistsBoundaryChart
import Catlin.C87.W5a.HqEigen
import Catlin.C87.W5b.HessianFrame
import Catlin.C87.W5b.IbpChart
import Catlin.Cited.SmoothUrysohn
import Catlin.Standard.Calculus.LebesgueBalls
import Catlin.Standard.Calculus.MeanValue

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder

namespace Catlin.C87

private lemma cn_sum_apply_aux {n : ℕ} (s : Finset (Fin n)) (v : Fin n → Cn n) (j : Fin n) :
    (∑ l ∈ s, v l) j = ∑ l ∈ s, v l j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

private lemma Hq_eq_of_isOrthonormalAt {n p q : ℕ} (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {G : Matrix (Fin n) (Fin n) ℂ} {L L' : Fin n → Cn n}
    (hL : IsOrthonormalAt G L) (hL' : IsOrthonormalAt G L')
    {lam : Cn n → ℝ} {z : Cn n}
    (hlam : ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ z ∈ U₀ ∧ ContDiffOn ℝ 2 lam U₀)
    (f : FormFiber n p q) :
    Hq lam L' z f = Hq lam L z f := by
  let M : Matrix (Fin n) (Fin n) ℂ := frameMatrix L
  let M' : Matrix (Fin n) (Fin n) ℂ := frameMatrix L'
  have hM_det : M.det ≠ 0 := hL.det_frameMatrix_ne_zero
  let A : Matrix (Fin n) (Fin n) ℂ := M⁻¹ * M'
  let U : Matrix (Fin n) (Fin n) ℂ := A.transpose
  have hMA : M * A = M' := by
    dsimp only [A]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_det.isUnit, Matrix.one_mul]
  have hL'_eq : ∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j := by
    intro a
    apply Cn.ext
    intro i
    rw [cn_sum_apply_aux]
    have hMA_ia : (M * A) i a = M' i a := congrFun (congrFun hMA i) a
    change M' i a = ∑ j : Fin n, (U a j • L j) i
    rw [← hMA_ia, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change M i j * A j a = U a j * L j i
    dsimp only [U, M, frameMatrix, Matrix.transpose_apply]
    ring
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hmL : M.transpose * G * M.map conj = 1 := (isOrthonormalAt_iff_matrix G L).mp hL
    have hmL' : M'.transpose * G * M'.map conj = 1 := (isOrthonormalAt_iff_matrix G L').mp hL'
    have htr : M'.transpose = U * M.transpose := by
      rw [← hMA, Matrix.transpose_mul]
    have hconj : M'.map conj = (M.map conj) * (A.map conj) := by
      rw [← hMA, Matrix.map_mul]
    have hUconj : U.conjTranspose = A.map conj := by
      ext i j
      rfl
    rw [hUconj]
    calc U * A.map conj
        = U * 1 * A.map conj := by rw [Matrix.mul_one]
      _ = U * (M.transpose * G * M.map conj) * A.map conj := by rw [hmL]
      _ = (U * M.transpose) * G * (M.map conj * A.map conj) := by
          simp only [Matrix.mul_assoc]
      _ = M'.transpose * G * M'.map conj := by rw [← htr, ← hconj]
      _ = 1 := hmL'
  exact ((HqEigen hp hq1 hqn hL hlam).1 U L' hU_mem hL'_eq).1 f

private lemma contDiff_of_open_compl_closed {n : ℕ} {k : WithTop ℕ∞}
    {U K : Set (Cn n)} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {F : Cn n → ℂ} (hFU : ContDiffOn ℝ k F U) (hF0 : ∀ z, z ∉ K → F z = 0) :
    ContDiff ℝ k F := by
  have hKc : IsOpen Kᶜ := hK.isOpen_compl
  have hFKc : ContDiffOn ℝ k F Kᶜ :=
    (contDiffOn_const (c := (0 : ℂ))).congr (fun z hz => hF0 z hz)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hzU : z ∈ U
  · exact hFU.contDiffAt (hU.mem_nhds hzU)
  · have hzKc : z ∈ Kᶜ := fun hzK => hzU (hKU hzK)
    exact hFKc.contDiffAt (hKc.mem_nhds hzKc)

private lemma contDiffOn_vfield_apply_of_le {n : ℕ} {k m : WithTop ℕ∞}
    (hk : k ≤ ∞) (hkm : k + 1 ≤ m) {U : Set (Cn n)} (hU : IsOpen U)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ m f U) :
    ContDiffOn ℝ k (L.apply f) U ∧ ContDiffOn ℝ k (L.applyBar f) U := by
  have hfd : ContDiffOn ℝ k (fderiv ℝ f) U := hf.fderiv_of_isOpen hU hkm
  have hLk : ContDiffOn ℝ k L U := hL.of_le hk
  have h1 : ContDiffOn ℝ k (fun z => fderiv ℝ f z (L z)) U := hfd.clm_apply hLk
  have h2 : ContDiffOn ℝ k (fun z => fderiv ℝ f z (Complex.I • L z)) U :=
    hfd.clm_apply (hLk.const_smul Complex.I)
  have e1 : L.apply f = fun z => (1 / 2 : ℂ) *
      (fderiv ℝ f z (L z) - Complex.I * fderiv ℝ f z (Complex.I • L z)) := by
    funext z; rw [VField.apply_eq_dzDir]; rfl
  have e2 : L.applyBar f = fun z => (1 / 2 : ℂ) *
      (fderiv ℝ f z (L z) + Complex.I * fderiv ℝ f z (Complex.I • L z)) := by
    funext z; rw [VField.applyBar_eq_dzbarDir]; rfl
  refine ⟨?_, ?_⟩
  · rw [e1]; exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul h2))
  · rw [e2]; exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul h2))

private lemma contDiffOn_frameAlpha {n : ℕ} {S : Setting n} {W : Set (Cn n)}
    {L : Fin n → VField n} (hL : AdaptedFrame S W L) (j k m : Fin n) :
    ContDiffOn ℝ ∞
      (fun z => ∑ a : Fin n, dualCoframeMatrix L z m a *
        ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a) W := by
  refine ContDiffOn.sum fun a _ => ?_
  have hd : ContDiffOn ℝ ∞ (fun z => dualCoframeMatrix L z m a) W :=
    hL.contDiffOn_dualCoframeMatrix m a
  have hbr : ∀ z, ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a =
      -((L k).applyBar ((L j).coeff a) z) := by
    intro z
    have h0 : (0 : VField n).coeff a = fun _ => (0 : ℂ) := rfl
    have hdz0 : ∀ b : Fin n, dz b (fun _ : Cn n => (0 : ℂ)) z = 0 := fun b => by
      simp [dz, dzDir]
    simp only [CVField.bracket, VField.ofCoeff_apply, CVField.ofBar_hol, CVField.ofHol_hol, h0,
      CVField.apply_ofHol, CVField.apply_ofBar, VField.apply_def, hdz0, mul_zero,
      Finset.sum_const_zero, zero_sub]
  have heq : (fun z => dualCoframeMatrix L z m a *
        ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a) =
      fun z => dualCoframeMatrix L z m a * -((L k).applyBar ((L j).coeff a) z) := by
    funext z; rw [hbr z]
  rw [heq]
  have hLj : ContDiffOn ℝ ∞ ((L j).coeff a) W :=
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (hL.smooth_L j) a
  have hbar : ContDiffOn ℝ ∞ ((L k).applyBar ((L j).coeff a)) W :=
    (contDiffOn_vfield_apply_of_le le_rfl (by simp) hL.isOpen_W (hL.smooth_L k) hLj).2
  exact hd.mul hbar.neg

private lemma vfield_apply_sum_aux {n : ℕ} {ι : Type*} [DecidableEq ι]
    (L : VField n) (s : Finset ι) {F : ι → Cn n → ℂ} {z : Cn n}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    L.apply (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, L.apply (F i) z := by
  induction s using Finset.induction_on with
  | empty => simp [VField.apply_def, dz, dzDir]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_diff : DifferentiableAt ℝ (F a) z := hF a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun w => ∑ i ∈ s, F i w) z :=
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    change L.apply (F a + fun w => ∑ i ∈ s, F i w) z = _
    rw [L.apply_add ha_diff hs_diff, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

private noncomputable def holCoordCoeff {n : ℕ} (L : VField n) (μ : Fin (2 * n)) (z : Cn n) : ℂ :=
  let a : Fin n := ⟨μ.val / 2, Nat.div_lt_of_lt_mul μ.isLt⟩
  if μ.val % 2 = 0 then (1 / 2 : ℂ) * L z a else -(1 / 2 : ℂ) * Complex.I * L z a

private noncomputable def antiholCoordCoeff {n : ℕ} (L : VField n) (μ : Fin (2 * n))
    (z : Cn n) : ℂ :=
  let a : Fin n := ⟨μ.val / 2, Nat.div_lt_of_lt_mul μ.isLt⟩
  if μ.val % 2 = 0 then (1 / 2 : ℂ) * conj (L z a) else (1 / 2 : ℂ) * Complex.I * conj (L z a)

private lemma contDiffOn_holCoordCoeff {n : ℕ} {W : Set (Cn n)} {L : VField n}
    (hL : ContDiffOn ℝ ∞ L W) (μ : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (holCoordCoeff L μ) W := by
  have hLa : ContDiffOn ℝ ∞ (fun z => L z ⟨μ.val / 2, Nat.div_lt_of_lt_mul μ.isLt⟩) W :=
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hL _
  unfold holCoordCoeff
  split_ifs
  · exact contDiffOn_const.mul hLa
  · exact contDiffOn_const.mul hLa

private lemma contDiffOn_antiholCoordCoeff {n : ℕ} {W : Set (Cn n)} {L : VField n}
    (hL : ContDiffOn ℝ ∞ L W) (μ : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (antiholCoordCoeff L μ) W := by
  have hLa : ContDiffOn ℝ ∞ (fun z => conj (L z ⟨μ.val / 2, Nat.div_lt_of_lt_mul μ.isLt⟩)) W :=
    Complex.conjCLE.contDiff.comp_contDiffOn ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hL _)
  unfold antiholCoordCoeff
  split_ifs
  · exact contDiffOn_const.mul hLa
  · exact contDiffOn_const.mul hLa

private lemma fderiv_cplx_apply {n : ℕ} (f : Cn n → ℝ) (z v : Cn n) :
    fderiv ℝ (cplx f) z v = (fderiv ℝ f z v : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f z
  · have h := (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ f) z v = _
    rw [h]
    rfl
  · have hnot : ¬ DifferentiableAt ℝ (cplx f) z := fun hc =>
      hf (Complex.reCLM.differentiableAt.comp z hc)
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hf]
    simp

private lemma sum_fin_two_mul_eq {n : ℕ} (g : Fin (2 * n) → ℂ) :
    (∑ μ : Fin (2 * n), g μ) =
      ∑ a : Fin n,
        (g ⟨2 * a.val, by omega⟩ + g ⟨2 * a.val + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨a, b⟩ => ⟨2 * a.val + b.val, by omega⟩
      invFun := fun μ => (⟨μ.val / 2, by omega⟩, ⟨μ.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨a, b⟩ => by ext <;> dsimp only <;> omega
      right_inv := fun μ => by ext; dsimp only; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_two]
  rfl

private lemma vfield_apply_cplx_eq_sum {n : ℕ} (L : VField n) (f : Cn n → ℝ) (z : Cn n) :
    L.apply (cplx f) z = ∑ μ : Fin (2 * n), holCoordCoeff L μ z * (cnRealPartial1 μ f z : ℂ) := by
  rw [sum_fin_two_mul_eq, VField.apply_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0_mod : (2 * a.val) % 2 = 0 := by omega
  have h1_mod : ¬ ((2 * a.val + 1) % 2 = 0) := by omega
  have h0_div : (⟨(2 * a.val) / 2, by omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
  have h1_div : (⟨(2 * a.val + 1) / 2, by omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
  simp only [holCoordCoeff, cnRealPartial1, cnRealBasisVec, h0_mod, ↓reduceIte, h1_mod,
    h0_div, h1_div, dz, dzDir, fderiv_cplx_apply]
  ring

private lemma vfield_applyBar_cplx_eq_sum {n : ℕ} (L : VField n) (f : Cn n → ℝ) (z : Cn n) :
    L.applyBar (cplx f) z =
      ∑ μ : Fin (2 * n), antiholCoordCoeff L μ z * (cnRealPartial1 μ f z : ℂ) := by
  rw [sum_fin_two_mul_eq, VField.applyBar_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0_mod : (2 * a.val) % 2 = 0 := by omega
  have h1_mod : ¬ ((2 * a.val + 1) % 2 = 0) := by omega
  have h0_div : (⟨(2 * a.val) / 2, by omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
  have h1_div : (⟨(2 * a.val + 1) / 2, by omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
  simp only [antiholCoordCoeff, cnRealPartial1, cnRealBasisVec, h0_mod, ↓reduceIte, h1_mod,
    h0_div, h1_div, dzbar, dzbarDir, fderiv_cplx_apply]
  ring

private lemma vfield_apply_mul_cplx {n : ℕ} (L : VField n) {c : Cn n → ℂ} {g : Cn n → ℝ}
    {z : Cn n} (hc : DifferentiableAt ℝ c z) (hg : DifferentiableAt ℝ g z) :
    L.apply (fun w => c w * (g w : ℂ)) z =
      L.apply c z * (g z : ℂ) +
        ∑ μ : Fin (2 * n), (c z * holCoordCoeff L μ z) * (cnRealPartial1 μ g z : ℂ) := by
  have hg' : DifferentiableAt ℝ (cplx g) z := Complex.ofRealCLM.differentiableAt.comp z hg
  change L.apply (c * cplx g) z = _
  rw [L.apply_mul hc hg', vfield_apply_cplx_eq_sum L g z, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => by ring

private lemma eq_zero_of_notMem_tsupport {n : ℕ} {ψ : Cn n → ℂ} {z : Cn n}
    (hz : z ∉ tsupport ψ) :
    ψ z = 0 ∧ fderiv ℝ ψ z = 0 ∧
      (∀ L : VField n, L.apply ψ z = 0 ∧ L.applyBar ψ z = 0) ∧
      (∀ X : CVField n, X.apply ψ z = 0) := by
  have h0 : ψ =ᶠ[nhds z] 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hfd : fderiv ℝ ψ z = 0 := by
    rw [h0.fderiv_eq]
    exact fderiv_const_apply (0 : ℂ)
  refine ⟨h0.eq_of_nhds, hfd, fun L => ⟨?_, ?_⟩, fun X => ?_⟩
  · simp [VField.apply_eq_dzDir, dzDir, hfd]
  · simp [VField.applyBar_eq_dzbarDir, dzbarDir, hfd]
  · simp [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir, hfd]

private lemma real_eq_zero_of_notMem_tsupport {n : ℕ} {ψ : Cn n → ℝ} {z : Cn n}
    (hz : z ∉ tsupport ψ) :
    ψ z = 0 ∧
      (∀ ν : Fin (2 * n), cnRealPartial1 ν ψ z = 0) ∧
      (∀ μ ν : Fin (2 * n), cnRealPartial2 μ ν ψ z = 0) := by
  have h0 : ψ =ᶠ[nhds z] 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hp1 : ∀ ν : Fin (2 * n), cnRealPartial1 ν ψ =ᶠ[nhds z] 0 := by
    intro ν
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
    have hw0 : ψ =ᶠ[nhds w] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hw] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ ψ w = 0 := by rw [hw0.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    simp [cnRealPartial1, hfd]
  refine ⟨h0.eq_of_nhds, fun ν => (hp1 ν).eq_of_nhds, fun μ ν => ?_⟩
  have hfd1 : fderiv ℝ (cnRealPartial1 ν ψ) z = 0 := by
    rw [(hp1 ν).fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  simp [cnRealPartial2, hfd1]

private lemma dVg_real_ball_bounds {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {κ_minus κ_plus : ℝ} (hκ_min_pos : 0 < κ_minus) (hκ_plus_pos : 0 < κ_plus)
    (hκ : ∀ z ∈ closure chart.V, κ_minus ≤ S.kappa z ∧ S.kappa z ≤ κ_plus)
    {B : Set (Cn n)} (hBm : MeasurableSet B) (hBV : B ⊆ chart.V) (hB_vol : MeasureTheory.volume B < ⊤) :
    κ_minus * MeasureTheory.volume.real B ≤ S.dVg.real B ∧
      S.dVg.real B ≤ κ_plus * MeasureTheory.volume.real B := by
  have hB_cl : B ⊆ closure chart.V := hBV.trans subset_closure
  have hdVg_eq : S.dVg B = ∫⁻ z in B, ENNReal.ofReal (S.kappa z) := by
    rw [Setting.dVg, MeasureTheory.withDensity_apply _ hBm]
  have hlow_enn : ENNReal.ofReal κ_minus * MeasureTheory.volume B ≤ S.dVg B := by
    rw [hdVg_eq]
    calc ENNReal.ofReal κ_minus * MeasureTheory.volume B
        = ∫⁻ _ in B, ENNReal.ofReal κ_minus := by
          rw [MeasureTheory.setLIntegral_const]
      _ ≤ ∫⁻ z in B, ENNReal.ofReal (S.kappa z) := by
          refine MeasureTheory.setLIntegral_mono' hBm fun z hz => ?_
          exact ENNReal.ofReal_le_ofReal (hκ z (hB_cl hz)).1
  have hupp_enn : S.dVg B ≤ ENNReal.ofReal κ_plus * MeasureTheory.volume B := by
    rw [hdVg_eq]
    calc (∫⁻ z in B, ENNReal.ofReal (S.kappa z))
        ≤ ∫⁻ _ in B, ENNReal.ofReal κ_plus := by
          refine MeasureTheory.setLIntegral_mono' hBm fun z hz => ?_
          exact ENNReal.ofReal_le_ofReal (hκ z (hB_cl hz)).2
      _ = ENNReal.ofReal κ_plus * MeasureTheory.volume B := by
          rw [MeasureTheory.setLIntegral_const]
  have hupp_lt : ENNReal.ofReal κ_plus * MeasureTheory.volume B < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_vol
  have hdVg_lt : S.dVg B < ⊤ := lt_of_le_of_lt hupp_enn hupp_lt
  have hlow_real : (ENNReal.ofReal κ_minus * MeasureTheory.volume B).toReal ≤ (S.dVg B).toReal :=
    ENNReal.toReal_mono hdVg_lt.ne hlow_enn
  have hupp_real : (S.dVg B).toReal ≤ (ENNReal.ofReal κ_plus * MeasureTheory.volume B).toReal :=
    ENNReal.toReal_mono hupp_lt.ne hupp_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ_min_pos.le] at hlow_real
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ_plus_pos.le] at hupp_real
  exact ⟨hlow_real, hupp_real⟩


private noncomputable def epsAlpha {n : ℕ} {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j k m : Fin n) (z : Cn n) : ℂ :=
  ∑ a : Fin n,
    dualCoframeMatrix chart.L z m a *
      ((CVField.ofHol (chart.L j)).bracket (CVField.ofBar (chart.L k))).hol z a

private noncomputable def epsOpP {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (ψ : Cn n → ℂ) (z : Cn n) : ℂ :=
  ∑ j : Fin n,
    ((chart.L j).apply (fun w => (chart.L j).applyBar ψ w + divFrameBar S chart j w * ψ w) z +
      divFrame S chart j z * ((chart.L j).applyBar ψ z + divFrameBar S chart j z * ψ z)) -
  ∑ j : Fin n, ∑ m : Fin n,
    ((chart.L m).apply (fun w => epsAlpha chart j j m w * ψ w) z +
      divFrame S chart m z * (epsAlpha chart j j m z * ψ z))

private lemma epsOpP_eq_zero_of_notMem_tsupport {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {ψ : Cn n → ℂ} {z : Cn n} (hz : z ∉ tsupport ψ) :
    epsOpP S chart ψ z = 0 := by
  have h0 := eq_zero_of_notMem_tsupport hz
  dsimp only [epsOpP]
  have hterm1_0 : ∀ j : Fin n,
      (chart.L j).apply (fun w => (chart.L j).applyBar ψ w +
        divFrameBar S chart j w * ψ w) z = 0 := by
    intro j
    have hψ₁_0 : (fun w => (chart.L j).applyBar ψ w +
        divFrameBar S chart j w * ψ w) =ᶠ[nhds z] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
      have hw0 := eq_zero_of_notMem_tsupport hw
      simp [hw0.1, (hw0.2.2.1 (chart.L j)).2]
    have hfd : fderiv ℝ (fun w => (chart.L j).applyBar ψ w +
        divFrameBar S chart j w * ψ w) z = 0 := by
      rw [hψ₁_0.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
    rw [VField.apply_eq_dzDir, dzDir, hfd]; simp
  have hterm2_0 : ∀ j m : Fin n,
      (chart.L m).apply (fun w => epsAlpha chart j j m w * ψ w) z = 0 := by
    intro j m
    have hψ₂_0 : (fun w => epsAlpha chart j j m w * ψ w) =ᶠ[nhds z] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
    have hfd : fderiv ℝ (fun w => epsAlpha chart j j m w * ψ w) z = 0 := by
      rw [hψ₂_0.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
    rw [VField.apply_eq_dzDir, dzDir, hfd]; simp
  simp_rw [hterm1_0, hterm2_0, h0.1, (h0.2.2.1 _).2]
  simp

private lemma epsLeOne_step5 {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {V : Set (Cn n)} (hW_sub_V : chart.W ⊆ V)
    (lam : Cn n → ℝ) (hlam_cd : ContDiffOn ℝ 2 lam (V ∩ S.Ω))
    (j : Fin n) (z : Cn n) (hz : z ∈ chart.W ∩ S.Ω) :
    leviMatrixInFrame lam chart.L z j j =
      (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z +
        ∑ m : Fin n, epsAlpha chart j j m z * (chart.L m).apply (cplx lam) z := by
  have hWΩ_sub : chart.W ∩ S.Ω ⊆ V ∩ S.Ω := fun w hw => ⟨hW_sub_V hw.1, hw.2⟩
  have hc2 : ContDiffOn ℝ 2 (cplx lam) (chart.W ∩ S.Ω) :=
    (hlam_cd.mono hWΩ_sub).cplx
  exact (hessianFrame chart.adapted (chart.isOpen_W.inter S.isOpen_Ω)
    Set.inter_subset_left).2.1 hc2 j j z hz

private lemma epsLeOne_step6 {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (X : CVField n) (hX : X.SmoothOn chart.W)
    (G₁ : Cn n → ℂ) (hG₁ : ContDiffOn ℝ 1 G₁ (chart.W ∩ S.Ω))
    (ψ : Cn n → ℂ) (hψ_cd : ContDiff ℝ 1 ψ) (_hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ chart.V ∩ S.Ω) :
    (∫ z in S.Ω, ψ z * X.apply G₁ z ∂S.dVg) =
      - ∫ z in S.Ω, G₁ z * (X.apply ψ z + divCVField S chart X z * ψ z) ∂S.dVg := by
  let F : Cn n → ℂ := fun z => ψ z * G₁ z
  have hWΩ_open : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
  have hts_sub_WΩ : tsupport ψ ⊆ chart.W ∩ S.Ω :=
    hψ_sub.trans (fun z hz => ⟨chart.V_sub_W hz.1, hz.2⟩)
  have hF_cd : ContDiff ℝ 1 F :=
    contDiff_of_open_compl_closed hWΩ_open (isClosed_tsupport ψ) hts_sub_WΩ
      (hψ_cd.contDiffOn.mul hG₁) (fun z hz => by simp [F, image_eq_zero_of_notMem_tsupport hz])
  have hF_C1 : CkUpToBoundary 1 S.Ω chart.W F := CkUpToBoundary.of_contDiff S.Ω chart.W hF_cd
  have hF_supp : SupportedInClosure S.Ω chart.V F := by
    have hsub_supp : supportInClosure S.Ω F ⊆ tsupport ψ := by
      refine closure_minimal ?_ (isClosed_tsupport ψ)
      rintro z ⟨_, hne⟩
      by_contra hnot
      exact hne (by simp [F, image_eq_zero_of_notMem_tsupport hnot])
    exact hsub_supp.trans (hψ_sub.trans Set.inter_subset_left)
  have hF_van : ∀ z ∈ chart.W ∩ frontier S.Ω, F z = 0 := by
    intro z ⟨_, hz_fr⟩
    have hz_not_Ω : z ∉ S.Ω := fun hzΩ => by
      linarith [(S.isDef.frontier_iff z).mp hz_fr, (S.isDef.mem_iff z).mp hzΩ]
    have hz_not_ts : z ∉ tsupport ψ := fun hmem => hz_not_Ω (hψ_sub hmem).2
    simp [F, image_eq_zero_of_notMem_tsupport hz_not_ts]
  have hibp := ((ibpChart S chart).1 X F hX hF_C1 hF_supp).2 hF_van
  have hA_cont : Continuous (fun z => ψ z * X.apply G₁ z) := by
    have hA_cd0 : ContDiff ℝ 0 (fun z => ψ z * X.apply G₁ z) := by
      refine contDiff_of_open_compl_closed hWΩ_open (isClosed_tsupport ψ) hts_sub_WΩ ?_
        (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
      have hXG₁ : ContDiffOn ℝ 0 (X.apply G₁) (chart.W ∩ S.Ω) := by
        have hh := (contDiffOn_vfield_apply_of_le (zero_le_one.trans (by simp))
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) hWΩ_open
          (hX.1.mono Set.inter_subset_left) hG₁).1
        have hb := (contDiffOn_vfield_apply_of_le (zero_le_one.trans (by simp))
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) hWΩ_open
          (hX.2.mono Set.inter_subset_left) hG₁).2
        exact hh.add hb
      exact (hψ_cd.contDiffOn.of_le (by simp)).mul hXG₁
    exact hA_cd0.continuous
  have hB_cont : Continuous (fun z => G₁ z * (X.apply ψ z + divCVField S chart X z * ψ z)) := by
    have hB_cd0 : ContDiff ℝ 0 (fun z => G₁ z * (X.apply ψ z + divCVField S chart X z * ψ z)) := by
      refine contDiff_of_open_compl_closed hWΩ_open (isClosed_tsupport ψ) hts_sub_WΩ ?_
        (fun z hz => by
          have h0 := eq_zero_of_notMem_tsupport hz
          simp [h0.1, h0.2.2.2 X])
      have hXψ : ContDiffOn ℝ 0 (X.apply ψ) (chart.W ∩ S.Ω) := by
        have hh := (contDiffOn_vfield_apply_of_le (zero_le_one.trans (by simp))
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) hWΩ_open
          (hX.1.mono Set.inter_subset_left) hψ_cd.contDiffOn).1
        have hb := (contDiffOn_vfield_apply_of_le (zero_le_one.trans (by simp))
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) hWΩ_open
          (hX.2.mono Set.inter_subset_left) hψ_cd.contDiffOn).2
        exact hh.add hb
      have hdiv : ContDiffOn ℝ 0 (divCVField S chart X) (chart.W ∩ S.Ω) := by
        have hdivW : ContDiffOn ℝ ∞ (divCVFieldChart S chart X) (chart.Φ '' chart.W) := by
          have hk_real := contDiffOn_kappaChart S chart
          have hk_cplx : ContDiffOn ℝ ∞ (fun y => (kappaChart S chart y : ℂ))
              (chart.Φ '' chart.W) := Complex.ofRealCLM.contDiff.comp_contDiffOn hk_real
          have hkinv : ContDiffOn ℝ ∞ (fun y => ((kappaChart S chart y)⁻¹ : ℂ))
              (chart.Φ '' chart.W) := by
            have heq : (fun y => ((kappaChart S chart y)⁻¹ : ℂ)) =
                fun y => (kappaChart S chart y : ℂ)⁻¹ := by funext y; simp
            rw [heq]
            exact hk_cplx.inv fun y hy =>
              Complex.ofReal_ne_zero.mpr (kappaChart_pos S chart hy).ne'
          have hcoeff : ∀ μ : Fin (2 * n),
              ContDiffOn ℝ ∞ (cvfieldChartCoeff chart X μ) (chart.Φ '' chart.W) := by
            intro μ
            have hΦ' := (chart.smooth_Φ.fderiv_of_isOpen chart.isOpen_W le_rfl).comp
              chart.smooth_Φinv chart.mapsTo_Φinv
            have hX1 : ContDiffOn ℝ ∞ (fun y => X.hol (chart.Φinv y)) (chart.Φ '' chart.W) :=
              hX.1.comp chart.smooth_Φinv chart.mapsTo_Φinv
            have hX2 : ContDiffOn ℝ ∞ (fun y => X.bar (chart.Φinv y)) (chart.Φ '' chart.W) :=
              hX.2.comp chart.smooth_Φinv chart.mapsTo_Φinv
            have hv : ∀ (V₀ : Cn n → Cn n),
                ContDiffOn ℝ ∞ (fun y => V₀ (chart.Φinv y)) (chart.Φ '' chart.W) →
                ContDiffOn ℝ ∞ (fun y =>
                  let v₁ := fderiv ℝ chart.Φ (chart.Φinv y) (V₀ (chart.Φinv y))
                  let v₂ := fderiv ℝ chart.Φ (chart.Φinv y) (Complex.I • V₀ (chart.Φinv y))
                  (1 / 2 : ℂ) * ((chartCoordCLM n μ v₁ : ℂ) -
                    Complex.I * (chartCoordCLM n μ v₂ : ℂ))) (chart.Φ '' chart.W) := by
              intro V₀ hV₀
              have hc1 := Complex.ofRealCLM.contDiff.comp_contDiffOn
                ((chartCoordCLM n μ).contDiff.comp_contDiffOn (hΦ'.clm_apply hV₀))
              have hc2 := Complex.ofRealCLM.contDiff.comp_contDiffOn
                ((chartCoordCLM n μ).contDiff.comp_contDiffOn
                  (hΦ'.clm_apply (hV₀.const_smul Complex.I)))
              exact contDiffOn_const.mul (hc1.sub (contDiffOn_const.mul hc2))
            have hsum_eq : cvfieldChartCoeff chart X μ = fun y =>
                (let v₁ := fderiv ℝ chart.Φ (chart.Φinv y) (X.hol (chart.Φinv y))
                 let v₂ := fderiv ℝ chart.Φ (chart.Φinv y) (Complex.I • X.hol (chart.Φinv y))
                 (1 / 2 : ℂ) * ((chartCoordCLM n μ v₁ : ℂ) -
                   Complex.I * (chartCoordCLM n μ v₂ : ℂ))) +
                conj (let v₁ := fderiv ℝ chart.Φ (chart.Φinv y) (X.bar (chart.Φinv y))
                  let v₂ := fderiv ℝ chart.Φ (chart.Φinv y) (Complex.I • X.bar (chart.Φinv y))
                  (1 / 2 : ℂ) * ((chartCoordCLM n μ v₁ : ℂ) -
                    Complex.I * (chartCoordCLM n μ v₂ : ℂ))) := rfl
            rw [hsum_eq]
            exact (hv X.hol hX1).add (Complex.conjCLE.contDiff.comp_contDiffOn (hv X.bar hX2))
          have hsum_d : ContDiffOn ℝ ∞ (fun y => ∑ μ : Fin (2 * n),
              partialChart μ (fun y' => cvfieldChartCoeff chart X μ y' *
                (kappaChart S chart y' : ℂ)) y) (chart.Φ '' chart.W) := by
            refine ContDiffOn.sum fun μ _ => ?_
            have hprod := (hcoeff μ).mul hk_cplx
            have hfd := hprod.fderiv_of_isOpen chart.isOpen_image (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
            exact hfd.clm_apply contDiffOn_const
          exact hkinv.mul hsum_d
        exact ((hdivW.comp chart.smooth_Φ chart.mapsTo_Φ).mono Set.inter_subset_left).of_le
          (by simp)
      exact (hG₁.of_le (by simp)).mul (hXψ.add (hdiv.mul (hψ_cd.contDiffOn.of_le (by simp))))
    exact hB_cd0.continuous
  have hA_int : MeasureTheory.IntegrableOn (fun z => ψ z * X.apply G₁ z) S.Ω S.dVg :=
    S.integrableOn_of_continuousOn_closure hA_cont.continuousOn
  have hB_int : MeasureTheory.IntegrableOn
      (fun z => G₁ z * (X.apply ψ z + divCVField S chart X z * ψ z)) S.Ω S.dVg :=
    S.integrableOn_of_continuousOn_closure hB_cont.continuousOn
  have hcongr :
      (∫ z in S.Ω, (cvfieldApplyClosure S.Ω X F z + divCVField S chart X z * F z) ∂S.dVg) =
      ∫ z in S.Ω, (ψ z * X.apply G₁ z +
        G₁ z * (X.apply ψ z + divCVField S chart X z * ψ z)) ∂S.dVg := by
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    rw [cvfieldApplyClosure_eq_of_mem_open S.isOpen_Ω X F hz]
    by_cases hzW : z ∈ chart.W ∩ S.Ω
    · have hψ_diff : DifferentiableAt ℝ ψ z := hψ_cd.differentiable (by simp) z
      have hG₁_diff : DifferentiableAt ℝ G₁ z :=
        (hG₁.differentiableOn one_ne_zero).differentiableAt (hWΩ_open.mem_nhds hzW)
      change X.apply (ψ * G₁) z + divCVField S chart X z * (ψ z * G₁ z) = _
      rw [X.apply_mul hψ_diff hG₁_diff]
      ring
    · have hz_not_ts : z ∉ tsupport ψ := fun hmem => hzW (hts_sub_WΩ hmem)
      have h0ψ := eq_zero_of_notMem_tsupport hz_not_ts
      have hF0 : F =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz_not_ts] with w hw
        simp [F, image_eq_zero_of_notMem_tsupport hw]
      have hfdF : fderiv ℝ F z = 0 := by rw [hF0.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
      have hXF : X.apply F z = 0 := by
        simp [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir,
          dzDir, dzbarDir, hfdF]
      simp [F, hXF, h0ψ.1, h0ψ.2.2.2 X]
  have hsum0 : (∫ z in S.Ω, (ψ z * X.apply G₁ z +
      G₁ z * (X.apply ψ z + divCVField S chart X z * ψ z)) ∂S.dVg) = 0 := by
    rw [← hcongr]
    exact hibp
  rw [MeasureTheory.integral_add hA_int hB_int] at hsum0
  exact eq_neg_of_add_eq_zero_left hsum0

private lemma epsLeOne_step7 {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {V : Set (Cn n)} (hW_sub_V : chart.W ⊆ V)
    (lam : Cn n → ℝ) (hlam_cd : ContDiffOn ℝ 2 lam (V ∩ S.Ω))
    (ψ : Cn n → ℂ) (hψ_cd : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ chart.V ∩ S.Ω) :
    (∫ z in S.Ω, ψ z * (∑ j : Fin n, leviMatrixInFrame lam chart.L z j j) ∂S.dVg) =
      ∫ z in S.Ω, (lam z : ℂ) * epsOpP S chart ψ z ∂S.dVg := by
  have hWΩ_open : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
  have hWΩ_sub : chart.W ∩ S.Ω ⊆ V ∩ S.Ω := fun w hw => ⟨hW_sub_V hw.1, hw.2⟩
  have hts_sub_WΩ : tsupport ψ ⊆ chart.W ∩ S.Ω :=
    hψ_sub.trans (fun z hz => ⟨chart.V_sub_W hz.1, hz.2⟩)
  have hts_sub_W : tsupport ψ ⊆ chart.W := fun z hz => (hts_sub_WΩ hz).1
  have hcplx_lam : ContDiffOn ℝ 2 (cplx lam) (chart.W ∩ S.Ω) :=
    (hlam_cd.mono hWΩ_sub).cplx
  have hL_smooth : ∀ j : Fin n, ContDiffOn ℝ ∞ (chart.L j) chart.W :=
    fun j => chart.adapted.smooth_L j
  have hdiv_eq : ∀ j : Fin n, divCVField S chart (CVField.ofHol (chart.L j)) = divFrame S chart j := by
    intro j
    unfold divCVField divFrame
    rw [show divCVFieldChart S chart (CVField.ofHol (chart.L j)) = divFrameChart S chart j from
      funext (divCVFieldChart_ofHol_frame S chart j)]
  have hdivBar_eq : ∀ j : Fin n,
      divCVField S chart (CVField.ofBar (chart.L j)) = divFrameBar S chart j := by
    intro j
    unfold divCVField divFrameBar
    rw [show divCVFieldChart S chart (CVField.ofBar (chart.L j)) = divFrameBarChart S chart j from
      funext (divCVFieldChart_ofBar_frame S chart j)]
  have h1_int : ∀ j : Fin n,
      MeasureTheory.IntegrableOn
        (fun z => ψ z * (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z) S.Ω S.dVg := by
    intro j
    have hcont : Continuous
        (fun z => ψ z * (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z) := by
      have hcd0 : ContDiff ℝ 0
          (fun z => ψ z * (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z) := by
        refine contDiff_of_open_compl_closed hWΩ_open (isClosed_tsupport ψ) hts_sub_WΩ ?_
          (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
        have hLj_lam : ContDiffOn ℝ 1 ((chart.L j).apply (cplx lam)) (chart.W ∩ S.Ω) :=
          (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
            hWΩ_open ((hL_smooth j).mono Set.inter_subset_left) hcplx_lam).1
        have hLbar_Lj : ContDiffOn ℝ 0
            ((chart.L j).applyBar ((chart.L j).apply (cplx lam))) (chart.W ∩ S.Ω) :=
          (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
            hWΩ_open ((hL_smooth j).mono Set.inter_subset_left) hLj_lam).2
        exact (hψ_cd.contDiffOn.of_le (by simp)).mul hLbar_Lj
      exact hcd0.continuous
    exact S.integrableOn_of_continuousOn_closure hcont.continuousOn
  have h2_int : ∀ j m : Fin n,
      MeasureTheory.IntegrableOn
        (fun z => (ψ z * epsAlpha chart j j m z) * (chart.L m).apply (cplx lam) z) S.Ω S.dVg := by
    intro j m
    have hcont : Continuous
        (fun z => (ψ z * epsAlpha chart j j m z) * (chart.L m).apply (cplx lam) z) := by
      have hcd0 : ContDiff ℝ 0
          (fun z => (ψ z * epsAlpha chart j j m z) * (chart.L m).apply (cplx lam) z) := by
        refine contDiff_of_open_compl_closed hWΩ_open (isClosed_tsupport ψ) hts_sub_WΩ ?_
          (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
        have hα_cd : ContDiffOn ℝ 0 (epsAlpha chart j j m) (chart.W ∩ S.Ω) :=
          ((show ContDiffOn ℝ ∞ (epsAlpha chart j j m) chart.W from contDiffOn_frameAlpha chart.adapted j j m).mono Set.inter_subset_left).of_le (by simp)
        have hLm_lam : ContDiffOn ℝ 0 ((chart.L m).apply (cplx lam)) (chart.W ∩ S.Ω) :=
          (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)
            hWΩ_open ((hL_smooth m).mono Set.inter_subset_left) hcplx_lam).1
        exact ((hψ_cd.contDiffOn.of_le (by simp)).mul hα_cd).mul hLm_lam
      exact hcd0.continuous
    exact S.integrableOn_of_continuousOn_closure hcont.continuousOn
  have hterm1 : ∀ j : Fin n,
      (∫ z in S.Ω, ψ z * (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z ∂S.dVg) =
        ∫ z in S.Ω, (lam z : ℂ) *
          ((chart.L j).apply (fun w => (chart.L j).applyBar ψ w +
            divFrameBar S chart j w * ψ w) z +
            divFrame S chart j z * ((chart.L j).applyBar ψ z +
              divFrameBar S chart j z * ψ z)) ∂S.dVg := by
    intro j
    have hLj_lam : ContDiffOn ℝ 1 ((chart.L j).apply (cplx lam)) (chart.W ∩ S.Ω) :=
      (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        hWΩ_open ((hL_smooth j).mono Set.inter_subset_left) hcplx_lam).1
    have hXbar : (CVField.ofBar (chart.L j)).SmoothOn chart.W :=
      ⟨contDiffOn_const, hL_smooth j⟩
    have hs1 := epsLeOne_step6 S chart (CVField.ofBar (chart.L j)) hXbar ((chart.L j).apply (cplx lam)) hLj_lam
      ψ (hψ_cd.of_le (by simp)) hψ_supp hψ_sub
    simp only [CVField.apply_ofBar, hdivBar_eq] at hs1
    let ψ₁ : Cn n → ℂ := fun w => (chart.L j).applyBar ψ w + divFrameBar S chart j w * ψ w
    have hψ₁_zero : ∀ z, z ∉ tsupport ψ → ψ₁ z = 0 := fun z hz => by
      have h0 := eq_zero_of_notMem_tsupport hz
      simp [ψ₁, h0.1, (h0.2.2.1 (chart.L j)).2]
    have hψ₁_cd : ContDiff ℝ 1 ψ₁ := by
      refine contDiff_of_open_compl_closed chart.isOpen_W (isClosed_tsupport ψ) hts_sub_W ?_
        hψ₁_zero
      have hbarψ : ContDiffOn ℝ 1 ((chart.L j).applyBar ψ) chart.W :=
        (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
          chart.isOpen_W (hL_smooth j) hψ_cd.contDiffOn).2
      have hdb : ContDiffOn ℝ 1 (divFrameBar S chart j) chart.W :=
        (contDiffOn_divFrameBar S chart j).of_le (by simp)
      exact hbarψ.add (hdb.mul (hψ_cd.contDiffOn.of_le (by simp)))
    have hψ₁_supp_sub : tsupport ψ₁ ⊆ tsupport ψ := by
      refine closure_minimal ?_ (isClosed_tsupport ψ)
      rintro z hz
      by_contra hnot
      exact hz (hψ₁_zero z hnot)
    have hψ₁_supp : HasCompactSupport ψ₁ :=
      hψ_supp.of_isClosed_subset (isClosed_tsupport ψ₁) hψ₁_supp_sub
    have hXhol : (CVField.ofHol (chart.L j)).SmoothOn chart.W :=
      ⟨hL_smooth j, contDiffOn_const⟩
    have hs2 := epsLeOne_step6 S chart (CVField.ofHol (chart.L j)) hXhol (cplx lam) (hcplx_lam.of_le (by simp))
      ψ₁ hψ₁_cd hψ₁_supp (hψ₁_supp_sub.trans hψ_sub)
    simp only [CVField.apply_ofHol, hdiv_eq] at hs2
    have hs1' :
        (∫ z in S.Ω, ψ z * (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z ∂S.dVg) =
          - ∫ z in S.Ω, ψ₁ z * (chart.L j).apply (cplx lam) z ∂S.dVg := by
      rw [hs1]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
      dsimp only [ψ₁]
      ring
    rw [hs1', hs2, neg_neg]
  have hterm2 : ∀ j m : Fin n,
      (∫ z in S.Ω, (ψ z * epsAlpha chart j j m z) * (chart.L m).apply (cplx lam) z ∂S.dVg) =
        - ∫ z in S.Ω, (lam z : ℂ) *
            ((chart.L m).apply (fun w => epsAlpha chart j j m w * ψ w) z +
              divFrame S chart m z * (epsAlpha chart j j m z * ψ z)) ∂S.dVg := by
    intro j m
    let ψ₂ : Cn n → ℂ := fun w => epsAlpha chart j j m w * ψ w
    have hψ₂_zero : ∀ z, z ∉ tsupport ψ → ψ₂ z = 0 := fun z hz => by
      simp [ψ₂, image_eq_zero_of_notMem_tsupport hz]
    have hψ₂_cd : ContDiff ℝ 1 ψ₂ := by
      refine contDiff_of_open_compl_closed chart.isOpen_W (isClosed_tsupport ψ) hts_sub_W ?_
        hψ₂_zero
      exact ((show ContDiffOn ℝ ∞ (epsAlpha chart j j m) chart.W from contDiffOn_frameAlpha chart.adapted j j m).of_le (by simp)).mul
        (hψ_cd.contDiffOn.of_le (by simp))
    have hψ₂_supp_sub : tsupport ψ₂ ⊆ tsupport ψ := by
      refine closure_minimal ?_ (isClosed_tsupport ψ)
      rintro z hz
      by_contra hnot
      exact hz (hψ₂_zero z hnot)
    have hψ₂_supp : HasCompactSupport ψ₂ :=
      hψ_supp.of_isClosed_subset (isClosed_tsupport ψ₂) hψ₂_supp_sub
    have hXhol : (CVField.ofHol (chart.L m)).SmoothOn chart.W :=
      ⟨hL_smooth m, contDiffOn_const⟩
    have hs := epsLeOne_step6 S chart (CVField.ofHol (chart.L m)) hXhol (cplx lam) (hcplx_lam.of_le (by simp))
      ψ₂ hψ₂_cd hψ₂_supp (hψ₂_supp_sub.trans hψ_sub)
    simp only [CVField.apply_ofHol, hdiv_eq] at hs
    have hLHS :
        (∫ z in S.Ω, (ψ z * epsAlpha chart j j m z) * (chart.L m).apply (cplx lam) z ∂S.dVg) =
          ∫ z in S.Ω, ψ₂ z * (chart.L m).apply (cplx lam) z ∂S.dVg := by
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
      dsimp only [ψ₂]
      ring
    rw [hLHS, hs]
  have hsplit_lhs :
      (∫ z in S.Ω, ψ z * (∑ j : Fin n, leviMatrixInFrame lam chart.L z j j) ∂S.dVg) =
        ∫ z in S.Ω,
          (∑ j : Fin n, ψ z * (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z +
            ∑ j : Fin n, ∑ m : Fin n,
              (ψ z * epsAlpha chart j j m z) * (chart.L m).apply (cplx lam) z) ∂S.dVg := by
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ => ?_
    by_cases hzW : z ∈ chart.W
    · have h5 : ∀ j : Fin n, leviMatrixInFrame lam chart.L z j j =
          (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z +
            ∑ m : Fin n, epsAlpha chart j j m z * (chart.L m).apply (cplx lam) z :=
        fun j => epsLeOne_step5 S chart hW_sub_V lam hlam_cd j z ⟨hzW, hzΩ⟩
      simp_rw [h5]
      rw [Finset.mul_sum]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
    · have hz_not_ts : z ∉ tsupport ψ := fun hmem => hzW (hts_sub_W hmem)
      simp [image_eq_zero_of_notMem_tsupport hz_not_ts]
  have hsum1_int : MeasureTheory.IntegrableOn
      (fun z => ∑ j : Fin n, ψ z * (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z)
      S.Ω S.dVg :=
    MeasureTheory.integrable_finsetSum _ fun j _ => h1_int j
  have hsum2_int : MeasureTheory.IntegrableOn
      (fun z => ∑ j : Fin n, ∑ m : Fin n,
        (ψ z * epsAlpha chart j j m z) * (chart.L m).apply (cplx lam) z) S.Ω S.dVg :=
    MeasureTheory.integrable_finsetSum _ fun j _ =>
      MeasureTheory.integrable_finsetSum _ fun m _ => h2_int j m
  rw [hsplit_lhs, MeasureTheory.integral_add hsum1_int hsum2_int]
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => h1_int j)]
  rw [MeasureTheory.integral_finsetSum _ (fun j _ =>
    MeasureTheory.integrable_finsetSum _ fun m _ => h2_int j m)]
  simp_rw [MeasureTheory.integral_finsetSum _ (fun m _ => h2_int _ m), hterm1, hterm2]
  have hrhs1_int : ∀ j : Fin n, MeasureTheory.IntegrableOn
      (fun z => (lam z : ℂ) *
        ((chart.L j).apply (fun w => (chart.L j).applyBar ψ w +
          divFrameBar S chart j w * ψ w) z +
          divFrame S chart j z * ((chart.L j).applyBar ψ z +
            divFrameBar S chart j z * ψ z))) S.Ω S.dVg := by
    intro j
    have hcont : Continuous (fun z => (lam z : ℂ) *
        ((chart.L j).apply (fun w => (chart.L j).applyBar ψ w +
          divFrameBar S chart j w * ψ w) z +
          divFrame S chart j z * ((chart.L j).applyBar ψ z +
            divFrameBar S chart j z * ψ z))) := by
      have hcd0 : ContDiff ℝ 0 (fun z => (lam z : ℂ) *
          ((chart.L j).apply (fun w => (chart.L j).applyBar ψ w +
            divFrameBar S chart j w * ψ w) z +
            divFrame S chart j z * ((chart.L j).applyBar ψ z +
              divFrameBar S chart j z * ψ z))) := by
        refine contDiff_of_open_compl_closed hWΩ_open (isClosed_tsupport ψ) hts_sub_WΩ ?_
          (fun z hz => ?_)
        · have hψ₁_cd : ContDiffOn ℝ 1
              (fun w => (chart.L j).applyBar ψ w + divFrameBar S chart j w * ψ w) (chart.W ∩ S.Ω) := by
            have hbarψ : ContDiffOn ℝ 1 ((chart.L j).applyBar ψ) (chart.W ∩ S.Ω) :=
              (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
                hWΩ_open ((hL_smooth j).mono Set.inter_subset_left) hψ_cd.contDiffOn).2
            have hdb : ContDiffOn ℝ 1 (divFrameBar S chart j) (chart.W ∩ S.Ω) :=
              ((contDiffOn_divFrameBar S chart j).mono Set.inter_subset_left).of_le (by simp)
            exact hbarψ.add (hdb.mul (hψ_cd.contDiffOn.of_le (by simp)))
          have hLψ₁ : ContDiffOn ℝ 0
              ((chart.L j).apply (fun w => (chart.L j).applyBar ψ w +
                divFrameBar S chart j w * ψ w)) (chart.W ∩ S.Ω) :=
            (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
              hWΩ_open ((hL_smooth j).mono Set.inter_subset_left) hψ₁_cd).1
          have hd : ContDiffOn ℝ 0 (divFrame S chart j) (chart.W ∩ S.Ω) :=
            ((contDiffOn_divFrame S chart j).mono Set.inter_subset_left).of_le (by simp)
          exact (hcplx_lam.of_le (by simp)).mul (hLψ₁.add (hd.mul (hψ₁_cd.of_le (by simp))))
        · have h0 := eq_zero_of_notMem_tsupport hz
          have hψ₁_0 : (fun w => (chart.L j).applyBar ψ w + divFrameBar S chart j w * ψ w) =ᶠ[nhds z] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
            have hw0 := eq_zero_of_notMem_tsupport hw
            simp [hw0.1, (hw0.2.2.1 (chart.L j)).2]
          have hfd : fderiv ℝ (fun w => (chart.L j).applyBar ψ w +
              divFrameBar S chart j w * ψ w) z = 0 := by
            rw [hψ₁_0.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
          have hL0 : (chart.L j).apply (fun w => (chart.L j).applyBar ψ w +
              divFrameBar S chart j w * ψ w) z = 0 := by
            rw [VField.apply_eq_dzDir, dzDir, hfd]
            simp
          rw [hL0, h0.1, (h0.2.2.1 (chart.L j)).2]
          simp
      exact hcd0.continuous
    exact S.integrableOn_of_continuousOn_closure hcont.continuousOn
  have hrhs2_int : ∀ j m : Fin n, MeasureTheory.IntegrableOn
      (fun z => (lam z : ℂ) *
        ((chart.L m).apply (fun w => epsAlpha chart j j m w * ψ w) z +
          divFrame S chart m z * (epsAlpha chart j j m z * ψ z))) S.Ω S.dVg := by
    intro j m
    have hcont : Continuous (fun z => (lam z : ℂ) *
        ((chart.L m).apply (fun w => epsAlpha chart j j m w * ψ w) z +
          divFrame S chart m z * (epsAlpha chart j j m z * ψ z))) := by
      have hcd0 : ContDiff ℝ 0 (fun z => (lam z : ℂ) *
          ((chart.L m).apply (fun w => epsAlpha chart j j m w * ψ w) z +
            divFrame S chart m z * (epsAlpha chart j j m z * ψ z))) := by
        refine contDiff_of_open_compl_closed hWΩ_open (isClosed_tsupport ψ) hts_sub_WΩ ?_
          (fun z hz => ?_)
        · have hψ₂_cd : ContDiffOn ℝ 1 (fun w => epsAlpha chart j j m w * ψ w) (chart.W ∩ S.Ω) :=
            (((show ContDiffOn ℝ ∞ (epsAlpha chart j j m) chart.W from contDiffOn_frameAlpha chart.adapted j j m).mono Set.inter_subset_left).of_le
              (by simp)).mul (hψ_cd.contDiffOn.of_le (by simp))
          have hLψ₂ : ContDiffOn ℝ 0
              ((chart.L m).apply (fun w => epsAlpha chart j j m w * ψ w)) (chart.W ∩ S.Ω) :=
            (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
              hWΩ_open ((hL_smooth m).mono Set.inter_subset_left) hψ₂_cd).1
          have hd : ContDiffOn ℝ 0 (divFrame S chart m) (chart.W ∩ S.Ω) :=
            ((contDiffOn_divFrame S chart m).mono Set.inter_subset_left).of_le (by simp)
          exact (hcplx_lam.of_le (by simp)).mul (hLψ₂.add (hd.mul (hψ₂_cd.of_le (by simp))))
        · have h0 := eq_zero_of_notMem_tsupport hz
          have hψ₂_0 : (fun w => epsAlpha chart j j m w * ψ w) =ᶠ[nhds z] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
            simp [image_eq_zero_of_notMem_tsupport hw]
          have hfd : fderiv ℝ (fun w => epsAlpha chart j j m w * ψ w) z = 0 := by
            rw [hψ₂_0.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
          have hL0 : (chart.L m).apply (fun w => epsAlpha chart j j m w * ψ w) z = 0 := by
            rw [VField.apply_eq_dzDir, dzDir, hfd]
            simp
          rw [hL0, h0.1]
          simp
      exact hcd0.continuous
    exact S.integrableOn_of_continuousOn_closure hcont.continuousOn
  rw [← MeasureTheory.integral_finsetSum _ (fun j _ => hrhs1_int j)]
  simp_rw [Finset.sum_neg_distrib,
    ← MeasureTheory.integral_finsetSum _ (fun m _ => hrhs2_int _ m)]
  rw [← MeasureTheory.integral_finsetSum _ (fun j _ =>
    MeasureTheory.integrable_finsetSum _ fun m _ => hrhs2_int j m)]
  have hsum_r1 : MeasureTheory.IntegrableOn
      (fun z => ∑ j : Fin n, (lam z : ℂ) *
        ((chart.L j).apply (fun w => (chart.L j).applyBar ψ w +
          divFrameBar S chart j w * ψ w) z +
          divFrame S chart j z * ((chart.L j).applyBar ψ z +
            divFrameBar S chart j z * ψ z))) S.Ω S.dVg :=
    MeasureTheory.integrable_finsetSum _ fun j _ => hrhs1_int j
  have hsum_r2 : MeasureTheory.IntegrableOn
      (fun z => ∑ j : Fin n, ∑ m : Fin n, (lam z : ℂ) *
        ((chart.L m).apply (fun w => epsAlpha chart j j m w * ψ w) z +
          divFrame S chart m z * (epsAlpha chart j j m z * ψ z))) S.Ω S.dVg :=
    MeasureTheory.integrable_finsetSum _ fun j _ =>
      MeasureTheory.integrable_finsetSum _ fun m _ => hrhs2_int j m
  rw [← sub_eq_add_neg, ← MeasureTheory.integral_sub hsum_r1 hsum_r2]
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
  dsimp only [epsOpP]
  simp_rw [← Finset.mul_sum, mul_sub]

private lemma epsLeOne_step8 {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    ∃ (b₀ : Cn n → ℂ) (b₁ : Fin (2 * n) → Cn n → ℂ)
      (b₂ : Fin (2 * n) → Fin (2 * n) → Cn n → ℂ) (M_P : ℝ),
      0 ≤ M_P ∧
      (∀ (ψ : Cn n → ℝ), ContDiff ℝ 2 ψ → ∀ z ∈ chart.W,
        epsOpP S chart (cplx ψ) z =
          b₀ z * (ψ z : ℂ) +
          ∑ ν : Fin (2 * n), b₁ ν z * (cnRealPartial1 ν ψ z : ℂ) +
          ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), b₂ μ ν z * (cnRealPartial2 μ ν ψ z : ℂ)) ∧
      (∀ (ψ : Cn n → ℝ) (A : ℝ), ContDiff ℝ 2 ψ → 0 ≤ A →
        (∀ z ∈ chart.V, |ψ z| ≤ A ∧
          (∀ ν : Fin (2 * n), |cnRealPartial1 ν ψ z| ≤ A) ∧
          (∀ μ ν : Fin (2 * n), |cnRealPartial2 μ ν ψ z| ≤ A)) →
        ∀ z ∈ chart.V, ‖epsOpP S chart (cplx ψ) z‖ ≤ M_P * A) := by
  let A_c : Fin n → Fin (2 * n) → Cn n → ℂ := fun j ν z => antiholCoordCoeff (chart.L j) ν z
  let H_c : Fin n → Fin (2 * n) → Cn n → ℂ := fun j μ z => holCoordCoeff (chart.L j) μ z
  let dHol : Fin n → Cn n → ℂ := fun j z => divFrame S chart j z
  let dBar : Fin n → Cn n → ℂ := fun j z => divFrameBar S chart j z
  let α_c : Fin n → Fin n → Cn n → ℂ := fun j m z => epsAlpha chart j j m z
  let b₀ : Cn n → ℂ := fun z =>
    ∑ j : Fin n, ((chart.L j).apply (dBar j) z + dHol j z * dBar j z) -
    ∑ j : Fin n, ∑ m : Fin n, ((chart.L m).apply (α_c j m) z + dHol m z * α_c j m z)
  let b₁ : Fin (2 * n) → Cn n → ℂ := fun ν z =>
    ∑ j : Fin n, ((chart.L j).apply (A_c j ν) z + dBar j z * H_c j ν z + dHol j z * A_c j ν z) -
    ∑ j : Fin n, ∑ m : Fin n, (α_c j m z * H_c m ν z)
  let b₂ : Fin (2 * n) → Fin (2 * n) → Cn n → ℂ := fun μ ν z =>
    ∑ j : Fin n, (A_c j ν z * H_c j μ z)
  have hL_sm : ∀ j : Fin n, ContDiffOn ℝ ∞ (chart.L j) chart.W :=
    fun j => chart.adapted.smooth_L j
  have hA_sm : ∀ j ν, ContDiffOn ℝ ∞ (A_c j ν) chart.W :=
    fun j ν => contDiffOn_antiholCoordCoeff (hL_sm j) ν
  have hH_sm : ∀ j μ, ContDiffOn ℝ ∞ (H_c j μ) chart.W :=
    fun j μ => contDiffOn_holCoordCoeff (hL_sm j) μ
  have hdHol_sm : ∀ j, ContDiffOn ℝ ∞ (dHol j) chart.W :=
    fun j => contDiffOn_divFrame S chart j
  have hdBar_sm : ∀ j, ContDiffOn ℝ ∞ (dBar j) chart.W :=
    fun j => contDiffOn_divFrameBar S chart j
  have hα_sm : ∀ j m, ContDiffOn ℝ ∞ (α_c j m) chart.W :=
    fun j m => show ContDiffOn ℝ ∞ (epsAlpha chart j j m) chart.W from contDiffOn_frameAlpha chart.adapted j j m
  have hb₀_cont : ContinuousOn b₀ (closure chart.V) := by
    have hcW : ContinuousOn b₀ chart.W := by
      refine (continuousOn_finsetSum Finset.univ fun j _ => ?_).sub
        (continuousOn_finsetSum Finset.univ fun j _ =>
          continuousOn_finsetSum Finset.univ fun m _ => ?_)
      · have h1 := (contDiffOn_vfield_apply_of_le le_rfl (by simp) chart.isOpen_W
          (hL_sm j) (hdBar_sm j)).1.continuousOn
        exact h1.add ((hdHol_sm j).continuousOn.mul (hdBar_sm j).continuousOn)
      · have h1 := (contDiffOn_vfield_apply_of_le le_rfl (by simp) chart.isOpen_W
          (hL_sm m) (hα_sm j m)).1.continuousOn
        exact h1.add ((hdHol_sm m).continuousOn.mul (hα_sm j m).continuousOn)
    exact hcW.mono chart.clV_sub_W
  have hb₁_cont : ∀ ν, ContinuousOn (b₁ ν) (closure chart.V) := by
    intro ν
    have hcW : ContinuousOn (b₁ ν) chart.W := by
      refine (continuousOn_finsetSum Finset.univ fun j _ => ?_).sub
        (continuousOn_finsetSum Finset.univ fun j _ =>
          continuousOn_finsetSum Finset.univ fun m _ => ?_)
      · have h1 := (contDiffOn_vfield_apply_of_le le_rfl (by simp) chart.isOpen_W
          (hL_sm j) (hA_sm j ν)).1.continuousOn
        exact (h1.add ((hdBar_sm j).continuousOn.mul (hH_sm j ν).continuousOn)).add
          ((hdHol_sm j).continuousOn.mul (hA_sm j ν).continuousOn)
      · exact (hα_sm j m).continuousOn.mul (hH_sm m ν).continuousOn
    exact hcW.mono chart.clV_sub_W
  have hb₂_cont : ∀ μ ν, ContinuousOn (b₂ μ ν) (closure chart.V) := by
    intro μ ν
    have hcW : ContinuousOn (b₂ μ ν) chart.W :=
      continuousOn_finsetSum Finset.univ fun j _ =>
        (hA_sm j ν).continuousOn.mul (hH_sm j μ).continuousOn
    exact hcW.mono chart.clV_sub_W
  have hne_clV : (closure chart.V).Nonempty := ⟨z₀, subset_closure chart.z₀_mem_V⟩
  have hex0 : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ z ∈ closure chart.V, ‖b₀ z‖ ≤ M₀ := by
    obtain ⟨w, hw, hmax⟩ := chart.compact_clV.exists_isMaxOn hne_clV hb₀_cont.norm
    exact ⟨‖b₀ w‖, norm_nonneg _, fun z hz => hmax hz⟩
  have hex1 : ∀ ν, ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ z ∈ closure chart.V, ‖b₁ ν z‖ ≤ M₁ := by
    intro ν
    obtain ⟨w, hw, hmax⟩ := chart.compact_clV.exists_isMaxOn hne_clV (hb₁_cont ν).norm
    exact ⟨‖b₁ ν w‖, norm_nonneg _, fun z hz => hmax hz⟩
  have hex2 : ∀ μ ν, ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ z ∈ closure chart.V, ‖b₂ μ ν z‖ ≤ M₂ := by
    intro μ ν
    obtain ⟨w, hw, hmax⟩ := chart.compact_clV.exists_isMaxOn hne_clV (hb₂_cont μ ν).norm
    exact ⟨‖b₂ μ ν w‖, norm_nonneg _, fun z hz => hmax hz⟩
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hex0
  choose M₁ hM₁_nn hM₁ using hex1
  choose M₂ hM₂_nn hM₂ using hex2
  let M_P : ℝ := M₀ + ∑ ν : Fin (2 * n), M₁ ν + ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), M₂ μ ν
  have hM_P_nn : 0 ≤ M_P := by
    dsimp only [M_P]
    exact add_nonneg (add_nonneg hM₀_nn (Finset.sum_nonneg fun ν _ => hM₁_nn ν))
      (Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => hM₂_nn μ ν)
  have hexp : ∀ (ψ : Cn n → ℝ), ContDiff ℝ 2 ψ → ∀ z ∈ chart.W,
      epsOpP S chart (cplx ψ) z =
        b₀ z * (ψ z : ℂ) +
        ∑ ν : Fin (2 * n), b₁ ν z * (cnRealPartial1 ν ψ z : ℂ) +
        ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), b₂ μ ν z * (cnRealPartial2 μ ν ψ z : ℂ) := by
    intro ψ hψ_cd z hzW
    have hψ_diff : DifferentiableAt ℝ ψ z := hψ_cd.differentiable (by simp) z
    have hp1_cd : ∀ ν : Fin (2 * n), ContDiff ℝ 1 (cnRealPartial1 ν ψ) := by
      intro ν
      have hfd : ContDiff ℝ 1 (fderiv ℝ ψ) :=
        hψ_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      exact hfd.clm_apply contDiff_const
    have hp1_diff : ∀ ν : Fin (2 * n), DifferentiableAt ℝ (cnRealPartial1 ν ψ) z :=
      fun ν => (hp1_cd ν).differentiable (by simp) z
    have hA_diff : ∀ j ν, DifferentiableAt ℝ (A_c j ν) z :=
      fun j ν => ((hA_sm j ν).differentiableOn (by simp)).differentiableAt (chart.isOpen_W.mem_nhds hzW)
    have hdBar_diff : ∀ j, DifferentiableAt ℝ (dBar j) z :=
      fun j => ((hdBar_sm j).differentiableOn (by simp)).differentiableAt (chart.isOpen_W.mem_nhds hzW)
    have hα_diff : ∀ j m, DifferentiableAt ℝ (α_c j m) z :=
      fun j m => ((hα_sm j m).differentiableOn (by simp)).differentiableAt (chart.isOpen_W.mem_nhds hzW)
    have hterm1 : ∀ j : Fin n,
        ((chart.L j).apply (fun w => (chart.L j).applyBar (cplx ψ) w +
          divFrameBar S chart j w * (ψ w : ℂ)) z +
          divFrame S chart j z * ((chart.L j).applyBar (cplx ψ) z +
            divFrameBar S chart j z * (ψ z : ℂ))) =
        ((chart.L j).apply (dBar j) z + dHol j z * dBar j z) * (ψ z : ℂ) +
          ∑ ν : Fin (2 * n),
            ((chart.L j).apply (A_c j ν) z + dBar j z * H_c j ν z + dHol j z * A_c j ν z) *
              (cnRealPartial1 ν ψ z : ℂ) +
          ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
            (A_c j ν z * H_c j μ z) * (cnRealPartial2 μ ν ψ z : ℂ) := by
      intro j
      have hbar_fun : (chart.L j).applyBar (cplx ψ) =
          fun w => ∑ ν : Fin (2 * n), A_c j ν w * (cnRealPartial1 ν ψ w : ℂ) := by
        funext w; exact vfield_applyBar_cplx_eq_sum (chart.L j) ψ w
      have hsum_diff : DifferentiableAt ℝ
          (fun w => ∑ ν : Fin (2 * n), A_c j ν w * (cnRealPartial1 ν ψ w : ℂ)) z :=
        DifferentiableAt.fun_sum fun ν _ =>
          (hA_diff j ν).mul (Complex.ofRealCLM.differentiableAt.comp z (hp1_diff ν))
      have hdBarψ_diff : DifferentiableAt ℝ (fun w => dBar j w * (ψ w : ℂ)) z :=
        (hdBar_diff j).mul (Complex.ofRealCLM.differentiableAt.comp z hψ_diff)
      have hadd_apply :
          (chart.L j).apply (fun w => (chart.L j).applyBar (cplx ψ) w +
            divFrameBar S chart j w * (ψ w : ℂ)) z =
          (chart.L j).apply (fun w => ∑ ν : Fin (2 * n), A_c j ν w * (cnRealPartial1 ν ψ w : ℂ)) z +
            (chart.L j).apply (fun w => dBar j w * (ψ w : ℂ)) z := by
        rw [hbar_fun]
        exact (chart.L j).apply_add hsum_diff hdBarψ_diff
      have hsum_apply :
          (chart.L j).apply (fun w => ∑ ν : Fin (2 * n), A_c j ν w * (cnRealPartial1 ν ψ w : ℂ)) z =
            ∑ ν : Fin (2 * n), ((chart.L j).apply (A_c j ν) z * (cnRealPartial1 ν ψ z : ℂ) +
              ∑ μ : Fin (2 * n), (A_c j ν z * H_c j μ z) * (cnRealPartial2 μ ν ψ z : ℂ)) := by
        have hs := vfield_apply_sum_aux (chart.L j) Finset.univ
          (F := fun ν w => A_c j ν w * (cnRealPartial1 ν ψ w : ℂ))
          (fun ν _ => (hA_diff j ν).mul (Complex.ofRealCLM.differentiableAt.comp z (hp1_diff ν)))
        rw [hs]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [vfield_apply_mul_cplx (chart.L j) (hA_diff j ν) (hp1_diff ν)]
        rfl
      have hdBar_apply :
          (chart.L j).apply (fun w => dBar j w * (ψ w : ℂ)) z =
            (chart.L j).apply (dBar j) z * (ψ z : ℂ) +
              ∑ μ : Fin (2 * n), (dBar j z * H_c j μ z) * (cnRealPartial1 μ ψ z : ℂ) :=
        vfield_apply_mul_cplx (chart.L j) (hdBar_diff j) hψ_diff
      rw [hadd_apply, hsum_apply, hdBar_apply, vfield_applyBar_cplx_eq_sum (chart.L j) ψ z]
      dsimp only [dHol, dBar, A_c, H_c]
      have hcomm_j : (∑ ν : Fin (2 * n), ∑ μ : Fin (2 * n),
          (antiholCoordCoeff (chart.L j) ν z * holCoordCoeff (chart.L j) μ z) *
            (cnRealPartial2 μ ν ψ z : ℂ)) =
          ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
            (antiholCoordCoeff (chart.L j) ν z * holCoordCoeff (chart.L j) μ z) *
              (cnRealPartial2 μ ν ψ z : ℂ) := Finset.sum_comm
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hcomm_j]
      have hsplit1 : (∑ ν : Fin (2 * n),
          ((chart.L j).apply (antiholCoordCoeff (chart.L j) ν) z +
            divFrameBar S chart j z * holCoordCoeff (chart.L j) ν z +
            divFrame S chart j z * antiholCoordCoeff (chart.L j) ν z) *
            (cnRealPartial1 ν ψ z : ℂ)) =
          ∑ ν : Fin (2 * n), (chart.L j).apply (antiholCoordCoeff (chart.L j) ν) z *
              (cnRealPartial1 ν ψ z : ℂ) +
            ∑ ν : Fin (2 * n), divFrameBar S chart j z * holCoordCoeff (chart.L j) ν z *
              (cnRealPartial1 ν ψ z : ℂ) +
            ∑ ν : Fin (2 * n), divFrame S chart j z * antiholCoordCoeff (chart.L j) ν z *
              (cnRealPartial1 ν ψ z : ℂ) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsplit1]
      have hmul_sum_assoc : (∑ x : Fin (2 * n), divFrame S chart j z *
          (antiholCoordCoeff (chart.L j) x z * (cnRealPartial1 x ψ z : ℂ))) =
          ∑ ν : Fin (2 * n), divFrame S chart j z * antiholCoordCoeff (chart.L j) ν z *
            (cnRealPartial1 ν ψ z : ℂ) := by
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hmul_sum_assoc]
      ring
    have hterm2 : ∀ j m : Fin n,
        ((chart.L m).apply (fun w => epsAlpha chart j j m w * (ψ w : ℂ)) z +
          divFrame S chart m z * (epsAlpha chart j j m z * (ψ z : ℂ))) =
        ((chart.L m).apply (α_c j m) z + dHol m z * α_c j m z) * (ψ z : ℂ) +
          ∑ ν : Fin (2 * n), (α_c j m z * H_c m ν z) * (cnRealPartial1 ν ψ z : ℂ) := by
      intro j m
      rw [vfield_apply_mul_cplx (chart.L m) (hα_diff j m) hψ_diff]
      dsimp only [dHol, α_c, H_c]
      ring
    dsimp only [epsOpP]
    simp_rw [hterm1, hterm2, Finset.sum_add_distrib]
    have hcomm1 : (∑ x : Fin n, ∑ ν : Fin (2 * n),
        ((chart.L x).apply (A_c x ν) z + dBar x z * H_c x ν z + dHol x z * A_c x ν z) *
          (cnRealPartial1 ν ψ z : ℂ)) =
        ∑ ν : Fin (2 * n), ∑ x : Fin n,
          ((chart.L x).apply (A_c x ν) z + dBar x z * H_c x ν z + dHol x z * A_c x ν z) *
            (cnRealPartial1 ν ψ z : ℂ) := Finset.sum_comm
    have hcomm2 : (∑ x : Fin n, ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        (A_c x ν z * H_c x μ z) * (cnRealPartial2 μ ν ψ z : ℂ)) =
        ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), ∑ x : Fin n,
          (A_c x ν z * H_c x μ z) * (cnRealPartial2 μ ν ψ z : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    have hcomm3 : (∑ x : Fin n, ∑ y : Fin n, ∑ ν : Fin (2 * n),
        (α_c x y z * H_c y ν z) * (cnRealPartial1 ν ψ z : ℂ)) =
        ∑ ν : Fin (2 * n), ∑ x : Fin n, ∑ y : Fin n,
          (α_c x y z * H_c y ν z) * (cnRealPartial1 ν ψ z : ℂ) := by
      calc (∑ x : Fin n, ∑ y : Fin n, ∑ ν : Fin (2 * n),
            (α_c x y z * H_c y ν z) * (cnRealPartial1 ν ψ z : ℂ))
          = ∑ x : Fin n, ∑ ν : Fin (2 * n), ∑ y : Fin n,
              (α_c x y z * H_c y ν z) * (cnRealPartial1 ν ψ z : ℂ) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ ν : Fin (2 * n), ∑ x : Fin n, ∑ y : Fin n,
              (α_c x y z * H_c y ν z) * (cnRealPartial1 ν ψ z : ℂ) := Finset.sum_comm
    rw [hcomm1, hcomm2, hcomm3]
    dsimp only [b₀, b₁, b₂]
    simp_rw [sub_mul]
    simp_rw [Finset.sum_mul, Finset.sum_sub_distrib]
    ring
  refine ⟨b₀, b₁, b₂, M_P, hM_P_nn, hexp, ?_⟩
  intro ψ A hψ_cd hA_nn hbounds z hzV
  have hzW : z ∈ chart.W := chart.V_sub_W hzV
  have hzcl : z ∈ closure chart.V := subset_closure hzV
  obtain ⟨hb0, hb1, hb2⟩ := hbounds z hzV
  rw [hexp ψ hψ_cd z hzW]
  calc ‖b₀ z * (ψ z : ℂ) +
        ∑ ν : Fin (2 * n), b₁ ν z * (cnRealPartial1 ν ψ z : ℂ) +
        ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), b₂ μ ν z * (cnRealPartial2 μ ν ψ z : ℂ)‖
      ≤ ‖b₀ z * (ψ z : ℂ) + ∑ ν : Fin (2 * n), b₁ ν z * (cnRealPartial1 ν ψ z : ℂ)‖ +
          ‖∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), b₂ μ ν z * (cnRealPartial2 μ ν ψ z : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (‖b₀ z * (ψ z : ℂ)‖ + ‖∑ ν : Fin (2 * n), b₁ ν z * (cnRealPartial1 ν ψ z : ℂ)‖) +
          ‖∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), b₂ μ ν z * (cnRealPartial2 μ ν ψ z : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖b₀ z‖ * ‖(ψ z : ℂ)‖ +
          ∑ ν : Fin (2 * n), ‖b₁ ν z‖ * ‖(cnRealPartial1 ν ψ z : ℂ)‖ +
          ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), ‖b₂ μ ν z‖ * ‖(cnRealPartial2 μ ν ψ z : ℂ)‖ := by
        refine add_le_add (add_le_add (by rw [norm_mul]) ?_) ?_
        · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => by rw [norm_mul])
        · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => by rw [norm_mul]))
    _ ≤ M₀ * A + ∑ ν : Fin (2 * n), M₁ ν * A +
          ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), M₂ μ ν * A := by
        simp only [Complex.norm_real, Real.norm_eq_abs]
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul (hM₀ z hzcl) hb0 (abs_nonneg _) hM₀_nn
        · exact Finset.sum_le_sum fun ν _ =>
            mul_le_mul (hM₁ ν z hzcl) (hb1 ν) (abs_nonneg _) (hM₁_nn ν)
        · exact Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ =>
            mul_le_mul (hM₂ μ ν z hzcl) (hb2 μ ν) (abs_nonneg _) (hM₂_nn μ ν)
    _ = M_P * A := by
        dsimp only [M_P]
        simp only [← Finset.sum_mul]
        ring

private lemma epsLeOne_step9 (n : ℕ) :
    ∃ A_psi : ℝ, 0 ≤ A_psi ∧
      ∀ (z_δ : Cn n) (ρ_δ : ℝ), 0 < ρ_δ → ρ_δ ≤ 1 →
        ∃ ψ_δ : Cn n → ℝ,
          ContDiff ℝ ∞ ψ_δ ∧ HasCompactSupport ψ_δ ∧ tsupport ψ_δ ⊆ Metric.ball z_δ ρ_δ ∧
          (∀ z : Cn n, 0 ≤ ψ_δ z ∧ ψ_δ z ≤ 1) ∧
          (∀ z ∈ Metric.ball z_δ (ρ_δ / 2), ψ_δ z = 1) ∧
          (∀ z : Cn n, |ψ_δ z| ≤ A_psi * ρ_δ⁻¹ ^ 2 ∧
            (∀ ν : Fin (2 * n), |cnRealPartial1 ν ψ_δ z| ≤ A_psi * ρ_δ⁻¹ ^ 2) ∧
            (∀ μ ν : Fin (2 * n), |cnRealPartial2 μ ν ψ_δ z| ≤ A_psi * ρ_δ⁻¹ ^ 2)) := by
  obtain ⟨ψ₁, hψ₁_cd, hψ₁_supp, hψ₁_sub, hψ₁_01, V₀, _, hcb_sub_V₀, hψ₁_one⟩ :=
    Catlin.Cited.smoothUrysohn_ball (0 : Cn n) (by norm_num : (1 / 2 : ℝ) < 1)
  have hp1_cd : ∀ ν : Fin (2 * n), ContDiff ℝ ∞ (cnRealPartial1 ν ψ₁) := fun ν =>
    (hψ₁_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
  have hp1_cont : ∀ ν : Fin (2 * n), Continuous (cnRealPartial1 ν ψ₁) :=
    fun ν => (hp1_cd ν).continuous
  have hp2_cont : ∀ μ ν : Fin (2 * n), Continuous (cnRealPartial2 μ ν ψ₁) := by
    intro μ ν
    have hfd := (hp1_cd ν).continuous_fderiv (by simp)
    exact hfd.clm_apply continuous_const
  have hcomp_cb : IsCompact (Metric.closedBall (0 : Cn n) 1) := isCompact_closedBall 0 1
  have hne_cb : (Metric.closedBall (0 : Cn n) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨x₀', _, hx₀'_max⟩ :=
    hcomp_cb.exists_isMaxOn hne_cb hψ₁_cd.continuous.abs.continuousOn
  have hex1 : ∀ ν : Fin (2 * n),
      ∃ A₁ : ℝ, 0 ≤ A₁ ∧ ∀ x : Cn n, |cnRealPartial1 ν ψ₁ x| ≤ A₁ := by
    intro ν
    obtain ⟨x₁, _, hx₁_max⟩ :=
      hcomp_cb.exists_isMaxOn hne_cb (hp1_cont ν).abs.continuousOn
    refine ⟨|cnRealPartial1 ν ψ₁ x₁|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : Cn n) 1
    · exact hx₁_max hx
    · have hx_not_ts : x ∉ tsupport ψ₁ := fun hm =>
        hx (Metric.ball_subset_closedBall (hψ₁_sub hm))
      rw [(real_eq_zero_of_notMem_tsupport hx_not_ts).2.1 ν, abs_zero]
      exact abs_nonneg _
  have hex2 : ∀ μ ν : Fin (2 * n),
      ∃ A₂ : ℝ, 0 ≤ A₂ ∧ ∀ x : Cn n, |cnRealPartial2 μ ν ψ₁ x| ≤ A₂ := by
    intro μ ν
    obtain ⟨x₂, _, hx₂_max⟩ :=
      hcomp_cb.exists_isMaxOn hne_cb (hp2_cont μ ν).abs.continuousOn
    refine ⟨|cnRealPartial2 μ ν ψ₁ x₂|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : Cn n) 1
    · exact hx₂_max hx
    · have hx_not_ts : x ∉ tsupport ψ₁ := fun hm =>
        hx (Metric.ball_subset_closedBall (hψ₁_sub hm))
      rw [(real_eq_zero_of_notMem_tsupport hx_not_ts).2.2 μ ν, abs_zero]
      exact abs_nonneg _
  let A₀ : ℝ := |ψ₁ x₀'|
  have hA₀_nn : 0 ≤ A₀ := abs_nonneg _
  have hA₀ : ∀ x : Cn n, |ψ₁ x| ≤ A₀ := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Cn n) 1
    · exact hx₀'_max hx
    · have hx_not_ts : x ∉ tsupport ψ₁ := fun hm =>
        hx (Metric.ball_subset_closedBall (hψ₁_sub hm))
      rw [(real_eq_zero_of_notMem_tsupport hx_not_ts).1, abs_zero]
      exact hA₀_nn
  choose A₁ hA₁_nn hA₁ using hex1
  choose A₂ hA₂_nn hA₂ using hex2
  let A_psi : ℝ := A₀ + ∑ ν : Fin (2 * n), A₁ ν + ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), A₂ μ ν
  have hA_psi_nn : 0 ≤ A_psi := by
    dsimp only [A_psi]
    exact add_nonneg (add_nonneg hA₀_nn (Finset.sum_nonneg fun ν _ => hA₁_nn ν))
      (Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => hA₂_nn μ ν)
  have hA₀_le : A₀ ≤ A_psi := by
    dsimp only [A_psi]
    have h1 : 0 ≤ ∑ ν : Fin (2 * n), A₁ ν := Finset.sum_nonneg fun ν _ => hA₁_nn ν
    have h2 : 0 ≤ ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), A₂ μ ν :=
      Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => hA₂_nn μ ν
    linarith
  have hA₁_le : ∀ ν, A₁ ν ≤ A_psi := by
    intro ν
    dsimp only [A_psi]
    have h1 : A₁ ν ≤ ∑ ν' : Fin (2 * n), A₁ ν' :=
      Finset.single_le_sum (fun ν' _ => hA₁_nn ν') (Finset.mem_univ ν)
    have h2 : 0 ≤ ∑ μ : Fin (2 * n), ∑ ν' : Fin (2 * n), A₂ μ ν' :=
      Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν' _ => hA₂_nn μ ν'
    linarith
  have hA₂_le : ∀ μ ν, A₂ μ ν ≤ A_psi := by
    intro μ ν
    dsimp only [A_psi]
    have h1 : 0 ≤ ∑ ν' : Fin (2 * n), A₁ ν' := Finset.sum_nonneg fun ν' _ => hA₁_nn ν'
    have h2 : A₂ μ ν ≤ ∑ ν' : Fin (2 * n), A₂ μ ν' :=
      Finset.single_le_sum (fun ν' _ => hA₂_nn μ ν') (Finset.mem_univ ν)
    have h3 : (∑ ν' : Fin (2 * n), A₂ μ ν') ≤
        ∑ μ' : Fin (2 * n), ∑ ν' : Fin (2 * n), A₂ μ' ν' :=
      Finset.single_le_sum (fun μ' _ => Finset.sum_nonneg fun ν' _ => hA₂_nn μ' ν')
        (Finset.mem_univ μ)
    linarith
  refine ⟨A_psi, hA_psi_nn, fun z_δ ρ_δ hρ_pos hρ_le_one => ?_⟩
  let T : Cn n → Cn n := fun z => ρ_δ⁻¹ • (z - z_δ)
  let T_inv : Cn n → Cn n := fun y => z_δ + ρ_δ • y
  let ψ_δ : Cn n → ℝ := fun z => ψ₁ (T z)
  have hT_cd : ContDiff ℝ ∞ T :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Cn n => ρ_δ⁻¹)).smul
      ((contDiff_id : ContDiff ℝ ∞ (fun z : Cn n => z)).sub contDiff_const)
  have hψδ_cd : ContDiff ℝ ∞ ψ_δ := hψ₁_cd.comp hT_cd
  have hT_inv_cont : Continuous T_inv :=
    continuous_const.add (continuous_id.const_smul ρ_δ)
  have hTT_inv : ∀ z : Cn n, T_inv (T z) = z := by
    intro z
    dsimp only [T_inv, T]
    rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
    abel
  have hsub_img : tsupport ψ_δ ⊆ T_inv '' tsupport ψ₁ := by
    have hcomp_img : IsCompact (T_inv '' tsupport ψ₁) :=
      hψ₁_supp.image hT_inv_cont
    refine closure_minimal ?_ hcomp_img.isClosed
    intro z hz
    rw [Function.mem_support] at hz
    refine ⟨T z, subset_closure (Function.mem_support.mpr hz), hTT_inv z⟩
  have hψδ_supp : HasCompactSupport ψ_δ :=
    (hψ₁_supp.image hT_inv_cont).of_isClosed_subset (isClosed_tsupport ψ_δ) hsub_img
  have hψδ_sub : tsupport ψ_δ ⊆ Metric.ball z_δ ρ_δ := by
    intro z hz
    obtain ⟨y, hy_ts, rfl⟩ := hsub_img hz
    have hy_ball : y ∈ Metric.ball (0 : Cn n) 1 := hψ₁_sub hy_ts
    rw [Metric.mem_ball, dist_zero_right] at hy_ball
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [T_inv]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    calc ρ_δ * ‖y‖ < ρ_δ * 1 := mul_lt_mul_of_pos_left hy_ball hρ_pos
      _ = ρ_δ := mul_one _
  have hψδ_01 : ∀ z : Cn n, 0 ≤ ψ_δ z ∧ ψ_δ z ≤ 1 := fun z => hψ₁_01 (T z)
  have hψδ_one : ∀ z ∈ Metric.ball z_δ (ρ_δ / 2), ψ_δ z = 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hTz : T z ∈ Metric.closedBall (0 : Cn n) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [T]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      calc ρ_δ⁻¹ * ‖z - z_δ‖ ≤ ρ_δ⁻¹ * (ρ_δ / 2) :=
          mul_le_mul_of_nonneg_left hz.le (inv_nonneg.mpr hρ_pos.le)
        _ = 1 / 2 := by rw [← mul_div_assoc, inv_mul_cancel₀ hρ_pos.ne', one_div]
    exact hψ₁_one (T z) (hcb_sub_V₀ hTz)
  have hT_fderiv : ∀ z : Cn n,
      HasFDerivAt T (ρ_δ⁻¹ • ContinuousLinearMap.id ℝ (Cn n)) z := fun z =>
    ((hasFDerivAt_id z).sub_const z_δ).const_smul ρ_δ⁻¹
  have hchain : ∀ (g : Cn n → ℝ) (hg : ContDiff ℝ 1 g) (ν : Fin (2 * n)) (z : Cn n),
      cnRealPartial1 ν (fun w => g (T w)) z = ρ_δ⁻¹ * cnRealPartial1 ν g (T z) := by
    intro g hg ν z
    have hg_at : HasFDerivAt g (fderiv ℝ g (T z)) (T z) :=
      (hg.differentiable (by simp) (T z)).hasFDerivAt
    have hcomp := (hg_at.comp z (hT_fderiv z)).fderiv
    change fderiv ℝ (g ∘ T) z (cnRealBasisVec n ν) = _
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, cnRealPartial1]
  have hp1_eq : ∀ ν (z : Cn n),
      cnRealPartial1 ν ψ_δ z = ρ_δ⁻¹ * cnRealPartial1 ν ψ₁ (T z) :=
    fun ν z => hchain ψ₁ (hψ₁_cd.of_le (by simp)) ν z
  have hp2_eq : ∀ μ ν (z : Cn n),
      cnRealPartial2 μ ν ψ_δ z = ρ_δ⁻¹ ^ 2 * cnRealPartial2 μ ν ψ₁ (T z) := by
    intro μ ν z
    have hfun : cnRealPartial1 ν ψ_δ = fun w => ρ_δ⁻¹ * cnRealPartial1 ν ψ₁ (T w) :=
      funext (hp1_eq ν)
    have hdiff : HasFDerivAt (fun w => cnRealPartial1 ν ψ₁ (T w))
        (fderiv ℝ (fun w => cnRealPartial1 ν ψ₁ (T w)) z) z :=
      (((hp1_cd ν).comp hT_cd).differentiable (by simp) z).hasFDerivAt
    have hmul_fd : fderiv ℝ (fun w => ρ_δ⁻¹ * cnRealPartial1 ν ψ₁ (T w)) z =
        ρ_δ⁻¹ • fderiv ℝ (fun w => cnRealPartial1 ν ψ₁ (T w)) z :=
      (hdiff.const_mul ρ_δ⁻¹).fderiv
    change fderiv ℝ (cnRealPartial1 ν ψ_δ) z (cnRealBasisVec n μ) = _
    rw [hfun, hmul_fd]
    simp only [smul_apply, smul_eq_mul]
    rw [show fderiv ℝ (fun w => cnRealPartial1 ν ψ₁ (T w)) z (cnRealBasisVec n μ) =
        cnRealPartial1 μ (fun w => cnRealPartial1 ν ψ₁ (T w)) z from rfl]
    rw [hchain (cnRealPartial1 ν ψ₁) ((hp1_cd ν).of_le (by simp)) μ z]
    change ρ_δ⁻¹ * (ρ_δ⁻¹ * cnRealPartial2 μ ν ψ₁ (T z)) = _
    ring
  have hinv_ge_one : 1 ≤ ρ_δ⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_le_one
  have hinv_le_sq : ρ_δ⁻¹ ≤ ρ_δ⁻¹ ^ 2 := by nlinarith
  have hone_le_sq : 1 ≤ ρ_δ⁻¹ ^ 2 := by nlinarith
  refine ⟨ψ_δ, hψδ_cd, hψδ_supp, hψδ_sub, hψδ_01, hψδ_one, fun z => ⟨?_, ?_, ?_⟩⟩
  · calc |ψ_δ z| = |ψ₁ (T z)| := rfl
      _ ≤ A₀ := hA₀ (T z)
      _ ≤ A_psi := hA₀_le
      _ = A_psi * 1 := (mul_one _).symm
      _ ≤ A_psi * ρ_δ⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hone_le_sq hA_psi_nn
  · intro ν
    rw [hp1_eq ν z, abs_mul, abs_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    calc ρ_δ⁻¹ * |cnRealPartial1 ν ψ₁ (T z)|
        ≤ ρ_δ⁻¹ * A₁ ν := mul_le_mul_of_nonneg_left (hA₁ ν (T z)) (inv_nonneg.mpr hρ_pos.le)
      _ ≤ ρ_δ⁻¹ ^ 2 * A_psi :=
          mul_le_mul hinv_le_sq (hA₁_le ν) (hA₁_nn ν) (by positivity)
      _ = A_psi * ρ_δ⁻¹ ^ 2 := by ring
  · intro μ ν
    rw [hp2_eq μ ν z, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc ρ_δ⁻¹ ^ 2 * |cnRealPartial2 μ ν ψ₁ (T z)|
        ≤ ρ_δ⁻¹ ^ 2 * A₂ μ ν := mul_le_mul_of_nonneg_left (hA₂ μ ν (T z)) (sq_nonneg _)
      _ ≤ ρ_δ⁻¹ ^ 2 * A_psi :=
          mul_le_mul_of_nonneg_left (hA₂_le μ ν) (sq_nonneg _)
      _ = A_psi * ρ_δ⁻¹ ^ 2 := by ring

private lemma epsLeOne_step10 {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {V : Set (Cn n)} (hW_sub_V : chart.W ⊆ V)
    {c ε : ℝ} (hc : 0 < c)
    {κ_minus κ_plus : ℝ} (hκ_minus_pos : 0 < κ_minus) (hκ_plus_pos : 0 < κ_plus)
    (hκ_bounds : ∀ z ∈ closure chart.V, κ_minus ≤ S.kappa z ∧ S.kappa z ≤ κ_plus)
    {M_P A_psi : ℝ} (hM_P_nonneg : 0 ≤ M_P) (hA_psi_nonneg : 0 ≤ A_psi)
    (hstep8_bound : ∀ (ψ : Cn n → ℝ) (A : ℝ), ContDiff ℝ 2 ψ → 0 ≤ A →
      (∀ z ∈ chart.V, |ψ z| ≤ A ∧
        (∀ ν : Fin (2 * n), |cnRealPartial1 ν ψ z| ≤ A) ∧
        (∀ μ ν : Fin (2 * n), |cnRealPartial2 μ ν ψ z| ≤ A)) →
      ∀ z ∈ chart.V, ‖epsOpP S chart (cplx ψ) z‖ ≤ M_P * A)
    {δ : ℝ} (hδ_pos : 0 < δ) {z_δ : Cn n} {ρ_δ : ℝ}
    (hρ_pos : 0 < ρ_δ) (hB_sub_stripV : Metric.ball z_δ ρ_δ ⊆ S.strip δ ∩ chart.V)
    (lam : Cn n → ℝ) (hlam_cd : ContDiffOn ℝ 2 lam (V ∩ S.Ω))
    (hlam_bnd : ∀ z ∈ V ∩ S.Ω, |lam z| ≤ 1)
    (h4_bound : ∀ z ∈ chart.V ∩ S.strip δ,
      c * δ ^ (-(2 * ε)) ≤ (∑ j : Fin n, leviMatrixInFrame lam chart.L z j j).re ∧
        (∑ j : Fin n, leviMatrixInFrame lam chart.L z j j) =
          ((∑ j : Fin n, leviMatrixInFrame lam chart.L z j j).re : ℂ))
    (ψ_δ : Cn n → ℝ) (hψδ_cd : ContDiff ℝ ∞ ψ_δ) (hψδ_supp : HasCompactSupport ψ_δ)
    (hψδ_sub : tsupport ψ_δ ⊆ Metric.ball z_δ ρ_δ)
    (hψδ_01 : ∀ z : Cn n, 0 ≤ ψ_δ z ∧ ψ_δ z ≤ 1)
    (hψδ_one : ∀ z ∈ Metric.ball z_δ (ρ_δ / 2), ψ_δ z = 1)
    (hψδ_der : ∀ z : Cn n, |ψ_δ z| ≤ A_psi * ρ_δ⁻¹ ^ 2 ∧
      (∀ ν : Fin (2 * n), |cnRealPartial1 ν ψ_δ z| ≤ A_psi * ρ_δ⁻¹ ^ 2) ∧
      (∀ μ ν : Fin (2 * n), |cnRealPartial2 μ ν ψ_δ z| ≤ A_psi * ρ_δ⁻¹ ^ 2)) :
    c * δ ^ (-(2 * ε)) * κ_minus * MeasureTheory.volume.real (Metric.ball (0 : Cn n) (1 / 2)) *
        ρ_δ ^ (2 * n) ≤
      M_P * A_psi * ρ_δ⁻¹ ^ 2 * κ_plus * MeasureTheory.volume.real (Metric.ball (0 : Cn n) 1) *
        ρ_δ ^ (2 * n) := by
  let B_δ : Set (Cn n) := Metric.ball z_δ ρ_δ
  let B_half : Set (Cn n) := Metric.ball z_δ (ρ_δ / 2)
  have hB_half_sub_B : B_half ⊆ B_δ := Metric.ball_subset_ball (by linarith)
  have hB_sub_V : B_δ ⊆ chart.V := fun z hz => (hB_sub_stripV hz).2
  have hB_sub_Ω : B_δ ⊆ S.Ω := fun z hz => S.strip_subset_Ω δ (hB_sub_stripV hz).1
  have hB_half_sub_V : B_half ⊆ chart.V := hB_half_sub_B.trans hB_sub_V
  have hB_half_sub_Ω : B_half ⊆ S.Ω := hB_half_sub_B.trans hB_sub_Ω
  have hts_cplx : tsupport (cplx ψ_δ) = tsupport ψ_δ := by
    have hsupp : Function.support (cplx ψ_δ) = Function.support ψ_δ := by
      ext z; simp [cplx]
    rw [tsupport, hsupp, tsupport]
  have hcplx_cd : ContDiff ℝ 2 (cplx ψ_δ) :=
    (Complex.ofRealCLM.contDiff (n := 2)).comp (hψδ_cd.of_le (by simp))
  have hcplx_supp : HasCompactSupport (cplx ψ_δ) :=
    hψδ_supp.comp_left Complex.ofReal_zero
  have hcplx_sub : tsupport (cplx ψ_δ) ⊆ chart.V ∩ S.Ω := by
    rw [hts_cplx]
    exact fun z hz => ⟨(hB_sub_stripV (hψδ_sub hz)).2, S.strip_subset_Ω δ (hB_sub_stripV (hψδ_sub hz)).1⟩
  let τ : Cn n → ℂ := fun z => ∑ j : Fin n, leviMatrixInFrame lam chart.L z j j
  have h7 := epsLeOne_step7 S chart hW_sub_V lam hlam_cd (cplx ψ_δ) hcplx_cd hcplx_supp hcplx_sub
  have hWΩ_open : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
  have hWΩ_sub : chart.W ∩ S.Ω ⊆ V ∩ S.Ω := fun w hw => ⟨hW_sub_V hw.1, hw.2⟩
  have hts_sub_WΩ : tsupport (cplx ψ_δ) ⊆ chart.W ∩ S.Ω :=
    hcplx_sub.trans (fun z hz => ⟨chart.V_sub_W hz.1, hz.2⟩)
  have hlhs_cont : Continuous (fun z => (ψ_δ z : ℂ) * τ z) := by
    refine (contDiff_of_open_compl_closed (k := 0) hWΩ_open (isClosed_tsupport (cplx ψ_δ))
      hts_sub_WΩ ?_ (fun z hz => by
        have hz0 : ψ_δ z = 0 := image_eq_zero_of_notMem_tsupport (hts_cplx ▸ hz)
        simp [hz0])).continuous
    have hc2_lam : ContDiffOn ℝ 2 (cplx lam) (chart.W ∩ S.Ω) :=
      (hlam_cd.mono hWΩ_sub).cplx
    have hτ_cd : ContDiffOn ℝ 0 τ (chart.W ∩ S.Ω) := by
      refine ContDiffOn.sum fun j _ => ?_
      have hstep5_j : ∀ z ∈ chart.W ∩ S.Ω, leviMatrixInFrame lam chart.L z j j =
          (chart.L j).applyBar ((chart.L j).apply (cplx lam)) z +
            ∑ m : Fin n, epsAlpha chart j j m z * (chart.L m).apply (cplx lam) z :=
        fun z hz => epsLeOne_step5 S chart hW_sub_V lam hlam_cd j z hz
      refine ContDiffOn.congr ?_ hstep5_j
      have hL_sm : ∀ m : Fin n, ContDiffOn ℝ ∞ (chart.L m) (chart.W ∩ S.Ω) :=
        fun m => (chart.adapted.smooth_L m).mono Set.inter_subset_left
      have hLj_lam : ContDiffOn ℝ 1 ((chart.L j).apply (cplx lam)) (chart.W ∩ S.Ω) :=
        (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
          hWΩ_open (hL_sm j) hc2_lam).1
      have h1 := (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
        hWΩ_open (hL_sm j) hLj_lam).2
      refine h1.add (ContDiffOn.sum fun m _ => ?_)
      have hα_cd : ContDiffOn ℝ 0 (epsAlpha chart j j m) (chart.W ∩ S.Ω) :=
        ((show ContDiffOn ℝ ∞ (epsAlpha chart j j m) chart.W from contDiffOn_frameAlpha chart.adapted j j m).mono Set.inter_subset_left).of_le (by simp)
      have hLm_lam : ContDiffOn ℝ 0 ((chart.L m).apply (cplx lam)) (chart.W ∩ S.Ω) :=
        (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)
          hWΩ_open (hL_sm m) hc2_lam).1
      exact hα_cd.mul hLm_lam
    exact (hcplx_cd.contDiffOn.of_le (by simp)).mul hτ_cd
  have hlhs_int : MeasureTheory.IntegrableOn (fun z => (ψ_δ z : ℂ) * τ z) S.Ω S.dVg :=
    S.integrableOn_of_continuousOn_closure hlhs_cont.continuousOn
  have hre_lhs : (∫ z in S.Ω, (ψ_δ z : ℂ) * τ z ∂S.dVg).re =
      ∫ z in S.Ω, ψ_δ z * (τ z).re ∂S.dVg := by
    have hcomm := Complex.reCLM.integral_comp_comm hlhs_int
    change Complex.reCLM (∫ z in S.Ω, (ψ_δ z : ℂ) * τ z ∂S.dVg) = _
    rw [← hcomm]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    change ((ψ_δ z : ℂ) * τ z).re = ψ_δ z * (τ z).re
    simp [Complex.mul_re]
  have hrhs_cont : Continuous (fun z => (lam z : ℂ) * epsOpP S chart (cplx ψ_δ) z) := by
    refine (contDiff_of_open_compl_closed (k := 0) hWΩ_open (isClosed_tsupport (cplx ψ_δ))
      hts_sub_WΩ ?_ (fun z hz => ?_)).continuous
    · have hc0_lam : ContDiffOn ℝ 0 (cplx lam) (chart.W ∩ S.Ω) :=
        ((hlam_cd.mono hWΩ_sub).cplx).of_le (by simp)
      have hP_cd : ContDiffOn ℝ 0 (epsOpP S chart (cplx ψ_δ)) (chart.W ∩ S.Ω) := by
        have hL_sm : ∀ j : Fin n, ContDiffOn ℝ ∞ (chart.L j) (chart.W ∩ S.Ω) :=
          fun j => (chart.adapted.smooth_L j).mono Set.inter_subset_left
        refine (ContDiffOn.sum fun j _ => ?_).sub
          (ContDiffOn.sum fun j _ => ContDiffOn.sum fun m _ => ?_)
        · have hbar := (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
            hWΩ_open (hL_sm j) hcplx_cd.contDiffOn).2
          have hdbar : ContDiffOn ℝ 1 (divFrameBar S chart j) (chart.W ∩ S.Ω) :=
            ((contDiffOn_divFrameBar S chart j).mono Set.inter_subset_left).of_le (by simp)
          have hψ₁ : ContDiffOn ℝ 1 (fun w => (chart.L j).applyBar (cplx ψ_δ) w +
              divFrameBar S chart j w * cplx ψ_δ w) (chart.W ∩ S.Ω) :=
            hbar.add (hdbar.mul (hcplx_cd.contDiffOn.of_le (by simp)))
          have hLψ₁ := (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
            hWΩ_open (hL_sm j) hψ₁).1
          have hd : ContDiffOn ℝ 0 (divFrame S chart j) (chart.W ∩ S.Ω) :=
            ((contDiffOn_divFrame S chart j).mono Set.inter_subset_left).of_le (by simp)
          exact hLψ₁.add (hd.mul (hψ₁.of_le (by simp)))
        · have hα_cd : ContDiffOn ℝ 1 (epsAlpha chart j j m) (chart.W ∩ S.Ω) :=
            ((show ContDiffOn ℝ ∞ (epsAlpha chart j j m) chart.W from contDiffOn_frameAlpha chart.adapted j j m).mono Set.inter_subset_left).of_le (by simp)
          have hψ₂ : ContDiffOn ℝ 1 (fun w => epsAlpha chart j j m w * cplx ψ_δ w) (chart.W ∩ S.Ω) :=
            hα_cd.mul (hcplx_cd.contDiffOn.of_le (by simp))
          have hLψ₂ := (contDiffOn_vfield_apply_of_le (by simp) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
            hWΩ_open (hL_sm m) hψ₂).1
          have hd : ContDiffOn ℝ 0 (divFrame S chart m) (chart.W ∩ S.Ω) :=
            ((contDiffOn_divFrame S chart m).mono Set.inter_subset_left).of_le (by simp)
          exact hLψ₂.add (hd.mul (hψ₂.of_le (by simp)))
      exact hc0_lam.mul hP_cd
    · have hz_not_ts : z ∉ tsupport (cplx ψ_δ) := hz
      have hP0 : epsOpP S chart (cplx ψ_δ) z = 0 := epsOpP_eq_zero_of_notMem_tsupport S chart hz_not_ts
      rw [hP0, mul_zero]
  have hψ_int_B : MeasureTheory.IntegrableOn ψ_δ B_δ S.dVg :=
    (S.integrableOn_of_continuousOn_closure hψδ_cd.continuous.continuousOn).mono_set hB_sub_Ω
  have hτ_re_int_B : MeasureTheory.IntegrableOn (fun z => ψ_δ z * (τ z).re) B_δ S.dVg := by
    have hc : Continuous (fun z => ((ψ_δ z : ℂ) * τ z).re) := Complex.continuous_re.comp hlhs_cont
    have hint := S.integrableOn_of_continuousOn_closure hc.continuousOn
    refine (hint.mono_set hB_sub_Ω).congr_fun (fun z _ => ?_) Metric.isOpen_ball.measurableSet
    simp [Complex.mul_re]
  have hconst_int_B_half : MeasureTheory.IntegrableOn (fun _ : Cn n => (1 : ℝ)) B_half S.dVg :=
    (S.integrableOn_of_continuousOn_closure continuousOn_const).mono_set hB_half_sub_Ω
  have hlhs_B :
      (∫ z in S.Ω, ψ_δ z * (τ z).re ∂S.dVg) = ∫ z in B_δ, ψ_δ z * (τ z).re ∂S.dVg := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      S.isOpen_Ω.measurableSet hB_sub_Ω fun z ⟨_, hzB⟩ => ?_
    have hz_not_ts : z ∉ tsupport ψ_δ := fun hm => hzB (hψδ_sub hm)
    rw [image_eq_zero_of_notMem_tsupport hz_not_ts, zero_mul]
  have h_low_chain :
      c * δ ^ (-(2 * ε)) * S.dVg.real B_half ≤ (∫ z in S.Ω, (ψ_δ z : ℂ) * τ z ∂S.dVg).re := by
    rw [hre_lhs, hlhs_B]
    have hmono1 : (∫ z in B_δ, c * δ ^ (-(2 * ε)) * ψ_δ z ∂S.dVg) ≤
        ∫ z in B_δ, ψ_δ z * (τ z).re ∂S.dVg := by
      refine MeasureTheory.setIntegral_mono_on (hψ_int_B.const_mul _) hτ_re_int_B
        Metric.isOpen_ball.measurableSet fun z hzB => ?_
      have hst := hB_sub_stripV hzB
      have h4 := (h4_bound z ⟨hst.2, hst.1⟩).1
      rw [mul_comm (ψ_δ z)]
      exact mul_le_mul_of_nonneg_right h4 (hψδ_01 z).1
    have hmono2 : S.dVg.real B_half ≤ ∫ z in B_δ, ψ_δ z ∂S.dVg := by
      have h1 : S.dVg.real B_half = ∫ z in B_half, (1 : ℝ) ∂S.dVg := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
      have h2 : ∫ z in B_half, (1 : ℝ) ∂S.dVg = ∫ z in B_half, ψ_δ z ∂S.dVg :=
        MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet
          fun z hz => (hψδ_one z hz).symm
      rw [h1, h2]
      refine MeasureTheory.setIntegral_mono_set hψ_int_B ?_ hB_half_sub_B.eventuallyLE
      exact Filter.Eventually.of_forall fun z => (hψδ_01 z).1
    calc c * δ ^ (-(2 * ε)) * S.dVg.real B_half
        ≤ c * δ ^ (-(2 * ε)) * ∫ z in B_δ, ψ_δ z ∂S.dVg :=
          mul_le_mul_of_nonneg_left hmono2 (mul_nonneg hc.le (Real.rpow_nonneg hδ_pos.le _))
      _ = ∫ z in B_δ, c * δ ^ (-(2 * ε)) * ψ_δ z ∂S.dVg :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ z in B_δ, ψ_δ z * (τ z).re ∂S.dVg := hmono1
  have hrhs_B :
      (∫ z in S.Ω, ‖(lam z : ℂ) * epsOpP S chart (cplx ψ_δ) z‖ ∂S.dVg) =
        ∫ z in B_δ, ‖(lam z : ℂ) * epsOpP S chart (cplx ψ_δ) z‖ ∂S.dVg := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      S.isOpen_Ω.measurableSet hB_sub_Ω fun z ⟨_, hzB⟩ => ?_
    have hz_not_ts : z ∉ tsupport (cplx ψ_δ) := by
      rw [hts_cplx]; exact fun hm => hzB (hψδ_sub hm)
    have hP0 : epsOpP S chart (cplx ψ_δ) z = 0 := epsOpP_eq_zero_of_notMem_tsupport S chart hz_not_ts
    simp [hP0]
  have h_upp_chain :
      (∫ z in S.Ω, (ψ_δ z : ℂ) * τ z ∂S.dVg).re ≤
        M_P * A_psi * ρ_δ⁻¹ ^ 2 * S.dVg.real B_δ := by
    have hnorm_rhs_int : MeasureTheory.IntegrableOn
        (fun z => ‖(lam z : ℂ) * epsOpP S chart (cplx ψ_δ) z‖) B_δ S.dVg :=
      (S.integrableOn_of_continuousOn_closure hrhs_cont.norm.continuousOn).mono_set hB_sub_Ω
    have hconst_int_B : MeasureTheory.IntegrableOn
        (fun _ : Cn n => M_P * A_psi * ρ_δ⁻¹ ^ 2) B_δ S.dVg :=
      (S.integrableOn_of_continuousOn_closure continuousOn_const).mono_set hB_sub_Ω
    have hP_bnd : ∀ z ∈ chart.V, ‖epsOpP S chart (cplx ψ_δ) z‖ ≤ M_P * (A_psi * ρ_δ⁻¹ ^ 2) :=
      hstep8_bound ψ_δ (A_psi * ρ_δ⁻¹ ^ 2) (hψδ_cd.of_le (by simp))
        (mul_nonneg hA_psi_nonneg (sq_nonneg _)) (fun z _ => hψδ_der z)
    calc (∫ z in S.Ω, (ψ_δ z : ℂ) * τ z ∂S.dVg).re
        ≤ ‖∫ z in S.Ω, (ψ_δ z : ℂ) * τ z ∂S.dVg‖ := Complex.re_le_norm _
      _ = ‖∫ z in S.Ω, (lam z : ℂ) * epsOpP S chart (cplx ψ_δ) z ∂S.dVg‖ := by rw [h7]
      _ ≤ ∫ z in S.Ω, ‖(lam z : ℂ) * epsOpP S chart (cplx ψ_δ) z‖ ∂S.dVg :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ z in B_δ, ‖(lam z : ℂ) * epsOpP S chart (cplx ψ_δ) z‖ ∂S.dVg := hrhs_B
      _ ≤ ∫ z in B_δ, (M_P * A_psi * ρ_δ⁻¹ ^ 2) ∂S.dVg := by
          refine MeasureTheory.setIntegral_mono_on hnorm_rhs_int hconst_int_B
            Metric.isOpen_ball.measurableSet fun z hzB => ?_
          have hz_V : z ∈ V := hW_sub_V (chart.V_sub_W (hB_sub_V hzB))
          have hz_Ω : z ∈ S.Ω := hB_sub_Ω hzB
          have hlam_1 : ‖(lam z : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact hlam_bnd z ⟨hz_V, hz_Ω⟩
          have hP_z : ‖epsOpP S chart (cplx ψ_δ) z‖ ≤ M_P * A_psi * ρ_δ⁻¹ ^ 2 := by
            simpa [mul_assoc] using hP_bnd z (hB_sub_V hzB)
          rw [norm_mul]
          calc ‖(lam z : ℂ)‖ * ‖epsOpP S chart (cplx ψ_δ) z‖
              ≤ 1 * (M_P * A_psi * ρ_δ⁻¹ ^ 2) :=
                mul_le_mul hlam_1 hP_z (norm_nonneg _) zero_le_one
            _ = M_P * A_psi * ρ_δ⁻¹ ^ 2 := one_mul _
      _ = S.dVg.real B_δ * (M_P * A_psi * ρ_δ⁻¹ ^ 2) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ = M_P * A_psi * ρ_δ⁻¹ ^ 2 * S.dVg.real B_δ := mul_comm _ _
  have hB_half_meas : MeasurableSet B_half := Metric.isOpen_ball.measurableSet
  have hB_half_vol : MeasureTheory.volume B_half < ⊤ := MeasureTheory.measure_ball_lt_top
  have hdVg_half := (dVg_real_ball_bounds S chart hκ_minus_pos hκ_plus_pos hκ_bounds
    hB_half_meas hB_half_sub_V hB_half_vol).1
  have hB_meas : MeasurableSet B_δ := Metric.isOpen_ball.measurableSet
  have hB_vol : MeasureTheory.volume B_δ < ⊤ := MeasureTheory.measure_ball_lt_top
  have hdVg_full := (dVg_real_ball_bounds S chart hκ_minus_pos hκ_plus_pos hκ_bounds
    hB_meas hB_sub_V hB_vol).2
  have hvol_Bhalf :
      MeasureTheory.volume.real B_half =
        MeasureTheory.volume.real (Metric.ball (0 : Cn n) (1 / 2)) * ρ_δ ^ (2 * n) := by
    dsimp only [B_half]
    rw [Catlin.Standard.Calculus.LebesgueBalls.cn_volumeReal_ball_of_pos z_δ (half_pos hρ_pos),
      Catlin.Standard.Calculus.LebesgueBalls.cn_volumeReal_ball_of_pos (0 : Cn n) (by norm_num),
      div_pow, div_pow]
    ring
  have hvol_B :
      MeasureTheory.volume.real B_δ =
        MeasureTheory.volume.real (Metric.ball (0 : Cn n) 1) * ρ_δ ^ (2 * n) := by
    dsimp only [B_δ]
    rw [Catlin.Standard.Calculus.LebesgueBalls.cn_volumeReal_ball_of_pos z_δ hρ_pos,
      Catlin.Standard.Calculus.LebesgueBalls.cn_volumeReal_ball_of_pos (0 : Cn n) one_pos,
      one_pow, mul_one]
  calc c * δ ^ (-(2 * ε)) * κ_minus * MeasureTheory.volume.real (Metric.ball (0 : Cn n) (1 / 2)) *
          ρ_δ ^ (2 * n)
      = c * δ ^ (-(2 * ε)) * (κ_minus * MeasureTheory.volume.real B_half) := by
          rw [hvol_Bhalf]; ring
    _ ≤ c * δ ^ (-(2 * ε)) * S.dVg.real B_half :=
          mul_le_mul_of_nonneg_left hdVg_half (mul_nonneg hc.le (Real.rpow_nonneg hδ_pos.le _))
    _ ≤ (∫ z in S.Ω, (ψ_δ z : ℂ) * τ z ∂S.dVg).re := h_low_chain
    _ ≤ M_P * A_psi * ρ_δ⁻¹ ^ 2 * S.dVg.real B_δ := h_upp_chain
    _ ≤ M_P * A_psi * ρ_δ⁻¹ ^ 2 * (κ_plus * MeasureTheory.volume.real B_δ) :=
          mul_le_mul_of_nonneg_left hdVg_full
            (mul_nonneg (mul_nonneg hM_P_nonneg hA_psi_nonneg) (sq_nonneg _))
    _ = M_P * A_psi * ρ_δ⁻¹ ^ 2 * κ_plus * MeasureTheory.volume.real (Metric.ball (0 : Cn n) 1) *
          ρ_δ ^ (2 * n) := by
          rw [hvol_B]; ring

/-- [pde:prop:W5-eps-le-1] Existence of real `C^2(V ∩ Ω)` weights bounded by `1` in absolute value on `V ∩ Ω` with `H_q(λ_δ)(z, f) ≥ c δ^{-2ε} |f|_g^2` on the boundary strip `V ∩ S_δ` for all `δ ∈ (0, δ_1)` forces `ε ≤ 1`. -/
theorem epsLeOne {n : ℕ} (S : Setting n) {z₀ : Cn n} (hz₀ : z₀ ∈ frontier S.Ω)
    {V : Set (Cn n)} (hV_open : IsOpen V) (hz₀_V : z₀ ∈ V)
    {p q : ℕ} (hp : p ≤ n) (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {c ε δ₁ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ₁ : 0 < δ₁)
    (hlam : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁, ∃ lam : Cn n → ℝ,
      ContDiffOn ℝ 2 lam (V ∩ S.Ω) ∧
      (∀ z ∈ V ∩ S.Ω, |lam z| ≤ 1) ∧
      (∀ z ∈ V ∩ S.strip δ, ∀ f : FormFiber n p q,
        c * δ ^ (-(2 * ε)) * S.fiberNormSq z f ≤ S.Hq lam z f)) :
    ε ≤ 1 := by
  have _ : 0 < ε := hε
  -- Step 1: Fix an admissible chart (W, V_*, Φ, L) at z₀ with W ⊆ V, ρ_* > 0 with
  -- closedBall z₀ (2 * ρ_*) ⊆ V_*, gradient bound G ≥ 1, and volume density bounds κ_g^- ≤ κ_g ≤ κ_g^+.
  have step1 : ∃ (chart : BoundaryChart S z₀) (ρ_star G κ_minus κ_plus : ℝ),
      chart.W ⊆ V ∧ 0 < ρ_star ∧ Metric.closedBall z₀ (2 * ρ_star) ⊆ chart.V ∧
      1 ≤ G ∧ (∀ z ∈ Metric.closedBall z₀ (2 * ρ_star), ‖fderiv ℝ S.r z‖ ≤ G) ∧
      0 < κ_minus ∧ 0 < κ_plus ∧
      ∀ z ∈ closure chart.V, κ_minus ≤ S.kappa z ∧ S.kappa z ≤ κ_plus := by
    obtain ⟨chart, hW_sub⟩ := existsBoundaryChart S hz₀ hV_open hz₀_V
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp chart.isOpen_V z₀ chart.z₀_mem_V
    let ρ_star : ℝ := R / 4
    have hρ_star_pos : 0 < ρ_star := by positivity
    have hclB_sub_V : Metric.closedBall z₀ (2 * ρ_star) ⊆ chart.V := by
      intro z hz
      apply hR_sub
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hz
      dsimp only [ρ_star] at hz
      linarith
    have hfd_cont : Continuous (fun z : Cn n => ‖fderiv ℝ S.r z‖) :=
      (S.isDef.smooth.continuous_fderiv (by simp)).norm
    have hcomp_cb : IsCompact (Metric.closedBall z₀ (2 * ρ_star)) :=
      isCompact_closedBall z₀ (2 * ρ_star)
    have hne_cb : (Metric.closedBall z₀ (2 * ρ_star)).Nonempty :=
      ⟨z₀, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨z_g, _, hz_g_max⟩ := hcomp_cb.exists_isMaxOn hne_cb hfd_cont.continuousOn
    let G : ℝ := max 1 ‖fderiv ℝ S.r z_g‖
    have hG_ge : 1 ≤ G := le_max_left _ _
    have hr_grad : ∀ z ∈ Metric.closedBall z₀ (2 * ρ_star), ‖fderiv ℝ S.r z‖ ≤ G := by
      intro z hz
      exact (hz_g_max hz).trans (le_max_right _ _)
    have hne_clV : (closure chart.V).Nonempty := ⟨z₀, subset_closure chart.z₀_mem_V⟩
    have hcκ : ContinuousOn S.kappa (closure chart.V) :=
      S.contDiffOn_kappa.continuousOn.mono (chart.clV_sub_W.trans chart.W_sub)
    obtain ⟨z_min, hz_min, hmin⟩ := chart.compact_clV.exists_isMinOn hne_clV hcκ
    obtain ⟨z_max, hz_max, hmax⟩ := chart.compact_clV.exists_isMaxOn hne_clV hcκ
    have hκ_min_pos : 0 < S.kappa z_min := S.kappa_pos (chart.W_sub (chart.clV_sub_W hz_min))
    have hκ_max_pos : 0 < S.kappa z_max := S.kappa_pos (chart.W_sub (chart.clV_sub_W hz_max))
    exact ⟨chart, ρ_star, G, S.kappa z_min, S.kappa z_max, hW_sub, hρ_star_pos, hclB_sub_V,
      hG_ge, hr_grad, hκ_min_pos, hκ_max_pos, fun z hz => ⟨hmin hz, hmax hz⟩⟩
  obtain ⟨chart, ρ_star, G, κ_minus, κ_plus, hW_sub_V, hρ_star_pos, hclB_sub_V, hG_ge_one,
    hr_grad_le, hκ_minus_pos, hκ_plus_pos, hκ_bounds⟩ := step1
  -- Step 2: Write Φ(z₀) = (x₀, 0); find δ₃ > 0 so that for δ ∈ (0, δ₃), (x₀, -δ/2) ∈ Φ(W),
  -- z_δ := Φ⁻¹(x₀, -δ/2) ∈ ball z₀ ρ_*, and r(z_δ) = -δ/2.
  let x₀ : TangentialSpace (2 * n - 1) := (chart.Φ z₀).1
  have step2 : ∃ δ₃ : ℝ, 0 < δ₃ ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) δ₃,
        (x₀, -(δ / 2)) ∈ chart.Φ '' chart.W ∧
        chart.Φinv (x₀, -(δ / 2)) ∈ Metric.ball z₀ ρ_star ∧
        S.r (chart.Φinv (x₀, -(δ / 2))) = -(δ / 2) := by
    let γ : ℝ → ChartSpace n := fun δ => (x₀, -(δ / 2))
    have hγ_cont : Continuous γ :=
      Continuous.prodMk continuous_const ((continuous_id.div_const 2).neg)
    have hγ0 : γ 0 = chart.Φ z₀ := by
      ext
      · rfl
      · simp [γ, chart.snd_Φ_z₀]
    have hΦz₀_img : chart.Φ z₀ ∈ chart.Φ '' chart.W := ⟨z₀, chart.z₀_mem_W, rfl⟩
    have hU₁ : γ ⁻¹' (chart.Φ '' chart.W) ∈ nhds (0 : ℝ) := by
      refine (chart.isOpen_image.preimage hγ_cont).mem_nhds ?_
      change γ 0 ∈ chart.Φ '' chart.W
      rw [hγ0]
      exact hΦz₀_img
    have hcontAt : ContinuousAt (fun δ : ℝ => chart.Φinv (γ δ)) 0 := by
      have hΦinv_at : ContinuousAt chart.Φinv (γ 0) := by
        rw [hγ0]
        exact chart.smooth_Φinv.continuousOn.continuousAt (chart.isOpen_image.mem_nhds hΦz₀_img)
      exact hΦinv_at.comp hγ_cont.continuousAt
    have hval0 : chart.Φinv (γ 0) = z₀ := by
      rw [hγ0, chart.left_inv z₀ chart.z₀_mem_W]
    have hU₂ : (fun δ : ℝ => chart.Φinv (γ δ)) ⁻¹' Metric.ball z₀ ρ_star ∈ nhds (0 : ℝ) := by
      apply hcontAt.preimage_mem_nhds
      rw [hval0]
      exact Metric.ball_mem_nhds z₀ hρ_star_pos
    obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
    refine ⟨δ₃, hδ₃_pos, fun δ hδ => ?_⟩
    have hmem : δ ∈ Metric.ball (0 : ℝ) δ₃ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
      exact hδ.2
    have h12 := hδ₃_sub hmem
    refine ⟨h12.1, h12.2, chart.r_Φinv h12.1⟩
  obtain ⟨δ₃, hδ₃_pos, hstep2⟩ := step2
  -- Step 3: δ₂ := (1/2) * min(δ₁, δ₃, 4 * G * ρ_*, 1), ρ_δ := δ / (4 * G) ≤ min(ρ_*, 1),
  -- B_δ := ball z_δ ρ_δ ⊆ ball z₀ (2 * ρ_*) ⊆ V_* and B_δ ⊆ S_δ ∩ V_*.
  let δ₂ : ℝ := (1 / 2 : ℝ) * min δ₁ (min δ₃ (min (4 * G * ρ_star) 1))
  have hδ₂_pos : 0 < δ₂ := by
    have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one hG_ge_one
    have hm1 : 0 < min (4 * G * ρ_star) 1 := lt_min (by positivity) zero_lt_one
    have hm2 : 0 < min δ₃ (min (4 * G * ρ_star) 1) := lt_min hδ₃_pos hm1
    have hm3 : 0 < min δ₁ (min δ₃ (min (4 * G * ρ_star) 1)) := lt_min hδ₁ hm2
    positivity
  have step3 : ∀ δ ∈ Set.Ioc (0 : ℝ) δ₂,
      let z_δ := chart.Φinv (x₀, -(δ / 2))
      let ρ_δ := δ / (4 * G)
      δ ∈ Set.Ioo (0 : ℝ) δ₁ ∧ δ ∈ Set.Ioo (0 : ℝ) δ₃ ∧
      0 < ρ_δ ∧ ρ_δ ≤ ρ_star ∧ ρ_δ ≤ 1 ∧
      Metric.ball z_δ ρ_δ ⊆ Metric.ball z₀ (2 * ρ_star) ∧
      Metric.ball z_δ ρ_δ ⊆ S.strip δ ∩ chart.V := by
    intro δ hδ z_δ ρ_δ
    have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one hG_ge_one
    have hδ_pos : 0 < δ := hδ.1
    have hδ_le_δ₂ : δ ≤ δ₂ := hδ.2
    have hδ_lt_δ₁ : δ < δ₁ := by
      have : δ₂ ≤ (1 / 2 : ℝ) * δ₁ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      linarith
    have hδ_lt_δ₃ : δ < δ₃ := by
      have : δ₂ ≤ (1 / 2 : ℝ) * δ₃ :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
      linarith
    have hδ_le_4Gρ : δ ≤ 2 * G * ρ_star := by
      have : δ₂ ≤ (1 / 2 : ℝ) * (4 * G * ρ_star) :=
        mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
      linarith
    have hδ_le_half : δ ≤ 1 / 2 := by
      have : δ₂ ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
      linarith
    have hρ_pos : 0 < ρ_δ := div_pos hδ_pos (by positivity)
    have hρ_le_ρstar : ρ_δ ≤ ρ_star := by
      dsimp only [ρ_δ]
      rw [div_le_iff₀ (by positivity : 0 < 4 * G)]
      nlinarith
    have hρ_le_one : ρ_δ ≤ 1 := by
      dsimp only [ρ_δ]
      rw [div_le_one (by positivity : 0 < 4 * G)]
      linarith
    obtain ⟨_, hz_δ_ball, hr_zδ⟩ := hstep2 δ ⟨hδ_pos, hδ_lt_δ₃⟩
    have hB_sub : Metric.ball z_δ ρ_δ ⊆ Metric.ball z₀ (2 * ρ_star) := by
      intro z hz
      rw [Metric.mem_ball] at hz hz_δ_ball ⊢
      linarith [dist_triangle z z_δ z₀]
    have hB_sub_V : Metric.ball z_δ ρ_δ ⊆ chart.V := fun z hz =>
      hclB_sub_V (Metric.ball_subset_closedBall (hB_sub hz))
    have hB_sub_strip : Metric.ball z_δ ρ_δ ⊆ S.strip δ := by
      intro z hz
      have hz_cb : z ∈ Metric.closedBall z₀ (2 * ρ_star) :=
        Metric.ball_subset_closedBall (hB_sub hz)
      have hzδ_cb : z_δ ∈ Metric.closedBall z₀ (2 * ρ_star) := by
        rw [Metric.mem_closedBall]
        rw [Metric.mem_ball] at hz_δ_ball
        linarith
      have hmvt : |S.r z - S.r z_δ| ≤ G * ‖z - z_δ‖ :=
        Catlin.Standard.Calculus.MeanValue.abs_sub_le_of_norm_fderiv_closedBall
          (fun w _ => S.isDef.smooth.differentiable (by simp) w)
          (fun w hw => hr_grad_le w hw) hz_cb hzδ_cb
      have hdist_lt : ‖z - z_δ‖ < ρ_δ := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hz
      have hG_dist : G * ‖z - z_δ‖ < δ / 4 := by
        calc G * ‖z - z_δ‖ < G * ρ_δ := mul_lt_mul_of_pos_left hdist_lt hG_pos
          _ = δ / 4 := by dsimp only [ρ_δ]; field_simp [hG_pos.ne']
      have habs : |S.r z - -(δ / 2)| < δ / 4 := by
        rw [← hr_zδ]
        exact lt_of_le_of_lt hmvt hG_dist
      rw [abs_lt] at habs
      rw [S.mem_strip_iff]
      constructor <;> linarith
    exact ⟨⟨hδ_pos, hδ_lt_δ₁⟩, ⟨hδ_pos, hδ_lt_δ₃⟩, hρ_pos, hρ_le_ρstar, hρ_le_one,
      hB_sub, fun z hz => ⟨hB_sub_strip hz, hB_sub_V hz⟩⟩
  -- Step 4: On V_* ∩ S_δ, τ_δ := ∑ j, (λ_δ)_{j j̄} satisfies c δ^{-2ε} ≤ τ_δ.re (and τ_δ.im = 0).
  have step4 : ∀ δ ∈ Set.Ioc (0 : ℝ) δ₂, ∀ lam : Cn n → ℝ,
      ContDiffOn ℝ 2 lam (V ∩ S.Ω) →
      (∀ z ∈ V ∩ S.strip δ, ∀ f : FormFiber n p q,
        c * δ ^ (-(2 * ε)) * S.fiberNormSq z f ≤ S.Hq lam z f) →
      ∀ z ∈ chart.V ∩ S.strip δ,
        let τ := ∑ j : Fin n, leviMatrixInFrame lam chart.L z j j
        c * δ ^ (-(2 * ε)) ≤ τ.re ∧ τ = (τ.re : ℂ) := by
    intro δ hδ lam hlam_cd hlam_pos z ⟨hz_chartV, hz_strip⟩
    have hzW : z ∈ chart.W := chart.V_sub_W hz_chartV
    have hzV : z ∈ V := hW_sub_V hzW
    have hzΩ : z ∈ S.Ω := S.strip_subset_Ω δ hz_strip
    have hzNhd : z ∈ S.Nhd := chart.W_sub hzW
    have hL_chart : IsOrthonormalAt (S.G z) (fun j => chart.L j z) :=
      chart.adapted.orthonormal z hzW
    have hL_can : IsOrthonormalAt (S.G z) (canonicalFrame (S.G z)) :=
      isOrthonormalAt_canonicalFrame (S.posDef_G z hzNhd)
    have hlam_at : ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ z ∈ U₀ ∧ ContDiffOn ℝ 2 lam U₀ :=
      ⟨V ∩ S.Ω, hV_open.inter S.isOpen_Ω, ⟨hzV, hzΩ⟩, hlam_cd⟩
    have hHq_ge : ∀ f : FormFiber n p q,
        c * δ ^ (-(2 * ε)) * fiberMetricNormSq (S.G z) f ≤
          Hq lam (fun j => chart.L j z) z f := by
      intro f
      have h1 := hlam_pos z ⟨hzV, hz_strip⟩ f
      have h2 := Hq_eq_of_isOrthonormalAt hp hq_pos hq_le hL_chart hL_can hlam_at f
      dsimp only [Setting.Hq, HqMetric] at h1
      rwa [h2] at h1
    have heig := HqEigen hp hq_pos hq_le hL_chart hlam_at
    set Λ : Matrix (Fin n) (Fin n) ℂ := leviMatrixAt lam (fun j => chart.L j z) z
    have h_le_q : c * δ ^ (-(2 * ε)) ≤ sumSmallestEig Λ q :=
      (heig.2.2.1.1 (c * δ ^ (-(2 * ε)))).mp hHq_ge
    have hq_nonneg : 0 ≤ sumSmallestEig Λ q :=
      le_trans (mul_nonneg hc.le (Real.rpow_nonneg hδ.1.le _)) h_le_q
    have hdiv_ge_one : (1 : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
      have hq_pos_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hq_pos)
      exact (one_le_div hq_pos_real).mpr (Nat.cast_le.mpr hq_le)
    have h_q_le_n : sumSmallestEig Λ q ≤ sumSmallestEig Λ n :=
      (le_mul_of_one_le_left hq_nonneg hdiv_ge_one).trans heig.2.2.2.2
    have hτ_eq : (∑ j : Fin n, leviMatrixInFrame lam chart.L z j j) = (sumSmallestEig Λ n : ℂ) :=
      heig.2.2.2.1
    have hre : (∑ j : Fin n, leviMatrixInFrame lam chart.L z j j).re = sumSmallestEig Λ n := by
      rw [hτ_eq, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact h_le_q.trans h_q_le_n
    · rw [hre, hτ_eq]
  -- Steps 5-10: Use private helper lemmas epsLeOne_step8, epsLeOne_step9, epsLeOne_step10.
  obtain ⟨_, _, _, M_P, hM_P_nonneg, _, hstep8_bound⟩ := epsLeOne_step8 S chart
  obtain ⟨A_psi, hA_psi_nonneg, hstep9⟩ := epsLeOne_step9 n
  have step10 : ∀ δ ∈ Set.Ioc (0 : ℝ) δ₂,
      let ρ_δ := δ / (4 * G)
      c * δ ^ (-(2 * ε)) * κ_minus * MeasureTheory.volume.real (Metric.ball (0 : Cn n) (1 / 2)) *
          ρ_δ ^ (2 * n) ≤
        M_P * A_psi * ρ_δ⁻¹ ^ 2 * κ_plus * MeasureTheory.volume.real (Metric.ball (0 : Cn n) 1) *
          ρ_δ ^ (2 * n) := by
    intro δ hδ
    let z_δ : Cn n := chart.Φinv (x₀, -(δ / 2))
    let ρ_δ : ℝ := δ / (4 * G)
    obtain ⟨hδ_Ioo1, _, hρ_pos, _, hρ_le_one, _, hB_sub_stripV⟩ := step3 δ hδ
    obtain ⟨lam, hlam_cd, hlam_bnd, hlam_Hq⟩ := hlam δ hδ_Ioo1
    obtain ⟨ψ_δ, hψδ_cd, hψδ_supp, hψδ_sub, hψδ_01, hψδ_one, hψδ_der⟩ :=
      hstep9 z_δ ρ_δ hρ_pos hρ_le_one
    exact epsLeOne_step10 S chart hW_sub_V hc hκ_minus_pos hκ_plus_pos hκ_bounds
      hM_P_nonneg hA_psi_nonneg hstep8_bound hδ.1 hρ_pos hB_sub_stripV
      lam hlam_cd hlam_bnd (fun z hz => step4 δ hδ lam hlam_cd hlam_Hq z hz)
      ψ_δ hψδ_cd hψδ_supp hψδ_sub hψδ_01 hψδ_one hψδ_der
  -- Step 11: Deduce δ^{2 - 2ε} ≤ C_♯ for all δ ∈ (0, δ₂], forcing ε ≤ 1.
  have step11 : ∃ C_sharp : ℝ, 0 ≤ C_sharp ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ₂, δ ^ (2 - 2 * ε) ≤ C_sharp := by
    let C_sharp : ℝ :=
      16 * G ^ 2 * (2 : ℝ) ^ (2 * n) * M_P * A_psi * κ_plus / (c * κ_minus)
    have hC_nn : 0 ≤ C_sharp := by positivity
    refine ⟨C_sharp, hC_nn, fun δ hδ => ?_⟩
    have h10 := step10 δ hδ
    dsimp only at h10
    have hδ_pos : 0 < δ := hδ.1
    have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one hG_ge_one
    have hρ_pos : 0 < δ / (4 * G) := div_pos hδ_pos (by positivity)
    have hvol_half :
        MeasureTheory.volume.real (Metric.ball (0 : Cn n) (1 / 2)) =
          Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol n * (1 / 2 : ℝ) ^ (2 * n) :=
      Catlin.Standard.Calculus.LebesgueBalls.cn_volumeReal_ball_of_pos (0 : Cn n) (by norm_num)
    have hvol_one :
        MeasureTheory.volume.real (Metric.ball (0 : Cn n) 1) =
          Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol n * (1 : ℝ) ^ (2 * n) :=
      Catlin.Standard.Calculus.LebesgueBalls.cn_volumeReal_ball_of_pos (0 : Cn n) one_pos
    rw [hvol_half, hvol_one, one_pow, mul_one] at h10
    have hω_pos : 0 < Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol n :=
      Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol_pos n
    have hρ_pow_pos : 0 < (δ / (4 * G)) ^ (2 * n) := pow_pos hρ_pos (2 * n)
    have h10' : c * δ ^ (-(2 * ε)) * κ_minus * (1 / 2 : ℝ) ^ (2 * n) ≤
        M_P * A_psi * (δ / (4 * G))⁻¹ ^ 2 * κ_plus := by
      have hfactor_pos :
          0 < Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol n * (δ / (4 * G)) ^ (2 * n) :=
        mul_pos hω_pos hρ_pow_pos
      refine le_of_mul_le_mul_right ?_ hfactor_pos
      calc (c * δ ^ (-(2 * ε)) * κ_minus * (1 / 2 : ℝ) ^ (2 * n)) *
              (Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol n * (δ / (4 * G)) ^ (2 * n))
          = c * δ ^ (-(2 * ε)) * κ_minus *
              (Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol n * (1 / 2 : ℝ) ^ (2 * n)) *
              (δ / (4 * G)) ^ (2 * n) := by ring
        _ ≤ M_P * A_psi * (δ / (4 * G))⁻¹ ^ 2 * κ_plus *
              Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol n * (δ / (4 * G)) ^ (2 * n) := h10
        _ = (M_P * A_psi * (δ / (4 * G))⁻¹ ^ 2 * κ_plus) *
              (Catlin.Standard.Calculus.LebesgueBalls.cnUnitBallVol n * (δ / (4 * G)) ^ (2 * n)) := by
            ring
    have hinv_sq : (δ / (4 * G))⁻¹ ^ 2 = 16 * G ^ 2 * (δ ^ 2)⁻¹ := by
      field_simp [hδ_pos.ne', hG_pos.ne']
      ring
    rw [hinv_sq] at h10'
    have hrpow_mul : δ ^ (2 : ℝ) * δ ^ (-(2 * ε)) = δ ^ (2 - 2 * ε) := by
      rw [← Real.rpow_add hδ_pos]
      ring_nf
    have hδ_sq_pos : 0 < δ ^ (2 : ℝ) := Real.rpow_pos_of_pos hδ_pos 2
    have hδ_sq_eq : δ ^ (2 : ℝ) = δ ^ 2 := Real.rpow_two δ
    have hden_pos : 0 < c * κ_minus * (1 / 2 : ℝ) ^ (2 * n) := by positivity
    have hmul : δ ^ (2 - 2 * ε) * (c * κ_minus * (1 / 2 : ℝ) ^ (2 * n)) ≤
        M_P * A_psi * (16 * G ^ 2) * κ_plus := by
      calc δ ^ (2 - 2 * ε) * (c * κ_minus * (1 / 2 : ℝ) ^ (2 * n))
          = δ ^ (2 : ℝ) * (c * δ ^ (-(2 * ε)) * κ_minus * (1 / 2 : ℝ) ^ (2 * n)) := by
              rw [← hrpow_mul]; ring
        _ ≤ δ ^ (2 : ℝ) * (M_P * A_psi * (16 * G ^ 2 * (δ ^ 2)⁻¹) * κ_plus) :=
            mul_le_mul_of_nonneg_left h10' hδ_sq_pos.le
        _ = M_P * A_psi * (16 * G ^ 2) * κ_plus := by
            rw [hδ_sq_eq]
            field_simp [hδ_pos.ne']
    have hdiv : δ ^ (2 - 2 * ε) ≤
        (M_P * A_psi * (16 * G ^ 2) * κ_plus) / (c * κ_minus * (1 / 2 : ℝ) ^ (2 * n)) :=
      (le_div_iff₀ hden_pos).mpr hmul
    refine hdiv.trans_eq ?_
    dsimp only [C_sharp]
    have hpow2 : (1 / 2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ (2 * n))⁻¹ := by rw [one_div, inv_pow]
    rw [hpow2]
    field_simp [hc.ne', hκ_minus_pos.ne']
  obtain ⟨C_sharp, hC_sharp_nonneg, hbound_pow⟩ := step11
  by_contra hlt
  have hε_gt : 1 < ε := lt_of_not_ge hlt
  let α_exp : ℝ := 2 * ε - 2
  have hα_pos : 0 < α_exp := by dsimp only [α_exp]; linarith
  let M_val : ℝ := C_sharp + 1
  have hM_pos : 0 < M_val := by dsimp only [M_val]; linarith
  let δ : ℝ := min δ₂ (M_val ^ (-(α_exp⁻¹)))
  have hM_pow_pos : 0 < M_val ^ (-(α_exp⁻¹)) := Real.rpow_pos_of_pos hM_pos _
  have hδ_pos : 0 < δ := lt_min hδ₂_pos hM_pow_pos
  have hδ_le_δ₂ : δ ≤ δ₂ := min_le_left _ _
  have hδ_le_M : δ ≤ M_val ^ (-(α_exp⁻¹)) := min_le_right _ _
  have h_upper : δ ^ (2 - 2 * ε) ≤ C_sharp := hbound_pow δ ⟨hδ_pos, hδ_le_δ₂⟩
  have h_exp_eq : 2 - 2 * ε = -α_exp := by dsimp only [α_exp]; ring
  have h_lower : M_val ≤ δ ^ (2 - 2 * ε) := by
    rw [h_exp_eq]
    have hle : (M_val ^ (-(α_exp⁻¹))) ^ (-α_exp) ≤ δ ^ (-α_exp) :=
      Real.rpow_le_rpow_of_nonpos hδ_pos hδ_le_M (by linarith)
    have hpow_eq : (M_val ^ (-(α_exp⁻¹))) ^ (-α_exp) = M_val := by
      rw [← Real.rpow_mul hM_pos.le]
      have hprod : -(α_exp⁻¹) * -α_exp = 1 := by field_simp [hα_pos.ne']
      rw [hprod, Real.rpow_one]
    rwa [hpow_eq] at hle
  dsimp only [M_val] at h_lower
  linarith

end Catlin.C87
