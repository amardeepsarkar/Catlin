import Catlin.Standard.DbarTheory.W9Elliptic
import Catlin.C83.W9a.Setting

/-!
# Catlin.Cited.W9Elliptic

Foundational result `found:W9-elliptic` (Chapter W9 Foundations, `blueprint/src/chapters/W9_foundations.tex:128`):
interior elliptic regularity for the first-order elliptic system `∂̄ ⊕ ϑ_g` on open subsets
`U ⊆ ℂⁿ` with smooth positive-definite Hermitian metric `g` and smooth positive volume density `κ`.

Proved completely without `sorry` or custom `axiom` from `Catlin.Standard.DbarTheory.W9Elliptic`
(via local Euclidean Gårding estimates, Friedrichs mollifiers, higher-order `H^k` regularity, and
Fourier–Sobolev embedding into `C^∞`), together with:
* Euclidean and degree-zero (`s = 0`) specializations (`w9Elliptic_euclid`, `w9Elliptic_degZero`);
* Scalar / `(0, 0)`-form and holomorphic regularity adapters tailored to `c83:aux:W9-holo-h`
  (`Catlin/C83/W9b/HoloH.lean`): `w9Elliptic_scalar`, `w9Elliptic_scalar_dir`,
  `w9Elliptic_scalar_of_memLp`, `w9Elliptic_holo_of_weak_zero`; and
* `Catlin.C83.W9.Setting` and `∂̄`-Neumann solution adapters tailored to `c83:aux:W9-W`
  (`Catlin/C83/W9b/DbarNeumannSolution.lean`): `isL2LocForm_of_memL2Form`,
  `isWeakDbarOn_of_setting`, `isWeakVarthetaOn_of_setting`,
  `vartheta_eq_formalAdjointCoord_of_mem_open`, `w9Elliptic_of_setting`, `w9Elliptic_of_dbarNeumann`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder Topology Real BigOperators
open MeasureTheory Filter Catlin Catlin.Standard.Holomorphic
open Catlin.Standard.DbarTheory.W9Elliptic

namespace Catlin.Cited

/-! ## 1. Core `found:W9-elliptic` theorem -/

/-- [found:W9-elliptic] Interior elliptic regularity for `∂̄ ⊕ ϑ_g`:
let `U ⊆ ℂⁿ` be open, `G` a smooth (`C^∞`) Hermitian matrix on `U` that is positive definite at
every point of `U`, and `κ : ℂⁿ → ℝ` a smooth (`C^∞`) strictly positive density on `U`.
If `v ∈ L²_{(p,s),loc}(U)` (`IsL2LocForm U v`) satisfies `∂̄ v = f` (`IsWeakDbarOn U v f`) and
`ϑ_g v = h` (`IsWeakVarthetaOn U G κ v h`) distributionally on `U`, with `f ∈ C^∞(U)` and
`h ∈ C^∞(U)`, then `v` agrees almost everywhere on `U` with a `C^∞(U)` form `v'` satisfying
`dbarCoord v' = f` and `formalAdjointCoord G κ v' = h` pointwise everywhere on `U`.

References: M. E. Taylor, *Partial Differential Equations I*, Ch. 5; G. B. Folland and J. J. Kohn,
*The Neumann Problem for the Cauchy–Riemann Complex*, Appendix. -/
theorem w9Elliptic {n p s : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {v : PQForm n p s} {f : PQForm n p (s + 1)} {h : PQForm n p (s - 1)}
    (hv : IsL2LocForm U v) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (hw_db : IsWeakDbarOn U v f) (hw_vt : IsWeakVarthetaOn U G κ v h) :
    ∃ v' : PQForm n p s, (∀ᵐ z ∂(volume.restrict U), v' z = v z) ∧
      ContDiffOn ℝ ∞ v' U ∧
      (∀ z ∈ U, dbarCoord v' z = f z ∧ formalAdjointCoord G κ v' z = h z) :=
  ellipticInterior hU hG hG_pos hκ hκ_pos hv hf hh hw_db hw_vt

/-! ## 2. Euclidean and degree-zero (`s = 0`) specializations -/

/-- Euclidean (`G = 1`, `κ = 1`) specialization of `w9Elliptic`: pointwise conclusion gives
`dbarCoord v' z = f z` and `vartheta0 v' z = h z` on `U`. -/
theorem w9Elliptic_euclid {n p s : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {v : PQForm n p s} {f : PQForm n p (s + 1)} {h : PQForm n p (s - 1)}
    (hv : IsL2LocForm U v) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (hw_db : IsWeakDbarOn U v f)
    (hw_vt : IsWeakVarthetaOn U (fun _ => 1) (fun _ => 1) v h) :
    ∃ v' : PQForm n p s, (∀ᵐ z ∂(volume.restrict U), v' z = v z) ∧
      ContDiffOn ℝ ∞ v' U ∧
      (∀ z ∈ U, dbarCoord v' z = f z ∧ vartheta0 v' z = h z) := by
  have hG : ∀ j k : Fin n,
      ContDiffOn ℝ ∞ (fun _ : Cn n => (1 : Matrix (Fin n) (Fin n) ℂ) j k) U :=
    fun _ _ => contDiffOn_const
  have hG_pos : ∀ z ∈ U, (1 : Matrix (Fin n) (Fin n) ℂ).PosDef := fun _ _ => Matrix.PosDef.one
  obtain ⟨v', hae, hcd, hpt⟩ :=
    w9Elliptic hU hG hG_pos contDiffOn_const (fun _ _ => zero_lt_one) hv hf hh hw_db hw_vt
  refine ⟨v', hae, hcd, fun z hz => ?_⟩
  refine ⟨(hpt z hz).1, ?_⟩
  have hfa := (hpt z hz).2
  have h_eq : formalAdjointCoord (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (fun _ => (1 : ℝ)) v' z =
      vartheta0 v' z := by
    have htilde : (fun w : Cn n => ((1 : ℝ) : ℂ) •
        Catlin.Standard.DbarTheory.W9Elliptic.metricSharp (1 : Matrix (Fin n) (Fin n) ℂ) (v' w)) = v' := by
      funext w
      change ((1 : ℝ) : ℂ) •
          Catlin.Standard.Algebra.exteriorMap ((1 : Matrix (Fin n) (Fin n) ℂ)⁻¹.transpose)
            ((1 : Matrix (Fin n) (Fin n) ℂ)⁻¹) (v' w) = v' w
      rw [inv_one, Matrix.transpose_one, Catlin.Standard.Algebra.exteriorMap_one,
        Complex.ofReal_one, one_smul]
    unfold formalAdjointCoord Catlin.Standard.DbarTheory.W9Elliptic.metricFlat
    dsimp only
    rw [htilde, Matrix.transpose_one, Catlin.Standard.Algebra.exteriorMap_one,
      Complex.ofReal_one, inv_one, one_smul]
    rfl
  rwa [h_eq] at hfa

/-- Degree `s = 0` specialization of `w9Elliptic`: on `(p, 0)`-forms the distributional adjoint
condition `ϑ_g v = 0` holds vacuously (`dbarCoordPred (q := 0) ϕ = 0`), so no `IsWeakVarthetaOn`
hypothesis is needed. -/
theorem w9Elliptic_degZero {n p : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {v : PQForm n p 0} {f : PQForm n p 1}
    (hv : IsL2LocForm U v) (hf : ContDiffOn ℝ ∞ f U) (hw_db : IsWeakDbarOn U v f) :
    ∃ v' : PQForm n p 0, (∀ᵐ z ∂(volume.restrict U), v' z = v z) ∧
      ContDiffOn ℝ ∞ v' U ∧
      (∀ z ∈ U, dbarCoord v' z = f z) := by
  have hw_vt : IsWeakVarthetaOn U G κ v (0 : PQForm n p (0 - 1)) := by
    intro ϕ _ _ _
    simp [dbarCoordPred_zero_deg]
  obtain ⟨v', hae, hcd, hpt⟩ := w9Elliptic hU hG hG_pos hκ hκ_pos hv hf contDiffOn_const hw_db hw_vt
  exact ⟨v', hae, hcd, fun z hz => (hpt z hz).1⟩

/-! ## 3. Scalar `(0, 0)`-form and holomorphic adapters for `c83:aux:W9-holo-h` (`W9b/HoloH.lean`) -/

private def scalarForm {n : ℕ} (u : Cn n → ℂ) : PQForm n 0 0 :=
  fun z => FormFiber.ofCoeff fun _ _ => u z

private lemma aesm_scalarForm {n : ℕ} {U : Set (Cn n)} {u : Cn n → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict U)) :
    AEStronglyMeasurable (scalarForm u) (volume.restrict U) := by
  let e00 : FormFiber n 0 0 := FormFiber.ofCoeff fun _ _ => 1
  have heq : scalarForm u = fun z => u z • e00 := by
    funext z
    apply FormFiber.ext
    intro I J
    simp [scalarForm, e00]
  rw [heq]
  exact (continuous_id.smul continuous_const).comp_aestronglyMeasurable hu

private lemma norm_sq_scalarForm {n : ℕ} (u : Cn n → ℂ) (z : Cn n) :
    ‖scalarForm u z‖ ^ 2 = ‖u z‖ ^ 2 := by
  rw [FormFiber.norm_sq_eq]
  simp [scalarForm]

private lemma integrableOn_scalarForm_iff {n : ℕ} {K : Set (Cn n)} {u : Cn n → ℂ} :
    IntegrableOn (fun z => ‖scalarForm u z‖ ^ 2) K volume ↔
      IntegrableOn (fun z => ‖u z‖ ^ 2) K volume := by
  simp only [norm_sq_scalarForm]

private lemma singleton_multiIdx_eq {n : ℕ} (J : MultiIdx n 1) :
    ∃ k : Fin n, J = ⟨{k}, Finset.card_singleton k⟩ := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp J.2
  exact ⟨k, Subtype.ext hk⟩

private lemma wedgeSign_singleton_self {n : ℕ} (k : Fin n) :
    wedgeSign ({k} : Finset (Fin n)) k = 1 := by
  rw [← wedgeSign_erase_self ({k} : Finset (Fin n)) k, Finset.erase_singleton, wedgeSign_empty]

/-- Scalar `s = 0` interior elliptic regularity (`MultiIdx n 1` weak `∂̄` formulation), tailored
to `c83:aux:W9-holo-h` (`Catlin/C83/W9b/HoloH.lean`):
if `u ∈ L²_loc(U; ℂ)` solves `∂̄ u = β` distributionally on `U` with `β ∈ C^∞(U, Λ^{0,1})`, then
`u` agrees a.e. on `U` with `u' ∈ C^∞(U; ℂ)` satisfying `dzbar k u' z = β_{∅,{k}}(z)` everywhere
on `U`. -/
theorem w9Elliptic_scalar {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {u : Cn n → ℂ} {β : PQForm n 0 1}
    (hu_meas : AEStronglyMeasurable u (volume.restrict U))
    (hu_loc : ∀ K : Set (Cn n), IsCompact K → K ⊆ U → IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hβ : ContDiffOn ℝ ∞ β U)
    (hw_db : ∀ (J : MultiIdx n 1) (ψ : Cn n → ℂ),
      IsTestFnOn U ψ →
        (∫ z in U, PQForm.coeff β default J z * ψ z) =
          -(∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * ∫ z in U, u z * dzbar k.1 ψ z)) :
    ∃ u' : Cn n → ℂ, (∀ᵐ z ∂(volume.restrict U), u' z = u z) ∧
      ContDiffOn ℝ ∞ u' U ∧
      (∀ z ∈ U, ∀ k : Fin n,
        dzbar k u' z = PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z) := by
  have hv : IsL2LocForm U (scalarForm u) :=
    ⟨aesm_scalarForm hu_meas, fun K hK hKU => integrableOn_scalarForm_iff.mpr (hu_loc K hK hKU)⟩
  have hw : IsWeakDbarOn U (scalarForm u) β := by
    intro I J ψ hψ
    have hI : I = default := Subsingleton.elim I default
    subst hI
    rw [hw_db J ψ hψ, koszulSign_zero, one_mul]
    congr 1
  obtain ⟨v', hae, hv'_cd, hv'_pt⟩ :=
    w9Elliptic_degZero (G := fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (κ := fun _ => (1 : ℝ))
      hU (fun _ _ => contDiffOn_const) (fun _ _ => Matrix.PosDef.one)
      contDiffOn_const (fun _ _ => zero_lt_one) hv hβ hw
  let u' : Cn n → ℂ := fun z => PQForm.coeff v' default default z
  refine ⟨u', ?_, ?_, fun z hz k => ?_⟩
  · filter_upwards [hae] with z hz
    dsimp only [u']
    change FormFiber.coeff (v' z) default default = u z
    rw [hz]
    rfl
  · exact (PQForm.contDiffOn_iff_coeff v' U).mp hv'_cd default default
  · let Jk : MultiIdx n 1 := ⟨{k}, Finset.card_singleton k⟩
    have hpt := congrArg (fun f : FormFiber n 0 1 => FormFiber.coeff f default Jk) (hv'_pt z hz)
    change PQForm.coeff (dbarCoord v') default Jk z = PQForm.coeff β default Jk z at hpt
    rw [dbarCoord_coeff] at hpt
    have hattach : Jk.1.attach = {⟨k, Finset.mem_singleton_self k⟩} := by
      ext ⟨x, hx⟩
      simp [Jk] at hx ⊢
      exact hx
    rw [hattach, Finset.sum_singleton, koszulSign_zero, one_mul] at hpt
    have hws : wedgeSign Jk.1 k = 1 := wedgeSign_singleton_self k
    have heq_u' : PQForm.coeff v' default (MultiIdx.erase Jk k (Finset.mem_singleton_self k)) = u' := by
      funext w
      have her : MultiIdx.erase Jk k (Finset.mem_singleton_self k) = default :=
        Subsingleton.elim _ default
      rw [her]
    rw [hws, one_mul, heq_u'] at hpt
    exact hpt

/-- Directional weak `∂̄` variant of `w9Elliptic_scalar`: takes componentwise equations
`∫_U β_{∅,{k}} ψ = -∫_U u ∂̄_k ψ` for each `k : Fin n`. -/
theorem w9Elliptic_scalar_dir {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {u : Cn n → ℂ} {β : PQForm n 0 1}
    (hu_meas : AEStronglyMeasurable u (volume.restrict U))
    (hu_loc : ∀ K : Set (Cn n), IsCompact K → K ⊆ U → IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hβ : ContDiffOn ℝ ∞ β U)
    (hw_db : ∀ (k : Fin n) (ψ : Cn n → ℂ),
      IsTestFnOn U ψ →
        (∫ z in U, PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z * ψ z) =
          -(∫ z in U, u z * dzbar k ψ z)) :
    ∃ u' : Cn n → ℂ, (∀ᵐ z ∂(volume.restrict U), u' z = u z) ∧
      ContDiffOn ℝ ∞ u' U ∧
      (∀ z ∈ U, ∀ k : Fin n,
        dzbar k u' z = PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z) := by
  refine w9Elliptic_scalar hU hu_meas hu_loc hβ fun J ψ hψ => ?_
  obtain ⟨k, rfl⟩ := singleton_multiIdx_eq J
  have hattach : (⟨{k}, Finset.card_singleton k⟩ : MultiIdx n 1).1.attach =
      {⟨k, Finset.mem_singleton_self k⟩} := by
    ext ⟨x, hx⟩
    simp at hx ⊢
    exact hx
  rw [hattach, Finset.sum_singleton, wedgeSign_singleton_self, one_mul]
  exact hw_db k ψ hψ

/-- Global `L²(U)` specialization of `w9Elliptic_scalar_dir` from `MemLp u 2 (volume.restrict U)`. -/
theorem w9Elliptic_scalar_of_memLp {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {u : Cn n → ℂ} {β : PQForm n 0 1}
    (hu : MemLp u 2 (volume.restrict U))
    (hβ : ContDiffOn ℝ ∞ β U)
    (hw_db : ∀ (k : Fin n) (ψ : Cn n → ℂ),
      IsTestFnOn U ψ →
        (∫ z in U, PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z * ψ z) =
          -(∫ z in U, u z * dzbar k ψ z)) :
    ∃ u' : Cn n → ℂ, (∀ᵐ z ∂(volume.restrict U), u' z = u z) ∧
      ContDiffOn ℝ ∞ u' U ∧
      (∀ z ∈ U, ∀ k : Fin n,
        dzbar k u' z = PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z) := by
  have hu_loc : ∀ K : Set (Cn n), IsCompact K → K ⊆ U →
      IntegrableOn (fun z => ‖u z‖ ^ 2) K volume := by
    intro K _ hKU
    have hsq : Integrable (fun z => ‖u z‖ * ‖u z‖) (volume.restrict U) := hu.norm.integrable_mul hu.norm
    have hsq' : IntegrableOn (fun z => ‖u z‖ ^ 2) U volume := by
      refine hsq.congr (Eventually.of_forall fun z => ?_)
      simp [sq]
    exact hsq'.mono_set hKU
  exact w9Elliptic_scalar_dir hU hu.aestronglyMeasurable hu_loc hβ hw_db

/-- Weyl's lemma (`∂̄ u = 0` distributionally on open `U ⊆ ℂⁿ` implies `u` agrees a.e. on `U`
with a holomorphic function `u' : ℂⁿ → ℂ`). -/
theorem w9Elliptic_holo_of_weak_zero {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {u : Cn n → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict U))
    (hu_loc : ∀ K : Set (Cn n), IsCompact K → K ⊆ U → IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hw_db : ∀ (k : Fin n) (ψ : Cn n → ℂ),
      IsTestFnOn U ψ → (∫ z in U, u z * dzbar k ψ z) = 0) :
    ∃ u' : Cn n → ℂ, (∀ᵐ z ∂(volume.restrict U), u' z = u z) ∧
      ContDiffOn ℝ ∞ u' U ∧ DifferentiableOn ℂ u' U := by
  have hw0 : ∀ (k : Fin n) (ψ : Cn n → ℂ), IsTestFnOn U ψ →
      (∫ z in U, PQForm.coeff (0 : PQForm n 0 1) default ⟨{k}, Finset.card_singleton k⟩ z * ψ z) =
        -(∫ z in U, u z * dzbar k ψ z) := by
    intro k ψ hψ
    simp [hw_db k ψ hψ]
  obtain ⟨u', hae, hcd, hdz⟩ :=
    w9Elliptic_scalar_dir hU hu_meas hu_loc contDiffOn_const hw0
  have hhol : DifferentiableOn ℂ u' U := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rw [differentiableAt_complex_iff_dzbar_eq_zero]
    exact ⟨(hcd.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz),
      fun k => by simpa using hdz z hz k⟩
  exact ⟨u', hae, hcd, hhol⟩

/-! ## 4. Adapters for `Catlin.C83.W9.Setting` and `c83:aux:W9-W` (`W9b/DbarNeumannSolution.lean`) -/

section W9SettingAdapters

open Catlin.C83.W9

private lemma aemeasurable_ofReal_kappa {n : ℕ} (S : Setting n)
    {K : Set (Cn n)} (hK_meas : MeasurableSet K) (hKU : K ⊆ S.Ω) :
    AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict K) :=
  (ENNReal.continuous_ofReal.continuousOn.comp
    (S.contDiffOn_kappa.continuousOn.mono (hKU.trans S.sub_Nhd))
    fun _ _ => Set.mem_univ _).aemeasurable hK_meas

private lemma volume_ac_dVg {n : ℕ} (S : Setting n) :
    volume.restrict S.Ω ≪ S.dVg.restrict S.Ω := by
  rw [Setting.dVg, restrict_withDensity S.isOpen_Ω.measurableSet]
  refine withDensity_absolutelyContinuous' (aemeasurable_ofReal_kappa S S.isOpen_Ω.measurableSet Set.Subset.rfl) ?_
  filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  exact (ENNReal.ofReal_pos.mpr (S.kappa_pos (S.sub_Nhd hz))).ne'

private lemma dVg_ac_volume {n : ℕ} (S : Setting n) :
    S.dVg.restrict S.Ω ≪ volume.restrict S.Ω := by
  rw [Setting.dVg, restrict_withDensity S.isOpen_Ω.measurableSet]
  exact withDensity_absolutelyContinuous _ _

private lemma exists_pos_lower_bound_kappa_fiberNormSq {n p q : ℕ} (S : Setting n)
    {K : Set (Cn n)} (hK : IsCompact K) (hKU : K ⊆ S.Ω) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ z ∈ K, ∀ f : FormFiber n p q, α₀ * ‖f‖ ^ 2 ≤ S.kappa z * S.fiberNormSq z f := by
  by_cases hsub : Subsingleton (FormFiber n p q)
  · refine ⟨1, zero_lt_one, fun _ _ f => ?_⟩
    have hf0 : f = 0 := Subsingleton.elim f 0
    subst hf0
    simp [Setting.fiberNormSq]
  · have hnt : Nontrivial (FormFiber n p q) := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hKe : K = ∅
    · subst hKe
      exact ⟨1, zero_lt_one, fun _ hz => False.elim hz⟩
    · obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hKe
      obtain ⟨f₀, hf₀⟩ := exists_ne (0 : FormFiber n p q)
      let f₁ : FormFiber n p q := (‖f₀‖⁻¹ : ℝ) • f₀
      have hf₁ : f₁ ∈ Metric.sphere (0 : FormFiber n p q) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf₀)]
      let P := K ×ˢ Metric.sphere (0 : FormFiber n p q) 1
      have hPc : IsCompact P := hK.prod (isCompact_sphere _ _)
      have hPne : P.Nonempty := ⟨(z₀, f₁), hz₀, hf₁⟩
      let φ : Cn n × FormFiber n p q → ℝ :=
        fun x => S.kappa x.1 * C87.fiberMetricNormSq (S.G x.1) x.2
      have hφ_cd : ContDiffOn ℝ ∞ φ (S.Nhd ×ˢ Set.univ) := by
        have hκ1 : ContDiffOn ℝ ∞ (fun x : Cn n × FormFiber n p q => S.kappa x.1) (S.Nhd ×ˢ Set.univ) :=
          S.contDiffOn_kappa.comp contDiffOn_fst (fun _ hx => hx.1)
        have hfn : ContDiffOn ℝ ∞
            (fun x : Cn n × FormFiber n p q =>
              Catlin.Standard.Algebra.exteriorNormSq (S.G x.1) x.2) (S.Nhd ×ˢ Set.univ) :=
          Catlin.Standard.Algebra.contDiffOn_exteriorNormSq
            (fun j k => (S.smooth_G j k).comp contDiffOn_fst (fun _ hx => hx.1))
            (fun x hx => S.posDef_G x.1 hx.1) contDiffOn_snd
        exact hκ1.mul hfn
      have hφ_cont : ContinuousOn φ P :=
        hφ_cd.continuousOn.mono (Set.prod_mono (hKU.trans S.sub_Nhd) (Set.subset_univ _))
      obtain ⟨⟨zmin, fmin⟩, hmem, hmin⟩ := hPc.exists_isMinOn hPne hφ_cont
      have hGz : (S.G zmin).PosDef := S.posDef_G zmin (S.sub_Nhd (hKU hmem.1))
      have hfmin_ne : fmin ≠ 0 := by
        have hn : ‖fmin‖ = 1 := mem_sphere_zero_iff_norm.mp hmem.2
        intro h0
        simp [h0] at hn
      have hfn_pos : 0 < C87.fiberMetricNormSq (S.G zmin) fmin :=
        lt_of_le_of_ne (C87.fiberMetricNormSq_nonneg hGz fmin)
          (Ne.symm (mt (C87.fiberMetricNormSq_eq_zero_iff hGz fmin).mp hfmin_ne))
      have hpos : 0 < φ (zmin, fmin) :=
        mul_pos (S.kappa_pos (S.sub_Nhd (hKU hmem.1))) hfn_pos
      refine ⟨φ (zmin, fmin), hpos, fun z hz f => ?_⟩
      by_cases hf0' : f = 0
      · subst hf0'
        simp [Setting.fiberNormSq]
      · have hfn_pos' : 0 < ‖f‖ := norm_pos_iff.mpr hf0'
        let u : FormFiber n p q := (‖f‖⁻¹ : ℝ) • f
        have hu_mem : u ∈ Metric.sphere (0 : FormFiber n p q) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hfn_pos'.le), inv_mul_cancel₀ hfn_pos'.ne']
        have hle : φ (zmin, fmin) ≤ φ (z, u) := hmin (Set.mk_mem_prod hz hu_mem)
        have hscale : C87.fiberMetricNormSq (S.G z) u = (‖f‖⁻¹) ^ 2 * C87.fiberMetricNormSq (S.G z) f := by
          change (C87.fiberMetricInner (S.G z) ((‖f‖⁻¹ : ℝ) • f) ((‖f‖⁻¹ : ℝ) • f)).re = _
          rw [← Complex.coe_smul (‖f‖⁻¹ : ℝ) f,
            C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right, Complex.conj_ofReal]
          have hreal : ((‖f‖⁻¹ : ℝ) : ℂ) * (((‖f‖⁻¹ : ℝ) : ℂ) *
              C87.fiberMetricInner (S.G z) f f) =
              ((((‖f‖⁻¹) ^ 2 : ℝ) : ℂ) * C87.fiberMetricInner (S.G z) f f) := by
            push_cast; ring
          rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rfl
        have hle' : φ (zmin, fmin) ≤ (‖f‖⁻¹) ^ 2 * (S.kappa z * S.fiberNormSq z f) := by
          calc φ (zmin, fmin) ≤ φ (z, u) := hle
            _ = S.kappa z * ((‖f‖⁻¹) ^ 2 * C87.fiberMetricNormSq (S.G z) f) := by
                dsimp only [φ]; rw [hscale]
            _ = (‖f‖⁻¹) ^ 2 * (S.kappa z * S.fiberNormSq z f) := by
                unfold Setting.fiberNormSq; ring
        have hmul := mul_le_mul_of_nonneg_right hle' (sq_nonneg ‖f‖)
        calc φ (zmin, fmin) * ‖f‖ ^ 2
            ≤ ((‖f‖⁻¹) ^ 2 * (S.kappa z * S.fiberNormSq z f)) * ‖f‖ ^ 2 := hmul
          _ = S.kappa z * S.fiberNormSq z f := by
              rw [mul_assoc, mul_comm (S.kappa z * S.fiberNormSq z f), ← mul_assoc,
                inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hfn_pos'.ne'), one_mul]

/-- Any `MemL2Form S v` form is locally Euclidean `L²` on `S.Ω` (`IsL2LocForm S.Ω v`). -/
theorem isL2LocForm_of_memL2Form {n p q : ℕ} (S : Setting n) {v : PQForm n p q}
    (hv : MemL2Form S v) : IsL2LocForm S.Ω v := by
  have hv_meas : AEStronglyMeasurable v (volume.restrict S.Ω) :=
    hv.1.mono_ac (volume_ac_dVg S)
  refine ⟨hv_meas, fun K hK hKU => ?_⟩
  have hK_dVg : IntegrableOn (fun z => S.fiberNormSq z (v z)) K S.dVg := hv.2.mono_set hKU
  have hK_dens : Integrable (fun z => S.fiberNormSq z (v z))
      ((volume.restrict K).withDensity fun z => ENNReal.ofReal (S.kappa z)) := by
    rw [IntegrableOn, Setting.dVg, restrict_withDensity hK.measurableSet] at hK_dVg
    exact hK_dVg
  have hρ_ae := aemeasurable_ofReal_kappa S hK.measurableSet hKU
  have hρ_top : ∀ᵐ z ∂(volume.restrict K), ENNReal.ofReal (S.kappa z) < (⊤ : ENNReal) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hρ_ae hρ_top] at hK_dens
  have hK_mul : Integrable (fun z => S.kappa z * S.fiberNormSq z (v z)) (volume.restrict K) := by
    refine hK_dens.congr ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [smul_eq_mul, ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd (hKU hz))).le]
  obtain ⟨α₀, hα₀, hbd⟩ := exists_pos_lower_bound_kappa_fiberNormSq (p := p) (q := q) S hK hKU
  have hnorm_meas : AEStronglyMeasurable (fun z => ‖v z‖ ^ 2) (volume.restrict K) :=
    (hv_meas.mono_measure (Measure.restrict_mono hKU le_rfl)).norm.pow 2
  refine (hK_mul.const_mul α₀⁻¹).mono' hnorm_meas ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have hnn : 0 ≤ ‖v z‖ ^ 2 := sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have hle := hbd z hz (v z)
  calc ‖v z‖ ^ 2 = α₀⁻¹ * (α₀ * ‖v z‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hα₀.ne', one_mul]
    _ ≤ α₀⁻¹ * (S.kappa z * S.fiberNormSq z (v z)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα₀.le)

/-- `Setting.IsWeakDbar` implies `DbarTheory.W9Elliptic.IsWeakDbarOn S.Ω` (`rfl` on test functions and
Lebesgue measure). -/
theorem isWeakDbarOn_of_setting {n p q : ℕ} (S : Setting n) {v : PQForm n p q}
    {f : PQForm n p (q + 1)} (hw : IsWeakDbar S v f) :
    IsWeakDbarOn S.Ω v f :=
  hw.2.2

/-- `Setting.IsWeakVartheta` implies `DbarTheory.W9Elliptic.IsWeakVarthetaOn S.Ω S.G S.kappa`. -/
theorem isWeakVarthetaOn_of_setting {n p q : ℕ} (S : Setting n) {v : PQForm n p q}
    {h : PQForm n p (q - 1)} (hw : IsWeakVartheta S v h) :
    IsWeakVarthetaOn S.Ω S.G S.kappa v h := by
  intro ϕ hϕ hϕc hϕΩ
  have heq := hw ϕ hϕ hϕc hϕΩ
  have hρ_ae := aemeasurable_ofReal_kappa S S.isOpen_Ω.measurableSet Set.Subset.rfl
  have hρ_top : ∀ᵐ z ∂(volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) < (⊤ : ENNReal) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hLHS : S.l2Inner (S.dbarPred ϕ) v =
      ∫ z in S.Ω, Catlin.Standard.Algebra.exteriorInner (S.G z) (dbarCoordPred ϕ z) (v z) *
        (S.kappa z : ℂ) := by
    unfold Setting.l2Inner Setting.fiberInner
    rw [Setting.dVg, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρ_ae hρ_top _
      S.isOpen_Ω.measurableSet]
    refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    have hdb : S.dbarPred ϕ z = dbarCoordPred ϕ z := by
      apply FormFiber.ext
      intro I J
      simp only [FormFiber.coeff, Setting.dbarPred, dbarCoordPred, PQForm.ofCoeff]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dzbarLim_eq_of_mem_open S.isOpen_Ω _ _ hz]
    rw [hdb, ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le, Complex.real_smul, mul_comm]
    rfl
  have hRHS : S.l2Inner ϕ h =
      ∫ z in S.Ω, Catlin.Standard.Algebra.exteriorInner (S.G z) (ϕ z) (h z) *
        (S.kappa z : ℂ) := by
    unfold Setting.l2Inner Setting.fiberInner
    rw [Setting.dVg, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρ_ae hρ_top _
      S.isOpen_Ω.measurableSet]
    refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    rw [ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le, Complex.real_smul, mul_comm]
    rfl
  rw [← hLHS, ← hRHS]
  exact heq

/-- Pointwise on `S.Ω`, `S.vartheta u z` equals `formalAdjointCoord S.G S.kappa u z`. -/
theorem vartheta_eq_formalAdjointCoord_of_mem_open {n p q : ℕ} (S : Setting n)
    (u : PQForm n p q) {z : Cn n} (hz : z ∈ S.Ω) :
    S.vartheta u z = formalAdjointCoord S.G S.kappa u z := by
  unfold Setting.vartheta formalAdjointCoord
  congr 2
  apply FormFiber.ext
  intro I K
  simp only [FormFiber.coeff_ofCoeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dzLim_eq_of_mem_open S.isOpen_Ω k _ hz]
  rfl

/-- `Catlin.C83.W9.Setting` wrapper for `w9Elliptic` tailored to `c83:aux:W9-W`
(`Catlin/C83/W9b/DbarNeumannSolution.lean`):
given `1 ≤ q`, `v : PQForm n p (q - 1)`, `F ∈ C^∞(Ω)` with `IsWeakDbarPred S v F` and
`IsWeakVartheta S v 0`, there exists `v' ∈ C^∞(Ω)` agreeing with `v` a.e. wrt `S.dVg` on `S.Ω`
such that `S.dbarPred v' z = F z` and `S.vartheta v' z = 0` for all `z ∈ S.Ω`. -/
theorem w9Elliptic_of_setting {n p q : ℕ} (S : Setting n) (hq_pos : 1 ≤ q)
    {v : PQForm n p (q - 1)} {F : PQForm n p q}
    (hdb : IsWeakDbarPred S v F) (hvt : IsWeakVartheta S v 0)
    (hF : ContDiffOn ℝ ∞ F S.Ω) :
    ∃ v' : PQForm n p (q - 1),
      (v' =ᵐ[S.dVg.restrict S.Ω] v) ∧
      ContDiffOn ℝ ∞ v' S.Ω ∧
      ∀ z ∈ S.Ω, S.dbarPred v' z = F z ∧ S.vartheta v' z = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
  have hdb' : IsWeakDbar S v F := (isWeakDbarPred_succ S v F).mp hdb
  have hv_loc : IsL2LocForm S.Ω v := isL2LocForm_of_memL2Form S hdb'.1
  have hw_db : IsWeakDbarOn S.Ω v F := isWeakDbarOn_of_setting S hdb'
  have hw_vt : IsWeakVarthetaOn S.Ω S.G S.kappa v 0 := isWeakVarthetaOn_of_setting S hvt
  have hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => S.G z j k) S.Ω :=
    fun j k => (S.smooth_G j k).mono S.sub_Nhd
  have hG_pos : ∀ z ∈ S.Ω, (S.G z).PosDef := fun z hz => S.posDef_G z (S.sub_Nhd hz)
  have hκ : ContDiffOn ℝ ∞ S.kappa S.Ω := S.contDiffOn_kappa.mono S.sub_Nhd
  have hκ_pos : ∀ z ∈ S.Ω, 0 < S.kappa z := fun z hz => S.kappa_pos (S.sub_Nhd hz)
  obtain ⟨v', hae, hcd, hpt⟩ :=
    w9Elliptic S.isOpen_Ω hG hG_pos hκ hκ_pos hv_loc hF contDiffOn_const hw_db hw_vt
  refine ⟨v', ?_, hcd, fun z hz => ?_⟩
  · exact (dVg_ac_volume S).ae_eq hae
  · refine ⟨?_, ?_⟩
    · rw [Setting.dbarPred_succ, S.dbar_eq_dbarCoord_of_mem_open v' hz]
      exact (hpt z hz).1
    · rw [vartheta_eq_formalAdjointCoord_of_mem_open S v' hz]
      exact (hpt z hz).2

/-- Direct interior-regularity conclusion adapter for `Catlin.C83.W9.dbarNeumannSolution`
(`Catlin/C83/W9b/DbarNeumannSolution.lean` lines 393–399): upgrades `v₀ = S.dbarStar W` to a
`C^∞(S.Ω)` representative `v` satisfying all five conclusions (`=ᵐ`, `IsDbarStar`, variational
identity, `ContDiffOn ℝ ∞`, and pointwise `S.dbarPred v z = F z ∧ S.vartheta v z = 0`). -/
theorem w9Elliptic_of_dbarNeumann {n p q : ℕ} (S : Setting n) (hq_pos : 1 ≤ q)
    {W : PQForm n p q} {F : PQForm n p q}
    (hW_star : W ∈ DomDbarStar S p q)
    (hvar : ∀ ϕ ∈ DomQ S p q, S.l2Inner (S.dbarStar W) (S.dbarStar ϕ) = S.l2Inner F ϕ)
    (hdb : IsWeakDbarPred S (S.dbarStar W) F)
    (hvt : IsWeakVartheta S (S.dbarStar W) 0)
    (hF : ContDiffOn ℝ ∞ F S.Ω) :
    ∃ v : PQForm n p (q - 1),
      (v =ᵐ[S.dVg.restrict S.Ω] S.dbarStar W) ∧
      IsDbarStar S W v ∧
      (∀ ϕ ∈ DomQ S p q, S.l2Inner v (S.dbarStar ϕ) = S.l2Inner F ϕ) ∧
      ContDiffOn ℝ ∞ v S.Ω ∧
      ∀ z ∈ S.Ω, S.dbarPred v z = F z ∧ S.vartheta v z = 0 := by
  obtain ⟨v, hae, hcd, hpt⟩ := w9Elliptic_of_setting S hq_pos hdb hvt hF
  have hstar_W : IsDbarStar S W (S.dbarStar W) := Setting.dbarStar_spec hW_star
  have hv_mem : MemL2Form S v := by
    have hv₀ : MemL2Form S (S.dbarStar W) := hdb.1
    refine ⟨hv₀.1.congr hae.symm, hv₀.2.congr ?_⟩
    filter_upwards [hae] with z hz
    rw [hz]
  have hl2_left : ∀ u : PQForm n p (q - 1), S.l2Inner v u = S.l2Inner (S.dbarStar W) u := by
    intro u
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  have hl2_right : ∀ u : PQForm n p (q - 1), S.l2Inner u v = S.l2Inner u (S.dbarStar W) := by
    intro u
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  have hstar_v : IsDbarStar S W v := by
    have hstar_W' := hstar_W.2.2
    simp only [hq_pos, ↓reduceIte] at hstar_W'
    refine ⟨hstar_W.1, hstar_W.2.1, ?_⟩
    simp only [hq_pos, ↓reduceIte]
    exact ⟨hv_mem, fun u g hug => by rw [hl2_right u]; exact hstar_W'.2 u g hug⟩
  exact ⟨v, hae, hstar_v, fun ϕ hϕ => by rw [hl2_left (S.dbarStar ϕ)]; exact hvar ϕ hϕ, hcd, hpt⟩

end W9SettingAdapters

end Catlin.Cited
