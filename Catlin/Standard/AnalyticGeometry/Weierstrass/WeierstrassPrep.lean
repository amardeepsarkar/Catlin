import Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
import Catlin.Standard.Holomorphic.RiemannExtension
import Catlin.Standard.Holomorphic.AnalyticZeroSets

/-!
# Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep

Convergent Weierstrass Preparation Theorem in `HoloGerm (n + 1)` over `HoloGerm n`.

Supporting infrastructure for `pf-p10-weierstrass-prep` and `WeierstrassDiv`.

## Main declarations

* `lastCoord`, `joinLast`, `embedHoloGerm`, `lastVarGerm`, `polyToHoloGerm`, `comapCLEHoloGerm`.
* `IsRegularInLast`, `IsDistinguishedPoly`.
* `exists_linear_equiv_regularInLast`, `exists_polydisc_nonzero_sphere_of_isRegularInLast`,
  `logDeriv_weighted_circleIntegral_eq_sum_roots`.
* `weierstrass_preparation_of_regular`, `weierstrass_preparation_natDegree_eq`.
* `weierstrass_preparation` (target of `pf-p10-weierstrass-prep`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial Real
open Catlin Catlin.C87.W6 Catlin.Standard.Holomorphic
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries

namespace Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep

/-! ### Core definitions -/

/-- Projection `ℂ^{n+1} →L[ℂ] ℂ` onto the last coordinate `z_n`. -/
noncomputable def lastCoord (n : ℕ) : Cn (n + 1) →L[ℂ] ℂ :=
  EuclideanSpace.proj (𝕜 := ℂ) (Fin.last n)

/-- Concatenate `z' ∈ ℂⁿ` and `w ∈ ℂ` into `(z', w) ∈ ℂ^{n+1}`. -/
noncomputable def joinLast {n : ℕ} (z' : Cn n) (w : ℂ) : Cn (n + 1) :=
  Cn.mk (Fin.snoc (fun i => z' i) w)

private theorem tendsto_splitLeft_zero (n : ℕ) :
    Filter.Tendsto (splitLeft n 1) (𝓝 (0 : Cn (n + 1))) (𝓝 (0 : Cn n)) := by
  simpa using (splitLeft n 1).continuous.continuousAt (x := (0 : Cn (n + 1))) |>.tendsto

private theorem repFn_add_eventuallyEq {n : ℕ} (g₁ g₂ : HoloGerm n) :
    (g₁ + g₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g₁.repFn z + g₂.repFn z := by
  rw [← Filter.Germ.coe_eq]
  rw [(g₁ + g₂).coe_repFn]
  change g₁.1 + g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem repFn_mul_eventuallyEq {n : ℕ} (g₁ g₂ : HoloGerm n) :
    (g₁ * g₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g₁.repFn z * g₂.repFn z := by
  rw [← Filter.Germ.coe_eq]
  rw [(g₁ * g₂).coe_repFn]
  change g₁.1 * g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem repFn_const_eventuallyEq {n : ℕ} (c : ℂ) :
    ((algebraMap ℂ (HoloGerm n) c).repFn) =ᶠ[𝓝 (0 : Cn n)] fun _ => c := by
  rw [← Filter.Germ.coe_eq]
  exact (algebraMap ℂ (HoloGerm n) c).coe_repFn

/-- Canonical `ℂ`-algebra embedding `O_n →ₐ[ℂ] O_{n+1}` pulling back along `splitLeft n 1`. -/
noncomputable def embedHoloGerm (n : ℕ) : HoloGerm n →ₐ[ℂ] HoloGerm (n + 1) where
  toFun g := HoloGerm.ofHoloOn (fun z => g.repFn (splitLeft n 1 z))
    (g.isOpen_repDom.preimage (splitLeft n 1).continuous)
    (by simpa [map_zero] using g.zero_mem_repDom)
    (g.differentiableOn_repFn.comp (splitLeft n 1).differentiable.differentiableOn (fun _ hz => hz))
  map_one' := by
    ext1
    change (↑(fun z : Cn (n + 1) => (1 : HoloGerm n).repFn (splitLeft n 1 z)) :
        Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) = ↑(fun _ : Cn (n + 1) => (1 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_splitLeft_zero n).eventually (repFn_const_eventuallyEq (n := n) 1)
  map_mul' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn (n + 1) => (g₁ * g₂).repFn (splitLeft n 1 z)) :
        Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) =
      ↑(fun z : Cn (n + 1) => g₁.repFn (splitLeft n 1 z)) *
        ↑(fun z : Cn (n + 1) => g₂.repFn (splitLeft n 1 z))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_splitLeft_zero n).eventually (repFn_mul_eventuallyEq g₁ g₂)
  map_zero' := by
    ext1
    change (↑(fun z : Cn (n + 1) => (0 : HoloGerm n).repFn (splitLeft n 1 z)) :
        Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) = ↑(fun _ : Cn (n + 1) => (0 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_splitLeft_zero n).eventually (repFn_const_eventuallyEq (n := n) 0)
  map_add' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn (n + 1) => (g₁ + g₂).repFn (splitLeft n 1 z)) :
        Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) =
      ↑(fun z : Cn (n + 1) => g₁.repFn (splitLeft n 1 z)) +
        ↑(fun z : Cn (n + 1) => g₂.repFn (splitLeft n 1 z))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_splitLeft_zero n).eventually (repFn_add_eventuallyEq g₁ g₂)
  commutes' c := by
    ext1
    change (↑(fun z : Cn (n + 1) => (algebraMap ℂ (HoloGerm n) c).repFn (splitLeft n 1 z)) :
        Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) = ↑(fun _ : Cn (n + 1) => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_splitLeft_zero n).eventually (repFn_const_eventuallyEq (n := n) c)

/-- The last coordinate germ `z_n ∈ O_{n+1}`. -/
noncomputable def lastVarGerm (n : ℕ) : HoloGerm (n + 1) :=
  HoloGerm.ofLinear (lastCoord n).toLinearMap

/-- Canonical evaluation `O_n[z_n] →ₐ[ℂ] O_{n+1}` sending `X ↦ z_n`. -/
noncomputable def polyToHoloGerm (n : ℕ) : Polynomial (HoloGerm n) →ₐ[ℂ] HoloGerm (n + 1) :=
  Polynomial.eval₂AlgHom (embedHoloGerm n) (lastVarGerm n) (fun _ => mul_comm _ _)

private theorem tendsto_cle_zero {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) :
    Filter.Tendsto A (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
  simpa using A.continuous.continuousAt (x := (0 : Cn n)) |>.tendsto

private noncomputable def comapCLEHoloGermFun {n : ℕ} (A : Cn n ≃L[ℂ] Cn n)
    (g : HoloGerm n) : HoloGerm n :=
  HoloGerm.ofHoloOn (fun z => g.repFn (A z))
    (g.isOpen_repDom.preimage A.continuous)
    (by simpa [map_zero] using g.zero_mem_repDom)
    (g.differentiableOn_repFn.comp A.differentiable.differentiableOn (fun _ hz => hz))

private theorem comapCLEHoloGermFun_comp {n : ℕ} (A B : Cn n ≃L[ℂ] Cn n)
    (hBA : ∀ z, B (A z) = z) (g : HoloGerm n) :
    comapCLEHoloGermFun A (comapCLEHoloGermFun B g) = g := by
  ext1
  rw [← g.coe_repFn]
  change (↑(fun z => (comapCLEHoloGermFun B g).repFn (A z)) :
      Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑g.repFn
  rw [Filter.Germ.coe_eq]
  have hB_ev : (comapCLEHoloGermFun B g).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g.repFn (B z) :=
    HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
  refine ((tendsto_cle_zero A).eventually hB_ev).mono fun z hz => ?_
  dsimp only at hz
  rwa [hBA z] at hz

/-- Pullback `ℂ`-algebra automorphism of `O_n` induced by a continuous linear automorphism `A` of `ℂⁿ`. -/
noncomputable def comapCLEHoloGerm {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) : HoloGerm n ≃ₐ[ℂ] HoloGerm n where
  toFun := comapCLEHoloGermFun A
  invFun := comapCLEHoloGermFun A.symm
  left_inv := comapCLEHoloGermFun_comp A.symm A (fun z => A.apply_symm_apply z)
  right_inv := comapCLEHoloGermFun_comp A A.symm (fun z => A.symm_apply_apply z)
  map_mul' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn n => (g₁ * g₂).repFn (A z)) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun z : Cn n => g₁.repFn (A z)) * ↑(fun z : Cn n => g₂.repFn (A z))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_cle_zero A).eventually (repFn_mul_eventuallyEq g₁ g₂)
  map_add' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn n => (g₁ + g₂).repFn (A z)) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun z : Cn n => g₁.repFn (A z)) + ↑(fun z : Cn n => g₂.repFn (A z))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_cle_zero A).eventually (repFn_add_eventuallyEq g₁ g₂)
  commutes' c := by
    ext1
    change (↑(fun z : Cn n => (algebraMap ℂ (HoloGerm n) c).repFn (A z)) :
        Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(fun _ : Cn n => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_cle_zero A).eventually (repFn_const_eventuallyEq (n := n) c)

/-- `f ∈ O_{n+1}` is regular of finite order `s` in the last coordinate `z_n` (`f(0, w)` vanishes
to exact order `s` at `w = 0`). -/
def IsRegularInLast {n : ℕ} (f : HoloGerm (n + 1)) (s : ℕ) : Prop :=
  (∀ j < s, iteratedDeriv j (fun w : ℂ => f.repFn (joinLast 0 w)) 0 = 0) ∧
  iteratedDeriv s (fun w : ℂ => f.repFn (joinLast 0 w)) 0 ≠ 0

/-- `W ∈ O_n[X]` is a distinguished Weierstrass polynomial: monic with all lower coefficients in
`maxIdeal n`. -/
def IsDistinguishedPoly {n : ℕ} (W : Polynomial (HoloGerm n)) : Prop :=
  W.IsDistinguishedAt (maxIdeal n)

/-! ### 1. Coordinate splitting & embedding helpers -/

private noncomputable def joinLastCLM (n : ℕ) : ℂ × Cn n →L[ℂ] Cn (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => joinLast p.2 p.1
      map_add' := fun p q => by
        apply Cn.ext
        intro idx
        refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      map_smul' := fun c p => by
        apply Cn.ext
        intro idx
        refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast] }

private theorem continuous_joinLast (n : ℕ) :
    Continuous (fun p : ℂ × Cn n => joinLast p.2 p.1) :=
  (joinLastCLM n).continuous

private theorem differentiable_joinLast (n : ℕ) :
    Differentiable ℂ (fun p : ℂ × Cn n => joinLast p.2 p.1) :=
  (joinLastCLM n).differentiable

private theorem differentiable_joinLast_zero (n : ℕ) :
    Differentiable ℂ (fun w : ℂ => joinLast (0 : Cn n) w) :=
  (differentiable_joinLast n).comp (differentiable_id.prodMk (differentiable_const 0))

private theorem tendsto_joinLast_zero (n : ℕ) :
    Filter.Tendsto (fun w : ℂ => joinLast (0 : Cn n) w) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (n + 1))) := by
  have h0 : joinLast (0 : Cn n) 0 = 0 := by
    apply Cn.ext
    intro idx
    refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
  simpa [h0] using (differentiable_joinLast_zero n).continuous.continuousAt (x := (0 : ℂ)) |>.tendsto

private theorem openPolydisc_uniform_subset_ball {m : ℕ} {R : ℝ} (hR : 0 < R) :
    openPolydisc (0 : Cn m) (fun _ => R / (m + 1 : ℝ)) ⊆ Metric.ball (0 : Cn m) R := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right]
  cases m with
  | zero =>
    have h0 : z = 0 := Subsingleton.elim z 0
    simpa [h0] using hR
  | succ k =>
    have hsum_eq : z = ∑ j : Fin (k + 1), z j • (Cn.e j : Cn (k + 1)) := by
      apply Cn.ext
      intro i
      simp [Finset.sum_apply, Pi.single_apply]
    have hnorm_e : ∀ j : Fin (k + 1), ‖(Cn.e j : Cn (k + 1))‖ = 1 := fun j => by
      simp [Cn.e, PiLp.norm_single]
    have hle1 : ‖z‖ ≤ ∑ j : Fin (k + 1), ‖z j‖ := by
      calc ‖z‖
          = ‖∑ j : Fin (k + 1), z j • (Cn.e j : Cn (k + 1))‖ := by nth_rw 1 [hsum_eq]
        _ ≤ ∑ j : Fin (k + 1), ‖z j • (Cn.e j : Cn (k + 1))‖ := norm_sum_le _ _
        _ = ∑ j : Fin (k + 1), ‖z j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, hnorm_e j, mul_one]
    have hlt2 : ∑ j : Fin (k + 1), ‖z j‖ < ∑ _j : Fin (k + 1), R / ((k + 1 : ℕ) + 1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => by
        simpa [openPolydisc] using hz j
    have hlt3 : (∑ _j : Fin (k + 1), R / ((k + 1 : ℕ) + 1 : ℝ)) < R := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) + 1 := by positivity
      calc ((k + 1 : ℕ) : ℝ) * (R / ((k + 1 : ℕ) + 1 : ℝ))
          = (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) * R := by ring
        _ < 1 * R := by
            refine mul_lt_mul_of_pos_right ?_ hR
            rw [div_lt_one hk1]
            linarith
        _ = R := one_mul R
    exact hle1.trans_lt (hlt2.trans hlt3)

@[simp] theorem splitLeft_joinLast {n : ℕ} (z' : Cn n) (w : ℂ) :
    splitLeft n 1 (joinLast z' w) = z' := by
  apply Cn.ext
  intro i
  change Fin.snoc (α := fun _ => ℂ) (fun j => z' j) w (Fin.castAdd 1 i) = z' i
  have hcast : Fin.castAdd 1 i = i.castSucc := rfl
  rw [hcast, Fin.snoc_castSucc]

@[simp] theorem lastCoord_joinLast {n : ℕ} (z' : Cn n) (w : ℂ) :
    lastCoord n (joinLast z' w) = w := by
  simp [lastCoord, joinLast]

@[simp] theorem joinLast_splitLeft_lastCoord {n : ℕ} (z : Cn (n + 1)) :
    joinLast (splitLeft n 1 z) (lastCoord n z) = z := by
  apply Cn.ext
  intro idx
  refine Fin.lastCases ?_ (fun i => ?_) idx
  · simp [joinLast, lastCoord]
  · change Fin.snoc (α := fun _ => ℂ) (fun j => (splitLeft n 1 z) j) (lastCoord n z) i.castSucc = z i.castSucc
    rw [Fin.snoc_castSucc]
    rfl

theorem joinLast_mem_openPolydisc_iff {n : ℕ} (ρ' : Fin n → ℝ) (r_n : ℝ)
    (z' : Cn n) (w : ℂ) :
    joinLast z' w ∈ openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ' r_n) ↔
      z' ∈ openPolydisc (0 : Cn n) ρ' ∧ ‖w‖ < r_n := by
  simp only [openPolydisc, Set.mem_ofPred_eq, PiLp.zero_apply, sub_zero]
  rw [Fin.forall_fin_succ']
  constructor
  · rintro ⟨hhead, hlast⟩
    refine ⟨fun i => ?_, ?_⟩
    · simpa [joinLast] using hhead i
    · simpa [joinLast] using hlast
  · rintro ⟨hz', hw⟩
    refine ⟨fun i => ?_, ?_⟩
    · simpa [joinLast] using hz' i
    · simpa [joinLast] using hw

theorem embedHoloGerm_injective (n : ℕ) : Function.Injective (embedHoloGerm n) := by
  intro g₁ g₂ h
  have h1 : (embedHoloGerm n g₁).1 = (embedHoloGerm n g₂).1 := congrArg Subtype.val h
  change (↑(fun z : Cn (n + 1) => g₁.repFn (splitLeft n 1 z)) : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) =
    ↑(fun z : Cn (n + 1) => g₂.repFn (splitLeft n 1 z)) at h1
  rw [Filter.Germ.coe_eq] at h1
  have ht : Filter.Tendsto (embedLeft n 1) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn (n + 1))) := by
    simpa using (embedLeft n 1).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
  have hev : g₁.repFn =ᶠ[𝓝 (0 : Cn n)] g₂.repFn := by
    refine (ht.eventually h1).mono fun z hz => ?_
    dsimp only at hz
    simpa [splitLeft_embedLeft] using hz
  ext1
  rw [← g₁.coe_repFn, ← g₂.coe_repFn, Filter.Germ.coe_eq]
  exact hev

private theorem repFn_zero_eq_eval0 {m : ℕ} (g : HoloGerm m) :
    g.repFn 0 = g.eval0 :=
  congrArg Filter.Germ.value g.coe_repFn

private noncomputable def slice0RingHom (n : ℕ) :
    HoloGerm (n + 1) →+* Filter.Germ (𝓝 (0 : ℂ)) ℂ where
  toFun h := ↑(fun w : ℂ => h.repFn (joinLast 0 w))
  map_one' := by
    change (↑(fun w : ℂ => (1 : HoloGerm (n + 1)).repFn (joinLast 0 w)) :
      Filter.Germ (𝓝 (0 : ℂ)) ℂ) = ↑(1 : ℂ → ℂ)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLast_zero n).eventually (repFn_const_eventuallyEq (n := n + 1) 1)
  map_mul' h₁ h₂ := by
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_joinLast_zero n).eventually (repFn_mul_eventuallyEq h₁ h₂)
  map_zero' := by
    change (↑(fun w : ℂ => (0 : HoloGerm (n + 1)).repFn (joinLast 0 w)) :
      Filter.Germ (𝓝 (0 : ℂ)) ℂ) = ↑(0 : ℂ → ℂ)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLast_zero n).eventually (repFn_const_eventuallyEq (n := n + 1) 0)
  map_add' h₁ h₂ := by
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_joinLast_zero n).eventually (repFn_add_eventuallyEq h₁ h₂)

private theorem slice0RingHom_embedHoloGerm {n : ℕ} (g : HoloGerm n) :
    slice0RingHom n (embedHoloGerm n g) = ↑(fun _ : ℂ => g.eval0) := by
  change (↑(fun w : ℂ => (embedHoloGerm n g).repFn (joinLast 0 w)) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) =
    ↑(fun _ : ℂ => g.eval0)
  rw [Filter.Germ.coe_eq]
  have hev : (embedHoloGerm n g).repFn =ᶠ[𝓝 (0 : Cn (n + 1))] fun z => g.repFn (splitLeft n 1 z) :=
    Filter.Germ.coe_eq.mp (embedHoloGerm n g).coe_repFn
  refine ((tendsto_joinLast_zero n).eventually hev).mono fun w hw => ?_
  dsimp only at hw ⊢
  rw [hw, splitLeft_joinLast]
  exact repFn_zero_eq_eval0 g

private theorem slice0RingHom_lastVarGerm (n : ℕ) :
    slice0RingHom n (lastVarGerm n) = ↑(fun w : ℂ => w) := by
  change (↑(fun w : ℂ => (lastVarGerm n).repFn (joinLast 0 w)) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) =
    ↑(fun w : ℂ => w)
  rw [Filter.Germ.coe_eq]
  have hev : (lastVarGerm n).repFn =ᶠ[𝓝 (0 : Cn (n + 1))] fun z => lastCoord n z :=
    Filter.Germ.coe_eq.mp (lastVarGerm n).coe_repFn
  refine ((tendsto_joinLast_zero n).eventually hev).mono fun w hw => ?_
  dsimp only at hw ⊢
  rw [hw, lastCoord_joinLast]

theorem polyToHoloGerm_eval_zero_left {n : ℕ} {W : Polynomial (HoloGerm n)}
    (hW : IsDistinguishedPoly W) :
    (fun w : ℂ => (polyToHoloGerm n W).repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ => w ^ W.natDegree := by
  rw [← Filter.Germ.coe_eq]
  change slice0RingHom n (polyToHoloGerm n W) = ↑(fun w : ℂ => w ^ W.natDegree)
  unfold polyToHoloGerm
  change slice0RingHom n (Polynomial.eval₂ (embedHoloGerm n).toRingHom (lastVarGerm n) W) = _
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ]
  have hlt : ∑ i ∈ Finset.range W.natDegree,
      slice0RingHom n ((embedHoloGerm n).toRingHom (W.coeff i) * lastVarGerm n ^ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [map_mul]
    change slice0RingHom n (embedHoloGerm n (W.coeff i)) * _ = 0
    rw [slice0RingHom_embedHoloGerm]
    have hev0 : (W.coeff i).eval0 = 0 := (mem_maxIdeal_iff _).mp (hW.mem hi)
    rw [hev0]
    change (0 : Filter.Germ (𝓝 (0 : ℂ)) ℂ) * _ = 0
    rw [zero_mul]
  rw [hlt, zero_add, map_mul, map_pow]
  change slice0RingHom n (embedHoloGerm n (W.coeff W.natDegree)) *
    slice0RingHom n (lastVarGerm n) ^ W.natDegree = _
  rw [slice0RingHom_embedHoloGerm, slice0RingHom_lastVarGerm]
  have hmon : (W.coeff W.natDegree).eval0 = 1 := by
    have hc : W.coeff W.natDegree = 1 := hW.monic.coeff_natDegree
    rw [hc]
    exact map_one (HoloGerm.eval0AlgHom n)
  have h1 : (↑(fun _ : ℂ => (W.coeff W.natDegree).eval0) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) = 1 := by
    rw [hmon]; rfl
  rw [h1, one_mul]
  rfl

/-! ### 2. Regularity after a linear shear -/

private theorem iteratedDeriv_pow_mul_analyticAt {s : ℕ} {g u : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hfg : g =ᶠ[𝓝 (0 : ℂ)] fun w => w ^ s * u w) :
    (∀ j < s, iteratedDeriv j g 0 = 0) ∧ iteratedDeriv s g 0 ≠ 0 := by
  obtain ⟨U, hU_nhds, hu_an⟩ := Filter.eventually_iff_exists_mem.mp hu.eventually_analyticAt
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hu_diff : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) r) := fun w hw =>
    (hu_an w (hball_sub hw)).differentiableAt.differentiableWithinAt
  let a : ℕ → ℂ := fun j =>
    if j < s then 0 else ((j - s).factorial : ℂ)⁻¹ * iteratedDeriv (j - s) u 0
  let F0 : ℂ → ℂ := fun w => w ^ s * u w
  have hsum_nhds : ∀ᶠ w in 𝓝 (0 : ℂ),
      HasSum (fun j : ℕ => w ^ j • a j) (F0 (0 + w)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr) fun w hw => ?_
    have htu := hasSum_taylor_of_ball hr hu_diff hw
    rw [zero_add] at htu
    have htu' : HasSum (fun k : ℕ => w ^ (k + s) • a (k + s))
        (w ^ s * u w - ∑ j ∈ Finset.range s, w ^ j • a j) := by
      have h0sum : (∑ j ∈ Finset.range s, w ^ j • a j) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [a, Finset.mem_range.mp hj]
      rw [h0sum, sub_zero]
      have hmul := htu.const_smul (w ^ s)
      refine hmul.congr_fun fun k => ?_
      have hnot : ¬ k + s < s := by omega
      simp only [a, hnot, ↓reduceIte, Nat.add_sub_cancel, smul_eq_mul]
      rw [pow_add]
      ring
    simpa [F0, zero_add] using (hasSum_nat_add_iff' s).mp htu'
  have hcoeff : ∀ j : ℕ, a j = (j.factorial : ℂ)⁻¹ * iteratedDeriv j g 0 := by
    intro j
    have hc := coeff_eq_iteratedDeriv_of_hasSum_nhds (f := F0) hsum_nhds j
    simpa [F0, smul_eq_mul, hfg.iteratedDeriv_eq] using hc
  refine ⟨fun j hj => ?_, ?_⟩
  · have hc := hcoeff j
    simp only [a, hj, ↓reduceIte] at hc
    have hfac : ((j.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
    exact (mul_eq_zero.mp hc.symm).resolve_left hfac
  · have hc := hcoeff s
    have hnot : ¬ s < s := lt_irrefl s
    simp only [a, hnot, ↓reduceIte, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDeriv_zero, one_mul] at hc
    intro hzero
    rw [hzero, mul_zero] at hc
    exact hu0 hc

private theorem eq_of_isRegularInLast_of_pow_mul {n s m : ℕ} {f : HoloGerm (n + 1)}
    (hf : IsRegularInLast f s) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (heq : (fun w : ℂ => f.repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ => w ^ m * u w) :
    m = s := by
  have hm := iteratedDeriv_pow_mul_analyticAt hu hu0 heq
  rcases lt_trichotomy m s with hlt | rfl | hgt
  · exact absurd (hf.1 m hlt) hm.2
  · rfl
  · exact absurd (hm.1 s hgt) hf.2

theorem exists_linear_equiv_regularInLast {n : ℕ} {f : HoloGerm (n + 1)} (hf : f ≠ 0) :
    ∃ (A : Cn (n + 1) ≃L[ℂ] Cn (n + 1)) (s : ℕ), IsRegularInLast (comapCLEHoloGerm A f) s := by
  obtain ⟨R, hR, hball_dom⟩ := Metric.isOpen_iff.mp f.isOpen_repDom 0 f.zero_mem_repDom
  have hex_z0 : ∃ z₀ ∈ Metric.ball (0 : Cn (n + 1)) R,
      lastCoord n z₀ ≠ 0 ∧ f.repFn z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hball_zero : ∀ z ∈ Metric.ball (0 : Cn (n + 1)) R, f.repFn z = 0 := by
      intro z hz
      by_cases hlast : lastCoord n z = 0
      · set d : ℝ := (R - ‖z‖) / 2
        have hz_norm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have hd_pos : 0 < d := half_pos (sub_pos.mpr hz_norm)
        let γ : ℝ → Cn (n + 1) := fun t => z + (t : ℂ) • Cn.e (Fin.last n)
        have hγ_mem : ∀ t ∈ Set.Ioo (0 : ℝ) d, γ t ∈ Metric.ball (0 : Cn (n + 1)) R := by
          intro t ht
          rw [Metric.mem_ball, dist_zero_right]
          have hnorm_e : ‖(Cn.e (Fin.last n) : Cn (n + 1))‖ = 1 := by simp [Cn.e, PiLp.norm_single]
          calc ‖γ t‖
              ≤ ‖z‖ + ‖(t : ℂ) • (Cn.e (Fin.last n) : Cn (n + 1))‖ := norm_add_le _ _
            _ = ‖z‖ + t := by
                rw [norm_smul, hnorm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            _ < ‖z‖ + d := by linarith [ht.2]
            _ < R := by dsimp [d]; linarith
        have hγ_last : ∀ t ∈ Set.Ioo (0 : ℝ) d, lastCoord n (γ t) ≠ 0 := by
          intro t ht
          have he : lastCoord n (Cn.e (Fin.last n)) = 1 := by simp [lastCoord, Cn.e]
          simp only [γ, map_add, map_smul, hlast, zero_add, he, smul_eq_mul, mul_one]
          exact Complex.ofReal_ne_zero.mpr ht.1.ne'
        have hγ_zero : ∀ t ∈ Set.Ioo (0 : ℝ) d, f.repFn (γ t) = 0 := fun t ht =>
          hall (γ t) (hγ_mem t ht) (hγ_last t ht)
        have hf_cont : ContinuousAt f.repFn z :=
          f.differentiableOn_repFn.continuousOn.continuousAt
            (f.isOpen_repDom.mem_nhds (hball_dom hz))
        have hγ_cont : ContinuousAt γ 0 :=
          continuousAt_const.add (Complex.continuous_ofReal.continuousAt.smul continuousAt_const)
        have ht1 : Filter.Tendsto (fun t => f.repFn (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (f.repFn z)) := by
          have hγ0 : γ 0 = z := by simp [γ]
          have hcomp : ContinuousAt (fun t => f.repFn (γ t)) 0 := (hγ0 ▸ hf_cont).comp hγ_cont
          have ht0 : Filter.Tendsto (fun t => f.repFn (γ t)) (𝓝 (0 : ℝ)) (𝓝 (f.repFn z)) := by
            simpa [hγ0] using hcomp.tendsto
          exact ht0.mono_left nhdsWithin_le_nhds
        have ht2 : Filter.Tendsto (fun t => f.repFn (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
          have hmem : Set.Ioo (0 : ℝ) d ∈ 𝓝[>] (0 : ℝ) :=
            Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hd_pos))
          exact tendsto_const_nhds.congr' (Filter.eventually_of_mem hmem fun t ht => (hγ_zero t ht).symm)
        exact tendsto_nhds_unique ht1 ht2
      · exact hall z hz hlast
    apply hf
    ext1
    rw [← f.coe_repFn]
    change (↑f.repFn : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) = ↑(0 : Cn (n + 1) → ℂ)
    rw [Filter.Germ.coe_eq]
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Cn (n + 1)) hR) hball_zero
  obtain ⟨z₀, hz₀_ball, hz₀_last, hz₀_ne⟩ := hex_z0
  let v : Cn (n + 1) := (lastCoord n z₀)⁻¹ • z₀
  have hv_last : lastCoord n v = 1 := by
    simp [v, map_smul, inv_mul_cancel₀ hz₀_last]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv_last
    exact zero_ne_one hv_last
  let v' : Cn (n + 1) := embedLeft n 1 (splitLeft n 1 v)
  have hv'_last : lastCoord n v' = 0 := by
    change (embedLeft n 1 (splitLeft n 1 v)) (Fin.last n) = 0
    have hlast_eq : (Fin.last n : Fin (n + 1)) = Fin.natAdd n 0 := by
      ext; simp
    rw [hlast_eq]
    simp [embedLeft]
  let A_lin : Cn (n + 1) →ₗ[ℂ] Cn (n + 1) :=
    { toFun := fun z => z + (lastCoord n z) • v'
      map_add' := fun x y => by simp only [map_add, add_smul]; abel
      map_smul' := fun c x => by
        change c • x + (lastCoord n (c • x)) • v' = c • (x + (lastCoord n x) • v')
        rw [map_smul, smul_eq_mul, smul_add, smul_smul] }
  let B_lin : Cn (n + 1) →ₗ[ℂ] Cn (n + 1) :=
    { toFun := fun z => z - (lastCoord n z) • v'
      map_add' := fun x y => by simp only [map_add, add_smul]; abel
      map_smul' := fun c x => by
        change c • x - (lastCoord n (c • x)) • v' = c • (x - (lastCoord n x) • v')
        rw [map_smul, smul_eq_mul, smul_sub, smul_smul] }
  have hBA : ∀ z, B_lin (A_lin z) = z := fun z => by
    have hl : lastCoord n (A_lin z) = lastCoord n z := by
      simp [A_lin, map_add, map_smul, hv'_last]
    change (z + (lastCoord n z) • v') - (lastCoord n (A_lin z)) • v' = z
    rw [hl, add_sub_cancel_right]
  have hAB : ∀ z, A_lin (B_lin z) = z := fun z => by
    have hl : lastCoord n (B_lin z) = lastCoord n z := by
      simp [B_lin, map_sub, map_smul, hv'_last]
    change (z - (lastCoord n z) • v') + (lastCoord n (B_lin z)) • v' = z
    rw [hl, sub_add_cancel]
  let A : Cn (n + 1) ≃L[ℂ] Cn (n + 1) :=
    (LinearEquiv.ofLinearMap A_lin B_lin (LinearMap.ext hAB) (LinearMap.ext hBA)).toContinuousLinearEquiv
  have hA_join : ∀ w : ℂ, A (joinLast 0 w) = w • v := by
    intro w
    apply Cn.ext
    intro idx
    dsimp [A, A_lin]
    rw [lastCoord_joinLast]
    change (joinLast (0 : Cn n) w + w • v') idx = (w • v) idx
    refine Fin.lastCases ?_ (fun i => ?_) idx
    · have hv'_l : v' (Fin.last n) = 0 := hv'_last
      have hv_l : v (Fin.last n) = 1 := hv_last
      simp [joinLast, hv'_l, hv_l]
    · have hcast : i.castSucc = Fin.castAdd 1 i := rfl
      have hv'_i : v' i.castSucc = v i.castSucc := by
        simp [v', embedLeft, splitLeft, hcast]
      have hj_i : joinLast (0 : Cn n) w i.castSucc = 0 := by
        simp [joinLast]
      simp [hj_i, hv'_i]
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let r_w : ℝ := R / ‖v‖
  have hr_w : 0 < r_w := div_pos hR hv_norm_pos
  let φ : ℂ → ℂ := fun w => f.repFn (w • v)
  have hmaps : Set.MapsTo (fun w : ℂ => w • v) (Metric.ball (0 : ℂ) r_w) f.repDom := by
    intro w hw
    apply hball_dom
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_smul]
    exact (lt_div_iff₀ hv_norm_pos).mp hw
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r_w) :=
    f.differentiableOn_repFn.comp (differentiable_id.smul_const v).differentiableOn hmaps
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) r_w) :=
    hφ_diff.analyticOnNhd Metric.isOpen_ball
  let w₀ : ℂ := lastCoord n z₀
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) r_w := by
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hv_norm_pos, ← norm_smul]
    have hw₀v : w₀ • v = z₀ := by
      simp [w₀, v, smul_smul, mul_inv_cancel₀ hz₀_last]
    rw [hw₀v]
    simpa [Metric.mem_ball, dist_zero_right] using hz₀_ball
  have hφ_w₀ : φ w₀ ≠ 0 := by
    have hw₀v : w₀ • v = z₀ := by
      simp [w₀, v, smul_smul, mul_inv_cancel₀ hz₀_last]
    simpa [φ, hw₀v] using hz₀_ne
  have hφ_ne0 : ¬ (φ =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro h0
    have hzero := hφ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r_w).isPreconnected (Metric.mem_ball_self hr_w) h0
    exact hφ_w₀ (hzero hw₀_ball)
  obtain ⟨s, u, hu_an, hu0, hφ_eq⟩ :=
    (hφ_an 0 (Metric.mem_ball_self hr_w)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hφ_ne0
  have hev_comap : (fun w : ℂ => (comapCLEHoloGerm A f).repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)]
      fun w => w ^ s * u w := by
    have h1 : (comapCLEHoloGerm A f).repFn =ᶠ[𝓝 (0 : Cn (n + 1))] fun z => f.repFn (A z) :=
      Filter.Germ.coe_eq.mp (comapCLEHoloGerm A f).coe_repFn
    have h2 : (fun w : ℂ => (comapCLEHoloGerm A f).repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)] φ := by
      refine ((tendsto_joinLast_zero n).eventually h1).mono fun w hw => ?_
      dsimp only at hw ⊢
      rw [hw, hA_join]
    refine h2.trans (hφ_eq.mono fun w hw => ?_)
    simpa [sub_zero, smul_eq_mul] using hw
  exact ⟨A, s, iteratedDeriv_pow_mul_analyticAt hu_an hu0 hev_comap⟩

/-! ### 3. Polydisc zero-free circle bound -/

theorem exists_polydisc_nonzero_sphere_of_isRegularInLast {n s : ℕ} {f : HoloGerm (n + 1)}
    (hf : IsRegularInLast f s) :
    ∃ (ρ' : Fin n → ℝ) (r_n R_n c : ℝ),
      (∀ k, 0 < ρ' k) ∧ 0 < r_n ∧ r_n < R_n ∧ 0 < c ∧
      openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ' R_n) ⊆ f.repDom ∧
      (∀ z' ∈ openPolydisc (0 : Cn n) ρ', ∀ w ∈ Metric.sphere (0 : ℂ) r_n,
        c ≤ ‖f.repFn (joinLast z' w)‖) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) r_n, f.repFn (joinLast 0 w) = 0 ↔ 1 ≤ s ∧ w = 0) := by
  obtain ⟨δ, hδ, hball_dom⟩ := Metric.isOpen_iff.mp f.isOpen_repDom 0 f.zero_mem_repDom
  let ρ₀' : Fin n → ℝ := fun _ => δ / ((n + 1 : ℕ) + 1 : ℝ)
  let R_n : ℝ := δ / ((n + 1 : ℕ) + 1 : ℝ)
  have hρ₀' : ∀ k, 0 < ρ₀' k := fun _ => div_pos hδ (by positivity)
  have hR_n : 0 < R_n := div_pos hδ (by positivity)
  have hpoly₀ : openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ₀' R_n) ⊆ f.repDom := by
    refine Set.Subset.trans ?_ (openPolydisc_uniform_subset_ball hδ |>.trans hball_dom)
    intro z hz k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · have hk := hz (Fin.last n)
      simpa [R_n, openPolydisc] using hk
    · have hk := hz i.castSucc
      simpa [ρ₀', openPolydisc] using hk
  let g₀ : ℂ → ℂ := fun w => f.repFn (joinLast (0 : Cn n) w)
  have hg₀_diff : DifferentiableOn ℂ g₀ (Metric.ball (0 : ℂ) R_n) := by
    refine f.differentiableOn_repFn.comp (differentiable_joinLast_zero n).differentiableOn ?_
    intro w hw
    apply hpoly₀
    rw [joinLast_mem_openPolydisc_iff]
    exact ⟨self_mem_openPolydisc 0 hρ₀', by simpa [Metric.mem_ball, dist_zero_right] using hw⟩
  have hg₀_an : AnalyticAt ℂ g₀ 0 :=
    (hg₀_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hR_n)
  have hg₀_punct : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g₀ w ≠ 0 := by
    rcases hg₀_an.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hzero_ev : g₀ =ᶠ[𝓝 (0 : ℂ)] 0 := hzero
      have hs0 : iteratedDeriv s g₀ 0 = 0 := by
        rw [hzero_ev.iteratedDeriv_eq]
        simp
      exact hf.2 hs0
    · exact hne
  obtain ⟨r₁, hr₁, hr₁_ne⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.inter_mem hg₀_punct (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hR_n)))
  set r_n : ℝ := min (R_n / 2) (r₁ / 2)
  have hr_n_pos : 0 < r_n := lt_min (half_pos hR_n) (half_pos hr₁)
  have hr_n_lt_R : r_n < R_n := (min_le_left _ _).trans_lt (half_lt_self hR_n)
  have hr_n_lt_r₁ : r_n < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁)
  have hcball_sub_U : Metric.closedBall (0 : ℂ) r_n ⊆ Metric.ball (0 : ℂ) R_n :=
    Metric.closedBall_subset_ball hr_n_lt_R
  have hg₀_zero_iff : ∀ w ∈ Metric.closedBall (0 : ℂ) r_n,
      g₀ w = 0 ↔ 1 ≤ s ∧ w = 0 := by
    intro w hw
    have hw_lt : dist w 0 < r₁ := (Metric.mem_closedBall.mp hw).trans_lt hr_n_lt_r₁
    by_cases hw0 : w = 0
    · subst hw0
      cases s with
      | zero =>
        have hne : g₀ 0 ≠ 0 := by simpa [iteratedDeriv_zero] using hf.2
        simp [hne]
      | succ k =>
        have hz0 : g₀ 0 = 0 := by simpa [iteratedDeriv_zero] using hf.1 0 (Nat.zero_lt_succ k)
        simp [hz0]
    · have hne : g₀ w ≠ 0 := (hr₁_ne ⟨hw_lt, hw0⟩).1
      simp [hne, hw0]
  have hsphere_ne : ∀ w ∈ Metric.sphere (0 : ℂ) r_n, g₀ w ≠ 0 := by
    intro w hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r_n := Metric.sphere_subset_closedBall hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw
      linarith
    intro hzero
    exact hw0 ((hg₀_zero_iff w hw_cb).mp hzero).2
  have hg₀_cont_sph : ContinuousOn (fun w : ℂ => ‖g₀ w‖) (Metric.sphere (0 : ℂ) r_n) :=
    (hg₀_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcball_sub_U)).norm
  have hsph_ne : (Metric.sphere (0 : ℂ) r_n).Nonempty :=
    ⟨(r_n : ℂ), by simp [abs_of_pos hr_n_pos]⟩
  obtain ⟨w_min, hw_min_sph, hw_min_isMin⟩ :=
    (isCompact_sphere (0 : ℂ) r_n).exists_isMinOn hsph_ne hg₀_cont_sph
  set c : ℝ := ‖g₀ w_min‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr (hsphere_ne w_min hw_min_sph))
  have hc_sph : ∀ w ∈ Metric.sphere (0 : ℂ) r_n, 2 * c ≤ ‖g₀ w‖ := fun w hw => by
    have := hw_min_isMin hw
    dsimp [c] at this ⊢
    linarith
  have hstep_w : ∀ w : ℂ, ∃ η : ℝ, 0 < η ∧
      (w ∈ Metric.sphere (0 : ℂ) r_n →
        ∀ z' ∈ Metric.ball (0 : Cn n) η, ∀ ζ ∈ Metric.ball w η,
          joinLast z' ζ ∈ f.repDom ∧ c ≤ ‖f.repFn (joinLast z' ζ)‖) := by
    intro w
    by_cases hw : w ∈ Metric.sphere (0 : ℂ) r_n
    · have hmem : joinLast (0 : Cn n) w ∈ f.repDom := by
        apply hpoly₀
        rw [joinLast_mem_openPolydisc_iff]
        refine ⟨self_mem_openPolydisc 0 hρ₀', ?_⟩
        have hnw : ‖w‖ = r_n := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        linarith
      have hcont_fn : ContinuousAt (fun p : Cn n × ℂ => f.repFn (joinLast p.1 p.2)) (0, w) := by
        have hc1 : ContinuousAt f.repFn (joinLast (0 : Cn n) w) :=
          f.differentiableOn_repFn.continuousOn.continuousAt (f.isOpen_repDom.mem_nhds hmem)
        have hc2 : ContinuousAt (fun p : Cn n × ℂ => joinLast p.1 p.2) (0, w) :=
          ((continuous_joinLast n).comp (continuous_snd.prodMk continuous_fst)).continuousAt
        exact hc1.comp (f := fun p : Cn n × ℂ => joinLast p.1 p.2) hc2
      have hopen_pre : IsOpen ((fun p : Cn n × ℂ => joinLast p.1 p.2) ⁻¹' f.repDom) :=
        f.isOpen_repDom.preimage ((continuous_joinLast n).comp (continuous_snd.prodMk continuous_fst))
      obtain ⟨η₁, hη₁, hη₁_dom⟩ := Metric.isOpen_iff.mp hopen_pre (0, w) hmem
      obtain ⟨η₂, hη₂, hη₂_bd⟩ := Metric.continuousAt_iff.mp hcont_fn c hc_pos
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun _ z' hz' ζ hζ => ⟨?_, ?_⟩⟩
      · have hp : dist (z', ζ) (0, w) < η₁ := by
          rw [← Metric.mem_ball, ← ball_prod_same]
          exact Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
            (Metric.ball_subset_ball (min_le_left _ _)) ⟨hz', hζ⟩
        exact hη₁_dom hp
      · have hp : dist (z', ζ) (0, w) < η₂ := by
          rw [← Metric.mem_ball, ← ball_prod_same]
          exact Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _))
            (Metric.ball_subset_ball (min_le_right _ _)) ⟨hz', hζ⟩
        have hlt : dist (f.repFn (joinLast z' ζ)) (g₀ w) < c := hη₂_bd hp
        rw [dist_eq_norm] at hlt
        have h2c : 2 * c ≤ ‖g₀ w‖ := hc_sph w hw
        have htri := norm_sub_norm_le (g₀ w) (f.repFn (joinLast z' ζ))
        rw [norm_sub_rev] at htri
        linarith
    · exact ⟨1, one_pos, fun h => False.elim (hw h)⟩
  choose η hη_pos hη_prop using hstep_w
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_sphere (0 : ℂ) r_n).elim_finite_subcover_image
    (fun w _ => Metric.isOpen_ball)
    (fun w hw => Set.mem_biUnion hw (Metric.mem_ball_self (hη_pos w)))
  let ts : Finset ℂ := ht_fin.toFinset
  have hts_ne : ts.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem := ht_cov hsph_ne.some_mem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨w, hw, _⟩
    have : w ∈ ts := ht_fin.mem_toFinset.mpr hw
    rw [hemp] at this
    exact Finset.notMem_empty w this
  set η₀ : ℝ := ts.inf' hts_ne η
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hts_ne).mpr fun w _ => hη_pos w
  let ρ' : Fin n → ℝ := fun k => min (ρ₀' k) (η₀ / (n + 1 : ℝ))
  have hρ'_pos : ∀ k, 0 < ρ' k := fun k => lt_min (hρ₀' k) (div_pos hη₀_pos (by positivity))
  have hpoly_sub : openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ' R_n) ⊆ f.repDom := by
    intro z hz
    apply hpoly₀
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [openPolydisc] using hz (Fin.last n)
    · have hle : ρ' i ≤ ρ₀' i := min_le_left _ _
      have hk : ‖z i.castSucc‖ < ρ' i := by simpa [openPolydisc] using hz i.castSucc
      simpa [openPolydisc, Fin.snoc_castSucc] using hk.trans_le hle
  have hball_of_poly : openPolydisc (0 : Cn n) ρ' ⊆ Metric.ball (0 : Cn n) η₀ := by
    intro z' hz'
    apply openPolydisc_uniform_subset_ball hη₀_pos
    intro k
    have hk : ‖z' k‖ < ρ' k := by simpa [openPolydisc] using hz' k
    simpa [openPolydisc] using hk.trans_le (min_le_right _ _)
  refine ⟨ρ', r_n, R_n, c, hρ'_pos, hr_n_pos, hr_n_lt_R, hc_pos, hpoly_sub, ?_, hg₀_zero_iff⟩
  intro z' hz' w hw
  have hcov_w := ht_cov hw
  simp only [Set.mem_iUnion, exists_prop] at hcov_w
  rcases hcov_w with ⟨wᵢ, hwᵢt, hwwᵢ⟩
  have hwᵢ_ts : wᵢ ∈ ts := ht_fin.mem_toFinset.mpr hwᵢt
  have hwᵢ_sph : wᵢ ∈ Metric.sphere (0 : ℂ) r_n := ht_sub hwᵢt
  have hη₀_le : η₀ ≤ η wᵢ := Finset.inf'_le η hwᵢ_ts
  have hz'_ball : z' ∈ Metric.ball (0 : Cn n) (η wᵢ) :=
    Metric.ball_subset_ball hη₀_le (hball_of_poly hz')
  exact (hη_prop wᵢ hwᵢ_sph z' hz'_ball w hwwᵢ).2

/-! ### 4. 1D root multiset factorization & logarithmic-derivative residue integral -/

private theorem exists_radius_gt_ball_subset_open {r : ℝ} (hr : 0 < r) {U : Set ℂ}
    (hU : IsOpen U) (hsub : Metric.closedBall (0 : ℂ) r ⊆ U) :
    ∃ r' : ℝ, r < r' ∧ Metric.ball (0 : ℂ) r' ⊆ U := by
  have hstep : ∀ x : ℂ, ∃ δ : ℝ, 0 < δ ∧
      (x ∈ Metric.closedBall (0 : ℂ) r → Metric.ball x (2 * δ) ⊆ U) := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : ℂ) r
    · obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU x (hsub hx)
      refine ⟨δ₀ / 2, half_pos hδ₀, fun _ y hy => hball ?_⟩
      simpa [show 2 * (δ₀ / 2) = δ₀ by ring] using hy
    · exact ⟨1, one_pos, fun h => False.elim (hx h)⟩
  choose δ hδ_pos hδ_prop using hstep
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (hδ_pos x)))
  let ts : Finset ℂ := ht_fin.toFinset
  have hts_ne : ts.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem := ht_cov (Metric.mem_closedBall_self hr.le)
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨x, hx, _⟩
    have : x ∈ ts := ht_fin.mem_toFinset.mpr hx
    rw [hemp] at this
    exact Finset.notMem_empty x this
  set δ₀ : ℝ := ts.inf' hts_ne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hts_ne).mpr fun x _ => hδ_pos x
  refine ⟨r + δ₀, lt_add_of_pos_right r hδ₀_pos, fun w hw => ?_⟩
  by_cases hwr : ‖w‖ ≤ r
  · exact hsub (by simpa [Metric.mem_closedBall, dist_zero_right] using hwr)
  · have hwr_gt : r < ‖w‖ := lt_of_not_ge hwr
    have hw_norm_pos : 0 < ‖w‖ := hr.trans hwr_gt
    have hw_norm_lt : ‖w‖ < r + δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    let y : ℂ := ((r / ‖w‖ : ℝ) : ℂ) • w
    have hy_mem : y ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr.le hw_norm_pos.le),
        div_mul_cancel₀ r hw_norm_pos.ne']
    have hcov_y := ht_cov hy_mem
    simp only [Set.mem_iUnion, exists_prop] at hcov_y
    rcases hcov_y with ⟨x, hxt, hyx⟩
    have hx_ts : x ∈ ts := ht_fin.mem_toFinset.mpr hxt
    have hx_cb : x ∈ Metric.closedBall (0 : ℂ) r := ht_sub hxt
    have hδ₀_le : δ₀ ≤ δ x := Finset.inf'_le δ hx_ts
    have hwy : dist w y < δ x := by
      rw [dist_eq_norm]
      have hdiff : w - y = ((1 - r / ‖w‖ : ℝ) : ℂ) • w := by
        simp only [y]
        push_cast
        ring
      have h1_nn : 0 ≤ 1 - r / ‖w‖ := sub_nonneg.mpr ((div_le_one hw_norm_pos).mpr hwr_gt.le)
      rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg h1_nn,
        sub_mul, one_mul, div_mul_cancel₀ r hw_norm_pos.ne']
      linarith
    have hwx : dist w x < 2 * δ x := by
      calc dist w x ≤ dist w y + dist y x := dist_triangle w y x
        _ < δ x + δ x := add_lt_add hwy (Metric.mem_ball.mp hyx)
        _ = 2 * δ x := by ring
    exact hδ_prop x hx_cb (Metric.mem_ball.mpr hwx)

private theorem differentiableOn_dslope_of_mem {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {α : ℂ} (hα : α ∈ U) :
    DifferentiableOn ℂ (dslope f α) U := by
  intro w hw
  by_cases hwα : w = α
  · subst hwα
    have han : AnalyticAt ℂ f w := (hf.analyticOnNhd hU) w hα
    obtain ⟨p, hp⟩ := han
    have hds : AnalyticAt ℂ (dslope f w) w := ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
    exact hds.differentiableAt.differentiableWithinAt
  · have hopen : IsOpen (U ∩ {z : ℂ | z ≠ α}) := hU.inter isOpen_ne
    have hmem : w ∈ U ∩ {z : ℂ | z ≠ α} := ⟨hw, hwα⟩
    have hquot : DifferentiableAt ℂ (fun z : ℂ => (z - α)⁻¹ * (f z - f α)) w := by
      have h1 : DifferentiableAt ℂ (fun z : ℂ => (z - α)⁻¹) w :=
        (differentiableAt_id.sub_const α).inv (sub_ne_zero.mpr hwα)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => f z - f α) w :=
        (hf.differentiableAt (hU.mem_nhds hw)).sub_const (f α)
      exact h1.mul h2
    have hev : dslope f α =ᶠ[𝓝 w] fun z : ℂ => (z - α)⁻¹ * (f z - f α) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz => ?_
      rw [dslope, Function.update_of_ne hz.2, slope_def_field]; ring
    exact (hquot.congr_of_eventuallyEq hev).differentiableWithinAt

private theorem differentiableOn_iterate_dslope_of_mem {U : Set ℂ} (hU : IsOpen U)
    {α : ℂ} (hα : α ∈ U) :
    ∀ (m : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f U →
      DifferentiableOn ℂ ((Function.swap dslope α)^[m] f) U
  | 0, _, hf => hf
  | m + 1, f, hf => by
      rw [Function.iterate_succ_apply']
      exact differentiableOn_dslope_of_mem hU
        (differentiableOn_iterate_dslope_of_mem hU hα m hf) hα

private theorem zeroSet_closedBall_finite {r r' : ℝ} (hr : 0 < r) (hrr' : r < r')
    {U : Set ℂ} (_hU : IsOpen U) (hsub' : Metric.ball (0 : ℂ) r' ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hsph : ∀ w ∈ Metric.sphere (0 : ℂ) r, f w ≠ 0) :
    ({w ∈ Metric.closedBall (0 : ℂ) r | f w = 0} : Set ℂ).Finite := by
  let S : Set ℂ := {w ∈ Metric.closedBall (0 : ℂ) r | f w = 0}
  have hcball_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) r' :=
    Metric.closedBall_subset_ball hrr'
  have hf_ball : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r') := hf.mono hsub'
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r') :=
    hf_ball.analyticOnNhd Metric.isOpen_ball
  have hf_ne_r : f (r : ℂ) ≠ 0 :=
    hsph (r : ℂ) (by simp [abs_of_pos hr])
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) r' := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hrr'
  have hS_compact : IsCompact S := by
    have hcont : ContinuousOn f (Metric.closedBall (0 : ℂ) r) :=
      (hf.mono (hcball_sub.trans hsub')).continuousOn
    have hcl_sub : IsClosed ((Subtype.val : Metric.closedBall (0 : ℂ) r → ℂ) ⁻¹' S) := by
      have hcont_sub : Continuous (fun w : Metric.closedBall (0 : ℂ) r => f w.1) :=
        continuousOn_iff_continuous_domRestrict.mp hcont
      have heq : ((Subtype.val : Metric.closedBall (0 : ℂ) r → ℂ) ⁻¹' S) =
          (fun w : Metric.closedBall (0 : ℂ) r => f w.1) ⁻¹' {0} := by
        ext ⟨w, hw⟩
        have hw' : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        simp [S, hw']
      rw [heq]
      exact isClosed_singleton.preimage hcont_sub
    have : CompactSpace (Metric.closedBall (0 : ℂ) r) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) r)
    have hcomp_sub : IsCompact ((Subtype.val : Metric.closedBall (0 : ℂ) r → ℂ) ⁻¹' S) :=
      hcl_sub.isCompact
    have himg : Subtype.val '' ((Subtype.val : Metric.closedBall (0 : ℂ) r → ℂ) ⁻¹' S) = S := by
      ext w
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right, S, Set.mem_ofPred_eq]
      tauto
    rw [← himg]
    exact hcomp_sub.image continuous_subtype_val
  have hS_isolated : ∀ ζ ∈ S, ∃ V ∈ 𝓝 ζ, ∀ w ∈ V, w ∈ S → w = ζ := by
    intro ζ hζ
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) r' := hcball_sub hζ.1
    rcases (hf_an ζ hζ_ball).eventually_eq_zero_or_eventually_ne_zero with hev0 | hne0
    · exfalso
      have hzero := hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) r').isPreconnected hζ_ball hev0
      exact hf_ne_r (hzero hr_ball)
    · rw [eventually_nhdsWithin_iff] at hne0
      refine ⟨{w | w ≠ ζ → f w ≠ 0}, hne0, fun w hw hwS => ?_⟩
      by_contra hne
      exact hw hne hwS.2
  let V : ∀ ζ ∈ S, Set ℂ := fun ζ hζ => Classical.choose (hS_isolated ζ hζ)
  have hV_nhds : ∀ ζ (hζ : ζ ∈ S), V ζ hζ ∈ 𝓝 ζ :=
    fun ζ hζ => (Classical.choose_spec (hS_isolated ζ hζ)).1
  obtain ⟨t, hSt⟩ := hS_compact.elim_nhds_subcover' V hV_nhds
  refine (t.finite_toSet.image Subtype.val).subset ?_
  intro w hwS
  obtain ⟨⟨ζ, hζS⟩, hζt, hwV⟩ := Set.mem_iUnion₂.mp (hSt hwS)
  have hw_eq : w = ζ := (Classical.choose_spec (hS_isolated ζ hζS)).2 w hwV hwS
  exact ⟨⟨ζ, hζS⟩, hζt, hw_eq.symm⟩

private theorem multiset_prod_factor_of_card_le {r r' : ℝ} (hr : 0 < r) (hrr' : r < r')
    {U : Set ℂ} (hU : IsOpen U) (hsub' : Metric.ball (0 : ℂ) r' ⊆ U) :
    ∀ (N : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f U →
      (∀ w ∈ Metric.sphere (0 : ℂ) r, f w ≠ 0) →
      ∀ (hfin : ({w ∈ Metric.closedBall (0 : ℂ) r | f w = 0} : Set ℂ).Finite),
        hfin.toFinset.card ≤ N →
        ∃ Z : Multiset ℂ,
          (∀ α ∈ Z, α ∈ Metric.ball (0 : ℂ) r) ∧
          ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ w ∈ Metric.closedBall (0 : ℂ) r, h w ≠ 0) ∧
            ∀ w ∈ U, f w = h w * (Z.map (fun α => w - α)).prod := by
  intro N
  induction N with
  | zero =>
    intro f hf hsph hfin hcard
    have hempty : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨0, fun _ h => absurd h (Multiset.notMem_zero _), f, hf, fun w hw hw0 => ?_, ?_⟩
    · have : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hw, hw0⟩
      rw [hempty] at this
      exact Finset.notMem_empty w this
    · intro w _; simp
  | succ k ih =>
    intro f hf hsph hfin hcard
    by_cases hEmp : hfin.toFinset = ∅
    · refine ⟨0, fun _ h => absurd h (Multiset.notMem_zero _), f, hf, fun w hw hw0 => ?_, ?_⟩
      · have : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hw, hw0⟩
        rw [hEmp] at this
        exact Finset.notMem_empty w this
      · intro w _; simp
    · obtain ⟨α, hα_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      have hα_S : α ∈ Metric.closedBall (0 : ℂ) r ∧ f α = 0 := hfin.mem_toFinset.mp hα_mem
      have hα_ball : α ∈ Metric.ball (0 : ℂ) r := by
        have hle : dist α 0 ≤ r := Metric.mem_closedBall.mp hα_S.1
        have hne : dist α 0 ≠ r := fun heq => hsph α (Metric.mem_sphere.mpr heq) hα_S.2
        exact Metric.mem_ball.mpr (lt_of_le_of_ne hle hne)
      have hα_U : α ∈ U := hsub' (Metric.ball_subset_ball hrr'.le hα_ball)
      have hf_ball : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r') := hf.mono hsub'
      have hf_an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r') :=
        hf_ball.analyticOnNhd Metric.isOpen_ball
      have hα_ball' : α ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball hrr'.le hα_ball
      obtain ⟨p, hp⟩ := hf_an α hα_ball'
      have hp_ne : p ≠ 0 := by
        intro hp0
        have hev0 : f =ᶠ[𝓝 α] 0 := hp.locally_zero_iff.mpr hp0
        have hzero := hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) r').isPreconnected hα_ball' hev0
        have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) r' := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]
          exact hrr'
        have hfr_ne : f (r : ℂ) ≠ 0 :=
          hsph (r : ℂ) (by simp [abs_of_pos hr])
        exact hfr_ne (hzero hr_ball)
      let m : ℕ := p.order
      let f₁ : ℂ → ℂ := (Function.swap dslope α)^[m] f
      have hf₁_diff : DifferentiableOn ℂ f₁ U :=
        differentiableOn_iterate_dslope_of_mem hU hα_U m hf
      have hf_fac : ∀ w : ℂ, f w = (w - α) ^ m * f₁ w := fun w => by
        simpa [smul_eq_mul] using hp.eq_pow_order_mul_iterate_dslope w
      have hf₁_α : f₁ α ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
      have hf₁_sph : ∀ w ∈ Metric.sphere (0 : ℂ) r, f₁ w ≠ 0 := fun w hw hw0 => by
        apply hsph w hw
        rw [hf_fac w, hw0, mul_zero]
      have hfin₁ := zeroSet_closedBall_finite hr hrr' hU hsub' hf₁_diff hf₁_sph
      have hsub_fin : hfin₁.toFinset ⊆ hfin.toFinset.erase α := by
        intro w hw
        rw [hfin₁.mem_toFinset] at hw
        have hw_ne : w ≠ α := fun h => hf₁_α (h ▸ hw.2)
        refine Finset.mem_erase.mpr ⟨hw_ne, hfin.mem_toFinset.mpr ⟨hw.1, ?_⟩⟩
        rw [hf_fac w, hw.2, mul_zero]
      have hcard₁ : hfin₁.toFinset.card ≤ k := by
        have h1 : hfin₁.toFinset.card ≤ (hfin.toFinset.erase α).card :=
          Finset.card_le_card hsub_fin
        rw [Finset.card_erase_of_mem hα_mem] at h1
        omega
      obtain ⟨Z₁, hZ₁_ball, h, hh_diff, hh_nz, hf₁_eq⟩ :=
        ih hf₁_diff hf₁_sph hfin₁ hcard₁
      refine ⟨Multiset.replicate m α + Z₁, fun β hβ => ?_, h, hh_diff, hh_nz, fun w hwU => ?_⟩
      · rcases Multiset.mem_add.mp hβ with hrep | hZ₁
        · rw [Multiset.eq_of_mem_replicate hrep]
          exact hα_ball
        · exact hZ₁_ball β hZ₁
      · rw [hf_fac w, hf₁_eq w hwU, Multiset.map_add, Multiset.prod_add,
          Multiset.map_replicate, Multiset.prod_replicate]
        ring

private theorem hasDerivAt_multiset_prod_sub {r : ℝ} (Z : Multiset ℂ)
    (hZ : ∀ α ∈ Z, α ∈ Metric.ball (0 : ℂ) r) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) r) :
    HasDerivAt (fun ζ : ℂ => (Z.map (fun α => ζ - α)).prod)
      ((Z.map (fun α => w - α)).prod * (Z.map (fun α => (w - α)⁻¹)).sum) w := by
  induction Z using Multiset.induction_on with
  | empty =>
    simpa using hasDerivAt_const w (1 : ℂ)
  | @cons α Z' ih =>
    have hα_ball : α ∈ Metric.ball (0 : ℂ) r := hZ α (Multiset.mem_cons_self α Z')
    have ih' := ih (fun β hβ => hZ β (Multiset.mem_cons_of_mem hβ))
    have h1 : HasDerivAt (fun ζ : ℂ => ζ - α) 1 w := (hasDerivAt_id w).sub_const α
    have hmul := h1.mul ih'
    have hne : w - α ≠ 0 := by
      intro h0
      have heq : w = α := sub_eq_zero.mp h0
      have hwr : dist w 0 = r := Metric.mem_sphere.mp hw
      have hαr : dist α 0 < r := Metric.mem_ball.mp hα_ball
      linarith [heq ▸ hwr]
    have hsimp : (fun ζ : ℂ => ((α ::ₘ Z').map (fun β => ζ - β)).prod) =
        fun ζ : ℂ => (ζ - α) * (Z'.map (fun β => ζ - β)).prod := by
      funext ζ; simp
    rw [hsimp]
    convert hmul using 1
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    field_simp [hne]

theorem logDeriv_weighted_circleIntegral_eq_sum_roots {r : ℝ} (hr : 0 < r) {U : Set ℂ}
    (hU : IsOpen U) (hsub : Metric.closedBall (0 : ℂ) r ⊆ U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hsph : ∀ w ∈ Metric.sphere (0 : ℂ) r, g w ≠ 0) :
    ∃ Z : Multiset ℂ,
      (∀ α ∈ Z, α ∈ Metric.ball (0 : ℂ) r) ∧
      (∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ w ∈ Metric.closedBall (0 : ℂ) r, h w ≠ 0) ∧
        ∀ w ∈ U, g w = h w * (Z.map (fun α => w - α)).prod) ∧
      (∀ k : ℕ,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ w in C(0, r), w ^ k * (deriv g w / g w) = (Z.map (fun α => α ^ k)).sum) := by
  obtain ⟨r', hrr', hsub'⟩ := exists_radius_gt_ball_subset_open hr hU hsub
  have hfin := zeroSet_closedBall_finite hr hrr' hU hsub' hg hsph
  obtain ⟨Z, hZ_ball, h, hh_diff, hh_nz, hg_eq⟩ :=
    multiset_prod_factor_of_card_le hr hrr' hU hsub' hfin.toFinset.card hg hsph hfin le_rfl
  refine ⟨Z, hZ_ball, ⟨h, hh_diff, hh_nz, hg_eq⟩, fun k => ?_⟩
  let V : Set ℂ := {w ∈ U | h w ≠ 0}
  have hV_open : IsOpen V :=
    hh_diff.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hcb_V : Metric.closedBall (0 : ℂ) r ⊆ V := fun w hw => ⟨hsub hw, hh_nz w hw⟩
  have hh_diff_V : DifferentiableOn ℂ h V := hh_diff.mono (fun _ hw => hw.1)
  have hh_deriv_diff : DifferentiableOn ℂ (deriv h) V :=
    ((hh_diff_V.analyticOnNhd hV_open).deriv_of_isOpen hV_open).differentiableOn
  have hlogh_diff : DifferentiableOn ℂ (fun w : ℂ => w ^ k * (deriv h w / h w)) V :=
    (differentiableOn_id.pow k).mul (hh_deriv_diff.div hh_diff_V fun _ hw => hw.2)
  have hint_h_zero : (∮ w in C(0, r), w ^ k * (deriv h w / h w)) = 0 :=
    circleIntegral_eq_zero_of_closedBall hr.le (hlogh_diff.mono hcb_V)
  have hint_h_int : CircleIntegrable (fun w : ℂ => w ^ k * (deriv h w / h w)) 0 r :=
    (hlogh_diff.mono hcb_V).continuousOn.mono Metric.sphere_subset_closedBall |>.circleIntegrable hr.le
  have hlog_eq : ∀ w ∈ Metric.sphere (0 : ℂ) r,
      w ^ k * (deriv g w / g w) =
        w ^ k * (deriv h w / h w) + (Z.map (fun α => w ^ k * (w - α)⁻¹)).sum := by
    intro w hw
    have hw_U : w ∈ U := hsub (Metric.sphere_subset_closedBall hw)
    have hh_w : h w ≠ 0 := hh_nz w (Metric.sphere_subset_closedBall hw)
    have hP_deriv := hasDerivAt_multiset_prod_sub Z hZ_ball hw
    have hP_ne : (Z.map (fun α => w - α)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero ?_
      intro hmem
      rw [Multiset.mem_map] at hmem
      rcases hmem with ⟨α, hαZ, h0⟩
      have heq : w = α := sub_eq_zero.mp h0
      have hwr : dist w 0 = r := Metric.mem_sphere.mp hw
      have hαr : dist α 0 < r := Metric.mem_ball.mp (hZ_ball α hαZ)
      linarith [heq ▸ hwr]
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh_diff.differentiableAt (hU.mem_nhds hw_U)).hasDerivAt
    have hprod_at : HasDerivAt (fun ζ => h ζ * (Z.map (fun α => ζ - α)).prod)
        (deriv h w * (Z.map (fun α => w - α)).prod +
          h w * ((Z.map (fun α => w - α)).prod * (Z.map (fun α => (w - α)⁻¹)).sum)) w :=
      hh_at.mul hP_deriv
    have hev : g =ᶠ[𝓝 w] fun ζ => h ζ * (Z.map (fun α => ζ - α)).prod :=
      Filter.eventually_of_mem (hU.mem_nhds hw_U) fun ζ hζ => hg_eq ζ hζ
    have hderiv_g : deriv g w =
        deriv h w * (Z.map (fun α => w - α)).prod +
          h w * ((Z.map (fun α => w - α)).prod * (Z.map (fun α => (w - α)⁻¹)).sum) := by
      rw [hev.deriv_eq, hprod_at.deriv]
    have hdiv_g : deriv g w / g w = deriv h w / h w + (Z.map (fun α => (w - α)⁻¹)).sum := by
      rw [hderiv_g, hg_eq w hw_U]
      field_simp [hh_w, hP_ne]
    rw [hdiv_g, mul_add, ← Multiset.sum_map_mul_left]
  have hint_alpha : ∀ α ∈ Metric.ball (0 : ℂ) r,
      CircleIntegrable (fun w : ℂ => w ^ k * (w - α)⁻¹) 0 r ∧
      (∮ w in C(0, r), w ^ k * (w - α)⁻¹) = α ^ k * (2 * (Real.pi : ℂ) * Complex.I) := by
    intro α hα
    have hne_sph : ∀ w ∈ Metric.sphere (0 : ℂ) r, w - α ≠ 0 := fun w hw h0 => by
      have heq : w = α := sub_eq_zero.mp h0
      have hwr : dist w 0 = r := Metric.mem_sphere.mp hw
      have hαr : dist α 0 < r := Metric.mem_ball.mp hα
      linarith [heq ▸ hwr]
    have hcont : ContinuousOn (fun w : ℂ => w ^ k * (w - α)⁻¹) (Metric.sphere (0 : ℂ) r) :=
      (continuous_id.pow k).continuousOn.mul
        ((continuous_id.sub continuous_const).continuousOn.inv₀ hne_sph)
    have hci : CircleIntegrable (fun w : ℂ => w ^ k * (w - α)⁻¹) 0 r :=
      hcont.circleIntegrable hr.le
    refine ⟨hci, ?_⟩
    let Q : ℂ → ℂ := fun w => ∑ j ∈ Finset.range k, w ^ j * α ^ (k - 1 - j)
    have hQ_diff : DifferentiableOn ℂ Q (Metric.closedBall (0 : ℂ) r) := fun w _ =>
      (DifferentiableAt.fun_sum fun j _ =>
        ((differentiableAt_id.pow j).mul_const _)).differentiableWithinAt
    have hQ_zero : (∮ w in C(0, r), Q w) = 0 := circleIntegral_eq_zero_of_closedBall hr.le hQ_diff
    have hQ_ci : CircleIntegrable Q 0 r :=
      (hQ_diff.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hr.le
    have hP_cont : ContinuousOn (fun w : ℂ => α ^ k * (w - α)⁻¹) (Metric.sphere (0 : ℂ) r) :=
      continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.inv₀ hne_sph)
    have hP_ci : CircleIntegrable (fun w : ℂ => α ^ k * (w - α)⁻¹) 0 r :=
      hP_cont.circleIntegrable hr.le
    have hsplit : ∀ w ∈ Metric.sphere (0 : ℂ) r,
        w ^ k * (w - α)⁻¹ = Q w + α ^ k * (w - α)⁻¹ := by
      intro w hw
      have hne := hne_sph w hw
      have hgeom : (w - α) * Q w = w ^ k - α ^ k := (Commute.all w α).mul_geom_sum₂ k
      apply mul_right_cancel₀ hne
      calc (w ^ k * (w - α)⁻¹) * (w - α) = w ^ k := inv_mul_cancel_right₀ hne _
        _ = (w ^ k - α ^ k) + α ^ k := by ring
        _ = (w - α) * Q w + α ^ k := by rw [hgeom]
        _ = (Q w + α ^ k * (w - α)⁻¹) * (w - α) := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]; ring
    have hint_eq : (∮ w in C(0, r), w ^ k * (w - α)⁻¹) =
        (∮ w in C(0, r), Q w) + (∮ w in C(0, r), α ^ k * (w - α)⁻¹) := by
      rw [← circleIntegral.integral_add hQ_ci hP_ci]
      exact circleIntegral.integral_congr hr.le hsplit
    rw [hint_eq, hQ_zero, zero_add, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball hα]
  have hint_multiset : ∀ M : Multiset ℂ, (∀ α ∈ M, α ∈ Metric.ball (0 : ℂ) r) →
      CircleIntegrable (fun w : ℂ => (M.map (fun α => w ^ k * (w - α)⁻¹)).sum) 0 r ∧
      (∮ w in C(0, r), (M.map (fun α => w ^ k * (w - α)⁻¹)).sum) =
        (M.map (fun α => α ^ k)).sum * (2 * (Real.pi : ℂ) * Complex.I) := by
    intro M
    induction M using Multiset.induction_on with
    | empty =>
      intro _
      refine ⟨by simp, ?_⟩
      simp only [Multiset.map_zero, Multiset.sum_zero, zero_mul]
      exact circleIntegral_eq_zero_of_closedBall hr.le (differentiableOn_const (0 : ℂ))
    | @cons α M' ih =>
      intro hM
      have hα := hM α (Multiset.mem_cons_self α M')
      obtain ⟨hα_ci, hα_int⟩ := hint_alpha α hα
      obtain ⟨hM'_ci, hM'_int⟩ := ih fun β hβ => hM β (Multiset.mem_cons_of_mem hβ)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      refine ⟨hα_ci.add hM'_ci, ?_⟩
      rw [circleIntegral.integral_add hα_ci hM'_ci, hα_int, hM'_int, add_mul]
  obtain ⟨hZ_ci, hZ_int⟩ := hint_multiset Z hZ_ball
  have hint_full : (∮ w in C(0, r), w ^ k * (deriv g w / g w)) =
      (Z.map (fun α => α ^ k)).sum * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc (∮ w in C(0, r), w ^ k * (deriv g w / g w))
        = ∮ w in C(0, r),
            (w ^ k * (deriv h w / h w) + (Z.map (fun α => w ^ k * (w - α)⁻¹)).sum) :=
          circleIntegral.integral_congr hr.le hlog_eq
      _ = (∮ w in C(0, r), w ^ k * (deriv h w / h w)) +
            ∮ w in C(0, r), (Z.map (fun α => w ^ k * (w - α)⁻¹)).sum :=
          circleIntegral.integral_add hint_h_int hZ_ci
      _ = 0 + (Z.map (fun α => α ^ k)).sum * (2 * (Real.pi : ℂ) * Complex.I) := by
          rw [hint_h_zero, hZ_int]
      _ = (Z.map (fun α => α ^ k)).sum * (2 * (Real.pi : ℂ) * Complex.I) := zero_add _
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [hint_full, mul_left_comm, inv_mul_cancel₀ h2piI, mul_one]

/-! ### 5. Weierstrass Preparation Theorems -/

private theorem holoGerm_eq_zero_of_mul_eq_zero_of_ne_zero {m : ℕ}
    {a b : HoloGerm m} (hab : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  have hmul : (fun z => a.repFn z * b.repFn z) =ᶠ[𝓝 (0 : Cn m)] 0 := by
    rw [← Filter.Germ.coe_eq, Filter.Germ.coe_zero]
    have h1 : (a * b).1 = (0 : Filter.Germ (𝓝 (0 : Cn m)) ℂ) := congrArg Subtype.val hab
    rw [← h1]
    change (↑(fun z => a.repFn z * b.repFn z) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = a.1 * b.1
    rw [← a.coe_repFn, ← b.coe_repFn]
    exact (Filter.Germ.coe_mul a.repFn b.repFn).symm
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp hmul
  have hV_mem : a.repDom ∩ b.repDom ∩ U ∈ 𝓝 (0 : Cn m) :=
    Filter.inter_mem (Filter.inter_mem (a.isOpen_repDom.mem_nhds a.zero_mem_repDom)
      (b.isOpen_repDom.mem_nhds b.zero_mem_repDom)) hU_nhds
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hV_mem
  have hb_diff : DifferentiableOn ℂ b.repFn (Metric.ball (0 : Cn m) R) :=
    b.differentiableOn_repFn.mono fun z hz => (hball hz).1.2
  have ha_diff : DifferentiableOn ℂ a.repFn (Metric.ball (0 : Cn m) R) :=
    a.differentiableOn_repFn.mono fun z hz => (hball hz).1.1
  have ha_zero_ball : ∀ z ∈ Metric.ball (0 : Cn m) R, a.repFn z = 0 := by
    intro z hz
    by_contra haz
    have ha_cont : ContinuousAt a.repFn z :=
      ha_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
    have hb_ev0 : b.repFn =ᶠ[𝓝 z] 0 := by
      refine Filter.eventually_of_mem
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz) (ha_cont.eventually_ne haz)) ?_
      intro w ⟨hwB, haw⟩
      have hmul_w : a.repFn w * b.repFn w = 0 := hU_eq w (hball hwB).2
      exact (mul_eq_zero.mp hmul_w).resolve_left haw
    have hb_all0 := holo_eqOn_zero_of_convex Metric.isOpen_ball (convex_ball (0 : Cn m) R)
      hb_diff hz hb_ev0
    apply hb
    ext1
    rw [← b.coe_repFn]
    change (↑b.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(0 : Cn m → ℂ)
    rw [Filter.Germ.coe_eq]
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Cn m) hR) hb_all0
  ext1
  rw [← a.coe_repFn]
  change (↑a.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(0 : Cn m → ℂ)
  rw [Filter.Germ.coe_eq]
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Cn m) hR) ha_zero_ball

private theorem polyToHoloGerm_ne_zero_of_distinguished {n : ℕ} {W : Polynomial (HoloGerm n)}
    (hW : IsDistinguishedPoly W) : polyToHoloGerm n W ≠ 0 := by
  intro h0
  have hev := polyToHoloGerm_eval_zero_left hW
  have h0ev : (fun w : ℂ => (polyToHoloGerm n W).repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hrep : (polyToHoloGerm n W).repFn =ᶠ[𝓝 (0 : Cn (n + 1))] 0 := by
      rw [← Filter.Germ.coe_eq, (polyToHoloGerm n W).coe_repFn, h0]; rfl
    exact (tendsto_joinLast_zero n).eventually hrep
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hev.symm.trans h0ev)
  have hw_mem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have hpow0 : (((r / 2 : ℝ) : ℂ)) ^ W.natDegree = 0 := hball hw_mem
  exact pow_ne_zero W.natDegree (Complex.ofReal_ne_zero.mpr (half_pos hr).ne') hpow0

private theorem natDegree_eq_of_isRegularInLast {n s : ℕ} {f u : HoloGerm (n + 1)}
    {W : Polynomial (HoloGerm n)} (hf : IsRegularInLast f s) (hu : IsUnit u)
    (hW : IsDistinguishedPoly W) (heq : f = u * polyToHoloGerm n W) :
    W.natDegree = s := by
  have hj0 : joinLast (0 : Cn n) 0 = 0 := by
    apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
  have hu_an : AnalyticAt ℂ (fun w : ℂ => u.repFn (joinLast 0 w)) 0 := by
    have hopen : IsOpen ((fun w : ℂ => joinLast (0 : Cn n) w) ⁻¹' u.repDom) :=
      u.isOpen_repDom.preimage (differentiable_joinLast_zero n).continuous
    have h0mem : (0 : ℂ) ∈ (fun w : ℂ => joinLast (0 : Cn n) w) ⁻¹' u.repDom := by
      change joinLast (0 : Cn n) 0 ∈ u.repDom
      rw [hj0]
      exact u.zero_mem_repDom
    have hdiff : DifferentiableOn ℂ (fun w : ℂ => u.repFn (joinLast 0 w))
        ((fun w : ℂ => joinLast (0 : Cn n) w) ⁻¹' u.repDom) :=
      u.differentiableOn_repFn.comp (differentiable_joinLast_zero n).differentiableOn (fun _ hw => hw)
    exact (hdiff.analyticOnNhd hopen) 0 h0mem
  have hu0 : u.repFn (joinLast 0 0) ≠ 0 := by
    rw [hj0, repFn_zero_eq_eval0 u]
    exact (isUnit_iff_eval0_ne_zero u).mp hu
  have hmul_slice : (fun w : ℂ => f.repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)]
      fun w => w ^ W.natDegree * u.repFn (joinLast 0 w) := by
    have h1 : (fun w : ℂ => f.repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)]
        fun w => u.repFn (joinLast 0 w) * (polyToHoloGerm n W).repFn (joinLast 0 w) := by
      rw [heq]
      exact (tendsto_joinLast_zero n).eventually (repFn_mul_eventuallyEq u (polyToHoloGerm n W))
    have h2 := polyToHoloGerm_eval_zero_left hW
    refine h1.trans (h2.mono fun w hw => ?_)
    dsimp only at hw ⊢
    rw [hw, mul_comm]
  exact eq_of_isRegularInLast_of_pow_mul hf hu_an hu0 hmul_slice

private noncomputable def esymmSeq {n : ℕ} (p : ℕ → Cn n → ℂ) : ℕ → Cn n → ℂ
  | 0, _ => 1
  | k + 1, z' =>
    ((k + 1 : ℂ))⁻¹ * ((-1) ^ (k + 2) *
      ∑ i ∈ (Finset.range (k + 1)).attach,
        (-1) ^ (i : ℕ) * esymmSeq p i z' * p (k + 1 - i) z')
termination_by k => k
decreasing_by
  exact Finset.mem_range.mp i.2

private theorem esymmSeq_zero {n : ℕ} (p : ℕ → Cn n → ℂ) (z' : Cn n) :
    esymmSeq p 0 z' = 1 := by
  simp [esymmSeq]

private theorem esymmSeq_succ {n : ℕ} (p : ℕ → Cn n → ℂ) (k : ℕ) (z' : Cn n) :
    esymmSeq p (k + 1) z' = ((k + 1 : ℂ))⁻¹ * ((-1) ^ (k + 2) *
      ∑ i ∈ Finset.range (k + 1), (-1) ^ i * esymmSeq p i z' * p (k + 1 - i) z') := by
  rw [esymmSeq]
  congr 2
  exact Finset.sum_attach (Finset.range (k + 1))
    (fun i => (-1) ^ i * esymmSeq p i z' * p (k + 1 - i) z')

private theorem differentiableOn_esymmSeq {n : ℕ} {p : ℕ → Cn n → ℂ} {D' : Set (Cn n)}
    (hp : ∀ m, 1 ≤ m → DifferentiableOn ℂ (p m) D') :
    ∀ k : ℕ, DifferentiableOn ℂ (esymmSeq p k) D'
  | 0 => by
      rw [show esymmSeq p 0 = fun _ => (1 : ℂ) from funext (esymmSeq_zero p)]
      exact differentiableOn_const (1 : ℂ)
  | k + 1 => by
      have ih : ∀ i ≤ k, DifferentiableOn ℂ (esymmSeq p i) D' := fun i _ =>
        differentiableOn_esymmSeq hp i
      have hfn : esymmSeq p (k + 1) = fun x =>
          ((k + 1 : ℂ))⁻¹ * ((-1) ^ (k + 2) *
            ∑ i ∈ Finset.range (k + 1), (-1) ^ i * esymmSeq p i x * p (k + 1 - i) x) :=
        funext fun x => esymmSeq_succ p k x
      rw [hfn]
      intro z' hz'
      refine DifferentiableWithinAt.const_mul ?_ _
      refine DifferentiableWithinAt.const_mul ?_ _
      refine DifferentiableWithinAt.fun_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp hi
      have hm_pos : 1 ≤ k + 1 - i := by omega
      exact ((ih i hi_le z' hz').const_mul _).mul (hp (k + 1 - i) hm_pos z' hz')

private theorem esymmSeq_zero_of_pos {n : ℕ} {p : ℕ → Cn n → ℂ}
    (hp0 : ∀ m, 1 ≤ m → p m 0 = 0) :
    ∀ k : ℕ, 1 ≤ k → esymmSeq p k 0 = 0
  | 0, hk => absurd hk (by decide)
  | k + 1, _ => by
      rw [esymmSeq_succ]
      have hsum0 : ∑ i ∈ Finset.range (k + 1),
          (-1) ^ i * esymmSeq p i 0 * p (k + 1 - i) 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [hp0 (k + 1 - i) (by omega), mul_zero]
      rw [hsum0, mul_zero, mul_zero]

private theorem esymmSeq_eq_multiset_esymm {n : ℕ} {p : ℕ → Cn n → ℂ} {z' : Cn n}
    {Z : Multiset ℂ} (hpZ : ∀ m : ℕ, 1 ≤ m → p m z' = (Z.map (fun α => α ^ m)).sum) :
    ∀ k : ℕ, esymmSeq p k z' = Z.esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [esymmSeq_zero]; simp
    | succ m =>
      obtain ⟨l, rfl⟩ := Quotient.exists_rep Z
      let r : Fin l.length → ℂ := fun i => l[i]
      have hmult : (Finset.univ.val.map r) = (l : Multiset ℂ) := by
        rw [Fin.univ_def]
        change ((List.finRange l.length).map (fun i => l[i]) : Multiset ℂ) = l
        have hl : (List.finRange l.length).map (fun i => l[i]) = l := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp
        rw [hl]
      have hnew := congrArg (MvPolynomial.aeval r) (MvPolynomial.mul_esymm_eq_sum (Fin l.length) ℂ (m + 1))
      have haeval_esymm : ∀ j : ℕ, MvPolynomial.aeval r (MvPolynomial.esymm (Fin l.length) ℂ j) =
          (l : Multiset ℂ).esymm j := fun j => by
        rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hmult]
      have haeval_psum : ∀ j : ℕ, 1 ≤ j →
          MvPolynomial.aeval r (MvPolynomial.psum (Fin l.length) ℂ j) = p j z' := fun j hj => by
        rw [MvPolynomial.psum, map_sum]
        simp only [map_pow, MvPolynomial.aeval_X]
        rw [hpZ j hj]
        change ∑ i : Fin l.length, l[i] ^ j =
          ((l.map (fun α => α ^ j) : List ℂ) : Multiset ℂ).sum
        rw [Finset.sum_eq_multiset_sum, Fin.univ_def]
        change ((List.finRange l.length).map (fun i => l[i] ^ j) : Multiset ℂ).sum =
          ((l.map (fun α => α ^ j) : List ℂ) : Multiset ℂ).sum
        have hl : (List.finRange l.length).map (fun i => l[i] ^ j) = l.map (fun α => α ^ j) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp
        rw [hl]
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, haeval_esymm] at hnew
      have hsum_eq : (∑ a ∈ (@Finset.HasAntidiagonal.antidiagonal ℕ _ Finset.Nat.instHasAntidiagonal (m + 1)) with a.1 < m + 1,
          (-1 : ℂ) ^ a.1 * (l : Multiset ℂ).esymm a.1 *
            MvPolynomial.aeval r (MvPolynomial.psum (Fin l.length) ℂ a.2)) =
          ∑ i ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ i * esymmSeq p i z' * p (m + 1 - i) z' := by
        refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter] at ha
          exact Finset.mem_range.mpr ha.2
        · intro a ha b hb hab
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
          ext
          · exact hab
          · have ha1 : a.1 + a.2 = m + 1 := ha.1
            have hb1 : b.1 + b.2 = m + 1 := hb.1
            omega
        · intro i hi
          rw [Finset.mem_range] at hi
          refine ⟨(i, m + 1 - i), Finset.mem_filter.mpr
            ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), hi⟩, rfl⟩
        · intro a ha
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
          have ha2 : 1 ≤ a.2 := by omega
          have hsub : m + 1 - a.1 = a.2 := by omega
          rw [ih a.1 ha.2, hsub, haeval_psum a.2 ha2]
          rfl
      rw [hsum_eq] at hnew
      have hm1 : (m + 1 : ℂ) ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hpow : (-1 : ℂ) ^ (m + 1 + 1) = (-1 : ℂ) ^ (m + 2) := rfl
      rw [hpow] at hnew
      rw [esymmSeq_succ, ← hnew]
      field_simp [hm1]
      rw [Nat.cast_succ]
      rfl

private theorem poly_eval_eq_prod_sub_of_esymm {s : ℕ} (Z : Multiset ℂ) (hcard : Z.card = s)
    (w : ℂ) :
    w ^ s + ∑ j ∈ Finset.range s, ((-1) ^ (s - j) * Z.esymm (s - j)) * w ^ j =
      (Z.map (fun α => w - α)).prod := by
  let P : Polynomial ℂ := (Z.map (fun α => Polynomial.X - Polynomial.C α)).prod
  have hP_eval : P.eval w = (Z.map (fun α => w - α)).prod := by
    simp only [P, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_apply]
    simp
  rw [← hP_eval]
  have hP_monic : P.Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ =>
    Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = s := by
    dsimp only [P]
    rw [Polynomial.natDegree_multiset_prod_of_monic _ fun f hf => by
      rcases Multiset.mem_map.mp hf with ⟨α, _, rfl⟩
      exact Polynomial.monic_X_sub_C α]
    simp [hcard]
  have hP_sum := P.as_sum_range' (n := s + 1) (by omega)
  conv_rhs => rw [hP_sum, Polynomial.eval_finsetSum, Finset.sum_range_succ, add_comm]
  congr 1
  · have hcoeff_s : P.coeff s = 1 := by
      rw [← hP_deg]
      exact hP_monic.coeff_natDegree
    rw [Polynomial.eval_monomial, hcoeff_s, one_mul]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hcoeff_j := Multiset.prod_X_sub_C_coeff Z (k := j) (hcard ▸ hj.le)
    rw [Polynomial.eval_monomial]
    rw [show P.coeff j = (Z.map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff j from rfl,
      ← hcard, hcoeff_j]

private theorem germ_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → HoloGerm (n + 1))
    (f : ι → Cn (n + 1) → ℂ)
    (hg : ∀ i ∈ s, (g i).1 = (↑(f i) : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ)) :
    (∑ i ∈ s, g i).1 = (↑(fun z => ∑ i ∈ s, f i z) : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    change (g i).1 + (∑ j ∈ t, g j).1 = _
    rw [hg i (Finset.mem_insert_self i t),
      ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)), ← Filter.Germ.coe_add]
    refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => ?_)
    exact (Finset.sum_insert (f := fun j => f j z) hi).symm

private theorem polyToHoloGerm_repFn_eventuallyEq {n s : ℕ} {W : Polynomial (HoloGerm n)}
    (hW : IsDistinguishedPoly W) (hdeg : W.natDegree = s) :
    (polyToHoloGerm n W).repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
      fun z : Cn (n + 1) => (lastCoord n z) ^ s +
        ∑ j ∈ Finset.range s, (W.coeff j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j := by
  have hW_sum : W = Polynomial.X ^ s +
      ∑ j ∈ Finset.range s, Polynomial.C (W.coeff j) * Polynomial.X ^ j := by
    conv_lhs => rw [W.as_sum_range' (n := s + 1) (by omega), Finset.sum_range_succ, add_comm]
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    rw [← hdeg, hW.monic.coeff_natDegree, map_one, one_mul]
  have hpoly_eq : polyToHoloGerm n W = lastVarGerm n ^ s +
      ∑ j ∈ Finset.range s, embedHoloGerm n (W.coeff j) * lastVarGerm n ^ j := by
    conv_lhs => rw [hW_sum]
    change Polynomial.eval₂ (embedHoloGerm n).toRingHom (lastVarGerm n)
        (Polynomial.X ^ s + ∑ j ∈ Finset.range s, Polynomial.C (W.coeff j) * Polynomial.X ^ j) = _
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rfl
  have hlast_ev : (lastVarGerm n).1 = (↑(lastCoord n) : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) := rfl
  have hpow_ev : ∀ k : ℕ, (lastVarGerm n ^ k : HoloGerm (n + 1)).1 =
      ↑(fun z : Cn (n + 1) => (lastCoord n z) ^ k) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (lastVarGerm n ^ k).1 * (lastVarGerm n).1 = _
      rw [ih, hlast_ev, ← Filter.Germ.coe_mul]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => (pow_succ _ _).symm)
  have hterm_ev : ∀ j ∈ Finset.range s,
      (embedHoloGerm n (W.coeff j) * lastVarGerm n ^ j).1 =
        ↑(fun z : Cn (n + 1) => (W.coeff j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) := by
    intro j _
    change (embedHoloGerm n (W.coeff j)).1 * (lastVarGerm n ^ j).1 = _
    have h1 : (embedHoloGerm n (W.coeff j)).1 =
        ↑(fun z : Cn (n + 1) => (W.coeff j).repFn (splitLeft n 1 z)) := rfl
    rw [h1, hpow_ev j, ← Filter.Germ.coe_mul]
    rfl
  have hsum_ev := germ_finset_sum (Finset.range s)
    (fun j => embedHoloGerm n (W.coeff j) * lastVarGerm n ^ j)
    (fun j z => (W.coeff j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) hterm_ev
  rw [← Filter.Germ.coe_eq, (polyToHoloGerm n W).coe_repFn, hpoly_eq]
  change (lastVarGerm n ^ s).1 +
      (∑ j ∈ Finset.range s, embedHoloGerm n (W.coeff j) * lastVarGerm n ^ j).1 = _
  rw [hpow_ev s, hsum_ev, ← Filter.Germ.coe_add]
  rfl

private theorem weierstrass_prep_existence_of_regular {n s : ℕ} {f : HoloGerm (n + 1)}
    (hf : IsRegularInLast f s) :
    ∃ (u : HoloGerm (n + 1)) (W : Polynomial (HoloGerm n)),
      IsUnit u ∧ IsDistinguishedPoly W ∧ f = u * polyToHoloGerm n W := by
  classical
  cases s with
  | zero =>
    have hf0 : f.eval0 ≠ 0 := by
      have hrep0 : f.repFn (joinLast 0 0) ≠ 0 := by
        simpa [iteratedDeriv_zero] using hf.2
      have hj0 : joinLast (0 : Cn n) 0 = 0 := by
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      rw [hj0, repFn_zero_eq_eval0 f] at hrep0
      exact hrep0
    refine ⟨f, 1, (isUnit_iff_eval0_ne_zero f).mpr hf0, ?_, ?_⟩
    · exact ⟨{ mem := fun hj => absurd hj (by simp) }, Polynomial.monic_one⟩
    · simp
  | succ m =>
    obtain ⟨ρ', r_n, R_n, c, hρ', hr_n, hrR, hc, hpoly_sub, hsph_bd, hg₀_zero⟩ :=
      exists_polydisc_nonzero_sphere_of_isRegularInLast hf
    let D' : Set (Cn n) := openPolydisc (0 : Cn n) ρ'
    let U : Set ℂ := Metric.ball (0 : ℂ) R_n
    have hD'_open : IsOpen D' := isOpen_openPolydisc 0 ρ'
    have hD'_conv : Convex ℝ D' := fun y hy z hz a b ha hb hab k => by
      have hdiff : (a • y + b • z) k - (0 : Cn n) k = a • (y k - 0) + b • (z k - 0) := by
        simp [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
      rw [hdiff]
      calc ‖a • (y k - 0) + b • (z k - 0)‖
          ≤ ‖a • (y k - 0)‖ + ‖b • (z k - 0)‖ := norm_add_le _ _
        _ = a * ‖y k‖ + b * ‖z k‖ := by
            simp [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < a * ρ' k + b * ρ' k := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              subst hb1; simpa using hz k
            · have h1 := mul_lt_mul_of_pos_left (by simpa [openPolydisc] using hy k) ha_pos
              have h2 := mul_le_mul_of_nonneg_left (by simpa [openPolydisc] using (hz k).le) hb
              linarith
        _ = ρ' k := by rw [← add_mul, hab, one_mul]
    have hD'_pre : IsPreconnected D' := hD'_conv.isPreconnected
    have h0D' : (0 : Cn n) ∈ D' := self_mem_openPolydisc 0 hρ'
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hcb_U : Metric.closedBall (0 : ℂ) r_n ⊆ U := Metric.closedBall_subset_ball hrR
    let F : ℂ × Cn n → ℂ := fun p => f.repFn (joinLast p.2 p.1)
    have hF_diff : DifferentiableOn ℂ F (U ×ˢ D') := by
      refine f.differentiableOn_repFn.comp (differentiable_joinLast n).differentiableOn ?_
      rintro ⟨w, z'⟩ ⟨hw, hz'⟩
      apply hpoly_sub
      rw [joinLast_mem_openPolydisc_iff]
      exact ⟨hz', by simpa [U, Metric.mem_ball, dist_zero_right] using hw⟩
    have hF_slice : ∀ z' ∈ D', DifferentiableOn ℂ (fun w => F (w, z')) U := fun z' hz' =>
      hF_diff.comp (differentiable_id.prodMk (differentiable_const z')).differentiableOn
        fun _ hw => ⟨hw, hz'⟩
    have hF_sph : ∀ z' ∈ D', ∀ w ∈ Metric.sphere (0 : ℂ) r_n, F (w, z') ≠ 0 := fun z' hz' w hw h0 => by
      have := hsph_bd z' hz' w hw
      rw [show f.repFn (joinLast z' w) = F (w, z') from rfl, h0, norm_zero] at this
      linarith
    have hroots : ∀ z' ∈ D', ∃ Z : Multiset ℂ,
        (∀ α ∈ Z, α ∈ Metric.ball (0 : ℂ) r_n) ∧
        (∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ w ∈ Metric.closedBall (0 : ℂ) r_n, h w ≠ 0) ∧
          ∀ w ∈ U, F (w, z') = h w * (Z.map (fun α => w - α)).prod) ∧
        (∀ k : ℕ,
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∮ w in C(0, r_n), w ^ k * (deriv (fun ζ => F (ζ, z')) w / F (w, z')) =
              (Z.map (fun α => α ^ k)).sum) := fun z' hz' =>
      logDeriv_weighted_circleIntegral_eq_sum_roots hr_n hU_open hcb_U (hF_slice z' hz') (hF_sph z' hz')
    let Zfn : Cn n → Multiset ℂ := fun z' =>
      if hz' : z' ∈ D' then Classical.choose (hroots z' hz') else 0
    have hZfn_spec : ∀ z' ∈ D',
        (∀ α ∈ Zfn z', α ∈ Metric.ball (0 : ℂ) r_n) ∧
        (∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ w ∈ Metric.closedBall (0 : ℂ) r_n, h w ≠ 0) ∧
          ∀ w ∈ U, F (w, z') = h w * (Zfn z' |>.map (fun α => w - α)).prod) ∧
        (∀ k : ℕ,
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∮ w in C(0, r_n), w ^ k * (deriv (fun ζ => F (ζ, z')) w / F (w, z')) =
              ((Zfn z').map (fun α => α ^ k)).sum) := fun z' hz' => by
      simpa [Zfn, hz'] using Classical.choose_spec (hroots z' hz')
    let powerSumFn : ℕ → Cn n → ℂ := fun k z' =>
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(0, r_n), w ^ k * (deriv (fun ζ => F (ζ, z')) w / F (w, z'))
    have hpowerSum_holo : ∀ k : ℕ, DifferentiableOn ℂ (powerSumFn k) D' := by
      intro k z₀' hz₀'
      have hstep_w : ∀ w : ℂ, ∃ η : ℝ, 0 < η ∧
          (w ∈ Metric.sphere (0 : ℂ) r_n →
            Metric.ball w η ×ˢ Metric.ball z₀' η ⊆ U ×ˢ D' ∧
            ∀ p ∈ Metric.ball w η ×ˢ Metric.ball z₀' η, F p ≠ 0) := by
        intro w
        by_cases hw : w ∈ Metric.sphere (0 : ℂ) r_n
        · have hmem : (w, z₀') ∈ U ×ˢ D' := ⟨hcb_U (Metric.sphere_subset_closedBall hw), hz₀'⟩
          obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.isOpen_iff.mp (hU_open.prod hD'_open) (w, z₀') hmem
          have hF_cont : ContinuousAt F (w, z₀') :=
            hF_diff.continuousOn.continuousAt ((hU_open.prod hD'_open).mem_nhds hmem)
          have hF_ne0 : F (w, z₀') ≠ 0 := hF_sph z₀' hz₀' w hw
          obtain ⟨η₂, hη₂, hη₂_ne⟩ := Metric.mem_nhds_iff.mp (hF_cont.eventually_ne hF_ne0)
          refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun _ => ⟨?_, ?_⟩⟩
          · intro p hp
            apply hη₁_sub
            rw [← ball_prod_same]
            exact Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
              (Metric.ball_subset_ball (min_le_left _ _)) hp
          · intro p hp
            apply hη₂_ne
            rw [← ball_prod_same]
            exact Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _))
              (Metric.ball_subset_ball (min_le_right _ _)) hp
        · exact ⟨1, one_pos, fun h => False.elim (hw h)⟩
      choose η hη_pos hη_prop using hstep_w
      obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_sphere (0 : ℂ) r_n).elim_finite_subcover_image
        (fun w _ => Metric.isOpen_ball)
        (fun w hw => Set.mem_biUnion hw (Metric.mem_ball_self (hη_pos w)))
      let ts : Finset ℂ := ht_fin.toFinset
      have hts_ne : ts.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hmem := ht_cov (by simp [abs_of_pos hr_n] :
          (r_n : ℂ) ∈ Metric.sphere (0 : ℂ) r_n)
        simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨w, hw, _⟩
        have : w ∈ ts := ht_fin.mem_toFinset.mpr hw
        rw [hemp] at this
        exact Finset.notMem_empty w this
      set η₀ : ℝ := ts.inf' hts_ne η
      have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hts_ne).mpr fun w _ => hη_pos w
      let Uζ : Set ℂ := ⋃ w ∈ ts, Metric.ball w (η w)
      have hUζ_open : IsOpen Uζ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hsph_Uζ : Metric.sphere (0 : ℂ) r_n ⊆ Uζ := fun w hw => by
        obtain ⟨wᵢ, hwᵢt, hwwᵢ⟩ := Set.mem_iUnion₂.mp (ht_cov hw)
        exact Set.mem_biUnion (ht_fin.mem_toFinset.mpr hwᵢt) hwwᵢ
      let D₀ : Set (Cn n) := Metric.ball z₀' η₀
      have hD₀_open : IsOpen D₀ := Metric.isOpen_ball
      have hUζD₀_sub : Uζ ×ˢ D₀ ⊆ U ×ˢ D' := by
        rintro ⟨w, z'⟩ ⟨hw, hz'⟩
        rcases Set.mem_iUnion₂.mp hw with ⟨wᵢ, hwᵢ_ts, hwwᵢ⟩
        have hwᵢ_sph : wᵢ ∈ Metric.sphere (0 : ℂ) r_n := ht_sub (ht_fin.mem_toFinset.mp hwᵢ_ts)
        have hz'_ball : z' ∈ Metric.ball z₀' (η wᵢ) :=
          Metric.ball_subset_ball (Finset.inf'_le η hwᵢ_ts) hz'
        exact (hη_prop wᵢ hwᵢ_sph).1 ⟨hwwᵢ, hz'_ball⟩
      have hUζD₀_ne : ∀ p ∈ Uζ ×ˢ D₀, F p ≠ 0 := by
        rintro ⟨w, z'⟩ ⟨hw, hz'⟩
        rcases Set.mem_iUnion₂.mp hw with ⟨wᵢ, hwᵢ_ts, hwwᵢ⟩
        have hwᵢ_sph : wᵢ ∈ Metric.sphere (0 : ℂ) r_n := ht_sub (ht_fin.mem_toFinset.mp hwᵢ_ts)
        have hz'_ball : z' ∈ Metric.ball z₀' (η wᵢ) :=
          Metric.ball_subset_ball (Finset.inf'_le η hwᵢ_ts) hz'
        exact (hη_prop wᵢ hwᵢ_sph).2 (w, z') ⟨hwwᵢ, hz'_ball⟩
      have hF'_diff : DifferentiableOn ℂ
          (fun p : ℂ × Cn n => deriv (fun ζ => F (ζ, p.2)) p.1) (Uζ ×ˢ D₀) := by
        have hd1 := differentiableOn_iteratedDeriv_prod hU_open hD'_open hF_diff 1
        refine (hd1.mono hUζD₀_sub).congr fun p _ => ?_
        rw [iteratedDeriv_one]
      let g_num : ℂ × Cn n → ℂ := fun p =>
        p.1 ^ (k + 1) * (deriv (fun ζ => F (ζ, p.2)) p.1 / F p)
      have hg_num_diff : DifferentiableOn ℂ g_num (Uζ ×ˢ D₀) := by
        have hfst_diff : DifferentiableOn ℂ (fun p : ℂ × Cn n => p.1 ^ (k + 1)) (Uζ ×ˢ D₀) :=
          ((differentiable_fst : Differentiable ℂ (fun p : ℂ × Cn n => p.1)).pow (k + 1)).differentiableOn
        have hfrac_diff : DifferentiableOn ℂ (fun p : ℂ × Cn n => deriv (fun ζ => F (ζ, p.2)) p.1 / F p)
            (Uζ ×ˢ D₀) := by
          have heq : (fun q : ℂ × Cn n => deriv (fun ζ => F (ζ, q.2)) q.1 / F q) =
              fun q : ℂ × Cn n => deriv (fun ζ => F (ζ, q.2)) q.1 * (F q)⁻¹ :=
            funext fun q => div_eq_mul_inv _ _
          rw [heq]
          intro p hp
          exact (hF'_diff p hp).mul ((hF_diff.mono hUζD₀_sub p hp).inv (hUζD₀_ne p hp))
        exact hfst_diff.mul hfrac_diff
      have hci_param := differentiableOn_cauchyCircleIntegral_param hUζ_open hD₀_open hr_n
        hsph_Uζ hg_num_diff
      have hslice_ci : DifferentiableAt ℂ
          (fun z' : Cn n =>
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
              ∮ w in C(0, r_n), (w - 0)⁻¹ • g_num (w, z')) z₀' := by
        have hpt : ((0 : ℂ), z₀') ∈ Metric.ball (0 : ℂ) r_n ×ˢ D₀ :=
          ⟨Metric.mem_ball_self hr_n, Metric.mem_ball_self hη₀_pos⟩
        have hci_at : DifferentiableAt ℂ
            (fun p : ℂ × Cn n =>
              (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
                ∮ w in C(0, r_n), (w - p.1)⁻¹ • g_num (w, p.2)) ((0 : ℂ), z₀') :=
          hci_param.differentiableAt ((Metric.isOpen_ball.prod hD₀_open).mem_nhds hpt)
        have harg_at : DifferentiableAt ℂ (fun z' : Cn n => ((0 : ℂ), z')) z₀' :=
          (differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id
        exact hci_at.comp z₀' harg_at
      have heq_D₀ : (fun z' : Cn n =>
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            ∮ w in C(0, r_n), (w - 0)⁻¹ • g_num (w, z')) =ᶠ[𝓝 z₀'] powerSumFn k := by
        refine Filter.eventually_of_mem (hD₀_open.mem_nhds (Metric.mem_ball_self hη₀_pos))
          fun z' _ => ?_
        simp only [smul_eq_mul, powerSumFn]
        congr 1
        refine circleIntegral.integral_congr hr_n.le fun w hw => ?_
        have hw_ne : w ≠ 0 := by
          intro h0
          rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw
          linarith
        dsimp only [g_num]
        rw [sub_zero, pow_succ', ← mul_assoc, inv_mul_cancel_left₀ hw_ne]
      exact (hslice_ci.congr_of_eventuallyEq heq_D₀.symm).differentiableWithinAt
    have hZ0_eq : Zfn 0 = Multiset.replicate (m + 1) 0 := by
      obtain ⟨hZ0_ball, ⟨h₀, hh₀_diff, hh₀_nz, hF0_eq⟩, _⟩ := hZfn_spec 0 h0D'
      have hZ0_all0 : ∀ α ∈ Zfn 0, α = 0 := fun α hα => by
        have hα_cb : α ∈ Metric.closedBall (0 : ℂ) r_n := Metric.ball_subset_closedBall (hZ0_ball α hα)
        have hF0_α : f.repFn (joinLast 0 α) = 0 := by
          change F (α, 0) = 0
          rw [hF0_eq α (hcb_U hα_cb), Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨α, hα, sub_self α⟩), mul_zero]
        exact ((hg₀_zero α hα_cb).mp hF0_α).2
      have hZ0_rep : Zfn 0 = Multiset.replicate (Zfn 0).card 0 :=
        Multiset.eq_replicate.mpr ⟨rfl, hZ0_all0⟩
      have hF0_pow : (fun w : ℂ => f.repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)]
          fun w => w ^ (Zfn 0).card * h₀ w := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr_n) fun w hw => ?_
        have hw_U : w ∈ U := hcb_U (Metric.ball_subset_closedBall hw)
        change F (w, 0) = w ^ (Zfn 0).card * h₀ w
        conv_lhs => rw [hF0_eq w hw_U, hZ0_rep, Multiset.map_replicate, Multiset.prod_replicate, sub_zero, mul_comm]
      have hh₀_an : AnalyticAt ℂ h₀ 0 :=
        (hh₀_diff.analyticOnNhd hU_open) 0 (Metric.mem_ball_self (hr_n.trans hrR))
      have hcard_eq : (Zfn 0).card = m + 1 :=
        eq_of_isRegularInLast_of_pow_mul hf hh₀_an
          (hh₀_nz 0 (Metric.mem_closedBall_self hr_n.le)) hF0_pow
      rw [hZ0_rep, hcard_eq]
    have hcard_all : ∀ z' ∈ D', (Zfn z').card = m + 1 := by
      let A : Set (Cn n) := {z' ∈ D' | powerSumFn 0 z' = ((m + 1 : ℕ) : ℂ)}
      let B : Set (Cn n) := {z' ∈ D' | powerSumFn 0 z' ≠ ((m + 1 : ℕ) : ℂ)}
      have hps0_cont : ContinuousOn (powerSumFn 0) D' := (hpowerSum_holo 0).continuousOn
      have hps0_nat : ∀ z' ∈ D', powerSumFn 0 z' = ((Zfn z').card : ℂ) := fun z' hz' => by
        have h := (hZfn_spec z' hz').2.2 0
        simpa [powerSumFn] using h
      have hA_open : IsOpen A := by
        have heq : A = D' ∩ (powerSumFn 0) ⁻¹' Metric.ball ((m + 1 : ℕ) : ℂ) (1 / 2) := by
          ext z'
          simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball,
            dist_eq_norm]
          constructor
          · rintro ⟨hz', heq⟩
            exact ⟨hz', by rw [heq, sub_self, norm_zero]; norm_num⟩
          · rintro ⟨hz', hlt⟩
            refine ⟨hz', ?_⟩
            rw [hps0_nat z' hz'] at hlt ⊢
            have hlt_r : |((Zfn z').card : ℝ) - ((m + 1 : ℕ) : ℝ)| < 1 / 2 := by
              have hcast : ((Zfn z').card : ℂ) - ((m + 1 : ℕ) : ℂ) =
                  ((((Zfn z').card : ℝ) - ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
              rwa [hcast, Complex.norm_real, Real.norm_eq_abs] at hlt
            have hnat : (Zfn z').card = m + 1 := by
              rcases lt_trichotomy (Zfn z').card (m + 1) with h1 | h2 | h3
              · have : ((Zfn z').card : ℝ) + 1 ≤ (m + 1 : ℕ) := by exact_mod_cast h1
                exfalso; linarith [abs_sub_le_iff.mp hlt_r.le |>.2]
              · exact h2
              · have : ((m + 1 : ℕ) : ℝ) + 1 ≤ (Zfn z').card := by exact_mod_cast h3
                exfalso; linarith [abs_sub_le_iff.mp hlt_r.le |>.1]
            rw [hnat]
        rw [heq]
        exact hps0_cont.isOpen_inter_preimage hD'_open Metric.isOpen_ball
      have hB_open : IsOpen B := by
        have heq : B = D' ∩ (powerSumFn 0) ⁻¹' {((m + 1 : ℕ) : ℂ)}ᶜ := rfl
        rw [heq]
        exact hps0_cont.isOpen_inter_preimage hD'_open isClosed_singleton.isOpen_compl
      have hD'_sub : D' ⊆ A ∪ B := fun z' hz' => by
        by_cases h : powerSumFn 0 z' = ((m + 1 : ℕ) : ℂ)
        · exact Or.inl ⟨hz', h⟩
        · exact Or.inr ⟨hz', h⟩
      have hAB_disj : D' ∩ (A ∩ B) = ∅ := by
        ext z'
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩
        exact h2 h1
      have h0A : (0 : Cn n) ∈ A := by
        refine ⟨h0D', ?_⟩
        rw [hps0_nat 0 h0D', hZ0_eq, Multiset.card_replicate]
      have hD'_A : D' ⊆ A := by
        rcases (isPreconnected_iff_subset_of_disjoint.mp hD'_pre) A B hA_open hB_open hD'_sub hAB_disj with
          h1 | h2
        · exact h1
        · exfalso; exact (h2 h0D').2 h0A.2
      intro z' hz'
      have h := (hD'_A hz').2
      rw [hps0_nat z' hz'] at h
      exact Nat.cast_injective h
    have hps_zero : ∀ k, 1 ≤ k → powerSumFn k 0 = 0 := fun k hk => by
      have h := (hZfn_spec 0 h0D').2.2 k
      change powerSumFn k 0 = ((Zfn 0).map (fun α => α ^ k)).sum at h
      rw [h, hZ0_eq, Multiset.map_replicate, zero_pow (by omega), Multiset.sum_replicate, smul_zero]
    let es : ℕ → Cn n → ℂ := esymmSeq powerSumFn
    have hes_holo : ∀ k : ℕ, DifferentiableOn ℂ (es k) D' :=
      differentiableOn_esymmSeq fun k _ => hpowerSum_holo k
    have hes_zero : ∀ k : ℕ, 1 ≤ k → es k 0 = 0 :=
      esymmSeq_zero_of_pos hps_zero
    have hes_eq : ∀ z' ∈ D', ∀ k : ℕ, es k z' = (Zfn z').esymm k := fun z' hz' =>
      esymmSeq_eq_multiset_esymm fun k _ => (hZfn_spec z' hz').2.2 k
    let a : ℕ → HoloGerm n := fun j =>
      if hj : j < m + 1 then
        HoloGerm.ofHoloOn (fun z' => (-1) ^ (m + 1 - j) * es (m + 1 - j) z')
          hD'_open h0D' ((hes_holo (m + 1 - j)).const_mul _)
      else 0
    let W : Polynomial (HoloGerm n) :=
      Polynomial.X ^ (m + 1) + ∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * Polynomial.X ^ j
    have hW_deg : W.natDegree ≤ m + 1 :=
      Polynomial.natDegree_le_of_degree_le ((Polynomial.degree_add_le _ _).trans
        (max_le (Polynomial.degree_X_pow_le _) ((Polynomial.degree_sum_le _ _).trans
          (Finset.sup_le fun j hj =>
            (Polynomial.degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr (Finset.mem_range.mp hj).le)))))
    have hW_coeff_lt : ∀ j < m + 1, W.coeff j = a j := by
      intro j hj
      simp only [W, Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right hj.ne, zero_add]
      rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right hij.symm)
        (fun hnot => absurd (Finset.mem_range.mpr hj) hnot)]
      exact ite_eq_left rfl
    have hW_coeff_top : W.coeff (m + 1) = 1 := by
      simp only [W, Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      have hsum0 : ∑ j ∈ Finset.range (m + 1), (if m + 1 = j then a j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => ite_eq_right (Finset.mem_range.mp hj).ne'
      rw [hsum0, add_zero]
    have hW_natDeg : W.natDegree = m + 1 := by
      refine le_antisymm hW_deg (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hW_coeff_top]
      exact one_ne_zero
    have hW_monic : W.Monic := by
      change W.leadingCoeff = 1
      rw [Polynomial.leadingCoeff, hW_natDeg, hW_coeff_top]
    have hW_dist : IsDistinguishedPoly W := by
      refine ⟨{ mem := fun {j} hj => ?_ }, hW_monic⟩
      rw [hW_natDeg] at hj
      rw [hW_coeff_lt j hj, mem_maxIdeal_iff]
      simp only [a, hj, ↓reduceDIte, HoloGerm.eval0_ofHoloOn]
      rw [hes_zero (m + 1 - j) (by omega), mul_zero]
    let W_fn : Cn (n + 1) → ℂ := fun z =>
      (lastCoord n z) ^ (m + 1) +
        ∑ j ∈ Finset.range (m + 1),
          ((-1) ^ (m + 1 - j) * es (m + 1 - j) (splitLeft n 1 z)) * (lastCoord n z) ^ j
    have hW_fn_diff : DifferentiableOn ℂ W_fn (openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ' R_n)) := by
      have hlast_diff : Differentiable ℂ (lastCoord n) := (lastCoord n).differentiable
      refine (hlast_diff.pow (m + 1)).differentiableOn.add ?_
      intro z hz
      refine DifferentiableWithinAt.fun_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsplit_mem : splitLeft n 1 z ∈ D' := by
        have h0 := hz
        rw [← joinLast_splitLeft_lastCoord z, joinLast_mem_openPolydisc_iff] at h0
        exact h0.1
      have hes_at : DifferentiableWithinAt ℂ (fun x => (-1) ^ (m + 1 - j) * es (m + 1 - j) (splitLeft n 1 x))
          (openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ' R_n)) z := by
        have hcomp : DifferentiableOn ℂ (fun x => (-1) ^ (m + 1 - j) * es (m + 1 - j) (splitLeft n 1 x))
            (openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ' R_n)) := by
          refine ((hes_holo (m + 1 - j)).const_mul _).comp (splitLeft n 1).differentiable.differentiableOn ?_
          intro x hx
          rw [← joinLast_splitLeft_lastCoord x, joinLast_mem_openPolydisc_iff] at hx
          exact hx.1
        exact hcomp z hz
      exact hes_at.mul ((hlast_diff.pow j).differentiableAt.differentiableWithinAt)
    have hW_fn_prod : ∀ z' ∈ D', ∀ w : ℂ,
        W_fn (joinLast z' w) = ((Zfn z').map (fun α => w - α)).prod := by
      intro z' hz' w
      dsimp only [W_fn]
      rw [lastCoord_joinLast, splitLeft_joinLast]
      have hsum_eq : ∑ j ∈ Finset.range (m + 1), ((-1) ^ (m + 1 - j) * es (m + 1 - j) z') * w ^ j =
          ∑ j ∈ Finset.range (m + 1), ((-1) ^ (m + 1 - j) * (Zfn z').esymm (m + 1 - j)) * w ^ j :=
        Finset.sum_congr rfl fun j hj => by rw [hes_eq z' hz' (m + 1 - j)]
      rw [hsum_eq]
      exact poly_eval_eq_prod_sub_of_esymm (Zfn z') (hcard_all z' hz') w
    have hW_germ : polyToHoloGerm n W =
        HoloGerm.ofHoloOn W_fn (isOpen_openPolydisc 0 (Fin.snoc ρ' R_n))
          (self_mem_openPolydisc 0 fun k => Fin.lastCases (by simpa using (hr_n.trans hrR)) (fun i => by simpa using hρ' i) k)
          hW_fn_diff := by
      have hpoly_eq : polyToHoloGerm n W =
          lastVarGerm n ^ (m + 1) +
            ∑ j ∈ Finset.range (m + 1), embedHoloGerm n (a j) * lastVarGerm n ^ j := by
        change Polynomial.eval₂ (embedHoloGerm n).toRingHom (lastVarGerm n)
            (Polynomial.X ^ (m + 1) + ∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * Polynomial.X ^ j) = _
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        rfl
      rw [hpoly_eq]
      ext1
      change (lastVarGerm n ^ (m + 1)).1 +
        (∑ j ∈ Finset.range (m + 1), embedHoloGerm n (a j) * lastVarGerm n ^ j).1 =
        (↑W_fn : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ)
      have hlast_ev : (lastVarGerm n).1 = (↑(lastCoord n) : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) := rfl
      have hpow_ev : ∀ k : ℕ, ((lastVarGerm n ^ k : HoloGerm (n + 1)).1) =
          ↑(fun z : Cn (n + 1) => (lastCoord n z) ^ k) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          change (lastVarGerm n ^ k).1 * (lastVarGerm n).1 = _
          rw [ih, hlast_ev, ← Filter.Germ.coe_mul]
          exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => (pow_succ _ _).symm)
      have hterm_ev : ∀ j ∈ Finset.range (m + 1),
          (embedHoloGerm n (a j) * lastVarGerm n ^ j).1 =
            ↑(fun z : Cn (n + 1) =>
              ((-1) ^ (m + 1 - j) * es (m + 1 - j) (splitLeft n 1 z)) * (lastCoord n z) ^ j) := by
        intro j hj
        rw [Finset.mem_range] at hj
        change (embedHoloGerm n (a j)).1 * (lastVarGerm n ^ j).1 = _
        have ha_ev : (embedHoloGerm n (a j)).1 =
            ↑(fun z : Cn (n + 1) => (-1) ^ (m + 1 - j) * es (m + 1 - j) (splitLeft n 1 z)) := by
          change (↑(fun z => (a j).repFn (splitLeft n 1 z)) : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) = _
          rw [Filter.Germ.coe_eq]
          have ha_rep : (a j).repFn =ᶠ[𝓝 (0 : Cn n)]
              fun z' => (-1) ^ (m + 1 - j) * es (m + 1 - j) z' := by
            simp only [a, hj, ↓reduceDIte]
            exact Filter.Germ.coe_eq.mp
              (HoloGerm.ofHoloOn (fun z' => (-1) ^ (m + 1 - j) * es (m + 1 - j) z')
                hD'_open h0D' ((hes_holo (m + 1 - j)).const_mul _)).coe_repFn
          exact (tendsto_splitLeft_zero n).eventually ha_rep
        rw [ha_ev, hpow_ev j, ← Filter.Germ.coe_mul]
        rfl
      have hsum_germ := germ_finset_sum (Finset.range (m + 1))
        (fun j => embedHoloGerm n (a j) * lastVarGerm n ^ j)
        (fun j z => ((-1) ^ (m + 1 - j) * es (m + 1 - j) (splitLeft n 1 z)) * (lastCoord n z) ^ j)
        hterm_ev
      rw [hpow_ev (m + 1), hsum_germ, ← Filter.Germ.coe_add]
      rfl
    let u_param : ℂ × Cn n → ℂ := fun p =>
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ ζ in C(0, r_n), (ζ - p.1)⁻¹ • (F (ζ, p.2) / W_fn (joinLast p.2 ζ))
    have hu_param_diff : DifferentiableOn ℂ u_param (Metric.ball (0 : ℂ) r_n ×ˢ D') := by
      rintro ⟨w₀, z₀'⟩ ⟨hw₀, hz₀'⟩
      have hW_sph_ne : ∀ ζ ∈ Metric.sphere (0 : ℂ) r_n, W_fn (joinLast z₀' ζ) ≠ 0 := by
        intro ζ hζ h0
        rw [hW_fn_prod z₀' hz₀' ζ, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
        rcases h0 with ⟨α, hαZ, h0⟩
        have hα_ball := (hZfn_spec z₀' hz₀').1 α hαZ
        have heq : ζ = α := sub_eq_zero.mp h0
        have hζr : dist ζ 0 = r_n := Metric.mem_sphere.mp hζ
        have hαr : dist α 0 < r_n := Metric.mem_ball.mp hα_ball
        linarith [heq ▸ hζr]
      have hW_comp_diff : DifferentiableOn ℂ (fun p : ℂ × Cn n => W_fn (joinLast p.2 p.1)) (U ×ˢ D') := by
        refine hW_fn_diff.comp (differentiable_joinLast n).differentiableOn ?_
        rintro ⟨ζ, z'⟩ ⟨hζ, hz'⟩
        rw [joinLast_mem_openPolydisc_iff]
        exact ⟨hz', by simpa [U, Metric.mem_ball, dist_zero_right] using hζ⟩
      have hstep_w : ∀ ζ : ℂ, ∃ η : ℝ, 0 < η ∧
          (ζ ∈ Metric.sphere (0 : ℂ) r_n →
            Metric.ball ζ η ×ˢ Metric.ball z₀' η ⊆ U ×ˢ D' ∧
            ∀ p ∈ Metric.ball ζ η ×ˢ Metric.ball z₀' η, W_fn (joinLast p.2 p.1) ≠ 0) := by
        intro ζ
        by_cases hζ : ζ ∈ Metric.sphere (0 : ℂ) r_n
        · have hmem : (ζ, z₀') ∈ U ×ˢ D' := ⟨hcb_U (Metric.sphere_subset_closedBall hζ), hz₀'⟩
          obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.isOpen_iff.mp (hU_open.prod hD'_open) (ζ, z₀') hmem
          have hW_cont : ContinuousAt (fun p : ℂ × Cn n => W_fn (joinLast p.2 p.1)) (ζ, z₀') :=
            hW_comp_diff.continuousOn.continuousAt ((hU_open.prod hD'_open).mem_nhds hmem)
          obtain ⟨η₂, hη₂, hη₂_ne⟩ := Metric.mem_nhds_iff.mp (hW_cont.eventually_ne (hW_sph_ne ζ hζ))
          refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun _ => ⟨?_, ?_⟩⟩
          · intro p hp
            apply hη₁_sub
            rw [← ball_prod_same]
            exact Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
              (Metric.ball_subset_ball (min_le_left _ _)) hp
          · intro p hp
            apply hη₂_ne
            rw [← ball_prod_same]
            exact Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _))
              (Metric.ball_subset_ball (min_le_right _ _)) hp
        · exact ⟨1, one_pos, fun h => False.elim (hζ h)⟩
      choose η hη_pos hη_prop using hstep_w
      obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_sphere (0 : ℂ) r_n).elim_finite_subcover_image
        (fun ζ _ => Metric.isOpen_ball)
        (fun ζ hζ => Set.mem_biUnion hζ (Metric.mem_ball_self (hη_pos ζ)))
      let ts : Finset ℂ := ht_fin.toFinset
      have hts_ne : ts.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hmem := ht_cov (by simp [abs_of_pos hr_n] :
          (r_n : ℂ) ∈ Metric.sphere (0 : ℂ) r_n)
        simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨ζ, hζ, _⟩
        have : ζ ∈ ts := ht_fin.mem_toFinset.mpr hζ
        rw [hemp] at this
        exact Finset.notMem_empty ζ this
      set η₀ : ℝ := ts.inf' hts_ne η
      have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hts_ne).mpr fun ζ _ => hη_pos ζ
      let Uζ : Set ℂ := ⋃ ζ ∈ ts, Metric.ball ζ (η ζ)
      have hUζ_open : IsOpen Uζ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hsph_Uζ : Metric.sphere (0 : ℂ) r_n ⊆ Uζ := fun ζ hζ => by
        obtain ⟨ζᵢ, hζᵢt, hζζᵢ⟩ := Set.mem_iUnion₂.mp (ht_cov hζ)
        exact Set.mem_biUnion (ht_fin.mem_toFinset.mpr hζᵢt) hζζᵢ
      let D₀ : Set (Cn n) := Metric.ball z₀' η₀
      have hD₀_open : IsOpen D₀ := Metric.isOpen_ball
      have hUζD₀_sub : Uζ ×ˢ D₀ ⊆ U ×ˢ D' := by
        rintro ⟨ζ, z'⟩ ⟨hζ, hz'⟩
        rcases Set.mem_iUnion₂.mp hζ with ⟨ζᵢ, hζᵢ_ts, hζζᵢ⟩
        have hζᵢ_sph : ζᵢ ∈ Metric.sphere (0 : ℂ) r_n := ht_sub (ht_fin.mem_toFinset.mp hζᵢ_ts)
        have hz'_ball : z' ∈ Metric.ball z₀' (η ζᵢ) :=
          Metric.ball_subset_ball (Finset.inf'_le η hζᵢ_ts) hz'
        exact (hη_prop ζᵢ hζᵢ_sph).1 ⟨hζζᵢ, hz'_ball⟩
      have hUζD₀_ne : ∀ p ∈ Uζ ×ˢ D₀, W_fn (joinLast p.2 p.1) ≠ 0 := by
        rintro ⟨ζ, z'⟩ ⟨hζ, hz'⟩
        rcases Set.mem_iUnion₂.mp hζ with ⟨ζᵢ, hζᵢ_ts, hζζᵢ⟩
        have hζᵢ_sph : ζᵢ ∈ Metric.sphere (0 : ℂ) r_n := ht_sub (ht_fin.mem_toFinset.mp hζᵢ_ts)
        have hz'_ball : z' ∈ Metric.ball z₀' (η ζᵢ) :=
          Metric.ball_subset_ball (Finset.inf'_le η hζᵢ_ts) hz'
        exact (hη_prop ζᵢ hζᵢ_sph).2 (ζ, z') ⟨hζζᵢ, hz'_ball⟩
      have hquot_diff : DifferentiableOn ℂ (fun p : ℂ × Cn n => F p / W_fn (joinLast p.2 p.1))
          (Uζ ×ˢ D₀) := by
        have heq : (fun q : ℂ × Cn n => F q / W_fn (joinLast q.2 q.1)) =
            fun q : ℂ × Cn n => F q * (W_fn (joinLast q.2 q.1))⁻¹ :=
          funext fun q => div_eq_mul_inv _ _
        rw [heq]
        intro p hp
        exact (hF_diff.mono hUζD₀_sub p hp).mul ((hW_comp_diff.mono hUζD₀_sub p hp).inv (hUζD₀_ne p hp))
      have hci_param := differentiableOn_cauchyCircleIntegral_param hUζ_open hD₀_open hr_n
        hsph_Uζ hquot_diff
      have hD₀_mem : (w₀, z₀') ∈ Metric.ball (0 : ℂ) r_n ×ˢ D₀ :=
        ⟨hw₀, Metric.mem_ball_self hη₀_pos⟩
      exact (hci_param.differentiableAt
        ((Metric.isOpen_ball.prod hD₀_open).mem_nhds hD₀_mem)).differentiableWithinAt
    let D_full : Set (Cn (n + 1)) := openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ' r_n)
    let u_fn : Cn (n + 1) → ℂ := fun z => u_param (lastCoord n z, splitLeft n 1 z)
    have hu_diff : DifferentiableOn ℂ u_fn D_full := by
      have hmap : Differentiable ℂ (fun z : Cn (n + 1) => (lastCoord n z, splitLeft n 1 z)) :=
        (lastCoord n).differentiable.prodMk (splitLeft n 1).differentiable
      refine hu_param_diff.comp hmap.differentiableOn fun z hz => ?_
      rw [← joinLast_splitLeft_lastCoord z, joinLast_mem_openPolydisc_iff] at hz
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz.2, hz.1⟩
    have hD_full_mem : (0 : Cn (n + 1)) ∈ D_full :=
      self_mem_openPolydisc 0 fun k => Fin.lastCases (by simpa using hr_n) (fun i => by simpa using hρ' i) k
    have hprod_eq : ∀ z ∈ D_full, f.repFn z = u_fn z * W_fn z := by
      intro z hz
      have hzw : splitLeft n 1 z ∈ D' ∧ ‖lastCoord n z‖ < r_n := by
        have hz' := hz
        rw [← joinLast_splitLeft_lastCoord z, joinLast_mem_openPolydisc_iff] at hz'
        exact hz'
      obtain ⟨h_z', hh_diff, hh_nz, hF_eq⟩ := (hZfn_spec (splitLeft n 1 z) hzw.1).2.1
      have hsph_eq : ∀ ζ ∈ Metric.sphere (0 : ℂ) r_n,
          (ζ - lastCoord n z)⁻¹ • (F (ζ, splitLeft n 1 z) / W_fn (joinLast (splitLeft n 1 z) ζ)) =
            (ζ - lastCoord n z)⁻¹ • h_z' ζ := by
        intro ζ hζ
        have hζ_U : ζ ∈ U := hcb_U (Metric.sphere_subset_closedBall hζ)
        have hW_ne : W_fn (joinLast (splitLeft n 1 z) ζ) ≠ 0 := by
          rw [hW_fn_prod (splitLeft n 1 z) hzw.1 ζ]
          refine Multiset.prod_ne_zero ?_
          intro hmem
          rw [Multiset.mem_map] at hmem
          rcases hmem with ⟨α, hαZ, h0⟩
          have heq : ζ = α := sub_eq_zero.mp h0
          have hζr : dist ζ 0 = r_n := Metric.mem_sphere.mp hζ
          have hαr : dist α 0 < r_n := Metric.mem_ball.mp ((hZfn_spec _ hzw.1).1 α hαZ)
          linarith [heq ▸ hζr]
        rw [hF_eq ζ hζ_U, ← hW_fn_prod (splitLeft n 1 z) hzw.1 ζ, mul_div_cancel_right₀ _ hW_ne]
      have hcl : DiffContOnCl ℂ h_z' (Metric.ball (0 : ℂ) r_n) :=
        ((hh_diff.mono hcb_U).mono Metric.closure_ball_subset_closedBall).diffContOnCl
      have hu_val : u_fn z = h_z' (lastCoord n z) := by
        dsimp only [u_fn, u_param]
        rw [circleIntegral.integral_congr hr_n.le hsph_eq]
        exact two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_diffContOnCl
          (by simpa [Metric.mem_ball, dist_zero_right] using hzw.2) hcl
      have hz_U : lastCoord n z ∈ U :=
        hcb_U (Metric.ball_subset_closedBall (by simpa [Metric.mem_ball, dist_zero_right] using hzw.2))
      have hF_z : F (lastCoord n z, splitLeft n 1 z) = f.repFn z := by
        dsimp only [F]
        rw [joinLast_splitLeft_lastCoord z]
      rw [← hF_z, hF_eq (lastCoord n z) hz_U, hu_val]
      have hW_z : W_fn z = ((Zfn (splitLeft n 1 z)).map (fun α => lastCoord n z - α)).prod := by
        conv_lhs => rw [← joinLast_splitLeft_lastCoord z]
        exact hW_fn_prod (splitLeft n 1 z) hzw.1 (lastCoord n z)
      rw [hW_z]
    have hu0_ne : u_fn 0 ≠ 0 := by
      obtain ⟨h₀, hh₀_diff, hh₀_nz, hF0_eq⟩ := (hZfn_spec 0 h0D').2.1
      have hsph_eq : ∀ ζ ∈ Metric.sphere (0 : ℂ) r_n,
          (ζ - lastCoord n (0 : Cn (n + 1)))⁻¹ •
              (F (ζ, splitLeft n 1 0) / W_fn (joinLast (splitLeft n 1 0) ζ)) =
            (ζ - 0)⁻¹ • h₀ ζ := by
        intro ζ hζ
        have hζ_U : ζ ∈ U := hcb_U (Metric.sphere_subset_closedBall hζ)
        have hW_ne : W_fn (joinLast 0 ζ) ≠ 0 := by
          rw [hW_fn_prod 0 h0D' ζ]
          refine Multiset.prod_ne_zero ?_
          intro hmem
          rw [Multiset.mem_map] at hmem
          rcases hmem with ⟨α, hαZ, h0⟩
          have heq : ζ = α := sub_eq_zero.mp h0
          have hζr : dist ζ 0 = r_n := Metric.mem_sphere.mp hζ
          have hαr : dist α 0 < r_n := Metric.mem_ball.mp ((hZfn_spec 0 h0D').1 α hαZ)
          linarith [heq ▸ hζr]
        simp only [map_zero]
        rw [hF0_eq ζ hζ_U, ← hW_fn_prod 0 h0D' ζ, mul_div_cancel_right₀ _ hW_ne]
      have hcl : DiffContOnCl ℂ h₀ (Metric.ball (0 : ℂ) r_n) :=
        ((hh₀_diff.mono hcb_U).mono Metric.closure_ball_subset_closedBall).diffContOnCl
      have hu_val : u_fn 0 = h₀ 0 := by
        dsimp only [u_fn, u_param]
        rw [circleIntegral.integral_congr hr_n.le hsph_eq]
        exact two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_diffContOnCl
          (Metric.mem_ball_self hr_n) hcl
      rw [hu_val]
      exact hh₀_nz 0 (Metric.mem_closedBall_self hr_n.le)
    let u : HoloGerm (n + 1) :=
      HoloGerm.ofHoloOn u_fn (isOpen_openPolydisc 0 (Fin.snoc ρ' r_n)) hD_full_mem hu_diff
    have hu_unit : IsUnit u :=
      (isUnit_iff_eval0_ne_zero u).mpr (by rw [HoloGerm.eval0_ofHoloOn]; exact hu0_ne)
    refine ⟨u, W, hu_unit, hW_dist, ?_⟩
    rw [hW_germ]
    ext1
    rw [← f.coe_repFn]
    change (↑f.repFn : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) =
      (↑u_fn : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ) *
        (↑W_fn : Filter.Germ (𝓝 (0 : Cn (n + 1))) ℂ)
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact Filter.eventually_of_mem
      ((isOpen_openPolydisc 0 (Fin.snoc ρ' r_n)).mem_nhds hD_full_mem) hprod_eq

theorem weierstrass_preparation_of_regular {n s : ℕ} {f : HoloGerm (n + 1)}
    (hf : IsRegularInLast f s) :
    ∃! p : HoloGerm (n + 1) × Polynomial (HoloGerm n),
      IsUnit p.1 ∧ IsDistinguishedPoly p.2 ∧ f = p.1 * polyToHoloGerm n p.2 := by
  obtain ⟨u, W, hu, hW, heq⟩ := weierstrass_prep_existence_of_regular hf
  refine ⟨(u, W), ⟨hu, hW, heq⟩, ?_⟩
  rintro ⟨u', W'⟩ ⟨hu', hW', heq'⟩
  dsimp only at hu' hW' heq'
  have hW_deg : W.natDegree = s := natDegree_eq_of_isRegularInLast hf hu hW heq
  have hW'_deg : W'.natDegree = s := natDegree_eq_of_isRegularInLast hf hu' hW' heq'
  have hWW' : W' = W := by
    cases s with
    | zero =>
      rw [Polynomial.eq_one_of_monic_natDegree_zero hW.monic hW_deg,
        Polynomial.eq_one_of_monic_natDegree_zero hW'.monic hW'_deg]
    | succ m =>
      let a : ℕ → HoloGerm n := fun j => W.coeff j
      let a' : ℕ → HoloGerm n := fun j => W'.coeff j
      have hu0 : u.repFn 0 ≠ 0 := by
        rw [repFn_zero_eq_eval0 u]
        exact (isUnit_iff_eval0_ne_zero u).mp hu
      have hu'0 : u'.repFn 0 ≠ 0 := by
        rw [repFn_zero_eq_eval0 u']
        exact (isUnit_iff_eval0_ne_zero u').mp hu'
      have hu_cont : ContinuousAt u.repFn 0 :=
        u.differentiableOn_repFn.continuousOn.continuousAt (u.isOpen_repDom.mem_nhds u.zero_mem_repDom)
      have hu'_cont : ContinuousAt u'.repFn 0 :=
        u'.differentiableOn_repFn.continuousOn.continuousAt (u'.isOpen_repDom.mem_nhds u'.zero_mem_repDom)
      have hev_mul1 : f.repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
          fun z => u.repFn z * ((lastCoord n z) ^ (m + 1) +
            ∑ j ∈ Finset.range (m + 1), (a j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) := by
        have h1 : f.repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
            fun z => u.repFn z * (polyToHoloGerm n W).repFn z := by
          rw [heq]; exact repFn_mul_eventuallyEq u (polyToHoloGerm n W)
        have h2 := polyToHoloGerm_repFn_eventuallyEq hW hW_deg
        refine h1.trans (h2.mono fun z hz => ?_)
        dsimp only at hz ⊢
        rw [hz]
      have hev_mul2 : f.repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
          fun z => u'.repFn z * ((lastCoord n z) ^ (m + 1) +
            ∑ j ∈ Finset.range (m + 1), (a' j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) := by
        have h1 : f.repFn =ᶠ[𝓝 (0 : Cn (n + 1))]
            fun z => u'.repFn z * (polyToHoloGerm n W').repFn z := by
          rw [heq']; exact repFn_mul_eventuallyEq u' (polyToHoloGerm n W')
        have h2 := polyToHoloGerm_repFn_eventuallyEq hW' hW'_deg
        refine h1.trans (h2.mono fun z hz => ?_)
        dsimp only at hz ⊢
        rw [hz]
      have hall_nhds :
          {z : Cn (n + 1) | z ∈ f.repDom ∧ z ∈ u.repDom ∧ z ∈ u'.repDom ∧
            u.repFn z ≠ 0 ∧ u'.repFn z ≠ 0 ∧
            f.repFn z = u.repFn z * ((lastCoord n z) ^ (m + 1) +
              ∑ j ∈ Finset.range (m + 1), (a j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j) ∧
            f.repFn z = u'.repFn z * ((lastCoord n z) ^ (m + 1) +
              ∑ j ∈ Finset.range (m + 1), (a' j).repFn (splitLeft n 1 z) * (lastCoord n z) ^ j)}
          ∈ 𝓝 (0 : Cn (n + 1)) := by
        refine Filter.inter_mem (f.isOpen_repDom.mem_nhds f.zero_mem_repDom) ?_
        refine Filter.inter_mem (u.isOpen_repDom.mem_nhds u.zero_mem_repDom) ?_
        refine Filter.inter_mem (u'.isOpen_repDom.mem_nhds u'.zero_mem_repDom) ?_
        refine Filter.inter_mem (hu_cont.eventually_ne hu0) ?_
        refine Filter.inter_mem (hu'_cont.eventually_ne hu'0) ?_
        exact Filter.inter_mem hev_mul1 hev_mul2
      obtain ⟨R, hR, hball_R⟩ := Metric.mem_nhds_iff.mp hall_nhds
      let r₁ : ℝ := R / ((n + 1 : ℕ) + 1 : ℝ)
      have hr₁_pos : 0 < r₁ := div_pos hR (by positivity)
      have hr₁_pow_pos : 0 < r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by positivity
      have ha_nhds : ∀ j ∈ Finset.range (m + 1),
          {z' : Cn n | z' ∈ (a j).repDom ∧ z' ∈ (a' j).repDom ∧
            ‖(a j).repFn z'‖ * r₁ ^ j < r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ∧
            ‖(a' j).repFn z'‖ * r₁ ^ j < r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)} ∈ 𝓝 (0 : Cn n) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have ha_0 : (a j).repFn 0 = 0 := by
          rw [repFn_zero_eq_eval0 (a j)]
          exact (mem_maxIdeal_iff _).mp (hW.mem (hW_deg ▸ hj))
        have ha'_0 : (a' j).repFn 0 = 0 := by
          rw [repFn_zero_eq_eval0 (a' j)]
          exact (mem_maxIdeal_iff _).mp (hW'.mem (hW'_deg ▸ hj))
        have ha_cont : ContinuousAt (fun z' => ‖(a j).repFn z'‖ * r₁ ^ j) 0 :=
          (((a j).differentiableOn_repFn.continuousOn.continuousAt
            ((a j).isOpen_repDom.mem_nhds (a j).zero_mem_repDom)).norm).mul continuousAt_const
        have ha'_cont : ContinuousAt (fun z' => ‖(a' j).repFn z'‖ * r₁ ^ j) 0 :=
          (((a' j).differentiableOn_repFn.continuousOn.continuousAt
            ((a' j).isOpen_repDom.mem_nhds (a' j).zero_mem_repDom)).norm).mul continuousAt_const
        refine Filter.inter_mem ((a j).isOpen_repDom.mem_nhds (a j).zero_mem_repDom) ?_
        refine Filter.inter_mem ((a' j).isOpen_repDom.mem_nhds (a' j).zero_mem_repDom) ?_
        refine Filter.inter_mem (ha_cont.eventually (gt_mem_nhds (by simpa [ha_0] using hr₁_pow_pos))) ?_
        exact ha'_cont.eventually (gt_mem_nhds (by simpa [ha'_0] using hr₁_pow_pos))
      have hcap_nhds : (⋂ j ∈ Finset.range (m + 1),
          {z' : Cn n | z' ∈ (a j).repDom ∧ z' ∈ (a' j).repDom ∧
            ‖(a j).repFn z'‖ * r₁ ^ j < r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ∧
            ‖(a' j).repFn z'‖ * r₁ ^ j < r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)}) ∈ 𝓝 (0 : Cn n) :=
        (Filter.biInter_finset_mem (Finset.range (m + 1))).mpr ha_nhds
      obtain ⟨δ', hδ', hball_δ'⟩ := Metric.mem_nhds_iff.mp hcap_nhds
      let r₀' : ℝ := min (R / ((n + 1 : ℕ) + 1 : ℝ)) (δ' / (n + 1 : ℝ))
      have hr₀'_pos : 0 < r₀' := lt_min (div_pos hR (by positivity)) (div_pos hδ' (by positivity))
      let ρ' : Fin n → ℝ := fun _ => r₀'
      have hρ'_poly : openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ' r₁) ⊆ Metric.ball (0 : Cn (n + 1)) R := by
        intro z hz
        apply openPolydisc_uniform_subset_ball hR
        intro k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · have hk := hz (Fin.last n)
          simpa [r₁, openPolydisc] using hk
        · have hle : r₀' ≤ R / ((n + 1 : ℕ) + 1 : ℝ) := min_le_left _ _
          have hk : ‖z i.castSucc‖ < r₀' := by simpa [openPolydisc, ρ', Fin.snoc_castSucc] using hz i.castSucc
          simpa [openPolydisc] using hk.trans_le hle
      have hρ'_left : ∀ z' ∈ openPolydisc (0 : Cn n) ρ', z' ∈ Metric.ball (0 : Cn n) δ' := by
        intro z' hz'
        apply openPolydisc_uniform_subset_ball hδ'
        intro k
        have hk : ‖z' k‖ < r₀' := by simpa [openPolydisc, ρ'] using hz' k
        simpa [openPolydisc] using hk.trans_le (min_le_right _ _)
      let mkPoly : (ℕ → ℂ) → Polynomial ℂ := fun c =>
        Polynomial.X ^ (m + 1) + ∑ j ∈ Finset.range (m + 1), Polynomial.C (c j) * Polynomial.X ^ j
      have hmk_coeff_lt : ∀ c j, j < m + 1 → (mkPoly c).coeff j = c j := fun c j hj => by
        simp only [mkPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X_pow, ite_eq_right hj.ne, zero_add]
        rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right hij.symm)
          (fun hnot => absurd (Finset.mem_range.mpr hj) hnot)]
        exact ite_eq_left rfl
      have hmk_coeff_top : ∀ c, (mkPoly c).coeff (m + 1) = 1 := fun c => by
        simp only [mkPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        have h0 : ∑ j ∈ Finset.range (m + 1), (if m + 1 = j then c j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => ite_eq_right (Finset.mem_range.mp hj).ne'
        rw [h0, add_zero]
      have hmk_deg : ∀ c, (mkPoly c).natDegree = m + 1 := fun c => by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hmk_coeff_top]; exact one_ne_zero))
        exact Polynomial.natDegree_le_of_degree_le ((Polynomial.degree_add_le _ _).trans
          (max_le (Polynomial.degree_X_pow_le _) ((Polynomial.degree_sum_le _ _).trans
            (Finset.sup_le fun j hj =>
              (Polynomial.degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr (Finset.mem_range.mp hj).le)))))
      have hmk_monic : ∀ c, (mkPoly c).Monic := fun c => by
        change (mkPoly c).leadingCoeff = 1
        rw [Polynomial.leadingCoeff, hmk_deg, hmk_coeff_top]
      have hmk_eval : ∀ c w, (mkPoly c).eval w = w ^ (m + 1) + ∑ j ∈ Finset.range (m + 1), c j * w ^ j := by
        intro c w
        simp [mkPoly, Polynomial.eval_finsetSum]
      have hmk_roots_ball : ∀ c, (∀ j < m + 1, ‖c j‖ * r₁ ^ j < r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) →
          ∀ α ∈ (mkPoly c).roots, α ∈ Metric.ball (0 : ℂ) r₁ := by
        intro c hc_bd α hα
        rw [Metric.mem_ball, dist_zero_right]
        by_contra hge
        have hge' : r₁ ≤ ‖α‖ := not_lt.mp hge
        have hα_pos : 0 < ‖α‖ := hr₁_pos.trans_le hge'
        have hev0 : (mkPoly c).eval α = 0 := (Polynomial.mem_roots (hmk_monic c).ne_zero).mp hα
        rw [hmk_eval] at hev0
        have hpow_eq : α ^ (m + 1) = - ∑ j ∈ Finset.range (m + 1), c j * α ^ j :=
          eq_neg_of_add_eq_zero_left hev0
        have hnorm_le : ‖α‖ ^ (m + 1) ≤ ∑ j ∈ Finset.range (m + 1), ‖c j‖ * ‖α‖ ^ j := by
          calc ‖α‖ ^ (m + 1) = ‖α ^ (m + 1)‖ := (norm_pow α _).symm
            _ = ‖∑ j ∈ Finset.range (m + 1), c j * α ^ j‖ := by rw [hpow_eq, norm_neg]
            _ ≤ ∑ j ∈ Finset.range (m + 1), ‖c j * α ^ j‖ := norm_sum_le _ _
            _ = ∑ j ∈ Finset.range (m + 1), ‖c j‖ * ‖α‖ ^ j := by
                refine Finset.sum_congr rfl fun j _ => ?_; rw [norm_mul, norm_pow]
        have hnorm_lt : ∑ j ∈ Finset.range (m + 1), ‖c j‖ * ‖α‖ ^ j < ‖α‖ ^ (m + 1) := by
          have hterm : ∀ j ∈ Finset.range (m + 1),
              ‖c j‖ * ‖α‖ ^ j < ‖α‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
            intro j hj
            rw [Finset.mem_range] at hj
            have h1 := hc_bd j hj
            have hpow_j : 0 < (‖α‖ / r₁) ^ j := pow_pos (div_pos hα_pos hr₁_pos) j
            have hratio : (‖α‖ / r₁) ^ j ≤ (‖α‖ / r₁) ^ (m + 1) :=
              pow_le_pow_right₀ ((one_le_div hr₁_pos).mpr hge') hj.le
            have hpow_div : (‖α‖ / r₁) ^ j = ‖α‖ ^ j / r₁ ^ j := div_pow ‖α‖ r₁ j
            have hlhs : ‖c j‖ * ‖α‖ ^ j = (‖c j‖ * r₁ ^ j) * (‖α‖ / r₁) ^ j := by
              rw [hpow_div, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j hr₁_pos.ne')]
            have hpow_div1 : (‖α‖ / r₁) ^ (m + 1) = ‖α‖ ^ (m + 1) / r₁ ^ (m + 1) :=
              div_pow ‖α‖ r₁ (m + 1)
            have hrhs : (r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (‖α‖ / r₁) ^ (m + 1) =
                ‖α‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
              rw [hpow_div1, div_mul_div_comm, mul_comm (r₁ ^ (m + 1)),
                mul_div_mul_right _ _ (pow_ne_zero (m + 1) hr₁_pos.ne')]
            calc ‖c j‖ * ‖α‖ ^ j
                = (‖c j‖ * r₁ ^ j) * (‖α‖ / r₁) ^ j := hlhs
              _ < (r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (‖α‖ / r₁) ^ j :=
                  mul_lt_mul_of_pos_right h1 hpow_j
              _ ≤ (r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (‖α‖ / r₁) ^ (m + 1) :=
                  mul_le_mul_of_nonneg_left hratio hr₁_pow_pos.le
              _ = ‖α‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := hrhs
          calc ∑ j ∈ Finset.range (m + 1), ‖c j‖ * ‖α‖ ^ j
              < ∑ _j ∈ Finset.range (m + 1), ‖α‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) :=
                Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ hterm
            _ = ‖α‖ ^ (m + 1) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
        linarith
      have hcoeff_eq : ∀ z' ∈ openPolydisc (0 : Cn n) ρ', ∀ j < m + 1,
          (a j).repFn z' = (a' j).repFn z' := by
        intro z' hz'
        have hz'_δ : z' ∈ Metric.ball (0 : Cn n) δ' := hρ'_left z' hz'
        have ha_mem : ∀ j < m + 1,
            ‖(a j).repFn z'‖ * r₁ ^ j < r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := fun j hj =>
          ((Set.mem_iInter₂.mp (hball_δ' hz'_δ) j (Finset.mem_range.mpr hj)).2.2.1)
        have ha'_mem : ∀ j < m + 1,
            ‖(a' j).repFn z'‖ * r₁ ^ j < r₁ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := fun j hj =>
          ((Set.mem_iInter₂.mp (hball_δ' hz'_δ) j (Finset.mem_range.mpr hj)).2.2.2)
        let P : Polynomial ℂ := mkPoly (fun j => (a j).repFn z')
        let P' : Polynomial ℂ := mkPoly (fun j => (a' j).repFn z')
        have hP_ne : P ≠ 0 := (hmk_monic _).ne_zero
        have hP'_ne : P' ≠ 0 := (hmk_monic _).ne_zero
        have hroots_eq : P.roots = P'.roots := by
          ext α
          rw [Polynomial.count_roots, Polynomial.count_roots]
          by_cases hα : α ∈ Metric.ball (0 : ℂ) r₁
          · obtain ⟨Q, hPQ, hQ_not_dvd⟩ :=
              Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne α
            obtain ⟨Q', hP'Q', hQ'_not_dvd⟩ :=
              Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P' hP'_ne α
            have hQα : Q.eval α ≠ 0 := by
              intro h0
              exact hQ_not_dvd (Polynomial.dvd_iff_isRoot.mpr h0)
            have hQ'α : Q'.eval α ≠ 0 := by
              intro h0
              exact hQ'_not_dvd (Polynomial.dvd_iff_isRoot.mpr h0)
            have hjoin_diff : Differentiable ℂ (fun w : ℂ => joinLast z' w) :=
              (differentiable_joinLast n).comp (differentiable_id.prodMk (differentiable_const z'))
            have hjoin_maps : Set.MapsTo (fun w : ℂ => joinLast z' w)
                (Metric.ball (0 : ℂ) r₁) (openPolydisc (0 : Cn (n + 1)) (Fin.snoc ρ' r₁)) := by
              intro w hw
              rw [joinLast_mem_openPolydisc_iff]
              exact ⟨hz', by simpa [Metric.mem_ball, dist_zero_right] using hw⟩
            have hu_slice_diff : DifferentiableOn ℂ (fun w : ℂ => u.repFn (joinLast z' w))
                (Metric.ball (0 : ℂ) r₁) :=
              u.differentiableOn_repFn.comp hjoin_diff.differentiableOn
                fun w hw => (hball_R (hρ'_poly (hjoin_maps hw))).2.1
            have hu'_slice_diff : DifferentiableOn ℂ (fun w : ℂ => u'.repFn (joinLast z' w))
                (Metric.ball (0 : ℂ) r₁) :=
              u'.differentiableOn_repFn.comp hjoin_diff.differentiableOn
                fun w hw => (hball_R (hρ'_poly (hjoin_maps hw))).2.2.1
            have hQ_diff : Differentiable ℂ (fun w : ℂ => Q.eval w) := by
              have heq : (fun w : ℂ => Q.eval w) = fun w : ℂ =>
                  ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * w ^ j := by
                ext w; rw [Polynomial.eval_eq_sum_range]
              rw [heq]
              exact Differentiable.fun_sum fun j _ => (differentiable_id.pow j).const_mul _
            have hQ_an : AnalyticAt ℂ (fun w : ℂ => Q.eval w) α := hQ_diff.analyticAt α
            have hQ'_diff : Differentiable ℂ (fun w : ℂ => Q'.eval w) := by
              have heq : (fun w : ℂ => Q'.eval w) = fun w : ℂ =>
                  ∑ j ∈ Finset.range (Q'.natDegree + 1), Q'.coeff j * w ^ j := by
                ext w; rw [Polynomial.eval_eq_sum_range]
              rw [heq]
              exact Differentiable.fun_sum fun j _ => (differentiable_id.pow j).const_mul _
            have hQ'_an : AnalyticAt ℂ (fun w : ℂ => Q'.eval w) α := hQ'_diff.analyticAt α
            have hu_an : AnalyticAt ℂ (fun w : ℂ => u.repFn (joinLast z' w)) α :=
              (hu_slice_diff.analyticOnNhd Metric.isOpen_ball) α hα
            have hu'_an : AnalyticAt ℂ (fun w : ℂ => u'.repFn (joinLast z' w)) α :=
              (hu'_slice_diff.analyticOnNhd Metric.isOpen_ball) α hα
            have huα_ne : u.repFn (joinLast z' α) ≠ 0 :=
              (hball_R (hρ'_poly (hjoin_maps hα))).2.2.2.1
            have hu'α_ne : u'.repFn (joinLast z' α) ≠ 0 :=
              (hball_R (hρ'_poly (hjoin_maps hα))).2.2.2.2.1
            have hev_f : (fun w : ℂ => f.repFn (joinLast z' w)) =ᶠ[𝓝 α]
                fun w => (w - α) ^ P.rootMultiplicity α • (u.repFn (joinLast z' w) * Q.eval w) := by
              refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hα) fun w hw => ?_
              have hmem := hball_R (hρ'_poly (hjoin_maps hw))
              have hf1 := hmem.2.2.2.2.2.1
              rw [lastCoord_joinLast, splitLeft_joinLast] at hf1
              have hPe : P.eval w = w ^ (m + 1) +
                  ∑ j ∈ Finset.range (m + 1), (a j).repFn z' * w ^ j := hmk_eval _ w
              have hPQw : P.eval w = (w - α) ^ P.rootMultiplicity α * Q.eval w := by
                have := congrArg (Polynomial.eval w) hPQ
                simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C] using this
              dsimp only
              rw [hf1, ← hPe, hPQw, smul_eq_mul]
              ring
            have hev_f' : (fun w : ℂ => f.repFn (joinLast z' w)) =ᶠ[𝓝 α]
                fun w => (w - α) ^ P'.rootMultiplicity α • (u'.repFn (joinLast z' w) * Q'.eval w) := by
              refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hα) fun w hw => ?_
              have hmem := hball_R (hρ'_poly (hjoin_maps hw))
              have hf2 := hmem.2.2.2.2.2.2
              rw [lastCoord_joinLast, splitLeft_joinLast] at hf2
              have hP'e : P'.eval w = w ^ (m + 1) +
                  ∑ j ∈ Finset.range (m + 1), (a' j).repFn z' * w ^ j := hmk_eval _ w
              have hP'Q'w : P'.eval w = (w - α) ^ P'.rootMultiplicity α * Q'.eval w := by
                have := congrArg (Polynomial.eval w) hP'Q'
                simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C] using this
              dsimp only
              rw [hf2, ← hP'e, hP'Q'w, smul_eq_mul]
              ring
            exact AnalyticAt.unique_eventuallyEq_pow_smul_nonzero
              ⟨_, hu_an.mul hQ_an, mul_ne_zero huα_ne hQα, hev_f⟩
              ⟨_, hu'_an.mul hQ'_an, mul_ne_zero hu'α_ne hQ'α, hev_f'⟩
          · have hnot1 : α ∉ P.roots := fun h => hα (hmk_roots_ball _ ha_mem α h)
            have hnot2 : α ∉ P'.roots := fun h => hα (hmk_roots_ball _ ha'_mem α h)
            have hc1 : P.roots.count α = 0 := Multiset.count_eq_zero.mpr hnot1
            have hc2 : P'.roots.count α = 0 := Multiset.count_eq_zero.mpr hnot2
            rw [Polynomial.count_roots] at hc1 hc2
            rw [hc1, hc2]
        have hP_card : P.roots.card = P.natDegree :=
          Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
        have hP'_card : P'.roots.card = P'.natDegree :=
          Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P')
        have hPP' : P = P' := by
          rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hP_card,
            ← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hP'_card,
            (hmk_monic _).leadingCoeff, (hmk_monic _).leadingCoeff, hroots_eq]
        intro j hj
        have ha_eq : (a j).repFn z' = P.coeff j :=
          (hmk_coeff_lt (fun k => (a k).repFn z') j hj).symm
        have ha'_eq : (a' j).repFn z' = P'.coeff j :=
          (hmk_coeff_lt (fun k => (a' k).repFn z') j hj).symm
        rw [ha_eq, ha'_eq, hPP']
      refine Polynomial.ext_iff.mpr fun j => ?_
      by_cases hj : j < m + 1
      · have hev_coeff : (a j).repFn =ᶠ[𝓝 (0 : Cn n)] (a' j).repFn :=
          Filter.eventually_of_mem
            ((isOpen_openPolydisc (0 : Cn n) ρ').mem_nhds (self_mem_openPolydisc 0 fun _ => hr₀'_pos))
            fun z' hz' => hcoeff_eq z' hz' j hj
        change a' j = a j
        ext1
        rw [← (a' j).coe_repFn, ← (a j).coe_repFn, Filter.Germ.coe_eq]
        exact hev_coeff.symm
      · rcases eq_or_lt_of_le (not_lt.mp hj) with rfl | hgt
        · have h1 : W'.coeff (m + 1) = 1 := hW'_deg ▸ hW'.monic.coeff_natDegree
          have h2 : W.coeff (m + 1) = 1 := hW_deg ▸ hW.monic.coeff_natDegree
          rw [h1, h2]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hW'_deg ▸ hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hW_deg ▸ hgt)]
  subst hWW'
  have hdiff_zero : (u' - u) * polyToHoloGerm n W' = 0 := by
    rw [sub_mul, ← heq', ← heq, sub_self]
  have hu_eq : u' - u = 0 :=
    holoGerm_eq_zero_of_mul_eq_zero_of_ne_zero hdiff_zero (polyToHoloGerm_ne_zero_of_distinguished hW')
  exact Prod.ext (sub_eq_zero.mp hu_eq) rfl

theorem weierstrass_preparation_natDegree_eq {n s : ℕ} {f u : HoloGerm (n + 1)}
    {W : Polynomial (HoloGerm n)} (hf : IsRegularInLast f s) (hu : IsUnit u)
    (hW : IsDistinguishedPoly W) (heq : f = u * polyToHoloGerm n W) :
    W.natDegree = s :=
  natDegree_eq_of_isRegularInLast hf hu hW heq

/-- Convergent Weierstrass Preparation Theorem in `HoloGerm (n + 1)`: every nonzero germ becomes
regular of finite order `s` in `z_n` after a linear coordinate change `A`, and factors uniquely as
`u * W` with `u` a unit and `W ∈ O_n[z_n]` a distinguished Weierstrass polynomial of degree `s`. -/
theorem weierstrass_preparation {n : ℕ} {f : HoloGerm (n + 1)} (hf : f ≠ 0) :
    ∃ (A : Cn (n + 1) ≃L[ℂ] Cn (n + 1)) (s : ℕ)
      (u : HoloGerm (n + 1)) (W : Polynomial (HoloGerm n)),
      IsRegularInLast (comapCLEHoloGerm A f) s ∧
      IsUnit u ∧ IsDistinguishedPoly W ∧ W.natDegree = s ∧
      comapCLEHoloGerm A f = u * polyToHoloGerm n W ∧
      (∀ u' W', IsUnit u' → IsDistinguishedPoly W' →
        comapCLEHoloGerm A f = u' * polyToHoloGerm n W' → u' = u ∧ W' = W) := by
  obtain ⟨A, s, hreg⟩ := exists_linear_equiv_regularInLast hf
  obtain ⟨⟨u, W⟩, ⟨hu, hW, heq⟩, huniq⟩ := weierstrass_preparation_of_regular hreg
  have hdeg : W.natDegree = s := weierstrass_preparation_natDegree_eq hreg hu hW heq
  refine ⟨A, s, u, W, hreg, hu, hW, hdeg, heq, fun u' W' hu' hW' heq' => ?_⟩
  have hp := huniq (u', W') ⟨hu', hW', heq'⟩
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
