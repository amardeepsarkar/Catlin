import Mathlib
import Catlin.C84.W3c.SliceSystem

/-!
# Catlin.Sanity.W3c

End-to-end non-vacuity and concrete evaluation sanity checks for all four definition modules of
chapter `W3c` (`MapPhi`, `DefMu`, `BarLambda`, `SliceSystem`):

1. **Polynomial shear automorphism on `ℂ³` (`c84:aux:W3-def-Phi`):**
   * Standard finite weight `weight136 = (1, 3, 6) ∈ Γ_3` (`IsStandardWeight 0 weight136`).
   * Cubic holomorphic extension `f̃_0(w) = w_1^3 ∈ ℋ(1; (1, 3, 6))` on `J = {1, 2}`.
   * Proves `shearPhi {1, 2} cubicFtilde ∈ Kmaps weight136.recip`, `shearPhi {1, 2} cubicFtilde ≠ id`,
     and verifies `mapPhi_mem_Kmaps`, `isBiholomorphOn_mapPhi`, and `zero_mem_curveT`.

2. **Worked `m ≥ 3` slice/weight reduction model on `ℂ⁴` (`c84:aux:W3-def-mu`,
   `c84:aux:W3-def-barlambda`, `c84:aux:W3-def-slice`):**
   * Standard finite weight `weight1444 = (1, 4, 4, 4) ∈ Γ_4` (`p = 0`, `IsStandardWeight 0 weight1444`),
     plurisubharmonic function `ρ₁(w) = 2 Re w_0`, fields `L'_1 = -|w_1|² ∂_{w_0} + ∂_{w_1}`,
     `L'_2 = ∂_{w_2}`, `L'_3 = ∂_{w_3}`, and axis `modelAxisR = coordAxis 3` (`ℂ e_3`).
   * **(`defMu`)** Proves `defMu 0 modelLPrime 3 = 4`, `defMuCoeff 0 modelLPrime 3 3 = 1 ≠ 0`, and
     exhibits `modelWord = [(1, false), (1, false), (1, true)]` satisfying
     `Word.HasPropertyJ 0 4 weight1444.recip 1 modelWord` with `propJWeightSum = 3/4 < 1`.
   * **(`barLambda`)** Computes `evalListD (cplx modelRho1) (Word.realize modelLPrime modelWord) 0 = 1`,
     proves every length-2 word in `{1, 2}` vanishes identically along `modelAxisR`, and deduces the exact
     non-trivial value `barLambda 0 4 1 weight1444.recip modelLPrime modelRho1 modelAxisR = 3` (`< 4 = λ_2`),
     `defNu = 1`, `(3 : ℝ) ∈ W4.adm (W4.prefixWeight 1 weight1444)`, and
     `barLambdaWeight = (1, 3, 3) ∈ Γ_{3, 2}` (`IsStandardWeight 0`).
   * **(`sliceSystem`)** Applies `Ψ = diag(1, 1, 1, i)` (`Ψ(0, θ) = i θ e_3 ∈ R`) to obtain
     `sliceSystem 4 modelPsi modelBPrime θ` on `ℂ³`, proving `(s^θ_1)(ζ') = 2 Re ζ'_0` (non-constant,
     plurisubharmonic on `ℂ³`, vanishing at `0`), `(sliceParamData ...).sliceData θVec = sliceSystem ...`,
     and `slicePolyParam_mem_HclassParam`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C84.W3

namespace Catlin.Sanity.W3c

/-! ## Helper lemmas on `Fin 3` and `Fin 4` -/

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ## 1. Polynomial shear automorphism on `ℂ³` (`mapPhi`, `shearPhi`) -/

/-- Standard finite weight `Λ = (1, 3, 6) ∈ Γ_3`. -/
noncomputable def weight136 : Weight 3 where
  val
    | 0 => 1
    | 1 => ((3 : ℝ) : WithTop ℝ)
    | 2 => ((6 : ℝ) : WithTop ℝ)
  one_le i := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  adm k := by
    rcases fin3_cases k with rfl | rfl | rfl
    · right
      refine ⟨![1, 0, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 3)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      change ((1 : ℕ) : ℝ) * (1 : ℝ)⁻¹ = 1
      norm_num
    · right
      refine ⟨![0, 3, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]
      change ((0 : ℕ) : ℝ) * (1 : ℝ)⁻¹ + ((3 : ℕ) : ℝ) * (3 : ℝ)⁻¹ = 1
      norm_num
    · right
      refine ⟨fun i => if i = 2 then 6 else 0, by simp, ?_⟩
      have hIic : (Finset.Iic (2 : Fin 3)) = insert (2 : Fin 3) {0, 1} := by decide
      rw [hIic, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change ((6 : ℕ) : ℝ) * (6 : ℝ)⁻¹ +
        (((0 : ℕ) : ℝ) * (1 : ℝ)⁻¹ + ((0 : ℕ) : ℝ) * (3 : ℝ)⁻¹) = 1
      norm_num

theorem isStandardWeight_weight136 : IsStandardWeight 0 weight136 := by
  refine ⟨fun i => ?_, ⟨fun _ => rfl, fun j hj1 hjp => by omega⟩, fun j hj => ?_⟩
  · rcases fin3_cases i with rfl | rfl | rfl <;> simp [weight136]
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact absurd hj (by decide)
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)

/-- Cubic holomorphic shear polynomial `f̃_0(w) = w_1^3` (`0` on `J = {1, 2}`). -/
noncomputable def cubicFtilde (j : Fin 3) : Poly (Fin 3) :=
  if j = 0 then (Poly.z (1 : Fin 3)) ^ 3 else 0

private theorem cubicFtilde_zero_eq_monomial :
    cubicFtilde 0 = MvPolynomial.monomial (Finsupp.single (Sum.inl (1 : Fin 3)) 3) (1 : ℂ) := by
  simpa [cubicFtilde, Poly.z] using
    (MvPolynomial.X_pow_eq_monomial :
      (MvPolynomial.X (Sum.inl (1 : Fin 3)) : Poly (Fin 3)) ^ 3 = _)

theorem cubicShear_mem_Kmaps :
    shearPhi ({1, 2} : Finset (Fin 3)) cubicFtilde ∈ Kmaps weight136.recip := by
  refine shearPhi_mem_Kmaps (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · have hj0 : j = 0 := by rcases fin3_cases j with rfl | rfl | rfl <;> simp_all
    subst hj0
    rw [cubicFtilde_zero_eq_monomial]
    intro d hd
    rw [MvPolynomial.coeff_monomial] at hd
    by_cases hdeq : Finsupp.single (Sum.inl (1 : Fin 3)) 3 = d
    · subst hdeq
      rw [Finsupp.weight_apply,
        Finsupp.sum_single_index
          (h := fun i (c : ℕ) => c • Sum.elim weight136.recip weight136.recip i)
          (zero_smul ℕ _)]
      have hr0 : weight136.recip 0 = 1 := by change (1 : ℝ)⁻¹ = 1; norm_num
      have hr1 : weight136.recip 1 = (3 : ℝ)⁻¹ := rfl
      rw [Sum.elim_inl, hr0, hr1, nsmul_eq_mul]
      norm_num
    · simp [hdeq] at hd
  · have hj0 : j = 0 := by rcases fin3_cases j with rfl | rfl | rfl <;> simp_all
    subst hj0
    intro α β hc
    rw [cubicFtilde_zero_eq_monomial, Poly.zcoeff, MvPolynomial.coeff_monomial] at hc
    by_cases hdeq : Finsupp.single (Sum.inl (1 : Fin 3)) 3 = Poly.biIdx α β
    · funext k
      have hk := congrArg (fun d => d (Sum.inr k)) hdeq
      simpa [Finsupp.single_apply, Poly.biIdx_inr] using hk.symm
    · simp [hdeq] at hc
  · have hj0 : j = 0 := by rcases fin3_cases j with rfl | rfl | rfl <;> simp_all
    subst hj0
    intro α β hc i hi
    have hi0 : i = 0 := by rcases fin3_cases i with rfl | rfl | rfl <;> simp_all
    subst hi0
    rw [cubicFtilde_zero_eq_monomial, Poly.zcoeff, MvPolynomial.coeff_monomial] at hc
    by_cases hdeq : Finsupp.single (Sum.inl (1 : Fin 3)) 3 = Poly.biIdx α β
    · have ha := congrArg (fun d => d (Sum.inl 0)) hdeq
      have hb := congrArg (fun d => d (Sum.inr 0)) hdeq
      exact ⟨by simpa [Finsupp.single_apply, Poly.biIdx_inl] using ha.symm,
        by simpa [Finsupp.single_apply, Poly.biIdx_inr] using hb.symm⟩
    · simp [hdeq] at hc

theorem cubicShear_ne_id :
    shearPhi ({1, 2} : Finset (Fin 3)) cubicFtilde ≠ id := by
  intro heq
  have hval := congrArg (fun F : Cn 3 → Cn 3 => F (Cn.e 1) 0) heq
  have h0not : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  rw [shearPhi_of_notMem cubicFtilde h0not] at hval
  have hfn : Poly.toFn (cubicFtilde 0) (projSubspace ({1, 2} : Finset (Fin 3)) (Cn.e 1)) = 1 := by
    change Poly.zeval ((Poly.z (1 : Fin 3)) ^ 3)
      (fun j => projSubspace ({1, 2} : Finset (Fin 3)) (Cn.e 1) j) = 1
    rw [pow_three, Poly.zeval_mul, Poly.zeval_mul, Poly.zeval_z]
    have hp1 : projSubspace ({1, 2} : Finset (Fin 3)) (Cn.e 1) 1 = 1 := by simp [projSubspace]
    rw [hp1]
    norm_num
  rw [hfn] at hval
  have he0 : (Cn.e (1 : Fin 3) : Cn 3) 0 = 0 := by simp
  change (Cn.e (1 : Fin 3) : Cn 3) 0 + 1 = (Cn.e (1 : Fin 3) : Cn 3) 0 at hval
  rw [he0, zero_add] at hval
  exact one_ne_zero hval

theorem mapPhi_sanity_on_C3 (D : BoundaryData 3) :
    mapPhi D weight136.recip (VField.coord 2) ∈ Kmaps weight136.recip ∧
    IsBiholomorphOn (mapPhi D weight136.recip (VField.coord 2)) Set.univ Set.univ ∧
    (0 : Cn 3) ∈ curveT D weight136.recip (VField.coord 2) := by
  have hpos : ∀ j : Fin 3, 0 < weight136.recip j :=
    (weight136.isFinite_iff_recip_pos.mp isStandardWeight_weight136.isFinite)
  exact ⟨mapPhi_mem_Kmaps D weight136.recip (VField.coord 2),
    isBiholomorphOn_mapPhi D weight136.recip (VField.coord 2),
    zero_mem_curveT D hpos (VField.coord 2)⟩

/-! ## 2. Worked `m ≥ 3` model on `ℂ⁴` (`defMu`, `barLambda`, `sliceSystem`) -/

/-- Standard finite weight `Λ = (1, 4, 4, 4) ∈ Γ_4`. -/
noncomputable def weight1444 : Weight 4 where
  val k := if k.val = 0 then 1 else ((4 : ℝ) : WithTop ℝ)
  one_le i := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp_all
  adm k := by
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · right
      refine ⟨fun i => if i = 0 then 1 else 0, by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 4)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      change ((1 : ℕ) : ℝ) * (1 : ℝ)⁻¹ = 1
      norm_num
    · right
      refine ⟨fun i => if i = 1 then 4 else 0, by simp, ?_⟩
      have hIic : (Finset.Iic (1 : Fin 4)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]
      change ((0 : ℕ) : ℝ) * (1 : ℝ)⁻¹ + ((4 : ℕ) : ℝ) * (4 : ℝ)⁻¹ = 1
      norm_num
    · right
      refine ⟨fun i => if i = 2 then 4 else 0, by simp, ?_⟩
      have hIic : (Finset.Iic (2 : Fin 4)) = insert (2 : Fin 4) {0, 1} := by decide
      rw [hIic, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change ((4 : ℕ) : ℝ) * (4 : ℝ)⁻¹ +
        (((0 : ℕ) : ℝ) * (1 : ℝ)⁻¹ + ((0 : ℕ) : ℝ) * (4 : ℝ)⁻¹) = 1
      norm_num
    · right
      refine ⟨fun i => if i = 3 then 4 else 0, by simp, ?_⟩
      have hIic : (Finset.Iic (3 : Fin 4)) =
          insert (3 : Fin 4) (insert (2 : Fin 4) {0, 1}) := by decide
      rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
      change ((4 : ℕ) : ℝ) * (4 : ℝ)⁻¹ +
        (((0 : ℕ) : ℝ) * (4 : ℝ)⁻¹ +
          (((0 : ℕ) : ℝ) * (1 : ℝ)⁻¹ + ((0 : ℕ) : ℝ) * (4 : ℝ)⁻¹)) = 1
      norm_num

theorem isStandardWeight_weight1444 : IsStandardWeight 0 weight1444 := by
  refine ⟨fun i => ?_, ⟨fun _ => rfl, fun j hj1 hjp => by omega⟩, fun j hj => ?_⟩
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [weight1444]
  · rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact absurd hj (by decide)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)

/-- Model defining function `ρ₁(w) = 2 Re w_0` on `ℂ⁴`. -/
def modelRho1 (w : Cn 4) : ℝ := 2 * (w 0).re

private theorem cplx_modelRho1_eq :
    cplx modelRho1 = fun w : Cn 4 => w 0 + conj (w 0) := by
  funext w
  simp only [cplx, modelRho1]
  apply Complex.ext
  · simp; ring
  · simp

private theorem dz_cplx_modelRho1 (k : Fin 4) (z : Cn 4) :
    dz k (cplx modelRho1) z = if (0 : Fin 4) = k then 1 else 0 := by
  rw [cplx_modelRho1_eq]
  have hd1 : DifferentiableAt ℝ (fun w : Cn 4 => w 0) z :=
    ((EuclideanSpace.proj (0 : Fin 4) : Cn 4 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun w : Cn 4 => conj (w 0)) z :=
    Complex.conjCLE.differentiableAt.comp z hd1
  have hbar : dz k (fun w : Cn 4 => conj (w 0)) z = 0 := by
    rw [← conj_dzbar (f := fun w : Cn 4 => w 0), dzbar_coord, map_zero]
  change dzDir (Cn.e k) (fun w : Cn 4 => w 0 + conj (w 0)) z = _
  rw [dzDir_add hd1 hd2, show dzDir (Cn.e k) (fun w : Cn 4 => w 0) z =
      dz k (fun w : Cn 4 => w 0) z from rfl,
    show dzDir (Cn.e k) (fun w : Cn 4 => conj (w 0)) z =
      dz k (fun w : Cn 4 => conj (w 0)) z from rfl,
    dz_coord, hbar, add_zero]

private theorem dzbar_cplx_modelRho1 (k : Fin 4) (z : Cn 4) :
    dzbar k (cplx modelRho1) z = if (0 : Fin 4) = k then 1 else 0 := by
  rw [dzbar_cplx, dz_cplx_modelRho1]
  by_cases hk : (0 : Fin 4) = k <;> simp [hk]

theorem isPshOn_modelRho1 : IsPshOn Set.univ modelRho1 := by
  have hsm : ContDiff ℝ ∞ modelRho1 :=
    contDiff_const.mul
      (Complex.reCLM.contDiff.comp
        (((EuclideanSpace.proj (0 : Fin 4) : Cn 4 →L[ℂ] ℂ).restrictScalars ℝ).contDiff))
  refine ⟨(hsm.of_le (by decide)).contDiffOn, fun z _ ξ => ?_⟩
  unfold LeviForm
  rw [leviAt_def]
  have h0 : ∀ a b : Fin 4, dz a (dzbar b (cplx modelRho1)) z = 0 := by
    intro a b
    have heq : dzbar b (cplx modelRho1) = fun _ => if (0 : Fin 4) = b then 1 else 0 :=
      funext fun y => dzbar_cplx_modelRho1 b y
    rw [heq]
    exact dzDir_const (Cn.e a) _ z
  simp [h0]

/-- Model `(1,0)` vector fields on `ℂ⁴`:
`L'_1 = -|w_1|² ∂_{w_0} + ∂_{w_1}`, `L'_2 = ∂_{w_2}`, `L'_3 = ∂_{w_3}`. -/
noncomputable def modelLPrime : Fin 4 → VField 4
  | 0 => 0
  | 1 => fun w => (-(w 1) * conj (w 1)) • Cn.e 0 + Cn.e 1
  | 2 => VField.coord 2
  | 3 => VField.coord 3

/-- Sanity check for `defMu` (`c84:aux:W3-def-mu`): `defMu 0 modelLPrime 3 = 4` and
`defMuCoeff 0 modelLPrime 3 3 = 1`. -/
theorem defMu_modelLPrime_eq :
    defMu 0 modelLPrime 3 = 4 ∧ defMuCoeff 0 modelLPrime 3 3 = 1 := by
  have hL0 : modelLPrime 1 0 = Cn.e 1 ∧ modelLPrime 2 0 = Cn.e 2 ∧ modelLPrime 3 0 = Cn.e 3 := by
    refine ⟨?_, rfl, rfl⟩
    apply Cn.ext
    intro j
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [modelLPrime]
  have hmem4 : (Cn.e (3 : Fin 4) : Cn 4) ∈ fieldZeroSpan 0 4 modelLPrime := by
    refine mem_fieldZeroSpan_iff.mpr ⟨fun i => if i = 3 then 1 else 0, fun i hi => ?_, ?_⟩
    · have hi3 : i ≠ 3 := fun h => hi (by subst h; simp)
      simp [hi3]
    · simp [hL0.2.2]
  have hnot_lt : ∀ k < 4, (Cn.e (3 : Fin 4) : Cn 4) ∉ fieldZeroSpan 0 k modelLPrime := by
    intro k hk hmem
    obtain ⟨d, hd_out, hd_eq⟩ := mem_fieldZeroSpan_iff.mp hmem
    have hcoord3 := congrArg (fun v : Cn 4 => v 3) hd_eq
    have hd0 : d 0 = 0 := hd_out 0 (by simp)
    have hd3 : d 3 = 0 := hd_out 3 (by simp; omega)
    have hsum : (∑ i : Fin 4, d i • modelLPrime i 0) 3 = 0 := by
      have huniv : (Finset.univ : Finset (Fin 4)) =
          insert 0 (insert 1 (insert 2 {3})) := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [hd0, hd3, hL0.1, hL0.2.1, hL0.2.2]
    rw [hsum] at hcoord3
    simp at hcoord3
  have hmu : defMu 0 modelLPrime 3 = 4 := (defMu_eq_iff hmem4).mpr ⟨hmem4, hnot_lt⟩
  refine ⟨hmu, ?_⟩
  have hlin : LinearIndependent ℂ
      (fun i : ↥(fieldZeroFinset 4 0 (defMu 0 modelLPrime 3)) => modelLPrime i.1 0) := by
    suffices ∀ m : ℕ, m = 4 →
        LinearIndependent ℂ (fun i : ↥(fieldZeroFinset 4 0 m) => modelLPrime i.1 0) from
      this _ hmu
    rintro _ rfl
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hval := congrArg (fun v : Cn 4 => v x.1) hg
    have hx_mem : x.1 ∈ fieldZeroFinset 4 0 4 := x.2
    have hx_cases : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := by
      rcases fin4_cases x.1 with h0 | h1 | h2 | h3
      · rw [h0] at hx_mem; simp at hx_mem
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have hsum_x : (∑ y : ↥(fieldZeroFinset 4 0 4),
        g y • modelLPrime y.1 0) x.1 = g x := by
      have hproj_sum : (∑ y : ↥(fieldZeroFinset 4 0 4),
            g y • modelLPrime y.1 0) x.1 =
          ∑ y : ↥(fieldZeroFinset 4 0 4),
            (g y • modelLPrime y.1 0) x.1 :=
        map_sum (EuclideanSpace.proj x.1 : Cn 4 →L[ℂ] ℂ)
          (fun y : ↥(fieldZeroFinset 4 0 4) => g y • modelLPrime y.1 0) Finset.univ
      rw [hproj_sum]
      have hterm : ∀ y : ↥(fieldZeroFinset 4 0 4),
          (g y • modelLPrime y.1 0) x.1 = if y = x then g x else 0 := by
        intro y
        have hy_mem : y.1 ∈ fieldZeroFinset 4 0 4 := y.2
        have hy_cases : y.1 = 1 ∨ y.1 = 2 ∨ y.1 = 3 := by
          rcases fin4_cases y.1 with h0 | h1 | h2 | h3
          · rw [h0] at hy_mem; simp at hy_mem
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        by_cases hyx : y = x
        · subst hyx
          rcases hx_cases with hx1 | hx2 | hx3
          · rw [hx1, hL0.1]; simp
          · rw [hx2, hL0.2.1]; simp
          · rw [hx3, hL0.2.2]; simp
        · have hyx_val : y.1 ≠ x.1 := fun h => hyx (Subtype.ext h)
          rcases hy_cases with hy1 | hy2 | hy3
          · rw [hy1, hL0.1]
            have hne : x.1 ≠ 1 := fun h => hyx_val (hy1.trans h.symm)
            simp [hyx, hne]
          · rw [hy2, hL0.2.1]
            have hne : x.1 ≠ 2 := fun h => hyx_val (hy2.trans h.symm)
            simp [hyx, hne]
          · rw [hy3, hL0.2.2]
            have hne : x.1 ≠ 3 := fun h => hyx_val (hy3.trans h.symm)
            simp [hyx, hne]
      rw [Finset.sum_congr rfl fun y _ => hterm y]
      simp
    rw [hsum_x] at hval
    simpa using hval
  have hc_eq := defMuCoeff_unique hmem4 hlin
    (c := fun i => if i = 3 then 1 else 0)
    (fun i hi => by
      have hi3 : i ≠ 3 := fun h => hi (by rw [hmu, h]; simp)
      simp [hi3])
    (by simp [hL0.2.2])
  exact (congrFun hc_eq 3).symm

/-- Candidate length-3 word `w₀ = [(1, false), (1, false), (1, true)]` (`[L'_2, L'_2, L̄'_2]`). -/
def modelWord : Word 4 :=
  [(1, false), (1, false), (1, true)]

/-- Axis `R = coordAxis 3` (`ℂ e_4` in `ℂ⁴`). -/
def modelAxisR : Set (Cn 4) :=
  coordAxis 3

theorem hasPropertyJ_modelWord :
    Word.HasPropertyJ 0 4 weight1444.recip 1 modelWord := by
  refine ⟨by decide, by decide, by decide, by simp [Word.IsOrdered, modelWord], ?_, ?_⟩
  · intro x hx
    simp only [modelWord, _root_.List.mem_cons, _root_.List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · have hfin : fieldZeroFinset 4 0 (4 - 1) = {1, 2} := by decide
    have hc1 : Word.countIdx modelWord 1 = 3 := by decide
    have hc2 : Word.countIdx modelWord 2 = 0 := by decide
    have hr1 : weight1444.recip 1 = (4 : ℝ)⁻¹ := rfl
    have hr2 : weight1444.recip 2 = (4 : ℝ)⁻¹ := rfl
    rw [propJWeightSum, hfin, Finset.sum_pair (by decide), hc1, hc2, hr1, hr2]
    norm_num

private theorem d_modelRho1_eq_coeff0 (Z : CVField 4) (z : Cn 4) :
    CVField.d (cplx modelRho1) Z z = Z.hol.coeff 0 z := by
  simp only [CVField.d, dAt_def]
  have huniv : (Finset.univ : Finset (Fin 4)) =
      insert 0 (insert 1 (insert 2 {3})) := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [dz_cplx_modelRho1]

private theorem dzbar_neg_normSq1 (k : Fin 4) (z : Cn 4) :
    dzbar k (fun y : Cn 4 => -(y 1) * conj (y 1)) z = if (1 : Fin 4) = k then -(z 1) else 0 := by
  have hd1 : DifferentiableAt ℝ (fun y : Cn 4 => -(y 1)) z :=
    (((EuclideanSpace.proj (1 : Fin 4) : Cn 4 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).neg
  have hd2 : DifferentiableAt ℝ (fun y : Cn 4 => conj (y 1)) z :=
    Complex.conjCLE.differentiableAt.comp z
      (((EuclideanSpace.proj (1 : Fin 4) : Cn 4 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)
  rw [dzbar_mul hd1 hd2]
  have h1 : dzbar k (fun y : Cn 4 => -(y 1)) z = 0 := by
    have hhol : DifferentiableAt ℂ (fun y : Cn 4 => -(y 1)) z :=
      ((EuclideanSpace.proj (1 : Fin 4) : Cn 4 →L[ℂ] ℂ).differentiableAt).neg
    exact dzbar_of_differentiableAt_complex hhol k
  have h2 : dzbar k (fun y : Cn 4 => conj (y 1)) z = if (1 : Fin 4) = k then 1 else 0 := by
    rw [← conj_dz (f := fun y : Cn 4 => y 1), dz_coord]
    by_cases hk : (1 : Fin 4) = k <;> simp [hk]
  rw [h1, zero_mul, zero_add, h2]
  by_cases hk : (1 : Fin 4) = k <;> simp [hk]

private theorem bracket_L1_L1bar_d_rho1 :
    CVField.d (cplx modelRho1)
      ((CVField.ofHol (modelLPrime 1)).bracket (CVField.ofBar (modelLPrime 1))) =
      fun z : Cn 4 => z 1 := by
  funext z
  rw [d_modelRho1_eq_coeff0]
  change (CVField.ofHol (modelLPrime 1)).apply
      ((CVField.ofBar (modelLPrime 1)).hol.coeff 0) z -
    (CVField.ofBar (modelLPrime 1)).apply ((modelLPrime 1).coeff 0) z = z 1
  have hbar_hol0 : (CVField.ofBar (modelLPrime 1)).hol.coeff 0 = fun _ => 0 := rfl
  have hL1_c0 : (modelLPrime 1).coeff 0 = fun y => -(y 1) * conj (y 1) := by
    funext y
    simp [modelLPrime, VField.coeff]
  rw [hbar_hol0, hL1_c0]
  have happ0 : (CVField.ofHol (modelLPrime 1)).apply (fun _ : Cn 4 => (0 : ℂ)) z = 0 := by
    simp [CVField.apply, VField.apply_def, VField.applyBar_def, dz, dzbar]
  rw [happ0, zero_sub]
  simp only [CVField.ofBar, CVField.apply, VField.apply_def, VField.applyBar_def,
    dzbar_neg_normSq1]
  have huniv : (Finset.univ : Finset (Fin 4)) =
      insert 0 (insert 1 (insert 2 {3})) := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [modelLPrime]

theorem evalListD_modelWord_zero :
    evalListD (cplx modelRho1) (Word.realize modelLPrime modelWord) 0 = 1 := by
  change evalListD (cplx modelRho1)
    [CVField.ofHol (modelLPrime 1), CVField.ofHol (modelLPrime 1),
      CVField.ofBar (modelLPrime 1)] 0 = 1
  rw [evalListD_cons_of_two_le _ _ (by simp), evalListD_pair, bracket_L1_L1bar_d_rho1]
  simp only [CVField.ofHol, CVField.apply, VField.apply_def, VField.applyBar_def, dz_coord]
  have huniv : (Finset.univ : Finset (Fin 4)) =
      insert 0 (insert 1 (insert 2 {3})) := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [modelLPrime]

private theorem dz_neg_normSq1 (k : Fin 4) (z : Cn 4) :
    dz k (fun y : Cn 4 => -(y 1) * conj (y 1)) z =
      if (1 : Fin 4) = k then -conj (z 1) else 0 := by
  have hself : (fun y : Cn 4 => conj (-(y 1) * conj (y 1))) =
      fun y : Cn 4 => -(y 1) * conj (y 1) := by
    funext y
    simp only [map_mul, map_neg, Complex.conj_conj]
    ring
  apply Complex.conjCLE.injective
  change conj (dz k (fun y : Cn 4 => -(y 1) * conj (y 1)) z) = _
  rw [conj_dz, hself, dzbar_neg_normSq1]
  by_cases hk : (1 : Fin 4) = k <;> simp [hk]

private theorem cvfield_apply_zero (X : CVField 4) (z : Cn 4) :
    X.apply (fun _ : Cn 4 => (0 : ℂ)) z = 0 := by
  simp [CVField.apply_def, dz, dzbar]

private theorem apply_hol_coeff0_eq_zero_on_axis (X : CVField 4) {xb : Fin 4 × Bool}
    (hxb : xb.1 = 1 ∨ xb.1 = 2) {z : Cn 4} (hz : z ∈ modelAxisR) :
    X.apply
      ((if xb.2 then CVField.ofBar (modelLPrime xb.1)
        else CVField.ofHol (modelLPrime xb.1)).hol.coeff 0) z = 0 := by
  have hz1 : z 1 = 0 := hz 1 (by decide)
  rcases xb with ⟨i, b⟩
  rcases hxb with rfl | rfl
  · cases b
    · have hc : (CVField.ofHol (modelLPrime 1)).hol.coeff 0 =
          fun y : Cn 4 => -(y 1) * conj (y 1) := by
        funext y; simp [modelLPrime, VField.coeff]
      simp only [Bool.false_eq_true, ↓reduceIte, hc, CVField.apply_def,
        dz_neg_normSq1, dzbar_neg_normSq1, hz1, map_zero, neg_zero, ite_self, mul_zero,
        Finset.sum_const_zero, add_zero]
    · have hc : (if true then CVField.ofBar (modelLPrime 1)
          else CVField.ofHol (modelLPrime 1)).hol.coeff 0 = fun _ : Cn 4 => 0 := by
        funext y; change (0 : Cn 4) 0 = 0; simp
      rw [hc]
      exact cvfield_apply_zero X z
  · cases b
    · have hc : (if false then CVField.ofBar (modelLPrime 2)
          else CVField.ofHol (modelLPrime 2)).hol.coeff 0 = fun _ : Cn 4 => 0 := by
        funext y; change (Cn.e (2 : Fin 4) : Cn 4) 0 = 0; simp
      rw [hc]
      exact cvfield_apply_zero X z
    · have hc : (if true then CVField.ofBar (modelLPrime 2)
          else CVField.ofHol (modelLPrime 2)).hol.coeff 0 = fun _ : Cn 4 => 0 := by
        funext y; change (0 : Cn 4) 0 = 0; simp
      rw [hc]
      exact cvfield_apply_zero X z

private theorem evalListD_pair_eq_zero_on_axis {x₁ x₂ : Fin 4 × Bool}
    (hx₁ : x₁.1 = 1 ∨ x₁.1 = 2) (hx₂ : x₂.1 = 1 ∨ x₂.1 = 2)
    {z : Cn 4} (hz : z ∈ modelAxisR) :
    evalListD (cplx modelRho1) (Word.realize modelLPrime [x₁, x₂]) z = 0 := by
  change CVField.d (cplx modelRho1)
    ((if x₁.2 then CVField.ofBar (modelLPrime x₁.1) else CVField.ofHol (modelLPrime x₁.1)).bracket
      (if x₂.2 then CVField.ofBar (modelLPrime x₂.1) else CVField.ofHol (modelLPrime x₂.1))) z = 0
  rw [d_modelRho1_eq_coeff0]
  change (if x₁.2 then CVField.ofBar (modelLPrime x₁.1)
      else CVField.ofHol (modelLPrime x₁.1)).apply
        ((if x₂.2 then CVField.ofBar (modelLPrime x₂.1)
          else CVField.ofHol (modelLPrime x₂.1)).hol.coeff 0) z -
    (if x₂.2 then CVField.ofBar (modelLPrime x₂.1)
      else CVField.ofHol (modelLPrime x₂.1)).apply
        ((if x₁.2 then CVField.ofBar (modelLPrime x₁.1)
          else CVField.ofHol (modelLPrime x₁.1)).hol.coeff 0) z = 0
  rw [apply_hol_coeff0_eq_zero_on_axis _ hx₂ hz, apply_hol_coeff0_eq_zero_on_axis _ hx₁ hz,
    sub_self]

/-- Exact computation of `barLambda = 3` (`< 4 = λ_2`) and `defNu = 1` on the worked `ℂ⁴` model
(`c84:aux:W3-def-barlambda`). -/
theorem barLambda_model_eq_three :
    barLambda 0 4 1 weight1444.recip modelLPrime modelRho1 modelAxisR = 3 ∧
    defNu 0 4 weight1444.recip modelLPrime modelRho1 modelAxisR = 1 := by
  have hcand : IsBarLambdaWord 0 4 1 weight1444.recip modelLPrime modelRho1 modelAxisR
      modelWord := by
    refine ⟨(Word.hasPropertyJNat_succ_iff 0 4 1 weight1444.recip modelWord).mpr
      ⟨by decide, hasPropertyJ_modelWord⟩, 0, zero_mem_coordAxis 3, ?_⟩
    rw [evalListD_modelWord_zero]
    exact one_ne_zero
  have hne : ExistsNonzeroPropJOn 0 4 1 weight1444.recip modelLPrime modelRho1 modelAxisR :=
    ⟨modelWord, hcand.1, hcand.2⟩
  have hrec : ∀ hν : 1 < 4, 0 < weight1444.recip ⟨1, hν⟩ := fun _ => by
    change 0 < (4 : ℝ)⁻¹
    norm_num
  have hleast := isLeast_barLambda hrec hne
  have hle3 : barLambda 0 4 1 weight1444.recip modelLPrime modelRho1 modelAxisR ≤ 3 := by
    have hw_lam : wordLambda 0 4 1 weight1444.recip modelWord = 3 := by
      rw [wordLambda_self_eq_length weight1444.recip hasPropertyJ_modelWord.2.2.2.2.1]
      rfl
    simpa [hw_lam] using hleast.2 ⟨modelWord, hcand, rfl⟩
  have hge3 : 3 ≤ barLambda 0 4 1 weight1444.recip modelLPrime modelRho1 modelAxisR := by
    obtain ⟨w₀, ⟨hw₀_nat, z, hzR, hnz⟩, hbar_eq⟩ := hleast.1
    obtain ⟨_, hw₀⟩ := (Word.hasPropertyJNat_succ_iff 0 4 1 weight1444.recip w₀).mp hw₀_nat
    have hlen_ge3 : 3 ≤ w₀.length := by
      have hlen2 : 2 ≤ w₀.length := hw₀.2.2.1
      by_contra hlt3
      have hlen_eq2 : w₀.length = 2 := by omega
      rcases w₀ with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩
      · simp at hlen_eq2
      · simp at hlen_eq2
      · have hx1_in := hw₀.2.2.2.2.1 x₁ (by simp)
        have hx2_in := hw₀.2.2.2.2.1 x₂ (by simp)
        have hx1_12 : x₁.1 = 1 ∨ x₁.1 = 2 := by
          rcases fin4_cases x₁.1 with h0 | h1 | h2 | h3
          · rw [h0] at hx1_in; exact absurd hx1_in (by decide)
          · exact Or.inl h1
          · exact Or.inr h2
          · rw [h3] at hx1_in; exact absurd hx1_in (by decide)
        have hx2_12 : x₂.1 = 1 ∨ x₂.1 = 2 := by
          rcases fin4_cases x₂.1 with h0 | h1 | h2 | h3
          · rw [h0] at hx2_in; exact absurd hx2_in (by decide)
          · exact Or.inl h1
          · exact Or.inr h2
          · rw [h3] at hx2_in; exact absurd hx2_in (by decide)
        exact hnz (evalListD_pair_eq_zero_on_axis hx1_12 hx2_12 hzR)
      · simp at hlen_eq2
    rw [hbar_eq, wordLambda_self_eq_length weight1444.recip hw₀.2.2.2.2.1]
    exact_mod_cast hlen_ge3
  refine ⟨le_antisymm hle3 hge3, ?_⟩
  have hex_nu : ∃ ν : ℕ, 0 + 1 ≤ ν ∧ ν + 2 ≤ 4 ∧
      ExistsNonzeroPropJOn 0 4 ν weight1444.recip modelLPrime modelRho1 modelAxisR :=
    ⟨1, le_rfl, by decide, hne⟩
  have hnu_ge := le_defNu 0 4 weight1444.recip modelLPrime modelRho1 modelAxisR
  have hnu_le : defNu 0 4 weight1444.recip modelLPrime modelRho1 modelAxisR ≤ 1 := by
    by_contra hgt
    exact (defNu_spec hex_nu).2.2 1 (by omega) le_rfl hne
  omega

/-- Admissibility of `barLambda = 3` and standardness of `barLambdaWeight = (1, 3, 3) ∈ Γ_{3, 2}`. -/
theorem barLambdaWeight_model_props :
    ∃ hbar : (3 : ℝ) ∈ W4.adm (W4.prefixWeight 1 weight1444),
      (barLambdaWeight 4 1 hbar).InGammaNV 2 ∧
      IsStandardWeight 0 (barLambdaWeight 4 1 hbar) := by
  have hup : 1 ≤ barUpperCount 1 4 modelWord := by
    rw [barUpperCount_self_eq_length hasPropertyJ_modelWord.2.2.2.2.1]
    decide
  have hlo : barLowerSum 0 1 weight1444.recip modelWord < 1 := by
    rw [barLowerSum_self]
    norm_num
  have hw_lam : wordLambda 0 4 1 weight1444.recip modelWord = 3 := by
    rw [wordLambda_self_eq_length weight1444.recip hasPropertyJ_modelWord.2.2.2.2.1]
    rfl
  have hlast : weight1444.toRealTuple 0 ≤ wordLambda 0 4 1 weight1444.recip modelWord := by
    have h0 : weight1444.toRealTuple 0 = 1 := by
      simp [Weight.toRealTuple, Weight.recip, weight1444]
    rw [h0, hw_lam]
    norm_num
  have hadm : (3 : ℝ) ∈ W4.adm (W4.prefixWeight 1 weight1444) := by
    rw [← hw_lam]
    exact wordLambda_mem_adm isStandardWeight_weight1444.isFinite le_rfl (by decide) hup hlo hlast
  exact ⟨hadm, barLambdaWeight_inGammaNV 4 1 hadm,
    barLambdaWeight_isStandardWeight isStandardWeight_weight1444 4 le_rfl (by decide) hadm le_rfl⟩

/-! ## 3. Worked slice system on `ℂ³` (`c84:aux:W3-def-slice`) -/

/-- Block-diagonal linear map `Ψ(ζ) = (ζ_0, ζ_1, ζ_2, i ζ_3)` (`Ψ(0, θ) = i θ e_3 ∈ R`, matching
`c84:aux:W3-zeta` (c)). -/
def modelPsi : Cn 4 → Cn 4 :=
  psiMap (Matrix.diagonal ![1, 1, 1, Complex.I])

/-- Model boundary-system data `ℬ'` on `ℂ⁴`. -/
noncomputable def modelBPrime : BoundaryData 4 where
  r := fun k => if k = 0 then modelRho1 else 0
  L := modelLPrime
  c := fun _ => 4
  w := fun _ => modelWord
  useIm := fun _ => false

theorem sliceSystem_model_sanity (θ : ℂ) (θVec : Cn 1) :
    modelPsi (sliceOrigin 4 θ) = (Complex.I * θ) • (Cn.e (3 : Fin 4) : Cn 4) ∧
    (∀ ζ' : Cn 3, (sliceSystem 4 modelPsi modelBPrime θ).r 0 ζ' = 2 * (ζ' 0).re) ∧
    (sliceSystem 4 modelPsi modelBPrime θ).r 0 0 = 0 ∧
    (sliceSystem 4 modelPsi modelBPrime θ).r 0 (Cn.e 0) = 2 ∧
    IsPshOn Set.univ ((sliceSystem 4 modelPsi modelBPrime θ).r 0) ∧
    (sliceParamData 4 modelPsi modelBPrime).sliceData θVec =
      sliceSystem 4 modelPsi modelBPrime (θVec 0) ∧
    slicePolyParam 4 (Poly.z (0 : Fin 4) + Poly.zbar (0 : Fin 4)) ∈
      HclassParam (N := 1)
        (fun i : Fin (4 - 1) => weight1444.recip ⟨i.val, by omega⟩)
        (weight1444.recip ⟨4 - 1, by omega⟩)⁻¹ 1 := by
  have hpsi_apply : ∀ z : Cn 4,
      modelPsi z 0 = z 0 ∧ modelPsi z 3 = Complex.I * z 3 := by
    intro z
    constructor <;>
    · rw [modelPsi, psiMap_apply]
      have huniv : (Finset.univ : Finset (Fin 4)) =
          insert 0 (insert 1 (insert 2 {3})) := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [Matrix.diagonal]
  have horigin : modelPsi (sliceOrigin 4 θ) = (Complex.I * θ) • (Cn.e (3 : Fin 4) : Cn 4) := by
    apply Cn.ext
    intro j
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · rw [(hpsi_apply _).1]
      simp [sliceOrigin, sliceEmbed]
    · rw [modelPsi, psiMap_apply]
      have huniv : (Finset.univ : Finset (Fin 4)) =
          insert 0 (insert 1 (insert 2 {3})) := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [Matrix.diagonal, sliceOrigin, sliceEmbed]
    · rw [modelPsi, psiMap_apply]
      have huniv : (Finset.univ : Finset (Fin 4)) =
          insert 0 (insert 1 (insert 2 {3})) := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [Matrix.diagonal, sliceOrigin, sliceEmbed]
    · rw [(hpsi_apply _).2]
      simp [sliceOrigin, sliceEmbed]
  have hr0_eq : ∀ ζ' : Cn 3,
      (sliceSystem 4 modelPsi modelBPrime θ).r 0 ζ' = 2 * (ζ' 0).re := by
    intro ζ'
    rw [sliceSystem_r_of_lt modelPsi modelBPrime θ (by decide : (0 : Fin 3).val < 4)]
    change modelRho1 (modelPsi (sliceEmbed 4 ζ' θ)) = 2 * (ζ' 0).re
    unfold modelRho1
    rw [(hpsi_apply (sliceEmbed 4 ζ' θ)).1,
      sliceEmbed_of_lt ζ' θ (by decide : (0 : Fin 4).val < 4 - 1)]
    rfl
  have hpsh : IsPshOn Set.univ ((sliceSystem 4 modelPsi modelBPrime θ).r 0) := by
    have heq_fn : (sliceSystem 4 modelPsi modelBPrime θ).r 0 =
        fun ζ' : Cn (4 - 1) => modelRho1 (sliceEmbed 4 ζ' θ) := by
      funext ζ'
      rw [hr0_eq ζ']
      simp [modelRho1, sliceEmbed]
    rw [heq_fn]
    exact isPshOn_sliceEmbed isPshOn_modelRho1 4 θ
  have hpoly_hom : (Poly.z (0 : Fin 4) + Poly.zbar (0 : Fin 4) : Poly (Fin 4)) ∈
      Hclass weight1444.recip 1 := by
    have hr0 : weight1444.recip 0 = 1 := by change (1 : ℝ)⁻¹ = 1; norm_num
    rw [← hr0]
    have hz : (Poly.z (0 : Fin 4) : Poly (Fin 4)) ∈
        Hclass weight1444.recip (weight1444.recip 0) := by
      simpa [Hclass, Poly.IsHomog, Poly.z] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight1444.recip weight1444.recip)
          (Sum.inl (0 : Fin 4)))
    have hzbar : (Poly.zbar (0 : Fin 4) : Poly (Fin 4)) ∈
        Hclass weight1444.recip (weight1444.recip 0) := by
      simpa [Hclass, Poly.IsHomog, Poly.zbar] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight1444.recip weight1444.recip)
          (Sum.inr (0 : Fin 4)))
    exact Hclass.add hz hzbar
  exact ⟨horigin, hr0_eq, by rw [hr0_eq]; simp, by rw [hr0_eq]; simp, hpsh, rfl,
    slicePolyParam_mem_HclassParam (by decide) le_rfl hpoly_hom⟩

end Catlin.Sanity.W3c
