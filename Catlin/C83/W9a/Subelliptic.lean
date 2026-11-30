import Catlin.C83.W9a.TangentialNorm
import Catlin.C87.W5a.SubellipticEstimate

/-!
# Catlin.C83.W9a.Subelliptic

The test-form space `𝒟^{p,q}(V)` (`DpqW9`) and local subelliptic estimates of order `ε > 0` for
`(p,q)`-forms near `z₀ ∈ bΩ` (Definition 19.6, blueprint `c83:aux:W9-subelliptic`, local
restatement of `c87:def:subelliptic`).

## Main declarations

* `VanishesOutsideCompactInClosure Ω V f`: `f` vanishes on `Ω̄ \ K` for some compact
  `K ⊆ V ∩ Ω̄`, proved equivalent on bounded `Ω` to W5's `C87.SupportedInClosure Ω V f`
  (`vanishesOutsideCompactInClosure_iff_supportedInClosure`).
* `coframeCoeff om f` and `VanishesNormalAt S z f`: normal-component boundary condition
  `ϕ_{IJ}(z) = 0` whenever `n ∈ J`, taken in any adapted `g_z`-orthonormal coframe
  `ω_n = ∂r / |∂r|_g`, with **proved coframe-independence** (`vanishesNormalAt_iff_of_adaptedCoframe`:
  any two such coframes differ by a unitary change of `ω_1, …, ω_{n-1}` only).
* `DpqW9 S V p q`: W9's test-form space `𝒟^{p,q}(V)` (`1 ≤ q ≤ n`, `SmoothOnClosureW9 S.Ω ϕ`,
  `VanishesOutsideCompactInClosure S.Ω V ϕ`, and `VanishesNormalAt S z (ϕ z)` on `bΩ ∩ V`),
  with system characterization `mem_DpqW9_iff_sys`, monotonicity in `V`, and `ℂ`-vector-space
  closure.
* `SubellipticOnOpen`, `SubellipticOn`, and primary blueprint node
  `Catlin.C83.W9.subelliptic S p q ε` (`[c83:aux:W9-subelliptic]`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal

namespace Catlin.C83.W9

/-! ## 1. Compact support in `V ∩ Ω̄` and coframe-independent normal vanishing -/

section SupportAndNormalCondition

variable {n p q : ℕ}

/-- `f` vanishes on `closure Ω` outside a compact subset `K ⊆ V ∩ closure Ω`
(`c83:aux:W9-subelliptic`). -/
def VanishesOutsideCompactInClosure {F : Type*} [Zero F]
    (Ω V : Set (Cn n)) (f : Cn n → F) : Prop :=
  ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ V ∩ closure Ω ∧
    ∀ z ∈ closure Ω, z ∉ K → f z = 0

/-- On any bounded domain `Ω`, W9's `VanishesOutsideCompactInClosure Ω V f` is equivalent to W5's
`C87.SupportedInClosure Ω V f` (`c83:aux:W9-def-equiv` Step 7). -/
theorem vanishesOutsideCompactInClosure_iff_supportedInClosure
    {F : Type*} [NormedAddCommGroup F] {Ω : Set (Cn n)} (hbdd : Bornology.IsBounded Ω)
    (V : Set (Cn n)) (f : Cn n → F) :
    VanishesOutsideCompactInClosure Ω V f ↔ C87.SupportedInClosure Ω V f := by
  constructor
  · rintro ⟨K, hK_comp, hK_sub, hvan⟩
    have hsub : {z ∈ closure Ω | f z ≠ 0} ⊆ K := by
      rintro z ⟨hzcl, hne⟩
      by_contra hnotK
      exact hne (hvan z hzcl hnotK)
    exact (closure_minimal hsub hK_comp.isClosed).trans (hK_sub.trans Set.inter_subset_left)
  · intro hsupp
    refine ⟨C87.supportInClosure Ω f, C87.isCompact_supportInClosure hbdd f,
      Set.subset_inter hsupp (C87.supportInClosure_subset_closure Ω f), fun z hzcl hnot => ?_⟩
    exact C87.eq_zero_of_notMem_supportInClosure hzcl hnot

theorem VanishesOutsideCompactInClosure.mono {F : Type*} [Zero F] {Ω V V' : Set (Cn n)}
    {f : Cn n → F} (h : VanishesOutsideCompactInClosure Ω V' f) (hsub : V' ⊆ V) :
    VanishesOutsideCompactInClosure Ω V f := by
  obtain ⟨K, hKc, hKsub, hvan⟩ := h
  exact ⟨K, hKc, hKsub.trans (Set.inter_subset_inter_left (closure Ω) hsub), hvan⟩

@[simp] theorem VanishesOutsideCompactInClosure.zero {F : Type*} [Zero F] (Ω V : Set (Cn n)) :
    VanishesOutsideCompactInClosure Ω V (0 : Cn n → F) :=
  ⟨∅, isCompact_empty, Set.empty_subset _, fun _ _ _ => rfl⟩

/-- Pointwise components `(f_{IJ})` of `f ∈ Λ^{p,q}_z` in a `(1,0)`-coframe `om` (via its dual
frame `dualFrameAt om`). -/
noncomputable def coframeCoeff (om : Fin n → Cn n) (f : FormFiber n p q) : FormFiber n p q :=
  C87.frameCoeff (dualFrameAt om) f

/-- Intrinsic normal-component vanishing at `z`: in every `g_z`-orthonormal `(1,0)`-coframe `om`
with `om_n = ∂r(z) / |∂r(z)|_g`, `f_{IJ} = 0` whenever `S.normalIdx ∈ J`
(`c83:aux:W9-subelliptic`). -/
def VanishesNormalAt (S : Setting n) (z : Cn n) (f : FormFiber n p q) : Prop :=
  ∀ om : Fin n → Cn n, IsAdaptedCoframeAt S z om →
    ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      S.normalIdx ∈ J.1 → FormFiber.coeff (coframeCoeff om f) I J = 0

/-- Coframe-independence of `ϕ_{IJ}(z) = 0` (`n ∈ J`) across all adapted `g_z`-orthonormal
coframes (`c83:aux:W9-subelliptic`: two such coframes differ by a unitary change of
`ω_1, …, ω_{n-1}` only). -/
theorem vanishesNormalAt_of_adaptedCoframe {S : Setting n} {z : Cn n} (hzNhd : z ∈ S.Nhd)
    {om : Fin n → Cn n} (hom : IsAdaptedCoframeAt S z om) {f : FormFiber n p q}
    (hzero : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      S.normalIdx ∈ J.1 → FormFiber.coeff (coframeCoeff om f) I J = 0) :
    VanishesNormalAt S z f := by
  intro om' hom' I J hmemJ
  have hG_unit : IsUnit (S.G z).det := S.isUnit_det_G hzNhd
  let L := dualFrameAt om
  let L' := dualFrameAt om'
  have horthL : C87.IsOrthonormalAt (S.G z) L := hom.1.isOrthonormalAt_dual hG_unit
  have horthL' : C87.IsOrthonormalAt (S.G z) L' := hom'.1.isOrthonormalAt_dual hG_unit
  let A := coframeMatrix om
  let M := C87.frameMatrix L
  let M' := C87.frameMatrix L'
  have hdetA : IsUnit A.det := hom.1.det_coframeMatrix_ne_zero.isUnit
  have hMA : M = A⁻¹ := frameMatrix_dualFrameAt om
  let U : Matrix (Fin n) (Fin n) ℂ := A * M'
  have hMU : M * U = M' := by
    dsimp only [U]
    rw [hMA, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mul]
  have hchange : coframeCoeff om' f = C87.exteriorMap U (U.map conj) (coframeCoeff om f) :=
    C87.frameCoeff_mul_matrix hMU.symm f
  have hunit : U.transpose * U.map conj = 1 := by
    have hm1 := (C87.isOrthonormalAt_iff_matrix (S.G z) L).mp horthL
    have hm2 := (C87.isOrthonormalAt_iff_matrix (S.G z) L').mp horthL'
    change M'.transpose * S.G z * M'.map conj = 1 at hm2
    rw [← hMU, Matrix.transpose_mul, Matrix.map_mul] at hm2
    calc U.transpose * U.map conj
        = U.transpose * (M.transpose * S.G z * M.map conj) * U.map conj := by
            rw [hm1, Matrix.mul_one]
      _ = (U.transpose * M.transpose) * S.G z * (M.map conj * U.map conj) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := hm2
  have hdetUt : IsUnit U.transpose.det :=
    (show U.transpose.det ≠ 0 from fun h0 => by
      have hd := congrArg Matrix.det hunit
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
      exact zero_ne_one hd).isUnit
  have hunit_comm : U.map conj * U.transpose = 1 := by
    calc U.map conj * U.transpose
        = U.transpose⁻¹ * (U.transpose * U.map conj) * U.transpose := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetUt, Matrix.one_mul]
      _ = 1 := by rw [hunit, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetUt]
  have hrow_n : ∀ b : Fin n, U S.normalIdx b = if b = S.normalIdx then 1 else 0 := by
    intro b
    have hp : U S.normalIdx b = covectorPair (om S.normalIdx) (L' b) := by
      simp [U, Matrix.mul_apply, A, coframeMatrix, M', C87.frameMatrix, covectorPair]
    rw [hp, hom.2, ← hom'.2]
    have hc := hom'.1.covectorPair_dualFrameAt S.normalIdx b
    simpa [L', eq_comm] using hc
  have hcol_n : ∀ i : Fin n, i ≠ S.normalIdx → U i S.normalIdx = 0 := by
    intro i hi
    have hprod := congrFun (congrFun hunit_comm i) S.normalIdx
    rw [Matrix.one_apply_ne hi] at hprod
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hrow_n] at hprod
    rw [Fintype.sum_eq_single S.normalIdx (fun b hb => by simp [hb])] at hprod
    simpa using hprod
  rw [hchange]
  simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff]
  refine Finset.sum_eq_zero fun I' _ => Finset.sum_eq_zero fun J' _ => ?_
  by_cases hmemJ' : S.normalIdx ∈ J'.1
  · rw [hzero I' J' hmemJ', zero_mul, zero_mul]
  · obtain ⟨c, hc⟩ := (J.mem_iff_exists_toTuple S.normalIdx).mp hmemJ
    have hdet0 : ((U.map conj).submatrix J'.toTuple J.toTuple).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero c
      intro r
      have hr_ne : J'.toTuple r ≠ S.normalIdx := fun heq => hmemJ' (heq ▸ J'.toTuple_mem r)
      simp [hc, hcol_n (J'.toTuple r) hr_ne]
    rw [hdet0, mul_zero]

theorem vanishesNormalAt_iff_of_adaptedCoframe {S : Setting n} {z : Cn n} (hzNhd : z ∈ S.Nhd)
    {om : Fin n → Cn n} (hom : IsAdaptedCoframeAt S z om) (f : FormFiber n p q) :
    VanishesNormalAt S z f ↔
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → FormFiber.coeff (coframeCoeff om f) I J = 0 :=
  ⟨fun h => h om hom, vanishesNormalAt_of_adaptedCoframe hzNhd hom⟩

@[simp] theorem vanishesNormalAt_zero (S : Setting n) (z : Cn n) :
    VanishesNormalAt S z (0 : FormFiber n p q) := by
  intro om _ I J _
  simp [coframeCoeff]

end SupportAndNormalCondition

/-! ## 2. Test-form space `𝒟^{p,q}(V)` (`DpqW9`) and subelliptic estimates (`c83:aux:W9-subelliptic`) -/

section SubellipticEstimateW9

variable {n : ℕ}

/-- W9's test-form space `𝒟^{p,q}(V)` (`1 ≤ q ≤ n`, `c83:aux:W9-subelliptic`): `(p,q)`-forms `ϕ`
that are smooth on `Ω̄` in the sense of Convention `c83:aux:W9-setting` (10), vanish on `Ω̄`
outside a compact subset of `V ∩ Ω̄`, and satisfy `ϕ_{IJ} = 0` on `bΩ ∩ V` whenever `n ∈ J`. -/
def DpqW9 (S : Setting n) (V : Set (Cn n)) (p q : ℕ) : Set (PQForm n p q) :=
  {ϕ | 1 ≤ q ∧ q ≤ n ∧
    SmoothOnClosureW9 S.Ω ϕ ∧
    VanishesOutsideCompactInClosure S.Ω V ϕ ∧
    ∀ z ∈ frontier S.Ω ∩ V, VanishesNormalAt S z (ϕ z)}

/-- Characterization of `DpqW9 S V p q` directly in the frame of any `sys : AdmissibleSystem S`
when `V ⊆ sys.Uc` (`c83:aux:W9-subelliptic`). -/
theorem mem_DpqW9_iff_sys {S : Setting n} (sys : AdmissibleSystem S) {V : Set (Cn n)}
    (hV : V ⊆ sys.Uc) {p q : ℕ} (ϕ : PQForm n p q) :
    ϕ ∈ DpqW9 S V p q ↔
      1 ≤ q ∧ q ≤ n ∧
        SmoothOnClosureW9 S.Ω ϕ ∧
        VanishesOutsideCompactInClosure S.Ω V ϕ ∧
        ∀ z ∈ frontier S.Ω ∩ V, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
          S.normalIdx ∈ J.1 → sys.coeffIJ ϕ I J z = 0 := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun z hz => ?_
  have hzUc : z ∈ sys.Uc := hV hz.2
  exact vanishesNormalAt_iff_of_adaptedCoframe (sys.Uc_sub_Nhd hzUc)
    (sys.isAdaptedCoframeAt hzUc) (ϕ z)

theorem DpqW9.mono {S : Setting n} {V V' : Set (Cn n)} {p q : ℕ} (hsub : V' ⊆ V) :
    DpqW9 S V' p q ⊆ DpqW9 S V p q := by
  rintro ϕ ⟨hq1, hqn, hsm, hsupp, hnorm⟩
  refine ⟨hq1, hqn, hsm, ?_, ?_⟩
  ·-- On `bΩ \ V'`, `ϕ` vanishes because `K ⊆ V' ∩ Ω̄`:
    exact hsupp.mono hsub
  · intro z hz
    by_cases hzV' : z ∈ V'
    · exact hnorm z ⟨hz.1, hzV'⟩
    · obtain ⟨K, _, hKsub, hvan⟩ := hsupp
      have hznotK : z ∉ K := fun hzK => hzV' (hKsub hzK).1
      rw [hvan z (frontier_subset_closure hz.1) hznotK]
      exact vanishesNormalAt_zero S z

@[simp] theorem DpqW9_zero_deg (S : Setting n) (V : Set (Cn n)) (p : ℕ) :
    DpqW9 S V p 0 = ∅ := by
  ext ϕ
  simp [DpqW9]

theorem DpqW9_of_lt_deg (S : Setting n) (V : Set (Cn n)) (p : ℕ) {q : ℕ} (hq : n < q) :
    DpqW9 S V p q = ∅ := by
  ext ϕ
  simp only [DpqW9, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hqn, _⟩
  exact Nat.not_le_of_gt hq hqn

theorem zero_mem_DpqW9 (S : Setting n) (V : Set (Cn n)) (p : ℕ) {q : ℕ}
    (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    (0 : PQForm n p q) ∈ DpqW9 S V p q :=
  ⟨hq1, hqn, SmoothOnClosureW9.zero S.Ω, VanishesOutsideCompactInClosure.zero S.Ω V,
    fun z _ => vanishesNormalAt_zero S z⟩

/-- Subelliptic estimate `\eqref{c83:eq:W9-subell}` on an arbitrary open subset `U ⊆ sys.Uc`
(supporting both neighbourhoods of `z₀` and shell open subsets `S_σ ⊆ V`, `found:W9-kohn-nirenberg`). -/
def SubellipticOnOpen (S : Setting n) (sys : AdmissibleSystem S) (U : Set (Cn n))
    (p q : ℕ) (ε Csub : ℝ) : Prop :=
  p ≤ n ∧ 1 ≤ q ∧ q ≤ n ∧ 0 < ε ∧ 0 < Csub ∧
    IsOpen U ∧ U ⊆ sys.Uc ∧
    ∀ ϕ ∈ DpqW9 S U p q,
      tangentialNormSq sys ε ϕ ≤ ENNReal.ofReal (Csub * S.classicalEnergy ϕ)

/-- Subelliptic estimate `\eqref{c83:eq:W9-subell}` for a fixed admissible system `sys` at `S.z₀`,
open neighbourhood `V ⊆ sys.Uc` of `S.z₀`, and constant `Csub > 0` (`c83:aux:W9-subelliptic`,
`c83:aux:W9-standing`, `c83:aux:W9-eps-le-1`). -/
def SubellipticOn (S : Setting n) (sys : AdmissibleSystem S) (V : Set (Cn n))
    (p q : ℕ) (ε Csub : ℝ) : Prop :=
  S.z₀ ∈ V ∧ SubellipticOnOpen S sys V p q ε Csub

/-- [c83:aux:W9-subelliptic] A subelliptic estimate of order `ε > 0` for `(p,q)`-forms holds near
`S.z₀ ∈ bΩ` if `0 ≤ p ≤ n`, `1 ≤ q ≤ n`, `0 < ε`, and there exist an admissible system `sys` at
`S.z₀`, an open neighbourhood `V ⊆ sys.Uc` of `S.z₀`, and `Csub > 0` such that
`|||ϕ|||_ε² ≤ Csub (‖∂̄ϕ‖_g² + ‖ϑ_g ϕ‖_g² + ‖ϕ‖_g²)` for all `ϕ ∈ DpqW9 S V p q` (Definition 19.6). -/
def subelliptic (S : Setting n) (p q : ℕ) (ε : ℝ) : Prop :=
  p ≤ n ∧ 1 ≤ q ∧ q ≤ n ∧ 0 < ε ∧
    ∃ (sys : AdmissibleSystem S) (V : Set (Cn n)) (Csub : ℝ),
      SubellipticOn S sys V p q ε Csub

theorem SubellipticOn.subelliptic {S : Setting n} {sys : AdmissibleSystem S} {V : Set (Cn n)}
    {p q : ℕ} {ε Csub : ℝ} (h : SubellipticOn S sys V p q ε Csub) :
    W9.subelliptic S p q ε :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, sys, V, Csub, h⟩

theorem SubellipticOnOpen.mono_open {S : Setting n} {sys : AdmissibleSystem S} {U U' : Set (Cn n)}
    {p q : ℕ} {ε Csub : ℝ} (h : SubellipticOnOpen S sys U p q ε Csub)
    (hU' : IsOpen U') (hsub : U' ⊆ U) :
    SubellipticOnOpen S sys U' p q ε Csub := by
  obtain ⟨hp, hq1, hqn, hε, hC, _, hU_Uc, hest⟩ := h
  exact ⟨hp, hq1, hqn, hε, hC, hU', hsub.trans hU_Uc, fun ϕ hϕ => hest ϕ (DpqW9.mono hsub hϕ)⟩

theorem SubellipticOn.shrink_V {S : Setting n} {sys : AdmissibleSystem S} {V V' : Set (Cn n)}
    {p q : ℕ} {ε Csub : ℝ} (h : SubellipticOn S sys V p q ε Csub)
    (hV' : IsOpen V') (hz₀ : S.z₀ ∈ V') (hsub : V' ⊆ V) :
    SubellipticOn S sys V' p q ε Csub :=
  ⟨hz₀, h.2.mono_open hV' hsub⟩

/-- Monotonicity in `ε` (`c83:thm:3` Step 2): `0 < ε' ≤ ε` preserves `SubellipticOn` with the
same `sys`, `V`, and `Csub`. -/
theorem SubellipticOn.mono_eps {S : Setting n} {sys : AdmissibleSystem S} {V : Set (Cn n)}
    {p q : ℕ} {ε ε' Csub : ℝ} (h : SubellipticOn S sys V p q ε Csub)
    (hε'0 : 0 < ε') (hε' : ε' ≤ ε) :
    SubellipticOn S sys V p q ε' Csub := by
  obtain ⟨hz₀, hp, hq1, hqn, _, hC, hV, hV_Uc, hest⟩ := h
  exact ⟨hz₀, hp, hq1, hqn, hε'0, hC, hV, hV_Uc, fun ϕ hϕ =>
    (tangentialNormSq_mono hε' sys ϕ).trans (hest ϕ hϕ)⟩

theorem subelliptic.mono_eps {S : Setting n} {p q : ℕ} {ε ε' : ℝ}
    (h : subelliptic S p q ε) (hε'0 : 0 < ε') (hε' : ε' ≤ ε) :
    subelliptic S p q ε' := by
  obtain ⟨_, _, _, _, sys, V, Csub, hon⟩ := h
  exact (hon.mono_eps hε'0 hε').subelliptic

/-- Real-valued characterization of `SubellipticOnOpen`: finiteness `tangentialNormSq sys ε ϕ < ⊤`
together with `tangentialNormSqReal sys ε ϕ ≤ Csub * S.classicalEnergy ϕ`. -/
theorem subellipticOnOpen_iff_real (S : Setting n) (sys : AdmissibleSystem S) (U : Set (Cn n))
    (p q : ℕ) (ε Csub : ℝ) :
    SubellipticOnOpen S sys U p q ε Csub ↔
      p ≤ n ∧ 1 ≤ q ∧ q ≤ n ∧ 0 < ε ∧ 0 < Csub ∧
        IsOpen U ∧ U ⊆ sys.Uc ∧
        ∀ ϕ ∈ DpqW9 S U p q,
          tangentialNormSq sys ε ϕ < ⊤ ∧
            tangentialNormSqReal sys ε ϕ ≤ Csub * S.classicalEnergy ϕ := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun hC => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun ϕ _ => ?_
  have hCE : 0 ≤ Csub * S.classicalEnergy ϕ := mul_nonneg hC.le (S.classicalEnergy_nonneg ϕ)
  constructor
  · intro hle
    have hlt : tangentialNormSq sys ε ϕ < ⊤ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    refine ⟨hlt, ?_⟩
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hCE] at htr
  · rintro ⟨hlt, hle⟩
    rw [← ENNReal.toReal_le_toReal hlt.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hCE]
    exact hle

/-- Out-of-range falsity checks (`p > n`, `q = 0`, `q > n`, `ε ≤ 0`). -/
theorem subelliptic_false_of_p_gt {S : Setting n} {p q : ℕ} {ε : ℝ} (hp : n < p) :
    ¬ subelliptic S p q ε :=
  fun h => Nat.not_le_of_gt hp h.1

theorem subelliptic_false_of_q_zero {S : Setting n} {p : ℕ} {ε : ℝ} :
    ¬ subelliptic S p 0 ε :=
  fun h => Nat.not_succ_le_zero 0 h.2.1

theorem subelliptic_false_of_q_gt {S : Setting n} {p q : ℕ} {ε : ℝ} (hq : n < q) :
    ¬ subelliptic S p q ε :=
  fun h => Nat.not_le_of_gt hq h.2.2.1

theorem subelliptic_false_of_eps_nonpos {S : Setting n} {p q : ℕ} {ε : ℝ} (hε : ε ≤ 0) :
    ¬ subelliptic S p q ε :=
  fun h => not_lt_of_ge hε h.2.2.2.1

end SubellipticEstimateW9

end Catlin.C83.W9
