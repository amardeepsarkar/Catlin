import Mathlib
import Catlin.Core.Poly
import Catlin.C84.W1a.Multitype
import Catlin.C84.W1a.DAngeloType

/-!
# Catlin.C84.W1a.MainTheorem

Prop-valued statement specification `Catlin.C84.mainTheorem` of Catlin 1984's Main Theorem
(blueprint `c84:thm:main-statement`, Catlin 1984, Main Theorem, p. 531; proved in chapter W4 as
`c84:thm:main`), together with the formal power series composition infrastructure for clause (3)
and projection/equivalence lemmas.

* Formal holomorphic coordinate changes centered at `z₀` have type
  `FormalHolMap n := Fin n → MvPowerSeries (Fin n) ℂ` (variables `z - z₀`).
* Formal Taylor series `formalTaylorSeries f z₀` and formal pullbacks
  `formalPullback f z₀ Ψhat` live in `MvPowerSeries (Fin n ⊕ Fin n) ℂ`, with `Sum.inl i`
  representing holomorphic variables and `Sum.inr i` representing conjugate variables (substituted
  by coefficientwise conjugated formal series `formalConjSeries (Ψhat i)`), matching the blueprint
  Lean note on `c84:thm:main-statement`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

/-! ### Formal holomorphic coordinate changes and formal Taylor pullbacks -/

/-- A formal holomorphic map in `n` variables `(ℂ⟦w₁, …, wₙ⟧)ⁿ`. -/
abbrev FormalHolMap (n : ℕ) := Fin n → MvPowerSeries (Fin n) ℂ

/-- Identity formal holomorphic map `(w₁, …, wₙ)`. -/
noncomputable def formalId {n : ℕ} : FormalHolMap n :=
  fun k => MvPowerSeries.X k

/-- Composition `Φhat ∘ Ψhat` of two formal holomorphic maps (`(Φhat ∘ Ψhat)_k = Φhat_k(Ψhat)`).
Well-behaved when `Ψhat` has zero constant term (`MvPowerSeries.HasSubst Ψhat`). -/
noncomputable def formalComp {n : ℕ} (Φhat Ψhat : FormalHolMap n) : FormalHolMap n :=
  fun k => MvPowerSeries.subst Ψhat (Φhat k)

/-- Linear part `(∂Φhat_k / ∂w_j)(0)` of a formal holomorphic map as an `n × n` complex matrix. -/
noncomputable def formalLinearPart {n : ℕ} (Φhat : FormalHolMap n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun k j => MvPowerSeries.coeff (Finsupp.single j 1) (Φhat k)

/-- `Φhat` and `Ψhat` are mutually inverse formal holomorphic changes of coordinates in
`(ℂ⟦w₁, …, wₙ⟧)ⁿ` with zero constant term and invertible linear part. -/
structure IsFormalBiholomorphism {n : ℕ} (Φhat Ψhat : FormalHolMap n) : Prop where
  const_to : ∀ k : Fin n, MvPowerSeries.constantCoeff (Φhat k) = 0
  const_inv : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0
  linear_isUnit : IsUnit (formalLinearPart Φhat)
  left_inv : formalComp Ψhat Φhat = formalId
  right_inv : formalComp Φhat Ψhat = formalId

/-- Coefficient `c_{α,β}(F)` of `w^α w̄^β` in a formal power series
`F : MvPowerSeries (Fin n ⊕ Fin n) ℂ`. -/
noncomputable def formalBicoeff {n : ℕ} (F : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (α β : Fin n → ℕ) : ℂ :=
  MvPowerSeries.coeff (Poly.biIdx α β) F

/-- Formal Wirtinger Taylor series `∑_{α,β} (D^α D̄^β f(z₀) / (α! β!)) (z - z₀)^α (z̄ - z̄₀)^β`
of `f : Cn n → ℂ` at `z₀`, in `MvPowerSeries (Fin n ⊕ Fin n) ℂ`. -/
noncomputable def formalTaylorSeries {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n) :
    MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
  fun d =>
    let α : Fin n → ℕ := fun i => d (Sum.inl i)
    let β : Fin n → ℕ := fun i => d (Sum.inr i)
    wirt α β f z₀ / ((midxFact α : ℂ) * (midxFact β : ℂ))

/-- Coefficientwise complex conjugate `∑_γ conj(c_γ) w^γ` of `φ ∈ ℂ⟦w₁, …, wₙ⟧`. -/
noncomputable def formalConjSeries {n : ℕ} (φ : MvPowerSeries (Fin n) ℂ) :
    MvPowerSeries (Fin n) ℂ :=
  MvPowerSeries.map (starRingEnd ℂ) φ

/-- Substitution family `(Ψhat, conj(Ψhat))` on `Fin n ⊕ Fin n`, sending holomorphic variables
`Sum.inl j` to `Ψhat j` (in `w`) and antiholomorphic variables `Sum.inr j` to the conjugated
series `formalConjSeries (Ψhat j)` (in `w̄`). -/
noncomputable def formalPairSubst {n : ℕ} (Ψhat : FormalHolMap n) :
    Fin n ⊕ Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
  Sum.elim
    (fun j => MvPowerSeries.rename Sum.inl (Ψhat j))
    (fun j => MvPowerSeries.rename Sum.inr (formalConjSeries (Ψhat j)))

/-- Formal composition `f̂ ∘ (Ψhat, conj(Ψhat)) ∈ ℂ⟦w, w̄⟧` of the formal Taylor series of `f` at
`z₀` with a formal holomorphic map `Ψhat` (`Ψhat(0) = 0` representing `z - z₀ = Ψhat(w)`). -/
noncomputable def formalPullback {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n)
    (Ψhat : FormalHolMap n) : MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
  MvPowerSeries.subst (formalPairSubst Ψhat) (formalTaylorSeries f z₀)

/-! ### Clauses (1)–(4) and `Catlin.C84.mainTheorem` -/

/-- Clause (1) of `c84:thm:main-statement` at `z₀`: upper semicontinuity of the multitype along
`bΩ = {w ∈ U₀ | r w = 0}` near `z₀` in the lexicographic order on `Weight n`. -/
def MainTheoremClause1 {n : ℕ} (U₀ : Set (Cn n)) (r : Cn n → ℝ) (z₀ : Cn n) : Prop :=
  ∃ U : Set (Cn n), IsOpen U ∧ z₀ ∈ U ∧
    ∀ z ∈ U ∩ {w ∈ U₀ | r w = 0}, multitype r z ≤ multitype r z₀

/-- Clause (2) of `c84:thm:main-statement` at `z₀`: for `0 ≤ q ≤ n - 1` (`q < n`) with
`m_{n - q} < ∞`, local containment of the equimultitype locus in an embedded smooth real
submanifold `M ⊆ U ∩ bΩ` of constant CR dimension and holomorphic dimension `≤ q` through `z₀`. -/
def MainTheoremClause2 {n : ℕ} (U₀ : Set (Cn n)) (r : Cn n → ℝ) (z₀ : Cn n) : Prop :=
  ∀ (q : ℕ) (hq : q < n),
    multitype r z₀
        ⟨n - 1 - q,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (Nat.sub_lt (Nat.zero_lt_of_lt hq) Nat.zero_lt_one)⟩ < ⊤ →
      ∃ U M : Set (Cn n),
        IsOpen U ∧ z₀ ∈ U ∧ M ⊆ U ∩ {w ∈ U₀ | r w = 0} ∧
        IsEmbeddedSubmanifold M ∧ HasConstCRDim M ∧ holomorphicDim r M ≤ q ∧
        z₀ ∈ M ∧ {z ∈ U ∩ {w ∈ U₀ | r w = 0} | multitype r z = multitype r z₀} ⊆ M

/-- Clause (3) of `c84:thm:main-statement` at `z₀`: if `m_n < ∞` then `multitype r z₀` is
distinguished, and in general there is a formal holomorphic coordinate change `Φhat` centered at
`z₀` with invertible linear part (with formal inverse `Ψhat`) such that the formal Taylor series
of `r` at `z₀` composed with `Ψhat` has zero coefficient at every `z^α z̄^β` of `𝓜(z₀)`-weight
strictly less than `1`. -/
def MainTheoremClause3 {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) : Prop :=
  (∀ hn : 0 < n,
      multitype r z₀ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ < ⊤ →
        multitype r z₀ ∈ Distinguished r z₀) ∧
  ∃ Φhat Ψhat : FormalHolMap n,
    IsFormalBiholomorphism Φhat Ψhat ∧
    ∀ α β : Fin n → ℕ, (multitype r z₀).monomWt α β < 1 →
      formalBicoeff (formalPullback (cplx r) z₀ Ψhat) α β = 0

/-- Clause (4) of `c84:thm:main-statement` at `z₀`: `m_{n + 1 - q} ≤ Δ_q(bΩ, z₀)` for
`1 ≤ q ≤ n`. -/
def MainTheoremClause4 {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) : Prop :=
  ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n),
    multitype r z₀
        ⟨n - q,
          Nat.sub_lt
            (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hq1 hqn))
            (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)⟩ ≤
      DAngeloType r z₀ q

/-- Conjunction of clauses (1)–(4) of `c84:thm:main-statement` at `z₀`. -/
def MainTheoremAt {n : ℕ} (U₀ : Set (Cn n)) (r : Cn n → ℝ) (z₀ : Cn n) : Prop :=
  MainTheoremClause1 U₀ r z₀ ∧
  MainTheoremClause2 U₀ r z₀ ∧
  MainTheoremClause3 r z₀ ∧
  MainTheoremClause4 r z₀

/-- [c84:thm:main-statement] Prop-valued specification of Catlin 1984's Main Theorem (p. 531;
proved in chapter W4 as `c84:thm:main`): for every open `U₀ ⊆ ℂⁿ` and smooth real `r` on `U₀`
with `dr ≠ 0` on `U₀` that is Levi pseudoconvex near every point of `bΩ = {z ∈ U₀ | r z = 0}`,
clauses (1)–(4) hold at every boundary point `z₀ ∈ bΩ`. -/
def mainTheorem : Prop :=
  ∀ ⦃n : ℕ⦄ (U₀ : Set (Cn n)) (r : Cn n → ℝ),
    IsLocalDefining U₀ r →
    (∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z) →
    ∀ z₀ ∈ U₀, r z₀ = 0 →
      MainTheoremAt U₀ r z₀

/-! ### API and Algebraic / Analytic Lemmas -/

section API

/-- Any nonempty open set `U₀ ⊆ ℂⁿ` carrying a local defining function `r` (`dr ≠ 0` on `U₀`)
forces `0 < n` (on `ℂ⁰`, every continuous real-linear functional is `0`). -/
theorem isLocalDefining_pos_of_mem {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {z₀ : Cn n}
    (hdef : IsLocalDefining U₀ r) (hz₀ : z₀ ∈ U₀) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  apply hdef.dr_ne z₀ hz₀
  ext v
  have hv : v = 0 := Cn.ext fun j => Fin.elim0 j
  simp [hv]

/-- On an open set `U₀`, `LeviPscOn r U₀` is equivalent to `LeviPscNear U₀ r z` at every point
`z ∈ U₀` with `r z = 0`. -/
theorem leviPscOn_iff_forall_leviPscNear {n : ℕ} {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀)
    (r : Cn n → ℝ) :
    LeviPscOn r U₀ ↔ ∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z := by
  constructor
  · exact fun h z hz _ => LeviPscOn.leviPscNear hU₀ hz h
  · intro h z hz hr
    obtain ⟨U', _, hzU', _, hpsc⟩ := h z hz hr
    exact hpsc z hzU' hr

/-- By monotonicity of `Λ : Weight n`, finiteness of all entries (`Λ.IsFinite`) is equivalent when
`0 < n` to finiteness of the last entry `λ_n < ∞`. -/
theorem Weight.isFinite_iff_last_lt_top {n : ℕ} (hn : 0 < n) (Λ : Weight n) :
    Λ.IsFinite ↔ Λ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ < ⊤ := by
  constructor
  · intro h
    exact lt_top_iff_ne_top.mpr (h _)
  · intro h i
    have hle : i ≤ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
      Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)
    exact lt_top_iff_ne_top.mp (lt_of_le_of_lt (Λ.mono hle) h)

@[simp] theorem constantCoeff_formalId {n : ℕ} (k : Fin n) :
    MvPowerSeries.constantCoeff (formalId (n := n) k) = 0 := by
  simp [formalId]

theorem hasSubst_formalId {n : ℕ} : MvPowerSeries.HasSubst (formalId (n := n)) :=
  MvPowerSeries.HasSubst.X

theorem hasSubst_of_const_zero {n : ℕ} {Ψhat : FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    MvPowerSeries.HasSubst Ψhat :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ

theorem constantCoeff_formalComp {n : ℕ} {Φhat Ψhat : FormalHolMap n}
    (hΦ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Φhat k) = 0)
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) (k : Fin n) :
    MvPowerSeries.constantCoeff (formalComp Φhat Ψhat k) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_of_const_zero hΨ) hΨ (hΦ k)

@[simp] theorem formalComp_id_left {n : ℕ} {Ψhat : FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    formalComp formalId Ψhat = Ψhat :=
  funext fun k => MvPowerSeries.subst_X (hasSubst_of_const_zero hΨ) k

@[simp] theorem formalComp_id_right {n : ℕ} (Φhat : FormalHolMap n) :
    formalComp Φhat formalId = Φhat :=
  funext fun k => congr_fun MvPowerSeries.subst_self (Φhat k)

theorem formalComp_assoc {n : ℕ} (Φhat : FormalHolMap n) {Ψhat Χhat : FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hΧ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Χhat k) = 0) :
    formalComp (formalComp Φhat Ψhat) Χhat = formalComp Φhat (formalComp Ψhat Χhat) :=
  funext fun k =>
    MvPowerSeries.subst_comp_subst_apply
      (hasSubst_of_const_zero hΨ) (hasSubst_of_const_zero hΧ) (Φhat k)

@[simp] theorem formalLinearPart_id {n : ℕ} :
    formalLinearPart (formalId (n := n)) = 1 := by
  ext k j
  simp [formalLinearPart, formalId, MvPowerSeries.coeff_index_single_X, Matrix.one_apply, eq_comm]

private theorem coeff_single_mul_eq_zero_of_const_zero {n : ℕ}
    {p q : MvPowerSeries (Fin n) ℂ}
    (hp : MvPowerSeries.constantCoeff p = 0)
    (hq : MvPowerSeries.constantCoeff q = 0) (j : Fin n) :
    MvPowerSeries.coeff (Finsupp.single j 1) (p * q) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab_mem => ?_
  have hab : ab.1 + ab.2 = Finsupp.single j 1 :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hab_mem
  by_cases ha0 : ab.1 = 0
  · rw [ha0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hp, zero_mul]
  · have hb0 : ab.2 = 0 := by
      ext i
      change ab.2 i = 0
      have hi : ab.1 i + ab.2 i = Finsupp.single j 1 i := by
        simpa [Finsupp.add_apply] using congrArg (fun d : Fin n →₀ ℕ => d i) hab
      by_cases hij : i = j
      · subst hij
        simp only [Finsupp.single_eq_same] at hi
        by_cases ha_j : ab.1 i = 0
        · exfalso
          apply ha0
          ext m
          change ab.1 m = 0
          by_cases hmj : m = i
          · subst hmj; exact ha_j
          · have hm : ab.1 m + ab.2 m = 0 := by
              have := congrArg (fun d : Fin n →₀ ℕ => d m) hab
              simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hmj] using this
            omega
        · omega
      · simp only [Finsupp.single_eq_of_ne hij] at hi
        omega
    rw [hb0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hq, mul_zero]

private theorem constantCoeff_finsuppProd_eq_zero {n : ℕ} {Ψhat : FormalHolMap n}
    (hΨ : ∀ m : Fin n, MvPowerSeries.constantCoeff (Ψhat m) = 0)
    {d : Fin n →₀ ℕ} (hd : d ≠ 0) :
    MvPowerSeries.constantCoeff (d.prod fun s e => (Ψhat s) ^ e) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin n, d m ≠ 0 := by
    by_contra hc
    rw [not_exists] at hc
    exact hd (Finsupp.ext fun m => not_not.mp (hc m))
  rw [map_finsuppProd]
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hm) ?_
  simp [hΨ m, zero_pow hm]

/-- Chain rule for formal linear parts: for formal holomorphic maps with zero constant term,
`D(Φhat ∘ Ψhat)(0) = DΦhat(0) * DΨhat(0)`. -/
theorem formalLinearPart_comp {n : ℕ} {Φhat Ψhat : FormalHolMap n}
    (hΨ : ∀ m : Fin n, MvPowerSeries.constantCoeff (Ψhat m) = 0) :
    formalLinearPart (formalComp Φhat Ψhat) =
      formalLinearPart Φhat * formalLinearPart Ψhat := by
  ext k j
  simp only [formalLinearPart, formalComp, Matrix.mul_apply]
  rw [MvPowerSeries.coeff_subst (hasSubst_of_const_zero hΨ)]
  have hterm : ∀ d : Fin n →₀ ℕ,
      (∀ m : Fin n, d ≠ Finsupp.single m 1) →
      MvPowerSeries.coeff d (Φhat k) •
        MvPowerSeries.coeff (Finsupp.single j 1) (d.prod fun s e => (Ψhat s) ^ e) = 0 := by
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0
      have h1 : MvPowerSeries.coeff (Finsupp.single j 1) (1 : MvPowerSeries (Fin n) ℂ) = 0 := by
        rw [MvPowerSeries.coeff_one]
        simp [Finsupp.single_eq_zero]
      rw [Finsupp.prod_zero_index, h1, smul_zero]
    · obtain ⟨m, hm⟩ : ∃ m : Fin n, d m ≠ 0 := by
        by_contra hc
        rw [not_exists] at hc
        exact hd0 (Finsupp.ext fun m => not_not.mp (hc m))
      let a : Fin n →₀ ℕ := Finsupp.single m 1
      let b : Fin n →₀ ℕ := d - a
      have ha_le : a ≤ d := fun i => by
        by_cases him : i = m
        · subst him; simp [a]; omega
        · simp [a, Finsupp.single_eq_of_ne him]
      have hab : a + b = d := add_tsub_cancel_of_le ha_le
      have ha_ne : a ≠ 0 := by simp [a]
      have hb_ne : b ≠ 0 := by
        intro hb0
        apply hd m
        rw [← hab, hb0, add_zero]
      have hprod : (d.prod fun s e => (Ψhat s) ^ e) =
          (a.prod fun s e => (Ψhat s) ^ e) * (b.prod fun s e => (Ψhat s) ^ e) := by
        rw [← hab]
        exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
      have hzero : MvPowerSeries.coeff (Finsupp.single j 1)
          (d.prod fun s e => (Ψhat s) ^ e) = 0 := by
        rw [hprod]
        exact coeff_single_mul_eq_zero_of_const_zero
          (constantCoeff_finsuppProd_eq_zero hΨ ha_ne)
          (constantCoeff_finsuppProd_eq_zero hΨ hb_ne) j
      rw [hzero, smul_zero]
  let f : (Fin n →₀ ℕ) → ℂ := fun d =>
    MvPowerSeries.coeff d (Φhat k) •
      MvPowerSeries.coeff (Finsupp.single j 1) (d.prod fun s e => (Ψhat s) ^ e)
  have hsupp : Function.support f ⊆ (Finset.univ.image fun m : Fin n => Finsupp.single m 1) := by
    intro d hd_mem
    rw [Function.mem_support] at hd_mem
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hnot
    rw [not_exists] at hnot
    exact hd_mem (hterm d fun m hm => hnot m hm.symm)
  rw [finsum_eq_sum_of_support_subset f hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [f]
    rw [Finsupp.prod_single_index (h := fun s e => (Ψhat s) ^ e) (pow_zero _), pow_one, smul_eq_mul]
  · intro m₁ _ m₂ _ h_eq
    exact Finsupp.single_left_inj Nat.one_ne_zero |>.mp h_eq

namespace IsFormalBiholomorphism

theorem refl {n : ℕ} : IsFormalBiholomorphism (formalId (n := n)) formalId where
  const_to := constantCoeff_formalId
  const_inv := constantCoeff_formalId
  linear_isUnit := by simp [formalLinearPart_id]
  left_inv := formalComp_id_right formalId
  right_inv := formalComp_id_right formalId

theorem linear_mul_inv {n : ℕ} {Φhat Ψhat : FormalHolMap n}
    (h : IsFormalBiholomorphism Φhat Ψhat) :
    formalLinearPart Φhat * formalLinearPart Ψhat = 1 := by
  rw [← formalLinearPart_comp h.const_inv, h.right_inv, formalLinearPart_id]

theorem inv_mul_linear {n : ℕ} {Φhat Ψhat : FormalHolMap n}
    (h : IsFormalBiholomorphism Φhat Ψhat) :
    formalLinearPart Ψhat * formalLinearPart Φhat = 1 := by
  rw [← formalLinearPart_comp h.const_to, h.left_inv, formalLinearPart_id]

/-- Two-sided formal invertibility with zero constant term automatically implies invertibility of
the linear part `formalLinearPart Φhat`. -/
theorem of_left_right_inv {n : ℕ} {Φhat Ψhat : FormalHolMap n}
    (hΦ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Φhat k) = 0)
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hleft : formalComp Ψhat Φhat = formalId)
    (hright : formalComp Φhat Ψhat = formalId) :
    IsFormalBiholomorphism Φhat Ψhat where
  const_to := hΦ
  const_inv := hΨ
  linear_isUnit := isUnit_iff_exists.mpr
    ⟨formalLinearPart Ψhat,
      by rw [← formalLinearPart_comp hΨ, hright, formalLinearPart_id],
      by rw [← formalLinearPart_comp hΦ, hleft, formalLinearPart_id]⟩
  left_inv := hleft
  right_inv := hright

theorem symm {n : ℕ} {Φhat Ψhat : FormalHolMap n}
    (h : IsFormalBiholomorphism Φhat Ψhat) :
    IsFormalBiholomorphism Ψhat Φhat :=
  of_left_right_inv h.const_inv h.const_to h.right_inv h.left_inv

theorem trans {n : ℕ} {Φ₁ Ψ₁ Φ₂ Ψ₂ : FormalHolMap n}
    (h₁ : IsFormalBiholomorphism Φ₁ Ψ₁) (h₂ : IsFormalBiholomorphism Φ₂ Ψ₂) :
    IsFormalBiholomorphism (formalComp Φ₂ Φ₁) (formalComp Ψ₁ Ψ₂) :=
  of_left_right_inv
    (constantCoeff_formalComp h₂.const_to h₁.const_to)
    (constantCoeff_formalComp h₁.const_inv h₂.const_inv)
    (by
      rw [formalComp_assoc Ψ₁ h₂.const_inv (constantCoeff_formalComp h₂.const_to h₁.const_to),
        ← formalComp_assoc Ψ₂ h₂.const_to h₁.const_to, h₂.left_inv,
        formalComp_id_left h₁.const_to, h₁.left_inv])
    (by
      rw [formalComp_assoc Φ₂ h₁.const_to (constantCoeff_formalComp h₁.const_inv h₂.const_inv),
        ← formalComp_assoc Φ₁ h₁.const_inv h₂.const_inv, h₁.right_inv,
        formalComp_id_left h₂.const_inv, h₂.right_inv])

/-- Uniqueness of the formal inverse `Ψhat` of `Φhat`. -/
theorem inv_unique {n : ℕ} {Φhat Ψ₁ Ψ₂ : FormalHolMap n}
    (h₁ : IsFormalBiholomorphism Φhat Ψ₁) (h₂ : IsFormalBiholomorphism Φhat Ψ₂) :
    Ψ₁ = Ψ₂ := by
  calc Ψ₁ = formalComp Ψ₁ formalId := (formalComp_id_right Ψ₁).symm
    _ = formalComp Ψ₁ (formalComp Φhat Ψ₂) := by rw [h₂.right_inv]
    _ = formalComp (formalComp Ψ₁ Φhat) Ψ₂ := (formalComp_assoc Ψ₁ h₁.const_to h₂.const_inv).symm
    _ = formalComp formalId Ψ₂ := by rw [h₁.left_inv]
    _ = Ψ₂ := formalComp_id_left h₂.const_inv

end IsFormalBiholomorphism

theorem formalBicoeff_ext {n : ℕ} {F G : MvPowerSeries (Fin n ⊕ Fin n) ℂ}
    (h : ∀ α β : Fin n → ℕ, formalBicoeff F α β = formalBicoeff G α β) : F = G := by
  ext d
  rw [← Poly.biIdx_surj d]
  exact h _ _

@[simp] theorem formalBicoeff_coe_poly {n : ℕ} (p : Poly (Fin n)) (α β : Fin n → ℕ) :
    formalBicoeff (p : MvPowerSeries (Fin n ⊕ Fin n) ℂ) α β = Poly.zcoeff p α β := by
  simp [formalBicoeff, Poly.zcoeff]

@[simp] theorem formalBicoeff_formalTaylorSeries {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n)
    (α β : Fin n → ℕ) :
    formalBicoeff (formalTaylorSeries f z₀) α β =
      wirt α β f z₀ / ((midxFact α : ℂ) * (midxFact β : ℂ)) :=
  rfl

@[simp] theorem constantCoeff_formalTaylorSeries {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n) :
    MvPowerSeries.constantCoeff (formalTaylorSeries f z₀) = f z₀ := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_apply]
  change wirt (0 : Fin n → ℕ) (0 : Fin n → ℕ) f z₀ /
      ((midxFact (0 : Fin n → ℕ) : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ)) = f z₀
  simp

theorem formalTaylorSeries_congr_of_eventuallyEq {n : ℕ} {f g : Cn n → ℂ} {z₀ : Cn n}
    (h : f =ᶠ[nhds z₀] g) : formalTaylorSeries f z₀ = formalTaylorSeries g z₀ := by
  apply formalBicoeff_ext
  intro α β
  simp only [formalBicoeff_formalTaylorSeries, wirt_congr_of_eventuallyEq α β h]

@[simp] theorem constantCoeff_formalConjSeries {n : ℕ} (φ : MvPowerSeries (Fin n) ℂ) :
    MvPowerSeries.constantCoeff (formalConjSeries φ) =
      conj (MvPowerSeries.constantCoeff φ) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

@[simp] theorem formalConjSeries_X {n : ℕ} (j : Fin n) :
    formalConjSeries (MvPowerSeries.X j : MvPowerSeries (Fin n) ℂ) = MvPowerSeries.X j := by
  ext d
  simp only [formalConjSeries, MvPowerSeries.coeff_map, MvPowerSeries.coeff_X]
  split_ifs <;> simp

theorem constantCoeff_formalPairSubst {n : ℕ} {Ψhat : FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (s : Fin n ⊕ Fin n) :
    MvPowerSeries.constantCoeff (formalPairSubst Ψhat s) = 0 := by
  cases s with
  | inl j => simp [formalPairSubst, hΨ j]
  | inr j => simp [formalPairSubst, hΨ j]

theorem hasSubst_formalPairSubst {n : ℕ} {Ψhat : FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    MvPowerSeries.HasSubst (formalPairSubst Ψhat) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_formalPairSubst hΨ)

@[simp] theorem formalPairSubst_id {n : ℕ} :
    formalPairSubst (formalId (n := n)) = MvPowerSeries.X := by
  funext s
  cases s with
  | inl j => simp [formalPairSubst, formalId]
  | inr j => simp [formalPairSubst, formalId]

@[simp] theorem formalPullback_id {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n) :
    formalPullback f z₀ formalId = formalTaylorSeries f z₀ := by
  simp [formalPullback, MvPowerSeries.subst_self]

theorem constantCoeff_formalPullback {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n)
    {Ψhat : FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    MvPowerSeries.constantCoeff (formalPullback f z₀ Ψhat) = f z₀ := by
  have hsub : formalPullback f z₀ Ψhat - MvPowerSeries.C (f z₀) =
      MvPowerSeries.subst (formalPairSubst Ψhat)
        (formalTaylorSeries f z₀ - MvPowerSeries.C (f z₀)) := by
    rw [formalPullback, MvPowerSeries.subst_sub (hasSubst_formalPairSubst hΨ),
      MvPowerSeries.subst_C]
  have h0 : MvPowerSeries.constantCoeff
      (formalTaylorSeries f z₀ - MvPowerSeries.C (f z₀)) = 0 := by
    simp
  have hc0 : MvPowerSeries.constantCoeff
      (formalPullback f z₀ Ψhat - MvPowerSeries.C (f z₀)) = 0 := by
    rw [hsub]
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (hasSubst_formalPairSubst hΨ) (constantCoeff_formalPairSubst hΨ) h0
  simpa [map_sub, sub_eq_zero] using hc0

theorem formalPullback_congr_of_eventuallyEq {n : ℕ} {f g : Cn n → ℂ} {z₀ : Cn n}
    (h : f =ᶠ[nhds z₀] g) (Ψhat : FormalHolMap n) :
    formalPullback f z₀ Ψhat = formalPullback g z₀ Ψhat := by
  simp only [formalPullback, formalTaylorSeries_congr_of_eventuallyEq h]

/-- Wirtinger derivatives commute with translation `w ↦ z₀ + w` on `ℂⁿ`. -/
theorem wirt_comp_add_left {n : ℕ} (α β : Fin n → ℕ) (f : Cn n → ℂ) (z₀ w : Cn n) :
    wirt α β (fun x => f (z₀ + x)) w = wirt α β f (z₀ + w) := by
  have hdz : ∀ (v : Cn n) (g : Cn n → ℂ),
      dzDir v (fun x => g (z₀ + x)) = fun x => dzDir v g (z₀ + x) := by
    intro v g
    funext x
    simp [dzDir, fderiv_comp_add_left]
  have hdzb : ∀ (v : Cn n) (g : Cn n → ℂ),
      dzbarDir v (fun x => g (z₀ + x)) = fun x => dzbarDir v g (z₀ + x) := by
    intro v g
    funext x
    simp [dzbarDir, fderiv_comp_add_left]
  have hiter : ∀ (D : Cn n → (Cn n → ℂ) → Cn n → ℂ)
      (_ : ∀ (v : Cn n) (g : Cn n → ℂ), D v (fun x => g (z₀ + x)) = fun x => D v g (z₀ + x))
      (v : Cn n) (k : ℕ) (g : Cn n → ℂ),
      (D v)^[k] (fun x => g (z₀ + x)) = fun x => (D v)^[k] g (z₀ + x) := by
    intro D hD v k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply' (D v) k, ih g, hD v ((D v)^[k] g)]
      funext x
      rw [Function.iterate_succ_apply' (D v) k g]
  have hfold : ∀ (l : _root_.List (Fin n)) (γ : Fin n → ℕ)
      (D : Cn n → (Cn n → ℂ) → Cn n → ℂ)
      (_ : ∀ (v : Cn n) (g : Cn n → ℂ), D v (fun x => g (z₀ + x)) = fun x => D v g (z₀ + x))
      (g : Cn n → ℂ),
      l.foldr (fun j h => (D (Cn.e j))^[γ j] h) (fun x => g (z₀ + x)) =
        fun x => l.foldr (fun j h => (D (Cn.e j))^[γ j] h) g (z₀ + x) := by
    intro l γ D hD g
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [_root_.List.foldr_cons, ih]
      exact hiter D hD (Cn.e j) (γ j) _
  change wirtDir (fun j => Cn.e j) α β (fun x => f (z₀ + x)) w =
    wirtDir (fun j => Cn.e j) α β f (z₀ + w)
  unfold wirtDir
  rw [hfold _ β dzbarDir hdzb, hfold _ α dzDir hdz]

/-- Bridge between `Aclass` and `formalPullback`: if `cplx r ∈ AclassAt Λ.recip 1 z₀` (i.e. the
translation `w ↦ cplx r (z₀ + w)` lies in `𝒜(1; Λ)`), then `Φhat = Ψhat = formalId` witnesses
vanishing of all `(α, β)`-coefficients of `formalPullback (cplx r) z₀ formalId` of `Λ`-weight
strictly less than `1`. -/
theorem formalPullback_id_eq_zero_of_mem_AclassAt {n : ℕ} {r : Cn n → ℝ} {z₀ : Cn n}
    {Λ : Weight n} (hA : cplx r ∈ AclassAt Λ.recip 1 z₀)
    {α β : Fin n → ℕ} (hlt : Λ.monomWt α β < 1) :
    formalBicoeff (formalPullback (cplx r) z₀ formalId) α β = 0 := by
  rw [formalPullback_id, formalBicoeff_formalTaylorSeries]
  have hw0 : wirt α β (cplx r) z₀ = 0 := by
    have hshift := hA.2 α β hlt
    rwa [wirt_comp_add_left, add_zero] at hshift
  simp [hw0]

/-! ### Equivalence and Projection Lemmas for Clauses (1)–(4) and `mainTheorem` -/

/-- Equivalent form of `MainTheoremClause1` restricting `U ⊆ U₀`. -/
theorem mainTheoremClause1_iff_subset {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {z₀ : Cn n}
    (hU₀ : IsOpen U₀) (hz₀ : z₀ ∈ U₀) :
    MainTheoremClause1 U₀ r z₀ ↔
      ∃ U : Set (Cn n), IsOpen U ∧ z₀ ∈ U ∧ U ⊆ U₀ ∧
        ∀ z ∈ U, r z = 0 → multitype r z ≤ multitype r z₀ := by
  constructor
  · rintro ⟨U, hUopen, hz₀U, hle⟩
    refine ⟨U ∩ U₀, hUopen.inter hU₀, ⟨hz₀U, hz₀⟩, Set.inter_subset_right, ?_⟩
    intro z hz hr
    exact hle z ⟨hz.1, hz.2, hr⟩
  · rintro ⟨U, hUopen, hz₀U, _, hle⟩
    exact ⟨U, hUopen, hz₀U, fun z hz => hle z hz.1 hz.2.2⟩

/-- Equivalent form of `MainTheoremClause2` restricting `U ⊆ U₀`. -/
theorem mainTheoremClause2_iff_subset {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {z₀ : Cn n}
    (hU₀ : IsOpen U₀) (hz₀ : z₀ ∈ U₀) :
    MainTheoremClause2 U₀ r z₀ ↔
      ∀ (q : ℕ) (hq : q < n),
        multitype r z₀
            ⟨n - 1 - q,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _)
                (Nat.sub_lt (Nat.zero_lt_of_lt hq) Nat.zero_lt_one)⟩ < ⊤ →
          ∃ U M : Set (Cn n),
            IsOpen U ∧ z₀ ∈ U ∧ U ⊆ U₀ ∧ M ⊆ {w ∈ U | r w = 0} ∧
            IsEmbeddedSubmanifold M ∧ HasConstCRDim M ∧ holomorphicDim r M ≤ q ∧
            z₀ ∈ M ∧ {z ∈ U | r z = 0 ∧ multitype r z = multitype r z₀} ⊆ M := by
  constructor
  · intro h q hq hfin
    obtain ⟨U, M, hUopen, hz₀U, hMsub, hemb, hcr, hhol, hz₀M, heq⟩ := h q hq hfin
    refine ⟨U ∩ U₀, M, hUopen.inter hU₀, ⟨hz₀U, hz₀⟩, Set.inter_subset_right, ?_,
      hemb, hcr, hhol, hz₀M, ?_⟩
    · intro w hw
      have hw' := hMsub hw
      exact ⟨⟨hw'.1, hw'.2.1⟩, hw'.2.2⟩
    · intro z hz
      exact heq ⟨⟨hz.1.1, hz.1.2, hz.2.1⟩, hz.2.2⟩
  · intro h q hq hfin
    obtain ⟨U, M, hUopen, hz₀U, hUU₀, hMsub, hemb, hcr, hhol, hz₀M, heq⟩ := h q hq hfin
    refine ⟨U, M, hUopen, hz₀U, ?_, hemb, hcr, hhol, hz₀M, ?_⟩
    · intro w hw
      have hw' := hMsub hw
      exact ⟨hw'.1, hUU₀ hw'.1, hw'.2⟩
    · intro z hz
      exact heq ⟨hz.1.1, hz.1.2.2, hz.2⟩

/-- When `0 < n`, the first part of `MainTheoremClause3` may be stated equivalently using
`(multitype r z₀).IsFinite`. -/
theorem mainTheoremClause3_iff_isFinite {n : ℕ} (hn : 0 < n) (r : Cn n → ℝ) (z₀ : Cn n) :
    MainTheoremClause3 r z₀ ↔
      ((multitype r z₀).IsFinite → multitype r z₀ ∈ Distinguished r z₀) ∧
      ∃ Φhat Ψhat : FormalHolMap n,
        IsFormalBiholomorphism Φhat Ψhat ∧
        ∀ α β : Fin n → ℕ, (multitype r z₀).monomWt α β < 1 →
          formalBicoeff (formalPullback (cplx r) z₀ Ψhat) α β = 0 := by
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h hfin
    exact h hn (((multitype r z₀).isFinite_iff_last_lt_top hn).mp hfin)
  · intro h hn' hlt
    exact h (((multitype r z₀).isFinite_iff_last_lt_top hn').mpr hlt)

/-- Equivalent characterization of `mainTheorem` using `LeviPscOn r U₀`. -/
theorem mainTheorem_iff_leviPscOn :
    mainTheorem ↔
      ∀ ⦃n : ℕ⦄ (U₀ : Set (Cn n)) (r : Cn n → ℝ),
        IsLocalDefining U₀ r → LeviPscOn r U₀ →
        ∀ z₀ ∈ U₀, r z₀ = 0 → MainTheoremAt U₀ r z₀ := by
  constructor
  · intro h n U₀ r hdef hpsc z₀ hz₀U hz₀0
    exact h U₀ r hdef ((leviPscOn_iff_forall_leviPscNear hdef.isOpen r).mp hpsc) z₀ hz₀U hz₀0
  · intro h n U₀ r hdef hpsc z₀ hz₀U hz₀0
    exact h U₀ r hdef ((leviPscOn_iff_forall_leviPscNear hdef.isOpen r).mpr hpsc) z₀ hz₀U hz₀0

/-- Constructor assembling `mainTheorem` from the four clauses `W4.main1`–`W4.main4`. -/
theorem mainTheorem_mk
    (h1 : ∀ ⦃n : ℕ⦄ {U₀ : Set (Cn n)} {r : Cn n → ℝ},
      IsLocalDefining U₀ r → (∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z) →
      ∀ z₀ ∈ U₀, r z₀ = 0 → MainTheoremClause1 U₀ r z₀)
    (h2 : ∀ ⦃n : ℕ⦄ {U₀ : Set (Cn n)} {r : Cn n → ℝ},
      IsLocalDefining U₀ r → (∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z) →
      ∀ z₀ ∈ U₀, r z₀ = 0 → MainTheoremClause2 U₀ r z₀)
    (h3 : ∀ ⦃n : ℕ⦄ {U₀ : Set (Cn n)} {r : Cn n → ℝ},
      IsLocalDefining U₀ r → (∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z) →
      ∀ z₀ ∈ U₀, r z₀ = 0 → MainTheoremClause3 r z₀)
    (h4 : ∀ ⦃n : ℕ⦄ {U₀ : Set (Cn n)} {r : Cn n → ℝ},
      IsLocalDefining U₀ r → (∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z) →
      ∀ z₀ ∈ U₀, r z₀ = 0 → MainTheoremClause4 r z₀) :
    mainTheorem :=
  fun _ _ _ hdef hpsc z₀ hz₀U hz₀0 =>
    ⟨h1 hdef hpsc z₀ hz₀U hz₀0, h2 hdef hpsc z₀ hz₀U hz₀0,
     h3 hdef hpsc z₀ hz₀U hz₀0, h4 hdef hpsc z₀ hz₀U hz₀0⟩

theorem MainTheoremAt.clause1 {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {z₀ : Cn n}
    (h : MainTheoremAt U₀ r z₀) : MainTheoremClause1 U₀ r z₀ := h.1

theorem MainTheoremAt.clause2 {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {z₀ : Cn n}
    (h : MainTheoremAt U₀ r z₀) : MainTheoremClause2 U₀ r z₀ := h.2.1

theorem MainTheoremAt.clause3 {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {z₀ : Cn n}
    (h : MainTheoremAt U₀ r z₀) : MainTheoremClause3 r z₀ := h.2.2.1

theorem MainTheoremAt.clause3_distinguished {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {z₀ : Cn n}
    (h : MainTheoremAt U₀ r z₀) (hn : 0 < n)
    (hfin : multitype r z₀ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ < ⊤) :
    multitype r z₀ ∈ Distinguished r z₀ :=
  h.2.2.1.1 hn hfin

theorem MainTheoremAt.clause3_formal {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {z₀ : Cn n}
    (h : MainTheoremAt U₀ r z₀) :
    ∃ Φhat Ψhat : FormalHolMap n,
      IsFormalBiholomorphism Φhat Ψhat ∧
      ∀ α β : Fin n → ℕ, (multitype r z₀).monomWt α β < 1 →
        formalBicoeff (formalPullback (cplx r) z₀ Ψhat) α β = 0 :=
  h.2.2.1.2

theorem MainTheoremAt.clause4 {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {z₀ : Cn n}
    (h : MainTheoremAt U₀ r z₀) : MainTheoremClause4 r z₀ := h.2.2.2

end API

end Catlin.C84
