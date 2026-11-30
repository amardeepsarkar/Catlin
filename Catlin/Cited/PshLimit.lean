import Catlin.Standard.Psh.PshLimit

/-!
# Catlin.Cited.PshLimit

Foundational result `found:psh-limit` (Chapter W3 Foundations): limits and averages of
plurisubharmonic polynomials — if real polynomials `P_t` of bounded degree converge coefficientwise
to `P` as `t → 0⁺` and each `P_t` is plurisubharmonic, then `P` is plurisubharmonic (coefficient
convergence gives entrywise convergence of the complex Hessians, and the Hermitian positive
semidefinite cone `Matrix.PosSemidef` is closed and convex).

Proved completely without `sorry` or custom axioms via `Catlin.Standard.Psh.PshLimit`, together
with parameter-space (`IsPshParam`), finite `t`-power sum, and coordinate-scaling / lowest
homogeneous component adapters for `c84:aux:W3-rank-R` and `c84:aux:W3-scaling`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder Topology
open MeasureTheory Catlin

namespace Catlin.Cited

/-- [found:psh-limit] Limits and averages of plurisubharmonic polynomials: if real polynomials
`P_t` on `ℂⁿ` (`t > 0`) of bounded total degree `≤ d` converge coefficientwise to `P` as `t → 0⁺`
(`nhdsWithin (0 : ℝ) (Set.Ioi 0)`), and each `P_t` is plurisubharmonic on `ℂⁿ`
(`Catlin.C84.IsPshOn Set.univ`), then `P` is plurisubharmonic on `ℂⁿ`.
(Coefficient convergence gives entrywise convergence of the complex Hessians; the Hermitian positive
semidefinite cone `Matrix.PosSemidef` is closed.) -/
theorem pshLimit {n d : ℕ}
    {r_t : ℝ → Cn n → ℝ} {r : Cn n → ℝ}
    {P_t : ℝ → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ t : ℝ, 0 < t → (P_t t).totalDegree ≤ d)
    (hr_t : ∀ t : ℝ, 0 < t → cplx (r_t t) = Poly.toFn (P_t t))
    (hr : cplx r = Poly.toFn P)
    (hcoeff : ∀ α β : Fin n → ℕ,
      Filter.Tendsto (fun t : ℝ => Poly.zcoeff (P_t t) α β)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Poly.zcoeff P α β)))
    (hpsh : ∀ t : ℝ, 0 < t → C84.IsPshOn Set.univ (r_t t)) :
    C84.IsPshOn Set.univ r := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact Standard.Psh.isPshOn_univ_of_tendsto_zcoeff (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hdeg t ht)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hr_t t ht)
    hr hcoeff
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hpsh t ht)

/-! ### Part 1: Closedness and Averaging of `Matrix.PosSemidef` & `C²` Hessian Limits -/

/-- Closedness of the Hermitian positive semidefinite cone `{H : Matrix ι ι ℂ | H.PosSemidef}`. -/
theorem pshLimit_posSemidef_isClosed {ι : Type*} :
    IsClosed {H : Matrix ι ι ℂ | H.PosSemidef} :=
  Standard.Psh.isClosed_posSemidef

/-- Closedness of `Matrix.PosSemidef` under entrywise limits along any nontrivial filter `l`. -/
theorem pshLimit_posSemidef_of_tendsto_entrywise {α ι : Type*} {l : Filter α} [l.NeBot]
    {H : α → Matrix ι ι ℂ} {H₀ : Matrix ι ι ℂ}
    (hlim : ∀ i j : ι, Filter.Tendsto (fun t => H t i j) l (nhds (H₀ i j)))
    (hpsd : ∀ᶠ t in l, (H t).PosSemidef) :
    H₀.PosSemidef :=
  Standard.Psh.posSemidef_of_tendsto_entrywise hlim hpsd

/-- Closedness of `Matrix.PosSemidef` under entrywise limits as `t → 0⁺`. -/
theorem pshLimit_posSemidef_nhdsWithin_Ioi_zero {ι : Type*}
    {H : ℝ → Matrix ι ι ℂ} {H₀ : Matrix ι ι ℂ}
    (hlim : ∀ i j : ι,
      Filter.Tendsto (fun t : ℝ => H t i j) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (H₀ i j)))
    (hpsd : ∀ t : ℝ, 0 < t → (H t).PosSemidef) :
    H₀.PosSemidef :=
  Standard.Psh.posSemidef_of_tendsto_nhdsWithin_Ioi_zero hlim hpsd

/-- Nonnegative linear / convex combinations of Hermitian positive semidefinite matrices are
positive semidefinite. -/
theorem pshLimit_posSemidef_finset_sum_smul {α ι : Type*} (s : Finset α)
    {w : α → ℝ} {H : α → Matrix ι ι ℂ}
    (hw : ∀ a ∈ s, 0 ≤ w a) (hH : ∀ a ∈ s, (H a).PosSemidef) :
    (∑ a ∈ s, w a • H a).PosSemidef :=
  Standard.Psh.posSemidef_finset_sum_smul s hw hH

/-- Entrywise interval integral of Hermitian positive semidefinite matrices over `[a, b]` (`a ≤ b`)
is Hermitian positive semidefinite. -/
theorem pshLimit_posSemidef_intervalIntegral {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b)
    {H : ℝ → Matrix ι ι ℂ}
    (hInt : ∀ i j : ι, IntervalIntegrable (fun t => H t i j) volume a b)
    (hpsd : ∀ t ∈ Set.Icc a b, (H t).PosSemidef) :
    (Matrix.of fun i j : ι => ∫ t in a..b, H t i j).PosSemidef :=
  Standard.Psh.posSemidef_intervalIntegral hab hInt hpsd

/-- General `C²` Hessian-limit preservation of `IsPshOn U r` on an open set `U ⊆ ℂⁿ`. -/
theorem pshLimit_of_tendsto_complexHessian {α : Type*} {l : Filter α} [l.NeBot]
    {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {r_t : α → Cn n → ℝ} {r : Cn n → ℝ} (hr : ContDiffOn ℝ 2 r U)
    (hlim : ∀ z ∈ U, ∀ a b : Fin n,
      Filter.Tendsto (fun t => DF78.complexHessian (r_t t) z a b) l
        (nhds (DF78.complexHessian r z a b)))
    (hpsh : ∀ᶠ t in l, C84.IsPshOn U (r_t t)) :
    C84.IsPshOn U r :=
  Standard.Psh.isPshOn_of_tendsto_complexHessian hU hr hlim hpsh

/-! ### Part 2: Polynomial Coefficientwise Limits on `ℂⁿ` and `ℂⁿ × ℂᴺ` -/

/-- Eventual `t → 0⁺` variant of `pshLimit` (requiring bounded degree, reality, and `IsPshOn`
only eventually in `nhdsWithin (0 : ℝ) (Set.Ioi 0)`). -/
theorem pshLimit_eventually {n d : ℕ}
    {r_t : ℝ → Cn n → ℝ} {r : Cn n → ℝ}
    {P_t : ℝ → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (P_t t).totalDegree ≤ d)
    (hr_t : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), cplx (r_t t) = Poly.toFn (P_t t))
    (hr : cplx r = Poly.toFn P)
    (hcoeff : ∀ α β : Fin n → ℕ,
      Filter.Tendsto (fun t : ℝ => Poly.zcoeff (P_t t) α β)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Poly.zcoeff P α β)))
    (hpsh : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), C84.IsPshOn Set.univ (r_t t)) :
    C84.IsPshOn Set.univ r := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact Standard.Psh.isPshOn_univ_of_tendsto_zcoeff hdeg hr_t hr hcoeff hpsh

/-- Arbitrary nontrivial filter (`Filter.atTop` sequential limits, etc.) variant of `pshLimit`. -/
theorem pshLimit_filter {α : Type*} {l : Filter α} [l.NeBot] {n d : ℕ}
    {r_t : α → Cn n → ℝ} {r : Cn n → ℝ}
    {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hr_t : ∀ᶠ t in l, cplx (r_t t) = Poly.toFn (P_t t))
    (hr : cplx r = Poly.toFn P)
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β')))
    (hpsh : ∀ᶠ t in l, C84.IsPshOn Set.univ (r_t t)) :
    C84.IsPshOn Set.univ r :=
  Standard.Psh.isPshOn_univ_of_tendsto_zcoeff hdeg hr_t hr hcoeff hpsh

/-- Self-contained polynomial form of `pshLimit` as `t → 0⁺`: automatically deduces
`P.totalDegree ≤ d`, reality `cplx (fun z => (Poly.toFn P z).re) = Poly.toFn P`, `IsPshOn Set.univ`,
and `CConvexGromov.IsContinuousPSH Set.univ` directly from `P_t` and `P`. -/
theorem pshLimit_poly_re {n d : ℕ}
    {P_t : ℝ → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ t : ℝ, 0 < t → (P_t t).totalDegree ≤ d)
    (hreal : ∀ t : ℝ, 0 < t → ∀ z : Cn n, (Poly.toFn (P_t t) z).im = 0)
    (hcoeff : ∀ α β : Fin n → ℕ,
      Filter.Tendsto (fun t : ℝ => Poly.zcoeff (P_t t) α β)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Poly.zcoeff P α β)))
    (hpsh : ∀ t : ℝ, 0 < t → C84.IsPshOn Set.univ (fun z : Cn n => (Poly.toFn (P_t t) z).re)) :
    P.totalDegree ≤ d ∧
      cplx (fun z : Cn n => (Poly.toFn P z).re) = Poly.toFn P ∧
      C84.IsPshOn Set.univ (fun z : Cn n => (Poly.toFn P z).re) ∧
      CConvexGromov.IsContinuousPSH Set.univ (fun z : Cn n => (Poly.toFn P z).re) := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact Standard.Psh.isPshOn_univ_re_of_tendsto_zcoeff (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hdeg t ht)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hreal t ht)
    hcoeff
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hpsh t ht)

/-- Explicit entrywise complex Hessian convergence `DF78.complexHessian (r_t t) z a b →
DF78.complexHessian r z a b` as `t → 0⁺` for bounded-degree real polynomials. -/
theorem pshLimit_complexHessian_tendsto {n d : ℕ}
    {r_t : ℝ → Cn n → ℝ} {r : Cn n → ℝ}
    {P_t : ℝ → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ t : ℝ, 0 < t → (P_t t).totalDegree ≤ d)
    (hr_t : ∀ t : ℝ, 0 < t → cplx (r_t t) = Poly.toFn (P_t t))
    (hr : cplx r = Poly.toFn P)
    (hcoeff : ∀ α β : Fin n → ℕ,
      Filter.Tendsto (fun t : ℝ => Poly.zcoeff (P_t t) α β)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Poly.zcoeff P α β)))
    (z : Cn n) (a b : Fin n) :
    Filter.Tendsto (fun t : ℝ => DF78.complexHessian (r_t t) z a b)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (DF78.complexHessian r z a b)) := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact Standard.Psh.tendsto_complexHessian_of_tendsto_zcoeff (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hdeg t ht)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hr_t t ht)
    hr hcoeff z a b

/-- Parameter-space (`ℂⁿ × ℂᴺ`, `IsPshParam`) counterpart of `pshLimit` as `t → 0⁺`. -/
theorem pshLimit_param {n N d : ℕ}
    {r_t : ℝ → Cn n × Cn N → ℝ} {r : Cn n × Cn N → ℝ}
    {P_t : ℝ → Poly (Fin n ⊕ Fin N)} {P : Poly (Fin n ⊕ Fin N)}
    (hdeg : ∀ t : ℝ, 0 < t → (P_t t).totalDegree ≤ d)
    (hr_t : ∀ t : ℝ, 0 < t → cplx (r_t t) = Poly.toFnParam (P_t t))
    (hr : cplx r = Poly.toFnParam P)
    (hcoeff : ∀ (α β : Fin n → ℕ) (γ δ : Fin N → ℕ),
      Filter.Tendsto (fun t : ℝ => Poly.zcoeffParam (P_t t) α β γ δ)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Poly.zcoeffParam P α β γ δ)))
    (hpsh : ∀ t : ℝ, 0 < t → C84.IsPshParam (r_t t)) :
    C84.IsPshParam r := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact Standard.Psh.isPshParam_of_tendsto_zcoeffParam (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hdeg t ht)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hr_t t ht)
    hr hcoeff
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hpsh t ht)

/-- Self-contained parameter-space (`ℂⁿ × ℂᴺ`) counterpart of `pshLimit_poly_re`. -/
theorem pshLimit_param_poly_re {n N d : ℕ}
    {P_t : ℝ → Poly (Fin n ⊕ Fin N)} {P : Poly (Fin n ⊕ Fin N)}
    (hdeg : ∀ t : ℝ, 0 < t → (P_t t).totalDegree ≤ d)
    (hreal : ∀ t : ℝ, 0 < t → ∀ x : Cn n × Cn N, (Poly.toFnParam (P_t t) x).im = 0)
    (hcoeff : ∀ (α β : Fin n → ℕ) (γ δ : Fin N → ℕ),
      Filter.Tendsto (fun t : ℝ => Poly.zcoeffParam (P_t t) α β γ δ)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Poly.zcoeffParam P α β γ δ)))
    (hpsh : ∀ t : ℝ, 0 < t →
      C84.IsPshParam (fun x : Cn n × Cn N => (Poly.toFnParam (P_t t) x).re)) :
    P.totalDegree ≤ d ∧
      cplx (fun x : Cn n × Cn N => (Poly.toFnParam P x).re) = Poly.toFnParam P ∧
      C84.IsPshParam (fun x : Cn n × Cn N => (Poly.toFnParam P x).re) := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact Standard.Psh.isPshParam_re_of_tendsto_zcoeffParam (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hdeg t ht)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hreal t ht)
    hcoeff
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hpsh t ht)

/-- Equivalence between `IsPshParam` on `ℂ¹ × ℂ¹` and `IsPshOn Set.univ` on `ℂ²`
(bridging `c84:aux:W3-scaling` and `c84:aux:W3-hessians`). -/
theorem pshLimit_param_fin1_iff_fin2 {r : Cn 1 × Cn 1 → ℝ} :
    C84.IsPshParam r ↔
      C84.IsPshOn Set.univ (fun z : Cn 2 => r (Cn.mk fun _ => z 0, Cn.mk fun _ => z 1)) :=
  Standard.Psh.isPshParam_fin1_iff_isPshOn_fin2

/-! ### Part 3: Downstream Caller Adapters (`c84:aux:W3-rank-R` & `c84:aux:W3-scaling`) -/

/-- Finite real-exponent polynomial sum limit on `ℂⁿ`: if `E ⊂ [0, ∞)` is finite, each `r_e`
(`e ∈ E`) is a real polynomial on `ℂⁿ`, and `z ↦ ∑_{e ∈ E} t^e r_e(z)` is plurisubharmonic on
`ℂⁿ` for all `t > 0`, then the `e = 0` term (`r_0` if `0 ∈ E`, else `0`) is plurisubharmonic on
`ℂⁿ`. -/
theorem pshLimit_finset_rpow {n : ℕ} (E : Finset ℝ)
    {r_fam : ℝ → Cn n → ℝ} {r₀ : Cn n → ℝ}
    (hE_nn : ∀ e ∈ E, 0 ≤ e)
    (hpoly : ∀ e ∈ E, ∃ q : Poly (Fin n), cplx (r_fam e) = Poly.toFn q)
    (hr₀ : ((0 : ℝ) ∈ E → r₀ = r_fam 0) ∧ ((0 : ℝ) ∉ E → r₀ = 0))
    (hpsh : ∀ t : ℝ, 0 < t →
      C84.IsPshOn Set.univ (fun z : Cn n => ∑ e ∈ E, Real.rpow t e * r_fam e z)) :
    C84.IsPshOn Set.univ r₀ :=
  Standard.Psh.isPshOn_of_finset_rpow_poly E hE_nn hpoly hr₀
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hpsh t ht)

/-- Parameter-space (`IsPshParam`) counterpart of `pshLimit_finset_rpow` (`c84:aux:W3-scaling`
Step 4). -/
theorem pshLimit_param_finset_rpow {n N : ℕ} (E : Finset ℝ)
    {r_fam : ℝ → Cn n × Cn N → ℝ} {r₀ : Cn n × Cn N → ℝ}
    (hE_nn : ∀ e ∈ E, 0 ≤ e)
    (hpoly : ∀ e ∈ E, ∃ q : Poly (Fin n ⊕ Fin N), cplx (r_fam e) = Poly.toFnParam q)
    (hr₀ : ((0 : ℝ) ∈ E → r₀ = r_fam 0) ∧ ((0 : ℝ) ∉ E → r₀ = 0))
    (hpsh : ∀ t : ℝ, 0 < t →
      C84.IsPshParam (fun x : Cn n × Cn N => ∑ e ∈ E, Real.rpow t e * r_fam e x)) :
    C84.IsPshParam r₀ :=
  Standard.Psh.isPshParam_of_finset_rpow_poly E hE_nn hpoly hr₀
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hpsh t ht)

/-- General `ℕ`-weighted lowest homogeneous component extraction via rescaling
`t⁻¹ ^ m * r (scaleByNatWeight w t z)` as `t → 0⁺`. -/
theorem pshLimit_weightedHomogPart {n : ℕ} (w : Fin n → ℕ) (m : ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r)
    (hmin : ∀ α β : Fin n → ℕ, Poly.zcoeff P α β ≠ 0 → m ≤ Standard.Psh.natWt w α β) :
    let P_m : Poly (Fin n) := MvPolynomial.weightedHomogeneousComponent (Sum.elim w w) m P
    let r_m : Cn n → ℝ := fun z => (Poly.toFn P_m z).re
    P_m.totalDegree ≤ P.totalDegree ∧
      P_m.IsHomog (fun j => (w j : ℝ)) (m : ℝ) ∧
      (∀ α β : Fin n → ℕ,
        Poly.zcoeff P_m α β = if Standard.Psh.natWt w α β = m then Poly.zcoeff P α β else 0) ∧
      cplx r_m = Poly.toFn P_m ∧
      C84.IsPshOn Set.univ r_m ∧
      (∀ z : Cn n,
        Filter.Tendsto (fun t : ℝ => t⁻¹ ^ m * r (Standard.Psh.scaleByNatWeight w t z))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (r_m z))) :=
  Standard.Psh.isPshOn_weightedHomogeneousComponent_of_le w m hr hpsh hmin

/-- Additive lowest-weight decomposition: if `G = f + E` is plurisubharmonic on `ℂⁿ`, `f` is
`w`-homogeneous of weight `m`, and `E` has strictly higher `w`-weight `> m`, then `f` is
plurisubharmonic on `ℂⁿ`. -/
theorem pshLimit_add_higher_natWeight {n : ℕ} (w : Fin n → ℕ) (m : ℕ)
    {G f E : Cn n → ℝ} {P_f P_E : Poly (Fin n)}
    (hf : cplx f = Poly.toFn P_f)
    (hE : cplx E = Poly.toFn P_E)
    (hG_eq : ∀ z : Cn n, G z = f z + E z)
    (hG_psh : C84.IsPshOn Set.univ G)
    (hf_hom : ∀ α β : Fin n → ℕ, Poly.zcoeff P_f α β ≠ 0 → Standard.Psh.natWt w α β = m)
    (hE_gt : ∀ α β : Fin n → ℕ, Poly.zcoeff P_E α β ≠ 0 → m < Standard.Psh.natWt w α β) :
    C84.IsPshOn Set.univ f :=
  Standard.Psh.isPshOn_of_add_higher_natWeight w m hf hE hG_eq hG_psh hf_hom hE_gt

/-- Single-coordinate lowest homogeneous component of `(z_i, z̄_i)`-degree `m` (`c84:aux:W3-scaling`
Step 4, `c84:aux:W3-rank-R` Step 5). -/
theorem pshLimit_coordHomogPart {n : ℕ} (i : Fin n) (m : ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r)
    (hmin : ∀ α β : Fin n → ℕ, Poly.zcoeff P α β ≠ 0 → m ≤ α i + β i) :
    let P_m : Poly (Fin n) := Standard.Psh.coordHomogPart i m P
    let r_m : Cn n → ℝ := fun z => (Poly.toFn P_m z).re
    P_m.totalDegree ≤ P.totalDegree ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff P_m α β = if α i + β i = m then Poly.zcoeff P α β else 0) ∧
      cplx r_m = Poly.toFn P_m ∧
      C84.IsPshOn Set.univ r_m ∧
      (∀ z : Cn n,
        Filter.Tendsto (fun t : ℝ => t⁻¹ ^ m * r (Standard.Psh.scaleCoordSingle i t z))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (r_m z))) := by
  obtain ⟨hdeg, _, hzcoeff, hcplx, hpsh_m, htend⟩ :=
    Standard.Psh.isPshOn_weightedHomogeneousComponent_of_le (Pi.single i 1) m hr hpsh fun α β hc => by
      rw [Standard.Psh.natWt_single]
      exact hmin α β hc
  exact ⟨hdeg, fun α β => by simpa [Standard.Psh.natWt_single] using hzcoeff α β, hcplx, hpsh_m, htend⟩

/-- Shifted single-coordinate lowest homogeneous component `lim_{t → 0⁺} t⁻ᵐ r(z₀ e_i + scale_i(t) z)`
(`c84:aux:W3-scaling` Step 5: `f̂(ζ, θ) = lim_{t → 0⁺} t⁻ˡ f(ζ, θ₀ + t θ)`). -/
theorem pshLimit_shift_coordHomogPart {n : ℕ} (i : Fin n) (z₀ : ℂ) (m : ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r)
    (hmin : ∀ α β : Fin n → ℕ,
      Poly.zcoeff (Poly.shiftPoly (Pi.single i z₀) P) α β ≠ 0 → m ≤ α i + β i) :
    let q : Poly (Fin n) := Poly.shiftPoly (Pi.single i z₀) P
    let q_m : Poly (Fin n) := Standard.Psh.coordHomogPart i m q
    let r_m : Cn n → ℝ := fun z => (Poly.toFn q_m z).re
    q_m.totalDegree ≤ q.totalDegree ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff q_m α β = if α i + β i = m then Poly.zcoeff q α β else 0) ∧
      cplx r_m = Poly.toFn q_m ∧
      C84.IsPshOn Set.univ r_m ∧
      (∀ z : Cn n,
        Filter.Tendsto (fun t : ℝ => t⁻¹ ^ m * r (z₀ • Cn.e i + Standard.Psh.scaleCoordSingle i t z))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (r_m z))) :=
  Standard.Psh.isPshOn_shift_coordHomogPart i z₀ m hr hpsh hmin

/-- Quadratic `c(θ) |u|²` extraction on `ℂ²` (`c84:aux:W3-rank-R` Step 5 → `c84:aux:W3-Re-theta`):
if `G(u, θ) = c(θ) |u|² + E(u, θ)` (`z 0 = u`, `z 1 = θ`) is plurisubharmonic on `ℂ²`, where
`c : ℂ → ℝ` is a real polynomial in `(θ, θ̄)` and `E` is a real polynomial all of whose occurring
monomials have `(u, ū)`-degree `α 0 + β 0 ≥ 3`, then `(u, θ) ↦ c(θ) |u|²` is plurisubharmonic on
`ℂ²`. -/
theorem pshLimit_fin2_quad_of_higher_deg
    {G E : Cn 2 → ℝ} {c : ℂ → ℝ} {P_E : Poly (Fin 2)}
    (hc_poly : ∃ p : Poly (Fin 1), ∀ θ : ℂ, (c θ : ℂ) = Poly.zeval p (fun _ => θ))
    (hE_poly : cplx E = Poly.toFn P_E)
    (hE_deg : ∀ α β : Fin 2 → ℕ, Poly.zcoeff P_E α β ≠ 0 → 3 ≤ α 0 + β 0)
    (hG_eq : ∀ z : Cn 2, G z = c (z 1) * ‖z 0‖ ^ 2 + E z)
    (hG_psh : C84.IsPshOn Set.univ G) :
    C84.IsPshOn Set.univ (fun z : Cn 2 => c (z 1) * ‖z 0‖ ^ 2) :=
  Standard.Psh.isPshOn_fin2_quad_of_higher_deg hc_poly hE_poly hE_deg hG_eq hG_psh

end Catlin.Cited
