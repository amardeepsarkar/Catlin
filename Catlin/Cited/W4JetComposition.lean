import Catlin.Standard.Holomorphic.W4JetComposition
import Catlin.C84.W1a.MainTheorem

/-!
# Jets of compositions (`found:W4-jet-composition`)

Formalizes `Catlin.Cited.w4JetComposition` (blueprint `found:W4-jet-composition`, Chapter W4
Foundations) completely without `sorry` or custom axioms via the shared multivariable engine
`Catlin.Standard.Holomorphic.W4JetComposition`.

* `Catlin.Cited.w4JetComposition`: canonical `[found:W4-jet-composition]` theorem covering:
  1. Right-invariance of degree-`≤ N` Taylor polynomials of `f ∘ G` under replacing `G` by a
     holomorphic map `G'` with `G'(0) = 0` and the same degree-`≤ N` Taylor polynomial at `0`.
  2. Left-invariance of degree-`≤ N` Taylor polynomials of `f ∘ G` under replacing `f` by a smooth
     function `f'` with the same degree-`≤ N` Taylor polynomial at `0`.
  3. Coefficientwise well-definedness of formal power series composition
     `f̂ ∘ (Ĝ, conj(Ĝ))` (`MvPowerSeries.HasSubst (formalPairSubst Ĝ)`), its degree-`≤ N`
     truncation identity with `T_N f̂ ∘ (T_N Ĝ, conj(T_N Ĝ))`, and exact identification
     `formalWirtingerSeries (f ∘ G) 0 = formalComposeWirtinger (formalWirtingerSeries f 0) (formalHolSeries G 0)`
     and `wirtTaylorPoly N (f ∘ G) 0 = trunc_{≤ N}(T_N f ∘ (T_N G, conj(T_N G)))`.
* Projection lemmas and downstream adapters for `c84:aux:W4-main-3` (`Catlin.C84.W4.main3`) and
  `c84:aux:W4-main-4` (`Catlin.C84.W4.main4`), connecting directly to `Catlin.C84.FormalHolMap`,
  `Catlin.C84.formalTaylorSeries`, `Catlin.C84.formalPullback`, `Catlin.C84.formalBicoeff`,
  `Catlin.C84.formalComp`, and `Catlin.C84.Aclass`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.Standard.Calculus Catlin.Standard.Holomorphic

namespace Catlin.Cited

/-- [found:W4-jet-composition] Jets of compositions.
Let `f` be smooth near `0 ∈ ℂⁿ` (`SmoothNear f 0`) and `G, G' : ℂᵐ → ℂⁿ` be holomorphic near `0`
(`HolomorphicNear G 0`, `HolomorphicNear G' 0`) with `G 0 = G' 0 = 0`.
1. **(Right invariance)** For every `N ∈ ℕ`, if `G` and `G'` have the same degree-`≤ N` Taylor
   polynomial at `0` componentwise (`∀ k, wirtTaylorPoly N (fun w => G w k) 0 = wirtTaylorPoly N (fun w => G' w k) 0`),
   then `f ∘ G` and `f ∘ G'` are smooth near `0` and have the same degree-`≤ N` Taylor polynomial at `0`.
2. **(Left invariance)** For every `N ∈ ℕ`, if `f` and `f'` are smooth near `0 ∈ ℂⁿ` and have the
   same degree-`≤ N` Taylor polynomial at `0` (`wirtTaylorPoly N f 0 = wirtTaylorPoly N f' 0`), then
   `f ∘ G` and `f' ∘ G` are smooth near `0` and have the same degree-`≤ N` Taylor polynomial at `0`.
3. **(Formal composition and truncation)**
   (a) For any `F̂ ∈ ℂ⟦z, z̄⟧` and `Ĝ ∈ (ℂ⟦w⟧)ⁿ` without constant term
       (`∀ k, MvPowerSeries.constantCoeff (Ĝ k) = 0`), the formal Wirtinger composition
       `F̂ ∘ (Ĝ, conj(Ĝ))` (`formalComposeWirtinger F̂ Ĝ`) is well-defined coefficientwise
       (`MvPowerSeries.HasSubst (formalPairSubst Ĝ)`), and its degree-`≤ N` part
       `(formalComposeWirtinger F̂ Ĝ).truncTotal (N + 1)` equals the degree-`≤ N` part of
       `T_N F̂ ∘ (T_N Ĝ, conj(T_N Ĝ))`.
   (b) When `f` is smooth near `0` and `G` is holomorphic near `0` with `G 0 = 0`, the formal
       Wirtinger Taylor series of `f ∘ G` at `0` equals
       `formalComposeWirtinger (formalWirtingerSeries f 0) (formalHolSeries G 0)`, and
       `wirtTaylorPoly N (f ∘ G) 0` equals the degree-`≤ N` part of
       `T_N f ∘ (T_N G, conj(T_N G))`.

Reference: Faà di Bruno formula (`found:faa-di-bruno`); L. Hörmander, *The Analysis of Linear
Partial Differential Operators I*, §1.1. -/
theorem w4JetComposition :
    (∀ ⦃m n : ℕ⦄ {f : Cn n → ℂ} {G G' : Cn m → Cn n},
      SmoothNear f 0 → HolomorphicNear G 0 → HolomorphicNear G' 0 →
      G 0 = 0 → G' 0 = 0 → ∀ N : ℕ,
        (∀ k : Fin n, wirtTaylorPoly N (fun w => G w k) 0 =
          wirtTaylorPoly N (fun w => G' w k) 0) →
        SmoothNear (f ∘ G) 0 ∧ SmoothNear (f ∘ G') 0 ∧
        wirtTaylorPoly N (f ∘ G) 0 = wirtTaylorPoly N (f ∘ G') 0) ∧
    (∀ ⦃m n : ℕ⦄ {f f' : Cn n → ℂ} {G : Cn m → Cn n},
      SmoothNear f 0 → SmoothNear f' 0 → HolomorphicNear G 0 → G 0 = 0 → ∀ N : ℕ,
        wirtTaylorPoly N f 0 = wirtTaylorPoly N f' 0 →
        SmoothNear (f ∘ G) 0 ∧ SmoothNear (f' ∘ G) 0 ∧
        wirtTaylorPoly N (f ∘ G) 0 = wirtTaylorPoly N (f' ∘ G) 0) ∧
    ((∀ ⦃m n : ℕ⦄ (Fhat : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
        (Ghat : Fin n → MvPowerSeries (Fin m) ℂ),
        (∀ k : Fin n, MvPowerSeries.constantCoeff (Ghat k) = 0) →
        MvPowerSeries.HasSubst (formalPairSubst Ghat) ∧
        ∀ N : ℕ,
          (formalComposeWirtinger Fhat Ghat).truncTotal (N + 1) =
            ((polyComposeWirtinger (Fhat.truncTotal (N + 1))
              (fun k => MvPolynomial.rename Sum.inl ((Ghat k).truncTotal (N + 1))) :
              Poly (Fin m)) : MvPowerSeries (Fin m ⊕ Fin m) ℂ).truncTotal (N + 1)) ∧
     (∀ ⦃m n : ℕ⦄ {f : Cn n → ℂ} {G : Cn m → Cn n},
        SmoothNear f 0 → HolomorphicNear G 0 → G 0 = 0 →
        formalWirtingerSeries (f ∘ G) 0 =
          formalComposeWirtinger (formalWirtingerSeries f 0) (formalHolSeries G 0) ∧
        ∀ N : ℕ,
          wirtTaylorPoly N (f ∘ G) 0 =
            ((polyComposeWirtinger (wirtTaylorPoly N f 0)
              (fun k => wirtTaylorPoly N (fun w => G w k) 0) :
              Poly (Fin m)) : MvPowerSeries (Fin m ⊕ Fin m) ℂ).truncTotal (N + 1))) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
  · intro m n f G G' hf hG hG' hG0 hG'0 N hT
    have hGs := HolomorphicNear.smoothNear hG
    have hG's := HolomorphicNear.smoothNear hG'
    exact ⟨SmoothNear.comp (by simpa [hG0] using hf) hGs,
      SmoothNear.comp (by simpa [hG'0] using hf) hG's,
      wirtTaylorPoly_comp_eq_of_smoothNear_right hf hGs hG's hG0 hG'0 N hT⟩
  · intro m n f f' G hf hf' hG hG0 N hT
    have hGs := HolomorphicNear.smoothNear hG
    exact ⟨SmoothNear.comp (by simpa [hG0] using hf) hGs,
      SmoothNear.comp (by simpa [hG0] using hf') hGs,
      wirtTaylorPoly_comp_eq_of_smoothNear_left hf hf' hGs hG0 N hT⟩
  · intro m n Fhat Ghat hG
    exact ⟨hasSubst_formalPairSubst hG,
      fun N => truncTotal_formalComposeWirtinger N Fhat Ghat hG⟩
  · intro m n f G hf hG hG0
    exact ⟨formalWirtingerSeries_comp hf hG hG0,
      fun N => wirtTaylorPoly_comp_eq_truncTotal_polyComposeWirtinger N hf hG hG0⟩

/-! ## Ergonomic Projections -/

theorem w4JetComposition_right {m n : ℕ} {f : Cn n → ℂ} {G G' : Cn m → Cn n}
    (hf : SmoothNear f 0) (hG : HolomorphicNear G 0) (hG' : HolomorphicNear G' 0)
    (hG0 : G 0 = 0) (hG'0 : G' 0 = 0) (N : ℕ)
    (hT : ∀ k : Fin n, wirtTaylorPoly N (fun w => G w k) 0 =
      wirtTaylorPoly N (fun w => G' w k) 0) :
    wirtTaylorPoly N (f ∘ G) 0 = wirtTaylorPoly N (f ∘ G') 0 :=
  (w4JetComposition.1 hf hG hG' hG0 hG'0 N hT).2.2

theorem w4JetComposition_left {m n : ℕ} {f f' : Cn n → ℂ} {G : Cn m → Cn n}
    (hf : SmoothNear f 0) (hf' : SmoothNear f' 0) (hG : HolomorphicNear G 0)
    (hG0 : G 0 = 0) (N : ℕ)
    (hT : wirtTaylorPoly N f 0 = wirtTaylorPoly N f' 0) :
    wirtTaylorPoly N (f ∘ G) 0 = wirtTaylorPoly N (f' ∘ G) 0 :=
  (w4JetComposition.2.1 hf hf' hG hG0 N hT).2.2

theorem w4JetComposition_right_wirt {m n : ℕ} {f : Cn n → ℂ} {G G' : Cn m → Cn n}
    (hf : SmoothNear f 0) (hG : HolomorphicNear G 0) (hG' : HolomorphicNear G' 0)
    (hG0 : G 0 = 0) (hG'0 : G' 0 = 0) (N : ℕ)
    (hT : ∀ (k : Fin n) (α : Fin m → ℕ), midxAbs α ≤ N →
      wirt α 0 (fun w => G w k) 0 = wirt α 0 (fun w => G' w k) 0)
    {α β : Fin m → ℕ} (hαβ : midxAbs α + midxAbs β ≤ N) :
    wirt α β (f ∘ G) 0 = wirt α β (f ∘ G') 0 := by
  have hpoly : ∀ k : Fin n,
      wirtTaylorPoly N (fun w => G w k) 0 = wirtTaylorPoly N (fun w => G' w k) 0 := by
    intro k
    rw [wirtTaylorPoly_eq_iff]
    intro α' β' hle
    by_cases hβ' : β' = 0
    · subst hβ'
      exact hT k α' (by simpa using hle)
    · rw [wirt_eq_zero_of_holomorphicNear (HolomorphicNear.coord hG k) α' β' hβ',
        wirt_eq_zero_of_holomorphicNear (HolomorphicNear.coord hG' k) α' β' hβ']
  exact (wirtTaylorPoly_eq_iff.mp (w4JetComposition_right hf hG hG' hG0 hG'0 N hpoly)) α β hαβ

theorem w4JetComposition_left_wirt {m n : ℕ} {f f' : Cn n → ℂ} {G : Cn m → Cn n}
    (hf : SmoothNear f 0) (hf' : SmoothNear f' 0) (hG : HolomorphicNear G 0)
    (hG0 : G 0 = 0) (N : ℕ)
    (hT : ∀ α' β' : Fin n → ℕ, midxAbs α' + midxAbs β' ≤ N → wirt α' β' f 0 = wirt α' β' f' 0)
    {α β : Fin m → ℕ} (hαβ : midxAbs α + midxAbs β ≤ N) :
    wirt α β (f ∘ G) 0 = wirt α β (f' ∘ G) 0 :=
  (wirtTaylorPoly_eq_iff.mp
    (w4JetComposition_left hf hf' hG hG0 N (wirtTaylorPoly_eq_iff.mpr hT))) α β hαβ

theorem w4JetComposition_series_comp {m n : ℕ} {f : Cn n → ℂ} {G : Cn m → Cn n}
    (hf : SmoothNear f 0) (hG : HolomorphicNear G 0) (hG0 : G 0 = 0) :
    formalWirtingerSeries (f ∘ G) 0 =
      formalComposeWirtinger (formalWirtingerSeries f 0) (formalHolSeries G 0) :=
  (w4JetComposition.2.2.2 hf hG hG0).1

/-! ## Downstream Adapters for `c84:aux:W4-main-3` and `c84:aux:W4-main-4` -/

theorem formalWirtingerSeries_eq_formalTaylorSeries {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n) :
    formalWirtingerSeries f z₀ = Catlin.C84.formalTaylorSeries f z₀ :=
  rfl

theorem formalComposeWirtinger_eq_formalPullback {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n)
    (Ψhat : Catlin.C84.FormalHolMap n) :
    formalComposeWirtinger (formalWirtingerSeries f z₀) Ψhat =
      Catlin.C84.formalPullback f z₀ Ψhat :=
  rfl

/-- Coefficientwise criterion for `(Ghat k).truncTotal (N + 1) = (formalHolSeries G 0 k).truncTotal (N + 1)`. -/
theorem w4JetComposition_truncTotal_formalHolSeries_of_coeff_eq {m n : ℕ} (N : ℕ)
    {G : Cn m → Cn n} {Ghat : Fin n → MvPowerSeries (Fin m) ℂ}
    (hcoeff : ∀ (k : Fin n) (α : Fin m → ℕ), midxAbs α ≤ N →
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) (Ghat k) =
        wirt α 0 (fun w => G w k) 0 / (midxFact α : ℂ)) (k : Fin n) :
    (Ghat k).truncTotal (N + 1) = (formalHolSeries G 0 k).truncTotal (N + 1) := by
  ext d
  by_cases hd : d.degree < N + 1
  · rw [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd]
    let α : Fin m → ℕ := fun i => d i
    have hd_eq : Finsupp.equivFunOnFinite.symm α = d := by
      ext i; rfl
    have hdeg : midxAbs α ≤ N := by
      have h1 : midxAbs α = d.degree := by
        rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
        rfl
      omega
    have hc := hcoeff k α hdeg
    rw [hd_eq] at hc
    exact hc
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd),
      MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd)]

/-- Matching `c84:aux:W4-main-3` Step 8: if `g` is smooth near `0 ∈ ℂⁿ`, `G` is holomorphic near
`0` with `G 0 = 0`, and `Ψhat : FormalHolMap n` agrees with `formalHolSeries G 0` up to degree `N`,
then `(formalPullback g 0 Ψhat).truncTotal (N + 1) = wirtTaylorPoly N (g ∘ G) 0`. -/
theorem w4JetComposition_formalPullback_truncTotal_eq {n : ℕ} (N : ℕ)
    {g : Cn n → ℂ} {G : Cn n → Cn n}
    (hg : SmoothNear g 0) (hG : HolomorphicNear G 0) (hG0 : G 0 = 0)
    (Ψhat : Catlin.C84.FormalHolMap n)
    (hΨ : ∀ k : Fin n, (Ψhat k).truncTotal (N + 1) = (formalHolSeries G 0 k).truncTotal (N + 1)) :
    (Catlin.C84.formalPullback g 0 Ψhat).truncTotal (N + 1) = wirtTaylorPoly N (g ∘ G) 0 :=
  (truncTotal_formalComposeWirtinger_eq_wirtTaylorPoly N hg hG hG0 Ψhat hΨ).symm

/-- Coefficientwise version of `w4JetComposition_formalPullback_truncTotal_eq` for
`c84:aux:W4-main-3` Step 8: if `Ψhat` agrees with `formalHolSeries G 0` on coefficients of degree
`≤ N := |α| + |β|`, then `formalBicoeff (formalPullback g 0 Ψhat) α β = wirt α β (g ∘ G) 0 / (α! β!)`. -/
theorem w4JetComposition_formalBicoeff_pullback_eq {n : ℕ} (N : ℕ)
    {g : Cn n → ℂ} {G : Cn n → Cn n}
    (hg : SmoothNear g 0) (hG : HolomorphicNear G 0) (hG0 : G 0 = 0)
    (Ψhat : Catlin.C84.FormalHolMap n)
    (hΨ : ∀ k : Fin n, (Ψhat k).truncTotal (N + 1) = (formalHolSeries G 0 k).truncTotal (N + 1))
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ N) :
    Catlin.C84.formalBicoeff (Catlin.C84.formalPullback g 0 Ψhat) α β =
      wirt α β (g ∘ G) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
  have htr := w4JetComposition_formalPullback_truncTotal_eq N hg hG hG0 Ψhat hΨ
  have hc := congrArg (fun P => Poly.zcoeff P α β) htr
  have hdeg : (Poly.biIdx α β).degree < N + 1 := by
    rw [degree_biIdx]; omega
  change ((Catlin.C84.formalPullback g 0 Ψhat).truncTotal (N + 1)).coeff (Poly.biIdx α β) =
    Poly.zcoeff (wirtTaylorPoly N (g ∘ G) 0) α β at hc
  rw [MvPowerSeries.coeff_truncTotal _ hdeg, zcoeff_wirtTaylorPoly] at hc
  simp only [hαβ, ↓reduceIte] at hc
  exact hc

/-- Direct `Aclass` vanishing consequence for `c84:aux:W4-main-3` Step 8: if `g ∘ G ∈ Aclass μ 1`,
`wt μ α β < 1`, and `Ψhat` agrees with `G` up to degree `N ≥ |α| + |β|`, then
`formalBicoeff (formalPullback g 0 Ψhat) α β = 0`. -/
theorem w4JetComposition_formalBicoeff_eq_zero_of_mem_Aclass {n : ℕ} (N : ℕ)
    {μ : Fin n → ℝ} {g : Cn n → ℂ} {G : Cn n → Cn n}
    (hg : SmoothNear g 0) (hG : HolomorphicNear G 0) (hG0 : G 0 = 0)
    (hA : (g ∘ G) ∈ Catlin.C84.Aclass μ 1)
    (Ψhat : Catlin.C84.FormalHolMap n)
    (hΨ : ∀ k : Fin n, (Ψhat k).truncTotal (N + 1) = (formalHolSeries G 0 k).truncTotal (N + 1))
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ N) (hwt : wt μ α β < 1) :
    Catlin.C84.formalBicoeff (Catlin.C84.formalPullback g 0 Ψhat) α β = 0 := by
  rw [w4JetComposition_formalBicoeff_pullback_eq N hg hG hG0 Ψhat hΨ hαβ,
    hA.2 α β hwt, zero_div]

/-- Associativity of `formalPullback` with `formalComp` (`c84:aux:W4-main-3` Step 9). -/
theorem w4JetComposition_formalPullback_comp {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n)
    {Hhat Ψhat : Catlin.C84.FormalHolMap n}
    (hH : ∀ k : Fin n, MvPowerSeries.constantCoeff (Hhat k) = 0)
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    Catlin.C84.formalPullback f z₀ (Catlin.C84.formalComp Hhat Ψhat) =
      MvPowerSeries.subst (Catlin.C84.formalPairSubst Ψhat)
        (Catlin.C84.formalPullback f z₀ Hhat) :=
  formalComposeWirtinger_comp (Catlin.C84.formalTaylorSeries f z₀) Hhat Ψhat hH hΨ

/-- Basepoint-shifted composition for `c84:aux:W4-main-3` Step 9: for `r` smooth near `z₀` and
`ψ` holomorphic near `0` with `ψ 0 = z₀`, setting `g := fun w => cplx r (ψ w)` and
`Hhat := formalHolSeries (fun w => ψ w - z₀) 0`, we have
`formalPullback (cplx r) z₀ (formalComp Hhat Ψhat) = formalPullback g 0 Ψhat`. -/
theorem w4JetComposition_formalPullback_comp_basepoint {n : ℕ}
    {r : Cn n → ℝ} {z₀ : Cn n} {ψ : Cn n → Cn n}
    (hr : SmoothNear r z₀) (hψ : HolomorphicNear ψ 0) (hψ0 : ψ 0 = z₀)
    {Ψhat : Catlin.C84.FormalHolMap n}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    let Hhat : Catlin.C84.FormalHolMap n := formalHolSeries (fun w => ψ w - z₀) 0
    Catlin.C84.formalPullback (cplx r) z₀ (Catlin.C84.formalComp Hhat Ψhat) =
      Catlin.C84.formalPullback (fun w => cplx r (ψ w)) 0 Ψhat := by
  intro Hhat
  have hH0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Hhat k) = 0 := by
    intro k
    simp [Hhat, hψ0]
  rw [w4JetComposition_formalPullback_comp (cplx r) z₀ hH0 hΨ]
  have hser : Catlin.C84.formalTaylorSeries (fun w => cplx r (ψ w)) 0 =
      Catlin.C84.formalPullback (cplx r) z₀ Hhat := by
    have hr_cplx : SmoothNear (cplx r) (ψ 0) := by
      rw [hψ0]
      exact SmoothNear.cplx hr
    have hcomp := formalWirtingerSeries_comp_basepoint (f := cplx r) (G := ψ) (w₀ := 0) hr_cplx hψ
    simp only [zero_add, hψ0] at hcomp
    exact hcomp
  rw [← hser]
  rfl

/-- Linear part of `formalHolSeries G 0` equals `holJacMatrix G 0`. -/
theorem formalLinearPart_formalHolSeries {n : ℕ} (G : Cn n → Cn n) :
    Catlin.C84.formalLinearPart (formalHolSeries G 0) = holJacMatrix G 0 := by
  ext k j
  simp only [Catlin.C84.formalLinearPart, MvPowerSeries.coeff_apply, holJacMatrix_apply]
  dsimp only [formalHolSeries]
  have hfact : midxFact (fun i => (Finsupp.single j 1 : Fin n →₀ ℕ) i) = 1 := by
    change ∏ i : Fin n, ((Finsupp.single j 1 : Fin n →₀ ℕ) i).factorial = 1
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [Finsupp.single_eq_of_ne hij]
  have halpha : (fun i => (Finsupp.single j 1 : Fin n →₀ ℕ) i) = Pi.single j 1 := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Finsupp.single_eq_of_ne hij, Pi.single_eq_of_ne hij]
  rw [hfact, halpha, Nat.cast_one, div_one]
  change wirt (Pi.single j 1) 0 (fun w => G w k) 0 = dz j (fun z => G z k) 0
  have h1 : wirt (Pi.single j 1) 0 (fun w => G w k) 0 =
      (dz j) (wirt 0 0 (fun w => G w k)) 0 := by
    -- directly from wirt definition when β = 0 and α = Pi.single j 1
    have hdz0 : dz j (wirt 0 0 (fun w => G w k)) 0 = dz j (fun w => G w k) 0 := by
      simp [wirt_zero]
    rw [hdz0]
    clear hdz0
    change wirtDir (fun i => Cn.e i) (Pi.single j 1) 0 (fun w => G w k) 0 =
      dz j (fun w => G w k) 0
    unfold wirtDir
    have hbeta : (List.finRange n).foldr
        (fun i g => (dzbarDir (Cn.e i))^[(0 : Fin n → ℕ) i] g) (fun w => G w k) =
        fun w => G w k := by
      have hgen : ∀ l : _root_.List (Fin n),
          l.foldr (fun i g => (dzbarDir (Cn.e i))^[(0 : Fin n → ℕ) i] g) (fun w => G w k) =
            fun w => G w k := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => simp
      exact hgen (List.finRange n)
    rw [hbeta]
    have hfold : ∀ (l : _root_.List (Fin n)), l.Nodup →
        (∀ x, l.foldr (fun i g => (dzDir (Cn.e i))^[(Pi.single j (1 : ℕ) : Fin n → ℕ) i] g)
            (fun w => G w k) x =
          if j ∈ l then dz j (fun w => G w k) x else G x k) := by
      intro l hnd
      induction l with
      | nil => intro x; simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        intro x
        simp only [_root_.List.foldr_cons, List.mem_cons]
        by_cases hja : j = a
        · subst hja
          have hj_not : j ∉ l := hnd.1
          have hrest : l.foldr
              (fun i g => (dzDir (Cn.e i))^[(Pi.single j (1 : ℕ) : Fin n → ℕ) i] g)
              (fun w => G w k) = fun w => G w k := by
            funext y
            rw [ih hnd.2 y]
            simp [hj_not]
          rw [hrest]
          simp [dz]
        · have hpi : (Pi.single j (1 : ℕ) : Fin n → ℕ) a = 0 :=
            Pi.single_eq_of_ne (Ne.symm hja) 1
          rw [hpi, Function.iterate_zero, id_eq, ih hnd.2 x]
          simp [hja]
    simpa [List.mem_finRange] using hfold (List.finRange n) (List.nodup_finRange n) 0
  have h2 : dz j (wirt 0 0 (fun w => G w k)) 0 = dz j (fun w => G w k) 0 := by
    simp [wirt_zero]
  exact h1.trans h2

/-- Shifted version of `formalLinearPart_formalHolSeries` for `c84:aux:W4-main-3` Step 9:
subtracting a constant `z₀` does not change `formalLinearPart`, and invertibility of `fderiv ℂ ψ 0`
gives `IsUnit (formalLinearPart (formalHolSeries (fun w => ψ w - z₀) 0))`. -/
theorem formalLinearPart_formalHolSeries_sub_const {n : ℕ} (ψ : Cn n → Cn n) (z₀ : Cn n) :
    Catlin.C84.formalLinearPart (formalHolSeries (fun w => ψ w - z₀) 0) = holJacMatrix ψ 0 := by
  rw [formalLinearPart_formalHolSeries]
  ext k j
  simp only [holJacMatrix_apply]
  have hsub : (fun z : Cn n => (ψ z - z₀) k) = fun z => (-z₀ k) + ψ z k := by
    funext z; simp [sub_eq_neg_add]
  rw [hsub, dz, dzDir, fderiv_const_add]
  rfl

theorem isUnit_formalLinearPart_formalHolSeries_sub_const {n : ℕ} {ψ : Cn n → Cn n}
    (z₀ : Cn n) (hψ_diff : DifferentiableAt ℂ ψ 0)
    (hψ_bij : Function.Bijective (fderiv ℂ ψ 0)) :
    IsUnit (Catlin.C84.formalLinearPart (formalHolSeries (fun w => ψ w - z₀) 0)) := by
  rw [formalLinearPart_formalHolSeries_sub_const,
    ← bijective_fderiv_complex_iff_isUnit_holJacMatrix hψ_diff]
  exact hψ_bij

/-- Truncated polynomial coordinate chart `G(w) := z₀ + formalTruncMap N Ψhat w` for
`c84:aux:W4-main-4` Step 1: globally holomorphic, `G 0 = z₀`, invertible `fderiv ℂ G 0` when
`1 ≤ N` and `IsUnit (formalLinearPart Ψhat)`, and matching the degree-`≤ N` Taylor polynomial of
`formalPullback (cplx r) z₀ Ψhat`. -/
theorem w4JetComposition_formalTruncMap_comp {n : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {r : Cn n → ℝ} {z₀ : Cn n} (hr : SmoothNear r z₀)
    {Ψhat : Catlin.C84.FormalHolMap n}
    (hΨ0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hΨ_unit : IsUnit (Catlin.C84.formalLinearPart Ψhat)) :
    let G : Cn n → Cn n := fun w => z₀ + formalTruncMap N Ψhat w
    Differentiable ℂ G ∧
    G 0 = z₀ ∧
    Function.Bijective (fderiv ℂ G 0) ∧
    wirtTaylorPoly N (fun w => cplx r (G w)) 0 =
      (Catlin.C84.formalPullback (cplx r) z₀ Ψhat).truncTotal (N + 1) ∧
    (∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
      wirt α β (fun w => cplx r (G w)) 0 =
        (midxFact α : ℂ) * (midxFact β : ℂ) *
          Catlin.C84.formalBicoeff (Catlin.C84.formalPullback (cplx r) z₀ Ψhat) α β) := by
  intro G
  have hG_diff : Differentiable ℂ G :=
    (differentiable_const z₀).add (differentiable_formalTruncMap N Ψhat)
  have hG0 : G 0 = z₀ := by
    simp [G, formalTruncMap_zero N hΨ0]
  have hjac : holJacMatrix G 0 = Catlin.C84.formalLinearPart Ψhat := by
    ext k j
    have hfderiv_G : fderiv ℂ G 0 = fderiv ℂ (formalTruncMap N Ψhat) 0 := by
      have hhas : HasFDerivAt G (0 + fderiv ℂ (formalTruncMap N Ψhat) 0) 0 :=
        (hasFDerivAt_const z₀ (0 : Cn n)).add
          ((differentiable_formalTruncMap N Ψhat).differentiableAt (x := 0)).hasFDerivAt
      simpa using hhas.fderiv
    have hG_k : DifferentiableAt ℂ (fun z => G z k) 0 :=
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiableAt.comp 0 (hG_diff 0)
    have hcomp_k : HasFDerivAt (fun z : Cn n => G z k)
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).comp (fderiv ℂ G 0)) 0 :=
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).hasFDerivAt.comp 0 (hG_diff 0).hasFDerivAt
    rw [holJacMatrix_apply, dz_of_differentiableAt_complex hG_k, hcomp_k.fderiv]
    change (fderiv ℂ G 0 (Cn.e j)) k = _
    rw [hfderiv_G, fderiv_formalTruncMap_zero hN Ψhat k j]
    rfl
  have hbij : Function.Bijective (fderiv ℂ G 0) := by
    rw [bijective_fderiv_complex_iff_isUnit_holJacMatrix (hG_diff 0), hjac]
    exact hΨ_unit
  have htr := truncTotal_formalTruncMap_comp N (SmoothNear.cplx hr) hΨ0
  refine ⟨hG_diff, hG0, hbij, htr, ?_⟩
  intro α β hαβ
  have hc := congrArg (fun P => Poly.zcoeff P α β) htr
  have hdeg : (Poly.biIdx α β).degree < N + 1 := by
    rw [degree_biIdx]; omega
  change Poly.zcoeff (wirtTaylorPoly N (fun w => cplx r (G w)) 0) α β =
    ((Catlin.C84.formalPullback (cplx r) z₀ Ψhat).truncTotal (N + 1)).coeff (Poly.biIdx α β) at hc
  rw [zcoeff_wirtTaylorPoly, MvPowerSeries.coeff_truncTotal _ hdeg] at hc
  simp only [hαβ, ↓reduceIte] at hc
  have hfact_ne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (midxFact_pos α).ne')
      (by exact_mod_cast (midxFact_pos β).ne')
  change wirt α β (fun w => cplx r (G w)) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) =
    Catlin.C84.formalBicoeff (Catlin.C84.formalPullback (cplx r) z₀ Ψhat) α β at hc
  exact (div_eq_iff hfact_ne).mp hc |>.trans (mul_comm _ _)

/-- Vanishing-coefficient specialization of `w4JetComposition_formalTruncMap_comp` for
`c84:aux:W4-main-4` Step 1 (`m_n = ∞` case). -/
theorem w4JetComposition_formalTruncMap_wirt_eq_zero {n : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {μ : Fin n → ℝ} {r : Cn n → ℝ} {z₀ : Cn n} (hr : SmoothNear r z₀)
    {Ψhat : Catlin.C84.FormalHolMap n}
    (hΨ0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0)
    (hΨ_unit : IsUnit (Catlin.C84.formalLinearPart Ψhat))
    (hvan : ∀ α β : Fin n → ℕ, wt μ α β < 1 →
      Catlin.C84.formalBicoeff (Catlin.C84.formalPullback (cplx r) z₀ Ψhat) α β = 0)
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ N) (hwt : wt μ α β < 1) :
    wirt α β (fun w => cplx r (z₀ + formalTruncMap N Ψhat w)) 0 = 0 := by
  have hw := (w4JetComposition_formalTruncMap_comp hN hr hΨ0 hΨ_unit).2.2.2.2 α β hαβ
  rw [hw, hvan α β hwt, mul_zero]

end Catlin.Cited
