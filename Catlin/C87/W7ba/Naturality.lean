import Catlin.C87.W7ba.WeightedDefs
import Catlin.Cited.Pullback

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

private theorem evalListDdbar_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U) :
    ContDiffOn ℝ ∞ (C84.evalListDdbar f Ls) U := by
  induction Ls with
  | nil => exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · exact Catlin.Standard.Holomorphic.CVField.SmoothOn.ddbar_contDiffOn
          hU hf (hLs L (by simp)) (hLs M (by simp))
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [C84.evalListDdbar_cons_of_two_le f L hlen]
        exact (hLs L (by simp)).apply_contDiffOn hU
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

/-- [c87:aux:W7b-naturality] Naturality `(ℒ̃ ∂∂̄(f ∘ G)) = (ℒ ∂∂̄ f) ∘ G` of pure-type list evaluations under biholomorphisms `G`, and homogeneous scaling `ℒ̂ ∂∂̄ f̂ = κ^{(∑ w_j) - t} (ℒ ∂∂̄ f) ∘ Δ` under diagonal weighted dilations `Δ = δ_κ` (`κ > 0`). -/
theorem naturality {n : ℕ} :
    (∀ {V U : Set (Cn n)} {G : Cn n → Cn n},
      IsBiholomorphOn G V U →
      ∀ {f : Cn n → ℂ}, ContDiffOn ℝ ∞ f U →
      ∀ {Ls : _root_.List (CVField n)}, C84.IsPureFieldList U Ls →
      ∀ w ∈ V,
        C84.evalListDdbar (f ∘ G) (Ls.map (CVField.pullback G)) w =
          C84.evalListDdbar f Ls (G w)) ∧
    (∀ (μ : Fin n → ℝ) {κ : ℝ}, 0 < κ →
      ∀ (t : ℝ) {U : Set (Cn n)}, IsOpen U →
      ∀ {f : Cn n → ℂ}, ContDiffOn ℝ ∞ f U →
      ∀ {Ls : _root_.List (CVField n)}, C84.IsPureFieldList U Ls →
      ∀ (wt : Fin Ls.length → ℝ),
        let Δ : Cn n → Cn n := dilationWt μ κ
        let hatLs : _root_.List (CVField n) :=
          _root_.List.ofFn fun j : Fin Ls.length =>
            { hol := (Real.rpow κ (wt j) : ℂ) • (CVField.pullback Δ (Ls.get j)).hol
              bar := (Real.rpow κ (wt j) : ℂ) • (CVField.pullback Δ (Ls.get j)).bar }
        let hatf : Cn n → ℂ := fun w => (Real.rpow κ (-t) : ℂ) * f (Δ w)
        ∀ w : Cn n, Δ w ∈ U →
          C84.evalListDdbar hatf hatLs w =
            (Real.rpow κ ((∑ j : Fin Ls.length, wt j) - t) : ℂ) *
              C84.evalListDdbar f Ls (Δ w)) := by
  -- Step 1: Case `ℓ = 2`: `∂∂̄(f ∘ G)(G⁻¹_* X, G⁻¹_* Y) = ∂∂̄f(X, Y) ∘ G`.
  have step1 :
      ∀ {V U : Set (Cn n)} {G : Cn n → Cn n},
        IsBiholomorphOn G V U →
        ∀ {f : Cn n → ℂ}, ContDiffOn ℝ ∞ f U →
        ∀ (X Y : CVField n) {w : Cn n}, w ∈ V →
          CVField.ddbar (f ∘ G) (CVField.pullback G X) (CVField.pullback G Y) w =
            CVField.ddbar f X Y (G w) := by
    intro V U G hBi f hf X Y w hw
    exact Catlin.Cited.pullback_ddbar hBi X Y (hf.of_le (by simp)) hw
  -- Step 2: Case `ℓ ≥ 3` (by induction from Step 1): `(ℒ̃ ∂∂̄(f ∘ G)) = (ℒ ∂∂̄ f) ∘ G`.
  have step2 :
      ∀ {V U : Set (Cn n)} {G : Cn n → Cn n},
        IsBiholomorphOn G V U →
        ∀ {f : Cn n → ℂ}, ContDiffOn ℝ ∞ f U →
        ∀ {Ls : _root_.List (CVField n)}, C84.IsPureFieldList U Ls →
        ∀ w ∈ V,
          C84.evalListDdbar (f ∘ G) (Ls.map (CVField.pullback G)) w =
            C84.evalListDdbar f Ls (G w) := by
    intro V U G hBi f hf Ls hLs
    have hSmooth : ∀ L ∈ Ls, L.SmoothOn U := fun L hL => (hLs.2 L hL).1
    clear hLs
    induction Ls with
    | nil => intro w _; rfl
    | cons L rest ih =>
      intro w hw
      rcases rest with _ | ⟨M, tail⟩
      · rfl
      · rcases tail with _ | ⟨N, tail'⟩
        · simp only [_root_.List.map_cons, _root_.List.map_nil, C84.evalListDdbar_pair]
          exact step1 hBi hf L M hw
        · have hlen : 2 ≤ (M :: N :: tail').length := by simp
          have hlen_map : 2 ≤ ((M :: N :: tail').map (CVField.pullback G)).length := by simp
          change C84.evalListDdbar (f ∘ G)
              (CVField.pullback G L :: (M :: N :: tail').map (CVField.pullback G)) w =
            C84.evalListDdbar f (L :: M :: N :: tail') (G w)
          rw [C84.evalListDdbar_cons_of_two_le (f ∘ G) (CVField.pullback G L) hlen_map,
            C84.evalListDdbar_cons_of_two_le f L hlen]
          have hrest : ∀ K ∈ (M :: N :: tail'), K.SmoothOn U :=
            fun K hK => hSmooth K (_root_.List.mem_cons_of_mem L hK)
          have hev : C84.evalListDdbar (f ∘ G) ((M :: N :: tail').map (CVField.pullback G)) =ᶠ[nhds w]
              (C84.evalListDdbar f (M :: N :: tail') ∘ G) := by
            filter_upwards [hBi.isOpen_source.mem_nhds hw] with y hy
            exact ih hrest y hy
          rw [CVField.apply_congr_of_eventuallyEq _ hev]
          have htail_smooth : ContDiffOn ℝ ∞ (C84.evalListDdbar f (M :: N :: tail')) U :=
            evalListDdbar_contDiffOn hBi.isOpen_target hf hrest
          exact Catlin.Cited.pullback_apply hBi L (htail_smooth.of_le (by simp)) hw
  -- Step 3: Dilation statement: apply Steps 1–2 with `G = Δ` and pull out `κ^{w_j}` and `κ^{-t}`.
  have step3 :
      ∀ (μ : Fin n → ℝ) {κ : ℝ}, 0 < κ →
        ∀ (t : ℝ) {U : Set (Cn n)}, IsOpen U →
        ∀ {f : Cn n → ℂ}, ContDiffOn ℝ ∞ f U →
        ∀ {Ls : _root_.List (CVField n)}, C84.IsPureFieldList U Ls →
        ∀ (wt : Fin Ls.length → ℝ),
          let Δ : Cn n → Cn n := dilationWt μ κ
          let hatLs : _root_.List (CVField n) :=
            _root_.List.ofFn fun j : Fin Ls.length =>
              { hol := (Real.rpow κ (wt j) : ℂ) • (CVField.pullback Δ (Ls.get j)).hol
                bar := (Real.rpow κ (wt j) : ℂ) • (CVField.pullback Δ (Ls.get j)).bar }
          let hatf : Cn n → ℂ := fun w => (Real.rpow κ (-t) : ℂ) * f (Δ w)
          ∀ w : Cn n, Δ w ∈ U →
            C84.evalListDdbar hatf hatLs w =
              (Real.rpow κ ((∑ j : Fin Ls.length, wt j) - t) : ℂ) *
                C84.evalListDdbar f Ls (Δ w) := by
    intro μ κ hκ t U hU f hf Ls hLs wt Δ hatLs hatf w hw
    let c : Fin n → ℝ := fun k => Real.rpow κ (μ k)
    have hc : ∀ k : Fin n, 0 < c k := fun k => Real.rpow_pos_of_pos hκ (μ k)
    have hΔ : ∀ z k, Δ z k = (c k : ℂ) * z k := fun _ _ => rfl
    have hΔ_bi : IsBiholomorphOn Δ (Δ ⁻¹' U) U :=
      (Catlin.Cited.pullback_of_eq_diagReal_biholomorph_preimage hU hc hΔ).2
    let Ls' : _root_.List (CVField n) := Ls.map (CVField.pullback Δ)
    let a : Fin Ls'.length → ℝ := fun j =>
      Real.rpow κ (wt ⟨j.val, by simpa [Ls'] using j.isLt⟩)
    have hhat :
        hatLs =
          _root_.List.ofFn fun j : Fin Ls'.length =>
            { hol := (a j : ℂ) • (Ls'.get j).hol
              bar := (a j : ℂ) • (Ls'.get j).bar } := by
      refine _root_.List.ext_get ?_ ?_
      · simp [hatLs, Ls']
      · intro i hi1 hi2
        simp [hatLs, Ls', a]
    have hmult :
        C84.evalListDdbar hatf hatLs w =
          ((Real.rpow κ (-t) : ℂ) * ∏ j : Fin Ls'.length, (a j : ℂ)) *
            C84.evalListDdbar (f ∘ Δ) Ls' w := by
      rw [hhat]
      exact Catlin.Cited.pullback_evalList_ddbar_realSmul C84.evalListDdbar
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (Real.rpow κ (-t)) (f ∘ Δ) Ls' a w
    have hprod_eq :
        (∏ j : Fin Ls'.length, (a j : ℂ)) =
          ((∏ j : Fin Ls.length, Real.rpow κ (wt j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Fintype.prod_equiv (finCongr (by simp [Ls'])) _ _ fun j => ?_
      rfl
    have hradd : ∀ x y : ℝ, Real.rpow κ x * Real.rpow κ y = Real.rpow κ (x + y) :=
      fun x y => (Real.rpow_add hκ x y).symm
    have hrpow_prod :
        (∏ j : Fin Ls.length, Real.rpow κ (wt j)) =
          Real.rpow κ (∑ j : Fin Ls.length, wt j) := by
      have hfinset : ∀ (s : Finset (Fin Ls.length)),
          (∏ j ∈ s, Real.rpow κ (wt j)) = Real.rpow κ (∑ j ∈ s, wt j) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, hradd]
      exact hfinset Finset.univ
    have hrpow :
        (Real.rpow κ (-t) : ℂ) * ∏ j : Fin Ls'.length, (a j : ℂ) =
          (Real.rpow κ ((∑ j : Fin Ls.length, wt j) - t) : ℂ) := by
      rw [hprod_eq, hrpow_prod, ← Complex.ofReal_mul, hradd]
      congr 1
      rw [neg_add_eq_sub]
    have hpull : C84.evalListDdbar (f ∘ Δ) Ls' w = C84.evalListDdbar f Ls (Δ w) :=
      step2 hΔ_bi hf hLs w hw
    rw [hmult, hrpow, hpull]
  exact ⟨step2, step3⟩

end Catlin.C87.W7b
