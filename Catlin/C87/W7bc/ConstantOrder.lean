import Catlin.C87.W7ba.InterfaceW7a
import Catlin.C87.W7bc.Tower

/-!
# Catlin.C87.W7bc.ConstantOrder

The 8-stage non-circular order of choice of all constants in Catlin 1987, §§7–8
(Chapter `W7bc`, blueprint convention `c87:aux:W7b-order`, Convention 32.18, incorporating
the non-circular constant stratification), breaking the `r₀ ↔ V` dependency loop while stratifying
mathematical soundness cleanly across Stages 3 → 4 → 6 → 7 → 8:

* **Componentwise package supremum** (`boundDatumSup`, `ConstPackage.sup`, `ConstPackage.finSup`,
  `ConstPackage.listSup`): upward-closed finite maxima of `ConstPackage`s (Stage 4).
* **Stages 1–2**: `S : standing n` (`n, q, Ω, U₀, r, z₀, D_q(z₀) < ∞`, `T₀, T, d, N_Γ`, and radii
  `R_g, S_g`).
* **Stage 3 (`Stage3Data S`)**: bounded Wirtinger norms of `r` and `dr ≠ 0` on `Ū₀`, ball
  `U₁ = B(z₀, rad_U₁) ⋐ U₀` with uniform lower bound `c_dz1 ≤ |∂_{z_1} r|` on `Ū₁`, initial
  pure-jet shear polynomial `initShearPoly` of degree `≤ T` (`h_initShear_deg`), and base dilation
  `r₀ ∈ (0, 1]` (independent of `V`) mapping `ψ₁(z₀'; P̄_2) ⊆ U₀` for every `z₀' ∈ Ū₁ ∩ bΩ`.
* **Pre-tracked systems (`PreTrackedNoIvX`)**: all clauses of `Tracked` except `(iv)` and `(x)`,
  allowing Stage-4 step operators (`initial`, `renormalize`, `thm73`) to be specified independently
  of Stage-6 `(V, c_{3.4})` and Stage-7 thresholds (`SatisfiesIv`, `SatisfiesX`, `toTracked`).
* **Stages 4–5 (`Stage4Ops`, `Stage4Sound`)**: step operators `(K₁, F_{7.3}, F_ren, κ, C_E, C_ren,
  η_ren, C_lift, C_comp)`, deterministic definitions of `K_μ`, `K^*(g)`, `mathfrak_K` (`frakK`,
  with `0 ≤ j < d` so both `K ≤ K^*` and `F_{7.3}(K) ≤ K^*` hold for all
  `K ∈ frakK`), `KStarAll`, `κ_*`, `C_E^*`, `C_ren(g)`, `η_ren(g)`, `C_lift(g)`, `C_tow(g)`,
  Stage-5 normalization class `(C_cl, c_0^*)`, and pre-Stage-6 operator soundness `Stage4Sound`.
* **Stage 6 (`ConstantOrderUpToStage6 S`)**: packages Stages 1–5 (`Stage3Data`, `Stage4Ops`,
  `Stage4Sound`) together with `V' ∋ z₀` and `c_{3.4} > 0` from Theorem 3.4
  (`c87:aux:W6-thm34-uniform`) at `(C_cl, c_0^*)`, setting `V := V' ∩ U₁`, with constructor
  `ConstantOrderUpToStage6.ofInterfaceW7a` and one-step extension API `exists_thm73_step`.
* **Stages 7–8 (`Stage7Thresholds`, `Stage7Sound`, `Catlin.C87.W7b.constantOrder`)**: extends
  `ConstantOrderUpToStage6 S` with Stage-7 thresholds, `Stage7Sound`, and `δ₀^* ∈ (0, 1)`,
  constructive builder `ConstantOrderUpToStage6.toConstantOrder`, monotonic transfer to every
  `δ₀ ∈ (0, δ₀^*]`, `TowerAt`, and full kernel-proved Stage-8 conclusion `stage8Concl :
  ord.Stage8Concl` (`initial`, `freshLink`, `thm74`, `retainedLink`, `thm81`, `thm82`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Componentwise finite suprema on `BoundDatum` and `ConstPackage` (Stage 4) -/

/-- Componentwise dominating join of two `BoundDatum` records (`max` on upper constants, `min` on
lower constants). -/
noncomputable def boundDatumSup (B₁ B₂ : BoundDatum) : BoundDatum where
  C := fun m => max (B₁.C m) (B₂.C m)
  C_pos := fun m => lt_of_lt_of_le (B₁.C_pos m) (le_max_left _ _)
  C_iii := max B₁.C_iii B₂.C_iii
  c_iii := min B₁.c_iii B₂.c_iii
  C_ord := max B₁.C_ord B₂.C_ord
  C_x := max B₁.C_x B₂.C_x
  c_viii := min B₁.c_viii B₂.c_viii
  C_viii := max B₁.C_viii B₂.C_viii
  c_xi := min B₁.c_xi B₂.c_xi
  C_xi := max B₁.C_xi B₂.C_xi
  one_le_C_iii := B₁.one_le_C_iii.trans (le_max_left _ _)
  c_iii_pos := lt_min B₁.c_iii_pos B₂.c_iii_pos
  c_iii_le_one := (min_le_left _ _).trans B₁.c_iii_le_one
  one_le_C_ord := B₁.one_le_C_ord.trans (le_max_left _ _)
  one_le_C_x := B₁.one_le_C_x.trans (le_max_left _ _)
  c_viii_pos := lt_min B₁.c_viii_pos B₂.c_viii_pos
  c_viii_le_one := (min_le_left _ _).trans B₁.c_viii_le_one
  one_le_C_viii := B₁.one_le_C_viii.trans (le_max_left _ _)
  c_xi_pos := lt_min B₁.c_xi_pos B₂.c_xi_pos
  c_xi_le_one := (min_le_left _ _).trans B₁.c_xi_le_one
  one_le_C_xi := B₁.one_le_C_xi.trans (le_max_left _ _)

theorem dominates_boundDatumSup_left (B₁ B₂ : BoundDatum) :
    B₁.Dominates (boundDatumSup B₁ B₂) :=
  ⟨fun _ => le_max_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _, le_max_left _ _,
    min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩

theorem dominates_boundDatumSup_right (B₁ B₂ : BoundDatum) :
    B₂.Dominates (boundDatumSup B₁ B₂) :=
  ⟨fun _ => le_max_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _, le_max_right _ _,
    min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩

theorem boundDatumSup_dominates {B₁ B₂ Q : BoundDatum}
    (h₁ : B₁.Dominates Q) (h₂ : B₂.Dominates Q) :
    (boundDatumSup B₁ B₂).Dominates Q :=
  ⟨fun m => max_le (h₁.C_le m) (h₂.C_le m),
    max_le h₁.C_iii_le h₂.C_iii_le,
    le_min h₁.c_iii_ge h₂.c_iii_ge,
    max_le h₁.C_ord_le h₂.C_ord_le,
    max_le h₁.C_x_le h₂.C_x_le,
    le_min h₁.c_viii_ge h₂.c_viii_ge,
    max_le h₁.C_viii_le h₂.C_viii_le,
    le_min h₁.c_xi_ge h₂.c_xi_ge,
    max_le h₁.C_xi_le h₂.C_xi_le⟩

namespace ConstPackage

/-- Componentwise dominating join `max(P₁, P₂)` of two `ConstPackage`s (Stage 4 upward closure). -/
noncomputable def sup (P₁ P₂ : ConstPackage) : ConstPackage where
  B := boundDatumSup P₁.B P₂.B
  hCx := by
    change max P₁.B.C_x P₂.B.C_x = 1
    rw [P₁.hCx, P₂.hCx, max_self]
  c_Pi := min P₁.c_Pi P₂.c_Pi
  c_Pi_pos := lt_min P₁.c_Pi_pos P₂.c_Pi_pos
  c_Pi_le_one := (min_le_left _ _).trans P₁.c_Pi_le_one
  c_piv := min P₁.c_piv P₂.c_piv
  c_piv_pos := lt_min P₁.c_piv_pos P₂.c_piv_pos

theorem dominates_sup_left (P₁ P₂ : ConstPackage) : P₁.Dominates (P₁.sup P₂) :=
  ⟨dominates_boundDatumSup_left P₁.B P₂.B, min_le_left _ _, min_le_left _ _⟩

theorem dominates_sup_right (P₁ P₂ : ConstPackage) : P₂.Dominates (P₁.sup P₂) :=
  ⟨dominates_boundDatumSup_right P₁.B P₂.B, min_le_right _ _, min_le_right _ _⟩

theorem sup_dominates {P₁ P₂ Q : ConstPackage} (h₁ : P₁.Dominates Q) (h₂ : P₂.Dominates Q) :
    (P₁.sup P₂).Dominates Q :=
  ⟨boundDatumSup_dominates h₁.B_dom h₂.B_dom,
    le_min h₁.c_Pi_ge h₂.c_Pi_ge,
    le_min h₁.c_piv_ge h₂.c_piv_ge⟩

@[simp] theorem sup_CSharp (P₁ P₂ : ConstPackage) :
    (P₁.sup P₂).CSharp = max P₁.CSharp P₂.CSharp := by
  change max (max P₁.B.C_iii P₂.B.C_iii) (max P₁.B.C_ord P₂.B.C_ord) =
    max (max P₁.B.C_iii P₁.B.C_ord) (max P₂.B.C_iii P₂.B.C_ord)
  exact max_max_max_comm _ _ _ _

@[simp] theorem sup_c_iii (P₁ P₂ : ConstPackage) :
    (P₁.sup P₂).B.c_iii = min P₁.B.c_iii P₂.B.c_iii := rfl

@[simp] theorem sup_c_Pi (P₁ P₂ : ConstPackage) :
    (P₁.sup P₂).c_Pi = min P₁.c_Pi P₂.c_Pi := rfl

@[simp] theorem sup_c_piv (P₁ P₂ : ConstPackage) :
    (P₁.sup P₂).c_piv = min P₁.c_piv P₂.c_piv := rfl

/-- Componentwise maximum over a non-empty `Fin`-indexed tuple `Fin (m + 1) → ConstPackage`. -/
noncomputable def finSup : ∀ {m : ℕ}, (Fin (m + 1) → ConstPackage) → ConstPackage
  | 0, f => f 0
  | _ + 1, f => (f 0).sup (finSup fun i => f i.succ)

theorem dominates_finSup : ∀ {m : ℕ} (f : Fin (m + 1) → ConstPackage) (i : Fin (m + 1)),
    (f i).Dominates (finSup f)
  | 0, f, i => by
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      exact Dominates.refl (f 0)
  | _ + 1, f, i => by
      refine Fin.cases ?_ ?_ i
      · exact dominates_sup_left _ _
      · intro j
        exact (dominates_finSup (fun k => f k.succ) j).trans (dominates_sup_right _ _)

theorem finSup_dominates : ∀ {m : ℕ} (f : Fin (m + 1) → ConstPackage) {Q : ConstPackage},
    (∀ i : Fin (m + 1), (f i).Dominates Q) → (finSup f).Dominates Q
  | 0, _, _, h => h 0
  | _ + 1, f, _, h =>
      sup_dominates (h 0) (finSup_dominates (fun k => f k.succ) fun j => h j.succ)

/-- Componentwise maximum over a `List ConstPackage` with default base package `P₀`. -/
noncomputable def listSup (P₀ : ConstPackage) (l : _root_.List ConstPackage) : ConstPackage :=
  l.foldr ConstPackage.sup P₀

theorem dominates_listSup_base (P₀ : ConstPackage) (l : _root_.List ConstPackage) :
    P₀.Dominates (listSup P₀ l) := by
  induction l with
  | nil => exact Dominates.refl P₀
  | cons P tail ih => exact ih.trans (dominates_sup_right P _)

theorem dominates_listSup_of_mem (P₀ : ConstPackage) {l : _root_.List ConstPackage}
    {P : ConstPackage} (hP : P ∈ l) :
    P.Dominates (listSup P₀ l) := by
  induction l with
  | nil => simp at hP
  | cons a tail ih =>
    rcases _root_.List.mem_cons.mp hP with rfl | hmem
    · exact dominates_sup_left P _
    · exact (ih hmem).trans (dominates_sup_right a _)

end ConstPackage

private theorem foldr_min_pos {l : _root_.List ℝ} {init : ℝ} (hinit : 0 < init)
    (hl : ∀ x ∈ l, 0 < x) : 0 < l.foldr min init := by
  induction l with
  | nil => exact hinit
  | cons a tail ih =>
    exact lt_min (hl a (by simp))
      (ih fun x hx => hl x (by simp [hx]))

private theorem foldr_min_le_init (l : _root_.List ℝ) (init : ℝ) :
    l.foldr min init ≤ init := by
  induction l with
  | nil => exact le_rfl
  | cons a tail ih => exact (min_le_right a _).trans ih

private theorem foldr_min_le_of_mem {l : _root_.List ℝ} (init : ℝ) {x : ℝ} (hx : x ∈ l) :
    l.foldr min init ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a tail ih =>
    rcases _root_.List.mem_cons.mp hx with rfl | hmem
    · exact min_le_left x _
    · exact (min_le_right a _).trans (ih hmem)

private theorem init_le_foldr_max (l : _root_.List ℝ) (init : ℝ) :
    init ≤ l.foldr max init := by
  induction l with
  | nil => exact le_rfl
  | cons a tail ih => exact ih.trans (le_max_right a _)

private theorem le_foldr_max_of_mem {l : _root_.List ℝ} (init : ℝ) {x : ℝ} (hx : x ∈ l) :
    x ≤ l.foldr max init := by
  induction l with
  | nil => simp at hx
  | cons a tail ih =>
    rcases _root_.List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left x _
    · exact (ih hmem).trans (le_max_right a _)

/-! ### 2. Stage 3: Chart, nonvanishing `∂_{z_1} r`, degree-`≤ T` shear, and base dilation `r₀` -/

/-- Stage 3 data of Convention 32.18 over Stage 1–2 standing data `S : standing n`:
`dr ≠ 0` and finite `C^m` Wirtinger norms of `r` on `Ū₀`, an open ball `U₁ = B(z₀, rad_U₁) ⋐ U₀`
with `inf_{Ū₁} |∂_{z_1} r| ≥ c_dz1 > 0`, pure-jet shear polynomials `initShearPoly z₀'` of
degree `≤ T` (`h_initShear_deg`), and base dilation `r₀ ∈ (0, 1]` (independent of `V`) such that
`ψ₁(z₀'; P̄_2) ⊆ U₀` for every `z₀' ∈ Ū₁ ∩ bΩ` (`c87:aux:W7b-initial`). -/
structure Stage3Data {n : ℕ} (S : standing n) where
  /-- Nonvanishing differential `dr ≠ 0` on `Ū₀`. -/
  dr_ne_closure : ∀ z ∈ closure S.U₀, fderiv ℝ S.r z ≠ 0
  /-- Finite Wirtinger `C^m(Ū₀)` bounds `‖r‖_{C^m(Ū₀)}` for all `m ∈ ℕ`. -/
  r_norm : ℕ → ℝ
  /-- `0 ≤ r_norm m` for every `m`. -/
  hr_norm_nonneg : ∀ m : ℕ, 0 ≤ r_norm m
  /-- Pointwise Wirtinger derivative bound on `Ū₀` up to order `m`. -/
  hr_norm_bound : ∀ (m : ℕ) (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ m →
    ∀ z ∈ closure S.U₀, ‖wirt α β (cplx S.r) z‖ ≤ r_norm m
  /-- Radius `rad_U₁ > 0` of the concentric ball `U₁ := B(z₀, rad_U₁) ⋐ U₀`. -/
  rad_U₁ : ℝ
  /-- `0 < rad_U₁`. -/
  hrad_U₁_pos : 0 < rad_U₁
  /-- Compact inclusion `B̄(z₀, rad_U₁) ⊆ U₀` (`U₁ ⋐ U₀`). -/
  closedBall_U₁_sub : Metric.closedBall S.z₀ rad_U₁ ⊆ S.U₀
  /-- Uniform lower bound `c_dz1 > 0` on `|∂_{z_1} r|` across `Ū₁`. -/
  c_dz1 : ℝ
  /-- `0 < c_dz1`. -/
  hc_dz1_pos : 0 < c_dz1
  /-- `c_dz1 ≤ ‖∂_{z_1} r(z)‖` for every `z ∈ B̄(z₀, rad_U₁)`. -/
  h_dz1_ge : ∀ z ∈ Metric.closedBall S.z₀ rad_U₁,
    c_dz1 ≤ ‖dz ⟨0, S.n_pos⟩ (cplx S.r) z‖
  /-- Pure-jet normalizing polynomial `h_T` (`c87:aux:W7b-formal-inverse`, `c87:aux:W7b-N1`) at each
  boundary point `z₀' ∈ Ū₁ ∩ bΩ`. -/
  initShearPoly : Cn n → Cn n → ℂ
  /-- `initShearPoly z₀'` is a holomorphic polynomial function for `z₀' ∈ Ū₁ ∩ bΩ`. -/
  h_initShear_poly : ∀ z₀' ∈ Metric.closedBall S.z₀ rad_U₁ ∩ frontier S.Ω,
    IsHolPolyFn (initShearPoly z₀')
  /-- `initShearPoly z₀' 0 = 0` for `z₀' ∈ Ū₁ ∩ bΩ`. -/
  h_initShear_zero : ∀ z₀' ∈ Metric.closedBall S.z₀ rad_U₁ ∩ frontier S.Ω,
    initShearPoly z₀' 0 = 0
  /-- `initShearPoly z₀'` depends only on `(u_2, …, u_n)` (`DependsOnTailFrom 1`). -/
  h_initShear_tail : ∀ z₀' ∈ Metric.closedBall S.z₀ rad_U₁ ∩ frontier S.Ω,
    DependsOnTailFrom ⟨1, S.two_le_n⟩ (initShearPoly z₀')
  /-- `initShearPoly z₀'` has degree `≤ T` (`∂_u^ν (initShearPoly z₀') = 0` for `|ν| > T`,
  matching `thm73Setting.hchiShear_deg` and uniquely pinning `initShearPoly z₀'` to the formal
  inverse jet `h_T` on `Ū₁ ∩ bΩ`). -/
  h_initShear_deg : ∀ z₀' ∈ Metric.closedBall S.z₀ rad_U₁ ∩ frontier S.Ω,
    ∀ ν : Fin n → ℕ, S.T < midxAbs ν → wirt ν 0 (initShearPoly z₀') = 0
  /-- Pure-jet vanishing `(PJ_1)` of order `T` at `0` for `r(z₀' + χ_{z₀'}(u))`. -/
  h_initShear_pj : ∀ z₀' ∈ Metric.closedBall S.z₀ rad_U₁ ∩ frontier S.Ω,
    SatisfiesPJ S.T ⟨0, S.n_pos⟩
      (fun u => S.r (z₀' + coordShear ⟨0, S.n_pos⟩
        (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹ (initShearPoly z₀') u))
  /-- Base dilation `r₀ ∈ (0, 1]` (independent of `V`). -/
  r₀ : ℝ
  /-- `r₀ ∈ (0, 1]`. -/
  hr₀_mem : r₀ ∈ Set.Ioc (0 : ℝ) 1
  /-- Closed-polydisc chart inclusion `ψ₁(z₀'; P̄_2) ⊆ U₀` for every `z₀' ∈ Ū₁ ∩ bΩ`. -/
  h_initChart_mapsTo : ∀ z₀' ∈ Metric.closedBall S.z₀ rad_U₁ ∩ frontier S.Ω,
    Set.MapsTo
      (fun ζ : Cn n => z₀' + coordShear ⟨0, S.n_pos⟩
        (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹ (initShearPoly z₀') ((r₀ : ℂ) • ζ))
      (closedPolydiscR n 2) S.U₀

namespace Stage3Data

variable {n : ℕ} {S : standing n}

/-- Open ball `U₁ := B(z₀, rad_U₁)` of Stage 3. -/
def U₁ (st3 : Stage3Data S) : Set (Cn n) :=
  Metric.ball S.z₀ st3.rad_U₁

theorem isOpen_U₁ (st3 : Stage3Data S) : IsOpen st3.U₁ :=
  Metric.isOpen_ball

theorem z₀_mem_U₁ (st3 : Stage3Data S) : S.z₀ ∈ st3.U₁ :=
  Metric.mem_ball_self st3.hrad_U₁_pos

theorem U₁_subset_closedBall (st3 : Stage3Data S) :
    st3.U₁ ⊆ Metric.closedBall S.z₀ st3.rad_U₁ :=
  Metric.ball_subset_closedBall

theorem closure_U₁_subset_U₀ (st3 : Stage3Data S) :
    closure st3.U₁ ⊆ S.U₀ :=
  (closure_minimal st3.U₁_subset_closedBall Metric.isClosed_closedBall).trans st3.closedBall_U₁_sub

theorem U₁_subset_U₀ (st3 : Stage3Data S) : st3.U₁ ⊆ S.U₀ :=
  subset_closure.trans st3.closure_U₁_subset_U₀

theorem r₀_pos (st3 : Stage3Data S) : 0 < st3.r₀ := st3.hr₀_mem.1

theorem r₀_le_one (st3 : Stage3Data S) : st3.r₀ ≤ 1 := st3.hr₀_mem.2

theorem dz1_ne_zero (st3 : Stage3Data S) {z : Cn n}
    (hz : z ∈ Metric.closedBall S.z₀ st3.rad_U₁) :
    dz ⟨0, S.n_pos⟩ (cplx S.r) z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le st3.hc_dz1_pos (st3.h_dz1_ge z hz))

theorem wirt_initShearPoly_eq_zero (st3 : Stage3Data S) {z₀' : Cn n}
    (hz : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω)
    {ν : Fin n → ℕ} (hν : S.T < midxAbs ν) (u : Cn n) :
    wirt ν 0 (st3.initShearPoly z₀') u = 0 :=
  congrFun (st3.h_initShear_deg z₀' hz ν hν) u

/-- Initial coordinate map `ψ₁(z₀'; ζ) = z₀' + (a⁻¹ r₀ ζ_1 + h_T(r₀ ζ'), r₀ ζ')` of
`c87:aux:W7b-initial`. -/
noncomputable def ψ₁ (st3 : Stage3Data S) (z₀' : Cn n) (ζ : Cn n) : Cn n :=
  z₀' + coordShear ⟨0, S.n_pos⟩
    (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹ (st3.initShearPoly z₀') ((st3.r₀ : ℂ) • ζ)

/-- Explicit polynomial inverse `ψ₁⁻¹(z₀'; z)` of `st3.ψ₁ z₀'`. -/
noncomputable def ψ₁Inv (st3 : Stage3Data S) (z₀' : Cn n) (z : Cn n) : Cn n :=
  ((st3.r₀ : ℂ)⁻¹) • coordShearInv ⟨0, S.n_pos⟩
    (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹ (st3.initShearPoly z₀') (z - z₀')

@[simp] theorem ψ₁_zero (st3 : Stage3Data S) {z₀' : Cn n}
    (hz : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω) :
    st3.ψ₁ z₀' 0 = z₀' := by
  unfold ψ₁
  have h0 : ((st3.r₀ : ℂ) • (0 : Cn n)) = 0 := smul_zero _
  rw [h0]
  have hsh : coordShear ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹
      (st3.initShearPoly z₀') 0 = 0 := by
    apply Cn.ext; intro j
    simp [coordShear, st3.h_initShear_zero z₀' hz]
  rw [hsh, add_zero]

theorem ψ₁_mapsTo (st3 : Stage3Data S) {z₀' : Cn n}
    (hz : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω) :
    Set.MapsTo (st3.ψ₁ z₀') (closedPolydiscR n 2) S.U₀ :=
  st3.h_initChart_mapsTo z₀' hz

theorem leftInverse_ψ₁Inv (st3 : Stage3Data S) {z₀' : Cn n}
    (hz : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω) :
    Function.LeftInverse (st3.ψ₁Inv z₀') (st3.ψ₁ z₀') := by
  intro ζ
  have ha : (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹ ≠ 0 :=
    inv_ne_zero (st3.dz1_ne_zero hz.1)
  have htail : ∀ z w : Cn n, (∀ i : Fin n, ⟨0, S.n_pos⟩ < i → z i = w i) →
      st3.initShearPoly z₀' z = st3.initShearPoly z₀' w :=
    fun z w hzw => st3.h_initShear_tail z₀' hz z w fun i hi => hzw i (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)
  have hr₀_ne : (st3.r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr st3.r₀_pos.ne'
  unfold ψ₁Inv ψ₁
  rw [add_sub_cancel_left, coordShear_leftInv ⟨0, S.n_pos⟩ ha htail, inv_smul_smul₀ hr₀_ne]

theorem rightInverse_ψ₁Inv (st3 : Stage3Data S) {z₀' : Cn n}
    (hz : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω) :
    Function.RightInverse (st3.ψ₁Inv z₀') (st3.ψ₁ z₀') := by
  intro z
  have ha : (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹ ≠ 0 :=
    inv_ne_zero (st3.dz1_ne_zero hz.1)
  have htail : ∀ u w : Cn n, (∀ i : Fin n, ⟨0, S.n_pos⟩ < i → u i = w i) →
      st3.initShearPoly z₀' u = st3.initShearPoly z₀' w :=
    fun u w hzw => st3.h_initShear_tail z₀' hz u w fun i hi => hzw i (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)
  have hr₀_ne : (st3.r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr st3.r₀_pos.ne'
  unfold ψ₁ ψ₁Inv
  rw [smul_inv_smul₀ hr₀_ne, coordShear_rightInv ⟨0, S.n_pos⟩ ha htail, add_sub_cancel]

/-- For every `z₀' ∈ Ū₁ ∩ bΩ`, `st3.ψ₁ z₀'` is a polynomial automorphism of `ℂⁿ`. -/
theorem isPolyAutomorphism_ψ₁ (st3 : Stage3Data S) {z₀' : Cn n}
    (hz : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω) :
    IsPolyAutomorphism (st3.ψ₁ z₀') := by
  have htr : IsPolyAutomorphism (fun u : Cn n => z₀' + u) := by
    have heq : (fun u : Cn n => z₀' + u) = fun u => u + z₀' := funext fun u => add_comm z₀' u
    rw [heq]
    exact IsPolyAutomorphism.add_const z₀'
  have ha : (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹ ≠ 0 :=
    inv_ne_zero (st3.dz1_ne_zero hz.1)
  have htail : ∀ u w : Cn n, (∀ i : Fin n, ⟨0, S.n_pos⟩ < i → u i = w i) →
      st3.initShearPoly z₀' u = st3.initShearPoly z₀' w :=
    fun u w hzw => st3.h_initShear_tail z₀' hz u w fun i hi => hzw i (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)
  have hsh := (AdmissibleMap.coordShear ⟨0, S.n_pos⟩ ha (st3.h_initShear_poly z₀' hz)
    (st3.h_initShear_zero z₀' hz) htail).1.isPolyAutomorphism
  have hr₀_ne : (st3.r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr st3.r₀_pos.ne'
  have hdil : IsPolyAutomorphism (fun ζ : Cn n => (st3.r₀ : ℂ) • ζ) := by
    have heq : (fun ζ : Cn n => (st3.r₀ : ℂ) • ζ) =
        fun ζ => Cn.mk fun j => (st3.r₀ : ℂ) * ζ j := by
      funext ζ; apply Cn.ext; intro j; simp
    rw [heq]
    exact IsPolyAutomorphism.diag fun _ => hr₀_ne
  exact htr.comp (hsh.comp hdil)

/-- For every `z₀' ∈ Ū₁ ∩ bΩ`, `st3.ψ₁Inv z₀'` is a holomorphic polynomial map. -/
theorem isHolPolyMap_ψ₁Inv (st3 : Stage3Data S) {z₀' : Cn n}
    (hz : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω) :
    IsHolPolyMap (st3.ψ₁Inv z₀') := by
  obtain ⟨_, GInv, hGInv_poly, _, hR⟩ := st3.isPolyAutomorphism_ψ₁ hz
  have heq : st3.ψ₁Inv z₀' = GInv := by
    funext z
    calc st3.ψ₁Inv z₀' z = st3.ψ₁Inv z₀' (st3.ψ₁ z₀' (GInv z)) := by rw [hR z]
      _ = GInv z := st3.leftInverse_ψ₁Inv hz (GInv z)
  rwa [heq]

end Stage3Data

/-! ### 3. Pre-tracked systems `PreTrackedNoIvX` (decoupling Stage 4 from Stages 6–7) -/

/-- A pre-tracked approximate boundary system of rank `p` and dimension `v` on `P_R` (`R ∈ [1, 2]`)
with respect to standing data `S` and constant package `P`: bundles every clause of `Tracked R S P p v`
except Clause `(iv)` (tail-disc contact, proved via `c87:aux:W7b-tail-disc` on `V` in Stages 6–7)
and Clause `(x)` (subweight origin jet bound, checked in `c87:thm:8.1` Steps T2–T3). -/
structure PreTrackedNoIvX {n : ℕ} (R : ℝ) (S : StandingData n) (P : ConstPackage) (p v : ℕ)
    extends ApproxSystemData n where
  /-- Radius condition `R ∈ [1, 2]`. -/
  hR : R ∈ Set.Icc (1 : ℝ) 2
  /-- Range lower bound `p + 1 ≤ v`. -/
  hpv : p + 1 ≤ v
  /-- Range upper bound `v ≤ n`. -/
  hvn : v ≤ n
  /-- Smoothness `r_1 ∈ C^∞(P_R)`. -/
  smooth_r1 : ContDiffOn ℝ ∞ (rSys ⟨0, S.n_pos⟩) (polydiscR n R)
  /-- Smoothness `r_k ∈ C^∞(P_R)` for `p + 2 ≤ k ≤ v` (`0`-based `p + 1 ≤ k.val < v`). -/
  smooth_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ContDiffOn ℝ ∞ (rSys k) (polydiscR n R)
  /-- Smoothness `L_k ∈ C^∞(P_R; ℂⁿ)` for `2 ≤ k ≤ v` (`0`-based `1 ≤ k.val < v`). -/
  smooth_Lk : ∀ k : Fin n, 1 ≤ k.val → k.val < v →
    ContDiffOn ℝ ∞ (L k) (polydiscR n R)
  /-- Multitype sequence `Λ_v = (λ_1, …, λ_v)`. -/
  Λ : _root_.List ℝ
  /-- Clause `(i)`: `Λ_v` has length `v`. -/
  cl_i_len : Λ.length = v
  /-- Clause `(i)`: `Λ_v ∈ Γ'(T)`. -/
  cl_i_mem : Λ ∈ GammaPrime n S.q S.T
  /-- Clause `(i)`: `λ_i = 2` for `2 ≤ i ≤ p + 1` (`0`-based `1 ≤ i ≤ p`). -/
  cl_i_two : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → i ≤ p → Λ[i]'hi = 2
  /-- Biholomorphism `ψ : ℂⁿ → ℂⁿ` of Clause `(ii)`. -/
  ψ : Cn n → Cn n
  /-- Holomorphic inverse `ψ⁻¹ : ℂⁿ → ℂⁿ` of `ψ`. -/
  ψInv : Cn n → Cn n
  /-- Positive record / scaling factor `κ = Π > 0` of Clause `(ii)`. -/
  κ : ℝ
  /-- Clause `(ii)`: `ψ` is holomorphic on `ℂⁿ`. -/
  cl_ii_hol_ψ : Differentiable ℂ ψ
  /-- Clause `(ii)`: `ψ⁻¹` is holomorphic on `ℂⁿ`. -/
  cl_ii_hol_ψInv : Differentiable ℂ ψInv
  /-- Clause `(ii)`: `ψ⁻¹ ∘ ψ = id`. -/
  cl_ii_leftInv : Function.LeftInverse ψInv ψ
  /-- Clause `(ii)`: `ψ ∘ ψ⁻¹ = id`. -/
  cl_ii_rightInv : Function.RightInverse ψInv ψ
  /-- Clause `(ii)`: `ψ(0) = z₀'`. -/
  cl_ii_origin : ψ 0 = S.z₀'
  /-- Clause `(ii)`: `ψ(P_R) ⊆ U₀`. -/
  cl_ii_mapsTo : Set.MapsTo ψ (polydiscR n R) S.U₀
  /-- Clause `(ii)`: `0 < κ`. -/
  cl_ii_κ_pos : 0 < κ
  /-- Clause `(ii)`: `r_1 = κ⁻¹ (r ∘ ψ)` on `P_R`. -/
  cl_ii_r1 : ∀ z ∈ polydiscR n R, rSys ⟨0, S.n_pos⟩ z = κ⁻¹ * S.r (ψ z)
  /-- Coordinate scale numbers `M_1, …, M_n` of Clause `(iii)`. -/
  M : Fin n → ℝ
  /-- Clause `(iii-a)`: `δ(Λ_v⁺)^{1/4} ≤ M_1` and `M_j ≤ 1` for all `j`. -/
  cl_iii_a :
    Real.rpow (S.delta (seqPlus S.T Λ)) ((1 : ℝ) / 4) ≤ M ⟨0, S.n_pos⟩ ∧
    ∀ j : Fin n, M j ≤ 1
  /-- Clause `(iii-b)`: `M_v = M_{v+1} = ⋯ = M_n` (`0`-based `v - 1 ≤ j.val`). -/
  cl_iii_b : ∀ j : Fin n, v - 1 ≤ j.val → M j = M ⟨v - 1, by omega⟩
  /-- Clause `(iii-c)`: `M_i ≤ C_ord M_j` whenever `1 ≤ i ≤ j ≤ n`. -/
  cl_iii_c : ∀ i j : Fin n, i ≤ j → M i ≤ P.B.C_ord * M j
  /-- Clause `(iii-d)`: `‖∂ψ_i / ∂z_j(z)‖ ≤ C_iii M_j` on `P_R`. -/
  cl_iii_d : ∀ (i j : Fin n), ∀ z ∈ polydiscR n R,
    ‖dz j (fun w => ψ w i) z‖ ≤ P.B.C_iii * M j
  /-- Clause `(iii-e)`: `c_iii ∏_j M_j ≤ ‖det(∂ψ_i / ∂z_j(z))‖ ≤ C_iii ∏_j M_j` on `P_R`. -/
  cl_iii_e : ∀ z ∈ polydiscR n R,
    P.B.c_iii * (∏ j : Fin n, M j) ≤ ‖(Catlin.holJacMatrix ψ z).det‖ ∧
    ‖(Catlin.holJacMatrix ψ z).det‖ ≤ P.B.C_iii * (∏ j : Fin n, M j)
  /-- Remainder `R_1` in Clause `(v)`. -/
  R₁ : Cn n → ℝ
  /-- Clause `(v)`: `R_1 ∈ C^∞(P_R)`. -/
  cl_v_smooth : ContDiffOn ℝ ∞ R₁ (polydiscR n R)
  /-- Clause `(v)`: `R_1(0) = 0`. -/
  cl_v_zero : R₁ 0 = 0
  /-- Clause `(v)`: `dR_1(0) = 0`. -/
  cl_v_dzero : fderiv ℝ R₁ 0 = 0
  /-- Clause `(v)`: `r_1(z) = 2 Re z_1 + ∑_{k=2}^{p+1} ‖z_k‖² + R_1(z)` on `P_R`. -/
  cl_v_eq : ∀ z ∈ polydiscR n R,
    rSys ⟨0, S.n_pos⟩ z =
      2 * (z ⟨0, S.n_pos⟩).re +
        (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) + R₁ z
  /-- Clause `(v-a)`: `D^α R_1(0) = 0` whenever `α_1 = 0` and `1 ≤ |α| ≤ T`. -/
  cl_v_a : ∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
    wirt α 0 (cplx R₁) 0 = 0
  /-- Clause `(v-b)`: `∂² R_1 / ∂z_j ∂z̄_j(0) = 0` for `2 ≤ j ≤ p + 1`. -/
  cl_v_b : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
    dz j (dzbar j (cplx R₁)) 0 = 0
  /-- Clause `(v-c)`: `D^α (∂R_1 / ∂z̄_j)(0) = 0` for `2 ≤ j ≤ p + 1`, `|α| ≤ T - 1`, `α_{≤ j} = 0`. -/
  cl_v_c : ∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
    midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
    wirt α 0 (dzbar j (cplx R₁)) 0 = 0
  /-- Clause `(v-d)`: `‖D^α D̄^β R_1(z)‖ ≤ C_{|α|+|β|}` on `P_R`. -/
  cl_v_d : ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
    ‖wirt α β (cplx R₁) z‖ ≤ P.B.C (midxAbs α + midxAbs β)
  /-- Remainders `R_k` (`p + 2 ≤ k ≤ v`) in Clause `(vi)`. -/
  Rk : Fin n → Cn n → ℝ
  /-- Clause `(vi)`: `R_k ∈ C^∞(P_R)` for `p + 2 ≤ k ≤ v`. -/
  cl_vi_smooth : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ContDiffOn ℝ ∞ (Rk k) (polydiscR n R)
  /-- Clause `(vi)`: `r_k(z) = 2 Re z_k + R_k(z)` on `P_R` for `p + 2 ≤ k ≤ v`. -/
  cl_vi_eq : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ polydiscR n R,
    rSys k z = 2 * (z k).re + Rk k z
  /-- Clause `(vi-a)`: `D^α R_k(0) = 0` whenever `1 ≤ |α| ≤ T` and `α_{≤ k} = 0`. -/
  cl_vi_a : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
      (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk k)) 0 = 0
  /-- Clause `(vi-b)`: `∂R_k / ∂z_k(0) = 0` for `p + 2 ≤ k ≤ v`. -/
  cl_vi_b : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    dz k (cplx (Rk k)) 0 = 0
  /-- Clause `(vi-c)`: `‖D^α D̄^β R_k(z)‖ ≤ C_{|α|+|β|}` on `P_R`. -/
  cl_vi_c : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
      ‖wirt α β (cplx (Rk k)) z‖ ≤ P.B.C (midxAbs α + midxAbs β)
  /-- Clause `(vii)`: `‖D^α D̄^β a^k_i(z)‖ ≤ C_{|α|+|β|}` on `P_R`. -/
  cl_vii : ∀ (k i : Fin n), 1 ≤ k.val → k.val < v →
    ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
      ‖wirt α β ((L k).coeff i) z‖ ≤ P.B.C (midxAbs α + midxAbs β)
  /-- Clause `(viii)` diagonal Levi bounds on `P_R`. -/
  cl_viii_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ polydiscR n R,
    P.B.c_viii ≤ (CVField.ddbar (cplx (rSys ⟨0, S.n_pos⟩)) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ∧
    (CVField.ddbar (cplx (rSys ⟨0, S.n_pos⟩)) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ≤ P.B.C_viii
  /-- Clause `(viii)` Levi submatrix determinant bounds on `P_R`. -/
  cl_viii_det : ∀ z ∈ polydiscR n R,
    P.B.c_viii ≤ ‖(leviSubmatrix L p (by omega) z).det‖ ∧
    ‖(leviSubmatrix L p (by omega) z).det‖ ≤ P.B.C_viii
  /-- Clause `(ix)` tangential annihilation `L_i r_k ≡ 0` on `P_R` for `k < i`. -/
  cl_ix_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
    (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
    ∀ z ∈ polydiscR n R, (L i).apply (cplx (rSys k)) z = 0
  /-- Clause `(ix)` Levi orthogonality `∂∂̄r_1(L_i, L̄_j) ≡ 0` on `P_R` for `i ≠ j`. -/
  cl_ix_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
    ∀ z ∈ polydiscR n R,
      CVField.ddbar (cplx (rSys ⟨0, S.n_pos⟩)) (CVField.ofHol (L i)) (CVField.ofBar (L j)) z = 0
  /-- Defining words `w_k` (`p + 2 ≤ k ≤ v`) in Clauses `(xi)`–`(xii)`. -/
  w : Fin n → C84.Word n
  /-- Real/imaginary choice `useIm k` (`p + 2 ≤ k ≤ v`) in Clause `(xii)`. -/
  useIm : Fin n → Bool
  /-- Clause `(xi)`: `ℓ_k ≥ 3` for `p + 2 ≤ k ≤ v`. -/
  cl_xi_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w k).length
  /-- Clause `(xi-α)`: letters of `w_k` belong to `[p + 1, k]`. -/
  cl_xi_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (w k).IsRangeWord (p + 1) k.val
  /-- Clause `(xi-β)`: `w_k` is ordered. -/
  cl_xi_beta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (w k).IsOrdered
  /-- Clause `(xi-γ)`: `l^k_k ≥ 1` and `∑_{μ=p+2}^k l^k_μ / λ_μ = 1`. -/
  cl_xi_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    1 ≤ (w k).countIdx k ∧
    (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then ((w k).countIdx μ : ℝ) / Λ.getD μ.val 0 else 0) = 1
  /-- Clause `(xi-δ)`: `c_xi ≤ ‖(𝓛_k ∂∂̄r_1)(0)‖ ≤ C_xi`. -/
  cl_xi_delta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    P.B.c_xi ≤ ‖C84.evalListDdbar (cplx (rSys ⟨0, S.n_pos⟩)) (C84.Word.realize L (w k)) 0‖ ∧
    ‖C84.evalListDdbar (cplx (rSys ⟨0, S.n_pos⟩)) (C84.Word.realize L (w k)) 0‖ ≤ P.B.C_xi
  /-- Clause `(xii)`: `r_k = Re/Im (𝓛_k' ∂∂̄r_1)` on `P_R` for `p + 2 ≤ k ≤ v`. -/
  cl_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ polydiscR n R,
    rSys k z = C84.realPartChoice (useIm k)
      (C84.evalListDdbar (cplx (rSys ⟨0, S.n_pos⟩)) (C84.Word.realize L (w k).tail) z)
  /-- `(T1)` Closed-polydisc chart inclusion `ψ(P̄_R) ⊆ U₀`. -/
  mapsTo_closed : Set.MapsTo ψ (closedPolydiscR n R) S.U₀
  /-- `(T1)` Record lower bound `Π ≥ c_Π δ(Λ_v⁺)^{(v - 1) T^{-(n + 1)}}` (`Π = κ`). -/
  record_ge :
    P.c_Pi * Real.rpow (S.delta (seqPlus S.T Λ))
      (((v - 1 : ℕ) : ℝ) * ((S.T : ℝ) ^ (n + 1))⁻¹) ≤ κ
  /-- `(T2)` Pivot lower bounds `|L_k r_k(0)| ≥ c_piv` for `p + 2 ≤ k ≤ v`. -/
  pivots_ge : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    P.c_piv ≤ ‖(L k).apply (cplx (rSys k)) 0‖

namespace PreTrackedNoIvX

variable {n : ℕ} {R : ℝ} {S : StandingData n} {P : ConstPackage} {p v : ℕ}

/-- Record `Π = pre.κ` of a pre-tracked system. -/
def Pi (pre : PreTrackedNoIvX R S P p v) : ℝ :=
  pre.κ

@[simp] theorem Pi_eq_κ (pre : PreTrackedNoIvX R S P p v) : pre.Pi = pre.κ := rfl

/-- Repaired Clause `(iv)` (tail-disc contact) for a pre-tracked system `pre`. -/
def SatisfiesIv (pre : PreTrackedNoIvX R S P p v) : Prop :=
  v ≤ n - S.q →
    ∀ η ∈ Set.Ioc (0 : ℝ) (Real.rpow (S.delta (seqPlus S.T pre.Λ)) (((S.T₀ + v : ℕ) : ℝ)⁻¹)),
      η ^ (S.T₀ + v) ≤ sSup ((fun z => |pre.rSys ⟨0, S.n_pos⟩ z|) '' tailDisc n S.q η)

/-- Subweight origin jet Clause `(x)` (with `(S-a)` constant `C_x = 1`) for a pre-tracked system `pre`. -/
def SatisfiesX (pre : PreTrackedNoIvX R S P p v) : Prop :=
  ∀ (α β : Fin n → ℕ), listWt pre.Λ (α + β) < 1 →
    ‖wirt α β (cplx (pre.rSys ⟨0, S.n_pos⟩)) 0‖ ≤
      P.B.C_x * Real.rpow (S.delta pre.Λ) ((1 - listWt pre.Λ (α + β)) / 2)

/-- Assemble a full `Tracked R S P p v` system from `pre`, `SatisfiesIv`, and `SatisfiesX`. -/
def toTracked (pre : PreTrackedNoIvX R S P p v) (hiv : pre.SatisfiesIv) (hx : pre.SatisfiesX) :
    Tracked R S P p v where
  toApproxSystemData := pre.toApproxSystemData
  hpv := pre.hpv
  hvn := pre.hvn
  smooth_r1 := pre.smooth_r1
  smooth_rk := pre.smooth_rk
  smooth_Lk := pre.smooth_Lk
  Λ := pre.Λ
  cl_i_len := pre.cl_i_len
  cl_i_mem := pre.cl_i_mem
  cl_i_two := pre.cl_i_two
  ψ := pre.ψ
  ψInv := pre.ψInv
  κ := pre.κ
  cl_ii_hol_ψ := pre.cl_ii_hol_ψ
  cl_ii_hol_ψInv := pre.cl_ii_hol_ψInv
  cl_ii_leftInv := pre.cl_ii_leftInv
  cl_ii_rightInv := pre.cl_ii_rightInv
  cl_ii_origin := pre.cl_ii_origin
  cl_ii_mapsTo := pre.cl_ii_mapsTo
  cl_ii_κ_pos := pre.cl_ii_κ_pos
  cl_ii_r1 := pre.cl_ii_r1
  M := pre.M
  cl_iii_a := pre.cl_iii_a
  cl_iii_b := pre.cl_iii_b
  cl_iii_c := pre.cl_iii_c
  cl_iii_d := pre.cl_iii_d
  cl_iii_e := pre.cl_iii_e
  cl_iv := hiv
  R₁ := pre.R₁
  cl_v_smooth := pre.cl_v_smooth
  cl_v_zero := pre.cl_v_zero
  cl_v_dzero := pre.cl_v_dzero
  cl_v_eq := pre.cl_v_eq
  cl_v_a := pre.cl_v_a
  cl_v_b := pre.cl_v_b
  cl_v_c := pre.cl_v_c
  cl_v_d := pre.cl_v_d
  Rk := pre.Rk
  cl_vi_smooth := pre.cl_vi_smooth
  cl_vi_eq := pre.cl_vi_eq
  cl_vi_a := pre.cl_vi_a
  cl_vi_b := pre.cl_vi_b
  cl_vi_c := pre.cl_vi_c
  cl_vii := pre.cl_vii
  cl_viii_levi := pre.cl_viii_levi
  cl_viii_det := pre.cl_viii_det
  cl_ix_tang := pre.cl_ix_tang
  cl_ix_orth := pre.cl_ix_orth
  cl_x := hx
  w := pre.w
  useIm := pre.useIm
  cl_xi_len := pre.cl_xi_len
  cl_xi_alpha := pre.cl_xi_alpha
  cl_xi_beta := pre.cl_xi_beta
  cl_xi_gamma := pre.cl_xi_gamma
  cl_xi_delta := pre.cl_xi_delta
  cl_xii := pre.cl_xii
  hR := pre.hR
  hCx := P.hCx
  mapsTo_closed := pre.mapsTo_closed
  record_ge := pre.record_ge
  pivots_ge := pre.pivots_ge

/-- Upward package monotonicity on `PreTrackedNoIvX`. -/
def mono_package (pre : PreTrackedNoIvX R S P p v) {P' : ConstPackage} (hdom : P.Dominates P') :
    PreTrackedNoIvX R S P' p v :=
  have hM_pos : ∀ j : Fin n, 0 < pre.M j := by
    intro j
    have h0_pos : 0 < pre.M ⟨0, S.n_pos⟩ :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (S.delta_pos _) _) pre.cl_iii_a.1
    by_contra hle
    have hle0 : pre.M j ≤ 0 := not_lt.mp hle
    have hmul : P.B.C_ord * pre.M j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (lt_of_lt_of_le zero_lt_one P.B.one_le_C_ord).le hle0
    have hij : (⟨0, S.n_pos⟩ : Fin n) ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le j.val)
    linarith [pre.cl_iii_c ⟨0, S.n_pos⟩ j hij]
  have hprod_pos : 0 < ∏ j : Fin n, pre.M j :=
    Finset.prod_pos fun j _ => hM_pos j
  { toApproxSystemData := pre.toApproxSystemData
    hR := pre.hR
    hpv := pre.hpv
    hvn := pre.hvn
    smooth_r1 := pre.smooth_r1
    smooth_rk := pre.smooth_rk
    smooth_Lk := pre.smooth_Lk
    Λ := pre.Λ
    cl_i_len := pre.cl_i_len
    cl_i_mem := pre.cl_i_mem
    cl_i_two := pre.cl_i_two
    ψ := pre.ψ
    ψInv := pre.ψInv
    κ := pre.κ
    cl_ii_hol_ψ := pre.cl_ii_hol_ψ
    cl_ii_hol_ψInv := pre.cl_ii_hol_ψInv
    cl_ii_leftInv := pre.cl_ii_leftInv
    cl_ii_rightInv := pre.cl_ii_rightInv
    cl_ii_origin := pre.cl_ii_origin
    cl_ii_mapsTo := pre.cl_ii_mapsTo
    cl_ii_κ_pos := pre.cl_ii_κ_pos
    cl_ii_r1 := pre.cl_ii_r1
    M := pre.M
    cl_iii_a := pre.cl_iii_a
    cl_iii_b := pre.cl_iii_b
    cl_iii_c := fun i j hij =>
      (pre.cl_iii_c i j hij).trans (mul_le_mul_of_nonneg_right hdom.B_dom.C_ord_le (hM_pos j).le)
    cl_iii_d := fun i j z hz =>
      (pre.cl_iii_d i j z hz).trans (mul_le_mul_of_nonneg_right hdom.B_dom.C_iii_le (hM_pos j).le)
    cl_iii_e := fun z hz =>
      ⟨(mul_le_mul_of_nonneg_right hdom.B_dom.c_iii_ge hprod_pos.le).trans (pre.cl_iii_e z hz).1,
       (pre.cl_iii_e z hz).2.trans (mul_le_mul_of_nonneg_right hdom.B_dom.C_iii_le hprod_pos.le)⟩
    R₁ := pre.R₁
    cl_v_smooth := pre.cl_v_smooth
    cl_v_zero := pre.cl_v_zero
    cl_v_dzero := pre.cl_v_dzero
    cl_v_eq := pre.cl_v_eq
    cl_v_a := pre.cl_v_a
    cl_v_b := pre.cl_v_b
    cl_v_c := pre.cl_v_c
    cl_v_d := fun α β z hz => (pre.cl_v_d α β z hz).trans (hdom.B_dom.C_le _)
    Rk := pre.Rk
    cl_vi_smooth := pre.cl_vi_smooth
    cl_vi_eq := pre.cl_vi_eq
    cl_vi_a := pre.cl_vi_a
    cl_vi_b := pre.cl_vi_b
    cl_vi_c := fun k hk1 hkv α β z hz => (pre.cl_vi_c k hk1 hkv α β z hz).trans (hdom.B_dom.C_le _)
    cl_vii := fun k i hk1 hkv α β z hz => (pre.cl_vii k i hk1 hkv α β z hz).trans (hdom.B_dom.C_le _)
    cl_viii_levi := fun k hk1 hkp z hz =>
      ⟨hdom.B_dom.c_viii_ge.trans (pre.cl_viii_levi k hk1 hkp z hz).1,
       (pre.cl_viii_levi k hk1 hkp z hz).2.trans hdom.B_dom.C_viii_le⟩
    cl_viii_det := fun z hz =>
      ⟨hdom.B_dom.c_viii_ge.trans (pre.cl_viii_det z hz).1,
       (pre.cl_viii_det z hz).2.trans hdom.B_dom.C_viii_le⟩
    cl_ix_tang := pre.cl_ix_tang
    cl_ix_orth := pre.cl_ix_orth
    w := pre.w
    useIm := pre.useIm
    cl_xi_len := pre.cl_xi_len
    cl_xi_alpha := pre.cl_xi_alpha
    cl_xi_beta := pre.cl_xi_beta
    cl_xi_gamma := pre.cl_xi_gamma
    cl_xi_delta := fun k hk1 hkv =>
      ⟨hdom.B_dom.c_xi_ge.trans (pre.cl_xi_delta k hk1 hkv).1,
       (pre.cl_xi_delta k hk1 hkv).2.trans hdom.B_dom.C_xi_le⟩
    cl_xii := pre.cl_xii
    mapsTo_closed := pre.mapsTo_closed
    record_ge := by
      have hrpow_nn :
          0 ≤ Real.rpow (S.delta (seqPlus S.T pre.Λ))
                (((v - 1 : ℕ) : ℝ) * ((S.T : ℝ) ^ (n + 1))⁻¹) :=
        Real.rpow_nonneg (S.delta_pos _).le _
      exact (mul_le_mul_of_nonneg_right hdom.c_Pi_ge hrpow_nn).trans pre.record_ge
    pivots_ge := fun k hk1 hkv => hdom.c_piv_ge.trans (pre.pivots_ge k hk1 hkv) }

@[simp] theorem satisfiesIv_mono_package (pre : PreTrackedNoIvX R S P p v) {P' : ConstPackage}
    (hdom : P.Dominates P') :
    (pre.mono_package hdom).SatisfiesIv ↔ pre.SatisfiesIv := Iff.rfl

@[simp] theorem satisfiesX_mono_package (pre : PreTrackedNoIvX R S P p v) {P' : ConstPackage}
    (hdom : P.Dominates P') :
    (pre.mono_package hdom).SatisfiesX ↔ pre.SatisfiesX := by
  unfold SatisfiesX
  change (∀ (α β : Fin n → ℕ), listWt pre.Λ (α + β) < 1 →
      ‖wirt α β (cplx (pre.rSys ⟨0, S.n_pos⟩)) 0‖ ≤
        P'.B.C_x * Real.rpow (S.delta pre.Λ) ((1 - listWt pre.Λ (α + β)) / 2)) ↔ _
  rw [P'.hCx, P.hCx]

/-- Restrict a `PreTrackedNoIvX` system from `P_R` to `P_{R'}` (`1 ≤ R' ≤ R`). -/
def restrict (pre : PreTrackedNoIvX R S P p v) {R' : ℝ} (hR'1 : 1 ≤ R') (hR'R : R' ≤ R) :
    PreTrackedNoIvX R' S P p v where
  toApproxSystemData := pre.toApproxSystemData
  hR := ⟨hR'1, hR'R.trans pre.hR.2⟩
  hpv := pre.hpv
  hvn := pre.hvn
  smooth_r1 := pre.smooth_r1.mono (polydiscR_mono hR'R)
  smooth_rk := fun k hk1 hkv => (pre.smooth_rk k hk1 hkv).mono (polydiscR_mono hR'R)
  smooth_Lk := fun k hk1 hkv => (pre.smooth_Lk k hk1 hkv).mono (polydiscR_mono hR'R)
  Λ := pre.Λ
  cl_i_len := pre.cl_i_len
  cl_i_mem := pre.cl_i_mem
  cl_i_two := pre.cl_i_two
  ψ := pre.ψ
  ψInv := pre.ψInv
  κ := pre.κ
  cl_ii_hol_ψ := pre.cl_ii_hol_ψ
  cl_ii_hol_ψInv := pre.cl_ii_hol_ψInv
  cl_ii_leftInv := pre.cl_ii_leftInv
  cl_ii_rightInv := pre.cl_ii_rightInv
  cl_ii_origin := pre.cl_ii_origin
  cl_ii_mapsTo := pre.cl_ii_mapsTo.mono_left (polydiscR_mono hR'R)
  cl_ii_κ_pos := pre.cl_ii_κ_pos
  cl_ii_r1 := fun z hz => pre.cl_ii_r1 z (polydiscR_mono hR'R hz)
  M := pre.M
  cl_iii_a := pre.cl_iii_a
  cl_iii_b := pre.cl_iii_b
  cl_iii_c := pre.cl_iii_c
  cl_iii_d := fun i j z hz => pre.cl_iii_d i j z (polydiscR_mono hR'R hz)
  cl_iii_e := fun z hz => pre.cl_iii_e z (polydiscR_mono hR'R hz)
  R₁ := pre.R₁
  cl_v_smooth := pre.cl_v_smooth.mono (polydiscR_mono hR'R)
  cl_v_zero := pre.cl_v_zero
  cl_v_dzero := pre.cl_v_dzero
  cl_v_eq := fun z hz => pre.cl_v_eq z (polydiscR_mono hR'R hz)
  cl_v_a := pre.cl_v_a
  cl_v_b := pre.cl_v_b
  cl_v_c := pre.cl_v_c
  cl_v_d := fun α β z hz => pre.cl_v_d α β z (polydiscR_mono hR'R hz)
  Rk := pre.Rk
  cl_vi_smooth := fun k hk1 hkv => (pre.cl_vi_smooth k hk1 hkv).mono (polydiscR_mono hR'R)
  cl_vi_eq := fun k hk1 hkv z hz => pre.cl_vi_eq k hk1 hkv z (polydiscR_mono hR'R hz)
  cl_vi_a := pre.cl_vi_a
  cl_vi_b := pre.cl_vi_b
  cl_vi_c := fun k hk1 hkv α β z hz => pre.cl_vi_c k hk1 hkv α β z (polydiscR_mono hR'R hz)
  cl_vii := fun k i hk1 hkv α β z hz => pre.cl_vii k i hk1 hkv α β z (polydiscR_mono hR'R hz)
  cl_viii_levi := fun k hk1 hkp z hz => pre.cl_viii_levi k hk1 hkp z (polydiscR_mono hR'R hz)
  cl_viii_det := fun z hz => pre.cl_viii_det z (polydiscR_mono hR'R hz)
  cl_ix_tang := fun i k hi1 hiv hk hlt z hz =>
    pre.cl_ix_tang i k hi1 hiv hk hlt z (polydiscR_mono hR'R hz)
  cl_ix_orth := fun i j hj1 hjp hi1 hiv hne z hz =>
    pre.cl_ix_orth i j hj1 hjp hi1 hiv hne z (polydiscR_mono hR'R hz)
  w := pre.w
  useIm := pre.useIm
  cl_xi_len := pre.cl_xi_len
  cl_xi_alpha := pre.cl_xi_alpha
  cl_xi_beta := pre.cl_xi_beta
  cl_xi_gamma := pre.cl_xi_gamma
  cl_xi_delta := pre.cl_xi_delta
  cl_xii := fun k hk1 hkv z hz => pre.cl_xii k hk1 hkv z (polydiscR_mono hR'R hz)
  mapsTo_closed := pre.mapsTo_closed.mono_left (closedPolydiscR_mono hR'R)
  record_ge := pre.record_ge
  pivots_ge := pre.pivots_ge

end PreTrackedNoIvX

/-- Forget Clauses `(iv)` and `(x)` of a `Tracked` system. -/
def Tracked.toPreTrackedNoIvX {n : ℕ} {R : ℝ} {S : StandingData n} {P : ConstPackage}
    {p v : ℕ} (sys : Tracked R S P p v) : PreTrackedNoIvX R S P p v where
  toApproxSystemData := sys.toApproxSystemData
  hR := sys.hR
  hpv := sys.hpv
  hvn := sys.hvn
  smooth_r1 := sys.smooth_r1
  smooth_rk := sys.smooth_rk
  smooth_Lk := sys.smooth_Lk
  Λ := sys.Λ
  cl_i_len := sys.cl_i_len
  cl_i_mem := sys.cl_i_mem
  cl_i_two := sys.cl_i_two
  ψ := sys.ψ
  ψInv := sys.ψInv
  κ := sys.κ
  cl_ii_hol_ψ := sys.cl_ii_hol_ψ
  cl_ii_hol_ψInv := sys.cl_ii_hol_ψInv
  cl_ii_leftInv := sys.cl_ii_leftInv
  cl_ii_rightInv := sys.cl_ii_rightInv
  cl_ii_origin := sys.cl_ii_origin
  cl_ii_mapsTo := sys.cl_ii_mapsTo
  cl_ii_κ_pos := sys.cl_ii_κ_pos
  cl_ii_r1 := sys.cl_ii_r1
  M := sys.M
  cl_iii_a := sys.cl_iii_a
  cl_iii_b := sys.cl_iii_b
  cl_iii_c := sys.cl_iii_c
  cl_iii_d := sys.cl_iii_d
  cl_iii_e := sys.cl_iii_e
  R₁ := sys.R₁
  cl_v_smooth := sys.cl_v_smooth
  cl_v_zero := sys.cl_v_zero
  cl_v_dzero := sys.cl_v_dzero
  cl_v_eq := sys.cl_v_eq
  cl_v_a := sys.cl_v_a
  cl_v_b := sys.cl_v_b
  cl_v_c := sys.cl_v_c
  cl_v_d := sys.cl_v_d
  Rk := sys.Rk
  cl_vi_smooth := sys.cl_vi_smooth
  cl_vi_eq := sys.cl_vi_eq
  cl_vi_a := sys.cl_vi_a
  cl_vi_b := sys.cl_vi_b
  cl_vi_c := sys.cl_vi_c
  cl_vii := sys.cl_vii
  cl_viii_levi := sys.cl_viii_levi
  cl_viii_det := sys.cl_viii_det
  cl_ix_tang := sys.cl_ix_tang
  cl_ix_orth := sys.cl_ix_orth
  w := sys.w
  useIm := sys.useIm
  cl_xi_len := sys.cl_xi_len
  cl_xi_alpha := sys.cl_xi_alpha
  cl_xi_beta := sys.cl_xi_beta
  cl_xi_gamma := sys.cl_xi_gamma
  cl_xi_delta := sys.cl_xi_delta
  cl_xii := sys.cl_xii
  mapsTo_closed := sys.mapsTo_closed
  record_ge := sys.record_ge
  pivots_ge := sys.pivots_ge

theorem Tracked.satisfiesIv_toPreTrackedNoIvX {n : ℕ} {R : ℝ} {S : StandingData n}
    {P : ConstPackage} {p v : ℕ} (sys : Tracked R S P p v) :
    sys.toPreTrackedNoIvX.SatisfiesIv :=
  sys.cl_iv

theorem Tracked.satisfiesX_toPreTrackedNoIvX {n : ℕ} {R : ℝ} {S : StandingData n}
    {P : ConstPackage} {p v : ℕ} (sys : Tracked R S P p v) :
    sys.toPreTrackedNoIvX.SatisfiesX :=
  sys.cl_x

/-! ### 4. Stages 4–5: Worst-case packages, `mathfrak_K`, `C_tow(g)`, and normalization class -/

/-- Stage-4 step functions and constants (depending only on Stages 1–3, independent of `V` and
`c_{3.4}`, Convention 32.18 Stage 4). -/
structure Stage4Ops where
  /-- Initial package `K₁ = K₁(n, T, r₀, ‖r‖)` (`c87:aux:W7b-initial`). -/
  K₁ : ConstPackage
  /-- One-step extension package map `F_{7.3}(n, T, ·)` (`c87:thm:7.3`). -/
  F73 : ConstPackage → ConstPackage
  /-- Renormalization package map `F_ren(·)` (`c87:aux:W7b-renormalize`). -/
  Fren : ConstPackage → ConstPackage
  /-- Step-6 dilation constant `κ(n, T, ·) ∈ (0, 1]` (`c87:thm:7.3` (E1)). -/
  κ_fn : ConstPackage → ℝ
  /-- `κ(n, T, K) ∈ (0, 1]` for every package `K`. -/
  hκ_fn : ∀ K : ConstPackage, κ_fn K ∈ Set.Ioc (0 : ℝ) 1
  /-- Transition norm constant `C_E(n, T, ·) ≥ 1` (`c87:thm:7.3` (E1)). -/
  C_E_fn : ConstPackage → ℝ
  /-- `1 ≤ C_E(n, T, K)` for every package `K`. -/
  hCE_fn : ∀ K : ConstPackage, 1 ≤ C_E_fn K
  /-- Renormalization near-identity constant `C_ren(n, T, ·) ≥ 1` (`c87:aux:W7b-renormalize`). -/
  C_ren_fn : ConstPackage → ℝ
  /-- `1 ≤ C_ren(n, T, K)` for every package `K`. -/
  hC_ren_fn : ∀ K : ConstPackage, 1 ≤ C_ren_fn K
  /-- Renormalization shift radius `η_ren(n, T, ·) > 0` (`c87:aux:W7b-renormalize`). -/
  η_ren_fn : ConstPackage → ℝ
  /-- `0 < η_ren(n, T, K)` for every package `K`. -/
  hη_ren_fn : ∀ K : ConstPackage, 0 < η_ren_fn K
  /-- Point-lift constant `C_lift(n, ·) > 0` (`c87:aux:W7b-lift`). -/
  C_lift_fn : ConstPackage → ℝ
  /-- `0 < C_lift(n, K)` for every package `K`. -/
  hC_lift_fn : ∀ K : ConstPackage, 0 < C_lift_fn K
  /-- Near-identity composition constant `C_comp(n, T) ≥ 1` (`c87:aux:W7b-near-id-comp`). -/
  C_comp : ℝ
  /-- `1 ≤ C_comp`. -/
  hC_comp : 1 ≤ C_comp

namespace Stage4Ops

/-- Iterates `F_{7.3}^{∘ j}(P)` with `F_{7.3}^{∘ 0} = id` and
`F_{7.3}^{∘ (j+1)}(P) = F_{7.3}(F_{7.3}^{∘ j}(P))` definitionally. -/
def iterF73 (ops : Stage4Ops) : ℕ → ConstPackage → ConstPackage
  | 0, P => P
  | j + 1, P => ops.F73 (iterF73 ops j P)

@[simp] theorem iterF73_zero (ops : Stage4Ops) (P : ConstPackage) :
    ops.iterF73 0 P = P := rfl

@[simp] theorem iterF73_succ (ops : Stage4Ops) (j : ℕ) (P : ConstPackage) :
    ops.iterF73 (j + 1) P = ops.F73 (ops.iterF73 j P) := rfl

theorem iterF73_eq_iterate (ops : Stage4Ops) (j : ℕ) (P : ConstPackage) :
    ops.iterF73 j P = (ops.F73)^[j] P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterF73_succ, ih, Function.iterate_succ_apply']

/-- Generation-`0` package sequence `K_{m+1} := F_{7.3}(K_m)` (`0`-based `m`, so `K_mu 0 = K₁` and
`K_mu (μ - 1) = K_μ`). -/
def K_mu (ops : Stage4Ops) (m : ℕ) : ConstPackage :=
  ops.iterF73 m ops.K₁

@[simp] theorem K_mu_zero (ops : Stage4Ops) : ops.K_mu 0 = ops.K₁ := rfl

@[simp] theorem K_mu_succ (ops : Stage4Ops) (m : ℕ) :
    ops.K_mu (m + 1) = ops.F73 (ops.K_mu m) := rfl

/-- Worst-case package `K^*(g)` at generation `g` (Convention 32.18 Stage 4):
`K^*(0) = max_{1 ≤ μ ≤ d} K_μ` and
`K^*(g + 1) = max_{0 ≤ j ≤ d} F_{7.3}^{∘ j}(F_ren(K^*(g)))`. -/
noncomputable def KStar {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℕ → ConstPackage
  | 0 => ConstPackage.finSup (fun idx : Fin (n - S.q + 1) => ops.K_mu idx.val)
  | g + 1 =>
      ConstPackage.finSup
        (fun j : Fin (S.d + 1) => ops.iterF73 j.val (ops.Fren (KStar ops S g)))

theorem dominates_KStar_zero {n : ℕ} (ops : Stage4Ops) (S : standing n)
    (idx : Fin (n - S.q + 1)) :
    (ops.K_mu idx.val).Dominates (ops.KStar S 0) := by
  unfold KStar
  exact ConstPackage.dominates_finSup (fun k : Fin (n - S.q + 1) => ops.K_mu k.val) idx

theorem dominates_KStar_succ {n : ℕ} (ops : Stage4Ops) (S : standing n) (g : ℕ)
    {j : ℕ} (hj : j ≤ S.d) :
    (ops.iterF73 j (ops.Fren (ops.KStar S g))).Dominates (ops.KStar S (g + 1)) := by
  have heq : ops.KStar S (g + 1) =
      ConstPackage.finSup
        (fun k : Fin (S.d + 1) => ops.iterF73 k.val (ops.Fren (ops.KStar S g))) := rfl
  rw [heq]
  exact ConstPackage.dominates_finSup
    (fun k : Fin (S.d + 1) => ops.iterF73 k.val (ops.Fren (ops.KStar S g)))
    ⟨j, Nat.lt_succ_of_le hj⟩

theorem Fren_dominates_KStar_succ {n : ℕ} (ops : Stage4Ops) (S : standing n) (g : ℕ) :
    (ops.Fren (ops.KStar S g)).Dominates (ops.KStar S (g + 1)) :=
  ops.dominates_KStar_succ S g (Nat.zero_le S.d)

/-- Explicit finite list enumerating all packages in `mathfrak_K` (Stage 4, repaired
to `0 ≤ j < d` so that both `K ≤ K^*` and `F_{7.3}(K) ≤ K^*` hold for every `K ∈ mathfrak_K`):
`{K_μ : 1 ≤ μ ≤ d - 1} ∪ {F_{7.3}^{∘ j}(F_ren(K^*(g))) : 0 ≤ g ≤ N_Γ - 1, 0 ≤ j < d}`. -/
noncomputable def frakKList {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    _root_.List ConstPackage :=
  (_root_.List.range (n - S.q)).map ops.K_mu ++
    (_root_.List.range S.NGammaVal).flatMap fun g =>
      (_root_.List.range S.d).map fun j => ops.iterF73 j (ops.Fren (ops.KStar S g))

/-- The finite set `mathfrak_K` of input packages at which Theorem 7.3 is applied (Stage 4,
`0 ≤ j < d`). -/
def frakK {n : ℕ} (ops : Stage4Ops) (S : standing n) : Set ConstPackage :=
  {P : ConstPackage |
    (∃ m < n - S.q, P = ops.K_mu m) ∨
      (∃ g < S.NGammaVal, ∃ j < S.d, P = ops.iterF73 j (ops.Fren (ops.KStar S g)))}

theorem mem_frakK_iff_mem_list {n : ℕ} (ops : Stage4Ops) (S : standing n) (P : ConstPackage) :
    P ∈ ops.frakK S ↔ P ∈ ops.frakKList S := by
  change ((∃ m < n - S.q, P = ops.K_mu m) ∨
      (∃ g < S.NGammaVal, ∃ j < S.d, P = ops.iterF73 j (ops.Fren (ops.KStar S g)))) ↔
    P ∈ ops.frakKList S
  unfold frakKList
  simp only [_root_.List.mem_append, _root_.List.mem_map, _root_.List.mem_range,
    _root_.List.mem_flatMap]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨g, hg, j, hj, rfl⟩)
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨g, hg, j, hj, rfl⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨g, hg, j, hj, rfl⟩)
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨g, hg, j, hj, rfl⟩

theorem frakK_finite {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    (ops.frakK S).Finite := by
  refine (_root_.List.finite_toSet (ops.frakKList S)).subset fun P hP => ?_
  simpa using (ops.mem_frakK_iff_mem_list S P).mp hP

theorem K_mu_mem_frakK {n : ℕ} (ops : Stage4Ops) (S : standing n) {m : ℕ} (hm : m < n - S.q) :
    ops.K_mu m ∈ ops.frakK S :=
  Or.inl ⟨m, hm, rfl⟩

theorem K₁_mem_frakK {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    ops.K₁ ∈ ops.frakK S := by
  have hpos : 0 < n - S.q := by
    have := S.q_lt_n
    omega
  exact ops.K_mu_mem_frakK S hpos

theorem iterF73_Fren_mem_frakK {n : ℕ} (ops : Stage4Ops) (S : standing n)
    {g j : ℕ} (hg : g < S.NGammaVal) (hj : j < S.d) :
    ops.iterF73 j (ops.Fren (ops.KStar S g)) ∈ ops.frakK S :=
  Or.inr ⟨g, hg, j, hj, rfl⟩

/-- Overall worst-case package `K^*` dominating `K^*(g)` for all `0 ≤ g ≤ N_Γ` and all
`K ∈ mathfrak_K` (Stage 4). -/
noncomputable def KStarAll {n : ℕ} (ops : Stage4Ops) (S : standing n) : ConstPackage :=
  ConstPackage.listSup (ops.KStar S 0)
    (((_root_.List.range (S.NGammaVal + 1)).map (ops.KStar S)) ++ ops.frakKList S)

theorem KStar_dominates_KStarAll {n : ℕ} (ops : Stage4Ops) (S : standing n)
    {g : ℕ} (hg : g ≤ S.NGammaVal) :
    (ops.KStar S g).Dominates (ops.KStarAll S) := by
  refine ConstPackage.dominates_listSup_of_mem _ (_root_.List.mem_append.mpr (Or.inl ?_))
  exact _root_.List.mem_map.mpr ⟨g, _root_.List.mem_range.mpr (Nat.lt_succ_of_le hg), rfl⟩

theorem frakK_dominates_KStarAll {n : ℕ} (ops : Stage4Ops) (S : standing n)
    {K : ConstPackage} (hK : K ∈ ops.frakK S) :
    K.Dominates (ops.KStarAll S) :=
  ConstPackage.dominates_listSup_of_mem _
    (_root_.List.mem_append.mpr (Or.inr ((ops.mem_frakK_iff_mem_list S K).mp hK)))

/-- Output-package closure: for every `K ∈ mathfrak_K`, the extended package
`F_{7.3}(K)` is also dominated by `K^* = KStarAll`, discharging Step 12 (`tailDisc`) of
Theorem 7.3 automatically for all `K ∈ mathfrak_K`. -/
theorem F73_frakK_dominates_KStarAll {n : ℕ} (ops : Stage4Ops) (S : standing n)
    {K : ConstPackage} (hK : K ∈ ops.frakK S) :
    (ops.F73 K).Dominates (ops.KStarAll S) := by
  rcases hK with ⟨m, hm, rfl⟩ | ⟨g, hg, j, hj, rfl⟩
  · have hidx : m + 1 < n - S.q + 1 := Nat.succ_lt_succ hm
    exact (ops.dominates_KStar_zero S ⟨m + 1, hidx⟩).trans
      (ops.KStar_dominates_KStarAll S (Nat.zero_le _))
  · exact (ops.dominates_KStar_succ S g (Nat.succ_le_of_lt hj)).trans
      (ops.KStar_dominates_KStarAll S (Nat.succ_le_of_lt hg))

/-- Minimum dilation constant `κ_* := min_{K ∈ mathfrak_K} κ(n, T, K) ∈ (0, 1]` (Stage 4). -/
noncomputable def κ_star {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  ((ops.frakKList S).map ops.κ_fn).foldr min (ops.κ_fn ops.K₁)

theorem κ_star_mem_Ioc {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    ops.κ_star S ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨foldr_min_pos (ops.hκ_fn ops.K₁).1 ?_,
    (foldr_min_le_init _ _).trans (ops.hκ_fn ops.K₁).2⟩
  intro x hx
  rcases _root_.List.mem_map.mp hx with ⟨K, _, rfl⟩
  exact (ops.hκ_fn K).1

theorem κ_star_le {n : ℕ} (ops : Stage4Ops) (S : standing n)
    {K : ConstPackage} (hK : K ∈ ops.frakK S) :
    ops.κ_star S ≤ ops.κ_fn K :=
  foldr_min_le_of_mem _ (_root_.List.mem_map.mpr ⟨K, (ops.mem_frakK_iff_mem_list S K).mp hK, rfl⟩)

/-- Maximum transition norm constant `C_E^* := max_{K ∈ mathfrak_K} C_E(n, T, K) ≥ 1` (Stage 4). -/
noncomputable def C_E_star {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  ((ops.frakKList S).map ops.C_E_fn).foldr max (ops.C_E_fn ops.K₁)

theorem one_le_C_E_star {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    1 ≤ ops.C_E_star S :=
  (ops.hCE_fn ops.K₁).trans (init_le_foldr_max _ _)

theorem C_E_star_pos {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    0 < ops.C_E_star S :=
  lt_of_lt_of_le zero_lt_one (ops.one_le_C_E_star S)

theorem le_C_E_star {n : ℕ} (ops : Stage4Ops) (S : standing n)
    {K : ConstPackage} (hK : K ∈ ops.frakK S) :
    ops.C_E_fn K ≤ ops.C_E_star S :=
  le_foldr_max_of_mem _ (_root_.List.mem_map.mpr ⟨K, (ops.mem_frakK_iff_mem_list S K).mp hK, rfl⟩)

/-- Generation-`g` renormalization constant `C_ren(g) := C_ren(n, T, K^*(g))`. -/
noncomputable def C_ren_g {n : ℕ} (ops : Stage4Ops) (S : standing n) (g : ℕ) : ℝ :=
  ops.C_ren_fn (ops.KStar S g)

/-- Generation-`g` renormalization shift radius `η_ren(g) := η_ren(n, T, K^*(g))`. -/
noncomputable def η_ren_g {n : ℕ} (ops : Stage4Ops) (S : standing n) (g : ℕ) : ℝ :=
  ops.η_ren_fn (ops.KStar S g)

/-- Generation-`g` point-lift constant `C_lift(g) := C_lift(n, K^*(g))`. -/
noncomputable def C_lift_g {n : ℕ} (ops : Stage4Ops) (S : standing n) (g : ℕ) : ℝ :=
  ops.C_lift_fn (ops.KStar S g)

/-- Maximum renormalization constant `C_ren := max_{0 ≤ g ≤ N_Γ} C_ren(g) ≥ 1` (Stage 4). -/
noncomputable def C_ren_max {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  ((_root_.List.range (S.NGammaVal + 1)).map (ops.C_ren_g S)).foldr max (ops.C_ren_g S 0)

/-- Minimum renormalization shift radius `η_ren := min_{0 ≤ g ≤ N_Γ} η_ren(g) > 0` (Stage 4). -/
noncomputable def η_ren_min {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  ((_root_.List.range (S.NGammaVal + 1)).map (ops.η_ren_g S)).foldr min (ops.η_ren_g S 0)

/-- Maximum point-lift constant `C_lift := max_{0 ≤ g ≤ N_Γ} C_lift(g) > 0` (Stage 4). -/
noncomputable def C_lift_max {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  ((_root_.List.range (S.NGammaVal + 1)).map (ops.C_lift_g S)).foldr max (ops.C_lift_g S 0)

theorem one_le_C_ren_max {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    1 ≤ ops.C_ren_max S :=
  (ops.hC_ren_fn _).trans (init_le_foldr_max _ _)

theorem C_ren_g_le_max {n : ℕ} (ops : Stage4Ops) (S : standing n)
    {g : ℕ} (hg : g ≤ S.NGammaVal) :
    ops.C_ren_g S g ≤ ops.C_ren_max S :=
  le_foldr_max_of_mem _
    (_root_.List.mem_map.mpr ⟨g, _root_.List.mem_range.mpr (Nat.lt_succ_of_le hg), rfl⟩)

theorem η_ren_min_pos {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    0 < ops.η_ren_min S := by
  refine foldr_min_pos (ops.hη_ren_fn _) ?_
  intro x hx
  rcases _root_.List.mem_map.mp hx with ⟨g, _, rfl⟩
  exact ops.hη_ren_fn _

theorem η_ren_min_le_g {n : ℕ} (ops : Stage4Ops) (S : standing n)
    {g : ℕ} (hg : g ≤ S.NGammaVal) :
    ops.η_ren_min S ≤ ops.η_ren_g S g :=
  foldr_min_le_of_mem _
    (_root_.List.mem_map.mpr ⟨g, _root_.List.mem_range.mpr (Nat.lt_succ_of_le hg), rfl⟩)

theorem C_lift_max_pos {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    0 < ops.C_lift_max S :=
  lt_of_lt_of_le (ops.hC_lift_fn _) (init_le_foldr_max _ _)

theorem C_lift_g_le_max {n : ℕ} (ops : Stage4Ops) (S : standing n)
    {g : ℕ} (hg : g ≤ S.NGammaVal) :
    ops.C_lift_g S g ≤ ops.C_lift_max S :=
  le_foldr_max_of_mem _
    (_root_.List.mem_map.mpr ⟨g, _root_.List.mem_range.mpr (Nat.lt_succ_of_le hg), rfl⟩)

/-- Generation-`g` tower factor constant `C_tow(0) := 1`,
`C_tow(g + 1) := C_comp (C_tow(g) + C_ren(g))` (Convention 32.18 Stage 4). -/
noncomputable def Ctow {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℕ → ℝ
  | 0 => 1
  | g + 1 => ops.C_comp * (Ctow ops S g + ops.C_ren_g S g)

@[simp] theorem Ctow_zero {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    ops.Ctow S 0 = 1 := rfl

@[simp] theorem Ctow_succ {n : ℕ} (ops : Stage4Ops) (S : standing n) (g : ℕ) :
    ops.Ctow S (g + 1) = ops.C_comp * (ops.Ctow S g + ops.C_ren_g S g) := rfl

theorem one_le_Ctow {n : ℕ} (ops : Stage4Ops) (S : standing n) (g : ℕ) :
    1 ≤ ops.Ctow S g := by
  induction g with
  | zero => exact le_rfl
  | succ g ih =>
    have hcren : 1 ≤ ops.C_ren_g S g := ops.hC_ren_fn _
    have hcomp := ops.hC_comp
    dsimp [Ctow]
    nlinarith

theorem Ctow_mono {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    Monotone (ops.Ctow S) := by
  refine monotone_nat_of_le_succ fun g => ?_
  have h1 := ops.one_le_Ctow S g
  have hcren : 1 ≤ ops.C_ren_g S g := ops.hC_ren_fn _
  have hcomp := ops.hC_comp
  dsimp [Ctow]
  nlinarith

/-- Worst-case scale constant `C^* := max C♯` across `{K^*(g) : g ≤ N_Γ} ∪ mathfrak_K`
(Stage 4). -/
noncomputable def C_star {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  (ops.KStarAll S).CSharp

/-- Worst-case Jacobian determinant lower constant `c^* := min c_iii` across
`{K^*(g) : g ≤ N_Γ} ∪ mathfrak_K` (Stage 4). -/
noncomputable def c_star {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  (ops.KStarAll S).B.c_iii

/-- Worst-case record lower constant `c_Π^* := min c_Π` across
`{K^*(g) : g ≤ N_Γ} ∪ mathfrak_K` (Stage 4). -/
noncomputable def c_Pi_star {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  (ops.KStarAll S).c_Pi

/-- Worst-case pivot lower constant `c_piv^* := min c_piv` across
`{K^*(g) : g ≤ N_Γ} ∪ mathfrak_K` (Stage 4). -/
noncomputable def c_piv_star {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  (ops.KStarAll S).c_piv

theorem one_le_C_star {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    1 ≤ ops.C_star S :=
  (ops.KStarAll S).one_le_CSharp

theorem c_star_mem_Ioc {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    ops.c_star S ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨(ops.KStarAll S).B.c_iii_pos, (ops.KStarAll S).B.c_iii_le_one⟩

/-- Stage 5 upper derivative normalization constant `C_cl := √(n q) · C^*`
(`c87:aux:W7b-tail-disc`, Convention 32.18 Stage 5). -/
noncomputable def C_cl {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  Real.sqrt ((n * S.q : ℕ) : ℝ) * ops.C_star S

/-- Stage 5 `q × q` Jacobian minor lower constant
`c_0^* := c^* / (C(n, q) · (n - q)^{(n - q)/2} · (C^*)^{n - q})`
(`c87:aux:W7b-tail-disc`, Convention 32.18 Stage 5). -/
noncomputable def c_0_star {n : ℕ} (ops : Stage4Ops) (S : standing n) : ℝ :=
  ops.c_star S /
    ((Nat.choose n S.q : ℝ) *
      Real.rpow ((n - S.q : ℕ) : ℝ) (((n - S.q : ℕ) : ℝ) / 2) *
      (ops.C_star S) ^ (n - S.q))

theorem one_le_C_cl {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    1 ≤ ops.C_cl S := by
  have hnq : 1 ≤ n * S.q := Nat.mul_le_mul S.one_le_n S.one_le_q
  have hsqrt : 1 ≤ Real.sqrt ((n * S.q : ℕ) : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
    exact_mod_cast hnq
  unfold C_cl
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ Real.sqrt ((n * S.q : ℕ) : ℝ) * ops.C_star S :=
        mul_le_mul hsqrt (ops.one_le_C_star S) zero_le_one (Real.sqrt_nonneg _)

theorem c_0_star_mem_Ioc {n : ℕ} (ops : Stage4Ops) (S : standing n) :
    ops.c_0_star S ∈ Set.Ioc (0 : ℝ) 1 := by
  have hc_mem := ops.c_star_mem_Ioc S
  have hchoose_pos : 1 ≤ (Nat.choose n S.q : ℝ) := by
    exact_mod_cast Nat.choose_pos S.q_le_n
  have hnq_ge : 1 ≤ ((n - S.q : ℕ) : ℝ) := by
    have : 1 ≤ n - S.q := by have := S.q_lt_n; omega
    exact_mod_cast this
  have hrpow_ge : 1 ≤ Real.rpow ((n - S.q : ℕ) : ℝ) (((n - S.q : ℕ) : ℝ) / 2) :=
    Real.one_le_rpow hnq_ge (by positivity)
  have hpow_ge : 1 ≤ (ops.C_star S) ^ (n - S.q) :=
    one_le_pow₀ (ops.one_le_C_star S)
  have hden_ge : 1 ≤ (Nat.choose n S.q : ℝ) *
      Real.rpow ((n - S.q : ℕ) : ℝ) (((n - S.q : ℕ) : ℝ) / 2) *
      (ops.C_star S) ^ (n - S.q) := by
    have h12 : 1 ≤ (Nat.choose n S.q : ℝ) *
        Real.rpow ((n - S.q : ℕ) : ℝ) (((n - S.q : ℕ) : ℝ) / 2) := by
      nlinarith
    nlinarith
  have hden_pos : 0 < (Nat.choose n S.q : ℝ) *
      Real.rpow ((n - S.q : ℕ) : ℝ) (((n - S.q : ℕ) : ℝ) / 2) *
      (ops.C_star S) ^ (n - S.q) :=
    lt_of_lt_of_le zero_lt_one hden_ge
  refine ⟨div_pos hc_mem.1 hden_pos, ?_⟩
  exact (div_le_self hc_mem.1.le hden_ge).trans hc_mem.2

end Stage4Ops

/-! ### 5. Pre-Stage-6 operator soundness `Stage4Sound` (independent of `V`, `c_{3.4}`, and Stage 7) -/

/-- Soundness of the near-identity composition constant `C_comp ≥ 1`
(`c87:aux:W7b-near-id-comp` (b)–(c)). -/
def IsNearIdCompConst (n T : ℕ) (C_comp : ℝ) : Prop :=
  ∀ {ρ s : ℝ}, 0 < ρ → s ∈ Set.Ioc (0 : ℝ) 1 →
  ∀ {f G : Cn n → Cn n}, Differentiable ℂ f → Differentiable ℂ G →
    CTnorm T (closedPolydiscR n ρ) (G - _root_.id) ≤ s →
    CTnorm T (closedPolydiscR n ρ) (f ∘ G) ≤
      C_comp * CTnorm T (closedPolydiscR n (ρ + s)) f

/-- Near-identity composition inequality `(c)` of `c87:aux:W7b-near-id-comp`:
`‖F ∘ G - id‖_{C^T(P̄_ρ)} ≤ ‖G - id‖_{C^T(P̄_ρ)} + C_comp ‖F - id‖_{C^T(P̄_{ρ+s})}`. -/
theorem IsNearIdCompConst.comp_sub_id {n T : ℕ} {C_comp : ℝ}
    (hcomp : IsNearIdCompConst n T C_comp)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    {F G : Cn n → Cn n} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hG_le : CTnorm T (closedPolydiscR n ρ) (G - _root_.id) ≤ s) :
    CTnorm T (closedPolydiscR n ρ) (F ∘ G - _root_.id) ≤
      CTnorm T (closedPolydiscR n ρ) (G - _root_.id) +
        C_comp * CTnorm T (closedPolydiscR n (ρ + s)) (F - _root_.id) := by
  have hsplit : F ∘ G - _root_.id = ((F - _root_.id) ∘ G) + (G - _root_.id) := by
    funext z
    change F (G z) - z = (F (G z) - G z) + (G z - z)
    abel
  have hfG : Differentiable ℂ ((F - _root_.id) ∘ G) :=
    (hF.sub differentiable_id).comp hG
  have hGid : Differentiable ℂ (G - _root_.id) :=
    hG.sub differentiable_id
  rw [hsplit]
  have htri := CTnorm_add_le (T := T) (isCompact_closedPolydiscR ρ) hfG hGid
  have hb := hcomp hρ hs (hF.sub differentiable_id) hG hG_le
  linarith

/-- Soundness of the point-lift constant `C_lift_fn` (`c87:aux:W7b-lift`). -/
def IsLiftConst {n : ℕ} (S : standing n) (C_lift_fn : ConstPackage → ℝ) : Prop :=
  ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    {z₀' : Cn n} (hz₀U : z₀' ∈ S.U₀) (hz₀f : z₀' ∈ frontier S.Ω)
    {g : ℕ} {P : ConstPackage} {Ctow C_E_star κ_star : ℝ} {Λ_d : _root_.List ℝ}
    (T₀ : Tower (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f) g P Ctow C_E_star κ_star Λ_d)
    {z' : Cn n},
    C_lift_fn P * Real.rpow δ₀ (1 / 4) < 1 →
    ‖z' - z₀'‖ <
      Real.rpow ((S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).delta (seqPlus S.T Λ_d)) (1 / 2) →
    ∀ idx : Fin (n - S.q + 1),
      supNorm ((T₀.sys idx).ψInv z') ≤
        C_lift_fn P *
          Real.rpow ((S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4)

/-- Pre-Stage-6 output bundle of Lemma 32.8 (`c87:aux:W7b-renormalize`) for a single tracked system
`sys` shifted to `w₀` with `|w₀|_∞ ≤ η` and `sys.ψ w₀ = S'_pt.z₀'`. -/
structure RenStepCoreOut {n : ℕ} {S_pt : StandingData n} (S'_pt : StandingData n)
    (R' : ℝ) (K_out : ConstPackage) {R : ℝ} {K : ConstPackage} {p μ : ℕ}
    (sys : Tracked R S_pt K p μ) (w₀ : Cn n) (C_ren η : ℝ) where
  /-- Renormalized pre-tracked system `Θ^* ℬ_μ` on `P_{R'}` at `z' = S'_pt.z₀'`. -/
  pre : PreTrackedNoIvX R' S'_pt K_out p μ
  /-- Multitype is unchanged: `pre.Λ = sys.Λ`. -/
  pre_Λ : pre.Λ = sys.Λ
  /-- Record `Π` is unchanged: `pre.κ = sys.κ`. -/
  pre_Pi : pre.κ = sys.κ
  /-- At initial dimension `μ = 1`, subweight clause `(x)` holds automatically. -/
  satX_one : μ = 1 → pre.SatisfiesX
  /-- Upper-triangular polynomial biholomorphism `Θ` and its polynomial inverse `ΘInv`. -/
  Θ : Cn n → Cn n
  ΘInv : Cn n → Cn n
  Θ_poly : IsHolPolyMap Θ
  ΘInv_poly : IsHolPolyMap ΘInv
  Θ_leftInv : Function.LeftInverse ΘInv Θ
  Θ_rightInv : Function.RightInverse ΘInv Θ
  Θ_upper : IsUpperTriangularMap Θ
  Θ_trans : IsTailTranslationFrom μ Θ
  Θ_zero : Θ 0 = w₀
  Θ_norm : CTnorm S_pt.T (closedPolydiscR n 4) (Θ - _root_.id) ≤ C_ren * η
  ΘInv_norm : CTnorm S_pt.T (closedPolydiscR n 4) (ΘInv - _root_.id) ≤ C_ren * η
  /-- Chart composition `pre.ψ = sys.ψ ∘ Θ`. -/
  pre_ψ : pre.ψ = sys.ψ ∘ Θ
  /-- Active defining/auxiliary functions are pulled back without rescaling on `P_{R'}`. -/
  pre_rSys : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ)) →
    ∀ z ∈ polydiscR n R', pre.rSys i z = sys.rSys i (Θ z)

/-- Soundness of the renormalization operators `(F_ren, C_ren, η_ren)` (`c87:aux:W7b-renormalize`,
independent of Stage-6 `(V, c_{3.4})`). -/
def IsRenormalizeOps {n : ℕ} (S : standing n)
    (Fren : ConstPackage → ConstPackage) (C_ren_fn η_ren_fn : ConstPackage → ℝ) : Prop :=
  ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    {z₀' : Cn n} (hz₀U : z₀' ∈ S.U₀) (hz₀f : z₀' ∈ frontier S.Ω)
    {R R' : ℝ} {K : ConstPackage} {p μ : ℕ}
    (sys : Tracked R (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f) K p μ)
    {w₀ : Cn n} {η : ℝ},
    δ₀ ≤ deltaSix n S.q S.T K.B →
    1 < R →
    0 ≤ η →
    η ≤ η_ren_fn K →
    supNorm w₀ ≤ η →
    ∀ (hz'U : sys.ψ w₀ ∈ S.U₀) (hz'f : sys.ψ w₀ ∈ frontier S.Ω),
    1 ≤ R' →
    R' ≤ R - C_ren_fn K * η →
    Nonempty (RenStepCoreOut
      (S.toStandingData hδ₀_pos hδ₀_lt (sys.ψ w₀) hz'U hz'f)
      R' (Fren K) sys w₀ (C_ren_fn K) η)

/-- Threshold-specific pre-Stage-6 initial-system soundness at threshold `δ_init_thr`
(`c87:aux:W7b-initial` Steps 1–5 on `Ū₁ ∩ bΩ`). -/
def IsInitialStage4At {n : ℕ} (S : standing n) (st3 : Stage3Data S) (K₁ : ConstPackage)
    (δ_init_thr : ℝ) : Prop :=
  ∀ {z₀' : Cn n} (hz₀' : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
    δ₀ ≤ δ_init_thr →
    δ₀ ≤ st3.r₀ ^ 4 →
    ∃ pre : PreTrackedNoIvX 2
        (S.toStandingData hδ₀_pos hδ₀_lt z₀' (st3.closedBall_U₁_sub hz₀'.1) hz₀'.2) K₁ 0 1,
      pre.SatisfiesX ∧
      pre.Λ = [1] ∧
      pre.ψ = st3.ψ₁ z₀' ∧
      pre.ψInv = st3.ψ₁Inv z₀' ∧
      pre.κ = st3.r₀ ∧
      pre.M = fun _ => st3.r₀

/-- Stage-4 initial-package soundness (`c87:aux:W7b-initial`, independent of `V` and `c_{3.4}`). -/
def IsInitialStage4 {n : ℕ} (S : standing n) (st3 : Stage3Data S) (K₁ : ConstPackage) : Prop :=
  ∃ δ_init_core : ℝ, 0 < δ_init_core ∧ IsInitialStage4At S st3 K₁ δ_init_core

/-- Pre-Stage-6 output bundle of Theorem 7.3 (`c87:thm:7.3` Steps 1–11 & 13–14, omitting only
Step 12 `tailDisc`). -/
structure ExtStepCoreOut {n : ℕ} {S_pt : StandingData n} {R₀ : ℝ} (R : ℝ)
    (K_out : ConstPackage) {K : ConstPackage} {p v : ℕ} (hv : v ≤ n - S_pt.q)
    (sys : Tracked R₀ S_pt K p v) (κ_min C_E : ℝ) where
  /-- Proposition 5.3 crossing index `i₀` and bound `i₀ + 1 < candCount`. -/
  i₀ : Fin (sys.toSec5Standing hv).candCount
  hi_succ : i₀.val + 1 < (sys.toSec5Standing hv).candCount
  /-- Crossing-index property `IsProp53Crossing` for `sys.toSec5Standing hv`. -/
  crossing : IsProp53Crossing (sys.toSec5Standing hv) i₀ hi_succ
  /-- New rank `p_{v+1}` (`p` or `p + 1`). -/
  pPlus : ℕ
  /-- Extended pre-tracked system `ℬ_{v+1}` on `P_R` with package `K_out = F_{7.3}(K)`. -/
  pre : PreTrackedNoIvX R S_pt K_out pPlus (v + 1)
  /-- Clause `(x)` holds with `C_x = 1` (`c87:thm:7.3` Step 13). -/
  satX : pre.SatisfiesX
  /-- Extended multitype `Λ_{v+1} = (Λ_v, λ^{i₀})`. -/
  pre_Λ : pre.Λ = sys.Λ ++ [(sys.toSec5Standing hv).candLam i₀]
  /-- Step-6 dilation constant `κ ∈ [κ(n, T, K), 1]` (`(E1)`). -/
  κ : ℝ
  κ_mem : κ ∈ Set.Icc κ_min 1
  /-- Polynomial transition map `E : ℂⁿ → ℂⁿ` and its polynomial inverse `EInv` (`(E1)`). -/
  E : Cn n → Cn n
  EInv : Cn n → Cn n
  E_poly : IsHolPolyMap E
  EInv_poly : IsHolPolyMap EInv
  E_leftInv : Function.LeftInverse EInv E
  E_rightInv : Function.RightInverse EInv E
  E_zero : E 0 = 0
  /-- `(E1)` Chart composition `ψ_{v+1} = ψ_v ∘ E`. -/
  pre_ψ : pre.ψ = sys.ψ ∘ E
  /-- `(E1)` Head diagonal scaling `E_j(z) = (γ κ)^{1/λ_j} z_j` for `j < v`. -/
  E_head :
    let γ := (S_pt.delta (sys.Λ ++ [(sys.toSec5Standing hv).candLam ⟨i₀.val + 1, hi_succ⟩])) ^
      (S_pt.T ^ (n - 1))
    ∀ (j : Fin n), j.val < v → ∀ z : Cn n,
      E z j = (Real.rpow (γ * κ) (listRecip n sys.Λ j) : ℂ) * z j
  /-- `(E1)` Tail coordinate dependence on `(z_{v+1}, …, z_n)` (`0`-based `v ≤ j.val`). -/
  E_tail : ∀ (j : Fin n) (hj : v ≤ j.val),
    DependsOnTailFrom ⟨v, Nat.lt_of_le_of_lt hj j.isLt⟩ (fun z => E z j)
  /-- `(E1)` Norm bound `‖E‖_{C^T(P̄_4)} ≤ C_E(n, T, K) γ^{1/T}`. -/
  E_norm :
    let γ := (S_pt.delta (sys.Λ ++ [(sys.toSec5Standing hv).candLam ⟨i₀.val + 1, hi_succ⟩])) ^
      (S_pt.T ^ (n - 1))
    CTnorm S_pt.T (closedPolydiscR n 4) E ≤ C_E * Real.rpow γ (1 / (S_pt.T : ℝ))
  /-- `(E1)` Polydisc image inclusion `E(P̄_2) ⊆ P_{1/2}`. -/
  E_mapsTo : Set.MapsTo E (closedPolydiscR n 2) (polydiscR n (1 / 2))
  /-- `(E2)` Function rescaling and record relation on `P_R`. -/
  tw3 :
    let γ := (S_pt.delta (sys.Λ ++ [(sys.toSec5Standing hv).candLam ⟨i₀.val + 1, hi_succ⟩])) ^
      (S_pt.T ^ (n - 1))
    IsTowerLinkTW3 R p v sys.Λ sys.rSys pre.rSys sys.Pi pre.κ E γ κ

namespace ExtStepCoreOut

variable {n : ℕ} {S_pt : StandingData n} {R₀ R : ℝ} {K K_out : ConstPackage}
  {p v : ℕ} {hv : v ≤ n - S_pt.q} {sys : Tracked R₀ S_pt K p v} {κ_min C_E : ℝ}

/-- Selected weight `λ_{v+1} := λ^{i₀}`. -/
noncomputable def lamNext (out : ExtStepCoreOut R K_out hv sys κ_min C_E) : ℝ :=
  (sys.toSec5Standing hv).candLam out.i₀

/-- Successor candidate weight `λ^{i₀+1}` forming `Λ_v^next`. -/
noncomputable def lamSucc (out : ExtStepCoreOut R K_out hv sys κ_min C_E) : ℝ :=
  (sys.toSec5Standing hv).candLam ⟨out.i₀.val + 1, out.hi_succ⟩

/-- Scale `γ = δ((Λ_v, λ^{i₀+1}))^{T^{n-1}}`. -/
noncomputable def γ (out : ExtStepCoreOut R K_out hv sys κ_min C_E) : ℝ :=
  (S_pt.delta (sys.Λ ++ [out.lamSucc])) ^ (S_pt.T ^ (n - 1))

/-- `(E3)` / `(TW4)` holds directly from `out.crossing`. -/
theorem toTW4 (out : ExtStepCoreOut R K_out hv sys κ_min C_E) :
    IsTowerLinkTW4 S_pt sys.Λ out.lamNext out.lamSucc out.γ where
  mem_GammaT := out.crossing.2.2.2.1
  lam_lt := out.crossing.2.2.2.2.2.2.2.1
  lam_le_T := out.crossing.2.2.2.2.2.2.2.2.1
  γ_eq := rfl

/-- Fresh-link `(TW2)` holds at every generation `g` with `0 ≤ Ctow`, `C_E ≤ C_E_star`, and
`κ_star ≤ κ_min` (`c87:aux:W7b-fresh-link`). -/
theorem toTW2 (out : ExtStepCoreOut R K_out hv sys κ_min C_E) (N g : ℕ)
    {Ctow C_E_star κ_star : ℝ} (hCtow : 0 ≤ Ctow) (hCE : C_E ≤ C_E_star)
    (hκ : κ_star ≤ κ_min) :
    IsTowerLinkTW2 N S_pt.T g v Ctow C_E_star κ_star sys.Λ
      sys.ψ out.pre.ψ out.E out.E out.EInv
      _root_.id _root_.id _root_.id _root_.id out.γ out.κ := by
  have hid_sub : (_root_.id - _root_.id : Cn n → Cn n) = 0 := sub_self _root_.id
  have hγ_mem := out.toTW4.γ_mem_Ioo
  exact
    { ψ_comp := out.pre_ψ
      H_fact := rfl
      H_zero := out.E_zero
      H_mapsTo := fun z hz j =>
        lt_of_lt_of_le (out.E_mapsTo hz j) (half_le_towerImgRadius N g)
      E_poly := out.E_poly
      E_inv_poly := out.EInv_poly
      E_leftInv := out.E_leftInv
      E_rightInv := out.E_rightInv
      E_zero := out.E_zero
      E_head := out.E_head
      E_tail := out.E_tail
      E_norm := out.E_norm.trans
        (mul_le_mul_of_nonneg_right hCE (Real.rpow_nonneg hγ_mem.1.le _))
      γ_mem := hγ_mem
      κ_mem := ⟨hκ.trans out.κ_mem.1, out.κ_mem.2⟩
      Θ_L_poly := IsHolPolyMap.id
      Θ_L_inv_poly := IsHolPolyMap.id
      Θ_L_leftInv := fun _ => rfl
      Θ_L_rightInv := fun _ => rfl
      Θ_R_poly := IsHolPolyMap.id
      Θ_R_inv_poly := IsHolPolyMap.id
      Θ_R_leftInv := fun _ => rfl
      Θ_R_rightInv := fun _ => rfl
      Θ_L_upper := IsUpperTriangularMap.id
      Θ_R_upper := IsUpperTriangularMap.id
      Θ_L_trans := IsTailTranslationFrom.id v
      Θ_R_trans := IsTailTranslationFrom.id (v + 1)
      Θ_L_norm := by rw [hid_sub, CTnorm_zero]; exact mul_nonneg hCtow (sq_nonneg _)
      Θ_L_inv_norm := by rw [hid_sub, CTnorm_zero]; exact mul_nonneg hCtow (sq_nonneg _)
      Θ_R_norm := by rw [hid_sub, CTnorm_zero]; exact mul_nonneg hCtow (pow_nonneg hγ_mem.1.le 3)
      Θ_R_inv_norm := by
        rw [hid_sub, CTnorm_zero]; exact mul_nonneg hCtow (pow_nonneg hγ_mem.1.le 3) }

end ExtStepCoreOut

/-- Threshold-specific pre-Stage-6 one-step extension soundness at package `K` and threshold `δ_thr`
(`c87:thm:7.3` Steps 1–11 & 13–14). -/
def IsThm73OpsAt {n : ℕ} (S : standing n)
    (F73 : ConstPackage → ConstPackage) (κ_fn C_E_fn : ConstPackage → ℝ)
    (K : ConstPackage) (δ_thr : ℝ) : Prop :=
  ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    {z₀' : Cn n} (hz₀U : z₀' ∈ S.U₀) (hz₀f : z₀' ∈ frontier S.Ω)
    {R₀ R : ℝ} {p v : ℕ} (hv : v ≤ n - S.q)
    (sys : Tracked R₀ (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f) K p v),
    R ∈ Set.Icc (1 : ℝ) 2 →
    δ₀ ≤ deltaSix n S.q S.T K.B →
    δ₀ ≤ δ_thr →
    Nonempty (ExtStepCoreOut R (F73 K) hv sys (κ_fn K) (C_E_fn K))

/-- Stage-4 one-step extension soundness (`c87:thm:7.3` Steps 1–11 & 13–14, independent of `V` and
`c_{3.4}`). -/
def IsThm73Ops {n : ℕ} (S : standing n)
    (F73 : ConstPackage → ConstPackage) (κ_fn C_E_fn : ConstPackage → ℝ) : Prop :=
  ∃ δ_73_core : ConstPackage → ℝ,
    (∀ K : ConstPackage, 0 < δ_73_core K) ∧
    ∀ K : ConstPackage, IsThm73OpsAt S F73 κ_fn C_E_fn K (δ_73_core K)

/-- Non-circular Stage-4 soundness bundle for `ops : Stage4Ops` over `st3 : Stage3Data S`
(Convention 32.18 Stage 4; depends solely on Stages 1–4, before `V`, `c_{3.4}`, or `δ₀^*`). -/
structure Stage4Sound {n : ℕ} (S : standing n) (st3 : Stage3Data S) (ops : Stage4Ops) : Prop where
  /-- Near-identity composition soundness for `ops.C_comp` (`c87:aux:W7b-near-id-comp`). -/
  comp_sound : IsNearIdCompConst n S.T ops.C_comp
  /-- Nearby-point lift soundness for `ops.C_lift_fn` (`c87:aux:W7b-lift`). -/
  lift_sound : IsLiftConst S ops.C_lift_fn
  /-- Renormalization soundness for `(ops.Fren, ops.C_ren_fn, ops.η_ren_fn)`
  (`c87:aux:W7b-renormalize`). -/
  ren_sound : IsRenormalizeOps S ops.Fren ops.C_ren_fn ops.η_ren_fn
  /-- Initial-system soundness for `ops.K₁` (`c87:aux:W7b-initial` Steps 1–5). -/
  init_sound : IsInitialStage4 S st3 ops.K₁
  /-- One-step extension soundness for `(ops.F73, ops.κ_fn, ops.C_E_fn)` (`c87:thm:7.3`). -/
  ext_sound : IsThm73Ops S ops.F73 ops.κ_fn ops.C_E_fn

/-! ### 6. Stage 6: Prefix `ConstantOrderUpToStage6` (for `c87:aux:W7b-initial` and `c87:thm:7.3`) -/

/-- Stages 1–6 of Convention 32.18 (`c87:aux:W7b-order`), fixing Stage 3 (`U₁, r₀`, degree-`≤ T`
shear), Stage 4 worst-case packages (`K^*(g), mathfrak_K, K^*`) with pre-Stage-6 operator soundness
`Stage4Sound`, Stage 5 normalization class `(C_cl, c_0^*)`, and Stage 6 Theorem 3.4 neighborhood
`V = V' ∩ U₁` and constant `c_{3.4} > 0` before any `δ₀`-threshold is chosen. -/
structure ConstantOrderUpToStage6 {n : ℕ} (S : standing n) extends Stage3Data S where
  /-- Stage 4 step operators and constants. -/
  ops : Stage4Ops
  /-- Pre-Stage-6 mathematical soundness of `ops`. -/
  h4 : Stage4Sound S toStage3Data ops
  /-- Stage 6 open neighbourhood `V' ∋ z₀` supplied by `c87:aux:W6-thm34-uniform`. -/
  V' : Set (Cn n)
  /-- `V'` is open in `ℂⁿ`. -/
  isOpen_V' : IsOpen V'
  /-- `z₀ ∈ V'`. -/
  z₀_mem_V' : S.z₀ ∈ V'
  /-- Stage 6 Theorem 3.4 contact constant `c_{3.4} > 0`. -/
  c34 : ℝ
  /-- `0 < c_{3.4}`. -/
  hc34_pos : 0 < c34
  /-- Uniform Theorem 3.4 lower bound on `V' ∩ bΩ` for the Stage-5 normalization class
  `(ops.C_cl S, ops.c_0_star S)` (`c87:thm:3.4`, `c87:aux:W6-thm34-uniform`), guarded by `BddAbove`
  so `Real.sSup` never evaluates at an unbounded image (directly implied by `W6.thm34Uniform`'s
  `ℝ≥0∞` supremum). -/
  thm34_est :
    ∀ {ζ : Cn n}, ζ ∈ V' ∩ frontier S.Ω →
    ∀ {σ : ℝ}, σ ∈ Set.Ioc (0 : ℝ) 1 →
    ∀ {g : Cn S.q → Cn n},
      IsNormalizedManifold σ g (ops.C_cl S) (ops.c_0_star S) →
      Set.MapsTo g (Metric.ball (0 : Cn S.q) σ) S.U₀ →
      g 0 = ζ →
      BddAbove ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ) →
      c34 * σ ^ S.T₀ ≤ sSup ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ)

namespace ConstantOrderUpToStage6

variable {n : ℕ} {S : standing n}

/-- Construct `ConstantOrderUpToStage6 S` directly from the `ℝ≥0∞`-supremum form of
`Catlin.C87.W6.thm34Uniform` (`c87:aux:W6-thm34-uniform`). -/
def ofThm34ENNReal (st3 : Stage3Data S) (ops : Stage4Ops)
    (h4 : Stage4Sound S st3 ops) {rad c34 : ℝ} (hrad : 0 < rad) (hc34 : 0 < c34)
    (hext :
      ∀ {ζ : Cn n}, ζ ∈ Metric.ball S.z₀ rad ∩ frontier S.Ω →
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {g : Cn S.q → Cn n},
        IsNormalizedManifold σ g (ops.C_cl S) (ops.c_0_star S) →
        Set.MapsTo g (Metric.ball (0 : Cn S.q) σ) S.U₀ →
        g 0 = ζ →
        ENNReal.ofReal (c34 * σ ^ S.T₀) ≤
          ⨆ u ∈ Metric.ball (0 : Cn S.q) σ, ENNReal.ofReal |S.r (g u)|) :
    ConstantOrderUpToStage6 S where
  toStage3Data := st3
  ops := ops
  h4 := h4
  V' := Metric.ball S.z₀ rad
  isOpen_V' := Metric.isOpen_ball
  z₀_mem_V' := Metric.mem_ball_self hrad
  c34 := c34
  hc34_pos := hc34
  thm34_est := by
    intro ζ hζ σ hσ g hnorm hmaps hg0 hbdd
    let img := (fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ
    have h0_mem : (0 : Cn S.q) ∈ Metric.ball (0 : Cn S.q) σ := Metric.mem_ball_self hσ.1
    have hsup_nn : 0 ≤ sSup img :=
      (abs_nonneg (S.r (g 0))).trans (le_csSup hbdd ⟨0, h0_mem, rfl⟩)
    have hiSup_le : (⨆ u ∈ Metric.ball (0 : Cn S.q) σ, ENNReal.ofReal |S.r (g u)|) ≤
        ENNReal.ofReal (sSup img) :=
      iSup₂_le fun u hu => ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨u, hu, rfl⟩)
    exact (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp ((hext hζ hσ hnorm hmaps hg0).trans hiSup_le)

/-- Construct `ConstantOrderUpToStage6 S` directly from `Stage3Data S`, `Stage4Ops`,
`Stage4Sound`, and `interfaceW7a` (`c87:aux:W6-thm34-uniform` applied once at `(C_cl, c_0^*)`). -/
noncomputable def ofInterfaceW7a (st3 : Stage3Data S) (ops : Stage4Ops)
    (h4 : Stage4Sound S st3 ops) (hI : interfaceW7a) :
    ConstantOrderUpToStage6 S :=
  let h34 := hI.thm34_standing S (ops.one_le_C_cl S) (ops.c_0_star_mem_Ioc S)
  let hspec1 := Classical.choose_spec h34
  let hspec2 := Classical.choose_spec hspec1
  ofThm34ENNReal st3 ops h4 hspec2.1 hspec2.2.1 hspec2.2.2.2

/-- Stage 6 open neighbourhood `V := V' ∩ U₁` of `z₀` (Convention 32.18 Stage 6). -/
def V (st6 : ConstantOrderUpToStage6 S) : Set (Cn n) :=
  st6.V' ∩ st6.U₁

theorem isOpen_V (st6 : ConstantOrderUpToStage6 S) : IsOpen st6.V :=
  st6.isOpen_V'.inter st6.isOpen_U₁

theorem z₀_mem_V (st6 : ConstantOrderUpToStage6 S) : S.z₀ ∈ st6.V :=
  ⟨st6.z₀_mem_V', st6.z₀_mem_U₁⟩

theorem V_subset_V' (st6 : ConstantOrderUpToStage6 S) : st6.V ⊆ st6.V' :=
  Set.inter_subset_left

theorem V_subset_U₁ (st6 : ConstantOrderUpToStage6 S) : st6.V ⊆ st6.U₁ :=
  Set.inter_subset_right

theorem V_subset_closedBall_U₁ (st6 : ConstantOrderUpToStage6 S) :
    st6.V ⊆ Metric.closedBall S.z₀ st6.rad_U₁ :=
  st6.V_subset_U₁.trans st6.U₁_subset_closedBall

theorem V_subset_U₀ (st6 : ConstantOrderUpToStage6 S) : st6.V ⊆ S.U₀ :=
  st6.V_subset_U₁.trans st6.U₁_subset_U₀

theorem exists_ball_subset_V (st6 : ConstantOrderUpToStage6 S) :
    ∃ r_V : ℝ, 0 < r_V ∧ Metric.ball S.z₀ r_V ⊆ st6.V :=
  Metric.isOpen_iff.mp st6.isOpen_V S.z₀ st6.z₀_mem_V

theorem thm34_est_on_V (st6 : ConstantOrderUpToStage6 S)
    {ζ : Cn n} (hζ : ζ ∈ st6.V ∩ frontier S.Ω)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) {g : Cn S.q → Cn n}
    (hnorm : IsNormalizedManifold σ g (st6.ops.C_cl S) (st6.ops.c_0_star S))
    (hmaps : Set.MapsTo g (Metric.ball (0 : Cn S.q) σ) S.U₀) (hg0 : g 0 = ζ)
    (hbdd : BddAbove ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ)) :
    st6.c34 * σ ^ S.T₀ ≤ sSup ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ) :=
  st6.thm34_est ⟨st6.V_subset_V' hζ.1, hζ.2⟩ hσ hnorm hmaps hg0 hbdd

/-- Convenience projections of Stage-4/5 constants onto `st6`. -/
noncomputable abbrev K_mu (st6 : ConstantOrderUpToStage6 S) (m : ℕ) : ConstPackage :=
  st6.ops.K_mu m
noncomputable abbrev KStar (st6 : ConstantOrderUpToStage6 S) (g : ℕ) : ConstPackage :=
  st6.ops.KStar S g
abbrev frakK (st6 : ConstantOrderUpToStage6 S) : Set ConstPackage :=
  st6.ops.frakK S
noncomputable abbrev frakKList (st6 : ConstantOrderUpToStage6 S) : _root_.List ConstPackage :=
  st6.ops.frakKList S
noncomputable abbrev KStarAll (st6 : ConstantOrderUpToStage6 S) : ConstPackage :=
  st6.ops.KStarAll S
noncomputable abbrev κ_star (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.κ_star S
noncomputable abbrev C_E_star (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.C_E_star S
noncomputable abbrev C_ren_g (st6 : ConstantOrderUpToStage6 S) (g : ℕ) : ℝ :=
  st6.ops.C_ren_g S g
noncomputable abbrev η_ren_g (st6 : ConstantOrderUpToStage6 S) (g : ℕ) : ℝ :=
  st6.ops.η_ren_g S g
noncomputable abbrev C_lift_g (st6 : ConstantOrderUpToStage6 S) (g : ℕ) : ℝ :=
  st6.ops.C_lift_g S g
noncomputable abbrev C_ren_max (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.C_ren_max S
noncomputable abbrev η_ren_min (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.η_ren_min S
noncomputable abbrev C_lift_max (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.C_lift_max S
noncomputable abbrev Ctow (st6 : ConstantOrderUpToStage6 S) (g : ℕ) : ℝ :=
  st6.ops.Ctow S g
noncomputable abbrev C_star (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.C_star S
noncomputable abbrev c_star (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.c_star S
noncomputable abbrev c_Pi_star (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.c_Pi_star S
noncomputable abbrev c_piv_star (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.c_piv_star S
noncomputable abbrev C_cl (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.C_cl S
noncomputable abbrev c_0_star (st6 : ConstantOrderUpToStage6 S) : ℝ :=
  st6.ops.c_0_star S

theorem frakK_dominates_KStarAll (st6 : ConstantOrderUpToStage6 S)
    {K : ConstPackage} (hK : K ∈ st6.frakK) :
    K.Dominates st6.KStarAll :=
  st6.ops.frakK_dominates_KStarAll S hK

theorem F73_frakK_dominates_KStarAll (st6 : ConstantOrderUpToStage6 S)
    {K : ConstPackage} (hK : K ∈ st6.frakK) :
    (st6.ops.F73 K).Dominates st6.KStarAll :=
  st6.ops.F73_frakK_dominates_KStarAll S hK

/-- Standing data at any boundary point `z₀' ∈ V ∩ bΩ` and scale `δ₀ ∈ (0, 1)`. -/
noncomputable abbrev standingDataAt (st6 : ConstantOrderUpToStage6 S)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    (z₀' : Cn n) (hzV : z₀' ∈ st6.V) (hzf : z₀' ∈ frontier S.Ω) : StandingData n :=
  S.toStandingData hδ₀_pos hδ₀_lt z₀' (st6.V_subset_U₀ hzV) hzf

/-- Tail-disc contact specification (`c87:aux:W7b-tail-disc`) on `st6.V ∩ bΩ` at threshold `δ_tail`:
every `PreTrackedNoIvX` system with package dominated by `st6.KStarAll` satisfies `SatisfiesIv`
whenever `δ₀ ≤ δ_tail`. -/
def IsTailDiscAt (st6 : ConstantOrderUpToStage6 S) (δ_tail : ℝ) : Prop :=
  ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
    δ₀ ≤ δ_tail →
    ∀ {z₀' : Cn n} (hzV : z₀' ∈ st6.V) (hzf : z₀' ∈ frontier S.Ω)
      {R : ℝ} {P : ConstPackage} {p μ : ℕ}
      (pre : PreTrackedNoIvX R (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf) P p μ),
      P.Dominates st6.KStarAll →
      pre.SatisfiesIv

/-- Repaired Theorem 7.3 (`c87:thm:7.3`): given `st6 : ConstantOrderUpToStage6 S`, a
tail-disc threshold `δ_tail > 0` satisfying `st6.IsTailDiscAt δ_tail`, and any package `K` with
`K.Dominates st6.KStarAll` and `(st6.ops.F73 K).Dominates st6.KStarAll`, there exists `δ_73 > 0`
such that for all `δ₀ ∈ (0, δ_73] ∩ (0, 1)`, `z₀' ∈ st6.V ∩ bΩ`, `v ≤ n - S.q`, and `R ∈ [1, 2]`,
every tracked system `sys` on `P_{R₀}` extends to a full `Tracked` system on `P_R` with package
`st6.ops.F73 K` together with `(E1)`–`(E3)`. -/
theorem exists_thm73_step (st6 : ConstantOrderUpToStage6 S)
    {δ_tail : ℝ} (hδ_tail_pos : 0 < δ_tail) (htail : st6.IsTailDiscAt δ_tail)
    {K : ConstPackage} (_hK : K.Dominates st6.KStarAll)
    (hK_out : (st6.ops.F73 K).Dominates st6.KStarAll) :
    ∃ δ_73 : ℝ, 0 < δ_73 ∧
      ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
        δ₀ ≤ δ_73 →
        ∀ {z₀' : Cn n} (hzV : z₀' ∈ st6.V) (hzf : z₀' ∈ frontier S.Ω)
          {R₀ R : ℝ} {p v : ℕ} (hv : v ≤ n - S.q)
          (sys : Tracked R₀ (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf) K p v),
          R ∈ Set.Icc (1 : ℝ) 2 →
          ∃ (out : ExtStepCoreOut R (st6.ops.F73 K) hv sys
              (st6.ops.κ_fn K) (st6.ops.C_E_fn K)),
            out.pre.SatisfiesIv ∧
            Nonempty (Tracked R (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf)
              (st6.ops.F73 K) out.pPlus (v + 1)) := by
  obtain ⟨δ_core, hδ_core_pos, hext⟩ := st6.h4.ext_sound
  refine ⟨min (deltaSix n S.q S.T K.B) (min (δ_core K) δ_tail),
    lt_min (deltaSix_pos S.one_le_n S.one_le_q S.one_le_T K.B)
      (lt_min (hδ_core_pos K) hδ_tail_pos), ?_⟩
  intro δ₀ hδ₀_pos hδ₀_lt hδ₀_le z₀' hzV hzf R₀ R p v hv sys hR
  have hδ6 : δ₀ ≤ deltaSix n S.q S.T K.B := hδ₀_le.trans (min_le_left _ _)
  have hδc : δ₀ ≤ δ_core K :=
    (hδ₀_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδt : δ₀ ≤ δ_tail :=
    (hδ₀_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨out⟩ := hext K hδ₀_pos hδ₀_lt (st6.V_subset_U₀ hzV) hzf hv sys hR hδ6 hδc
  have hiv : out.pre.SatisfiesIv := htail hδ₀_pos hδ₀_lt hδt hzV hzf out.pre hK_out
  exact ⟨out, hiv, ⟨out.pre.toTracked hiv out.satX⟩⟩

end ConstantOrderUpToStage6

/-! ### 7. Stage 7: `Stage7Thresholds`, `Stage7Sound`, and `Catlin.C87.W7b.constantOrder` -/

/-- Auxiliary bundle of the step-specific positive thresholds entering Stage 7 of
Convention 32.18 (beyond the explicit algebraic bounds and `deltaSix`). -/
structure Stage7Thresholds where
  /-- Initial-system threshold `δ_init > 0` (`c87:aux:W7b-initial`). -/
  δ_init : ℝ
  /-- `0 < δ_init`. -/
  hδ_init_pos : 0 < δ_init
  /-- Tail-disc threshold `δ_tail > 0` (depends on `c_{3.4}`, `c87:aux:W7b-tail-disc`). -/
  δ_tail : ℝ
  /-- `0 < δ_tail`. -/
  hδ_tail_pos : 0 < δ_tail
  /-- One-step extension threshold `δ_{7.3}(K) > 0` (`c87:thm:7.3`, incorporating `δ_{7.2}` and
  `min(ε₁, ε₂)²`). -/
  δ_73 : ConstPackage → ℝ
  /-- `0 < δ_{7.3}(K)` for every `K`. -/
  hδ_73_pos : ∀ K : ConstPackage, 0 < δ_73 K
  /-- Subweight-violation transfer threshold `δ_tr(g) > 0` (`c87:aux:W7b-transfer`). -/
  δ_tr : ℕ → ℝ
  /-- `0 < δ_tr(g)` for every `g`. -/
  hδ_tr_pos : ∀ g : ℕ, 0 < δ_tr g
  /-- Order-`0` constant `C_{6.3} > 0` of Proposition 6.3 used in Theorem 8.2 (`C_{6.3} δ₀ ≤ 1/2`). -/
  C_63 : ℝ
  /-- `0 < C_{6.3}`. -/
  hC_63_pos : 0 < C_63

/-- Non-circular Stage-7 soundness specification for `thr : Stage7Thresholds` over
`st6 : ConstantOrderUpToStage6 S` (Convention 32.18 Stage 7; evaluated before `δ₀^*` is chosen):
links `thr.δ_init`, `thr.δ_73` (on `st6.frakK`), `thr.δ_tail` (`c87:aux:W7b-tail-disc`),
`thr.δ_tr` (`c87:aux:W7b-transfer` + `c87:lem:5.1`), and `thr.C_63` (`c87:prop:6.3` at order `0`)
to their mathematical conclusions on `st6.V ∩ bΩ`. -/
structure Stage7Sound {n : ℕ} {S : standing n} (st6 : ConstantOrderUpToStage6 S)
    (thr : Stage7Thresholds) : Prop where
  /-- `thr.δ_init` is a valid initial-system threshold (`c87:aux:W7b-initial` Steps 1–5). -/
  init_thr_sound : IsInitialStage4At S st6.toStage3Data st6.ops.K₁ thr.δ_init
  /-- For every `K ∈ st6.frakK`, `thr.δ_73 K` is a valid pre-Stage-6 extension threshold
  (`c87:thm:7.3` Steps 1–11 & 13–14). -/
  ext_thr_sound : ∀ K ∈ st6.frakK,
    IsThm73OpsAt S st6.ops.F73 st6.ops.κ_fn st6.ops.C_E_fn K (thr.δ_73 K)
  /-- `thr.δ_tail` discharges Clause `(iv)` on `st6.V ∩ bΩ` for any pre-tracked system whose
  package is dominated by `st6.KStarAll` (`c87:aux:W7b-tail-disc`). -/
  tail_sound : st6.IsTailDiscAt thr.δ_tail
  /-- Subweight-violation transfer (`c87:aux:W7b-transfer` + `c87:lem:5.1`): at generation
  `g < N_Γ`, when `δ₀` satisfies the Stage-7 smallness bounds (including `δ₀ ≤ thr.δ_tr g`),
  if along a retained link `idx : Fin (n - q)` (`v = idx.val + 1`) the renormalized system at `v`
  satisfies `(x)` (`sys_v`) while the renormalized system at `v + 1` violates `(x)`, then at any
  candidate index `l` with `candLam l = Λ_d[v]`, `candMinSet l` is nonempty and every minimizer
  index `j ∈ candMinSet l` satisfies `j.val < l.val`. -/
  tr_sound :
    ∀ {g : ℕ}, g < S.NGammaVal →
    ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
      δ₀ ≤ thr.δ_tr g →
      δ₀ ≤ deltaSix n S.q S.T (st6.KStar g).B →
      δ₀ ≤ deltaSix n S.q S.T (st6.KStar (g + 1)).B →
      st6.Ctow (g + 1) * δ₀ ^ 2 ≤ 1 / (4 * ((S.NGammaVal : ℝ) + 1)) →
      st6.C_E_star * Real.rpow δ₀ (1 / (S.T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 3) →
      ∀ {z₀' : Cn n} (hz₀V : z₀' ∈ st6.V) (hz₀f : z₀' ∈ frontier S.Ω)
        {Λ_d : _root_.List ℝ}
        (T₀ : Tower (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f) g
          (st6.KStar g) (st6.Ctow g) st6.C_E_star st6.κ_star Λ_d)
        {z' : Cn n} (hz'V : z' ∈ st6.V) (hz'f : z' ∈ frontier S.Ω),
        ‖z' - z₀'‖ <
          Real.rpow ((st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f).delta
            (seqPlus S.T Λ_d)) (1 / 2) →
        ∀ (idx : Fin (n - S.q))
          {η : ℝ}
          (ren_v : RenStepCoreOut
            (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
            (towerRg S.NGammaVal (g + 1)) (st6.ops.Fren (st6.KStar g))
            (T₀.sys idx.castSucc) ((T₀.sys idx.castSucc).ψInv z') (st6.C_ren_g g) η)
          (ren_succ : RenStepCoreOut
            (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
            (towerRg S.NGammaVal (g + 1)) (st6.ops.Fren (st6.KStar g))
            (T₀.sys idx.succ) ((T₀.sys idx.succ).ψInv z') (st6.C_ren_g g) η)
          (sys_v : Tracked (towerRg S.NGammaVal (g + 1))
            (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
            (st6.KStar (g + 1)) (T₀.rank idx.castSucc) (idx.val + 1)),
          sys_v.toApproxSystemData = ren_v.pre.toApproxSystemData →
          sys_v.Λ = ren_v.pre.Λ →
          ¬ ren_succ.pre.SatisfiesX →
          IsTowerLinkTW2 S.NGammaVal S.T (g + 1) (idx.val + 1)
            (st6.Ctow (g + 1)) st6.C_E_star st6.κ_star (Λ_d.take (idx.val + 1))
            ren_v.pre.ψ ren_succ.pre.ψ
            (ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ) (T₀.E idx) (T₀.E_inv idx)
            (T₀.Θ_L idx ∘ ren_v.Θ) (ren_v.ΘInv ∘ T₀.Θ_L_inv idx)
            (T₀.Θ_R idx ∘ ren_succ.Θ) (ren_succ.ΘInv ∘ T₀.Θ_R_inv idx)
            (T₀.γ idx) (T₀.κ idx) →
          IsTowerLinkTW3 (towerRg S.NGammaVal (g + 1)) (T₀.rank idx.castSucc) (idx.val + 1)
            (Λ_d.take (idx.val + 1)) ren_v.pre.rSys ren_succ.pre.rSys
            ren_v.pre.Pi ren_succ.pre.Pi
            (ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ) (T₀.γ idx) (T₀.κ idx) →
          ∀ (hv : idx.val + 1 ≤ n - S.q)
            (l : Fin (sys_v.toSec5Standing hv).candCount),
            (sys_v.toSec5Standing hv).candLam l =
              Λ_d[idx.val + 1]'(by rw [T₀.hΛ_d_len]; change idx.val + 1 < n - S.q + 1; omega) →
            ((sys_v.toSec5Standing hv).candMinSet l).Nonempty ∧
              ∀ j ∈ (sys_v.toSec5Standing hv).candMinSet l, j.val < l.val
  /-- Order-`0` auxiliary jet bound of Proposition 6.3 (`c87:prop:6.3` at `α = β = 0`, used in
  Theorem 8.2): for all `0 ≤ g ≤ N_Γ` and `δ₀ ≤ δ_6(n, q, T, K^*(g))`, every `ApproxBoundarySystem`
  with bound datum `(st6.KStar g).B` satisfies `|r_i(0)| ≤ C_{6.3} δ(Λ)^{1/(2 λ_i)}` for
  `p + 1 ≤ i.val < v`. -/
  c63_sound :
    ∀ {g : ℕ}, g ≤ S.NGammaVal →
    ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
      {z₀' : Cn n} (hz₀U : z₀' ∈ S.U₀) (hz₀f : z₀' ∈ frontier S.Ω),
      δ₀ ≤ deltaSix n S.q S.T (st6.KStar g).B →
      ∀ {p v : ℕ}
        (sys : ApproxBoundarySystem
          (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f) (st6.KStar g).B p v)
        (i : Fin n),
        p + 1 ≤ i.val → i.val < v →
        |sys.rSys i 0| ≤
          thr.C_63 *
            Real.rpow ((S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).delta sys.Λ)
              (listRecip n sys.Λ i / 2)

/-- [c87:aux:W7b-order] Order of choice of all constants of Catlin 1987, §§7–8 (Convention 32.18,
Stages 1–7): extends `ConstantOrderUpToStage6 S` (Stages 1–6, fixing
`(U₁, r₀)` with degree-`≤ T` shear, worst-case packages `K^*(g)` and `mathfrak_K` with
`Stage4Sound`, normalization class `(C_cl, c_0^*)`, and `V = V' ∩ U₁` with `c_{3.4} > 0`) by
Stage 7's thresholds `thr` with `Stage7Sound` and positive scale bound `δ₀^* ∈ (0, 1)` dominating
all Stage-7 smallness conditions. -/
structure constantOrder {n : ℕ} (S : standing n) extends ConstantOrderUpToStage6 S where
  /-- Step-specific Stage-7 thresholds `(δ_init, δ_tail, δ_73, δ_tr, C_63)`. -/
  thr : Stage7Thresholds
  /-- Mathematical soundness of `thr` relative to Stages 1–6. -/
  h7 : Stage7Sound toConstantOrderUpToStage6 thr
  /-- Combined Stage-7 threshold `δ₀^* ∈ (0, 1)`. -/
  δ₀_star : ℝ
  /-- `δ₀^* ∈ (0, 1)`. -/
  hδ₀_star_mem : δ₀_star ∈ Set.Ioo (0 : ℝ) 1
  /-- `δ₀^* ≤ δ_6(n, q, T, K^*(g))` for all `0 ≤ g ≤ N_Γ` (giving Lem. 5.1, Prop. 5.3, Prop. 6.3,
  and Prop. 6.5 thresholds). -/
  hδ₀_le_deltaSix_KStar : ∀ g ≤ S.NGammaVal,
    δ₀_star ≤ deltaSix n S.q S.T (ops.KStar S g).B
  /-- `δ₀^* ≤ δ_6(n, q, T, K)` for all `K ∈ mathfrak_K`. -/
  hδ₀_le_deltaSix_frakK : ∀ K ∈ ops.frakK S,
    δ₀_star ≤ deltaSix n S.q S.T K.B
  /-- `δ₀^* ≤ δ_tail`. -/
  hδ₀_le_tail : δ₀_star ≤ thr.δ_tail
  /-- `δ₀^* ≤ δ_{7.3}(K)` for all `K ∈ mathfrak_K`. -/
  hδ₀_le_73 : ∀ K ∈ ops.frakK S, δ₀_star ≤ thr.δ_73 K
  /-- `δ₀^* ≤ δ_init`. -/
  hδ₀_le_init : δ₀_star ≤ thr.δ_init
  /-- `δ₀^* ≤ r₀^4`. -/
  hδ₀_le_r₀_pow : δ₀_star ≤ r₀ ^ 4
  /-- `C_lift · (δ₀^*)^{1/4} ≤ min(η_ren, 1)`. -/
  hδ₀_lift_le_eta :
    ops.C_lift_max S * Real.rpow δ₀_star (1 / 4) ≤ min (ops.η_ren_min S) 1
  /-- Strict lift bound `C_lift · (δ₀^*)^{1/4} < 1` (`c87:aux:W7b-lift`). -/
  hδ₀_lift_lt_one :
    ops.C_lift_max S * Real.rpow δ₀_star (1 / 4) < 1
  /-- Radius-shrinking margin `4 C_ren C_lift (δ₀^*)^{1/4} ≤ 1 / (N_Γ + 1)`. -/
  hδ₀_ren_lift :
    4 * ops.C_ren_max S * ops.C_lift_max S * Real.rpow δ₀_star (1 / 4) ≤
      1 / ((S.NGammaVal : ℝ) + 1)
  /-- Tower near-identity threshold `C_tow(g) (δ₀^*)² ≤ 1 / (4 (N_Γ + 1))` for all
  `0 ≤ g ≤ N_Γ`. -/
  hδ₀_ctow : ∀ g ≤ S.NGammaVal,
    ops.Ctow S g * δ₀_star ^ 2 ≤ 1 / (4 * ((S.NGammaVal : ℝ) + 1))
  /-- Core transition norm threshold `C_E^* (δ₀^*)^{1/T} ≤ 1 / (16 n³)`. -/
  hδ₀_ce :
    ops.C_E_star S * Real.rpow δ₀_star (1 / (S.T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 3)
  /-- Transfer threshold `δ₀^* ≤ δ_tr(g)` for all `0 ≤ g ≤ N_Γ - 1` (`g < N_Γ`). -/
  hδ₀_le_tr : ∀ g < S.NGammaVal, δ₀_star ≤ thr.δ_tr g
  /-- Theorem 8.2 threshold `C_{6.3} δ₀^* ≤ 1 / 2`. -/
  hδ₀_c63 : thr.C_63 * δ₀_star ≤ 1 / 2

/-! ### 8. Constructive Stage-7 builder, transfer API, and kernel-proved Stage-8 soundness -/

private theorem rpow_quarter_le_of_le_pow_four {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a)
    (hle : x ≤ a ^ 4) :
    Real.rpow x (1 / 4) ≤ a := by
  have hpow : Real.rpow (a ^ 4) (1 / 4) = a := by
    change (a ^ 4) ^ (1 / 4 : ℝ) = a
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha.le]
    have h4 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
    rw [h4, Real.rpow_one]
  exact (Real.rpow_le_rpow hx hle (by norm_num)).trans_eq hpow

namespace ConstantOrderUpToStage6

variable {n : ℕ} {S : standing n}

/-- Construct `constantOrder S` deterministically from `st6 : ConstantOrderUpToStage6 S` and any
sound Stage-7 threshold bundle `(thr, h7)` by setting `δ₀^*` to the explicit minimum of all
Stage-7 positive thresholds. -/
noncomputable def toConstantOrder (st6 : ConstantOrderUpToStage6 S) (thr : Stage7Thresholds)
    (h7 : Stage7Sound st6 thr) :
    constantOrder S :=
  let b_half : ℝ := 1 / 2
  let l_d6 : _root_.List ℝ :=
    ((_root_.List.range (S.NGammaVal + 1)).map fun g => deltaSix n S.q S.T (st6.KStar g).B) ++
      (st6.frakKList.map fun K => deltaSix n S.q S.T K.B)
  let b_d6 : ℝ := l_d6.foldr min (deltaSix n S.q S.T (st6.KStar 0).B)
  let b_73 : ℝ := (st6.frakKList.map thr.δ_73).foldr min (thr.δ_73 st6.ops.K₁)
  let b_lift : ℝ := (min st6.η_ren_min (1 / 2) / st6.C_lift_max) ^ 4
  let b_ren : ℝ :=
    (1 / (4 * st6.C_ren_max * st6.C_lift_max * ((S.NGammaVal : ℝ) + 1))) ^ 4
  let b_ctow : ℝ := 1 / (4 * st6.Ctow S.NGammaVal * ((S.NGammaVal : ℝ) + 1))
  let b_ce : ℝ := (1 / (16 * (n : ℝ) ^ 3 * st6.C_E_star)) ^ S.T
  let b_tr : ℝ := ((_root_.List.range S.NGammaVal).map thr.δ_tr).foldr min (thr.δ_tr 0)
  let b_c63 : ℝ := 1 / (2 * thr.C_63)
  let allBounds : _root_.List ℝ :=
    [b_d6, thr.δ_tail, b_73, thr.δ_init, st6.r₀ ^ 4, b_lift, b_ren, b_ctow, b_ce, b_tr, b_c63]
  let δ₀_star : ℝ := allBounds.foldr min b_half
  have hpos_d6 : 0 < b_d6 := by
    refine foldr_min_pos (deltaSix_pos S.one_le_n S.one_le_q S.one_le_T _) ?_
    intro x hx
    rcases _root_.List.mem_append.mp hx with hx1 | hx2
    · rcases _root_.List.mem_map.mp hx1 with ⟨g, _, rfl⟩
      exact deltaSix_pos S.one_le_n S.one_le_q S.one_le_T _
    · rcases _root_.List.mem_map.mp hx2 with ⟨K, _, rfl⟩
      exact deltaSix_pos S.one_le_n S.one_le_q S.one_le_T _
  have hpos_73 : 0 < b_73 := by
    refine foldr_min_pos (thr.hδ_73_pos _) ?_
    intro x hx
    rcases _root_.List.mem_map.mp hx with ⟨K, _, rfl⟩
    exact thr.hδ_73_pos K
  have hpos_lift : 0 < b_lift :=
    pow_pos (div_pos (lt_min (st6.ops.η_ren_min_pos S) (by norm_num))
      (st6.ops.C_lift_max_pos S)) 4
  have hden_ren_pos : 0 < 4 * st6.C_ren_max * st6.C_lift_max * ((S.NGammaVal : ℝ) + 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (st6.ops.one_le_C_ren_max S)))
      (st6.ops.C_lift_max_pos S)) (by positivity)
  have hpos_ren : 0 < b_ren := pow_pos (one_div_pos.mpr hden_ren_pos) 4
  have hden_ctow_pos : 0 < 4 * st6.Ctow S.NGammaVal * ((S.NGammaVal : ℝ) + 1) :=
    mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (st6.ops.one_le_Ctow S _)))
      (by positivity)
  have hpos_ctow : 0 < b_ctow := one_div_pos.mpr hden_ctow_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast S.n_pos
  have hden_ce_pos : 0 < 16 * (n : ℝ) ^ 3 * st6.C_E_star :=
    mul_pos (mul_pos (by norm_num) (pow_pos hn_pos 3)) (st6.ops.C_E_star_pos S)
  have hpos_ce : 0 < b_ce := pow_pos (one_div_pos.mpr hden_ce_pos) S.T
  have hpos_tr : 0 < b_tr := by
    refine foldr_min_pos (thr.hδ_tr_pos 0) ?_
    intro x hx
    rcases _root_.List.mem_map.mp hx with ⟨g, _, rfl⟩
    exact thr.hδ_tr_pos g
  have hpos_c63 : 0 < b_c63 := one_div_pos.mpr (mul_pos (by norm_num) thr.hC_63_pos)
  have hδ_pos : 0 < δ₀_star := by
    refine foldr_min_pos (by norm_num : (0 : ℝ) < 1 / 2) ?_
    intro x hx
    simp only [allBounds, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpos_d6
    · exact thr.hδ_tail_pos
    · exact hpos_73
    · exact thr.hδ_init_pos
    · exact pow_pos st6.r₀_pos 4
    · exact hpos_lift
    · exact hpos_ren
    · exact hpos_ctow
    · exact hpos_ce
    · exact hpos_tr
    · exact hpos_c63
  have hδ_le_half : δ₀_star ≤ 1 / 2 := foldr_min_le_init allBounds b_half
  have hle_b : ∀ x ∈ allBounds, δ₀_star ≤ x := fun x hx => foldr_min_le_of_mem b_half hx
  have hδ_le_d6 : δ₀_star ≤ b_d6 := hle_b b_d6 (by simp [allBounds])
  { toConstantOrderUpToStage6 := st6
    thr := thr
    h7 := h7
    δ₀_star := δ₀_star
    hδ₀_star_mem := ⟨hδ_pos, lt_of_le_of_lt hδ_le_half (by norm_num)⟩
    hδ₀_le_deltaSix_KStar := fun g hg =>
      hδ_le_d6.trans (foldr_min_le_of_mem _ (_root_.List.mem_append.mpr (Or.inl
        (_root_.List.mem_map.mpr ⟨g, _root_.List.mem_range.mpr (Nat.lt_succ_of_le hg), rfl⟩))))
    hδ₀_le_deltaSix_frakK := fun K hK =>
      hδ_le_d6.trans (foldr_min_le_of_mem _ (_root_.List.mem_append.mpr (Or.inr
        (_root_.List.mem_map.mpr ⟨K, (st6.ops.mem_frakK_iff_mem_list S K).mp hK, rfl⟩))))
    hδ₀_le_tail := hle_b thr.δ_tail (by simp [allBounds])
    hδ₀_le_73 := fun K hK =>
      (hle_b b_73 (by simp [allBounds])).trans (foldr_min_le_of_mem _
        (_root_.List.mem_map.mpr ⟨K, (st6.ops.mem_frakK_iff_mem_list S K).mp hK, rfl⟩))
    hδ₀_le_init := hle_b thr.δ_init (by simp [allBounds])
    hδ₀_le_r₀_pow := hle_b (st6.r₀ ^ 4) (by simp [allBounds])
    hδ₀_lift_le_eta := by
      have hcl_pos := st6.ops.C_lift_max_pos S
      have hmin_pos : 0 < min st6.η_ren_min (1 / 2) :=
        lt_min (st6.ops.η_ren_min_pos S) (by norm_num)
      have hrp := rpow_quarter_le_of_le_pow_four hδ_pos.le (div_pos hmin_pos hcl_pos)
        (hle_b b_lift (by simp [allBounds]))
      calc st6.C_lift_max * Real.rpow δ₀_star (1 / 4)
          ≤ st6.C_lift_max * (min st6.η_ren_min (1 / 2) / st6.C_lift_max) :=
            mul_le_mul_of_nonneg_left hrp hcl_pos.le
        _ = min st6.η_ren_min (1 / 2) := mul_div_cancel₀ _ hcl_pos.ne'
        _ ≤ min st6.η_ren_min 1 := min_le_min_left _ (by norm_num)
    hδ₀_lift_lt_one := by
      have hcl_pos := st6.ops.C_lift_max_pos S
      have hmin_pos : 0 < min st6.η_ren_min (1 / 2) :=
        lt_min (st6.ops.η_ren_min_pos S) (by norm_num)
      have hrp := rpow_quarter_le_of_le_pow_four hδ_pos.le (div_pos hmin_pos hcl_pos)
        (hle_b b_lift (by simp [allBounds]))
      have hle : st6.C_lift_max * Real.rpow δ₀_star (1 / 4) ≤ 1 / 2 := by
        calc st6.C_lift_max * Real.rpow δ₀_star (1 / 4)
            ≤ st6.C_lift_max * (min st6.η_ren_min (1 / 2) / st6.C_lift_max) :=
              mul_le_mul_of_nonneg_left hrp hcl_pos.le
          _ = min st6.η_ren_min (1 / 2) := mul_div_cancel₀ _ hcl_pos.ne'
          _ ≤ 1 / 2 := min_le_right _ _
      linarith
    hδ₀_ren_lift := by
      have ha_pos : 0 < 1 / (4 * st6.C_ren_max * st6.C_lift_max * ((S.NGammaVal : ℝ) + 1)) :=
        one_div_pos.mpr hden_ren_pos
      have hrp := rpow_quarter_le_of_le_pow_four hδ_pos.le ha_pos
        (hle_b b_ren (by simp [allBounds]))
      have hcren_pos : 0 < st6.C_ren_max :=
        lt_of_lt_of_le zero_lt_one (st6.ops.one_le_C_ren_max S)
      have hclift_pos : 0 < st6.C_lift_max := st6.ops.C_lift_max_pos S
      have hfac_pos : 0 < 4 * st6.C_ren_max * st6.C_lift_max :=
        mul_pos (mul_pos (by norm_num) hcren_pos) hclift_pos
      calc 4 * st6.C_ren_max * st6.C_lift_max * Real.rpow δ₀_star (1 / 4)
          ≤ 4 * st6.C_ren_max * st6.C_lift_max *
              (1 / (4 * st6.C_ren_max * st6.C_lift_max * ((S.NGammaVal : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hrp hfac_pos.le
        _ = 1 / ((S.NGammaVal : ℝ) + 1) := by
            field_simp [hcren_pos.ne', hclift_pos.ne']
    hδ₀_ctow := fun g hg => by
      have hsq_le : δ₀_star ^ 2 ≤ δ₀_star := by
        nlinarith [hδ_pos, hδ_le_half]
      have hδ_ctow : δ₀_star ≤ b_ctow := hle_b b_ctow (by simp [allBounds])
      have hctow_mono : st6.Ctow g ≤ st6.Ctow S.NGammaVal := st6.ops.Ctow_mono S hg
      have hctow_N_pos : 0 < st6.Ctow S.NGammaVal :=
        lt_of_lt_of_le zero_lt_one (st6.ops.one_le_Ctow S _)
      calc st6.Ctow g * δ₀_star ^ 2
          ≤ st6.Ctow S.NGammaVal * b_ctow :=
            mul_le_mul hctow_mono (hsq_le.trans hδ_ctow) (sq_nonneg _) hctow_N_pos.le
        _ = 1 / (4 * ((S.NGammaVal : ℝ) + 1)) := by
            dsimp [b_ctow]
            field_simp [hctow_N_pos.ne']
    hδ₀_ce := by
      have ha : 0 < 1 / (16 * (n : ℝ) ^ 3 * st6.C_E_star) := one_div_pos.mpr hden_ce_pos
      have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
      have hroot : Real.rpow b_ce (1 / (S.T : ℝ)) = 1 / (16 * (n : ℝ) ^ 3 * st6.C_E_star) := by
        change b_ce ^ (1 / (S.T : ℝ)) = 1 / (16 * (n : ℝ) ^ 3 * st6.C_E_star)
        dsimp [b_ce]
        rw [← Real.rpow_natCast _ S.T, ← Real.rpow_mul ha.le, mul_one_div_cancel hT_pos.ne',
          Real.rpow_one]
      have hrp : Real.rpow δ₀_star (1 / (S.T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 3 * st6.C_E_star) :=
        (Real.rpow_le_rpow hδ_pos.le (hle_b b_ce (by simp [allBounds]))
          (one_div_pos.mpr hT_pos).le).trans_eq hroot
      have hce_pos := st6.ops.C_E_star_pos S
      calc st6.C_E_star * Real.rpow δ₀_star (1 / (S.T : ℝ))
          ≤ st6.C_E_star * (1 / (16 * (n : ℝ) ^ 3 * st6.C_E_star)) :=
            mul_le_mul_of_nonneg_left hrp hce_pos.le
        _ = 1 / (16 * (n : ℝ) ^ 3) := by
            field_simp [hce_pos.ne', hn_pos.ne']
    hδ₀_le_tr := fun g hg =>
      (hle_b b_tr (by simp [allBounds])).trans (foldr_min_le_of_mem _
        (_root_.List.mem_map.mpr ⟨g, _root_.List.mem_range.mpr hg, rfl⟩))
    hδ₀_c63 := by
      have hc_le : δ₀_star ≤ b_c63 := hle_b b_c63 (by simp [allBounds])
      calc thr.C_63 * δ₀_star
          ≤ thr.C_63 * (1 / (2 * thr.C_63)) :=
            mul_le_mul_of_nonneg_left hc_le thr.hC_63_pos.le
        _ = 1 / 2 := by field_simp [thr.hC_63_pos.ne'] }

end ConstantOrderUpToStage6

/-! ### 9. Private domain/Lipschitz & partial-tower helpers for Stage 8 -/

private theorem dz_comp_complex {n : ℕ} {A B : Cn n → Cn n}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) (i j : Fin n) (u : Cn n) :
    dz j (fun w => A (B w) i) u =
      ∑ k : Fin n, dz k (fun y => A y i) (B u) * dz j (fun w => B w k) u := by
  have hcomp : HasFDerivAt (A ∘ B) ((fderiv ℂ A (B u)).comp (fderiv ℂ B u)) u :=
    (hA (B u)).hasFDerivAt.comp u (hB u).hasFDerivAt
  have h1 : dz j (fun w => (A ∘ B) w i) u = (fderiv ℂ (A ∘ B) u (Cn.e j)) i :=
    (fderiv_complex_coord (hA.comp hB u) (Cn.e j) i).symm
  rw [show (fun w => A (B w) i) = fun w => (A ∘ B) w i from rfl, h1, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, fderiv_complex_apply_eq_sum_dz (hA (B u))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_complex_coord (hB u) (Cn.e j) k]
  rfl

private theorem norm_dz_le_one_add_CTnorm {n T : ℕ} (hT : 1 ≤ T) {ρ : ℝ}
    {G : Cn n → Cn n} (hG : Differentiable ℂ G)
    (k m : Fin n) {u : Cn n} (hu : u ∈ closedPolydiscR n ρ) :
    ‖dz k (fun w => G w m) u‖ ≤ 1 + CTnorm T (closedPolydiscR n ρ) (G - _root_.id) := by
  let D : Cn n → Cn n := G - _root_.id
  have hD : Differentiable ℂ D := hG.sub differentiable_id
  have hsplit : G = D + _root_.id :=
    funext fun w => (sub_add_cancel (G w) w).symm
  have hfd : fderiv ℂ G u =
      fderiv ℂ D u + fderiv ℂ (_root_.id : Cn n → Cn n) u := by
    conv_lhs => rw [hsplit]
    exact ((hD u).hasFDerivAt.add (differentiable_id u).hasFDerivAt).fderiv
  have hcoord : dz k (fun w => G w m) u =
      dz k (fun w => D w m) u + Cn.e k m := by
    unfold dz
    rw [← fderiv_complex_coord (hG u) (Cn.e k) m, hfd, add_apply,
      fderiv_id, ContinuousLinearMap.id_apply, PiLp.add_apply,
      fderiv_complex_coord (hD u) (Cn.e k) m]
  have he_le : ‖Cn.e k m‖ ≤ 1 := by
    by_cases h : m = k <;> simp [h]
  have hsub_le : ‖dz k (fun w => D w m) u‖ ≤
      CTnorm T (closedPolydiscR n ρ) D := by
    rw [← wirt_unitMidx_left]
    exact norm_wirt_le_CTnorm_closedPolydiscR (i := m) (ν := unitMidx k) hD
      (by rw [midxAbs_unitMidx]; exact hT) hu
  rw [hcoord]
  linarith [norm_add_le (dz k (fun w => D w m) u) (Cn.e k m)]

/-- Domain & Lipschitz consequence on `P̄_3` (`c87:aux:W7b-tower-domains` (e)): for any link
satisfying `(TW2)` at generation `g ≤ N` with `Ctow * δ₀² ≤ 1/(4(N+1))`,
`C_E_star * δ₀^{1/T} ≤ 1/(16 n³)`, and `γ ≤ δ₀`, `H` is `(1/4)`-Lipschitz in `supNorm` on `P̄_3`. -/
private theorem towerLink_lip_on_three {n N T g μ : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) (hg : g ≤ N)
    {Ctow C_E_star κ_star δ₀ : ℝ}
    (hCtow_δ : Ctow * δ₀ ^ 2 ≤ 1 / (4 * ((N : ℝ) + 1)))
    (hCE_δ : C_E_star * Real.rpow δ₀ (1 / (T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 3))
    {Λ_μ : _root_.List ℝ}
    {ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv : Cn n → Cn n} {γ κ : ℝ}
    (htw2 : IsTowerLinkTW2 N T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ)
    (hγ_le : γ ≤ δ₀)
    {u w : Cn n} (hu : u ∈ closedPolydiscR n 3) (hw : w ∈ closedPolydiscR n 3) :
    supNorm (H u - H w) ≤ (1 / 4 : ℝ) * supNorm (u - w) := by
  have hγ_pos := htw2.γ_mem.1
  have hγ_lt := htw2.γ_mem.2
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinv_le_one : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hN_pos.le
  have hCtow_nn : 0 ≤ Ctow := by
    by_contra hneg
    have h1 := htw2.Θ_L_norm
    have hnn := CTnorm_nonneg T (closedPolydiscR n (towerSg N g)) (Θ_L - _root_.id)
    have hneg_mul : Ctow * γ ^ 2 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (sq_pos_of_pos hγ_pos)
    linarith
  have hCE_nn : 0 ≤ C_E_star := by
    by_contra hneg
    have h1 := htw2.E_norm
    have hnn := CTnorm_nonneg T (closedPolydiscR n 4) E
    have hneg_mul : C_E_star * Real.rpow γ (1 / (T : ℝ)) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (Real.rpow_pos_of_pos hγ_pos _)
    linarith
  have hγ2_le : Ctow * γ ^ 2 ≤ 1 / (4 * ((N : ℝ) + 1)) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hγ_le 2) hCtow_nn).trans hCtow_δ
  have hγ3_le : Ctow * γ ^ 3 ≤ 1 / (4 * ((N : ℝ) + 1)) := by
    have h32 : γ ^ 3 ≤ γ ^ 2 := by nlinarith [sq_nonneg γ]
    exact (mul_le_mul_of_nonneg_left h32 hCtow_nn).trans hγ2_le
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hCE_γ_le : C_E_star * Real.rpow γ (1 / (T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 3) :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hγ_pos.le hγ_le (one_div_pos.mpr hT_pos).le) hCE_nn).trans hCE_δ
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
  have hCE_quarter : C_E_star * Real.rpow γ (1 / (T : ℝ)) ≤ 1 / 4 := by
    have h16 : 1 / (16 * (n : ℝ) ^ 3) ≤ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    exact hCE_γ_le.trans h16
  have hquarter_step : 1 / (4 * ((N : ℝ) + 1)) ≤ (1 / 4 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h3_sub_Sg : closedPolydiscR n 3 ⊆ closedPolydiscR n (towerSg N g) :=
    closedPolydiscR_mono (three_lt_towerSg hg).le
  have hΘR_diff : Differentiable ℂ Θ_R := htw2.Θ_R_poly.differentiable
  have hE_diff : Differentiable ℂ E := htw2.E_poly.differentiable
  have hΘLinv_diff : Differentiable ℂ Θ_L_inv := htw2.Θ_L_inv_poly.differentiable
  have hH_diff : Differentiable ℂ H := by
    rw [htw2.H_fact]
    exact hΘLinv_diff.comp (hE_diff.comp hΘR_diff)
  have hΘR_maps4 : ∀ x ∈ closedPolydiscR n 3, Θ_R x ∈ closedPolydiscR n 4 := by
    intro x hx j
    have hxSg : x ∈ closedPolydiscR n (towerSg N g) := h3_sub_Sg hx
    have hdisp := (supNorm_sub_id_le_CTnorm_closedPolydiscR T hΘR_diff.continuous hxSg).1.trans
      (htw2.Θ_R_norm.trans (hγ3_le.trans hquarter_step))
    have hcoord : ‖Θ_R x j - x j‖ ≤ 1 / 4 := by
      simpa using (Catlin.Cited.norm_coord_le_cnSupNorm (Θ_R x - x) j).trans hdisp
    have htri : ‖Θ_R x j‖ ≤ ‖x j‖ + ‖Θ_R x j - x j‖ := by
      calc ‖Θ_R x j‖ = ‖x j + (Θ_R x j - x j)‖ := by ring_nf
        _ ≤ ‖x j‖ + ‖Θ_R x j - x j‖ := norm_add_le _ _
    linarith [hx j]
  have hE_mapsSg : ∀ y ∈ closedPolydiscR n 4, E y ∈ closedPolydiscR n (towerSg N g) := by
    intro y hy j
    have hsup := (supNorm_apply_le_CTnorm T (isCompact_closedPolydiscR 4)
      hE_diff.continuous.continuousOn hy).trans (htw2.E_norm.trans hCE_quarter)
    have hcoord := (Catlin.Cited.norm_coord_le_cnSupNorm (E y) j).trans hsup
    linarith [three_lt_towerSg hg]
  have hC1_le : C1seminorm (closedPolydiscR n 3) H ≤
      4 * (n : ℝ) ^ 2 * (C_E_star * Real.rpow γ (1 / (T : ℝ))) := by
    have hM0 : 0 ≤ 4 * (n : ℝ) ^ 2 * (C_E_star * Real.rpow γ (1 / (T : ℝ))) :=
      mul_nonneg (by positivity) (mul_nonneg hCE_nn (Real.rpow_nonneg hγ_pos.le _))
    refine C1seminorm_le_of_bound hM0 fun i j x hx => ?_
    have hxSg : x ∈ closedPolydiscR n (towerSg N g) := h3_sub_Sg hx
    have hRx4 : Θ_R x ∈ closedPolydiscR n 4 := hΘR_maps4 x hx
    have hERxSg : E (Θ_R x) ∈ closedPolydiscR n (towerSg N g) := hE_mapsSg (Θ_R x) hRx4
    have hH_eq : (fun z => H z i) = fun z => Θ_L_inv ((E ∘ Θ_R) z) i := by
      funext z; rw [htw2.H_fact]; rfl
    rw [hH_eq, dz_comp_complex hΘLinv_diff (hE_diff.comp hΘR_diff) i j x]
    calc ‖∑ k : Fin n, dz k (fun y => Θ_L_inv y i) (E (Θ_R x)) *
            dz j (fun z => E (Θ_R z) k) x‖
        ≤ ∑ k : Fin n, ‖dz k (fun y => Θ_L_inv y i) (E (Θ_R x))‖ *
            ‖dz j (fun z => E (Θ_R z) k) x‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
      _ ≤ ∑ _ : Fin n, 2 * ((n : ℝ) * (C_E_star * Real.rpow γ (1 / (T : ℝ))) * 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hL_le : ‖dz k (fun y => Θ_L_inv y i) (E (Θ_R x))‖ ≤ 2 := by
            have h1 := norm_dz_le_one_add_CTnorm hT hΘLinv_diff k i hERxSg
            linarith [htw2.Θ_L_inv_norm.trans (hγ2_le.trans hquarter_step)]
          have hER_le : ‖dz j (fun z => E (Θ_R z) k) x‖ ≤
              (n : ℝ) * (C_E_star * Real.rpow γ (1 / (T : ℝ))) * 2 := by
            rw [dz_comp_complex hE_diff hΘR_diff k j x]
            calc ‖∑ l : Fin n, dz l (fun y => E y k) (Θ_R x) * dz j (fun z => Θ_R z l) x‖
                ≤ ∑ l : Fin n, ‖dz l (fun y => E y k) (Θ_R x)‖ *
                    ‖dz j (fun z => Θ_R z l) x‖ := by
                  refine (norm_sum_le _ _).trans_eq
                    (Finset.sum_congr rfl fun l _ => norm_mul _ _)
              _ ≤ ∑ _ : Fin n, (C_E_star * Real.rpow γ (1 / (T : ℝ))) * 2 := by
                  refine Finset.sum_le_sum fun l _ => ?_
                  have hEl : ‖dz l (fun y => E y k) (Θ_R x)‖ ≤
                      C_E_star * Real.rpow γ (1 / (T : ℝ)) := by
                    rw [← wirt_unitMidx_left]
                    exact (norm_wirt_le_CTnorm_closedPolydiscR hE_diff
                      (by rw [midxAbs_unitMidx]; exact hT) hRx4).trans htw2.E_norm
                  have hRl : ‖dz j (fun z => Θ_R z l) x‖ ≤ 2 := by
                    have h1 := norm_dz_le_one_add_CTnorm hT hΘR_diff j l hxSg
                    linarith [htw2.Θ_R_norm.trans (hγ3_le.trans hquarter_step)]
                  exact mul_le_mul hEl hRl (norm_nonneg _)
                    (mul_nonneg hCE_nn (Real.rpow_nonneg hγ_pos.le _))
              _ = (n : ℝ) * (C_E_star * Real.rpow γ (1 / (T : ℝ))) * 2 := by
                  simp [mul_assoc]
          exact mul_le_mul hL_le hER_le (norm_nonneg _) (by norm_num)
      _ = 4 * (n : ℝ) ^ 2 * (C_E_star * Real.rpow γ (1 / (T : ℝ))) := by
          simp
          ring
  have hmv := supNorm_sub_le_C1seminorm_closedPolydiscR hH_diff hu hw
  have hcoef : (n : ℝ) * C1seminorm (closedPolydiscR n 3) H ≤ 1 / 4 := by
    calc (n : ℝ) * C1seminorm (closedPolydiscR n 3) H
        ≤ (n : ℝ) * (4 * (n : ℝ) ^ 2 * (C_E_star * Real.rpow γ (1 / (T : ℝ)))) :=
          mul_le_mul_of_nonneg_left hC1_le (Nat.cast_nonneg n)
      _ = 4 * (n : ℝ) ^ 3 * (C_E_star * Real.rpow γ (1 / (T : ℝ))) := by ring
      _ ≤ 4 * (n : ℝ) ^ 3 * (1 / (16 * (n : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hCE_γ_le (by positivity)
      _ = 1 / 4 := by
          have hn_ne : (n : ℝ) ≠ 0 := by linarith
          field_simp [hn_ne]
          ring
  exact hmv.trans (mul_le_mul_of_nonneg_right hcoef (Catlin.Cited.cnSupNorm_nonneg _))

private theorem ite_pos_eq {α : Type*} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := by simp [hc]

private theorem ite_neg_eq {α : Type*} {c : Prop} [Decidable c] (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [hc]

private theorem dite_pos_eq {α : Type*} {c : Prop} [Decidable c] (hc : c)
    (a : c → α) (b : ¬ c → α) : (dite c a b) = a hc := by simp [hc]

private theorem dite_neg_eq {α : Type*} {c : Prop} [Decidable c] (hc : ¬ c)
    (a : c → α) (b : ¬ c → α) : (dite c a b) = b hc := by simp [hc]

private noncomputable def Tracked.castParams {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P : ConstPackage} {p₁ p₂ v₁ v₂ : ℕ} (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : Tracked R S_pt P p₁ v₁) : Tracked R S_pt P p₂ v₂ :=
  hp ▸ hv ▸ sys

@[simp] private theorem Tracked.castParams_ψ {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P : ConstPackage} {p₁ p₂ v₁ v₂ : ℕ} (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : Tracked R S_pt P p₁ v₁) :
    (sys.castParams hp hv).ψ = sys.ψ := by
  subst hp; subst hv; rfl

@[simp] private theorem Tracked.castParams_rSys {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P : ConstPackage} {p₁ p₂ v₁ v₂ : ℕ} (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : Tracked R S_pt P p₁ v₁) :
    (sys.castParams hp hv).rSys = sys.rSys := by
  subst hp; subst hv; rfl

@[simp] private theorem Tracked.castParams_Pi {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P : ConstPackage} {p₁ p₂ v₁ v₂ : ℕ} (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : Tracked R S_pt P p₁ v₁) :
    (sys.castParams hp hv).Pi = sys.Pi := by
  subst hp; subst hv; rfl

@[simp] private theorem Tracked.castParams_κ {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P : ConstPackage} {p₁ p₂ v₁ v₂ : ℕ} (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : Tracked R S_pt P p₁ v₁) :
    (sys.castParams hp hv).κ = sys.κ := by
  subst hp; subst hv; rfl

@[simp] private theorem Tracked.castParams_Λ {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P : ConstPackage} {p₁ p₂ v₁ v₂ : ℕ} (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : Tracked R S_pt P p₁ v₁) :
    (sys.castParams hp hv).Λ = sys.Λ := by
  subst hp; subst hv; rfl

private theorem IsTowerLinkTW2.congr_params {n N T g μ₁ μ₂ : ℕ}
    {Ctow C_E_star κ_star : ℝ} {Λ₁ Λ₂ : _root_.List ℝ}
    {ψc₁ ψc₂ ψn₁ ψn₂ H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv : Cn n → Cn n} {γ κ : ℝ}
    (htw2 : IsTowerLinkTW2 N T g μ₁ Ctow C_E_star κ_star Λ₁
      ψc₁ ψn₁ H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ)
    (hμ : μ₁ = μ₂) (hΛ : Λ₁ = Λ₂) (hψc : ψc₁ = ψc₂) (hψn : ψn₁ = ψn₂) :
    IsTowerLinkTW2 N T g μ₂ Ctow C_E_star κ_star Λ₂
      ψc₂ ψn₂ H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ := by
  subst hμ; subst hΛ; subst hψc; subst hψn; exact htw2

private theorem IsTowerLinkTW3.congr_params {n : ℕ} {R : ℝ} {p₁ p₂ μ₁ μ₂ : ℕ}
    {Λ₁ Λ₂ : _root_.List ℝ}
    {rc₁ rc₂ rn₁ rn₂ : Fin n → Cn n → ℝ}
    {Pic₁ Pic₂ Pin₁ Pin₂ : ℝ} {H : Cn n → Cn n} {γ κ : ℝ}
    (htw3 : IsTowerLinkTW3 R p₁ μ₁ Λ₁ rc₁ rn₁ Pic₁ Pin₁ H γ κ)
    (hp : p₁ = p₂) (hμ : μ₁ = μ₂) (hΛ : Λ₁ = Λ₂)
    (hrc : rc₁ = rc₂) (hrn : rn₁ = rn₂) (hpc : Pic₁ = Pic₂) (hpn : Pin₁ = Pin₂) :
    IsTowerLinkTW3 R p₂ μ₂ Λ₂ rc₂ rn₂ Pic₂ Pin₂ H γ κ := by
  subst hp; subst hμ; subst hΛ; subst hrc; subst hrn; subst hpc; subst hpn; exact htw3

private theorem IsTowerLinkTW4.congr_params {n : ℕ} {S_pt : StandingData n}
    {Λ₁ Λ₂ : _root_.List ℝ} {ln₁ ln₂ lp γ : ℝ}
    (htw4 : IsTowerLinkTW4 S_pt Λ₁ ln₁ lp γ)
    (hΛ : Λ₁ = Λ₂) (hln : ln₁ = ln₂) :
    IsTowerLinkTW4 S_pt Λ₂ ln₂ lp γ := by
  subst hΛ; subst hln; exact htw4

/-- Partial tower prefix `(ℬ_1, …, ℬ_k)` (`1 ≤ k ≤ n - q + 1`) at generation `g` for inductive
assembly in `thm74` and `thm81`. -/
private structure PartialTower {n : ℕ} (S_pt : StandingData n) (g : ℕ) (P : ConstPackage)
    (Ctow C_E_star κ_star : ℝ) (k : ℕ) where
  hk1 : 1 ≤ k
  hkd : k ≤ n - S_pt.q + 1
  Λ_k : _root_.List ℝ
  hΛ_mem : Λ_k ∈ GammaPrime n S_pt.q S_pt.T
  hΛ_len : Λ_k.length = k
  rank : ℕ → ℕ
  sys : ∀ idx : Fin k,
    Tracked (towerRg (NGamma n S_pt.q S_pt.T) g) S_pt P (rank idx.val) (idx.val + 1)
  tw1 : ∀ idx : Fin k, (sys idx).Λ = Λ_k.take (idx.val + 1)
  H : Fin (k - 1) → Cn n → Cn n
  E : Fin (k - 1) → Cn n → Cn n
  E_inv : Fin (k - 1) → Cn n → Cn n
  Θ_L : Fin (k - 1) → Cn n → Cn n
  Θ_L_inv : Fin (k - 1) → Cn n → Cn n
  Θ_R : Fin (k - 1) → Cn n → Cn n
  Θ_R_inv : Fin (k - 1) → Cn n → Cn n
  γ : Fin (k - 1) → ℝ
  κ : Fin (k - 1) → ℝ
  lam_prime : Fin (k - 1) → ℝ
  tw2 : ∀ idx : Fin (k - 1),
    IsTowerLinkTW2 (NGamma n S_pt.q S_pt.T) S_pt.T g (idx.val + 1) Ctow C_E_star κ_star
      (Λ_k.take (idx.val + 1))
      (sys ⟨idx.val, by omega⟩).ψ (sys ⟨idx.val + 1, by omega⟩).ψ
      (H idx) (E idx) (E_inv idx)
      (Θ_L idx) (Θ_L_inv idx) (Θ_R idx) (Θ_R_inv idx)
      (γ idx) (κ idx)
  tw3 : ∀ idx : Fin (k - 1),
    IsTowerLinkTW3 (towerRg (NGamma n S_pt.q S_pt.T) g) (rank idx.val) (idx.val + 1)
      (Λ_k.take (idx.val + 1))
      (sys ⟨idx.val, by omega⟩).rSys (sys ⟨idx.val + 1, by omega⟩).rSys
      (sys ⟨idx.val, by omega⟩).Pi (sys ⟨idx.val + 1, by omega⟩).Pi
      (H idx) (γ idx) (κ idx)
  tw4 : ∀ idx : Fin (k - 1),
    IsTowerLinkTW4 S_pt (Λ_k.take (idx.val + 1))
      (Λ_k[idx.val + 1]'(by rw [hΛ_len]; omega))
      (lam_prime idx) (γ idx)

namespace PartialTower

variable {n : ℕ} {S_pt : StandingData n} {g : ℕ} {P : ConstPackage}
  {Ctow C_E_star κ_star : ℝ}

private theorem sys_fields_eq_of_fin_eq {k : ℕ}
    (PT : PartialTower S_pt g P Ctow C_E_star κ_star k) {a b : Fin k} (hab : a = b) :
    (PT.sys a).ψ = (PT.sys b).ψ ∧
    (PT.sys a).rSys = (PT.sys b).rSys ∧
    (PT.sys a).Pi = (PT.sys b).Pi := by
  subst hab
  exact ⟨rfl, rfl, rfl⟩

private noncomputable def ofSingle (sys₁ : Tracked (towerRg (NGamma n S_pt.q S_pt.T) g) S_pt P 0 1) :
    PartialTower S_pt g P Ctow C_E_star κ_star 1 where
  hk1 := le_rfl
  hkd := Nat.succ_le_succ (Nat.zero_le _)
  Λ_k := sys₁.Λ
  hΛ_mem := sys₁.cl_i_mem
  hΛ_len := sys₁.cl_i_len
  rank := fun _ => 0
  sys := fun idx => sys₁.castParams rfl (by omega)
  tw1 := fun idx => by
    have h0 : idx.val = 0 := by omega
    simp only [Tracked.castParams_Λ, h0]
    exact (_root_.List.take_of_length_le (by rw [sys₁.cl_i_len])).symm
  H := fun i => Fin.elim0 i
  E := fun i => Fin.elim0 i
  E_inv := fun i => Fin.elim0 i
  Θ_L := fun i => Fin.elim0 i
  Θ_L_inv := fun i => Fin.elim0 i
  Θ_R := fun i => Fin.elim0 i
  Θ_R_inv := fun i => Fin.elim0 i
  γ := fun i => Fin.elim0 i
  κ := fun i => Fin.elim0 i
  lam_prime := fun i => Fin.elim0 i
  tw2 := fun i => Fin.elim0 i
  tw3 := fun i => Fin.elim0 i
  tw4 := fun i => Fin.elim0 i

private noncomputable def snoc {k : ℕ}
    (PT : PartialTower S_pt g P Ctow C_E_star κ_star k)
    (hk : k ≤ n - S_pt.q)
    {p_next : ℕ} {lam_next : ℝ}
    (sys_next : Tracked (towerRg (NGamma n S_pt.q S_pt.T) g) S_pt P p_next (k + 1))
    (hΛ_next : sys_next.Λ = PT.Λ_k ++ [lam_next])
    (H_top E_top E_inv_top Θ_L_top Θ_L_inv_top Θ_R_top Θ_R_inv_top : Cn n → Cn n)
    (γ_top κ_top lam_prime_top : ℝ)
    (htw2_top : IsTowerLinkTW2 (NGamma n S_pt.q S_pt.T) S_pt.T g k Ctow C_E_star κ_star
      PT.Λ_k (PT.sys ⟨k - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).ψ sys_next.ψ
      H_top E_top E_inv_top Θ_L_top Θ_L_inv_top Θ_R_top Θ_R_inv_top γ_top κ_top)
    (htw3_top : IsTowerLinkTW3 (towerRg (NGamma n S_pt.q S_pt.T) g)
      (PT.rank (k - 1)) k PT.Λ_k
      (PT.sys ⟨k - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).rSys sys_next.rSys
      (PT.sys ⟨k - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).Pi sys_next.Pi
      H_top γ_top κ_top)
    (htw4_top : IsTowerLinkTW4 S_pt PT.Λ_k lam_next lam_prime_top γ_top) :
    PartialTower S_pt g P Ctow C_E_star κ_star (k + 1) :=
  let hk_pos : 0 < k := PT.hk1
  let rank' : ℕ → ℕ := fun m => if m < k then PT.rank m else p_next
  let sys' : ∀ idx : Fin (k + 1),
      Tracked (towerRg (NGamma n S_pt.q S_pt.T) g) S_pt P (rank' idx.val) (idx.val + 1) :=
    fun idx =>
      if h : idx.val < k then
        (PT.sys ⟨idx.val, h⟩).castParams (ite_pos_eq h _ _).symm rfl
      else
        sys_next.castParams (ite_neg_eq h _ _).symm (by omega)
  { hk1 := Nat.succ_le_succ (Nat.zero_le k)
    hkd := Nat.succ_le_succ hk
    Λ_k := PT.Λ_k ++ [lam_next]
    hΛ_mem := hΛ_next ▸ sys_next.cl_i_mem
    hΛ_len := by rw [_root_.List.length_append, PT.hΛ_len, _root_.List.length_singleton]
    rank := rank'
    sys := sys'
    tw1 := fun idx => by
      by_cases h : idx.val < k
      · simp only [sys', dite_pos_eq h, Tracked.castParams_Λ]
        rw [PT.tw1 ⟨idx.val, h⟩, _root_.List.take_append_of_le_length (by rw [PT.hΛ_len]; omega)]
      · have heq1 : idx.val + 1 = k + 1 := by omega
        simp only [sys', dite_neg_eq h, Tracked.castParams_Λ]
        rw [hΛ_next, heq1]
        exact (_root_.List.take_of_length_le (by simp [PT.hΛ_len])).symm
    H := fun idx => if h : idx.val < k - 1 then PT.H ⟨idx.val, h⟩ else H_top
    E := fun idx => if h : idx.val < k - 1 then PT.E ⟨idx.val, h⟩ else E_top
    E_inv := fun idx => if h : idx.val < k - 1 then PT.E_inv ⟨idx.val, h⟩ else E_inv_top
    Θ_L := fun idx => if h : idx.val < k - 1 then PT.Θ_L ⟨idx.val, h⟩ else Θ_L_top
    Θ_L_inv := fun idx => if h : idx.val < k - 1 then PT.Θ_L_inv ⟨idx.val, h⟩ else Θ_L_inv_top
    Θ_R := fun idx => if h : idx.val < k - 1 then PT.Θ_R ⟨idx.val, h⟩ else Θ_R_top
    Θ_R_inv := fun idx => if h : idx.val < k - 1 then PT.Θ_R_inv ⟨idx.val, h⟩ else Θ_R_inv_top
    γ := fun idx => if h : idx.val < k - 1 then PT.γ ⟨idx.val, h⟩ else γ_top
    κ := fun idx => if h : idx.val < k - 1 then PT.κ ⟨idx.val, h⟩ else κ_top
    lam_prime := fun idx => if h : idx.val < k - 1 then PT.lam_prime ⟨idx.val, h⟩ else lam_prime_top
    tw2 := fun idx => by
      by_cases h : idx.val < k - 1
      · simp only [h, ↓reduceDIte]
        have hm1 : idx.val < k := by omega
        have hm2 : idx.val + 1 < k := by omega
        refine (PT.tw2 ⟨idx.val, h⟩).congr_params rfl
          (_root_.List.take_append_of_le_length (by rw [PT.hΛ_len]; omega)).symm ?_ ?_
        · simp [sys', dite_pos_eq hm1]
        · simp [sys', dite_pos_eq hm2]
      · simp only [h, ↓reduceDIte]
        have heq : idx.val = k - 1 := by omega
        have heq1 : idx.val + 1 = k := by omega
        have hm1 : idx.val < k := by omega
        have hm2 : ¬ (idx.val + 1 < k) := by omega
        have hfeq := PT.sys_fields_eq_of_fin_eq
          (a := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩) (b := ⟨idx.val, hm1⟩) (Fin.ext heq.symm)
        refine htw2_top.congr_params heq1.symm ?_ ?_ ?_
        · rw [heq1, _root_.List.take_append_of_le_length (by rw [PT.hΛ_len]),
            _root_.List.take_of_length_le (by rw [PT.hΛ_len])]
        · simp only [sys', dite_pos_eq hm1, Tracked.castParams_ψ]
          exact hfeq.1
        · simp [sys', dite_neg_eq hm2]
    tw3 := fun idx => by
      by_cases h : idx.val < k - 1
      · simp only [h, ↓reduceDIte]
        have hm1 : idx.val < k := by omega
        have hm2 : idx.val + 1 < k := by omega
        refine (PT.tw3 ⟨idx.val, h⟩).congr_params (ite_pos_eq hm1 _ _).symm rfl
          (_root_.List.take_append_of_le_length (by rw [PT.hΛ_len]; omega)).symm ?_ ?_ ?_ ?_
        · simp [sys', dite_pos_eq hm1]
        · simp [sys', dite_pos_eq hm2]
        · simp [sys', dite_pos_eq hm1]
        · simp [sys', dite_pos_eq hm2]
      · simp only [h, ↓reduceDIte]
        have heq : idx.val = k - 1 := by omega
        have heq1 : idx.val + 1 = k := by omega
        have hm1 : idx.val < k := by omega
        have hm2 : ¬ (idx.val + 1 < k) := by omega
        have hfeq := PT.sys_fields_eq_of_fin_eq
          (a := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩) (b := ⟨idx.val, hm1⟩) (Fin.ext heq.symm)
        refine htw3_top.congr_params ?_ heq1.symm ?_ ?_ ?_ ?_ ?_
        · dsimp only [rank']
          rw [heq, ite_pos_eq (Nat.sub_lt hk_pos Nat.one_pos)]
        · rw [heq1, _root_.List.take_append_of_le_length (by rw [PT.hΛ_len]),
            _root_.List.take_of_length_le (by rw [PT.hΛ_len])]
        · simp only [sys', dite_pos_eq hm1, Tracked.castParams_rSys]
          exact hfeq.2.1
        · simp [sys', dite_neg_eq hm2]
        · simp only [sys', dite_pos_eq hm1, Tracked.castParams_Pi]
          exact hfeq.2.2
        · simp [sys', dite_neg_eq hm2]
    tw4 := fun idx => by
      by_cases h : idx.val < k - 1
      · simp only [h, ↓reduceDIte]
        have hlt_len : idx.val + 1 < PT.Λ_k.length := by rw [PT.hΛ_len]; omega
        exact (PT.tw4 ⟨idx.val, h⟩).congr_params
          (_root_.List.take_append_of_le_length (by rw [PT.hΛ_len]; omega)).symm
          (_root_.List.getElem_append_left hlt_len).symm
      · simp only [h, ↓reduceDIte]
        have heq1 : idx.val + 1 = k := by omega
        refine htw4_top.congr_params ?_ ?_
        · rw [heq1, _root_.List.take_append_of_le_length (by rw [PT.hΛ_len]),
            _root_.List.take_of_length_le (by rw [PT.hΛ_len])]
        · have hge : PT.Λ_k.length ≤ idx.val + 1 := by rw [PT.hΛ_len]; omega
          rw [_root_.List.getElem_append_right hge]
          have hidx0 : idx.val + 1 - PT.Λ_k.length = 0 := by rw [PT.hΛ_len]; omega
          simp [hidx0] }

private theorem snoc_last_eq {k : ℕ}
    (PT : PartialTower S_pt g P Ctow C_E_star κ_star k)
    (hk : k ≤ n - S_pt.q)
    {p_next : ℕ} {lam_next : ℝ}
    (sys_next : Tracked (towerRg (NGamma n S_pt.q S_pt.T) g) S_pt P p_next (k + 1))
    (hΛ_next : sys_next.Λ = PT.Λ_k ++ [lam_next])
    (H_top E_top E_inv_top Θ_L_top Θ_L_inv_top Θ_R_top Θ_R_inv_top : Cn n → Cn n)
    (γ_top κ_top lam_prime_top : ℝ)
    (htw2_top : IsTowerLinkTW2 (NGamma n S_pt.q S_pt.T) S_pt.T g k Ctow C_E_star κ_star
      PT.Λ_k (PT.sys ⟨k - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).ψ sys_next.ψ
      H_top E_top E_inv_top Θ_L_top Θ_L_inv_top Θ_R_top Θ_R_inv_top γ_top κ_top)
    (htw3_top : IsTowerLinkTW3 (towerRg (NGamma n S_pt.q S_pt.T) g)
      (PT.rank (k - 1)) k PT.Λ_k
      (PT.sys ⟨k - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).rSys sys_next.rSys
      (PT.sys ⟨k - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).Pi sys_next.Pi
      H_top γ_top κ_top)
    (htw4_top : IsTowerLinkTW4 S_pt PT.Λ_k lam_next lam_prime_top γ_top)
    {m : ℕ} (hm : m = k) (hm_lt : m < k + 1) :
    let PT' := PT.snoc hk sys_next hΛ_next H_top E_top E_inv_top
      Θ_L_top Θ_L_inv_top Θ_R_top Θ_R_inv_top γ_top κ_top lam_prime_top
      htw2_top htw3_top htw4_top
    PT'.rank m = p_next ∧
    (PT'.sys ⟨m, hm_lt⟩).ψ = sys_next.ψ ∧
    (PT'.sys ⟨m, hm_lt⟩).rSys = sys_next.rSys ∧
    (PT'.sys ⟨m, hm_lt⟩).Pi = sys_next.Pi := by
  subst hm
  simp [snoc]

private theorem cast_Λ_k {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (PT : PartialTower S_pt g P Ctow C_E_star κ_star k₁) :
    (hk ▸ PT : PartialTower S_pt g P Ctow C_E_star κ_star k₂).Λ_k = PT.Λ_k := by
  subst hk; rfl

private def toTower (PT : PartialTower S_pt g P Ctow C_E_star κ_star (n - S_pt.q + 1))
    (hg : g ≤ NGamma n S_pt.q S_pt.T) (hCtow : 0 ≤ Ctow) (hCE : 0 < C_E_star)
    (hκ : κ_star ∈ Set.Ioc (0 : ℝ) 1) :
    Tower S_pt g P Ctow C_E_star κ_star PT.Λ_k where
  hg := hg
  hCtow_nonneg := hCtow
  hCE_pos := hCE
  hκ_star := hκ
  hΛ_d_mem := PT.hΛ_mem
  hΛ_d_len := PT.hΛ_len
  rank := fun idx => PT.rank idx.val
  sys := PT.sys
  tw1_multitype := PT.tw1
  H := PT.H
  E := PT.E
  E_inv := PT.E_inv
  Θ_L := PT.Θ_L
  Θ_L_inv := PT.Θ_L_inv
  Θ_R := PT.Θ_R
  Θ_R_inv := PT.Θ_R_inv
  γ := PT.γ
  κ := PT.κ
  lam_prime := PT.lam_prime
  tw2 := PT.tw2
  tw3 := PT.tw3
  tw4 := PT.tw4

end PartialTower

/-! ### 10. Public `constantOrder` API and Stage-8 theorems (`Stage8Concl`) -/

namespace constantOrder

variable {n : ℕ} {S : standing n}

theorem δ₀_star_pos (ord : constantOrder S) : 0 < ord.δ₀_star :=
  ord.hδ₀_star_mem.1

theorem δ₀_star_lt_one (ord : constantOrder S) : ord.δ₀_star < 1 :=
  ord.hδ₀_star_mem.2

theorem lt_one_of_mem (ord : constantOrder S) {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) :
    δ₀ < 1 :=
  lt_of_le_of_lt hδ₀.2 ord.δ₀_star_lt_one

/-- Standing data at `z₀' ∈ ord.V ∩ bΩ` and `δ₀ ∈ (0, ord.δ₀_star]`. -/
noncomputable abbrev standingAt (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (z₀' : Cn n) (hzV : z₀' ∈ ord.V) (hzf : z₀' ∈ frontier S.Ω) : StandingData n :=
  ord.toConstantOrderUpToStage6.standingDataAt hδ₀.1 (ord.lt_one_of_mem hδ₀) z₀' hzV hzf

/-- Specialization of `Tower` to the Stage-4 constants `(K^*(g), C_tow(g), C_E^*, κ_*)` of `ord` at
a boundary point `z₀' ∈ ord.V ∩ bΩ` and scale `δ₀ ∈ (0, ord.δ₀_star]` (`c87:thm:7.4`, `c87:thm:8.1`,
`c87:aux:W8-supply`). -/
abbrev TowerAt (ord : constantOrder S) {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (z₀' : Cn n) (hzV : z₀' ∈ ord.V) (hzf : z₀' ∈ frontier S.Ω)
    (g : ℕ) (Λ_d : _root_.List ℝ) : Type :=
  Tower (ord.standingAt hδ₀ z₀' hzV hzf) g
    (ord.KStar g) (ord.Ctow g) ord.C_E_star ord.κ_star Λ_d

/-- Monotonic transfer of all Stage-7 smallness inequalities to any `δ₀ ∈ (0, ord.δ₀_star]`. -/
theorem δ₀_le_deltaSix_KStar (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) {g : ℕ} (hg : g ≤ S.NGammaVal) :
    δ₀ ≤ deltaSix n S.q S.T (ord.KStar g).B :=
  hδ₀.2.trans (ord.hδ₀_le_deltaSix_KStar g hg)

theorem δ₀_le_deltaFiveOne_KStar (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) {g : ℕ} (hg : g ≤ S.NGammaVal) :
    δ₀ ≤ (ord.KStar g).B.deltaFiveOne n S.q S.T :=
  (ord.δ₀_le_deltaSix_KStar hδ₀ hg).trans (deltaSix_le_deltaFiveOne n S.q S.T _)

theorem δ₀_le_deltaSix_frakK (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) {K : ConstPackage} (hK : K ∈ ord.frakK) :
    δ₀ ≤ deltaSix n S.q S.T K.B :=
  hδ₀.2.trans (ord.hδ₀_le_deltaSix_frakK K hK)

theorem δ₀_le_tail (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) :
    δ₀ ≤ ord.thr.δ_tail :=
  hδ₀.2.trans ord.hδ₀_le_tail

theorem δ₀_le_73 (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) {K : ConstPackage} (hK : K ∈ ord.frakK) :
    δ₀ ≤ ord.thr.δ_73 K :=
  hδ₀.2.trans (ord.hδ₀_le_73 K hK)

theorem δ₀_le_init (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) :
    δ₀ ≤ ord.thr.δ_init :=
  hδ₀.2.trans ord.hδ₀_le_init

theorem δ₀_le_r₀_pow (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) :
    δ₀ ≤ ord.r₀ ^ 4 :=
  hδ₀.2.trans ord.hδ₀_le_r₀_pow

theorem δ₀_le_tr (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) {g : ℕ} (hg : g < S.NGammaVal) :
    δ₀ ≤ ord.thr.δ_tr g :=
  hδ₀.2.trans (ord.hδ₀_le_tr g hg)

theorem lift_rpow_le_eta (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) {g : ℕ} (hg : g ≤ S.NGammaVal) :
    ord.C_lift_g g * Real.rpow δ₀ (1 / 4) ≤ min (ord.η_ren_g g) 1 := by
  have hrp : Real.rpow δ₀ (1 / 4) ≤ Real.rpow ord.δ₀_star (1 / 4) :=
    Real.rpow_le_rpow hδ₀.1.le hδ₀.2 (by norm_num)
  calc ord.C_lift_g g * Real.rpow δ₀ (1 / 4)
      ≤ ord.C_lift_max * Real.rpow ord.δ₀_star (1 / 4) :=
        mul_le_mul (ord.ops.C_lift_g_le_max S hg) hrp (Real.rpow_nonneg hδ₀.1.le _)
          (ord.ops.C_lift_max_pos S).le
    _ ≤ min ord.η_ren_min 1 := ord.hδ₀_lift_le_eta
    _ ≤ min (ord.η_ren_g g) 1 := min_le_min_right 1 (ord.ops.η_ren_min_le_g S hg)

theorem lift_rpow_lt_one (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) {g : ℕ} (hg : g ≤ S.NGammaVal) :
    ord.C_lift_g g * Real.rpow δ₀ (1 / 4) < 1 := by
  have hrp : Real.rpow δ₀ (1 / 4) ≤ Real.rpow ord.δ₀_star (1 / 4) :=
    Real.rpow_le_rpow hδ₀.1.le hδ₀.2 (by norm_num)
  exact lt_of_le_of_lt
    (mul_le_mul (ord.ops.C_lift_g_le_max S hg) hrp (Real.rpow_nonneg hδ₀.1.le _)
      (ord.ops.C_lift_max_pos S).le)
    ord.hδ₀_lift_lt_one

/-- `4 C_ren(g) C_lift(g) δ₀^{1/4} ≤ R_g - R_{g+1}`
(Convention 32.18 Stage 7, `c87:aux:W7b-retained-link` Step 3, `c87:thm:8.1` Step 1). -/
theorem ren_lift_le_quarter_step (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) {g : ℕ} (hg : g ≤ S.NGammaVal) :
    4 * ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4) ≤
      towerRg S.NGammaVal g - towerRg S.NGammaVal (g + 1) := by
  rw [towerRg_step]
  have hrp : Real.rpow δ₀ (1 / 4) ≤ Real.rpow ord.δ₀_star (1 / 4) :=
    Real.rpow_le_rpow hδ₀.1.le hδ₀.2 (by norm_num)
  have h1 : 4 * ord.C_ren_g g ≤ 4 * ord.C_ren_max :=
    mul_le_mul_of_nonneg_left (ord.ops.C_ren_g_le_max S hg) (by norm_num)
  have h2 : 4 * ord.C_ren_g g * ord.C_lift_g g ≤ 4 * ord.C_ren_max * ord.C_lift_max :=
    mul_le_mul h1 (ord.ops.C_lift_g_le_max S hg) (ord.ops.hC_lift_fn _).le
      (mul_nonneg (by norm_num) (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_C_ren_max S)).le)
  exact (mul_le_mul h2 hrp (Real.rpow_nonneg hδ₀.1.le _)
    (mul_nonneg (mul_nonneg (by norm_num)
      (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_C_ren_max S)).le)
      (ord.ops.C_lift_max_pos S).le)).trans ord.hδ₀_ren_lift

theorem ctow_sq_le (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) {g : ℕ} (hg : g ≤ S.NGammaVal) :
    ord.Ctow g * δ₀ ^ 2 ≤ 1 / (4 * ((S.NGammaVal : ℝ) + 1)) := by
  have hsq : δ₀ ^ 2 ≤ ord.δ₀_star ^ 2 := pow_le_pow_left₀ hδ₀.1.le hδ₀.2 2
  exact (mul_le_mul_of_nonneg_left hsq
    (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S g)).le).trans (ord.hδ₀_ctow g hg)

theorem ce_rpow_le (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) :
    ord.C_E_star * Real.rpow δ₀ (1 / (S.T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 3) := by
  have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
  have hrp : Real.rpow δ₀ (1 / (S.T : ℝ)) ≤ Real.rpow ord.δ₀_star (1 / (S.T : ℝ)) :=
    Real.rpow_le_rpow hδ₀.1.le hδ₀.2 (one_div_pos.mpr hT_pos).le
  exact (mul_le_mul_of_nonneg_left hrp (ord.ops.C_E_star_pos S).le).trans ord.hδ₀_ce

theorem c63_mul_le_half (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star) :
    ord.thr.C_63 * δ₀ ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left hδ₀.2 ord.thr.hC_63_pos.le).trans ord.hδ₀_c63

/-- Initial tracked system `ℬ_1` on `P_2` at any `z₀' ∈ ord.V ∩ bΩ` and `δ₀ ∈ (0, ord.δ₀_star]`
(`c87:aux:W7b-initial`). -/
theorem exists_initial (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (z₀' : Cn n) (hzV : z₀' ∈ ord.V) (hzf : z₀' ∈ frontier S.Ω) :
    ∃ sys₁ : Tracked 2 (ord.standingAt hδ₀ z₀' hzV hzf) ord.ops.K₁ 0 1,
      sys₁.Λ = [1] ∧
      sys₁.ψ = ord.ψ₁ z₀' ∧
      sys₁.ψInv = ord.ψ₁Inv z₀' ∧
      sys₁.κ = ord.r₀ ∧
      sys₁.M = fun _ => ord.r₀ := by
  have hz_cb : z₀' ∈ Metric.closedBall S.z₀ ord.rad_U₁ ∩ frontier S.Ω :=
    ⟨ord.V_subset_closedBall_U₁ hzV, hzf⟩
  obtain ⟨pre, hx, hΛ, hψ, hψInv, hκ, hM⟩ :=
    ord.h7.init_thr_sound hz_cb hδ₀.1 (ord.lt_one_of_mem hδ₀)
      (ord.δ₀_le_init hδ₀) (ord.δ₀_le_r₀_pow hδ₀)
  have hK₁_dom : ord.ops.K₁.Dominates ord.KStarAll :=
    ord.frakK_dominates_KStarAll (ord.ops.K₁_mem_frakK S)
  have hiv : pre.SatisfiesIv :=
    ord.h7.tail_sound hδ₀.1 (ord.lt_one_of_mem hδ₀) (ord.δ₀_le_tail hδ₀) hzV hzf pre hK₁_dom
  exact ⟨pre.toTracked hiv hx, hΛ, hψ, hψInv, hκ, hM⟩

/-- Fresh-link extension for any `K ∈ ord.frakK` (`c87:thm:7.3` + `c87:aux:W7b-fresh-link`):
produces both the extended `Tracked` system with package `ord.ops.F73 K` (using output-package closure
`(ord.ops.F73 K).Dominates ord.KStarAll`) and `(TW2)`–`(TW4)` at any generation `g`. -/
theorem exists_freshLink (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hzV : z₀' ∈ ord.V) (hzf : z₀' ∈ frontier S.Ω)
    {R₀ R : ℝ} {K : ConstPackage} (hK : K ∈ ord.frakK) {p v : ℕ} (hv : v ≤ n - S.q)
    (sys : Tracked R₀ (ord.standingAt hδ₀ z₀' hzV hzf) K p v)
    (hR : R ∈ Set.Icc (1 : ℝ) 2) (g : ℕ) :
    ∃ (out : ExtStepCoreOut R (ord.ops.F73 K) hv sys (ord.ops.κ_fn K) (ord.ops.C_E_fn K))
      (hiv : out.pre.SatisfiesIv),
      let sys_next := out.pre.toTracked hiv out.satX
      IsTowerLinkTW2 S.NGammaVal S.T g v (ord.Ctow g) ord.C_E_star ord.κ_star sys.Λ
        sys.ψ sys_next.ψ out.E out.E out.EInv
        _root_.id _root_.id _root_.id _root_.id out.γ out.κ ∧
      IsTowerLinkTW3 R p v sys.Λ sys.rSys sys_next.rSys sys.Pi sys_next.Pi out.E out.γ out.κ ∧
      IsTowerLinkTW4 (ord.standingAt hδ₀ z₀' hzV hzf) sys.Λ out.lamNext out.lamSucc out.γ := by
  obtain ⟨out⟩ := ord.h7.ext_thr_sound K hK hδ₀.1 (ord.lt_one_of_mem hδ₀)
    (ord.V_subset_U₀ hzV) hzf hv sys hR
    (ord.δ₀_le_deltaSix_frakK hδ₀ hK) (ord.δ₀_le_73 hδ₀ hK)
  have hK_out_dom : (ord.ops.F73 K).Dominates ord.KStarAll :=
    ord.F73_frakK_dominates_KStarAll hK
  have hiv : out.pre.SatisfiesIv :=
    ord.h7.tail_sound hδ₀.1 (ord.lt_one_of_mem hδ₀) (ord.δ₀_le_tail hδ₀) hzV hzf out.pre hK_out_dom
  have hCtow : 0 ≤ ord.Ctow g := (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S g)).le
  exact ⟨out, hiv,
    out.toTW2 S.NGammaVal g hCtow (ord.ops.le_C_E_star S hK) (ord.ops.κ_star_le S hK),
    out.tw3, out.toTW4⟩

/-- Retained-link persistence of `(TW2)` and `(TW3)` at generation `g + 1` (`c87:aux:W7b-retained-link`). -/
theorem retainedLink_tw2_tw3 (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hz₀V : z₀' ∈ ord.V) (hz₀f : z₀' ∈ frontier S.Ω)
    {g : ℕ} (hg : g < S.NGammaVal) {Λ_d : _root_.List ℝ}
    (T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d)
    {z' : Cn n} (hz'V : z' ∈ ord.V) (hz'f : z' ∈ frontier S.Ω)
    (idx : Fin (n - S.q))
    (ren_curr : RenStepCoreOut
      (ord.standingAt hδ₀ z' hz'V hz'f)
      (towerRg S.NGammaVal (g + 1)) (ord.ops.Fren (ord.KStar g))
      (T₀.sys idx.castSucc) ((T₀.sys idx.castSucc).ψInv z') (ord.C_ren_g g)
      (ord.C_lift_g g * Real.rpow
        ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4)))
    (ren_next : RenStepCoreOut
      (ord.standingAt hδ₀ z' hz'V hz'f)
      (towerRg S.NGammaVal (g + 1)) (ord.ops.Fren (ord.KStar g))
      (T₀.sys idx.succ) ((T₀.sys idx.succ).ψInv z') (ord.C_ren_g g)
      (ord.C_lift_g g * Real.rpow
        ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4))) :
    IsTowerLinkTW2 S.NGammaVal S.T (g + 1) (idx.val + 1)
      (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star (Λ_d.take (idx.val + 1))
      ren_curr.pre.ψ ren_next.pre.ψ
      (ren_curr.ΘInv ∘ T₀.H idx ∘ ren_next.Θ) (T₀.E idx) (T₀.E_inv idx)
      (T₀.Θ_L idx ∘ ren_curr.Θ) (ren_curr.ΘInv ∘ T₀.Θ_L_inv idx)
      (T₀.Θ_R idx ∘ ren_next.Θ) (ren_next.ΘInv ∘ T₀.Θ_R_inv idx)
      (T₀.γ idx) (T₀.κ idx) ∧
    IsTowerLinkTW3 (towerRg S.NGammaVal (g + 1)) (T₀.rank idx.castSucc) (idx.val + 1)
      (Λ_d.take (idx.val + 1)) ren_curr.pre.rSys ren_next.pre.rSys
      ren_curr.pre.Pi ren_next.pre.Pi
      (ren_curr.ΘInv ∘ T₀.H idx ∘ ren_next.Θ) (T₀.γ idx) (T₀.κ idx) := by
  let S_pt := ord.standingAt hδ₀ z₀' hz₀V hz₀f
  let N := S.NGammaVal
  let γ := T₀.γ idx
  let η_star := ord.C_lift_g g * Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4)
  let s := 1 / ((N : ℝ) + 1)
  have hg_le : g ≤ N := hg.le
  have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
  have hγ_pos : 0 < γ := T₀.γ_pos idx
  have hγ_lt : γ < 1 := T₀.γ_lt_one idx
  have hγ_le_δ₀ : γ ≤ δ₀ := T₀.γ_le_δ₀ idx
  -- Step 1 (`c87:aux:W7b-shift-small`): `η_star ≤ γ³`
  have hη_le_γ3 : η_star ≤ γ ^ 3 := by
    have hdel_pow := T₀.delta_seqPlus_top_le_pow_γ idx
    have h16 : 16 ≤ S.T ^ (n + 1) := by
      have h3T : 3 ≤ S.T := S.three_le_T
      have h3n : 3 ≤ n + 1 := Nat.succ_le_succ S.two_le_n
      calc 16 ≤ 3 ^ 3 := by decide
        _ ≤ S.T ^ 3 := Nat.pow_le_pow_left h3T 3
        _ ≤ S.T ^ (n + 1) := Nat.pow_le_pow_right S.one_le_T h3n
    have hpow16 : S_pt.delta (seqPlus S.T Λ_d) ≤ (γ ^ 4) ^ 4 := by
      calc S_pt.delta (seqPlus S.T Λ_d)
          ≤ γ ^ (S.T ^ (n + 1)) := hdel_pow
        _ ≤ γ ^ 16 := pow_le_pow_of_le_one hγ_pos.le hγ_lt.le h16
        _ = (γ ^ 4) ^ 4 := by ring
    have hrp4 : Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ γ ^ 4 :=
      rpow_quarter_le_of_le_pow_four (S_pt.delta_pos _).le (pow_pos hγ_pos 4) hpow16
    have hδ_lt_one : δ₀ < 1 := ord.lt_one_of_mem hδ₀
    have hγ_le_rp : γ ≤ Real.rpow δ₀ (1 / 4) := by
      have h1 : δ₀ ≤ Real.rpow δ₀ (1 / 4) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hδ₀.1 hδ_lt_one.le
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
      exact hγ_le_δ₀.trans h1
    have hγ4_le : γ ^ 4 ≤ Real.rpow δ₀ (1 / 4) * γ ^ 3 := by
      calc γ ^ 4 = γ * γ ^ 3 := by ring
        _ ≤ Real.rpow δ₀ (1 / 4) * γ ^ 3 :=
            mul_le_mul_of_nonneg_right hγ_le_rp (pow_nonneg hγ_pos.le 3)
    calc η_star = ord.C_lift_g g * Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4) := rfl
      _ ≤ ord.C_lift_g g * (Real.rpow δ₀ (1 / 4) * γ ^ 3) :=
          mul_le_mul_of_nonneg_left (hrp4.trans hγ4_le) (ord.ops.hC_lift_fn _).le
      _ = (ord.C_lift_g g * Real.rpow δ₀ (1 / 4)) * γ ^ 3 := by ring
      _ ≤ 1 * γ ^ 3 :=
          mul_le_mul_of_nonneg_right (ord.lift_rpow_lt_one hδ₀ hg_le).le (pow_nonneg hγ_pos.le 3)
      _ = γ ^ 3 := one_mul _
  -- Step 3: `C_ren(g) * η_star ≤ s / 4`
  have hcren_η_le : ord.C_ren_g g * η_star ≤ s / 4 := by
    have hdel_le : S_pt.delta (seqPlus S.T Λ_d) ≤ δ₀ :=
      deltaScale_le_self S.one_le_T hδ₀.1.le (ord.lt_one_of_mem hδ₀).le _
    have hrp_le : Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ Real.rpow δ₀ (1 / 4) :=
      Real.rpow_le_rpow (S_pt.delta_pos _).le hdel_le (by norm_num)
    have hη_le : η_star ≤ ord.C_lift_g g * Real.rpow δ₀ (1 / 4) :=
      mul_le_mul_of_nonneg_left hrp_le (ord.ops.hC_lift_fn _).le
    have h4 := ord.ren_lift_le_quarter_step hδ₀ hg_le
    rw [towerRg_step] at h4
    have hcren_nn : 0 ≤ 4 * ord.C_ren_g g :=
      mul_nonneg (by norm_num) (lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)).le
    have hmul4 : 4 * (ord.C_ren_g g * η_star) ≤ s := by
      calc 4 * (ord.C_ren_g g * η_star)
          = (4 * ord.C_ren_g g) * η_star := by ring
        _ ≤ (4 * ord.C_ren_g g) * (ord.C_lift_g g * Real.rpow δ₀ (1 / 4)) :=
            mul_le_mul_of_nonneg_left hη_le hcren_nn
        _ = 4 * ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4) := by ring
        _ ≤ s := h4
    linarith
  have hs_mem : s ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hs_quarter_le_s : s / 4 ≤ s := by linarith [hs_mem.1]
  let ρ := towerSg N (g + 1)
  have hρ_pos : 0 < ρ := lt_trans (by norm_num : (0 : ℝ) < 3) (three_lt_towerSg hg1_le)
  have hρ_add_s : ρ + s = towerSg N g := by
    have hstep := towerSg_step N g
    dsimp [ρ, s]
    linarith
  have hρ_le_4 : ρ ≤ 4 := towerSg_le_four N (g + 1)
  have hSg_le_4 : towerSg N g ≤ 4 := towerSg_le_four N g
  have hρ_le_Sg : ρ ≤ towerSg N g := towerSg_anti N (Nat.le_succ g)
  have htw2_old := T₀.tw2 idx
  have hcomp : IsNearIdCompConst n S.T ord.ops.C_comp := ord.h4.comp_sound
  have hCcomp_ge1 : 1 ≤ ord.ops.C_comp := ord.ops.hC_comp
  have hCcomp_nn : 0 ≤ ord.ops.C_comp := lt_of_lt_of_le zero_lt_one hCcomp_ge1 |>.le
  have hγ3_le_γ2 : γ ^ 3 ≤ γ ^ 2 := by nlinarith [sq_nonneg γ, hγ_pos, hγ_lt]
  have hCtow_s : ord.Ctow g * γ ^ 2 ≤ s := by
    have h1 : ord.Ctow g * γ ^ 2 ≤ ord.Ctow g * δ₀ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hγ_le_δ₀ 2)
        (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S g)).le
    have h2 := ord.ctow_sq_le hδ₀ hg_le
    have h3 : 1 / (4 * ((N : ℝ) + 1)) ≤ s := by
      dsimp [s]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    exact (h1.trans h2).trans h3
  have hCtow_s3 : ord.Ctow g * γ ^ 3 ≤ s :=
    (mul_le_mul_of_nonneg_left hγ3_le_γ2
      (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S g)).le).trans hCtow_s
  have hren_curr_ρ : CTnorm S.T (closedPolydiscR n ρ) (ren_curr.Θ - _root_.id) ≤
      ord.C_ren_g g * η_star :=
    (CTnorm_mono_set (closedPolydiscR_mono hρ_le_4) (isCompact_closedPolydiscR 4)
      (ren_curr.Θ_poly.sub IsHolPolyMap.id).differentiable).trans ren_curr.Θ_norm
  have hren_curr_inv_Sg : CTnorm S.T (closedPolydiscR n (towerSg N g)) (ren_curr.ΘInv - _root_.id) ≤
      ord.C_ren_g g * η_star :=
    (CTnorm_mono_set (closedPolydiscR_mono hSg_le_4) (isCompact_closedPolydiscR 4)
      (ren_curr.ΘInv_poly.sub IsHolPolyMap.id).differentiable).trans ren_curr.ΘInv_norm
  have hren_next_ρ : CTnorm S.T (closedPolydiscR n ρ) (ren_next.Θ - _root_.id) ≤
      ord.C_ren_g g * η_star :=
    (CTnorm_mono_set (closedPolydiscR_mono hρ_le_4) (isCompact_closedPolydiscR 4)
      (ren_next.Θ_poly.sub IsHolPolyMap.id).differentiable).trans ren_next.Θ_norm
  have hren_next_inv_Sg : CTnorm S.T (closedPolydiscR n (towerSg N g)) (ren_next.ΘInv - _root_.id) ≤
      ord.C_ren_g g * η_star :=
    (CTnorm_mono_set (closedPolydiscR_mono hSg_le_4) (isCompact_closedPolydiscR 4)
      (ren_next.ΘInv_poly.sub IsHolPolyMap.id).differentiable).trans ren_next.ΘInv_norm
  have hcren_γ3 : ord.C_ren_g g * η_star ≤ ord.C_ren_g g * γ ^ 3 :=
    mul_le_mul_of_nonneg_left hη_le_γ3 (lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)).le
  have hs2 : towerImgRadius N (g + 1) - towerImgRadius N g = s / 2 := by
    rw [towerImgRadius_step]
    dsimp [s]
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hN1]
  have hCtow_mul : ord.Ctow g ≤ ord.ops.C_comp * ord.Ctow g :=
    le_mul_of_one_le_left (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S g)).le hCcomp_ge1
  have hCren_mul : ord.C_ren_g g ≤ ord.ops.C_comp * ord.C_ren_g g :=
    le_mul_of_one_le_left (lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)).le hCcomp_ge1
  -- Check `H_tilde (P̄_2) ⊆ P_{towerImgRadius N (g + 1)}`
  have hH_tilde_maps :
      Set.MapsTo (ren_curr.ΘInv ∘ T₀.H idx ∘ ren_next.Θ)
        (closedPolydiscR n 2) (polydiscR n (towerImgRadius N (g + 1))) := by
    intro w hw j
    let u := ren_next.Θ w
    have hw4 : w ∈ closedPolydiscR n 4 := closedPolydiscR_mono (by norm_num) hw
    have hu_sub_w : supNorm (u - w) ≤ ord.C_ren_g g * η_star :=
      (supNorm_sub_id_le_CTnorm_closedPolydiscR S.T ren_next.Θ_poly.continuous hw4).1.trans
        ren_next.Θ_norm
    have hu3 : u ∈ closedPolydiscR n 3 := by
      intro m
      have hc : ‖u m - w m‖ ≤ 1 := by
        simpa using (Catlin.Cited.norm_coord_le_cnSupNorm (u - w) m).trans
          (hu_sub_w.trans (hcren_η_le.trans (by linarith [hs_mem.2] : s / 4 ≤ 1)))
      have htri : ‖u m‖ ≤ ‖w m‖ + ‖u m - w m‖ := by
        calc ‖u m‖ = ‖w m + (u m - w m)‖ := by ring_nf
          _ ≤ ‖w m‖ + ‖u m - w m‖ := norm_add_le _ _
      linarith [hw m]
    have hw3 : w ∈ closedPolydiscR n 3 := closedPolydiscR_mono (by norm_num) hw
    have hH_lip : supNorm (T₀.H idx u - T₀.H idx w) ≤ ord.C_ren_g g * η_star := by
      have h14 := towerLink_lip_on_three S.one_le_n S.one_le_T hg_le
        (ord.ctow_sq_le hδ₀ hg_le) (ord.ce_rpow_le hδ₀) htw2_old hγ_le_δ₀ hu3 hw3
      exact (h14.trans (mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ℝ) ≤ 1)
        (Catlin.Cited.cnSupNorm_nonneg _))).trans (by simpa using hu_sub_w)
    have hHw_lt : ‖T₀.H idx w j‖ < towerImgRadius N g := htw2_old.H_mapsTo hw j
    have hHu4 : T₀.H idx u ∈ closedPolydiscR n 4 := by
      intro m
      have hHm_lt : ‖T₀.H idx w m‖ < towerImgRadius N g := htw2_old.H_mapsTo hw m
      have himg_lt1 : towerImgRadius N (g + 1) < 1 := towerImgRadius_lt_one hg1_le
      have hc : ‖T₀.H idx u m - T₀.H idx w m‖ ≤ ord.C_ren_g g * η_star := by
        simpa using (Catlin.Cited.norm_coord_le_cnSupNorm (T₀.H idx u - T₀.H idx w) m).trans hH_lip
      have htri : ‖T₀.H idx u m‖ ≤ ‖T₀.H idx w m‖ + ‖T₀.H idx u m - T₀.H idx w m‖ := by
        calc ‖T₀.H idx u m‖ = ‖T₀.H idx w m + (T₀.H idx u m - T₀.H idx w m)‖ := by ring_nf
          _ ≤ ‖T₀.H idx w m‖ + ‖T₀.H idx u m - T₀.H idx w m‖ := norm_add_le _ _
      linarith
    have hinv_disp : supNorm (ren_curr.ΘInv (T₀.H idx u) - T₀.H idx u) ≤ ord.C_ren_g g * η_star :=
      (supNorm_sub_id_le_CTnorm_closedPolydiscR S.T ren_curr.ΘInv_poly.continuous hHu4).1.trans
        ren_curr.ΘInv_norm
    have hc1 : ‖T₀.H idx u j - T₀.H idx w j‖ ≤ ord.C_ren_g g * η_star := by
      simpa using (Catlin.Cited.norm_coord_le_cnSupNorm (T₀.H idx u - T₀.H idx w) j).trans hH_lip
    have hc2 : ‖ren_curr.ΘInv (T₀.H idx u) j - T₀.H idx u j‖ ≤ ord.C_ren_g g * η_star := by
      simpa using (Catlin.Cited.norm_coord_le_cnSupNorm
        (ren_curr.ΘInv (T₀.H idx u) - T₀.H idx u) j).trans hinv_disp
    have htri : ‖ren_curr.ΘInv (T₀.H idx u) j‖ ≤
        ‖T₀.H idx w j‖ + ‖T₀.H idx u j - T₀.H idx w j‖ +
          ‖ren_curr.ΘInv (T₀.H idx u) j - T₀.H idx u j‖ := by
      calc ‖ren_curr.ΘInv (T₀.H idx u) j‖
          = ‖T₀.H idx w j + (T₀.H idx u j - T₀.H idx w j) +
              (ren_curr.ΘInv (T₀.H idx u) j - T₀.H idx u j)‖ := by ring_nf
        _ ≤ ‖T₀.H idx w j + (T₀.H idx u j - T₀.H idx w j)‖ +
              ‖ren_curr.ΘInv (T₀.H idx u) j - T₀.H idx u j‖ := norm_add_le _ _
        _ ≤ ‖T₀.H idx w j‖ + ‖T₀.H idx u j - T₀.H idx w j‖ +
              ‖ren_curr.ΘInv (T₀.H idx u) j - T₀.H idx u j‖ :=
            add_le_add (norm_add_le _ _) le_rfl
    change ‖ren_curr.ΘInv (T₀.H idx u) j‖ < towerImgRadius N (g + 1)
    linarith
  have htw2_new : IsTowerLinkTW2 N S.T (g + 1) (idx.val + 1)
      (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star (Λ_d.take (idx.val + 1))
      ren_curr.pre.ψ ren_next.pre.ψ
      (ren_curr.ΘInv ∘ T₀.H idx ∘ ren_next.Θ) (T₀.E idx) (T₀.E_inv idx)
      (T₀.Θ_L idx ∘ ren_curr.Θ) (ren_curr.ΘInv ∘ T₀.Θ_L_inv idx)
      (T₀.Θ_R idx ∘ ren_next.Θ) (ren_next.ΘInv ∘ T₀.Θ_R_inv idx)
      γ (T₀.κ idx) :=
    { ψ_comp := by
        funext z
        exact (congrFun ren_next.pre_ψ z).trans
          ((congrFun htw2_old.ψ_comp (ren_next.Θ z)).trans
            ((congrArg (T₀.sys idx.castSucc).ψ
              (ren_curr.Θ_rightInv (T₀.H idx (ren_next.Θ z))).symm).trans
              (congrFun ren_curr.pre_ψ
                (ren_curr.ΘInv (T₀.H idx (ren_next.Θ z)))).symm))
      H_fact := funext fun z =>
        congrArg ren_curr.ΘInv (congrFun htw2_old.H_fact (ren_next.Θ z))
      H_zero :=
        (congrArg (fun x => ren_curr.ΘInv (T₀.H idx x)) ren_next.Θ_zero).trans
          ((congrArg ren_curr.ΘInv (T₀.lift_step_eq idx z').symm).trans
            ((congrArg ren_curr.ΘInv ren_curr.Θ_zero.symm).trans
              (ren_curr.Θ_leftInv 0)))
      H_mapsTo := hH_tilde_maps
      E_poly := htw2_old.E_poly
      E_inv_poly := htw2_old.E_inv_poly
      E_leftInv := htw2_old.E_leftInv
      E_rightInv := htw2_old.E_rightInv
      E_zero := htw2_old.E_zero
      E_head := htw2_old.E_head
      E_tail := htw2_old.E_tail
      E_norm := htw2_old.E_norm
      γ_mem := htw2_old.γ_mem
      κ_mem := htw2_old.κ_mem
      Θ_L_poly := htw2_old.Θ_L_poly.comp ren_curr.Θ_poly
      Θ_L_inv_poly := ren_curr.ΘInv_poly.comp htw2_old.Θ_L_inv_poly
      Θ_L_leftInv := fun z =>
        (congrArg ren_curr.ΘInv (htw2_old.Θ_L_leftInv (ren_curr.Θ z))).trans
          (ren_curr.Θ_leftInv z)
      Θ_L_rightInv := fun z =>
        (congrArg (T₀.Θ_L idx) (ren_curr.Θ_rightInv (T₀.Θ_L_inv idx z))).trans
          (htw2_old.Θ_L_rightInv z)
      Θ_R_poly := htw2_old.Θ_R_poly.comp ren_next.Θ_poly
      Θ_R_inv_poly := ren_next.ΘInv_poly.comp htw2_old.Θ_R_inv_poly
      Θ_R_leftInv := fun z =>
        (congrArg ren_next.ΘInv (htw2_old.Θ_R_leftInv (ren_next.Θ z))).trans
          (ren_next.Θ_leftInv z)
      Θ_R_rightInv := fun z =>
        (congrArg (T₀.Θ_R idx) (ren_next.Θ_rightInv (T₀.Θ_R_inv idx z))).trans
          (htw2_old.Θ_R_rightInv z)
      Θ_L_upper := htw2_old.Θ_L_upper.comp ren_curr.Θ_upper
      Θ_R_upper := htw2_old.Θ_R_upper.comp ren_next.Θ_upper
      Θ_L_trans := htw2_old.Θ_L_trans.comp ren_curr.Θ_trans
      Θ_R_trans := htw2_old.Θ_R_trans.comp ren_next.Θ_trans
      Θ_L_norm := by
        have hc := hcomp.comp_sub_id hρ_pos hs_mem htw2_old.Θ_L_poly.differentiable
          ren_curr.Θ_poly.differentiable
          (hren_curr_ρ.trans (hcren_η_le.trans hs_quarter_le_s))
        rw [hρ_add_s] at hc
        have hb1 : CTnorm S.T (closedPolydiscR n ρ) (ren_curr.Θ - _root_.id) ≤
            ord.ops.C_comp * ord.C_ren_g g * γ ^ 2 :=
          (hren_curr_ρ.trans (hcren_γ3.trans
            (mul_le_mul_of_nonneg_left hγ3_le_γ2
              (lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)).le))).trans
            (mul_le_mul_of_nonneg_right hCren_mul (sq_nonneg γ))
        have hL_old : CTnorm S.T (closedPolydiscR n (towerSg N g)) (T₀.Θ_L idx - _root_.id) ≤
            ord.Ctow g * γ ^ 2 := htw2_old.Θ_L_norm
        have hb2 : ord.ops.C_comp *
            CTnorm S.T (closedPolydiscR n (towerSg N g)) (T₀.Θ_L idx - _root_.id) ≤
            ord.ops.C_comp * (ord.Ctow g * γ ^ 2) :=
          mul_le_mul_of_nonneg_left hL_old hCcomp_nn
        change CTnorm S.T (closedPolydiscR n ρ) (T₀.Θ_L idx ∘ ren_curr.Θ - _root_.id) ≤
          ord.ops.C_comp * (ord.Ctow g + ord.C_ren_g g) * γ ^ 2
        linarith
      Θ_L_inv_norm := by
        have hLinv_ρ : CTnorm S.T (closedPolydiscR n ρ) (T₀.Θ_L_inv idx - _root_.id) ≤
            ord.Ctow g * γ ^ 2 :=
          (CTnorm_mono_set (closedPolydiscR_mono hρ_le_Sg) (isCompact_closedPolydiscR _)
            (htw2_old.Θ_L_inv_poly.sub IsHolPolyMap.id).differentiable).trans htw2_old.Θ_L_inv_norm
        have hc := hcomp.comp_sub_id hρ_pos hs_mem ren_curr.ΘInv_poly.differentiable
          htw2_old.Θ_L_inv_poly.differentiable (hLinv_ρ.trans hCtow_s)
        rw [hρ_add_s] at hc
        have hb1 : CTnorm S.T (closedPolydiscR n ρ) (T₀.Θ_L_inv idx - _root_.id) ≤
            ord.ops.C_comp * ord.Ctow g * γ ^ 2 :=
          hLinv_ρ.trans (mul_le_mul_of_nonneg_right hCtow_mul (sq_nonneg γ))
        have hb2 : ord.ops.C_comp *
            CTnorm S.T (closedPolydiscR n (towerSg N g)) (ren_curr.ΘInv - _root_.id) ≤
            ord.ops.C_comp * (ord.C_ren_g g * γ ^ 2) :=
          mul_le_mul_of_nonneg_left (hren_curr_inv_Sg.trans (hcren_γ3.trans
            (mul_le_mul_of_nonneg_left hγ3_le_γ2
              (lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)).le))) hCcomp_nn
        change CTnorm S.T (closedPolydiscR n ρ) (ren_curr.ΘInv ∘ T₀.Θ_L_inv idx - _root_.id) ≤
          ord.ops.C_comp * (ord.Ctow g + ord.C_ren_g g) * γ ^ 2
        linarith
      Θ_R_norm := by
        have hc := hcomp.comp_sub_id hρ_pos hs_mem htw2_old.Θ_R_poly.differentiable
          ren_next.Θ_poly.differentiable
          (hren_next_ρ.trans (hcren_η_le.trans hs_quarter_le_s))
        rw [hρ_add_s] at hc
        have hb1 : CTnorm S.T (closedPolydiscR n ρ) (ren_next.Θ - _root_.id) ≤
            ord.ops.C_comp * ord.C_ren_g g * γ ^ 3 :=
          (hren_next_ρ.trans hcren_γ3).trans
            (mul_le_mul_of_nonneg_right hCren_mul (pow_nonneg hγ_pos.le 3))
        have hR_old : CTnorm S.T (closedPolydiscR n (towerSg N g)) (T₀.Θ_R idx - _root_.id) ≤
            ord.Ctow g * γ ^ 3 := htw2_old.Θ_R_norm
        have hb2 : ord.ops.C_comp *
            CTnorm S.T (closedPolydiscR n (towerSg N g)) (T₀.Θ_R idx - _root_.id) ≤
            ord.ops.C_comp * (ord.Ctow g * γ ^ 3) :=
          mul_le_mul_of_nonneg_left hR_old hCcomp_nn
        change CTnorm S.T (closedPolydiscR n ρ) (T₀.Θ_R idx ∘ ren_next.Θ - _root_.id) ≤
          ord.ops.C_comp * (ord.Ctow g + ord.C_ren_g g) * γ ^ 3
        linarith
      Θ_R_inv_norm := by
        have hRinv_ρ : CTnorm S.T (closedPolydiscR n ρ) (T₀.Θ_R_inv idx - _root_.id) ≤
            ord.Ctow g * γ ^ 3 :=
          (CTnorm_mono_set (closedPolydiscR_mono hρ_le_Sg) (isCompact_closedPolydiscR _)
            (htw2_old.Θ_R_inv_poly.sub IsHolPolyMap.id).differentiable).trans htw2_old.Θ_R_inv_norm
        have hc := hcomp.comp_sub_id hρ_pos hs_mem ren_next.ΘInv_poly.differentiable
          htw2_old.Θ_R_inv_poly.differentiable (hRinv_ρ.trans hCtow_s3)
        rw [hρ_add_s] at hc
        have hb1 : CTnorm S.T (closedPolydiscR n ρ) (T₀.Θ_R_inv idx - _root_.id) ≤
            ord.ops.C_comp * ord.Ctow g * γ ^ 3 :=
          hRinv_ρ.trans (mul_le_mul_of_nonneg_right hCtow_mul (pow_nonneg hγ_pos.le 3))
        have hb2 : ord.ops.C_comp *
            CTnorm S.T (closedPolydiscR n (towerSg N g)) (ren_next.ΘInv - _root_.id) ≤
            ord.ops.C_comp * (ord.C_ren_g g * γ ^ 3) :=
          mul_le_mul_of_nonneg_left (hren_next_inv_Sg.trans hcren_γ3) hCcomp_nn
        change CTnorm S.T (closedPolydiscR n ρ) (ren_next.ΘInv ∘ T₀.Θ_R_inv idx - _root_.id) ≤
          ord.ops.C_comp * (ord.Ctow g + ord.C_ren_g g) * γ ^ 3
        linarith }
  refine ⟨htw2_new, ?_⟩
  -- Step 19: `(TW3)` on `P_{R_{g+1}}`
  refine
    { rSys_eq := fun i hi z hz => ?_
      Pi_eq := by
        change ren_next.pre.κ = ren_curr.pre.κ * γ * T₀.κ idx
        rw [ren_next.pre_Pi, ren_curr.pre_Pi]
        exact (T₀.tw3 idx).Pi_eq }
  have hi_next : i.val = 0 ∨ (T₀.rank idx.succ + 1 ≤ i.val ∧ i.val < idx.val + 2) := by
    rcases hi with hi0 | ⟨hp1, hlt⟩
    · exact Or.inl hi0
    · right
      have haux : T₀.rank idx.castSucc + 2 ≤ idx.val + 1 := by omega
      have hreq : T₀.rank idx.succ = T₀.rank idx.castSucc := T₀.rank_eq_of_aux idx haux
      exact ⟨hreq.symm ▸ hp1, by omega⟩
  have hz_cl4 : z ∈ closedPolydiscR n 4 := fun j =>
    (hz j).le.trans ((towerRg_le_two N (g + 1)).trans (by norm_num))
  have hz_cl2 : z ∈ closedPolydiscR n 2 := fun j =>
    (hz j).le.trans (towerRg_le_two N (g + 1))
  have hΘz_Rg : ren_next.Θ z ∈ polydiscR n (towerRg N g) := by
    intro j
    have hdisp := (supNorm_sub_id_le_CTnorm_closedPolydiscR S.T ren_next.Θ_poly.continuous hz_cl4).1.trans
      (ren_next.Θ_norm.trans hcren_η_le)
    have hc : ‖ren_next.Θ z j - z j‖ ≤ s / 4 := by
      simpa using (Catlin.Cited.norm_coord_le_cnSupNorm (ren_next.Θ z - z) j).trans hdisp
    have htri : ‖ren_next.Θ z j‖ ≤ ‖z j‖ + ‖ren_next.Θ z j - z j‖ := by
      calc ‖ren_next.Θ z j‖ = ‖z j + (ren_next.Θ z j - z j)‖ := by ring_nf
        _ ≤ ‖z j‖ + ‖ren_next.Θ z j - z j‖ := norm_add_le _ _
    have hstep := towerRg_step N g
    dsimp [s] at hc
    linarith [hz j, hs_mem.1]
  have hHz_Rg1 : (ren_curr.ΘInv ∘ T₀.H idx ∘ ren_next.Θ) z ∈
      polydiscR n (towerRg N (g + 1)) := by
    intro j
    exact lt_trans (hH_tilde_maps hz_cl2 j)
      (lt_trans (towerImgRadius_lt_one hg1_le) (one_lt_towerRg hg1_le))
  have he1 := ren_next.pre_rSys i hi_next z hz
  have he2 := (T₀.tw3 idx).rSys_eq i hi (ren_next.Θ z) hΘz_Rg
  have he3 : (T₀.sys idx.castSucc).rSys i (T₀.H idx (ren_next.Θ z)) =
      ren_curr.pre.rSys i ((ren_curr.ΘInv ∘ T₀.H idx ∘ ren_next.Θ) z) :=
    (congrArg ((T₀.sys idx.castSucc).rSys i)
      (ren_curr.Θ_rightInv (T₀.H idx (ren_next.Θ z))).symm).trans
      (ren_curr.pre_rSys i hi ((ren_curr.ΘInv ∘ T₀.H idx ∘ ren_next.Θ) z) hHz_Rg1).symm
  exact he1.trans (he2.trans (congrArg
    (fun y => Real.rpow (γ * T₀.κ idx) (-listRecip n (Λ_d.take (idx.val + 1)) i) * y) he3))

/-- Generation-`0` tower existence at any `z₀' ∈ ord.V ∩ bΩ` and `δ₀ ∈ (0, ord.δ₀_star]`
(`c87:thm:7.4`). -/
theorem exists_tower_gen_zero (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (z₀' : Cn n) (hzV : z₀' ∈ ord.V) (hzf : z₀' ∈ frontier S.Ω) :
    ∃ Λ_d : _root_.List ℝ, Nonempty (ord.TowerAt hδ₀ z₀' hzV hzf 0 Λ_d) := by
  let S_pt := ord.standingAt hδ₀ z₀' hzV hzf
  obtain ⟨sys₁_raw, _⟩ := ord.exists_initial hδ₀ z₀' hzV hzf
  let sys₁ : Tracked (towerRg (NGamma n S_pt.q S_pt.T) 0) S_pt (ord.K_mu 0) 0 1 :=
    sys₁_raw.restrict (one_lt_towerRg (Nat.zero_le _)).le (towerRg_le_two _ 0)
  -- Inductive step over `m ≤ n - S.q`, building a `PartialTower` of length `m + 1` together with
  -- a raw top system with package `ord.K_mu m` sharing the same `(ψ, rSys, κ, Λ)` as `PT.sys (last m)`.
  have hbuild : ∀ (m : ℕ) (hm : m ≤ n - S.q),
      ∃ (p_top : ℕ)
        (sys_raw : Tracked (towerRg (NGamma n S_pt.q S_pt.T) 0) S_pt (ord.K_mu m) p_top (m + 1))
        (PT : PartialTower S_pt 0 (ord.KStar 0) (ord.Ctow 0) ord.C_E_star ord.κ_star (m + 1)),
        PT.rank m = p_top ∧
        (PT.sys ⟨m, Nat.lt_succ_self m⟩).ψ = sys_raw.ψ ∧
        (PT.sys ⟨m, Nat.lt_succ_self m⟩).rSys = sys_raw.rSys ∧
        (PT.sys ⟨m, Nat.lt_succ_self m⟩).Pi = sys_raw.Pi ∧
        PT.Λ_k = sys_raw.Λ := by
    intro m
    induction m with
    | zero =>
      intro _
      let sys₁_dom := sys₁.mono_package (ord.ops.dominates_KStar_zero S ⟨0, Nat.succ_pos _⟩)
      refine ⟨0, sys₁, PartialTower.ofSingle sys₁_dom, rfl, ?_, ?_, ?_, rfl⟩
      · simp [PartialTower.ofSingle]; rfl
      · simp [PartialTower.ofSingle]; rfl
      · simp [PartialTower.ofSingle]; rfl
    | succ m ih =>
      intro hm_succ
      have hm_lt : m < n - S.q := Nat.lt_of_succ_le hm_succ
      obtain ⟨p_curr, sys_curr, PT, hrank_eq, hψ_eq, hrSys_eq, hPi_eq, hΛ_eq⟩ := ih hm_lt.le
      have hK_mem : ord.K_mu m ∈ ord.frakK := ord.ops.K_mu_mem_frakK S hm_lt
      have hv : m + 1 ≤ n - S.q := hm_succ
      have hR_mem : towerRg (NGamma n S_pt.q S_pt.T) 0 ∈ Set.Icc (1 : ℝ) 2 :=
        towerRg_mem_Icc (Nat.zero_le _)
      obtain ⟨out, hiv, htw2, htw3, htw4⟩ :=
        ord.exists_freshLink hδ₀ hzV hzf hK_mem hv sys_curr hR_mem 0
      let sys_next_raw : Tracked (towerRg (NGamma n S_pt.q S_pt.T) 0) S_pt
          (ord.K_mu (m + 1)) out.pPlus (m + 2) :=
        out.pre.toTracked hiv out.satX
      let sys_next_dom := sys_next_raw.mono_package
        (ord.ops.dominates_KStar_zero S ⟨m + 1, Nat.succ_lt_succ hm_lt⟩)
      have hΛ_next : sys_next_dom.Λ = PT.Λ_k ++ [out.lamNext] := by
        change out.pre.Λ = PT.Λ_k ++ [out.lamNext]
        rw [out.pre_Λ, hΛ_eq]
        rfl
      have hm_sub : m + 1 - 1 = m := rfl
      have htw2' : IsTowerLinkTW2 (NGamma n S_pt.q S_pt.T) S_pt.T 0 (m + 1)
          (ord.Ctow 0) ord.C_E_star ord.κ_star PT.Λ_k
          (PT.sys ⟨m + 1 - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).ψ sys_next_dom.ψ
          out.E out.E out.EInv _root_.id _root_.id _root_.id _root_.id out.γ out.κ :=
        htw2.congr_params rfl hΛ_eq.symm hψ_eq.symm rfl
      have htw3' : IsTowerLinkTW3 (towerRg (NGamma n S_pt.q S_pt.T) 0)
          (PT.rank (m + 1 - 1)) (m + 1) PT.Λ_k
          (PT.sys ⟨m + 1 - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).rSys sys_next_dom.rSys
          (PT.sys ⟨m + 1 - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).Pi sys_next_dom.Pi
          out.E out.γ out.κ :=
        htw3.congr_params hrank_eq.symm rfl hΛ_eq.symm hrSys_eq.symm rfl hPi_eq.symm rfl
      have htw4' : IsTowerLinkTW4 S_pt PT.Λ_k out.lamNext out.lamSucc out.γ :=
        htw4.congr_params hΛ_eq.symm rfl
      let PT_next := PT.snoc hv sys_next_dom hΛ_next
        out.E out.E out.EInv _root_.id _root_.id _root_.id _root_.id
        out.γ out.κ out.lamSucc htw2' htw3' htw4'
      have hlast := PT.snoc_last_eq hv sys_next_dom hΛ_next
        out.E out.E out.EInv _root_.id _root_.id _root_.id _root_.id
        out.γ out.κ out.lamSucc htw2' htw3' htw4' rfl (Nat.lt_succ_self (m + 1))
      exact ⟨out.pPlus, sys_next_raw, PT_next, hlast.1, hlast.2.1, hlast.2.2.1, hlast.2.2.2,
        hΛ_next.symm⟩
  obtain ⟨_, _, PT_top, _⟩ := hbuild (n - S.q) le_rfl
  exact ⟨PT_top.Λ_k, ⟨PT_top.toTower (Nat.zero_le _)
    (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S 0)).le
    (ord.ops.C_E_star_pos S) (ord.ops.κ_star_mem_Ioc S)⟩⟩

/-- Generation-stepping Theorem 8.1 (`c87:thm:8.1`): from any generation-`g` tower (`g < N_Γ`) at
`z₀' ∈ ord.V ∩ bΩ`, every nearby `z' ∈ ord.V ∩ bΩ` within `δ(Λ_d^+)^{1/2}` carries a
generation-`(g + 1)` tower with `Λ_d' ≤ Λ_d`, and whenever `Λ_d' = Λ_d`, the top system evaluates
unrescaled `T₀.topSys.rSys i (T₀.topSys.ψInv z')` at `0` with unchanged top rank. -/
theorem exists_tower_step (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hz₀V : z₀' ∈ ord.V) (hz₀f : z₀' ∈ frontier S.Ω)
    {g : ℕ} (hg : g < S.NGammaVal) {Λ_d : _root_.List ℝ}
    (T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d)
    {z' : Cn n} (hz'V : z' ∈ ord.V) (hz'f : z' ∈ frontier S.Ω)
    (hdist : ‖z' - z₀'‖ <
      Real.rpow ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 2)) :
    ∃ (Λ_d' : _root_.List ℝ) (T' : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d'),
      Λ_d' ≤ Λ_d ∧
      (Λ_d' = Λ_d →
        T'.topRank = T₀.topRank ∧
        ∀ i : Fin n, T₀.topRank + 1 ≤ i.val → i.val < S.d →
          T'.topSys.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z')) := by
  classical
  let S_pt := ord.standingAt hδ₀ z₀' hz₀V hz₀f
  let S'_pt := ord.standingAt hδ₀ z' hz'V hz'f
  let N := S.NGammaVal
  let η_star := ord.C_lift_g g * Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4)
  have hΛ_len : Λ_d.length = n - S.q + 1 := T₀.hΛ_d_len
  have hg_le : g ≤ N := hg.le
  have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
  have hη_nonneg : 0 ≤ η_star :=
    mul_nonneg (ord.ops.hC_lift_fn _).le (Real.rpow_nonneg (S_pt.delta_pos _).le _)
  have hη_le_ren : η_star ≤ ord.η_ren_g g := by
    have hdel_le : S_pt.delta (seqPlus S.T Λ_d) ≤ δ₀ :=
      deltaScale_le_self S.one_le_T hδ₀.1.le (ord.lt_one_of_mem hδ₀).le _
    have hrp_le : Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ Real.rpow δ₀ (1 / 4) :=
      Real.rpow_le_rpow (S_pt.delta_pos _).le hdel_le (by norm_num)
    exact (mul_le_mul_of_nonneg_left hrp_le (ord.ops.hC_lift_fn _).le).trans
      ((ord.lift_rpow_le_eta hδ₀ hg_le).trans (min_le_left _ _))
  have hRg1_le_sub : towerRg N (g + 1) ≤ towerRg N g - ord.C_ren_g g * η_star := by
    have hdel_le : S_pt.delta (seqPlus S.T Λ_d) ≤ δ₀ :=
      deltaScale_le_self S.one_le_T hδ₀.1.le (ord.lt_one_of_mem hδ₀).le _
    have hrp_le : Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ Real.rpow δ₀ (1 / 4) :=
      Real.rpow_le_rpow (S_pt.delta_pos _).le hdel_le (by norm_num)
    have h1 : ord.C_ren_g g * η_star ≤ ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4) := by
      calc ord.C_ren_g g * η_star
          ≤ ord.C_ren_g g * (ord.C_lift_g g * Real.rpow δ₀ (1 / 4)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrp_le (ord.ops.hC_lift_fn _).le)
              (lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)).le
        _ = ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4) := by ring
    have hnn : 0 ≤ ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4) :=
      mul_nonneg (mul_nonneg (lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)).le
        (ord.ops.hC_lift_fn _).le) (Real.rpow_nonneg hδ₀.1.le _)
    have h4 : 4 * (ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4)) ≤
        towerRg N g - towerRg N (g + 1) := by
      simpa [N, mul_assoc] using ord.ren_lift_le_quarter_step hδ₀ hg_le
    linarith
  -- Step T1: lift and renormalize all `d` levels
  have hren_ex : ∀ idx : Fin (n - S.q + 1),
      Nonempty (RenStepCoreOut S'_pt (towerRg N (g + 1)) (ord.ops.Fren (ord.KStar g))
        (T₀.sys idx) ((T₀.sys idx).ψInv z') (ord.C_ren_g g) η_star) := by
    intro idx
    have hlift_bound : supNorm ((T₀.sys idx).ψInv z') ≤ η_star :=
      ord.h4.lift_sound hδ₀.1 (ord.lt_one_of_mem hδ₀) (ord.V_subset_U₀ hz₀V) hz₀f T₀
        (ord.lift_rpow_lt_one hδ₀ hg_le) hdist idx
    have hψ_z' : (T₀.sys idx).ψ ((T₀.sys idx).ψInv z') = z' :=
      (T₀.sys idx).cl_ii_rightInv z'
    have hz'U_eq : (T₀.sys idx).ψ ((T₀.sys idx).ψInv z') ∈ S.U₀ := by
      rw [hψ_z']; exact ord.V_subset_U₀ hz'V
    have hz'f_eq : (T₀.sys idx).ψ ((T₀.sys idx).ψInv z') ∈ frontier S.Ω := by
      rw [hψ_z']; exact hz'f
    have hout := ord.h4.ren_sound hδ₀.1 (ord.lt_one_of_mem hδ₀) (ord.V_subset_U₀ hz₀V) hz₀f
      (T₀.sys idx) (ord.δ₀_le_deltaSix_KStar hδ₀ hg_le) (one_lt_towerRg hg_le)
      hη_nonneg hη_le_ren hlift_bound hz'U_eq hz'f_eq
      (one_lt_towerRg hg1_le).le hRg1_le_sub
    have hS'_eq : S.toStandingData hδ₀.1 (ord.lt_one_of_mem hδ₀)
        ((T₀.sys idx).ψ ((T₀.sys idx).ψInv z')) hz'U_eq hz'f_eq = S'_pt := by
      change S.toStandingData hδ₀.1 (ord.lt_one_of_mem hδ₀)
        ((T₀.sys idx).ψ ((T₀.sys idx).ψInv z')) hz'U_eq hz'f_eq =
        S.toStandingData hδ₀.1 (ord.lt_one_of_mem hδ₀) z' (ord.V_subset_U₀ hz'V) hz'f
      congr 1
    rwa [hS'_eq] at hout
  let ren : ∀ idx : Fin (n - S.q + 1),
      RenStepCoreOut S'_pt (towerRg N (g + 1)) (ord.ops.Fren (ord.KStar g))
        (T₀.sys idx) ((T₀.sys idx).ψInv z') (ord.C_ren_g g) η_star :=
    fun idx => Classical.choice (hren_ex idx)
  have hFren_dom_all : (ord.ops.Fren (ord.KStar g)).Dominates ord.KStarAll :=
    (ord.ops.Fren_dominates_KStar_succ S g).trans (ord.ops.KStar_dominates_KStarAll S hg1_le)
  have hren_iv : ∀ idx : Fin (n - S.q + 1), (ren idx).pre.SatisfiesIv := fun idx =>
    ord.h7.tail_sound hδ₀.1 (ord.lt_one_of_mem hδ₀) (ord.δ₀_le_tail hδ₀) hz'V hz'f
      (ren idx).pre hFren_dom_all
  have htw4_transfer : ∀ idx : Fin (n - S.q),
      IsTowerLinkTW4 S'_pt (Λ_d.take (idx.val + 1))
        (Λ_d[idx.val + 1]'(by rw [hΛ_len]; omega))
        (T₀.lam_prime idx) (T₀.γ idx) := fun idx =>
    { mem_GammaT := (T₀.tw4 idx).mem_GammaT
      lam_lt := (T₀.tw4 idx).lam_lt
      lam_le_T := (T₀.tw4 idx).lam_le_T
      γ_eq := (T₀.tw4 idx).γ_eq }
  -- Split into Case T2 (`∀ idx, SatisfiesX`) and Case T3–T5 (`∃ idx, ¬ SatisfiesX`)
  by_cases hallX : ∀ idx : Fin (n - S.q + 1), (ren idx).pre.SatisfiesX
  · -- Case T2: full renormalized tower keeps `Λ_d' = Λ_d`
    let T_eq : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d :=
      { hg := hg1_le
        hCtow_nonneg := (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S (g + 1))).le
        hCE_pos := ord.ops.C_E_star_pos S
        hκ_star := ord.ops.κ_star_mem_Ioc S
        hΛ_d_mem := T₀.hΛ_d_mem
        hΛ_d_len := T₀.hΛ_d_len
        rank := T₀.rank
        sys := fun idx =>
          ((ren idx).pre.toTracked (hren_iv idx) (hallX idx)).mono_package
            (ord.ops.Fren_dominates_KStar_succ S g)
        tw1_multitype := fun idx => by
          change (ren idx).pre.Λ = Λ_d.take (idx.val + 1)
          rw [(ren idx).pre_Λ, T₀.tw1_multitype idx]
        H := fun idx => (ren idx.castSucc).ΘInv ∘ T₀.H idx ∘ (ren idx.succ).Θ
        E := T₀.E
        E_inv := T₀.E_inv
        Θ_L := fun idx => T₀.Θ_L idx ∘ (ren idx.castSucc).Θ
        Θ_L_inv := fun idx => (ren idx.castSucc).ΘInv ∘ T₀.Θ_L_inv idx
        Θ_R := fun idx => T₀.Θ_R idx ∘ (ren idx.succ).Θ
        Θ_R_inv := fun idx => (ren idx.succ).ΘInv ∘ T₀.Θ_R_inv idx
        γ := T₀.γ
        κ := T₀.κ
        lam_prime := T₀.lam_prime
        tw2 := fun idx =>
          (ord.retainedLink_tw2_tw3 hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f idx
            (ren idx.castSucc) (ren idx.succ)).1
        tw3 := fun idx =>
          (ord.retainedLink_tw2_tw3 hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f idx
            (ren idx.castSucc) (ren idx.succ)).2
        tw4 := htw4_transfer }
    refine ⟨Λ_d, T_eq, le_rfl, fun _ => ⟨rfl, fun i hi1 hid => ?_⟩⟩
    have h0_mem : (0 : Cn n) ∈ polydiscR n (towerRg N (g + 1)) :=
      fun _ => by simpa using lt_trans zero_lt_one (one_lt_towerRg hg1_le)
    let topI : Fin (n - S.q + 1) := ⟨n - S.q, Nat.lt_succ_self _⟩
    change (ren topI).pre.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z')
    rw [(ren topI).pre_rSys i (Or.inr ⟨hi1, hid⟩) 0 h0_mem, (ren topI).Θ_zero]
    rfl
  · -- Case T3–T5: find first failing level `v + 1` (`1 ≤ v ≤ n - S.q`)
    rw [not_forall] at hallX
    have hex_nat : ∃ m : ℕ, ∃ hm : m < n - S.q + 1, ¬ (ren ⟨m, hm⟩).pre.SatisfiesX := by
      rcases hallX with ⟨idx, hnot⟩
      exact ⟨idx.val, idx.isLt, hnot⟩
    let v : ℕ := Nat.find hex_nat
    obtain ⟨hv_lt_d, hviol_v⟩ := Nat.find_spec hex_nat
    have hv_ne_zero : v ≠ 0 := by
      intro hv0
      have hx0 : (ren ⟨0, Nat.succ_pos _⟩).pre.SatisfiesX :=
        (ren ⟨0, Nat.succ_pos _⟩).satX_one rfl
      have hfin0 : (⟨Nat.find hex_nat, hv_lt_d⟩ : Fin (n - S.q + 1)) = ⟨0, Nat.succ_pos _⟩ :=
        Fin.ext hv0
      rw [hfin0] at hviol_v
      exact hviol_v hx0
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero hv_ne_zero
    have hv_le_nq : v ≤ n - S.q := Nat.lt_succ_iff.mp hv_lt_d
    have hsat_lt : ∀ (m : ℕ) (hm : m < v),
        (ren ⟨m, Nat.lt_trans hm hv_lt_d⟩).pre.SatisfiesX := by
      intro m hm
      by_contra hnot
      exact Nat.find_min hex_nat hm ⟨Nat.lt_trans hm hv_lt_d, hnot⟩
    -- Assemble retained prefix `PT_v : PartialTower ... v` for levels `0 .. v - 1`
    obtain ⟨rank_v, hrank_v⟩ : ∃ f : ℕ → ℕ, ∀ idx : Fin (n - S.q + 1), f idx.val = T₀.rank idx :=
      ⟨fun m => if hm : m < n - S.q + 1 then T₀.rank (⟨m, hm⟩ : Fin (n - S.q + 1)) else 0,
       fun idx => dite_pos_eq idx.isLt _ _⟩
    let sys_v_at : ∀ i : Fin v,
        Tracked (towerRg (NGamma n S'_pt.q S'_pt.T) (g + 1)) S'_pt (ord.KStar (g + 1))
          (rank_v i.val) (i.val + 1) := fun i =>
      (((ren ⟨i.val, Nat.lt_trans i.isLt hv_lt_d⟩).pre.toTracked
        (hren_iv ⟨i.val, Nat.lt_trans i.isLt hv_lt_d⟩)
        (hsat_lt i.val i.isLt)).mono_package
        (ord.ops.Fren_dominates_KStar_succ S g)).castParams
        (hrank_v ⟨i.val, Nat.lt_trans i.isLt hv_lt_d⟩).symm rfl
    have hsys_v_at_Λ : ∀ i : Fin v,
        (sys_v_at i).Λ = (ren ⟨i.val, Nat.lt_trans i.isLt hv_lt_d⟩).pre.Λ :=
      fun _ => Tracked.castParams_Λ _ _ _
    have hsys_v_at_ψ : ∀ i : Fin v,
        (sys_v_at i).ψ = (ren ⟨i.val, Nat.lt_trans i.isLt hv_lt_d⟩).pre.ψ :=
      fun _ => Tracked.castParams_ψ _ _ _
    have hsys_v_at_rSys : ∀ i : Fin v,
        (sys_v_at i).rSys = (ren ⟨i.val, Nat.lt_trans i.isLt hv_lt_d⟩).pre.rSys :=
      fun _ => Tracked.castParams_rSys _ _ _
    have hsys_v_at_Pi : ∀ i : Fin v,
        (sys_v_at i).Pi = (ren ⟨i.val, Nat.lt_trans i.isLt hv_lt_d⟩).pre.Pi :=
      fun _ => Tracked.castParams_Pi _ _ _
    let PT_v : PartialTower S'_pt (g + 1) (ord.KStar (g + 1))
        (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star v :=
      { hk1 := hv_pos
        hkd := Nat.le_trans hv_le_nq (Nat.le_succ _)
        Λ_k := Λ_d.take v
        hΛ_mem := by
          let idx_vm1 : Fin (n - S.q + 1) := ⟨v - 1, by omega⟩
          have hmem := (T₀.sys idx_vm1).cl_i_mem
          have heq1 : (T₀.sys idx_vm1).Λ = Λ_d.take v :=
            (T₀.tw1_multitype idx_vm1).trans
              (congrArg (fun k => Λ_d.take k) (show idx_vm1.val + 1 = v by dsimp [idx_vm1]; omega))
          exact heq1 ▸ hmem
        hΛ_len := by
          rw [_root_.List.length_take_of_le (by rw [hΛ_len]; omega)]
        rank := rank_v
        sys := sys_v_at
        tw1 := fun i => by
          let idx_i : Fin (n - S.q + 1) := ⟨i.val, Nat.lt_trans i.isLt hv_lt_d⟩
          have htake : (Λ_d.take v).take (i.val + 1) = Λ_d.take (idx_i.val + 1) := by
            rw [_root_.List.take_take, Nat.min_eq_left (by omega)]
          exact (hsys_v_at_Λ i).trans
            (((ren idx_i).pre_Λ).trans ((T₀.tw1_multitype idx_i).trans htake.symm))
        H := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          (ren link.castSucc).ΘInv ∘ T₀.H link ∘ (ren link.succ).Θ
        E := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          T₀.E link
        E_inv := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          T₀.E_inv link
        Θ_L := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          T₀.Θ_L link ∘ (ren link.castSucc).Θ
        Θ_L_inv := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          (ren link.castSucc).ΘInv ∘ T₀.Θ_L_inv link
        Θ_R := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          T₀.Θ_R link ∘ (ren link.succ).Θ
        Θ_R_inv := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          (ren link.succ).ΘInv ∘ T₀.Θ_R_inv link
        γ := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          T₀.γ link
        κ := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          T₀.κ link
        lam_prime := fun i =>
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          T₀.lam_prime link
        tw2 := fun i => by
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          have htake : (Λ_d.take v).take (i.val + 1) = Λ_d.take (link.val + 1) := by
            rw [_root_.List.take_take, Nat.min_eq_left (by omega)]
          exact (ord.retainedLink_tw2_tw3 hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f link
            (ren link.castSucc) (ren link.succ)).1.congr_params rfl htake.symm
            (hsys_v_at_ψ ⟨i.val, by omega⟩).symm
            (hsys_v_at_ψ ⟨i.val + 1, by omega⟩).symm
        tw3 := fun i => by
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          have htake : (Λ_d.take v).take (i.val + 1) = Λ_d.take (link.val + 1) := by
            rw [_root_.List.take_take, Nat.min_eq_left (by omega)]
          exact (ord.retainedLink_tw2_tw3 hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f link
            (ren link.castSucc) (ren link.succ)).2.congr_params
            (hrank_v link.castSucc).symm rfl htake.symm
            (hsys_v_at_rSys ⟨i.val, by omega⟩).symm
            (hsys_v_at_rSys ⟨i.val + 1, by omega⟩).symm
            (hsys_v_at_Pi ⟨i.val, by omega⟩).symm
            (hsys_v_at_Pi ⟨i.val + 1, by omega⟩).symm
        tw4 := fun i => by
          let link : Fin (n - S.q) := ⟨i.val, by omega⟩
          have htake : (Λ_d.take v).take (i.val + 1) = Λ_d.take (link.val + 1) := by
            rw [_root_.List.take_take, Nat.min_eq_left (by omega)]
          have hget : (Λ_d.take v)[i.val + 1]'(by
              rw [_root_.List.length_take_of_le (by rw [hΛ_len]; omega)]; omega) =
              Λ_d[link.val + 1]'(by rw [hΛ_len]; dsimp [link]; omega) := by
            simp only [_root_.List.getElem_take]
            rfl
          exact (htw4_transfer link).congr_params htake.symm hget.symm }
    -- Step T4 & Step 5: apply `tr_sound` + `exists_freshLink` at `idx_v := ⟨v - 1, _⟩`
    let idx_v : Fin (n - S.q) := ⟨v - 1, by omega⟩
    have hidx_cs : idx_v.castSucc = ⟨v - 1, by omega⟩ := rfl
    have hidx_s : idx_v.succ = ⟨v, hv_lt_d⟩ := Fin.ext (by simp [idx_v]; omega)
    have hidx_val1 : idx_v.val + 1 = v := by simp [idx_v]; omega
    let sys_v_raw : Tracked (towerRg N (g + 1)) S'_pt (ord.ops.iterF73 0 (ord.ops.Fren (ord.KStar g)))
        (T₀.rank idx_v.castSucc) (idx_v.val + 1) :=
      (ren idx_v.castSucc).pre.toTracked (hren_iv idx_v.castSucc) (hsat_lt (v - 1) (by omega))
    let sys_v : Tracked (towerRg N (g + 1)) S'_pt (ord.KStar (g + 1))
        (T₀.rank idx_v.castSucc) (idx_v.val + 1) :=
      sys_v_raw.mono_package (ord.ops.Fren_dominates_KStar_succ S g)
    have hviol_succ : ¬ (ren idx_v.succ).pre.SatisfiesX := by
      rwa [hidx_s]
    have hret_v := ord.retainedLink_tw2_tw3 hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f idx_v
      (ren idx_v.castSucc) (ren idx_v.succ)
    -- `Λ_d[v]` belongs to `candidates S.T sys_v.Λ`
    have hsys_v_Λ : sys_v.Λ = Λ_d.take v :=
      ((ren idx_v.castSucc).pre_Λ).trans
        ((T₀.tw1_multitype idx_v.castSucc).trans (congrArg (fun k => Λ_d.take k) hidx_val1))
    have htake_v1_mem : Λ_d.take v ++ [Λ_d[v]'(by rw [hΛ_len]; omega)] ∈
        GammaPrime n S.q S.T := by
      have hmem := (T₀.sys idx_v.succ).cl_i_mem
      have h1 : (T₀.sys idx_v.succ).Λ = Λ_d.take (v + 1) :=
        (T₀.tw1_multitype idx_v.succ).trans
          (congrArg (fun k => Λ_d.take k) (by change idx_v.val + 1 + 1 = v + 1; omega))
      have h2 : Λ_d.take (v + 1) = Λ_d.take v ++ [Λ_d[v]'(by rw [hΛ_len]; omega)] :=
        (_root_.List.take_append_getElem (by rw [hΛ_len]; omega)).symm
      exact (h1.trans h2) ▸ hmem
    have hv_idx : idx_v.val + 1 ≤ n - S.q := by rw [hidx_val1]; exact hv_le_nq
    have hlam_in_cand : Λ_d[v]'(by rw [hΛ_len]; omega) ∈
        candidates S.T (sys_v.toSec5Standing hv_idx).Λ := by
      change Λ_d[v]'(by rw [hΛ_len]; omega) ∈ candidates S.T sys_v.Λ
      have hlen_v : (Λ_d.take v).length ≤ n - S.q := by
        rw [_root_.List.length_take_of_le (by rw [hΛ_len]; omega)]; exact hv_le_nq
      have hin_take : Λ_d[v]'(by rw [hΛ_len]; omega) ∈ candidates S.T (Λ_d.take v) :=
        (mem_candidates_iff_of_mem_GammaPrime (hsys_v_Λ ▸ sys_v.cl_i_mem)).mpr
          ((append_mem_GammaPrime_iff (hsys_v_Λ ▸ sys_v.cl_i_mem) hlen_v _).mp htake_v1_mem)
      exact hsys_v_Λ.symm ▸ hin_take
    obtain ⟨l_nat, hl_lt, hl_eq⟩ := _root_.List.mem_iff_getElem.mp hlam_in_cand
    let l : Fin (sys_v.toSec5Standing hv_idx).candCount := ⟨l_nat, hl_lt⟩
    have hcand_l : (sys_v.toSec5Standing hv_idx).candLam l =
        Λ_d[idx_v.val + 1]'(by rw [hΛ_len]; omega) := by
      calc (sys_v.toSec5Standing hv_idx).candLam l
          = (candidates S.T (sys_v.toSec5Standing hv_idx).Λ)[l_nat]'hl_lt := rfl
        _ = Λ_d[v]'(by rw [hΛ_len]; omega) := hl_eq
        _ = Λ_d[idx_v.val + 1]'(by rw [hΛ_len]; omega) := by
            congr 1; exact hidx_val1.symm
    obtain ⟨hne_min, hlt_min⟩ := ord.h7.tr_sound hg hδ₀.1 (ord.lt_one_of_mem hδ₀)
      (ord.δ₀_le_tr hδ₀ hg) (ord.δ₀_le_deltaSix_KStar hδ₀ hg_le)
      (ord.δ₀_le_deltaSix_KStar hδ₀ hg1_le) (ord.ctow_sq_le hδ₀ hg1_le) (ord.ce_rpow_le hδ₀)
      hz₀V hz₀f T₀ hz'V hz'f hdist idx_v (ren idx_v.castSucc) (ren idx_v.succ) sys_v
      rfl rfl hviol_succ hret_v.1 hret_v.2 hv_idx l hcand_l
    obtain ⟨j₀, hj₀_mem⟩ := hne_min
    have hl_pos : 1 ≤ l_nat := by
      have := hlt_min j₀ hj₀_mem
      change j₀.val < l_nat at this
      omega
    -- First rebuild step at level `v` (`j = 0 < S.d`)
    have hK0_mem : ord.ops.iterF73 0 (ord.ops.Fren (ord.KStar g)) ∈ ord.frakK :=
      ord.ops.iterF73_Fren_mem_frakK S hg (lt_of_lt_of_le (by decide : 0 < 2) S.two_le_d)
    have hRg1_Icc : towerRg N (g + 1) ∈ Set.Icc (1 : ℝ) 2 := towerRg_mem_Icc hg1_le
    obtain ⟨out0, hiv0, htw2_0, htw3_0, htw4_0⟩ :=
      ord.exists_freshLink hδ₀ hz'V hz'f hK0_mem hv_idx sys_v_raw hRg1_Icc (g + 1)
    -- Show `out0.lamNext < Λ_d[v]`
    have hl_lt_cc : l_nat < candidateCount S.T sys_v.Λ := hl_lt
    have hout0_le : out0.i₀.val ≤ l_nat - 1 := by
      have hmin_pred : ∀ j ∈ (sys_v_raw.toSec5Standing hv_idx).candMinSet
          ⟨(l_nat - 1) + 1, by
            change (l_nat - 1) + 1 < candidateCount S.T sys_v.Λ
            omega⟩, j.val < (l_nat - 1) + 1 := by
        intro j hj
        have hl_fin : (⟨(l_nat - 1) + 1, by
            change (l_nat - 1) + 1 < candidateCount S.T sys_v.Λ
            omega⟩ : Fin (sys_v.toSec5Standing hv_idx).candCount) = l :=
          Fin.ext (by change (l_nat - 1) + 1 = l_nat; omega)
        have heq_set : (sys_v_raw.toSec5Standing hv_idx).candMinSet
            ⟨(l_nat - 1) + 1, by change (l_nat - 1) + 1 < candidateCount S.T sys_v.Λ; omega⟩ =
            (sys_v.toSec5Standing hv_idx).candMinSet l :=
          congrArg (sys_v.toSec5Standing hv_idx).candMinSet hl_fin
        have hj' : j ∈ (sys_v.toSec5Standing hv_idx).candMinSet l := heq_set ▸ hj
        have hlt_j := hlt_min j hj'
        change j.val < l_nat at hlt_j
        omega
      exact Fin.le_iff_val_le_val.mp (out0.crossing.2.1 ⟨l_nat - 1, by
        change l_nat - 1 < candidateCount S.T sys_v.Λ
        omega⟩ _ hmin_pred)
    have hlam_drop : out0.lamNext < Λ_d[v]'(by rw [hΛ_len]; omega) := by
      have hi₀_lt_cc : out0.i₀.val < candidateCount S.T sys_v.Λ := out0.i₀.isLt
      have hi₀_lt_l : (⟨out0.i₀.val, hi₀_lt_cc⟩ : Fin (candidateCount S.T sys_v.Λ)) <
          ⟨l_nat, hl_lt_cc⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hsm := candidateLam_strictMono S.T sys_v.Λ hi₀_lt_l
      have heq_lhs : out0.lamNext = candidateLam S.T sys_v.Λ ⟨out0.i₀.val, hi₀_lt_cc⟩ := rfl
      have heq_rhs : candidateLam S.T sys_v.Λ ⟨l_nat, hl_lt_cc⟩ =
          Λ_d[v]'(by rw [hΛ_len]; omega) := hl_eq
      rwa [← heq_lhs, heq_rhs] at hsm
    -- Attach `out0` to `PT_v` to get `PT_{v+1}`, then extend `j = 1 .. n - S.q - v`
    let sys_v1_raw : Tracked (towerRg N (g + 1)) S'_pt
        (ord.ops.iterF73 1 (ord.ops.Fren (ord.KStar g))) out0.pPlus (v + 1) :=
      (out0.pre.toTracked hiv0 out0.satX).castParams rfl (congrArg (· + 1) hidx_val1)
    let sys_v1_dom := sys_v1_raw.mono_package
      (ord.ops.dominates_KStar_succ S g (Nat.le_trans (by decide : 1 ≤ 2) S.two_le_d))
    have hPTv_ψ : (PT_v.sys ⟨v - 1, Nat.sub_lt hv_pos Nat.one_pos⟩).ψ = sys_v_raw.ψ :=
      hsys_v_at_ψ ⟨v - 1, Nat.sub_lt hv_pos Nat.one_pos⟩
    have hPTv_rSys : (PT_v.sys ⟨v - 1, Nat.sub_lt hv_pos Nat.one_pos⟩).rSys = sys_v_raw.rSys :=
      hsys_v_at_rSys ⟨v - 1, Nat.sub_lt hv_pos Nat.one_pos⟩
    have hPTv_Pi : (PT_v.sys ⟨v - 1, Nat.sub_lt hv_pos Nat.one_pos⟩).Pi = sys_v_raw.Pi :=
      hsys_v_at_Pi ⟨v - 1, Nat.sub_lt hv_pos Nat.one_pos⟩
    have hPTv_rank : PT_v.rank (v - 1) = T₀.rank idx_v.castSucc :=
      hrank_v idx_v.castSucc
    have hPTv_Λ : PT_v.Λ_k = sys_v_raw.Λ := hsys_v_Λ.symm
    have hΛ_v1 : sys_v1_dom.Λ = PT_v.Λ_k ++ [out0.lamNext] := by
      rw [show sys_v1_dom.Λ = sys_v1_raw.Λ from rfl,
        show sys_v1_raw.Λ = (out0.pre.toTracked hiv0 out0.satX).Λ from
          Tracked.castParams_Λ _ _ _]
      change out0.pre.Λ = PT_v.Λ_k ++ [out0.lamNext]
      rw [out0.pre_Λ, hPTv_Λ]
      rfl
    have htw2_v1 : IsTowerLinkTW2 (NGamma n S'_pt.q S'_pt.T) S'_pt.T (g + 1) v
        (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star PT_v.Λ_k
        (PT_v.sys ⟨v - 1, Nat.sub_lt PT_v.hk1 Nat.one_pos⟩).ψ sys_v1_dom.ψ
        out0.E out0.E out0.EInv _root_.id _root_.id _root_.id _root_.id out0.γ out0.κ :=
      htw2_0.congr_params hidx_val1 hPTv_Λ.symm hPTv_ψ.symm (by
        rw [show sys_v1_dom.ψ = sys_v1_raw.ψ from rfl]
        exact (Tracked.castParams_ψ _ _ _).symm)
    have htw3_v1 : IsTowerLinkTW3 (towerRg (NGamma n S'_pt.q S'_pt.T) (g + 1))
        (PT_v.rank (v - 1)) v PT_v.Λ_k
        (PT_v.sys ⟨v - 1, Nat.sub_lt PT_v.hk1 Nat.one_pos⟩).rSys sys_v1_dom.rSys
        (PT_v.sys ⟨v - 1, Nat.sub_lt PT_v.hk1 Nat.one_pos⟩).Pi sys_v1_dom.Pi
        out0.E out0.γ out0.κ :=
      htw3_0.congr_params hPTv_rank.symm hidx_val1 hPTv_Λ.symm hPTv_rSys.symm
        (by rw [show sys_v1_dom.rSys = sys_v1_raw.rSys from rfl]
            exact (Tracked.castParams_rSys _ _ _).symm)
        hPTv_Pi.symm
        (by rw [show sys_v1_dom.Pi = sys_v1_raw.Pi from rfl]
            exact (Tracked.castParams_Pi _ _ _).symm)
    have htw4_v1 : IsTowerLinkTW4 S'_pt PT_v.Λ_k out0.lamNext out0.lamSucc out0.γ :=
      htw4_0.congr_params hPTv_Λ.symm rfl
    let PT_v1 : PartialTower S'_pt (g + 1) (ord.KStar (g + 1))
        (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star (v + 1) :=
      PT_v.snoc hv_le_nq sys_v1_dom hΛ_v1
        out0.E out0.E out0.EInv _root_.id _root_.id _root_.id _root_.id
        out0.γ out0.κ out0.lamSucc htw2_v1 htw3_v1 htw4_v1
    -- Inductive rebuild for remaining `r` steps (`0 ≤ r ≤ n - S.q - v`)
    have hrebuild : ∀ (r : ℕ) (hr : r ≤ n - S.q - v),
        ∃ (p_top : ℕ)
          (sys_raw : Tracked (towerRg N (g + 1)) S'_pt
            (ord.ops.iterF73 (r + 1) (ord.ops.Fren (ord.KStar g))) p_top (v + 1 + r))
          (PT : PartialTower S'_pt (g + 1) (ord.KStar (g + 1))
            (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star (v + 1 + r)),
          PT.rank (v + r) = p_top ∧
          (PT.sys ⟨v + r, by omega⟩).ψ = sys_raw.ψ ∧
          (PT.sys ⟨v + r, by omega⟩).rSys = sys_raw.rSys ∧
          (PT.sys ⟨v + r, by omega⟩).Pi = sys_raw.Pi ∧
          PT.Λ_k = sys_raw.Λ ∧
          (Λ_d.take v ++ [out0.lamNext]) <+: PT.Λ_k := by
      intro r
      induction r with
      | zero =>
        intro _
        have hlast0 := PT_v.snoc_last_eq hv_le_nq sys_v1_dom hΛ_v1
          out0.E out0.E out0.EInv _root_.id _root_.id _root_.id _root_.id
          out0.γ out0.κ out0.lamSucc htw2_v1 htw3_v1 htw4_v1
          (by omega : v + 0 = v) (by omega)
        have hPTv1_Λ : PT_v1.Λ_k = Λ_d.take v ++ [out0.lamNext] := rfl
        exact ⟨out0.pPlus, sys_v1_raw, PT_v1, hlast0.1, hlast0.2.1, hlast0.2.2.1, hlast0.2.2.2,
          hΛ_v1.symm, ⟨[], by simp [hPTv1_Λ]⟩⟩
      | succ r ih =>
        intro hr_succ
        have hr_lt : r < n - S.q - v := Nat.lt_of_succ_le hr_succ
        obtain ⟨p_curr, sys_curr, PT, hrank_eq, hψ_eq, hrSys_eq, hPi_eq, hΛ_eq, hpref⟩ :=
          ih hr_lt.le
        have hj_lt_d : r + 1 < S.d := by unfold standing.d; omega
        have hK_mem : ord.ops.iterF73 (r + 1) (ord.ops.Fren (ord.KStar g)) ∈ ord.frakK :=
          ord.ops.iterF73_Fren_mem_frakK S hg hj_lt_d
        have hv_curr : v + 1 + r ≤ n - S.q := by omega
        obtain ⟨out, hiv, htw2, htw3, htw4⟩ :=
          ord.exists_freshLink hδ₀ hz'V hz'f hK_mem hv_curr sys_curr hRg1_Icc (g + 1)
        let sys_next_raw : Tracked (towerRg N (g + 1)) S'_pt
            (ord.ops.iterF73 (r + 2) (ord.ops.Fren (ord.KStar g))) out.pPlus (v + 1 + (r + 1)) :=
          out.pre.toTracked hiv out.satX
        let sys_next_dom := sys_next_raw.mono_package
          (ord.ops.dominates_KStar_succ S g (by unfold standing.d; omega))
        have hΛ_next : sys_next_dom.Λ = PT.Λ_k ++ [out.lamNext] := by
          change out.pre.Λ = PT.Λ_k ++ [out.lamNext]
          rw [out.pre_Λ, hΛ_eq]
          rfl
        have hfeq := PT.sys_fields_eq_of_fin_eq
          (a := ⟨v + 1 + r - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩)
          (b := ⟨v + r, by omega⟩) (Fin.ext (by dsimp; omega))
        have hrk_sub : PT.rank (v + 1 + r - 1) = p_curr := by
          rw [show v + 1 + r - 1 = v + r by omega, hrank_eq]
        have htw2' : IsTowerLinkTW2 (NGamma n S'_pt.q S'_pt.T) S'_pt.T (g + 1) (v + 1 + r)
            (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star PT.Λ_k
            (PT.sys ⟨v + 1 + r - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).ψ sys_next_dom.ψ
            out.E out.E out.EInv _root_.id _root_.id _root_.id _root_.id out.γ out.κ :=
          htw2.congr_params rfl hΛ_eq.symm (hfeq.1.trans hψ_eq).symm rfl
        have htw3' : IsTowerLinkTW3 (towerRg (NGamma n S'_pt.q S'_pt.T) (g + 1))
            (PT.rank (v + 1 + r - 1)) (v + 1 + r) PT.Λ_k
            (PT.sys ⟨v + 1 + r - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).rSys sys_next_dom.rSys
            (PT.sys ⟨v + 1 + r - 1, Nat.sub_lt PT.hk1 Nat.one_pos⟩).Pi sys_next_dom.Pi
            out.E out.γ out.κ :=
          htw3.congr_params hrk_sub.symm rfl hΛ_eq.symm (hfeq.2.1.trans hrSys_eq).symm rfl
            (hfeq.2.2.trans hPi_eq).symm rfl
        have htw4' : IsTowerLinkTW4 S'_pt PT.Λ_k out.lamNext out.lamSucc out.γ :=
          htw4.congr_params hΛ_eq.symm rfl
        let PT_next := PT.snoc hv_curr sys_next_dom hΛ_next
          out.E out.E out.EInv _root_.id _root_.id _root_.id _root_.id
          out.γ out.κ out.lamSucc htw2' htw3' htw4'
        have hlast := PT.snoc_last_eq hv_curr sys_next_dom hΛ_next
          out.E out.E out.EInv _root_.id _root_.id _root_.id _root_.id
          out.γ out.κ out.lamSucc htw2' htw3' htw4'
          (by omega : v + (r + 1) = v + 1 + r) (by omega)
        refine ⟨out.pPlus, sys_next_raw, PT_next, hlast.1, hlast.2.1, hlast.2.2.1, hlast.2.2.2,
          hΛ_next.symm, ?_⟩
        rcases hpref with ⟨tail, htail⟩
        refine ⟨tail ++ [out.lamNext], ?_⟩
        change (Λ_d.take v ++ [out0.lamNext]) ++ (tail ++ [out.lamNext]) =
          PT.Λ_k ++ [out.lamNext]
        rw [← _root_.List.append_assoc, htail]
    obtain ⟨_, _, PT_fin, _, _, _, _, _, hpref_fin⟩ := hrebuild (n - S.q - v) le_rfl
    have hlen_eq : v + 1 + (n - S.q - v) = n - S.q + 1 := by omega
    let PT_top : PartialTower S'_pt (g + 1) (ord.KStar (g + 1))
        (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star (n - S'_pt.q + 1) :=
      hlen_eq ▸ PT_fin
    let T_drop : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) PT_top.Λ_k :=
      PT_top.toTower hg1_le
        (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S (g + 1))).le
        (ord.ops.C_E_star_pos S) (ord.ops.κ_star_mem_Ioc S)
    have hPT_Λ_eq : PT_top.Λ_k = PT_fin.Λ_k :=
      PartialTower.cast_Λ_k hlen_eq PT_fin
    have hstrict_lt : PT_top.Λ_k < Λ_d := by
      rw [hPT_Λ_eq]
      rcases hpref_fin with ⟨tail, htail⟩
      rw [← htail, Catlin.Cited.listLex_iff]
      have hlen_tv : (Λ_d.take v).length = v :=
        _root_.List.length_take_of_le (by rw [hΛ_len]; omega)
      refine Or.inr ⟨v, ?_, by rw [hΛ_len]; omega, fun i hi => ?_, ?_⟩
      · simp [hlen_tv]
      · have hi_tv : i < (Λ_d.take v).length := by omega
        have hi_app : i < (Λ_d.take v ++ [out0.lamNext]).length := by simp [hlen_tv]; omega
        rw [_root_.List.getElem_append_left hi_app, _root_.List.getElem_append_left hi_tv,
          _root_.List.getElem_take]
      · have hget_lhs : ((Λ_d.take v ++ [out0.lamNext]) ++ tail)[v]'(by simp [hlen_tv]) =
            out0.lamNext := by
          rw [_root_.List.getElem_append_left (by simp [hlen_tv]),
            _root_.List.getElem_append_right (by rw [hlen_tv])]
          simp [hlen_tv]
        rw [hget_lhs]
        exact hlam_drop
    refine ⟨PT_top.Λ_k, T_drop, hstrict_lt.le, fun heq => ?_⟩
    exact False.elim ((ne_of_lt hstrict_lt) heq)

/-- Theorem 8.2 (`c87:thm:8.2`): if `|r_i(z''_d)| ≥ δ(Λ_d^+)^4` for some active auxiliary index
`p_d + 1 ≤ i.val < d`, then any tower step from `exists_tower_step` strictly drops the multitype
`Λ_d' < Λ_d`. -/
theorem multitype_lt_of_aux_large (ord : constantOrder S) {δ₀ : ℝ}
    (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hz₀V : z₀' ∈ ord.V) (hz₀f : z₀' ∈ frontier S.Ω)
    {g : ℕ} (hg : g < S.NGammaVal) {Λ_d Λ_d' : _root_.List ℝ}
    (T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d)
    {z' : Cn n} (hz'V : z' ∈ ord.V) (hz'f : z' ∈ frontier S.Ω)
    (T' : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d')
    (hle : Λ_d' ≤ Λ_d)
    (heq_case : Λ_d' = Λ_d →
      T'.topRank = T₀.topRank ∧
      ∀ i : Fin n, T₀.topRank + 1 ≤ i.val → i.val < S.d →
        T'.topSys.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z'))
    (haux : ∃ i : Fin n, T₀.topRank + 1 ≤ i.val ∧ i.val < S.d ∧
      ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) ^ 4 ≤
        |T₀.topSys.rSys i (T₀.topSys.ψInv z')|) :
    Λ_d' < Λ_d := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨hrank_eq, hrSys_eq⟩ := heq_case heq
    obtain ⟨i, hi1, hid, hlarge⟩ := haux
    let S_pt := ord.standingAt hδ₀ z₀' hz₀V hz₀f
    let S'_pt := ord.standingAt hδ₀ z' hz'V hz'f
    have hg1_le : g + 1 ≤ S.NGammaVal := Nat.succ_le_of_lt hg
    have hc63 := ord.h7.c63_sound hg1_le hδ₀.1 (ord.lt_one_of_mem hδ₀)
      (ord.V_subset_U₀ hz'V) hz'f (ord.δ₀_le_deltaSix_KStar hδ₀ hg1_le)
      T'.topApproxBoundarySystem i (by rw [hrank_eq]; exact hi1) hid
    have htop_rSys : T'.topApproxBoundarySystem.rSys i 0 =
        T₀.topSys.rSys i (T₀.topSys.ψInv z') :=
      hrSys_eq i hi1 hid
    have htop_Λ : T'.topApproxBoundarySystem.Λ = Λ_d := T'.topSys_Λ.trans heq
    rw [htop_rSys, htop_Λ] at hc63
    have hdel_eq : S'_pt.delta Λ_d = S_pt.delta Λ_d := rfl
    rw [hdel_eq] at hc63
    have hi_len : i.val < Λ_d.length := by rw [T₀.hΛ_d_len]; exact hid
    have hi_pos : 1 ≤ i.val := by omega
    have hlam_pos : 0 < Λ_d[i.val]'hi_len := entry_pos_of_mem_GammaPrime T₀.hΛ_d_mem i.val hi_len
    have hlam_le_T : Λ_d[i.val]'hi_len ≤ (S.T : ℝ) :=
      ((mem_GammaT_bounds S.two_le_T (subset_GammaT n S.q S.T T₀.hΛ_d_mem)).2.2.1
        i.val hi_len hi_pos).2
    have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
    have hrecip_ge : 1 / (2 * (S.T : ℝ)) ≤ listRecip n Λ_d i / 2 := by
      rw [listRecip_of_lt Λ_d hi_len, show (1 : ℝ) / (2 * (S.T : ℝ)) = (S.T : ℝ)⁻¹ / 2 by ring]
      exact div_le_div_of_nonneg_right (inv_anti₀ hlam_pos hlam_le_T) (by norm_num)
    have hdel_pos : 0 < S_pt.delta Λ_d := S_pt.delta_pos Λ_d
    have hdel_lt1 : S_pt.delta Λ_d < 1 := S_pt.delta_lt_one Λ_d
    have hrp1 : Real.rpow (S_pt.delta Λ_d) (listRecip n Λ_d i / 2) ≤
        Real.rpow (S_pt.delta Λ_d) (1 / (2 * (S.T : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_ge hdel_pos hdel_lt1.le hrecip_ge
    let δ_plus := S_pt.delta (seqPlus S.T Λ_d)
    have hδp_pos : 0 < δ_plus := S_pt.delta_pos _
    have hδp_lt1 : δ_plus < 1 := S_pt.delta_lt_one _
    have hδp_le_δ₀ : δ_plus ≤ δ₀ :=
      deltaScale_le_self S.one_le_T hδ₀.1.le (ord.lt_one_of_mem hδ₀).le _
    have hdel_pow_base : S_pt.delta Λ_d ≤ δ_plus ^ deltaExpBase S.T n :=
      deltaScale_le_pow_of_lt S.one_le_T hδ₀.1.le (ord.lt_one_of_mem hδ₀).le
        (seqPlus_mem_GammaT T₀.hΛ_d_mem) (lt_seqPlus S.T Λ_d)
    have h10T : 10 * S.T ≤ deltaExpBase S.T n := by
      unfold deltaExpBase
      have h4_le : 4 ≤ 2 * n := by have := S.two_le_n; omega
      have h3T : 3 ≤ S.T := S.three_le_T
      have hT3 : 27 ≤ S.T ^ 3 := by
        calc 27 = 3 ^ 3 := by decide
          _ ≤ S.T ^ 3 := Nat.pow_le_pow_left h3T 3
      have hT4 : S.T ^ 4 = S.T * S.T ^ 3 := by ring
      calc 10 * S.T ≤ 27 * S.T := Nat.mul_le_mul_right S.T (by decide)
        _ = S.T * 27 := Nat.mul_comm _ _
        _ ≤ S.T * S.T ^ 3 := Nat.mul_le_mul_left S.T hT3
        _ = S.T ^ 4 := hT4.symm
        _ ≤ S.T ^ (2 * n) := Nat.pow_le_pow_right S.one_le_T h4_le
    have hdel_pow10T : S_pt.delta Λ_d ≤ δ_plus ^ (10 * S.T) :=
      hdel_pow_base.trans (pow_le_pow_of_le_one hδp_pos.le hδp_lt1.le h10T)
    have hrp2 : Real.rpow (S_pt.delta Λ_d) (1 / (2 * (S.T : ℝ))) ≤ δ_plus ^ 5 := by
      have hroot : Real.rpow (δ_plus ^ (10 * S.T)) (1 / (2 * (S.T : ℝ))) = δ_plus ^ 5 := by
        change (δ_plus ^ (10 * S.T)) ^ (1 / (2 * (S.T : ℝ))) = δ_plus ^ 5
        rw [← Real.rpow_natCast δ_plus (10 * S.T), ← Real.rpow_mul hδp_pos.le]
        have hexp : ((10 * S.T : ℕ) : ℝ) * (1 / (2 * (S.T : ℝ))) = (5 : ℕ) := by
          push_cast
          field_simp [hT_pos.ne']
          ring
        rw [hexp, Real.rpow_natCast]
      exact (Real.rpow_le_rpow hdel_pos.le hdel_pow10T (by positivity)).trans_eq hroot
    have h5_le : δ_plus ^ 5 ≤ δ₀ * δ_plus ^ 4 := by
      calc δ_plus ^ 5 = δ_plus * δ_plus ^ 4 := by ring
        _ ≤ δ₀ * δ_plus ^ 4 := mul_le_mul_of_nonneg_right hδp_le_δ₀ (pow_nonneg hδp_pos.le 4)
    have hupper : |T₀.topSys.rSys i (T₀.topSys.ψInv z')| ≤ (1 / 2 : ℝ) * δ_plus ^ 4 := by
      calc |T₀.topSys.rSys i (T₀.topSys.ψInv z')|
          ≤ ord.thr.C_63 * (δ₀ * δ_plus ^ 4) :=
            hc63.trans (mul_le_mul_of_nonneg_left ((hrp1.trans hrp2).trans h5_le)
              ord.thr.hC_63_pos.le)
        _ = (ord.thr.C_63 * δ₀) * δ_plus ^ 4 := by ring
        _ ≤ (1 / 2 : ℝ) * δ_plus ^ 4 :=
            mul_le_mul_of_nonneg_right (ord.c63_mul_le_half hδ₀) (pow_nonneg hδp_pos.le 4)
    have hδp4_pos : 0 < δ_plus ^ 4 := pow_pos hδp_pos 4
    linarith

/-- Stage-8 conclusion specification (Convention 32.18 Stage 8, bundling the tower-existence and
semicontinuity conclusions of `c87:thm:7.4`, `c87:thm:8.1`, and `c87:thm:8.2` for all
`δ₀ ∈ (0, ord.δ₀_star]`, consumed by `c87:aux:W8-supply`). -/
structure Stage8Concl (ord : constantOrder S) : Prop where
  /-- Theorem 7.4: every `z₀' ∈ V ∩ bΩ` carries a generation-`0` tower. -/
  thm74 :
    ∀ {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
      (z₀' : Cn n) (hzV : z₀' ∈ ord.V) (hzf : z₀' ∈ frontier S.Ω),
      ∃ Λ_d : _root_.List ℝ, Nonempty (ord.TowerAt hδ₀ z₀' hzV hzf 0 Λ_d)
  /-- Theorems 8.1 & 8.2: generation `g → g + 1` stepping (`g < N_Γ`) with `Λ_d(z') ≤ Λ_d(z₀')` and
  strict multitype drop `Λ_d(z') < Λ_d(z₀')` whenever `|r_i(z''_d)| ≥ δ(Λ_d^+(z₀'))^4` for some
  `p_d + 2 ≤ i ≤ d`. -/
  thm81_82 :
    ∀ {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
      {z₀' : Cn n} (hz₀V : z₀' ∈ ord.V) (hz₀f : z₀' ∈ frontier S.Ω)
      {g : ℕ} (_ : g < S.NGammaVal) {Λ_d : _root_.List ℝ}
      (T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d)
      {z' : Cn n} (hz'V : z' ∈ ord.V) (hz'f : z' ∈ frontier S.Ω),
      ‖z' - z₀'‖ <
        Real.rpow ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 2) →
      ∃ Λ_d' : _root_.List ℝ,
        Λ_d' ≤ Λ_d ∧
        Nonempty (ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d') ∧
        ((∃ i : Fin n, T₀.topRank + 1 ≤ i.val ∧ i.val < S.d ∧
            ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) ^ 4 ≤
              |T₀.topSys.rSys i (T₀.topSys.ψInv z')|) →
          Λ_d' < Λ_d)

/-- Full Stage-8 conclusion holds unconditionally for every `ord : constantOrder S`. -/
theorem stage8Concl (ord : constantOrder S) : ord.Stage8Concl where
  thm74 := fun hδ₀ z₀' hzV hzf => ord.exists_tower_gen_zero hδ₀ z₀' hzV hzf
  thm81_82 := by
    intro δ₀ hδ₀ z₀' hz₀V hz₀f g hg Λ_d T₀ z' hz'V hz'f hdist
    obtain ⟨Λ_d', T', hle, heq_case⟩ :=
      @exists_tower_step n S ord δ₀ hδ₀ z₀' hz₀V hz₀f g hg Λ_d T₀ z' hz'V hz'f hdist
    exact ⟨Λ_d', hle, ⟨T'⟩,
      @multitype_lt_of_aux_large n S ord δ₀ hδ₀ z₀' hz₀V hz₀f g hg Λ_d Λ_d' T₀
        z' hz'V hz'f T' hle heq_case⟩

end constantOrder

end Catlin.C87.W7b
