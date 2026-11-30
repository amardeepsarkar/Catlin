import Mathlib
import Catlin.Core.All
import Catlin.Standard.Holomorphic.WirtingerChain

/-!
# Catlin.C87.W6a.Setting

Standing setting, local analytic-geometry types, Grassmannians, projective spaces, and the local
ring of holomorphic germs for Chapter W6a (Catlin 1987, §§1 and 3 (I): generic slicing and the
`q`-type `D_q`, blueprint convention `c87:conv:W6-setting`).

* Ambient geometry: `hermInner` (`⟨x, y⟩ = ∑_j x_j conj(y_j)`, linear in the first slot),
  `disc δ` (`Δ_δ ⊂ ℂ`), `puncturedDisc δ` (`Δ*_δ = Δ_δ \ {0}`).
* Grassmannian `Gr m n` of `m`-dimensional complex subspaces of `ℂⁿ`, equipped with the metric
  topology induced by orthogonal projection `Submodule.starProjection`, together with generic
  subset predicates `IsGenericSet` and `HoldsGenerically`.
* Projective space `ProjCn n = Projectivization ℂ (Cn n)`, projectivization `projOfSet X`, and
  affine preimage cone `affineCone Y`.
* Set germs `SetGerm n z₀` (`SetGerm0 n = SetGerm n 0`), complex-analytic subsets `IsAnalyticSet`,
  analytic germs `SetGerm.IsAnalyticGerm`, irreducible components `SetGerm.irredComponents`,
  local complex dimension `SetGerm.dimWithBot` / `SetGerm.dim`, `q`-dimensional variety germs
  `SetGerm.IsVarietyGerm`, and dimension decomposition `SetGerm.purePart` (`V_q`) and
  `SetGerm.lowerPart` (`V_{<q}`).
* Local `ℂ`-algebra `HoloGerm n` (`O_n`) of germs of holomorphic functions at `0 ∈ ℂⁿ` and its
  maximal ideal `maxIdeal n` (`m`).
* Main convention node `Catlin.C87.W6.setting`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-! ### Ambient Hermitian product and discs in `ℂ` -/

/-- The Hermitian product `⟨x, y⟩ = ∑_j x_j conj(y_j)` on `ℂⁿ`, `ℂ`-linear in the first slot
and conjugate-linear in the second slot (blueprint convention `c87:conv:W6-setting`). -/
noncomputable def hermInner {n : ℕ} (x y : Cn n) : ℂ :=
  ∑ j : Fin n, x j * conj (y j)

theorem hermInner_eq_inner_symm {n : ℕ} (x y : Cn n) :
    hermInner x y = inner ℂ y x := by
  simp only [hermInner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

@[simp] theorem hermInner_zero_left {n : ℕ} (y : Cn n) : hermInner 0 y = 0 := by
  simp [hermInner]

@[simp] theorem hermInner_zero_right {n : ℕ} (x : Cn n) : hermInner x 0 = 0 := by
  simp [hermInner]

/-- The open disc `Δ_δ = {t ∈ ℂ : |t| < δ}`. -/
def disc (δ : ℝ) : Set ℂ := Metric.ball (0 : ℂ) δ

/-- The punctured open disc `Δ*_δ = Δ_δ \ {0}`. -/
def puncturedDisc (δ : ℝ) : Set ℂ := disc δ \ {(0 : ℂ)}

theorem isOpen_disc (δ : ℝ) : IsOpen (disc δ) := Metric.isOpen_ball

theorem isOpen_puncturedDisc (δ : ℝ) : IsOpen (puncturedDisc δ) :=
  Metric.isOpen_ball.sdiff isClosed_singleton

@[simp] theorem zero_mem_disc {δ : ℝ} : (0 : ℂ) ∈ disc δ ↔ 0 < δ := by
  simp [disc]

theorem isPreconnected_disc (δ : ℝ) : IsPreconnected (disc δ) :=
  (convex_ball (0 : ℂ) δ).isPreconnected

/-! ### Multivariable holomorphic identity lemma on convex open sets -/

/-- A holomorphic function on a convex open subset `U ⊆ ℂⁿ` that vanishes on a neighbourhood of
some point `z₀ ∈ U` vanishes on all of `U`. Proved from Mathlib's 1D analyticity on lines. -/
theorem holo_eqOn_zero_of_convex {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ} {z₀ : Cn n}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf : DifferentiableOn ℂ f U)
    (hz₀ : z₀ ∈ U) (hf₀ : f =ᶠ[𝓝 z₀] 0) : Set.EqOn f 0 U := by
  intro w hw
  let line : ℂ → Cn n := fun t => z₀ + t • (w - z₀)
  have hline_cont : Continuous line :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline_diff : Differentiable ℂ line :=
    (differentiable_const z₀).add
      (((differentiable_id : Differentiable ℂ (fun t : ℂ => t))).smul (differentiable_const (w - z₀)))
  let D : Set ℂ := line ⁻¹' U
  have hD_open : IsOpen D := hU_open.preimage hline_cont
  have h0D : (0 : ℂ) ∈ D := by simp [D, line, hz₀]
  have h1D : (1 : ℂ) ∈ D := by simp [D, line, hw]
  have hseg : segment ℝ (0 : ℂ) (1 : ℂ) ⊆ D := by
    rintro t ⟨a, b, ha, hb, hab, rfl⟩
    change z₀ + ((a : ℝ) • (0 : ℂ) + (b : ℝ) • (1 : ℂ)) • (w - z₀) ∈ U
    have hpt : z₀ + ((a : ℝ) • (0 : ℂ) + (b : ℝ) • (1 : ℂ)) • (w - z₀) =
        a • z₀ + b • w := by
      apply Cn.ext
      intro j
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Complex.real_smul, smul_eq_mul]
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination -z₀ j * habC
    rw [hpt]
    exact hU_conv hz₀ hw ha hb hab
  let C0 : Set ℂ := connectedComponentIn D 0
  have hC0_open : IsOpen C0 := hD_open.connectedComponentIn
  have hC0_pre : IsPreconnected C0 := isPreconnected_connectedComponentIn
  have h0C0 : (0 : ℂ) ∈ C0 := mem_connectedComponentIn h0D
  have h1C0 : (1 : ℂ) ∈ C0 :=
    (convex_segment (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ 0 1) hseg (right_mem_segment ℝ 0 1)
  have hC0_sub : C0 ⊆ D := connectedComponentIn_subset D 0
  have hg_diff : DifferentiableOn ℂ (f ∘ line) C0 :=
    hf.comp hline_diff.differentiableOn hC0_sub
  have hg_ana : AnalyticOnNhd ℂ (f ∘ line) C0 := hg_diff.analyticOnNhd hC0_open
  have hg_zero : (f ∘ line) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have ht : Filter.Tendsto line (𝓝 (0 : ℂ)) (𝓝 z₀) := by
      have hc := hline_cont.continuousAt (x := (0 : ℂ))
      have h0 : line 0 = z₀ := by simp [line]
      exact h0 ▸ hc.tendsto
    exact ht.eventually hf₀
  have h_eq := hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hC0_pre h0C0 hg_zero h1C0
  simpa [Function.comp, line] using h_eq

/-! ### Grassmannian `Gr m n` and Projectivization `ProjCn n` -/

/-- Orthogonal projection `ℂⁿ →L[ℂ] ℂⁿ` onto a complex subspace `S ≤ ℂⁿ`. -/
noncomputable def subspaceProj {n : ℕ} (S : Submodule ℂ (Cn n)) : Cn n →L[ℂ] Cn n :=
  S.starProjection

theorem subspaceProj_injective {n : ℕ} : Function.Injective (subspaceProj (n := n)) := by
  intro S₁ S₂ h
  ext x
  rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff]
  change subspaceProj S₁ x = x ↔ subspaceProj S₂ x = x
  rw [h]

/-- The Grassmannian `Gr(m, n)` of `m`-dimensional complex linear subspaces of `ℂⁿ`
(blueprint convention `c87:conv:W6-setting`, leaf `found:grassmannian`). -/
@[ext] structure Gr (m n : ℕ) where
  /-- Underlying complex linear subspace `S ≤ ℂⁿ`. -/
  subspace : Submodule ℂ (Cn n)
  /-- Dimension condition `dim_ℂ S = m`. -/
  finrank_eq : Module.finrank ℂ subspace = m

namespace Gr

variable {m n : ℕ}

instance : SetLike (Gr m n) (Cn n) where
  coe S := (S.subspace : Set (Cn n))
  coe_injective S₁ S₂ h := by
    ext x
    exact Set.ext_iff.mp h x

instance : CoeOut (Gr m n) (Submodule ℂ (Cn n)) where
  coe := Gr.subspace

@[simp] theorem mem_subspace_iff (S : Gr m n) (z : Cn n) :
    z ∈ S.subspace ↔ z ∈ S := Iff.rfl

@[simp] theorem zero_mem (S : Gr m n) : (0 : Cn n) ∈ S := S.subspace.zero_mem

/-- Projection map `Gr(m, n) → (ℂⁿ →L[ℂ] ℂⁿ)` inducing the metric/manifold topology on `Gr(m, n)`. -/
noncomputable def toProj (S : Gr m n) : Cn n →L[ℂ] Cn n :=
  subspaceProj S.subspace

theorem toProj_injective : Function.Injective (toProj (m := m) (n := n)) := by
  intro S₁ S₂ h
  have hsub : S₁.subspace = S₂.subspace := subspaceProj_injective h
  cases S₁; cases S₂; simp only [mk.injEq]; exact hsub

noncomputable instance : MetricSpace (Gr m n) :=
  MetricSpace.induced toProj toProj_injective inferInstance

/-- Standard coordinate `m`-plane `span(e_0, …, e_{m-1}) ∈ Gr(m, n)` when `m ≤ n`. -/
noncomputable def stdPlane {m n : ℕ} (hm : m ≤ n) : Gr m n where
  subspace := Submodule.span ℂ (Set.range fun i : Fin m => Cn.e ⟨i.val, by omega⟩)
  finrank_eq := by
    have hli : LinearIndependent ℂ (fun i : Fin m => (Cn.e ⟨i.val, by omega⟩ : Cn n)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi : (EuclideanSpace.proj (𝕜 := ℂ) ⟨i.val, by omega⟩)
          (∑ j : Fin m, c j • (Cn.e ⟨j.val, by omega⟩ : Cn n)) = 0 := by
        rw [hc]; simp
      rw [map_sum, Finset.sum_eq_single i] at hi
      · simpa [Cn.e] using hi
      · intro j _ hji
        have hne : ¬ (⟨i.val, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := fun heq =>
          hji (Fin.ext (Fin.mk.inj heq).symm)
        simp [Cn.e, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
    rw [finrank_span_eq_card hli, Fintype.card_fin]

theorem nonempty_of_le {m n : ℕ} (hm : m ≤ n) : Nonempty (Gr m n) :=
  ⟨stdPlane hm⟩

theorem isEmpty_of_gt {m n : ℕ} (hm : n < m) : IsEmpty (Gr m n) := by
  refine ⟨fun S => ?_⟩
  have hle : Module.finrank ℂ S.subspace ≤ Module.finrank ℂ (Cn n) :=
    Submodule.finrank_le S.subspace
  have hfin : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  rw [S.finrank_eq, hfin] at hle
  omega

/-- The unique `n`-plane `ℂⁿ ∈ Gr(n, n)`. -/
def top (n : ℕ) : Gr n n where
  subspace := ⊤
  finrank_eq := by simp [Cn]

instance subsingleton_self (n : ℕ) : Subsingleton (Gr n n) where
  allEq S₁ S₂ := by
    have hfin : Module.finrank ℂ (Cn n) = n := by simp [Cn]
    have h₁ : S₁.subspace = ⊤ := Submodule.eq_top_of_finrank_eq (S₁.finrank_eq.trans hfin.symm)
    have h₂ : S₂.subspace = ⊤ := Submodule.eq_top_of_finrank_eq (S₂.finrank_eq.trans hfin.symm)
    cases S₁; cases S₂; simp only [mk.injEq]; exact h₁.trans h₂.symm

instance unique_self (n : ℕ) : Unique (Gr n n) where
  default := top n
  uniq S := Subsingleton.elim S (top n)

end Gr

/-- A subset `E ⊆ Gr(m, n)` is generic if it contains a dense open subset of `Gr(m, n)`
(blueprint convention `c87:conv:W6-setting`, definition `c87:def:W6-slice-contact`). -/
def IsGenericSet {m n : ℕ} (E : Set (Gr m n)) : Prop :=
  ∃ U : Set (Gr m n), IsOpen U ∧ Dense U ∧ U ⊆ E

/-- A property `P : Gr(m, n) → Prop` holds generically if `{S | P S}` contains a dense open set. -/
def HoldsGenerically {m n : ℕ} (P : Gr m n → Prop) : Prop :=
  IsGenericSet {S | P S}

theorem IsGenericSet.univ (m n : ℕ) : IsGenericSet (Set.univ : Set (Gr m n)) :=
  ⟨Set.univ, isOpen_univ, dense_univ, Set.Subset.rfl⟩

theorem IsGenericSet.mono {m n : ℕ} {E₁ E₂ : Set (Gr m n)} (h : IsGenericSet E₁)
    (hsub : E₁ ⊆ E₂) : IsGenericSet E₂ :=
  let ⟨U, hUo, hUd, hUE⟩ := h
  ⟨U, hUo, hUd, hUE.trans hsub⟩

theorem IsGenericSet.inter {m n : ℕ} {E₁ E₂ : Set (Gr m n)} (h₁ : IsGenericSet E₁)
    (h₂ : IsGenericSet E₂) : IsGenericSet (E₁ ∩ E₂) := by
  obtain ⟨U₁, hU₁o, hU₁d, hU₁E⟩ := h₁
  obtain ⟨U₂, hU₂o, hU₂d, hU₂E⟩ := h₂
  exact ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, hU₁d.inter_of_isOpen_left hU₂d hU₁o,
    Set.inter_subset_inter hU₁E hU₂E⟩

theorem IsGenericSet.nonempty_of_le {m n : ℕ} (hm : m ≤ n) {E : Set (Gr m n)}
    (h : IsGenericSet E) : E.Nonempty := by
  have : Nonempty (Gr m n) := Gr.nonempty_of_le hm
  obtain ⟨U, _, hUd, hUE⟩ := h
  exact hUd.nonempty.mono hUE

/-- Complex projective space `ℙ^{n-1} = ℙ(ℂⁿ)` (`Projectivization ℂ (Cn n)`), equipped with the
metric topology induced by orthogonal projection onto the corresponding complex line. -/
def ProjCn (n : ℕ) : Type := Projectivization ℂ (Cn n)

namespace ProjCn

variable {n : ℕ}

/-- Construct `[v] ∈ ℙ(ℂⁿ)` from `v ≠ 0`. -/
noncomputable def mk (v : Cn n) (hv : v ≠ 0) : ProjCn n := Projectivization.mk ℂ v hv

/-- Underlying `1`-dimensional subspace `ℂ v ≤ ℂⁿ` of `y ∈ ℙ(ℂⁿ)`. -/
noncomputable def submodule (y : ProjCn n) : Submodule ℂ (Cn n) :=
  Projectivization.submodule y

/-- Chosen nonzero representative vector of `y ∈ ℙ(ℂⁿ)`. -/
noncomputable def rep (y : ProjCn n) : Cn n := Projectivization.rep y

theorem rep_nonzero (y : ProjCn n) : y.rep ≠ 0 := Projectivization.rep_nonzero y

@[simp] theorem mk_rep (y : ProjCn n) : mk y.rep y.rep_nonzero = y :=
  Projectivization.mk_rep y

theorem mem_submodule_iff {y : ProjCn n} {v : Cn n} (hv : v ≠ 0) :
    mk v hv = y ↔ v ∈ y.submodule := by
  let yP : Projectivization ℂ (Cn n) := y
  change Projectivization.mk ℂ v hv = yP ↔ v ∈ Projectivization.submodule yP
  rw [← Projectivization.submodule_injective.eq_iff, Projectivization.submodule_mk,
    Projectivization.submodule_eq, Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨u, hu⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨((u⁻¹ : ℂˣ) : ℂ), by rw [← hu, ← Units.smul_def, inv_smul_smul]⟩
  · intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc; exact hv hc.symm
    refine ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), ?_⟩
    change c⁻¹ • v = yP.rep
    rw [← hc, inv_smul_smul₀ hc0]

theorem submodule_injective : Function.Injective (submodule (n := n)) :=
  Projectivization.submodule_injective

noncomputable instance : MetricSpace (ProjCn n) :=
  MetricSpace.induced (fun y : ProjCn n => subspaceProj y.submodule)
    (subspaceProj_injective.comp submodule_injective) inferInstance

end ProjCn

/-- Projectivization `ℙ(X) = {[v] ∈ ℙ(ℂⁿ) : v ∈ X \ {0}}` of a subset `X ⊆ ℂⁿ`. -/
def projOfSet {n : ℕ} (X : Set (Cn n)) : Set (ProjCn n) :=
  {y : ProjCn n | ∃ (v : Cn n) (hv : v ≠ 0), v ∈ X ∧ ProjCn.mk v hv = y}

/-- Affine preimage cone `{v ∈ ℂⁿ \ {0} : [v] ∈ Y}` of a projective subset `Y ⊆ ℙ(ℂⁿ)`. -/
def affineCone {n : ℕ} (Y : Set (ProjCn n)) : Set (Cn n) :=
  {v : Cn n | ∃ hv : v ≠ 0, ProjCn.mk v hv ∈ Y}

@[simp] theorem projOfSet_empty (n : ℕ) : projOfSet (∅ : Set (Cn n)) = ∅ := by
  ext y; simp [projOfSet]

@[simp] theorem projOfSet_singleton_zero (n : ℕ) : projOfSet ({(0 : Cn n)} : Set (Cn n)) = ∅ := by
  ext y; simp [projOfSet]

theorem mem_projOfSet_of_cone {n : ℕ} {X : Set (Cn n)}
    (hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X, c • z ∈ X) (y : ProjCn n) :
    y ∈ projOfSet X ↔ y.rep ∈ X := by
  constructor
  · rintro ⟨v, hv, hvX, hmk⟩
    have hmem : v ∈ y.submodule := (ProjCn.mem_submodule_iff hv).mp hmk
    let yP : Projectivization ℂ (Cn n) := y
    have hmemP : v ∈ Projectivization.submodule yP := hmem
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hmemP
    obtain ⟨c, hc⟩ := hmemP
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc; exact hv hc.symm
    have hrep : y.rep = c⁻¹ • v := by
      change Projectivization.rep yP = c⁻¹ • v
      rw [← hc, inv_smul_smul₀ hc0]
    rw [hrep]
    exact hcone c⁻¹ (inv_ne_zero hc0) v hvX
  · intro hrep
    exact ⟨y.rep, y.rep_nonzero, hrep, y.mk_rep⟩

/-! ### Set germs `SetGerm n z₀`, analytic sets, analytic germs, and dimension -/

/-- Setoid of subsets of `ℂⁿ` agreeing on an open neighbourhood of `z₀` (`X =ᶠ[𝓝 z₀] Y`). -/
def setGermSetoid (n : ℕ) (z₀ : Cn n) : Setoid (Set (Cn n)) where
  r X Y := X =ᶠ[𝓝 z₀] Y
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Germ of a subset of `ℂⁿ` at `z₀`. -/
def SetGerm (n : ℕ) (z₀ : Cn n) : Type := Quotient (setGermSetoid n z₀)

/-- Germ of a subset of `ℂⁿ` at `0 ∈ ℂⁿ`. -/
abbrev SetGerm0 (n : ℕ) : Type := SetGerm n 0

/-! ### Complex-analytic subsets and smooth submanifold points -/

/-- `X` is a closed complex-analytic subset of the open set `U ⊆ ℂⁿ`: `U` is open, `X ⊆ U`, and
locally around every point of `U`, `X` is the common zero locus of finitely many holomorphic
functions (`c87:conv:W6-setting`, `found:analytic-germs`). -/
def IsAnalyticSet {n : ℕ} (U X : Set (Cn n)) : Prop :=
  IsOpen U ∧ X ⊆ U ∧
  ∀ p ∈ U, ∃ W : Set (Cn n), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
    ∃ (k : ℕ) (f : Fin k → Cn n → ℂ),
      (∀ i, DifferentiableOn ℂ (f i) W) ∧
      X ∩ W = {z ∈ W | ∀ i, f i z = 0}

theorem isAnalyticSet_empty {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) :
    IsAnalyticSet U ∅ := by
  refine ⟨hU, Set.empty_subset U, fun p hp => ⟨U, hU, hp, Set.Subset.rfl, 1, fun _ _ => 1,
    fun _ => differentiableOn_const 1, ?_⟩⟩
  ext z; simp

theorem isAnalyticSet_self {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) :
    IsAnalyticSet U U := by
  refine ⟨hU, Set.Subset.rfl, fun p hp => ⟨U, hU, hp, Set.Subset.rfl, 0, Fin.elim0,
    fun i => Fin.elim0 i, ?_⟩⟩
  ext z; simp

theorem IsAnalyticSet.mono_open {n : ℕ} {U U' X : Set (Cn n)} (h : IsAnalyticSet U X)
    (hU' : IsOpen U') (hsub : U' ⊆ U) : IsAnalyticSet U' (X ∩ U') := by
  refine ⟨hU', Set.inter_subset_right, fun p hp => ?_⟩
  obtain ⟨W, hWo, hpW, _, k, f, hf, hXW⟩ := h.2.2 p (hsub hp)
  refine ⟨W ∩ U', hWo.inter hU', ⟨hpW, hp⟩, Set.inter_subset_right, k, f,
    fun i => (hf i).mono Set.inter_subset_left, ?_⟩
  ext z
  have hz : z ∈ X ∩ W ↔ z ∈ W ∧ ∀ i, f i z = 0 := by
    simpa using Set.ext_iff.mp hXW z
  constructor
  · rintro ⟨⟨hzX, hzU'⟩, hzW, _⟩
    exact ⟨⟨hzW, hzU'⟩, (hz.mp ⟨hzX, hzW⟩).2⟩
  · rintro ⟨⟨hzW, hzU'⟩, hzf⟩
    exact ⟨⟨(hz.mpr ⟨hzW, hzf⟩).1, hzU'⟩, hzW, hzU'⟩

theorem IsAnalyticSet.inter {n : ℕ} {U X₁ X₂ : Set (Cn n)} (h₁ : IsAnalyticSet U X₁)
    (h₂ : IsAnalyticSet U X₂) : IsAnalyticSet U (X₁ ∩ X₂) := by
  refine ⟨h₁.1, Set.inter_subset_left.trans h₁.2.1, fun p hp => ?_⟩
  obtain ⟨W₁, hW₁o, hpW₁, hW₁U, k₁, f₁, hf₁, hX₁W⟩ := h₁.2.2 p hp
  obtain ⟨W₂, hW₂o, hpW₂, _, k₂, f₂, hf₂, hX₂W⟩ := h₂.2.2 p hp
  refine ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hpW₁, hpW₂⟩, Set.inter_subset_left.trans hW₁U,
    k₁ + k₂, Fin.append f₁ f₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa only [Fin.append_left] using (hf₁ i₁).mono Set.inter_subset_left
    · simpa only [Fin.append_right] using (hf₂ i₂).mono Set.inter_subset_right
  · ext z
    have hz₁ : z ∈ X₁ ∩ W₁ ↔ z ∈ W₁ ∧ ∀ i, f₁ i z = 0 := by
      simpa using Set.ext_iff.mp hX₁W z
    have hz₂ : z ∈ X₂ ∩ W₂ ↔ z ∈ W₂ ∧ ∀ i, f₂ i z = 0 := by
      simpa using Set.ext_iff.mp hX₂W z
    constructor
    · rintro ⟨⟨hzX₁, hzX₂⟩, hzW₁, hzW₂⟩
      refine ⟨⟨hzW₁, hzW₂⟩, fun i => ?_⟩
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simpa [Fin.append_left] using (hz₁.mp ⟨hzX₁, hzW₁⟩).2 i₁
      · simpa [Fin.append_right] using (hz₂.mp ⟨hzX₂, hzW₂⟩).2 i₂
    · rintro ⟨⟨hzW₁, hzW₂⟩, hzf⟩
      have h₁z : ∀ i₁, f₁ i₁ z = 0 := fun i₁ => by
        simpa [Fin.append_left] using hzf (Fin.castAdd k₂ i₁)
      have h₂z : ∀ i₂, f₂ i₂ z = 0 := fun i₂ => by
        simpa [Fin.append_right] using hzf (Fin.natAdd k₁ i₂)
      exact ⟨⟨(hz₁.mpr ⟨hzW₁, h₁z⟩).1, (hz₂.mpr ⟨hzW₂, h₂z⟩).1⟩, hzW₁, hzW₂⟩

theorem IsAnalyticSet.union {n : ℕ} {U X₁ X₂ : Set (Cn n)} (h₁ : IsAnalyticSet U X₁)
    (h₂ : IsAnalyticSet U X₂) : IsAnalyticSet U (X₁ ∪ X₂) := by
  refine ⟨h₁.1, Set.union_subset h₁.2.1 h₂.2.1, fun p hp => ?_⟩
  obtain ⟨W₁, hW₁o, hpW₁, hW₁U, k₁, f₁, hf₁, hX₁W⟩ := h₁.2.2 p hp
  obtain ⟨W₂, hW₂o, hpW₂, _, k₂, f₂, hf₂, hX₂W⟩ := h₂.2.2 p hp
  refine ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hpW₁, hpW₂⟩, Set.inter_subset_left.trans hW₁U,
    k₁ * k₂, fun idx z => f₁ (finProdFinEquiv.symm idx).1 z * f₂ (finProdFinEquiv.symm idx).2 z,
    ?_, ?_⟩
  · intro idx
    exact ((hf₁ _).mono Set.inter_subset_left).mul ((hf₂ _).mono Set.inter_subset_right)
  · ext z
    have hz₁ : z ∈ X₁ ∩ W₁ ↔ z ∈ W₁ ∧ ∀ i, f₁ i z = 0 := by
      simpa using Set.ext_iff.mp hX₁W z
    have hz₂ : z ∈ X₂ ∩ W₂ ↔ z ∈ W₂ ∧ ∀ i, f₂ i z = 0 := by
      simpa using Set.ext_iff.mp hX₂W z
    constructor
    · rintro ⟨hzU, hzW₁, hzW₂⟩
      rcases hzU with hzX₁ | hzX₂
      · refine ⟨⟨hzW₁, hzW₂⟩, fun idx => ?_⟩
        dsimp only
        rw [(hz₁.mp ⟨hzX₁, hzW₁⟩).2 _, zero_mul]
      · refine ⟨⟨hzW₁, hzW₂⟩, fun idx => ?_⟩
        dsimp only
        rw [(hz₂.mp ⟨hzX₂, hzW₂⟩).2 _, mul_zero]
    · rintro ⟨⟨hzW₁, hzW₂⟩, hprod⟩
      by_cases hall₁ : ∀ i₁, f₁ i₁ z = 0
      · exact ⟨Or.inl (hz₁.mpr ⟨hzW₁, hall₁⟩).1, hzW₁, hzW₂⟩
      · obtain ⟨i₁, hi₁⟩ := Classical.not_forall.mp hall₁
        have hall₂ : ∀ i₂, f₂ i₂ z = 0 := by
          intro i₂
          have hm := hprod (finProdFinEquiv (i₁, i₂))
          simp only [Equiv.symm_apply_apply, mul_eq_zero] at hm
          exact hm.resolve_left hi₁
        exact ⟨Or.inr (hz₂.mpr ⟨hzW₂, hall₂⟩).1, hzW₁, hzW₂⟩

theorem isAnalyticSet_submodule {n : ℕ} (S : Submodule ℂ (Cn n)) :
    IsAnalyticSet Set.univ (S : Set (Cn n)) := by
  refine ⟨isOpen_univ, Set.subset_univ _, fun p _ => ?_⟩
  let P : Cn n →L[ℂ] Cn n := ContinuousLinearMap.id ℂ (Cn n) - subspaceProj S
  let projCoord : Fin n → Cn n →L[ℂ] ℂ := fun i => EuclideanSpace.proj i
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, Set.Subset.rfl, n,
    fun i z => projCoord i (P z),
    fun i => ((projCoord i).comp P).differentiable.differentiableOn, ?_⟩
  ext z
  change (z ∈ S ∧ z ∈ Set.univ) ↔ z ∈ Set.univ ∧ ∀ i, projCoord i (P z) = 0
  simp only [Set.mem_univ, and_true, true_and, ← Submodule.starProjection_eq_self_iff]
  constructor
  · intro hz i
    simp [P, subspaceProj, hz]
  · intro hz
    apply Cn.ext
    intro i
    have hi := hz i
    change (z - subspaceProj S z) i = 0 at hi
    simp only [PiLp.sub_apply, sub_eq_zero] at hi
    exact hi.symm

/-- `p` is an embedded `d`-dimensional complex-manifold point of `X ⊆ ℂⁿ`: there is an open
neighbourhood `W ∋ p` in `ℂⁿ`, an open set `O ⊆ ℂᵈ`, a holomorphic parametrization `φ : O → ℂⁿ`,
and a holomorphic left-inverse `ψ : W → ℂᵈ` such that `φ(O) = X ∩ W` and `ψ(φ(u)) = u` on `O`. -/
def IsComplexManifoldAt {n : ℕ} (d : ℕ) (X : Set (Cn n)) (p : Cn n) : Prop :=
  p ∈ X ∧ ∃ (W : Set (Cn n)) (O : Set (Cn d)) (φ : Cn d → Cn n) (ψ : Cn n → Cn d),
    IsOpen W ∧ p ∈ W ∧ IsOpen O ∧
    DifferentiableOn ℂ φ O ∧ DifferentiableOn ℂ ψ W ∧
    φ '' O = X ∩ W ∧ ∀ u ∈ O, ψ (φ u) = u

theorem IsComplexManifoldAt.le_ambient {n d : ℕ} {X : Set (Cn n)} {p : Cn n}
    (h : IsComplexManifoldAt d X p) : d ≤ n := by
  obtain ⟨hpX, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ := h
  have hp_mem : p ∈ φ '' O := himg.symm ▸ ⟨hpX, hpW⟩
  obtain ⟨u₀, hu₀O, rfl⟩ := hp_mem
  have hφ_at : DifferentiableAt ℂ φ u₀ := hφ.differentiableAt (hOo.mem_nhds hu₀O)
  have hψ_at : DifferentiableAt ℂ ψ (φ u₀) := hψ.differentiableAt (hWo.mem_nhds hpW)
  have hcomp_eq : (ψ ∘ φ) =ᶠ[𝓝 u₀] id :=
    Filter.eventually_of_mem (hOo.mem_nhds hu₀O) fun u hu => hleft u hu
  have hfderiv_comp : (fderiv ℂ ψ (φ u₀)).comp (fderiv ℂ φ u₀) = ContinuousLinearMap.id ℂ (Cn d) := by
    have h1 : HasFDerivAt (ψ ∘ φ) ((fderiv ℂ ψ (φ u₀)).comp (fderiv ℂ φ u₀)) u₀ :=
      hψ_at.hasFDerivAt.comp u₀ hφ_at.hasFDerivAt
    have h2 : HasFDerivAt (id : Cn d → Cn d) (ContinuousLinearMap.id ℂ (Cn d)) u₀ :=
      (ContinuousLinearMap.id ℂ (Cn d)).hasFDerivAt
    exact (hcomp_eq.hasFDerivAt_iff.mp h1).unique h2
  have hinj : Function.Injective (fderiv ℂ φ u₀ : Cn d →ₗ[ℂ] Cn n) := by
    intro v₁ v₂ hv
    have := congrArg (fderiv ℂ ψ (φ u₀)) hv
    simpa [← ContinuousLinearMap.comp_apply, hfderiv_comp] using this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Cn] using hle

theorem IsComplexManifoldAt.congr_nhd {n d : ℕ} {X₁ X₂ : Set (Cn n)} {p : Cn n}
    (h : IsComplexManifoldAt d X₁ p) {U : Set (Cn n)} (hUo : IsOpen U) (hpU : p ∈ U)
    (heq : X₁ ∩ U = X₂ ∩ U) : IsComplexManifoldAt d X₂ p := by
  obtain ⟨hpX₁, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ := h
  have hpX₂ : p ∈ X₂ := (Set.ext_iff.mp heq p |>.mp ⟨hpX₁, hpU⟩).1
  let O' : Set (Cn d) := {u ∈ O | φ u ∈ U}
  have hO'o : IsOpen O' := hφ.continuousOn.isOpen_inter_preimage hOo hUo
  refine ⟨hpX₂, W ∩ U, O', φ, ψ, hWo.inter hUo, ⟨hpW, hpU⟩, hO'o,
    hφ.mono (fun _ hu => hu.1), hψ.mono Set.inter_subset_left, ?_,
    fun u hu => hleft u hu.1⟩
  ext z
  constructor
  · rintro ⟨u, ⟨huO, hφU⟩, rfl⟩
    have hXW : φ u ∈ X₁ ∩ W := himg ▸ ⟨u, huO, rfl⟩
    have hX₂U : φ u ∈ X₂ ∩ U := heq ▸ ⟨hXW.1, hφU⟩
    exact ⟨hX₂U.1, hXW.2, hφU⟩
  · rintro ⟨hzX₂, hzW, hzU⟩
    have hzX₁U : z ∈ X₁ ∩ U := heq.symm ▸ ⟨hzX₂, hzU⟩
    have hzφ : z ∈ φ '' O := himg.symm ▸ ⟨hzX₁U.1, hzW⟩
    obtain ⟨u, huO, rfl⟩ := hzφ
    exact ⟨u, ⟨huO, hzU⟩, rfl⟩

/-- `X` contains `d`-dimensional complex-manifold points in every open neighbourhood of `z₀`. -/
def HasDimNearSet {n : ℕ} (d : ℕ) (X : Set (Cn n)) (z₀ : Cn n) : Prop :=
  ∀ U : Set (Cn n), IsOpen U → z₀ ∈ U → ∃ p ∈ X ∩ U, IsComplexManifoldAt d X p

theorem HasDimNearSet.congr_of_eventuallyEq {n d : ℕ} {X₁ X₂ : Set (Cn n)} {z₀ : Cn n}
    (h : X₁ =ᶠ[𝓝 z₀] X₂) : HasDimNearSet d X₁ z₀ ↔ HasDimNearSet d X₂ z₀ := by
  have hiff_ev : ∀ᶠ z in 𝓝 z₀, z ∈ X₁ ↔ z ∈ X₂ :=
    h.mono fun _ hz => Eq.to_iff hz
  obtain ⟨U₀, hU₀_mem, hU₀_eq⟩ := Filter.eventually_iff_exists_mem.mp hiff_ev
  obtain ⟨V₀, hV₀_sub, hV₀o, hz₀V⟩ := mem_nhds_iff.mp hU₀_mem
  have heq : X₁ ∩ V₀ = X₂ ∩ V₀ := by
    ext z
    simp only [Set.mem_inter_iff]
    exact and_congr_left fun hz => hU₀_eq z (hV₀_sub hz)
  constructor
  · intro h₁ U hUo hz₀U
    obtain ⟨p, ⟨hpX₁, hpU, hpV⟩, hman⟩ := h₁ (U ∩ V₀) (hUo.inter hV₀o) ⟨hz₀U, hz₀V⟩
    have hpX₂ : p ∈ X₂ := (hU₀_eq p (hV₀_sub hpV)).mp hpX₁
    exact ⟨p, ⟨hpX₂, hpU⟩, hman.congr_nhd hV₀o hpV heq⟩
  · intro h₂ U hUo hz₀U
    obtain ⟨p, ⟨hpX₂, hpU, hpV⟩, hman⟩ := h₂ (U ∩ V₀) (hUo.inter hV₀o) ⟨hz₀U, hz₀V⟩
    have hpX₁ : p ∈ X₁ := (hU₀_eq p (hV₀_sub hpV)).mpr hpX₂
    exact ⟨p, ⟨hpX₁, hpU⟩, hman.congr_nhd hV₀o hpV heq.symm⟩

namespace SetGerm

variable {n : ℕ} {z₀ : Cn n}

/-- Germ of a subset `X ⊆ ℂⁿ` at `z₀`. -/
def ofSet (X : Set (Cn n)) : SetGerm n z₀ := Quotient.mk'' X

theorem ofSet_eq_iff {X Y : Set (Cn n)} :
    (ofSet X : SetGerm n z₀) = ofSet Y ↔ X =ᶠ[𝓝 z₀] Y :=
  Quotient.eq''

theorem ofSet_eq_iff_nhd {X Y : Set (Cn n)} :
    (ofSet X : SetGerm n z₀) = ofSet Y ↔
      ∃ U : Set (Cn n), IsOpen U ∧ z₀ ∈ U ∧ X ∩ U = Y ∩ U := by
  rw [ofSet_eq_iff]
  constructor
  · intro h
    have hiff_ev : ∀ᶠ z in 𝓝 z₀, z ∈ X ↔ z ∈ Y :=
      h.mono fun _ hz => Eq.to_iff hz
    obtain ⟨V, hV, hiff⟩ := Filter.eventually_iff_exists_mem.mp hiff_ev
    obtain ⟨U, hUV, hUo, hzU⟩ := mem_nhds_iff.mp hV
    refine ⟨U, hUo, hzU, ?_⟩
    ext z
    simp only [Set.mem_inter_iff]
    exact and_congr_left fun hz => hiff z (hUV hz)
  · rintro ⟨U, hUo, hzU, heq⟩
    refine Filter.eventually_of_mem (hUo.mem_nhds hzU) fun z hz => propext ?_
    have := Set.ext_iff.mp heq z
    simpa [hz] using this

/-- Chosen representative subset `V.rep ⊆ ℂⁿ` of a germ `V`. -/
noncomputable def rep (V : SetGerm n z₀) : Set (Cn n) := Quotient.out V

@[simp] theorem ofSet_rep (V : SetGerm n z₀) : ofSet V.rep = V := Quotient.out_eq V

/-- Whether `z₀` belongs to `V` (well-defined on germs at `z₀`). -/
def MemBase (V : SetGerm n z₀) : Prop :=
  Quotient.liftOn' V (fun X => z₀ ∈ X) fun _ _ h =>
    h.self_of_nhds

@[simp] theorem memBase_ofSet (X : Set (Cn n)) :
    (ofSet X : SetGerm n z₀).MemBase ↔ z₀ ∈ X := Iff.rfl

instance : PartialOrder (SetGerm n z₀) where
  le V₁ V₂ := Quotient.liftOn₂' V₁ V₂ (fun X₁ X₂ => ∀ᶠ z in 𝓝 z₀, z ∈ X₁ → z ∈ X₂)
    fun _ _ _ _ h₁ h₂ => propext <| Filter.eventually_congr <|
      (h₁.and h₂).mono fun _ ⟨hz₁, hz₂⟩ =>
        imp_congr hz₁.to_iff hz₂.to_iff
  le_refl V := Quotient.inductionOn' V fun _ => Filter.Eventually.of_forall fun _ hz => hz
  le_trans V₁ V₂ V₃ := Quotient.inductionOn₃' V₁ V₂ V₃ fun _ _ _ h₁₂ h₂₃ =>
    (h₁₂.and h₂₃).mono fun _ ⟨h₁, h₂⟩ hz => h₂ (h₁ hz)
  le_antisymm V₁ V₂ := Quotient.inductionOn₂' V₁ V₂ fun _ _ h₁₂ h₂₁ =>
    Quotient.sound' <| (h₁₂.and h₂₁).mono fun _ ⟨h₁, h₂⟩ => propext ⟨h₁, h₂⟩

theorem ofSet_le_iff {X Y : Set (Cn n)} :
    (ofSet X : SetGerm n z₀) ≤ ofSet Y ↔ ∀ᶠ z in 𝓝 z₀, z ∈ X → z ∈ Y := Iff.rfl

theorem ofSet_mono {X Y : Set (Cn n)} (h : X ⊆ Y) :
    (ofSet X : SetGerm n z₀) ≤ ofSet Y :=
  Filter.Eventually.of_forall fun _ hz => h hz

instance : DistribLattice (SetGerm n z₀) where
  sup V₁ V₂ := Quotient.liftOn₂' V₁ V₂ (fun X₁ X₂ => ofSet (X₁ ∪ X₂))
    fun _ _ _ _ h₁ h₂ => ofSet_eq_iff.mpr (h₁.union h₂)
  le_sup_left V₁ V₂ := Quotient.inductionOn₂' V₁ V₂ fun _ _ =>
    Filter.Eventually.of_forall fun _ hz => Or.inl hz
  le_sup_right V₁ V₂ := Quotient.inductionOn₂' V₁ V₂ fun _ _ =>
    Filter.Eventually.of_forall fun _ hz => Or.inr hz
  sup_le V₁ V₂ V₃ := Quotient.inductionOn₃' V₁ V₂ V₃ fun _ _ _ h₁ h₂ =>
    (h₁.and h₂).mono fun _ ⟨h₁z, h₂z⟩ hz => hz.elim h₁z h₂z
  inf V₁ V₂ := Quotient.liftOn₂' V₁ V₂ (fun X₁ X₂ => ofSet (X₁ ∩ X₂))
    fun _ _ _ _ h₁ h₂ => ofSet_eq_iff.mpr (h₁.inter h₂)
  inf_le_left V₁ V₂ := Quotient.inductionOn₂' V₁ V₂ fun _ _ =>
    Filter.Eventually.of_forall fun _ hz => hz.1
  inf_le_right V₁ V₂ := Quotient.inductionOn₂' V₁ V₂ fun _ _ =>
    Filter.Eventually.of_forall fun _ hz => hz.2
  le_inf V₁ V₂ V₃ := Quotient.inductionOn₃' V₁ V₂ V₃ fun _ _ _ h₁ h₂ =>
    (h₁.and h₂).mono fun _ ⟨h₁z, h₂z⟩ hz => ⟨h₁z hz, h₂z hz⟩
  le_sup_inf V₁ V₂ V₃ := Quotient.inductionOn₃' V₁ V₂ V₃ fun _ _ _ =>
    Filter.Eventually.of_forall fun _ ⟨h₁₂, h₁₃⟩ =>
      h₁₂.elim Or.inl fun h₂ => h₁₃.elim Or.inl fun h₃ => Or.inr ⟨h₂, h₃⟩

instance : BoundedOrder (SetGerm n z₀) where
  top := ofSet Set.univ
  le_top V := Quotient.inductionOn' V fun _ =>
    Filter.Eventually.of_forall fun _ _ => trivial
  bot := ofSet ∅
  bot_le V := Quotient.inductionOn' V fun _ =>
    Filter.Eventually.of_forall fun _ hz => False.elim hz

@[simp] theorem ofSet_empty : (ofSet (∅ : Set (Cn n)) : SetGerm n z₀) = ⊥ := rfl
@[simp] theorem ofSet_univ : (ofSet (Set.univ : Set (Cn n)) : SetGerm n z₀) = ⊤ := rfl
@[simp] theorem ofSet_union (X Y : Set (Cn n)) :
    (ofSet (X ∪ Y) : SetGerm n z₀) = ofSet X ⊔ ofSet Y := rfl
@[simp] theorem ofSet_inter (X Y : Set (Cn n)) :
    (ofSet (X ∩ Y) : SetGerm n z₀) = ofSet X ⊓ ofSet Y := rfl

theorem le_memBase {V₁ V₂ : SetGerm n z₀} (h : V₁ ≤ V₂) (hm : V₁.MemBase) : V₂.MemBase := by
  induction V₁ using Quotient.inductionOn'
  induction V₂ using Quotient.inductionOn'
  exact h.self_of_nhds hm

/-- Translate a germ `V` at `z₀` to the germ `V - z₀` at `0 ∈ ℂⁿ`. -/
def subBase (V : SetGerm n z₀) : SetGerm0 n :=
  Quotient.liftOn' V (fun X => ofSet {w : Cn n | z₀ + w ∈ X}) fun X₁ X₂ h => by
    rw [ofSet_eq_iff]
    have hc : Continuous (fun w : Cn n => z₀ + w) :=
      (continuous_const (y := z₀)).add continuous_id
    have ht : Filter.Tendsto (fun w : Cn n => z₀ + w) (𝓝 (0 : Cn n)) (𝓝 z₀) := by
      simpa using hc.continuousAt (x := (0 : Cn n)) |>.tendsto
    exact ht.eventually h

/-- Translate a germ `V₀` at `0` to the germ `z₀ + V₀` at `z₀ ∈ ℂⁿ`. -/
def addBase (z₀ : Cn n) (V₀ : SetGerm0 n) : SetGerm n z₀ :=
  Quotient.liftOn' V₀ (fun X => ofSet {z : Cn n | z - z₀ ∈ X}) fun X₁ X₂ h => by
    rw [ofSet_eq_iff]
    have hc : Continuous (fun z : Cn n => z - z₀) :=
      continuous_id.sub (continuous_const (y := z₀))
    have ht : Filter.Tendsto (fun z : Cn n => z - z₀) (𝓝 z₀) (𝓝 (0 : Cn n)) := by
      simpa using hc.continuousAt (x := z₀) |>.tendsto
    exact ht.eventually h

@[simp] theorem subBase_ofSet (X : Set (Cn n)) :
    (ofSet X : SetGerm n z₀).subBase = ofSet {w : Cn n | z₀ + w ∈ X} := rfl

@[simp] theorem addBase_ofSet (z₀ : Cn n) (X : Set (Cn n)) :
    addBase z₀ (ofSet X : SetGerm0 n) = ofSet {z : Cn n | z - z₀ ∈ X} := rfl

@[simp] theorem subBase_addBase (z₀ : Cn n) (V₀ : SetGerm0 n) :
    (addBase z₀ V₀).subBase = V₀ := by
  induction V₀ using Quotient.inductionOn' with
  | h X =>
    change (addBase z₀ (ofSet X)).subBase = ofSet X
    rw [addBase_ofSet, subBase_ofSet, ofSet_eq_iff]
    exact Filter.Eventually.of_forall fun _ => propext (by simp)

@[simp] theorem addBase_subBase (V : SetGerm n z₀) :
    addBase z₀ V.subBase = V := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change addBase z₀ (ofSet X : SetGerm n z₀).subBase = ofSet X
    rw [subBase_ofSet, addBase_ofSet, ofSet_eq_iff]
    exact Filter.Eventually.of_forall fun _ => propext (by simp)

@[simp] theorem subBase_zero (V : SetGerm0 n) : V.subBase = V := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change (ofSet X : SetGerm0 n).subBase = ofSet X
    rw [subBase_ofSet, ofSet_eq_iff]
    exact Filter.Eventually.of_forall fun _ => propext (by simp)

/-- Pushforward `A(V)` of a germ at `0` under a continuous `ℂ`-linear equivalence `A`. -/
def mapCLE (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) : SetGerm0 n :=
  Quotient.liftOn' V (fun X => ofSet (A '' X)) fun X₁ X₂ h => by
    rw [ofSet_eq_iff]
    have ht : Filter.Tendsto A.symm (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
      have hc := A.symm.continuous.continuousAt (x := (0 : Cn n))
      simpa using hc.tendsto
    have hpre : A.symm ⁻¹' X₁ =ᶠ[𝓝 (0 : Cn n)] A.symm ⁻¹' X₂ := ht.eventually h
    have heq₁ : (A '' X₁ : Set (Cn n)) = A.symm ⁻¹' X₁ := by
      ext z
      exact ⟨fun ⟨x, hx, hAx⟩ => by rw [← hAx]; simpa using hx,
        fun hz => ⟨A.symm z, hz, A.apply_symm_apply z⟩⟩
    have heq₂ : (A '' X₂ : Set (Cn n)) = A.symm ⁻¹' X₂ := by
      ext z
      exact ⟨fun ⟨x, hx, hAx⟩ => by rw [← hAx]; simpa using hx,
        fun hz => ⟨A.symm z, hz, A.apply_symm_apply z⟩⟩
    rwa [heq₁, heq₂]

/-- `V` is an analytic germ at `z₀` if it is represented by a closed complex-analytic subset of
some open neighbourhood of `z₀` (`c87:conv:W6-setting`). -/
def IsAnalyticGerm (V : SetGerm n z₀) : Prop :=
  ∃ (U X : Set (Cn n)), z₀ ∈ U ∧ IsAnalyticSet U X ∧ ofSet X = V

theorem isAnalyticGerm_bot : (⊥ : SetGerm n z₀).IsAnalyticGerm :=
  ⟨Set.univ, ∅, Set.mem_univ z₀, isAnalyticSet_empty isOpen_univ, rfl⟩

theorem isAnalyticGerm_top : (⊤ : SetGerm n z₀).IsAnalyticGerm :=
  ⟨Set.univ, Set.univ, Set.mem_univ z₀, isAnalyticSet_self isOpen_univ, rfl⟩

theorem IsAnalyticGerm.inf {V₁ V₂ : SetGerm n z₀} (h₁ : V₁.IsAnalyticGerm)
    (h₂ : V₂.IsAnalyticGerm) : (V₁ ⊓ V₂).IsAnalyticGerm := by
  obtain ⟨U₁, X₁, hz₁, ha₁, rfl⟩ := h₁
  obtain ⟨U₂, X₂, hz₂, ha₂, rfl⟩ := h₂
  have hU : IsOpen (U₁ ∩ U₂) := ha₁.1.inter ha₂.1
  refine ⟨U₁ ∩ U₂, (X₁ ∩ (U₁ ∩ U₂)) ∩ (X₂ ∩ (U₁ ∩ U₂)), ⟨hz₁, hz₂⟩,
    (ha₁.mono_open hU Set.inter_subset_left).inter (ha₂.mono_open hU Set.inter_subset_right), ?_⟩
  rw [← ofSet_inter, ofSet_eq_iff_nhd]
  refine ⟨U₁ ∩ U₂, hU, ⟨hz₁, hz₂⟩, ?_⟩
  ext z; simp only [Set.mem_inter_iff]; tauto

theorem IsAnalyticGerm.sup {V₁ V₂ : SetGerm n z₀} (h₁ : V₁.IsAnalyticGerm)
    (h₂ : V₂.IsAnalyticGerm) : (V₁ ⊔ V₂).IsAnalyticGerm := by
  obtain ⟨U₁, X₁, hz₁, ha₁, rfl⟩ := h₁
  obtain ⟨U₂, X₂, hz₂, ha₂, rfl⟩ := h₂
  have hU : IsOpen (U₁ ∩ U₂) := ha₁.1.inter ha₂.1
  refine ⟨U₁ ∩ U₂, (X₁ ∩ (U₁ ∩ U₂)) ∪ (X₂ ∩ (U₁ ∩ U₂)), ⟨hz₁, hz₂⟩,
    (ha₁.mono_open hU Set.inter_subset_left).union (ha₂.mono_open hU Set.inter_subset_right), ?_⟩
  rw [← ofSet_union, ofSet_eq_iff_nhd]
  refine ⟨U₁ ∩ U₂, hU, ⟨hz₁, hz₂⟩, ?_⟩
  ext z; simp only [Set.mem_inter_iff, Set.mem_union]; tauto

theorem isAnalyticGerm_submodule (S : Submodule ℂ (Cn n)) :
    (ofSet (S : Set (Cn n)) : SetGerm0 n).IsAnalyticGerm :=
  ⟨Set.univ, S, Set.mem_univ 0, isAnalyticSet_submodule S, rfl⟩

/-- Every nonempty analytic germ at `z₀` contains `z₀` (because analytic sets are relatively closed). -/
theorem IsAnalyticGerm.memBase_of_ne_bot {V : SetGerm n z₀} (hV : V.IsAnalyticGerm)
    (hne : V ≠ ⊥) : V.MemBase := by
  obtain ⟨U, X, hzU, ha, rfl⟩ := hV
  rw [memBase_ofSet]
  by_contra hzX
  obtain ⟨W', hW'o, hzW', _, k', f', hf', hXW'⟩ := ha.2.2 z₀ hzU
  have hz_not' : ¬ ∀ i, f' i z₀ = 0 := by
    intro hall
    have hm : z₀ ∈ {z ∈ W' | ∀ i, f' i z = 0} := ⟨hzW', hall⟩
    exact hzX (hXW'.symm ▸ hm).1
  obtain ⟨i', hfi'⟩ := Classical.not_forall.mp hz_not'
  have hcont : ContinuousAt (f' i') z₀ :=
    (hf' i').continuousOn.continuousAt (hW'o.mem_nhds hzW')
  have hne_nhd : ∀ᶠ z in 𝓝 z₀, f' i' z ≠ 0 := hcont.eventually_ne hfi'
  apply hne
  change (ofSet X : SetGerm n z₀) = ofSet ∅
  rw [ofSet_eq_iff]
  refine ((Filter.eventually_mem_set.mpr (hW'o.mem_nhds hzW')).and hne_nhd).mono ?_
  intro z ⟨hz_in_W', hfnz⟩
  refine propext ⟨fun hz_in_X => ?_, False.elim⟩
  have hm : z ∈ {w ∈ W' | ∀ j, f' j w = 0} := hXW' ▸ ⟨hz_in_X, hz_in_W'⟩
  exact hfnz (hm.2 i')

/-- `V` has `d`-dimensional complex-manifold points in every neighbourhood of `z₀`. -/
def HasDimNear (d : ℕ) (V : SetGerm n z₀) : Prop :=
  Quotient.liftOn' V (fun X => HasDimNearSet d X z₀)
    fun _ _ h => propext (HasDimNearSet.congr_of_eventuallyEq h)

@[simp] theorem hasDimNear_ofSet (d : ℕ) (X : Set (Cn n)) :
    (ofSet X : SetGerm n z₀).HasDimNear d ↔ HasDimNearSet d X z₀ := Iff.rfl

theorem HasDimNear.le_ambient {d : ℕ} {V : SetGerm n z₀} (h : V.HasDimNear d) : d ≤ n := by
  induction V using Quotient.inductionOn' with
  | h X =>
    obtain ⟨_, _, hman⟩ := h Set.univ isOpen_univ (Set.mem_univ z₀)
    exact hman.le_ambient

@[simp] theorem not_hasDimNear_bot (d : ℕ) : ¬ (⊥ : SetGerm n z₀).HasDimNear d := by
  intro h
  obtain ⟨p, hp, _⟩ := h Set.univ isOpen_univ (Set.mem_univ z₀)
  exact hp.1

/-- Dimension of a germ `V` at `z₀` in `WithBot ℕ` (`⊥` when `V` has no complex-manifold points
near `z₀`, e.g. `V = ⊥`, and `(q : WithBot ℕ)` for a `q`-dimensional variety germ). -/
noncomputable def dimWithBot (V : SetGerm n z₀) : WithBot ℕ :=
  sSup ((fun d : ℕ => (d : WithBot ℕ)) '' {d : ℕ | V.HasDimNear d})

/-- `ℕ`-valued dimension of `V` (`0` on `⊥`). -/
noncomputable def dim (V : SetGerm n z₀) : ℕ :=
  sSup {d : ℕ | V.HasDimNear d}

@[simp] theorem dimWithBot_bot : (⊥ : SetGerm n z₀).dimWithBot = ⊥ := by
  simp [dimWithBot]

/-- `V` is a germ at `z₀` of a `q`-dimensional variety: an analytic germ at `z₀` of dimension
exactly `q` (`c87:conv:W6-setting`, `found:analytic-germs`). -/
def IsVarietyGerm (q : ℕ) (V : SetGerm n z₀) : Prop :=
  V.IsAnalyticGerm ∧ V.dimWithBot = (q : WithBot ℕ)

theorem IsVarietyGerm.ne_bot {q : ℕ} {V : SetGerm n z₀} (h : V.IsVarietyGerm q) : V ≠ ⊥ := by
  rintro rfl
  have := h.2
  simp at this

theorem IsVarietyGerm.memBase {q : ℕ} {V : SetGerm n z₀} (h : V.IsVarietyGerm q) : V.MemBase :=
  h.1.memBase_of_ne_bot h.ne_bot

theorem IsVarietyGerm.le_ambient {q : ℕ} {V : SetGerm n z₀} (h : V.IsVarietyGerm q) : q ≤ n := by
  have hle : V.dimWithBot ≤ (n : WithBot ℕ) := by
    unfold dimWithBot
    refine csSup_le' ?_
    rintro _ ⟨d, hd, rfl⟩
    exact WithBot.coe_le_coe.mpr hd.le_ambient
  rw [h.2] at hle
  exact WithBot.coe_le_coe.mp hle

/-- `V` is an irreducible analytic germ at `z₀`: nonempty (`V ≠ ⊥`), analytic, and not the union
of two strictly smaller analytic subgerms (`found:analytic-germs`). -/
def IsIrreducibleAnalyticGerm (V : SetGerm n z₀) : Prop :=
  V.IsAnalyticGerm ∧ V ≠ ⊥ ∧
  ∀ V₁ V₂ : SetGerm n z₀, V₁.IsAnalyticGerm → V₂.IsAnalyticGerm →
    V = V₁ ⊔ V₂ → V = V₁ ∨ V = V₂

/-- `W` is an irreducible component of `V`: a maximal irreducible analytic subgerm of `V`. -/
def IsIrredCompOf (W V : SetGerm n z₀) : Prop :=
  W.IsIrreducibleAnalyticGerm ∧ W ≤ V ∧
  ∀ W' : SetGerm n z₀, W'.IsIrreducibleAnalyticGerm → W ≤ W' → W' ≤ V → W = W'

/-- The set of irreducible components of a germ `V` at `z₀`. -/
def irredComponents (V : SetGerm n z₀) : Set (SetGerm n z₀) :=
  {W | W.IsIrredCompOf V}

@[simp] theorem irredComponents_bot : (⊥ : SetGerm n z₀).irredComponents = ∅ := by
  ext W
  simp only [irredComponents, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hW, hle, _⟩
  exact hW.2.1 (le_bot_iff.mp hle)

theorem irredComponents_of_irreducible {V : SetGerm n z₀} (hV : V.IsIrreducibleAnalyticGerm) :
    V.irredComponents = {V} := by
  ext W
  simp only [irredComponents, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hWV, hmax⟩
    exact hmax V hV hWV le_rfl
  · rintro rfl
    exact ⟨hV, le_rfl, fun W' _ hVW' hW'V => le_antisymm hVW' hW'V⟩

/-- `V` is a pure `q`-dimensional analytic germ at `z₀`. -/
def IsPureVarietyGerm (q : ℕ) (V : SetGerm n z₀) : Prop :=
  V.IsVarietyGerm q ∧ ∀ W ∈ V.irredComponents, W.dimWithBot = (q : WithBot ℕ)

/-- `V_q`: the union of all `q`-dimensional irreducible components of `V` when `V.irredComponents`
is finite (`⊥` otherwise; `found:analytic-germs` (a)). -/
noncomputable def purePart (q : ℕ) (V : SetGerm n z₀) : SetGerm n z₀ :=
  open Classical in
  if h : V.irredComponents.Finite then
    (h.toFinset.filter (fun W => W.dimWithBot = (q : WithBot ℕ))).sup id
  else ⊥

/-- `V_{<q}`: the union of all irreducible components of `V` of dimension `< q` when
`V.irredComponents` is finite (`⊥` otherwise; `found:analytic-germs` (a)). -/
noncomputable def lowerPart (q : ℕ) (V : SetGerm n z₀) : SetGerm n z₀ :=
  open Classical in
  if h : V.irredComponents.Finite then
    (h.toFinset.filter (fun W => W.dimWithBot < (q : WithBot ℕ))).sup id
  else ⊥

theorem purePart_of_irreducible {q : ℕ} {V : SetGerm n z₀} (hV : V.IsIrreducibleAnalyticGerm)
    (hdim : V.dimWithBot = (q : WithBot ℕ)) : V.purePart q = V := by
  classical
  have hfin : V.irredComponents.Finite := by
    rw [irredComponents_of_irreducible hV]
    exact Set.finite_singleton V
  have hfs : hfin.toFinset = {V} := by
    ext W
    simp [irredComponents_of_irreducible hV]
  have hflt : ({V} : Finset (SetGerm n z₀)).filter
      (fun W => W.dimWithBot = (q : WithBot ℕ)) = {V} := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact hdim
  simp only [purePart, hfin, ↓reduceDIte, hfs, hflt, Finset.sup_singleton, id]

theorem lowerPart_of_irreducible {q : ℕ} {V : SetGerm n z₀} (hV : V.IsIrreducibleAnalyticGerm)
    (hdim : V.dimWithBot = (q : WithBot ℕ)) : V.lowerPart q = ⊥ := by
  classical
  have hfin : V.irredComponents.Finite := by
    rw [irredComponents_of_irreducible hV]
    exact Set.finite_singleton V
  have hfs : hfin.toFinset = {V} := by
    ext W
    simp [irredComponents_of_irreducible hV]
  have hflt : ({V} : Finset (SetGerm n z₀)).filter
      (fun W => W.dimWithBot < (q : WithBot ℕ)) = ∅ := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    rw [hdim]
    exact lt_irrefl _
  simp only [lowerPart, hfin, ↓reduceDIte, hfs, hflt, Finset.sup_empty]

/-! ### Translation invariance of `IsAnalyticGerm` and `IsVarietyGerm` -/

theorem isAnalyticGerm_subBase_iff {V : SetGerm n z₀} :
    V.subBase.IsAnalyticGerm ↔ V.IsAnalyticGerm := by
  constructor
  · rintro ⟨U, X, h0U, ha, heq⟩
    let U' : Set (Cn n) := (fun z => z - z₀) ⁻¹' U
    let X' : Set (Cn n) := (fun z => z - z₀) ⁻¹' X
    have hU'o : IsOpen U' := ha.1.preimage (continuous_id.sub continuous_const)
    have hha' : IsAnalyticSet U' X' := by
      refine ⟨hU'o, fun z hz => ha.2.1 hz, fun p hp => ?_⟩
      obtain ⟨W, hWo, hpW, hWU, k, f, hf, hXW⟩ := ha.2.2 (p - z₀) hp
      refine ⟨(fun z => z - z₀) ⁻¹' W, hWo.preimage (continuous_id.sub continuous_const),
        hpW, fun z hz => hWU hz, k, fun i z => f i (z - z₀),
        fun i => (hf i).comp ((differentiable_id.sub (differentiable_const z₀)).differentiableOn)
          (fun _ hz => hz), ?_⟩
      ext z
      have hz := Set.ext_iff.mp hXW (z - z₀)
      simpa [X', Set.mem_preimage] using hz
    refine ⟨U', X', by simpa [U'] using h0U, hha', ?_⟩
    rw [← addBase_subBase V, ← heq, addBase_ofSet]
    rfl
  · rintro ⟨U, X, hzU, ha, rfl⟩
    let U' : Set (Cn n) := (fun w => z₀ + w) ⁻¹' U
    let X' : Set (Cn n) := (fun w => z₀ + w) ⁻¹' X
    have hU'o : IsOpen U' := ha.1.preimage (continuous_const.add continuous_id)
    have hha' : IsAnalyticSet U' X' := by
      refine ⟨hU'o, fun w hw => ha.2.1 hw, fun p hp => ?_⟩
      obtain ⟨W, hWo, hpW, hWU, k, f, hf, hXW⟩ := ha.2.2 (z₀ + p) hp
      refine ⟨(fun w => z₀ + w) ⁻¹' W, hWo.preimage (continuous_const.add continuous_id),
        hpW, fun w hw => hWU hw, k, fun i w => f i (z₀ + w),
        fun i => (hf i).comp (((differentiable_const z₀).add differentiable_id).differentiableOn)
          (fun _ hw => hw), ?_⟩
      ext w
      have hw := Set.ext_iff.mp hXW (z₀ + w)
      simpa [X', Set.mem_preimage] using hw
    exact ⟨U', X', by simpa [U'] using hzU, hha', rfl⟩

theorem hasDimNear_subBase_iff (d : ℕ) (V : SetGerm n z₀) :
    V.subBase.HasDimNear d ↔ V.HasDimNear d := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change (ofSet X : SetGerm n z₀).subBase.HasDimNear d ↔ (ofSet X : SetGerm n z₀).HasDimNear d
    rw [subBase_ofSet, hasDimNear_ofSet, hasDimNear_ofSet]
    constructor
    · intro h U hUo hzU
      have hU'o : IsOpen ((fun w => z₀ + w) ⁻¹' U) := hUo.preimage (continuous_const.add continuous_id)
      obtain ⟨p, ⟨hpX, hpU⟩, _, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ :=
        h ((fun w => z₀ + w) ⁻¹' U) hU'o (by simpa using hzU)
      refine ⟨z₀ + p, ⟨hpX, hpU⟩, hpX, (fun z => z - z₀) ⁻¹' W, O,
        fun u => z₀ + φ u, fun z => ψ (z - z₀),
        hWo.preimage (continuous_id.sub continuous_const), by simpa using hpW, hOo,
        ((differentiable_const z₀).add differentiable_id).differentiableOn.comp hφ (Set.mapsTo_univ _ _),
        hψ.comp ((differentiable_id.sub (differentiable_const z₀)).differentiableOn) (fun _ hz => hz),
        ?_, fun u hu => by simp [hleft u hu]⟩
      ext z
      constructor
      · rintro ⟨u, huO, rfl⟩
        have hφW : φ u ∈ {w | z₀ + w ∈ X} ∩ W := himg ▸ ⟨u, huO, rfl⟩
        exact ⟨hφW.1, by simpa using hφW.2⟩
      · rintro ⟨hzX, hzW⟩
        have hmem : z - z₀ ∈ φ '' O := himg.symm ▸ ⟨by simpa using hzX, hzW⟩
        obtain ⟨u, huO, hu⟩ := hmem
        exact ⟨u, huO, by dsimp only; rw [hu, add_sub_cancel]⟩
    · intro h U hUo h0U
      have hU'o : IsOpen ((fun z => z - z₀) ⁻¹' U) := hUo.preimage (continuous_id.sub continuous_const)
      obtain ⟨p, ⟨hpX, hpU⟩, _, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ :=
        h ((fun z => z - z₀) ⁻¹' U) hU'o (by simpa using h0U)
      refine ⟨p - z₀, ⟨by simpa using hpX, hpU⟩, by simpa using hpX, (fun w => z₀ + w) ⁻¹' W, O,
        fun u => φ u - z₀, fun w => ψ (z₀ + w),
        hWo.preimage (continuous_const.add continuous_id), by simpa using hpW, hOo,
        (differentiable_id.sub (differentiable_const z₀)).differentiableOn.comp hφ (Set.mapsTo_univ _ _),
        hψ.comp (((differentiable_const z₀).add differentiable_id).differentiableOn) (fun _ hw => hw),
        ?_, fun u hu => by simp [hleft u hu]⟩
      ext w
      constructor
      · rintro ⟨u, huO, rfl⟩
        have hφW : φ u ∈ X ∩ W := himg ▸ ⟨u, huO, rfl⟩
        exact ⟨by simpa using hφW.1, by simpa using hφW.2⟩
      · rintro ⟨hwX, hwW⟩
        have hmem : z₀ + w ∈ φ '' O := himg.symm ▸ ⟨hwX, hwW⟩
        obtain ⟨u, huO, hu⟩ := hmem
        exact ⟨u, huO, by dsimp only; rw [hu, add_sub_cancel_left]⟩

@[simp] theorem dimWithBot_subBase (V : SetGerm n z₀) :
    V.subBase.dimWithBot = V.dimWithBot := by
  simp [dimWithBot, hasDimNear_subBase_iff]

@[simp] theorem isVarietyGerm_subBase_iff {q : ℕ} (V : SetGerm n z₀) :
    V.subBase.IsVarietyGerm q ↔ V.IsVarietyGerm q := by
  simp [IsVarietyGerm, isAnalyticGerm_subBase_iff, dimWithBot_subBase]

/-! ### Submodule dimension and irreducibility as analytic germs -/

/-- Every complex linear subspace `S ≤ ℂⁿ` has `HasDimNear d` at `0` iff `d = dim_ℂ S`. -/
theorem hasDimNear_submodule_iff (S : Submodule ℂ (Cn n)) (d : ℕ) :
    (ofSet (S : Set (Cn n)) : SetGerm0 n).HasDimNear d ↔ d = Module.finrank ℂ S := by
  let k := Module.finrank ℂ S
  have hequiv : Cn k ≃ₗ[ℂ] S :=
    (LinearEquiv.ofFinrankEq S (Cn k) (by simp [Cn, k])).symm
  let eL : Cn k ≃L[ℂ] S := hequiv.toContinuousLinearEquiv
  let embL : Cn k →L[ℂ] Cn n := S.subtypeL.comp eL.toContinuousLinearMap
  have hemb_inj : Function.Injective embL.toLinearMap :=
    Subtype.val_injective.comp eL.injective
  obtain ⟨retrLin, hretr⟩ := LinearMap.exists_leftInverse_of_injective embL.toLinearMap
    (LinearMap.ker_eq_bot.mpr hemb_inj)
  let retrL : Cn n →L[ℂ] Cn k := retrLin.toContinuousLinearMap
  have hretr_apply : ∀ v : Cn k, retrL (embL v) = v := fun v =>
    LinearMap.congr_fun hretr v
  constructor
  · intro hd
    obtain ⟨p, ⟨hpS, _⟩, _, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ :=
      hd Set.univ isOpen_univ (Set.mem_univ 0)
    have hp_im : p ∈ φ '' O := by rw [himg]; exact ⟨hpS, hpW⟩
    obtain ⟨u₀, hu₀O, rfl⟩ := hp_im
    let v₀ : Cn k := eL.symm ⟨φ u₀, hpS⟩
    have hv₀ : embL v₀ = φ u₀ := by simp [embL, v₀]
    let V_k : Set (Cn k) := embL ⁻¹' W
    have hV_ko : IsOpen V_k := hWo.preimage embL.continuous
    have hv₀V : v₀ ∈ V_k := by simpa [V_k, hv₀] using hpW
    have hψ_emb_eq : ∀ v ∈ V_k, ψ (embL v) ∈ O ∧ φ (ψ (embL v)) = embL v := by
      intro v hv
      have hmem : embL v ∈ φ '' O := by rw [himg]; exact ⟨(eL v).2, hv⟩
      obtain ⟨u, huO, hu⟩ := hmem
      have hψu : ψ (embL v) = u := by rw [← hu, hleft u huO]
      exact ⟨hψu ▸ huO, hψu ▸ hu⟩
    have hcomp1 : ((ψ ∘ embL) ∘ (retrL ∘ φ)) =ᶠ[𝓝 u₀] id := by
      refine Filter.eventually_of_mem (hOo.mem_nhds hu₀O) fun u hu => ?_
      have hφ_im : φ u ∈ (S : Set (Cn n)) ∩ W := by rw [← himg]; exact ⟨u, hu, rfl⟩
      have hφS : φ u ∈ S := hφ_im.1
      have hemb_retr : embL (retrL (φ u)) = φ u := by
        let vu : Cn k := eL.symm ⟨φ u, hφS⟩
        have hvu : embL vu = φ u := by simp [embL, vu]
        rw [← hvu, hretr_apply]
      simpa [Function.comp, hemb_retr] using hleft u hu
    have hcomp2 : ((retrL ∘ φ) ∘ (ψ ∘ embL)) =ᶠ[𝓝 v₀] id := by
      refine Filter.eventually_of_mem (hV_ko.mem_nhds hv₀V) fun v hv => ?_
      simp only [Function.comp, (hψ_emb_eq v hv).2, hretr_apply, id]
    have hψv₀ : ψ (embL v₀) = u₀ := by rw [hv₀, hleft u₀ hu₀O]
    have h_rf_u₀ : (retrL ∘ φ) u₀ = v₀ := by
      dsimp [Function.comp]
      rw [← hv₀, hretr_apply]
    have hd_rf : DifferentiableAt ℂ (retrL ∘ φ) u₀ :=
      retrL.differentiableAt.comp u₀ (hφ.differentiableAt (hOo.mem_nhds hu₀O))
    have hd_pe : DifferentiableAt ℂ (ψ ∘ embL) v₀ :=
      (hψ.differentiableAt (hWo.mem_nhds (hv₀ ▸ hpW))).comp v₀ embL.differentiableAt
    have hf1 : (fderiv ℂ (ψ ∘ embL) v₀).comp (fderiv ℂ (retrL ∘ φ) u₀) =
        ContinuousLinearMap.id ℂ (Cn d) := by
      have hd_pe_at : HasFDerivAt (ψ ∘ embL) (fderiv ℂ (ψ ∘ embL) v₀) ((retrL ∘ φ) u₀) := by
        rw [h_rf_u₀]; exact hd_pe.hasFDerivAt
      have h1 := hd_pe_at.comp u₀ hd_rf.hasFDerivAt
      have h2 := (ContinuousLinearMap.id ℂ (Cn d)).hasFDerivAt (x := u₀)
      exact (hcomp1.hasFDerivAt_iff.mp h1).unique h2
    have hf2 : (fderiv ℂ (retrL ∘ φ) u₀).comp (fderiv ℂ (ψ ∘ embL) v₀) =
        ContinuousLinearMap.id ℂ (Cn k) := by
      have hd_rf_at : HasFDerivAt (retrL ∘ φ) (fderiv ℂ (retrL ∘ φ) u₀) ((ψ ∘ embL) v₀) := by
        dsimp [Function.comp]; rw [hψv₀]; exact hd_rf.hasFDerivAt
      have h1 := hd_rf_at.comp v₀ hd_pe.hasFDerivAt
      have h2 := (ContinuousLinearMap.id ℂ (Cn k)).hasFDerivAt (x := v₀)
      exact (hcomp2.hasFDerivAt_iff.mp h1).unique h2
    have hinj1 : Function.Injective (fderiv ℂ (retrL ∘ φ) u₀ : Cn d →ₗ[ℂ] Cn k) := by
      intro x y hxy
      have := congrArg (fderiv ℂ (ψ ∘ embL) v₀) hxy
      simpa [← ContinuousLinearMap.comp_apply, hf1] using this
    have hinj2 : Function.Injective (fderiv ℂ (ψ ∘ embL) v₀ : Cn k →ₗ[ℂ] Cn d) := by
      intro x y hxy
      have := congrArg (fderiv ℂ (retrL ∘ φ) u₀) hxy
      simpa [← ContinuousLinearMap.comp_apply, hf2] using this
    have hle1 := LinearMap.finrank_le_finrank_of_injective hinj1
    have hle2 := LinearMap.finrank_le_finrank_of_injective hinj2
    simp only [Cn, finrank_euclideanSpace, Fintype.card_fin] at hle1 hle2
    omega
  · rintro rfl
    intro U _ h0U
    refine ⟨0, ⟨S.zero_mem, h0U⟩, S.zero_mem, Set.univ, Set.univ, embL, retrL,
      isOpen_univ, Set.mem_univ 0, isOpen_univ, embL.differentiable.differentiableOn,
      retrL.differentiable.differentiableOn, ?_, fun u _ => hretr_apply u⟩
    ext z
    simp only [Set.image_univ, Set.inter_univ, SetLike.mem_coe]
    constructor
    · rintro ⟨u, rfl⟩
      exact (eL u).2
    · intro hz
      exact ⟨eL.symm ⟨z, hz⟩, by simp [embL]⟩

@[simp] theorem dimWithBot_submodule (S : Submodule ℂ (Cn n)) :
    (ofSet (S : Set (Cn n)) : SetGerm0 n).dimWithBot = (Module.finrank ℂ S : WithBot ℕ) := by
  have hset : {d : ℕ | (ofSet (S : Set (Cn n)) : SetGerm0 n).HasDimNear d} = {Module.finrank ℂ S} := by
    ext d; exact hasDimNear_submodule_iff S d
  unfold dimWithBot
  rw [hset]
  simp

/-- Every complex linear subspace `S ≤ ℂⁿ` defines an irreducible analytic germ at `0`. -/
theorem isIrreducibleAnalyticGerm_submodule (S : Submodule ℂ (Cn n)) :
    (ofSet (S : Set (Cn n)) : SetGerm0 n).IsIrreducibleAnalyticGerm := by
  refine ⟨isAnalyticGerm_submodule S, ?_, ?_⟩
  · intro hbot
    have hmem : (ofSet (S : Set (Cn n)) : SetGerm0 n).MemBase := S.zero_mem
    rw [hbot] at hmem
    exact hmem
  · intro V₁ V₂ hV₁ hV₂ hunion
    let k := Module.finrank ℂ S
    have hequiv : Cn k ≃ₗ[ℂ] S :=
      (LinearEquiv.ofFinrankEq S (Cn k) (by simp [Cn, k])).symm
    let eL : Cn k ≃L[ℂ] S := hequiv.toContinuousLinearEquiv
    let embL : Cn k →L[ℂ] Cn n := S.subtypeL.comp eL.toContinuousLinearMap
    obtain ⟨U₁, X₁, h0U₁, ha₁, rfl⟩ := hV₁
    obtain ⟨U₂, X₂, h0U₂, ha₂, rfl⟩ := hV₂
    obtain ⟨W₁, hW₁o, h0W₁, _, k₁, f₁, hf₁, hX₁W⟩ := ha₁.2.2 0 h0U₁
    obtain ⟨W₂, hW₂o, h0W₂, _, k₂, f₂, hf₂, hX₂W⟩ := ha₂.2.2 0 h0U₂
    rw [← ofSet_union, ofSet_eq_iff_nhd] at hunion
    obtain ⟨U₀, hU₀o, h0U₀, hU₀_eq⟩ := hunion
    let W_all : Set (Cn n) := W₁ ∩ W₂ ∩ U₀
    have hW_all_o : IsOpen W_all := (hW₁o.inter hW₂o).inter hU₀o
    have h0_all : (0 : Cn n) ∈ W_all := ⟨⟨h0W₁, h0W₂⟩, h0U₀⟩
    obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp (hW_all_o.preimage embL.continuous)
      0 (by simpa [embL] using h0_all)
    let B : Set (Cn k) := Metric.ball 0 r
    have hBo : IsOpen B := Metric.isOpen_ball
    have hBc : Convex ℝ B := convex_ball 0 r
    have h0B : (0 : Cn k) ∈ B := Metric.mem_ball_self hr_pos
    have hcov : ∀ u ∈ B, (∀ i₁, f₁ i₁ (embL u) = 0) ∨ (∀ i₂, f₂ i₂ (embL u) = 0) := by
      intro u hu
      have hembW : embL u ∈ W_all := hball_sub hu
      have hembS : embL u ∈ (S : Set (Cn n)) ∩ U₀ := ⟨(eL u).2, hembW.2⟩
      rw [hU₀_eq] at hembS
      rcases hembS.1 with h1 | h2
      · left
        have hm : embL u ∈ {z ∈ W₁ | ∀ i, f₁ i z = 0} := hX₁W ▸ ⟨h1, hembW.1.1⟩
        exact hm.2
      · right
        have hm : embL u ∈ {z ∈ W₂ | ∀ i, f₂ i z = 0} := hX₂W ▸ ⟨h2, hembW.1.2⟩
        exact hm.2
    by_cases hall₁ : ∀ u ∈ B, ∀ i₁, f₁ i₁ (embL u) = 0
    · left
      apply le_antisymm
      · rw [ofSet_le_iff]
        have hpre : IsOpen (eL '' B : Set S) := eL.toHomeomorph.isOpenMap B hBo
        obtain ⟨V_open, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hpre
        have h0V : (0 : Cn n) ∈ V_open := by
          have : (⟨0, S.zero_mem⟩ : S) ∈ (↑) ⁻¹' V_open := by
            rw [hV_eq]
            exact ⟨0, h0B, map_zero eL⟩
          exact this
        refine Filter.eventually_of_mem ((hV_open.inter hW₁o).mem_nhds ⟨h0V, h0W₁⟩) ?_
        rintro z ⟨hzV, hzW₁⟩ hzS
        have hz_im : (⟨z, hzS⟩ : S) ∈ eL '' B := by
          rw [← hV_eq]; exact hzV
        obtain ⟨u, huB, hu_eq⟩ := hz_im
        have hemb_z : embL u = z := by
          simpa [embL] using congrArg Subtype.val hu_eq
        have hm : z ∈ {w ∈ W₁ | ∀ i, f₁ i w = 0} :=
          ⟨hzW₁, fun i₁ => hemb_z ▸ hall₁ u huB i₁⟩
        exact (hX₁W.symm ▸ hm).1
      · have hle : (ofSet X₁ : SetGerm0 n) ≤ ofSet X₁ ⊔ ofSet X₂ := le_sup_left
        have heq_union : (ofSet (S : Set (Cn n)) : SetGerm0 n) = ofSet (X₁ ∪ X₂) :=
          ofSet_eq_iff_nhd.mpr ⟨U₀, hU₀o, h0U₀, hU₀_eq⟩
        rw [heq_union, ofSet_union]
        exact hle
    · right
      obtain ⟨u_star, hall₁'⟩ := Classical.not_forall.mp hall₁
      obtain ⟨hu_starB, hall₁''⟩ := Classical.not_imp.mp hall₁'
      obtain ⟨i₁, hfu_ne⟩ := Classical.not_forall.mp hall₁''
      have hcont : ContinuousAt (fun u => f₁ i₁ (embL u)) u_star :=
        (((hf₁ i₁).comp embL.differentiable.differentiableOn
          (fun u hu => (hball_sub hu).1.1)).continuousOn).continuousAt (hBo.mem_nhds hu_starB)
      have hne_nhd : ∀ᶠ u in 𝓝 u_star, f₁ i₁ (embL u) ≠ 0 := hcont.eventually_ne hfu_ne
      have hall₂_B : ∀ i₂, Set.EqOn (fun u => f₂ i₂ (embL u)) 0 B := by
        intro i₂
        have hf₂_diff : DifferentiableOn ℂ (fun u => f₂ i₂ (embL u)) B :=
          (hf₂ i₂).comp embL.differentiable.differentiableOn (fun u hu => (hball_sub hu).1.2)
        have hf₂_nhd : (fun u => f₂ i₂ (embL u)) =ᶠ[𝓝 u_star] 0 := by
          refine ((Filter.eventually_mem_set.mpr (hBo.mem_nhds hu_starB)).and hne_nhd).mono ?_
          intro u ⟨huB, hne1⟩
          rcases hcov u huB with h1 | h2
          · exact False.elim (hne1 (h1 i₁))
          · exact h2 i₂
        exact holo_eqOn_zero_of_convex hBo hBc hf₂_diff hu_starB hf₂_nhd
      apply le_antisymm
      · rw [ofSet_le_iff]
        have hpre : IsOpen (eL '' B : Set S) := eL.toHomeomorph.isOpenMap B hBo
        obtain ⟨V_open, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hpre
        have h0V : (0 : Cn n) ∈ V_open := by
          have : (⟨0, S.zero_mem⟩ : S) ∈ (↑) ⁻¹' V_open := by
            rw [hV_eq]
            exact ⟨0, h0B, map_zero eL⟩
          exact this
        refine Filter.eventually_of_mem ((hV_open.inter hW₂o).mem_nhds ⟨h0V, h0W₂⟩) ?_
        rintro z ⟨hzV, hzW₂⟩ hzS
        have hz_im : (⟨z, hzS⟩ : S) ∈ eL '' B := by
          rw [← hV_eq]; exact hzV
        obtain ⟨u, huB, hu_eq⟩ := hz_im
        have hemb_z : embL u = z := by
          simpa [embL] using congrArg Subtype.val hu_eq
        have hm : z ∈ {w ∈ W₂ | ∀ i, f₂ i w = 0} :=
          ⟨hzW₂, fun i₂ => hemb_z ▸ hall₂_B i₂ huB⟩
        exact (hX₂W.symm ▸ hm).1
      · have hle : (ofSet X₂ : SetGerm0 n) ≤ ofSet X₁ ⊔ ofSet X₂ := le_sup_right
        have heq_union : (ofSet (S : Set (Cn n)) : SetGerm0 n) = ofSet (X₁ ∪ X₂) :=
          ofSet_eq_iff_nhd.mpr ⟨U₀, hU₀o, h0U₀, hU₀_eq⟩
        rw [heq_union, ofSet_union]
        exact hle

theorem isVarietyGerm_gr {q n : ℕ} (S : Gr q n) :
    (ofSet (S : Set (Cn n)) : SetGerm0 n).IsVarietyGerm q := by
  refine ⟨isAnalyticGerm_submodule S.subspace, ?_⟩
  change (ofSet (S.subspace : Set (Cn n)) : SetGerm0 n).dimWithBot = (q : WithBot ℕ)
  rw [dimWithBot_submodule, S.finrank_eq]

theorem purePart_gr {q n : ℕ} (S : Gr q n) :
    (ofSet (S : Set (Cn n)) : SetGerm0 n).purePart q = ofSet (S : Set (Cn n)) :=
  purePart_of_irreducible (isIrreducibleAnalyticGerm_submodule S.subspace) (isVarietyGerm_gr S).2

theorem lowerPart_gr {q n : ℕ} (S : Gr q n) :
    (ofSet (S : Set (Cn n)) : SetGerm0 n).lowerPart q = ⊥ :=
  lowerPart_of_irreducible (isIrreducibleAnalyticGerm_submodule S.subspace) (isVarietyGerm_gr S).2

/-- Any `n`-dimensional variety germ at `0 ∈ ℂⁿ` equals `(ℂⁿ, 0)` (`⊤`, proving leaf clause
`found:analytic-germs` (d) unconditionally). -/
theorem isVarietyGerm_self_iff_eq_top (V : SetGerm0 n) :
    V.IsVarietyGerm n ↔ V = ⊤ := by
  constructor
  · rintro ⟨⟨U, X, h0U, ha, rfl⟩, hdim⟩
    have hhas : (ofSet X : SetGerm0 n).HasDimNear n := by
      by_contra hnot
      cases n with
      | zero =>
        have hemp : ((fun d : ℕ => (d : WithBot ℕ)) ''
            {d : ℕ | (ofSet X : SetGerm0 0).HasDimNear d}) = ∅ := by
          ext x
          simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro d hd _
          have hd' : (ofSet X : SetGerm0 0).HasDimNear d := hd
          have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd'.le_ambient
          exact hnot (hd0 ▸ hd')
        have hbot_eq : (ofSet X : SetGerm0 0).dimWithBot = ⊥ := by
          unfold dimWithBot; rw [hemp]; simp
        rw [hdim] at hbot_eq
        exact WithBot.coe_ne_bot hbot_eq
      | succ k =>
        have hle : (ofSet X : SetGerm0 (k + 1)).dimWithBot ≤ (k : WithBot ℕ) := by
          unfold dimWithBot
          refine csSup_le' ?_
          rintro _ ⟨d, hd, rfl⟩
          have hd' : (ofSet X : SetGerm0 (k + 1)).HasDimNear d := hd
          have hd_le : d ≤ k + 1 := hd'.le_ambient
          have hd_ne : d ≠ k + 1 := fun heq => hnot (heq ▸ hd')
          have hdk : d ≤ k := Nat.lt_succ_iff.mp (lt_of_le_of_ne hd_le hd_ne)
          exact WithBot.coe_le_coe.mpr hdk
        rw [hdim] at hle
        have hk : k + 1 ≤ k := WithBot.coe_le_coe.mp hle
        omega
    obtain ⟨r, hr_pos, hballU⟩ := Metric.isOpen_iff.mp ha.1 0 h0U
    let B : Set (Cn n) := Metric.ball 0 r
    have hBo : IsOpen B := Metric.isOpen_ball
    obtain ⟨p, ⟨hpX, hpB⟩, _, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ :=
      hhas B hBo (Metric.mem_ball_self hr_pos)
    have hp_im : p ∈ φ '' O := by rw [himg]; exact ⟨hpX, hpW⟩
    obtain ⟨u₀, hu₀O, rfl⟩ := hp_im
    have hφ_at : DifferentiableAt ℂ φ u₀ := hφ.differentiableAt (hOo.mem_nhds hu₀O)
    have hψ_at : DifferentiableAt ℂ ψ (φ u₀) := hψ.differentiableAt (hWo.mem_nhds hpW)
    have hcomp_eq : (ψ ∘ φ) =ᶠ[𝓝 u₀] id :=
      Filter.eventually_of_mem (hOo.mem_nhds hu₀O) fun u hu => hleft u hu
    have hfderiv_comp : (fderiv ℂ ψ (φ u₀)).comp (fderiv ℂ φ u₀) = ContinuousLinearMap.id ℂ (Cn n) := by
      have h1 := hψ_at.hasFDerivAt.comp u₀ hφ_at.hasFDerivAt
      have h2 := (ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt (x := u₀)
      exact (hcomp_eq.hasFDerivAt_iff.mp h1).unique h2
    have hinj : Function.Injective (fderiv ℂ φ u₀ : Cn n →ₗ[ℂ] Cn n) := by
      intro v₁ v₂ hv
      have := congrArg (fderiv ℂ ψ (φ u₀)) hv
      simpa [← ContinuousLinearMap.comp_apply, hfderiv_comp] using this
    have hbij : Function.Bijective (fderiv ℂ φ u₀ : Cn n →ₗ[ℂ] Cn n) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eDeriv : Cn n ≃L[ℂ] Cn n :=
      (LinearEquiv.ofBijective (fderiv ℂ φ u₀ : Cn n →ₗ[ℂ] Cn n) hbij).toContinuousLinearEquiv
    have hφ_cd : ContDiffAt ℂ ∞ φ u₀ :=
      (hφ.contDiffOn_complex hOo le_rfl).contDiffAt (hOo.mem_nhds hu₀O)
    have hφ_strict : HasStrictFDerivAt φ (eDeriv : Cn n →L[ℂ] Cn n) u₀ := by
      have hs := hφ_cd.hasStrictFDerivAt (by simp)
      have heq : (eDeriv : Cn n →L[ℂ] Cn n) = fderiv ℂ φ u₀ := by
        ext v; rfl
      rwa [heq]
    have himg_nhds : φ '' O ∈ 𝓝 (φ u₀) :=
      hφ_strict.map_nhds_eq_of_equiv.symm ▸ Filter.image_mem_map (hOo.mem_nhds hu₀O)
    have hp_int : φ u₀ ∈ interior X :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset himg_nhds
        (himg.symm ▸ Set.inter_subset_left))
    have hclopen : B ⊆ interior X := by
      have hB_pre : IsPreconnected B := (convex_ball 0 r).isPreconnected
      have h_rel_closed : B ∩ closure (interior X) ⊆ interior X := by
        rintro z ⟨hzB, hzcl⟩
        obtain ⟨W_z, hW_zo, hzW, _, k, f, hf, hXWz⟩ := ha.2.2 z (hballU hzB)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
          Metric.isOpen_iff.mp (hBo.inter hW_zo) z ⟨hzB, hzW⟩
        let Bz : Set (Cn n) := Metric.ball z δ
        have hBzo : IsOpen Bz := Metric.isOpen_ball
        have hBzc : Convex ℝ Bz := convex_ball z δ
        obtain ⟨z₁, hz₁Bz, hz₁int⟩ :=
          mem_closure_iff.mp hzcl Bz hBzo (Metric.mem_ball_self hδ_pos)
        have hall_zero : ∀ i, Set.EqOn (f i) 0 Bz := by
          intro i
          have hfi_diff : DifferentiableOn ℂ (f i) Bz :=
            (hf i).mono fun w hw => (hδ_sub hw).2
          have hfi_nhd : f i =ᶠ[𝓝 z₁] 0 := by
            have hX_nhd : X ∈ 𝓝 z₁ := mem_interior_iff_mem_nhds.mp hz₁int
            have hW_nhd : W_z ∈ 𝓝 z₁ := hW_zo.mem_nhds (hδ_sub hz₁Bz).2
            refine Filter.eventually_of_mem (Filter.inter_mem hX_nhd hW_nhd) fun w ⟨hwX, hwW⟩ => ?_
            have hm : w ∈ {y ∈ W_z | ∀ j, f j y = 0} := hXWz ▸ ⟨hwX, hwW⟩
            exact hm.2 i
          exact holo_eqOn_zero_of_convex hBzo hBzc hfi_diff hz₁Bz hfi_nhd
        have hBz_sub_X : Bz ⊆ X := by
          intro w hw
          have hm : w ∈ {y ∈ W_z | ∀ j, f j y = 0} :=
            ⟨(hδ_sub hw).2, fun i => hall_zero i hw⟩
          exact (hXWz.symm ▸ hm).1
        exact mem_interior.mpr ⟨Bz, hBz_sub_X, hBzo, Metric.mem_ball_self hδ_pos⟩
      exact hB_pre.subset_of_closure_inter_subset isOpen_interior
        ⟨φ u₀, hpB, hp_int⟩ fun z ⟨hzcl, hzB⟩ => h_rel_closed ⟨hzB, hzcl⟩
    change (ofSet X : SetGerm0 n) = ofSet Set.univ
    rw [ofSet_eq_iff]
    refine Filter.eventually_of_mem
      (isOpen_interior.mem_nhds (hclopen (Metric.mem_ball_self hr_pos))) ?_
    intro z hz
    exact propext ⟨fun _ => trivial, fun _ => interior_subset hz⟩
  · rintro rfl
    have hgr := isVarietyGerm_gr (Gr.top n)
    have htop_eq : (ofSet (Gr.top n : Set (Cn n)) : SetGerm0 n) = ⊤ := rfl
    rwa [htop_eq] at hgr

end SetGerm

/-! ### Local `ℂ`-algebra `HoloGerm n` (`O_n`) and its maximal ideal `maxIdeal n` (`m`) -/

/-- Subring of `Filter.Germ (𝓝 (0 : ℂⁿ)) ℂ` consisting of germs of functions holomorphic on an
open neighbourhood of `0 ∈ ℂⁿ` (`O_n` in convention `c87:conv:W6-setting`). -/
noncomputable def holoGermSubring (n : ℕ) : Subring (Filter.Germ (𝓝 (0 : Cn n)) ℂ) where
  carrier := {φ | ∃ (U : Set (Cn n)) (f : Cn n → ℂ),
    IsOpen U ∧ (0 : Cn n) ∈ U ∧ DifferentiableOn ℂ f U ∧ (↑f : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = φ}
  mul_mem' := by
    rintro _ _ ⟨U₁, f₁, hU₁, h0₁, hf₁, rfl⟩ ⟨U₂, f₂, hU₂, h0₂, hf₂, rfl⟩
    exact ⟨U₁ ∩ U₂, f₁ * f₂, hU₁.inter hU₂, ⟨h0₁, h0₂⟩,
      (hf₁.mono Set.inter_subset_left).mul (hf₂.mono Set.inter_subset_right), rfl⟩
  one_mem' := ⟨Set.univ, 1, isOpen_univ, Set.mem_univ _, differentiableOn_const 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨U₁, f₁, hU₁, h0₁, hf₁, rfl⟩ ⟨U₂, f₂, hU₂, h0₂, hf₂, rfl⟩
    exact ⟨U₁ ∩ U₂, f₁ + f₂, hU₁.inter hU₂, ⟨h0₁, h0₂⟩,
      (hf₁.mono Set.inter_subset_left).add (hf₂.mono Set.inter_subset_right), rfl⟩
  zero_mem' := ⟨Set.univ, 0, isOpen_univ, Set.mem_univ _, differentiableOn_const 0, rfl⟩
  neg_mem' := by
    rintro _ ⟨U, f, hU, h0, hf, rfl⟩
    exact ⟨U, -f, hU, h0, hf.neg, rfl⟩

/-- The ring `O_n` of germs of holomorphic functions at `0 ∈ ℂⁿ` (`c87:conv:W6-setting`). -/
noncomputable abbrev HoloGerm (n : ℕ) : Type := holoGermSubring n

namespace HoloGerm

variable {n : ℕ}

/-- Constant germ `c ∈ O_n` as a ring homomorphism `ℂ →+* O_n`. -/
noncomputable def constRingHom (n : ℕ) : ℂ →+* HoloGerm n where
  toFun c := ⟨↑(fun _ : Cn n => c), Set.univ, fun _ => c, isOpen_univ, Set.mem_univ 0,
    differentiableOn_const c, rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable instance : Algebra ℂ (HoloGerm n) := RingHom.toAlgebra (constRingHom n)

/-- Construct `g ∈ O_n` from a function `f` holomorphic on an open neighbourhood `U` of `0`. -/
noncomputable def ofHoloOn {U : Set (Cn n)} (f : Cn n → ℂ) (hU : IsOpen U) (h0 : (0 : Cn n) ∈ U)
    (hf : DifferentiableOn ℂ f U) : HoloGerm n :=
  ⟨(↑f : Filter.Germ (𝓝 (0 : Cn n)) ℂ), U, f, hU, h0, hf, rfl⟩

/-- Construct `g ∈ O_n` from a `ℂ`-linear form `ℓ : ℂⁿ →ₗ[ℂ] ℂ`. -/
noncomputable def ofLinear (ℓ : Cn n →ₗ[ℂ] ℂ) : HoloGerm n :=
  ofHoloOn (fun z => ℓ z) isOpen_univ (Set.mem_univ 0)
    ℓ.toContinuousLinearMap.differentiable.differentiableOn

/-- Evaluation `g(0) ∈ ℂ` at `0 ∈ ℂⁿ` as a `ℂ`-algebra homomorphism `O_n →ₐ[ℂ] ℂ`. -/
noncomputable def eval0AlgHom (n : ℕ) : HoloGerm n →ₐ[ℂ] ℂ where
  toFun g := g.1.value
  map_one' := rfl
  map_mul' g₁ g₂ := Filter.Germ.valueRingHom.map_mul g₁.1 g₂.1
  map_zero' := rfl
  map_add' g₁ g₂ := Filter.Germ.valueRingHom.map_add g₁.1 g₂.1
  commutes' _ := rfl

/-- Value `g(0)` of a holomorphic germ `g ∈ O_n`. -/
noncomputable def eval0 (g : HoloGerm n) : ℂ := eval0AlgHom n g

@[simp] theorem eval0_ofHoloOn {U : Set (Cn n)} (f : Cn n → ℂ) (hU : IsOpen U)
    (h0 : (0 : Cn n) ∈ U) (hf : DifferentiableOn ℂ f U) :
    (ofHoloOn f hU h0 hf).eval0 = f 0 := rfl

theorem eval0AlgHom_surjective (n : ℕ) : Function.Surjective (eval0AlgHom n) :=
  fun c => ⟨algebraMap ℂ (HoloGerm n) c, rfl⟩

/-- Chosen open neighbourhood of `0` on which `g.repFn` is holomorphic. -/
noncomputable def repDom (g : HoloGerm n) : Set (Cn n) :=
  Classical.choose g.2

/-- Chosen holomorphic representative function `ℂⁿ → ℂ` of `g ∈ O_n`. -/
noncomputable def repFn (g : HoloGerm n) : Cn n → ℂ :=
  Classical.choose (Classical.choose_spec g.2)

theorem isOpen_repDom (g : HoloGerm n) : IsOpen g.repDom :=
  (Classical.choose_spec (Classical.choose_spec g.2)).1

theorem zero_mem_repDom (g : HoloGerm n) : (0 : Cn n) ∈ g.repDom :=
  (Classical.choose_spec (Classical.choose_spec g.2)).2.1

theorem differentiableOn_repFn (g : HoloGerm n) : DifferentiableOn ℂ g.repFn g.repDom :=
  (Classical.choose_spec (Classical.choose_spec g.2)).2.2.1

theorem coe_repFn (g : HoloGerm n) :
    (↑g.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = g.1 :=
  (Classical.choose_spec (Classical.choose_spec g.2)).2.2.2

theorem repFn_eventuallyEq_ofHoloOn {U : Set (Cn n)} (f : Cn n → ℂ) (hU : IsOpen U)
    (h0 : (0 : Cn n) ∈ U) (hf : DifferentiableOn ℂ f U) :
    (ofHoloOn f hU h0 hf).repFn =ᶠ[𝓝 (0 : Cn n)] f :=
  Filter.Germ.coe_eq.mp (coe_repFn (ofHoloOn f hU h0 hf))

theorem smoothNear_repFn (g : HoloGerm n) : SmoothNear g.repFn 0 :=
  ⟨g.repDom, g.isOpen_repDom, g.zero_mem_repDom,
    g.differentiableOn_repFn.contDiffOn_real g.isOpen_repDom le_rfl⟩

/-- Zero locus germ `{f = 0}` at `0 ∈ ℂⁿ` of `g ∈ O_n`. -/
noncomputable def zeroGerm (g : HoloGerm n) : SetGerm0 n :=
  SetGerm.ofSet {z : Cn n | g.repFn z = 0}

end HoloGerm

/-- The maximal ideal `m = {f ∈ O_n : f(0) = 0}` of `O_n` (`c87:conv:W6-setting`). -/
noncomputable def maxIdeal (n : ℕ) : Ideal (HoloGerm n) :=
  RingHom.ker (HoloGerm.eval0AlgHom n).toRingHom

@[simp] theorem mem_maxIdeal_iff {n : ℕ} (g : HoloGerm n) :
    g ∈ maxIdeal n ↔ g.eval0 = 0 := Iff.rfl

/-! ### Standing boundary setting `Catlin.C87.W6.setting` -/

/-- Shifted function `r₀(z) := r(z₀ + z)` centering a defining function at `0`. -/
def shiftedDefining {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) : Cn n → ℝ :=
  fun z => r (z₀ + z)

@[simp] theorem shiftedDefining_apply {n : ℕ} (r : Cn n → ℝ) (z₀ z : Cn n) :
    shiftedDefining r z₀ z = r (z₀ + z) := rfl

@[simp] theorem shiftedDefining_zero_base {n : ℕ} (r : Cn n → ℝ) :
    shiftedDefining r 0 = r := by
  funext z; simp [shiftedDefining]

/-- `bΩ` is Levi pseudoconvex near `z₀` (for the local defining function `r`): `LeviPscOn r U`
holds on some open neighbourhood `U` of `z₀` (`c87:conv:W6-setting`). -/
def IsLeviPseudoconvexNear {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) : Prop :=
  ∃ U : Set (Cn n), IsOpen U ∧ z₀ ∈ U ∧ LeviPscOn r U

/-- [c87:conv:W6-setting] Standing local boundary and dimension setting of Chapter W6:
`1 ≤ q ≤ n`, `z₀ ∈ U₀ ∩ bΩ`, and `r` is a smooth local defining function of `Ω` on the open
neighbourhood `U₀` of `z₀` (`Ω ∩ U₀ = {z ∈ U₀ : r z < 0}`, `dr ≠ 0` on `U₀`). -/
structure setting (n q : ℕ) (Ω U₀ : Set (Cn n)) (z₀ : Cn n) (r : Cn n → ℝ) : Prop where
  /-- `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- `q ≤ n` (with `hq_pos`, this implies `1 ≤ n`). -/
  hq_le : q ≤ n
  /-- `z₀ ∈ U₀`. -/
  mem_nhd : z₀ ∈ U₀
  /-- `z₀ ∈ bΩ`. -/
  mem_frontier : z₀ ∈ frontier Ω
  /-- `r` is a smooth local defining function of `Ω` on `U₀`. -/
  isDefiningOn : IsDefiningOn Ω U₀ r

namespace setting

variable {n q : ℕ} {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}

theorem one_le_n (h : setting n q Ω U₀ z₀ r) : 1 ≤ n :=
  le_trans h.hq_pos h.hq_le

theorem smoothNear_r (h : setting n q Ω U₀ z₀ r) : SmoothNear r z₀ :=
  ⟨U₀, h.isDefiningOn.isOpen, h.mem_nhd, h.isDefiningOn.smooth⟩

theorem r_eq_zero (h : setting n q Ω U₀ z₀ r) : r z₀ = 0 := by
  by_contra hne
  rcases lt_trichotomy (r z₀) 0 with hlt | heq | hgt
  · have hopen : IsOpen {z ∈ U₀ | r z < 0} :=
      h.isDefiningOn.smooth.continuousOn.isOpen_inter_preimage h.isDefiningOn.isOpen isOpen_Iio
    have hsub : {z ∈ U₀ | r z < 0} ⊆ Ω := fun z ⟨hzU, hrz⟩ => (h.isDefiningOn.mem_iff z hzU).mpr hrz
    have hint : z₀ ∈ interior Ω :=
      mem_interior.mpr ⟨{z ∈ U₀ | r z < 0}, hsub, hopen, ⟨h.mem_nhd, hlt⟩⟩
    exact h.mem_frontier.2 hint
  · exact hne heq
  · have hopen : IsOpen {z ∈ U₀ | 0 < r z} :=
      h.isDefiningOn.smooth.continuousOn.isOpen_inter_preimage h.isDefiningOn.isOpen isOpen_Ioi
    have hdisj : Disjoint {z ∈ U₀ | 0 < r z} Ω := by
      rw [Set.disjoint_left]
      intro z ⟨hzU, hpos⟩ hzΩ
      have hlt := (h.isDefiningOn.mem_iff z hzU).mp hzΩ
      linarith
    have hnotcl : z₀ ∉ closure Ω := by
      intro hcl
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hcl {z ∈ U₀ | 0 < r z} hopen ⟨h.mem_nhd, hgt⟩
      exact Set.disjoint_left.mp hdisj hw1 hw2
    exact hnotcl h.mem_frontier.1

end setting

end Catlin.C87.W6
