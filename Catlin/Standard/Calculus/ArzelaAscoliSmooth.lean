import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Wirtinger
import Catlin.Standard.Calculus.Taylor

/-!
# Smooth Arzelà–Ascoli theorem (`C^∞_loc` diagonal compactness)

General `C^∞_loc` sequential compactness (Montel property of `C^∞(U)`) on open subsets `U` of
finite-dimensional real normed spaces `E` with values in finite-dimensional real normed spaces `F`,
together with multi-index partial-derivative (`realPartDeriv` on `ℝ^N`), Wirtinger (`wirt` on `ℂ^n`),
real coordinate (`cnRealPartDeriv` on `ℂ^n`), and simultaneous finite-family specializations
supporting `Catlin.Cited.arzelaAscoliSmooth` and downstream `Catlin.C87.W7b.prop72Class`.

## Main results

* `exists_subseq_contDiffOn_iteratedFDeriv`: general `iteratedFDeriv` form on open `U ⊆ E` with
  values in `F` (`[FiniteDimensional ℝ E]`, `[FiniteDimensional ℝ F]`).
* `exists_subseq_contDiffOn_iteratedFDeriv_family`: simultaneous finite-family (`[Fintype ι]`)
  `iteratedFDeriv` form.
* `exists_subseq_contDiffOn_iteratedFDeriv_real_cplx_family`: simultaneous finite families of real-
  and complex-valued functions.
* `exists_subseq_contDiffOn_realPartDeriv`, `exists_subseq_contDiffOn_realPartDeriv_family`:
  multi-index partial-derivative (`realPartDeriv`) versions on `EuclideanSpace ℝ (Fin N)`.
* `exists_subseq_contDiffOn_wirt`, `exists_subseq_contDiffOn_wirt_family`,
  `exists_subseq_contDiffOn_wirt_real_cplx_family`: Wirtinger (`wirt`) versions on `Cn n`.
* `exists_subseq_contDiffOn_cnRealPartDeriv`: `cnRealPartDeriv` version on `Cn n`.
-/

set_option autoImplicit false

open scoped ContDiff Topology ComplexConjugate
open Filter Catlin

namespace Catlin.Standard.Calculus.ArzelaAscoliSmooth

/-! ### 1. Finite-dimensionality of multilinear maps, compact Arzelà–Ascoli, ball exhaustion, and diagonalization -/

section Infrastructure

/-- Every space of continuous `m`-multilinear maps between finite-dimensional real normed spaces is
finite-dimensional over `ℝ` (hence proper). -/
lemma finiteDimensional_continuousMultilinearMap
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∀ m : ℕ, FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
  | 0 => (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | m + 1 => by
    have := finiteDimensional_continuousMultilinearMap E F m
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm.toLinearEquiv.finiteDimensional

/-- Uniform convergence on a finite union of sets from uniform convergence on each piece. -/
theorem tendstoUniformlyOn_biUnion {α β ι γ : Type*} [UniformSpace β]
    {F : α → γ → β} {f : γ → β} {p : Filter α} {s : Finset ι} {S : ι → Set γ}
    (hs : ∀ i ∈ s, TendstoUniformlyOn F f p (S i)) :
    TendstoUniformlyOn F f p (⋃ i ∈ s, S i) := by
  rw [tendstoUniformlyOn_iff_tendstoUniformlyOnFilter]
  intro U hU
  have hmem : ∀ i : s, ∀ᶠ n in p, ∀ x ∈ S i.1, (f x, F n x) ∈ U := fun i =>
    Filter.eventually_prod_principal_iff.mp
      ((tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mp (hs i.1 i.2)) U hU)
  rw [Filter.eventually_prod_principal_iff]
  refine (Filter.eventually_all.mpr hmem).mono fun n hn x hx => ?_
  simp only [Set.mem_iUnion, exists_prop] at hx
  rcases hx with ⟨i, hi, hxi⟩
  exact hn ⟨i, hi⟩ x hxi

/-- Compact Arzelà–Ascoli subsequence extraction for a uniformly bounded, uniformly Lipschitz
sequence of maps on a compact subset `K ⊆ E` into a finite-dimensional normed space `G`. -/
theorem exists_tendstoUniformlyOn_of_lipschitz
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {K : Set E} (hK : IsCompact K) {g : ℕ → E → G}
    {C L : ℝ} (hC : ∀ k : ℕ, ∀ x ∈ K, ‖g k x‖ ≤ C)
    (hL : ∀ k : ℕ, ∀ x ∈ K, ∀ y ∈ K, ‖g k x - g k y‖ ≤ L * ‖x - y‖) :
    ∃ (h : E → G) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn h K ∧ TendstoUniformlyOn (fun j => g (φ j)) h Filter.atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : ProperSpace G := FiniteDimensional.proper ℝ G
  let toCont : ∀ k : ℕ, C(K, G) := fun k =>
    ⟨fun x => g k x.1, continuous_iff_continuousAt.mpr fun x => by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let L' := max L 1
      have hL' : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
      refine ⟨ε / L', div_pos hε hL', fun {y} hy => ?_⟩
      rw [dist_eq_norm]
      calc ‖g k y.1 - g k x.1‖
          ≤ L * ‖y.1 - x.1‖ := hL k y.1 y.2 x.1 x.2
        _ ≤ L' * ‖y.1 - x.1‖ := mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _)
        _ < L' * (ε / L') := by
            refine mul_lt_mul_of_pos_left ?_ hL'
            simpa [Subtype.dist_eq, dist_eq_norm] using hy
        _ = ε := mul_div_cancel₀ ε hL'.ne'⟩
  let bcf : ℕ → BoundedContinuousFunction K G :=
    fun k => BoundedContinuousFunction.mkOfCompact (toCont k)
  let A : Set (BoundedContinuousFunction K G) := Set.range bcf
  have hcomp_closure : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : G) C)
      (isCompact_closedBall 0 C) A ?_ ?_
    · rintro f x ⟨k, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact hC k x.1 x.2
    · refine Metric.equicontinuous_of_continuity_modulus (fun t => max L 0 * t) ?_ _ ?_
      · have hlim : Filter.Tendsto (fun t : ℝ => max L 0 * t) (𝓝 0) (𝓝 (max L 0 * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        simpa using hlim
      · rintro x y ⟨F, k, rfl⟩
        show dist (g k x.1) (g k y.1) ≤ max L 0 * dist x y
        rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
        exact (hL k x.1 x.2 y.1 y.2).trans
          (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  obtain ⟨F₀, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_closure.tendsto_subseq (fun k => subset_closure ⟨k, rfl⟩)
  classical
  let h : E → G := fun x => if hx : x ∈ K then F₀ ⟨x, hx⟩ else 0
  refine ⟨h, φ, hφ_mono, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hrest : K.domRestrict h = F₀ := by
      ext x
      simp [h]
    rw [hrest]
    exact F₀.continuous
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_lim
    obtain ⟨N, hN⟩ := hφ_lim ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun j hj x hx => ?_⟩
    have hdist : dist (bcf (φ j)) F₀ < ε := hN j hj
    have hcoe : dist (bcf (φ j) ⟨x, hx⟩) (F₀ ⟨x, hx⟩) ≤ dist (bcf (φ j)) F₀ :=
      BoundedContinuousFunction.dist_coe_le_dist (f := bcf (φ j)) (g := F₀) ⟨x, hx⟩
    have hval : dist (h x) (g (φ j) x) = dist (bcf (φ j) ⟨x, hx⟩) (F₀ ⟨x, hx⟩) := by
      rw [dist_comm]
      simp [h, hx, bcf, toCont]
    rw [hval]
    exact lt_of_le_of_lt hcoe hdist

/-- Countable covering of any nonempty open subset `U ⊆ E` (`[FiniteDimensional ℝ E]`) by
open balls whose closures lie inside `U`. -/
theorem exists_closedBall_covering {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ (c : ℕ → E) (r : ℕ → ℝ),
      (∀ m : ℕ, 0 < r m) ∧
      (∀ m : ℕ, Metric.closedBall (c m) (r m) ⊆ U) ∧
      (U ⊆ ⋃ m : ℕ, Metric.ball (c m) (r m)) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hD_count.to_subtype
  let S : Set (D × ℚ) := {p | 0 < (p.2 : ℝ) ∧ Metric.closedBall p.1.1 (p.2 : ℝ) ⊆ U}
  have h_cover_pt : ∀ x ∈ U, ∃ p ∈ S, x ∈ Metric.ball p.1.1 (p.2 : ℝ) := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨c, hcx, hcD⟩ := Metric.dense_iff.mp hD_dense x (ε / 3) (by positivity)
    rw [Metric.mem_ball] at hcx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε / 3 < ε / 2 by linarith)
    refine ⟨(⟨c, hcD⟩, q), ⟨by linarith, ?_⟩, ?_⟩
    · intro y hy
      apply hball
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hy
      calc dist y x ≤ dist y c + dist c x := dist_triangle y c x
        _ < (q : ℝ) + ε / 3 := by linarith
        _ < ε / 2 + ε / 3 := by linarith
        _ < ε := by linarith
    · change dist x c < (q : ℝ)
      rw [dist_comm]
      exact lt_trans hcx hq1
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨p₀, hp₀S, _⟩ := h_cover_pt x₀ hx₀
  have : Nonempty S := ⟨⟨p₀, hp₀S⟩⟩
  have : Countable S := inferInstance
  obtain ⟨f, hf_surj⟩ := exists_surjective_nat S
  refine ⟨fun m => (f m).1.1.1, fun m => ((f m).1.2 : ℝ),
    fun m => (f m).2.1, fun m => (f m).2.2, fun x hx => ?_⟩
  obtain ⟨p, hpS, hxp⟩ := h_cover_pt x hx
  obtain ⟨m, hm⟩ := hf_surj ⟨p, hpS⟩
  refine Set.mem_iUnion.mpr ⟨m, ?_⟩
  have hm' : (f m).1 = p := congrArg Subtype.val hm
  simpa [hm'] using hxp

private noncomputable def diagSeq (P : ℕ → (ℕ → ℕ) → Prop)
    (h_step : ∀ n (φ : ℕ → ℕ), StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P n (φ ∘ σ)) :
    ℕ → {φ : ℕ → ℕ // StrictMono φ}
  | 0 => ⟨id, strictMono_id⟩
  | n + 1 =>
    let prev := diagSeq P h_step n
    let σ := Classical.choose (h_step n prev.1 prev.2)
    let hσ := Classical.choose_spec (h_step n prev.1 prev.2)
    ⟨prev.1 ∘ σ, prev.2.comp hσ.1⟩

private noncomputable def diagRel (P : ℕ → (ℕ → ℕ) → Prop)
    (h_step : ∀ n (φ : ℕ → ℕ), StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P n (φ ∘ σ))
    (n : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | j + 1 =>
    let cur := diagSeq P h_step (n + 1 + j)
    let σ := Classical.choose (h_step (n + 1 + j) cur.1 cur.2)
    diagRel P h_step n j ∘ σ

private theorem diagRel_strictMono (P : ℕ → (ℕ → ℕ) → Prop)
    (h_step : ∀ n (φ : ℕ → ℕ), StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P n (φ ∘ σ))
    (n : ℕ) : ∀ j : ℕ, StrictMono (diagRel P h_step n j)
  | 0 => strictMono_id
  | j + 1 =>
    let cur := diagSeq P h_step (n + 1 + j)
    let hσ := Classical.choose_spec (h_step (n + 1 + j) cur.1 cur.2)
    (diagRel_strictMono P h_step n j).comp hσ.1

private theorem diagRel_eq (P : ℕ → (ℕ → ℕ) → Prop)
    (h_step : ∀ n (φ : ℕ → ℕ), StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P n (φ ∘ σ))
    (n : ℕ) :
    ∀ j : ℕ, (diagSeq P h_step (n + 1 + j)).1 = (diagSeq P h_step (n + 1)).1 ∘ diagRel P h_step n j
  | 0 => rfl
  | j + 1 => by
    change (diagSeq P h_step (n + 1 + j)).1 ∘ _ = _
    rw [diagRel_eq P h_step n j]
    rfl

/-- Diagonal subsequence extraction: given a subsequence-hereditary predicate `P n φ` for each
`n : ℕ` such that any strictly monotone `φ` admits a further strictly monotone `σ` satisfying
`P n (φ ∘ σ)`, there exists a single strictly monotone `Φ` whose tail `j ↦ Φ (n + 1 + j)` satisfies
`P n` for every `n : ℕ`. -/
theorem diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (h_sub : ∀ n (φ σ : ℕ → ℕ), StrictMono φ → StrictMono σ → P n φ → P n (φ ∘ σ))
    (h_step : ∀ n (φ : ℕ → ℕ), StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P n (φ ∘ σ)) :
    ∃ Φ : ℕ → ℕ, StrictMono Φ ∧ ∀ n : ℕ, P n (fun j => Φ (n + 1 + j)) := by
  let seq := diagSeq P h_step
  have hseq_P : ∀ n : ℕ, P n (seq (n + 1)).1 := fun n =>
    (Classical.choose_spec (h_step n (seq n).1 (seq n).2)).2
  let Φ : ℕ → ℕ := fun n => (seq n).1 n
  have hΦ_mono : StrictMono Φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    let σ := Classical.choose (h_step n (seq n).1 (seq n).2)
    have hσ : StrictMono σ := (Classical.choose_spec (h_step n (seq n).1 (seq n).2)).1
    have hlt : n < σ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (hσ.id_le (n + 1))
    exact (seq n).2 hlt
  refine ⟨Φ, hΦ_mono, fun n => ?_⟩
  let rel := diagRel P h_step n
  let μ : ℕ → ℕ := fun j => rel j (n + 1 + j)
  have hμ_mono : StrictMono μ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    let cur := seq (n + 1 + j)
    let σ := Classical.choose (h_step (n + 1 + j) cur.1 cur.2)
    have hσ : StrictMono σ := (Classical.choose_spec (h_step (n + 1 + j) cur.1 cur.2)).1
    have hlt : n + 1 + j < σ (n + 1 + j + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (hσ.id_le _)
    exact (diagRel_strictMono P h_step n j) hlt
  have hΦ_eq : (fun j => Φ (n + 1 + j)) = (seq (n + 1)).1 ∘ μ := by
    funext j
    show (diagSeq P h_step (n + 1 + j)).1 (n + 1 + j) = (diagSeq P h_step (n + 1)).1 (rel j (n + 1 + j))
    rw [diagRel_eq P h_step n j]
    rfl
  rw [hΦ_eq]
  exact h_sub n (seq (n + 1)).1 μ (seq (n + 1)).2 hμ_mono (hseq_P n)

private lemma finset_sup_bound {ι : Type*} (s : Finset ι) (C : ι → ℝ) {i : ι} (hi : i ∈ s) :
    C i ≤ ((s.sup fun a => Real.toNNReal (max (C a) 0) : NNReal) : ℝ) := by
  have h1 : Real.toNNReal (max (C i) 0) ≤ s.sup fun a => Real.toNNReal (max (C a) 0) :=
    Finset.le_sup (f := fun a => Real.toNNReal (max (C a) 0)) hi
  have h2 : (Real.toNNReal (max (C i) 0) : ℝ) ≤
      ((s.sup fun a => Real.toNNReal (max (C a) 0) : NNReal) : ℝ) := by exact_mod_cast h1
  rw [Real.coe_toNNReal _ (le_max_right _ _)] at h2
  exact (le_max_left (C i) 0).trans h2

end Infrastructure

/-! ### 2. General `iteratedFDeriv` smooth Arzelà–Ascoli theorem -/

section GeneralIteratedFDeriv

/-- Converting uniform convergence of `0`-th iterated derivatives to uniform convergence of values. -/
theorem tendstoUniformlyOn_of_tendstoUniformlyOn_iteratedFDeriv_zero
    {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : α → E → F} {g : E → F} {p : Filter α} {K : Set E}
    (h : TendstoUniformlyOn (fun j => iteratedFDeriv ℝ 0 (f j)) (iteratedFDeriv ℝ 0 g) p K) :
    TendstoUniformlyOn f g p K := by
  let curry0 := continuousMultilinearCurryFin0 ℝ E F
  have heq_f : (fun j => curry0 ∘ iteratedFDeriv ℝ 0 (f j)) = f := by
    ext j x
    rw [Function.comp_apply, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact curry0.apply_symm_apply (f j x)
  have heq_g : (curry0 ∘ iteratedFDeriv ℝ 0 g) = g := by
    ext x
    rw [Function.comp_apply, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact curry0.apply_symm_apply (g x)
  rw [← heq_f, ← heq_g]
  exact curry0.isometry.uniformContinuous.comp_tendstoUniformlyOn h

/-- General `iteratedFDeriv` form of smooth Arzelà–Ascoli (`C^∞_loc` compactness):
for any finite-dimensional real normed spaces `E` and `F`, any open `U ⊆ E`, and any sequence
`f : ℕ → E → F` of `C^∞(U; F)` functions whose iterated Fréchet derivatives of each order `m`
are uniformly bounded on every compact `K ⊆ U`, there exist `g ∈ C^∞(U; F)` and a strictly
increasing subsequence `φ : ℕ → ℕ` such that `iteratedFDeriv ℝ m (f (φ j)) → iteratedFDeriv ℝ m g`
uniformly on every compact `K ⊆ U`, for every `m : ℕ`. -/
theorem exists_subseq_contDiffOn_iteratedFDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → F}
    (hf : ∀ k : ℕ, ContDiffOn ℝ ∞ (f k) U)
    (hbound : ∀ K : Set E, IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ C) :
    ∃ (g : E → F) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiffOn ℝ ∞ g U ∧
      ∀ K : Set E, IsCompact K → K ⊆ U → ∀ m : ℕ,
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (f (φ j)))
          (iteratedFDeriv ℝ m g) Filter.atTop K := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · refine ⟨fun _ => 0, id, strictMono_id, contDiffOn_empty, fun K _ hK m => ?_⟩
    rw [Set.subset_empty_iff.mp hK]
    exact tendstoUniformlyOn_empty
  obtain ⟨c, r, hr, hBU, hU_cov⟩ := exists_closedBall_covering hU hUne
  let B : ℕ → Set E := fun m => Metric.closedBall (c m) (r m)
  have hB_comp : ∀ m, IsCompact (B m) := fun m => isCompact_closedBall (c m) (r m)
  have hB_conv : ∀ m, Convex ℝ (B m) := fun m => convex_closedBall (c m) (r m)
  let P : ℕ → (ℕ → ℕ) → Prop := fun idx φ =>
    let p := Nat.unpair idx
    ∃ h : E → ContinuousMultilinearMap ℝ (fun _ : Fin p.2 => E) F,
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ p.2 (f (φ j))) h Filter.atTop (B p.1)
  have h_sub : ∀ idx (φ σ : ℕ → ℕ), StrictMono φ → StrictMono σ → P idx φ → P idx (φ ∘ σ) := by
    intro idx φ σ _ hσ ⟨h, hlim⟩
    refine ⟨h, ?_⟩
    rw [tendstoUniformlyOn_iff_tendsto] at hlim ⊢
    exact hlim.comp (hσ.tendsto_atTop.prodMap tendsto_id)
  have h_step : ∀ idx (φ : ℕ → ℕ), StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P idx (φ ∘ σ) := by
    intro idx φ _
    set m := (Nat.unpair idx).1
    set k := (Nat.unpair idx).2
    obtain ⟨Ck, hCk⟩ := hbound (B m) (hB_comp m) (hBU m) k
    obtain ⟨Ck1, hCk1⟩ := hbound (B m) (hB_comp m) (hBU m) (k + 1)
    have hdiff : ∀ j : ℕ, ∀ x ∈ B m, DifferentiableAt ℝ (iteratedFDeriv ℝ k (f (φ j))) x := by
      intro j x hx
      have hcd : ContDiffAt ℝ ∞ (f (φ j)) x := (hf (φ j)).contDiffAt (hU.mem_nhds (hBU m hx))
      exact hcd.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    have hfderiv_bound : ∀ j : ℕ, ∀ x ∈ B m, ‖fderiv ℝ (iteratedFDeriv ℝ k (f (φ j))) x‖ ≤ Ck1 := by
      intro j x hx
      have hnorm : ‖fderiv ℝ (iteratedFDeriv ℝ k (f (φ j))) x‖ =
          ‖iteratedFDeriv ℝ (k + 1) (f (φ j)) x‖ := by
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
      rw [hnorm]
      exact hCk1 (φ j) x hx
    have hLip : ∀ j : ℕ, ∀ x ∈ B m, ∀ y ∈ B m,
        ‖iteratedFDeriv ℝ k (f (φ j)) x - iteratedFDeriv ℝ k (f (φ j)) y‖ ≤ Ck1 * ‖x - y‖ := by
      intro j x hx y hy
      exact (hB_conv m).norm_image_sub_le_of_norm_fderiv_le (hdiff j) (hfderiv_bound j) hy hx
    have := finiteDimensional_continuousMultilinearMap E F k
    obtain ⟨h, σ, hσ_mono, _, hσ_lim⟩ :=
      exists_tendstoUniformlyOn_of_lipschitz (hB_comp m) (fun j x hx => hCk (φ j) x hx) hLip
    exact ⟨σ, hσ_mono, h, hσ_lim⟩
  obtain ⟨Φ, hΦ_mono, hΦ_P⟩ := diagonal_subseq h_sub h_step
  have hΦ_unif_idx : ∀ idx : ℕ,
      ∃ h : E → ContinuousMultilinearMap ℝ (fun _ : Fin (Nat.unpair idx).2 => E) F,
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ (Nat.unpair idx).2 (f (Φ j))) h
          Filter.atTop (B (Nat.unpair idx).1) := by
    intro idx
    obtain ⟨h, hlim⟩ := hΦ_P idx
    refine ⟨h, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim ε hε)
    rw [Filter.eventually_atTop]
    refine ⟨N + (idx + 1), fun j hj x hx => ?_⟩
    have hj' : idx + 1 + (j - (idx + 1)) = j := by omega
    rw [← hj']
    exact hN (j - (idx + 1)) (by omega) x hx
  have hΦ_unif : ∀ m k : ℕ,
      ∃ h : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F,
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f (Φ j))) h Filter.atTop (B m) := by
    intro m k
    have aux : ∀ p : ℕ × ℕ, p = Nat.unpair (Nat.pair m k) →
        ∃ h : E → ContinuousMultilinearMap ℝ (fun _ : Fin p.2 => E) F,
          TendstoUniformlyOn (fun j => iteratedFDeriv ℝ p.2 (f (Φ j))) h Filter.atTop (B p.1) := by
      rintro ⟨m', k'⟩ hp
      rw [hp]
      exact hΦ_unif_idx (Nat.pair m k)
    exact aux (m, k) (Nat.unpair_pair m k).symm
  classical
  choose H hH using hΦ_unif
  let curry0 := continuousMultilinearCurryFin0 ℝ E F
  let g : E → F := fun x => Filter.limUnder Filter.atTop (fun j => f (Φ j) x)
  have h_base : ∀ m : ℕ,
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ 0 (f (Φ j))) (iteratedFDeriv ℝ 0 g)
        Filter.atTop (B m) := by
    intro m
    have hHeq : Set.EqOn (H m 0) (iteratedFDeriv ℝ 0 g) (B m) := by
      intro x hx
      have htend0 : Filter.Tendsto (fun j => iteratedFDeriv ℝ 0 (f (Φ j)) x)
          Filter.atTop (𝓝 (H m 0 x)) := (hH m 0).tendsto_at hx
      have htend_val : Filter.Tendsto (fun j => f (Φ j) x) Filter.atTop (𝓝 (curry0 (H m 0 x))) := by
        have hcomp : (fun j => curry0 (iteratedFDeriv ℝ 0 (f (Φ j)) x)) = fun j => f (Φ j) x := by
          ext j
          rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
          exact curry0.apply_symm_apply (f (Φ j) x)
        rw [← hcomp]
        exact curry0.continuous.continuousAt.tendsto.comp htend0
      have hg_eq : g x = curry0 (H m 0 x) := htend_val.limUnder_eq
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hg_eq]
      exact (curry0.symm_apply_apply (H m 0 x)).symm
    exact (hH m 0).congr_right hHeq
  have h_step_ind : ∀ k : ℕ,
      (∀ m : ℕ, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f (Φ j)))
        (iteratedFDeriv ℝ k g) Filter.atTop (B m)) →
      (∀ x ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ k g) x) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ (k + 1) (f (Φ j)))
        (iteratedFDeriv ℝ (k + 1) g) Filter.atTop (B m)) := by
    intro k hk_unif
    let curryL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
    have h_ball : ∀ m : ℕ, ∀ x ∈ Metric.ball (c m) (r m),
        HasFDerivAt (iteratedFDeriv ℝ k g) (curryL (H m (k + 1) x)) x := by
      intro m x hx
      let s := Metric.ball (c m) (r m)
      have hs_open : IsOpen s := Metric.isOpen_ball
      have hs_sub : s ⊆ B m := Metric.ball_subset_closedBall
      have htend_deriv : TendstoUniformlyOn (fun j => fderiv ℝ (iteratedFDeriv ℝ k (f (Φ j))))
          (fun y => curryL (H m (k + 1) y)) Filter.atTop s := by
        have hcomp_f : (fun j => (fun y => curryL (iteratedFDeriv ℝ (k + 1) (f (Φ j)) y))) =
            fun j => fderiv ℝ (iteratedFDeriv ℝ k (f (Φ j))) := by
          ext j y
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, curryL.apply_symm_apply]
        rw [← hcomp_f]
        exact curryL.isometry.uniformContinuous.comp_tendstoUniformlyOn ((hH m (k + 1)).mono hs_sub)
      have hhas : ∀ j : ℕ, ∀ y ∈ s,
          HasFDerivAt (iteratedFDeriv ℝ k (f (Φ j))) (fderiv ℝ (iteratedFDeriv ℝ k (f (Φ j))) y) y := by
        intro j y hy
        have hcd : ContDiffAt ℝ ∞ (f (Φ j)) y :=
          (hf (Φ j)).contDiffAt (hU.mem_nhds (hBU m (hs_sub hy)))
        exact (hcd.differentiableAt_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))).hasFDerivAt
      have hpt : ∀ y ∈ s,
          Filter.Tendsto (fun j => iteratedFDeriv ℝ k (f (Φ j)) y) Filter.atTop
            (𝓝 (iteratedFDeriv ℝ k g y)) :=
        fun y hy => (hk_unif m).tendsto_at (hs_sub hy)
      exact hasFDerivAt_of_tendstoUniformlyOn hs_open htend_deriv hhas hpt hx
    have hdiff_k : ∀ x ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ k g) x := by
      intro x hx
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hU_cov hx)
      exact (h_ball m x hm).differentiableAt
    have hball_eq : ∀ m : ℕ, ∀ x ∈ Metric.ball (c m) (r m),
        iteratedFDeriv ℝ (k + 1) g x = H m (k + 1) x := by
      intro m x hx
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, (h_ball m x hx).fderiv]
      exact curryL.symm_apply_apply _
    refine ⟨hdiff_k, fun m₀ => ?_⟩
    refine (hH m₀ (k + 1)).congr_right fun x hx => ?_
    obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp (hU_cov (hBU m₀ hx))
    have ht0 : Filter.Tendsto (fun j => iteratedFDeriv ℝ (k + 1) (f (Φ j)) x)
        Filter.atTop (𝓝 (H m₀ (k + 1) x)) := (hH m₀ (k + 1)).tendsto_at hx
    have ht1 : Filter.Tendsto (fun j => iteratedFDeriv ℝ (k + 1) (f (Φ j)) x)
        Filter.atTop (𝓝 (H m₁ (k + 1) x)) :=
      (hH m₁ (k + 1)).tendsto_at (Metric.ball_subset_closedBall hm₁)
    rw [tendsto_nhds_unique ht0 ht1, hball_eq m₁ x hm₁]
  have h_unif_all : ∀ k m : ℕ,
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f (Φ j)))
        (iteratedFDeriv ℝ k g) Filter.atTop (B m) := by
    intro k
    induction k with
    | zero => exact h_base
    | succ k ih => exact (h_step_ind k ih).2
  have h_diff_all : ∀ k : ℕ, ∀ x ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ k g) x :=
    fun k => (h_step_ind k (h_unif_all k)).1
  have hg_smooth : ContDiffOn ℝ ∞ g U := by
    refine contDiffOn_of_differentiableOn (n := (⊤ : ℕ∞)) fun m _ x hx => ?_
    exact ((h_diff_all m x hx).differentiableWithinAt).congr
      (fun y hy => iteratedFDerivWithin_of_isOpen m hU hy)
      (iteratedFDerivWithin_of_isOpen m hU hx)
  refine ⟨g, Φ, hΦ_mono, hg_smooth, fun K hK hKU m => ?_⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun i => Metric.ball (c i) (r i))
    (fun _ => Metric.isOpen_ball) (fun x hx => hU_cov (hKU hx))
  have hKB : K ⊆ ⋃ i ∈ s, B i :=
    hs.trans (Set.iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
  exact (tendstoUniformlyOn_biUnion fun i _ => h_unif_all m i).mono hKB

/-- Simultaneous finite-family `[Fintype ι]` `iteratedFDeriv` form of smooth Arzelà–Ascoli. -/
theorem exists_subseq_contDiffOn_iteratedFDeriv_family
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {f : ι → ℕ → E → F}
    (hf : ∀ (i : ι) (k : ℕ), ContDiffOn ℝ ∞ (f i k) U)
    (hbound : ∀ (i : ι) (K : Set E), IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f i k) x‖ ≤ C) :
    ∃ (g : ι → E → F) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i : ι, ContDiffOn ℝ ∞ (g i) U) ∧
      ∀ (i : ι) (K : Set E), IsCompact K → K ⊆ U → ∀ m : ℕ,
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (f i (φ j)))
          (iteratedFDeriv ℝ m (g i)) Filter.atTop K := by
  let fvec : ℕ → E → (ι → F) := fun k x i => f i k x
  have hfvec : ∀ k : ℕ, ContDiffOn ℝ ∞ (fvec k) U := fun k =>
    contDiffOn_pi.mpr fun i => hf i k
  have hbound_vec : ∀ K : Set E, IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (fvec k) x‖ ≤ C := by
    intro K hK hKU m
    classical
    choose C hC using fun i : ι => hbound i K hK hKU m
    let Cmax : ℝ := ((Finset.univ : Finset ι).sup fun i => Real.toNNReal (max (C i) 0) : NNReal)
    refine ⟨Cmax, fun k x hx => ?_⟩
    refine ContinuousMultilinearMap.opNorm_le_bound (NNReal.coe_nonneg _) fun v => ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
    intro i
    let proj_i : (ι → F) →L[ℝ] F := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i
    have hcd_vec : ContDiffAt ℝ (m : ℕ) (fvec k) x :=
      ((hfvec k).of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))
    have hcomp : iteratedFDeriv ℝ m (f i k) x =
        proj_i.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fvec k) x) := by
      have hfn : (fun y => proj_i (fvec k y)) = f i k := rfl
      rw [← hfn]
      exact proj_i.iteratedFDeriv_comp_left hcd_vec le_rfl
    have heval : (iteratedFDeriv ℝ m (fvec k) x v) i = iteratedFDeriv ℝ m (f i k) x v := by
      rw [hcomp]
      rfl
    rw [heval]
    have hCi : C i ≤ Cmax := finset_sup_bound Finset.univ C (Finset.mem_univ i)
    calc ‖iteratedFDeriv ℝ m (f i k) x v‖
        ≤ ‖iteratedFDeriv ℝ m (f i k) x‖ * ∏ j, ‖v j‖ :=
          (iteratedFDeriv ℝ m (f i k) x).le_opNorm v
      _ ≤ C i * ∏ j, ‖v j‖ :=
          mul_le_mul_of_nonneg_right (hC i k x hx)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ ≤ Cmax * ∏ j, ‖v j‖ :=
          mul_le_mul_of_nonneg_right hCi (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨G, φ, hφ_mono, hG_sm, hG_lim⟩ :=
    exists_subseq_contDiffOn_iteratedFDeriv hU hfvec hbound_vec
  refine ⟨fun i x => G x i, φ, hφ_mono, fun i => ?_, fun i K hK hKU m => ?_⟩
  · exact (contDiffOn_pi.mp hG_sm) i
  · let proj_i : (ι → F) →L[ℝ] F := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i
    have h_proj_lim := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin m => E) (ι → F) F proj_i).uniformContinuous.comp_tendstoUniformlyOn
      (hG_lim K hK hKU m)
    rw [Metric.tendstoUniformlyOn_iff] at h_proj_lim ⊢
    intro ε hε
    refine (h_proj_lim ε hε).mono fun j hj x hx => ?_
    have hcd_f : ContDiffAt ℝ (m : ℕ) (fvec (φ j)) x :=
      ((hfvec (φ j)).of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))
    have hcd_G : ContDiffAt ℝ (m : ℕ) G x :=
      (hG_sm.of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))
    have hf_eq : iteratedFDeriv ℝ m (f i (φ j)) x =
        proj_i.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fvec (φ j)) x) :=
      proj_i.iteratedFDeriv_comp_left hcd_f le_rfl
    have hG_eq : iteratedFDeriv ℝ m (fun y => G y i) x =
        proj_i.compContinuousMultilinearMap (iteratedFDeriv ℝ m G x) :=
      proj_i.iteratedFDeriv_comp_left hcd_G le_rfl
    rw [hf_eq, hG_eq]
    exact hj x hx

/-- Simultaneous finite families of real-valued (`ι₁ → ℕ → E → ℝ`) and complex-valued
(`ι₂ → ℕ → E → ℂ`) functions under `iteratedFDeriv` bounds. -/
theorem exists_subseq_contDiffOn_iteratedFDeriv_real_cplx_family
    {ι₁ ι₂ E : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U)
    {s : ι₁ → ℕ → E → ℝ} {b : ι₂ → ℕ → E → ℂ}
    (hs : ∀ (i : ι₁) (k : ℕ), ContDiffOn ℝ ∞ (s i k) U)
    (hb : ∀ (a : ι₂) (k : ℕ), ContDiffOn ℝ ∞ (b a k) U)
    (hbound_s : ∀ (i : ι₁) (K : Set E), IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (s i k) x‖ ≤ C)
    (hbound_b : ∀ (a : ι₂) (K : Set E), IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (b a k) x‖ ≤ C) :
    ∃ (S : ι₁ → E → ℝ) (B : ι₂ → E → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i : ι₁, ContDiffOn ℝ ∞ (S i) U) ∧
      (∀ a : ι₂, ContDiffOn ℝ ∞ (B a) U) ∧
      (∀ (i : ι₁) (K : Set E), IsCompact K → K ⊆ U → ∀ m : ℕ,
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (s i (φ j)))
          (iteratedFDeriv ℝ m (S i)) Filter.atTop K) ∧
      (∀ (a : ι₂) (K : Set E), IsCompact K → K ⊆ U → ∀ m : ℕ,
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (b a (φ j)))
          (iteratedFDeriv ℝ m (B a)) Filter.atTop K) := by
  let fpair : ℕ → E → ((ι₁ → ℝ) × (ι₂ → ℂ)) :=
    fun k x => (fun i => s i k x, fun a => b a k x)
  have hfpair : ∀ k : ℕ, ContDiffOn ℝ ∞ (fpair k) U := fun k =>
    ContDiffOn.prodMk (contDiffOn_pi.mpr fun i => hs i k) (contDiffOn_pi.mpr fun a => hb a k)
  let fstCLM : ((ι₁ → ℝ) × (ι₂ → ℂ)) →L[ℝ] (ι₁ → ℝ) := ContinuousLinearMap.fst ℝ (ι₁ → ℝ) (ι₂ → ℂ)
  let sndCLM : ((ι₁ → ℝ) × (ι₂ → ℂ)) →L[ℝ] (ι₂ → ℂ) := ContinuousLinearMap.snd ℝ (ι₁ → ℝ) (ι₂ → ℂ)
  have hbound_pair : ∀ K : Set E, IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (fpair k) x‖ ≤ C := by
    intro K hK hKU m
    classical
    choose Cs hCs using fun i : ι₁ => hbound_s i K hK hKU m
    choose Cb hCb using fun a : ι₂ => hbound_b a K hK hKU m
    let C₁ : ℝ := ((Finset.univ : Finset ι₁).sup fun i => Real.toNNReal (max (Cs i) 0) : NNReal)
    let C₂ : ℝ := ((Finset.univ : Finset ι₂).sup fun a => Real.toNNReal (max (Cb a) 0) : NNReal)
    refine ⟨max C₁ C₂, fun k x hx => ?_⟩
    refine ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (NNReal.coe_nonneg _))
      fun v => ?_
    have hcd_pair : ContDiffAt ℝ (m : ℕ) (fpair k) x :=
      ((hfpair k).of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))
    have hnorm_prod : ‖iteratedFDeriv ℝ m (fpair k) x v‖ =
        max ‖(iteratedFDeriv ℝ m (fpair k) x v).1‖ ‖(iteratedFDeriv ℝ m (fpair k) x v).2‖ :=
      Prod.norm_def _
    rw [hnorm_prod]
    refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_of_le_left (NNReal.coe_nonneg _))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
      intro i
      let piCLM : ((ι₁ → ℝ) × (ι₂ → ℂ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ => ℝ) i).comp fstCLM
      have hcomp : iteratedFDeriv ℝ m (s i k) x =
          piCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fpair k) x) :=
        piCLM.iteratedFDeriv_comp_left hcd_pair le_rfl
      have hev : (iteratedFDeriv ℝ m (fpair k) x v).1 i = iteratedFDeriv ℝ m (s i k) x v := by
        rw [hcomp]
        rfl
      rw [hev]
      have hCi : Cs i ≤ C₁ := finset_sup_bound Finset.univ Cs (Finset.mem_univ i)
      calc ‖iteratedFDeriv ℝ m (s i k) x v‖
          ≤ ‖iteratedFDeriv ℝ m (s i k) x‖ * ∏ j, ‖v j‖ :=
            (iteratedFDeriv ℝ m (s i k) x).le_opNorm v
        _ ≤ Cs i * ∏ j, ‖v j‖ :=
            mul_le_mul_of_nonneg_right (hCs i k x hx) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ ≤ max C₁ C₂ * ∏ j, ‖v j‖ :=
            mul_le_mul_of_nonneg_right (hCi.trans (le_max_left C₁ C₂))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_of_le_left (NNReal.coe_nonneg _))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
      intro a
      let paCLM : ((ι₁ → ℝ) × (ι₂ → ℂ)) →L[ℝ] ℂ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₂ => ℂ) a).comp sndCLM
      have hcomp : iteratedFDeriv ℝ m (b a k) x =
          paCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fpair k) x) :=
        paCLM.iteratedFDeriv_comp_left hcd_pair le_rfl
      have hev : (iteratedFDeriv ℝ m (fpair k) x v).2 a = iteratedFDeriv ℝ m (b a k) x v := by
        rw [hcomp]
        rfl
      rw [hev]
      have hCa : Cb a ≤ C₂ := finset_sup_bound Finset.univ Cb (Finset.mem_univ a)
      calc ‖iteratedFDeriv ℝ m (b a k) x v‖
          ≤ ‖iteratedFDeriv ℝ m (b a k) x‖ * ∏ j, ‖v j‖ :=
            (iteratedFDeriv ℝ m (b a k) x).le_opNorm v
        _ ≤ Cb a * ∏ j, ‖v j‖ :=
            mul_le_mul_of_nonneg_right (hCb a k x hx) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ ≤ max C₁ C₂ * ∏ j, ‖v j‖ :=
            mul_le_mul_of_nonneg_right (hCa.trans (le_max_right C₁ C₂))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨G, φ, hφ_mono, hG_sm, hG_lim⟩ :=
    exists_subseq_contDiffOn_iteratedFDeriv hU hfpair hbound_pair
  refine ⟨fun i x => (G x).1 i, fun a x => (G x).2 a, φ, hφ_mono,
    fun i => (contDiffOn_pi.mp (fstCLM.contDiff.comp_contDiffOn hG_sm)) i,
    fun a => (contDiffOn_pi.mp (sndCLM.contDiff.comp_contDiffOn hG_sm)) a,
    fun i K hK hKU m => ?_, fun a K hK hKU m => ?_⟩
  · let piCLM : ((ι₁ → ℝ) × (ι₂ → ℂ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ => ℝ) i).comp fstCLM
    have h_proj_lim := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin m => E) ((ι₁ → ℝ) × (ι₂ → ℂ)) ℝ piCLM).uniformContinuous.comp_tendstoUniformlyOn
      (hG_lim K hK hKU m)
    rw [Metric.tendstoUniformlyOn_iff] at h_proj_lim ⊢
    intro ε hε
    refine (h_proj_lim ε hε).mono fun j hj x hx => ?_
    have hcd_f : ContDiffAt ℝ (m : ℕ) (fpair (φ j)) x :=
      ((hfpair (φ j)).of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))
    have hcd_G : ContDiffAt ℝ (m : ℕ) G x :=
      (hG_sm.of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))
    have hf_eq : s i (φ j) = piCLM ∘ fpair (φ j) := rfl
    have hG_eq : (fun y => (G y).1 i) = piCLM ∘ G := rfl
    dsimp only
    rw [hf_eq, hG_eq, piCLM.iteratedFDeriv_comp_left hcd_f le_rfl,
      piCLM.iteratedFDeriv_comp_left hcd_G le_rfl]
    exact hj x hx
  · let paCLM : ((ι₁ → ℝ) × (ι₂ → ℂ)) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₂ => ℂ) a).comp sndCLM
    have h_proj_lim := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin m => E) ((ι₁ → ℝ) × (ι₂ → ℂ)) ℂ paCLM).uniformContinuous.comp_tendstoUniformlyOn
      (hG_lim K hK hKU m)
    rw [Metric.tendstoUniformlyOn_iff] at h_proj_lim ⊢
    intro ε hε
    refine (h_proj_lim ε hε).mono fun j hj x hx => ?_
    have hcd_f : ContDiffAt ℝ (m : ℕ) (fpair (φ j)) x :=
      ((hfpair (φ j)).of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))
    have hcd_G : ContDiffAt ℝ (m : ℕ) G x :=
      (hG_sm.of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))
    have hf_eq : b a (φ j) = paCLM ∘ fpair (φ j) := rfl
    have hG_eq : (fun y => (G y).2 a) = paCLM ∘ G := rfl
    dsimp only
    rw [hf_eq, hG_eq, paCLM.iteratedFDeriv_comp_left hcd_f le_rfl,
      paCLM.iteratedFDeriv_comp_left hcd_G le_rfl]
    exact hj x hx

end GeneralIteratedFDeriv

/-! ### 3. `FirstOrderOp`, `foldOp`, `realPartDeriv`, `cnRealPartDeriv`, and `wirt` bridges -/

section MultiIndexBridges

/-- Continuous `ℝ`-linear evaluation functional corresponding to a `FirstOrderOp E`. -/
noncomputable def evalCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FirstOrderOp E) : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T => P.c₁ * T P.v₁ + P.c₂ * T P.v₂
      map_add' := fun T₁ T₂ => by simp [mul_add]; ring
      map_smul' := fun r T => by simp [Complex.real_smul]; ring }
    (‖P.c₁‖ * ‖P.v₁‖ + ‖P.c₂‖ * ‖P.v₂‖)
    (fun T => by
      calc ‖P.c₁ * T P.v₁ + P.c₂ * T P.v₂‖
          ≤ ‖P.c₁ * T P.v₁‖ + ‖P.c₂ * T P.v₂‖ := norm_add_le _ _
        _ = ‖P.c₁‖ * ‖T P.v₁‖ + ‖P.c₂‖ * ‖T P.v₂‖ := by simp only [norm_mul]
        _ ≤ ‖P.c₁‖ * (‖T‖ * ‖P.v₁‖) + ‖P.c₂‖ * (‖T‖ * ‖P.v₂‖) := by
            gcongr <;> exact T.le_opNorm _
        _ = (‖P.c₁‖ * ‖P.v₁‖ + ‖P.c₂‖ * ‖P.v₂‖) * ‖T‖ := by ring)

theorem norm_evalCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FirstOrderOp E) :
    ‖evalCLM P‖ ≤ ‖P.c₁‖ * ‖P.v₁‖ + ‖P.c₂‖ * ‖P.v₂‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_compContinuousMultilinearMap_le' {E G G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {r : ℕ} (L : G →L[ℝ] G') (T : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) G) :
    ‖L.compContinuousMultilinearMap T‖ ≤ ‖L‖ * ‖T‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg L) (norm_nonneg T))
    fun v => ?_
  calc ‖L (T v)‖ ≤ ‖L‖ * ‖T v‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (‖T‖ * ∏ i, ‖v i‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg L)
    _ = (‖L‖ * ‖T‖) * ∏ i, ‖v i‖ := by ring

theorem norm_iteratedFDeriv_firstOrderOp_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FirstOrderOp E) {r : ℕ} {f : E → ℂ} {U : Set E}
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ r (P.apply f) x‖ ≤
      (‖P.c₁‖ * ‖P.v₁‖ + ‖P.c₂‖ * ‖P.v₂‖) * ‖iteratedFDeriv ℝ (r + 1) f x‖ := by
  have hfd : ContDiffOn ℝ (r : ℕ) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_cast)
  have hcomp : P.apply f = (evalCLM P) ∘ (fderiv ℝ f) := rfl
  rw [hcomp]
  have hcd_fd : ContDiffAt ℝ (r : ℕ) (fderiv ℝ f) x := hfd.contDiffAt (hU.mem_nhds hx)
  rw [(evalCLM P).iteratedFDeriv_comp_left hcd_fd le_rfl]
  have hnorm_right : ‖iteratedFDeriv ℝ r (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ (r + 1) f x‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
  calc ‖(evalCLM P).compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ f) x)‖
      ≤ ‖evalCLM P‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ f) x‖ :=
        norm_compContinuousMultilinearMap_le' _ _
    _ ≤ (‖P.c₁‖ * ‖P.v₁‖ + ‖P.c₂‖ * ‖P.v₂‖) * ‖iteratedFDeriv ℝ (r + 1) f x‖ := by
        rw [hnorm_right]
        exact mul_le_mul_of_nonneg_right (norm_evalCLM_le P) (norm_nonneg _)

theorem norm_iteratedFDeriv_iterate_firstOrderOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FirstOrderOp E) (hP : ‖P.c₁‖ * ‖P.v₁‖ + ‖P.c₂‖ * ‖P.v₂‖ ≤ 1) :
    ∀ (m r : ℕ) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ (r + m : ℕ) f U → IsOpen U → ∀ x ∈ U,
        ‖iteratedFDeriv ℝ r (P.apply^[m] f) x‖ ≤ ‖iteratedFDeriv ℝ (r + m) f x‖
  | 0, r, f, U, _, _, x, _ => by simp
  | m + 1, r, f, U, hf, hU, x, hx => by
    rw [Function.iterate_succ', Function.comp_apply]
    have hPm : ContDiffOn ℝ (r + 1 : ℕ) (P.apply^[m] f) U := by
      refine P.iterate_contDiffOn m (r + 1) ?_ hU
      convert hf using 2
      omega
    have h1 := norm_iteratedFDeriv_firstOrderOp_apply_le P hPm hU hx
    have h2 : ‖iteratedFDeriv ℝ r (P.apply (P.apply^[m] f)) x‖ ≤
        ‖iteratedFDeriv ℝ (r + 1) (P.apply^[m] f) x‖ :=
      h1.trans (mul_le_of_le_one_left (norm_nonneg _) hP)
    have hf' : ContDiffOn ℝ ((r + 1) + m : ℕ) f U := by
      convert hf using 2
      omega
    have h3 := norm_iteratedFDeriv_iterate_firstOrderOp_le P hP m (r + 1) hf' hU x hx
    have hidx : (r + 1) + m = r + (m + 1) := by omega
    rw [hidx] at h3
    exact h2.trans h3

theorem norm_iteratedFDeriv_foldOp_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ops : ι → FirstOrderOp E) (hops : ∀ i, ‖(ops i).c₁‖ * ‖(ops i).v₁‖ + ‖(ops i).c₂‖ * ‖(ops i).v₂‖ ≤ 1)
    (α : ι → ℕ) :
    ∀ (l : List ι) (r : ℕ) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ (r + (l.map α).sum : ℕ) f U → IsOpen U → ∀ x ∈ U,
        ‖iteratedFDeriv ℝ r (foldOp l ops α f) x‖ ≤ ‖iteratedFDeriv ℝ (r + (l.map α).sum) f x‖
  | [], r, f, U, _, _, x, _ => le_rfl
  | a :: tail, r, f, U, hf, hU, x, hx => by
    simp only [foldOp, List.foldr_cons]
    have hsum_eq : ((a :: tail).map α).sum = α a + (tail.map α).sum := rfl
    have htail : ContDiffOn ℝ ((r + α a) + (tail.map α).sum : ℕ) f U := by
      rw [hsum_eq] at hf
      convert hf using 2
      omega
    have h1 := norm_iteratedFDeriv_iterate_firstOrderOp_le (ops a) (hops a) (α a) r
      (foldOp_contDiffOn ops α tail (r + α a) htail hU) hU x hx
    have h2 := norm_iteratedFDeriv_foldOp_le ops hops α tail (r + α a) htail hU x hx
    have hidx : r + α a + (tail.map α).sum = r + ((a :: tail).map α).sum := by
      rw [hsum_eq]
      omega
    rw [hidx] at h2
    exact h1.trans h2

theorem norm_foldOp_le_iteratedFDeriv {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ops : ι → FirstOrderOp E) (hops : ∀ i, ‖(ops i).c₁‖ * ‖(ops i).v₁‖ + ‖(ops i).c₂‖ * ‖(ops i).v₂‖ ≤ 1)
    (α : ι → ℕ) (l : List ι) {f : E → ℂ} {U : Set E}
    (hf : ContDiffOn ℝ ((l.map α).sum : ℕ) f U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ‖foldOp l ops α f x‖ ≤ ‖iteratedFDeriv ℝ (l.map α).sum f x‖ := by
  have h := norm_iteratedFDeriv_foldOp_le ops hops α l 0 (by simpa using hf) hU x hx
  rw [zero_add] at h
  simpa [norm_iteratedFDeriv_zero] using h

theorem norm_realFirstOrderOps_le_one (N : ℕ) (i : Fin N) :
    ‖(realFirstOrderOps N i).c₁‖ * ‖(realFirstOrderOps N i).v₁‖ +
      ‖(realFirstOrderOps N i).c₂‖ * ‖(realFirstOrderOps N i).v₂‖ ≤ 1 := by
  simp only [realFirstOrderOps, norm_one, norm_zero, mul_zero, add_zero, one_mul]
  rw [PiLp.norm_single]
  simp

theorem norm_wirtFirstOrderOps_le_one (n : ℕ) (s : Fin n ⊕ Fin n) :
    ‖(wirtFirstOrderOps n s).c₁‖ * ‖(wirtFirstOrderOps n s).v₁‖ +
      ‖(wirtFirstOrderOps n s).c₂‖ * ‖(wirtFirstOrderOps n s).v₂‖ ≤ 1 := by
  cases s with
  | inl j =>
    simp only [wirtFirstOrderOps, Cn.e, norm_div, norm_one, norm_neg,
      Complex.norm_I, norm_smul, PiLp.norm_single, mul_one]
    norm_num
  | inr j =>
    simp only [wirtFirstOrderOps, Cn.e, norm_div, norm_one,
      Complex.norm_I, norm_smul, PiLp.norm_single, mul_one]
    norm_num

theorem norm_cnRealFirstOrderOps_le_one (n : ℕ) (s : Fin n ⊕ Fin n) :
    ‖(cnRealFirstOrderOps n s).c₁‖ * ‖(cnRealFirstOrderOps n s).v₁‖ +
      ‖(cnRealFirstOrderOps n s).c₂‖ * ‖(cnRealFirstOrderOps n s).v₂‖ ≤ 1 := by
  cases s with
  | inl j =>
    simp only [cnRealFirstOrderOps, Cn.e, norm_one, norm_zero, mul_zero, add_zero, one_mul,
      PiLp.norm_single]
    simp
  | inr j =>
    simp only [cnRealFirstOrderOps, Cn.e, norm_one, norm_zero, mul_zero, add_zero, one_mul,
      norm_smul, Complex.norm_I, PiLp.norm_single]
    simp

theorem norm_realPartDeriv_le_iteratedFDeriv {N : ℕ} (γ : Fin N → ℕ)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hf : ContDiffOn ℝ (midxAbs γ : ℕ) f U) (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) :
    ‖realPartDeriv γ f x‖ ≤ ‖iteratedFDeriv ℝ (midxAbs γ) f x‖ := by
  rw [realPartDeriv_eq_foldOp]
  have hlen : ((List.finRange N).map γ).sum = midxAbs γ :=
    list_map_sum_eq_midxAbs (List.nodup_finRange N) List.mem_finRange γ
  rw [← hlen]
  exact norm_foldOp_le_iteratedFDeriv (realFirstOrderOps N) (norm_realFirstOrderOps_le_one N) γ
    (List.finRange N) (by rwa [hlen]) hU hx

theorem norm_wirt_le_iteratedFDeriv {n : ℕ} (α β : Fin n → ℕ)
    {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) f U) (hU : IsOpen U)
    {z : Cn n} (hz : z ∈ U) :
    ‖wirt α β f z‖ ≤ ‖iteratedFDeriv ℝ (midxAbs α + midxAbs β) f z‖ := by
  rw [wirt_eq_foldOp]
  have hlen : ((enumSum n).map (Sum.elim α β)).sum = midxAbs α + midxAbs β := by
    rw [list_map_sum_eq_midxAbs (nodup_enumSum n) mem_enumSum, midxAbs_sumElim]
  rw [← hlen]
  exact norm_foldOp_le_iteratedFDeriv (wirtFirstOrderOps n) (norm_wirtFirstOrderOps_le_one n)
    (Sum.elim α β) (enumSum n) (by rwa [hlen]) hU hz

theorem norm_cnRealPartDeriv_le_iteratedFDeriv {n : ℕ} (γ : Fin n ⊕ Fin n → ℕ)
    {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (midxAbs γ : ℕ) f U) (hU : IsOpen U)
    {z : Cn n} (hz : z ∈ U) :
    ‖cnRealPartDeriv γ f z‖ ≤ ‖iteratedFDeriv ℝ (midxAbs γ) f z‖ := by
  rw [cnRealPartDeriv_eq_foldOp]
  have hlen : ((enumSum n).map γ).sum = midxAbs γ :=
    list_map_sum_eq_midxAbs (nodup_enumSum n) mem_enumSum γ
  rw [← hlen]
  exact norm_foldOp_le_iteratedFDeriv (cnRealFirstOrderOps n) (norm_cnRealFirstOrderOps_le_one n) γ
    (enumSum n) (by rwa [hlen]) hU hz

theorem norm_realPartDeriv_sub_le {N : ℕ} (γ : Fin N → ℕ)
    {f g : EuclideanSpace ℝ (Fin N) → ℂ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hf : ContDiffOn ℝ (midxAbs γ : ℕ) f U) (hg : ContDiffOn ℝ (midxAbs γ : ℕ) g U)
    (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) :
    ‖realPartDeriv γ f x - realPartDeriv γ g x‖ ≤
      ‖iteratedFDeriv ℝ (midxAbs γ) f x - iteratedFDeriv ℝ (midxAbs γ) g x‖ := by
  rw [realPartDeriv_eq_foldOp, realPartDeriv_eq_foldOp]
  have hlen : ((List.finRange N).map γ).sum = midxAbs γ :=
    list_map_sum_eq_midxAbs (List.nodup_finRange N) List.mem_finRange γ
  rw [← foldOp_sub (realFirstOrderOps N) γ (List.finRange N) (by rwa [hlen]) (by rwa [hlen]) hU x hx]
  have hcd_sub : ContDiffOn ℝ (midxAbs γ : ℕ) (fun y => f y - g y) U := hf.sub hg
  have hle := norm_realPartDeriv_le_iteratedFDeriv γ hcd_sub hU hx
  rw [realPartDeriv_eq_foldOp] at hle
  have hsub_at := iteratedFDeriv_sub_apply (hf.contDiffAt (hU.mem_nhds hx))
    (hg.contDiffAt (hU.mem_nhds hx))
  rw [← hsub_at]
  exact hle

theorem norm_wirt_sub_le {n : ℕ} (α β : Fin n → ℕ)
    {f g : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) f U)
    (hg : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) g U)
    (hU : IsOpen U) {z : Cn n} (hz : z ∈ U) :
    ‖wirt α β f z - wirt α β g z‖ ≤
      ‖iteratedFDeriv ℝ (midxAbs α + midxAbs β) f z -
        iteratedFDeriv ℝ (midxAbs α + midxAbs β) g z‖ := by
  rw [← wirt_sub hf hg hU hz]
  have hle := norm_wirt_le_iteratedFDeriv α β (hf.sub hg) hU hz
  have hsub_at := iteratedFDeriv_sub_apply (hf.contDiffAt (hU.mem_nhds hz))
    (hg.contDiffAt (hU.mem_nhds hz))
  rw [← hsub_at]
  exact hle

theorem norm_cnRealPartDeriv_sub_le {n : ℕ} (γ : Fin n ⊕ Fin n → ℕ)
    {f g : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (midxAbs γ : ℕ) f U) (hg : ContDiffOn ℝ (midxAbs γ : ℕ) g U)
    (hU : IsOpen U) {z : Cn n} (hz : z ∈ U) :
    ‖cnRealPartDeriv γ f z - cnRealPartDeriv γ g z‖ ≤
      ‖iteratedFDeriv ℝ (midxAbs γ) f z - iteratedFDeriv ℝ (midxAbs γ) g z‖ := by
  rw [cnRealPartDeriv_eq_foldOp, cnRealPartDeriv_eq_foldOp]
  have hlen : ((enumSum n).map γ).sum = midxAbs γ :=
    list_map_sum_eq_midxAbs (nodup_enumSum n) mem_enumSum γ
  rw [← foldOp_sub (cnRealFirstOrderOps n) γ (enumSum n) (by rwa [hlen]) (by rwa [hlen]) hU z hz]
  have hle := norm_cnRealPartDeriv_le_iteratedFDeriv γ (hf.sub hg) hU hz
  rw [cnRealPartDeriv_eq_foldOp] at hle
  have hsub_at := iteratedFDeriv_sub_apply (hf.contDiffAt (hU.mem_nhds hz))
    (hg.contDiffAt (hU.mem_nhds hz))
  rw [← hsub_at]
  exact hle

private def tupleCount {ι : Type*} [DecidableEq ι] {j : ℕ} (c : Fin j → ι) : ι → ℕ :=
  fun a => (Finset.univ.filter fun i => c i = a).card

private theorem tupleCount_zero {ι : Type*} [DecidableEq ι] (c : Fin 0 → ι) :
    tupleCount c = 0 := by
  funext a
  simp [tupleCount]

private theorem midxAbs_tupleCount {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ} (c : Fin j → ι) :
    midxAbs (tupleCount c) = j := by
  unfold midxAbs tupleCount
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin j)))
    (t := (Finset.univ : Finset ι)) (f := c) (fun i _ => Finset.mem_univ (c i))
  simpa using h.symm

private theorem tupleCount_cons {ι : Type*} [DecidableEq ι] {j : ℕ} (a : ι) (c : Fin j → ι) :
    tupleCount (Fin.cons a c) = tupleCount c + Pi.single a 1 := by
  funext b
  simp only [tupleCount, Pi.add_apply, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Pi.single_apply]
  split_ifs with h1 h2 <;> (simp_all; try omega)

/-- General expansion of `iteratedFDeriv ℝ j f x v` over arbitrary direction tuples `v : Fin j → E`
for any commuting family of first-order differential operators decomposing `fderiv ℝ`. -/
theorem iteratedFDeriv_apply_eq_sum_foldOp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι]
    (l : List ι) (hnd : l.Nodup) (hmem : ∀ i : ι, i ∈ l)
    (ops : ι → FirstOrderOp E) (coeff : ι → E → ℂ)
    (hdecomp : ∀ (g : E → ℂ) (x h : E), fderiv ℝ g x h = ∑ i : ι, coeff i h * (ops i).apply g x) :
    ∀ (j : ℕ) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ (j : ℕ) f U → IsOpen U → ∀ x ∈ U, ∀ v : Fin j → E,
        iteratedFDeriv ℝ j f x v =
          ∑ c : Fin j → ι,
            (∏ i : Fin j, coeff (c i) (v i)) * foldOp l ops (tupleCount c) f x
  | 0, f, U, _, _, x, _, v => by
    simp [tupleCount_zero, foldOp_zero]
  | j + 1, f, U, hf, hU, x, hx, v => by
    have hfx : ContDiffAt ℝ (j + 1 : ℕ) f x := hf.contDiffAt (hU.mem_nhds hx)
    have hdf : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
      hfx.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    have hstep1 : iteratedFDeriv ℝ (j + 1) f x v =
        fderiv ℝ (fun y => iteratedFDeriv ℝ j f y (Fin.tail v)) x (v 0) :=
      hdf.iteratedFDeriv_succ_apply_left' (m := v)
    rw [hstep1]
    have hev : (fun y => iteratedFDeriv ℝ j f y (Fin.tail v)) =ᶠ[𝓝 x]
        (fun y => ∑ c : Fin j → ι,
          (∏ i : Fin j, coeff (c i) (Fin.tail v i)) * foldOp l ops (tupleCount c) f y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact iteratedFDeriv_apply_eq_sum_foldOp l hnd hmem ops coeff hdecomp j
        (hf.of_le (by norm_cast; omega)) hU y hy (Fin.tail v)
    rw [hev.fderiv_eq]
    have hdiff_term : ∀ c : Fin j → ι, DifferentiableAt ℝ (foldOp l ops (tupleCount c) f) x := by
      intro c
      have hcd : ContDiffOn ℝ (1 : ℕ) (foldOp l ops (tupleCount c) f) U := by
        refine foldOp_contDiffOn ops (tupleCount c) l 1 ?_ hU
        rw [list_map_sum_eq_midxAbs hnd hmem (tupleCount c), midxAbs_tupleCount]
        convert hf using 2; omega
      exact (hcd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hfderiv_sum : HasFDerivAt
        (fun y => ∑ c : Fin j → ι,
          (∏ i : Fin j, coeff (c i) (Fin.tail v i)) * foldOp l ops (tupleCount c) f y)
        (∑ c : Fin j → ι,
          (∏ i : Fin j, coeff (c i) (Fin.tail v i)) •
            fderiv ℝ (foldOp l ops (tupleCount c) f) x) x :=
      HasFDerivAt.fun_sum fun c _ => (hdiff_term c).hasFDerivAt.const_mul _
    rw [hfderiv_sum.fderiv, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    have h_inner : ∀ c : Fin j → ι,
        (∏ i : Fin j, coeff (c i) (Fin.tail v i)) * fderiv ℝ (foldOp l ops (tupleCount c) f) x (v 0) =
        ∑ a : ι, (coeff a (v 0) * ∏ i : Fin j, coeff (c i) (Fin.tail v i)) *
          foldOp l ops (tupleCount (Fin.cons a c)) f x := by
      intro c
      rw [hdecomp (foldOp l ops (tupleCount c) f) x (v 0), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have happ : (ops a).apply (foldOp l ops (tupleCount c) f) x =
          foldOp l ops (tupleCount c + Pi.single a 1) f x := by
        refine apply_foldOp ops (tupleCount c) l hnd (hmem a) ?_ hU x hx
        rw [list_map_sum_eq_midxAbs hnd hmem (tupleCount c), midxAbs_tupleCount]
        exact hf
      rw [tupleCount_cons, happ]
      ring
    simp_rw [h_inner]
    let e : ι × (Fin j → ι) ≃ (Fin (j + 1) → ι) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun c' => (c' 0, Fin.tail c')
        left_inv := fun p => Prod.ext rfl (by simp)
        right_inv := fun c' => Fin.cons_self_tail c' }
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨a, c⟩ => ?_
    simp only [e, Fin.prod_univ_succ]
    rfl

theorem norm_iteratedFDeriv_le_of_foldOp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι]
    (l : List ι) (hnd : l.Nodup) (hmem : ∀ i : ι, i ∈ l)
    (ops : ι → FirstOrderOp E) (coeff : ι → E → ℂ)
    (hdecomp : ∀ (g : E → ℂ) (x h : E), fderiv ℝ g x h = ∑ i : ι, coeff i h * (ops i).apply g x)
    (hcoeff : ∀ i : ι, ∀ w : E, ‖coeff i w‖ ≤ ‖w‖)
    {j : ℕ} {f : E → ℂ} {U : Set E}
    (hf : ContDiffOn ℝ (j : ℕ) f U) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ γ : ι → ℕ, midxAbs γ = j → ‖foldOp l ops γ f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ (Fintype.card ι : ℝ) ^ j * M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [iteratedFDeriv_apply_eq_sum_foldOp l hnd hmem ops coeff hdecomp j hf hU x hx v]
  calc ‖∑ c : Fin j → ι, (∏ i : Fin j, coeff (c i) (v i)) * foldOp l ops (tupleCount c) f x‖
      ≤ ∑ c : Fin j → ι, ‖(∏ i : Fin j, coeff (c i) (v i)) * foldOp l ops (tupleCount c) f x‖ :=
        norm_sum_le _ _
    _ = ∑ c : Fin j → ι, (∏ i : Fin j, ‖coeff (c i) (v i)‖) * ‖foldOp l ops (tupleCount c) f x‖ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [norm_mul, norm_prod]
    _ ≤ ∑ c : Fin j → ι, (∏ i : Fin j, ‖v i‖) * M := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine mul_le_mul (by gcongr with i; exact hcoeff (c i) (v i))
          (hM (tupleCount c) (midxAbs_tupleCount c))
          (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = ((Fintype.card (Fin j → ι) : ℝ) * M) * ∏ i : Fin j, ‖v i‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ = ((Fintype.card ι : ℝ) ^ j * M) * ∏ i : Fin j, ‖v i‖ := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem norm_iteratedFDeriv_le_realPartDeriv {N j : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hf : ContDiffOn ℝ (j : ℕ) f U) (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ γ : Fin N → ℕ, midxAbs γ = j → ‖realPartDeriv γ f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ (N : ℝ) ^ j * M := by
  have h := norm_iteratedFDeriv_le_of_foldOp (List.finRange N) (List.nodup_finRange N)
    List.mem_finRange (realFirstOrderOps N) (fun i w => (w i : ℂ))
    fderiv_eq_sum_realPartial
    (fun i w => by
      simpa [Complex.norm_real] using PiLp.norm_apply_le w i)
    hf hU hx hM0 (fun γ hγ => by rw [← realPartDeriv_eq_foldOp]; exact hM γ hγ)
  simpa using h

theorem norm_iteratedFDeriv_le_wirt {n j : ℕ}
    {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (j : ℕ) f U) (hU : IsOpen U) {z : Cn n} (hz : z ∈ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β = j → ‖wirt α β f z‖ ≤ M) :
    ‖iteratedFDeriv ℝ j f z‖ ≤ (2 * n : ℝ) ^ j * M := by
  have h := norm_iteratedFDeriv_le_of_foldOp (enumSum n) (nodup_enumSum n) mem_enumSum
    (wirtFirstOrderOps n) wirtCoeff fderiv_eq_sum_wirtOps
    (fun s w => by
      cases s with
      | inl i => exact PiLp.norm_apply_le w i
      | inr i => simpa [wirtCoeff, RCLike.norm_conj] using PiLp.norm_apply_le w i)
    hf hU hz hM0 (fun γ hγ => by
      let α : Fin n → ℕ := fun i => γ (Sum.inl i)
      let β : Fin n → ℕ := fun i => γ (Sum.inr i)
      have hsum : Sum.elim α β = γ := by
        funext s; cases s <;> rfl
      have htot : midxAbs α + midxAbs β = j := by
        rw [← midxAbs_sumElim, hsum, hγ]
      rw [← hsum, ← wirt_eq_foldOp]
      exact hM α β htot)
  simpa [Fintype.card_sum, Fintype.card_fin, two_mul, Nat.cast_add] using h

theorem norm_iteratedFDeriv_le_cnRealPartDeriv {n j : ℕ}
    {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (j : ℕ) f U) (hU : IsOpen U) {z : Cn n} (hz : z ∈ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ γ : Fin n ⊕ Fin n → ℕ, midxAbs γ = j → ‖cnRealPartDeriv γ f z‖ ≤ M) :
    ‖iteratedFDeriv ℝ j f z‖ ≤ (2 * n : ℝ) ^ j * M := by
  have hdecomp : ∀ (g : Cn n → ℂ) (x w : Cn n),
      fderiv ℝ g x w = ∑ s : Fin n ⊕ Fin n,
        (match s with | Sum.inl i => ((w i).re : ℂ) | Sum.inr i => ((w i).im : ℂ)) *
          (cnRealFirstOrderOps n s).apply g x := by
    intro g x w
    have hw : w = ∑ i : Fin n, (w i).re • (Cn.e i : Cn n) +
        ∑ i : Fin n, (w i).im • (Complex.I • (Cn.e i : Cn n)) := by
      apply Cn.ext
      intro k
      simp [Cn.e, I_smul_e, Complex.real_smul, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_add, map_sum, map_sum, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.map_smul, Complex.real_smul]
      simp [cnRealFirstOrderOps, FirstOrderOp.apply, rdir]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.map_smul, Complex.real_smul]
      simp [cnRealFirstOrderOps, FirstOrderOp.apply, rdir]
  have h := norm_iteratedFDeriv_le_of_foldOp (enumSum n) (nodup_enumSum n) mem_enumSum
    (cnRealFirstOrderOps n)
    (fun s w => match s with | Sum.inl i => ((w i).re : ℂ) | Sum.inr i => ((w i).im : ℂ))
    hdecomp
    (fun s w => by
      cases s with
      | inl i =>
        simp only [Complex.norm_real]
        exact (Complex.abs_re_le_norm (w i)).trans (PiLp.norm_apply_le w i)
      | inr i =>
        simp only [Complex.norm_real]
        exact (Complex.abs_im_le_norm (w i)).trans (PiLp.norm_apply_le w i))
    hf hU hz hM0 (fun γ hγ => by rw [← cnRealPartDeriv_eq_foldOp]; exact hM γ hγ)
  simpa [Fintype.card_sum, Fintype.card_fin, two_mul, Nat.cast_add] using h

private noncomputable def ofRealLinearIsometry : ℝ →ₗᵢ[ℝ] ℂ where
  toLinearMap := Complex.ofRealCLM.toLinearMap
  norm_map' t := Complex.norm_real t

theorem norm_iteratedFDeriv_real_eq_cplx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) {r : E → ℝ} {U : Set E} (hr : ContDiffOn ℝ (j : ℕ) r U) (hU : IsOpen U)
    {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ j r x‖ = ‖iteratedFDeriv ℝ j (cplx r) x‖ := by
  have hcplx : (cplx r) = ofRealLinearIsometry.toContinuousLinearMap ∘ r := rfl
  have hcd : ContDiffAt ℝ (j : ℕ) r x := hr.contDiffAt (hU.mem_nhds hx)
  rw [hcplx, ofRealLinearIsometry.toContinuousLinearMap.iteratedFDeriv_comp_left hcd le_rfl]
  exact (ofRealLinearIsometry.norm_compContinuousMultilinearMap _).symm

theorem norm_iteratedFDeriv_cplx_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) {r₁ r₂ : E → ℝ} {U : Set E}
    (hr₁ : ContDiffOn ℝ (j : ℕ) r₁ U) (hr₂ : ContDiffOn ℝ (j : ℕ) r₂ U)
    (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ j (cplx r₁) x - iteratedFDeriv ℝ j (cplx r₂) x‖ =
      ‖iteratedFDeriv ℝ j r₁ x - iteratedFDeriv ℝ j r₂ x‖ := by
  have hcd₁ : ContDiffAt ℝ (j : ℕ) r₁ x := hr₁.contDiffAt (hU.mem_nhds hx)
  have hcd₂ : ContDiffAt ℝ (j : ℕ) r₂ x := hr₂.contDiffAt (hU.mem_nhds hx)
  have hcplx : ∀ r : E → ℝ, (cplx r) = ofRealLinearIsometry.toContinuousLinearMap ∘ r := fun _ => rfl
  rw [hcplx r₁, hcplx r₂,
    ofRealLinearIsometry.toContinuousLinearMap.iteratedFDeriv_comp_left hcd₁ le_rfl,
    ofRealLinearIsometry.toContinuousLinearMap.iteratedFDeriv_comp_left hcd₂ le_rfl]
  have hsub : ofRealLinearIsometry.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ j r₁ x) -
      ofRealLinearIsometry.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ j r₂ x) =
      ofRealLinearIsometry.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ j r₁ x - iteratedFDeriv ℝ j r₂ x) := by
    ext v
    simp
  rw [hsub]
  exact ofRealLinearIsometry.norm_compContinuousMultilinearMap _

end MultiIndexBridges

/-! ### 4. Multi-index partial derivative, Wirtinger, and simultaneous finite-family theorems -/

section Specializations

private theorem tendstoUniformlyOn_realPartDeriv_of_iteratedFDeriv
    {N : ℕ} {U K : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℂ} {g : EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ∀ j : ℕ, ContDiffOn ℝ ∞ (f j) U) (hg : ContDiffOn ℝ ∞ g U) (γ : Fin N → ℕ)
    (hlim : TendstoUniformlyOn (fun j => iteratedFDeriv ℝ (midxAbs γ) (f j))
      (iteratedFDeriv ℝ (midxAbs γ) g) Filter.atTop K) :
    TendstoUniformlyOn (fun j => realPartDeriv γ (f j)) (realPartDeriv γ g) Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  refine (hlim ε hε).mono fun j hj x hx => ?_
  have hjx := hj x hx
  rw [dist_comm, dist_eq_norm] at hjx
  rw [dist_comm, dist_eq_norm]
  have hsub := norm_realPartDeriv_sub_le γ ((hf j).of_le (by simp))
    (hg.of_le (by simp)) hU (hKU hx)
  exact hsub.trans_lt hjx

private theorem tendstoUniformlyOn_wirt_of_iteratedFDeriv
    {n : ℕ} {U K : Set (Cn n)} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℕ → Cn n → ℂ} {g : Cn n → ℂ}
    (hf : ∀ j : ℕ, ContDiffOn ℝ ∞ (f j) U) (hg : ContDiffOn ℝ ∞ g U) (α β : Fin n → ℕ)
    (hlim : TendstoUniformlyOn (fun j => iteratedFDeriv ℝ (midxAbs α + midxAbs β) (f j))
      (iteratedFDeriv ℝ (midxAbs α + midxAbs β) g) Filter.atTop K) :
    TendstoUniformlyOn (fun j => wirt α β (f j)) (wirt α β g) Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  refine (hlim ε hε).mono fun j hj z hz => ?_
  have hjz := hj z hz
  rw [dist_comm, dist_eq_norm] at hjz
  rw [dist_comm, dist_eq_norm]
  have hsub := norm_wirt_sub_le α β ((hf j).of_le (by simp))
    (hg.of_le (by simp)) hU (hKU hz)
  exact hsub.trans_lt hjz

private theorem tendstoUniformlyOn_cnRealPartDeriv_of_iteratedFDeriv
    {n : ℕ} {U K : Set (Cn n)} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℕ → Cn n → ℂ} {g : Cn n → ℂ}
    (hf : ∀ j : ℕ, ContDiffOn ℝ ∞ (f j) U) (hg : ContDiffOn ℝ ∞ g U) (γ : Fin n ⊕ Fin n → ℕ)
    (hlim : TendstoUniformlyOn (fun j => iteratedFDeriv ℝ (midxAbs γ) (f j))
      (iteratedFDeriv ℝ (midxAbs γ) g) Filter.atTop K) :
    TendstoUniformlyOn (fun j => cnRealPartDeriv γ (f j)) (cnRealPartDeriv γ g) Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  refine (hlim ε hε).mono fun j hj z hz => ?_
  have hjz := hj z hz
  rw [dist_comm, dist_eq_norm] at hjz
  rw [dist_comm, dist_eq_norm]
  have hsub := norm_cnRealPartDeriv_sub_le γ ((hf j).of_le (by simp))
    (hg.of_le (by simp)) hU (hKU hz)
  exact hsub.trans_lt hjz

private theorem realPartDeriv_iteratedFDeriv_bound
    {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ∀ k : ℕ, ContDiffOn ℝ ∞ (f k) U)
    (hbound : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
      ∀ γ : Fin N → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖realPartDeriv γ (f k) x‖ ≤ C) :
    ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ C := by
  intro K hK hKU m
  classical
  choose C hC using fun γ : Fin N → ℕ => hbound K hK hKU γ
  let M : ℝ := ((midxEq (Fin N) m).sup fun γ => Real.toNNReal (max (C γ) 0) : NNReal)
  refine ⟨(N : ℝ) ^ m * M, fun k x hx => ?_⟩
  refine norm_iteratedFDeriv_le_realPartDeriv ((hf k).of_le (by simp)) hU (hKU hx)
    (NNReal.coe_nonneg _) fun γ hγ => ?_
  exact (hC γ k x hx).trans (finset_sup_bound (midxEq (Fin N) m) C (mem_midxEq.mpr hγ))

private theorem wirt_iteratedFDeriv_bound
    {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {f : ℕ → Cn n → ℂ}
    (hf : ∀ k : ℕ, ContDiffOn ℝ ∞ (f k) U)
    (hbound : ∀ K : Set (Cn n), IsCompact K → K ⊆ U →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖wirt α β (f k) z‖ ≤ C) :
    ∀ K : Set (Cn n), IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (f k) z‖ ≤ C := by
  intro K hK hKU m
  classical
  choose C hC using fun p : (Fin n → ℕ) × (Fin n → ℕ) => hbound K hK hKU p.1 p.2
  let M : ℝ := ((biMidxEq n m).sup fun p => Real.toNNReal (max (C p) 0) : NNReal)
  refine ⟨(2 * n : ℝ) ^ m * M, fun k z hz => ?_⟩
  refine norm_iteratedFDeriv_le_wirt ((hf k).of_le (by simp)) hU (hKU hz)
    (NNReal.coe_nonneg _) fun α β hαβ => ?_
  exact (hC (α, β) k z hz).trans (finset_sup_bound (biMidxEq n m) C (mem_biMidxEq.mpr hαβ))

/-- Multi-index partial derivative (`realPartDeriv`) form of smooth Arzelà–Ascoli on open
`U ⊆ EuclideanSpace ℝ (Fin N)`. -/
theorem exists_subseq_contDiffOn_realPartDeriv
    {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ∀ k : ℕ, ContDiffOn ℝ ∞ (f k) U)
    (hbound : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
      ∀ γ : Fin N → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖realPartDeriv γ (f k) x‖ ≤ C) :
    ∃ (g : EuclideanSpace ℝ (Fin N) → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiffOn ℝ ∞ g U ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
        ∀ γ : Fin N → ℕ,
          TendstoUniformlyOn (fun j => realPartDeriv γ (f (φ j)))
            (realPartDeriv γ g) Filter.atTop K := by
  obtain ⟨g, φ, hφ_mono, hg_sm, hlim⟩ :=
    exists_subseq_contDiffOn_iteratedFDeriv hU hf (realPartDeriv_iteratedFDeriv_bound hU hf hbound)
  exact ⟨g, φ, hφ_mono, hg_sm, fun K hK hKU γ =>
    tendstoUniformlyOn_realPartDeriv_of_iteratedFDeriv hU hKU (fun j => hf (φ j)) hg_sm γ
      (hlim K hK hKU (midxAbs γ))⟩

/-- Simultaneous finite-family (`[Fintype ι]`) multi-index partial derivative (`realPartDeriv`)
form of smooth Arzelà–Ascoli on open `U ⊆ EuclideanSpace ℝ (Fin N)`. -/
theorem exists_subseq_contDiffOn_realPartDeriv_family
    {ι : Type*} [Fintype ι] {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {f : ι → ℕ → EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ∀ (i : ι) (k : ℕ), ContDiffOn ℝ ∞ (f i k) U)
    (hbound : ∀ (i : ι) (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U →
      ∀ γ : Fin N → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖realPartDeriv γ (f i k) x‖ ≤ C) :
    ∃ (g : ι → EuclideanSpace ℝ (Fin N) → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i : ι, ContDiffOn ℝ ∞ (g i) U) ∧
      ∀ (i : ι) (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U →
        ∀ γ : Fin N → ℕ,
          TendstoUniformlyOn (fun j => realPartDeriv γ (f i (φ j)))
            (realPartDeriv γ (g i)) Filter.atTop K := by
  obtain ⟨g, φ, hφ_mono, hg_sm, hlim⟩ :=
    exists_subseq_contDiffOn_iteratedFDeriv_family hU hf
      (fun i => realPartDeriv_iteratedFDeriv_bound hU (hf i) (hbound i))
  exact ⟨g, φ, hφ_mono, hg_sm, fun i K hK hKU γ =>
    tendstoUniformlyOn_realPartDeriv_of_iteratedFDeriv hU hKU (fun j => hf i (φ j)) (hg_sm i) γ
      (hlim i K hK hKU (midxAbs γ))⟩

/-- Wirtinger (`wirt α β`) form of smooth Arzelà–Ascoli on open `U ⊆ Cn n`. -/
theorem exists_subseq_contDiffOn_wirt
    {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {f : ℕ → Cn n → ℂ}
    (hf : ∀ k : ℕ, ContDiffOn ℝ ∞ (f k) U)
    (hbound : ∀ K : Set (Cn n), IsCompact K → K ⊆ U →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖wirt α β (f k) z‖ ≤ C) :
    ∃ (g : Cn n → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiffOn ℝ ∞ g U ∧
      ∀ K : Set (Cn n), IsCompact K → K ⊆ U →
        ∀ α β : Fin n → ℕ,
          TendstoUniformlyOn (fun j => wirt α β (f (φ j))) (wirt α β g) Filter.atTop K := by
  obtain ⟨g, φ, hφ_mono, hg_sm, hlim⟩ :=
    exists_subseq_contDiffOn_iteratedFDeriv hU hf (wirt_iteratedFDeriv_bound hU hf hbound)
  exact ⟨g, φ, hφ_mono, hg_sm, fun K hK hKU α β =>
    tendstoUniformlyOn_wirt_of_iteratedFDeriv hU hKU (fun j => hf (φ j)) hg_sm α β
      (hlim K hK hKU (midxAbs α + midxAbs β))⟩

/-- Simultaneous finite-family (`[Fintype ι]`) Wirtinger (`wirt α β`) form on open `U ⊆ Cn n`. -/
theorem exists_subseq_contDiffOn_wirt_family
    {ι : Type*} [Fintype ι] {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : ι → ℕ → Cn n → ℂ}
    (hf : ∀ (i : ι) (k : ℕ), ContDiffOn ℝ ∞ (f i k) U)
    (hbound : ∀ (i : ι) (K : Set (Cn n)), IsCompact K → K ⊆ U →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖wirt α β (f i k) z‖ ≤ C) :
    ∃ (g : ι → Cn n → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i : ι, ContDiffOn ℝ ∞ (g i) U) ∧
      ∀ (i : ι) (K : Set (Cn n)), IsCompact K → K ⊆ U →
        ∀ α β : Fin n → ℕ,
          TendstoUniformlyOn (fun j => wirt α β (f i (φ j)))
            (wirt α β (g i)) Filter.atTop K := by
  obtain ⟨g, φ, hφ_mono, hg_sm, hlim⟩ :=
    exists_subseq_contDiffOn_iteratedFDeriv_family hU hf
      (fun i => wirt_iteratedFDeriv_bound hU (hf i) (hbound i))
  exact ⟨g, φ, hφ_mono, hg_sm, fun i K hK hKU α β =>
    tendstoUniformlyOn_wirt_of_iteratedFDeriv hU hKU (fun j => hf i (φ j)) (hg_sm i) α β
      (hlim i K hK hKU (midxAbs α + midxAbs β))⟩

/-- Simultaneous finite families of real-valued (`s : ι₁ → ℕ → Cn n → ℝ`) and complex-valued
(`b : ι₂ → ℕ → Cn n → ℂ`) functions under Wirtinger (`wirt α β`) bounds on open `U ⊆ Cn n`. -/
theorem exists_subseq_contDiffOn_wirt_real_cplx_family
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {s : ι₁ → ℕ → Cn n → ℝ} {b : ι₂ → ℕ → Cn n → ℂ}
    (hs : ∀ (i : ι₁) (k : ℕ), ContDiffOn ℝ ∞ (s i k) U)
    (hb : ∀ (a : ι₂) (k : ℕ), ContDiffOn ℝ ∞ (b a k) U)
    (hbound_s : ∀ (i : ι₁) (K : Set (Cn n)), IsCompact K → K ⊆ U →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖wirt α β (cplx (s i k)) z‖ ≤ C)
    (hbound_b : ∀ (a : ι₂) (K : Set (Cn n)), IsCompact K → K ⊆ U →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖wirt α β (b a k) z‖ ≤ C) :
    ∃ (S : ι₁ → Cn n → ℝ) (B : ι₂ → Cn n → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i : ι₁, ContDiffOn ℝ ∞ (S i) U) ∧
      (∀ a : ι₂, ContDiffOn ℝ ∞ (B a) U) ∧
      (∀ (i : ι₁) (K : Set (Cn n)), IsCompact K → K ⊆ U →
        ∀ α β : Fin n → ℕ,
          TendstoUniformlyOn (fun j => wirt α β (cplx (s i (φ j))))
            (wirt α β (cplx (S i))) Filter.atTop K) ∧
      (∀ (a : ι₂) (K : Set (Cn n)), IsCompact K → K ⊆ U →
        ∀ α β : Fin n → ℕ,
          TendstoUniformlyOn (fun j => wirt α β (b a (φ j)))
            (wirt α β (B a)) Filter.atTop K) := by
  have hbound_s_it : ∀ (i : ι₁) (K : Set (Cn n)), IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (s i k) z‖ ≤ C := by
    intro i K hK hKU m
    obtain ⟨C, hC⟩ := wirt_iteratedFDeriv_bound hU (fun k => (hs i k).cplx) (hbound_s i) K hK hKU m
    refine ⟨C, fun k z hz => ?_⟩
    rw [norm_iteratedFDeriv_real_eq_cplx m ((hs i k).of_le (by simp)) hU (hKU hz)]
    exact hC k z hz
  have hbound_b_it : ∀ (a : ι₂) (K : Set (Cn n)), IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (b a k) z‖ ≤ C :=
    fun a => wirt_iteratedFDeriv_bound hU (hb a) (hbound_b a)
  obtain ⟨S, B, φ, hφ_mono, hS_sm, hB_sm, hlim_s, hlim_b⟩ :=
    exists_subseq_contDiffOn_iteratedFDeriv_real_cplx_family hU hs hb hbound_s_it hbound_b_it
  refine ⟨S, B, φ, hφ_mono, hS_sm, hB_sm, fun i K hK hKU α β => ?_,
    fun a K hK hKU α β => ?_⟩
  · refine tendstoUniformlyOn_wirt_of_iteratedFDeriv hU hKU (fun j => (hs i (φ j)).cplx)
      (hS_sm i).cplx α β ?_
    have hm := hlim_s i K hK hKU (midxAbs α + midxAbs β)
    rw [Metric.tendstoUniformlyOn_iff] at hm ⊢
    intro ε hε
    refine (hm ε hε).mono fun j hj z hz => ?_
    have hjz := hj z hz
    rw [dist_comm, dist_eq_norm] at hjz
    rw [dist_comm, dist_eq_norm,
      norm_iteratedFDeriv_cplx_sub_eq (midxAbs α + midxAbs β)
        ((hs i (φ j)).of_le (by simp)) ((hS_sm i).of_le (by simp)) hU (hKU hz)]
    exact hjz
  · exact tendstoUniformlyOn_wirt_of_iteratedFDeriv hU hKU (fun j => hb a (φ j)) (hB_sm a) α β
      (hlim_b a K hK hKU (midxAbs α + midxAbs β))

/-- Real-coordinate (`cnRealPartDeriv γ`) form of smooth Arzelà–Ascoli on open `U ⊆ Cn n`. -/
theorem exists_subseq_contDiffOn_cnRealPartDeriv
    {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {f : ℕ → Cn n → ℂ}
    (hf : ∀ k : ℕ, ContDiffOn ℝ ∞ (f k) U)
    (hbound : ∀ K : Set (Cn n), IsCompact K → K ⊆ U →
      ∀ γ : Fin n ⊕ Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖cnRealPartDeriv γ (f k) z‖ ≤ C) :
    ∃ (g : Cn n → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiffOn ℝ ∞ g U ∧
      ∀ K : Set (Cn n), IsCompact K → K ⊆ U →
        ∀ γ : Fin n ⊕ Fin n → ℕ,
          TendstoUniformlyOn (fun j => cnRealPartDeriv γ (f (φ j)))
            (cnRealPartDeriv γ g) Filter.atTop K := by
  have hbound_it : ∀ K : Set (Cn n), IsCompact K → K ⊆ U → ∀ m : ℕ,
      ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (f k) z‖ ≤ C := by
    intro K hK hKU m
    classical
    choose C hC using fun γ : Fin n ⊕ Fin n → ℕ => hbound K hK hKU γ
    let M : ℝ := ((midxEq (Fin n ⊕ Fin n) m).sup fun γ => Real.toNNReal (max (C γ) 0) : NNReal)
    refine ⟨(2 * n : ℝ) ^ m * M, fun k z hz => ?_⟩
    refine norm_iteratedFDeriv_le_cnRealPartDeriv ((hf k).of_le (by simp)) hU (hKU hz)
      (NNReal.coe_nonneg _) fun γ hγ => ?_
    exact (hC γ k z hz).trans (finset_sup_bound (midxEq (Fin n ⊕ Fin n) m) C (mem_midxEq.mpr hγ))
  obtain ⟨g, φ, hφ_mono, hg_sm, hlim⟩ := exists_subseq_contDiffOn_iteratedFDeriv hU hf hbound_it
  exact ⟨g, φ, hφ_mono, hg_sm, fun K hK hKU γ =>
    tendstoUniformlyOn_cnRealPartDeriv_of_iteratedFDeriv hU hKU (fun j => hf (φ j)) hg_sm γ
      (hlim K hK hKU (midxAbs γ))⟩

/-- Uniform convergence of Wirtinger derivatives up to order `T` implies that the `C^T(K)`-difference
supremum `max_{|α|+|β| ≤ T} sup_{z ∈ K} ‖wirt α β (f j - g) z‖` tends to `0`. -/
theorem tendsto_sup_wirt_zero_of_tendstoUniformlyOn
    {n : ℕ} (T : ℕ) {U K : Set (Cn n)} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℕ → Cn n → ℂ} {g : Cn n → ℂ}
    (hf : ∀ j : ℕ, ContDiffOn ℝ (T : ℕ) (f j) U) (hg : ContDiffOn ℝ (T : ℕ) g U)
    (hlim : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T →
      TendstoUniformlyOn (fun j => wirt α β (f j)) (wirt α β g) Filter.atTop K) :
    Filter.Tendsto
      (fun j => (((biMidxLe n T).sup fun p =>
        Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 (fun w => f j w - g w) z‖) '' K)) : NNReal) : ℝ))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_each : ∀ p : biMidxLe n T,
      ∀ᶠ j in Filter.atTop, ∀ z ∈ K, ‖wirt p.1.1 p.1.2 (fun w => f j w - g w) z‖ ≤ ε / 2 := by
    intro ⟨⟨α, β⟩, hp⟩
    have hp' : midxAbs α + midxAbs β ≤ T := mem_biMidxLe.mp hp
    have h1 := Metric.tendstoUniformlyOn_iff.mp (hlim α β hp') (ε / 2) (half_pos hε)
    refine h1.mono fun j hj z hz => ?_
    have hsub := wirt_sub (α := α) (β := β) ((hf j).of_le (by exact_mod_cast hp'))
      (hg.of_le (by exact_mod_cast hp')) hU (hKU hz)
    rw [hsub]
    have hd : dist (wirt α β g z) (wirt α β (f j) z) < ε / 2 := hj z hz
    rw [dist_eq_norm, norm_sub_rev] at hd
    exact hd.le
  have hall : ∀ᶠ j in Filter.atTop,
      ∀ p ∈ biMidxLe n T, ∀ z ∈ K, ‖wirt p.1 p.2 (fun w => f j w - g w) z‖ ≤ ε / 2 := by
    simpa only [Subtype.forall] using Filter.eventually_all.mpr h_each
  refine Filter.eventually_atTop.mp (hall.mono fun j hj => ?_)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
  have hle : ((biMidxLe n T).sup fun p =>
      Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 (fun w => f j w - g w) z‖) '' K))) ≤
      Real.toNNReal (ε / 2) := by
    rw [Finset.sup_le_iff]
    intro p hp
    apply Real.toNNReal_le_toNNReal
    rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · simp only [Set.image_empty, Real.sSup_empty]
      positivity
    · refine csSup_le ⟨_, ⟨z₀, hz₀, rfl⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hj p hp z hz
  have hcoe : (((biMidxLe n T).sup fun p =>
      Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 (fun w => f j w - g w) z‖) '' K)) : NNReal) : ℝ) ≤
      ε / 2 := by
    have h1 : (((biMidxLe n T).sup fun p =>
        Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 (fun w => f j w - g w) z‖) '' K)) : NNReal) : ℝ) ≤
        (Real.toNNReal (ε / 2) : ℝ) := by exact_mod_cast hle
    rwa [Real.coe_toNNReal _ (half_pos hε).le] at h1
  linarith

/-- Real-valued companion to `tendsto_sup_wirt_zero_of_tendstoUniformlyOn` matching
`fullCTnormScalar T K (cplx (f j - g))` directly. -/
theorem tendsto_sup_wirt_real_zero_of_tendstoUniformlyOn
    {n : ℕ} (T : ℕ) {U K : Set (Cn n)} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℕ → Cn n → ℝ} {g : Cn n → ℝ}
    (hf : ∀ j : ℕ, ContDiffOn ℝ (T : ℕ) (f j) U) (hg : ContDiffOn ℝ (T : ℕ) g U)
    (hlim : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T →
      TendstoUniformlyOn (fun j => wirt α β (cplx (f j))) (wirt α β (cplx g)) Filter.atTop K) :
    Filter.Tendsto
      (fun j => (((biMidxLe n T).sup fun p =>
        Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 (cplx (f j - g)) z‖) '' K)) : NNReal) : ℝ))
      Filter.atTop (𝓝 0) := by
  have h1 := tendsto_sup_wirt_zero_of_tendstoUniformlyOn T hU hKU
    (fun j => (hf j).cplx) hg.cplx hlim
  have heq : ∀ j : ℕ, (fun w => cplx (f j) w - cplx g w) = cplx (f j - g) := fun j => by
    ext w
    simp [cplx]
  simpa only [heq] using h1

end Specializations

end Catlin.Standard.Calculus.ArzelaAscoliSmooth
