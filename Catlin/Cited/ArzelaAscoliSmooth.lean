import Catlin.Standard.Calculus.ArzelaAscoliSmooth

/-!
# Arzelà–Ascoli, $C^\infty_{\mathrm{loc}}$ diagonal form (leaf `found:arzela-ascoli-smooth`)

Canonical formalization of textbook leaf `found:arzela-ascoli-smooth` (W. Rudin, *Functional
Analysis*, 2nd ed., Thm. 1.46 & §1.46; L. Hörmander, *The Analysis of Linear Partial Differential
Operators I*, Thm. 1.1.1) in `Catlin.Cited.arzelaAscoliSmooth`, backed by
`Catlin.Standard.Calculus.ArzelaAscoliSmooth` (`0 sorry`, `0` custom axioms).

* `Catlin.Cited.arzelaAscoliSmooth` (the blueprint leaf declaration): states both the
  single-sequence and simultaneous finite-family `C^∞_loc` Arzelà–Ascoli diagonal compactness
  theorems on arbitrary open subsets `U ⊆ EuclideanSpace ℝ (Fin N)` in terms of multi-index
  partial derivatives `realPartDeriv`.
* Companion projections and adapters:
  - `arzelaAscoliSmooth_single`, `arzelaAscoliSmooth_finite`, `arzelaAscoliSmooth_family` (`Fintype`);
  - `arzelaAscoliSmooth_finDim`, `arzelaAscoliSmooth_finDim_family`,
    `arzelaAscoliSmooth_finDim_real_cplx_family`: general finite-dimensional real normed-space
    `iteratedFDeriv` forms;
  - `arzelaAscoliSmooth_cn_wirt`, `arzelaAscoliSmooth_cn_wirt_family`,
    `arzelaAscoliSmooth_cn_real_cplx_family`, `arzelaAscoliSmooth_cn_real_vec_family`,
    `arzelaAscoliSmooth_cn_realPartDeriv`, `arzelaAscoliSmooth_tendsto_sup_wirt_zero`,
    `arzelaAscoliSmooth_tendsto_sup_wirt_real_zero`: `ℂ^n` Wirtinger and real-coordinate variants
    tailored for downstream `Catlin.C87.W7b.prop72Class`.
-/

set_option autoImplicit false

open scoped ContDiff Topology ComplexConjugate
open Filter Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:arzela-ascoli-smooth] Arzelà–Ascoli, `C^∞_loc` diagonal form:
Let `U ⊆ ℝ^N` (`EuclideanSpace ℝ (Fin N)`) be open and let `(f_k)` be a sequence in `C^∞(U; ℂ)`
such that for every compact `K ⊆ U` and every multi-index `γ : Fin N → ℕ` there exists `C(K, γ)`
with `‖∂^γ f_k(x)‖ ≤ C(K, γ)` for all `k` and `x ∈ K`. Then there exist a subsequence `(f_{φ j})`
and `g ∈ C^∞(U; ℂ)` such that `∂^γ f_{φ j} → ∂^γ g` uniformly on every compact `K ⊆ U`, for every
`γ`. The same holds for any finite family of sequences simultaneously.
Reference: W. Rudin, *Functional Analysis*, 2nd ed., Thm. 1.46 & §1.46; L. Hörmander,
*The Analysis of Linear Partial Differential Operators I*, Thm. 1.1.1. -/
theorem arzelaAscoliSmooth :
    (∀ {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
      ∀ {f : ℕ → EuclideanSpace ℝ (Fin N) → ℂ},
        (∀ k : ℕ, ContDiffOn ℝ ∞ (f k) U) →
        (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
          ∀ γ : Fin N → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖realPartDeriv γ (f k) x‖ ≤ C) →
        ∃ (g : EuclideanSpace ℝ (Fin N) → ℂ) (φ : ℕ → ℕ),
          StrictMono φ ∧
          ContDiffOn ℝ ∞ g U ∧
          ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
            ∀ γ : Fin N → ℕ,
              TendstoUniformlyOn (fun j => realPartDeriv γ (f (φ j)))
                (realPartDeriv γ g) Filter.atTop K) ∧
    (∀ {N d : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
      ∀ {f : Fin d → ℕ → EuclideanSpace ℝ (Fin N) → ℂ},
        (∀ (i : Fin d) (k : ℕ), ContDiffOn ℝ ∞ (f i k) U) →
        (∀ (i : Fin d) (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U →
          ∀ γ : Fin N → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖realPartDeriv γ (f i k) x‖ ≤ C) →
        ∃ (g : Fin d → EuclideanSpace ℝ (Fin N) → ℂ) (φ : ℕ → ℕ),
          StrictMono φ ∧
          (∀ i : Fin d, ContDiffOn ℝ ∞ (g i) U) ∧
          ∀ (i : Fin d) (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U →
            ∀ γ : Fin N → ℕ,
              TendstoUniformlyOn (fun j => realPartDeriv γ (f i (φ j)))
                (realPartDeriv γ (g i)) Filter.atTop K) := by
  refine ⟨?_, ?_⟩
  · intro N U hU f hf hbound
    exact Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_realPartDeriv hU hf hbound
  · intro N d U hU f hf hbound
    exact Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_realPartDeriv_family hU hf hbound

/-! ### Projection corollaries and general / Wirtinger / `Prop72Class` adapters -/

/-- Single-sequence projection of `Catlin.Cited.arzelaAscoliSmooth`. -/
theorem arzelaAscoliSmooth_single {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℂ} (hf : ∀ k : ℕ, ContDiffOn ℝ ∞ (f k) U)
    (hbound : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
      ∀ γ : Fin N → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖realPartDeriv γ (f k) x‖ ≤ C) :
    ∃ (g : EuclideanSpace ℝ (Fin N) → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiffOn ℝ ∞ g U ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
        ∀ γ : Fin N → ℕ,
          TendstoUniformlyOn (fun j => realPartDeriv γ (f (φ j)))
            (realPartDeriv γ g) Filter.atTop K :=
  arzelaAscoliSmooth.1 hU hf hbound

/-- Finite-family (`Fin d`) projection of `Catlin.Cited.arzelaAscoliSmooth`. -/
theorem arzelaAscoliSmooth_finite {N d : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {f : Fin d → ℕ → EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ∀ (i : Fin d) (k : ℕ), ContDiffOn ℝ ∞ (f i k) U)
    (hbound : ∀ (i : Fin d) (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U →
      ∀ γ : Fin N → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ K, ‖realPartDeriv γ (f i k) x‖ ≤ C) :
    ∃ (g : Fin d → EuclideanSpace ℝ (Fin N) → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i : Fin d, ContDiffOn ℝ ∞ (g i) U) ∧
      ∀ (i : Fin d) (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U →
        ∀ γ : Fin N → ℕ,
          TendstoUniformlyOn (fun j => realPartDeriv γ (f i (φ j)))
            (realPartDeriv γ (g i)) Filter.atTop K :=
  arzelaAscoliSmooth.2 hU hf hbound

/-- Arbitrary `[Fintype ι]` finite-family multi-index partial derivative (`realPartDeriv`) form on
open `U ⊆ EuclideanSpace ℝ (Fin N)`. -/
theorem arzelaAscoliSmooth_family {ι : Type*} [Fintype ι] {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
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
            (realPartDeriv γ (g i)) Filter.atTop K :=
  Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_realPartDeriv_family hU hf hbound

/-- General finite-dimensional normed-space `iteratedFDeriv` form of `C^∞_loc` Arzelà–Ascoli. -/
theorem arzelaAscoliSmooth_finDim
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
          (iteratedFDeriv ℝ m g) Filter.atTop K :=
  Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_iteratedFDeriv hU hf hbound

/-- Simultaneous finite-family `[Fintype ι]` `iteratedFDeriv` form on finite-dimensional normed
spaces. -/
theorem arzelaAscoliSmooth_finDim_family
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
          (iteratedFDeriv ℝ m (g i)) Filter.atTop K :=
  Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_iteratedFDeriv_family hU hf hbound

/-- Simultaneous finite-family `iteratedFDeriv` form for real- and complex-valued functions. -/
theorem arzelaAscoliSmooth_finDim_real_cplx_family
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
          (iteratedFDeriv ℝ m (B a)) Filter.atTop K) :=
  Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_iteratedFDeriv_real_cplx_family
    hU hs hb hbound_s hbound_b

/-- Wirtinger (`wirt α β`) single-sequence form on open `U ⊆ Cn n`. -/
theorem arzelaAscoliSmooth_cn_wirt
    {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {f : ℕ → Cn n → ℂ}
    (hf : ∀ k : ℕ, ContDiffOn ℝ ∞ (f k) U)
    (hbound : ∀ K : Set (Cn n), IsCompact K → K ⊆ U →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖wirt α β (f k) z‖ ≤ C) :
    ∃ (g : Cn n → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiffOn ℝ ∞ g U ∧
      ∀ K : Set (Cn n), IsCompact K → K ⊆ U →
        ∀ α β : Fin n → ℕ,
          TendstoUniformlyOn (fun j => wirt α β (f (φ j))) (wirt α β g) Filter.atTop K :=
  Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_wirt hU hf hbound

/-- Simultaneous finite-family (`[Fintype ι]`) Wirtinger (`wirt α β`) form on open `U ⊆ Cn n`. -/
theorem arzelaAscoliSmooth_cn_wirt_family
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
            (wirt α β (g i)) Filter.atTop K :=
  Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_wirt_family hU hf hbound

/-- Simultaneous real-valued and complex-valued finite families on `U ⊆ Cn n` under Wirtinger
derivative bounds (tailored for `Catlin.C87.W7b.prop72Class`). -/
theorem arzelaAscoliSmooth_cn_real_cplx_family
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
            (wirt α β (B a)) Filter.atTop K) :=
  Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_wirt_real_cplx_family
    hU hs hb hbound_s hbound_b

/-- Simultaneous real-valued functions `s : ι₁ → ℕ → Cn n → ℝ` and `ℂ^n`-valued vector fields
`L : ι₂ → ℕ → Cn n → Cn n` on open `U ⊆ Cn n` under Wirtinger derivative bounds (direct
adapter for `RescaledClass` in `Catlin.C87.W7b.prop72Class`). -/
theorem arzelaAscoliSmooth_cn_real_vec_family
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {s : ι₁ → ℕ → Cn n → ℝ} {L : ι₂ → ℕ → Cn n → Cn n}
    (hs : ∀ (i : ι₁) (k : ℕ), ContDiffOn ℝ ∞ (s i k) U)
    (hL : ∀ (a : ι₂) (k : ℕ), ContDiffOn ℝ ∞ (L a k) U)
    (hbound_s : ∀ (i : ι₁) (K : Set (Cn n)), IsCompact K → K ⊆ U →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖wirt α β (cplx (s i k)) z‖ ≤ C)
    (hbound_L : ∀ (a : ι₂) (m : Fin n) (K : Set (Cn n)), IsCompact K → K ⊆ U →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖wirt α β (fun z => L a k z m) z‖ ≤ C) :
    ∃ (S : ι₁ → Cn n → ℝ) (L_lim : ι₂ → Cn n → Cn n) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i : ι₁, ContDiffOn ℝ ∞ (S i) U) ∧
      (∀ a : ι₂, ContDiffOn ℝ ∞ (L_lim a) U) ∧
      (∀ (i : ι₁) (K : Set (Cn n)), IsCompact K → K ⊆ U →
        ∀ α β : Fin n → ℕ,
          TendstoUniformlyOn (fun j => wirt α β (cplx (s i (φ j))))
            (wirt α β (cplx (S i))) Filter.atTop K) ∧
      (∀ (a : ι₂) (m : Fin n) (K : Set (Cn n)), IsCompact K → K ⊆ U →
        ∀ α β : Fin n → ℕ,
          TendstoUniformlyOn (fun j => wirt α β (fun z => L a (φ j) z m))
            (wirt α β (fun z => L_lim a z m)) Filter.atTop K) := by
  let b : ι₂ × Fin n → ℕ → Cn n → ℂ := fun p k z => L p.1 k z p.2
  have hb : ∀ (p : ι₂ × Fin n) (k : ℕ), ContDiffOn ℝ ∞ (b p k) U := fun p k =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (hL p.1 k)) p.2
  have hbound_b : ∀ (p : ι₂ × Fin n) (K : Set (Cn n)), IsCompact K → K ⊆ U →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ K, ‖wirt α β (b p k) z‖ ≤ C :=
    fun p => hbound_L p.1 p.2
  obtain ⟨S, B, φ, hφ_mono, hS_sm, hB_sm, hlim_s, hlim_b⟩ :=
    arzelaAscoliSmooth_cn_real_cplx_family hU hs hb hbound_s hbound_b
  let L_lim : ι₂ → Cn n → Cn n := fun a z => Cn.mk fun m => B (a, m) z
  refine ⟨S, L_lim, φ, hφ_mono, hS_sm, fun a => (contDiffOn_piLp (𝕜 := ℝ) 2).mpr fun m => hB_sm (a, m),
    hlim_s, fun a m => hlim_b (a, m)⟩

/-- Real-coordinate (`cnRealPartDeriv γ`) form on open `U ⊆ Cn n`. -/
theorem arzelaAscoliSmooth_cn_realPartDeriv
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
            (cnRealPartDeriv γ g) Filter.atTop K :=
  Standard.Calculus.ArzelaAscoliSmooth.exists_subseq_contDiffOn_cnRealPartDeriv hU hf hbound

/-- Uniform convergence of Wirtinger derivatives up to order `T` implies that the `C^T(K)`-difference
supremum `max_{|α|+|β| ≤ T} sup_{z ∈ K} ‖wirt α β (f j - g) z‖` tends to `0`. -/
theorem arzelaAscoliSmooth_tendsto_sup_wirt_zero
    {n : ℕ} (T : ℕ) {U K : Set (Cn n)} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℕ → Cn n → ℂ} {g : Cn n → ℂ}
    (hf : ∀ j : ℕ, ContDiffOn ℝ (T : ℕ) (f j) U) (hg : ContDiffOn ℝ (T : ℕ) g U)
    (hlim : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T →
      TendstoUniformlyOn (fun j => wirt α β (f j)) (wirt α β g) Filter.atTop K) :
    Filter.Tendsto
      (fun j => (((biMidxLe n T).sup fun p =>
        Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 (fun w => f j w - g w) z‖) '' K)) : NNReal) : ℝ))
      Filter.atTop (𝓝 0) :=
  Standard.Calculus.ArzelaAscoliSmooth.tendsto_sup_wirt_zero_of_tendstoUniformlyOn
    T hU hKU hf hg hlim

/-- Real-valued companion to `arzelaAscoliSmooth_tendsto_sup_wirt_zero` matching
`fullCTnormScalar T K (cplx (f j - g))` directly. -/
theorem arzelaAscoliSmooth_tendsto_sup_wirt_real_zero
    {n : ℕ} (T : ℕ) {U K : Set (Cn n)} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℕ → Cn n → ℝ} {g : Cn n → ℝ}
    (hf : ∀ j : ℕ, ContDiffOn ℝ (T : ℕ) (f j) U) (hg : ContDiffOn ℝ (T : ℕ) g U)
    (hlim : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T →
      TendstoUniformlyOn (fun j => wirt α β (cplx (f j))) (wirt α β (cplx g)) Filter.atTop K) :
    Filter.Tendsto
      (fun j => (((biMidxLe n T).sup fun p =>
        Real.toNNReal (sSup ((fun z => ‖wirt p.1 p.2 (cplx (f j - g)) z‖) '' K)) : NNReal) : ℝ))
      Filter.atTop (𝓝 0) :=
  Standard.Calculus.ArzelaAscoliSmooth.tendsto_sup_wirt_real_zero_of_tendstoUniformlyOn
    T hU hKU hf hg hlim

end Catlin.Cited
