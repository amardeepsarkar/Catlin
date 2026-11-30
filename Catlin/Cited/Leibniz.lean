import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.Cited.Leibniz

Leibniz rule, derivation properties, commutation, and complex conjugation for Wirtinger
derivatives on `ℂⁿ` (blueprint leaf `found:leibniz`, Chapter W1), derived from the general `C^k`
Wirtinger calculus in `Catlin.Standard.Holomorphic.Leibniz`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Cited

/-- [found:leibniz] Leibniz rule, derivation rules, commutation, and conjugation for Wirtinger
derivatives on `ℂⁿ`.
1. Multi-index Leibniz rule: for `f, g` smooth near `x` (in particular near `0 ∈ ℂⁿ`) and
   `α, β : Fin n → ℕ`,
   `D^α D̄^β (f * g) x = ∑_{μ ≤ α} ∑_{ν ≤ β} α.choose(μ) β.choose(ν) D^μ D̄^ν f x * D^{α-μ} D̄^{β-ν} g x`.
2. First-order derivations: `∂_{z_k}` and `∂_{z̄_k}` are `ℂ`-linear derivations, and any complex
   vector field `Z` satisfies `Z (f * g) = (Z f) g + f (Z g)`.
3. Scalar homogeneity: `∂_{z_k} (c • f) = c * ∂_{z_k} f` and `∂_{z̄_k} (c • f) = c * ∂_{z̄_k} f`.
4. Commutation: `∂_{z_j}` and `∂_{z̄_k}` commute pairwise on `C²` functions.
5. Conjugation: `conj (D^α D̄^β f x) = D^β D̄^α (conj ∘ f) x` for `f` smooth near `x`.
Reference: Hörmander, *The Analysis of Linear Partial Differential Operators I*, (1.1.10). -/
theorem leibniz {n : ℕ} :
    (∀ {x : Cn n} {f g : Cn n → ℂ}, SmoothNear f x → SmoothNear g x → ∀ α β : Fin n → ℕ,
      wirt α β (f * g) x =
        ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
          (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
            wirt μ ν f x * wirt (α - μ) (β - ν) g x) ∧
    (∀ {x : Cn n} {f g : Cn n → ℂ}, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      (∀ k : Fin n,
        dz k (f + g) x = dz k f x + dz k g x ∧
        dzbar k (f + g) x = dzbar k f x + dzbar k g x ∧
        dz k (f * g) x = dz k f x * g x + f x * dz k g x ∧
        dzbar k (f * g) x = dzbar k f x * g x + f x * dzbar k g x) ∧
      (∀ Z : CVField n, Z.apply (f * g) x = Z.apply f x * g x + f x * Z.apply g x)) ∧
    (∀ {x : Cn n} (c : ℂ) (f : Cn n → ℂ) (k : Fin n),
      dz k (c • f) x = c * dz k f x ∧ dzbar k (c • f) x = c * dzbar k f x) ∧
    (∀ {x : Cn n} {f : Cn n → ℂ}, ContDiffAt ℝ 2 f x → ∀ j k : Fin n,
      dz j (dz k f) x = dz k (dz j f) x ∧
      dzbar j (dzbar k f) x = dzbar k (dzbar j f) x ∧
      dz j (dzbar k f) x = dzbar k (dz j f) x) ∧
    (∀ {x : Cn n} {f : Cn n → ℂ}, SmoothNear f x → ∀ α β : Fin n → ℕ,
      conj (wirt α β f x) = wirt β α (fun y => conj (f y)) x) :=
  ⟨fun hf hg α β => wirt_mul α β hf hg,
   fun hf hg =>
     ⟨fun k => ⟨dz_add k hf hg, dzbar_add k hf hg, dz_mul hf hg k, dzbar_mul hf hg k⟩,
      fun Z => Z.apply_mul hf hg⟩,
   fun c f k => ⟨dz_smul k c f _, dzbar_smul k c f _⟩,
   fun hf j k => ⟨dz_comm hf j k, dzbar_comm hf j k, dz_dzbar_comm hf j k⟩,
   fun hf α β => conj_wirt α β hf⟩

/-- Projection (1) of `Catlin.Cited.leibniz`: multi-index Leibniz rule at `x`. -/
theorem leibniz_wirt_mul {n : ℕ} {x : Cn n} {f g : Cn n → ℂ}
    (hf : SmoothNear f x) (hg : SmoothNear g x) (α β : Fin n → ℕ) :
    wirt α β (f * g) x =
      ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
          wirt μ ν f x * wirt (α - μ) (β - ν) g x :=
  leibniz.1 hf hg α β

/-- Germ form of `Catlin.Cited.leibniz_wirt_mul`: equality on a neighbourhood of `x`. -/
theorem leibniz_wirt_mul_eventuallyEq {n : ℕ} {x : Cn n} {f g : Cn n → ℂ}
    (hf : SmoothNear f x) (hg : SmoothNear g x) (α β : Fin n → ℕ) :
    wirt α β (f * g) =ᶠ[nhds x] fun y =>
      ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
          wirt μ ν f y * wirt (α - μ) (β - ν) g y := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  obtain ⟨V, hV, hxV, hgV⟩ := hg
  filter_upwards [(hU.inter hV).mem_nhds ⟨hxU, hxV⟩] with y hy
  exact leibniz.1
    (SmoothNear.of_contDiffOn (hfU.mono Set.inter_subset_left) (hU.inter hV) hy)
    (SmoothNear.of_contDiffOn (hgV.mono Set.inter_subset_right) (hU.inter hV) hy)
    α β

/-- Product rule for `∂_{z_k}` from `Catlin.Cited.leibniz`. -/
theorem leibniz_dz_mul {n : ℕ} {x : Cn n} {f g : Cn n → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    dz k (f * g) x = dz k f x * g x + f x * dz k g x :=
  ((leibniz.2.1 hf hg).1 k).2.2.1

/-- Product rule for `∂_{z̄_k}` from `Catlin.Cited.leibniz`. -/
theorem leibniz_dzbar_mul {n : ℕ} {x : Cn n} {f g : Cn n → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    dzbar k (f * g) x = dzbar k f x * g x + f x * dzbar k g x :=
  ((leibniz.2.1 hf hg).1 k).2.2.2

/-- Product rule for a complex vector field `Z` from `Catlin.Cited.leibniz`. -/
theorem leibniz_cvfield_mul {n : ℕ} {x : Cn n} {f g : Cn n → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (Z : CVField n) :
    Z.apply (f * g) x = Z.apply f x * g x + f x * Z.apply g x :=
  (leibniz.2.1 hf hg).2 Z

/-- Commutation of `∂_{z_j}` and `∂_{z_k}` from `Catlin.Cited.leibniz`. -/
theorem leibniz_dz_comm {n : ℕ} {x : Cn n} {f : Cn n → ℂ} (hf : ContDiffAt ℝ 2 f x)
    (j k : Fin n) :
    dz j (dz k f) x = dz k (dz j f) x :=
  (leibniz.2.2.2.1 hf j k).1

/-- Commutation of `∂_{z̄_j}` and `∂_{z̄_k}` from `Catlin.Cited.leibniz`. -/
theorem leibniz_dzbar_comm {n : ℕ} {x : Cn n} {f : Cn n → ℂ} (hf : ContDiffAt ℝ 2 f x)
    (j k : Fin n) :
    dzbar j (dzbar k f) x = dzbar k (dzbar j f) x :=
  (leibniz.2.2.2.1 hf j k).2.1

/-- Commutation of `∂_{z_j}` and `∂_{z̄_k}` from `Catlin.Cited.leibniz`. -/
theorem leibniz_dz_dzbar_comm {n : ℕ} {x : Cn n} {f : Cn n → ℂ} (hf : ContDiffAt ℝ 2 f x)
    (j k : Fin n) :
    dz j (dzbar k f) x = dzbar k (dz j f) x :=
  (leibniz.2.2.2.1 hf j k).2.2

/-- Conjugation rule `conj (D^α D̄^β f x) = D^β D̄^α (conj ∘ f) x` from `Catlin.Cited.leibniz`. -/
theorem leibniz_conj_wirt {n : ℕ} {x : Cn n} {f : Cn n → ℂ} (hf : SmoothNear f x)
    (α β : Fin n → ℕ) :
    conj (wirt α β f x) = wirt β α (fun y => conj (f y)) x :=
  leibniz.2.2.2.2 hf α β

/-- Symmetric form `D^α D̄^β (conj ∘ f) x = conj (D^β D̄^α f x)` of `leibniz_conj_wirt`. -/
theorem leibniz_wirt_conj {n : ℕ} {x : Cn n} {f : Cn n → ℂ} (hf : SmoothNear f x)
    (α β : Fin n → ℕ) :
    wirt α β (fun y => conj (f y)) x = conj (wirt β α f x) :=
  (leibniz_conj_wirt hf β α).symm

end Catlin.Cited
