import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.Cited.LeibnizWirtinger

Finite-regularity (`C^k(U)`) multi-index Leibniz rule, binomial coefficient sum `2^{|α|+|β|}`, and
complex conjugation for Wirtinger derivatives on open subsets `U ⊆ ℂᴺ` (blueprint leaf
`found:leibniz-wirtinger`, Chapter W7a), derived from the general `C^k` Wirtinger calculus in
`Catlin.Standard.Holomorphic.Leibniz`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Cited

/-- [found:leibniz-wirtinger] Leibniz rule, binomial sum identity, and complex conjugation for
Wirtinger derivatives on `ℂᴺ`.
1. Multi-index Leibniz rule on `C^k(U)`: for an open set `U ⊆ ℂᴺ`, `f, g ∈ C^k(U)` (`k : ℕ∞ω`,
   in particular any finite `k : ℕ` or `∞`), `α, β : Fin N → ℕ` with `|α| + |β| ≤ k`, and `x ∈ U`,
   `D^α D̄^β (f * g) x = ∑_{μ ≤ α} ∑_{κ ≤ β} α.choose(μ) β.choose(κ) D^μ D̄^κ f x * D^{α-μ} D̄^{β-κ} g x`,
   where `midxChoose α μ = ∏ j, (α j).choose (μ j)` (definitionally equal).
2. Binomial sum identity:
   `∑_{μ ≤ α} ∑_{κ ≤ β} α.choose(μ) * β.choose(κ) = 2 ^ (|α| + |β|)`.
3. Complex conjugation on `C^k(U)`: for `f ∈ C^k(U)` and `|α| + |β| ≤ k`,
   `conj (D^α D̄^β f x) = D^β D̄^α (conj ∘ f) x` on `U`.
Reference: Hörmander, *The Analysis of Linear Partial Differential Operators I*, (1.1.10). -/
theorem leibnizWirtinger {N : ℕ} :
    (∀ {U : Set (Cn N)}, IsOpen U →
      ∀ {k : ℕ∞ω} {f g : Cn N → ℂ}, ContDiffOn ℝ k f U → ContDiffOn ℝ k g U →
      ∀ (α β : Fin N → ℕ), ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k →
      ∀ ⦃x : Cn N⦄, x ∈ U →
        wirt α β (f * g) x =
          ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
            (midxChoose α μ : ℂ) * (midxChoose β κ : ℂ) *
              wirt μ κ f x * wirt (α - μ) (β - κ) g x) ∧
    (∀ α β : Fin N → ℕ,
      (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β, midxChoose α μ * midxChoose β κ) =
        2 ^ (midxAbs α + midxAbs β)) ∧
    (∀ {U : Set (Cn N)}, IsOpen U →
      ∀ {k : ℕ∞ω} {f : Cn N → ℂ}, ContDiffOn ℝ k f U →
      ∀ (α β : Fin N → ℕ), ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k →
      ∀ ⦃x : Cn N⦄, x ∈ U →
        conj (wirt α β f x) = wirt β α (fun y => conj (f y)) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU k f g hf hg α β hk x hx
    exact wirt_mul_on α β hf hg hU hk hx
  · intro α β
    exact sum_Iic_midxChoose_mul α β
  · intro U hU k f hf α β hk x hx
    exact conj_wirt_on α β hf hU hk hx

/-! ### Direct projections of `Catlin.Cited.leibnizWirtinger` -/

/-- Projection (1) of `Catlin.Cited.leibnizWirtinger`: `C^k(U)` multi-index Leibniz rule at `x ∈ U`
for `k : ℕ∞ω` with `|α| + |β| ≤ k`. -/
theorem leibnizWirtinger_mul_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f g : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    (α β : Fin N → ℕ) (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : Cn N} (hx : x ∈ U) :
    wirt α β (f * g) x =
      ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β κ : ℂ) *
          wirt μ κ f x * wirt (α - μ) (β - κ) g x :=
  leibnizWirtinger.1 hU hf hg α β hk hx

/-- Finite-order (`k : ℕ`) specialization of `leibnizWirtinger_mul_on` with natural-number bound
`midxAbs α + midxAbs β ≤ k`. -/
theorem leibnizWirtinger_mul_on_nat {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ} {f g : Cn N → ℂ} (hf : ContDiffOn ℝ (k : ℕ) f U) (hg : ContDiffOn ℝ (k : ℕ) g U)
    (α β : Fin N → ℕ) (hk : midxAbs α + midxAbs β ≤ k) {x : Cn N} (hx : x ∈ U) :
    wirt α β (f * g) x =
      ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β κ : ℂ) *
          wirt μ κ f x * wirt (α - μ) (β - κ) g x :=
  leibnizWirtinger_mul_on hU hf hg α β (by exact_mod_cast hk) hx

/-- `Set.EqOn` form of `leibnizWirtinger_mul_on` on an open set `U ⊆ ℂᴺ`. -/
theorem leibnizWirtinger_mul_eqOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f g : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    (α β : Fin N → ℕ) (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) :
    Set.EqOn (wirt α β (f * g))
      (fun x => ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β κ : ℂ) *
          wirt μ κ f x * wirt (α - μ) (β - κ) g x) U :=
  fun _ hx => leibnizWirtinger_mul_on hU hf hg α β hk hx

/-- Germ (`SmoothNear`) specialization of `leibnizWirtinger_mul_on` at `x ∈ ℂᴺ`. -/
theorem leibnizWirtinger_mul {N : ℕ} {x : Cn N} {f g : Cn N → ℂ}
    (hf : SmoothNear f x) (hg : SmoothNear g x) (α β : Fin N → ℕ) :
    wirt α β (f * g) x =
      ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β κ : ℂ) *
          wirt μ κ f x * wirt (α - μ) (β - κ) g x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact leibnizWirtinger_mul_on (hU.inter hV)
    (hfU.mono Set.inter_subset_left) (hgV.mono Set.inter_subset_right) α β (by simp) ⟨hxU, hxV⟩

/-- Projection (2) of `Catlin.Cited.leibnizWirtinger`: multi-index binomial sum identity
`∑_{μ ≤ α} ∑_{κ ≤ β} α.choose(μ) * β.choose(κ) = 2 ^ (|α| + |β|)`. -/
theorem leibnizWirtinger_choose_sum {N : ℕ} (α β : Fin N → ℕ) :
    (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β, midxChoose α μ * midxChoose β κ) =
      2 ^ (midxAbs α + midxAbs β) :=
  leibnizWirtinger.2.1 α β

/-- Semiring-cast form of `leibnizWirtinger_choose_sum` (for `ℝ` or `ℂ` jet norm estimates). -/
theorem leibnizWirtinger_choose_sum_cast {R : Type*} [Semiring R] {N : ℕ}
    (α β : Fin N → ℕ) :
    (∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β, (midxChoose α μ : R) * (midxChoose β κ : R)) =
      (2 : R) ^ (midxAbs α + midxAbs β) := by
  have h := congrArg (Nat.cast : ℕ → R) (leibnizWirtinger_choose_sum α β)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Projection (3) of `Catlin.Cited.leibnizWirtinger`: conjugation rule
`conj (D^α D̄^β f x) = D^β D̄^α (conj ∘ f) x` on `C^k(U)` (`|α| + |β| ≤ k`). -/
theorem leibnizWirtinger_conj_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (α β : Fin N → ℕ) (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : Cn N} (hx : x ∈ U) :
    conj (wirt α β f x) = wirt β α (fun y => conj (f y)) x :=
  leibnizWirtinger.2.2 hU hf α β hk hx

/-- Finite-order (`k : ℕ`) specialization of `leibnizWirtinger_conj_on`. -/
theorem leibnizWirtinger_conj_on_nat {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ} {f : Cn N → ℂ} (hf : ContDiffOn ℝ (k : ℕ) f U)
    (α β : Fin N → ℕ) (hk : midxAbs α + midxAbs β ≤ k)
    {x : Cn N} (hx : x ∈ U) :
    conj (wirt α β f x) = wirt β α (fun y => conj (f y)) x :=
  leibnizWirtinger_conj_on hU hf α β (by exact_mod_cast hk) hx

/-- Symmetric form `D^α D̄^β (conj ∘ f) x = conj (D^β D̄^α f x)` on `C^k(U)`. -/
theorem leibnizWirtinger_wirt_conj_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (α β : Fin N → ℕ) (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : Cn N} (hx : x ∈ U) :
    wirt α β (fun y => conj (f y)) x = conj (wirt β α f x) := by
  have hk' : ((midxAbs β + midxAbs α : ℕ) : ℕ∞ω) ≤ k := by
    rwa [add_comm (midxAbs β) (midxAbs α)]
  exact (leibnizWirtinger_conj_on hU hf β α hk' hx).symm

/-- Germ (`SmoothNear`) conjugation rule `conj (D^α D̄^β f x) = D^β D̄^α (conj ∘ f) x`. -/
theorem leibnizWirtinger_conj {N : ℕ} {x : Cn N} {f : Cn N → ℂ}
    (hf : SmoothNear f x) (α β : Fin N → ℕ) :
    conj (wirt α β f x) = wirt β α (fun y => conj (f y)) x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact leibnizWirtinger_conj_on hU hfU α β (by simp) hxU

/-- Germ (`SmoothNear`) symmetric conjugation rule `D^α D̄^β (conj ∘ f) x = conj (D^β D̄^α f x)`. -/
theorem leibnizWirtinger_wirt_conj {N : ℕ} {x : Cn N} {f : Cn N → ℂ}
    (hf : SmoothNear f x) (α β : Fin N → ℕ) :
    wirt α β (fun y => conj (f y)) x = conj (wirt β α f x) :=
  (leibnizWirtinger_conj hf β α).symm

/-- Norm invariance under conjugation on `C^k(U)`:
`‖D^α D̄^β (conj ∘ f) x‖ = ‖D^β D̄^α f x‖`. -/
theorem leibnizWirtinger_norm_wirt_conj_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (α β : Fin N → ℕ) (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : Cn N} (hx : x ∈ U) :
    ‖wirt α β (fun y => conj (f y)) x‖ = ‖wirt β α f x‖ := by
  rw [leibnizWirtinger_wirt_conj_on hU hf α β hk hx, RCLike.norm_conj]

/-- Germ (`SmoothNear`) norm invariance under conjugation:
`‖D^α D̄^β (conj ∘ f) x‖ = ‖D^β D̄^α f x‖`. -/
theorem leibnizWirtinger_norm_wirt_conj {N : ℕ} {x : Cn N} {f : Cn N → ℂ}
    (hf : SmoothNear f x) (α β : Fin N → ℕ) :
    ‖wirt α β (fun y => conj (f y)) x‖ = ‖wirt β α f x‖ := by
  rw [leibnizWirtinger_wirt_conj hf α β, RCLike.norm_conj]

/-- Real-valued specialization of `leibnizWirtinger_conj_on`: for `r : Cn N → ℝ` in `C^k(U)`
with `|α| + |β| ≤ k`, `conj (D^α D̄^β (cplx r) x) = D^β D̄^α (cplx r) x`. -/
theorem leibnizWirtinger_conj_cplx_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {r : Cn N → ℝ} (hr : ContDiffOn ℝ k r U)
    (α β : Fin N → ℕ) (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : Cn N} (hx : x ∈ U) :
    conj (wirt α β (cplx r) x) = wirt β α (cplx r) x := by
  have h := leibnizWirtinger_conj_on hU hr.cplx α β hk hx
  have hreal : (fun y : Cn N => conj (cplx r y)) = cplx r := by
    funext y; simp [cplx]
  rwa [hreal] at h

/-! ### Downstream jet-bound, vanishing, and reciprocal corollaries -/

/-- Triangle-inequality norm bound for `D^α D̄^β (f * g) x` on `C^k(U)` (`|α| + |β| ≤ k`). -/
theorem leibnizWirtinger_norm_mul_le_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f g : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    (α β : Fin N → ℕ) (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : Cn N} (hx : x ∈ U) :
    ‖wirt α β (f * g) x‖ ≤
      ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
        (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
          ‖wirt μ κ f x‖ * ‖wirt (α - μ) (β - κ) g x‖ := by
  rw [leibnizWirtinger_mul_on hU hf hg α β hk hx]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ => ?_)
  simp only [norm_mul, Complex.norm_natCast]
  exact le_rfl

/-- Germ (`SmoothNear`) triangle-inequality norm bound for `D^α D̄^β (f * g) x`. -/
theorem leibnizWirtinger_norm_mul_le {N : ℕ} {x : Cn N} {f g : Cn N → ℂ}
    (hf : SmoothNear f x) (hg : SmoothNear g x) (α β : Fin N → ℕ) :
    ‖wirt α β (f * g) x‖ ≤
      ∑ μ ∈ Finset.Iic α, ∑ κ ∈ Finset.Iic β,
        (midxChoose α μ : ℝ) * (midxChoose β κ : ℝ) *
          ‖wirt μ κ f x‖ * ‖wirt (α - μ) (β - κ) g x‖ := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact leibnizWirtinger_norm_mul_le_on (hU.inter hV)
    (hfU.mono Set.inter_subset_left) (hgV.mono Set.inter_subset_right) α β (by simp) ⟨hxU, hxV⟩

/-- Vanishing of `D^α D̄^β (f * g) x` when `D^μ D̄^κ f x = 0` for all `μ ≤ α` and `κ ≤ β`. -/
theorem leibnizWirtinger_mul_eq_zero_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f g : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    (α β : Fin N → ℕ) (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : Cn N} (hx : x ∈ U)
    (hvan : ∀ μ ∈ Finset.Iic α, ∀ κ ∈ Finset.Iic β, wirt μ κ f x = 0) :
    wirt α β (f * g) x = 0 := by
  rw [leibnizWirtinger_mul_on hU hf hg α β hk hx]
  refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun κ hκ => ?_
  simp [hvan μ hμ κ hκ]

/-- Germ (`SmoothNear`) vanishing of `D^α D̄^β (f * g) x` when `D^μ D̄^κ f x = 0` for all
`μ ≤ α` and `κ ≤ β`. -/
theorem leibnizWirtinger_mul_eq_zero {N : ℕ} {x : Cn N} {f g : Cn N → ℂ}
    (hf : SmoothNear f x) (hg : SmoothNear g x) (α β : Fin N → ℕ)
    (hvan : ∀ μ ∈ Finset.Iic α, ∀ κ ∈ Finset.Iic β, wirt μ κ f x = 0) :
    wirt α β (f * g) x = 0 := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact leibnizWirtinger_mul_eq_zero_on (hU.inter hV)
    (hfU.mono Set.inter_subset_left) (hgV.mono Set.inter_subset_right) α β (by simp) ⟨hxU, hxV⟩ hvan

/-- Any positive-order Wirtinger derivative of a constant function vanishes everywhere. -/
theorem leibnizWirtinger_wirt_const_eq_zero {N : ℕ} (c : ℂ) {α β : Fin N → ℕ}
    (hpos : 0 < midxAbs α + midxAbs β) (x : Cn N) :
    wirt α β (fun _ => c) x = 0 := by
  have hwirt_zero : ∀ γ δ : Fin N → ℕ, wirt γ δ (fun _ : Cn N => (0 : ℂ)) x = 0 := by
    intro γ δ
    have h := congrFun (wirt_const_mul γ δ 0 (fun _ => 0)) x
    simpa using h
  have hexists : (∃ j : Fin N, 0 < α j) ∨ (∃ j : Fin N, 0 < β j) := by
    by_contra h
    push Not at h
    have hα0 : midxAbs α = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (h.1 j)
    have hβ0 : midxAbs β = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (h.2 j)
    omega
  rcases hexists with ⟨j, hj⟩ | ⟨j, hj⟩
  · let α' : Fin N → ℕ := α - Pi.single j 1
    have hα : α' + Pi.single j 1 = α := by
      funext i
      by_cases hij : i = j
      · subst hij; simp only [α', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [α', hij]
    rw [← hα, ← wirt_dz_on j α' β (U := Set.univ) (k := ∞) contDiffOn_const isOpen_univ
      (by simp) (Set.mem_univ x)]
    have hdz : dz j (fun _ : Cn N => c) = fun _ => 0 := funext fun y => dz_const j c y
    rw [hdz]
    exact hwirt_zero α' β
  · let β' : Fin N → ℕ := β - Pi.single j 1
    have hβ : β' + Pi.single j 1 = β := by
      funext i
      by_cases hij : i = j
      · subst hij; simp only [β', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [β', hij]
    rw [← hβ, ← wirt_dzbar_on j α β' (U := Set.univ) (k := ∞) contDiffOn_const isOpen_univ
      (by simp) (Set.mem_univ x)]
    have hdzbar : dzbar j (fun _ : Cn N => c) = fun _ => 0 := funext fun y => dzbar_const j c y
    rw [hdzbar]
    exact hwirt_zero α β'

/-- Binomial sum over `(Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0)` equals `2^(|α|+|β|) - 1`
(stated additively in `ℕ`). -/
theorem leibnizWirtinger_choose_sum_erase_zero {N : ℕ} (α β : Fin N → ℕ) :
    (∑ p ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
        midxChoose α p.1 * midxChoose β p.2) + 1 =
      2 ^ (midxAbs α + midxAbs β) := by
  have hmem : ((0 : Fin N → ℕ), (0 : Fin N → ℕ)) ∈ Finset.Iic α ×ˢ Finset.Iic β :=
    Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr zero_le, Finset.mem_Iic.mpr zero_le⟩
  have h := Finset.add_sum_erase (Finset.Iic α ×ˢ Finset.Iic β)
    (fun p : (Fin N → ℕ) × (Fin N → ℕ) => midxChoose α p.1 * midxChoose β p.2) hmem
  rw [midxChoose_zero_right, midxChoose_zero_right, one_mul, Finset.sum_product,
    leibnizWirtinger_choose_sum, add_comm] at h
  exact h

/-- Upper bound `≤ 2^(|α|+|β|)` in `ℝ` for the non-zero-index binomial sum. -/
theorem leibnizWirtinger_choose_sum_erase_zero_le_real {N : ℕ} (α β : Fin N → ℕ) :
    (∑ p ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
        (midxChoose α p.1 : ℝ) * (midxChoose β p.2 : ℝ)) ≤
      (2 : ℝ) ^ (midxAbs α + midxAbs β) := by
  have hnat :
      (∑ p ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
        midxChoose α p.1 * midxChoose β p.2) ≤ 2 ^ (midxAbs α + midxAbs β) := by
    rw [← leibnizWirtinger_choose_sum_erase_zero α β]
    exact Nat.le_succ _
  exact_mod_cast hnat

/-- Reciprocal jet recursion on `C^k(U)`: if `f * g = 1` on `U` and `0 < |α| + |β| ≤ k`, then
`f x * D^α D̄^β g x = - ∑_{(μ, κ) ≠ (0, 0)} α.choose(μ) β.choose(κ) D^μ D̄^κ f x * D^{α-μ} D̄^{β-κ} g x`. -/
theorem leibnizWirtinger_mul_eq_one_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f g : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    (hfg : ∀ y ∈ U, f y * g y = 1) {α β : Fin N → ℕ}
    (hpos : 0 < midxAbs α + midxAbs β)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : Cn N} (hx : x ∈ U) :
    f x * wirt α β g x =
      - ∑ p ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
          (midxChoose α p.1 : ℂ) * (midxChoose β p.2 : ℂ) *
            wirt p.1 p.2 f x * wirt (α - p.1) (β - p.2) g x := by
  have hev : f * g =ᶠ[nhds x] fun _ : Cn N => (1 : ℂ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfg y hy
  have hzero : wirt α β (f * g) x = 0 := by
    rw [wirt_congr_of_eventuallyEq α β hev]
    exact leibnizWirtinger_wirt_const_eq_zero 1 hpos x
  rw [leibnizWirtinger_mul_on hU hf hg α β hk hx, ← Finset.sum_product'] at hzero
  have hmem : ((0 : Fin N → ℕ), (0 : Fin N → ℕ)) ∈ Finset.Iic α ×ˢ Finset.Iic β :=
    Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr zero_le, Finset.mem_Iic.mpr zero_le⟩
  rw [← Finset.add_sum_erase _ _ hmem] at hzero
  simp only [midxChoose_zero_right, Nat.cast_one, one_mul, wirt_zero, tsub_zero] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- Germ (`SmoothNear`) form of `leibnizWirtinger_mul_eq_one_on` when `f * g =ᶠ[nhds x] 1`. -/
theorem leibnizWirtinger_mul_eq_one {N : ℕ} {x : Cn N} {f g : Cn N → ℂ}
    (hf : SmoothNear f x) (hg : SmoothNear g x)
    (hfg : f * g =ᶠ[nhds x] fun _ => (1 : ℂ)) {α β : Fin N → ℕ}
    (hpos : 0 < midxAbs α + midxAbs β) :
    f x * wirt α β g x =
      - ∑ p ∈ (Finset.Iic α ×ˢ Finset.Iic β).erase (0, 0),
          (midxChoose α p.1 : ℂ) * (midxChoose β p.2 : ℂ) *
            wirt p.1 p.2 f x * wirt (α - p.1) (β - p.2) g x := by
  obtain ⟨U₁, hU₁, hxU₁, hfU₁⟩ := hf
  obtain ⟨U₂, hU₂, hxU₂, hgU₂⟩ := hg
  obtain ⟨U₃, hU₃_sub, hU₃_open, hxU₃⟩ := mem_nhds_iff.mp hfg
  let U := U₁ ∩ U₂ ∩ U₃
  have hU : IsOpen U := (hU₁.inter hU₂).inter hU₃_open
  have hxU : x ∈ U := ⟨⟨hxU₁, hxU₂⟩, hxU₃⟩
  have hfU : ContDiffOn ℝ ∞ f U :=
    hfU₁.mono (Set.inter_subset_left.trans Set.inter_subset_left)
  have hgU : ContDiffOn ℝ ∞ g U :=
    hgU₂.mono (Set.inter_subset_left.trans Set.inter_subset_right)
  exact leibnizWirtinger_mul_eq_one_on hU hfU hgU
    (fun y hy => hU₃_sub hy.2) hpos (by simp) hxU

end Catlin.Cited
