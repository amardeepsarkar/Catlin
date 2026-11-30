import Catlin.Standard.Calculus.SchwarzMixed

/-!
# Schwarz: mixed partial derivatives commute (`found:schwarz-mixed`)

Formalization of foundational leaf `found:schwarz-mixed` (Chapter W7a Foundations), derived from
the general iterated Fréchet, directional, real-partial, and Wirtinger symmetry module
`Catlin.Standard.Calculus.SchwarzMixed`, with zero `sorry` and zero custom axioms.

* `Catlin.Cited.schwarzMixed`: canonical statement of `found:schwarz-mixed` on open subsets
  `U ⊆ ℂᴺ` (`Cn N`) for `f ∈ C^k(U)` (`k : ℕ∞ω`), asserting that applying any permutation of the
  `|α| + |β|` first-order Wirtinger operators `∂/∂z_j`, `∂/∂z̄_j` (`|α| + |β| ≤ k`) yields
  `D^α D̄^β f = wirt α β f`.
* Order-independence, absorption, and composition projections for `wirt`, `dz`, `dzbar`
  (`schwarzMixed_nat`, `schwarzMixed_smooth`, `schwarzMixed_eqOn`, `schwarzMixed_perm`,
  `schwarzMixed_count_eq`, `schwarzMixed_wirt_dz`, `schwarzMixed_wirt_dzbar`,
  `schwarzMixed_dz_wirt`, `schwarzMixed_dzbar_wirt`, `schwarzMixed_wirt_wirt`,
  `schwarzMixed_wirt_comm`, `schwarzMixed_dz_comm`, `schwarzMixed_dzbar_comm`,
  `schwarzMixed_dz_dzbar_comm`).
* Directional Wirtinger, real directional/partial, and `C^k` `iteratedFDeriv` /
  `iteratedFDerivWithin` symmetry adapters (`schwarzMixed_wirtDir_*`, `schwarzMixed_rdir_*`,
  `schwarzMixed_realPartDeriv_*`, `schwarzMixed_cnRealPartDeriv_*`,
  `schwarzMixed_iteratedFDeriv_*`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:schwarz-mixed] Schwarz: mixed partial derivatives commute (Dieudonné,
*Foundations of Modern Analysis*, (8.12.2)).
Let `U ⊆ ℂ^N` (`Cn N`) be open and `f ∈ C^k(U)` (real `C^k`, complex valued, for `k : ℕ∞ω`).
Then for all multi-indices `α, β : Fin N → ℕ` with `|α| + |β| ≤ k`, the Wirtinger derivative
`D^α D̄^β f` (`wirt α β f`) does not depend on the order in which the `|α| + |β|` first-order
operators `∂/∂z_j` (`Sum.inl j ↦ dz j`) and `∂/∂z̄_j` (`Sum.inr j ↦ dzbar j`) are applied:
for every sequence `L : List (Fin N ⊕ Fin N)` containing `α j` copies of `Sum.inl j` and `β j`
copies of `Sum.inr j` for each `j : Fin N`, and every `x ∈ U`,
`L.foldr (Sum.elim dz dzbar) f x = wirt α β f x`. -/
theorem schwarzMixed {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω} {f : Cn N → ℂ}
    (hf : ContDiffOn ℝ k f U) (α β : Fin N → ℕ)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    (L : List (Fin N ⊕ Fin N))
    (hL_inl : ∀ j : Fin N, L.count (Sum.inl j) = α j)
    (hL_inr : ∀ j : Fin N, L.count (Sum.inr j) = β j)
    {x : Cn N} (hx : x ∈ U) :
    L.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f x = wirt α β f x :=
  SchwarzMixed.wirtSeq_eq_wirt_on hU hf α β hk L hL_inl hL_inr hx

/-! ### 1. Direct specializations and sequence-permutation forms -/

/-- Finite-order (`k : ℕ`) specialization of `Catlin.Cited.schwarzMixed`. -/
theorem schwarzMixed_nat {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ} {f : Cn N → ℂ}
    (hf : ContDiffOn ℝ (k : ℕ) f U) (α β : Fin N → ℕ)
    (hk : midxAbs α + midxAbs β ≤ k)
    (L : List (Fin N ⊕ Fin N))
    (hL_inl : ∀ j : Fin N, L.count (Sum.inl j) = α j)
    (hL_inr : ∀ j : Fin N, L.count (Sum.inr j) = β j)
    {x : Cn N} (hx : x ∈ U) :
    L.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f x = wirt α β f x :=
  schwarzMixed hU hf α β (by exact_mod_cast hk) L hL_inl hL_inr hx

/-- Smooth (`C^∞(U)`) specialization of `Catlin.Cited.schwarzMixed`. -/
theorem schwarzMixed_smooth {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {f : Cn N → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (α β : Fin N → ℕ) (L : List (Fin N ⊕ Fin N))
    (hL_inl : ∀ j : Fin N, L.count (Sum.inl j) = α j)
    (hL_inr : ∀ j : Fin N, L.count (Sum.inr j) = β j)
    {x : Cn N} (hx : x ∈ U) :
    L.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f x = wirt α β f x :=
  schwarzMixed hU hf α β (by simp) L hL_inl hL_inr hx

/-- `Set.EqOn` form of `Catlin.Cited.schwarzMixed` on an open set `U ⊆ ℂ^N`. -/
theorem schwarzMixed_eqOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω} {f : Cn N → ℂ}
    (hf : ContDiffOn ℝ k f U) (α β : Fin N → ℕ)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    (L : List (Fin N ⊕ Fin N))
    (hL_inl : ∀ j : Fin N, L.count (Sum.inl j) = α j)
    (hL_inr : ∀ j : Fin N, L.count (Sum.inr j) = β j) :
    Set.EqOn (L.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f)
      (wirt α β f) U :=
  fun _ hx => schwarzMixed hU hf α β hk L hL_inl hL_inr hx

/-- Any two permuted sequences `L₁.Perm L₂` of first-order Wirtinger operators give the same
value on `U` when `f ∈ C^k(U)` and `L₁.length ≤ k`. -/
theorem schwarzMixed_perm {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω} {f : Cn N → ℂ}
    (hf : ContDiffOn ℝ k f U) {L₁ L₂ : List (Fin N ⊕ Fin N)} (hp : L₁.Perm L₂)
    (hk : ((L₁.length : ℕ) : ℕ∞ω) ≤ k) {x : Cn N} (hx : x ∈ U) :
    L₁.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f x =
      L₂.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f x :=
  SchwarzMixed.wirtSeq_perm_on hp hU hf hk hx

/-- `Set.EqOn` permutation form of `schwarzMixed_perm`. -/
theorem schwarzMixed_perm_eqOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω}
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) {L₁ L₂ : List (Fin N ⊕ Fin N)} (hp : L₁.Perm L₂)
    (hk : ((L₁.length : ℕ) : ℕ∞ω) ≤ k) :
    Set.EqOn (L₁.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f)
      (L₂.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f) U :=
  fun _ hx => schwarzMixed_perm hU hf hp hk hx

/-- Any two sequences `L₁, L₂` with identical operator multiplicities agree on `U` whenever
`L₁.length ≤ k`. -/
theorem schwarzMixed_count_eq {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω} {f : Cn N → ℂ}
    (hf : ContDiffOn ℝ k f U) {L₁ L₂ : List (Fin N ⊕ Fin N)}
    (h_inl : ∀ j : Fin N, L₁.count (Sum.inl j) = L₂.count (Sum.inl j))
    (h_inr : ∀ j : Fin N, L₁.count (Sum.inr j) = L₂.count (Sum.inr j))
    (hk : ((L₁.length : ℕ) : ℕ∞ω) ≤ k) {x : Cn N} (hx : x ∈ U) :
    L₁.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f x =
      L₂.foldr (Sum.elim (dz : Fin N → (Cn N → ℂ) → Cn N → ℂ) dzbar) f x := by
  let α : Fin N → ℕ := fun j => L₁.count (Sum.inl j)
  let β : Fin N → ℕ := fun j => L₁.count (Sum.inr j)
  have hlen : midxAbs α + midxAbs β = L₁.length := by
    have hp : L₁.Perm (SchwarzMixed.canonicalWirtList α β) :=
      (SchwarzMixed.perm_canonicalWirtList_iff L₁ α β).mpr ⟨fun _ => rfl, fun _ => rfl⟩
    rw [← SchwarzMixed.length_canonicalWirtList α β, ← hp.length_eq]
  have hk' : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k := by simpa [hlen] using hk
  rw [schwarzMixed hU hf α β hk' L₁ (fun _ => rfl) (fun _ => rfl) hx,
    schwarzMixed hU hf α β hk' L₂ (fun j => (h_inl j).symm) (fun j => (h_inr j).symm) hx]

/-! ### 2. Absorption, composition, and pairwise commutation for `wirt`, `dz`, `dzbar` -/

/-- `D^α D̄^β (∂_{z_j} f) x = D^{α + e_j} D̄^β f x` on `C^k(U)` (`|α| + |β| + 1 ≤ k`), serving
`c87:aux:W7a-jet-calculus` item (5). -/
theorem schwarzMixed_wirt_dz_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω}
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (j : Fin N) (α β : Fin N → ℕ)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : Cn N} (hx : x ∈ U) :
    wirt α β (dz j f) x = wirt (α + Pi.single j 1) β f x :=
  SchwarzMixed.wirt_dz_on j α β hU hf hk hx

/-- `∂_{z_j} (D^α D̄^β f) x = D^{α + e_j} D̄^β f x` on `C^k(U)` (`|α| + |β| + 1 ≤ k`). -/
theorem schwarzMixed_dz_wirt_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω}
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (j : Fin N) (α β : Fin N → ℕ)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : Cn N} (hx : x ∈ U) :
    dz j (wirt α β f) x = wirt (α + Pi.single j 1) β f x :=
  SchwarzMixed.dz_wirt_on j α β hU hf hk hx

/-- `D^α D̄^β (∂_{z̄_j} f) x = D^α D̄^{β + e_j} f x` on `C^k(U)` (`|α| + |β| + 1 ≤ k`), serving
`c87:aux:W7a-jet-calculus` item (5). -/
theorem schwarzMixed_wirt_dzbar_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω}
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (j : Fin N) (α β : Fin N → ℕ)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : Cn N} (hx : x ∈ U) :
    wirt α β (dzbar j f) x = wirt α (β + Pi.single j 1) f x :=
  SchwarzMixed.wirt_dzbar_on j α β hU hf hk hx

/-- `∂_{z̄_j} (D^α D̄^β f) x = D^α D̄^{β + e_j} f x` on `C^k(U)` (`|α| + |β| + 1 ≤ k`). -/
theorem schwarzMixed_dzbar_wirt_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω}
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (j : Fin N) (α β : Fin N → ℕ)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : Cn N} (hx : x ∈ U) :
    dzbar j (wirt α β f) x = wirt α (β + Pi.single j 1) f x :=
  SchwarzMixed.dzbar_wirt_on j α β hU hf hk hx

/-- `SmoothNear` specialization: `D^α D̄^β (∂_{z_j} f) x = D^{α + e_j} D̄^β f x`. -/
theorem schwarzMixed_wirt_dz {N : ℕ} {x : Cn N} {f : Cn N → ℂ} (hf : SmoothNear f x)
    (j : Fin N) (α β : Fin N → ℕ) :
    wirt α β (dz j f) x = wirt (α + Pi.single j 1) β f x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact schwarzMixed_wirt_dz_on hU hfU j α β (by simp) hxU

/-- `SmoothNear` specialization: `D^α D̄^β (∂_{z̄_j} f) x = D^α D̄^{β + e_j} f x`. -/
theorem schwarzMixed_wirt_dzbar {N : ℕ} {x : Cn N} {f : Cn N → ℂ} (hf : SmoothNear f x)
    (j : Fin N) (α β : Fin N → ℕ) :
    wirt α β (dzbar j f) x = wirt α (β + Pi.single j 1) f x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact schwarzMixed_wirt_dzbar_on hU hfU j α β (by simp) hxU

/-- Iterated Wirtinger composition `D^μ D̄^ν (D^α D̄^β f) x = D^{α+μ} D̄^{β+ν} f x` on `C^k(U)`
whenever `|α| + |β| + |μ| + |ν| ≤ k`. -/
theorem schwarzMixed_wirt_wirt_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω}
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (μ ν α β : Fin N → ℕ)
    (hk : ((midxAbs α + midxAbs β + (midxAbs μ + midxAbs ν) : ℕ) : ℕ∞ω) ≤ k)
    {x : Cn N} (hx : x ∈ U) :
    wirt μ ν (wirt α β f) x = wirt (α + μ) (β + ν) f x :=
  SchwarzMixed.wirt_wirt_on μ ν α β hU hf hk hx

/-- Iterated Wirtinger commutation `D^μ D̄^ν (D^α D̄^β f) x = D^α D̄^β (D^μ D̄^ν f) x` on `C^k(U)`
whenever `|α| + |β| + |μ| + |ν| ≤ k`. -/
theorem schwarzMixed_wirt_comm_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {k : ℕ∞ω}
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (μ ν α β : Fin N → ℕ)
    (hk : ((midxAbs α + midxAbs β + (midxAbs μ + midxAbs ν) : ℕ) : ℕ∞ω) ≤ k)
    {x : Cn N} (hx : x ∈ U) :
    wirt μ ν (wirt α β f) x = wirt α β (wirt μ ν f) x :=
  SchwarzMixed.wirt_comm_on μ ν α β hU hf hk hx

/-- `SmoothNear` specialization of `schwarzMixed_wirt_wirt_on`. -/
theorem schwarzMixed_wirt_wirt {N : ℕ} {x : Cn N} {f : Cn N → ℂ} (hf : SmoothNear f x)
    (μ ν α β : Fin N → ℕ) :
    wirt μ ν (wirt α β f) x = wirt (α + μ) (β + ν) f x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact schwarzMixed_wirt_wirt_on hU hfU μ ν α β (by simp) hxU

/-- `SmoothNear` specialization of `schwarzMixed_wirt_comm_on`. -/
theorem schwarzMixed_wirt_comm {N : ℕ} {x : Cn N} {f : Cn N → ℂ} (hf : SmoothNear f x)
    (μ ν α β : Fin N → ℕ) :
    wirt μ ν (wirt α β f) x = wirt α β (wirt μ ν f) x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact schwarzMixed_wirt_comm_on hU hfU μ ν α β (by simp) hxU

/-- Pointwise `C^2` commutation `∂_{z_j} ∂_{z_l} f = ∂_{z_l} ∂_{z_j} f`. -/
theorem schwarzMixed_dz_comm {N : ℕ} {x : Cn N} {f : Cn N → ℂ} (hf : ContDiffAt ℝ 2 f x)
    (j l : Fin N) :
    dz j (dz l f) x = dz l (dz j f) x :=
  Catlin.dz_comm hf j l

/-- Pointwise `C^2` commutation `∂_{z̄_j} ∂_{z̄_l} f = ∂_{z̄_l} ∂_{z̄_j} f`. -/
theorem schwarzMixed_dzbar_comm {N : ℕ} {x : Cn N} {f : Cn N → ℂ} (hf : ContDiffAt ℝ 2 f x)
    (j l : Fin N) :
    dzbar j (dzbar l f) x = dzbar l (dzbar j f) x :=
  Catlin.dzbar_comm hf j l

/-- Pointwise `C^2` mixed commutation `∂_{z_j} ∂_{z̄_l} f = ∂_{z̄_l} ∂_{z_j} f`. -/
theorem schwarzMixed_dz_dzbar_comm {N : ℕ} {x : Cn N} {f : Cn N → ℂ} (hf : ContDiffAt ℝ 2 f x)
    (j l : Fin N) :
    dz j (dzbar l f) x = dzbar l (dz j f) x :=
  Catlin.dz_dzbar_comm hf j l

/-! ### 3. General directional Wirtinger, real partial, and `iteratedFDeriv` adapters -/

/-- Pointwise `C^2` directional commutation `∂_u ∂_v f = ∂_v ∂_u f` on any complex normed space. -/
theorem schwarzMixed_dzDir_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f : E → ℂ} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    dzDir u (dzDir v f) x = dzDir v (dzDir u f) x :=
  Catlin.dzDir_comm hf u v

/-- Pointwise `C^2` directional commutation `∂̄_u ∂̄_v f = ∂̄_v ∂̄_u f` on any complex normed space. -/
theorem schwarzMixed_dzbarDir_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f : E → ℂ} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    dzbarDir u (dzbarDir v f) x = dzbarDir v (dzbarDir u f) x :=
  Catlin.dzbarDir_comm hf u v

/-- Pointwise `C^2` directional mixed commutation `∂_u ∂̄_v f = ∂̄_v ∂_u f`. -/
theorem schwarzMixed_dzDir_dzbarDir_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f : E → ℂ} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    dzDir u (dzbarDir v f) x = dzbarDir v (dzDir u f) x :=
  Catlin.dzDir_dzbarDir_comm hf u v

/-- Permutation invariance for directional Wirtinger operator sequences on any complex normed space. -/
theorem schwarzMixed_wirtDir_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {k : ℕ∞ω} {f : E → ℂ} (hf : ContDiffOn ℝ k f U)
    {L₁ L₂ : List (E ⊕ E)} (hp : L₁.Perm L₂) (hk : ((L₁.length : ℕ) : ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) :
    SchwarzMixed.wirtDirSeq L₁ f x = SchwarzMixed.wirtDirSeq L₂ f x :=
  SchwarzMixed.wirtDirSeq_perm_on hp hU hf hk hx

/-- General `C^k(U)` commutation for arbitrary directional multi-index Wirtinger operators
`wirtDir e₁ α β` and `wirtDir e₂ γ δ` on any complex normed space `E`. -/
theorem schwarzMixed_wirtDir_comm {m₁ m₂ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {k : ℕ∞ω} {f : E → ℂ} (hf : ContDiffOn ℝ k f U)
    (e₁ : Fin m₁ → E) (α β : Fin m₁ → ℕ) (e₂ : Fin m₂ → E) (γ δ : Fin m₂ → ℕ)
    (hk : ((midxAbs α + midxAbs β + (midxAbs γ + midxAbs δ) : ℕ) : ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) :
    wirtDir e₁ α β (wirtDir e₂ γ δ f) x = wirtDir e₂ γ δ (wirtDir e₁ α β f) x :=
  SchwarzMixed.wirtDir_comm_on_of_le hU hf e₁ α β e₂ γ δ hk hx

/-- Real directional derivative `C^2` commutation `Df(x) u ↦ Df(x) v` for maps `E → F`. -/
theorem schwarzMixed_rdir_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (u v : E) :
    SchwarzMixed.fderivDir u (SchwarzMixed.fderivDir v f) x =
      SchwarzMixed.fderivDir v (SchwarzMixed.fderivDir u f) x :=
  SchwarzMixed.fderivDir_comm_at hf u v

/-- Permutation invariance for finite sequences of real directional derivatives `E → F`. -/
theorem schwarzMixed_rdir_seq_perm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {vs₁ vs₂ : List E} (hp : vs₁.Perm vs₂)
    {k : ℕ∞ω} {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hk : ((vs₁.length : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    SchwarzMixed.fderivDirSeq vs₁ f x = SchwarzMixed.fderivDirSeq vs₂ f x :=
  SchwarzMixed.fderivDirSeq_perm_on hp hU hf hk hx

/-- Real coordinate partial derivative sequence order-independence on `ℝ^m`. -/
theorem schwarzMixed_realPartDeriv_seq_eq {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) {k : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : ContDiffOn ℝ k f U)
    (α : Fin m → ℕ) (hk : ((midxAbs α : ℕ) : ℕ∞ω) ≤ k)
    (L : List (Fin m)) (hL : ∀ j : Fin m, L.count j = α j)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) :
    L.foldr realPartial f x = realPartDeriv α f x :=
  SchwarzMixed.realPartialSeq_eq_realPartDeriv_on hU hf α hk L hL hx

/-- Real coordinate partial derivative commutation `∂^α ∂^β f = ∂^β ∂^α f` on `ℝ^m`. -/
theorem schwarzMixed_realPartDeriv_comm {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) {k : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : ContDiffOn ℝ k f U)
    (α β : Fin m → ℕ) (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) :
    realPartDeriv α (realPartDeriv β f) x = realPartDeriv β (realPartDeriv α f) x :=
  SchwarzMixed.realPartDeriv_comm_on hU hf α β hk hx

/-- Real `(x_j, y_j)` coordinate partial derivative sequence order-independence on `ℂ^N`. -/
theorem schwarzMixed_cnRealPartDeriv_seq_eq {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (γ : Fin N ⊕ Fin N → ℕ)
    (hk : ((midxAbs γ : ℕ) : ℕ∞ω) ≤ k) (L : List (Fin N ⊕ Fin N))
    (hL : ∀ s : Fin N ⊕ Fin N, L.count s = γ s) {x : Cn N} (hx : x ∈ U) :
    L.foldr cnRealPartial f x = cnRealPartDeriv γ f x :=
  SchwarzMixed.cnRealPartialSeq_eq_cnRealPartDeriv_on hU hf γ hk L hL hx

/-- Real `(x_j, y_j)` coordinate partial derivative commutation `∂^{γ₁} ∂^{γ₂} f = ∂^{γ₂} ∂^{γ₁} f`
on `ℂ^N`. -/
theorem schwarzMixed_cnRealPartDeriv_comm {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (γ₁ γ₂ : Fin N ⊕ Fin N → ℕ)
    (hk : ((midxAbs γ₁ + midxAbs γ₂ : ℕ) : ℕ∞ω) ≤ k) {x : Cn N} (hx : x ∈ U) :
    cnRealPartDeriv γ₁ (cnRealPartDeriv γ₂ f) x = cnRealPartDeriv γ₂ (cnRealPartDeriv γ₁ f) x :=
  SchwarzMixed.cnRealPartDeriv_comm_on hU hf γ₁ γ₂ hk hx

/-- General `C^k` symmetry of `iteratedFDeriv 𝕜 n f x` under arbitrary permutations `σ`. -/
theorem schwarzMixed_iteratedFDeriv_perm
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : ℕ∞ω} {f : E → F} {x : E} (n : ℕ)
    (hf : ContDiffAt 𝕜 k f x) (hn : minSmoothness 𝕜 (n : ℕ∞ω) ≤ k)
    (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv 𝕜 n f x (v ∘ σ) = iteratedFDeriv 𝕜 n f x v :=
  SchwarzMixed.iteratedFDeriv_comp_perm_of_contDiffAt n hf hn v σ

/-- `domDomCongr` symmetry of `iteratedFDeriv 𝕜 n f x` for `C^k` functions (`minSmoothness 𝕜 n ≤ k`). -/
theorem schwarzMixed_iteratedFDeriv_domDomCongr
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : ℕ∞ω} {f : E → F} {x : E} (n : ℕ)
    (hf : ContDiffAt 𝕜 k f x) (hn : minSmoothness 𝕜 (n : ℕ∞ω) ≤ k)
    (σ : Equiv.Perm (Fin n)) :
    (iteratedFDeriv 𝕜 n f x).domDomCongr σ = iteratedFDeriv 𝕜 n f x :=
  SchwarzMixed.domDomCongr_iteratedFDeriv_of_contDiffAt n hf hn σ

/-- `domDomCongr` symmetry of `iteratedFDerivWithin 𝕜 n f s x` for `C^k` functions within a
`UniqueDiffOn` set `s` at a point `x ∈ s ∩ closure (interior s)`. -/
theorem schwarzMixed_iteratedFDerivWithin_domDomCongr
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : ℕ∞ω} {f : E → F} {s : Set E} {x : E} (n : ℕ)
    (hf : ContDiffWithinAt 𝕜 k f s x) (hn : minSmoothness 𝕜 (n : ℕ∞ω) ≤ k)
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s)
    (σ : Equiv.Perm (Fin n)) :
    (iteratedFDerivWithin 𝕜 n f s x).domDomCongr σ = iteratedFDerivWithin 𝕜 n f s x :=
  SchwarzMixed.domDomCongr_iteratedFDerivWithin_of_contDiffWithinAt n hf hn hs hx h'x σ

end Catlin.Cited
