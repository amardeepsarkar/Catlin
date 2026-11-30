import Catlin.Standard.Holomorphic.FaaDiBruno

/-!
# Catlin.Cited.FaaDiBruno

Foundational leaf `found:faa-di-bruno`: multivariable holomorphic Faà di Bruno formula.

Main exported declaration:
* `Catlin.Cited.faaDiBruno` (`[found:faa-di-bruno]`), encoding both Part (a) (at `0` with `K 0 = 0`,
  combinatorial count/coefficient bounds `faaDiBrunoBound n N`, nonempty partition invariants)
  and Part (b) (arbitrary base point `w₀ ∈ V`, conjugate vanishing `∂_w K̄_r = conj(∂_{w̄} K_r) = 0`,
  and the holomorphic-`f` specialization).

Ergonomic adapters for the six downstream Chapter W7b users (`NearIdComp`, `Shear`, `Thm73Transport`,
`Thm73Q5`, `JetTriangular`, `Transfer`):
* `faaDiBruno_at`, `faaDiBruno_at_smooth`, `faaDiBruno_at_zero`, `faaDiBruno_contDiffAt_zero`
* `faaDiBruno_holomorphic`, `faaDiBruno_holomorphic_zero`, `faaDiBruno_holomorphic_entire`
* `faaDiBruno_norm_le`, `faaDiBruno_uniform_norm_le`, `faaDiBruno_holomorphic_uniform_norm_le`
* `faaDiBruno_wt_le_of_blocks`, `faaDiBruno_wt_lt_of_blocks`
* `faaDiBruno_split_single_hol`, `faaDiBruno_split_single_hol_unit_anti`
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Cited

export Catlin.Standard.Holomorphic
  (faaDiBrunoBound one_le_faaDiBrunoBound faaDiBrunoBound_pos faaDiBrunoBound_mono_deg
   FaaDiBrunoTerm faaTerms mem_faaTerms_iff faaTerms_coeff_pos faaTerms_coeff_le
   faaTerms_card_le faaTerms_holBlocks_nonempty faaTerms_antiBlocks_nonempty
   faaTerms_holBlocks_sum faaTerms_antiBlocks_sum faaTerms_midxAbs_α faaTerms_midxAbs_β
   faaTerms_anti_zero faaTerms_hol_zero wt_sum_blocks)

private theorem fst_le_list_sum {m n : ℕ} :
    ∀ (L : _root_.List ((Fin m → ℕ) × Fin n)) {b : (Fin m → ℕ) × Fin n},
      b ∈ L → b.1 ≤ (L.map Prod.fst).sum
  | [], _, hb => by simp at hb
  | a :: tail, b, hb => by
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    rcases _root_.List.mem_cons.mp hb with rfl | htail
    · intro j
      simp [Pi.add_apply]
    · intro j
      have ih := fst_le_list_sum tail htail j
      exact le_trans ih (Nat.le_add_left _ _)

private theorem midxAbs_mono {m : ℕ} {μ α : Fin m → ℕ} (h : μ ≤ α) :
    midxAbs μ ≤ midxAbs α :=
  Finset.sum_le_sum fun j _ => h j

private theorem list_sum_map_le_real {α : Type*} :
    ∀ (L : _root_.List α) (f g : α → ℝ), (∀ a ∈ L, f a ≤ g a) →
      (L.map f).sum ≤ (L.map g).sum
  | [], _, _, _ => by simp
  | a :: tail, f, g, h => by
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    exact add_le_add (h a _root_.List.mem_cons_self)
      (list_sum_map_le_real tail f g fun x hx => h x (_root_.List.mem_cons_of_mem _ hx))

private theorem list_sum_map_lt_real {α : Type*} :
    ∀ (L : _root_.List α) (f g : α → ℝ), (∀ a ∈ L, f a ≤ g a) →
      (∃ a ∈ L, f a < g a) → (L.map f).sum < (L.map g).sum
  | [], _, _, _, ⟨_, ha, _⟩ => by simp at ha
  | a :: tail, f, g, hle, ⟨x, hx, hlt⟩ => by
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    rcases _root_.List.mem_cons.mp hx with rfl | htail
    · exact add_lt_add_of_lt_of_le hlt
        (list_sum_map_le_real tail f g fun y hy => hle y (_root_.List.mem_cons_of_mem _ hy))
    · exact add_lt_add_of_le_of_lt (hle a _root_.List.mem_cons_self)
        (list_sum_map_lt_real tail f g (fun y hy => hle y (_root_.List.mem_cons_of_mem _ hy))
          ⟨x, htail, hlt⟩)

/-- [found:faa-di-bruno] Multivariable holomorphic Faà di Bruno formula (Constantine–Savits 1996,
Theorem 2.1, specialized to holomorphic `K : ℂⁿ → ℂⁿ`).

Combines:
* `(a)` Base point `0` with `K 0 = 0`, together with the universal combinatorial bound
  `faaDiBrunoBound n N = (n + N) ^ N` on both term count and positive integer coefficients,
  nonempty block-partition sums `∑_b μ_b = α₀` and `∑_c ν_c = β₀`, and target label counts
  `α_r = #{b : m_b = r}`, `β_r = #{c : m'_c = r}`.
* `(b)` Arbitrary base point `w ∈ V`, antiholomorphic vanishing
  `∂_w (conj ∘ K_r) = conj (∂_{w̄} K_r) = 0`, and the holomorphic-`f` specialization (`β = 0,
  β₀ = 0` terms only, and `0` whenever `β₀ ≠ 0`). -/
theorem faaDiBruno {n N : ℕ} {V U : Set (Cn n)} (hV : IsOpen V) (hU : IsOpen U)
    {K : Cn n → Cn n} (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N : ℕ) f U) :
    (∀ {α₀ β₀ : Fin n → ℕ}, midxAbs α₀ + midxAbs β₀ ≤ N →
      (faaTerms n n α₀ β₀).card ≤ faaDiBrunoBound n N ∧
      ∀ t ∈ faaTerms n n α₀ β₀,
        1 ≤ t.coeff ∧ t.coeff ≤ faaDiBrunoBound n N ∧
        (∀ b ∈ t.holBlocks, b.1 ≠ 0) ∧
        (∀ c ∈ t.antiBlocks, c.1 ≠ 0) ∧
        (t.holBlocks.map Prod.fst).sum = α₀ ∧
        (t.antiBlocks.map Prod.fst).sum = β₀ ∧
        (∀ r : Fin n, t.α r = t.holBlocks.countP (fun b => decide (b.2 = r))) ∧
        (∀ r : Fin n, t.β r = t.antiBlocks.countP (fun c => decide (c.2 = r))) ∧
        midxAbs t.α ≤ midxAbs α₀ ∧ (α₀ ≠ 0 → 1 ≤ midxAbs t.α) ∧
        midxAbs t.β ≤ midxAbs β₀ ∧ (β₀ ≠ 0 → 1 ≤ midxAbs t.β)) ∧
    (∀ {w : Cn n}, w ∈ V → ∀ {α₀ β₀ : Fin n → ℕ}, midxAbs α₀ + midxAbs β₀ ≤ N →
      wirt α₀ β₀ (f ∘ K) w =
        ∑ t ∈ faaTerms n n α₀ β₀,
          (t.coeff : ℂ) * wirt t.α t.β f (K w) * t.holProd K w * t.antiProd K w) ∧
    ((0 : Cn n) ∈ V → K 0 = 0 → ∀ {α₀ β₀ : Fin n → ℕ}, midxAbs α₀ + midxAbs β₀ ≤ N →
      wirt α₀ β₀ (f ∘ K) 0 =
        ∑ t ∈ faaTerms n n α₀ β₀,
          (t.coeff : ℂ) * wirt t.α t.β f 0 * t.holProd K 0 * t.antiProd K 0) ∧
    (∀ {w : Cn n}, w ∈ V → ∀ (r j : Fin n),
      Catlin.dz j (fun y => conj (K y r)) w = 0 ∧
      conj (Catlin.dzbar j (fun y => K y r) w) = 0) ∧
    (DifferentiableOn ℂ f U → ∀ {w : Cn n}, w ∈ V → ∀ (α₀ β₀ : Fin n → ℕ),
      (β₀ = 0 → wirt α₀ 0 (f ∘ K) w =
        ∑ t ∈ faaTerms n n α₀ 0,
          (t.coeff : ℂ) * wirt t.α 0 f (K w) * t.holProd K w) ∧
      (β₀ ≠ 0 → wirt α₀ β₀ (f ∘ K) w = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α₀ β₀ hord
    refine ⟨faaTerms_card_le hord, fun t ht => ?_⟩
    exact ⟨faaTerms_coeff_pos ht, faaTerms_coeff_le hord ht,
      faaTerms_holBlocks_nonempty ht, faaTerms_antiBlocks_nonempty ht,
      faaTerms_holBlocks_sum ht, faaTerms_antiBlocks_sum ht,
      fun r => t.α_apply r, fun r => t.β_apply r,
      (faaTerms_midxAbs_α ht).1, (faaTerms_midxAbs_α ht).2,
      (faaTerms_midxAbs_β ht).1, (faaTerms_midxAbs_β ht).2⟩
  · intro w hw α₀ β₀ hord
    exact Catlin.Standard.Holomorphic.faaDiBruno_formula hV hU hK hMaps hf hord hw
  · intro h0 hK0 α₀ β₀ hord
    have h := Catlin.Standard.Holomorphic.faaDiBruno_formula hV hU hK hMaps hf hord h0
    simpa [hK0] using h
  · intro w hw r j
    have hKr : DifferentiableOn ℂ (fun y => K y r) V := hK.coord_holomorphic r
    have hdzbar : Catlin.dzbar j (fun y => K y r) w = 0 := by
      have hs : (Pi.single j (1 : ℕ) : Fin n → ℕ) ≠ 0 := by
        intro h0
        have h1 := congrFun h0 j
        simp at h1
      change Catlin.dzbar j (fun y => K y r) w = 0
      rw [← congrFun (Catlin.Standard.Holomorphic.wirt_single_right j (fun y => K y r)) w]
      exact Catlin.Standard.Holomorphic.wirt_zero_holomorphic hV hKr hs hw
    have hdz : Catlin.dz j (fun y => conj (K y r)) w = 0 := by
      have hconj := Catlin.conj_dzbar j (fun y => K y r) w
      rw [← hconj, hdzbar, map_zero]
    exact ⟨hdz, by rw [hdzbar, map_zero]⟩
  · intro hfhol w hw α₀ β₀
    refine ⟨fun _ => Catlin.Standard.Holomorphic.faaDiBruno_holomorphic_formula hV hU hK hMaps hfhol α₀ hw,
      fun hβ => Catlin.Standard.Holomorphic.faaDiBruno_holomorphic_zero hV hU hK hMaps hfhol α₀ hβ hw⟩

/-! ### Ergonomic adapters for downstream Chapter W7b modules (`Cn m → Cn n` and `Cn n → Cn n`) -/

/-- Exact holomorphic Faà di Bruno formula at an arbitrary base point `w ∈ V` for `K : ℂᵐ → ℂⁿ`
and `C^N` function `f` on `U`. -/
theorem faaDiBruno_at {m n N : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N : ℕ) f U)
    {α₀ β₀ : Fin m → ℕ} (hord : midxAbs α₀ + midxAbs β₀ ≤ N)
    {w : Cn m} (hw : w ∈ V) :
    wirt α₀ β₀ (f ∘ K) w =
      ∑ t ∈ faaTerms m n α₀ β₀,
        (t.coeff : ℂ) * wirt t.α t.β f (K w) * t.holProd K w * t.antiProd K w :=
  Catlin.Standard.Holomorphic.faaDiBruno_formula hV hU hK hMaps hf hord hw

/-- Smooth (`C^∞`) specialization of `faaDiBruno_at`. -/
theorem faaDiBruno_at_smooth {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (α₀ β₀ : Fin m → ℕ) {w : Cn m} (hw : w ∈ V) :
    wirt α₀ β₀ (f ∘ K) w =
      ∑ t ∈ faaTerms m n α₀ β₀,
        (t.coeff : ℂ) * wirt t.α t.β f (K w) * t.holProd K w * t.antiProd K w :=
  faaDiBruno_at hV hU hK hMaps (hf.of_le (by simp)) le_rfl hw

/-- Exact holomorphic Faà di Bruno formula at `0` when `K 0 = 0`. -/
theorem faaDiBruno_at_zero {m n N : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U) (hK0 : K 0 = 0)
    (h0V : (0 : Cn m) ∈ V)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N : ℕ) f U)
    {α₀ β₀ : Fin m → ℕ} (hord : midxAbs α₀ + midxAbs β₀ ≤ N) :
    wirt α₀ β₀ (f ∘ K) 0 =
      ∑ t ∈ faaTerms m n α₀ β₀,
        (t.coeff : ℂ) * wirt t.α t.β f 0 * t.holProd K 0 * t.antiProd K 0 := by
  have h := faaDiBruno_at hV hU hK hMaps hf hord h0V
  simpa [hK0] using h

/-- Germ version at `0` (for `Shear.lean` and `Thm73Q5.lean`): takes `ContDiffAt ℝ (N : ℕ) f 0`
and holomorphic `K` near `0` with `K 0 = 0`. -/
theorem faaDiBruno_contDiffAt_zero {m n N : ℕ} {V : Set (Cn m)}
    (hV : IsOpen V) (h0V : (0 : Cn m) ∈ V)
    {K : Cn m → Cn n} (hK : DifferentiableOn ℂ K V) (hK0 : K 0 = 0)
    {f : Cn n → ℂ} (hf : ContDiffAt ℝ (N : ℕ) f 0)
    {α₀ β₀ : Fin m → ℕ} (hord : midxAbs α₀ + midxAbs β₀ ≤ N) :
    wirt α₀ β₀ (f ∘ K) 0 =
      ∑ t ∈ faaTerms m n α₀ β₀,
        (t.coeff : ℂ) * wirt t.α t.β f 0 * t.holProd K 0 * t.antiProd K 0 := by
  obtain ⟨U, hU_nhds, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := mem_nhds_iff.mp hU_nhds
  let V₀ : Set (Cn m) := V ∩ K ⁻¹' U₀
  have hV₀ : IsOpen V₀ := isOpen_iff_mem_nhds.mpr fun y ⟨hyV, hyU⟩ =>
    Filter.inter_mem (hV.mem_nhds hyV)
      (((hK.continuousOn y hyV).continuousAt (hV.mem_nhds hyV)).preimage_mem_nhds
        (hU₀_open.mem_nhds hyU))
  have h0V₀ : (0 : Cn m) ∈ V₀ := ⟨h0V, by simp [hK0, h0U₀]⟩
  have hMaps : Set.MapsTo K V₀ U₀ := fun _ hy => hy.2
  exact faaDiBruno_at_zero hV₀ hU₀_open (hK.mono Set.inter_subset_left) hMaps hK0 h0V₀
    (hfU.mono hU₀_sub) hord

/-- Holomorphic-`f` formula (`β₀ = 0`). -/
theorem faaDiBruno_holomorphic {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : DifferentiableOn ℂ f U)
    (α₀ : Fin m → ℕ) {w : Cn m} (hw : w ∈ V) :
    wirt α₀ 0 (f ∘ K) w =
      ∑ t ∈ faaTerms m n α₀ 0,
        (t.coeff : ℂ) * wirt t.α 0 f (K w) * t.holProd K w :=
  Catlin.Standard.Holomorphic.faaDiBruno_holomorphic_formula hV hU hK hMaps hf α₀ hw

/-- Entire holomorphic composition formula (`V = univ`, `U = univ`, for `NearIdComp.lean`). -/
theorem faaDiBruno_holomorphic_entire {m n : ℕ} {K : Cn m → Cn n} (hK : Differentiable ℂ K)
    {f : Cn n → ℂ} (hf : Differentiable ℂ f) (α₀ : Fin m → ℕ) (w : Cn m) :
    wirt α₀ 0 (f ∘ K) w =
      ∑ t ∈ faaTerms m n α₀ 0,
        (t.coeff : ℂ) * wirt t.α 0 f (K w) * t.holProd K w :=
  faaDiBruno_holomorphic isOpen_univ isOpen_univ hK.differentiableOn
    (fun _ _ => Set.mem_univ _) hf.differentiableOn α₀ (Set.mem_univ w)

/-- Holomorphic-`f` vanishing when `β₀ ≠ 0`. -/
theorem faaDiBruno_holomorphic_zero {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : DifferentiableOn ℂ f U)
    (α₀ : Fin m → ℕ) {β₀ : Fin m → ℕ} (hβ : β₀ ≠ 0) {w : Cn m} (hw : w ∈ V) :
    wirt α₀ β₀ (f ∘ K) w = 0 :=
  Catlin.Standard.Holomorphic.faaDiBruno_holomorphic_zero hV hU hK hMaps hf α₀ hβ hw

/-- Triangle-inequality bound on the full holomorphic Faà di Bruno expansion. -/
theorem faaDiBruno_norm_le {m n N : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N : ℕ) f U)
    {α₀ β₀ : Fin m → ℕ} (hord : midxAbs α₀ + midxAbs β₀ ≤ N)
    {w : Cn m} (hw : w ∈ V) :
    ‖wirt α₀ β₀ (f ∘ K) w‖ ≤
      ∑ t ∈ faaTerms m n α₀ β₀,
        (t.coeff : ℝ) * ‖wirt t.α t.β f (K w)‖ * ‖t.holProd K w‖ * ‖t.antiProd K w‖ := by
  rw [faaDiBruno_at hV hU hK hMaps hf hord hw]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [norm_mul, Complex.norm_natCast]

/-- Uniform norm bound on `wirt α₀ β₀ (f ∘ K) w` when `α₀ + β₀ ≠ 0` (or at order `0`),
given bounds `M_f` on `f`'s derivatives of order `≤ N` and `M_K` on `K`'s holomorphic derivatives
of nonzero order `≤ N`. -/
theorem faaDiBruno_uniform_norm_le {m n N : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N : ℕ) f U)
    {α₀ β₀ : Fin m → ℕ} (hord : midxAbs α₀ + midxAbs β₀ ≤ N)
    {w : Cn m} (hw : w ∈ V)
    {M_f M_K : ℝ} (hMf_nonneg : 0 ≤ M_f)
    (hMf : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
      (α₀ + β₀ ≠ 0 → 1 ≤ midxAbs α + midxAbs β) → ‖wirt α β f (K w)‖ ≤ M_f)
    (hMK : ∀ μ : Fin m → ℕ, ∀ r : Fin n, 1 ≤ midxAbs μ → midxAbs μ ≤ N →
      ‖wirt μ 0 (fun y => K y r) w‖ ≤ M_K) :
    ‖wirt α₀ β₀ (f ∘ K) w‖ ≤
      (faaDiBrunoBound n N : ℝ) ^ 2 * M_f * (max M_K 1) ^ N := by
  have h1 := faaDiBruno_norm_le hV hU hK hMaps hf hord hw
  have hterm : ∀ t ∈ faaTerms m n α₀ β₀,
      (t.coeff : ℝ) * ‖wirt t.α t.β f (K w)‖ * ‖t.holProd K w‖ * ‖t.antiProd K w‖ ≤
        (faaDiBrunoBound n N : ℝ) * M_f * (max M_K 1) ^ N := by
    intro t ht
    have hcoeff : (t.coeff : ℝ) ≤ (faaDiBrunoBound n N : ℝ) := by
      exact_mod_cast faaTerms_coeff_le hord ht
    have hα_le : midxAbs t.α ≤ midxAbs α₀ := (faaTerms_midxAbs_α ht).1
    have hβ_le : midxAbs t.β ≤ midxAbs β₀ := (faaTerms_midxAbs_β ht).1
    have htot : midxAbs t.α + midxAbs t.β ≤ N := (Nat.add_le_add hα_le hβ_le).trans hord
    have hpos : α₀ + β₀ ≠ 0 → 1 ≤ midxAbs t.α + midxAbs t.β := by
      intro hne
      by_cases hα : α₀ ≠ 0
      · exact Nat.le_trans ((faaTerms_midxAbs_α ht).2 hα) (Nat.le_add_right _ _)
      · push Not at hα
        have hβ : β₀ ≠ 0 := by
          intro hβ0
          apply hne
          simp [hα, hβ0]
        exact Nat.le_trans ((faaTerms_midxAbs_β ht).2 hβ) (Nat.le_add_left _ _)
    have hf_le : ‖wirt t.α t.β f (K w)‖ ≤ M_f := hMf t.α t.β htot hpos
    have h_blk : ∀ (L : _root_.List ((Fin m → ℕ) × Fin n)) (S : Fin m → ℕ),
        (L.map Prod.fst).sum = S → midxAbs S ≤ N →
        (∀ x ∈ L, x.1 ≠ 0) →
        ∀ x ∈ L, ‖wirt x.1 0 (fun y => K y x.2) w‖ ≤ max M_K 1 := by
      intro L S hS hSN hnz x hx
      have hne0 : x.1 ≠ 0 := hnz x hx
      have h1_le : 1 ≤ midxAbs x.1 := by
        by_contra hlt
        have h0 : midxAbs x.1 = 0 := by omega
        apply hne0
        funext j
        have hj : x.1 j ≤ midxAbs x.1 :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change x.1 j = 0
        omega
      have hle_S : x.1 ≤ S := hS ▸ fst_le_list_sum L hx
      have hle_N : midxAbs x.1 ≤ N := (midxAbs_mono hle_S).trans hSN
      exact (hMK x.1 x.2 h1_le hle_N).trans (le_max_left _ _)
    have hhol_pow : ‖t.holProd K w‖ ≤ (max M_K 1) ^ t.holBlocks.length :=
      t.norm_holProd_le_pow (h_blk t.holBlocks α₀ (faaTerms_holBlocks_sum ht)
        (le_trans (Nat.le_add_right _ _) hord) (faaTerms_holBlocks_nonempty ht))
    have hanti_pow : ‖t.antiProd K w‖ ≤ (max M_K 1) ^ t.antiBlocks.length :=
      t.norm_antiProd_le_pow (h_blk t.antiBlocks β₀ (faaTerms_antiBlocks_sum ht)
        (le_trans (Nat.le_add_left _ _) hord) (faaTerms_antiBlocks_nonempty ht))
    have hlen_tot : t.holBlocks.length + t.antiBlocks.length ≤ N := by
      rw [← t.midxAbs_α, ← t.midxAbs_β]
      exact htot
    have hpow_le : (max M_K 1) ^ t.holBlocks.length * (max M_K 1) ^ t.antiBlocks.length ≤
        (max M_K 1) ^ N := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (le_max_right _ _) hlen_tot
    have hprod_le : ‖t.holProd K w‖ * ‖t.antiProd K w‖ ≤ (max M_K 1) ^ N :=
      (mul_le_mul hhol_pow hanti_pow (norm_nonneg _)
        (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)).trans hpow_le
    calc (t.coeff : ℝ) * ‖wirt t.α t.β f (K w)‖ * ‖t.holProd K w‖ * ‖t.antiProd K w‖
        = ((t.coeff : ℝ) * ‖wirt t.α t.β f (K w)‖) * (‖t.holProd K w‖ * ‖t.antiProd K w‖) := by
          ring
      _ ≤ ((faaDiBrunoBound n N : ℝ) * M_f) * (max M_K 1) ^ N := by
          refine mul_le_mul ?_ hprod_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) hMf_nonneg)
          exact mul_le_mul hcoeff hf_le (norm_nonneg _) (Nat.cast_nonneg _)
      _ = (faaDiBrunoBound n N : ℝ) * M_f * (max M_K 1) ^ N := by ring
  have hsum : ∑ _t ∈ faaTerms m n α₀ β₀, (faaDiBrunoBound n N : ℝ) * M_f * (max M_K 1) ^ N ≤
      (faaDiBrunoBound n N : ℝ) ^ 2 * M_f * (max M_K 1) ^ N := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((faaTerms m n α₀ β₀).card : ℝ) ≤ (faaDiBrunoBound n N : ℝ) := by
      exact_mod_cast faaTerms_card_le hord
    have hnonneg : 0 ≤ (faaDiBrunoBound n N : ℝ) * M_f * (max M_K 1) ^ N :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMf_nonneg)
        (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
    calc ((faaTerms m n α₀ β₀).card : ℝ) * ((faaDiBrunoBound n N : ℝ) * M_f * (max M_K 1) ^ N)
        ≤ (faaDiBrunoBound n N : ℝ) * ((faaDiBrunoBound n N : ℝ) * M_f * (max M_K 1) ^ N) :=
          mul_le_mul_of_nonneg_right hcard hnonneg
      _ = (faaDiBrunoBound n N : ℝ) ^ 2 * M_f * (max M_K 1) ^ N := by ring
  exact h1.trans ((Finset.sum_le_sum hterm).trans hsum)

/-- Entire-holomorphic uniform norm bound (for `NearIdComp.lean`): no `0`th-order `f` bound is
needed when `α₀ ≠ 0`, and `M_K ≥ 1` eliminates `max M_K 1`. -/
theorem faaDiBruno_holomorphic_uniform_norm_le {m n N : ℕ}
    {K : Cn m → Cn n} (hK : Differentiable ℂ K)
    {f : Cn n → ℂ} (hf : Differentiable ℂ f)
    {α₀ : Fin m → ℕ} (hα : α₀ ≠ 0) (hord : midxAbs α₀ ≤ N) (w : Cn m)
    {M_f M_K : ℝ} (hMf_nonneg : 0 ≤ M_f) (hMK_one : 1 ≤ M_K)
    (hMf : ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ N → ‖wirt α 0 f (K w)‖ ≤ M_f)
    (hMK : ∀ μ : Fin m → ℕ, ∀ r : Fin n, 1 ≤ midxAbs μ → midxAbs μ ≤ N →
      ‖wirt μ 0 (fun y => K y r) w‖ ≤ M_K) :
    ‖wirt α₀ 0 (f ∘ K) w‖ ≤ (faaDiBrunoBound n N : ℝ) ^ 2 * M_f * M_K ^ N := by
  rw [faaDiBruno_holomorphic_entire hK hf α₀ w]
  have h1 : ‖∑ t ∈ faaTerms m n α₀ 0, (t.coeff : ℂ) * wirt t.α 0 f (K w) * t.holProd K w‖ ≤
      ∑ t ∈ faaTerms m n α₀ 0, (t.coeff : ℝ) * ‖wirt t.α 0 f (K w)‖ * ‖t.holProd K w‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [norm_mul, Complex.norm_natCast]
  have hord' : midxAbs α₀ + midxAbs (0 : Fin m → ℕ) ≤ N := by simpa using hord
  have hterm : ∀ t ∈ faaTerms m n α₀ 0,
      (t.coeff : ℝ) * ‖wirt t.α 0 f (K w)‖ * ‖t.holProd K w‖ ≤
        (faaDiBrunoBound n N : ℝ) * M_f * M_K ^ N := by
    intro t ht
    have hcoeff : (t.coeff : ℝ) ≤ (faaDiBrunoBound n N : ℝ) := by
      exact_mod_cast faaTerms_coeff_le hord' ht
    have hα_pos : 1 ≤ midxAbs t.α := (faaTerms_midxAbs_α ht).2 hα
    have hα_le : midxAbs t.α ≤ N := (faaTerms_midxAbs_α ht).1.trans hord
    have hf_le : ‖wirt t.α 0 f (K w)‖ ≤ M_f := hMf t.α hα_pos hα_le
    have hhol_blk : ∀ b ∈ t.holBlocks, ‖wirt b.1 0 (fun y => K y b.2) w‖ ≤ M_K := by
      intro b hb
      have hne0 : b.1 ≠ 0 := faaTerms_holBlocks_nonempty ht b hb
      have h1_le : 1 ≤ midxAbs b.1 := by
        by_contra hlt
        have h0 : midxAbs b.1 = 0 := by omega
        apply hne0
        funext j
        have hj : b.1 j ≤ midxAbs b.1 :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change b.1 j = 0
        omega
      have hle_α : b.1 ≤ α₀ := (faaTerms_holBlocks_sum ht) ▸ fst_le_list_sum t.holBlocks hb
      exact hMK b.1 b.2 h1_le ((midxAbs_mono hle_α).trans hord)
    have hhol_pow : ‖t.holProd K w‖ ≤ M_K ^ N :=
      (t.norm_holProd_le_pow hhol_blk).trans
        (pow_le_pow_right₀ hMK_one (by simpa [t.midxAbs_α] using hα_le))
    calc (t.coeff : ℝ) * ‖wirt t.α 0 f (K w)‖ * ‖t.holProd K w‖
        ≤ ((faaDiBrunoBound n N : ℝ) * M_f) * M_K ^ N :=
          mul_le_mul (mul_le_mul hcoeff hf_le (norm_nonneg _) (Nat.cast_nonneg _))
            hhol_pow (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMf_nonneg)
      _ = (faaDiBrunoBound n N : ℝ) * M_f * M_K ^ N := by ring
  have hsum : ∑ _t ∈ faaTerms m n α₀ 0, (faaDiBrunoBound n N : ℝ) * M_f * M_K ^ N ≤
      (faaDiBrunoBound n N : ℝ) ^ 2 * M_f * M_K ^ N := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((faaTerms m n α₀ 0).card : ℝ) ≤ (faaDiBrunoBound n N : ℝ) := by
      exact_mod_cast faaTerms_card_le hord'
    have hnonneg : 0 ≤ (faaDiBrunoBound n N : ℝ) * M_f * M_K ^ N :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMf_nonneg)
        (pow_nonneg (le_trans zero_le_one hMK_one) _)
    calc ((faaTerms m n α₀ 0).card : ℝ) * ((faaDiBrunoBound n N : ℝ) * M_f * M_K ^ N)
        ≤ (faaDiBrunoBound n N : ℝ) * ((faaDiBrunoBound n N : ℝ) * M_f * M_K ^ N) :=
          mul_le_mul_of_nonneg_right hcard hnonneg
      _ = (faaDiBrunoBound n N : ℝ) ^ 2 * M_f * M_K ^ N := by ring
  exact h1.trans ((Finset.sum_le_sum hterm).trans hsum)

/-- Block-wise weight comparison (for `Thm73Q5.lean` and `Transfer.lean`): if every holomorphic
and antiholomorphic block `x = (μ, r)` satisfies `wt_tgt r ≤ wt_src μ`, then
`wt wt_tgt t.α t.β ≤ wt wt_src α₀ β₀`. -/
theorem faaDiBruno_wt_le_of_blocks {m n : ℕ} (wt_src : Fin m → ℝ) (wt_tgt : Fin n → ℝ)
    {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n} (ht : t ∈ faaTerms m n α₀ β₀)
    (hhol : ∀ b ∈ t.holBlocks, wt_tgt b.2 ≤ wt wt_src b.1 0)
    (hanti : ∀ c ∈ t.antiBlocks, wt_tgt c.2 ≤ wt wt_src c.1 0) :
    wt wt_tgt t.α t.β ≤ wt wt_src α₀ β₀ := by
  rw [t.wt_eq_sum_blocks ht wt_tgt, wt_sum_blocks wt_src ht]
  exact add_le_add (list_sum_map_le_real t.holBlocks _ _ hhol)
    (list_sum_map_le_real t.antiBlocks _ _ hanti)

/-- Strict block-wise weight inequality when at least one block has strict inequality `<`. -/
theorem faaDiBruno_wt_lt_of_blocks {m n : ℕ} (wt_src : Fin m → ℝ) (wt_tgt : Fin n → ℝ)
    {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n} (ht : t ∈ faaTerms m n α₀ β₀)
    (hhol : ∀ b ∈ t.holBlocks, wt_tgt b.2 ≤ wt wt_src b.1 0)
    (hanti : ∀ c ∈ t.antiBlocks, wt_tgt c.2 ≤ wt wt_src c.1 0)
    (hstrict : (∃ b ∈ t.holBlocks, wt_tgt b.2 < wt wt_src b.1 0) ∨
      (∃ c ∈ t.antiBlocks, wt_tgt c.2 < wt wt_src c.1 0)) :
    wt wt_tgt t.α t.β < wt wt_src α₀ β₀ := by
  rw [t.wt_eq_sum_blocks ht wt_tgt, wt_sum_blocks wt_src ht]
  rcases hstrict with hstrict_hol | hstrict_anti
  · exact add_lt_add_of_lt_of_le (list_sum_map_lt_real t.holBlocks _ _ hhol hstrict_hol)
      (list_sum_map_le_real t.antiBlocks _ _ hanti)
  · exact add_lt_add_of_le_of_lt (list_sum_map_le_real t.holBlocks _ _ hhol)
      (list_sum_map_lt_real t.antiBlocks _ _ hanti hstrict_anti)

/-- Linear/higher-order splitting for `β₀ = 0`, `α₀ ≠ 0` (for `JetTriangular.lean` Step 9). -/
theorem faaDiBruno_split_single_hol {m n N : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N : ℕ) f U)
    {α₀ : Fin m → ℕ} (hα : α₀ ≠ 0) (hord : midxAbs α₀ ≤ N)
    {w : Cn m} (hw : w ∈ V) :
    wirt α₀ 0 (f ∘ K) w =
      (∑ k : Fin n, dz k f (K w) * wirt α₀ 0 (fun y => K y k) w) +
      ∑ t ∈ (faaTerms m n α₀ 0).filter (fun t => decide (2 ≤ midxAbs t.α)),
        (t.coeff : ℂ) * wirt t.α t.β f (K w) * t.holProd K w * t.antiProd K w := by
  have hord' : midxAbs α₀ + midxAbs (0 : Fin m → ℕ) ≤ N := by simpa using hord
  rw [faaDiBruno_at hV hU hK hMaps hf hord' hw]
  rw [← Finset.sum_filter_add_sum_filter_not (faaTerms m n α₀ 0)
    (fun t => decide (midxAbs t.α = 1))]
  rw [Catlin.Standard.Holomorphic.faaTerms_filter_hol_length_one_sum hα K f w]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ht, hne1⟩
    have hpos := (faaTerms_midxAbs_α ht).2 hα
    have h1 : midxAbs t.α ≠ 1 := by simpa using hne1
    exact ⟨ht, by omega⟩
  · rintro ⟨ht, hge2⟩
    exact ⟨ht, by simpa using (by omega : midxAbs t.α ≠ 1)⟩

/-- Linear/higher-order splitting for `β₀ = Pi.single j 1`, `α₀ ≠ 0` (for `JetTriangular.lean`
Step 12). -/
theorem faaDiBruno_split_single_hol_unit_anti {m n N : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N : ℕ) f U)
    {α₀ : Fin m → ℕ} (hα : α₀ ≠ 0) (j : Fin m)
    (hord : midxAbs α₀ + 1 ≤ N) {w : Cn m} (hw : w ∈ V) :
    wirt α₀ (Pi.single j 1) (f ∘ K) w =
      (∑ k : Fin n, ∑ k' : Fin n,
        dz k (dzbar k' f) (K w) * wirt α₀ 0 (fun y => K y k) w *
          conj (dz j (fun y => K y k') w)) +
      ∑ t ∈ (faaTerms m n α₀ (Pi.single j 1)).filter (fun t => decide (2 ≤ midxAbs t.α)),
        (t.coeff : ℂ) * wirt t.α t.β f (K w) * t.holProd K w * t.antiProd K w := by
  have hord' : midxAbs α₀ + midxAbs (Pi.single j 1 : Fin m → ℕ) ≤ N := by
    simpa [Catlin.Standard.Holomorphic.midxAbs_single_nat] using hord
  rw [faaDiBruno_at hV hU hK hMaps hf hord' hw]
  rw [← Finset.sum_filter_add_sum_filter_not (faaTerms m n α₀ (Pi.single j 1))
    (fun t => decide (midxAbs t.α = 1))]
  rw [Catlin.Standard.Holomorphic.faaTerms_filter_hol_length_one_unit_anti_sum hα j K f w]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ht, hne1⟩
    have hpos := (faaTerms_midxAbs_α ht).2 hα
    have h1 : midxAbs t.α ≠ 1 := by simpa using hne1
    exact ⟨ht, by omega⟩
  · rintro ⟨ht, hge2⟩
    exact ⟨ht, by simpa using (by omega : midxAbs t.α ≠ 1)⟩

end Catlin.Cited
