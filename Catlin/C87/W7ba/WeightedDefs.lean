import Catlin.C87.W7ba.Standing
import Catlin.C84.W1a.Truncation

/-!
# Catlin.C87.W7ba.WeightedDefs

Weighted origin-vanishing classes `𝒜(t; Λ̃)`, `𝒜_+(t; Λ̃)`, homogeneous polynomial classes
`ℋ(t; Λ̃)`, vector-field classes `𝒱(w; Λ̃)`, Taylor truncations `H_t f` and `H^{\mathrm{vf}}_w X`,
and anisotropic dilations `δ_t(z)` for Chapter `W7ba` (Catlin 1987, §7, p. 172, with Erratum
`c87:err:W7b-p172-It`, blueprint definition `c87:aux:W7b-weighted-defs`, Definition 30.13):

* Directly reuses `C84.Aclass`, `C84.Hclass`, `C84.HclassFn`, `C84.Vclass`, `C84.Vclass10`,
  `C84.HclassVF`, `C84.HclassVF10`, `C84.pi`, `C84.piFn`, `C84.piVF`, `C84.piVF10`, and
  `C84.weightDilation` by definitional equality (`rfl`), parameterized by reciprocal weights
  `μ : Fin n → ℝ` (`μ_k = 1 / λ̃_k = listRecip n Λ_ext k`).
* Adds the strict/non-strict companion class `AclassPlus μ t` (`𝒜_+(t; Λ̃)`, vanishing for
  `|α + β|_{Λ̃} ≤ t`), `VclassPlus μ w`, and `VclassPlus10 μ w`.
* Provides list-weight specializations (`aclassList`, `aclassPlusList`, `hclassList`, `truncPolyList`,
  `truncFnList`, `truncVFList`, `truncVF10List`, `dilationList`) taking `Λ_ext : List ℝ` directly.
* `weightedDefs n μ`: primary definition structure `c87:aux:W7b-weighted-defs` certifying `0 < μ i`
  for all `i : Fin n`, instantiated from `Λ_ext ∈ GammaPrime n q T` via `weightedDefs.ofGammaPrime`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Strict vanishing classes `𝒜_+(t; Λ̃)` and `𝒱_+(w; Λ̃)` -/

/-- Strict weighted vanishing class `𝒜_+(t; Λ̃)` (`c87:aux:W7b-weighted-defs`): germs `f ∈ ℰ_0`
(`SmoothNear f 0`) whose Wirtinger derivatives `D^α D̄^β f(0)` vanish whenever `wt μ α β ≤ t`
(`μ_k = 1 / λ̃_k`). -/
def AclassPlus {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : Set (Cn n → ℂ) :=
  {f : Cn n → ℂ | SmoothNear f 0 ∧ ∀ α β : Fin n → ℕ, wt μ α β ≤ t → wirt α β f 0 = 0}

/-- Strict weighted complex vector-field class `𝒱_+(w; Λ̃)`: fields `X` whose `(1, 0)` and `(0, 1)`
coefficients `a_k, b_k` lie in `AclassPlus μ (μ k - w)`. -/
def VclassPlus {n : ℕ} (μ : Fin n → ℝ) (w : ℝ) : Set (CVField n) :=
  {X : CVField n | ∀ k : Fin n,
    X.coeff k ∈ AclassPlus μ (μ k - w) ∧ X.coeffBar k ∈ AclassPlus μ (μ k - w)}

/-- Strict weighted `(1, 0)` vector-field class `𝒱_+^{(1,0)}(w; Λ̃)`: `(1, 0)` fields `L` whose
coefficients `a_k` lie in `AclassPlus μ (μ k - w)`. -/
def VclassPlus10 {n : ℕ} (μ : Fin n → ℝ) (w : ℝ) : Set (VField n) :=
  {L : VField n | ∀ k : Fin n, L.coeff k ∈ AclassPlus μ (μ k - w)}

/-! ### 2. W7b truncations `H_t`, `H^{\mathrm{vf}}_w`, dilation `δ_t`, and list-weight wrappers -/

/-- Formal polynomial truncation `H_t f ∈ ℋ(t; Λ̃)` (`c87:aux:W7b-weighted-defs`), definitionally
equal to `C84.pi μ t f`. -/
noncomputable abbrev truncPoly {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) (f : Cn n → ℂ) : Poly (Fin n) :=
  C84.pi μ t f

/-- Function-level truncation `H_t f : ℂⁿ → ℂ` (`c87:aux:W7b-weighted-defs`), definitionally equal
to `C84.piFn μ t f = Poly.toFn (C84.pi μ t f)`. -/
noncomputable abbrev truncFn {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) (f : Cn n → ℂ) : Cn n → ℂ :=
  C84.piFn μ t f

/-- Complex vector-field truncation `H^{\mathrm{vf}}_w X` (`c87:aux:W7b-weighted-defs`),
definitionally equal to `C84.piVF μ w X`. -/
noncomputable abbrev truncVF {n : ℕ} (μ : Fin n → ℝ) (w : ℝ) (X : CVField n) : CVField n :=
  C84.piVF μ w X

/-- `(1, 0)` vector-field truncation `H^{\mathrm{vf}}_w L` (`c87:aux:W7b-weighted-defs`),
definitionally equal to `C84.piVF10 μ w L`. -/
noncomputable abbrev truncVF10 {n : ℕ} (μ : Fin n → ℝ) (w : ℝ) (L : VField n) : VField n :=
  C84.piVF10 μ w L

/-- Weighted anisotropic dilation `δ_t(z) = (t^{1/λ̃_1} z_1, …, t^{1/λ̃_n} z_n)`
(`c87:aux:W7b-weighted-defs`), definitionally equal to `C84.weightDilation μ t z`. -/
noncomputable abbrev dilationWt {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) (z : Cn n) : Cn n :=
  C84.weightDilation μ t z

/-- List-weight specialization `𝒜(t; Λ̃)` for `Λ_ext : List ℝ`. -/
noncomputable abbrev aclassList (n : ℕ) (Λ_ext : _root_.List ℝ) (t : ℝ) : Set (Cn n → ℂ) :=
  C84.Aclass (listRecip n Λ_ext) t

/-- List-weight specialization `𝒜_+(t; Λ̃)` for `Λ_ext : List ℝ`. -/
noncomputable abbrev aclassPlusList (n : ℕ) (Λ_ext : _root_.List ℝ) (t : ℝ) : Set (Cn n → ℂ) :=
  AclassPlus (listRecip n Λ_ext) t

/-- List-weight specialization `ℋ(t; Λ̃)` for `Λ_ext : List ℝ`. -/
noncomputable abbrev hclassList (n : ℕ) (Λ_ext : _root_.List ℝ) (t : ℝ) : Set (Poly (Fin n)) :=
  C84.Hclass (listRecip n Λ_ext) t

/-- List-weight specialization `𝒱(w; Λ̃)` for `Λ_ext : List ℝ`. -/
noncomputable abbrev vclassList (n : ℕ) (Λ_ext : _root_.List ℝ) (w : ℝ) : Set (CVField n) :=
  C84.Vclass (listRecip n Λ_ext) w

/-- List-weight specialization `𝒱^{(1,0)}(w; Λ̃)` for `Λ_ext : List ℝ`. -/
noncomputable abbrev vclass10List (n : ℕ) (Λ_ext : _root_.List ℝ) (w : ℝ) : Set (VField n) :=
  C84.Vclass10 (listRecip n Λ_ext) w

/-- List-weight polynomial truncation `H_t f` for `Λ_ext : List ℝ`. -/
noncomputable abbrev truncPolyList {n : ℕ} (Λ_ext : _root_.List ℝ) (t : ℝ) (f : Cn n → ℂ) :
    Poly (Fin n) :=
  C84.pi (listRecip n Λ_ext) t f

/-- List-weight function truncation `H_t f` for `Λ_ext : List ℝ`. -/
noncomputable abbrev truncFnList {n : ℕ} (Λ_ext : _root_.List ℝ) (t : ℝ) (f : Cn n → ℂ) :
    Cn n → ℂ :=
  C84.piFn (listRecip n Λ_ext) t f

/-- List-weight complex vector-field truncation `H^{\mathrm{vf}}_w X` for `Λ_ext : List ℝ`. -/
noncomputable abbrev truncVFList {n : ℕ} (Λ_ext : _root_.List ℝ) (w : ℝ) (X : CVField n) :
    CVField n :=
  C84.piVF (listRecip n Λ_ext) w X

/-- List-weight `(1, 0)` vector-field truncation `H^{\mathrm{vf}}_w L` for `Λ_ext : List ℝ`. -/
noncomputable abbrev truncVF10List {n : ℕ} (Λ_ext : _root_.List ℝ) (w : ℝ) (L : VField n) :
    VField n :=
  C84.piVF10 (listRecip n Λ_ext) w L

/-- List-weight dilation `δ_t(z)` for `Λ_ext : List ℝ`. -/
noncomputable abbrev dilationList {n : ℕ} (Λ_ext : _root_.List ℝ) (t : ℝ) (z : Cn n) : Cn n :=
  C84.weightDilation (listRecip n Λ_ext) t z

/-! ### 3. Primary definition node `Catlin.C87.W7b.weightedDefs` (`c87:aux:W7b-weighted-defs`) -/

/-- [c87:aux:W7b-weighted-defs] Bundled finite reciprocal-weight context `μ_k = 1 / λ̃_k > 0`
exposing the weighted classes `𝒜(t; Λ̃)`, `𝒜_+(t; Λ̃)`, `ℋ(t; Λ̃)`, `𝒱(w; Λ̃)`, truncations
`H_t`, `H^{\mathrm{vf}}_w`, and dilation `δ_t` (Catlin 1987, §7, p. 172, Definition 30.13). -/
structure weightedDefs (n : ℕ) (μ : Fin n → ℝ) : Prop where
  /-- Every reciprocal weight `μ_i = 1 / λ̃_i` is strictly positive (`λ̃_i ∈ (0, ∞)`). -/
  recip_pos : ∀ i : Fin n, 0 < μ i

namespace weightedDefs

variable {n : ℕ} {μ : Fin n → ℝ}

/-- Class `𝒜(t; Λ̃)` (`C84.Aclass μ t`). -/
def aclass (_ : weightedDefs n μ) (t : ℝ) : Set (Cn n → ℂ) := C84.Aclass μ t

/-- Class `𝒜_+(t; Λ̃)` (`AclassPlus μ t`). -/
def aclassPlus (_ : weightedDefs n μ) (t : ℝ) : Set (Cn n → ℂ) := AclassPlus μ t

/-- Class `ℋ(t; Λ̃)` (`C84.Hclass μ t`). -/
def hclass (_ : weightedDefs n μ) (t : ℝ) : Set (Poly (Fin n)) := C84.Hclass μ t

/-- Function-level class `ℋ(t; Λ̃)` (`C84.HclassFn μ t`). -/
def hclassFn (_ : weightedDefs n μ) (t : ℝ) : Set (Cn n → ℂ) := C84.HclassFn μ t

/-- Vector-field class `𝒱(w; Λ̃)` (`C84.Vclass μ w`). -/
def vclass (_ : weightedDefs n μ) (w : ℝ) : Set (CVField n) := C84.Vclass μ w

/-- `(1, 0)` vector-field class `𝒱^{(1,0)}(w; Λ̃)` (`C84.Vclass10 μ w`). -/
def vclass10 (_ : weightedDefs n μ) (w : ℝ) : Set (VField n) := C84.Vclass10 μ w

/-- Polynomial truncation `H_t f` (`C84.pi μ t f`). -/
noncomputable def H (_ : weightedDefs n μ) (t : ℝ) (f : Cn n → ℂ) : Poly (Fin n) :=
  C84.pi μ t f

/-- Function truncation `H_t f` (`C84.piFn μ t f`). -/
noncomputable def Hfn (_ : weightedDefs n μ) (t : ℝ) (f : Cn n → ℂ) : Cn n → ℂ :=
  C84.piFn μ t f

/-- Complex vector-field truncation `H^{\mathrm{vf}}_w X` (`C84.piVF μ w X`). -/
noncomputable def Hvf (_ : weightedDefs n μ) (w : ℝ) (X : CVField n) : CVField n :=
  C84.piVF μ w X

/-- `(1, 0)` vector-field truncation `H^{\mathrm{vf}}_w L` (`C84.piVF10 μ w L`). -/
noncomputable def Hvf10 (_ : weightedDefs n μ) (w : ℝ) (L : VField n) : VField n :=
  C84.piVF10 μ w L

/-- Weighted dilation `δ_t(z)` (`C84.weightDilation μ t z`). -/
noncomputable def dil (_ : weightedDefs n μ) (t : ℝ) (z : Cn n) : Cn n :=
  C84.weightDilation μ t z

/-- Canonical instantiation of `weightedDefs` from any `Λ_ext ∈ GammaPrime n q T`. -/
theorem ofGammaPrime {q T : ℕ} {Λ_ext : _root_.List ℝ} (hΛ : Λ_ext ∈ GammaPrime n q T) :
    weightedDefs n (listRecip n Λ_ext) where
  recip_pos i := by
    rw [← inv_tildeLambdaVec_eq_listRecip (ne_nil_of_mem_GammaPrime hΛ) i]
    exact inv_pos.mpr (tildeLambdaVec_pos_of_mem_GammaPrime hΛ i)

/-- Canonical instantiation of `weightedDefs` from a finite `C84.Weight n`. -/
theorem ofC84Weight {Λ : C84.Weight n} (hfin : Λ.IsFinite) :
    weightedDefs n Λ.recip where
  recip_pos := Λ.isFinite_iff_recip_pos.mp hfin

end weightedDefs

/-! ### 4. Core algebraic, truncation, and dilation API (`0 sorry`) -/

section WeightedAPI

variable {n : ℕ} {μ : Fin n → ℝ}

@[simp] theorem mem_AclassPlus_iff {t : ℝ} {f : Cn n → ℂ} :
    f ∈ AclassPlus μ t ↔
      SmoothNear f 0 ∧ ∀ α β : Fin n → ℕ, wt μ α β ≤ t → wirt α β f 0 = 0 := Iff.rfl

theorem AclassPlus_subset_Aclass (μ : Fin n → ℝ) (t : ℝ) :
    AclassPlus μ t ⊆ C84.Aclass μ t :=
  fun _ ⟨hsm, hvan⟩ => ⟨hsm, fun α β hlt => hvan α β hlt.le⟩

theorem AclassPlus.mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    AclassPlus μ t₂ ⊆ AclassPlus μ t₁ :=
  fun _ ⟨hsm, hvan⟩ => ⟨hsm, fun α β hle => hvan α β (hle.trans ht)⟩

theorem Aclass_subset_AclassPlus_of_lt {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    C84.Aclass μ t₂ ⊆ AclassPlus μ t₁ :=
  fun _ ⟨hsm, hvan⟩ => ⟨hsm, fun α β hle => hvan α β (lt_of_le_of_lt hle ht)⟩

theorem zero_mem_AclassPlus (μ : Fin n → ℝ) (t : ℝ) :
    (0 : Cn n → ℂ) ∈ AclassPlus μ t := by
  have h0_mem : (0 : Cn n → ℂ) ∈ C84.Aclass μ (t + 1) := C84.zero_mem_Aclass μ (t + 1)
  exact Aclass_subset_AclassPlus_of_lt (by linarith) h0_mem

theorem AclassPlus.eval_zero_eq_zero {t : ℝ} (ht : 0 ≤ t) {f : Cn n → ℂ}
    (hf : f ∈ AclassPlus μ t) : f 0 = 0 := by
  have hw0 : wt μ (0 : Fin n → ℕ) (0 : Fin n → ℕ) ≤ t := by simp [wt, ht]
  simpa [wirt_zero] using hf.2 0 0 hw0

/-- A germ `f ∈ 𝒜_+(t; Λ̃)` has vanishing `t`-homogeneous truncation `H_t f = 0`. -/
theorem truncPoly_eq_zero_of_mem_AclassPlus {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ AclassPlus μ t) :
    truncPoly μ t f = 0 := by
  by_cases hμ : ∀ i : Fin n, 0 < μ i
  · apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_zero, C84.zcoeff_pi hμ]
    split_ifs with hwt
    · rw [hf.2 α β hwt.le, zero_div]
    · rfl
  · exact C84.pi_of_not_pos hμ t f

theorem truncFn_eq_zero_of_mem_AclassPlus {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ AclassPlus μ t) :
    truncFn μ t f = 0 := by
  have h0 : C84.pi μ t f = 0 := truncPoly_eq_zero_of_mem_AclassPlus hf
  unfold truncFn C84.piFn
  rw [h0]
  funext z
  simp

theorem VclassPlus_subset_Vclass (μ : Fin n → ℝ) (w : ℝ) :
    VclassPlus μ w ⊆ C84.Vclass μ w :=
  fun _ hX k => ⟨AclassPlus_subset_Aclass μ _ (hX k).1, AclassPlus_subset_Aclass μ _ (hX k).2⟩

theorem VclassPlus10_subset_Vclass10 (μ : Fin n → ℝ) (w : ℝ) :
    VclassPlus10 μ w ⊆ C84.Vclass10 μ w :=
  fun _ hL k => AclassPlus_subset_Aclass μ _ (hL k)

theorem truncPoly_mem_Hclass (μ : Fin n → ℝ) (t : ℝ) (f : Cn n → ℂ) :
    truncPoly μ t f ∈ C84.Hclass μ t :=
  C84.pi_mem_Hclass μ t f

theorem truncFn_mem_HclassFn (μ : Fin n → ℝ) (t : ℝ) (f : Cn n → ℂ) :
    truncFn μ t f ∈ C84.HclassFn μ t :=
  C84.piFn_mem_HclassFn μ t f

theorem truncVF_mem_HclassVF (μ : Fin n → ℝ) (w : ℝ) (X : CVField n) :
    truncVF μ w X ∈ C84.HclassVF μ w :=
  C84.piVF_mem_HclassVF μ w X

theorem truncVF10_mem_HclassVF10 (μ : Fin n → ℝ) (w : ℝ) (L : VField n) :
    truncVF10 μ w L ∈ C84.HclassVF10 μ w :=
  C84.piVF10_mem_HclassVF10 μ w L

@[simp] theorem dilationWt_zero_pt (μ : Fin n → ℝ) (t : ℝ) :
    dilationWt μ t (0 : Cn n) = 0 := by
  apply Cn.ext
  intro i
  simp [dilationWt, C84.weightDilation]

theorem dilationWt_mul (μ : Fin n → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : Cn n) :
    dilationWt μ (s * t) z = dilationWt μ s (dilationWt μ t z) := by
  apply Cn.ext
  intro i
  change (((s * t) ^ (μ i) : ℝ) : ℂ) * z i =
    ((s ^ (μ i) : ℝ) : ℂ) * (((t ^ (μ i) : ℝ) : ℂ) * z i)
  rw [Real.mul_rpow hs ht, Complex.ofReal_mul, mul_assoc]

theorem dilationWt_mapsTo_polydiscR (hμ : ∀ i : Fin n, 0 < μ i) {t R : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Set.MapsTo (dilationWt μ t) (polydiscR n R) (polydiscR n R) := by
  intro z hz i
  change ‖((t ^ (μ i) : ℝ) : ℂ) * z i‖ < R
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
  calc t ^ (μ i) * ‖z i‖
      ≤ 1 * ‖z i‖ := mul_le_mul_of_nonneg_right (Real.rpow_le_one ht0 ht1 (hμ i).le) (norm_nonneg _)
    _ = ‖z i‖ := one_mul _
    _ < R := hz i

theorem dilationWt_mapsTo_closedPolydiscR (hμ : ∀ i : Fin n, 0 < μ i) {t R : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Set.MapsTo (dilationWt μ t) (closedPolydiscR n R) (closedPolydiscR n R) := by
  intro z hz i
  change ‖((t ^ (μ i) : ℝ) : ℂ) * z i‖ ≤ R
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
  calc t ^ (μ i) * ‖z i‖
      ≤ 1 * ‖z i‖ := mul_le_mul_of_nonneg_right (Real.rpow_le_one ht0 ht1 (hμ i).le) (norm_nonneg _)
    _ = ‖z i‖ := one_mul _
    _ ≤ R := hz i

end WeightedAPI

end Catlin.C87.W7b
