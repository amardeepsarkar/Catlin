import Mathlib
import Catlin.Standard.FourierSobolev.FourierL2

/-!
# Catlin.Standard.FourierSobolev.TangentialMultiplier

General Mathlib-based theory of tangential Fourier multipliers on `E × ℝ` (and Fourier multipliers
on `E`) for finite-dimensional real inner product spaces `E`, supporting `found:tangential-multiplier`
(`Catlin/Cited/TangentialMultiplier.lean`) and downstream `W5` chapters (`c87:lem:2.5`,
`pde:thm:lemma-E`, `pde:lem:W5-localize`, `pde:lem:W5-frame-commutator-sum`, `pde:prop:W5-boundary`):

1. **Temperate growth equivalences:** Equivalence between `Function.HasTemperateGrowth m` and
   Japanese-bracket polynomial bounds `‖iteratedFDeriv ℝ n m ξ‖ ≤ C_n ⟨ξ⟩^{N_n}`, sufficiency of
   coordinate multi-index derivative bounds `‖∂^β m(ξ)‖ ≤ C_β ⟨ξ⟩^{N_β}`, Bessel potential symbols
   `⟨ξ⟩^t`, and compactly supported smooth functions `C_c^∞`.
2. **Unitary `(2π)^{-d/2}` scaling bridge:** Exact identification of the `(2π)^{-d/2}`-normalized
   multiplier `unitaryFourierMultFn m f` with `SchwartzMap.fourierMultiplierCLM ℂ (m ∘ ((2π) • ·))`
   on `𝓢(E, ℂ)`, giving Schwartz preservation, commutation with directional derivatives `∂_v` and
   `fderiv ℝ`, and multiplicativity `m₁(D) ∘ m₂(D) = (m₁ * m₂)(D)`.
3. **Tangential multiplier on `E × ℝ`:** Lifting `m : E → ℂ` to `(η, σ) ↦ m((2π) • η)` on
   `WithLp 2 (E × ℝ)`, constructing `tangentialMultCLM m : 𝓢(E × ℝ, ℂ) →L[ℂ] 𝓢(E × ℝ, ℂ)`, and
   proving the Fubini + 1D Fourier inversion identification
   `tangentialMultCLM m g (x, r) = tangentialMultFn m g (x, r)`, slicewise compatibility
   `sliceSchwartzCLM r (tangentialMultCLM m g) = unitaryFourierMultCLM m (sliceSchwartzCLM r g)`,
   commutation with all directional derivatives `∂_v` (including `∂_r` and `∂_{x_α}`) and `fderiv ℝ`,
   and composition `m₁(D_x) ∘ m₂(D_x) = (m₁ * m₂)(D_x)`.
4. **`C_c^∞` and `𝒮` stability:** Embedding `C_c^∞ ⊂ 𝒮`, closure of `C_c^∞` under multiplication,
   and closure of `𝒮` (in fact into `C_c^∞`) under multiplication by `C_c^∞` (complex or real).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate FourierTransform LineDeriv Topology SchwartzMap
open MeasureTheory

namespace Catlin.Standard.FourierSobolev.TangentialMultiplier

section TemperateGrowthAndBrackets

section BracketNormOnly

variable {E : Type*} [NormedAddCommGroup E]

/-- Japanese bracket `⟨x⟩ = √(1 + ‖x‖²)` on a normed additive group. -/
noncomputable def japaneseBracket' (x : E) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

theorem one_le_japaneseBracket' (x : E) : 1 ≤ japaneseBracket' x := by
  unfold japaneseBracket'
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])

theorem japaneseBracket'_pos (x : E) : 0 < japaneseBracket' x :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket' x)

theorem japaneseBracket'_le_one_add_norm (x : E) : japaneseBracket' x ≤ 1 + ‖x‖ := by
  unfold japaneseBracket'
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg x]

theorem one_add_norm_le_sqrt_two_mul_japaneseBracket' (x : E) :
    1 + ‖x‖ ≤ Real.sqrt 2 * japaneseBracket' x := by
  unfold japaneseBracket'
  rw [← Real.sqrt_mul (by positivity)]
  have h1 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by
    nlinarith [sq_nonneg (1 - ‖x‖)]
  calc 1 + ‖x‖
      = Real.sqrt ((1 + ‖x‖) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (2 * (1 + ‖x‖ ^ 2)) := Real.sqrt_le_sqrt h1

end BracketNormOnly

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasTemperateGrowth_iff_japaneseBracket {f : E → F} :
    f.HasTemperateGrowth ↔
      ContDiff ℝ ∞ f ∧
        ∀ n : ℕ, ∃ (N C : ℝ), 0 ≤ C ∧
          ∀ x : E, ‖iteratedFDeriv ℝ n f x‖ ≤ C * japaneseBracket' x ^ N := by
  constructor
  · intro hf
    refine ⟨hf.1, fun n => ?_⟩
    obtain ⟨k, C, hC⟩ := hf.2 n
    let C' : ℝ := max C 0 * (Real.sqrt 2) ^ k
    refine ⟨(k : ℝ), C', by positivity, fun x => ?_⟩
    have h1 := hC x
    have h2 : C * (1 + ‖x‖) ^ k ≤ max C 0 * (Real.sqrt 2 * japaneseBracket' x) ^ k := by
      refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
      exact pow_le_pow_left₀ (by positivity)
        (one_add_norm_le_sqrt_two_mul_japaneseBracket' x) k
    calc ‖iteratedFDeriv ℝ n f x‖
        ≤ C * (1 + ‖x‖) ^ k := h1
      _ ≤ max C 0 * (Real.sqrt 2 * japaneseBracket' x) ^ k := h2
      _ = C' * japaneseBracket' x ^ (k : ℝ) := by
          rw [mul_pow, Real.rpow_natCast]
          dsimp [C']
          ring
  · rintro ⟨hsmooth, hbound⟩
    refine ⟨hsmooth, fun n => ?_⟩
    obtain ⟨N, C, hC_nonneg, hC⟩ := hbound n
    let k : ℕ := Nat.ceil (max N 0)
    refine ⟨k, C, fun x => ?_⟩
    have hjb1 : 1 ≤ japaneseBracket' x := one_le_japaneseBracket' x
    have hN_le_k : N ≤ (k : ℝ) := (le_max_left N 0).trans (Nat.le_ceil _)
    have hrpow1 : japaneseBracket' x ^ N ≤ japaneseBracket' x ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hjb1 hN_le_k
    have hrpow2 : japaneseBracket' x ^ (k : ℝ) ≤ (1 + ‖x‖) ^ k := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (japaneseBracket'_pos x).le
        (japaneseBracket'_le_one_add_norm x) k
    exact (hC x).trans (mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) hC_nonneg)

theorem hasTemperateGrowth_japaneseBracket'_rpow {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (t : ℝ) :
    (fun x : H => ((japaneseBracket' x ^ t : ℝ) : ℂ)).HasTemperateGrowth := by
  have hbase : (fun x : H => (1 + ‖x‖ ^ 2) ^ (t / 2)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow H (t / 2)
  have heq : (fun x : H => japaneseBracket' x ^ t) =
      fun x : H => (1 + ‖x‖ ^ 2) ^ (t / 2) := by
    funext x
    unfold japaneseBracket'
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hr : (fun x : H => japaneseBracket' x ^ t).HasTemperateGrowth := by
    rw [heq]
    exact hbase
  exact Complex.hasTemperateGrowth_ofReal.comp hr

theorem hasTemperateGrowth_of_compactSupport {f : E → F}
    (hsmooth : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    f.HasTemperateGrowth :=
  hsupp.hasTemperateGrowth hsmooth

end TemperateGrowthAndBrackets

section CoordinateDerivatives

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional derivative `∂_v f(x) = Df(x) v`. -/
noncomputable def dirDeriv (v : E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x v

/-- Coordinate multi-index directional derivative `∂^β f` along an orthonormal basis `b`. -/
noncomputable def coordMultiDeriv (b : OrthonormalBasis (Fin d) ℝ E)
    (β : Fin d → ℕ) (f : E → F) : E → F :=
  (List.finRange d).foldr (fun i acc => (dirDeriv (b i))^[β i] acc) f

/-- Multi-index counting occurrences of each index `i : Fin d` in a tuple `p : Fin n → Fin d`. -/
def countMultiIdx {n : ℕ} (p : Fin n → Fin d) : Fin d → ℕ :=
  fun i => (Finset.univ.filter fun k : Fin n => p k = i).card

theorem contDiff_dirDeriv (v : E) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dirDeriv v f) := by
  have hf1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ F v).contDiff.comp hf1

theorem dirDeriv_comm (u v : E) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    dirDeriv u (dirDeriv v f) = dirDeriv v (dirDeriv u f) := by
  funext x
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt).isSymmSndFDerivAt (n := ∞) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hclm (w : E) :
      fderiv ℝ (dirDeriv w f) x =
        (ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  change fderiv ℝ (dirDeriv v f) x u = fderiv ℝ (dirDeriv u f) x v
  rw [hclm v, hclm u]
  exact hsymm.eq u v

theorem contDiff_iterate_dirDeriv (v : E) (k : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ ((dirDeriv v)^[k] f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_dirDeriv v (ih hf)

theorem dirDeriv_iterate_comm (u v : E) (k : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    dirDeriv u ((dirDeriv v)^[k] f) = (dirDeriv v)^[k] (dirDeriv u f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [dirDeriv_comm u v (contDiff_iterate_dirDeriv v k hf), ih hf]

theorem contDiff_foldr_dirDeriv (b : OrthonormalBasis (Fin d) ℝ E)
    (l : List (Fin d)) (β : Fin d → ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (l.foldr (fun i acc => (dirDeriv (b i))^[β i] acc) f) := by
  induction l with
  | nil => exact hf
  | cons a l ih =>
    exact contDiff_iterate_dirDeriv (b a) (β a) ih

theorem contDiff_coordMultiDeriv (b : OrthonormalBasis (Fin d) ℝ E)
    (β : Fin d → ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (coordMultiDeriv b β f) :=
  contDiff_foldr_dirDeriv b (List.finRange d) β hf

private theorem foldr_congr_update (b : OrthonormalBasis (Fin d) ℝ E)
    (i₀ : Fin d) (l : List (Fin d)) (β : Fin d → ℕ) (hnot : i₀ ∉ l) (f : E → F) :
    l.foldr (fun i acc => (dirDeriv (b i))^[Function.update β i₀ (β i₀ + 1) i] acc) f =
      l.foldr (fun i acc => (dirDeriv (b i))^[β i] acc) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hne : a ≠ i₀ := fun he => hnot (by simp [he])
    have hnot' : i₀ ∉ l := fun hm => hnot (List.mem_cons_of_mem a hm)
    simp only [List.foldr_cons, Function.update_of_ne hne, ih hnot']

private theorem dirDeriv_foldr_nodup (b : OrthonormalBasis (Fin d) ℝ E)
    (i₀ : Fin d) (l : List (Fin d)) (β : Fin d → ℕ) (hnodup : l.Nodup) (hmem : i₀ ∈ l)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    dirDeriv (b i₀) (l.foldr (fun i acc => (dirDeriv (b i))^[β i] acc) f) =
      l.foldr (fun i acc => (dirDeriv (b i))^[Function.update β i₀ (β i₀ + 1) i] acc) f := by
  induction l with
  | nil => cases hmem
  | cons a l ih =>
    rcases List.nodup_cons.mp hnodup with ⟨ha_not, hl_nodup⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_l
    · simp only [List.foldr_cons, Function.update_self]
      rw [← Function.iterate_succ_apply' (dirDeriv (b i₀)) (β i₀),
        foldr_congr_update b i₀ l β ha_not f]
    · have hne : a ≠ i₀ := fun he => ha_not (he ▸ hmem_l)
      simp only [List.foldr_cons, Function.update_of_ne hne]
      rw [dirDeriv_iterate_comm (b i₀) (b a) (β a) (contDiff_foldr_dirDeriv b l β hf),
        ih hl_nodup hmem_l]

theorem dirDeriv_coordMultiDeriv (b : OrthonormalBasis (Fin d) ℝ E)
    (i₀ : Fin d) (β : Fin d → ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    dirDeriv (b i₀) (coordMultiDeriv b β f) =
      coordMultiDeriv b (Function.update β i₀ (β i₀ + 1)) f :=
  dirDeriv_foldr_nodup b i₀ (List.finRange d) β (List.nodup_finRange d) (List.mem_finRange i₀) hf

private theorem countMultiIdx_cons {n : ℕ} (p : Fin (n + 1) → Fin d) :
    countMultiIdx p = Function.update (countMultiIdx (p ∘ Fin.succ)) (p 0)
      (countMultiIdx (p ∘ Fin.succ) (p 0) + 1) := by
  ext i
  by_cases hi : p 0 = i
  · subst hi
    simp only [countMultiIdx, Finset.card_filter, Fin.sum_univ_succ, ↓reduceIte,
      Function.update_self, Function.comp_apply]
    ring
  · simp only [countMultiIdx, Finset.card_filter, Fin.sum_univ_succ, hi, ↓reduceIte,
      Function.update_of_ne (Ne.symm hi), Function.comp_apply, zero_add]

theorem iteratedFDeriv_basis_eq_coordMultiDeriv (b : OrthonormalBasis (Fin d) ℝ E)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ∀ (n : ℕ) (p : Fin n → Fin d) (x : E),
      iteratedFDeriv ℝ n f x (fun k => b (p k)) = coordMultiDeriv b (countMultiIdx p) f x
  | 0, p, x => by
    have h0 : countMultiIdx p = 0 := by
      ext i
      simp [countMultiIdx]
    rw [h0]
    simp only [coordMultiDeriv, Pi.zero_apply, Function.iterate_zero_apply]
    have hfold : ∀ (l : List (Fin d)), l.foldr (fun _ acc => acc) f = f := by
      intro l
      induction l with
      | nil => rfl
      | cons _ l ih => exact ih
    rw [hfold]
    simp
  | n + 1, p, x => by
    have hsucc := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := n) (f := f) (x := x)
      (fun k => b (p k))
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)) x
    have htail : (fun y : E => iteratedFDeriv ℝ n f y (Fin.tail (fun k => b (p k)))) =
        coordMultiDeriv b (countMultiIdx (p ∘ Fin.succ)) f := by
      funext y
      exact iteratedFDeriv_basis_eq_coordMultiDeriv b hf n (p ∘ Fin.succ) y
    rw [hsucc, ← fderiv_continuousMultilinear_apply_const_apply hdiff (Fin.tail fun k => b (p k)) (b (p 0)),
      htail]
    change dirDeriv (b (p 0)) (coordMultiDeriv b (countMultiIdx (p ∘ Fin.succ)) f) x = _
    rw [dirDeriv_coordMultiDeriv b (p 0) (countMultiIdx (p ∘ Fin.succ)) hf,
      ← countMultiIdx_cons]

theorem norm_iteratedFDeriv_le_sum_coordMultiDeriv [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin d) ℝ E) {f : E → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n f x‖ ≤
      ∑ p : Fin n → Fin d, ‖coordMultiDeriv b (countMultiIdx p) f x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  have hv : ∀ k : Fin n, v k = ∑ j : Fin d, (inner ℝ (v k) (b j)) • b j := fun k => by
    simpa [real_inner_comm] using (b.sum_repr' (v k)).symm
  have hexp :
      iteratedFDeriv ℝ n f x v =
        ∑ p : Fin n → Fin d,
          (∏ k : Fin n, inner ℝ (v k) (b (p k))) • iteratedFDeriv ℝ n f x (fun k => b (p k)) := by
    have h1 : iteratedFDeriv ℝ n f x v =
        iteratedFDeriv ℝ n f x (fun k => ∑ j : Fin d, (inner ℝ (v k) (b j)) • b j) := by
      congr 1; funext k; exact hv k
    rw [h1, ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [ContinuousMultilinearMap.map_smul_univ]
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [norm_smul, Real.norm_eq_abs, iteratedFDeriv_basis_eq_coordMultiDeriv b hf n p x, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.abs_prod]
  gcongr with k _
  calc |inner ℝ (v k) (b (p k))|
      ≤ ‖v k‖ * ‖b (p k)‖ := abs_real_inner_le_norm _ _
    _ = ‖v k‖ := by rw [b.norm_eq_one, mul_one]

theorem hasTemperateGrowth_of_coordMultiDeriv_japaneseBracket [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin d) ℝ E) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ β : Fin d → ℕ, ∃ (N C : ℝ), 0 ≤ C ∧
      ∀ x : E, ‖coordMultiDeriv b β f x‖ ≤ C * japaneseBracket' x ^ N) :
    f.HasTemperateGrowth := by
  rw [hasTemperateGrowth_iff_japaneseBracket]
  refine ⟨hf, fun n => ?_⟩
  choose N C hC_nonneg hC using hb
  let Nsum : ℝ := ∑ p : Fin n → Fin d, max (N (countMultiIdx p)) 0
  let Ctot : ℝ := ∑ p : Fin n → Fin d, C (countMultiIdx p)
  refine ⟨Nsum, Ctot, Finset.sum_nonneg fun p _ => hC_nonneg _, fun x => ?_⟩
  refine (norm_iteratedFDeriv_le_sum_coordMultiDeriv b hf n x).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  refine (hC (countMultiIdx p) x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hC_nonneg _)
  refine Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket' x) ?_
  have hle1 : N (countMultiIdx p) ≤ max (N (countMultiIdx p)) 0 := le_max_left _ _
  have hle2 : max (N (countMultiIdx p)) 0 ≤ Nsum :=
    Finset.single_le_sum (f := fun q : Fin n → Fin d => max (N (countMultiIdx q)) 0)
      (fun q _ => le_max_right (N (countMultiIdx q)) 0) hp
  exact hle1.trans hle2

end CoordinateDerivatives

section UnitaryFourierScaling

section UnitaryOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasTemperateGrowth_rescale {m : E → ℂ} (hm : m.HasTemperateGrowth) :
    (fun η : E => m ((2 * Real.pi) • η)).HasTemperateGrowth :=
  hm.comp ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise unitary Fourier multiplier `m(D) f = ℱ⁻¹(m · ℱ f)` on `E → ℂ`. -/
noncomputable def unitaryFourierMultFn (m : E → ℂ) (f : E → ℂ) : E → ℂ :=
  fun x => unitaryFourierInvIntegral (fun ξ => m ξ * unitaryFourierIntegral f ξ) x

/-- Rescaled multiplier `ξ ↦ m((2π) • ξ)` as a continuous linear map on `𝓢(E, ℂ)`. -/
noncomputable def unitaryFourierMultCLM (m : E → ℂ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun η : E => m ((2 * Real.pi) • η))

theorem unitaryFourierMultFn_schwartz {m : E → ℂ} (hm : m.HasTemperateGrowth)
    (f : 𝓢(E, ℂ)) (x : E) :
    unitaryFourierMultFn m f x = unitaryFourierMultCLM m f x := by
  have hm' := hasTemperateGrowth_rescale hm
  rw [unitaryFourierMultCLM, SchwartzMap.fourierMultiplierCLM_apply]
  change unitaryFourierInvIntegral (fun ξ => m ξ * unitaryFourierIntegral f ξ) x =
    (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun η => m ((2 * Real.pi) • η)) (𝓕 f))) x
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  unfold unitaryFourierInvIntegral
  simp_rw [unitaryFourierIntegral_eq_fourier]
  have hmul :
      (∫ ξ : E, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (m ξ * ((unitaryScale (Module.finrank ℝ E) : ℂ) * 𝓕 (f : E → ℂ) ((2 * Real.pi)⁻¹ • ξ)))) =
      (unitaryScale (Module.finrank ℝ E) : ℂ) *
        ∫ ξ : E, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
          m ξ * 𝓕 (f : E → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    ring
  rw [hmul, ← mul_assoc, ← Complex.ofReal_mul, ← sq, unitaryScale_sq]
  let G : E → ℂ := fun η =>
    Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) *
      (m ((2 * Real.pi) • η) * 𝓕 (f : E → ℂ) η)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hG_comp :
      (fun ξ : E =>
        Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
          m ξ * 𝓕 (f : E → ℂ) ((2 * Real.pi)⁻¹ • ξ)) =
      fun ξ => G ((2 * Real.pi)⁻¹ • ξ) := by
    funext ξ
    dsimp [G]
    have hsmul : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
      rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    rw [hsmul, real_inner_smul_left, real_inner_comm ξ x]
    have hexp : Complex.exp (Complex.I * (inner ℝ ξ x : ℂ)) =
        Complex.exp (((2 * Real.pi * ((2 * Real.pi)⁻¹ * inner ℝ ξ x) : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      field_simp [h2pi]
    rw [hexp, mul_assoc]
  rw [hG_comp, Measure.integral_comp_smul volume G (2 * Real.pi)⁻¹]
  have hpow : |((2 * Real.pi : ℝ)⁻¹ ^ Module.finrank ℝ E)⁻¹| =
      (2 * Real.pi) ^ Module.finrank ℝ E := by
    rw [abs_inv, abs_of_pos (by positivity), inv_pow, inv_inv]
  rw [hpow, Complex.real_smul, ← mul_assoc]
  have hcancel :
      (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) *
        (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ h2pi, one_pow, Complex.ofReal_one]
  rw [hcancel, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  dsimp [G]
  simp only [SchwartzMap.smulLeftCLM_apply_apply hm', SchwartzMap.fourier_coe, smul_eq_mul]

theorem lineDerivOp_unitaryFourierMultCLM {m : E → ℂ} (hm : m.HasTemperateGrowth)
    (v : E) (f : 𝓢(E, ℂ)) :
    ∂_{v} (unitaryFourierMultCLM m f) = unitaryFourierMultCLM m (∂_{v} f) := by
  have hm' : (fun η : E => m ((2 * Real.pi) • η)).HasTemperateGrowth :=
    hasTemperateGrowth_rescale hm
  have hvR : (inner ℝ · v : E → ℝ).HasTemperateGrowth := Function.hasTemperateGrowth_inner_left v
  have hvC : (fun x : E => (RCLike.ofReal (K := ℂ) (inner ℝ x v))).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hvR
  dsimp [unitaryFourierMultCLM]
  rw [SchwartzMap.lineDeriv_eq_fourierMultiplierCLM v,
    SchwartzMap.lineDeriv_eq_fourierMultiplierCLM v,
    map_smul]
  congr 1
  have h1 := SchwartzMap.fourierMultiplierCLM_ofReal ℂ (F := ℂ) hvR
  simp only [← h1]
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hvC hm',
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hm' hvC,
    mul_comm]

theorem fderiv_unitaryFourierMultFn_apply {m : E → ℂ} (hm : m.HasTemperateGrowth)
    (f : 𝓢(E, ℂ)) (x v : E) :
    fderiv ℝ (unitaryFourierMultFn m f) x v =
      unitaryFourierMultFn m (fun y => fderiv ℝ f y v) x := by
  have heq : unitaryFourierMultFn m f = (unitaryFourierMultCLM m f : E → ℂ) :=
    funext fun z => unitaryFourierMultFn_schwartz hm f z
  rw [heq]
  have h1 : fderiv ℝ (unitaryFourierMultCLM m f : E → ℂ) x v =
      (∂_{v} (unitaryFourierMultCLM m f)) x :=
    (SchwartzMap.lineDerivOp_apply_eq_fderiv v (unitaryFourierMultCLM m f) x).symm
  rw [h1, lineDerivOp_unitaryFourierMultCLM hm v f,
    ← unitaryFourierMultFn_schwartz hm (∂_{v} f) x]
  rfl

theorem unitaryFourierMultCLM_comp {m₁ m₂ : E → ℂ}
    (hm₁ : m₁.HasTemperateGrowth) (hm₂ : m₂.HasTemperateGrowth) (f : 𝓢(E, ℂ)) :
    unitaryFourierMultCLM m₁ (unitaryFourierMultCLM m₂ f) =
      unitaryFourierMultCLM (m₁ * m₂) f := by
  have hm₁' := hasTemperateGrowth_rescale hm₁
  have hm₂' := hasTemperateGrowth_rescale hm₂
  dsimp [unitaryFourierMultCLM]
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hm₁' hm₂']
  rfl

theorem unitaryFourierMultFn_comp {m₁ m₂ : E → ℂ}
    (hm₁ : m₁.HasTemperateGrowth) (hm₂ : m₂.HasTemperateGrowth)
    (f : 𝓢(E, ℂ)) (x : E) :
    unitaryFourierMultFn m₁ (unitaryFourierMultFn m₂ f) x =
      unitaryFourierMultFn (m₁ * m₂) f x := by
  have heq : unitaryFourierMultFn m₂ f = (unitaryFourierMultCLM m₂ f : E → ℂ) :=
    funext fun z => unitaryFourierMultFn_schwartz hm₂ f z
  rw [heq, unitaryFourierMultFn_schwartz hm₁ (unitaryFourierMultCLM m₂ f) x,
    unitaryFourierMultCLM_comp hm₁ hm₂ f,
    ← unitaryFourierMultFn_schwartz (hm₁.mul hm₂) f x]

end UnitaryOperators

end UnitaryFourierScaling

section TangentialMultiplier

section Lp2Transfer

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear equivalence between `E × ℝ` (sup norm) and `WithLp 2 (E × ℝ)` (Euclidean `L²` norm). -/
noncomputable def prodToLp2CLE :
    (E × ℝ) ≃L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm

@[simp] theorem prodToLp2CLE_apply (y : E × ℝ) :
    prodToLp2CLE E y = WithLp.toLp 2 y := rfl

@[simp] theorem prodToLp2CLE_symm_apply (p : WithLp 2 (E × ℝ)) :
    (prodToLp2CLE E).symm p = WithLp.ofLp p := rfl

/-- Transfer of Schwartz space between `E × ℝ` and `WithLp 2 (E × ℝ)`. -/
noncomputable def toLp2Schwartz :
    𝓢(E × ℝ, ℂ) ≃L[ℂ] 𝓢(WithLp 2 (E × ℝ), ℂ) :=
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (prodToLp2CLE E).symm).toLinearMap
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (prodToLp2CLE E)).toLinearMap
        (by
          ext g p
          simp)
        (by
          ext g y
          simp)
    continuous_toFun :=
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (prodToLp2CLE E).symm).continuous
    continuous_invFun :=
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (prodToLp2CLE E)).continuous }

@[simp] theorem toLp2Schwartz_apply (g : 𝓢(E × ℝ, ℂ)) (p : WithLp 2 (E × ℝ)) :
    toLp2Schwartz E g p = g (WithLp.ofLp p) := rfl

@[simp] theorem toLp2Schwartz_symm_apply (G : 𝓢(WithLp 2 (E × ℝ), ℂ)) (y : E × ℝ) :
    (toLp2Schwartz E).symm G y = G (WithLp.toLp 2 y) := rfl

/-- Lifted, `2π`-rescaled symbol `(η, σ) ↦ m((2π) • η)` on `WithLp 2 (E × ℝ)`. -/
noncomputable def liftScaledSymbol (m : E → ℂ) (p : WithLp 2 (E × ℝ)) : ℂ :=
  m ((2 * Real.pi) • (WithLp.ofLp p).1)

theorem hasTemperateGrowth_liftScaledSymbol
    {m : E → ℂ} (hm : m.HasTemperateGrowth) :
    (liftScaledSymbol E m).HasTemperateGrowth := by
  let L : WithLp 2 (E × ℝ) →L[ℝ] E :=
    ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ E).comp
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (prodToLp2CLE E).symm.toContinuousLinearMap)
  have heq : liftScaledSymbol E m = fun p => m (L p) := rfl
  rw [heq]
  exact hm.comp L.hasTemperateGrowth

/-- Slice restriction `x ↦ g (x, r)` as a continuous linear map `𝓢(E × ℝ, ℂ) →L[ℂ] 𝓢(E, ℂ)`. -/
noncomputable def sliceSchwartzCLM (r : ℝ) : 𝓢(E × ℝ, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun x : E => (x, r))
    (by
      have h1 : (fun x : E => (x, (0 : ℝ))).HasTemperateGrowth :=
        (ContinuousLinearMap.inl ℝ E ℝ).hasTemperateGrowth
      have h2 : (fun _ : E => ((0 : E), r)).HasTemperateGrowth :=
        Function.HasTemperateGrowth.const (0, r)
      have heq : (fun x : E => (x, r)) = (fun x => (x, (0 : ℝ))) + fun _ => ((0 : E), r) := by
        funext x; simp
      rw [heq]
      exact h1.add h2)
    (by
      refine AntilipschitzWith.of_le_mul_dist (K := 1) fun x₁ x₂ => ?_
      simp [Prod.dist_eq])

@[simp] theorem sliceSchwartzCLM_apply (r : ℝ) (g : 𝓢(E × ℝ, ℂ)) (x : E) :
    sliceSchwartzCLM E r g x = g (x, r) := rfl

end Lp2Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Slice-wise tangential Fourier multiplier `(m(D_x) g)(x, r) = ℱ⁻¹(m · ℱ(g(·, r)))(x)`
on `E × ℝ → ℂ`. -/
noncomputable def tangentialMultFn (m : E → ℂ) (g : E × ℝ → ℂ) : E × ℝ → ℂ :=
  fun y => unitaryFourierInvIntegral (fun ξ => m ξ * unitaryFourierIntegral (fun x' => g (x', y.2)) ξ) y.1

/-- Tangential Fourier multiplier `m(D_x)` as a continuous `ℂ`-linear map `𝓢(E × ℝ, ℂ) →L[ℂ] 𝓢(E × ℝ, ℂ)`. -/
noncomputable def tangentialMultCLM (m : E → ℂ) :
    𝓢(E × ℝ, ℂ) →L[ℂ] 𝓢(E × ℝ, ℂ) :=
  ((toLp2Schwartz E).symm.toContinuousLinearMap) ∘L
    (SchwartzMap.fourierMultiplierCLM ℂ (liftScaledSymbol E m)) ∘L
    (toLp2Schwartz E).toContinuousLinearMap

private theorem prod_decay_slice_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : 𝓢(E × ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E) (r : ℝ), ‖g (x, r)‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  let C : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) g
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun x r => ?_⟩
  have hle := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl g (x, r)
  have hnorm_x : 1 + ‖x‖ ≤ 1 + ‖(x, r)‖ := by
    gcongr
    exact le_max_left _ _
  have hpow : (1 + ‖x‖) ^ N ≤ (1 + ‖(x, r)‖) ^ N :=
    pow_le_pow_left₀ (by positivity) hnorm_x N
  have h1 : (1 + ‖x‖) ^ N * ‖g (x, r)‖ ≤ C := by
    calc (1 + ‖x‖) ^ N * ‖g (x, r)‖
        ≤ (1 + ‖(x, r)‖) ^ N * ‖g (x, r)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ C := by simpa [C] using hle
  have hpos : 0 < (1 + ‖x‖) ^ N := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
  simpa [mul_comm] using h1

private theorem slice_fourier_continuous_and_eq
    (g : 𝓢(E × ℝ, ℂ)) (η : E) :
    let H : ℝ → ℂ := fun r' =>
      ∫ x' : E, Complex.exp (-((2 * Real.pi * inner ℝ x' η : ℝ) : ℂ) * Complex.I) * g (x', r')
    Continuous H ∧
    Integrable H volume ∧
    ∀ σ : ℝ, FourierTransform.fourier H σ =
      FourierTransform.fourier (toLp2Schwartz E g : WithLp 2 (E × ℝ) → ℂ) (WithLp.toLp 2 (η, σ)) := by
  intro H
  let G : 𝓢(WithLp 2 (E × ℝ), ℂ) := toLp2Schwartz E g
  have hg_int : Integrable (fun y : E × ℝ => g y) (volume : Measure (E × ℝ)) := by
    have hG_int : Integrable (G : WithLp 2 (E × ℝ) → ℂ) volume := G.integrable
    exact ((WithLp.volume_preserving_toLp E ℝ).integrable_comp_emb
      (prodToLp2CLE E).toHomeomorph.measurableEmbedding).mpr hG_int
  have hcont : Continuous H := by
    obtain ⟨C, hC_nonneg, hC⟩ := prod_decay_slice_bound g (Module.finrank ℝ E + 1)
    let bound : E → ℝ := fun x' => C * (1 + ‖x'‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))
    have hbound_int : Integrable bound volume := by
      have hdim : (Module.finrank ℝ E : ℝ) < ((Module.finrank ℝ E + 1 : ℕ) : ℝ) := by
        norm_cast; omega
      exact (integrable_one_add_norm hdim).const_mul C
    refine continuous_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro r'
      refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous fun x' : E =>
          Complex.exp (-((2 * Real.pi * inner ℝ x' η : ℝ) : ℂ) * Complex.I) := by
        fun_prop
      exact hc1.mul (g.continuous.comp (continuous_id.prodMk continuous_const))
    · intro r'
      filter_upwards with x'
      rw [norm_mul, show -((2 * Real.pi * inner ℝ x' η : ℝ) : ℂ) * Complex.I =
        (((-(2 * Real.pi * inner ℝ x' η) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hC x' r'
    · filter_upwards with x'
      refine Continuous.mul continuous_const ?_
      exact g.continuous.comp (continuous_const.prodMk continuous_id)
  have hint_prod : Integrable (fun y : E × ℝ =>
      Complex.exp (-((2 * Real.pi * inner ℝ y.1 η : ℝ) : ℂ) * Complex.I) * g y) volume := by
    refine hg_int.mono ?_ (Filter.Eventually.of_forall fun y => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous fun y : E × ℝ =>
          Complex.exp (-((2 * Real.pi * inner ℝ y.1 η : ℝ) : ℂ) * Complex.I) := by
        fun_prop
      exact hc1.mul g.continuous
    · rw [norm_mul, show -((2 * Real.pi * inner ℝ y.1 η : ℝ) : ℂ) * Complex.I =
        (((-(2 * Real.pi * inner ℝ y.1 η) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint : Integrable H volume := hint_prod.integral_prod_right
  refine ⟨hcont, hint, fun σ => ?_⟩
  rw [Real.fourier_eq]
  simp_rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  have hL :
      (∫ r' : ℝ,
        Complex.exp (((2 * Real.pi * -inner ℝ r' σ : ℝ) : ℂ) * Complex.I) * H r') =
      ∫ r' : ℝ, ∫ x' : E,
        Complex.exp (((2 * Real.pi * -inner ℝ (WithLp.toLp 2 (x', r')) (WithLp.toLp 2 (η, σ)) : ℝ) : ℂ) * Complex.I) *
          g (x', r') := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r' => ?_)
    dsimp only [H]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [← mul_assoc]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    push_cast
    ring
  have hint_prod2 : Integrable (fun y : E × ℝ =>
      Complex.exp (((2 * Real.pi * -inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 (η, σ)) : ℝ) : ℂ) * Complex.I) *
        g y) volume := by
    refine hg_int.mono ?_ (Filter.Eventually.of_forall fun y => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous fun y : E × ℝ =>
          Complex.exp (((2 * Real.pi * -inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 (η, σ)) : ℝ) : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
      exact hc1.mul g.continuous
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hL, ← integral_prod_symm _ hint_prod2]
  have hvol := (WithLp.volume_preserving_toLp E ℝ).integral_comp
    (prodToLp2CLE E).toHomeomorph.measurableEmbedding
    (fun p : WithLp 2 (E × ℝ) =>
      Complex.exp (((2 * Real.pi * -inner ℝ p (WithLp.toLp 2 (η, σ)) : ℝ) : ℂ) * Complex.I) * G p)
  rw [Real.fourier_eq]
  simp_rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  change _ = ∫ p : WithLp 2 (E × ℝ),
    Complex.exp (((2 * Real.pi * -inner ℝ p (WithLp.toLp 2 (η, σ)) : ℝ) : ℂ) * Complex.I) * G p
  rw [← hvol]
  rfl

theorem tangentialMultCLM_apply_eq_tangentialMultFn {m : E → ℂ} (hm : m.HasTemperateGrowth)
    (g : 𝓢(E × ℝ, ℂ)) (y : E × ℝ) :
    tangentialMultCLM m g y = tangentialMultFn m g y := by
  rcases y with ⟨x, r⟩
  let G : 𝓢(WithLp 2 (E × ℝ), ℂ) := toLp2Schwartz E g
  let M : WithLp 2 (E × ℝ) → ℂ := liftScaledSymbol E m
  have hM : M.HasTemperateGrowth := hasTemperateGrowth_liftScaledSymbol E hm
  let K : 𝓢(WithLp 2 (E × ℝ), ℂ) := SchwartzMap.smulLeftCLM ℂ M (𝓕 G)
  have hK_int : Integrable (fun q : E × ℝ =>
      Complex.exp (((2 * Real.pi * inner ℝ (WithLp.toLp 2 q) (WithLp.toLp 2 (x, r)) : ℝ) : ℂ) * Complex.I) *
        K (WithLp.toLp 2 q)) volume := by
    have hK_lp : Integrable (K : WithLp 2 (E × ℝ) → ℂ) volume := K.integrable
    have hK_prod : Integrable (fun q : E × ℝ => K (WithLp.toLp 2 q)) volume :=
      ((WithLp.volume_preserving_toLp E ℝ).integrable_comp_emb
        (prodToLp2CLE E).toHomeomorph.measurableEmbedding).mpr hK_lp
    refine hK_prod.mono ?_ (Filter.Eventually.of_forall fun q => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous fun q : E × ℝ =>
          Complex.exp (((2 * Real.pi * inner ℝ (WithLp.toLp 2 q) (WithLp.toLp 2 (x, r)) : ℝ) : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
      exact hc1.mul (K.continuous.comp (prodToLp2CLE E).continuous)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hLHS :
      tangentialMultCLM m g (x, r) =
      ∫ η : E, ∫ σ : ℝ,
        Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * inner ℝ σ r : ℝ) : ℂ) * Complex.I) *
          (m ((2 * Real.pi) • η) * (𝓕 (G : WithLp 2 (E × ℝ) → ℂ)) (WithLp.toLp 2 (η, σ))) := by
    change ((𝓕⁻ K : 𝓢(WithLp 2 (E × ℝ), ℂ)) (WithLp.toLp 2 (x, r))) = _
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp_rw [smul_eq_mul]
    have hvol := (WithLp.volume_preserving_toLp E ℝ).integral_comp
      (prodToLp2CLE E).toHomeomorph.measurableEmbedding
      (fun p : WithLp 2 (E × ℝ) =>
        Complex.exp (((2 * Real.pi * inner ℝ p (WithLp.toLp 2 (x, r)) : ℝ) : ℂ) * Complex.I) * K p)
    have hprod : (volume : Measure (E × ℝ)) = volume.prod volume := rfl
    rw [← hvol, hprod, integral_prod _ hK_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    have hchar :
        Complex.exp (((2 * Real.pi * inner ℝ (WithLp.toLp 2 (η, σ)) (WithLp.toLp 2 (x, r)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * Real.pi * inner ℝ σ r : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [WithLp.prod_inner_apply]
      push_cast
      ring
    have hK_eval : K (WithLp.toLp 2 (η, σ)) =
        m ((2 * Real.pi) • η) * (𝓕 (G : WithLp 2 (E × ℝ) → ℂ)) (WithLp.toLp 2 (η, σ)) := by
      simp only [K, SchwartzMap.smulLeftCLM_apply_apply hM, SchwartzMap.fourier_coe, smul_eq_mul,
        M, liftScaledSymbol]
    dsimp only
    rw [hchar, hK_eval]
  have hinner (η : E) :
      (∫ σ : ℝ,
        Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * inner ℝ σ r : ℝ) : ℂ) * Complex.I) *
          (m ((2 * Real.pi) • η) * (𝓕 (G : WithLp 2 (E × ℝ) → ℂ)) (WithLp.toLp 2 (η, σ)))) =
      Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) * (m ((2 * Real.pi) • η) *
        FourierTransform.fourier (fun x' : E => g (x', r)) η) := by
    let H : ℝ → ℂ := fun r' =>
      ∫ x' : E, Complex.exp (-((2 * Real.pi * inner ℝ x' η : ℝ) : ℂ) * Complex.I) * g (x', r')
    obtain ⟨hH_cont, hH_int, hH_four⟩ := slice_fourier_continuous_and_eq g η
    have hFH_int : Integrable (FourierTransform.fourier H) volume := by
      let Φ : 𝓢(WithLp 2 (E × ℝ), ℂ) := 𝓕 G
      let CΦ : ℝ := 2 ^ 2 * (Finset.Iic (2, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) Φ
      have hΦ_bound : ∀ σ : ℝ, ‖Φ (WithLp.toLp 2 (η, σ))‖ ≤ CΦ * (1 + ‖σ‖) ^ (-2 : ℝ) := by
        intro σ
        have hle := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0))
          le_rfl le_rfl Φ (WithLp.toLp 2 (η, σ))
        have hnorm_σ : ‖σ‖ ≤ ‖WithLp.toLp 2 (η, σ)‖ := by
          have hsq : ‖σ‖ ^ 2 ≤ ‖WithLp.toLp 2 (η, σ)‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            simp [le_add_of_nonneg_left (sq_nonneg ‖η‖)]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        have hpow : (1 + ‖σ‖) ^ 2 ≤ (1 + ‖WithLp.toLp 2 (η, σ)‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h1 : (1 + ‖σ‖) ^ 2 * ‖Φ (WithLp.toLp 2 (η, σ))‖ ≤ CΦ := by
          calc (1 + ‖σ‖) ^ 2 * ‖Φ (WithLp.toLp 2 (η, σ))‖
              ≤ (1 + ‖WithLp.toLp 2 (η, σ)‖) ^ 2 * ‖Φ (WithLp.toLp 2 (η, σ))‖ :=
                mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ ≤ CΦ := by simpa [CΦ] using hle
        have hpos : 0 < (1 + ‖σ‖) ^ 2 := by positivity
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
        simpa [mul_comm] using h1
      have hdim : (Module.finrank ℝ ℝ : ℝ) < (2 : ℝ) := by norm_num
      have hdom : Integrable (fun σ : ℝ => CΦ * (1 + ‖σ‖) ^ (-2 : ℝ)) volume :=
        (integrable_one_add_norm hdim).const_mul CΦ
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun σ => ?_)
      · exact Continuous.aestronglyMeasurable (by
          rw [show FourierTransform.fourier H = fun σ => Φ (WithLp.toLp 2 (η, σ)) from funext hH_four]
          exact Φ.continuous.comp ((prodToLp2CLE E).continuous.comp (continuous_const.prodMk continuous_id)))
      · rw [hH_four]
        exact hΦ_bound σ
    have hinv : FourierTransform.fourierInv (FourierTransform.fourier H) r = H r :=
      congrFun (hH_cont.fourierInv_fourier_eq hH_int hFH_int) r
    have hH_r : H r = FourierTransform.fourier (fun x' : E => g (x', r)) η := by
      rw [Real.fourier_eq]
      simp_rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
      push_cast
      ring
    calc (∫ σ : ℝ,
          Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * Real.pi * inner ℝ σ r : ℝ) : ℂ) * Complex.I) *
            (m ((2 * Real.pi) • η) * (𝓕 (G : WithLp 2 (E × ℝ) → ℂ)) (WithLp.toLp 2 (η, σ))))
        = Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) * m ((2 * Real.pi) • η) *
            ∫ σ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ σ r : ℝ) : ℂ) * Complex.I) *
              FourierTransform.fourier H σ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
          dsimp only [G]
          rw [← hH_four]
          ring
      _ = Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) *
            (m ((2 * Real.pi) • η) * H r) := by
          rw [mul_assoc]
          congr 2
          rw [Real.fourierInv_eq'] at hinv
          simpa [smul_eq_mul] using hinv
      _ = Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) *
            (m ((2 * Real.pi) • η) * FourierTransform.fourier (fun x' : E => g (x', r)) η) := by
          rw [hH_r]
  rw [hLHS]
  simp_rw [hinner]
  have hslice_eq :
      (∫ η : E, Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) *
        (m ((2 * Real.pi) • η) * FourierTransform.fourier (fun x' : E => g (x', r)) η)) =
      unitaryFourierMultCLM m (sliceSchwartzCLM E r g) x := by
    rw [unitaryFourierMultCLM, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    have hm' := hasTemperateGrowth_rescale hm
    simp only [smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hm', SchwartzMap.fourier_coe]
    rfl
  rw [hslice_eq, ← unitaryFourierMultFn_schwartz hm (sliceSchwartzCLM E r g) x]
  have hslice_fn : (⇑(sliceSchwartzCLM E r g) : E → ℂ) = fun x' => g (x', r) :=
    funext fun x' => sliceSchwartzCLM_apply E r g x'
  unfold tangentialMultFn unitaryFourierMultFn
  rw [hslice_fn]

theorem sliceSchwartzCLM_tangentialMultCLM {m : E → ℂ} (hm : m.HasTemperateGrowth)
    (g : 𝓢(E × ℝ, ℂ)) (r : ℝ) :
    sliceSchwartzCLM E r (tangentialMultCLM m g) =
      unitaryFourierMultCLM m (sliceSchwartzCLM E r g) := by
  ext x
  rw [sliceSchwartzCLM_apply, tangentialMultCLM_apply_eq_tangentialMultFn hm g (x, r),
    ← unitaryFourierMultFn_schwartz hm (sliceSchwartzCLM E r g) x]
  have hslice_fn : (⇑(sliceSchwartzCLM E r g) : E → ℂ) = fun x' => g (x', r) :=
    funext fun x' => sliceSchwartzCLM_apply E r g x'
  unfold tangentialMultFn unitaryFourierMultFn
  rw [hslice_fn]

theorem lineDerivOp_tangentialMultCLM {m : E → ℂ} (hm : m.HasTemperateGrowth)
    (v : E × ℝ) (g : 𝓢(E × ℝ, ℂ)) :
    ∂_{v} (tangentialMultCLM m g) = tangentialMultCLM m (∂_{v} g) := by
  have hM := hasTemperateGrowth_liftScaledSymbol E hm
  let w : WithLp 2 (E × ℝ) := prodToLp2CLE E v
  have hwR : (inner ℝ · w : WithLp 2 (E × ℝ) → ℝ).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left w
  have hwC : (fun p : WithLp 2 (E × ℝ) => (RCLike.ofReal (K := ℂ) (inner ℝ p w))).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hwR
  have h1 : ∀ f : 𝓢(E × ℝ, ℂ),
      toLp2Schwartz E (∂_{v} f) = ∂_{w} (toLp2Schwartz E f) := fun f => by
    change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (prodToLp2CLE E).symm (∂_{v} f) =
      ∂_{w} (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (prodToLp2CLE E).symm f)
    rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
    simp [w]
  have h2 : ∀ F : 𝓢(WithLp 2 (E × ℝ), ℂ),
      ∂_{w} (SchwartzMap.fourierMultiplierCLM ℂ (liftScaledSymbol E m) F) =
        SchwartzMap.fourierMultiplierCLM ℂ (liftScaledSymbol E m) (∂_{w} F) := fun F => by
    rw [SchwartzMap.lineDeriv_eq_fourierMultiplierCLM w,
      SchwartzMap.lineDeriv_eq_fourierMultiplierCLM w, map_smul]
    congr 1
    have hofR := SchwartzMap.fourierMultiplierCLM_ofReal ℂ (F := ℂ) hwR
    simp only [← hofR]
    rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hwC hM,
      SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hM hwC, mul_comm]
  apply (toLp2Schwartz E).injective
  rw [h1]
  have hsimp : ∀ F : 𝓢(WithLp 2 (E × ℝ), ℂ),
      toLp2Schwartz E ((toLp2Schwartz E).symm F) = F :=
    (toLp2Schwartz E).apply_symm_apply
  dsimp [tangentialMultCLM]
  rw [hsimp, h2, hsimp, h1]

theorem fderiv_tangentialMultFn_apply {m : E → ℂ} (hm : m.HasTemperateGrowth)
    (g : 𝓢(E × ℝ, ℂ)) (y v : E × ℝ) :
    fderiv ℝ (tangentialMultFn m g) y v =
      tangentialMultFn m (fun z => fderiv ℝ g z v) y := by
  have heq : tangentialMultFn m g = (tangentialMultCLM m g : E × ℝ → ℂ) :=
    funext fun z => (tangentialMultCLM_apply_eq_tangentialMultFn hm g z).symm
  rw [heq]
  have h1 : fderiv ℝ (tangentialMultCLM m g : E × ℝ → ℂ) y v =
      (∂_{v} (tangentialMultCLM m g)) y :=
    (SchwartzMap.lineDerivOp_apply_eq_fderiv v (tangentialMultCLM m g) y).symm
  rw [h1, lineDerivOp_tangentialMultCLM hm v g,
    tangentialMultCLM_apply_eq_tangentialMultFn hm (∂_{v} g) y]
  have hdg : ((∂_{v} g : 𝓢(E × ℝ, ℂ)) : E × ℝ → ℂ) = fun z => fderiv ℝ g z v :=
    funext fun z => SchwartzMap.lineDerivOp_apply_eq_fderiv v g z
  rw [hdg]

theorem tangentialMultCLM_comp {m₁ m₂ : E → ℂ}
    (hm₁ : m₁.HasTemperateGrowth) (hm₂ : m₂.HasTemperateGrowth) (g : 𝓢(E × ℝ, ℂ)) :
    tangentialMultCLM m₁ (tangentialMultCLM m₂ g) = tangentialMultCLM (m₁ * m₂) g := by
  have hM₁ := hasTemperateGrowth_liftScaledSymbol E hm₁
  have hM₂ := hasTemperateGrowth_liftScaledSymbol E hm₂
  have hsimp : ∀ F : 𝓢(WithLp 2 (E × ℝ), ℂ),
      toLp2Schwartz E ((toLp2Schwartz E).symm F) = F :=
    (toLp2Schwartz E).apply_symm_apply
  dsimp [tangentialMultCLM]
  rw [hsimp, SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hM₁ hM₂]
  rfl

theorem tangentialMultFn_comp {m₁ m₂ : E → ℂ}
    (hm₁ : m₁.HasTemperateGrowth) (hm₂ : m₂.HasTemperateGrowth)
    (g : 𝓢(E × ℝ, ℂ)) (y : E × ℝ) :
    tangentialMultFn m₁ (tangentialMultFn m₂ g) y = tangentialMultFn (m₁ * m₂) g y := by
  have heq : tangentialMultFn m₂ g = (tangentialMultCLM m₂ g : E × ℝ → ℂ) :=
    funext fun z => (tangentialMultCLM_apply_eq_tangentialMultFn hm₂ g z).symm
  rw [heq, ← tangentialMultCLM_apply_eq_tangentialMultFn hm₁ (tangentialMultCLM m₂ g) y,
    tangentialMultCLM_comp hm₁ hm₂ g,
    tangentialMultCLM_apply_eq_tangentialMultFn (hm₁.mul hm₂) g y]

end TangentialMultiplier

section CompactSupportStability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every `f ∈ C_c^∞(X, ℂ)` belongs to Schwartz space `𝓢(X, ℂ)`. -/
noncomputable def ccInfToSchwartz {f : X → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) : 𝓢(X, ℂ) :=
  hf_supp.toSchwartzMap hf_smooth

@[simp] theorem ccInfToSchwartz_apply {f : X → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (x : X) :
    ccInfToSchwartz hf_smooth hf_supp x = f x := rfl

theorem ccInf_mul_ccInf {f g : X → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (_hf_supp : HasCompactSupport f)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ContDiff ℝ ∞ (f * g) ∧ HasCompactSupport (f * g) :=
  ⟨hf_smooth.mul hg_smooth, hg_supp.mul_left⟩

theorem ccInf_mul_schwartz_smooth {f : X → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (g : 𝓢(X, ℂ)) :
    ContDiff ℝ ∞ (fun x => f x * g x) ∧ HasCompactSupport (fun x => f x * g x) :=
  ⟨hf_smooth.mul (g.smooth ⊤), hf_supp.mul_right⟩

/-- Product of `f ∈ C_c^∞(X, ℂ)` with `g ∈ 𝓢(X, ℂ)` as an element of `𝓢(X, ℂ)`. -/
noncomputable def ccInfMulSchwartz {f : X → ℂ}
    (_hf_smooth : ContDiff ℝ ∞ f) (_hf_supp : HasCompactSupport f) (g : 𝓢(X, ℂ)) : 𝓢(X, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ f g

@[simp] theorem ccInfMulSchwartz_apply {f : X → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (g : 𝓢(X, ℂ)) (x : X) :
    ccInfMulSchwartz hf_smooth hf_supp g x = f x * g x := by
  have htemp : f.HasTemperateGrowth := hf_supp.hasTemperateGrowth hf_smooth
  simp [ccInfMulSchwartz, SchwartzMap.smulLeftCLM_apply_apply htemp]

/-- Product of a real-valued `η ∈ C_c^∞(X, ℝ)` with `g ∈ 𝓢(X, ℂ)` as an element of `𝓢(X, ℂ)`. -/
noncomputable def realCcInfMulSchwartz {η : X → ℝ}
    (_hη_smooth : ContDiff ℝ ∞ η) (_hη_supp : HasCompactSupport η) (g : 𝓢(X, ℂ)) : 𝓢(X, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x => (η x : ℂ)) g

@[simp] theorem realCcInfMulSchwartz_apply {η : X → ℝ}
    (hη_smooth : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) (g : 𝓢(X, ℂ)) (x : X) :
    realCcInfMulSchwartz hη_smooth hη_supp g x = (η x : ℂ) * g x := by
  have htemp : (fun x => (η x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (hη_supp.hasTemperateGrowth hη_smooth)
  simp [realCcInfMulSchwartz, SchwartzMap.smulLeftCLM_apply_apply htemp]

end CompactSupportStability

end Catlin.Standard.FourierSobolev.TangentialMultiplier
