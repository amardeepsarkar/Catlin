import Catlin.C87.W6a.IdealType
import Catlin.C87.W6c.Lem36
import Catlin.Cited.CauchyEstimates
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped Topology ContDiff ComplexConjugate
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87.W6

private def jetMidxSet (n N : ℕ) : Finset (Fin n → ℕ) :=
  (midxLe (Fin n) N).filter fun β => 1 ≤ midxAbs β

private abbrev jetDim (n N : ℕ) : ℕ := (jetMidxSet n N).card

private noncomputable def jetMidxEquiv (n N : ℕ) :
    Fin (jetDim n N) ≃ {β : Fin n → ℕ // β ∈ jetMidxSet n N} :=
  (jetMidxSet n N).equivFin.symm

private def yMonomial {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) (γ : Fin n → ℕ) (z : Cn n) : ℂ :=
  ∏ m : Fin n, (y z m) ^ (γ m)

private theorem differentiable_yMonomial {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) (γ : Fin n → ℕ) :
    Differentiable ℂ (yMonomial y γ) := by
  have haux : ∀ s : Finset (Fin n),
      Differentiable ℂ (fun z : Cn n => ∏ m ∈ s, (y z m) ^ (γ m)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact differentiable_const (1 : ℂ)
    | insert m s hm ih =>
      have hcoord : Differentiable ℂ (fun z : Cn n => (y z m) ^ (γ m)) :=
        (((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).comp y.toContinuousLinearMap).differentiable).pow
          (γ m)
      have heq : (fun z : Cn n => ∏ k ∈ insert m s, (y z k) ^ (γ k)) =
          fun z => (y z m) ^ (γ m) * ∏ k ∈ s, (y z k) ^ (γ k) := by
        funext z
        exact Finset.prod_insert hm
      rw [heq]
      exact hcoord.mul ih
  exact haux Finset.univ

private theorem yMonomial_comp_symm {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) (γ : Fin n → ℕ) :
    yMonomial y γ ∘ y.symm = Poly.toFn (Poly.zmono γ 0) := by
  funext u
  simp [Function.comp, yMonomial, Poly.toFn, Poly.zeval_mono]

private theorem yMonomial_zero_of_pos {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) {γ : Fin n → ℕ}
    (hγ : 1 ≤ midxAbs γ) : yMonomial y γ 0 = 0 := by
  have hex : ∃ m : Fin n, γ m ≠ 0 := by
    by_contra! hall
    simp [midxAbs, hall] at hγ
  obtain ⟨m, hm⟩ := hex
  unfold yMonomial
  refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
  simp [zero_pow hm]

private theorem norm_yMonomial_le {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) (γ : Fin n → ℕ)
    {z : Cn n} {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ m : Fin n, ‖y z m‖ ≤ B) :
    ‖yMonomial y γ z‖ ≤ B ^ midxAbs γ := by
  have _ := hB_nn
  unfold yMonomial
  rw [norm_prod]
  calc
    (∏ m : Fin n, ‖y z m ^ γ m‖)
      = ∏ m : Fin n, ‖y z m‖ ^ γ m := Finset.prod_congr rfl fun m _ => norm_pow _ _
    _ ≤ ∏ m : Fin n, B ^ γ m := by
        gcongr with m
        exact hB m
    _ = B ^ midxAbs γ := by rw [Finset.prod_pow_eq_pow_sum, midxAbs]

private noncomputable def jetVec {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) (N : ℕ)
    (w₀ : Cn n) (f : Cn n → ℂ) : Cn (jetDim n N) :=
  Cn.mk fun c =>
    let β : Fin n → ℕ := (jetMidxEquiv n N c).1
    wirt β 0 (f ∘ y.symm) (y w₀) / (midxFact β : ℂ)

private theorem wirt_zero_zero {n : ℕ} (f : Cn n → ℂ) (x : Cn n) :
    wirt 0 0 f x = f x := by
  rw [wirt_eq_foldOp]
  have h0 : Sum.elim (0 : Fin n → ℕ) (0 : Fin n → ℕ) = 0 := by
    ext s; cases s <;> rfl
  rw [h0, foldOp_zero]

private theorem eval0_eq_repFn_zero' {n : ℕ} (g : HoloGerm n) :
    g.eval0 = g.repFn 0 :=
  (congrArg Filter.Germ.value g.coe_repFn).symm

private theorem smoothNear_repFn_comp_symm {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) (g : HoloGerm n) :
    SmoothNear (g.repFn ∘ y.symm) 0 := by
  refine ⟨y.symm ⁻¹' g.repDom, g.isOpen_repDom.preimage y.symm.continuous, ?_, ?_⟩
  · simp [g.zero_mem_repDom]
  · exact (g.differentiableOn_repFn.contDiffOn_real g.isOpen_repDom le_rfl).comp
      (y.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn (fun _ hx => hx)

private noncomputable def jetVecGerm {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) (N : ℕ) :
    HoloGerm n →ₗ[ℂ] Cn (jetDim n N) where
  toFun g := jetVec y N 0 g.repFn
  map_add' g₁ g₂ := by
    apply Cn.ext
    intro c
    simp only [PiLp.add_apply]
    dsimp [jetVec]
    set β : Fin n → ℕ := (jetMidxEquiv n N c).1
    have hev_base : (g₁ + g₂).repFn =ᶠ[𝓝 (0 : Cn n)] g₁.repFn + g₂.repFn := by
      apply Filter.Germ.coe_eq.mp
      rw [HoloGerm.coe_repFn]
      change g₁.1 + g₂.1 = ↑(g₁.repFn + g₂.repFn)
      rw [← HoloGerm.coe_repFn g₁, ← HoloGerm.coe_repFn g₂]
      rfl
    have hev : ((g₁ + g₂).repFn ∘ y.symm) =ᶠ[𝓝 (0 : Cn n)]
        ((g₁.repFn ∘ y.symm) + (g₂.repFn ∘ y.symm)) :=
      hev_base.comp_tendsto (y.symm.continuous.tendsto' 0 0 (map_zero y.symm))
    simp only [map_zero]
    rw [wirt_congr_of_eventuallyEq β 0 hev,
      wirt_add β 0 (smoothNear_repFn_comp_symm y g₁) (smoothNear_repFn_comp_symm y g₂), add_div]
  map_smul' r g := by
    apply Cn.ext
    intro c
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    dsimp [jetVec]
    set β : Fin n → ℕ := (jetMidxEquiv n N c).1
    have hev_base : (r • g).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => r * g.repFn z := by
      apply Filter.Germ.coe_eq.mp
      rw [HoloGerm.coe_repFn]
      change (HoloGerm.constRingHom n r * g).1 = ↑(fun z => r * g.repFn z)
      change (↑(fun _ : Cn n => r) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * g.1 = _
      rw [← HoloGerm.coe_repFn g]
      rfl
    have hev : ((r • g).repFn ∘ y.symm) =ᶠ[𝓝 (0 : Cn n)] fun u => r * g.repFn (y.symm u) :=
      hev_base.comp_tendsto (y.symm.continuous.tendsto' 0 0 (map_zero y.symm))
    simp only [map_zero]
    rw [wirt_congr_of_eventuallyEq β 0 hev, wirt_const_mul, mul_div_assoc]
    rfl

private noncomputable def curveJetMatrix {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) (N : ℕ)
    (Γ₀ : ℂ → Cn n) (w₀ : Cn n) : Matrix (Fin N) (Fin (jetDim n N)) ℂ :=
  Matrix.of fun (r : Fin N) (c : Fin (jetDim n N)) =>
    let j : ℕ := r.val + 1
    let β : Fin n → ℕ := (jetMidxEquiv n N c).1
    (j.factorial : ℂ)⁻¹ *
      iteratedDeriv j (fun t : ℂ => ∏ m : Fin n, (y (Γ₀ t - w₀) m) ^ (β m)) 0

private noncomputable def jetFunctional {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    (B₀ : Matrix (Fin N) (Fin (jetDim n N)) ℂ) :
    Fin (N + 1) → (HoloGerm n →ₗ[ℂ] ℂ) :=
  Fin.cases
    (HoloGerm.eval0AlgHom n).toLinearMap
    (fun i =>
      (EuclideanSpace.proj i : Cn N →L[ℂ] ℂ).toLinearMap.comp
        ((matrixToCLM B₀).toLinearMap.comp (jetVecGerm y N)))

private def e1Midx {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : Fin n → ℕ :=
  Pi.single ⟨0, hn⟩ k

private theorem midxAbs_e1Midx {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    midxAbs (e1Midx hn k) = k := by
  unfold midxAbs e1Midx
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private theorem e1Midx_mem_jetMidxSet {n N : ℕ} (hn : 1 ≤ n) (i : Fin N) :
    e1Midx hn (i.val + 1) ∈ jetMidxSet n N := by
  simp only [jetMidxSet, Finset.mem_filter, mem_midxLe, midxAbs_e1Midx]
  omega

private noncomputable def e1ColIdx {n N : ℕ} (hn : 1 ≤ n) (i : Fin N) : Fin (jetDim n N) :=
  (jetMidxEquiv n N).symm ⟨e1Midx hn (i.val + 1), e1Midx_mem_jetMidxSet hn i⟩

private theorem e1ColIdx_injective {n N : ℕ} (hn : 1 ≤ n) :
    Function.Injective (e1ColIdx (N := N) hn) := by
  intro i₁ i₂ h
  have h1 := congrArg (fun c => (jetMidxEquiv n N c).1 ⟨0, hn⟩) h
  simp only [e1ColIdx, Equiv.apply_symm_apply, e1Midx, Pi.single_eq_same] at h1
  exact Fin.ext (by omega)

/-! ### Helpers for Step 3 (Lemma 3.6 + compactness) -/

private theorem matrixToCLM_mul' {l m n : ℕ} (B : Matrix (Fin n) (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin l) ℂ) :
    matrixToCLM (B * A) = (matrixToCLM B).comp (matrixToCLM A) := by
  have h : clmMatrix ((matrixToCLM B).comp (matrixToCLM A)) = B * A := by
    rw [clmMatrix_comp, clmMatrix_matrixToCLM, clmMatrix_matrixToCLM]
  rw [← h, matrixToCLM_clmMatrix]

private noncomputable def embCol {p m : ℕ} (j₀ : Fin p → Fin m) : Cn p →ₗ[ℂ] Cn m where
  toFun v := ∑ r : Fin p, v r • Cn.e (j₀ r)
  map_add' u v := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul, RingHom.id_apply]

private theorem embCol_apply {p m : ℕ} (j₀ : Fin p → Fin m) (v : Cn p) (l : Fin m) :
    embCol j₀ v l = ∑ r : Fin p, v r * (if l = j₀ r then 1 else 0) := by
  have hproj : (∑ r : Fin p, v r • (Cn.e (j₀ r) : Cn m)) l =
      ∑ r : Fin p, (v r • (Cn.e (j₀ r) : Cn m)) l :=
    map_sum (EuclideanSpace.proj l : Cn m →L[ℂ] ℂ) _ _
  change (∑ r : Fin p, v r • (Cn.e (j₀ r) : Cn m)) l = _
  rw [hproj]
  refine Finset.sum_congr rfl fun r _ => ?_
  change v r * (Cn.e (j₀ r) : Cn m) l = _
  rw [Cn.e_apply]

private theorem embCol_apply_self {p m : ℕ} {j₀ : Fin p → Fin m} (hj₀ : Function.Injective j₀)
    (v : Cn p) (s : Fin p) : embCol j₀ v (j₀ s) = v s := by
  rw [embCol_apply, Finset.sum_eq_single s]
  · simp
  · intro r _ hrs
    have hne : j₀ s ≠ j₀ r := fun h => hrs (hj₀ h).symm
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ s) hnot

private theorem embCol_norm {p m : ℕ} {j₀ : Fin p → Fin m} (hj₀ : Function.Injective j₀)
    (v : Cn p) : ‖embCol j₀ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j₀))]
  · rw [Finset.sum_image (fun r _ s _ h => hj₀ h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [embCol_apply_self hj₀]
  · intro l _ hl
    have h0 : embCol j₀ v l = 0 := by
      rw [embCol_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : l ≠ j₀ r := fun h => hl (h ▸ Finset.mem_image_of_mem j₀ (Finset.mem_univ r))
      simp [hne]
    simp [h0]

private theorem matrixToCLM_embCol {p m : ℕ} {R : Matrix (Fin p) (Fin m) ℂ} {j₀ : Fin p → Fin m}
    (hsub : R.submatrix id j₀ = 1) (v : Cn p) :
    matrixToCLM R (embCol j₀ v) = v := by
  apply Cn.ext
  intro i
  change (matrixToCLM R (∑ r : Fin p, v r • (Cn.e (j₀ r) : Cn m))) i = v i
  rw [map_sum]
  have hproj : (∑ r : Fin p, matrixToCLM R (v r • (Cn.e (j₀ r) : Cn m))) i =
      ∑ r : Fin p, (matrixToCLM R (v r • (Cn.e (j₀ r) : Cn m))) i :=
    map_sum (EuclideanSpace.proj i : Cn p →L[ℂ] ℂ) _ _
  rw [hproj]
  have hterm : ∀ r : Fin p,
      (matrixToCLM R (v r • (Cn.e (j₀ r) : Cn m))) i =
        v r * (if i = r then 1 else 0) := by
    intro r
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, matrixToCLM_apply]
    congr 1
    rw [Finset.sum_eq_single (j₀ r)]
    · rw [Cn.e_apply]
      simp only [↓reduceIte, mul_one]
      have h1 := congrArg (fun M => M i r) hsub
      simpa [Matrix.submatrix_apply, Matrix.one_apply] using h1
    · intro l _ hlr
      rw [Cn.e_apply]
      simp [hlr]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  simp only [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hri
    have hne : i ≠ r := hri.symm
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

private theorem lem36_of_identity_block {p m : ℕ} (hpm : p ≤ m) (R : Matrix (Fin p) (Fin m) ℂ)
    {j₀ : Fin p → Fin m} (hsub : R.submatrix id j₀ = 1) :
    ∃ (A : Matrix (Fin p) (Fin p) ℂ) (σ : Equiv.Perm (Fin m))
      (C' : Matrix (Fin p) (Fin (m - p)) ℂ),
      let P : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r l => if r = σ l then 1 else 0
      IsUnit A ∧
      (∀ i r : Fin p, ‖A i r‖ ≤ 1) ∧
      (∀ i r : Fin p, (A * R * P) i (Fin.castLE hpm r) = if i = r then 1 else 0) ∧
      (∀ (i : Fin p) (l : Fin (m - p)), (A * R * P) i ⟨p + l.val, by omega⟩ = C' i l) ∧
      (∀ (i : Fin p) (l : Fin (m - p)), ‖C' i l‖ ≤ 1) := by
  have hj₀_inj : Function.Injective j₀ := by
    intro r₁ r₂ hj
    by_contra hne
    have h1 := congrArg (fun M => M r₁ r₂) hsub
    have h2 := congrArg (fun M => M r₁ r₁) hsub
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, hj, hne, ↓reduceIte] at h1 h2
    rw [h1] at h2
    exact zero_ne_one h2
  have hemb_inj : Function.Injective (embCol j₀) := by
    intro u v huv
    apply Cn.ext
    intro r
    rw [← embCol_apply_self hj₀_inj u r, ← embCol_apply_self hj₀_inj v r, huv]
  let S : Submodule ℂ (Cn m) := LinearMap.range (embCol j₀)
  have hS_dim : Module.finrank ℂ S = p := by
    rw [(LinearEquiv.ofInjective (embCol j₀) hemb_inj).finrank_eq.symm,
      finrank_euclideanSpace, Fintype.card_fin]
  have hR_lower : ∀ x ∈ S, (1 : ℝ) * ‖x‖ ≤ ‖matrixToCLM R x‖ := by
    rintro x ⟨v, rfl⟩
    rw [one_mul, matrixToCLM_embCol hsub, embCol_norm hj₀_inj]
  obtain ⟨A, P, C', hA_unit, ⟨σ, rfl⟩, hARP_id, hARP_C', hC'_le, _, hA_le⟩ :=
    Catlin.C87.lem36 hpm R S hS_dim zero_lt_one hR_lower
  exact ⟨A, σ, C', hA_unit, hA_le ⟨j₀, hsub⟩, hARP_id, hARP_C', hC'_le⟩

private noncomputable def subseqOfInfinite {S : Set ℕ} (hS : S.Infinite) : ℕ → ℕ
  | 0 => Classical.choose (hS.exists_gt 0)
  | m + 1 => Classical.choose (hS.exists_gt (subseqOfInfinite hS m))

private theorem subseqOfInfinite_mem {S : Set ℕ} (hS : S.Infinite) (m : ℕ) :
    subseqOfInfinite hS m ∈ S := by
  cases m with
  | zero => exact (Classical.choose_spec (hS.exists_gt 0)).1
  | succ m => exact (Classical.choose_spec (hS.exists_gt (subseqOfInfinite hS m))).1

private theorem strictMono_subseqOfInfinite {S : Set ℕ} (hS : S.Infinite) :
    StrictMono (subseqOfInfinite hS) :=
  strictMono_nat_of_lt_succ fun m =>
    (Classical.choose_spec (hS.exists_gt (subseqOfInfinite hS m))).2

/-! ### Helpers for Steps 4 and 5 -/

private theorem holomorphic_poly_eq_sum {n d : ℕ} {p : Poly (Fin n)}
    (hp : Poly.IsHolomorphic p) (hdeg : p.totalDegree ≤ d) :
    p = ∑ α ∈ midxLe (Fin n) d, MvPolynomial.C (Poly.zcoeff p α 0) * Poly.zmono α 0 := by
  classical
  apply Poly.ext_coeff
  intro α β
  unfold Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  by_cases hβ : β = 0
  · subst hβ
    by_cases hα : α ∈ midxLe (Fin n) d
    · rw [Finset.sum_eq_single α]
      · rw [MvPolynomial.coeff_C_mul]
        change p.coeff (Poly.biIdx α 0) =
          p.coeff (Poly.biIdx α 0) * Poly.zcoeff (Poly.zmono α 0 : Poly (Fin n)) α 0
        rw [Poly.zcoeff_zmono]
        simp
      · intro γ _ hγα
        rw [MvPolynomial.coeff_C_mul]
        change _ * Poly.zcoeff (Poly.zmono γ 0 : Poly (Fin n)) α 0 = 0
        rw [Poly.zcoeff_zmono]
        simp [hγα]
      · intro hnot
        exact absurd hα hnot
    · rw [Finset.sum_eq_zero]
      · refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hdeg.trans_lt ?_)
        rw [mem_midxLe, not_le] at hα
        have hsum : ((Poly.biIdx α (0 : Fin n → ℕ)).sum fun _ e => e) = midxAbs α := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
          simp [Poly.biIdx_inl, Poly.biIdx_inr, midxAbs]
        change d < (Poly.biIdx α (0 : Fin n → ℕ)).sum fun _ e => e
        rw [hsum]
        omega
      · intro γ hγ
        have hγα : γ ≠ α := fun h => hα (h ▸ hγ)
        rw [MvPolynomial.coeff_C_mul]
        change _ * Poly.zcoeff (Poly.zmono γ 0 : Poly (Fin n)) α 0 = 0
        rw [Poly.zcoeff_zmono]
        simp [hγα]
  · have hlhs : p.coeff (Poly.biIdx α β) = 0 := by
      by_contra hne
      exact hβ (hp α β hne)
    rw [hlhs, eq_comm]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [MvPolynomial.coeff_C_mul]
    change _ * Poly.zcoeff (Poly.zmono γ 0 : Poly (Fin n)) α β = 0
    rw [Poly.zcoeff_zmono]
    have h0β : (0 : Fin n → ℕ) ≠ β := Ne.symm hβ
    simp [h0β]

private theorem toFn_eq_sum_of_isHolomorphic {n d : ℕ} {p : Poly (Fin n)}
    (hp : Poly.IsHolomorphic p) (hdeg : p.totalDegree ≤ d) (z : Cn n) :
    Poly.toFn p z =
      ∑ α ∈ midxLe (Fin n) d,
        Poly.zcoeff p α 0 * yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α z := by
  conv_lhs => rw [holomorphic_poly_eq_sum hp hdeg]
  unfold Poly.toFn
  simp only [Poly.zeval, map_sum, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  change Poly.toFn (Poly.zmono α 0) z = yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α z
  rw [toFn_zmono_eq_wirtMonomial]
  simp [wirtMonomial, yMonomial]

private theorem differentiable_toFn_of_isHolomorphic {n d : ℕ} {p : Poly (Fin n)}
    (hp : Poly.IsHolomorphic p) (hdeg : p.totalDegree ≤ d) :
    Differentiable ℂ (Poly.toFn p) := by
  have heq : Poly.toFn p = fun z =>
      ∑ α ∈ midxLe (Fin n) d,
        Poly.zcoeff p α 0 * yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α z :=
    funext (toFn_eq_sum_of_isHolomorphic hp hdeg)
  rw [heq]
  intro z
  have haux : ∀ s : Finset (Fin n → ℕ),
      DifferentiableAt ℂ
        (fun w : Cn n =>
          ∑ α ∈ s, Poly.zcoeff p α 0 * yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α w) z := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact differentiableAt_const (0 : ℂ)
    | insert α s hα ih =>
      have hterm : DifferentiableAt ℂ
          (fun w : Cn n =>
            Poly.zcoeff p α 0 * yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α w) z :=
        (differentiable_yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α z).const_mul _
      have hsum : (fun w : Cn n =>
            ∑ μ ∈ insert α s,
              Poly.zcoeff p μ 0 * yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) μ w) =
          fun w =>
            Poly.zcoeff p α 0 * yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α w +
              ∑ μ ∈ s, Poly.zcoeff p μ 0 * yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) μ w := by
        funext w
        exact Finset.sum_insert hα
      rw [hsum]
      exact hterm.add ih
  exact haux (midxLe (Fin n) d)

private theorem exists_one_le_norm_le_of_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} (hu : Filter.Tendsto u Filter.atTop (𝓝 (0 : E))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ, ‖u k‖ ≤ M := by
  have hev : ∀ᶠ k : ℕ in Filter.atTop, u k ∈ Metric.ball (0 : E) 1 :=
    hu (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1 + ∑ j ∈ Finset.range k₀, ‖u j‖, ?_, fun k => ?_⟩
  · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k₀, ‖u j‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · by_cases hk : k < k₀
    · have hle : ‖u k‖ ≤ ∑ j ∈ Finset.range k₀, ‖u j‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)
      linarith
    · have hlt : ‖u k‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hk₀ k (by omega)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k₀, ‖u j‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith

private theorem contDiffAt_of_differentiableOn_disc {R : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (k : ℕ) :
    ContDiffAt ℂ k f 0 := by
  let e1 : ℂ →L[ℂ] Cn 1 := (ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e 0)
  let p1 : Cn 1 →L[ℂ] ℂ := EuclideanSpace.proj 0
  have hp1e1 : ∀ t : ℂ, p1 (e1 t) = t := by
    intro t
    change (t • (Cn.e 0 : Cn 1)) 0 = t
    simp
  let V : Set (Cn 1) := p1 ⁻¹' Metric.ball (0 : ℂ) R
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage p1.continuous
  have h0V : (0 : Cn 1) ∈ V := by simp [V, hR]
  have hfV : DifferentiableOn ℂ (f ∘ p1) V :=
    hf.comp p1.differentiable.differentiableOn (fun _ hv => hv)
  have hcdV : ContDiffOn ℂ ∞ (f ∘ p1) V := hfV.contDiffOn_complex hV_open le_rfl
  have hcd1 : ContDiffOn ℂ ∞ ((f ∘ p1) ∘ e1) (e1 ⁻¹' V) :=
    hcdV.comp e1.contDiff.contDiffOn (fun _ ht => ht)
  have heq : (f ∘ p1) ∘ e1 = f := by
    funext t
    exact congrArg f (hp1e1 t)
  rw [heq] at hcd1
  have h0_mem : (0 : ℂ) ∈ e1 ⁻¹' V := by
    change e1 0 ∈ V
    simpa using h0V
  exact (hcd1.contDiffAt ((hV_open.preimage e1.continuous).mem_nhds h0_mem)).of_le (by simp)

private theorem wirt_yMonomial_mul_holo_expand {n d : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    (γ β : Fin n → ℕ) {p : Poly (Fin n)} (hp : Poly.IsHolomorphic p) (hdeg : p.totalDegree ≤ d)
    (v : Cn n) :
    wirt β 0 ((fun z : Cn n => yMonomial y γ z * Poly.toFn p z) ∘ y.symm) v =
      ∑ α ∈ midxLe (Fin n) d,
        Poly.zcoeff p α 0 *
          wirt β 0 (fun u : Cn n =>
            Poly.toFn (Poly.zmono γ 0) u *
              yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α (y.symm u)) v := by
  let G : (Fin n → ℕ) → Cn n → ℂ := fun α u =>
    Poly.toFn (Poly.zmono γ 0) u *
      yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α (y.symm u)
  have hG_cd : ∀ α : Fin n → ℕ, ContDiff ℝ ∞ (G α) := fun α => by
    have h1 : ContDiff ℝ ∞ (Poly.toFn (Poly.zmono γ 0)) := Poly.contDiff_toFn_real _
    have h2 : ContDiff ℝ ∞ (fun u : Cn n =>
        yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α (y.symm u)) := by
      have heq2 : (fun u : Cn n =>
          yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α (y.symm u)) =
          Poly.toFn (Poly.zmono α 0) ∘ y.symm := by
        funext u
        have h := congrFun (yMonomial_comp_symm (ContinuousLinearEquiv.refl ℂ (Cn n)) α) (y.symm u)
        simpa [Function.comp_apply] using h
      rw [heq2]
      exact (Poly.contDiff_toFn_real _).comp
        (y.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
    exact h1.mul h2
  have hfn_eq : ((fun z : Cn n => yMonomial y γ z * Poly.toFn p z) ∘ y.symm) =
      fun u : Cn n => ∑ α ∈ midxLe (Fin n) d, Poly.zcoeff p α 0 * G α u := by
    funext u
    simp only [Function.comp_apply, toFn_eq_sum_of_isHolomorphic hp hdeg (y.symm u),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hy := congrFun (yMonomial_comp_symm y γ) u
    simp only [Function.comp_apply] at hy
    rw [hy]
    dsimp [G]
    ring
  rw [hfn_eq]
  rw [wirt_sum_on β 0 (midxLe (Fin n) d)
    (fun α _ => (contDiff_const.mul (hG_cd α)).contDiffOn) isOpen_univ (by simp) (Set.mem_univ v)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [wirt_const_mul]

/-! ### Helpers for Step 6 -/

private theorem wirt_repFn_eq_zero_of_mem_maxIdeal_pow {n : ℕ} (y : Cn n ≃L[ℂ] Cn n) :
    ∀ {k : ℕ} {g : HoloGerm n}, g ∈ (maxIdeal n) ^ k →
      ∀ β : Fin n → ℕ, midxAbs β < k → wirt β 0 (g.repFn ∘ y.symm) 0 = 0
  | 0, _, _, _, hlt => by omega
  | k + 1, g, hg, β, hβ => by
    rw [pow_succ] at hg
    revert β
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro g₁ hg₁ g₂ hg₂ β hβ
      have hev_base : (g₁ * g₂).repFn =ᶠ[𝓝 (0 : Cn n)] g₁.repFn * g₂.repFn := by
        apply Filter.Germ.coe_eq.mp
        rw [HoloGerm.coe_repFn]
        change g₁.1 * g₂.1 = ↑(g₁.repFn * g₂.repFn)
        rw [← HoloGerm.coe_repFn g₁, ← HoloGerm.coe_repFn g₂]
        rfl
      have hev : ((g₁ * g₂).repFn ∘ y.symm) =ᶠ[𝓝 (0 : Cn n)]
          ((g₁.repFn ∘ y.symm) * (g₂.repFn ∘ y.symm)) :=
        hev_base.comp_tendsto (y.symm.continuous.tendsto' 0 0 (map_zero y.symm))
      rw [wirt_congr_of_eventuallyEq β 0 hev,
        wirt_mul β 0 (smoothNear_repFn_comp_symm y g₁) (smoothNear_repFn_comp_symm y g₂)]
      refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν hν => ?_
      have hν0 : ν = 0 := by
        ext m
        exact Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hν m)
      subst hν0
      have hsub0 : (0 : Fin n → ℕ) - 0 = 0 := rfl
      rw [hsub0]
      by_cases hμβ : μ = β
      · subst hμβ
        have hsubβ : μ - μ = 0 := by ext m; simp
        rw [hsubβ, wirt_zero_zero]
        change _ * g₂.repFn (y.symm 0) = 0
        rw [map_zero, ← eval0_eq_repFn_zero', (mem_maxIdeal_iff g₂).mp hg₂, mul_zero]
      · have hμ_le : ∀ m, μ m ≤ β m := Finset.mem_Iic.mp hμ
        have hex : ∃ m : Fin n, μ m < β m := by
          by_contra! hall
          exact hμβ (funext fun m => le_antisymm (hμ_le m) (hall m))
        obtain ⟨m₀, hm₀⟩ := hex
        have hlt : midxAbs μ < midxAbs β :=
          Finset.sum_lt_sum (fun m _ => hμ_le m) ⟨m₀, Finset.mem_univ m₀, hm₀⟩
        rw [wirt_repFn_eq_zero_of_mem_maxIdeal_pow y hg₁ μ (by omega), mul_zero, zero_mul]
    · intro x₁ x₂ hx₁ hx₂ β hβ
      have hev_base : (x₁ + x₂).repFn =ᶠ[𝓝 (0 : Cn n)] x₁.repFn + x₂.repFn := by
        apply Filter.Germ.coe_eq.mp
        rw [HoloGerm.coe_repFn]
        change x₁.1 + x₂.1 = ↑(x₁.repFn + x₂.repFn)
        rw [← HoloGerm.coe_repFn x₁, ← HoloGerm.coe_repFn x₂]
        rfl
      have hev : ((x₁ + x₂).repFn ∘ y.symm) =ᶠ[𝓝 (0 : Cn n)]
          ((x₁.repFn ∘ y.symm) + (x₂.repFn ∘ y.symm)) :=
        hev_base.comp_tendsto (y.symm.continuous.tendsto' 0 0 (map_zero y.symm))
      rw [wirt_congr_of_eventuallyEq β 0 hev,
        wirt_add β 0 (smoothNear_repFn_comp_symm y x₁) (smoothNear_repFn_comp_symm y x₂),
        hx₁ β hβ, hx₂ β hβ, add_zero]

private noncomputable def witJetPoly {n N : ℕ} (u : Cn (jetDim n N)) : Poly (Fin n) :=
  ∑ c : Fin (jetDim n N), MvPolynomial.C (u c) * Poly.zmono (jetMidxEquiv n N c).1 0

private noncomputable def witJetFn {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    (u : Cn (jetDim n N)) (z : Cn n) : ℂ :=
  ∑ c : Fin (jetDim n N), u c * yMonomial y (jetMidxEquiv n N c).1 z

private theorem differentiable_witJetFn {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    (u : Cn (jetDim n N)) : Differentiable ℂ (witJetFn y u) := by
  intro z
  unfold witJetFn
  have haux : ∀ s : Finset (Fin (jetDim n N)),
      DifferentiableAt ℂ
        (fun w : Cn n => ∑ c ∈ s, u c * yMonomial y (jetMidxEquiv n N c).1 w) z := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact differentiableAt_const (0 : ℂ)
    | insert c s hc ih =>
      have hterm : DifferentiableAt ℂ
          (fun w : Cn n => u c * yMonomial y (jetMidxEquiv n N c).1 w) z :=
        (differentiable_yMonomial y (jetMidxEquiv n N c).1 z).const_mul (u c)
      have heq : (fun w : Cn n => ∑ d ∈ insert c s, u d * yMonomial y (jetMidxEquiv n N d).1 w) =
          fun w => u c * yMonomial y (jetMidxEquiv n N c).1 w +
            ∑ d ∈ s, u d * yMonomial y (jetMidxEquiv n N d).1 w := by
        funext w
        exact Finset.sum_insert hc
      rw [heq]
      exact hterm.add ih
  exact haux Finset.univ

private noncomputable def witJetGerm {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    (u : Cn (jetDim n N)) : HoloGerm n :=
  HoloGerm.ofHoloOn (witJetFn y u) isOpen_univ (Set.mem_univ 0)
    (differentiable_witJetFn y u).differentiableOn

private theorem eval0_witJetGerm {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    (u : Cn (jetDim n N)) : (witJetGerm y u).eval0 = 0 := by
  rw [witJetGerm, HoloGerm.eval0_ofHoloOn]
  unfold witJetFn
  refine Finset.sum_eq_zero fun c _ => ?_
  have hpos : 1 ≤ midxAbs (jetMidxEquiv n N c).1 :=
    (Finset.mem_filter.mp (jetMidxEquiv n N c).2).2
  rw [yMonomial_zero_of_pos y hpos, mul_zero]

private theorem jetVecGerm_witJetGerm {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    (u : Cn (jetDim n N)) : jetVecGerm y N (witJetGerm y u) = u := by
  apply Cn.ext
  intro d
  change wirt (jetMidxEquiv n N d).1 0 ((witJetGerm y u).repFn ∘ y.symm) (y 0) /
    (midxFact (jetMidxEquiv n N d).1 : ℂ) = u d
  simp only [map_zero]
  set β_d : Fin n → ℕ := (jetMidxEquiv n N d).1
  have hev_base : (witJetGerm y u).repFn =ᶠ[𝓝 (0 : Cn n)] witJetFn y u :=
    HoloGerm.repFn_eventuallyEq_ofHoloOn _ isOpen_univ (Set.mem_univ 0) _
  have hcomp_eq : witJetFn y u ∘ y.symm = Poly.toFn (witJetPoly u) := by
    funext v
    simp only [Function.comp_apply, witJetFn, witJetPoly, Poly.toFn, Poly.zeval, map_sum,
      map_mul, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    have h := congrFun (yMonomial_comp_symm y (jetMidxEquiv n N c).1) v
    simpa only [Function.comp_apply, Poly.toFn, Poly.zeval] using h
  have hev : ((witJetGerm y u).repFn ∘ y.symm) =ᶠ[𝓝 (0 : Cn n)] Poly.toFn (witJetPoly u) := by
    rw [← hcomp_eq]
    exact hev_base.comp_tendsto (y.symm.continuous.tendsto' 0 0 (map_zero y.symm))
  have hfact_ne : (midxFact β_d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (midxFact_pos β_d).ne'
  rw [wirt_congr_of_eventuallyEq β_d 0 hev, Poly.wirt_toFn_zero]
  have hfact0 : (midxFact (0 : Fin n → ℕ) : ℂ) = 1 := by
    simp [midxFact]
  rw [hfact0, mul_one, mul_div_cancel_right₀ _ hfact_ne]
  unfold witJetPoly Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single d]
  · change (MvPolynomial.C (u d) * Poly.zmono β_d 0).coeff (Poly.biIdx β_d 0) = u d
    rw [MvPolynomial.coeff_C_mul]
    have hz : Poly.zcoeff (Poly.zmono β_d 0 : Poly (Fin n)) β_d 0 = 1 := by
      rw [Poly.zcoeff_zmono]
      simp
    change u d * Poly.zcoeff (Poly.zmono β_d 0 : Poly (Fin n)) β_d 0 = u d
    rw [hz, mul_one]
  · intro c _ hcd
    rw [MvPolynomial.coeff_C_mul]
    change u c * Poly.zcoeff (Poly.zmono (jetMidxEquiv n N c).1 0 : Poly (Fin n)) β_d 0 = 0
    have hne : (jetMidxEquiv n N c).1 ≠ β_d := fun h =>
      hcd ((jetMidxEquiv n N).injective (Subtype.ext h))
    rw [Poly.zcoeff_zmono]
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ d) hnot

private theorem jetVecGerm_one {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n) :
    jetVecGerm y N (1 : HoloGerm n) = 0 := by
  apply Cn.ext
  intro c
  simp only [PiLp.zero_apply]
  change wirt (jetMidxEquiv n N c).1 0 ((1 : HoloGerm n).repFn ∘ y.symm) (y 0) /
    (midxFact (jetMidxEquiv n N c).1 : ℂ) = 0
  simp only [map_zero]
  set β : Fin n → ℕ := (jetMidxEquiv n N c).1
  have hev_base : (1 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (1 : ℂ) := by
    apply Filter.Germ.coe_eq.mp
    rw [HoloGerm.coe_repFn]
    rfl
  have hev : ((1 : HoloGerm n).repFn ∘ y.symm) =ᶠ[𝓝 (0 : Cn n)]
      Poly.toFn (MvPolynomial.C 1 : Poly (Fin n)) := by
    refine (hev_base.comp_tendsto (y.symm.continuous.tendsto' 0 0 (map_zero y.symm))).trans ?_
    filter_upwards with u
    simp [Poly.toFn, Poly.zeval]
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hpos : 1 ≤ midxAbs β := (Finset.mem_filter.mp (jetMidxEquiv n N c).2).2
    simp [h0, midxAbs] at hpos
  rw [wirt_congr_of_eventuallyEq β 0 hev, Poly.wirt_toFn_zero, Poly.zcoeff_C]
  simp [hβ_ne]

/-! ### Helpers for Step 1 and Step 7 -/

private theorem disc_curve_lipschitz {n : ℕ} {R₀ A_γ : ℝ} (hR₀ : 0 < R₀) (hA_nn : 0 ≤ A_γ)
    {γ_y : ℂ → Cn n} (hγ_diff : DifferentiableOn ℂ γ_y (Metric.ball (0 : ℂ) R₀))
    (hγ0 : γ_y 0 = 0) (hA : ∀ t ∈ Metric.ball (0 : ℂ) R₀, ‖γ_y t‖ ≤ A_γ) :
    ∀ t ∈ Metric.ball (0 : ℂ) (R₀ / 2), ‖γ_y t‖ ≤ (2 * A_γ / R₀) * ‖t‖ := by
  let e1 : ℂ →L[ℂ] Cn 1 := (ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e 0)
  let p1 : Cn 1 →L[ℂ] ℂ := EuclideanSpace.proj 0
  have hnorm_cn1 : ∀ x : Cn 1, ‖x‖ = ‖x 0‖ := by
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp
  have hp1e1 : ∀ t : ℂ, p1 (e1 t) = t := by
    intro t
    change (t • (Cn.e 0 : Cn 1)) 0 = t
    simp
  have hnorm_e1 : ∀ t : ℂ, ‖e1 t‖ = ‖t‖ := by
    intro t
    rw [hnorm_cn1]
    exact congrArg norm (hp1e1 t)
  let g : Cn 1 → Cn n := γ_y ∘ p1
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : Cn 1) R₀) := by
    refine hγ_diff.comp p1.differentiable.differentiableOn fun x hx => ?_
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    change ‖x 0‖ < R₀
    rwa [← hnorm_cn1]
  have hg0 : g 0 = 0 := by simp [g, p1, hγ0]
  have hA_g : ∀ x ∈ Metric.ball (0 : Cn 1) R₀, ‖g x - g 0‖ ≤ A_γ := by
    intro x hx
    rw [hg0, sub_zero]
    refine hA (p1 x) ?_
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    change ‖x 0‖ < R₀
    rwa [← hnorm_cn1]
  intro t ht
  have ht_lt : ‖t‖ < R₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hx_mem : e1 t ∈ Metric.ball (0 : Cn 1) R₀ := by
    rw [Metric.mem_ball, dist_zero_right, hnorm_e1]
    linarith
  have hb := norm_sub_wirtTaylorPoly_le_of_ball hg_diff hA_g (le_rfl : 1 ≤ 1) hx_mem
  have hT0 : (Cn.mk fun i => Poly.toFn (wirtTaylorPoly 0 (fun y => g y i) 0) (e1 t)) = 0 := by
    rw [toFn_wirtTaylorPoly_eq_sum_holoHomogMap Metric.isOpen_ball hg_diff 0
      (Metric.mem_ball_self hR₀) (e1 t), Finset.sum_range_one, holoHomogMap_zero_deg, hg0]
  have hge1 : g (e1 t) = γ_y t := congrArg γ_y (hp1e1 t)
  simp only [Nat.sub_self, hT0, sub_zero, hge1, hnorm_e1, pow_one] at hb
  have hdenom : 1 / 2 ≤ 1 - ‖t‖ / R₀ := by
    have hdiv : ‖t‖ / R₀ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR₀ two_pos]
      linarith
    linarith
  calc
    ‖γ_y t‖ ≤ A_γ * (‖t‖ / R₀) / (1 - ‖t‖ / R₀) := hb
    _ ≤ A_γ * (‖t‖ / R₀) / (1 / 2) :=
        div_le_div_of_nonneg_left
          (mul_nonneg hA_nn (div_nonneg (norm_nonneg t) hR₀.le)) (by positivity) hdenom
    _ = (2 * A_γ / R₀) * ‖t‖ := by ring

private theorem exists_maxWirtNorm_bound_on_closedBall {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {w₀ : Cn n} {r : ℝ} (_hr : 0 < r) (hsub : Metric.closedBall w₀ r ⊆ U) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall w₀ r, maxWirtNorm k f z ≤ M := by
  let g : Cn n → ℝ := fun z => ∑ p ∈ biMidxEq n k, ‖wirt p.1 p.2 f z‖
  have hg_cont : ContinuousOn g (Metric.closedBall w₀ r) := by
    have haux : ∀ s : Finset ((Fin n → ℕ) × (Fin n → ℕ)),
        ContinuousOn (fun z : Cn n => ∑ p ∈ s, ‖wirt p.1 p.2 f z‖) (Metric.closedBall w₀ r) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        exact continuousOn_const
      | insert p s hp ih =>
        have hcd : ContDiffOn ℝ ∞ (wirt p.1 p.2 f) U := wirt_contDiffOn_top hf hU
        have hp_cont : ContinuousOn (fun z : Cn n => ‖wirt p.1 p.2 f z‖)
            (Metric.closedBall w₀ r) := (hcd.continuousOn.mono hsub).norm
        have heq : (fun z : Cn n => ∑ q ∈ insert p s, ‖wirt q.1 q.2 f z‖) =
            fun z => ‖wirt p.1 p.2 f z‖ + ∑ q ∈ s, ‖wirt q.1 q.2 f z‖ := by
          funext z
          exact Finset.sum_insert hp
        rw [heq]
        exact hp_cont.add ih
    exact haux (biMidxEq n k)
  obtain ⟨C, hC⟩ := (isCompact_closedBall w₀ r).exists_bound_of_continuousOn hg_cont
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have hsup_le : maxWirtNorm k f z ≤ g z := by
    unfold maxWirtNorm
    let g_nn : NNReal := ⟨g z, Finset.sum_nonneg fun _ _ => norm_nonneg _⟩
    change (((biMidxEq n k).sup fun p => ‖wirt p.1 p.2 f z‖₊ : NNReal) : ℝ) ≤ (g_nn : ℝ)
    rw [NNReal.coe_le_coe, Finset.sup_le_iff]
    intro p hp
    rw [← NNReal.coe_le_coe]
    exact Finset.single_le_sum (fun q _ => norm_nonneg (wirt q.1 q.2 f z)) hp
  have hgz_le : g z ≤ max C 0 :=
    (le_abs_self (g z)).trans ((Real.norm_eq_abs (g z) ▸ hC z hz).trans (le_max_left _ _))
  exact hsup_le.trans hgz_le

private theorem toFn_wirtTaylorPoly_holo_split {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    {f : Cn n → ℂ} {U : Set (Cn n)} (hU : IsOpen U) {w₀ : Cn n} (hw₀ : w₀ ∈ U)
    (hf : DifferentiableOn ℂ f U) (u : Cn n) :
    Poly.toFn (wirtTaylorPoly N (f ∘ y.symm) (y w₀)) u =
      f w₀ + ∑ c : Fin (jetDim n N),
        jetVec y N w₀ f c * ∏ m : Fin n, (u m) ^ ((jetMidxEquiv n N c).1 m) := by
  let f_y : Cn n → ℂ := f ∘ y.symm
  let U_y : Set (Cn n) := y.symm ⁻¹' U
  have hU_y : IsOpen U_y := hU.preimage y.symm.continuous
  have hw_y : y w₀ ∈ U_y := by
    change y.symm (y w₀) ∈ U
    simpa using hw₀
  have hf_y : DifferentiableOn ℂ f_y U_y :=
    hf.comp y.symm.differentiable.differentiableOn (fun _ hv => hv)
  have hT_holo : Poly.IsHolomorphic (wirtTaylorPoly N f_y (y w₀)) :=
    isHolomorphic_wirtTaylorPoly hU_y hf_y N hw_y
  have hT_deg : (wirtTaylorPoly N f_y (y w₀)).totalDegree ≤ N :=
    totalDegree_wirtTaylorPoly_le N f_y (y w₀)
  change Poly.toFn (wirtTaylorPoly N f_y (y w₀)) u = _
  rw [toFn_eq_sum_of_isHolomorphic hT_holo hT_deg u]
  have h0_mem : (0 : Fin n → ℕ) ∈ midxLe (Fin n) N := by simp [mem_midxLe, midxAbs]
  rw [← Finset.add_sum_erase (midxLe (Fin n) N) _ h0_mem]
  have herase : (midxLe (Fin n) N).erase 0 = jetMidxSet n N := by
    ext α
    simp only [Finset.mem_erase, jetMidxSet, Finset.mem_filter, mem_midxLe]
    refine ⟨fun ⟨hne, hle⟩ => ⟨hle, ?_⟩, fun ⟨hle, hpos⟩ => ⟨?_, hle⟩⟩
    · by_contra! hlt
      have h0 : midxAbs α = 0 := by omega
      refine hne (funext fun m => ?_)
      have hm : α m ≤ midxAbs α :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      change α m = 0
      omega
    · intro h0
      subst h0
      simp [midxAbs] at hpos
  rw [herase]
  congr 1
  · rw [zcoeff_wirtTaylorPoly]
    simp [midxAbs, midxFact, wirt_zero_zero, yMonomial, f_y]
  · rw [← Finset.sum_coe_sort (jetMidxSet n N), ← (jetMidxEquiv n N).sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    set β : Fin n → ℕ := (jetMidxEquiv n N c).1
    have hβ_le : midxAbs β ≤ N :=
      mem_midxLe.mp (Finset.mem_filter.mp (jetMidxEquiv n N c).2).1
    have hβ0_le : midxAbs β + midxAbs (0 : Fin n → ℕ) ≤ N := by
      simpa [midxAbs] using hβ_le
    simp only [zcoeff_wirtTaylorPoly, hβ0_le, ↓reduceIte]
    have hfact0 : (midxFact (0 : Fin n → ℕ) : ℂ) = 1 := by simp [midxFact]
    rw [hfact0, mul_one]
    rfl

private theorem jetVec_rem_mul_eq_zero {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    (b : HoloGerm n) (p : Poly (Fin n)) :
    let b_y : Cn n → ℂ := b.repFn ∘ y.symm
    let T_poly : Poly (Fin n) := wirtTaylorPoly N b_y 0
    jetVec y N 0 (fun z => (b.repFn z - Poly.toFn T_poly (y z)) * Poly.toFn p z) = 0 := by
  intro b_y T_poly
  apply Cn.ext
  intro c
  simp only [PiLp.zero_apply]
  dsimp [jetVec]
  simp only [map_zero]
  set β : Fin n → ℕ := (jetMidxEquiv n N c).1
  have hβ_le : midxAbs β ≤ N :=
    mem_midxLe.mp (Finset.mem_filter.mp (jetMidxEquiv n N c).2).1
  let U_b : Set (Cn n) := y.symm ⁻¹' b.repDom
  have hU_b : IsOpen U_b := b.isOpen_repDom.preimage y.symm.continuous
  have h0U_b : (0 : Cn n) ∈ U_b := by simp [U_b, b.zero_mem_repDom]
  have hb_y_cd : ContDiffOn ℝ ∞ b_y U_b :=
    (b.differentiableOn_repFn.contDiffOn_real b.isOpen_repDom le_rfl).comp
      (y.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn (fun _ hx => hx)
  let rem_u : Cn n → ℂ := fun u => b_y u - Poly.toFn T_poly u
  let p_u : Cn n → ℂ := Poly.toFn p ∘ y.symm
  have hcomp_eq : ((fun z => (b.repFn z - Poly.toFn T_poly (y z)) * Poly.toFn p z) ∘ y.symm) =
      rem_u * p_u := by
    funext u
    simp [Function.comp_apply, rem_u, p_u, b_y]
  have hrem_smooth : SmoothNear rem_u 0 :=
    ⟨U_b, hU_b, h0U_b, hb_y_cd.sub (Poly.contDiff_toFn_real T_poly).contDiffOn⟩
  have hp_smooth : SmoothNear p_u 0 :=
    SmoothNear.of_contDiff
      ((Poly.contDiff_toFn_real p).comp
        (y.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff) 0
  rw [hcomp_eq, wirt_mul β 0 hrem_smooth hp_smooth]
  have hsum0 : (∑ μ ∈ Finset.Iic β, ∑ ν ∈ Finset.Iic (0 : Fin n → ℕ),
      (midxChoose β μ : ℂ) * (midxChoose 0 ν : ℂ) *
        wirt μ ν rem_u 0 * wirt (β - μ) (0 - ν) p_u 0) = 0 := by
    refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν hν => ?_
    have hν0 : ν = 0 := by
      ext m
      exact Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hν m)
    subst hν0
    have hμ_le : midxAbs μ ≤ midxAbs β :=
      Finset.sum_le_sum fun m _ => Finset.mem_Iic.mp hμ m
    have hμ0_le : midxAbs μ + midxAbs (0 : Fin n → ℕ) ≤ N := by
      simpa [midxAbs] using hμ_le.trans hβ_le
    have hw0 : wirt μ 0 rem_u 0 = 0 :=
      wirt_remainder_zero hU_b h0U_b hb_y_cd hμ0_le
    rw [hw0, mul_zero, zero_mul]
  rw [hsum0, zero_div]

private theorem jetVec_taylor_mul_expand {n N : ℕ} (y : Cn n ≃L[ℂ] Cn n)
    {T_poly : Poly (Fin n)} (hT_holo : Poly.IsHolomorphic T_poly)
    (hT_deg : T_poly.totalDegree ≤ N) (p : Poly (Fin n)) :
    jetVec y N 0 (fun z => Poly.toFn T_poly (y z) * Poly.toFn p z) =
      ∑ γ ∈ midxLe (Fin n) N,
        Poly.zcoeff T_poly γ 0 •
          jetVec y N 0 (fun z => yMonomial y γ z * Poly.toFn p z) := by
  apply Cn.ext
  intro c
  have hproj : (∑ γ ∈ midxLe (Fin n) N,
      Poly.zcoeff T_poly γ 0 •
        jetVec y N 0 (fun z => yMonomial y γ z * Poly.toFn p z)) c =
      ∑ γ ∈ midxLe (Fin n) N,
        (Poly.zcoeff T_poly γ 0 •
          jetVec y N 0 (fun z => yMonomial y γ z * Poly.toFn p z)) c :=
    map_sum (EuclideanSpace.proj c : Cn (jetDim n N) →L[ℂ] ℂ) _ _
  rw [hproj]
  simp only [PiLp.smul_apply, smul_eq_mul]
  dsimp [jetVec]
  simp only [map_zero]
  set β : Fin n → ℕ := (jetMidxEquiv n N c).1
  let H : (Fin n → ℕ) → Cn n → ℂ :=
    fun γ u => yMonomial y γ (y.symm u) * Poly.toFn p (y.symm u)
  have hH_cd : ∀ γ : Fin n → ℕ, ContDiff ℝ ∞ (H γ) := fun γ => by
    have heq1 : (fun u : Cn n => yMonomial y γ (y.symm u)) = Poly.toFn (Poly.zmono γ 0) :=
      yMonomial_comp_symm y γ
    have h1 : ContDiff ℝ ∞ (fun u : Cn n => yMonomial y γ (y.symm u)) := by
      rw [heq1]
      exact Poly.contDiff_toFn_real _
    have h2 : ContDiff ℝ ∞ (fun u : Cn n => Poly.toFn p (y.symm u)) :=
      (Poly.contDiff_toFn_real p).comp
        (y.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
    exact h1.mul h2
  have hfn_eq : ((fun z => Poly.toFn T_poly (y z) * Poly.toFn p z) ∘ y.symm) =
      fun u => ∑ γ ∈ midxLe (Fin n) N, Poly.zcoeff T_poly γ 0 * H γ u := by
    funext u
    simp only [Function.comp_apply, y.apply_symm_apply,
      toFn_eq_sum_of_isHolomorphic hT_holo hT_deg u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hy : yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) γ u = yMonomial y γ (y.symm u) := by
      simp [yMonomial]
    rw [hy]
    dsimp [H]
    ring
  rw [hfn_eq]
  rw [wirt_sum_on β 0 (midxLe (Fin n) N)
    (fun γ _ => (contDiff_const.mul (hH_cd γ)).contDiffOn)
    isOpen_univ (by simp) (Set.mem_univ 0), Finset.sum_div]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [wirt_const_mul, mul_div_assoc]
  rfl

/-- [c87:aux:W6-curve-jets] If holomorphic polynomials `f_{k,l} → f_{0,l}` of bounded degree vanish at `w_k → 0` and have small jets up to order `N` along curves `Γ_k` transverse to `y_1`, then `dim_ℂ O_n / (f_{0,1}, …, f_{0,s}) ≥ N + 1`. -/
theorem curveJets {n s : ℕ} (hn : 1 ≤ n) {N d_f : ℕ} (hN : 1 ≤ N)
    {θ' c_S C_Γ C_f : ℝ} (hθ' : 0 < θ') (hc_S : 0 < c_S)
    {ρ : ℕ → ℝ} (hρ_pos : ∀ k : ℕ, 0 < ρ k)
    (hρ_lim : Filter.Tendsto ρ Filter.atTop (𝓝 (0 : ℝ)))
    {w : ℕ → Cn n} (hw_lim : Filter.Tendsto w Filter.atTop (𝓝 (0 : Cn n)))
    (y : Cn n ≃L[ℂ] Cn n)
    {Γ : ℕ → ℂ → Cn n}
    (hΓ_holo : ∀ k : ℕ, DifferentiableOn ℂ (Γ k) (disc (c_S * ρ k)))
    (hΓ_zero : ∀ k : ℕ, Γ k 0 = w k)
    (hΓ_bound : ∀ k : ℕ, ∀ t ∈ disc (c_S * ρ k), ‖Γ k t - w k‖ ≤ C_Γ * ρ k)
    (hΓ_y1 : ∀ k : ℕ, ∀ t ∈ disc (c_S * ρ k), (y (Γ k t - w k)) ⟨0, hn⟩ = t)
    {fk : ℕ → Fin s → Poly (Fin n)} {f₀ : Fin s → Poly (Fin n)}
    (hfk : ∀ (k : ℕ) (l : Fin s), Poly.IsHolomorphic (fk k l) ∧ (fk k l).totalDegree ≤ d_f)
    (hf₀ : ∀ l : Fin s, Poly.IsHolomorphic (f₀ l) ∧ (f₀ l).totalDegree ≤ d_f)
    (hcoeff_lim : ∀ (l : Fin s) (α β : Fin n → ℕ),
      Filter.Tendsto (fun k => Poly.zcoeff (fk k l) α β) Filter.atTop (𝓝 (Poly.zcoeff (f₀ l) α β)))
    (hfk_vanish : ∀ (k : ℕ) (l : Fin s), Poly.toFn (fk k l) (w k) = 0)
    (hfk_jet : ∀ (k : ℕ) (l : Fin s) (j : ℕ), 1 ≤ j → j ≤ N →
      ‖iteratedDeriv j (fun t => Poly.toFn (fk k l) (Γ k t)) 0‖ ≤
        C_f * (ρ k) ^ ((N : ℝ) - (j : ℝ) + θ')) :
    let I₀ : Ideal (HoloGerm n) :=
      Ideal.span {g : HoloGerm n |
        ∃ l : Fin s, (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(Poly.toFn (f₀ l))}
    ((N + 1 : ℕ) : ℕ∞) ≤ idealMult I₀ := by
  intro I₀
  have _ := hN
  -- Step 1: Power-series / Taylor composition along Γ_k expresses curve jets at 0 via R_k and X_{w_k}(f).
  have step1 : ∀ (k : ℕ) (f : Cn n → ℂ) (U : Set (Cn n)),
      IsOpen U → w k ∈ U → DifferentiableOn ℂ f U →
      ∀ r : Fin N,
        iteratedDeriv (r.val + 1) (fun t => f (Γ k t)) 0 / ((r.val + 1).factorial : ℂ) =
          matrixToCLM (curveJetMatrix y N (Γ k) (w k)) (jetVec y N (w k) f) r := by
    intro k f U hU hwU hf r
    let j : ℕ := r.val + 1
    have hj_pos : 0 < j := Nat.succ_pos r.val
    have _hj_le : j ≤ N := r.isLt
    let R₀ : ℝ := c_S * ρ k
    have hR₀ : 0 < R₀ := mul_pos hc_S (hρ_pos k)
    let γ_y : ℂ → Cn n := fun t => y (Γ k t - w k)
    have hγ_y_diff : DifferentiableOn ℂ γ_y (Metric.ball (0 : ℂ) R₀) :=
      y.toContinuousLinearMap.differentiable.comp_differentiableOn
        ((hΓ_holo k).sub (differentiableOn_const (w k)))
    have hγ_y0 : γ_y 0 = 0 := by simp [γ_y, hΓ_zero k]
    let A_γ : ℝ := ‖y.toContinuousLinearMap‖ * (max C_Γ 0 * ρ k)
    have hA_γ_nn : 0 ≤ A_γ :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (le_max_right _ _) (hρ_pos k).le)
    have hγ_y_bound : ∀ t ∈ Metric.ball (0 : ℂ) R₀, ‖γ_y t‖ ≤ A_γ := by
      intro t ht
      calc
        ‖γ_y t‖ ≤ ‖y.toContinuousLinearMap‖ * ‖Γ k t - w k‖ :=
          y.toContinuousLinearMap.le_opNorm (Γ k t - w k)
        _ ≤ ‖y.toContinuousLinearMap‖ * (C_Γ * ρ k) :=
          mul_le_mul_of_nonneg_left (hΓ_bound k t ht) (norm_nonneg _)
        _ ≤ A_γ :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ_pos k).le) (norm_nonneg _)
    let L_γ : ℝ := 2 * A_γ / R₀
    have hL_γ_nn : 0 ≤ L_γ := div_nonneg (mul_nonneg zero_le_two hA_γ_nn) hR₀.le
    have hlip := disc_curve_lipschitz hR₀ hA_γ_nn hγ_y_diff hγ_y0 hγ_y_bound
    let f_y : Cn n → ℂ := f ∘ y.symm
    let U_y : Set (Cn n) := y.symm ⁻¹' U
    let w_y : Cn n := y (w k)
    have hU_y : IsOpen U_y := hU.preimage y.symm.continuous
    have hw_y : w_y ∈ U_y := by
      change y.symm (y (w k)) ∈ U
      simpa using hwU
    have hf_y : DifferentiableOn ℂ f_y U_y :=
      hf.comp y.symm.differentiable.differentiableOn (fun _ hv => hv)
    have hf_y_cd : ContDiffOn ℝ ∞ f_y U_y := hf_y.contDiffOn_real hU_y le_rfl
    obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_y w_y hw_y
    have hK_sub : Metric.closedBall w_y (δ / 2) ⊆ U_y :=
      (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball_U
    obtain ⟨M_T, hM_T_nn, hM_T⟩ :=
      exists_maxWirtNorm_bound_on_closedBall hU_y hf_y_cd (half_pos hδ_pos) hK_sub (N + 1)
    let r₁ : ℝ := min (R₀ / 2) ((δ / 2) / (L_γ + 1))
    have hr₁ : 0 < r₁ :=
      lt_min (half_pos hR₀) (div_pos (half_pos hδ_pos) (by linarith))
    have hγ_le_δ : ∀ t ∈ Metric.ball (0 : ℂ) r₁, ‖γ_y t‖ ≤ δ / 2 := by
      intro t ht
      have ht_lt : ‖t‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have ht_R0 : t ∈ Metric.ball (0 : ℂ) (R₀ / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact ht_lt.trans_le (min_le_left _ _)
      have hr₁_le : r₁ ≤ (δ / 2) / (L_γ + 1) := min_le_right _ _
      have hL1_pos : 0 < L_γ + 1 := by linarith
      calc
        ‖γ_y t‖ ≤ L_γ * ‖t‖ := hlip t ht_R0
        _ ≤ (L_γ + 1) * r₁ := by nlinarith [norm_nonneg t]
        _ ≤ (L_γ + 1) * ((δ / 2) / (L_γ + 1)) :=
            mul_le_mul_of_nonneg_left hr₁_le hL1_pos.le
        _ = δ / 2 := mul_div_cancel₀ (δ / 2) hL1_pos.ne'
    let P_fn : ℂ → ℂ := fun t => Poly.toFn (wirtTaylorPoly N f_y w_y) (γ_y t)
    let rem_fn : ℂ → ℂ := fun t => f_y (w_y + γ_y t) - P_fn t
    have hfg_split : (fun t : ℂ => f (Γ k t)) = fun t => P_fn t + rem_fn t := by
      funext t
      have hwγ : w_y + γ_y t = y (Γ k t) := by
        dsimp [w_y, γ_y]
        rw [← map_add y, add_comm (w k), sub_add_cancel]
      dsimp [P_fn, rem_fn, f_y]
      rw [hwγ, y.symm_apply_apply]
      ring
    have hT_holo : Poly.IsHolomorphic (wirtTaylorPoly N f_y w_y) :=
      isHolomorphic_wirtTaylorPoly hU_y hf_y N hw_y
    have hT_deg : (wirtTaylorPoly N f_y w_y).totalDegree ≤ N :=
      totalDegree_wirtTaylorPoly_le N f_y w_y
    have hP_diff_R0 : DifferentiableOn ℂ P_fn (Metric.ball (0 : ℂ) R₀) :=
      (differentiable_toFn_of_isHolomorphic hT_holo hT_deg).comp_differentiableOn hγ_y_diff
    have hr₁_sub_R0 : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) R₀ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hR₀.le))
    have hP_diff : DifferentiableOn ℂ P_fn (Metric.ball (0 : ℂ) r₁) :=
      hP_diff_R0.mono hr₁_sub_R0
    have hfy_comp_diff : DifferentiableOn ℂ (fun t => f_y (w_y + γ_y t))
        (Metric.ball (0 : ℂ) r₁) := by
      refine hf_y.comp ((differentiableOn_const w_y).add (hγ_y_diff.mono hr₁_sub_R0)) fun t ht => ?_
      have hw_mem : w_y + γ_y t ∈ Metric.closedBall w_y (δ / 2) := by
        rw [Metric.mem_closedBall, dist_self_add_left]
        exact hγ_le_δ t ht
      exact hK_sub hw_mem
    have hrem_diff : DifferentiableOn ℂ rem_fn (Metric.ball (0 : ℂ) r₁) :=
      hfy_comp_diff.sub hP_diff
    have hrem_bound : ∀ t ∈ Metric.ball (0 : ℂ) r₁,
        ‖rem_fn t‖ ≤ (wirtTaylorConst n N * M_T * L_γ ^ (N + 1)) * ‖t - 0‖ ^ (N + 1) := by
      intro t ht
      have hw_mem : w_y + γ_y t ∈ Metric.closedBall w_y (δ / 2) := by
        rw [Metric.mem_closedBall, dist_self_add_left]
        exact hγ_le_δ t ht
      have hseg_K : segment ℝ w_y (w_y + γ_y t) ⊆ Metric.closedBall w_y (δ / 2) :=
        (convex_closedBall w_y (δ / 2)).segment_subset
          (Metric.mem_closedBall_self (half_pos hδ_pos).le) hw_mem
      have hseg_U : segment ℝ w_y (w_y + γ_y t) ⊆ U_y := hseg_K.trans hK_sub
      have htay := wirt_taylor_norm_bound_at (N := N) hU_y (hf_y_cd.of_le (by simp)) hseg_U
      simp only [add_sub_cancel_left] at htay
      have hsSup_le :
          sSup ((fun u => maxWirtNorm (N + 1) f_y u) '' segment ℝ w_y (w_y + γ_y t)) ≤ M_T := by
        refine csSup_le ⟨maxWirtNorm (N + 1) f_y w_y, w_y, left_mem_segment ℝ _ _, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        exact hM_T u (hseg_K hu)
      have hwt_nn : 0 ≤ wirtTaylorConst n N := by
        unfold wirtTaylorConst
        positivity
      have ht_R0 : t ∈ Metric.ball (0 : ℂ) (R₀ / 2) :=
        Metric.ball_subset_ball (min_le_left _ _) ht
      have hpow_le : ‖γ_y t‖ ^ (N + 1) ≤ (L_γ * ‖t‖) ^ (N + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (hlip t ht_R0) (N + 1)
      calc
        ‖rem_fn t‖
          ≤ wirtTaylorConst n N * ‖γ_y t‖ ^ (N + 1) *
              sSup ((fun u => maxWirtNorm (N + 1) f_y u) '' segment ℝ w_y (w_y + γ_y t)) := htay
        _ ≤ wirtTaylorConst n N * ‖γ_y t‖ ^ (N + 1) * M_T :=
            mul_le_mul_of_nonneg_left hsSup_le
              (mul_nonneg hwt_nn (pow_nonneg (norm_nonneg _) _))
        _ ≤ wirtTaylorConst n N * (L_γ * ‖t‖) ^ (N + 1) * M_T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hwt_nn) hM_T_nn
        _ = (wirtTaylorConst n N * M_T * L_γ ^ (N + 1)) * ‖t - 0‖ ^ (N + 1) := by
            rw [sub_zero, mul_pow]
            ring
    have hrem_jet0 : iteratedDeriv j rem_fn 0 = 0 :=
      iteratedDeriv_eq_zero_of_norm_le_pow hr₁ hrem_diff hrem_bound (by omega : j < N + 1)
    have hadd_jet : iteratedDeriv j (fun t => P_fn t + rem_fn t) 0 =
        iteratedDeriv j P_fn 0 + iteratedDeriv j rem_fn 0 := by
      have hs := iteratedDeriv_fun_sum (I := (Finset.univ : Finset (Fin 2)))
        (f := ![P_fn, rem_fn]) (n := j) (x := (0 : ℂ)) fun i _ => by
          fin_cases i
          · exact contDiffAt_of_differentiableOn_disc hr₁ hP_diff j
          · exact contDiffAt_of_differentiableOn_disc hr₁ hrem_diff j
      simpa [Fin.sum_univ_two] using hs
    have hP_eq : P_fn = fun t => f (w k) + ∑ c : Fin (jetDim n N),
        jetVec y N (w k) f c * ∏ m : Fin n, (γ_y t m) ^ ((jetMidxEquiv n N c).1 m) :=
      funext fun t => toFn_wirtTaylorPoly_holo_split y hU hwU hf (γ_y t)
    have hterm_cd : ∀ c : Fin (jetDim n N),
        ContDiffAt ℂ j
          (fun t : ℂ =>
            jetVec y N (w k) f c * ∏ m : Fin n, (γ_y t m) ^ ((jetMidxEquiv n N c).1 m)) 0 := by
      intro c
      refine contDiffAt_of_differentiableOn_disc hR₀ ?_ j
      have hdiff_c : Differentiable ℂ (fun u : Cn n =>
          jetVec y N (w k) f c *
            yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) (jetMidxEquiv n N c).1 u) :=
        (differentiable_yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) _).const_mul _
      exact hdiff_c.comp_differentiableOn hγ_y_diff
    change iteratedDeriv j (fun t => f (Γ k t)) 0 / (j.factorial : ℂ) = _
    rw [hfg_split, hadd_jet, hrem_jet0, add_zero, hP_eq,
      iteratedDeriv_const_add hj_pos (f (w k)),
      iteratedDeriv_fun_sum (fun c _ => hterm_cd c),
      Finset.sum_div, matrixToCLM_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [iteratedDeriv_const_mul_field]
    simp only [curveJetMatrix, Matrix.of_apply, γ_y, j, div_eq_mul_inv]
    ring
  -- Step 2: For β = i e₁ (1 ≤ i ≤ N), R_{k; j, i e₁} = δ_{ij}, so R_k has an N × N identity block.
  have step2 : N ≤ jetDim n N ∧
      ∃ j₀ : Fin N → Fin (jetDim n N),
        ∀ k : ℕ, (curveJetMatrix y N (Γ k) (w k)).submatrix id j₀ = 1 := by
    have hcard : N ≤ jetDim n N := by
      have hc := Fintype.card_le_of_injective (e1ColIdx (N := N) hn) (e1ColIdx_injective hn)
      simpa using hc
    refine ⟨hcard, e1ColIdx hn, fun k => ?_⟩
    ext r i
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, curveJetMatrix, Matrix.of_apply,
      e1ColIdx, Equiv.apply_symm_apply]
    have hev : (fun t : ℂ => ∏ m : Fin n, (y (Γ k t - w k) m) ^ (e1Midx hn (i.val + 1) m)) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => t ^ (i.val + 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (mul_pos hc_S (hρ_pos k))] with t ht
      rw [Finset.prod_eq_single ⟨0, hn⟩]
      · simp only [e1Midx, Pi.single_eq_same, hΓ_y1 k t ht]
      · intro m _ hm
        simp [e1Midx, Pi.single_eq_of_ne hm]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hev.iteratedDeriv_eq (r.val + 1), iteratedDeriv_fun_pow_zero]
    by_cases hri : r = i
    · subst hri
      have hne : (((r.val + 1).factorial : ℂ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_pos (r.val + 1)).ne'
      simp [hne]
    · have hne : r.val ≠ i.val := fun h => hri (Fin.ext h)
      simp [hri, hne]
  -- Step 3: Lemma 3.6 + compactness yield unit-disc-bounded GL(N) matrices A_k and a subsequence φ
  -- with B_{φ m} = A_{φ m} R_{φ m} → B₀ of rank N.
  have step3 : ∃ (A : ℕ → Matrix (Fin N) (Fin N) ℂ)
      (B₀ : Matrix (Fin N) (Fin (jetDim n N)) ℂ)
      (φ : ℕ → ℕ),
      (∀ k : ℕ, IsUnit (A k) ∧ ∀ i r : Fin N, ‖A k i r‖ ≤ 1) ∧
      StrictMono φ ∧
      (∀ i : Fin N, ∀ c : Fin (jetDim n N),
        Filter.Tendsto (fun m => (A (φ m) * curveJetMatrix y N (Γ (φ m)) (w (φ m))) i c)
          Filter.atTop (𝓝 (B₀ i c))) ∧
      Function.Surjective (matrixToCLM B₀) := by
    obtain ⟨hNM, j₀, hsub⟩ := step2
    let R_seq : ℕ → Matrix (Fin N) (Fin (jetDim n N)) ℂ :=
      fun k => curveJetMatrix y N (Γ k) (w k)
    have hlem : ∀ k : ℕ, ∃ (A : Matrix (Fin N) (Fin N) ℂ)
        (σ : Equiv.Perm (Fin (jetDim n N)))
        (C' : Matrix (Fin N) (Fin (jetDim n N - N)) ℂ),
        let P : Matrix (Fin (jetDim n N)) (Fin (jetDim n N)) ℂ :=
          Matrix.of fun r l => if r = σ l then 1 else 0
        IsUnit A ∧
        (∀ i r : Fin N, ‖A i r‖ ≤ 1) ∧
        (∀ i r : Fin N, (A * R_seq k * P) i (Fin.castLE hNM r) = if i = r then 1 else 0) ∧
        (∀ (i : Fin N) (l : Fin (jetDim n N - N)),
          (A * R_seq k * P) i ⟨N + l.val, by omega⟩ = C' i l) ∧
        (∀ (i : Fin N) (l : Fin (jetDim n N - N)), ‖C' i l‖ ≤ 1) :=
      fun k => lem36_of_identity_block hNM (R_seq k) (hsub k)
    let A : ℕ → Matrix (Fin N) (Fin N) ℂ := fun k => Classical.choose (hlem k)
    let σ : ℕ → Equiv.Perm (Fin (jetDim n N)) :=
      fun k => Classical.choose (Classical.choose_spec (hlem k))
    let C' : ℕ → Matrix (Fin N) (Fin (jetDim n N - N)) ℂ :=
      fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hlem k)))
    have hspec : ∀ k : ℕ,
        let P : Matrix (Fin (jetDim n N)) (Fin (jetDim n N)) ℂ :=
          Matrix.of fun r l => if r = σ k l then 1 else 0
        IsUnit (A k) ∧
        (∀ i r : Fin N, ‖A k i r‖ ≤ 1) ∧
        (∀ i r : Fin N, (A k * R_seq k * P) i (Fin.castLE hNM r) = if i = r then 1 else 0) ∧
        (∀ (i : Fin N) (l : Fin (jetDim n N - N)),
          (A k * R_seq k * P) i ⟨N + l.val, by omega⟩ = C' k i l) ∧
        (∀ (i : Fin N) (l : Fin (jetDim n N - N)), ‖C' k i l‖ ≤ 1) :=
      fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlem k)))
    obtain ⟨σ₀, hσ₀_tc⟩ := Finite.exists_infinite_fiber σ
    have hσ₀_inf : (σ ⁻¹' {σ₀}).Infinite := Set.infinite_coe_iff.mp hσ₀_tc
    let φ₁ : ℕ → ℕ := subseqOfInfinite hσ₀_inf
    have hφ₁_mono : StrictMono φ₁ := strictMono_subseqOfInfinite hσ₀_inf
    have hφ₁_eq : ∀ m : ℕ, σ (φ₁ m) = σ₀ := fun m => subseqOfInfinite_mem hσ₀_inf m
    let cSeq : ℕ → Fin N → Fin (jetDim n N - N) → ℂ := fun m i l => C' (φ₁ m) i l
    let K_box : Set (Fin N → Fin (jetDim n N - N) → ℂ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
    have hK_comp : IsCompact K_box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
    have hc_mem : ∀ m : ℕ, cSeq m ∈ K_box := by
      intro m i _ l _
      simp only [cSeq, Metric.mem_closedBall, dist_zero_right]
      exact (hspec (φ₁ m)).2.2.2.2 i l
    obtain ⟨c_inf, _, φ₂, hφ₂_mono, hc_lim⟩ := hK_comp.tendsto_subseq hc_mem
    have hc_entry : ∀ (i : Fin N) (l : Fin (jetDim n N - N)),
        Filter.Tendsto (fun m => C' (φ₁ (φ₂ m)) i l) Filter.atTop (𝓝 (c_inf i l)) :=
      fun i l => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc_lim i) l
    let φ : ℕ → ℕ := φ₁ ∘ φ₂
    have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
    let P₀ : Matrix (Fin (jetDim n N)) (Fin (jetDim n N)) ℂ :=
      Matrix.of fun r l => if r = σ₀ l then 1 else 0
    let P_inv : Matrix (Fin (jetDim n N)) (Fin (jetDim n N)) ℂ :=
      Matrix.of fun l q => if σ₀ l = q then 1 else 0
    have hP_right : P₀ * P_inv = 1 := by
      ext r q
      simp only [P₀, P_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ₀.symm r)]
      · simp
      · intro l _ hl
        have hne : r ≠ σ₀ l := fun h => hl (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hP_left : P_inv * P₀ = 1 := by
      ext l q
      simp only [P₀, P_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ₀ l)]
      · simp [σ₀.injective.eq_iff]
      · intro r _ hr
        have hne : σ₀ l ≠ r := hr.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    let M_blk : (Fin N → Fin (jetDim n N - N) → ℂ) → Matrix (Fin N) (Fin (jetDim n N)) ℂ :=
      fun c => Matrix.of fun i l =>
        if hl : l.val < N then (if i.val = l.val then 1 else 0)
        else c i ⟨l.val - N, by omega⟩
    have hARP_eq : ∀ m : ℕ,
        A (φ m) * R_seq (φ m) * P₀ = M_blk (fun i l => C' (φ m) i l) := by
      intro m
      have hP_eq : (Matrix.of fun r l => if r = σ (φ m) l then (1 : ℂ) else 0) = P₀ := by
        simp [P₀, φ, hφ₁_eq (φ₂ m)]
      ext i l
      simp only [M_blk, Matrix.of_apply]
      by_cases hl : l.val < N
      · simp only [hl, ↓reduceDIte]
        have hl_eq : l = Fin.castLE hNM ⟨l.val, hl⟩ := Fin.ext rfl
        rw [hl_eq, ← hP_eq, (hspec (φ m)).2.2.1 i ⟨l.val, hl⟩]
        simp [Fin.ext_iff]
      · simp only [hl, ↓reduceDIte]
        have hl_eq : l = ⟨N + (l.val - N), by omega⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [hl_eq, ← hP_eq]
        exact (hspec (φ m)).2.2.2.1 i ⟨l.val - N, by omega⟩
    have hAR_eq : ∀ m : ℕ,
        A (φ m) * R_seq (φ m) = M_blk (fun i l => C' (φ m) i l) * P_inv := by
      intro m
      calc
        A (φ m) * R_seq (φ m)
          = A (φ m) * R_seq (φ m) * (P₀ * P_inv) := by rw [hP_right, Matrix.mul_one]
        _ = (A (φ m) * R_seq (φ m) * P₀) * P_inv := (Matrix.mul_assoc _ _ _).symm
        _ = M_blk (fun i l => C' (φ m) i l) * P_inv := by rw [hARP_eq m]
    let B₀ : Matrix (Fin N) (Fin (jetDim n N)) ℂ := M_blk c_inf * P_inv
    refine ⟨A, B₀, φ, fun k => ⟨(hspec k).1, (hspec k).2.1⟩, hφ_mono, ?_, ?_⟩
    · intro i c
      have hM_lim : ∀ l : Fin (jetDim n N),
          Filter.Tendsto (fun m => M_blk (fun i' l' => C' (φ m) i' l') i l * P_inv l c)
            Filter.atTop (𝓝 (M_blk c_inf i l * P_inv l c)) := by
        intro l
        refine Filter.Tendsto.mul_const (P_inv l c) ?_
        simp only [M_blk, Matrix.of_apply]
        by_cases hl : l.val < N
        · simp only [hl, ↓reduceDIte]
          exact tendsto_const_nhds
        · simp only [hl, ↓reduceDIte]
          exact hc_entry i ⟨l.val - N, by omega⟩
      have hsum_lim := tendsto_finsetSum (Finset.univ : Finset (Fin (jetDim n N)))
        fun l _ => hM_lim l
      refine hsum_lim.congr' ?_
      filter_upwards with m
      change (∑ l : Fin (jetDim n N), _) = (A (φ m) * R_seq (φ m)) i c
      rw [hAR_eq m, Matrix.mul_apply]
    · intro v
      let w₀ : Cn (jetDim n N) :=
        Cn.mk fun l => if hl : l.val < N then v ⟨l.val, hl⟩ else 0
      refine ⟨matrixToCLM P₀ w₀, ?_⟩
      have hBP : B₀ * P₀ = M_blk c_inf := by
        dsimp [B₀]
        rw [Matrix.mul_assoc, hP_left, Matrix.mul_one]
      have hcomp : matrixToCLM B₀ (matrixToCLM P₀ w₀) = matrixToCLM (M_blk c_inf) w₀ := by
        have hmul := congrArg (fun L : Cn (jetDim n N) →L[ℂ] Cn N => L w₀)
          (matrixToCLM_mul' B₀ P₀)
        rw [hBP] at hmul
        exact hmul.symm
      rw [hcomp]
      apply Cn.ext
      intro i
      rw [matrixToCLM_apply, Finset.sum_eq_single (Fin.castLE hNM i)]
      · simp [M_blk, w₀, i.isLt]
      · intro l _ hli
        simp only [M_blk, Matrix.of_apply, w₀]
        split_ifs with hl hval
        · exfalso
          exact hli (Fin.ext hval.symm)
        · simp
        · simp
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
  obtain ⟨A, B₀, φ, hA_bound, hφ_mono, hB_lim, hB₀_surj⟩ := step3
  -- Step 4: Leibniz' rule + 1D Cauchy estimates on Δ_{c_S ρ_k} bound curve jets of y^γ f_{k,l} (|γ| ≤ N).
  have step4 : ∀ γ : Fin n → ℕ, midxAbs γ ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (l : Fin s),
        yMonomial y γ (w k) * Poly.toFn (fk k l) (w k) = 0 ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ N →
          ‖iteratedDeriv j (fun t => yMonomial y γ (Γ k t) * Poly.toFn (fk k l) (Γ k t)) 0‖ ≤
            C * (ρ k) ^ θ' := by
    intro γ _hγ
    obtain ⟨M_ρ, hM_ρ1, hM_ρ⟩ := exists_one_le_norm_le_of_tendsto_zero hρ_lim
    obtain ⟨M_w, hM_w1, hM_w⟩ := exists_one_le_norm_le_of_tendsto_zero hw_lim
    let C_Γ' : ℝ := max C_Γ 0
    let C_f' : ℝ := max C_f 0
    have hC_Γ'_nn : 0 ≤ C_Γ' := le_max_right _ _
    have hC_f'_nn : 0 ≤ C_f' := le_max_right _ _
    let R_y : ℝ := ‖y.toContinuousLinearMap‖ * (C_Γ' * M_ρ + M_w)
    have hR_y_nn : 0 ≤ R_y := by
      dsimp [R_y]
      have h1 : 0 ≤ C_Γ' * M_ρ + M_w := by
        nlinarith [norm_nonneg (y.toContinuousLinearMap)]
      exact mul_nonneg (norm_nonneg _) h1
    let C_a : ℝ := R_y ^ midxAbs γ
    have hC_a_nn : 0 ≤ C_a := pow_nonneg hR_y_nn _
    have ha_bound : ∀ (k : ℕ), ∀ t ∈ disc (c_S * ρ k), ‖yMonomial y γ (Γ k t)‖ ≤ C_a := by
      intro k t ht
      refine norm_yMonomial_le y γ hR_y_nn fun m => ?_
      have hρk_le : ρ k ≤ M_ρ := (le_abs_self (ρ k)).trans (by simpa using hM_ρ k)
      have hΓ_norm : ‖Γ k t‖ ≤ C_Γ' * M_ρ + M_w := by
        have h1 : ‖Γ k t‖ ≤ ‖Γ k t - w k‖ + ‖w k‖ := by
          calc
            ‖Γ k t‖ = ‖(Γ k t - w k) + w k‖ := by rw [sub_add_cancel]
            _ ≤ ‖Γ k t - w k‖ + ‖w k‖ := norm_add_le _ _
        have h2 := hΓ_bound k t ht
        have h3 := hM_w k
        have h4 : C_Γ * ρ k ≤ C_Γ' * ρ k :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ_pos k).le
        have h5 : C_Γ' * ρ k ≤ C_Γ' * M_ρ :=
          mul_le_mul_of_nonneg_left hρk_le hC_Γ'_nn
        linarith
      calc
        ‖y (Γ k t) m‖ ≤ ‖y (Γ k t)‖ := PiLp.norm_apply_le (y (Γ k t)) m
        _ ≤ ‖y.toContinuousLinearMap‖ * ‖Γ k t‖ := y.toContinuousLinearMap.le_opNorm (Γ k t)
        _ ≤ R_y := mul_le_mul_of_nonneg_left hΓ_norm (norm_nonneg _)
    let C_j : ℕ → ℝ := fun j =>
      ∑ i ∈ Finset.range j,
        (j.choose i : ℝ) * ((i.factorial : ℝ) * C_a * c_S ^ (-(i : ℝ))) * C_f'
    have hC_j_nn : ∀ j : ℕ, 0 ≤ C_j j := fun j => by
      refine Finset.sum_nonneg fun i _ => ?_
      have hcS_rpow : 0 ≤ c_S ^ (-(i : ℝ)) := Real.rpow_nonneg hc_S.le _
      positivity
    let C_tot : ℝ := (∑ j ∈ Finset.range (N + 1), C_j j) * M_ρ ^ N
    have hC_tot_nn : 0 ≤ C_tot :=
      mul_nonneg (Finset.sum_nonneg fun j _ => hC_j_nn j) (pow_nonneg (by linarith) N)
    refine ⟨C_tot, hC_tot_nn, fun k l => ⟨by rw [hfk_vanish k l, mul_zero], fun j hj1 hjN => ?_⟩⟩
    let φ_fn : ℂ → ℂ := fun t => yMonomial y γ (Γ k t)
    let ψ_fn : ℂ → ℂ := fun t => Poly.toFn (fk k l) (Γ k t)
    have hφ_diff : DifferentiableOn ℂ φ_fn (disc (c_S * ρ k)) :=
      (differentiable_yMonomial y γ).comp_differentiableOn (hΓ_holo k)
    have hψ_diff : DifferentiableOn ℂ ψ_fn (disc (c_S * ρ k)) :=
      (differentiable_toFn_of_isHolomorphic (hfk k l).1 (hfk k l).2).comp_differentiableOn
        (hΓ_holo k)
    have hcρ_pos : 0 < c_S * ρ k := mul_pos hc_S (hρ_pos k)
    have hφ_cd : ContDiffAt ℂ j φ_fn 0 := contDiffAt_of_differentiableOn_disc hcρ_pos hφ_diff j
    have hψ_cd : ContDiffAt ℂ j ψ_fn 0 := contDiffAt_of_differentiableOn_disc hcρ_pos hψ_diff j
    have hleib := iteratedDeriv_fun_mul (x := (0 : ℂ)) hφ_cd hψ_cd
    change ‖iteratedDeriv j (fun t => φ_fn t * ψ_fn t) 0‖ ≤ C_tot * (ρ k) ^ θ'
    rw [hleib, Finset.sum_range_succ]
    have hlast : (j.choose j : ℂ) * iteratedDeriv j φ_fn 0 * iteratedDeriv (j - j) ψ_fn 0 = 0 := by
      simp [ψ_fn, hΓ_zero k, hfk_vanish k l]
    rw [hlast, add_zero]
    have hsum_le : ‖∑ i ∈ Finset.range j,
          (j.choose i : ℂ) * iteratedDeriv i φ_fn 0 * iteratedDeriv (j - i) ψ_fn 0‖ ≤
        C_j j * (ρ k) ^ ((N : ℝ) - (j : ℝ) + θ') := by
      calc
        ‖∑ i ∈ Finset.range j,
            (j.choose i : ℂ) * iteratedDeriv i φ_fn 0 * iteratedDeriv (j - i) ψ_fn 0‖
          ≤ ∑ i ∈ Finset.range j,
              ‖(j.choose i : ℂ) * iteratedDeriv i φ_fn 0 * iteratedDeriv (j - i) ψ_fn 0‖ :=
            norm_sum_le _ _
        _ = ∑ i ∈ Finset.range j,
              (j.choose i : ℝ) * ‖iteratedDeriv i φ_fn 0‖ * ‖iteratedDeriv (j - i) ψ_fn 0‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_natCast]
        _ ≤ ∑ i ∈ Finset.range j,
              ((j.choose i : ℝ) * ((i.factorial : ℝ) * C_a * c_S ^ (-(i : ℝ))) * C_f') *
                (ρ k) ^ ((N : ℝ) - (j : ℝ) + θ') := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_lt : i < j := Finset.mem_range.mp hi
            have hcauchy := Catlin.Cited.cauchyEstimates_curve_scale_rpow hc_S (hρ_pos k)
              hφ_diff (ha_bound k) i
            have hjet_i : ‖iteratedDeriv (j - i) ψ_fn 0‖ ≤
                C_f' * (ρ k) ^ ((N : ℝ) - ((j - i : ℕ) : ℝ) + θ') := by
              have h1 := hfk_jet k l (j - i) (by omega) (by omega)
              exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (hρ_pos k).le _))
            have hexp : (ρ k) ^ (-(i : ℝ)) * (ρ k) ^ ((N : ℝ) - ((j - i : ℕ) : ℝ) + θ') =
                (ρ k) ^ ((N : ℝ) - (j : ℝ) + θ') := by
              rw [← Real.rpow_add (hρ_pos k), Nat.cast_sub hi_lt.le]
              congr 1
              ring
            have hchoose_nn : (0 : ℝ) ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
            have hca_nn : 0 ≤ ((i.factorial : ℝ) * C_a * c_S ^ (-(i : ℝ))) * (ρ k) ^ (-(i : ℝ)) :=
              mul_nonneg (by have := Real.rpow_nonneg hc_S.le (-(i : ℝ)); positivity)
                (Real.rpow_nonneg (hρ_pos k).le _)
            calc
              (j.choose i : ℝ) * ‖iteratedDeriv i φ_fn 0‖ * ‖iteratedDeriv (j - i) ψ_fn 0‖
                ≤ (j.choose i : ℝ) *
                    (((i.factorial : ℝ) * C_a * c_S ^ (-(i : ℝ))) * (ρ k) ^ (-(i : ℝ))) *
                    (C_f' * (ρ k) ^ ((N : ℝ) - ((j - i : ℕ) : ℝ) + θ')) := by
                  have hm1 := mul_le_mul_of_nonneg_left hcauchy hchoose_nn
                  exact mul_le_mul hm1 hjet_i (norm_nonneg _) (mul_nonneg hchoose_nn hca_nn)
              _ = ((j.choose i : ℝ) * ((i.factorial : ℝ) * C_a * c_S ^ (-(i : ℝ))) * C_f') *
                    ((ρ k) ^ (-(i : ℝ)) * (ρ k) ^ ((N : ℝ) - ((j - i : ℕ) : ℝ) + θ')) := by
                  ring
              _ = ((j.choose i : ℝ) * ((i.factorial : ℝ) * C_a * c_S ^ (-(i : ℝ))) * C_f') *
                    (ρ k) ^ ((N : ℝ) - (j : ℝ) + θ') := by
                  rw [hexp]
        _ = C_j j * (ρ k) ^ ((N : ℝ) - (j : ℝ) + θ') := by
            rw [← Finset.sum_mul]
    have hρk_le : ρ k ≤ M_ρ := (le_abs_self (ρ k)).trans (by simpa using hM_ρ k)
    have hrpow_le : (ρ k) ^ ((N : ℝ) - (j : ℝ) + θ') ≤ M_ρ ^ N * (ρ k) ^ θ' := by
      have hsub_eq : (N : ℝ) - (j : ℝ) + θ' = ((N - j : ℕ) : ℝ) + θ' := by
        rw [Nat.cast_sub hjN]
      rw [hsub_eq, Real.rpow_add (hρ_pos k), Real.rpow_natCast]
      have hpow1 : (ρ k) ^ (N - j) ≤ M_ρ ^ (N - j) :=
        pow_le_pow_left₀ (hρ_pos k).le hρk_le (N - j)
      have hpow2 : M_ρ ^ (N - j) ≤ M_ρ ^ N :=
        pow_le_pow_right₀ hM_ρ1 (by omega)
      exact mul_le_mul_of_nonneg_right (hpow1.trans hpow2) (Real.rpow_nonneg (hρ_pos k).le _)
    have hCj_le : C_j j ≤ ∑ m ∈ Finset.range (N + 1), C_j m :=
      Finset.single_le_sum (fun m _ => hC_j_nn m) (Finset.mem_range.mpr (by omega))
    calc
      ‖∑ i ∈ Finset.range j,
          (j.choose i : ℂ) * iteratedDeriv i φ_fn 0 * iteratedDeriv (j - i) ψ_fn 0‖
        ≤ C_j j * (ρ k) ^ ((N : ℝ) - (j : ℝ) + θ') := hsum_le
      _ ≤ (∑ m ∈ Finset.range (N + 1), C_j m) * (M_ρ ^ N * (ρ k) ^ θ') :=
          mul_le_mul hCj_le hrpow_le (Real.rpow_nonneg (hρ_pos k).le _)
            (Finset.sum_nonneg fun m _ => hC_j_nn m)
      _ = C_tot * (ρ k) ^ θ' := by dsimp [C_tot]; ring
  -- Step 5: Passing to the limit along φ gives B₀ X₀(y^γ f_{0,l}) = 0 for all |γ| ≤ N and l : Fin s.
  have step5 : ∀ γ : Fin n → ℕ, midxAbs γ ≤ N → ∀ l : Fin s,
      matrixToCLM B₀ (jetVec y N 0 (fun z => yMonomial y γ z * Poly.toFn (f₀ l) z)) = 0 := by
    intro γ hγ l
    obtain ⟨C_4, hC_4_nn, hstep4⟩ := step4 γ hγ
    let F_seq : ℕ → Cn n → ℂ := fun k z => yMonomial y γ z * Poly.toFn (fk k l) z
    let F_lim : Cn n → ℂ := fun z => yMonomial y γ z * Poly.toFn (f₀ l) z
    let R_seq : ℕ → Matrix (Fin N) (Fin (jetDim n N)) ℂ :=
      fun k => curveJetMatrix y N (Γ k) (w k)
    have hR_jet_le : ∀ (k : ℕ) (r : Fin N),
        ‖matrixToCLM (R_seq k) (jetVec y N (w k) (F_seq k)) r‖ ≤ C_4 * (ρ k) ^ θ' := by
      intro k r
      have hdiff_k : Differentiable ℂ (F_seq k) :=
        (differentiable_yMonomial y γ).mul
          (differentiable_toFn_of_isHolomorphic (hfk k l).1 (hfk k l).2)
      have hs1 := step1 k (F_seq k) Set.univ isOpen_univ (Set.mem_univ _) hdiff_k.differentiableOn r
      rw [← hs1, norm_div, Complex.norm_natCast]
      have hfac_ge : (1 : ℝ) ≤ ((r.val + 1).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (r.val + 1))
      calc
        ‖iteratedDeriv (r.val + 1) (fun t => F_seq k (Γ k t)) 0‖ / ((r.val + 1).factorial : ℝ)
          ≤ ‖iteratedDeriv (r.val + 1) (fun t => F_seq k (Γ k t)) 0‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hfac_ge
        _ = ‖iteratedDeriv (r.val + 1) (fun t => F_seq k (Γ k t)) 0‖ := div_one _
        _ ≤ C_4 * (ρ k) ^ θ' := (hstep4 k l).2 (r.val + 1) (by omega) (by omega)
    have hB_jet_le : ∀ (k : ℕ) (i : Fin N),
        ‖matrixToCLM (A k * R_seq k) (jetVec y N (w k) (F_seq k)) i‖ ≤
          (N : ℝ) * C_4 * (ρ k) ^ θ' := by
      intro k i
      rw [matrixToCLM_mul', ContinuousLinearMap.comp_apply, matrixToCLM_apply]
      calc
        ‖∑ r : Fin N, A k i r * matrixToCLM (R_seq k) (jetVec y N (w k) (F_seq k)) r‖
          ≤ ∑ r : Fin N, ‖A k i r * matrixToCLM (R_seq k) (jetVec y N (w k) (F_seq k)) r‖ :=
            norm_sum_le _ _
        _ = ∑ r : Fin N, ‖A k i r‖ * ‖matrixToCLM (R_seq k) (jetVec y N (w k) (F_seq k)) r‖ :=
            Finset.sum_congr rfl fun r _ => norm_mul _ _
        _ ≤ ∑ _r : Fin N, 1 * (C_4 * (ρ k) ^ θ') :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul ((hA_bound k).2 i r) (hR_jet_le k r) (norm_nonneg _) zero_le_one
        _ = (N : ℝ) * C_4 * (ρ k) ^ θ' := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hjet_lim : ∀ c : Fin (jetDim n N),
        Filter.Tendsto (fun k => jetVec y N (w k) (F_seq k) c)
          Filter.atTop (𝓝 (jetVec y N 0 F_lim c)) := by
      intro c
      set β : Fin n → ℕ := (jetMidxEquiv n N c).1
      let G : (Fin n → ℕ) → Cn n → ℂ := fun α u =>
        Poly.toFn (Poly.zmono γ 0) u *
          yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α (y.symm u)
      have hG_wirt_cont : ∀ α : Fin n → ℕ, Continuous (wirt β 0 (G α)) := by
        intro α
        have h1 : ContDiff ℝ ∞ (Poly.toFn (Poly.zmono γ 0)) := Poly.contDiff_toFn_real _
        have h2 : ContDiff ℝ ∞ (fun u : Cn n =>
            yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α (y.symm u)) := by
          have heq2 : (fun u : Cn n =>
              yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α (y.symm u)) =
              Poly.toFn (Poly.zmono α 0) ∘ y.symm := by
            funext u
            have h :=
              congrFun (yMonomial_comp_symm (ContinuousLinearEquiv.refl ℂ (Cn n)) α) (y.symm u)
            simpa [Function.comp_apply] using h
          rw [heq2]
          exact (Poly.contDiff_toFn_real _).comp
            (y.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
        exact contDiffOn_univ.mp (wirt_contDiffOn_top (h1.mul h2).contDiffOn isOpen_univ)
          |>.continuous
      have hyw_lim : Filter.Tendsto (fun k => y (w k)) Filter.atTop (𝓝 (y 0)) :=
        (y.continuous.tendsto 0).comp hw_lim
      have hsum_tend : Filter.Tendsto
          (fun k => ∑ α ∈ midxLe (Fin n) d_f,
            Poly.zcoeff (fk k l) α 0 * wirt β 0 (G α) (y (w k)))
          Filter.atTop
          (𝓝 (∑ α ∈ midxLe (Fin n) d_f,
            Poly.zcoeff (f₀ l) α 0 * wirt β 0 (G α) (y 0))) := by
        refine tendsto_finsetSum _ fun α _ => ?_
        exact (hcoeff_lim l α 0).mul (((hG_wirt_cont α).tendsto (y 0)).comp hyw_lim)
      have hdiv_tend := hsum_tend.div_const (midxFact β : ℂ)
      have h0_eq : (∑ α ∈ midxLe (Fin n) d_f,
            Poly.zcoeff (f₀ l) α 0 * wirt β 0 (G α) (y 0)) / (midxFact β : ℂ) =
          jetVec y N 0 F_lim c := by
        dsimp [jetVec, F_lim]
        rw [wirt_yMonomial_mul_holo_expand y γ β (hf₀ l).1 (hf₀ l).2 (y 0)]
      rw [h0_eq] at hdiv_tend
      refine hdiv_tend.congr' ?_
      filter_upwards with k
      dsimp [jetVec, F_seq]
      rw [wirt_yMonomial_mul_holo_expand y γ β (hfk k l).1 (hfk k l).2 (y (w k))]
    apply Cn.ext
    intro i
    simp only [PiLp.zero_apply]
    have hlim_zero : Filter.Tendsto
        (fun m => matrixToCLM (A (φ m) * R_seq (φ m))
          (jetVec y N (w (φ m)) (F_seq (φ m))) i)
        Filter.atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrpow_zero : Filter.Tendsto (fun m => (N : ℝ) * C_4 * (ρ (φ m)) ^ θ')
          Filter.atTop (𝓝 (0 : ℝ)) := by
        have hρ_sub : Filter.Tendsto (fun m => ρ (φ m)) Filter.atTop (𝓝 (0 : ℝ)) :=
          hρ_lim.comp hφ_mono.tendsto_atTop
        have hr1 := hρ_sub.rpow_const (Or.inr hθ'.le)
        rw [Real.zero_rpow hθ'.ne'] at hr1
        simpa using hr1.const_mul ((N : ℝ) * C_4)
      exact squeeze_zero (fun _ => norm_nonneg _) (fun m => hB_jet_le (φ m) i) hrpow_zero
    have hlim_B0 : Filter.Tendsto
        (fun m => matrixToCLM (A (φ m) * R_seq (φ m))
          (jetVec y N (w (φ m)) (F_seq (φ m))) i)
        Filter.atTop (𝓝 (matrixToCLM B₀ (jetVec y N 0 F_lim) i)) := by
      rw [matrixToCLM_apply]
      have hs := tendsto_finsetSum (Finset.univ : Finset (Fin (jetDim n N))) fun c _ =>
        (hB_lim i c).mul ((hjet_lim c).comp hφ_mono.tendsto_atTop)
      refine hs.congr' ?_
      filter_upwards with m
      rw [matrixToCLM_apply]
      rfl
    exact tendsto_nhds_unique hlim_B0 hlim_zero
  -- Step 6: On J := O_n / m^{N+1}, ev₀ and λ_i(g) := (B₀ X₀(g))_i vanish on m^{N+1} and are
  -- linearly independent (witnessed by dual germs g_wit with Λ_a(g_wit b) = δ_{ab}).
  let M_pow : Submodule ℂ (HoloGerm n) := ((maxIdeal n) ^ (N + 1)).restrictScalars ℂ
  have step6 :
      (∃ hker_m : ∀ a : Fin (N + 1), M_pow ≤ LinearMap.ker (jetFunctional y B₀ a),
        LinearIndependent ℂ (fun a : Fin (N + 1) =>
          Submodule.liftQ M_pow (jetFunctional y B₀ a) (hker_m a))) ∧
      (∃ g_wit : Fin (N + 1) → HoloGerm n,
        ∀ a b : Fin (N + 1), jetFunctional y B₀ a (g_wit b) = if a = b then 1 else 0) := by
    have hker_m : ∀ a : Fin (N + 1), M_pow ≤ LinearMap.ker (jetFunctional y B₀ a) := by
      intro a g hg
      rw [LinearMap.mem_ker]
      refine Fin.cases ?_ ?_ a
      · simp only [jetFunctional, Fin.cases_zero]
        change g.eval0 = 0
        rw [eval0_eq_repFn_zero']
        have h0 := wirt_repFn_eq_zero_of_mem_maxIdeal_pow y hg 0 (by simp [midxAbs])
        simpa [wirt_zero_zero] using h0
      · intro i
        simp only [jetFunctional, Fin.cases_succ, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe]
        have hj0 : jetVecGerm y N g = 0 := by
          apply Cn.ext
          intro c
          simp only [PiLp.zero_apply]
          change wirt (jetMidxEquiv n N c).1 0 (g.repFn ∘ y.symm) (y 0) /
            (midxFact (jetMidxEquiv n N c).1 : ℂ) = 0
          simp only [map_zero]
          have hle : midxAbs (jetMidxEquiv n N c).1 ≤ N :=
            mem_midxLe.mp (Finset.mem_filter.mp (jetMidxEquiv n N c).2).1
          rw [wirt_repFn_eq_zero_of_mem_maxIdeal_pow y hg _ (by omega), zero_div]
        rw [hj0, map_zero]
        rfl
    let u_wit : Fin N → Cn (jetDim n N) := fun r => Classical.choose (hB₀_surj (Cn.e r))
    have hu_wit : ∀ r : Fin N, matrixToCLM B₀ (u_wit r) = Cn.e r :=
      fun r => Classical.choose_spec (hB₀_surj (Cn.e r))
    let g_wit : Fin (N + 1) → HoloGerm n :=
      Fin.cases (1 : HoloGerm n) (fun r => witJetGerm y (u_wit r))
    have hg_wit : ∀ a b : Fin (N + 1),
        jetFunctional y B₀ a (g_wit b) = if a = b then 1 else 0 := by
      intro a b
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases ?_ ?_ b
        · simp [jetFunctional, g_wit]
        · intro r
          simp only [jetFunctional, Fin.cases_zero, g_wit, Fin.cases_succ]
          change (witJetGerm y (u_wit r)).eval0 = if (0 : Fin (N + 1)) = r.succ then 1 else 0
          have hne0 : (0 : Fin (N + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
          simp [eval0_witJetGerm, hne0]
      · intro i
        refine Fin.cases ?_ ?_ b
        · simp only [jetFunctional, Fin.cases_succ, g_wit, Fin.cases_zero, LinearMap.comp_apply,
            jetVecGerm_one, map_zero, Fin.succ_ne_zero, ↓reduceIte]
        · intro r
          simp only [jetFunctional, Fin.cases_succ, g_wit, LinearMap.comp_apply,
            ContinuousLinearMap.coe_coe, jetVecGerm_witJetGerm, hu_wit, Fin.succ_inj]
          change (Cn.e r : Cn N) i = if i = r then 1 else 0
          rw [Cn.e_apply, eq_comm]
    refine ⟨⟨hker_m, ?_⟩, ⟨g_wit, hg_wit⟩⟩
    let J_func : Fin (N + 1) → ((HoloGerm n ⧸ maxIdeal n ^ (N + 1)) →ₗ[ℂ] ℂ) :=
      fun a => Submodule.liftQ M_pow (jetFunctional y B₀ a) (hker_m a)
    change LinearIndependent ℂ J_func
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hsum_app : ∀ t : Finset (Fin (N + 1)),
        (∑ a ∈ t, c a • J_func a) (Submodule.Quotient.mk (p := M_pow) (g_wit b)) =
          ∑ a ∈ t, c a * jetFunctional y B₀ a (g_wit b) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (c a • J_func a) (Submodule.Quotient.mk (p := M_pow) (g_wit b)) +
          (∑ d ∈ t, c d • J_func d) (Submodule.Quotient.mk (p := M_pow) (g_wit b)) = _
        rw [ih]
        rfl
    have happ : ∑ a : Fin (N + 1), c a * jetFunctional y B₀ a (g_wit b) = 0 := by
      rw [← hsum_app Finset.univ, hc]
      rfl
    simp only [hg_wit] at happ
    rw [Finset.sum_eq_single b] at happ
    · simpa using happ
    · intro a _ hab
      simp [hab]
    · intro hnot
      exact absurd (Finset.mem_univ b) hnot
  -- Step 7: All N + 1 functionals vanish on I₀ (hence on the image of I₀ in O_n / m^{N+1}).
  have step7 : ∀ a : Fin (N + 1), ∀ g ∈ I₀, jetFunctional y B₀ a g = 0 := by
    have hf₀_zero : ∀ l : Fin s, Poly.toFn (f₀ l) 0 = 0 := by
      intro l
      have hsum_lim : Filter.Tendsto
          (fun k => ∑ α ∈ midxLe (Fin n) d_f,
            Poly.zcoeff (fk k l) α 0 *
              yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α (w k))
          Filter.atTop
          (𝓝 (∑ α ∈ midxLe (Fin n) d_f,
            Poly.zcoeff (f₀ l) α 0 *
              yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α 0)) := by
        refine tendsto_finsetSum _ fun α _ => ?_
        exact (hcoeff_lim l α 0).mul
          (((differentiable_yMonomial (ContinuousLinearEquiv.refl ℂ (Cn n)) α).continuous.tendsto
            0).comp hw_lim)
      have hlim_val : Filter.Tendsto (fun k => Poly.toFn (fk k l) (w k))
          Filter.atTop (𝓝 (Poly.toFn (f₀ l) 0)) := by
        rw [toFn_eq_sum_of_isHolomorphic (hf₀ l).1 (hf₀ l).2 0]
        refine hsum_lim.congr' ?_
        filter_upwards with k
        exact (toFn_eq_sum_of_isHolomorphic (hfk k l).1 (hfk k l).2 (w k)).symm
      have hlim_zero : Filter.Tendsto (fun k => Poly.toFn (fk k l) (w k))
          Filter.atTop (𝓝 (0 : ℂ)) := by
        have hfn0 : (fun k => Poly.toFn (fk k l) (w k)) = fun _ => 0 :=
          funext fun k => hfk_vanish k l
        rw [hfn0]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim_val hlim_zero
    let J_ker : Ideal (HoloGerm n) :=
      { carrier := {g : HoloGerm n | ∀ (b : HoloGerm n) (a : Fin (N + 1)),
          jetFunctional y B₀ a (b * g) = 0}
        zero_mem' := fun b a => by simp
        add_mem' := fun {g₁ g₂} hg₁ hg₂ b a => by
          rw [mul_add, map_add, hg₁ b a, hg₂ b a, add_zero]
        smul_mem' := fun c {g} hg b a => by
          change jetFunctional y B₀ a (b * (c * g)) = 0
          rw [← mul_assoc]
          exact hg (b * c) a }
    have hI₀_le : I₀ ≤ J_ker := by
      refine Ideal.span_le.mpr ?_
      rintro g ⟨l, hg_germ⟩ b a
      refine Fin.cases ?_ ?_ a
      · simp only [jetFunctional, Fin.cases_zero]
        change (HoloGerm.eval0AlgHom n) (b * g) = 0
        rw [map_mul]
        have hg0 : (HoloGerm.eval0AlgHom n) g = 0 := by
          change g.1.value = 0
          rw [hg_germ]
          exact hf₀_zero l
        rw [hg0, mul_zero]
      · intro i
        simp only [jetFunctional, Fin.cases_succ, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe]
        suffices hB0_zero : matrixToCLM B₀ (jetVecGerm y N (b * g)) = 0 by
          rw [hB0_zero]
          rfl
        let b_y : Cn n → ℂ := b.repFn ∘ y.symm
        let U_b : Set (Cn n) := y.symm ⁻¹' b.repDom
        have hU_b : IsOpen U_b := b.isOpen_repDom.preimage y.symm.continuous
        have h0U_b : (0 : Cn n) ∈ U_b := by simp [U_b, b.zero_mem_repDom]
        have hb_y_holo : DifferentiableOn ℂ b_y U_b :=
          b.differentiableOn_repFn.comp y.symm.differentiable.differentiableOn (fun _ hv => hv)
        let T_poly : Poly (Fin n) := wirtTaylorPoly N b_y 0
        have hT_holo : Poly.IsHolomorphic T_poly :=
          isHolomorphic_wirtTaylorPoly hU_b hb_y_holo N h0U_b
        have hT_deg : T_poly.totalDegree ≤ N := totalDegree_wirtTaylorPoly_le N b_y 0
        have hbg_ev : (b * g).repFn =ᶠ[𝓝 (0 : Cn n)]
            fun z => Poly.toFn T_poly (y z) * Poly.toFn (f₀ l) z +
              (b.repFn z - Poly.toFn T_poly (y z)) * Poly.toFn (f₀ l) z := by
          have h1 : (b * g).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => b.repFn z * Poly.toFn (f₀ l) z := by
            apply Filter.Germ.coe_eq.mp
            rw [HoloGerm.coe_repFn]
            change b.1 * g.1 = ↑(fun z => b.repFn z * Poly.toFn (f₀ l) z)
            rw [← HoloGerm.coe_repFn b, hg_germ]
            rfl
          refine h1.trans ?_
          filter_upwards with z
          ring
        have hjet_split : jetVecGerm y N (b * g) =
            jetVec y N 0 (fun z => Poly.toFn T_poly (y z) * Poly.toFn (f₀ l) z) +
              jetVec y N 0 (fun z => (b.repFn z - Poly.toFn T_poly (y z)) * Poly.toFn (f₀ l) z) := by
          apply Cn.ext
          intro c
          simp only [PiLp.add_apply]
          change wirt (jetMidxEquiv n N c).1 0 ((b * g).repFn ∘ y.symm) (y 0) / _ =
            wirt (jetMidxEquiv n N c).1 0 _ (y 0) / _ +
              wirt (jetMidxEquiv n N c).1 0 _ (y 0) / _
          simp only [map_zero]
          set β : Fin n → ℕ := (jetMidxEquiv n N c).1
          have hev_y := hbg_ev.comp_tendsto (y.symm.continuous.tendsto' 0 0 (map_zero y.symm))
          have hs1 : SmoothNear
              ((fun z => Poly.toFn T_poly (y z) * Poly.toFn (f₀ l) z) ∘ y.symm) 0 := by
            have heq1 : ((fun z => Poly.toFn T_poly (y z) * Poly.toFn (f₀ l) z) ∘ y.symm) =
                fun u => Poly.toFn T_poly u * Poly.toFn (f₀ l) (y.symm u) := by
              funext u
              simp [Function.comp_apply]
            rw [heq1]
            exact SmoothNear.of_contDiff
              ((Poly.contDiff_toFn_real T_poly).mul
                ((Poly.contDiff_toFn_real (f₀ l)).comp
                  (y.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff)) 0
          have hs2 : SmoothNear
              ((fun z => (b.repFn z - Poly.toFn T_poly (y z)) * Poly.toFn (f₀ l) z) ∘ y.symm) 0 := by
            have hb_y_cd : ContDiffOn ℝ ∞ b_y U_b :=
              hb_y_holo.contDiffOn_real hU_b le_rfl
            refine ⟨U_b, hU_b, h0U_b, ?_⟩
            have heq2 : ((fun z => (b.repFn z - Poly.toFn T_poly (y z)) * Poly.toFn (f₀ l) z) ∘ y.symm) =
                fun u => (b_y u - Poly.toFn T_poly u) * Poly.toFn (f₀ l) (y.symm u) := by
              funext u
              simp [Function.comp_apply, b_y]
            rw [heq2]
            exact (hb_y_cd.sub (Poly.contDiff_toFn_real T_poly).contDiffOn).mul
              (((Poly.contDiff_toFn_real (f₀ l)).comp
                (y.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff).contDiffOn)
          have hcomp_add :
              ((fun z => Poly.toFn T_poly (y z) * Poly.toFn (f₀ l) z +
                (b.repFn z - Poly.toFn T_poly (y z)) * Poly.toFn (f₀ l) z) ∘ y.symm) =
                ((fun z => Poly.toFn T_poly (y z) * Poly.toFn (f₀ l) z) ∘ y.symm) +
                  ((fun z => (b.repFn z - Poly.toFn T_poly (y z)) * Poly.toFn (f₀ l) z) ∘ y.symm) :=
            rfl
          rw [wirt_congr_of_eventuallyEq β 0 hev_y, hcomp_add, wirt_add β 0 hs1 hs2, add_div]
        rw [hjet_split, jetVec_rem_mul_eq_zero y b (f₀ l), add_zero,
          jetVec_taylor_mul_expand y hT_holo hT_deg (f₀ l), map_sum]
        refine Finset.sum_eq_zero fun γ hγ => ?_
        rw [map_smul, step5 γ (mem_midxLe.mp hγ) l, smul_zero]
    intro a g hg
    have hmem : g ∈ J_ker := hI₀_le hg
    have h1 := hmem 1 a
    rwa [one_mul] at h1
  -- Step 8: Hence dim_ℂ O_n / (I₀ + m^{N+1}) ≥ N + 1, and O_n / I₀ surjects onto this quotient.
  have step8 :
      ((N + 1 : ℕ) : ℕ∞) ≤ idealMult (I₀ ⊔ (maxIdeal n) ^ (N + 1)) ∧
      idealMult (I₀ ⊔ (maxIdeal n) ^ (N + 1)) ≤ idealMult I₀ := by
    obtain ⟨⟨hker_m, _⟩, ⟨g_wit, hg_wit⟩⟩ := step6
    let J_tot : Ideal (HoloGerm n) := I₀ ⊔ (maxIdeal n) ^ (N + 1)
    let M_tot : Submodule ℂ (HoloGerm n) := J_tot.restrictScalars ℂ
    let Φ : HoloGerm n →ₗ[ℂ] (Fin (N + 1) → ℂ) := LinearMap.pi (jetFunctional y B₀)
    have hker_tot : M_tot ≤ LinearMap.ker Φ := by
      intro x hx
      change x ∈ I₀ ⊔ (maxIdeal n) ^ (N + 1) at hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      rw [LinearMap.mem_ker]
      funext a
      simp only [Φ, LinearMap.pi_apply, map_add, step7 a u hu,
        LinearMap.mem_ker.mp (hker_m a hv), add_zero]
      rfl
    let Ψ : (HoloGerm n ⧸ J_tot) →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
      Submodule.liftQ M_tot Φ hker_tot
    have hΨ_surj : Function.Surjective Ψ := by
      intro v
      refine ⟨Submodule.Quotient.mk (p := M_tot) (∑ b : Fin (N + 1), v b • g_wit b), ?_⟩
      funext a
      change jetFunctional y B₀ a (∑ b : Fin (N + 1), v b • g_wit b) = v a
      simp only [map_sum, map_smul, smul_eq_mul, hg_wit]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hne : a ≠ b := fun h => hba h.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ a) hnot
    have hrank_le : Module.rank ℂ (Fin (N + 1) → ℂ) ≤ Module.rank ℂ (HoloGerm n ⧸ J_tot) :=
      LinearMap.rank_le_of_surjective Ψ hΨ_surj
    have hmult_le : ((N + 1 : ℕ) : ℕ∞) ≤ idealMult J_tot := by
      have h1 := OrderHomClass.mono Cardinal.toENat hrank_le
      simpa [idealMult, rank_fin_fun] using h1
    exact ⟨hmult_le, idealMult_anti (le_sup_left : I₀ ≤ J_tot)⟩
  exact step8.1.trans step8.2

end Catlin.C87.W6
