import Catlin.C87.W6a.Dq
import Catlin.C87.W6a.IdealType
import Catlin.C87.W6a.AdmissibleExist
import Catlin.C87.W6a.BranchIdeal
import Catlin.C87.W6a.ConeEstimate
import Catlin.C87.W6a.DqBounds
import Catlin.C87.W6a.GenericValue
import Catlin.C87.W6a.GoodSetGeneric
import Catlin.C87.W6a.Invariance
import Catlin.C87.W6a.LocalSlice
import Catlin.C87.W6a.OrdProps
import Catlin.C87.W6a.Prop31
import Catlin.C87.W6a.Reparam
import Catlin.C87.W6a.SheetContact
import Catlin.C87.W6d.PolarLaplacian
import Catlin.C87.W6d.Thm37Setting
import Catlin.Cited.AnalyticGerms
import Catlin.Cited.AnalyticZeroSets
import Catlin.Cited.CauchyEstimates
import Catlin.Cited.CurveGerm
import Catlin.Cited.FiniteMapImage
import Catlin.Cited.Grassmannian
import Catlin.Cited.ImplicitFunctionHolomorphic
import Catlin.Cited.MeanValue
import Catlin.Cited.ProjectiveGeneric
import Catlin.Cited.RiemannExtension
import Catlin.Standard.AnalyticGeometry.AnalyticCover
import Catlin.Standard.AnalyticGeometry.AnalyticGerms
import Catlin.Standard.AnalyticGeometry.FiniteMapImage
import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.Calculus.Grassmannian

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

section ComparisonHelpers

/-! ### 1. Grassmannian, PlaneChart, and Coordinate-Change Helpers -/

private lemma toGrassmannian_isZariskiClosed_cmp {m n : ℕ} (hm : m ≤ n) {Z : Set (Gr m n)}
    (hZ : Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.IsZariskiClosed Z) :
    Catlin.Standard.Calculus.Grassmannian.IsZariskiClosed hm Z := by
  classical
  obtain ⟨T, -, hT⟩ := hZ
  intro Q P hPQ
  let bP : Module.Basis (Fin m) ℂ P :=
    Module.finBasisOfFinrankEq ℂ P
      (Catlin.Standard.Calculus.Grassmannian.finrank_of_isCompl hm Q hPQ)
  let N : ℕ := Module.finrank ℂ (P →L[ℂ] Q.subspace)
  let bHom : Module.Basis (Fin N) ℂ (P →L[ℂ] Q.subspace) :=
    Module.finBasisOfFinrankEq ℂ (P →L[ℂ] Q.subspace) rfl
  let v : (P →L[ℂ] Q.subspace) → Fin m → Cn n :=
    fun A j => (bP j : Cn n) + (A (bP j) : Cn n)
  have hv_lin : ∀ A : P →L[ℂ] Q.subspace, LinearIndependent ℂ (v A) := by
    intro A
    have hgm := Catlin.Standard.Calculus.Grassmannian.graphMap_injective hPQ.disjoint A
    exact bP.linearIndependent.map'
      (Catlin.Standard.Calculus.Grassmannian.graphMap P Q.subspace A).toLinearMap
      (LinearMap.ker_eq_bot.mpr hgm)
  have hv_mem : ∀ (A : P →L[ℂ] Q.subspace) (j : Fin m),
      v A j ∈ Catlin.Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A := by
    intro A j
    change v A j ∈ (Catlin.Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A).subspace
    rw [Catlin.Standard.Calculus.Grassmannian.mem_graphChart_iff]
    exact ⟨bP j, rfl⟩
  let coordEval (p : Fin m × Fin n) : (P →L[ℂ] Q.subspace) →ₗ[ℂ] ℂ :=
    { toFun := fun A => (A (bP p.1) : Cn n) p.2
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp }
  let linEntry : Fin m × Fin n → MvPolynomial (Fin N) ℂ := fun p =>
    MvPolynomial.C ((bP p.1 : Cn n) p.2) +
      ∑ i : Fin N, MvPolynomial.C (coordEval p (bHom i)) * MvPolynomial.X i
  have heval_linEntry : ∀ (A : P →L[ℂ] Q.subspace) (p : Fin m × Fin n),
      MvPolynomial.eval (fun i => bHom.repr A i) (linEntry p) = v A p.1 p.2 := by
    intro A p
    have hA_eq : A = ∑ i : Fin N, bHom.repr A i • bHom i := (bHom.sum_repr A).symm
    have hAp_eq : (A (bP p.1) : Cn n) p.2 =
        ∑ i : Fin N, bHom.repr A i * coordEval p (bHom i) := by
      change coordEval p A = _
      conv_lhs => rw [hA_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    simp only [linEntry, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hcomm : (∑ i : Fin N, coordEval p (bHom i) * bHom.repr A i) =
        (A (bP p.1) : Cn n) p.2 := by
      rw [hAp_eq]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    rfl
  let polyFn : MvPolynomial (Fin m × Fin n) ℂ → (P →L[ℂ] Q.subspace) → ℂ :=
    fun G A => Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.frameEval (v A) G
  refine ⟨polyFn '' T, ?_, ?_⟩
  · rintro _ ⟨G, -, rfl⟩
    refine ⟨N, bHom, MvPolynomial.bind₁ linEntry G, fun A => ?_⟩
    rw [Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.eval_bind₁_eq]
    simp only [polyFn, Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.frameEval,
      heval_linEntry]
  · ext A
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image]
    exact hT (Catlin.Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A)
      (v A) (hv_lin A) (hv_mem A)

private lemma isOpen_dense_compl_of_isProperZariskiClosed_cmp {m n : ℕ} (hm : m ≤ n)
    {Z : Set (Gr m n)}
    (hZ : Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.IsProperZariskiClosed Z) :
    IsOpen Zᶜ ∧ Dense Zᶜ := by
  have hZg : Catlin.Standard.Calculus.Grassmannian.IsZariskiClosed hm Z :=
    toGrassmannian_isZariskiClosed_cmp hm hZ.1
  have hZ_closed : IsClosed Z := hZg.isClosed
  have hZ_nd : IsNowhereDense Z :=
    (Catlin.Cited.grassmannian.2.2.2.2.2 hm Z hZg hZ.2).1
  have hinter : interior Z = ∅ := by
    simpa [IsNowhereDense, hZ_closed.closure_eq] using hZ_nd
  exact ⟨hZ_closed.isOpen_compl, interior_eq_empty_iff_dense_compl.mp hinter⟩

private lemma coordSubspaceQ_finrank_cmp {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Module.finrank ℂ (coordSubspaceQ n q) = n - (n + 1 - q) := by
  have hsub : coordSubspaceQ n q = (Gr.stdPlane (show q - 1 ≤ n by omega)).subspace := by
    ext z
    change (∀ k : Fin n, q - 1 ≤ k.val → z k = 0) ↔
      z ∈ Submodule.span ℂ (Set.range fun i : Fin (q - 1) => (Cn.e ⟨i.val, by omega⟩ : Cn n))
    constructor
    · intro hz
      have hsum : z = ∑ i : Fin (q - 1), z ⟨i.val, by omega⟩ • (Cn.e ⟨i.val, by omega⟩ : Cn n) := by
        apply Cn.ext
        intro k
        change z k = (EuclideanSpace.proj (𝕜 := ℂ) k)
          (∑ i : Fin (q - 1), z ⟨i.val, by omega⟩ • (Cn.e ⟨i.val, by omega⟩ : Cn n))
        rw [map_sum]
        by_cases hk : k.val < q - 1
        · rw [Finset.sum_eq_single ⟨k.val, hk⟩]
          · simp
          · intro b _ hb
            have hne : k ≠ (⟨b.val, by omega⟩ : Fin n) := fun heq =>
              hb (Fin.ext (by simpa using (congrArg Fin.val heq).symm))
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · have hz0 : z k = 0 := hz k (by omega)
          rw [hz0]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hlt : b.val < q - 1 := b.isLt
          have hne : k ≠ (⟨b.val, by omega⟩ : Fin n) := by
            intro heq
            have hval : k.val = b.val := by simpa using congrArg Fin.val heq
            omega
          simp [hne]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_induction ?_ ?_ ?_ ?_
      · rintro _ ⟨i, rfl⟩ k hk
        have hlt : i.val < q - 1 := i.isLt
        have hne : k ≠ ⟨i.val, by omega⟩ := by
          intro heq
          have hval : k.val = i.val := by simpa using congrArg Fin.val heq
          omega
        simp [hne]
      · intro _ _; rfl
      · intro x y _ _ hx hy k hk; simp [hx k hk, hy k hk]
      · intro c x _ hx k hk; simp [hx k hk]
  rw [hsub, (Gr.stdPlane (show q - 1 ≤ n by omega)).finrank_eq]
  omega

private lemma isOpenEmbedding_planeChart_cmp {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Topology.IsOpenEmbedding (planeChart (n := n) (q := q) hq1) := by
  let m : ℕ := n + 1 - q
  have hm : m ≤ n := by omega
  let Q : Gr (n - m) n := ⟨coordSubspaceQ n q, coordSubspaceQ_finrank_cmp hq1 hqn⟩
  let P : Submodule ℂ (Cn n) := planeSubspace (n := n) (q := q) 0
  have hdisj : Disjoint P Q.subspace :=
    disjoint_iff.mpr (planeSubspace_inf_coordSubspaceQ hq1 hqn 0)
  have hcodisj : Codisjoint P Q.subspace := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q.subspace
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_planeSubspace hq1 hqn 0, Q.finrank_eq] at hsum
    have hcn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
    rw [hsum, hcn]
    omega
  have hPQ : IsCompl P Q.subspace := ⟨hdisj, hcodisj⟩
  let φ_app : Cn (Nq n q) → P → Q.subspace := fun a p =>
    ⟨Cn.mk fun k : Fin n =>
        if hk : k.val < q - 1 then
          ∑ j : Fin (n + 1 - q), planeCoeff a ⟨k.val, hk⟩ j * (p : Cn n) ⟨q - 1 + j.val, by omega⟩
        else 0,
      by
        intro k hk
        have hlt : ¬ k.val < q - 1 := by omega
        simp [hlt]⟩
  let φ : Cn (Nq n q) →ₗ[ℂ] (P →L[ℂ] Q.subspace) :=
    { toFun := fun a =>
        LinearMap.toContinuousLinearMap
          { toFun := φ_app a
            map_add' := fun p₁ p₂ => by
              ext k
              change (φ_app a (p₁ + p₂) : Cn n) k = (φ_app a p₁ : Cn n) k + (φ_app a p₂ : Cn n) k
              dsimp [φ_app]
              split_ifs with hk
              · simp [mul_add, Finset.sum_add_distrib]
              · simp
            map_smul' := fun c p => by
              ext k
              change (φ_app a (c • p) : Cn n) k = c * (φ_app a p : Cn n) k
              dsimp [φ_app]
              split_ifs with hk
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
              · simp }
      map_add' := fun a₁ a₂ => by
        ext p k
        change (φ_app (a₁ + a₂) p : Cn n) k = (φ_app a₁ p : Cn n) k + (φ_app a₂ p : Cn n) k
        dsimp [φ_app]
        split_ifs with hk
        · simp [planeCoeff, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
        · simp
      map_smul' := fun c a => by
        ext p k
        change (φ_app (c • a) p : Cn n) k = c * (φ_app a p : Cn n) k
        dsimp [φ_app]
        split_ifs with hk
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [planeCoeff, PiLp.smul_apply, smul_eq_mul]
          ring
        · simp }
  have hP_zero : ∀ p : P, ∀ k : Fin n, k.val < q - 1 → (p : Cn n) k = 0 := by
    intro p k hk
    have hmem := (mem_planeSubspace_iff hq1 hqn 0 (p : Cn n)).mp p.2 ⟨k.val, hk⟩
    simpa [planeCoeff] using hmem
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply Cn.ext
    intro idx
    let ij := finProdFinEquiv.symm idx
    have hidx : finProdFinEquiv ij = idx := finProdFinEquiv.apply_symm_apply idx
    let v : Cn n := planeEmbed (n := n) (q := q) (0 : Cn (Nq n q)) (Cn.e ij.2)
    have hvP : v ∈ P := by
      have hps : P = LinearMap.range (planeEmbed (n := n) (q := q) 0) := by
        simp [P, planeSubspace, hq1, hqn]
      rw [hps]
      exact LinearMap.mem_range_self _ _
    have hφ0 := congrArg (fun T : P →L[ℂ] Q.subspace => (T ⟨v, hvP⟩ : Cn n) ⟨ij.1.val, by omega⟩) ha
    have hv_coord : ∀ j : Fin (n + 1 - q),
        v ⟨q - 1 + j.val, by omega⟩ = if j = ij.2 then 1 else 0 := by
      intro j
      have hlt : ¬ (q - 1 + j.val < q - 1) := by omega
      have hsub : q - 1 + j.val - (q - 1) = j.val := by omega
      simp only [v, planeEmbed, LinearMap.coe_mk, AddHom.coe_mk, hqn, ↓reduceDIte, Cn.mk_apply,
        hlt, hsub]
      have hfin : (⟨j.val, by omega⟩ : Fin (n + 1 - q)) = j := Fin.ext rfl
      rw [hfin, Cn.e_apply]
    have hval : (φ a ⟨v, hvP⟩ : Cn n) ⟨ij.1.val, by omega⟩ = planeCoeff a ij.1 ij.2 := by
      have hi_lt : ij.1.val < q - 1 := ij.1.isLt
      change (φ_app a ⟨v, hvP⟩ : Cn n) ⟨ij.1.val, by omega⟩ = _
      simp only [φ_app, hi_lt, ↓reduceDIte]
      rw [Finset.sum_eq_single ij.2]
      · simp [hv_coord ij.2]
      · intro j _ hj
        simp [hv_coord j, hj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ _))
    rw [hval] at hφ0
    simpa [planeCoeff, hidx] using hφ0
  have hfin_eq : Module.finrank ℂ (Cn (Nq n q)) = Module.finrank ℂ (P →L[ℂ] Q.subspace) := by
    rw [(Catlin.Cited.grassmannian.2.1 hm Q P hPQ).2.2.2.2.2]
    have hcn : Module.finrank ℂ (Cn (Nq n q)) = Nq n q := by simp [Cn]
    have hnm : n - m = q - 1 := by dsimp [m]; omega
    rw [hcn, hnm, Nq]
    exact mul_comm (q - 1) m
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
  let e : Cn (Nq n q) ≃L[ℂ] (P →L[ℂ] Q.subspace) :=
    (LinearEquiv.ofBijective φ hbij).toContinuousLinearEquiv
  have he : ∀ a : Cn (Nq n q),
      planeChart (n := n) (q := q) hq1 a =
        Catlin.Standard.Calculus.Grassmannian.graphChart hm Q P hPQ (e a) := by
    intro a
    apply Gr.ext
    rw [coe_planeChart_of_le hq1 hqn]
    ext z
    rw [mem_planeSubspace_iff hq1 hqn,
      (Catlin.Cited.grassmannian.2.1 hm Q P hPQ).2.2.1 (e a) z]
    constructor
    · intro hz
      let p_vec : Cn n := Cn.mk fun k : Fin n => if k.val < q - 1 then 0 else z k
      have hpP : p_vec ∈ P := by
        rw [mem_planeSubspace_iff hq1 hqn]
        intro i
        have hi : i.val < q - 1 := i.isLt
        simp [p_vec, hi, planeCoeff]
      refine ⟨⟨p_vec, hpP⟩, ?_⟩
      apply Cn.ext
      intro k
      change z k = p_vec k + (φ_app a ⟨p_vec, hpP⟩ : Cn n) k
      by_cases hk : k.val < q - 1
      · have hz_eq := hz ⟨k.val, hk⟩
        have hp0 : p_vec k = 0 := by simp [p_vec, hk]
        have hφ_k : (φ_app a ⟨p_vec, hpP⟩ : Cn n) k =
            ∑ j : Fin (n + 1 - q), planeCoeff a ⟨k.val, hk⟩ j * p_vec ⟨q - 1 + j.val, by omega⟩ := by
          simp [φ_app, hk]
        rw [hp0, zero_add, hφ_k, hz_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (q - 1 + j.val < q - 1) := by omega
        simp [p_vec, hnot]
      · simp [p_vec, φ_app, hk]
    · rintro ⟨p, rfl⟩ i
      have hi : i.val < q - 1 := i.isLt
      have hp_i : (p : Cn n) ⟨i.val, by omega⟩ = 0 := hP_zero p ⟨i.val, by omega⟩ hi
      have hsum_j : ∀ j : Fin (n + 1 - q),
          ((p : Cn n) + (e a p : Cn n)) ⟨q - 1 + j.val, by omega⟩ =
            (p : Cn n) ⟨q - 1 + j.val, by omega⟩ := by
        intro j
        have hnot : ¬ (q - 1 + j.val < q - 1) := by omega
        change (p : Cn n) ⟨q - 1 + j.val, by omega⟩ +
            (φ_app a p : Cn n) ⟨q - 1 + j.val, by omega⟩ = _
        simp [φ_app, hnot]
      change (p : Cn n) ⟨i.val, by omega⟩ + (φ_app a p : Cn n) ⟨i.val, by omega⟩ = _
      rw [hp_i, zero_add]
      simp only [φ_app, hi, ↓reduceDIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsum_j j]
  have hfun : planeChart (n := n) (q := q) hq1 =
      Catlin.Standard.Calculus.Grassmannian.graphChart hm Q P hPQ ∘ e.toHomeomorph := by
    funext a
    exact he a
  rw [hfun]
  exact ((Catlin.Cited.grassmannian.2.1 hm Q P hPQ).2.2.2.1).comp
    e.toHomeomorph.isOpenEmbedding

private theorem holoGerm_repFn_add_cmp {n : ℕ} (f₁ f₂ : HoloGerm n) :
    (f₁ + f₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => f₁.repFn z + f₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (f₁ + f₂).coe_repFn]
  change f₁.1 + f₂.1 = (↑(fun z => f₁.repFn z + f₂.repFn z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
  rw [← f₁.coe_repFn, ← f₂.coe_repFn]
  rfl

private theorem holoGerm_repFn_mul_cmp {n : ℕ} (f₁ f₂ : HoloGerm n) :
    (f₁ * f₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => f₁.repFn z * f₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (f₁ * f₂).coe_repFn]
  change f₁.1 * f₂.1 = (↑(fun z => f₁.repFn z * f₂.repFn z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
  rw [← f₁.coe_repFn, ← f₂.coe_repFn]
  rfl

private noncomputable def holoGermCompCLE_cmp {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : HoloGerm n) :
    HoloGerm n :=
  HoloGerm.ofHoloOn (f.repFn ∘ Λ.symm) (f.isOpen_repDom.preimage Λ.symm.continuous)
    (by simpa using f.zero_mem_repDom)
    (f.differentiableOn_repFn.comp Λ.symm.differentiable.differentiableOn fun _ hx => hx)

private theorem holoGermCompCLE_repFn_cmp {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : HoloGerm n) :
    (holoGermCompCLE_cmp Λ f).repFn =ᶠ[𝓝 (0 : Cn n)] f.repFn ∘ Λ.symm :=
  HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _

private theorem tendsto_cle_zero_cmp {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    Filter.Tendsto Λ (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
  simpa using (Λ.continuous.continuousAt (x := (0 : Cn n))).tendsto

private noncomputable def holoGermAlgEquiv_cmp {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    HoloGerm n ≃ₐ[ℂ] HoloGerm n where
  toFun := holoGermCompCLE_cmp Λ
  invFun := holoGermCompCLE_cmp Λ.symm
  left_inv f := by
    apply Subtype.ext
    change (↑((holoGermCompCLE_cmp Λ f).repFn ∘ Λ.symm.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = f.1
    rw [← f.coe_repFn, Filter.Germ.coe_eq]
    have h1 := (tendsto_cle_zero_cmp Λ.symm.symm).eventually (holoGermCompCLE_repFn_cmp Λ f)
    refine h1.mono fun z hz => ?_
    simpa using hz
  right_inv f := by
    apply Subtype.ext
    change (↑((holoGermCompCLE_cmp Λ.symm f).repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = f.1
    rw [← f.coe_repFn, Filter.Germ.coe_eq]
    have h1 := (tendsto_cle_zero_cmp Λ.symm).eventually (holoGermCompCLE_repFn_cmp Λ.symm f)
    refine h1.mono fun z hz => ?_
    simpa using hz
  map_mul' f₁ f₂ := by
    apply Subtype.ext
    change (↑((f₁ * f₂).repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun z => f₁.repFn (Λ.symm z) * f₂.repFn (Λ.symm z))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_cle_zero_cmp Λ.symm).eventually (holoGerm_repFn_mul_cmp f₁ f₂)
  map_add' f₁ f₂ := by
    apply Subtype.ext
    change (↑((f₁ + f₂).repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun z => f₁.repFn (Λ.symm z) + f₂.repFn (Λ.symm z))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_cle_zero_cmp Λ.symm).eventually (holoGerm_repFn_add_cmp f₁ f₂)
  commutes' c := by
    apply Subtype.ext
    change (↑((algebraMap ℂ (HoloGerm n) c).repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun _ : Cn n => c)
    rw [Filter.Germ.coe_eq]
    have hc : (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c :=
      Filter.Germ.coe_eq.mp (algebraMap ℂ (HoloGerm n) c).coe_repFn
    exact (tendsto_cle_zero_cmp Λ.symm).eventually hc

private theorem holoVarietyContact_mapCLE_cmp {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) (Λ : Cn n ≃L[ℂ] Cn n) (f : HoloGerm n) :
    holoVarietyContact q (holoGermAlgEquiv_cmp Λ f) (V.mapCLE Λ) =
      holoVarietyContact q f V := by
  unfold holoVarietyContact
  have hrep : (holoGermAlgEquiv_cmp Λ f).repFn =ᶠ[𝓝 (0 : Cn n)] f.repFn ∘ Λ.symm :=
    holoGermCompCLE_repFn_cmp Λ f
  rw [varietyContact_congr_of_eventuallyEq q hrep]
  exact invariance.1 hq_pos hq_le hV f.smoothNear_repFn Λ

private theorem idealVarietyContact_mapCLE_cmp {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) (Λ : Cn n ≃L[ℂ] Cn n)
    (I : Ideal (HoloGerm n)) :
    idealVarietyContact q (I.map (holoGermAlgEquiv_cmp Λ).toRingHom) (V.mapCLE Λ) =
      idealVarietyContact q I V := by
  apply le_antisymm
  · refine le_iInf₂ fun f hf => ?_
    rw [← holoVarietyContact_mapCLE_cmp hq_pos hq_le hV Λ f]
    exact iInf₂_le (holoGermAlgEquiv_cmp Λ f) (Ideal.mem_map_of_mem _ hf)
  · refine le_iInf₂ fun f' hf' => ?_
    rw [Ideal.mem_map_iff_of_surjective (holoGermAlgEquiv_cmp Λ).toRingHom
      (holoGermAlgEquiv_cmp Λ).surjective] at hf'
    obtain ⟨f, hf, hf_eq⟩ := hf'
    rw [← hf_eq, show (holoGermAlgEquiv_cmp Λ).toRingHom f = holoGermAlgEquiv_cmp Λ f from rfl,
      holoVarietyContact_mapCLE_cmp hq_pos hq_le hV Λ f]
    exact iInf₂_le f hf

private lemma purePart_mapCLE_cmp {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (q : ℕ) (V : SetGerm0 n) :
    (V.mapCLE A).purePart q = (V.purePart q).mapCLE A := by
  classical
  have hirr : (V.mapCLE A).irredComponents = (fun W : SetGerm0 n => W.mapCLE A) '' V.irredComponents := by
    ext W
    rw [SetGerm.mem_irredComponents_mapCLE_iff]
    constructor
    · intro hW
      exact ⟨W.mapCLE A.symm, hW, SetGerm.mapCLE_mapCLE_symm A W⟩
    · rintro ⟨W', hW', rfl⟩
      simpa using hW'
  have hmap_sup : ∀ (s : Finset (SetGerm0 n)),
      (s.sup id).mapCLE A = s.sup (fun W => W.mapCLE A) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sup_insert, id_eq]
      rw [SetGerm.mapCLE_sup, ih]
  by_cases hfin : V.irredComponents.Finite
  · have hfin' : (V.mapCLE A).irredComponents.Finite := by
      rw [hirr]
      exact hfin.image _
    have hfs' : hfin'.toFinset = hfin.toFinset.image (fun W => W.mapCLE A) := by
      ext W
      simp [hirr]
    have hflt : hfin'.toFinset.filter (fun W => W.dimWithBot = (q : WithBot ℕ)) =
        (hfin.toFinset.filter (fun W => W.dimWithBot = (q : WithBot ℕ))).image
          (fun W => W.mapCLE A) := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_image, hfs']
      constructor
      · rintro ⟨⟨W', hW', rfl⟩, hdim⟩
        refine ⟨W', ⟨hW', ?_⟩, rfl⟩
        simpa [SetGerm.dimWithBot_mapCLE] using hdim
      · rintro ⟨W', ⟨hW', hdim⟩, rfl⟩
        exact ⟨⟨W', hW', rfl⟩, by simpa [SetGerm.dimWithBot_mapCLE] using hdim⟩
    simp only [SetGerm.purePart, hfin, hfin', ↓reduceDIte]
    rw [hflt, Finset.sup_image, hmap_sup]
    rfl
  · have hfin' : ¬ (V.mapCLE A).irredComponents.Finite := by
      intro h
      apply hfin
      have himg : V.irredComponents = (fun W => W.mapCLE A.symm) '' (V.mapCLE A).irredComponents := by
        rw [hirr, ← Set.image_comp]
        ext W
        simp
      rw [himg]
      exact h.image _
    simp only [SetGerm.purePart, hfin, hfin', ↓reduceDIte]
    simp

private lemma tangentCone_mapCLE_cmp {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (X : SetGerm0 n) :
    tangentCone (X.mapCLE A) = A '' tangentCone X := by
  induction X using Quotient.inductionOn' with
  | h S =>
    change tangentConeSet (A '' S) = A '' tangentConeSet S
    ext w
    constructor
    · rintro ⟨z, c, hz, hz0, hcw⟩
      refine ⟨A.symm w, ⟨fun ν => A.symm (z ν), c, fun ν => ?_, ?_, ?_⟩,
        A.apply_symm_apply w⟩
      · obtain ⟨x, hx, hAx⟩ := hz ν
        dsimp only
        rw [← hAx]
        simpa using hx
      · have hlim : Filter.Tendsto (fun ν => A.symm (z ν)) Filter.atTop (𝓝 (A.symm 0)) :=
          (A.symm.continuous.continuousAt (x := (0 : Cn n))).tendsto.comp hz0
        simpa using hlim
      · have hlim := (A.symm.continuous.continuousAt (x := w)).tendsto.comp hcw
        refine hlim.congr fun ν => ?_
        simp [map_smul]
    · rintro ⟨u, ⟨z, c, hz, hz0, hcu⟩, rfl⟩
      refine ⟨fun ν => A (z ν), c, fun ν => ⟨z ν, hz ν, rfl⟩, ?_, ?_⟩
      · have hlim : Filter.Tendsto (fun ν => A (z ν)) Filter.atTop (𝓝 (A 0)) :=
          (A.continuous.continuousAt (x := (0 : Cn n))).tendsto.comp hz0
        simpa using hlim
      · have hlim := (A.continuous.continuousAt (x := u)).tendsto.comp hcu
        refine hlim.congr fun ν => ?_
        simp [map_smul]

private lemma fderiv_cplx_apply_cmp {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsLocalDefining U₀ r) (h0U : (0 : Cn n) ∈ U₀) (v : Cn n) :
    fderiv ℝ (cplx r) 0 v = ((fderiv ℝ r 0 v : ℝ) : ℂ) := by
  have hr_diff : DifferentiableAt ℝ r 0 :=
    (hr.smooth.contDiffAt (hr.isOpen.mem_nhds h0U)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (cplx r) (Complex.ofRealCLM.comp (fderiv ℝ r 0)) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp 0 hr_diff.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

private lemma step1_exists_unitary {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q ≤ n - 1)
    {Ω U_dom : Set (Cn n)} {r : Cn n → ℝ}
    (h0_U : (0 : Cn n) ∈ U_dom) (hr : IsDefiningOn Ω U_dom r)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q)
    {h₀ : Poly (Fin n)} (hh₀_holo : Poly.IsHolomorphic h₀)
    (hdh₀ : ∀ ξ : Cn n, dAt (Poly.toFn h₀) 0 ξ = dAt (cplx r) 0 ξ) :
    ∃ U : Cn n ≃ₗᵢ[ℂ] Cn n,
      admissibleCoords q (V.mapCLE U.toContinuousLinearEquiv) ∧
      deriv (fun z_n : ℂ => Poly.toFn h₀ (U.symm (z_n • (Cn.e ⟨n - 1, by omega⟩ : Cn n)))) 0 ≠ 0 := by
  have hq_lt_n : q < n := by omega
  let dAtLin : Cn n →ₗ[ℂ] ℂ :=
    { toFun := fun ξ => dAt (Poly.toFn h₀) 0 ξ
      map_add' := fun ξ η => by simp [dAt_def, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ξ => by
        simp only [dAt_def, RingHom.id_apply, smul_eq_mul, PiLp.smul_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hex_v₀ : ∃ v : Cn n, fderiv ℝ r 0 v ≠ 0 := by
    by_contra h
    apply hr.dr_ne 0 h0_U
    ext v
    exact Classical.not_not.mp fun hv => h ⟨v, hv⟩
  obtain ⟨v₀, hv₀⟩ := hex_v₀
  have hdv₀ : dAtLin v₀ ≠ 0 := by
    change dAt (Poly.toFn h₀) 0 v₀ ≠ 0
    rw [hdh₀ v₀, dAt_eq_dzDir]
    intro h0
    have hre : (dzDir v₀ (cplx r) 0).re = (1 / 2 : ℝ) * fderiv ℝ r 0 v₀ := by
      simp only [dzDir, fderiv_cplx_apply_cmp hr.toIsLocalDefining h0_U]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [h0, Complex.zero_re] at hre
    exact hv₀ (by linarith)
  have hrange : LinearMap.range dAtLin = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(c * (dAtLin v₀)⁻¹) • v₀, ?_⟩
    simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hdv₀]
  let H : Submodule ℂ (Cn n) := LinearMap.ker dAtLin
  have hH_finrank : Module.finrank ℂ H = n - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker dAtLin
    have hfin : Module.finrank ℂ (Cn n) = n := by simp [Cn]
    have hfinC : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
    rw [hrange, finrank_top] at hrk
    change Module.finrank ℂ ℂ + Module.finrank ℂ H = Module.finrank ℂ (Cn n) at hrk
    rw [hfin, hfinC] at hrk
    omega
  have hAdm := admissibleExist hq_pos hq_lt_n hV
  obtain ⟨U₁, hU₁o, hU₁d, hU₁sub⟩ := hAdm.1
  obtain ⟨Z, hZ_prop⟩ :=
    Catlin.Cited.projectiveGeneric.2.2.2.2 (m := n - q) (by omega) (Nat.sub_le n q) H hH_finrank
  have hZ_pg : Catlin.Standard.AnalyticGeometry.ProjectiveGeneric.IsProperZariskiClosed
      {S : Gr (n - q) n | S.subspace ≤ H} := ⟨Z, hZ_prop⟩
  obtain ⟨hZc_open, hZc_dense⟩ :=
    isOpen_dense_compl_of_isProperZariskiClosed_cmp (Nat.sub_le n q) hZ_pg
  have : Nonempty (Gr (n - q) n) := Gr.nonempty_of_le (Nat.sub_le n q)
  obtain ⟨L, hL_notZ, hL_U₁⟩ := hU₁d.inter_open_nonempty {S : Gr (n - q) n | S.subspace ≤ H}ᶜ
    hZc_open hZc_dense.nonempty
  have hL_cone : (L : Set (Cn n)) ∩ tangentCone (V.purePart q) = {(0 : Cn n)} := hU₁sub hL_U₁
  have hL_not_le : ¬ (L.subspace ≤ H) := hL_notZ
  obtain ⟨v_n, hv_n_mem, hv_n_not⟩ := SetLike.not_le_iff_exists.mp hL_not_le
  have hv_n_ne : v_n ≠ 0 := fun h0 => hv_n_not (h0 ▸ H.zero_mem)
  let f_n : Cn n := (‖v_n‖⁻¹ : ℝ) • v_n
  have hf_n_mem : f_n ∈ L.subspace := by
    change ((‖v_n‖⁻¹ : ℝ) : ℂ) • v_n ∈ L.subspace
    exact L.subspace.smul_mem _ hv_n_mem
  have hf_n_norm : ‖f_n‖ = 1 := by
    dsimp [f_n]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_n_ne)]
  have hf_n_not : dAtLin f_n ≠ 0 := by
    intro h0
    apply hv_n_not
    change dAtLin v_n = 0
    have h1 : dAtLin f_n = ((‖v_n‖⁻¹ : ℝ) : ℂ) * dAtLin v_n := by
      change dAtLin (((‖v_n‖⁻¹ : ℝ) : ℂ) • v_n) = _
      rw [map_smul, smul_eq_mul]
    rw [h0] at h1
    have hne : ((‖v_n‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv_n_ne))
    exact (mul_eq_zero.mp h1.symm).resolve_left hne
  have hfn_ne : f_n ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hf_n_norm
    norm_num at hf_n_norm
  let span_fn : Submodule ℂ (Cn n) := Submodule.span ℂ ({f_n} : Set (Cn n))
  let K_perp : Submodule ℂ (Cn n) := L.subspace ⊓ span_fnᗮ
  have hfin_K : Module.finrank ℂ K_perp = n - q - 1 := by
    have hspan_le : span_fn ≤ L.subspace :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf_n_mem)
    have htop : span_fn ⊔ span_fnᗮ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq span_fn span_fnᗮ
      rw [Submodule.inf_orthogonal_eq_bot span_fn, finrank_bot, add_zero] at h1
      rw [h1]
      exact Submodule.finrank_add_finrank_orthogonal span_fn
    have hsup_eq : span_fn ⊔ K_perp = L.subspace := by
      change span_fn ⊔ (L.subspace ⊓ span_fnᗮ) = L.subspace
      rw [inf_comm L.subspace span_fnᗮ, ← sup_inf_assoc_of_le span_fnᗮ hspan_le, htop, top_inf_eq]
    have hinf_eq : span_fn ⊓ K_perp = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hmem : x ∈ span_fn ⊓ span_fnᗮ := ⟨hx.1, hx.2.2⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hmem
      exact hmem
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq span_fn K_perp
    rw [hsup_eq, hinf_eq, finrank_bot, add_zero, finrank_span_singleton hfn_ne, L.finrank_eq] at hsum
    omega
  let b_perp : OrthonormalBasis (Fin (n - q - 1)) ℂ K_perp :=
    (stdOrthonormalBasis ℂ K_perp).reindex (finCongr hfin_K)
  let s : Set (Fin n) := {k : Fin n | q ≤ k.val}
  let v : Fin n → Cn n := fun k =>
    if hk : k.val = n - 1 then f_n
    else if hq : q ≤ k.val then ((b_perp ⟨k.val - q, by omega⟩ : K_perp) : Cn n)
    else 0
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      have hqk : q ≤ k.val := hk
      change ‖v k‖ = 1
      dsimp [v]
      split_ifs with hkn
      · exact hf_n_norm
      · have hn1 := b_perp.orthonormal.1 ⟨k.val - q, by omega⟩
        change ‖b_perp ⟨k.val - q, by omega⟩‖ = 1
        exact hn1
    · rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hne
      have hqk₁ : q ≤ k₁.val := hk₁
      have hqk₂ : q ≤ k₂.val := hk₂
      have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Subtype.ext (Fin.ext h))
      change inner ℂ (v k₁) (v k₂) = 0
      dsimp [v]
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hval_ne
      · have hmem_span : f_n ∈ span_fn := Submodule.subset_span (Set.mem_singleton f_n)
        have hmem_orth : ((b_perp ⟨k₂.val - q, by omega⟩ : K_perp) : Cn n) ∈ span_fnᗮ :=
          (b_perp ⟨k₂.val - q, by omega⟩).2.2
        exact Submodule.inner_right_of_mem_orthogonal hmem_span hmem_orth
      · have hmem_span : f_n ∈ span_fn := Submodule.subset_span (Set.mem_singleton f_n)
        have hmem_orth : ((b_perp ⟨k₁.val - q, by omega⟩ : K_perp) : Cn n) ∈ span_fnᗮ :=
          (b_perp ⟨k₁.val - q, by omega⟩).2.2
        exact Submodule.inner_left_of_mem_orthogonal hmem_span hmem_orth
      · have hidx_ne : (⟨k₁.val - q, by omega⟩ : Fin (n - q - 1)) ≠ ⟨k₂.val - q, by omega⟩ := by
          intro heq
          apply hval_ne
          have hfin := congrArg Fin.val heq
          dsimp at hfin
          omega
        have h0 := b_perp.orthonormal.2 hidx_ne
        simpa using h0
  have hcard : Module.finrank ℂ (Cn n) = Fintype.card (Fin n) := by
    simp [Cn, CConvexGromov.Cn]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let b₀ : OrthonormalBasis (Fin n) ℂ (Cn n) := EuclideanSpace.basisFun (Fin n) ℂ
  let U : Cn n ≃ₗᵢ[ℂ] Cn n := b.equiv b₀ (Equiv.refl _)
  have hbn : b ⟨n - 1, by omega⟩ = f_n := by
    have hmem_s : (⟨n - 1, by omega⟩ : Fin n) ∈ s := by simp [s]; omega
    rw [hb _ hmem_s]
    simp [v]
  have hU_symm_e : U.symm (Cn.e ⟨n - 1, by omega⟩) = f_n := by
    have h1 : b₀ ⟨n - 1, by omega⟩ = (Cn.e ⟨n - 1, by omega⟩ : Cn n) :=
      EuclideanSpace.basisFun_apply (Fin n) ℂ ⟨n - 1, by omega⟩
    rw [← h1]
    change U.symm (b₀ ⟨n - 1, by omega⟩) = f_n
    rw [OrthonormalBasis.equiv_symm, OrthonormalBasis.equiv_apply_basis,
      Equiv.refl_symm, Equiv.refl_apply, hbn]
  let f_basis : Fin (n - q) → Cn n := fun j => b ⟨q + j.val, by omega⟩
  have hf_mem : ∀ j : Fin (n - q), f_basis j ∈ L.subspace := by
    intro j
    have hmem_s : (⟨q + j.val, by omega⟩ : Fin n) ∈ s := by simp [s]
    change b ⟨q + j.val, by omega⟩ ∈ L.subspace
    rw [hb _ hmem_s]
    dsimp [v]
    split_ifs with hjn hjq
    · exact hf_n_mem
    · exact (b_perp ⟨(q + j.val) - q, by omega⟩).2.1
    · exfalso; exact hjq (by simp)
  have hf_li : LinearIndependent ℂ f_basis := by
    have hinj : Function.Injective (fun j : Fin (n - q) => (⟨q + j.val, by omega⟩ : Fin n)) := by
      intro j₁ j₂ h
      exact Fin.ext (by have := Fin.mk.inj h; omega)
    exact b.toBasis.linearIndependent.comp _ hinj
  have hL_eq : L.subspace = Submodule.span ℂ (Set.range f_basis) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hf_mem j
    · rw [finrank_span_eq_card hf_li, Fintype.card_fin, L.finrank_eq]
  have hU_f : ∀ j : Fin (n - q), U (f_basis j) = (Cn.e ⟨q + j.val, by omega⟩ : Cn n) := by
    intro j
    have h1 : U (f_basis j) = b₀ ⟨q + j.val, by omega⟩ := by
      dsimp [U, f_basis]
      rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
    rw [h1]
    exact EuclideanSpace.basisFun_apply (Fin n) ℂ ⟨q + j.val, by omega⟩
  have hU_map : Submodule.map U.toLinearMap L.subspace = coordKernelLq n q := by
    have hmap_span : Submodule.map U.toLinearMap L.subspace =
        Submodule.span ℂ (Set.range fun j : Fin (n - q) => (Cn.e ⟨q + j.val, by omega⟩ : Cn n)) := by
      rw [hL_eq, Submodule.map_span, ← Set.range_comp]
      congr 1
      ext z
      simp [Function.comp, hU_f]
    rw [hmap_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, mem_coordKernelLq_iff]
      intro k hk
      have hne : k ≠ ⟨q + j.val, by omega⟩ := fun h => by
        have hval := congrArg Fin.val h
        dsimp at hval
        omega
      simp [Cn.e, hne]
    · intro z hz
      rw [mem_coordKernelLq_iff] at hz
      have hz_eq : z = ∑ j : Fin (n - q),
          z ⟨q + j.val, by omega⟩ • (Cn.e ⟨q + j.val, by omega⟩ : Cn n) := by
        apply Cn.ext
        intro k
        change z k = (EuclideanSpace.proj (𝕜 := ℂ) k)
          (∑ j : Fin (n - q), z ⟨q + j.val, by omega⟩ • (Cn.e ⟨q + j.val, by omega⟩ : Cn n))
        rw [map_sum]
        by_cases hk : k.val < q
        · rw [hz k hk]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : k ≠ ⟨q + j.val, by omega⟩ := fun h => by
            have hval := congrArg Fin.val h
            dsimp at hval
            omega
          simp [Cn.e, hne]
        · let j₀ : Fin (n - q) := ⟨k.val - q, by omega⟩
          symm
          rw [Finset.sum_eq_single j₀]
          · have hj₀ : (⟨q + j₀.val, by omega⟩ : Fin n) = k := Fin.ext (by dsimp [j₀]; omega)
            simp [Cn.e, hj₀]
          · intro j _ hjj₀
            have hne : k ≠ ⟨q + j.val, by omega⟩ := fun h => by
              apply hjj₀
              have hval := congrArg Fin.val h
              dsimp at hval
              exact Fin.ext (by dsimp [j₀]; omega)
            simp [Cn.e, hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ j₀))
      rw [hz_eq]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨U, ?_, ?_⟩
  · dsimp [admissibleCoords]
    let A : Cn n ≃L[ℂ] Cn n := U.toContinuousLinearEquiv
    have hLq_img : (coordKernelLq n q : Set (Cn n)) = A '' (L : Set (Cn n)) := by
      rw [← hU_map]
      ext w
      change w ∈ Submodule.map U.toLinearMap L.subspace ↔ w ∈ A '' (L.subspace : Set (Cn n))
      rw [Submodule.mem_map]
      rfl
    have hcone_img :
        tangentCone ((V.mapCLE A).purePart q) = A '' tangentCone (V.purePart q) := by
      rw [purePart_mapCLE_cmp, tangentCone_mapCLE_cmp]
    rw [hLq_img, hcone_img, ← Set.image_inter A.injective, hL_cone]
    simp
  · let ray : ℂ →L[ℂ] Cn n :=
      (U.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e ⟨n - 1, by omega⟩))
    have hfun : (fun z_n : ℂ => Poly.toFn h₀ (U.symm (z_n • (Cn.e ⟨n - 1, by omega⟩ : Cn n)))) =
        Poly.toFn h₀ ∘ ray := rfl
    have hh₀_diff : DifferentiableAt ℂ (Poly.toFn h₀) 0 := hh₀_holo.differentiable_toFn 0
    have hderiv_comp : HasDerivAt (Poly.toFn h₀ ∘ ray) (fderiv ℂ (Poly.toFn h₀) 0 (ray 1)) 0 := by
      have hray0 : ray 0 = 0 := map_zero ray
      have h1 : HasFDerivAt (Poly.toFn h₀) (fderiv ℂ (Poly.toFn h₀) 0) (ray 0) := by
        rw [hray0]; exact hh₀_diff.hasFDerivAt
      exact (h1.comp (0 : ℂ) (ray.hasFDerivAt (x := (0 : ℂ)))).hasDerivAt
    have hderiv_eq : deriv (fun z_n : ℂ => Poly.toFn h₀ (U.symm (z_n • (Cn.e ⟨n - 1, by omega⟩ : Cn n)))) 0 =
        dAt (Poly.toFn h₀) 0 f_n := by
      rw [hfun, hderiv_comp.deriv]
      have hray1 : ray 1 = f_n := by
        change U.symm ((1 : ℂ) • (Cn.e ⟨n - 1, by omega⟩ : Cn n)) = f_n
        rw [one_smul, hU_symm_e]
      rw [hray1, dAt_eq_dzDir]
      have hfd_re : fderiv ℝ (Poly.toFn h₀) 0 = (fderiv ℂ (Poly.toFn h₀) 0).restrictScalars ℝ :=
        hh₀_diff.hasFDerivAt.restrictScalars ℝ |>.fderiv
      have hre_app : ∀ w : Cn n,
          fderiv ℝ (Poly.toFn h₀) 0 w = fderiv ℂ (Poly.toFn h₀) 0 w := fun w =>
        congrArg (fun (L : Cn n →L[ℝ] ℂ) => L w) hfd_re
      rw [dzDir, hre_app f_n, hre_app (Complex.I • f_n),
        (fderiv ℂ (Poly.toFn h₀) 0).map_smul Complex.I f_n, smul_eq_mul]
      have hI2 : Complex.I * (Complex.I * (fderiv ℂ (Poly.toFn h₀) 0) f_n) =
          -(fderiv ℂ (Poly.toFn h₀) 0) f_n := by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      rw [hI2]
      ring
    rw [hderiv_eq]
    exact hf_n_not

/-! ### 2. Coordinate Splits, Lipschitz Helper, and Step 2 (Graph) -/

private def joinHat {n : ℕ} (_hn : 1 ≤ n) (z_hat : Cn (n - 1)) (z_n : ℂ) : Cn n :=
  Cn.mk fun k : Fin n => if hk : k.val < n - 1 then z_hat ⟨k.val, hk⟩ else z_n

@[simp] private lemma projFirst_joinHat {n : ℕ} (hn : 1 ≤ n) (z_hat : Cn (n - 1)) (z_n : ℂ) :
    projFirst (n - 1) (joinHat hn z_hat z_n) = z_hat := by
  apply Cn.ext
  intro i
  have hi : i.val < n := by omega
  simp [projFirst, joinHat, hi]

@[simp] private lemma joinHat_last {n : ℕ} (hn : 1 ≤ n) (z_hat : Cn (n - 1)) (z_n : ℂ) :
    joinHat hn z_hat z_n ⟨n - 1, by omega⟩ = z_n := by
  simp [joinHat]

@[simp] private lemma joinHat_projFirst_last {n : ℕ} (hn : 1 ≤ n) (z : Cn n) :
    joinHat hn (projFirst (n - 1) z) (z ⟨n - 1, by omega⟩) = z := by
  apply Cn.ext
  intro k
  by_cases hk : k.val < n - 1
  · simp [joinHat, projFirst, hk]
  · have hkn : k.val < n := k.isLt
    have hkeq : (⟨n - 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    simp only [joinHat, hk, ↓reduceDIte, Cn.mk_apply]
    rw [hkeq]

@[simp] private lemma joinHat_zero_left {n : ℕ} (hn : 1 ≤ n) (z_n : ℂ) :
    joinHat hn 0 z_n = z_n • (Cn.e ⟨n - 1, by omega⟩ : Cn n) := by
  apply Cn.ext
  intro k
  dsimp [joinHat]
  split_ifs with hk
  · have hne : k ≠ ⟨n - 1, by omega⟩ := fun h => by
      have hval : k.val = n - 1 := congrArg Fin.val h
      omega
    simp [hne]
  · have hkn : k.val < n := k.isLt
    have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    simp [hkeq]

private noncomputable def joinHatCLM {n : ℕ} (hn : 1 ≤ n) : Cn (n - 1) × ℂ →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => joinHat hn p.1 p.2
      map_add' := fun p₁ p₂ => by
        apply Cn.ext; intro k; dsimp [joinHat]; split_ifs <;> simp
      map_smul' := fun c p => by
        apply Cn.ext; intro k; dsimp [joinHat]; split_ifs <;> simp }

private lemma norm_projRest_last_eq {n : ℕ} (hn : 1 ≤ n) (z : Cn n) :
    ‖projRest (n - 1) z‖ = ‖z ⟨n - 1, by omega⟩‖ := by
  rw [PiLp.norm_eq_of_L2]
  have heq : (∑ j : Fin (n - (n - 1)), ‖projRest (n - 1) z j‖ ^ 2) =
      ‖z ⟨n - 1, by omega⟩‖ ^ 2 := by
    let j₀ : Fin (n - (n - 1)) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hidx : (⟨(n - 1) + j₀.val, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp [j₀])
      simp [projRest, hidx]
    · intro j _ hj
      exfalso; apply hj; exact Fin.ext (by dsimp [j₀]; omega)
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  rw [heq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_le_projFirst_add_last {n : ℕ} (hn : 1 ≤ n) (z : Cn n) :
    ‖z‖ ≤ ‖projFirst (n - 1) z‖ + ‖z ⟨n - 1, by omega⟩‖ := by
  have hsplit : z = joinHat hn (projFirst (n - 1) z) 0 +
      (z ⟨n - 1, by omega⟩) • (Cn.e ⟨n - 1, by omega⟩ : Cn n) := by
    apply Cn.ext
    intro k
    by_cases hk : k.val < n - 1
    · have hne : k ≠ ⟨n - 1, by omega⟩ := fun h => by
        have hval : k.val = n - 1 := congrArg Fin.val h; omega
      simp [joinHat, projFirst, hk, hne]
    · have hkn : k.val < n := k.isLt
      have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [joinHat, hkeq]
  have hnorm1 : ‖joinHat hn (projFirst (n - 1) z) 0‖ = ‖projFirst (n - 1) z‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    let hcast : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
    rw [← Fintype.sum_equiv hcast (fun j : Fin ((n - 1) + 1) =>
        ‖joinHat hn (projFirst (n - 1) z) 0 (hcast j)‖ ^ 2) _ (fun _ => rfl)]
    rw [Fin.sum_univ_castSucc]
    have hlast : hcast (Fin.last (n - 1)) = ⟨n - 1, by omega⟩ := Fin.ext rfl
    have hlast0 : ‖joinHat hn (projFirst (n - 1) z) 0 (hcast (Fin.last (n - 1)))‖ ^ 2 = 0 := by
      rw [hlast, joinHat_last, norm_zero, sq, mul_zero]
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (hcast i.castSucc).val < n - 1 := i.isLt
    have heq : (⟨(hcast i.castSucc).val, hi⟩ : Fin (n - 1)) = i := Fin.ext rfl
    change ‖joinHat hn (projFirst (n - 1) z) 0 (hcast i.castSucc)‖ ^ 2 = ‖projFirst (n - 1) z i‖ ^ 2
    dsimp [joinHat]
    rw [Cn.mk_apply, dite_eq_left hi, heq]
  have hnorm2 : ‖(z ⟨n - 1, by omega⟩) • (Cn.e ⟨n - 1, by omega⟩ : Cn n)‖ =
      ‖z ⟨n - 1, by omega⟩‖ := by
    rw [norm_smul]
    have he : ‖(Cn.e ⟨n - 1, by omega⟩ : Cn n)‖ = 1 := by
      simp
    rw [he, mul_one]
  calc ‖z‖
      = ‖joinHat hn (projFirst (n - 1) z) 0 +
          (z ⟨n - 1, by omega⟩) • (Cn.e ⟨n - 1, by omega⟩ : Cn n)‖ := by rw [← hsplit]
    _ ≤ ‖joinHat hn (projFirst (n - 1) z) 0‖ +
          ‖(z ⟨n - 1, by omega⟩) • (Cn.e ⟨n - 1, by omega⟩ : Cn n)‖ := norm_add_le _ _
    _ = ‖projFirst (n - 1) z‖ + ‖z ⟨n - 1, by omega⟩‖ := by rw [hnorm1, hnorm2]

private lemma local_lipschitz_of_differentiableOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x₀ : E} {R : ℝ} (hR : 0 < R) {f : E → F}
    (hf : DifferentiableOn ℂ f (Metric.ball x₀ R)) :
    ∃ r L : ℝ, 0 < r ∧ r ≤ R ∧ 0 ≤ L ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  have hcont : ContinuousAt f x₀ :=
    hf.continuousOn.continuousAt (Metric.ball_mem_nhds x₀ hR)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.eventually_nhds_iff.mp (hcont.eventually (Metric.ball_mem_nhds (f x₀) zero_lt_one))
  let R₁ : ℝ := min R r₁
  have hR₁_pos : 0 < R₁ := lt_min hR hr₁_pos
  let A : ℝ := ‖f x₀‖ + 1
  have hA_bd : ∀ y ∈ Metric.ball x₀ R₁, ‖f y‖ ≤ A := by
    intro y hy
    have hy_r₁ : dist y x₀ < r₁ := (Metric.mem_ball.mp hy).trans_le (min_le_right R r₁)
    have hfy : dist (f y) (f x₀) < 1 := hr₁_sub hy_r₁
    rw [dist_eq_norm] at hfy
    calc ‖f y‖ = ‖(f y - f x₀) + f x₀‖ := by abel_nf
      _ ≤ ‖f y - f x₀‖ + ‖f x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖f x₀‖ := by linarith
      _ = A := by ring
  let r : ℝ := R₁ / 2
  have hr_pos : 0 < r := half_pos hR₁_pos
  have hr_le : r ≤ R := (half_le_self hR₁_pos.le).trans (min_le_left R r₁)
  let L : ℝ := A / r
  have hL_nonneg : 0 ≤ L := div_nonneg (by positivity) hr_pos.le
  have hf_r : DifferentiableOn ℂ f (Metric.ball x₀ r) :=
    hf.mono (Metric.ball_subset_ball hr_le)
  have hf_R₁ : DifferentiableOn ℂ f (Metric.ball x₀ R₁) :=
    hf.mono (Metric.ball_subset_ball (min_le_left R r₁))
  have hfd_bd : ∀ x ∈ Metric.ball x₀ r, ‖fderiv ℂ f x‖ ≤ L := by
    intro x hx
    have hx_R₁ : x ∈ Metric.ball x₀ R₁ := Metric.ball_subset_ball (half_le_self hR₁_pos.le) hx
    have h1 := Catlin.Cited.cauchyEstimates_fderiv_le_of_ball hf_R₁ hA_bd hx_R₁
    have hdist : dist x x₀ < r := Metric.mem_ball.mp hx
    have hr_sub : r ≤ R₁ - dist x x₀ := by dsimp [r] at hdist ⊢; linarith
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) hr_pos hr_sub)
  exact ⟨r, L, hr_pos, hr_le, hL_nonneg, fun x hx y hy =>
    Catlin.Cited.meanValue_ball hf_r hfd_bd hx hy⟩

private lemma step2_graph {n : ℕ} (hn : 1 ≤ n)
    {h₀_fn : Cn n → ℂ} (hh₀_diff : Differentiable ℂ h₀_fn) (hh₀_zero : h₀_fn 0 = 0)
    (hc : deriv (fun z_n : ℂ => h₀_fn (z_n • (Cn.e ⟨n - 1, by omega⟩ : Cn n))) 0 ≠ 0) :
    ∃ (ε_g σ_g C_u : ℝ) (φ : Cn (n - 1) → ℂ),
      0 < ε_g ∧ 0 < σ_g ∧ 0 < C_u ∧
      DifferentiableOn ℂ φ (Metric.ball (0 : Cn (n - 1)) σ_g) ∧
      Set.MapsTo φ (Metric.ball (0 : Cn (n - 1)) σ_g) (Metric.ball (0 : ℂ) ε_g) ∧
      φ 0 = 0 ∧
      (∀ z_hat ∈ Metric.ball (0 : Cn (n - 1)) σ_g, ∀ z_n ∈ Metric.ball (0 : ℂ) ε_g,
        h₀_fn (joinHat hn z_hat z_n) = 0 ↔ z_n = φ z_hat) ∧
      (∀ z_hat ∈ Metric.ball (0 : Cn (n - 1)) σ_g, ∀ z_n ∈ Metric.ball (0 : ℂ) ε_g,
        ‖z_n - φ z_hat‖ ≤ C_u * ‖h₀_fn (joinHat hn z_hat z_n)‖) := by
  let F : ℂ × Cn (n - 1) → ℂ := fun p => h₀_fn (joinHat hn p.2 p.1)
  have hF_diff : DifferentiableOn ℂ F Set.univ := by
    have hlin : Differentiable ℂ (fun p : ℂ × Cn (n - 1) => joinHatCLM hn (p.2, p.1)) :=
      (joinHatCLM hn).differentiable.comp (differentiable_snd.prodMk differentiable_fst)
    exact (hh₀_diff.comp hlin).differentiableOn
  have hF0 : F (0, 0) = 0 := by
    simpa [F, joinHat_zero_left] using hh₀_zero
  have hcF : deriv (fun t : ℂ => F (t, 0)) 0 ≠ 0 := by
    simpa [F, joinHat_zero_left] using hc
  obtain ⟨ε_g, σ_g, φ, hε, hσ, _, hφ_diff, hφ_maps, hφ0, hiff, _, hbound⟩ :=
    Catlin.Cited.implicitFunctionHolomorphic_scalar isOpen_univ (Set.mem_univ (0, 0)) hF_diff hF0 hcF
  let C_u : ℝ := 2 * ‖deriv (fun t : ℂ => F (t, 0)) 0‖⁻¹
  have hC_u : 0 < C_u := mul_pos (by norm_num) (inv_pos.mpr (norm_pos_iff.mpr hcF))
  exact ⟨ε_g, σ_g, C_u, φ, hε, hσ, hC_u, hφ_diff, hφ_maps, hφ0, hiff, hbound⟩

/-! ### 3. Finite-Fibre Projection (`Z_q`) and Graph Preimage (`W_q`) -/

private lemma isAnalyticSet_inter_open_cmp {n : ℕ} {U V X : Set (Cn n)}
    (hX : IsAnalyticSet U X) (hVo : IsOpen V) (hVU : V ⊆ U) :
    IsAnalyticSet V (X ∩ V) := by
  refine ⟨hVo, Set.inter_subset_right, fun p hp => ?_⟩
  obtain ⟨W, hWo, hpW, _, k, f, hf, hXW⟩ := hX.2.2 p (hVU hp)
  refine ⟨W ∩ V, hWo.inter hVo, ⟨hpW, hp⟩, Set.inter_subset_right, k, f,
    fun i => (hf i).mono Set.inter_subset_left, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hz := Set.ext_iff.mp hXW z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hz
  tauto

private lemma isComplexManifoldAt_congr_open_cmp {n d : ℕ} {U X Y : Set (Cn n)}
    (hUo : IsOpen U) {p : Cn n} (hp : p ∈ U) (hXY : X ∩ U = Y ∩ U)
    (hX : IsComplexManifoldAt d X p) : IsComplexManifoldAt d Y p := by
  obtain ⟨hpX, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ := hX
  have hpY : p ∈ Y := (Set.ext_iff.mp hXY p).mp ⟨hpX, hp⟩ |>.1
  let W' : Set (Cn n) := W ∩ U
  let O' : Set (Cn d) := O ∩ φ ⁻¹' U
  refine ⟨hpY, W', O', φ, ψ, hWo.inter hUo, ⟨hpW, hp⟩,
    hφ.continuousOn.isOpen_inter_preimage hOo hUo, hφ.mono Set.inter_subset_left,
    hψ.mono Set.inter_subset_left, ?_, fun u hu => hleft u hu.1⟩
  ext z
  constructor
  · rintro ⟨u, ⟨huO, huU⟩, rfl⟩
    have hmem : φ u ∈ X ∩ W := himg ▸ ⟨u, huO, rfl⟩
    have hmemU : φ u ∈ X ∩ U := ⟨hmem.1, huU⟩
    rw [hXY] at hmemU
    exact ⟨hmemU.1, hmem.2, huU⟩
  · rintro ⟨hzY, hzW, hzU⟩
    have hmemU : z ∈ Y ∩ U := ⟨hzY, hzU⟩
    rw [← hXY] at hmemU
    have hmem : z ∈ φ '' O := himg.symm ▸ ⟨hmemU.1, hzW⟩
    obtain ⟨u, huO, rfl⟩ := hmem
    exact ⟨u, ⟨huO, hzU⟩, rfl⟩

private lemma bddAbove_hasDimNear_cmp {n : ℕ} {z₀ : Cn n} (V : SetGerm n z₀) :
    BddAbove ((fun d : ℕ => (d : WithBot ℕ)) '' {d | V.HasDimNear d}) := by
  refine ⟨(n : WithBot ℕ), ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  induction V using Quotient.inductionOn' with
  | h X =>
    have hd' : HasDimNearSet d X z₀ := (SetGerm.hasDimNear_ofSet d X).mp hd
    obtain ⟨p, -, hp_mf⟩ := hd' Set.univ isOpen_univ (Set.mem_univ z₀)
    exact WithBot.coe_le_coe.mpr hp_mf.le_ambient

private lemma dimWithBot_le_ambient_cmp {n : ℕ} {z₀ : Cn n} (V : SetGerm n z₀) :
    V.dimWithBot ≤ (n : WithBot ℕ) := by
  unfold SetGerm.dimWithBot
  by_cases hne : ((fun d : ℕ => (d : WithBot ℕ)) '' {d | V.HasDimNear d}).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨d, hd, rfl⟩
    induction V using Quotient.inductionOn' with
    | h X =>
      have hd' : HasDimNearSet d X z₀ := (SetGerm.hasDimNear_ofSet d X).mp hd
      obtain ⟨p, -, hp_mf⟩ := hd' Set.univ isOpen_univ (Set.mem_univ z₀)
      exact WithBot.coe_le_coe.mpr hp_mf.le_ambient
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact bot_le

private lemma hasDimNear_le_of_dimWithBot_eq_cmp {n q : ℕ} {z₀ : Cn n} {V : SetGerm n z₀}
    (hdim : V.dimWithBot = (q : WithBot ℕ)) :
    V.HasDimNear q ∧ ∀ d : ℕ, q < d → ¬ V.HasDimNear d := by
  have hbdd := bddAbove_hasDimNear_cmp V
  have hgt : ∀ d : ℕ, q < d → ¬ V.HasDimNear d := by
    intro d hqd hd
    have hle : (d : WithBot ℕ) ≤ V.dimWithBot := le_csSup hbdd ⟨d, hd, rfl⟩
    rw [hdim] at hle
    exact absurd (WithBot.coe_le_coe.mp hle) (not_le_of_gt hqd)
  have hq : V.HasDimNear q := by
    by_contra hnq
    cases q with
    | zero =>
      have hempty : ((fun d : ℕ => (d : WithBot ℕ)) '' {d | V.HasDimNear d}) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro _ ⟨d, hd, rfl⟩
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · exact hnq hd
        · exact hgt d hd_pos hd
      have hbot : V.dimWithBot = ⊥ := by
        unfold SetGerm.dimWithBot; rw [hempty]; exact csSup_empty
      rw [hdim] at hbot
      exact WithBot.coe_ne_bot hbot
    | succ q' =>
      have hbound : V.dimWithBot ≤ (q' : WithBot ℕ) := by
        unfold SetGerm.dimWithBot
        by_cases hne : ((fun d : ℕ => (d : WithBot ℕ)) '' {d | V.HasDimNear d}).Nonempty
        · refine csSup_le hne ?_
          rintro _ ⟨d, hd, rfl⟩
          have hd_le : d ≤ q' + 1 := by
            by_contra hbad
            exact hgt d (lt_of_not_ge hbad) hd
          have hd_ne : d ≠ q' + 1 := fun h => hnq (h ▸ hd)
          exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (lt_of_le_of_ne hd_le hd_ne))
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
          exact bot_le
      rw [hdim] at hbound
      exact Nat.not_succ_le_self q' (WithBot.coe_le_coe.mp hbound)
  exact ⟨hq, hgt⟩

private lemma setDimWithBot_eq_nat_exists_mem_cmp {k q : ℕ} {A : Set (Cn k)}
    (hAne : A.Nonempty)
    (hs : Catlin.Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot A = (q : WithBot ℕ)) :
    ∃ w ∈ A, (SetGerm.ofSet A : SetGerm k w).dimWithBot = (q : WithBot ℕ) := by
  let S : Set (WithBot ℕ) := (fun z => (SetGerm.ofSet A : SetGerm k z).dimWithBot) '' A
  have hbdd : BddAbove S := by
    refine ⟨(k : WithBot ℕ), ?_⟩
    rintro _ ⟨z, -, rfl⟩
    exact dimWithBot_le_ambient_cmp _
  have hS_ne : S.Nonempty := hAne.image _
  have hle_all : ∀ z ∈ A, (SetGerm.ofSet A : SetGerm k z).dimWithBot ≤ (q : WithBot ℕ) := by
    intro z hz
    rw [← hs]
    exact le_csSup hbdd ⟨z, hz, rfl⟩
  by_contra hnone
  push Not at hnone
  cases q with
  | zero =>
    have hbot : ∀ z ∈ A, (SetGerm.ofSet A : SetGerm k z).dimWithBot = ⊥ := by
      intro z hz
      have hle := hle_all z hz
      have hne := hnone z hz
      rcases hx : (SetGerm.ofSet A : SetGerm k z).dimWithBot with _ | d
      · rfl
      · exfalso
        rw [hx] at hle
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero (WithBot.coe_le_coe.mp hle)
        subst hd0
        exact hne hx
    have hs_le : Catlin.Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot A ≤ ⊥ := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [hbot z hz]
    rw [hs] at hs_le
    exact WithBot.coe_ne_bot (le_bot_iff.mp hs_le)
  | succ q' =>
    have hq'_ub : Catlin.Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot A ≤ (q' : WithBot ℕ) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      have hle := hle_all z hz
      have hne := hnone z hz
      rcases hx : (SetGerm.ofSet A : SetGerm k z).dimWithBot with _ | d
      · exact bot_le
      · rw [hx] at hle
        have hd1 : d ≤ q' + 1 := WithBot.coe_le_coe.mp hle
        have hdne : d ≠ q' + 1 := fun h => by
          subst h
          exact hne hx
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (lt_of_le_of_ne hd1 hdne))
    rw [hs] at hq'_ub
    exact Nat.not_succ_le_self q' (WithBot.coe_le_coe.mp hq'_ub)

private lemma finite_fibre_of_cone_analytic {n : ℕ} (hn : 1 ≤ n)
    {U X : Set (Cn n)} (hX_an : IsAnalyticSet U X)
    {r_ball C_cone ε' δ' : ℝ} (_hr_pos : 0 < r_ball) (hC_pos : 0 < C_cone)
    (hε' : 0 < ε') (_hδ' : 0 < δ')
    (hball_sub : Metric.ball (0 : Cn n) r_ball ⊆ U)
    (hcone_bd : ∀ z ∈ X ∩ Metric.ball (0 : Cn n) r_ball, ‖z‖ ≤ C_cone * ‖projFirst (n - 1) z‖)
    (hsum_le : δ' + ε' ≤ r_ball) (hcone_cyl : C_cone * δ' ≤ ε' / 2) :
    let cyl := {z : Cn n | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) δ' ∧
        projRest (n - 1) z ∈ Metric.ball (0 : Cn (n - (n - 1))) ε'}
    (∀ K ⊆ Metric.ball (0 : Cn (n - 1)) δ', IsCompact K →
        IsCompact ((X ∩ cyl) ∩ projFirst (n - 1) ⁻¹' K)) ∧
      (∀ w : Cn (n - 1), ((X ∩ cyl) ∩ projFirst (n - 1) ⁻¹' {w}).Finite) := by
  dsimp only
  let cyl : Set (Cn n) := {z | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) δ' ∧
      projRest (n - 1) z ∈ Metric.ball (0 : Cn (n - (n - 1))) ε'}
  have hcyl_sub : cyl ⊆ Metric.ball (0 : Cn n) r_ball := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖projFirst (n - 1) z‖ < δ' := by simpa using hz.1
    have h2 : ‖z ⟨n - 1, by omega⟩‖ < ε' := by
      rw [← norm_projRest_last_eq hn z]
      simpa using hz.2
    exact (norm_le_projFirst_add_last hn z).trans_lt (by linarith)
  have hprop : ∀ K ⊆ Metric.ball (0 : Cn (n - 1)) δ', IsCompact K →
      IsCompact ((X ∩ cyl) ∩ projFirst (n - 1) ⁻¹' K) := by
    intro K hK_sub hK_cpt
    let S : Set (Cn n) := (X ∩ cyl) ∩ projFirst (n - 1) ⁻¹' K
    have hS_bdd : S ⊆ Metric.closedBall (0 : Cn n) r_ball := fun z hz =>
      Metric.ball_subset_closedBall (hcyl_sub hz.1.2)
    have hS_closed : IsClosed S := by
      rw [← closure_subset_iff_isClosed]
      intro z hz_cl
      have hz_proj : projFirst (n - 1) z ∈ K := by
        have hcl_K : S ⊆ (projFirst (n := n) (n - 1)) ⁻¹' K := Set.inter_subset_right
        have hclosed_K : IsClosed ((projFirst (n := n) (n - 1)) ⁻¹' K) :=
          hK_cpt.isClosed.preimage (projFirst (n := n) (n - 1)).continuous
        exact (closure_minimal hcl_K hclosed_K hz_cl)
      have hz_rest : projRest (n - 1) z ∈ Metric.closedBall (0 : Cn (n - (n - 1))) (ε' / 2) := by
        have hsub_rest : S ⊆ (projRest (n := n) (n - 1)) ⁻¹' Metric.closedBall 0 (ε' / 2) := by
          intro y hy
          have hy_ball : y ∈ X ∩ Metric.ball (0 : Cn n) r_ball :=
            ⟨hy.1.1, hcyl_sub hy.1.2⟩
          have hy_cone := hcone_bd y hy_ball
          have hy_first : ‖projFirst (n - 1) y‖ < δ' := by
            have := hK_sub hy.2
            simpa using this
          have hy_rest : ‖projRest (n - 1) y‖ ≤ ‖y‖ :=
            Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projRest_le (Nat.sub_le n 1) y
          rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
          exact hy_rest.trans (hy_cone.trans (le_trans (mul_le_mul_of_nonneg_left hy_first.le hC_pos.le) hcone_cyl))
        have hclosed_rest : IsClosed ((projRest (n := n) (n - 1)) ⁻¹' Metric.closedBall 0 (ε' / 2)) :=
          Metric.isClosed_closedBall.preimage (projRest (n := n) (n - 1)).continuous
        exact closure_minimal hsub_rest hclosed_rest hz_cl
      have hz_cyl : z ∈ cyl := by
        refine ⟨hK_sub hz_proj, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hle : ‖projRest (n - 1) z‖ ≤ ε' / 2 := by simpa using hz_rest
        linarith
      have hz_U : z ∈ U := hball_sub (hcyl_sub hz_cyl)
      have hz_X : z ∈ X := by
        have hcl_X : z ∈ closure X ∩ U :=
          ⟨closure_mono (Set.inter_subset_left.trans Set.inter_subset_left) hz_cl, hz_U⟩
        rwa [Catlin.Standard.AnalyticGeometry.AnalyticCover.isAnalyticSet_closure_inter hX_an] at hcl_X
      exact ⟨⟨hz_X, hz_cyl⟩, hz_proj⟩
    exact (isCompact_closedBall (0 : Cn n) r_ball).of_isClosed_subset hS_closed hS_bdd
  refine ⟨hprop, fun w => ?_⟩
  by_cases hw : w ∈ Metric.ball (0 : Cn (n - 1)) δ'
  · let X_w : Set ℂ := {t ∈ Metric.ball (0 : ℂ) ε' | joinHat hn w t ∈ X}
    have hfibre_eq : (X ∩ cyl) ∩ projFirst (n - 1) ⁻¹' {w} = (joinHat hn w) '' X_w := by
      ext z
      constructor
      · rintro ⟨⟨hzX, hzc⟩, hzw⟩
        have hzw' : projFirst (n - 1) z = w := hzw
        refine ⟨z ⟨n - 1, by omega⟩, ⟨?_, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, ← norm_projRest_last_eq hn z]
          simpa using hzc.2
        · simpa [← hzw', joinHat_projFirst_last hn z] using hzX
        · simp [← hzw']
      · rintro ⟨t, ⟨htε, htX⟩, rfl⟩
        refine ⟨⟨htX, ⟨?_, ?_⟩⟩, ?_⟩
        · simpa using hw
        · rw [Metric.mem_ball, dist_zero_right, norm_projRest_last_eq hn, joinHat_last]
          simpa using htε
        · simp
    have hXw_eq_proj : X_w = (fun z : Cn n => z ⟨n - 1, by omega⟩) '' ((X ∩ cyl) ∩ projFirst (n - 1) ⁻¹' {w}) := by
      rw [hfibre_eq, ← Set.image_comp]
      ext t
      simp [Function.comp]
    have hXw_cpt : IsCompact X_w := by
      rw [hXw_eq_proj]
      exact (hprop {w} (Set.singleton_subset_iff.mpr hw) isCompact_singleton).image
        (EuclideanSpace.proj (𝕜 := ℂ) (⟨n - 1, by omega⟩ : Fin n)).continuous
    have hinterior_empty : interior X_w = ∅ := by
      by_cases hne : (interior X_w).Nonempty
      · exfalso
        obtain ⟨t₁, ht₁⟩ := hne
        have ht₁_ball : t₁ ∈ Metric.ball (0 : ℂ) ε' := (interior_subset ht₁).1
        have hcl_sub : closure (interior X_w) ∩ Metric.ball (0 : ℂ) ε' ⊆ interior X_w := by
          rintro t₀ ⟨ht₀_cl, ht₀_ball⟩
          have ht₀_Xw : t₀ ∈ X_w := hXw_cpt.isClosed.closure_subset (closure_mono interior_subset ht₀_cl)
          have hp₀_U : joinHat hn w t₀ ∈ U := by
            apply hball_sub
            apply hcyl_sub
            refine ⟨by rw [projFirst_joinHat]; exact hw, ?_⟩
            rw [Metric.mem_ball, dist_zero_right, norm_projRest_last_eq hn, joinHat_last]
            simpa using ht₀_ball
          obtain ⟨W, hWo, hp₀W, _, m, f, hf, hXW⟩ := hX_an.2.2 (joinHat hn w t₀) hp₀_U
          have hjoin_cont : Continuous (fun t : ℂ => joinHat hn w t) :=
            (joinHatCLM hn).continuous.comp (continuous_const.prodMk continuous_id)
          have hjoin_diff : Differentiable ℂ (fun t : ℂ => joinHat hn w t) :=
            (joinHatCLM hn).differentiable.comp ((differentiable_const w).prodMk differentiable_id)
          have hnhd_open : IsOpen ((fun t : ℂ => joinHat hn w t) ⁻¹' W ∩ Metric.ball (0 : ℂ) ε') :=
            (hWo.preimage hjoin_cont).inter Metric.isOpen_ball
          have ht₀_mem : t₀ ∈ (fun t : ℂ => joinHat hn w t) ⁻¹' W ∩ Metric.ball (0 : ℂ) ε' :=
            ⟨hp₀W, ht₀_ball⟩
          obtain ⟨s, hs_pos, hs_sub⟩ := Metric.isOpen_iff.mp hnhd_open t₀ ht₀_mem
          obtain ⟨t', ht'_int, ht'_ball⟩ := Metric.mem_closure_iff.mp ht₀_cl s hs_pos
          have ht'_mem : t' ∈ Metric.ball t₀ s := by simpa [Metric.mem_ball, dist_comm] using ht'_ball
          have hball_pre : IsPreconnected (Metric.ball t₀ s) := (convex_ball t₀ s).isPreconnected
          have hzero_all : ∀ i : Fin m, Set.EqOn (fun t : ℂ => f i (joinHat hn w t)) 0 (Metric.ball t₀ s) := by
            intro i
            refine Catlin.Standard.Holomorphic.differentiableOn_eqOn_zero_of_isPreconnected_of_eventuallyEq_zero
              Metric.isOpen_ball hball_pre ?_ ht'_mem ?_
            · exact (hf i).comp hjoin_diff.differentiableOn (fun t ht => (hs_sub ht).1)
            · have hnhd_t' : interior X_w ∩ Metric.ball t₀ s ∈ 𝓝 t' :=
                (isOpen_interior.inter Metric.isOpen_ball).mem_nhds ⟨ht'_int, ht'_mem⟩
              refine Filter.eventually_of_mem hnhd_t' fun t ht => ?_
              have ht_XW : joinHat hn w t ∈ X ∩ W :=
                ⟨(interior_subset ht.1).2, (hs_sub ht.2).1⟩
              rw [hXW] at ht_XW
              exact ht_XW.2 i
          have hsub_Xw : Metric.ball t₀ s ⊆ X_w := by
            intro t ht
            refine ⟨(hs_sub ht).2, ?_⟩
            have ht_XW : joinHat hn w t ∈ {z ∈ W | ∀ i, f i z = 0} :=
              ⟨(hs_sub ht).1, fun i => hzero_all i ht⟩
            rw [← hXW] at ht_XW
            exact ht_XW.1
          exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hs_pos) hsub_Xw)
        have hall : Metric.ball (0 : ℂ) ε' ⊆ interior X_w :=
          (convex_ball (0 : ℂ) ε').isPreconnected.subset_of_closure_inter_subset
            isOpen_interior ⟨t₁, ht₁_ball, ht₁⟩ hcl_sub
        let t_bad : ℂ := (((3 / 4 : ℝ) * ε') : ℝ)
        have ht_bad_norm : ‖t_bad‖ = (3 / 4 : ℝ) * ε' := by
          dsimp [t_bad]
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have ht_bad_ball : t_bad ∈ Metric.ball (0 : ℂ) ε' := by
          rw [Metric.mem_ball, dist_zero_right, ht_bad_norm]
          linarith
        have ht_bad_Xw : t_bad ∈ X_w := interior_subset (hall ht_bad_ball)
        have hz_bad : joinHat hn w t_bad ∈ X ∩ Metric.ball (0 : Cn n) r_ball := by
          refine ⟨ht_bad_Xw.2, hcyl_sub ⟨by rw [projFirst_joinHat]; exact hw, ?_⟩⟩
          rw [Metric.mem_ball, dist_zero_right, norm_projRest_last_eq hn, joinHat_last]
          simpa using ht_bad_ball
        have hbad_cone := hcone_bd (joinHat hn w t_bad) hz_bad
        have hw_norm : ‖w‖ < δ' := by simpa using hw
        have hbad_le : ‖t_bad‖ ≤ ε' / 2 := calc
          ‖t_bad‖ = ‖projRest (n - 1) (joinHat hn w t_bad)‖ := by
            rw [norm_projRest_last_eq hn, joinHat_last]
          _ ≤ ‖joinHat hn w t_bad‖ :=
            Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projRest_le (Nat.sub_le n 1) _
          _ ≤ C_cone * ‖projFirst (n - 1) (joinHat hn w t_bad)‖ := hbad_cone
          _ = C_cone * ‖w‖ := by rw [projFirst_joinHat]
          _ ≤ C_cone * δ' := mul_le_mul_of_nonneg_left hw_norm.le hC_pos.le
          _ ≤ ε' / 2 := hcone_cyl
        rw [ht_bad_norm] at hbad_le
        linarith
      · exact Set.not_nonempty_iff_eq_empty.mp hne
    have hdiscr : ∀ t₀ ∈ X_w, ∃ V ∈ 𝓝 t₀, V ∩ X_w ⊆ {t₀} := by
      intro t₀ ht₀
      have hp₀_U : joinHat hn w t₀ ∈ U := by
        apply hball_sub
        apply hcyl_sub
        refine ⟨by rw [projFirst_joinHat]; exact hw, ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_projRest_last_eq hn, joinHat_last]
        simpa using ht₀.1
      obtain ⟨W, hWo, hp₀W, _, m, f, hf, hXW⟩ := hX_an.2.2 (joinHat hn w t₀) hp₀_U
      have hjoin_cont : Continuous (fun t : ℂ => joinHat hn w t) :=
        (joinHatCLM hn).continuous.comp (continuous_const.prodMk continuous_id)
      have hjoin_diff : Differentiable ℂ (fun t : ℂ => joinHat hn w t) :=
        (joinHatCLM hn).differentiable.comp ((differentiable_const w).prodMk differentiable_id)
      have hnhd_open : IsOpen ((fun t : ℂ => joinHat hn w t) ⁻¹' W ∩ Metric.ball (0 : ℂ) ε') :=
        (hWo.preimage hjoin_cont).inter Metric.isOpen_ball
      obtain ⟨s, hs_pos, hs_sub⟩ := Metric.isOpen_iff.mp hnhd_open t₀ ⟨hp₀W, ht₀.1⟩
      have hnot_freq : ¬ (∃ᶠ t in 𝓝[≠] t₀, t ∈ X_w) := by
        intro hfreq
        have hev_all : ∀ i : Fin m, (fun t : ℂ => f i (joinHat hn w t)) =ᶠ[𝓝 t₀] 0 := by
          intro i
          have han_i : AnalyticAt ℂ (fun t : ℂ => f i (joinHat hn w t)) t₀ := by
            have hdiff_i : DifferentiableOn ℂ (fun t : ℂ => f i (joinHat hn w t)) (Metric.ball t₀ s) :=
              (hf i).comp hjoin_diff.differentiableOn (fun t ht => (hs_sub ht).1)
            exact hdiff_i.analyticOnNhd Metric.isOpen_ball t₀ (Metric.mem_ball_self hs_pos)
          change ∀ᶠ t in 𝓝 t₀, f i (joinHat hn w t) = 0
          rw [← AnalyticAt.frequently_zero_iff_eventually_zero han_i]
          have hball_nw : Metric.ball t₀ s ∈ 𝓝[≠] t₀ :=
            nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hs_pos)
          refine (hfreq.and_eventually hball_nw).mono fun t ⟨htXw, hts⟩ => ?_
          have ht_XW : joinHat hn w t ∈ X ∩ W := ⟨htXw.2, (hs_sub hts).1⟩
          rw [hXW] at ht_XW
          exact ht_XW.2 i
        have hev_fin : ∀ᶠ t in 𝓝 t₀, ∀ i : Fin m, f i (joinHat hn w t) = 0 :=
          Filter.eventually_all.mpr hev_all
        have hev_Xw : ∀ᶠ t in 𝓝 t₀, t ∈ X_w := by
          refine (hev_fin.and (Metric.ball_mem_nhds t₀ hs_pos)).mono fun t ⟨hzero, hts⟩ => ?_
          refine ⟨(hs_sub hts).2, ?_⟩
          have ht_XW : joinHat hn w t ∈ {z ∈ W | ∀ i, f i z = 0} := ⟨(hs_sub hts).1, hzero⟩
          rw [← hXW] at ht_XW
          exact ht_XW.1
        have ht₀_int : t₀ ∈ interior X_w := mem_interior_iff_mem_nhds.mpr hev_Xw
        rw [hinterior_empty] at ht₀_int
        exact ht₀_int
      rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hnot_freq
      exact ⟨{t | t ≠ t₀ → t ∉ X_w}, hnot_freq, fun t ⟨htV, htXw⟩ => by_contra fun hne => htV hne htXw⟩
    choose V_nhd hV_nhd hV_sub using hdiscr
    obtain ⟨t_fin, ht_cov⟩ := hXw_cpt.elim_nhds_subcover' V_nhd hV_nhd
    have hXw_sub : X_w ⊆ ↑(t_fin.image Subtype.val) := by
      intro t ht
      have hcov := ht_cov ht
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_image] at hcov ⊢
      obtain ⟨⟨t₀, ht₀_Xw⟩, ht₀_mem, htV⟩ := hcov
      have hteq : t = t₀ := hV_sub t₀ ht₀_Xw ⟨htV, ht⟩
      exact ⟨⟨t₀, ht₀_Xw⟩, ht₀_mem, hteq.symm⟩
    have hXw_fin : X_w.Finite := (t_fin.image Subtype.val).finite_toSet.subset hXw_sub
    rw [hfibre_eq]
    exact hXw_fin.image _
  · have hemp : (X ∩ cyl) ∩ projFirst (n - 1) ⁻¹' {w} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hzc hzw
      apply hw
      rw [← hzw]
      exact hzc.2.1
    rw [hemp]
    exact Set.finite_empty

private lemma step3_projection {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q ≤ n - 1)
    {V : SetGerm0 n} (hPure : (V.purePart q).IsPureVarietyGerm q) (cd : CoverData n q V)
    (hL_cone : ((LinearMap.ker (projFirst (n - 1)).toLinearMap : Submodule ℂ (Cn n)) : Set (Cn n)) ∩
        tangentCone (V.purePart q) ⊆ {(0 : Cn n)}) :
    ∃ (δ' : ℝ) (Z_q : Set (Cn (n - 1))),
      0 < δ' ∧ IsAnalyticSet (Metric.ball (0 : Cn (n - 1)) δ') Z_q ∧
      (0 : Cn (n - 1)) ∈ Z_q ∧
      (SetGerm.ofSet Z_q : SetGerm (n - 1) 0).IsVarietyGerm q ∧
      ∃ (r_ball ε' : ℝ), 0 < r_ball ∧ 0 < ε' ∧
        Metric.ball (0 : Cn n) r_ball ⊆
          cylinderSet (polydisc cd.r') (polydisc cd.r'') ∧
        (∀ z ∈ cd.repVq ∩ {z : Cn n | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) δ' ∧
            projRest (n - 1) z ∈ Metric.ball (0 : Cn (n - (n - 1))) ε'},
          projFirst (n - 1) z ∈ Z_q) := by
  have hn : 1 ≤ n := by omega
  let X : Set (Cn n) := cd.repVq
  let U_cd : Set (Cn n) := cylinderSet (polydisc cd.r') (polydisc cd.r'')
  have hX_an : IsAnalyticSet U_cd X := cd.isAnalytic_repVq
  have h0_X : (0 : Cn n) ∈ X := by
    have h0_mem : (0 : Cn n) ∈ ({0} : Set (Cn n)) := Set.mem_singleton 0
    rw [← cd.fiber_zero] at h0_mem
    exact h0_mem.1
  obtain ⟨C_c, ρ_c, hCc_pos, hρc_pos, hcone_bd, -, -⟩ :=
    coneEstimate.{0}.2.2.2.1 cd.germ_repVq _ (projFirst (n - 1)).toLinearMap rfl hL_cone
  have hdim_pure : (V.purePart q).dimWithBot = (q : WithBot ℕ) := hPure.1.2
  have hnot_dim := (hasDimNear_le_of_dimWithBot_eq_cmp hdim_pure).2
  have hbad_exists : ∀ d : ℕ, ∃ U_d : Set (Cn n), IsOpen U_d ∧ (0 : Cn n) ∈ U_d ∧
      (q < d → ∀ p ∈ X ∩ U_d, ¬ IsComplexManifoldAt d X p) := by
    intro d
    by_cases hqd : q < d
    · have hnot := hnot_dim d hqd
      rw [← cd.germ_repVq, SetGerm.hasDimNear_ofSet] at hnot
      change ¬ ∀ U : Set (Cn n), IsOpen U → (0 : Cn n) ∈ U → ∃ p ∈ X ∩ U, IsComplexManifoldAt d X p at hnot
      push Not at hnot
      obtain ⟨U_d, hUdo, h0Ud, hno⟩ := hnot
      exact ⟨U_d, hUdo, h0Ud, fun _ p hp => hno p hp⟩
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun h => False.elim (hqd h)⟩
  choose U_d hUdo h0Ud hno_mf using hbad_exists
  let W_dim : Set (Cn n) := ⋂ d : Fin (n + 1), U_d d.val
  have hW_dim_open : IsOpen W_dim := isOpen_iInter_of_finite fun d => hUdo d.val
  have h0_Wdim : (0 : Cn n) ∈ W_dim := Set.mem_iInter.mpr fun d => h0Ud d.val
  have hWdim_no : ∀ p ∈ X ∩ W_dim, ∀ d : ℕ, q < d → ¬ IsComplexManifoldAt d X p := by
    intro p hp d hqd hp_mf
    by_cases hdn : d ≤ n
    · have hp_Ud : p ∈ U_d d := (Set.mem_iInter.mp hp.2) ⟨d, by omega⟩
      exact hno_mf d hqd p ⟨hp.1, hp_Ud⟩ hp_mf
    · exact hdn hp_mf.le_ambient
  have h0_Ucd : (0 : Cn n) ∈ U_cd := by
    refine ⟨?_, ?_⟩
    · intro i; simpa [projFirst] using cd.hr'_pos i
    · intro j; simpa [projRest] using cd.hr''_pos j
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp (hX_an.1.inter hW_dim_open) 0 ⟨h0_Ucd, h0_Wdim⟩
  let r_ball : ℝ := min r₁ ρ_c
  have hr_pos : 0 < r_ball := lt_min hr₁_pos hρc_pos
  have hball_Ucd : Metric.ball (0 : Cn n) r_ball ⊆ U_cd := fun z hz =>
    (hr₁_sub (Metric.ball_subset_ball (min_le_left r₁ ρ_c) hz)).1
  have hball_Wdim : Metric.ball (0 : Cn n) r_ball ⊆ W_dim := fun z hz =>
    (hr₁_sub (Metric.ball_subset_ball (min_le_left r₁ ρ_c) hz)).2
  have hcone_r : ∀ z ∈ X ∩ Metric.ball (0 : Cn n) r_ball, ‖z‖ ≤ C_c * ‖projFirst (n - 1) z‖ :=
    fun z hz => hcone_bd z ⟨hz.1, Metric.ball_subset_ball (min_le_right r₁ ρ_c) hz.2⟩
  let ε' : ℝ := r_ball / 2
  let δ' : ℝ := r_ball / (4 * max C_c 1)
  have hε'_pos : 0 < ε' := half_pos hr_pos
  have hδ'_pos : 0 < δ' := by
    have hden : 0 < 4 * max C_c 1 := by positivity
    exact div_pos hr_pos hden
  let δ_k : ℕ → ℝ := fun k => δ' / ((k + 1 : ℕ) : ℝ)
  let ε_k : ℕ → ℝ := fun k => ε' / ((k + 1 : ℕ) : ℝ)
  let cyl_k : ℕ → Set (Cn n) := fun k =>
    {z : Cn n | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) (δ_k k) ∧
      projRest (n - 1) z ∈ Metric.ball (0 : Cn (n - (n - 1))) (ε_k k)}
  let X_k : ℕ → Set (Cn n) := fun k => X ∩ cyl_k k
  let Z_q_k : ℕ → Set (Cn (n - 1)) := fun k => projFirst (n - 1) '' X_k k
  have hδ_k_pos : ∀ k, 0 < δ_k k := fun k => div_pos hδ'_pos (by positivity)
  have hε_k_pos : ∀ k, 0 < ε_k k := fun k => div_pos hε'_pos (by positivity)
  have hsum_k : ∀ k, δ_k k + ε_k k ≤ r_ball := by
    intro k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hmax1 : 1 ≤ max C_c 1 := le_max_right C_c 1
    have hδ_le : δ' ≤ r_ball / 4 := by
      dsimp [δ']
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
      rw [inv_le_inv₀ (by positivity) (by norm_num)]
      linarith
    have hnum : δ' + ε' ≤ r_ball := by dsimp [ε']; linarith
    have hdk_le : δ_k k ≤ δ' := div_le_self hδ'_pos.le hk1
    have hek_le : ε_k k ≤ ε' := div_le_self hε'_pos.le hk1
    linarith
  have hcone_cyl_k : ∀ k, C_c * δ_k k ≤ ε_k k / 2 := by
    intro k
    have hmaxC : C_c ≤ max C_c 1 := le_max_left C_c 1
    have hmax_pos : 0 < max C_c 1 := lt_of_lt_of_le zero_lt_one (le_max_right C_c 1)
    have hCc_δ : C_c * δ' ≤ ε' / 2 := by
      dsimp [δ', ε']
      calc C_c * (r_ball / (4 * max C_c 1))
          = (C_c / max C_c 1) * (r_ball / 4) := by ring
        _ ≤ 1 * (r_ball / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (div_le_one hmax_pos).mpr hmaxC
        _ = (r_ball / 2) / 2 := by ring
    dsimp [δ_k, ε_k]
    calc C_c * (δ' / ((k + 1 : ℕ) : ℝ))
        = (C_c * δ') / ((k + 1 : ℕ) : ℝ) := by ring
      _ ≤ (ε' / 2) / ((k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hCc_δ (by positivity)
      _ = (ε' / ((k + 1 : ℕ) : ℝ)) / 2 := by ring
  have hcyl_open : ∀ k, IsOpen (cyl_k k) := fun k =>
    (Metric.isOpen_ball.preimage (projFirst (n - 1)).continuous).inter
      (Metric.isOpen_ball.preimage (projRest (n - 1)).continuous)
  have hcyl_sub_ball : ∀ k, cyl_k k ⊆ Metric.ball (0 : Cn n) r_ball := by
    intro k z hz
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖projFirst (n - 1) z‖ < δ_k k := by simpa using hz.1
    have h2 : ‖z ⟨n - 1, by omega⟩‖ < ε_k k := by
      rw [← norm_projRest_last_eq hn z]; simpa using hz.2
    exact (norm_le_projFirst_add_last hn z).trans_lt (by linarith [hsum_k k])
  have h0_cyl : ∀ k, (0 : Cn n) ∈ cyl_k k := fun k => by
    refine ⟨?_, ?_⟩ <;> simp [Metric.mem_ball, hδ_k_pos k, hε_k_pos k]
  have h0_Xk : ∀ k, (0 : Cn n) ∈ X_k k := fun k => ⟨h0_X, h0_cyl k⟩
  have h0_Zqk : ∀ k, (0 : Cn (n - 1)) ∈ Z_q_k k := fun k =>
    ⟨0, h0_Xk k, map_zero _⟩
  have hXk_an : ∀ k, IsAnalyticSet (cyl_k k) (X_k k) := fun k =>
    isAnalyticSet_inter_open_cmp hX_an (hcyl_open k) ((hcyl_sub_ball k).trans hball_Ucd)
  have hfmi_k : ∀ k,
      IsAnalyticSet (Metric.ball (0 : Cn (n - 1)) (δ_k k)) (Z_q_k k) ∧
      Catlin.Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot (Z_q_k k) = (q : WithBot ℕ) := by
    intro k
    obtain ⟨hprop_k, hfin_k⟩ := finite_fibre_of_cone_analytic hn hX_an hr_pos hCc_pos
      (hε_k_pos k) (hδ_k_pos k) hball_Ucd hcone_r (hsum_k k) (hcone_cyl_k k)
    have hZ_an := Catlin.Cited.finiteMapImage_isAnalyticSet (Nat.sub_le n 1)
      Metric.isOpen_ball Metric.isOpen_ball (hXk_an k) hprop_k hfin_k
    have hZ_dim := Catlin.Cited.finiteMapImage_setDim (Nat.sub_le n 1)
      Metric.isOpen_ball Metric.isOpen_ball (hXk_an k) hprop_k hfin_k (hXk_an k) Set.Subset.rfl
    have hXk0_eq : (SetGerm.ofSet (X_k k) : SetGerm n 0) = V.purePart q := by
      rw [← cd.germ_repVq, SetGerm.ofSet_eq_iff_nhd]
      exact ⟨cyl_k k, hcyl_open k, h0_cyl k, by ext z; simp [X_k, X]⟩
    have hXk0_dim : (SetGerm.ofSet (X_k k) : SetGerm n 0).dimWithBot = (q : WithBot ℕ) := by
      rw [hXk0_eq, hdim_pure]
    have hXk_le : ∀ z ∈ X_k k, (SetGerm.ofSet (X_k k) : SetGerm n z).dimWithBot ≤ (q : WithBot ℕ) := by
      intro z hz
      unfold SetGerm.dimWithBot
      by_cases hne : ((fun d : ℕ => (d : WithBot ℕ)) ''
          {d | (SetGerm.ofSet (X_k k) : SetGerm n z).HasDimNear d}).Nonempty
      · refine csSup_le hne ?_
        rintro _ ⟨d, hd, rfl⟩
        by_contra hbad
        have hqd : q < d := WithBot.coe_lt_coe.mp (lt_of_not_ge hbad)
        have hd' : HasDimNearSet d (X_k k) z := (SetGerm.hasDimNear_ofSet d (X_k k)).mp hd
        obtain ⟨p, ⟨hpXk, hpcyl⟩, hp_mf⟩ := hd' (cyl_k k) (hcyl_open k) hz.2
        have hp_mfX : IsComplexManifoldAt d X p := isComplexManifoldAt_congr_open_cmp (hcyl_open k) hpcyl
          (by ext y; simp [X_k]) hp_mf
        exact hWdim_no p ⟨hpXk.1, hball_Wdim (hcyl_sub_ball k hpcyl)⟩ d hqd hp_mfX
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
        exact bot_le
    have hXk_sdim : Catlin.Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot (X_k k) =
        (q : WithBot ℕ) := by
      apply le_antisymm
      · refine csSup_le (Set.Nonempty.image _ ⟨0, h0_Xk k⟩) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hXk_le z hz
      · rw [← hXk0_dim]
        refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨0, h0_Xk k, rfl⟩
        rintro _ ⟨z, -, rfl⟩
        exact dimWithBot_le_ambient_cmp _
    rw [hXk_sdim] at hZ_dim
    exact ⟨hZ_an, hZ_dim⟩
  have hZq_split : ∀ k, Z_q_k k = Z_q_k 0 ∩ Metric.ball (0 : Cn (n - 1)) (δ_k k) := by
    intro k
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hdk0 : δ_k k ≤ δ_k 0 := by dsimp [δ_k]; simpa using div_le_self hδ'_pos.le hk1
      have hek0 : ε_k k ≤ ε_k 0 := by dsimp [ε_k]; simpa using div_le_self hε'_pos.le hk1
      refine ⟨⟨z, ⟨hz.1, Metric.ball_subset_ball hdk0 hz.2.1,
        Metric.ball_subset_ball hek0 hz.2.2⟩, rfl⟩, hz.2.1⟩
    · rintro ⟨⟨z, hz, rfl⟩, hw⟩
      have hz_ball : z ∈ X ∩ Metric.ball (0 : Cn n) r_ball := ⟨hz.1, hcyl_sub_ball 0 hz.2⟩
      have hcone := hcone_r z hz_ball
      have hfirst : ‖projFirst (n - 1) z‖ < δ_k k := by simpa using hw
      have hrest : ‖projRest (n - 1) z‖ < ε_k k := by
        have h1 := Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projRest_le (Nat.sub_le n 1) z
        have h2 := h1.trans_lt (hcone.trans_lt (lt_of_lt_of_le
          (mul_lt_mul_of_pos_left hfirst hCc_pos) (hcone_cyl_k k)))
        linarith [hε_k_pos k]
      exact ⟨z, ⟨hz.1, hw, by simpa [Metric.mem_ball, dist_zero_right] using hrest⟩, rfl⟩
  let Z_q : Set (Cn (n - 1)) := Z_q_k 0
  have hZq_an : IsAnalyticSet (Metric.ball (0 : Cn (n - 1)) δ') Z_q := by
    simpa [Z_q, δ_k] using (hfmi_k 0).1
  have hZq_sdim : Catlin.Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot Z_q =
      (q : WithBot ℕ) := (hfmi_k 0).2
  have h0_Zq : (0 : Cn (n - 1)) ∈ Z_q := h0_Zqk 0
  have hZq_germ_an : (SetGerm.ofSet Z_q : SetGerm (n - 1) 0).IsAnalyticGerm :=
    ⟨Metric.ball 0 δ', Z_q, by simp [hδ'_pos], hZq_an, rfl⟩
  have hZq_le : (SetGerm.ofSet Z_q : SetGerm (n - 1) 0).dimWithBot ≤ (q : WithBot ℕ) := by
    rw [← hZq_sdim]
    refine le_csSup ⟨((n - 1 : ℕ) : WithBot ℕ), ?_⟩ ⟨0, h0_Zq, rfl⟩
    rintro _ ⟨w, -, rfl⟩
    exact dimWithBot_le_ambient_cmp _
  have hZq_hasDim : (SetGerm.ofSet Z_q : SetGerm (n - 1) 0).HasDimNear q := by
    rw [SetGerm.hasDimNear_ofSet]
    intro U hUo h0U
    obtain ⟨r_u, hr_u_pos, hr_u_sub⟩ := Metric.isOpen_iff.mp hUo 0 h0U
    obtain ⟨k, hk⟩ := exists_nat_gt (δ' / r_u)
    have hdk_lt : δ_k k < r_u := by
      dsimp [δ_k]
      rw [div_lt_iff₀ (by positivity)]
      have hk1 : δ' / r_u < ((k + 1 : ℕ) : ℝ) := by
        have hk' : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        exact hk.trans hk'
      rw [div_lt_iff₀ hr_u_pos] at hk1
      linarith
    have hball_k_sub : Metric.ball (0 : Cn (n - 1)) (δ_k k) ⊆ U :=
      fun w hw => hr_u_sub (Metric.ball_subset_ball hdk_lt.le hw)
    obtain ⟨w, hw_Zqk, hw_dim⟩ :=
      setDimWithBot_eq_nat_exists_mem_cmp ⟨0, h0_Zqk k⟩ (hfmi_k k).2
    have hw_hasDim := (hasDimNear_le_of_dimWithBot_eq_cmp hw_dim).1
    rw [SetGerm.hasDimNear_ofSet] at hw_hasDim
    have hw_ball : w ∈ Metric.ball (0 : Cn (n - 1)) (δ_k k) := by
      have hmem := (Set.ext_iff.mp (hZq_split k) w).mp hw_Zqk
      exact hmem.2
    obtain ⟨p, ⟨hp_Zqk, hp_ball⟩, hp_mf⟩ :=
      hw_hasDim (Metric.ball 0 (δ_k k)) Metric.isOpen_ball hw_ball
    have hp_mfZ : IsComplexManifoldAt q Z_q p := isComplexManifoldAt_congr_open_cmp
      Metric.isOpen_ball hp_ball (by
        rw [hZq_split k, Set.inter_assoc, Set.inter_self]) hp_mf
    have hp_Zq : p ∈ Z_q := ((Set.ext_iff.mp (hZq_split k) p).mp hp_Zqk).1
    exact ⟨p, ⟨hp_Zq, hball_k_sub hp_ball⟩, hp_mfZ⟩
  have hZq_ge : (q : WithBot ℕ) ≤ (SetGerm.ofSet Z_q : SetGerm (n - 1) 0).dimWithBot :=
    le_csSup (bddAbove_hasDimNear_cmp _) ⟨q, hZq_hasDim, rfl⟩
  have hZq_var : (SetGerm.ofSet Z_q : SetGerm (n - 1) 0).IsVarietyGerm q :=
    ⟨hZq_germ_an, le_antisymm hZq_le hZq_ge⟩
  refine ⟨δ', Z_q, hδ'_pos, hZq_an, h0_Zq, hZq_var,
    r_ball, ε', hr_pos, hε'_pos, hball_Ucd, fun z hz => ?_⟩
  exact ⟨z, ⟨hz.1, by simpa [δ_k] using hz.2.1, by simpa [ε_k] using hz.2.2⟩, rfl⟩

private lemma isVarietyGerm_eq_point_cmp {n q : ℕ} {z₁ z₂ : Cn n} (hz : z₁ = z₂)
    {V : SetGerm n z₁} (hV : V.IsVarietyGerm q) {X : Set (Cn n)} (hX : V = SetGerm.ofSet X) :
    (SetGerm.ofSet X : SetGerm n z₂).IsVarietyGerm q := by
  subst hz
  rw [← hX]
  exact hV

private lemma step4_Wq {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q ≤ n - 1)
    {h₀_fn : Cn n → ℂ} {ε_g σ_g : ℝ} {φ : Cn (n - 1) → ℂ}
    (_hε_g : 0 < ε_g) (hσ_g : 0 < σ_g)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : Cn (n - 1)) σ_g))
    (hφ_maps : Set.MapsTo φ (Metric.ball (0 : Cn (n - 1)) σ_g) (Metric.ball (0 : ℂ) ε_g))
    (hφ0 : φ 0 = 0)
    (hiff : ∀ z_hat ∈ Metric.ball (0 : Cn (n - 1)) σ_g, ∀ z_n ∈ Metric.ball (0 : ℂ) ε_g,
      h₀_fn (joinHat (by omega) z_hat z_n) = 0 ↔ z_n = φ z_hat)
    {δ' : ℝ} {Z_q : Set (Cn (n - 1))}
    (hδ' : 0 < δ') (hZq_var : (SetGerm.ofSet Z_q : SetGerm (n - 1) 0).IsVarietyGerm q) :
    let hn : 1 ≤ n := by omega
    let W_q_set : Set (Cn n) :=
      {z : Cn n | projFirst (n - 1) z ∈ Z_q ∩ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g) ∧
        z ⟨n - 1, by omega⟩ = φ (projFirst (n - 1) z)}
    (SetGerm.ofSet W_q_set : SetGerm0 n).IsVarietyGerm q ∧
    (∀ z ∈ W_q_set, h₀_fn z = 0) ∧
    (∀ w ∈ Z_q ∩ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g),
      joinHat hn w (φ w) ∈ W_q_set) := by
  have hn : 1 ≤ n := by omega
  let W_q_set : Set (Cn n) :=
    {z : Cn n | projFirst (n - 1) z ∈ Z_q ∩ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g) ∧
      z ⟨n - 1, by omega⟩ = φ (projFirst (n - 1) z)}
  let ι : Cn (n - 1) →L[ℂ] Cn n :=
    (joinHatCLM hn).comp (ContinuousLinearMap.inl ℂ (Cn (n - 1)) ℂ)
  have hι_apply : ∀ w : Cn (n - 1), ι w = joinHat hn w 0 := fun _ => rfl
  have hι_inj : Function.Injective ι := by
    intro w₁ w₂ h
    have := congrArg (projFirst (n - 1)) h
    simpa [hι_apply] using this
  let Z_q_emb : SetGerm0 n := SetGerm.ofSet (ι '' Z_q)
  have hZq_emb_var : Z_q_emb.IsVarietyGerm q := by
    have hι0 : ι 0 = 0 := map_zero ι
    have hvar := (Catlin.Standard.AnalyticGeometry.AnalyticGerms.isVarietyGerm_mapLinearEmbed_iff
      ι hι_inj (SetGerm.ofSet Z_q : SetGerm (n - 1) 0)).mpr hZq_var
    exact isVarietyGerm_eq_point_cmp hι0 hvar
      (Catlin.Standard.AnalyticGeometry.AnalyticGerms.mapLinearEmbed_ofSet ι hι_inj Z_q)
  let Φ : Cn n → Cn n := fun z =>
    joinHat hn (projFirst (n - 1) z) (z ⟨n - 1, by omega⟩ + φ (projFirst (n - 1) z))
  let Ψ : Cn n → Cn n := fun z =>
    joinHat hn (projFirst (n - 1) z) (z ⟨n - 1, by omega⟩ - φ (projFirst (n - 1) z))
  let U_g : Set (Cn n) := {z : Cn n | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) σ_g}
  have hUg_open : IsOpen U_g := Metric.isOpen_ball.preimage (projFirst (n - 1)).continuous
  have h0_Ug : (0 : Cn n) ∈ U_g := by simp [U_g, hσ_g]
  have hΦ_diff : DifferentiableOn ℂ Φ U_g := by
    have hcomp : DifferentiableOn ℂ (fun z : Cn n =>
        (projFirst (n - 1) z, z ⟨n - 1, by omega⟩ + φ (projFirst (n - 1) z))) U_g :=
      (projFirst (n - 1)).differentiable.differentiableOn.prodMk
        (((EuclideanSpace.proj (𝕜 := ℂ) (⟨n - 1, by omega⟩ : Fin n)).differentiable.differentiableOn).add
          (hφ_diff.comp (projFirst (n - 1)).differentiable.differentiableOn (fun _ hz => hz)))
    exact (joinHatCLM hn).differentiable.comp_differentiableOn hcomp
  have hΨ_diff : DifferentiableOn ℂ Ψ U_g := by
    have hcomp : DifferentiableOn ℂ (fun z : Cn n =>
        (projFirst (n - 1) z, z ⟨n - 1, by omega⟩ - φ (projFirst (n - 1) z))) U_g :=
      (projFirst (n - 1)).differentiable.differentiableOn.prodMk
        (((EuclideanSpace.proj (𝕜 := ℂ) (⟨n - 1, by omega⟩ : Fin n)).differentiable.differentiableOn).sub
          (hφ_diff.comp (projFirst (n - 1)).differentiable.differentiableOn (fun _ hz => hz)))
    exact (joinHatCLM hn).differentiable.comp_differentiableOn hcomp
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hφ0]
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hφ0]
  have hleft_id : ∀ z ∈ U_g, Ψ (Φ z) = z := by
    intro z _
    dsimp [Ψ, Φ]
    simp
  have hright_id : ∀ z ∈ U_g, Φ (Ψ z) = z := by
    intro z _
    dsimp [Ψ, Φ]
    simp
  have hbiholo : Catlin.Standard.AnalyticGeometry.AnalyticGerms.IsLocalBiholo n U_g U_g 0 0 Φ Ψ :=
    { isOpen_left := hUg_open
      isOpen_right := hUg_open
      mem_left := h0_Ug
      mem_right := h0_Ug
      holo_fwd := hΦ_diff
      holo_bwd := hΨ_diff
      map_pt := hΦ0
      inv_pt := hΨ0
      left_inv := Filter.eventually_of_mem (hUg_open.mem_nhds h0_Ug) hleft_id
      right_inv := Filter.eventually_of_mem (hUg_open.mem_nhds h0_Ug) hright_id }
  have hΨ_cont : ContinuousAt Ψ 0 := hΨ_diff.continuousOn.continuousAt (hUg_open.mem_nhds h0_Ug)
  let W_q_comap : SetGerm0 n :=
    Catlin.Standard.AnalyticGeometry.AnalyticGerms.comapGerm Ψ hΨ_cont hΨ0 Z_q_emb
  have hWq_comap_var : W_q_comap.IsVarietyGerm q :=
    (Catlin.Cited.analyticGerms_biholo_isVariety hbiholo Z_q_emb).mpr hZq_emb_var
  have hWq_eq : (SetGerm.ofSet W_q_set : SetGerm0 n) = W_q_comap := by
    dsimp [W_q_comap, Z_q_emb]
    rw [SetGerm.ofSet_eq_iff_nhd]
    let U_W : Set (Cn n) := {z : Cn n | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g)}
    have hUW_open : IsOpen U_W := Metric.isOpen_ball.preimage (projFirst (n - 1)).continuous
    have h0_UW : (0 : Cn n) ∈ U_W := by simp [U_W, hδ', hσ_g]
    refine ⟨U_W, hUW_open, h0_UW, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨⟨⟨hzZq, hzball⟩, hzφ⟩, hzUW⟩
      refine ⟨⟨projFirst (n - 1) z, hzZq, ?_⟩, hzUW⟩
      rw [hι_apply]
      dsimp [Ψ]
      rw [hzφ, sub_self]
    · rintro ⟨⟨w, hwZq, hw_eq⟩, hzUW⟩
      have hfirst : projFirst (n - 1) z = w := by
        have := congrArg (projFirst (n - 1)) hw_eq
        simpa [hι_apply, Ψ] using this.symm
      have hlast : z ⟨n - 1, by omega⟩ = φ (projFirst (n - 1) z) := by
        have := congrArg (fun x : Cn n => x ⟨n - 1, by omega⟩) hw_eq
        simpa [hι_apply, Ψ, sub_eq_zero] using this.symm
      exact ⟨⟨⟨hfirst ▸ hwZq, hzUW⟩, hlast⟩, hzUW⟩
  refine ⟨hWq_eq ▸ hWq_comap_var, ?_, ?_⟩
  · intro z hz
    have hz_ball : projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) σ_g :=
      Metric.ball_subset_ball (min_le_right δ' σ_g) hz.1.2
    have hzn_ball : z ⟨n - 1, by omega⟩ ∈ Metric.ball (0 : ℂ) ε_g := by
      rw [hz.2]; exact hφ_maps hz_ball
    rw [← joinHat_projFirst_last hn z, hiff _ hz_ball _ hzn_ball]
    exact hz.2
  · intro w hw
    exact ⟨by simpa using hw, by simp⟩

/-! ### 4. Branch Modification (`W`-Sheet) and Ideal Order Transfer (Steps 6–13) -/

private lemma joinHat_projFirst_lt {n : ℕ} (hn : 1 ≤ n) (z : Cn n) (c : ℂ)
    (k : Fin n) (hk : k.val < n - 1) :
    joinHat hn (projFirst (n - 1) z) c k = z k := by
  have hkn : k.val < n := k.isLt
  simp [joinHat, projFirst, hk]

private lemma differentiableOn_joinTU {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {t : E → Cn (q - 1)} {s : E → ℂ} {u : E → Cn (n - q)}
    (ht : DifferentiableOn ℂ t S) (hs : DifferentiableOn ℂ s S) (hu : DifferentiableOn ℂ u S) :
    DifferentiableOn ℂ (fun x => joinTU (t x) (s x) (u x)) S := by
  let eCn := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)
  have hcoord : ∀ k : Fin n, DifferentiableOn ℂ (fun x => joinTU (t x) (s x) (u x) k) S := by
    intro k
    by_cases hk1 : k.val < q - 1
    · refine ((EuclideanSpace.proj (𝕜 := ℂ) (⟨k.val, hk1⟩ : Fin (q - 1))).differentiable.comp_differentiableOn ht).congr
        fun x _ => ?_
      simp [joinTU, hq1, hqn, hk1]
    · by_cases hk2 : k.val = q - 1
      · refine hs.congr fun x _ => ?_
        simp [joinTU, hq1, hqn, hk2]
      · refine ((EuclideanSpace.proj (𝕜 := ℂ) (⟨k.val - q, by omega⟩ : Fin (n - q))).differentiable.comp_differentiableOn hu).congr
          fun x _ => ?_
        simp [joinTU, hq1, hqn, hk1, hk2]
  exact eCn.symm.differentiable.comp_differentiableOn (differentiableOn_pi.mpr hcoord)

private lemma joinTU_smul_all {n q : ℕ} (c : ℂ) (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    joinTU (c • t) (c * s) (c • u) = c • joinTU t s u := by
  apply Cn.ext
  intro k
  dsimp [joinTU]
  split_ifs <;> simp

private lemma joinTU_coord_lt_cmp {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) (i : Fin (q - 1)) :
    joinTU t s u ⟨i.val, by omega⟩ = t i := by
  have hi : i.val < q - 1 := i.isLt
  simp [joinTU, hq1, hqn, hi]

private lemma joinTU_coord_q_cmp {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    joinTU t s u ⟨q - 1, by omega⟩ = s := by
  simp [joinTU, hq1, hqn]

private lemma joinTU_coord_gt_cmp {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) (l : Fin (n - q)) :
    joinTU t s u ⟨q + l.val, by omega⟩ = u l := by
  have h1 : ¬ (q + l.val < q - 1) := by omega
  have h2 : ¬ (q + l.val = q - 1) := by omega
  have hsub : q + l.val - q = l.val := by omega
  simp [joinTU, hq1, hqn, h1, h2, hsub]

private lemma smoothNear_of_differentiableOn_ball_cmp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {δ : ℝ} (hδ : 0 < δ) {f : ℂ → F} (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) :
    SmoothNear f 0 := by
  have han : AnalyticAt ℂ f 0 := hf.analyticAt (Metric.ball_mem_nhds 0 hδ)
  have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) f 0 :=
    (han.restrictScalars : AnalyticAt ℝ f 0).contDiffAt
  obtain ⟨U, hU_nhds, hU_cd⟩ := hcd.contDiffOn le_top (fun _ => rfl)
  obtain ⟨V, hVU, hVo, h0V⟩ := mem_nhds_iff.mp hU_nhds
  exact ⟨V, hVo, h0V, hU_cd.mono hVU⟩

private lemma smoothNear_of_differentiable_cmp {n : ℕ} {f : Cn n → ℂ} (hf : Differentiable ℂ f) :
    SmoothNear f 0 := by
  have hAnℂ := Catlin.Standard.Holomorphic.differentiableOn_analyticOnNhd_finDim
    isOpen_univ hf.differentiableOn
  have hAnℝ : AnalyticOnNhd ℝ f Set.univ := fun x hx =>
    (hAnℂ x hx).restrictScalars
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ 0, hAnℝ.contDiffOn uniqueDiffOn_univ⟩

private lemma ord_eq_of_coord_pow_bound_cmp {n : ℕ} {γ : ℂ → Cn n} {δ C : ℝ} {e : ℕ}
    (hδ : 0 < δ) (_hC : 0 ≤ C) (h_holo : DifferentiableOn ℂ γ (disc δ))
    (idx : Fin n) (h_coord : ∀ ζ ∈ disc δ, γ ζ idx = ζ ^ e)
    (h_bd : ∀ ζ ∈ disc δ, ‖γ ζ‖ ≤ C * ‖ζ‖ ^ e) :
    ord γ = (e : ℕ∞) := by
  have hsmooth : ∀ i : Fin n, SmoothNear (fun ζ => γ ζ i) 0 := fun i =>
    smoothNear_of_differentiableOn_ball_cmp hδ
      ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn h_holo)
  have h_le : ord γ ≤ (e : ℕ∞) := by
    rw [ord_cn_eq]
    refine (iInf_le (fun i => ordScalar fun ζ => γ ζ i) idx).trans_eq ?_
    have hev : (fun ζ => γ ζ idx) =ᶠ[𝓝 (0 : ℂ)] fun ζ => ζ ^ e :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) h_coord
    rw [ordScalar_congr_of_eventuallyEq hev]
    exact ord_pow e
  have h_ge : (e : ℕ∞) ≤ ord γ := by
    rw [ord_cn_eq]
    refine le_iInf fun i => ?_
    change (e : ℕ∞) ≤ ord (fun ζ => γ ζ i)
    rw [ordProps.1 (hsmooth i) e]
    refine ⟨max C 1, δ, by positivity, hδ, fun ζ hζ => ?_⟩
    have h1 : ‖γ ζ i‖ ≤ ‖γ ζ‖ := PiLp.norm_apply_le (γ ζ) i
    exact h1.trans ((h_bd ζ hζ).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg (norm_nonneg _) _)))
  exact le_antisymm h_le h_ge

private noncomputable def ge2_G {n q : ℕ} (e : ℕ) (h_s : Cn (q - 1) → Cn (n - q))
    (r_s : ℂ × Cn (q - 1) → Cn (n - q)) (p : ℂ × Cn (q - 1)) : Cn n :=
  joinTU (p.1 ^ e • p.2) (p.1 ^ e) (p.1 ^ e • h_s p.2 + p.1 ^ (e + 1) • r_s p)

private noncomputable def ge2_Γs {n q : ℕ} (h_s : Cn (q - 1) → Cn (n - q))
    (r_s : ℂ × Cn (q - 1) → Cn (n - q)) (p : ℂ × Cn (q - 1)) : Cn n :=
  joinTU p.2 1 (h_s p.2 + p.1 • r_s p)

private noncomputable def ge2_Ghat {n q : ℕ} (e : ℕ) (h_s : Cn (q - 1) → Cn (n - q))
    (r_s : ℂ × Cn (q - 1) → Cn (n - q)) (p : ℂ × Cn (q - 1)) : Cn (n - 1) :=
  projFirst (n - 1) (ge2_G e h_s r_s p)

private lemma step6_to_8_ge2 {n q : ℕ} (hq2 : 2 ≤ q) (hq_lt : q ≤ n - 1)
    {V : SetGerm0 n} (cd : CoverData n q V) (C : Prop31Chart n q V) (k : Fin C.P)
    {t₀ : Cn (q - 1)} {ε₀ δ₀ ε₁ : ℝ} {h_s : Cn (q - 1) → Cn (n - q)}
    {r_s : ℂ × Cn (q - 1) → Cn (n - q)}
    {t_star : ℂ × Cn (Nq n q) → Cn (q - 1)}
    (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ ε₀)
    (hϱ_le : C.ϱ k ≤ δ₀ ^ (1 / (C.e k : ℝ)))
    (hh_s : DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀))
    (hr_s : DifferentiableOn ℂ r_s (disc (δ₀ ^ (1 / (C.e k : ℝ))) ×ˢ Metric.ball t₀ ε₀))
    (ht_star_diff : DifferentiableOn ℂ t_star (disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ))
    (ht_star_maps : Set.MapsTo t_star (disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ) (Metric.ball t₀ ε₁))
    (ht_star_0 : t_star (0, C.a₀) = t₀)
    (hF_eq0 : ∀ ζ ∈ disc (C.ϱ k), ∀ a ∈ Metric.ball C.a₀ C.σ,
      (Cn.mk fun i : Fin (q - 1) => t_star (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ *
          ((h_s (t_star (ζ, a))) l + ζ * (r_s (ζ, t_star (ζ, a))) l)) = 0)
    (hF_bij : Function.Bijective (fderiv ℂ (fun t : Cn (q - 1) =>
      Cn.mk fun i : Fin (q - 1) => t i - planeCoeff C.a₀ i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff C.a₀ i ⟨l.val + 1, by omega⟩ *
          ((h_s t) l + (0 : ℂ) * (r_s (0, t)) l)) t₀))
    (hG_repV : (fun p : ℂ × Cn (q - 1) =>
        joinTU (p.1 ^ C.e k • p.2) (p.1 ^ C.e k)
          (p.1 ^ C.e k • h_s p.2 + p.1 ^ (C.e k + 1) • r_s p)) ''
        (puncturedDisc (δ₀ ^ (1 / (C.e k : ℝ))) ×ˢ Metric.ball t₀ ε₀) ⊆ cd.repVq)
    (hγ_eq : ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ disc (C.ϱ k),
      C.γ k (ζ, a) = joinTU (ζ ^ C.e k • t_star (ζ, a)) (ζ ^ C.e k)
        (ζ ^ C.e k • h_s (t_star (ζ, a)) + ζ ^ (C.e k + 1) • r_s (ζ, t_star (ζ, a))))
    {p : ℕ} (hp_ge : C.e k + 1 ≤ p)
    {h₀_fn : Cn n → ℂ} (hh₀_smooth : SmoothNear h₀_fn 0)
    (hh₀_ord : ∀ a ∈ Metric.ball C.a₀ C.σ, (p : ℕ∞) ≤ ord fun ζ => h₀_fn (C.γ k (ζ, a)))
    {ε_g σ_g C_u : ℝ} {φ : Cn (n - 1) → ℂ}
    (hε_g : 0 < ε_g) (hσ_g : 0 < σ_g) (hC_u : 0 < C_u)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : Cn (n - 1)) σ_g))
    (_hφ_maps : Set.MapsTo φ (Metric.ball (0 : Cn (n - 1)) σ_g) (Metric.ball (0 : ℂ) ε_g))
    (hφ0 : φ 0 = 0)
    (hbound : ∀ z_hat ∈ Metric.ball (0 : Cn (n - 1)) σ_g, ∀ z_n ∈ Metric.ball (0 : ℂ) ε_g,
      ‖z_n - φ z_hat‖ ≤ C_u * ‖h₀_fn (joinHat (by omega) z_hat z_n)‖)
    {δ' r_ball ε' : ℝ} {Z_q : Set (Cn (n - 1))}
    (hδ' : 0 < δ') (hr_ball : 0 < r_ball) (hε' : 0 < ε') (h0_Zq : (0 : Cn (n - 1)) ∈ Z_q)
    (hZ_mem : ∀ z ∈ cd.repVq ∩ {z : Cn n | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) δ' ∧
        projRest (n - 1) z ∈ Metric.ball (0 : Cn (n - (n - 1))) ε'},
      projFirst (n - 1) z ∈ Z_q) :
    ∃ (R₄ ε₄ r_L L_Γ σ_φ L_φ C₃ M_G : ℝ)
      (Φ_tilde : Cn (q - 1) → ℂ) (r_Φ : ℂ × Cn (q - 1) → ℂ),
      0 < R₄ ∧ 0 < ε₄ ∧ 0 < r_L ∧ 0 ≤ L_Γ ∧
      0 < σ_φ ∧ σ_φ ≤ σ_g ∧ 0 ≤ L_φ ∧ 0 < C₃ ∧ 0 < M_G ∧
      R₄ ≤ δ₀ ^ (1 / (C.e k : ℝ)) ∧ R₄ ≤ r_L ∧ ε₄ ≤ ε₀ ∧ ε₄ ≤ r_L / 2 ∧
      (∀ x ∈ Metric.ball (0 : Cn (n - 1)) σ_φ, ∀ y ∈ Metric.ball (0 : Cn (n - 1)) σ_φ,
        ‖φ x - φ y‖ ≤ L_φ * ‖x - y‖) ∧
      (∀ x ∈ Metric.ball ((0 : ℂ), t₀) r_L, ∀ y ∈ Metric.ball ((0 : ℂ), t₀) r_L,
        ‖projFirst (n - 1) (ge2_Γs h_s r_s x) - projFirst (n - 1) (ge2_Γs h_s r_s y)‖ ≤ L_Γ * ‖x - y‖) ∧
      DifferentiableOn ℂ (ge2_Ghat (C.e k) h_s r_s) (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄) ∧
      (∀ p ∈ Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄,
        ge2_Ghat (C.e k) h_s r_s p ∈ Metric.ball (0 : Cn (n - 1)) (min δ' σ_φ)) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
        ge2_Ghat (C.e k) h_s r_s (ζ, t) ∈ Z_q ∩ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g)) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
        ‖ge2_G (C.e k) h_s r_s (ζ, t)‖ ≤ M_G * ‖ζ‖ ^ C.e k) ∧
      DifferentiableOn ℂ (φ ∘ ge2_Ghat (C.e k) h_s r_s) (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
        ‖(ge2_G (C.e k) h_s r_s (ζ, t)) ⟨n - 1, by omega⟩ - φ (ge2_Ghat (C.e k) h_s r_s (ζ, t))‖ ≤
          (C_u * C₃) * ‖ζ‖ ^ p) ∧
      DifferentiableOn ℂ Φ_tilde (Metric.ball t₀ ε₄) ∧
      DifferentiableOn ℂ r_Φ (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
        φ (ge2_Ghat (C.e k) h_s r_s (ζ, t)) = ζ ^ C.e k * (Φ_tilde t + ζ * r_Φ (ζ, t))) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
        ‖(Φ_tilde t + ζ * r_Φ (ζ, t)) - ((h_s t) ⟨n - 1 - q, by omega⟩ + ζ * (r_s (ζ, t)) ⟨n - 1 - q, by omega⟩)‖ ≤
          (C_u * C₃) * ‖ζ‖ ^ (p - C.e k)) ∧
      (∀ t ∈ Metric.ball t₀ ε₄, Φ_tilde t = (h_s t) ⟨n - 1 - q, by omega⟩) := by
  have hn : 1 ≤ n := by omega
  have hq1 : 1 ≤ q := by omega
  have hqn : q ≤ n := by omega
  let e : ℕ := C.e k
  have he_pos : 1 ≤ e := C.he k
  let G : ℂ × Cn (q - 1) → Cn n := ge2_G e h_s r_s
  obtain ⟨ε₃, ϱ₃, C₃, hε₃, hϱ₃, hC₃, hε₃_le, hϱ₃_le, hsheet⟩ :=
    sheetContact.1 hq2 hqn C.hσ (C.hϱ k) he_pos hε₀ hδ₀ hε₁ hε₁_le hϱ_le
      hh_s hr_s ht_star_diff ht_star_maps ht_star_0 hF_eq0 hF_bij hγ_eq hh₀_smooth hh₀_ord
  obtain ⟨σ_φ, L_φ, hσφ_pos, hσφ_le, hLφ_nonneg, hφ_lip⟩ :=
    local_lipschitz_of_differentiableOn hσ_g hφ_diff
  let Γ_s : ℂ × Cn (q - 1) → Cn n := ge2_Γs h_s r_s
  have hG_eq_smul : ∀ ζ : ℂ, ∀ t : Cn (q - 1), G (ζ, t) = ζ ^ e • Γ_s (ζ, t) := by
    intro ζ t
    dsimp [G, Γ_s, ge2_G, ge2_Γs]
    have hu : ζ ^ e • (h_s t + ζ • r_s (ζ, t)) = ζ ^ e • h_s t + ζ ^ (e + 1) • r_s (ζ, t) := by
      rw [smul_add, smul_smul, pow_succ]
    rw [← joinTU_smul_all (ζ ^ e) t 1 (h_s t + ζ • r_s (ζ, t)), mul_one, hu]
  let R_δ : ℝ := δ₀ ^ (1 / (e : ℝ))
  have hRδ_pos : 0 < R_δ := Real.rpow_pos_of_pos hδ₀ _
  have hΓ_diff : DifferentiableOn ℂ Γ_s (disc R_δ ×ˢ Metric.ball t₀ ε₀) :=
    differentiableOn_joinTU hq1 hqn differentiable_snd.differentiableOn
      (differentiable_const (1 : ℂ)).differentiableOn
      ((hh_s.comp differentiable_snd.differentiableOn fun _ hp => hp.2).add
        (differentiable_fst.differentiableOn.smul hr_s))
  have hG_diff : DifferentiableOn ℂ G (disc R_δ ×ˢ Metric.ball t₀ ε₀) := by
    have hpow : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => p.1 ^ e) (disc R_δ ×ˢ Metric.ball t₀ ε₀) :=
      (differentiable_fst.pow e).differentiableOn
    have heq : G = fun p => p.1 ^ e • Γ_s p := by
      ext1 ⟨ζ, t⟩; exact hG_eq_smul ζ t
    rw [heq]
    exact hpow.smul hΓ_diff
  have hΓ_cont0 : ContinuousAt Γ_s (0, t₀) :=
    hΓ_diff.continuousOn.continuousAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨by simp [hRδ_pos], by simp [hε₀]⟩)
  obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ :=
    Metric.eventually_nhds_iff.mp (hΓ_cont0.eventually (Metric.ball_mem_nhds (Γ_s (0, t₀)) zero_lt_one))
  let M_G : ℝ := ‖Γ_s (0, t₀)‖ + 1
  have hMG_pos : 0 < M_G := by positivity
  let r_L0 : ℝ := min (min R_δ ε₀) r_b
  have hrL0_pos : 0 < r_L0 := lt_min (lt_min hRδ_pos hε₀) hr_b_pos
  have hΓ_hat_diff : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => projFirst (n - 1) (Γ_s p))
      (Metric.ball (0, t₀) r_L0) := by
    refine (projFirst (n - 1)).differentiable.comp_differentiableOn
      (hΓ_diff.mono fun p hp => ?_)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    refine ⟨?_, ?_⟩
    · simpa [disc, Metric.mem_ball, dist_zero_right] using
        hp.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · simpa [Metric.mem_ball] using
        hp.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨r_L, L_Γ, hrL_pos, hrL_le, hLΓ_nonneg, hΓ_lip⟩ :=
    local_lipschitz_of_differentiableOn hrL0_pos hΓ_hat_diff
  let m_small : ℝ := min (min (min δ' σ_φ) (min ε' ε_g)) r_ball
  have hm_small_pos : 0 < m_small := lt_min (lt_min (lt_min hδ' hσφ_pos) (lt_min hε' hε_g)) hr_ball
  let R₄ : ℝ := min (min (min ϱ₃ R_δ) (min r_L 1)) (m_small / (2 * M_G))
  let ε₄ : ℝ := min (min ε₃ (ε₀ / 2)) (r_L / 2)
  have hR₄_pos : 0 < R₄ := by positivity
  have hε₄_pos : 0 < ε₄ := by positivity
  have hMG_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄, ‖Γ_s (ζ, t)‖ ≤ M_G := by
    intro ζ hζ t ht
    have h1 : dist (ζ, t) (0, t₀) < r_b := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · have hζ1 : ‖ζ‖ < R₄ := by simpa using hζ
        have hR4_rl : R₄ ≤ r_L := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hrl_rb : r_L ≤ r_b := hrL_le.trans (min_le_right _ _)
        simpa [dist_zero_right] using hζ1.trans_le (hR4_rl.trans hrl_rb)
      · have ht1 : dist t t₀ < ε₄ := Metric.mem_ball.mp ht
        have hε4_rl : ε₄ ≤ r_L / 2 := min_le_right _ _
        have hrl_rb : r_L ≤ r_b := hrL_le.trans (min_le_right _ _)
        linarith
    have h2 := hr_b_sub h1
    rw [dist_eq_norm] at h2
    calc ‖Γ_s (ζ, t)‖ = ‖(Γ_s (ζ, t) - Γ_s (0, t₀)) + Γ_s (0, t₀)‖ := by abel_nf
      _ ≤ ‖Γ_s (ζ, t) - Γ_s (0, t₀)‖ + ‖Γ_s (0, t₀)‖ := norm_add_le _ _
      _ ≤ 1 + ‖Γ_s (0, t₀)‖ := by linarith
      _ = M_G := by ring
  have hG_pow_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
      ‖G (ζ, t)‖ ≤ M_G * ‖ζ‖ ^ e := by
    intro ζ hζ t ht
    rw [hG_eq_smul, norm_smul, norm_pow, mul_comm (‖ζ‖ ^ e) _]
    exact mul_le_mul_of_nonneg_right (hMG_bd ζ hζ t ht) (pow_nonneg (norm_nonneg _) _)
  have hG_small : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
      ‖G (ζ, t)‖ < m_small := by
    intro ζ hζ t ht
    have hζ_R4 : ‖ζ‖ < R₄ := by simpa using hζ
    have hR4_1 : R₄ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hζ_le1 : ‖ζ‖ ≤ 1 := (hζ_R4.trans_le hR4_1).le
    have hpow_le : ‖ζ‖ ^ e ≤ ‖ζ‖ := by
      have : ‖ζ‖ ^ e ≤ ‖ζ‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hζ_le1 he_pos
      simpa using this
    have hR4_m : R₄ ≤ m_small / (2 * M_G) := min_le_right _ _
    have h1 := (hG_pow_bd ζ hζ t ht).trans (mul_le_mul_of_nonneg_left hpow_le hMG_pos.le)
    have h2 : M_G * ‖ζ‖ < M_G * (m_small / (2 * M_G)) :=
      mul_lt_mul_of_pos_left (hζ_R4.trans_le hR4_m) hMG_pos
    have h3 : M_G * (m_small / (2 * M_G)) = m_small / 2 := by field_simp
    linarith
  let G_hat : ℂ × Cn (q - 1) → Cn (n - 1) := ge2_Ghat e h_s r_s
  have hR4_Rδ : R₄ ≤ R_δ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hR4_ϱ3 : R₄ ≤ ϱ₃ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hR4_rL : R₄ ≤ r_L := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε4_ε3 : ε₄ ≤ ε₃ := (min_le_left _ _).trans (min_le_left _ _)
  have hε4_ε0 : ε₄ ≤ ε₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (half_le_self hε₀.le))
  have hε4_rL : ε₄ ≤ r_L / 2 := min_le_right _ _
  have hGhat_diff : DifferentiableOn ℂ G_hat (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄) :=
    (projFirst (n - 1)).differentiable.comp_differentiableOn
      (hG_diff.mono (Set.prod_mono (Metric.ball_subset_ball hR4_Rδ) (Metric.ball_subset_ball hε4_ε0)))
  have hGhat_small : ∀ p ∈ Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄,
      G_hat p ∈ Metric.ball (0 : Cn (n - 1)) (min δ' σ_φ) := by
    rintro ⟨ζ, t⟩ ⟨hζ, ht⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projFirst_le (Nat.sub_le n 1) _).trans_lt
      ((hG_small ζ hζ t ht).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hGhat_Zq : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
      G_hat (ζ, t) ∈ Z_q ∩ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g) := by
    intro ζ hζ t ht
    refine ⟨?_, ?_⟩
    · by_cases hζ0 : ζ = 0
      · subst hζ0
        have h0 : G_hat (0, t) = 0 := by
          change projFirst (n - 1) (G (0, t)) = 0
          rw [hG_eq_smul, zero_pow (by omega), zero_smul, map_zero]
        rwa [h0]
      · have hp_mem : (ζ, t) ∈ puncturedDisc R_δ ×ˢ Metric.ball t₀ ε₀ :=
          ⟨⟨Metric.ball_subset_ball hR4_Rδ hζ, hζ0⟩, Metric.ball_subset_ball hε4_ε0 ht⟩
        have hG_rep : G (ζ, t) ∈ cd.repVq := hG_repV ⟨(ζ, t), hp_mem, rfl⟩
        have hG_small' := hG_small ζ hζ t ht
        refine hZ_mem (G (ζ, t)) ⟨hG_rep, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          exact (Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projFirst_le (Nat.sub_le n 1) _).trans_lt
            (hG_small'.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))
        · rw [Metric.mem_ball, dist_zero_right]
          exact (Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projRest_le (Nat.sub_le n 1) _).trans_lt
            (hG_small'.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
    · have := hGhat_small (ζ, t) ⟨hζ, ht⟩
      exact Metric.ball_subset_ball (min_le_min le_rfl hσφ_le) this
  have hGhat_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄ \ {0}, ∀ t ∈ Metric.ball t₀ ε₄,
      ‖G_hat (ζ, t)‖ ≤ M_G * ‖ζ‖ ^ e := fun ζ hζ t ht =>
    (Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projFirst_le (Nat.sub_le n 1) _).trans
      (hG_pow_bd ζ hζ.1 t ht)
  have hφG_diff : DifferentiableOn ℂ (φ ∘ G_hat) (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄) :=
    hφ_diff.comp hGhat_diff fun p hp =>
      Metric.ball_subset_ball ((min_le_right _ _).trans hσφ_le) (hGhat_small p hp)
  have hφG_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄ \ {0}, ∀ t ∈ Metric.ball t₀ ε₄,
      ‖(φ ∘ G_hat) (ζ, t)‖ ≤ (L_φ * M_G) * ‖ζ‖ ^ e := by
    intro ζ hζ t ht
    have hG_σφ : G_hat (ζ, t) ∈ Metric.ball (0 : Cn (n - 1)) σ_φ :=
      Metric.ball_subset_ball (min_le_right _ _) (hGhat_small (ζ, t) ⟨hζ.1, ht⟩)
    have h0_σφ : (0 : Cn (n - 1)) ∈ Metric.ball (0 : Cn (n - 1)) σ_φ := by simp [hσφ_pos]
    calc ‖(φ ∘ G_hat) (ζ, t)‖ = ‖φ (G_hat (ζ, t)) - φ 0‖ := by simp [hφ0]
      _ ≤ L_φ * ‖G_hat (ζ, t) - 0‖ := hφ_lip _ hG_σφ _ h0_σφ
      _ = L_φ * ‖G_hat (ζ, t)‖ := by simp
      _ ≤ L_φ * (M_G * ‖ζ‖ ^ e) := mul_le_mul_of_nonneg_left (hGhat_bd ζ hζ t ht) hLφ_nonneg
      _ = (L_φ * M_G) * ‖ζ‖ ^ e := by ring
  obtain ⟨hΦ_tilde_diff, r_Φ, hrΦ_diff, hrΦ_eq⟩ :=
    Catlin.Cited.riemannExtension_pow_succ_factor_of_norm_le_pow (Metric.isOpen_ball (x := t₀) (ε := ε₄))
      hR₄_pos hφG_diff e hφG_bd
  let Φ_tilde : Cn (q - 1) → ℂ := fun t =>
    ((e.factorial : ℂ)⁻¹) • iteratedDeriv e (fun ζ => (φ ∘ G_hat) (ζ, t)) 0
  let j_last : Fin (n - q) := ⟨n - 1 - q, by omega⟩
  let Ξ : ℂ × Cn (q - 1) → ℂ := fun p => (h_s p.2) j_last + p.1 * (r_s p) j_last
  have hΞ_eq : ∀ ζ : ℂ, ∀ t : Cn (q - 1),
      (G (ζ, t)) ⟨n - 1, by omega⟩ = ζ ^ e * Ξ (ζ, t) := by
    intro ζ t
    have hj : (⟨q + j_last.val, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp [j_last]; omega)
    rw [← hj]
    dsimp [G, ge2_G]
    rw [joinTU_coord_gt_cmp hq1 hqn]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Ξ]
    rw [pow_succ]
    ring
  have hGn_diff_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
      ‖(G (ζ, t)) ⟨n - 1, by omega⟩ - φ (G_hat (ζ, t))‖ ≤ (C_u * C₃) * ‖ζ‖ ^ p := by
    intro ζ hζ t ht
    have hGhat_σg : G_hat (ζ, t) ∈ Metric.ball (0 : Cn (n - 1)) σ_g :=
      Metric.ball_subset_ball ((min_le_right _ _).trans hσφ_le) (hGhat_small (ζ, t) ⟨hζ, ht⟩)
    have hGn_εg : (G (ζ, t)) ⟨n - 1, by omega⟩ ∈ Metric.ball (0 : ℂ) ε_g := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (PiLp.norm_apply_le (G (ζ, t)) ⟨n - 1, by omega⟩).trans_lt
        ((hG_small ζ hζ t ht).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have h1 := hbound (G_hat (ζ, t)) hGhat_σg ((G (ζ, t)) ⟨n - 1, by omega⟩) hGn_εg
    have hGhat_def : G_hat (ζ, t) = projFirst (n - 1) (G (ζ, t)) := rfl
    rw [hGhat_def, joinHat_projFirst_last hn (G (ζ, t)), ← hGhat_def] at h1
    have h2 := hsheet ζ t
      (by have := Metric.mem_ball.mp hζ; rw [dist_zero_right] at this; exact this.le.trans hR4_ϱ3)
      (by have := Metric.mem_ball.mp ht; rw [dist_eq_norm] at this; exact this.le.trans hε4_ε3)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_u.le) |>.trans_eq (mul_assoc C_u C₃ _).symm
  have htilde_diff_bd_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄ \ {0}, ∀ t ∈ Metric.ball t₀ ε₄,
      ‖(Φ_tilde t + ζ * r_Φ (ζ, t)) - Ξ (ζ, t)‖ ≤ (C_u * C₃) * ‖ζ‖ ^ (p - e) := by
    intro ζ hζ t ht
    have hgn := hGn_diff_bd ζ hζ.1 t ht
    have hφ_fac : φ (G_hat (ζ, t)) = ζ ^ e * (Φ_tilde t + ζ * r_Φ (ζ, t)) := by
      have hfac_eq := hrΦ_eq ζ hζ.1 t ht
      change φ (G_hat (ζ, t)) =
        ζ ^ e * ((↑e.factorial : ℂ)⁻¹ * iteratedDeriv e (fun z => φ (G_hat (z, t))) 0) +
          ζ ^ (e + 1) * r_Φ (ζ, t) at hfac_eq
      have hΦ_eq : Φ_tilde t = (↑e.factorial : ℂ)⁻¹ * iteratedDeriv e (fun z => φ (G_hat (z, t))) 0 := rfl
      rw [hfac_eq, hΦ_eq, pow_succ]
      ring
    rw [hΞ_eq, hφ_fac] at hgn
    have hfac : ζ ^ e * Ξ (ζ, t) - ζ ^ e * (Φ_tilde t + ζ * r_Φ (ζ, t)) =
        -(ζ ^ e * ((Φ_tilde t + ζ * r_Φ (ζ, t)) - Ξ (ζ, t))) := by ring
    rw [hfac, norm_neg, norm_mul, norm_pow] at hgn
    have hp_split : p = e + (p - e) := by omega
    have hz_pow_pos : 0 < ‖ζ‖ ^ e := pow_pos (norm_pos_iff.mpr hζ.2) e
    rw [hp_split, pow_add, ← mul_assoc] at hgn
    calc ‖(Φ_tilde t + ζ * r_Φ (ζ, t)) - Ξ (ζ, t)‖
        ≤ ((C_u * C₃) * ‖ζ‖ ^ e * ‖ζ‖ ^ (p - e)) / ‖ζ‖ ^ e :=
          (le_div_iff₀ hz_pow_pos).mpr (by rw [mul_comm]; exact hgn)
      _ = (C_u * C₃) * ‖ζ‖ ^ (p - e) := by field_simp
  have htilde_diff_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
      ‖(Φ_tilde t + ζ * r_Φ (ζ, t)) - Ξ (ζ, t)‖ ≤ (C_u * C₃) * ‖ζ‖ ^ (p - e) := by
    intro ζ hζ t ht
    by_cases hζ0 : ζ = 0
    · subst hζ0
      have hp_sub_pos : 0 < p - e := by omega
      suffices hzero : Φ_tilde t - (h_s t) j_last = 0 by
        simp [Ξ, hzero]
        positivity
      have hΞ_cont : ContinuousAt (fun z : ℂ => (Φ_tilde t + z * r_Φ (z, t)) - Ξ (z, t)) 0 := by
        have hrΦ_c : ContinuousAt (fun z : ℂ => r_Φ (z, t)) 0 :=
          (hrΦ_diff.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun z hz => ⟨hz, ht⟩).continuousAt (Metric.ball_mem_nhds 0 hR₄_pos)
        have hr_s_c : ContinuousAt (fun z : ℂ => r_s (z, t)) 0 :=
          (hr_s.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun z hz => ⟨Metric.ball_subset_ball hR4_Rδ hz, Metric.ball_subset_ball hε4_ε0 ht⟩).continuousAt
            (Metric.ball_mem_nhds 0 hR₄_pos)
        have hΞ_c : ContinuousAt (fun z : ℂ => Ξ (z, t)) 0 :=
          continuousAt_const.add (continuousAt_id.mul
            ((EuclideanSpace.proj (𝕜 := ℂ) j_last).continuous.continuousAt.comp hr_s_c))
        exact (continuousAt_const.add (continuousAt_id.mul hrΦ_c)).sub hΞ_c
      have hlim1 : Filter.Tendsto
          (fun z : ℂ => ‖(Φ_tilde t + z * r_Φ (z, t)) - Ξ (z, t)‖)
          (𝓝[≠] (0 : ℂ)) (𝓝 ‖Φ_tilde t - (h_s t) j_last‖) := by
        have h1 := hΞ_cont.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
        simpa [Ξ] using h1
      have hlim2 : Filter.Tendsto (fun z : ℂ => (C_u * C₃) * ‖z‖ ^ (p - e)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have hp_lim : Filter.Tendsto (fun z : ℂ => (C_u * C₃) * ‖z‖ ^ (p - e)) (𝓝 (0 : ℂ)) (𝓝 0) := by
          have hcn : Continuous (fun z : ℂ => ‖z‖ ^ (p - e)) := continuous_norm.pow (p - e)
          have h0 : Filter.Tendsto (fun z : ℂ => ‖z‖ ^ (p - e)) (𝓝 (0 : ℂ)) (𝓝 0) := by
            simpa [zero_pow (Nat.ne_of_gt hp_sub_pos)] using hcn.continuousAt (x := (0 : ℂ)) |>.tendsto
          simpa using tendsto_const_nhds.mul h0
        exact hp_lim.mono_left nhdsWithin_le_nhds
      have hbd_nw : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
          ‖(Φ_tilde t + z * r_Φ (z, t)) - Ξ (z, t)‖ ≤ (C_u * C₃) * ‖z‖ ^ (p - e) := by
        have hnhd : Metric.ball (0 : ℂ) R₄ \ {0} ∈ 𝓝[≠] (0 : ℂ) := by
          rw [Set.sdiff_eq, Set.inter_comm]
          exact inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (Metric.ball_mem_nhds (0 : ℂ) hR₄_pos)
        exact Filter.eventually_of_mem hnhd fun z hz => htilde_diff_bd_ne z hz t ht
      have hnorm0 : ‖Φ_tilde t - (h_s t) j_last‖ ≤ 0 :=
        le_of_tendsto_of_tendsto hlim1 hlim2 hbd_nw
      exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg (Φ_tilde t - (h_s t) j_last)))
    · exact htilde_diff_bd_ne ζ ⟨hζ, hζ0⟩ t ht
  have hΦ_tilde_eq : ∀ t ∈ Metric.ball t₀ ε₄, Φ_tilde t = (h_s t) j_last := by
    intro t ht
    have h0 := htilde_diff_bd 0 (by simp [hR₄_pos]) t ht
    have hp_sub_pos : 0 < p - e := by omega
    simp only [zero_mul, add_zero, Ξ, zero_pow (Nat.ne_of_gt hp_sub_pos), norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  have hΦ_rΦ_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
      φ (G_hat (ζ, t)) = ζ ^ C.e k * (Φ_tilde t + ζ * r_Φ (ζ, t)) := by
    intro ζ hζ t ht
    have hfac := hrΦ_eq ζ hζ t ht
    change φ (G_hat (ζ, t)) =
      ζ ^ e * ((↑e.factorial : ℂ)⁻¹ * iteratedDeriv e (fun z => φ (G_hat (z, t))) 0) +
        ζ ^ (e + 1) * r_Φ (ζ, t) at hfac
    have hΦ_eq : Φ_tilde t = (↑e.factorial : ℂ)⁻¹ * iteratedDeriv e (fun z => φ (G_hat (z, t))) 0 := rfl
    change φ (G_hat (ζ, t)) = ζ ^ e * (Φ_tilde t + ζ * r_Φ (ζ, t))
    rw [hfac, hΦ_eq, pow_succ]
    ring
  refine ⟨R₄, ε₄, r_L, L_Γ, σ_φ, L_φ, C₃, M_G, Φ_tilde, r_Φ,
    hR₄_pos, hε₄_pos, hrL_pos, hLΓ_nonneg, hσφ_pos, hσφ_le, hLφ_nonneg, hC₃, hMG_pos,
    hR4_Rδ, hR4_rL, hε4_ε0, hε4_rL, hφ_lip, hΓ_lip, hGhat_diff, hGhat_small, hGhat_Zq,
    hG_pow_bd, hφG_diff, hGn_diff_bd, hΦ_tilde_diff, hrΦ_diff, hΦ_rΦ_eq, htilde_diff_bd, hΦ_tilde_eq⟩

private noncomputable def ge2_FW {n q : ℕ} (hq2 : 2 ≤ q) (hq_lt : q ≤ n - 1)
    (h_s : Cn (q - 1) → Cn (n - q)) (r_s : ℂ × Cn (q - 1) → Cn (n - q))
    (Φ_tilde : Cn (q - 1) → ℂ) (r_Φ : ℂ × Cn (q - 1) → ℂ)
    (t : Cn (q - 1)) (p : ℂ × Cn (Nq n q)) : Cn (q - 1) :=
  Cn.mk fun i => t i - planeCoeff p.2 i ⟨0, by omega⟩ -
    ∑ l : Fin (n - q), planeCoeff p.2 i ⟨l.val + 1, by omega⟩ *
      (if l = ⟨n - 1 - q, by omega⟩ then Φ_tilde t + p.1 * r_Φ (p.1, t)
       else (h_s t) l + p.1 * (r_s (p.1, t)) l)

private lemma step9_FW_diff_ge2 {n q : ℕ} (hq2 : 2 ≤ q) (hq_lt : q ≤ n - 1)
    {t₀ : Cn (q - 1)} {a_pt : Cn (Nq n q)} {ε₄ ε₀ R₄ R_δ σ : ℝ}
    (hε4_ε0 : ε₄ ≤ ε₀) (hR4_Rδ : R₄ ≤ R_δ)
    {h_s : Cn (q - 1) → Cn (n - q)} {r_s : ℂ × Cn (q - 1) → Cn (n - q)}
    {Φ_tilde : Cn (q - 1) → ℂ} {r_Φ : ℂ × Cn (q - 1) → ℂ}
    (hh_s : DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀))
    (hr_s : DifferentiableOn ℂ r_s (disc R_δ ×ˢ Metric.ball t₀ ε₀))
    (hΦ_tilde_diff : DifferentiableOn ℂ Φ_tilde (Metric.ball t₀ ε₄))
    (hrΦ_diff : DifferentiableOn ℂ r_Φ (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄)) :
    DifferentiableOn ℂ (Function.uncurry (ge2_FW hq2 hq_lt h_s r_s Φ_tilde r_Φ))
      (Metric.ball t₀ ε₄ ×ˢ Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball a_pt σ) := by
  let Ω_FW : Set (Cn (q - 1) × ℂ × Cn (Nq n q)) :=
    Metric.ball t₀ ε₄ ×ˢ Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball a_pt σ
  let eCn := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (q - 1) => ℂ)
  have hcomp : ∀ i : Fin (q - 1), DifferentiableOn ℂ
      (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) =>
        ge2_FW hq2 hq_lt h_s r_s Φ_tilde r_Φ x.1 x.2 i) Ω_FW := by
    intro i
    have ht_i : DifferentiableOn ℂ (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) => x.1 i) Ω_FW :=
      ((EuclideanSpace.proj i : Cn (q - 1) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ (Cn (q - 1)) (ℂ × Cn (Nq n q)))).differentiable.differentiableOn
    have h_coeff : ∀ j : Fin (n + 1 - q),
        DifferentiableOn ℂ (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) => planeCoeff x.2.2 i j) Ω_FW := by
      intro j
      exact ((EuclideanSpace.proj (finProdFinEquiv (i, j)) : Cn (Nq n q) →L[ℂ] ℂ).comp
        ((ContinuousLinearMap.snd ℂ ℂ (Cn (Nq n q))).comp
          (ContinuousLinearMap.snd ℂ (Cn (q - 1)) (ℂ × Cn (Nq n q))))).differentiable.differentiableOn
    have ha0 : DifferentiableOn ℂ (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) =>
        planeCoeff x.2.2 i (⟨0, by omega⟩ : Fin (n + 1 - q))) Ω_FW :=
      h_coeff ⟨0, by omega⟩
    have hsum : DifferentiableOn ℂ (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) =>
        ∑ l : Fin (n - q), planeCoeff x.2.2 i (⟨l.val + 1, by omega⟩ : Fin (n + 1 - q)) *
          (if l = ⟨n - 1 - q, by omega⟩ then Φ_tilde x.1 + x.2.1 * r_Φ (x.2.1, x.1)
           else (h_s x.1) l + x.2.1 * (r_s (x.2.1, x.1)) l)) Ω_FW := by
      refine DifferentiableOn.fun_sum fun l _ => ?_
      have ha_l : DifferentiableOn ℂ (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) =>
          planeCoeff x.2.2 i (⟨l.val + 1, by omega⟩ : Fin (n + 1 - q))) Ω_FW :=
        h_coeff ⟨l.val + 1, by omega⟩
      have hζ_x : DifferentiableOn ℂ (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) => x.2.1) Ω_FW :=
        ((ContinuousLinearMap.fst ℂ ℂ (Cn (Nq n q))).comp
          (ContinuousLinearMap.snd ℂ (Cn (q - 1)) (ℂ × Cn (Nq n q)))).differentiable.differentiableOn
      have htail_l : DifferentiableOn ℂ
          (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) =>
            if l = ⟨n - 1 - q, by omega⟩ then Φ_tilde x.1 + x.2.1 * r_Φ (x.2.1, x.1)
            else (h_s x.1) l + x.2.1 * (r_s (x.2.1, x.1)) l) Ω_FW := by
        split_ifs
        · exact (hΦ_tilde_diff.comp differentiable_fst.differentiableOn fun x hx => hx.1).add
            (hζ_x.mul (hrΦ_diff.comp (hζ_x.prodMk differentiableOn_fst) fun x hx => ⟨hx.2.1, hx.1⟩))
        · have hhs_l : DifferentiableOn ℂ
              (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) => (h_s x.1) l) Ω_FW :=
            (EuclideanSpace.proj (𝕜 := ℂ) l).differentiable.comp_differentiableOn
              (hh_s.comp differentiable_fst.differentiableOn
                fun x hx => Metric.ball_subset_ball hε4_ε0 hx.1)
          have hrs_l : DifferentiableOn ℂ
              (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) => (r_s (x.2.1, x.1)) l) Ω_FW :=
            (EuclideanSpace.proj (𝕜 := ℂ) l).differentiable.comp_differentiableOn
              (hr_s.comp (hζ_x.prodMk differentiableOn_fst)
                fun x hx => ⟨Metric.ball_subset_ball hR4_Rδ hx.2.1, Metric.ball_subset_ball hε4_ε0 hx.1⟩)
          exact hhs_l.add (hζ_x.mul hrs_l)
      exact ha_l.mul htail_l
    exact (ht_i.sub ha0).sub hsum
  have hpi : DifferentiableOn ℂ
      (fun x : Cn (q - 1) × ℂ × Cn (Nq n q) =>
        fun i => ge2_FW hq2 hq_lt h_s r_s Φ_tilde r_Φ x.1 x.2 i) Ω_FW :=
    differentiableOn_pi.mpr hcomp
  exact eCn.symm.differentiable.comp_differentiableOn hpi

private structure Step10Ge2Data {n q : ℕ} (hq2 : 2 ≤ q) (hq_lt : q ≤ n - 1)
    {V : SetGerm0 n} (C : Prop31Chart n q V) (k : Fin C.P) (t₀ : Cn (q - 1))
    (h_s : Cn (q - 1) → Cn (n - q)) (r_s : ℂ × Cn (q - 1) → Cn (n - q))
    (t_star : ℂ × Cn (Nq n q) → Cn (q - 1)) (p : ℕ)
    (C_u : ℝ) (φ : Cn (n - 1) → ℂ) (σ_g δ' : ℝ) (Z_q : Set (Cn (n - 1))) : Type where
  R₄ : ℝ
  ε₄ : ℝ
  ϱ₆ : ℝ
  σ₆ : ℝ
  r_L : ℝ
  L_Γ : ℝ
  σ_φ : ℝ
  L_φ : ℝ
  C₃ : ℝ
  M_G : ℝ
  C_t : ℝ
  t_W : ℂ × Cn (Nq n q) → Cn (q - 1)
  Φ_tilde : Cn (q - 1) → ℂ
  r_Φ : ℂ × Cn (q - 1) → ℂ
  hR₄_pos : 0 < R₄
  hε₄_pos : 0 < ε₄
  hϱ₆_pos : 0 < ϱ₆
  hσ₆_pos : 0 < σ₆
  hrL_pos : 0 < r_L
  hLΓ_nonneg : 0 ≤ L_Γ
  hσφ_pos : 0 < σ_φ
  hσφ_le : σ_φ ≤ σ_g
  hLφ_nonneg : 0 ≤ L_φ
  hC₃ : 0 < C₃
  hMG_pos : 0 < M_G
  hC_t_nonneg : 0 ≤ C_t
  hϱ₆_Ck : ϱ₆ ≤ C.ϱ k
  hσ₆_Cσ : σ₆ ≤ C.σ
  hϱ₆_R4 : ϱ₆ ≤ R₄
  hR4_rL : R₄ ≤ r_L
  hε4_rL : ε₄ ≤ r_L / 2
  hφ_lip : ∀ x ∈ Metric.ball (0 : Cn (n - 1)) σ_φ, ∀ y ∈ Metric.ball (0 : Cn (n - 1)) σ_φ,
    ‖φ x - φ y‖ ≤ L_φ * ‖x - y‖
  hΓ_lip : ∀ x ∈ Metric.ball ((0 : ℂ), t₀) r_L, ∀ y ∈ Metric.ball ((0 : ℂ), t₀) r_L,
    ‖projFirst (n - 1) (ge2_Γs h_s r_s x) - projFirst (n - 1) (ge2_Γs h_s r_s y)‖ ≤ L_Γ * ‖x - y‖
  hGhat_diff : DifferentiableOn ℂ (ge2_Ghat (C.e k) h_s r_s) (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄)
  hGhat_small : ∀ p ∈ Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄,
    ge2_Ghat (C.e k) h_s r_s p ∈ Metric.ball (0 : Cn (n - 1)) (min δ' σ_φ)
  hGhat_Zq : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
    ge2_Ghat (C.e k) h_s r_s (ζ, t) ∈ Z_q ∩ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g)
  hG_pow_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
    ‖ge2_G (C.e k) h_s r_s (ζ, t)‖ ≤ M_G * ‖ζ‖ ^ C.e k
  hφG_diff : DifferentiableOn ℂ (φ ∘ ge2_Ghat (C.e k) h_s r_s) (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄)
  hGn_diff_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
    ‖(ge2_G (C.e k) h_s r_s (ζ, t)) ⟨n - 1, by omega⟩ - φ (ge2_Ghat (C.e k) h_s r_s (ζ, t))‖ ≤
      (C_u * C₃) * ‖ζ‖ ^ p
  hΦ_rΦ_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) R₄, ∀ t ∈ Metric.ball t₀ ε₄,
    φ (ge2_Ghat (C.e k) h_s r_s (ζ, t)) = ζ ^ C.e k * (Φ_tilde t + ζ * r_Φ (ζ, t))
  htW_diff : DifferentiableOn ℂ t_W (disc ϱ₆ ×ˢ Metric.ball C.a₀ σ₆)
  htW_ε4 : ∀ ζ ∈ disc ϱ₆, ∀ a ∈ Metric.ball C.a₀ σ₆, t_W (ζ, a) ∈ Metric.ball t₀ ε₄
  hts_ε4 : ∀ ζ ∈ disc ϱ₆, ∀ a ∈ Metric.ball C.a₀ σ₆, t_star (ζ, a) ∈ Metric.ball t₀ ε₄
  ht_diff_bd : ∀ ζ ∈ disc ϱ₆, ∀ a ∈ Metric.ball C.a₀ σ₆, ‖t_W (ζ, a) - t_star (ζ, a)‖ ≤ C_t * ‖ζ‖ ^ (p - C.e k)
  hFW_zero_eq : ∀ ζ ∈ disc ϱ₆, ∀ a ∈ Metric.ball C.a₀ σ₆, ∀ i : Fin (q - 1),
    t_W (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
      ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ *
        (if l = ⟨n - 1 - q, by omega⟩ then Φ_tilde (t_W (ζ, a)) + ζ * r_Φ (ζ, t_W (ζ, a))
         else (h_s (t_W (ζ, a))) l + ζ * (r_s (ζ, t_W (ζ, a))) l) = 0

private theorem step6_to_10_ge2 {n q : ℕ} (hq2 : 2 ≤ q) (hq_lt : q ≤ n - 1)
    {V : SetGerm0 n} (cd : CoverData n q V) (C : Prop31Chart n q V) (k : Fin C.P)
    {t₀ : Cn (q - 1)} {ε₀ δ₀ ε₁ : ℝ} {h_s : Cn (q - 1) → Cn (n - q)}
    {r_s : ℂ × Cn (q - 1) → Cn (n - q)}
    {t_star : ℂ × Cn (Nq n q) → Cn (q - 1)}
    (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ ε₀)
    (hϱ_le : C.ϱ k ≤ δ₀ ^ (1 / (C.e k : ℝ)))
    (hh_s : DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀))
    (hr_s : DifferentiableOn ℂ r_s (disc (δ₀ ^ (1 / (C.e k : ℝ))) ×ˢ Metric.ball t₀ ε₀))
    (ht_star_diff : DifferentiableOn ℂ t_star (disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ))
    (ht_star_maps : Set.MapsTo t_star (disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ) (Metric.ball t₀ ε₁))
    (ht_star_0 : t_star (0, C.a₀) = t₀)
    (hF_eq0 : ∀ ζ ∈ disc (C.ϱ k), ∀ a ∈ Metric.ball C.a₀ C.σ,
      (Cn.mk fun i : Fin (q - 1) => t_star (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ *
          ((h_s (t_star (ζ, a))) l + ζ * (r_s (ζ, t_star (ζ, a))) l)) = 0)
    (hF_bij : Function.Bijective (fderiv ℂ (fun t : Cn (q - 1) =>
      Cn.mk fun i : Fin (q - 1) => t i - planeCoeff C.a₀ i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff C.a₀ i ⟨l.val + 1, by omega⟩ *
          ((h_s t) l + (0 : ℂ) * (r_s (0, t)) l)) t₀))
    (hG_repV : (fun p : ℂ × Cn (q - 1) =>
        joinTU (p.1 ^ C.e k • p.2) (p.1 ^ C.e k)
          (p.1 ^ C.e k • h_s p.2 + p.1 ^ (C.e k + 1) • r_s p)) ''
        (puncturedDisc (δ₀ ^ (1 / (C.e k : ℝ))) ×ˢ Metric.ball t₀ ε₀) ⊆ cd.repVq)
    (hγ_eq : ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ disc (C.ϱ k),
      C.γ k (ζ, a) = joinTU (ζ ^ C.e k • t_star (ζ, a)) (ζ ^ C.e k)
        (ζ ^ C.e k • h_s (t_star (ζ, a)) + ζ ^ (C.e k + 1) • r_s (ζ, t_star (ζ, a))))
    {p : ℕ} (hp_ge : C.e k + 1 ≤ p)
    {h₀_fn : Cn n → ℂ} (hh₀_smooth : SmoothNear h₀_fn 0)
    (hh₀_ord : ∀ a ∈ Metric.ball C.a₀ C.σ, (p : ℕ∞) ≤ ord fun ζ => h₀_fn (C.γ k (ζ, a)))
    {ε_g σ_g C_u : ℝ} {φ : Cn (n - 1) → ℂ}
    (hε_g : 0 < ε_g) (hσ_g : 0 < σ_g) (hC_u : 0 < C_u)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : Cn (n - 1)) σ_g))
    (hφ_maps : Set.MapsTo φ (Metric.ball (0 : Cn (n - 1)) σ_g) (Metric.ball (0 : ℂ) ε_g))
    (hφ0 : φ 0 = 0)
    (hbound : ∀ z_hat ∈ Metric.ball (0 : Cn (n - 1)) σ_g, ∀ z_n ∈ Metric.ball (0 : ℂ) ε_g,
      ‖z_n - φ z_hat‖ ≤ C_u * ‖h₀_fn (joinHat (by omega) z_hat z_n)‖)
    {δ' r_ball ε' : ℝ} {Z_q : Set (Cn (n - 1))}
    (hδ' : 0 < δ') (hr_ball : 0 < r_ball) (hε' : 0 < ε') (h0_Zq : (0 : Cn (n - 1)) ∈ Z_q)
    (hZ_mem : ∀ z ∈ cd.repVq ∩ {z : Cn n | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) δ' ∧
        projRest (n - 1) z ∈ Metric.ball (0 : Cn (n - (n - 1))) ε'},
      projFirst (n - 1) z ∈ Z_q) :
    Nonempty (Step10Ge2Data hq2 hq_lt C k t₀ h_s r_s t_star p C_u φ σ_g δ' Z_q) := by
  have hn : 1 ≤ n := by omega
  have hq1 : 1 ≤ q := by omega
  have hqn : q ≤ n := by omega
  let e : ℕ := C.e k
  have he_pos : 1 ≤ e := C.he k
  let R_δ : ℝ := δ₀ ^ (1 / (e : ℝ))
  let F : Cn (q - 1) → ℂ × Cn (Nq n q) → Cn (q - 1) := fun t p =>
    Cn.mk fun i => t i - planeCoeff p.2 i ⟨0, by omega⟩ -
      ∑ l : Fin (n - q), planeCoeff p.2 i ⟨l.val + 1, by omega⟩ *
        ((h_s t) l + p.1 * (r_s (p.1, t)) l)
  obtain ⟨R₄, ε₄, r_L, L_Γ, σ_φ, L_φ, C₃, M_G, Φ_tilde, r_Φ,
      hR₄_pos, hε₄_pos, hrL_pos, hLΓ_nonneg, hσφ_pos, hσφ_le, hLφ_nonneg, hC₃, hMG_pos,
      hR4_Rδ, hR4_rL, hε4_ε0, hε4_rL, hφ_lip, hΓ_lip, hGhat_diff, hGhat_small, hGhat_Zq,
      hG_pow_bd, hφG_diff, hGn_diff_bd, hΦ_tilde_diff, hrΦ_diff, hΦ_rΦ_eq,
      htilde_diff_bd, hΦ_tilde_eq⟩ :=
    step6_to_8_ge2 hq2 hq_lt cd C k hε₀ hδ₀ hε₁ hε₁_le hϱ_le hh_s hr_s
      ht_star_diff ht_star_maps ht_star_0 hF_eq0 hF_bij hG_repV hγ_eq hp_ge hh₀_smooth hh₀_ord
      hε_g hσ_g hC_u hφ_diff hφ_maps hφ0 hbound hδ' hr_ball hε' h0_Zq hZ_mem
  let j_last : Fin (n - q) := ⟨n - 1 - q, by omega⟩
  let tailW : Fin (n - q) → Cn (q - 1) → ℂ → ℂ := fun l t ζ =>
    if l = j_last then Φ_tilde t + ζ * r_Φ (ζ, t)
    else (h_s t) l + ζ * (r_s (ζ, t)) l
  let F_W : Cn (q - 1) → ℂ × Cn (Nq n q) → Cn (q - 1) :=
    ge2_FW hq2 hq_lt h_s r_s Φ_tilde r_Φ
  let Ω_FW : Set (Cn (q - 1) × ℂ × Cn (Nq n q)) :=
    Metric.ball t₀ ε₄ ×ˢ Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball C.a₀ C.σ
  have hΩ_FW_open : IsOpen Ω_FW :=
    Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have h0_mem_FW : (t₀, (0 : ℂ), C.a₀) ∈ Ω_FW :=
    ⟨by simp [hε₄_pos], by simp [hR₄_pos], by simp [C.hσ]⟩
  have hFW_diff : DifferentiableOn ℂ (Function.uncurry F_W) Ω_FW :=
    step9_FW_diff_ge2 hq2 hq_lt hε4_ε0 hR4_Rδ hh_s hr_s hΦ_tilde_diff hrΦ_diff
  have hFW_eq_F_zero : ∀ t ∈ Metric.ball t₀ ε₄, F_W t (0, C.a₀) = F t (0, C.a₀) := by
    intro t ht
    apply Cn.ext
    intro i
    change t i - planeCoeff C.a₀ i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff C.a₀ i ⟨l.val + 1, by omega⟩ * tailW l t 0 =
      t i - planeCoeff C.a₀ i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff C.a₀ i ⟨l.val + 1, by omega⟩ * ((h_s t) l + 0 * (r_s (0, t)) l)
    refine congrArg (fun S => t i - planeCoeff C.a₀ i ⟨0, by omega⟩ - S)
      (Finset.sum_congr rfl fun l _ => ?_)
    dsimp [tailW]
    split_ifs with hl
    · subst hl; rw [hΦ_tilde_eq t ht]; simp [j_last]
    · simp
  have hFW0 : F_W t₀ (0, C.a₀) = 0 := by
    rw [hFW_eq_F_zero t₀ (by simp [hε₄_pos])]
    have hF0 := hF_eq0 0 (by simp [C.hϱ k]) C.a₀ (by simp [C.hσ])
    rw [ht_star_0] at hF0
    exact hF0
  have hFW_fderiv_eq : fderiv ℂ (fun t => F_W t (0, C.a₀)) t₀ =
      fderiv ℂ (fun t => F t (0, C.a₀)) t₀ :=
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hε₄_pos) hFW_eq_F_zero)
  have hFW_bij : Function.Bijective (fderiv ℂ (fun t => F_W t (0, C.a₀)) t₀) := by
    rw [hFW_fderiv_eq]
    exact hF_bij
  obtain ⟨ε₅, ϱ₅, σ₅, t_W, hε₅, hϱ₅, hσ₅, hΩ₅_sub, htW_diff, htW_maps, htW_0, htW_iff, _, hFW_lip⟩ :=
    Catlin.Cited.implicitFunctionHolomorphic_prodParam hΩ_FW_open h0_mem_FW hFW_diff hFW0 hFW_bij
  let B_FW := fderiv ℂ (fun t => F_W t (0, C.a₀)) t₀
  have hε5_ε4_sub : Metric.ball t₀ ε₅ ⊆ Metric.ball t₀ ε₄ := fun t ht => by
    have hmem : (t, (0 : ℂ), C.a₀) ∈ Metric.ball t₀ ε₅ ×ˢ Metric.ball (0 : ℂ) ϱ₅ ×ˢ Metric.ball C.a₀ σ₅ :=
      ⟨ht, Metric.mem_ball_self hϱ₅, Metric.mem_ball_self hσ₅⟩
    exact (hΩ₅_sub hmem).1
  have hε5_ε4 : ∀ {t}, t ∈ Metric.ball t₀ ε₅ → t ∈ Metric.ball t₀ ε₄ := fun {t} ht => hε5_ε4_sub ht
  have htstar_cont : ContinuousAt t_star (0, C.a₀) :=
    ht_star_diff.continuousOn.continuousAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨by simp [C.hϱ k], by simp [C.hσ]⟩)
  obtain ⟨r_ts, hr_ts_pos, hr_ts_sub⟩ :=
    Metric.eventually_nhds_iff.mp (htstar_cont.eventually (by
      rw [ht_star_0]; exact Metric.ball_mem_nhds t₀ hε₅))
  let ϱ₆ : ℝ := min (min (min ϱ₅ R₄) (C.ϱ k)) r_ts
  let σ₆ : ℝ := min (min σ₅ C.σ) r_ts
  have hϱ₆_pos : 0 < ϱ₆ := lt_min (lt_min (lt_min hϱ₅ hR₄_pos) (C.hϱ k)) hr_ts_pos
  have hσ₆_pos : 0 < σ₆ := lt_min (lt_min hσ₅ C.hσ) hr_ts_pos
  have hϱ₆_ϱ₅ : ϱ₆ ≤ ϱ₅ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hϱ₆_Ck : ϱ₆ ≤ C.ϱ k := (min_le_left _ _).trans (min_le_right _ _)
  have hϱ₆_R4 : ϱ₆ ≤ R₄ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ₆_σ₅ : σ₆ ≤ σ₅ := (min_le_left _ _).trans (min_le_left _ _)
  have hσ₆_Cσ : σ₆ ≤ C.σ := (min_le_left _ _).trans (min_le_right _ _)
  have htstar_ball5 : ∀ ζ ∈ disc ϱ₆, ∀ a ∈ Metric.ball C.a₀ σ₆,
      t_star (ζ, a) ∈ Metric.ball t₀ ε₅ := by
    intro ζ hζ a ha
    refine hr_ts_sub ?_
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hζ).trans_le (min_le_right _ _),
      (Metric.mem_ball.mp ha).trans_le (min_le_right _ _)⟩
  have htW_ball5 : ∀ ζ ∈ disc ϱ₆, ∀ a ∈ Metric.ball C.a₀ σ₆,
      t_W (ζ, a) ∈ Metric.ball t₀ ε₅ := fun ζ hζ a ha =>
    htW_maps ⟨Metric.ball_subset_ball hϱ₆_ϱ₅ hζ, Metric.ball_subset_ball hσ₆_σ₅ ha⟩
  have hFW_F_diff_bd : ∀ ζ ∈ disc ϱ₆, ∀ a ∈ Metric.ball C.a₀ σ₆, ∀ t ∈ Metric.ball t₀ ε₄,
      ‖F_W t (ζ, a) - F t (ζ, a)‖ ≤
        Real.sqrt (q - 1) * (‖C.a₀‖ + C.σ) * (C_u * C₃) * ‖ζ‖ ^ (p - e) := by
    intro ζ hζ a ha t ht
    have hζ_R4 : ζ ∈ Metric.ball (0 : ℂ) R₄ := Metric.ball_subset_ball hϱ₆_R4 hζ
    have ha_Cσ : a ∈ Metric.ball C.a₀ C.σ := Metric.ball_subset_ball hσ₆_Cσ ha
    have ha_norm : ‖a‖ ≤ ‖C.a₀‖ + C.σ := by
      have hd : dist a C.a₀ < C.σ := Metric.mem_ball.mp ha_Cσ
      rw [dist_eq_norm] at hd
      calc ‖a‖ = ‖(a - C.a₀) + C.a₀‖ := by abel_nf
        _ ≤ ‖a - C.a₀‖ + ‖C.a₀‖ := norm_add_le _ _
        _ ≤ ‖C.a₀‖ + C.σ := by linarith
    have hcoord : ∀ i : Fin (q - 1), ‖(F_W t (ζ, a) - F t (ζ, a)) i‖ ≤
        (‖C.a₀‖ + C.σ) * (C_u * C₃) * ‖ζ‖ ^ (p - e) := by
      intro i
      have hdiff_i : (F_W t (ζ, a) - F t (ζ, a)) i =
          planeCoeff a i ⟨j_last.val + 1, by omega⟩ *
            ((h_s t) j_last + ζ * (r_s (ζ, t)) j_last - (Φ_tilde t + ζ * r_Φ (ζ, t))) := by
        change (t i - planeCoeff a i ⟨0, by omega⟩ -
            ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ * tailW l t ζ) -
          (t i - planeCoeff a i ⟨0, by omega⟩ -
            ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ * ((h_s t) l + ζ * (r_s (ζ, t)) l)) = _
        have hsub_sum : (∑ l : Fin (n - q),
            planeCoeff a i ⟨l.val + 1, by omega⟩ * ((h_s t) l + ζ * (r_s (ζ, t)) l)) -
            (∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ * tailW l t ζ) =
            planeCoeff a i ⟨j_last.val + 1, by omega⟩ *
              ((h_s t) j_last + ζ * (r_s (ζ, t)) j_last - (Φ_tilde t + ζ * r_Φ (ζ, t))) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j_last]
          · simp [tailW, mul_sub]
          · intro l _ hl
            simp [tailW, hl]
          · intro hm
            exact False.elim (hm (Finset.mem_univ _))
        linear_combination hsub_sum
      rw [hdiff_i, norm_mul]
      have hpc : ‖planeCoeff a i ⟨j_last.val + 1, by omega⟩‖ ≤ ‖C.a₀‖ + C.σ :=
        (PiLp.norm_apply_le a _).trans ha_norm
      have htail := htilde_diff_bd ζ hζ_R4 t ht
      have htail' : ‖(h_s t) j_last + ζ * (r_s (ζ, t)) j_last - (Φ_tilde t + ζ * r_Φ (ζ, t))‖ ≤
          (C_u * C₃) * ‖ζ‖ ^ (p - e) := by
        simpa [j_last, norm_sub_rev] using htail
      calc ‖planeCoeff a i ⟨j_last.val + 1, by omega⟩‖ *
            ‖(h_s t) j_last + ζ * (r_s (ζ, t)) j_last - (Φ_tilde t + ζ * r_Φ (ζ, t))‖
          ≤ (‖C.a₀‖ + C.σ) * ((C_u * C₃) * ‖ζ‖ ^ (p - e)) :=
            mul_le_mul hpc htail' (norm_nonneg _) (add_nonneg (norm_nonneg _) C.hσ.le)
        _ = (‖C.a₀‖ + C.σ) * (C_u * C₃) * ‖ζ‖ ^ (p - e) := by ring
    let B : ℝ := (‖C.a₀‖ + C.σ) * (C_u * C₃) * ‖ζ‖ ^ (p - e)
    have hB_nonneg : 0 ≤ B :=
      mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) C.hσ.le) (mul_nonneg hC_u.le hC₃.le))
        (pow_nonneg (norm_nonneg _) _)
    rw [PiLp.norm_eq_of_L2]
    have hsq : (∑ i : Fin (q - 1), ‖(F_W t (ζ, a) - F t (ζ, a)) i‖ ^ 2) ≤ (q - 1 : ℝ) * B ^ 2 := by
      calc (∑ i : Fin (q - 1), ‖(F_W t (ζ, a) - F t (ζ, a)) i‖ ^ 2)
          ≤ ∑ _i : Fin (q - 1), B ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
        _ = ((q - 1 : ℕ) : ℝ) * B ^ 2 := by simp
        _ = (q - 1 : ℝ) * B ^ 2 := by
            have h1q : 1 ≤ q := by omega
            simp [Nat.cast_sub h1q]
    calc Real.sqrt (∑ i : Fin (q - 1), ‖(F_W t (ζ, a) - F t (ζ, a)) i‖ ^ 2)
        ≤ Real.sqrt ((q - 1 : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (q - 1) * Real.sqrt (B ^ 2) := Real.sqrt_mul (by
          have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
          linarith) _
      _ = Real.sqrt (q - 1) * B := by rw [Real.sqrt_sq hB_nonneg]
      _ = Real.sqrt (q - 1) * (‖C.a₀‖ + C.σ) * (C_u * C₃) * ‖ζ‖ ^ (p - e) := by dsimp [B]; ring
  let C_t : ℝ := 2 * ‖clmInv B_FW‖ * (Real.sqrt (q - 1) * (‖C.a₀‖ + C.σ) * (C_u * C₃))
  have hC_t_nonneg : 0 ≤ C_t :=
    mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (norm_nonneg _) C.hσ.le))
        (mul_nonneg hC_u.le hC₃.le))
  have ht_diff_bd : ∀ ζ ∈ disc ϱ₆, ∀ a ∈ Metric.ball C.a₀ σ₆,
      ‖t_W (ζ, a) - t_star (ζ, a)‖ ≤ C_t * ‖ζ‖ ^ (p - e) := by
    intro ζ hζ a ha
    have h1 := hFW_lip ζ (Metric.ball_subset_ball hϱ₆_ϱ₅ hζ) a (Metric.ball_subset_ball hσ₆_σ₅ ha)
      (t_W (ζ, a)) (htW_ball5 ζ hζ a ha) (t_star (ζ, a)) (htstar_ball5 ζ hζ a ha)
    have hFW_w : F_W (t_W (ζ, a)) (ζ, a) = 0 :=
      (htW_iff ζ (Metric.ball_subset_ball hϱ₆_ϱ₅ hζ) a (Metric.ball_subset_ball hσ₆_σ₅ ha)
        (t_W (ζ, a)) (htW_ball5 ζ hζ a ha)).mpr rfl
    have hF_s : F (t_star (ζ, a)) (ζ, a) = 0 :=
      hF_eq0 ζ (Metric.ball_subset_ball hϱ₆_Ck hζ) a (Metric.ball_subset_ball hσ₆_Cσ ha)
    rw [hFW_w, zero_sub, norm_neg] at h1
    have h2 : ‖F_W (t_star (ζ, a)) (ζ, a)‖ = ‖F_W (t_star (ζ, a)) (ζ, a) - F (t_star (ζ, a)) (ζ, a)‖ := by
      rw [hF_s, sub_zero]
    rw [h2] at h1
    have h3 := hFW_F_diff_bd ζ hζ a ha (t_star (ζ, a)) (hε5_ε4 (htstar_ball5 ζ hζ a ha))
    calc ‖t_W (ζ, a) - t_star (ζ, a)‖
        ≤ 2 * ‖clmInv B_FW‖ * ‖F_W (t_star (ζ, a)) (ζ, a) - F (t_star (ζ, a)) (ζ, a)‖ := h1
      _ ≤ 2 * ‖clmInv B_FW‖ * (Real.sqrt (q - 1) * (‖C.a₀‖ + C.σ) * (C_u * C₃) * ‖ζ‖ ^ (p - e)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C_t * ‖ζ‖ ^ (p - e) := by dsimp [C_t]; ring
  have hΦ_zero_eq : ∀ ζ ∈ disc ϱ₆, ∀ a ∈ Metric.ball C.a₀ σ₆, ∀ i : Fin (q - 1),
      t_W (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ *
          (if l = ⟨n - 1 - q, by omega⟩ then Φ_tilde (t_W (ζ, a)) + ζ * r_Φ (ζ, t_W (ζ, a))
           else (h_s (t_W (ζ, a))) l + ζ * (r_s (ζ, t_W (ζ, a))) l) = 0 := by
    intro ζ hζ a ha i
    have hFW_w : F_W (t_W (ζ, a)) (ζ, a) = 0 :=
      (htW_iff ζ (Metric.ball_subset_ball hϱ₆_ϱ₅ hζ) a (Metric.ball_subset_ball hσ₆_σ₅ ha)
        (t_W (ζ, a)) (htW_ball5 ζ hζ a ha)).mpr rfl
    have hFi := congrArg (fun v : Cn (q - 1) => v i) hFW_w
    change t_W (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ *
          (if l = ⟨n - 1 - q, by omega⟩ then Φ_tilde (t_W (ζ, a)) + ζ * r_Φ (ζ, t_W (ζ, a))
           else (h_s (t_W (ζ, a))) l + ζ * (r_s (ζ, t_W (ζ, a))) l) = 0 at hFi
    exact hFi
  let res : Step10Ge2Data hq2 hq_lt C k t₀ h_s r_s t_star p C_u φ σ_g δ' Z_q :=
    { R₄ := R₄, ε₄ := ε₄, ϱ₆ := ϱ₆, σ₆ := σ₆, r_L := r_L, L_Γ := L_Γ, σ_φ := σ_φ, L_φ := L_φ,
      C₃ := C₃, M_G := M_G, C_t := C_t, t_W := t_W, Φ_tilde := Φ_tilde, r_Φ := r_Φ,
      hR₄_pos := hR₄_pos, hε₄_pos := hε₄_pos, hϱ₆_pos := hϱ₆_pos, hσ₆_pos := hσ₆_pos,
      hrL_pos := hrL_pos, hLΓ_nonneg := hLΓ_nonneg, hσφ_pos := hσφ_pos, hσφ_le := hσφ_le,
      hLφ_nonneg := hLφ_nonneg, hC₃ := hC₃, hMG_pos := hMG_pos, hC_t_nonneg := hC_t_nonneg,
      hϱ₆_Ck := hϱ₆_Ck, hσ₆_Cσ := hσ₆_Cσ, hϱ₆_R4 := hϱ₆_R4, hR4_rL := hR4_rL, hε4_rL := hε4_rL,
      hφ_lip := hφ_lip, hΓ_lip := hΓ_lip, hGhat_diff := hGhat_diff, hGhat_small := hGhat_small,
      hGhat_Zq := hGhat_Zq, hG_pow_bd := hG_pow_bd, hφG_diff := hφG_diff, hGn_diff_bd := hGn_diff_bd,
      hΦ_rΦ_eq := hΦ_rΦ_eq,
      htW_diff := htW_diff.mono (Set.prod_mono (Metric.ball_subset_ball hϱ₆_ϱ₅)
        (Metric.ball_subset_ball hσ₆_σ₅)),
      htW_ε4 := fun ζ hζ a ha => hε5_ε4 (htW_ball5 ζ hζ a ha),
      hts_ε4 := fun ζ hζ a ha => hε5_ε4 (htstar_ball5 ζ hζ a ha),
      ht_diff_bd := ht_diff_bd,
      hFW_zero_eq := hΦ_zero_eq }
  exact ⟨res⟩

private lemma step6_to_11_ge2 {n q : ℕ} (hq2 : 2 ≤ q) (hq_lt : q ≤ n - 1)
    {V : SetGerm0 n} (cd : CoverData n q V) (C : Prop31Chart n q V) (k : Fin C.P)
    {t₀ : Cn (q - 1)} {ε₀ δ₀ ε₁ : ℝ} {h_s : Cn (q - 1) → Cn (n - q)}
    {r_s : ℂ × Cn (q - 1) → Cn (n - q)}
    {t_star : ℂ × Cn (Nq n q) → Cn (q - 1)}
    (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ ε₀)
    (hϱ_le : C.ϱ k ≤ δ₀ ^ (1 / (C.e k : ℝ)))
    (hh_s : DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀))
    (hr_s : DifferentiableOn ℂ r_s (disc (δ₀ ^ (1 / (C.e k : ℝ))) ×ˢ Metric.ball t₀ ε₀))
    (ht_star_diff : DifferentiableOn ℂ t_star (disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ))
    (ht_star_maps : Set.MapsTo t_star (disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ) (Metric.ball t₀ ε₁))
    (ht_star_0 : t_star (0, C.a₀) = t₀)
    (hF_eq0 : ∀ ζ ∈ disc (C.ϱ k), ∀ a ∈ Metric.ball C.a₀ C.σ,
      (Cn.mk fun i : Fin (q - 1) => t_star (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ *
          ((h_s (t_star (ζ, a))) l + ζ * (r_s (ζ, t_star (ζ, a))) l)) = 0)
    (hF_bij : Function.Bijective (fderiv ℂ (fun t : Cn (q - 1) =>
      Cn.mk fun i : Fin (q - 1) => t i - planeCoeff C.a₀ i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q), planeCoeff C.a₀ i ⟨l.val + 1, by omega⟩ *
          ((h_s t) l + (0 : ℂ) * (r_s (0, t)) l)) t₀))
    (hG_repV : (fun p : ℂ × Cn (q - 1) =>
        joinTU (p.1 ^ C.e k • p.2) (p.1 ^ C.e k)
          (p.1 ^ C.e k • h_s p.2 + p.1 ^ (C.e k + 1) • r_s p)) ''
        (puncturedDisc (δ₀ ^ (1 / (C.e k : ℝ))) ×ˢ Metric.ball t₀ ε₀) ⊆ cd.repVq)
    (hγ_eq : ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ disc (C.ϱ k),
      C.γ k (ζ, a) = joinTU (ζ ^ C.e k • t_star (ζ, a)) (ζ ^ C.e k)
        (ζ ^ C.e k • h_s (t_star (ζ, a)) + ζ ^ (C.e k + 1) • r_s (ζ, t_star (ζ, a))))
    {p : ℕ} (hp_ge : C.e k + 1 ≤ p)
    {h₀_fn : Cn n → ℂ} (hh₀_smooth : SmoothNear h₀_fn 0)
    (hh₀_ord : ∀ a ∈ Metric.ball C.a₀ C.σ, (p : ℕ∞) ≤ ord fun ζ => h₀_fn (C.γ k (ζ, a)))
    {ε_g σ_g C_u : ℝ} {φ : Cn (n - 1) → ℂ}
    (hε_g : 0 < ε_g) (hσ_g : 0 < σ_g) (hC_u : 0 < C_u)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : Cn (n - 1)) σ_g))
    (hφ_maps : Set.MapsTo φ (Metric.ball (0 : Cn (n - 1)) σ_g) (Metric.ball (0 : ℂ) ε_g))
    (hφ0 : φ 0 = 0)
    (hbound : ∀ z_hat ∈ Metric.ball (0 : Cn (n - 1)) σ_g, ∀ z_n ∈ Metric.ball (0 : ℂ) ε_g,
      ‖z_n - φ z_hat‖ ≤ C_u * ‖h₀_fn (joinHat (by omega) z_hat z_n)‖)
    {δ' r_ball ε' : ℝ} {Z_q : Set (Cn (n - 1))}
    (hδ' : 0 < δ') (hr_ball : 0 < r_ball) (hε' : 0 < ε') (h0_Zq : (0 : Cn (n - 1)) ∈ Z_q)
    (hZ_mem : ∀ z ∈ cd.repVq ∩ {z : Cn n | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) δ' ∧
        projRest (n - 1) z ∈ Metric.ball (0 : Cn (n - (n - 1))) ε'},
      projFirst (n - 1) z ∈ Z_q)
    {W_q_set : Set (Cn n)}
    (hW_mem : ∀ w ∈ Z_q ∩ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g),
      joinHat (by omega) w (φ w) ∈ W_q_set) :
    ∃ (ϱ₆ σ₆ C_diff : ℝ) (γ_W : ℂ × Cn (Nq n q) → Cn n),
      0 < ϱ₆ ∧ 0 < σ₆ ∧ 0 ≤ C_diff ∧ ϱ₆ ≤ C.ϱ k ∧ σ₆ ≤ C.σ ∧
      DifferentiableOn ℂ γ_W (disc ϱ₆ ×ˢ Metric.ball C.a₀ σ₆) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, γ_W (0, a) = 0) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ W_q_set) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ planeChart (by omega : 1 ≤ q) a) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ord (fun ζ => γ_W (ζ, a)) = (C.e k : ℕ∞)) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, ‖γ_W (ζ, a) - C.γ k (ζ, a)‖ ≤ C_diff * ‖ζ‖ ^ p) := by
  have hn : 1 ≤ n := by omega
  have hq1 : 1 ≤ q := by omega
  have hqn : q ≤ n := by omega
  let e : ℕ := C.e k
  have he_pos : 1 ≤ e := C.he k
  let G : ℂ × Cn (q - 1) → Cn n := ge2_G e h_s r_s
  let Γ_s : ℂ × Cn (q - 1) → Cn n := ge2_Γs h_s r_s
  let G_hat : ℂ × Cn (q - 1) → Cn (n - 1) := ge2_Ghat e h_s r_s
  have hG_eq_smul : ∀ ζ : ℂ, ∀ t : Cn (q - 1), G (ζ, t) = ζ ^ e • Γ_s (ζ, t) := by
    intro ζ t
    dsimp [G, Γ_s, ge2_G, ge2_Γs]
    have hu : ζ ^ e • (h_s t + ζ • r_s (ζ, t)) = ζ ^ e • h_s t + ζ ^ (e + 1) • r_s (ζ, t) := by
      rw [smul_add, smul_smul, pow_succ]
    rw [← joinTU_smul_all (ζ ^ e) t 1 (h_s t + ζ • r_s (ζ, t)), mul_one, hu]
  rcases step6_to_10_ge2 hq2 hq_lt cd C k hε₀ hδ₀ hε₁ hε₁_le hϱ_le hh_s hr_s
      ht_star_diff ht_star_maps ht_star_0 hF_eq0 hF_bij hG_repV hγ_eq hp_ge hh₀_smooth hh₀_ord
      hε_g hσ_g hC_u hφ_diff hφ_maps hφ0 hbound hδ' hr_ball hε' h0_Zq hZ_mem with
    ⟨⟨R₄, ε₄, ϱ₆, σ₆, r_L, L_Γ, σ_φ, L_φ, C₃, M_G, C_t, t_W, Φ_tilde, r_Φ,
      hR₄_pos, hε₄_pos, hϱ₆_pos, hσ₆_pos, hrL_pos, hLΓ_nonneg, hσφ_pos, hσφ_le, hLφ_nonneg,
      hC₃, hMG_pos, hC_t_nonneg, hϱ₆_Ck, hσ₆_Cσ, hϱ₆_R4, hR4_rL, hε4_rL, hφ_lip, hΓ_lip,
      hGhat_diff, hGhat_small, hGhat_Zq, hG_pow_bd, hφG_diff, hGn_diff_bd, hΦ_rΦ_eq,
      htW_diff, htW_ε4, hts_ε4, ht_diff_bd, hFW_zero_eq⟩⟩
  let j_last : Fin (n - q) := ⟨n - 1 - q, by omega⟩
  let tailW : Fin (n - q) → Cn (q - 1) → ℂ → ℂ := fun l t ζ =>
    if l = j_last then Φ_tilde t + ζ * r_Φ (ζ, t)
    else (h_s t) l + ζ * (r_s (ζ, t)) l
  let G_W : ℂ × Cn (q - 1) → Cn n := fun p => joinHat hn (G_hat p) (φ (G_hat p))
  let γ_W : ℂ × Cn (Nq n q) → Cn n := fun p => G_W (p.1, t_W p)
  have hγW_diff : DifferentiableOn ℂ γ_W (disc ϱ₆ ×ˢ Metric.ball C.a₀ σ₆) := by
    have hpair : DifferentiableOn ℂ (fun p : ℂ × Cn (Nq n q) => (p.1, t_W p))
        (disc ϱ₆ ×ˢ Metric.ball C.a₀ σ₆) :=
      differentiable_fst.differentiableOn.prodMk htW_diff
    have hpair_maps : Set.MapsTo (fun p : ℂ × Cn (Nq n q) => (p.1, t_W p))
        (disc ϱ₆ ×ˢ Metric.ball C.a₀ σ₆) (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄) := by
      rintro ⟨ζ, a⟩ ⟨hζ, ha⟩
      exact ⟨Metric.ball_subset_ball hϱ₆_R4 hζ, htW_ε4 ζ hζ a ha⟩
    have hGW_diff : DifferentiableOn ℂ G_W (Metric.ball (0 : ℂ) R₄ ×ˢ Metric.ball t₀ ε₄) :=
      (joinHatCLM hn).differentiable.comp_differentiableOn
        (hGhat_diff.prodMk hφG_diff)
    exact hGW_diff.comp hpair hpair_maps
  have hγW_zero : ∀ a ∈ Metric.ball C.a₀ σ₆, γ_W (0, a) = 0 := by
    intro a _
    change joinHat hn (projFirst (n - 1) (G (0, t_W (0, a))))
      (φ (projFirst (n - 1) (G (0, t_W (0, a))))) = 0
    rw [hG_eq_smul, zero_pow (by omega), zero_smul, map_zero, hφ0]
    exact (joinHat_zero_left hn 0).trans (zero_smul _ _)
  have hγW_Wq : ∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ W_q_set := fun a ha ζ hζ =>
    hW_mem _ (hGhat_Zq ζ (Metric.ball_subset_ball hϱ₆_R4 hζ) (t_W (ζ, a))
      (htW_ε4 ζ hζ a ha))
  have hγW_plane : ∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ planeChart hq1 a := by
    intro a ha ζ hζ
    rw [mem_planeChart_iff hq1 hqn]
    by_cases hζ0 : ζ = 0
    · subst hζ0
      have h0 : γ_W (0, a) = 0 := hγW_zero a ha
      simp [h0]
    · have htW_ball : t_W (ζ, a) ∈ Metric.ball t₀ ε₄ := htW_ε4 ζ hζ a ha
      have hζ_R4 : ζ ∈ Metric.ball (0 : ℂ) R₄ := Metric.ball_subset_ball hϱ₆_R4 hζ
      intro i
      have hi_lt : i.val < n - 1 := by omega
      have hcoord_i : γ_W (ζ, a) ⟨i.val, by omega⟩ = ζ ^ e * t_W (ζ, a) i := by
        change joinHat hn (projFirst (n - 1) (G (ζ, t_W (ζ, a)))) _ ⟨i.val, by omega⟩ = _
        rw [joinHat_projFirst_lt hn _ _ ⟨i.val, by omega⟩ hi_lt]
        dsimp [G, ge2_G]
        rw [joinTU_coord_lt_cmp hq1 hqn]
        simp
      have hcoord_q : γ_W (ζ, a) ⟨q - 1, by omega⟩ = ζ ^ e := by
        have hq_lt' : q - 1 < n - 1 := by omega
        change joinHat hn (projFirst (n - 1) (G (ζ, t_W (ζ, a)))) _ ⟨q - 1, by omega⟩ = _
        rw [joinHat_projFirst_lt hn _ _ ⟨q - 1, by omega⟩ hq_lt']
        dsimp [G, ge2_G]
        exact joinTU_coord_q_cmp hq1 hqn _ _ _
      have hcoord_tail : ∀ l : Fin (n - q),
          γ_W (ζ, a) ⟨q + l.val, by omega⟩ = ζ ^ e * tailW l (t_W (ζ, a)) ζ := by
        intro l
        dsimp [tailW]
        split_ifs with hl
        · subst hl
          have hj_eq : (⟨q + j_last.val, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp [j_last]; omega)
          rw [hj_eq]
          dsimp [γ_W, G_W]
          rw [joinHat_last]
          exact hΦ_rΦ_eq ζ hζ_R4 (t_W (ζ, a)) htW_ball
        · have hl_lt : q + l.val < n - 1 := by
            have := Fin.val_ne_of_ne hl
            dsimp [j_last] at this
            omega
          change joinHat hn (projFirst (n - 1) (G (ζ, t_W (ζ, a)))) _ ⟨q + l.val, by omega⟩ = _
          rw [joinHat_projFirst_lt hn _ _ ⟨q + l.val, by omega⟩ hl_lt]
          dsimp [G, ge2_G]
          rw [joinTU_coord_gt_cmp hq1 hqn]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [pow_succ]
          ring
      have hsum_eq : (∑ j : Fin (n + 1 - q), planeCoeff a i j * γ_W (ζ, a) ⟨q - 1 + j.val, by omega⟩) =
          ζ ^ e * (planeCoeff a i ⟨0, by omega⟩ +
            ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ * tailW l (t_W (ζ, a)) ζ) := by
        let e_idx : Fin ((n - q) + 1) ≃ Fin (n + 1 - q) := finCongr (by omega)
        rw [← Fintype.sum_equiv e_idx
          (fun j : Fin ((n - q) + 1) => planeCoeff a i (e_idx j) *
            γ_W (ζ, a) ⟨q - 1 + (e_idx j).val, by omega⟩) _ (fun _ => rfl)]
        rw [Fin.sum_univ_succ]
        have h0_eq : e_idx 0 = ⟨0, by omega⟩ := Fin.ext rfl
        have hidx0 : (⟨q - 1 + (e_idx 0).val, by omega⟩ : Fin n) = ⟨q - 1, by omega⟩ :=
          Fin.ext (by simp [h0_eq])
        rw [hidx0, h0_eq, hcoord_q, mul_add, Finset.mul_sum,
          mul_comm (planeCoeff a i ⟨0, by omega⟩) (ζ ^ e)]
        refine congrArg (ζ ^ e * planeCoeff a i ⟨0, by omega⟩ + ·)
          (Finset.sum_congr rfl fun l _ => ?_)
        have hl_eq : e_idx l.succ = ⟨l.val + 1, by omega⟩ := Fin.ext rfl
        have hidx_l : (⟨q - 1 + (e_idx l.succ).val, by omega⟩ : Fin n) = ⟨q + l.val, by omega⟩ :=
          Fin.ext (by dsimp [e_idx]; omega)
        rw [hidx_l, hl_eq, hcoord_tail l]
        ring
      have hFi := hFW_zero_eq ζ hζ a ha i
      change t_W (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
          ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ * tailW l (t_W (ζ, a)) ζ = 0 at hFi
      rw [hcoord_i, hsum_eq]
      congr 1
      linear_combination hFi
  let C_γ : ℝ := (1 + L_φ) * M_G
  have hCγ_nonneg : 0 ≤ C_γ := by positivity
  have hγW_ord : ∀ a ∈ Metric.ball C.a₀ σ₆, ord (fun ζ => γ_W (ζ, a)) = (e : ℕ∞) := by
    intro a ha
    refine ord_eq_of_coord_pow_bound_cmp hϱ₆_pos hCγ_nonneg
      (hγW_diff.comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
        fun ζ hζ => ⟨hζ, ha⟩) ⟨q - 1, by omega⟩ ?_ ?_
    · intro ζ _
      have hq_lt' : q - 1 < n - 1 := by omega
      change joinHat hn (projFirst (n - 1) (G (ζ, t_W (ζ, a)))) _ ⟨q - 1, by omega⟩ = _
      rw [joinHat_projFirst_lt hn _ _ ⟨q - 1, by omega⟩ hq_lt']
      dsimp [G, ge2_G]
      exact joinTU_coord_q_cmp hq1 hqn _ _ _
    · intro ζ hζ
      have hζ_R4 : ζ ∈ Metric.ball (0 : ℂ) R₄ := Metric.ball_subset_ball hϱ₆_R4 hζ
      have htW_ball : t_W (ζ, a) ∈ Metric.ball t₀ ε₄ := htW_ε4 ζ hζ a ha
      have hGhat_bd' : ‖G_hat (ζ, t_W (ζ, a))‖ ≤ M_G * ‖ζ‖ ^ e :=
        (Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projFirst_le (Nat.sub_le n 1) _).trans
          (hG_pow_bd ζ hζ_R4 (t_W (ζ, a)) htW_ball)
      have hGhat_σφ : G_hat (ζ, t_W (ζ, a)) ∈ Metric.ball (0 : Cn (n - 1)) σ_φ :=
        Metric.ball_subset_ball (min_le_right _ _) (hGhat_small _ ⟨hζ_R4, htW_ball⟩)
      have h0_σφ : (0 : Cn (n - 1)) ∈ Metric.ball (0 : Cn (n - 1)) σ_φ := by simp [hσφ_pos]
      have hφ_bd' : ‖φ (G_hat (ζ, t_W (ζ, a)))‖ ≤ L_φ * (M_G * ‖ζ‖ ^ e) := calc
        ‖φ (G_hat (ζ, t_W (ζ, a)))‖ = ‖φ (G_hat (ζ, t_W (ζ, a))) - φ 0‖ := by simp [hφ0]
        _ ≤ L_φ * ‖G_hat (ζ, t_W (ζ, a)) - 0‖ := hφ_lip _ hGhat_σφ _ h0_σφ
        _ = L_φ * ‖G_hat (ζ, t_W (ζ, a))‖ := by simp
        _ ≤ L_φ * (M_G * ‖ζ‖ ^ e) := mul_le_mul_of_nonneg_left hGhat_bd' hLφ_nonneg
      calc ‖γ_W (ζ, a)‖
          ≤ ‖projFirst (n - 1) (γ_W (ζ, a))‖ + ‖γ_W (ζ, a) ⟨n - 1, by omega⟩‖ :=
            norm_le_projFirst_add_last hn _
        _ = ‖G_hat (ζ, t_W (ζ, a))‖ + ‖φ (G_hat (ζ, t_W (ζ, a)))‖ := by
            simp [γ_W, G_W]
        _ ≤ M_G * ‖ζ‖ ^ e + L_φ * (M_G * ‖ζ‖ ^ e) := add_le_add hGhat_bd' hφ_bd'
        _ = C_γ * ‖ζ‖ ^ e := by dsimp [C_γ]; ring
  let C_diff : ℝ := (1 + L_φ) * (L_Γ * C_t) + C_u * C₃
  have hCdiff_nonneg : 0 ≤ C_diff := by positivity
  refine ⟨ϱ₆, σ₆, C_diff, γ_W, hϱ₆_pos, hσ₆_pos, hCdiff_nonneg, hϱ₆_Ck, hσ₆_Cσ,
    hγW_diff, hγW_zero, hγW_Wq, hγW_plane, hγW_ord, ?_⟩
  intro a ha ζ hζ
  have hζ_R4 : ζ ∈ Metric.ball (0 : ℂ) R₄ := Metric.ball_subset_ball hϱ₆_R4 hζ
  have hζ_Ck : ζ ∈ disc (C.ϱ k) := Metric.ball_subset_ball hϱ₆_Ck hζ
  have ha_Cσ : a ∈ Metric.ball C.a₀ C.σ := Metric.ball_subset_ball hσ₆_Cσ ha
  have htW_ball : t_W (ζ, a) ∈ Metric.ball t₀ ε₄ := htW_ε4 ζ hζ a ha
  have hts_ball : t_star (ζ, a) ∈ Metric.ball t₀ ε₄ := hts_ε4 ζ hζ a ha
  have hp_mem_L : ∀ t ∈ Metric.ball t₀ ε₄, (ζ, t) ∈ Metric.ball (0, t₀) r_L := by
    intro t ht
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have hζ1 : ‖ζ‖ < R₄ := by simpa using hζ_R4
      simpa [dist_zero_right] using hζ1.trans_le hR4_rL
    · have ht1 : dist t t₀ < ε₄ := Metric.mem_ball.mp ht
      linarith
  have hGhat_lip : ‖G_hat (ζ, t_W (ζ, a)) - G_hat (ζ, t_star (ζ, a))‖ ≤
      (L_Γ * C_t) * ‖ζ‖ ^ p := by
    have hfac : G_hat (ζ, t_W (ζ, a)) - G_hat (ζ, t_star (ζ, a)) =
        ζ ^ e • (projFirst (n - 1) (Γ_s (ζ, t_W (ζ, a))) -
          projFirst (n - 1) (Γ_s (ζ, t_star (ζ, a)))) := by
      change projFirst (n - 1) (G (ζ, t_W (ζ, a))) - projFirst (n - 1) (G (ζ, t_star (ζ, a))) = _
      rw [hG_eq_smul, hG_eq_smul, map_smul, map_smul, smul_sub]
    rw [hfac, norm_smul, norm_pow]
    have hlip := hΓ_lip _ (hp_mem_L _ htW_ball) _ (hp_mem_L _ hts_ball)
    have hnorm_prod : ‖(ζ, t_W (ζ, a)) - (ζ, t_star (ζ, a))‖ = ‖t_W (ζ, a) - t_star (ζ, a)‖ := by
      change ‖(ζ - ζ, t_W (ζ, a) - t_star (ζ, a))‖ = _
      rw [sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    rw [hnorm_prod] at hlip
    have hts_diff := hlip.trans (mul_le_mul_of_nonneg_left (ht_diff_bd ζ hζ a ha) hLΓ_nonneg)
    have hp_split : p = e + (p - e) := by omega
    calc ‖ζ‖ ^ e * ‖projFirst (n - 1) (Γ_s (ζ, t_W (ζ, a))) - projFirst (n - 1) (Γ_s (ζ, t_star (ζ, a)))‖
        ≤ ‖ζ‖ ^ e * (L_Γ * (C_t * ‖ζ‖ ^ (p - e))) :=
          mul_le_mul_of_nonneg_left hts_diff (pow_nonneg (norm_nonneg _) _)
      _ = (L_Γ * C_t) * (‖ζ‖ ^ e * ‖ζ‖ ^ (p - e)) := by ring
      _ = (L_Γ * C_t) * ‖ζ‖ ^ p := by rw [← pow_add, ← hp_split]
  have hlast_lip : ‖φ (G_hat (ζ, t_W (ζ, a))) - (C.γ k (ζ, a)) ⟨n - 1, by omega⟩‖ ≤
      (L_φ * (L_Γ * C_t) + C_u * C₃) * ‖ζ‖ ^ p := by
    rw [hγ_eq a ha_Cσ ζ hζ_Ck]
    change ‖φ (G_hat (ζ, t_W (ζ, a))) - (G (ζ, t_star (ζ, a))) ⟨n - 1, by omega⟩‖ ≤ _
    have hGhat_w : G_hat (ζ, t_W (ζ, a)) ∈ Metric.ball (0 : Cn (n - 1)) σ_φ :=
      Metric.ball_subset_ball (min_le_right _ _) (hGhat_small _ ⟨hζ_R4, htW_ball⟩)
    have hGhat_s : G_hat (ζ, t_star (ζ, a)) ∈ Metric.ball (0 : Cn (n - 1)) σ_φ :=
      Metric.ball_subset_ball (min_le_right _ _) (hGhat_small _ ⟨hζ_R4, hts_ball⟩)
    have h1 := hφ_lip _ hGhat_w _ hGhat_s
    have h2 := hGn_diff_bd ζ hζ_R4 (t_star (ζ, a)) hts_ball
    rw [norm_sub_rev] at h2
    calc ‖φ (G_hat (ζ, t_W (ζ, a))) - (G (ζ, t_star (ζ, a))) ⟨n - 1, by omega⟩‖
        = ‖(φ (G_hat (ζ, t_W (ζ, a))) - φ (G_hat (ζ, t_star (ζ, a)))) +
            (φ (G_hat (ζ, t_star (ζ, a))) - (G (ζ, t_star (ζ, a))) ⟨n - 1, by omega⟩)‖ := by
            congr 1; ring
      _ ≤ ‖φ (G_hat (ζ, t_W (ζ, a))) - φ (G_hat (ζ, t_star (ζ, a)))‖ +
            ‖φ (G_hat (ζ, t_star (ζ, a))) - (G (ζ, t_star (ζ, a))) ⟨n - 1, by omega⟩‖ :=
          norm_add_le _ _
      _ ≤ L_φ * ‖G_hat (ζ, t_W (ζ, a)) - G_hat (ζ, t_star (ζ, a))‖ + (C_u * C₃) * ‖ζ‖ ^ p :=
          add_le_add h1 h2
      _ ≤ L_φ * ((L_Γ * C_t) * ‖ζ‖ ^ p) + (C_u * C₃) * ‖ζ‖ ^ p :=
          add_le_add (mul_le_mul_of_nonneg_left hGhat_lip hLφ_nonneg) le_rfl
      _ = (L_φ * (L_Γ * C_t) + C_u * C₃) * ‖ζ‖ ^ p := by ring
  have hfirst_eq : projFirst (n - 1) (γ_W (ζ, a) - C.γ k (ζ, a)) =
      G_hat (ζ, t_W (ζ, a)) - G_hat (ζ, t_star (ζ, a)) := by
    rw [map_sub]
    congr 1
    · dsimp [γ_W, G_W]; simp
    · rw [hγ_eq a ha_Cσ ζ hζ_Ck]; rfl
  have hlast_eq : (γ_W (ζ, a) - C.γ k (ζ, a)) ⟨n - 1, by omega⟩ =
      φ (G_hat (ζ, t_W (ζ, a))) - (C.γ k (ζ, a)) ⟨n - 1, by omega⟩ := by
    simp [γ_W, G_W]
  calc ‖γ_W (ζ, a) - C.γ k (ζ, a)‖
      ≤ ‖projFirst (n - 1) (γ_W (ζ, a) - C.γ k (ζ, a))‖ +
          ‖(γ_W (ζ, a) - C.γ k (ζ, a)) ⟨n - 1, by omega⟩‖ :=
        norm_le_projFirst_add_last hn _
    _ = ‖G_hat (ζ, t_W (ζ, a)) - G_hat (ζ, t_star (ζ, a))‖ +
          ‖φ (G_hat (ζ, t_W (ζ, a))) - (C.γ k (ζ, a)) ⟨n - 1, by omega⟩‖ := by
        rw [hfirst_eq, hlast_eq]
    _ ≤ (L_Γ * C_t) * ‖ζ‖ ^ p + (L_φ * (L_Γ * C_t) + C_u * C₃) * ‖ζ‖ ^ p :=
        add_le_add hGhat_lip hlast_lip
    _ = C_diff * ‖ζ‖ ^ p := by dsimp [C_diff]; ring

private lemma step12_q1 {n q : ℕ} (hq1 : q = 1) (hq_lt : q ≤ n - 1)
    {V : SetGerm0 n} (cd : CoverData n q V) (C : Prop31Chart n q V) (k : Fin C.P)
    {δ₀ : ℝ} {h_s : Cn (n - q)} {r_s : ℂ → Cn (n - q)}
    (hδ₀ : 0 < δ₀) (hϱ_le : C.ϱ k ≤ δ₀ ^ (1 / (C.e k : ℝ)))
    (hr_s : DifferentiableOn ℂ r_s (disc (δ₀ ^ (1 / (C.e k : ℝ)))))
    (hG_repV : (fun ζ : ℂ =>
        joinTU (0 : Cn (q - 1)) (ζ ^ C.e k) (ζ ^ C.e k • h_s + ζ ^ (C.e k + 1) • r_s ζ)) ''
        puncturedDisc (δ₀ ^ (1 / (C.e k : ℝ))) ⊆ cd.repVq)
    (hγ_eq : ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ disc (C.ϱ k),
      C.γ k (ζ, a) = joinTU (0 : Cn (q - 1)) (ζ ^ C.e k)
        (ζ ^ C.e k • h_s + ζ ^ (C.e k + 1) • r_s ζ))
    {p : ℕ} {h₀_fn : Cn n → ℂ} (hh₀_smooth : SmoothNear h₀_fn 0)
    (hh₀_ord : ∀ a ∈ Metric.ball C.a₀ C.σ, (p : ℕ∞) ≤ ord fun ζ => h₀_fn (C.γ k (ζ, a)))
    {ε_g σ_g C_u : ℝ} {φ : Cn (n - 1) → ℂ}
    (hε_g : 0 < ε_g) (hσ_g : 0 < σ_g) (hC_u : 0 < C_u)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : Cn (n - 1)) σ_g))
    (hφ0 : φ 0 = 0)
    (hbound : ∀ z_hat ∈ Metric.ball (0 : Cn (n - 1)) σ_g, ∀ z_n ∈ Metric.ball (0 : ℂ) ε_g,
      ‖z_n - φ z_hat‖ ≤ C_u * ‖h₀_fn (joinHat (by omega) z_hat z_n)‖)
    {δ' r_ball ε' : ℝ} {Z_q : Set (Cn (n - 1))}
    (hδ' : 0 < δ') (hr_ball : 0 < r_ball) (hε' : 0 < ε') (h0_Zq : (0 : Cn (n - 1)) ∈ Z_q)
    (hZ_mem : ∀ z ∈ cd.repVq ∩ {z : Cn n | projFirst (n - 1) z ∈ Metric.ball (0 : Cn (n - 1)) δ' ∧
        projRest (n - 1) z ∈ Metric.ball (0 : Cn (n - (n - 1))) ε'},
      projFirst (n - 1) z ∈ Z_q)
    {W_q_set : Set (Cn n)}
    (hW_mem : ∀ w ∈ Z_q ∩ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g),
      joinHat (by omega) w (φ w) ∈ W_q_set) :
    ∃ (ϱ₆ σ₆ C_diff : ℝ) (γ_W : ℂ × Cn (Nq n q) → Cn n),
      0 < ϱ₆ ∧ 0 < σ₆ ∧ 0 ≤ C_diff ∧ ϱ₆ ≤ C.ϱ k ∧ σ₆ ≤ C.σ ∧
      DifferentiableOn ℂ γ_W (disc ϱ₆ ×ˢ Metric.ball C.a₀ σ₆) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, γ_W (0, a) = 0) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ W_q_set) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ planeChart (by omega : 1 ≤ q) a) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ord (fun ζ => γ_W (ζ, a)) = (C.e k : ℕ∞)) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, ‖γ_W (ζ, a) - C.γ k (ζ, a)‖ ≤ C_diff * ‖ζ‖ ^ p) := by
  have hn : 1 ≤ n := by omega
  have hq_pos : 1 ≤ q := by omega
  have hqn : q ≤ n := by omega
  let e : ℕ := C.e k
  have he_pos : 1 ≤ e := C.he k
  let G : ℂ → Cn n := fun ζ => joinTU (0 : Cn (q - 1)) (ζ ^ e) (ζ ^ e • h_s + ζ ^ (e + 1) • r_s ζ)
  let R_δ : ℝ := δ₀ ^ (1 / (e : ℝ))
  have hRδ_pos : 0 < R_δ := Real.rpow_pos_of_pos hδ₀ _
  have hγk_diff : DifferentiableOn ℂ (fun ζ => C.γ k (ζ, C.a₀)) (disc (C.ϱ k)) :=
    (C.holo_γ k).comp (differentiable_id.prodMk (differentiable_const C.a₀)).differentiableOn
      fun ζ hζ => ⟨hζ, by simp [C.hσ]⟩
  have hγk_0 : C.γ k (0, C.a₀) = 0 := C.γ_zero C.a₀ (by simp [C.hσ]) k
  obtain ⟨ϱ₃, C₃, hϱ₃, hC₃, hϱ₃_le, hsheet⟩ :=
    sheetContact.2 hn (C.hϱ k) hγk_diff hγk_0 hh₀_smooth (hh₀_ord C.a₀ (by simp [C.hσ]))
  obtain ⟨σ_φ, L_φ, hσφ_pos, hσφ_le, hLφ_nonneg, hφ_lip⟩ :=
    local_lipschitz_of_differentiableOn hσ_g hφ_diff
  let Γ_s : ℂ → Cn n := fun ζ => joinTU (0 : Cn (q - 1)) 1 (h_s + ζ • r_s ζ)
  have hG_eq_smul : ∀ ζ : ℂ, G ζ = ζ ^ e • Γ_s ζ := by
    intro ζ
    dsimp [G, Γ_s]
    have hu : ζ ^ e • (h_s + ζ • r_s ζ) = ζ ^ e • h_s + ζ ^ (e + 1) • r_s ζ := by
      rw [smul_add, smul_smul, pow_succ]
    rw [← joinTU_smul_all (ζ ^ e) 0 1 (h_s + ζ • r_s ζ), smul_zero, mul_one, hu]
  have hΓ_diff : DifferentiableOn ℂ Γ_s (disc R_δ) :=
    differentiableOn_joinTU hq_pos hqn
      (differentiable_const (0 : Cn (q - 1))).differentiableOn
      (differentiable_const (1 : ℂ)).differentiableOn
      ((differentiable_const h_s).differentiableOn.add
        (differentiable_id.differentiableOn.smul hr_s))
  have hG_diff : DifferentiableOn ℂ G (disc R_δ) := by
    have heq : G = fun ζ => ζ ^ e • Γ_s ζ := funext hG_eq_smul
    rw [heq]
    exact (differentiable_id.pow e).differentiableOn.smul hΓ_diff
  have hΓ_cont0 : ContinuousAt Γ_s 0 := hΓ_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hRδ_pos)
  obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ :=
    Metric.eventually_nhds_iff.mp (hΓ_cont0.eventually (Metric.ball_mem_nhds (Γ_s 0) zero_lt_one))
  let M_G : ℝ := ‖Γ_s 0‖ + 1
  have hMG_pos : 0 < M_G := by positivity
  let m_small : ℝ := min (min (min δ' σ_φ) (min ε' ε_g)) r_ball
  have hm_small_pos : 0 < m_small := lt_min (lt_min (lt_min hδ' hσφ_pos) (lt_min hε' hε_g)) hr_ball
  let ϱ₆ : ℝ := min (min (min ϱ₃ (C.ϱ k)) (min r_b 1)) (m_small / (2 * M_G))
  have hϱ₆_pos : 0 < ϱ₆ :=
    lt_min (lt_min (lt_min hϱ₃ (C.hϱ k)) (lt_min hr_b_pos zero_lt_one)) (div_pos hm_small_pos (by positivity))
  have hϱ₆_ϱ₃ : ϱ₆ ≤ ϱ₃ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hϱ₆_Ck : ϱ₆ ≤ C.ϱ k := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hϱ₆_Rδ : ϱ₆ ≤ R_δ := hϱ₆_Ck.trans hϱ_le
  have hϱ₆_rb : ϱ₆ ≤ r_b := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hϱ₆_1 : ϱ₆ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ₆_m : ϱ₆ ≤ m_small / (2 * M_G) := min_le_right _ _
  have hG_bd : ∀ ζ ∈ disc ϱ₆, ‖G ζ‖ ≤ M_G * ‖ζ‖ ^ e := by
    intro ζ hζ
    have h1 := hr_b_sub ((Metric.mem_ball.mp hζ).trans_le hϱ₆_rb)
    rw [dist_eq_norm] at h1
    have hMG : ‖Γ_s ζ‖ ≤ M_G := calc
      ‖Γ_s ζ‖ = ‖(Γ_s ζ - Γ_s 0) + Γ_s 0‖ := by abel_nf
      _ ≤ ‖Γ_s ζ - Γ_s 0‖ + ‖Γ_s 0‖ := norm_add_le _ _
      _ ≤ 1 + ‖Γ_s 0‖ := by linarith
      _ = M_G := by ring
    rw [hG_eq_smul, norm_smul, norm_pow, mul_comm (‖ζ‖ ^ e) _]
    exact mul_le_mul_of_nonneg_right hMG (pow_nonneg (norm_nonneg _) _)
  have hG_small : ∀ ζ ∈ disc ϱ₆, ‖G ζ‖ < m_small := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ < ϱ₆ := by simpa [disc] using hζ
    have hpow : ‖ζ‖ ^ e ≤ ‖ζ‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg _) (hζ1.trans_le hϱ₆_1).le he_pos
    have h1 := (hG_bd ζ hζ).trans (mul_le_mul_of_nonneg_left hpow hMG_pos.le)
    have h2 : M_G * ‖ζ‖ < M_G * (m_small / (2 * M_G)) :=
      mul_lt_mul_of_pos_left (hζ1.trans_le hϱ₆_m) hMG_pos
    have h3 : M_G * (m_small / (2 * M_G)) = m_small / 2 := by field_simp
    linarith
  let γ_W : ℂ × Cn (Nq n q) → Cn n := fun p =>
    joinHat hn (projFirst (n - 1) (G p.1)) (φ (projFirst (n - 1) (G p.1)))
  have hGhat_small : ∀ ζ ∈ disc ϱ₆,
      projFirst (n - 1) (G ζ) ∈ Metric.ball (0 : Cn (n - 1)) (min δ' σ_φ) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right]
    exact (Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projFirst_le (Nat.sub_le n 1) _).trans_lt
      ((hG_small ζ hζ).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hγW_diff : DifferentiableOn ℂ γ_W (disc ϱ₆ ×ˢ Metric.ball C.a₀ C.σ) := by
    have hG_sub : DifferentiableOn ℂ (fun p : ℂ × Cn (Nq n q) => G p.1)
        (disc ϱ₆ ×ˢ Metric.ball C.a₀ C.σ) :=
      hG_diff.comp differentiable_fst.differentiableOn
        fun p hp => Metric.ball_subset_ball hϱ₆_Rδ hp.1
    have hGhat_sub : DifferentiableOn ℂ (fun p : ℂ × Cn (Nq n q) => projFirst (n - 1) (G p.1))
        (disc ϱ₆ ×ˢ Metric.ball C.a₀ C.σ) :=
      (projFirst (n - 1)).differentiable.comp_differentiableOn hG_sub
    have hφ_sub : DifferentiableOn ℂ (fun p : ℂ × Cn (Nq n q) => φ (projFirst (n - 1) (G p.1)))
        (disc ϱ₆ ×ˢ Metric.ball C.a₀ C.σ) :=
      hφ_diff.comp hGhat_sub fun p hp =>
        Metric.ball_subset_ball ((min_le_right _ _).trans hσφ_le) (hGhat_small p.1 hp.1)
    exact (joinHatCLM hn).differentiable.comp_differentiableOn (hGhat_sub.prodMk hφ_sub)
  have hγW_zero : ∀ a ∈ Metric.ball C.a₀ C.σ, γ_W (0, a) = 0 := by
    intro a _
    dsimp [γ_W]
    rw [hG_eq_smul, zero_pow (by omega), zero_smul, map_zero, hφ0]
    exact (joinHat_zero_left hn 0).trans (zero_smul _ _)
  have hγW_Wq : ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ W_q_set := by
    intro a _ ζ hζ
    refine hW_mem _ ⟨?_, Metric.ball_subset_ball (min_le_min le_rfl hσφ_le) (hGhat_small ζ hζ)⟩
    by_cases hζ0 : ζ = 0
    · subst hζ0
      have h0 : projFirst (n - 1) (G 0) = 0 := by
        rw [hG_eq_smul, zero_pow (by omega), zero_smul, map_zero]
      rwa [h0]
    · have hG_rep : G ζ ∈ cd.repVq :=
        hG_repV ⟨ζ, ⟨Metric.ball_subset_ball hϱ₆_Rδ hζ, hζ0⟩, rfl⟩
      refine hZ_mem (G ζ) ⟨hG_rep, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        exact (Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projFirst_le (Nat.sub_le n 1) _).trans_lt
          ((hG_small ζ hζ).trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))
      · rw [Metric.mem_ball, dist_zero_right]
        exact (Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projRest_le (Nat.sub_le n 1) _).trans_lt
          ((hG_small ζ hζ).trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
  have hγW_plane : ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ planeChart hq_pos a := by
    intro a _ ζ _
    rw [mem_planeChart_iff hq_pos hqn]
    intro i
    exfalso
    have := i.isLt
    omega
  let C_γ : ℝ := (1 + L_φ) * M_G
  have hCγ_nonneg : 0 ≤ C_γ := by positivity
  have hγW_ord : ∀ a ∈ Metric.ball C.a₀ C.σ, ord (fun ζ => γ_W (ζ, a)) = (e : ℕ∞) := by
    intro a ha
    refine ord_eq_of_coord_pow_bound_cmp hϱ₆_pos hCγ_nonneg
      (hγW_diff.comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
        fun ζ hζ => ⟨hζ, ha⟩) ⟨q - 1, by omega⟩ ?_ ?_
    · intro ζ _
      have hq_lt' : q - 1 < n - 1 := by omega
      change joinHat hn (projFirst (n - 1) (G ζ)) _ ⟨q - 1, by omega⟩ = _
      rw [joinHat_projFirst_lt hn _ _ ⟨q - 1, by omega⟩ hq_lt']
      exact joinTU_coord_q_cmp hq_pos hqn _ _ _
    · intro ζ hζ
      have hGhat_bd' : ‖projFirst (n - 1) (G ζ)‖ ≤ M_G * ‖ζ‖ ^ e :=
        (Catlin.Standard.AnalyticGeometry.AnalyticCover.norm_projFirst_le (Nat.sub_le n 1) _).trans
          (hG_bd ζ hζ)
      have hGhat_σφ : projFirst (n - 1) (G ζ) ∈ Metric.ball (0 : Cn (n - 1)) σ_φ :=
        Metric.ball_subset_ball (min_le_right _ _) (hGhat_small ζ hζ)
      have h0_σφ : (0 : Cn (n - 1)) ∈ Metric.ball (0 : Cn (n - 1)) σ_φ := by simp [hσφ_pos]
      have hφ_bd' : ‖φ (projFirst (n - 1) (G ζ))‖ ≤ L_φ * (M_G * ‖ζ‖ ^ e) := calc
        ‖φ (projFirst (n - 1) (G ζ))‖ = ‖φ (projFirst (n - 1) (G ζ)) - φ 0‖ := by simp [hφ0]
        _ ≤ L_φ * ‖projFirst (n - 1) (G ζ) - 0‖ := hφ_lip _ hGhat_σφ _ h0_σφ
        _ = L_φ * ‖projFirst (n - 1) (G ζ)‖ := by simp
        _ ≤ L_φ * (M_G * ‖ζ‖ ^ e) := mul_le_mul_of_nonneg_left hGhat_bd' hLφ_nonneg
      calc ‖γ_W (ζ, a)‖
          ≤ ‖projFirst (n - 1) (γ_W (ζ, a))‖ + ‖γ_W (ζ, a) ⟨n - 1, by omega⟩‖ :=
            norm_le_projFirst_add_last hn _
        _ = ‖projFirst (n - 1) (G ζ)‖ + ‖φ (projFirst (n - 1) (G ζ))‖ := by simp [γ_W]
        _ ≤ M_G * ‖ζ‖ ^ e + L_φ * (M_G * ‖ζ‖ ^ e) := add_le_add hGhat_bd' hφ_bd'
        _ = C_γ * ‖ζ‖ ^ e := by dsimp [C_γ]; ring
  let C_diff : ℝ := C_u * C₃
  have hCdiff_nonneg : 0 ≤ C_diff := by positivity
  refine ⟨ϱ₆, C.σ, C_diff, γ_W, hϱ₆_pos, C.hσ, hCdiff_nonneg, hϱ₆_Ck, le_rfl,
    hγW_diff, hγW_zero, hγW_Wq, hγW_plane, hγW_ord, ?_⟩
  intro a ha ζ hζ
  have hζ_Ck : ζ ∈ disc (C.ϱ k) := Metric.ball_subset_ball hϱ₆_Ck hζ
  rw [hγ_eq a ha ζ hζ_Ck]
  change ‖γ_W (ζ, a) - G ζ‖ ≤ C_diff * ‖ζ‖ ^ p
  have hfirst0 : projFirst (n - 1) (γ_W (ζ, a) - G ζ) = 0 := by
    rw [map_sub]; dsimp [γ_W]; simp
  have hlast_eq : (γ_W (ζ, a) - G ζ) ⟨n - 1, by omega⟩ =
      φ (projFirst (n - 1) (G ζ)) - (G ζ) ⟨n - 1, by omega⟩ := by
    simp [γ_W]
  have hGhat_σg : projFirst (n - 1) (G ζ) ∈ Metric.ball (0 : Cn (n - 1)) σ_g :=
    Metric.ball_subset_ball ((min_le_right _ _).trans hσφ_le) (hGhat_small ζ hζ)
  have hGn_εg : (G ζ) ⟨n - 1, by omega⟩ ∈ Metric.ball (0 : ℂ) ε_g := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (PiLp.norm_apply_le (G ζ) ⟨n - 1, by omega⟩).trans_lt
      ((hG_small ζ hζ).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h1 := hbound (projFirst (n - 1) (G ζ)) hGhat_σg ((G ζ) ⟨n - 1, by omega⟩) hGn_εg
  rw [joinHat_projFirst_last hn (G ζ), norm_sub_rev] at h1
  have hζ_ϱ3 : ‖ζ‖ ≤ ϱ₃ := by
    have := Metric.mem_ball.mp hζ
    rw [dist_zero_right] at this
    exact this.le.trans hϱ₆_ϱ₃
  have h2 := hsheet ζ hζ_ϱ3
  rw [hγ_eq C.a₀ (by simp [C.hσ]) ζ hζ_Ck] at h2
  calc ‖γ_W (ζ, a) - G ζ‖
      ≤ ‖projFirst (n - 1) (γ_W (ζ, a) - G ζ)‖ + ‖(γ_W (ζ, a) - G ζ) ⟨n - 1, by omega⟩‖ :=
        norm_le_projFirst_add_last hn _
    _ = ‖φ (projFirst (n - 1) (G ζ)) - (G ζ) ⟨n - 1, by omega⟩‖ := by
        rw [hfirst0, norm_zero, zero_add, hlast_eq]
    _ ≤ C_u * ‖h₀_fn (G ζ)‖ := h1
    _ ≤ C_u * (C₃ * ‖ζ‖ ^ p) := mul_le_mul_of_nonneg_left h2 hC_u.le
    _ = C_diff * ‖ζ‖ ^ p := by dsimp [C_diff]; ring

private lemma step13_ord_ideal {n M p : ℕ} {g_fn : Fin M → Cn n → ℂ}
    (hg_holo : ∀ l : Fin M, Differentiable ℂ (g_fn l))
    {ϱ C_diff : ℝ} (hϱ : 0 < ϱ) (hCdiff : 0 ≤ C_diff)
    {γ_W γ_k : ℂ → Cn n}
    (hγW_diff : DifferentiableOn ℂ γ_W (disc ϱ)) (hγW_0 : γ_W 0 = 0)
    (hγk_diff : DifferentiableOn ℂ γ_k (disc ϱ)) (hγk_0 : γ_k 0 = 0)
    (h_diff : ∀ ζ ∈ disc ϱ, ‖γ_W ζ - γ_k ζ‖ ≤ C_diff * ‖ζ‖ ^ p)
    (h_ord_k : ∀ l : Fin M, (p : ℕ∞) ≤ ord fun ζ => g_fn l (γ_k ζ)) :
    ∀ l : Fin M, (p : ℕ∞) ≤ ord fun ζ => g_fn l (γ_W ζ) := by
  intro l
  have hsm_W : SmoothNear (fun ζ => g_fn l (γ_W ζ)) 0 :=
    smoothNear_of_differentiableOn_ball_cmp hϱ
      ((hg_holo l).differentiableOn.comp hγW_diff fun _ _ => Set.mem_univ _)
  have hsm_k : SmoothNear (fun ζ => g_fn l (γ_k ζ)) 0 :=
    smoothNear_of_differentiableOn_ball_cmp hϱ
      ((hg_holo l).differentiableOn.comp hγk_diff fun _ _ => Set.mem_univ _)
  obtain ⟨r_l, L_l, hr_l, _, hLl, hlip⟩ :=
    local_lipschitz_of_differentiableOn zero_lt_one (hg_holo l).differentiableOn
  obtain ⟨C_k, δ_k, hCk, hδk, hk_bd⟩ := (ordProps.1 hsm_k p).mp (h_ord_k l)
  have hγW_c : ContinuousAt γ_W 0 := hγW_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hϱ)
  have hγk_c : ContinuousAt γ_k 0 := hγk_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hϱ)
  obtain ⟨δ_W, hδW_pos, hδW_sub⟩ :=
    Metric.eventually_nhds_iff.mp (hγW_c.eventually (by rw [hγW_0]; exact Metric.ball_mem_nhds 0 hr_l))
  obtain ⟨δ_k0, hδk0_pos, hδk0_sub⟩ :=
    Metric.eventually_nhds_iff.mp (hγk_c.eventually (by rw [hγk_0]; exact Metric.ball_mem_nhds 0 hr_l))
  let δ_l : ℝ := min (min ϱ δ_k) (min δ_W δ_k0)
  have hδl_pos : 0 < δ_l := lt_min (lt_min hϱ hδk) (lt_min hδW_pos hδk0_pos)
  rw [ordProps.1 hsm_W p]
  refine ⟨L_l * C_diff + C_k + 1, δ_l, by positivity, hδl_pos, fun ζ hζ => ?_⟩
  have hζ_dist : dist ζ 0 < δ_l := Metric.mem_ball.mp hζ
  have hγW_r : γ_W ζ ∈ Metric.ball (0 : Cn n) r_l :=
    hδW_sub (hζ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hγk_r : γ_k ζ ∈ Metric.ball (0 : Cn n) r_l :=
    hδk0_sub (hζ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have h1 := hlip _ hγW_r _ hγk_r
  have h2 := h_diff ζ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hζ)
  have h3 := hk_bd ζ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hζ)
  calc ‖g_fn l (γ_W ζ)‖
      = ‖(g_fn l (γ_W ζ) - g_fn l (γ_k ζ)) + g_fn l (γ_k ζ)‖ := by abel_nf
    _ ≤ ‖g_fn l (γ_W ζ) - g_fn l (γ_k ζ)‖ + ‖g_fn l (γ_k ζ)‖ := norm_add_le _ _
    _ ≤ L_l * ‖γ_W ζ - γ_k ζ‖ + C_k * ‖ζ‖ ^ p := add_le_add h1 h3
    _ ≤ L_l * (C_diff * ‖ζ‖ ^ p) + C_k * ‖ζ‖ ^ p :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hLl) le_rfl
    _ ≤ (L_l * C_diff + C_k + 1) * ‖ζ‖ ^ p := by
        have hp_nn : 0 ≤ ‖ζ‖ ^ p := pow_nonneg (norm_nonneg _) _
        nlinarith

private lemma r_zero_of_mem_frontier_cmp {n : ℕ} {Ω U_dom : Set (Cn n)} {r : Cn n → ℝ}
    (h0_U : (0 : Cn n) ∈ U_dom) (h0_bΩ : (0 : Cn n) ∈ frontier Ω)
    (hr : IsDefiningOn Ω U_dom r) :
    r 0 = 0 := by
  have hr_cont : ContinuousAt r 0 :=
    (hr.smooth.contDiffAt (hr.isOpen.mem_nhds h0_U)).continuousAt
  rcases lt_trichotomy (r 0) 0 with hneg | hzero | hpos
  · exfalso
    have hr_neg : ∀ᶠ z in 𝓝 (0 : Cn n), r z < 0 := hr_cont.eventually (Iio_mem_nhds hneg)
    have hev : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Ω :=
      Filter.eventually_of_mem (Filter.inter_mem (hr.isOpen.mem_nhds h0_U) hr_neg) fun z hz =>
        (hr.mem_iff z hz.1).mpr hz.2
    exact h0_bΩ.2 (mem_interior_iff_mem_nhds.mpr hev)
  · exact hzero
  · exfalso
    have hr_pos : ∀ᶠ z in 𝓝 (0 : Cn n), 0 < r z := hr_cont.eventually (Ioi_mem_nhds hpos)
    have hnhd : U_dom ∩ {z | 0 < r z} ∈ 𝓝 (0 : Cn n) :=
      Filter.inter_mem (hr.isOpen.mem_nhds h0_U) hr_pos
    obtain ⟨ε_r, hε_r, hsub⟩ := Metric.mem_nhds_iff.mp hnhd
    obtain ⟨z, hzΩ, hz_dist⟩ := Metric.mem_closure_iff.mp h0_bΩ.1 ε_r hε_r
    have hz_in : z ∈ U_dom ∩ {z | 0 < r z} :=
      hsub (by simpa [Metric.mem_ball, dist_comm] using hz_dist)
    have hneg : r z < 0 := (hr.mem_iff z hz_in.1).mp hzΩ
    have hz_pos : 0 < r z := hz_in.2
    linarith

private lemma smoothNear_comp_cle_cmp {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cn n → E} (hf : SmoothNear f 0) (Λ : Cn n ≃L[ℂ] Cn n) :
    SmoothNear (f ∘ Λ) 0 := by
  obtain ⟨U, hUo, h0U, hcd⟩ := hf
  refine ⟨Λ ⁻¹' U, hUo.preimage Λ.continuous, by simpa using h0U, ?_⟩
  exact hcd.comp ((Λ : Cn n →L[ℂ] Cn n).restrictScalars ℝ).contDiff.contDiffOn
    fun _ hz => hz

private lemma ord_le_ord_clm_cmp {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {γ : ℂ → Cn n}
    (hγ : DifferentiableOn ℂ γ (disc δ)) (T : Cn n →L[ℂ] Cn n) :
    ord γ ≤ ord (fun ζ => T (γ ζ)) := by
  have hm_imp : ∀ m : ℕ, (m : ℕ∞) ≤ ord γ → (m : ℕ∞) ≤ ord (fun ζ => T (γ ζ)) := by
    intro m hm
    have hsm_γ : ∀ j : Fin n, SmoothNear (fun ζ => γ ζ j) 0 := fun j =>
      smoothNear_of_differentiableOn_ball_cmp hδ
        ((EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp_differentiableOn hγ)
    have hsm_T : ∀ i : Fin n, SmoothNear (fun ζ => (T (γ ζ)) i) 0 := fun i =>
      smoothNear_of_differentiableOn_ball_cmp hδ
        ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn
          (T.differentiable.comp_differentiableOn hγ))
    have hcomp_bd : ∀ j : Fin n, ∃ (C_j δ_j : ℝ), 0 < C_j ∧ 0 < δ_j ∧
        ∀ ζ ∈ disc δ_j, ‖γ ζ j‖ ≤ C_j * ‖ζ‖ ^ m := by
      intro j
      have hmj : (m : ℕ∞) ≤ ord (fun ζ => γ ζ j) := by
        rw [ord_cn_eq] at hm
        exact hm.trans (iInf_le (fun j' => ordScalar fun ζ => γ ζ j') j)
      exact (ordProps.1 (hsm_γ j) m).mp hmj
    choose C_j δ_j hCj hδj hbd_j using hcomp_bd
    have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), ∀ j : Fin n, ‖γ ζ j‖ ≤ C_j j * ‖ζ‖ ^ m :=
      Filter.eventually_all.mpr fun j =>
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (hδj j)) (hbd_j j)
    obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.eventually_nhds_iff.mp hev
    rw [ord_cn_eq]
    refine le_iInf fun i => ?_
    change (m : ℕ∞) ≤ ord (fun ζ => (T (γ ζ)) i)
    rw [ordProps.1 (hsm_T i) m]
    let C_sum : ℝ := ∑ j : Fin n, C_j j
    have hCsum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun j _ => (hCj j).le
    refine ⟨max (‖T‖ * C_sum) 1, δ₀, by positivity, hδ₀, fun ζ hζ => ?_⟩
    have hγ_sum : γ ζ = ∑ j : Fin n, γ ζ j • (Cn.e j : Cn n) := by
      apply Cn.ext
      intro k
      change γ ζ k = (EuclideanSpace.proj (𝕜 := ℂ) k)
        (∑ j : Fin n, γ ζ j • (Cn.e j : Cn n))
      rw [map_sum, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    have hγ_norm : ‖γ ζ‖ ≤ C_sum * ‖ζ‖ ^ m := by
      have hdist : dist ζ 0 < δ₀ := Metric.mem_ball.mp hζ
      have hbd_all := hsub hdist
      calc ‖γ ζ‖
          = ‖∑ j : Fin n, γ ζ j • (Cn.e j : Cn n)‖ := by conv_lhs => rw [hγ_sum]
        _ ≤ ∑ j : Fin n, ‖γ ζ j • (Cn.e j : Cn n)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, ‖γ ζ j‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul]
            have he_norm : ‖(Cn.e j : Cn n)‖ ≤ 1 := by
              rw [PiLp.norm_eq_of_L2]
              have hsq : (∑ k : Fin n, ‖(Cn.e j : Cn n) k‖ ^ 2) = 1 := by
                rw [Finset.sum_eq_single j]
                · simp
                · intro k _ hk; simp [hk]
                · intro hm; exact False.elim (hm (Finset.mem_univ j))
              rw [hsq, Real.sqrt_one]
            exact mul_le_of_le_one_right (norm_nonneg _) he_norm
        _ ≤ ∑ j : Fin n, C_j j * ‖ζ‖ ^ m :=
            Finset.sum_le_sum fun j _ => hbd_all j
        _ = C_sum * ‖ζ‖ ^ m := by rw [← Finset.sum_mul]
    calc ‖(T (γ ζ)) i‖
        ≤ ‖T (γ ζ)‖ := PiLp.norm_apply_le (T (γ ζ)) i
      _ ≤ ‖T‖ * ‖γ ζ‖ := T.le_opNorm (γ ζ)
      _ ≤ ‖T‖ * (C_sum * ‖ζ‖ ^ m) := mul_le_mul_of_nonneg_left hγ_norm (norm_nonneg T)
      _ = (‖T‖ * C_sum) * ‖ζ‖ ^ m := by ring
      _ ≤ max (‖T‖ * C_sum) 1 * ‖ζ‖ ^ m :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)
  cases ha : ord γ with
  | top =>
      by_contra hlt
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_not_ge hlt))
      have hm1 : ((m + 1 : ℕ) : ℕ∞) ≤ ord (fun ζ => T (γ ζ)) := hm_imp (m + 1) (ha ▸ le_top)
      rw [← hm] at hm1
      have : m + 1 ≤ m := Nat.cast_le.mp hm1
      omega
  | coe m =>
      exact hm_imp m (ha ▸ le_rfl)

private lemma ord_comp_cle_cmp {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {γ : ℂ → Cn n}
    (hγ : DifferentiableOn ℂ γ (disc δ)) (Λ : Cn n ≃L[ℂ] Cn n) :
    ord (fun ζ => Λ (γ ζ)) = ord γ := by
  apply le_antisymm
  · have h1 := ord_le_ord_clm_cmp hδ (Λ.toContinuousLinearMap.differentiable.comp_differentiableOn hγ)
      Λ.symm.toContinuousLinearMap
    simpa using h1
  · exact ord_le_ord_clm_cmp hδ hγ Λ.toContinuousLinearMap

private lemma isVarietyGerm_mapCLE_cmp {n q : ℕ} {V : SetGerm0 n} (hV : V.IsVarietyGerm q)
    (Λ : Cn n ≃L[ℂ] Cn n) : (V.mapCLE Λ).IsVarietyGerm q := by
  induction V using Quotient.inductionOn' with
  | h X =>
    have hvar := (Catlin.Standard.AnalyticGeometry.AnalyticGerms.isVarietyGerm_mapLinearEmbed_iff
      Λ.toContinuousLinearMap Λ.injective (SetGerm.ofSet X : SetGerm0 n)).mpr hV
    change (SetGerm.ofSet (Λ '' X) : SetGerm0 n).IsVarietyGerm q
    exact isVarietyGerm_eq_point_cmp (map_zero Λ) hvar rfl

end ComparisonHelpers

/-- [c87:thm:W6-comparison] Final ideal-type comparison `D_q(I) ≤ D_q(0) / 2` for `I = (h_0, F_0 - U_0 G_0)` at a Levi-pseudoconvex boundary point. -/
theorem comparison {n q d K : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q ≤ n - 1)
    {Ω U_dom : Set (Cn n)} {r : Cn n → ℝ}
    (h0_U : (0 : Cn n) ∈ U_dom) (h0_bΩ : (0 : Cn n) ∈ frontier Ω)
    (hr : IsDefiningOn Ω U_dom r) (hlevi : IsLeviPseudoconvexNear r 0)
    (hDq : Catlin.C87.Dq r 0 q < ⊤)
    (hK_gt : (Catlin.C87.Dq r 0 q).toReal < ((2 * K + 1 : ℕ) : ℝ))
    {h₀ : Poly (Fin n)} (hh₀_holo : Poly.IsHolomorphic h₀)
    {F₀ G₀ : Fin d → Poly (Fin n)}
    (hF₀_holo : ∀ j : Fin d, Poly.IsHolomorphic (F₀ j))
    (hG₀_holo : ∀ j : Fin d, Poly.IsHolomorphic (G₀ j))
    (hh₀_zero : Poly.toFn h₀ 0 = 0)
    (hF₀_zero : (Cn.mk fun j => Poly.toFn (F₀ j) 0) = 0)
    (hG₀_zero : (Cn.mk fun j => Poly.toFn (G₀ j) 0) = 0)
    (hdh₀ : ∀ ξ : Cn n, dAt (Poly.toFn h₀) 0 ξ = dAt (cplx r) 0 ξ)
    {C_R : ℝ}
    (hR :
      let h₀_fn : Cn n → ℂ := Poly.toFn h₀
      let F₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (F₀ j) z
      let G₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (G₀ j) z
      let R : Cn n → ℝ := fun z => r z - 2 * (h₀_fn z).re - ‖F₀_fn z‖ ^ 2 + ‖G₀_fn z‖ ^ 2
      ∀ᶠ z in 𝓝 (0 : Cn n), |R z| ≤ C_R * ‖z‖ ^ (2 * K + 1))
    (U₀ : Cn d ≃ₗᵢ[ℂ] Cn d) :
    let D : ℝ := (Catlin.C87.Dq r 0 q).toReal
    let G₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (G₀ j) z
    let I : Ideal (HoloGerm n) :=
      Ideal.span {g : HoloGerm n |
        (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(Poly.toFn h₀) ∨
        ∃ j : Fin d,
          (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
            ↑(fun z : Cn n => Poly.toFn (F₀ j) z - (U₀ (G₀_fn z)) j)}
    idealType I q ≤ ENNReal.ofReal (D / 2) := by
  intro D G₀_fn I
  let _ := hF₀_zero
  have hn : 1 ≤ n := by omega
  have hq_le : q ≤ n := by omega
  have hr0 : r 0 = 0 := r_zero_of_mem_frontier_cmp h0_U h0_bΩ hr
  have hDq_ge2 : (2 : ℝ≥0∞) ≤ Catlin.C87.Dq r 0 q :=
    (DqBounds hn hr.toIsLocalDefining h0_U hr0).2.1 hq_pos hq_lt
  have hD_ge2 : (2 : ℝ) ≤ D := by
    have h2 := ENNReal.toReal_mono hDq.ne hDq_ge2
    simpa [D] using h2
  have hD_ge1 : (1 : ℝ) ≤ D := by linarith
  have hDq_eq : ENNReal.ofReal D = Catlin.C87.Dq r 0 q := ENNReal.ofReal_toReal hDq.ne
  let F₀_fn : Cn n → Cn d := fun z => Cn.mk fun j => Poly.toFn (F₀ j) z
  let g_orig : Fin (1 + d) → Cn n → ℂ := fun l =>
    if hl : l.val = 0 then Poly.toFn h₀
    else fun z => Poly.toFn (F₀ ⟨l.val - 1, by omega⟩) z - (U₀ (G₀_fn z)) ⟨l.val - 1, by omega⟩
  have hG₀_holo_vec : Differentiable ℂ G₀_fn := by
    let eCd := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)
    exact eCd.symm.differentiable.comp
      (differentiable_pi.mpr fun j => (hG₀_holo j).differentiable_toFn)
  have hg_orig_holo : ∀ l : Fin (1 + d), Differentiable ℂ (g_orig l) := by
    intro l
    dsimp [g_orig]
    split_ifs with hl
    · exact hh₀_holo.differentiable_toFn
    · exact ((hF₀_holo _).differentiable_toFn).sub
        ((EuclideanSpace.proj (𝕜 := ℂ) (⟨l.val - 1, by omega⟩ : Fin d)).differentiable.comp
          (U₀.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp hG₀_holo_vec))
  let g_gen : Fin (1 + d) → HoloGerm n := fun l =>
    HoloGerm.ofHoloOn (g_orig l) isOpen_univ (Set.mem_univ 0) (hg_orig_holo l).differentiableOn
  have hI_span : I = Ideal.span (Set.range g_gen) := by
    dsimp [I]
    congr 1
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro (hg0 | ⟨j, hgj⟩)
      · refine ⟨0, Subtype.ext ?_⟩
        rw [hg0]
        rfl
      · refine ⟨⟨j.val + 1, by omega⟩, Subtype.ext ?_⟩
        change (g_gen ⟨j.val + 1, by omega⟩ : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
          (g : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
        rw [hgj]
        rfl
    · rintro ⟨l, rfl⟩
      by_cases hl : l.val = 0
      · left
        have hl0 : l = 0 := Fin.ext hl
        subst hl0
        rfl
      · right
        refine ⟨⟨l.val - 1, by omega⟩, ?_⟩
        have hfun : g_orig l = fun z =>
            Poly.toFn (F₀ ⟨l.val - 1, by omega⟩) z - (U₀ (G₀_fn z)) ⟨l.val - 1, by omega⟩ := by
          dsimp [g_orig]; simp [hl]
        change (↑(g_orig l) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = _
        rw [hfun]
  unfold idealType
  simp only [hq_pos, hq_le, and_self, ↓reduceIte]
  refine iSup₂_le fun V hV => ?_
  by_contra hlt_not
  have hlt : ENNReal.ofReal (D / 2) < idealVarietyContact q I V := lt_of_not_ge hlt_not
  -- Step 1: Unitary coordinate change making V admissible and ∂h₀/∂z_n(0) ≠ 0
  obtain ⟨U, hU_adm, hdh₀_deriv⟩ :=
    step1_exists_unitary hq_pos hq_lt h0_U hr hV hh₀_holo hdh₀
  let Λ : Cn n ≃L[ℂ] Cn n := U.toContinuousLinearEquiv
  let V' : SetGerm0 n := V.mapCLE Λ
  have hV' : V'.IsVarietyGerm q := isVarietyGerm_mapCLE_cmp hV Λ
  let eI := holoGermAlgEquiv_cmp Λ
  let I' : Ideal (HoloGerm n) := I.map eI.toRingHom
  let g'_gen : Fin (1 + d) → HoloGerm n := fun l => eI (g_gen l)
  have hI'_span : I' = Ideal.span (Set.range g'_gen) := by
    change I.map eI.toRingHom = Ideal.span (Set.range fun l => eI.toRingHom (g_gen l))
    rw [hI_span, Ideal.map_span, ← Set.range_comp]
    rfl
  have hτI'_eq : idealVarietyContact q I' V' = idealVarietyContact q I V :=
    idealVarietyContact_mapCLE_cmp hq_pos hq_le hV Λ I
  have hlt' : ENNReal.ofReal (D / 2) < idealVarietyContact q I' V' := hτI'_eq ▸ hlt
  let g'_fn : Fin (1 + d) → Cn n → ℂ := fun l z => g_orig l (Λ.symm z)
  have hg'_holo : ∀ l : Fin (1 + d), Differentiable ℂ (g'_fn l) := fun l =>
    (hg_orig_holo l).comp Λ.symm.differentiable
  have hg'_rep : ∀ l : Fin (1 + d), (g'_gen l).repFn =ᶠ[𝓝 (0 : Cn n)] g'_fn l := by
    intro l
    have h1 := holoGermCompCLE_repFn_cmp Λ (g_gen l)
    have h2 : (g_gen l).repFn =ᶠ[𝓝 (0 : Cn n)] g_orig l :=
      HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
    exact h1.trans ((tendsto_cle_zero_cmp Λ.symm).eventually h2)
  let h₀'_fn : Cn n → ℂ := g'_fn 0
  have hh₀'_diff : Differentiable ℂ h₀'_fn := hg'_holo 0
  have hh₀'_zero : h₀'_fn 0 = 0 := by
    dsimp [h₀'_fn, g'_fn, g_orig]
    simpa using hh₀_zero
  have hh₀'_smooth : SmoothNear h₀'_fn 0 := smoothNear_of_differentiable_cmp hh₀'_diff
  have hh₀'_deriv : deriv (fun z_n : ℂ => h₀'_fn (z_n • (Cn.e ⟨n - 1, by omega⟩ : Cn n))) 0 ≠ 0 := by
    simpa [h₀'_fn, g'_fn, g_orig, Λ] using hdh₀_deriv
  -- Step 2: Implicit function theorem graph for h₀'
  obtain ⟨ε_g, σ_g, C_u, φ, hε_g, hσ_g, hC_u, hφ_diff, hφ_maps, hφ0, hiff, hbound⟩ :=
    step2_graph hn hh₀'_diff hh₀'_zero hh₀'_deriv
  -- Prop 3.1 + goodSetGeneric + CoverData
  obtain ⟨cd⟩ := (Catlin.C87.prop31 hq_pos hq_le hV' hU_adm).1
  obtain ⟨P_V, hPV_ne, hAV_sub, hAV_open, hAV_dense, hAV_conn⟩ :=
    goodSetGeneric hq_pos hq_le hV' hU_adm cd
  obtain ⟨P, hP_pos, hcharts⟩ :=
    (Catlin.C87.prop31 hq_pos hq_le hV' hU_adm).2 cd P_V hPV_ne hAV_sub hAV_open hAV_dense hAV_conn
  let A_V : Set (Cn (Nq n q)) := {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0}
  obtain ⟨a₀, _, ha₀_AV⟩ := hAV_dense.inter_open_nonempty Set.univ isOpen_univ ⟨0, Set.mem_univ _⟩
  obtain ⟨C, hC_a0, _, _, _, hC_ge2, hC_q1⟩ := hcharts a₀ ha₀_AV
  -- Steps 3 & 4: Finite-fibre projection Z_q and graph preimage W_q
  have hV'split := Catlin.Cited.analyticGerms_purePart_lowerPart hV'
  have hL_cone : ((LinearMap.ker (projFirst (n - 1)).toLinearMap : Submodule ℂ (Cn n)) : Set (Cn n)) ∩
      tangentCone (V'.purePart q) ⊆ {(0 : Cn n)} := by
    intro z hz
    refine hU_adm ⟨?_, hz.2⟩
    rw [SetLike.mem_coe, mem_coordKernelLq_iff]
    intro idx hidx
    have hker : projFirst (n - 1) z = 0 := hz.1
    have hidx' : idx.val < n - 1 := by omega
    have hcoord := congrArg (fun v : Cn (n - 1) => v ⟨idx.val, hidx'⟩) hker
    simpa [projFirst] using hcoord
  obtain ⟨δ', Z_q, hδ', _, h0_Zq, hZq_var, r_ball, ε', hr_ball, hε', _, hZ_mem⟩ :=
    step3_projection hq_pos hq_lt hV'split.2.1 cd hL_cone
  let W_q_set : Set (Cn n) :=
    {z : Cn n | projFirst (n - 1) z ∈ Z_q ∩ Metric.ball (0 : Cn (n - 1)) (min δ' σ_g) ∧
      z ⟨n - 1, by omega⟩ = φ (projFirst (n - 1) z)}
  obtain ⟨hWq_var, hWq_h0, hW_mem⟩ :=
    step4_Wq hq_pos hq_lt hε_g hσ_g hφ_diff hφ_maps hφ0 hiff hδ' hZq_var
  -- Step 5: Pick branch k achieving τ(I', V') > D/2 and integer order p
  have hbranch := (branchIdeal hq_pos hq_le hI'_span hV').2.1 hU_adm C
  rw [hbranch.2] at hlt'
  obtain ⟨k, hk_gt⟩ := lt_iSup_iff.mp hlt'
  let e : ℕ := C.e k
  have he_pos : 1 ≤ e := C.he k
  have he_pos_R : (0 : ℝ) < e := by exact_mod_cast he_pos
  have he_ne0 : (e : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he_pos)
  let m_inf : ℕ∞ := ⨅ l : Fin (1 + d), chartBranchMin C (g'_gen l).repFn k
  have hm_gt : ENNReal.ofReal (D * (e : ℝ) / 2) < (m_inf : ℝ≥0∞) := by
    have hmul : ENNReal.ofReal (D / 2) * (e : ℝ≥0∞) < (m_inf : ℝ≥0∞) :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl he_ne0) (Or.inl (ENNReal.natCast_ne_top e))).mp hk_gt
    have heq : ENNReal.ofReal (D / 2) * (e : ℝ≥0∞) = ENNReal.ofReal (D * (e : ℝ) / 2) := by
      rw [← ENNReal.ofReal_natCast e, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    exact heq ▸ hmul
  let p : ℕ := max (e + 1) (Nat.floor (D * (e : ℝ) / 2) + 1)
  have hp_ge_e1 : e + 1 ≤ p := le_max_left _ _
  have hp_gt : D * (e : ℝ) < ((2 * p : ℕ) : ℝ) := by
    have hfl : D * (e : ℝ) / 2 < ((Nat.floor (D * (e : ℝ) / 2) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (D * (e : ℝ) / 2)
    have hle : ((Nat.floor (D * (e : ℝ) / 2) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_max_right (e + 1) (Nat.floor (D * (e : ℝ) / 2) + 1)
    have hp_gt_half : D * (e : ℝ) / 2 < (p : ℝ) := hfl.trans_le hle
    push_cast
    linarith
  have hp_le_minf : (p : ℕ∞) ≤ m_inf := by
    cases hm_val : m_inf with
    | top => exact le_top
    | coe m =>
        rw [hm_val] at hm_gt
        have hm_gt_r : ENNReal.ofReal (D * (e : ℝ) / 2) < ENNReal.ofReal (m : ℝ) := by
          simpa [ENNReal.ofReal_natCast] using hm_gt
        have hlt_real : D * (e : ℝ) / 2 < (m : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hm_gt_r
        have he_lt_m : (e : ℝ) < (m : ℝ) := by nlinarith
        have he_nat_lt : e < m := by exact_mod_cast he_lt_m
        have hfl_lt : Nat.floor (D * (e : ℝ) / 2) < m :=
          (Nat.floor_lt (by positivity)).mpr hlt_real
        have hp_le_nat : p ≤ m := max_le he_nat_lt hfl_lt
        exact_mod_cast hp_le_nat
  have hord_k : ∀ l : Fin (1 + d), ∀ a ∈ Metric.ball C.a₀ C.σ,
      (p : ℕ∞) ≤ ord fun ζ => g'_fn l (C.γ k (ζ, a)) := by
    intro l a ha
    have hmem : g'_gen l ∈ I' := by
      rw [hI'_span]
      exact Ideal.subset_span ⟨l, rfl⟩
    have h1 : m_inf ≤ ord fun ζ => (g'_gen l).repFn (C.γ k (ζ, a)) :=
      hbranch.1 (g'_gen l) hmem k a ha
    have hev : (fun ζ => (g'_gen l).repFn (C.γ k (ζ, a))) =ᶠ[𝓝 (0 : ℂ)]
        fun ζ => g'_fn l (C.γ k (ζ, a)) := by
      have hcont : ContinuousAt (fun ζ => C.γ k (ζ, a)) 0 :=
        ((C.holo_γ k).comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
          fun ζ hζ => ⟨hζ, ha⟩).continuousOn.continuousAt (Metric.ball_mem_nhds 0 (C.hϱ k))
      have htend : Filter.Tendsto (fun ζ => C.γ k (ζ, a)) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) := by
        have hc := hcont.tendsto
        rwa [C.γ_zero a ha k] at hc
      exact htend.eventually (hg'_rep l)
    rw [ord_congr_complex hev] at h1
    exact hp_le_minf.trans h1
  have hh₀'_ord : ∀ a ∈ Metric.ball C.a₀ C.σ, (p : ℕ∞) ≤ ord fun ζ => h₀'_fn (C.γ k (ζ, a)) :=
    hord_k 0
  -- Steps 6–12: Construct W-sheet γ_W (ζ, a) ⊆ W_q ∩ S_a
  have hstep_W : ∃ (ϱ₆ σ₆ C_diff : ℝ) (γ_W : ℂ × Cn (Nq n q) → Cn n),
      0 < ϱ₆ ∧ 0 < σ₆ ∧ 0 ≤ C_diff ∧ ϱ₆ ≤ C.ϱ k ∧ σ₆ ≤ C.σ ∧
      DifferentiableOn ℂ γ_W (disc ϱ₆ ×ˢ Metric.ball C.a₀ σ₆) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, γ_W (0, a) = 0) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ W_q_set) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, γ_W (ζ, a) ∈ planeChart hq_pos a) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ord (fun ζ => γ_W (ζ, a)) = (e : ℕ∞)) ∧
      (∀ a ∈ Metric.ball C.a₀ σ₆, ∀ ζ ∈ disc ϱ₆, ‖γ_W (ζ, a) - C.γ k (ζ, a)‖ ≤ C_diff * ‖ζ‖ ^ p) := by
    rcases lt_or_eq_of_le hq_pos with hq2 | rfl
    · obtain ⟨t₀, u₀, ε₀, δ₀, ε₁, h_s, r_s, t_star, _, hε₀, hδ₀, hε₁, hε₁_le, hϱ_le, _,
          hh_s, hr_s, ht_star_diff, ht_star_maps, ht_star_0, hG_repV, _, hγ_eq, hF_iff, hF_bij⟩ :=
        hC_ge2 hq2 k
      have hF_eq0 : ∀ ζ ∈ disc (C.ϱ k), ∀ a ∈ Metric.ball C.a₀ C.σ,
          (Cn.mk fun i : Fin (q - 1) => t_star (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
            ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ *
              ((h_s (t_star (ζ, a))) l + ζ * (r_s (ζ, t_star (ζ, a))) l)) = 0 :=
        fun ζ hζ a ha => (hF_iff ζ hζ a ha (t_star (ζ, a)) (ht_star_maps ⟨hζ, ha⟩)).mpr rfl
      exact step6_to_11_ge2 hq2 hq_lt cd C k hε₀ hδ₀ hε₁ hε₁_le hϱ_le hh_s hr_s
        ht_star_diff ht_star_maps ht_star_0 hF_eq0 hF_bij hG_repV hγ_eq hp_ge_e1 hh₀'_smooth hh₀'_ord
        hε_g hσ_g hC_u hφ_diff hφ_maps hφ0 hbound hδ' hr_ball hε' h0_Zq hZ_mem hW_mem
    · obtain ⟨δ₀, h_s, r_s, hδ₀, hϱ_le, hr_s, hG_repV, _, hγ_eq⟩ := hC_q1 rfl k
      exact step12_q1 rfl hq_lt cd C k hδ₀ hϱ_le hr_s hG_repV hγ_eq hh₀'_smooth hh₀'_ord
        hε_g hσ_g hC_u hφ_diff hφ0 hbound hδ' hr_ball hε' h0_Zq hZ_mem hW_mem
  obtain ⟨ϱ₆, σ₆, C_diff, γ_W, hϱ₆_pos, hσ₆_pos, hCdiff_nonneg, hϱ₆_Ck, hσ₆_Cσ,
      hγW_diff, hγW_zero, hγW_Wq, hγW_plane, hγW_ord, hγW_diff_bd⟩ := hstep_W
  -- Step 13: Order transfer for ideal generators along γ_W
  have hord_W : ∀ a ∈ Metric.ball C.a₀ σ₆, ∀ l : Fin (1 + d),
      (p : ℕ∞) ≤ ord fun ζ => g'_fn l (γ_W (ζ, a)) := by
    intro a ha
    have ha_Cσ : a ∈ Metric.ball C.a₀ C.σ := Metric.ball_subset_ball hσ₆_Cσ ha
    have hγWa_diff : DifferentiableOn ℂ (fun ζ => γ_W (ζ, a)) (disc ϱ₆) :=
      hγW_diff.comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
        fun ζ hζ => ⟨hζ, ha⟩
    have hγka_diff : DifferentiableOn ℂ (fun ζ => C.γ k (ζ, a)) (disc ϱ₆) :=
      (C.holo_γ k).comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
        fun ζ hζ => ⟨Metric.ball_subset_ball hϱ₆_Ck hζ, ha_Cσ⟩
    exact step13_ord_ideal hg'_holo hϱ₆_pos hCdiff_nonneg hγWa_diff (hγW_zero a ha)
      hγka_diff (C.γ_zero a ha_Cσ k) (hγW_diff_bd a ha) (fun l => hord_k l a ha_Cσ)
  -- Step 14: Generic plane S = planeChart hq_pos a in the chart ball
  let W_q : SetGerm0 n := SetGerm.ofSet W_q_set
  let r' : Cn n → ℝ := r ∘ Λ.symm
  have hr_smooth : SmoothNear r 0 := ⟨U_dom, hr.isOpen, h0_U, hr.smooth⟩
  have hr'_smooth : SmoothNear r' 0 := smoothNear_comp_cle_cmp hr_smooth Λ.symm
  have hr'_cplx_smooth : SmoothNear (cplx r') 0 := by
    obtain ⟨U', hU'o, h0U', hcd'⟩ := hr'_smooth
    exact ⟨U', hU'o, h0U', hcd'.cplx⟩
  obtain ⟨E, hE_open, hE_dense, hE_adm, hE_eq⟩ :=
    (genericValue hq_pos hq_le hWq_var hr'_cplx_smooth).1
  have himg_open : IsOpen (planeChart hq_pos '' Metric.ball C.a₀ σ₆) :=
    (isOpenEmbedding_planeChart_cmp hq_pos hq_le).isOpenMap _ Metric.isOpen_ball
  have himg_ne : (planeChart hq_pos '' Metric.ball C.a₀ σ₆).Nonempty :=
    ⟨planeChart hq_pos C.a₀, C.a₀, by simp [hσ₆_pos], rfl⟩
  obtain ⟨S, ⟨a, ha_ball, hSa⟩, hSE_S⟩ := hE_dense.inter_open_nonempty _ himg_open himg_ne
  let S_plane : Gr (n + 1 - q) n := planeChart hq_pos a
  have hSE : S_plane ∈ E := by dsimp [S_plane]; rwa [hSa]
  have hS_adm : admissiblePlane W_q S_plane := hE_adm hSE
  have hS_eq : sliceContact (cplx r') W_q S_plane = varietyContact q (cplx r') W_q :=
    hE_eq S_plane hSE
  -- Step 15: Polar Laplacian lower bound in original coordinates
  let γ_W_a : ℂ → Cn n := fun ζ => γ_W (ζ, a)
  let η : ℂ → Cn n := fun ζ => Λ.symm (γ_W_a ζ)
  have hγWa_diff : DifferentiableOn ℂ γ_W_a (disc ϱ₆) :=
    hγW_diff.comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
      fun ζ hζ => ⟨hζ, ha_ball⟩
  have hη_holo : DifferentiableOn ℂ η (disc ϱ₆) :=
    Λ.symm.toContinuousLinearMap.differentiable.comp_differentiableOn hγWa_diff
  have hη_zero : η 0 = 0 := by
    dsimp [η, γ_W_a]
    rw [hγW_zero a ha_ball, map_zero]
  have hμ : ord η = (e : ℕ∞) := by
    change ord (fun ζ => Λ.symm (γ_W_a ζ)) = (e : ℕ∞)
    rw [ord_comp_cle_cmp hϱ₆_pos hγWa_diff Λ.symm, hγW_ord a ha_ball]
  have hh₀_eta : ∀ ζ ∈ disc ϱ₆, Poly.toFn h₀ (η ζ) = 0 := by
    intro ζ hζ
    exact hWq_h0 (γ_W (ζ, a)) (hγW_Wq a ha_ball ζ hζ)
  have hFG_ord : (p : ℕ∞) ≤ ord (fun ζ : ℂ => F₀_fn (η ζ) - U₀ (G₀_fn (η ζ))) := by
    rw [ord_cn_eq]
    refine le_iInf fun j => ?_
    have h1 := hord_W a ha_ball ⟨j.val + 1, by omega⟩
    have hfun : (fun ζ => g'_fn ⟨j.val + 1, by omega⟩ (γ_W (ζ, a))) =
        fun ζ => (F₀_fn (η ζ) - U₀ (G₀_fn (η ζ))) j := by
      funext ζ
      dsimp [g'_fn, g_orig, η, γ_W_a, F₀_fn]
    rwa [hfun] at h1
  have hpolar : ENNReal.ofReal (D * (e : ℝ)) < ((ord (r ∘ η) : ℕ∞) : ℝ≥0∞) :=
    polarLaplacian h0_U h0_bΩ hr hlevi hh₀_holo hF₀_holo hG₀_holo hG₀_zero hR U₀
      hD_ge1 hK_gt hϱ₆_pos hη_holo hη_zero hμ hh₀_eta hp_gt hFG_ord
  -- Steps 16–17: Curve branch parametrization, reparametrization, invariance, contradiction
  have hord_r_eq : ord (cplx r' ∘ γ_W_a) = ord (r ∘ η) := by
    have heq : cplx r' ∘ γ_W_a = cplx (r ∘ η) := rfl
    rw [heq, ord_cplx]
  have hγWa_ord : ord γ_W_a = (e : ℕ∞) := hγW_ord a ha_ball
  have hratio_gt : ENNReal.ofReal D < branchContactRatio (cplx r') γ_W_a := by
    unfold branchContactRatio
    rw [hord_r_eq, hγWa_ord]
    refine (ENNReal.lt_div_iff_mul_lt (Or.inl he_ne0) (Or.inl (ENNReal.natCast_ne_top e))).mpr ?_
    have heq : ENNReal.ofReal D * (e : ℝ≥0∞) = ENNReal.ofReal (D * (e : ℝ)) := by
      rw [← ENNReal.ofReal_natCast e, ← ENNReal.ofReal_mul (by positivity)]
    exact heq ▸ hpolar
  have hγWa_param : IsBranchParam (W_q ⊓ SetGerm.ofSet (S_plane : Set (Cn n))) γ_W_a := by
    refine ⟨ϱ₆, hϱ₆_pos, hγWa_diff, hγW_zero a ha_ball, ?_, ?_⟩
    · intro h0
      have hord := hγW_ord a ha_ball
      have hge : ((e + 1 : ℕ) : ℕ∞) ≤ ord γ_W_a := by
        rw [ord_cn_eq]
        refine le_iInf fun i => ?_
        have hsm : SmoothNear (fun ζ => γ_W_a ζ i) 0 :=
          smoothNear_of_differentiableOn_ball_cmp hϱ₆_pos
            ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hγWa_diff)
        change ((e + 1 : ℕ) : ℕ∞) ≤ ord (fun ζ => γ_W_a ζ i)
        rw [ordProps.1 hsm (e + 1)]
        obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.eventually_nhds_iff.mp h0
        refine ⟨1, δ₀, zero_lt_one, hδ₀, fun ζ hζ => ?_⟩
        have hz0 : γ_W_a ζ = 0 := hsub (Metric.mem_ball.mp hζ)
        simp [hz0]
      rw [hord] at hge
      have : e + 1 ≤ e := by exact_mod_cast hge
      omega
    · rw [← SetGerm.ofSet_inter]
      refine SetGerm.ofSet_mono ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      exact ⟨hγW_Wq a ha_ball ζ hζ, hγW_plane a ha_ball ζ hζ⟩
  obtain ⟨C_a, ⟨hCa_mem, hCa_param⟩, _⟩ :=
    Catlin.Cited.curveGerm_admissiblePlane_isBranchParam hS_adm hγWa_param
  have hCa_irred : C_a.IsIrreducibleAnalyticGerm := hCa_mem.1
  have hCa_dim : C_a.dimWithBot = (1 : WithBot ℕ) := hS_adm.2.2 C_a hCa_mem
  have hcomp_eq : componentContact (cplx r') C_a = branchContactRatio (cplx r') γ_W_a :=
    componentContact_eq_of_const hCa_param fun γ hγ =>
      reparam hCa_irred hCa_dim hγ hCa_param hr'_cplx_smooth
  have hbranch_le_slice : branchContactRatio (cplx r') γ_W_a ≤ sliceContact (cplx r') W_q S_plane := by
    rw [← hcomp_eq, sliceContact_of_admissible (cplx r') hS_adm]
    exact le_iSup₂ (f := fun C (_ : C ∈ (W_q ⊓ SetGerm.ofSet (S_plane : Set (Cn n))).irredComponents) =>
      componentContact (cplx r') C) C_a hCa_mem
  have hvar_gt : ENNReal.ofReal D < varietyContact q (cplx r') W_q :=
    hratio_gt.trans_le (hbranch_le_slice.trans_eq hS_eq)
  have hinv := invariance.1 hq_pos hq_le hWq_var hr'_cplx_smooth Λ.symm
  have hr'_back : (cplx r') ∘ Λ.symm.symm = cplx r := by
    funext z
    simp [r', cplx]
  rw [hr'_back] at hinv
  let W_q_orig : SetGerm0 n := W_q.mapCLE Λ.symm
  have hWq_orig_var : W_q_orig.IsVarietyGerm q := isVarietyGerm_mapCLE_cmp hWq_var Λ.symm
  have hle_Dq := le_Dq_of_isVarietyGerm hq_pos hq_le r 0 hWq_orig_var
  have hshift : shiftedDefining r 0 = r := funext fun z => by simp [shiftedDefining]
  have hvc_eq : varietyContactAt q r 0 W_q_orig = varietyContact q (cplx r) W_q_orig := by
    simp [varietyContactAt, hshift]
  rw [hvc_eq, hinv] at hle_Dq
  have hbot : Catlin.C87.Dq r 0 q < Catlin.C87.Dq r 0 q := by
    calc Catlin.C87.Dq r 0 q = ENNReal.ofReal D := hDq_eq.symm
      _ < varietyContact q (cplx r') W_q := hvar_gt
      _ ≤ Catlin.C87.Dq r 0 q := hle_Dq
  exact lt_irrefl _ hbot

end Catlin.C87.W6
