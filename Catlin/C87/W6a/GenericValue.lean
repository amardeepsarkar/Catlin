import Catlin.C87.W6a.AdmissibleExist
import Catlin.C87.W6a.ChartMin
import Catlin.C87.W6a.GoodSet
import Catlin.C87.W6a.GoodSetGeneric
import Catlin.C87.W6a.OrdProps
import Catlin.C87.W6a.Prop31
import Catlin.C87.W6a.SliceContact
import Catlin.C87.W6d.Thm37Setting
import Catlin.Cited.AnalyticZeroSets
import Catlin.Cited.Grassmannian

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open Catlin Catlin.Standard.Calculus.Grassmannian

namespace Catlin.C87.W6

private noncomputable def chartValue {n q : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n q V) (f : Cn n → ℂ) : ℝ≥0∞ :=
  ⨆ k : Fin C.P, ((chartBranchMin C f k : ℕ∞) : ℝ≥0∞) / (C.e k : ℝ≥0∞)

private noncomputable def chartGoodSet {n q : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n q V) (f : Cn n → ℂ) : Set (Cn (Nq n q)) :=
  Metric.ball C.a₀ C.σ \
    ⋃ k : Fin C.P, {a ∈ Metric.ball C.a₀ C.σ | chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a)))}

private lemma coordSubspaceQ_finrank' {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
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

private lemma planeChart_comp_equiv {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    ∃ (Q : Gr (n - (n + 1 - q)) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace)
      (e : Cn (Nq n q) ≃L[ℂ] (P →L[ℂ] Q.subspace)),
      ∀ a : Cn (Nq n q),
        planeChart (n := n) (q := q) hq1 a =
          graphChart (show n + 1 - q ≤ n by omega) Q P hPQ (e a) := by
  let m : ℕ := n + 1 - q
  have hm : m ≤ n := by omega
  let Q : Gr (n - m) n := ⟨coordSubspaceQ n q, coordSubspaceQ_finrank' hq1 hqn⟩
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
    rw [finrank_hom hm Q hPQ]
    have hcn : Module.finrank ℂ (Cn (Nq n q)) = Nq n q := by simp [Cn]
    have hQ : n - m = q - 1 := by dsimp [m]; omega
    rw [hcn, hQ, Nq]
    exact mul_comm (q - 1) m
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
  let e : Cn (Nq n q) ≃L[ℂ] (P →L[ℂ] Q.subspace) :=
    (LinearEquiv.ofBijective φ hbij).toContinuousLinearEquiv
  refine ⟨Q, P, hPQ, e, fun a => ?_⟩
  apply Gr.ext
  rw [coe_planeChart_of_le hq1 hqn]
  ext z
  rw [mem_planeSubspace_iff hq1 hqn, mem_graphChart_iff hm Q P hPQ (e a)]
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

private lemma isOpenEmbedding_planeChart {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Topology.IsOpenEmbedding (planeChart (n := n) (q := q) hq1) := by
  obtain ⟨Q, P, hPQ, e, he⟩ := planeChart_comp_equiv hq1 hqn
  have hfun : planeChart (n := n) (q := q) hq1 =
      graphChart (show n + 1 - q ≤ n by omega) Q P hPQ ∘ e.toHomeomorph := by
    funext a
    exact he a
  rw [hfun]
  exact (isOpenEmbedding_graphChart (show n + 1 - q ≤ n by omega) Q P hPQ).comp
    e.toHomeomorph.isOpenEmbedding

private lemma denseRange_planeChart {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Dense (Set.range (planeChart (n := n) (q := q) hq1)) := by
  obtain ⟨Q, P, hPQ, e, he⟩ := planeChart_comp_equiv hq1 hqn
  have hrange : Set.range (planeChart (n := n) (q := q) hq1) =
      Set.range (graphChart (show n + 1 - q ≤ n by omega) Q P hPQ) := by
    ext S
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, (he a).symm⟩
    · rintro ⟨A, rfl⟩
      exact ⟨e.symm A, by simp [he]⟩
  rw [hrange, range_graphChart (show n + 1 - q ≤ n by omega) Q P hPQ]
  exact dense_setOf_inf_eq_bot (show n + 1 - q ≤ n by omega) Q

private lemma continuous_grMapCLE {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    Continuous (Gr.mapCLE Λ : Gr m n → Gr m n) := by
  rw [continuous_iff_continuousAt]
  intro S₀
  obtain ⟨B, hB_inj, hB_range⟩ := exists_frame S₀
  let F : Gr m n → (Cn m →L[ℂ] Cn n) := fun S => S.toProj ∘L B
  have hF_cont : Continuous F := continuous_toProj.clm_comp continuous_const
  let V : Set (Gr m n) := {S | Function.Injective (F S)}
  have hVo : IsOpen V :=
    (isOpen_setOf_injective_clm (E := Cn m) (F := Cn n)).preimage hF_cont
  have hFS₀ : F S₀ = B := by
    apply ContinuousLinearMap.ext
    intro u
    have hBu : B u ∈ S₀.subspace := by
      rw [← hB_range]
      exact LinearMap.mem_range_self B.toLinearMap u
    change S₀.subspace.starProjection (B u) = B u
    exact Submodule.starProjection_eq_self_iff.mpr hBu
  have hS₀V : S₀ ∈ V := by
    change Function.Injective (F S₀)
    rw [hFS₀]
    exact hB_inj
  let G : Gr m n → (Cn m →L[ℂ] Cn n) := fun S => Λ.toContinuousLinearMap ∘L F S
  have hG_cont : Continuous G := continuous_const.clm_comp hF_cont
  have hG_inj : ∀ S ∈ V, Function.Injective (G S) := fun S hS => Λ.injective.comp hS
  have hG_range : ∀ S ∈ V,
      (Gr.mapCLE Λ S).subspace = LinearMap.range (G S).toLinearMap := by
    intro S hS
    have hF_range : LinearMap.range (F S).toLinearMap = S.subspace := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨u, rfl⟩
        exact Submodule.starProjection_apply_mem S.subspace (B u)
      · rw [LinearMap.finrank_range_of_inj hS, S.finrank_eq]
        simp [Cn]
    rw [Gr.subspace_mapCLE, ← hF_range]
    ext w
    simp only [G, Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨F S u, ⟨u, rfl⟩, rfl⟩
  have hon : ContinuousOn (Gr.mapCLE Λ) V :=
    continuousOn_gr_of_range hG_cont.continuousOn hG_inj hG_range
  exact hon.continuousAt (hVo.mem_nhds hS₀V)

private noncomputable def grHomeomorph' {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    Gr m n ≃ₜ Gr m n where
  toFun := Gr.mapCLE Λ
  invFun := Gr.mapCLE Λ.symm
  left_inv := Gr.mapCLE_symm_mapCLE Λ
  right_inv := Gr.mapCLE_mapCLE_symm Λ
  continuous_toFun := continuous_grMapCLE Λ
  continuous_invFun := continuous_grMapCLE Λ.symm

private lemma isBranchParam_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) {C : SetGerm0 n}
    {γ : ℂ → Cn n} (hγ : IsBranchParam C γ) :
    IsBranchParam (C.mapCLE Λ) (Λ ∘ γ) := by
  obtain ⟨δ, hδ, hdiff, h0, hnc, himg⟩ := hγ
  refine ⟨δ, hδ, Λ.differentiable.comp_differentiableOn hdiff, by simp [h0], ?_, ?_⟩
  · intro h0'
    apply hnc
    refine h0'.mono fun t ht => ?_
    have := congrArg Λ.symm ht
    simpa using this
  · have himg_eq : (Λ ∘ γ) '' disc δ = Λ '' (γ '' disc δ) := by
      ext w
      simp [Set.mem_image]
    rw [himg_eq]
    exact SetGerm.mapCLE_mono Λ himg

private lemma isBranchParam_comp_cle_iff {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (C : SetGerm0 n)
    (γ : ℂ → Cn n) :
    IsBranchParam (C.mapCLE Λ) (Λ ∘ γ) ↔ IsBranchParam C γ := by
  constructor
  · intro h
    have h' := isBranchParam_comp_cle Λ.symm h
    have hcomp : Λ.symm ∘ (Λ ∘ γ) = γ := by
      ext t i
      simp
    rwa [SetGerm.mapCLE_symm_mapCLE, hcomp] at h'
  · exact isBranchParam_comp_cle Λ

private lemma ord_le_ord_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) {γ : ℂ → Cn n}
    (hγ_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U)
    (hγ0 : γ 0 = 0) :
    ord γ ≤ ord (Λ ∘ γ) := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm => ?_
  obtain ⟨C, δ₁, hC, hδ₁, hbound⟩ := (ordProps.2.2.2.2.2 hγ_diff hγ0).2 m hm
  rw [ord_cn_eq]
  refine le_iInf fun i => ?_
  obtain ⟨U, hU, h0U, hdiff⟩ := hγ_diff
  have hi_diff : DifferentiableOn ℂ (fun t => (Λ (γ t)) i) U :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp
      Λ.differentiable).comp_differentiableOn hdiff
  have hi_smooth : SmoothNear (fun t => (Λ (γ t)) i) 0 :=
    ⟨U, hU, h0U, (hi_diff.contDiffOn hU).restrict_scalars ℝ⟩
  change (m : ℕ∞) ≤ ord (fun t => (Λ (γ t)) i)
  rw [ordProps.1 hi_smooth m]
  refine ⟨(‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * C, δ₁, by positivity, hδ₁, fun t ht => ?_⟩
  have h1 : ‖(Λ (γ t)) i‖ ≤ ‖Λ (γ t)‖ := PiLp.norm_apply_le (Λ (γ t)) i
  have h2 : ‖Λ (γ t)‖ ≤ ‖(Λ : Cn n →L[ℂ] Cn n)‖ * ‖γ t‖ :=
    Λ.toContinuousLinearMap.le_opNorm (γ t)
  have h3 : ‖(Λ : Cn n →L[ℂ] Cn n)‖ * ‖γ t‖ ≤ (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * ‖γ t‖ := by
    gcongr
    linarith
  have h4 : (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * ‖γ t‖ ≤
      (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * (C * ‖t‖ ^ m) := by
    gcongr
    exact hbound t ht
  calc ‖(Λ (γ t)) i‖ ≤ ‖Λ (γ t)‖ := h1
    _ ≤ ‖(Λ : Cn n →L[ℂ] Cn n)‖ * ‖γ t‖ := h2
    _ ≤ (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * ‖γ t‖ := h3
    _ ≤ (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * (C * ‖t‖ ^ m) := h4
    _ = ((‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * C) * ‖t‖ ^ m := by ring

private lemma ord_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) {γ : ℂ → Cn n}
    (hγ_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U)
    (hγ0 : γ 0 = 0) :
    ord (Λ ∘ γ) = ord γ := by
  refine le_antisymm ?_ (ord_le_ord_comp_cle Λ hγ_diff hγ0)
  obtain ⟨U, hU, h0U, hdiff⟩ := hγ_diff
  have hcomp_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ (Λ ∘ γ) U :=
    ⟨U, hU, h0U, Λ.differentiable.comp_differentiableOn hdiff⟩
  have hcomp0 : (Λ ∘ γ) 0 = 0 := by simp [hγ0]
  have hle := ord_le_ord_comp_cle Λ.symm hcomp_diff hcomp0
  have heq : Λ.symm ∘ (Λ ∘ γ) = γ := by
    ext t i
    simp
  rwa [heq] at hle

private lemma branchContactRatio_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    {C : SetGerm0 n} {γ : ℂ → Cn n} (hγ : IsBranchParam C γ) :
    branchContactRatio (f ∘ Λ.symm) (Λ ∘ γ) = branchContactRatio f γ := by
  obtain ⟨δ, hδ, hdiff, h0, _, _⟩ := hγ
  have hcomp_fn : (f ∘ Λ.symm) ∘ (Λ ∘ γ) = f ∘ γ := by
    ext t
    simp
  have hord : ord (Λ ∘ γ) = ord γ :=
    ord_comp_cle Λ ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hdiff⟩ h0
  simp only [branchContactRatio, hcomp_fn, hord]

private lemma componentContact_mapCLE {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    (C : SetGerm0 n) :
    componentContact (f ∘ Λ.symm) (C.mapCLE Λ) = componentContact f C := by
  apply le_antisymm
  · refine iSup₂_le fun γ' hγ' => ?_
    have hγ : IsBranchParam C (Λ.symm ∘ γ') := by
      have h := isBranchParam_comp_cle Λ.symm hγ'
      rwa [SetGerm.mapCLE_symm_mapCLE] at h
    have hratio := branchContactRatio_comp_cle Λ f hγ
    have hcomp_eq : Λ ∘ (Λ.symm ∘ γ') = γ' := by
      ext t i
      simp
    rw [hcomp_eq] at hratio
    rw [hratio]
    exact le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsBranchParam C γ) => branchContactRatio f γ)
      (Λ.symm ∘ γ') hγ
  · refine iSup₂_le fun γ hγ => ?_
    rw [← branchContactRatio_comp_cle Λ f hγ]
    exact le_iSup₂ (f := fun (γ' : ℂ → Cn n) (_ : IsBranchParam (C.mapCLE Λ) γ') =>
        branchContactRatio (f ∘ Λ.symm) γ')
      (Λ ∘ γ) (isBranchParam_comp_cle Λ hγ)

private lemma sliceContact_mapCLE {n q : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    (V : SetGerm0 n) (S : Gr (n + 1 - q) n) :
    sliceContact (f ∘ Λ.symm) (V.mapCLE Λ) (Gr.mapCLE Λ S) = sliceContact f V S := by
  classical
  by_cases hS : admissiblePlane V S
  · have hS' : admissiblePlane (V.mapCLE Λ) (Gr.mapCLE Λ S) :=
      (admissiblePlane_mapCLE_iff Λ V S).mpr hS
    rw [sliceContact_of_admissible _ hS', sliceContact_of_admissible _ hS]
    have hinf : V.mapCLE Λ ⊓ SetGerm.ofSet (Gr.mapCLE Λ S : Set (Cn n)) =
        (V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ := by
      rw [SetGerm.mapCLE_inf, Gr.coe_mapCLE, SetGerm.mapCLE_ofSet]
    rw [hinf]
    apply le_antisymm
    · refine iSup₂_le fun C' hC' => ?_
      have hC : C'.mapCLE Λ.symm ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents :=
        (SetGerm.mem_irredComponents_mapCLE_iff Λ C' _).mp hC'
      have hcc := componentContact_mapCLE Λ f (C'.mapCLE Λ.symm)
      rw [SetGerm.mapCLE_mapCLE_symm] at hcc
      rw [hcc]
      exact le_iSup₂ (f := fun (C : SetGerm0 n)
          (_ : C ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents) =>
          componentContact f C)
        (C'.mapCLE Λ.symm) hC
    · refine iSup₂_le fun C hC => ?_
      have hC' : C.mapCLE Λ ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ).irredComponents := by
        rw [SetGerm.mem_irredComponents_mapCLE_iff, SetGerm.mapCLE_symm_mapCLE]
        exact hC
      rw [← componentContact_mapCLE Λ f C]
      exact le_iSup₂ (f := fun (C' : SetGerm0 n)
          (_ : C' ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ).irredComponents) =>
          componentContact (f ∘ Λ.symm) C')
        (C.mapCLE Λ) hC'
  · have hS' : ¬ admissiblePlane (V.mapCLE Λ) (Gr.mapCLE Λ S) := by
      rwa [admissiblePlane_mapCLE_iff Λ V S]
    rw [sliceContact_of_not_admissible _ hS', sliceContact_of_not_admissible _ hS]

private lemma hasGenericValueOn_mapCLE_iff {n q : ℕ} (Λ : Cn n ≃L[ℂ] Cn n)
    (f : Cn n → ℂ) (V : SetGerm0 n) (c : ℝ≥0∞) :
    HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane (V.mapCLE Λ) S}
        (sliceContact (f ∘ Λ.symm) (V.mapCLE Λ)) c ↔
      HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S}
        (sliceContact f V) c := by
  let hΛ := grHomeomorph' (m := n + 1 - q) (n := n) Λ
  constructor
  · rintro ⟨U', hU'o, hU'd, hU'sub, hU'val⟩
    refine ⟨hΛ ⁻¹' U', hU'o.preimage hΛ.continuous, hU'd.preimage hΛ.isOpenMap, ?_, ?_⟩
    · intro S hS
      exact (admissiblePlane_mapCLE_iff Λ V S).mp (hU'sub hS)
    · intro S hS
      have hval := hU'val (Gr.mapCLE Λ S) hS
      rwa [sliceContact_mapCLE] at hval
  · rintro ⟨U, hUo, hUd, hUsub, hUval⟩
    refine ⟨hΛ.symm ⁻¹' U, hUo.preimage hΛ.symm.continuous, hUd.preimage hΛ.symm.isOpenMap, ?_, ?_⟩
    · intro S' hS'
      have hadm : admissiblePlane V (Gr.mapCLE Λ.symm S') := hUsub hS'
      have h1 := (admissiblePlane_mapCLE_iff Λ V (Gr.mapCLE Λ.symm S')).mpr hadm
      rwa [Gr.mapCLE_mapCLE_symm] at h1
    · intro S' hS'
      have hval := hUval (Gr.mapCLE Λ.symm S') hS'
      have hsc := sliceContact_mapCLE Λ f V (Gr.mapCLE Λ.symm S')
      rw [Gr.mapCLE_mapCLE_symm] at hsc
      exact hsc.trans hval

private lemma genericValue_of_admissible {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) (hadm : admissibleCoords q V)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) :
    HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S}
      (sliceContact f V) (varietyContact q f V) ∧
    (∀ (cd : CoverData n q V) (P_V : MvPolynomial (Fin (Nq n q)) ℂ),
      P_V ≠ 0 →
      let A_V : Set (Cn (Nq n q)) := {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0}
      A_V ⊆ goodSet V cd →
      ∀ a ∈ A_V, varietyContact q f V ≤ sliceContact f V (planeChart hq_pos a)) ∧
    (∀ C : Prop31Chart n q V,
      varietyContact q f V = chartValue C f) := by
  -- Step 1: Fix cd₀, P₀, A₀ and Prop 3.1 charts C_at a₀ on A₀ with chartMin data.
  have step1 :
      ∃ (A₀ : Set (Cn (Nq n q))) (C_at : A₀ → Prop31Chart n q V),
        IsOpen A₀ ∧ Dense A₀ ∧ IsConnected A₀ ∧
        ∀ x : A₀, (C_at x).a₀ = x.1 ∧ Metric.ball x.1 (C_at x).σ ⊆ A₀ := by
    have hprop := prop31 hq_pos hq_le hV hadm
    obtain ⟨cd₀⟩ := hprop.1
    obtain ⟨P₀, hP₀_ne, hP₀_good, hA₀_open, hA₀_dense, hA₀_conn⟩ :=
      goodSetGeneric hq_pos hq_le hV hadm cd₀
    let A₀ : Set (Cn (Nq n q)) := {a | MvPolynomial.eval (fun k => a k) P₀ ≠ 0}
    obtain ⟨_, _, hcharts⟩ := hprop.2 cd₀ P₀ hP₀_ne hP₀_good hA₀_open hA₀_dense hA₀_conn
    let C_at : A₀ → Prop31Chart n q V := fun x => Classical.choose (hcharts x.1 x.2)
    refine ⟨A₀, C_at, hA₀_open, hA₀_dense, hA₀_conn, fun x => ?_⟩
    have hx := Classical.choose_spec (hcharts x.1 x.2)
    exact ⟨hx.1, hx.2.2.1⟩
  obtain ⟨A₀, C_at, _, hA₀_dense, hA₀_conn, hC_at⟩ := step1
  -- Step 2: Overlapping Prop 3.1 charts agree on chartValue.
  have step2 : ∀ (C₁ C₂ : Prop31Chart n q V),
      (Metric.ball C₁.a₀ C₁.σ ∩ Metric.ball C₂.a₀ C₂.σ).Nonempty →
      chartValue C₁ f = chartValue C₂ f := by
    intro C₁ C₂ hne
    have hcm₁ := chartMin C₁ hf
    have hcm₂ := chartMin C₂ hf
    let W : Set (Cn (Nq n q)) := Metric.ball C₁.a₀ C₁.σ ∩ Metric.ball C₂.a₀ C₂.σ
    have hW_open : IsOpen W := Metric.isOpen_ball.inter Metric.isOpen_ball
    obtain ⟨w₀, hw₀⟩ := hne
    have hw₀_cl₁ : w₀ ∈ closure (chartGoodSet C₁ f) := hcm₁.2.2.1.2.2.1 hw₀.1
    have hWO₁ : (W ∩ chartGoodSet C₁ f).Nonempty :=
      mem_closure_iff.mp hw₀_cl₁ W hW_open hw₀
    obtain ⟨w₁, hw₁W, hw₁O₁⟩ := hWO₁
    have hWO₁_open : IsOpen (W ∩ chartGoodSet C₁ f) := hW_open.inter hcm₁.2.2.1.2.1
    have hw₁_cl₂ : w₁ ∈ closure (chartGoodSet C₂ f) := hcm₂.2.2.1.2.2.1 hw₁W.2
    have hWO₁₂ : ((W ∩ chartGoodSet C₁ f) ∩ chartGoodSet C₂ f).Nonempty :=
      mem_closure_iff.mp hw₁_cl₂ (W ∩ chartGoodSet C₁ f) hWO₁_open ⟨hw₁W, hw₁O₁⟩
    obtain ⟨a, ⟨_, ha₁⟩, ha₂⟩ := hWO₁₂
    have hval₁ : sliceContact f V (planeChart C₁.hm_pos a) = chartValue C₁ f :=
      hcm₁.2.2.1.2.2.2 a ha₁
    have hval₂ : sliceContact f V (planeChart C₂.hm_pos a) = chartValue C₂ f :=
      hcm₂.2.2.1.2.2.2 a ha₂
    exact hval₁.symm.trans hval₂
  -- Step 3: Locally constant on connected A₀ gives constant value c_star.
  have step3 : ∃ c_star : ℝ≥0∞, ∀ x : A₀, chartValue (C_at x) f = c_star := by
    obtain ⟨x₀, hx₀⟩ := hA₀_conn.nonempty
    let p₀ : A₀ := ⟨x₀, hx₀⟩
    let c_star : ℝ≥0∞ := chartValue (C_at p₀) f
    refine ⟨c_star, fun x => ?_⟩
    let U_eq : Set (Cn (Nq n q)) := ⋃ (y : A₀) (_ : chartValue (C_at y) f = c_star),
      Metric.ball (C_at y).a₀ (C_at y).σ
    let U_ne : Set (Cn (Nq n q)) := ⋃ (y : A₀) (_ : chartValue (C_at y) f ≠ c_star),
      Metric.ball (C_at y).a₀ (C_at y).σ
    have hU_eq_open : IsOpen U_eq :=
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hU_ne_open : IsOpen U_ne :=
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have h_cover : A₀ ⊆ U_eq ∪ U_ne := by
      intro a ha
      let y : A₀ := ⟨a, ha⟩
      have hy_ball : a ∈ Metric.ball (C_at y).a₀ (C_at y).σ := by
        rw [(hC_at y).1, Metric.mem_ball, dist_self]
        exact (C_at y).hσ
      by_cases hcy : chartValue (C_at y) f = c_star
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨y, hcy, hy_ball⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, hcy, hy_ball⟩)
    have h_disj : Disjoint U_eq U_ne := by
      rw [Set.disjoint_iff]
      rintro a ⟨ha_eq, ha_ne⟩
      obtain ⟨y₁, hy₁, hball₁⟩ := Set.mem_iUnion₂.mp ha_eq
      obtain ⟨y₂, hy₂, hball₂⟩ := Set.mem_iUnion₂.mp ha_ne
      have heq := step2 (C_at y₁) (C_at y₂) ⟨a, hball₁, hball₂⟩
      exact hy₂ (heq.symm.trans hy₁)
    have h_ne_eq : (A₀ ∩ U_eq).Nonempty := by
      refine ⟨x₀, hx₀, Set.mem_iUnion₂.mpr ⟨p₀, rfl, ?_⟩⟩
      rw [(hC_at p₀).1, Metric.mem_ball, dist_self]
      exact (C_at p₀).hσ
    have h_sub_eq : A₀ ⊆ U_eq :=
      hA₀_conn.isPreconnected.subset_left_of_subset_union hU_eq_open hU_ne_open h_disj h_cover h_ne_eq
    have hx_eq : x.1 ∈ U_eq := h_sub_eq x.2
    obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp hx_eq
    have hx_ball : x.1 ∈ Metric.ball (C_at x).a₀ (C_at x).σ := by
      rw [(hC_at x).1, Metric.mem_ball, dist_self]
      exact (C_at x).hσ
    exact (step2 (C_at x) (C_at y) ⟨x.1, hx_ball, hball⟩).trans hy
  obtain ⟨c_star, hc_star⟩ := step3
  -- Step 4: Union O of chart good sets is open and dense in ℂ^{N_q}, with sliceContact = c_star.
  have step4 :
      let O : Set (Cn (Nq n q)) := ⋃ x : A₀, chartGoodSet (C_at x) f
      IsOpen O ∧ Dense O ∧
      ∀ a ∈ O, admissiblePlane V (planeChart hq_pos a) ∧
        sliceContact f V (planeChart hq_pos a) = c_star := by
    dsimp only
    let O : Set (Cn (Nq n q)) := ⋃ x : A₀, chartGoodSet (C_at x) f
    refine ⟨?_, ?_, ?_⟩
    · exact isOpen_iUnion fun x => (chartMin (C_at x) hf).2.2.1.2.1
    · rw [dense_iff_closure_eq]
      refine Set.Subset.antisymm (Set.subset_univ _) ?_
      have hA_sub : A₀ ⊆ closure O := by
        intro a ha
        let x : A₀ := ⟨a, ha⟩
        have ha_ball : a ∈ Metric.ball (C_at x).a₀ (C_at x).σ := by
          rw [(hC_at x).1, Metric.mem_ball, dist_self]
          exact (C_at x).hσ
        have ha_cl : a ∈ closure (chartGoodSet (C_at x) f) :=
          (chartMin (C_at x) hf).2.2.1.2.2.1 ha_ball
        exact closure_mono (Set.subset_iUnion (fun y : A₀ => chartGoodSet (C_at y) f) x) ha_cl
      calc Set.univ = closure A₀ := hA₀_dense.closure_eq.symm
        _ ⊆ closure (closure O) := closure_mono hA_sub
        _ = closure O := closure_closure
    · intro a ha
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp ha
      have ha_ball : a ∈ Metric.ball (C_at x).a₀ (C_at x).σ := hx.1
      have hadm_a := (C_at x).admissible_slice a ha_ball
      have hval_a := (chartMin (C_at x) hf).2.2.1.2.2.2 a hx
      exact ⟨hadm_a, hval_a.trans (hc_star x)⟩
  -- Step 5: Image χ(O) is open and dense in Gr(n - q + 1, n), proving τ(f, V) = c_star exists.
  have step5 :
      HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S}
        (sliceContact f V) c_star ∧
      varietyContact q f V = c_star := by
    let O : Set (Cn (Nq n q)) := ⋃ x : A₀, chartGoodSet (C_at x) f
    obtain ⟨hO_open, hO_dense, hO_prop⟩ := step4
    have hEmb := isOpenEmbedding_planeChart hq_pos hq_le
    have hRange := denseRange_planeChart hq_pos hq_le
    let U_gen : Set (Gr (n + 1 - q) n) := planeChart hq_pos '' O
    have hU_open : IsOpen U_gen := hEmb.isOpenMap O hO_open
    have hU_dense : Dense U_gen := by
      rw [dense_iff_closure_eq]
      refine Set.Subset.antisymm (Set.subset_univ _) ?_
      have hsub : Set.range (planeChart (n := n) (q := q) hq_pos) ⊆ closure U_gen := by
        calc Set.range (planeChart (n := n) (q := q) hq_pos)
            = planeChart hq_pos '' Set.univ := Set.image_univ.symm
          _ = planeChart hq_pos '' closure O := by rw [hO_dense.closure_eq]
          _ ⊆ closure U_gen := image_closure_subset_closure_image hEmb.continuous
      calc Set.univ = closure (Set.range (planeChart (n := n) (q := q) hq_pos)) :=
            hRange.closure_eq.symm
        _ ⊆ closure (closure U_gen) := closure_mono hsub
        _ = closure U_gen := closure_closure
    have hgen : HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S}
        (sliceContact f V) c_star := by
      refine ⟨U_gen, hU_open, hU_dense, ?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact (hO_prop a ha).1
      · rintro _ ⟨a, ha, rfl⟩
        exact (hO_prop a ha).2
    exact ⟨hgen, varietyContact_eq_of_hasGenericValueOn hq_pos hgen⟩
  -- Step 6: (b) chartwise branch-min formula for arbitrary C, and (a) lower bound on arbitrary A_V.
  have step6 :
      (∀ C : Prop31Chart n q V, varietyContact q f V = chartValue C f) ∧
      (∀ (cd : CoverData n q V) (P_V : MvPolynomial (Fin (Nq n q)) ℂ),
        P_V ≠ 0 →
        let A_V : Set (Cn (Nq n q)) := {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0}
        A_V ⊆ goodSet V cd →
        ∀ a ∈ A_V, varietyContact q f V ≤ sliceContact f V (planeChart hq_pos a)) := by
    have hformula : ∀ C : Prop31Chart n q V, varietyContact q f V = chartValue C f := by
      intro C
      have hcm := chartMin C hf
      have hOC_open : IsOpen (chartGoodSet C f) := hcm.2.2.1.2.1
      have ha₀_ball : C.a₀ ∈ Metric.ball C.a₀ C.σ := by
        rw [Metric.mem_ball, dist_self]
        exact C.hσ
      have hOC_ne : (chartGoodSet C f).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hcl : C.a₀ ∈ closure (chartGoodSet C f) := hcm.2.2.1.2.2.1 ha₀_ball
        rw [hemp, closure_empty] at hcl
        exact hcl
      have hEmb := isOpenEmbedding_planeChart hq_pos hq_le
      let U_C : Set (Gr (n + 1 - q) n) := planeChart hq_pos '' chartGoodSet C f
      have hUC_open : IsOpen U_C := hEmb.isOpenMap _ hOC_open
      have hUC_ne : U_C.Nonempty := hOC_ne.image _
      obtain ⟨U_gen, _, hU_dense, _, hU_val⟩ := step5.1
      obtain ⟨S, hSU_C, hSU_gen⟩ := hU_dense.inter_open_nonempty U_C hUC_open hUC_ne
      obtain ⟨a, ha_OC, rfl⟩ := hSU_C
      have h1 : sliceContact f V (planeChart hq_pos a) = c_star := hU_val _ hSU_gen
      have h2 : sliceContact f V (planeChart hq_pos a) = chartValue C f :=
        hcm.2.2.1.2.2.2 a ha_OC
      exact step5.2.trans (h1.symm.trans h2)
    refine ⟨hformula, fun cd P_V hPV_ne hAV_good a ha => ?_⟩
    obtain ⟨hAV_open, hAV_dense, hAV_conn⟩ :=
      Catlin.Cited.analyticZeroSets_mvPolynomial_univ hPV_ne
    have hprop := prop31 hq_pos hq_le hV hadm
    obtain ⟨_, _, hcharts⟩ := hprop.2 cd P_V hPV_ne hAV_good hAV_open hAV_dense hAV_conn
    obtain ⟨C, ha₀, _, _, _⟩ := hcharts a ha
    have ha_ball : a ∈ Metric.ball C.a₀ C.σ := by
      rw [ha₀, Metric.mem_ball, dist_self]
      exact C.hσ
    have hle := (chartMin C hf).2.2.1.1 a ha_ball
    rw [hformula C]
    exact hle
  refine ⟨step5.2 ▸ step5.1, step6.2, step6.1⟩

/-- [c87:prop:W6-generic-value] Existence of the generic variety contact order `τ(f, V)` together with its lower bound on `A_V` and chartwise branch-minimum formula. -/
theorem genericValue {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) :
    HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S}
      (sliceContact f V) (varietyContact q f V) ∧
    (admissibleCoords q V →
      (∀ (cd : CoverData n q V) (P_V : MvPolynomial (Fin (Nq n q)) ℂ),
        P_V ≠ 0 →
        let A_V : Set (Cn (Nq n q)) := {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0}
        A_V ⊆ goodSet V cd →
        ∀ a ∈ A_V, varietyContact q f V ≤ sliceContact f V (planeChart hq_pos a)) ∧
      (∀ C : Prop31Chart n q V,
        varietyContact q f V =
          ⨆ k : Fin C.P, ((chartBranchMin C f k : ℕ∞) : ℝ≥0∞) / (C.e k : ℝ≥0∞))) := by
  have hadm_part : admissibleCoords q V →
      (∀ (cd : CoverData n q V) (P_V : MvPolynomial (Fin (Nq n q)) ℂ),
        P_V ≠ 0 →
        let A_V : Set (Cn (Nq n q)) := {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0}
        A_V ⊆ goodSet V cd →
        ∀ a ∈ A_V, varietyContact q f V ≤ sliceContact f V (planeChart hq_pos a)) ∧
      (∀ C : Prop31Chart n q V,
        varietyContact q f V =
          ⨆ k : Fin C.P, ((chartBranchMin C f k : ℕ∞) : ℝ≥0∞) / (C.e k : ℝ≥0∞)) := by
    intro hadm
    exact (genericValue_of_admissible hq_pos hq_le hV hadm hf).2
  have hgen_part :
      HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S}
        (sliceContact f V) (varietyContact q f V) := by
    by_cases hadm : admissibleCoords q V
    · exact (genericValue_of_admissible hq_pos hq_le hV hadm hf).1
    · have hq_lt : q < n := by
        rcases lt_or_eq_of_le hq_le with hlt | rfl
        · exact hlt
        · exact False.elim (hadm (admissibleCoords_self V))
      have hEx := admissibleExist hq_pos hq_lt hV
      have hL_ne : ({L : Gr (n - q) n |
          (L : Set (Cn n)) ∩ tangentCone (V.purePart q) = {(0 : Cn n)}}).Nonempty :=
        hEx.1.nonempty_of_le (Nat.sub_le n q)
      obtain ⟨L, hL⟩ := hL_ne
      obtain ⟨U, _, hUadm⟩ := hEx.2 L hL
      let Λ : Cn n ≃L[ℂ] Cn n := U.toContinuousLinearEquiv
      have hV' : (V.mapCLE Λ).IsVarietyGerm q := by
        rw [SetGerm.IsVarietyGerm, SetGerm.isAnalyticGerm_mapCLE_iff, SetGerm.dimWithBot_mapCLE]
        exact hV
      have hf' : SmoothNear (f ∘ Λ.symm) 0 := by
        obtain ⟨W, hWo, h0W, hfW⟩ := hf
        refine ⟨Λ.symm ⁻¹' W, hWo.preimage Λ.symm.continuous, by simpa using h0W, ?_⟩
        exact hfW.comp (Λ.symm.toContinuousLinearMap.contDiff.restrict_scalars ℝ).contDiffOn
          (fun _ hw => hw)
      have hgen' := (genericValue_of_admissible hq_pos hq_le hV' hUadm hf').1
      have hgen := (hasGenericValueOn_mapCLE_iff (q := q) Λ f V
        (varietyContact q (f ∘ Λ.symm) (V.mapCLE Λ))).mp hgen'
      have hvc : varietyContact q f V = varietyContact q (f ∘ Λ.symm) (V.mapCLE Λ) :=
        varietyContact_eq_of_hasGenericValueOn hq_pos hgen
      rwa [hvc]
  exact ⟨hgen_part, hadm_part⟩

end Catlin.C87.W6
