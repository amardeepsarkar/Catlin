import Catlin.C87.W6a.GoodSet
import Catlin.Cited.ProjectiveGeneric
import Catlin.Cited.FiniteMapImage
import Catlin.Cited.AnalyticZeroSets
import Catlin.Cited.TangentCone
import Catlin.Cited.AnalyticGerms
import Catlin.Cited.Grassmannian
import Catlin.Standard.Holomorphic.CauchyEstimates

set_option autoImplicit false

open scoped Topology
open Catlin

namespace Catlin.C87.W6

private noncomputable abbrev PG_IsZariskiClosed {m n : ℕ} :=
  @Standard.AnalyticGeometry.ProjectiveGeneric.IsZariskiClosed m n

private lemma homogMidxFinset_eq_midxEq (q m : ℕ) :
    homogMidxFinset q m = Standard.Calculus.midxEq (Fin q) m := by
  ext α
  simp [mem_homogMidxFinset, Standard.Calculus.mem_midxEq]

private lemma polydisc_convex {q : ℕ} (r : Fin q → ℝ) : Convex ℝ (polydisc r) := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy i
  · have htri : ‖(a • x + b • y) i‖ ≤ a * ‖x i‖ + b * ‖y i‖ := by
      have hadd : (a • x + b • y) i = (a : ℂ) * x i + (b : ℂ) * y i := by
        simp [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
      rw [hadd]
      refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 : a * ‖x i‖ < a * r i := mul_lt_mul_of_pos_left (hx i) ha_pos
    have h2 : b * ‖y i‖ ≤ b * r i := mul_le_mul_of_nonneg_left (hy i).le hb
    calc ‖(a • x + b • y) i‖ ≤ a * ‖x i‖ + b * ‖y i‖ := htri
      _ < a * r i + b * r i := add_lt_add_of_lt_of_le h1 h2
      _ = r i := by rw [← add_mul, hab, one_mul]

private lemma initialTaylorPoly_ne_zero {q : ℕ} {r' : Fin q → ℝ} (hr' : ∀ i, 0 < r' i)
    {d : Cn q → ℂ} (hd_holo : DifferentiableOn ℂ d (polydisc r'))
    (hd_nz : ∃ w' ∈ polydisc r', d w' ≠ 0) :
    initialTaylorPoly d ≠ 0 := by
  have hex : ∃ m : ℕ, homogTaylorPoly m d ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0U : (0 : Cn q) ∈ polydisc r' := zero_mem_polydisc hr'
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp (isOpen_polydisc r') 0 h0U
    let g : Cn q → Cn 1 := fun x => Cn.mk fun _ : Fin 1 => d x
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R) := by
      intro x hx
      have hdx : DifferentiableAt ℂ d x :=
        hd_holo.differentiableAt ((isOpen_polydisc r').mem_nhds (hR_sub hx))
      refine (differentiableAt_complex_cn_iff.mpr ?_).differentiableWithinAt
      intro _
      exact hdx
    have hhom_zero : ∀ (m : ℕ) (x : Cn q), holoHomogMap m g 0 x = 0 := by
      intro m x
      apply Cn.ext
      intro i
      have heq : holoHomogPoly m (fun y => g y i) 0 = homogTaylorPoly m d := by
        unfold holoHomogPoly homogTaylorPoly
        rw [homogMidxFinset_eq_midxEq]
      simp [holoHomogMap, heq, hall m, Poly.toFn, Poly.zeval]
    have hzero_ball : ∀ x ∈ Metric.ball (0 : Cn q) R, d x = 0 := by
      intro x hx
      have hs := hasSum_holoHomogMap_of_ball hg_diff hx
      simp only [sub_zero, hhom_zero] at hs
      have hgx : g x = 0 := hs.unique hasSum_zero
      simpa [g] using congrArg (fun v : Cn 1 => v 0) hgx
    have hconn : IsConnected (polydisc r') :=
      ⟨⟨0, h0U⟩, (polydisc_convex r').isPreconnected⟩
    have hcl := (Cited.analyticZeroSets_holomorphic_compl (isOpen_polydisc r') hconn
      hd_holo hd_nz).2.1
    have h0_cl : (0 : Cn q) ∈ closure {z ∈ polydisc r' | d z ≠ 0} := hcl h0U
    obtain ⟨x, hx_mem, hx_ball⟩ :=
      Metric.mem_closure_iff.mp h0_cl R hR_pos
    have hx_ball' : x ∈ Metric.ball (0 : Cn q) R := by
      simpa [Metric.mem_ball, dist_comm] using hx_ball
    exact hx_mem.2 (hzero_ball x hx_ball')
  exact Nat.sInf_mem hex

private lemma initialTaylorPoly_mvPoly {q : ℕ} (d : Cn q → ℂ) (hd_ne : initialTaylorPoly d ≠ 0) :
    ∃ P : MvPolynomial (Fin q) ℂ,
      P ≠ 0 ∧ P.IsHomogeneous (initialTaylorDeg d) ∧
      ∀ w : Cn q, MvPolynomial.eval (fun j => w j) P = tildeD d w := by
  let m := initialTaylorDeg d
  let P : MvPolynomial (Fin q) ℂ :=
    ∑ α ∈ homogMidxFinset q m,
      MvPolynomial.C (wirt α 0 d 0 / (midxFact α : ℂ)) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1
  have hren : MvPolynomial.rename Sum.inl P = initialTaylorPoly d := by
    simp only [P, initialTaylorPoly, homogTaylorPoly, map_sum, map_mul, MvPolynomial.rename_C,
      MvPolynomial.rename_monomial]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hbi : Finsupp.mapDomain Sum.inl (Finsupp.equivFunOnFinite.symm α) = Poly.biIdx α 0 := by
      ext k
      rcases k with i | i
      · rw [Poly.biIdx_inl,
          Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) Sum.inl_injective.injOn
            (Set.mem_univ i)]
        rfl
      · rw [Poly.biIdx_inr,
          Finsupp.mapDomain_of_notMem_range (f := Sum.inl) _ (Sum.inr i) (by simp)]
        rfl
    rw [hbi]
    rfl
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hd_ne
    rw [← hren, h0, map_zero]
  have hP_hom : P.IsHomogeneous m := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
    refine MvPolynomial.IsHomogeneous.C_mul ?_ _
    apply MvPolynomial.isHomogeneous_monomial
    have hm : midxAbs α = m := mem_homogMidxFinset.mp hα
    change ∑ i ∈ (Finsupp.equivFunOnFinite.symm α).support,
      (Finsupp.equivFunOnFinite.symm α) i = m
    rw [Finset.sum_subset (Finset.subset_univ _)]
    · simpa [midxAbs] using hm
    · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
  refine ⟨P, hP_ne, hP_hom, fun w => ?_⟩
  have hfn : tildeD d w =
      MvPolynomial.eval (Sum.elim (fun j => w j) fun j => starRingEnd ℂ (w j))
        (MvPolynomial.rename Sum.inl P) := by
    rw [hren]
    rfl
  rw [hfn, MvPolynomial.eval_rename]
  rfl

private lemma mvPolynomial_isHomogeneous_rename {σ τ : Type*} [Fintype σ] [DecidableEq τ]
    {d : ℕ} (f : σ → τ) {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous d) :
    (MvPolynomial.rename f P).IsHomogeneous d := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  apply MvPolynomial.isHomogeneous_monomial
  have hs_w : (Finsupp.weight 1) s = d := hP (MvPolynomial.mem_support_iff.mp hs)
  have hs_deg : s.degree = d := by
    change ∑ i ∈ s.support, s i = d
    simpa [Finsupp.weight_apply, Finsupp.sum] using hs_w
  change (Finsupp.mapDomain f s).degree = d
  rw [Finsupp.degree_mapDomain]
  exact hs_deg

private lemma pgZariski_to_grZariski {m n : ℕ} (hm : m ≤ n) {Z : Set (Gr m n)}
    (hZ : Standard.AnalyticGeometry.ProjectiveGeneric.IsZariskiClosed Z) :
    Standard.Calculus.Grassmannian.IsZariskiClosed hm Z := by
  obtain ⟨T, -, hT⟩ := hZ
  intro Q P hPQ
  let N := Module.finrank ℂ (P →L[ℂ] Q.subspace)
  let bHom : Module.Basis (Fin N) ℂ (P →L[ℂ] Q.subspace) := Module.finBasis ℂ (P →L[ℂ] Q.subspace)
  have hmP : Module.finrank ℂ P = m := Standard.Calculus.Grassmannian.finrank_of_isCompl hm Q hPQ
  let bP : Module.Basis (Fin m) ℂ P := Module.finBasisOfFinrankEq ℂ P hmP
  let L : Fin m × Fin n → MvPolynomial (Fin N) ℂ := fun p =>
    MvPolynomial.C ((bP p.1 : Cn n) p.2) +
      ∑ i : Fin N, MvPolynomial.C ((bHom i (bP p.1) : Cn n) p.2) * MvPolynomial.X i
  let pF : MvPolynomial (Fin m × Fin n) ℂ → MvPolynomial (Fin N) ℂ := MvPolynomial.bind₁ L
  let fF : MvPolynomial (Fin m × Fin n) ℂ → (P →L[ℂ] Q.subspace) → ℂ :=
    fun F A => MvPolynomial.eval (fun i => bHom.repr A i) (pF F)
  refine ⟨fF '' T, ?_, ?_⟩
  · rintro _ ⟨F, _, rfl⟩
    exact ⟨N, bHom, pF F, fun A => rfl⟩
  · ext A
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image]
    let v : Fin m → Cn n := fun j => (bP j : Cn n) + (A (bP j) : Cn n)
    have hv_mem : ∀ j, v j ∈ Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A := fun j =>
      (Standard.Calculus.Grassmannian.mem_graphChart_iff hm Q P hPQ A (v j)).mpr ⟨bP j, rfl⟩
    have hv_li : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      let πP : Cn n →ₗ[ℂ] P := Submodule.projectionOnto P Q.subspace hPQ
      have hπ : ∀ i : Fin m, πP (v i) = bP i := by
        intro i
        simp only [v, map_add, πP]
        have h1 : Submodule.projectionOnto P Q.subspace hPQ (bP i : Cn n) = bP i :=
          Submodule.projectionOnto_apply_left hPQ (bP i)
        have h2 : Submodule.projectionOnto P Q.subspace hPQ (A (bP i) : Cn n) = 0 :=
          Submodule.projectionOnto_apply_right hPQ (A (bP i))
        rw [h1, h2, add_zero]
      have hc' := congrArg πP hc
      rw [map_zero, map_sum] at hc'
      simp only [map_smul, hπ] at hc'
      exact Fintype.linearIndependent_iff.mp bP.linearIndependent c hc' j
    rw [hT (Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A) v hv_li hv_mem]
    refine forall₂_congr fun F _ => ?_
    have heval : fF F A = Standard.AnalyticGeometry.ProjectiveGeneric.frameEval v F := by
      unfold fF pF Standard.AnalyticGeometry.ProjectiveGeneric.frameEval
      rw [Standard.AnalyticGeometry.ProjectiveGeneric.eval_bind₁_eq]
      have harg : (fun p : Fin m × Fin n => MvPolynomial.eval (fun i => bHom.repr A i) (L p)) =
          fun p : Fin m × Fin n => v p.1 p.2 := by
        funext ⟨j, k⟩
        simp only [L, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        have hA : A = ∑ i : Fin N, bHom.repr A i • bHom i := (bHom.sum_repr A).symm
        have hv_jk : v j k = (bP j : Cn n) k + (A (bP j) : Cn n) k := rfl
        rw [hv_jk]
        congr 1
        have hsum_fn : ∀ (s : Finset (Fin N)) (c : Fin N → ℂ),
            (∑ i ∈ s, c i • bHom i) (bP j) = ∑ i ∈ s, c i • bHom i (bP j) := by
          intro s c
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        have hsum : A (bP j) = ∑ i : Fin N, bHom.repr A i • bHom i (bP j) := by
          conv_lhs => rw [hA]
          exact hsum_fn Finset.univ (fun i => bHom.repr A i)
        have hcoe : (A (bP j) : Cn n) = ∑ i : Fin N, bHom.repr A i • (bHom i (bP j) : Cn n) := by
          rw [hsum, Submodule.coe_sum]
          rfl
        have hproj : (A (bP j) : Cn n) k =
            ∑ i : Fin N, (bHom i (bP j) : Cn n) k * bHom.repr A i := by
          change (EuclideanSpace.proj (𝕜 := ℂ) k) (A (bP j) : Cn n) = _
          rw [hcoe, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [mul_comm]
        exact hproj.symm
      rw [harg]
    rw [heval]

private lemma range_planeChart_of_inf_eq_bot {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (S : Gr (n + 1 - q) n) (hSQ : S.subspace ⊓ coordSubspaceQ n q = ⊥) :
    ∃ a : Cn (Nq n q), planeChart hq1 a = S := by
  let π_tail : S.subspace →ₗ[ℂ] Cn (n + 1 - q) :=
    { toFun := fun z => Cn.mk fun j : Fin (n + 1 - q) => (z : Cn n) ⟨q - 1 + j.val, by omega⟩
      map_add' := fun _ _ => by apply Cn.ext; intro j; rfl
      map_smul' := fun _ _ => by apply Cn.ext; intro j; rfl }
  have hinj : Function.Injective π_tail := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hzQ : (z : Cn n) ∈ coordSubspaceQ n q := by
      intro k hk
      have hlt : k.val - (q - 1) < n + 1 - q := by omega
      have hj := congrArg (fun w : Cn (n + 1 - q) => w ⟨k.val - (q - 1), hlt⟩) hz
      have hidx : (⟨q - 1 + (k.val - (q - 1)), by omega⟩ : Fin n) = k := by
        apply Fin.ext; dsimp only; omega
      simpa [π_tail, hidx] using hj
    have hz0 : (z : Cn n) ∈ (⊥ : Submodule ℂ (Cn n)) := hSQ ▸ ⟨z.2, hzQ⟩
    rw [Submodule.mem_bot] at hz0
    exact Subtype.ext hz0
  have hfin : Module.finrank ℂ S.subspace = Module.finrank ℂ (Cn (n + 1 - q)) := by
    rw [S.finrank_eq]
    simp [Cn]
  have hbij : Function.Bijective π_tail :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  let e : S.subspace ≃ₗ[ℂ] Cn (n + 1 - q) := LinearEquiv.ofBijective π_tail hbij
  let M : Matrix (Fin (q - 1)) (Fin (n + 1 - q)) ℂ := Matrix.of fun i j =>
    ((e.symm (Cn.e j) : S.subspace) : Cn n) ⟨i.val, by omega⟩
  let a : Cn (Nq n q) := planeParamOfMatrix M
  refine ⟨a, ?_⟩
  ext z
  rw [coe_planeChart_of_le hq1 hqn]
  suffices hsub : planeSubspace a = S.subspace by rw [hsub]
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_planeSubspace hq1 hqn a, S.finrank_eq])
  have hps : planeSubspace a = LinearMap.range (planeEmbed a) := by
    simp [planeSubspace, hq1, hqn]
  rw [hps, LinearMap.range_le_iff_comap]
  rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin (n + 1 - q)) ℂ).toBasis.span_eq,
    Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change planeEmbed a (Cn.e j) ∈ S.subspace
  have heq : planeEmbed a (Cn.e j) = (e.symm (Cn.e j) : Cn n) := by
    apply Cn.ext
    intro k
    simp only [planeEmbed, LinearMap.coe_mk, AddHom.coe_mk, hqn, ↓reduceDIte, Cn.mk_apply]
    split_ifs with hk
    · rw [Finset.sum_eq_single j]
      · change planeCoeff (planeParamOfMatrix M) ⟨k.val, hk⟩ j * (Cn.e j) j = _
        rw [planeCoeff_planeParamOfMatrix]
        simp only [Cn.e_apply, ↓reduceIte, mul_one]
        rfl
      · intro b _ hb
        simp [hb]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · have hlt : k.val - (q - 1) < n + 1 - q := by omega
      have hπ : (π_tail (e.symm (Cn.e j))) ⟨k.val - (q - 1), hlt⟩ = Cn.e j ⟨k.val - (q - 1), hlt⟩ :=
        congrArg (fun w : Cn (n + 1 - q) => w ⟨k.val - (q - 1), hlt⟩)
          (e.apply_symm_apply (Cn.e j))
      have hidx : (⟨q - 1 + (k.val - (q - 1)), by omega⟩ : Fin n) = k := by
        apply Fin.ext; dsimp only; omega
      simpa [π_tail, hidx] using hπ.symm
  rw [heq]
  exact (e.symm (Cn.e j)).2

private lemma coordSubspaceQ_finrank {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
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

private lemma isNowhereDense_union {α : Type*} [TopologicalSpace α] {s t : Set α}
    (hs : IsNowhereDense s) (ht : IsNowhereDense t) : IsNowhereDense (s ∪ t) := by
  rw [IsNowhereDense] at hs ht ⊢
  rw [closure_union, Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_interior] at hx
  obtain ⟨U, hUsub, hUopen, hxU⟩ := hx
  have hU_sub_cs : U ⊆ closure s := by
    intro y hy
    by_contra hys
    let V := U ∩ (closure s)ᶜ
    have hVopen : IsOpen V := hUopen.inter isClosed_closure.isOpen_compl
    have hVsub : V ⊆ closure t := fun z ⟨hzU, hzs⟩ => (hUsub hzU).resolve_left hzs
    have hyV : y ∈ interior (closure t) := mem_interior.mpr ⟨V, hVsub, hVopen, hy, hys⟩
    rw [ht] at hyV
    exact hyV
  have hx_cs : x ∈ interior (closure s) := mem_interior.mpr ⟨U, hU_sub_cs, hUopen, hxU⟩
  rw [hs] at hx_cs
  exact hx_cs

/-- [c87:aux:W6-good-generic] Existence of a nonzero polynomial on `ℂ^{N_q}` whose nonvanishing locus is an open, dense, connected subset of `goodSet`. -/
theorem goodSetGeneric {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) (hadm : admissibleCoords q V)
    (cd : CoverData n q V) :
    ∃ P_V : MvPolynomial (Fin (Nq n q)) ℂ,
      P_V ≠ 0 ∧
      let A_V : Set (Cn (Nq n q)) := {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0}
      A_V ⊆ goodSet V cd ∧ IsOpen A_V ∧ Dense A_V ∧ IsConnected A_V := by
  let m : ℕ := n + 1 - q
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ n := by omega
  have hsplit := Cited.analyticGerms_purePart_lowerPart hV
  have hVq_pure : (V.purePart q).IsPureVarietyGerm q := hsplit.2.1
  have hVlt_ana : (V.lowerPart q).IsAnalyticGerm := hsplit.2.2.1
  have hVlt_dim := hsplit.2.2.2.1
  -- Step 1: dim P(C_0(V_{<q})) ≤ q - 2 and (G1) fails only on proper Zariski closed Z₁
  have hStep1 : ∃ Z₁ : Set (Gr m n),
      Standard.AnalyticGeometry.ProjectiveGeneric.IsProperZariskiClosed Z₁ ∧
      {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ projOfSet (tangentCone (V.lowerPart q))).Nonempty} ⊆ Z₁ := by
    let Y₁ := projOfSet (tangentCone (V.lowerPart q))
    have hY₁_alg : Standard.AnalyticGeometry.ProjectiveGeneric.IsProjectiveAlgebraicSet Y₁ := by
      have htc := Cited.tangentCone_isHomogAlgSet hVlt_ana
      exact ⟨tangentCone (V.lowerPart q), htc, rfl⟩
    have hdim₁ : Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y₁ +
        ((m - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) := by
      by_cases hle0 : (V.lowerPart q).dimWithBot ≤ (0 : WithBot ℕ)
      · have hY₁_emp : Y₁ = ∅ := (Cited.tangentCone hVlt_ana).2.2.2.2.2.2.1 hle0
        rw [hY₁_emp, Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot_empty]
        simp
      · push Not at hle0
        have hlt_q : (V.lowerPart q).dimWithBot < (q : WithBot ℕ) := by
          rcases hVlt_dim with hbot | hlt
          · exfalso
            rw [hbot, SetGerm.dimWithBot_bot] at hle0
            exact not_lt_of_ge (bot_le : (⊥ : WithBot ℕ) ≤ 0) hle0
          · exact hlt
        have hne_bot : (V.lowerPart q).dimWithBot ≠ ⊥ := by
          intro hbot
          rw [hbot] at hle0
          exact not_lt_of_ge (bot_le : (⊥ : WithBot ℕ) ≤ 0) hle0
        let k := (V.lowerPart q).dim
        have hdim_k : (V.lowerPart q).dimWithBot = (k : WithBot ℕ) :=
          Standard.AnalyticGeometry.AnalyticGerms.dimWithBot_eq_coe_dim_of_ne_bot hne_bot
        have hk_pos : 1 ≤ k := by
          rw [hdim_k] at hle0
          exact WithBot.coe_lt_coe.mp hle0
        have hk_lt : k < q := by
          rw [hdim_k] at hlt_q
          exact WithBot.coe_lt_coe.mp hlt_q
        have hproj_dim : Standard.AnalyticGeometry.TangentCone.projDimWithBot Y₁ =
            ((k - 1 : ℕ) : WithBot ℕ) :=
          Cited.tangentCone_projDimWithBot hVlt_ana hk_pos hdim_k
        have hproj_eq : Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y₁ =
            Standard.AnalyticGeometry.TangentCone.projDimWithBot Y₁ := by
          unfold Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot
            Standard.AnalyticGeometry.TangentCone.projDimWithBot
          congr 1
          ext d
          simp [Standard.AnalyticGeometry.ProjectiveGeneric.projHasDim,
            Standard.AnalyticGeometry.TangentCone.IsProjManifoldAt]
        rw [hproj_eq, hproj_dim]
        norm_cast
        omega
    exact Cited.projectiveGeneric.1 hm_pos hm_le hY₁_alg hdim₁
  obtain ⟨Z₁, hZ₁_prop, hZ₁_sub⟩ := hStep1
  -- Setup nonzero d̃ polynomial and X'
  have hd_init_ne : initialTaylorPoly cd.d ≠ 0 :=
    initialTaylorPoly_ne_zero cd.hr'_pos cd.holo_d cd.d_not_ident_zero
  obtain ⟨P_dtilde, hP_dt_ne, hP_dt_hom, hP_dt_eval⟩ := initialTaylorPoly_mvPoly cd.d hd_init_ne
  let P_H : MvPolynomial (Fin q) ℂ := MvPolynomial.X ⟨q - 1, by omega⟩ * P_dtilde
  have hP_H_ne : P_H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) hP_dt_ne
  have hP_H_hom : P_H.IsHomogeneous (1 + initialTaylorDeg cd.d) :=
    (MvPolynomial.isHomogeneous_X _ _).mul hP_dt_hom
  have hP_H_eval : ∀ w : Cn q, MvPolynomial.eval (fun j => w j) P_H = w ⟨q - 1, by omega⟩ * tildeD cd.d w := by
    intro w
    simp [P_H, hP_dt_eval w]
  let ι_q : Fin q → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hq_le⟩
  let Q_exc : MvPolynomial (Fin n) ℂ := MvPolynomial.rename ι_q P_H
  have hQ_exc_hom : Q_exc.IsHomogeneous (1 + initialTaylorDeg cd.d) :=
    mvPolynomial_isHomogeneous_rename ι_q hP_H_hom
  have hQ_exc_eval : ∀ z : Cn n, MvPolynomial.eval (fun k => z k) Q_exc =
      (if h : 1 ≤ q ∧ q ≤ n then z ⟨q - 1, by omega⟩ else 0) * tildeD cd.d (projFirst q z) := by
    intro z
    simp only [hq_pos, hq_le, and_self, ↓reduceDIte]
    change MvPolynomial.eval (fun k => z k) (MvPolynomial.rename ι_q P_H) = _
    rw [MvPolynomial.eval_rename]
    have hfun : ((fun k : Fin n => z k) ∘ ι_q) = (fun i : Fin q => projFirst q z i) := by
      funext i
      simp [ι_q, projFirst, lt_of_lt_of_le i.isLt hq_le]
    rw [hfun, hP_H_eval]
    simp [projFirst, lt_of_lt_of_le (show q - 1 < q by omega) hq_le]
  let X_q := tangentCone (V.purePart q)
  let X' := exceptionalCone (q := q) V cd.d
  have hXq_tc : Standard.AnalyticGeometry.TangentCone.IsHomogAlgSet X_q :=
    Cited.tangentCone_isHomogAlgSet hVq_pure.1.1
  have hXq_pg : Standard.AnalyticGeometry.ProjectiveGeneric.IsHomogAlgebraicSet X_q := hXq_tc
  have hXq_fmi : Standard.AnalyticGeometry.FiniteMapImage.IsHomogAlgebraicSet X_q := hXq_tc
  have hXq_L : X_q ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {(0 : Cn n)} := by
    rw [Set.inter_comm]
    exact hadm
  have hX'_pg : Standard.AnalyticGeometry.ProjectiveGeneric.IsHomogAlgebraicSet X' := by
    have hzero : Standard.AnalyticGeometry.ProjectiveGeneric.IsHomogAlgebraicSet
        {z : Cn n | (if h : 1 ≤ q ∧ q ≤ n then z ⟨q - 1, by omega⟩ else 0) * tildeD cd.d (projFirst q z) = 0} := by
      refine ⟨1, fun _ => Q_exc, fun _ => 1 + initialTaylorDeg cd.d, fun _ => hQ_exc_hom, ?_⟩
      ext z
      simp [hQ_exc_eval z]
    exact hXq_pg.inter hzero
  have hX'_fmi : Standard.AnalyticGeometry.FiniteMapImage.IsHomogAlgebraicSet X' := hX'_pg
  -- Step 2: C_0(V_q) ∩ L_q = {0}, so π|_{C_0(V_q)} has dim X' = dim π(X')
  have hStep2 : Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot (projFirst q '' X') =
      Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot X' :=
    Cited.finiteMapImage_homog_setDim hq_le hXq_fmi hXq_L hX'_fmi.isAnalyticSet
      (fun _ hz => hz.1)
  -- Step 3: π(X') ⊂ H := {w : w_q d̃(w) = 0}, so dim H ≤ q - 1 and dim X' ≤ q - 1
  have hStep3 : (SetGerm.ofSet X' : SetGerm0 n).dimWithBot ≤ ((q - 1 : ℕ) : WithBot ℕ) := by
    have hX'_L : X' ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {(0 : Cn n)} :=
      (Set.inter_subset_inter_left _ (fun _ hz => hz.1)).trans hXq_L
    have himg_fmi := (Cited.finiteMapImage_homog hq_le hX'_fmi hX'_L).2.2
    have himg_sub : projFirst q '' X' ⊆ {w : Cn q | MvPolynomial.eval (fun j => w j) P_H = 0} := by
      rintro _ ⟨z, hzX', rfl⟩
      rw [Set.mem_ofPred_eq, hP_H_eval]
      have hz_eq := hzX'.2
      simp only [hq_pos, hq_le, and_self, ↓reduceDIte] at hz_eq
      simpa [projFirst, lt_of_lt_of_le (show q - 1 < q by omega) hq_le] using hz_eq
    have himg_dim : Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot (projFirst q '' X') ≤
        ((q - 1 : ℕ) : WithBot ℕ) := by
      refine Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot_le_of_forall fun w _ => ?_
      let Φ : Cn q → Cn q := fun z => z - w
      let Ψ : Cn q → Cn q := fun u => u + w
      have hbih : Standard.AnalyticGeometry.AnalyticGerms.IsLocalBiholo q Set.univ Set.univ w 0 Φ Ψ :=
        { isOpen_left := isOpen_univ
          isOpen_right := isOpen_univ
          mem_left := Set.mem_univ w
          mem_right := Set.mem_univ 0
          holo_fwd := (differentiable_id.sub (differentiable_const w)).differentiableOn
          holo_bwd := (differentiable_id.add (differentiable_const w)).differentiableOn
          map_pt := sub_self w
          inv_pt := zero_add w
          left_inv := Filter.Eventually.of_forall fun z => by simp [Φ, Ψ]
          right_inv := Filter.Eventually.of_forall fun u => by simp [Φ, Ψ] }
      let A₀ : SetGerm0 q :=
        Standard.AnalyticGeometry.AnalyticGerms.comapGerm Ψ hbih.continuousAt_bwd hbih.inv_pt
          (SetGerm.ofSet (projFirst q '' X'))
      have hA₀_ana : A₀.IsAnalyticGerm :=
        (Standard.AnalyticGeometry.AnalyticGerms.isAnalyticGerm_comapGerm_iff hbih _).mpr
          ⟨Set.univ, projFirst q '' X', Set.mem_univ w, himg_fmi.isAnalyticSet, rfl⟩
      have hA₀_dim : A₀.dimWithBot =
          (SetGerm.ofSet (projFirst q '' X') : SetGerm q w).dimWithBot :=
        Standard.AnalyticGeometry.AnalyticGerms.dimWithBot_comapGerm hbih _
      have hA₀_lt : A₀ < (⊤ : SetGerm0 q) := by
        refine lt_of_le_of_ne le_top ?_
        intro htop
        change (SetGerm.ofSet (Ψ ⁻¹' (projFirst q '' X')) : SetGerm0 q) = SetGerm.ofSet Set.univ at htop
        rw [SetGerm.ofSet_eq_iff] at htop
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp htop
        have hball_zero : ∀ u ∈ Metric.ball w r, MvPolynomial.eval (fun j => u j) P_H = 0 := by
          intro u hu
          have huw : dist (u - w) 0 < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          have hmem : u - w ∈ Ψ ⁻¹' (projFirst q '' X') := (hr_sub huw).mpr trivial
          have hmem' : u ∈ projFirst q '' X' := by simpa [Ψ] using hmem
          exact himg_sub hmem'
        have hdense := (Cited.analyticZeroSets_mvPolynomial_univ hP_H_ne).2.1
        obtain ⟨u, hu_ball, hu_nz⟩ := hdense.inter_open_nonempty (Metric.ball w r)
          Metric.isOpen_ball ⟨w, Metric.mem_ball_self hr_pos⟩
        exact hu_nz (hball_zero u hu_ball)
      have htop_irr : (⊤ : SetGerm0 q).IsIrreducibleAnalyticGerm := by
        have h := SetGerm.isIrreducibleAnalyticGerm_submodule (⊤ : Submodule ℂ (Cn q))
        simpa using h
      have hlt_q := Cited.analyticGerms_dim_lt_of_lt htop_irr hA₀_ana hA₀_lt
      have htop_dim : (⊤ : SetGerm0 q).dimWithBot = (q : WithBot ℕ) := by
        have h := SetGerm.dimWithBot_submodule (⊤ : Submodule ℂ (Cn q))
        simpa [Cn] using h
      rw [htop_dim, hA₀_dim] at hlt_q
      cases hdw : (SetGerm.ofSet (projFirst q '' X') : SetGerm q w).dimWithBot with
      | bot => exact bot_le
      | coe d =>
        rw [hdw] at hlt_q
        have hd_lt : d < q := WithBot.coe_lt_coe.mp hlt_q
        exact WithBot.coe_le_coe.mpr (Nat.le_pred_of_lt hd_lt)
    have h0_mem : (0 : Cn n) ∈ X' := zero_mem_exceptionalCone cd.d hVq_pure.1.memBase
    calc (SetGerm.ofSet X' : SetGerm0 n).dimWithBot
        ≤ Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot X' :=
          Standard.AnalyticGeometry.FiniteMapImage.dimWithBot_le_setDimWithBot h0_mem
      _ = Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot (projFirst q '' X') := hStep2.symm
      _ ≤ ((q - 1 : ℕ) : WithBot ℕ) := himg_dim
  -- Step 4: dim P(X') ≤ q - 2 and (G2) fails only on proper Zariski closed Z₂
  have hStep4 : ∃ Z₂ : Set (Gr m n),
      Standard.AnalyticGeometry.ProjectiveGeneric.IsProperZariskiClosed Z₂ ∧
      {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ projOfSet X').Nonempty} ⊆ Z₂ := by
    let Y₂ := projOfSet X'
    have hY₂_alg : Standard.AnalyticGeometry.ProjectiveGeneric.IsProjectiveAlgebraicSet Y₂ :=
      ⟨X', hX'_pg, rfl⟩
    have hdim₂ : Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y₂ +
        ((m - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) := by
      by_cases hne : Y₂.Nonempty
      · have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X', c • z ∈ X' :=
          fun _ hc _ hz => hX'_pg.smul_mem hc hz
        have hbridge := Standard.AnalyticGeometry.ProjectiveGeneric.dimWithBot_cone_eq_projDimWithBot_add_one
          hcone hne
        cases hpy : Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y₂ with
        | bot => simp
        | coe d =>
          rw [hpy] at hbridge
          have hle : ((d + 1 : ℕ) : WithBot ℕ) ≤ ((q - 1 : ℕ) : WithBot ℕ) := by
            have h1 : (d : WithBot ℕ) + 1 ≤ ((q - 1 : ℕ) : WithBot ℕ) := hbridge ▸ hStep3
            exact_mod_cast h1
          have hd_le : d + 1 ≤ q - 1 := WithBot.coe_le_coe.mp hle
          have hm_sub : m - 1 = n - q := by dsimp only [m]; omega
          have hlt_nat : d + (m - 1) < n - 1 := by rw [hm_sub]; omega
          change ((d : WithBot ℕ) + ((m - 1 : ℕ) : WithBot ℕ)) < ((n - 1 : ℕ) : WithBot ℕ)
          norm_cast
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot_empty]
        simp
    exact Cited.projectiveGeneric.1 hm_pos hm_le hY₂_alg hdim₂
  obtain ⟨Z₂, hZ₂_prop, hZ₂_sub⟩ := hStep4
  -- Step 5: P(C_0(V_q)) is pure of dimension q - 1 = n - m; (G3) fails only on proper Zariski closed Z₃
  have hStep5 : ∃ Z₃ : Set (Gr m n),
      Standard.AnalyticGeometry.ProjectiveGeneric.IsProperZariskiClosed Z₃ ∧
      {S : Gr m n | ¬ ((projOfSet (S : Set (Cn n)) ∩ projOfSet X_q).Finite ∧
        ∀ y ∈ projOfSet (S : Set (Cn n)) ∩ projOfSet X_q,
          IsProjSmoothPoint (projOfSet X_q) y ∧
            projTangentSpace (projOfSet X_q) y ⊓
              projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥)} ⊆ Z₃ := by
    have hXq_pure_tc := Cited.tangentCone_isPureAlgSet hVq_pure.1.1 hVq_pure
    have hXq_pure_zero : (SetGerm.ofSet X_q : SetGerm0 n).IsPureVarietyGerm q :=
      hXq_pure_tc.isPureVarietyGerm_zero
    have hY₃_pure : Standard.AnalyticGeometry.ProjectiveGeneric.IsPureProjAlgebraicSet
        (n - m) (projOfSet X_q) := by
      have hnm : n - m = q - 1 := by omega
      rw [hnm]
      exact Standard.AnalyticGeometry.ProjectiveGeneric.isPureProjAlgebraicSet_projOfSet_of_cone
        hq_pos hXq_pg hXq_pure_zero
    exact Cited.projectiveGeneric.2.1 hm_pos hm_le hY₃_pure
  obtain ⟨Z₃, hZ₃_prop, hZ₃_sub⟩ := hStep5
  -- Step 6: Z₁ ∪ Z₂ ∪ Z₃ is Zariski closed and nowhere dense, hence proper; P_V in chart
  have hStep6 : ∃ P_V : MvPolynomial (Fin (Nq n q)) ℂ,
      P_V ≠ 0 ∧ {a : Cn (Nq n q) | MvPolynomial.eval (fun k => a k) P_V ≠ 0} ⊆ goodSet V cd := by
    let Z : Set (Gr m n) := Z₁ ∪ Z₂ ∪ Z₃
    have hZ_pg : PG_IsZariskiClosed Z :=
      (hZ₁_prop.1.union hZ₂_prop.1).union hZ₃_prop.1
    have hnd₁ : IsNowhereDense Z₁ :=
      (Cited.grassmannian.2.2.2.2.2 hm_le Z₁ (pgZariski_to_grZariski hm_le hZ₁_prop.1) hZ₁_prop.2).1
    have hnd₂ : IsNowhereDense Z₂ :=
      (Cited.grassmannian.2.2.2.2.2 hm_le Z₂ (pgZariski_to_grZariski hm_le hZ₂_prop.1) hZ₂_prop.2).1
    have hnd₃ : IsNowhereDense Z₃ :=
      (Cited.grassmannian.2.2.2.2.2 hm_le Z₃ (pgZariski_to_grZariski hm_le hZ₃_prop.1) hZ₃_prop.2).1
    have hZ_nd : IsNowhereDense Z := (isNowhereDense_union hnd₁ hnd₂).union hnd₃
    have hZ_ne : Z ≠ Set.univ := by
      intro huniv
      rw [huniv, IsNowhereDense, closure_univ, interior_univ] at hZ_nd
      have hmem : planeChart hq_pos (0 : Cn (Nq n q)) ∈ (Set.univ : Set (Gr m n)) := Set.mem_univ _
      rw [hZ_nd] at hmem
      exact hmem
    let Q : Gr (n - m) n := ⟨coordSubspaceQ n q, coordSubspaceQ_finrank hq_pos hq_le⟩
    let P : Submodule ℂ (Cn n) := Q.subspaceᗮ
    have hPQ : IsCompl P Q.subspace := (Submodule.isCompl_orthogonal Q.subspace).symm
    obtain ⟨f, _, hf_ne, hf_sub⟩ :=
      (Cited.grassmannian.2.2.2.2.2 hm_le Z (pgZariski_to_grZariski hm_le hZ_pg) hZ_ne).2.2 Q P hPQ
    have hex_A : ∃ A : P →L[ℂ] Q.subspace, f A ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf_ne (funext hall)
    obtain ⟨A, hA_ne⟩ := hex_A
    let S₀ : Gr m n := Standard.Calculus.Grassmannian.graphChart hm_le Q P hPQ A
    have hS₀_notZ : S₀ ∉ Z := fun hmem => hA_ne (hf_sub hmem)
    have hS₀_inf : S₀.subspace ⊓ coordSubspaceQ n q = ⊥ :=
      Standard.Calculus.Grassmannian.graphChart_inf_eq_bot hm_le Q P hPQ A
    obtain ⟨a₀, ha₀_eq⟩ := range_planeChart_of_inf_eq_bot hq_pos hq_le S₀ hS₀_inf
    have ha₀_notZ : planeChart hq_pos a₀ ∉ Z := ha₀_eq ▸ hS₀_notZ
    obtain ⟨P_V, hP_V_ne, hP_V_van⟩ :=
      Standard.AnalyticGeometry.ProjectiveGeneric.IsZariskiClosed.exists_planeChart_poly_ne_zero
        hq_pos hq_le hZ_pg ha₀_notZ
    refine ⟨P_V, hP_V_ne, fun a ha_nz => ?_⟩
    have ha_notZ : planeChart hq_pos a ∉ Z := fun hmem => ha_nz (hP_V_van a hmem)
    have ha_not1 : planeChart hq_pos a ∉ Z₁ := fun h => ha_notZ (Or.inl (Or.inl h))
    have ha_not2 : planeChart hq_pos a ∉ Z₂ := fun h => ha_notZ (Or.inl (Or.inr h))
    have ha_not3 : planeChart hq_pos a ∉ Z₃ := fun h => ha_notZ (Or.inr h)
    have hSa_eq : (planeChart hq_pos a : Set (Cn n)) = (planeSubspace a : Set (Cn n)) :=
      congrArg (fun S : Submodule ℂ (Cn n) => (S : Set (Cn n))) (coe_planeChart_of_le hq_pos hq_le a)
    have hG1 : (planeSubspace a : Set (Cn n)) ∩ tangentCone (V.lowerPart q) ⊆ {(0 : Cn n)} := by
      have hemp : projOfSet (planeSubspace a : Set (Cn n)) ∩
          projOfSet (tangentCone (V.lowerPart q)) = ∅ := by
        rw [← hSa_eq]
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        exact ha_not1 (hZ₁_sub ⟨y, hy⟩)
      have hcone₁ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (planeSubspace a : Set (Cn n)),
          c • z ∈ (planeSubspace a : Set (Cn n)) :=
        fun c _ z hz => (planeSubspace a).smul_mem c hz
      have hcone₂ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ tangentCone (V.lowerPart q),
          c • z ∈ tangentCone (V.lowerPart q) :=
        fun c _ z hz => smul_mem_tangentCone c hz
      exact (Standard.AnalyticGeometry.TangentCone.projOfSet_inter_eq_empty_iff_of_cone
        hcone₁ hcone₂).mp hemp
    have hG2 : (planeSubspace a : Set (Cn n)) ∩ X' ⊆ {(0 : Cn n)} := by
      have hemp : projOfSet (planeSubspace a : Set (Cn n)) ∩ projOfSet X' = ∅ := by
        rw [← hSa_eq]
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        exact ha_not2 (hZ₂_sub ⟨y, hy⟩)
      have hcone₁ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (planeSubspace a : Set (Cn n)),
          c • z ∈ (planeSubspace a : Set (Cn n)) :=
        fun c _ z hz => (planeSubspace a).smul_mem c hz
      have hcone₂ : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ X', c • z ∈ X' :=
        fun _ hc _ hz => hX'_pg.smul_mem hc hz
      exact (Standard.AnalyticGeometry.TangentCone.projOfSet_inter_eq_empty_iff_of_cone
        hcone₁ hcone₂).mp hemp
    have hG3 : let Ia := projOfSet (planeSubspace a : Set (Cn n)) ∩ projOfSet X_q
        Ia.Finite ∧ ∀ y ∈ Ia, IsProjSmoothPoint (projOfSet X_q) y ∧
          projTangentSpace (projOfSet X_q) y ⊓
            projTangentSpace (projOfSet (planeSubspace a : Set (Cn n))) y = ⊥ := by
      have h3 : (projOfSet (planeChart hq_pos a : Set (Cn n)) ∩ projOfSet X_q).Finite ∧
          ∀ y ∈ projOfSet (planeChart hq_pos a : Set (Cn n)) ∩ projOfSet X_q,
            IsProjSmoothPoint (projOfSet X_q) y ∧
              projTangentSpace (projOfSet X_q) y ⊓
                projTangentSpace (projOfSet (planeChart hq_pos a : Set (Cn n))) y = ⊥ := by
        by_contra hnot
        exact ha_not3 (hZ₃_sub hnot)
      simpa [hSa_eq] using h3
    exact ⟨hG1, hG2, hG3⟩
  obtain ⟨P_V, hP_V_ne, hP_V_sub⟩ := hStep6
  -- Step 7: {P_V ≠ 0} is open, dense and connected
  have hStep7 := Cited.analyticZeroSets_mvPolynomial_univ hP_V_ne
  exact ⟨P_V, hP_V_ne, hP_V_sub, hStep7⟩

end Catlin.C87.W6
