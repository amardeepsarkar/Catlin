import Catlin.C87.W6a.IdealType
import Catlin.C87.W6a.BranchIdeal
import Catlin.C87.W6a.ConeEstimate
import Catlin.Cited.AnalyticGerms
import Catlin.Cited.Grassmannian
import Catlin.Cited.ProjectiveGeneric
import Catlin.Cited.TangentCone

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W6

section Helpers

open scoped Topology

private lemma toGrassmannian_isZariskiClosed_local {m n : ℕ} (hm : m ≤ n) {Z : Set (Gr m n)}
    (hZ : Standard.AnalyticGeometry.ProjectiveGeneric.IsZariskiClosed Z) :
    Standard.Calculus.Grassmannian.IsZariskiClosed hm Z := by
  classical
  obtain ⟨T, -, hT⟩ := hZ
  intro Q P hPQ
  let bP : Module.Basis (Fin m) ℂ P :=
    Module.finBasisOfFinrankEq ℂ P
      (Standard.Calculus.Grassmannian.finrank_of_isCompl hm Q hPQ)
  let N : ℕ := Module.finrank ℂ (P →L[ℂ] Q.subspace)
  let bHom : Module.Basis (Fin N) ℂ (P →L[ℂ] Q.subspace) :=
    Module.finBasisOfFinrankEq ℂ (P →L[ℂ] Q.subspace) rfl
  let v : (P →L[ℂ] Q.subspace) → Fin m → Cn n :=
    fun A j => (bP j : Cn n) + (A (bP j) : Cn n)
  have hv_lin : ∀ A : P →L[ℂ] Q.subspace, LinearIndependent ℂ (v A) := by
    intro A
    have hgm := Standard.Calculus.Grassmannian.graphMap_injective hPQ.disjoint A
    exact bP.linearIndependent.map'
      (Standard.Calculus.Grassmannian.graphMap P Q.subspace A).toLinearMap
      (LinearMap.ker_eq_bot.mpr hgm)
  have hv_mem : ∀ (A : P →L[ℂ] Q.subspace) (j : Fin m),
      v A j ∈ Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A := by
    intro A j
    change v A j ∈ (Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A).subspace
    rw [Standard.Calculus.Grassmannian.mem_graphChart_iff]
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
    fun G A => Standard.AnalyticGeometry.ProjectiveGeneric.frameEval (v A) G
  refine ⟨polyFn '' T, ?_, ?_⟩
  · rintro _ ⟨G, -, rfl⟩
    refine ⟨N, bHom, MvPolynomial.bind₁ linEntry G, fun A => ?_⟩
    rw [Standard.AnalyticGeometry.ProjectiveGeneric.eval_bind₁_eq]
    simp only [polyFn, Standard.AnalyticGeometry.ProjectiveGeneric.frameEval, heval_linEntry]
  · ext A
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image]
    exact hT (Standard.Calculus.Grassmannian.graphChart hm Q P hPQ A)
      (v A) (hv_lin A) (hv_mem A)

private lemma isOpen_dense_compl_of_isProperZariskiClosed_local {m n : ℕ} (hm : m ≤ n)
    {Z : Set (Gr m n)}
    (hZ : Standard.AnalyticGeometry.ProjectiveGeneric.IsProperZariskiClosed Z) :
    IsOpen Zᶜ ∧ Dense Zᶜ := by
  have hZg : Standard.Calculus.Grassmannian.IsZariskiClosed hm Z :=
    toGrassmannian_isZariskiClosed_local hm hZ.1
  have hZ_closed : IsClosed Z := hZg.isClosed
  have hZ_nd : IsNowhereDense Z :=
    (Cited.grassmannian.2.2.2.2.2 hm Z hZg hZ.2).1
  have hinter : interior Z = ∅ := by
    simpa [IsNowhereDense, hZ_closed.closure_eq] using hZ_nd
  exact ⟨hZ_closed.isOpen_compl, interior_eq_empty_iff_dense_compl.mp hinter⟩

private lemma projDimWithBot_eq_projGeneric_local {n : ℕ} (Y : Set (ProjCn n)) :
    Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y =
      Standard.AnalyticGeometry.TangentCone.projDimWithBot Y := by
  have hset :
      {k : ℕ | Standard.AnalyticGeometry.ProjectiveGeneric.projHasDim k Y} =
        {d : ℕ | ∃ y ∈ Y, Standard.AnalyticGeometry.TangentCone.IsProjManifoldAt d Y y} := by
    ext k
    simp only [Set.mem_ofPred_eq,
      Standard.AnalyticGeometry.ProjectiveGeneric.projHasDim,
      Standard.AnalyticGeometry.TangentCone.IsProjManifoldAt]
    constructor
    · rintro ⟨y, hy, hman⟩; exact ⟨y, hy, hy, hman⟩
    · rintro ⟨y, hy, -, hman⟩; exact ⟨y, hy, hman⟩
  change sSup ((fun k : ℕ => (k : WithBot ℕ)) '' _) =
      sSup ((fun d : ℕ => (d : WithBot ℕ)) '' _)
  rw [hset]

private lemma idealSliceContact_eq_of_inf_eq {n q k : ℕ}
    (I : Ideal (HoloGerm n)) {W V : SetGerm0 n}
    {S : Gr (n + 1 - q) n} {R : Gr (n + 1 - k) n}
    (h : W ⊓ SetGerm.ofSet (S : Set (Cn n)) = V ⊓ SetGerm.ofSet (R : Set (Cn n))) :
    idealSliceContact I W S = idealSliceContact I V R := by
  have hadm : admissiblePlane W S ↔ admissiblePlane V R := by
    simp only [admissiblePlane, h]
  refine iInf_congr fun f => iInf_congr fun _ => ?_
  change sliceContact f.repFn W S = sliceContact f.repFn V R
  by_cases hS : admissiblePlane W S
  · have hR : admissiblePlane V R := hadm.mp hS
    rw [sliceContact_of_admissible _ hS, sliceContact_of_admissible _ hR, h]
  · have hR : ¬ admissiblePlane V R := fun hR => hS (hadm.mpr hR)
    rw [sliceContact_of_not_admissible _ hS, sliceContact_of_not_admissible _ hR]

private lemma exists_gr_inter_eq_of_le {n q k : ℕ} (_hq : 1 ≤ q) (hqk : q < k) (hkn : k ≤ n)
    (R₀ : Gr (n + 1 - k) n) (L : Gr (n - k + q) n) (hRL : R₀.subspace ≤ L.subspace) :
    ∃ S₀ : Gr (n + 1 - q) n, S₀.subspace ⊓ L.subspace = R₀.subspace := by
  obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L.subspace
  have hdisj : L.subspace ⊓ M = ⊥ := hLM.inf_eq_bot
  have hcodisj : L.subspace ⊔ M = ⊤ := hLM.sup_eq_top
  have hfin_LM := Submodule.finrank_sup_add_finrank_inf_eq L.subspace M
  have hn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  rw [hcodisj, hdisj, finrank_top, hn, finrank_bot, add_zero, L.finrank_eq] at hfin_LM
  have hfin_M : Module.finrank ℂ M = k - q := by omega
  have hRM_bot : R₀.subspace ⊓ M = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right M hRL).trans hdisj.le)
  have hfin_RM := Submodule.finrank_sup_add_finrank_inf_eq R₀.subspace M
  rw [hRM_bot, finrank_bot, add_zero, R₀.finrank_eq, hfin_M] at hfin_RM
  have hfin_S₀ : Module.finrank ℂ ↥(R₀.subspace ⊔ M) = n + 1 - q := by omega
  refine ⟨⟨R₀.subspace ⊔ M, hfin_S₀⟩, le_antisymm ?_ (le_inf le_sup_left hRL)⟩
  intro z ⟨hz_sup, hzL⟩
  obtain ⟨r, hr, m, hm, rfl⟩ := Submodule.mem_sup.mp hz_sup
  have hmL : m ∈ L.subspace := by
    have hsub : (r + m) - r ∈ L.subspace := L.subspace.sub_mem hzL (hRL hr)
    simpa using hsub
  have hm0 : m = 0 := (Submodule.mem_bot ℂ).mp (hdisj ▸ ⟨hmL, hm⟩)
  simpa [hm0] using hr

end Helpers

/-- [c87:aux:W6-monotone] Antitonicity `D_k(I) ≤ D_q(I)` of ideal types for `1 ≤ q ≤ k ≤ n`. -/
theorem monotone {n q k : ℕ} (hq : 1 ≤ q) (hqk : q ≤ k) (hkn : k ≤ n)
    (I : Ideal (HoloGerm n)) :
    idealType I k ≤ idealType I q := by
  by_cases hqk_eq : q = k
  · subst hqk_eq
    exact le_rfl
  have hqk_lt : q < k := lt_of_le_of_ne hqk hqk_eq
  have hk1 : 1 ≤ k := le_trans hq hqk
  have hq_cond : 1 ≤ q ∧ q ≤ n := ⟨hq, le_trans hqk hkn⟩
  have hk_cond : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
  simp only [idealType, hq_cond, hk_cond]
  obtain ⟨M, g, _, _, hI, _, _⟩ := (Catlin.Cited.analyticGerms.2.2.2.2.2.2 n).2 I
  refine iSup₂_le fun V hV => ?_
  -- Step 2: E'_V ⊆ Gr(n - k + 1, n) dense open, admissible, attaining τ(I, V)
  let d : ℕ := n + 1 - k
  let l : ℕ := n - k + q
  let s : ℕ := n + 1 - q
  obtain ⟨E'_V, hE'o, hE'd, _, hE'val⟩ := (branchIdeal hk1 hkn hI hV).2.2.2
  -- Step 3: L₁ := incidenceSnd '' (incidenceFst ⁻¹' E'_V) ⊆ Gr(l, n) is open and dense
  have hdl : d ≤ l := by omega
  have hln : l ≤ n := by omega
  obtain ⟨_, hF_cont, hF_open, _, hS_cont, hS_open, hS_surj⟩ :=
    Catlin.Cited.grassmannian.2.2.2.1 (d := d) (l := l) (n := n) hdl hln
  let preE : Set (Standard.Calculus.Grassmannian.IncidenceSpace d l n) :=
    Standard.Calculus.Grassmannian.incidenceFst ⁻¹' E'_V
  have hpreE_open : IsOpen preE := hE'o.preimage hF_cont
  have hpreE_dense : Dense preE := by
    rw [dense_iff_inter_open]
    intro O hOo hOne
    obtain ⟨p₀, hp₀⟩ := hOne
    obtain ⟨R, ⟨p, hpO, rfl⟩, hpE⟩ := (dense_iff_inter_open.mp hE'd)
      (Standard.Calculus.Grassmannian.incidenceFst '' O) (hF_open O hOo)
      ⟨Standard.Calculus.Grassmannian.incidenceFst p₀, p₀, hp₀, rfl⟩
    exact ⟨p, hpO, hpE⟩
  let L₁ : Set (Gr l n) := Standard.Calculus.Grassmannian.incidenceSnd '' preE
  have hL1_open : IsOpen L₁ := hS_open preE hpreE_open
  have hL1_dense : Dense L₁ := by
    rw [dense_iff_inter_open]
    intro O' hO'o hO'ne
    obtain ⟨L₀, hL₀⟩ := hO'ne
    obtain ⟨p₀, hp₀⟩ := hS_surj L₀
    obtain ⟨p, hpO', hp_pre⟩ := (dense_iff_inter_open.mp hpreE_dense)
      (Standard.Calculus.Grassmannian.incidenceSnd ⁻¹' O') (hO'o.preimage hS_cont)
      ⟨p₀, by simpa [hp₀] using hL₀⟩
    exact ⟨Standard.Calculus.Grassmannian.incidenceSnd p, hpO', p, hp_pre, rfl⟩
  -- Step 4: L₂ contains a dense open set Zᶜ where dim (ℙ(L) ∩ ℙ(C₀ V)) = q - 1
  let Y : Set (ProjCn n) := projOfSet (tangentCone V)
  have hY_alg : Standard.AnalyticGeometry.ProjectiveGeneric.IsProjectiveAlgebraicSet Y := by
    rw [Standard.AnalyticGeometry.ProjectiveGeneric.isProjectiveAlgebraicSet_iff_eval_rep_zero]
    exact Catlin.Cited.tangentCone_isProjAlgSet hV.1
  have hY_dim : Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y =
      ((k - 1 : ℕ) : WithBot ℕ) := by
    rw [projDimWithBot_eq_projGeneric_local]
    exact Catlin.Cited.tangentCone_projDimWithBot hV.1 hk1 hV.2
  have hl1 : 1 ≤ l := by omega
  have hdim_ge : n - 1 ≤ (k - 1) + (l - 1) := by omega
  obtain ⟨Z, hZ_prop, hZ_val⟩ :=
    Catlin.Cited.projectiveGeneric.2.2.1 hl1 hln hY_alg (k - 1) hY_dim hdim_ge
  obtain ⟨hZc_open, hZc_dense⟩ := isOpen_dense_compl_of_isProperZariskiClosed_local hln hZ_prop
  -- Step 5: Choose L ∈ L₁ ∩ Zᶜ and put W := V ⊓ L
  have : Nonempty (Gr l n) := Gr.nonempty_of_le hln
  obtain ⟨L, hL1, hLZc⟩ := (hL1_dense.inter_of_isOpen_left hZc_dense hL1_open).nonempty
  let W : SetGerm0 n := V ⊓ SetGerm.ofSet (L : Set (Cn n))
  have hW_ana : W.IsAnalyticGerm := hV.1.inf (SetGerm.isAnalyticGerm_submodule L.subspace)
  have hW_dim_ge : (q : WithBot ℕ) ≤ W.dimWithBot := by
    have hge := Catlin.Cited.analyticGerms_variety_gr_dim_ge hV L
    have hkq : k - (n - l) = q := by omega
    simpa [W, hkq] using hge
  have hL_cone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (L : Set (Cn n)), c • z ∈ (L : Set (Cn n)) :=
    fun c _ z hz => L.subspace.smul_mem c hz
  have hV_cone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ tangentCone V, c • z ∈ tangentCone V :=
    fun c _ _ hz => smul_mem_tangentCone c hz
  have hLV_cone : ∀ (c : ℂ), c ≠ 0 →
      ∀ z ∈ (L : Set (Cn n)) ∩ tangentCone V, c • z ∈ (L : Set (Cn n)) ∩ tangentCone V :=
    fun c hc z ⟨hzL, hzV⟩ => ⟨hL_cone c hc z hzL, hV_cone c hc z hzV⟩
  have hLV_proj_eq :
      projOfSet ((L : Set (Cn n)) ∩ tangentCone V) = projOfSet (L : Set (Cn n)) ∩ Y :=
    Standard.AnalyticGeometry.TangentCone.projOfSet_inter_of_cone hL_cone hV_cone
  have hLV_proj_dim :
      Standard.AnalyticGeometry.TangentCone.projDimWithBot
        (projOfSet ((L : Set (Cn n)) ∩ tangentCone V)) = ((q - 1 : ℕ) : WithBot ℕ) := by
    rw [hLV_proj_eq, ← projDimWithBot_eq_projGeneric_local]
    have hq_calc : (k - 1) + l - n = q - 1 := by omega
    simpa [hq_calc] using hZ_val L hLZc
  have hLV_dim :
      (SetGerm.ofSet ((L : Set (Cn n)) ∩ tangentCone V) : SetGerm0 n).dimWithBot =
        (q : WithBot ℕ) :=
    (Standard.AnalyticGeometry.TangentCone.dimWithBot_eq_iff_projDimWithBot_eq_of_cone
      hLV_cone hq).mpr hLV_proj_dim
  have hW_dim_le : W.dimWithBot ≤ (q : WithBot ℕ) := by
    rw [← Catlin.Cited.tangentCone_dimWithBot hW_ana, ← hLV_dim]
    have hcone_sub : tangentCone W ⊆ (L : Set (Cn n)) ∩ tangentCone V := by
      intro z hz
      have hz' := (coneEstimate.{0} (n := n)).2.2.1 V L.subspace hz
      exact ⟨hz'.2, hz'.1⟩
    have htcW_ana : (SetGerm.ofSet (tangentCone W) : SetGerm0 n).IsAnalyticGerm :=
      (Catlin.Cited.tangentCone_isHomogAlgSet hW_ana).isAlgSet.isAnalyticGerm 0
    have hLV_ana :
        (SetGerm.ofSet ((L : Set (Cn n)) ∩ tangentCone V) : SetGerm0 n).IsAnalyticGerm :=
      ((Standard.AnalyticGeometry.TangentCone.isHomogAlgSet_submodule L.subspace).inter
        (Catlin.Cited.tangentCone_isHomogAlgSet hV.1)).isAlgSet.isAnalyticGerm 0
    exact Catlin.Cited.analyticGerms_dimWithBot_le_of_le htcW_ana hLV_ana
      (SetGerm.ofSet_mono hcone_sub)
  have hW : W.IsVarietyGerm q := ⟨hW_ana, le_antisymm hW_dim_le hW_dim_ge⟩
  -- Step 6: There is R₀ ∈ E'_V with R₀ ⊆ L
  obtain ⟨p, hp_pre, hp_snd⟩ := hL1
  let R₀ : Gr d n := Standard.Calculus.Grassmannian.incidenceFst p
  have hR₀E : R₀ ∈ E'_V := hp_pre
  have hR₀L : R₀.subspace ≤ L.subspace := by
    have hle : p.1.1.subspace ≤ p.1.2.subspace := p.2
    have hp2 : p.1.2 = L := hp_snd
    simpa [R₀, Standard.Calculus.Grassmannian.incidenceFst, hp2] using hle
  -- Step 7: S := {S ∈ U_L : S ∩ L ∈ E'_V} is open and nonempty in Gr(s, n)
  have hsl_ge : n ≤ s + l := by omega
  have hsl_eq : s + l - n = d := by omega
  obtain ⟨hUL_open, _, hι_cont⟩ := Catlin.Cited.grassmannian.2.2.2.2.1 L hsl_ge
  let U_L : Set (Gr s n) :=
    {S : Gr s n | Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n}
  let ι : U_L → Gr d n := fun S =>
    Gr.cast hsl_eq ⟨S.1.subspace ⊓ L.subspace, S.2⟩
  have hcast_cont : Continuous (Gr.cast hsl_eq : Gr (s + l - n) n → Gr d n) :=
    (Standard.Calculus.Grassmannian.continuous_gr_iff).mpr
      Standard.Calculus.Grassmannian.continuous_toProj
  have hι_cast_cont : Continuous ι := hcast_cont.comp hι_cont
  let calS : Set (Gr s n) := Subtype.val '' (ι ⁻¹' E'_V)
  have hcalS_open : IsOpen calS :=
    hUL_open.isOpenMap_subtype_val _ (hE'o.preimage hι_cast_cont)
  have hcalS_ne : calS.Nonempty := by
    obtain ⟨S₀, hS₀_inter⟩ := exists_gr_inter_eq_of_le hq hqk_lt hkn R₀ L hR₀L
    have hS₀_UL : S₀ ∈ U_L := by
      change Module.finrank ℂ ↥(S₀.subspace ⊓ L.subspace) = s + l - n
      rw [hS₀_inter, R₀.finrank_eq]
      exact hsl_eq.symm
    have hι_S₀ : ι ⟨S₀, hS₀_UL⟩ = R₀ := by
      apply Gr.ext
      change S₀.subspace ⊓ L.subspace = R₀.subspace
      exact hS₀_inter
    refine ⟨S₀, ⟨S₀, hS₀_UL⟩, ?_, rfl⟩
    change ι ⟨S₀, hS₀_UL⟩ ∈ E'_V
    rw [hι_S₀]
    exact hR₀E
  -- Step 8: Choose S ∈ calS ∩ E_W and put R := S ∩ L ∈ E'_V
  obtain ⟨E_W, hEWo, hEWd, _, hEWval⟩ :=
    (branchIdeal hq (le_trans hqk hkn) hI hW).2.2.2
  obtain ⟨S, hS_calS, hS_EW⟩ := hEWd.inter_open_nonempty calS hcalS_open hcalS_ne
  obtain ⟨⟨S', hS'_UL⟩, hS'_pre, hS'_val⟩ := hS_calS
  dsimp only at hS'_val
  subst hS'_val
  let R : Gr d n := ι ⟨S', hS'_UL⟩
  have hR_E'V : R ∈ E'_V := hS'_pre
  -- Step 9 & 10: W ∩ S' = V ∩ R as germs, so τ(I, V) = τ(I, V ∩ R) = τ(I, W ∩ S') = τ(I, W) ≤ sup
  have hgerm_eq :
      W ⊓ SetGerm.ofSet (S' : Set (Cn n)) = V ⊓ SetGerm.ofSet (R : Set (Cn n)) := by
    have hR_sub : (R : Set (Cn n)) = (S' : Set (Cn n)) ∩ (L : Set (Cn n)) := by
      ext z
      rfl
    rw [hR_sub, SetGerm.ofSet_inter]
    dsimp only [W]
    rw [inf_assoc, inf_comm (SetGerm.ofSet (L : Set (Cn n))) (SetGerm.ofSet (S' : Set (Cn n))),
      ← inf_assoc]
  have hslice_eq : idealSliceContact I W S' = idealSliceContact I V R :=
    idealSliceContact_eq_of_inf_eq I hgerm_eq
  calc
    idealVarietyContact k I V = idealSliceContact I V R := (hE'val R hR_E'V).symm
    _ = idealSliceContact I W S' := hslice_eq.symm
    _ = idealVarietyContact q I W := hEWval S' hS_EW
    _ ≤ ⨆ (W' : SetGerm0 n) (_ : W'.IsVarietyGerm q), idealVarietyContact q I W' :=
      le_iSup₂ (f := fun (W' : SetGerm0 n) (_ : W'.IsVarietyGerm q) =>
        idealVarietyContact q I W') W hW

end Catlin.C87.W6
