import Mathlib
import Catlin.C84.W3c.MapPhi
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3c.GraphEquations
import Catlin.C84.W3a.Lem73
import Catlin.Cited.RegularValue
import Catlin.Cited.TangentDerivative
import Catlin.Cited.WirtingerChainRule

set_option autoImplicit false

open scoped ComplexConjugate ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W3

private theorem applyList_append_singleton {n : ℕ} (Ls : _root_.List (CVField n))
    (X : CVField n) (f : Cn n → ℂ) :
    CVField.applyList (Ls ++ [X]) f = CVField.applyList Ls (X.apply f) := by
  unfold CVField.applyList
  rw [_root_.List.foldr_append]
  rfl

private theorem L_n_mem_crTangent_orbitM {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) {z : Cn n} (hz : z ∈ orbitM μ L_n) :
    L_n z ∈ crTangent (orbitM μ L_n) z := by
  classical
  set I : Finset (Fin (2 * n)) := orbitIdx μ L_n
  set M : Set (Cn n) := orbitM μ L_n
  have hcard : Fintype.card ↥(Iᶜ) = 2 * n - I.card := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  let e : Fin (2 * n - I.card) ≃ ↥(Iᶜ) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let ρ : Fin (2 * n - I.card) → Cn n → ℝ :=
    fun r w => realCoord (e r).1 w - realPolyEval (orbitPoly μ L_n (e r).1) w
  have hρ_smooth : ∀ r : Fin (2 * n - I.card), ContDiffOn ℝ ∞ (ρ r) Set.univ := fun r =>
    ((contDiff_realCoord (e r).1).sub (contDiff_realPolyEval (orbitPoly μ L_n (e r).1))).contDiffOn
  have hρ_lin : ∀ w : Cn n,
      LinearIndependent ℝ (fun r : Fin (2 * n - I.card) => fderiv ℝ (ρ r) w) := by
    intro w
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hmem_not : (e s).1 ∉ I := Finset.mem_compl.mp (e s).2
    have hbasis_I : ∀ i ∈ I, realCoord i (realBasis (e s).1) = 0 := by
      intro i hi
      have hne : i ≠ (e s).1 := fun heq => hmem_not (heq ▸ hi)
      simp [realCoord_realBasis, hne]
    have hval := congrArg (fun L : Cn n →L[ℝ] ℝ => L (realBasis (e s).1)) hc
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, zero_apply] at hval
    have hterm : ∀ r : Fin (2 * n - I.card),
        fderiv ℝ (ρ r) w (realBasis (e s).1) = if r = s then 1 else 0 := by
      intro r
      have hd1 : HasFDerivAt (realCoord (e r).1) (realCoordCLM (e r).1) w :=
        hasFDerivAt_realCoord (e r).1 w
      have hd2 : DifferentiableAt ℝ (realPolyEval (orbitPoly μ L_n (e r).1)) w :=
        (contDiff_realPolyEval (orbitPoly μ L_n (e r).1)).contDiffAt.differentiableAt (by simp)
      change fderiv ℝ (realCoord (e r).1 - realPolyEval (orbitPoly μ L_n (e r).1)) w
          (realBasis (e s).1) = _
      rw [(hd1.sub hd2.hasFDerivAt).fderiv, sub_apply, realCoordCLM_apply,
        fderiv_realPolyEval_eq_zero_of_vars_subset (orbitPoly_vars μ L_n (e r).1) w _ hbasis_I,
        sub_zero, realCoord_realBasis]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : (e r).1 ≠ (e s).1 := fun heq => hrs (e.injective (Subtype.ext heq))
        simp [hrs, hne]
    simpa [hterm] using hval
  have hM_eq : M = {w ∈ (Set.univ : Set (Cn n)) | ∀ r : Fin (2 * n - I.card), ρ r w = 0} := by
    rw [show M = orbitM μ L_n from rfl, orbitM_eq_graph]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, ρ, realPolyEval, sub_eq_zero]
    constructor
    · intro hw r
      exact hw (e r).1 (Finset.mem_compl.mp (e r).2)
    · intro hw q hq
      let qsub : ↥(Iᶜ) := ⟨q, Finset.mem_compl.mpr hq⟩
      simpa [e.apply_symm_apply qsub] using hw (e.symm qsub)
  have htan_iff : ∀ v : Cn n,
      v ∈ realTangent M z ↔ ∀ r : Fin (2 * n - I.card), fderiv ℝ (ρ r) z v = 0 := by
    intro v
    have hz' : z ∈ {w ∈ (Set.univ : Set (Cn n)) | ∀ r : Fin (2 * n - I.card), ρ r w = 0} :=
      hM_eq ▸ hz
    have hvan := Catlin.Cited.regularValue_tangent_vanishing isOpen_univ hρ_smooth
      (fun w _ => hρ_lin w) hz' v
    rw [← hM_eq] at hvan
    exact hvan.symm
  let A : Fin n → Poly (Fin n) := fun k => Classical.choose (h.L_homog k)
  have hA : ∀ k : Fin n, ∀ w : Cn n, L_n w k = Poly.toFn (A k) w :=
    fun k w => congrFun (Classical.choose_spec (h.L_homog k)).2 w
  have hvan_r : ∀ r : Fin (2 * n - I.card),
      L_n.apply (cplx (ρ r)) z = 0 ∧ L_n.applyBar (cplx (ρ r)) z = 0 := by
    intro r
    let gr : Poly (Fin n) :=
      realCoordPoly (e r).1 - realPolyToPoly (orbitPoly μ L_n (e r).1)
    have hgr_eq : Poly.toFn gr = cplx (ρ r) := by
      funext w
      change Poly.zeval (realCoordPoly (e r).1 - realPolyToPoly (orbitPoly μ L_n (e r).1))
          (fun k => w k) = (ρ r w : ℂ)
      simp only [Poly.zeval, map_sub]
      change Poly.toFn (realCoordPoly (e r).1) w -
          Poly.toFn (realPolyToPoly (orbitPoly μ L_n (e r).1)) w = (ρ r w : ℂ)
      rw [toFn_realCoordPoly, toFn_realPolyToPoly]
      simp [cplx, ρ]
    have hgr_M : ∀ w ∈ M, Poly.toFn gr w = 0 := by
      intro w hw
      have hrw : ρ r w = 0 :=
        (show w ∈ {u ∈ (Set.univ : Set (Cn n)) | ∀ r', ρ r' u = 0} from hM_eq ▸ hw).2 r
      rw [hgr_eq]
      simp [cplx, hrw]
    have hgr_list := (lem73 h gr).mp hgr_M
    let pHol : Poly (Fin n) := ∑ k : Fin n, A k * MvPolynomial.pderiv (Sum.inl k) gr
    let pBar : Poly (Fin n) :=
      ∑ k : Fin n, Poly.conjPoly (A k) * MvPolynomial.pderiv (Sum.inr k) gr
    have hpHol_eq : Poly.toFn pHol = L_n.apply (Poly.toFn gr) := by
      funext w
      simp only [pHol, Poly.toFn, Poly.zeval, map_sum, map_mul, VField.apply_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      change Poly.toFn (A k) w * Poly.toFn (MvPolynomial.pderiv (Sum.inl k) gr) w =
        L_n w k * dz k (Poly.toFn gr) w
      rw [← hA k w, Catlin.Cited.polyIdentity_dz]
    have hpBar_eq : Poly.toFn pBar = L_n.applyBar (Poly.toFn gr) := by
      funext w
      simp only [pBar, Poly.toFn, Poly.zeval, map_sum, map_mul, VField.applyBar_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      change Poly.toFn (Poly.conjPoly (A k)) w *
          Poly.toFn (MvPolynomial.pderiv (Sum.inr k) gr) w =
        conj (L_n w k) * dzbar k (Poly.toFn gr) w
      rw [Poly.toFn_conjPoly, ← hA k w, Catlin.Cited.polyIdentity_dzbar]
    have hpHol_M : ∀ w ∈ M, Poly.toFn pHol w = 0 := by
      refine (lem73 h pHol).mpr fun Ls hLs => ?_
      rw [hpHol_eq, ← CVField.apply_ofHol, ← applyList_append_singleton]
      refine hgr_list (Ls ++ [CVField.ofHol L_n]) fun L hL => ?_
      rcases _root_.List.mem_append.mp hL with hL1 | hL2
      · exact hLs L hL1
      · rw [_root_.List.mem_singleton.mp hL2]; exact Or.inl rfl
    have hpBar_M : ∀ w ∈ M, Poly.toFn pBar w = 0 := by
      refine (lem73 h pBar).mpr fun Ls hLs => ?_
      rw [hpBar_eq, ← CVField.apply_ofBar, ← applyList_append_singleton]
      refine hgr_list (Ls ++ [CVField.ofBar L_n]) fun L hL => ?_
      rcases _root_.List.mem_append.mp hL with hL1 | hL2
      · exact hLs L hL1
      · rw [_root_.List.mem_singleton.mp hL2]; exact Or.inr rfl
    rw [← hgr_eq]
    exact ⟨hpHol_eq ▸ hpHol_M z hz, hpBar_eq ▸ hpBar_M z hz⟩
  refine ⟨(htan_iff (L_n z)).mpr fun r => ?_, (htan_iff (Complex.I • L_n z)).mpr fun r => ?_⟩
  · have hsum : (fderiv ℝ (ρ r) z (L_n z) : ℂ) = 0 := by
      have h1 := dzDir_add_dzbarDir (L_n z) (cplx (ρ r)) z
      rw [← VField.apply_eq_dzDir, ← VField.applyBar_eq_dzbarDir, (hvan_r r).1, (hvan_r r).2,
        add_zero] at h1
      have hfd := congrArg (fun L : Cn n →L[ℝ] ℂ => L (L_n z))
        (Complex.ofRealCLM.hasFDerivAt.comp z
          (((hρ_smooth r).contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ z))).differentiableAt
            (by simp)).hasFDerivAt).fderiv
      change fderiv ℝ (cplx (ρ r)) z (L_n z) = (fderiv ℝ (ρ r) z (L_n z) : ℂ) at hfd
      rw [← hfd, h1]
    exact Complex.ofReal_eq_zero.mp hsum
  · have hsum : (fderiv ℝ (ρ r) z (Complex.I • L_n z) : ℂ) = 0 := by
      have h1 := dzDir_add_dzbarDir (Complex.I • L_n z) (cplx (ρ r)) z
      rw [dzDir_smul_dir, dzbarDir_smul_dir, ← VField.apply_eq_dzDir, ← VField.applyBar_eq_dzbarDir,
        (hvan_r r).1, (hvan_r r).2, mul_zero, mul_zero, add_zero] at h1
      have hfd := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Complex.I • L_n z))
        (Complex.ofRealCLM.hasFDerivAt.comp z
          (((hρ_smooth r).contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ z))).differentiableAt
            (by simp)).hasFDerivAt).fderiv
      change fderiv ℝ (cplx (ρ r)) z (Complex.I • L_n z) =
        (fderiv ℝ (ρ r) z (Complex.I • L_n z) : ℂ) at hfd
      rw [← hfd, h1]
    exact Complex.ofReal_eq_zero.mp hsum

/-- [c84:aux:W3-CR] CR-property of `f|_N`: at every point of `N ⊆ ℂ^J`, `T^{1,0} N` is spanned by `L̂ = π_* L_n`, and `L̂̄(f_j) = 0` on `N` for every `j`. -/
theorem crProperty {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let J := orbitIdxJ Λ.recip L_n
    let N_J : Set (Cn J.card) :=
      {u : Cn J.card | embedSubspace J u ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n}
    let Lhat : VField J.card := fun u =>
      restrictSubspace J (L_n (orbitGraphF Λ.recip L_n (embedSubspace J u)))
    (∀ u ∈ N_J, crTangent N_J u = Submodule.span ℂ {Lhat u}) ∧
    (∀ j : Fin n, ∀ P : Poly (Fin J.card),
      (∀ u : Cn J.card, Poly.toFn P u = orbitGraphF Λ.recip L_n (embedSubspace J u) j) →
      (∀ u ∈ N_J, Lhat.applyBar (Poly.toFn P) u = 0) ∧
      (∀ E : VField J.card, (∀ u ∈ N_J, E u ∈ crTangent N_J u) →
        ∀ u ∈ N_J, E.applyBar (Poly.toFn P) u = 0)) := by
  dsimp only
  set J : Finset (Fin n) := orbitIdxJ Λ.recip L_n
  set N_J : Set (Cn J.card) :=
    {u : Cn J.card | embedSubspace J u ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n}
  let Lhat : VField J.card := fun u =>
    restrictSubspace J (L_n (orbitGraphF Λ.recip L_n (embedSubspace J u)))
  have hIdx := indexJ B Λ hT L_n hLn hm
  dsimp only at hIdx
  rcases hIdx with ⟨_, _, _, hJ_card, hJ_ins, _, _⟩
  have hGE := graphEquations B Λ hT L_n hLn hm
  dsimp only at hGE
  have hJpos : 0 < J.card :=
    Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
  have hJ_two : 2 ≤ J.card := by
    change 2 ≤ (orbitIdxJ Λ.recip L_n).card
    omega
  let emb : Fin J.card ↪o Fin n := J.orderEmbOfFin rfl
  let lastFin : Fin J.card := ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩
  have hemb_last : emb lastFin = ⟨n - 1, hT.hv⟩ := by
    have hmem : (⟨n - 1, hT.hv⟩ : Fin n) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact mem_orbitIdxJ_last B.hn Λ.recip L_n
    rcases hmem with ⟨r₀, hr₀⟩
    have hmax : ∀ k ∈ J, k ≤ (⟨n - 1, hT.hv⟩ : Fin n) := by
      intro k hk
      change k.val ≤ n - 1
      have hk_ins : k ∈ insert (⟨n - 1, hT.hv⟩ : Fin n) (orbitIdxJPrime Λ.recip L_n) := by
        simpa only [J] using hJ_ins ▸ hk
      rcases Finset.mem_insert.mp hk_ins with rfl | hk'
      · exact le_rfl
      · exact Nat.le_of_lt (mem_orbitIdxJPrime_iff.mp hk').2
    have hr_le : ∀ r : Fin J.card, r ≤ r₀ := by
      intro r
      rw [← emb.le_iff_le, hr₀]
      exact hmax (emb r) (Finset.orderEmbOfFin_mem J rfl r)
    have hr₀_eq : r₀ = lastFin := Fin.ext (by
      have h1 : lastFin.val ≤ r₀.val := hr_le lastFin
      have h2 : r₀.val < J.card := r₀.isLt
      have h3 : lastFin.val = J.card - 1 := rfl
      omega)
    rw [← hr₀, hr₀_eq]
  -- Step 1: Generic defining equations `sSub` for `N_J` give `dim_ℂ T^{1,0}_u N_J = 1`.
  have step1 : ∀ u ∈ N_J, Module.finrank ℂ (crTangent N_J u) = 1 := by
    let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
      orbitDefS B.toBoundaryData Λ.recip L_n
        (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
    let tSub : Fin (J.card + 1) → Cn J.card → ℝ := fun k u =>
      if hk : k.val < J.card - 1 then
        (u ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.sub_le J.card 1)⟩).im
      else if k.val = J.card - 1 then
        (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).re
      else
        (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).im
    let G : DF78.GraphData J.card :=
      { two_le := hJ_two
        s := sSub
        t := tSub
        s_poly := fun a => let ⟨S, _, hS, _⟩ := hGE.1 a; ⟨S, hS⟩
        t_poly := fun k => by
          by_cases hk1 : k.val < J.card - 1
          · convert DF78.isRealPoly_im (N := J.card)
              ⟨k.val, Nat.lt_of_lt_of_le hk1 (Nat.sub_le J.card 1)⟩ using 1
            funext u; simp [tSub, hk1]
          · by_cases hk2 : k.val = J.card - 1
            · convert DF78.isRealPoly_re (N := J.card)
                ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩ using 1
              funext u; simp [tSub, hk2]
            · convert DF78.isRealPoly_im (N := J.card)
                ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩ using 1
              funext u; simp [tSub, hk1, hk2]
        g1 := hGE.2.1.1
        g2 := fun u => (hGE.2.1.2 u).2.2
        s_zero := hGE.2.2.2.2.1
        t_zero := hGE.2.2.2.2.2 }
    have hNJ_eq : N_J = G.M := by
      ext u
      change (embedSubspace J u ∈ coordSubspace J ∧
          ∀ j ∈ orbitIdxJPrime Λ.recip L_n,
            orbitDefS B.toBoundaryData Λ.recip L_n j (embedSubspace J u) = 0) ↔
        ∀ a : Fin (J.card - 1), sSub a u = 0
      rw [and_iff_right (embedSubspace_mem_coordSubspace J u)]
      constructor
      · intro hu a
        have hlt : a.castLE (Nat.sub_le J.card 1) < lastFin := a.isLt
        have hemb_lt : emb (a.castLE (Nat.sub_le J.card 1)) < ⟨n - 1, hT.hv⟩ :=
          hemb_last ▸ emb.strictMono hlt
        exact hu _ (mem_orbitIdxJPrime_iff.mpr ⟨Finset.orderEmbOfFin_mem J rfl _, hemb_lt⟩)
      · intro hu j hj
        obtain ⟨hjJ, hjlt⟩ := mem_orbitIdxJPrime_iff.mp hj
        have hmem : j ∈ Set.range emb := by
          rwa [Finset.range_orderEmbOfFin]
        rcases hmem with ⟨r, rfl⟩
        have hr_ne : r ≠ lastFin := by
          intro hr
          rw [hr, hemb_last] at hjlt
          exact Nat.lt_irrefl _ hjlt
        have hr_lt : r.val < J.card - 1 := by
          have := r.isLt
          have : r.val ≠ J.card - 1 := fun hv => hr_ne (Fin.ext hv)
          omega
        exact hu ⟨r.val, hr_lt⟩
    intro u hu
    have huM : u ∈ G.M := hNJ_eq ▸ hu
    have hcr_ker : crTangent N_J u =
        (⨅ a : Fin (J.card - 1),
          LinearMap.ker (Catlin.Cited.dAtCLM (cplx (G.s a)) u).toLinearMap :
            Submodule ℂ (Cn J.card)) := by
      ext ξ
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        Catlin.Cited.dAtCLM_apply]
      change (ξ ∈ realTangent N_J u ∧ Complex.I • ξ ∈ realTangent N_J u) ↔ _
      rw [hNJ_eq, G.mem_realTangent_M_iff huM ξ, G.mem_realTangent_M_iff huM (Complex.I • ξ),
        Catlin.Cited.mem_crKer_iff_dAt_eq_zero]
    have hrn := (Catlin.Cited.finrank_dAtCLM_ker_add (G.linearIndependent_dAt_s u)).2
    rw [← hcr_ker, Fintype.card_fin] at hrn
    omega
  -- Step 2: `Lhat u ∈ crTangent N_J u` and `Lhat u ≠ 0`, so `crTangent N_J u = span ℂ {Lhat u}`.
  have step2 :
      (∀ u ∈ N_J, orbitGraphF Λ.recip L_n (embedSubspace J u) ∈ orbitM Λ.recip L_n) ∧
      (∀ u ∈ N_J,
        L_n (orbitGraphF Λ.recip L_n (embedSubspace J u)) ∈
          crTangent (orbitM Λ.recip L_n) (orbitGraphF Λ.recip L_n (embedSubspace J u))) ∧
      (∀ u ∈ N_J, restrictSubspace J (orbitGraphF Λ.recip L_n (embedSubspace J u)) = u) ∧
      (∀ u ∈ N_J, crTangent N_J u = Submodule.span ℂ {Lhat u}) := by
    have hzM : ∀ u ∈ N_J, orbitGraphF Λ.recip L_n (embedSubspace J u) ∈ orbitM Λ.recip L_n := by
      intro u hu
      rw [hGE.2.2.1.1]
      exact ⟨embedSubspace J u, hu, rfl⟩
    have hLn_cr : ∀ u ∈ N_J,
        L_n (orbitGraphF Λ.recip L_n (embedSubspace J u)) ∈
          crTangent (orbitM Λ.recip L_n) (orbitGraphF Λ.recip L_n (embedSubspace J u)) :=
      fun u hu => L_n_mem_crTangent_orbitM hLn.toIsCodimOneField (hzM u hu)
    have hproj_u : ∀ u ∈ N_J,
        restrictSubspace J (orbitGraphF Λ.recip L_n (embedSubspace J u)) = u := by
      intro u _
      apply Cn.ext
      intro r
      rw [restrictSubspace_apply, orbitGraphF_of_mem (Finset.orderEmbOfFin_mem J rfl r),
        embedSubspace_apply_orderEmb]
    have hpush_tan : ∀ {u : Cn J.card} (hu : u ∈ N_J) {ξ : Cn n},
        ξ ∈ realTangent (orbitM Λ.recip L_n) (orbitGraphF Λ.recip L_n (embedSubspace J u)) →
        restrictSubspace J ξ ∈ realTangent N_J u := by
      intro u hu ξ hξ φ ⟨W, hW, huW, hφ, hvan⟩
      let π : Cn n →L[ℝ] Cn J.card := (restrictSubspace J).restrictScalars ℝ
      have hπz : π (orbitGraphF Λ.recip L_n (embedSubspace J u)) = u := hproj_u u hu
      let W' : Set (Cn n) := π ⁻¹' W
      have hW' : IsOpen W' := hW.preimage π.continuous
      have hzW' : orbitGraphF Λ.recip L_n (embedSubspace J u) ∈ W' := by
        change π (orbitGraphF Λ.recip L_n (embedSubspace J u)) ∈ W
        rw [hπz]
        exact huW
      have hψ_smooth : ContDiffOn ℝ ∞ (φ ∘ π) W' :=
        hφ.comp π.contDiff.contDiffOn (Set.mapsTo_preimage π W)
      have hψ_van : ∀ y ∈ orbitM Λ.recip L_n ∩ W', (φ ∘ π) y = 0 := by
        rintro y ⟨hyM, hyW'⟩
        have hyN : projSubspace J y ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n :=
          (show y ∈ {w : Cn n | projSubspace J w ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
            ∀ j ∉ J, w j = orbitGraphF Λ.recip L_n w j} from hGE.2.2.1.2 ▸ hyM).1
        have hπy_NJ : π y ∈ N_J := by
          change embedSubspace J (restrictSubspace J y) ∈
            orbitSubmanifoldN B.toBoundaryData Λ.recip L_n
          rwa [embedSubspace_restrictSubspace]
        exact hvan (π y) ⟨hπy_NJ, hyW'⟩
      have h0 : fderiv ℝ (φ ∘ π) (orbitGraphF Λ.recip L_n (embedSubspace J u)) ξ = 0 :=
        hξ (φ ∘ π) ⟨W', hW', hzW', hψ_smooth, hψ_van⟩
      have hφ_diff : DifferentiableAt ℝ φ (π (orbitGraphF Λ.recip L_n (embedSubspace J u))) := by
        rw [hπz]
        exact (hφ.contDiffAt (hW.mem_nhds huW)).differentiableAt (by simp)
      have hcomp := (hφ_diff.hasFDerivAt.comp
        (orbitGraphF Λ.recip L_n (embedSubspace J u)) π.hasFDerivAt).fderiv
      rw [hπz] at hcomp
      rw [hcomp, ContinuousLinearMap.comp_apply] at h0
      exact h0
    have hspan : ∀ u ∈ N_J, crTangent N_J u = Submodule.span ℂ {Lhat u} := by
      intro u hu
      have hcr := hLn_cr u hu
      have hLhat_mem : Lhat u ∈ crTangent N_J u := by
        refine ⟨hpush_tan hu hcr.1, ?_⟩
        change Complex.I • restrictSubspace J (L_n (orbitGraphF Λ.recip L_n (embedSubspace J u))) ∈
          realTangent N_J u
        rw [← map_smul]
        exact hpush_tan hu hcr.2
      have hLhat_ne : Lhat u ≠ 0 := by
        intro h0
        have h1 : Lhat u lastFin = 0 := by rw [h0]; rfl
        have h2 : Lhat u lastFin = 1 := by
          change restrictSubspace J (L_n (orbitGraphF Λ.recip L_n (embedSubspace J u))) lastFin = 1
          rw [restrictSubspace_apply, hemb_last]
          exact hLn.toIsCodimOneField.coeff_last_eq_one _
        rw [h2] at h1
        exact one_ne_zero h1
      have hle : Submodule.span ℂ {Lhat u} ≤ crTangent N_J u :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hLhat_mem)
      have hfin : Module.finrank ℂ (Submodule.span ℂ {Lhat u}) =
          Module.finrank ℂ (crTangent N_J u) := by
        rw [finrank_span_singleton hLhat_ne, step1 u hu]
      exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
    exact ⟨hzM, hLn_cr, hproj_u, hspan⟩
  -- Step 3: Chain rule on `M = f(N)` gives `Lhat.applyBar (Poly.toFn P) u = 0` on `N_J`.
  have step3 :
      ∀ j : Fin n, ∀ P : Poly (Fin J.card),
        (∀ u : Cn J.card, Poly.toFn P u = orbitGraphF Λ.recip L_n (embedSubspace J u) j) →
        (∀ u ∈ N_J, Lhat.applyBar (Poly.toFn P) u = 0) ∧
        (∀ E : VField J.card, (∀ u ∈ N_J, E u ∈ crTangent N_J u) →
          ∀ u ∈ N_J, E.applyBar (Poly.toFn P) u = 0) := by
    intro j P hP
    have hLhat_bar : ∀ u ∈ N_J, Lhat.applyBar (Poly.toFn P) u = 0 := by
      intro u hu
      let z : Cn n := orbitGraphF Λ.recip L_n (embedSubspace J u)
      have hz : z ∈ orbitM Λ.recip L_n := step2.1 u hu
      have hcr : L_n z ∈ crTangent (orbitM Λ.recip L_n) z := step2.2.1 u hu
      have hπz : restrictSubspace J z = u := step2.2.2.1 u hu
      let ψ : Cn n → ℂ := Poly.toFn P ∘ restrictSubspace J
      let coord : Cn n → ℂ := fun y => y j
      have hagree : ∀ y ∈ orbitM Λ.recip L_n, ψ y = coord y := by
        intro y hy
        change Poly.toFn P (restrictSubspace J y) = y j
        rw [hP (restrictSubspace J y), embedSubspace_restrictSubspace]
        change orbitGraphF Λ.recip L_n (projSubspace (orbitIdxJ Λ.recip L_n) y) j = y j
        rw [orbitGraphF_projSubspace]
        change (if j ∈ J then y j else orbitGraphF Λ.recip L_n y j) = y j
        by_cases hj : j ∈ J
        · simp [hj]
        · have hy' :=
            (show y ∈ {w : Cn n | projSubspace J w ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
              ∀ k ∉ J, w k = orbitGraphF Λ.recip L_n w k} from hGE.2.2.1.2 ▸ hy).2 j hj
          simp [hj, ← hy']
      have hP_diff : DifferentiableAt ℝ (Poly.toFn P) u :=
        (IsCodimOneField.contDiff_polyToFn P).contDiffAt.differentiableAt (by simp)
      have hP_z : DifferentiableAt ℝ (Poly.toFn P) (restrictSubspace J z) := by
        rwa [hπz]
      have hψ_diff : DifferentiableAt ℝ ψ z :=
        hP_z.comp z ((restrictSubspace J).restrictScalars ℝ).differentiableAt
      have hcoord_hol : DifferentiableAt ℂ coord z :=
        (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).differentiableAt
      have hcoord_diff : DifferentiableAt ℝ coord z :=
        (hcoord_hol.hasFDerivAt.restrictScalars ℝ).differentiableAt
      have hcongr := Catlin.Cited.tangentDerivative_cvfield_congr_nhdsWithin
        (isEmbeddedSubmanifold_orbitM Λ.recip L_n) hz
        (Z := CVField.ofBar L_n)
        (by simpa using hcr.1) (by simpa using hcr.2)
        hψ_diff hcoord_diff
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun y hy => hagree y hy))
      simp only [CVField.apply_ofBar] at hcongr
      have hcoord_zero : L_n.applyBar coord z = 0 := by
        rw [VField.applyBar_def]
        exact Finset.sum_eq_zero fun k _ => by
          rw [dzbar_of_differentiableAt_complex hcoord_hol k, mul_zero]
      have hchain : L_n.applyBar ψ z = Lhat.applyBar (Poly.toFn P) u := by
        rw [VField.applyBar_eq_dzbarDir, VField.applyBar_eq_dzbarDir]
        change dzbarDir (L_n z) (Poly.toFn P ∘ restrictSubspace J) z =
          dzbarDir (Lhat u) (Poly.toFn P) u
        rw [dzbarDir_comp_holomorphic hP_z (restrictSubspace J).differentiableAt (L_n z)]
        rw [(restrictSubspace J).fderiv]
        simp only [hπz]
        rfl
      rw [← hchain, hcongr, hcoord_zero]
    refine ⟨hLhat_bar, fun E hE u hu => ?_⟩
    have hmem : E u ∈ Submodule.span ℂ {Lhat u} := by
      rw [← step2.2.2.2 u hu]
      exact hE u hu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [VField.applyBar_def, ← hc]
    have hsum : (∑ k : Fin J.card, conj ((c • Lhat u) k) * dzbar k (Poly.toFn P) u) =
        conj c * Lhat.applyBar (Poly.toFn P) u := by
      rw [VField.applyBar_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
      ring
    rw [hsum, hLhat_bar u hu, mul_zero]
  exact ⟨step2.2.2.2, step3⟩

end Catlin.C84.W3
