import Catlin.C87.W6d.Thm37Setting
import Catlin.C87.W6a.Prop31
import Catlin.C87.W6a.GoodSetGeneric
import Catlin.C87.W6a.AdmissibleExist
import Catlin.C87.W6a.Reparam
import Catlin.C87.W6a.OrdProps
import Catlin.C87.W6a.Invariance
import Catlin.Cited.AnalyticGerms
import Catlin.Cited.AnalyticZeroSets
import Catlin.Cited.Grassmannian
import Catlin.Cited.ProjectiveGeneric
import Catlin.Cited.TangentCone

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87.W6

section Helpers

open scoped ContDiff Topology

/-! ### 1. Grassmannian homeomorphisms and open embedding of `planeChart` -/

private noncomputable def grHomeomorphCast {m₁ m₂ n : ℕ} (h : m₁ = m₂) :
    Gr m₁ n ≃ₜ Gr m₂ n where
  toFun := Gr.cast h
  invFun := Gr.cast h.symm
  left_inv S := by ext; rfl
  right_inv S := by ext; rfl
  continuous_toFun :=
    (Standard.Calculus.Grassmannian.continuous_gr_iff).mpr
      Standard.Calculus.Grassmannian.continuous_toProj
  continuous_invFun :=
    (Standard.Calculus.Grassmannian.continuous_gr_iff).mpr
      Standard.Calculus.Grassmannian.continuous_toProj

private theorem grMap_eq_mapCLE {m n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (S : Gr m n) :
    Standard.Calculus.Grassmannian.grMap A S = S.mapCLE A := by
  ext z
  rfl

private theorem continuous_grMap_local {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    Continuous (Standard.Calculus.Grassmannian.grMap Λ : Gr m n → Gr m n) := by
  rw [continuous_iff_continuousAt]
  intro S₀
  obtain ⟨B, hB_inj, hB_range⟩ := Standard.Calculus.Grassmannian.exists_frame S₀
  let F : Gr m n → (Cn m →L[ℂ] Cn n) := fun S => S.toProj ∘L B
  have hF_cont : Continuous F :=
    Standard.Calculus.Grassmannian.continuous_toProj.clm_comp continuous_const
  let V : Set (Gr m n) := {S | Function.Injective (F S)}
  have hVo : IsOpen V :=
    (Standard.Calculus.Grassmannian.isOpen_setOf_injective_clm
      (E := Cn m) (F := Cn n)).preimage hF_cont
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
      (Standard.Calculus.Grassmannian.grMap Λ S).subspace = LinearMap.range (G S).toLinearMap := by
    intro S hS
    have hF_range : LinearMap.range (F S).toLinearMap = S.subspace := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨u, rfl⟩
        exact Submodule.starProjection_apply_mem S.subspace (B u)
      · rw [LinearMap.finrank_range_of_inj hS, S.finrank_eq]
        simp [Cn]
    rw [Standard.Calculus.Grassmannian.grMap_subspace, ← hF_range]
    ext w
    simp only [G, Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨F S u, ⟨u, rfl⟩, rfl⟩
  have hon : ContinuousOn (Standard.Calculus.Grassmannian.grMap Λ) V :=
    Standard.Calculus.Grassmannian.continuousOn_gr_of_range
      hG_cont.continuousOn hG_inj hG_range
  exact hon.continuousAt (hVo.mem_nhds hS₀V)

private noncomputable def grHomeomorphCLE {m n : ℕ} (A : Cn n ≃L[ℂ] Cn n) :
    Gr m n ≃ₜ Gr m n where
  toFun S := S.mapCLE A
  invFun S := S.mapCLE A.symm
  left_inv := Gr.mapCLE_symm_mapCLE A
  right_inv := Gr.mapCLE_mapCLE_symm A
  continuous_toFun := by
    have h := continuous_grMap_local (m := m) A
    refine h.congr fun S => grMap_eq_mapCLE A S
  continuous_invFun := by
    have h := continuous_grMap_local (m := m) A.symm
    refine h.congr fun S => grMap_eq_mapCLE A.symm S

private lemma coordSubspaceQ_finrank_local {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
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

private lemma planeChart_open_dense_props {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Continuous (planeChart (n := n) hm1) ∧
    IsOpenMap (planeChart (n := n) hm1) ∧
    Dense (Set.range (planeChart (n := n) hm1)) := by
  let k : ℕ := n + 1 - m
  have hk_le : k ≤ n := by omega
  let Q : Gr (n - k) n := ⟨coordSubspaceQ n m, coordSubspaceQ_finrank_local hm1 hmn⟩
  let P : Submodule ℂ (Cn n) := coordKernelLq n (m - 1)
  have hPQ : IsCompl P Q.subspace := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro z ⟨hzP, hzQ⟩
      rw [SetLike.mem_coe, mem_coordKernelLq_iff] at hzP
      apply Cn.ext
      intro i
      by_cases hi : i.val < m - 1
      · exact hzP i hi
      · exact hzQ i (by omega)
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      let zP : Cn n := Cn.mk fun i : Fin n => if i.val < m - 1 then 0 else z i
      let zQ : Cn n := Cn.mk fun i : Fin n => if m - 1 ≤ i.val then 0 else z i
      have hzP_mem : zP ∈ P := by
        rw [mem_coordKernelLq_iff]
        intro i hi
        simp [zP, hi]
      have hzQ_mem : zQ ∈ Q.subspace := by
        intro i hi
        simp [zQ, hi]
      have hsum : zP + zQ = z := by
        apply Cn.ext
        intro i
        change zP i + zQ i = z i
        by_cases hi : i.val < m - 1
        · simp [zP, zQ, hi]; intro h; omega
        · simp [zP, zQ, hi]; intro h; omega
      rw [← hsum]
      exact Submodule.add_mem_sup hzP_mem hzQ_mem
  let toLin : Cn (Nq n m) →ₗ[ℂ] (P →L[ℂ] Q.subspace) :=
    { toFun := fun a =>
        LinearMap.toContinuousLinearMap
          { toFun := fun p =>
              ⟨Cn.mk fun i : Fin n =>
                if hi : i.val < m - 1 then
                  ∑ j : Fin k, planeCoeff a ⟨i.val, hi⟩ j * (p : Cn n) ⟨m - 1 + j.val, by omega⟩
                else 0,
              fun i hi => by
                have hnot : ¬ i.val < m - 1 := by omega
                simp [hnot]⟩
            map_add' := fun p₁ p₂ => by
              apply Subtype.ext
              apply Cn.ext
              intro i
              simp only [Submodule.coe_add, PiLp.add_apply]
              split_ifs with hi
              · rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
              · simp
            map_smul' := fun c p => by
              apply Subtype.ext
              apply Cn.ext
              intro i
              simp only [Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul,
                RingHom.id_apply]
              split_ifs with hi
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
              · simp }
      map_add' := fun a₁ a₂ => by
        refine ContinuousLinearMap.ext fun p => Subtype.ext <| Cn.ext fun i => ?_
        simp only [FunLike.coe_add, Pi.add_apply, Submodule.coe_add, PiLp.add_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Cn.mk_apply]
        split_ifs with hi
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [planeCoeff, PiLp.add_apply]
          ring
        · simp
      map_smul' := fun c a => by
        refine ContinuousLinearMap.ext fun p => Subtype.ext <| Cn.ext fun i => ?_
        simp only [FunLike.coe_smul, Pi.smul_apply, Submodule.coe_smul,
          PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Cn.mk_apply]
        split_ifs with hi
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [planeCoeff, PiLp.smul_apply, smul_eq_mul]
          ring
        · simp }
  let basisVec (j : Fin k) : P :=
    ⟨Cn.e ⟨m - 1 + j.val, by omega⟩, by
      rw [mem_coordKernelLq_iff]
      intro r hr
      have hne : r ≠ ⟨m - 1 + j.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      simp [Cn.e, hne]⟩
  let invFun : (P →L[ℂ] Q.subspace) → Cn (Nq n m) := fun T =>
    planeParamOfMatrix (Matrix.of fun i j => (T (basisVec j) : Cn n) ⟨i.val, by omega⟩)
  have hleft : ∀ a, invFun (toLin a) = a := by
    intro a
    have hcoeff : ∀ (i : Fin (m - 1)) (j : Fin k),
        planeCoeff (invFun (toLin a)) i j = planeCoeff a i j := by
      intro i j
      dsimp [invFun]
      rw [planeCoeff_planeParamOfMatrix]
      simp only [Matrix.of_apply]
      have hi_lt : i.val < m - 1 := i.isLt
      change (if hi : i.val < m - 1 then
        ∑ j' : Fin k, planeCoeff a ⟨i.val, hi⟩ j' *
          (basisVec j : Cn n) ⟨m - 1 + j'.val, by omega⟩ else 0) = planeCoeff a i j
      rw [dite_eq_left hi_lt]
      rw [Finset.sum_eq_single j]
      · have hid : (⟨i.val, hi_lt⟩ : Fin (m - 1)) = i := Fin.ext rfl
        have h1 : (basisVec j : Cn n) ⟨m - 1 + j.val, by omega⟩ = 1 := by
          simp [basisVec, Cn.e]
        rw [hid, h1, mul_one]
      · intro j' _ hj'
        have hne : (⟨m - 1 + j'.val, by omega⟩ : Fin n) ≠ ⟨m - 1 + j.val, by omega⟩ := fun h => by
          apply hj'
          exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        have h0 : (basisVec j : Cn n) ⟨m - 1 + j'.val, by omega⟩ = 0 := by
          simp [basisVec, Cn.e, hne]
        rw [h0, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    apply Cn.ext
    intro idx
    have h1 := hcoeff (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    rw [planeCoeff, planeCoeff, Equiv.apply_symm_apply] at h1
    exact h1
  have hright : ∀ T, toLin (invFun T) = T := by
    intro T
    refine ContinuousLinearMap.ext fun p => Subtype.ext <| Cn.ext fun i => ?_
    have hp_decomp : p = ∑ j : Fin k, (p : Cn n) ⟨m - 1 + j.val, by omega⟩ • basisVec j := by
      apply Subtype.ext
      apply Cn.ext
      intro r
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      change (p : Cn n) r = (EuclideanSpace.proj (𝕜 := ℂ) r)
        (∑ j : Fin k, (p : Cn n) ⟨m - 1 + j.val, by omega⟩ • (basisVec j : Cn n))
      rw [map_sum]
      by_cases hr : r.val < m - 1
      · have hp0 : (p : Cn n) r = 0 := (mem_coordKernelLq_iff _).mp p.2 r hr
        rw [hp0]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : r ≠ ⟨m - 1 + j.val, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [basisVec, Cn.e, hne]
      · let j₀ : Fin k := ⟨r.val - (m - 1), by omega⟩
        symm
        rw [Finset.sum_eq_single j₀]
        · have hj₀ : (⟨m - 1 + j₀.val, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [j₀]; omega)
          simp [basisVec, Cn.e, hj₀]
        · intro j _ hjj₀
          have hne : r ≠ ⟨m - 1 + j.val, by omega⟩ := fun h => by
            apply hjj₀
            exact Fin.ext (by have := congrArg Fin.val h; dsimp [j₀] at *; omega)
          simp [basisVec, Cn.e, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
    have hTp : (T p : Cn n) i =
        ∑ j : Fin k, (p : Cn n) ⟨m - 1 + j.val, by omega⟩ * (T (basisVec j) : Cn n) i := by
      conv_lhs => rw [hp_decomp, map_sum]
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
      change (EuclideanSpace.proj (𝕜 := ℂ) i)
        (∑ j : Fin k, (p : Cn n) ⟨m - 1 + j.val, by omega⟩ • (T (basisVec j) : Cn n)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [smul_eq_mul]
    change (if hi : i.val < m - 1 then
      ∑ j : Fin k, planeCoeff (invFun T) ⟨i.val, hi⟩ j * (p : Cn n) ⟨m - 1 + j.val, by omega⟩
      else 0) = (T p : Cn n) i
    split_ifs with hi
    · rw [hTp]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [invFun]
      rw [planeCoeff_planeParamOfMatrix]
      simp only [Matrix.of_apply]
      rw [mul_comm]
    · exact ((T p).2 i (by omega)).symm
  let e_equiv : Cn (Nq n m) ≃ₗ[ℂ] (P →L[ℂ] Q.subspace) :=
    { toLinearMap := toLin
      invFun := invFun
      left_inv := hleft
      right_inv := hright }
  let e_cont : Cn (Nq n m) ≃L[ℂ] (P →L[ℂ] Q.subspace) :=
    { toLinearEquiv := e_equiv
      continuous_toFun := LinearMap.continuous_of_finiteDimensional toLin
      continuous_invFun := LinearMap.continuous_of_finiteDimensional e_equiv.symm.toLinearMap }
  have hcomp : planeChart (n := n) hm1 =
      Standard.Calculus.Grassmannian.graphChart hk_le Q P hPQ ∘ e_cont := by
    funext a
    ext z
    rw [coe_planeChart_of_le hm1 hmn, mem_planeSubspace_iff hm1 hmn]
    change (∀ i : Fin (m - 1), z ⟨i.val, by omega⟩ =
        ∑ j : Fin k, planeCoeff a i j * z ⟨m - 1 + j.val, by omega⟩) ↔
      z ∈ (Standard.Calculus.Grassmannian.graphChart hk_le Q P hPQ (e_cont a)).subspace
    rw [Standard.Calculus.Grassmannian.mem_graphChart_iff]
    constructor
    · intro hz
      let p : P := ⟨Cn.mk fun r : Fin n => if r.val < m - 1 then 0 else z r, by
        rw [mem_coordKernelLq_iff]
        intro r hr
        simp [hr]⟩
      refine ⟨p, ?_⟩
      apply Cn.ext
      intro r
      change z r = (p : Cn n) r + ((e_cont a p : Q.subspace) : Cn n) r
      by_cases hr : r.val < m - 1
      · have hp0 : (p : Cn n) r = 0 := by simp [p, hr]
        have heq : ((e_cont a p : Q.subspace) : Cn n) r =
            ∑ j : Fin k, planeCoeff a ⟨r.val, hr⟩ j * (p : Cn n) ⟨m - 1 + j.val, by omega⟩ := by
          change (if h : r.val < m - 1 then _ else 0) = _
          rw [dite_eq_left hr]
        have htail : ∀ j : Fin k, (p : Cn n) ⟨m - 1 + j.val, by omega⟩ =
            z ⟨m - 1 + j.val, by omega⟩ := fun j => by
          have hnot : ¬ (m - 1 + j.val < m - 1) := by omega
          simp [p, hnot]
        rw [hp0, zero_add, heq]
        simp_rw [htail]
        exact hz ⟨r.val, hr⟩
      · have he0 : ((e_cont a p : Q.subspace) : Cn n) r = 0 := by
          change (if h : r.val < m - 1 then _ else 0) = 0
          rw [dite_eq_right fun hlt => absurd hlt hr]
        have hp_r : (p : Cn n) r = z r := by simp [p, hr]
        rw [he0, add_zero, hp_r]
    · rintro ⟨p, rfl⟩ i
      have hi : i.val < m - 1 := i.isLt
      have hp0 : (p : Cn n) ⟨i.val, by omega⟩ = 0 :=
        (mem_coordKernelLq_iff _).mp p.2 ⟨i.val, by omega⟩ hi
      have he_i : ((e_cont a p : Q.subspace) : Cn n) ⟨i.val, by omega⟩ =
          ∑ j : Fin k, planeCoeff a i j * (p : Cn n) ⟨m - 1 + j.val, by omega⟩ := by
        change (if h : i.val < m - 1 then _ else 0) = _
        rw [dite_eq_left hi]
      have htail : ∀ j : Fin k,
          ((p : Cn n) + ((e_cont a p : Q.subspace) : Cn n)) ⟨m - 1 + j.val, by omega⟩ =
            (p : Cn n) ⟨m - 1 + j.val, by omega⟩ := fun j => by
        have hnot : ¬ (m - 1 + j.val < m - 1) := by omega
        have hej : ((e_cont a p : Q.subspace) : Cn n) ⟨m - 1 + j.val, by omega⟩ = 0 := by
          change (if h : m - 1 + j.val < m - 1 then _ else 0) = 0
          rw [dite_eq_right fun hlt => absurd hlt hnot]
        change (p : Cn n) _ + ((e_cont a p : Q.subspace) : Cn n) _ = _
        rw [hej, add_zero]
      change (p : Cn n) ⟨i.val, by omega⟩ +
          ((e_cont a p : Q.subspace) : Cn n) ⟨i.val, by omega⟩ = _
      rw [hp0, zero_add, he_i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htail j]
  have hG := Cited.grassmannian.2.1 hk_le Q P hPQ
  have hEmb : Topology.IsOpenEmbedding (planeChart (n := n) hm1) := by
    rw [hcomp]
    exact hG.2.2.2.1.comp e_cont.toHomeomorph.isOpenEmbedding
  refine ⟨hEmb.continuous, hEmb.isOpenMap, ?_⟩
  rw [hcomp, Set.range_comp, e_cont.surjective.range_eq, Set.image_univ, hG.2.2.2.2.1]
  exact hG.2.1

/-! ### 2. Zariski-closed Grassmannian bridge (for condition (ii) of `E_k`) -/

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

/-! ### 3. Linear-equivalence invariance of `sliceContact` with `Gr.mapCLE` -/

private lemma ord_comp_cle_local {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {γ : ℂ → Cn n}
    (hγ_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U)
    (hγ0 : γ 0 = 0) :
    ord (A ∘ γ) = ord γ := by
  have hle : ∀ (B : Cn n ≃L[ℂ] Cn n) {η : ℂ → Cn n},
      (∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ η U) →
      η 0 = 0 → ord η ≤ ord (B ∘ η) := by
    intro B η hη_diff hη0
    rw [ord_cn_eq]
    refine le_iInf fun i => ?_
    let FL : Cn n →L[ℂ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) i).comp (B : Cn n →L[ℂ] Cn n)
    let F : Cn n → ℂ := fun z => FL z
    have hF_sm : ∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧ ContDiffOn ℝ ∞ F V :=
      ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
        (FL.contDiff (n := ∞)).restrict_scalars ℝ |>.contDiffOn⟩
    have hF0 : F 0 = 0 := by simp [F]
    exact (ordProps.2.2.2.2.2 hη_diff hη0).1 hF_sm hF0
  refine le_antisymm ?_ (hle A hγ_diff hγ0)
  obtain ⟨U, hU, h0U, hdiff⟩ := hγ_diff
  have hcomp_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ (A ∘ γ) U :=
    ⟨U, hU, h0U, A.differentiable.comp_differentiableOn hdiff⟩
  have hcomp0 : (A ∘ γ) 0 = 0 := by simp [hγ0]
  have h1 := hle A.symm hcomp_diff hcomp0
  have heq : A.symm ∘ (A ∘ γ) = γ := by
    ext t i; simp
  rwa [heq] at h1

private lemma isBranchParam_comp_cle_local {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) {C : SetGerm0 n}
    {γ : ℂ → Cn n} (hγ : IsBranchParam C γ) :
    IsBranchParam (C.mapCLE A) (A ∘ γ) := by
  obtain ⟨δ, hδ, hdiff, h0, hnc, himg⟩ := hγ
  refine ⟨δ, hδ, A.differentiable.comp_differentiableOn hdiff, by simp [h0], ?_, ?_⟩
  · intro h0'
    apply hnc
    refine h0'.mono fun t ht => ?_
    have := congrArg A.symm (ht : A (γ t) = 0)
    simpa using this
  · have himg_eq : (A ∘ γ) '' disc δ = A '' (γ '' disc δ) := by
      ext w; simp [Set.mem_image]
    rw [himg_eq]
    exact SetGerm.mapCLE_mono A himg

private lemma branchContactRatio_comp_cle_local {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    {C : SetGerm0 n} {γ : ℂ → Cn n} (hγ : IsBranchParam C γ) :
    branchContactRatio (f ∘ A.symm) (A ∘ γ) = branchContactRatio f γ := by
  obtain ⟨δ, hδ, hdiff, h0, _, _⟩ := hγ
  have hcomp_fn : (f ∘ A.symm) ∘ (A ∘ γ) = f ∘ γ := by
    ext t; simp
  have hord : ord (A ∘ γ) = ord γ :=
    ord_comp_cle_local A ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hdiff⟩ h0
  simp only [branchContactRatio, hcomp_fn, hord]

private lemma componentContact_mapCLE_local {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    (C : SetGerm0 n) :
    componentContact (f ∘ A.symm) (C.mapCLE A) = componentContact f C := by
  apply le_antisymm
  · refine iSup₂_le fun γ' hγ' => ?_
    have hγ : IsBranchParam C (A.symm ∘ γ') := by
      have h := isBranchParam_comp_cle_local A.symm hγ'
      rwa [SetGerm.mapCLE_symm_mapCLE] at h
    have hratio := branchContactRatio_comp_cle_local A f hγ
    have hcomp_eq : A ∘ (A.symm ∘ γ') = γ' := by
      ext t i; simp
    rw [hcomp_eq] at hratio
    rw [hratio]
    exact le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsBranchParam C γ) => branchContactRatio f γ)
      (A.symm ∘ γ') hγ
  · refine iSup₂_le fun γ hγ => ?_
    rw [← branchContactRatio_comp_cle_local A f hγ]
    exact le_iSup₂ (f := fun (γ' : ℂ → Cn n) (_ : IsBranchParam (C.mapCLE A) γ') =>
        branchContactRatio (f ∘ A.symm) γ')
      (A ∘ γ) (isBranchParam_comp_cle_local A hγ)

private lemma sliceContact_mapCLE_local {n q : ℕ} (A : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    (V : SetGerm0 n) (S : Gr (n + 1 - q) n) :
    sliceContact (f ∘ A.symm) (V.mapCLE A) (S.mapCLE A) = sliceContact f V S := by
  classical
  by_cases hS : admissiblePlane V S
  · have hS' : admissiblePlane (V.mapCLE A) (S.mapCLE A) :=
      (admissiblePlane_mapCLE_iff A V S).mpr hS
    rw [sliceContact_of_admissible _ hS', sliceContact_of_admissible _ hS]
    have hinf : V.mapCLE A ⊓ SetGerm.ofSet (S.mapCLE A : Set (Cn n)) =
        (V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE A := by
      rw [SetGerm.mapCLE_inf, Gr.coe_mapCLE, SetGerm.mapCLE_ofSet]
    rw [hinf]
    apply le_antisymm
    · refine iSup₂_le fun C' hC' => ?_
      have hC : C'.mapCLE A.symm ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents :=
        (SetGerm.mem_irredComponents_mapCLE_iff A C' _).mp hC'
      have hcc := componentContact_mapCLE_local A f (C'.mapCLE A.symm)
      rw [SetGerm.mapCLE_mapCLE_symm] at hcc
      rw [hcc]
      exact le_iSup₂ (f := fun (C : SetGerm0 n)
          (_ : C ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents) =>
          componentContact f C)
        (C'.mapCLE A.symm) hC
    · refine iSup₂_le fun C hC => ?_
      have hC' : C.mapCLE A ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE A).irredComponents := by
        rw [SetGerm.mem_irredComponents_mapCLE_iff, SetGerm.mapCLE_symm_mapCLE]
        exact hC
      rw [← componentContact_mapCLE_local A f C]
      exact le_iSup₂ (f := fun (C' : SetGerm0 n)
          (_ : C' ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE A).irredComponents) =>
          componentContact (f ∘ A.symm) C')
        (C.mapCLE A) hC'
  · have hS' : ¬ admissiblePlane (V.mapCLE A) (S.mapCLE A) := by
      rwa [admissiblePlane_mapCLE_iff A V S]
    rw [sliceContact_of_not_admissible _ hS', sliceContact_of_not_admissible _ hS]

/-! ### 4. Holomorphic `ord`, holomorphic `chartMin`, and generic value -/

private lemma dzDir_eventuallyEq_local {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) (v : ℂ) :
    dzDir v f =ᶠ[𝓝 x₀] dzDir v g := by
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V, hVU, hVo, hx₀V⟩ := mem_nhds_iff.mp hU_nhds
  refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx => ?_
  have hx_eq : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (hVo.mem_nhds hx) fun y hy => hU_eq y (hVU hy)
  simp only [dzDir, hx_eq.fderiv_eq]

private lemma iterate_dzDir_eq_iteratedDeriv_on {U : Set ℂ} (hU : IsOpen U) :
    ∀ (u : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f U →
      Set.EqOn ((dzDir (1 : ℂ))^[u] f) (iteratedDeriv u f) U ∧
      DifferentiableOn ℂ (iteratedDeriv u f) U
  | 0, f, hf => ⟨fun _ _ => rfl, hf⟩
  | u + 1, f, hf => by
    obtain ⟨heq, hdu⟩ := iterate_dzDir_eq_iteratedDeriv_on hU u hf
    have hdu' : DifferentiableOn ℂ (deriv (iteratedDeriv u f)) U :=
      (hdu.analyticOnNhd hU).deriv.differentiableOn
    have hsucc : iteratedDeriv (u + 1) f = deriv (iteratedDeriv u f) :=
      iteratedDeriv_succ
    rw [hsucc]
    refine ⟨fun z hz => ?_, hdu'⟩
    simp only [Function.iterate_succ_apply']
    have hnhd : (dzDir (1 : ℂ))^[u] f =ᶠ[𝓝 z] iteratedDeriv u f :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => heq hw
    rw [(dzDir_eventuallyEq_local hnhd 1).self_of_nhds]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv u f) z := hdu.differentiableAt (hU.mem_nhds hz)
    rw [dzDir_of_differentiableAt_complex hdiff, hdiff.hasDerivAt.hasFDerivAt.fderiv]
    simp

private lemma holo_ord_eq_sInf_dzDir {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) :
    ord f = sInf {k : ℕ∞ | ∃ u : ℕ, (dzDir (1 : ℂ))^[u] f 0 ≠ 0 ∧ k = (u : ℕ∞)} := by
  rw [ord_of_differentiableOn_complex hU h0 hf]
  have heq : ∀ u : ℕ, (dzDir (1 : ℂ))^[u] f 0 = deriv^[u] f 0 := fun u => by
    rw [(iterate_dzDir_eq_iteratedDeriv_on hU u hf).1 h0, iteratedDeriv_eq_iterate]
  simp_rw [heq]

private lemma sliceContact_prop31Chart {n m : ℕ} {V₀ : SetGerm0 n} (C : Prop31Chart n m V₀)
    {f₀ : Cn n → ℂ} (hf₀ : SmoothNear f₀ 0) {a : Cn (Nq n m)} (ha : a ∈ Metric.ball C.a₀ C.σ) :
    sliceContact f₀ V₀ (planeChart C.hm_pos a) =
      ⨆ j : Fin C.P, ((ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) : ℕ∞) : ℝ≥0∞) / (C.e j : ℝ≥0∞) := by
  have hadm := C.admissible_slice a ha
  rw [sliceContact_of_admissible f₀ hadm, C.irredComponents_eq a ha]
  have hcomp_eq : ∀ j : Fin C.P,
      componentContact f₀ (C.branchGerm j a) =
        ((ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) : ℕ∞) : ℝ≥0∞) / (C.e j : ℝ≥0∞) := by
    intro j
    have hj_mem : C.branchGerm j a ∈
        (V₀ ⊓ SetGerm.ofSet (planeChart C.hm_pos a : Set (Cn n))).irredComponents := by
      rw [C.irredComponents_eq a ha]
      exact ⟨j, rfl⟩
    have hj_irred : (C.branchGerm j a).IsIrreducibleAnalyticGerm := hj_mem.1
    have hj_dim : (C.branchGerm j a).dimWithBot = (1 : WithBot ℕ) := hadm.2.2 _ hj_mem
    have hγj := C.isBranchParam_γ ha j
    rw [componentContact_eq_of_const hγj (fun γ hγ =>
      reparam hj_irred hj_dim hγ hγj hf₀)]
    unfold branchContactRatio
    rw [C.ord_γ_eq ha j]
    rfl
  apply le_antisymm
  · refine iSup₂_le fun B hB => ?_
    obtain ⟨j, rfl⟩ := hB
    change componentContact f₀ (C.branchGerm j a) ≤ _
    rw [hcomp_eq j]
    exact le_iSup (fun j' : Fin C.P =>
      ((ord (fun ζ : ℂ => f₀ (C.γ j' (ζ, a))) : ℕ∞) : ℝ≥0∞) / (C.e j' : ℝ≥0∞)) j
  · refine iSup_le fun j => ?_
    rw [← hcomp_eq j]
    exact le_iSup₂ (f := fun (B : SetGerm0 n)
        (_ : B ∈ Set.range fun j' : Fin C.P =>
          SetGerm.ofSet ((fun ζ : ℂ => C.γ j' (ζ, a)) '' disc (C.ϱ j'))) =>
        componentContact f₀ B)
      (C.branchGerm j a) ⟨j, rfl⟩

private lemma holo_chart_min_loc_holo {n m : ℕ} {V₀ : SetGerm0 n} (C : Prop31Chart n m V₀)
    {f₀ : Cn n → ℂ} {U_f : Set (Cn n)} (hU_f : IsOpen U_f) (h0_f : (0 : Cn n) ∈ U_f)
    (hf₀_holo : DifferentiableOn ℂ f₀ U_f)
    (j : Fin C.P) {a : Cn (Nq n m)} (ha : a ∈ Metric.ball C.a₀ C.σ) :
    ∃ r s : ℝ, 0 < r ∧ r ≤ C.ϱ j ∧ 0 < s ∧ Metric.ball a s ⊆ Metric.ball C.a₀ C.σ ∧
      DifferentiableOn ℂ (fun p : ℂ × Cn (Nq n m) => f₀ (C.γ j p)) (disc r ×ˢ Metric.ball a s) := by
  have hprod_open : IsOpen (disc (C.ϱ j) ×ˢ Metric.ball C.a₀ C.σ) :=
    (isOpen_disc (C.ϱ j)).prod Metric.isOpen_ball
  let W : Set (ℂ × Cn (Nq n m)) := (disc (C.ϱ j) ×ˢ Metric.ball C.a₀ C.σ) ∩ (C.γ j ⁻¹' U_f)
  have hW_open : IsOpen W :=
    (C.holo_γ j).continuousOn.isOpen_inter_preimage hprod_open hU_f
  have h0a_W : ((0 : ℂ), a) ∈ W := by
    refine ⟨⟨zero_mem_disc.mpr (C.hϱ j), ha⟩, ?_⟩
    change C.γ j (0, a) ∈ U_f
    rw [C.γ_zero a ha j]
    exact h0_f
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open ((0 : ℂ), a) h0a_W
  let r : ℝ := min δ (C.ϱ j)
  have hr_pos : 0 < r := lt_min hδ_pos (C.hϱ j)
  have hr_le : r ≤ C.ϱ j := min_le_right δ (C.ϱ j)
  have hsub : disc r ×ˢ Metric.ball a δ ⊆ W := by
    rintro ⟨ζ, b⟩ ⟨hζ, hb⟩
    refine hδ_sub ?_
    rw [← ball_prod_same (0 : ℂ) a δ]
    refine ⟨?_, hb⟩
    rw [disc] at hζ
    exact Metric.ball_subset_ball (min_le_left δ (C.ϱ j)) hζ
  have hs_sub : Metric.ball a δ ⊆ Metric.ball C.a₀ C.σ := by
    intro b hb
    have h0b : ((0 : ℂ), b) ∈ W := hsub ⟨zero_mem_disc.mpr hr_pos, hb⟩
    exact h0b.1.2
  refine ⟨r, δ, hr_pos, hr_le, hδ_pos, hs_sub, ?_⟩
  intro p hp
  have hpW := hsub hp
  have hγ_at : DifferentiableAt ℂ (C.γ j) p :=
    (C.holo_γ j).differentiableAt (hprod_open.mem_nhds hpW.1)
  have hf_at : DifferentiableAt ℂ f₀ (C.γ j p) :=
    hf₀_holo.differentiableAt (hU_f.mem_nhds hpW.2)
  exact (DifferentiableAt.fun_comp' p hf_at hγ_at).differentiableWithinAt

private lemma holo_chart_min {n m : ℕ} {V₀ : SetGerm0 n} (C : Prop31Chart n m V₀)
    {f₀ : Cn n → ℂ} {U_f : Set (Cn n)} (hU_f : IsOpen U_f) (h0_f : (0 : Cn n) ∈ U_f)
    (hf₀_holo : DifferentiableOn ℂ f₀ U_f) :
    let B_chart := Metric.ball C.a₀ C.σ
    let c_chart : ℝ≥0∞ :=
      ⨆ j : Fin C.P, ((chartBranchMin C f₀ j : ℕ∞) : ℝ≥0∞) / (C.e j : ℝ≥0∞)
    ∃ O : Set (Cn (Nq n m)),
      IsOpen O ∧ O ⊆ B_chart ∧ B_chart ⊆ closure O ∧ O.Nonempty ∧
      (∀ a ∈ B_chart, c_chart ≤ sliceContact f₀ V₀ (planeChart C.hm_pos a)) ∧
      (∀ a ∈ O,
        (∀ j : Fin C.P, ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) = chartBranchMin C f₀ j) ∧
        sliceContact f₀ V₀ (planeChart C.hm_pos a) = c_chart) := by
  intro B_chart c_chart
  have hf₀_cd : ContDiffOn ℝ ∞ f₀ U_f :=
    hf₀_holo.contDiffOn_real hU_f le_rfl
  have hf₀_sm : SmoothNear f₀ 0 :=
    ⟨U_f, hU_f, h0_f, hf₀_cd⟩
  let g : Fin C.P → ℕ → Cn (Nq n m) → ℂ := fun j u a =>
    (dzDir (1 : ℂ))^[u] (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) 0
  have hloc_holo := fun (j : Fin C.P) (a : Cn (Nq n m)) (ha : a ∈ B_chart) =>
    holo_chart_min_loc_holo C hU_f h0_f hf₀_holo j ha
  have hg_diff : ∀ (j : Fin C.P) (u : ℕ), DifferentiableOn ℂ (g j u) B_chart := by
    intro j u a ha
    obtain ⟨r, s, hr, _, hs, hs_sub, hF⟩ := hloc_holo j a ha
    have hg_loc : DifferentiableOn ℂ (fun b => iteratedDeriv u (fun ζ => f₀ (C.γ j (ζ, b))) 0)
        (Metric.ball a s) :=
      Cited.analyticZeroSets_iteratedDeriv_param (isOpen_disc r) Metric.isOpen_ball hF
        (zero_mem_disc.mpr hr) u
    have hev : (fun b => iteratedDeriv u (fun ζ => f₀ (C.γ j (ζ, b))) 0) =ᶠ[𝓝 a] g j u := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds a hs) fun b hb => ?_
      have hb_slice : DifferentiableOn ℂ (fun ζ => f₀ (C.γ j (ζ, b))) (disc r) :=
        hF.comp (differentiable_id.prodMk (differentiable_const b)).differentiableOn
          fun _ hζ => ⟨hζ, hb⟩
      exact ((iterate_dzDir_eq_iteratedDeriv_on (isOpen_disc r) u hb_slice).1
        (zero_mem_disc.mpr hr)).symm
    have hdat : DifferentiableAt ℂ (g j u) a :=
      (hg_loc.differentiableAt (Metric.ball_mem_nhds a hs)).congr_of_eventuallyEq hev.symm
    exact hdat.differentiableWithinAt
  have hord_eq : ∀ (j : Fin C.P) {a : Cn (Nq n m)} (ha : a ∈ B_chart),
      ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) =
        sInf {k : ℕ∞ | ∃ u : ℕ, g j u a ≠ 0 ∧ k = (u : ℕ∞)} := by
    intro j a ha
    obtain ⟨r, s, hr, _, hs, _, hF⟩ := hloc_holo j a ha
    have ha_slice : DifferentiableOn ℂ (fun ζ => f₀ (C.γ j (ζ, a))) (disc r) :=
      hF.comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
        fun _ hζ => ⟨hζ, Metric.mem_ball_self hs⟩
    exact holo_ord_eq_sInf_dzDir (isOpen_disc r) (zero_mem_disc.mpr hr) ha_slice
  let Y : Fin C.P → Set (Cn (Nq n m)) := fun j =>
    {a ∈ B_chart | chartBranchMin C f₀ j < ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a)))}
  have hbranch_good : ∀ j : Fin C.P,
      IsOpen (B_chart \ Y j) ∧ B_chart ⊆ closure (B_chart \ Y j) := by
    intro j
    cases hmin : chartBranchMin C f₀ j with
    | top =>
      have hY_emp : Y j = ∅ := by
        ext a
        simp only [Y, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _
        rw [hmin]
        exact not_lt_of_ge le_top
      rw [hY_emp, Set.sdiff_empty]
      exact ⟨Metric.isOpen_ball, subset_closure⟩
    | coe m₀ =>
      have hex_a : ∃ a_star ∈ B_chart, g j m₀ a_star ≠ 0 := by
        have hnot_ge : ¬ (∀ a ∈ B_chart, ((m₀ + 1 : ℕ) : ℕ∞) ≤
            ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a)))) := by
          intro hall
          have hle : ((m₀ + 1 : ℕ) : ℕ∞) ≤ chartBranchMin C f₀ j := by
            rw [chartBranchMin_eq_iInf_ord]
            exact le_iInf₂ hall
          rw [hmin] at hle
          have h1 : m₀ + 1 ≤ m₀ := by exact_mod_cast hle
          omega
        push Not at hnot_ge
        obtain ⟨a_star, ha_star, hlt⟩ := hnot_ge
        have hge : (m₀ : ℕ∞) ≤ ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a_star))) := by
          rw [← hmin]
          exact chartBranchMin_le_ord C f₀ j ha_star
        have heq_m0 : ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a_star))) = (m₀ : ℕ∞) := by
          apply le_antisymm _ hge
          have h1 : ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a_star))) < ((m₀ : ℕ∞) + 1) := by
            exact_mod_cast hlt
          exact Order.le_of_lt_add_one h1
        rw [hord_eq j ha_star] at heq_m0
        have hm0_mem : (m₀ : ℕ∞) ∈ {k : ℕ∞ | ∃ u : ℕ, g j u a_star ≠ 0 ∧ k = (u : ℕ∞)} := by
          rw [← heq_m0]
          have hne : {k : ℕ∞ | ∃ u : ℕ, g j u a_star ≠ 0 ∧ k = (u : ℕ∞)}.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, sInf_empty] at heq_m0
            exact ENat.natCast_ne_top m₀ heq_m0.symm
          exact csInf_mem hne
        obtain ⟨u, hu_ne, hu_eq⟩ := hm0_mem
        have hum : u = m₀ := by exact_mod_cast hu_eq.symm
        subst hum
        exact ⟨a_star, ha_star, hu_ne⟩
      have hdiff_eq : B_chart \ Y j = {a ∈ B_chart | g j m₀ a ≠ 0} := by
        ext a
        simp only [Set.mem_sdiff, Y, Set.mem_ofPred_eq, not_and, not_lt]
        constructor
        · rintro ⟨ha, hle⟩
          have hord_a : ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) = (m₀ : ℕ∞) := by
            apply le_antisymm (by rw [← hmin]; exact hle ha)
            rw [← hmin]
            exact chartBranchMin_le_ord C f₀ j ha
          rw [hord_eq j ha] at hord_a
          have hne : {k : ℕ∞ | ∃ u : ℕ, g j u a ≠ 0 ∧ k = (u : ℕ∞)}.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, sInf_empty] at hord_a
            exact ENat.natCast_ne_top m₀ hord_a.symm
          obtain ⟨u, hu_ne, hu_eq⟩ := (by rw [← hord_a]; exact csInf_mem hne :
            (m₀ : ℕ∞) ∈ {k : ℕ∞ | ∃ u : ℕ, g j u a ≠ 0 ∧ k = (u : ℕ∞)})
          have hum : u = m₀ := by exact_mod_cast hu_eq.symm
          subst hum
          exact ⟨ha, hu_ne⟩
        · rintro ⟨ha, hne⟩
          refine ⟨ha, fun _ => ?_⟩
          rw [hmin, hord_eq j ha]
          exact sInf_le ⟨m₀, hne, rfl⟩
      rw [hdiff_eq]
      have hB_conn : IsConnected B_chart :=
        ⟨⟨C.a₀, Metric.mem_ball_self C.hσ⟩, (convex_ball C.a₀ C.σ).isPreconnected⟩
      have hres := Cited.analyticZeroSets_holomorphic_compl Metric.isOpen_ball hB_conn
        (hg_diff j m₀) hex_a
      exact ⟨hres.1, hres.2.1⟩
  let O : Set (Cn (Nq n m)) := B_chart \ ⋃ j : Fin C.P, Y j
  have hO_eq : O = ⋂ j : Fin C.P, (B_chart \ Y j) := by
    ext a
    simp only [O, Set.mem_sdiff, Set.mem_iUnion, Set.mem_iInter, not_exists]
    constructor
    · rintro ⟨ha, hnot⟩ j; exact ⟨ha, hnot j⟩
    · intro h
      have j0 : Fin C.P := ⟨0, C.hP⟩
      exact ⟨(h j0).1, fun j hj => (h j).2 hj⟩
  have hO_open : IsOpen O := by
    rw [hO_eq]
    exact isOpen_iInter_of_finite fun j => (hbranch_good j).1
  have hO_sub : O ⊆ B_chart := Set.sdiff_subset
  have hO_dense : B_chart ⊆ closure O := by
    have hfinset : ∀ (S : Finset (Fin C.P)),
        IsOpen (B_chart ∩ ⋂ j ∈ S, (B_chart \ Y j)) ∧
        B_chart ⊆ closure (B_chart ∩ ⋂ j ∈ S, (B_chart \ Y j)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨?_, ?_⟩
        · simp [B_chart, Metric.isOpen_ball]
        · simp [subset_closure]
      | @insert j₀ S' hj₀ ih =>
        have hopen_j₀ := (hbranch_good j₀).1
        have hcl_j₀ := (hbranch_good j₀).2
        have hset : B_chart ∩ (⋂ j ∈ insert j₀ S', (B_chart \ Y j)) =
            (B_chart \ Y j₀) ∩ (B_chart ∩ ⋂ j ∈ S', (B_chart \ Y j)) := by
          ext a
          simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
          constructor
          · rintro ⟨ha, hall⟩
            exact ⟨hall j₀ (Or.inl rfl), ha, fun j hj => hall j (Or.inr hj)⟩
          · rintro ⟨hj₀', ha, hall⟩
            refine ⟨ha, fun j hj => ?_⟩
            rcases hj with rfl | hj
            · exact hj₀'
            · exact hall j hj
        rw [hset]
        refine ⟨hopen_j₀.inter ih.1, ?_⟩
        intro a ha
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hball_B⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball a ha
        have hrad : 0 < min ε δ := lt_min hε hδ
        have ha_cl1 : a ∈ closure (B_chart \ Y j₀) := hcl_j₀ ha
        obtain ⟨b, hb1, hb_dist⟩ := Metric.mem_closure_iff.mp ha_cl1 (min ε δ) hrad
        have hb_dist' : dist b a < min ε δ := by simpa [dist_comm] using hb_dist
        have hb_B : b ∈ B_chart := hball_B (Metric.mem_ball.mpr (hb_dist'.trans_le (min_le_right _ _)))
        have hball_U : B_chart \ Y j₀ ∩ Metric.ball a (min ε δ) ∈ 𝓝 b :=
          (hopen_j₀.inter Metric.isOpen_ball).mem_nhds ⟨hb1, Metric.mem_ball.mpr hb_dist'⟩
        obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hball_U
        have hb_cl2 : b ∈ closure (B_chart ∩ ⋂ j ∈ S', (B_chart \ Y j)) := ih.2 hb_B
        obtain ⟨c, hc2, hc_dist⟩ := Metric.mem_closure_iff.mp hb_cl2 r hr
        have hc_dist' : dist c b < r := by simpa [dist_comm] using hc_dist
        have hc1 := hr_sub (Metric.mem_ball.mpr hc_dist')
        refine ⟨c, ⟨hc1.1, hc2⟩, ?_⟩
        simpa [dist_comm] using (Metric.mem_ball.mp hc1.2).trans_le (min_le_left _ _)
    have hO_inter : O = B_chart ∩ ⋂ j ∈ (Finset.univ : Finset (Fin C.P)), (B_chart \ Y j) := by
      rw [hO_eq]
      ext a
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_univ, forall_true_left]
      exact ⟨fun h => ⟨(h ⟨0, C.hP⟩).1, h⟩, fun h => h.2⟩
    rw [hO_inter]
    exact (hfinset Finset.univ).2
  have hO_ne : O.Nonempty := by
    have ha0_cl : C.a₀ ∈ closure O := hO_dense (Metric.mem_ball_self C.hσ)
    obtain ⟨a, haO, _⟩ := Metric.mem_closure_iff.mp ha0_cl 1 one_pos
    exact ⟨a, haO⟩
  have hge_all : ∀ a ∈ B_chart, c_chart ≤ sliceContact f₀ V₀ (planeChart C.hm_pos a) := by
    intro a ha
    rw [sliceContact_prop31Chart C hf₀_sm ha]
    refine iSup_le fun j => ?_
    refine le_trans ?_ (le_iSup (fun j' : Fin C.P =>
      ((ord (fun ζ : ℂ => f₀ (C.γ j' (ζ, a))) : ℕ∞) : ℝ≥0∞) / (C.e j' : ℝ≥0∞)) j)
    have hle : ((chartBranchMin C f₀ j : ℕ∞) : ℝ≥0∞) ≤
        ((ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) : ℕ∞) : ℝ≥0∞) := by
      exact_mod_cast chartBranchMin_le_ord C f₀ j ha
    exact ENNReal.div_le_div hle le_rfl
  refine ⟨O, hO_open, hO_sub, hO_dense, hO_ne, hge_all, fun a haO => ?_⟩
  have haB : a ∈ B_chart := hO_sub haO
  have hord_a : ∀ j : Fin C.P, ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) = chartBranchMin C f₀ j := by
    intro j
    apply le_antisymm _ (chartBranchMin_le_ord C f₀ j haB)
    by_contra hlt
    push Not at hlt
    exact (Set.mem_sdiff a).mp haO |>.2 (Set.mem_iUnion.mpr ⟨j, haB, hlt⟩)
  refine ⟨hord_a, ?_⟩
  rw [sliceContact_prop31Chart C hf₀_sm haB]
  simp_rw [hord_a]
  rfl

private lemma holo_generic_value {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {V₀ : SetGerm0 n} (hV₀ : V₀.IsVarietyGerm m) (hadm : admissibleCoords m V₀)
    {f₀ : Cn n → ℂ} {U_f : Set (Cn n)} (hU_f : IsOpen U_f) (h0_f : (0 : Cn n) ∈ U_f)
    (hf₀_holo : DifferentiableOn ℂ f₀ U_f) :
    HasGenericValueOn {S : Gr (n + 1 - m) n | admissiblePlane V₀ S}
      (sliceContact f₀ V₀) (varietyContact m f₀ V₀) ∧
    (∃ U_gr : Set (Gr (n + 1 - m) n),
      IsOpen U_gr ∧ Dense U_gr ∧
      ∀ S ∈ U_gr,
        admissiblePlane V₀ S ∧
        sliceContact f₀ V₀ S = varietyContact m f₀ V₀ ∧
        (∃ (C : Prop31Chart n m V₀) (a : Cn (Nq n m)),
          a ∈ Metric.ball C.a₀ C.σ ∧
          S = planeChart hm1 a ∧
          ∀ j : Fin C.P,
            ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) = chartBranchMin C f₀ j)) ∧
    (∀ C : Prop31Chart n m V₀,
      ⨆ j : Fin C.P, ((chartBranchMin C f₀ j : ℕ∞) : ℝ≥0∞) / (C.e j : ℝ≥0∞) =
        varietyContact m f₀ V₀) := by
  obtain ⟨⟨cd⟩, hprop⟩ := prop31 hm1 hmn hV₀ hadm
  obtain ⟨P_V, hPV_ne, hA_sub, hA_open, hA_dense, hA_conn⟩ :=
    goodSetGeneric hm1 hmn hV₀ hadm cd
  obtain ⟨P, hP_pos, hcharts⟩ := hprop cd P_V hPV_ne hA_sub hA_open hA_dense hA_conn
  let chartAt : ∀ a₀ ∈ ({a | MvPolynomial.eval (fun k => a k) P_V ≠ 0} : Set (Cn (Nq n m))),
      Prop31Chart n m V₀ := fun a₀ ha₀ => Classical.choose (hcharts a₀ ha₀)
  have chartAt_spec : ∀ (a₀ : Cn (Nq n m))
      (ha₀ : a₀ ∈ ({a | MvPolynomial.eval (fun k => a k) P_V ≠ 0} : Set (Cn (Nq n m)))),
      (chartAt a₀ ha₀).a₀ = a₀ ∧
      Metric.ball a₀ (chartAt a₀ ha₀).σ ⊆ {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0} :=
    fun a₀ ha₀ =>
      let hs := Classical.choose_spec (hcharts a₀ ha₀)
      ⟨hs.1, hs.2.2.1⟩
  let A_V : Set (Cn (Nq n m)) := {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0}
  let c_at : Cn (Nq n m) → ℝ≥0∞ := fun a₀ =>
    if ha₀ : a₀ ∈ A_V then
      ⨆ j : Fin (chartAt a₀ ha₀).P,
        ((chartBranchMin (chartAt a₀ ha₀) f₀ j : ℕ∞) : ℝ≥0∞) /
          ((chartAt a₀ ha₀).e j : ℝ≥0∞)
    else 0
  let O_at : ∀ (a₀ : Cn (Nq n m)), a₀ ∈ A_V → Set (Cn (Nq n m)) := fun a₀ ha₀ =>
    Classical.choose (holo_chart_min (chartAt a₀ ha₀) hU_f h0_f hf₀_holo)
  have hO_at_spec : ∀ (a₀ : Cn (Nq n m)) (ha₀ : a₀ ∈ A_V),
      IsOpen (O_at a₀ ha₀) ∧
      O_at a₀ ha₀ ⊆ Metric.ball (chartAt a₀ ha₀).a₀ (chartAt a₀ ha₀).σ ∧
      Metric.ball (chartAt a₀ ha₀).a₀ (chartAt a₀ ha₀).σ ⊆ closure (O_at a₀ ha₀) ∧
      (O_at a₀ ha₀).Nonempty ∧
      (∀ a ∈ O_at a₀ ha₀,
        (∀ j : Fin (chartAt a₀ ha₀).P,
          ord (fun ζ : ℂ => f₀ ((chartAt a₀ ha₀).γ j (ζ, a))) =
            chartBranchMin (chartAt a₀ ha₀) f₀ j) ∧
        sliceContact f₀ V₀ (planeChart (chartAt a₀ ha₀).hm_pos a) = c_at a₀) := by
    intro a₀ ha₀
    have hs := Classical.choose_spec (holo_chart_min (chartAt a₀ ha₀) hU_f h0_f hf₀_holo)
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun a haO => ?_⟩
    have ha := hs.2.2.2.2.2 a haO
    simpa [c_at, ha₀] using ha
  have hloc_const : ∀ (a₀ : Cn (Nq n m)) (ha₀ : a₀ ∈ A_V) (a₁ : Cn (Nq n m)) (_ : a₁ ∈ A_V),
      a₁ ∈ Metric.ball (chartAt a₀ ha₀).a₀ (chartAt a₀ ha₀).σ →
      c_at a₁ = c_at a₀ := by
    intro a₀ ha₀ a₁ ha₁ ha₁_ball
    let B₀ := Metric.ball (chartAt a₀ ha₀).a₀ (chartAt a₀ ha₀).σ
    let B₁ := Metric.ball (chartAt a₁ ha₁).a₀ (chartAt a₁ ha₁).σ
    let W := B₀ ∩ B₁
    have hW_open : IsOpen W := Metric.isOpen_ball.inter Metric.isOpen_ball
    have ha₁_B₁ : a₁ ∈ B₁ := by
      dsimp [B₁]
      rw [(chartAt_spec a₁ ha₁).1]
      exact Metric.mem_ball_self (chartAt a₁ ha₁).hσ
    have hW_ne : W.Nonempty := ⟨a₁, ha₁_ball, ha₁_B₁⟩
    have hO₀_spec := hO_at_spec a₀ ha₀
    have hO₁_spec := hO_at_spec a₁ ha₁
    have hW_cl0 : W ⊆ closure (O_at a₀ ha₀) := Set.inter_subset_left.trans hO₀_spec.2.2.1
    obtain ⟨x₀, hx₀W⟩ := hW_ne
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀W
    obtain ⟨b₀, hb₀_O0, hb₀_dist⟩ := Metric.mem_closure_iff.mp (hW_cl0 hx₀W) r₀ hr₀
    have hb₀_W : b₀ ∈ W := hr₀_sub (by simpa [Metric.mem_ball, dist_comm] using hb₀_dist)
    let WO := W ∩ O_at a₀ ha₀
    have hWO_open : IsOpen WO := hW_open.inter hO₀_spec.1
    have hWO_ne : WO.Nonempty := ⟨b₀, hb₀_W, hb₀_O0⟩
    have hWO_cl1 : WO ⊆ closure (O_at a₁ ha₁) :=
      (Set.inter_subset_left.trans Set.inter_subset_right).trans hO₁_spec.2.2.1
    obtain ⟨x₁, hx₁WO⟩ := hWO_ne
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hWO_open x₁ hx₁WO
    obtain ⟨b, hb_O1, hb_dist⟩ := Metric.mem_closure_iff.mp (hWO_cl1 hx₁WO) r₁ hr₁
    have hb_WO : b ∈ WO := hr₁_sub (by simpa [Metric.mem_ball, dist_comm] using hb_dist)
    have h0 := (hO₀_spec.2.2.2.2 b hb_WO.2).2
    have h1 := (hO₁_spec.2.2.2.2 b hb_O1).2
    exact h1.symm.trans h0
  obtain ⟨a_star, ha_star⟩ := hA_conn.nonempty
  let c_star : ℝ≥0∞ := c_at a_star
  have hc_const : ∀ a₀ ∈ A_V, c_at a₀ = c_star := by
    let U₁ : Set (Cn (Nq n m)) := {a ∈ A_V | c_at a = c_star}
    let U₂ : Set (Cn (Nq n m)) := {a ∈ A_V | c_at a ≠ c_star}
    have hU₁_open : IsOpen U₁ := by
      rw [Metric.isOpen_iff]
      intro a ⟨ha, heq⟩
      let C := chartAt a ha
      have hB_sub : Metric.ball a C.σ ⊆ A_V := (chartAt_spec a ha).2
      refine ⟨C.σ, C.hσ, fun b hb => ⟨hB_sub hb, ?_⟩⟩
      have hb' : b ∈ Metric.ball C.a₀ C.σ := by
        dsimp [C] at hb ⊢
        rwa [(chartAt_spec a ha).1]
      rw [hloc_const a ha b (hB_sub hb) hb', heq]
    have hU₂_open : IsOpen U₂ := by
      rw [Metric.isOpen_iff]
      intro a ⟨ha, hne⟩
      let C := chartAt a ha
      have hB_sub : Metric.ball a C.σ ⊆ A_V := (chartAt_spec a ha).2
      refine ⟨C.σ, C.hσ, fun b hb => ⟨hB_sub hb, ?_⟩⟩
      have hb' : b ∈ Metric.ball C.a₀ C.σ := by
        dsimp [C] at hb ⊢
        rwa [(chartAt_spec a ha).1]
      rw [hloc_const a ha b (hB_sub hb) hb']
      exact hne
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hsub : A_V ⊆ U₁ ∪ U₂ := fun a ha => by
      by_cases hc : c_at a = c_star
      · exact Or.inl ⟨ha, hc⟩
      · exact Or.inr ⟨ha, hc⟩
    have hne₁ : (A_V ∩ U₁).Nonempty := ⟨a_star, ha_star, ha_star, rfl⟩
    have hA_sub_U₁ :=
      hA_conn.isPreconnected.subset_left_of_subset_union hU₁_open hU₂_open hdisj hsub hne₁
    intro a₀ ha₀
    exact (hA_sub_U₁ ha₀).2
  let O : Set (Cn (Nq n m)) := ⋃ p : A_V, O_at p.1 p.2
  have hO_open : IsOpen O := isOpen_iUnion fun p => (hO_at_spec p.1 p.2).1
  have hO_dense : Dense O := by
    have hA_cl_O : A_V ⊆ closure O := by
      intro a₀ ha₀
      have hB_cl : Metric.ball (chartAt a₀ ha₀).a₀ (chartAt a₀ ha₀).σ ⊆
          closure (O_at a₀ ha₀) := (hO_at_spec a₀ ha₀).2.2.1
      have ha₀_ball : a₀ ∈ Metric.ball (chartAt a₀ ha₀).a₀ (chartAt a₀ ha₀).σ := by
        rw [(chartAt_spec a₀ ha₀).1]
        exact Metric.mem_ball_self (chartAt a₀ ha₀).hσ
      exact closure_mono (Set.subset_iUnion (fun p : A_V => O_at p.1 p.2) ⟨a₀, ha₀⟩)
        (hB_cl ha₀_ball)
    rw [dense_iff_closure_eq]
    exact Set.eq_univ_of_univ_subset (hA_dense.closure_eq ▸ closure_minimal hA_cl_O isClosed_closure)
  obtain ⟨hpl_cont, hpl_open, hpl_dense⟩ := planeChart_open_dense_props hm1 hmn
  let U_gr : Set (Gr (n + 1 - m) n) := planeChart hm1 '' O
  have hUgr_open : IsOpen U_gr := hpl_open O hO_open
  have hUgr_dense : Dense U_gr := by
    rw [dense_iff_closure_eq]
    have hrange : Set.range (planeChart (n := n) hm1) ⊆ closure U_gr := by
      rw [← Set.image_univ, ← hO_dense.closure_eq]
      exact image_closure_subset_closure_image hpl_cont
    exact Set.eq_univ_of_univ_subset (hpl_dense.closure_eq ▸ closure_minimal hrange isClosed_closure)
  have hUgr_prop : ∀ S ∈ U_gr,
      admissiblePlane V₀ S ∧
      sliceContact f₀ V₀ S = c_star ∧
      (∃ (C : Prop31Chart n m V₀) (a : Cn (Nq n m)),
        a ∈ Metric.ball C.a₀ C.σ ∧
        S = planeChart hm1 a ∧
        ∀ j : Fin C.P, ord (fun ζ : ℂ => f₀ (C.γ j (ζ, a))) = chartBranchMin C f₀ j) := by
    rintro S ⟨a, haO, rfl⟩
    obtain ⟨⟨a₀, ha₀⟩, ha_O0⟩ := Set.mem_iUnion.mp haO
    have hsp := hO_at_spec a₀ ha₀
    have ha_ball : a ∈ Metric.ball (chartAt a₀ ha₀).a₀ (chartAt a₀ ha₀).σ := hsp.2.1 ha_O0
    have hord_val := hsp.2.2.2.2 a ha_O0
    have hadm_S : admissiblePlane V₀ (planeChart hm1 a) := (chartAt a₀ ha₀).admissible_slice a ha_ball
    have hsc_eq : sliceContact f₀ V₀ (planeChart hm1 a) = c_star := by
      have h1 : sliceContact f₀ V₀ (planeChart hm1 a) =
          sliceContact f₀ V₀ (planeChart (chartAt a₀ ha₀).hm_pos a) := rfl
      rw [h1, hord_val.2, hc_const a₀ ha₀]
    exact ⟨hadm_S, hsc_eq, chartAt a₀ ha₀, a, ha_ball, rfl, hord_val.1⟩
  have hgen : HasGenericValueOn {S : Gr (n + 1 - m) n | admissiblePlane V₀ S}
      (sliceContact f₀ V₀) c_star :=
    ⟨U_gr, hUgr_open, hUgr_dense, fun S hS => (hUgr_prop S hS).1, fun S hS => (hUgr_prop S hS).2.1⟩
  have hvc_eq : varietyContact m f₀ V₀ = c_star :=
    varietyContact_eq_of_hasGenericValueOn hm1 hgen
  refine ⟨hvc_eq ▸ hgen, ⟨U_gr, hUgr_open, hUgr_dense, fun S hS => ?_⟩, fun C => ?_⟩
  · obtain ⟨hadm_S, hsc_eq, hchart⟩ := hUgr_prop S hS
    exact ⟨hadm_S, hsc_eq.trans hvc_eq.symm, hchart⟩
  · obtain ⟨O_C, hOC_open, _, _, hOC_ne, _, hOC_val⟩ := holo_chart_min C hU_f h0_f hf₀_holo
    let U_C : Set (Gr (n + 1 - m) n) := planeChart hm1 '' O_C
    have hUC_open : IsOpen U_C := hpl_open O_C hOC_open
    have hUC_ne : U_C.Nonempty := hOC_ne.image _
    obtain ⟨S₀, hS₀_UC, hS₀_Ugr⟩ := hUgr_dense.inter_open_nonempty U_C hUC_open hUC_ne
    obtain ⟨a, haO_C, rfl⟩ := hS₀_UC
    have hvalC := (hOC_val a haO_C).2
    have hval_star := (hUgr_prop (planeChart hm1 a) hS₀_Ugr).2.1
    exact hvalC.symm.trans (hval_star.trans hvc_eq.symm)

/-! ### 5. Helper proving all 5 clauses given purity of `V^{n-k+1}` -/

private lemma exists_admissibleCoordMap {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm m) :
    ∃ A : Cn n ≃L[ℂ] Cn n, admissibleCoordMap m V A := by
  by_cases hm_eq : m = n
  · subst hm_eq
    exact ⟨ContinuousLinearEquiv.refl ℂ (Cn m), admissibleCoords_self _⟩
  · have hm_lt : m < n := lt_of_le_of_ne hmn hm_eq
    obtain ⟨hgen, hex⟩ := admissibleExist hm1 hm_lt hV
    obtain ⟨L, hL⟩ := hgen.nonempty_of_le (Nat.sub_le n m)
    obtain ⟨U, _, hadm⟩ := hex L hL
    exact ⟨U.toContinuousLinearEquiv, hadm⟩

private lemma thm37Dims_of_pure {n q : ℕ} {I : Ideal (HoloGerm n)} (st : thm37Setting n q I)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d)
    (hpure : (st.V (n + 1 - k)).IsPureVarietyGerm (n + 1 - k)) :
    holoVarietyContact (n + 1 - k) (st.f k) (st.V (n + 1 - k)) < ⊤ ∧
    (∀ C ∈ (st.V (n + 1 - k)).irredComponents, ¬ (C ≤ (st.f k).zeroGerm)) ∧
    (k < st.d → (st.V (n - k)).IsPureVarietyGerm (n - k)) ∧
    IsGenericSet (st.E k) ∧
    ∀ S ∈ st.E k,
      let S' : Gr (n + 1 - (n + 1 - k)) n := S.cast (by have := st.d_le_n; omega)
      holoSliceContact (q := n + 1 - k) (st.f k) (st.V (n + 1 - k)) S' =
        holoVarietyContact (n + 1 - k) (st.f k) (st.V (n + 1 - k)) ∧
      ∀ C ∈ (st.V (n + 1 - k) ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents,
        ∀ γ : ℂ → Cn n, IsBranchParam C γ →
          branchContactRatio (st.f k).repFn γ < ⊤ ∧
          branchContactRatio (st.f k).repFn γ ≤
            holoSliceContact (q := n + 1 - k) (st.f k) (st.V (n + 1 - k)) S' := by
  have hdn : st.d ≤ n := st.d_le_n
  have hq_pos : 1 ≤ q := st.hq_pos
  have hq_le : q ≤ n := st.hq_le
  let m : ℕ := n + 1 - k
  have hm_pos : 1 ≤ m := by dsimp [thm37Setting.d] at hkd; omega
  have hm_le : m ≤ n := by omega
  have hkm : k = n + 1 - m := by omega
  let V : SetGerm0 n := st.V m
  let f : HoloGerm n := st.f k
  -- Step 1: τ(f_k, V^{n-k+1}) < ∞
  have step1 : holoVarietyContact m f V < ⊤ :=
    st.contact_lt_top_of_pure hk1 hkd hpure
  -- Admissible coordinates and generic value in those coordinates
  obtain ⟨A₀, hadmA₀⟩ := exists_admissibleCoordMap hm_pos hm_le hpure.1
  let V₀' : SetGerm0 n := V.mapCLE A₀
  let f₀' : Cn n → ℂ := f.repFn ∘ A₀.symm
  let U₀' : Set (Cn n) := A₀.symm ⁻¹' f.repDom
  have hU₀'_open : IsOpen U₀' := f.isOpen_repDom.preimage A₀.symm.continuous
  have h0_U₀' : (0 : Cn n) ∈ U₀' := by simpa [U₀'] using f.zero_mem_repDom
  have hf₀'_holo : DifferentiableOn ℂ f₀' U₀' :=
    f.differentiableOn_repFn.comp A₀.symm.differentiable.differentiableOn fun _ hw => hw
  have hV₀'_var : V₀'.IsVarietyGerm m := by
    dsimp [V₀', V, m]
    exact ⟨SetGerm.isAnalyticGerm_mapCLE A₀ hpure.1.1, by simp [hpure.1.2]⟩
  obtain ⟨_, ⟨U_gr, hUgr_open, hUgr_dense, hUgr_prop⟩, _⟩ :=
    holo_generic_value hm_pos hm_le hV₀'_var hadmA₀ hU₀'_open h0_U₀' hf₀'_holo
  have hinv_A₀ : varietyContact m f₀' V₀' = holoVarietyContact m f V :=
    invariance.1 hm_pos hm_le hpure.1 f.smoothNear_repFn A₀
  -- Step 2: f_k vanishes identically on no irreducible component of V^{n-k+1}
  have step2 : ∀ C ∈ V.irredComponents, ¬ (C ≤ f.zeroGerm) := by
    intro C hC hCf
    have : Nonempty (Gr (n + 1 - m) n) := Gr.nonempty_of_le (by omega)
    obtain ⟨S₀, hS₀_mem⟩ := hUgr_dense.nonempty
    obtain ⟨hadm_S₀, hsc_S₀, C_ch, a, ha_ball, rfl, _⟩ := hUgr_prop S₀ hS₀_mem
    let X : SetGerm0 n := V₀' ⊓ SetGerm.ofSet (planeChart hm_pos a : Set (Cn n))
    have hX_pure : X.IsPureVarietyGerm 1 := by
      have hX_ana : X.IsAnalyticGerm := hadm_S₀.1
      obtain ⟨hfin, _, _, hX_dim_eq, _⟩ := Cited.analyticGerms_irredComponents hX_ana
      obtain ⟨W₀, hW₀⟩ := hadm_S₀.2.1
      have hW₀_fin : W₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hW₀
      have hX_dim : X.dimWithBot = (1 : WithBot ℕ) := by
        rw [hX_dim_eq]
        apply le_antisymm
        · exact Finset.sup_le fun W hW => (hadm_S₀.2.2 W (hfin.mem_toFinset.mp hW)).le
        · exact le_trans (hadm_S₀.2.2 W₀ hW₀).symm.le
            (Finset.le_sup (f := SetGerm.dimWithBot) hW₀_fin)
      exact ⟨⟨hX_ana, hX_dim⟩, hadm_S₀.2.2⟩
    let C' : SetGerm0 n := C.mapCLE A₀
    have hC'_mem : C' ∈ V₀'.irredComponents := by
      rw [SetGerm.mem_irredComponents_mapCLE_iff, SetGerm.mapCLE_symm_mapCLE]
      exact hC
    have hC'_var : C'.IsVarietyGerm m := by
      dsimp [C', V, m]
      exact ⟨hC'_mem.1.1, by simp [hpure.2 C hC]⟩
    have hdim_ge : (1 : WithBot ℕ) ≤
        (C' ⊓ SetGerm.ofSet (planeChart hm_pos a : Set (Cn n))).dimWithBot := by
      have h := Cited.analyticGerms_variety_gr_dim_ge hC'_var (planeChart hm_pos a)
      have hsub : m - (n - (n + 1 - m)) = 1 := by omega
      rwa [hsub] at h
    let A_sub : SetGerm0 n := C' ⊓ SetGerm.ofSet (planeChart hm_pos a : Set (Cn n))
    have hA_sub_ana : A_sub.IsAnalyticGerm :=
      hC'_var.1.inf (SetGerm.isAnalyticGerm_submodule _)
    obtain ⟨hfinA, _, _, hA_dim_eq, _⟩ := Cited.analyticGerms_irredComponents hA_sub_ana
    have hex_W : ∃ W ∈ A_sub.irredComponents, (1 : WithBot ℕ) ≤ W.dimWithBot := by
      by_contra hnone
      push Not at hnone
      have hlt1 : A_sub.dimWithBot < (1 : WithBot ℕ) := by
        rw [hA_dim_eq]
        by_cases hemp : hfinA.toFinset = ∅
        · rw [hemp, Finset.sup_empty]
          exact WithBot.bot_lt_coe 1
        · rw [Finset.sup_lt_iff (WithBot.bot_lt_coe 1)]
          intro W hW
          exact hnone W (hfinA.mem_toFinset.mp hW)
      exact not_lt_of_ge hdim_ge hlt1
    obtain ⟨W, hW_mem, hW_ge⟩ := hex_W
    have hA_le_X : A_sub ≤ X := inf_le_inf_right _ hC'_mem.2.1
    have hW_dim : W.dimWithBot = (1 : WithBot ℕ) := by
      apply le_antisymm _ hW_ge
      have hW_le_X : W ≤ X := hW_mem.2.1.trans hA_le_X
      have hle := Cited.analyticGerms_dimWithBot_le_of_le hW_mem.1.1 hX_pure.1.1 hW_le_X
      rwa [hX_pure.1.2] at hle
    have hW_in_X : W ∈ X.irredComponents :=
      Cited.analyticGerms_pureOne_comp hX_pure hA_sub_ana hA_le_X hW_mem hW_dim
    rw [C_ch.irredComponents_eq a ha_ball] at hW_in_X
    obtain ⟨j, hj_eq⟩ := hW_in_X
    have hγj : IsBranchParam W (fun ζ => C_ch.γ j (ζ, a)) := by
      rw [← hj_eq]
      exact C_ch.isBranchParam_γ ha_ball j
    have hf'_zero : f₀' ∘ (fun ζ => C_ch.γ j (ζ, a)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      have himg_le : SetGerm.ofSet ((fun ζ => C_ch.γ j (ζ, a)) '' disc (C_ch.ϱ j)) ≤
          f.zeroGerm.mapCLE A₀ := by
        have h1 : SetGerm.ofSet ((fun ζ => C_ch.γ j (ζ, a)) '' disc (C_ch.ϱ j)) ≤ W :=
          hj_eq ▸ le_rfl
        exact h1.trans (hW_mem.2.1.trans (inf_le_left.trans (SetGerm.mapCLE_mono A₀ hCf)))
      have hzero_eq : f.zeroGerm.mapCLE A₀ = SetGerm.ofSet {w : Cn n | f₀' w = 0} := by
        change SetGerm.ofSet (A₀ '' {z : Cn n | f.repFn z = 0}) = _
        congr 1
        ext w
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [f₀'] using hx
        · intro hw
          exact ⟨A₀.symm w, hw, A₀.apply_symm_apply w⟩
      rw [hzero_eq, SetGerm.ofSet_le_iff] at himg_le
      have hcont : ContinuousAt (fun ζ => C_ch.γ j (ζ, a)) 0 :=
        (C_ch.holo_γ_slice ha_ball j).continuousOn.continuousAt
          ((isOpen_disc (C_ch.ϱ j)).mem_nhds (zero_mem_disc.mpr (C_ch.hϱ j)))
      have ht : Filter.Tendsto (fun ζ => C_ch.γ j (ζ, a)) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) := by
        have hc := hcont.tendsto
        rwa [C_ch.γ_zero a ha_ball j] at hc
      have hdisc_nhds : disc (C_ch.ϱ j) ∈ 𝓝 (0 : ℂ) :=
        (isOpen_disc (C_ch.ϱ j)).mem_nhds (zero_mem_disc.mpr (C_ch.hϱ j))
      filter_upwards [ht.eventually himg_le, hdisc_nhds] with ζ hζ hζd
      exact hζ ⟨ζ, hζd, rfl⟩
    have hord_top : ord (f₀' ∘ (fun ζ => C_ch.γ j (ζ, a))) = ⊤ := by
      rw [ord_congr_complex hf'_zero]
      exact ord_zero_complex
    have hbr_top : branchContactRatio f₀' (fun ζ => C_ch.γ j (ζ, a)) = ⊤ := by
      unfold branchContactRatio
      rw [hord_top, C_ch.ord_γ_eq ha_ball j]
      exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top (C_ch.e j))
    have hsc_top : sliceContact f₀' V₀' (planeChart hm_pos a) = ⊤ := by
      rw [sliceContact_of_admissible f₀' hadm_S₀, eq_top_iff, ← hbr_top]
      exact le_trans
        (le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsBranchParam W γ) =>
            branchContactRatio f₀' γ)
          (fun ζ => C_ch.γ j (ζ, a)) hγj)
        (le_iSup₂ (f := fun (B : SetGerm0 n)
            (_ : B ∈ (V₀' ⊓ SetGerm.ofSet (planeChart hm_pos a : Set (Cn n))).irredComponents) =>
            componentContact f₀' B)
          W (by rw [C_ch.irredComponents_eq a ha_ball]; exact ⟨j, hj_eq⟩))
    have htop_contra : holoVarietyContact m f V = ⊤ := by
      rw [← hinv_A₀, ← hsc_S₀, hsc_top]
    exact ne_of_lt step1 htop_contra
  -- Step 3: purity of V^{n-k} when k < st.d
  have step3 : k < st.d → (st.V (n - k)).IsPureVarietyGerm (n - k) := by
    intro hklt
    let V_next : SetGerm0 n := st.V (n - k)
    have hV_next_eq : V_next = V ⊓ f.zeroGerm :=
      st.V_step hk1 (le_trans hkd hdn)
    have hV_next_ana : V_next.IsAnalyticGerm := st.isAnalyticGerm_V (n - k)
    have hV_next_memBase : V_next.MemBase := st.memBase_V (le_of_lt hklt)
    have hV_next_ne : V_next ≠ ⊥ := by
      intro hbot
      rw [hbot] at hV_next_memBase
      exact hV_next_memBase
    obtain ⟨hfin_next, hsup_next, _, hdim_next_eq, _⟩ :=
      Cited.analyticGerms_irredComponents hV_next_ana
    have hfin_next_ne : hfin_next.toFinset.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hbot : V_next = ⊥ := by
        rw [hsup_next, hemp, Finset.sup_empty]
      exact hV_next_ne hbot
    have hcomp_dim : ∀ W ∈ V_next.irredComponents, W.dimWithBot = ((n - k : ℕ) : WithBot ℕ) := by
      intro W hW
      have hW_le_V : W ≤ V := by
        have h1 : W ≤ V_next := hW.2.1
        rw [hV_next_eq] at h1
        exact h1.trans inf_le_left
      have hW_le_f : W ≤ f.zeroGerm := by
        have h1 : W ≤ V_next := hW.2.1
        rw [hV_next_eq] at h1
        exact h1.trans inf_le_right
      obtain ⟨C, hC_mem, hWC⟩ :=
        Cited.analyticGerms_exists_irredComp_ge hpure.1.1 hW.1 hW_le_V
      have hC_dim_wb : C.dimWithBot = (m : WithBot ℕ) := hpure.2 C hC_mem
      have hC_dim : C.dim = m := by
        have hne : C.dimWithBot ≠ ⊥ := by rw [hC_dim_wb]; exact WithBot.coe_ne_bot
        have h1 := Standard.AnalyticGeometry.AnalyticGerms.dimWithBot_eq_coe_dim_of_ne_bot hne
        rw [hC_dim_wb] at h1
        exact (WithBot.coe_injective h1).symm
      have hkrull : ((m - 1 : ℕ) : WithBot ℕ) ≤ W.dimWithBot := by
        have h := Cited.analyticGerms_krull_principal hpure.1.1 (st.f_mem_maxIdeal hk1 hkd)
          (by rw [← hV_next_eq]; exact hW) hC_mem hWC
        rwa [hC_dim] at h
      have hlt_m : W.dimWithBot < (m : WithBot ℕ) := by
        have hW_lt_C : W < C := lt_of_le_of_ne hWC fun heq =>
          step2 C hC_mem (heq ▸ hW_le_f)
        have hdrop := Cited.analyticGerms_dim_lt_of_lt hC_mem.1 hW.1.1 hW_lt_C
        rwa [hC_dim_wb] at hdrop
      have hW_dim_ne : W.dimWithBot ≠ ⊥ :=
        (Cited.analyticGerms_irredComponents hW.1.1).2.2.2.2 hW.1.2.1
      rw [Standard.AnalyticGeometry.AnalyticGerms.dimWithBot_eq_coe_dim_of_ne_bot hW_dim_ne]
        at hkrull hlt_m ⊢
      have h1 : m - 1 ≤ W.dim := WithBot.coe_le_coe.mp hkrull
      have h2 : W.dim < m := WithBot.coe_lt_coe.mp hlt_m
      have heq_nat : W.dim = n - k := by omega
      rw [heq_nat]
    have hV_next_dim : V_next.dimWithBot = ((n - k : ℕ) : WithBot ℕ) := by
      rw [hdim_next_eq]
      apply le_antisymm
      · exact Finset.sup_le fun W hW => (hcomp_dim W (hfin_next.mem_toFinset.mp hW)).le
      · obtain ⟨W₀, hW₀⟩ := hfin_next_ne
        exact le_trans (hcomp_dim W₀ (hfin_next.mem_toFinset.mp hW₀)).symm.le
          (Finset.le_sup (f := SetGerm.dimWithBot) hW₀)
    exact ⟨⟨hV_next_ana, hV_next_dim⟩, hcomp_dim⟩
  -- Step 4: IsGenericSet (st.E k)
  have step4 : IsGenericSet (st.E k) := by
    let ψ : Gr (n + 1 - m) n ≃ₜ Gr k n :=
      (grHomeomorphCLE A₀.symm).trans (grHomeomorphCast hkm.symm)
    let E₁ : Set (Gr k n) := ψ '' U_gr
    have hE₁_open : IsOpen E₁ := ψ.isOpenMap U_gr hUgr_open
    have hE₁_dense : Dense E₁ := by
      rw [dense_iff_closure_eq]
      have h1 : Set.range ψ ⊆ closure E₁ := by
        rw [← Set.image_univ, ← hUgr_dense.closure_eq]
        exact image_closure_subset_closure_image ψ.continuous
      rw [ψ.surjective.range_eq] at h1
      exact Set.eq_univ_of_univ_subset h1
    have hE₁_gen : IsGenericSet E₁ := ⟨E₁, hE₁_open, hE₁_dense, Set.Subset.rfl⟩
    let E₂ : Set (Gr k n) :=
      {S : Gr k n | k < st.d → (S : Set (Cn n)) ∩ tangentCone (st.V (n - k)) = {(0 : Cn n)}}
    have hE₂_gen : IsGenericSet E₂ := by
      by_cases hklt : k < st.d
      · have hpure_next := step3 hklt
        have hnk_pos : 1 ≤ n - k := by dsimp [thm37Setting.d] at hklt; omega
        have h2n : 2 ≤ n := by omega
        let Y : Set (ProjCn n) := projOfSet (tangentCone (st.V (n - k)))
        have hY_alg : Standard.AnalyticGeometry.ProjectiveGeneric.IsProjectiveAlgebraicSet Y := by
          rw [Standard.AnalyticGeometry.ProjectiveGeneric.isProjectiveAlgebraicSet_iff_eval_rep_zero]
          exact Cited.tangentCone_isProjAlgSet hpure_next.1.1
        have hY_dim : Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y =
            ((n - k - 1 : ℕ) : WithBot ℕ) := by
          rw [projDimWithBot_eq_projGeneric_local]
          exact Cited.tangentCone_projDimWithBot hpure_next.1.1 hnk_pos hpure_next.1.2
        have hdim_lt : Standard.AnalyticGeometry.ProjectiveGeneric.projDimWithBot Y +
            ((k - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) := by
          rw [hY_dim]
          norm_cast
          omega
        obtain ⟨Z, hZ_prop, hZ_sub⟩ :=
          Cited.projectiveGeneric.1 hk1 (le_trans hkd hdn) hY_alg hdim_lt
        obtain ⟨hZc_open, hZc_dense⟩ :=
          isOpen_dense_compl_of_isProperZariskiClosed_local (le_trans hkd hdn) hZ_prop
        refine ⟨Zᶜ, hZc_open, hZc_dense, fun S hS _ => ?_⟩
        have hemp : projOfSet (S : Set (Cn n)) ∩ Y = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro y hy
          exact hS (hZ_sub ⟨y, hy⟩)
        exact (Standard.AnalyticGeometry.TangentCone.projOfSet_inter_eq_empty_iff_eq_zero_of_cone
          (fun c _ z hz => S.subspace.smul_mem c hz)
          (fun c _ z hz => smul_mem_tangentCone c hz)
          S.zero_mem
          (zero_mem_tangentCone_of_memBase hpure_next.1.memBase)).mp hemp
      · refine ⟨Set.univ, isOpen_univ, dense_univ, fun S _ h => absurd h hklt⟩
    refine (hE₁_gen.inter hE₂_gen).mono ?_
    rintro S ⟨⟨S₀, hS₀_Ugr, rfl⟩, hcone⟩
    obtain ⟨_, _, C_ch, a, ha_ball, rfl, hord⟩ := hUgr_prop S₀ hS₀_Ugr
    refine st.mem_E_of_chart hk1 hkd A₀ C_ch a hadmA₀ ha_ball ?_ (fun j => ?_) hcone
    · change (((planeChart hm_pos a).mapCLE A₀.symm).cast hkm.symm).mapCLE A₀ = _
      rw [← Gr.cast_mapCLE, Gr.mapCLE_mapCLE_symm]
    · exact hord j
  -- Step 5: For S ∈ E_k, branch ratios are finite and ≤ sliceContact = varietyContact
  have step5 : ∀ S ∈ st.E k,
      let S' : Gr (n + 1 - m) n := S.cast (by omega)
      holoSliceContact (q := m) f V S' = holoVarietyContact m f V ∧
      ∀ C ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents,
        ∀ γ : ℂ → Cn n, IsBranchParam C γ →
          branchContactRatio f.repFn γ < ⊤ ∧
          branchContactRatio f.repFn γ ≤ holoSliceContact (q := m) f V S' := by
    intro S hS S'
    obtain ⟨hadm_S, ⟨A, C, a, hadmA, ha_ball, hS_map, hord⟩, _⟩ :=
      (st.mem_E_iff hk1 hkd S).mp hS
    let V' : SetGerm0 n := V.mapCLE A
    let f' : Cn n → ℂ := f.repFn ∘ A.symm
    let U' : Set (Cn n) := A.symm ⁻¹' f.repDom
    have hU'_open : IsOpen U' := f.isOpen_repDom.preimage A.symm.continuous
    have h0_U' : (0 : Cn n) ∈ U' := by simpa [U'] using f.zero_mem_repDom
    have hf'_holo : DifferentiableOn ℂ f' U' :=
      f.differentiableOn_repFn.comp A.symm.differentiable.differentiableOn fun _ hw => hw
    have hf'_cd : ContDiffOn ℝ ∞ f' U' :=
      hf'_holo.contDiffOn_real hU'_open le_rfl
    have hf'_sm : SmoothNear f' 0 :=
      ⟨U', hU'_open, h0_U', hf'_cd⟩
    have hV'_var : V'.IsVarietyGerm m := by
      dsimp [V', V, m]
      exact ⟨SetGerm.isAnalyticGerm_mapCLE A hpure.1.1, by simp [hpure.1.2]⟩
    have hgv := (holo_generic_value hm_pos hm_le hV'_var hadmA hU'_open h0_U' hf'_holo).2.2 C
    have hinv_A : varietyContact m f' V' = holoVarietyContact m f V :=
      invariance.1 hm_pos hm_le hpure.1 f.smoothNear_repFn A
    have hS'_map : S'.mapCLE A = planeChart hm_pos a := by
      dsimp [S']
      rw [← Gr.cast_mapCLE, hS_map, Gr.cast_cast, Gr.cast_rfl]
    have hsc_eq_S' : sliceContact f' V' (planeChart hm_pos a) = holoSliceContact (q := m) f V S' := by
      change _ = sliceContact f.repFn V S'
      rw [← hS'_map]
      exact sliceContact_mapCLE_local A f.repFn V S'
    have hsc_val : sliceContact f' V' (planeChart hm_pos a) =
        ⨆ j : Fin C.P, ((chartBranchMin C f' j : ℕ∞) : ℝ≥0∞) / (C.e j : ℝ≥0∞) := by
      rw [sliceContact_prop31Chart C hf'_sm ha_ball]
      refine iSup_congr fun j => ?_
      have hj := hord j
      change ord (fun ζ : ℂ => f' (C.γ j (ζ, a))) = chartBranchMin C f' j at hj
      change ((ord (fun ζ : ℂ => f' (C.γ j (ζ, a))) : ℕ∞) : ℝ≥0∞) / (C.e j : ℝ≥0∞) = _
      rw [hj]
    have hsc_eq_vc : holoSliceContact (q := m) f V S' = holoVarietyContact m f V := by
      rw [← hsc_eq_S', hsc_val, hgv, hinv_A]
    refine ⟨hsc_eq_vc, fun B hB γ hγ => ?_⟩
    have hB_in_VS' : B ∈ (V ⊓ SetGerm.ofSet (S' : Set (Cn n))).irredComponents := hB
    have hB'_in : B.mapCLE A ∈ (V' ⊓ SetGerm.ofSet (planeChart hm_pos a : Set (Cn n))).irredComponents := by
      have hinf : V' ⊓ SetGerm.ofSet (planeChart hm_pos a : Set (Cn n)) =
          (V ⊓ SetGerm.ofSet (S' : Set (Cn n))).mapCLE A := by
        rw [SetGerm.mapCLE_inf, ← hS'_map, Gr.coe_mapCLE, SetGerm.mapCLE_ofSet]
      rw [hinf, SetGerm.mem_irredComponents_mapCLE_iff, SetGerm.mapCLE_symm_mapCLE]
      exact hB_in_VS'
    have hB'_in_range := hB'_in
    rw [C.irredComponents_eq a ha_ball] at hB'_in_range
    obtain ⟨j, hj_eq⟩ := hB'_in_range
    have hadm_a := C.admissible_slice a ha_ball
    have hB'_irred : (B.mapCLE A).IsIrreducibleAnalyticGerm := hB'_in.1
    have hB'_dim : (B.mapCLE A).dimWithBot = (1 : WithBot ℕ) := hadm_a.2.2 _ hB'_in
    have hγ' : IsBranchParam (B.mapCLE A) (A ∘ γ) := isBranchParam_comp_cle_local A hγ
    have hγj : IsBranchParam (B.mapCLE A) (fun ζ => C.γ j (ζ, a)) := by
      rw [← hj_eq]
      exact C.isBranchParam_γ ha_ball j
    have hratio : branchContactRatio f.repFn γ =
        branchContactRatio f' (fun ζ => C.γ j (ζ, a)) := by
      rw [← branchContactRatio_comp_cle_local A f.repFn hγ]
      exact reparam hB'_irred hB'_dim hγ' hγj hf'_sm
    have hle_sc : branchContactRatio f.repFn γ ≤ holoSliceContact (q := m) f V S' := by
      rw [hratio, ← hsc_eq_S', hsc_val]
      unfold branchContactRatio
      rw [C.ord_γ_eq ha_ball j]
      have hj := hord j
      change ord (fun ζ : ℂ => f' (C.γ j (ζ, a))) = chartBranchMin C f' j at hj
      change ((ord (fun ζ : ℂ => f' (C.γ j (ζ, a))) : ℕ∞) : ℝ≥0∞) / (C.e j : ℝ≥0∞) ≤ _
      rw [hj]
      exact le_iSup (fun j' : Fin C.P =>
        ((chartBranchMin C f' j' : ℕ∞) : ℝ≥0∞) / (C.e j' : ℝ≥0∞)) j
    have hlt_top : branchContactRatio f.repFn γ < ⊤ :=
      lt_of_le_of_lt (hle_sc.trans_eq hsc_eq_vc) step1
    exact ⟨hlt_top, hle_sc⟩
  exact ⟨step1, step2, step3, step4, step5⟩

end Helpers

/-- [c87:aux:W6-thm37-dims] Finiteness of contact, non-vanishing on components, purity of cut-out varieties, genericity of `E_k`, and slice-branch bounds in Theorem 3.7. -/
theorem thm37Dims {n q : ℕ} {I : Ideal (HoloGerm n)} (st : thm37Setting n q I)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ st.d) :
    holoVarietyContact (n + 1 - k) (st.f k) (st.V (n + 1 - k)) < ⊤ ∧
    (∀ C ∈ (st.V (n + 1 - k)).irredComponents, ¬ (C ≤ (st.f k).zeroGerm)) ∧
    (k < st.d → (st.V (n - k)).IsPureVarietyGerm (n - k)) ∧
    IsGenericSet (st.E k) ∧
    ∀ S ∈ st.E k,
      let S' : Gr (n + 1 - (n + 1 - k)) n := S.cast (by have := st.d_le_n; omega)
      holoSliceContact (q := n + 1 - k) (st.f k) (st.V (n + 1 - k)) S' =
        holoVarietyContact (n + 1 - k) (st.f k) (st.V (n + 1 - k)) ∧
      ∀ C ∈ (st.V (n + 1 - k) ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents,
        ∀ γ : ℂ → Cn n, IsBranchParam C γ →
          branchContactRatio (st.f k).repFn γ < ⊤ ∧
          branchContactRatio (st.f k).repFn γ ≤
            holoSliceContact (q := n + 1 - k) (st.f k) (st.V (n + 1 - k)) S' := by
  have hpure_all : ∀ j : ℕ, 1 ≤ j → j ≤ st.d →
      (st.V (n + 1 - j)).IsPureVarietyGerm (n + 1 - j) := by
    intro j
    induction j with
    | zero => intro h0; omega
    | succ j' ih =>
      intro _ hj'd
      rcases j' with _ | j''
      · have hsub : n + 1 - 1 = n := by have := st.one_le_n; omega
        rw [hsub]
        exact st.isPureVarietyGerm_V_self
      · have hj1 : 1 ≤ j'' + 1 := by omega
        have hj_le : j'' + 1 ≤ st.d := by omega
        have hj_lt : j'' + 1 < st.d := by omega
        have hp_prev := ih hj1 hj_le
        have hstep := (thm37Dims_of_pure st hj1 hj_le hp_prev).2.2.1 hj_lt
        have hsub : n + 1 - (j'' + 1 + 1) = n - (j'' + 1) := by omega
        rwa [hsub]
  exact thm37Dims_of_pure st hk1 hkd (hpure_all k hk1 hkd)

end Catlin.C87.W6
