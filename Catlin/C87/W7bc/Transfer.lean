import Catlin.C87.W7bc.ConstantOrder
import Catlin.C87.W7bc.JetTriangular
import Catlin.C87.W7bc.TowerLinks
import Catlin.C87.W7ba.Denominator
import Catlin.C87.W7ba.DeltaMonotone
import Catlin.C87.W7a2.Lem52
import Catlin.Cited.FaaDiBruno

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem listRecip_ge_inv_T_of_mem_GammaPrime {n q T : ℕ} (hT1 : 1 ≤ T)
    {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T) (j : Fin n) :
    (T : ℝ)⁻¹ ≤ listRecip n Λ j := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT1
  have hne : Λ ≠ [] := ne_nil_of_mem_GammaPrime hΛ
  have hlen_pos : 0 < Λ.length := _root_.List.length_pos_iff.mpr hne
  have hentry_bd : ∀ (k : ℕ) (hk : k < Λ.length), 0 < Λ[k]'hk ∧ Λ[k]'hk ≤ (T : ℝ) := by
    intro k hk
    refine ⟨entry_pos_of_mem_GammaPrime hΛ k hk, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hΛ.2.2.1 hk]
      exact_mod_cast hT1
    · exact (hΛ.2.2.2.1 k hk hk1).2
  by_cases hj : j.val < Λ.length
  · rw [listRecip_of_lt Λ hj]
    exact inv_anti₀ (hentry_bd j.val hj).1 (hentry_bd j.val hj).2
  · rw [listRecip_of_ge Λ hne (Nat.le_of_not_lt hj), _root_.List.getLast_eq_getElem]
    have hlast : Λ.length - 1 < Λ.length := Nat.sub_lt hlen_pos zero_lt_one
    exact inv_anti₀ (hentry_bd (Λ.length - 1) hlast).1 (hentry_bd (Λ.length - 1) hlast).2

private theorem midxAbs_le_sub_one_of_listWt_lt_one {n q T : ℕ} (hT1 : 1 ≤ T)
    {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T) {ν : Fin n → ℕ}
    (hwt : listWt Λ ν < 1) :
    midxAbs ν ≤ T - 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT1
  have hsum_le : ((midxAbs ν : ℕ) : ℝ) * (T : ℝ)⁻¹ ≤ listWt Λ ν := by
    unfold midxAbs listWt
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (listRecip_ge_inv_T_of_mem_GammaPrime hT1 hΛ j) (Nat.cast_nonneg _)
  have hlt_R : ((midxAbs ν : ℕ) : ℝ) < (T : ℝ) := by
    have hmul : ((midxAbs ν : ℕ) : ℝ) * (T : ℝ)⁻¹ < 1 := lt_of_le_of_lt hsum_le hwt
    have h := mul_lt_mul_of_pos_right hmul hT_pos
    rwa [mul_assoc, inv_mul_cancel₀ hT_pos.ne', mul_one, one_mul] at h
  have hlt_nat : midxAbs ν < T := by exact_mod_cast hlt_R
  omega

private theorem listRecip_ge_last_of_mem_GammaPrime {n q T : ℕ}
    {Λ_v : _root_.List ℝ} (_hΛ_v : Λ_v ∈ GammaPrime n q T) {lam_v1 : ℝ}
    (hΛ_v1 : Λ_v ++ [lam_v1] ∈ GammaPrime n q T) (j : Fin n) :
    lam_v1⁻¹ ≤ listRecip n (Λ_v ++ [lam_v1]) j := by
  have hne : Λ_v ++ [lam_v1] ≠ [] := by simp
  have hv_lt : Λ_v.length < (Λ_v ++ [lam_v1]).length := by simp
  have hlast_eq : (Λ_v ++ [lam_v1])[Λ_v.length]'hv_lt = lam_v1 := by
    simp [_root_.List.getElem_append_right le_rfl]
  by_cases hj : j.val < (Λ_v ++ [lam_v1]).length
  · rw [listRecip_of_lt (Λ_v ++ [lam_v1]) hj]
    have hpos : 0 < (Λ_v ++ [lam_v1])[j.val]'hj :=
      entry_pos_of_mem_GammaPrime hΛ_v1 j.val hj
    have hle : (Λ_v ++ [lam_v1])[j.val]'hj ≤ lam_v1 :=
      (mono_of_mem_GammaPrime hΛ_v1 hj hv_lt (Nat.lt_succ_iff.mp (by simpa using hj))).trans_eq hlast_eq
    exact inv_anti₀ hpos hle
  · rw [listRecip_of_ge (Λ_v ++ [lam_v1]) hne (Nat.le_of_not_lt hj),
      _root_.List.getLast_append_singleton]

private theorem listRecip_append_ge {n : ℕ} (Λ_v : _root_.List ℝ) (lam_v1 : ℝ)
    {m : Fin n} (hm : Λ_v.length ≤ m.val) :
    listRecip n (Λ_v ++ [lam_v1]) m = lam_v1⁻¹ := by
  have hne : Λ_v ++ [lam_v1] ≠ [] := by simp
  by_cases hmeq : m.val = Λ_v.length
  · have hm_lt : m.val < (Λ_v ++ [lam_v1]).length := by simp [hmeq]
    rw [listRecip_of_lt (Λ_v ++ [lam_v1]) hm_lt]
    simp [hmeq, _root_.List.getElem_append_right le_rfl]
  · have hm_ge : (Λ_v ++ [lam_v1]).length ≤ m.val := by simp; omega
    rw [listRecip_of_ge (Λ_v ++ [lam_v1]) hne hm_ge, _root_.List.getLast_append_singleton]

private theorem listRecip_append_lt {n : ℕ} (Λ_v : _root_.List ℝ) (lam_v1 : ℝ)
    {m : Fin n} (hm : m.val < Λ_v.length) :
    listRecip n (Λ_v ++ [lam_v1]) m = listRecip n Λ_v m := by
  have hm_lt : m.val < (Λ_v ++ [lam_v1]).length := by simp; omega
  rw [listRecip_of_lt (Λ_v ++ [lam_v1]) hm_lt, listRecip_of_lt Λ_v hm,
    _root_.List.getElem_append_left hm]

private theorem headWt_single_eq {n : ℕ} (Λ_v : _root_.List ℝ) (k : Fin n) :
    headWt Λ_v (Pi.single k 1 : Fin n → ℕ) =
      if k.val < Λ_v.length then listRecip n Λ_v k else 0 := by
  unfold headWt
  rw [Finset.sum_eq_single k]
  · by_cases hk : k.val < Λ_v.length
    · simp [hk, listRecip_of_lt Λ_v hk, div_eq_mul_inv]
    · simp [hk]
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hk_mem
    exact absurd (Finset.mem_univ k) hk_mem

private theorem headWt_nonneg {n : ℕ} {Λ : _root_.List ℝ}
    (hpos : ∀ (i : ℕ) (hi : i < Λ.length), 0 < Λ[i]'hi) (ν : Fin n → ℕ) :
    0 ≤ headWt Λ ν := by
  unfold headWt
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : i.val < Λ.length
  · simp only [hi, ↓reduceDIte]
    exact div_nonneg (Nat.cast_nonneg _) (hpos i.val hi).le
  · simp [hi]

private theorem list_prod_rpow_headWt {n : ℕ} (v : ℕ) (Λ_v : _root_.List ℝ) (hΛ_len : Λ_v.length = v)
    {γ : ℝ} (hγ : 0 < γ) (L : _root_.List ((Fin n → ℕ) × Fin n)) :
    (L.map fun x => if x.2.val < v then Real.rpow γ (listRecip n Λ_v x.2) else 1).prod =
      Real.rpow γ (headWt Λ_v (Catlin.Standard.Holomorphic.labelMidx L)) := by
  induction L with
  | nil => simp
  | cons x tail ih =>
    simp only [_root_.List.map_cons, _root_.List.prod_cons, ih,
      Catlin.Standard.Holomorphic.labelMidx_cons, headWt_add]
    rw [headWt_single_eq Λ_v x.2, hΛ_len]
    change (if x.2.val < v then γ ^ listRecip n Λ_v x.2 else 1) *
        γ ^ headWt Λ_v (Catlin.Standard.Holomorphic.labelMidx tail) =
      γ ^ ((if x.2.val < v then listRecip n Λ_v x.2 else 0) +
        headWt Λ_v (Catlin.Standard.Holomorphic.labelMidx tail))
    split_ifs with hx
    · exact (Real.rpow_add hγ _ _).symm
    · rw [zero_add, one_mul]

private theorem wirt_zero_fn_all {n : ℕ} (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) z = 0 := by
  have h := congrFun (wirt_const_mul α β (0 : ℂ) (fun _ : Cn n => (1 : ℂ))) z
  simpa using h

private theorem wirt_const_of_pos {n : ℕ} (c : ℂ) {α β : Fin n → ℕ}
    (hpos : 1 ≤ midxAbs α + midxAbs β) (z : Cn n) :
    wirt α β (fun _ : Cn n => c) z = 0 := by
  by_cases hα : α ≠ 0
  · have hex : ∃ j : Fin n, α j ≠ 0 := not_forall.mp fun h => hα (funext h)
    obtain ⟨j, hj⟩ := hex
    let α' : Fin n → ℕ := fun i => if i = j then α i - 1 else α i
    have hαeq : α = α' + Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij; simp only [α', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
      · simp [α', hij]
    rw [hαeq, ← wirt_dz_on j α' β (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ => c) Set.univ)
      isOpen_univ (by simp) (Set.mem_univ z)]
    have hev : dz j (fun _ : Cn n => c) =ᶠ[nhds z] (0 : Cn n → ℂ) :=
      Filter.Eventually.of_forall fun y => dz_const j c y
    rw [wirt_congr_of_eventuallyEq α' β hev]
    exact wirt_zero_fn_all α' β z
  · push Not at hα
    have hβ : β ≠ 0 := by
      intro hβ0
      simp [hα, hβ0] at hpos
    have hex : ∃ j : Fin n, β j ≠ 0 := not_forall.mp fun h => hβ (funext h)
    obtain ⟨j, hj⟩ := hex
    let β' : Fin n → ℕ := fun i => if i = j then β i - 1 else β i
    have hβeq : β = β' + Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij; simp only [β', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
      · simp [β', hij]
    rw [hβeq, ← wirt_dzbar_on j α β' (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ => c) Set.univ)
      isOpen_univ (by simp) (Set.mem_univ z)]
    have hev : dzbar j (fun _ : Cn n => c) =ᶠ[nhds z] (0 : Cn n → ℂ) :=
      Filter.Eventually.of_forall fun y => dzbar_const j c y
    rw [wirt_congr_of_eventuallyEq α β' hev]
    exact wirt_zero_fn_all α β' z

private theorem wirt_coord_eq {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (fun w : Cn n => w k) z =
      if β = 0 then
        if α = 0 then z k
        else if α = Pi.single k 1 then 1 else 0
      else 0 := by
  have hhol : DifferentiableOn ℂ (fun w : Cn n => w k) Set.univ :=
    (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable.differentiableOn
  by_cases hβ : β = 0
  · subst hβ
    simp only [↓reduceIte]
    by_cases hα : α = 0
    · subst hα; simp
    · simp only [hα, ↓reduceIte]
      have hex : ∃ j : Fin n, α j ≠ 0 := not_forall.mp fun h => hα (funext h)
      obtain ⟨j, hj⟩ := hex
      let α' : Fin n → ℕ := fun i => if i = j then α i - 1 else α i
      have hαeq : α = α' + Pi.single j 1 := by
        funext i
        by_cases hij : i = j
        · subst hij; simp only [α', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
        · simp [α', hij]
      rw [hαeq, ← wirt_dz_on j α' 0 (hhol.contDiffOn_real isOpen_univ le_rfl) isOpen_univ
        (by simp) (Set.mem_univ z)]
      have hev : dz j (fun w : Cn n => w k) =ᶠ[nhds z] (fun _ => if k = j then (1 : ℂ) else 0) :=
        Filter.Eventually.of_forall fun y => dz_coord j k y
      rw [wirt_congr_of_eventuallyEq α' 0 hev]
      by_cases hα' : α' = 0
      · have hα_single : α = Pi.single j 1 := by rw [hαeq, hα', zero_add]
        have hcond : (α = Pi.single k 1) ↔ k = j := by
          rw [hα_single]
          constructor
          · intro h
            have := congrFun h k
            by_cases hkj : k = j
            · exact hkj
            · simp [hkj] at this
          · rintro rfl; rfl
        rw [hα']
        simp only [wirt_zero]
        split_ifs <;> simp_all
      · have hpos : 1 ≤ midxAbs α' + midxAbs (0 : Fin n → ℕ) := by
          have : ∃ l : Fin n, α' l ≠ 0 := not_forall.mp fun h => hα' (funext h)
          obtain ⟨l, hl⟩ := this
          have hle : α' l ≤ midxAbs α' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          omega
        rw [wirt_const_of_pos _ hpos z]
        have hne : α ≠ Pi.single k 1 := by
          intro h
          have h1 : midxAbs α = 1 := by rw [h]; simp [midxAbs]
          have h2 : midxAbs α = midxAbs α' + 1 := by
            rw [hαeq]; simp [midxAbs, Finset.sum_add_distrib]
          have h3 : midxAbs α' = 0 := by omega
          apply hα'
          funext l
          have hle : α' l ≤ midxAbs α' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          exact Nat.eq_zero_of_le_zero (hle.trans_eq h3)
        rw [← hαeq, ite_eq_right_iff.mpr fun h => absurd h hne]
  · simp only [hβ, ↓reduceIte]
    rw [Catlin.Standard.Holomorphic.wirt_split α β (fun w : Cn n => w k)]
    have hev : wirt 0 β (fun w : Cn n => w k) =ᶠ[nhds z] (0 : Cn n → ℂ) :=
      Filter.Eventually.of_forall fun y =>
        Catlin.Standard.Holomorphic.wirt_zero_holomorphic isOpen_univ hhol hβ (Set.mem_univ y)
    rw [wirt_congr_of_eventuallyEq α 0 hev]
    exact wirt_zero_fn_all α 0 z

private theorem wirt_conj_coord_eq {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (fun w : Cn n => conj (w k)) z =
      if α = 0 then
        if β = 0 then conj (z k)
        else if β = Pi.single k 1 then 1 else 0
      else 0 := by
  have hcd : ContDiffOn ℝ ∞ (fun w : Cn n => w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  rw [wirt_conj_on α β hcd isOpen_univ (by simp) (Set.mem_univ z), wirt_coord_eq]
  split_ifs <;> simp

private theorem wirt_normSq_coord_eq {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) z =
      wirt α 0 (fun w : Cn n => w k) z * wirt 0 β (fun w : Cn n => conj (w k)) z := by
  have heq : (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) =
      (fun w => w k) * (fun w => conj (w k)) := funext fun w => by
    have h := Complex.mul_conj (w k)
    rw [Complex.normSq_eq_norm_sq] at h
    simpa using h.symm
  have hcd1 : ContDiffOn ℝ ∞ (fun w : Cn n => w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  have hcd2 : ContDiffOn ℝ ∞ (fun w : Cn n => conj (w k)) Set.univ :=
    Complex.conjCLE.contDiff.comp_contDiffOn hcd1
  rw [heq, wirt_mul_on α β hcd1 hcd2 isOpen_univ (by simp) (Set.mem_univ z)]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single (0 : Fin n → ℕ)]
    · simp [midxChoose]
    · intro ν _ hν
      have h1 : wirt α ν (fun w : Cn n => w k) z = 0 := by
        rw [wirt_coord_eq]; simp [hν]
      simp [h1]
    · intro hmem; exact (hmem (Finset.mem_Iic.mpr (fun _ => Nat.zero_le _))).elim
  · intro μ hμ hμα
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hle : μ ≤ α := Finset.mem_Iic.mp hμ
    have hsub_ne : α - μ ≠ 0 := by
      intro h0
      apply hμα
      funext l
      have h1 : α l - μ l = 0 := congrFun h0 l
      have h2 : μ l ≤ α l := hle l
      omega
    have h2 : wirt (α - μ) (β - ν) (fun w : Cn n => conj (w k)) z = 0 := by
      rw [wirt_conj_coord_eq]; simp [hsub_ne]
    simp [h2]
  · intro hmem; exact (hmem (Finset.mem_Iic.mpr le_rfl)).elim

private theorem wirt_two_re_at_zero {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    wirt α β (fun w : Cn n => 2 * ((w k).re : ℂ)) 0 =
      (if β = 0 then (if α = Pi.single k 1 then 1 else 0) else 0) +
      (if α = 0 then (if β = Pi.single k 1 then 1 else 0) else 0) := by
  have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) =
      (fun w => w k) + (fun w => conj (w k)) := funext fun w => by
    apply Complex.ext <;> (simp [Complex.ofReal_re, Complex.ofReal_im]; try ring)
  have hcd1 : ContDiffOn ℝ ∞ (fun w : Cn n => w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  have hcd2 : ContDiffOn ℝ ∞ (fun w : Cn n => conj (w k)) Set.univ :=
    Complex.conjCLE.contDiff.comp_contDiffOn hcd1
  rw [heq, wirt_add_on α β hcd1 hcd2 isOpen_univ (by simp) (Set.mem_univ 0),
    wirt_coord_eq, wirt_conj_coord_eq]
  have hne : (Pi.single k 1 : Fin n → ℕ) ≠ 0 := fun h => by
    have := congrFun h k
    simp at this
  by_cases hα0 : α = 0 <;> by_cases hβ0 : β = 0 <;> simp [hα0, hβ0, hne.symm]

private theorem wirt_normSq_at_zero {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    wirt α β (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) 0 =
      (if α = Pi.single k 1 then 1 else 0) * (if β = Pi.single k 1 then 1 else 0) := by
  rw [wirt_normSq_coord_eq, wirt_coord_eq, wirt_conj_coord_eq]
  have hne : (Pi.single k 1 : Fin n → ℕ) ≠ 0 := fun h => by
    have := congrFun h k
    simp at this
  by_cases hα0 : α = 0 <;> by_cases hβ0 : β = 0 <;> simp [hα0, hβ0, hne.symm]

private theorem norm_jetCoeff_le_toSeq_of_headWt_lt_one {n : ℕ} {R : ℝ} (hR1 : 1 < R)
    {S_pt : StandingData n} {P P' : ConstPackage} {p v : ℕ}
    (pre : PreTrackedNoIvX R S_pt P p v) (hdom : P.Dominates P')
    {α β : Fin n → ℕ} (hwt : headWt pre.Λ (α + β) < 1)
    (hdeg : midxAbs α + midxAbs β ≤ S_pt.T) :
    ‖jetCoeff (pre.rSys ⟨0, S_pt.n_pos⟩) α β‖ ≤ P'.toSeq S_pt.T := by
  let r1 := pre.rSys ⟨0, S_pt.n_pos⟩
  let qfn1 : Cn n → ℂ := fun w => 2 * ((w ⟨0, S_pt.n_pos⟩).re : ℂ)
  let qterm : Fin n → Cn n → ℂ := fun k w =>
    if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0
  let qfn2 : Cn n → ℂ := fun w => ∑ k : Fin n, qterm k w
  have hq1_cd : ContDiffOn ℝ ∞ qfn1 Set.univ := by
    have heq : qfn1 = (fun w : Cn n => w ⟨0, S_pt.n_pos⟩) +
        (fun w : Cn n => conj (w ⟨0, S_pt.n_pos⟩)) :=
      funext fun w => by
        apply Complex.ext <;> (simp [qfn1, Complex.ofReal_re, Complex.ofReal_im]; try ring)
    rw [heq]
    exact (((EuclideanSpace.proj ⟨0, S_pt.n_pos⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
      (Complex.conjCLE.contDiff.comp
        ((EuclideanSpace.proj ⟨0, S_pt.n_pos⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
  have hqt_cd : ∀ k : Fin n, ContDiffOn ℝ ∞ (qterm k) Set.univ := fun k => by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · have heq : qterm k = (fun w : Cn n => w k) * (fun w : Cn n => conj (w k)) :=
        funext fun w => by
          simp only [qterm, hk]
          have h := Complex.mul_conj (w k)
          rw [Complex.normSq_eq_norm_sq] at h
          simpa using h.symm
      rw [heq]
      exact (((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.mul
        (Complex.conjCLE.contDiff.comp
          ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
    · have heq : qterm k = fun _ => 0 := funext fun w => by simp [qterm, hk]
      rw [heq]; exact contDiffOn_const
  have hq2_cd : ContDiffOn ℝ ∞ qfn2 Set.univ := ContDiffOn.sum fun k _ => hqt_cd k
  have hR1_cd : ContDiffOn ℝ ∞ (cplx pre.R₁) (polydiscR n R) := pre.cl_v_smooth.cplx
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have h0_R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR hR_pos
  have hev : cplx r1 =ᶠ[nhds 0] (fun w => qfn1 w + qfn2 w) + cplx pre.R₁ := by
    filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
    change ((pre.rSys ⟨0, S_pt.n_pos⟩ w : ℝ) : ℂ) = qfn1 w + qfn2 w + (pre.R₁ w : ℂ)
    rw [pre.cl_v_eq w hw]
    push_cast
    simp only [qfn1, qfn2, qterm]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)) rfl
    split_ifs <;> simp
  have hpos_entries : ∀ (i : ℕ) (hi : i < pre.Λ.length), 0 < pre.Λ[i]'hi :=
    fun i hi => entry_pos_of_mem_GammaPrime pre.cl_i_mem i hi
  have h_le_headWt : ∀ (k : Fin n) (hk : k.val < pre.Λ.length),
      (((α + β) k : ℕ) : ℝ) / pre.Λ[k.val]'hk ≤ headWt pre.Λ (α + β) := by
    intro k hk
    unfold headWt
    have hnn : ∀ j : Fin n, 0 ≤ if h : j.val < pre.Λ.length then (((α + β) j : ℕ) : ℝ) / pre.Λ[j.val] else 0 := by
      intro j
      by_cases hj : j.val < pre.Λ.length
      · simp only [hj, ↓reduceDIte]
        exact div_nonneg (Nat.cast_nonneg _) (hpos_entries j.val hj).le
      · simp [hj]
    have hmem := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ k)
    simp only [hk, ↓reduceDIte] at hmem
    exact hmem
  have h0_len : (⟨0, S_pt.n_pos⟩ : Fin n).val < pre.Λ.length := by
    have hpv := pre.hpv
    change 0 < pre.Λ.length
    rw [pre.cl_i_len]
    omega
  have h0_eq0 : α ⟨0, S_pt.n_pos⟩ = 0 ∧ β ⟨0, S_pt.n_pos⟩ = 0 := by
    have hle := h_le_headWt ⟨0, S_pt.n_pos⟩ h0_len
    rw [pre.cl_i_mem.2.2.1 h0_len, div_one] at hle
    have hlt1 : (((α + β) ⟨0, S_pt.n_pos⟩ : ℕ) : ℝ) < 1 := lt_of_le_of_lt hle hwt
    have hlt1_nat : (α + β) ⟨0, S_pt.n_pos⟩ < 1 := by exact_mod_cast hlt1
    simp only [Pi.add_apply] at hlt1_nat
    omega
  have hq1_zero : wirt α β qfn1 0 = 0 := by
    have hneα : α ≠ Pi.single ⟨0, S_pt.n_pos⟩ 1 := fun h => by
      have := congrFun h ⟨0, S_pt.n_pos⟩
      simp [h0_eq0.1] at this
    have hneβ : β ≠ Pi.single ⟨0, S_pt.n_pos⟩ 1 := fun h => by
      have := congrFun h ⟨0, S_pt.n_pos⟩
      simp [h0_eq0.2] at this
    simp [qfn1, wirt_two_re_at_zero, hneα, hneβ]
  have hq2_zero : (∑ k : Fin n, wirt α β (qterm k) 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · have hqeq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
      rw [hqeq, wirt_normSq_at_zero]
      by_cases hboth : α = Pi.single k 1 ∧ β = Pi.single k 1
      · exfalso
        have hk_len : k.val < pre.Λ.length := by
          have hpv := pre.hpv
          rw [pre.cl_i_len]
          omega
        have hle := h_le_headWt k hk_len
        rw [pre.cl_i_two k.val hk_len hk.1 hk.2] at hle
        have h2 : (α + β) k = 2 := by simp [hboth.1, hboth.2]
        rw [h2] at hle
        norm_num at hle
        linarith
      · by_cases hαk : α = Pi.single k 1
        · have hβk : β ≠ Pi.single k 1 := fun h => hboth ⟨hαk, h⟩
          simp [hαk, hβk]
        · simp [hαk]
    · have hqeq : qterm k = (0 : Cn n → ℂ) := funext fun w => by simp [qterm, hk]
      rw [hqeq]; exact wirt_zero_fn_all α β 0
  have hwirt_eq : jetCoeff r1 α β = wirt α β (cplx pre.R₁) 0 := by
    change wirt α β (cplx r1) 0 = wirt α β (cplx pre.R₁) 0
    have hq12_eq : (fun w => qfn1 w + qfn2 w) = qfn1 + qfn2 := rfl
    rw [wirt_congr_of_eventuallyEq α β hev,
      wirt_add_on α β ((hq1_cd.mono (Set.subset_univ _)).add (hq2_cd.mono (Set.subset_univ _)))
        hR1_cd (isOpen_polydiscR R) (by simp) h0_R,
      hq12_eq, wirt_add_on α β hq1_cd hq2_cd isOpen_univ (by simp) (Set.mem_univ 0),
      wirt_sum_on α β Finset.univ (fun k _ => hqt_cd k) isOpen_univ (by simp) (Set.mem_univ 0),
      hq1_zero, hq2_zero, add_zero, zero_add]
  rw [hwirt_eq]
  have h1 := pre.cl_v_d α β 0 h0_R
  have h2 := hdom.B_dom.C_le (midxAbs α + midxAbs β)
  have h3 := P'.dominatedBySeq_toSeq.C_le (midxAbs α + midxAbs β)
  have h4 := P'.isPackageSeq_toSeq.1 hdeg
  exact h1.trans (h2.trans (h3.trans h4))

/-- [c87:aux:W7b-transfer] If along a retained tower link `ℬ̃_v` satisfies subweight clause `(x)` while `ℬ̃_{v+1}` violates `(x)` at `Λ_{v+1}`, then below the Stage-7 threshold `δ_{\mathrm{tr}}` every minimizer `λ^{\min}` of `D^{(T)}_{v+1}(δ(Λ_{v+1}))` for `ℬ̃_v` satisfies `λ^{\min} < λ_{v+1}`. -/
theorem transfer :
    ∃ (C_jet : ℕ → ℕ → ℝ → ℝ → ℝ) (N_fdb : ℕ → ℕ → ℝ),
      (∀ n T Ctow_next C_E_star, 0 < C_jet n T Ctow_next C_E_star) ∧
      (∀ n T, 1 ≤ N_fdb n T) ∧
      ∀ {n : ℕ} {S : standing n} (st6 : ConstantOrderUpToStage6 S)
        {g : ℕ}, g < S.NGammaVal →
        let C_val : ℝ := C_jet n S.T (st6.Ctow (g + 1)) st6.C_E_star
        let c1_flat : ℝ := st6.κ_star / (C_val ^ S.T * (N_fdb n S.T) ^ 2)
        let K_T : ℝ := (st6.KStar (g + 1)).toSeq S.T
        ∀ {δ_tr : ℝ}, 0 < δ_tr →
          Real.rpow δ_tr (((S.T : ℝ) ^ n)⁻¹) < c1_flat →
          c1_flat⁻¹ * max 1 K_T * Real.rpow δ_tr (((S.T : ℝ) ^ n)⁻¹ / 6) < 1 →
          ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
            δ₀ ≤ δ_tr →
            st6.Ctow (g + 1) * δ₀ ^ 2 ≤ 1 / (4 * ((S.NGammaVal : ℝ) + 1)) →
            st6.C_E_star * Real.rpow δ₀ (1 / (S.T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 3) →
            ∀ {z₀' : Cn n} (hz₀V : z₀' ∈ st6.V) (hz₀f : z₀' ∈ frontier S.Ω)
              {Λ_d : _root_.List ℝ}
              (T₀ : Tower (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f) g
                (st6.KStar g) (st6.Ctow g) st6.C_E_star st6.κ_star Λ_d)
              {z' : Cn n} (hz'V : z' ∈ st6.V) (hz'f : z' ∈ frontier S.Ω),
              ‖z' - z₀'‖ <
                Real.rpow ((st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f).delta
                  (seqPlus S.T Λ_d)) (1 / 2) →
              ∀ (idx : Fin (n - S.q)) {η : ℝ}
                (ren_v : RenStepCoreOut
                  (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
                  (towerRg S.NGammaVal (g + 1)) (st6.ops.Fren (st6.KStar g))
                  (T₀.sys idx.castSucc) ((T₀.sys idx.castSucc).ψInv z') (st6.C_ren_g g) η)
                (ren_succ : RenStepCoreOut
                  (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
                  (towerRg S.NGammaVal (g + 1)) (st6.ops.Fren (st6.KStar g))
                  (T₀.sys idx.succ) ((T₀.sys idx.succ).ψInv z') (st6.C_ren_g g) η),
                ren_v.pre.SatisfiesX →
                ¬ ren_succ.pre.SatisfiesX →
                IsTowerLinkTW2 S.NGammaVal S.T (g + 1) (idx.val + 1)
                  (st6.Ctow (g + 1)) st6.C_E_star st6.κ_star (Λ_d.take (idx.val + 1))
                  ren_v.pre.ψ ren_succ.pre.ψ
                  (ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ) (T₀.E idx) (T₀.E_inv idx)
                  (T₀.Θ_L idx ∘ ren_v.Θ) (ren_v.ΘInv ∘ T₀.Θ_L_inv idx)
                  (T₀.Θ_R idx ∘ ren_succ.Θ) (ren_succ.ΘInv ∘ T₀.Θ_R_inv idx)
                  (T₀.γ idx) (T₀.κ idx) →
                IsTowerLinkTW3 (towerRg S.NGammaVal (g + 1)) (T₀.rank idx.castSucc) (idx.val + 1)
                  (Λ_d.take (idx.val + 1)) ren_v.pre.rSys ren_succ.pre.rSys
                  ren_v.pre.Pi ren_succ.pre.Pi
                  (ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ) (T₀.γ idx) (T₀.κ idx) →
                let Λ_v : _root_.List ℝ := ren_v.pre.Λ
                let r1_tilde : Cn n → ℝ := ren_v.pre.rSys ⟨0, S.n_pos⟩
                let d_scale : ℝ :=
                  (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f).delta ((T₀.sys idx.succ).Λ)
                let lam_v1 : ℝ :=
                  Λ_d[idx.val + 1]'(by rw [T₀.hΛ_d_len]; exact Nat.succ_lt_succ idx.isLt)
                (PsetT n S.T Λ_v r1_tilde).Nonempty ∧
                (∀ lam_min : ℝ,
                  envelopeT S.T Λ_v r1_tilde d_scale = tauT S.T Λ_v r1_tilde lam_min d_scale →
                  lam_min < lam_v1) ∧
                (∀ α β : Fin n → ℕ,
                  (α, β) ∈ PsetT n S.T Λ_v r1_tilde →
                  envelopeT S.T Λ_v r1_tilde d_scale =
                    ENNReal.ofReal (thetaPair Λ_v r1_tilde d_scale α β) →
                  pairWeight Λ_v α β < lam_v1) := by
  obtain ⟨C_jt, _, h_jt⟩ := jetTriangular
  refine ⟨fun n T Ctow_next C_E_star => max 1 (C_jt n T Ctow_next C_E_star),
    fun n T => (Catlin.Cited.faaDiBrunoBound n T : ℝ), ?_, ?_, ?_⟩
  · intro n T Ctow_next C_E_star
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · intro n T
    exact Nat.one_le_cast.mpr (Catlin.Cited.one_le_faaDiBrunoBound n T)
  intro n S st6 g hg C_val c1_flat K_T δ_tr hδ_tr_pos htr1 htr2
    δ₀ hδ₀_pos hδ₀_lt hδ₀_le_tr hCtow_δ hCE_δ z₀' hz₀V hz₀f Λ_d T₀ z' hz'V hz'f hdist
    idx η ren_v ren_succ hsatX_v hviol_succ htw2 htw3
  dsimp only
  let S_pt := st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f
  let S'_pt := st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f
  let N : ℕ := S.NGammaVal
  let v : ℕ := idx.val + 1
  let R_next : ℝ := towerRg N (g + 1)
  let K_map : Cn n → Cn n := ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ
  let Λ_v : _root_.List ℝ := ren_v.pre.Λ
  let Λ_v1 : _root_.List ℝ := ren_succ.pre.Λ
  let r1_tilde : Cn n → ℝ := ren_v.pre.rSys ⟨0, S.n_pos⟩
  let f_succ : Cn n → ℝ := ren_succ.pre.rSys ⟨0, S.n_pos⟩
  let d_scale : ℝ := S'_pt.delta ((T₀.sys idx.succ).Λ)
  let lam_v1 : ℝ :=
    Λ_d[idx.val + 1]'(by rw [T₀.hΛ_d_len]; exact Nat.succ_lt_succ idx.isLt)
  let γ : ℝ := T₀.γ idx
  let κ : ℝ := T₀.κ idx
  let c1 : ℝ := κ / (C_val ^ S.T * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2))
  have hv_lt_n : v < n := by
    have := S.one_le_q
    have := idx.isLt
    omega
  have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
  have hR_gt_one : 1 < R_next := one_lt_towerRg hg1_le
  have hR_pos : 0 < R_next := zero_lt_one.trans hR_gt_one
  have h0_R : (0 : Cn n) ∈ polydiscR n R_next := zero_mem_polydiscR hR_pos
  have hΛ_len : Λ_d.length = n - S.q + 1 := T₀.hΛ_d_len
  have hΛ_v_eq : Λ_v = Λ_d.take v := by
    change ren_v.pre.Λ = Λ_d.take (idx.val + 1)
    rw [ren_v.pre_Λ, T₀.tw1_multitype idx.castSucc, Fin.val_castSucc]
  have hΛ_v_len : Λ_v.length = v := ren_v.pre.cl_i_len
  have hΛ_v_mem : Λ_v ∈ GammaPrime n S.q S.T := ren_v.pre.cl_i_mem
  have hΛ_v1_eq_take : Λ_v1 = Λ_d.take (v + 1) := by
    change ren_succ.pre.Λ = Λ_d.take (idx.val + 1 + 1)
    rw [ren_succ.pre_Λ, T₀.tw1_multitype idx.succ, Fin.val_succ]
  have hΛ_v1_eq_app : Λ_v1 = Λ_v ++ [lam_v1] := by
    rw [hΛ_v1_eq_take, hΛ_v_eq]
    exact (_root_.List.take_append_getElem (by rw [hΛ_len]; exact Nat.succ_lt_succ idx.isLt)).symm
  have hΛ_v1_mem : Λ_v1 ∈ GammaPrime n S.q S.T := ren_succ.pre.cl_i_mem
  have hγ_pos : 0 < γ := htw2.γ_mem.1
  have hγ_lt : γ < 1 := htw2.γ_mem.2
  have hκ_pos : 0 < κ := lt_of_lt_of_le (st6.ops.κ_star_mem_Ioc S).1 htw2.κ_mem.1
  have hκ_le : κ ≤ 1 := htw2.κ_mem.2
  have hC_ge1 : 1 ≤ C_val := le_max_left _ _
  have hC_jt_le : C_jt n S.T (st6.Ctow (g + 1)) st6.C_E_star ≤ C_val := le_max_right _ _
  have hN_ge1 : (1 : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) :=
    Nat.one_le_cast.mpr (Catlin.Cited.one_le_faaDiBrunoBound n S.T)
  have hc1_flat_pos : 0 < c1_flat := by
    have hκs := (st6.ops.κ_star_mem_Ioc S).1
    have hden : 0 < C_val ^ S.T * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2) := by positivity
    exact div_pos hκs hden
  have hc1_pos : 0 < c1 := by
    have hden : 0 < C_val ^ S.T * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2) := by positivity
    exact div_pos hκ_pos hden
  have hc1_le1 : c1 ≤ 1 := by
    have h1 : (1 : ℝ) ≤ C_val ^ S.T := one_le_pow₀ hC_ge1
    have h2 : (1 : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 := one_le_pow₀ hN_ge1
    have hden_ge1 : 1 ≤ C_val ^ S.T * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2) := by nlinarith
    exact (div_le_one (by positivity)).mpr (hκ_le.trans hden_ge1)
  have hd_pos : 0 < d_scale := S'_pt.delta_pos _
  have hd_le_δ₀ : d_scale ≤ δ₀ := S'_pt.delta_le_δ₀ _
  have hd_lt1 : d_scale < 1 := lt_of_le_of_lt hd_le_δ₀ hδ₀_lt
  have hd_le_tr : d_scale ≤ δ_tr := hd_le_δ₀.trans hδ₀_le_tr
  have hr1_zero : r1_tilde 0 = 0 := by
    change ren_v.pre.rSys ⟨0, S.n_pos⟩ 0 = 0
    rw [ren_v.pre.cl_ii_r1 0 h0_R, ren_v.pre.cl_ii_origin, S'_pt.r_z₀'_eq_zero, mul_zero]
  have hf_succ_zero : f_succ 0 = 0 := by
    change ren_succ.pre.rSys ⟨0, S.n_pos⟩ 0 = 0
    rw [ren_succ.pre.cl_ii_r1 0 h0_R, ren_succ.pre.cl_ii_origin, S'_pt.r_z₀'_eq_zero, mul_zero]
  have hjt := h_jt st6 hg hδ₀_pos hδ₀_lt hCtow_δ hCE_δ hz₀V hz₀f T₀ hz'V hz'f hdist
    idx ren_v ren_succ htw2 htw3
  dsimp only at hjt
  -- Step 1: Extract violating multi-index `(α_tilde, β_tilde)` for `ren_succ` with `w_tilde < 1` and `|α_tilde + β_tilde| ≤ T - 1`.
  have step1 :
      ∃ α_tilde β_tilde : Fin n → ℕ,
        listWt Λ_v1 (α_tilde + β_tilde) < 1 ∧
        Real.rpow d_scale ((1 - listWt Λ_v1 (α_tilde + β_tilde)) / 2) <
          ‖wirt α_tilde β_tilde (cplx f_succ) 0‖ ∧
        1 ≤ midxAbs α_tilde + midxAbs β_tilde ∧
        midxAbs α_tilde + midxAbs β_tilde ≤ S.T - 1 := by
    unfold PreTrackedNoIvX.SatisfiesX at hviol_succ
    push Not at hviol_succ
    rcases hviol_succ with ⟨α_tilde, β_tilde, hw_lt, hnorm_gt⟩
    have hCx : (st6.ops.Fren (st6.KStar g)).B.C_x = 1 := (st6.ops.Fren (st6.KStar g)).hCx
    have hdel_eq : S'_pt.delta ren_succ.pre.Λ = d_scale := by
      change S'_pt.delta ren_succ.pre.Λ = S'_pt.delta (T₀.sys idx.succ).Λ
      rw [ren_succ.pre_Λ]
    rw [hCx, one_mul, hdel_eq] at hnorm_gt
    have hdeg_ge1 : 1 ≤ midxAbs α_tilde + midxAbs β_tilde := by
      by_contra hlt
      have h0 : midxAbs α_tilde + midxAbs β_tilde = 0 := by omega
      have hα0 : α_tilde = 0 := by
        funext j
        have hj : α_tilde j ≤ midxAbs α_tilde :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change α_tilde j = 0; omega
      have hβ0 : β_tilde = 0 := by
        funext j
        have hj : β_tilde j ≤ midxAbs β_tilde :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change β_tilde j = 0; omega
      rw [hα0, hβ0, wirt_zero] at hnorm_gt
      change Real.rpow d_scale _ < ‖((f_succ 0 : ℝ) : ℂ)‖ at hnorm_gt
      rw [hf_succ_zero] at hnorm_gt
      simp only [Complex.ofReal_zero, norm_zero] at hnorm_gt
      exact absurd hnorm_gt (not_lt_of_gt (Real.rpow_pos_of_pos hd_pos _))
    have hdeg_le : midxAbs α_tilde + midxAbs β_tilde ≤ S.T - 1 := by
      have hsum_eq : midxAbs (α_tilde + β_tilde) = midxAbs α_tilde + midxAbs β_tilde := by
        simp [midxAbs, Finset.sum_add_distrib]
      rw [← hsum_eq]
      exact midxAbs_le_sub_one_of_listWt_lt_one S.one_le_T hΛ_v1_mem hw_lt
    exact ⟨α_tilde, β_tilde, hw_lt, hnorm_gt, hdeg_ge1, hdeg_le⟩
  obtain ⟨α_tilde, β_tilde, hw_tilde, hnorm_tilde, hdeg_ge1, hdeg_le⟩ := step1
  let w_tilde : ℝ := listWt Λ_v1 (α_tilde + β_tilde)
  -- Step 2: Expand `D^{α_tilde} D̄^{β_tilde} f_{v+1}(0)` via Faà di Bruno and `K_map`.
  have step2 :
      wirt α_tilde β_tilde (cplx f_succ) 0 =
        ((γ * κ : ℂ)⁻¹) *
          ∑ t ∈ Catlin.Cited.faaTerms n n α_tilde β_tilde,
            (t.coeff : ℂ) * wirt t.α t.β (cplx r1_tilde) 0 *
              t.holProd K_map 0 * t.antiProd K_map 0 ∧
      (Catlin.Cited.faaTerms n n α_tilde β_tilde).card ≤ Catlin.Cited.faaDiBrunoBound n S.T ∧
      ∀ t ∈ Catlin.Cited.faaTerms n n α_tilde β_tilde,
        t.coeff ≤ Catlin.Cited.faaDiBrunoBound n S.T := by
    have hX_hol : Differentiable ℂ (T₀.E idx ∘ (T₀.Θ_R idx ∘ ren_succ.Θ)) :=
      htw2.E_poly.differentiable.comp htw2.Θ_R_poly.differentiable
    have hK_hol : Differentiable ℂ K_map := by
      have hKf : K_map = (ren_v.ΘInv ∘ T₀.Θ_L_inv idx) ∘ (T₀.E idx ∘ (T₀.Θ_R idx ∘ ren_succ.Θ)) :=
        htw2.H_fact
      rw [hKf]
      exact htw2.Θ_L_inv_poly.differentiable.comp hX_hol
    let U₀ : Set (Cn n) := polydiscR n R_next
    let V₀ : Set (Cn n) := U₀ ∩ K_map ⁻¹' U₀
    have hU₀_open : IsOpen U₀ := isOpen_polydiscR R_next
    have hV₀_open : IsOpen V₀ := hU₀_open.inter (hU₀_open.preimage hK_hol.continuous)
    have h0_V₀ : (0 : Cn n) ∈ V₀ := by
      refine ⟨h0_R, ?_⟩
      show K_map 0 ∈ U₀
      dsimp only [K_map]
      rw [htw2.H_zero]
      exact h0_R
    have hMaps_V₀ : Set.MapsTo K_map V₀ U₀ := fun _ hx => hx.2
    have hfv_cd : ContDiffOn ℝ (S.T : ℕ) (cplx r1_tilde) U₀ :=
      (ren_v.pre.smooth_r1.cplx).of_le (by simp)
    have hfdb := Catlin.Cited.faaDiBruno hV₀_open hU₀_open hK_hol.differentiableOn hMaps_V₀ hfv_cd
    have hord : midxAbs α_tilde + midxAbs β_tilde ≤ S.T := by omega
    have h0_len : (⟨0, S.n_pos⟩ : Fin n).val < (Λ_d.take (idx.val + 1)).length := by
      rw [← hΛ_v_eq, hΛ_v_len]; exact Nat.succ_pos _
    have hlam0 : (Λ_d.take (idx.val + 1))[0]'h0_len = 1 := by
      simpa [_root_.List.getElem_take] using T₀.hΛ_d_mem.2.2.1 (by omega)
    have hev_f : cplx f_succ =ᶠ[nhds 0] fun z => ((γ * κ : ℂ)⁻¹) * cplx r1_tilde (K_map z) := by
      filter_upwards [hU₀_open.mem_nhds h0_R] with z hz
      have htw3_0 := htw3.rSys_eq_getElem (Or.inl rfl) h0_len hz
      rw [hlam0, div_one] at htw3_0
      have hinv_eq : Real.rpow (T₀.γ idx * T₀.κ idx) (-1) = (T₀.γ idx * T₀.κ idx)⁻¹ :=
        Real.rpow_neg_one (T₀.γ idx * T₀.κ idx)
      rw [hinv_eq] at htw3_0
      have hcast : f_succ z = (γ * κ)⁻¹ * r1_tilde (K_map z) := htw3_0
      change ((f_succ z : ℝ) : ℂ) = ((γ * κ : ℂ)⁻¹) * ((r1_tilde (K_map z) : ℝ) : ℂ)
      rw [hcast]
      push_cast
      rfl
    have hcomp_eq : wirt α_tilde β_tilde (cplx f_succ) 0 =
        ((γ * κ : ℂ)⁻¹) * wirt α_tilde β_tilde ((cplx r1_tilde) ∘ K_map) 0 := by
      rw [wirt_congr_of_eventuallyEq α_tilde β_tilde hev_f]
      exact congrFun (wirt_const_mul α_tilde β_tilde ((γ * κ : ℂ)⁻¹) ((cplx r1_tilde) ∘ K_map)) 0
    refine ⟨?_, (hfdb.1 hord).1, fun t ht => ((hfdb.1 hord).2 t ht).2.1⟩
    rw [hcomp_eq, hfdb.2.2.1 h0_V₀ htw2.H_zero hord]
  -- Step 3: Weight and modulus bounds on every nonzero Faà di Bruno term.
  have step3 :
      ∀ t ∈ Catlin.Cited.faaTerms n n α_tilde β_tilde,
        wirt t.α t.β (cplx r1_tilde) 0 ≠ 0 →
        t.holProd K_map 0 ≠ 0 →
        t.antiProd K_map 0 ≠ 0 →
        let a : ℝ := headWt Λ_v (t.α + t.β)
        let b : ℕ := tailAbs v (t.α + t.β)
        a + (b : ℝ) / lam_v1 ≤ w_tilde ∧
        1 ≤ midxAbs t.α + midxAbs t.β ∧
        midxAbs t.α + midxAbs t.β ≤ S.T - 1 ∧
        ‖(t.coeff : ℂ) * wirt t.α t.β (cplx r1_tilde) 0 *
            t.holProd K_map 0 * t.antiProd K_map 0‖ ≤
          (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * C_val ^ S.T * Real.rpow γ a *
            ‖wirt t.α t.β (cplx r1_tilde) 0‖ := by
    intro t ht hc_ne hhol_ne hanti_ne
    dsimp only
    have hX_hol : Differentiable ℂ (T₀.E idx ∘ (T₀.Θ_R idx ∘ ren_succ.Θ)) :=
      htw2.E_poly.differentiable.comp htw2.Θ_R_poly.differentiable
    have hK_hol : Differentiable ℂ K_map := by
      have hKf : K_map = (ren_v.ΘInv ∘ T₀.Θ_L_inv idx) ∘ (T₀.E idx ∘ (T₀.Θ_R idx ∘ ren_succ.Θ)) :=
        htw2.H_fact
      rw [hKf]
      exact htw2.Θ_L_inv_poly.differentiable.comp hX_hol
    let U₀ : Set (Cn n) := polydiscR n R_next
    let V₀ : Set (Cn n) := U₀ ∩ K_map ⁻¹' U₀
    have hU₀_open : IsOpen U₀ := isOpen_polydiscR R_next
    have hV₀_open : IsOpen V₀ := hU₀_open.inter (hU₀_open.preimage hK_hol.continuous)
    have hMaps_V₀ : Set.MapsTo K_map V₀ U₀ := fun _ hx => hx.2
    have hfv_cd : ContDiffOn ℝ (S.T : ℕ) (cplx r1_tilde) U₀ :=
      (ren_v.pre.smooth_r1.cplx).of_le (by simp)
    have hord : midxAbs α_tilde + midxAbs β_tilde ≤ S.T := by omega
    have hfdb := (Catlin.Cited.faaDiBruno hV₀_open hU₀_open hK_hol.differentiableOn hMaps_V₀ hfv_cd).1 hord
    have ht_spec := hfdb.2 t ht
    have hdeg_t_le : midxAbs t.α + midxAbs t.β ≤ S.T - 1 := by
      have hα_le := ht_spec.2.2.2.2.2.2.2.2.1
      have hβ_le := ht_spec.2.2.2.2.2.2.2.2.2.2.1
      omega
    have hdeg_t_ge1 : 1 ≤ midxAbs t.α + midxAbs t.β := by
      by_contra hlt
      have h0 : midxAbs t.α + midxAbs t.β = 0 := by omega
      have hα0 : t.α = 0 := by
        funext j
        have hj : t.α j ≤ midxAbs t.α :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change t.α j = 0; omega
      have hβ0 : t.β = 0 := by
        funext j
        have hj : t.β j ≤ midxAbs t.β :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change t.β j = 0; omega
      rw [hα0, hβ0, wirt_zero] at hc_ne
      change ((r1_tilde 0 : ℝ) : ℂ) ≠ 0 at hc_ne
      rw [hr1_zero] at hc_ne
      simp at hc_ne
    have hblock_prop :
        ∀ (ν : Fin n → ℕ) (m : Fin n),
          ν ≠ 0 → midxAbs ν ≤ S.T - 1 →
          wirt ν 0 (fun y => K_map y m) 0 ≠ 0 →
          listRecip n Λ_v1 m ≤ Catlin.wt (listRecip n Λ_v1) ν 0 ∧
          ‖wirt ν 0 (fun y => K_map y m) 0‖ ≤
            C_val * (if m.val < v then Real.rpow γ (listRecip n Λ_v m) else 1) := by
      intro ν m hν_ne hν_le hK_ne
      have hν1 : 1 ≤ midxAbs ν := by
        by_contra hlt
        have h0 : midxAbs ν = 0 := by omega
        apply hν_ne
        funext j
        have hj : ν j ≤ midxAbs ν :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change ν j = 0; omega
      have hjt_ν := hjt.2.2.2 ν hν1 hν_le
      have hwt_pos : ∀ j : Fin n, 0 ≤ (ν j : ℝ) * listRecip n Λ_v1 j := by
        intro j
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        have h1 := listRecip_ge_inv_T_of_mem_GammaPrime S.one_le_T hΛ_v1_mem j
        have hT_nn : (0 : ℝ) ≤ (S.T : ℝ)⁻¹ := by positivity
        exact hT_nn.trans h1
      have h_wt_single : ∀ j : Fin n, 1 ≤ ν j →
          listRecip n Λ_v1 j ≤ Catlin.wt (listRecip n Λ_v1) ν 0 := by
        intro j hj1
        have hjR : (1 : ℝ) ≤ (ν j : ℝ) := by exact_mod_cast hj1
        have hr_nn : 0 ≤ listRecip n Λ_v1 j :=
          (show (0 : ℝ) ≤ (S.T : ℝ)⁻¹ by positivity).trans
            (listRecip_ge_inv_T_of_mem_GammaPrime S.one_le_T hΛ_v1_mem j)
        have h1 : listRecip n Λ_v1 j ≤ (ν j : ℝ) * listRecip n Λ_v1 j :=
          le_mul_of_one_le_left hr_nn hjR
        have h2 : (ν j : ℝ) * listRecip n Λ_v1 j ≤
            ∑ k : Fin n, (ν k : ℝ) * listRecip n Λ_v1 k :=
          Finset.single_le_sum (fun k _ => hwt_pos k) (Finset.mem_univ j)
        simpa [Catlin.wt, add_zero] using h1.trans h2
      constructor
      · by_cases hmv : m.val < v
        · by_cases hm0 : m.val = 0
          · have hm_eq : m = ⟨0, S.n_pos⟩ := Fin.ext hm0
            have hν0_ne : ν ⟨0, S.n_pos⟩ ≠ 0 := by
              intro h0
              exact hK_ne (hm_eq ▸ hjt_ν.1.1 h0)
            rw [hm_eq]
            exact h_wt_single ⟨0, S.n_pos⟩ (Nat.pos_of_ne_zero hν0_ne)
          · have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm0
            have hex : ∃ j : Fin n, j ≤ m ∧ ν j ≠ 0 := by
              by_contra hnot
              push Not at hnot
              exact hK_ne ((hjt_ν.2.1 m hm1 hmv).1 hnot)
            obtain ⟨j, hjm, hj_ne⟩ := hex
            have hjm_val : j.val ≤ m.val := hjm
            have hj_lt : j.val < Λ_v1.length := by
              rw [hΛ_v1_eq_app, _root_.List.length_append, _root_.List.length_singleton, hΛ_v_len]
              omega
            have hm_lt : m.val < Λ_v1.length := by
              rw [hΛ_v1_eq_app, _root_.List.length_append, _root_.List.length_singleton, hΛ_v_len]
              omega
            have hrec_le : listRecip n Λ_v1 m ≤ listRecip n Λ_v1 j := by
              rw [listRecip_of_lt Λ_v1 hm_lt, listRecip_of_lt Λ_v1 hj_lt]
              exact inv_anti₀ (entry_pos_of_mem_GammaPrime hΛ_v1_mem j.val hj_lt)
                (mono_of_mem_GammaPrime hΛ_v1_mem hj_lt hm_lt hjm_val)
            exact hrec_le.trans (h_wt_single j (Nat.pos_of_ne_zero hj_ne))
        · have hex : ∃ j : Fin n, ν j ≠ 0 := not_forall.mp fun h => hν_ne (funext h)
          obtain ⟨j, hj_ne⟩ := hex
          have hmv_ge : Λ_v.length ≤ m.val := by rw [hΛ_v_len]; omega
          have h1 : listRecip n Λ_v1 m = lam_v1⁻¹ := by
            rw [hΛ_v1_eq_app]
            exact listRecip_append_ge Λ_v lam_v1 hmv_ge
          have h2 : lam_v1⁻¹ ≤ listRecip n Λ_v1 j := by
            rw [hΛ_v1_eq_app]
            exact listRecip_ge_last_of_mem_GammaPrime hΛ_v_mem (hΛ_v1_eq_app ▸ hΛ_v1_mem) j
          rw [h1]
          exact h2.trans (h_wt_single j (Nat.pos_of_ne_zero hj_ne))
      · by_cases hmv : m.val < v
        · simp only [hmv, ↓reduceIte]
          by_cases hm0 : m.val = 0
          · have hm_eq : m = ⟨0, S.n_pos⟩ := Fin.ext hm0
            have h0_len : m.val < Λ_v.length := by rw [hΛ_v_len]; exact hmv
            have h0_pos_len : 0 < Λ_v.length := by rw [hΛ_v_len]; exact Nat.succ_pos _
            have hlam0 : Λ_v[m.val]'h0_len = 1 := by
              have h := hΛ_v_mem.2.2.1 h0_pos_len
              simpa [hm0] using h
            have hrec0 : listRecip n Λ_v m = 1 := by
              rw [listRecip_of_lt Λ_v h0_len, hlam0, inv_one]
            rw [hrec0, hm_eq]
            have hrp1 : Real.rpow γ 1 = γ := Real.rpow_one γ
            rw [hrp1]
            have hbd := hjt_ν.1.2
            exact hbd.trans (mul_le_mul_of_nonneg_right hC_jt_le hγ_pos.le)
          · have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm0
            have hm_len_v : m.val < Λ_v.length := by rw [hΛ_v_len]; exact hmv
            have hm_len_d : m.val < Λ_d.length := by rw [hΛ_len]; omega
            have hrec_eq : listRecip n Λ_v m = 1 / Λ_d[m.val]'hm_len_d := by
              rw [listRecip_of_lt Λ_v hm_len_v, one_div]
              congr 1
              simp only [hΛ_v_eq, _root_.List.getElem_take]
            rw [hrec_eq]
            have hbd := (hjt_ν.2.1 m hm1 hmv).2
            exact hbd.trans (mul_le_mul_of_nonneg_right hC_jt_le (Real.rpow_nonneg hγ_pos.le _))
        · simp only [hmv, ↓reduceIte, mul_one]
          have hmv_ge : v ≤ m.val := Nat.le_of_not_lt hmv
          exact (hjt_ν.2.2 m hmv_ge).trans hC_jt_le
    have hhol_blocks : ∀ b ∈ t.holBlocks,
        listRecip n Λ_v1 b.2 ≤ Catlin.wt (listRecip n Λ_v1) b.1 0 ∧
        ‖wirt b.1 0 (fun y => K_map y b.2) 0‖ ≤
          C_val * (if b.2.val < v then Real.rpow γ (listRecip n Λ_v b.2) else 1) := by
      intro b hb
      have hne0 : b.1 ≠ 0 := ht_spec.2.2.1 b hb
      have hK_b : wirt b.1 0 (fun y => K_map y b.2) 0 ≠ 0 := fun hz =>
        hhol_ne (t.holProd_eq_zero_of_mem hb hz)
      have hb_le : b.1 ≤ α_tilde := by
        rw [← ht_spec.2.2.2.2.1]
        have : ∀ (L : _root_.List ((Fin n → ℕ) × Fin n)) {x : (Fin n → ℕ) × Fin n},
            x ∈ L → x.1 ≤ (L.map Prod.fst).sum := by
          intro L
          induction L with
          | nil => intro x hx; simp at hx
          | cons y ys ihy =>
            intro x hx
            simp only [_root_.List.map_cons, _root_.List.sum_cons]
            rcases _root_.List.mem_cons.mp hx with rfl | hys
            · intro r; simp [Pi.add_apply]
            · intro r; exact le_trans (ihy hys r) (Nat.le_add_left _ _)
        exact this t.holBlocks hb
      have hν_le : midxAbs b.1 ≤ S.T - 1 := by
        have h1 : midxAbs b.1 ≤ midxAbs α_tilde := Finset.sum_le_sum fun r _ => hb_le r
        omega
      exact hblock_prop b.1 b.2 hne0 hν_le hK_b
    have hanti_blocks : ∀ c ∈ t.antiBlocks,
        listRecip n Λ_v1 c.2 ≤ Catlin.wt (listRecip n Λ_v1) c.1 0 ∧
        ‖wirt c.1 0 (fun y => K_map y c.2) 0‖ ≤
          C_val * (if c.2.val < v then Real.rpow γ (listRecip n Λ_v c.2) else 1) := by
      intro c hc
      have hne0 : c.1 ≠ 0 := ht_spec.2.2.2.1 c hc
      have hK_c : wirt c.1 0 (fun y => K_map y c.2) 0 ≠ 0 := fun hz =>
        hanti_ne (t.antiProd_eq_zero_of_mem hc hz)
      have hc_le : c.1 ≤ β_tilde := by
        rw [← ht_spec.2.2.2.2.2.1]
        have : ∀ (L : _root_.List ((Fin n → ℕ) × Fin n)) {x : (Fin n → ℕ) × Fin n},
            x ∈ L → x.1 ≤ (L.map Prod.fst).sum := by
          intro L
          induction L with
          | nil => intro x hx; simp at hx
          | cons y ys ihy =>
            intro x hx
            simp only [_root_.List.map_cons, _root_.List.sum_cons]
            rcases _root_.List.mem_cons.mp hx with rfl | hys
            · intro r; simp [Pi.add_apply]
            · intro r; exact le_trans (ihy hys r) (Nat.le_add_left _ _)
        exact this t.antiBlocks hc
      have hν_le : midxAbs c.1 ≤ S.T - 1 := by
        have h1 : midxAbs c.1 ≤ midxAbs β_tilde := Finset.sum_le_sum fun r _ => hc_le r
        omega
      exact hblock_prop c.1 c.2 hne0 hν_le hK_c
    have hwt_res : headWt Λ_v (t.α + t.β) + (tailAbs v (t.α + t.β) : ℝ) / lam_v1 ≤ w_tilde := by
      have hwt_blk := Catlin.Cited.faaDiBruno_wt_le_of_blocks (listRecip n Λ_v1) (listRecip n Λ_v1)
        ht (fun b hb => (hhol_blocks b hb).1) (fun c hc => (hanti_blocks c hc).1)
      rw [← listWt_add_eq_wt, ← listWt_add_eq_wt] at hwt_blk
      rw [hΛ_v1_eq_app, listWt_append_singleton, hΛ_v_len] at hwt_blk
      rwa [← hΛ_v1_eq_app] at hwt_blk
    have hprod_norm :
        ‖t.holProd K_map 0‖ * ‖t.antiProd K_map 0‖ ≤ C_val ^ S.T * Real.rpow γ (headWt Λ_v (t.α + t.β)) := by
      let M_blk : (Fin n → ℕ) × Fin n → ℝ :=
        fun x => C_val * (if x.2.val < v then Real.rpow γ (listRecip n Λ_v x.2) else 1)
      have hprod_split : ∀ L : _root_.List ((Fin n → ℕ) × Fin n),
          (L.map M_blk).prod =
            C_val ^ L.length *
              (L.map fun x => if x.2.val < v then Real.rpow γ (listRecip n Λ_v x.2) else 1).prod := by
        intro L
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [_root_.List.map_cons, _root_.List.prod_cons, _root_.List.length_cons, ih, M_blk]
          rw [pow_succ']
          ring
      have hhol_le : ‖t.holProd K_map 0‖ ≤
          C_val ^ t.holBlocks.length * Real.rpow γ (headWt Λ_v t.α) := by
        have h1 := t.norm_holProd_le M_blk fun b hb => (hhol_blocks b hb).2
        rw [hprod_split, list_prod_rpow_headWt v Λ_v hΛ_v_len hγ_pos t.holBlocks] at h1
        exact h1
      have hanti_le : ‖t.antiProd K_map 0‖ ≤
          C_val ^ t.antiBlocks.length * Real.rpow γ (headWt Λ_v t.β) := by
        have h1 := t.norm_antiProd_le M_blk fun c hc => (hanti_blocks c hc).2
        rw [hprod_split, list_prod_rpow_headWt v Λ_v hΛ_v_len hγ_pos t.antiBlocks] at h1
        exact h1
      have hlen_le_T : t.holBlocks.length + t.antiBlocks.length ≤ S.T := by
        rw [← t.midxAbs_α, ← t.midxAbs_β]
        omega
      have hC_pow : C_val ^ t.holBlocks.length * C_val ^ t.antiBlocks.length ≤ C_val ^ S.T := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hC_ge1 hlen_le_T
      have hmul := mul_le_mul hhol_le hanti_le (norm_nonneg _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hC_ge1) _) (Real.rpow_nonneg hγ_pos.le _))
      have hrhs_eq : (C_val ^ t.holBlocks.length * Real.rpow γ (headWt Λ_v t.α)) *
          (C_val ^ t.antiBlocks.length * Real.rpow γ (headWt Λ_v t.β)) =
          (C_val ^ t.holBlocks.length * C_val ^ t.antiBlocks.length) *
            Real.rpow γ (headWt Λ_v (t.α + t.β)) := by
        have hadd : Real.rpow γ (headWt Λ_v t.α) * Real.rpow γ (headWt Λ_v t.β) =
            Real.rpow γ (headWt Λ_v (t.α + t.β)) := by
          rw [headWt_add]
          exact (Real.rpow_add hγ_pos _ _).symm
        calc (C_val ^ t.holBlocks.length * Real.rpow γ (headWt Λ_v t.α)) *
              (C_val ^ t.antiBlocks.length * Real.rpow γ (headWt Λ_v t.β))
            = (C_val ^ t.holBlocks.length * C_val ^ t.antiBlocks.length) *
                (Real.rpow γ (headWt Λ_v t.α) * Real.rpow γ (headWt Λ_v t.β)) := by ring
          _ = (C_val ^ t.holBlocks.length * C_val ^ t.antiBlocks.length) *
                Real.rpow γ (headWt Λ_v (t.α + t.β)) := by rw [hadd]
      rw [hrhs_eq] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right hC_pow (Real.rpow_nonneg hγ_pos.le _))
    refine ⟨hwt_res, hdeg_t_ge1, hdeg_t_le, ?_⟩
    have hcoeff_le : (t.coeff : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) := by
      exact_mod_cast ht_spec.2.1
    calc ‖(t.coeff : ℂ) * wirt t.α t.β (cplx r1_tilde) 0 * t.holProd K_map 0 * t.antiProd K_map 0‖
        = (t.coeff : ℝ) * ‖wirt t.α t.β (cplx r1_tilde) 0‖ *
            (‖t.holProd K_map 0‖ * ‖t.antiProd K_map 0‖) := by
          simp only [norm_mul, Complex.norm_natCast]
          ring
      _ ≤ (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * ‖wirt t.α t.β (cplx r1_tilde) 0‖ *
            (C_val ^ S.T * Real.rpow γ (headWt Λ_v (t.α + t.β))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)) hprod_norm
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ = (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * C_val ^ S.T *
            Real.rpow γ (headWt Λ_v (t.α + t.β)) * ‖wirt t.α t.β (cplx r1_tilde) 0‖ := by
          ring
  -- Step 4: Pigeonhole extracts `(α, β)` with `|c_{αβ}| ≥ c1 γ^{1 - a} d^{(1 - a - b / λ_{v+1}) / 2}`.
  have step4 :
      ∃ α β : Fin n → ℕ,
        let a : ℝ := headWt Λ_v (α + β)
        let b : ℕ := tailAbs v (α + β)
        wirt α β (cplx r1_tilde) 0 ≠ 0 ∧
        1 ≤ midxAbs α + midxAbs β ∧
        midxAbs α + midxAbs β ≤ S.T - 1 ∧
        a + (b : ℝ) / lam_v1 ≤ w_tilde ∧
        c1_flat ≤ c1 ∧
        c1 * Real.rpow γ (1 - a) *
            Real.rpow d_scale ((1 - a - (b : ℝ) / lam_v1) / 2) ≤
          ‖wirt α β (cplx r1_tilde) 0‖ := by
    classical
    let termFn : Catlin.Cited.FaaDiBrunoTerm n n → ℂ := fun t =>
      (t.coeff : ℂ) * wirt t.α t.β (cplx r1_tilde) 0 * t.holProd K_map 0 * t.antiProd K_map 0
    let S_nz := (Catlin.Cited.faaTerms n n α_tilde β_tilde).filter fun t => termFn t ≠ 0
    have hsum_nz : ∑ t ∈ Catlin.Cited.faaTerms n n α_tilde β_tilde, termFn t =
        ∑ t ∈ S_nz, termFn t := by
      symm
      exact Finset.sum_filter_of_ne fun t _ ht_ne hnot => ht_ne hnot
    have hS_ne : S_nz.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : wirt α_tilde β_tilde (cplx f_succ) 0 = 0 := by
        rw [step2.1, hsum_nz, hemp, Finset.sum_empty, mul_zero]
      rw [h0, norm_zero] at hnorm_tilde
      exact absurd hnorm_tilde (not_lt_of_gt (Real.rpow_pos_of_pos hd_pos _))
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := Finset.exists_max_image S_nz (fun t => ‖termFn t‖) hS_ne
    have ht₀_parts := Finset.mem_filter.mp ht₀_mem
    have ht₀_faa : t₀ ∈ Catlin.Cited.faaTerms n n α_tilde β_tilde := ht₀_parts.1
    have ht₀_ne : termFn t₀ ≠ 0 := ht₀_parts.2
    have hc_ne : wirt t₀.α t₀.β (cplx r1_tilde) 0 ≠ 0 := fun h => by
      apply ht₀_ne; simp [termFn, h]
    have hhol_ne : t₀.holProd K_map 0 ≠ 0 := fun h => by
      apply ht₀_ne; simp [termFn, h]
    have hanti_ne : t₀.antiProd K_map 0 ≠ 0 := fun h => by
      apply ht₀_ne; simp [termFn, h]
    have h3 := step3 t₀ ht₀_faa hc_ne hhol_ne hanti_ne
    have hcard_le : (S_nz.card : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) := by
      have h1 : S_nz.card ≤ (Catlin.Cited.faaTerms n n α_tilde β_tilde).card :=
        Finset.card_filter_le _ _
      exact_mod_cast h1.trans step2.2.1
    have hγκ_pos : 0 < γ * κ := mul_pos hγ_pos hκ_pos
    have hsum_bound : ‖wirt α_tilde β_tilde (cplx f_succ) 0‖ ≤
        (γ * κ)⁻¹ * (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * ‖termFn t₀‖ := by
      rw [step2.1, hsum_nz, norm_mul]
      have hinv_norm : ‖((γ * κ : ℂ)⁻¹)‖ = (γ * κ)⁻¹ := by
        rw [norm_inv]
        congr 1
        have heq : (γ * κ : ℂ) = ((γ * κ : ℝ) : ℂ) := by push_cast; rfl
        rw [heq, Complex.norm_real, Real.norm_of_nonneg hγκ_pos.le]
      rw [hinv_norm]
      have hsum_le1 : ‖∑ t ∈ S_nz, termFn t‖ ≤ (S_nz.card : ℝ) * ‖termFn t₀‖ := by
        calc ‖∑ t ∈ S_nz, termFn t‖
            ≤ ∑ t ∈ S_nz, ‖termFn t‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ S_nz, ‖termFn t₀‖ := Finset.sum_le_sum fun t ht => ht₀_max t ht
          _ = (S_nz.card : ℝ) * ‖termFn t₀‖ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hsum_le2 : (S_nz.card : ℝ) * ‖termFn t₀‖ ≤
          (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * ‖termFn t₀‖ :=
        mul_le_mul_of_nonneg_right hcard_le (norm_nonneg _)
      calc (γ * κ)⁻¹ * ‖∑ t ∈ S_nz, termFn t‖
          ≤ (γ * κ)⁻¹ * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * ‖termFn t₀‖) :=
            mul_le_mul_of_nonneg_left (hsum_le1.trans hsum_le2) (inv_nonneg.mpr hγκ_pos.le)
        _ = (γ * κ)⁻¹ * (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * ‖termFn t₀‖ := by ring
    have hd_comp : Real.rpow d_scale ((1 - headWt Λ_v (t₀.α + t₀.β) -
        (tailAbs v (t₀.α + t₀.β) : ℝ) / lam_v1) / 2) ≤
        Real.rpow d_scale ((1 - w_tilde) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_ge hd_pos hd_lt1.le ?_
      linarith [h3.1]
    have hnorm_chain : Real.rpow d_scale ((1 - headWt Λ_v (t₀.α + t₀.β) -
        (tailAbs v (t₀.α + t₀.β) : ℝ) / lam_v1) / 2) ≤
        (γ * κ)⁻¹ * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * C_val ^ S.T *
          Real.rpow γ (headWt Λ_v (t₀.α + t₀.β))) * ‖wirt t₀.α t₀.β (cplx r1_tilde) 0‖ := by
      have h1 : Real.rpow d_scale ((1 - w_tilde) / 2) ≤
          (γ * κ)⁻¹ * (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * ‖termFn t₀‖ :=
        hnorm_tilde.le.trans hsum_bound
      have h2 : (γ * κ)⁻¹ * (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * ‖termFn t₀‖ ≤
          (γ * κ)⁻¹ * (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) *
            ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) * C_val ^ S.T *
              Real.rpow γ (headWt Λ_v (t₀.α + t₀.β)) * ‖wirt t₀.α t₀.β (cplx r1_tilde) 0‖) :=
        mul_le_mul_of_nonneg_left h3.2.2.2 (by positivity)
      calc Real.rpow d_scale ((1 - headWt Λ_v (t₀.α + t₀.β) -
              (tailAbs v (t₀.α + t₀.β) : ℝ) / lam_v1) / 2)
          ≤ Real.rpow d_scale ((1 - w_tilde) / 2) := hd_comp
        _ ≤ _ := h1.trans h2
        _ = (γ * κ)⁻¹ * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * C_val ^ S.T *
              Real.rpow γ (headWt Λ_v (t₀.α + t₀.β))) * ‖wirt t₀.α t₀.β (cplx r1_tilde) 0‖ := by
            ring
    have hc1_ge : c1_flat ≤ c1 := by
      have hden : 0 < C_val ^ S.T * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2) := by positivity
      exact div_le_div_of_nonneg_right htw2.κ_mem.1 hden.le
    have hc_lower : c1 * Real.rpow γ (1 - headWt Λ_v (t₀.α + t₀.β)) *
        Real.rpow d_scale ((1 - headWt Λ_v (t₀.α + t₀.β) -
          (tailAbs v (t₀.α + t₀.β) : ℝ) / lam_v1) / 2) ≤
        ‖wirt t₀.α t₀.β (cplx r1_tilde) 0‖ := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_chain
        (mul_nonneg hc1_pos.le (Real.rpow_nonneg hγ_pos.le (1 - headWt Λ_v (t₀.α + t₀.β))))
      have hid : c1 * Real.rpow γ (1 - headWt Λ_v (t₀.α + t₀.β)) *
          ((γ * κ)⁻¹ * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * C_val ^ S.T *
            Real.rpow γ (headWt Λ_v (t₀.α + t₀.β)))) = 1 := by
        have hrp_sum : Real.rpow γ (1 - headWt Λ_v (t₀.α + t₀.β)) *
            Real.rpow γ (headWt Λ_v (t₀.α + t₀.β)) = γ := by
          change γ ^ (1 - headWt Λ_v (t₀.α + t₀.β)) * γ ^ (headWt Λ_v (t₀.α + t₀.β)) = γ
          rw [← Real.rpow_add hγ_pos, sub_add_cancel, Real.rpow_one]
        dsimp only [c1]
        have hC_ne : C_val ^ S.T ≠ 0 := (pow_pos (zero_lt_one.trans_le hC_ge1) S.T).ne'
        have hN_ne : (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ≠ 0 := (zero_lt_one.trans_le hN_ge1).ne'
        calc (κ / (C_val ^ S.T * (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2)) *
              Real.rpow γ (1 - headWt Λ_v (t₀.α + t₀.β)) *
              ((γ * κ)⁻¹ * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * C_val ^ S.T *
                Real.rpow γ (headWt Λ_v (t₀.α + t₀.β))))
            = (κ * (γ * κ)⁻¹) *
              ((Real.rpow γ (1 - headWt Λ_v (t₀.α + t₀.β)) *
                Real.rpow γ (headWt Λ_v (t₀.α + t₀.β)))) *
              (((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * C_val ^ S.T) /
                (C_val ^ S.T * (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2)) := by ring
          _ = (κ * (γ * κ)⁻¹) * γ * 1 := by
              rw [hrp_sum, mul_comm (C_val ^ S.T), div_self (by positivity)]
          _ = 1 := by field_simp [hγ_pos.ne', hκ_pos.ne']
      calc c1 * Real.rpow γ (1 - headWt Λ_v (t₀.α + t₀.β)) *
            Real.rpow d_scale ((1 - headWt Λ_v (t₀.α + t₀.β) -
              (tailAbs v (t₀.α + t₀.β) : ℝ) / lam_v1) / 2)
          ≤ c1 * Real.rpow γ (1 - headWt Λ_v (t₀.α + t₀.β)) *
              ((γ * κ)⁻¹ * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * C_val ^ S.T *
                Real.rpow γ (headWt Λ_v (t₀.α + t₀.β))) * ‖wirt t₀.α t₀.β (cplx r1_tilde) 0‖) :=
            hmul
        _ = (c1 * Real.rpow γ (1 - headWt Λ_v (t₀.α + t₀.β)) *
              ((γ * κ)⁻¹ * ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * C_val ^ S.T *
                Real.rpow γ (headWt Λ_v (t₀.α + t₀.β))))) * ‖wirt t₀.α t₀.β (cplx r1_tilde) 0‖ := by
            ring
        _ = ‖wirt t₀.α t₀.β (cplx r1_tilde) 0‖ := by rw [hid, one_mul]
    exact ⟨t₀.α, t₀.β, hc_ne, h3.2.1, h3.2.2.1, h3.1, hc1_ge, hc_lower⟩
  obtain ⟨α, β, hc_ne, hαβ_ge1, hαβ_le, hwt_le, hc1_ge, hc_lower⟩ := step4
  let a : ℝ := headWt Λ_v (α + β)
  let b : ℕ := tailAbs v (α + β)
  have ha_nn : 0 ≤ a := headWt_nonneg (fun i hi => entry_pos_of_mem_GammaPrime hΛ_v_mem i hi) (α + β)
  have hlam_v1_bounds : 2 ≤ lam_v1 ∧ lam_v1 ≤ (S.T : ℝ) := by
    have hv_lt_len : v < Λ_v1.length := by
      rw [hΛ_v1_eq_app, _root_.List.length_append, _root_.List.length_singleton, hΛ_v_len]
      exact Nat.lt_succ_self v
    have hget : Λ_v1[v]'hv_lt_len = lam_v1 := by
      simp [hΛ_v1_eq_app, hΛ_v_len]
    have hbd := hΛ_v1_mem.2.2.2.1 v hv_lt_len (Nat.succ_pos _)
    rwa [hget] at hbd
  have hlam_v1_pos : 0 < lam_v1 := by linarith [hlam_v1_bounds.1]
  have ha_lt : a < 1 := by
    have hb_nn : 0 ≤ (b : ℝ) / lam_v1 := div_nonneg (Nat.cast_nonneg _) hlam_v1_pos.le
    linarith [hw_tilde]
  have hlam_v1_mem : lam_v1 ∈ Eset Λ_v := by
    have hv_le : Λ_v.length ≤ n - S.q := by rw [hΛ_v_len]; exact idx.isLt
    exact ((append_mem_GammaPrime_iff hΛ_v_mem hv_le lam_v1).mp
      (hΛ_v1_eq_app ▸ hΛ_v1_mem)).1
  have hγ_lower : Real.rpow d_scale (((S.T : ℝ) ^ (n + 1))⁻¹) ≤ γ :=
    (towerLinks T₀ idx).2.2.1
  -- Step 5: Rule out `b = 0` via `ren_v.pre.SatisfiesX`, `deltaMonotone`, `towerLinks`, and `denominator`.
  have step5 : 1 ≤ b := by
    by_contra hnot
    have hb0 : b = 0 := by omega
    have hlistWt_v : listWt Λ_v (α + β) = a := by
      rw [listWt_eq_headWt_add_tailAbs (ne_nil_of_mem_GammaPrime hΛ_v_mem), hΛ_v_len]
      change a + (b : ℝ) / Λ_v.getLast _ = a
      simp [hb0]
    have hsat_v := hsatX_v α β (by rw [hlistWt_v]; exact ha_lt)
    have hCx : (st6.ops.Fren (st6.KStar g)).B.C_x = 1 := (st6.ops.Fren (st6.KStar g)).hCx
    rw [hCx, one_mul, hlistWt_v] at hsat_v
    have hdel_mono : S'_pt.delta Λ_v ≤ d_scale ^ (S.T ^ (2 * n)) := by
      have hlex : Λ_v < Λ_v1 := by
        rw [hΛ_v1_eq_app]
        exact Catlin.Cited.listLex_lt_append_singleton Λ_v lam_v1
      have hdm := (deltaMonotone S'_pt).1 (subset_GammaT n S.q S.T hΛ_v_mem)
        (subset_GammaT n S.q S.T hΛ_v1_mem) hlex
      have hdm1 := hdm.1
      change S'_pt.delta Λ_v ≤ (S'_pt.delta Λ_v1) ^ (S.T ^ (2 * n)) at hdm1
      dsimp only [Λ_v1] at hdm1
      rwa [ren_succ.pre_Λ] at hdm1
    have hupper : ‖wirt α β (cplx r1_tilde) 0‖ ≤
        Real.rpow d_scale ((1 - a) * ((S.T : ℝ) ^ (2 * n) / 2)) := by
      have h1a_nn : 0 ≤ (1 - a) / 2 := by linarith
      have h1 := Real.rpow_le_rpow (S'_pt.delta_pos _).le hdel_mono h1a_nn
      have h2 : Real.rpow (d_scale ^ (S.T ^ (2 * n))) ((1 - a) / 2) =
          Real.rpow d_scale ((1 - a) * ((S.T : ℝ) ^ (2 * n) / 2)) := by
        change (d_scale ^ (S.T ^ (2 * n))) ^ ((1 - a) / 2) =
          d_scale ^ ((1 - a) * ((S.T : ℝ) ^ (2 * n) / 2))
        rw [← Real.rpow_natCast d_scale (S.T ^ (2 * n)), ← Real.rpow_mul hd_pos.le, Nat.cast_pow]
        congr 1; ring
      exact hsat_v.trans (h1.trans_eq h2)
    have hlower : c1 * Real.rpow d_scale ((1 - a) * (((S.T : ℝ) ^ (n + 1))⁻¹ + 1 / 2)) ≤
        ‖wirt α β (cplx r1_tilde) 0‖ := by
      have h1a_nn : 0 ≤ 1 - a := by linarith
      have hγ_pow : Real.rpow d_scale ((1 - a) * ((S.T : ℝ) ^ (n + 1))⁻¹) ≤ Real.rpow γ (1 - a) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hd_pos _).le hγ_lower h1a_nn
        change (d_scale ^ ((S.T : ℝ) ^ (n + 1))⁻¹) ^ (1 - a) ≤ γ ^ (1 - a) at h1
        rw [← Real.rpow_mul hd_pos.le, mul_comm ((S.T : ℝ) ^ (n + 1))⁻¹ (1 - a)] at h1
        exact h1
      have hmul := mul_le_mul_of_nonneg_left hγ_pow hc1_pos.le
      have hc_l := hc_lower
      have hb0R : (b : ℝ) = 0 := by exact_mod_cast hb0
      change c1 * Real.rpow γ (1 - a) * Real.rpow d_scale ((1 - a - (b : ℝ) / lam_v1) / 2) ≤
        ‖wirt α β (cplx r1_tilde) 0‖ at hc_l
      rw [hb0R, zero_div, sub_zero] at hc_l
      have hprod_le := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hd_pos.le ((1 - a) / 2))
      have hprod_eq : c1 * Real.rpow d_scale ((1 - a) * ((S.T : ℝ) ^ (n + 1))⁻¹) *
            Real.rpow d_scale ((1 - a) / 2) =
          c1 * Real.rpow d_scale ((1 - a) * (((S.T : ℝ) ^ (n + 1))⁻¹ + 1 / 2)) := by
        change c1 * d_scale ^ ((1 - a) * ((S.T : ℝ) ^ (n + 1))⁻¹) * d_scale ^ ((1 - a) / 2) =
          c1 * d_scale ^ ((1 - a) * (((S.T : ℝ) ^ (n + 1))⁻¹ + 1 / 2))
        rw [mul_assoc, ← Real.rpow_add hd_pos]
        congr 2; ring
      exact hprod_eq ▸ (hprod_le.trans hc_l)
    have hc1_rpow : c1 ≤ Real.rpow d_scale
        ((1 - a) * ((S.T : ℝ) ^ (2 * n) / 2 - 1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹)) := by
      have hpos_d : 0 < Real.rpow d_scale ((1 - a) * (((S.T : ℝ) ^ (n + 1))⁻¹ + 1 / 2)) :=
        Real.rpow_pos_of_pos hd_pos _
      have h_le : c1 * Real.rpow d_scale ((1 - a) * (((S.T : ℝ) ^ (n + 1))⁻¹ + 1 / 2)) ≤
          Real.rpow d_scale ((1 - a) * ((S.T : ℝ) ^ (2 * n) / 2)) := hlower.trans hupper
      have hdiv := (le_div_iff₀ hpos_d).mpr h_le
      have hsub_eq : Real.rpow d_scale ((1 - a) * ((S.T : ℝ) ^ (2 * n) / 2)) /
            Real.rpow d_scale ((1 - a) * (((S.T : ℝ) ^ (n + 1))⁻¹ + 1 / 2)) =
          Real.rpow d_scale ((1 - a) * ((S.T : ℝ) ^ (2 * n) / 2 - 1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹)) := by
        change d_scale ^ ((1 - a) * ((S.T : ℝ) ^ (2 * n) / 2)) /
            d_scale ^ ((1 - a) * (((S.T : ℝ) ^ (n + 1))⁻¹ + 1 / 2)) =
          d_scale ^ ((1 - a) * ((S.T : ℝ) ^ (2 * n) / 2 - 1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹))
        rw [← Real.rpow_sub hd_pos]
        congr 1; ring
      exact hdiv.trans_eq hsub_eq
    obtain ⟨P, hP1, _, _, _, hgap⟩ := denominator ren_v.pre.hpv ren_v.pre.hvn hΛ_v_len hΛ_v_mem
      ren_v.pre.cl_i_two ren_v.pre.cl_xi_alpha ren_v.pre.cl_xi_gamma hlam_v1_mem hlam_v1_bounds.2
    have h1a_ge : ((S.T : ℝ) ^ n)⁻¹ ≤ 1 - a := by
      have hwt_app : listWt (Λ_v ++ [lam_v1]) (α + β) = a := by
        rw [listWt_append_singleton, hΛ_v_len]
        change a + (b : ℝ) / lam_v1 = a
        simp [hb0]
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have h1_div : (1 : ℝ) = ((P : ℤ) : ℝ) / (P : ℝ) := (div_self hP_pos.ne').symm
      have hg := hgap α β (1 : ℝ) ⟨(P : ℤ), h1_div⟩ (by rw [hwt_app]; exact ha_lt)
      rwa [hwt_app] at hg
    have hcoeff_ge1 : 1 ≤ (S.T : ℝ) ^ (2 * n) / 2 - 1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹ := by
      have hT3 : (3 : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.three_le_T
      have hn2 : 2 ≤ n := S.two_le_n
      have h2n_ge4 : 4 ≤ 2 * n := by omega
      have hpow2n : (81 : ℝ) ≤ (S.T : ℝ) ^ (2 * n) := by
        calc (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
          _ ≤ (S.T : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hT3 4
          _ ≤ (S.T : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by linarith) h2n_ge4
      have hpow_n1 : (1 : ℝ) ≤ (S.T : ℝ) ^ (n + 1) :=
        one_le_pow₀ (by linarith)
      have hinv_le1 : ((S.T : ℝ) ^ (n + 1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hpow_n1
      linarith
    have hexp_ge : ((S.T : ℝ) ^ n)⁻¹ ≤
        (1 - a) * ((S.T : ℝ) ^ (2 * n) / 2 - 1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹) := by
      have hT_pos : (0 : ℝ) < (S.T : ℝ) := by linarith
      have hTn_nn : (0 : ℝ) ≤ ((S.T : ℝ) ^ n)⁻¹ := by positivity
      calc ((S.T : ℝ) ^ n)⁻¹ = ((S.T : ℝ) ^ n)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (1 - a) * ((S.T : ℝ) ^ (2 * n) / 2 - 1 / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹) :=
            mul_le_mul h1a_ge hcoeff_ge1 zero_le_one (by linarith)
    have hcontr : c1_flat ≤ Real.rpow δ_tr (((S.T : ℝ) ^ n)⁻¹) := by
      have h1 := hc1_ge.trans hc1_rpow
      have h2 := Real.rpow_le_rpow_of_exponent_ge hd_pos hd_lt1.le hexp_ge
      have h3 := Real.rpow_le_rpow hd_pos.le hd_le_tr (by positivity : (0 : ℝ) ≤ ((S.T : ℝ) ^ n)⁻¹)
      exact h1.trans (h2.trans h3)
    exact absurd hcontr (not_le_of_gt htr1)
  -- Step 6: For `b > 0`, `λ̄ := b / (1 - a)` belongs to `E_{v+1}(Λ_v)` with `1 ≤ λ̄ < λ_{v+1}` and `(α, β) ∈ F^{(T)}_{v+1}(λ̄)`.
  let lam_bar : ℝ := pairWeight Λ_v α β
  have step6 :
      lam_bar = (b : ℝ) / (1 - a) ∧
      a + (b : ℝ) / lam_bar = 1 ∧
      1 ≤ lam_bar ∧
      lam_bar < lam_v1 ∧
      lam_bar ≤ (S.T : ℝ) ∧
      lam_v1 ≤ (S.T : ℝ) ∧
      (∃ a₁ aLast₁, IsEsetRep Λ_v lam_bar a₁ aLast₁) ∧
      (∃ a₂ aLast₂, IsEsetRep Λ_v lam_v1 a₂ aLast₂) ∧
      (α, β) ∈ PsetT n S.T Λ_v r1_tilde ∧
      (α, β) ∈ FsetT n S.T Λ_v r1_tilde lam_bar := by
    have hlam_eq : lam_bar = (b : ℝ) / (1 - a) := by
      simp [lam_bar, pairWeight, a, b, hΛ_v_len]
    have hb_ge1_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast step5
    have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hb_ge1_R
    have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
    have hlam_pos : 0 < lam_bar := by rw [hlam_eq]; exact div_pos hb_pos h1a_pos
    have hsum_one : a + (b : ℝ) / lam_bar = 1 := by
      rw [hlam_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hb_pos.ne']
      ring
    have h1_le_lam : 1 ≤ lam_bar := by
      rw [hlam_eq, one_le_div h1a_pos]
      linarith
    have hlam_lt : lam_bar < lam_v1 := by
      have hdiv_lt : (b : ℝ) / lam_v1 < (b : ℝ) / lam_bar := by linarith
      have h1 : (b : ℝ) * lam_bar < (b : ℝ) * lam_v1 := by
        calc (b : ℝ) * lam_bar
            = ((b : ℝ) / lam_v1) * (lam_v1 * lam_bar) := by field_simp [hlam_v1_pos.ne']
          _ < ((b : ℝ) / lam_bar) * (lam_v1 * lam_bar) :=
              mul_lt_mul_of_pos_right hdiv_lt (mul_pos hlam_v1_pos hlam_pos)
          _ = (b : ℝ) * lam_v1 := by field_simp [hlam_pos.ne']
      exact lt_of_mul_lt_mul_left h1 hb_pos.le
    have hlam_le_T : lam_bar ≤ (S.T : ℝ) := hlam_lt.le.trans hlam_v1_bounds.2
    have hrep_bar := (isEsetRep_of_headWt_lt_one (ne_nil_of_mem_GammaPrime hΛ_v_mem)
      hΛ_v_mem.2.2.1 (entry_pos_of_mem_GammaPrime hΛ_v_mem)
      (by rw [hΛ_v_len]; exact hv_lt_n.le) ha_lt (by rw [hΛ_v_len]; exact step5)).2
    have hrep_bar' : IsEsetRep Λ_v lam_bar
        (fun i => if h : i < n then (α + β) ⟨i, h⟩ else 0) b := by
      simpa [hlam_eq, hΛ_v_len, a, b] using hrep_bar
    have hP_mem : (α, β) ∈ PsetT n S.T Λ_v r1_tilde := by
      refine ⟨by dsimp only; omega, ha_lt, ?_, hc_ne⟩
      rw [hΛ_v_len]
      exact step5
    have hF_mem : (α, β) ∈ FsetT n S.T Λ_v r1_tilde lam_bar := ⟨hP_mem, rfl⟩
    exact ⟨hlam_eq, hsum_one, h1_le_lam, hlam_lt, hlam_le_T, hlam_v1_bounds.2,
      ⟨_, _, hrep_bar'⟩, hlam_v1_mem, hP_mem, hF_mem⟩
  -- Step 7: Upper bound on `τ^{(T)}_{v+1}(λ̄, d)`.
  have step7 :
      tauT S.T Λ_v r1_tilde lam_bar d_scale ≤
        ENNReal.ofReal
          (c1_flat⁻¹ *
            Real.rpow d_scale (1 / lam_v1 + (1 / lam_bar - 1 / lam_v1) / 2 -
              ((S.T : ℝ) ^ (n + 1))⁻¹)) := by
    have htau_le : tauT S.T Λ_v r1_tilde lam_bar d_scale ≤
        ENNReal.ofReal (thetaPair Λ_v r1_tilde d_scale α β) := by
      rw [tauT_eq_iInf_thetaPair S.T Λ_v r1_tilde lam_bar hd_pos]
      exact iInf₂_le (α, β) step6.2.2.2.2.2.2.2.2.2
    refine htau_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hb_ge1_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast step5
    have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hb_ge1_R
    have hθ_eq : thetaPair Λ_v r1_tilde d_scale α β =
        Real.rpow d_scale (1 / lam_bar) *
          Real.rpow ‖wirt α β (cplx r1_tilde) 0‖ (-(1 / (b : ℝ))) := by
      rw [thetaPair_eq_pairWeight, hΛ_v_len]
      rfl
    have hbase_pos : 0 < c1 * Real.rpow γ (1 - a) *
        Real.rpow d_scale ((1 - a - (b : ℝ) / lam_v1) / 2) :=
      mul_pos (mul_pos hc1_pos (Real.rpow_pos_of_pos hγ_pos _)) (Real.rpow_pos_of_pos hd_pos _)
    have hrpow_norm := Real.rpow_le_rpow_of_nonpos hbase_pos hc_lower
      (neg_nonpos.mpr (by positivity) : -(1 / (b : ℝ)) ≤ 0)
    have hsplit_rpow :
        Real.rpow (c1 * Real.rpow γ (1 - a) *
            Real.rpow d_scale ((1 - a - (b : ℝ) / lam_v1) / 2)) (-(1 / (b : ℝ))) =
          Real.rpow c1 (-(1 / (b : ℝ))) *
            Real.rpow γ (-((1 - a) / (b : ℝ))) *
            Real.rpow d_scale (-((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ))) := by
      change (c1 * γ ^ (1 - a) * d_scale ^ ((1 - a - (b : ℝ) / lam_v1) / 2)) ^ (-(1 / (b : ℝ))) =
        c1 ^ (-(1 / (b : ℝ))) * γ ^ (-((1 - a) / (b : ℝ))) *
          d_scale ^ (-((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ)))
      rw [Real.mul_rpow (mul_nonneg hc1_pos.le (Real.rpow_nonneg hγ_pos.le _))
            (Real.rpow_nonneg hd_pos.le _),
          Real.mul_rpow hc1_pos.le (Real.rpow_nonneg hγ_pos.le _),
          ← Real.rpow_mul hγ_pos.le, ← Real.rpow_mul hd_pos.le]
      congr 1
      · congr 1
        congr 1
        ring
      · congr 1
        ring
    have h1a_b : (1 - a) / (b : ℝ) = 1 / lam_bar := by
      rw [step6.1, one_div_div]
    have hc1_bd : Real.rpow c1 (-(1 / (b : ℝ))) ≤ c1_flat⁻¹ := by
      change c1 ^ (-(1 / (b : ℝ))) ≤ c1_flat⁻¹
      rw [Real.rpow_neg hc1_pos.le, ← Real.inv_rpow hc1_pos.le]
      have hinv_ge1 : 1 ≤ c1⁻¹ := by rw [← one_div]; exact (one_le_div hc1_pos).mpr hc1_le1
      have hinv_b_le1 : 1 / (b : ℝ) ≤ 1 := div_le_one_of_le₀ hb_ge1_R hb_pos.le
      have h1 : c1⁻¹ ^ (1 / (b : ℝ)) ≤ c1⁻¹ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hinv_ge1 hinv_b_le1
      have h2 : c1⁻¹ ≤ c1_flat⁻¹ := inv_anti₀ hc1_flat_pos hc1_ge
      exact (h1.trans_eq (Real.rpow_one _)).trans h2
    have hγ_bd : Real.rpow γ (-((1 - a) / (b : ℝ))) ≤
        Real.rpow d_scale (-(((S.T : ℝ) ^ (n + 1))⁻¹)) := by
      change γ ^ (-((1 - a) / (b : ℝ))) ≤ d_scale ^ (-(((S.T : ℝ) ^ (n + 1))⁻¹))
      rw [h1a_b, Real.rpow_neg hγ_pos.le, ← Real.inv_rpow hγ_pos.le]
      have hγ_inv_ge1 : 1 ≤ γ⁻¹ := by rw [← one_div]; exact (one_le_div hγ_pos).mpr hγ_lt.le
      have hlam_pos : 0 < lam_bar := lt_of_lt_of_le zero_lt_one step6.2.2.1
      have hinv_lam_le1 : 1 / lam_bar ≤ 1 := div_le_one_of_le₀ step6.2.2.1 hlam_pos.le
      have h1 : γ⁻¹ ^ (1 / lam_bar) ≤ γ⁻¹ :=
        (Real.rpow_le_rpow_of_exponent_le hγ_inv_ge1 hinv_lam_le1).trans_eq (Real.rpow_one _)
      have h2 : γ⁻¹ ≤ (d_scale ^ (((S.T : ℝ) ^ (n + 1))⁻¹))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hd_pos _) hγ_lower
      exact h1.trans (h2.trans_eq (Real.rpow_neg hd_pos.le _).symm)
    have hmul1 : Real.rpow c1 (-(1 / (b : ℝ))) * Real.rpow γ (-((1 - a) / (b : ℝ))) ≤
        c1_flat⁻¹ * Real.rpow d_scale (-(((S.T : ℝ) ^ (n + 1))⁻¹)) :=
      mul_le_mul hc1_bd hγ_bd (Real.rpow_nonneg hγ_pos.le _) (inv_nonneg.mpr hc1_flat_pos.le)
    have hmul2 :
        Real.rpow d_scale (1 / lam_bar) *
            (Real.rpow c1 (-(1 / (b : ℝ))) * Real.rpow γ (-((1 - a) / (b : ℝ))) *
              Real.rpow d_scale (-((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ)))) ≤
          Real.rpow d_scale (1 / lam_bar) *
            (c1_flat⁻¹ * Real.rpow d_scale (-(((S.T : ℝ) ^ (n + 1))⁻¹)) *
              Real.rpow d_scale (-((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg hd_pos.le _))
        (Real.rpow_nonneg hd_pos.le _)
    have hrhs_eq :
        Real.rpow d_scale (1 / lam_bar) *
            (c1_flat⁻¹ * Real.rpow d_scale (-(((S.T : ℝ) ^ (n + 1))⁻¹)) *
              Real.rpow d_scale (-((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ)))) =
          c1_flat⁻¹ *
            Real.rpow d_scale (1 / lam_v1 + (1 / lam_bar - 1 / lam_v1) / 2 -
              ((S.T : ℝ) ^ (n + 1))⁻¹) := by
      have hexp_eq : 1 / lam_bar + (-(((S.T : ℝ) ^ (n + 1))⁻¹) +
          -((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ))) =
          1 / lam_v1 + (1 / lam_bar - 1 / lam_v1) / 2 - ((S.T : ℝ) ^ (n + 1))⁻¹ := by
        have hsub_b : (1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ) = (1 / lam_bar - 1 / lam_v1) / 2 := by
          rw [← h1a_b]
          field_simp [hb_pos.ne']
        rw [hsub_b]
        ring
      calc Real.rpow d_scale (1 / lam_bar) *
            (c1_flat⁻¹ * Real.rpow d_scale (-(((S.T : ℝ) ^ (n + 1))⁻¹)) *
              Real.rpow d_scale (-((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ))))
          = c1_flat⁻¹ * (Real.rpow d_scale (1 / lam_bar) *
              (Real.rpow d_scale (-(((S.T : ℝ) ^ (n + 1))⁻¹)) *
                Real.rpow d_scale (-((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ))))) := by ring
        _ = c1_flat⁻¹ * Real.rpow d_scale (1 / lam_bar + (-(((S.T : ℝ) ^ (n + 1))⁻¹) +
              -((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ)))) := by
            change c1_flat⁻¹ * (d_scale ^ (1 / lam_bar) *
                (d_scale ^ (-(((S.T : ℝ) ^ (n + 1))⁻¹)) *
                  d_scale ^ (-((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ))))) =
              c1_flat⁻¹ * d_scale ^ (1 / lam_bar + (-(((S.T : ℝ) ^ (n + 1))⁻¹) +
                -((1 - a - (b : ℝ) / lam_v1) / 2 / (b : ℝ))))
            rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
        _ = c1_flat⁻¹ * Real.rpow d_scale (1 / lam_v1 + (1 / lam_bar - 1 / lam_v1) / 2 -
              ((S.T : ℝ) ^ (n + 1))⁻¹) := by rw [hexp_eq]
    rw [hθ_eq]
    exact (mul_le_mul_of_nonneg_left (hrpow_norm.trans_eq hsplit_rpow)
      (Real.rpow_nonneg hd_pos.le _)).trans (hmul2.trans_eq hrhs_eq)
  -- Step 8: Reciprocal separation (`Lem52`) gives `(c1_flat)⁻¹ d^{1 / λ_{v+1} + T^{-n} / 6}` upper bound.
  have step8 :
      ((S.T : ℝ) ^ n)⁻¹ ≤ 1 / lam_bar - 1 / lam_v1 ∧
      tauT S.T Λ_v r1_tilde lam_bar d_scale ≤
        ENNReal.ofReal
          (c1_flat⁻¹ * Real.rpow d_scale (1 / lam_v1 + ((S.T : ℝ) ^ n)⁻¹ / 6)) := by
    obtain ⟨a₁, aLast₁, hrep₁⟩ := step6.2.2.2.2.2.2.1
    obtain ⟨a₂, aLast₂, hrep₂⟩ := step6.2.2.2.2.2.2.2.1
    have hlem52 := Lem52 hΛ_v_mem step6.2.2.2.1.ne hrep₁ hrep₂
    have hgap1 := hlem52.2 step6.2.2.2.2.1 step6.2.2.2.2.2.1
    have hgap2 := hgap1.trans hlem52.1
    have hlam_pos : 0 < lam_bar := lt_of_lt_of_le zero_lt_one step6.2.2.1
    have hdiff_pos : 0 < 1 / lam_bar - 1 / lam_v1 := by
      rw [sub_pos, one_div_lt_one_div hlam_v1_pos hlam_pos]
      exact step6.2.2.2.1
    rw [abs_of_pos hdiff_pos] at hgap2
    have hT_ge1 : (1 : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.one_le_T
    have hT_pos : (0 : ℝ) < (S.T : ℝ) := by positivity
    have hpow_le : (S.T : ℝ) ^ (Λ_v.length + 1) ≤ (S.T : ℝ) ^ n := by
      rw [hΛ_v_len]
      exact pow_le_pow_right₀ hT_ge1 hv_lt_n
    have hinv_le : ((S.T : ℝ) ^ n)⁻¹ ≤ ((S.T : ℝ) ^ (Λ_v.length + 1))⁻¹ :=
      inv_anti₀ (pow_pos hT_pos _) hpow_le
    have hsep : ((S.T : ℝ) ^ n)⁻¹ ≤ 1 / lam_bar - 1 / lam_v1 := hinv_le.trans hgap2
    refine ⟨hsep, step7.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd_pos hd_lt1.le ?_)
      (inv_nonneg.mpr hc1_flat_pos.le)
    have hT3 : (3 : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.three_le_T
    have hinv_T3 : (S.T : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hT3
    have hpow_n1 : ((S.T : ℝ) ^ (n + 1))⁻¹ = ((S.T : ℝ) ^ n)⁻¹ * (S.T : ℝ)⁻¹ := by
      rw [pow_succ, mul_inv]
    have hTn_nn : (0 : ℝ) ≤ ((S.T : ℝ) ^ n)⁻¹ := by positivity
    have hsub_le : ((S.T : ℝ) ^ n)⁻¹ * (S.T : ℝ)⁻¹ ≤ ((S.T : ℝ) ^ n)⁻¹ * (1 / 3) :=
      mul_le_mul_of_nonneg_left hinv_T3 hTn_nn
    rw [hpow_n1]
    linarith
  -- Step 9: Lower bound `θ_d(α', β') ≥ min(1, K_T⁻¹) d^{1 / λ_{v+1}}` for every active pair with `λ(α', β') ≥ λ_{v+1}`.
  have hK_T_ge1 : 1 ≤ K_T :=
    (st6.KStar (g + 1)).isPackageSeq_toSeq.2.trans
      ((st6.KStar (g + 1)).isPackageSeq_toSeq.1 (Nat.zero_le S.T))
  have step9 :
      ∀ α' β' : Fin n → ℕ,
        (α', β') ∈ PsetT n S.T Λ_v r1_tilde →
        lam_v1 ≤ pairWeight Λ_v α' β' →
        min 1 K_T⁻¹ * Real.rpow d_scale (1 / lam_v1) ≤
          thetaPair Λ_v r1_tilde d_scale α' β' := by
    intro α' β' hp' hlam_ge
    rw [thetaPair_eq_pairWeight]
    have hK_dom := st6.ops.Fren_dominates_KStar_succ S g
    have hc_bd : ‖jetCoeff r1_tilde α' β'‖ ≤ K_T :=
      norm_jetCoeff_le_toSeq_of_headWt_lt_one hR_gt_one ren_v.pre hK_dom hp'.2.1 hp'.1
    have hc_pos : 0 < ‖jetCoeff r1_tilde α' β'‖ := norm_pos_iff.mpr hp'.2.2.2
    let b' : ℕ := tailAbs Λ_v.length (α' + β')
    have hb'_ge1 : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hp'.2.2.1
    have hb'_pos : (0 : ℝ) < (b' : ℝ) := lt_of_lt_of_le zero_lt_one hb'_ge1
    have hinv_b'_le1 : 1 / (b' : ℝ) ≤ 1 := div_le_one_of_le₀ hb'_ge1 hb'_pos.le
    have hc_rpow : min 1 K_T⁻¹ ≤
        Real.rpow ‖jetCoeff r1_tilde α' β'‖ (-(1 / (b' : ℝ))) := by
      have hmax_bd : ‖jetCoeff r1_tilde α' β'‖ ≤ max 1 K_T := hc_bd.trans (le_max_right 1 K_T)
      have h1 : Real.rpow (max 1 K_T) (-(1 / (b' : ℝ))) ≤
          Real.rpow ‖jetCoeff r1_tilde α' β'‖ (-(1 / (b' : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hmax_bd (neg_nonpos.mpr (by positivity) : -(1 / (b' : ℝ)) ≤ 0)
      have h2 : (max 1 K_T)⁻¹ ≤ Real.rpow (max 1 K_T) (-(1 / (b' : ℝ))) := by
        change (max 1 K_T)⁻¹ ≤ (max 1 K_T) ^ (-(1 / (b' : ℝ)))
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        have hinv_le1 : ((max 1 K_T : ℝ)⁻¹) ≤ 1 :=
          inv_le_one_of_one_le₀ (le_max_left 1 K_T)
        have hinv_pos : (0 : ℝ) < (max 1 K_T : ℝ)⁻¹ := by positivity
        calc (max 1 K_T)⁻¹ = (max 1 K_T)⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (max 1 K_T)⁻¹ ^ (1 / (b' : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hinv_pos hinv_le1 hinv_b'_le1
      have hmin_eq : min 1 K_T⁻¹ = (max 1 K_T)⁻¹ := by
        rw [min_eq_right (inv_le_one_of_one_le₀ hK_T_ge1), max_eq_right hK_T_ge1]
      exact hmin_eq.symm ▸ h2.trans h1
    have hd_rpow : Real.rpow d_scale (1 / lam_v1) ≤
        Real.rpow d_scale (1 / pairWeight Λ_v α' β') := by
      have hpw_pos : 0 < pairWeight Λ_v α' β' := lt_of_lt_of_le hlam_v1_pos hlam_ge
      have hexp : 1 / pairWeight Λ_v α' β' ≤ 1 / lam_v1 :=
        one_div_le_one_div_of_le hlam_v1_pos hlam_ge
      exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_lt1.le hexp
    have hmin_nn : 0 ≤ min 1 K_T⁻¹ := le_min zero_le_one (by positivity)
    exact mul_le_mul hd_rpow hc_rpow hmin_nn (Real.rpow_nonneg hd_pos.le _) |>.trans_eq'
      (mul_comm _ _)
  -- Step 10: Strict comparison using `δ₀ ≤ δ_tr` excludes all minimizers `≥ λ_{v+1}`.
  have step10 :
      c1_flat⁻¹ * Real.rpow d_scale (1 / lam_v1 + ((S.T : ℝ) ^ n)⁻¹ / 6) <
        min 1 K_T⁻¹ * Real.rpow d_scale (1 / lam_v1) := by
    have hmax_pos : (0 : ℝ) < max 1 K_T := lt_of_lt_of_le zero_lt_one (le_max_left 1 K_T)
    have hrpow_tr : Real.rpow d_scale (((S.T : ℝ) ^ n)⁻¹ / 6) ≤
        Real.rpow δ_tr (((S.T : ℝ) ^ n)⁻¹ / 6) :=
      Real.rpow_le_rpow hd_pos.le hd_le_tr (by positivity)
    have hprod_lt : c1_flat⁻¹ * max 1 K_T * Real.rpow d_scale (((S.T : ℝ) ^ n)⁻¹ / 6) < 1 := by
      have h1 := mul_le_mul_of_nonneg_left hrpow_tr
        (mul_nonneg (inv_nonneg.mpr hc1_flat_pos.le) hmax_pos.le)
      exact h1.trans_lt htr2
    have hdiv_lt : c1_flat⁻¹ * Real.rpow d_scale (((S.T : ℝ) ^ n)⁻¹ / 6) < (max 1 K_T)⁻¹ := by
      have h1 : c1_flat⁻¹ * Real.rpow d_scale (((S.T : ℝ) ^ n)⁻¹ / 6) * max 1 K_T < 1 := by
        linarith
      exact (lt_div_iff₀ hmax_pos).mpr h1 |>.trans_eq (one_div _)
    have hmin_eq : min 1 K_T⁻¹ = (max 1 K_T)⁻¹ := by
      rw [min_eq_right (inv_le_one_of_one_le₀ hK_T_ge1), max_eq_right hK_T_ge1]
    have hmul_d := mul_lt_mul_of_pos_right (hdiv_lt.trans_eq hmin_eq.symm)
      (Real.rpow_pos_of_pos hd_pos (1 / lam_v1))
    calc c1_flat⁻¹ * Real.rpow d_scale (1 / lam_v1 + ((S.T : ℝ) ^ n)⁻¹ / 6)
        = c1_flat⁻¹ * Real.rpow d_scale (((S.T : ℝ) ^ n)⁻¹ / 6) * Real.rpow d_scale (1 / lam_v1) := by
          change c1_flat⁻¹ * d_scale ^ (1 / lam_v1 + ((S.T : ℝ) ^ n)⁻¹ / 6) =
            c1_flat⁻¹ * d_scale ^ (((S.T : ℝ) ^ n)⁻¹ / 6) * d_scale ^ (1 / lam_v1)
          rw [Real.rpow_add hd_pos]; ring
      _ < min 1 K_T⁻¹ * Real.rpow d_scale (1 / lam_v1) := hmul_d
  have hP_ne : (PsetT n S.T Λ_v r1_tilde).Nonempty := ⟨(α, β), step6.2.2.2.2.2.2.2.2.1⟩
  have hlt_pair :
      ∀ α' β' : Fin n → ℕ,
        (α', β') ∈ PsetT n S.T Λ_v r1_tilde →
        envelopeT S.T Λ_v r1_tilde d_scale =
          ENNReal.ofReal (thetaPair Λ_v r1_tilde d_scale α' β') →
        pairWeight Λ_v α' β' < lam_v1 := by
    intro α' β' hp' hAtt
    by_contra hnot
    have hge : lam_v1 ≤ pairWeight Λ_v α' β' := not_lt.mp hnot
    have hlow9 := step9 α' β' hp' hge
    have hpos9 : 0 < min 1 K_T⁻¹ * Real.rpow d_scale (1 / lam_v1) := by
      have hmin_pos : 0 < min 1 K_T⁻¹ := lt_min zero_lt_one (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hK_T_ge1))
      exact mul_pos hmin_pos (Real.rpow_pos_of_pos hd_pos _)
    have hθ_pos : 0 < thetaPair Λ_v r1_tilde d_scale α' β' := lt_of_lt_of_le hpos9 hlow9
    have henn : ENNReal.ofReal (thetaPair Λ_v r1_tilde d_scale α' β') ≤
        ENNReal.ofReal (c1_flat⁻¹ * Real.rpow d_scale (1 / lam_v1 + ((S.T : ℝ) ^ n)⁻¹ / 6)) := by
      rw [← hAtt]
      exact (envelopeT_le_tauT S.T Λ_v r1_tilde lam_bar hd_pos).trans step8.2
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hc1_flat_pos.le)
      (Real.rpow_nonneg hd_pos.le _))).mp henn
    exact lt_irrefl _ ((hlow9.trans hreal).trans_lt step10)
  refine ⟨hP_ne, ?_, hlt_pair⟩
  intro lam_min hmin
  have henv_lt : envelopeT S.T Λ_v r1_tilde d_scale < ⊤ :=
    envelopeT_lt_top_of_nonempty hP_ne d_scale
  have htau_lt : tauT S.T Λ_v r1_tilde lam_min d_scale < ⊤ := hmin ▸ henv_lt
  have hamp_ne : ampT S.T Λ_v r1_tilde lam_min ≠ ⊤ := by
    intro htop
    have hc_ne0 : ENNReal.ofReal (Real.rpow d_scale (1 / lam_min)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hd_pos _)).ne'
    have htau_top : tauT S.T Λ_v r1_tilde lam_min d_scale = ⊤ := by
      unfold tauT
      rw [htop, ENNReal.top_mul hc_ne0]
    exact htau_lt.ne htau_top
  have hF_ne : (FsetT n S.T Λ_v r1_tilde lam_min).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp =>
      hamp_ne ((ampT_eq_top_iff S.T Λ_v r1_tilde lam_min).mpr hemp)
  obtain ⟨⟨α', β'⟩, hp'F, hamp_eq⟩ := exists_mem_FsetT_eq_ampT hF_ne
  have hAtt : envelopeT S.T Λ_v r1_tilde d_scale =
      ENNReal.ofReal (thetaPair Λ_v r1_tilde d_scale α' β') := by
    rw [hmin]
    unfold tauT
    rw [hamp_eq]
    have hnn : 0 ≤ Real.rpow ‖jetCoeff r1_tilde α' β'‖
        (-(1 / (tailAbs Λ_v.length (α' + β') : ℝ))) :=
      Real.rpow_nonneg (norm_nonneg _) _
    rw [← ENNReal.ofReal_mul hnn, mul_comm, ← hp'F.2, ← thetaPair_eq_pairWeight]
  rw [← hp'F.2]
  exact hlt_pair α' β' hp'F.1 hAtt

end Catlin.C87.W7b
