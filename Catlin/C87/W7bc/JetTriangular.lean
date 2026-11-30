import Catlin.C87.W7bc.ConstantOrder
import Catlin.C87.W7bc.TowerDomains
import Catlin.C87.W7bb.NearIdComp
import Catlin.C87.W7bb.Shear
import Catlin.Cited.FaaDiBruno

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

private noncomputable def jtCcomp (n T : ℕ) : ℝ :=
  (nearIdComp n T).choose

private theorem one_le_jtCcomp (n T : ℕ) : 1 ≤ jtCcomp n T :=
  (nearIdComp n T).choose_spec.1

private noncomputable def jtC (n T : ℕ) (Ctow_next _C_E_star : ℝ) : ℝ :=
  2 + jtCcomp n T +
    (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * max 0 Ctow_next * (jtCcomp n T) ^ T

private theorem jtC_pos (n T : ℕ) (Ctow_next C_E_star : ℝ) :
    0 < jtC n T Ctow_next C_E_star := by
  unfold jtC
  have hcc : 0 ≤ jtCcomp n T := zero_le_one.trans (one_le_jtCcomp n T)
  have h1 : 0 ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * max 0 Ctow_next * (jtCcomp n T) ^ T :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (le_max_left 0 Ctow_next)) (pow_nonneg hcc T)
  linarith

private theorem fst_le_list_sum {m n : ℕ} :
    ∀ (L : _root_.List ((Fin m → ℕ) × Fin n)) {b : (Fin m → ℕ) × Fin n},
      b ∈ L → b.1 ≤ (L.map Prod.fst).sum
  | [], _, hb => by simp at hb
  | a :: tail, b, hb => by
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    rcases _root_.List.mem_cons.mp hb with rfl | htail
    · intro j; simp [Pi.add_apply]
    · intro j; exact le_trans (fst_le_list_sum tail htail j) (Nat.le_add_left _ _)

private theorem midxAbs_mono {m : ℕ} {μ α : Fin m → ℕ} (h : μ ≤ α) :
    midxAbs μ ≤ midxAbs α :=
  Finset.sum_le_sum fun j _ => h j

private theorem midxAbs_fst_sum {m n : ℕ} (L : _root_.List ((Fin m → ℕ) × Fin n)) :
    midxAbs (L.map Prod.fst).sum = (L.map (fun x => midxAbs x.1)).sum := by
  induction L with
  | nil => simp [midxAbs]
  | cons a tail ih =>
    simp only [_root_.List.map_cons, _root_.List.sum_cons, midxAbs, Pi.add_apply,
      Finset.sum_add_distrib] at ih ⊢
    omega

private theorem mem_le_midxAbs_fst_sum {m n : ℕ} :
    ∀ {L : _root_.List ((Fin m → ℕ) × Fin n)} {c : (Fin m → ℕ) × Fin n},
      c ∈ L → midxAbs c.1 ≤ (L.map (fun x => midxAbs x.1)).sum
  | [], _, hc => by simp at hc
  | y :: ys, c, hc => by
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    rcases _root_.List.mem_cons.mp hc with rfl | hys
    · exact Nat.le_add_right _ _
    · exact (mem_le_midxAbs_fst_sum hys).trans (Nat.le_add_left _ _)

private theorem midxAbs_lt_of_mem_ge_two {m n : ℕ}
    {L : _root_.List ((Fin m → ℕ) × Fin n)}
    (hlen : 2 ≤ L.length) (hne : ∀ x ∈ L, x.1 ≠ 0)
    {b : (Fin m → ℕ) × Fin n} (hb : b ∈ L) :
    midxAbs b.1 < midxAbs (L.map Prod.fst).sum := by
  rw [midxAbs_fst_sum]
  induction L with
  | nil => simp at hb
  | cons a tail _ =>
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    rcases _root_.List.mem_cons.mp hb with rfl | htail
    · have htail_ne : tail ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen
      obtain ⟨c, hc⟩ := _root_.List.exists_mem_of_ne_nil tail htail_ne
      have hc_pos : 1 ≤ midxAbs c.1 := by
        have hc0 := hne c (_root_.List.mem_cons_of_mem _ hc)
        by_contra hlt
        have h0 : midxAbs c.1 = 0 := by omega
        apply hc0; funext j
        have hj : c.1 j ≤ midxAbs c.1 :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change c.1 j = 0; omega
      have hc_le : midxAbs c.1 ≤ (tail.map (fun x => midxAbs x.1)).sum :=
        mem_le_midxAbs_fst_sum hc
      omega
    · have ha_pos : 1 ≤ midxAbs a.1 := by
        have ha0 := hne a _root_.List.mem_cons_self
        by_contra hlt
        have h0 : midxAbs a.1 = 0 := by omega
        apply ha0; funext j
        have hj : a.1 j ≤ midxAbs a.1 :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change a.1 j = 0; omega
      have hle_tail : midxAbs b.1 ≤ (tail.map (fun x => midxAbs x.1)).sum :=
        mem_le_midxAbs_fst_sum htail
      omega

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

private theorem pre_r1_satisfiesP1_and_P2At {n T p μ : ℕ} {R : ℝ} (hR1 : 1 < R)
    {S_pt : StandingData n} (hST : S_pt.T = T) {K : ConstPackage}
    (pre : PreTrackedNoIvX R S_pt K p μ) :
    SatisfiesP1 T (pre.rSys ⟨0, S_pt.n_pos⟩) ∧
    ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → SatisfiesP2At T j (pre.rSys ⟨0, S_pt.n_pos⟩) := by
  let r1 : Cn n → ℝ := pre.rSys ⟨0, S_pt.n_pos⟩
  have hr1_cd : ContDiffOn ℝ ∞ (cplx r1) (polydiscR n R) := pre.smooth_r1.cplx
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
  have h0_R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR (zero_lt_one.trans hR1)
  have hev : cplx r1 =ᶠ[nhds 0] (fun w => qfn1 w + qfn2 w) + cplx pre.R₁ := by
    filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
    change ((pre.rSys ⟨0, S_pt.n_pos⟩ w : ℝ) : ℂ) = qfn1 w + qfn2 w + (pre.R₁ w : ℂ)
    rw [pre.cl_v_eq w hw]
    push_cast
    simp only [qfn1, qfn2, qterm]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)) rfl
    split_ifs <;> simp
  have hwirt_split : ∀ α β : Fin n → ℕ,
      wirt α β (cplx r1) 0 =
        wirt α β qfn1 0 + (∑ k : Fin n, wirt α β (qterm k) 0) + wirt α β (cplx pre.R₁) 0 := by
    intro α β
    have hq12_eq : (fun w => qfn1 w + qfn2 w) = qfn1 + qfn2 := rfl
    rw [wirt_congr_of_eventuallyEq α β hev,
      wirt_add_on α β ((hq1_cd.mono (Set.subset_univ _)).add (hq2_cd.mono (Set.subset_univ _)))
        hR1_cd (isOpen_polydiscR R) (by simp) h0_R,
      hq12_eq, wirt_add_on α β hq1_cd hq2_cd isOpen_univ (by simp) (Set.mem_univ 0),
      wirt_sum_on α β Finset.univ (fun k _ => hqt_cd k) isOpen_univ (by simp) (Set.mem_univ 0)]
  have hr1_zero : r1 0 = 0 := by
    change pre.rSys ⟨0, S_pt.n_pos⟩ 0 = 0
    rw [pre.cl_ii_r1 0 h0_R, pre.cl_ii_origin, S_pt.r_z₀'_eq_zero, mul_zero]
  have hr1_dz0 : dz ⟨0, S_pt.n_pos⟩ (cplx r1) 0 = 1 := by
    have hdz_w : dz ⟨0, S_pt.n_pos⟩ (cplx r1) 0 =
        wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx r1) 0 := by
      have := dz_wirt_on ⟨0, S_pt.n_pos⟩ 0 0 hr1_cd (isOpen_polydiscR R) (by simp) h0_R
      simpa [Catlin.wirtDir_zero] using this
    rw [hdz_w, hwirt_split (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0]
    have h1 : wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 qfn1 0 = 1 := by
      simp [qfn1, wirt_two_re_at_zero]
    have h2 : (∑ k : Fin n, wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (qterm k) 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · have hqeq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
        rw [hqeq, wirt_normSq_at_zero]
        have hne : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
          have := congrFun h k; simp at this
        simp [hne]
      · have hqeq : qterm k = (0 : Cn n → ℂ) := funext fun w => by simp [qterm, hk]
        rw [hqeq]; exact wirt_zero_fn_all _ _ 0
    have h3 : wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx pre.R₁) 0 = 0 := by
      have hev_d : dz ⟨0, S_pt.n_pos⟩ (cplx pre.R₁) 0 =
          wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx pre.R₁) 0 := by
        have := dz_wirt_on ⟨0, S_pt.n_pos⟩ 0 0 hR1_cd (isOpen_polydiscR R) (by simp) h0_R
        simpa [Catlin.wirtDir_zero] using this
      rw [← hev_d]
      have hd0 : DifferentiableAt ℝ pre.R₁ 0 :=
        (pre.cl_v_smooth.differentiableOn (by simp) 0 h0_R).differentiableAt
          ((isOpen_polydiscR R).mem_nhds h0_R)
      have hc : HasFDerivAt (cplx pre.R₁) (0 : Cn n →L[ℝ] ℂ) 0 := by
        have h := (Complex.ofRealCLM.hasFDerivAt.comp 0 hd0.hasFDerivAt)
        rwa [pre.cl_v_dzero, ContinuousLinearMap.comp_zero] at h
      simp [dz, Catlin.dzDir, hc.fderiv]
    rw [h1, h2, h3, add_zero, add_zero]
  have hr1_PJ : SatisfiesPJ T ⟨0, S_pt.n_pos⟩ r1 := by
    intro α hα1 hαT hα_zero
    rw [hwirt_split α 0]
    have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα1
    have hα0 : α ⟨0, S_pt.n_pos⟩ = 0 := hα_zero ⟨0, S_pt.n_pos⟩ le_rfl
    have hne : α ≠ Pi.single ⟨0, S_pt.n_pos⟩ 1 := fun h => by
      have := congrFun h ⟨0, S_pt.n_pos⟩
      simp [hα0] at this
    have h1 : wirt α 0 qfn1 0 = 0 := by simp [qfn1, wirt_two_re_at_zero, hne, hα_ne]
    have h2 : (∑ k : Fin n, wirt α 0 (qterm k) 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · have hqeq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
        rw [hqeq, wirt_normSq_at_zero]
        have hne0 : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
          have := congrFun h k; simp at this
        simp [hne0]
      · have hqeq : qterm k = (0 : Cn n → ℂ) := funext fun w => by simp [qterm, hk]
        rw [hqeq]; exact wirt_zero_fn_all _ _ 0
    have h3 : wirt α 0 (cplx pre.R₁) 0 = 0 := pre.cl_v_a α hα0 hα1 (by omega)
    rw [h1, h2, h3, add_zero, add_zero]
  refine ⟨⟨hr1_zero, fun _ => ⟨hr1_dz0, hr1_PJ⟩⟩, fun j hj1 hjp => ⟨?_, ?_⟩⟩
  · have hdz_dzbar : dz j (dzbar j (cplx r1)) 0 =
        wirt (Pi.single j 1) (Pi.single j 1) (cplx r1) 0 := by
      have hev_bar : dzbar j (cplx r1) =ᶠ[nhds 0] wirt 0 (Pi.single j 1) (cplx r1) := by
        filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
        have h1 := dzbar_wirt_on j 0 0 hr1_cd (isOpen_polydiscR R) (by simp) hw
        simpa [Catlin.wirtDir_zero] using h1
      have hdz_w : dz j (wirt 0 (Pi.single j 1) (cplx r1)) 0 =
          wirt (Pi.single j 1) (Pi.single j 1) (cplx r1) 0 := by
        have := dz_wirt_on j 0 (Pi.single j 1) hr1_cd (isOpen_polydiscR R) (by simp) h0_R
        simpa using this
      rw [dz_congr_of_eventuallyEq hev_bar j, hdz_w]
    rw [hdz_dzbar, hwirt_split (Pi.single j 1) (Pi.single j 1)]
    have hne : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := fun h => by
      have := congrFun h j; simp at this
    have h1 : wirt (Pi.single j 1) (Pi.single j 1) qfn1 0 = 0 := by
      simp [qfn1, wirt_two_re_at_zero, hne]
    have h2 : (∑ k : Fin n, wirt (Pi.single j 1) (Pi.single j 1) (qterm k) 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · have hqeq : qterm j = fun w => (‖w j‖ : ℂ) ^ 2 :=
          funext fun w => by simp [qterm, hj1, hjp]
        rw [hqeq, wirt_normSq_at_zero]; simp
      · intro k _ hkj
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
        · have hqeq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
          rw [hqeq, wirt_normSq_at_zero]
          have hne_kj : (Pi.single j 1 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
            have := congrFun h j; simp [hkj.symm] at this
          simp [hne_kj]
        · have hqeq : qterm k = (0 : Cn n → ℂ) := funext fun w => by simp [qterm, hk]
          rw [hqeq]; exact wirt_zero_fn_all _ _ 0
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    have h3 : wirt (Pi.single j 1) (Pi.single j 1) (cplx pre.R₁) 0 = 0 := by
      have hev_R1 : dzbar j (cplx pre.R₁) =ᶠ[nhds 0] wirt 0 (Pi.single j 1) (cplx pre.R₁) := by
        filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
        have h1 := dzbar_wirt_on j 0 0 hR1_cd (isOpen_polydiscR R) (by simp) hw
        simpa [Catlin.wirtDir_zero] using h1
      have hdz_R1 : dz j (wirt 0 (Pi.single j 1) (cplx pre.R₁)) 0 =
          wirt (Pi.single j 1) (Pi.single j 1) (cplx pre.R₁) 0 := by
        have := dz_wirt_on j 0 (Pi.single j 1) hR1_cd (isOpen_polydiscR R) (by simp) h0_R
        simpa using this
      rw [← hdz_R1, ← dz_congr_of_eventuallyEq hev_R1 j]
      exact pre.cl_v_b j hj1 hjp
    rw [h1, h2, h3, zero_add, add_zero]
  · rw [satisfiesLJ_iff_unitMidx]
    intro α hα1 hαT hα_zero
    rw [hwirt_split α (unitMidx j)]
    have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα1
    have hj_ne : unitMidx j ≠ 0 := fun h0 => by
      have := congrFun h0 j; simp [unitMidx] at this
    have h1 : wirt α (unitMidx j) qfn1 0 = 0 := by
      simp [qfn1, wirt_two_re_at_zero, hα_ne, hj_ne]
    have h2 : (∑ k : Fin n, wirt α (unitMidx j) (qterm k) 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · have hqeq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
        rw [hqeq, wirt_normSq_at_zero]
        by_cases hkj : k = j
        · subst hkj
          have hne : α ≠ Pi.single k 1 := fun h => by
            have := congrFun h k; rw [hα_zero k le_rfl] at this; simp at this
          simp [hne]
        · have hne : unitMidx j ≠ Pi.single k 1 := fun h => by
            have := congrFun h j; simp [unitMidx, Ne.symm hkj] at this
          simp [hne]
      · have hqeq : qterm k = (0 : Cn n → ℂ) := funext fun w => by simp [qterm, hk]
        rw [hqeq]; exact wirt_zero_fn_all _ _ 0
    have h3 : wirt α (unitMidx j) (cplx pre.R₁) 0 = 0 := by
      rw [wirt_single_bar_eq]
      exact pre.cl_v_c j α hj1 hjp (by omega) hα_zero
    rw [h1, h2, h3, zero_add, add_zero]

private theorem pre_rk_satisfiesPJ {n T p μ : ℕ} {R : ℝ} (hR1 : 1 < R)
    {S_pt : StandingData n} (hST : S_pt.T = T) {K : ConstPackage}
    (pre : PreTrackedNoIvX R S_pt K p μ) {k : Fin n} (hk_p : p + 1 ≤ k.val) (hk_μ : k.val < μ) :
    dz k (cplx (pre.rSys k)) 0 = 1 ∧ SatisfiesPJ T k (pre.rSys k) := by
  let rk : Cn n → ℝ := pre.rSys k
  have hrk_cd : ContDiffOn ℝ ∞ (cplx rk) (polydiscR n R) :=
    (pre.smooth_rk k hk_p hk_μ).cplx
  let qfn : Cn n → ℂ := fun w => 2 * ((w k).re : ℂ)
  have hq_cd : ContDiffOn ℝ ∞ qfn Set.univ := by
    have heq : qfn = (fun w : Cn n => w k) + (fun w : Cn n => conj (w k)) :=
      funext fun w => by
        apply Complex.ext <;> (simp [qfn, Complex.ofReal_re, Complex.ofReal_im]; try ring)
    rw [heq]
    exact (((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
      (Complex.conjCLE.contDiff.comp
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
  have hRk_cd : ContDiffOn ℝ ∞ (cplx (pre.Rk k)) (polydiscR n R) :=
    (pre.cl_vi_smooth k hk_p hk_μ).cplx
  have h0_R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR (zero_lt_one.trans hR1)
  have hev : cplx rk =ᶠ[nhds 0] qfn + cplx (pre.Rk k) := by
    filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
    change ((pre.rSys k w : ℝ) : ℂ) = qfn w + (pre.Rk k w : ℂ)
    rw [pre.cl_vi_eq k hk_p hk_μ w hw]
    push_cast
    simp [qfn]
  have hwirt_split : ∀ α β : Fin n → ℕ,
      wirt α β (cplx rk) 0 = wirt α β qfn 0 + wirt α β (cplx (pre.Rk k)) 0 := by
    intro α β
    rw [wirt_congr_of_eventuallyEq α β hev,
      wirt_add_on α β (hq_cd.mono (Set.subset_univ _)) hRk_cd (isOpen_polydiscR R) (by simp) h0_R]
  refine ⟨?_, ?_⟩
  · have hdz_rk : dz k (cplx rk) 0 = wirt (Pi.single k 1) 0 (cplx rk) 0 := by
      have := dz_wirt_on k 0 0 hrk_cd (isOpen_polydiscR R) (by simp) h0_R
      simpa [Catlin.wirtDir_zero] using this
    change dz k (cplx rk) 0 = 1
    rw [hdz_rk, hwirt_split (Pi.single k 1) 0]
    have h1 : wirt (Pi.single k 1) 0 qfn 0 = 1 := by simp [qfn, wirt_two_re_at_zero]
    have h2 : wirt (Pi.single k 1) 0 (cplx (pre.Rk k)) 0 = 0 := by
      have hdz_Rk : dz k (cplx (pre.Rk k)) 0 = wirt (Pi.single k 1) 0 (cplx (pre.Rk k)) 0 := by
        have := dz_wirt_on k 0 0 hRk_cd (isOpen_polydiscR R) (by simp) h0_R
        simpa [Catlin.wirtDir_zero] using this
      rw [← hdz_Rk]
      exact pre.cl_vi_b k hk_p hk_μ
    rw [h1, h2, add_zero]
  · intro α hα1 hαT hα_zero
    rw [hwirt_split α 0]
    have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα1
    have hαk : α k = 0 := hα_zero k le_rfl
    have hne : α ≠ Pi.single k 1 := fun h => by
      have := congrFun h k; simp [hαk] at this
    have h1 : wirt α 0 qfn 0 = 0 := by simp [qfn, wirt_two_re_at_zero, hne, hα_ne]
    have h2 : wirt α 0 (cplx (pre.Rk k)) 0 = 0 :=
      pre.cl_vi_a k hk_p hk_μ α hα1 (by omega) hα_zero
    rw [h1, h2, add_zero]

private theorem jetTriangular_step9 {n : ℕ} (hn_pos : 0 < n) (T : ℕ) (hT3 : 3 ≤ T)
    (R_next : ℝ) (hR_pos : 0 < R_next)
    (K_map : Cn n → Cn n) (hK_hol : Differentiable ℂ K_map) (hK0 : K_map 0 = 0)
    (f_v f_succ : Cn n → ℝ)
    (hfv_cd : ContDiffOn ℝ (T : ℕ) (cplx f_v) (polydiscR n R_next))
    (c_prod : ℝ) (hrel : ∀ z ∈ polydiscR n R_next, c_prod * f_succ z = f_v (K_map z))
    (hfv_p1 : SatisfiesP1 T f_v) (hfs_p1 : SatisfiesP1 T f_succ) :
    ∀ (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ T - 1 →
      ν ⟨0, hn_pos⟩ = 0 → wirt ν 0 (fun w => K_map w ⟨0, hn_pos⟩) 0 = 0 := by
  let U₀ : Set (Cn n) := polydiscR n R_next
  let V₀ : Set (Cn n) := U₀ ∩ K_map ⁻¹' U₀
  have hU₀_open : IsOpen U₀ := isOpen_polydiscR R_next
  have hV₀_open : IsOpen V₀ := hU₀_open.inter (hU₀_open.preimage hK_hol.continuous)
  have h0_U₀ : (0 : Cn n) ∈ U₀ := zero_mem_polydiscR hR_pos
  have h0_V₀ : (0 : Cn n) ∈ V₀ := ⟨h0_U₀, by change K_map 0 ∈ U₀; rw [hK0]; exact h0_U₀⟩
  have hMaps_V₀ : Set.MapsTo K_map V₀ U₀ := fun _ hx => hx.2
  have hind : ∀ d : ℕ, ∀ ν : Fin n → ℕ, midxAbs ν = d →
      1 ≤ midxAbs ν → midxAbs ν ≤ T - 1 →
      ν ⟨0, hn_pos⟩ = 0 → wirt ν 0 (fun w => K_map w ⟨0, hn_pos⟩) 0 = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro ν hν_eq hν1 hνT hν0
      have hν_ne : ν ≠ 0 := fun h0 => by simp [h0] at hν1
      have hsplit := Catlin.Cited.faaDiBruno_split_single_hol hV₀_open hU₀_open
        hK_hol.differentiableOn hMaps_V₀ hfv_cd hν_ne (by omega) h0_V₀
      rw [hK0] at hsplit
      have hev_f : (cplx f_v) ∘ K_map =ᶠ[nhds 0] fun z => (c_prod : ℂ) * cplx f_succ z := by
        filter_upwards [hU₀_open.mem_nhds h0_U₀] with z hz
        change ((f_v (K_map z) : ℝ) : ℂ) = (c_prod : ℂ) * ((f_succ z : ℝ) : ℂ)
        rw [← hrel z hz]
        push_cast; rfl
      have hlhs : wirt ν 0 ((cplx f_v) ∘ K_map) 0 = 0 := by
        rw [wirt_congr_of_eventuallyEq ν 0 hev_f, wirt_const_mul]
        dsimp only
        have hP1 := (hfs_p1.2 hn_pos).2 ν hν1 (by omega) (fun j hj => by
          have hj0 : j = ⟨0, hn_pos⟩ := Fin.ext (Nat.le_zero.mp hj)
          simpa [hj0] using hν0)
        simp [hP1]
      have hrhs_lin :
          (∑ k : Fin n, dz k (cplx f_v) 0 * wirt ν 0 (fun y => K_map y k) 0) =
            wirt ν 0 (fun y => K_map y ⟨0, hn_pos⟩) 0 := by
        rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
        · rw [(hfv_p1.2 hn_pos).1, one_mul]
        · intro k _ hk
          have hk_gt : (⟨0, hn_pos⟩ : Fin n) < k :=
            lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le k.val)) hk.symm
          rw [(hfv_p1.2 hn_pos).2.dz_zero_of_gt (by omega : 1 ≤ T) hk_gt, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hrhs_ho :
          (∑ t ∈ (Catlin.Cited.faaTerms n n ν 0).filter
              (fun t => decide (2 ≤ midxAbs t.α)),
            (t.coeff : ℂ) * wirt t.α t.β (cplx f_v) 0 *
              t.holProd K_map 0 * t.antiProd K_map 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [Finset.mem_filter, decide_eq_true_eq] at ht
        obtain ⟨ht_mem, hα2⟩ := ht
        obtain ⟨_, htβ⟩ := Catlin.Cited.faaTerms_anti_zero ht_mem
        rw [htβ]
        by_cases htα0 : t.α ⟨0, hn_pos⟩ = 0
        · have hα1 : 1 ≤ midxAbs t.α := by omega
          have hαT : midxAbs t.α ≤ T :=
            (Catlin.Cited.faaTerms_midxAbs_α ht_mem).1.trans (by omega)
          have hf0 := (hfv_p1.2 hn_pos).2 t.α hα1 hαT fun j hj => by
            have hj0 : j = ⟨0, hn_pos⟩ := Fin.ext (Nat.le_zero.mp hj)
            simpa [hj0] using htα0
          simp [hf0]
        · have hpos : 0 < t.α ⟨0, hn_pos⟩ := Nat.pos_of_ne_zero htα0
          rw [t.α_apply ⟨0, hn_pos⟩, _root_.List.countP_pos_iff] at hpos
          obtain ⟨b, hb_mem, hb_eq⟩ := hpos
          have hb2 : b.2 = ⟨0, hn_pos⟩ := of_decide_eq_true hb_eq
          have hb_ne : b.1 ≠ 0 := Catlin.Cited.faaTerms_holBlocks_nonempty ht_mem b hb_mem
          have hb1 : 1 ≤ midxAbs b.1 := by
            by_contra hlt
            have h0 : midxAbs b.1 = 0 := by omega
            apply hb_ne; funext j
            have hj : b.1 j ≤ midxAbs b.1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            change b.1 j = 0; omega
          have hsum_ν := Catlin.Cited.faaTerms_holBlocks_sum ht_mem
          have hb_le_ν : b.1 ≤ ν := hsum_ν ▸ fst_le_list_sum t.holBlocks hb_mem
          have hle0 := hb_le_ν ⟨0, hn_pos⟩
          rw [hν0] at hle0
          have hb0 : b.1 ⟨0, hn_pos⟩ = 0 := Nat.eq_zero_of_le_zero hle0
          have hlen2 : 2 ≤ t.holBlocks.length := by simpa [t.midxAbs_α] using hα2
          have hb_lt : midxAbs b.1 < d := by
            rw [← hν_eq, ← hsum_ν]
            exact midxAbs_lt_of_mem_ge_two hlen2
              (Catlin.Cited.faaTerms_holBlocks_nonempty ht_mem) hb_mem
          have hb_zero : wirt b.1 0 (fun y => K_map y b.2) 0 = 0 := by
            rw [hb2]
            exact ih (midxAbs b.1) hb_lt b.1 rfl hb1 ((midxAbs_mono hb_le_ν).trans hνT) hb0
          have hprod0 : t.holProd K_map 0 = 0 := t.holProd_eq_zero_of_mem hb_mem hb_zero
          simp [hprod0]
      rw [hlhs, hrhs_lin, hrhs_ho, add_zero] at hsplit
      exact hsplit.symm
  exact fun ν hν1 hνT hν0 => hind (midxAbs ν) ν rfl hν1 hνT hν0

private theorem jetTriangular_step10 {n : ℕ} (T : ℕ) (hT3 : 3 ≤ T)
    (R_next : ℝ) (hR_pos : 0 < R_next)
    (K_map : Cn n → Cn n) (hK_hol : Differentiable ℂ K_map) (hK0 : K_map 0 = 0)
    (f_v : Cn n → ℝ)
    (hfv_cd : ContDiffOn ℝ (T : ℕ) (cplx f_v) (polydiscR n R_next)) :
    ∀ (i : Fin n) (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ T - 1 →
      wirt ν (Pi.single i 1) ((cplx f_v) ∘ K_map) 0 =
        (∑ k : Fin n, ∑ k' : Fin n,
          dz k (dzbar k' (cplx f_v)) 0 * wirt ν 0 (fun y => K_map y k) 0 *
            conj (dz i (fun y => K_map y k') 0)) +
        ∑ t ∈ (Catlin.Cited.faaTerms n n ν (Pi.single i 1)).filter
            (fun t => decide (2 ≤ midxAbs t.α)),
          (t.coeff : ℂ) * wirt t.α t.β (cplx f_v) 0 *
            t.holProd K_map 0 * t.antiProd K_map 0 := by
  intro i ν hν1 hνT
  let U₀ : Set (Cn n) := polydiscR n R_next
  let V₀ : Set (Cn n) := U₀ ∩ K_map ⁻¹' U₀
  have hU₀_open : IsOpen U₀ := isOpen_polydiscR R_next
  have hV₀_open : IsOpen V₀ := hU₀_open.inter (hU₀_open.preimage hK_hol.continuous)
  have h0_U₀ : (0 : Cn n) ∈ U₀ := zero_mem_polydiscR hR_pos
  have h0_V₀ : (0 : Cn n) ∈ V₀ := ⟨h0_U₀, by change K_map 0 ∈ U₀; rw [hK0]; exact h0_U₀⟩
  have hMaps_V₀ : Set.MapsTo K_map V₀ U₀ := fun _ hx => hx.2
  have hν_ne : ν ≠ 0 := fun h0 => by simp [h0] at hν1
  have hsplit := Catlin.Cited.faaDiBruno_split_single_hol_unit_anti hV₀_open hU₀_open
    hK_hol.differentiableOn hMaps_V₀ hfv_cd hν_ne i (by omega) h0_V₀
  rw [hK0] at hsplit
  exact hsplit

private theorem jetTriangular_diag_ne {n : ℕ} (v : ℕ) (hv_lt_n : v < n)
    (K_map Θ_L_tilde Θ_L_tilde_inv Θ_R_tilde Θ_R_tilde_inv X : Cn n → Cn n)
    (hX_hol : Differentiable ℂ X)
    (hK_eq : K_map = Θ_L_tilde_inv ∘ X)
    (hΘ_L_hol : Differentiable ℂ Θ_L_tilde)
    (hΘ_L_inv_hol : Differentiable ℂ Θ_L_tilde_inv)
    (hΘ_L_upper : IsUpperTriangularMap Θ_L_tilde)
    (hΘ_L_inv_upper : IsUpperTriangularMap Θ_L_tilde_inv)
    (hΘ_L_rInv : Function.RightInverse Θ_L_tilde_inv Θ_L_tilde)
    (hΘ_R_hol : Differentiable ℂ Θ_R_tilde)
    (hΘ_R_inv_hol : Differentiable ℂ Θ_R_tilde_inv)
    (hΘ_R_upper : IsUpperTriangularMap Θ_R_tilde)
    (hΘ_R_inv_upper : IsUpperTriangularMap Θ_R_tilde_inv)
    (hΘ_R_lInv : Function.LeftInverse Θ_R_tilde_inv Θ_R_tilde)
    (hX_head : ∀ (m : Fin n), m.val < v →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ w : Cn n, X w m = (c : ℂ) * Θ_R_tilde w m)
    (hX_tail : ∀ (k : Fin n), v ≤ k.val → DependsOnTailFrom ⟨v, hv_lt_n⟩ (fun y => X y k))
    (i : Fin n) (hiv : i.val < v) :
    dz i (fun y => K_map y i) 0 ≠ 0 := by
  have hX_coord_diff : DifferentiableAt ℝ (fun u : Cn n => Θ_L_tilde_inv u i) (X 0) :=
    (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp
      hΘ_L_inv_hol (X 0)).hasFDerivAt.restrictScalars ℝ).differentiableAt
  have hK_chain : dz i (fun y => K_map y i) 0 =
      ∑ k : Fin n, dz k (fun u => Θ_L_tilde_inv u i) (X 0) * dz i (fun y => X y k) 0 := by
    have heq : (fun y : Cn n => K_map y i) = (fun u => Θ_L_tilde_inv u i) ∘ X := by
      funext y; simp [hK_eq]
    rw [heq]
    exact dz_comp_holomorphic hX_coord_diff (hX_hol 0) i
  rw [hK_chain, Finset.sum_eq_single i]
  · have hL_ne : dz i (fun u => Θ_L_tilde_inv u i) (X 0) ≠ 0 :=
      (hΘ_L_upper.inv_of_bihol hΘ_L_hol hΘ_L_inv_hol hΘ_L_rInv).2 i (X 0)
    have hR_ne : dz i (fun y => Θ_R_tilde y i) 0 ≠ 0 :=
      (hΘ_R_inv_upper.inv_of_bihol hΘ_R_inv_hol hΘ_R_hol hΘ_R_lInv).2 i 0
    obtain ⟨c, hc_ne, hXi⟩ := hX_head i hiv
    have hXi_fn : (fun y : Cn n => X y i) = fun y => (c : ℂ) * Θ_R_tilde y i := funext hXi
    have hXi_dz : dz i (fun y => X y i) 0 = (c : ℂ) * dz i (fun y => Θ_R_tilde y i) 0 := by
      rw [hXi_fn]
      exact dz_const_mul _ _ _ 0
    have hc_ne_C : (c : ℂ) ≠ 0 := by exact_mod_cast hc_ne
    rw [hXi_dz]
    exact mul_ne_zero hL_ne (mul_ne_zero hc_ne_C hR_ne)
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [(hΘ_L_inv_upper i).dz_zero_of_lt hlt (X 0), zero_mul]
    · have hX_zero : dz i (fun y => X y k) 0 = 0 := by
        by_cases hkv : k.val < v
        · obtain ⟨c, _, hXk⟩ := hX_head k hkv
          have hXk_fn : (fun y : Cn n => X y k) = fun y => (c : ℂ) * Θ_R_tilde y k := funext hXk
          rw [hXk_fn, dz_const_mul, (hΘ_R_upper k).dz_zero_of_lt hgt 0, mul_zero]
        · exact (hX_tail k (Nat.le_of_not_lt hkv)).dz_zero_of_lt hiv 0
      rw [hX_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem jetTriangular_step11_13 {n : ℕ} (hn_pos : 0 < n) (T : ℕ) (hT3 : 3 ≤ T)
    (R_next : ℝ) (hR_pos : 0 < R_next) (v p_v : ℕ) (hv_lt_n : v < n)
    (K_map : Cn n → Cn n) (hK_hol : Differentiable ℂ K_map) (hK0 : K_map 0 = 0)
    (hK_lt : ∀ (m : Fin n), m.val < v → DependsOnTailFrom m (fun w => K_map w m))
    (hK_ge : ∀ (i : Fin n), v ≤ i.val → DependsOnTailFrom ⟨v, hv_lt_n⟩ (fun w => K_map w i))
    (hdiag_ne : ∀ (i : Fin n), i.val < v → dz i (fun y => K_map y i) 0 ≠ 0)
    (f_v f_succ : Cn n → ℝ)
    (hfv_cd : ContDiffOn ℝ (T : ℕ) (cplx f_v) (polydiscR n R_next))
    (rSys_v rSys_succ : Fin n → Cn n → ℝ)
    (hr_cd : ∀ (i : Fin n), p_v + 1 ≤ i.val → i.val < v →
      ContDiffOn ℝ (T : ℕ) (cplx (rSys_v i)) (polydiscR n R_next))
    (c0 : ℝ) (hrel0 : ∀ z ∈ polydiscR n R_next, c0 * f_succ z = f_v (K_map z))
    (ci : Fin n → ℝ) (hreli : ∀ (i : Fin n), p_v + 1 ≤ i.val → i.val < v →
      ∀ z ∈ polydiscR n R_next, ci i * rSys_succ i z = rSys_v i (K_map z))
    (hfv_p1 : SatisfiesP1 T f_v) (hfs_p1 : SatisfiesP1 T f_succ)
    (hP2 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p_v → SatisfiesP2At T j f_v ∧ SatisfiesP2At T j f_succ)
    (hPJ : ∀ (i : Fin n), p_v + 1 ≤ i.val → i.val < v →
      (dz i (cplx (rSys_v i)) 0 = 1 ∧ SatisfiesPJ T i (rSys_v i)) ∧
      (dz i (cplx (rSys_succ i)) 0 = 1 ∧ SatisfiesPJ T i (rSys_succ i))) :
    ∀ (i : Fin n), 1 ≤ i.val → i.val < v →
      ∀ (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ T - 1 →
        (∀ j : Fin n, j ≤ i → ν j = 0) →
        wirt ν 0 (fun w => K_map w i) 0 = 0 := by
  let U₀ : Set (Cn n) := polydiscR n R_next
  let V₀ : Set (Cn n) := U₀ ∩ K_map ⁻¹' U₀
  have hU₀_open : IsOpen U₀ := isOpen_polydiscR R_next
  have hV₀_open : IsOpen V₀ := hU₀_open.inter (hU₀_open.preimage hK_hol.continuous)
  have h0_U₀ : (0 : Cn n) ∈ U₀ := zero_mem_polydiscR hR_pos
  have h0_V₀ : (0 : Cn n) ∈ V₀ := ⟨h0_U₀, by change K_map 0 ∈ U₀; rw [hK0]; exact h0_U₀⟩
  have hMaps_V₀ : Set.MapsTo K_map V₀ U₀ := fun _ hx => hx.2
  have step9 := jetTriangular_step9 hn_pos T hT3 R_next hR_pos K_map hK_hol hK0
    f_v f_succ hfv_cd c0 hrel0 hfv_p1 hfs_p1
  have step10 := jetTriangular_step10 T hT3 R_next hR_pos K_map hK_hol hK0 f_v hfv_cd
  have hind_i : ∀ m_val : ℕ, ∀ (i : Fin n), i.val = m_val →
      1 ≤ i.val → i.val < v →
      ∀ (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ T - 1 →
        (∀ j : Fin n, j ≤ i → ν j = 0) →
        wirt ν 0 (fun w => K_map w i) 0 = 0 := by
    intro m_val
    induction m_val using Nat.strong_induction_on with
    | _ m_val ih_i =>
      intro i hi_eq hi1 hiv
      have hlt_i : ∀ (k : Fin n), k < i →
          ∀ (μ : Fin n → ℕ), 1 ≤ midxAbs μ → midxAbs μ ≤ T - 1 →
            (∀ j : Fin n, j ≤ k → μ j = 0) →
            wirt μ 0 (fun w => K_map w k) 0 = 0 := by
        intro k hki μ hμ1 hμT hμ_zero
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, hn_pos⟩ := Fin.ext hk0
          rw [hk_eq]
          exact step9 μ hμ1 hμT (by simpa [hk_eq] using hμ_zero k le_rfl)
        · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
          have hkv : k.val < v := lt_trans hki hiv
          have hki_val : k.val < m_val := hi_eq ▸ hki
          exact ih_i k.val hki_val k rfl hk1 hkv μ hμ1 hμT hμ_zero
      have hstep11 : ∀ (k' : Fin n), k' ≠ i → dz i (fun y => K_map y k') 0 = 0 := by
        intro k' hk'
        rcases lt_or_gt_of_ne hk' with hlt | hgt
        · rw [← wirt_unitMidx_left i (fun y => K_map y k')]
          have hunit1 : 1 ≤ midxAbs (unitMidx i) := by simp
          have hunitT : midxAbs (unitMidx i) ≤ T - 1 := by
            simp only [midxAbs_unitMidx]
            omega
          refine hlt_i k' hlt (unitMidx i) hunit1 hunitT fun j hjk => ?_
          exact unitMidx_ne (lt_of_le_of_lt hjk hlt).ne
        · by_cases hk'v : k'.val < v
          · exact (hK_lt k' hk'v).dz_zero_of_lt hgt 0
          · exact (hK_ge k' (Nat.le_of_not_lt hk'v)).dz_zero_of_lt hiv 0
      have hind_ν : ∀ d : ℕ, ∀ (ν : Fin n → ℕ), midxAbs ν = d →
          1 ≤ midxAbs ν → midxAbs ν ≤ T - 1 →
          (∀ j : Fin n, j ≤ i → ν j = 0) →
          wirt ν 0 (fun w => K_map w i) 0 = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih_ν =>
          intro ν hν_eq hν1 hνT hν_zero
          have hν_ne : ν ≠ 0 := fun h0 => by simp [h0] at hν1
          by_cases hip : i.val ≤ p_v
          · have hP2_v := (hP2 i hi1 hip).1
            have hP2_s := (hP2 i hi1 hip).2
            have hsplit := step10 i ν hν1 hνT
            have hev_f : (cplx f_v) ∘ K_map =ᶠ[nhds 0] fun z => (c0 : ℂ) * cplx f_succ z := by
              filter_upwards [hU₀_open.mem_nhds h0_U₀] with z hz
              change ((f_v (K_map z) : ℝ) : ℂ) = (c0 : ℂ) * ((f_succ z : ℝ) : ℂ)
              rw [← hrel0 z hz]
              push_cast; rfl
            have hlhs : wirt ν (Pi.single i 1) ((cplx f_v) ∘ K_map) 0 = 0 := by
              rw [wirt_congr_of_eventuallyEq ν (Pi.single i 1) hev_f, wirt_const_mul]
              dsimp only
              have hLJ := hP2_s.2 ν hν1 hνT hν_zero
              have hsingle : (Pi.single i 1 : Fin n → ℕ) = unitMidx i := by
                ext r; simp [unitMidx]
              rw [hsingle, wirt_single_bar_eq, hLJ, mul_zero]
            have hrhs_lin :
                (∑ k : Fin n, ∑ k' : Fin n,
                  dz k (dzbar k' (cplx f_v)) 0 * wirt ν 0 (fun y => K_map y k) 0 *
                    conj (dz i (fun y => K_map y k') 0)) =
                  conj (dz i (fun y => K_map y i) 0) * wirt ν 0 (fun y => K_map y i) 0 := by
              have hinner : ∀ k : Fin n,
                  (∑ k' : Fin n,
                    dz k (dzbar k' (cplx f_v)) 0 * wirt ν 0 (fun y => K_map y k) 0 *
                      conj (dz i (fun y => K_map y k') 0)) =
                    dz k (dzbar i (cplx f_v)) 0 * wirt ν 0 (fun y => K_map y k) 0 *
                      conj (dz i (fun y => K_map y i) 0) := by
                intro k
                refine Finset.sum_eq_single i (fun k' _ hk' => ?_) (fun h => absurd (Finset.mem_univ _) h)
                rw [hstep11 k' hk', map_zero, mul_zero]
              simp_rw [hinner]
              rw [Finset.sum_eq_single i]
              · rw [hP2_v.1, one_mul, mul_comm]
              · intro k _ hki
                rcases lt_or_gt_of_ne hki with hlt | hgt
                · have hk_zero := hlt_i k hlt ν hν1 hνT fun j hjk => hν_zero j (hjk.trans hlt.le)
                  rw [hk_zero, mul_zero, zero_mul]
                · rw [hP2_v.2.dz_dzbar_zero_of_gt (by omega : 2 ≤ T) hgt, zero_mul, zero_mul]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            have hrhs_ho :
                (∑ t ∈ (Catlin.Cited.faaTerms n n ν (Pi.single i 1)).filter
                    (fun t => decide (2 ≤ midxAbs t.α)),
                  (t.coeff : ℂ) * wirt t.α t.β (cplx f_v) 0 *
                    t.holProd K_map 0 * t.antiProd K_map 0) = 0 := by
              refine Finset.sum_eq_zero fun t ht => ?_
              rw [Finset.mem_filter, decide_eq_true_eq] at ht
              obtain ⟨ht_mem, hα2⟩ := ht
              have hanti_len : t.antiBlocks.length = 1 := by
                have hβ := Catlin.Cited.faaTerms_midxAbs_β ht_mem
                have hsingle_ne : (Pi.single i 1 : Fin n → ℕ) ≠ 0 := fun h => by
                  have := congrFun h i; simp at this
                have h1 : 1 ≤ midxAbs t.β := hβ.2 hsingle_ne
                have h2 : midxAbs t.β ≤ 1 := hβ.1.trans_eq (by simp [midxAbs])
                rw [← t.midxAbs_β]
                omega
              rw [_root_.List.length_eq_one_iff] at hanti_len
              obtain ⟨c, hc_eq⟩ := hanti_len
              have hc_sum : c.1 = Pi.single i 1 := by
                have hsum := Catlin.Cited.faaTerms_antiBlocks_sum ht_mem
                rw [hc_eq] at hsum
                simpa using hsum
              by_cases hc2 : c.2 ≠ i
              · have hc_mem : c ∈ t.antiBlocks := by simp [hc_eq]
                have hanti0 : t.antiProd K_map 0 = 0 := by
                  refine t.antiProd_eq_zero_of_mem hc_mem ?_
                  rw [hc_sum]
                  have hsingle : (Pi.single i 1 : Fin n → ℕ) = unitMidx i := by
                    ext r; simp [unitMidx]
                  rw [hsingle, wirt_unitMidx_left]
                  exact hstep11 c.2 hc2
                simp [hanti0]
              · push Not at hc2
                have htβ_eq : t.β = unitMidx i := by
                  ext r
                  rw [t.β_apply, hc_eq, _root_.List.countP_cons, _root_.List.countP_nil, hc2]
                  by_cases hri : i = r
                  · subst hri; simp [unitMidx]
                  · simp [unitMidx, hri, Ne.symm hri]
                by_cases hex_lt : ∃ b ∈ t.holBlocks, b.2 < i
                · obtain ⟨b, hb_mem, hb_lt⟩ := hex_lt
                  have hb_ne : b.1 ≠ 0 := Catlin.Cited.faaTerms_holBlocks_nonempty ht_mem b hb_mem
                  have hb1 : 1 ≤ midxAbs b.1 := by
                    by_contra hlt
                    have h0 : midxAbs b.1 = 0 := by omega
                    apply hb_ne; funext j
                    have hj : b.1 j ≤ midxAbs b.1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                    change b.1 j = 0; omega
                  have hsum_ν := Catlin.Cited.faaTerms_holBlocks_sum ht_mem
                  have hb_le_ν : b.1 ≤ ν := hsum_ν ▸ fst_le_list_sum t.holBlocks hb_mem
                  have hb_zero : wirt b.1 0 (fun y => K_map y b.2) 0 = 0 :=
                    hlt_i b.2 hb_lt b.1 hb1 ((midxAbs_mono hb_le_ν).trans hνT)
                      fun j hjb => by
                        have hj := hν_zero j (hjb.trans hb_lt.le)
                        have hle := hb_le_ν j
                        rw [hj] at hle
                        exact Nat.eq_zero_of_le_zero hle
                  simp [t.holProd_eq_zero_of_mem hb_mem hb_zero]
                · by_cases hex_eq : ∃ b ∈ t.holBlocks, b.2 = i
                  · obtain ⟨b, hb_mem, hb_eq⟩ := hex_eq
                    have hb_ne : b.1 ≠ 0 := Catlin.Cited.faaTerms_holBlocks_nonempty ht_mem b hb_mem
                    have hb1 : 1 ≤ midxAbs b.1 := by
                      by_contra hlt
                      have h0 : midxAbs b.1 = 0 := by omega
                      apply hb_ne; funext j
                      have hj : b.1 j ≤ midxAbs b.1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                      change b.1 j = 0; omega
                    have hsum_ν := Catlin.Cited.faaTerms_holBlocks_sum ht_mem
                    have hb_le_ν : b.1 ≤ ν := hsum_ν ▸ fst_le_list_sum t.holBlocks hb_mem
                    have hlen2 : 2 ≤ t.holBlocks.length := by simpa [t.midxAbs_α] using hα2
                    have hb_lt_d : midxAbs b.1 < d := by
                      rw [← hν_eq, ← hsum_ν]
                      exact midxAbs_lt_of_mem_ge_two hlen2
                        (Catlin.Cited.faaTerms_holBlocks_nonempty ht_mem) hb_mem
                    have hb_zero : wirt b.1 0 (fun y => K_map y b.2) 0 = 0 := by
                      rw [hb_eq]
                      exact ih_ν (midxAbs b.1) hb_lt_d b.1 rfl hb1
                        ((midxAbs_mono hb_le_ν).trans hνT) fun j hji => by
                          have hj := hν_zero j hji
                          have hle := hb_le_ν j
                          rw [hj] at hle
                          exact Nat.eq_zero_of_le_zero hle
                    simp [t.holProd_eq_zero_of_mem hb_mem hb_zero]
                  · have hall_gt : ∀ b ∈ t.holBlocks, i < b.2 := by
                      intro b hb
                      by_contra hnot
                      have hle : b.2 ≤ i := not_lt.mp hnot
                      rcases lt_or_eq_of_le hle with hlt | heq
                      · exact hex_lt ⟨b, hb, hlt⟩
                      · exact hex_eq ⟨b, hb, heq⟩
                    have htα_zero : ∀ j : Fin n, j ≤ i → t.α j = 0 := by
                      intro j hji
                      rw [t.α_apply j, _root_.List.countP_eq_zero]
                      intro b hb hbj
                      have hbj' : b.2 = j := of_decide_eq_true hbj
                      exact absurd (hbj' ▸ hji) (not_le_of_gt (hall_gt b hb))
                    have htα1 : 1 ≤ midxAbs t.α := by omega
                    have htαT : midxAbs t.α ≤ T - 1 :=
                      (Catlin.Cited.faaTerms_midxAbs_α ht_mem).1.trans hνT
                    have hf0 : wirt t.α t.β (cplx f_v) 0 = 0 := by
                      rw [htβ_eq, wirt_single_bar_eq]
                      exact hP2_v.2 t.α htα1 htαT htα_zero
                    simp [hf0]
            have hconj_ne : conj (dz i (fun y => K_map y i) 0) ≠ 0 := by
              intro h0
              apply hdiag_ne i hiv
              simpa using congrArg conj h0
            rw [hlhs, hrhs_lin, hrhs_ho, add_zero] at hsplit
            exact (mul_eq_zero.mp hsplit.symm).resolve_left hconj_ne
          · have hp_aux : p_v + 1 ≤ i.val := Nat.lt_of_not_ge hip
            have hPJ_v := (hPJ i hp_aux hiv).1
            have hPJ_s := (hPJ i hp_aux hiv).2
            have hfi_cd := hr_cd i hp_aux hiv
            have hsplit := Catlin.Cited.faaDiBruno_split_single_hol hV₀_open hU₀_open
              hK_hol.differentiableOn hMaps_V₀ hfi_cd hν_ne (by omega) h0_V₀
            rw [hK0] at hsplit
            have hev_f : (cplx (rSys_v i)) ∘ K_map =ᶠ[nhds 0]
                fun z => (ci i : ℂ) * cplx (rSys_succ i) z := by
              filter_upwards [hU₀_open.mem_nhds h0_U₀] with z hz
              change ((rSys_v i (K_map z) : ℝ) : ℂ) = (ci i : ℂ) * ((rSys_succ i z : ℝ) : ℂ)
              rw [← hreli i hp_aux hiv z hz]
              push_cast; rfl
            have hlhs : wirt ν 0 ((cplx (rSys_v i)) ∘ K_map) 0 = 0 := by
              rw [wirt_congr_of_eventuallyEq ν 0 hev_f, wirt_const_mul]
              dsimp only
              have hPJ0 := hPJ_s.2 ν hν1 (by omega) hν_zero
              simp [hPJ0]
            have hrhs_lin :
                (∑ k : Fin n, dz k (cplx (rSys_v i)) 0 * wirt ν 0 (fun y => K_map y k) 0) =
                  wirt ν 0 (fun y => K_map y i) 0 := by
              rw [Finset.sum_eq_single i]
              · rw [hPJ_v.1, one_mul]
              · intro k _ hki
                rcases lt_or_gt_of_ne hki with hlt | hgt
                · have hk_zero := hlt_i k hlt ν hν1 hνT fun j hjk => hν_zero j (hjk.trans hlt.le)
                  rw [hk_zero, mul_zero]
                · rw [hPJ_v.2.dz_zero_of_gt (by omega : 1 ≤ T) hgt, zero_mul]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            have hrhs_ho :
                (∑ t ∈ (Catlin.Cited.faaTerms n n ν 0).filter
                    (fun t => decide (2 ≤ midxAbs t.α)),
                  (t.coeff : ℂ) * wirt t.α t.β (cplx (rSys_v i)) 0 *
                    t.holProd K_map 0 * t.antiProd K_map 0) = 0 := by
              refine Finset.sum_eq_zero fun t ht => ?_
              rw [Finset.mem_filter, decide_eq_true_eq] at ht
              obtain ⟨ht_mem, hα2⟩ := ht
              obtain ⟨_, htβ⟩ := Catlin.Cited.faaTerms_anti_zero ht_mem
              rw [htβ]
              by_cases hex_lt : ∃ b ∈ t.holBlocks, b.2 < i
              · obtain ⟨b, hb_mem, hb_lt⟩ := hex_lt
                have hb_ne : b.1 ≠ 0 := Catlin.Cited.faaTerms_holBlocks_nonempty ht_mem b hb_mem
                have hb1 : 1 ≤ midxAbs b.1 := by
                  by_contra hlt
                  have h0 : midxAbs b.1 = 0 := by omega
                  apply hb_ne; funext j
                  have hj : b.1 j ≤ midxAbs b.1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                  change b.1 j = 0; omega
                have hsum_ν := Catlin.Cited.faaTerms_holBlocks_sum ht_mem
                have hb_le_ν : b.1 ≤ ν := hsum_ν ▸ fst_le_list_sum t.holBlocks hb_mem
                have hb_zero : wirt b.1 0 (fun y => K_map y b.2) 0 = 0 :=
                  hlt_i b.2 hb_lt b.1 hb1 ((midxAbs_mono hb_le_ν).trans hνT)
                    fun j hjb => by
                      have hj := hν_zero j (hjb.trans hb_lt.le)
                      have hle := hb_le_ν j
                      rw [hj] at hle
                      exact Nat.eq_zero_of_le_zero hle
                simp [t.holProd_eq_zero_of_mem hb_mem hb_zero]
              · by_cases hex_eq : ∃ b ∈ t.holBlocks, b.2 = i
                · obtain ⟨b, hb_mem, hb_eq⟩ := hex_eq
                  have hb_ne : b.1 ≠ 0 := Catlin.Cited.faaTerms_holBlocks_nonempty ht_mem b hb_mem
                  have hb1 : 1 ≤ midxAbs b.1 := by
                    by_contra hlt
                    have h0 : midxAbs b.1 = 0 := by omega
                    apply hb_ne; funext j
                    have hj : b.1 j ≤ midxAbs b.1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                    change b.1 j = 0; omega
                  have hsum_ν := Catlin.Cited.faaTerms_holBlocks_sum ht_mem
                  have hb_le_ν : b.1 ≤ ν := hsum_ν ▸ fst_le_list_sum t.holBlocks hb_mem
                  have hlen2 : 2 ≤ t.holBlocks.length := by simpa [t.midxAbs_α] using hα2
                  have hb_lt_d : midxAbs b.1 < d := by
                    rw [← hν_eq, ← hsum_ν]
                    exact midxAbs_lt_of_mem_ge_two hlen2
                      (Catlin.Cited.faaTerms_holBlocks_nonempty ht_mem) hb_mem
                  have hb_zero : wirt b.1 0 (fun y => K_map y b.2) 0 = 0 := by
                    rw [hb_eq]
                    exact ih_ν (midxAbs b.1) hb_lt_d b.1 rfl hb1
                      ((midxAbs_mono hb_le_ν).trans hνT) fun j hji => by
                        have hj := hν_zero j hji
                        have hle := hb_le_ν j
                        rw [hj] at hle
                        exact Nat.eq_zero_of_le_zero hle
                  simp [t.holProd_eq_zero_of_mem hb_mem hb_zero]
                · have hall_gt : ∀ b ∈ t.holBlocks, i < b.2 := by
                    intro b hb
                    by_contra hnot
                    have hle : b.2 ≤ i := not_lt.mp hnot
                    rcases lt_or_eq_of_le hle with hlt | heq
                    · exact hex_lt ⟨b, hb, hlt⟩
                    · exact hex_eq ⟨b, hb, heq⟩
                  have htα_zero : ∀ j : Fin n, j ≤ i → t.α j = 0 := by
                    intro j hji
                    rw [t.α_apply j, _root_.List.countP_eq_zero]
                    intro b hb hbj
                    have hbj' : b.2 = j := of_decide_eq_true hbj
                    exact absurd (hbj' ▸ hji) (not_le_of_gt (hall_gt b hb))
                  have htα1 : 1 ≤ midxAbs t.α := by omega
                  have htαT : midxAbs t.α ≤ T :=
                    (Catlin.Cited.faaTerms_midxAbs_α ht_mem).1.trans (by omega)
                  have hf0 : wirt t.α 0 (cplx (rSys_v i)) 0 = 0 :=
                    hPJ_v.2 t.α htα1 htαT htα_zero
                  simp [hf0]
            rw [hlhs, hrhs_lin, hrhs_ho, add_zero] at hsplit
            exact hsplit.symm
      exact fun ν => hind_ν (midxAbs ν) ν rfl
  exact fun i hi1 hiv => hind_i i.val i rfl hi1 hiv

/-- [c87:aux:W7b-jet-triangular] Head upper-triangularity (`m < v`), tail coordinate dependence, origin pure-jet vanishing, and weighted derivative bounds up to order `T - 1` for the conjugated transition map `K = H̃_v = (Θ^{(v)})⁻¹ ∘ H_v ∘ Θ^{(v+1)}` along a retained tower link. -/
theorem jetTriangular :
    ∃ C : ℕ → ℕ → ℝ → ℝ → ℝ,
      (∀ n T Ctow_next C_E_star, 0 < C n T Ctow_next C_E_star) ∧
      ∀ {n : ℕ} {S : standing n} (st6 : ConstantOrderUpToStage6 S)
        {g : ℕ}, g < S.NGammaVal →
        ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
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
              let v : ℕ := idx.val + 1
              let K_map : Cn n → Cn n := ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ
              let C_val : ℝ := C n S.T (st6.Ctow (g + 1)) st6.C_E_star
              K_map 0 = 0 ∧
              (∀ m : Fin n, m.val < v → DependsOnTailFrom m (fun w => K_map w m)) ∧
              (∀ (i : Fin n) (hi : v ≤ i.val),
                DependsOnTailFrom ⟨v, Nat.lt_of_le_of_lt hi i.isLt⟩ (fun w => K_map w i)) ∧
              ∀ (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ S.T - 1 →
                ((ν ⟨0, S.n_pos⟩ = 0 → wirt ν 0 (fun w => K_map w ⟨0, S.n_pos⟩) 0 = 0) ∧
                  ‖wirt ν 0 (fun w => K_map w ⟨0, S.n_pos⟩) 0‖ ≤ C_val * T₀.γ idx) ∧
                (∀ i : Fin n, 1 ≤ i.val → ∀ (hiv : i.val < v),
                  ((∀ j : Fin n, j ≤ i → ν j = 0) →
                    wirt ν 0 (fun w => K_map w i) 0 = 0) ∧
                  ‖wirt ν 0 (fun w => K_map w i) 0‖ ≤
                    C_val *
                      Real.rpow (T₀.γ idx)
                        (1 / (Λ_d[i.val]'(Nat.lt_trans hiv
                          (by rw [T₀.hΛ_d_len]; exact Nat.succ_lt_succ idx.isLt))))) ∧
                (∀ i : Fin n, v ≤ i.val →
                  ‖wirt ν 0 (fun w => K_map w i) 0‖ ≤ C_val) := by
  refine ⟨jtC, jtC_pos, ?_⟩
  intro n S st6 g hg δ₀ hδ₀_pos hδ₀_lt hCtow_δ hCE_δ z₀' hz₀V hz₀f Λ_d T₀
    z' hz'V hz'f hdist idx η ren_v ren_succ htw2 htw3
  dsimp only
  let S_pt := st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f
  let S'_pt := st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f
  let N := S.NGammaVal
  let v : ℕ := idx.val + 1
  let K_map : Cn n → Cn n := ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ
  let C_val : ℝ := jtC n S.T (st6.Ctow (g + 1)) st6.C_E_star
  let E : Cn n → Cn n := T₀.E idx
  let Θ_L_tilde : Cn n → Cn n := T₀.Θ_L idx ∘ ren_v.Θ
  let Θ_L_tilde_inv : Cn n → Cn n := ren_v.ΘInv ∘ T₀.Θ_L_inv idx
  let Θ_R_tilde : Cn n → Cn n := T₀.Θ_R idx ∘ ren_succ.Θ
  let γ : ℝ := T₀.γ idx
  let κ : ℝ := T₀.κ idx
  let X : Cn n → Cn n := E ∘ Θ_R_tilde
  let Q : Cn n → Cn n := Θ_L_tilde_inv - _root_.id
  let R_next : ℝ := towerRg S.NGammaVal (g + 1)
  let p_v : ℕ := T₀.rank idx.castSucc
  let f_v : Cn n → ℝ := ren_v.pre.rSys ⟨0, S.n_pos⟩
  let f_succ : Cn n → ℝ := ren_succ.pre.rSys ⟨0, S.n_pos⟩
  have hv_lt_n : v < n := by
    have := S.one_le_q
    have := idx.isLt
    omega
  have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
  have hR_gt_one : 1 < R_next := one_lt_towerRg hg1_le
  have hR_pos : 0 < R_next := zero_lt_one.trans hR_gt_one
  have hΛ_len : Λ_d.length = n - S.q + 1 := T₀.hΛ_d_len
  have hΛ_v_len : (Λ_d.take v).length = v :=
    _root_.List.length_take_of_le (by rw [hΛ_len]; exact Nat.le_trans idx.isLt (Nat.le_succ _))
  have hγ_pos : 0 < γ := htw2.γ_mem.1
  have hγ_lt : γ < 1 := htw2.γ_mem.2
  have hκ_pos : 0 < κ := lt_of_lt_of_le (st6.ops.κ_star_mem_Ioc S).1 htw2.κ_mem.1
  have hκ_le : κ ≤ 1 := htw2.κ_mem.2
  have hCtow_nn : 0 ≤ st6.Ctow (g + 1) :=
    (lt_of_lt_of_le zero_lt_one (st6.ops.one_le_Ctow S (g + 1))).le
  have hX_hol : Differentiable ℂ X := htw2.E_poly.differentiable.comp htw2.Θ_R_poly.differentiable
  have hQ_hol : Differentiable ℂ Q := htw2.Θ_L_inv_poly.differentiable.sub differentiable_id
  have hK_hol : Differentiable ℂ K_map := by
    have hKf : K_map = Θ_L_tilde_inv ∘ X := htw2.H_fact
    rw [hKf]
    exact htw2.Θ_L_inv_poly.differentiable.comp hX_hol
  have htd := towerDomains (S := S_pt) (g := g + 1) (μ := v)
    (Ctow := st6.Ctow (g + 1)) (C_E_star := st6.C_E_star) (κ_star := st6.κ_star)
    (Λ_μ := Λ_d.take v) (ψ_curr := ren_v.pre.ψ) (ψ_next := ren_succ.pre.ψ)
    (H := K_map) (E := E) (E_inv := T₀.E_inv idx)
    (Θ_L := Θ_L_tilde) (Θ_L_inv := Θ_L_tilde_inv)
    (Θ_R := Θ_R_tilde) (Θ_R_inv := ren_succ.ΘInv ∘ T₀.Θ_R_inv idx)
    (lam_next_sys := Λ_d[idx.val + 1]'(by rw [hΛ_len]; exact Nat.succ_lt_succ idx.isLt))
    (lam_prime := T₀.lam_prime idx) (γ := γ) (κ := κ)
    hg1_le (Nat.succ_pos _) idx.isLt hCtow_δ hCE_δ htw2 (T₀.tw4 idx)
  -- Step 1: `K_map = (id + Q) ∘ X` with `‖Q‖_{C^T(P̄_{S_{g+1}})} ≤ C_tow(g+1) γ^2`,
  -- upper triangular `id + Q` and `Q`, and constant `Q_m` for `v ≤ m.val`.
  have step1 :
      (∀ w : Cn n, K_map w = X w + Q (X w)) ∧
      CTnorm S.T (closedPolydiscR n (towerSg N (g + 1))) Q ≤ st6.Ctow (g + 1) * γ ^ 2 ∧
      IsUpperTriangularMap Q ∧
      (∀ m : Fin n, v ≤ m.val → ∀ z : Cn n, Q z m = Θ_L_tilde_inv 0 m) := by
    refine ⟨fun w => ?_, htw2.Θ_L_inv_norm, fun m => ?_, fun m hm z => ?_⟩
    · have hkf := congrFun htw2.H_fact w
      change K_map w = Θ_L_tilde_inv (E (Θ_R_tilde w)) at hkf
      rw [hkf]
      apply Cn.ext
      intro j
      change Θ_L_tilde_inv (X w) j = X w j + (Θ_L_tilde_inv (X w) j - X w j)
      ring
    · exact (htw2.Θ_L_inv_upper m).sub (dependsOnTailFrom_coord le_rfl)
    · exact htw2.Θ_L_inv_trans.sub_id_apply hm z
  -- Step 2: Base points `|Θ̃_R(0)|_∞ ≤ C_tow(g+1) γ^3 ≤ 1/4`, `X(0) ∈ P̄_{1/4} ⊂ P̄_3 ⊂ P̄_{S_{g+1}}`,
  -- and `X(0) = Θ̃_L(0)`.
  have step2 :
      supNorm (Θ_R_tilde 0) ≤ st6.Ctow (g + 1) * γ ^ 3 ∧
      st6.Ctow (g + 1) * γ ^ 3 ≤ 1 / 4 ∧
      X 0 ∈ closedPolydiscR n (1 / 4) ∧
      closedPolydiscR n (1 / 4) ⊆ closedPolydiscR n 3 ∧
      closedPolydiscR n 3 ⊆ closedPolydiscR n (towerSg N (g + 1)) ∧
      X 0 = Θ_L_tilde 0 := by
    have hγ_le_δ₀ : γ ≤ δ₀ := htd.1.1
    have hγ3_le_δ₀2 : γ ^ 3 ≤ δ₀ ^ 2 := by
      have h1 : γ ^ 3 ≤ γ ^ 2 := by nlinarith [sq_nonneg γ, hγ_pos, hγ_lt]
      exact h1.trans (pow_le_pow_left₀ hγ_pos.le hγ_le_δ₀ 2)
    have hctow_le_q : st6.Ctow (g + 1) * γ ^ 3 ≤ 1 / 4 := by
      have h1 : st6.Ctow (g + 1) * γ ^ 3 ≤ st6.Ctow (g + 1) * δ₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hγ3_le_δ₀2 hCtow_nn
      have hden : (4 : ℝ) ≤ 4 * ((N : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      have hq : 1 / (4 * ((N : ℝ) + 1)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hden
      exact (h1.trans hCtow_δ).trans hq
    have hΘR0_q : Θ_R_tilde 0 ∈ closedPolydiscR n (1 / 4) :=
      (mem_closedPolydiscR_iff_supNorm_le (by norm_num)).mpr (htd.1.2.2.2.1.trans hctow_le_q)
    have hX0_q : X 0 ∈ closedPolydiscR n (1 / 4) :=
      htd.2.2.1.2 (htd.2.2.1.1 (closedPolydiscR_mono (by norm_num) hΘR0_q))
    have h3_Sg : closedPolydiscR n 3 ⊆ closedPolydiscR n (towerSg N (g + 1)) :=
      closedPolydiscR_mono (three_lt_towerSg hg1_le).le
    have hKX : Θ_L_tilde_inv (X 0) = 0 := by
      have hkf0 := congrFun htw2.H_fact 0
      change K_map 0 = Θ_L_tilde_inv (X 0) at hkf0
      rw [← hkf0]
      exact htw2.H_zero
    have hX0_L : X 0 = Θ_L_tilde 0 := by
      calc X 0 = Θ_L_tilde (Θ_L_tilde_inv (X 0)) := (htw2.Θ_L_rightInv (X 0)).symm
        _ = Θ_L_tilde 0 := by rw [hKX]
    exact ⟨htd.1.2.2.2.1, hctow_le_q, hX0_q, closedPolydiscR_mono (by norm_num), h3_Sg, hX0_L⟩
  -- Step 3: `‖Θ̃_R - id‖_{C^T(P̄_1)} ≤ 1/4` and `‖X‖_{C^T(P̄_1)} ≤ C_comp`.
  have step3 :
      CTnorm S.T (closedPolydiscR n 1) (Θ_R_tilde - _root_.id) ≤ 1 / 4 ∧
      CTnorm S.T (closedPolydiscR n 1) X ≤ jtCcomp n S.T := by
    have h1_Sg : closedPolydiscR n 1 ⊆ closedPolydiscR n (towerSg N (g + 1)) :=
      (closedPolydiscR_mono (by norm_num : (1 : ℝ) ≤ 3)).trans step2.2.2.2.2.1
    have hΘR_1 : CTnorm S.T (closedPolydiscR n 1) (Θ_R_tilde - _root_.id) ≤ 1 / 4 :=
      ((CTnorm_mono_set h1_Sg (isCompact_closedPolydiscR _)
        (htw2.Θ_R_poly.sub IsHolPolyMap.id).differentiable).trans htw2.Θ_R_norm).trans step2.2.1
    have hcomp_spec := (nearIdComp n S.T).choose_spec.2 (ρ := 1) (s := 1) one_pos
      ⟨one_pos, le_rfl⟩ differentiable_id htw2.Θ_R_poly.differentiable htw2.E_poly.differentiable
      (hΘR_1.trans (by norm_num))
    have hE_2_le_4 : CTnorm S.T (closedPolydiscR n (1 + 1)) E ≤
        CTnorm S.T (closedPolydiscR n 4) E :=
      CTnorm_mono_set (closedPolydiscR_mono (by norm_num)) (isCompact_closedPolydiscR 4)
        htw2.E_poly.differentiable
    have hE_le_1 : CTnorm S.T (closedPolydiscR n (1 + 1)) E ≤ 1 := by
      have hγ_le_δ₀ : γ ≤ δ₀ := htd.1.1
      have hrp : Real.rpow γ (1 / (S.T : ℝ)) ≤ Real.rpow δ₀ (1 / (S.T : ℝ)) :=
        Real.rpow_le_rpow hγ_pos.le hγ_le_δ₀ (by positivity)
      have hCE_nn : 0 ≤ st6.C_E_star := (st6.ops.C_E_star_pos S).le
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.two_le_n
      have hn2_sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      have h16 : (1 : ℝ) ≤ 16 * (n : ℝ) ^ 3 := by linarith
      have hq_le : 1 / (16 * (n : ℝ) ^ 3) ≤ 1 := div_le_one_of_le₀ h16 (by positivity)
      exact (hE_2_le_4.trans htw2.E_norm).trans
        (((mul_le_mul_of_nonneg_left hrp hCE_nn).trans hCE_δ).trans hq_le)
    have hX_le : CTnorm S.T (closedPolydiscR n 1) X ≤ jtCcomp n S.T :=
      hcomp_spec.2.1.trans (by
        calc jtCcomp n S.T * CTnorm S.T (closedPolydiscR n (1 + 1)) E
            ≤ jtCcomp n S.T * 1 :=
              mul_le_mul_of_nonneg_left hE_le_1 (zero_le_one.trans (one_le_jtCcomp n S.T))
          _ = jtCcomp n S.T := mul_one _)
    exact ⟨hΘR_1, hX_le⟩
  -- Step 4: Coordinate structure of `X`, partial upper-triangularity of `K_map` (`m.val < v`),
  -- and tail dependence for `v ≤ i.val`.
  have step4 :
      (∀ (m : Fin n) (hm : m.val < v) (w : Cn n),
        X w m = (Real.rpow (γ * κ) (1 / (Λ_d[m.val]'(by omega))) : ℂ) * Θ_R_tilde w m) ∧
      (∀ (m : Fin n) (hm : m.val < v), DependsOnTailFrom m (fun w => K_map w m)) ∧
      (∀ (i : Fin n) (hi : v ≤ i.val),
        DependsOnTailFrom ⟨v, hv_lt_n⟩ (fun w => K_map w i)) := by
    have hX_head : ∀ (m : Fin n) (hm : m.val < v) (w : Cn n),
        X w m = (Real.rpow (γ * κ) (1 / (Λ_d[m.val]'(by omega))) : ℂ) * Θ_R_tilde w m := by
      intro m hm w
      have hm_len : m.val < (Λ_d.take v).length := by rw [hΛ_v_len]; exact hm
      have heq := htw2.E_head_getElem hm hm_len (Θ_R_tilde w)
      simpa [X, Function.comp_apply, _root_.List.getElem_take] using heq
    have hΘR_tail : ∀ {u₁ u₂ : Cn n}, (∀ j : Fin n, ⟨v, hv_lt_n⟩ ≤ j → u₁ j = u₂ j) →
        ∀ k : Fin n, ⟨v, hv_lt_n⟩ ≤ k → Θ_R_tilde u₁ k = Θ_R_tilde u₂ k := by
      intro u₁ u₂ hu k hk
      exact htw2.Θ_R_upper k u₁ u₂ fun r hr => hu r (hk.trans hr)
    have hK_lt : ∀ (m : Fin n) (hm : m.val < v), DependsOnTailFrom m (fun w => K_map w m) := by
      intro m hm w₁ w₂ hw
      dsimp only
      have hkf1 := congrArg (fun f : Cn n → Cn n => f w₁ m) htw2.H_fact
      have hkf2 := congrArg (fun f : Cn n → Cn n => f w₂ m) htw2.H_fact
      change K_map w₁ m = Θ_L_tilde_inv (X w₁) m at hkf1
      change K_map w₂ m = Θ_L_tilde_inv (X w₂) m at hkf2
      rw [hkf1, hkf2]
      refine htw2.Θ_L_inv_upper m (X w₁) (X w₂) fun k hmk => ?_
      by_cases hkv : k.val < v
      · rw [hX_head k hkv w₁, hX_head k hkv w₂]
        congr 1
        exact htw2.Θ_R_upper k w₁ w₂ fun r hr => hw r (hmk.trans hr)
      · have hvk : v ≤ k.val := Nat.le_of_not_lt hkv
        refine htw2.E_tail k hvk (Θ_R_tilde w₁) (Θ_R_tilde w₂) fun r hr => ?_
        exact hΘR_tail (fun j hj => hw j (by
          change m.val ≤ j.val
          have hjv : v ≤ j.val := hj
          exact Nat.le_of_lt (lt_of_lt_of_le hm hjv))) r hr
    have hK_ge : ∀ (i : Fin n) (hi : v ≤ i.val),
        DependsOnTailFrom ⟨v, hv_lt_n⟩ (fun w => K_map w i) := by
      intro i hi w₁ w₂ hw
      dsimp only
      rw [congrArg (fun u : Cn n => u i) (step1.1 w₁), congrArg (fun u : Cn n => u i) (step1.1 w₂)]
      change X w₁ i + Q (X w₁) i = X w₂ i + Q (X w₂) i
      rw [step1.2.2.2 i hi (X w₁), step1.2.2.2 i hi (X w₂)]
      congr 1
      exact htw2.E_tail i hi (Θ_R_tilde w₁) (Θ_R_tilde w₂) (hΘR_tail hw)
    exact ⟨hX_head, hK_lt, hK_ge⟩
  -- Step 5: `‖D^ν X_m(0)‖ ≤ (γ κ)^{1/λ_m} · 2` for `m.val < v` and `1 ≤ |ν| ≤ T - 1`.
  have step5 :
      ∀ (m : Fin n) (hm : m.val < v) (ν : Fin n → ℕ),
        1 ≤ midxAbs ν → midxAbs ν ≤ S.T - 1 →
        ‖wirt ν 0 (fun w => X w m) 0‖ ≤
          Real.rpow (γ * κ) (1 / (Λ_d[m.val]'(by omega))) * 2 := by
    intro m hm ν hν1 hνT
    have hfn : (fun w : Cn n => X w m) =
        fun w => (Real.rpow (γ * κ) (1 / (Λ_d[m.val]'(by omega))) : ℂ) * Θ_R_tilde w m :=
      funext (step4.1 m hm)
    have hrp_nn : 0 ≤ Real.rpow (γ * κ) (1 / (Λ_d[m.val]'(by omega))) :=
      Real.rpow_nonneg (mul_pos hγ_pos hκ_pos).le _
    rw [hfn, wirt_const_mul]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp_nn]
    have hν_le_Spt : midxAbs ν ≤ S_pt.T := hνT.trans (Nat.sub_le _ _)
    have h0_Sg : (0 : Cn n) ∈ closedPolydiscR n (towerSg (NGamma n S_pt.q S_pt.T) (g + 1)) :=
      step2.2.2.2.2.1 (zero_mem_closedPolydiscR (by norm_num))
    have hΘ_bd := (htd.2.2.2.1 ν hν1 hν_le_Spt m 0 h0_Sg).1
    exact mul_le_mul_of_nonneg_left hΘ_bd (Real.rpow_nonneg (mul_pos hγ_pos hκ_pos).le _)
  -- Step 6: `‖D^ν(Q_m ∘ X)(0)‖ ≤ N_fdb^2 C_tow(g+1) γ^2 C_comp^T` and `‖D^ν X_m(0)‖ ≤ C_comp`.
  have step6 :
      ∀ (m : Fin n) (ν : Fin n → ℕ),
        1 ≤ midxAbs ν → midxAbs ν ≤ S.T - 1 →
        ‖wirt ν 0 (fun w => Q (X w) m) 0‖ ≤
          (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 *
            (st6.Ctow (g + 1) * γ ^ 2) * (jtCcomp n S.T) ^ S.T ∧
        ‖wirt ν 0 (fun w => X w m) 0‖ ≤ jtCcomp n S.T := by
    intro m ν hν1 hνT
    have hν_ne : ν ≠ 0 := fun h0 => by simp [h0] at hν1
    have hν_le_T : midxAbs ν ≤ S.T := by omega
    have h0_1 : (0 : Cn n) ∈ closedPolydiscR n 1 := zero_mem_closedPolydiscR zero_le_one
    have hX_bd : ‖wirt ν 0 (fun w => X w m) 0‖ ≤ jtCcomp n S.T :=
      (norm_wirt_le_CTnorm_closedPolydiscR hX_hol hν_le_T h0_1).trans step3.2
    have hQm_hol : Differentiable ℂ (fun u : Cn n => Q u m) :=
      (EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable.comp hQ_hol
    have hX0_Sg : X 0 ∈ closedPolydiscR n (towerSg N (g + 1)) :=
      step2.2.2.2.2.1 (step2.2.2.2.1 step2.2.2.1)
    have hQ_bd : ‖wirt ν 0 (fun w => Q (X w) m) 0‖ ≤
        (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 *
          (st6.Ctow (g + 1) * γ ^ 2) * (jtCcomp n S.T) ^ S.T := by
      refine Catlin.Cited.faaDiBruno_holomorphic_uniform_norm_le hX_hol hQm_hol hν_ne hν_le_T 0
        (mul_nonneg hCtow_nn (sq_nonneg γ)) (one_le_jtCcomp n S.T) ?_ ?_
      · intro α _ hαT
        exact (norm_wirt_le_CTnorm_closedPolydiscR hQ_hol hαT hX0_Sg).trans step1.2.1
      · intro μ r _ hμT
        exact (norm_wirt_le_CTnorm_closedPolydiscR hX_hol hμT h0_1).trans step3.2
    exact ⟨hQ_bd, hX_bd⟩
  -- Step 7: Magnitude bounds for `D^ν K_m(0)` (`1 ≤ |ν| ≤ T - 1`).
  have step7 :
      ∀ (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ S.T - 1 →
        ‖wirt ν 0 (fun w => K_map w ⟨0, S.n_pos⟩) 0‖ ≤ C_val * γ ∧
        (∀ i : Fin n, 1 ≤ i.val → ∀ (hiv : i.val < v),
          ‖wirt ν 0 (fun w => K_map w i) 0‖ ≤
            C_val * Real.rpow γ (1 / (Λ_d[i.val]'(by omega)))) ∧
        (∀ i : Fin n, v ≤ i.val →
          ‖wirt ν 0 (fun w => K_map w i) 0‖ ≤ C_val) := by
    intro ν hν1 hνT
    have hK_split : ∀ (m : Fin n),
        wirt ν 0 (fun w => K_map w m) 0 =
          wirt ν 0 (fun w => X w m) 0 + wirt ν 0 (fun w => Q (X w) m) 0 := by
      intro m
      have hfn : (fun w : Cn n => K_map w m) =
          (fun w => X w m) + (fun w => Q (X w) m) := funext fun w => by
        change K_map w m = X w m + Q (X w) m
        rw [step1.1 w]; rfl
      have hX_cd : ContDiffOn ℝ ∞ (fun w => X w m) Set.univ :=
        ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable.comp hX_hol).differentiableOn.contDiffOn_real
          isOpen_univ le_rfl
      have hQX_cd : ContDiffOn ℝ ∞ (fun w => Q (X w) m) Set.univ :=
        ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable.comp
          (hQ_hol.comp hX_hol)).differentiableOn.contDiffOn_real isOpen_univ le_rfl
      rw [hfn, wirt_add_on ν 0 hX_cd hQX_cd isOpen_univ (by simp) (Set.mem_univ 0)]
    have hC_ge_lt : ∀ {m : Fin n} (hm : m.val < v),
        ‖wirt ν 0 (fun w => K_map w m) 0‖ ≤
          C_val * Real.rpow γ (1 / (Λ_d[m.val]'(by omega))) := by
      intro m hm
      have hlam_ge1 : 1 ≤ Λ_d[m.val]'(by omega) :=
        one_le_entry_of_mem_GammaPrime T₀.hΛ_d_mem m.val (by omega)
      have hlam_pos : 0 < Λ_d[m.val]'(by omega) := lt_of_lt_of_le zero_lt_one hlam_ge1
      have hinv_pos : 0 < 1 / Λ_d[m.val]'(by omega) := div_pos zero_lt_one hlam_pos
      have hinv_le1 : 1 / Λ_d[m.val]'(by omega) ≤ 1 := div_le_one_of_le₀ hlam_ge1 hlam_pos.le
      have hinv_le2 : 1 / Λ_d[m.val]'(by omega) ≤ 2 := hinv_le1.trans (by norm_num)
      have hγ_pow : γ ^ 2 ≤ Real.rpow γ (1 / Λ_d[m.val]'(by omega)) := by
        calc γ ^ 2 = Real.rpow γ 2 := (Real.rpow_natCast γ 2).symm
          _ ≤ Real.rpow γ (1 / Λ_d[m.val]'(by omega)) :=
              Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt.le hinv_le2
      have hγκ_le : Real.rpow (γ * κ) (1 / Λ_d[m.val]'(by omega)) ≤
          Real.rpow γ (1 / Λ_d[m.val]'(by omega)) :=
        Real.rpow_le_rpow (mul_pos hγ_pos hκ_pos).le (mul_le_of_le_one_right hγ_pos.le hκ_le)
          hinv_pos.le
      have hX_bd := (step5 m hm ν hν1 hνT).trans (mul_le_mul_of_nonneg_right hγκ_le (by norm_num))
      have hQ_bd := (step6 m ν hν1 hνT).1
      have hQ_bd2 :
          (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 *
            (st6.Ctow (g + 1) * γ ^ 2) * (jtCcomp n S.T) ^ S.T ≤
            ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * max 0 (st6.Ctow (g + 1)) *
              (jtCcomp n S.T) ^ S.T) * Real.rpow γ (1 / Λ_d[m.val]'(by omega)) := by
        have hfac : 0 ≤ (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * (jtCcomp n S.T) ^ S.T :=
          mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_jtCcomp n S.T)) _)
        have hmax : st6.Ctow (g + 1) ≤ max 0 (st6.Ctow (g + 1)) := le_max_right _ _
        calc (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 *
              (st6.Ctow (g + 1) * γ ^ 2) * (jtCcomp n S.T) ^ S.T
            = ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * (jtCcomp n S.T) ^ S.T) *
                (st6.Ctow (g + 1) * γ ^ 2) := by ring
          _ ≤ ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * (jtCcomp n S.T) ^ S.T) *
                (max 0 (st6.Ctow (g + 1)) * Real.rpow γ (1 / Λ_d[m.val]'(by omega))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hmax hγ_pow (sq_nonneg γ) (le_max_left _ _)) hfac
          _ = ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * max 0 (st6.Ctow (g + 1)) *
                (jtCcomp n S.T) ^ S.T) * Real.rpow γ (1 / Λ_d[m.val]'(by omega)) := by ring
      have hcc_nn : 0 ≤ jtCcomp n S.T * Real.rpow γ (1 / Λ_d[m.val]'(by omega)) :=
        mul_nonneg (zero_le_one.trans (one_le_jtCcomp n S.T)) (Real.rpow_nonneg hγ_pos.le _)
      rw [hK_split m]
      calc ‖wirt ν 0 (fun w => X w m) 0 + wirt ν 0 (fun w => Q (X w) m) 0‖
          ≤ ‖wirt ν 0 (fun w => X w m) 0‖ + ‖wirt ν 0 (fun w => Q (X w) m) 0‖ := norm_add_le _ _
        _ ≤ Real.rpow γ (1 / Λ_d[m.val]'(by omega)) * 2 +
              ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * max 0 (st6.Ctow (g + 1)) *
                (jtCcomp n S.T) ^ S.T) * Real.rpow γ (1 / Λ_d[m.val]'(by omega)) :=
            add_le_add hX_bd (hQ_bd.trans hQ_bd2)
        _ ≤ C_val * Real.rpow γ (1 / Λ_d[m.val]'(by omega)) := by
            change _ ≤ jtC n S.T (st6.Ctow (g + 1)) st6.C_E_star * _
            unfold jtC
            nlinarith [hcc_nn]
    refine ⟨?_, fun i _ hiv => hC_ge_lt hiv, fun i _ => ?_⟩
    · have h0 := hC_ge_lt (m := ⟨0, S.n_pos⟩) (Nat.succ_pos _)
      have hlam0 : Λ_d[0]'(by omega) = 1 := T₀.hΛ_d_mem.2.2.1 (by omega)
      simpa [hlam0] using h0
    · have hX_bd := (step6 i ν hν1 hνT).2
      have hQ_bd := (step6 i ν hν1 hνT).1
      have hγ2_le1 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ_pos.le hγ_lt.le
      have hQ_bd1 :
          (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 *
            (st6.Ctow (g + 1) * γ ^ 2) * (jtCcomp n S.T) ^ S.T ≤
            (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * max 0 (st6.Ctow (g + 1)) *
              (jtCcomp n S.T) ^ S.T := by
        have hfac : 0 ≤ (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * (jtCcomp n S.T) ^ S.T :=
          mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_jtCcomp n S.T)) _)
        calc (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 *
              (st6.Ctow (g + 1) * γ ^ 2) * (jtCcomp n S.T) ^ S.T
            = ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * (jtCcomp n S.T) ^ S.T) *
                (st6.Ctow (g + 1) * γ ^ 2) := by ring
          _ ≤ ((Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * (jtCcomp n S.T) ^ S.T) *
                (max 0 (st6.Ctow (g + 1)) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right _ _) hγ2_le1 (sq_nonneg _) (le_max_left _ _)) hfac
          _ = (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * max 0 (st6.Ctow (g + 1)) *
                (jtCcomp n S.T) ^ S.T := by ring
      rw [hK_split i]
      calc ‖wirt ν 0 (fun w => X w i) 0 + wirt ν 0 (fun w => Q (X w) i) 0‖
          ≤ ‖wirt ν 0 (fun w => X w i) 0‖ + ‖wirt ν 0 (fun w => Q (X w) i) 0‖ := norm_add_le _ _
        _ ≤ jtCcomp n S.T +
              (Catlin.Cited.faaDiBrunoBound n S.T : ℝ) ^ 2 * max 0 (st6.Ctow (g + 1)) *
                (jtCcomp n S.T) ^ S.T := add_le_add hX_bd (hQ_bd.trans hQ_bd1)
        _ ≤ C_val := by
            change _ ≤ jtC n S.T (st6.Ctow (g + 1)) st6.C_E_star
            unfold jtC
            linarith
  -- Step 8: Pullback identities and `(P1)`, `(P2)` / `(LJ_j)`, `(PJ_i)` properties.
  have step8 :
      (∀ z ∈ polydiscR n R_next, (γ * κ) * f_succ z = f_v (K_map z)) ∧
      (∀ (i : Fin n) (hp : p_v + 1 ≤ i.val) (hiv : i.val < v),
        ∀ z ∈ polydiscR n R_next,
          Real.rpow (γ * κ) (1 / (Λ_d[i.val]'(by omega))) * ren_succ.pre.rSys i z =
            ren_v.pre.rSys i (K_map z)) ∧
      SatisfiesP1 S.T f_v ∧
      SatisfiesP1 S.T f_succ ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p_v →
        SatisfiesP2At S.T j f_v ∧ SatisfiesP2At S.T j f_succ) ∧
      (∀ (i : Fin n), p_v + 1 ≤ i.val → i.val < v →
        (dz i (cplx (ren_v.pre.rSys i)) 0 = 1 ∧ SatisfiesPJ S.T i (ren_v.pre.rSys i)) ∧
        (dz i (cplx (ren_succ.pre.rSys i)) 0 = 1 ∧ SatisfiesPJ S.T i (ren_succ.pre.rSys i))) := by
    have hp_mono : p_v ≤ T₀.rank idx.succ := T₀.rank_mono idx
    have hr1_v := pre_r1_satisfiesP1_and_P2At hR_gt_one rfl ren_v.pre
    have hr1_s := pre_r1_satisfiesP1_and_P2At hR_gt_one rfl ren_succ.pre
    have hmul_cancel : ∀ (a : ℝ) (x y : ℝ), x = Real.rpow (γ * κ) (-a) * y →
        Real.rpow (γ * κ) a * x = y := by
      intro a x y hxy
      have hγκ_pos : 0 < γ * κ := mul_pos hγ_pos hκ_pos
      have hmul : (γ * κ) ^ a * (γ * κ) ^ (-a) = 1 := by
        rw [← Real.rpow_add hγκ_pos, add_neg_cancel, Real.rpow_zero]
      change (γ * κ) ^ a * x = y
      rw [hxy]
      calc (γ * κ) ^ a * (Real.rpow (γ * κ) (-a) * y)
          = ((γ * κ) ^ a * (γ * κ) ^ (-a)) * y := by
              change ((γ * κ) ^ a * ((γ * κ) ^ (-a) * y)) = _; ring
        _ = 1 * y := by rw [hmul]
        _ = y := one_mul y
    refine ⟨fun z hz => ?_, fun i hp hiv z hz => ?_, hr1_v.1, hr1_s.1,
      fun j hj1 hjp => ⟨hr1_v.2 j hj1 hjp, hr1_s.2 j hj1 (hjp.trans hp_mono)⟩,
      fun i hp hiv => ?_⟩
    · have h0_len : (⟨0, S.n_pos⟩ : Fin n).val < (Λ_d.take v).length := by
        rw [hΛ_v_len]; exact Nat.succ_pos _
      have heq := htw3.rSys_eq_getElem (Or.inl rfl) h0_len hz
      have hlam0 : (Λ_d.take v)[0]'h0_len = 1 := by
        simpa [_root_.List.getElem_take] using T₀.hΛ_d_mem.2.2.1 (by omega)
      rw [hlam0, div_one] at heq
      have h1 := hmul_cancel 1 (f_succ z) (f_v (K_map z)) heq
      simpa using h1
    · have hi_len : i.val < (Λ_d.take v).length := by rw [hΛ_v_len]; exact hiv
      have heq := htw3.rSys_eq_getElem (Or.inr ⟨hp, hiv⟩) hi_len hz
      have heq' : Real.rpow (γ * κ) (1 / (Λ_d.take v)[i.val]'hi_len) * ren_succ.pre.rSys i z =
          ren_v.pre.rSys i (K_map z) :=
        hmul_cancel (1 / (Λ_d.take v)[i.val]'hi_len) _ _ heq
      simpa [_root_.List.getElem_take] using heq'
    · have haux : p_v + 2 ≤ v := by omega
      have hrk_eq : T₀.rank idx.succ = p_v := T₀.rank_eq_of_aux idx haux
      exact ⟨pre_rk_satisfiesPJ hR_gt_one rfl ren_v.pre hp hiv,
        pre_rk_satisfiesPJ hR_gt_one rfl ren_succ.pre (hrk_eq.symm ▸ hp) (Nat.lt_succ_of_lt hiv)⟩
  -- Steps 9–13: Origin pure-jet vanishing for `K_map` via factored Faa di Bruno helpers.
  have hfv_cd : ContDiffOn ℝ (S.T : ℕ) (cplx f_v) (polydiscR n R_next) :=
    (ren_v.pre.smooth_r1.cplx).of_le (by simp)
  have hdiag_ne : ∀ (i : Fin n), i.val < v → dz i (fun y => K_map y i) 0 ≠ 0 := by
    intro i hiv
    exact jetTriangular_diag_ne v hv_lt_n K_map Θ_L_tilde Θ_L_tilde_inv Θ_R_tilde
      (ren_succ.ΘInv ∘ T₀.Θ_R_inv idx) X hX_hol htw2.H_fact
      htw2.Θ_L_poly.differentiable htw2.Θ_L_inv_poly.differentiable
      htw2.Θ_L_upper htw2.Θ_L_inv_upper htw2.Θ_L_rightInv
      htw2.Θ_R_poly.differentiable htw2.Θ_R_inv_poly.differentiable
      htw2.Θ_R_upper htw2.Θ_R_inv_upper htw2.Θ_R_leftInv
      (fun m hm => ⟨Real.rpow (γ * κ) (1 / (Λ_d[m.val]'(by omega))),
        (Real.rpow_pos_of_pos (mul_pos hγ_pos hκ_pos) _).ne', step4.1 m hm⟩)
      (fun k hvk w₁ w₂ hw => htw2.E_tail k hvk (Θ_R_tilde w₁) (Θ_R_tilde w₂) fun r hr =>
        htw2.Θ_R_upper r w₁ w₂ fun s hs => hw s (hr.trans hs))
      i hiv
  have step9 :
      ∀ (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ S.T - 1 →
        ν ⟨0, S.n_pos⟩ = 0 → wirt ν 0 (fun w => K_map w ⟨0, S.n_pos⟩) 0 = 0 :=
    jetTriangular_step9 S.n_pos S.T S.three_le_T R_next hR_pos K_map hK_hol htw2.H_zero
      f_v f_succ hfv_cd (γ * κ) step8.1 step8.2.2.1 step8.2.2.2.1
  have step11_13 :
      ∀ (i : Fin n), 1 ≤ i.val → i.val < v →
        ∀ (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ S.T - 1 →
          (∀ j : Fin n, j ≤ i → ν j = 0) →
          wirt ν 0 (fun w => K_map w i) 0 = 0 :=
    jetTriangular_step11_13 S.n_pos S.T S.three_le_T R_next hR_pos v p_v hv_lt_n
      K_map hK_hol htw2.H_zero step4.2.1 step4.2.2 hdiag_ne
      f_v f_succ hfv_cd ren_v.pre.rSys ren_succ.pre.rSys
      (fun i hp hiv => ((ren_v.pre.smooth_rk i hp hiv).cplx).of_le (by simp))
      (γ * κ) step8.1
      (fun i => if hi : i.val < v then Real.rpow (γ * κ) (1 / (Λ_d[i.val]'(by omega))) else 1)
      (fun i hp hiv z hz => by split_ifs; exact step8.2.1 i hp hiv z hz)
      step8.2.2.1 step8.2.2.2.1 step8.2.2.2.2.1 step8.2.2.2.2.2
  refine ⟨htw2.H_zero, step4.2.1, step4.2.2, fun ν hν1 hνT => ?_⟩
  exact ⟨⟨step9 ν hν1 hνT, (step7 ν hν1 hνT).1⟩,
    fun i hi1 hiv => ⟨step11_13 i hi1 hiv ν hν1 hνT, (step7 ν hν1 hνT).2.1 i hi1 hiv⟩,
    fun i hiv => (step7 ν hν1 hνT).2.2 i hiv⟩
end Catlin.C87.W7b
