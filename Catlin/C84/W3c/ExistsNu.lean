import Mathlib
import Catlin.C84.W3c.DefMu
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3c.LmuTangent
import Catlin.C84.W3c.Lem76
import Catlin.C84.W3a.Cartan
import Catlin.C84.W3c.Bprime
import Catlin.C84.W3c.VinBoundary
import Catlin.C84.W3c.IndexJ

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

private theorem contDiffOn_of_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : ContDiffOn ℝ ∞ L Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro j
  rcases hL j with ⟨p, _, hp⟩
  rw [hp, contDiffOn_univ]
  exact IsCodimOneField.contDiff_polyToFn p

private theorem ofHol_smoothOn_of_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : (CVField.ofHol L).SmoothOn Set.univ :=
  ⟨contDiffOn_of_HclassVF10 hL, contDiffOn_const⟩

private theorem ofBar_smoothOn_of_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : (CVField.ofBar L).SmoothOn Set.univ :=
  ⟨contDiffOn_const, contDiffOn_of_HclassVF10 hL⟩

private theorem evalListD_contDiffOn_univ {n : ℕ} {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ)
    (Ls : _root_.List (CVField n)) (hLs : ∀ Z ∈ Ls, Z.SmoothOn Set.univ) :
    ContDiffOn ℝ ∞ (evalListD f Ls) Set.univ := by
  suffices h : ∀ (k : ℕ) (Ls : _root_.List (CVField n)),
      Ls.length = k → (∀ Z ∈ Ls, Z.SmoothOn Set.univ) →
      ContDiffOn ℝ ∞ (evalListD f Ls) Set.univ from h Ls.length Ls rfl hLs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Ls hk hLs
    cases Ls with
    | nil =>
      change ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) Set.univ
      exact contDiffOn_const
    | cons A rest =>
      cases rest with
      | nil =>
        change ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) Set.univ
        exact contDiffOn_const
      | cons B tl =>
        cases tl with
        | nil =>
          have hA := hLs A (by simp)
          have hB := hLs B (by simp)
          have hd_fn : evalListD f [A, B] =
              fun z => ∑ m : Fin n, dz m f z * (A.bracket B).hol z m := by
            funext z; rfl
          rw [hd_fn]
          refine ContDiffOn.sum fun m _ => (hf.dz isOpen_univ m).mul ?_
          have hm : (fun z => (A.bracket B).hol z m) =
              fun z => A.apply (B.hol.coeff m) z - B.apply (A.hol.coeff m) z := rfl
          rw [hm]
          exact (CVField.SmoothOn.apply_contDiffOn isOpen_univ hA
              ((VField.contDiffOn_iff_coeff B.hol Set.univ).mp hB.1 m)).sub
            (CVField.SmoothOn.apply_contDiffOn isOpen_univ hB
              ((VField.contDiffOn_iff_coeff A.hol Set.univ).mp hA.1 m))
        | cons C tl' =>
          have hrest_sm : ContDiffOn ℝ ∞ (evalListD f (B :: C :: tl')) Set.univ :=
            ih (B :: C :: tl').length (by simp [← hk]) (B :: C :: tl') rfl
              fun Z hZ => hLs Z (_root_.List.mem_cons_of_mem _ hZ)
          have hcons : evalListD f (A :: B :: C :: tl') = A.apply (evalListD f (B :: C :: tl')) := rfl
          rw [hcons]
          exact CVField.SmoothOn.apply_contDiffOn isOpen_univ (hLs A (by simp)) hrest_sm

private theorem evalListD_append_applyList {n : ℕ} (f : Cn n → ℂ)
    (Ps Ls : _root_.List (CVField n)) (hLs : 2 ≤ Ls.length) :
    evalListD f (Ps ++ Ls) = CVField.applyList Ps (evalListD f Ls) := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    have hlen : 2 ≤ (Ps ++ Ls).length := by
      rw [_root_.List.length_append]
      omega
    rw [_root_.List.cons_append, evalListD_cons_of_two_le f P hlen, ih, CVField.applyList_cons]

private theorem applyList_mem_vanish_on_R {n : ℕ} {R : Set (Cn n)} {L₀ : VField n}
    (hL₀ : ContDiffOn ℝ ∞ L₀ Set.univ)
    (htan : ∀ (f : Cn n → ℂ), (∀ w ∈ R, DifferentiableAt ℝ f w) → (∀ w ∈ R, f w = 0) →
      ∀ w ∈ R, L₀.apply f w = 0 ∧ L₀.applyBar f w = 0)
    (Ps : _root_.List (CVField n))
    (hPs : ∀ P ∈ Ps, P = CVField.ofHol L₀ ∨ P = CVField.ofBar L₀)
    {g : Cn n → ℂ} (hg_sm : ContDiffOn ℝ ∞ g Set.univ) (hg_van : ∀ w ∈ R, g w = 0) :
    ContDiffOn ℝ ∞ (CVField.applyList Ps g) Set.univ ∧ ∀ w ∈ R, CVField.applyList Ps g w = 0 := by
  induction Ps with
  | nil => exact ⟨hg_sm, hg_van⟩
  | cons P Ps ih =>
    obtain ⟨hPs_sm, hPs_van⟩ := ih fun Q hQ => hPs Q (_root_.List.mem_cons_of_mem P hQ)
    have hP_sm : P.SmoothOn Set.univ := by
      rcases hPs P _root_.List.mem_cons_self with rfl | rfl
      · exact ⟨hL₀, contDiffOn_const⟩
      · exact ⟨contDiffOn_const, hL₀⟩
    have hdiff : ∀ w ∈ R, DifferentiableAt ℝ (CVField.applyList Ps g) w := fun w _ =>
      (hPs_sm.contDiffAt Filter.univ_mem).differentiableAt (by simp)
    refine ⟨CVField.SmoothOn.apply_contDiffOn isOpen_univ hP_sm hPs_sm, fun w hw => ?_⟩
    rw [CVField.applyList_cons]
    rcases hPs P _root_.List.mem_cons_self with rfl | rfl
    · rw [CVField.apply_ofHol]
      exact (htan _ hdiff hPs_van w hw).1
    · rw [CVField.apply_ofBar]
      exact (htan _ hdiff hPs_van w hw).2

private theorem split_ordered_word {n : ℕ} (k : Fin n) (w : Word n)
    (hw_ord : Word.IsOrdered w) (hw_le : ∀ x ∈ w, x.1.val ≤ k.val) :
    ∃ w₁ w₂ : Word n,
      w = w₁ ++ w₂ ∧
      (∀ x ∈ w₁, x.1 = k) ∧
      Word.IsOrdered w₂ ∧
      (∀ x ∈ w₂, x.1.val < k.val) := by
  induction w with
  | nil => exact ⟨[], [], rfl, by simp, _root_.List.Pairwise.nil, by simp⟩
  | cons a rest ih =>
    have ha_le : a.1.val ≤ k.val := hw_le a _root_.List.mem_cons_self
    have hrest_ord : Word.IsOrdered rest := by
      unfold Word.IsOrdered at hw_ord ⊢
      rw [_root_.List.map_cons, _root_.List.pairwise_cons] at hw_ord
      exact hw_ord.2
    have hrest_le : ∀ x ∈ rest, x.1.val ≤ k.val := fun x hx =>
      hw_le x (_root_.List.mem_cons_of_mem a hx)
    by_cases hak : a.1 = k
    · obtain ⟨w₁, w₂, heq, hw₁, hw₂_ord, hw₂_lt⟩ := ih hrest_ord hrest_le
      refine ⟨a :: w₁, w₂, by rw [heq]; rfl, fun x hx => ?_, hw₂_ord, hw₂_lt⟩
      rcases _root_.List.mem_cons.mp hx with rfl | hx'
      · exact hak
      · exact hw₁ x hx'
    · have ha_lt : a.1.val < k.val := by
        have hne : a.1.val ≠ k.val := fun h => hak (Fin.ext h)
        omega
      refine ⟨[], a :: rest, rfl, by simp, hw_ord, fun x hx => ?_⟩
      rcases _root_.List.mem_cons.mp hx with rfl | hx'
      · exact ha_lt
      · unfold Word.IsOrdered at hw_ord
        rw [_root_.List.map_cons, _root_.List.pairwise_cons] at hw_ord
        have hx_le : x.1 ≤ a.1 := hw_ord.1 x.1 (_root_.List.mem_map.mpr ⟨x, hx', rfl⟩)
        exact lt_of_le_of_lt hx_le ha_lt

private theorem exists_prefix_pair_of_two_le {α : Type*} :
    ∀ (L : _root_.List α), 2 ≤ L.length → ∃ (pre : _root_.List α) (a b : α), L = pre ++ [a, b]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => ⟨[], a, b, rfl⟩
  | x :: y :: z :: rest, _ => by
    obtain ⟨pre, a, b, h⟩ := exists_prefix_pair_of_two_le (y :: z :: rest) (by simp)
    exact ⟨x :: pre, a, b, by rw [h]; rfl⟩

private theorem exists_prefix_pair_of_append_lt_two {n : ℕ} {μIdx : Fin n}
    {w₁ w₂ : Word n} (h2 : 2 ≤ (w₁ ++ w₂).length)
    (hw₁ : ∀ x ∈ w₁, x.1 = μIdx) (hw₂ : w₂.length < 2) :
    ∃ (w_pre : Word n) (a b : Fin n × Bool),
      w₁ ++ w₂ = w_pre ++ [a, b] ∧
      (∀ x ∈ w_pre, x.1 = μIdx) ∧
      a.1 = μIdx ∧
      b ∈ w₁ ++ w₂ := by
  obtain ⟨w_pre, a, b, heq⟩ := exists_prefix_pair_of_two_le (w₁ ++ w₂) h2
  rcases _root_.List.append_eq_append_iff.mp heq with ⟨t, _, hw₂_eq⟩ | ⟨t, hw₁_eq, ht_eq⟩
  · have hlen := congrArg _root_.List.length hw₂_eq
    simp only [_root_.List.length_append, _root_.List.length_cons, _root_.List.length_nil] at hlen
    omega
  · cases t with
    | nil =>
      simp only [_root_.List.nil_append] at ht_eq
      have hlen := congrArg _root_.List.length ht_eq
      simp only [_root_.List.length_cons, _root_.List.length_nil] at hlen
      omega
    | cons t₀ ts =>
      simp only [_root_.List.cons_append, _root_.List.cons.injEq] at ht_eq
      obtain ⟨rfl, _⟩ := ht_eq
      refine ⟨w_pre, a, b, heq, fun x hx => hw₁ x (hw₁_eq ▸ _root_.List.mem_append_left _ hx),
        hw₁ a (hw₁_eq ▸ _root_.List.mem_append_right _ _root_.List.mem_cons_self),
        heq ▸ _root_.List.mem_append_right _ (_root_.List.mem_cons_of_mem _ _root_.List.mem_cons_self)⟩

private theorem existsNu_step1 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n)
    (h_abs : ¬ (p + 3 ≤ defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) ∧
      ExistsNonzeroPropJOn p (defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n))
        (defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 2)
        Λ.recip (fieldLPrime B.toBoundaryData Λ.recip L_n)
        (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩) (axisR Λ.recip L_n))) :
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let R := axisR Λ.recip L_n
    let μ := defMu p L' j₁
    (∀ w : Word n, Word.HasPropertyJNat p μ (μ - 1) Λ.recip w →
      ∀ z ∈ R, evalListD (cplx ρ₁) (Word.realize L' w) z = 0) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ →
      ∀ w ∈ R, rhoFn B.toBoundaryData Λ.recip L_n k w = 0) := by
  intro j₁ L' ρ₁ R μ
  change ¬ (p + 3 ≤ μ ∧ ExistsNonzeroPropJOn p μ (μ - 2) Λ.recip L' ρ₁ R) at h_abs
  have hμ_le_n : μ ≤ n := defMu_le_n p L' j₁
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i :=
    Λ.isFinite_iff_recip_pos.mp hT.isStandard.isFinite
  obtain ⟨⟨hB'_ex, _⟩, _⟩ := Bprime B Λ hT L_n hLn hm
  obtain ⟨B', hB'_data, _, _, hB'_comm, _⟩ := hB'_ex
  have hρ_eq_B' : ∀ i : Fin n, rhoFn B.toBoundaryData Λ.recip L_n i = B'.r i := fun i =>
    congrFun (congrArg BoundaryData.r hB'_data).symm i
  have hρ₁_eq_B' : ρ₁ = B'.r ⟨0, B'.hn⟩ := hρ_eq_B' ⟨0, B.hn⟩
  have hL'_eq_B' : ∀ i : Fin n, i.val < n - 1 → L' i = B'.L i := fun i hi => by
    dsimp [L']
    rw [fieldLPrime_of_lt _ _ _ (by omega)]
    exact congrFun (congrArg BoundaryData.L hB'_data).symm i
  have hvan_word : ∀ w : Word n, Word.HasPropertyJNat p μ (μ - 1) Λ.recip w →
      ∀ z ∈ R, evalListD (cplx ρ₁) (Word.realize L' w) z = 0 := by
    intro w hw z hz
    by_contra hne
    have hw' := hw
    rcases hw' with ⟨⟨_, _⟩, hwJ⟩
    have hμ_ge : p + 3 ≤ μ := by
      have h1 := hwJ.1
      have h2 := hwJ.2.1
      dsimp at h1 h2
      omega
    have hsub : μ - 2 + 1 = μ - 1 := by omega
    exact h_abs ⟨hμ_ge, w, by rwa [hsub], z, hz, hne⟩
  refine ⟨hvan_word, fun k hk_lo hk_hi w hwR => ?_⟩
  have hμ_ge : p + 3 ≤ μ := by omega
  have hk_lt : k.val < n - 1 := by omega
  rcases B'.bs2_b k hk_lo hk_lt with ⟨hlen_k, hord_k, hadm_k, hcval_k, _⟩
  have hreal_eq : Word.realize B'.L (B'.w k).tail = Word.realize L' (B'.w k).tail := by
    unfold Word.realize
    refine _root_.List.map_congr_left fun x hx => ?_
    have hx_in : x ∈ B'.w k := _root_.List.mem_of_mem_tail hx
    have hx_le : x.1.val ≤ k.val := (hadm_k.1.2 x hx_in).2
    rw [hL'_eq_B' x.1 (by omega)]
  have hpropJ : Word.HasPropertyJNat p μ (μ - 1) Λ.recip (B'.w k).tail := by
    let μSub : Fin n := ⟨μ - 2, by omega⟩
    have hμSub_val : μSub.val = μ - 2 := rfl
    have hsub : μ - 1 = μSub.val + 1 := by omega
    rw [hsub, Word.hasPropertyJNat_succ_val_iff]
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [_root_.List.length_tail]
      omega
    · cases hwk : B'.w k with
      | nil => simp [hwk] at hlen_k
      | cons a tl =>
        simp only [_root_.List.tail_cons]
        unfold Word.IsOrdered at hord_k ⊢
        rw [hwk, _root_.List.map_cons, _root_.List.pairwise_cons] at hord_k
        exact hord_k.2
    · intro x hx
      have hx_in : x ∈ B'.w k := _root_.List.mem_of_mem_tail hx
      have hx_step := hadm_k.1.2 x hx_in
      exact ⟨hx_step.1, by omega⟩
    · cases hwk : B'.w k with
      | nil => simp [hwk] at hlen_k
      | cons hd tl =>
        simp only [_root_.List.tail_cons]
        have hhd_eq : hd.1 = k := by
          obtain ⟨x, hx, hxk⟩ := Word.exists_mem_of_countIdx_pos hadm_k.2.1
          rw [hwk] at hx
          rcases _root_.List.mem_cons.mp hx with rfl | hxtl
          · exact hxk
          · unfold Word.IsOrdered at hord_k
            rw [hwk, _root_.List.map_cons, _root_.List.pairwise_cons] at hord_k
            have hx_ge : x.1 ≤ hd.1 := hord_k.1 x.1 (_root_.List.mem_map.mpr ⟨x, hxtl, rfl⟩)
            have hhd_le : hd.1.val ≤ k.val := (hadm_k.1.2 hd (hwk ▸ _root_.List.mem_cons_self)).2
            exact Fin.ext (by have := hxk ▸ hx_ge; omega)
        have hsum_eq :
            propJWeightSum p μ Λ.recip μSub tl =
              ∑ j : Fin n,
                if p + 1 ≤ j.val ∧ j.val < μ - 1 then (Word.countIdx tl j : ℝ) * Λ.recip j else 0 := by
          unfold propJWeightSum fieldZeroFinset
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : p + 1 ≤ j.val ∧ j.val < μ - 1
          · have hj_le : j ≤ μSub := Fin.le_def.mpr (by omega)
            have hrec_le : Λ.recip μSub ≤ Λ.recip j := Λ.antitone_recip hj_le
            simp only [hj, and_self, ↓reduceIte, max_eq_left hrec_le]
          · simp only [hj, ↓reduceIte]
        have hcat : (B'.w k).lowerWeightSum p k B'.c + ((B'.w k).countIdx k : ℝ) / B'.c k = 1 := by
          rw [← hcval_k]
          exact Word.lowerWeightSum_add_div_cVal_eq_one hadm_k
        have hc_eq : ∀ j : Fin n, p + 1 ≤ j.val → j.val ≤ k.val → B'.c j = Λ.toRealTuple j :=
          fun j hj1 hjk => W4.c_eq_toRealTuple_of_commutatorMultitypeV hT.isStandard.isFinite
            hB'_comm hj1 (by omega)
        have hterm_eq :
            (∑ j : Fin n,
              if p + 1 ≤ j.val ∧ j.val < μ - 1 then (Word.countIdx tl j : ℝ) * Λ.recip j else 0) =
              ((B'.w k).lowerWeightSum p k B'.c + ((B'.w k).countIdx k : ℝ) / B'.c k) - Λ.recip k := by
          have hsplit_sum :
              (B'.w k).lowerWeightSum p k B'.c + ((B'.w k).countIdx k : ℝ) / B'.c k - Λ.recip k =
                ∑ j : Fin n,
                  ((if p + 1 ≤ j.val ∧ j.val < k.val then ((B'.w k).countIdx j : ℝ) / B'.c j else 0) +
                    if j = k then ((B'.w k).countIdx k : ℝ) / B'.c k - Λ.recip k else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte, Word.lowerWeightSum]
            ring
          rw [hsplit_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcnt_j := Word.countIdx_cons hd tl j
          rw [← hwk] at hcnt_j
          by_cases hjk_eq : j = k
          · subst hjk_eq
            have hjk_rng : p + 1 ≤ j.val ∧ j.val < μ - 1 := ⟨hk_lo, by omega⟩
            have hc_j : B'.c j = Λ.toRealTuple j := hc_eq j hk_lo le_rfl
            simp only [hjk_rng, and_self, ↓reduceIte, lt_self_iff_false, and_false, zero_add,
              hcnt_j, hhd_eq, hc_j, Weight.toRealTuple, div_inv_eq_mul, Nat.cast_add,
              Nat.cast_one]
            ring
          · have hhd_ne : hd.1 ≠ j := hhd_eq ▸ Ne.symm hjk_eq
            by_cases hj_lo : p + 1 ≤ j.val ∧ j.val < k.val
            · have hj_rng : p + 1 ≤ j.val ∧ j.val < μ - 1 := ⟨hj_lo.1, by omega⟩
              have hc_j : B'.c j = Λ.toRealTuple j := hc_eq j hj_lo.1 (Nat.le_of_lt hj_lo.2)
              simp only [hj_rng, and_self, ↓reduceIte, hj_lo, hjk_eq, add_zero, hcnt_j,
                hhd_ne, zero_add, hc_j, Weight.toRealTuple, div_inv_eq_mul]
            · have hj_gt : k.val < j.val ∨ j.val < p + 1 := by
                have hne_val : j.val ≠ k.val := fun h => hjk_eq (Fin.ext h)
                omega
              have htl_zero : Word.countIdx tl j = 0 := by
                refine Word.countIdx_eq_zero_of_forall_ne fun x hx hxj => ?_
                have hx_in : x ∈ B'.w k := hwk ▸ _root_.List.mem_cons_of_mem hd hx
                have hx_step := hadm_k.1.2 x hx_in
                rw [hxj] at hx_step
                omega
              split_ifs <;> simp [htl_zero]
        rw [hsum_eq, hterm_eq, hcat]
        linarith [hrecip_pos k]
  rw [hρ_eq_B' k, B'.bs2_d k hk_lo hk_lt w (Set.mem_univ w), hreal_eq, ← hρ₁_eq_B']
  rw [hvan_word (B'.w k).tail hpropJ w hwR]
  cases B'.useIm k <;> simp [realPartChoice]

private theorem existsNu_step2 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n)
    (hvan : ∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 <
      defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) →
      ∀ w ∈ axisR Λ.recip L_n, rhoFn B.toBoundaryData Λ.recip L_n k w = 0) :
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let R := axisR Λ.recip L_n
    let μ := defMu p L' j₁
    ∃ hμ : p + 2 ≤ μ ∧ μ < n,
      let μIdx : Fin n := ⟨μ - 1, by omega⟩
      defMuCoeff p L' j₁ μIdx ≠ 0 ∧
      (∀ w ∈ R, defMuCoeff p L' j₁ μIdx • L' μIdx w = Cn.e j₁) ∧
      (∀ (f : Cn n → ℂ), (∀ w ∈ R, DifferentiableAt ℝ f w) → (∀ w ∈ R, f w = 0) →
        ∀ w ∈ R, (L' μIdx).apply f w = 0 ∧ (L' μIdx).applyBar f w = 0) := by
  intro j₁ L' R μ
  change ∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ →
    ∀ w ∈ R, rhoFn B.toBoundaryData Λ.recip L_n k w = 0 at hvan
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i :=
    Λ.isFinite_iff_recip_pos.mp hT.isStandard.isFinite
  obtain ⟨hμ_pos, _, _, hL_eq_raw⟩ := LmuTangent B Λ hT L_n hLn hm hvan
  have hμ_pos' : 0 < μ ∧ μ ≤ n := hμ_pos
  let μIdx : Fin n := ⟨μ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hμ_pos'.1 Nat.zero_lt_one) hμ_pos'.2⟩
  let d := defMuCoeff p L' j₁
  have hL_eq : ∀ w ∈ R, d μIdx • L' μIdx w = Cn.e j₁ := hL_eq_raw
  have hd_ne : d μIdx ≠ 0 := by
    intro hd0
    have h0 := hL_eq 0 (zero_mem_axisR Λ.recip L_n)
    rw [hd0, zero_smul] at h0
    exact (cn_e_ne_zero j₁).symm h0
  have hp2_le_μ : p + 2 ≤ μ := by
    by_contra hlt
    have hμIdx_lt : μIdx.val < p + 1 := by dsimp [μIdx]; omega
    exact hd_ne (defMuCoeff_eq_zero_of_lt p L' j₁ hμIdx_lt)
  have hμ_lt_n : μ < n := by
    by_contra hge
    have hμ_eq_n : μ = n := by omega
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt B.hn Nat.zero_lt_one⟩
    have hμIdx_last : μIdx = lastIdx := Fin.ext (by dsimp [μIdx, lastIdx]; omega)
    let Φ := mapPhi B.toBoundaryData Λ.recip L_n
    have hBiΦ : IsBiholomorphOn Φ Set.univ Set.univ :=
      isBiholomorphOn_mapPhi B.toBoundaryData Λ.recip L_n
    have hΦ0_diff : DifferentiableAt ℂ Φ 0 :=
      hBiΦ.differentiableOn.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ 0))
    have hΦ0 : Φ 0 = 0 := mapPhi_zero B.toBoundaryData hrecip_pos L_n
    have hL_last_fd : fderiv ℂ Φ 0 (L' lastIdx 0) = Cn.e lastIdx := by
      have hL_eq_pb : L' lastIdx = VField.pullback Φ L_n :=
        fieldLPrime_last B.hn B.toBoundaryData Λ.recip L_n
      have hLn0 : L_n 0 = Cn.e lastIdx := hLn.L_zero
      rw [hL_eq_pb]
      change fderiv ℂ Φ 0 (clmInv (fderiv ℂ Φ 0) (L_n (Φ 0))) = Cn.e lastIdx
      rw [apply_clmInv (hBiΦ.bijective_fderiv (Set.mem_univ 0)), hΦ0, hLn0]
    have hfd_last : ∀ v : Cn n, fderiv ℂ Φ 0 v lastIdx = v lastIdx := by
      intro v
      let π : Cn n →L[ℂ] ℂ := EuclideanSpace.proj lastIdx
      have hπ_comp : (fun w => π (Φ w)) = π :=
        funext fun w => mapPhi_last B.hn B.toBoundaryData Λ.recip L_n w
      have hcomp : HasFDerivAt (fun w => π (Φ w)) (π.comp (fderiv ℂ Φ 0)) 0 :=
        π.hasFDerivAt.comp 0 hΦ0_diff.hasFDerivAt
      rw [hπ_comp] at hcomp
      exact DFunLike.congr_fun (hcomp.unique π.hasFDerivAt) v
    have hJ'_ne : (orbitIdxJPrime Λ.recip L_n).Nonempty := (indexJ B Λ hT L_n hLn hm).2.1
    have hj₁_mem_J' : j₁ ∈ orbitIdxJPrime Λ.recip L_n :=
      orbitFirstIdx_mem_orbitIdxJPrime_of_nonempty B.hn Λ.recip L_n hJ'_ne
    have hj₁_lt : j₁.val < n - 1 := (mem_orbitIdxJPrime_iff.mp hj₁_mem_J').2
    have hj₁_ne : j₁ ≠ lastIdx := fun heq => by
      have := congrArg Fin.val heq
      dsimp [lastIdx] at this
      omega
    have heq0 := hL_eq 0 (zero_mem_axisR Λ.recip L_n)
    rw [hμIdx_last] at heq0
    have hfd0 := congrArg (fun v => (fderiv ℂ Φ 0 v) lastIdx) heq0
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, hL_last_fd, hfd_last] at hfd0
    simp only [Cn.e_apply, ↓reduceIte, mul_one, hj₁_ne.symm] at hfd0
    exact hd_ne (by simpa [hμIdx_last] using hfd0)
  refine ⟨⟨hp2_le_μ, hμ_lt_n⟩, hd_ne, hL_eq, fun f hf_diff hf_zero w hw => ?_⟩
  have hR_eq : R = coordAxis j₁ := by simp [R, axisR, B.hn, j₁]
  have hline : ∀ θ : ℂ, f (w + θ • (Cn.e j₁ : Cn n)) = 0 := by
    intro θ
    have hw_axis : w ∈ coordAxis j₁ := hR_eq ▸ hw
    obtain ⟨θ₀, hθ₀⟩ :=
      (coordAxis_eq_range j₁ ▸ hw_axis : w ∈ Set.range fun c : ℂ => c • (Cn.e j₁ : Cn n))
    have hmemR : w + θ • (Cn.e j₁ : Cn n) ∈ R := by
      rw [← hθ₀, ← add_smul, hR_eq]
      exact smul_e_mem_coordAxis j₁ (θ₀ + θ)
    exact hf_zero _ hmemR
  have hfderiv_zero : ∀ u : Cn n, (∀ r : ℝ, f (w + (r : ℂ) • u) = 0) →
      fderiv ℝ f w u = 0 := by
    intro u hu
    let γ : ℝ → Cn n := fun r => w + (r : ℂ) • u
    have hγ : HasDerivAt γ u 0 := by
      have hsm : HasDerivAt (fun r : ℝ => r • u) ((1 : ℝ) • u) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const u
      simpa [γ, Complex.real_smul] using hsm.const_add w
    have hγ0 : γ 0 = w := by simp [γ]
    have hf' : HasFDerivAt f (fderiv ℝ f w) (γ 0) := hγ0 ▸ (hf_diff w hw).hasFDerivAt
    have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f w u) 0 := hf'.comp_hasDerivAt 0 hγ
    have hconst : (f ∘ γ) = (0 : ℝ → ℂ) := funext hu
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have hv0 : fderiv ℝ f w (Cn.e j₁) = 0 := hfderiv_zero _ fun r => hline (r : ℂ)
  have hiv0 : fderiv ℝ f w (Complex.I • (Cn.e j₁ : Cn n)) = 0 :=
    hfderiv_zero _ fun r => by simpa [smul_smul] using hline ((r : ℂ) * Complex.I)
  have hdz_e : dzDir (Cn.e j₁ : Cn n) f w = 0 := by simp [dzDir, hv0, hiv0]
  have hdzbar_e : dzbarDir (Cn.e j₁ : Cn n) f w = 0 := by simp [dzbarDir, hv0, hiv0]
  have hLw : L' μIdx w = (d μIdx)⁻¹ • (Cn.e j₁ : Cn n) := by
    have h1 := congrArg (fun v : Cn n => (d μIdx)⁻¹ • v) (hL_eq w hw)
    simpa [smul_smul, hd_ne] using h1
  rw [VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, hLw, dzDir_smul_dir,
    dzbarDir_smul_dir, hdz_e, hdzbar_e, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

private theorem existsNu_step3 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n)
    (hμ : p + 2 ≤ defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) ∧
      defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) < n)
    (hd_ne : defMuCoeff p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n)
      ⟨defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 1, by omega⟩ ≠ 0)
    (hL_eq : ∀ w ∈ axisR Λ.recip L_n,
      defMuCoeff p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n)
        ⟨defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 1, by omega⟩ •
        fieldLPrime B.toBoundaryData Λ.recip L_n
          ⟨defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 1, by omega⟩ w =
        Cn.e (orbitFirstIdx B.hn Λ.recip L_n))
    (htan : ∀ (f : Cn n → ℂ),
      (∀ w ∈ axisR Λ.recip L_n, DifferentiableAt ℝ f w) →
      (∀ w ∈ axisR Λ.recip L_n, f w = 0) →
      ∀ w ∈ axisR Λ.recip L_n,
        (fieldLPrime B.toBoundaryData Λ.recip L_n
          ⟨defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 1, by omega⟩).apply f w = 0 ∧
        (fieldLPrime B.toBoundaryData Λ.recip L_n
          ⟨defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 1, by omega⟩).applyBar f w = 0) :
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let μ := defMu p L' j₁
    ∃ (w₁ w₂ : Word n),
      let μIdx : Fin n := ⟨μ - 1, by have h1 : p + 2 ≤ μ ∧ μ < n := hμ; omega⟩
      (∀ x ∈ w₁, x.1 = μIdx) ∧
      w₂.IsOrdered ∧
      2 ≤ w₂.length ∧
      (∀ x ∈ w₂, p + 1 ≤ x.1.val ∧ x.1.val < μIdx.val) ∧
      (w₁ ++ w₂).lowerWeightSum p μIdx Λ.toRealTuple < 1 ∧
      evalListD (cplx ρ₁) (Word.realize L' (w₁ ++ w₂)) 0 ≠ 0 := by
  intro j₁ L' ρ₁ μ
  have hμ' : p + 2 ≤ μ ∧ μ < n := hμ
  let μIdx : Fin n := ⟨μ - 1, by omega⟩
  have hμIdx_val : μIdx.val = μ - 1 := rfl
  have hμIdx_lo : p + 1 ≤ μIdx.val := by omega
  have hμIdx_lt : μIdx.val < n - 1 := by omega
  have hd_ne' : defMuCoeff p L' j₁ μIdx ≠ 0 := hd_ne
  have hL_eq' : ∀ w ∈ axisR Λ.recip L_n, defMuCoeff p L' j₁ μIdx • L' μIdx w = Cn.e j₁ := hL_eq
  obtain ⟨⟨hB'_ex, hρ_homog, hL'_homog, _⟩, _, _, ⟨_, _, hL'_kill_r1, _⟩⟩ :=
    Bprime B Λ hT L_n hLn hm
  obtain ⟨B', hB'_data, _, _, hB'_comm, _⟩ := hB'_ex
  have hρ₁_eq_B' : ρ₁ = B'.r ⟨0, B'.hn⟩ :=
    congrFun (congrArg BoundaryData.r hB'_data).symm ⟨0, B.hn⟩
  have hL'_eq_B' : ∀ i : Fin n, i.val < n - 1 → L' i = B'.L i := fun i hi => by
    dsimp [L']
    rw [fieldLPrime_of_lt _ _ _ (by omega)]
    exact congrFun (congrArg BoundaryData.L hB'_data).symm i
  have hρ₁_cplx_sm : ContDiffOn ℝ ∞ (cplx ρ₁) Set.univ := by
    rcases hρ_homog ⟨0, B.hn⟩ (Or.inl rfl) with ⟨P, _, hP⟩
    change cplx ρ₁ = Poly.toFn P at hP
    rw [hP, contDiffOn_univ]
    exact IsCodimOneField.contDiff_polyToFn P
  have hρ₁_sm : ContDiffOn ℝ ∞ ρ₁ Set.univ := by
    have heq : ρ₁ = Complex.reCLM ∘ cplx ρ₁ := by funext z; simp [cplx]
    rw [heq]
    exact Complex.reCLM.contDiff.comp_contDiffOn hρ₁_cplx_sm
  have hρ₁_c2 : ContDiffOn ℝ 2 ρ₁ Set.univ := hρ₁_sm.of_le (by simp)
  rcases B'.bs2_b μIdx hμIdx_lo hμIdx_lt with ⟨hlen_W, hord_W, hadm_W, _, hne_W⟩
  let W := B'.w μIdx
  have hreal_W : Word.realize B'.L W = Word.realize L' W := by
    unfold Word.realize
    refine _root_.List.map_congr_left fun x hx => ?_
    have hx_le := (hadm_W.1.2 x hx).2
    rw [hL'_eq_B' x.1 (by omega)]
  rw [← hρ₁_eq_B', hreal_W] at hne_W
  have hadm_Λ : W.IsAdmissible p μIdx Λ.toRealTuple :=
    (W4.isAdmissible_congr (fun j hj1 hjμ =>
      W4.c_eq_toRealTuple_of_commutatorMultitypeV hT.isStandard.isFinite hB'_comm hj1
        (by omega)) W).mp hadm_W
  obtain ⟨w₁, w₂, hW_eq, hw₁, hw₂_ord, hw₂_lt⟩ :=
    split_ordered_word μIdx W hord_W (fun x hx => (hadm_W.1.2 x hx).2)
  have hw₂_rng : ∀ x ∈ w₂, p + 1 ≤ x.1.val ∧ x.1.val < μIdx.val := by
    intro x hx
    have hxW : x ∈ W := hW_eq ▸ _root_.List.mem_append_right w₁ hx
    exact ⟨(hadm_W.1.2 x hxW).1, hw₂_lt x hx⟩
  have hw₂_len : 2 ≤ w₂.length := by
    by_contra hlt2
    have hW2 : 2 ≤ (w₁ ++ w₂).length := by
      rw [← hW_eq]
      exact le_trans (by decide : 2 ≤ 3) hlen_W
    obtain ⟨w_pre, a, b, hpre_eq, hw_pre, ha_eq, hb_mem⟩ :=
      exists_prefix_pair_of_append_lt_two hW2 hw₁ (by omega)
    have hW_pre : W = w_pre ++ [a, b] := hW_eq.trans hpre_eq
    have hb_in_W : b ∈ W := hW_eq ▸ hb_mem
    have hb_lo : p + 1 ≤ b.1.val := (hadm_W.1.2 b hb_in_W).1
    have hb_lt : b.1.val < n - 1 := by
      have := (hadm_W.1.2 b hb_in_W).2
      omega
    let L_a := L' μIdx
    let L_b := L' b.1
    have hLa_hom : L_a ∈ HclassVF10 Λ.recip (Λ.recip μIdx) :=
      hL'_homog μIdx (by omega)
    have hLb_hom : L_b ∈ HclassVF10 Λ.recip (Λ.recip b.1) :=
      hL'_homog b.1 (by omega)
    have hLa_sm : ContDiffOn ℝ ∞ L_a Set.univ := contDiffOn_of_HclassVF10 hLa_hom
    have hLb_sm : ContDiffOn ℝ ∞ L_b Set.univ := contDiffOn_of_HclassVF10 hLb_hom
    have hLa_kill : ∀ z ∈ Set.univ, L_a.apply (cplx ρ₁) z = 0 := fun z _ =>
      (hL'_kill_r1 μIdx hμIdx_lo hμIdx_lt z).1
    have hLb_kill : ∀ z ∈ Set.univ, L_b.apply (cplx ρ₁) z = 0 := fun z _ =>
      (hL'_kill_r1 b.1 hb_lo hb_lt z).1
    have hVb := (VinBoundary B Λ hT L_n hLn hm).2.2
    let X_a : CVField n := if a.2 then CVField.ofBar L_a else CVField.ofHol L_a
    let X_b : CVField n := if b.2 then CVField.ofBar L_b else CVField.ofHol L_b
    have hXa_sm : X_a.SmoothOn Set.univ := by
      cases ha2 : a.2 <;> simp only [X_a, ha2, Bool.false_eq_true, ↓reduceIte]
      · exact ofHol_smoothOn_of_HclassVF10 hLa_hom
      · exact ofBar_smoothOn_of_HclassVF10 hLa_hom
    have hXb_sm : X_b.SmoothOn Set.univ := by
      cases hb2 : b.2 <;> simp only [X_b, hb2, Bool.false_eq_true, ↓reduceIte]
      · exact ofHol_smoothOn_of_HclassVF10 hLb_hom
      · exact ofBar_smoothOn_of_HclassVF10 hLb_hom
    have hpair_van : ∀ w ∈ axisR Λ.recip L_n, evalListD (cplx ρ₁) [X_a, X_b] w = 0 := by
      intro w hw
      rw [evalListD_pair]
      have hcart_ab := cartan isOpen_univ hρ₁_c2 (hLa_sm.of_le (by simp)) (hLb_sm.of_le (by simp))
        hLa_kill hLb_kill w (Set.mem_univ w)
      have hcart_ba := cartan isOpen_univ hρ₁_c2 (hLb_sm.of_le (by simp)) (hLa_sm.of_le (by simp))
        hLb_kill hLa_kill w (Set.mem_univ w)
      have hLa_null : L_a w ∈ DF78.nullSpace ρ₁ w := by
        have he := hVb w hw
        have hLw : L_a w = (defMuCoeff p L' j₁ μIdx)⁻¹ • (Cn.e j₁ : Cn n) := by
          have h1 := congrArg (fun v : Cn n => (defMuCoeff p L' j₁ μIdx)⁻¹ • v) (hL_eq' w hw)
          simpa [L_a, smul_smul, hd_ne'] using h1
        rw [hLw]
        exact Submodule.smul_mem _ _ he
      have hlevi_ab : leviAt (cplx ρ₁) w (L_a w) (L_b w) = 0 :=
        DF78.leviAt_eq_zero_right_of_mem_nullSpace hLa_null (L_b w)
      have hlevi_ba : leviAt (cplx ρ₁) w (L_b w) (L_a w) = 0 := by
        have hconj := conj_leviAt_cplx (w := w) (hρ₁_c2.contDiffAt Filter.univ_mem) (L_b w) (L_a w)
        rw [hlevi_ab] at hconj
        exact (starRingEnd ℂ).map_eq_zero_iff.mp hconj
      cases ha2 : a.2 <;> cases hb2 : b.2
      · simp only [X_a, X_b, ha2, hb2, Bool.false_eq_true, ↓reduceIte]
        exact hcart_ab.2.2.1
      · simp only [X_a, X_b, ha2, hb2, Bool.false_eq_true, ↓reduceIte]
        rw [hcart_ab.1, CVField.ddbar_ofHol_ofBar, hlevi_ab]
      · simp only [X_a, X_b, ha2, hb2, Bool.false_eq_true, ↓reduceIte]
        rw [hcart_ba.2.1, CVField.ddbar_ofHol_ofBar, hlevi_ba, neg_zero]
      · simp only [X_a, X_b, ha2, hb2, ↓reduceIte]
        exact hcart_ab.2.2.2
    have hpair_sm : ContDiffOn ℝ ∞ (evalListD (cplx ρ₁) [X_a, X_b]) Set.univ :=
      evalListD_contDiffOn_univ hρ₁_cplx_sm [X_a, X_b] fun Z hZ => by
        rcases _root_.List.mem_cons.mp hZ with rfl | hZ'
        · exact hXa_sm
        · rcases _root_.List.mem_cons.mp hZ' with rfl | hZ''
          · exact hXb_sm
          · cases hZ''
    have hPs_mem : ∀ P ∈ Word.realize L' w_pre,
        P = CVField.ofHol L_a ∨ P = CVField.ofBar L_a := by
      intro P hP
      rcases _root_.List.mem_map.mp hP with ⟨x, hx, rfl⟩
      have hx_eq : x.1 = μIdx := hw_pre x hx
      cases hx2 : x.2
      · left; simp [L_a, hx_eq]
      · right; simp [L_a, hx_eq]
    have happ_van := (applyList_mem_vanish_on_R hLa_sm htan (Word.realize L' w_pre)
      hPs_mem hpair_sm hpair_van).2 0 (zero_mem_axisR Λ.recip L_n)
    have hreal_split : Word.realize L' W = Word.realize L' w_pre ++ [X_a, X_b] := by
      rw [hW_pre]
      unfold Word.realize
      rw [_root_.List.map_append]
      simp [X_a, X_b, L_a, L_b, ha_eq]
    rw [hreal_split, evalListD_append_applyList (cplx ρ₁) (Word.realize L' w_pre) [X_a, X_b]
      (by simp)] at hne_W
    exact hne_W happ_van
  have hsum_w : (w₁ ++ w₂).lowerWeightSum p μIdx Λ.toRealTuple < 1 := by
    rw [← hW_eq]
    exact hadm_Λ.2.2
  have hne_w : evalListD (cplx ρ₁) (Word.realize L' (w₁ ++ w₂)) 0 ≠ 0 := by
    rw [← hW_eq]
    exact hne_W
  exact ⟨w₁, w₂, hw₁, hw₂_ord, hw₂_len, hw₂_rng, hsum_w, hne_w⟩

private theorem existsNu_step4 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n)
    (hμ : p + 2 ≤ defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) ∧
      defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) < n)
    (htan : ∀ (f : Cn n → ℂ),
      (∀ w ∈ axisR Λ.recip L_n, DifferentiableAt ℝ f w) →
      (∀ w ∈ axisR Λ.recip L_n, f w = 0) →
      ∀ w ∈ axisR Λ.recip L_n,
        (fieldLPrime B.toBoundaryData Λ.recip L_n
          ⟨defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 1, by omega⟩).apply f w = 0 ∧
        (fieldLPrime B.toBoundaryData Λ.recip L_n
          ⟨defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 1, by omega⟩).applyBar f w = 0)
    (hvan_word : ∀ w : Word n,
      Word.HasPropertyJNat p
        (defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n))
        (defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 1) Λ.recip w →
      ∀ z ∈ axisR Λ.recip L_n,
        evalListD (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩))
          (Word.realize (fieldLPrime B.toBoundaryData Λ.recip L_n) w) z = 0)
    (hstep3 : ∃ (w₁ w₂ : Word n),
      let μIdx : Fin n :=
        ⟨defMu p (fieldLPrime B.toBoundaryData Λ.recip L_n) (orbitFirstIdx B.hn Λ.recip L_n) - 1, by omega⟩
      (∀ x ∈ w₁, x.1 = μIdx) ∧
      w₂.IsOrdered ∧
      2 ≤ w₂.length ∧
      (∀ x ∈ w₂, p + 1 ≤ x.1.val ∧ x.1.val < μIdx.val) ∧
      (w₁ ++ w₂).lowerWeightSum p μIdx Λ.toRealTuple < 1 ∧
      evalListD (cplx (rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩))
        (Word.realize (fieldLPrime B.toBoundaryData Λ.recip L_n) (w₁ ++ w₂)) 0 ≠ 0) :
    False := by
  let j₁ := orbitFirstIdx B.hn Λ.recip L_n
  let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
  let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
  let R := axisR Λ.recip L_n
  let μ := defMu p L' j₁
  have hμ' : p + 2 ≤ μ ∧ μ < n := hμ
  let μIdx : Fin n := ⟨μ - 1, by omega⟩
  have hμIdx_val : μIdx.val = μ - 1 := rfl
  change ∀ (f : Cn n → ℂ), (∀ w ∈ R, DifferentiableAt ℝ f w) → (∀ w ∈ R, f w = 0) →
    ∀ w ∈ R, (L' μIdx).apply f w = 0 ∧ (L' μIdx).applyBar f w = 0 at htan
  change ∀ w : Word n, Word.HasPropertyJNat p μ (μ - 1) Λ.recip w →
    ∀ z ∈ R, evalListD (cplx ρ₁) (Word.realize L' w) z = 0 at hvan_word
  rcases hstep3 with ⟨w₁, w₂, hw₁_raw, hw₂_ord, hw₂_len, hw₂_rng_raw, hsum_lt_raw, hne_w_raw⟩
  have hw₁ : ∀ x ∈ w₁, x.1 = μIdx := hw₁_raw
  have hw₂_rng : ∀ x ∈ w₂, p + 1 ≤ x.1.val ∧ x.1.val < μIdx.val := hw₂_rng_raw
  have hsum_lt : (w₁ ++ w₂).lowerWeightSum p μIdx Λ.toRealTuple < 1 := hsum_lt_raw
  have hne_w : evalListD (cplx ρ₁) (Word.realize L' (w₁ ++ w₂)) 0 ≠ 0 := hne_w_raw
  have hμ_ge3 : p + 3 ≤ μ := by
    cases hw₂ : w₂ with
    | nil => simp [hw₂] at hw₂_len
    | cons x rest =>
      have hx := hw₂_rng x (hw₂ ▸ _root_.List.mem_cons_self)
      omega
  let μSub : Fin n := ⟨μ - 2, by omega⟩
  have hμSub_val : μSub.val = μ - 2 := rfl
  have hw₂_propJ : Word.HasPropertyJNat p μ (μ - 1) Λ.recip w₂ := by
    have hsub : μ - 1 = μSub.val + 1 := by omega
    rw [hsub, Word.hasPropertyJNat_succ_val_iff]
    refine ⟨by omega, by omega, hw₂_len, hw₂_ord,
      fun x hx => ⟨(hw₂_rng x hx).1, by have := (hw₂_rng x hx).2; omega⟩, ?_⟩
    have hprop_eq : propJWeightSum p μ Λ.recip μSub w₂ =
        (w₁ ++ w₂).lowerWeightSum p μIdx Λ.toRealTuple := by
      unfold propJWeightSum fieldZeroFinset Word.lowerWeightSum
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : p + 1 ≤ j.val ∧ j.val < μ - 1
      · have hj_lo : p + 1 ≤ j.val ∧ j.val < μIdx.val := ⟨hj.1, by omega⟩
        have hj_le : j ≤ μSub := Fin.le_def.mpr (by omega)
        have hrec_le : Λ.recip μSub ≤ Λ.recip j := Λ.antitone_recip hj_le
        have hw₁_cnt : w₁.countIdx j = 0 :=
          Word.countIdx_eq_zero_of_forall_ne fun x hx hxj => by
            have h1 : x.1 = μIdx := hw₁ x hx
            rw [h1] at hxj
            rw [hxj] at hj_lo
            exact Nat.lt_irrefl _ hj_lo.2
        have hcnt_eq : (w₁ ++ w₂).countIdx j = w₂.countIdx j := by
          simp only [Word.countIdx, _root_.List.filter_append, _root_.List.length_append]
          change w₁.countIdx j + w₂.countIdx j = w₂.countIdx j
          rw [hw₁_cnt, zero_add]
        simp only [hj, and_self, ↓reduceIte, hj_lo, max_eq_left hrec_le, hcnt_eq,
          Weight.toRealTuple, div_inv_eq_mul]
      · have hj_not2 : ¬ (p + 1 ≤ j.val ∧ j.val < μIdx.val) := by omega
        simp only [hj, hj_not2, ↓reduceIte]
    rw [hprop_eq]
    exact hsum_lt
  have hw₂_van : ∀ w ∈ R, evalListD (cplx ρ₁) (Word.realize L' w₂) w = 0 :=
    hvan_word w₂ hw₂_propJ
  obtain ⟨⟨_, hρ_homog, hL'_homog, _⟩, _⟩ := Bprime B Λ hT L_n hLn hm
  have hρ₁_cplx_sm : ContDiffOn ℝ ∞ (cplx ρ₁) Set.univ := by
    rcases hρ_homog ⟨0, B.hn⟩ (Or.inl rfl) with ⟨P, _, hP⟩
    change cplx ρ₁ = Poly.toFn P at hP
    rw [hP, contDiffOn_univ]
    exact IsCodimOneField.contDiff_polyToFn P
  have hw₂_sm : ContDiffOn ℝ ∞ (evalListD (cplx ρ₁) (Word.realize L' w₂)) Set.univ := by
    refine evalListD_contDiffOn_univ hρ₁_cplx_sm _ fun Z hZ => ?_
    rcases _root_.List.mem_map.mp hZ with ⟨x, hx, rfl⟩
    have hx1 : 1 ≤ x.1.val := by
      have := (hw₂_rng x hx).1
      omega
    cases hx2 : x.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ofHol_smoothOn_of_HclassVF10 (hL'_homog x.1 hx1)
    · simp only [↓reduceIte]
      exact ofBar_smoothOn_of_HclassVF10 (hL'_homog x.1 hx1)
  have hLμ_sm : ContDiffOn ℝ ∞ (L' μIdx) Set.univ :=
    contDiffOn_of_HclassVF10 (hL'_homog μIdx (by omega))
  have hPs_mem : ∀ P ∈ Word.realize L' w₁,
      P = CVField.ofHol (L' μIdx) ∨ P = CVField.ofBar (L' μIdx) := by
    intro P hP
    rcases _root_.List.mem_map.mp hP with ⟨x, hx, rfl⟩
    have hx_eq : x.1 = μIdx := hw₁ x hx
    cases hx2 : x.2
    · left; simp [hx_eq]
    · right; simp [hx_eq]
  have happ_van := (applyList_mem_vanish_on_R hLμ_sm htan (Word.realize L' w₁)
    hPs_mem hw₂_sm hw₂_van).2 0 (zero_mem_axisR Λ.recip L_n)
  have hreal_app : Word.realize L' (w₁ ++ w₂) = Word.realize L' w₁ ++ Word.realize L' w₂ := by
    unfold Word.realize
    exact _root_.List.map_append
  have hw₂_real_len : 2 ≤ (Word.realize L' w₂).length := by
    simpa [Word.length_realize] using hw₂_len
  rw [hreal_app, evalListD_append_applyList (cplx ρ₁) (Word.realize L' w₁) (Word.realize L' w₂)
    hw₂_real_len] at hne_w
  exact hne_w happ_van

end Helpers

/-- [c84:aux:W3-nu] Lower bound `μ ≥ p + 3` and existence of the least integer `ν` (`p + 1 ≤ ν ≤ μ - 2`) for which some list `ℒ` with property `(ν + 1)` has `ℒ ∂ρ_1 ≢ 0` on `R`. -/
theorem existsNu {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let R := axisR Λ.recip L_n
    let μ := defMu p L' j₁
    let ν := defNu p μ Λ.recip L' ρ₁ R
    p + 3 ≤ μ ∧
    μ ≤ n ∧
    p + 1 ≤ ν ∧
    ν ≤ μ - 2 ∧
    ExistsNonzeroPropJOn p μ ν Λ.recip L' ρ₁ R ∧
    (∀ ν' : ℕ, p + 1 ≤ ν' → ν' < ν → ¬ ExistsNonzeroPropJOn p μ ν' Λ.recip L' ρ₁ R) := by
  intro j₁ L' ρ₁ R μ ν
  have hμ_le_n : μ ≤ n := defMu_le_n p L' j₁
  have h_ex : p + 3 ≤ μ ∧ ExistsNonzeroPropJOn p μ (μ - 2) Λ.recip L' ρ₁ R := by
    by_contra h_abs
    -- Step 1: Under `h_abs`, every property-`(μ - 1)` list vanishes on `R`, hence `ρ_k|_R ≡ 0` for `p + 2 ≤ k ≤ μ - 1`.
    have step1 := existsNu_step1 B Λ hT L_n hLn hm h_abs
    -- Step 2: By `LmuTangent`, `p + 2 ≤ μ < n` and `L'_μ, L̄'_μ` are tangent to `R` along `R`.
    have step2 := existsNu_step2 B Λ hT L_n hLn hm step1.2
    -- Step 3: `B'` supplies a `μ`-admissible ordered list nonzero at `0`; removing its initial `μ`-block leaves length `≥ 2`.
    rcases step2 with ⟨hμ, hd_ne, hL_eq, htan⟩
    have step3 := existsNu_step3 B Λ hT L_n hLn hm hμ hd_ne hL_eq htan
    -- Step 4: `w₂` has property `(μ - 1)` (forcing `μ ≥ p + 3`), so `w₂` vanishes on `R` and tangent letters yield `0` at `0`.
    exact existsNu_step4 B Λ hT L_n hLn hm hμ htan step1.1 step3
  -- Step 5: Well-ordering via `defNu_spec` and `le_defNu`.
  have hν_ex : ∃ ν' : ℕ, p + 1 ≤ ν' ∧ ν' + 2 ≤ μ ∧ ExistsNonzeroPropJOn p μ ν' Λ.recip L' ρ₁ R :=
    ⟨μ - 2, by omega, by omega, h_ex.2⟩
  obtain ⟨hν_hi, hν_prop, hν_min⟩ := defNu_spec hν_ex
  exact ⟨h_ex.1, hμ_le_n, le_defNu p μ Λ.recip L' ρ₁ R, by omega, hν_prop,
    fun ν' hlo hlt => hν_min ν' hlt hlo⟩

end Catlin.C84.W3
