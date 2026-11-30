import Catlin.C83.W9c.AmpConstants
import Catlin.C83.W9c.Amplification
import Catlin.C83.W9c.FourierBasic
import Catlin.C83.W9c.Ptestforms
import Catlin.Standard.Calculus.SchwarzMixed

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal BigOperators

namespace Catlin.C83.W9

section RecoveryHelpers

/-- Finite set of tangential multi-indices `γ : Fin d → ℕ` of total order `≤ k`. -/
private def tanMidxBall (d k : ℕ) : Finset (Fin d → ℕ) :=
  ((Finset.univ : Finset (Fin d → Fin (k + 1))).image (fun α i => (α i).val)).filter
    (fun γ => tanMultiOrder γ ≤ k)

private lemma mem_tanMidxBall {d k : ℕ} {γ : Fin d → ℕ} :
    γ ∈ tanMidxBall d k ↔ tanMultiOrder γ ≤ k := by
  unfold tanMidxBall
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨Finset.mem_image.mpr ⟨fun i => ⟨γ i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩, h⟩
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
    · ext i
      rfl

private lemma tanMidxBall_mono {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    tanMidxBall d k₁ ⊆ tanMidxBall d k₂ := by
  intro γ hγ
  rw [mem_tanMidxBall] at hγ ⊢
  exact hγ.trans h

private def subMidx {d : ℕ} (γ : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (γ i + 1))

private lemma mem_subMidx {d : ℕ} {γ δ : Fin d → ℕ} :
    δ ∈ subMidx γ ↔ ∀ i, δ i ≤ γ i := by
  unfold subMidx
  simp [Fintype.mem_piFinset]

private lemma tanMultiOrder_subMidx_le {d : ℕ} {γ δ : Fin d → ℕ} (h : δ ∈ subMidx γ) :
    tanMultiOrder δ ≤ tanMultiOrder γ :=
  Finset.sum_le_sum fun i _ => (mem_subMidx.mp h i)

private lemma tanMultiOrder_add_single_one {d : ℕ} (δ : Fin d → ℕ) (i : Fin d) :
    tanMultiOrder (δ + Pi.single i 1) = tanMultiOrder δ + 1 := by
  simp [tanMultiOrder, Finset.sum_add_distrib]

private lemma rec_chartMultiOrder_eq {n : ℕ} (hn : 1 ≤ n) (γ : Fin (2 * n) → ℕ) :
    chartMultiOrder γ =
      γ ⟨2 * n - 1, by omega⟩ + tanMultiOrder (fun i : Fin (2 * n - 1) => γ ⟨i.val, by omega⟩) := by
  have h2n : 2 * n = (2 * n - 1) + 1 := by omega
  let e : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := (Fin.castOrderIso h2n.symm).toEquiv
  have hsum : chartMultiOrder γ = ∑ μ : Fin ((2 * n - 1) + 1), γ (e μ) := by
    unfold chartMultiOrder
    exact (Equiv.sum_comp e γ).symm
  rw [hsum, Fin.sum_univ_castSucc, add_comm]
  congr 1

private lemma rec_partialTangential_contDiffOn {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (i : Fin d) :
    ContDiffOn ℝ ∞ (C87.partialTangential i f) U :=
  (hf.fderiv_of_isOpen hU (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffOn_const

private lemma rec_iterate_partialTangential_contDiffOn {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (i : Fin d) (k : ℕ)
    {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ ((C87.partialTangential i)^[k] f) U := by
  induction k generalizing f with
  | zero => exact hf
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact rec_partialTangential_contDiffOn hU (ih hf) i

private lemma rec_foldr_contDiffOn {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (α : Fin d → ℕ) :
    ∀ (l : List (Fin d)) {f : C87.TangentialSpace d × ℝ → ℂ},
      ContDiffOn ℝ ∞ f U →
      ContDiffOn ℝ ∞ (l.foldr (fun i acc => (C87.partialTangential i)^[α i] acc) f) U
  | [], _, hf => hf
  | i :: tl, _, hf => rec_iterate_partialTangential_contDiffOn hU i (α i)
      (rec_foldr_contDiffOn hU α tl hf)

private lemma rec_partialTangentialMidx_contDiffOn {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (β : Fin d → ℕ)
    {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (partialTangentialMidx β f) U :=
  rec_foldr_contDiffOn hU β (List.finRange d) hf

private lemma rec_partialNormal_contDiffOn {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U)
    {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (C87.partialNormal f) U :=
  (hf.fderiv_of_isOpen hU (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffOn_const

private lemma rec_foldr_fderivDir_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (k : ℕ) (f : E → ℂ) :
    (Catlin.Standard.Calculus.SchwarzMixed.fderivDir v)^[k] f =
      Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq (List.replicate k v) f := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', List.replicate_succ,
        Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq, List.foldr_cons, ih]
      rfl

private lemma rec_applySeq_append_fderivDirSeq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₁ L₂ : List E) (f : E → ℂ) :
    Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq (L₁ ++ L₂) f =
      Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq L₁
        (Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq L₂ f) :=
  (Catlin.Standard.Calculus.SchwarzMixed.fderivDirCommOps E ℂ).applySeq_append L₁ L₂ f

private lemma rec_foldr_fderivDir_eq_seq {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List ι) (dir : ι → E) (α : ι → ℕ) (f : E → ℂ) :
    l.foldr (fun i acc => (Catlin.Standard.Calculus.SchwarzMixed.fderivDir (dir i))^[α i] acc) f =
      Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq
        (l.flatMap fun i => List.replicate (α i) (dir i)) f := by
  induction l with
  | nil => rfl
  | cons i tl ih =>
      rw [List.foldr_cons, List.flatMap_cons, ih, rec_foldr_fderivDir_iterate]
      exact (rec_applySeq_append_fderivDirSeq (List.replicate (α i) (dir i))
        (tl.flatMap fun j => List.replicate (α j) (dir j)) f).symm

private noncomputable def rec_tanDirList {d : ℕ} (β : Fin d → ℕ) :
    List (C87.TangentialSpace d × ℝ) :=
  (List.finRange d).flatMap fun i => List.replicate (β i) (C87.tangentialUnit i)

private lemma rec_partialTangentialMidx_eq_seq {d : ℕ} (β : Fin d → ℕ)
    (f : C87.TangentialSpace d × ℝ → ℂ) :
    partialTangentialMidx β f =
      Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq (rec_tanDirList β) f := by
  unfold partialTangentialMidx rec_tanDirList
  exact rec_foldr_fderivDir_eq_seq (List.finRange d) C87.tangentialUnit β f

private lemma rec_partialTangentialMidx_congrOn {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (β : Fin d → ℕ)
    {f g : C87.TangentialSpace d × ℝ → ℂ} (heq : Set.EqOn f g U) :
    Set.EqOn (partialTangentialMidx β f) (partialTangentialMidx β g) U := by
  intro y hy
  rw [rec_partialTangentialMidx_eq_seq, rec_partialTangentialMidx_eq_seq]
  have hev : f =ᶠ[nhds y] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) heq
  exact ((Catlin.Standard.Calculus.SchwarzMixed.fderivDirCommOps
    (C87.TangentialSpace d × ℝ) ℂ).applySeq_eventuallyEq (rec_tanDirList β) hev).eq_of_nhds

private lemma rec_partialNormal_comm_partialTangentialMidx_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (β : Fin d → ℕ)
    {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    C87.partialNormal (partialTangentialMidx β f) y =
      partialTangentialMidx β (C87.partialNormal f) y := by
  rw [rec_partialTangentialMidx_eq_seq, rec_partialTangentialMidx_eq_seq]
  have h1 : C87.partialNormal (Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq
      (rec_tanDirList β) f) y =
      Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq
        (((0, 1) : C87.TangentialSpace d × ℝ) :: rec_tanDirList β) f y := rfl
  have h2 : Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq (rec_tanDirList β)
      (C87.partialNormal f) y =
      Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq
        (rec_tanDirList β ++ [((0, 1) : C87.TangentialSpace d × ℝ)]) f y := by
    rw [rec_applySeq_append_fderivDirSeq]
    rfl
  rw [h1, h2]
  exact Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq_perm_on
    (List.perm_append_singleton _ _).symm hU hf (WithTop.coe_le_coe.mpr le_top) hy

private lemma rec_replicate_succ_perm {α : Type*} (k : ℕ) (x : α) :
    (List.replicate (k + 1) x).Perm (List.replicate k x ++ [x]) := by
  rw [List.replicate_succ]
  exact (List.perm_append_singleton x (List.replicate k x)).symm

private lemma rec_flatMap_add_single_perm {d : ℕ} (i : Fin d) (δ : Fin d → ℕ) :
    ∀ (l : List (Fin d)), l.Nodup → i ∈ l →
      (l.flatMap fun j => List.replicate ((δ + (Pi.single i 1 : Fin d → ℕ)) j) (C87.tangentialUnit j)).Perm
        ((l.flatMap fun j => List.replicate (δ j) (C87.tangentialUnit j)) ++
          [C87.tangentialUnit i])
  | [], _, hmem => nomatch hmem
  | a :: tl, hnd, hmem => by
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with h_eq | htl
      · have ha_not : i ∉ tl := h_eq ▸ hnd.1
        have htl_eq : tl.flatMap (fun j =>
              List.replicate ((δ + (Pi.single i 1 : Fin d → ℕ)) j) (C87.tangentialUnit j)) =
            tl.flatMap (fun j => List.replicate (δ j) (C87.tangentialUnit j)) := by
          refine List.flatMap_congr fun j hj => ?_
          have hne : j ≠ i := fun h => ha_not (h ▸ hj)
          simp [Pi.single_eq_of_ne hne]
        have ha_val : (δ + (Pi.single i 1 : Fin d → ℕ)) i = δ i + 1 := by simp
        rw [List.flatMap_cons, List.flatMap_cons, htl_eq, ← h_eq, ha_val]
        have hp1 : (List.replicate (δ i + 1) (C87.tangentialUnit i) ++
              tl.flatMap (fun j => List.replicate (δ j) (C87.tangentialUnit j))).Perm
            ((List.replicate (δ i) (C87.tangentialUnit i) ++ [C87.tangentialUnit i]) ++
              tl.flatMap (fun j => List.replicate (δ j) (C87.tangentialUnit j))) :=
          List.Perm.append_right _ (rec_replicate_succ_perm (δ i) (C87.tangentialUnit i))
        refine hp1.trans ?_
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      · have hne : a ≠ i := fun h => hnd.1 (h ▸ htl)
        have ha_eq : (δ + (Pi.single i 1 : Fin d → ℕ)) a = δ a := by simp [Pi.single_eq_of_ne hne]
        simp only [List.flatMap_cons, ha_eq, List.append_assoc]
        exact List.Perm.append_left _ (rec_flatMap_add_single_perm i δ tl hnd.2 htl)

private lemma rec_partialTangentialMidx_partialTangential_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (δ : Fin d → ℕ) (i : Fin d)
    {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    partialTangentialMidx δ (C87.partialTangential i f) y =
      partialTangentialMidx (δ + Pi.single i 1) f y := by
  rw [rec_partialTangentialMidx_eq_seq, rec_partialTangentialMidx_eq_seq]
  have h1 : Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq (rec_tanDirList δ)
      (C87.partialTangential i f) y =
      Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq
        (rec_tanDirList δ ++ [C87.tangentialUnit i]) f y := by
    rw [rec_applySeq_append_fderivDirSeq]
    rfl
  rw [h1]
  have hp := (rec_flatMap_add_single_perm i δ (List.finRange d)
    (List.nodup_finRange d) (List.mem_finRange i)).symm
  exact Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq_perm_on hp hU hf
    (WithTop.coe_le_coe.mpr le_top) hy

private lemma rec_finRange_eq_map_append_last (k : ℕ) :
    List.finRange (k + 1) =
      (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.length_finRange] at h1
    by_cases hlt : idx < k
    · have hget1 : (List.finRange (k + 1))[idx] = ⟨idx, h1⟩ := by simp
      have hget2 : ((List.finRange k).map Fin.castSucc ++ [Fin.last k])[idx] =
          Fin.castSucc ⟨idx, hlt⟩ := by
        rw [List.getElem_append_left (by simp [hlt])]
        simp
      rw [hget1, hget2]
      rfl
    · have heq : idx = k := by omega
      have hget1 : (List.finRange (k + 1))[idx] = Fin.last k := by
        subst heq; simp [Fin.last]
      have hget2 : ((List.finRange k).map Fin.castSucc ++ [Fin.last k])[idx] = Fin.last k := by
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hget1, hget2]

private lemma rec_partialChartMidx_eq_normal_tan_on {n : ℕ} (hn : 1 ≤ n)
    {U : Set (C87.ChartSpace n)} (hU : IsOpen U) (γ : Fin (2 * n) → ℕ)
    {f : C87.ChartSpace n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {y : C87.ChartSpace n} (hy : y ∈ U) :
    partialChartMidx γ f y =
      (C87.partialNormal)^[γ ⟨2 * n - 1, by omega⟩]
        (partialTangentialMidx (fun i : Fin (2 * n - 1) => γ ⟨i.val, by omega⟩) f) y := by
  let l : ℕ := γ ⟨2 * n - 1, by omega⟩
  let β : Fin (2 * n - 1) → ℕ := fun i => γ ⟨i.val, by omega⟩
  have h2n : 2 * n = (2 * n - 1) + 1 := by omega
  have hl_eq : partialChartMidx γ f =
      Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq
        ((List.finRange (2 * n)).flatMap fun μ =>
          List.replicate (γ μ) (C87.chartBasisVec n μ)) f := by
    unfold partialChartMidx
    exact rec_foldr_fderivDir_eq_seq (List.finRange (2 * n)) (C87.chartBasisVec n) γ f
  have hlist_eq :
      ((List.finRange (2 * n)).flatMap fun μ => List.replicate (γ μ) (C87.chartBasisVec n μ)) =
        rec_tanDirList β ++ List.replicate l ((0, 1) : C87.ChartSpace n) := by
    have hfr : List.finRange (2 * n) =
        (List.finRange (2 * n - 1)).map (fun i : Fin (2 * n - 1) => (⟨i.val, by omega⟩ : Fin (2 * n))) ++
          [⟨2 * n - 1, by omega⟩] := by
      have hrec := rec_finRange_eq_map_append_last (2 * n - 1)
      have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂),
          List.finRange k₁ = (List.finRange k₂).map (Fin.cast hk.symm) := by
        rintro k₁ k₂ rfl
        simp
      have hfr1 := (hcast (2 * n) ((2 * n - 1) + 1) h2n).trans
        (congrArg (List.map (Fin.cast h2n.symm)) hrec)
      rw [hfr1, List.map_append, List.map_map]
      congr 1
    rw [hfr, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    congr 1
    · unfold rec_tanDirList
      refine List.flatMap_congr fun i _ => ?_
      have hi_lt : (⟨i.val, by omega⟩ : Fin (2 * n)).val < 2 * n - 1 := i.isLt
      have hbasis : C87.chartBasisVec n ⟨i.val, by omega⟩ = C87.tangentialUnit i := by
        simp [C87.chartBasisVec, hi_lt, C87.tangentialUnit]
      rw [hbasis]
    · have hbasis : C87.chartBasisVec n ⟨2 * n - 1, by omega⟩ = ((0, 1) : C87.ChartSpace n) := by
        simp [C87.chartBasisVec]
      rw [hbasis]
  have hr_eq : (C87.partialNormal)^[l] (partialTangentialMidx β f) =
      Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq
        (List.replicate l ((0, 1) : C87.ChartSpace n) ++ rec_tanDirList β) f := by
    rw [rec_partialTangentialMidx_eq_seq]
    change (Catlin.Standard.Calculus.SchwarzMixed.fderivDir ((0, 1) : C87.ChartSpace n))^[l] _ = _
    rw [rec_foldr_fderivDir_iterate, rec_applySeq_append_fderivDirSeq]
  rw [hl_eq, hlist_eq, hr_eq]
  exact Catlin.Standard.Calculus.SchwarzMixed.fderivDirSeq_perm_on
    List.perm_append_comm hU hf (WithTop.coe_le_coe.mpr le_top) hy

private lemma rec_partialTangential_add_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (i : Fin d)
    {f g : C87.TangentialSpace d × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    C87.partialTangential i (fun w => f w + g w) y =
      C87.partialTangential i f y + C87.partialTangential i g y := by
  have hdf : DifferentiableAt ℝ f y := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hdg : DifferentiableAt ℝ g y := (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  change fderiv ℝ (f + g) y (C87.tangentialUnit i) = _
  rw [(hdf.hasFDerivAt.add hdg.hasFDerivAt).fderiv]
  rfl

private lemma rec_partialTangential_const_mul_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (i : Fin d)
    (c : ℂ) {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    C87.partialTangential i (fun w => c * f w) y =
      c * C87.partialTangential i f y := by
  have hdf : DifferentiableAt ℝ f y := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  change fderiv ℝ (fun w => c * f w) y (C87.tangentialUnit i) = _
  rw [(hdf.hasFDerivAt.const_mul c).fderiv]
  simp [C87.partialTangential]

private lemma rec_partialTangential_mul_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (i : Fin d)
    {f g : C87.TangentialSpace d × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    C87.partialTangential i (fun w => f w * g w) y =
      C87.partialTangential i f y * g y + f y * C87.partialTangential i g y := by
  have hdf : DifferentiableAt ℝ f y := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hdg : DifferentiableAt ℝ g y := (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  change fderiv ℝ (f * g) y (C87.tangentialUnit i) = _
  rw [(hdf.hasFDerivAt.mul hdg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, C87.partialTangential]
  ring

private lemma rec_iterate_partialTangential_add_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (i : Fin d) (k : ℕ)
    {f g : C87.TangentialSpace d × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    (C87.partialTangential i)^[k] (fun w => f w + g w) y =
      (C87.partialTangential i)^[k] f y + (C87.partialTangential i)^[k] g y := by
  induction k generalizing y with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev : (C87.partialTangential i)^[m] (fun w => f w + g w) =ᶠ[nhds y]
          fun w => (C87.partialTangential i)^[m] f w + (C87.partialTangential i)^[m] g w := by
        filter_upwards [hU.mem_nhds hy] with w hw
        exact ih hw
      change fderiv ℝ ((C87.partialTangential i)^[m] (fun w => f w + g w)) y (C87.tangentialUnit i) = _
      rw [hev.fderiv_eq]
      exact rec_partialTangential_add_on hU i
        (rec_iterate_partialTangential_contDiffOn hU i m hf)
        (rec_iterate_partialTangential_contDiffOn hU i m hg) hy

private lemma rec_iterate_partialTangential_const_mul_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (i : Fin d) (k : ℕ)
    (c : ℂ) {f : C87.TangentialSpace d × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    (C87.partialTangential i)^[k] (fun w => c * f w) y =
      c * (C87.partialTangential i)^[k] f y := by
  induction k generalizing y with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev : (C87.partialTangential i)^[m] (fun w => c * f w) =ᶠ[nhds y]
          fun w => c * (C87.partialTangential i)^[m] f w := by
        filter_upwards [hU.mem_nhds hy] with w hw
        exact ih hw
      change fderiv ℝ ((C87.partialTangential i)^[m] (fun w => c * f w)) y (C87.tangentialUnit i) = _
      rw [hev.fderiv_eq]
      exact rec_partialTangential_const_mul_on hU i c
        (rec_iterate_partialTangential_contDiffOn hU i m hf) hy

private lemma rec_iterate_partialTangential_zero {d : ℕ} (i : Fin d) (k : ℕ) :
    (C87.partialTangential i)^[k] (0 : C87.TangentialSpace d × ℝ → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y
      change fderiv ℝ (fun _ : C87.TangentialSpace d × ℝ => (0 : ℂ)) y (C87.tangentialUnit i) = 0
      simp

private lemma rec_iterate_partialTangential_sum_on {d : ℕ} {ι : Type*}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (i : Fin d) (k : ℕ)
    (s : Finset ι) {Ffn : ι → C87.TangentialSpace d × ℝ → ℂ}
    (hF : ∀ x ∈ s, ContDiffOn ℝ ∞ (Ffn x) U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    (C87.partialTangential i)^[k] (fun w => ∑ x ∈ s, Ffn x w) y =
      ∑ x ∈ s, (C87.partialTangential i)^[k] (Ffn x) y := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (fun _ : C87.TangentialSpace d × ℝ => (0 : ℂ)) = 0 := rfl
      rw [h0, rec_iterate_partialTangential_zero]
      rfl
  | @insert a s ha ih =>
      have hsum_eq : (fun w => ∑ x ∈ insert a s, Ffn x w) =
          fun w => Ffn a w + ∑ x ∈ s, Ffn x w := by
        funext w
        exact Finset.sum_insert ha
      have hFa := hF a (Finset.mem_insert_self a s)
      have hFs : ContDiffOn ℝ ∞ (fun w => ∑ x ∈ s, Ffn x w) U :=
        ContDiffOn.sum fun x hx => hF x (Finset.mem_insert_of_mem hx)
      rw [hsum_eq, rec_iterate_partialTangential_add_on hU i k hFa hFs hy,
        ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)) hy, Finset.sum_insert ha]

private lemma rec_iterate_partialTangential_mul_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (i : Fin d) (k : ℕ)
    {f g : C87.TangentialSpace d × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    (C87.partialTangential i)^[k] (fun w => f w * g w) y =
      ∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : ℂ) *
          (C87.partialTangential i)^[k - r] f y *
          (C87.partialTangential i)^[r] g y := by
  induction k generalizing y with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hev : (C87.partialTangential i)^[m] (fun w => f w * g w) =ᶠ[nhds y]
          fun w => ∑ r ∈ Finset.range (m + 1),
            (Nat.choose m r : ℂ) *
              (C87.partialTangential i)^[m - r] f w *
              (C87.partialTangential i)^[r] g w := by
        filter_upwards [hU.mem_nhds hy] with w hw
        exact ih hw
      change fderiv ℝ ((C87.partialTangential i)^[m] (fun w => f w * g w)) y
          (C87.tangentialUnit i) = _
      rw [hev.fderiv_eq]
      have hterm_cd : ∀ r ∈ Finset.range (m + 1),
          ContDiffOn ℝ ∞ (fun w => (Nat.choose m r : ℂ) *
            (C87.partialTangential i)^[m - r] f w * (C87.partialTangential i)^[r] g w) U := by
        intro r _
        exact (contDiffOn_const.mul (rec_iterate_partialTangential_contDiffOn hU i (m - r) hf)).mul
          (rec_iterate_partialTangential_contDiffOn hU i r hg)
      have hsum_deriv := rec_iterate_partialTangential_sum_on hU i 1 (Finset.range (m + 1)) hterm_cd hy
      simp only [Function.iterate_one] at hsum_deriv
      change C87.partialTangential i (fun w => ∑ r ∈ Finset.range (m + 1),
        (Nat.choose m r : ℂ) * (C87.partialTangential i)^[m - r] f w *
          (C87.partialTangential i)^[r] g w) y = _
      rw [hsum_deriv]
      have hterm_deriv : ∀ r ∈ Finset.range (m + 1),
          C87.partialTangential i (fun w => (Nat.choose m r : ℂ) *
            ((C87.partialTangential i)^[m - r] f w * (C87.partialTangential i)^[r] g w)) y =
            (Nat.choose m r : ℂ) *
              ((C87.partialTangential i)^[m + 1 - r] f y * (C87.partialTangential i)^[r] g y) +
            (Nat.choose m r : ℂ) *
              ((C87.partialTangential i)^[m - r] f y * (C87.partialTangential i)^[r + 1] g y) := by
        intro r hr
        have hmr : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hf_r := rec_iterate_partialTangential_contDiffOn hU i (m - r) hf
        have hg_r := rec_iterate_partialTangential_contDiffOn hU i r hg
        rw [rec_partialTangential_const_mul_on hU i _ (hf_r.mul hg_r) hy,
          rec_partialTangential_mul_on hU i hf_r hg_r hy]
        have hsucc1 : C87.partialTangential i ((C87.partialTangential i)^[m - r] f) y =
            (C87.partialTangential i)^[m + 1 - r] f y := by
          rw [show m + 1 - r = (m - r) + 1 by omega, Function.iterate_succ_apply']
        have hsucc2 : C87.partialTangential i ((C87.partialTangential i)^[r] g) y =
            (C87.partialTangential i)^[r + 1] g y := by
          rw [Function.iterate_succ_apply']
        rw [hsucc1, hsucc2]
        ring
      have hsum_split :
          (∑ r ∈ Finset.range (m + 1),
            C87.partialTangential i (fun w => (Nat.choose m r : ℂ) *
              (C87.partialTangential i)^[m - r] f w * (C87.partialTangential i)^[r] g w) y) =
            (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℂ) *
              ((C87.partialTangential i)^[m + 1 - r] f y * (C87.partialTangential i)^[r] g y)) +
            (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℂ) *
              ((C87.partialTangential i)^[m - r] f y * (C87.partialTangential i)^[r + 1] g y)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have := hterm_deriv r hr
        simpa only [mul_assoc] using this
      rw [hsum_split, Finset.sum_range_succ', Finset.sum_range_succ,
        Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
        Function.iterate_zero_apply, Function.iterate_zero_apply]
      have hcomb :
          (∑ r ∈ Finset.range m, (Nat.choose m (r + 1) : ℂ) *
            ((C87.partialTangential i)^[m + 1 - (r + 1)] f y * (C87.partialTangential i)^[r + 1] g y)) +
          (∑ r ∈ Finset.range m, (Nat.choose m r : ℂ) *
            ((C87.partialTangential i)^[m - r] f y * (C87.partialTangential i)^[r + 1] g y)) =
          ∑ r ∈ Finset.range m, (Nat.choose (m + 1) (r + 1) : ℂ) *
            ((C87.partialTangential i)^[m + 1 - (r + 1)] f y * (C87.partialTangential i)^[r + 1] g y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hch : (Nat.choose (m + 1) (r + 1) : ℂ) =
            (Nat.choose m r : ℂ) + (Nat.choose m (r + 1) : ℂ) := by
          exact_mod_cast Nat.choose_succ_succ m r
        have hsub_eq : m + 1 - (r + 1) = m - r := by omega
        rw [hch, hsub_eq]
        ring
      have hrhs_exp :
          ∑ r ∈ Finset.range (m + 2),
            (Nat.choose (m + 1) r : ℂ) *
              (C87.partialTangential i)^[m + 1 - r] f y *
              (C87.partialTangential i)^[r] g y =
            ((Nat.choose (m + 1) 0 : ℂ) *
              (C87.partialTangential i)^[m + 1] f y * g y) +
            (∑ r ∈ Finset.range m, (Nat.choose (m + 1) (r + 1) : ℂ) *
              ((C87.partialTangential i)^[m + 1 - (r + 1)] f y *
                (C87.partialTangential i)^[r + 1] g y)) +
            ((Nat.choose (m + 1) (m + 1) : ℂ) *
              f y * (C87.partialTangential i)^[m + 1] g y) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.sub_self, Function.iterate_zero_apply, mul_assoc]
        ring
      rw [hrhs_exp, Nat.choose_zero_right, Nat.choose_self]
      calc (∑ r ∈ Finset.range m, (Nat.choose m (r + 1) : ℂ) *
              ((C87.partialTangential i)^[m + 1 - (r + 1)] f y * (C87.partialTangential i)^[r + 1] g y)) +
            ((1 : ℕ) * ((C87.partialTangential i)^[m + 1] f y * g y)) +
            ((∑ r ∈ Finset.range m, (Nat.choose m r : ℂ) *
              ((C87.partialTangential i)^[m - r] f y * (C87.partialTangential i)^[r + 1] g y)) +
              (1 : ℕ) * (f y * (C87.partialTangential i)^[m + 1] g y))
          = (1 : ℕ) * ((C87.partialTangential i)^[m + 1] f y * g y) +
              ((∑ r ∈ Finset.range m, (Nat.choose m (r + 1) : ℂ) *
                ((C87.partialTangential i)^[m + 1 - (r + 1)] f y * (C87.partialTangential i)^[r + 1] g y)) +
                (∑ r ∈ Finset.range m, (Nat.choose m r : ℂ) *
                  ((C87.partialTangential i)^[m - r] f y * (C87.partialTangential i)^[r + 1] g y))) +
              (1 : ℕ) * (f y * (C87.partialTangential i)^[m + 1] g y) := by ring
        _ = _ := by rw [hcomb]; simp

private lemma rec_foldr_add_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (β : Fin d → ℕ) :
    ∀ (l : List (Fin d)) {f g : C87.TangentialSpace d × ℝ → ℂ},
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      ∀ {y : C87.TangentialSpace d × ℝ}, y ∈ U →
        l.foldr (fun i acc => (C87.partialTangential i)^[β i] acc) (fun w => f w + g w) y =
          l.foldr (fun i acc => (C87.partialTangential i)^[β i] acc) f y +
          l.foldr (fun i acc => (C87.partialTangential i)^[β i] acc) g y
  | [], _, _, _, _, _, _ => rfl
  | i :: tl, f, g, hf, hg, y, hy => by
      have hcd_f := rec_foldr_contDiffOn hU β tl hf
      have hcd_g := rec_foldr_contDiffOn hU β tl hg
      have hev : tl.foldr (fun j acc => (C87.partialTangential j)^[β j] acc) (fun w => f w + g w) =ᶠ[nhds y]
          fun w => tl.foldr (fun j acc => (C87.partialTangential j)^[β j] acc) f w +
            tl.foldr (fun j acc => (C87.partialTangential j)^[β j] acc) g w := by
        filter_upwards [hU.mem_nhds hy] with w hw
        exact rec_foldr_add_on hU β tl hf hg hw
      simp only [List.foldr_cons]
      have hcongr : (C87.partialTangential i)^[β i]
            (tl.foldr (fun j acc => (C87.partialTangential j)^[β j] acc) (fun w => f w + g w)) y =
          (C87.partialTangential i)^[β i]
            (fun w => tl.foldr (fun j acc => (C87.partialTangential j)^[β j] acc) f w +
              tl.foldr (fun j acc => (C87.partialTangential j)^[β j] acc) g w) y := by
        change (Catlin.Standard.Calculus.SchwarzMixed.fderivDir (C87.tangentialUnit i))^[β i] _ y =
          (Catlin.Standard.Calculus.SchwarzMixed.fderivDir (C87.tangentialUnit i))^[β i] _ y
        rw [rec_foldr_fderivDir_iterate, rec_foldr_fderivDir_iterate]
        exact ((Catlin.Standard.Calculus.SchwarzMixed.fderivDirCommOps
          (C87.TangentialSpace d × ℝ) ℂ).applySeq_eventuallyEq
          (List.replicate (β i) (C87.tangentialUnit i)) hev).eq_of_nhds
      rw [hcongr]
      exact rec_iterate_partialTangential_add_on hU i (β i) hcd_f hcd_g hy

private lemma rec_partialTangentialMidx_add_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (β : Fin d → ℕ)
    {f g : C87.TangentialSpace d × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    partialTangentialMidx β (fun w => f w + g w) y =
      partialTangentialMidx β f y + partialTangentialMidx β g y :=
  rec_foldr_add_on hU β (List.finRange d) hf hg hy

private lemma rec_partialTangentialMidx_sum_on {d : ℕ} {ι : Type*}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (β : Fin d → ℕ)
    (s : Finset ι) {Ffn : ι → C87.TangentialSpace d × ℝ → ℂ}
    (hF : ∀ x ∈ s, ContDiffOn ℝ ∞ (Ffn x) U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    partialTangentialMidx β (fun w => ∑ x ∈ s, Ffn x w) y =
      ∑ x ∈ s, partialTangentialMidx β (Ffn x) y := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (fun _ : C87.TangentialSpace d × ℝ => (0 : ℂ)) = 0 := rfl
      rw [h0, partialTangentialMidx_zero_fn]
      rfl
  | @insert a s ha ih =>
      have hsum_eq : (fun w => ∑ x ∈ insert a s, Ffn x w) =
          fun w => Ffn a w + ∑ x ∈ s, Ffn x w := by
        funext w; exact Finset.sum_insert ha
      have hFa := hF a (Finset.mem_insert_self a s)
      have hFs : ContDiffOn ℝ ∞ (fun w => ∑ x ∈ s, Ffn x w) U :=
        ContDiffOn.sum fun x hx => hF x (Finset.mem_insert_of_mem hx)
      rw [hsum_eq, rec_partialTangentialMidx_add_on hU β hFa hFs hy,
        ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)) hy, Finset.sum_insert ha]

private def lSubMidx {d : ℕ} (l : List (Fin d)) (γ : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i => if i ∈ l then Finset.range (γ i + 1) else {0}

private lemma rec_foldr_congr_of_mem {d : ℕ} (l : List (Fin d)) {α₁ α₂ : Fin d → ℕ}
    (h : ∀ j ∈ l, α₁ j = α₂ j) (f : C87.TangentialSpace d × ℝ → ℂ) :
    l.foldr (fun j acc => (C87.partialTangential j)^[α₁ j] acc) f =
      l.foldr (fun j acc => (C87.partialTangential j)^[α₂ j] acc) f := by
  induction l with
  | nil => rfl
  | cons j tl ih =>
      simp only [List.foldr_cons]
      rw [h j List.mem_cons_self, ih fun r hr => h r (List.mem_cons_of_mem j hr)]

private lemma rec_foldr_mul_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (γ : Fin d → ℕ) :
    ∀ (l : List (Fin d)), l.Nodup →
      ∀ {f g : C87.TangentialSpace d × ℝ → ℂ},
        ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
        ∀ {y : C87.TangentialSpace d × ℝ}, y ∈ U →
          l.foldr (fun i acc => (C87.partialTangential i)^[γ i] acc) (fun w => f w * g w) y =
            ∑ δ ∈ lSubMidx l γ,
              (∏ i ∈ l.toFinset, (Nat.choose (γ i) (δ i) : ℂ)) *
                (l.foldr (fun i acc => (C87.partialTangential i)^[γ i - δ i] acc) f y) *
                (l.foldr (fun i acc => (C87.partialTangential i)^[δ i] acc) g y)
  | [], _, f, g, _, _, y, _ => by
      have hmem : lSubMidx ([] : List (Fin d)) γ = {(0 : Fin d → ℕ)} := by
        ext δ
        simp [lSubMidx, funext_iff]
      simp [hmem]
  | a :: tl, hnd, f, g, hf, hg, y, hy => by
      rw [List.nodup_cons] at hnd
      have hev : tl.foldr (fun i acc => (C87.partialTangential i)^[γ i] acc) (fun w => f w * g w) =ᶠ[nhds y]
          fun w => ∑ δ' ∈ lSubMidx tl γ,
            (∏ i ∈ tl.toFinset, (Nat.choose (γ i) (δ' i) : ℂ)) *
              (tl.foldr (fun i acc => (C87.partialTangential i)^[γ i - δ' i] acc) f w) *
              (tl.foldr (fun i acc => (C87.partialTangential i)^[δ' i] acc) g w) := by
        filter_upwards [hU.mem_nhds hy] with w hw
        exact rec_foldr_mul_on hU γ tl hnd.2 hf hg hw
      have hcongr : (C87.partialTangential a)^[γ a]
            (tl.foldr (fun i acc => (C87.partialTangential i)^[γ i] acc) (fun w => f w * g w)) y =
          (C87.partialTangential a)^[γ a]
            (fun w => ∑ δ' ∈ lSubMidx tl γ,
              (∏ i ∈ tl.toFinset, (Nat.choose (γ i) (δ' i) : ℂ)) *
                ((tl.foldr (fun i acc => (C87.partialTangential i)^[γ i - δ' i] acc) f w) *
                 (tl.foldr (fun i acc => (C87.partialTangential i)^[δ' i] acc) g w))) y := by
        change (Catlin.Standard.Calculus.SchwarzMixed.fderivDir (C87.tangentialUnit a))^[γ a] _ y =
          (Catlin.Standard.Calculus.SchwarzMixed.fderivDir (C87.tangentialUnit a))^[γ a] _ y
        rw [rec_foldr_fderivDir_iterate, rec_foldr_fderivDir_iterate]
        refine ((Catlin.Standard.Calculus.SchwarzMixed.fderivDirCommOps
          (C87.TangentialSpace d × ℝ) ℂ).applySeq_eventuallyEq
          (List.replicate (γ a) (C87.tangentialUnit a)) ?_).eq_of_nhds
        filter_upwards [hev] with w hw
        simpa only [mul_assoc] using hw
      have hcd_f : ∀ (α : Fin d → ℕ),
          ContDiffOn ℝ ∞ (tl.foldr (fun i acc => (C87.partialTangential i)^[α i] acc) f) U :=
        fun α => rec_foldr_contDiffOn hU α tl hf
      have hcd_g : ∀ (α : Fin d → ℕ),
          ContDiffOn ℝ ∞ (tl.foldr (fun i acc => (C87.partialTangential i)^[α i] acc) g) U :=
        fun α => rec_foldr_contDiffOn hU α tl hg
      have hterm_cd : ∀ δ' ∈ lSubMidx tl γ,
          ContDiffOn ℝ ∞ (fun w =>
            (∏ i ∈ tl.toFinset, (Nat.choose (γ i) (δ' i) : ℂ)) *
              ((tl.foldr (fun i acc => (C87.partialTangential i)^[γ i - δ' i] acc) f w) *
               (tl.foldr (fun i acc => (C87.partialTangential i)^[δ' i] acc) g w))) U :=
        fun δ' _ => contDiffOn_const.mul ((hcd_f _).mul (hcd_g _))
      simp only [List.foldr_cons]
      rw [hcongr, rec_iterate_partialTangential_sum_on hU a (γ a) (lSubMidx tl γ) hterm_cd hy]
      have hsum_terms :
          (∑ δ' ∈ lSubMidx tl γ,
            (C87.partialTangential a)^[γ a] (fun w =>
              (∏ i ∈ tl.toFinset, (Nat.choose (γ i) (δ' i) : ℂ)) *
                ((tl.foldr (fun i acc => (C87.partialTangential i)^[γ i - δ' i] acc) f w) *
                 (tl.foldr (fun i acc => (C87.partialTangential i)^[δ' i] acc) g w))) y) =
          ∑ δ' ∈ lSubMidx tl γ, ∑ r ∈ Finset.range (γ a + 1),
            ((Nat.choose (γ a) r : ℂ) * ∏ i ∈ tl.toFinset, (Nat.choose (γ i) (δ' i) : ℂ)) *
              ((C87.partialTangential a)^[γ a - r]
                (tl.foldr (fun i acc => (C87.partialTangential i)^[γ i - δ' i] acc) f) y) *
              ((C87.partialTangential a)^[r]
                (tl.foldr (fun i acc => (C87.partialTangential i)^[δ' i] acc) g) y) := by
        refine Finset.sum_congr rfl fun δ' _ => ?_
        rw [rec_iterate_partialTangential_const_mul_on hU a (γ a) _ ((hcd_f _).mul (hcd_g _)) hy,
          rec_iterate_partialTangential_mul_on hU a (γ a) (hcd_f _) (hcd_g _) hy,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hsum_terms, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => Function.update p.1 a p.2) ?_ ?_ ?_ ?_
      · rintro ⟨δ', r⟩ hp
        rw [Finset.mem_product] at hp
        rw [lSubMidx, Fintype.mem_piFinset]
        intro j
        by_cases hja : j = a
        · subst hja
          simp [Function.update_self, hp.2]
        · have hmem' := (Fintype.mem_piFinset.mp hp.1) j
          simp only [Function.update_of_ne hja, List.mem_cons, hja, false_or]
          exact hmem'
      · rintro ⟨δ₁, r₁⟩ hp₁ ⟨δ₂, r₂⟩ hp₂ heq
        rw [Finset.mem_product] at hp₁ hp₂
        have hr : r₁ = r₂ := by
          have := congrFun heq a
          simpa [Function.update_self] using this
        have hδ : δ₁ = δ₂ := by
          ext j
          by_cases hja : j = a
          · subst hja
            have h1 := Fintype.mem_piFinset.mp hp₁.1 j
            have h2 := Fintype.mem_piFinset.mp hp₂.1 j
            simp only [hnd.1, ↓reduceIte, Finset.mem_singleton] at h1 h2
            rw [h1, h2]
          · have := congrFun heq j
            simpa [Function.update_of_ne hja] using this
        exact Prod.ext hδ hr
      · intro δ hδ
        rw [lSubMidx, Fintype.mem_piFinset] at hδ
        refine ⟨(Function.update δ a 0, δ a), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [lSubMidx, Fintype.mem_piFinset]
          intro j
          by_cases hja : j = a
          · subst hja
            simp [hnd.1, Function.update_self]
          · have hj_mem := hδ j
            simp only [Function.update_of_ne hja]
            simp only [List.mem_cons, hja, false_or] at hj_mem
            exact hj_mem
        · have := hδ a
          simpa using this
        · ext j
          by_cases hja : j = a <;> simp [Function.update, hja]
      · rintro ⟨δ', r⟩ hp
        rw [Finset.mem_product] at hp
        have ha_mem : a ∉ tl.toFinset := by simpa using hnd.1
        have hprod : ∏ i ∈ (a :: tl).toFinset, (Nat.choose (γ i) (Function.update δ' a r i) : ℂ) =
            (Nat.choose (γ a) r : ℂ) * ∏ i ∈ tl.toFinset, (Nat.choose (γ i) (δ' i) : ℂ) := by
          rw [List.toFinset_cons, Finset.prod_insert ha_mem, Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha_mem (h ▸ hi)
          rw [Function.update_of_ne hne]
        have hf1 : tl.foldr (fun i acc => (C87.partialTangential i)^[γ i - Function.update δ' a r i] acc) f =
            tl.foldr (fun i acc => (C87.partialTangential i)^[γ i - δ' i] acc) f := by
          refine rec_foldr_congr_of_mem tl (fun j hj => ?_) f
          have hne : j ≠ a := fun h => hnd.1 (h ▸ hj)
          rw [Function.update_of_ne hne]
        have hg1 : tl.foldr (fun i acc => (C87.partialTangential i)^[Function.update δ' a r i] acc) g =
            tl.foldr (fun i acc => (C87.partialTangential i)^[δ' i] acc) g := by
          refine rec_foldr_congr_of_mem tl (fun j hj => ?_) g
          have hne : j ≠ a := fun h => hnd.1 (h ▸ hj)
          rw [Function.update_of_ne hne]
        have ha_d0 : δ' a = 0 := by
          have := Fintype.mem_piFinset.mp hp.1 a
          simpa [hnd.1] using this
        rw [hprod, hf1, hg1]
        simp [Function.update_self]

private lemma rec_partialTangentialMidx_mul_on {d : ℕ}
    {U : Set (C87.TangentialSpace d × ℝ)} (hU : IsOpen U) (γ : Fin d → ℕ)
    {f g : C87.TangentialSpace d × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U) :
    partialTangentialMidx γ (fun w => f w * g w) y =
      ∑ δ ∈ subMidx γ,
        (∏ i : Fin d, (Nat.choose (γ i) (δ i) : ℂ)) *
          partialTangentialMidx (fun i => γ i - δ i) f y *
          partialTangentialMidx δ g y := by
  have hl_eq : lSubMidx (List.finRange d) γ = subMidx γ := by
    ext δ
    simp [lSubMidx, subMidx, List.mem_finRange]
  have htf : (List.finRange d).toFinset = Finset.univ := by
    ext i
    simp
  unfold partialTangentialMidx
  rw [rec_foldr_mul_on hU γ (List.finRange d) (List.nodup_finRange d) hf hg hy, hl_eq, htf]

private lemma rec_sum_ite_eq_mul {α : Type*} [DecidableEq α]
    (S : Finset α) {x : α} (hx : x ∈ S) (a : ℂ) (f : α → ℂ) :
    (∑ η ∈ S, (if x = η then a else 0) * f η) = a * f x := by
  have hcongr : ∀ η ∈ S, (if x = η then a else 0) * f η = if η = x then a * f η else 0 := by
    intro η _
    by_cases h : x = η <;> simp [h, eq_comm]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  simp [hx]

private lemma rec_step2_algebra {n : ℕ} {I_dim ι : Type*} [Fintype I_dim] [DecidableEq ι]
    (S_l S_next : Finset ι) (hS_sub : S_l ⊆ S_next)
    (sub : ι → Finset ι)
    (step_idx : Fin (2 * n - 1) → ι → ι)
    (hmem1 : ∀ γ ∈ S_l, ∀ i : Fin (2 * n - 1), ∀ δ ∈ sub γ, step_idx i δ ∈ S_next)
    (hmem2 : ∀ γ ∈ S_l, ∀ δ ∈ sub γ, δ ∈ S_next)
    (dc : ι → I_dim → ℂ)
    (c : ι → I_dim → ℂ)
    (A_coeff : ι → I_dim → Fin (2 * n - 1) → I_dim → ι → ℂ)
    (A0_coeff : ι → I_dim → I_dim → ι → ℂ)
    (v_deriv : ι → I_dim → ℂ) :
    (∑ η ∈ S_next, ∑ d : I_dim,
      ((if η ∈ S_l then dc η d else 0) +
        ∑ γ ∈ S_l, ∑ b : I_dim, c γ b *
          ((∑ i : Fin (2 * n - 1), ∑ δ ∈ sub γ, if step_idx i δ = η then A_coeff γ b i d δ else 0) +
           (∑ δ ∈ sub γ, if δ = η then A0_coeff γ b d δ else 0))) * v_deriv η d) =
      (∑ γ ∈ S_l, ∑ b : I_dim, v_deriv γ b * dc γ b) +
      (∑ γ ∈ S_l, ∑ b : I_dim, c γ b *
        ((∑ i : Fin (2 * n - 1), ∑ d : I_dim, ∑ δ ∈ sub γ,
            A_coeff γ b i d δ * v_deriv (step_idx i δ) d) +
         (∑ d : I_dim, ∑ δ ∈ sub γ,
            A0_coeff γ b d δ * v_deriv δ d))) := by
  have hexp : ∀ η ∈ S_next, ∀ d : I_dim,
      ((if η ∈ S_l then dc η d else 0) +
        ∑ γ ∈ S_l, ∑ b : I_dim, c γ b *
          ((∑ i : Fin (2 * n - 1), ∑ δ ∈ sub γ, if step_idx i δ = η then A_coeff γ b i d δ else 0) +
           (∑ δ ∈ sub γ, if δ = η then A0_coeff γ b d δ else 0))) * v_deriv η d =
      (if η ∈ S_l then dc η d * v_deriv η d else 0) +
      (∑ γ ∈ S_l, ∑ b : I_dim,
        ((∑ i : Fin (2 * n - 1), ∑ δ ∈ sub γ,
            (if step_idx i δ = η then c γ b * A_coeff γ b i d δ else 0) * v_deriv η d) +
         (∑ δ ∈ sub γ,
            (if δ = η then c γ b * A0_coeff γ b d δ else 0) * v_deriv η d))) := by
    intro η _ d
    rw [add_mul]
    congr 1
    · split_ifs <;> simp
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        split_ifs <;> simp [mul_assoc]
      · refine Finset.sum_congr rfl fun δ _ => ?_
        split_ifs <;> simp [mul_assoc]
  rw [Finset.sum_congr rfl fun η hη => Finset.sum_congr rfl fun d _ => hexp η hη d]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  · have h1 : (∑ η ∈ S_next, ∑ d : I_dim, if η ∈ S_l then dc η d * v_deriv η d else 0) =
        ∑ η ∈ S_next, if η ∈ S_l then ∑ d : I_dim, dc η d * v_deriv η d else 0 := by
      refine Finset.sum_congr rfl fun η _ => ?_
      split_ifs <;> simp
    rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  · have hsplitR :
        (∑ γ ∈ S_l, ∑ b : I_dim, c γ b *
          ((∑ i : Fin (2 * n - 1), ∑ d : I_dim, ∑ δ ∈ sub γ,
              A_coeff γ b i d δ * v_deriv (step_idx i δ) d) +
           (∑ d : I_dim, ∑ δ ∈ sub γ, A0_coeff γ b d δ * v_deriv δ d))) =
        (∑ d : I_dim, ∑ γ ∈ S_l, ∑ b : I_dim, ∑ i : Fin (2 * n - 1), ∑ δ ∈ sub γ,
            (c γ b * A_coeff γ b i d δ) * v_deriv (step_idx i δ) d) +
        (∑ d : I_dim, ∑ γ ∈ S_l, ∑ b : I_dim, ∑ δ ∈ sub γ,
            (c γ b * A0_coeff γ b d δ) * v_deriv δ d) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · have hpush : ∀ γ b,
            c γ b * (∑ i : Fin (2 * n - 1), ∑ d : I_dim, ∑ δ ∈ sub γ,
              A_coeff γ b i d δ * v_deriv (step_idx i δ) d) =
            ∑ d : I_dim, ∑ i : Fin (2 * n - 1), ∑ δ ∈ sub γ,
              (c γ b * A_coeff γ b i d δ) * v_deriv (step_idx i δ) d := by
          intro γ b
          trans ∑ i : Fin (2 * n - 1), ∑ d : I_dim, ∑ δ ∈ sub γ,
              (c γ b * A_coeff γ b i d δ) * v_deriv (step_idx i δ) d
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ => by ring
          · exact Finset.sum_comm
        simp_rw [hpush]
        trans ∑ γ ∈ S_l, ∑ d : I_dim, ∑ b : I_dim, ∑ i : Fin (2 * n - 1), ∑ δ ∈ sub γ,
            (c γ b * A_coeff γ b i d δ) * v_deriv (step_idx i δ) d
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · have h2 :
            (∑ γ ∈ S_l, ∑ b : I_dim, c γ b * ∑ d : I_dim, ∑ δ ∈ sub γ,
              A0_coeff γ b d δ * v_deriv δ d) =
            ∑ γ ∈ S_l, ∑ d : I_dim, ∑ b : I_dim, ∑ δ ∈ sub γ,
              (c γ b * A0_coeff γ b d δ) * v_deriv δ d := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          have hγ1 : ∀ b, c γ b * (∑ d : I_dim, ∑ δ ∈ sub γ,
              A0_coeff γ b d δ * v_deriv δ d) =
              ∑ d : I_dim, ∑ δ ∈ sub γ, (c γ b * A0_coeff γ b d δ) * v_deriv δ d := by
            intro b
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ => by ring
          simp_rw [hγ1]
          exact Finset.sum_comm
        rw [h2, Finset.sum_comm]
    rw [hsplitR]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ hδ => ?_
      exact rec_sum_ite_eq_mul S_next (hmem1 γ hγ i δ hδ)
        (c γ b * A_coeff γ b i d δ) (fun η => v_deriv η d)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ hδ => ?_
      exact rec_sum_ite_eq_mul S_next (hmem2 γ hγ δ hδ)
        (c γ b * A0_coeff γ b d δ) (fun η => v_deriv η d)

private lemma rec_single_le_sum5 {α₁ α₂ α₃ α₄ α₅ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃) (s₄ : Finset α₄) (s₅ : Finset α₅)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → ℝ)
    (hf : ∀ x₁ x₂ x₃ x₄ x₅, 0 ≤ f x₁ x₂ x₃ x₄ x₅)
    {x₁ : α₁} {x₂ : α₂} {x₃ : α₃} {x₄ : α₄} {x₅ : α₅}
    (h₁ : x₁ ∈ s₁) (h₂ : x₂ ∈ s₂) (h₃ : x₃ ∈ s₃) (h₄ : x₄ ∈ s₄) (h₅ : x₅ ∈ s₅) :
    f x₁ x₂ x₃ x₄ x₅ ≤
      ∑ y₁ ∈ s₁, ∑ y₂ ∈ s₂, ∑ y₃ ∈ s₃, ∑ y₄ ∈ s₄, ∑ y₅ ∈ s₅, f y₁ y₂ y₃ y₄ y₅ := by
  refine le_trans ?_ (Finset.single_le_sum (fun y₁ _ => Finset.sum_nonneg fun y₂ _ =>
    Finset.sum_nonneg fun y₃ _ => Finset.sum_nonneg fun y₄ _ =>
      Finset.sum_nonneg fun y₅ _ => hf y₁ y₂ y₃ y₄ y₅) h₁)
  refine le_trans ?_ (Finset.single_le_sum (fun y₂ _ => Finset.sum_nonneg fun y₃ _ =>
    Finset.sum_nonneg fun y₄ _ => Finset.sum_nonneg fun y₅ _ => hf x₁ y₂ y₃ y₄ y₅) h₂)
  refine le_trans ?_ (Finset.single_le_sum (fun y₃ _ => Finset.sum_nonneg fun y₄ _ =>
    Finset.sum_nonneg fun y₅ _ => hf x₁ x₂ y₃ y₄ y₅) h₃)
  refine le_trans ?_ (Finset.single_le_sum (fun y₄ _ => Finset.sum_nonneg fun y₅ _ =>
    hf x₁ x₂ x₃ y₄ y₅) h₄)
  exact Finset.single_le_sum (fun y₅ _ => hf x₁ x₂ x₃ x₄ y₅) h₅

private lemma rec_contDiffOn_tildev_shellOpen {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    (a : FormIdx n p (q - 1)) :
    ContDiffOn ℝ ∞ (ao.tildev a) (fs.st.stdSys.Ψ '' (fs.shellS σ ∩ fs.st.S.Ω)) := by
  let O_open : Set (Cn n) := fs.shellS σ ∩ fs.st.S.Ω
  let U_open : Set (C87.ChartSpace n) := fs.st.stdSys.Ψ '' O_open
  have hO_sub : O_open ⊆ fs.st.stdSys.Uc :=
    Set.inter_subset_left.trans ao.hσ.shellS_subset_Uc
  have hv_cd : ContDiffOn ℝ ∞ ao.v O_open := ao.smooth_v_shell.contDiffOn_inter
  have hfc : ContDiffOn ℝ ∞ (C87.formFrameCoeff fs.st.stdSys.L ao.v) O_open :=
    C87.contDiffOn_formFrameCoeff (k := ∞) (W := O_open) (L := fs.st.stdSys.L)
      (fun j => (fs.st.stdSys.smooth_L j).mono hO_sub) hv_cd
  have hcoeff : ContDiffOn ℝ ∞ (fs.st.stdSys.coeffIJ ao.v a.1 a.2) O_open :=
    (PQForm.contDiffOn_iff_coeff _ O_open).mp hfc a.1 a.2
  have hmaps : Set.MapsTo fs.st.stdSys.Ψinv U_open O_open := by
    rintro y ⟨z, hz, rfl⟩
    rwa [fs.st.stdSys.left_inv z (hO_sub hz)]
  have hcomp : ContDiffOn ℝ ∞ (fun y => fs.st.stdSys.coeffIJ ao.v a.1 a.2 (fs.st.stdSys.Ψinv y))
      U_open :=
    hcoeff.comp (fs.st.stdSys.smooth_Ψinv.mono (Set.image_mono hO_sub)) hmaps
  refine hcomp.congr fun y hy => ?_
  rcases hy with ⟨z, hz, rfl⟩
  have hzUc : z ∈ fs.st.stdSys.Uc := hO_sub hz
  have hy_im : fs.st.stdSys.Ψ z ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ⟨z, hzUc, rfl⟩
  have hy_le : (fs.st.stdSys.Ψ z).2 ≤ 0 := by
    rw [fs.st.stdSys.last_eq_r z hzUc]
    exact ((fs.st.S.isDefining_r.mem_iff z (fs.st.stdSys.Uc_sub_Vr hzUc)).mp hz.2).le
  simp only [ampObjects.tildev, tildeVec, tildeCoeff, hy_im, hy_le, and_self, ↓reduceIte]

private def RecoveryRep {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) (l : ℕ) (β : Fin (2 * n - 1) → ℕ) : Prop :=
  ∃ c : (Fin (2 * n - 1) → ℕ) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ,
    (∀ η a b, ContDiffOn ℝ ∞ (fun y => c η y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) ∧
    (∀ {σ : ℝ} (ao : ampObjects ac σ) (a : FormIdx n p (q - 1)) (y : C87.ChartSpace n),
      y ∈ fs.st.stdSys.Ψ '' (fs.shellS σ ∩ fs.st.S.Ω) →
      (C87.partialNormal)^[l] (partialTangentialMidx β (ao.tildev a)) y =
        ∑ η ∈ tanMidxBall (2 * n - 1) (l + tanMultiOrder β),
          (c η y).mulVec (fun b => partialTangentialMidx η (ao.tildev b) y) a)

private lemma recovery_step1_base {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) (β : Fin (2 * n - 1) → ℕ) :
    RecoveryRep ac 0 β := by
  refine ⟨fun η _ => if η = β then 1 else 0, fun η a b => ?_, fun ao a y _ => ?_⟩
  · by_cases hη : η = β <;> simp [hη, contDiffOn_const]
  · have hβ_mem : β ∈ tanMidxBall (2 * n - 1) (0 + tanMultiOrder β) := by
      rw [mem_tanMidxBall, zero_add]
    rw [Function.iterate_zero_apply, Finset.sum_eq_single β]
    · simp
    · intro η _ hne
      simp [hne]
    · intro hnot
      exact absurd hβ_mem hnot

private lemma recovery_step2_succ {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) (l : ℕ) (β : Fin (2 * n - 1) → ℕ)
    (hprev : RecoveryRep ac l β) :
    RecoveryRep ac (l + 1) β := by
  rcases hprev with ⟨c, hc_cd, hc_eq⟩
  let U_Uc : Set (C87.ChartSpace n) := fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
  have hU_Uc_open : IsOpen U_Uc := fs.st.stdSys.isOpen_image
  let I_dim := FormIdx n p (q - 1)
  set S_l := tanMidxBall (2 * n - 1) (l + tanMultiOrder β)
  set S_next := tanMidxBall (2 * n - 1) (l + 1 + tanMultiOrder β)
  let c_next : (Fin (2 * n - 1) → ℕ) → C87.ChartSpace n → Matrix I_dim I_dim ℂ :=
    fun η y => Matrix.of fun a d =>
      (if η ∈ S_l then C87.partialNormal (fun w => c η w a d) y else 0) +
      ∑ γ ∈ S_l, ∑ b : I_dim, c γ y a b *
        ((∑ i : Fin (2 * n - 1), ∑ δ ∈ subMidx γ,
          if δ + Pi.single i 1 = η then
            (∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
              partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat i w b d) y
          else 0) +
        (∑ δ ∈ subMidx γ,
          if δ = η then
            (∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
              partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat0 w b d) y
          else 0))
  refine ⟨c_next, fun η a d => ?_, fun {σ} ao a y hy => ?_⟩
  · have h1 : ContDiffOn ℝ ∞
        (fun y => if η ∈ S_l then C87.partialNormal (fun w => c η w a d) y else 0) U_Uc := by
      split_ifs
      · exact rec_partialNormal_contDiffOn hU_Uc_open (hc_cd η a d)
      · exact contDiffOn_const
    refine h1.add (ContDiffOn.sum fun γ _ => ContDiffOn.sum fun b _ =>
      (hc_cd γ a b).mul ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun δ _ => ?_).add
        (ContDiffOn.sum fun δ _ => ?_)))
    · split_ifs
      · exact contDiffOn_const.mul (rec_partialTangentialMidx_contDiffOn hU_Uc_open _
          (ac.smooth_ops.2.2.2.2.2.2.2.2.1 i b d))
      · exact contDiffOn_const
    · split_ifs
      · exact contDiffOn_const.mul (rec_partialTangentialMidx_contDiffOn hU_Uc_open _
          (ac.smooth_ops.2.2.2.2.2.2.2.2.2 b d))
      · exact contDiffOn_const
  · let U_open := fs.st.stdSys.Ψ '' (fs.shellS σ ∩ fs.st.S.Ω)
    have hU_open : IsOpen U_open := isOpen_stdSys_image_of_subset fs.st
      ((isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ).inter fs.st.S.isOpen_Ω)
      (Set.inter_subset_left.trans ao.hσ.shellS_subset_Uc)
    have hU_sub : U_open ⊆ U_Uc :=
      Set.image_mono (Set.inter_subset_left.trans ao.hσ.shellS_subset_Uc)
    have hv_cd : ∀ b : I_dim, ContDiffOn ℝ ∞ (ao.tildev b) U_open :=
      fun b => rec_contDiffOn_tildev_shellOpen ao b
    have hev_lhs : (C87.partialNormal)^[l] (partialTangentialMidx β (ao.tildev a)) =ᶠ[nhds y]
        fun w => ∑ γ ∈ S_l, ∑ b : I_dim,
          c γ w a b * partialTangentialMidx γ (ao.tildev b) w := by
      filter_upwards [hU_open.mem_nhds hy] with w hw
      exact hc_eq ao a w hw
    rw [Function.iterate_succ_apply']
    change fderiv ℝ ((C87.partialNormal)^[l] (partialTangentialMidx β (ao.tildev a))) y (0, 1) = _
    rw [hev_lhs.fderiv_eq]
    have hdiff_term : ∀ γ ∈ S_l, ∀ b ∈ (Finset.univ : Finset I_dim),
        HasFDerivAt (fun w => c γ w a b * partialTangentialMidx γ (ao.tildev b) w)
          (c γ y a b • fderiv ℝ (partialTangentialMidx γ (ao.tildev b)) y +
            partialTangentialMidx γ (ao.tildev b) y • fderiv ℝ (fun w => c γ w a b) y) y := by
      intro γ _ b _
      have h1 : DifferentiableAt ℝ (fun w => c γ w a b) y :=
        (((hc_cd γ a b).mono hU_sub).differentiableOn (by simp)).differentiableAt
          (hU_open.mem_nhds hy)
      have h2 : DifferentiableAt ℝ (partialTangentialMidx γ (ao.tildev b)) y :=
        ((rec_partialTangentialMidx_contDiffOn hU_open γ (hv_cd b)).differentiableOn
          (by simp)).differentiableAt (hU_open.mem_nhds hy)
      exact h1.hasFDerivAt.mul h2.hasFDerivAt
    have hsum_fderiv :
        fderiv ℝ (fun w => ∑ γ ∈ S_l, ∑ b : I_dim,
            c γ w a b * partialTangentialMidx γ (ao.tildev b) w) y =
          ∑ γ ∈ S_l, ∑ b : I_dim,
            (c γ y a b • fderiv ℝ (partialTangentialMidx γ (ao.tildev b)) y +
              partialTangentialMidx γ (ao.tildev b) y • fderiv ℝ (fun w => c γ w a b) y) :=
      (HasFDerivAt.fun_sum fun γ hγ => HasFDerivAt.fun_sum fun b hb =>
        hdiff_term γ hγ b hb).fderiv
    rw [hsum_fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
    have hpde_on : ∀ b : I_dim, Set.EqOn (C87.partialNormal (ao.tildev b))
        (fun w =>
          (∑ i : Fin (2 * n - 1), ∑ d : I_dim,
            ac.ops.AFlat i w b d * C87.partialTangential i (ao.tildev d) w) +
          ∑ d : I_dim, ac.ops.AFlat0 w b d * ao.tildev d w) U_open := by
      intro b w hw
      have hw_cl : w ∈ fs.st.stdSys.Ψ '' (fs.shellS σ ∩ closure fs.st.S.Ω) := by
        rcases hw with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨hz.1, subset_closure hz.2⟩, rfl⟩
      have hn_eq : C87.partialNormal (ao.tildev b) w = partialNormalH (ao.tildev b) w :=
        (partialNormalH_eq_of_contDiffOn hU_open ((hv_cd b).of_le (by simp)) hw).symm
      rw [hn_eq, ao.normal_v hw_cl b]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change ∑ d : I_dim, ac.ops.AFlat i w b d * partialTangentialH i (ao.tildev d) w =
        ∑ d : I_dim, ac.ops.AFlat i w b d * C87.partialTangential i (ao.tildev d) w
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [partialTangentialH_eq_of_contDiffOn hU_open ((hv_cd d).of_le (by simp)) i hw]
    have hcomm_pde : ∀ (γ : Fin (2 * n - 1) → ℕ) (b : I_dim),
        fderiv ℝ (partialTangentialMidx γ (ao.tildev b)) y (0, 1) =
          (∑ i : Fin (2 * n - 1), ∑ d : I_dim, ∑ δ ∈ subMidx γ,
            (∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
              partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat i w b d) y *
              partialTangentialMidx (δ + Pi.single i 1) (ao.tildev d) y) +
          (∑ d : I_dim, ∑ δ ∈ subMidx γ,
            (∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
              partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat0 w b d) y *
              partialTangentialMidx δ (ao.tildev d) y) := by
      intro γ b
      change C87.partialNormal (partialTangentialMidx γ (ao.tildev b)) y = _
      rw [rec_partialNormal_comm_partialTangentialMidx_on hU_open γ (hv_cd b) hy,
        rec_partialTangentialMidx_congrOn hU_open γ (hpde_on b) hy]
      have hcd_flat : ContDiffOn ℝ ∞ (fun w => ∑ i : Fin (2 * n - 1), ∑ d : I_dim,
          ac.ops.AFlat i w b d * C87.partialTangential i (ao.tildev d) w) U_open :=
        ContDiffOn.sum fun i _ => ContDiffOn.sum fun d _ =>
          ((ac.smooth_ops.2.2.2.2.2.2.2.2.1 i b d).mono hU_sub).mul
            (rec_partialTangential_contDiffOn hU_open (hv_cd d) i)
      have hcd_flat0 : ContDiffOn ℝ ∞ (fun w => ∑ d : I_dim,
          ac.ops.AFlat0 w b d * ao.tildev d w) U_open :=
        ContDiffOn.sum fun d _ =>
          ((ac.smooth_ops.2.2.2.2.2.2.2.2.2 b d).mono hU_sub).mul (hv_cd d)
      rw [rec_partialTangentialMidx_add_on hU_open γ hcd_flat hcd_flat0 hy]
      congr 1
      · rw [rec_partialTangentialMidx_sum_on hU_open γ Finset.univ
          (fun i _ => ContDiffOn.sum fun d _ =>
            ((ac.smooth_ops.2.2.2.2.2.2.2.2.1 i b d).mono hU_sub).mul
              (rec_partialTangential_contDiffOn hU_open (hv_cd d) i)) hy]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rec_partialTangentialMidx_sum_on hU_open γ Finset.univ
          (fun d _ => ((ac.smooth_ops.2.2.2.2.2.2.2.2.1 i b d).mono hU_sub).mul
            (rec_partialTangential_contDiffOn hU_open (hv_cd d) i)) hy]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [rec_partialTangentialMidx_mul_on hU_open γ
          ((ac.smooth_ops.2.2.2.2.2.2.2.2.1 i b d).mono hU_sub)
          (rec_partialTangential_contDiffOn hU_open (hv_cd d) i) hy]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [rec_partialTangentialMidx_partialTangential_on hU_open δ i (hv_cd d) hy]
      · rw [rec_partialTangentialMidx_sum_on hU_open γ Finset.univ
          (fun d _ => ((ac.smooth_ops.2.2.2.2.2.2.2.2.2 b d).mono hU_sub).mul (hv_cd d)) hy]
        refine Finset.sum_congr rfl fun d _ => ?_
        exact rec_partialTangentialMidx_mul_on hU_open γ
          ((ac.smooth_ops.2.2.2.2.2.2.2.2.2 b d).mono hU_sub) (hv_cd d) hy
    have hS_sub : S_l ⊆ S_next := tanMidxBall_mono (by omega)
    have hmem1 : ∀ γ ∈ S_l, ∀ i : Fin (2 * n - 1), ∀ δ ∈ subMidx γ, δ + Pi.single i 1 ∈ S_next := by
      intro γ hγ i δ hδ
      rw [mem_tanMidxBall, tanMultiOrder_add_single_one]
      have hγ_ord : tanMultiOrder γ ≤ l + tanMultiOrder β := mem_tanMidxBall.mp hγ
      have hδ_ord : tanMultiOrder δ ≤ tanMultiOrder γ := tanMultiOrder_subMidx_le hδ
      omega
    have hmem2 : ∀ γ ∈ S_l, ∀ δ ∈ subMidx γ, δ ∈ S_next := by
      intro γ hγ δ hδ
      rw [mem_tanMidxBall]
      have hγ_ord : tanMultiOrder γ ≤ l + tanMultiOrder β := mem_tanMidxBall.mp hγ
      have hδ_ord : tanMultiOrder δ ≤ tanMultiOrder γ := tanMultiOrder_subMidx_le hδ
      omega
    have hL_eq :
        (∑ γ ∈ S_l, ∑ b : I_dim,
          (c γ y a b * fderiv ℝ (partialTangentialMidx γ (ao.tildev b)) y (0, 1) +
            partialTangentialMidx γ (ao.tildev b) y * fderiv ℝ (fun w => c γ w a b) y (0, 1))) =
          (∑ γ ∈ S_l, ∑ b : I_dim,
            partialTangentialMidx γ (ao.tildev b) y * C87.partialNormal (fun w => c γ w a b) y) +
          (∑ γ ∈ S_l, ∑ b : I_dim, c γ y a b *
            ((∑ i : Fin (2 * n - 1), ∑ d : I_dim, ∑ δ ∈ subMidx γ,
              ((∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
                partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat i w b d) y) *
                partialTangentialMidx (δ + Pi.single i 1) (ao.tildev d) y) +
            (∑ d : I_dim, ∑ δ ∈ subMidx γ,
              ((∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
                partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat0 w b d) y) *
                partialTangentialMidx δ (ao.tildev d) y))) := by
      simp_rw [Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hcomm_pde γ b]
    have hR_eq :
        (∑ η ∈ S_next, (c_next η y).mulVec (fun d => partialTangentialMidx η (ao.tildev d) y) a) =
          ∑ η ∈ S_next, ∑ d : I_dim,
            ((if η ∈ S_l then C87.partialNormal (fun w => c η w a d) y else 0) +
              ∑ γ ∈ S_l, ∑ b : I_dim, c γ y a b *
                ((∑ i : Fin (2 * n - 1), ∑ δ ∈ subMidx γ,
                  if δ + Pi.single i 1 = η then
                    (∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
                      partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat i w b d) y
                  else 0) +
                (∑ δ ∈ subMidx γ,
                  if δ = η then
                    (∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
                      partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat0 w b d) y
                  else 0))) * partialTangentialMidx η (ao.tildev d) y := rfl
    rw [hL_eq, hR_eq]
    exact (rec_step2_algebra (n := n) S_l S_next hS_sub subMidx
      (fun i δ => δ + Pi.single i 1) hmem1 hmem2
      (fun η d => C87.partialNormal (fun w => c η w a d) y)
      (fun γ b => c γ y a b)
      (fun γ b i d δ => (∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
        partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat i w b d) y)
      (fun γ b d δ => (∏ r : Fin (2 * n - 1), (Nat.choose (γ r) (δ r) : ℂ)) *
        partialTangentialMidx (fun r => γ r - δ r) (fun w => ac.ops.AFlat0 w b d) y)
      (fun η d => partialTangentialMidx η (ao.tildev d) y)).symm

private lemma recovery_exists_coeff_bound {n p q m : ℕ} {fs : familyStanding n p q}
    (_ac : admissibleConstants fs m) (j : ℕ)
    (c : ℕ → (Fin (2 * n - 1) → ℕ) → (Fin (2 * n - 1) → ℕ) → C87.ChartSpace n →
      Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ)
    (hc_cd : ∀ l β η a b, ContDiffOn ℝ ∞ (fun y => c l β η y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) :
    ∃ M_c : ℝ, 0 ≤ M_c ∧
      ∀ l ≤ j, ∀ β ∈ tanMidxBall (2 * n - 1) j, ∀ η ∈ tanMidxBall (2 * n - 1) j,
        ∀ a b : FormIdx n p (q - 1), ∀ y ∈ chartCompactBall fs.st.stdSys fs.st.R0,
          ‖c l β η y a b‖ ≤ M_c := by
  let I_dim := FormIdx n p (q - 1)
  have hsub_cb : Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) ⊆ fs.st.stdSys.Uc := by
    rw [fs.st.stdSys_Uc]
    exact Metric.closedBall_subset_ball (half_lt_self fs.st.R0_pos)
  let F : ℕ → (Fin (2 * n - 1) → ℕ) → (Fin (2 * n - 1) → ℕ) → I_dim → I_dim → ℝ :=
    fun l β η a b => chartSupNorm fs.st.stdSys fs.st.R0 (fun y => c l β η y a b)
  have hF_nn : ∀ l β η a b, 0 ≤ F l β η a b := fun l β η a b => chartSupNorm_nonneg _ _ _
  refine ⟨∑ l ∈ Finset.range (j + 1), ∑ β ∈ tanMidxBall (2 * n - 1) j,
      ∑ η ∈ tanMidxBall (2 * n - 1) j, ∑ a : I_dim, ∑ b : I_dim, F l β η a b,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hF_nn _ _ _ _ _,
    fun l hl β hβ η hη a b y hy_cb => ?_⟩
  have hcont : ContinuousOn (fun w => c l β η w a b) (chartCompactBall fs.st.stdSys fs.st.R0) :=
    (hc_cd l β η a b).continuousOn.mono (chartCompactBall_subset_image_Uc fs.st)
  have h1 : ‖c l β η y a b‖ ≤ F l β η a b :=
    norm_le_chartSupNorm fs.st.stdSys hsub_cb hcont hy_cb
  exact h1.trans (rec_single_le_sum5 (Finset.range (j + 1)) (tanMidxBall (2 * n - 1) j)
    (tanMidxBall (2 * n - 1) j) Finset.univ Finset.univ F hF_nn
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hβ hη (Finset.mem_univ a) (Finset.mem_univ b))

end RecoveryHelpers

/-- [c83:aux:W9-recovery] Recovery of full chart derivatives from tangential Sobolev norms: for every `j ≥ 0` there is an admissible `C^{rec}_j > 0` such that if `m ε ≥ j`, then `‖∂^γ_y ṽ‖_{L²(Ψ(S^{in}_σ ∩ Ω))} ≤ C^{rec}_j |||ζ_m v|||_{m ε} ≤ C^{rec}_j C_amp σ^{-(m + 1)} ν_W` for all `|γ| ≤ j`. -/
theorem recovery {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) (j : ℕ) :
    ∃ C_rec : ℝ,
      0 < C_rec ∧
      ((j : ℝ) ≤ (m : ℝ) * fs.st.ε →
        ∀ {σ : ℝ} (ao : ampObjects ac σ) (γ : Fin (2 * n) → ℕ),
          chartMultiOrder γ ≤ j →
          let l2NormIn : ENNReal :=
            (∑ a : FormIdx n p (q - 1),
              ∫⁻ y in fs.st.stdSys.Ψ '' (fs.shellSIn σ ∩ fs.st.S.Ω),
                ENNReal.ofReal (‖partialChartMidx γ (ao.tildev a) y‖ ^ 2)) ^ (1 / 2 : ℝ)
          l2NormIn ≤
              ENNReal.ofReal C_rec *
                tangentialNorm fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) ∧
            ENNReal.ofReal C_rec *
                tangentialNorm fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) ≤
              ENNReal.ofReal (C_rec * constCamp ac * (σ ^ (m + 1))⁻¹ * ao.nuW)) := by
  let I_dim := FormIdx n p (q - 1)
  have step1 : ∀ β : Fin (2 * n - 1) → ℕ, RecoveryRep ac 0 β :=
    recovery_step1_base ac
  have step2 : ∀ (l : ℕ) (β : Fin (2 * n - 1) → ℕ), RecoveryRep ac l β → RecoveryRep ac (l + 1) β :=
    recovery_step2_succ ac
  have hRep : ∀ (l : ℕ) (β : Fin (2 * n - 1) → ℕ), RecoveryRep ac l β := fun l =>
    Nat.rec step1 (fun l ih β => step2 l β (ih β)) l
  have step3 :
      (j : ℝ) ≤ (m : ℝ) * fs.st.ε →
        ∀ {σ : ℝ} (ao : ampObjects ac σ) (η : Fin (2 * n - 1) → ℕ),
          tanMultiOrder η ≤ j →
          ∑ b : I_dim,
            ∫⁻ y in fs.st.stdSys.Ψ '' (fs.shellSIn σ ∩ fs.st.S.Ω),
              ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) ≤
            tangentialNormSq fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) := by
    intro hjm σ ao η hη
    let O_in := fs.shellSIn σ ∩ fs.st.S.Ω
    let U_in := fs.st.stdSys.Ψ '' O_in
    have hO_in_open : IsOpen O_in :=
      (isOpen_shellInner q (fs.wSigma σ) fs.cPrime fs.KS σ).inter fs.st.S.isOpen_Ω
    have hO_in_sub_Uc : O_in ⊆ fs.st.stdSys.Uc :=
      Set.inter_subset_left.trans (ao.hσ.shellSIn_subset_shellS.trans ao.hσ.shellS_subset_Uc)
    have hU_in_open : IsOpen U_in := isOpen_stdSys_image_of_subset fs.st hO_in_open hO_in_sub_Uc
    have hU_in_sub_H : U_in ⊆ HalfSpace n := by
      rintro y ⟨z, hz, rfl⟩
      have hzUc : z ∈ fs.st.stdSys.Uc := hO_in_sub_Uc hz
      change (fs.st.stdSys.Ψ z).2 ≤ 0
      rw [fs.st.stdSys.last_eq_r z hzUc]
      exact ((fs.st.S.isDefining_r.mem_iff z (fs.st.stdSys.Uc_sub_Vr hzUc)).mp hz.2).le
    let f_m : I_dim → C87.ChartSpace n → ℂ :=
      fun b => tildeVec fs.st.stdSys (ao.zetaForm m ao.v) b
    have hPt := Ptestforms ao
    have hsm_cs : ∀ b : I_dim, SmoothOnHalfSpaceW9 Set.univ (f_m b) ∧ HasCompactSupport (f_m b) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact hPt.2.2.1
      · exact (hPt.1 le_rfl hm_pos le_rfl).2.1
    have hterm : ∀ b : I_dim,
        ∫⁻ y in U_in, ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) ≤
          scalarTangentialNormSq ((m : ℝ) * fs.st.ε) (f_m b) := by
      intro b
      have heq_on : Set.EqOn (ao.tildev b) (f_m b) U_in := by
        rintro y ⟨z, hz, rfl⟩
        have hzUc : z ∈ fs.st.stdSys.Uc := hO_in_sub_Uc hz
        have hy_im : fs.st.stdSys.Ψ z ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ⟨z, hzUc, rfl⟩
        have hζm : tildeZeta fs.st.stdSys (ao.zeta m) (fs.st.stdSys.Ψ z) = 1 := by
          simp only [tildeZeta, hy_im, ↓reduceIte, fs.st.stdSys.left_inv z hzUc]
          exact ao.zeta_m_eq_one z hz.1
        change ao.tildev b (fs.st.stdSys.Ψ z) = tildeVec fs.st.stdSys (ao.zetaForm m ao.v) b (fs.st.stdSys.Ψ z)
        symm
        change tildeVec fs.st.stdSys (W9.zetaForm (ao.zeta m) ao.v) b (fs.st.stdSys.Ψ z) = _
        rw [tildeVec_zetaForm, hζm, Complex.ofReal_one, one_mul]
        rfl
      have hder_eq : Set.EqOn (partialTangentialMidx η (ao.tildev b))
          (partialTangentialMidx η (f_m b)) U_in :=
        rec_partialTangentialMidx_congrOn hU_in_open η heq_on
      have hint_eq :
          ∫⁻ y in U_in, ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) =
            ∫⁻ y in U_in, ENNReal.ofReal (‖partialTangentialMidx η (f_m b) y‖ ^ 2) := by
        refine MeasureTheory.setLIntegral_congr_fun hU_in_open.measurableSet fun y hy => ?_
        rw [hder_eq hy]
      have hint_le :
          ∫⁻ y in U_in, ENNReal.ofReal (‖partialTangentialMidx η (f_m b) y‖ ^ 2) ≤
            C87.flatNormSqENN (partialTangentialMidx η (f_m b)) :=
        MeasureTheory.lintegral_mono_set hU_in_sub_H
      have hK : ∃ K : Set (C87.ChartSpace n),
          IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f_m b y = 0 :=
        ⟨tsupport (f_m b), (hsm_cs b).2.isCompact, fun y _ hy => image_eq_zero_of_notMem_tsupport hy⟩
      have hfb := (((fourierBasic (n := n) 0 0 0).2.1 (f_m b) (hsm_cs b).1 hK).2 η).2
      have hflat_le : C87.flatNormSqENN (partialTangentialMidx η (f_m b)) ≤
          scalarTangentialNormSq (tanMultiOrder η : ℝ) (f_m b) := by
        have hsq := pow_le_pow_left' hfb 2
        rw [sq_rpow_half_ennreal, sq_scalarTangentialNorm] at hsq
        exact hsq
      have hmono : scalarTangentialNormSq (tanMultiOrder η : ℝ) (f_m b) ≤
          scalarTangentialNormSq ((m : ℝ) * fs.st.ε) (f_m b) :=
        scalarTangentialNormSq_mono ((Nat.cast_le.mpr hη).trans hjm) (f_m b)
      exact hint_eq.le.trans (hint_le.trans (hflat_le.trans hmono))
    calc ∑ b : I_dim,
          ∫⁻ y in U_in, ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2)
        ≤ ∑ b : I_dim, scalarTangentialNormSq ((m : ℝ) * fs.st.ε) (f_m b) :=
          Finset.sum_le_sum fun b _ => hterm b
      _ = vecTangentialNormSq ((m : ℝ) * fs.st.ε) f_m := rfl
      _ = tangentialNormSq fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) :=
          vecTangentialNormSq_tildeVec fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v)
  have step4 :
      ∃ C_rec : ℝ,
        0 < C_rec ∧
        ((j : ℝ) ≤ (m : ℝ) * fs.st.ε →
          ∀ {σ : ℝ} (ao : ampObjects ac σ) (γ : Fin (2 * n) → ℕ),
            chartMultiOrder γ ≤ j →
            let l2NormIn : ENNReal :=
              (∑ a : FormIdx n p (q - 1),
                ∫⁻ y in fs.st.stdSys.Ψ '' (fs.shellSIn σ ∩ fs.st.S.Ω),
                  ENNReal.ofReal (‖partialChartMidx γ (ao.tildev a) y‖ ^ 2)) ^ (1 / 2 : ℝ)
            l2NormIn ≤
                ENNReal.ofReal C_rec *
                  tangentialNorm fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) ∧
              ENNReal.ofReal C_rec *
                  tangentialNorm fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) ≤
                ENNReal.ofReal (C_rec * constCamp ac * (σ ^ (m + 1))⁻¹ * ao.nuW)) := by
    choose c hc_cd hc_eq using hRep
    obtain ⟨M_c, hM_c_nn, hc_bd_all⟩ := recovery_exists_coeff_bound ac j c hc_cd
    set N_tan : ℕ := (tanMidxBall (2 * n - 1) j).card
    set D_dim : ℕ := Fintype.card I_dim
    set N_terms : ℕ := N_tan * D_dim
    set K_row : ℝ := M_c ^ 2 * (N_terms : ℝ)
    set K_const : ℝ := (D_dim : ℝ) * K_row * (N_tan : ℝ)
    set C_rec : ℝ := max 1 (Real.sqrt K_const)
    have hC_rec_pos : 0 < C_rec := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hK_row_nn : 0 ≤ K_row := by positivity
    have hK_nn : 0 ≤ K_const := by positivity
    have hK_le_sq : K_const ≤ C_rec ^ 2 := by
      calc K_const = (Real.sqrt K_const) ^ 2 := (Real.sq_sqrt hK_nn).symm
        _ ≤ C_rec ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    refine ⟨C_rec, hC_rec_pos, fun hjm {σ} ao γ hγ => ?_⟩
    dsimp only
    let l : ℕ := γ ⟨2 * n - 1, by have := fs.st.S.hn; omega⟩
    let β : Fin (2 * n - 1) → ℕ := fun i => γ ⟨i.val, by have := fs.st.S.hn; omega⟩
    have hord : l + tanMultiOrder β = chartMultiOrder γ := (rec_chartMultiOrder_eq fs.st.S.hn γ).symm
    have hl_le : l ≤ j := by omega
    have hβ_le : tanMultiOrder β ≤ j := by omega
    have hsum_le : l + tanMultiOrder β ≤ j := by omega
    let S_γ := tanMidxBall (2 * n - 1) (l + tanMultiOrder β)
    have hS_γ_sub : S_γ ⊆ tanMidxBall (2 * n - 1) j := tanMidxBall_mono hsum_le
    let O_in := fs.shellSIn σ ∩ fs.st.S.Ω
    let U_in := fs.st.stdSys.Ψ '' O_in
    let O_shell := fs.shellS σ ∩ fs.st.S.Ω
    let U_shell := fs.st.stdSys.Ψ '' O_shell
    have hO_shell_open : IsOpen O_shell :=
      (isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ).inter fs.st.S.isOpen_Ω
    have hO_shell_sub : O_shell ⊆ fs.st.stdSys.Uc :=
      Set.inter_subset_left.trans ao.hσ.shellS_subset_Uc
    have hU_shell_open : IsOpen U_shell :=
      isOpen_stdSys_image_of_subset fs.st hO_shell_open hO_shell_sub
    have hO_in_open : IsOpen O_in :=
      (isOpen_shellInner q (fs.wSigma σ) fs.cPrime fs.KS σ).inter fs.st.S.isOpen_Ω
    have hO_in_sub : O_in ⊆ fs.st.stdSys.Uc :=
      Set.inter_subset_left.trans (ao.hσ.shellSIn_subset_shellS.trans ao.hσ.shellS_subset_Uc)
    have hU_in_open : IsOpen U_in :=
      isOpen_stdSys_image_of_subset fs.st hO_in_open hO_in_sub
    have hU_in_sub_shell : U_in ⊆ U_shell :=
      Set.image_mono (Set.inter_subset_inter_left fs.st.S.Ω ao.hσ.shellSIn_subset_shellS)
    have hU_in_sub_ball : U_in ⊆ chartCompactBall fs.st.stdSys fs.st.R0 := by
      rintro y ⟨z, hz, rfl⟩
      have hz_s : z ∈ fs.shellS σ := ao.hσ.shellSIn_subset_shellS hz.1
      have hz_q : z ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) := ao.hσ.shellS_subset_quarter_R1 hz_s
      have hz_h : z ∈ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) :=
        Metric.ball_subset_closedBall (fs.quarter_R1_subset_half_R0 hz_q)
      exact ⟨z, hz_h, rfl⟩
    have hc_bd : ∀ η ∈ S_γ, ∀ a b : I_dim, ∀ y ∈ U_in, ‖c l β η y a b‖ ≤ M_c :=
      fun η hη a b y hy =>
        hc_bd_all l hl_le β (mem_tanMidxBall.mpr hβ_le) η (hS_γ_sub hη) a b y (hU_in_sub_ball hy)
    have hpt_bound : ∀ (a : I_dim) (y : C87.ChartSpace n), y ∈ U_in →
        ENNReal.ofReal (‖partialChartMidx γ (ao.tildev a) y‖ ^ 2) ≤
          ENNReal.ofReal K_row *
            ∑ η ∈ S_γ, ∑ b : I_dim, ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) := by
      intro a y hy
      have hy_shell : y ∈ U_shell := hU_in_sub_shell hy
      have hv_cd_a : ContDiffOn ℝ ∞ (ao.tildev a) U_shell := rec_contDiffOn_tildev_shellOpen ao a
      have hchart_eq : partialChartMidx γ (ao.tildev a) y =
          ∑ η ∈ S_γ, ∑ b : I_dim, c l β η y a b * partialTangentialMidx η (ao.tildev b) y := by
        rw [rec_partialChartMidx_eq_normal_tan_on fs.st.S.hn hU_shell_open γ hv_cd_a hy_shell]
        exact hc_eq l β ao a y hy_shell
      have hnorm_le : ‖partialChartMidx γ (ao.tildev a) y‖ ≤
          M_c * ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖ := by
        rw [hchart_eq]
        calc ‖∑ η ∈ S_γ, ∑ b : I_dim, c l β η y a b * partialTangentialMidx η (ao.tildev b) y‖
            ≤ ∑ η ∈ S_γ, ‖∑ b : I_dim, c l β η y a b * partialTangentialMidx η (ao.tildev b) y‖ :=
              norm_sum_le _ _
          _ ≤ ∑ η ∈ S_γ, ∑ b : I_dim, ‖c l β η y a b * partialTangentialMidx η (ao.tildev b) y‖ :=
              Finset.sum_le_sum fun η _ => norm_sum_le _ _
          _ = ∑ η ∈ S_γ, ∑ b : I_dim, ‖c l β η y a b‖ * ‖partialTangentialMidx η (ao.tildev b) y‖ := by
              simp
          _ ≤ ∑ η ∈ S_γ, ∑ b : I_dim, M_c * ‖partialTangentialMidx η (ao.tildev b) y‖ :=
              Finset.sum_le_sum fun η hη => Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_right (hc_bd η hη a b y hy) (norm_nonneg _)
          _ = M_c * ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖ := by
              simp_rw [← Finset.mul_sum]
      have hcs : (∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖) ^ 2 ≤
          (N_terms : ℝ) * ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2 := by
        have hprod := Finset.sum_mul_sq_le_sq_mul_sq (S_γ ×ˢ (Finset.univ : Finset I_dim))
          (fun _ => (1 : ℝ)) (fun p => ‖partialTangentialMidx p.1 (ao.tildev p.2) y‖)
        have hsum1 : (∑ p ∈ S_γ ×ˢ (Finset.univ : Finset I_dim),
            1 * ‖partialTangentialMidx p.1 (ao.tildev p.2) y‖) =
            ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖ := by
          rw [Finset.sum_product]
          simp
        have hsum2 : (∑ p ∈ S_γ ×ˢ (Finset.univ : Finset I_dim), (1 : ℝ) ^ 2) =
            ((S_γ.card * D_dim : ℕ) : ℝ) := by
          simp [D_dim, Finset.card_product, Finset.card_univ]
        have hsum3 : (∑ p ∈ S_γ ×ˢ (Finset.univ : Finset I_dim),
            ‖partialTangentialMidx p.1 (ao.tildev p.2) y‖ ^ 2) =
            ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2 := by
          rw [Finset.sum_product]
        rw [hsum1, hsum2, hsum3] at hprod
        have hcard_le : ((S_γ.card * D_dim : ℕ) : ℝ) ≤ (N_terms : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right D_dim (Finset.card_le_card hS_γ_sub)
        have hsum3_nn : 0 ≤ ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact hprod.trans (mul_le_mul_of_nonneg_right hcard_le hsum3_nn)
      have hsq_real : ‖partialChartMidx γ (ao.tildev a) y‖ ^ 2 ≤
          K_row * ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2 := by
        calc ‖partialChartMidx γ (ao.tildev a) y‖ ^ 2
            ≤ (M_c * ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          _ = M_c ^ 2 * (∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖) ^ 2 := by
              ring
          _ ≤ M_c ^ 2 * ((N_terms : ℝ) *
                ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = K_row * ∑ η ∈ S_γ, ∑ b : I_dim, ‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2 := by
              ring
      calc ENNReal.ofReal (‖partialChartMidx γ (ao.tildev a) y‖ ^ 2)
          ≤ ENNReal.ofReal (K_row * ∑ η ∈ S_γ, ∑ b : I_dim,
              ‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq_real
        _ = ENNReal.ofReal K_row * ENNReal.ofReal (∑ η ∈ S_γ, ∑ b : I_dim,
              ‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) := ENNReal.ofReal_mul hK_row_nn
        _ = ENNReal.ofReal K_row * ∑ η ∈ S_γ, ∑ b : I_dim,
              ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) := by
            congr 1
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
            refine Finset.sum_congr rfl fun η _ => ?_
            exact ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
    have haem : ∀ (η : Fin (2 * n - 1) → ℕ) (b : I_dim),
        AEMeasurable (fun y => ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2))
          (MeasureTheory.volume.restrict U_in) := by
      intro η b
      have hcd : ContDiffOn ℝ ∞ (partialTangentialMidx η (ao.tildev b)) U_in :=
        rec_partialTangentialMidx_contDiffOn hU_in_open η
          ((rec_contDiffOn_tildev_shellOpen ao b).mono hU_in_sub_shell)
      exact ((hcd.continuousOn.norm.pow 2).aestronglyMeasurable hU_in_open.measurableSet).aemeasurable.ennreal_ofReal
    have hint_a : ∀ a : I_dim,
        ∫⁻ y in U_in, ENNReal.ofReal (‖partialChartMidx γ (ao.tildev a) y‖ ^ 2) ≤
          ENNReal.ofReal K_row *
            ∑ η ∈ S_γ, ∑ b : I_dim,
              ∫⁻ y in U_in, ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) := by
      intro a
      have hmono : ∫⁻ y in U_in, ENNReal.ofReal (‖partialChartMidx γ (ao.tildev a) y‖ ^ 2) ≤
          ∫⁻ y in U_in, ENNReal.ofReal K_row *
            ∑ η ∈ S_γ, ∑ b : I_dim, ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) :=
        MeasureTheory.lintegral_mono_ae (Filter.Eventually.mono
          (MeasureTheory.ae_restrict_mem hU_in_open.measurableSet) fun y hy => hpt_bound a y hy)
      refine hmono.trans_eq ?_
      rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hsum_η := MeasureTheory.lintegral_finsetSum' S_γ
        (f := fun η y => ∑ b : I_dim, ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2))
        (fun η _ => Finset.aemeasurable_fun_sum Finset.univ fun b _ => haem η b)
      rw [hsum_η]
      refine Finset.sum_congr rfl fun η _ => ?_
      exact MeasureTheory.lintegral_finsetSum' Finset.univ
        (f := fun b y => ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2))
        fun b _ => haem η b
    have hsum_a :
        (∑ a : I_dim, ∫⁻ y in U_in, ENNReal.ofReal (‖partialChartMidx γ (ao.tildev a) y‖ ^ 2)) ≤
          ENNReal.ofReal (C_rec ^ 2) *
            tangentialNormSq fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) := by
      calc ∑ a : I_dim, ∫⁻ y in U_in, ENNReal.ofReal (‖partialChartMidx γ (ao.tildev a) y‖ ^ 2)
          ≤ ∑ _a : I_dim, ENNReal.ofReal K_row *
              ∑ η ∈ S_γ, ∑ b : I_dim,
                ∫⁻ y in U_in, ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => hint_a a
        _ = (D_dim : ENNReal) * (ENNReal.ofReal K_row *
              ∑ η ∈ S_γ, ∑ b : I_dim,
                ∫⁻ y in U_in, ENNReal.ofReal (‖partialTangentialMidx η (ao.tildev b) y‖ ^ 2)) := by
            simp [D_dim, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D_dim : ENNReal) * (ENNReal.ofReal K_row *
              ∑ _η ∈ S_γ, tangentialNormSq fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
            refine Finset.sum_le_sum fun η hη => step3 hjm ao η ?_
            exact (mem_tanMidxBall.mp hη).trans hsum_le
        _ = (D_dim : ENNReal) * (ENNReal.ofReal K_row *
              ((S_γ.card : ENNReal) *
                tangentialNormSq fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal K_const *
              tangentialNormSq fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) := by
            have hS_le : (S_γ.card : ENNReal) ≤ (N_tan : ENNReal) := by
              exact_mod_cast Finset.card_le_card hS_γ_sub
            have hK_eq : ENNReal.ofReal K_const =
                (D_dim : ENNReal) * (ENNReal.ofReal K_row * (N_tan : ENNReal)) := by
              rw [show K_const = (D_dim : ℝ) * (K_row * (N_tan : ℝ)) by ring,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hK_row_nn,
                ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
            rw [hK_eq]
            simp only [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_le zero_le) zero_le)
              zero_le
        _ ≤ ENNReal.ofReal (C_rec ^ 2) *
              tangentialNormSq fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hK_le_sq) zero_le
    constructor
    · calc (∑ a : I_dim, ∫⁻ y in U_in, ENNReal.ofReal (‖partialChartMidx γ (ao.tildev a) y‖ ^ 2)) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (C_rec ^ 2) *
              tangentialNormSq fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsum_a (by norm_num)
        _ = (ENNReal.ofReal (C_rec ^ 2)) ^ (1 / 2 : ℝ) *
              (tangentialNormSq fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v)) ^ (1 / 2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = ENNReal.ofReal C_rec *
              tangentialNorm fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) := by
            congr 1
            rw [ENNReal.ofReal_pow hC_rec_pos.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
    · calc ENNReal.ofReal C_rec *
            tangentialNorm fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v)
          ≤ ENNReal.ofReal C_rec * ENNReal.ofReal (constCamp ac * (σ ^ (m + 1))⁻¹ * ao.nuW) :=
            mul_le_mul_of_nonneg_left (amplification ac ao).2 zero_le
        _ = ENNReal.ofReal (C_rec * constCamp ac * (σ ^ (m + 1))⁻¹ * ao.nuW) := by
            rw [← ENNReal.ofReal_mul hC_rec_pos.le]
            ring_nf
  exact step4

end Catlin.C83.W9
