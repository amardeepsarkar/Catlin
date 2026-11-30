import Catlin.C87.W6a.GoodSet
import Catlin.Standard.AnalyticGeometry.AnalyticCover
import Catlin.Cited.CoveringPunctured
import Catlin.Cited.RiemannExtension
import Catlin.Cited.CauchyEstimates

set_option autoImplicit false

open scoped Topology
open Catlin

namespace Catlin.C87.W6

private theorem differentiableAt_cn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {F : E → Cn m} {w : E} :
    DifferentiableAt ℂ F w ↔ ∀ k : Fin m, DifferentiableAt ℂ (fun y => F y k) w := by
  constructor
  · intro hF k
    exact (EuclideanSpace.proj k : Cn m →L[ℂ] ℂ).differentiableAt.comp w hF
  · intro hcoord
    have hsum : F = fun y => ∑ k : Fin m, (F y k) • (Cn.e k : Cn m) := by
      funext y
      exact Cn.eq_sum_smul_e (F y)
    rw [hsum]
    exact DifferentiableAt.fun_sum fun k _ => (hcoord k).smul_const (Cn.e k)

private theorem joinTU_eq_combineCoords {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    joinTU (n := n) (q := q) t s u =
      combineCoords (joinTU (n := q) (q := q) t s 0) u := by
  have hcn : 1 ≤ q ∧ q ≤ n := ⟨hq_pos, hq_le⟩
  have hcq : 1 ≤ q ∧ q ≤ q := ⟨hq_pos, le_rfl⟩
  apply Cn.ext
  intro k
  rw [joinTU, dite_eq_left hcn, combineCoords, Cn.mk_apply, Cn.mk_apply]
  by_cases hkq : k.val < q
  · rw [dite_eq_left hkq, joinTU, dite_eq_left hcq, Cn.mk_apply]
    by_cases hk1 : k.val < q - 1
    · simp [hk1]
    · have hk2 : k.val = q - 1 := by omega
      simp [hk2]
  · rw [dite_eq_right hkq]
    have hk1 : ¬ k.val < q - 1 := by omega
    have hk2 : ¬ k.val = q - 1 := by omega
    simp [hk1, hk2]

private theorem joinTU_smul_left {q : ℕ} (hq_pos : 1 ≤ q) (t : Cn (q - 1)) (s : ℂ) :
    joinTU (n := q) (q := q) (s • t) s 0 = s • joinTU (n := q) (q := q) t 1 0 := by
  have hcond : 1 ≤ q ∧ q ≤ q := ⟨hq_pos, le_rfl⟩
  apply Cn.ext
  intro k
  have hL : joinTU (n := q) (q := q) (s • t) s 0 k =
      if hk1 : k.val < q - 1 then (s • t) ⟨k.val, hk1⟩
      else if k.val = q - 1 then s else 0 := by
    simp [joinTU, hcond]
  have hR : (s • joinTU (n := q) (q := q) t 1 0) k =
      s * (if hk1 : k.val < q - 1 then t ⟨k.val, hk1⟩
        else if k.val = q - 1 then 1 else 0) := by
    simp [joinTU, hcond]
  rw [hL, hR]
  split_ifs <;> simp

private theorem norm_joinTU_one_le {q : ℕ} (hq_pos : 1 ≤ q) (t : Cn (q - 1)) :
    ‖joinTU (n := q) (q := q) t 1 0‖ ≤ ‖t‖ + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hcond : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := ⟨hq_pos, le_rfl⟩
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have hsq : ‖joinTU (n := m + 1) (q := m + 1) t 1 0‖ ^ 2 = ‖t‖ ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hpref : (∑ i : Fin m, ‖joinTU (n := m + 1) (q := m + 1) t 1 0 i.castSucc‖ ^ 2) =
        ∑ i : Fin m, ‖t i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [joinTU, hcond, hsub]
    have hlast : ‖joinTU (n := m + 1) (q := m + 1) t 1 0 (Fin.last m)‖ ^ 2 = 1 := by
      simp [joinTU, hcond]
    rw [hpref, hlast]
    rfl
  have hle_sq : ‖joinTU (n := m + 1) (q := m + 1) t 1 0‖ ^ 2 ≤ (‖t‖ + 1) ^ 2 := by
    rw [hsq]
    nlinarith [norm_nonneg t]
  nlinarith [norm_nonneg (joinTU (n := m + 1) (q := m + 1) t 1 0), norm_nonneg t]

/-- [c87:aux:W6-sheets] Decomposition of `V_q` over the punctured cone `B = D × Δ*_{δ₀}` into finitely many disjoint holomorphic Puiseux-type sheets at `t⁰`. -/
theorem sheets {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n) {V : SetGerm0 n}
    (cd : CoverData n q V) (t₀ : Cn (q - 1)) {ε₀ δ₀ : ℝ}
    (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀)
    (hbase : ∀ t ∈ Metric.ball t₀ ε₀, ∀ s ∈ puncturedDisc δ₀,
      joinTU (n := q) (q := q) (s • t) s 0 ∈ cd.U' ∧
      cd.d (joinTU (n := q) (q := q) (s • t) s 0) ≠ 0) :
    let D : Set (Cn (q - 1)) := Metric.ball t₀ ε₀
    let B : Set (Cn (q - 1) × ℂ) := D ×ˢ puncturedDisc δ₀
    let ψ : Cn (q - 1) × ℂ → Cn q :=
      fun p => joinTU (n := q) (q := q) (p.2 • p.1) p.2 0
    let V_B : Set (Cn n) := cd.repVq ∩ {z : Cn n | projFirst q z ∈ ψ '' B}
    ∃ (K : ℕ) (E : Fin K → Set (Cn n)) (e : Fin K → ℕ)
      (h : Fin K → Cn (q - 1) → Cn (n - q))
      (r : Fin K → ℂ × Cn (q - 1) → Cn (n - q)),
      Pairwise (fun k₁ k₂ : Fin K => Disjoint (E k₁) (E k₂)) ∧
      V_B = ⋃ k : Fin K, E k ∧
      (∀ k : Fin K, 1 ≤ e k) ∧
      (∀ k : Fin K, DifferentiableOn ℂ (h k) D) ∧
      (∀ k : Fin K,
        DifferentiableOn ℂ (r k) (disc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D)) ∧
      (∀ k : Fin K,
        let G : ℂ × Cn (q - 1) → Cn n := fun p =>
          joinTU (n := n) (q := q) ((p.1 ^ e k) • p.2) (p.1 ^ e k)
            ((p.1 ^ e k) • h k p.2 + (p.1 ^ (e k + 1)) • r k p)
        Set.BijOn G (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) (E k)) := by
  intro D B ψ V_B
  have hcq : 1 ≤ q ∧ q ≤ q := ⟨hq_pos, le_rfl⟩
  let qLast : Fin q := ⟨q - 1, by omega⟩
  let ψ_inv : Cn q → Cn (q - 1) × ℂ := fun w =>
    (Cn.mk fun i : Fin (q - 1) => w ⟨i.val, by omega⟩ / w qLast, w qLast)
  -- Step 1: `ψ : B → ψ(B)` is a biholomorphism onto an open subset of `U' \ {d = 0}` with inverse `ψ_inv`.
  have hStep1 :
      IsOpen (ψ '' B) ∧
      (ψ '' B) ⊆ {w' ∈ cd.U' | cd.d w' ≠ 0} ∧
      Differentiable ℂ ψ ∧
      DifferentiableOn ℂ ψ_inv (ψ '' B) ∧
      (∀ p ∈ B, ψ_inv (ψ p) = p) ∧
      (∀ w ∈ ψ '' B, ψ (ψ_inv w) = w) ∧
      (∀ w ∈ ψ '' B, ψ_inv w ∈ B) := by
    have hψ_diff : Differentiable ℂ ψ := by
      intro p
      rw [differentiableAt_cn_iff]
      intro k
      have hcoord : (fun p' : Cn (q - 1) × ℂ => ψ p' k) =
          if hk1 : k.val < q - 1 then (fun p' => p'.2 * p'.1 ⟨k.val, hk1⟩)
          else if k.val = q - 1 then (fun p' => p'.2) else (fun _ => 0) := by
        funext p'
        change (joinTU (n := q) (q := q) (p'.2 • p'.1) p'.2 0) k = _
        rw [joinTU, dite_eq_left hcq, Cn.mk_apply]
        split_ifs <;> simp
      rw [hcoord]
      split_ifs with hk1 hk2
      · exact (differentiable_snd p).mul
          (((EuclideanSpace.proj (𝕜 := ℂ) (⟨k.val, hk1⟩ : Fin (q - 1))).differentiable.comp
            differentiable_fst) p)
      · exact differentiable_snd p
      · exact differentiable_const (0 : ℂ) p
    have hψ_qLast : ∀ p : Cn (q - 1) × ℂ, (ψ p) qLast = p.2 := by
      intro p
      have hlt : ¬ (qLast.val < q - 1) := by dsimp [qLast]; omega
      change (joinTU (n := q) (q := q) (p.2 • p.1) p.2 0) qLast = p.2
      rw [joinTU, dite_eq_left hcq, Cn.mk_apply, dite_eq_right hlt, dite_eq_left rfl]
    have hψ_left : ∀ p ∈ B, ψ_inv (ψ p) = p := by
      rintro ⟨t, s⟩ ⟨ht, hs⟩
      have hs_ne : s ≠ 0 := hs.2
      apply Prod.ext
      · apply Cn.ext
        intro i
        have hi : i.val < q - 1 := i.isLt
        have hnum : (ψ (t, s)) ⟨i.val, by omega⟩ = s * t i := by
          simp [ψ, joinTU, hcq, hi]
        change (ψ (t, s)) ⟨i.val, by omega⟩ / (ψ (t, s)) qLast = t i
        rw [hnum, hψ_qLast (t, s), mul_div_cancel_left₀ _ hs_ne]
      · exact hψ_qLast (t, s)
    have hψ_right_ne : ∀ w : Cn q, w qLast ≠ 0 → ψ (ψ_inv w) = w := by
      intro w hw
      apply Cn.ext
      intro k
      change (joinTU (n := q) (q := q) ((ψ_inv w).2 • (ψ_inv w).1) (ψ_inv w).2 0) k = w k
      rw [joinTU, dite_eq_left hcq, Cn.mk_apply]
      by_cases hk1 : k.val < q - 1
      · rw [dite_eq_left hk1]
        change w qLast * (w ⟨k.val, by omega⟩ / w qLast) = w k
        exact mul_div_cancel₀ (w ⟨k.val, by omega⟩) hw
      · rw [dite_eq_right hk1]
        have hk2 : k.val = q - 1 := by have := k.isLt; omega
        rw [dite_eq_left hk2]
        exact congrArg w (Fin.ext hk2.symm)
    have hψ_mem_ne : ∀ w ∈ ψ '' B, w qLast ≠ 0 := by
      rintro w ⟨p, hp, rfl⟩
      rw [hψ_qLast p]
      exact hp.2.2
    have hψ_right : ∀ w ∈ ψ '' B, ψ (ψ_inv w) = w :=
      fun w hw => hψ_right_ne w (hψ_mem_ne w hw)
    have hψ_mem_B : ∀ w ∈ ψ '' B, ψ_inv w ∈ B := by
      rintro w ⟨p, hp, rfl⟩
      rw [hψ_left p hp]
      exact hp
    have hψB_eq : ψ '' B = {w : Cn q | w qLast ≠ 0} ∩ ψ_inv ⁻¹' B := by
      ext w
      constructor
      · intro hw
        exact ⟨hψ_mem_ne w hw, hψ_mem_B w hw⟩
      · rintro ⟨hw_ne, hw_B⟩
        exact ⟨ψ_inv w, hw_B, hψ_right_ne w hw_ne⟩
    have hψ_inv_diff_dom : DifferentiableOn ℂ ψ_inv {w : Cn q | w qLast ≠ 0} := by
      intro w hw
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.prodMk ?_ ?_
      · rw [differentiableAt_cn_iff]
        intro i
        have hnum : DifferentiableAt ℂ (fun y : Cn q => y ⟨i.val, by omega⟩) w :=
          (EuclideanSpace.proj (⟨i.val, by omega⟩ : Fin q) : Cn q →L[ℂ] ℂ).differentiableAt
        have hden : DifferentiableAt ℂ (fun y : Cn q => y qLast) w :=
          (EuclideanSpace.proj qLast : Cn q →L[ℂ] ℂ).differentiableAt
        simpa only [Cn.mk_apply, div_eq_mul_inv] using hnum.fun_mul (hden.fun_inv hw)
      · exact (EuclideanSpace.proj qLast : Cn q →L[ℂ] ℂ).differentiableAt
    have hOpen_ne : IsOpen ({w : Cn q | w qLast ≠ 0} : Set (Cn q)) :=
      (isClosed_singleton.preimage (EuclideanSpace.proj (𝕜 := ℂ) qLast).continuous).isOpen_compl
    have hOpen_B : IsOpen B := Metric.isOpen_ball.prod (isOpen_puncturedDisc δ₀)
    have hOpen_ψB : IsOpen (ψ '' B) := by
      rw [hψB_eq]
      exact hψ_inv_diff_dom.continuousOn.isOpen_inter_preimage hOpen_ne hOpen_B
    have hsub_reg : (ψ '' B) ⊆ {w' ∈ cd.U' | cd.d w' ≠ 0} := by
      rintro w ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact hbase t ht s hs
    refine ⟨hOpen_ψB, hsub_reg, hψ_diff, hψ_inv_diff_dom.mono (fun w hw => hψ_mem_ne w hw),
      hψ_left, hψ_right, hψ_mem_B⟩
  let eψ : B ≃ₜ (ψ '' B) :=
    { toFun := fun p => ⟨ψ p.1, Set.mem_image_of_mem ψ p.2⟩
      invFun := fun w => ⟨ψ_inv w.1, hStep1.2.2.2.2.2.2 w.1 w.2⟩
      left_inv := fun p => Subtype.ext (hStep1.2.2.2.2.1 p.1 p.2)
      right_inv := fun w => Subtype.ext (hStep1.2.2.2.2.2.1 w.1 w.2)
      continuous_toFun :=
        (hStep1.2.2.1.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (hStep1.2.2.2.1.continuousOn.comp_continuous continuous_subtype_val
          (fun w => w.2)).subtype_mk _ }
  -- Step 2: `π : V_B → ψ(B)` and `p := ψ⁻¹ ∘ π : V_B → B` are `μ`-sheeted covering maps.
  let π_B : V_B → (ψ '' B) := fun x => ⟨projFirst q x.1, x.2.2⟩
  let p_B : V_B → B := fun x => eψ.symm (π_B x)
  have hStep2 :
      IsCoveringMap p_B ∧
      ∀ b : B, (p_B ⁻¹' {b}).Finite ∧ Nat.card (p_B ⁻¹' {b}) = cd.μ := by
    have hGraphs_cont :
        ∀ w' ∈ cd.U', cd.d w' ≠ 0 →
          ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ cd.U' \ {u : Cn q | cd.d u = 0} ∧
            ∃ g : Fin cd.μ → Cn q → Cn (n - q),
              (∀ l : Fin cd.μ, ContinuousOn (g l) N) ∧
              (∀ l : Fin cd.μ, ∀ u ∈ N, g l u ∈ cd.U'') ∧
              (∀ l₁ l₂ : Fin cd.μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
              cd.repVq ∩ cylinderSet N cd.U'' =
                ⋃ l : Fin cd.μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z} := by
      intro w' hw' hd'
      obtain ⟨N, hNo, hw'N, hNsub, g, hg_diff, hg_mem, hg_inj, hrep⟩ :=
        cd.local_graphs w' hw' hd'
      exact ⟨N, hNo, hw'N, hNsub, g, fun l => (hg_diff l).continuousOn, hg_mem, hg_inj, hrep⟩
    have hπ_cov :=
      Standard.AnalyticGeometry.AnalyticCover.localGraphs_isCoveringMap_restrict
        hq_le (isOpen_polydisc cd.r') (isOpen_polydisc cd.r'')
        cd.isAnalytic_repVq.2.1 cd.holo_d.continuousOn hGraphs_cont hStep1.2.1
    have hp_cov : IsCoveringMap p_B := hπ_cov.1.homeomorph_comp eψ.symm
    refine ⟨hp_cov, fun b => ?_⟩
    have hpre_eq : p_B ⁻¹' {b} = π_B ⁻¹' {eψ b} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, p_B]
      exact eψ.symm_apply_eq
    rw [hpre_eq]
    obtain ⟨heq⟩ := hπ_cov.2.1 (eψ b)
    have hfin : (π_B ⁻¹' {eψ b}).Finite := Set.finite_coe_iff.mp (Finite.of_equiv (Fin cd.μ) heq.symm)
    exact ⟨hfin, hπ_cov.2.2 (eψ b)⟩
  -- Steps 3 & 4: Decomposition of `V_B` into connected components `E_k` and covering parametrization `G₀ k`.
  obtain ⟨K, E, e, Θ, G₀, hdisjE, hcovE, hEc, he_pos, _, hG₀⟩ :=
    Catlin.Cited.coveringPunctured_sheets hε₀ hδ₀ cd.μ hStep2.1 hStep2.2
  have hStep3 :
      Pairwise (fun k₁ k₂ : Fin K => Disjoint (E k₁) (E k₂)) ∧
      V_B = ⋃ k : Fin K, E k ∧
      (∀ k : Fin K, E k ⊆ V_B ∧ IsConnected (E k)) ∧
      (∀ k : Fin K, 1 ≤ e k) :=
    ⟨hdisjE, hcovE, fun k => ⟨(hEc k).1, (hEc k).2.2⟩, he_pos⟩
  have hStep4 :
      ∀ k : Fin K,
        ContinuousOn (G₀ k) (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) ∧
        Set.BijOn (G₀ k) (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) (E k) ∧
        (∀ (ζ : ℂ) (hζ : ζ ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))))
            (t : Cn (q - 1)) (ht : t ∈ D),
          G₀ k (ζ, t) ∈ V_B ∧
          projFirst q (G₀ k (ζ, t)) =
            joinTU (n := q) (q := q) ((ζ ^ e k) • t) (ζ ^ e k) 0) := by
    intro k
    refine ⟨(hG₀ k).1, (hG₀ k).2.1, fun ζ hζ t ht => ?_⟩
    obtain ⟨_, hVmem, hpval⟩ := (hG₀ k).2.2 ζ hζ t ht
    refine ⟨hVmem, ?_⟩
    have hsub : p_B ⟨G₀ k (ζ, t), hVmem⟩ = ⟨(t, ζ ^ e k), by
        have h1 : (p_B ⟨G₀ k (ζ, t), hVmem⟩).1 = (t, ζ ^ e k) := hpval
        rw [← h1]
        exact (p_B ⟨G₀ k (ζ, t), hVmem⟩).2⟩ := Subtype.ext hpval
    have heψ_eq := congrArg (fun y : B => (eψ y).1) hsub
    have hL : (eψ (p_B ⟨G₀ k (ζ, t), hVmem⟩)).1 = projFirst q (G₀ k (ζ, t)) := by
      change (eψ (eψ.symm (π_B ⟨G₀ k (ζ, t), hVmem⟩))).1 = _
      rw [eψ.apply_symm_apply]
    rw [hL] at heψ_eq
    exact heψ_eq
  -- Step 5: Holomorphy of `G₀ k` on `puncturedDisc (δ₀ ^ (1 / e k)) ×ˢ D`.
  have hStep5 :
      ∀ k : Fin K,
        DifferentiableOn ℂ (G₀ k) (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) := by
    intro k
    let Rk : ℝ := δ₀ ^ ((1 : ℝ) / (e k : ℝ))
    let Sk : Set (ℂ × Cn (q - 1)) := puncturedDisc Rk ×ˢ D
    have hSk_open : IsOpen Sk := (isOpen_puncturedDisc Rk).prod Metric.isOpen_ball
    let U'_reg : Set (Cn q) := {w' ∈ cd.U' | cd.d w' ≠ 0}
    let V_reg : Set (Cn n) := {z ∈ cd.repVq | projFirst q z ∈ U'_reg}
    have hV_B_sub_reg : V_B ⊆ V_reg := by
      intro z hz
      exact ⟨hz.1, hStep1.2.1 hz.2⟩
    intro p₁ hp₁
    refine DifferentiableAt.differentiableWithinAt ?_
    let z₁ : Cn n := G₀ k p₁
    have hz₁_VB : z₁ ∈ V_B := (hStep4 k).2.2 p₁.1 hp₁.1 p₁.2 hp₁.2 |>.1
    have hz₁_reg : z₁ ∈ V_reg := hV_B_sub_reg hz₁_VB
    obtain ⟨_, _, W, O, W'', φ, ϕ, hW_open, hz₁_W, _, _, hO_open, hproj_z₁_O, _,
        _, _, _, _, _, hφ_diff, _, _, _, _, _, hright⟩ :=
      Standard.AnalyticGeometry.AnalyticCover.localGraphs_localBiholomorph
        hq_le (isOpen_polydisc cd.r') (isOpen_polydisc cd.r'')
        cd.isAnalytic_repVq.2.1 cd.holo_d.continuousOn cd.local_graphs z₁ hz₁_reg
    let α : ℂ × Cn (q - 1) → Cn q := fun p => ψ (p.2, p.1 ^ e k)
    have hα_diff : Differentiable ℂ α :=
      hStep1.2.2.1.comp (differentiable_snd.prodMk (differentiable_fst.pow (e k)))
    have hα_p₁ : α p₁ = projFirst q z₁ := by
      dsimp [α, z₁]
      exact ((hStep4 k).2.2 p₁.1 hp₁.1 p₁.2 hp₁.2).2.symm
    have hφα_diff : DifferentiableAt ℂ (φ ∘ α) p₁ := by
      refine DifferentiableAt.comp p₁ ?_ (hα_diff p₁)
      rw [hα_p₁]
      exact hφ_diff.differentiableAt (hO_open.mem_nhds hproj_z₁_O)
    have hG₀_cont : ContinuousAt (G₀ k) p₁ :=
      (hStep4 k).1.continuousAt (hSk_open.mem_nhds hp₁)
    have hev : G₀ k =ᶠ[𝓝 p₁] (φ ∘ α) := by
      have hpre_W : G₀ k ⁻¹' W ∈ 𝓝 p₁ := hG₀_cont.preimage_mem_nhds (hW_open.mem_nhds hz₁_W)
      have hSk_nhds : Sk ∈ 𝓝 p₁ := hSk_open.mem_nhds hp₁
      filter_upwards [hSk_nhds, hpre_W] with p hp_Sk hp_W
      obtain ⟨hp_VB, hp_proj⟩ := (hStep4 k).2.2 p.1 hp_Sk.1 p.2 hp_Sk.2
      have hp_reg : G₀ k p ∈ V_reg ∩ W := ⟨hV_B_sub_reg hp_VB, hp_W⟩
      have h1 : φ (projFirst q (G₀ k p)) = G₀ k p := hright (G₀ k p) hp_reg
      have h2 : projFirst q (G₀ k p) = α p := hp_proj
      exact h1.symm.trans (congrArg φ h2)
    exact hφα_diff.congr_of_eventuallyEq hev
  -- Step 6: `g₀ k := projRest q ∘ G₀ k` is holomorphic and bounded on `Δ*_{R_k} × D`, so extends holomorphically to `Δ_{R_k} × D`.
  let g₀ : Fin K → ℂ × Cn (q - 1) → Cn (n - q) := fun k p => projRest q (G₀ k p)
  have hStep6 :
      ∀ k : Fin K, ∃ g_k : ℂ × Cn (q - 1) → Cn (n - q),
        DifferentiableOn ℂ g_k (disc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) ∧
        (∀ ζ ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))), ∀ t ∈ D,
          g_k (ζ, t) = g₀ k (ζ, t)) := by
    intro k
    let Rk : ℝ := δ₀ ^ ((1 : ℝ) / (e k : ℝ))
    have hg₀_diff : DifferentiableOn ℂ (g₀ k) ((Metric.ball (0 : ℂ) Rk \ {0}) ×ˢ D) :=
      (projRest q).differentiable.comp_differentiableOn (hStep5 k)
    have hbdd : ∃ C : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) Rk \ {0}, ∀ t ∈ D, ‖g₀ k (ζ, t)‖ ≤ C := by
      refine ⟨cd.ρ_c, fun ζ hζ t ht => ?_⟩
      have hz_VB : G₀ k (ζ, t) ∈ V_B := ((hStep4 k).2.2 ζ hζ t ht).1
      have hz_ball : G₀ k (ζ, t) ∈ Metric.ball (0 : Cn n) cd.ρ_c :=
        cd.cyl_subset_ball (cd.isAnalytic_repVq.2.1 hz_VB.1)
      calc ‖g₀ k (ζ, t)‖ = ‖projRest q (G₀ k (ζ, t))‖ := rfl
        _ ≤ ‖G₀ k (ζ, t)‖ :=
          Standard.AnalyticGeometry.AnalyticCover.norm_projRest_le hq_le (G₀ k (ζ, t))
        _ ≤ cd.ρ_c := (mem_ball_zero_iff.mp hz_ball).le
    obtain ⟨g_k, hg_diff, hg_eq, _⟩ :=
      Catlin.Cited.riemannExtension Metric.isOpen_ball hg₀_diff hbdd
    exact ⟨g_k, hg_diff, hg_eq⟩
  choose g hg_diff hg_eq using hStep6
  -- Step 7: Cone estimate `‖g k (ζ, t)‖ ≤ C_c * K_c * ‖ζ‖ ^ (e k)` on `Δ*_{R_k} × D`.
  let K_c : ℝ := ‖t₀‖ + ε₀ + 1
  have hStep7 :
      ∀ k : Fin K, ∀ ζ ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))), ∀ t ∈ D,
        ‖g k (ζ, t)‖ ≤ (cd.C_c * K_c) * ‖ζ‖ ^ (e k) := by
    intro k ζ hζ t ht
    have hz_VB : G₀ k (ζ, t) ∈ V_B := ((hStep4 k).2.2 ζ hζ t ht).1
    have hz_ball : G₀ k (ζ, t) ∈ Metric.ball (0 : Cn n) cd.ρ_c :=
      cd.cyl_subset_ball (cd.isAnalytic_repVq.2.1 hz_VB.1)
    have hcone : ‖projRest q (G₀ k (ζ, t))‖ ≤ cd.C_c * ‖projFirst q (G₀ k (ζ, t))‖ :=
      cd.cone_est (G₀ k (ζ, t)) ⟨hz_VB.1, hz_ball⟩
    have hproj : projFirst q (G₀ k (ζ, t)) =
        (ζ ^ e k) • joinTU (n := q) (q := q) t 1 0 := by
      rw [((hStep4 k).2.2 ζ hζ t ht).2, joinTU_smul_left hq_pos t (ζ ^ e k)]
    have ht_le : ‖t‖ ≤ ‖t₀‖ + ε₀ := by
      have h1 : ‖t - t₀‖ < ε₀ := mem_ball_iff_norm.mp ht
      have h2 := norm_add_le (t - t₀) t₀
      rw [sub_add_cancel] at h2
      linarith
    have hjoin_le : ‖joinTU (n := q) (q := q) t 1 0‖ ≤ K_c :=
      (norm_joinTU_one_le hq_pos t).trans (by dsimp [K_c]; linarith)
    have hpf_le : ‖projFirst q (G₀ k (ζ, t))‖ ≤ K_c * ‖ζ‖ ^ (e k) := by
      rw [hproj, norm_smul, norm_pow]
      calc ‖ζ‖ ^ (e k) * ‖joinTU (n := q) (q := q) t 1 0‖
          ≤ ‖ζ‖ ^ (e k) * K_c := mul_le_mul_of_nonneg_left hjoin_le (pow_nonneg (norm_nonneg ζ) _)
        _ = K_c * ‖ζ‖ ^ (e k) := mul_comm _ _
    rw [hg_eq k ζ hζ t ht]
    calc ‖g₀ k (ζ, t)‖ = ‖projRest q (G₀ k (ζ, t))‖ := rfl
      _ ≤ cd.C_c * ‖projFirst q (G₀ k (ζ, t))‖ := hcone
      _ ≤ cd.C_c * (K_c * ‖ζ‖ ^ (e k)) := mul_le_mul_of_nonneg_left hpf_le cd.hC_pos.le
      _ = (cd.C_c * K_c) * ‖ζ‖ ^ (e k) := by ring
  -- Step 8: Taylor coefficients `c_j(t)` are holomorphic on `D`, and `c_j ≡ 0` for `j < e k` by Cauchy estimates.
  let c : Fin K → ℕ → Cn (q - 1) → Cn (n - q) := fun k j t =>
    (j.factorial : ℂ)⁻¹ • iteratedDeriv j (fun ζ : ℂ => g k (ζ, t)) 0
  have hStep8 :
      (∀ k : Fin K, ∀ j : ℕ, DifferentiableOn ℂ (c k j) D) ∧
      (∀ k : Fin K, ∀ t ∈ D, ∀ j < e k,
        iteratedDeriv j (fun ζ : ℂ => g k (ζ, t)) 0 = 0) := by
    refine ⟨?_, ?_⟩
    · intro k j
      exact Catlin.Cited.riemannExtension_taylorCoeff_differentiableOn
        Metric.isOpen_ball (Real.rpow_pos_of_pos hδ₀ _) (hg_diff k) j
    · intro k t ht j hj
      let Rk : ℝ := δ₀ ^ ((1 : ℝ) / (e k : ℝ))
      have hRk : 0 < Rk := Real.rpow_pos_of_pos hδ₀ _
      have hslice : DifferentiableOn ℂ (fun ζ : ℂ => g k (ζ, t)) (Metric.ball (0 : ℂ) Rk) :=
        (hg_diff k).comp (differentiable_id.prodMk (differentiable_const t)).differentiableOn
          fun ζ hζ => ⟨hζ, ht⟩
      have hbd : ∀ ζ ∈ Metric.ball (0 : ℂ) Rk,
          ‖g k (ζ, t)‖ ≤ (cd.C_c * K_c) * ‖ζ - 0‖ ^ (e k) := by
        intro ζ hζ
        by_cases hζ0 : ζ = 0
        · subst hζ0
          have he_ne : e k ≠ 0 := by have := hStep3.2.2.2 k; omega
          have ht1 : Filter.Tendsto (fun w : ℂ => ‖g k (w, t)‖) (𝓝[≠] (0 : ℂ))
              (𝓝 ‖g k (0, t)‖) :=
            (hslice.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hRk)).norm.tendsto.mono_left
              nhdsWithin_le_nhds
          have hlim0 : Filter.Tendsto (fun w : ℂ => (cd.C_c * K_c) * ‖w‖ ^ (e k))
              (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
            have ht0 : Filter.Tendsto (fun w : ℂ => (cd.C_c * K_c) * ‖w‖ ^ (e k))
                (𝓝 (0 : ℂ)) (𝓝 ((cd.C_c * K_c) * ‖(0 : ℂ)‖ ^ (e k))) :=
              tendsto_const_nhds.mul ((continuous_norm.tendsto (0 : ℂ)).pow (e k))
            simpa [norm_zero, zero_pow he_ne] using ht0.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), ‖g k (w, t)‖ ≤ (cd.C_c * K_c) * ‖w‖ ^ (e k) := by
            rw [eventually_nhdsWithin_iff]
            filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hRk] with w hw hne
            exact hStep7 k w ⟨hw, hne⟩ t ht
          have h0le : ‖g k (0, t)‖ ≤ 0 := le_of_tendsto_of_tendsto ht1 hlim0 hev
          have h0eq : ‖g k (0, t)‖ = 0 := le_antisymm h0le (norm_nonneg _)
          simp [h0eq, zero_pow he_ne]
        · simpa only [sub_zero] using hStep7 k ζ ⟨hζ, hζ0⟩ t ht
      exact Catlin.Cited.cauchyEstimates_iteratedDeriv_eq_zero_of_pow hRk hslice hbd hj
  -- Step 9: Define `h k := c k (e k)` and factor out `ζ ^ (e k + 1) * r k (ζ, t)`.
  let h : Fin K → Cn (q - 1) → Cn (n - q) := fun k => c k (e k)
  have hStep9 :
      ∀ k : Fin K,
        DifferentiableOn ℂ (h k) D ∧
        ∃ r_k : ℂ × Cn (q - 1) → Cn (n - q),
          DifferentiableOn ℂ r_k (disc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) ∧
          ∀ ζ ∈ disc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))), ∀ t ∈ D,
            g k (ζ, t) = (ζ ^ e k) • h k t + (ζ ^ (e k + 1)) • r_k (ζ, t) := by
    intro k
    exact Catlin.Cited.riemannExtension_pow_succ_factor
      Metric.isOpen_ball (Real.rpow_pos_of_pos hδ₀ _) (hg_diff k) (e k) (hStep8.2 k)
  choose r hr_diff hr_eq using fun k => (hStep9 k).2
  -- Step 10: Assemble `G k` and verify `BijOn G k (puncturedDisc (δ₀ ^ (1 / e k)) ×ˢ D) (E k)`.
  have hStep10 :
      ∀ k : Fin K,
        let G : ℂ × Cn (q - 1) → Cn n := fun p =>
          joinTU (n := n) (q := q) ((p.1 ^ e k) • p.2) (p.1 ^ e k)
            ((p.1 ^ e k) • h k p.2 + (p.1 ^ (e k + 1)) • r k p)
        Set.BijOn G (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) (E k) := by
    intro k G
    have hEq : Set.EqOn G (G₀ k) (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D) := by
      rintro ⟨ζ, t⟩ ⟨hζ, ht⟩
      have hpf : projFirst q (G₀ k (ζ, t)) =
          joinTU (n := q) (q := q) ((ζ ^ e k) • t) (ζ ^ e k) 0 :=
        ((hStep4 k).2.2 ζ hζ t ht).2
      have hpr : projRest q (G₀ k (ζ, t)) =
          (ζ ^ e k) • h k t + (ζ ^ (e k + 1)) • r k (ζ, t) := by
        change g₀ k (ζ, t) = _
        rw [← hg_eq k ζ hζ t ht]
        exact hr_eq k ζ hζ.1 t ht
      calc G (ζ, t)
          = combineCoords (joinTU (n := q) (q := q) ((ζ ^ e k) • t) (ζ ^ e k) 0)
              ((ζ ^ e k) • h k t + (ζ ^ (e k + 1)) • r k (ζ, t)) :=
            joinTU_eq_combineCoords hq_pos hq_le _ _ _
        _ = combineCoords (projFirst q (G₀ k (ζ, t))) (projRest q (G₀ k (ζ, t))) := by
            rw [hpf, hpr]
        _ = G₀ k (ζ, t) := combineCoords_proj (G₀ k (ζ, t))
    exact (hStep4 k).2.1.congr hEq.symm
  exact ⟨K, E, e, h, r, hStep3.1, hStep3.2.1, hStep3.2.2.2,
    fun k => (hStep9 k).1, hr_diff, hStep10⟩

end Catlin.C87.W6
