import Catlin.C87.W6a.GoodSet
import Catlin.C87.W6a.ConeEstimate
import Catlin.C87.W6a.BaseCone
import Catlin.C87.W6a.Sheets
import Catlin.C87.W6a.LocalSlice
import Catlin.C87.W6a.Exclusion
import Catlin.Cited.AnalyticCover
import Catlin.Cited.AnalyticGerms
import Catlin.Cited.TangentCone
import Catlin.Cited.CurveGerm
import Catlin.C87.W6d.Thm37Setting

set_option autoImplicit false

open Catlin

namespace Catlin.C87

section Prop31Helpers

open scoped Topology

private noncomputable def joinTUCLM (n q : ℕ) :
    Cn (q - 1) × ℂ × Cn (n - q) →L[ℂ] Cn n :=
  { toLinearMap :=
      { toFun := fun p => W6.joinTU (n := n) (q := q) p.1 p.2.1 p.2.2
        map_add' := fun p₁ p₂ => by
          by_cases hcond : 1 ≤ q ∧ q ≤ n
          · apply Cn.ext
            intro k
            simp only [W6.joinTU, dite_eq_left hcond, Cn.mk_apply, Prod.fst_add, Prod.snd_add,
              PiLp.add_apply]
            split_ifs <;> simp
          · simp [W6.joinTU, hcond]
        map_smul' := fun c p => by
          by_cases hcond : 1 ≤ q ∧ q ≤ n
          · apply Cn.ext
            intro k
            simp only [W6.joinTU, dite_eq_left hcond, Cn.mk_apply, Prod.smul_fst, Prod.smul_snd,
              PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp
          · simp [W6.joinTU, hcond] }
    cont := by
      by_cases hcond : 1 ≤ q ∧ q ≤ n
      · have heq : (fun p : Cn (q - 1) × ℂ × Cn (n - q) =>
            W6.joinTU (n := n) (q := q) p.1 p.2.1 p.2.2) =
            WithLp.toLp 2 ∘ fun p : Cn (q - 1) × ℂ × Cn (n - q) =>
              fun k : Fin n =>
                if hk1 : k.val < q - 1 then p.1 ⟨k.val, hk1⟩
                else if hk2 : k.val = q - 1 then p.2.1
                else p.2.2 ⟨k.val - q, by omega⟩ := by
          funext p
          apply Cn.ext
          intro k
          rw [W6.joinTU, dite_eq_left hcond]
          rfl
        rw [heq]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp (continuous_pi fun k => ?_)
        split_ifs with hk1 hk2
        · exact ((PiLp.continuous_apply 2 (fun _ : Fin (q - 1) => ℂ) ⟨k.val, hk1⟩).comp
            continuous_fst)
        · exact continuous_fst.comp continuous_snd
        · exact ((PiLp.continuous_apply 2 (fun _ : Fin (n - q) => ℂ)
            ⟨k.val - q, by omega⟩).comp (continuous_snd.comp continuous_snd))
      · have heq : (fun p : Cn (q - 1) × ℂ × Cn (n - q) =>
            W6.joinTU (n := n) (q := q) p.1 p.2.1 p.2.2) = fun _ => 0 := by
          funext p
          simp [W6.joinTU, hcond]
        rw [heq]
        exact continuous_const }

private theorem joinTUCLM_apply (n q : ℕ) (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    joinTUCLM n q (t, s, u) = W6.joinTU (n := n) (q := q) t s u := rfl

private theorem smul_joinTU (n q : ℕ) (c : ℂ) (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    c • W6.joinTU (n := n) (q := q) t s u =
      W6.joinTU (n := n) (q := q) (c • t) (c * s) (c • u) := by
  simpa [joinTUCLM_apply] using ((joinTUCLM n q).map_smul c (t, s, u)).symm

private theorem coverData_nonempty {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : W6.SetGerm0 n} (hV : V.IsVarietyGerm q) (hadm : W6.admissibleCoords q V) :
    Nonempty (W6.CoverData n q V) := by
  have hPure : (V.purePart q).IsPureVarietyGerm q :=
    (Cited.analyticGerms_purePart_lowerPart hV).2.1
  have hS : W6.SetGerm.ofSet (V.purePart q).rep = V.purePart q :=
    W6.SetGerm.ofSet_rep (V.purePart q)
  have hker : LinearMap.ker (W6.projFirst q (n := n)).toLinearMap = W6.coordKernelLq n q := rfl
  obtain ⟨C_c, ρ, hC, hρ, hEst, _, _⟩ :=
    (W6.coneEstimate.{0} (n := n)).2.2.2.1 hS (W6.coordKernelLq n q)
      (W6.projFirst q (n := n)).toLinearMap hker hadm
  exact Cited.analyticCover_coverData_of_normBound hq_pos hq_le hPure hS hρ hC hEst

private theorem tildeD_one_ne_zero {n : ℕ} {V : W6.SetGerm0 n} (cd : W6.CoverData n 1 V) :
    W6.tildeD cd.d (W6.joinTU (n := 1) (q := 1) 0 1 0) ≠ 0 := by
  have hpolydisc : W6.polydisc cd.r' = Metric.ball (0 : Cn 1) (cd.r' 0) := by
    ext w
    change (∀ i : Fin 1, ‖w i‖ < cd.r' i) ↔ dist w 0 < cd.r' 0
    rw [dist_zero_right]
    have hnorm : ‖w‖ = ‖w 0‖ := by
      have hsq : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      nlinarith [norm_nonneg w, norm_nonneg (w 0)]
    rw [hnorm]
    exact ⟨fun h => h 0, fun h i => by simpa [Fin.eq_zero i] using h⟩
  have hex : ∃ m : ℕ, W6.homogTaylorPoly m cd.d ≠ 0 := by
    by_contra hall
    push Not at hall
    let g : Cn 1 → Cn 1 := fun x => Cn.mk fun _ : Fin 1 => cd.d x
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : Cn 1) (cd.r' 0)) := by
      intro x hx
      have hdx : DifferentiableAt ℂ cd.d x :=
        cd.holo_d.differentiableAt ((W6.isOpen_polydisc cd.r').mem_nhds (hpolydisc ▸ hx))
      refine (differentiableAt_complex_cn_iff.mpr ?_).differentiableWithinAt
      intro _
      exact hdx
    have hhom_zero : ∀ (m : ℕ) (x : Cn 1), holoHomogMap m g 0 x = 0 := by
      intro m x
      apply Cn.ext
      intro i
      have hset : W6.homogMidxFinset 1 m = Standard.Calculus.midxEq (Fin 1) m := by
        ext α
        simp [W6.mem_homogMidxFinset, Standard.Calculus.mem_midxEq]
      have heq : holoHomogPoly m (fun y => g y i) 0 = W6.homogTaylorPoly m cd.d := by
        unfold holoHomogPoly W6.homogTaylorPoly
        rw [hset]
      simp [holoHomogMap, heq, hall m, Poly.toFn, Poly.zeval]
    obtain ⟨w', hw'_mem, hw'_ne⟩ := cd.d_not_ident_zero
    have hw'_ball : w' ∈ Metric.ball (0 : Cn 1) (cd.r' 0) := hpolydisc ▸ hw'_mem
    have hs := hasSum_holoHomogMap_of_ball hg_diff hw'_ball
    simp only [sub_zero, hhom_zero] at hs
    have hgw' : g w' = 0 := hs.unique hasSum_zero
    exact hw'_ne (by simpa [g] using congrArg (fun v : Cn 1 => v 0) hgw')
  have hinit_ne : W6.initialTaylorPoly cd.d ≠ 0 := Nat.sInf_mem hex
  let m : ℕ := W6.initialTaylorDeg cd.d
  let α₀ : Fin 1 → ℕ := fun _ => m
  have hfinset : W6.homogMidxFinset 1 m = {α₀} := by
    ext α
    rw [W6.mem_homogMidxFinset, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      rw [Fin.eq_zero i]
      simpa [midxAbs, Fin.sum_univ_one] using h
    · rintro rfl
      simp [midxAbs, α₀]
  let c : ℂ := wirt α₀ 0 cd.d 0 / (midxFact α₀ : ℂ)
  have hinit_eq : W6.initialTaylorPoly cd.d = MvPolynomial.C c * Poly.zmono α₀ 0 := by
    simp [W6.initialTaylorPoly, W6.homogTaylorPoly, m, hfinset, c]
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hinit_ne
    rw [hinit_eq, hc0, map_zero, zero_mul]
  have hw1 : ∀ j : Fin 1, W6.joinTU (n := 1) (q := 1) 0 1 0 j = 1 := by
    intro j
    rw [Fin.eq_zero j]
    simp [W6.joinTU]
  have hval : W6.tildeD cd.d (W6.joinTU (n := 1) (q := 1) 0 1 0) = c := by
    rw [W6.tildeD, hinit_eq]
    simp only [Poly.toFn, Poly.zeval, Poly.zmono, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_monomial, Finsupp.prod, one_mul]
    have hprod : (∏ i ∈ (Poly.biIdx α₀ 0).support,
        Sum.elim (fun j => W6.joinTU (n := 1) (q := 1) 0 1 0 j)
          (fun j => starRingEnd ℂ (W6.joinTU (n := 1) (q := 1) 0 1 0 j)) i ^
          (Poly.biIdx α₀ 0) i) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      rcases i with j | j
      · simp [hw1 j]
      · simp [hw1 j]
    rw [hprod, mul_one]
  rwa [hval]

private theorem prop31_chart_one {n : ℕ} (hn : 1 ≤ n)
    {V : W6.SetGerm0 n} (hV : V.IsVarietyGerm 1) (hadm : W6.admissibleCoords 1 V)
    (cd : W6.CoverData n 1 V) {A_V : Set (Cn (W6.Nq n 1))}
    (hA_sub : A_V ⊆ W6.goodSet V cd) (hA_open : IsOpen A_V)
    (a₀ : Cn (W6.Nq n 1)) (ha₀ : a₀ ∈ A_V) :
    ∃ C : W6.Prop31Chart n 1 V,
      C.a₀ = a₀ ∧
      Metric.ball a₀ C.σ ⊆ A_V ∧
      (∀ a ∈ Metric.ball a₀ C.σ, ∀ k : Fin C.P,
        W6.ord (fun ζ : ℂ => C.γ k (ζ, a)) = (C.e k : ℕ∞)) ∧
      (∀ k : Fin C.P,
        ∃ (δ₀ : ℝ) (h_s : Cn (n - 1)) (r_s : ℂ → Cn (n - 1)),
          0 < δ₀ ∧
          C.ϱ k ≤ δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)) ∧
          DifferentiableOn ℂ r_s
            (W6.disc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)))) ∧
          (let G : ℂ → Cn n := fun ζ =>
             W6.joinTU (n := n) (q := 1) 0 (ζ ^ C.e k)
               ((ζ ^ C.e k) • h_s + (ζ ^ (C.e k + 1)) • r_s ζ)
           G '' W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ⊆ cd.repVq ∧
           Set.InjOn G (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)))) ∧
           ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ W6.disc (C.ϱ k),
             C.γ k (ζ, a) = G ζ)) := by
  let _ := hadm
  have ha₀_good : a₀ ∈ W6.goodSet V cd := hA_sub ha₀
  have htd₀ : W6.tildeD cd.d (W6.joinTU (n := 1) (q := 1) 0 1 0) ≠ 0 := tildeD_one_ne_zero cd
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, hbase_le⟩ := W6.baseCone le_rfl cd (0 : Cn 0) htd₀
  have hbase : ∀ t ∈ Metric.ball (0 : Cn 0) ε₀, ∀ s ∈ W6.puncturedDisc δ₀,
      W6.joinTU (n := 1) (q := 1) (s • t) s 0 ∈ cd.U' ∧
      cd.d (W6.joinTU (n := 1) (q := 1) (s • t) s 0) ≠ 0 := by
    intro t ht s hs
    have ht_le : ‖t - 0‖ ≤ ε₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp ht).le
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs.2
    have hs_lt : ‖s‖ < δ₀ := by simpa [W6.disc, Metric.mem_ball, dist_zero_right] using hs.1
    exact hbase_le t ht_le s hs_pos hs_lt
  obtain ⟨K, E, e, h, r, hE_disj, hV_B, he, _, hr_diff, hG⟩ :=
    W6.sheets le_rfl hn cd (0 : Cn 0) hε₀ hδ₀ hbase
  obtain ⟨σ, hσ, hball_AV⟩ := Metric.isOpen_iff.mp hA_open a₀ ha₀
  have hG1 : ((⊤ : Submodule ℂ (Cn n)) : Set (Cn n)) ∩ W6.tangentCone (V.lowerPart 1) ⊆
      {(0 : Cn n)} := by
    have h1 := ha₀_good.1
    rwa [W6.planeSubspace_one hn a₀] at h1
  obtain ⟨_, ρ₃, _, hρ₃, _, hlt_sub, _⟩ :=
    (W6.coneEstimate.{0} (n := n)).2.2.2.1 (W6.SetGerm.ofSet_rep (V.lowerPart 1))
      (⊤ : Submodule ℂ (Cn n)) (0 : Cn n →ₗ[ℂ] Cn 0) LinearMap.ker_zero hG1
  let ρ : ℝ := min ρ₃ δ₀
  have hρ : 0 < ρ := lt_min hρ₃ hδ₀
  let repV : Set (Cn n) := cd.repVq ∪ (V.lowerPart 1).rep
  have hgerm_repV : W6.SetGerm.ofSet repV = V := by
    rw [W6.SetGerm.ofSet_union, cd.germ_repVq, W6.SetGerm.ofSet_rep]
    exact (Cited.analyticGerms_purePart_lowerPart hV).1.symm
  have h0_Vq : (0 : Cn n) ∈ cd.repVq := by
    have h0mem : (0 : Cn n) ∈ ({(0 : Cn n)} : Set (Cn n)) := Set.mem_singleton 0
    rw [← cd.fiber_zero] at h0mem
    exact h0mem.1
  have hV_pure : V.IsPureVarietyGerm 1 := by
    have hVlt_le0 : V.lowerPart 1 ≤ W6.SetGerm.ofSet {(0 : Cn n)} := by
      rw [← W6.SetGerm.ofSet_rep (V.lowerPart 1), W6.SetGerm.ofSet_le_iff]
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Cn n) hρ₃) fun z hz hrep => ?_
      exact hlt_sub ⟨⟨hrep, trivial⟩, hz⟩
    have h0_pure : W6.SetGerm.ofSet {(0 : Cn n)} ≤ V.purePart 1 := by
      rw [← cd.germ_repVq, W6.SetGerm.ofSet_le_iff]
      refine Filter.Eventually.of_forall fun z hz => ?_
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact h0_Vq
    have hV_eq : V = V.purePart 1 := by
      calc V = V.purePart 1 ⊔ V.lowerPart 1 := (Cited.analyticGerms_purePart_lowerPart hV).1
        _ = V.purePart 1 := sup_eq_left.mpr (hVlt_le0.trans h0_pure)
    rw [hV_eq]
    exact (Cited.analyticGerms_purePart_lowerPart hV).2.1
  let h_s : Fin K → Cn (n - 1) := fun k => h k (0 : Cn 0)
  let r_s : Fin K → ℂ → Cn (n - 1) := fun k ζ => r k (ζ, (0 : Cn 0))
  let ϱ : Fin K → ℝ := fun k => δ₀ ^ ((1 : ℝ) / (e k : ℝ))
  have hϱ : ∀ k : Fin K, 0 < ϱ k := fun k => Real.rpow_pos_of_pos hδ₀ _
  have hr_s_diff : ∀ k : Fin K, DifferentiableOn ℂ (r_s k) (W6.disc (ϱ k)) := by
    intro k
    refine (hr_diff k).comp (differentiable_id.prodMk (differentiable_const (0 : Cn 0))).differentiableOn
      fun ζ hζ => ⟨hζ, Metric.mem_ball_self hε₀⟩
  let γ : Fin K → ℂ × Cn (W6.Nq n 1) → Cn n := fun k p =>
    W6.joinTU (n := n) (q := 1) 0 (p.1 ^ e k) ((p.1 ^ e k) • h_s k + (p.1 ^ (e k + 1)) • r_s k p.1)
  let Γ : Fin K → ℂ × Cn (W6.Nq n 1) → Cn n := fun k p =>
    W6.joinTU (n := n) (q := 1) 0 1 (h_s k + p.1 • r_s k p.1)
  have hCn0 : ∀ t : Cn 0, t = 0 := fun t => Cn.ext fun i => Fin.elim0 i
  have hE_eq : ∀ k : Fin K, ∀ a : Cn (W6.Nq n 1),
      (fun ζ : ℂ => γ k (ζ, a)) '' W6.puncturedDisc (ϱ k) = E k := by
    intro k a
    ext z
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      have hmem : (ζ, (0 : Cn 0)) ∈ W6.puncturedDisc (ϱ k) ×ˢ Metric.ball (0 : Cn 0) ε₀ :=
        ⟨hζ, Metric.mem_ball_self hε₀⟩
      simpa [γ, h_s, r_s] using (hG k).mapsTo hmem
    · intro hz
      obtain ⟨⟨ζ, t⟩, ⟨hζ, _⟩, hzt⟩ := (hG k).surjOn hz
      have ht0 : t = 0 := hCn0 t
      subst ht0
      refine ⟨ζ, hζ, ?_⟩
      simpa [γ, h_s, r_s] using hzt
  have hE_sub_Vq : ∀ k : Fin K, E k ⊆ cd.repVq := by
    intro k z hz
    have hmem : z ∈ ⋃ j : Fin K, E j := Set.mem_iUnion.mpr ⟨k, hz⟩
    rw [← hV_B] at hmem
    exact hmem.1
  have hγ_factor : ∀ (a : Cn (W6.Nq n 1)) (k : Fin K) (ζ : ℂ),
      γ k (ζ, a) = (ζ ^ e k) • Γ k (ζ, a) := by
    intro a k ζ
    dsimp [γ, Γ]
    rw [smul_joinTU, smul_zero, mul_one, smul_add, pow_succ, mul_smul]
  have hγ_zero : ∀ (a : Cn (W6.Nq n 1)) (k : Fin K), γ k (0, a) = 0 := by
    intro a k
    have he0 : e k ≠ 0 := Nat.ne_of_gt (he k)
    rw [hγ_factor a k 0, zero_pow he0, zero_smul]
  have hγ_coord : ∀ (a : Cn (W6.Nq n 1)) (k : Fin K) (ζ : ℂ),
      γ k (ζ, a) ⟨1 - 1, by omega⟩ = ζ ^ e k := by
    intro a k ζ
    have hcond : 1 ≤ 1 ∧ 1 ≤ n := ⟨le_rfl, hn⟩
    simp [γ, W6.joinTU, hcond]
  have hγ_diff : ∀ k : Fin K, DifferentiableOn ℂ (γ k) (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) := by
    intro k
    have hfst : DifferentiableOn ℂ (fun p : ℂ × Cn (W6.Nq n 1) => p.1)
        (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) := differentiable_fst.differentiableOn
    have hrcomp : DifferentiableOn ℂ (fun p : ℂ × Cn (W6.Nq n 1) => r_s k p.1)
        (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) :=
      (hr_s_diff k).comp hfst (fun p hp => hp.1)
    have h1 : DifferentiableOn ℂ (fun p : ℂ × Cn (W6.Nq n 1) => p.1 ^ e k)
        (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) := hfst.pow (e k)
    have h2 : DifferentiableOn ℂ
        (fun p : ℂ × Cn (W6.Nq n 1) =>
          (p.1 ^ e k) • h_s k + (p.1 ^ (e k + 1)) • r_s k p.1)
        (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) :=
      (h1.smul (differentiableOn_const (h_s k))).add ((hfst.pow (e k + 1)).smul hrcomp)
    have hprod : DifferentiableOn ℂ
        (fun p : ℂ × Cn (W6.Nq n 1) =>
          ((0 : Cn 0), p.1 ^ e k, (p.1 ^ e k) • h_s k + (p.1 ^ (e k + 1)) • r_s k p.1))
        (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) :=
      (differentiableOn_const (0 : Cn 0)).prodMk (h1.prodMk h2)
    exact (joinTUCLM n 1).differentiable.comp_differentiableOn hprod
  have hΓ_diff : ∀ k : Fin K, DifferentiableOn ℂ (Γ k) (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) := by
    intro k
    have hfst : DifferentiableOn ℂ (fun p : ℂ × Cn (W6.Nq n 1) => p.1)
        (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) := differentiable_fst.differentiableOn
    have hrcomp : DifferentiableOn ℂ (fun p : ℂ × Cn (W6.Nq n 1) => r_s k p.1)
        (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) :=
      (hr_s_diff k).comp hfst (fun p hp => hp.1)
    have h2 : DifferentiableOn ℂ
        (fun p : ℂ × Cn (W6.Nq n 1) => h_s k + p.1 • r_s k p.1)
        (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) :=
      (differentiableOn_const (h_s k)).add (hfst.smul hrcomp)
    have hprod : DifferentiableOn ℂ
        (fun p : ℂ × Cn (W6.Nq n 1) => ((0 : Cn 0), (1 : ℂ), h_s k + p.1 • r_s k p.1))
        (W6.disc (ϱ k) ×ˢ Metric.ball a₀ σ) :=
      (differentiableOn_const (0 : Cn 0)).prodMk ((differentiableOn_const (1 : ℂ)).prodMk h2)
    exact (joinTUCLM n 1).differentiable.comp_differentiableOn hprod
  have hγ_mem_V : ∀ (a : Cn (W6.Nq n 1)) (k : Fin K) (ζ : ℂ),
      ζ ∈ W6.disc (ϱ k) → γ k (ζ, a) ∈ repV := by
    intro a k ζ hζ
    by_cases hζ0 : ζ = 0
    · subst hζ0
      rw [hγ_zero a k]
      exact Or.inl h0_Vq
    · have hmem : γ k (ζ, a) ∈ (fun t => γ k (t, a)) '' W6.puncturedDisc (ϱ k) :=
        ⟨ζ, ⟨hζ, hζ0⟩, rfl⟩
      rw [hE_eq k a] at hmem
      exact Or.inl (hE_sub_Vq k hmem)
  have hγ_injOn : ∀ (a : Cn (W6.Nq n 1)) (k : Fin K),
      Set.InjOn (fun ζ : ℂ => γ k (ζ, a)) (W6.disc (ϱ k)) := by
    intro a k ζ₁ hζ₁ ζ₂ hζ₂ heq
    by_cases h1 : ζ₁ = 0
    · by_cases h2 : ζ₂ = 0
      · exact h1.trans h2.symm
      · exfalso
        have hq := congrArg (fun v : Cn n => v ⟨1 - 1, by omega⟩) heq
        rw [h1, hγ_coord a k 0, hγ_coord a k ζ₂, zero_pow (Nat.ne_of_gt (he k))] at hq
        exact pow_ne_zero (e k) h2 hq.symm
    · by_cases h2 : ζ₂ = 0
      · exfalso
        have hq := congrArg (fun v : Cn n => v ⟨1 - 1, by omega⟩) heq
        rw [h2, hγ_coord a k ζ₁, hγ_coord a k 0, zero_pow (Nat.ne_of_gt (he k))] at hq
        exact pow_ne_zero (e k) h1 hq
      · have hp₁ : (ζ₁, (0 : Cn 0)) ∈ W6.puncturedDisc (ϱ k) ×ˢ Metric.ball (0 : Cn 0) ε₀ :=
          ⟨⟨hζ₁, h1⟩, Metric.mem_ball_self hε₀⟩
        have hp₂ : (ζ₂, (0 : Cn 0)) ∈ W6.puncturedDisc (ϱ k) ×ˢ Metric.ball (0 : Cn 0) ε₀ :=
          ⟨⟨hζ₂, h2⟩, Metric.mem_ball_self hε₀⟩
        have heq_G : W6.joinTU (n := n) (q := 1) ((ζ₁ ^ e k) • (0 : Cn 0)) (ζ₁ ^ e k)
            ((ζ₁ ^ e k) • h k 0 + (ζ₁ ^ (e k + 1)) • r k (ζ₁, 0)) =
            W6.joinTU (n := n) (q := 1) ((ζ₂ ^ e k) • (0 : Cn 0)) (ζ₂ ^ e k)
              ((ζ₂ ^ e k) • h k 0 + (ζ₂ ^ (e k + 1)) • r k (ζ₂, 0)) := by
          simpa [γ, h_s, r_s] using heq
        exact congrArg Prod.fst ((hG k).injOn hp₁ hp₂ heq_G)
  have hslice_cover : ∀ a : Cn (W6.Nq n 1),
      (repV ∩ (W6.planeChart le_rfl a : Set (Cn n))) ∩ Metric.ball (0 : Cn n) ρ ⊆
        {(0 : Cn n)} ∪ ⋃ k : Fin K, (fun ζ : ℂ => γ k (ζ, a)) '' W6.puncturedDisc (ϱ k) := by
    intro a z ⟨⟨hz_rep, _⟩, hz_ball⟩
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hz_Vq : z ∈ cd.repVq := by
        rcases hz_rep with hq | hlt
        · exact hq
        · exfalso
          have hball3 : z ∈ Metric.ball (0 : Cn n) ρ₃ :=
            Metric.ball_subset_ball (min_le_left ρ₃ δ₀) hz_ball
          exact hz0 (Set.mem_singleton_iff.mp (hlt_sub ⟨⟨hlt, trivial⟩, hball3⟩))
      have hz0_lt : ‖z ⟨0, hn⟩‖ < δ₀ := by
        have h1 : ‖z ⟨0, hn⟩‖ ≤ ‖z‖ := PiLp.norm_apply_le z ⟨0, hn⟩
        have h2 : ‖z‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
        exact h1.trans_lt (h2.trans_le (min_le_right ρ₃ δ₀))
      have hz0_ne : z ⟨0, hn⟩ ≠ 0 := by
        intro h0
        apply hz0
        have hn0 : 0 < n := by omega
        have hpf0 : W6.projFirst 1 z = 0 := by
          apply Cn.ext
          intro i
          rw [Fin.eq_zero i]
          simp [W6.projFirst, hn0, h0]
        have hz_fib : z ∈ cd.repVq ∩ {w : Cn n | W6.projFirst 1 w = 0} := ⟨hz_Vq, hpf0⟩
        rw [cd.fiber_zero] at hz_fib
        exact Set.mem_singleton_iff.mp hz_fib
      have hpf_mem : W6.projFirst 1 z ∈
          (fun p : Cn (1 - 1) × ℂ =>
            W6.joinTU (n := 1) (q := 1) (p.2 • p.1) p.2 0) ''
            (Metric.ball (0 : Cn 0) ε₀ ×ˢ W6.puncturedDisc δ₀) := by
        have hn0 : 0 < n := by omega
        refine ⟨(0, z ⟨0, hn⟩), ⟨Metric.mem_ball_self hε₀, ⟨?_, hz0_ne⟩⟩, ?_⟩
        · simpa [W6.disc, Metric.mem_ball, dist_zero_right] using hz0_lt
        · apply Cn.ext
          intro i
          rw [Fin.eq_zero i]
          simp [W6.joinTU, W6.projFirst, hn0]
      have hz_iUnion : z ∈ ⋃ k : Fin K, E k := by
        rw [← hV_B]
        exact ⟨hz_Vq, hpf_mem⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz_iUnion
      rw [← hE_eq k a] at hk
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hcomp : ∀ a : Cn (W6.Nq n 1),
      let X := V ⊓ W6.SetGerm.ofSet (W6.planeChart le_rfl a : Set (Cn n))
      X.irredComponents =
        Set.range (fun k : Fin K => W6.SetGerm.ofSet ((fun ζ : ℂ => γ k (ζ, a)) '' W6.disc (ϱ k))) ∧
      Function.Injective
        (fun k : Fin K => (W6.SetGerm.ofSet ((fun ζ : ℂ => γ k (ζ, a)) '' W6.disc (ϱ k)) : W6.SetGerm0 n)) ∧
      1 ≤ K := by
    intro a X
    have hSa_univ : (W6.planeChart le_rfl a : Set (Cn n)) = Set.univ := by
      change ((W6.planeChart le_rfl a : W6.Gr (n + 1 - 1) n) : Submodule ℂ (Cn n)) =
        ((⊤ : Submodule ℂ (Cn n)) : Set (Cn n))
      rw [W6.coe_planeChart_of_le le_rfl hn a, W6.planeSubspace_one hn a]
    have hX_eq_V : X = V := by
      dsimp [X]
      rw [hSa_univ, W6.SetGerm.ofSet_univ, inf_top_eq]
    have hX_ana : X.IsAnalyticGerm := by rw [hX_eq_V]; exact hV.1
    have hX_dim : ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ) := by
      rw [hX_eq_V]
      exact hV_pure.2
    have hrepX' : W6.SetGerm.ofSet (repV ∩ (W6.planeChart le_rfl a : Set (Cn n))) = X := by
      rw [W6.SetGerm.ofSet_inter, hgerm_repV]
    have hγ_slice_diff : ∀ k : Fin K, DifferentiableOn ℂ (fun ζ => γ k (ζ, a)) (W6.disc (ϱ k)) :=
      fun k => (hγ_diff k).comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
        fun _ hζ => ⟨hζ, by
          have ha_eq : a = a₀ := Cn.ext fun i => by
            exfalso
            have hlt := i.isLt
            simp [W6.Nq] at hlt
          rw [ha_eq]
          exact Metric.mem_ball_self hσ⟩
    have hγ_nc : ∀ k : Fin K, ¬ ((fun ζ => γ k (ζ, a)) =ᶠ[𝓝 (0 : ℂ)] 0) := by
      intro k h0
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp h0
      let ζ₀ : ℂ := ((min r₀ (ϱ k) / 2 : ℝ) : ℂ)
      have hmin_pos : 0 < min r₀ (ϱ k) := lt_min hr₀_pos (hϱ k)
      have hζ₀_norm : ‖ζ₀‖ = min r₀ (ϱ k) / 2 := by
        dsimp [ζ₀]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hmin_pos)]
      have hζ₀_r : ζ₀ ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, hζ₀_norm]
        linarith [min_le_left r₀ (ϱ k)]
      have hζ₀_ne : ζ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hmin_pos))
      have hv0 := congrArg (fun v : Cn n => v ⟨1 - 1, by omega⟩) (hr₀ hζ₀_r)
      rw [hγ_coord a k ζ₀] at hv0
      exact pow_ne_zero (e k) hζ₀_ne (by simpa using hv0)
    have hγ_sub : ∀ k : Fin K, W6.SetGerm.ofSet ((fun ζ => γ k (ζ, a)) '' W6.disc (ϱ k)) ≤ X := by
      intro k
      rw [← hrepX']
      apply W6.SetGerm.ofSet_mono
      rintro z ⟨ζ, hζ, rfl⟩
      refine ⟨hγ_mem_V a k ζ hζ, ?_⟩
      rw [hSa_univ]
      trivial
    have hγ_disj : Pairwise fun k₁ k₂ : Fin K =>
        Disjoint ((fun ζ => γ k₁ (ζ, a)) '' W6.puncturedDisc (ϱ k₁))
          ((fun ζ => γ k₂ (ζ, a)) '' W6.puncturedDisc (ϱ k₂)) := by
      intro k₁ k₂ hne
      rw [hE_eq k₁ a, hE_eq k₂ a]
      exact hE_disj hne
    have hres := Cited.curveGerm_prop31_components_of_coord_pow hX_ana hX_dim hrepX' hρ hϱ he
      hγ_slice_diff (fun k => hγ_zero a k) hγ_nc (fun k ζ _ => hγ_coord a k ζ)
      hγ_sub hγ_disj (hslice_cover a)
    exact ⟨hres.1, hres.2.1, hres.2.2 (by rw [hX_eq_V]; exact hV.ne_bot)⟩
  have hK_pos : 1 ≤ K := (hcomp a₀).2.2
  let C : W6.Prop31Chart n 1 V :=
    { hm_pos := le_rfl
      hm_le := hn
      a₀ := a₀
      σ := σ
      hσ := hσ
      ρ := ρ
      hρ := hρ
      repV := repV
      germ_repV := hgerm_repV
      P := K
      hP := hK_pos
      e := e
      he := he
      ϱ := ϱ
      hϱ := hϱ
      γ := γ
      Γ := Γ
      holo_γ := hγ_diff
      holo_Γ := hΓ_diff
      γ_zero := fun a _ k => hγ_zero a k
      γ_mem_V := fun a _ k ζ hζ => hγ_mem_V a k ζ hζ
      γ_mem_plane := fun a _ k ζ _ => by
        change γ k (ζ, a) ∈ ((W6.planeChart le_rfl a : W6.Gr (n + 1 - 1) n) : Submodule ℂ (Cn n))
        rw [W6.coe_planeChart_of_le le_rfl hn a, W6.planeSubspace_one hn a]
        trivial
      γ_injOn := fun a _ k => hγ_injOn a k
      γ_coord_m := fun a _ k ζ _ => hγ_coord a k ζ
      γ_factor := fun a _ k ζ _ => hγ_factor a k ζ
      slice_cover := fun a _ => hslice_cover a
      branches_disjoint := fun a _ k₁ k₂ hne => by
        simpa [hE_eq k₁ a, hE_eq k₂ a] using hE_disj hne
      admissible_slice := fun a _ => by
        have hSa_univ : (W6.planeChart le_rfl a : Set (Cn n)) = Set.univ := by
          change ((W6.planeChart le_rfl a : W6.Gr (n + 1 - 1) n) : Submodule ℂ (Cn n)) =
            ((⊤ : Submodule ℂ (Cn n)) : Set (Cn n))
          rw [W6.coe_planeChart_of_le le_rfl hn a, W6.planeSubspace_one hn a]
        have hX_eq_V : V ⊓ W6.SetGerm.ofSet (W6.planeChart le_rfl a : Set (Cn n)) = V := by
          rw [hSa_univ, W6.SetGerm.ofSet_univ, inf_top_eq]
        refine ⟨hV.1.inf (W6.SetGerm.isAnalyticGerm_submodule _), ?_, ?_⟩
        · rw [hX_eq_V]
          obtain ⟨k0⟩ := (⟨⟨0, hK_pos⟩⟩ : Nonempty (Fin K))
          have hmem : W6.SetGerm.ofSet ((fun ζ => γ k0 (ζ, a)) '' W6.disc (ϱ k0)) ∈
              V.irredComponents := by
            rw [← hX_eq_V, (hcomp a).1]
            exact ⟨k0, rfl⟩
          exact ⟨_, hmem⟩
        · intro W hW
          rw [hX_eq_V] at hW
          exact hV_pure.2 W hW
      irredComponents_eq := fun a _ => (hcomp a).1
      branchGerms_injective := fun a _ => (hcomp a).2.1 }
  refine ⟨C, rfl, hball_AV, fun a ha k => C.ord_γ_eq ha k, fun k => ?_⟩
  refine ⟨δ₀, h_s k, r_s k, hδ₀, le_rfl, hr_s_diff k, ?_, ?_, fun a _ ζ _ => rfl⟩
  · intro z ⟨ζ, hζ, hzt⟩
    have hmem : (ζ, (0 : Cn 0)) ∈ W6.puncturedDisc (ϱ k) ×ˢ Metric.ball (0 : Cn 0) ε₀ :=
      ⟨hζ, Metric.mem_ball_self hε₀⟩
    have hz_E : z ∈ E k := by
      rw [← hzt]
      simpa [h_s, r_s] using (hG k).mapsTo hmem
    exact hE_sub_Vq k hz_E
  · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have hp₁ : (ζ₁, (0 : Cn 0)) ∈ W6.puncturedDisc (ϱ k) ×ˢ Metric.ball (0 : Cn 0) ε₀ :=
      ⟨hζ₁, Metric.mem_ball_self hε₀⟩
    have hp₂ : (ζ₂, (0 : Cn 0)) ∈ W6.puncturedDisc (ϱ k) ×ˢ Metric.ball (0 : Cn 0) ε₀ :=
      ⟨hζ₂, Metric.mem_ball_self hε₀⟩
    have heq_G : W6.joinTU (n := n) (q := 1) ((ζ₁ ^ e k) • (0 : Cn 0)) (ζ₁ ^ e k)
        ((ζ₁ ^ e k) • h k 0 + (ζ₁ ^ (e k + 1)) • r k (ζ₁, 0)) =
        W6.joinTU (n := n) (q := 1) ((ζ₂ ^ e k) • (0 : Cn 0)) (ζ₂ ^ e k)
          ((ζ₂ ^ e k) • h k 0 + (ζ₂ ^ (e k + 1)) • r k (ζ₂, 0)) := by
      simpa [h_s, r_s] using heq
    exact congrArg Prod.fst ((hG k).injOn hp₁ hp₂ heq_G)

private structure LocalSliceData {n q : ℕ} (hq2 : 2 ≤ q) (hq_le : q ≤ n)
    {V : W6.SetGerm0 n} (cd : W6.CoverData n q V)
    (a₀ : Cn (W6.Nq n q)) (t₀ : Cn (q - 1)) (u₀ : Cn (n - q)) (ε_star : ℝ) where
  ε₀ : ℝ
  δ₀ : ℝ
  hε₀ : 0 < ε₀
  hδ₀ : 0 < δ₀
  K : ℕ
  E : Fin K → Set (Cn n)
  e : Fin K → ℕ
  h : Fin K → Cn (q - 1) → Cn (n - q)
  r : Fin K → ℂ × Cn (q - 1) → Cn (n - q)
  hE_disj : Pairwise (fun k₁ k₂ : Fin K => Disjoint (E k₁) (E k₂))
  hV_B : cd.repVq ∩
      {z : Cn n |
        W6.projFirst q z ∈
          (fun p : Cn (q - 1) × ℂ =>
            W6.joinTU (n := q) (q := q) (p.2 • p.1) p.2 0) ''
            (Metric.ball t₀ ε₀ ×ˢ W6.puncturedDisc δ₀)} =
    ⋃ k : Fin K, E k
  he : ∀ k : Fin K, 1 ≤ e k
  hh : ∀ k : Fin K, DifferentiableOn ℂ (h k) (Metric.ball t₀ ε₀)
  hr : ∀ k : Fin K,
    DifferentiableOn ℂ (r k) (W6.disc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball t₀ ε₀)
  hG : ∀ k : Fin K,
    Set.BijOn
      (fun p : ℂ × Cn (q - 1) =>
        W6.joinTU (n := n) (q := q) ((p.1 ^ e k) • p.2) (p.1 ^ e k)
          ((p.1 ^ e k) • h k p.2 + (p.1 ^ (e k + 1)) • r k p))
      (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball t₀ ε₀)
      (E k)
  ε₁ : ℝ
  b : ℝ
  δ₁ : ℝ
  σ₁ : ℝ
  t_sol : Fin K → ℂ × Cn (W6.Nq n q) → Cn (q - 1)
  hε₁ : 0 < ε₁
  hb : 0 < b
  hδ₁ : 0 < δ₁
  hσ₁ : 0 < σ₁
  hε₁b : ε₁ + b < ε_star
  hε₁_le : ε₁ ≤ ε₀
  hδ₁_le : δ₁ ≤ δ₀
  ht_diff_maps : ∀ k ∈ ({k : Fin K | h k t₀ = u₀} : Set (Fin K)),
    DifferentiableOn ℂ (t_sol k) (W6.disc (δ₁ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball a₀ σ₁) ∧
    Set.MapsTo (t_sol k) (W6.disc (δ₁ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball a₀ σ₁)
      (Metric.ball t₀ ε₁)
  ha_props : ∀ a ∈ Metric.ball a₀ σ₁,
    (∀ k ∈ ({k : Fin K | h k t₀ = u₀} : Set (Fin K)),
      (∀ ζ ∈ W6.disc (δ₁ ^ ((1 : ℝ) / (e k : ℝ))),
        W6.joinTU (n := n) (q := q) ((ζ ^ e k) • t_sol k (ζ, a)) (ζ ^ e k)
          ((ζ ^ e k) • h k (t_sol k (ζ, a)) + (ζ ^ (e k + 1)) • r k (ζ, t_sol k (ζ, a))) ∈
          W6.planeChart (by omega : 1 ≤ q) a) ∧
      (fun ζ : ℂ =>
        W6.joinTU (n := n) (q := q) ((ζ ^ e k) • t_sol k (ζ, a)) (ζ ^ e k)
          ((ζ ^ e k) • h k (t_sol k (ζ, a)) + (ζ ^ (e k + 1)) • r k (ζ, t_sol k (ζ, a)))) ''
        W6.puncturedDisc (δ₁ ^ ((1 : ℝ) / (e k : ℝ))) ⊆
        {z : Cn n |
          0 < ‖z ⟨q - 1, by omega⟩‖ ∧
          ‖z ⟨q - 1, by omega⟩‖ < δ₁ ∧
          ‖W6.kappaT q z - t₀‖ < ε₁ ∧
          ‖W6.kappaU q z - u₀‖ < b} ∩ cd.repVq) ∧
    cd.repVq ∩ (W6.planeChart (by omega : 1 ≤ q) a : Set (Cn n)) ∩
        {z : Cn n |
          0 < ‖z ⟨q - 1, by omega⟩‖ ∧
          ‖z ⟨q - 1, by omega⟩‖ < δ₁ ∧
          ‖W6.kappaT q z - t₀‖ < ε₁ ∧
          ‖W6.kappaU q z - u₀‖ < b} =
      ⋃ k ∈ ({k : Fin K | h k t₀ = u₀} : Set (Fin K)),
        (fun ζ : ℂ =>
          W6.joinTU (n := n) (q := q) ((ζ ^ e k) • t_sol k (ζ, a)) (ζ ^ e k)
            ((ζ ^ e k) • h k (t_sol k (ζ, a)) + (ζ ^ (e k + 1)) • r k (ζ, t_sol k (ζ, a)))) ''
          W6.puncturedDisc (δ₁ ^ ((1 : ℝ) / (e k : ℝ))) ∧
    ({k : Fin K | h k t₀ = u₀} : Set (Fin K)).PairwiseDisjoint
      (fun k =>
        (fun ζ : ℂ =>
          W6.joinTU (n := n) (q := q) ((ζ ^ e k) • t_sol k (ζ, a)) (ζ ^ e k)
            ((ζ ^ e k) • h k (t_sol k (ζ, a)) + (ζ ^ (e k + 1)) • r k (ζ, t_sol k (ζ, a)))) ''
          W6.puncturedDisc (δ₁ ^ ((1 : ℝ) / (e k : ℝ)))) ∧
    (∀ k ∈ ({k : Fin K | h k t₀ = u₀} : Set (Fin K)),
      Set.InjOn
        (fun ζ : ℂ =>
          W6.joinTU (n := n) (q := q) ((ζ ^ e k) • t_sol k (ζ, a)) (ζ ^ e k)
            ((ζ ^ e k) • h k (t_sol k (ζ, a)) + (ζ ^ (e k + 1)) • r k (ζ, t_sol k (ζ, a))))
        (W6.disc (δ₁ ^ ((1 : ℝ) / (e k : ℝ)))))
  hF_props : ∀ k ∈ ({k : Fin K | h k t₀ = u₀} : Set (Fin K)),
    (∀ ζ ∈ W6.disc (δ₁ ^ ((1 : ℝ) / (e k : ℝ))), ∀ a ∈ Metric.ball a₀ σ₁,
      ∀ t ∈ Metric.ball t₀ ε₁,
        (Cn.mk fun i : Fin (q - 1) =>
          t i - W6.planeCoeff a i ⟨0, by omega⟩ -
            ∑ l : Fin (n - q),
              W6.planeCoeff a i ⟨l.val + 1, by omega⟩ *
                (h k t l + ζ * r k (ζ, t) l)) = 0 ↔ t = t_sol k (ζ, a)) ∧
    Function.Bijective
      (fderiv ℂ (fun t : Cn (q - 1) =>
        Cn.mk fun i : Fin (q - 1) =>
          t i - W6.planeCoeff a₀ i ⟨0, by omega⟩ -
            ∑ l : Fin (n - q),
              W6.planeCoeff a₀ i ⟨l.val + 1, by omega⟩ *
                (h k t l + (0 : ℂ) * r k (0, t) l)) t₀)

private theorem buildLocalSliceData {n q : ℕ} (hq2 : 2 ≤ q) (hq_le : q ≤ n)
    {V : W6.SetGerm0 n} (hV : V.IsVarietyGerm q) (hadm : W6.admissibleCoords q V)
    (cd : W6.CoverData n q V) {a₀ : Cn (W6.Nq n q)} (ha₀ : a₀ ∈ W6.goodSet V cd)
    {y : W6.ProjCn n}
    (hy : y ∈ W6.projOfSet (W6.planeSubspace a₀ : Set (Cn n)) ∩
      W6.projOfSet (W6.tangentCone (V.purePart q)))
    (t₀ : Cn (q - 1)) (u₀ : Cn (n - q))
    (hne : W6.joinTU (n := n) (q := q) t₀ 1 u₀ ≠ 0)
    (hy_mk : W6.ProjCn.mk (W6.joinTU (n := n) (q := q) t₀ 1 u₀) hne = y)
    {ε_star : ℝ} (hε_star : 0 < ε_star) :
    Nonempty (LocalSliceData hq2 hq_le cd a₀ t₀ u₀ ε_star) := by
  have hq1 : 1 ≤ q := by omega
  have hloc := (W6.localSlice hq2 hq_le hV hadm cd ha₀ hy).2 t₀ u₀ hne hy_mk
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, hbase_le⟩ := W6.baseCone hq1 cd t₀ hloc.1
  have hbase : ∀ t ∈ Metric.ball t₀ ε₀, ∀ s ∈ W6.puncturedDisc δ₀,
      W6.joinTU (n := q) (q := q) (s • t) s 0 ∈ cd.U' ∧
      cd.d (W6.joinTU (n := q) (q := q) (s • t) s 0) ≠ 0 := by
    intro t ht s hs
    have ht_le : ‖t - t₀‖ ≤ ε₀ := (mem_ball_iff_norm.mp ht).le
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs.2
    have hs_lt : ‖s‖ < δ₀ := by simpa [W6.disc, Metric.mem_ball, dist_zero_right] using hs.1
    exact hbase_le t ht_le s hs_pos hs_lt
  obtain ⟨K, E, e, h, r, hE_disj, hV_B, he, hh, hr, hG⟩ :=
    W6.sheets hq1 hq_le cd t₀ hε₀ hδ₀ hbase
  obtain ⟨ε₁, b, δ₁, σ₁, t_sol, hε₁, hb, hδ₁, hσ₁, hε₁b, hε₁_le, hδ₁_le,
      ht_diff_maps, ha_props, hF_props⟩ :=
    hloc.2 hε₀ hδ₀ hbase hE_disj hV_B he hh hr hG hε_star
  exact ⟨{
    ε₀ := ε₀
    δ₀ := δ₀
    hε₀ := hε₀
    hδ₀ := hδ₀
    K := K
    E := E
    e := e
    h := h
    r := r
    hE_disj := hE_disj
    hV_B := hV_B
    he := he
    hh := hh
    hr := hr
    hG := hG
    ε₁ := ε₁
    b := b
    δ₁ := δ₁
    σ₁ := σ₁
    t_sol := t_sol
    hε₁ := hε₁
    hb := hb
    hδ₁ := hδ₁
    hσ₁ := hσ₁
    hε₁b := hε₁b
    hε₁_le := hε₁_le
    hδ₁_le := hδ₁_le
    ht_diff_maps := ht_diff_maps
    ha_props := ha_props
    hF_props := hF_props
  }⟩

private lemma prop31_branch_struct {n q : ℕ} (hq2 : 2 ≤ q) (hq_le : q ≤ n)
    {V : W6.SetGerm0 n} (cd : W6.CoverData n q V)
    (a₀ : Cn (W6.Nq n q)) (t₀ : Cn (q - 1)) (u₀ : Cn (n - q)) (ε_star : ℝ)
    (sd : LocalSliceData hq2 hq_le cd a₀ t₀ u₀ ε_star)
    (k : Fin sd.K) (hkJ : sd.h k t₀ = u₀)
    (hne_y : W6.joinTU (n := n) (q := q) t₀ 1 u₀ ≠ 0)
    {y : W6.ProjCn n}
    (hy_mk : W6.ProjCn.mk (W6.joinTU (n := n) (q := q) t₀ 1 u₀) hne_y = y)
    (htd_y : W6.tildeD cd.d (W6.joinTU (n := q) (q := q) t₀ 1 0) ≠ 0)
    (hyS : y ∈ W6.projOfSet (W6.planeSubspace a₀ : Set (Cn n)))
    (σ : ℝ) (hσ_le : σ ≤ sd.σ₁)
    (e_p : ℕ) (ϱ_p : ℝ) (γ_p : ℂ × Cn (W6.Nq n q) → Cn n)
    (he_p : e_p = sd.e k)
    (hϱ_p : ϱ_p = sd.δ₁ ^ ((1 : ℝ) / (sd.e k : ℝ)))
    (hγ_p : γ_p = fun qpair : ℂ × Cn (W6.Nq n q) =>
        W6.joinTU (n := n) (q := q)
          ((qpair.1 ^ sd.e k) • sd.t_sol k qpair)
          (qpair.1 ^ sd.e k)
          ((qpair.1 ^ sd.e k) • sd.h k (sd.t_sol k qpair) +
            (qpair.1 ^ (sd.e k + 1)) • sd.r k (qpair.1, sd.t_sol k qpair))) :
    ∃ (t₀' : Cn (q - 1)) (u₀' : Cn (n - q)) (ε₀ δ₀ ε₁ : ℝ)
      (h_s : Cn (q - 1) → Cn (n - q))
      (r_s : ℂ × Cn (q - 1) → Cn (n - q))
      (t_star : ℂ × Cn (W6.Nq n q) → Cn (q - 1)),
      W6.tildeD cd.d (W6.joinTU (n := q) (q := q) t₀' 1 0) ≠ 0 ∧
      0 < ε₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
      ϱ_p ≤ δ₀ ^ ((1 : ℝ) / (e_p : ℝ)) ∧
      h_s t₀' = u₀' ∧
      DifferentiableOn ℂ h_s (Metric.ball t₀' ε₀) ∧
      DifferentiableOn ℂ r_s
        (W6.disc (δ₀ ^ ((1 : ℝ) / (e_p : ℝ))) ×ˢ
          Metric.ball t₀' ε₀) ∧
      DifferentiableOn ℂ t_star
        (W6.disc ϱ_p ×ˢ Metric.ball a₀ σ) ∧
      Set.MapsTo t_star
        (W6.disc ϱ_p ×ˢ Metric.ball a₀ σ)
        (Metric.ball t₀' ε₁) ∧
      t_star (0, a₀) = t₀' ∧
      (let G : ℂ × Cn (q - 1) → Cn n := fun qp =>
         W6.joinTU (n := n) (q := q) ((qp.1 ^ e_p) • qp.2) (qp.1 ^ e_p)
           ((qp.1 ^ e_p) • h_s qp.2 + (qp.1 ^ (e_p + 1)) • r_s qp)
       let F : Cn (q - 1) → ℂ × Cn (W6.Nq n q) → Cn (q - 1) :=
         fun t qp =>
           Cn.mk fun i : Fin (q - 1) =>
             t i - W6.planeCoeff qp.2 i ⟨0, by omega⟩ -
               ∑ l : Fin (n - q),
                 W6.planeCoeff qp.2 i ⟨l.val + 1, by omega⟩ *
                   (h_s t l + qp.1 * r_s (qp.1, t) l)
       G '' (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (e_p : ℝ))) ×ˢ
           Metric.ball t₀' ε₀) ⊆ cd.repVq ∧
       Set.InjOn G
         (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (e_p : ℝ))) ×ˢ
           Metric.ball t₀' ε₀) ∧
       (∀ a ∈ Metric.ball a₀ σ, ∀ ζ ∈ W6.disc ϱ_p,
         γ_p (ζ, a) = G (ζ, t_star (ζ, a))) ∧
       (∀ ζ ∈ W6.disc ϱ_p, ∀ a ∈ Metric.ball a₀ σ,
         ∀ t ∈ Metric.ball t₀' ε₁,
           F t (ζ, a) = 0 ↔ t = t_star (ζ, a)) ∧
       Function.Bijective
         (fderiv ℂ (fun t : Cn (q - 1) => F t (0, a₀)) t₀')) := by
  subst he_p
  subst hϱ_p
  subst hγ_p
  have hq1 : 1 ≤ q := by omega
  have hϱ_le : sd.δ₁ ^ ((1 : ℝ) / (sd.e k : ℝ)) ≤ sd.δ₀ ^ ((1 : ℝ) / (sd.e k : ℝ)) :=
    Real.rpow_le_rpow sd.hδ₁.le sd.hδ₁_le (by positivity)
  have ht_star0 : sd.t_sol k (0, a₀) = t₀ := by
    have h0_disc : (0 : ℂ) ∈ W6.disc (sd.δ₁ ^ ((1 : ℝ) / (sd.e k : ℝ))) :=
      W6.zero_mem_disc.mpr (Real.rpow_pos_of_pos sd.hδ₁ _)
    have ha₀_ball : a₀ ∈ Metric.ball a₀ sd.σ₁ := Metric.mem_ball_self sd.hσ₁
    have ht₀_ball : t₀ ∈ Metric.ball t₀ sd.ε₁ := Metric.mem_ball_self sd.hε₁
    have hiff := (sd.hF_props k hkJ).1 0 h0_disc a₀ ha₀_ball t₀ ht₀_ball
    have hF0 : (Cn.mk fun r : Fin (q - 1) =>
        t₀ r - W6.planeCoeff a₀ r ⟨0, by omega⟩ -
          ∑ l : Fin (n - q),
            W6.planeCoeff a₀ r ⟨l.val + 1, by omega⟩ *
              (sd.h k t₀ l + (0 : ℂ) * sd.r k (0, t₀) l)) = 0 := by
      obtain ⟨v, hv_ne, hvS, hv_mk⟩ := hyS
      have hmk_eq : W6.ProjCn.mk v hv_ne =
          W6.ProjCn.mk (W6.joinTU (n := n) (q := q) t₀ 1 u₀) hne_y :=
        hv_mk.trans hy_mk.symm
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk_eq
      have hjoin_mem : W6.joinTU (n := n) (q := q) t₀ 1 u₀ ∈ W6.planeSubspace a₀ :=
        (Submodule.smul_mem_iff _ c.ne_zero).mp (hc.symm ▸ hvS)
      have hmem_iff := (W6.mem_planeSubspace_iff hq1 hq_le a₀ _).mp hjoin_mem
      apply Cn.ext
      intro r
      have hr_eq := hmem_iff r
      have hL_eq' : (W6.joinTU (n := n) (q := q) t₀ 1 u₀) ⟨r.val, by omega⟩ = t₀ r := by
        have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hq_le⟩
        have hlt : r.val < q - 1 := r.isLt
        rw [W6.joinTU, dite_eq_left hcond]
        simp only [dite_eq_left hlt]
      let eSum : Fin ((n - q) + 1) ≃ Fin (n + 1 - q) := finCongr (by omega)
      have hR_eq : ∑ j : Fin (n + 1 - q), W6.planeCoeff a₀ r j *
            (W6.joinTU (n := n) (q := q) t₀ 1 u₀) ⟨q - 1 + j.val, by omega⟩ =
          W6.planeCoeff a₀ r ⟨0, by omega⟩ +
            ∑ l : Fin (n - q), W6.planeCoeff a₀ r ⟨l.val + 1, by omega⟩ * u₀ l := by
        rw [← Equiv.sum_comp eSum, Fin.sum_univ_succ]
        have h0_term : (W6.joinTU (n := n) (q := q) t₀ 1 u₀)
            ⟨q - 1 + (eSum 0).val, by omega⟩ = 1 := by
          have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hq_le⟩
          have hlt : ¬ (q - 1 + (eSum 0).val < q - 1) := by omega
          have heq : q - 1 + (eSum 0).val = q - 1 := by simp [eSum]
          rw [W6.joinTU, dite_eq_left hcond]
          simp only [dite_eq_right hlt, dite_eq_left heq]
        have h0_idx : eSum 0 = ⟨0, by omega⟩ := Fin.ext (by simp [eSum])
        rw [h0_term, mul_one, h0_idx]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        have hl_idx : eSum l.succ = ⟨l.val + 1, by omega⟩ := Fin.ext (by simp [eSum])
        have hl_term : (W6.joinTU (n := n) (q := q) t₀ 1 u₀)
            ⟨q - 1 + (eSum l.succ).val, by omega⟩ = u₀ l := by
          have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hq_le⟩
          have hlt : ¬ (q - 1 + (eSum l.succ).val < q - 1) := by omega
          have heq : ¬ (q - 1 + (eSum l.succ).val = q - 1) := by simp [eSum]
          have hsub : (⟨q - 1 + (eSum l.succ).val - q, by omega⟩ : Fin (n - q)) = l := by
            ext; simp [eSum]; omega
          rw [W6.joinTU, dite_eq_left hcond]
          simp only [dite_eq_right hlt, dite_eq_right heq, hsub]
        rw [hl_term, hl_idx]
      rw [hL_eq', hR_eq] at hr_eq
      change t₀ r - W6.planeCoeff a₀ r ⟨0, by omega⟩ -
          ∑ l : Fin (n - q), W6.planeCoeff a₀ r ⟨l.val + 1, by omega⟩ *
            (sd.h k t₀ l + 0 * sd.r k (0, t₀) l) = 0
      simp only [zero_mul, add_zero, hkJ]
      rw [hr_eq]
      ring
    exact (hiff.mp hF0).symm
  refine ⟨t₀, u₀, sd.ε₀, sd.δ₀, sd.ε₁, sd.h k, sd.r k, sd.t_sol k,
    htd_y, sd.hε₀, sd.hδ₀, sd.hε₁, sd.hε₁_le, hϱ_le, hkJ, sd.hh k, sd.hr k,
    (sd.ht_diff_maps k hkJ).1.mono (Set.prod_mono_right (Metric.ball_subset_ball hσ_le)),
    fun qpair hqpair =>
      (sd.ht_diff_maps k hkJ).2 ⟨hqpair.1, Metric.ball_subset_ball hσ_le hqpair.2⟩,
    ht_star0, ?_, (sd.hG k).injOn, fun _ _ _ _ => rfl,
    fun ζ hζ a ha t ht =>
      (sd.hF_props k hkJ).1 ζ hζ a (Metric.ball_subset_ball hσ_le ha) t ht,
    (sd.hF_props k hkJ).2⟩
  rintro z ⟨⟨ζ, t⟩, ⟨hζ, ht⟩, rfl⟩
  have hmem_E := (sd.hG k).mapsTo ⟨hζ, ht⟩
  have hmem_U : W6.joinTU (n := n) (q := q) ((ζ ^ sd.e k) • t) (ζ ^ sd.e k)
      ((ζ ^ sd.e k) • sd.h k t + (ζ ^ (sd.e k + 1)) • sd.r k (ζ, t)) ∈
      ⋃ k' : Fin sd.K, sd.E k' := Set.mem_iUnion.mpr ⟨k, hmem_E⟩
  rw [← sd.hV_B] at hmem_U
  exact hmem_U.1

private theorem prop31_chart_ge_two {n q : ℕ} (hq2 : 2 ≤ q) (hq_le : q ≤ n)
    {V : W6.SetGerm0 n} (hV : V.IsVarietyGerm q) (hadm : W6.admissibleCoords q V)
    (cd : W6.CoverData n q V) {A_V : Set (Cn (W6.Nq n q))}
    (hA_sub : A_V ⊆ W6.goodSet V cd) (hA_open : IsOpen A_V)
    (a₀ : Cn (W6.Nq n q)) (ha₀ : a₀ ∈ A_V) :
    ∃ C : W6.Prop31Chart n q V,
      C.a₀ = a₀ ∧
      Metric.ball a₀ C.σ ⊆ A_V ∧
      (∀ a ∈ Metric.ball a₀ C.σ, ∀ k : Fin C.P,
        W6.ord (fun ζ : ℂ => C.γ k (ζ, a)) = (C.e k : ℕ∞)) ∧
      (∀ k : Fin C.P,
        ∃ (t₀ : Cn (q - 1)) (u₀ : Cn (n - q)) (ε₀ δ₀ ε₁ : ℝ)
          (h_s : Cn (q - 1) → Cn (n - q))
          (r_s : ℂ × Cn (q - 1) → Cn (n - q))
          (t_star : ℂ × Cn (W6.Nq n q) → Cn (q - 1)),
          W6.tildeD cd.d (W6.joinTU (n := q) (q := q) t₀ 1 0) ≠ 0 ∧
          0 < ε₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
          C.ϱ k ≤ δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)) ∧
          h_s t₀ = u₀ ∧
          DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀) ∧
          DifferentiableOn ℂ r_s
            (W6.disc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ×ˢ
              Metric.ball t₀ ε₀) ∧
          DifferentiableOn ℂ t_star
            (W6.disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ) ∧
          Set.MapsTo t_star
            (W6.disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ)
            (Metric.ball t₀ ε₁) ∧
          t_star (0, C.a₀) = t₀ ∧
          (let G : ℂ × Cn (q - 1) → Cn n := fun p =>
             W6.joinTU (n := n) (q := q) ((p.1 ^ C.e k) • p.2) (p.1 ^ C.e k)
               ((p.1 ^ C.e k) • h_s p.2 + (p.1 ^ (C.e k + 1)) • r_s p)
           let F : Cn (q - 1) → ℂ × Cn (W6.Nq n q) → Cn (q - 1) :=
             fun t p =>
               Cn.mk fun i : Fin (q - 1) =>
                 t i - W6.planeCoeff p.2 i ⟨0, by omega⟩ -
                   ∑ l : Fin (n - q),
                     W6.planeCoeff p.2 i ⟨l.val + 1, by omega⟩ *
                       (h_s t l + p.1 * r_s (p.1, t) l)
           G '' (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ×ˢ
               Metric.ball t₀ ε₀) ⊆ cd.repVq ∧
           Set.InjOn G
             (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ×ˢ
               Metric.ball t₀ ε₀) ∧
           (∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ W6.disc (C.ϱ k),
             C.γ k (ζ, a) = G (ζ, t_star (ζ, a))) ∧
           (∀ ζ ∈ W6.disc (C.ϱ k), ∀ a ∈ Metric.ball C.a₀ C.σ,
             ∀ t ∈ Metric.ball t₀ ε₁,
               F t (ζ, a) = 0 ↔ t = t_star (ζ, a)) ∧
           Function.Bijective
             (fderiv ℂ (fun t : Cn (q - 1) => F t (0, C.a₀)) t₀))) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have ha₀_good : a₀ ∈ W6.goodSet V cd := hA_sub ha₀
  -- Step 2: Enumerate {y_1, ..., y_D} = P(S_{a₀}) ∩ P(C₀(V_q)) and compute ε_*.
  let Ia : Set (W6.ProjCn n) :=
    W6.projOfSet (W6.planeSubspace a₀ : Set (Cn n)) ∩
      W6.projOfSet (W6.tangentCone (V.purePart q))
  have hIa_fin : Ia.Finite := ha₀_good.2.2.1
  let : Fintype ↥Ia := hIa_fin.fintype
  let D : ℕ := Fintype.card ↥Ia
  let eY : Fin D ≃ ↥Ia := (Fintype.equivFin ↥Ia).symm
  let y : Fin D → W6.ProjCn n := fun i => (eY i).1
  have hy_inj : Function.Injective y := Subtype.val_injective.comp eY.injective
  have hy_eq : Ia = Set.range y := by
    ext w
    constructor
    · intro hw
      exact ⟨eY.symm ⟨w, hw⟩, by simp [y]⟩
    · rintro ⟨i, rfl⟩
      exact (eY i).2
  let p_y : Fin D → Cn (q - 1) × Cn (n - q) := fun i =>
    Classical.choose ((W6.localSlice hq2 hq_le hV hadm cd ha₀_good (eY i).2).1.exists)
  let t_y : Fin D → Cn (q - 1) := fun i => (p_y i).1
  let u_y : Fin D → Cn (n - q) := fun i => (p_y i).2
  have hp_spec : ∀ i : Fin D,
      ∃ hne : W6.joinTU (n := n) (q := q) (t_y i) 1 (u_y i) ≠ 0,
        W6.ProjCn.mk (W6.joinTU (n := n) (q := q) (t_y i) 1 (u_y i)) hne = y i ∧
        W6.tildeD cd.d (W6.joinTU (n := q) (q := q) (t_y i) 1 0) ≠ 0 :=
    fun i => Classical.choose_spec
      ((W6.localSlice hq2 hq_le hV hadm cd ha₀_good (eY i).2).1.exists)
  have hne_y : ∀ i : Fin D, W6.joinTU (n := n) (q := q) (t_y i) 1 (u_y i) ≠ 0 :=
    fun i => (hp_spec i).choose
  have hy_mk : ∀ i : Fin D,
      W6.ProjCn.mk (W6.joinTU (n := n) (q := q) (t_y i) 1 (u_y i)) (hne_y i) = y i :=
    fun i => (hp_spec i).choose_spec.1
  have htd_y : ∀ i : Fin D, W6.tildeD cd.d (W6.joinTU (n := q) (q := q) (t_y i) 1 0) ≠ 0 :=
    fun i => (hp_spec i).choose_spec.2
  let pairs : Finset (Fin D × Fin D) := Finset.univ.filter fun p => p.1 ≠ p.2
  let ε_star : ℝ :=
    if hne : pairs.Nonempty then
      (1 / 2 : ℝ) * pairs.inf' hne fun p => ‖t_y p.1 - t_y p.2‖ + ‖u_y p.1 - u_y p.2‖
    else 1
  have hε_star : 0 < ε_star := by
    dsimp [ε_star]
    split_ifs with hne
    · refine mul_pos (by norm_num) ((Finset.lt_inf'_iff _).mpr fun p hp => ?_)
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      by_contra hle
      push Not at hle
      have ht0 : ‖t_y p.1 - t_y p.2‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg (u_y p.1 - u_y p.2)]) (norm_nonneg _)
      have hu0 : ‖u_y p.1 - u_y p.2‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg (t_y p.1 - t_y p.2)]) (norm_nonneg _)
      have ht_eq : t_y p.1 = t_y p.2 := sub_eq_zero.mp (norm_eq_zero.mp ht0)
      have hu_eq : u_y p.1 = u_y p.2 := sub_eq_zero.mp (norm_eq_zero.mp hu0)
      have hy_same : y p.1 = y p.2 := by
        rw [← hy_mk p.1, ← hy_mk p.2]
        congr 1
        simp [ht_eq, hu_eq]
      exact hp_ne (hy_inj hy_same)
    · norm_num
  have hε_sep : ∀ i j : Fin D, i ≠ j →
      2 * ε_star ≤ ‖t_y i - t_y j‖ + ‖u_y i - u_y j‖ := by
    intro i j hij
    have hp_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hne : pairs.Nonempty := ⟨(i, j), hp_mem⟩
    have hval : 2 * ε_star =
        pairs.inf' hne (fun p => ‖t_y p.1 - t_y p.2‖ + ‖u_y p.1 - u_y p.2‖) := by
      simp only [ε_star, dite_eq_left hne]
      ring
    rw [hval]
    exact Finset.inf'_le _ hp_mem
  -- Step 3: Apply baseCone + sheets + localSlice at each y_i with ε_*.
  obtain ⟨SD⟩ : Nonempty ((i : Fin D) → LocalSliceData hq2 hq_le cd a₀ (t_y i) (u_y i) ε_star) :=
    ⟨fun i => Classical.choice
      (buildLocalSliceData hq2 hq_le hV hadm cd ha₀_good (eY i).2 (t_y i) (u_y i)
        (hne_y i) (hy_mk i) hε_star)⟩
  -- Step 4: Apply coneEstimate(c) to V_{<q} and S_a to get σ₃, ρ₃.
  let ℓ : Cn (W6.Nq n q) → Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ) := fun a i =>
    { toFun := fun z => z ⟨i.val, by omega⟩ -
        ∑ j : Fin (n + 1 - q), W6.planeCoeff a i j * z ⟨q - 1 + j.val, by omega⟩
      map_add' := fun z₁ z₂ => by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c z => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hℓ_cont : ∀ (i : Fin (q - 1)) (z : Cn n), Continuous (fun a : Cn (W6.Nq n q) => ℓ a i z) := by
    intro i z
    refine continuous_const.sub (continuous_finsetSum Finset.univ fun j _ => ?_)
    have hcoeff : Continuous (fun a : Cn (W6.Nq n q) => W6.planeCoeff a i j) :=
      PiLp.continuous_apply 2 (fun _ : Fin (W6.Nq n q) => ℂ) (finProdFinEquiv (i, j))
    exact hcoeff.mul continuous_const
  have hL_eq : ∀ a : Cn (W6.Nq n q),
      {z : Cn n | ∀ i : Fin (q - 1), ℓ a i z = 0} = (W6.planeSubspace a : Set (Cn n)) := by
    intro a
    ext z
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, W6.mem_planeSubspace_iff hq1 hq_le]
    refine forall_congr' fun i => ?_
    exact sub_eq_zero
  have hG1_ℓ : {z : Cn n | ∀ i : Fin (q - 1), ℓ a₀ i z = 0} ∩
      W6.tangentCone (V.lowerPart q) ⊆ {(0 : Cn n)} := by
    rw [hL_eq a₀]
    exact ha₀_good.1
  obtain ⟨σ₃, ρ₃, hσ₃, hρ₃, hstep4_raw⟩ :=
    (W6.coneEstimate.{0} (n := n)).2.2.2.2 ℓ hℓ_cont (W6.SetGerm.ofSet_rep (V.lowerPart q))
      a₀ hG1_ℓ
  have hstep4 : ∀ a ∈ Metric.ball a₀ σ₃,
      (V.lowerPart q).rep ∩ (W6.planeChart hq1 a : Set (Cn n)) ∩
        Metric.ball (0 : Cn n) ρ₃ ⊆ {(0 : Cn n)} := by
    intro a ha
    have hdist : dist a a₀ < σ₃ := Metric.mem_ball.mp ha
    have hsub := (hstep4_raw a hdist).1
    have hSa_eq : (W6.planeChart hq1 a : Set (Cn n)) = (W6.planeSubspace a : Set (Cn n)) :=
      congrArg (fun S : Submodule ℂ (Cn n) => (S : Set (Cn n)))
        (W6.coe_planeChart_of_le hq1 hq_le a)
    rwa [hSa_eq, ← hL_eq a]
  -- Step 5: Combine radii σ, ρ using exclusion and open A_V, and package branches.
  let repV : Set (Cn n) := cd.repVq ∪ (V.lowerPart q).rep
  have hgerm_repV : W6.SetGerm.ofSet repV = V := by
    rw [W6.SetGerm.ofSet_union, cd.germ_repVq, W6.SetGerm.ofSet_rep]
    exact (Cited.analyticGerms_purePart_lowerPart hV).1.symm
  have h0_Vq : (0 : Cn n) ∈ cd.repVq := by
    have h0mem : (0 : Cn n) ∈ ({(0 : Cn n)} : Set (Cn n)) := Set.mem_singleton 0
    rw [← cd.fiber_zero] at h0mem
    exact h0mem.1
  let U_y : Fin D → Set (Cn n) := fun i =>
    {z : Cn n |
      0 < ‖z ⟨q - 1, by omega⟩‖ ∧
      ‖z ⟨q - 1, by omega⟩‖ < (SD i).δ₁ ∧
      ‖W6.kappaT q z - t_y i‖ < (SD i).ε₁ ∧
      ‖W6.kappaU q z - u_y i‖ < (SD i).b}
  obtain ⟨σ₂, ρ₂, hσ₂, hρ₂, hexcl⟩ :=
    W6.exclusion hq2 hq_le hV hadm cd ha₀_good hy_eq hne_y hy_mk
      (fun i => ⟨(SD i).hε₁, (SD i).hb, (SD i).hδ₁⟩) hgerm_repV
  obtain ⟨σ_AV, hσ_AV, hball_AV⟩ := Metric.isOpen_iff.mp hA_open a₀ ha₀
  let σ₁_min : ℝ :=
    if hD : (Finset.univ : Finset (Fin D)).Nonempty then
      Finset.univ.inf' hD (fun i => (SD i).σ₁)
    else 1
  have hσ₁_min : 0 < σ₁_min := by
    dsimp [σ₁_min]
    split_ifs with hD
    · exact (Finset.lt_inf'_iff _).mpr fun i _ => (SD i).hσ₁
    · norm_num
  let σ : ℝ := min σ_AV (min σ₂ (min σ₃ σ₁_min))
  have hσ : 0 < σ := lt_min hσ_AV (lt_min hσ₂ (lt_min hσ₃ hσ₁_min))
  let ρ : ℝ := min ρ₂ ρ₃
  have hρ : 0 < ρ := lt_min hρ₂ hρ₃
  have hσ_le_AV : σ ≤ σ_AV := min_le_left _ _
  have hσ_le_2 : σ ≤ σ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_le_3 : σ ≤ σ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_le_1 : ∀ i : Fin D, σ ≤ (SD i).σ₁ := by
    intro i
    have h1 : σ ≤ σ₁_min := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hD : (Finset.univ : Finset (Fin D)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have h2 : σ₁_min ≤ (SD i).σ₁ := by
      simp only [σ₁_min, dite_eq_left hD]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    exact h1.trans h2
  let BranchIdx := Σ i : Fin D, {k : Fin (SD i).K // (SD i).h k (t_y i) = u_y i}
  obtain ⟨P_loc, ⟨eIdx⟩⟩ : ∃ P_loc : ℕ, Nonempty (Fin P_loc ≃ BranchIdx) :=
    ⟨Fintype.card BranchIdx, ⟨(Fintype.equivFin BranchIdx).symm⟩⟩
  let e_branch : BranchIdx → ℕ := fun br => (SD br.1).e br.2.1
  let ϱ_branch : BranchIdx → ℝ := fun br =>
    (SD br.1).δ₁ ^ ((1 : ℝ) / ((SD br.1).e br.2.1 : ℝ))
  let γ_branch : BranchIdx → ℂ × Cn (W6.Nq n q) → Cn n := fun br qpair =>
    W6.joinTU (n := n) (q := q)
      ((qpair.1 ^ (SD br.1).e br.2.1) • (SD br.1).t_sol br.2.1 qpair)
      (qpair.1 ^ (SD br.1).e br.2.1)
      ((qpair.1 ^ (SD br.1).e br.2.1) • (SD br.1).h br.2.1 ((SD br.1).t_sol br.2.1 qpair) +
        (qpair.1 ^ ((SD br.1).e br.2.1 + 1)) •
          (SD br.1).r br.2.1 (qpair.1, (SD br.1).t_sol br.2.1 qpair))
  let Γ_branch : BranchIdx → ℂ × Cn (W6.Nq n q) → Cn n := fun br qpair =>
    W6.joinTU (n := n) (q := q)
      ((SD br.1).t_sol br.2.1 qpair) 1
      ((SD br.1).h br.2.1 ((SD br.1).t_sol br.2.1 qpair) +
        qpair.1 • (SD br.1).r br.2.1 (qpair.1, (SD br.1).t_sol br.2.1 qpair))
  let e_loc : Fin P_loc → ℕ := fun p => e_branch (eIdx p)
  have he_loc : ∀ p : Fin P_loc, 1 ≤ e_loc p := fun p => (SD (eIdx p).1).he (eIdx p).2.1
  let ϱ_loc : Fin P_loc → ℝ := fun p => ϱ_branch (eIdx p)
  have hϱ_loc : ∀ p : Fin P_loc, 0 < ϱ_loc p := fun p =>
    Real.rpow_pos_of_pos (SD (eIdx p).1).hδ₁ _
  let γ_loc : Fin P_loc → ℂ × Cn (W6.Nq n q) → Cn n := fun p => γ_branch (eIdx p)
  let Γ_loc : Fin P_loc → ℂ × Cn (W6.Nq n q) → Cn n := fun p => Γ_branch (eIdx p)
  have hγ_factor : ∀ (a : Cn (W6.Nq n q)) (p : Fin P_loc) (ζ : ℂ),
      γ_loc p (ζ, a) = (ζ ^ e_loc p) • Γ_loc p (ζ, a) := by
    intro a p ζ
    dsimp [γ_loc, Γ_loc, e_loc, γ_branch, Γ_branch, e_branch]
    rw [smul_joinTU, mul_one, smul_add, pow_succ, mul_smul]
  have hγ_zero : ∀ (a : Cn (W6.Nq n q)) (p : Fin P_loc), γ_loc p (0, a) = 0 := by
    intro a p
    have hep : e_loc p ≠ 0 := Nat.ne_of_gt (he_loc p)
    rw [hγ_factor a p 0, zero_pow hep, zero_smul]
  have hγ_coord : ∀ (a : Cn (W6.Nq n q)) (p : Fin P_loc) (ζ : ℂ),
      γ_loc p (ζ, a) ⟨q - 1, by omega⟩ = ζ ^ e_loc p := by
    intro a p ζ
    have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hq_le⟩
    have hlt : ¬ (q - 1 < q - 1) := by omega
    dsimp [γ_loc, e_loc, γ_branch, e_branch]
    rw [W6.joinTU, dite_eq_left hcond]
    simp only [dite_eq_right hlt, ↓reduceDIte]
  have hγ_diff : ∀ p : Fin P_loc,
      DifferentiableOn ℂ (γ_loc p) (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) := by
    intro p
    let i := (eIdx p).1
    let k := (eIdx p).2.1
    have hkJ : k ∈ ({k' : Fin (SD i).K | (SD i).h k' (t_y i) = u_y i} : Set (Fin (SD i).K)) :=
      (eIdx p).2.2
    have hdom_sub : W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ ⊆
        W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ (SD i).σ₁ :=
      Set.prod_mono_right (Metric.ball_subset_ball (hσ_le_1 i))
    have ht_diff : DifferentiableOn ℂ ((SD i).t_sol k)
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) :=
      ((SD i).ht_diff_maps k hkJ).1.mono hdom_sub
    have ht_maps : Set.MapsTo ((SD i).t_sol k)
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) (Metric.ball (t_y i) (SD i).ε₀) :=
      fun qpair hqpair =>
        Metric.ball_subset_ball (SD i).hε₁_le
          (((SD i).ht_diff_maps k hkJ).2 (hdom_sub hqpair))
    have hfst : DifferentiableOn ℂ (fun qpair : ℂ × Cn (W6.Nq n q) => qpair.1)
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) := differentiable_fst.differentiableOn
    have hh_comp : DifferentiableOn ℂ (fun qpair => (SD i).h k ((SD i).t_sol k qpair))
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) :=
      ((SD i).hh k).comp ht_diff ht_maps
    have hr_maps : Set.MapsTo (fun qpair : ℂ × Cn (W6.Nq n q) => (qpair.1, (SD i).t_sol k qpair))
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ)
        (W6.disc ((SD i).δ₀ ^ ((1 : ℝ) / ((SD i).e k : ℝ))) ×ˢ Metric.ball (t_y i) (SD i).ε₀) := by
      intro qpair hqpair
      have hϱ_le : ϱ_loc p ≤ (SD i).δ₀ ^ ((1 : ℝ) / ((SD i).e k : ℝ)) :=
        Real.rpow_le_rpow (SD i).hδ₁.le (SD i).hδ₁_le (by positivity)
      exact ⟨Metric.ball_subset_ball hϱ_le hqpair.1, ht_maps hqpair⟩
    have hr_comp : DifferentiableOn ℂ (fun qpair => (SD i).r k (qpair.1, (SD i).t_sol k qpair))
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) :=
      ((SD i).hr k).comp (hfst.prodMk ht_diff) hr_maps
    have hpow1 : DifferentiableOn ℂ (fun qpair : ℂ × Cn (W6.Nq n q) => qpair.1 ^ (SD i).e k)
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) := hfst.pow ((SD i).e k)
    have hpow2 : DifferentiableOn ℂ (fun qpair : ℂ × Cn (W6.Nq n q) => qpair.1 ^ ((SD i).e k + 1))
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) := hfst.pow ((SD i).e k + 1)
    have hprod : DifferentiableOn ℂ
        (fun qpair : ℂ × Cn (W6.Nq n q) =>
          ((qpair.1 ^ (SD i).e k) • (SD i).t_sol k qpair,
           qpair.1 ^ (SD i).e k,
           (qpair.1 ^ (SD i).e k) • (SD i).h k ((SD i).t_sol k qpair) +
             (qpair.1 ^ ((SD i).e k + 1)) • (SD i).r k (qpair.1, (SD i).t_sol k qpair)))
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) :=
      (hpow1.smul ht_diff).prodMk (hpow1.prodMk ((hpow1.smul hh_comp).add (hpow2.smul hr_comp)))
    exact (joinTUCLM n q).differentiable.comp_differentiableOn hprod
  have hΓ_diff : ∀ p : Fin P_loc,
      DifferentiableOn ℂ (Γ_loc p) (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) := by
    intro p
    let i := (eIdx p).1
    let k := (eIdx p).2.1
    have hkJ : k ∈ ({k' : Fin (SD i).K | (SD i).h k' (t_y i) = u_y i} : Set (Fin (SD i).K)) :=
      (eIdx p).2.2
    have hdom_sub : W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ ⊆
        W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ (SD i).σ₁ :=
      Set.prod_mono_right (Metric.ball_subset_ball (hσ_le_1 i))
    have ht_diff : DifferentiableOn ℂ ((SD i).t_sol k)
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) :=
      ((SD i).ht_diff_maps k hkJ).1.mono hdom_sub
    have ht_maps : Set.MapsTo ((SD i).t_sol k)
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) (Metric.ball (t_y i) (SD i).ε₀) :=
      fun qpair hqpair =>
        Metric.ball_subset_ball (SD i).hε₁_le
          (((SD i).ht_diff_maps k hkJ).2 (hdom_sub hqpair))
    have hfst : DifferentiableOn ℂ (fun qpair : ℂ × Cn (W6.Nq n q) => qpair.1)
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) := differentiable_fst.differentiableOn
    have hh_comp : DifferentiableOn ℂ (fun qpair => (SD i).h k ((SD i).t_sol k qpair))
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) :=
      ((SD i).hh k).comp ht_diff ht_maps
    have hr_maps : Set.MapsTo (fun qpair : ℂ × Cn (W6.Nq n q) => (qpair.1, (SD i).t_sol k qpair))
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ)
        (W6.disc ((SD i).δ₀ ^ ((1 : ℝ) / ((SD i).e k : ℝ))) ×ˢ Metric.ball (t_y i) (SD i).ε₀) := by
      intro qpair hqpair
      have hϱ_le : ϱ_loc p ≤ (SD i).δ₀ ^ ((1 : ℝ) / ((SD i).e k : ℝ)) :=
        Real.rpow_le_rpow (SD i).hδ₁.le (SD i).hδ₁_le (by positivity)
      exact ⟨Metric.ball_subset_ball hϱ_le hqpair.1, ht_maps hqpair⟩
    have hr_comp : DifferentiableOn ℂ (fun qpair => (SD i).r k (qpair.1, (SD i).t_sol k qpair))
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) :=
      ((SD i).hr k).comp (hfst.prodMk ht_diff) hr_maps
    have hprod : DifferentiableOn ℂ
        (fun qpair : ℂ × Cn (W6.Nq n q) =>
          ((SD i).t_sol k qpair, (1 : ℂ),
           (SD i).h k ((SD i).t_sol k qpair) +
             qpair.1 • (SD i).r k (qpair.1, (SD i).t_sol k qpair)))
        (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) :=
      ht_diff.prodMk ((differentiableOn_const (1 : ℂ)).prodMk (hh_comp.add (hfst.smul hr_comp)))
    exact (joinTUCLM n q).differentiable.comp_differentiableOn hprod
  have hγ_mem_plane : ∀ a ∈ Metric.ball a₀ σ, ∀ p : Fin P_loc, ∀ ζ ∈ W6.disc (ϱ_loc p),
      γ_loc p (ζ, a) ∈ W6.planeChart hq1 a := by
    intro a ha p ζ hζ
    let i := (eIdx p).1
    let k := (eIdx p).2.1
    have hkJ : k ∈ ({k' : Fin (SD i).K | (SD i).h k' (t_y i) = u_y i} : Set (Fin (SD i).K)) :=
      (eIdx p).2.2
    have ha_i : a ∈ Metric.ball a₀ (SD i).σ₁ := Metric.ball_subset_ball (hσ_le_1 i) ha
    exact (((SD i).ha_props a ha_i).1 k hkJ).1 ζ hζ
  have hγ_mem_Uy_Vq : ∀ a ∈ Metric.ball a₀ σ, ∀ p : Fin P_loc,
      (fun ζ : ℂ => γ_loc p (ζ, a)) '' W6.puncturedDisc (ϱ_loc p) ⊆
        U_y (eIdx p).1 ∩ cd.repVq := by
    intro a ha p
    let i := (eIdx p).1
    let k := (eIdx p).2.1
    have hkJ : k ∈ ({k' : Fin (SD i).K | (SD i).h k' (t_y i) = u_y i} : Set (Fin (SD i).K)) :=
      (eIdx p).2.2
    have ha_i : a ∈ Metric.ball a₀ (SD i).σ₁ := Metric.ball_subset_ball (hσ_le_1 i) ha
    exact (((SD i).ha_props a ha_i).1 k hkJ).2
  have hγ_mem_V : ∀ a ∈ Metric.ball a₀ σ, ∀ p : Fin P_loc, ∀ ζ ∈ W6.disc (ϱ_loc p),
      γ_loc p (ζ, a) ∈ repV := by
    intro a ha p ζ hζ
    by_cases hζ0 : ζ = 0
    · subst hζ0
      rw [hγ_zero a p]
      exact Or.inl h0_Vq
    · exact Or.inl (hγ_mem_Uy_Vq a ha p ⟨ζ, ⟨hζ, hζ0⟩, rfl⟩).2
  have hγ_injOn : ∀ a ∈ Metric.ball a₀ σ, ∀ p : Fin P_loc,
      Set.InjOn (fun ζ : ℂ => γ_loc p (ζ, a)) (W6.disc (ϱ_loc p)) := by
    intro a ha p
    let i := (eIdx p).1
    let k := (eIdx p).2.1
    have hkJ : k ∈ ({k' : Fin (SD i).K | (SD i).h k' (t_y i) = u_y i} : Set (Fin (SD i).K)) :=
      (eIdx p).2.2
    have ha_i : a ∈ Metric.ball a₀ (SD i).σ₁ := Metric.ball_subset_ball (hσ_le_1 i) ha
    exact ((SD i).ha_props a ha_i).2.2.2 k hkJ
  -- Step 6: Verify (iii) covering and pairwise disjointness.
  have hU_disj : ∀ i₁ i₂ : Fin D, i₁ ≠ i₂ → Disjoint (U_y i₁) (U_y i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have ht_lt : ‖t_y i₁ - t_y i₂‖ < (SD i₁).ε₁ + (SD i₂).ε₁ := by
      calc ‖t_y i₁ - t_y i₂‖
          = ‖(t_y i₁ - W6.kappaT q z) + (W6.kappaT q z - t_y i₂)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖t_y i₁ - W6.kappaT q z‖ + ‖W6.kappaT q z - t_y i₂‖ := norm_add_le _ _
        _ = ‖W6.kappaT q z - t_y i₁‖ + ‖W6.kappaT q z - t_y i₂‖ := by rw [norm_sub_rev]
        _ < (SD i₁).ε₁ + (SD i₂).ε₁ := add_lt_add hz₁.2.2.1 hz₂.2.2.1
    have hu_lt : ‖u_y i₁ - u_y i₂‖ < (SD i₁).b + (SD i₂).b := by
      calc ‖u_y i₁ - u_y i₂‖
          = ‖(u_y i₁ - W6.kappaU q z) + (W6.kappaU q z - u_y i₂)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖u_y i₁ - W6.kappaU q z‖ + ‖W6.kappaU q z - u_y i₂‖ := norm_add_le _ _
        _ = ‖W6.kappaU q z - u_y i₁‖ + ‖W6.kappaU q z - u_y i₂‖ := by rw [norm_sub_rev]
        _ < (SD i₁).b + (SD i₂).b := add_lt_add hz₁.2.2.2 hz₂.2.2.2
    have hsum_lt : ‖t_y i₁ - t_y i₂‖ + ‖u_y i₁ - u_y i₂‖ < 2 * ε_star := by
      have h1 : (SD i₁).ε₁ + (SD i₁).b < ε_star := (SD i₁).hε₁b
      have h2 : (SD i₂).ε₁ + (SD i₂).b < ε_star := (SD i₂).hε₁b
      linarith
    exact not_le_of_gt hsum_lt (hε_sep i₁ i₂ hne)
  have hbranches_disj : ∀ a ∈ Metric.ball a₀ σ,
      Pairwise fun p₁ p₂ : Fin P_loc =>
        Disjoint ((fun ζ : ℂ => γ_loc p₁ (ζ, a)) '' W6.puncturedDisc (ϱ_loc p₁))
          ((fun ζ : ℂ => γ_loc p₂ (ζ, a)) '' W6.puncturedDisc (ϱ_loc p₂)) := by
    intro a ha p₁ p₂ hne
    rcases h1 : eIdx p₁ with ⟨i₁, k₁, hk₁⟩
    rcases h2 : eIdx p₂ with ⟨i₂, k₂, hk₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      have hk_ne : k₁ ≠ k₂ := by
        intro hkeq
        apply hne
        apply eIdx.injective
        rw [h1, h2]
        congr 1
        exact Subtype.ext hkeq
      have ha_i : a ∈ Metric.ball a₀ (SD i₁).σ₁ := Metric.ball_subset_ball (hσ_le_1 i₁) ha
      have hpd := ((SD i₁).ha_props a ha_i).2.2.1
      have hdisj := hpd hk₁ hk₂ hk_ne
      dsimp [Function.onFun] at hdisj
      dsimp only [γ_loc, ϱ_loc]
      rw [h1, h2]
      exact hdisj
    · have hi' : (eIdx p₁).1 ≠ (eIdx p₂).1 := by simpa [h1, h2] using hi
      exact (hU_disj (eIdx p₁).1 (eIdx p₂).1 hi').mono
        ((hγ_mem_Uy_Vq a ha p₁).trans Set.inter_subset_left)
        ((hγ_mem_Uy_Vq a ha p₂).trans Set.inter_subset_left)
  have hslice_cover : ∀ a ∈ Metric.ball a₀ σ,
      (repV ∩ (W6.planeChart hq1 a : Set (Cn n))) ∩ Metric.ball (0 : Cn n) ρ ⊆
        {(0 : Cn n)} ∪ ⋃ p : Fin P_loc,
          (fun ζ : ℂ => γ_loc p (ζ, a)) '' W6.puncturedDisc (ϱ_loc p) := by
    intro a ha z ⟨⟨hz_rep, hz_S⟩, hz_ball⟩
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hz_ball2 : z ∈ Metric.ball (0 : Cn n) ρ₂ :=
        Metric.ball_subset_ball (min_le_left _ _) hz_ball
      have hz_ball3 : z ∈ Metric.ball (0 : Cn n) ρ₃ :=
        Metric.ball_subset_ball (min_le_right _ _) hz_ball
      have ha2 : a ∈ Metric.ball a₀ σ₂ := Metric.ball_subset_ball hσ_le_2 ha
      have ha3 : a ∈ Metric.ball a₀ σ₃ := Metric.ball_subset_ball hσ_le_3 ha
      have hz_in_U : z ∈ ⋃ i : Fin D, U_y i :=
        hexcl a ha2 ⟨⟨⟨hz_rep, hz_S⟩, hz_ball2⟩, hz0⟩
      obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz_in_U
      have hz_Vq : z ∈ cd.repVq := by
        rcases hz_rep with hq | hlt
        · exact hq
        · exfalso
          exact hz0 (Set.mem_singleton_iff.mp (hstep4 a ha3 ⟨⟨hlt, hz_S⟩, hz_ball3⟩))
      have ha_i : a ∈ Metric.ball a₀ (SD i).σ₁ := Metric.ball_subset_ball (hσ_le_1 i) ha
      have hz_slice : z ∈ cd.repVq ∩ (W6.planeChart hq1 a : Set (Cn n)) ∩ U_y i :=
        ⟨⟨hz_Vq, hz_S⟩, hzi⟩
      rw [((SD i).ha_props a ha_i).2.1] at hz_slice
      obtain ⟨k, hk_mem⟩ := Set.mem_iUnion.mp hz_slice
      obtain ⟨hkJ, hzk⟩ := Set.mem_iUnion.mp hk_mem
      let p : Fin P_loc := eIdx.symm ⟨i, ⟨k, hkJ⟩⟩
      refine Set.mem_iUnion.mpr ⟨p, ?_⟩
      dsimp only [γ_loc, ϱ_loc]
      rw [show eIdx p = ⟨i, ⟨k, hkJ⟩⟩ from eIdx.apply_symm_apply _]
      exact hzk
  -- Steps 7-10: Dimension and component identification for each a ∈ B(a₀, σ).
  have hcomp : ∀ a ∈ Metric.ball a₀ σ,
      let X := V ⊓ W6.SetGerm.ofSet (W6.planeChart hq1 a : Set (Cn n))
      (X.IsAnalyticGerm ∧ ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ)) ∧
      X.irredComponents =
        Set.range (fun p : Fin P_loc =>
          W6.SetGerm.ofSet ((fun ζ : ℂ => γ_loc p (ζ, a)) '' W6.disc (ϱ_loc p))) ∧
      Function.Injective
        (fun p : Fin P_loc =>
          (W6.SetGerm.ofSet ((fun ζ : ℂ => γ_loc p (ζ, a)) '' W6.disc (ϱ_loc p)) : W6.SetGerm0 n)) ∧
      1 ≤ P_loc := by
    intro a ha X
    have ha_AV : a ∈ A_V := hball_AV (Metric.ball_subset_ball hσ_le_AV ha)
    have ha_good : a ∈ W6.goodSet V cd := hA_sub ha_AV
    have ha3 : a ∈ Metric.ball a₀ σ₃ := Metric.ball_subset_ball hσ_le_3 ha
    have hSa_eq : (W6.planeChart hq1 a : Set (Cn n)) = (W6.planeSubspace a : Set (Cn n)) :=
      congrArg (fun S : Submodule ℂ (Cn n) => (S : Set (Cn n)))
        (W6.coe_planeChart_of_le hq1 hq_le a)
    have hX_ana : X.IsAnalyticGerm := hV.1.inf (W6.SetGerm.isAnalyticGerm_submodule _)
    have hVlt_inter_le0 : V.lowerPart q ⊓ W6.SetGerm.ofSet (W6.planeChart hq1 a : Set (Cn n)) ≤
        W6.SetGerm.ofSet {(0 : Cn n)} := by
      rw [← W6.SetGerm.ofSet_rep (V.lowerPart q), ← W6.SetGerm.ofSet_inter, W6.SetGerm.ofSet_le_iff]
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Cn n) hρ₃) fun z hz hmem => ?_
      exact hstep4 a ha3 ⟨hmem, hz⟩
    have h0_inter_Vq : W6.SetGerm.ofSet {(0 : Cn n)} ≤
        V.purePart q ⊓ W6.SetGerm.ofSet (W6.planeChart hq1 a : Set (Cn n)) := by
      rw [← cd.germ_repVq, ← W6.SetGerm.ofSet_inter, W6.SetGerm.ofSet_le_iff]
      refine Filter.Eventually.of_forall fun z hz => ?_
      rcases Set.mem_singleton_iff.mp hz with rfl
      refine ⟨h0_Vq, ?_⟩
      change (0 : Cn n) ∈ (W6.planeChart hq1 a).subspace
      exact (W6.planeChart hq1 a).subspace.zero_mem
    have hX_eq_pure : X = V.purePart q ⊓ W6.SetGerm.ofSet (W6.planeChart hq1 a : Set (Cn n)) := by
      have hsplit : V = V.purePart q ⊔ V.lowerPart q :=
        (Cited.analyticGerms_purePart_lowerPart hV).1
      calc X = (V.purePart q ⊔ V.lowerPart q) ⊓
              W6.SetGerm.ofSet (W6.planeChart hq1 a : Set (Cn n)) := by
            dsimp [X]; rw [← hsplit]
        _ = (V.purePart q ⊓ W6.SetGerm.ofSet (W6.planeChart hq1 a : Set (Cn n))) ⊔
              (V.lowerPart q ⊓ W6.SetGerm.ofSet (W6.planeChart hq1 a : Set (Cn n))) :=
            inf_sup_right _ _ _
        _ = V.purePart q ⊓ W6.SetGerm.ofSet (W6.planeChart hq1 a : Set (Cn n)) :=
            sup_eq_left.mpr (hVlt_inter_le0.trans h0_inter_Vq)
    -- Step 7: dim X ≤ 1.
    have hstep7 : X.dimWithBot ≤ (1 : WithBot ℕ) := by
      have hsub_tc : W6.tangentCone X ⊆
          (W6.planeSubspace a : Set (Cn n)) ∩ W6.tangentCone (V.purePart q) := by
        rw [hX_eq_pure, hSa_eq]
        intro z hz
        have hz' := (W6.coneEstimate.{0} (n := n)).2.2.1 (V.purePart q) (W6.planeSubspace a) hz
        exact ⟨hz'.2, hz'.1⟩
      exact Cited.tangentCone_dimWithBot_le_one hX_ana ha_good.2.2.1 hsub_tc
    -- Step 8: Every component of X has dimension 1.
    have hstep8 : ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ) := by
      intro C hC
      have hC_ge : (1 : WithBot ℕ) ≤ C.dimWithBot := by
        have hC' : C ∈ (V.purePart q ⊓ W6.SetGerm.ofSet (W6.planeChart hq1 a : Set (Cn n))).irredComponents := by
          rwa [← hX_eq_pure]
        have hdim_ge := Cited.analyticGerms_gr_dim_ge
          (Cited.analyticGerms_purePart_lowerPart hV).2.1 (W6.planeChart hq1 a) C hC'
        have heq1 : q - (n - (n + 1 - q)) = 1 := by omega
        rwa [heq1] at hdim_ge
      have hC_le : C.dimWithBot ≤ (1 : WithBot ℕ) :=
        (Cited.analyticGerms_dimWithBot_le_of_le hC.1.1 hX_ana hC.2.1).trans hstep7
      exact le_antisymm hC_le hC_ge
    -- Steps 9-10: Curve germ factorization and component bijection.
    have hrepX' : W6.SetGerm.ofSet (repV ∩ (W6.planeChart hq1 a : Set (Cn n))) = X := by
      rw [W6.SetGerm.ofSet_inter, hgerm_repV]
    have hγ_slice_diff : ∀ p : Fin P_loc,
        DifferentiableOn ℂ (fun ζ => γ_loc p (ζ, a)) (W6.disc (ϱ_loc p)) :=
      fun p => (hγ_diff p).comp (differentiable_id.prodMk (differentiable_const a)).differentiableOn
        fun _ hζ => ⟨hζ, ha⟩
    have hγ_nc : ∀ p : Fin P_loc, ¬ ((fun ζ => γ_loc p (ζ, a)) =ᶠ[𝓝 (0 : ℂ)] 0) := by
      intro p h0
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp h0
      let ζ₀ : ℂ := ((min r₀ (ϱ_loc p) / 2 : ℝ) : ℂ)
      have hmin_pos : 0 < min r₀ (ϱ_loc p) := lt_min hr₀_pos (hϱ_loc p)
      have hζ₀_norm : ‖ζ₀‖ = min r₀ (ϱ_loc p) / 2 := by
        dsimp [ζ₀]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hmin_pos)]
      have hζ₀_r : ζ₀ ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, hζ₀_norm]
        linarith [min_le_left r₀ (ϱ_loc p)]
      have hζ₀_ne : ζ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hmin_pos))
      have hv0 := congrArg (fun v : Cn n => v ⟨q - 1, by omega⟩) (hr₀ hζ₀_r)
      rw [hγ_coord a p ζ₀] at hv0
      exact pow_ne_zero (e_loc p) hζ₀_ne (by simpa using hv0)
    have hγ_sub : ∀ p : Fin P_loc,
        W6.SetGerm.ofSet ((fun ζ => γ_loc p (ζ, a)) '' W6.disc (ϱ_loc p)) ≤ X := by
      intro p
      rw [← hrepX']
      apply W6.SetGerm.ofSet_mono
      rintro z ⟨ζ, hζ, rfl⟩
      exact ⟨hγ_mem_V a ha p ζ hζ, hγ_mem_plane a ha p ζ hζ⟩
    have hres := Cited.curveGerm_prop31_components_of_coord_pow hX_ana hstep8 hrepX' hρ hϱ_loc
      he_loc hγ_slice_diff (fun p => hγ_zero a p) hγ_nc (fun p ζ _ => hγ_coord a p ζ)
      hγ_sub (hbranches_disj a ha) (hslice_cover a ha)
    have hX_ne : X ≠ ⊥ := by
      intro hbot
      have hm : X.MemBase := by
        rw [← hrepX', W6.SetGerm.memBase_ofSet]
        refine ⟨Or.inl h0_Vq, ?_⟩
        change (0 : Cn n) ∈ (W6.planeChart hq1 a).subspace
        exact (W6.planeChart hq1 a).subspace.zero_mem
      rw [hbot] at hm
      exact hm
    exact ⟨⟨hX_ana, hstep8⟩, hres.1, hres.2.1, hres.2.2 hX_ne⟩
  have hP_pos : 1 ≤ P_loc := (hcomp a₀ (Metric.mem_ball_self hσ)).2.2.2
  have hstruct : ∀ p : Fin P_loc,
      ∃ (t₀ : Cn (q - 1)) (u₀ : Cn (n - q)) (ε₀ δ₀ ε₁ : ℝ)
        (h_s : Cn (q - 1) → Cn (n - q))
        (r_s : ℂ × Cn (q - 1) → Cn (n - q))
        (t_star : ℂ × Cn (W6.Nq n q) → Cn (q - 1)),
        W6.tildeD cd.d (W6.joinTU (n := q) (q := q) t₀ 1 0) ≠ 0 ∧
        0 < ε₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
        ϱ_loc p ≤ δ₀ ^ ((1 : ℝ) / (e_loc p : ℝ)) ∧
        h_s t₀ = u₀ ∧
        DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀) ∧
        DifferentiableOn ℂ r_s
          (W6.disc (δ₀ ^ ((1 : ℝ) / (e_loc p : ℝ))) ×ˢ
            Metric.ball t₀ ε₀) ∧
        DifferentiableOn ℂ t_star
          (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ) ∧
        Set.MapsTo t_star
          (W6.disc (ϱ_loc p) ×ˢ Metric.ball a₀ σ)
          (Metric.ball t₀ ε₁) ∧
        t_star (0, a₀) = t₀ ∧
        (let G : ℂ × Cn (q - 1) → Cn n := fun qp =>
           W6.joinTU (n := n) (q := q) ((qp.1 ^ e_loc p) • qp.2) (qp.1 ^ e_loc p)
             ((qp.1 ^ e_loc p) • h_s qp.2 + (qp.1 ^ (e_loc p + 1)) • r_s qp)
         let F : Cn (q - 1) → ℂ × Cn (W6.Nq n q) → Cn (q - 1) :=
           fun t qp =>
             Cn.mk fun i : Fin (q - 1) =>
               t i - W6.planeCoeff qp.2 i ⟨0, by omega⟩ -
                 ∑ l : Fin (n - q),
                   W6.planeCoeff qp.2 i ⟨l.val + 1, by omega⟩ *
                     (h_s t l + qp.1 * r_s (qp.1, t) l)
         G '' (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (e_loc p : ℝ))) ×ˢ
             Metric.ball t₀ ε₀) ⊆ cd.repVq ∧
         Set.InjOn G
           (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (e_loc p : ℝ))) ×ˢ
             Metric.ball t₀ ε₀) ∧
         (∀ a ∈ Metric.ball a₀ σ, ∀ ζ ∈ W6.disc (ϱ_loc p),
           γ_loc p (ζ, a) = G (ζ, t_star (ζ, a))) ∧
         (∀ ζ ∈ W6.disc (ϱ_loc p), ∀ a ∈ Metric.ball a₀ σ,
           ∀ t ∈ Metric.ball t₀ ε₁,
             F t (ζ, a) = 0 ↔ t = t_star (ζ, a)) ∧
         Function.Bijective
           (fderiv ℂ (fun t : Cn (q - 1) => F t (0, a₀)) t₀)) := by
    intro p
    rcases hpk : eIdx p with ⟨i, k, hkJ⟩
    have he_p : e_loc p = (SD i).e k := by dsimp [e_loc, e_branch]; rw [hpk]
    have hϱ_p : ϱ_loc p = (SD i).δ₁ ^ ((1 : ℝ) / ((SD i).e k : ℝ)) := by
      dsimp [ϱ_loc, ϱ_branch]; rw [hpk]
    have hγ_p : γ_loc p = fun qpair =>
        W6.joinTU (n := n) (q := q)
          ((qpair.1 ^ (SD i).e k) • (SD i).t_sol k qpair)
          (qpair.1 ^ (SD i).e k)
          ((qpair.1 ^ (SD i).e k) • (SD i).h k ((SD i).t_sol k qpair) +
            (qpair.1 ^ ((SD i).e k + 1)) • (SD i).r k (qpair.1, (SD i).t_sol k qpair)) := by
      dsimp [γ_loc, γ_branch]; rw [hpk]
    exact prop31_branch_struct hq2 hq_le cd a₀ (t_y i) (u_y i) ε_star (SD i) k hkJ
      (hne_y i) (hy_mk i) (htd_y i) (eY i).2.1 σ (hσ_le_1 i)
      (e_loc p) (ϱ_loc p) (γ_loc p) he_p hϱ_p hγ_p
  let C : W6.Prop31Chart n q V :=
    { hm_pos := hq1
      hm_le := hq_le
      a₀ := a₀
      σ := σ
      hσ := hσ
      ρ := ρ
      hρ := hρ
      repV := repV
      germ_repV := hgerm_repV
      P := P_loc
      hP := hP_pos
      e := e_loc
      he := he_loc
      ϱ := ϱ_loc
      hϱ := hϱ_loc
      γ := γ_loc
      Γ := Γ_loc
      holo_γ := hγ_diff
      holo_Γ := hΓ_diff
      γ_zero := fun a _ p => hγ_zero a p
      γ_mem_V := hγ_mem_V
      γ_mem_plane := hγ_mem_plane
      γ_injOn := hγ_injOn
      γ_coord_m := fun a _ p ζ _ => hγ_coord a p ζ
      γ_factor := fun a _ p ζ _ => hγ_factor a p ζ
      slice_cover := hslice_cover
      branches_disjoint := hbranches_disj
      admissible_slice := fun a ha => by
        have hc := hcomp a ha
        exact ⟨hc.1.1, ⟨_, by rw [hc.2.1]; exact ⟨⟨0, hP_pos⟩, rfl⟩⟩, hc.1.2⟩
      irredComponents_eq := fun a ha => (hcomp a ha).2.1
      branchGerms_injective := fun a ha => (hcomp a ha).2.2.1 }
  exact ⟨C, rfl, Metric.ball_subset_ball hσ_le_AV |>.trans hball_AV,
    fun a ha p => C.ord_γ_eq ha p, hstruct⟩

end Prop31Helpers

/-- [c87:prop:3.1] Uniform local holomorphic branch parametrizations, irreducible slice components, and Puiseux sheet structure of `V ∩ S_a` on open charts covering `A_V`. -/
theorem prop31 {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : W6.SetGerm0 n} (hV : V.IsVarietyGerm q) (hadm : W6.admissibleCoords q V) :
    Nonempty (W6.CoverData n q V) ∧
    ∀ (cd : W6.CoverData n q V) (P_V : MvPolynomial (Fin (W6.Nq n q)) ℂ),
      P_V ≠ 0 →
      (let A_V : Set (Cn (W6.Nq n q)) :=
         {a | MvPolynomial.eval (fun k => a k) P_V ≠ 0}
       A_V ⊆ W6.goodSet V cd →
       IsOpen A_V → Dense A_V → IsConnected A_V →
       ∃ P : ℕ, 1 ≤ P ∧
         ∀ a₀ ∈ A_V,
           ∃ C : W6.Prop31Chart n q V,
             C.a₀ = a₀ ∧
             C.P = P ∧
             Metric.ball a₀ C.σ ⊆ A_V ∧
             (∀ a ∈ Metric.ball a₀ C.σ, ∀ k : Fin C.P,
               W6.ord (fun ζ : ℂ => C.γ k (ζ, a)) = (C.e k : ℕ∞)) ∧
             ((hq2 : 2 ≤ q) →
               ∀ k : Fin C.P,
                 ∃ (t₀ : Cn (q - 1)) (u₀ : Cn (n - q)) (ε₀ δ₀ ε₁ : ℝ)
                   (h_s : Cn (q - 1) → Cn (n - q))
                   (r_s : ℂ × Cn (q - 1) → Cn (n - q))
                   (t_star : ℂ × Cn (W6.Nq n q) → Cn (q - 1)),
                   W6.tildeD cd.d (W6.joinTU (n := q) (q := q) t₀ 1 0) ≠ 0 ∧
                   0 < ε₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
                   C.ϱ k ≤ δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)) ∧
                   h_s t₀ = u₀ ∧
                   DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀) ∧
                   DifferentiableOn ℂ r_s
                     (W6.disc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ×ˢ
                       Metric.ball t₀ ε₀) ∧
                   DifferentiableOn ℂ t_star
                     (W6.disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ) ∧
                   Set.MapsTo t_star
                     (W6.disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ)
                     (Metric.ball t₀ ε₁) ∧
                   t_star (0, C.a₀) = t₀ ∧
                   (let G : ℂ × Cn (q - 1) → Cn n := fun p =>
                      W6.joinTU (n := n) (q := q) ((p.1 ^ C.e k) • p.2) (p.1 ^ C.e k)
                        ((p.1 ^ C.e k) • h_s p.2 + (p.1 ^ (C.e k + 1)) • r_s p)
                    let F : Cn (q - 1) → ℂ × Cn (W6.Nq n q) → Cn (q - 1) :=
                      fun t p =>
                        Cn.mk fun i : Fin (q - 1) =>
                          t i - W6.planeCoeff p.2 i ⟨0, by omega⟩ -
                            ∑ l : Fin (n - q),
                              W6.planeCoeff p.2 i ⟨l.val + 1, by omega⟩ *
                                (h_s t l + p.1 * r_s (p.1, t) l)
                    G '' (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ×ˢ
                        Metric.ball t₀ ε₀) ⊆ cd.repVq ∧
                    Set.InjOn G
                      (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ×ˢ
                        Metric.ball t₀ ε₀) ∧
                    (∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ W6.disc (C.ϱ k),
                      C.γ k (ζ, a) = G (ζ, t_star (ζ, a))) ∧
                    (∀ ζ ∈ W6.disc (C.ϱ k), ∀ a ∈ Metric.ball C.a₀ C.σ,
                      ∀ t ∈ Metric.ball t₀ ε₁,
                        F t (ζ, a) = 0 ↔ t = t_star (ζ, a)) ∧
                    Function.Bijective
                      (fderiv ℂ (fun t : Cn (q - 1) => F t (0, C.a₀)) t₀))) ∧
             (q = 1 →
               ∀ k : Fin C.P,
                 ∃ (δ₀ : ℝ) (h_s : Cn (n - 1)) (r_s : ℂ → Cn (n - 1)),
                   0 < δ₀ ∧
                   C.ϱ k ≤ δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)) ∧
                   DifferentiableOn ℂ r_s
                     (W6.disc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)))) ∧
                   (let G : ℂ → Cn n := fun ζ =>
                      W6.joinTU (n := n) (q := 1) 0 (ζ ^ C.e k)
                        ((ζ ^ C.e k) • h_s + (ζ ^ (C.e k + 1)) • r_s ζ)
                    G '' W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ⊆ cd.repVq ∧
                    Set.InjOn G (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)))) ∧
                    ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ W6.disc (C.ϱ k),
                      C.γ k (ζ, a) = G ζ))) := by
  refine ⟨coverData_nonempty hq_pos hq_le hV hadm, ?_⟩
  intro cd P_V hP_V A_V hA_sub hA_open hA_dense hA_conn
  let _ := hP_V
  let _ := hA_dense
  -- Step 1: degenerate q = 1 case vs 2 ≤ q local charts (Steps 2-10)
  have hlocal :
      ∀ a₀ ∈ A_V,
        ∃ C : W6.Prop31Chart n q V,
          C.a₀ = a₀ ∧
          Metric.ball a₀ C.σ ⊆ A_V ∧
          (∀ a ∈ Metric.ball a₀ C.σ, ∀ k : Fin C.P,
            W6.ord (fun ζ : ℂ => C.γ k (ζ, a)) = (C.e k : ℕ∞)) ∧
          ((hq2 : 2 ≤ q) →
            ∀ k : Fin C.P,
              ∃ (t₀ : Cn (q - 1)) (u₀ : Cn (n - q)) (ε₀ δ₀ ε₁ : ℝ)
                (h_s : Cn (q - 1) → Cn (n - q))
                (r_s : ℂ × Cn (q - 1) → Cn (n - q))
                (t_star : ℂ × Cn (W6.Nq n q) → Cn (q - 1)),
                W6.tildeD cd.d (W6.joinTU (n := q) (q := q) t₀ 1 0) ≠ 0 ∧
                0 < ε₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
                C.ϱ k ≤ δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)) ∧
                h_s t₀ = u₀ ∧
                DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀) ∧
                DifferentiableOn ℂ r_s
                  (W6.disc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ×ˢ
                    Metric.ball t₀ ε₀) ∧
                DifferentiableOn ℂ t_star
                  (W6.disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ) ∧
                Set.MapsTo t_star
                  (W6.disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ)
                  (Metric.ball t₀ ε₁) ∧
                t_star (0, C.a₀) = t₀ ∧
                (let G : ℂ × Cn (q - 1) → Cn n := fun p =>
                   W6.joinTU (n := n) (q := q) ((p.1 ^ C.e k) • p.2) (p.1 ^ C.e k)
                     ((p.1 ^ C.e k) • h_s p.2 + (p.1 ^ (C.e k + 1)) • r_s p)
                 let F : Cn (q - 1) → ℂ × Cn (W6.Nq n q) → Cn (q - 1) :=
                   fun t p =>
                     Cn.mk fun i : Fin (q - 1) =>
                       t i - W6.planeCoeff p.2 i ⟨0, by omega⟩ -
                         ∑ l : Fin (n - q),
                           W6.planeCoeff p.2 i ⟨l.val + 1, by omega⟩ *
                             (h_s t l + p.1 * r_s (p.1, t) l)
                 G '' (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ×ˢ
                     Metric.ball t₀ ε₀) ⊆ cd.repVq ∧
                 Set.InjOn G
                   (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ×ˢ
                     Metric.ball t₀ ε₀) ∧
                 (∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ W6.disc (C.ϱ k),
                   C.γ k (ζ, a) = G (ζ, t_star (ζ, a))) ∧
                 (∀ ζ ∈ W6.disc (C.ϱ k), ∀ a ∈ Metric.ball C.a₀ C.σ,
                   ∀ t ∈ Metric.ball t₀ ε₁,
                     F t (ζ, a) = 0 ↔ t = t_star (ζ, a)) ∧
                 Function.Bijective
                   (fderiv ℂ (fun t : Cn (q - 1) => F t (0, C.a₀)) t₀))) ∧
          (q = 1 →
            ∀ k : Fin C.P,
              ∃ (δ₀ : ℝ) (h_s : Cn (n - 1)) (r_s : ℂ → Cn (n - 1)),
                0 < δ₀ ∧
                C.ϱ k ≤ δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)) ∧
                DifferentiableOn ℂ r_s
                  (W6.disc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)))) ∧
                (let G : ℂ → Cn n := fun ζ =>
                   W6.joinTU (n := n) (q := 1) 0 (ζ ^ C.e k)
                     ((ζ ^ C.e k) • h_s + (ζ ^ (C.e k + 1)) • r_s ζ)
                 G '' W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) ⊆ cd.repVq ∧
                 Set.InjOn G (W6.puncturedDisc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)))) ∧
                 ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ W6.disc (C.ϱ k),
                   C.γ k (ζ, a) = G ζ)) := by
    intro a₀ ha₀
    by_cases hq1 : q = 1
    · subst hq1
      obtain ⟨C, ha₀_eq, hball, hord, hq1_struct⟩ :=
        prop31_chart_one hq_le hV hadm cd hA_sub hA_open a₀ ha₀
      exact ⟨C, ha₀_eq, hball, hord, fun hq2 => False.elim (by omega), fun _ => hq1_struct⟩
    · have hq2 : 2 ≤ q := by omega
      obtain ⟨C, ha₀_eq, hball, hord, hq2_struct⟩ :=
        prop31_chart_ge_two hq2 hq_le hV hadm cd hA_sub hA_open a₀ ha₀
      exact ⟨C, ha₀_eq, hball, hord, fun _ => hq2_struct, fun h1 => False.elim (hq1 h1)⟩
  -- Step 11: Number of components of (V ∩ S_a, 0) is locally constant on connected A_V.
  let compCount : Cn (W6.Nq n q) → ℕ := fun a =>
    Nat.card ((V ⊓ W6.SetGerm.ofSet (W6.planeChart hq_pos a : Set (Cn n))).irredComponents)
  have hchart_count : ∀ (C : W6.Prop31Chart n q V),
      ∀ a ∈ Metric.ball C.a₀ C.σ, compCount a = C.P := by
    intro C a ha
    dsimp [compCount]
    rw [C.irredComponents_eq a ha]
    have hcard : Nat.card ↑(Set.range fun j : Fin C.P =>
        (W6.SetGerm.ofSet ((fun ζ : ℂ => C.γ j (ζ, a)) '' W6.disc (C.ϱ j)) : W6.SetGerm0 n)) =
        Nat.card (Fin C.P) :=
      Nat.card_congr (Equiv.ofInjective _ (C.branchGerms_injective a ha)).symm
    exact hcard.trans (Nat.card_fin C.P)
  obtain ⟨a_star, ha_star⟩ := hA_conn.nonempty
  let P : ℕ := compCount a_star
  obtain ⟨C_star, hC_a0, _, _, _, _⟩ := hlocal a_star ha_star
  have hP_pos : 1 ≤ P := by
    have ha_self : a_star ∈ Metric.ball C_star.a₀ C_star.σ := by
      simpa [hC_a0] using (Metric.mem_ball_self C_star.hσ : C_star.a₀ ∈ Metric.ball C_star.a₀ C_star.σ)
    have h1 := hchart_count C_star a_star ha_self
    dsimp [P]
    rw [h1]
    exact C_star.hP
  have hstep11 : ∀ a₀ ∈ A_V, compCount a₀ = P := by
    let U : Set (Cn (W6.Nq n q)) := {a ∈ A_V | compCount a = P}
    let W : Set (Cn (W6.Nq n q)) := {a ∈ A_V | compCount a ≠ P}
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro a ⟨ha_AV, ha_eq⟩
      obtain ⟨C_a, ha_a0, hball_a, _⟩ := hlocal a ha_AV
      refine ⟨C_a.σ, C_a.hσ, fun b hb => ⟨hball_a hb, ?_⟩⟩
      have ha_self : a ∈ Metric.ball C_a.a₀ C_a.σ := by
        simpa [ha_a0] using (Metric.mem_ball_self C_a.hσ : C_a.a₀ ∈ Metric.ball C_a.a₀ C_a.σ)
      have hb' : b ∈ Metric.ball C_a.a₀ C_a.σ := by simpa [ha_a0] using hb
      rw [hchart_count C_a b hb', ← hchart_count C_a a ha_self, ha_eq]
    have hW_open : IsOpen W := by
      rw [Metric.isOpen_iff]
      intro a ⟨ha_AV, ha_ne⟩
      obtain ⟨C_a, ha_a0, hball_a, _⟩ := hlocal a ha_AV
      refine ⟨C_a.σ, C_a.hσ, fun b hb => ⟨hball_a hb, ?_⟩⟩
      have ha_self : a ∈ Metric.ball C_a.a₀ C_a.σ := by
        simpa [ha_a0] using (Metric.mem_ball_self C_a.hσ : C_a.a₀ ∈ Metric.ball C_a.a₀ C_a.σ)
      have hb' : b ∈ Metric.ball C_a.a₀ C_a.σ := by simpa [ha_a0] using hb
      rw [hchart_count C_a b hb', ← hchart_count C_a a ha_self]
      exact ha_ne
    have hdisj : Disjoint U W := by
      rw [Set.disjoint_left]
      intro a haU haW
      exact haW.2 haU.2
    have hsub : A_V ⊆ U ∪ W := by
      intro a ha
      by_cases hP : compCount a = P
      · exact Or.inl ⟨ha, hP⟩
      · exact Or.inr ⟨ha, hP⟩
    have hne_U : (A_V ∩ U).Nonempty := ⟨a_star, ha_star, ha_star, rfl⟩
    have hA_sub_U := hA_conn.isPreconnected.subset_left_of_subset_union hU_open hW_open hdisj hsub hne_U
    intro a₀ ha₀
    exact (hA_sub_U ha₀).2
  refine ⟨P, hP_pos, fun a₀ ha₀ => ?_⟩
  obtain ⟨C, ha₀_eq, hball, hord, hq2_struct, hq1_struct⟩ := hlocal a₀ ha₀
  have hCP : C.P = P := by
    have ha_self : a₀ ∈ Metric.ball C.a₀ C.σ := by
      simpa [ha₀_eq] using (Metric.mem_ball_self C.hσ : C.a₀ ∈ Metric.ball C.a₀ C.σ)
    rw [← hchart_count C a₀ ha_self]
    exact hstep11 a₀ ha₀
  exact ⟨C, ha₀_eq, hCP, hball, hord, hq2_struct, hq1_struct⟩

end Catlin.C87
