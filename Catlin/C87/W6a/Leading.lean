import Catlin.C87.W6a.GoodSet

set_option autoImplicit false

open scoped Topology
open Catlin

namespace Catlin.C87.W6

private theorem smul_joinTU {n q : ℕ} (c : ℂ) (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    c • joinTU (n := n) (q := q) t s u =
      joinTU (n := n) (q := q) (c • t) (c * s) (c • u) := by
  by_cases hcond : 1 ≤ q ∧ q ≤ n
  · apply Cn.ext
    intro k
    rw [PiLp.smul_apply, smul_eq_mul, joinTU, dite_eq_left hcond, joinTU, dite_eq_left hcond,
      Cn.mk_apply, Cn.mk_apply]
    split_ifs <;> simp [PiLp.smul_apply, smul_eq_mul]
  · simp [joinTU, hcond]

@[simp] private theorem joinTU_zero (n q : ℕ) :
    joinTU (n := n) (q := q) 0 0 0 = 0 := by
  by_cases hcond : 1 ≤ q ∧ q ≤ n
  · apply Cn.ext
    intro k
    simp [joinTU, hcond]
  · simp [joinTU, hcond]

private theorem continuous_joinTU {n q : ℕ} :
    Continuous (fun p : Cn (q - 1) × ℂ × Cn (n - q) =>
      joinTU (n := n) (q := q) p.1 p.2.1 p.2.2) := by
  by_cases hcond : 1 ≤ q ∧ q ≤ n
  · have heq : (fun p : Cn (q - 1) × ℂ × Cn (n - q) =>
        joinTU (n := n) (q := q) p.1 p.2.1 p.2.2) =
        fun p => Cn.mk fun k : Fin n =>
          if hk1 : k.val < q - 1 then p.1 ⟨k.val, hk1⟩
          else if hk2 : k.val = q - 1 then p.2.1
          else p.2.2 ⟨k.val - q, by omega⟩ := by
      funext p
      simp [joinTU, hcond]
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp (continuous_pi fun k => ?_)
    split_ifs with hk1 hk2
    · exact (EuclideanSpace.proj (𝕜 := ℂ) (⟨k.val, hk1⟩ : Fin (q - 1))).continuous.comp
        continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact (EuclideanSpace.proj (𝕜 := ℂ) (⟨k.val - q, by omega⟩ : Fin (n - q))).continuous.comp
        (continuous_snd.comp continuous_snd)
  · have heq : (fun p : Cn (q - 1) × ℂ × Cn (n - q) =>
        joinTU (n := n) (q := q) p.1 p.2.1 p.2.2) = fun _ => 0 := by
      funext p
      simp [joinTU, hcond]
    rw [heq]
    exact continuous_const

private def projT {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n) (z : Cn n) : Cn (q - 1) :=
  Cn.mk fun i : Fin (q - 1) => z ⟨i.val, by omega⟩

private theorem continuous_projT {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n) :
    Continuous (projT (n := n) hq_pos hq_le) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (q - 1) => ℂ)).comp (continuous_pi fun i => ?_)
  exact (EuclideanSpace.proj (𝕜 := ℂ) (⟨i.val, by omega⟩ : Fin n)).continuous

private theorem projT_joinTU {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    projT hq_pos hq_le (joinTU (n := n) (q := q) t s u) = t := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq_pos, hq_le⟩
  apply Cn.ext
  intro i
  simp [projT, joinTU, hcond]

private theorem projRest_joinTU {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    projRest q (joinTU (n := n) (q := q) t s u) = u := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq_pos, hq_le⟩
  apply Cn.ext
  intro j
  have h1 : ¬ (q + j.val < q - 1) := by omega
  have h2 : ¬ (q + j.val = q - 1) := by omega
  have h3 : q + j.val - q = j.val := by omega
  change (joinTU (n := n) (q := q) t s u) ⟨q + j.val, by omega⟩ = u j
  rw [joinTU, dite_eq_left hcond, Cn.mk_apply, dite_eq_right h1, dite_eq_right h2]
  exact congrArg u (Fin.ext h3)

private theorem projFirst_eq_joinTU_of_ne {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {z : Cn n} (hzq : z ⟨q - 1, by omega⟩ ≠ 0) :
    projFirst q z =
      joinTU (n := q) (q := q) (z ⟨q - 1, by omega⟩ • kappaT q z) (z ⟨q - 1, by omega⟩) 0 := by
  have hcq : 1 ≤ q ∧ q ≤ q := ⟨hq_pos, le_rfl⟩
  have hcn : 1 ≤ q ∧ q ≤ n := ⟨hq_pos, hq_le⟩
  apply Cn.ext
  intro i
  have hi_lt : i.val < n := lt_of_lt_of_le i.isLt hq_le
  have hL : projFirst q z i = z ⟨i.val, hi_lt⟩ := by
    change (if h : i.val < n then z ⟨i.val, h⟩ else 0) = _
    rw [dite_eq_left hi_lt]
  have hR : joinTU (n := q) (q := q) (z ⟨q - 1, by omega⟩ • kappaT q z)
      (z ⟨q - 1, by omega⟩) 0 i = z ⟨i.val, hi_lt⟩ := by
    rw [joinTU, dite_eq_left hcq, Cn.mk_apply]
    split_ifs with hi1 hi2
    · rw [PiLp.smul_apply, smul_eq_mul, kappaT, dite_eq_left hcn, Cn.mk_apply]
      exact mul_div_cancel₀ (z ⟨i.val, by omega⟩) hzq
    · exact congrArg z (Fin.ext (by dsimp; exact hi2.symm))
    · exfalso; have := i.isLt; omega
  exact hL.trans hR.symm

private theorem joinTU_coord_recover {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {c : ℂ} (ζ : ℂ) (hc : c ≠ 0) (t : Cn (q - 1)) (v w : Cn (n - q)) :
    let z := joinTU (n := n) (q := q) (c • t) c (c • v + (c * ζ) • w)
    z ⟨q - 1, by omega⟩ = c ∧
    kappaT q z = t ∧
    kappaU q z = v + ζ • w := by
  intro z
  have hcn : 1 ≤ q ∧ q ≤ n := ⟨hq_pos, hq_le⟩
  have h1 : ¬ ((q - 1) < q - 1) := by omega
  have hzq : z ⟨q - 1, by omega⟩ = c := by
    dsimp [z]
    rw [joinTU, dite_eq_left hcn, Cn.mk_apply, dite_eq_right h1, dite_eq_left rfl]
  refine ⟨hzq, ?_, ?_⟩
  · apply Cn.ext
    intro i
    rw [kappaT, dite_eq_left hcn, Cn.mk_apply, hzq]
    have hi1 : i.val < q - 1 := i.isLt
    have hzi : z ⟨i.val, by omega⟩ = c * t i := by
      dsimp [z]
      rw [joinTU, dite_eq_left hcn, Cn.mk_apply, dite_eq_left hi1]
      simp [PiLp.smul_apply, smul_eq_mul]
    rw [hzi, mul_div_cancel_left₀ _ hc]
  · apply Cn.ext
    intro j
    rw [kappaU, dite_eq_left hcn, Cn.mk_apply, hzq]
    have hj1 : ¬ (q + j.val < q - 1) := by omega
    have hj2 : ¬ (q + j.val = q - 1) := by omega
    have hj3 : (⟨q + j.val - q, by omega⟩ : Fin (n - q)) = j := Fin.ext (by dsimp; omega)
    have hzj : z ⟨q + j.val, by omega⟩ = c * (v j + ζ * w j) := by
      dsimp [z]
      rw [joinTU, dite_eq_left hcn, Cn.mk_apply, dite_eq_right hj1, dite_eq_right hj2, hj3]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hzj, mul_div_cancel_left₀ _ hc]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem exists_const_subseq_finite {α : Type*} [Finite α] (x : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a := by
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber x
  have hinf : (x ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  refine ⟨y, Nat.nth (fun n => x n = y), Nat.nth_strictMono hinf, fun k => ?_⟩
  exact Nat.nth_mem_of_infinite hinf k

/-- [c87:aux:W6-leading] Leading directions `(t, 1, h^k(t))` of the sheets at `t⁰` belong to `C_0(V_q)` and exhaust limits of `κ(z_ν)` along `V_q`. -/
theorem leading {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n) {V : SetGerm0 n}
    (cd : CoverData n q V) (t₀ : Cn (q - 1)) {ε₀ δ₀ : ℝ}
    (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀)
    (hbase : ∀ t ∈ Metric.ball t₀ ε₀, ∀ s ∈ puncturedDisc δ₀,
      joinTU (n := q) (q := q) (s • t) s 0 ∈ cd.U' ∧
      cd.d (joinTU (n := q) (q := q) (s • t) s 0) ≠ 0)
    {K : ℕ} {E : Fin K → Set (Cn n)} {e : Fin K → ℕ}
    {h : Fin K → Cn (q - 1) → Cn (n - q)}
    {r : Fin K → ℂ × Cn (q - 1) → Cn (n - q)}
    (hE_disj : Pairwise (fun k₁ k₂ : Fin K => Disjoint (E k₁) (E k₂)))
    (hV_B :
      cd.repVq ∩
          {z : Cn n |
            projFirst q z ∈
              (fun p : Cn (q - 1) × ℂ =>
                joinTU (n := q) (q := q) (p.2 • p.1) p.2 0) ''
                (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ₀)} =
        ⋃ k : Fin K, E k)
    (he : ∀ k : Fin K, 1 ≤ e k)
    (hh : ∀ k : Fin K, DifferentiableOn ℂ (h k) (Metric.ball t₀ ε₀))
    (hr : ∀ k : Fin K,
      DifferentiableOn ℂ (r k)
        (disc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball t₀ ε₀))
    (hG : ∀ k : Fin K,
      Set.BijOn
        (fun p : ℂ × Cn (q - 1) =>
          joinTU (n := n) (q := q) ((p.1 ^ e k) • p.2) (p.1 ^ e k)
            ((p.1 ^ e k) • h k p.2 + (p.1 ^ (e k + 1)) • r k p))
        (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball t₀ ε₀)
        (E k)) :
    let D : Set (Cn (q - 1)) := Metric.ball t₀ ε₀
    (∀ (k : Fin K) (t : Cn (q - 1)), t ∈ D →
      joinTU (n := n) (q := q) t 1 (h k t) ∈ tangentCone (V.purePart q)) ∧
    (∀ {S_q : Set (Cn n)}, SetGerm.ofSet S_q = V.purePart q →
      ∀ (z : ℕ → Cn n) (t_star : Cn (q - 1)) (u_star : Cn (n - q)),
        (∀ ν : ℕ, z ν ∈ S_q) →
        Filter.Tendsto z Filter.atTop (𝓝 (0 : Cn n)) →
        (∀ ν : ℕ, z ν ⟨q - 1, by omega⟩ ≠ 0) →
        Filter.Tendsto (fun ν : ℕ => kappa q (z ν)) Filter.atTop
          (𝓝 (joinTU (n := n) (q := q) t_star 1 u_star)) →
        t_star ∈ D →
        ∃ k : Fin K, u_star = h k t_star) := by
  intro D
  let _ := hε₀
  let _ := hbase
  let _ := hE_disj
  let G : (k : Fin K) → ℂ × Cn (q - 1) → Cn n := fun k p =>
    joinTU (n := n) (q := q) ((p.1 ^ e k) • p.2) (p.1 ^ e k)
      ((p.1 ^ e k) • h k p.2 + (p.1 ^ (e k + 1)) • r k p)
  -- Step 1: Part (a) — `G k (ζ, t) ∈ V_q`, `G k (ζ, t) → 0`, and `ζ^(-e k) • G k (ζ, t) → H k t`.
  have hStep1 : ∀ (k : Fin K) (t : Cn (q - 1)), t ∈ D →
      joinTU (n := n) (q := q) t 1 (h k t) ∈ tangentCone (V.purePart q) := by
    intro k t ht
    rw [← cd.germ_repVq, tangentCone_ofSet]
    let Rk : ℝ := δ₀ ^ ((1 : ℝ) / (e k : ℝ))
    have hRk : 0 < Rk := Real.rpow_pos_of_pos hδ₀ _
    let ζ : ℕ → ℂ := fun ν => ((Rk / ((ν : ℝ) + 2) : ℝ) : ℂ)
    have hζ_mem : ∀ ν : ℕ, ζ ν ∈ puncturedDisc Rk := by
      intro ν
      have hden : (1 : ℝ) < (ν : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ν]
      have hpos : 0 < Rk / ((ν : ℝ) + 2) := div_pos hRk (by linarith)
      have hlt : Rk / ((ν : ℝ) + 2) < Rk := div_lt_self hRk hden
      have hnorm : ‖ζ ν‖ = Rk / ((ν : ℝ) + 2) := by
        dsimp [ζ]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      refine ⟨?_, Complex.ofReal_ne_zero.mpr hpos.ne'⟩
      rw [disc, Metric.mem_ball, dist_zero_right, hnorm]
      exact hlt
    have hζ_lim : Filter.Tendsto ζ Filter.atTop (𝓝 (0 : ℂ)) := by
      have hreal : Filter.Tendsto (fun ν : ℕ => Rk / ((ν : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
      simpa [ζ, Function.comp_def, Complex.ofReal_zero] using hcomp
    let zSeq : ℕ → Cn n := fun ν => G k (ζ ν, t)
    let cSeq : ℕ → ℂ := fun ν => (ζ ν ^ e k)⁻¹
    have hz_mem : ∀ ν : ℕ, zSeq ν ∈ cd.repVq := by
      intro ν
      have hE : zSeq ν ∈ E k := (hG k).mapsTo ⟨hζ_mem ν, ht⟩
      have hU : zSeq ν ∈ ⋃ k' : Fin K, E k' := Set.mem_iUnion.mpr ⟨k, hE⟩
      rw [← hV_B] at hU
      exact hU.1
    have hr_contAt : ContinuousAt (r k) (0, t) := by
      have hopen : IsOpen (disc Rk ×ˢ D) := (isOpen_disc Rk).prod Metric.isOpen_ball
      have hmem : ((0 : ℂ), t) ∈ disc Rk ×ˢ D := ⟨zero_mem_disc.mpr hRk, ht⟩
      exact (hr k).continuousOn.continuousAt (hopen.mem_nhds hmem)
    have hr_lim : Filter.Tendsto (fun ν => r k (ζ ν, t)) Filter.atTop (𝓝 (r k (0, t))) :=
      hr_contAt.tendsto.comp (hζ_lim.prodMk_nhds tendsto_const_nhds)
    have he_ne : e k ≠ 0 := by have := he k; omega
    have hpow_lim : Filter.Tendsto (fun ν => ζ ν ^ e k) Filter.atTop (𝓝 (0 : ℂ)) := by
      simpa [zero_pow he_ne] using hζ_lim.pow (e k)
    have hpow1_lim : Filter.Tendsto (fun ν => ζ ν ^ (e k + 1)) Filter.atTop (𝓝 (0 : ℂ)) := by
      simpa [zero_pow (Nat.succ_ne_zero (e k))] using hζ_lim.pow (e k + 1)
    have hz_lim : Filter.Tendsto zSeq Filter.atTop (𝓝 (0 : Cn n)) := by
      have ht_lim : Filter.Tendsto (fun ν => (ζ ν ^ e k) • t) Filter.atTop (𝓝 (0 : Cn (q - 1))) := by
        simpa using hpow_lim.smul_const t
      have hu_lim : Filter.Tendsto
          (fun ν => (ζ ν ^ e k) • h k t + (ζ ν ^ (e k + 1)) • r k (ζ ν, t))
          Filter.atTop (𝓝 (0 : Cn (n - q))) := by
        have h1 : Filter.Tendsto (fun ν => (ζ ν ^ e k) • h k t) Filter.atTop (𝓝 (0 : Cn (n - q))) := by
          simpa using hpow_lim.smul_const (h k t)
        have h2 : Filter.Tendsto (fun ν => (ζ ν ^ (e k + 1)) • r k (ζ ν, t))
            Filter.atTop (𝓝 (0 : Cn (n - q))) := by
          simpa using hpow1_lim.smul hr_lim
        simpa using h1.add h2
      have hjoin := continuous_joinTU.continuousAt.tendsto.comp
        (ht_lim.prodMk_nhds (hpow_lim.prodMk_nhds hu_lim))
      simpa [zSeq, G, Function.comp_def, joinTU_zero] using hjoin
    have hc_lim : Filter.Tendsto (fun ν => cSeq ν • zSeq ν) Filter.atTop
        (𝓝 (joinTU (n := n) (q := q) t 1 (h k t))) := by
      have hsmul_eq : (fun ν => cSeq ν • zSeq ν) =
          fun ν => joinTU (n := n) (q := q) t 1 (h k t + ζ ν • r k (ζ ν, t)) := by
        funext ν
        have hpow_ne : ζ ν ^ e k ≠ 0 := pow_ne_zero _ (hζ_mem ν).2
        have hinv1 : cSeq ν * (ζ ν ^ e k) = 1 := inv_mul_cancel₀ hpow_ne
        have hinv2 : cSeq ν * (ζ ν ^ (e k + 1)) = ζ ν := by
          rw [pow_succ, ← mul_assoc, hinv1, one_mul]
        dsimp [zSeq, G]
        rw [smul_joinTU, smul_add, smul_smul, smul_smul, smul_smul, hinv1, hinv2, one_smul,
          one_smul]
      rw [hsmul_eq]
      have hu_lim : Filter.Tendsto (fun ν => h k t + ζ ν • r k (ζ ν, t))
          Filter.atTop (𝓝 (h k t)) := by
        have hzr : Filter.Tendsto (fun ν => ζ ν • r k (ζ ν, t))
            Filter.atTop (𝓝 (0 : Cn (n - q))) := by
          simpa using hζ_lim.smul hr_lim
        simpa using tendsto_const_nhds.add hzr
      have hjoin := continuous_joinTU.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := t)).prodMk_nhds
          ((tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds hu_lim))
      simpa [Function.comp_def] using hjoin
    exact ⟨zSeq, cSeq, hz_mem, hz_lim, hc_lim⟩
  refine ⟨hStep1, ?_⟩
  intro S_q hS_q z t_star u_star hz_mem hz_lim hzq_ne hkappa ht_star
  -- Step 2: For large `ν`, `t(z ν) ∈ D`, `s(z ν) ∈ puncturedDisc δ₀`, and `z ν ∈ V_B`.
  have ht_lim : Filter.Tendsto (fun ν => kappaT q (z ν)) Filter.atTop (𝓝 t_star) := by
    have hproj := (continuous_projT hq_pos hq_le).continuousAt.tendsto.comp hkappa
    have heq : (fun ν => projT hq_pos hq_le (kappa q (z ν))) = fun ν => kappaT q (z ν) := by
      funext ν
      rw [kappa_eq_joinTU hq_pos hq_le (hzq_ne ν), projT_joinTU hq_pos hq_le]
    simpa [Function.comp_def, heq, projT_joinTU hq_pos hq_le] using hproj
  have hu_lim : Filter.Tendsto (fun ν => kappaU q (z ν)) Filter.atTop (𝓝 u_star) := by
    have hproj := (projRest q).continuous.continuousAt.tendsto.comp hkappa
    have heq : (fun ν => projRest q (kappa q (z ν))) = fun ν => kappaU q (z ν) := by
      funext ν
      rw [kappa_eq_joinTU hq_pos hq_le (hzq_ne ν), projRest_joinTU hq_pos hq_le]
    simpa [Function.comp_def, heq, projRest_joinTU hq_pos hq_le] using hproj
  have hs_lim : Filter.Tendsto (fun ν => z ν ⟨q - 1, by omega⟩) Filter.atTop (𝓝 (0 : ℂ)) := by
    have hcoord := (EuclideanSpace.proj (𝕜 := ℂ) (⟨q - 1, by omega⟩ : Fin n)).continuous.continuousAt.tendsto.comp hz_lim
    simpa [Function.comp_def] using hcoord
  have hrepVq_ev : ∀ᶠ ν in Filter.atTop, z ν ∈ cd.repVq := by
    have hgerm : SetGerm.ofSet S_q = SetGerm.ofSet cd.repVq := hS_q.trans cd.germ_repVq.symm
    have hev : S_q =ᶠ[𝓝 (0 : Cn n)] cd.repVq := SetGerm.ofSet_eq_iff.mp hgerm
    have hz_ev := hz_lim.eventually (hev.mono fun _ h => Eq.to_iff h)
    filter_upwards [hz_ev] with ν hν
    exact hν.mp (hz_mem ν)
  have ht_ev : ∀ᶠ ν in Filter.atTop, kappaT q (z ν) ∈ D :=
    ht_lim.eventually (Metric.isOpen_ball.mem_nhds ht_star)
  have hs_ev : ∀ᶠ ν in Filter.atTop, z ν ⟨q - 1, by omega⟩ ∈ puncturedDisc δ₀ := by
    have hdisc_ev := hs_lim.eventually ((isOpen_disc δ₀).mem_nhds (zero_mem_disc.mpr hδ₀))
    filter_upwards [hdisc_ev] with ν hν
    exact ⟨hν, hzq_ne ν⟩
  have hStep2 : ∃ N : ℕ, ∀ ν ≥ N,
      kappaT q (z ν) ∈ D ∧
      z ν ⟨q - 1, by omega⟩ ∈ puncturedDisc δ₀ ∧
      z ν ∈ ⋃ k : Fin K, E k := by
    have hall_ev : ∀ᶠ ν in Filter.atTop,
        kappaT q (z ν) ∈ D ∧
        z ν ⟨q - 1, by omega⟩ ∈ puncturedDisc δ₀ ∧
        z ν ∈ cd.repVq :=
      ht_ev.and (hs_ev.and hrepVq_ev)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall_ev
    refine ⟨N, fun ν hν => ?_⟩
    obtain ⟨htν, hsν, hrepν⟩ := hN ν hν
    refine ⟨htν, hsν, ?_⟩
    rw [← hV_B]
    refine ⟨hrepν, ⟨(kappaT q (z ν), z ν ⟨q - 1, by omega⟩), ⟨htν, hsν⟩, ?_⟩⟩
    exact (projFirst_eq_joinTU_of_ne hq_pos hq_le (hzq_ne ν)).symm
  -- Step 3: Invert `G k` on `E k` and extract a subsequence with constant sheet index `k`.
  obtain ⟨N, hN⟩ := hStep2
  have hidx_all : ∀ m : ℕ, ∃ k : Fin K, z (m + N) ∈ E k := fun m =>
    Set.mem_iUnion.mp (hN (m + N) (Nat.le_add_left N m)).2.2
  choose κIdx hκIdx using hidx_all
  obtain ⟨k, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_finite κIdx
  let ψ : ℕ → ℕ := fun j => φ j + N
  have hψ_mono : StrictMono ψ := fun a b hab => Nat.add_lt_add_right (hφ_mono hab) N
  have hStep3 : ∃ ζ : ℕ → ℂ,
      (∀ j : ℕ, ζ j ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ)))) ∧
      (∀ j : ℕ, z (ψ j) = G k (ζ j, kappaT q (z (ψ j)))) ∧
      (∀ j : ℕ, ζ j ^ e k = z (ψ j) ⟨q - 1, by omega⟩) := by
    have hex : ∀ j : ℕ, ∃ p ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ D,
        G k p = z (ψ j) := by
      intro j
      have hjE : z (ψ j) ∈ E k := by
        simpa [ψ, hφ_eq j] using hκIdx (φ j)
      exact (hG k).surjOn hjE
    choose p hp_mem hp_eq using hex
    refine ⟨fun j => (p j).1, fun j => (hp_mem j).1, fun j => ?_, fun j => ?_⟩
    · have hrec := joinTU_coord_recover hq_pos hq_le (p j).1 (pow_ne_zero (e k) (hp_mem j).1.2)
        (p j).2 (h k (p j).2) (r k (p j))
      have hG_eq : G k (p j) =
          joinTU (n := n) (q := q) (((p j).1 ^ e k) • (p j).2) ((p j).1 ^ e k)
            (((p j).1 ^ e k) • h k (p j).2 + (((p j).1 ^ e k) * (p j).1) • r k (p j)) := by
        simp only [G, pow_succ]
      have hrec' : (G k (p j)) ⟨q - 1, by omega⟩ = (p j).1 ^ e k ∧
          kappaT q (G k (p j)) = (p j).2 ∧
          kappaU q (G k (p j)) = h k (p j).2 + (p j).1 • r k (p j) := by
        simpa [hG_eq] using hrec
      rw [hp_eq j] at hrec'
      have hp2 : (p j).2 = kappaT q (z (ψ j)) := hrec'.2.1.symm
      rw [← hp2]
      exact (hp_eq j).symm
    · have hrec := joinTU_coord_recover hq_pos hq_le (p j).1 (pow_ne_zero (e k) (hp_mem j).1.2)
        (p j).2 (h k (p j).2) (r k (p j))
      have hG_eq : G k (p j) =
          joinTU (n := n) (q := q) (((p j).1 ^ e k) • (p j).2) ((p j).1 ^ e k)
            (((p j).1 ^ e k) • h k (p j).2 + (((p j).1 ^ e k) * (p j).1) • r k (p j)) := by
        simp only [G, pow_succ]
      have hzq_eq : (G k (p j)) ⟨q - 1, by omega⟩ = (p j).1 ^ e k := by
        simpa [hG_eq] using hrec.1
      rw [← hp_eq j, hzq_eq]
  -- Step 4: Pass to the limit `u(z (ψ j)) = h k (t(z (ψ j))) + ζ j • r k (ζ j, t(z (ψ j))) → h k t_star`.
  obtain ⟨ζ, hζ_mem, hz_eq_G, hζ_pow⟩ := hStep3
  have hStep4 : u_star = h k t_star := by
    let Rk : ℝ := δ₀ ^ ((1 : ℝ) / (e k : ℝ))
    have hRk : 0 < Rk := Real.rpow_pos_of_pos hδ₀ _
    have he_ne : e k ≠ 0 := by have := he k; omega
    have hsψ_lim : Filter.Tendsto (fun j => z (ψ j) ⟨q - 1, by omega⟩) Filter.atTop (𝓝 (0 : ℂ)) :=
      hs_lim.comp hψ_mono.tendsto_atTop
    have hnorm_pow : Filter.Tendsto (fun j => ‖ζ j‖ ^ e k) Filter.atTop (𝓝 (0 : ℝ)) := by
      have hnorm : Filter.Tendsto (fun j => ‖ζ j ^ e k‖) Filter.atTop (𝓝 (0 : ℝ)) := by
        simpa [hζ_pow] using hsψ_lim.norm
      simpa [norm_pow] using hnorm
    have hζ_lim : Filter.Tendsto ζ Filter.atTop (𝓝 (0 : ℂ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hnorm_pow (ε ^ e k) (pow_pos hε _)
      refine ⟨J, fun j hj => ?_⟩
      have hlt : ‖ζ j‖ ^ e k < ε ^ e k := by
        have := hJ j hj
        simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using this
      have hlt' : ‖ζ j‖ < ε :=
        (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le he_ne).mp hlt
      simpa [dist_zero_right] using hlt'
    have htψ_lim : Filter.Tendsto (fun j => kappaT q (z (ψ j))) Filter.atTop (𝓝 t_star) :=
      ht_lim.comp hψ_mono.tendsto_atTop
    have huψ_lim : Filter.Tendsto (fun j => kappaU q (z (ψ j))) Filter.atTop (𝓝 u_star) :=
      hu_lim.comp hψ_mono.tendsto_atTop
    have hh_cont : ContinuousAt (h k) t_star :=
      (hh k).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_star)
    have hh_lim : Filter.Tendsto (fun j => h k (kappaT q (z (ψ j)))) Filter.atTop (𝓝 (h k t_star)) :=
      hh_cont.tendsto.comp htψ_lim
    have hr_cont : ContinuousAt (r k) (0, t_star) := by
      have hopen : IsOpen (disc Rk ×ˢ D) := (isOpen_disc Rk).prod Metric.isOpen_ball
      have hmem : ((0 : ℂ), t_star) ∈ disc Rk ×ˢ D := ⟨zero_mem_disc.mpr hRk, ht_star⟩
      exact (hr k).continuousOn.continuousAt (hopen.mem_nhds hmem)
    have hr_lim : Filter.Tendsto (fun j => r k (ζ j, kappaT q (z (ψ j)))) Filter.atTop
        (𝓝 (r k (0, t_star))) :=
      hr_cont.tendsto.comp (hζ_lim.prodMk_nhds htψ_lim)
    have hu_formula : ∀ j : ℕ,
        kappaU q (z (ψ j)) = h k (kappaT q (z (ψ j))) + ζ j • r k (ζ j, kappaT q (z (ψ j))) := by
      intro j
      have hrec := joinTU_coord_recover hq_pos hq_le (ζ j) (pow_ne_zero (e k) (hζ_mem j).2)
        (kappaT q (z (ψ j))) (h k (kappaT q (z (ψ j)))) (r k (ζ j, kappaT q (z (ψ j))))
      have hG_eq : G k (ζ j, kappaT q (z (ψ j))) =
          joinTU (n := n) (q := q) ((ζ j ^ e k) • kappaT q (z (ψ j))) (ζ j ^ e k)
            ((ζ j ^ e k) • h k (kappaT q (z (ψ j))) +
              ((ζ j ^ e k) * ζ j) • r k (ζ j, kappaT q (z (ψ j)))) := by
        simp only [G, pow_succ]
      have hrec' : kappaU q (G k (ζ j, kappaT q (z (ψ j)))) =
          h k (kappaT q (z (ψ j))) + ζ j • r k (ζ j, kappaT q (z (ψ j))) := by
        simpa [hG_eq] using hrec.2.2
      rw [← hz_eq_G j] at hrec'
      exact hrec'
    have h_rhs_lim : Filter.Tendsto
        (fun j => h k (kappaT q (z (ψ j))) + ζ j • r k (ζ j, kappaT q (z (ψ j))))
        Filter.atTop (𝓝 (h k t_star)) := by
      have hzr : Filter.Tendsto (fun j => ζ j • r k (ζ j, kappaT q (z (ψ j))))
          Filter.atTop (𝓝 (0 : Cn (n - q))) := by
        simpa using hζ_lim.smul hr_lim
      simpa using hh_lim.add hzr
    have hu_lim2 : Filter.Tendsto (fun j => kappaU q (z (ψ j))) Filter.atTop (𝓝 (h k t_star)) := by
      simpa [hu_formula] using h_rhs_lim
    exact tendsto_nhds_unique huψ_lim hu_lim2
  exact ⟨k, hStep4⟩

end Catlin.C87.W6
