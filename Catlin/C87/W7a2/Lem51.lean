import Catlin.C87.W7a2.EnvelopeT
import Catlin.C87.W7a2.EnvelopeTBasic
import Catlin.C87.W7a2.EsetMembers
import Catlin.C87.W7a2.DeltaFiveOne
import Catlin.C87.W7a2.Lem52
import Catlin.C87.W7a1.ImmediateSuccessor
import Catlin.C87.W7a1.ReciprocalGap
import Catlin.C87.W7a1.DerivBounds
import Catlin.C87.W7a1.JetsAtZero
import Catlin.Cited.TaylorWirtinger

set_option autoImplicit false

open scoped ENNReal ComplexConjugate
open Catlin

namespace Catlin.C87

private theorem eq_unitMidx_of_midxAbs_eq_one {n : ℕ} {γ : Fin n → ℕ} (hγ : midxAbs γ = 1) :
    ∃ j : Fin n, γ = unitMidx j := by
  have hex : ∃ j : Fin n, 1 ≤ γ j := by
    by_contra hall
    push Not at hall
    have h0 : midxAbs γ = 0 := Finset.sum_eq_zero fun j _ => Nat.lt_one_iff.mp (hall j)
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, funext fun i => ?_⟩
  have hle : γ j ≤ midxAbs γ :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hj1 : γ j = 1 := by omega
  by_cases hij : i = j
  · subst hij; simp [unitMidx, hj1]
  · have hpair : γ i + γ j ≤ midxAbs γ := by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) γ (Finset.mem_univ j)
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hle' : γ i ≤ ∑ k ∈ Finset.univ.erase j, γ k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem
      change γ j + ∑ k ∈ Finset.univ.erase j, γ k = midxAbs γ at hadd
      omega
    have hi0 : γ i = 0 := by omega
    simp [unitMidx_ne hij, hi0]

private theorem midx_eq_zero_of_midxAbs_eq_zero {n : ℕ} {γ : Fin n → ℕ} (hγ : midxAbs γ = 0) :
    γ = 0 := by
  funext i
  have hle : γ i ≤ midxAbs γ :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change γ i = 0
  omega

private theorem tailAbs_le_midxAbs {n : ℕ} (v : ℕ) (ν : Fin n → ℕ) :
    tailAbs v ν ≤ midxAbs ν := by
  unfold tailAbs midxAbs
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : v ≤ i.val <;> simp [hi]

private theorem list_getLastD_eq_getLast {α : Type*} (l : _root_.List α) (d : α) (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => exact ih (_root_.List.cons_ne_nil b u)

/-- Steps 1–6 of `c87:lem:5.1`: contact on `M^q_η`, Taylor expansion on the tail disc, remainder
bound via `(T1)`, constant-term cancellation, pigeonhole, and pure-tail jet bound. -/
private theorem lem51_contact_jet {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne)
    {ε : ℝ} (hε : ε ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ))) :
    ∃ α₀ β₀ : Fin n → ℕ,
      (α₀, β₀) ∈ H.Pset ∧
      (∀ j : Fin n, j.val < n - S.q → α₀ j = 0 ∧ β₀ j = 0) ∧
      1 ≤ midxAbs (α₀ + β₀) ∧
      midxAbs (α₀ + β₀) ≤ S.T₀ + v ∧
      thetaPair H.Λ H.r1 ε α₀ β₀ ≤ H.Cct * Real.rpow ε (1 / ((S.T₀ + v : ℕ) : ℝ)) := by
  set m : ℕ := S.T₀ + v
  have hm_ge2 : 2 ≤ m := H.two_le_T0_add_v
  have hm_lt : m < S.T := H.T0_add_v_lt_T
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hT_pos : (0 : ℝ) < (S.T : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.one_le_T
  have hε_pos : 0 < ε := lt_of_lt_of_le (S.delta_pos _) hε.1
  have hε_le_δ₀ : ε ≤ S.δ₀ := hε.2.trans (S.delta_le_δ₀ _)
  -- Step 1: Contact on the tail q-disc M^q_η for η = ε^{1/m}.
  let η : ℝ := Real.rpow ε (1 / (m : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε_pos _
  have hη_le_delta_T : η ≤ Real.rpow S.δ₀ (1 / (S.T : ℝ)) := by
    have h1 : η ≤ Real.rpow S.δ₀ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow hε_pos.le hε_le_δ₀ (by positivity)
    have h_exp : 1 / (S.T : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm_pos (by exact_mod_cast hm_lt.le)
    have h2 : Real.rpow S.δ₀ (1 / (m : ℝ)) ≤ Real.rpow S.δ₀ (1 / (S.T : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge S.δ₀_pos S.δ₀_lt_one.le h_exp
    exact h1.trans h2
  have hη_lt_one : η < 1 :=
    lt_of_le_of_lt hη_le_delta_T
      (Real.rpow_lt_one S.δ₀_pos.le S.δ₀_lt_one (one_div_pos.mpr hT_pos))
  have hη_pow_m : η ^ m = ε := by
    change (ε ^ (1 / (m : ℝ))) ^ m = ε
    rw [← Real.rpow_natCast (ε ^ (1 / (m : ℝ))) m,
      ← Real.rpow_mul hε_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have step1 : ∃ zStar ∈ tailDisc n S.q η, (3 / 4 : ℝ) * ε ≤ |H.r1 zStar| := by
    have hη_le_sup : η ≤ Real.rpow (S.delta (seqPlus S.T H.Λ)) (((S.T₀ + v : ℕ) : ℝ)⁻¹) := by
      rw [← one_div]
      exact Real.rpow_le_rpow hε_pos.le hε.2 (by positivity)
    have hcontact := H.contact_tailDisc ⟨hη_pos, hη_le_sup⟩
    rw [hη_pow_m] at hcontact
    have hne : ((fun z => |H.r1 z|) '' tailDisc n S.q η).Nonempty :=
      (tailDisc_nonempty hη_pos).image _
    have hlt_sup : (3 / 4 : ℝ) * ε < sSup ((fun z => |H.r1 z|) '' tailDisc n S.q η) :=
      lt_of_lt_of_le (by linarith) hcontact
    obtain ⟨_, ⟨zStar, hzStar, rfl⟩, hzStar_gt⟩ := exists_lt_of_lt_csSup hne hlt_sup
    exact ⟨zStar, hzStar, hzStar_gt.le⟩
  obtain ⟨zStar, hzStar, hr1_zStar⟩ := step1
  -- Step 2: Taylor expansion on the tail disc via `taylorWirtinger_coordEmbed_of_bound`.
  let e : Fin S.q ↪ Fin n := tailEmbed S.q_le_n
  let ζStar : Cn S.q := Cn.mk (fun i : Fin S.q => zStar (e i))
  let taySum : ℂ := ∑ q ∈ Standard.Calculus.biMidxLe S.q m,
    (H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2) /
      ((midxFact q.1 : ℂ) * (midxFact q.2 : ℂ))) *
      Standard.Calculus.wirtMonomial q.1 q.2 ζStar
  have hcoord_eq : Cited.coordEmbedCLM e ζStar = zStar := by
    apply Cn.ext
    intro j
    by_cases hj : j.val < n - S.q
    · have hne : ∀ i : Fin S.q, j ≠ e i := fun i heq => by
        have hval : j.val = n - S.q + i.val := congrArg Fin.val heq
        omega
      rw [Cited.coordEmbedCLM_apply_of_forall_ne e ζStar hne, hzStar.1 j hj]
    · let i : Fin S.q := ⟨j.val - (n - S.q), by
        have := j.isLt
        have := S.q_le_n
        omega⟩
      have heq : e i = j := Fin.ext (by change n - S.q + (j.val - (n - S.q)) = j.val; omega)
      conv_lhs => rw [← heq]
      rw [Cited.coordEmbedCLM_apply_embed, Cn.mk_apply, heq]
  have hζ_bound : ∀ i : Fin S.q, ‖ζStar i‖ ≤ η := by
    have hnorm_z : ‖zStar‖ < η := ((mem_tailDisc_iff_norm_lt hη_pos).mp hzStar).2
    have hnorm_ζ : ‖ζStar‖ < η := by
      rwa [← Cited.norm_coordEmbedCLM e ζStar, hcoord_eq]
    intro i
    exact (PiLp.norm_apply_le ζStar i).trans hnorm_ζ.le
  have step2 :
      ‖cplx H.r1 zStar - taySum‖ ≤
        ((2 * (S.q : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)) * H.Bk (m + 1) * η ^ (m + 1) := by
    have hzStar_poly : zStar ∈ unitPolydisc n :=
      tailDisc_subset_unitPolydisc hη_pos hη_lt_one.le hzStar
    have hseg : ∀ u ∈ segment ℝ (0 : Cn S.q) ζStar,
        Cited.coordEmbedCLM e u ∈ unitPolydisc n := by
      let L : Cn S.q →L[ℝ] Cn n := (Cited.coordEmbedCLM e).restrictScalars ℝ
      intro u hu
      rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
      have hmem : L (a • (0 : Cn S.q) + b • ζStar) ∈ segment ℝ (0 : Cn n) zStar := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        rw [L.map_add, L.map_smul, L.map_smul, L.map_zero]
        change a • (0 : Cn n) + b • zStar = a • (0 : Cn n) + b • Cited.coordEmbedCLM e ζStar
        rw [hcoord_eq]
      exact convex_unitPolydisc.segment_subset zero_mem_unitPolydisc hzStar_poly hmem
    have hF_cd : ContDiffOn ℝ (m + 1 : ℕ) (cplx H.r1) (unitPolydisc n) :=
      H.smooth_r1.cplx.of_le (by simp)
    have hM : ∀ u ∈ segment ℝ (0 : Cn S.q) ζStar, ∀ α β : Fin S.q → ℕ,
        midxAbs α + midxAbs β = m + 1 →
        ‖wirt (Cited.midxExtend e α) (Cited.midxExtend e β) (cplx H.r1)
          (Cited.coordEmbedCLM e u)‖ ≤ H.Bk (m + 1) := by
      intro u hu α β hαβ
      have hdb := (derivBounds H.toApproxBoundarySystem
        (Cited.midxExtend e α) (Cited.midxExtend e β) (hseg u hu)).1
      rw [Cited.midxAbs_midxExtend, Cited.midxAbs_midxExtend, hαβ] at hdb
      exact hdb
    have htay := Cited.taylorWirtinger_coordEmbed_of_bound e isOpen_unitPolydisc hF_cd hseg
      hη_pos.le hζ_bound hM
    rw [hcoord_eq] at htay
    exact htay
  -- Step 3: Remainder bound ≤ (1/4) * ε via (T1).
  have step3 : ‖cplx H.r1 zStar - taySum‖ ≤ (1 / 4 : ℝ) * ε := by
    have hm1_le_T : m + 1 ≤ S.T := by omega
    have hfact_ge1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m + 1))
    have h2q_ge1 : (1 : ℝ) ≤ 2 * (S.q : ℝ) := by
      have : (1 : ℝ) ≤ (S.q : ℝ) := by exact_mod_cast S.one_le_q
      linarith
    have h2q_pow_nn : 0 ≤ (2 * (S.q : ℝ)) ^ (m + 1) := by positivity
    have hpow_le : (2 * (S.q : ℝ)) ^ (m + 1) ≤ (2 * (S.q : ℝ)) ^ S.T :=
      pow_le_pow_right₀ h2q_ge1 hm1_le_T
    have hdiv_le : (2 * (S.q : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ (2 * (S.q : ℝ)) ^ S.T :=
      (div_le_self h2q_pow_nn hfact_ge1).trans hpow_le
    have hBk_pos : 0 ≤ H.Bk (m + 1) := (B.derivBound_pos n (m + 1)).le
    have hBk_le : H.Bk (m + 1) ≤ H.BstarT := B.le_derivBoundMax n hm1_le_T
    have hBstar_nn : 0 ≤ H.BstarT := (B.derivBoundMax_pos n S.T).le
    have hη_pow1 : η ^ (m + 1) ≤ ε * Real.rpow S.δ₀ (1 / (S.T : ℝ)) := by
      rw [pow_succ, hη_pow_m]
      exact mul_le_mul_of_nonneg_left hη_le_delta_T hε_pos.le
    have hT1 : (2 * (S.q : ℝ)) ^ S.T * H.BstarT * Real.rpow S.δ₀ (1 / (S.T : ℝ)) ≤ 1 / 4 :=
      deltaFiveOne_T1 S.one_le_q S.one_le_T (B.derivBoundMax_pos n S.T) S.δ₀_pos.le hδ₀
    have h_mul1 :
        ((2 * (S.q : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)) * H.Bk (m + 1) ≤
          (2 * (S.q : ℝ)) ^ S.T * H.BstarT :=
      mul_le_mul hdiv_le hBk_le hBk_pos (by positivity)
    have h_mul2 :
        ((2 * (S.q : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)) * H.Bk (m + 1) * η ^ (m + 1) ≤
          (2 * (S.q : ℝ)) ^ S.T * H.BstarT * (ε * Real.rpow S.δ₀ (1 / (S.T : ℝ))) :=
      mul_le_mul h_mul1 hη_pow1 (pow_nonneg hη_pos.le _) (mul_nonneg (by positivity) hBstar_nn)
    calc ‖cplx H.r1 zStar - taySum‖
        ≤ ((2 * (S.q : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)) * H.Bk (m + 1) * η ^ (m + 1) :=
          step2
      _ ≤ (2 * (S.q : ℝ)) ^ S.T * H.BstarT * (ε * Real.rpow S.δ₀ (1 / (S.T : ℝ))) := h_mul2
      _ = ((2 * (S.q : ℝ)) ^ S.T * H.BstarT * Real.rpow S.δ₀ (1 / (S.T : ℝ))) * ε := by ring
      _ ≤ (1 / 4 : ℝ) * ε := mul_le_mul_of_nonneg_right hT1 hε_pos.le
  -- Step 4: Constant term c_{00} = 0 vanishes; lower bound on active terms of order 1 ≤ |ν| ≤ m.
  let activeTerms : Finset ((Fin S.q → ℕ) × (Fin S.q → ℕ)) :=
    (Standard.Calculus.biMidxLe S.q m).filter fun q => 1 ≤ midxAbs q.1 + midxAbs q.2
  have step4 :
      (1 / 2 : ℝ) * ε ≤
        ∑ q ∈ activeTerms,
          ‖H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2)‖ *
            η ^ (midxAbs q.1 + midxAbs q.2) := by
    have hnorm_tay : (1 / 2 : ℝ) * ε ≤ ‖taySum‖ := by
      have htri : ‖cplx H.r1 zStar‖ ≤ ‖taySum‖ + ‖cplx H.r1 zStar - taySum‖ := by
        calc ‖cplx H.r1 zStar‖ = ‖taySum + (cplx H.r1 zStar - taySum)‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖taySum‖ + ‖cplx H.r1 zStar - taySum‖ := norm_add_le _ _
      have hr1_norm : ‖cplx H.r1 zStar‖ = |H.r1 zStar| := Complex.norm_real (H.r1 zStar)
      linarith
    have hsum_eq : taySum = ∑ q ∈ activeTerms,
        (H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2) /
          ((midxFact q.1 : ℂ) * (midxFact q.2 : ℂ))) *
          Standard.Calculus.wirtMonomial q.1 q.2 ζStar := by
      dsimp only [taySum, activeTerms]
      symm
      refine Finset.sum_filter_of_ne fun q _ hne => ?_
      by_contra hlt
      have h0 : midxAbs q.1 + midxAbs q.2 = 0 := by omega
      have hq1 : q.1 = 0 := midx_eq_zero_of_midxAbs_eq_zero (by omega)
      have hq2 : q.2 = 0 := midx_eq_zero_of_midxAbs_eq_zero (by omega)
      apply hne
      rw [hq1, hq2, Cited.midxExtend_zero, H.c_zero_zero]
      simp
    have hsum_le : ‖taySum‖ ≤ ∑ q ∈ activeTerms,
        ‖H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2)‖ *
          η ^ (midxAbs q.1 + midxAbs q.2) := by
      rw [hsum_eq]
      calc ‖∑ q ∈ activeTerms,
            (H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2) /
              ((midxFact q.1 : ℂ) * (midxFact q.2 : ℂ))) *
              Standard.Calculus.wirtMonomial q.1 q.2 ζStar‖
          ≤ ∑ q ∈ activeTerms,
              ‖(H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2) /
                ((midxFact q.1 : ℂ) * (midxFact q.2 : ℂ))) *
                Standard.Calculus.wirtMonomial q.1 q.2 ζStar‖ := norm_sum_le _ _
        _ ≤ ∑ q ∈ activeTerms,
              ‖H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2)‖ *
                η ^ (midxAbs q.1 + midxAbs q.2) := by
            refine Finset.sum_le_sum fun q _ => ?_
            simp only [norm_mul, norm_div, Complex.norm_natCast]
            have hfact_ge1 : (1 : ℝ) ≤ (midxFact q.1 : ℝ) * (midxFact q.2 : ℝ) := by
              have h1 : 1 ≤ midxFact q.1 := midxFact_pos q.1
              have h2 : 1 ≤ midxFact q.2 := midxFact_pos q.2
              exact_mod_cast Nat.mul_le_mul h1 h2
            have hdiv : ‖H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2)‖ /
                ((midxFact q.1 : ℝ) * (midxFact q.2 : ℝ)) ≤
                ‖H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2)‖ :=
              div_le_self (norm_nonneg _) hfact_ge1
            have hmono := Cited.norm_wirtMonomial_le_pow q.1 q.2 hζ_bound
            exact mul_le_mul hdiv hmono (norm_nonneg _) (norm_nonneg _)
    exact hnorm_tay.trans hsum_le
  -- Step 5: Pigeonhole among at most (m+1)^{2q} ≤ T^{2q} terms gives pure-tail (α₀, β₀).
  have step5 :
      ∃ α₀ β₀ : Fin n → ℕ,
        (∀ j : Fin n, j.val < n - S.q → α₀ j = 0 ∧ β₀ j = 0) ∧
        1 ≤ midxAbs (α₀ + β₀) ∧
        midxAbs (α₀ + β₀) ≤ m ∧
        ε / H.Cct ≤ ‖H.c α₀ β₀‖ * η ^ midxAbs (α₀ + β₀) ∧
        H.c α₀ β₀ ≠ 0 := by
    have hact_ne : activeTerms.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at step4
      linarith
    have hcard_le : activeTerms.card ≤ S.T ^ (2 * S.q) := by
      calc activeTerms.card
          ≤ (Standard.Calculus.biMidxLe S.q m).card := Finset.card_filter_le _ _
        _ ≤ (m + 1) ^ (2 * S.q) := Cited.card_biMidxLe_le S.q m
        _ ≤ S.T ^ (2 * S.q) := Nat.pow_le_pow_left (by omega) _
    have hterm_ex : ∃ q ∈ activeTerms,
        ε / H.Cct ≤ ‖H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2)‖ *
          η ^ (midxAbs q.1 + midxAbs q.2) := by
      by_contra hlt
      push Not at hlt
      have hsum_lt : ∑ q ∈ activeTerms,
          ‖H.c (Cited.midxExtend e q.1) (Cited.midxExtend e q.2)‖ *
            η ^ (midxAbs q.1 + midxAbs q.2) < (activeTerms.card : ℝ) * (ε / H.Cct) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_lt_sum_of_nonempty hact_ne hlt
      have hcard_bound : (activeTerms.card : ℝ) * (ε / H.Cct) ≤ (1 / 2 : ℝ) * ε := by
        have hcard_R : (activeTerms.card : ℝ) ≤ (S.T : ℝ) ^ (2 * S.q) := by
          exact_mod_cast hcard_le
        have hT_pow_pos : (0 : ℝ) < (S.T : ℝ) ^ (2 * S.q) := pow_pos hT_pos _
        have hCct_eq : H.Cct = 2 * (S.T : ℝ) ^ (2 * S.q) := rfl
        calc (activeTerms.card : ℝ) * (ε / H.Cct)
            ≤ (S.T : ℝ) ^ (2 * S.q) * (ε / H.Cct) :=
              mul_le_mul_of_nonneg_right hcard_R (div_nonneg hε_pos.le H.Cct_pos.le)
          _ = (1 / 2 : ℝ) * ε := by
              rw [hCct_eq]
              field_simp
      linarith
    obtain ⟨q₀, hq₀, hq₀_le⟩ := hterm_ex
    have hq₀_mem := Finset.mem_filter.mp hq₀
    have hq₀_deg : midxAbs q₀.1 + midxAbs q₀.2 ≤ m :=
      Standard.Calculus.mem_biMidxLe.mp hq₀_mem.1
    have hq₀_ge1 : 1 ≤ midxAbs q₀.1 + midxAbs q₀.2 := hq₀_mem.2
    let α₀ : Fin n → ℕ := Cited.midxExtend e q₀.1
    let β₀ : Fin n → ℕ := Cited.midxExtend e q₀.2
    have h_abs : midxAbs (α₀ + β₀) = midxAbs q₀.1 + midxAbs q₀.2 := by
      rw [← Cited.midxAbs_midxExtend e q₀.1, ← Cited.midxAbs_midxExtend e q₀.2]
      simp only [midxAbs, Pi.add_apply, Finset.sum_add_distrib]
      rfl
    have h_tail : ∀ j : Fin n, j.val < n - S.q → α₀ j = 0 ∧ β₀ j = 0 := by
      intro j hj
      have hne : ∀ i : Fin S.q, j ≠ e i := fun i heq => by
        have hval : j.val = n - S.q + i.val := congrArg Fin.val heq
        omega
      exact ⟨Cited.midxExtend_apply_of_forall_ne e q₀.1 hne,
        Cited.midxExtend_apply_of_forall_ne e q₀.2 hne⟩
    have h_ne0 : H.c α₀ β₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_mul] at hq₀_le
      have hpos : 0 < ε / H.Cct := div_pos hε_pos H.Cct_pos
      linarith
    refine ⟨α₀, β₀, h_tail, ?_, ?_, ?_, h_ne0⟩
    · omega
    · omega
    · rw [h_abs]; exact hq₀_le
  obtain ⟨α₀, β₀, hα₀β₀_tail, hα₀β₀_ge1, hα₀β₀_lem, hα₀β₀_ct, hα₀β₀_ne⟩ := step5
  -- Step 6: Pure-tail membership in P^{(T)} and contact bound θ_ε(α₀, β₀) ≤ C_ct ε^{1/m}.
  have hhead0 : headWt H.Λ (α₀ + β₀) = 0 := by
    unfold headWt
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < H.Λ.length
    · have hj_nq : j.val < n - S.q := by
        have := H.cl_i_len
        have := H.v_le_n_sub_q
        omega
      have h0 := hα₀β₀_tail j hj_nq
      simp [hj, h0.1, h0.2]
    · simp [hj]
  have htail_eq : tailAbs H.Λ.length (α₀ + β₀) = midxAbs (α₀ + β₀) := by
    unfold tailAbs midxAbs
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : H.Λ.length ≤ j.val
    · simp [hj]
    · have hj_nq : j.val < n - S.q := by
        have := H.cl_i_len
        have := H.v_le_n_sub_q
        omega
      have h0 := hα₀β₀_tail j hj_nq
      simp [hj, h0.1, h0.2]
  have hdeg_sum : midxAbs α₀ + midxAbs β₀ = midxAbs (α₀ + β₀) := by
    simp [midxAbs, Finset.sum_add_distrib]
  have hmem : (α₀, β₀) ∈ H.Pset := by
    refine ⟨?_, ?_, ?_, hα₀β₀_ne⟩
    · rw [hdeg_sum]; exact hα₀β₀_lem.trans hm_lt.le
    · rw [hhead0]; exact zero_lt_one
    · rw [htail_eq]; exact hα₀β₀_ge1
  have htheta : thetaPair H.Λ H.r1 ε α₀ β₀ ≤ H.Cct * Real.rpow ε (1 / (m : ℝ)) := by
    set k : ℕ := midxAbs (α₀ + β₀)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hc_pos : 0 < ‖H.c α₀ β₀‖ := norm_pos_iff.mpr hα₀β₀_ne
    have hdiv_le : ε / ‖H.c α₀ β₀‖ ≤ H.Cct * η ^ k := by
      rw [div_le_iff₀ hc_pos]
      have := (div_le_iff₀ H.Cct_pos).mp hα₀β₀_ct
      linarith [mul_comm H.Cct (‖H.c α₀ β₀‖ * η ^ k)]
    have hCct_ge1 : 1 ≤ H.Cct := by linarith [H.two_le_Cct]
    have hCct_pow : H.Cct ≤ H.Cct ^ k := le_self_pow₀ hCct_ge1 (by omega : k ≠ 0)
    have hdiv_pow : ε / ‖H.c α₀ β₀‖ ≤ (H.Cct * η) ^ k := by
      calc ε / ‖H.c α₀ β₀‖ ≤ H.Cct * η ^ k := hdiv_le
        _ ≤ H.Cct ^ k * η ^ k := mul_le_mul_of_nonneg_right hCct_pow (pow_nonneg hη_pos.le k)
        _ = (H.Cct * η) ^ k := (mul_pow H.Cct η k).symm
    have hrpow_le : (ε / ‖H.c α₀ β₀‖) ^ (1 / (k : ℝ)) ≤
        ((H.Cct * η) ^ k) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (div_nonneg hε_pos.le hc_pos.le) hdiv_pow (by positivity)
    have hrhs_eq : ((H.Cct * η) ^ k) ^ (1 / (k : ℝ)) = H.Cct * η := by
      rw [← Real.rpow_natCast (H.Cct * η) k,
        ← Real.rpow_mul (mul_nonneg H.Cct_pos.le hη_pos.le),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    have hlhs_eq : thetaPair H.Λ H.r1 ε α₀ β₀ =
        (ε / ‖H.c α₀ β₀‖) ^ (1 / (k : ℝ)) := by
      unfold thetaPair
      change ε ^ ((1 - headWt H.Λ (α₀ + β₀)) / (tailAbs H.Λ.length (α₀ + β₀) : ℝ)) *
          ‖H.c α₀ β₀‖ ^ (-(1 / (tailAbs H.Λ.length (α₀ + β₀) : ℝ))) =
        (ε / ‖H.c α₀ β₀‖) ^ (1 / (k : ℝ))
      rw [hhead0, sub_zero, htail_eq,
        Real.div_rpow hε_pos.le hc_pos.le,
        Real.rpow_neg hc_pos.le, ← div_eq_mul_inv]
    change thetaPair H.Λ H.r1 ε α₀ β₀ ≤ H.Cct * η
    rw [hlhs_eq, ← hrhs_eq]
    exact hrpow_le
  exact ⟨α₀, β₀, hmem, hα₀β₀_tail, hα₀β₀_ge1, hα₀β₀_lem, htheta⟩

/-- Step 7 of `c87:lem:5.1`: finiteness, nonemptiness, attainment of `D^{(T)}(ε)`, and the upper
bound chain `≤ C_ct ε^{1/m} ≤ ε^{1/T} ≤ 1` via `(T4)`. -/
private theorem lem51_envelope_bounds {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne)
    {ε : ℝ} (hε : ε ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)))
    {α₀ β₀ : Fin n → ℕ} (hmem : (α₀, β₀) ∈ H.Pset)
    (htheta : thetaPair H.Λ H.r1 ε α₀ β₀ ≤ H.Cct * Real.rpow ε (1 / ((S.T₀ + v : ℕ) : ℝ))) :
    let θSet : Set ℝ :=
      (fun q : (Fin n → ℕ) × (Fin n → ℕ) => thetaPair H.Λ H.r1 ε q.1 q.2) '' H.Pset
    θSet.Finite ∧
    θSet.Nonempty ∧
    IsLeast θSet (H.DReal ε) ∧
    H.D ε = ENNReal.ofReal (H.DReal ε) ∧
    0 < H.DReal ε ∧
    H.DReal ε ≤ H.Cct * Real.rpow ε (1 / ((S.T₀ + v : ℕ) : ℝ)) ∧
    H.Cct * Real.rpow ε (1 / ((S.T₀ + v : ℕ) : ℝ)) ≤ Real.rpow ε (1 / (S.T : ℝ)) ∧
    Real.rpow ε (1 / (S.T : ℝ)) ≤ 1 := by
  set m : ℕ := S.T₀ + v
  have hm_ge2 : 2 ≤ m := H.two_le_T0_add_v
  have hm_lt : m < S.T := H.T0_add_v_lt_T
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hT_pos : (0 : ℝ) < (S.T : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.one_le_T
  have hε_pos : 0 < ε := lt_of_lt_of_le (S.delta_pos _) hε.1
  have hε_le_δ₀ : ε ≤ S.δ₀ := hε.2.trans (S.delta_le_δ₀ _)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt hε_le_δ₀ S.δ₀_lt_one
  let θSet : Set ℝ :=
    (fun q : (Fin n → ℕ) × (Fin n → ℕ) => thetaPair H.Λ H.r1 ε q.1 q.2) '' H.Pset
  have hP_fin : H.Pset.Finite := (envelopeTBasic H).1.1
  have hP_ne : H.Pset.Nonempty := ⟨(α₀, β₀), hmem⟩
  have hθ_fin : θSet.Finite := hP_fin.image _
  have hθ_ne : θSet.Nonempty := hP_ne.image _
  have hD_eq : H.D ε = ENNReal.ofReal (H.DReal ε) := (ofReal_envelopeTReal hP_ne ε).symm
  have hDReal_pos : 0 < H.DReal ε := envelopeTReal_pos hP_ne hε_pos
  have hIsLeast : IsLeast θSet (H.DReal ε) := by
    obtain ⟨pmin, hpmin, hmin_eq⟩ := exists_mem_PsetT_eq_envelopeT hP_ne ε
    have hmin_pos : 0 < thetaPair H.Λ H.r1 ε pmin.1 pmin.2 :=
      thetaPair_pos_of_mem_PsetT (T := S.T) hpmin hε_pos
    have hval_eq : H.DReal ε = thetaPair H.Λ H.r1 ε pmin.1 pmin.2 := by
      have h1 : ENNReal.ofReal (H.DReal ε) =
          ENNReal.ofReal (thetaPair H.Λ H.r1 ε pmin.1 pmin.2) := by
        rw [← hD_eq]; exact hmin_eq
      exact (ENNReal.ofReal_eq_ofReal_iff hDReal_pos.le hmin_pos.le).mp h1
    refine ⟨⟨pmin, hpmin, hval_eq.symm⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hq_pos : 0 < thetaPair H.Λ H.r1 ε q.1 q.2 :=
      thetaPair_pos_of_mem_PsetT (T := S.T) hq hε_pos
    have hle_enn : ENNReal.ofReal (H.DReal ε) ≤
        ENNReal.ofReal (thetaPair H.Λ H.r1 ε q.1 q.2) := by
      rw [← hD_eq]
      exact envelopeT_le_thetaPair_of_mem (T := S.T) ε hq
    exact (ENNReal.ofReal_le_ofReal_iff hq_pos.le).mp hle_enn
  have hDReal_le : H.DReal ε ≤ H.Cct * Real.rpow ε (1 / (m : ℝ)) :=
    (hIsLeast.2 ⟨(α₀, β₀), hmem, rfl⟩).trans htheta
  have hCct_chain : H.Cct * Real.rpow ε (1 / (m : ℝ)) ≤ Real.rpow ε (1 / (S.T : ℝ)) := by
    have hm_le_Tsub : (m : ℝ) ≤ (S.T : ℝ) - 1 := by
      have : m + 1 ≤ S.T := by omega
      have : (m : ℝ) + 1 ≤ (S.T : ℝ) := by exact_mod_cast this
      linarith
    have h_exp_le : 1 / (S.T : ℝ) + 1 / ((S.T : ℝ) ^ 2) ≤ 1 / (m : ℝ) := by
      have h1 : (1 / (S.T : ℝ) + 1 / ((S.T : ℝ) ^ 2)) * (m : ℝ) ≤ 1 := by
        calc (1 / (S.T : ℝ) + 1 / ((S.T : ℝ) ^ 2)) * (m : ℝ)
            ≤ (1 / (S.T : ℝ) + 1 / ((S.T : ℝ) ^ 2)) * ((S.T : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hm_le_Tsub (by positivity)
          _ = ((S.T : ℝ) ^ 2 - 1) / ((S.T : ℝ) ^ 2) := by
              have hTne : (S.T : ℝ) ≠ 0 := hT_pos.ne'
              field_simp
              ring
          _ ≤ 1 := by
              rw [div_le_one (sq_pos_of_pos hT_pos)]
              linarith
      exact (le_div_iff₀ hm_pos).mpr h1
    have hrpow_m : Real.rpow ε (1 / (m : ℝ)) ≤
        Real.rpow ε (1 / (S.T : ℝ)) * Real.rpow ε (1 / ((S.T : ℝ) ^ 2)) := by
      change ε ^ (1 / (m : ℝ)) ≤ ε ^ (1 / (S.T : ℝ)) * ε ^ (1 / ((S.T : ℝ) ^ 2))
      calc ε ^ (1 / (m : ℝ))
          ≤ ε ^ (1 / (S.T : ℝ) + 1 / ((S.T : ℝ) ^ 2)) :=
            Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_one.le h_exp_le
        _ = ε ^ (1 / (S.T : ℝ)) * ε ^ (1 / ((S.T : ℝ) ^ 2)) :=
            Real.rpow_add hε_pos _ _
    have hrpow_sq : Real.rpow ε (1 / ((S.T : ℝ) ^ 2)) ≤ Real.rpow S.δ₀ (1 / ((S.T : ℝ) ^ 2)) :=
      Real.rpow_le_rpow hε_pos.le hε_le_δ₀ (by positivity)
    have hT4 : H.Cct * Real.rpow S.δ₀ (1 / ((S.T : ℝ) ^ 2)) ≤ 1 :=
      deltaFiveOne_T4 S.one_le_T S.δ₀_pos.le hδ₀
    calc H.Cct * Real.rpow ε (1 / (m : ℝ))
        ≤ H.Cct * (Real.rpow ε (1 / (S.T : ℝ)) * Real.rpow S.δ₀ (1 / ((S.T : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (hrpow_m.trans (mul_le_mul_of_nonneg_left hrpow_sq
            (Real.rpow_nonneg hε_pos.le _))) H.Cct_pos.le
      _ = (H.Cct * Real.rpow S.δ₀ (1 / ((S.T : ℝ) ^ 2))) * Real.rpow ε (1 / (S.T : ℝ)) := by ring
      _ ≤ 1 * Real.rpow ε (1 / (S.T : ℝ)) :=
          mul_le_mul_of_nonneg_right hT4 (Real.rpow_nonneg hε_pos.le _)
      _ = Real.rpow ε (1 / (S.T : ℝ)) := one_mul _
  have hrpow_T_le1 : Real.rpow ε (1 / (S.T : ℝ)) ≤ 1 :=
    Real.rpow_le_one hε_pos.le hε_lt_one.le (by positivity)
  exact ⟨hθ_fin, hθ_ne, hIsLeast, hD_eq, hDReal_pos, hDReal_le, hCct_chain, hrpow_T_le1⟩

/-- Step 8 of `c87:lem:5.1`: upper endpoint `λ(α, β) ≤ T₀ + v` for any attaining pair via
`reciprocalGap` and `(T2)`. -/
private theorem lem51_upper_endpoint {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne)
    {ε : ℝ} (hε : ε ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)))
    (hD_eq : H.D ε = ENNReal.ofReal (H.DReal ε)) (hDReal_pos : 0 < H.DReal ε)
    (hDReal_le : H.DReal ε ≤ H.Cct * Real.rpow ε (1 / ((S.T₀ + v : ℕ) : ℝ)))
    {α β : Fin n → ℕ} (hp : (α, β) ∈ H.Pset)
    (hAtt : ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = H.D ε) :
    pairWeight H.Λ α β ≤ ((S.T₀ + v : ℕ) : ℝ) := by
  set m : ℕ := S.T₀ + v
  have hm_ge2 : 2 ≤ m := H.two_le_T0_add_v
  have hm_lt : m < S.T := H.T0_add_v_lt_T
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hT_pos : (0 : ℝ) < (S.T : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.one_le_T
  have hε_pos : 0 < ε := lt_of_lt_of_le (S.delta_pos _) hε.1
  have hε_le_δ₀ : ε ≤ S.δ₀ := hε.2.trans (S.delta_le_δ₀ _)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt hε_le_δ₀ S.δ₀_lt_one
  have hv_len : H.Λ.length ≤ n - S.q := by rw [H.cl_i_len]; exact H.v_le_n_sub_q
  by_contra hlt
  push Not at hlt
  have hθ_pos : 0 < thetaPair H.Λ H.r1 ε α β :=
    @thetaPair_pos_of_mem_PsetT n S.T H.Λ H.r1 ε (α, β) hp hε_pos
  have hθ_eq : thetaPair H.Λ H.r1 ε α β = H.DReal ε :=
    (ENNReal.ofReal_eq_ofReal_iff hθ_pos.le hDReal_pos.le).mp (hAtt.trans hD_eq)
  have hν0 : (α + β) ⟨0, S.n_pos⟩ = 0 :=
    ((EsetMembers S.one_le_T H.cl_i_mem hv_len).1 (α + β) hp.2.1 hp.2.2.1).1
  have hbT : tailAbs H.Λ.length (α + β) ≤ S.T := by
    have h1 := tailAbs_le_midxAbs H.Λ.length (α + β)
    have h2 : midxAbs (α + β) = midxAbs α + midxAbs β := by
      simp [midxAbs, Finset.sum_add_distrib]
    exact h1.trans (h2 ▸ hp.1)
  have hgap := reciprocalGap S.n_pos H.cl_i_mem hν0 hp.2.1 hp.2.2.1 hbT
    (by omega : 1 ≤ m) hm_lt.le (ne_of_gt hlt)
  let lam : ℝ := pairWeight H.Λ α β
  have h_abs_eq : |1 / (m : ℝ) - 1 / lam| = 1 / (m : ℝ) - 1 / lam :=
    abs_of_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hm_pos hlt))
  let g : ℝ := ((S.T : ℝ) ^ (n + 1))⁻¹
  have hg_pos : 0 < g := inv_pos.mpr (pow_pos hT_pos _)
  have hlen_le_n : H.Λ.length + 1 ≤ n + 1 := by
    have := H.v_lt_n
    rw [H.cl_i_len]
    omega
  have hT_ge1 : (1 : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.one_le_T
  have hpow_le : (S.T : ℝ) ^ (H.Λ.length + 1) ≤ (S.T : ℝ) ^ (n + 1) :=
    pow_le_pow_right₀ hT_ge1 hlen_le_n
  have hg_le : g ≤ ((S.T : ℝ) ^ (H.Λ.length + 1))⁻¹ :=
    inv_anti₀ (pow_pos hT_pos _) hpow_le
  have hgap' : ((S.T : ℝ) ^ (H.Λ.length + 1))⁻¹ ≤ 1 / (m : ℝ) - 1 / lam := by
    change ((S.T : ℝ) ^ (H.Λ.length + 1))⁻¹ ≤
      |1 / (m : ℝ) - 1 / ((tailAbs H.Λ.length (α + β) : ℝ) / (1 - headWt H.Λ (α + β)))| at hgap
    rw [← h_abs_eq]
    exact hgap
  have hinv_le : 1 / lam ≤ 1 / (m : ℝ) - g := by
    linarith [hg_le.trans hgap']
  have hT2 : Real.rpow S.δ₀ g < H.mT / H.Cct := by
    have hraw := deltaFiveOne_T2 S.one_le_T (B.derivBoundMax_pos n S.T) S.δ₀_pos.le hδ₀
    have hg_eq : 1 / ((S.T ^ (n + 1) : ℕ) : ℝ) = g := by
      dsimp only [g]
      push_cast
      rw [one_div]
    rwa [hg_eq] at hraw
  have hε_g_lt : Real.rpow ε g < H.mT / H.Cct :=
    lt_of_le_of_lt (Real.rpow_le_rpow hε_pos.le hε_le_δ₀ hg_pos.le) hT2
  have hε_g_pos : 0 < Real.rpow ε g := Real.rpow_pos_of_pos hε_pos g
  have hCct_lt : H.Cct < H.mT / Real.rpow ε g := by
    rw [lt_div_iff₀ hε_g_pos]
    have hmul := (lt_div_iff₀ H.Cct_pos).mp hε_g_lt
    rwa [mul_comm]
  have hm_rpow_pos : 0 < Real.rpow ε (1 / (m : ℝ)) := Real.rpow_pos_of_pos hε_pos _
  have h_env := ((envelopeTBasic H).2.2.1.1 α β hp ε ⟨hε_pos, hε_lt_one.le⟩).2
  have hrpow_anti : Real.rpow ε (1 / (m : ℝ) - g) ≤ Real.rpow ε (1 / lam) :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_one.le hinv_le
  have hrpow_sub : Real.rpow ε (1 / (m : ℝ) - g) =
      Real.rpow ε (1 / (m : ℝ)) / Real.rpow ε g := by
    change ε ^ (1 / (m : ℝ) - g) = ε ^ (1 / (m : ℝ)) / ε ^ g
    exact Real.rpow_sub hε_pos _ _
  have hlt1 : H.DReal ε < H.mT * Real.rpow ε (1 / (m : ℝ) - g) := by
    calc H.DReal ε ≤ H.Cct * Real.rpow ε (1 / (m : ℝ)) := hDReal_le
      _ < (H.mT / Real.rpow ε g) * Real.rpow ε (1 / (m : ℝ)) :=
          mul_lt_mul_of_pos_right hCct_lt hm_rpow_pos
      _ = H.mT * Real.rpow ε (1 / (m : ℝ) - g) := by
          rw [hrpow_sub]; ring
  have hle2 : H.mT * Real.rpow ε (1 / (m : ℝ) - g) ≤ H.DReal ε := by
    calc H.mT * Real.rpow ε (1 / (m : ℝ) - g)
        ≤ H.mT * Real.rpow ε (1 / lam) :=
          mul_le_mul_of_nonneg_left hrpow_anti H.mT_pos.le
      _ ≤ thetaPair H.Λ H.r1 ε α β := h_env
      _ = H.DReal ε := hθ_eq
  exact lt_irrefl _ (lt_of_lt_of_le hlt1 hle2)

/-- Step 9 of `c87:lem:5.1`: lower endpoint `λ̃_1 = 2 ≤ λ(α, β)` when `v = 1` via `jetsAtZero`. -/
private theorem lem51_lower_v1 {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hv1 : v = 1)
    {α β : Fin n → ℕ} (hp : (α, β) ∈ H.Pset) :
    H.tildeLamV ≤ pairWeight H.Λ α β := by
  have hv_len : H.Λ.length ≤ n - S.q := by rw [H.cl_i_len]; exact H.v_le_n_sub_q
  have hlen1 : H.Λ.length = 1 := by rw [H.cl_i_len, hv1]
  have hΛ_eq : H.Λ = [1] := by
    obtain ⟨x, hx⟩ := _root_.List.length_eq_one_iff.mp hlen1
    have h0 := H.toApproxBoundarySystem.lam_first_eq_one
    simp only [hx, _root_.List.getElem_singleton] at h0
    rw [hx, h0]
  have htilde2 : H.tildeLamV = 2 := by
    unfold Sec5Standing.tildeLamV
    rw [hΛ_eq, tildeLam_singleton_one]
  have hν0 : (α + β) ⟨0, S.n_pos⟩ = 0 :=
    ((EsetMembers S.one_le_T H.cl_i_mem hv_len).1 (α + β) hp.2.1 hp.2.2.1).1
  have hα0 : α ⟨0, S.n_pos⟩ = 0 := by
    have := hν0; simp only [Pi.add_apply] at this; omega
  have hβ0 : β ⟨0, S.n_pos⟩ = 0 := by
    have := hν0; simp only [Pi.add_apply] at this; omega
  have hhead0 : headWt H.Λ (α + β) = 0 := by
    unfold headWt
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < H.Λ.length
    · have hj_lt1 : j.val < 1 := by omega
      have hj0 : j = ⟨0, S.n_pos⟩ := Fin.ext (Nat.lt_one_iff.mp hj_lt1)
      subst hj0
      simp [hj, hν0]
    · simp [hj]
  have htail_eq : tailAbs H.Λ.length (α + β) = midxAbs α + midxAbs β := by
    rw [hlen1]
    have h1 : tailAbs 1 (α + β) = midxAbs (α + β) := by
      unfold tailAbs midxAbs
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : 1 ≤ j.val
      · simp [hj]
      · have hj0 : j = ⟨0, S.n_pos⟩ := Fin.ext (by change j.val = 0; omega)
        subst hj0
        simp [hj, hν0]
    rw [h1]
    simp [midxAbs, Finset.sum_add_distrib]
  have hpw : pairWeight H.Λ α β = ((midxAbs α + midxAbs β : ℕ) : ℝ) := by
    unfold pairWeight
    rw [htail_eq, hhead0, sub_zero, div_one]
  have hb_ge1 : 1 ≤ midxAbs α + midxAbs β := by
    have := hp.2.2.1
    rw [htail_eq] at this
    exact this
  have h_not_one : midxAbs α + midxAbs β ≠ 1 := by
    intro h1
    have hjets := (jetsAtZero H.toApproxBoundarySystem).1.2.2
    have h_r1_eq : H.toApproxBoundarySystem.r1 = H.r1 := rfl
    rw [h_r1_eq] at hjets
    have hc0 : jetCoeff H.r1 α β = 0 := by
      rcases Nat.eq_zero_or_pos (midxAbs α) with hα_zero | hα_pos
      · have hα_fn : α = 0 := midx_eq_zero_of_midxAbs_eq_zero hα_zero
        have hβ1 : midxAbs β = 1 := by omega
        obtain ⟨j, rfl⟩ := eq_unitMidx_of_midxAbs_eq_one hβ1
        have hj1 : 1 ≤ j.val := by
          by_contra hj0
          have hj_eq : j = ⟨0, S.n_pos⟩ := Fin.ext (by change j.val = 0; omega)
          rw [hj_eq, unitMidx_self] at hβ0
          omega
        rw [hα_fn, jetCoeff, wirt_unitMidx_right]
        have hr1_sm : SmoothNear (cplx H.r1) 0 :=
          SmoothNear.of_contDiffOn H.smooth_r1.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
        have hconj := conj_wirt (unitMidx j) 0 hr1_sm
        rw [wirt_unitMidx_left, hjets j hj1, map_zero] at hconj
        have hreal : (fun y : Cn n => conj (cplx H.r1 y)) = cplx H.r1 := by
          funext y; simp [cplx]
        rw [hreal, wirt_unitMidx_right] at hconj
        exact hconj.symm
      · have hα1 : midxAbs α = 1 := by omega
        have hβ0' : midxAbs β = 0 := by omega
        obtain ⟨j, rfl⟩ := eq_unitMidx_of_midxAbs_eq_one hα1
        have hβ_fn : β = 0 := midx_eq_zero_of_midxAbs_eq_zero hβ0'
        have hj1 : 1 ≤ j.val := by
          by_contra hj0
          have hj_eq : j = ⟨0, S.n_pos⟩ := Fin.ext (by change j.val = 0; omega)
          rw [hj_eq, unitMidx_self] at hα0
          omega
        rw [hβ_fn, jetCoeff, wirt_unitMidx_left]
        exact hjets j hj1
    exact hp.2.2.2 hc0
  have hge2 : 2 ≤ midxAbs α + midxAbs β := by omega
  rw [htilde2, hpw]
  exact_mod_cast hge2

/-- Steps 10–15 of `c87:lem:5.1`: lower endpoint `λ̃_v = λ_v ≤ λ(α, β)` when `v ≥ 2` via
clause `(x)`, `immediateSuccessor`, `Lem52`, and `(T3)`. -/
private theorem lem51_lower_ge2 {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne)
    {ε : ℝ} (hε : ε ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)))
    (hD_eq : H.D ε = ENNReal.ofReal (H.DReal ε)) (hDReal_pos : 0 < H.DReal ε)
    (hDReal_le : H.DReal ε ≤ H.Cct * Real.rpow ε (1 / ((S.T₀ + v : ℕ) : ℝ)))
    (hv2 : 2 ≤ v) {α β : Fin n → ℕ} (hp : (α, β) ∈ H.Pset)
    (hAtt : ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = H.D ε) :
    H.tildeLamV ≤ pairWeight H.Λ α β := by
  set m : ℕ := S.T₀ + v
  have hT_pos : (0 : ℝ) < (S.T : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.one_le_T
  have hε_pos : 0 < ε := lt_of_lt_of_le (S.delta_pos _) hε.1
  have hε_le_δ₀ : ε ≤ S.δ₀ := hε.2.trans (S.delta_le_δ₀ _)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt hε_le_δ₀ S.δ₀_lt_one
  have hv_len : H.Λ.length ≤ n - S.q := by rw [H.cl_i_len]; exact H.v_le_n_sub_q
  have hlen_ge2 : 2 ≤ H.Λ.length := by rw [H.cl_i_len]; exact hv2
  let lamV : ℝ := H.Λ.getLast H.toApproxBoundarySystem.Λ_ne_nil
  have hlamV_ge2 : 2 ≤ lamV := by
    have hk_lt : H.Λ.length - 1 < H.Λ.length := by omega
    have hget : lamV = H.Λ[H.Λ.length - 1]'hk_lt := _root_.List.getLast_eq_getElem _
    rw [hget]
    exact (H.cl_i_mem.2.2.2.1 (H.Λ.length - 1) hk_lt (by omega)).1
  have htilde_eq : H.tildeLamV = lamV := by
    unfold Sec5Standing.tildeLamV tildeLam
    rw [list_getLastD_eq_getLast H.Λ 1 H.toApproxBoundarySystem.Λ_ne_nil]
    exact max_eq_right hlamV_ge2
  by_contra hlt
  push Not at hlt
  rw [htilde_eq] at hlt
  let lamBar : ℝ := pairWeight H.Λ α β
  let b : ℕ := H.b (α + β)
  let d : ℝ := 1 / lamBar - 1 / lamV
  have hlamBar_pos : 0 < lamBar := @pairWeight_pos_of_mem_PsetT n S.T H.Λ H.r1 (α, β) hp
  have hd_pos : 0 < d := sub_pos.mpr (one_div_lt_one_div_of_lt hlamBar_pos hlt)
  have hb_ge1 : 1 ≤ b := by
    dsimp only [b]
    rw [H.b_eq_tailAbs_len]
    exact hp.2.2.1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_le_T : b ≤ S.T := by
    dsimp only [b]
    rw [H.b_eq_tailAbs_len]
    have h1 := tailAbs_le_midxAbs H.Λ.length (α + β)
    have h2 : midxAbs (α + β) = midxAbs α + midxAbs β := by
      simp [midxAbs, Finset.sum_add_distrib]
    exact h1.trans (h2 ▸ hp.1)
  -- Step 10: w_{Λ_v}(α + β) = a + b / λ_v = 1 - b d < 1.
  have step10 : listWt H.Λ (α + β) = 1 - (b : ℝ) * d ∧ listWt H.Λ (α + β) < 1 := by
    have h1 : listWt H.Λ (α + β) = H.a (α + β) + (b : ℝ) / lamV := by
      rw [listWt_eq_headWt_add_tailAbs H.toApproxBoundarySystem.Λ_ne_nil (α + β),
        ← H.b_eq_tailAbs_len]
      rfl
    have hlam_eq : lamBar = (b : ℝ) / (1 - H.a (α + β)) := by
      dsimp only [lamBar, pairWeight, b, Sec5Standing.a]
      rw [← H.b_eq_tailAbs_len]
    have ha_eq : H.a (α + β) = 1 - (b : ℝ) / lamBar := by
      have hmul : (b : ℝ) / lamBar = 1 - H.a (α + β) := by
        rw [hlam_eq, div_div_cancel₀ hb_pos.ne']
      linarith
    have heq : listWt H.Λ (α + β) = 1 - (b : ℝ) * d := by
      rw [h1, ha_eq]
      dsimp only [d]
      ring
    have hlt1 : listWt H.Λ (α + β) < 1 := by
      rw [heq]
      linarith [mul_pos hb_pos hd_pos]
    exact ⟨heq, hlt1⟩
  -- Step 11: Clause (x) and `immediateSuccessor` give ‖c_{αβ}‖ ≤ C_x ε^{ϖ b d / 2}.
  have step11 :
      ‖H.c α β‖ ≤
        B.C_x * Real.rpow ε ((deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2) := by
    have hclx := H.cl_x α β step10.2
    have hexp_eq : (1 - listWt H.Λ (α + β)) / 2 = (b : ℝ) * d / 2 := by
      rw [step10.1]; ring
    have hsucc := (immediateSuccessor S.two_le_T H.cl_i_mem hv_len).2.2.2 S.δ₀
    change ‖H.c α β‖ ≤ B.C_x * Real.rpow (S.delta H.Λ) ((1 - listWt H.Λ (α + β)) / 2) at hclx
    rw [hexp_eq] at hclx
    have hpow_eq : Real.rpow (S.delta H.Λ) ((b : ℝ) * d / 2) =
        Real.rpow (S.delta (H.Λ ++ [H.tildeLamV]))
          ((deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2) := by
      have hδ_eq : S.delta H.Λ = S.delta (H.Λ ++ [H.tildeLamV]) ^ deltaExpBase S.T n := hsucc
      have hδ_succ_nn : 0 ≤ S.delta (H.Λ ++ [H.tildeLamV]) := (S.delta_pos _).le
      change (S.delta H.Λ) ^ ((b : ℝ) * d / 2) =
        (S.delta (H.Λ ++ [H.tildeLamV])) ^ ((deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2)
      rw [hδ_eq, ← Real.rpow_natCast (S.delta (H.Λ ++ [H.tildeLamV])) (deltaExpBase S.T n),
        ← Real.rpow_mul hδ_succ_nn, mul_div_assoc', mul_assoc]
    have hrpow_le :
        Real.rpow (S.delta (H.Λ ++ [H.tildeLamV])) ((deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2) ≤
          Real.rpow ε ((deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2) :=
      Real.rpow_le_rpow (S.delta_pos _).le hε.1 (by positivity)
    exact hclx.trans (by rw [hpow_eq]; exact mul_le_mul_of_nonneg_left hrpow_le B.C_x_pos.le)
  -- Step 12: Attainment and Step 7 give C_ct^{-b} ε^{b / λ̄} ≤ ‖c_{αβ}‖.
  have step12 :
      (H.Cct ^ b)⁻¹ * Real.rpow ε ((b : ℝ) / lamBar) ≤ ‖H.c α β‖ := by
    have hθ_pos : 0 < thetaPair H.Λ H.r1 ε α β :=
      @thetaPair_pos_of_mem_PsetT n S.T H.Λ H.r1 ε (α, β) hp hε_pos
    have hθ_eq : thetaPair H.Λ H.r1 ε α β = H.DReal ε :=
      (ENNReal.ofReal_eq_ofReal_iff hθ_pos.le hDReal_pos.le).mp (hAtt.trans hD_eq)
    have hrpow_m_le1 : Real.rpow ε (1 / (m : ℝ)) ≤ 1 :=
      Real.rpow_le_one hε_pos.le hε_lt_one.le (by positivity)
    have hθ_le_Cct : thetaPair H.Λ H.r1 ε α β ≤ H.Cct := by
      calc thetaPair H.Λ H.r1 ε α β = H.DReal ε := hθ_eq
        _ ≤ H.Cct * Real.rpow ε (1 / (m : ℝ)) := hDReal_le
        _ ≤ H.Cct * 1 := mul_le_mul_of_nonneg_left hrpow_m_le1 H.Cct_pos.le
        _ = H.Cct := mul_one _
    have hc_pos : 0 < ‖H.c α β‖ := norm_pos_iff.mpr hp.2.2.2
    have hcb_pos : 0 < ‖H.c α β‖ ^ (1 / (b : ℝ)) := Real.rpow_pos_of_pos hc_pos _
    have hθ_rw : thetaPair H.Λ H.r1 ε α β =
        ε ^ (1 / lamBar) / ‖H.c α β‖ ^ (1 / (b : ℝ)) := by
      rw [thetaPair_eq_pairWeight]
      change ε ^ (1 / lamBar) * ‖H.c α β‖ ^ (-(1 / (tailAbs H.Λ.length (α + β) : ℝ))) = _
      rw [← H.b_eq_tailAbs_len]
      change ε ^ (1 / lamBar) * ‖H.c α β‖ ^ (-(1 / (b : ℝ))) = _
      rw [Real.rpow_neg hc_pos.le, ← div_eq_mul_inv]
    have hdiv_le : ε ^ (1 / lamBar) / H.Cct ≤ ‖H.c α β‖ ^ (1 / (b : ℝ)) := by
      rw [hθ_rw, div_le_iff₀ hcb_pos] at hθ_le_Cct
      rw [div_le_iff₀ H.Cct_pos, mul_comm]
      exact hθ_le_Cct
    have hpow_b : (ε ^ (1 / lamBar) / H.Cct) ^ b ≤ (‖H.c α β‖ ^ (1 / (b : ℝ))) ^ b :=
      pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hε_pos.le _) H.Cct_pos.le) hdiv_le b
    have hlhs_eq : (ε ^ (1 / lamBar) / H.Cct) ^ b =
        (H.Cct ^ b)⁻¹ * Real.rpow ε ((b : ℝ) / lamBar) := by
      change (ε ^ (1 / lamBar) / H.Cct) ^ b = (H.Cct ^ b)⁻¹ * ε ^ ((b : ℝ) / lamBar)
      rw [div_pow, ← Real.rpow_natCast (ε ^ (1 / lamBar)) b, ← Real.rpow_mul hε_pos.le]
      have hexp : (1 / lamBar) * (b : ℝ) = (b : ℝ) / lamBar := by ring
      rw [hexp, div_eq_mul_inv, mul_comm]
    have hrhs_eq : (‖H.c α β‖ ^ (1 / (b : ℝ))) ^ b = ‖H.c α β‖ := by
      rw [← Real.rpow_natCast (‖H.c α β‖ ^ (1 / (b : ℝ))) b,
        ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hb_pos.ne', Real.rpow_one]
    rwa [hlhs_eq, hrhs_eq] at hpow_b
  -- Step 13: `Lem52` gives d ≥ T^{-v}.
  have step13 : ((S.T : ℝ) ^ v)⁻¹ ≤ d := by
    have heset := (EsetMembers S.one_le_T H.cl_i_mem hv_len).1 (α + β) hp.2.1 hp.2.2.1
    have hrep₁ : IsEsetRep H.Λ lamBar
        (fun i => if h : i < n then (α + β) ⟨i, h⟩ else 0) b := by
      change IsEsetRep H.Λ
        ((tailAbs H.Λ.length (α + β) : ℝ) / (1 - headWt H.Λ (α + β)))
        (fun i => if h : i < n then (α + β) ⟨i, h⟩ else 0) (H.b (α + β))
      rw [H.b_eq_tailAbs_len]
      exact heset.2.2
    obtain ⟨_, a₂, hrep₂⟩ := (EsetMembers S.one_le_T H.cl_i_mem hv_len).2.1.1 hlen_ge2
    have hsep := (Lem52 H.cl_i_mem (ne_of_lt hlt) hrep₁ hrep₂).1
    have h_abs_eq : |1 / lamBar - 1 / lamV| = d := abs_of_pos hd_pos
    rw [h_abs_eq, H.cl_i_len, Nat.cast_one, mul_one] at hsep
    have hb_le_R : (b : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast hb_le_T
    have hv_sub : (v - 1) + 1 = v := by omega
    calc ((S.T : ℝ) ^ v)⁻¹
        = ((S.T : ℝ) ^ (v - 1))⁻¹ / (S.T : ℝ) := by
            conv_lhs => rw [← hv_sub]
            rw [pow_succ, mul_inv, div_eq_mul_inv]
      _ ≤ ((S.T : ℝ) ^ (v - 1))⁻¹ / (b : ℝ) :=
            div_le_div_of_nonneg_left (inv_nonneg.mpr (pow_nonneg hT_pos.le _)) hb_pos hb_le_R
      _ ≤ d := hsep
  -- Step 14: Steps 11–13 yield C_ct^{-b} C_x^{-1} ≤ ε^e ≤ δ₀.
  have step14 : (H.Cct ^ b)⁻¹ / B.C_x ≤ S.δ₀ := by
    let eExp : ℝ := (deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2 - (b : ℝ) / lamBar
    have he_ge1 : 1 ≤ eExp := by
      have hT_ge3 : (3 : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.three_le_T
      have hv_lt_n : v < n := H.v_lt_n
      have hpow_split : (S.T : ℝ) ^ (2 * n) = (S.T : ℝ) ^ v * (S.T : ℝ) ^ (2 * n - v) := by
        rw [← pow_add]
        congr 1
        omega
      have hn_le_sub : n ≤ 2 * n - v := by omega
      have hT_ge1 : (1 : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.one_le_T
      have hpow_n : (9 : ℝ) ≤ (S.T : ℝ) ^ n := by
        calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
          _ ≤ (S.T : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hT_ge3 2
          _ ≤ (S.T : ℝ) ^ n := pow_le_pow_right₀ hT_ge1 S.two_le_n
      have hpow_sub : (9 : ℝ) ≤ (S.T : ℝ) ^ (2 * n - v) :=
        hpow_n.trans (pow_le_pow_right₀ hT_ge1 hn_le_sub)
      have hϖ_d_ge2 : 2 ≤ (deltaExpBase S.T n : ℝ) * d / 2 := by
        have hTv_pos : 0 < (S.T : ℝ) ^ v := pow_pos hT_pos v
        calc (2 : ℝ) ≤ 9 / 2 := by norm_num
          _ ≤ (S.T : ℝ) ^ (2 * n - v) / 2 :=
              div_le_div_of_nonneg_right hpow_sub (by norm_num)
          _ = ((S.T : ℝ) ^ (2 * n)) * ((S.T : ℝ) ^ v)⁻¹ / 2 := by
              rw [hpow_split, mul_comm ((S.T : ℝ) ^ v), mul_assoc,
                mul_inv_cancel₀ hTv_pos.ne', mul_one]
          _ ≤ ((deltaExpBase S.T n : ℝ) * d) / 2 := by
              have hcast : (deltaExpBase S.T n : ℝ) = (S.T : ℝ) ^ (2 * n) := by
                unfold deltaExpBase; push_cast; rfl
              rw [hcast]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left step13 (pow_nonneg hT_pos.le _)) (by norm_num)
          _ = (deltaExpBase S.T n : ℝ) * d / 2 := by ring
      have hinv_lamBar_le1 : 1 / lamBar ≤ 1 := by
        have ha_nn : 0 ≤ H.a (α + β) := by
          unfold Sec5Standing.a headWt
          refine Finset.sum_nonneg fun i _ => ?_
          by_cases hi : i.val < H.Λ.length
          · simp only [hi, ↓reduceDIte]
            exact div_nonneg (Nat.cast_nonneg _)
              (entry_pos_of_mem_GammaPrime H.cl_i_mem i.val hi).le
          · simp [hi]
        have h1a_le1 : 1 - H.a (α + β) ≤ 1 := by linarith
        have hinv_eq : 1 / lamBar = (1 - H.a (α + β)) / (b : ℝ) := by
          dsimp only [lamBar, pairWeight, b, Sec5Standing.a]
          rw [← H.b_eq_tailAbs_len, one_div_div]
        rw [hinv_eq]
        exact (div_le_one hb_pos).mpr (h1a_le1.trans (by exact_mod_cast hb_ge1))
      have he_eq : eExp = (b : ℝ) * ((deltaExpBase S.T n : ℝ) * d / 2 - 1 / lamBar) := by
        dsimp only [eExp]; ring
      rw [he_eq]
      have hdiff_ge1 : 1 ≤ (deltaExpBase S.T n : ℝ) * d / 2 - 1 / lamBar := by linarith
      have hb_ge1_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge1
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (b : ℝ) * ((deltaExpBase S.T n : ℝ) * d / 2 - 1 / lamBar) :=
            mul_le_mul hb_ge1_R hdiff_ge1 (by norm_num) hb_pos.le
    have hrpow_e_le : Real.rpow ε eExp ≤ S.δ₀ := by
      change ε ^ eExp ≤ S.δ₀
      calc ε ^ eExp ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_one.le he_ge1
        _ = ε := Real.rpow_one ε
        _ ≤ S.δ₀ := hε_le_δ₀
    have hcomb : (H.Cct ^ b)⁻¹ * Real.rpow ε ((b : ℝ) / lamBar) ≤
        B.C_x * Real.rpow ε ((deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2) :=
      step12.trans step11
    have hrpow_b_pos : 0 < Real.rpow ε ((b : ℝ) / lamBar) := Real.rpow_pos_of_pos hε_pos _
    have hdiv_rpow : (H.Cct ^ b)⁻¹ / B.C_x ≤ Real.rpow ε eExp := by
      have h1 : (H.Cct ^ b)⁻¹ / B.C_x ≤
          Real.rpow ε ((deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2) /
            Real.rpow ε ((b : ℝ) / lamBar) := by
        rw [div_le_div_iff₀ B.C_x_pos hrpow_b_pos, mul_comm _ B.C_x]
        exact hcomb
      have hsub : Real.rpow ε ((deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2) /
          Real.rpow ε ((b : ℝ) / lamBar) = Real.rpow ε eExp := by
        change ε ^ ((deltaExpBase S.T n : ℝ) * (b : ℝ) * d / 2) / ε ^ ((b : ℝ) / lamBar) =
          ε ^ eExp
        exact (Real.rpow_sub hε_pos _ _).symm
      rwa [hsub] at h1
    exact hdiv_rpow.trans hrpow_e_le
  -- Step 15: Since b ≤ T and C_ct ≥ 1, C_ct^{-T} C_x^{-1} ≤ δ₀, contradicting (T3).
  have hCct_ge1 : 1 ≤ H.Cct := by linarith [H.two_le_Cct]
  have hpow_le : H.Cct ^ b ≤ H.Cct ^ S.T := pow_le_pow_right₀ hCct_ge1 hb_le_T
  have hinv_le : (H.Cct ^ S.T)⁻¹ ≤ (H.Cct ^ b)⁻¹ :=
    inv_anti₀ (pow_pos H.Cct_pos b) hpow_le
  have hle_δ₀ : (H.Cct ^ S.T)⁻¹ / B.C_x ≤ S.δ₀ :=
    (div_le_div_of_nonneg_right hinv_le B.C_x_pos.le).trans step14
  have hT3 : S.δ₀ < (H.Cct ^ S.T)⁻¹ / B.C_x :=
    deltaFiveOne_T3 S.one_le_T B.C_x_pos hδ₀
  exact absurd hle_δ₀ (not_le_of_gt hT3)

/-- [c87:lem:5.1] Existence of a pure-tail active jet, positivity and upper/lower bounds on `D^{(T)}(ε)`, and localization of attaining weights in `[λ̃_v, T₀ + v]` under `δ₀ ≤ δ_{5.1}` (Catlin 1987, Lemma 5.1, pp. 160–162, repaired). -/
theorem Lem51 {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne)
    {ε : ℝ} (hε : ε ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ))) :
    (∃ α₀ β₀ : Fin n → ℕ,
      (α₀, β₀) ∈ H.Pset ∧
      (∀ j : Fin n, j.val < n - S.q → α₀ j = 0 ∧ β₀ j = 0) ∧
      1 ≤ midxAbs (α₀ + β₀) ∧
      midxAbs (α₀ + β₀) ≤ S.T₀ + v ∧
      thetaPair H.Λ H.r1 ε α₀ β₀ ≤ H.Cct * Real.rpow ε (1 / ((S.T₀ + v : ℕ) : ℝ))) ∧
    (let θSet : Set ℝ :=
       (fun q : (Fin n → ℕ) × (Fin n → ℕ) => thetaPair H.Λ H.r1 ε q.1 q.2) '' H.Pset
     θSet.Finite ∧
     θSet.Nonempty ∧
     IsLeast θSet (H.DReal ε) ∧
     H.D ε = ENNReal.ofReal (H.DReal ε) ∧
     0 < H.DReal ε ∧
     H.DReal ε ≤ H.Cct * Real.rpow ε (1 / ((S.T₀ + v : ℕ) : ℝ)) ∧
     H.Cct * Real.rpow ε (1 / ((S.T₀ + v : ℕ) : ℝ)) ≤ Real.rpow ε (1 / (S.T : ℝ)) ∧
     Real.rpow ε (1 / (S.T : ℝ)) ≤ 1) ∧
    ((∀ (α β : Fin n → ℕ), (α, β) ∈ H.Pset →
        ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = H.D ε →
        H.tildeLamV ≤ pairWeight H.Λ α β ∧ pairWeight H.Λ α β ≤ ((S.T₀ + v : ℕ) : ℝ)) ∧
      H.mT * Real.rpow ε (1 / H.tildeLamV) ≤ H.DReal ε) ∧
    (H.tildeLamV ≤ ((S.T₀ + v : ℕ) : ℝ) ∧ S.T₀ + v < S.T) := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (S.delta_pos _) hε.1
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (hε.2.trans (S.delta_le_δ₀ _)) S.δ₀_lt_one
  obtain ⟨α₀, β₀, hmem, htail, hge1, hlem, htheta⟩ := lem51_contact_jet H hδ₀ hε
  have hpart2 := lem51_envelope_bounds H hδ₀ hε hmem htheta
  have hD_eq := hpart2.2.2.2.1
  have hDReal_pos := hpart2.2.2.2.2.1
  have hDReal_le := hpart2.2.2.2.2.2.1
  have hpart3_weights :
      ∀ (α β : Fin n → ℕ), (α, β) ∈ H.Pset →
        ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = H.D ε →
        H.tildeLamV ≤ pairWeight H.Λ α β ∧ pairWeight H.Λ α β ≤ ((S.T₀ + v : ℕ) : ℝ) := by
    intro α β hp hAtt
    refine ⟨?_, lem51_upper_endpoint H hδ₀ hε hD_eq hDReal_pos hDReal_le hp hAtt⟩
    rcases Nat.lt_trichotomy v 1 with hv0 | hv1 | hv2
    · have := H.one_le_v; omega
    · exact lem51_lower_v1 H hv1 hp
    · exact lem51_lower_ge2 H hδ₀ hε hD_eq hDReal_pos hDReal_le hv2 hp hAtt
  -- Step 16: Lower bound D^{(T)}(ε) ≥ m_T ε^{1 / λ̃_v}.
  have step16 : H.mT * Real.rpow ε (1 / H.tildeLamV) ≤ H.DReal ε := by
    obtain ⟨⟨α, β⟩, hp, hval_eq⟩ := hpart2.2.2.1.1
    dsimp only at hval_eq
    have hAtt : ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = H.D ε := by
      rw [hval_eq, ← hD_eq]
    have hlam_ge := (hpart3_weights α β hp hAtt).1
    have htilde_pos : 0 < H.tildeLamV := lt_of_lt_of_le (by norm_num) (two_le_tildeLam H.Λ)
    have hinv_le : 1 / pairWeight H.Λ α β ≤ 1 / H.tildeLamV :=
      one_div_le_one_div_of_le htilde_pos hlam_ge
    have hrpow_le : Real.rpow ε (1 / H.tildeLamV) ≤ Real.rpow ε (1 / pairWeight H.Λ α β) :=
      Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_one.le hinv_le
    have h_env := ((envelopeTBasic H).2.2.1.1 α β hp ε ⟨hε_pos, hε_lt_one.le⟩).2
    calc H.mT * Real.rpow ε (1 / H.tildeLamV)
        ≤ H.mT * Real.rpow ε (1 / pairWeight H.Λ α β) :=
          mul_le_mul_of_nonneg_left hrpow_le H.mT_pos.le
      _ ≤ thetaPair H.Λ H.r1 ε α β := h_env
      _ = H.DReal ε := hval_eq
  -- Step 17: Weight localization λ̃_v ≤ T₀ + v < T.
  have step17 : H.tildeLamV ≤ ((S.T₀ + v : ℕ) : ℝ) ∧ S.T₀ + v < S.T := by
    obtain ⟨⟨α, β⟩, hp, hval_eq⟩ := hpart2.2.2.1.1
    dsimp only at hval_eq
    have hAtt : ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = H.D ε := by
      rw [hval_eq, ← hD_eq]
    have hbounds := hpart3_weights α β hp hAtt
    exact ⟨hbounds.1.trans hbounds.2, H.T0_add_v_lt_T⟩
  exact ⟨⟨α₀, β₀, hmem, htail, hge1, hlem, htheta⟩, hpart2, ⟨hpart3_weights, step16⟩, step17⟩

end Catlin.C87
