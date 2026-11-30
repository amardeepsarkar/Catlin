import Catlin.C87.W6a.Dq
import Catlin.C87.W6b.NormalizedFamily
import Catlin.C87.W6a.AdmissibleExist
import Catlin.C87.W6a.Invariance
import Catlin.C87.W6a.GoodSetGeneric
import Catlin.C87.W6a.Prop31
import Catlin.C87.W6a.GenericValue
import Catlin.C87.W6a.ChartMin
import Catlin.C87.W6a.SheetContact
import Catlin.Cited.W9Hadamard
import Catlin.Standard.Holomorphic.RiemannExtension

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

section Prop32Helpers

open scoped ContDiff Topology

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

private lemma norm_joinTU_le {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    ‖W6.joinTU (n := n) (q := q) t s u‖ ≤ ‖t‖ + ‖s‖ + ‖u‖ := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  have hsq : ‖W6.joinTU (n := n) (q := q) t s u‖ ^ 2 ≤ (‖t‖ + ‖s‖ + ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : ∀ k : Fin n,
        ‖W6.joinTU (n := n) (q := q) t s u k‖ ^ 2 =
          (if hk1 : k.val < q - 1 then ‖t ⟨k.val, hk1⟩‖ ^ 2 else 0) +
          (if k.val = q - 1 then ‖s‖ ^ 2 else 0) +
          (if hk3 : q ≤ k.val then ‖u ⟨k.val - q, by omega⟩‖ ^ 2 else 0) := by
      intro k
      by_cases hk1 : k.val < q - 1
      · have hk2 : k.val ≠ q - 1 := by omega
        have hk3 : ¬ q ≤ k.val := by omega
        simp [W6.joinTU, hcond, hk1, hk2, hk3]
      · by_cases hk2 : k.val = q - 1
        · have hk3 : ¬ q ≤ k.val := by omega
          rw [W6.joinTU, dite_eq_left hcond, Cn.mk_apply, dite_eq_right hk1, dite_eq_left hk2,
            dite_eq_right hk1]
          rw [dite_eq_right hk3]
          simp [hk2]
        · have hk3 : q ≤ k.val := by omega
          rw [W6.joinTU, dite_eq_left hcond, Cn.mk_apply, dite_eq_right hk1, dite_eq_right hk2,
            dite_eq_right hk1]
          rw [dite_eq_left hk3]
          simp [hk2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin n, if hk1 : k.val < q - 1 then ‖t ⟨k.val, hk1⟩‖ ^ 2 else 0) =
        ‖t‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let f : Fin (q - 1) → Fin n := fun i => ⟨i.val, by omega⟩
      have hf_inj : Function.Injective f := fun i j hij =>
        Fin.ext (by simpa [f] using congrArg Fin.val hij)
      calc (∑ k : Fin n, if hk1 : k.val < q - 1 then ‖t ⟨k.val, hk1⟩‖ ^ 2 else 0)
          = ∑ k ∈ Finset.univ.image f,
              if hk1 : k.val < q - 1 then ‖t ⟨k.val, hk1⟩‖ ^ 2 else 0 := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro k _ hk_not
            by_cases hk1 : k.val < q - 1
            · exfalso
              exact hk_not (Finset.mem_image.mpr ⟨⟨k.val, hk1⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            · simp [hk1]
        _ = ∑ i : Fin (q - 1),
              if hk1 : (f i).val < q - 1 then ‖t ⟨(f i).val, hk1⟩‖ ^ 2 else 0 :=
            Finset.sum_image (fun i _ j _ hij => hf_inj hij)
        _ = ∑ i : Fin (q - 1), ‖t i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi : (f i).val < q - 1 := i.isLt
            simp [hi]
            rfl
    have h2 : (∑ k : Fin n, if k.val = q - 1 then ‖s‖ ^ 2 else 0) = ‖s‖ ^ 2 := by
      have hq_mem : (⟨q - 1, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨q - 1, by omega⟩]
      · simp
      · intro k _ hk_ne
        have hne : k.val ≠ q - 1 := fun hv => hk_ne (Fin.ext hv)
        simp [hne]
      · intro hmem
        exact False.elim (hmem hq_mem)
    have h3 : (∑ k : Fin n, if hk3 : q ≤ k.val then ‖u ⟨k.val - q, by omega⟩‖ ^ 2 else 0) =
        ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let f : Fin (n - q) → Fin n := fun j => ⟨q + j.val, by omega⟩
      have hf_inj : Function.Injective f := fun i j hij =>
        Fin.ext (by have := congrArg Fin.val hij; dsimp [f] at this; omega)
      calc (∑ k : Fin n, if hk3 : q ≤ k.val then ‖u ⟨k.val - q, by omega⟩‖ ^ 2 else 0)
          = ∑ k ∈ Finset.univ.image f,
              if hk3 : q ≤ k.val then ‖u ⟨k.val - q, by omega⟩‖ ^ 2 else 0 := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro k _ hk_not
            by_cases hk3 : q ≤ k.val
            · exfalso
              refine hk_not (Finset.mem_image.mpr ⟨⟨k.val - q, by omega⟩, Finset.mem_univ _, ?_⟩)
              ext
              dsimp [f]
              omega
            · simp [hk3]
        _ = ∑ j : Fin (n - q),
              if hk3 : q ≤ (f j).val then ‖u ⟨(f j).val - q, by omega⟩‖ ^ 2 else 0 :=
            Finset.sum_image (fun i _ j _ hij => hf_inj hij)
        _ = ∑ j : Fin (n - q), ‖u j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : q ≤ (f j).val := by dsimp [f]; omega
            have hfin : (⟨(f j).val - q, by omega⟩ : Fin (n - q)) = j :=
              Fin.ext (by dsimp [f]; omega)
            rw [dite_eq_left hj, hfin]
    rw [h1, h2, h3]
    nlinarith [norm_nonneg t, norm_nonneg s, norm_nonneg u]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private noncomputable def splitPrimeCLM (q : ℕ) (hq1 : 1 ≤ q) :
    Cn q →L[ℂ] Cn (q - 1) :=
  { toLinearMap :=
      { toFun := fun x => Cn.mk fun i : Fin (q - 1) => x ⟨i.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    cont := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (q - 1) => ℂ)).comp (continuous_pi fun i => ?_)
      exact (EuclideanSpace.proj (𝕜 := ℂ) (⟨i.val, by omega⟩ : Fin q)).continuous }

private lemma norm_splitPrime_le {q : ℕ} (hq1 : 1 ≤ q) (x : Cn q) :
    ‖splitPrimeCLM q hq1 x‖ ≤ ‖x‖ := by
  have hsq : ‖splitPrimeCLM q hq1 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let f : Fin (q - 1) → Fin q := fun i => ⟨i.val, by omega⟩
    have hf_inj : Function.Injective f := fun i j hij =>
      Fin.ext (by simpa [f] using congrArg Fin.val hij)
    have hsum : (∑ i : Fin (q - 1), ‖splitPrimeCLM q hq1 x i‖ ^ 2) =
        ∑ k ∈ Finset.univ.image f, ‖x.ofLp k‖ ^ 2 := by
      rw [Finset.sum_image (fun i _ j _ hij => hf_inj hij)]
      rfl
    rw [hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma dz_eq_of_hasFDerivAt {q : ℕ} (ν : Fin q) {φ : Cn q → ℂ}
    {A : Cn q →L[ℂ] ℂ} {x : Cn q} (hA : HasFDerivAt φ A x) :
    dz ν φ x = A (Cn.e ν) := by
  have hR : fderiv ℝ φ x = A.restrictScalars ℝ := (hA.restrictScalars ℝ).fderiv
  have happly : ∀ w : Cn q, fderiv ℝ φ x w = A w := fun w => by rw [hR]; rfl
  simp only [dz, dzDir, happly, A.map_smul, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma prop32_step6
    {q n : ℕ} {t₀ : Cn (q - 1)} {H : ℂ × Cn (q - 1) → Cn (n - q)}
    {ϱ₃ ε₃ : ℝ} (hϱ₃ : 0 < ϱ₃) (hε₃ : 0 < ε₃)
    (hH_holo : DifferentiableOn ℂ H (W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃)) :
    ∃ (C_H c s₀ : ℝ),
      0 < C_H ∧ 0 < c ∧ c ≤ 1 / 2 ∧ 0 < s₀ ∧ s₀ ≤ 1 ∧
      2 * s₀ ≤ ϱ₃ / 2 ∧ c / (1 - c) ≤ ε₃ / 2 ∧
      ∀ (ζ : ℂ) (t : Cn (q - 1)),
        ‖ζ‖ ≤ ϱ₃ / 2 → ‖t - t₀‖ ≤ ε₃ / 2 →
          ‖H (ζ, t)‖ ≤ C_H ∧ ‖fderiv ℂ H (ζ, t)‖ ≤ C_H := by
  let K : Set (ℂ × Cn (q - 1)) :=
    Metric.closedBall (0 : ℂ) (ϱ₃ / 2) ×ˢ Metric.closedBall t₀ (ε₃ / 2)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) (ϱ₃ / 2)).prod (isCompact_closedBall t₀ (ε₃ / 2))
  have hK_ne : K.Nonempty :=
    ⟨(0, t₀), Metric.mem_closedBall_self (by positivity),
      Metric.mem_closedBall_self (by positivity)⟩
  have hU_open : IsOpen (W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃) :=
    (W6.isOpen_disc ϱ₃).prod Metric.isOpen_ball
  have hK_sub : K ⊆ W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃ := by
    rintro ⟨ζ, t⟩ ⟨hζ, ht⟩
    refine ⟨?_, ?_⟩
    · rw [W6.disc, Metric.mem_ball]
      rw [Metric.mem_closedBall] at hζ
      linarith
    · rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at ht
      linarith
  have hH_cont : ContinuousOn (fun p => ‖H p‖) K :=
    hH_holo.continuousOn.norm.mono hK_sub
  have hDH_cont : ContinuousOn (fun p => ‖fderiv ℂ H p‖) K :=
    (Catlin.Standard.Holomorphic.continuousOn_fderiv_complex_of_isOpen hU_open hH_holo).norm.mono
      hK_sub
  obtain ⟨p₁, _, hp₁⟩ := hK_compact.exists_isMaxOn hK_ne hH_cont
  obtain ⟨p₂, _, hp₂⟩ := hK_compact.exists_isMaxOn hK_ne hDH_cont
  let C_H : ℝ := max 1 (max ‖H p₁‖ ‖fderiv ℂ H p₂‖)
  let c : ℝ := min (1 / 2) (ε₃ / 4)
  let s₀ : ℝ := min 1 (ϱ₃ / 4)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le : c ≤ 1 / 2 := min_le_left _ _
  have hc_eps : c / (1 - c) ≤ ε₃ / 2 := by
    have h1mc : (1 / 2 : ℝ) ≤ 1 - c := by linarith
    have hc4 : c ≤ ε₃ / 4 := min_le_right _ _
    calc c / (1 - c) ≤ c / (1 / 2) :=
          div_le_div_of_nonneg_left hc_pos.le (by norm_num) h1mc
      _ = 2 * c := by ring
      _ ≤ 2 * (ε₃ / 4) := by linarith
      _ = ε₃ / 2 := by ring
  have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (by positivity)
  have hs₀_le : s₀ ≤ 1 := min_le_left _ _
  have h2s₀ : 2 * s₀ ≤ ϱ₃ / 2 := by
    have hs4 : s₀ ≤ ϱ₃ / 4 := min_le_right _ _
    linarith
  refine ⟨C_H, c, s₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hc_pos, hc_le, hs₀_pos, hs₀_le, h2s₀, hc_eps, ?_⟩
  intro ζ t hζ ht
  have hp_mem : (ζ, t) ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hζ,
    by simpa [Metric.mem_closedBall, dist_eq_norm] using ht⟩
  exact ⟨(hp₁ hp_mem).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hp₂ hp_mem).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma prop32_step9
    {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    (a₀ : ℂ) (t₀ : Cn (q - 1)) (rest : Cn q → Cn (n - q)) :
    let x' := splitPrimeCLM q hq_pos
    let xq : Cn q →L[ℂ] ℂ := EuclideanSpace.proj (⟨q - 1, by omega⟩ : Fin q)
    holJacMinor (fun y : Cn q =>
      W6.joinTU (n := n) (q := q) (x' y + (a₀ + xq y) • t₀) (a₀ + xq y) (rest y))
      0 (Fin.castLE hq_le) = 1 := by
  dsimp only
  rw [holJacMinor_eq_det]
  let x' := splitPrimeCLM q hq_pos
  let xq : Cn q →L[ℂ] ℂ := EuclideanSpace.proj (⟨q - 1, by omega⟩ : Fin q)
  let g0 : Cn q → Cn n := fun y =>
    W6.joinTU (n := n) (q := q) (x' y + (a₀ + xq y) • t₀) (a₀ + xq y) (rest y)
  let M : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.of fun μ ν => dz ν (fun y => g0 y (Fin.castLE hq_le μ)) 0
  have hM_entry : ∀ μ ν : Fin q,
      M μ ν = if hμ : μ.val < q - 1 then
          (if ν = ⟨μ.val, by omega⟩ then 1 else 0) +
            t₀ ⟨μ.val, hμ⟩ * (if ν = ⟨q - 1, by omega⟩ then 1 else 0)
        else if ν = ⟨q - 1, by omega⟩ then 1 else 0 := by
    intro μ ν
    dsimp [M]
    by_cases hμ : μ.val < q - 1
    · rw [dite_eq_left hμ]
      let A : Cn q →L[ℂ] ℂ :=
        EuclideanSpace.proj (𝕜 := ℂ) (⟨μ.val, by omega⟩ : Fin q) +
          t₀ ⟨μ.val, hμ⟩ • EuclideanSpace.proj (𝕜 := ℂ) (⟨q - 1, by omega⟩ : Fin q)
      have hfn : (fun y : Cn q => g0 y (Fin.castLE hq_le μ)) =
          fun y : Cn q => a₀ * t₀ ⟨μ.val, hμ⟩ + A y := by
        funext y
        have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq_pos, hq_le⟩
        change (W6.joinTU (n := n) (q := q) (x' y + (a₀ + xq y) • t₀) (a₀ + xq y) (rest y))
          ⟨μ.val, by omega⟩ = _
        simp only [W6.joinTU, dite_eq_left hcond, Cn.mk_apply, dite_eq_left hμ]
        change y ⟨μ.val, by omega⟩ + (a₀ + y ⟨q - 1, by omega⟩) * t₀ ⟨μ.val, hμ⟩ =
          a₀ * t₀ ⟨μ.val, hμ⟩ +
            (y ⟨μ.val, by omega⟩ + t₀ ⟨μ.val, hμ⟩ * y ⟨q - 1, by omega⟩)
        ring
      have hA : HasFDerivAt (fun y : Cn q => g0 y (Fin.castLE hq_le μ)) A 0 := by
        rw [hfn]
        have hA0 := (hasFDerivAt_const (a₀ * t₀ ⟨μ.val, hμ⟩) (0 : Cn q)).fun_add A.hasFDerivAt
        rwa [zero_add] at hA0
      rw [dz_eq_of_hasFDerivAt ν hA]
      simp only [A, add_apply, smul_apply, smul_eq_mul]
      change (Cn.e ν) ⟨μ.val, by omega⟩ + t₀ ⟨μ.val, hμ⟩ * (Cn.e ν) ⟨q - 1, by omega⟩ = _
      have hc1 : (if (⟨μ.val, by omega⟩ : Fin q) = ν then (1 : ℂ) else 0) =
          if ν = ⟨μ.val, by omega⟩ then 1 else 0 := by
        by_cases h : ν = ⟨μ.val, by omega⟩
        · subst h; simp
        · simp [h, Ne.symm h]
      have hc2 : (if (⟨q - 1, by omega⟩ : Fin q) = ν then (1 : ℂ) else 0) =
          if ν = ⟨q - 1, by omega⟩ then 1 else 0 := by
        by_cases h : ν = ⟨q - 1, by omega⟩
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Cn.e_apply, Cn.e_apply, hc1, hc2]
    · rw [dite_eq_right hμ]
      have hμ_eq : μ.val = q - 1 := by omega
      let A : Cn q →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (⟨q - 1, by omega⟩ : Fin q)
      have hfn : (fun y : Cn q => g0 y (Fin.castLE hq_le μ)) =
          fun y : Cn q => a₀ + A y := by
        funext y
        have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq_pos, hq_le⟩
        change (W6.joinTU (n := n) (q := q) (x' y + (a₀ + xq y) • t₀) (a₀ + xq y) (rest y))
          ⟨μ.val, by omega⟩ = _
        simp only [W6.joinTU, dite_eq_left hcond, Cn.mk_apply, dite_eq_right hμ,
          dite_eq_left hμ_eq]
        rfl
      have hA : HasFDerivAt (fun y : Cn q => g0 y (Fin.castLE hq_le μ)) A 0 := by
        rw [hfn]
        have hA0 := (hasFDerivAt_const a₀ (0 : Cn q)).fun_add A.hasFDerivAt
        rwa [zero_add] at hA0
      rw [dz_eq_of_hasFDerivAt ν hA]
      change (Cn.e ν) ⟨q - 1, by omega⟩ = _
      have hc2 : (if (⟨q - 1, by omega⟩ : Fin q) = ν then (1 : ℂ) else 0) =
          if ν = ⟨q - 1, by omega⟩ then 1 else 0 := by
        by_cases h : ν = ⟨q - 1, by omega⟩
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Cn.e_apply, hc2]
  have hUT : M.IsUpperTriangular := by
    intro μ ν hνμ
    rw [hM_entry]
    have hlt : ν.val < μ.val := hνμ
    by_cases hμ : μ.val < q - 1
    · have h1 : ν ≠ ⟨μ.val, by omega⟩ := fun h =>
        hlt.ne (by simpa using congrArg Fin.val h)
      have h2 : ν ≠ ⟨q - 1, by omega⟩ := fun h => by
        have hv : ν.val = q - 1 := by simpa using congrArg Fin.val h
        omega
      simp [hμ, h1, h2]
    · have h2 : ν ≠ ⟨q - 1, by omega⟩ := fun h => by
        have hv : ν.val = q - 1 := by simpa using congrArg Fin.val h
        omega
      simp [hμ, h2]
  have hdiag : ∀ μ : Fin q, M μ μ = 1 := by
    intro μ
    rw [hM_entry]
    have hμ_lt : μ.val < q := μ.isLt
    by_cases hμ : μ.val < q - 1
    · have h2 : μ ≠ ⟨q - 1, by omega⟩ := fun h => by
        have hmv : μ.val = q - 1 := by simpa using congrArg Fin.val h
        omega
      rw [dite_eq_left hμ]
      simp [h2]
    · rw [dite_eq_right hμ]
      simp [Fin.ext_iff]
      omega
  rw [Matrix.det_of_isUpperTriangular hUT]
  exact Finset.prod_eq_one fun μ _ => hdiag μ

private lemma prop32_step8_10_at
    {n q e : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n) (he : 1 ≤ e)
    {t₀ : Cn (q - 1)} {H : ℂ × Cn (q - 1) → Cn (n - q)}
    {ϱ₃ ε₃ C_H c s₀ s : ℝ} (hϱ₃ : 0 < ϱ₃) (hε₃ : 0 < ε₃) (hCH_pos : 0 < C_H) (hc_pos : 0 < c)
    (hH_holo : DifferentiableOn ℂ H (W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃))
    (hH_bd : ∀ (ζ : ℂ) (t : Cn (q - 1)),
      ‖ζ‖ ≤ ϱ₃ / 2 → ‖t - t₀‖ ≤ ε₃ / 2 →
        ‖H (ζ, t)‖ ≤ C_H ∧ ‖fderiv ℂ H (ζ, t)‖ ≤ C_H)
    (hs : s ∈ Set.Ioc (0 : ℝ) s₀)
    (x : Cn q) :
    let x' := splitPrimeCLM q hq_pos
    let xq : Cn q →L[ℂ] ℂ := EuclideanSpace.proj (⟨q - 1, by omega⟩ : Fin q)
    let σ₀ : ℝ := c * s ^ e
    let v : Cn q → ℂ := fun y => ((σ₀ / c : ℝ) : ℂ) + xq y
    let u : Cn q → Cn (q - 1) := fun y => x' y + v y • t₀
    let ζ_map : Cn q → ℂ := fun y =>
      ((((σ₀ / c) ^ (1 / (e : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((1 / (e : ℂ)) * Complex.log (1 + xq y / ((σ₀ / c : ℝ) : ℂ))))
    let t_map : Cn q → Cn (q - 1) := fun y => t₀ + (v y)⁻¹ • x' y
    let g0 : Cn q → Cn n := fun y =>
      W6.joinTU (n := n) (q := q) (u y) (v y) (v y • H (ζ_map y, t_map y))
    let C₀ : ℝ := 2 + ‖t₀‖ + C_H * (2 + ϱ₃ / 2 + ε₃ / 2)
    v x ≠ 0 →
    1 + xq x / ((σ₀ / c : ℝ) : ℂ) ∈ Complex.slitPlane →
    ‖t_map x - t₀‖ < ε₃ / 2 →
    ‖ζ_map x‖ ≤ ϱ₃ / 2 →
    ∃ L : Cn q →L[ℂ] Cn n, HasFDerivAt g0 L x ∧ ‖L‖ ≤ C₀ := by
  intro x' xq σ₀ v u ζ_map t_map g0 C₀ hv_ne' hz_slit' ht_lt hζ_half
  have ht_half : ‖t_map x - t₀‖ ≤ ε₃ / 2 := ht_lt.le
  obtain ⟨hH_val, hH_fderiv⟩ := hH_bd _ _ hζ_half ht_half
  have hσ₀_pos : 0 < σ₀ := mul_pos hc_pos (pow_pos hs.1 e)
  have hdiv_ne : ((σ₀ / c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos hσ₀_pos hc_pos).ne'
  have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_fderiv : HasFDerivAt v xq x := by
    simpa [v] using (hasFDerivAt_const (((σ₀ / c : ℝ) : ℂ)) x).fun_add xq.hasFDerivAt
  have hu_fderiv : HasFDerivAt u (x' + xq.smulRight t₀) x := by
    have hv_smul : HasFDerivAt (fun y => v y • t₀) (xq.smulRight t₀) x :=
      hv_fderiv.smul_const t₀
    exact x'.hasFDerivAt.fun_add hv_smul
  let φ : ℂ → ℂ := fun z =>
    ((((σ₀ / c) ^ (1 / (e : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((1 / (e : ℂ)) * Complex.log (1 + z / ((σ₀ / c : ℝ) : ℂ))))
  have hφ_deriv : HasDerivAt φ (ζ_map x / ((e : ℂ) * v x)) (xq x) := by
    have h1 : HasDerivAt (fun z : ℂ => 1 + z / ((σ₀ / c : ℝ) : ℂ))
        (((σ₀ / c : ℝ) : ℂ)⁻¹) (xq x) := by
      simpa using (hasDerivAt_const (xq x) (1 : ℂ)).fun_add
        ((hasDerivAt_id (xq x)).div_const ((σ₀ / c : ℝ) : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => Complex.log (1 + z / ((σ₀ / c : ℝ) : ℂ)))
        ((1 + xq x / ((σ₀ / c : ℝ) : ℂ))⁻¹ * ((σ₀ / c : ℝ) : ℂ)⁻¹) (xq x) := by
      change HasDerivAt (Complex.log ∘ fun z : ℂ => 1 + z / ((σ₀ / c : ℝ) : ℂ)) _ (xq x)
      exact (Complex.hasDerivAt_log hz_slit').comp (xq x) h1
    have h3 : HasDerivAt (fun z : ℂ => (1 / (e : ℂ)) * Complex.log (1 + z / ((σ₀ / c : ℝ) : ℂ)))
        ((1 / (e : ℂ)) * ((1 + xq x / ((σ₀ / c : ℝ) : ℂ))⁻¹ * ((σ₀ / c : ℝ) : ℂ)⁻¹))
        (xq x) := h2.const_mul (1 / (e : ℂ))
    have h4 : HasDerivAt φ
        ((((σ₀ / c) ^ (1 / (e : ℝ)) : ℝ) : ℂ) *
          (Complex.exp ((1 / (e : ℂ)) * Complex.log (1 + xq x / ((σ₀ / c : ℝ) : ℂ))) *
            ((1 / (e : ℂ)) *
              ((1 + xq x / ((σ₀ / c : ℝ) : ℂ))⁻¹ * ((σ₀ / c : ℝ) : ℂ)⁻¹))))
        (xq x) := (h3.cexp).const_mul _
    have halg : ((((σ₀ / c) ^ (1 / (e : ℝ)) : ℝ) : ℂ) *
          (Complex.exp ((1 / (e : ℂ)) * Complex.log (1 + xq x / ((σ₀ / c : ℝ) : ℂ))) *
            ((1 / (e : ℂ)) *
              ((1 + xq x / ((σ₀ / c : ℝ) : ℂ))⁻¹ * ((σ₀ / c : ℝ) : ℂ)⁻¹)))) =
        ζ_map x / ((e : ℂ) * v x) := by
      have h1z_ne : 1 + xq x / ((σ₀ / c : ℝ) : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hz_slit'
      have hv_eq : v x = ((σ₀ / c : ℝ) : ℂ) * (1 + xq x / ((σ₀ / c : ℝ) : ℂ)) := by
        dsimp [v]
        field_simp [hdiv_ne]
      rw [← mul_assoc]
      dsimp [ζ_map]
      rw [hv_eq]
      field_simp [he_ne, h1z_ne, hdiv_ne]
    rwa [halg] at h4
  let dζ : Cn q →L[ℂ] ℂ := (ζ_map x / ((e : ℂ) * v x)) • xq
  have hζ_fderiv : HasFDerivAt ζ_map dζ x := by
    have hcomp := (hφ_deriv.hasFDerivAt).comp x xq.hasFDerivAt
    have heq : (φ ∘ ⇑xq) = ζ_map := rfl
    have hd : ContinuousLinearMap.toSpanSingleton ℂ (ζ_map x / ((e : ℂ) * v x)) ∘SL xq =
        dζ := by
      ext dx
      simp [dζ, mul_comm]
    rwa [heq, hd] at hcomp
  have hinv : HasFDerivAt (fun y => (v y)⁻¹) ((-(v x ^ 2)⁻¹) • xq) x := by
    have hcomp := ((hasDerivAt_inv hv_ne').hasFDerivAt).comp x hv_fderiv
    have heq : ((fun y : ℂ => y⁻¹) ∘ v) = fun y => (v y)⁻¹ := rfl
    have hd : ContinuousLinearMap.toSpanSingleton ℂ (-(v x ^ 2)⁻¹) ∘SL xq =
        (-(v x ^ 2)⁻¹) • xq := by
      ext dx
      simp [mul_comm]
    rwa [heq, hd] at hcomp
  have hsm := hinv.fun_smul x'.hasFDerivAt
  have ht_fderiv : HasFDerivAt t_map
      ((v x)⁻¹ • x' + ((-(v x ^ 2)⁻¹) • xq).smulRight (x' x)) x := by
    simpa [t_map] using (hasFDerivAt_const t₀ x).fun_add hsm
  have hU_open : IsOpen (W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃) :=
    (W6.isOpen_disc ϱ₃).prod Metric.isOpen_ball
  have hp_mem : (ζ_map x, t_map x) ∈ W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃ := by
    refine ⟨?_, ?_⟩
    · rw [W6.disc, Metric.mem_ball, dist_zero_right]
      linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      linarith
  have hH_at : HasFDerivAt H (fderiv ℂ H (ζ_map x, t_map x)) (ζ_map x, t_map x) :=
    (hH_holo.differentiableAt (hU_open.mem_nhds hp_mem)).hasFDerivAt
  have hHp_at := hH_at.comp x (hζ_fderiv.prodMk ht_fderiv)
  have hw_at := hv_fderiv.fun_smul hHp_at
  have hL_at := (joinTUCLM n q).hasFDerivAt.comp x (hu_fderiv.prodMk (hv_fderiv.prodMk hw_at))
  have hL_at' : HasFDerivAt g0 _ x := hL_at
  refine ⟨_, hL_at', ?_⟩
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp only [C₀]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC₀_nn fun dx => ?_
  have hdx_xq : ‖xq dx‖ ≤ ‖dx‖ := PiLp.norm_apply_le dx _
  have hdx_x' : ‖x' dx‖ ≤ ‖dx‖ := norm_splitPrime_le hq_pos dx
  have hdu_bd : ‖x' dx + xq dx • t₀‖ ≤ (1 + ‖t₀‖) * ‖dx‖ := by
    calc ‖x' dx + xq dx • t₀‖ ≤ ‖x' dx‖ + ‖xq dx • t₀‖ := norm_add_le _ _
      _ = ‖x' dx‖ + ‖xq dx‖ * ‖t₀‖ := by rw [norm_smul]
      _ ≤ ‖dx‖ + ‖dx‖ * ‖t₀‖ := by nlinarith [norm_nonneg t₀]
      _ = (1 + ‖t₀‖) * ‖dx‖ := by ring
  have hv_dζ_eq : v x * dζ dx = (ζ_map x / (e : ℂ)) * xq dx := by
    have hdζ_app : dζ dx = (ζ_map x / ((e : ℂ) * v x)) * xq dx := rfl
    rw [hdζ_app, ← mul_assoc]
    field_simp [hv_ne', he_ne]
  have hv_dζ_bd : ‖v x * dζ dx‖ ≤ (ϱ₃ / 2) * ‖dx‖ := by
    rw [hv_dζ_eq, norm_mul, norm_div]
    have he_ge : (1 : ℝ) ≤ ‖(e : ℂ)‖ := by
      rw [Complex.norm_natCast]
      exact_mod_cast he
    have hdiv_le : ‖ζ_map x‖ / ‖(e : ℂ)‖ ≤ ϱ₃ / 2 :=
      (div_le_self (norm_nonneg _) he_ge).trans hζ_half
    exact mul_le_mul hdiv_le hdx_xq (norm_nonneg _) (by positivity)
  set dt := (v x)⁻¹ • x' + ((-(v x ^ 2)⁻¹) • xq).smulRight (x' x)
  have hv_dt_eq : v x • dt dx = x' dx - xq dx • (t_map x - t₀) := by
    have hsub : t_map x - t₀ = (v x)⁻¹ • x' x := by simp [t_map]
    rw [hsub]
    have hdt_app : dt dx = (v x)⁻¹ • x' dx + (-(v x ^ 2)⁻¹ * xq dx) • x' x := rfl
    rw [hdt_app, smul_add, smul_smul, mul_inv_cancel₀ hv_ne', one_smul, smul_smul, smul_smul]
    have hcoef : v x * (-(v x ^ 2)⁻¹ * xq dx) = -(xq dx * (v x)⁻¹) := by
      field_simp [hv_ne']
    rw [hcoef, neg_smul, sub_eq_add_neg]
  have hv_dt_bd : ‖v x • dt dx‖ ≤ (1 + ε₃ / 2) * ‖dx‖ := by
    rw [hv_dt_eq]
    calc ‖x' dx - xq dx • (t_map x - t₀)‖
        ≤ ‖x' dx‖ + ‖xq dx • (t_map x - t₀)‖ := norm_sub_le _ _
      _ = ‖x' dx‖ + ‖xq dx‖ * ‖t_map x - t₀‖ := by rw [norm_smul]
      _ ≤ ‖dx‖ + ‖dx‖ * (ε₃ / 2) := by gcongr
      _ = (1 + ε₃ / 2) * ‖dx‖ := by ring
  have hprod_bd : ‖(v x * dζ dx, v x • dt dx)‖ ≤ (1 + ϱ₃ / 2 + ε₃ / 2) * ‖dx‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact hv_dζ_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg dx))
    · exact hv_dt_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg dx))
  have hterm1 : ‖v x • fderiv ℂ H (ζ_map x, t_map x) (dζ dx, dt dx)‖ ≤
      C_H * (1 + ϱ₃ / 2 + ε₃ / 2) * ‖dx‖ := by
    have hlin : v x • fderiv ℂ H (ζ_map x, t_map x) (dζ dx, dt dx) =
        fderiv ℂ H (ζ_map x, t_map x) (v x * dζ dx, v x • dt dx) := by
      rw [← ContinuousLinearMap.map_smul]
      rfl
    rw [hlin]
    calc ‖fderiv ℂ H (ζ_map x, t_map x) (v x * dζ dx, v x • dt dx)‖
        ≤ ‖fderiv ℂ H (ζ_map x, t_map x)‖ * ‖(v x * dζ dx, v x • dt dx)‖ :=
          (fderiv ℂ H _).le_opNorm _
      _ ≤ C_H * ((1 + ϱ₃ / 2 + ε₃ / 2) * ‖dx‖) :=
          mul_le_mul hH_fderiv hprod_bd (norm_nonneg _) hCH_pos.le
      _ = C_H * (1 + ϱ₃ / 2 + ε₃ / 2) * ‖dx‖ := by ring
  have hterm2 : ‖xq dx • H (ζ_map x, t_map x)‖ ≤ C_H * ‖dx‖ := by
    rw [norm_smul]
    calc ‖xq dx‖ * ‖H (ζ_map x, t_map x)‖ ≤ ‖dx‖ * C_H :=
          mul_le_mul hdx_xq hH_val (norm_nonneg _) (norm_nonneg _)
      _ = C_H * ‖dx‖ := by ring
  have hdw_bd : ‖v x • fderiv ℂ H (ζ_map x, t_map x) (dζ dx, dt dx) +
        xq dx • H (ζ_map x, t_map x)‖ ≤
      C_H * (2 + ϱ₃ / 2 + ε₃ / 2) * ‖dx‖ := by
    calc ‖v x • fderiv ℂ H (ζ_map x, t_map x) (dζ dx, dt dx) +
            xq dx • H (ζ_map x, t_map x)‖
        ≤ ‖v x • fderiv ℂ H (ζ_map x, t_map x) (dζ dx, dt dx)‖ +
            ‖xq dx • H (ζ_map x, t_map x)‖ := norm_add_le _ _
      _ ≤ C_H * (1 + ϱ₃ / 2 + ε₃ / 2) * ‖dx‖ + C_H * ‖dx‖ := add_le_add hterm1 hterm2
      _ = C_H * (2 + ϱ₃ / 2 + ε₃ / 2) * ‖dx‖ := by ring
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hjoin_eq : ‖joinTUCLM n q (x' dx + xq dx • t₀, xq dx,
      v x • fderiv ℂ H (ζ_map x, t_map x) (dζ dx, dt dx) +
        xq dx • H (ζ_map x, t_map x))‖ ≤
      ‖x' dx + xq dx • t₀‖ + ‖xq dx‖ +
        ‖v x • fderiv ℂ H (ζ_map x, t_map x) (dζ dx, dt dx) +
          xq dx • H (ζ_map x, t_map x)‖ :=
    norm_joinTU_le hq_pos hq_le _ _ _
  have hsum : ‖x' dx + xq dx • t₀‖ + ‖xq dx‖ +
      ‖v x • fderiv ℂ H (ζ_map x, t_map x) (dζ dx, dt dx) +
        xq dx • H (ζ_map x, t_map x)‖ ≤ C₀ * ‖dx‖ := by
    dsimp [C₀]
    linarith [hdu_bd, hdx_xq, hdw_bd]
  exact hjoin_eq.trans hsum

private theorem prop32_from_sheet
    {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hU₀ : U₀ ∈ 𝓝 z₀)
    (U : Cn n ≃ₗᵢ[ℂ] Cn n)
    {η : ℝ} (_hη_pos : 0 < η)
    {e m : ℕ} (he : 1 ≤ e) (hm : (e : ℝ) * η < m)
    {t₀ : Cn (q - 1)} {H : ℂ × Cn (q - 1) → Cn (n - q)}
    {ϱ₃ ε₃ C : ℝ} (hϱ₃ : 0 < ϱ₃) (hε₃ : 0 < ε₃) (hC : 0 < C)
    (hH_holo : DifferentiableOn ℂ H (W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃))
    (hcontact : ∀ (ζ : ℂ) (t : Cn (q - 1)),
      ‖ζ‖ ≤ ϱ₃ → ‖t - t₀‖ ≤ ε₃ →
        |r (z₀ + U.symm (W6.joinTU (n := n) (q := q)
          ((ζ ^ e) • t) (ζ ^ e) ((ζ ^ e) • H (ζ, t))))| ≤ C * ‖ζ‖ ^ m) :
    ∃ (C₀ C₁ C₂ c s₀ : ℝ) (g : ℝ → Cn q → Cn n),
      0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧ 0 < s₀ ∧
      let S_idx : Set ℝ := (fun s : ℝ => c * s ^ e) '' Set.Ioc (0 : ℝ) s₀
      let g_tilde : ℝ → Cn q → Cn n := fun σ x => U (g σ x - z₀)
      let r_tilde : Cn n → ℝ := fun w => r (z₀ + U.symm w)
      let U₀_tilde : Set (Cn n) := (fun w : Cn n => z₀ + U.symm w) ⁻¹' U₀
      (∀ σ ∈ S_idx, holJacMinor (g_tilde σ) 0 (Fin.castLE hq_le) = 1) ∧
      normalizedFamily S_idx g C₀ ((n.choose q : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      familyApproaches S_idx g z₀ ∧
      (∀ σ ∈ S_idx, manifoldImage g σ ⊆ Metric.ball z₀ (C₂ * σ)) ∧
      (∀ σ ∈ S_idx, ∀ x ∈ Metric.ball (0 : Cn q) σ, |r (g σ x)| ≤ C₁ * σ ^ η) ∧
      familyOrderOfContactGe S_idx g U₀ r η ∧
      normalizedFamily S_idx g_tilde C₀ 1 ∧
      familyApproaches S_idx g_tilde 0 ∧
      familyOrderOfContactGe S_idx g_tilde U₀_tilde r_tilde η := by
  -- Step 6: Shrink to closed ball of half-radii to bound `H` and `fderiv ℂ H`, and fix `c, s₀`.
  have step6 := prop32_step6 hϱ₃ hε₃ hH_holo
  rcases step6 with ⟨C_H, c, s₀, hCH_pos, hc_pos, hc_le, hs₀_pos, hs₀_le, h2s₀, hc_eps, hH_bd⟩
  let S_idx : Set ℝ := (fun s : ℝ => c * s ^ e) '' Set.Ioc (0 : ℝ) s₀
  let x' : Cn q →L[ℂ] Cn (q - 1) := splitPrimeCLM q hq_pos
  let xq : Cn q →L[ℂ] ℂ := EuclideanSpace.proj (⟨q - 1, by omega⟩ : Fin q)
  let v : ℝ → Cn q → ℂ := fun σ x => ((σ / c : ℝ) : ℂ) + xq x
  let u : ℝ → Cn q → Cn (q - 1) := fun σ x => x' x + v σ x • t₀
  let ζ_map : ℝ → Cn q → ℂ := fun σ x =>
    ((((σ / c) ^ (1 / (e : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((1 / (e : ℂ)) * Complex.log (1 + xq x / ((σ / c : ℝ) : ℂ))))
  let t_map : ℝ → Cn q → Cn (q - 1) := fun σ x => t₀ + (v σ x)⁻¹ • x' x
  let g_tilde0 : ℝ → Cn q → Cn n := fun σ x =>
    W6.joinTU (n := n) (q := q) (u σ x) (v σ x) (v σ x • H (ζ_map σ x, t_map σ x))
  let g : ℝ → Cn q → Cn n := fun σ x => z₀ + U.symm (g_tilde0 σ x)
  let C₀ : ℝ := 2 + ‖t₀‖ + C_H * (2 + ϱ₃ / 2 + ε₃ / 2)
  let C₁ : ℝ := C * (2 : ℝ) ^ m / c ^ η
  let C₂ : ℝ := 1 + (1 / c + 1) * (‖t₀‖ + 1 + C_H)
  -- Step 7: Domain estimates for `v`, `t_map`, and `ζ_map` on `B^q(0, σ)` for `σ ∈ S_idx`.
  have step7 : ∀ (s : ℝ), s ∈ Set.Ioc (0 : ℝ) s₀ →
      let σ : ℝ := c * s ^ e
      ∀ x ∈ Metric.ball (0 : Cn q) σ,
        (1 - c) * s ^ e ≤ ‖v σ x‖ ∧
        v σ x ≠ 0 ∧
        1 + xq x / ((σ / c : ℝ) : ℂ) ∈ Complex.slitPlane ∧
        ‖t_map σ x - t₀‖ < ε₃ / 2 ∧
        ζ_map σ x ^ e = v σ x ∧
        ‖ζ_map σ x‖ ≤ 2 * s ∧
        2 * s ≤ ϱ₃ / 2 := by
    intro s hs σ x hx
    have hs_pos : 0 < s := hs.1
    have hs_le : s ≤ s₀ := hs.2
    have hse_pos : 0 < s ^ e := pow_pos hs_pos e
    have hdiv : σ / c = s ^ e := by
      dsimp [σ]
      rw [mul_div_cancel_left₀ _ hc_pos.ne']
    have hrpow_s : (σ / c) ^ (1 / (e : ℝ)) = s := by
      rw [hdiv, ← Real.rpow_natCast s e, ← Real.rpow_mul hs_pos.le]
      have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel he_ne, Real.rpow_one]
    have hx_norm : ‖x‖ < σ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hxq_norm : ‖xq x‖ < σ := (PiLp.norm_apply_le x _).trans_lt hx_norm
    have hx'_norm : ‖x' x‖ < σ := (norm_splitPrime_le hq_pos x).trans_lt hx_norm
    have hv_norm_ge : (1 - c) * s ^ e ≤ ‖v σ x‖ := by
      have h1 : ‖((σ / c : ℝ) : ℂ)‖ = s ^ e := by
        rw [hdiv, Complex.norm_of_nonneg hse_pos.le]
      have h2 : ‖((σ / c : ℝ) : ℂ)‖ ≤ ‖v σ x‖ + ‖xq x‖ := by
        have hsub : ((σ / c : ℝ) : ℂ) = v σ x - xq x := by simp [v]
        rw [hsub]
        exact norm_sub_le (v σ x) (xq x)
      have hσ_eq : σ = c * s ^ e := rfl
      linarith
    have h1mc_pos : 0 < (1 - c) * s ^ e := mul_pos (by linarith) hse_pos
    have hv_ne : v σ x ≠ 0 := by
      intro hv0
      rw [hv0, norm_zero] at hv_norm_ge
      linarith
    let z : ℂ := xq x / ((σ / c : ℝ) : ℂ)
    have hz_norm : ‖z‖ < c := by
      rw [norm_div, Complex.norm_of_nonneg (by rw [hdiv]; exact hse_pos.le), hdiv]
      calc ‖xq x‖ / s ^ e < σ / s ^ e := div_lt_div_of_pos_right hxq_norm hse_pos
        _ = c := by dsimp [σ]; rw [mul_div_cancel_right₀ _ hse_pos.ne']
    have hz_slit : 1 + z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : -‖z‖ ≤ z.re := by
        have := Complex.abs_re_le_norm z
        linarith [abs_le.mp this]
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have ht_lt : ‖t_map σ x - t₀‖ < ε₃ / 2 := by
      have hsub : t_map σ x - t₀ = (v σ x)⁻¹ • x' x := by simp [t_map]
      rw [hsub, norm_smul, norm_inv, inv_mul_eq_div]
      calc ‖x' x‖ / ‖v σ x‖ < σ / ((1 - c) * s ^ e) := by
            have h1 : ‖x' x‖ / ‖v σ x‖ ≤ ‖x' x‖ / ((1 - c) * s ^ e) :=
              div_le_div_of_nonneg_left (norm_nonneg _) h1mc_pos hv_norm_ge
            have h2 : ‖x' x‖ / ((1 - c) * s ^ e) < σ / ((1 - c) * s ^ e) :=
              div_lt_div_of_pos_right hx'_norm h1mc_pos
            exact lt_of_le_of_lt h1 h2
        _ = c / (1 - c) := by
            dsimp [σ]
            rw [mul_div_mul_right _ _ hse_pos.ne']
        _ ≤ ε₃ / 2 := hc_eps
    have hζ_pow : ζ_map σ x ^ e = v σ x := by
      have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hz_ne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
      have hsc_ne : ((s ^ e : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hse_pos.ne'
      change ((((σ / c) ^ (1 / (e : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((1 / (e : ℂ)) * Complex.log (1 + z))) ^ e = v σ x
      rw [hrpow_s, mul_pow, ← Complex.exp_nat_mul]
      have hmul : (e : ℂ) * ((1 / (e : ℂ)) * Complex.log (1 + z)) = Complex.log (1 + z) := by
        field_simp [he_ne]
      rw [hmul, Complex.exp_log hz_ne, ← Complex.ofReal_pow]
      dsimp [v, z]
      rw [hdiv]
      field_simp [hsc_ne]
    have hζ_norm : ‖ζ_map σ x‖ ≤ 2 * s := by
      change ‖((((σ / c) ^ (1 / (e : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((1 / (e : ℂ)) * Complex.log (1 + z)))‖ ≤ 2 * s
      rw [hrpow_s, norm_mul, Complex.norm_of_nonneg hs_pos.le, Complex.norm_exp]
      have hre : ((1 / (e : ℂ)) * Complex.log (1 + z)).re =
          (1 / (e : ℝ)) * Real.log ‖1 + z‖ := by
        have hc1 : (1 / (e : ℂ)) = ((1 / (e : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hc1, Complex.re_ofReal_mul, Complex.log_re]
      rw [hre]
      have h1z_pos : 0 < ‖1 + z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz_slit)
      have h1z_le : ‖1 + z‖ ≤ 2 := by
        have := norm_add_le (1 : ℂ) z
        rw [norm_one] at this
        linarith
      rw [mul_comm (1 / (e : ℝ)) (Real.log ‖1 + z‖), ← Real.rpow_def_of_pos h1z_pos]
      have hexp_le : (1 : ℝ) / (e : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast he) (by positivity)
      have hrpow_le : ‖1 + z‖ ^ ((1 : ℝ) / (e : ℝ)) ≤ 2 := by
        calc ‖1 + z‖ ^ ((1 : ℝ) / (e : ℝ))
            ≤ (2 : ℝ) ^ ((1 : ℝ) / (e : ℝ)) :=
              Real.rpow_le_rpow (norm_nonneg _) h1z_le (by positivity)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = 2 := Real.rpow_one 2
      nlinarith
    have h2s_le : 2 * s ≤ ϱ₃ / 2 := by linarith
    exact ⟨hv_norm_ge, hv_ne, hz_slit, ht_lt, hζ_pow, hζ_norm, h2s_le⟩
  -- Step 8 & 10: `HasFDerivAt (g_tilde0 σ)` with operator norm `≤ C₀` on `B^q(0, σ)`.
  have step8_10 : ∀ σ ∈ S_idx, ∀ x ∈ Metric.ball (0 : Cn q) σ,
      ∃ L : Cn q →L[ℂ] Cn n, HasFDerivAt (g_tilde0 σ) L x ∧ ‖L‖ ≤ C₀ := by
    intro σ hσ x hx
    rcases hσ with ⟨s, hs, rfl⟩
    obtain ⟨_, hv_ne, hz_slit, ht_lt, _, hζ_norm, h2s_le⟩ := step7 s hs x hx
    exact prop32_step8_10_at hq_pos hq_le he hϱ₃ hε₃ hCH_pos hc_pos hH_holo hH_bd hs x
      hv_ne hz_slit ht_lt (hζ_norm.trans h2s_le)
  have step8 : ∀ σ ∈ S_idx, DifferentiableOn ℂ (g_tilde0 σ) (Metric.ball 0 σ) := by
    intro σ hσ x hx
    obtain ⟨L, hL, _⟩ := step8_10 σ hσ x hx
    exact hL.differentiableAt.differentiableWithinAt
  have step10 : ∀ σ ∈ S_idx, ∀ x ∈ Metric.ball (0 : Cn q) σ,
      ‖fderiv ℂ (g_tilde0 σ) x‖ ≤ C₀ := by
    intro σ hσ x hx
    obtain ⟨L, hL, hL_bd⟩ := step8_10 σ hσ x hx
    rw [hL.fderiv]
    exact hL_bd
  -- Step 9: Leading `q × q` Jacobian minor of `g_tilde0 σ` at `0` equals `1`.
  have step9 : ∀ σ ∈ S_idx, holJacMinor (g_tilde0 σ) 0 (Fin.castLE hq_le) = 1 := fun σ _ =>
    prop32_step9 hq_pos hq_le ((σ / c : ℝ) : ℂ) t₀ (fun y => v σ y • H (ζ_map σ y, t_map σ y))
  -- Step 11: Order-of-contact bound `|r (g σ x)| ≤ C₁ * σ ^ η` for `σ ∈ S_idx`, `x ∈ B^q(0, σ)`.
  have step11 : ∀ σ ∈ S_idx, ∀ x ∈ Metric.ball (0 : Cn q) σ,
      |r (g σ x)| ≤ C₁ * σ ^ η := by
    intro σ hσ x hx
    rcases hσ with ⟨s, hs, rfl⟩
    obtain ⟨_, hv_ne, _, ht_lt, hζ_pow, hζ_norm, h2s_le⟩ := step7 s hs x hx
    have hζ_ϱ₃ : ‖ζ_map (c * s ^ e) x‖ ≤ ϱ₃ := by linarith
    have ht_ε₃ : ‖t_map (c * s ^ e) x - t₀‖ ≤ ε₃ := by linarith
    have hu_eq : u (c * s ^ e) x = (ζ_map (c * s ^ e) x ^ e) • t_map (c * s ^ e) x := by
      rw [hζ_pow]
      dsimp [u, t_map]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hv_ne, one_smul, add_comm]
    have hg_eq : g_tilde0 (c * s ^ e) x =
        W6.joinTU (n := n) (q := q)
          ((ζ_map (c * s ^ e) x ^ e) • t_map (c * s ^ e) x)
          (ζ_map (c * s ^ e) x ^ e)
          ((ζ_map (c * s ^ e) x ^ e) • H (ζ_map (c * s ^ e) x, t_map (c * s ^ e) x)) := by
      dsimp [g_tilde0]
      rw [hu_eq, hζ_pow]
    have h1 : |r (g (c * s ^ e) x)| ≤ C * ‖ζ_map (c * s ^ e) x‖ ^ m := by
      change |r (z₀ + U.symm (g_tilde0 (c * s ^ e) x))| ≤ _
      rw [hg_eq]
      exact hcontact _ _ hζ_ϱ₃ ht_ε₃
    have h2 : C * ‖ζ_map (c * s ^ e) x‖ ^ m ≤ C * (2 * s) ^ m := by
      gcongr
    have h3 : (2 * s) ^ m = (2 : ℝ) ^ m * s ^ m := mul_pow 2 s m
    have h4 : s ^ m ≤ s ^ ((e : ℝ) * η) := by
      rw [← Real.rpow_natCast s m]
      exact Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hs₀_le) hm.le
    have h5 : s ^ ((e : ℝ) * η) = (c * s ^ e) ^ η / c ^ η := by
      have hse_pos : 0 < s ^ e := pow_pos hs.1 e
      have hcη_ne : c ^ η ≠ 0 := (Real.rpow_pos_of_pos hc_pos η).ne'
      rw [Real.mul_rpow hc_pos.le hse_pos.le, mul_div_cancel_left₀ _ hcη_ne,
        ← Real.rpow_natCast s e, ← Real.rpow_mul hs.1.le]
    calc |r (g (c * s ^ e) x)| ≤ C * (2 * s) ^ m := h1.trans h2
      _ = C * (2 : ℝ) ^ m * s ^ m := by rw [h3]; ring
      _ ≤ C * (2 : ℝ) ^ m * s ^ ((e : ℝ) * η) := by gcongr
      _ = C₁ * (c * s ^ e) ^ η := by rw [h5]; dsimp [C₁]; ring
  -- Step 12: Ball containment `‖g_tilde0 σ x‖ < C₂ * σ` for `σ ∈ S_idx`, `x ∈ B^q(0, σ)`.
  have step12 : ∀ σ ∈ S_idx, ∀ x ∈ Metric.ball (0 : Cn q) σ,
      ‖g_tilde0 σ x‖ < C₂ * σ := by
    intro σ hσ x hx
    rcases hσ with ⟨s, hs, rfl⟩
    obtain ⟨_, _, _, ht_lt, _, hζ_norm, h2s_le⟩ := step7 s hs x hx
    have hH_val : ‖H (ζ_map (c * s ^ e) x, t_map (c * s ^ e) x)‖ ≤ C_H :=
      (hH_bd _ _ (hζ_norm.trans h2s_le) ht_lt.le).1
    let σ₀ : ℝ := c * s ^ e
    have hσ₀_pos : 0 < σ₀ := mul_pos hc_pos (pow_pos hs.1 e)
    have hx_norm : ‖x‖ < σ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hxq_norm : ‖xq x‖ < σ₀ := (PiLp.norm_apply_le x _).trans_lt hx_norm
    have hx'_norm : ‖x' x‖ < σ₀ := (norm_splitPrime_le hq_pos x).trans_lt hx_norm
    have hv_bd : ‖v σ₀ x‖ < (1 / c + 1) * σ₀ := by
      have htri : ‖v σ₀ x‖ ≤ ‖((σ₀ / c : ℝ) : ℂ)‖ + ‖xq x‖ := norm_add_le _ _
      rw [Complex.norm_of_nonneg (div_pos hσ₀_pos hc_pos).le] at htri
      calc ‖v σ₀ x‖ ≤ σ₀ / c + ‖xq x‖ := htri
        _ < σ₀ / c + σ₀ := by linarith
        _ = (1 / c + 1) * σ₀ := by ring
    have hu_bd : ‖u σ₀ x‖ < σ₀ + (1 / c + 1) * σ₀ * ‖t₀‖ := by
      have htri : ‖u σ₀ x‖ ≤ ‖x' x‖ + ‖v σ₀ x‖ * ‖t₀‖ := by
        simpa [u, norm_smul] using norm_add_le (x' x) (v σ₀ x • t₀)
      have hv_mul : ‖v σ₀ x‖ * ‖t₀‖ ≤ (1 / c + 1) * σ₀ * ‖t₀‖ :=
        mul_le_mul_of_nonneg_right hv_bd.le (norm_nonneg t₀)
      linarith
    have hw_bd : ‖v σ₀ x • H (ζ_map σ₀ x, t_map σ₀ x)‖ ≤ (1 / c + 1) * σ₀ * C_H := by
      rw [norm_smul]
      exact mul_le_mul hv_bd.le hH_val (norm_nonneg _) (by positivity)
    have hjoin : ‖g_tilde0 σ₀ x‖ ≤ ‖u σ₀ x‖ + ‖v σ₀ x‖ + ‖v σ₀ x • H (ζ_map σ₀ x, t_map σ₀ x)‖ :=
      norm_joinTU_le hq_pos hq_le _ _ _
    calc ‖g_tilde0 σ₀ x‖ < σ₀ + (1 / c + 1) * σ₀ * ‖t₀‖ + (1 / c + 1) * σ₀ +
            (1 / c + 1) * σ₀ * C_H := by linarith
      _ = C₂ * σ₀ := by dsimp [C₂]; ring
  -- Step 13-15: Assemble `normalizedFamily`, `familyApproaches`, `familyOrderOfContactGe`, and Cauchy-Binet minor bound.
  have hS_sub : S_idx ⊆ Set.Ioi 0 := by
    rintro _ ⟨s, hs, rfl⟩
    exact mul_pos hc_pos (pow_pos hs.1 e)
  have hS_zero : (0 : ℝ) ∈ closure S_idx := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let s : ℝ := min s₀ (min 1 (δ / (2 * c)))
    have hs_pos : 0 < s := lt_min hs₀_pos (lt_min zero_lt_one (by positivity))
    have hs_le_s₀ : s ≤ s₀ := min_le_left _ _
    have hs_le_one : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hs_le_δ : s ≤ δ / (2 * c) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨c * s ^ e, ⟨s, ⟨hs_pos, hs_le_s₀⟩, rfl⟩, ?_⟩
    rw [dist_zero_left, Real.norm_of_nonneg (mul_pos hc_pos (pow_pos hs_pos e)).le]
    have hse_le : s ^ e ≤ s := pow_le_of_le_one hs_pos.le hs_le_one (by omega)
    calc c * s ^ e ≤ c * s := mul_le_mul_of_nonneg_left hse_le hc_pos.le
      _ ≤ c * (δ / (2 * c)) := mul_le_mul_of_nonneg_left hs_le_δ hc_pos.le
      _ = δ / 2 := by field_simp [hc_pos.ne']
      _ < δ := half_lt_self hδ
  have hC₀_pos : 0 < C₀ := by positivity
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hg_tilde_eq : (fun σ x => U (g σ x - z₀)) = g_tilde0 := by
    funext σ x
    simp [g]
  have hnf_tilde : normalizedFamily S_idx g_tilde0 C₀ 1 :=
    { hq_pos := hq_pos
      hq_le := hq_le
      index_subset := hS_sub
      zero_mem_closure := hS_zero
      C₀_pos := hC₀_pos
      c₀_pos := zero_lt_one
      holo := step8
      fderiv_le := step10
      exists_minor := fun σ hσ => ⟨Fin.castLE hq_le, fun _ _ h => h, by rw [step9 σ hσ, norm_one]⟩ }
  have hnf_orig : normalizedFamily S_idx g C₀ ((n.choose q : ℝ) ^ (-(1 / 2 : ℝ))) :=
    { hq_pos := hq_pos
      hq_le := hq_le
      index_subset := hS_sub
      zero_mem_closure := hS_zero
      C₀_pos := hC₀_pos
      c₀_pos := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hq_le)) _
      holo := fun σ hσ =>
        (differentiableOn_const z₀).add
          (U.symm.toContinuousLinearMap.differentiable.comp_differentiableOn (step8 σ hσ))
      fderiv_le := fun σ hσ x hx => by
        have hgt : DifferentiableAt ℂ (g_tilde0 σ) x :=
          (step8 σ hσ).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
        have hg_at : HasFDerivAt (g σ) (U.symm.toContinuousLinearMap.comp (fderiv ℂ (g_tilde0 σ) x)) x :=
          (U.symm.toContinuousLinearMap.hasFDerivAt.comp x hgt.hasFDerivAt).const_add z₀
        rw [hg_at.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ hC₀_pos.le fun dx => ?_
        change ‖U.symm (fderiv ℂ (g_tilde0 σ) x dx)‖ ≤ C₀ * ‖dx‖
        rw [U.symm.norm_map]
        exact (fderiv ℂ (g_tilde0 σ) x).le_opNorm dx |>.trans
          (mul_le_mul_of_nonneg_right (step10 σ hσ x hx) (norm_nonneg dx))
      exists_minor := fun σ hσ => by
        have hgt0 : DifferentiableAt ℂ (g_tilde0 σ) 0 :=
          (step8 σ hσ).differentiableAt (Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball_self (hS_sub hσ)))
        have hmin0 : (1 : ℝ) ≤ ‖((holJacMatrix (g_tilde0 σ) 0).submatrix
            (Fin.castLE hq_le) id).det‖ := by
          change (1 : ℝ) ≤ ‖holJacMinor (g_tilde0 σ) 0 (Fin.castLE hq_le)‖
          rw [step9 σ hσ, norm_one]
        obtain ⟨_, i, hi, hmin_i⟩ := Catlin.Cited.w9Hadamard_holJac_isometryEquiv_minor hq_le U z₀
          (fun _ => rfl) hgt0 (fun _ _ h => h) zero_le_one hmin0
        refine ⟨i, hi, ?_⟩
        simpa [holJacMinor, holJacSubmatrix] using hmin_i }
  have happ_tilde : familyApproaches S_idx g_tilde0 0 := by
    rw [familyApproaches_iff_metric hS_sub]
    intro ε hε
    refine ⟨ε / C₂, div_pos hε hC₂_pos, fun σ hσ hσ_lt => ?_⟩
    have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self (hS_sub hσ)
    have hbd := step12 σ hσ 0 h0_mem
    rw [sub_zero]
    have hC₂σ : C₂ * σ < ε := by
      have := mul_lt_mul_of_pos_left hσ_lt hC₂_pos
      rwa [mul_div_cancel₀ _ hC₂_pos.ne'] at this
    exact hbd.trans hC₂σ
  have happ_orig : familyApproaches S_idx g z₀ := by
    rw [familyApproaches_iff_metric hS_sub]
    intro ε hε
    refine ⟨ε / C₂, div_pos hε hC₂_pos, fun σ hσ hσ_lt => ?_⟩
    have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self (hS_sub hσ)
    have hbd := step12 σ hσ 0 h0_mem
    have hnorm : ‖g σ 0 - z₀‖ = ‖g_tilde0 σ 0‖ := by
      change ‖z₀ + U.symm (g_tilde0 σ 0) - z₀‖ = ‖g_tilde0 σ 0‖
      rw [add_sub_cancel_left, U.symm.norm_map]
    rw [hnorm]
    have hC₂σ : C₂ * σ < ε := by
      have := mul_lt_mul_of_pos_left hσ_lt hC₂_pos
      rwa [mul_div_cancel₀ _ hC₂_pos.ne'] at this
    exact hbd.trans hC₂σ
  have hball_orig : ∀ σ ∈ S_idx, manifoldImage g σ ⊆ Metric.ball z₀ (C₂ * σ) := by
    rintro σ hσ _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖g σ x - z₀‖ = ‖g_tilde0 σ x‖ := by
      change ‖z₀ + U.symm (g_tilde0 σ x) - z₀‖ = ‖g_tilde0 σ x‖
      rw [add_sub_cancel_left, U.symm.norm_map]
    rw [hnorm]
    exact step12 σ hσ x hx
  have hball_tilde : ∀ σ ∈ S_idx, manifoldImage g_tilde0 σ ⊆ Metric.ball 0 (C₂ * σ) := by
    rintro σ hσ _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact step12 σ hσ x hx
  have hcontact_tilde : ∀ σ ∈ S_idx, ∀ x ∈ Metric.ball (0 : Cn q) σ,
      |r (z₀ + U.symm (g_tilde0 σ x))| ≤ C₁ * σ ^ η := fun σ hσ x hx =>
    step11 σ hσ x hx
  have hU₀_tilde : ((fun w : Cn n => z₀ + U.symm w) ⁻¹' U₀) ∈ 𝓝 (0 : Cn n) := by
    have hc : Continuous (fun w : Cn n => z₀ + U.symm w) :=
      continuous_const.add U.symm.continuous
    refine hc.continuousAt.preimage_mem_nhds ?_
    simpa using hU₀
  refine ⟨C₀, C₁, C₂, c, s₀, g, hC₀_pos, hC₁_pos, hC₂_pos, hc_pos, hs₀_pos, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    rw [hg_tilde_eq]
    exact step9 σ hσ
  · exact hnf_orig
  · exact happ_orig
  · exact hball_orig
  · exact step11
  · exact familyOrderOfContactGe_of_ball_bound hU₀ hC₁_pos hC₂_pos hball_orig step11
  · simpa only [hg_tilde_eq] using hnf_tilde
  · simpa only [hg_tilde_eq] using happ_tilde
  · simpa only [hg_tilde_eq] using
      familyOrderOfContactGe_of_ball_bound hU₀_tilde hC₁_pos hC₂_pos hball_tilde hcontact_tilde

private lemma prop32_step5_q1
    {n q : ℕ} (hq_eq : q = 1) (hn_pos : 1 ≤ n)
    {V : W6.SetGerm0 n}
    (C : W6.Prop31Chart n q V)
    {r_tilde : Cn n → ℝ} (hr_tilde_smooth : SmoothNear (cplx r_tilde) 0)
    (k : Fin C.P) {m : ℕ}
    (hm_ord : (m : ℕ∞) ≤ W6.ord (fun ζ : ℂ => cplx r_tilde (C.γ k (ζ, C.a₀))))
    (hq1_prop :
      ∃ (δ₀ : ℝ) (h_s : Cn (n - 1)) (r_s : ℂ → Cn (n - 1)),
        0 < δ₀ ∧
        C.ϱ k ≤ δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)) ∧
        DifferentiableOn ℂ r_s (W6.disc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ)))) ∧
        (let G : ℂ → Cn n := fun ζ =>
           W6.joinTU (n := n) (q := 1) 0 (ζ ^ C.e k)
             ((ζ ^ C.e k) • h_s + (ζ ^ (C.e k + 1)) • r_s ζ)
         ∀ a ∈ Metric.ball C.a₀ C.σ, ∀ ζ ∈ W6.disc (C.ϱ k),
           C.γ k (ζ, a) = G ζ)) :
    ∃ (t₀ : Cn (q - 1)) (H : ℂ × Cn (q - 1) → Cn (n - q)) (ϱ₃ ε₃ C_bd : ℝ),
      0 < ϱ₃ ∧ 0 < ε₃ ∧ 0 < C_bd ∧
      DifferentiableOn ℂ H (W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃) ∧
      ∀ (ζ : ℂ) (t : Cn (q - 1)),
        ‖ζ‖ ≤ ϱ₃ → ‖t - t₀‖ ≤ ε₃ →
          |r_tilde (W6.joinTU (n := n) (q := q)
            ((ζ ^ C.e k) • t) (ζ ^ C.e k) ((ζ ^ C.e k) • H (ζ, t)))| ≤
            C_bd * ‖ζ‖ ^ m := by
  subst hq_eq
  obtain ⟨δ₀, h_s, r_s, hδ₀, hϱ_le, hr_s, hγ_eq⟩ := hq1_prop
  let γ_k : ℂ → Cn n := fun ζ => C.γ k (ζ, C.a₀)
  have hγ_holo : DifferentiableOn ℂ γ_k (W6.disc (C.ϱ k)) :=
    C.holo_γ_slice (Metric.mem_ball_self C.hσ) k
  have hγ_zero : γ_k 0 = 0 :=
    C.γ_zero C.a₀ (Metric.mem_ball_self C.hσ) k
  obtain ⟨ϱ₃, C_bd, hϱ₃, hC_bd, hϱ₃_le, hbd⟩ :=
    W6.sheetContact.2 hn_pos (C.hϱ k) hγ_holo hγ_zero hr_tilde_smooth hm_ord
  refine ⟨(0 : Cn 0), (fun p : ℂ × Cn 0 => h_s + p.1 • r_s p.1), ϱ₃ / 2, 1, C_bd,
    half_pos hϱ₃, zero_lt_one, hC_bd, ?_, ?_⟩
  · have hsub : W6.disc (ϱ₃ / 2) ×ˢ Metric.ball (0 : Cn 0) 1 ⊆
        (fun p : ℂ × Cn 0 => p.1) ⁻¹' W6.disc (δ₀ ^ ((1 : ℝ) / (C.e k : ℝ))) := by
      intro p hp
      rw [Set.mem_preimage, W6.disc, Metric.mem_ball, dist_zero_right]
      have hp1 : ‖p.1‖ < ϱ₃ / 2 := by simpa [W6.disc, dist_zero_right] using hp.1
      linarith [hϱ₃_le, hϱ_le]
    have hr_s_comp : DifferentiableOn ℂ (fun p : ℂ × Cn 0 => r_s p.1)
        (W6.disc (ϱ₃ / 2) ×ˢ Metric.ball (0 : Cn 0) 1) :=
      hr_s.comp differentiable_fst.differentiableOn hsub
    exact (differentiableOn_const h_s).add (differentiable_fst.differentiableOn.smul hr_s_comp)
  · intro ζ t hζ _
    have ht0 : t = 0 := Cn.ext fun i => Fin.elim0 i
    subst ht0
    have hζ_disc : ζ ∈ W6.disc (C.ϱ k) := by
      rw [W6.disc, Metric.mem_ball, dist_zero_right]
      linarith
    have hζ_le : ‖ζ‖ ≤ ϱ₃ := by linarith
    have hGeq : W6.joinTU (n := n) (q := 1) ((ζ ^ C.e k) • (0 : Cn 0)) (ζ ^ C.e k)
          ((ζ ^ C.e k) • (h_s + ζ • r_s ζ)) =
        γ_k ζ := by
      have h1 : (ζ ^ C.e k) • (0 : Cn 0) = 0 := smul_zero _
      have h2 : (ζ ^ C.e k) • (h_s + ζ • r_s ζ) =
          (ζ ^ C.e k) • h_s + (ζ ^ (C.e k + 1)) • r_s ζ := by
        rw [smul_add, smul_smul, pow_succ]
      rw [h1, h2]
      exact (hγ_eq C.a₀ (Metric.mem_ball_self C.hσ) ζ hζ_disc).symm
    rw [hGeq]
    simpa [cplx, Real.norm_eq_abs] using hbd ζ hζ_le

end Prop32Helpers

/-- [c87:prop:3.2] For every `0 < η < D_q(z₀)` at `z₀ ∈ bΩ`, there is a normalized family of `q`-dimensional holomorphic manifolds approaching `z₀` with order of contact `≥ η`, unit leading `q × q` Jacobian minor in rotated unitary coordinates, and minor `≥ (n.choose q)^(-1/2)` in the original coordinates. -/
theorem prop32 {n q : ℕ} {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hset : W6.setting n q Ω U₀ z₀ r)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : ENNReal.ofReal η < Dq r z₀ q) :
    ∃ (U : Cn n ≃ₗᵢ[ℂ] Cn n) (C₀ C₁ C₂ c s₀ : ℝ) (e : ℕ)
      (g : ℝ → Cn q → Cn n),
      0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧ 0 < s₀ ∧ 1 ≤ e ∧
      let S_idx : Set ℝ := (fun s : ℝ => c * s ^ e) '' Set.Ioc (0 : ℝ) s₀
      let g_tilde : ℝ → Cn q → Cn n := fun σ x => U (g σ x - z₀)
      let r_tilde : Cn n → ℝ := fun w => r (z₀ + U.symm w)
      let U₀_tilde : Set (Cn n) := (fun w : Cn n => z₀ + U.symm w) ⁻¹' U₀
      (∀ σ ∈ S_idx, holJacMinor (g_tilde σ) 0 (Fin.castLE hset.hq_le) = 1) ∧
      normalizedFamily S_idx g C₀ ((n.choose q : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      familyApproaches S_idx g z₀ ∧
      (∀ σ ∈ S_idx, manifoldImage g σ ⊆ Metric.ball z₀ (C₂ * σ)) ∧
      (∀ σ ∈ S_idx, ∀ x ∈ Metric.ball (0 : Cn q) σ, |r (g σ x)| ≤ C₁ * σ ^ η) ∧
      familyOrderOfContactGe S_idx g U₀ r η ∧
      normalizedFamily S_idx g_tilde C₀ 1 ∧
      familyApproaches S_idx g_tilde 0 ∧
      familyOrderOfContactGe S_idx g_tilde U₀_tilde r_tilde η := by
  let r₀ : Cn n → ℝ := W6.shiftedDefining r z₀
  -- Step 1: Choose a `q`-dimensional variety germ `V₀` at `0` with `τ(r₀, V₀) > η`.
  have step1 : ∃ V₀ : W6.SetGerm0 n,
      V₀.IsVarietyGerm q ∧ ENNReal.ofReal η < W6.varietyContact q (cplx r₀) V₀ := by
    rw [Dq_eq_iSup_zero hset.hq_pos hset.hq_le r z₀] at hη_lt
    obtain ⟨V₀, hV₀_lt⟩ := lt_iSup_iff.mp hη_lt
    obtain ⟨hV₀, hV₀_gt⟩ := lt_iSup_iff.mp hV₀_lt
    exact ⟨V₀, hV₀, hV₀_gt⟩
  rcases step1 with ⟨V₀, hV₀, hV₀_gt⟩
  -- Step 2: Rotate by a unitary `U` so `V := V₀.mapCLE U` has admissible coordinates.
  have step2 : ∃ U : Cn n ≃ₗᵢ[ℂ] Cn n,
      (V₀.mapCLE U.toContinuousLinearEquiv).IsVarietyGerm q ∧
      W6.admissibleCoords q (V₀.mapCLE U.toContinuousLinearEquiv) ∧
      SmoothNear (cplx (fun w => r (z₀ + U.symm w))) 0 ∧
      ENNReal.ofReal η < W6.varietyContact q (cplx (fun w => r (z₀ + U.symm w)))
        (V₀.mapCLE U.toContinuousLinearEquiv) := by
    obtain ⟨W, hWo, hz₀W, hrW⟩ := hset.smoothNear_r
    have hr₀_smooth : SmoothNear (cplx r₀) 0 := by
      refine ⟨(fun z : Cn n => z₀ + z) ⁻¹' W, hWo.preimage (continuous_const.add continuous_id),
        by simpa using hz₀W, ?_⟩
      exact hrW.cplx.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
    have hU_ex : ∃ U : Cn n ≃ₗᵢ[ℂ] Cn n,
        W6.admissibleCoords q (V₀.mapCLE U.toContinuousLinearEquiv) := by
      rcases lt_or_eq_of_le hset.hq_le with hq_lt | hq_eq
      · have hEx := W6.admissibleExist hset.hq_pos hq_lt hV₀
        obtain ⟨L, hL⟩ := hEx.1.nonempty_of_le (Nat.sub_le n q)
        obtain ⟨U, _, hUadm⟩ := hEx.2 L hL
        exact ⟨U, hUadm⟩
      · refine ⟨LinearIsometryEquiv.refl ℂ (Cn n), ?_⟩
        have hcle : (LinearIsometryEquiv.refl ℂ (Cn n)).toContinuousLinearEquiv =
            ContinuousLinearEquiv.refl ℂ (Cn n) := rfl
        rw [hcle, W6.SetGerm.mapCLE_refl, hq_eq]
        exact W6.admissibleCoords_self V₀
    obtain ⟨U, hUadm⟩ := hU_ex
    let Λ : Cn n ≃L[ℂ] Cn n := U.toContinuousLinearEquiv
    have hV_var : (V₀.mapCLE Λ).IsVarietyGerm q := by
      rw [W6.SetGerm.IsVarietyGerm, W6.SetGerm.isAnalyticGerm_mapCLE_iff,
        W6.SetGerm.dimWithBot_mapCLE]
      exact hV₀
    have hr_tilde_smooth : SmoothNear (cplx (fun w => r (z₀ + U.symm w))) 0 := by
      obtain ⟨U₁, hU₁o, h0U₁, hr₀U₁⟩ := hr₀_smooth
      refine ⟨Λ.symm ⁻¹' U₁, hU₁o.preimage Λ.symm.continuous, by simpa using h0U₁, ?_⟩
      exact hr₀U₁.comp (Λ.symm.toContinuousLinearMap.contDiff.restrict_scalars ℝ).contDiffOn
        (fun _ hw => hw)
    have hinv := (W6.invariance (n := n)).1 hset.hq_pos hset.hq_le hV₀ hr₀_smooth Λ
    have hcomp : cplx (fun w => r (z₀ + U.symm w)) = cplx r₀ ∘ Λ.symm := rfl
    have hvc_eq : W6.varietyContact q (cplx (fun w => r (z₀ + U.symm w))) (V₀.mapCLE Λ) =
        W6.varietyContact q (cplx r₀) V₀ := by
      rw [hcomp]
      exact hinv
    refine ⟨U, hV_var, hUadm, hr_tilde_smooth, ?_⟩
    rw [hvc_eq]
    exact hV₀_gt
  rcases step2 with ⟨U, hV, hadm, hr_tilde_smooth, hV_gt⟩
  let V : W6.SetGerm0 n := V₀.mapCLE U.toContinuousLinearEquiv
  let r_tilde : Cn n → ℝ := fun w => r (z₀ + U.symm w)
  -- Step 3-4: Fix `C : Prop31Chart n q V`, branch `k`, `e := C.e k`, `m` with `e * η < m ≤ chartBranchMin`.
  -- Step 5: Obtain Puiseux sheet `(t₀, H, ϱ₃, ε₃, C)` from `prop31` and `sheetContact` (both `2 ≤ q` and `q = 1`).
  have step5 : ∃ (e m : ℕ) (t₀ : Cn (q - 1)) (H : ℂ × Cn (q - 1) → Cn (n - q)) (ϱ₃ ε₃ C : ℝ),
      1 ≤ e ∧ (e : ℝ) * η < m ∧ 0 < ϱ₃ ∧ 0 < ε₃ ∧ 0 < C ∧
      DifferentiableOn ℂ H (W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃) ∧
      ∀ (ζ : ℂ) (t : Cn (q - 1)),
        ‖ζ‖ ≤ ϱ₃ → ‖t - t₀‖ ≤ ε₃ →
          |r_tilde (W6.joinTU (n := n) (q := q)
            ((ζ ^ e) • t) (ζ ^ e) ((ζ ^ e) • H (ζ, t)))| ≤ C * ‖ζ‖ ^ m := by
    have hprop := prop31 hset.hq_pos hset.hq_le hV hadm
    obtain ⟨cd⟩ := hprop.1
    obtain ⟨P_V, hPV_ne, hAV_good, hAV_open, hAV_dense, hAV_conn⟩ :=
      W6.goodSetGeneric hset.hq_pos hset.hq_le hV hadm cd
    obtain ⟨a₀, ha₀⟩ := hAV_conn.nonempty
    obtain ⟨P, _, hcharts⟩ := hprop.2 cd P_V hPV_ne hAV_good hAV_open hAV_dense hAV_conn
    obtain ⟨C, _, _, _, _, hge2, hq1⟩ := hcharts a₀ ha₀
    have hgv := ((W6.genericValue hset.hq_pos hset.hq_le hV hr_tilde_smooth).2 hadm).2 C
    rw [hgv] at hV_gt
    obtain ⟨k, hk_lt⟩ := lt_iSup_iff.mp hV_gt
    let e : ℕ := C.e k
    have he : 1 ≤ e := C.he k
    let m : ℕ := Nat.floor ((e : ℝ) * η) + 1
    have hm_gt : (e : ℝ) * η < (m : ℝ) := by
      change (e : ℝ) * η < ((Nat.floor ((e : ℝ) * η) + 1 : ℕ) : ℝ)
      push_cast
      exact Nat.lt_floor_add_one ((e : ℝ) * η)
    have hm_le_cb : (m : ℕ∞) ≤ W6.chartBranchMin C (cplx r_tilde) k := by
      cases hm_val : W6.chartBranchMin C (cplx r_tilde) k with
      | top => exact le_top
      | coe m₀ =>
        rw [hm_val] at hk_lt
        have he_pos : (e : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have he_top : (e : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top e
        have hmul : ENNReal.ofReal η * (e : ℝ≥0∞) < ((m₀ : ℕ∞) : ℝ≥0∞) :=
          (ENNReal.lt_div_iff_mul_lt (Or.inl he_pos) (Or.inl he_top)).mp hk_lt
        have hlhs : ENNReal.ofReal η * (e : ℝ≥0∞) = ENNReal.ofReal ((e : ℝ) * η) := by
          rw [mul_comm (e : ℝ) η, ENNReal.ofReal_mul hη_pos.le, ENNReal.ofReal_natCast]
        have hrhs : ((m₀ : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (m₀ : ℝ) := by simp
        rw [hlhs, hrhs] at hmul
        have hreal : (e : ℝ) * η < (m₀ : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hmul
        have hm_nat : m ≤ m₀ := Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hreal)
        exact WithTop.coe_le_coe.mpr hm_nat
    have hord_k : ∀ a ∈ Metric.ball C.a₀ C.σ,
        (m : ℕ∞) ≤ W6.ord (fun ζ : ℂ => cplx r_tilde (C.γ k (ζ, a))) :=
      fun a ha => hm_le_cb.trans ((W6.chartMin C hr_tilde_smooth).1 k a ha)
    have hq_pos := hset.hq_pos
    have hq_le := hset.hq_le
    rcases Nat.lt_or_ge q 2 with hq1_lt | hq2
    · have hq_eq1 : q = 1 := by omega
      have hq1' := hq1 hq_eq1 k
      have hm_ord0 : (m : ℕ∞) ≤ W6.ord (fun ζ : ℂ => cplx r_tilde (C.γ k (ζ, C.a₀))) :=
        hord_k C.a₀ (Metric.mem_ball_self C.hσ)
      obtain ⟨t₀, H, ϱ₃, ε₃, C_bd, hϱ₃, hε₃, hC_bd, hH_holo, hbd⟩ :=
        prop32_step5_q1 hq_eq1 hset.one_le_n C hr_tilde_smooth k hm_ord0
          (by
            obtain ⟨δ₀, h_s, r_s, hδ₀, hϱ_le, hr_s, _, _, hγ_eq⟩ := hq1'
            exact ⟨δ₀, h_s, r_s, hδ₀, hϱ_le, hr_s, hγ_eq⟩)
      exact ⟨e, m, t₀, H, ϱ₃, ε₃, C_bd, he, hm_gt, hϱ₃, hε₃, hC_bd, hH_holo, hbd⟩
    · obtain ⟨t₀, u₀, ε₀, δ₀, ε₁, h_s, r_s, t_star, _, hε₀, hδ₀, hε₁, hε₁_le, hϱ_le, _,
          hh_s, hr_s, ht_holo, ht_maps, ht_zero, _, _, hγ_eq, hF_iff, hB_bij⟩ := hge2 hq2 k
      have hF_zero : ∀ ζ ∈ W6.disc (C.ϱ k), ∀ a ∈ Metric.ball C.a₀ C.σ,
          (Cn.mk fun i : Fin (q - 1) =>
            t_star (ζ, a) i - W6.planeCoeff a i ⟨0, by omega⟩ -
              ∑ l : Fin (n - q),
                W6.planeCoeff a i ⟨l.val + 1, by omega⟩ *
                  (h_s (t_star (ζ, a)) l + ζ * r_s (ζ, t_star (ζ, a)) l)) = 0 := by
        intro ζ hζ a ha
        exact (hF_iff ζ hζ a ha (t_star (ζ, a)) (ht_maps ⟨hζ, ha⟩)).mpr rfl
      obtain ⟨ε₃, ϱ₃, C_bd, hε₃, hϱ₃, hC_bd, hε₃_le, hϱ₃_le, hbd⟩ :=
        W6.sheetContact.1 hq2 hset.hq_le C.hσ (C.hϱ k) he hε₀ hδ₀ hε₁ hε₁_le hϱ_le
          hh_s hr_s ht_holo ht_maps ht_zero hF_zero hB_bij hγ_eq hr_tilde_smooth hord_k
      let H : ℂ × Cn (q - 1) → Cn (n - q) := fun p => h_s p.2 + p.1 • r_s p
      refine ⟨e, m, t₀, H, ϱ₃, ε₃, C_bd, he, hm_gt, hϱ₃, hε₃, hC_bd, ?_, ?_⟩
      · have hh_comp : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => h_s p.2)
            (W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃) :=
          hh_s.comp differentiable_snd.differentiableOn fun p hp =>
            Metric.ball_subset_ball hε₃_le hp.2
        have hr_sub : W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃ ⊆
            W6.disc (δ₀ ^ ((1 : ℝ) / (e : ℝ))) ×ˢ Metric.ball t₀ ε₀ := by
          intro p hp
          exact ⟨lt_of_lt_of_le hp.1 hϱ₃_le, Metric.ball_subset_ball hε₃_le hp.2⟩
        have hr_comp : DifferentiableOn ℂ r_s (W6.disc ϱ₃ ×ˢ Metric.ball t₀ ε₃) :=
          hr_s.mono hr_sub
        exact hh_comp.add (differentiable_fst.differentiableOn.smul hr_comp)
      · intro ζ t hζ ht
        have hfac : (ζ ^ e) • H (ζ, t) =
            (ζ ^ e) • h_s t + (ζ ^ (e + 1)) • r_s (ζ, t) := by
          simp only [H, smul_add, smul_smul, pow_succ]
        rw [hfac]
        simpa [cplx, Real.norm_eq_abs] using hbd ζ t hζ ht
  rcases step5 with ⟨e, m, t₀, H, ϱ₃, ε₃, C_bd, he, hm, hϱ₃, hε₃, hC_bd, hH_holo, hcontact⟩
  have hU₀ := hset.isDefiningOn.isOpen.mem_nhds hset.mem_nhd
  obtain ⟨C₀, C₁, C₂, c, s₀, g, hC₀, hC₁, hC₂, hc, hs₀, hres⟩ :=
    prop32_from_sheet hset.hq_pos hset.hq_le hU₀ U hη_pos he hm hϱ₃ hε₃ hC_bd hH_holo hcontact
  exact ⟨U, C₀, C₁, C₂, c, s₀, e, g, hC₀, hC₁, hC₂, hc, hs₀, he, hres⟩

end Catlin.C87
