import Catlin.C87.W6a.TangentCone

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W6

private lemma unit_subseq_mem_tangentCone {n : ℕ} {X : SetGerm0 n} {S : Set (Cn n)}
    (hSX : SetGerm.ofSet S = X) {z : ℕ → Cn n} (hzS : ∀ ν, z ν ∈ S)
    (hz_ne : ∀ ν, z ν ≠ 0) (hz0 : Filter.Tendsto z Filter.atTop (nhds (0 : Cn n))) :
    ∃ (w₀ : Cn n) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun k => ((‖z (φ k)‖⁻¹ : ℝ) : ℂ) • z (φ k)) Filter.atTop (nhds w₀) ∧
      ‖w₀‖ = 1 ∧ w₀ ∈ tangentCone X := by
  let w : ℕ → Cn n := fun ν => ((‖z ν‖⁻¹ : ℝ) : ℂ) • z ν
  have hw_norm : ∀ ν, ‖w ν‖ = 1 := by
    intro ν
    have hpos : 0 < ‖z ν‖ := norm_pos_iff.mpr (hz_ne ν)
    simp [w, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hw_sphere : ∀ ν, w ν ∈ Metric.sphere (0 : Cn n) 1 := by
    intro ν
    rw [mem_sphere_zero_iff_norm]
    exact hw_norm ν
  obtain ⟨w₀, hw₀_sphere, φ, hφ_mono, hw_lim⟩ :=
    (isCompact_sphere (0 : Cn n) 1).tendsto_subseq hw_sphere
  have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_sphere
  have hw₀_cone : w₀ ∈ tangentCone X := by
    rw [← hSX, tangentCone_ofSet]
    exact ⟨z ∘ φ, fun k => ((‖z (φ k)‖⁻¹ : ℝ) : ℂ), fun k => hzS (φ k),
      hz0.comp hφ_mono.tendsto_atTop, hw_lim⟩
  exact ⟨w₀, φ, hφ_mono, hw_lim, hw₀_norm, hw₀_cone⟩

private lemma cn_eq_sum_e {n : ℕ} (z : Cn n) :
    z = ∑ j : Fin n, z j • (Cn.e j : Cn n) := by
  apply Cn.ext
  intro k
  change z k = (EuclideanSpace.proj (𝕜 := ℂ) k) (∑ j : Fin n, z j • (Cn.e j : Cn n))
  rw [map_sum, Finset.sum_eq_single k]
  · simp [Cn.e]
  · intro j _ hjk
    simp [Cn.e, hjk.symm]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private lemma continuous_eval_linear {Λ : Type*} [TopologicalSpace Λ] {n : ℕ}
    (f : Λ → (Cn n →ₗ[ℂ] ℂ)) (hf : ∀ z : Cn n, Continuous (fun a : Λ => f a z)) :
    Continuous (fun p : Λ × Cn n => f p.1 p.2) := by
  have heq : (fun p : Λ × Cn n => f p.1 p.2) =
      fun p : Λ × Cn n => ∑ j : Fin n, p.2 j * f p.1 (Cn.e j) := by
    funext p
    conv_lhs => rw [cn_eq_sum_e p.2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  exact ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp continuous_snd).mul
    ((hf (Cn.e j)).comp continuous_fst)

/-- [c87:aux:W6-cone] Scaling, union, and subspace properties of tangent cones together with the linear and moving-plane cone estimates. -/
theorem coneEstimate {n : ℕ} :
    (∀ (X : SetGerm0 n) (c : ℂ) (w : Cn n),
      w ∈ tangentCone X → c • w ∈ tangentCone X) ∧
    (∀ X₁ X₂ : SetGerm0 n,
      tangentCone (X₁ ⊔ X₂) = tangentCone X₁ ∪ tangentCone X₂) ∧
    (∀ (X : SetGerm0 n) (L : Submodule ℂ (Cn n)),
      tangentCone (X ⊓ SetGerm.ofSet (L : Set (Cn n))) ⊆
        tangentCone X ∩ (L : Set (Cn n))) ∧
    (∀ {X : SetGerm0 n} {S : Set (Cn n)}, SetGerm.ofSet S = X →
      ∀ (L : Submodule ℂ (Cn n)) {k : ℕ} (Q : Cn n →ₗ[ℂ] Cn k),
        LinearMap.ker Q = L →
        (L : Set (Cn n)) ∩ tangentCone X ⊆ {(0 : Cn n)} →
        ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
          (∀ z ∈ S ∩ Metric.ball (0 : Cn n) ρ, ‖z‖ ≤ C * ‖Q z‖) ∧
          S ∩ (L : Set (Cn n)) ∩ Metric.ball (0 : Cn n) ρ ⊆ {(0 : Cn n)} ∧
          ((0 : Cn n) ∈ S →
            S ∩ (L : Set (Cn n)) ∩ Metric.ball (0 : Cn n) ρ = {(0 : Cn n)})) ∧
    (∀ {Λ : Type*} [MetricSpace Λ] {s : ℕ}
        (ℓ : Λ → Fin s → (Cn n →ₗ[ℂ] ℂ)),
      (∀ (i : Fin s) (z : Cn n), Continuous (fun a : Λ => ℓ a i z)) →
      ∀ {X : SetGerm0 n} {S : Set (Cn n)}, SetGerm.ofSet S = X →
        ∀ a₀ : Λ,
          (let L := fun a : Λ => {z : Cn n | ∀ i : Fin s, ℓ a i z = 0}
           L a₀ ∩ tangentCone X ⊆ {(0 : Cn n)} →
           ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧
             ∀ a : Λ, dist a a₀ < σ →
               S ∩ L a ∩ Metric.ball (0 : Cn n) ρ ⊆ {(0 : Cn n)} ∧
               ((0 : Cn n) ∈ S →
                 S ∩ L a ∩ Metric.ball (0 : Cn n) ρ = {(0 : Cn n)}))) := by
  have step1 :
      (∀ (X : SetGerm0 n) (c : ℂ) (w : Cn n),
        w ∈ tangentCone X → c • w ∈ tangentCone X) ∧
      (∀ X₁ X₂ : SetGerm0 n,
        tangentCone (X₁ ⊔ X₂) = tangentCone X₁ ∪ tangentCone X₂) ∧
      (∀ (X : SetGerm0 n) (L : Submodule ℂ (Cn n)),
        tangentCone (X ⊓ SetGerm.ofSet (L : Set (Cn n))) ⊆
          tangentCone X ∩ (L : Set (Cn n))) :=
    ⟨fun _ c _ hw => smul_mem_tangentCone c hw,
      fun X₁ X₂ => tangentCone_sup X₁ X₂,
      fun X L => tangentCone_inf_submodule_subset X L⟩
  refine ⟨step1.1, step1.2.1, step1.2.2, ?_, ?_⟩
  · intro X S hSX L k Q hker hcone
    have hnorm : ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
        ∀ z ∈ S ∩ Metric.ball (0 : Cn n) ρ, ‖z‖ ≤ C * ‖Q z‖ := by
      by_contra hnot
      have step2 : ∃ z : ℕ → Cn n,
          ∀ ν : ℕ, z ν ∈ S ∧ z ν ≠ 0 ∧ ‖z ν‖ < 1 / ((ν : ℝ) + 1) ∧
            ((ν : ℝ) + 1) * ‖Q (z ν)‖ < ‖z ν‖ := by
        push Not at hnot
        have hν : ∀ ν : ℕ, ∃ z : Cn n,
            z ∈ S ∧ z ≠ 0 ∧ ‖z‖ < 1 / ((ν : ℝ) + 1) ∧ ((ν : ℝ) + 1) * ‖Q z‖ < ‖z‖ := by
          intro ν
          have hpos : (0 : ℝ) < (ν : ℝ) + 1 := by positivity
          have hinv : (0 : ℝ) < 1 / ((ν : ℝ) + 1) := by positivity
          obtain ⟨z, ⟨hzS, hzB⟩, hz_lt⟩ := hnot ((ν : ℝ) + 1) (1 / ((ν : ℝ) + 1)) hpos hinv
          have hzn_pos : 0 < ‖z‖ :=
            lt_of_le_of_lt (mul_nonneg hpos.le (norm_nonneg (Q z))) hz_lt
          exact ⟨z, hzS, norm_pos_iff.mp hzn_pos, mem_ball_zero_iff.mp hzB, hz_lt⟩
        exact ⟨fun ν => Classical.choose (hν ν), fun ν => Classical.choose_spec (hν ν)⟩
      obtain ⟨z, hz⟩ := step2
      let w : ℕ → Cn n := fun ν => ((‖z ν‖⁻¹ : ℝ) : ℂ) • z ν
      have step3 : ∃ (w₀ : Cn n) (φ : ℕ → ℕ),
          StrictMono φ ∧ Filter.Tendsto (w ∘ φ) Filter.atTop (nhds w₀) ∧
            ‖w₀‖ = 1 ∧ w₀ ∈ tangentCone X := by
        have hz0 : Filter.Tendsto z Filter.atTop (nhds (0 : Cn n)) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          exact squeeze_zero (fun ν => norm_nonneg (z ν))
            (fun ν => (hz ν).2.2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat
        exact unit_subseq_mem_tangentCone hSX (fun ν => (hz ν).1) (fun ν => (hz ν).2.1) hz0
      obtain ⟨w₀, φ, hφ, hw_lim, hw_norm, hw_cone⟩ := step3
      have step4 : Q w₀ = 0 := by
        have hQw_norm_lt : ∀ ν : ℕ, ‖Q (w ν)‖ < 1 / ((ν : ℝ) + 1) := by
          intro ν
          have hzn_pos : 0 < ‖z ν‖ := norm_pos_iff.mpr (hz ν).2.1
          have hν_pos : (0 : ℝ) < (ν : ℝ) + 1 := by positivity
          have hQ_smul : Q (w ν) = ((‖z ν‖⁻¹ : ℝ) : ℂ) • Q (z ν) := by
            dsimp [w]
            exact Q.map_smul _ _
          rw [hQ_smul, norm_smul]
          have hnorm_inv : ‖((‖z ν‖⁻¹ : ℝ) : ℂ)‖ = ‖z ν‖⁻¹ := by
            simp
          rw [hnorm_inv]
          have h1 : ‖z ν‖⁻¹ * (((ν : ℝ) + 1) * ‖Q (z ν)‖) < ‖z ν‖⁻¹ * ‖z ν‖ :=
            mul_lt_mul_of_pos_left (hz ν).2.2.2 (inv_pos.mpr hzn_pos)
          rw [inv_mul_cancel₀ hzn_pos.ne', mul_left_comm] at h1
          have h2 : ((ν : ℝ) + 1)⁻¹ * (((ν : ℝ) + 1) * (‖z ν‖⁻¹ * ‖Q (z ν)‖)) <
              ((ν : ℝ) + 1)⁻¹ * 1 :=
            mul_lt_mul_of_pos_left h1 (inv_pos.mpr hν_pos)
          rw [← mul_assoc, inv_mul_cancel₀ hν_pos.ne', one_mul, mul_one] at h2
          simpa [one_div] using h2
        have hQw0 : Filter.Tendsto (fun ν => Q (w ν)) Filter.atTop (nhds (0 : Cn k)) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          exact squeeze_zero (fun ν => norm_nonneg (Q (w ν)))
            (fun ν => (hQw_norm_lt ν).le) tendsto_one_div_add_atTop_nhds_zero_nat
        have hQw_sub0 : Filter.Tendsto (fun m => Q (w (φ m))) Filter.atTop (nhds (0 : Cn k)) :=
          hQw0.comp hφ.tendsto_atTop
        have hQw_sub_lim : Filter.Tendsto (fun m => Q (w (φ m))) Filter.atTop (nhds (Q w₀)) :=
          Q.continuous_of_finiteDimensional.continuousAt.tendsto.comp hw_lim
        exact tendsto_nhds_unique hQw_sub_lim hQw_sub0
      have hwL : w₀ ∈ (L : Set (Cn n)) := by
        rw [← hker, SetLike.mem_coe, LinearMap.mem_ker]
        exact step4
      have hw0 : w₀ = 0 := Set.mem_singleton_iff.mp (hcone ⟨hwL, hw_cone⟩)
      rw [hw0, norm_zero] at hw_norm
      norm_num at hw_norm
    obtain ⟨C, ρ, hC, hρ, hbound⟩ := hnorm
    refine ⟨C, ρ, hC, hρ, hbound, ?_, ?_⟩
    · intro z hz
      have hzS : z ∈ S := hz.1.1
      have hzL : z ∈ (L : Set (Cn n)) := hz.1.2
      have hzB : z ∈ Metric.ball (0 : Cn n) ρ := hz.2
      have hQz : Q z = 0 := by
        rw [← hker, SetLike.mem_coe, LinearMap.mem_ker] at hzL
        exact hzL
      have hle := hbound z ⟨hzS, hzB⟩
      rw [hQz, norm_zero, mul_zero] at hle
      exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm hle (norm_nonneg z)))
    · intro h0S
      apply Set.Subset.antisymm
      · intro z hz
        have hQz : Q z = 0 := by
          have hzL : z ∈ (L : Set (Cn n)) := hz.1.2
          rw [← hker, SetLike.mem_coe, LinearMap.mem_ker] at hzL
          exact hzL
        have hle := hbound z ⟨hz.1.1, hz.2⟩
        rw [hQz, norm_zero, mul_zero] at hle
        exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm hle (norm_nonneg z)))
      · intro z hz
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact ⟨⟨h0S, L.zero_mem⟩, Metric.mem_ball_self hρ⟩
  · intro Λ _ s ℓ hℓ X S hSX a₀ L hcone
    have hsub : ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧
        ∀ a : Λ, dist a a₀ < σ →
          S ∩ L a ∩ Metric.ball (0 : Cn n) ρ ⊆ {(0 : Cn n)} := by
      by_contra hnot
      have step5 : ∃ (a : ℕ → Λ) (w : ℕ → Cn n) (w₀ : Cn n) (φ : ℕ → ℕ),
          StrictMono φ ∧
          Filter.Tendsto a Filter.atTop (nhds a₀) ∧
          (∀ ν, ∀ i : Fin s, ℓ (a ν) i (w ν) = 0) ∧
          Filter.Tendsto (w ∘ φ) Filter.atTop (nhds w₀) ∧
          ‖w₀‖ = 1 ∧
          w₀ ∈ tangentCone X := by
        push Not at hnot
        have hν : ∀ ν : ℕ, ∃ (a : Λ) (z : Cn n),
            dist a a₀ < 1 / ((ν : ℝ) + 1) ∧ z ∈ S ∧ z ∈ L a ∧
              z ≠ 0 ∧ ‖z‖ < 1 / ((ν : ℝ) + 1) := by
          intro ν
          have hinv : (0 : ℝ) < 1 / ((ν : ℝ) + 1) := by positivity
          obtain ⟨a, ha_dist, ha_nsub⟩ := hnot (1 / ((ν : ℝ) + 1)) (1 / ((ν : ℝ) + 1)) hinv hinv
          obtain ⟨z, ⟨⟨hzS, hzL⟩, hzB⟩, hz_nmem⟩ := Set.not_subset.mp ha_nsub
          have hzne : z ≠ 0 := fun h => hz_nmem (Set.mem_singleton_iff.mpr h)
          exact ⟨a, z, ha_dist, hzS, hzL, hzne, mem_ball_zero_iff.mp hzB⟩
        let a : ℕ → Λ := fun ν => Classical.choose (hν ν)
        let z : ℕ → Cn n := fun ν => Classical.choose (Classical.choose_spec (hν ν))
        have haz : ∀ ν : ℕ,
            dist (a ν) a₀ < 1 / ((ν : ℝ) + 1) ∧ z ν ∈ S ∧ z ν ∈ L (a ν) ∧
              z ν ≠ 0 ∧ ‖z ν‖ < 1 / ((ν : ℝ) + 1) :=
          fun ν => Classical.choose_spec (Classical.choose_spec (hν ν))
        have ha_lim : Filter.Tendsto a Filter.atTop (nhds a₀) := by
          rw [tendsto_iff_dist_tendsto_zero]
          exact squeeze_zero (fun ν => dist_nonneg)
            (fun ν => (haz ν).1.le) tendsto_one_div_add_atTop_nhds_zero_nat
        have hz0 : Filter.Tendsto z Filter.atTop (nhds (0 : Cn n)) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          exact squeeze_zero (fun ν => norm_nonneg (z ν))
            (fun ν => (haz ν).2.2.2.2.le) tendsto_one_div_add_atTop_nhds_zero_nat
        let w : ℕ → Cn n := fun ν => ((‖z ν‖⁻¹ : ℝ) : ℂ) • z ν
        have hℓw : ∀ ν, ∀ i : Fin s, ℓ (a ν) i (w ν) = 0 := by
          intro ν i
          change ℓ (a ν) i (((‖z ν‖⁻¹ : ℝ) : ℂ) • z ν) = 0
          rw [LinearMap.map_smul, (haz ν).2.2.1 i, smul_zero]
        obtain ⟨w₀, φ, hφ, hw_lim, hw_norm, hw_cone⟩ :=
          unit_subseq_mem_tangentCone hSX (fun ν => (haz ν).2.1) (fun ν => (haz ν).2.2.2.1) hz0
        exact ⟨a, w, w₀, φ, hφ, ha_lim, hℓw, hw_lim, hw_norm, hw_cone⟩
      obtain ⟨a, w, w₀, φ, hφ, ha_lim, hℓw, hw_lim, hw_norm, hw_cone⟩ := step5
      have step6 : w₀ ∈ L a₀ := by
        intro i
        have hcont : Continuous (fun p : Λ × Cn n => ℓ p.1 i p.2) :=
          continuous_eval_linear (fun a => ℓ a i) (hℓ i)
        have hpair : Filter.Tendsto (fun m => (a (φ m), w (φ m))) Filter.atTop (nhds (a₀, w₀)) :=
          (ha_lim.comp hφ.tendsto_atTop).prodMk_nhds hw_lim
        have hlim : Filter.Tendsto (fun m => ℓ (a (φ m)) i (w (φ m))) Filter.atTop
            (nhds (ℓ a₀ i w₀)) :=
          hcont.continuousAt.tendsto.comp hpair
        have hzero : Filter.Tendsto (fun m => ℓ (a (φ m)) i (w (φ m))) Filter.atTop (nhds (0 : ℂ)) :=
          tendsto_const_nhds.congr (fun m => (hℓw (φ m) i).symm)
        exact tendsto_nhds_unique hlim hzero
      have hw0 : w₀ = 0 := Set.mem_singleton_iff.mp (hcone ⟨step6, hw_cone⟩)
      rw [hw0, norm_zero] at hw_norm
      norm_num at hw_norm
    obtain ⟨σ, ρ, hσ, hρ, hsub⟩ := hsub
    refine ⟨σ, ρ, hσ, hρ, fun a ha => ⟨hsub a ha, fun h0S => ?_⟩⟩
    apply Set.Subset.antisymm (hsub a ha)
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact ⟨⟨h0S, fun i => (ℓ a i).map_zero⟩, Metric.mem_ball_self hρ⟩

end Catlin.C87.W6
