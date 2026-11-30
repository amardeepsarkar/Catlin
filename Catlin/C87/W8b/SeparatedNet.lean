import Catlin.C87.W8a.Setting
import Catlin.Cited.LebesgueBalls

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W8

/-- [c87:aux:W8-cover] Existence of a finite `σ`-separated net in `S ⊆ B_R(z₀)` covering `closure S` at radius `σ` with uniform ball-overlap bound `((2 ρ_out + σ) / σ)^{2n}`. -/
theorem separatedNet {n : ℕ} {z₀ : Cn n} {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {S : Set (Cn n)} (hS : S ⊆ Metric.ball z₀ R) :
    ∃ (N : ℕ) (a : Fin N → Cn n),
      (S = ∅ → N = 0) ∧
      (∀ i : Fin N, a i ∈ S) ∧
      (∀ i j : Fin N, i ≠ j → σ ≤ ‖a i - a j‖) ∧
      (∀ b ∈ closure S, ∃ i : Fin N, ‖b - a i‖ ≤ σ) ∧
      (∀ {ρ_out : ℝ}, 0 < ρ_out → ∀ z : Cn n,
        (((Finset.univ : Finset (Fin N)).filter (fun i => ‖z - a i‖ < ρ_out)).card : ℝ) ≤
          ((2 * ρ_out + σ) / σ) ^ (2 * n)) := by
  have step1 :
      ∀ {ι : Type} (s : Finset ι) (c : ι → Cn n) (z : Cn n) {τ : ℝ}, 0 < τ →
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → σ ≤ ‖c i - c j‖) →
        (∀ i ∈ s, Metric.ball (c i) (σ / 2) ⊆ Metric.ball z τ) →
        (s.card : ℝ) * (σ / 2) ^ (2 * n) ≤ τ ^ (2 * n) := by
    intro ι s c z τ hτ hsep hsub
    have hdisj : (s : Set ι).PairwiseDisjoint fun i => Metric.ball (c i) (σ / 2) := by
      intro i hi j hj hij
      refine Set.disjoint_left.mpr fun w hwi hwj => ?_
      rw [Metric.mem_ball, dist_eq_norm] at hwi hwj
      have hle : σ ≤ ‖c i - c j‖ := hsep i hi j hj hij
      have htri : ‖c i - c j‖ ≤ ‖w - c i‖ + ‖w - c j‖ := by
        calc ‖c i - c j‖ = ‖(c i - w) + (w - c j)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖c i - w‖ + ‖w - c j‖ := norm_add_le _ _
          _ = ‖w - c i‖ + ‖w - c j‖ := by rw [norm_sub_rev (c i) w]
      linarith
    have hcard := Catlin.Cited.lebesgueBalls_card_le_of_disjoint_balls_subset
      s c z (half_pos hσ) hτ hdisj hsub
    rwa [div_pow, le_div_iff₀ (pow_pos (half_pos hσ) _)] at hcard
  have step2 :
      ∃ F₀ : Finset (Cn n),
        (∀ x ∈ F₀, x ∈ S) ∧
        (∀ x ∈ F₀, ∀ y ∈ F₀, x ≠ y → σ ≤ ‖x - y‖) ∧
        (∀ F : Finset (Cn n),
          (∀ x ∈ F, x ∈ S) →
          (∀ x ∈ F, ∀ y ∈ F, x ≠ y → σ ≤ ‖x - y‖) →
          F.card ≤ F₀.card) := by
    have hbound : ∀ F : Finset (Cn n),
        (∀ x ∈ F, x ∈ S) →
        (∀ x ∈ F, ∀ y ∈ F, x ≠ y → σ ≤ ‖x - y‖) →
        (F.card : ℝ) ≤ ((2 * R + σ) / σ) ^ (2 * n) := by
      intro F hFS hFsep
      have hτ : 0 < R + σ / 2 := by linarith
      have hsub : ∀ x ∈ F, Metric.ball x (σ / 2) ⊆ Metric.ball z₀ (R + σ / 2) := by
        intro x hx w hw
        have hxR : dist x z₀ < R := Metric.mem_ball.mp (hS (hFS x hx))
        rw [Metric.mem_ball] at hw ⊢
        linarith [dist_triangle w x z₀]
      have hmul := step1 F id z₀ hτ hFsep hsub
      have hle : (F.card : ℝ) ≤ ((R + σ / 2) / (σ / 2)) ^ (2 * n) := by
        rw [div_pow, le_div_iff₀ (pow_pos (half_pos hσ) _)]
        exact hmul
      have hratio : (R + σ / 2) / (σ / 2) = (2 * R + σ) / σ := by
        field_simp [hσ.ne']
      rwa [hratio] at hle
    classical
    let M : ℕ := ⌊((2 * R + σ) / σ) ^ (2 * n)⌋₊
    let P : ℕ → Prop := fun k =>
      ∃ F : Finset (Cn n),
        (∀ x ∈ F, x ∈ S) ∧
        (∀ x ∈ F, ∀ y ∈ F, x ≠ y → σ ≤ ‖x - y‖) ∧
        F.card = k
    have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
    let N₀ := Nat.findGreatest P M
    have hPN : P N₀ := Nat.findGreatest_spec (Nat.zero_le M) hP0
    obtain ⟨F₀, hF₀S, hF₀sep, hF₀card⟩ := hPN
    refine ⟨F₀, hF₀S, hF₀sep, ?_⟩
    intro F hFS hFsep
    rw [hF₀card]
    exact Nat.le_findGreatest (Nat.le_floor (hbound F hFS hFsep)) ⟨F, hFS, hFsep, rfl⟩
  obtain ⟨F₀, hF₀S, hF₀sep, hF₀max⟩ := step2
  let N : ℕ := F₀.card
  let e : F₀ ≃ Fin N := F₀.equivFinOfCardEq rfl
  let a : Fin N → Cn n := fun i => (e.symm i).1
  have ha_mem : ∀ i : Fin N, a i ∈ F₀ := fun i => (e.symm i).2
  have ha_inj : Function.Injective a := fun i j hij => e.symm.injective (Subtype.ext hij)
  have step3_S : ∀ p ∈ S, ∃ i : Fin N, ‖p - a i‖ < σ := by
    intro p hpS
    by_contra hno
    push Not at hno
    have hp_not_mem : p ∉ F₀ := by
      intro hpF
      have hlt : σ ≤ ‖p - a (e ⟨p, hpF⟩)‖ := hno (e ⟨p, hpF⟩)
      have haeq : a (e ⟨p, hpF⟩) = p := by
        dsimp [a]
        simp
      rw [haeq, sub_self, norm_zero] at hlt
      linarith
    have hF1S : ∀ x ∈ insert p F₀, x ∈ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact hpS
      · exact hF₀S x hxF
    have hF1sep : ∀ x ∈ insert p F₀, ∀ y ∈ insert p F₀, x ≠ y → σ ≤ ‖x - y‖ := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxF <;>
        rcases Finset.mem_insert.mp hy with rfl | hyF
      · exact (hxy rfl).elim
      · have h := hno (e ⟨y, hyF⟩)
        dsimp [a] at h
        simpa using h
      · have h := hno (e ⟨x, hxF⟩)
        dsimp [a] at h
        simp only [Equiv.symm_apply_apply] at h
        simpa [norm_sub_rev] using h
      · exact hF₀sep x hxF y hyF hxy
    have hle := hF₀max (insert p F₀) hF1S hF1sep
    rw [Finset.card_insert_of_notMem hp_not_mem] at hle
    omega
  have step3 : ∀ b ∈ closure S, ∃ i : Fin N, ‖b - a i‖ ≤ σ := by
    intro b hb
    have hS_ne : ∃ p, p ∈ S := by
      obtain ⟨p, hp, _⟩ := Metric.mem_closure_iff.mp hb 1 one_pos
      exact ⟨p, hp⟩
    have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := by
      obtain ⟨p, hpS⟩ := hS_ne
      obtain ⟨i, _⟩ := step3_S p hpS
      exact ⟨i, Finset.mem_univ i⟩
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin N)) (fun i => ‖b - a i‖) hN_ne
    refine ⟨i₀, ?_⟩
    refine _root_.le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨p, hpS, hbp⟩ := Metric.mem_closure_iff.mp hb ε hε
    obtain ⟨i, hpi⟩ := step3_S p hpS
    have h1 : ‖b - a i₀‖ ≤ ‖b - a i‖ := hi₀_min i (Finset.mem_univ i)
    have h2 : ‖b - a i‖ ≤ ‖b - p‖ + ‖p - a i‖ := by
      calc ‖b - a i‖ = ‖(b - p) + (p - a i)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖b - p‖ + ‖p - a i‖ := norm_add_le _ _
    rw [dist_eq_norm] at hbp
    linarith
  have step4 :
      ∀ {ρ_out : ℝ}, 0 < ρ_out → ∀ z : Cn n,
        (((Finset.univ : Finset (Fin N)).filter (fun i => ‖z - a i‖ < ρ_out)).card : ℝ) ≤
          ((2 * ρ_out + σ) / σ) ^ (2 * n) := by
    intro ρ_out hρ_out z
    let s := (Finset.univ : Finset (Fin N)).filter (fun i => ‖z - a i‖ < ρ_out)
    have hτ : 0 < ρ_out + σ / 2 := by linarith
    have hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → σ ≤ ‖a i - a j‖ := by
      intro i _ j _ hij
      exact hF₀sep (a i) (ha_mem i) (a j) (ha_mem j) (fun heq => hij (ha_inj heq))
    have hsub : ∀ i ∈ s, Metric.ball (a i) (σ / 2) ⊆ Metric.ball z (ρ_out + σ / 2) := by
      intro i hi w hw
      have hi_lt : ‖z - a i‖ < ρ_out := (Finset.mem_filter.mp hi).2
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      calc ‖w - z‖ = ‖(w - a i) + (a i - z)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w - a i‖ + ‖a i - z‖ := norm_add_le _ _
        _ = ‖w - a i‖ + ‖z - a i‖ := by rw [norm_sub_rev (a i) z]
        _ < σ / 2 + ρ_out := add_lt_add hw hi_lt
        _ = ρ_out + σ / 2 := add_comm _ _
    have hmul := step1 s a z hτ hsep hsub
    have hle : (s.card : ℝ) ≤ ((ρ_out + σ / 2) / (σ / 2)) ^ (2 * n) := by
      rw [div_pow, le_div_iff₀ (pow_pos (half_pos hσ) _)]
      exact hmul
    have hratio : (ρ_out + σ / 2) / (σ / 2) = (2 * ρ_out + σ) / σ := by
      field_simp [hσ.ne']
    rwa [hratio] at hle
  refine ⟨N, a, ?_, ?_, ?_, step3, step4⟩
  · intro hS_empty
    by_contra hN
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hN)
    have hxS : x ∈ S := hF₀S x hx
    rw [hS_empty] at hxS
    exact hxS
  · exact fun i => hF₀S (a i) (ha_mem i)
  · exact fun i j hij => hF₀sep (a i) (ha_mem i) (a j) (ha_mem j) (fun heq => hij (ha_inj heq))

end Catlin.C87.W8
