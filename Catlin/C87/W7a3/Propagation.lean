import Catlin.C87.W7a3.EpsSixTwo
import Catlin.C87.W7a3.Prop62
import Catlin.C87.W7a3.LeviFields
import Catlin.C87.W7a3.ListAmplitude
import Catlin.C87.W7a1.FirstEntry
import Catlin.C87.W7a1.NonLeviWeights

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C87

private noncomputable def prop62K (n N : ℕ) (c_tau c_viii K₁ K₂ : ℝ) : ℝ :=
  if h : 0 < c_tau ∧ c_tau ≤ 1 ∧ 0 < c_viii ∧ c_viii ≤ 1 ∧ 1 ≤ K₁ ∧ 1 ≤ K₂ then
    Classical.choose (Prop62 n N h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  else 0

private theorem prop62K_nonneg (n N : ℕ) (c_tau c_viii K₁ K₂ : ℝ) :
    0 ≤ prop62K n N c_tau c_viii K₁ K₂ := by
  unfold prop62K
  split_ifs with h
  · exact (Classical.choose_spec
      (Prop62 n N h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).1
  · exact le_rfl

private theorem prop62K_spec {n N : ℕ} {c_tau c_viii K₁ K₂ : ℝ}
    (hc_tau_pos : 0 < c_tau) (hc_tau_le : c_tau ≤ 1)
    (hc_viii_pos : 0 < c_viii) (hc_viii_le : c_viii ≤ 1)
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) :
    ∀ {S : StandingData n} {B : BoundDatum} {p v : ℕ} (D : ScaleData S B p v),
      D.c_tau = c_tau → B.c_viii = c_viii →
      ∀ {η : ℕ}, p + 1 ≤ η → (hη_le : η ≤ min v (n - 1)) →
      ∀ {K_r : ℝ}, 1 ≤ K_r →
        (cplx D.r1 ∈ ScaledJet D.d (N + 2) D.ε K₁ ∩ ScaledJet D.d 2 D.ε K_r ∧
          ∀ m : Fin n, p + 1 ≤ m.val → m.val < η →
            cplx (D.rSys m) ∈ ScaledJet D.d (N + 1) (D.d m) K₁) →
        (∀ (j l : Fin n), 1 ≤ j.val → j.val ≤ p →
          (D.L j).coeff l ∈ ScaledJet D.d N (D.d l / Real.rpow D.ε (1 / 2)) K₁) →
        ∀ (L : VField n) {U : Set (Cn n)},
          IsOpen U → (0 : Cn n) ∈ U →
          (∀ l : Fin n, ContDiffOn ℝ ∞ (L.coeff l) U) →
          (∀ z ∈ U, L.apply (cplx D.r1) z = 0) →
          (∀ m : Fin n, p + 1 ≤ m.val → m.val < η →
            ∀ z ∈ U, L.apply (cplx (D.rSys m)) z = 0) →
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ z ∈ U,
              CVField.ddbar (cplx D.r1) (CVField.ofHol L) (CVField.ofBar (D.L j)) z = 0) →
          (∀ (l : Fin n) (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ N →
            ‖wirt α β (L.coeff l) 0‖ ≤ K₂) →
          (p + 2 ≤ η →
            D.ε ≤ epsSixTwo n S.T D.c_tau B.c_viii K_r (B.C 0) (B.derivBoundMax n 2)) →
          ∀ l : Fin n,
            L.coeff l ∈
              ScaledJet D.d N (D.d l / D.d ⟨η, by have := S.one_le_n; omega⟩)
                (prop62K n N c_tau c_viii K₁ K₂) := by
  have hcond : 0 < c_tau ∧ c_tau ≤ 1 ∧ 0 < c_viii ∧ c_viii ≤ 1 ∧ 1 ≤ K₁ ∧ 1 ≤ K₂ :=
    ⟨hc_tau_pos, hc_tau_le, hc_viii_pos, hc_viii_le, hK₁, hK₂⟩
  have hdef : prop62K n N c_tau c_viii K₁ K₂ =
      Classical.choose (Prop62 n N hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
        hcond.2.2.2.2.1 hcond.2.2.2.2.2) := by
    unfold prop62K
    split_ifs
    rfl
  rw [hdef]
  intro S B p v D
  exact (Classical.choose_spec
    (Prop62 n N hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2.1 hcond.2.2.2.2.2)).2 D

private theorem word_map_prod_eq_finset_prod {n : ℕ} (g : Fin n → ℝ) (w : C84.Word n) :
    (w.map fun x => g x.1).prod = ∏ μ : Fin n, g μ ^ C84.Word.countIdx w μ := by
  induction w with
  | nil =>
    simp [C84.Word.countIdx]
  | cons x xs ih =>
    simp only [_root_.List.map_cons, _root_.List.prod_cons, ih]
    have hcnt : ∀ μ : Fin n,
        C84.Word.countIdx (x :: xs) μ =
          (if μ = x.1 then 1 else 0) + C84.Word.countIdx xs μ := by
      intro μ
      by_cases hμ : μ = x.1
      · subst hμ
        simp [C84.Word.countIdx, add_comm]
      · have hne : x.1 ≠ μ := Ne.symm hμ
        simp [C84.Word.countIdx, hμ, hne]
    simp_rw [hcnt, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single x.1]
    · simp
    · intro μ _ hμ
      simp [hμ]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x.1))

private theorem finset_prod_rpow_pos {ι : Type*} (s : Finset ι) {ε : ℝ} (hε : 0 < ε)
    (g : ι → ℝ) :
    (∏ i ∈ s, Real.rpow ε (g i)) = Real.rpow ε (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change (1 : ℝ) = ε ^ (0 : ℝ)
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    exact (Real.rpow_add hε (g a) (∑ i ∈ s, g i)).symm

private noncomputable def cstarFn (C : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.Iic N).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le N)⟩ C

private theorem cstarFn_congr {C₁ C₂ : ℕ → ℝ} {N : ℕ}
    (h : ∀ k : ℕ, k ≤ N → C₁ k = C₂ k) :
    cstarFn C₁ N = cstarFn C₂ N := by
  unfold cstarFn
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [h k (Finset.mem_Iic.mp hk)]
    exact Finset.le_sup' C₂ hk
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [← h k (Finset.mem_Iic.mp hk)]
    exact Finset.le_sup' C₁ hk

private noncomputable def leviK (n N : ℕ) (c_tau CstarN K1_succ : ℝ) : ℝ :=
  let Krec : ℕ → ℝ := fun m =>
    Nat.rec (1 / (1 : ℝ)) (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K1_succ * prev / (1 : ℝ))) m
  max 0 ((c_tau)⁻¹ * CstarN * max 1 ((n : ℝ) * (4 : ℝ) ^ N * Krec N * K1_succ))

private theorem leviK_nonneg (n N : ℕ) (c_tau CstarN K1_succ : ℝ) :
    0 ≤ leviK n N c_tau CstarN K1_succ :=
  le_max_left 0 _

private noncomputable def propStepK (n T : ℕ) (c_tau c_viii : ℝ) (C K₁ : ℕ → ℝ) :
    ℕ → ℕ → ℝ
  | 0, N => max 1 (max (K₁ N) (leviK n N c_tau (cstarFn C N) (K₁ (N + 1))))
  | s + 1, N =>
    let prev := propStepK n T c_tau c_viii C K₁ s
    let K1_arg := max (K₁ (N + T + 2)) (max (prev (N + T + 1)) (prev (N + T)))
    let K2_arg := max 1 (cstarFn C (N + T))
    let K3 := prop62K n (N + T) c_tau c_viii K1_arg K2_arg
    let K_X := max (prev (N + T)) K3
    let K_f := max 0 (K₁ (N + T + 2))
    let K_list :=
      ((max 1 (n : ℝ)) * (2 : ℝ) ^ (N + T) * K_X) ^ T *
        (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ (N + T) * K_f * K_X ^ 2)
    max (prev N) (max K3 K_list)

private theorem one_le_propStepK (n T : ℕ) (c_tau c_viii : ℝ) (C K₁ : ℕ → ℝ) :
    ∀ s N : ℕ, 1 ≤ propStepK n T c_tau c_viii C K₁ s N := by
  intro s
  induction s with
  | zero =>
    intro N
    exact le_max_left 1 _
  | succ s ih =>
    intro N
    exact (ih N).trans (le_max_left _ _)

private theorem propStepK_nonneg (n T : ℕ) (c_tau c_viii : ℝ) (C K₁ : ℕ → ℝ) (s N : ℕ) :
    0 ≤ propStepK n T c_tau c_viii C K₁ s N :=
  le_trans zero_le_one (one_le_propStepK n T c_tau c_viii C K₁ s N)

private theorem propStepK_mono_step (n T : ℕ) (c_tau c_viii : ℝ) (C K₁ : ℕ → ℝ) :
    ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → ∀ (N : ℕ),
      propStepK n T c_tau c_viii C K₁ s₁ N ≤ propStepK n T c_tau c_viii C K₁ s₂ N := by
  intro s₁ s₂ hs N
  induction hs with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

private theorem propStepK_congr (n T : ℕ) (c_tau c_viii : ℝ) {C₁ C₂ K₁ K₂ : ℕ → ℝ} :
    ∀ s N : ℕ,
      (∀ k : ℕ, k ≤ N + s * (T + 2) + 1 → C₁ k = C₂ k ∧ K₁ k = K₂ k) →
      propStepK n T c_tau c_viii C₁ K₁ s N = propStepK n T c_tau c_viii C₂ K₂ s N := by
  intro s
  induction s with
  | zero =>
    intro N h
    simp only [propStepK]
    have hKN : K₁ N = K₂ N := (h N (by omega)).2
    have hKN1 : K₁ (N + 1) = K₂ (N + 1) := (h (N + 1) (by omega)).2
    have hCN : cstarFn C₁ N = cstarFn C₂ N :=
      cstarFn_congr fun k hk => (h k (by omega)).1
    rw [hKN, hKN1, hCN]
  | succ s ih =>
    intro N h
    have hprevN : propStepK n T c_tau c_viii C₁ K₁ s N =
        propStepK n T c_tau c_viii C₂ K₂ s N := by
      refine ih N fun k hk => h k ?_
      have hle : s * (T + 2) ≤ (s + 1) * (T + 2) := Nat.mul_le_mul_right _ (Nat.le_succ s)
      omega
    have hprevNT : propStepK n T c_tau c_viii C₁ K₁ s (N + T) =
        propStepK n T c_tau c_viii C₂ K₂ s (N + T) := by
      refine ih (N + T) fun k hk => h k ?_
      have heq : (s + 1) * (T + 2) = s * (T + 2) + (T + 2) := Nat.succ_mul s (T + 2)
      omega
    have hprevNT1 : propStepK n T c_tau c_viii C₁ K₁ s (N + T + 1) =
        propStepK n T c_tau c_viii C₂ K₂ s (N + T + 1) := by
      refine ih (N + T + 1) fun k hk => h k ?_
      have heq : (s + 1) * (T + 2) = s * (T + 2) + (T + 2) := Nat.succ_mul s (T + 2)
      omega
    have hCNT : cstarFn C₁ (N + T) = cstarFn C₂ (N + T) := by
      refine cstarFn_congr fun k hk => (h k ?_).1
      have heq : (s + 1) * (T + 2) = s * (T + 2) + (T + 2) := Nat.succ_mul s (T + 2)
      omega
    have hKNT2 : K₁ (N + T + 2) = K₂ (N + T + 2) := by
      refine (h (N + T + 2) ?_).2
      have heq : (s + 1) * (T + 2) = s * (T + 2) + (T + 2) := Nat.succ_mul s (T + 2)
      omega
    simp only [propStepK]
    rw [hprevN, hprevNT, hprevNT1, hCNT, hKNT2]

private noncomputable def kPrFn (n T : ℕ) (c_tau c_viii : ℝ) (C K₁ : ℕ → ℝ) (N : ℕ) : ℝ :=
  if n = 0 then 0 else propStepK n T c_tau c_viii C K₁ (n - 1) N

/-- [c87:aux:W7a-propagation] Inductive propagation of scaled origin jet bounds from `r_1 ∈ 𝓙^N_d(ε; K^{(1)}_N)` to all active functions `r_i ∈ 𝓙^N_d(d_i; K^{pr}_N)` and vector field coefficients `a^i_l ∈ 𝓙^N_d(d_l / d_i; K^{pr}_N)`. -/
theorem propagation :
    ∃ K_pr : ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ,
      (∀ n T c_tau c_viii C K₁ N, 0 ≤ K_pr n T c_tau c_viii C K₁ N) ∧
      (∀ (n T N : ℕ) (c_tau c_viii : ℝ) {C₁ C₂ K₁ K₂ : ℕ → ℝ},
        (∀ k : ℕ, k ≤ N + n * (T + 2) → C₁ k = C₂ k ∧ K₁ k = K₂ k) →
        K_pr n T c_tau c_viii C₁ K₁ N = K_pr n T c_tau c_viii C₂ K₂ N) ∧
      ∀ ⦃n : ℕ⦄ {S : StandingData n} {B : BoundDatum} {p v : ℕ}
        (D : ScaleData S B p v) {K₁ : ℕ → ℝ},
        Monotone K₁ →
        (∀ N : ℕ, 1 ≤ K₁ N) →
        (∀ N : ℕ, cplx D.r1 ∈ ScaledJet D.d N D.ε (K₁ N)) →
        (p + 2 ≤ v →
          D.ε ≤ epsSixTwo n S.T D.c_tau B.c_viii (K₁ 2) (B.C 0) (B.derivBoundMax n 2)) →
        ∀ N : ℕ,
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            cplx (D.rSys i) ∈
              ScaledJet D.d N (D.d i) (K_pr n S.T D.c_tau B.c_viii B.C K₁ N)) ∧
          (∀ (i l : Fin n), 1 ≤ i.val → i.val < v →
            (D.L i).coeff l ∈
              ScaledJet D.d N (D.d l / D.d i) (K_pr n S.T D.c_tau B.c_viii B.C K₁ N)) := by
  refine ⟨kPrFn, ?_, ?_, ?_⟩
  · intro n T c_tau c_viii C K₁ N
    unfold kPrFn
    split_ifs
    · exact le_rfl
    · exact propStepK_nonneg n T c_tau c_viii C K₁ (n - 1) N
  · intro n T N c_tau c_viii C₁ C₂ K₁ K₂ h
    unfold kPrFn
    split_ifs with hn
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      change propStepK (m + 1) T c_tau c_viii C₁ K₁ m N =
        propStepK (m + 1) T c_tau c_viii C₂ K₂ m N
      refine propStepK_congr (m + 1) T c_tau c_viii m N fun k hk => h k ?_
      have heq : (m + 1) * (T + 2) = m * (T + 2) + (T + 2) := Nat.succ_mul m (T + 2)
      rw [heq]
      omega
  · intro n S B p v D K₁ hK1_mono hK1_ge1 hr1 hH4
    let P : ℕ → Prop := fun s =>
      p + 1 + s ≤ v →
        ∀ M : ℕ,
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < p + 1 + s)) →
            cplx (D.rSys i) ∈
              ScaledJet D.d M (D.d i) (propStepK n S.T D.c_tau B.c_viii B.C K₁ s M)) ∧
          (∀ (i l : Fin n), 1 ≤ i.val → i.val < p + 1 + s →
            (D.L i).coeff l ∈
              ScaledJet D.d M (D.d l / D.d i) (propStepK n S.T D.c_tau B.c_viii B.C K₁ s M))
    -- Step 1: Base `η = p + 1` (`s = 0`).
    have step1 : P 0 := by
      intro _ N
      refine ⟨fun i hi => ?_, fun i l hi1 hip => ?_⟩
      · have hi0 : i.val = 0 := by omega
        have hi_eq : i = ⟨0, S.n_pos⟩ := Fin.ext hi0
        rw [hi_eq]
        change cplx D.r1 ∈
          ScaledJet D.d N (D.d ⟨0, S.n_pos⟩) (propStepK n S.T D.c_tau B.c_viii B.C K₁ 0 N)
        rw [D.d_zero]
        have hK_le : K₁ N ≤ propStepK n S.T D.c_tau B.c_viii B.C K₁ 0 N :=
          (le_max_left _ _).trans (le_max_right 1 _)
        exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
          (le_trans zero_le_one (hK1_ge1 N)) D.ε_pos.le le_rfl hK_le (hr1 N)
      · have hip' : i.val ≤ p := by omega
        by_cases hp : 1 ≤ p
        · have hlf := leviFields D hp N (hr1 (N + 1)) i l hi1 hip'
          rw [← D.d_levi hi1 hip'] at hlf
          have hlf_le :
              (D.c_tau)⁻¹ * B.Cstar N *
                  max 1 ((n : ℝ) * (4 : ℝ) ^ N *
                    Nat.rec (1 / (1 : ℝ))
                      (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K₁ (N + 1) * prev / (1 : ℝ))) N *
                    K₁ (N + 1)) ≤
                propStepK n S.T D.c_tau B.c_viii B.C K₁ 0 N := by
            have h1 :
                (D.c_tau)⁻¹ * B.Cstar N *
                    max 1 ((n : ℝ) * (4 : ℝ) ^ N *
                      Nat.rec (1 / (1 : ℝ))
                        (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K₁ (N + 1) * prev / (1 : ℝ))) N *
                      K₁ (N + 1)) ≤
                  leviK n N D.c_tau (cstarFn B.C N) (K₁ (N + 1)) :=
              le_max_right 0 _
            have h2 : leviK n N D.c_tau (cstarFn B.C N) (K₁ (N + 1)) ≤
                propStepK n S.T D.c_tau B.c_viii B.C K₁ 0 N :=
              (le_max_right _ _).trans (le_max_right 1 _)
            exact h1.trans h2
          have hlf_nn :
              0 ≤ (D.c_tau)⁻¹ * B.Cstar N *
                max 1 ((n : ℝ) * (4 : ℝ) ^ N *
                  Nat.rec (1 / (1 : ℝ))
                    (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K₁ (N + 1) * prev / (1 : ℝ))) N *
                  K₁ (N + 1)) := by
            have hc_nn : 0 ≤ (D.c_tau)⁻¹ := inv_nonneg.mpr D.c_tau_pos.le
            have hC_nn : 0 ≤ B.Cstar N := B.Cstar_nonneg N
            have hmax_nn :
                0 ≤ max 1 ((n : ℝ) * (4 : ℝ) ^ N *
                  Nat.rec (1 / (1 : ℝ))
                    (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K₁ (N + 1) * prev / (1 : ℝ))) N *
                  K₁ (N + 1)) :=
              le_trans zero_le_one (le_max_left 1 _)
            exact mul_nonneg (mul_nonneg hc_nn hC_nn) hmax_nn
          exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl hlf_nn
            (div_nonneg (D.d_nonneg l) (D.d_nonneg i)) le_rfl hlf_le hlf
        · omega
    -- Steps 2–4: Inductive step `η → η + 1` (`s → s + 1`).
    have step_ind : ∀ s : ℕ, P s → P (s + 1) := by
      intro s ih hs1 N
      let η : ℕ := p + 1 + s
      have hη_ge : p + 1 ≤ η := by dsimp [η]; omega
      have h1_le_η : 1 ≤ η := by dsimp [η]; omega
      have hη_lt_v : η < v := by dsimp [η]; omega
      have hη_lt_n : η < n := lt_of_lt_of_le hη_lt_v D.hvn
      have ih_s := ih (by dsimp [η] at hη_lt_v; omega)
      have step2 :
          let prev := propStepK n S.T D.c_tau B.c_viii B.C K₁ s
          let K1_arg := max (K₁ (N + S.T + 2)) (max (prev (N + S.T + 1)) (prev (N + S.T)))
          let K2_arg := max 1 (cstarFn B.C (N + S.T))
          let K3 := prop62K n (N + S.T) D.c_tau B.c_viii K1_arg K2_arg
          ∀ l : Fin n,
            (D.L ⟨η, hη_lt_n⟩).coeff l ∈
              ScaledJet D.d (N + S.T) (D.d l / D.d ⟨η, hη_lt_n⟩) K3 := by
        intro prev K1_arg K2_arg K3
        have hK1_arg : 1 ≤ K1_arg := (hK1_ge1 (N + S.T + 2)).trans (le_max_left _ _)
        have hK2_arg : 1 ≤ K2_arg := le_max_left 1 _
        have hη_le : η ≤ min v (n - 1) := by
          have := D.hvn
          exact le_min hη_lt_v.le (by omega)
        have hr1_seed :
            cplx D.r1 ∈ ScaledJet D.d (N + S.T + 2) D.ε K1_arg ∩ ScaledJet D.d 2 D.ε (K₁ 2) := by
          refine ⟨?_, hr1 2⟩
          exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
            (le_trans zero_le_one (hK1_ge1 _)) D.ε_pos.le le_rfl
            (le_max_left _ _) (hr1 (N + S.T + 2))
        have hrm_seed : ∀ m : Fin n, p + 1 ≤ m.val → m.val < η →
            cplx (D.rSys m) ∈ ScaledJet D.d (N + S.T + 1) (D.d m) K1_arg := by
          intro m hm1 hmη
          have hm_lt : m.val < p + 1 + s := hmη
          have hmem := (ih_s (N + S.T + 1)).1 m (Or.inr ⟨hm1, hm_lt⟩)
          have hK_le : prev (N + S.T + 1) ≤ K1_arg :=
            (le_max_left _ _).trans (le_max_right _ _)
          exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
            (propStepK_nonneg n S.T D.c_tau B.c_viii B.C K₁ s _) (D.d_nonneg m) le_rfl hK_le hmem
        have hL_seed : ∀ (j l : Fin n), 1 ≤ j.val → j.val ≤ p →
            (D.L j).coeff l ∈ ScaledJet D.d (N + S.T) (D.d l / Real.rpow D.ε (1 / 2)) K1_arg := by
          intro j l hj1 hjp
          have hj_lt : j.val < p + 1 + s := by omega
          have hmem := (ih_s (N + S.T)).2 j l hj1 hj_lt
          rw [D.d_levi hj1 hjp] at hmem
          have hK_le : prev (N + S.T) ≤ K1_arg :=
            (le_max_right _ _).trans (le_max_right _ _)
          exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
            (propStepK_nonneg n S.T D.c_tau B.c_viii B.C K₁ s _)
            (div_nonneg (D.d_nonneg l) (Real.rpow_pos_of_pos D.ε_pos _).le) le_rfl hK_le hmem
        have hL_smooth : ∀ l : Fin n,
            ContDiffOn ℝ ∞ ((D.L ⟨η, hη_lt_n⟩).coeff l) (unitPolydisc n) :=
          (VField.contDiffOn_iff_coeff (D.L ⟨η, hη_lt_n⟩) (unitPolydisc n)).mp
            (D.smooth_Lk ⟨η, hη_lt_n⟩ h1_le_η hη_lt_v)
        have hL_r1 : ∀ z ∈ unitPolydisc n,
            (D.L ⟨η, hη_lt_n⟩).apply (cplx D.r1) z = 0 :=
          fun z hz => D.cl_ix_tang ⟨η, hη_lt_n⟩ ⟨0, S.n_pos⟩ h1_le_η hη_lt_v
            (Or.inl rfl) (by change 0 < η; exact Nat.lt_of_lt_of_le Nat.zero_lt_one h1_le_η) z hz
        have hL_rm : ∀ m : Fin n, p + 1 ≤ m.val → m.val < η →
            ∀ z ∈ unitPolydisc n, (D.L ⟨η, hη_lt_n⟩).apply (cplx (D.rSys m)) z = 0 :=
          fun m hm1 hmη z hz => D.cl_ix_tang ⟨η, hη_lt_n⟩ m h1_le_η hη_lt_v
            (Or.inr ⟨hm1, lt_trans hmη hη_lt_v⟩) hmη z hz
        have hL_ddbar : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ z ∈ unitPolydisc n,
              CVField.ddbar (cplx D.r1) (CVField.ofHol (D.L ⟨η, hη_lt_n⟩))
                (CVField.ofBar (D.L j)) z = 0 := by
          intro j hj1 hjp z hz
          have hne : (⟨η, hη_lt_n⟩ : Fin n) ≠ j := by
            intro h
            have hval : η = j.val := congrArg Fin.val h
            omega
          exact D.cl_ix_orth ⟨η, hη_lt_n⟩ j hj1 hjp h1_le_η hη_lt_v hne z hz
        have hL_0 : ∀ (l : Fin n) (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ N + S.T →
            ‖wirt α β ((D.L ⟨η, hη_lt_n⟩).coeff l) 0‖ ≤ K2_arg := by
          intro l α β hαβ
          have h1 := D.cl_vii ⟨η, hη_lt_n⟩ l h1_le_η hη_lt_v α β 0 zero_mem_unitPolydisc
          have h2 : B.C (midxAbs α + midxAbs β) ≤ cstarFn B.C (N + S.T) :=
            B.le_Cstar hαβ
          exact h1.trans (h2.trans (le_max_right 1 _))
        have hH4_η : p + 2 ≤ η →
            D.ε ≤ epsSixTwo n S.T D.c_tau B.c_viii (K₁ 2) (B.C 0) (B.derivBoundMax n 2) :=
          fun h => hH4 (by omega)
        exact prop62K_spec D.c_tau_pos D.c_tau_le_one B.c_viii_pos B.c_viii_le_one hK1_arg hK2_arg
          D rfl rfl hη_ge hη_le (hK1_ge1 2) ⟨hr1_seed, hrm_seed⟩ hL_seed (D.L ⟨η, hη_lt_n⟩)
          isOpen_unitPolydisc zero_mem_unitPolydisc hL_smooth hL_r1 hL_rm hL_ddbar hL_0 hH4_η
      have step3 :
          let k : Fin n := ⟨η, hη_lt_n⟩
          let w' := (D.w k).tail
          2 ≤ w'.length ∧ w'.length + 1 ≤ S.T ∧
          (∀ x ∈ w', p + 1 ≤ x.1.val ∧ x.1.val ≤ η) ∧
          (∑ μ : Fin n,
            if p + 1 ≤ μ.val ∧ μ ≤ k then
              (C84.Word.countIdx w' μ : ℝ) / D.Λ.getD μ.val 0
            else 0) = 1 - 1 / D.Λ.getD k.val 0 := by
        intro k w'
        have hfe := firstEntry D.toApproxBoundarySystem k hη_ge hη_lt_v
        have hnlw := (nonLeviWeights D.toApproxBoundarySystem).1 k hη_ge hη_lt_v
        obtain ⟨b, hb⟩ := hfe.1
        have hlen_eq : (D.w k).length = w'.length + 1 := by
          have := congrArg _root_.List.length hb
          simpa [w'] using this
        have h3 : 3 ≤ (D.w k).length := D.cl_xi_len k hη_ge hη_lt_v
        have hw'_ge2 : 2 ≤ w'.length := by omega
        have hw_le_T : (D.w k).length ≤ S.T := by
          have hreal : ((D.w k).length : ℝ) ≤ (S.T : ℝ) := hnlw.1.trans hnlw.2.1
          exact_mod_cast hreal
        have hw'_le_T : w'.length + 1 ≤ S.T := by omega
        have halpha : (D.w k).IsRangeWord (p + 1) k.val := D.cl_xi_alpha k hη_ge hη_lt_v
        have hmem : ∀ x ∈ w', p + 1 ≤ x.1.val ∧ x.1.val ≤ η := by
          intro x hx
          have hx_wk : x ∈ D.w k := by
            rw [hb]
            exact _root_.List.mem_cons_of_mem (k, b) hx
          exact halpha.2 x hx_wk
        exact ⟨hw'_ge2, hw'_le_T, hmem, hfe.2.2.2⟩
      have step4 :
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < p + 1 + (s + 1))) →
            cplx (D.rSys i) ∈
              ScaledJet D.d N (D.d i) (propStepK n S.T D.c_tau B.c_viii B.C K₁ (s + 1) N)) ∧
          (∀ (i l : Fin n), 1 ≤ i.val → i.val < p + 1 + (s + 1) →
            (D.L i).coeff l ∈
              ScaledJet D.d N (D.d l / D.d i)
                (propStepK n S.T D.c_tau B.c_viii B.C K₁ (s + 1) N)) := by
        let prev := propStepK n S.T D.c_tau B.c_viii B.C K₁ s
        let K1_arg := max (K₁ (N + S.T + 2)) (max (prev (N + S.T + 1)) (prev (N + S.T)))
        let K2_arg := max 1 (cstarFn B.C (N + S.T))
        let K3 := prop62K n (N + S.T) D.c_tau B.c_viii K1_arg K2_arg
        let K_X := max (prev (N + S.T)) K3
        let K_f := max 0 (K₁ (N + S.T + 2))
        let K_list :=
          ((max 1 (n : ℝ)) * (2 : ℝ) ^ (N + S.T) * K_X) ^ S.T *
            (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ (N + S.T) * K_f * K_X ^ 2)
        have hprev_le : prev N ≤ propStepK n S.T D.c_tau B.c_viii B.C K₁ (s + 1) N :=
          le_max_left _ _
        have hK3_le : K3 ≤ propStepK n S.T D.c_tau B.c_viii B.C K₁ (s + 1) N :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hKlist_le : K_list ≤ propStepK n S.T D.c_tau B.c_viii B.C K₁ (s + 1) N :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hK3_nn : 0 ≤ K3 := prop62K_nonneg n (N + S.T) D.c_tau B.c_viii K1_arg K2_arg
        have hKX_ge1 : 1 ≤ K_X := (one_le_propStepK n S.T D.c_tau B.c_viii B.C K₁ s _).trans
          (le_max_left _ _)
        have hKX_nn : 0 ≤ K_X := le_trans zero_le_one hKX_ge1
        have hKf_eq : K_f = K₁ (N + S.T + 2) :=
          max_eq_right (le_trans zero_le_one (hK1_ge1 (N + S.T + 2)))
        have hKf_nn : 0 ≤ K_f := le_max_left 0 _
        refine ⟨fun i hi => ?_, fun i l hi1 hi_lt => ?_⟩
        · by_cases hi_old : i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < η)
          · have hmem := (ih_s N).1 i hi_old
            exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
              (propStepK_nonneg n S.T D.c_tau B.c_viii B.C K₁ s N)
              (D.d_nonneg i) le_rfl hprev_le hmem
          · have hi_eq_val : i.val = η := by dsimp [η]; omega
            have hik : i = ⟨η, hη_lt_n⟩ := Fin.ext hi_eq_val
            rw [hik]
            let k : Fin n := ⟨η, hη_lt_n⟩
            let w' := (D.w k).tail
            let I : Set (Fin n) := {μ : Fin n | p + 1 ≤ μ.val ∧ μ.val ≤ η}
            let M : ℕ := N + w'.length - 2
            have hw'_ge2 : 2 ≤ w'.length := step3.1
            have hw'_le_T : w'.length + 1 ≤ S.T := step3.2.1
            have hw'_mem : ∀ x ∈ w', x.1 ∈ I := step3.2.2.1
            have hM_le : M ≤ N + S.T := by dsimp [M]; omega
            have hM2_le : M + 2 ≤ N + S.T + 2 := by dsimp [M]; omega
            have hX : ∀ μ ∈ I, ∀ j : Fin n,
                (D.L μ).coeff j ∈ ScaledJet D.d M (D.d j / D.d μ) K_X := by
              intro μ hμ j
              by_cases hμη : μ.val < η
              · have hμ1 : 1 ≤ μ.val := by
                  have := hμ.1
                  omega
                have hμ_lt : μ.val < p + 1 + s := hμη
                have hmem := (ih_s (N + S.T)).2 μ j hμ1 hμ_lt
                exact ScaledJet.mono D.isScaleVec_d.nonneg hM_le
                  (propStepK_nonneg n S.T D.c_tau B.c_viii B.C K₁ s _)
                  (div_nonneg (D.d_nonneg j) (D.d_nonneg μ)) le_rfl (le_max_left _ _) hmem
              · have hμ_eq_val : μ.val = η := le_antisymm hμ.2 (Nat.le_of_not_lt hμη)
                have hμk : μ = k := Fin.ext hμ_eq_val
                rw [hμk]
                have hmem := step2 j
                exact ScaledJet.mono D.isScaleVec_d.nonneg hM_le hK3_nn
                  (div_nonneg (D.d_nonneg j) (D.d_nonneg k)) le_rfl (le_max_right _ _) hmem
            have hf : cplx D.r1 ∈ ScaledJet D.d (M + 2) D.ε K_f := by
              rw [hKf_eq]
              exact ScaledJet.mono_order hM2_le D.ε (K₁ (N + S.T + 2)) (hr1 (N + S.T + 2))
            have hamp := listAmplitude D.isScaleVec_d I D.L N D.ε_pos hKf_nn hKX_nn
              w' hw'_ge2 hw'_mem hX hf
            have hamp_eq : D.ε * (w'.map fun x => (D.d x.1)⁻¹).prod = D.d k := by
              have hprod1 : (w'.map fun x => (D.d x.1)⁻¹).prod =
                  ∏ μ : Fin n, (D.d μ)⁻¹ ^ C84.Word.countIdx w' μ :=
                word_map_prod_eq_finset_prod (fun μ => (D.d μ)⁻¹) w'
              have hterm : ∀ μ : Fin n,
                  (D.d μ)⁻¹ ^ C84.Word.countIdx w' μ =
                    Real.rpow D.ε
                      (if p + 1 ≤ μ.val ∧ μ ≤ k then
                        -((C84.Word.countIdx w' μ : ℝ) / D.Λ.getD μ.val 0)
                      else 0) := by
                intro μ
                by_cases hμ : p + 1 ≤ μ.val ∧ μ ≤ k
                · simp only [hμ, and_self, ↓reduceIte]
                  have hμv : μ.val < v := lt_of_le_of_lt hμ.2 hη_lt_v
                  have hμ_len : μ.val < D.Λ.length := by rw [D.cl_i_len]; exact hμv
                  have hget : D.Λ.getD μ.val 0 = D.Λ[μ.val]'hμ_len := by simp [hμ_len]
                  rw [D.d_of_lt hμv, ← hget]
                  change ((D.ε ^ (1 / D.Λ.getD μ.val 0))⁻¹) ^ C84.Word.countIdx w' μ =
                    D.ε ^ (-((C84.Word.countIdx w' μ : ℝ) / D.Λ.getD μ.val 0))
                  rw [← Real.rpow_neg D.ε_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul D.ε_pos.le]
                  congr 1
                  ring
                · simp only [hμ, ↓reduceIte]
                  have hcnt0 : C84.Word.countIdx w' μ = 0 := by
                    change (w'.filter fun x => decide (x.1 = μ)).length = 0
                    rw [_root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
                    intro x hx
                    have hx_in := hw'_mem x hx
                    simp only [decide_eq_true_eq]
                    intro hxeq
                    apply hμ
                    rw [← hxeq]
                    exact ⟨hx_in.1, hx_in.2⟩
                  rw [hcnt0, pow_zero]
                  change (1 : ℝ) = D.ε ^ (0 : ℝ)
                  simp
              rw [hprod1]
              have hprod2 :
                  (∏ μ : Fin n, (D.d μ)⁻¹ ^ C84.Word.countIdx w' μ) =
                    Real.rpow D.ε
                      (∑ μ : Fin n,
                        if p + 1 ≤ μ.val ∧ μ ≤ k then
                          -((C84.Word.countIdx w' μ : ℝ) / D.Λ.getD μ.val 0)
                        else 0) := by
                calc (∏ μ : Fin n, (D.d μ)⁻¹ ^ C84.Word.countIdx w' μ)
                    = ∏ μ : Fin n, Real.rpow D.ε
                        (if p + 1 ≤ μ.val ∧ μ ≤ k then
                          -((C84.Word.countIdx w' μ : ℝ) / D.Λ.getD μ.val 0)
                        else 0) :=
                      Finset.prod_congr rfl fun μ _ => hterm μ
                  _ = Real.rpow D.ε _ := finset_prod_rpow_pos Finset.univ D.ε_pos _
              have hsum_neg :
                  (∑ μ : Fin n,
                    if p + 1 ≤ μ.val ∧ μ ≤ k then
                      -((C84.Word.countIdx w' μ : ℝ) / D.Λ.getD μ.val 0)
                    else 0) = -(1 - 1 / D.Λ.getD k.val 0) := by
                have hrew : ∀ μ : Fin n,
                    (if p + 1 ≤ μ.val ∧ μ ≤ k then
                      -((C84.Word.countIdx w' μ : ℝ) / D.Λ.getD μ.val 0)
                    else 0) =
                    -(if p + 1 ≤ μ.val ∧ μ ≤ k then
                      (C84.Word.countIdx w' μ : ℝ) / D.Λ.getD μ.val 0
                    else 0) := by
                  intro μ; split_ifs <;> ring
                simp_rw [hrew, Finset.sum_neg_distrib]
                congr 1
                exact step3.2.2.2
              rw [hprod2, hsum_neg]
              have hk_len : k.val < D.Λ.length := by rw [D.cl_i_len]; exact hη_lt_v
              have hget_k : D.Λ.getD k.val 0 = D.Λ[k.val]'hk_len := by simp [hk_len]
              rw [D.d_of_lt hη_lt_v, ← hget_k]
              calc D.ε * Real.rpow D.ε (-(1 - 1 / D.Λ.getD k.val 0))
                  = Real.rpow D.ε 1 * Real.rpow D.ε (-(1 - 1 / D.Λ.getD k.val 0)) := by
                    congr 1
                    exact (Real.rpow_one D.ε).symm
                _ = Real.rpow D.ε (1 + -(1 - 1 / D.Λ.getD k.val 0)) :=
                    (Real.rpow_add D.ε_pos 1 (-(1 - 1 / D.Λ.getD k.val 0))).symm
                _ = Real.rpow D.ε (1 / D.Λ.getD k.val 0) := by
                    congr 1
                    ring
            let K_L : ℝ :=
              ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (w'.length - 2) *
                (2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2)
            have hKL_nn : 0 ≤ K_L := by positivity
            have hKL_le : K_L ≤ K_list := by
              have hn_le : (n : ℝ) ≤ max 1 (n : ℝ) := le_max_right 1 _
              have h2M_le : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (N + S.T) :=
                pow_le_pow_right₀ (by norm_num) hM_le
              have h4M_le : (4 : ℝ) ^ M ≤ (4 : ℝ) ^ (N + S.T) :=
                pow_le_pow_right₀ (by norm_num) hM_le
              have hbase_le :
                  (n : ℝ) * (2 : ℝ) ^ M * K_X ≤ max 1 (n : ℝ) * (2 : ℝ) ^ (N + S.T) * K_X := by
                have h1 : (n : ℝ) * (2 : ℝ) ^ M ≤ max 1 (n : ℝ) * (2 : ℝ) ^ (N + S.T) :=
                  mul_le_mul hn_le h2M_le (by positivity) (le_trans zero_le_one (le_max_left 1 _))
                exact mul_le_mul_of_nonneg_right h1 hKX_nn
              have hbase_ge1 : 1 ≤ max 1 (n : ℝ) * (2 : ℝ) ^ (N + S.T) * K_X := by
                have h1 : (1 : ℝ) ≤ max 1 (n : ℝ) := le_max_left 1 _
                have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (N + S.T) :=
                  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
                have h12 : (1 : ℝ) ≤ max 1 (n : ℝ) * (2 : ℝ) ^ (N + S.T) :=
                  one_le_mul_of_one_le_of_one_le h1 h2
                exact one_le_mul_of_one_le_of_one_le h12 hKX_ge1
              have hpow1 :
                  ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (w'.length - 2) ≤
                    (max 1 (n : ℝ) * (2 : ℝ) ^ (N + S.T) * K_X) ^ S.T := by
                calc ((n : ℝ) * (2 : ℝ) ^ M * K_X) ^ (w'.length - 2)
                    ≤ (max 1 (n : ℝ) * (2 : ℝ) ^ (N + S.T) * K_X) ^ (w'.length - 2) :=
                      pow_le_pow_left₀ (by positivity) hbase_le _
                  _ ≤ (max 1 (n : ℝ) * (2 : ℝ) ^ (N + S.T) * K_X) ^ S.T :=
                      pow_le_pow_right₀ hbase_ge1 (by omega)
              have htail_le :
                  2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f * K_X ^ 2 ≤
                    2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ (N + S.T) * K_f * K_X ^ 2 := by
                have h1 : 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M ≤
                    2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ (N + S.T) :=
                  mul_le_mul_of_nonneg_left h4M_le (by positivity)
                have h2 : 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ M * K_f ≤
                    2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ (N + S.T) * K_f :=
                  mul_le_mul_of_nonneg_right h1 hKf_nn
                exact mul_le_mul_of_nonneg_right h2 (sq_nonneg K_X)
              exact mul_le_mul hpow1 htail_le (by positivity) (by positivity)
            have hamp' :
                C84.evalListDdbar (cplx D.r1) (C84.Word.realize D.L w') ∈
                  ScaledJet D.d N (D.d k)
                    (propStepK n S.T D.c_tau B.c_viii B.C K₁ (s + 1) N) := by
              rw [hamp_eq] at hamp
              exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl hKL_nn (D.d_nonneg k) le_rfl
                (hKL_le.trans hKlist_le) hamp
            have hreal :
                cplx (fun z => C84.realPartChoice (D.useIm k)
                    (C84.evalListDdbar (cplx D.r1) (C84.Word.realize D.L w') z)) ∈
                  ScaledJet D.d N (D.d k)
                    (propStepK n S.T D.c_tau B.c_viii B.C K₁ (s + 1) N) := by
              cases hb : D.useIm k
              · simpa [hb, C84.realPartChoice] using ScaledJet.re hamp'
              · simpa [hb, C84.realPartChoice] using ScaledJet.im hamp'
            have hev :
                cplx (fun z => C84.realPartChoice (D.useIm k)
                    (C84.evalListDdbar (cplx D.r1) (C84.Word.realize D.L w') z)) =ᶠ[nhds 0]
                  cplx (D.rSys k) := by
              filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with z hz
              change ((C84.realPartChoice (D.useIm k)
                  (C84.evalListDdbar (cplx D.r1) (C84.Word.realize D.L w') z) : ℝ) : ℂ) =
                (D.rSys k z : ℂ)
              rw [D.cl_xii k hη_ge hη_lt_v z hz]
              rfl
            have hsm : SmoothNear (cplx (D.rSys k)) 0 :=
              SmoothNear.of_contDiffOn (D.smooth_rk k hη_ge hη_lt_v).cplx
                isOpen_unitPolydisc zero_mem_unitPolydisc
            exact ScaledJet.congr_of_eventuallyEq hreal hsm hev
        · by_cases hi_old : i.val < η
          · have hi_lt_prev : i.val < p + 1 + s := hi_old
            have hmem := (ih_s N).2 i l hi1 hi_lt_prev
            exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
              (propStepK_nonneg n S.T D.c_tau B.c_viii B.C K₁ s N)
              (div_nonneg (D.d_nonneg l) (D.d_nonneg i)) le_rfl hprev_le hmem
          · have hi_eq_val : i.val = η := by dsimp [η] at hi_lt ⊢; omega
            have hi_eq : i = ⟨η, hη_lt_n⟩ := Fin.ext hi_eq_val
            rw [hi_eq]
            have hmem := step2 l
            exact ScaledJet.mono D.isScaleVec_d.nonneg (Nat.le_add_right N S.T) hK3_nn
              (div_nonneg (D.d_nonneg l) (D.d_nonneg ⟨η, hη_lt_n⟩)) le_rfl hK3_le hmem
      exact step4
    -- Step 5: Induction to `s = v - (p + 1) ≤ n - 1`.
    have step5 : P (v - (p + 1)) := by
      have hind : ∀ s : ℕ, P s := fun s => Nat.rec step1 step_ind s
      exact hind (v - (p + 1))
    intro N
    have hPv := step5 (by have := D.hpv; omega) N
    have hv_eq : p + 1 + (v - (p + 1)) = v := Nat.add_sub_of_le D.hpv
    rw [hv_eq] at hPv
    have hs_le : v - (p + 1) ≤ n - 1 := by
      have := D.hvn
      have := D.hpv
      omega
    have hk_eq : kPrFn n S.T D.c_tau B.c_viii B.C K₁ N =
        propStepK n S.T D.c_tau B.c_viii B.C K₁ (n - 1) N := by
      unfold kPrFn
      split_ifs with h
      · exact False.elim (S.n_pos.ne' h)
      · rfl
    have hK_le : propStepK n S.T D.c_tau B.c_viii B.C K₁ (v - (p + 1)) N ≤
        kPrFn n S.T D.c_tau B.c_viii B.C K₁ N := by
      rw [hk_eq]
      exact propStepK_mono_step n S.T D.c_tau B.c_viii B.C K₁ hs_le N
    refine ⟨fun i hi => ?_, fun i l hi1 hiv => ?_⟩
    · exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
        (propStepK_nonneg n S.T D.c_tau B.c_viii B.C K₁ (v - (p + 1)) N)
        (D.d_nonneg i) le_rfl hK_le (hPv.1 i hi)
    · exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
        (propStepK_nonneg n S.T D.c_tau B.c_viii B.C K₁ (v - (p + 1)) N)
        (div_nonneg (D.d_nonneg l) (D.d_nonneg i)) le_rfl hK_le (hPv.2 i l hi1 hiv)

end Catlin.C87
