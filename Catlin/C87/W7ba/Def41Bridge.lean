import Catlin.C87.W7ba.Def41Reading
import Catlin.C87.W7a1.JetsAtZero
import Catlin.C87.W7a1.NonLeviWeights
import Catlin.Cited.DetLeibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem two_re_eq_add_conj (w : ℂ) :
    2 * (w.re : ℂ) = w + conj w := by
  apply Complex.ext
  · simp; ring
  · simp

private theorem norm_sq_eq_mul_conj (w : ℂ) :
    (‖w‖ : ℂ) ^ 2 = w * conj w := by
  have h := Complex.mul_conj w
  rw [Complex.normSq_eq_norm_sq] at h
  simpa using h.symm

private theorem contDiff_coord_fn {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => z k) :=
  ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff

private theorem contDiff_conj_coord_fn {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => conj (z k)) :=
  Complex.conjCLE.contDiff.comp (contDiff_coord_fn k)

private theorem contDiff_two_re_fn {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => 2 * ((z k).re : ℂ)) := by
  have heq : (fun z : Cn n => 2 * ((z k).re : ℂ)) =
      (fun z => z k) + (fun z => conj (z k)) :=
    funext fun z => two_re_eq_add_conj (z k)
  rw [heq]
  exact (contDiff_coord_fn k).add (contDiff_conj_coord_fn k)

private theorem contDiff_normSq_coord_fn {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => (‖z k‖ : ℂ) ^ 2) := by
  have heq : (fun z : Cn n => (‖z k‖ : ℂ) ^ 2) =
      (fun z => z k) * (fun z => conj (z k)) :=
    funext fun z => norm_sq_eq_mul_conj (z k)
  rw [heq]
  exact (contDiff_coord_fn k).mul (contDiff_conj_coord_fn k)

private theorem dzbar_conj_coord_fn {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar j (fun w : Cn n => conj (w k)) z = if k = j then 1 else 0 := by
  rw [← conj_dz j (fun w => w k) z, dz_coord]
  split_ifs <;> simp

private theorem dzbar_two_re_fn {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar j (fun w : Cn n => 2 * ((w k).re : ℂ)) z = if k = j then 1 else 0 := by
  have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) =
      (fun w => w k) + (fun w => conj (w k)) :=
    funext fun w => two_re_eq_add_conj (w k)
  rw [heq, dzbar_add j ((contDiff_coord_fn k).differentiable (by simp) z)
    ((contDiff_conj_coord_fn k).differentiable (by simp) z), dzbar_coord, dzbar_conj_coord_fn,
    zero_add]

private theorem factorial_mul_pow_le_max {p n : ℕ} (hpn : p ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (p.factorial : ℝ) * x ^ p ≤ max 1 ((n.factorial : ℝ) * x ^ n) := by
  let f : ℕ → ℝ := fun m => (m.factorial : ℝ) * x ^ m
  have hf0 : f 0 = 1 := by simp [f]
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f m := fun m => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)
  have hf_succ : ∀ m : ℕ, f (m + 1) = ((m + 1 : ℕ) : ℝ) * x * f m := fun m => by
    simp only [f, Nat.factorial_succ, pow_succ, Nat.cast_mul]
    ring
  change f p ≤ max 1 (f n)
  by_cases hpx : (p : ℝ) * x ≤ 1
  · have hdec : ∀ m : ℕ, m ≤ p → f m ≤ 1 := by
      intro m
      induction m with
      | zero => intro _; rw [hf0]
      | succ m ih =>
        intro hm
        rw [hf_succ m]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hm
        have hmx : ((m + 1 : ℕ) : ℝ) * x ≤ 1 :=
          (mul_le_mul_of_nonneg_right hm1 hx).trans hpx
        have hstep : ((m + 1 : ℕ) : ℝ) * x * f m ≤ 1 * f m :=
          mul_le_mul_of_nonneg_right hmx (hf_nonneg m)
        linarith [ih (Nat.le_of_succ_le hm)]
    exact (hdec p le_rfl).trans (le_max_left _ _)
  · have hpx_gt : 1 < (p : ℝ) * x := lt_of_not_ge hpx
    have hinc : ∀ d : ℕ, f p ≤ f (p + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, hf_succ (p + d)]
        have hp_le : (p : ℝ) ≤ ((p + d + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : p ≤ p + d + 1)
        have hge1 : 1 ≤ ((p + d + 1 : ℕ) : ℝ) * x :=
          hpx_gt.le.trans (mul_le_mul_of_nonneg_right hp_le hx)
        have hstep : f (p + d) ≤ ((p + d + 1 : ℕ) : ℝ) * x * f (p + d) :=
          le_mul_of_one_le_left (hf_nonneg (p + d)) hge1
        exact ih.trans hstep
    have hfn : f p ≤ f n := by
      have h := hinc (n - p)
      rwa [Nat.add_sub_of_le hpn] at h
    exact hfn.trans (le_max_right _ _)

/-- [c87:aux:W7b-def41-bridge] Consumer consequences of Definition 4.1 on `P_R` (`R ∈ [1, 2]`) for Convention `c87:aux:W7b-def41-reading` and producer criteria for the scale bounds of clause (iii) and the upper Levi bounds of clause (viii). -/
theorem def41Bridge {n p v : ℕ} (hpv : p + 1 ≤ v) (hvn : v ≤ n)
    {R : ℝ} (hR : R ∈ Set.Icc (1 : ℝ) 2) :
    (∀ (S : StandingData n) (B : BoundDatum) (sys : ApproxBoundarySystemOnR R S B p v),
      (sys.Λ ∈ GammaPrime n S.q S.T ∧
        sys.Λ[0]'(by rw [sys.cl_i_len]; omega) = 1 ∧
        (∀ (i : ℕ) (hi : i < sys.Λ.length), 1 ≤ i → i ≤ p → sys.Λ[i]'hi = 2) ∧
        (∀ (i : ℕ) (hi : i < sys.Λ.length), p + 1 ≤ i → 3 ≤ sys.Λ[i]'hi) ∧
        (∀ (k : Fin n), p + 1 ≤ k.val → ∀ (hkv : k.val < v),
          3 ≤ (sys.w k).length ∧
          3 ≤ sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hkv))) ∧
      ((Real.rpow (S.delta (seqPlus S.T sys.Λ)) ((1 : ℝ) / 4) ≤ sys.M ⟨0, S.n_pos⟩ ∧
          ∀ j : Fin n, sys.M j ≤ 1) ∧
        (∀ j : Fin n, v - 1 ≤ j.val → sys.M j = sys.M ⟨v - 1, by omega⟩) ∧
        (∀ i j : Fin n, i ≤ j → sys.M i ≤ B.CSharp * sys.M j) ∧
        (∀ (i j : Fin n), ∀ z ∈ polydiscR n R,
          ‖dz j (fun w => sys.ψ w i) z‖ ≤ B.CSharp * sys.M j) ∧
        (∀ z ∈ polydiscR n R,
          B.c_iii * (∏ j : Fin n, sys.M j) ≤ ‖(Catlin.holJacMatrix sys.ψ z).det‖ ∧
          ‖(Catlin.holJacMatrix sys.ψ z).det‖ ≤ B.CSharp * (∏ j : Fin n, sys.M j))) ∧
      (∀ (k l : Fin n), p + 1 ≤ k.val → k.val < v → k ≤ l →
        dz l (cplx (sys.rSys k)) 0 = if k = l then 1 else 0) ∧
      (SatisfiesSa B →
        ∀ (α β : Fin n → ℕ), listWt sys.Λ (α + β) < 1 →
          ‖wirt α β (cplx (sys.rSys ⟨0, S.n_pos⟩)) 0‖ ≤
            Real.rpow (S.delta sys.Λ) ((1 - listWt sys.Λ (α + β)) / 2))) ∧
    (∀ (S : StandingData n) (Λ : _root_.List ℝ) (ψ : Cn n → Cn n) (M : Fin n → ℝ)
      {C C' c : ℝ},
      DifferentiableOn ℂ ψ (polydiscR n R) →
      1 ≤ C →
      Real.rpow (S.delta (seqPlus S.T Λ)) ((1 : ℝ) / 4) ≤ M ⟨0, S.n_pos⟩ →
      (∀ j : Fin n, M j ≤ 1) →
      (∀ j : Fin n, v - 1 ≤ j.val → M j = M ⟨v - 1, by omega⟩) →
      (∀ i : ℕ, (hi : i + 1 < v) →
        M ⟨i, by omega⟩ ≤ C * M ⟨i + 1, by omega⟩) →
      (∀ (i j : Fin n), ∀ z ∈ polydiscR n R, ‖dz j (fun w => ψ w i) z‖ ≤ C' * M j) →
      (∀ z ∈ polydiscR n R, c * (∏ j : Fin n, M j) ≤ ‖(Catlin.holJacMatrix ψ z).det‖) →
      let C_ord : ℝ := C ^ n
      let C_iii : ℝ := max C' ((n.factorial : ℝ) * C' ^ n)
      let c_iii : ℝ := min c 1
      1 ≤ C_ord ∧
      (0 < c → c_iii ∈ Set.Ioc (0 : ℝ) 1) ∧
      (Real.rpow (S.delta (seqPlus S.T Λ)) ((1 : ℝ) / 4) ≤ M ⟨0, S.n_pos⟩ ∧
        ∀ j : Fin n, M j ≤ 1) ∧
      (∀ j : Fin n, v - 1 ≤ j.val → M j = M ⟨v - 1, by omega⟩) ∧
      (∀ i j : Fin n, i ≤ j → M i ≤ C_ord * M j) ∧
      (∀ (i j : Fin n), ∀ z ∈ polydiscR n R, ‖dz j (fun w => ψ w i) z‖ ≤ C_iii * M j) ∧
      (∀ z ∈ polydiscR n R,
        c_iii * (∏ j : Fin n, M j) ≤ ‖(Catlin.holJacMatrix ψ z).det‖ ∧
        ‖(Catlin.holJacMatrix ψ z).det‖ ≤ C_iii * (∏ j : Fin n, M j))) ∧
    (∀ (r₁ R₁ : Cn n → ℝ) (L : Fin n → VField n) (C : ℕ → ℝ) (c_viii : ℝ),
      ContDiffOn ℝ ∞ R₁ (polydiscR n R) →
      (∀ z ∈ polydiscR n R,
        r₁ z =
          2 * (z ⟨0, by omega⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) + R₁ z) →
      (∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
        ‖wirt α β (cplx R₁) z‖ ≤ C (midxAbs α + midxAbs β)) →
      (∀ (k i : Fin n), 1 ≤ k.val → k.val < v →
        ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
          ‖wirt α β ((L k).coeff i) z‖ ≤ C (midxAbs α + midxAbs β)) →
      (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ polydiscR n R,
        c_viii ≤ (CVField.ddbar (cplx r₁) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re) →
      (∀ z ∈ polydiscR n R, c_viii ≤ ‖(leviSubmatrix L p (by omega) z).det‖) →
      let C_viii : ℝ :=
        max 1 (max ((n : ℝ) ^ 2 * (C 2 + (n : ℝ) + 2) * (C 0) ^ 2)
          ((n.factorial : ℝ) * (C 0) ^ n))
      1 ≤ C_viii ∧
      (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ polydiscR n R,
        c_viii ≤ (CVField.ddbar (cplx r₁) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ∧
        (CVField.ddbar (cplx r₁) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ≤ C_viii) ∧
      (∀ z ∈ polydiscR n R,
        c_viii ≤ ‖(leviSubmatrix L p (by omega) z).det‖ ∧
        ‖(leviSubmatrix L p (by omega) z).det‖ ≤ C_viii)) := by
  -- Step 1 (part 1, item (iii)): scale and Jacobian bounds with C♯ = max(C_iii, C_ord).
  have step1 :
      ∀ (S : StandingData n) (B : BoundDatum) (sys : ApproxBoundarySystemOnR R S B p v),
        (Real.rpow (S.delta (seqPlus S.T sys.Λ)) ((1 : ℝ) / 4) ≤ sys.M ⟨0, S.n_pos⟩ ∧
          ∀ j : Fin n, sys.M j ≤ 1) ∧
        (∀ j : Fin n, v - 1 ≤ j.val → sys.M j = sys.M ⟨v - 1, by omega⟩) ∧
        (∀ i j : Fin n, i ≤ j → sys.M i ≤ B.CSharp * sys.M j) ∧
        (∀ (i j : Fin n), ∀ z ∈ polydiscR n R,
          ‖dz j (fun w => sys.ψ w i) z‖ ≤ B.CSharp * sys.M j) ∧
        (∀ z ∈ polydiscR n R,
          B.c_iii * (∏ j : Fin n, sys.M j) ≤ ‖(Catlin.holJacMatrix sys.ψ z).det‖ ∧
          ‖(Catlin.holJacMatrix sys.ψ z).det‖ ≤ B.CSharp * (∏ j : Fin n, sys.M j)) := by
    intro S B sys
    let sys₁ : ApproxBoundarySystem S B p v := sys.toApproxBoundarySystem hR.1
    refine ⟨sys.cl_iii_a, sys.cl_iii_b, ?_, ?_, ?_⟩
    · intro i j hij
      exact (sys.cl_iii_c i j hij).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sys₁.M_pos j).le)
    · intro i j z hz
      exact (sys.cl_iii_d i j z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sys₁.M_pos j).le)
    · intro z hz
      exact ⟨(sys.cl_iii_e z hz).1,
        (sys.cl_iii_e z hz).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) sys₁.prod_M_pos.le)⟩
  -- Step 2 (part 1, item (vi)): ∂r_k / ∂z_l (0) = δ_{kl} for k ≤ l ≤ n via jetsAtZero (6).
  have step2 :
      ∀ (S : StandingData n) (B : BoundDatum) (sys : ApproxBoundarySystemOnR R S B p v)
        (k l : Fin n), p + 1 ≤ k.val → k.val < v → k ≤ l →
        dz l (cplx (sys.rSys k)) 0 = if k = l then 1 else 0 := by
    intro S B sys k l hk1 hkv hkl
    exact (jetsAtZero (sys.toApproxBoundarySystem hR.1)).2.2.2.2.2 k l hk1 hkv hkl
  -- Step 3 (part 1, items (i), (xi), and (x) with C_x = 1): multitype weights ≥ 3 and list lengths ≥ 3.
  have step3 :
      ∀ (S : StandingData n) (B : BoundDatum) (sys : ApproxBoundarySystemOnR R S B p v),
        (sys.Λ ∈ GammaPrime n S.q S.T ∧
          sys.Λ[0]'(by rw [sys.cl_i_len]; omega) = 1 ∧
          (∀ (i : ℕ) (hi : i < sys.Λ.length), 1 ≤ i → i ≤ p → sys.Λ[i]'hi = 2) ∧
          (∀ (i : ℕ) (hi : i < sys.Λ.length), p + 1 ≤ i → 3 ≤ sys.Λ[i]'hi) ∧
          (∀ (k : Fin n), p + 1 ≤ k.val → ∀ (hkv : k.val < v),
            3 ≤ (sys.w k).length ∧
            3 ≤ sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hkv))) ∧
        (SatisfiesSa B →
          ∀ (α β : Fin n → ℕ), listWt sys.Λ (α + β) < 1 →
            ‖wirt α β (cplx (sys.rSys ⟨0, S.n_pos⟩)) 0‖ ≤
              Real.rpow (S.delta sys.Λ) ((1 - listWt sys.Λ (α + β)) / 2)) := by
    intro S B sys
    let sys₁ : ApproxBoundarySystem S B p v := sys.toApproxBoundarySystem hR.1
    have hnlw := (nonLeviWeights sys₁).1
    refine ⟨⟨sys.cl_i_mem, sys.cl_i_mem.2.2.1 _, sys.cl_i_two, ?_, ?_⟩, ?_⟩
    · intro i hi hpi
      have hiv : i < v := by simpa [sys.cl_i_len] using hi
      let k : Fin n := ⟨i, by omega⟩
      have hlen3 : (3 : ℝ) ≤ ((sys.w k).length : ℝ) := by
        exact_mod_cast sys.cl_xi_len k hpi hiv
      exact hlen3.trans (hnlw k hpi hiv).1
    · intro k hpk hkv
      have hlen3 : (3 : ℝ) ≤ ((sys.w k).length : ℝ) := by
        exact_mod_cast sys.cl_xi_len k hpk hkv
      exact ⟨sys.cl_xi_len k hpk hkv, hlen3.trans (hnlw k hpk hkv).1⟩
    · intro hSa α β hw
      have hx := sys.cl_x α β hw
      rw [hSa, one_mul] at hx
      exact hx
  -- Step 4 (part 2, producer side scales): M_i ≤ C^n M_j and |det dψ| ≤ n! C'^n ∏ M_j.
  have step4 :
      ∀ (S : StandingData n) (Λ : _root_.List ℝ) (ψ : Cn n → Cn n) (M : Fin n → ℝ)
        {C C' c : ℝ},
        DifferentiableOn ℂ ψ (polydiscR n R) →
        1 ≤ C →
        Real.rpow (S.delta (seqPlus S.T Λ)) ((1 : ℝ) / 4) ≤ M ⟨0, S.n_pos⟩ →
        (∀ j : Fin n, M j ≤ 1) →
        (∀ j : Fin n, v - 1 ≤ j.val → M j = M ⟨v - 1, by omega⟩) →
        (∀ i : ℕ, (hi : i + 1 < v) →
          M ⟨i, by omega⟩ ≤ C * M ⟨i + 1, by omega⟩) →
        (∀ (i j : Fin n), ∀ z ∈ polydiscR n R, ‖dz j (fun w => ψ w i) z‖ ≤ C' * M j) →
        (∀ z ∈ polydiscR n R, c * (∏ j : Fin n, M j) ≤ ‖(Catlin.holJacMatrix ψ z).det‖) →
        let C_ord : ℝ := C ^ n
        let C_iii : ℝ := max C' ((n.factorial : ℝ) * C' ^ n)
        let c_iii : ℝ := min c 1
        1 ≤ C_ord ∧
        (0 < c → c_iii ∈ Set.Ioc (0 : ℝ) 1) ∧
        (Real.rpow (S.delta (seqPlus S.T Λ)) ((1 : ℝ) / 4) ≤ M ⟨0, S.n_pos⟩ ∧
          ∀ j : Fin n, M j ≤ 1) ∧
        (∀ j : Fin n, v - 1 ≤ j.val → M j = M ⟨v - 1, by omega⟩) ∧
        (∀ i j : Fin n, i ≤ j → M i ≤ C_ord * M j) ∧
        (∀ (i j : Fin n), ∀ z ∈ polydiscR n R, ‖dz j (fun w => ψ w i) z‖ ≤ C_iii * M j) ∧
        (∀ z ∈ polydiscR n R,
          c_iii * (∏ j : Fin n, M j) ≤ ‖(Catlin.holJacMatrix ψ z).det‖ ∧
          ‖(Catlin.holJacMatrix ψ z).det‖ ≤ C_iii * (∏ j : Fin n, M j)) := by
    intro S Λ ψ M C C' c _hψ hC hM0 hM1 hMflat hMstep hdz hdet
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hstep_diff : ∀ (d i : ℕ) (hid : i + d < v),
        M ⟨i, by omega⟩ ≤ C ^ d * M ⟨i + d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro i _; simp
      | succ d ih =>
        intro i hid
        have h1 : M ⟨i, by omega⟩ ≤ C * M ⟨i + 1, by omega⟩ := hMstep i (by omega)
        have h2 : M ⟨i + 1, by omega⟩ ≤ C ^ d * M ⟨i + 1 + d, by omega⟩ := ih (i + 1) (by omega)
        have heq : (⟨i + 1 + d, by omega⟩ : Fin n) = ⟨i + (d + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h2
        calc M ⟨i, by omega⟩
            ≤ C * M ⟨i + 1, by omega⟩ := h1
          _ ≤ C * (C ^ d * M ⟨i + (d + 1), by omega⟩) :=
              mul_le_mul_of_nonneg_left h2 hC_pos.le
          _ = C ^ (d + 1) * M ⟨i + (d + 1), by omega⟩ := by ring
    have hM_range : ∀ (i j : ℕ) (hij : i ≤ j) (hjv : j < v),
        M ⟨i, by omega⟩ ≤ C ^ (j - i) * M ⟨j, by omega⟩ := by
      intro i j hij hjv
      have h := hstep_diff (j - i) i (by omega)
      have heq : (⟨i + (j - i), by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at h
    have hM0_pos : 0 < M ⟨0, S.n_pos⟩ :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (S.delta_pos _) _) hM0
    have hM_pos : ∀ j : Fin n, 0 < M j := by
      intro j
      by_cases hj : j.val < v
      · have h0j := hM_range 0 j.val (Nat.zero_le _) hj
        simp only [Nat.sub_zero, Fin.eta] at h0j
        by_contra hle
        have hm := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hC_pos.le j.val) (not_lt.mp hle)
        linarith
      · rw [hMflat j (by omega)]
        have h0v := hM_range 0 (v - 1) (Nat.zero_le _) (by omega)
        simp only [Nat.sub_zero] at h0v
        by_contra hle
        have hm := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hC_pos.le (v - 1)) (not_lt.mp hle)
        linarith
    have hM_nonneg : ∀ j : Fin n, 0 ≤ M j := fun j => (hM_pos j).le
    have hprod_pos : 0 < ∏ j : Fin n, M j := Finset.prod_pos fun j _ => hM_pos j
    refine ⟨one_le_pow₀ hC, fun hc => ⟨lt_min hc zero_lt_one, min_le_right c 1⟩,
      ⟨hM0, hM1⟩, hMflat, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j.val < v
      · have hle := hM_range i.val j.val hij hj
        simp only [Fin.eta] at hle
        have hpow : C ^ (j.val - i.val) ≤ C ^ n :=
          pow_le_pow_right₀ hC (by omega)
        exact hle.trans (mul_le_mul_of_nonneg_right hpow (hM_nonneg j))
      · rw [hMflat j (by omega)]
        by_cases hi : i.val ≤ v - 1
        · have hle := hM_range i.val (v - 1) hi (by omega)
          simp only [Fin.eta] at hle
          have hpow : C ^ (v - 1 - i.val) ≤ C ^ n :=
            pow_le_pow_right₀ hC (by omega)
          exact hle.trans (mul_le_mul_of_nonneg_right hpow (hM_nonneg ⟨v - 1, by omega⟩))
        · rw [hMflat i (by omega)]
          exact le_mul_of_one_le_left (hM_nonneg ⟨v - 1, by omega⟩) (one_le_pow₀ hC)
    · intro i j z hz
      exact (hdz i j z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM_nonneg j))
    · intro z hz
      refine ⟨(mul_le_mul_of_nonneg_right (min_le_left c 1) hprod_pos.le).trans (hdet z hz), ?_⟩
      have hdet_le :=
        Catlin.Cited.detLeibniz_norm_det_le_pow_mul_prod_col
          (Catlin.holJacMatrix ψ z) (fun i j => hdz i j z hz)
      simp only [Fintype.card_fin] at hdet_le
      exact hdet_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hprod_pos.le)
  -- Step 5 (part 3, producer side (viii)): upper Levi and determinant bounds.
  have step5 :
      ∀ (r₁ R₁ : Cn n → ℝ) (L : Fin n → VField n) (C : ℕ → ℝ) (c_viii : ℝ),
        ContDiffOn ℝ ∞ R₁ (polydiscR n R) →
        (∀ z ∈ polydiscR n R,
          r₁ z =
            2 * (z ⟨0, by omega⟩).re +
              (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) + R₁ z) →
        (∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
          ‖wirt α β (cplx R₁) z‖ ≤ C (midxAbs α + midxAbs β)) →
        (∀ (k i : Fin n), 1 ≤ k.val → k.val < v →
          ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
            ‖wirt α β ((L k).coeff i) z‖ ≤ C (midxAbs α + midxAbs β)) →
        (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ polydiscR n R,
          c_viii ≤ (CVField.ddbar (cplx r₁) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re) →
        (∀ z ∈ polydiscR n R, c_viii ≤ ‖(leviSubmatrix L p (by omega) z).det‖) →
        let C_viii : ℝ :=
          max 1 (max ((n : ℝ) ^ 2 * (C 2 + (n : ℝ) + 2) * (C 0) ^ 2)
            ((n.factorial : ℝ) * (C 0) ^ n))
        1 ≤ C_viii ∧
        (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ polydiscR n R,
          c_viii ≤ (CVField.ddbar (cplx r₁) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ∧
          (CVField.ddbar (cplx r₁) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z).re ≤ C_viii) ∧
        (∀ z ∈ polydiscR n R,
          c_viii ≤ ‖(leviSubmatrix L p (by omega) z).det‖ ∧
          ‖(leviSubmatrix L p (by omega) z).det‖ ≤ C_viii) := by
    intro r₁ R₁ L C c_viii hR1_smooth hr1_eq hR1_wirt hL_wirt hlevi_lb hdet_lb
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR.1
    have hz0 : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR hR_pos
    have hC0_nonneg : 0 ≤ C 0 := by
      have h := hR1_wirt 0 0 0 hz0
      simp only [midxAbs_zero, add_zero] at h
      exact (norm_nonneg _).trans h
    let Q1 : Cn n → ℂ := fun z => 2 * ((z ⟨0, by omega⟩).re : ℂ)
    let Q2Term : Fin n → Cn n → ℂ :=
      fun k z => if 1 ≤ k.val ∧ k.val ≤ p then (‖z k‖ : ℂ) ^ 2 else 0
    let Q2 : Cn n → ℂ := fun z => ∑ k : Fin n, Q2Term k z
    let Q : Cn n → ℂ := fun z => Q1 z + Q2 z
    have hQ1_cd : ContDiff ℝ ∞ Q1 := contDiff_two_re_fn ⟨0, by omega⟩
    have hQ2Term_cd : ∀ k : Fin n, ContDiff ℝ ∞ (Q2Term k) := fun k => by
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · simpa [Q2Term, hk] using contDiff_normSq_coord_fn k
      · simpa [Q2Term, hk] using contDiff_const
    have hQ2_cd : ContDiff ℝ ∞ Q2 := ContDiff.sum fun k _ => hQ2Term_cd k
    have hQ_cd : ContDiff ℝ ∞ Q := hQ1_cd.add hQ2_cd
    have hR1_cd : ContDiffOn ℝ ∞ (cplx R₁) (polydiscR n R) := hR1_smooth.cplx
    have hr1_dz_dzbar_le : ∀ (j l : Fin n), ∀ z ∈ polydiscR n R,
        ‖dz j (dzbar l (cplx r₁)) z‖ ≤ C 2 + (n : ℝ) + 2 := by
      intro j l z hz
      have hr1_ev : cplx r₁ =ᶠ[nhds z] (Q + cplx R₁) := by
        filter_upwards [(isOpen_polydiscR R).mem_nhds hz] with w hw
        change ((r₁ w : ℝ) : ℂ) = Q w + (R₁ w : ℂ)
        rw [hr1_eq w hw]
        simp only [Q, Q1, Q2, Q2Term]
        push_cast
        have hsum : (∑ x : Fin n, ((if 1 ≤ x.val ∧ x.val ≤ p then ‖w x‖ ^ 2 else 0 : ℝ) : ℂ)) =
            ∑ m : Fin n, (if 1 ≤ m.val ∧ m.val ≤ p then (‖w m‖ : ℂ) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : 1 ≤ m.val ∧ m.val ≤ p <;> simp [hm]
        rw [hsum]
      have hbar_eq : dzbar l (cplx r₁) =ᶠ[nhds z] dzbar l (Q + cplx R₁) :=
        dzbarDir_eventuallyEq hr1_ev (Cn.e l)
      have hbar_add : dzbar l (Q + cplx R₁) =ᶠ[nhds z] dzbar l Q + dzbar l (cplx R₁) := by
        filter_upwards [(isOpen_polydiscR R).mem_nhds hz] with w hw
        exact dzbar_add l (hQ_cd.differentiable (by simp) w)
          ((hR1_cd.contDiffAt ((isOpen_polydiscR R).mem_nhds hw)).differentiableAt (by simp))
      have hbar_Q_cd : ContDiff ℝ ∞ (dzbar l Q) :=
        contDiffOn_univ.mp ((hQ_cd.contDiffOn).dzbar isOpen_univ l)
      have hR1_sm : SmoothNear (cplx R₁) z :=
        SmoothNear.of_contDiffOn hR1_cd (isOpen_polydiscR R) hz
      have hbar_R1_sm : SmoothNear (dzbar l (cplx R₁)) z := hR1_sm.dzbar l
      have hbar_Q1_eq : dzbar l Q1 = fun _ => if (⟨0, by omega⟩ : Fin n) = l then 1 else 0 := by
        funext w
        exact dzbar_two_re_fn l ⟨0, by omega⟩ w
      have hbar_Q2_eq : dzbar l Q2 = fun w => ∑ m : Fin n, dzbar l (Q2Term m) w := by
        funext w
        exact dzbar_finset_sum Finset.univ
          (fun m _ => (hQ2Term_cd m).differentiable (by simp) w) l
      have hbar_Q_eq : dzbar l Q =
          (fun _ => if (⟨0, by omega⟩ : Fin n) = l then (1 : ℂ) else 0) + dzbar l Q2 := by
        funext w
        change dzbar l (Q1 + Q2) w = _
        rw [dzbar_add l (hQ1_cd.differentiable (by simp) w) (hQ2_cd.differentiable (by simp) w),
          hbar_Q1_eq]
        rfl
      have hQ_val_le : ‖dz j (dzbar l Q) z‖ ≤ 1 := by
        have hbar_Q2_cd : ContDiff ℝ ∞ (dzbar l Q2) :=
          contDiffOn_univ.mp ((hQ2_cd.contDiffOn).dzbar isOpen_univ l)
        rw [hbar_Q_eq,
          dz_add j (differentiableAt_const _)
            (hbar_Q2_cd.differentiable (by simp) z),
          dz_const, zero_add, hbar_Q2_eq,
          dz_finset_sum Finset.univ (fun m _ =>
            ((contDiffOn_univ.mp ((hQ2Term_cd m).contDiffOn.dzbar isOpen_univ l)).differentiable
              (by simp) z)) j]
        have hterm : ∀ m : Fin n, dz j (dzbar l (Q2Term m)) z =
            if (1 ≤ m.val ∧ m.val ≤ p) ∧ m = l ∧ m = j then 1 else 0 := by
          intro m
          by_cases hm : 1 ≤ m.val ∧ m.val ≤ p
          · have heq : Q2Term m = fun w => (‖w m‖ : ℂ) ^ 2 := by
              funext w; simp [Q2Term, hm]
            have hdzb : dzbar l (fun w : Cn n => (‖w m‖ : ℂ) ^ 2) =
                fun w => if m = l then w m else 0 := by
              funext w
              simp_rw [norm_sq_eq_mul_conj]
              rw [dzbar_mul ((contDiff_coord_fn m).differentiable (by simp) w)
                ((contDiff_conj_coord_fn m).differentiable (by simp) w) l,
                dzbar_coord, dzbar_conj_coord_fn]
              simp
            rw [heq, hdzb]
            by_cases hml : m = l
            · subst hml; simp [hm]
            · simp [hm, hml]
          · have heq : Q2Term m = fun _ => (0 : ℂ) := by
              funext w; simp [Q2Term, hm]
            have hdzb : dzbar l (fun _ : Cn n => (0 : ℂ)) = fun _ => 0 := by
              funext w; exact dzbar_const l 0 w
            rw [heq, hdzb, dz_const]
            simp [hm]
        simp_rw [hterm]
        by_cases hl : (1 ≤ l.val ∧ l.val ≤ p) ∧ l = j
        · rw [Finset.sum_eq_single l]
          · simp [hl]
            split_ifs <;> norm_num
          · intro m _ hml
            simp [hml]
          · intro hlmem
            exact (hlmem (Finset.mem_univ l)).elim
        · have hzero : (∑ m : Fin n, (if (1 ≤ m.val ∧ m.val ≤ p) ∧ m = l ∧ m = j then (1 : ℂ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun m _ => ?_
            split_ifs with hm
            · exfalso; apply hl; exact ⟨hm.2.1 ▸ hm.1, hm.2.1.symm.trans hm.2.2⟩
            · rfl
          rw [hzero]
          simp
      have hR1_val_le : ‖dz j (dzbar l (cplx R₁)) z‖ ≤ C 2 := by
        have hw : dz j (dzbar l (cplx R₁)) z = wirt (unitMidx j) (unitMidx l) (cplx R₁) z := by
          rw [wirt_single_bar_eq, wirt_unitMidx_left]
        rw [hw]
        have hb := hR1_wirt (unitMidx j) (unitMidx l) z hz
        simpa [midxAbs_unitMidx] using hb
      rw [dz_congr_of_eventuallyEq (hbar_eq.trans hbar_add) j,
        dz_add j (hbar_Q_cd.differentiable (by simp) z)
          (hbar_R1_sm.contDiffAt.differentiableAt (by simp))]
      have htri := norm_add_le (dz j (dzbar l Q) z) (dz j (dzbar l (cplx R₁)) z)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    refine ⟨le_max_left _ _, ?_, ?_⟩
    · intro k hk1 hkp z hz
      refine ⟨hlevi_lb k hk1 hkp z hz, ?_⟩
      have hkv : k.val < v := by omega
      have hLk_le : ∀ i : Fin n, ‖(L k).coeff i z‖ ≤ C 0 := by
        intro i
        have hw := hL_wirt k i hk1 hkv 0 0 z hz
        simpa [wirt_zero, midxAbs_zero] using hw
      have hdd : ‖CVField.ddbar (cplx r₁) (CVField.ofHol (L k)) (CVField.ofBar (L k)) z‖ ≤
          (n : ℝ) ^ 2 * (C 2 + (n : ℝ) + 2) * (C 0) ^ 2 := by
        rw [ddbar_ofHol_ofBar_sum]
        calc ‖∑ j : Fin n, ∑ l : Fin n,
              dz j (dzbar l (cplx r₁)) z * (L k).coeff j z * conj ((L k).coeff l z)‖
            ≤ ∑ j : Fin n, ‖∑ l : Fin n,
              dz j (dzbar l (cplx r₁)) z * (L k).coeff j z * conj ((L k).coeff l z)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j : Fin n, ∑ l : Fin n,
              ‖dz j (dzbar l (cplx r₁)) z * (L k).coeff j z * conj ((L k).coeff l z)‖ :=
              Finset.sum_le_sum fun j _ => norm_sum_le _ _
          _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (C 2 + (n : ℝ) + 2) * (C 0) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_conj]
              have h1 : ‖dz j (dzbar l (cplx r₁)) z‖ * ‖(L k).coeff j z‖ ≤
                  (C 2 + (n : ℝ) + 2) * C 0 :=
                mul_le_mul (hr1_dz_dzbar_le j l z hz) (hLk_le j) (norm_nonneg _)
                  ((norm_nonneg _).trans (hr1_dz_dzbar_le j l z hz))
              have h2 : ‖dz j (dzbar l (cplx r₁)) z‖ * ‖(L k).coeff j z‖ * ‖(L k).coeff l z‖ ≤
                  (C 2 + (n : ℝ) + 2) * C 0 * C 0 :=
                mul_le_mul h1 (hLk_le l) (norm_nonneg _)
                  (mul_nonneg ((norm_nonneg _).trans (hr1_dz_dzbar_le j l z hz)) hC0_nonneg)
              simpa [sq, mul_assoc] using h2
          _ = (n : ℝ) ^ 2 * (C 2 + (n : ℝ) + 2) * (C 0) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      exact (Complex.re_le_norm _).trans (hdd.trans ((le_max_left _ _).trans (le_max_right _ _)))
    · intro z hz
      refine ⟨hdet_lb z hz, ?_⟩
      have h_entry : ∀ i j : Fin p, ‖leviSubmatrix L p (by omega) z i j‖ ≤ C 0 := by
        intro i j
        have hi1 : 1 ≤ (⟨i.val + 1, by omega⟩ : Fin n).val := by simp
        have hiv : (⟨i.val + 1, by omega⟩ : Fin n).val < v := by simp; omega
        have hw := hL_wirt ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ hi1 hiv 0 0 z hz
        simpa [leviSubmatrix_apply, wirt_zero, midxAbs_zero] using hw
      have hdet_le :=
        Catlin.Cited.detLeibniz_norm_det_le_pow (leviSubmatrix L p (by omega) z) h_entry
      simp only [Fintype.card_fin] at hdet_le
      have hfp : (p.factorial : ℝ) * (C 0) ^ p ≤
          max 1 ((n.factorial : ℝ) * (C 0) ^ n) :=
        factorial_mul_pow_le_max (by omega : p ≤ n) hC0_nonneg
      rcases le_max_iff.mp hfp with h1 | hn
      · exact (hdet_le.trans h1).trans (le_max_left _ _)
      · exact (hdet_le.trans hn).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨fun S B sys => ⟨(step3 S B sys).1, step1 S B sys, step2 S B sys, (step3 S B sys).2⟩,
    step4, step5⟩

end Catlin.C87.W7b
