import Catlin.C87.W7a3.ScaledJet

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin

namespace Catlin.C87

/-- Finite-sum closure for `ScaledJet` with uniform coefficient bound `C`. -/
private theorem scaledJet_sum_const {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j)
    {N : ℕ} {A C : ℝ} {ι : Type*} (s : Finset ι) (g : ι → Cn n → ℂ)
    (hg : ∀ i ∈ s, g i ∈ ScaledJet d N A C) :
    (fun z => ∑ i ∈ s, g i z) ∈ ScaledJet d N A ((s.card : ℝ) * C) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun z : Cn n => ∑ i ∈ (∅ : Finset ι), g i z) = (0 : Cn n → ℂ) := by
      funext z; simp
    rw [h0]
    simpa using ScaledJet.zero_mem hd N (by simp : (0 : ℝ) ≤ 0 * A)
  | insert a s ha ih =>
    have hsum :
        (fun z => ∑ i ∈ insert a s, g i z) = g a + fun z => ∑ i ∈ s, g i z := by
      funext z; simp [Finset.sum_insert ha]
    have hcard : ((insert a s).card : ℝ) * C = C + (s.card : ℝ) * C := by
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsum, hcard]
    exact ScaledJet.add
      (hg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

/-- [c87:lem:6.1] Scaled origin jet bounds for `(1,0)` and `(0,1)` directional derivatives `Lf`, `L̄f` and complex Hessian bilinear sums `∑_{j,k} f_{jk̄} u_j w_k` and `∂∂̄f(L, L̄')` (Catlin 1987, Lemma 6.1, p. 164). -/
theorem Lem61 {n : ℕ} {d : Fin n → ℝ} (hd : IsScaleVec d) (N : ℕ)
    {M₁ M₂ M₃ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    {K_f K_a K_b : ℝ} (hKf : 0 ≤ K_f) (hKa : 0 ≤ K_a) (hKb : 0 ≤ K_b) :
    (∀ {f : Cn n → ℂ} (L : VField n),
      f ∈ ScaledJet d (N + 1) M₁ K_f →
      (∀ j : Fin n, L.coeff j ∈ ScaledJet d N (d j / M₂) K_a) →
        L.apply f ∈ ScaledJet d N (M₁ / M₂) ((n : ℝ) * (2 : ℝ) ^ N * K_a * K_f) ∧
        L.applyBar f ∈ ScaledJet d N (M₁ / M₂) ((n : ℝ) * (2 : ℝ) ^ N * K_a * K_f)) ∧
    (∀ {f : Cn n → ℂ}, f ∈ ScaledJet d (N + 2) M₁ K_f →
      (∀ (u w : Fin n → Cn n → ℂ),
        (∀ j : Fin n, u j ∈ ScaledJet d N (d j / M₂) K_a) →
        (∀ k : Fin n, w k ∈ ScaledJet d N (d k / M₃) K_b) →
          (fun z => ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) z * u j z * w k z) ∈
            ScaledJet d N (M₁ / (M₂ * M₃))
              ((n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_f * K_a * K_b)) ∧
      (∀ (L L' : VField n),
        (∀ j : Fin n, L.coeff j ∈ ScaledJet d N (d j / M₂) K_a) →
        (∀ k : Fin n, L'.coeff k ∈ ScaledJet d N (d k / M₃) K_b) →
          CVField.ddbar f (CVField.ofHol L) (CVField.ofBar L') ∈
            ScaledJet d N (M₁ / (M₂ * M₃))
              ((n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_f * K_a * K_b))) := by
  have hM₂0 : M₂ ≠ 0 := hM₂.ne'
  have hM₃0 : M₃ ≠ 0 := hM₃.ne'
  -- Step 1: (1) first-order directional derivatives `L.apply f` and `L.applyBar f`
  have hstep1 :
      ∀ {f : Cn n → ℂ} (L : VField n),
        f ∈ ScaledJet d (N + 1) M₁ K_f →
        (∀ j : Fin n, L.coeff j ∈ ScaledJet d N (d j / M₂) K_a) →
          L.apply f ∈ ScaledJet d N (M₁ / M₂) ((n : ℝ) * (2 : ℝ) ^ N * K_a * K_f) ∧
          L.applyBar f ∈ ScaledJet d N (M₁ / M₂) ((n : ℝ) * (2 : ℝ) ^ N * K_a * K_f) := by
    intro f L hf hL
    have hK_prod :
        (n : ℝ) * ((2 : ℝ) ^ N * K_a * K_f) = (n : ℝ) * (2 : ℝ) ^ N * K_a * K_f := by
      ring
    have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
    have hmul_deriv : ∀ {u df : Cn n → ℂ} {j : Fin n},
        u ∈ ScaledJet d N (d j / M₂) K_a →
        df ∈ ScaledJet d N (M₁ / d j) K_f →
        (fun z => u z * df z) ∈ ScaledJet d N (M₁ / M₂) ((2 : ℝ) ^ N * K_a * K_f) := by
      intro u df j hu hdf
      have hmul := ScaledJet.mul hd.nonneg
        (div_nonneg (hd.nonneg j) hM₂.le) (div_nonneg hM₁.le (hd.nonneg j)) hKa hKf hu hdf
      have hscale : (d j / M₂) * (M₁ / d j) = M₁ / M₂ := by
        have hdj : d j ≠ 0 := hd.ne_zero j
        field_simp
      rwa [hscale] at hmul
    refine ⟨?_, ?_⟩
    · have hsum := scaledJet_sum_const hd.nonneg Finset.univ
        (fun j z => L.coeff j z * dz j f z)
        fun j _ => hmul_deriv (hL j) (ScaledJet.dz j hf)
      have happly : L.apply f = fun z => ∑ j : Fin n, L.coeff j z * dz j f z := rfl
      rw [happly, ← hK_prod, ← hcard]
      exact hsum
    · have hsum := scaledJet_sum_const hd.nonneg Finset.univ
        (fun j z => conj (L.coeff j z) * dzbar j f z)
        fun j _ => hmul_deriv (ScaledJet.conjFn (hL j)) (ScaledJet.dzbar j hf)
      have happlyBar : L.applyBar f = fun z => ∑ j : Fin n, conj (L.coeff j z) * dzbar j f z := rfl
      rw [happlyBar, ← hK_prod, ← hcard]
      exact hsum
  -- Step 2: (2) complex Hessian bilinear sum `∑_{j,k} f_{j k̄} u_j w_k` and `∂∂̄f(L, L̄')`
  have hstep2 :
      ∀ {f : Cn n → ℂ}, f ∈ ScaledJet d (N + 2) M₁ K_f →
        (∀ (u w : Fin n → Cn n → ℂ),
          (∀ j : Fin n, u j ∈ ScaledJet d N (d j / M₂) K_a) →
          (∀ k : Fin n, w k ∈ ScaledJet d N (d k / M₃) K_b) →
            (fun z => ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) z * u j z * w k z) ∈
              ScaledJet d N (M₁ / (M₂ * M₃))
                ((n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_f * K_a * K_b)) ∧
        (∀ (L L' : VField n),
          (∀ j : Fin n, L.coeff j ∈ ScaledJet d N (d j / M₂) K_a) →
          (∀ k : Fin n, L'.coeff k ∈ ScaledJet d N (d k / M₃) K_b) →
            CVField.ddbar f (CVField.ofHol L) (CVField.ofBar L') ∈
              ScaledJet d N (M₁ / (M₂ * M₃))
                ((n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_f * K_a * K_b)) := by
    intro f hf
    have hsum_fn :
        ∀ (u w : Fin n → Cn n → ℂ),
          (∀ j : Fin n, u j ∈ ScaledJet d N (d j / M₂) K_a) →
          (∀ k : Fin n, w k ∈ ScaledJet d N (d k / M₃) K_b) →
            (fun z => ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) z * u j z * w k z) ∈
              ScaledJet d N (M₁ / (M₂ * M₃))
                ((n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_f * K_a * K_b) := by
      intro u w hu hw
      have hK_prod :
          (n : ℝ) * ((n : ℝ) * ((4 : ℝ) ^ N * K_f * K_a * K_b)) =
            (n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_f * K_a * K_b := by
        ring
      have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
      have hrow : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          (fun z => ∑ k : Fin n, dz j (dzbar k f) z * u j z * w k z) ∈
            ScaledJet d N (M₁ / (M₂ * M₃))
              ((n : ℝ) * ((4 : ℝ) ^ N * K_f * K_a * K_b)) := by
        intro j _
        have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            (fun z => dz j (dzbar k f) z * u j z * w k z) ∈
              ScaledJet d N (M₁ / (M₂ * M₃)) ((4 : ℝ) ^ N * K_f * K_a * K_b) := by
          intro k _
          have hdzb : dzbar k f ∈ ScaledJet d (N + 1) (M₁ / d k) K_f :=
            ScaledJet.dzbar k hf
          have hdzdzb : dz j (dzbar k f) ∈ ScaledJet d N ((M₁ / d k) / d j) K_f :=
            ScaledJet.dz j hdzb
          have hprod1 := ScaledJet.mul hd.nonneg
            (div_nonneg (div_nonneg hM₁.le (hd.nonneg k)) (hd.nonneg j))
            (div_nonneg (hd.nonneg j) hM₂.le) hKf hKa hdzdzb (hu j)
          have hprod2 := ScaledJet.mul hd.nonneg
            (mul_nonneg (div_nonneg (div_nonneg hM₁.le (hd.nonneg k)) (hd.nonneg j))
              (div_nonneg (hd.nonneg j) hM₂.le))
            (div_nonneg (hd.nonneg k) hM₃.le)
            (by positivity) hKb hprod1 (hw k)
          have hscale :
              ((M₁ / d k / d j) * (d j / M₂)) * (d k / M₃) = M₁ / (M₂ * M₃) := by
            have hdj : d j ≠ 0 := hd.ne_zero j
            have hdk : d k ≠ 0 := hd.ne_zero k
            field_simp
          have hconst :
              (2 : ℝ) ^ N * ((2 : ℝ) ^ N * K_f * K_a) * K_b =
                (4 : ℝ) ^ N * K_f * K_a * K_b := by
            have h24 : (2 : ℝ) ^ N * (2 : ℝ) ^ N = (4 : ℝ) ^ N := by
              rw [← mul_pow]
              norm_num
            calc (2 : ℝ) ^ N * ((2 : ℝ) ^ N * K_f * K_a) * K_b
                = ((2 : ℝ) ^ N * (2 : ℝ) ^ N) * K_f * K_a * K_b := by ring
              _ = (4 : ℝ) ^ N * K_f * K_a * K_b := by rw [h24]
          rwa [hscale, hconst] at hprod2
        have hsum_k := scaledJet_sum_const hd.nonneg Finset.univ
          (fun k z => dz j (dzbar k f) z * u j z * w k z) hterm
        rwa [hcard] at hsum_k
      have hsum_j := scaledJet_sum_const hd.nonneg Finset.univ
        (fun j z => ∑ k : Fin n, dz j (dzbar k f) z * u j z * w k z) hrow
      rwa [hcard, hK_prod] at hsum_j
    refine ⟨hsum_fn, ?_⟩
    intro L L' hL hL'
    have hddbar :
        CVField.ddbar f (CVField.ofHol L) (CVField.ofBar L') =
          fun z => ∑ j : Fin n, ∑ k : Fin n,
            dz j (dzbar k f) z * L.coeff j z * conj (L'.coeff k z) := by
      funext z
      exact ddbar_ofHol_ofBar_sum f L L' z
    rw [hddbar]
    exact hsum_fn L.coeff (fun k z => conj (L'.coeff k z)) hL
      (fun k => ScaledJet.conjFn (hL' k))
  exact ⟨hstep1, hstep2⟩

end Catlin.C87
