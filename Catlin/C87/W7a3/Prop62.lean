import Catlin.C87.W7a3.EpsSixTwo
import Catlin.C87.W7a3.ScaledMatrixInverse
import Catlin.C87.W7a3.DetLipschitz
import Catlin.C87.W7a3.ScaleFacts
import Catlin.C87.W7a1.JetsAtZero
import Catlin.C87.W7a1.DerivBounds

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C87

private theorem scaledJet_sum_const {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j)
    {N : ℕ} {A C : ℝ} {ι : Type*} (s : Finset ι) (g : ι → Cn n → ℂ)
    (hg : ∀ i ∈ s, g i ∈ ScaledJet d N A C) :
    (fun z => ∑ i ∈ s, g i z) ∈ ScaledJet d N A ((s.card : ℝ) * C) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ScaledJet.zero_mem hd N (by simp)
  | @insert a s ha ih =>
    have hcard : ((insert a s).card : ℝ) * C = C + (s.card : ℝ) * C := by
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    have hsum_fn : (fun z => ∑ i ∈ insert a s, g i z) = g a + (fun z => ∑ i ∈ s, g i z) := by
      funext z
      exact Finset.sum_insert ha
    rw [hsum_fn, hcard]
    exact ScaledJet.add
      (hg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private noncomputable def prop62Entry {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (D : ScaleData S B p v) (η : ℕ) (hη : η ≤ n) (ρ : Fin η) (l : Fin n) (z : Cn n) : ℂ :=
  if ρ.val = 0 then
    dz l (cplx D.r1) z
  else if ρ.val ≤ p then
    ∑ k : Fin n, dz l (dzbar k (cplx D.r1)) z *
      starRingEnd ℂ ((D.L ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hη⟩).coeff k z)
  else
    dz l (cplx (D.rSys ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hη⟩)) z

/-- [c87:prop:6.2] Triangular elimination yielding `a_l ∈ 𝓙^N_d(d_l / d_{η+1}; K_3)` for a `(1,0)` field `L` annihilating `r_1, r_{p+2}, …, r_η` and `∂∂̄r_1`-orthogonal to `L_2, …, L_{p+1}` near `0` (Catlin 1987, Proposition 6.2, pp. 164–166). -/
theorem Prop62 (n N : ℕ) {c_tau c_viii K₁ K₂ : ℝ}
    (hc_tau_pos : 0 < c_tau) (hc_tau_le : c_tau ≤ 1)
    (hc_viii_pos : 0 < c_viii) (hc_viii_le : c_viii ≤ 1)
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) :
    ∃ K₃ : ℝ, 0 ≤ K₃ ∧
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
                ScaledJet D.d N (D.d l / D.d ⟨η, by have := S.one_le_n; omega⟩) K₃ := by
  let K_G : ℝ := (n : ℝ) * (2 : ℝ) ^ N * K₁ ^ 2
  have hK_G_nn : 0 ≤ K_G := by positivity
  have hinv_all : ∀ m : ℕ, ∃ K_inv : ℝ, 0 ≤ K_inv ∧
      ∀ ⦃n' : ℕ⦄ {d : Fin n' → ℝ}, IsScaleVec d →
      ∀ {e : Fin m → ℝ}, (∀ ρ : Fin m, 0 < e ρ) →
      ∀ (G : Cn n' → Matrix (Fin m) (Fin m) ℂ),
        (∀ ρ l : Fin m, (fun z => G z ρ l) ∈ ScaledJet d N (e ρ / e l) K_G) →
        c_viii / 2 ≤ ‖(G 0).det‖ →
        (∃ U : Set (Cn n'), IsOpen U ∧ (0 : Cn n') ∈ U ∧
          (∀ z ∈ U, IsUnit (G z)) ∧
          (∀ l ρ : Fin m, ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ l ρ) U)) ∧
        (∀ l ρ : Fin m, (fun z => (G z)⁻¹ l ρ) ∈ ScaledJet d N (e l / e ρ) K_inv) :=
    fun m => scaledMatrixInverse m N hK_G_nn (half_pos hc_viii_pos)
  choose K_inv_fn hK_inv_nn hK_inv_spec using hinv_all
  let K_inv : ℝ :=
    (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ K_inv_fn
  have hK_inv_nonneg : 0 ≤ K_inv :=
    (hK_inv_nn 0).trans (Finset.le_sup' K_inv_fn (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  let K_head : ℝ := c_tau⁻¹ * (n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_inv * K_G * K₂
  let K_tail : ℝ := c_tau⁻¹ * K₂
  let K₃ : ℝ := max K_head K_tail
  have hK₃_nn : 0 ≤ K₃ := le_trans (by positivity) (le_max_right K_head K_tail)
  refine ⟨K₃, hK₃_nn, ?_⟩
  intro S B p v D hctau hcviii η hp1η hη_le K_r hKr ⟨⟨hr1_N2, hr1_2⟩, hrm_jet⟩ hL_jet
    L U hU_open h0U hL_smooth hL_r1 hL_rm hL_ddbar hL_0 hH4
  obtain ⟨m, rfl⟩ : ∃ m, η = m + 1 := ⟨η - 1, by omega⟩
  have hηn : m + 1 ≤ n := le_trans hη_le (le_trans (min_le_right _ _) (Nat.sub_le _ _))
  have hηv : m + 1 ≤ v := le_trans hη_le (min_le_left _ _)
  let ηFin : Fin n := ⟨m + 1, by have := S.one_le_n; omega⟩
  let G : Cn n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun z => Matrix.of fun ρ l =>
      prop62Entry D (m + 1) hηn ρ ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ z
  let Gflat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun ρ l =>
      if 1 ≤ ρ.val ∧ ρ.val ≤ p ∧ p + 1 ≤ l.val then 0 else G 0 ρ l
  -- Step 1: Linear system on `U`
  have step1 : ∀ (ρ : Fin (m + 1)), ∀ z ∈ U,
      ∑ l : Fin n, prop62Entry D (m + 1) hηn ρ l z * L.coeff l z = 0 := by
    intro ρ z hz
    by_cases hρ0 : ρ.val = 0
    · simp only [prop62Entry, hρ0, ↓reduceIte]
      have heq : (∑ l : Fin n, dz l (cplx D.r1) z * L.coeff l z) = L.apply (cplx D.r1) z := by
        rw [VField.apply_def]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [VField.coeff_apply, mul_comm]
      rw [heq]
      exact hL_r1 z hz
    · by_cases hρp : ρ.val ≤ p
      · simp only [prop62Entry, hρ0, hρp, ↓reduceIte]
        have hρ1 : 1 ≤ ρ.val := Nat.one_le_iff_ne_zero.mpr hρ0
        let j : Fin n := ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
        have heq :
            (∑ l : Fin n,
              (∑ k : Fin n, dz l (dzbar k (cplx D.r1)) z * starRingEnd ℂ ((D.L j).coeff k z)) *
                L.coeff l z) =
              CVField.ddbar (cplx D.r1) (CVField.ofHol L) (CVField.ofBar (D.L j)) z := by
          rw [ddbar_ofHol_ofBar_sum]
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          change dz l (dzbar k (cplx D.r1)) z * starRingEnd ℂ ((D.L j).coeff k z) * L.coeff l z =
            dz l (dzbar k (cplx D.r1)) z * L.coeff l z * starRingEnd ℂ ((D.L j).coeff k z)
          ring
        rw [heq]
        exact hL_ddbar j hρ1 hρp z hz
      · simp only [prop62Entry, hρ0, hρp, ↓reduceIte]
        have hρp1 : p + 1 ≤ ρ.val := by omega
        let ridx : Fin n := ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
        have heq : (∑ l : Fin n, dz l (cplx (D.rSys ridx)) z * L.coeff l z) =
            L.apply (cplx (D.rSys ridx)) z := by
          rw [VField.apply_def]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [VField.coeff_apply, mul_comm]
        rw [heq]
        exact hL_rm ridx hρp1 ρ.isLt z hz
  -- Step 2: Scaled jet amplitudes `G_{ρl} ∈ 𝓙^N_d(d_ρ / d_l; K_G)`
  have step2 : ∀ (ρ : Fin (m + 1)) (l : Fin n),
      prop62Entry D (m + 1) hηn ρ l ∈
        ScaledJet D.d N (D.d ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩ / D.d l) K_G := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.one_le_n
    have h2N1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hK1_le_KG : K₁ ≤ K_G := by
      have h1 : K₁ ≤ K₁ ^ 2 := by nlinarith
      calc K₁ = 1 * 1 * K₁ := by ring
        _ ≤ (n : ℝ) * (2 : ℝ) ^ N * K₁ ^ 2 := by gcongr
    have hK1_nn : 0 ≤ K₁ := by linarith
    intro ρ l
    by_cases hρ0 : ρ.val = 0
    · have hfn : prop62Entry D (m + 1) hηn ρ l = dz l (cplx D.r1) := by
        funext z
        simp [prop62Entry, hρ0]
      have hidx : (⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩ : Fin n) = ⟨0, S.n_pos⟩ :=
        Fin.ext hρ0
      have hdr := ScaledJet.dz l (ScaledJet.mono_order (by omega : N + 1 ≤ N + 2) D.ε K₁ hr1_N2)
      rw [hfn, hidx, D.d_zero]
      exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl hK1_nn
        (div_nonneg D.ε_pos.le (D.d_nonneg l)) le_rfl hK1_le_KG hdr
    · by_cases hρp : ρ.val ≤ p
      · have hρ1 : 1 ≤ ρ.val := Nat.one_le_iff_ne_zero.mpr hρ0
        let j : Fin n := ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
        have hfn : prop62Entry D (m + 1) hηn ρ l =
            fun z => ∑ k : Fin n, dz l (dzbar k (cplx D.r1)) z *
              starRingEnd ℂ ((D.L j).coeff k z) := by
          funext z
          simp [prop62Entry, hρ0, hρp, j]
        have hsqrt_pos : 0 < Real.rpow D.ε (1 / 2) := Real.rpow_pos_of_pos D.ε_pos _
        have hsqrt_sq : Real.rpow D.ε (1 / 2) * Real.rpow D.ε (1 / 2) = D.ε := by
          change D.ε ^ ((1 : ℝ) / 2) * D.ε ^ ((1 : ℝ) / 2) = D.ε
          rw [← Real.rpow_add D.ε_pos]
          norm_num
        have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            (fun z => dz l (dzbar k (cplx D.r1)) z * starRingEnd ℂ ((D.L j).coeff k z)) ∈
              ScaledJet D.d N (D.d j / D.d l) ((2 : ℝ) ^ N * K₁ * K₁) := by
          intro k _
          have h1 := ScaledJet.dz l (ScaledJet.dzbar k hr1_N2)
          have h2 := ScaledJet.conjFn (hL_jet j k hρ1 hρp)
          have hmul := ScaledJet.mul D.isScaleVec_d.nonneg
            (div_nonneg (div_nonneg D.ε_pos.le (D.d_nonneg k)) (D.d_nonneg l))
            (div_nonneg (D.d_nonneg k) hsqrt_pos.le) hK1_nn hK1_nn h1 h2
          have hscale : ((D.ε / D.d k) / D.d l) * (D.d k / Real.rpow D.ε (1 / 2)) =
              D.d j / D.d l := by
            rw [D.d_levi (j := j) hρ1 hρp]
            have hdk : D.d k ≠ 0 := (D.d_pos k).ne'
            have hdl : D.d l ≠ 0 := (D.d_pos l).ne'
            have hs : Real.rpow D.ε (1 / 2) ≠ 0 := hsqrt_pos.ne'
            calc ((D.ε / D.d k) / D.d l) * (D.d k / Real.rpow D.ε (1 / 2))
                = D.ε / (D.d l * Real.rpow D.ε (1 / 2)) := by field_simp
              _ = (Real.rpow D.ε (1 / 2) * Real.rpow D.ε (1 / 2)) /
                    (D.d l * Real.rpow D.ε (1 / 2)) := by rw [hsqrt_sq]
              _ = Real.rpow D.ε (1 / 2) / D.d l := by field_simp
          rwa [hscale] at hmul
        have hsum := scaledJet_sum_const D.isScaleVec_d.nonneg Finset.univ _ hterm
        have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) * ((2 : ℝ) ^ N * K₁ * K₁) = K_G := by
          simp only [Finset.card_univ, Fintype.card_fin, K_G]
          ring
        rw [hfn]
        change (fun z => ∑ k : Fin n, dz l (dzbar k (cplx D.r1)) z *
            starRingEnd ℂ ((D.L j).coeff k z)) ∈ ScaledJet D.d N (D.d j / D.d l) K_G
        rwa [← hcard]
      · have hρp1 : p + 1 ≤ ρ.val := by omega
        let ridx : Fin n := ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
        have hfn : prop62Entry D (m + 1) hηn ρ l = dz l (cplx (D.rSys ridx)) := by
          funext z
          simp [prop62Entry, hρ0, hρp, ridx]
        have hdr := ScaledJet.dz l (hrm_jet ridx hρp1 ρ.isLt)
        rw [hfn]
        exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl hK1_nn
          (div_nonneg (D.d_nonneg ridx) (D.d_nonneg l)) le_rfl hK1_le_KG hdr
  -- Step 3: Entries of `G(0)`
  have step3 :
      (∀ l : Fin (m + 1), G 0 0 l = if l.val = 0 then 1 else 0) ∧
      (∀ (ρ l : Fin (m + 1)), 1 ≤ ρ.val → ρ.val ≤ p → 1 ≤ l.val → l.val ≤ p →
        G 0 ρ l = starRingEnd ℂ
          ((D.L ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩).coeff
            ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ 0)) ∧
      (∀ (ρ l : Fin (m + 1)), 1 ≤ ρ.val → ρ.val ≤ p → p + 1 ≤ l.val →
        G 0 ρ l = ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
          dz ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ (dzbar k (cplx D.r1)) 0 *
            starRingEnd ℂ ((D.L ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩).coeff k 0)) ∧
      (∀ (ρ l : Fin (m + 1)), p + 1 ≤ ρ.val → ρ ≤ l →
        G 0 ρ l = if ρ = l then 1 else 0) := by
    have hjaz := jetsAtZero D.toApproxBoundarySystem
    have hr1_eq : D.toApproxBoundarySystem.r1 = D.r1 := rfl
    simp only [hr1_eq] at hjaz
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l
      change prop62Entry D (m + 1) hηn 0 ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ 0 = _
      have h0val : (0 : Fin (m + 1)).val = 0 := rfl
      simp only [prop62Entry, h0val, ↓reduceIte]
      by_cases hl0 : l.val = 0
      · have hl_eq : (⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ : Fin n) = ⟨0, S.n_pos⟩ :=
          Fin.ext hl0
        rw [hl_eq]
        simpa [hl0] using hjaz.1.2.1
      · have hl1 : 1 ≤ (⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ : Fin n).val :=
          Nat.one_le_iff_ne_zero.mpr hl0
        simpa [hl0] using hjaz.1.2.2 ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ hl1
    · intro ρ l hρ1 hρp hl1 hlp
      have hρ0 : ρ.val ≠ 0 := by omega
      change prop62Entry D (m + 1) hηn ρ ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ 0 = _
      simp only [prop62Entry, hρ0, hρp, ↓reduceIte]
      let j : Fin n := ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
      let l' : Fin n := ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩
      change ∑ k : Fin n, dz l' (dzbar k (cplx D.r1)) 0 * starRingEnd ℂ ((D.L j).coeff k 0) =
        starRingEnd ℂ ((D.L j).coeff l' 0)
      rw [Finset.sum_eq_single l']
      · have hdiag := hjaz.2.2.1 l' l' hl1 hlp hl1 hlp
        simp only [↓reduceIte] at hdiag
        rw [hdiag, one_mul]
      · intro k _ hkl'
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, S.n_pos⟩ := Fin.ext hk0
          have hjv : j.val < v := lt_of_le_of_lt hρp D.hpv
          have h0 := hjaz.2.2.2.2.1 j hρ1 hjv
          rw [hk_eq, h0, map_zero, mul_zero]
        · by_cases hkp : k.val ≤ p
          · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk0
            have h0 := hjaz.2.2.1 k l' hk1 hkp hl1 hlp
            have hne : l' ≠ k := hkl'.symm
            simp only [hne, ↓reduceIte] at h0
            rw [h0, zero_mul]
          · have hkp1 : p + 1 ≤ k.val := by omega
            have h0 := (hjaz.2.2.2.1 l' k hl1 hlp hkp1).2
            rw [h0, zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ l')).elim
    · intro ρ l hρ1 hρp hlp1
      have hρ0 : ρ.val ≠ 0 := by omega
      change prop62Entry D (m + 1) hηn ρ ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ 0 = _
      simp only [prop62Entry, hρ0, hρp, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkp1 : p + 1 ≤ k.val
      · simp [hkp1]
      · simp only [hkp1, ↓reduceIte]
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, S.n_pos⟩ := Fin.ext hk0
          have hjv : (⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩ : Fin n).val < v :=
            lt_of_le_of_lt hρp D.hpv
          have h0 := hjaz.2.2.2.2.1 ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩ hρ1 hjv
          rw [hk_eq, h0, map_zero, mul_zero]
        · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk0
          have hkp : k.val ≤ p := by omega
          have h0 := (hjaz.2.2.2.1 k ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ hk1 hkp hlp1).1
          rw [h0, zero_mul]
    · intro ρ l hρp1 hρl
      have hρ0 : ρ.val ≠ 0 := by omega
      have hρp : ¬ ρ.val ≤ p := by omega
      change prop62Entry D (m + 1) hηn ρ ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ 0 = _
      simp only [prop62Entry, hρ0, hρp, ↓reduceIte]
      let ridx : Fin n := ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
      let l' : Fin n := ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩
      have hmv : ridx.val < v := lt_of_lt_of_le ρ.isLt hηv
      have hml' : ridx ≤ l' := hρl
      have h6 := hjaz.2.2.2.2.2 ridx l' hρp1 hmv hml'
      have heq_iff : ridx = l' ↔ ρ = l := by simp only [Fin.ext_iff, ridx, l']
      simpa [heq_iff] using h6
  -- Step 4: Comparison matrix determinant `c_viii ≤ ‖det Gflat‖`
  have step4 : c_viii ≤ ‖Gflat.det‖ := by
    have hp_le_m : p ≤ m := by omega
    have h00 : Gflat 0 0 = 1 := by
      have hnot : ¬ (1 ≤ (0 : Fin (m + 1)).val ∧ (0 : Fin (m + 1)).val ≤ p ∧
          p + 1 ≤ (0 : Fin (m + 1)).val) := by simp
      change (if 1 ≤ (0 : Fin (m + 1)).val ∧ (0 : Fin (m + 1)).val ≤ p ∧
          p + 1 ≤ (0 : Fin (m + 1)).val then 0 else G 0 0 0) = 1
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), step3.1 0]
      simp
    have h0l : ∀ l : Fin (m + 1), l ≠ 0 → Gflat 0 l = 0 := by
      intro l hl0
      have hnot : ¬ (1 ≤ (0 : Fin (m + 1)).val ∧ (0 : Fin (m + 1)).val ≤ p ∧
          p + 1 ≤ l.val) := by simp
      change (if 1 ≤ (0 : Fin (m + 1)).val ∧ (0 : Fin (m + 1)).val ≤ p ∧
          p + 1 ≤ l.val then 0 else G 0 0 l) = 0
      have hl_ne : l.val ≠ 0 := fun h => hl0 (Fin.ext h)
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), step3.1 l]
      simp [hl_ne]
    have hUR : ∀ i j : Fin m, i.val < p → p ≤ j.val → Gflat i.succ j.succ = 0 := by
      intro i j hi hj
      have hcond : 1 ≤ i.succ.val ∧ i.succ.val ≤ p ∧ p + 1 ≤ j.succ.val := by
        simp only [Fin.val_succ]
        omega
      change (if 1 ≤ i.succ.val ∧ i.succ.val ≤ p ∧ p + 1 ≤ j.succ.val then 0
          else G 0 i.succ j.succ) = 0
      exact ite_eq_left_iff.mpr (fun h => (h hcond).elim)
    have hU_diag : ∀ i : Fin m, p ≤ i.val → Gflat i.succ i.succ = 1 := by
      intro i hi
      have hnot : ¬ (1 ≤ i.succ.val ∧ i.succ.val ≤ p ∧ p + 1 ≤ i.succ.val) := by
        simp only [Fin.val_succ]
        omega
      change (if 1 ≤ i.succ.val ∧ i.succ.val ≤ p ∧ p + 1 ≤ i.succ.val then 0
          else G 0 i.succ i.succ) = 1
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim),
        step3.2.2.2 i.succ i.succ (by simp; omega) le_rfl]
      simp
    have hU_upper : ∀ i j : Fin m, p ≤ i.val → i < j → Gflat i.succ j.succ = 0 := by
      intro i j hi hij
      have hnot : ¬ (1 ≤ i.succ.val ∧ i.succ.val ≤ p ∧ p + 1 ≤ j.succ.val) := by
        simp only [Fin.val_succ]
        omega
      change (if 1 ≤ i.succ.val ∧ i.succ.val ≤ p ∧ p + 1 ≤ j.succ.val then 0
          else G 0 i.succ j.succ) = 0
      have hij_succ : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hij
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim),
        step3.2.2.2 i.succ j.succ (by simp; omega) hij_succ.le]
      simp [ne_of_lt hij_succ]
    have hdet_red := Catlin.Cited.detLeibniz_pivot0_blockLower_unitDiag hp_le_m Gflat
      h00 h0l hUR hU_diag hU_upper
    have hp_lt_n : p < n := by omega
    have hsub_eq :
        Gflat.submatrix (fun i : Fin p => ⟨i.val + 1, by omega⟩)
            (fun j : Fin p => ⟨j.val + 1, by omega⟩) =
          (leviSubmatrix D.L p hp_lt_n 0).map (starRingEnd ℂ) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.map_apply, leviSubmatrix_apply]
      let ρ : Fin (m + 1) := ⟨i.val + 1, by omega⟩
      let l : Fin (m + 1) := ⟨j.val + 1, by omega⟩
      have hnot : ¬ (1 ≤ ρ.val ∧ ρ.val ≤ p ∧ p + 1 ≤ l.val) := by
        simp only [ρ, l]
        omega
      change (if 1 ≤ ρ.val ∧ ρ.val ≤ p ∧ p + 1 ≤ l.val then 0 else G 0 ρ l) = _
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
      exact step3.2.1 ρ l (by simp [ρ]) (by dsimp [ρ]; omega) (by simp [l]) (by dsimp [l]; omega)
    rw [hdet_red, hsub_eq, Catlin.Cited.detLeibniz_norm_det_map_conj]
    simpa [hcviii] using (D.cl_viii_det 0 zero_mem_unitPolydisc).1
  -- Step 5: Pivot lower bound `c_viii / 2 ≤ ‖det G(0)‖`
  have step5 : c_viii / 2 ≤ ‖(G 0).det‖ := by
    by_cases hηp2 : p + 2 ≤ m + 1
    · let R₀ : ℝ := epsSixTwoR0 n (B.C 0) (B.derivBoundMax n 2)
      have hR₀_ge1 : 1 ≤ R₀ := one_le_epsSixTwoR0 n (B.C 0) (B.derivBoundMax n 2)
      have hB2_le_R₀ : B.derivBoundMax n 2 ≤ R₀ :=
        le_epsSixTwoR0_Bstar2 n (B.C 0) (B.derivBoundMax n 2)
      have hmul_le_R₀ : (n : ℝ) * B.derivBoundMax n 2 * B.C 0 ≤ R₀ :=
        le_epsSixTwoR0_mul n (B.C 0) (B.derivBoundMax n 2)
      have hG0_bound : ∀ ρ l : Fin (m + 1), ‖G 0 ρ l‖ ≤ R₀ := by
        intro ρ l
        by_cases hρ0 : ρ.val = 0
        · have hρ_eq : ρ = 0 := Fin.ext hρ0
          rw [hρ_eq, step3.1 l]
          by_cases hl0 : l.val = 0 <;> simp [hl0, hR₀_ge1, zero_le_one.trans hR₀_ge1]
        · by_cases hρp : ρ.val ≤ p
          · have hρ1 : 1 ≤ ρ.val := Nat.one_le_iff_ne_zero.mpr hρ0
            let j : Fin n := ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
            let l' : Fin n := ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩
            change ‖prop62Entry D (m + 1) hηn ρ l' 0‖ ≤ R₀
            simp only [prop62Entry, hρ0, hρp, ↓reduceIte]
            have hterm : ∀ k : Fin n,
                ‖dz l' (dzbar k (cplx D.r1)) 0 * starRingEnd ℂ ((D.L j).coeff k 0)‖ ≤
                  B.derivBoundMax n 2 * B.C 0 := by
              intro k
              rw [norm_mul, Complex.norm_conj]
              have hdb := (derivBounds D.toApproxBoundarySystem (unitMidx l') (unitMidx k)
                zero_mem_unitPolydisc).1
              have hwirt_eq : dz l' (dzbar k (cplx D.r1)) 0 =
                  wirt (unitMidx l') (unitMidx k) (cplx D.toApproxBoundarySystem.r1) 0 := by
                rw [wirt_single_bar_eq, wirt_unitMidx_left]
                rfl
              have hord_eq : midxAbs (unitMidx l') + midxAbs (unitMidx k) = 2 := by
                simp
              have h1 : ‖dz l' (dzbar k (cplx D.r1)) 0‖ ≤ B.derivBoundMax n 2 := by
                rw [hwirt_eq]
                refine hdb.trans ?_
                rw [hord_eq]
                exact B.le_derivBoundMax n le_rfl
              have hjv : j.val < v := lt_of_le_of_lt hρp D.hpv
              have h2 : ‖(D.L j).coeff k 0‖ ≤ B.C 0 := by
                simpa using D.cl_vii j k hρ1 hjv 0 0 0 zero_mem_unitPolydisc
              exact mul_le_mul h1 h2 (norm_nonneg _) (B.derivBoundMax_pos n 2).le
            calc ‖∑ k : Fin n, dz l' (dzbar k (cplx D.r1)) 0 *
                    starRingEnd ℂ ((D.L j).coeff k 0)‖
                ≤ ∑ k : Fin n, ‖dz l' (dzbar k (cplx D.r1)) 0 *
                    starRingEnd ℂ ((D.L j).coeff k 0)‖ := norm_sum_le _ _
              _ ≤ ∑ _ : Fin n, B.derivBoundMax n 2 * B.C 0 :=
                  Finset.sum_le_sum fun k _ => hterm k
              _ = (n : ℝ) * B.derivBoundMax n 2 * B.C 0 := by simp [mul_assoc]
              _ ≤ R₀ := hmul_le_R₀
          · have hρp1 : p + 1 ≤ ρ.val := by omega
            let ridx : Fin n := ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
            let l' : Fin n := ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩
            change ‖prop62Entry D (m + 1) hηn ρ l' 0‖ ≤ R₀
            simp only [prop62Entry, hρ0, hρp, ↓reduceIte]
            have hrv : ridx.val < v := lt_of_lt_of_le ρ.isLt hηv
            have hdb := (derivBounds D.toApproxBoundarySystem (unitMidx l') 0
              zero_mem_unitPolydisc).2 ridx hρp1 hrv
            have hwirt_eq : dz l' (cplx (D.rSys ridx)) 0 =
                wirt (unitMidx l') 0 (cplx (D.toApproxBoundarySystem.rSys ridx)) 0 := by
              rw [wirt_unitMidx_left]
            have hord_eq : midxAbs (unitMidx l') + midxAbs (0 : Fin n → ℕ) = 1 := by simp
            rw [hwirt_eq]
            refine hdb.trans ?_
            rw [hord_eq]
            exact (B.le_derivBoundMax n (by decide : 1 ≤ 2)).trans hB2_le_R₀
      have hGflat_bound : ∀ ρ l : Fin (m + 1), ‖Gflat ρ l‖ ≤ R₀ := by
        intro ρ l
        change ‖if 1 ≤ ρ.val ∧ ρ.val ≤ p ∧ p + 1 ≤ l.val then 0 else G 0 ρ l‖ ≤ R₀
        split_ifs
        · simpa using zero_le_one.trans hR₀_ge1
        · exact hG0_bound ρ l
      let Mdiff : ℝ := (n : ℝ) * K_r * (c_tau ^ 2)⁻¹ * B.C 0 *
        Real.rpow D.ε (Real.rpow (S.T : ℝ) (-(n : ℝ)))
      have hMdiff_nn : 0 ≤ Mdiff := by
        have hC0 : 0 ≤ B.C 0 := (B.C_pos 0).le
        have hKr0 : 0 ≤ K_r := by linarith
        have hε0 : 0 ≤ Real.rpow D.ε (Real.rpow (S.T : ℝ) (-(n : ℝ))) :=
          Real.rpow_nonneg D.ε_pos.le _
        positivity
      have hdiff_bound : ∀ ρ l : Fin (m + 1), ‖G 0 ρ l - Gflat ρ l‖ ≤ Mdiff := by
        intro ρ l
        by_cases hcond : 1 ≤ ρ.val ∧ ρ.val ≤ p ∧ p + 1 ≤ l.val
        · have hGf : Gflat ρ l = 0 := by
            change (if 1 ≤ ρ.val ∧ ρ.val ≤ p ∧ p + 1 ≤ l.val then 0 else G 0 ρ l) = 0
            exact ite_eq_left_iff.mpr (fun h => (h hcond).elim)
          rw [hGf, sub_zero, step3.2.2.1 ρ l hcond.1 hcond.2.1 hcond.2.2]
          let j : Fin n := ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
          let l' : Fin n := ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩
          let Sfilt : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val)
          have hterm : ∀ k ∈ Sfilt,
              ‖dz l' (dzbar k (cplx D.r1)) 0 * starRingEnd ℂ ((D.L j).coeff k 0)‖ ≤
                K_r * (c_tau ^ 2)⁻¹ * B.C 0 * Real.rpow D.ε (Real.rpow (S.T : ℝ) (-(n : ℝ))) := by
            intro k hk
            have hkp1 : p + 1 ≤ k.val := (Finset.mem_filter.mp hk).2
            rw [norm_mul, Complex.norm_conj]
            have hdr := ScaledJet.norm_eval_zero_le (ScaledJet.dz l' (ScaledJet.dzbar k hr1_2))
            have hdr_eq : (D.ε / D.d k) / D.d l' = D.ε / (D.d l' * D.d k) := by
              have hdk : D.d k ≠ 0 := (D.d_pos k).ne'
              have hdl' : D.d l' ≠ 0 := (D.d_pos l').ne'
              field_simp
            rw [hdr_eq] at hdr
            have hsf := (scaleFacts D).2.2.2 (by omega : p + 2 ≤ v) l' k hcond.2.2 hkp1
            have hexp : Real.rpow (S.T : ℝ) (-(n : ℝ)) = ((S.T : ℝ) ^ n)⁻¹ := by
              change (S.T : ℝ) ^ (-(n : ℝ)) = ((S.T : ℝ) ^ n)⁻¹
              rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
            rw [hctau, ← hexp] at hsf
            have h1 : ‖dz l' (dzbar k (cplx D.r1)) 0‖ ≤
                K_r * ((c_tau ^ 2)⁻¹ * Real.rpow D.ε (Real.rpow (S.T : ℝ) (-(n : ℝ)))) :=
              hdr.trans (mul_le_mul_of_nonneg_left hsf (by linarith))
            have hjv : j.val < v := lt_of_le_of_lt hcond.2.1 D.hpv
            have h2 : ‖(D.L j).coeff k 0‖ ≤ B.C 0 := by
              simpa using D.cl_vii j k hcond.1 hjv 0 0 0 zero_mem_unitPolydisc
            have h12 := mul_le_mul h1 h2 (norm_nonneg _)
              (mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.mpr (sq_nonneg c_tau))
                (Real.rpow_nonneg D.ε_pos.le _)))
            linarith [h12]
          have hcard : (Sfilt.card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.card_le_univ Sfilt).trans (by simp)
          have hitem_nn : 0 ≤ K_r * (c_tau ^ 2)⁻¹ * B.C 0 *
              Real.rpow D.ε (Real.rpow (S.T : ℝ) (-(n : ℝ))) := by
            have hC0 : 0 ≤ B.C 0 := (B.C_pos 0).le
            have hKr0 : 0 ≤ K_r := by linarith
            have hε0 : 0 ≤ Real.rpow D.ε (Real.rpow (S.T : ℝ) (-(n : ℝ))) :=
              Real.rpow_nonneg D.ε_pos.le _
            positivity
          calc ‖∑ k ∈ Sfilt, dz l' (dzbar k (cplx D.r1)) 0 *
                  starRingEnd ℂ ((D.L j).coeff k 0)‖
              ≤ ∑ k ∈ Sfilt, ‖dz l' (dzbar k (cplx D.r1)) 0 *
                  starRingEnd ℂ ((D.L j).coeff k 0)‖ := norm_sum_le _ _
            _ ≤ ∑ _ ∈ Sfilt, K_r * (c_tau ^ 2)⁻¹ * B.C 0 *
                  Real.rpow D.ε (Real.rpow (S.T : ℝ) (-(n : ℝ))) :=
                Finset.sum_le_sum hterm
            _ = (Sfilt.card : ℝ) * (K_r * (c_tau ^ 2)⁻¹ * B.C 0 *
                  Real.rpow D.ε (Real.rpow (S.T : ℝ) (-(n : ℝ)))) := by simp
            _ ≤ (n : ℝ) * (K_r * (c_tau ^ 2)⁻¹ * B.C 0 *
                  Real.rpow D.ε (Real.rpow (S.T : ℝ) (-(n : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard hitem_nn
            _ = Mdiff := by dsimp [Mdiff]; ring
        · have hGf : Gflat ρ l = G 0 ρ l := by
            change (if 1 ≤ ρ.val ∧ ρ.val ≤ p ∧ p + 1 ≤ l.val then 0 else G 0 ρ l) = G 0 ρ l
            exact ite_eq_right_iff.mpr (fun h => (hcond h).elim)
          rw [hGf, sub_self, norm_zero]
          exact hMdiff_nn
      have hdlip := detLipschitz (G 0) Gflat hR₀_ge1 hG0_bound hGflat_bound
      have hsup_le :
          (((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).sup
            (fun q => ‖G 0 q.1 q.2 - Gflat q.1 q.2‖₊) : NNReal) : ℝ) ≤ Mdiff := by
        let Mnn : NNReal := ⟨Mdiff, hMdiff_nn⟩
        have hnn : (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).sup
            (fun q => ‖G 0 q.1 q.2 - Gflat q.1 q.2‖₊) ≤ Mnn := by
          refine Finset.sup_le fun q _ => ?_
          refine NNReal.coe_le_coe.mp ?_
          change (‖G 0 q.1 q.2 - Gflat q.1 q.2‖₊ : ℝ) ≤ Mdiff
          simpa using hdiff_bound q.1 q.2
        exact NNReal.coe_le_coe.mpr hnn
      have hm_le_n : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hηn
      have hfact_le : (((m + 1).factorial : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hηn
      have hpow_le : R₀ ^ (m + 1 - 1) ≤ R₀ ^ (n - 1) :=
        pow_le_pow_right₀ hR₀_ge1 (by omega)
      have hKr_pos : 0 < K_r := by linarith
      have hpiv := epsSixTwo_pivot_bound S.one_le_n S.one_le_T hc_tau_pos hc_viii_pos
        hKr_pos (B.C_pos 0) D.ε_pos.le (by simpa [hctau, hcviii] using hH4 hηp2)
      have hdet_diff : ‖(G 0).det - Gflat.det‖ ≤ c_viii / 2 := by
        calc ‖(G 0).det - Gflat.det‖
            ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1).factorial : ℕ) : ℝ) * R₀ ^ (m + 1 - 1) *
                (((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).sup
                  (fun q => ‖G 0 q.1 q.2 - Gflat q.1 q.2‖₊) : NNReal) : ℝ) := hdlip
          _ ≤ (n : ℝ) * (n.factorial : ℝ) * R₀ ^ (n - 1) * Mdiff := by gcongr
          _ ≤ c_viii / 2 := hpiv
      have hrev : ‖Gflat.det‖ - ‖(G 0).det‖ ≤ ‖(G 0).det - Gflat.det‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      linarith
    · have hG_eq : G 0 = Gflat := by
        ext ρ l
        have hnot : ¬ (1 ≤ ρ.val ∧ ρ.val ≤ p ∧ p + 1 ≤ l.val) := by omega
        change G 0 ρ l = if 1 ≤ ρ.val ∧ ρ.val ≤ p ∧ p + 1 ≤ l.val then 0 else G 0 ρ l
        exact (ite_eq_right_iff.mpr (fun h => (hnot h).elim)).symm
      rw [hG_eq]
      linarith [step4]
  -- Step 6: Local inversion and linear solve formula near `0`
  have step6 :
      (∀ (l ρ : Fin (m + 1)), (fun z => (G z)⁻¹ l ρ) ∈
        ScaledJet D.d N
          (D.d ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ /
            D.d ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩) K_inv) ∧
      (∀ (l : Fin (m + 1)), L.coeff ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ =ᶠ[nhds (0 : Cn n)]
        fun z => - ∑ ρ : Fin (m + 1),
          ∑ l' ∈ Finset.univ.filter (fun l' : Fin n => m + 1 ≤ l'.val),
            (G z)⁻¹ l ρ * prop62Entry D (m + 1) hηn ρ l' z * L.coeff l' z) := by
    let e : Fin (m + 1) → ℝ := fun ρ => D.d ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩
    have he : ∀ ρ : Fin (m + 1), 0 < e ρ := fun ρ => D.d_pos _
    obtain ⟨⟨U_inv, hU_inv_open, h0U_inv, hU_inv_unit, _⟩, hGinv_jet⟩ :=
      hK_inv_spec (m + 1) D.isScaleVec_d he G
        (fun ρ l => step2 ρ ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩) step5
    have hKinv_le : K_inv_fn (m + 1) ≤ K_inv :=
      Finset.le_sup' K_inv_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hηn))
    refine ⟨fun l ρ => ?_, fun l => ?_⟩
    · exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl (hK_inv_nn (m + 1))
        (div_nonneg (he l).le (he ρ).le) le_rfl hKinv_le (hGinv_jet l ρ)
    · filter_upwards [(hU_open.inter hU_inv_open).mem_nhds ⟨h0U, h0U_inv⟩] with z hz
      let x : Fin (m + 1) → ℂ := fun l₁ => L.coeff ⟨l₁.val, Nat.lt_of_lt_of_le l₁.isLt hηn⟩ z
      let tailSet : Finset (Fin n) := Finset.univ.filter (fun l' : Fin n => m + 1 ≤ l'.val)
      let y : Fin (m + 1) → ℂ := fun ρ => - ∑ l' ∈ tailSet, prop62Entry D (m + 1) hηn ρ l' z * L.coeff l' z
      have hlin : Matrix.mulVec (G z) x = y := by
        ext ρ
        have hs1 := step1 ρ z hz.1
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun l' : Fin n => l'.val < m + 1) (fun l' => prop62Entry D (m + 1) hηn ρ l' z * L.coeff l' z)
        rw [hs1] at hsplit
        have hhead :
            (∑ l' ∈ Finset.univ.filter (fun l' : Fin n => l'.val < m + 1),
              prop62Entry D (m + 1) hηn ρ l' z * L.coeff l' z) =
              ∑ l₁ : Fin (m + 1), G z ρ l₁ * x l₁ := by
          symm
          refine Finset.sum_bij (fun l₁ _ => ⟨l₁.val, Nat.lt_of_lt_of_le l₁.isLt hηn⟩)
            (fun l₁ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₁.isLt⟩)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
            (fun l' hl' => ⟨⟨l'.val, (Finset.mem_filter.mp hl').2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        have htail_eq :
            (∑ l' ∈ Finset.univ.filter (fun l' : Fin n => ¬ l'.val < m + 1),
              prop62Entry D (m + 1) hηn ρ l' z * L.coeff l' z) =
                ∑ l' ∈ tailSet, prop62Entry D (m + 1) hηn ρ l' z * L.coeff l' z := by
          have hf_eq : Finset.univ.filter (fun l' : Fin n => ¬ l'.val < m + 1) = tailSet := by
            ext l'; simp [tailSet]
          rw [hf_eq]
        rw [hhead, htail_eq] at hsplit
        exact eq_neg_of_add_eq_zero_left hsplit
      have hdet_unit : IsUnit (G z).det := by
        have hu := hU_inv_unit z hz.2
        rwa [Matrix.isUnit_iff_isUnit_det] at hu
      have hmul_inv : (G z)⁻¹ * G z = 1 := Matrix.nonsing_inv_mul (G z) hdet_unit
      have hx_eq : x = Matrix.mulVec (G z)⁻¹ y := by
        calc x = Matrix.mulVec (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) x :=
              (Matrix.one_mulVec x).symm
          _ = Matrix.mulVec ((G z)⁻¹ * G z) x := by rw [hmul_inv]
          _ = Matrix.mulVec (G z)⁻¹ (Matrix.mulVec (G z) x) :=
              (Matrix.mulVec_mulVec x (G z)⁻¹ (G z)).symm
          _ = Matrix.mulVec (G z)⁻¹ y := by rw [hlin]
      have hxl := congrFun hx_eq l
      change L.coeff ⟨l.val, Nat.lt_of_lt_of_le l.isLt hηn⟩ z =
        ∑ ρ : Fin (m + 1), (G z)⁻¹ l ρ * y ρ at hxl
      rw [hxl]
      simp only [y, tailSet, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, ← mul_assoc]
  have hL_orig : ∀ l : Fin n, L.coeff l ∈ ScaledJet D.d N 1 K₂ := fun l =>
    ScaledJet.of_origin_bound D.isScaleVec_d (by linarith)
      (SmoothNear.of_contDiffOn (hL_smooth l) hU_open h0U) (hL_0 l)
  -- Step 7: Head coefficients `l < η`
  have step7 : ∀ (l : Fin n), l.val < m + 1 →
      L.coeff l ∈ ScaledJet D.d N (D.d l / D.d ηFin) K₃ := by
    intro l hl
    let l₀ : Fin (m + 1) := ⟨l.val, hl⟩
    let tailSet : Finset (Fin n) := Finset.univ.filter (fun l' : Fin n => m + 1 ≤ l'.val)
    have hdη_pos : 0 < D.d ηFin := D.d_pos ηFin
    have hK_term_nn : 0 ≤ (4 : ℝ) ^ N * K_inv * K_G * K₂ := by positivity
    have hterm : ∀ p' ∈ (Finset.univ : Finset (Fin (m + 1))) ×ˢ tailSet,
        (fun z => (G z)⁻¹ l₀ p'.1 * prop62Entry D (m + 1) hηn p'.1 p'.2 z * L.coeff p'.2 z) ∈
          ScaledJet D.d N (c_tau⁻¹ * (D.d l / D.d ηFin)) ((4 : ℝ) ^ N * K_inv * K_G * K₂) := by
      intro p' hp'
      let ρ := p'.1
      let l' := p'.2
      have hl' : m + 1 ≤ l'.val := (Finset.mem_filter.mp (Finset.mem_product.mp hp').2).2
      have h1 := step6.1 l₀ ρ
      have h2 := step2 ρ l'
      have h3 := hL_orig l'
      have h12 := ScaledJet.mul D.isScaleVec_d.nonneg
        (div_nonneg (D.d_nonneg _) (D.d_nonneg _))
        (div_nonneg (D.d_nonneg _) (D.d_nonneg _))
        hK_inv_nonneg hK_G_nn h1 h2
      have h123 := ScaledJet.mul D.isScaleVec_d.nonneg
        (mul_nonneg (div_nonneg (D.d_nonneg _) (D.d_nonneg _))
          (div_nonneg (D.d_nonneg _) (D.d_nonneg _)))
        zero_le_one (by positivity) (by linarith) h12 h3
      have hscale_eq :
          ((D.d ⟨l₀.val, Nat.lt_of_lt_of_le l₀.isLt hηn⟩ /
              D.d ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩) *
            (D.d ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩ / D.d l')) * 1 =
            D.d l / D.d l' := by
        have hl_eq : (⟨l₀.val, Nat.lt_of_lt_of_le l₀.isLt hηn⟩ : Fin n) = l := Fin.ext rfl
        have hdρ : D.d ⟨ρ.val, Nat.lt_of_lt_of_le ρ.isLt hηn⟩ ≠ 0 := (D.d_pos _).ne'
        have hdl' : D.d l' ≠ 0 := (D.d_pos l').ne'
        rw [hl_eq]
        field_simp
      have hC_eq :
          (2 : ℝ) ^ N * ((2 : ℝ) ^ N * K_inv * K_G) * K₂ = (4 : ℝ) ^ N * K_inv * K_G * K₂ := by
        have h24 : (2 : ℝ) ^ N * (2 : ℝ) ^ N = (4 : ℝ) ^ N := by
          rw [← mul_pow]
          norm_num
        calc (2 : ℝ) ^ N * ((2 : ℝ) ^ N * K_inv * K_G) * K₂
            = ((2 : ℝ) ^ N * (2 : ℝ) ^ N) * K_inv * K_G * K₂ := by ring
          _ = (4 : ℝ) ^ N * K_inv * K_G * K₂ := by rw [h24]
      rw [hscale_eq, hC_eq] at h123
      have hscale_lb : c_tau * D.d ηFin ≤ D.d l' := by
        simpa [hctau, ηFin] using (scaleFacts D).2.2.1 (m + 1) (by omega) hη_le l' hl'
      have hscale_le : D.d l / D.d l' ≤ c_tau⁻¹ * (D.d l / D.d ηFin) := by
        have hctd_pos : 0 < c_tau * D.d ηFin := mul_pos hc_tau_pos hdη_pos
        calc D.d l / D.d l'
            ≤ D.d l / (c_tau * D.d ηFin) := div_le_div_of_nonneg_left (D.d_nonneg l) hctd_pos hscale_lb
          _ = c_tau⁻¹ * (D.d l / D.d ηFin) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
              ring
      exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl hK_term_nn
        (mul_nonneg (inv_nonneg.mpr hc_tau_pos.le) (div_nonneg (D.d_nonneg l) hdη_pos.le))
        hscale_le le_rfl h123
    have hsum := scaledJet_sum_const D.isScaleVec_d.nonneg
      ((Finset.univ : Finset (Fin (m + 1))) ×ˢ tailSet) _ hterm
    have hsum_eq :
        (fun z => ∑ p' ∈ (Finset.univ : Finset (Fin (m + 1))) ×ˢ tailSet,
          (G z)⁻¹ l₀ p'.1 * prop62Entry D (m + 1) hηn p'.1 p'.2 z * L.coeff p'.2 z) =
          fun z => ∑ ρ : Fin (m + 1), ∑ l' ∈ tailSet,
            (G z)⁻¹ l₀ ρ * prop62Entry D (m + 1) hηn ρ l' z * L.coeff l' z := by
      funext z
      exact Finset.sum_product' Finset.univ tailSet
        (fun ρ l' => (G z)⁻¹ l₀ ρ * prop62Entry D (m + 1) hηn ρ l' z * L.coeff l' z)
    rw [hsum_eq] at hsum
    have hneg := ScaledJet.neg hsum
    have hcard_le : (((Finset.univ : Finset (Fin (m + 1))) ×ˢ tailSet).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : ((Finset.univ : Finset (Fin (m + 1))).card) ≤ n := by
        simpa using hηn
      have h2 : tailSet.card ≤ n := (Finset.card_le_univ tailSet).trans (by simp)
      have hprod : ((Finset.univ : Finset (Fin (m + 1))) ×ˢ tailSet).card ≤ n * n := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul h1 h2
      have hreal : ((((Finset.univ : Finset (Fin (m + 1))) ×ˢ tailSet).card : ℕ) : ℝ) ≤
          ((n * n : ℕ) : ℝ) := by exact_mod_cast hprod
      simpa [Nat.cast_mul, sq] using hreal
    have hK_le :
        (((Finset.univ : Finset (Fin (m + 1))) ×ˢ tailSet).card : ℝ) *
            ((4 : ℝ) ^ N * K_inv * K_G * K₂) ≤
          (n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_inv * K_G * K₂ := by
      calc (((Finset.univ : Finset (Fin (m + 1))) ×ˢ tailSet).card : ℝ) *
              ((4 : ℝ) ^ N * K_inv * K_G * K₂)
          ≤ (n : ℝ) ^ 2 * ((4 : ℝ) ^ N * K_inv * K_G * K₂) :=
              mul_le_mul_of_nonneg_right hcard_le hK_term_nn
        _ = (n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_inv * K_G * K₂ := by ring
    have hneg_mono := ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
      (mul_nonneg (Nat.cast_nonneg _) hK_term_nn)
      (mul_nonneg (inv_nonneg.mpr hc_tau_pos.le) (div_nonneg (D.d_nonneg l) hdη_pos.le))
      le_rfl hK_le hneg
    rw [ScaledJet.rescale] at hneg_mono
    have hKhead_eq : c_tau⁻¹ * ((n : ℝ) ^ 2 * (4 : ℝ) ^ N * K_inv * K_G * K₂) = K_head := by
      dsimp [K_head]; ring
    rw [hKhead_eq] at hneg_mono
    have hsm : SmoothNear (L.coeff l) 0 :=
      SmoothNear.of_contDiffOn (hL_smooth l) hU_open h0U
    have hev : (fun z => - ∑ ρ : Fin (m + 1), ∑ l' ∈ tailSet,
          (G z)⁻¹ l₀ ρ * prop62Entry D (m + 1) hηn ρ l' z * L.coeff l' z) =ᶠ[nhds (0 : Cn n)]
        L.coeff l := (step6.2 l₀).symm
    have hmem_head := ScaledJet.congr_of_eventuallyEq hneg_mono hsm hev
    exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl (by positivity)
      (div_nonneg (D.d_nonneg l) hdη_pos.le) le_rfl (le_max_left K_head K_tail) hmem_head
  -- Step 8: Tail coefficients `η ≤ l`
  have step8 : ∀ (l : Fin n), m + 1 ≤ l.val →
      L.coeff l ∈ ScaledJet D.d N (D.d l / D.d ηFin) K₃ := by
    intro l hl
    have hscale_lb : c_tau * D.d ηFin ≤ D.d l := by
      simpa [hctau, ηFin] using (scaleFacts D).2.2.1 (m + 1) (by omega) hη_le l hl
    have hdη_pos : 0 < D.d ηFin := D.d_pos ηFin
    have h1_le : 1 ≤ c_tau⁻¹ * (D.d l / D.d ηFin) := by
      have hdiv : c_tau ≤ D.d l / D.d ηFin := (le_div_iff₀ hdη_pos).mpr hscale_lb
      calc (1 : ℝ) = c_tau⁻¹ * c_tau := (inv_mul_cancel₀ hc_tau_pos.ne').symm
        _ ≤ c_tau⁻¹ * (D.d l / D.d ηFin) :=
            mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hc_tau_pos.le)
    have hmono := ScaledJet.mono D.isScaleVec_d.nonneg le_rfl (by linarith)
      (by positivity) h1_le le_rfl (hL_orig l)
    rw [ScaledJet.rescale] at hmono
    exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl (by positivity)
      (div_nonneg (D.d_nonneg l) hdη_pos.le) le_rfl (le_max_right K_head K_tail) hmono
  intro l
  by_cases hl : l.val < m + 1
  · exact step7 l hl
  · exact step8 l (Nat.le_of_not_lt hl)

end Catlin.C87
