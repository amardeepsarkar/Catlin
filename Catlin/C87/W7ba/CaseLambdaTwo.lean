import Catlin.C87.W7ba.RescaledClass
import Catlin.Cited.Hermitian
import Catlin.Cited.LeibnizWirtinger

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

private theorem cplx_two_re_eq {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => 2 * (w i).re) = fun w => w i + conj (w i) := by
  funext w
  apply Complex.ext <;> (simp; try ring)

private theorem cplx_normSq_eq {n : ℕ} (i : Fin n) :
    cplx (fun w : Cn n => ‖w i‖ ^ 2) = fun w => w i * conj (w i) := by
  funext w
  rw [cplx_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem dz_coord_conj {n : ℕ} (j i : Fin n) (x : Cn n) :
    dz j (fun w : Cn n => conj (w i)) x = 0 := by
  rw [← Complex.conj_conj (dz j (fun w : Cn n => conj (w i)) x), conj_dz]
  have hid : (fun y : Cn n => conj (conj (y i))) = fun y => y i := by
    funext y; simp
  rw [hid, dzbar_coord, map_zero]

private theorem dzbar_coord_conj {n : ℕ} (j i : Fin n) (x : Cn n) :
    dzbar j (fun w : Cn n => conj (w i)) x = if i = j then 1 else 0 := by
  rw [← Complex.conj_conj (dzbar j (fun w : Cn n => conj (w i)) x), conj_dzbar]
  have hid : (fun y : Cn n => conj (conj (y i))) = fun y => y i := by
    funext y; simp
  rw [hid, dz_coord]
  by_cases hij : i = j <;> simp [hij]

private theorem dz_two_re {n : ℕ} (k i : Fin n) (x : Cn n) :
    dz k (cplx (fun w : Cn n => 2 * (w i).re)) x = if i = k then 1 else 0 := by
  rw [cplx_two_re_eq]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) x :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x h1
  change dz k ((fun w => w i) + (fun w => conj (w i))) x = _
  rw [dz_add k h1 h2, dz_coord, dz_coord_conj, add_zero]

private theorem dzbar_two_re {n : ℕ} (m i : Fin n) (x : Cn n) :
    dzbar m (cplx (fun w : Cn n => 2 * (w i).re)) x = if i = m then 1 else 0 := by
  rw [cplx_two_re_eq]
  have h1 : DifferentiableAt ℝ (fun w : Cn n => w i) x :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : Cn n => conj (w i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x h1
  change dzbar m ((fun w => w i) + (fun w => conj (w i))) x = _
  rw [dzbar_add m h1 h2, dzbar_coord, dzbar_coord_conj, zero_add]

private theorem dz_norm_sq_eq {n : ℕ} (k i : Fin n) :
    dz k (cplx (fun w : Cn n => ‖w i‖ ^ 2)) = fun w => if i = k then conj (w i) else 0 := by
  funext w
  rw [cplx_normSq_eq]
  have h1 : DifferentiableAt ℝ (fun y : Cn n => y i) w :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Cn n => starRingEnd ℂ (y i)) w :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp w h1
  have hdz := dz_mul (j := k) (f := fun y : Cn n => y i)
    (g := fun y : Cn n => starRingEnd ℂ (y i)) h1 h2
  change dz k (fun y : Cn n => y i * starRingEnd ℂ (y i)) w = _
  rw [hdz, dz_coord, dz_coord_conj]
  by_cases hik : i = k <;> simp [hik]

private theorem dz_norm_sq_zero {n : ℕ} (k i : Fin n) :
    dz k (cplx (fun w : Cn n => ‖w i‖ ^ 2)) 0 = 0 := by
  rw [dz_norm_sq_eq]
  simp

private theorem dzbar_norm_sq_eq {n : ℕ} (m i : Fin n) :
    dzbar m (cplx (fun w : Cn n => ‖w i‖ ^ 2)) = fun w => if i = m then w i else 0 := by
  funext w
  rw [cplx_normSq_eq]
  have h1 : DifferentiableAt ℝ (fun y : Cn n => y i) w :=
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Cn n => starRingEnd ℂ (y i)) w :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp w h1
  have hdzbar := dzbar_mul (j := m) (f := fun y : Cn n => y i)
    (g := fun y : Cn n => starRingEnd ℂ (y i)) h1 h2
  change dzbar m (fun y : Cn n => y i * starRingEnd ℂ (y i)) w = _
  rw [hdzbar, dzbar_coord, dzbar_coord_conj]
  by_cases him : i = m <;> simp [him]

private theorem dz_dzbar_norm_sq {n : ℕ} (k m i : Fin n) (x : Cn n) :
    dz k (dzbar m (cplx (fun w : Cn n => ‖w i‖ ^ 2))) x = if i = m ∧ i = k then 1 else 0 := by
  rw [dzbar_norm_sq_eq]
  by_cases him : i = m
  · simp [him, dz_coord]
  · simp only [him, false_and, ↓reduceIte]
    exact dz_const k 0 x

private theorem dz_dz_two_re {n : ℕ} (a b i : Fin n) (x : Cn n) :
    dz a (dz b (cplx (fun w : Cn n => 2 * (w i).re))) x = 0 := by
  have hconst : dz b (cplx (fun w : Cn n => 2 * (w i).re)) =
      fun _ => if i = b then (1 : ℂ) else 0 := by
    funext w; exact dz_two_re b i w
  rw [hconst, dz_const]

private theorem dz_dz_norm_sq {n : ℕ} (a b i : Fin n) (x : Cn n) :
    dz a (dz b (cplx (fun w : Cn n => ‖w i‖ ^ 2))) x = 0 := by
  rw [dz_norm_sq_eq]
  by_cases hib : i = b
  · simp [hib, dz_coord_conj]
  · simp only [hib, ↓reduceIte]
    exact dz_const a 0 x

private theorem midxAbs_eq_one_exists {n : ℕ} {γ : Fin n → ℕ} (h : midxAbs γ = 1) :
    ∃ a : Fin n, γ = unitMidx a := by
  have hne : ∃ a : Fin n, γ a ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : midxAbs γ = 0 := Finset.sum_eq_zero fun i _ => hall i
    omega
  obtain ⟨a, ha⟩ := hne
  have ha1 : γ a = 1 := by
    have hle : γ a ≤ midxAbs γ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  refine ⟨a, funext fun i => ?_⟩
  by_cases hia : i = a
  · subst hia; simp [unitMidx, ha1]
  · have hle : γ a + γ i ≤ midxAbs γ := by
      have h2 := (Finset.add_sum_erase Finset.univ γ (Finset.mem_univ a)).symm
      have h1 : γ i ≤ ∑ j ∈ Finset.univ.erase a, γ j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩)
      show γ a + γ i ≤ midxAbs γ
      unfold midxAbs at h2 ⊢
      omega
    have hi0 : γ i = 0 := by omega
    simp [unitMidx, hia, hi0]

private theorem midxAbs_eq_two_exists {n : ℕ} {γ : Fin n → ℕ} (h : midxAbs γ = 2) :
    ∃ a b : Fin n, γ = unitMidx a + unitMidx b := by
  have hne : ∃ a : Fin n, 0 < γ a := by
    by_contra hall
    push Not at hall
    have h0 : midxAbs γ = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨a, ha⟩ := hne
  let γ' : Fin n → ℕ := fun i => if i = a then γ a - 1 else γ i
  have hγ_eq : γ = γ' + unitMidx a := by
    funext i
    by_cases hia : i = a
    · subst hia; simp only [γ', Pi.add_apply, unitMidx_self, ↓reduceIte]; omega
    · simp [γ', unitMidx_ne hia, hia]
  have hsum' : midxAbs γ' = 1 := by
    have hadd : midxAbs γ = midxAbs γ' + midxAbs (unitMidx a) := by
      rw [hγ_eq]
      simp [midxAbs, Finset.sum_add_distrib]
    rw [h, midxAbs_unitMidx] at hadd
    omega
  obtain ⟨b, hb⟩ := midxAbs_eq_one_exists hsum'
  exact ⟨b, a, by rw [hγ_eq, hb]⟩

/-- [c87:aux:W7b-case-lambda2] For a limit system with `λ_{v+1} = 2` whose `(v + 1)`-admissible ordered weight-`1` list evaluations `(7.5)` vanish for all `θ ∈ S^{2(n-v)-1}`, every weight-`1` tail derivative `D^α D̄^β S_1(0)` (`|α + β|_{Λ̃} = 1`, `|α + β|'' > 0`) vanishes, contradicting `(7.6)`. -/
theorem caseLambdaTwo {n T v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {Λ_ext : _root_.List ℝ} (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
    (hΛ_two : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2)
    (hlam2 : Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) = 2)
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    {w_sys : Fin n → C84.Word n}
    (hS1_smooth : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n))
    (hS2_zero : S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0)
    (hS2_R1 : ∃ R₁ : Cn n → ℝ,
      ContDiffOn ℝ ∞ R₁ (unitPolydisc n) ∧
      R₁ 0 = 0 ∧
      fderiv ℝ R₁ 0 = 0 ∧
      (∀ w ∈ unitPolydisc n,
        S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
          2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) ∧
      (∀ α : Fin n → ℕ, α ⟨0, Nat.zero_lt_of_lt hvn⟩ = 0 →
        1 ≤ midxAbs α → midxAbs α ≤ T → wirt α 0 (cplx R₁) 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx R₁)) 0 = 0))
    (hS6_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w_sys k).length)
    (hS6_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (w_sys k).IsRangeWord (p + 1) k.val)
    (hS6_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      1 ≤ (w_sys k).countIdx k ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((w_sys k).countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1)
    (h_psc : LeviPscAt (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) 0)
    {U_θ : Set (Cn n)} (hU_open : IsOpen U_θ) (h0_U : (0 : Cn n) ∈ U_θ)
    {L_lim : Cn n → VField n}
    (hL_lim : ∀ θ : Cn n,
      ContDiffOn ℝ ∞ (L_lim θ) U_θ ∧
      (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (L_lim θ).coeff s w = θ s) ∧
      (L_lim θ).coeff ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0)
    (h75 : ∀ (θ : Cn n) (w : C84.Word n),
      (∀ j : Fin n, j.val < v → θ j = 0) →
      ‖θ‖ = 1 →
      2 ≤ w.length →
      w.IsRangeWord (p + 1) v →
      w.IsOrdered →
      1 ≤ w.countIdx ⟨v, hvn⟩ →
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
        (w.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1 →
      C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
        (C84.Word.realize (sharpFieldOf v L_sys (L_lim θ)) w) 0 = 0) :
    (∀ (α β : Fin n → ℕ),
      listWt Λ_ext (α + β) = 1 →
      0 < tailAbs v (α + β) →
      wirt α β (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) 0 = 0) ∧
    (∀ {c₀ : ℝ}, 0 < c₀ →
      ∀ {αBar βBar : Fin n → ℕ},
        listWt Λ_ext (αBar + βBar) = 1 →
        0 < tailAbs v (αBar + βBar) →
        c₀ ≤ ‖wirt αBar βBar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) 0‖ →
        False) := by
  let _ := hS2_zero
  let _ := hU_open
  let j₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  let S₁ : Cn n → ℝ := S_sys j₀
  let q : Fin n → Fin n → ℂ := fun s t => dz s (dzbar t (cplx S₁)) 0
  have hT2 : 2 ≤ T := by
    have hv_lt : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
    have h1v : 1 ≤ v := Nat.le_trans (Nat.le_add_left 1 p) hpv
    have hbd := (hΛ_mem.2.2.2.1 v hv_lt h1v).2
    rw [hlam2] at hbd
    exact_mod_cast hbd
  -- Step 1: v = p + 1 and all λ̃_j = 2 for j ≥ 2 (0-based 1 ≤ j.val).
  have step1_v : v = p + 1 := by
    by_contra hne
    have hp1_lt_v : p + 1 < v := Nat.lt_of_le_of_ne hpv (Ne.symm hne)
    let k₀ : Fin n := ⟨p + 1, Nat.lt_trans hp1_lt_v hvn⟩
    have hk₀_lt_v : k₀.val < v := hp1_lt_v
    have hp1_len : p + 1 < Λ_ext.length := by rw [hΛ_len]; omega
    have hrange := (hS6_alpha k₀ le_rfl hk₀_lt_v).2
    have hcnt : (w_sys k₀).countIdx k₀ = (w_sys k₀).length := by
      simp only [C84.Word.countIdx, _root_.List.length_filter_eq_length_iff, decide_eq_true_eq]
      intro x hx
      have hxb := hrange x hx
      exact Fin.ext (Nat.le_antisymm hxb.2 hxb.1)
    have hgamma := (hS6_gamma k₀ le_rfl hk₀_lt_v).2
    have hsum_eq :
        (∑ μ : Fin n,
          if p + 1 ≤ μ.val ∧ μ ≤ k₀ then
            ((w_sys k₀).countIdx μ : ℝ) / Λ_ext.getD μ.val 0
          else 0) =
          ((w_sys k₀).countIdx k₀ : ℝ) / Λ_ext.getD k₀.val 0 := by
      refine (Finset.sum_eq_single k₀
        (fun μ _ hμne => ite_eq_right (fun ⟨h1, h2⟩ =>
          absurd (Fin.ext (Nat.le_antisymm (Fin.le_iff_val_le_val.mp h2) h1)) hμne))
        (fun hmem => absurd (Finset.mem_univ k₀) hmem)).trans ?_
      have hk_cond : p + 1 ≤ k₀.val ∧ k₀ ≤ k₀ := ⟨le_rfl, le_rfl⟩
      simp [hk_cond]
    have hgetD : Λ_ext.getD k₀.val 0 = Λ_ext[p + 1]'hp1_len := by
      change Λ_ext.getD (p + 1) 0 = Λ_ext[p + 1]'hp1_len
      simp [hp1_len]
    rw [hsum_eq, hcnt, hgetD] at hgamma
    have hlen3 : 3 ≤ (w_sys k₀).length := hS6_len k₀ le_rfl hk₀_lt_v
    have hpos : 0 < Λ_ext[p + 1]'hp1_len :=
      entry_pos_of_mem_GammaPrime hΛ_mem (p + 1) hp1_len
    have heq_len : Λ_ext[p + 1]'hp1_len = ((w_sys k₀).length : ℝ) := by
      have hdiv := (div_eq_iff hpos.ne').mp hgamma
      rw [one_mul] at hdiv
      exact hdiv.symm
    have hge3 : (3 : ℝ) ≤ Λ_ext[p + 1]'hp1_len := by
      rw [heq_len]; exact_mod_cast hlen3
    have hv_len : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
    have hmono := mono_of_mem_GammaPrime hΛ_mem hp1_len hv_len hpv
    linarith
  have step1_lam : ∀ j : Fin n, 1 ≤ j.val →
      tildeLambdaVec n Λ_ext j = 2 ∧ listRecip n Λ_ext j = (1 : ℝ) / 2 := by
    intro j hj1
    have hne : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
    have htilde : tildeLambdaVec n Λ_ext j = 2 := by
      by_cases hlt : j.val < Λ_ext.length
      · rw [tildeLambdaVec_of_lt Λ_ext hlt]
        have hjle : j.val ≤ v := by omega
        rcases eq_or_lt_of_le hjle with hjv | hj_lt_v
        · have hj_lt' : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
          have heq : Λ_ext[j.val]'hlt = Λ_ext[v]'hj_lt' := by
            congr 1
          rw [heq, hlam2]
        · exact hΛ_two j.val hlt hj1 (by omega)
      · have hge : Λ_ext.length ≤ j.val := Nat.le_of_not_lt hlt
        rw [tildeLambdaVec_of_ge hne hge, _root_.List.getLast_eq_getElem]
        have hlast_idx : Λ_ext.length - 1 = v := by rw [hΛ_len]; omega
        have hj_lt' : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
        have heq : Λ_ext[Λ_ext.length - 1]'(Nat.sub_lt (_root_.List.length_pos_iff.mpr hne)
            Nat.one_pos) = Λ_ext[v]'hj_lt' := by
          congr 1
        rw [heq, hlam2]
    refine ⟨htilde, ?_⟩
    rw [← inv_tildeLambdaVec_eq_listRecip hne j, htilde]
    norm_num
  -- Step 2: T_0 = {w_1 = 0} and the Levi matrix of S_1 at 0 on T_0 is diag(I_p, q).
  rcases hS2_R1 with ⟨R₁, hR1_sm, _hR1_0, hR1_df, hS1_eq, hR1_va, hR1_vb, hR1_vc⟩
  have hre_cd : ContDiff ℝ ∞ (cplx (fun w : Cn n => 2 * (w j₀).re)) := by
    rw [cplx_two_re_eq]
    have h1 : ContDiff ℝ ∞ (fun w : Cn n => w j₀) :=
      ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    have h2 : ContDiff ℝ ∞ (fun w : Cn n => conj (w j₀)) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1
    exact h1.add h2
  have hnorm_cd : ∀ r : Fin n, ContDiff ℝ ∞ (cplx (fun w : Cn n => ‖w r‖ ^ 2)) := fun r => by
    rw [cplx_normSq_eq]
    have h1 : ContDiff ℝ ∞ (fun w : Cn n => w r) :=
      ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    have h2 : ContDiff ℝ ∞ (fun w : Cn n => conj (w r)) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1
    exact h1.mul h2
  have hquad_cd : ContDiff ℝ ∞
      (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) := by
    have hfn :
        (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
          fun w => ∑ r : Fin n,
            (if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) w := by
      funext w; simp
    rw [hfn]
    exact ContDiff.sum fun r _ => by
      by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
      · simp only [hr, and_self, ↓reduceIte]; exact hnorm_cd r
      · simp only [hr, ↓reduceIte]; exact contDiff_const
  have hS1_ev : cplx S₁ =ᶠ[nhds 0]
      cplx (fun w : Cn n => 2 * (w j₀).re) +
        (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) +
        cplx R₁ := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    dsimp only [S₁]
    rw [cplx_apply, hS1_eq w hw]
    simp only [Pi.add_apply, Finset.sum_apply, cplx_apply, Complex.ofReal_add, Complex.ofReal_sum]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  have step2_holTan : ∀ V : Cn n, V ∈ holTangent S₁ 0 ↔ V j₀ = 0 := by
    have hR1_diff : DifferentiableAt ℝ (cplx R₁) 0 :=
      (hR1_sm.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
        (by simp)
    have hR1_df_cplx : fderiv ℝ (cplx R₁) 0 = 0 := by
      have hd : DifferentiableAt ℝ R₁ 0 :=
        (hR1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
          (by simp)
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp (0 : Cn n) hd.hasFDerivAt).fderiv
      change fderiv ℝ (cplx R₁) 0 = Complex.ofRealCLM.comp (fderiv ℝ R₁ 0) at hc
      rw [hc, hR1_df]
      ext w; simp
    have hdz_R1 : ∀ k : Fin n, dz k (cplx R₁) 0 = 0 := fun k => by
      simp [dz, dzDir, hR1_df_cplx]
    have hdz_s1 : ∀ k : Fin n, dz k (cplx S₁) 0 = if k = j₀ then 1 else 0 := by
      intro k
      rw [dz_congr_of_eventuallyEq hS1_ev k]
      rw [dz_add k ((hre_cd.contDiffAt.differentiableAt (by simp)).add
          (hquad_cd.contDiffAt.differentiableAt (by simp))) hR1_diff,
        dz_add k (hre_cd.contDiffAt.differentiableAt (by simp))
          (hquad_cd.contDiffAt.differentiableAt (by simp)),
        hdz_R1 k, add_zero, dz_two_re k j₀ 0]
      have hquad0 :
          dz k (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 = 0 := by
        have hsum_eq :
            (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
              fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
                cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) w := by
          funext w; simp
        rw [hsum_eq, ← wirt_unitMidx_left k,
          wirt_sum_on (unitMidx k) 0 Finset.univ (fun r _ => by
            split_ifs
            · exact (hnorm_cd r).contDiffOn
            · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [wirt_unitMidx_left k]
        split_ifs
        · exact dz_norm_sq_zero k r
        · exact dz_const k 0 0
      rw [hquad0, add_zero]
      by_cases hk : k = j₀ <;> simp [hk, eq_comm]
    intro V
    rw [mem_holTangent, dAt_def]
    have hsum : (∑ k : Fin n, dz k (cplx S₁) 0 * V k) = V j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [hdz_s1 j₀]
      · intro k _ hkj; simp [hdz_s1 k, hkj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
    rw [hsum]
  have step2_levi :
      (∀ k m : Fin n, 1 ≤ k.val → k.val ≤ p → 1 ≤ m.val → m.val ≤ p →
        q k m = if k = m then 1 else 0) ∧
      (∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → v ≤ k.val →
        q k m = 0 ∧ q m k = 0) ∧
      (∀ s t : Fin n, conj (q s t) = q t s) := by
    have hq_conj : ∀ a b : Fin n, conj (q a b) = q b a := by
      intro a b
      have h1 : q a b = wirt (unitMidx a) (unitMidx b) (cplx S₁) 0 := by
        dsimp only [q]; rw [wirt_single_bar_eq, wirt_unitMidx_left]
      have h2 : q b a = wirt (unitMidx b) (unitMidx a) (cplx S₁) 0 := by
        dsimp only [q]; rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [h1, h2]
      exact Catlin.Cited.leibnizWirtinger_conj_cplx_on isOpen_unitPolydisc hS1_smooth
        (unitMidx a) (unitMidx b) (by simp) zero_mem_unitPolydisc
    have hR1_conj : ∀ a b : Fin n,
        conj (dz a (dzbar b (cplx R₁)) 0) = dz b (dzbar a (cplx R₁)) 0 := by
      intro a b
      have h1 : dz a (dzbar b (cplx R₁)) 0 = wirt (unitMidx a) (unitMidx b) (cplx R₁) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      have h2 : dz b (dzbar a (cplx R₁)) 0 = wirt (unitMidx b) (unitMidx a) (cplx R₁) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [h1, h2]
      exact Catlin.Cited.leibnizWirtinger_conj_cplx_on isOpen_unitPolydisc hR1_sm
        (unitMidx a) (unitMidx b) (by simp) zero_mem_unitPolydisc
    have hq_split : ∀ k m : Fin n,
        q k m = (if k = m ∧ 1 ≤ m.val ∧ m.val ≤ p then 1 else 0) +
          dz k (dzbar m (cplx R₁)) 0 := by
      intro k m
      have hw : q k m = wirt (unitMidx k) (unitMidx m) (cplx S₁) 0 := by
        dsimp only [q]; rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [hw, wirt_congr_of_eventuallyEq (unitMidx k) (unitMidx m) hS1_ev]
      have hsm_re : SmoothNear (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 :=
        SmoothNear.of_contDiff hre_cd 0
      have hsm_quad : SmoothNear (∑ r : Fin n,
          if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 :=
        SmoothNear.of_contDiff hquad_cd 0
      have hsm_R1 : SmoothNear (cplx R₁) 0 :=
        SmoothNear.of_contDiffOn hR1_sm.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
      rw [wirt_add (unitMidx k) (unitMidx m) (hsm_re.add hsm_quad) hsm_R1,
        wirt_add (unitMidx k) (unitMidx m) hsm_re hsm_quad]
      have hre0 : wirt (unitMidx k) (unitMidx m) (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 = 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
        have hconst : dzbar m (cplx (fun w : Cn n => 2 * (w j₀).re)) =
            fun _ => if j₀ = m then (1 : ℂ) else 0 := by
          funext w; exact dzbar_two_re m j₀ w
        rw [hconst, dz_const]
      have hquad1 : wirt (unitMidx k) (unitMidx m)
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 =
            if k = m ∧ 1 ≤ m.val ∧ m.val ≤ p then 1 else 0 := by
        have hsum_eq :
            (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
              fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
                cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) w := by
          funext w; simp
        rw [hsum_eq, wirt_sum_on (unitMidx k) (unitMidx m) Finset.univ (fun r _ => by
          split_ifs
          · exact (hnorm_cd r).contDiffOn
          · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
        have hsingle : ∀ r : Fin n,
            wirt (unitMidx k) (unitMidx m) (if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) 0 =
              if r = m ∧ k = m ∧ 1 ≤ m.val ∧ m.val ≤ p then (1 : ℂ) else 0 := by
          intro r
          rw [wirt_single_bar_eq, wirt_unitMidx_left]
          by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
          · simp only [hr, and_self, ↓reduceIte, dz_dzbar_norm_sq]
            by_cases hrm : r = m <;> by_cases hkm : k = m
            · subst hrm; subst hkm; simp [hr]
            · subst hrm; simp [hkm, Ne.symm hkm]
            · subst hkm; simp [hrm]
            · simp [hrm, hkm]
          · simp only [hr, ↓reduceIte]
            have h0 : dzbar m (fun _ : Cn n => (0 : ℂ)) = fun _ => (0 : ℂ) :=
              funext fun y => dzbar_const m 0 y
            change dz k (dzbar m (fun _ : Cn n => (0 : ℂ))) 0 = _
            rw [h0, dz_const]
            by_cases hrm : r = m
            · subst hrm; simp [hr]
            · simp [hrm]
        simp_rw [hsingle]
        rw [Finset.sum_eq_single m]
        · simp
        · intro r _ hrm; simp [hrm]
        · intro hm_mem; exact False.elim (hm_mem (Finset.mem_univ m))
      have hR1_eq : wirt (unitMidx k) (unitMidx m) (cplx R₁) 0 = dz k (dzbar m (cplx R₁)) 0 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [hre0, zero_add, hquad1, hR1_eq]
    have hR1_off : ∀ m k : Fin n, 1 ≤ m.val → m.val ≤ p → m < k →
        dz k (dzbar m (cplx R₁)) 0 = 0 := by
      intro m k hm1 hmp hmk
      have hzero : ∀ i : Fin n, i ≤ m → unitMidx k i = 0 := fun i him =>
        unitMidx_ne (ne_of_lt (lt_of_le_of_lt him hmk))
      have habs : midxAbs (unitMidx k) ≤ T - 1 := by
        rw [midxAbs_unitMidx]; omega
      have hvc := hR1_vc m (unitMidx k) hm1 hmp habs hzero
      simpa [wirt_unitMidx_left] using hvc
    refine ⟨?_, ?_, hq_conj⟩
    · intro k m hk1 hkp hm1 hmp
      rw [hq_split k m]
      simp only [hm1, hmp, and_self, and_true]
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · have hzero : dz k (dzbar m (cplx R₁)) 0 = 0 := by
          rw [← Complex.conj_conj (dz k (dzbar m (cplx R₁)) 0), hR1_conj k m,
            hR1_off k m hk1 hkp hlt, map_zero]
        simp [hlt.ne, hzero]
      · simp [hR1_vb k hk1 hkp]
      · simp [hgt.ne', hR1_off m k hm1 hmp hgt]
    · intro m k hm1 hmp hkv
      have hmk : m < k := Fin.lt_def.mpr (by omega)
      have hkm0 : q k m = 0 := by
        rw [hq_split k m]
        have hkne : k ≠ m := hmk.ne'
        simp only [hkne, false_and, ↓reduceIte, zero_add]
        exact hR1_off m k hm1 hmp hmk
      refine ⟨hkm0, ?_⟩
      rw [← hq_conj k m, hkm0, map_zero]
  -- Step 3: q ≥ 0 by Levi pseudoconvexity at 0.
  have step3_psd : ∀ θ : Cn n, (∀ j : Fin n, j.val < v → θ j = 0) →
      0 ≤ (∑ s : Fin n, ∑ t : Fin n,
        if v ≤ s.val ∧ v ≤ t.val then q s t * θ s * conj (θ t) else 0).re := by
    intro θ hθ
    have hj₀v : j₀.val < v := by change 0 < v; omega
    have htan : θ ∈ holTangent S₁ 0 := (step2_holTan θ).mpr (hθ j₀ hj₀v)
    have hpsc := h_psc θ htan
    have hlev : leviAt (cplx S₁) 0 θ θ =
        ∑ s : Fin n, ∑ t : Fin n,
          if v ≤ s.val ∧ v ≤ t.val then q s t * θ s * conj (θ t) else 0 := by
      rw [leviAt_def]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      by_cases hst : v ≤ s.val ∧ v ≤ t.val
      · simp [hst, q]
      · simp only [hst, ↓reduceIte]
        by_cases hs : v ≤ s.val
        · have ht : t.val < v := by omega
          simp [hθ t ht]
        · have hslt : s.val < v := Nat.lt_of_not_le hs
          simp [hθ s hslt]
    dsimp only [q] at hlev ⊢
    rw [← hlev]
    exact hpsc
  -- Step 4: ∂∂̄ S_1(L_θ, L̄_θ)(0) = ∑_{1≤k≤p} |a'_k(0)|^2 + ∑_{s,t≥v} q_{st} θ_s θ̄_t.
  have step4_ddbar : ∀ θ : Cn n, (∀ j : Fin n, j.val < v → θ j = 0) →
      CVField.ddbar (cplx S₁) (CVField.ofHol (L_lim θ)) (CVField.ofBar (L_lim θ)) 0 =
        ((∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then
          ‖(L_lim θ).coeff k 0‖ ^ 2 else 0 : ℝ) : ℂ) +
        ∑ s : Fin n, ∑ t : Fin n,
          if v ≤ s.val ∧ v ≤ t.val then q s t * θ s * conj (θ t) else 0 := by
    intro θ _hθ
    rw [CVField.ddbar_ofHol_ofBar, leviAt_def]
    let V : Cn n := L_lim θ 0
    have hV0 : V j₀ = 0 := (hL_lim θ).2.2
    have hVs : ∀ s : Fin n, v ≤ s.val → V s = θ s := fun s hs =>
      (hL_lim θ).2.1 s hs 0 h0_U
    have hrow : ∀ k : Fin n,
        (∑ m : Fin n, dz k (dzbar m (cplx S₁)) 0 * V k * conj (V m)) =
          (if 1 ≤ k.val ∧ k.val ≤ p then ((‖(L_lim θ).coeff k 0‖ ^ 2 : ℝ) : ℂ) else 0) +
            ∑ m : Fin n, if v ≤ k.val ∧ v ≤ m.val then q k m * θ k * conj (θ m) else 0 := by
      intro k
      by_cases hk0 : k.val = 0
      · have hkj₀ : k = j₀ := Fin.ext hk0
        have hk_not1 : ¬ (1 ≤ k.val ∧ k.val ≤ p) := by omega
        have hkv : ¬ (v ≤ k.val) := by omega
        simp only [hk_not1, ↓reduceIte, hkv, false_and, Finset.sum_const_zero, add_zero]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [hkj₀, hV0, mul_zero, zero_mul]
      · by_cases hkp : k.val ≤ p
        · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
          have hkv : ¬ (v ≤ k.val) := by omega
          simp only [hk1, hkp, and_self, ↓reduceIte, hkv, false_and, Finset.sum_const_zero,
            add_zero]
          have hterm : ∀ m : Fin n,
              dz k (dzbar m (cplx S₁)) 0 * V k * conj (V m) =
                if m = k then V k * conj (V k) else 0 := by
            intro m
            by_cases hm0 : m.val = 0
            · have hmj₀ : m = j₀ := Fin.ext hm0
              subst hmj₀
              have hjk : j₀ ≠ k := fun h => hk0 (by rw [← h])
              simp [hjk, hV0]
            · by_cases hmp : m.val ≤ p
              · have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm0
                have hqkm : dz k (dzbar m (cplx S₁)) 0 = if k = m then 1 else 0 :=
                  step2_levi.1 k m hk1 hkp hm1 hmp
                rw [hqkm]
                by_cases hmk : m = k
                · subst hmk; simp
                · have hkm : k ≠ m := Ne.symm hmk
                  simp [hmk, hkm]
              · have hmv : v ≤ m.val := by omega
                have hmk : m ≠ k := fun h => hmp (by rw [h]; exact hkp)
                have hq0 : dz k (dzbar m (cplx S₁)) 0 = 0 := (step2_levi.2.1 k m hk1 hkp hmv).2
                simp [hq0, hmk]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          change V k * conj (V k) = ((‖V k‖ ^ 2 : ℝ) : ℂ)
          rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        · have hkv : v ≤ k.val := by omega
          have hk_not : ¬ (1 ≤ k.val ∧ k.val ≤ p) := fun h => hkp h.2
          simp only [hk_not, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm0 : m.val = 0
          · have hmj₀ : m = j₀ := Fin.ext hm0
            have hmv : ¬ (v ≤ m.val) := by omega
            subst hmj₀
            simp [hmv, hV0]
          · by_cases hmp : m.val ≤ p
            · have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm0
              have hmv : ¬ (v ≤ m.val) := by omega
              have hq0 : dz k (dzbar m (cplx S₁)) 0 = 0 := (step2_levi.2.1 m k hm1 hmp hkv).1
              simp [hq0, hmv]
            · have hmv : v ≤ m.val := by omega
              simp only [hkv, hmv, and_self, ↓reduceIte]
              rw [hVs k hkv, hVs m hmv]
    calc (∑ k : Fin n, ∑ m : Fin n, dz k (dzbar m (cplx S₁)) 0 * V k * conj (V m))
        = ∑ k : Fin n,
            ((if 1 ≤ k.val ∧ k.val ≤ p then ((‖(L_lim θ).coeff k 0‖ ^ 2 : ℝ) : ℂ) else 0) +
              ∑ m : Fin n, if v ≤ k.val ∧ v ≤ m.val then q k m * θ k * conj (θ m) else 0) :=
          Finset.sum_congr rfl fun k _ => hrow k
      _ = (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then
              ((‖(L_lim θ).coeff k 0‖ ^ 2 : ℝ) : ℂ) else 0) +
            ∑ s : Fin n, ∑ t : Fin n,
              if v ≤ s.val ∧ v ≤ t.val then q s t * θ s * conj (θ t) else 0 :=
          Finset.sum_add_distrib
      _ = ((∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then
              ‖(L_lim θ).coeff k 0‖ ^ 2 else 0 : ℝ) : ℂ) +
            ∑ s : Fin n, ∑ t : Fin n,
              if v ≤ s.val ∧ v ≤ t.val then q s t * θ s * conj (θ t) else 0 := by
          congr 1
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
  -- Step 5: By (7.5) for w = [(v, false), (v, true)], the form vanishes on the unit sphere, so q = 0.
  have step5_75 : ∀ θ : Cn n, (∀ j : Fin n, j.val < v → θ j = 0) → ‖θ‖ = 1 →
      CVField.ddbar (cplx S₁) (CVField.ofHol (L_lim θ)) (CVField.ofBar (L_lim θ)) 0 = 0 := by
    intro θ hθ_zero hθ_norm
    let vIdx : Fin n := ⟨v, hvn⟩
    let w₀ : C84.Word n := [(vIdx, false), (vIdx, true)]
    have hw_len : 2 ≤ w₀.length := by simp [w₀]
    have hw_range : w₀.IsRangeWord (p + 1) v := by
      refine ⟨hw_len, fun x hx => ?_⟩
      simp only [w₀, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨hpv, le_rfl⟩
    have hw_ord : w₀.IsOrdered := by
      simp [C84.Word.IsOrdered, w₀]
    have hw_cnt : 1 ≤ w₀.countIdx vIdx := by
      simp [C84.Word.countIdx, w₀]
    have hw_sum : (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
        (w₀.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1 := by
      rw [Finset.sum_eq_single vIdx]
      · have hv_cond : p + 1 ≤ vIdx.val ∧ vIdx.val ≤ v := ⟨hpv, le_rfl⟩
        have hcnt2 : w₀.countIdx vIdx = 2 := by simp [C84.Word.countIdx, w₀]
        have hv_lt : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
        have hgetD : Λ_ext.getD vIdx.val 0 = 2 := by
          change Λ_ext.getD v 0 = 2
          simp [hv_lt, hlam2]
        simp only [hv_cond, and_self, ↓reduceIte, hcnt2, hgetD]
        norm_num
      · intro μ _ hμv
        have hμ_val : μ.val ≠ v := fun h => hμv (Fin.ext h)
        have hnot : ¬ (p + 1 ≤ μ.val ∧ μ.val ≤ v) := by
          intro ⟨h1, h2⟩
          exact hμ_val (by omega)
        simp only [hnot, ↓reduceIte]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ vIdx))
    have hrealize : C84.Word.realize (sharpFieldOf v L_sys (L_lim θ)) w₀ =
        [CVField.ofHol (L_lim θ), CVField.ofBar (L_lim θ)] := by
      simp [w₀, sharpFieldOf, vIdx]
    have hval := h75 θ w₀ hθ_zero hθ_norm hw_len hw_range hw_ord hw_cnt hw_sum
    rw [hrealize, C84.evalListDdbar_pair] at hval
    exact hval
  have step5_q : ∀ s t : Fin n, v ≤ s.val → v ≤ t.val → q s t = 0 := by
    let m : ℕ := n - v
    let idx : Fin m → Fin n := fun i => ⟨v + i.val, by omega⟩
    let qMat : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => q (idx i) (idx j)
    have hq_herm : qMat.IsHermitian := by
      ext i j
      exact step2_levi.2.2 (idx j) (idx i)
    have hq_sphere : ∀ θ_tail : Cn m, ‖θ_tail‖ = 1 →
        ∑ i : Fin m, ∑ j : Fin m, qMat i j * θ_tail i * conj (θ_tail j) = 0 := by
      intro θ_tail hnorm
      let θ : Cn n := Cn.mk fun j =>
        if hj : v ≤ j.val then θ_tail ⟨j.val - v, by omega⟩ else 0
      have hθ_zero : ∀ j : Fin n, j.val < v → θ j = 0 := fun j hj => by
        have hnot : ¬ (v ≤ j.val) := Nat.not_le_of_lt hj
        simp [θ, hnot]
      have hθ_idx : ∀ i : Fin m, θ (idx i) = θ_tail i := fun i => by
        have hvi : v ≤ (idx i).val := by simp [idx]
        simp only [θ, hvi, ↓reduceDIte]
        exact congrArg θ_tail (Fin.ext (by simp [idx]))
      have hθ_norm : ‖θ‖ = 1 := by
        have hsq : ‖θ‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsplit : (∑ j : Fin n, ‖θ j‖ ^ 2) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => v ≤ j.val), ‖θ j‖ ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : v ≤ j.val
            · simp [hj]
            · simp [hj, hθ_zero j (Nat.lt_of_not_le hj)]
          rw [hsplit]
          have hbij : (∑ i : Fin m, ‖θ_tail i‖ ^ 2) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => v ≤ j.val), ‖θ j‖ ^ 2 := by
            refine Finset.sum_bij (fun i _ => idx i) ?_ ?_ ?_ ?_
            · intro i _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [idx]⟩
            · intro i₁ _ i₂ _ heq
              exact Fin.ext (by have := congrArg Fin.val heq; simp only [idx] at this; omega)
            · intro j hj
              have hjv : v ≤ j.val := (Finset.mem_filter.mp hj).2
              exact ⟨⟨j.val - v, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [idx]; omega)⟩
            · intro i _
              rw [hθ_idx i]
          rw [← hbij, ← EuclideanSpace.norm_sq_eq, hnorm, one_pow]
        nlinarith [norm_nonneg θ]
      have hsum_eq :
          (∑ s : Fin n, ∑ t : Fin n,
            if v ≤ s.val ∧ v ≤ t.val then q s t * θ s * conj (θ t) else 0) =
            ∑ i : Fin m, ∑ j : Fin m, qMat i j * θ_tail i * conj (θ_tail j) := by
        have hs_filt :
            (∑ s : Fin n, ∑ t : Fin n,
              if v ≤ s.val ∧ v ≤ t.val then q s t * θ s * conj (θ t) else 0) =
              ∑ s ∈ Finset.univ.filter (fun s : Fin n => v ≤ s.val),
                ∑ t ∈ Finset.univ.filter (fun t : Fin n => v ≤ t.val),
                  q s t * θ s * conj (θ t) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hs : v ≤ s.val
          · simp [hs, Finset.sum_filter]
          · simp [hs]
        rw [hs_filt]
        refine (Finset.sum_bij (fun i _ => idx i) ?_ ?_ ?_ ?_).symm
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [idx]⟩
        · intro i₁ _ i₂ _ heq
          exact Fin.ext (by have := congrArg Fin.val heq; simp only [idx] at this; omega)
        · intro s hs
          have hsv : v ≤ s.val := (Finset.mem_filter.mp hs).2
          exact ⟨⟨s.val - v, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [idx]; omega)⟩
        · intro i _
          refine Finset.sum_bij (fun j _ => idx j) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [idx]⟩
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (by have := congrArg Fin.val heq; simp only [idx] at this; omega)
          · intro t ht
            have htv : v ≤ t.val := (Finset.mem_filter.mp ht).2
            exact ⟨⟨t.val - v, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [idx]; omega)⟩
          · intro j _
            simp only [qMat, Matrix.of_apply, hθ_idx i, hθ_idx j]
      have hdd := step4_ddbar θ hθ_zero
      rw [step5_75 θ hθ_zero hθ_norm, hsum_eq] at hdd
      let A : ℝ := ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖(L_lim θ).coeff k 0‖ ^ 2 else 0
      let Q : ℂ := ∑ i : Fin m, ∑ j : Fin m, qMat i j * θ_tail i * conj (θ_tail j)
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun k _ => by
        split_ifs <;> positivity
      have hQ_re_nn : 0 ≤ Q.re := by
        simpa [Q, hsum_eq] using step3_psd θ hθ_zero
      have hAQ : (A : ℂ) + Q = 0 := hdd.symm
      have hre : A + Q.re = 0 := by
        have := congrArg Complex.re hAQ
        simpa using this
      have him : Q.im = 0 := by
        have := congrArg Complex.im hAQ
        simpa using this
      apply Complex.ext
      · change Q.re = (0 : ℂ).re
        rw [Complex.zero_re]
        linarith
      · exact him
    have hqMat0 : qMat = 0 := (Catlin.Cited.hermitian.2.2.2.2.2.2.2 hq_herm hq_sphere).1
    intro s t hs ht
    let i : Fin m := ⟨s.val - v, by omega⟩
    let j : Fin m := ⟨t.val - v, by omega⟩
    have hidx_i : idx i = s := Fin.ext (by simp [idx, i]; omega)
    have hidx_j : idx j = t := Fin.ext (by simp [idx, j]; omega)
    have hij := congrFun (congrFun hqMat0 i) j
    simpa [qMat, hidx_i, hidx_j] using hij
  -- Step 6: Every weight-1 tail derivative D^α D̄^β S_1(0) vanishes.
  have step6_wt1 : ∀ (α β : Fin n → ℕ),
      listWt Λ_ext (α + β) = 1 →
      0 < tailAbs v (α + β) →
      wirt α β (cplx S₁) 0 = 0 := by
    intro α β hwt htail
    have hne : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
    have hrecip0 : listRecip n Λ_ext j₀ = 1 := by
      have h0len : j₀.val < Λ_ext.length := by rw [hΛ_len]; exact Nat.succ_pos v
      rw [listRecip_of_lt Λ_ext h0len, hΛ_mem.2.2.1 h0len, inv_one]
    have hrecip_nn : ∀ i : Fin n, 0 ≤ listRecip n Λ_ext i := by
      intro i
      by_cases hi0 : i.val = 0
      · have hij : i = j₀ := Fin.ext hi0
        rw [hij, hrecip0]; norm_num
      · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
        rw [(step1_lam i hi1).2]; norm_num
    have hex_tail : ∃ s₀ : Fin n, v ≤ s₀.val ∧ 1 ≤ α s₀ + β s₀ := by
      by_contra hnone
      push Not at hnone
      have h0 : tailAbs v (α + β) = 0 := by
        unfold tailAbs
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hiv
        · have := hnone i hiv
          simp only [Pi.add_apply]; omega
        · rfl
      omega
    obtain ⟨s₀, hs₀_v, hs₀_pos⟩ := hex_tail
    have hs₀_1 : 1 ≤ s₀.val := by omega
    have hs₀_ne : s₀ ≠ j₀ := fun h => by
      have := congrArg Fin.val h; simp [j₀] at this; omega
    have hαβ0 : α j₀ = 0 ∧ β j₀ = 0 := by
      have hsum2 : ((α j₀ + β j₀ : ℕ) : ℝ) * listRecip n Λ_ext j₀ +
          ((α s₀ + β s₀ : ℕ) : ℝ) * listRecip n Λ_ext s₀ ≤ listWt Λ_ext (α + β) := by
        unfold listWt
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hs_mem : s₀ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hs₀_ne, Finset.mem_univ s₀⟩
        have hle_rest : ((α + β) s₀ : ℝ) * listRecip n Λ_ext s₀ ≤
            ∑ x ∈ Finset.univ.erase j₀, ((α + β) x : ℝ) * listRecip n Λ_ext x :=
          Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hrecip_nn i)) hs_mem
        simpa [Pi.add_apply, add_comm] using add_le_add_left hle_rest (((α + β) j₀ : ℝ) * listRecip n Λ_ext j₀)
      rw [hrecip0, (step1_lam s₀ hs₀_1).2, hwt] at hsum2
      have hs₀_r : (1 : ℝ) ≤ ((α s₀ + β s₀ : ℕ) : ℝ) := by exact_mod_cast hs₀_pos
      have h0_le : ((α j₀ + β j₀ : ℕ) : ℝ) ≤ 1 / 2 := by nlinarith
      have h0_nat : α j₀ + β j₀ = 0 := by
        by_contra hne0
        have : (1 : ℝ) ≤ ((α j₀ + β j₀ : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
        linarith
      omega
    have hdeg2 : midxAbs α + midxAbs β = 2 := by
      have hwt_eq : listWt Λ_ext (α + β) = ((midxAbs α + midxAbs β : ℕ) : ℝ) / 2 := by
        unfold listWt midxAbs
        have hsum_terms :
            (∑ i : Fin n, (((α + β) i : ℕ) : ℝ) * listRecip n Λ_ext i) =
              ∑ i : Fin n, (((α i + β i : ℕ) : ℝ) / 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi0 : i.val = 0
          · have hij : i = j₀ := Fin.ext hi0
            rw [hij]
            simp [Pi.add_apply, hαβ0.1, hαβ0.2]
          · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
            rw [(step1_lam i hi1).2]
            simp [Pi.add_apply, div_eq_mul_inv]
        rw [hsum_terms, ← Finset.sum_div, ← Nat.cast_sum, Finset.sum_add_distrib, Nat.cast_add]
      rw [hwt_eq] at hwt
      have h2r : ((midxAbs α + midxAbs β : ℕ) : ℝ) = 2 := by linarith
      exact_mod_cast h2r
    have hpure20 : ∀ γ : Fin n → ℕ, γ j₀ = 0 → midxAbs γ = 2 → wirt γ 0 (cplx S₁) 0 = 0 := by
      intro γ hγ0 hγ2
      obtain ⟨a, b, rfl⟩ := midxAbs_eq_two_exists hγ2
      have hdz_wirt2 : ∀ (f : Cn n → ℂ), SmoothNear f 0 →
          wirt (unitMidx a + unitMidx b) 0 f 0 = dz b (dz a f) 0 := fun f hf => by
        have hsub : unitMidx a + unitMidx b = unitMidx a + Pi.single b 1 := rfl
        rw [hsub, ← dz_wirt b (unitMidx a) 0 hf, wirt_unitMidx_left a]
      rw [wirt_congr_of_eventuallyEq (unitMidx a + unitMidx b) 0 hS1_ev]
      have hsm_re : SmoothNear (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 :=
        SmoothNear.of_contDiff hre_cd 0
      have hsm_quad : SmoothNear (∑ r : Fin n,
          if 1 ≤ r.val ∧ r.val ≤ p then cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 :=
        SmoothNear.of_contDiff hquad_cd 0
      have hsm_R1 : SmoothNear (cplx R₁) 0 :=
        SmoothNear.of_contDiffOn hR1_sm.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
      rw [wirt_add (unitMidx a + unitMidx b) 0 (hsm_re.add hsm_quad) hsm_R1,
        wirt_add (unitMidx a + unitMidx b) 0 hsm_re hsm_quad]
      have hre0 : wirt (unitMidx a + unitMidx b) 0
          (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 = 0 := by
        rw [hdz_wirt2 _ hsm_re, dz_dz_two_re b a j₀ 0]
      have hquad0 : wirt (unitMidx a + unitMidx b) 0
          (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
            cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) 0 = 0 := by
        have hsum_eq :
            (∑ r : Fin n, if 1 ≤ r.val ∧ r.val ≤ p then
              cplx (fun w : Cn n => ‖w r‖ ^ 2) else 0) =
              fun w => ∑ r : Fin n, (if 1 ≤ r.val ∧ r.val ≤ p then
                cplx (fun y : Cn n => ‖y r‖ ^ 2) else 0) w := by
          funext w; simp
        rw [hsum_eq, wirt_sum_on (unitMidx a + unitMidx b) 0 Finset.univ (fun r _ => by
          split_ifs
          · exact (hnorm_cd r).contDiffOn
          · exact contDiffOn_const) isOpen_univ (by simp) (Set.mem_univ 0)]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : 1 ≤ r.val ∧ r.val ≤ p
        · simp only [hr, and_self, ↓reduceIte]
          have hsm_r : SmoothNear (cplx (fun y : Cn n => ‖y r‖ ^ 2)) 0 :=
            SmoothNear.of_contDiff (hnorm_cd r) 0
          rw [hdz_wirt2 _ hsm_r, dz_dz_norm_sq b a r 0]
        · simp only [hr, ↓reduceIte]
          exact Catlin.Cited.leibnizWirtinger_wirt_const_eq_zero (0 : ℂ) (by rw [hγ2]; norm_num) 0
      have hR1_0 : wirt (unitMidx a + unitMidx b) 0 (cplx R₁) 0 = 0 :=
        hR1_va (unitMidx a + unitMidx b) hγ0 (by omega) (by omega)
      rw [hre0, hquad0, hR1_0, add_zero, add_zero]
    rcases (by omega : midxAbs α = 2 ∨ midxAbs α = 0 ∨ (midxAbs α = 1 ∧ midxAbs β = 1)) with
      hα2 | hα0 | ⟨hα1, hβ1⟩
    · have hβ0 : β = 0 := funext fun i => by
        have hsum0 : midxAbs β = 0 := by omega
        have hle : β i ≤ midxAbs β := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]
        omega
      subst hβ0
      exact hpure20 α hαβ0.1 hα2
    · have hα_zero : α = 0 := funext fun i => by
        have hle : α i ≤ midxAbs α := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]
        omega
      subst hα_zero
      have hβ2 : midxAbs β = 2 := by omega
      have hconj := Catlin.Cited.leibnizWirtinger_conj_cplx_on isOpen_unitPolydisc hS1_smooth
        0 β (by simp) zero_mem_unitPolydisc
      rw [hpure20 β hαβ0.2 hβ2] at hconj
      simpa using congrArg conj hconj
    · obtain ⟨a, rfl⟩ := midxAbs_eq_one_exists hα1
      obtain ⟨b, rfl⟩ := midxAbs_eq_one_exists hβ1
      have ha_ne : a ≠ j₀ := fun h => by
        have := hαβ0.1; rw [h, unitMidx_self] at this; omega
      have hb_ne : b ≠ j₀ := fun h => by
        have := hαβ0.2; rw [h, unitMidx_self] at this; omega
      have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero fun h => ha_ne (Fin.ext h)
      have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero fun h => hb_ne (Fin.ext h)
      have hab_tail : v ≤ a.val ∨ v ≤ b.val := by
        by_contra hnot
        push Not at hnot
        have h0 : tailAbs v (unitMidx a + unitMidx b) = 0 := by
          unfold tailAbs
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with hiv
          · have hia : i ≠ a := fun h => by rw [h] at hiv; omega
            have hib : i ≠ b := fun h => by rw [h] at hiv; omega
            simp [Pi.add_apply, unitMidx_ne hia, unitMidx_ne hib]
          · rfl
        omega
      have hw_eq : wirt (unitMidx a) (unitMidx b) (cplx S₁) 0 = q a b := by
        dsimp only [q]
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
      rw [hw_eq]
      rcases hab_tail with hav | hbv
      · by_cases hbv' : v ≤ b.val
        · exact step5_q a b hav hbv'
        · have hbp : b.val ≤ p := by omega
          exact (step2_levi.2.1 b a hb1 hbp hav).1
      · by_cases hav' : v ≤ a.val
        · exact step5_q a b hav' hbv
        · have hap : a.val ≤ p := by omega
          exact (step2_levi.2.1 a b ha1 hap hbv).2
  refine ⟨step6_wt1, ?_⟩
  intro c₀ hc₀ αBar βBar hwt htail hle
  have hzero : wirt αBar βBar (cplx S₁) 0 = 0 := step6_wt1 αBar βBar hwt htail
  rw [hzero, norm_zero] at hle
  linarith

end Catlin.C87.W7b
