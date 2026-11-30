import Catlin.Sanity.W8a
import Catlin.C87.W8b.Lists
import Catlin.C87.W8b.Scales
import Catlin.C87.W8b.SystemSupply
import Catlin.C87.W8b.AssemblyConstants

/-!
# Catlin.Sanity.W8b

Non-vacuity, exact finite-enumeration, two-generation Heisenberg multitype-drop, collar-distance,
and closed-form threshold sanity checks for all 4 definition/convention nodes of `Catlin.C87.W8b`:

1. `c87:aux:W8-lists` (`Catlin.C87.W8.lists`): complete exact enumeration at `(n, q, T) = (2, 1, 3)`
   (`d = 2`), proving `Γ'_1(3) = {[1]}`, `Γ'_2(3) = {[1, 2], [1, 3]}`, `Γ'(3) = {[1], [1, 2], [1, 3]}`,
   `Γ(3) = {[1], [1, 2], [1, 2, 3], [1, 3], [1, 3, 3]}`, and rational-list membership in `gammaPrimeRat`.
2. `c87:aux:W8-scales` (`Catlin.C87.W8.scales`): proves `L = topCountL 2 1 3 = 2`, `|Γ(3)| = 5`,
   `thetaList 2 1 3 = [[1, 3], [1, 2]]`, `β = 81`, `m([1, 3, 3]) = 0`, `m([1, 2, 3]) = 2`,
   `A_1 = 1`, `A_2 = A_L = 6561`, `ρ_1(1/2) = 1/2`, `ρ_L(1/2) = (1/2)^6561`, and out-of-range
   `thetaAt` values.
3. `c87:aux:W8-SYS` (`Catlin.C87.W8.SystemSupply`): constructs a genuine 2-generation
   locus-stratified `SystemSupply` (`G = L = 2`) on the strictly pseudoconvex Siegel domain
   `Ω_S = {2 Re z_0 + ‖z_1‖² < 0}` in `ℂ²` (`U₀ = B_4(0)`, `V_s = B_1(0)`) using Heisenberg
   automorphisms `ψ_a(w) = (a_0 + w_0 - conj(a_1) w_1, a_1 + w_1)`:
   * points on `{z_1 = 0}` carry `Θ_1 = [1, 3]` in Regime A (`p = 0, I = {1}, r_k = 2 Re w_1`);
   * generic points `{z_1 ≠ 0}` carry `Θ_2 = [1, 2]` in Regime B (`p = 1, I = ∅`);
   * neither drop set collapses (`0 ∉ P^s_0([1, 3])` and `0 ∉ P^s_0([1, 2])`), while `w_drop = (-1/32, 1/4)`
     genuinely triggers `(LW5)` at `a = 0` and drops to `[1, 2] < [1, 3]` at generation `1`.
4. `c87:aux:W8-assembly-constants` (`Catlin.C87.W8.assemblyConstants`): proves `IsCollarConsts`
   unconditionally on `halfBallSetting` (`ρ_π = 1/2, C_π = 1`), evaluates `assemblyOverlapD`,
   `assemblyEpsW`, and `assemblyS1` (`IsGreatest`), and verifies `assemblyConstants.ofSpecs`.
-/

set_option autoImplicit false

open Catlin Catlin.C87 Catlin.C87.W8
open scoped ContDiff ComplexConjugate Topology

namespace Catlin.Sanity.W8b

noncomputable section

/-! ## 1. Exact enumeration for `c87:aux:W8-lists` at `(n, q, T) = (2, 1, 3)` (`d = 2`) -/

private theorem list_getD_eq_getElem {α : Type*} (l : _root_.List α) (d : α) {i : ℕ}
    (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simpa using hi)

theorem lists_two_one_three : lists 2 1 3 :=
  ⟨by decide, by decide, by decide⟩

theorem lists_zero_false (q T : ℕ) : ¬ lists 0 q T :=
  lists.not_dim_zero q T

theorem lists_halfSpace : lists 2 W8a.halfSpaceSetting.q W8a.halfSpaceSetting.T :=
  lists.ofSettingT W8a.halfSpaceSetting

theorem lists_siegel : lists 2 W8a.siegelSetting.q W8a.siegelSetting.T :=
  lists.ofSettingT W8a.siegelSetting

theorem gammaPrimeLen_2_1_3_one :
    gammaPrimeLen 2 1 3 1 = {([1] : _root_.List ℝ)} := by
  ext Λ
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hΛ, hlen⟩
    apply _root_.List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    have hi0 : i = 0 := by simp at hi2; omega
    subst hi0
    simpa using hΛ.2.2.1 (by omega)
  · rintro rfl
    exact ⟨Catlin.C87.singleton_one_mem_GammaPrime 2 1 3, rfl⟩

theorem mem_12_gammaPrimeTop : ([1, 2] : _root_.List ℝ) ∈ gammaPrimeTop 2 1 3 := by
  have h := thetaMin_mem_gammaPrimeTop (n := 2) (q := 1) (T := 3) (by decide)
  have heq : thetaMin (topDim 2 1) = ([1, 2] : _root_.List ℝ) := by
    simp [thetaMin, constTailList, topDim]
  rwa [heq] at h

theorem mem_13_gammaPrimeTop : ([1, 3] : _root_.List ℝ) ∈ gammaPrimeTop 2 1 3 := by
  have h := thetaMaxTop_mem_gammaPrimeTop (n := 2) (q := 1) (T := 3) (by decide)
  have heq : thetaMaxTop (topDim 2 1) 3 = ([1, 3] : _root_.List ℝ) := by
    simp [thetaMaxTop, constTailList, topDim]
  rwa [heq] at h

theorem gammaPrimeTop_2_1_3_eq :
    gammaPrimeTop 2 1 3 = {([1, 2] : _root_.List ℝ), ([1, 3] : _root_.List ℝ)} := by
  ext Λ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hΛ, hlen⟩
    have hlen2 : Λ.length = 2 := hlen
    have h0 : Λ[0]'(by omega) = 1 := hΛ.2.2.1 (by omega)
    obtain ⟨h2, h3⟩ := hΛ.2.2.2.1 1 (by omega) le_rfl
    obtain ⟨a, _, hsum⟩ := hΛ.2.2.2.2.2 1 le_rfl (by omega)
    have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := rfl
    rw [hIcc, Finset.sum_singleton, list_getD_eq_getElem Λ 0 (by omega)] at hsum
    have hne : Λ[1]'(by omega) ≠ 0 := by linarith
    have ha_eq : (a 1 : ℝ) = Λ[1]'(by omega) := (div_eq_one_iff_eq hne).mp hsum
    have ha2 : 2 ≤ a 1 := by exact_mod_cast (ha_eq.symm ▸ h2 : (2 : ℝ) ≤ (a 1 : ℝ))
    have ha3 : a 1 ≤ 3 := by exact_mod_cast (ha_eq.symm ▸ h3 : (a 1 : ℝ) ≤ (3 : ℝ))
    have ha_cases : a 1 = 2 ∨ a 1 = 3 := by omega
    rcases ha_cases with ha | ha
    · left
      have h1 : Λ[1]'(by omega) = 2 := by rw [← ha_eq, ha]; norm_num
      apply _root_.List.ext_getElem (by simp [hlen2])
      intro i _ hi2
      have hi_cases : i = 0 ∨ i = 1 := by simp at hi2; omega
      rcases hi_cases with rfl | rfl <;> simp [h0, h1]
    · right
      have h1 : Λ[1]'(by omega) = 3 := by rw [← ha_eq, ha]; norm_num
      apply _root_.List.ext_getElem (by simp [hlen2])
      intro i _ hi2
      have hi_cases : i = 0 ∨ i = 1 := by simp at hi2; omega
      rcases hi_cases with rfl | rfl <;> simp [h0, h1]
  · rintro (rfl | rfl)
    · exact mem_12_gammaPrimeTop
    · exact mem_13_gammaPrimeTop

theorem gammaPrime_2_1_3_eq :
    gammaPrime 2 1 3 = {([1] : _root_.List ℝ), [1, 2], [1, 3]} := by
  ext Λ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hΛ
    have h1 : 1 ≤ Λ.length := hΛ.1
    have h2 : Λ.length ≤ 2 := hΛ.2.1
    have hcases : Λ.length = 1 ∨ Λ.length = 2 := by omega
    rcases hcases with hl1 | hl2
    · left
      have hm : Λ ∈ gammaPrimeLen 2 1 3 1 := ⟨hΛ, hl1⟩
      rwa [gammaPrimeLen_2_1_3_one, Set.mem_singleton_iff] at hm
    · right
      have hm : Λ ∈ gammaPrimeTop 2 1 3 := ⟨hΛ, hl2⟩
      rwa [gammaPrimeTop_2_1_3_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  · rintro (rfl | rfl | rfl)
    · exact Catlin.C87.singleton_one_mem_GammaPrime 2 1 3
    · exact mem_12_gammaPrimeTop.1
    · exact mem_13_gammaPrimeTop.1

theorem gammaT_2_1_3_eq :
    gammaT 2 1 3 = {([1] : _root_.List ℝ), [1, 2], [1, 2, 3], [1, 3], [1, 3, 3]} := by
  ext Λ
  change Λ ∈ gammaPrime 2 1 3 ∪ Catlin.C87.seqPlus 3 '' gammaPrime 2 1 3 ↔ _
  rw [gammaPrime_2_1_3_eq]
  simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ((rfl | rfl | rfl) | ⟨X, rfl | rfl | rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr ⟨[1, 2], Or.inr (Or.inl rfl), rfl⟩
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr ⟨[1, 3], Or.inr (Or.inr rfl), rfl⟩

theorem mem_gammaPrimeRat_12_and_13 :
    ([1, 2] : _root_.List ℚ) ∈ gammaPrimeRat 2 1 3 ∧
      ([1, 3] : _root_.List ℚ) ∈ gammaPrimeRat 2 1 3 := by
  rw [← map_ratCast_mem_gammaPrime_iff, ← map_ratCast_mem_gammaPrime_iff]
  refine ⟨?_, ?_⟩
  · simpa using mem_12_gammaPrimeTop.1
  · simpa using mem_13_gammaPrimeTop.1

/-! ## 2. Exact scale and enumeration evaluation for `c87:aux:W8-scales` -/

theorem lt_1_12 : ([1] : _root_.List ℝ) < [1, 2] :=
  Catlin.Cited.listLex_lt_append_singleton [1] 2

theorem lt_12_123 : ([1, 2] : _root_.List ℝ) < [1, 2, 3] :=
  Catlin.Cited.listLex_lt_append_singleton [1, 2] 3

theorem lt_123_13 : ([1, 2, 3] : _root_.List ℝ) < [1, 3] := by
  rw [Catlin.Cited.listLex_iff]
  right
  refine ⟨1, by simp, by simp, ?_, by simp; norm_num⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp

theorem lt_13_133 : ([1, 3] : _root_.List ℝ) < [1, 3, 3] :=
  Catlin.Cited.listLex_lt_append_singleton [1, 3] 3

theorem lt_12_13 : ([1, 2] : _root_.List ℝ) < [1, 3] :=
  lt_trans lt_12_123 lt_123_13

theorem gammaPrimeTopFinset_2_1_3_eq :
    gammaPrimeTopFinset 2 1 3 = {([1, 2] : _root_.List ℝ), [1, 3]} := by
  ext X
  simp [gammaPrimeTop_2_1_3_eq]

theorem topCountL_2_1_3 : topCountL 2 1 3 = 2 := by
  unfold topCountL
  rw [gammaPrimeTopFinset_2_1_3_eq]
  exact Finset.card_pair (ne_of_lt lt_12_13)

theorem card_gammaTFinset_2_1_3 : (gammaTFinset 2 1 3).card = 5 := by
  have heq : gammaTFinset 2 1 3 = {([1] : _root_.List ℝ), [1, 2], [1, 2, 3], [1, 3], [1, 3, 3]} := by
    ext X
    simp [gammaT_2_1_3_eq]
  rw [heq]
  have h12 : ([1] : _root_.List ℝ) < [1, 2, 3] := lt_trans lt_1_12 lt_12_123
  have h13 : ([1] : _root_.List ℝ) < [1, 3] := lt_trans h12 lt_123_13
  have h14 : ([1] : _root_.List ℝ) < [1, 3, 3] := lt_trans h13 lt_13_133
  have h24 : ([1, 2] : _root_.List ℝ) < [1, 3, 3] := lt_trans lt_12_13 lt_13_133
  have h35 : ([1, 2, 3] : _root_.List ℝ) < [1, 3, 3] := lt_trans lt_123_13 lt_13_133
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt lt_13_133)]
  · simp [ne_of_lt lt_123_13, ne_of_lt h35]
  · simp [ne_of_lt lt_12_123, ne_of_lt lt_12_13, ne_of_lt h24]
  · simp [ne_of_lt lt_1_12, ne_of_lt h12, ne_of_lt h13, ne_of_lt h14]

theorem thetaList_2_1_3 :
    thetaList 2 1 3 = [[1, 3], [1, 2]] := by
  have hlen : (thetaList 2 1 3).length = 2 := by
    rw [length_thetaList, topCountL_2_1_3]
  have hm0 : (thetaList 2 1 3)[0]'(by omega) ∈ gammaPrimeTop 2 1 3 :=
    mem_thetaList.mp (_root_.List.getElem_mem _)
  have hm1 : (thetaList 2 1 3)[1]'(by omega) ∈ gammaPrimeTop 2 1 3 :=
    mem_thetaList.mp (_root_.List.getElem_mem _)
  have hgt : (thetaList 2 1 3)[1]'(by omega) < (thetaList 2 1 3)[0]'(by omega) :=
    getElem_thetaList_strictAnti (by decide : 0 < 1) (by omega)
  rw [gammaPrimeTop_2_1_3_eq] at hm0 hm1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · rw [h0, h1] at hgt; exact False.elim (lt_irrefl _ hgt)
  · rw [h0, h1] at hgt; exact False.elim (lt_asymm lt_12_13 hgt)
  · apply _root_.List.ext_getElem (by simp [hlen])
    intro i _ hi2
    have hcases : i = 0 ∨ i = 1 := by simp at hi2; omega
    rcases hcases with rfl | rfl <;> simp [h0, h1]
  · rw [h0, h1] at hgt; exact False.elim (lt_irrefl _ hgt)

theorem thetaFirst_and_Last_2_1_3 :
    thetaFirst 2 1 3 = [1, 3] ∧ thetaLast 2 1 3 = [1, 2] ∧
      thetaAt 2 1 3 0 = [] ∧ thetaAt 2 1 3 3 = [] := by
  refine ⟨?_, ?_, thetaAt_zero 2 1 3, thetaAt_of_gt (by rw [topCountL_2_1_3]; decide)⟩
  · dsimp only [thetaFirst, thetaAt]
    simp [topCountL_2_1_3, thetaList_2_1_3]
  · dsimp only [thetaLast, thetaAt]
    simp [topCountL_2_1_3, thetaList_2_1_3]

theorem scaleBeta_3_2 : scaleBeta 3 2 = 81 := by
  decide

theorem scaleRank_133_and_123 :
    scaleRank 2 1 3 [1, 3, 3] = 0 ∧ scaleRank 2 1 3 [1, 2, 3] = 2 := by
  refine ⟨?_, ?_⟩
  · apply Catlin.C87.deltaRank_eq_zero_of_max
    intro X hX
    change X ∈ gammaT 2 1 3 at hX
    rw [gammaT_2_1_3_eq] at hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl
    · exact (lt_trans (lt_trans (lt_trans lt_1_12 lt_12_123) lt_123_13) lt_13_133).le
    · exact (lt_trans lt_12_13 lt_13_133).le
    · exact (lt_trans lt_123_13 lt_13_133).le
    · exact lt_13_133.le
    · exact le_rfl
  · rw [scaleRank_eq_card_filter]
    have hfilt : (gammaTFinset 2 1 3).filter (([1, 2, 3] : _root_.List ℝ) < ·) =
        {([1, 3] : _root_.List ℝ), [1, 3, 3]} := by
      ext X
      simp only [Finset.mem_filter, mem_gammaTFinset, gammaT_2_1_3_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hlt⟩
        · exact False.elim (lt_asymm (lt_trans lt_1_12 lt_12_123) hlt)
        · exact False.elim (lt_asymm lt_12_123 hlt)
        · exact False.elim (lt_irrefl _ hlt)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), lt_123_13⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), lt_trans lt_123_13 lt_13_133⟩
    rw [hfilt]
    exact Finset.card_pair (ne_of_lt lt_13_133)

theorem expA_and_rhoScale_2_1_3 :
    expA 2 1 3 1 = 1 ∧
      expALast 2 1 3 = 6561 ∧
      rhoScale 2 1 3 (1 / 2) 1 = 1 / 2 ∧
      rhoLast 2 1 3 (1 / 2) = (1 / 2 : ℝ) ^ 6561 := by
  obtain ⟨hf, hl, _, _⟩ := thetaFirst_and_Last_2_1_3
  obtain ⟨hr0, hr2⟩ := scaleRank_133_and_123
  have he1 : expA 2 1 3 1 = 1 := by
    change scaleBeta 3 2 ^ scaleRank 2 1 3 (listPlus 3 (thetaFirst 2 1 3)) = 1
    rw [hf]
    change scaleBeta 3 2 ^ scaleRank 2 1 3 [1, 3, 3] = 1
    rw [hr0, pow_zero]
  have heL : expALast 2 1 3 = 6561 := by
    change scaleBeta 3 2 ^ scaleRank 2 1 3 (listPlus 3 (thetaLast 2 1 3)) = 6561
    rw [hl]
    change scaleBeta 3 2 ^ scaleRank 2 1 3 [1, 2, 3] = 6561
    rw [hr2, scaleBeta_3_2]
    norm_num
  refine ⟨he1, heL, ?_, ?_⟩
  · rw [rhoScale_eq_pow, he1, pow_one]
  · rw [rhoLast_eq_pow, heL]

/-! ## 3. Genuine 2-generation Siegel `SystemSupply` (`c87:aux:W8-SYS`) -/

/-- Siegel `W8.Setting 2` (`q = 1, d = 2`) on `U₀ = Metric.ball 0 4`. -/
def siegelBallSetting : W8.Setting 2 where
  q := 1
  hq_pos := le_rfl
  hq_le := by decide
  Ω := W7a1.siegelOmega
  z₀ := 0
  U₀ := Metric.ball 0 4
  isBounded_U₀ := Metric.isBounded_ball
  z₀_mem_U₀ := Metric.mem_ball_self (by norm_num)
  z₀_mem_frontier :=
    (W7a1.isDefiningOn_siegel.mem_frontier_iff (Set.mem_univ 0)).mpr (by simp [W7a1.siegelR])
  r := W7a1.siegelR
  isDefiningOn := W7a1.isDefiningOn_siegel.mono Metric.isOpen_ball (Set.subset_univ _)
  leviPscOn := W7a1.leviPscOn_siegel.mono (Set.subset_univ _)

/-- Heisenberg boundary automorphism `ψ_a(w) = (a_0 + w_0 - conj(a_1) w_1, a_1 + w_1)`. -/
def heisMap (a w : Cn 2) : Cn 2 :=
  (a + w) - (conj (a 1) * w 1) • Cn.e (0 : Fin 2)

private theorem heisMap_zero_coord (a w : Cn 2) :
    heisMap a w 0 = a 0 + w 0 - conj (a 1) * w 1 := by
  simp [heisMap, Cn.e]

private theorem heisMap_one_coord (a w : Cn 2) :
    heisMap a w 1 = a 1 + w 1 := by
  simp [heisMap, Cn.e]

@[simp] theorem heisMap_at_origin (a : Cn 2) : heisMap a 0 = a := by
  apply Cn.ext
  intro j
  fin_cases j <;> simp [heisMap, Cn.e]

theorem differentiable_heisMap (a : Cn 2) : Differentiable ℂ (heisMap a) := by
  unfold heisMap
  have hproj1 : Differentiable ℂ (fun w : Cn 2 => w 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).differentiable
  exact ((differentiable_const a).add differentiable_id).sub
    (((differentiable_const (conj (a 1))).mul hproj1).smul_const (Cn.e (0 : Fin 2)))

theorem injective_heisMap (a : Cn 2) : Function.Injective (heisMap a) := by
  intro w₁ w₂ h
  have h1 : w₁ 1 = w₂ 1 := by
    have hv1 := congrArg (fun z : Cn 2 => z 1) h
    rw [heisMap_one_coord, heisMap_one_coord] at hv1
    exact add_left_cancel hv1
  have h0 : w₁ 0 = w₂ 0 := by
    have hv0 := congrArg (fun z : Cn 2 => z 0) h
    rw [heisMap_zero_coord, heisMap_zero_coord, h1] at hv0
    calc w₁ 0 = (a 0 + w₁ 0 - conj (a 1) * w₂ 1) - a 0 + conj (a 1) * w₂ 1 := by ring
      _ = (a 0 + w₂ 0 - conj (a 1) * w₂ 1) - a 0 + conj (a 1) * w₂ 1 := by rw [hv0]
      _ = w₂ 0 := by ring
  apply Cn.ext
  intro j
  fin_cases j
  · exact h0
  · exact h1

theorem mapsTo_heisMap_ball4 {a : Cn 2} (ha : a ∈ Metric.ball (0 : Cn 2) 1) :
    Set.MapsTo (heisMap a) (unitPolydisc 2) (Metric.ball (0 : Cn 2) 4) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at ha ⊢
  have ha0 : ‖a 0‖ ≤ 1 := (PiLp.norm_apply_le a 0).trans ha.le
  have ha1 : ‖a 1‖ ≤ 1 := (PiLp.norm_apply_le a 1).trans ha.le
  have hw0 : ‖w 0‖ < 1 := hw 0
  have hw1 : ‖w 1‖ < 1 := hw 1
  have hprod : ‖conj (a 1) * w 1‖ ≤ 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg (a 1), norm_nonneg (w 1)]
  have hc0 : ‖heisMap a w 0‖ ≤ 3 := by
    rw [heisMap_zero_coord]
    have htri1 := norm_sub_le (a 0 + w 0) (conj (a 1) * w 1)
    have htri2 := norm_add_le (a 0) (w 0)
    linarith
  have hc1 : ‖heisMap a w 1‖ < 2 := by
    rw [heisMap_one_coord]
    linarith [norm_add_le (a 1) (w 1)]
  have hsq : ‖heisMap a w‖ ^ 2 < 4 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [norm_nonneg (heisMap a w 0), norm_nonneg (heisMap a w 1)]
  nlinarith [norm_nonneg (heisMap a w)]

/-- Heisenberg invariance of `siegelR`: when `siegelR a = 0`, `siegelR (heisMap a w) = siegelR w`. -/
theorem siegelR_heisMap {a : Cn 2} (ha : W7a1.siegelR a = 0) (w : Cn 2) :
    W7a1.siegelR (heisMap a w) = W7a1.siegelR w := by
  simp only [W7a1.siegelR] at ha ⊢
  rw [heisMap_zero_coord, heisMap_one_coord, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  rw [← Complex.normSq_eq_norm_sq] at ha
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im] at ha ⊢
  linarith

private theorem dz_heisMap_zero (a : Cn 2) (j : Fin 2) (w : Cn 2) :
    dz j (fun z : Cn 2 => heisMap a z 0) w = if j = 0 then 1 else -conj (a 1) := by
  let p0 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 0
  let p1 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 1
  have hfn : (fun z : Cn 2 => heisMap a z 0) =
      fun z => (a 0 + p0 z) - conj (a 1) * p1 z := by
    funext z; simp [heisMap_zero_coord, p0, p1]
  have hfdC : HasFDerivAt (fun z : Cn 2 => heisMap a z 0)
      (p0 - conj (a 1) • p1) w := by
    rw [hfn]
    exact (p0.hasFDerivAt.const_add (a 0)).sub
      (p1.hasFDerivAt.const_mul (conj (a 1)))
  have hfdR : HasFDerivAt (fun z : Cn 2 => heisMap a z 0)
      ((p0 - conj (a 1) • p1).restrictScalars ℝ) w :=
    hfdC.restrictScalars ℝ
  simp only [dz, dzDir, hfdR.fderiv]
  fin_cases j <;> (apply Complex.ext <;> simp [p0, p1, Cn.e] <;> ring)

private theorem dz_heisMap_one (a : Cn 2) (j : Fin 2) (w : Cn 2) :
    dz j (fun z : Cn 2 => heisMap a z 1) w = if j = 1 then 1 else 0 := by
  let p1 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 1
  have hfn : (fun z : Cn 2 => heisMap a z 1) = fun z => a 1 + p1 z := by
    funext z; simp [heisMap_one_coord, p1]
  have hfdC : HasFDerivAt (fun z : Cn 2 => heisMap a z 1) p1 w := by
    rw [hfn]
    exact p1.hasFDerivAt.const_add (a 1)
  have hfdR : HasFDerivAt (fun z : Cn 2 => heisMap a z 1) (p1.restrictScalars ℝ) w :=
    hfdC.restrictScalars ℝ
  simp only [dz, dzDir, hfdR.fderiv]
  fin_cases j <;> (apply Complex.ext <;> simp [p1, Cn.e] <;> ring)

private theorem det_holJacMatrix_heisMap (a w : Cn 2) :
    (Catlin.holJacMatrix (heisMap a) w).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [Catlin.holJacMatrix_apply, dz_heisMap_zero, dz_heisMap_one]

private theorem iter_dzDir_zero (v : Cn 2) : ∀ m : ℕ, (dzDir v)^[m] (0 : Cn 2 → ℂ) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_dzDir_zero v m]; funext x; simp [dzDir]

private theorem iter_dzbarDir_zero (v : Cn 2) : ∀ m : ℕ, (dzbarDir v)^[m] (0 : Cn 2 → ℂ) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_dzbarDir_zero v m]; funext x; simp [dzbarDir]

private theorem wirt_coord0_le (α β : Fin 2 → ℕ) {w : Cn 2} (hw : w ∈ unitPolydisc 2) :
    ‖wirt α β (fun z : Cn 2 => z 0) w‖ ≤ 1 := by
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  have hdb : ∀ j : Fin 2, dzbarDir (Cn.e j) (fun z : Cn 2 => z 0) = 0 := by
    intro j; funext z; exact Sanity.dzbar_coord 0 j z
  have hd1 : dzDir (Cn.e 1) (fun z : Cn 2 => z 0) = 0 := by
    funext z; change dz 1 (fun w : Cn 2 => w 0) z = 0; rw [Sanity.dz_coord]; simp
  have hd0 : dzDir (Cn.e 0) (fun z : Cn 2 => z 0) = fun _ => 1 := by
    funext z; change dz 0 (fun w : Cn 2 => w 0) z = 1; rw [Sanity.dz_coord]; simp
  have hd0_const : dzDir (Cn.e 0) (fun _ : Cn 2 => (1 : ℂ)) = 0 := by
    funext z; simp [dzDir]
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil]
  cases β 1 with
  | succ _ =>
    rw [Function.iterate_succ_apply, hdb 1, iter_dzbarDir_zero, iter_dzbarDir_zero,
      iter_dzDir_zero, iter_dzDir_zero]
    simp
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    cases β 0 with
    | succ _ =>
      rw [Function.iterate_succ_apply, hdb 0, iter_dzbarDir_zero, iter_dzDir_zero, iter_dzDir_zero]
      simp
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      cases α 1 with
      | succ _ =>
        rw [Function.iterate_succ_apply, hd1, iter_dzDir_zero, iter_dzDir_zero]
        simp
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        cases α 0 with
        | zero => exact (hw 0).le
        | succ r =>
          rw [Function.iterate_succ_apply, hd0]
          cases r with
          | zero => simp
          | succ _ =>
            rw [Function.iterate_succ_apply, hd0_const, iter_dzDir_zero]
            simp

private theorem wirt_siegelR_le (α β : Fin 2 → ℕ) {w : Cn 2} (hw : w ∈ unitPolydisc 2) :
    ‖wirt α β (cplx W7a1.siegelR) w‖ ≤ 3 := by
  have hz0_sm : ContDiffOn ℝ ∞ (fun z : Cn 2 => z 0) (unitPolydisc 2) :=
    (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff).contDiffOn
  have hcz0_sm : ContDiffOn ℝ ∞ (fun z : Cn 2 => conj (z 0)) (unitPolydisc 2) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hz0_sm
  have hhalf_sm : ContDiffOn ℝ ∞ (cplx W8a.halfR) (unitPolydisc 2) :=
    W8a.contDiff_halfR.contDiffOn.cplx
  have hcm_sm : ContDiffOn ℝ ∞ (W7a1.cm1 1 1 1) (unitPolydisc 2) := by
    have hz1 : ContDiff ℝ ∞ (fun y : Cn 2 => y 1) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    have hcz1 : ContDiff ℝ ∞ (fun y : Cn 2 => conj (y 1)) :=
      Complex.conjCLE.contDiff.comp hz1
    exact ((contDiff_const.mul (hz1.pow 1)).mul (hcz1.pow 1)).contDiffOn
  have hcplx_half : cplx W8a.halfR = (fun z : Cn 2 => z 0) + (fun z : Cn 2 => conj (z 0)) := by
    funext z
    simp only [cplx, W8a.halfR, Pi.add_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [Complex.add_conj]
    push_cast
    ring
  have hhalf_le : ‖wirt α β (cplx W8a.halfR) w‖ ≤ 2 := by
    rw [hcplx_half, wirt_add_on α β hz0_sm hcz0_sm isOpen_unitPolydisc (by simp) hw]
    have h1 := wirt_coord0_le α β hw
    have h2 : ‖wirt α β (fun z : Cn 2 => conj (z 0)) w‖ ≤ 1 := by
      rw [wirt_conj_on α β hz0_sm isOpen_unitPolydisc (by simp) hw, RCLike.norm_conj]
      exact wirt_coord0_le β α hw
    linarith [h1, h2, norm_add_le (wirt α β (fun z : Cn 2 => z 0) w)
      (wirt α β (fun z : Cn 2 => conj (z 0)) w)]
  have hsplit : cplx W7a1.siegelR = cplx W8a.halfR + W7a1.cm1 1 1 1 := by
    funext z
    rw [W7a1.cplx_siegelR, hcplx_half]
    simp [W7a1.cm1]
  rw [hsplit, wirt_add_on α β hhalf_sm hcm_sm isOpen_unitPolydisc (by simp) hw]
  have hB : ‖wirt α β (W7a1.cm1 1 1 1) w‖ ≤ 1 := by
    simpa using (W7a1.wirt_cm1_props α β 1 1 1).1 w hw
  linarith [hhalf_le, hB, norm_add_le (wirt α β (cplx W8a.halfR) w) (wirt α β (W7a1.cm1 1 1 1) w)]

private theorem wirt_halfR2_le (α β : Fin 2 → ℕ) {w : Cn 2} (hw : w ∈ unitPolydisc 2) :
    ‖wirt α β (cplx W8a.halfR2) w‖ ≤ 2 := by
  have hz1_sm : ContDiffOn ℝ ∞ (W7a1.cm1 1 1 0) (unitPolydisc 2) :=
    (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff).contDiffOn.congr
      fun z _ => by simp [W7a1.cm1]
  have hcz1_sm : ContDiffOn ℝ ∞ (W7a1.cm1 1 0 1) (unitPolydisc 2) :=
    (Complex.conjCLE.contDiff.comp
      (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn.congr
      fun z _ => by simp [W7a1.cm1]
  have hcplx : cplx W8a.halfR2 = W7a1.cm1 1 1 0 + W7a1.cm1 1 0 1 := by
    funext z
    simp only [cplx, W8a.halfR2, W7a1.cm1, Pi.add_apply, one_mul, pow_one, pow_zero, mul_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [Complex.add_conj]
    push_cast
    ring
  rw [hcplx, wirt_add_on α β hz1_sm hcz1_sm isOpen_unitPolydisc (by simp) hw]
  have h1 : ‖wirt α β (W7a1.cm1 1 1 0) w‖ ≤ 1 := by
    simpa using (W7a1.wirt_cm1_props α β 1 1 0).1 w hw
  have h2 : ‖wirt α β (W7a1.cm1 1 0 1) w‖ ≤ 1 := by
    simpa using (W7a1.wirt_cm1_props α β 1 0 1).1 w hw
  linarith [h1, h2, norm_add_le (wirt α β (W7a1.cm1 1 1 0) w) (wirt α β (W7a1.cm1 1 0 1) w)]

private theorem dz_normSq_coord1_zero (j : Fin 2) :
    dz j (cplx (fun w : Cn 2 => ‖w 1‖ ^ 2)) 0 = 0 := by
  let re1 : Cn 2 →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  let im1 : Cn 2 →L[ℝ] ℝ :=
    Complex.imCLM.comp ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  have hfn : (fun w : Cn 2 => ‖w 1‖ ^ 2) =
      fun w => re1 w * re1 w + im1 w * im1 w := by
    funext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rfl
  have hfd0 : HasFDerivAt (fun w : Cn 2 => ‖w 1‖ ^ 2)
      ((re1 0 • re1 + re1 0 • re1) + (im1 0 • im1 + im1 0 • im1)) 0 := by
    rw [hfn]
    exact (re1.hasFDerivAt.mul re1.hasFDerivAt).add (im1.hasFDerivAt.mul im1.hasFDerivAt)
  have hfc : HasFDerivAt (cplx (fun w : Cn 2 => ‖w 1‖ ^ 2))
      (Complex.ofRealCLM.comp ((re1 0 • re1 + re1 0 • re1) + (im1 0 • im1 + im1 0 • im1))) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp 0 hfd0
  simp [dz, dzDir, hfc.fderiv, re1, im1]

private theorem dz_halfR2_one_zero (j : Fin 2) :
    dz j (0 : Cn 2 → ℂ) 0 = 0 := by
  simp [dz, dzDir]

/-- Locus-stratified relation on `bΩ_S ∩ B_1(0)`:
points on `{z_1 = 0}` carry `[1, 3]` and generic points `{z_1 ≠ 0}` carry `[1, 2]`. -/
def siegelSys (_s : ℝ) (_γ : ℕ) (p : Cn 2) (Θ : _root_.List ℝ) : Prop :=
  p ∈ frontier W7a1.siegelOmega ∩ Metric.ball 0 1 ∧
    ((p 1 = 0 ∧ Θ = [1, 3]) ∨ (p 1 ≠ 0 ∧ Θ = [1, 2]))

private theorem dz_heisMap_le {a : Cn 2} (haV : a ∈ Metric.ball 0 1) :
    ∀ i j : Fin 2, ∀ w ∈ unitPolydisc 2,
      ‖dz j (fun z => heisMap a z i) w‖ ≤ W8a.siegelClass.C_N * 1 := by
  intro i j w _
  have ha1_le : ‖a 1‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at haV
    exact (PiLp.norm_apply_le a 1).trans haV.le
  dsimp [W8a.siegelClass]
  fin_cases i
  · change ‖dz j (fun z => heisMap a z 0) w‖ ≤ 3 * 1
    rw [dz_heisMap_zero]
    fin_cases j <;> simp
    linarith
  · change ‖dz j (fun z => heisMap a z 1) w‖ ≤ 3 * 1
    rw [dz_heisMap_one]
    fin_cases j <;> simp

/-- Explicit Regime A `LWData` (`p = 0, I = {1}`) at `a ∈ bΩ_S ∩ B_1(0)` with `a 1 = 0`
and `Θ = [1, 3]`, dropping into `sysDropSet`. -/
def siegelRegimeADatum {s : ℝ} (hs : s ∈ Set.Ioc 0 (1 / 2)) (γ : ℕ)
    {a : Cn 2} (haf : a ∈ frontier W7a1.siegelOmega) (haV : a ∈ Metric.ball 0 1)
    (ha1_zero : a 1 = 0) :
    LWData siegelBallSetting W8a.siegelClass a
      (scales 2 siegelBallSetting.q 3 s (listPlus 3 [1, 3]))
      (sysDropSet siegelBallSetting 3 (Metric.ball 0 1) siegelSys s γ [1, 3]) :=
  let δ := scales 2 siegelBallSetting.q 3 s (listPlus 3 [1, 3])
  have hδ_pos : 0 < δ := scales_pos hs.1 _
  have hδ_le_one : δ ≤ 1 := scales_le_one (by decide) hs.1.le (by linarith [hs.2]) _
  have hra : W7a1.siegelR a = 0 :=
    (W7a1.isDefiningOn_siegel.mem_frontier_iff (Set.mem_univ a)).mp haf
  { a_mem_frontier := haf
    a_mem_U₀ := Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4) haV
    δ_pos := hδ_pos
    δ_le_one := hδ_le_one
    P_sub_frontier := sysDropSet_sub_frontier
    p := 0
    hp := by decide
    ψ := heisMap a
    hol_ψ := (differentiable_heisMap a).differentiableOn
    injOn_ψ := (injective_heisMap a).injOn
    mapsTo_ψ := mapsTo_heisMap_ball4 haV
    det_ne_zero := fun w _ => by rw [det_holJacMatrix_heisMap]; exact one_ne_zero
    ψ_zero := heisMap_at_origin a
    M := fun _ => 1
    M_lower := fun _ => by
      change (1 / 2 : ℝ) * δ ^ ((1 : ℝ) / 4) ≤ 1
      have hr : δ ^ ((1 : ℝ) / 4) ≤ 1 :=
        Real.rpow_le_one hδ_pos.le hδ_le_one (by norm_num)
      linarith
    M_upper := fun _ => by dsimp [W8a.siegelClass]; norm_num
    dz_ψ_le := dz_heisMap_le haV
    det_ge := fun w _ => by
      rw [det_holJacMatrix_heisMap, norm_one]
      dsimp [W8a.siegelClass]
      norm_num
    r₁ := W7a1.siegelR
    rk := fun _ => W8a.halfR2
    h_ψ := fun _ => 1
    R₁ := fun w => ‖w 1‖ ^ 2
    Rk := fun _ _ => 0
    smooth_r₁ := W7a1.contDiff_siegelR.contDiffOn
    smooth_rk := fun _ _ _ => W8a.contDiff_halfR2.contDiffOn
    smooth_h_ψ := contDiffOn_const
    h_ψ_pos := fun _ _ => zero_lt_one
    r₁_eq_mul := fun w _ => by
      change W7a1.siegelR w = 1 * W7a1.siegelR (heisMap a w)
      rw [siegelR_heisMap hra w, one_mul]
    wirt_r₁_le := fun α β _ _ w hw => wirt_siegelR_le α β hw
    wirt_rk_le := fun _ _ _ α β _ _ w hw => by
      have h2 := wirt_halfR2_le α β hw
      dsimp [W8a.siegelClass]
      linarith
    r₁_decomp := fun w _ => by
      rw [Fin.sum_univ_two]
      simp [W7a1.siegelR]
    R₁_zero := by simp
    dz_R₁_zero := dz_normSq_coord1_zero
    dz_dzbar_R₁_zero := fun _ _ hj1 hj0 => by omega
    rk_decomp := fun k hk1 hk2 _ _ => by
      have hk_eq : k = (1 : Fin 2) := by
        change 1 ≤ k.val at hk1
        change k.val < 2 at hk2
        exact Fin.ext (by omega)
      subst hk_eq
      simp [W8a.halfR2]
    dz_Rk_zero := fun _ j _ _ _ => dz_halfR2_one_zero j
    drop := fun w' _ hbf _ hmax => by
      have hc_pos : 0 < W8a.siegelClass.c_D * δ ^ 4 := by
        dsimp [W8a.siegelClass]; positivity
      obtain ⟨_, _, hrk⟩ := (le_maxAbsRk_iff_exists hc_pos).mp hmax
      have hw1_ne : w' 1 ≠ 0 := by
        intro hw0
        have hhalf0 : W8a.halfR2 w' = 0 := by simp [W8a.halfR2, hw0]
        rw [hhalf0, abs_zero] at hrk
        linarith
      have hz1_ne : heisMap a w' 1 ≠ 0 := by
        rw [heisMap_one_coord, ha1_zero, zero_add]
        exact hw1_ne
      by_cases hzV : heisMap a w' ∈ Metric.ball (0 : Cn 2) 1
      · exact mem_sysDropSet_of_lt ⟨hbf, hzV⟩ mem_12_gammaPrimeTop lt_12_13
          ⟨⟨hbf, hzV⟩, Or.inr ⟨hz1_ne, rfl⟩⟩
      · exact mem_sysDropSet_of_notMem_V_s hbf hzV }

/-- Concrete 2-generation `SystemSupply` (`G = L = 2`) on `siegelBallSetting`. -/
def siegelSupply :
    SystemSupply siegelBallSetting 3 W8a.siegelClass (Metric.ball 0 1) (1 / 2) where
  two_le_T := by decide
  isOpen_V_s := Metric.isOpen_ball
  V_s_sub_U₀ := Metric.ball_subset_ball (by norm_num)
  z₀_mem_V_s := Metric.mem_ball_self (by norm_num)
  s₀_pos := by norm_num
  s₀_lt_one := by norm_num
  Sys := siegelSys
  sys_mem := by
    rintro s _ γ _ p Θ ⟨hp, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩
    · exact ⟨hp, mem_13_gammaPrimeTop⟩
    · exact ⟨hp, mem_12_gammaPrimeTop⟩
  sys1 := by
    intro s _ p hp
    by_cases hp1 : p 1 = 0
    · exact ⟨[1, 3], mem_13_gammaPrimeTop, hp, Or.inl ⟨hp1, rfl⟩⟩
    · exact ⟨[1, 2], mem_12_gammaPrimeTop, hp, Or.inr ⟨hp1, rfl⟩⟩
  sys2 := by
    intro s hs γ _ a Θ ⟨⟨haf, haV⟩, hbranch⟩
    rcases hbranch with ⟨ha1_zero, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨siegelRegimeADatum hs γ haf haV ha1_zero⟩
    · -- Regime B (`a 1 ≠ 0`, `Θ = [1, 2]`, `p = 1 = d - 1`, `I = ∅`)
      have haU : a ∈ siegelBallSetting.U₀ :=
        Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4) haV
      have hra : W7a1.siegelR a = 0 :=
        (W7a1.isDefiningOn_siegel.mem_frontier_iff (Set.mem_univ a)).mp haf
      let δ := scales 2 siegelBallSetting.q 3 s (listPlus 3 [1, 2])
      have hδ_pos : 0 < δ := scales_pos hs.1 _
      have hδ_le_one : δ ≤ 1 := scales_le_one (by decide) hs.1.le (by linarith [hs.2]) _
      have hM_low : (1 / 2 : ℝ) * δ ^ ((1 : ℝ) / 4) ≤ 1 := by
        have hr : δ ^ ((1 : ℝ) / 4) ≤ 1 :=
          Real.rpow_le_one hδ_pos.le hδ_le_one (by norm_num)
        linarith
      refine ⟨{
        a_mem_frontier := haf
        a_mem_U₀ := haU
        δ_pos := hδ_pos
        δ_le_one := hδ_le_one
        P_sub_frontier := sysDropSet_sub_frontier
        p := 1
        hp := by decide
        ψ := heisMap a
        hol_ψ := (differentiable_heisMap a).differentiableOn
        injOn_ψ := (injective_heisMap a).injOn
        mapsTo_ψ := mapsTo_heisMap_ball4 haV
        det_ne_zero := fun w _ => by rw [det_holJacMatrix_heisMap]; exact one_ne_zero
        ψ_zero := heisMap_at_origin a
        M := fun _ => 1
        M_lower := fun _ => hM_low
        M_upper := fun _ => by dsimp [W8a.siegelClass]; norm_num
        dz_ψ_le := dz_heisMap_le haV
        det_ge := fun w _ => by
          rw [det_holJacMatrix_heisMap, norm_one]
          dsimp [W8a.siegelClass]
          norm_num
        r₁ := W7a1.siegelR
        rk := fun _ _ => 0
        h_ψ := fun _ => 1
        R₁ := fun _ => 0
        Rk := fun _ _ => 0
        smooth_r₁ := W7a1.contDiff_siegelR.contDiffOn
        smooth_rk := fun _ _ _ => contDiffOn_const
        smooth_h_ψ := contDiffOn_const
        h_ψ_pos := fun _ _ => zero_lt_one
        r₁_eq_mul := fun w _ => by
          change W7a1.siegelR w = 1 * W7a1.siegelR (heisMap a w)
          rw [siegelR_heisMap hra w, one_mul]
        wirt_r₁_le := fun α β _ _ w hw => wirt_siegelR_le α β hw
        wirt_rk_le := fun _ hk1 hk2 => by
          change 2 ≤ _ at hk1; change _ < 2 at hk2; omega
        r₁_decomp := fun w _ => by
          rw [Fin.sum_univ_two]
          simp [W7a1.siegelR]
        R₁_zero := rfl
        dz_R₁_zero := fun j => by simp [dz, dzDir]
        dz_dzbar_R₁_zero := fun _ _ _ _ _ => by simp [dz, dzDir]
        rk_decomp := fun _ hk1 hk2 => by
          change 2 ≤ _ at hk1; change _ < 2 at hk2; omega
        dz_Rk_zero := fun _ _ hk1 hk2 => by
          change 2 ≤ _ at hk1; change _ < 2 at hk2; omega
        drop := fun _ _ _ _ hmax => by
          rw [maxAbsRk_of_empty (by decide : siegelBallSetting.d ≤ 1 + 1)] at hmax
          dsimp [W8a.siegelClass] at hmax
          change 1 * δ ^ 4 ≤ 0 at hmax
          linarith [pow_pos hδ_pos 4] }⟩

theorem siegelSupply_G : siegelSupply.G = 2 :=
  topCountL_2_1_3

theorem siegelSupply_dropSets_proper :
    (0 : Cn 2) ∉ siegelSupply.dropSet (1 / 4) 0 [1, 3] ∧
      (0 : Cn 2) ∉ siegelSupply.dropSet (1 / 4) 0 [1, 2] := by
  have h0V : (0 : Cn 2) ∈ Metric.ball (0 : Cn 2) 1 := Metric.mem_ball_self (by norm_num)
  refine ⟨?_, ?_⟩
  · intro hmem
    obtain ⟨_, Θ', _, hlt, _, hcases⟩ := siegelSupply.drop_in_V_s hmem h0V
    rcases hcases with ⟨_, rfl⟩ | ⟨hne, _⟩
    · exact lt_irrefl _ hlt
    · exact hne rfl
  · have hlast : ([1, 2] : _root_.List ℝ) = thetaLast 2 1 3 := thetaFirst_and_Last_2_1_3.2.1.symm
    rw [SystemSupply.dropSet, hlast]
    change (0 : Cn 2) ∉ sysDropSet siegelBallSetting 3 _ _ _ _ (thetaLast 2 siegelBallSetting.q 3)
    rw [sysDropSet_thetaLast_eq_diff]
    intro hdiff
    exact hdiff.2 h0V

def siegelDropPt : Cn 2 :=
  Cn.mk fun j => if j = 0 then (-1 / 32 : ℂ) else (1 / 4 : ℂ)

/-- Concrete end-to-end multitype drop at `a = 0`, `s = 1/4`, `γ = 0`, `Θ = [1, 3]`:
`siegelDropPt = (-1/32, 1/4)` triggers `(LW5)` on `siegelRegimeADatum` and lands in
`Sys^{1/4}_1` with strictly smaller multitype `[1, 2] < [1, 3]`. -/
theorem siegelSupply_triggered_multitype_drop :
    ∃ Θ' ∈ gammaPrimeTop 2 1 3,
      Θ' < [1, 3] ∧ siegelSupply.Sys (1 / 4) 1 siegelDropPt Θ' := by
  have hs : (1 / 4 : ℝ) ∈ Set.Ioc 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
  have ha0_V : (0 : Cn 2) ∈ Metric.ball 0 1 := Metric.mem_ball_self (by norm_num)
  let D₀ := siegelRegimeADatum hs 0 siegelBallSetting.z₀_mem_frontier ha0_V rfl
  have hw_poly : siegelDropPt ∈ unitPolydisc 2 := by
    intro j
    fin_cases j <;> simp [siegelDropPt] <;> norm_num
  have hψ_eq : D₀.ψ siegelDropPt = siegelDropPt := by
    change heisMap 0 siegelDropPt = siegelDropPt
    apply Cn.ext; intro j; fin_cases j <;> simp [heisMap, Cn.e]
  have hbf : siegelDropPt ∈ frontier W7a1.siegelOmega := by
    rw [W7a1.isDefiningOn_siegel.mem_frontier_iff (Set.mem_univ _)]
    simp [W7a1.siegelR, siegelDropPt]
    norm_num
  have hv_ball : siegelDropPt ∈ Metric.ball (0 : Cn 2) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖siegelDropPt‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [siegelDropPt]
      norm_num
    nlinarith [norm_nonneg siegelDropPt]
  have hscale : scales 2 1 3 (1 / 4) (listPlus 3 [1, 3]) = 1 / 4 := by
    change scales 2 1 3 (1 / 4) [1, 3, 3] = 1 / 4
    rw [scales_def, scaleRank_133_and_123.1, pow_zero, pow_one]
  have hdist : ‖D₀.ψ siegelDropPt - 0‖ < (scales 2 1 3 (1 / 4) (listPlus 3 [1, 3])) ^ ((1 : ℝ) / 2) := by
    rw [hψ_eq, sub_zero, hscale]
    have hr : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
      have hsq : ((1 / 2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = 1 / 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h14 : (1 / 2 : ℝ) ^ (2 : ℕ) = 1 / 4 := by norm_num
      rwa [h14] at hsq
    rw [hr]
    simpa [Metric.mem_ball, dist_zero_right] using hv_ball
  have hbf_ψ : D₀.ψ siegelDropPt ∈ frontier siegelBallSetting.Ω := by
    rw [hψ_eq]
    exact hbf
  have hmemP : D₀.ψ siegelDropPt ∈ siegelSupply.dropSet (1 / 4) 0 [1, 3] := by
    apply D₀.drop siegelDropPt hw_poly hbf_ψ hdist
    have h1I : (1 : Fin 2) ∈ indexSetI 2 D₀.p siegelBallSetting.d := by
      change (1 : Fin 2) ∈ indexSetI 2 0 2
      simp [indexSetI]
    calc W8a.siegelClass.c_D * (scales 2 1 3 (1 / 4) (listPlus 3 [1, 3])) ^ 4
        = (1 / 4 : ℝ) ^ 4 := by rw [hscale]; dsimp [W8a.siegelClass]; ring
      _ ≤ 1 / 2 := by norm_num
      _ = |D₀.rk 1 siegelDropPt| := by
          change 1 / 2 = |W8a.halfR2 siegelDropPt|
          simp [W8a.halfR2, siegelDropPt]
          norm_num
      _ ≤ maxAbsRk D₀.p siegelBallSetting.d D₀.rk siegelDropPt :=
          abs_rk_le_maxAbsRk h1I siegelDropPt
  rw [hψ_eq] at hmemP
  exact (siegelSupply.drop_in_V_s hmemP
    (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hv_ball)).2

theorem siegelSupply_datum_at_origin_zero :
    let hs : (1 / 4 : ℝ) ∈ Set.Ioc 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
    let hγ : 0 < siegelSupply.G := by rw [siegelSupply_G]; decide
    let ha0 : siegelSupply.Sys (1 / 4) 0 0 [1, 3] :=
      ⟨⟨siegelBallSetting.z₀_mem_frontier, Metric.mem_ball_self (by norm_num)⟩, Or.inl ⟨rfl, rfl⟩⟩
    (siegelSupply.datum hs hγ ha0).ψ 0 = 0 := by
  intro hs hγ ha0
  exact (siegelSupply.datum hs hγ ha0).ψ_zero

/-! ## 4. Unconditional `IsCollarConsts` and `assemblyConstants` (`c87:aux:W8-assembly-constants`) -/

def halfBallSetting : W8.Setting 2 where
  q := 1
  hq_pos := le_rfl
  hq_le := by decide
  Ω := W8a.halfΩ
  z₀ := 0
  U₀ := Metric.ball 0 4
  isBounded_U₀ := Metric.isBounded_ball
  z₀_mem_U₀ := Metric.mem_ball_self (by norm_num)
  z₀_mem_frontier := by rw [W8a.frontier_halfΩ]; simp
  r := W8a.halfR
  isDefiningOn :=
    { isOpen := Metric.isOpen_ball
      smooth := W8a.contDiff_halfR.contDiffOn
      dr_ne := fun z _ => W8a.fderiv_halfR_ne_zero z
      mem_iff := fun _ _ => Iff.rfl }
  leviPscOn := fun z _ _ ξ _ => by simp [W8a.leviAt_halfR_zero]

/-- Unconditional verification of `IsCollarConsts` on `halfBallSetting` with `ρ_π = 1/2, C_π = 1`. -/
theorem isCollarConsts_halfBall :
    IsCollarConsts halfBallSetting (1 / 2) 1 where
  ρ_π_pos := by norm_num
  ρ_π_le_one := by norm_num
  one_le_C_π := le_rfl
  closedBall_four_sub_U₀ := fun z hz => by
    change z ∈ Metric.closedBall 0 (4 * (1 / 2)) at hz
    change z ∈ Metric.ball 0 4
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    linarith
  pi_mem_frontier_inter_ball := fun z ⟨_, hzb⟩ => by
    have hpf := pi_mem_frontier halfBallSetting z
    refine ⟨hpf, ?_⟩
    let p_z : Cn 2 := Cn.mk fun j => if j = 0 then (z 0).im * Complex.I else z 1
    have hp_front : p_z ∈ frontier W8a.halfΩ := by
      rw [W8a.frontier_halfΩ]
      simp [p_z]
    have hsub_norm : ‖z - p_z‖ = |(z 0).re| := by
      have hsq : ‖z - p_z‖ ^ 2 = |(z 0).re| ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, sq_abs]
        have h0 : ‖(z - p_z) 0‖ ^ 2 = (z 0).re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [p_z]
          ring
        have h1 : ‖(z - p_z) 1‖ ^ 2 = 0 := by simp [p_z]
        linarith
      nlinarith [norm_nonneg (z - p_z), abs_nonneg (z 0).re]
    have hpi_le : ‖z - halfBallSetting.pi z‖ ≤ |(z 0).re| :=
      hsub_norm ▸ norm_sub_pi_le halfBallSetting z hp_front
    have hre_le : |(z 0).re| ≤ ‖z‖ :=
      (Complex.abs_re_le_norm (z 0)).trans (PiLp.norm_apply_le z 0)
    change z ∈ Metric.ball 0 (1 / 2) at hzb
    change halfBallSetting.pi z ∈ Metric.ball 0 (3 * (1 / 2))
    rw [Metric.mem_ball, dist_zero_right] at hzb ⊢
    have htri : ‖halfBallSetting.pi z‖ ≤ ‖z‖ + ‖halfBallSetting.pi z - z‖ :=
      norm_le_insert' (halfBallSetting.pi z) z
    rw [norm_sub_rev] at htri
    linarith
  norm_sub_pi_le := fun z _ => by
    let p_z : Cn 2 := Cn.mk fun j => if j = 0 then (z 0).im * Complex.I else z 1
    have hp_front : p_z ∈ frontier W8a.halfΩ := by
      rw [W8a.frontier_halfΩ]
      simp [p_z]
    have hsub_norm : ‖z - p_z‖ = |(z 0).re| := by
      have hsq : ‖z - p_z‖ ^ 2 = |(z 0).re| ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, sq_abs]
        have h0 : ‖(z - p_z) 0‖ ^ 2 = (z 0).re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [p_z]
          ring
        have h1 : ‖(z - p_z) 1‖ ^ 2 = 0 := by simp [p_z]
        linarith
      nlinarith [norm_nonneg (z - p_z), abs_nonneg (z 0).re]
    have hpi_le : ‖z - halfBallSetting.pi z‖ ≤ |(z 0).re| :=
      hsub_norm ▸ norm_sub_pi_le halfBallSetting z hp_front
    have habs : |W8a.halfR z| = 2 * |(z 0).re| := by
      unfold W8a.halfR
      rw [abs_mul, abs_of_pos zero_lt_two]
    change ‖z - halfBallSetting.pi z‖ ≤ 1 * |W8a.halfR z|
    linarith [abs_nonneg (z 0).re]

theorem assemblyOverlapD_and_epsW_values :
    assemblyOverlapD 2 1 1 = 83521 ∧
      assemblyEpsW 2 1 3 = 1 / 19683 ∧
      0 < assemblyS1 (1 / 2) (1 / 2) 1 (1 / 2) 167042 ∧
      assemblyS1 (1 / 2) (1 / 2) 1 (1 / 2) 167042 ≤ 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold assemblyOverlapD
    norm_num
  · rw [assemblyEpsW_eq_inv_three_expALast, expA_and_rhoScale_2_1_3.2.1]
    norm_num
  · exact assemblyS1_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hg := isGreatest_assemblyS1 (s₀ := 1 / 2) (δ_K := 1 / 2) (C_π := 1)
      (c_star := 1 / 2) (C_L := 167042)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hg.1.2.1.trans (min_le_left _ _)

/-- End-to-end constructive instantiation check for `assemblyConstants.ofSpecs` on `siegelSupply`. -/
theorem assemblyConstants_ofSpecs_siegel_check
    {ρ_π C_π C_b C_v C_star c_star δ_K : ℝ}
    (hcol : IsCollarConsts siegelBallSetting ρ_π C_π)
    (hthm91 : IsThm91Consts siegelBallSetting (MetricData.euclidean siegelBallSetting)
      W8a.siegelClass ρ_π C_b C_v C_star c_star δ_K) :
    let ac := assemblyConstants.ofSpecs siegelSupply hcol hthm91
    ac.L = 2 ∧ 0 < ac.s₁ ∧ ac.s₁ ≤ 1 / 2 ∧ (0 : Cn 2) ∈ ac.W ∧ ac.W ⊆ Metric.ball 0 1 := by
  intro ac
  exact ⟨topCountL_2_1_3, ac.s₁_pos, ac.s₁_le_s₀, ac.z₀_mem_W, ac.W_sub_V_s⟩

end

end Catlin.Sanity.W8b
