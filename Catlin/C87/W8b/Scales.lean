import Catlin.C87.W7a1.DeltaScale
import Catlin.C87.W8b.Lists

/-!
# Catlin.C87.W8b.Scales

Double-exponential scales `δ_s(Λ) = s^{β^{m(Λ)}}` and descending enumeration
`Γ'_d(T) = {Θ_1 > Θ_2 > ⋯ > Θ_L}` with exponents `A_l = β^{m(Θ_l^+)}` and level scales
`ρ_l = δ_s(Θ_l^+) = s^{A_l}` for Chapter W8b (Catlin 1987, §9, Definition 34.4, blueprint
label `c87:aux:W8-scales`):

* `scaleBeta T n = T ^ (2 * n)` (`β`), `scaleRank n q T Λ = #{Λ' ∈ Γ(T) : Λ < Λ'}` (`m(Λ)`),
  and `scales n q T s Λ = s^{β^{m(Λ)}}` (`δ_s(Λ)`), all reducible abbreviations definitionally
  equal (`rfl`) to W7a's `deltaExpBase`, `deltaRank`, and `deltaScale`.
* `topCountL n q T = (gammaPrimeTopFinset n q T).card` (`L := |Γ'_d(T)|`).
* `thetaList n q T`: strictly descending `List` enumeration `[Θ_1, …, Θ_L]` of `Γ'_d(T)` in
  lexicographic order.
* `thetaAt n q T l` (`Θ_l`), `expA n q T l` (`A_l := β^{m(Θ_l^+)}`), `rhoScale n q T s l`
  (`ρ_l := δ_s(Θ_l^+) = s^{A_l}` by `rfl`) for `1`-based indices `1 ≤ l ≤ L` (with `0`-based
  `Fin` counterparts `thetaFin`, `expAFin`, `rhoFin` and terminal aliases `thetaFirst`,
  `thetaLast`, `expALast`, `rhoLast`).
* Complete order-indexing and positivity API for `c87:aux:W8-scale-facts` and `c87:aux:W8-assembly`.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W8

/-! ## 1. Base exponent `β`, rank `m(Λ)`, and scale `δ_s(Λ)` (`rfl` with `W7a1`) -/

/-- Double-exponential base `β := T^{2n}`, definitionally equal to `Catlin.C87.deltaExpBase T n`. -/
abbrev scaleBeta (T n : ℕ) : ℕ :=
  Catlin.C87.deltaExpBase T n

/-- Upper-tail rank `m(Λ) := #{Λ' ∈ Γ(T) : Λ < Λ'}`, definitionally equal to
`Catlin.C87.deltaRank n q T Λ` and defined totally for every `Λ : _root_.List ℝ`. -/
noncomputable abbrev scaleRank (n q T : ℕ) (Λ : _root_.List ℝ) : ℕ :=
  Catlin.C87.deltaRank n q T Λ

/-- [c87:aux:W8-scales] Closed-form double-exponential scale
`δ_s(Λ) := s^{(T^{2n})^{m(Λ)}}` on admissible lists `Λ ∈ Γ(T)` with base parameter `s`
and upper-tail count `m(Λ) = #{Λ' ∈ Γ(T) : Λ < Λ'}`, definitionally equal to W7a's
`Catlin.C87.deltaScale n q T s Λ` (Definition 34.4, Catlin 1987, (4.3)–(4.4), p. 157). -/
noncomputable abbrev scales (n q T : ℕ) (s : ℝ) (Λ : _root_.List ℝ) : ℝ :=
  Catlin.C87.deltaScale n q T s Λ

/-- Paper-notation alias `δ_s(Λ) = scales n q T s Λ`. -/
noncomputable abbrev deltaS (n q T : ℕ) (s : ℝ) (Λ : _root_.List ℝ) : ℝ :=
  scales n q T s Λ

section BasicScaleAPI

theorem scaleBeta_def (T n : ℕ) : scaleBeta T n = T ^ (2 * n) := rfl

theorem scaleRank_def (n q T : ℕ) (Λ : _root_.List ℝ) :
    scaleRank n q T Λ = {Λ' ∈ gammaT n q T | Λ < Λ'}.ncard := rfl

theorem scales_def (n q T : ℕ) (s : ℝ) (Λ : _root_.List ℝ) :
    scales n q T s Λ = s ^ (scaleBeta T n ^ scaleRank n q T Λ) := rfl

theorem scaleRank_eq_card_filter (n q T : ℕ) (Λ : _root_.List ℝ) :
    scaleRank n q T Λ = ((gammaTFinset n q T).filter (Λ < ·)).card :=
  Catlin.C87.deltaRank_eq_finset_card n q T Λ

theorem one_le_scaleBeta {T : ℕ} (hT : 1 ≤ T) (n : ℕ) :
    1 ≤ scaleBeta T n :=
  Catlin.C87.one_le_deltaExpBase hT n

theorem four_le_scaleBeta {T n : ℕ} (hT : 2 ≤ T) (hn : 1 ≤ n) :
    4 ≤ scaleBeta T n := by
  have h2n : 2 ≤ 2 * n := by omega
  calc 4 = 2 ^ 2 := by decide
    _ ≤ T ^ 2 := Nat.pow_le_pow_left hT 2
    _ ≤ T ^ (2 * n) := Nat.pow_le_pow_right (by omega) h2n

theorem two_le_scaleBeta {T n : ℕ} (hT : 2 ≤ T) (hn : 1 ≤ n) :
    2 ≤ scaleBeta T n :=
  le_trans (by decide : 2 ≤ 4) (four_le_scaleBeta hT hn)

theorem three_le_four_mul_scaleBeta_sub_five {T n : ℕ} (hT : 2 ≤ T) (hn : 1 ≤ n) :
    3 ≤ 4 * scaleBeta T n - 5 := by
  have h4 := four_le_scaleBeta hT hn
  omega

theorem one_le_scaleBeta_pow {T : ℕ} (hT : 1 ≤ T) (n m : ℕ) :
    1 ≤ scaleBeta T n ^ m :=
  Catlin.C87.one_le_deltaExpBase_pow hT n m

theorem scales_pos {n q T : ℕ} {s : ℝ} (hs : 0 < s) (Λ : _root_.List ℝ) :
    0 < scales n q T s Λ :=
  Catlin.C87.deltaScale_pos hs Λ

theorem scales_nonneg {n q T : ℕ} {s : ℝ} (hs : 0 ≤ s) (Λ : _root_.List ℝ) :
    0 ≤ scales n q T s Λ :=
  Catlin.C87.deltaScale_nonneg hs Λ

theorem scales_le_self {n q T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (Λ : _root_.List ℝ) :
    scales n q T s Λ ≤ s :=
  Catlin.C87.deltaScale_le_self hT hs0 hs1 Λ

theorem scales_lt_one {n q T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (Λ : _root_.List ℝ) :
    scales n q T s Λ < 1 :=
  (scales_le_self hT hs0 hs1.le Λ).trans_lt hs1

theorem scales_le_one {n q T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (Λ : _root_.List ℝ) :
    scales n q T s Λ ≤ 1 :=
  (scales_le_self hT hs0 hs1 Λ).trans hs1

end BasicScaleAPI

/-! ## 2. Descending enumeration `Γ'_d(T) = {Θ_1 > ⋯ > Θ_L}`, `A_l`, and `ρ_l` -/

/-- Number `L := |Γ'_d(T)|` of top-length admissible multitypes (`d = topDim n q`). -/
noncomputable def topCountL (n q T : ℕ) : ℕ :=
  (gammaPrimeTopFinset n q T).card

/-- `Setting`-scoped top multitype count `L = |Γ'_d(T)|`. -/
noncomputable abbrev Setting.topCountL {n : ℕ} (S : Setting n) (T : ℕ) : ℕ :=
  W8.topCountL n S.q T

/-- Strictly descending enumeration `[Θ_1, Θ_2, …, Θ_L]` of `Γ'_d(T)` in lexicographic order. -/
noncomputable def thetaList (n q T : ℕ) : _root_.List (_root_.List ℝ) :=
  ((gammaPrimeTopFinset n q T).sort (· ≤ ·)).reverse

@[simp] theorem length_thetaList (n q T : ℕ) :
    (thetaList n q T).length = topCountL n q T := by
  simp [thetaList, topCountL]

/-- `0`-based accessor `Fin (topCountL n q T) → _root_.List ℝ` into `thetaList n q T`. -/
noncomputable def thetaFin (n q T : ℕ) (i : Fin (topCountL n q T)) : _root_.List ℝ :=
  (thetaList n q T)[i.val]'(by rw [length_thetaList]; exact i.isLt)

/-- `0`-based exponent `A_{i+1} := β^{m(Θ_{i+1}^+)}`. -/
noncomputable def expAFin (n q T : ℕ) (i : Fin (topCountL n q T)) : ℕ :=
  scaleBeta T n ^ scaleRank n q T (listPlus T (thetaFin n q T i))

/-- `0`-based scale `ρ_{i+1} := δ_s(Θ_{i+1}^+) = s^{A_{i+1}}`. -/
noncomputable def rhoFin (n q T : ℕ) (s : ℝ) (i : Fin (topCountL n q T)) : ℝ :=
  scales n q T s (listPlus T (thetaFin n q T i))

/-- `1`-based top-length list `Θ_l` for `1 ≤ l ≤ L = topCountL n q T`, returning `[]` for
out-of-range `l = 0` or `l > L`. -/
noncomputable def thetaAt (n q T l : ℕ) : _root_.List ℝ :=
  if h : 1 ≤ l ∧ l ≤ topCountL n q T then
    (thetaList n q T)[l - 1]'(by rw [length_thetaList]; omega)
  else []

/-- `1`-based exponent `A_l := β^{m(Θ_l^+)}` of Definition 34.4. -/
noncomputable def expA (n q T l : ℕ) : ℕ :=
  scaleBeta T n ^ scaleRank n q T (listPlus T (thetaAt n q T l))

/-- `1`-based level scale `ρ_l := δ_s(Θ_l^+) = s^{A_l}` of Definition 34.4 (`rfl` with both
`scales n q T s (listPlus T (thetaAt n q T l))` and `s ^ expA n q T l`). -/
noncomputable def rhoScale (n q T : ℕ) (s : ℝ) (l : ℕ) : ℝ :=
  scales n q T s (listPlus T (thetaAt n q T l))

/-- Largest top-length multitype `Θ_1 := thetaAt n q T 1`. -/
noncomputable def thetaFirst (n q T : ℕ) : _root_.List ℝ :=
  thetaAt n q T 1

/-- Smallest top-length multitype `Θ_L := thetaAt n q T L` (`L = topCountL n q T`). -/
noncomputable def thetaLast (n q T : ℕ) : _root_.List ℝ :=
  thetaAt n q T (topCountL n q T)

/-- Terminal exponent `A_L := expA n q T L` (`L = topCountL n q T`). -/
noncomputable def expALast (n q T : ℕ) : ℕ :=
  expA n q T (topCountL n q T)

/-- Terminal scale `ρ_L := rhoScale n q T s L = s^{A_L}` (`L = topCountL n q T`). -/
noncomputable def rhoLast (n q T : ℕ) (s : ℝ) : ℝ :=
  rhoScale n q T s (topCountL n q T)

/-! ## 3. Enumeration, strict order, and scale API -/

section EnumerationAPI

theorem topCountL_eq_ncard (n q T : ℕ) :
    topCountL n q T = (gammaPrimeTop n q T).ncard :=
  (ncard_gammaPrimeTop_eq_card n q T).symm

theorem one_le_topCountL {n q T : ℕ} (hT : 2 ≤ T) :
    1 ≤ topCountL n q T :=
  Finset.card_pos.mpr (gammaPrimeTopFinset_nonempty hT)

theorem topCountL_pos {n q T : ℕ} (hT : 2 ≤ T) :
    0 < topCountL n q T :=
  one_le_topCountL hT

theorem topCountL_le_card_gammaPrime (n q T : ℕ) :
    topCountL n q T ≤ (gammaPrimeFinset n q T).card := by
  unfold topCountL
  refine Finset.card_le_card fun Λ hΛ => ?_
  rw [mem_gammaPrimeTopFinset] at hΛ
  exact mem_gammaPrimeFinset.mpr hΛ.1

theorem nodup_thetaList (n q T : ℕ) :
    (thetaList n q T).Nodup := by
  unfold thetaList
  exact _root_.List.nodup_reverse.mpr (Finset.sort_nodup (gammaPrimeTopFinset n q T) (· ≤ ·))

@[simp] theorem mem_thetaList {n q T : ℕ} {Θ : _root_.List ℝ} :
    Θ ∈ thetaList n q T ↔ Θ ∈ gammaPrimeTop n q T := by
  simp [thetaList]

theorem pairwise_gt_thetaList (n q T : ℕ) :
    (thetaList n q T).Pairwise (fun a b => b < a) := by
  unfold thetaList
  rw [_root_.List.pairwise_reverse, _root_.List.pairwise_iff_getElem]
  have hle := _root_.List.pairwise_iff_getElem.mp
    (Finset.pairwise_sort (gammaPrimeTopFinset n q T) (· ≤ ·))
  have hnd := _root_.List.pairwise_iff_getElem.mp
    (Finset.sort_nodup (gammaPrimeTopFinset n q T) (· ≤ ·))
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

theorem getElem_thetaList_strictAnti {n q T i j : ℕ}
    (hij : i < j) (hj : j < (thetaList n q T).length) :
    (thetaList n q T)[j]'hj < (thetaList n q T)[i]'(Nat.lt_trans hij hj) :=
  (_root_.List.pairwise_iff_getElem.mp (pairwise_gt_thetaList n q T)) i j
    (Nat.lt_trans hij hj) hj hij

@[simp] theorem thetaAt_zero (n q T : ℕ) :
    thetaAt n q T 0 = [] := by
  simp [thetaAt]

theorem thetaAt_of_gt {n q T l : ℕ} (hl : topCountL n q T < l) :
    thetaAt n q T l = [] := by
  have hnot : ¬ (1 ≤ l ∧ l ≤ topCountL n q T) := by omega
  simp [thetaAt, hnot]

theorem thetaAt_succ_fin (n q T : ℕ) (i : Fin (topCountL n q T)) :
    thetaAt n q T (i.val + 1) = thetaFin n q T i := by
  have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ topCountL n q T := ⟨by omega, by omega⟩
  simp [thetaAt, hi, thetaFin]

theorem thetaFin_mem_gammaPrimeTop (n q T : ℕ) (i : Fin (topCountL n q T)) :
    thetaFin n q T i ∈ gammaPrimeTop n q T := by
  rw [← mem_thetaList]
  exact _root_.List.getElem_mem _

theorem thetaAt_mem_gammaPrimeTop {n q T l : ℕ}
    (hl1 : 1 ≤ l) (hlL : l ≤ topCountL n q T) :
    thetaAt n q T l ∈ gammaPrimeTop n q T := by
  have hl : 1 ≤ l ∧ l ≤ topCountL n q T := ⟨hl1, hlL⟩
  rw [ ← mem_thetaList]
  simp only [thetaAt, hl]
  exact _root_.List.getElem_mem _

theorem thetaAt_strictAntiOn {n q T l₁ l₂ : ℕ}
    (h1 : 1 ≤ l₁) (hlt : l₁ < l₂) (h2 : l₂ ≤ topCountL n q T) :
    thetaAt n q T l₂ < thetaAt n q T l₁ := by
  have hl₁ : 1 ≤ l₁ ∧ l₁ ≤ topCountL n q T := ⟨h1, by omega⟩
  have hl₂ : 1 ≤ l₂ ∧ l₂ ≤ topCountL n q T := ⟨by omega, h2⟩
  simp only [thetaAt, hl₁, hl₂]
  exact getElem_thetaList_strictAnti (by omega) (by rw [length_thetaList]; omega)

theorem thetaAt_injOn {n q T l₁ l₂ : ℕ}
    (h1 : 1 ≤ l₁) (h1L : l₁ ≤ topCountL n q T)
    (h2 : 1 ≤ l₂) (h2L : l₂ ≤ topCountL n q T)
    (heq : thetaAt n q T l₁ = thetaAt n q T l₂) :
    l₁ = l₂ := by
  rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · exact False.elim ((ne_of_gt (thetaAt_strictAntiOn h1 hlt h2L)) heq)
  · rfl
  · exact False.elim ((ne_of_lt (thetaAt_strictAntiOn h2 hgt h1L)) heq)

/-- Every `Θ ∈ Γ'_d(T)` appears as `Θ_l = thetaAt n q T l` for a unique `1 ≤ l ≤ L`. -/
theorem exists_thetaAt_eq_of_mem_gammaPrimeTop {n q T : ℕ} {Θ : _root_.List ℝ}
    (hΘ : Θ ∈ gammaPrimeTop n q T) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ topCountL n q T ∧ thetaAt n q T l = Θ := by
  rw [← mem_thetaList, _root_.List.mem_iff_getElem] at hΘ
  obtain ⟨k, hk, rfl⟩ := hΘ
  rw [length_thetaList] at hk
  refine ⟨k + 1, by omega, by omega, ?_⟩
  have hr : 1 ≤ k + 1 ∧ k + 1 ≤ topCountL n q T := ⟨by omega, by omega⟩
  simp [thetaAt, hr]

/-- `Θ_1` dominates every `Θ ∈ Γ'_d(T)` (`assembly` Step 1). -/
theorem le_thetaFirst_of_mem_gammaPrimeTop {n q T : ℕ} {Θ : _root_.List ℝ}
    (hΘ : Θ ∈ gammaPrimeTop n q T) :
    Θ ≤ thetaFirst n q T := by
  obtain ⟨l, hl1, hlL, rfl⟩ := exists_thetaAt_eq_of_mem_gammaPrimeTop hΘ
  rcases eq_or_lt_of_le hl1 with rfl | hlt
  · exact le_rfl
  · exact (thetaAt_strictAntiOn le_rfl hlt hlL).le

/-- `Θ_L` is less than or equal to every `Θ ∈ Γ'_d(T)` (`assembly` Step 5 at `l = L`). -/
theorem thetaLast_le_of_mem_gammaPrimeTop {n q T : ℕ} {Θ : _root_.List ℝ}
    (hΘ : Θ ∈ gammaPrimeTop n q T) :
    thetaLast n q T ≤ Θ := by
  obtain ⟨l, hl1, hlL, rfl⟩ := exists_thetaAt_eq_of_mem_gammaPrimeTop hΘ
  rcases eq_or_lt_of_le hlL with rfl | hlt
  · exact le_rfl
  · exact (thetaAt_strictAntiOn hl1 hlt le_rfl).le

theorem not_lt_thetaLast_of_mem_gammaPrimeTop {n q T : ℕ} {Θ : _root_.List ℝ}
    (hΘ : Θ ∈ gammaPrimeTop n q T) :
    ¬ Θ < thetaLast n q T :=
  not_lt_of_ge (thetaLast_le_of_mem_gammaPrimeTop hΘ)

/-- Discrete step property for `Γ'_d(T)`: if `1 ≤ l < L`, `Θ ∈ Γ'_d(T)`, and `Θ < Θ_l`, then
`Θ ≤ Θ_{l+1}` (`assembly` Step 5). -/
theorem le_thetaAt_succ_of_lt {n q T l : ℕ}
    (hl1 : 1 ≤ l) (hlL : l < topCountL n q T) {Θ : _root_.List ℝ}
    (hΘ : Θ ∈ gammaPrimeTop n q T) (hlt : Θ < thetaAt n q T l) :
    Θ ≤ thetaAt n q T (l + 1) := by
  obtain ⟨k, hk1, hkL, rfl⟩ := exists_thetaAt_eq_of_mem_gammaPrimeTop hΘ
  have hkl : l < k := by
    by_contra hnot
    have hle : k ≤ l := Nat.le_of_not_lt hnot
    rcases eq_or_lt_of_le hle with rfl | hklt
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (thetaAt_strictAntiOn hk1 hklt (Nat.le_of_lt hlL))
  have hsucc : l + 1 ≤ k := hkl
  rcases eq_or_lt_of_le hsucc with rfl | hkgt
  · exact le_rfl
  · exact (thetaAt_strictAntiOn (by omega) hkgt hkL).le

theorem rhoScale_eq_pow (n q T : ℕ) (s : ℝ) (l : ℕ) :
    rhoScale n q T s l = s ^ expA n q T l := rfl

theorem rhoLast_eq_pow (n q T : ℕ) (s : ℝ) :
    rhoLast n q T s = s ^ expALast n q T := rfl

theorem rhoFin_eq_pow (n q T : ℕ) (s : ℝ) (i : Fin (topCountL n q T)) :
    rhoFin n q T s i = s ^ expAFin n q T i := rfl

theorem one_le_expA {n q T : ℕ} (hT : 1 ≤ T) (l : ℕ) :
    1 ≤ expA n q T l :=
  one_le_scaleBeta_pow hT n _

theorem expA_pos {n q T : ℕ} (hT : 1 ≤ T) (l : ℕ) :
    0 < expA n q T l :=
  one_le_expA hT l

theorem one_le_expALast {n q T : ℕ} (hT : 1 ≤ T) :
    1 ≤ expALast n q T :=
  one_le_expA hT (topCountL n q T)

theorem expALast_pos {n q T : ℕ} (hT : 1 ≤ T) :
    0 < expALast n q T :=
  one_le_expALast hT

theorem rhoScale_pos {n q T : ℕ} {s : ℝ} (hs : 0 < s) (l : ℕ) :
    0 < rhoScale n q T s l :=
  scales_pos hs _

theorem rhoScale_nonneg {n q T : ℕ} {s : ℝ} (hs : 0 ≤ s) (l : ℕ) :
    0 ≤ rhoScale n q T s l :=
  scales_nonneg hs _

theorem rhoScale_le_self {n q T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (l : ℕ) :
    rhoScale n q T s l ≤ s :=
  scales_le_self hT hs0 hs1 _

theorem rhoScale_lt_one {n q T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (l : ℕ) :
    rhoScale n q T s l < 1 :=
  scales_lt_one hT hs0 hs1 _

theorem rhoLast_pos {n q T : ℕ} {s : ℝ} (hs : 0 < s) :
    0 < rhoLast n q T s :=
  rhoScale_pos hs _

theorem rhoLast_le_self {n q T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    rhoLast n q T s ≤ s :=
  rhoScale_le_self hT hs0 hs1 _

theorem rhoLast_lt_one {n q T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    rhoLast n q T s < 1 :=
  rhoScale_lt_one hT hs0 hs1 _

end EnumerationAPI

end Catlin.C87.W8
