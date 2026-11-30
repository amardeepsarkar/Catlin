import Mathlib
import Catlin.C84.W1a.Conventions
import Catlin.C84.W1a.List
import Catlin.Cited.Leibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private def subList {n m : ℕ} (E : Fin m → CVField n) (S : Finset (Fin m)) :
    _root_.List (CVField n) :=
  ((_root_.List.finRange m).filter (fun i => decide (i ∈ S))).map E

private theorem smoothOn_ofHol {n : ℕ} {U : Set (Cn n)} {M : VField n}
    (hM : ContDiffOn ℝ ∞ M U) : (CVField.ofHol M).SmoothOn U :=
  ⟨hM, contDiffOn_const⟩

private theorem smoothOn_ofBar {n : ℕ} {U : Set (Cn n)} {M : VField n}
    (hM : ContDiffOn ℝ ∞ M U) : (CVField.ofBar M).SmoothOn U :=
  ⟨contDiffOn_const, hM⟩

private theorem bracket_smoothOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    (X.bracket Y).SmoothOn U := by
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  constructor
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hX.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.hol U).mp hY.1 k)).sub
      (hY.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 k))
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hXc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.bar U).mp hY.2 k)).sub
      (hYc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.bar U).mp hX.2 k))

private theorem evalListD_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U) :
    ContDiffOn ℝ ∞ (evalListD g Ls) U := by
  induction Ls with
  | nil => exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · have hL : L.SmoothOn U := hLs L (by simp)
        have hM : M.SmoothOn U := hLs M (by simp)
        have hbr : (L.bracket M).SmoothOn U := bracket_smoothOn hU hL hM
        have hhol := (VField.contDiffOn_iff_coeff (L.bracket M).hol U).mp hbr.1
        change ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n, dz k g z * (L.bracket M).hol z k) U
        exact ContDiffOn.sum fun k _ => (hg.dz hU k).mul (hhol k)
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [evalListD_cons_of_two_le g L hlen]
        exact (hLs L (by simp)).apply_contDiffOn hU
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

private theorem applyList_congr_on {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (Ls : _root_.List (CVField n)) {f g : Cn n → ℂ} (hfg : ∀ w ∈ U, f w = g w)
    {z : Cn n} (hz : z ∈ U) :
    CVField.applyList Ls f z = CVField.applyList Ls g z := by
  have hev : ∀ Ls' : _root_.List (CVField n),
      CVField.applyList Ls' f =ᶠ[nhds z] CVField.applyList Ls' g := by
    intro Ls'
    induction Ls' with
    | nil =>
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hfg w hw
    | cons L rest ih =>
      filter_upwards [ih.eventuallyEq_nhds] with w hw
      rw [CVField.applyList_cons, CVField.applyList_cons]
      exact CVField.apply_congr_of_eventuallyEq L hw
  exact (hev Ls).eq_of_nhds

private theorem applyList_append {n : ℕ} (Ls₁ Ls₂ : _root_.List (CVField n)) (g : Cn n → ℂ) :
    CVField.applyList (Ls₁ ++ Ls₂) g = CVField.applyList Ls₁ (CVField.applyList Ls₂ g) := by
  induction Ls₁ with
  | nil => rfl
  | cons L rest ih =>
    simp only [_root_.List.cons_append, CVField.applyList_cons, ih]

private theorem evalListD_append_of_two_le {n : ℕ} (g : Cn n → ℂ)
    (Ls₁ Ls₂ : _root_.List (CVField n)) (h₂ : 2 ≤ Ls₂.length) :
    evalListD g (Ls₁ ++ Ls₂) = CVField.applyList Ls₁ (evalListD g Ls₂) := by
  induction Ls₁ with
  | nil => rfl
  | cons L rest ih =>
    have hlen : 2 ≤ (rest ++ Ls₂).length := by simp; omega
    rw [_root_.List.cons_append, evalListD_cons_of_two_le g L hlen, ih, CVField.applyList_cons]

private theorem d_cplx_eq_zero_of_hol_or_bar {n : ℕ} {V : Set (Cn n)} {ρ : Cn n → ℝ}
    {Z : CVField n} {N : VField n}
    (hNρ : ∀ z ∈ V, N.apply (cplx ρ) z = 0)
    (hZ : Z = CVField.ofHol N ∨ Z = CVField.ofBar N) {z : Cn n} (hz : z ∈ V) :
    CVField.d (cplx ρ) Z z = 0 := by
  rcases hZ with rfl | rfl
  · rw [CVField.d_ofHol]; exact hNρ z hz
  · simp [CVField.d, dAt_def]

private theorem d_bracket_antisymm {n : ℕ} (f : Cn n → ℂ) (X Y : CVField n) (z : Cn n) :
    CVField.d f (X.bracket Y) z = -CVField.d f (Y.bracket X) z := by
  simp only [CVField.d, dAt_def, CVField.bracket, VField.ofCoeff_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem d_bracket_scale_left {n : ℕ} {g : Cn n → ℂ}
    {X X' Y : CVField n} {φ : Cn n → ℂ} {z : Cn n}
    (hφ : DifferentiableAt ℝ φ z)
    (hXcoeff : ∀ k w, X'.coeff k w = φ w * X.coeff k w)
    (hXapply : ∀ h w, X'.apply h w = φ w * X.apply h w)
    (hXk : ∀ k, DifferentiableAt ℝ (X.coeff k) z)
    (hXd : CVField.d g X z = 0) :
    CVField.d g (X'.bracket Y) z = φ z * CVField.d g (X.bracket Y) z := by
  simp only [CVField.d, dAt_def]
  have hterm : ∀ k : Fin n,
      (X'.bracket Y).hol z k =
        φ z * (X.bracket Y).hol z k - Y.apply φ z * X.hol z k := by
    intro k
    change (X'.bracket Y).coeff k z = φ z * (X.bracket Y).coeff k z - Y.apply φ z * X.coeff k z
    rw [CVField.bracket_coeff, CVField.bracket_coeff, hXapply]
    have hXck : X'.coeff k = φ * X.coeff k := funext (hXcoeff k)
    rw [hXck, Catlin.Cited.leibniz_cvfield_mul hφ (hXk k) Y]
    ring
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin n, dz k g z * (φ z * (X.bracket Y).hol z k)) =
      φ z * ∑ k : Fin n, dz k g z * (X.bracket Y).hol z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : (∑ k : Fin n, dz k g z * (Y.apply φ z * X.hol z k)) =
      Y.apply φ z * ∑ k : Fin n, dz k g z * X.hol z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hXd' : (∑ k : Fin n, dz k g z * X.hol z k) = 0 := hXd
  rw [h1, h2, hXd', mul_zero, sub_zero]

private def tailSet {m : ℕ} (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter (fun j => Fin.succ j ∈ S)

private theorem tailSet_map_succ {m : ℕ} (S₀ : Finset (Fin m)) :
    tailSet (S₀.map (Fin.succEmb m)) = S₀ := by
  ext j
  simp [tailSet]

private theorem tailSet_insert_zero_map_succ {m : ℕ} (S₀ : Finset (Fin m)) :
    tailSet (insert 0 (S₀.map (Fin.succEmb m))) = S₀ := by
  ext j
  simp [tailSet, Fin.succ_ne_zero]

private theorem subList_succ_of_not_mem {n m : ℕ} (E : Fin (m + 1) → CVField n)
    {S : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∉ S) :
    subList E S = subList (E ∘ Fin.succ) (tailSet S) := by
  unfold subList tailSet
  have hp : ((fun i : Fin (m + 1) => decide (i ∈ S)) ∘ Fin.succ) =
      (fun j : Fin m => decide (j ∈ Finset.univ.filter (fun j => Fin.succ j ∈ S))) := by
    funext j; simp
  rw [_root_.List.finRange_succ]
  simp only [_root_.List.filter_cons, decide_eq_true_eq, h0, ↓reduceIte,
    _root_.List.filter_map, _root_.List.map_map]
  rw [hp]

private theorem subList_succ_of_mem {n m : ℕ} (E : Fin (m + 1) → CVField n)
    {S : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∈ S) :
    subList E S = E 0 :: subList (E ∘ Fin.succ) (tailSet S) := by
  unfold subList tailSet
  have hp : ((fun i : Fin (m + 1) => decide (i ∈ S)) ∘ Fin.succ) =
      (fun j : Fin m => decide (j ∈ Finset.univ.filter (fun j => Fin.succ j ∈ S))) := by
    funext j; simp
  rw [_root_.List.finRange_succ]
  simp only [_root_.List.filter_cons, decide_eq_true_eq, h0, ↓reduceIte,
    _root_.List.map_cons, _root_.List.filter_map, _root_.List.map_map]
  rw [hp]

private theorem sum_finset_fin_succ {m : ℕ} {α : Type*} [AddCommMonoid α]
    (F : Finset (Fin (m + 1)) → α) :
    (∑ S : Finset (Fin (m + 1)), F S) =
      (∑ S₀ : Finset (Fin m), F (S₀.map (Fin.succEmb m))) +
      (∑ S₀ : Finset (Fin m), F (insert 0 (S₀.map (Fin.succEmb m)))) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ S)]
  congr 1
  · refine (Finset.sum_bij (fun S₀ _ => S₀.map (Fin.succEmb m)) ?_ ?_ ?_
      (fun _ _ => rfl)).symm
    · intro S₀ _
      simp
    · intro S₁ _ S₂ _ h
      exact Finset.map_injective (Fin.succEmb m) h
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨tailSet S, Finset.mem_univ _, ?_⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [hS]
      · intro j
        simp [tailSet]
  · refine (Finset.sum_bij (fun S₀ _ => insert 0 (S₀.map (Fin.succEmb m))) ?_ ?_ ?_
      (fun _ _ => rfl)).symm
    · intro S₀ _
      simp
    · intro S₁ _ S₂ _ h
      have h' : tailSet (insert 0 (S₁.map (Fin.succEmb m))) =
          tailSet (insert 0 (S₂.map (Fin.succEmb m))) := congrArg tailSet h
      simpa [tailSet_insert_zero_map_succ] using h'
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
      refine ⟨tailSet S, Finset.mem_univ _, ?_⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [hS]
      · intro j
        simp [tailSet]

private theorem finRange_split_one {a : ℕ} (ha : 1 ≤ a) :
    _root_.List.finRange a =
      (_root_.List.finRange (a - 1)).map (fun j : Fin (a - 1) => (⟨j.val, by omega⟩ : Fin a)) ++
        [⟨a - 1, by omega⟩] := by
  apply _root_.List.ext_getElem
  · simp; omega
  · intro i hi _
    simp only [_root_.List.length_finRange] at hi
    rw [_root_.List.getElem_finRange]
    rcases lt_or_ge i (a - 1) with hlt | hge
    · rw [_root_.List.getElem_append_left (by simp; omega), _root_.List.getElem_map,
        _root_.List.getElem_finRange]
      rfl
    · rw [_root_.List.getElem_append_right (by simp; omega)]
      have hi_eq : i = a - 1 := by omega
      subst hi_eq
      simp

private theorem finRange_split_two {a : ℕ} (ha : 2 ≤ a) :
    _root_.List.finRange a =
      (_root_.List.finRange (a - 2)).map (fun j : Fin (a - 2) => (⟨j.val, by omega⟩ : Fin a)) ++
        [⟨a - 2, by omega⟩, ⟨a - 1, by omega⟩] := by
  apply _root_.List.ext_getElem
  · simp; omega
  · intro i hi _
    simp only [_root_.List.length_finRange] at hi
    rw [_root_.List.getElem_finRange]
    rcases lt_or_ge i (a - 2) with hlt | hge
    · rw [_root_.List.getElem_append_left (by simp; omega), _root_.List.getElem_map,
        _root_.List.getElem_finRange]
      rfl
    · rw [_root_.List.getElem_append_right (by simp; omega)]
      rcases (by omega : i = a - 2 ∨ i = a - 1) with rfl | rfl
      · simp
      · have h1 : a - 1 - (a - 2) = 1 := by omega
        simp [h1]

private theorem subList_liftOne {n a m : ℕ} (E : Fin a → CVField n)
    (emb : Fin m ↪ Fin a) (last : Fin a)
    (hsplit : _root_.List.finRange a = (_root_.List.finRange m).map emb ++ [last])
    (hlast : ∀ j : Fin m, emb j ≠ last) (S₀ : Finset (Fin m)) :
    subList E (insert last (S₀.map emb)) = subList (E ∘ emb) S₀ ++ [E last] := by
  unfold subList
  have hp : ((fun i : Fin a => decide (i ∈ insert last (S₀.map emb))) ∘ emb) =
      (fun j : Fin m => decide (j ∈ S₀)) := by
    funext j; simp [hlast j]
  rw [hsplit, _root_.List.filter_append, _root_.List.filter_map, _root_.List.map_append,
    _root_.List.map_map]
  have htail : _root_.List.filter (fun i => decide (i ∈ insert last (S₀.map emb))) [last] =
      [last] := by
    simp
  rw [htail, _root_.List.map_singleton, hp]

private theorem subList_liftTwo {n a m : ℕ} (E : Fin a → CVField n)
    (emb : Fin m ↪ Fin a) (i₁ i₂ : Fin a)
    (hsplit : _root_.List.finRange a = (_root_.List.finRange m).map emb ++ [i₁, i₂])
    (hi₁ : ∀ j : Fin m, emb j ≠ i₁) (hi₂ : ∀ j : Fin m, emb j ≠ i₂)
    (S₀ : Finset (Fin m)) :
    subList E (insert i₁ (insert i₂ (S₀.map emb))) =
      subList (E ∘ emb) S₀ ++ [E i₁, E i₂] := by
  unfold subList
  have hp : ((fun i : Fin a => decide (i ∈ insert i₁ (insert i₂ (S₀.map emb)))) ∘ emb) =
      (fun j : Fin m => decide (j ∈ S₀)) := by
    funext j; simp [hi₁ j, hi₂ j]
  rw [hsplit, _root_.List.filter_append, _root_.List.filter_map, _root_.List.map_append,
    _root_.List.map_map]
  have htail :
      _root_.List.filter (fun i => decide (i ∈ insert i₁ (insert i₂ (S₀.map emb)))) [i₁, i₂] =
        [i₁, i₂] := by
    simp
  rw [htail, _root_.List.map_cons, _root_.List.map_singleton, hp]

private def embPrefix (m a : ℕ) (hm : m ≤ a) : Fin m ↪ Fin a :=
  ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

private def unliftPrefix {m a : ℕ} (emb : Fin m ↪ Fin a) (S : Finset (Fin a)) : Finset (Fin m) :=
  Finset.univ.filter (fun j => emb j ∈ S)

private theorem unliftPrefix_map {m a : ℕ} (emb : Fin m ↪ Fin a) (S₀ : Finset (Fin m)) :
    unliftPrefix emb (S₀.map emb) = S₀ := by
  ext j
  simp [unliftPrefix]

private theorem unliftPrefix_insert {m a : ℕ} (emb : Fin m ↪ Fin a) {x : Fin a}
    (hx : ∀ j : Fin m, emb j ≠ x) (S : Finset (Fin a)) :
    unliftPrefix emb (insert x S) = unliftPrefix emb S := by
  ext j
  simp [unliftPrefix, hx j]

/-- [c84:aux:W4-leibniz] Leibniz expansion of `{P_1, …, P_a, Q_1, …, Q_b} ∂ρ` (`P_i ∈ {fM, \overline{fM}}`,
`Mρ ≡ 0`) on an open set `V` as a `C^∞(V)`-linear combination of `{E_S, Q_1, …, Q_b} ∂ρ` over
subsets `S ⊆ {1, …, a}` with `|S| ≥ 1` and `|S| + b ≥ 2`. -/
theorem leibnizReduction {n a b : ℕ} (ha : 1 ≤ a) (hab : 2 ≤ a + b)
    {V : Set (Cn n)} (hV : IsOpen V)
    {ρ : Cn n → ℝ} (hρ : ContDiffOn ℝ ∞ ρ V)
    {M : VField n} (hM : ContDiffOn ℝ ∞ M V)
    (hMρ : ∀ z ∈ V, M.apply (cplx ρ) z = 0)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f V)
    (Q : Fin b → CVField n)
    (hQ : ∀ j : Fin b,
      ∃ N : VField n,
        ContDiffOn ℝ ∞ N V ∧
        (∀ z ∈ V, N.apply (cplx ρ) z = 0) ∧
        (Q j = CVField.ofHol N ∨ Q j = CVField.ofBar N))
    (pBar : Fin a → Bool) :
    let L : VField n := fun z => f z • M z
    let P : Fin a → CVField n := fun i =>
      if pBar i then CVField.ofBar L else CVField.ofHol L
    let E : Fin a → CVField n := fun i =>
      if pBar i then CVField.ofBar M else CVField.ofHol M
    ∃ (ℱ : Finset (Finset (Fin a))) (c : Finset (Fin a) → Cn n → ℂ),
      (∀ S ∈ ℱ, 1 ≤ S.card ∧ 2 ≤ S.card + b ∧ ContDiffOn ℝ ∞ (c S) V) ∧
      ∀ z ∈ V,
        evalListD (cplx ρ) (_root_.List.ofFn P ++ _root_.List.ofFn Q) z =
          ∑ S ∈ ℱ,
            c S z *
              evalListD (cplx ρ)
                (((_root_.List.finRange a).filter (fun i => decide (i ∈ S))).map E ++
                  _root_.List.ofFn Q)
                z := by
  intro L P E
  let φ : Fin a → Cn n → ℂ := fun i z => if pBar i then conj (f z) else f z
  have hφ_smooth : ∀ i : Fin a, ContDiffOn ℝ ∞ (φ i) V := by
    intro i
    cases hp : pBar i
    · simp only [φ, hp]
      exact hf
    · simp only [φ, hp]
      exact Complex.conjCLE.contDiff.comp_contDiffOn hf
  have hE_smooth : ∀ i : Fin a, (E i).SmoothOn V := by
    intro i
    cases hp : pBar i
    · simp only [E, hp]; exact smoothOn_ofHol hM
    · simp only [E, hp]; exact smoothOn_ofBar hM
  have hQ_smooth : ∀ j : Fin b, (Q j).SmoothOn V := by
    intro j
    rcases hQ j with ⟨N, hN, _, hNj⟩
    rcases hNj with hNj | hNj <;> rw [hNj]
    · exact smoothOn_ofHol hN
    · exact smoothOn_ofBar hN
  have hE_d : ∀ i : Fin a, ∀ z ∈ V, CVField.d (cplx ρ) (E i) z = 0 := by
    intro i z hz
    apply d_cplx_eq_zero_of_hol_or_bar hMρ _ hz
    by_cases hp : pBar i
    · right; simp [E, hp]
    · left; simp [E, hp]
  have hP_coeff : ∀ i : Fin a, ∀ k : Fin n, ∀ w : Cn n,
      (P i).coeff k w = φ i w * (E i).coeff k w := by
    intro i k w
    by_cases hp : pBar i <;> simp [P, E, φ, L, hp, CVField.coeff, VField.coeff]
  have hP_apply : ∀ i : Fin a, ∀ g : Cn n → ℂ, ∀ w : Cn n,
      (P i).apply g w = φ i w * (E i).apply g w := by
    intro i g w
    have hsmul : ∀ k : Fin n, (f w • M w) k = f w * M w k := fun _ => rfl
    cases hp : pBar i
    · simp only [P, E, φ, L, hp, Bool.false_eq_true, ↓reduceIte, CVField.apply_ofHol,
        VField.apply_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsmul k]
      ring
    · simp only [P, E, φ, L, hp, ↓reduceIte, CVField.apply_ofBar, VField.applyBar_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsmul k, map_mul]
      ring
  -- Step 1: Tensoriality of ∂ρ([ϕ X, ψ Y]) and vanishing of ∂ρ on E_i and Q_j.
  have step1 :
      (∀ i : Fin a, ∀ j : Fin b, ∀ z ∈ V,
        CVField.d (cplx ρ) ((P i).bracket (Q j)) z =
          φ i z * CVField.d (cplx ρ) ((E i).bracket (Q j)) z) ∧
      (∀ i₁ i₂ : Fin a, ∀ z ∈ V,
        CVField.d (cplx ρ) ((P i₁).bracket (P i₂)) z =
          (φ i₁ z * φ i₂ z) * CVField.d (cplx ρ) ((E i₁).bracket (E i₂)) z) := by
    have hleft : ∀ (i : Fin a) (Y : CVField n) (z : Cn n), z ∈ V →
        CVField.d (cplx ρ) ((P i).bracket Y) z =
          φ i z * CVField.d (cplx ρ) ((E i).bracket Y) z := by
      intro i Y z hz
      have hφi : DifferentiableAt ℝ (φ i) z :=
        ((hφ_smooth i).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
      have hEik : ∀ k : Fin n, DifferentiableAt ℝ ((E i).coeff k) z := fun k =>
        (((VField.contDiffOn_iff_coeff (E i).hol V).mp (hE_smooth i).1 k).contDiffAt
          (hV.mem_nhds hz)).differentiableAt (by simp)
      exact d_bracket_scale_left hφi (hP_coeff i) (hP_apply i) hEik (hE_d i z hz)
    refine ⟨fun i j z hz => hleft i (Q j) z hz, fun i₁ i₂ z hz => ?_⟩
    rw [hleft i₁ (P i₂) z hz, d_bracket_antisymm (cplx ρ) (E i₁) (P i₂) z,
      hleft i₂ (E i₁) z hz, d_bracket_antisymm (cplx ρ) (E i₂) (E i₁) z]
    ring
  -- Step 2: Leibniz expansion of words P_1 ⋯ P_m (h * g) and P_1 ⋯ P_a g.
  have step2 :
      (∀ (m : ℕ) (emb : Fin m → Fin a) {h g : Cn n → ℂ},
        ContDiffOn ℝ ∞ h V → ContDiffOn ℝ ∞ g V →
        ∃ c' : Finset (Fin m) → Cn n → ℂ,
          (∀ S₀, ContDiffOn ℝ ∞ (c' S₀) V) ∧
          ∀ z ∈ V,
            CVField.applyList ((_root_.List.finRange m).map (P ∘ emb)) (h * g) z =
              ∑ S₀ : Finset (Fin m),
                c' S₀ z * CVField.applyList (subList (E ∘ emb) S₀) g z) ∧
      (∀ {g : Cn n → ℂ}, ContDiffOn ℝ ∞ g V →
        ∃ (ℱ : Finset (Finset (Fin a))) (c'' : Finset (Fin a) → Cn n → ℂ),
          (∀ S ∈ ℱ, 1 ≤ S.card ∧ ContDiffOn ℝ ∞ (c'' S) V) ∧
          ∀ z ∈ V,
            CVField.applyList (_root_.List.ofFn P) g z =
              ∑ S ∈ ℱ, c'' S z * CVField.applyList (subList E S) g z) := by
    have step2_1 :
        ∀ (m : ℕ) (emb : Fin m → Fin a) {h g : Cn n → ℂ},
          ContDiffOn ℝ ∞ h V → ContDiffOn ℝ ∞ g V →
          ∃ c' : Finset (Fin m) → Cn n → ℂ,
            (∀ S₀, ContDiffOn ℝ ∞ (c' S₀) V) ∧
            ∀ z ∈ V,
              CVField.applyList ((_root_.List.finRange m).map (P ∘ emb)) (h * g) z =
                ∑ S₀ : Finset (Fin m),
                  c' S₀ z * CVField.applyList (subList (E ∘ emb) S₀) g z := by
      intro m
      induction m with
      | zero =>
        intro emb h g hh _
        refine ⟨fun _ => h, fun _ => hh, fun z _ => ?_⟩
        simp [subList]
      | succ m ih =>
        intro emb h g hh hg
        obtain ⟨c₀', hc₀'_smooth, hc₀'_eq⟩ := ih (emb ∘ Fin.succ) hh hg
        let c' : Finset (Fin (m + 1)) → Cn n → ℂ := fun S z =>
          if 0 ∈ S then φ (emb 0) z * c₀' (tailSet S) z
          else φ (emb 0) z * (E (emb 0)).apply (c₀' (tailSet S)) z
        refine ⟨c', ?_, ?_⟩
        · intro S
          by_cases h0 : (0 : Fin (m + 1)) ∈ S
          · simp only [c', h0, ↓reduceIte]
            exact (hφ_smooth (emb 0)).mul (hc₀'_smooth (tailSet S))
          · simp only [c', h0, ↓reduceIte]
            exact (hφ_smooth (emb 0)).mul
              ((hE_smooth (emb 0)).apply_contDiffOn hV (hc₀'_smooth (tailSet S)))
        · intro z hz
          rw [_root_.List.finRange_succ, _root_.List.map_cons, _root_.List.map_map,
            CVField.applyList_cons]
          change (P (emb 0)).apply
              (CVField.applyList ((_root_.List.finRange m).map (P ∘ emb ∘ Fin.succ)) (h * g)) z = _
          have hev :
              CVField.applyList ((_root_.List.finRange m).map (P ∘ emb ∘ Fin.succ)) (h * g)
                =ᶠ[nhds z]
              fun w => ∑ S₀ : Finset (Fin m),
                c₀' S₀ w * CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g w := by
            filter_upwards [hV.mem_nhds hz] with w hw
            exact hc₀'_eq w hw
          rw [CVField.apply_congr_of_eventuallyEq (P (emb 0)) hev, hP_apply (emb 0)]
          have hG_smooth : ∀ S₀ : Finset (Fin m),
              ContDiffOn ℝ ∞ (CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g) V := by
            intro S₀
            apply CVField.applyList_contDiffOn hV _ hg
            intro Z hZ
            unfold subList at hZ
            rcases _root_.List.mem_map.mp hZ with ⟨j, _, rfl⟩
            exact hE_smooth (emb (Fin.succ j))
          have hdiff_c : ∀ S₀ : Finset (Fin m), DifferentiableAt ℝ (c₀' S₀) z := fun S₀ =>
            ((hc₀'_smooth S₀).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
          have hdiff_G : ∀ S₀ : Finset (Fin m),
              DifferentiableAt ℝ (CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g) z :=
            fun S₀ => ((hG_smooth S₀).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
          rw [CVField.apply_sum (E (emb 0)) Finset.univ
            (F := fun S₀ w => c₀' S₀ w * CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g w)
            (fun S₀ _ => (hdiff_c S₀).mul (hdiff_G S₀)), Finset.mul_sum]
          have hmul_sum :
              (∑ S₀ : Finset (Fin m),
                φ (emb 0) z *
                  (E (emb 0)).apply
                    (fun w => c₀' S₀ w * CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g w) z) =
              (∑ S₀ : Finset (Fin m),
                (φ (emb 0) z * (E (emb 0)).apply (c₀' S₀) z) *
                  CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g z) +
              (∑ S₀ : Finset (Fin m),
                (φ (emb 0) z * c₀' S₀ z) *
                  (E (emb 0)).apply (CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g) z) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S₀ _ => ?_
            have hleib :
                (E (emb 0)).apply
                    (fun w => c₀' S₀ w * CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g w) z =
                  (E (emb 0)).apply (c₀' S₀) z *
                      CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g z +
                    c₀' S₀ z *
                      (E (emb 0)).apply (CVField.applyList (subList (E ∘ emb ∘ Fin.succ) S₀) g) z :=
              Catlin.Cited.leibniz_cvfield_mul (hdiff_c S₀) (hdiff_G S₀) (E (emb 0))
            rw [hleib]
            ring
          rw [hmul_sum]
          symm
          rw [sum_finset_fin_succ]
          congr 1
          · refine Finset.sum_congr rfl fun S₀ _ => ?_
            have h0 : (0 : Fin (m + 1)) ∉ S₀.map (Fin.succEmb m) := by simp
            simp only [c', h0, ↓reduceIte, tailSet_map_succ, subList_succ_of_not_mem (E ∘ emb) h0]
            rfl
          · refine Finset.sum_congr rfl fun S₀ _ => ?_
            have h0 : (0 : Fin (m + 1)) ∈ insert 0 (S₀.map (Fin.succEmb m)) :=
              Finset.mem_insert_self _ _
            simp only [c', h0, ↓reduceIte, tailSet_insert_zero_map_succ,
              subList_succ_of_mem (E ∘ emb) h0, CVField.applyList_cons]
            rfl
    refine ⟨step2_1, fun {g} hg => ?_⟩
    let m := a - 1
    let emb := embPrefix m a (by omega)
    let last : Fin a := ⟨m, by omega⟩
    have hsplit : _root_.List.finRange a = (_root_.List.finRange m).map emb ++ [last] :=
      finRange_split_one ha
    have hlast_ne : ∀ j : Fin m, emb j ≠ last := fun j h => by
      have hv : j.val = m := congrArg Fin.val h
      omega
    have hg1 : ContDiffOn ℝ ∞ ((E last).apply g) V := (hE_smooth last).apply_contDiffOn hV hg
    obtain ⟨c', hc'_smooth, hc'_eq⟩ := step2_1 m emb (hφ_smooth last) hg1
    let lift : Finset (Fin m) → Finset (Fin a) := fun S₀ => insert last (S₀.map emb)
    have hunlift_lift : ∀ S₀, unliftPrefix emb (lift S₀) = S₀ := fun S₀ => by
      simp [lift, unliftPrefix_insert emb hlast_ne, unliftPrefix_map]
    refine ⟨Finset.univ.image lift, fun S => c' (unliftPrefix emb S), ?_, ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨S₀, _, rfl⟩
      exact ⟨Finset.card_pos.mpr ⟨last, Finset.mem_insert_self _ _⟩, hc'_smooth _⟩
    · intro z hz
      have hP_split :
          _root_.List.ofFn P = (_root_.List.finRange m).map (P ∘ emb) ++ [P last] := by
        rw [_root_.List.ofFn_eq_map, hsplit, _root_.List.map_append, _root_.List.map_map,
          _root_.List.map_singleton]
      have hPlast_eq : (P last).apply g = φ last * (E last).apply g := by
        funext w
        exact hP_apply last g w
      rw [hP_split, applyList_append, CVField.applyList_cons, CVField.applyList_nil, hPlast_eq,
        hc'_eq z hz]
      rw [Finset.sum_image (fun S₁ _ S₂ _ h => Function.LeftInverse.injective hunlift_lift h)]
      refine Finset.sum_congr rfl fun S₀ _ => ?_
      dsimp only
      rw [hunlift_lift S₀, subList_liftOne E emb last hsplit hlast_ne S₀, applyList_append,
        CVField.applyList_cons, CVField.applyList_nil]
  -- Step 3: Case b ≥ 2.
  have step3 : 2 ≤ b →
      ∃ (ℱ : Finset (Finset (Fin a))) (c : Finset (Fin a) → Cn n → ℂ),
        (∀ S ∈ ℱ, 1 ≤ S.card ∧ 2 ≤ S.card + b ∧ ContDiffOn ℝ ∞ (c S) V) ∧
        ∀ z ∈ V,
          evalListD (cplx ρ) (_root_.List.ofFn P ++ _root_.List.ofFn Q) z =
            ∑ S ∈ ℱ, c S z * evalListD (cplx ρ) (subList E S ++ _root_.List.ofFn Q) z := by
    intro hb
    let G : Cn n → ℂ := evalListD (cplx ρ) (_root_.List.ofFn Q)
    have hG_smooth : ContDiffOn ℝ ∞ G V := by
      refine evalListD_contDiffOn hV hρ.cplx fun Z hZ => ?_
      rw [_root_.List.mem_ofFn] at hZ
      rcases hZ with ⟨j, rfl⟩
      exact hQ_smooth j
    obtain ⟨ℱ, c'', hc'', hEq⟩ := step2.2 hG_smooth
    refine ⟨ℱ, c'', fun S hS => ⟨(hc'' S hS).1, by omega, (hc'' S hS).2⟩, fun z hz => ?_⟩
    have hQlen : 2 ≤ (_root_.List.ofFn Q).length := by simp [hb]
    rw [evalListD_append_of_two_le (cplx ρ) (_root_.List.ofFn P) (_root_.List.ofFn Q) hQlen,
      hEq z hz]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [evalListD_append_of_two_le (cplx ρ) (subList E S) (_root_.List.ofFn Q) hQlen]
  -- Step 4: Case b = 1.
  have step4 : b = 1 →
      ∃ (ℱ : Finset (Finset (Fin a))) (c : Finset (Fin a) → Cn n → ℂ),
        (∀ S ∈ ℱ, 1 ≤ S.card ∧ 2 ≤ S.card + b ∧ ContDiffOn ℝ ∞ (c S) V) ∧
        ∀ z ∈ V,
          evalListD (cplx ρ) (_root_.List.ofFn P ++ _root_.List.ofFn Q) z =
            ∑ S ∈ ℱ, c S z * evalListD (cplx ρ) (subList E S ++ _root_.List.ofFn Q) z := by
    intro hb
    let q0 : Fin b := ⟨0, by omega⟩
    have hQ_list : _root_.List.ofFn Q = [Q q0] := by
      apply _root_.List.ext_getElem
      · simp [hb]
      · intro i hi _
        simp only [_root_.List.length_ofFn] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp [q0]
    let m := a - 1
    let emb := embPrefix m a (by omega)
    let last : Fin a := ⟨m, by omega⟩
    have hsplit : _root_.List.finRange a = (_root_.List.finRange m).map emb ++ [last] :=
      finRange_split_one ha
    have hlast_ne : ∀ j : Fin m, emb j ≠ last := fun j h => by
      have hv : j.val = m := congrArg Fin.val h
      omega
    let H : Cn n → ℂ := CVField.d (cplx ρ) ((E last).bracket (Q q0))
    have hH_smooth : ContDiffOn ℝ ∞ H V := by
      change ContDiffOn ℝ ∞ (evalListD (cplx ρ) [E last, Q q0]) V
      refine evalListD_contDiffOn hV hρ.cplx fun Z hZ => ?_
      simp only [_root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hZ
      rcases hZ with rfl | rfl
      · exact hE_smooth last
      · exact hQ_smooth q0
    obtain ⟨c', hc'_smooth, hc'_eq⟩ := step2.1 m emb (hφ_smooth last) hH_smooth
    let lift : Finset (Fin m) → Finset (Fin a) := fun S₀ => insert last (S₀.map emb)
    have hunlift_lift : ∀ S₀, unliftPrefix emb (lift S₀) = S₀ := fun S₀ => by
      simp [lift, unliftPrefix_insert emb hlast_ne, unliftPrefix_map]
    refine ⟨Finset.univ.image lift, fun S => c' (unliftPrefix emb S), ?_, ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨S₀, _, rfl⟩
      have hcard : 1 ≤ (lift S₀).card :=
        Finset.card_pos.mpr ⟨last, Finset.mem_insert_self _ _⟩
      exact ⟨hcard, by omega, hc'_smooth _⟩
    · intro z hz
      have hP_split :
          _root_.List.ofFn P = (_root_.List.finRange m).map (P ∘ emb) ++ [P last] := by
        rw [_root_.List.ofFn_eq_map, hsplit, _root_.List.map_append, _root_.List.map_map,
          _root_.List.map_singleton]
      rw [hP_split, hQ_list]
      simp only [_root_.List.append_assoc, _root_.List.cons_append, _root_.List.nil_append]
      rw [evalListD_append_of_two_le (cplx ρ) _ [P last, Q q0] (by simp), evalListD_pair]
      have hcongr := applyList_congr_on hV ((_root_.List.finRange m).map (P ∘ emb))
        (fun w hw => step1.1 last q0 w hw) hz
      rw [hcongr, show (fun w => φ last w * CVField.d (cplx ρ) ((E last).bracket (Q q0)) w) =
          φ last * H from rfl, hc'_eq z hz]
      rw [Finset.sum_image (fun S₁ _ S₂ _ h => Function.LeftInverse.injective hunlift_lift h)]
      refine Finset.sum_congr rfl fun S₀ _ => ?_
      rw [hunlift_lift S₀, subList_liftOne E emb last hsplit hlast_ne S₀]
      simp only [_root_.List.append_assoc, _root_.List.cons_append, _root_.List.nil_append]
      rw [evalListD_append_of_two_le (cplx ρ) _ [E last, Q q0] (by simp), evalListD_pair]
  -- Step 5: Case b = 0 (with a ≥ 2).
  have step5 : b = 0 →
      ∃ (ℱ : Finset (Finset (Fin a))) (c : Finset (Fin a) → Cn n → ℂ),
        (∀ S ∈ ℱ, 1 ≤ S.card ∧ 2 ≤ S.card + b ∧ ContDiffOn ℝ ∞ (c S) V) ∧
        ∀ z ∈ V,
          evalListD (cplx ρ) (_root_.List.ofFn P ++ _root_.List.ofFn Q) z =
            ∑ S ∈ ℱ, c S z * evalListD (cplx ρ) (subList E S ++ _root_.List.ofFn Q) z := by
    intro hb
    have ha2 : 2 ≤ a := by omega
    have hQ_list : _root_.List.ofFn Q = [] := by
      apply _root_.List.ext_getElem <;> simp [hb]
    let m := a - 2
    let emb := embPrefix m a (by omega)
    let i₁ : Fin a := ⟨m, by omega⟩
    let i₂ : Fin a := ⟨m + 1, by omega⟩
    have hi₂_eq : (⟨a - 1, by omega⟩ : Fin a) = i₂ :=
      Fin.ext (by dsimp [i₂, m]; omega)
    have hsplit : _root_.List.finRange a = (_root_.List.finRange m).map emb ++ [i₁, i₂] := by
      rw [finRange_split_two ha2, hi₂_eq]
      rfl
    have h12 : i₁ ≠ i₂ := fun h => by
      have hv : m = m + 1 := congrArg Fin.val h
      omega
    have hi₁ : ∀ j : Fin m, emb j ≠ i₁ := fun j h => by
      have hv : j.val = m := congrArg Fin.val h
      omega
    have hi₂ : ∀ j : Fin m, emb j ≠ i₂ := fun j h => by
      have hv : j.val = m + 1 := congrArg Fin.val h
      omega
    let H : Cn n → ℂ := CVField.d (cplx ρ) ((E i₁).bracket (E i₂))
    have hH_smooth : ContDiffOn ℝ ∞ H V := by
      change ContDiffOn ℝ ∞ (evalListD (cplx ρ) [E i₁, E i₂]) V
      refine evalListD_contDiffOn hV hρ.cplx fun Z hZ => ?_
      simp only [_root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hZ
      rcases hZ with rfl | rfl
      · exact hE_smooth i₁
      · exact hE_smooth i₂
    obtain ⟨c', hc'_smooth, hc'_eq⟩ :=
      step2.1 m emb ((hφ_smooth i₁).mul (hφ_smooth i₂)) hH_smooth
    let lift : Finset (Fin m) → Finset (Fin a) := fun S₀ => insert i₁ (insert i₂ (S₀.map emb))
    have hunlift_lift : ∀ S₀, unliftPrefix emb (lift S₀) = S₀ := fun S₀ => by
      simp [lift, unliftPrefix_insert emb hi₁, unliftPrefix_insert emb hi₂, unliftPrefix_map]
    refine ⟨Finset.univ.image lift, fun S => c' (unliftPrefix emb S), ?_, ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨S₀, _, rfl⟩
      have hsub : ({i₁, i₂} : Finset (Fin a)) ⊆ lift S₀ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [lift]
      have hcard2 : 2 ≤ (lift S₀).card := by
        simpa [Finset.card_pair h12] using Finset.card_le_card hsub
      exact ⟨by omega, by omega, hc'_smooth _⟩
    · intro z hz
      have hP_split :
          _root_.List.ofFn P = (_root_.List.finRange m).map (P ∘ emb) ++ [P i₁, P i₂] := by
        rw [_root_.List.ofFn_eq_map, hsplit, _root_.List.map_append, _root_.List.map_map,
          _root_.List.map_cons, _root_.List.map_singleton]
      rw [hQ_list, _root_.List.append_nil, hP_split,
        evalListD_append_of_two_le (cplx ρ) _ [P i₁, P i₂] (by simp), evalListD_pair]
      have hcongr := applyList_congr_on hV ((_root_.List.finRange m).map (P ∘ emb))
        (fun w hw => step1.2 i₁ i₂ w hw) hz
      rw [hcongr, show (fun w => (φ i₁ w * φ i₂ w) * CVField.d (cplx ρ) ((E i₁).bracket (E i₂)) w) =
          (fun w => φ i₁ w * φ i₂ w) * H from rfl, hc'_eq z hz]
      rw [Finset.sum_image (fun S₁ _ S₂ _ h => Function.LeftInverse.injective hunlift_lift h)]
      refine Finset.sum_congr rfl fun S₀ _ => ?_
      dsimp only
      rw [hunlift_lift S₀, subList_liftTwo E emb i₁ i₂ hsplit hi₁ hi₂ S₀,
        _root_.List.append_nil,
        evalListD_append_of_two_le (cplx ρ) _ [E i₁, E i₂] (by simp), evalListD_pair]
  rcases b with _ | _ | b'
  · exact step5 rfl
  · exact step4 rfl
  · exact step3 (by omega)

end Catlin.C84.W4
