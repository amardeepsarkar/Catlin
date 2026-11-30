import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4b.CanonicalFields
import Catlin.C84.W4b.ListWeight
import Catlin.C84.W4b.PolyLine
import Catlin.C84.W4b.RestrictSubspace
import Catlin.C84.W4c.CanonicalOnA

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem hclassFn_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (0 : Cn n → ℂ) ∈ HclassFn μ t :=
  ⟨0, zero_mem_Hclass μ t, by funext z; simp [Poly.toFn, Poly.zeval]⟩

private theorem hclassFn_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (hg : g ∈ HclassFn μ t) : f + g ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨p + q, Hclass.add hp hq, ?_⟩
  funext z
  simp [Poly.toFn]

private theorem hclassFn_smul {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} (c : ℂ) {f : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) : (fun z => c * f z) ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨c • p, Hclass.smul c hp, ?_⟩
  funext z
  simp [Poly.toFn, Poly.zeval]

private theorem hclassFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) {μ : Fin n → ℝ} {t : ℝ}
    {F : ι → Cn n → ℂ} (hF : ∀ i ∈ s, F i ∈ HclassFn μ t) :
    (fun z => ∑ i ∈ s, F i z) ∈ HclassFn μ t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hclassFn_zero μ t
  | insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, F i z) = F a + fun z => ∑ i ∈ s, F i z := by
      funext z
      exact Finset.sum_insert ha
    rw [heq]
    exact hclassFn_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private theorem ofHol_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ w) : CVField.ofHol L ∈ HclassVF μ w := by
  intro k
  refine ⟨hL k, ?_⟩
  refine ⟨0, zero_mem_Hclass μ (μ k - w), ?_⟩
  funext z
  simp [CVField.coeffBar, Poly.toFn, Poly.zeval]

private theorem ofBar_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ w) : CVField.ofBar L ∈ HclassVF μ w := by
  simpa using HclassVF.conjugate (ofHol_mem_HclassVF hL)

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (k : Fin n) :
    (∑ i ∈ s, v i) k = ∑ i ∈ s, v i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (v a + ∑ i ∈ s, v i) k = v a k + ∑ i ∈ s, v i k
    rw [PiLp.add_apply, ih]

private theorem vfield_apply_zero {n : ℕ} (f : Cn n → ℂ) (w : Cn n) :
    (0 : VField n).apply f w = 0 := by
  simp [VField.apply_def]

private theorem vfield_apply_add {n : ℕ} (X Y : VField n) (f : Cn n → ℂ) (w : Cn n) :
    VField.apply (fun z => X z + Y z) f w = X.apply f w + Y.apply f w := by
  simp only [VField.apply_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

private theorem vfield_apply_smul {n : ℕ} (c : ℂ) (X : VField n) (f : Cn n → ℂ) (w : Cn n) :
    VField.apply (fun z => c • X z) f w = c * X.apply f w := by
  simp only [VField.apply_def, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem leviAt_zero_left {n : ℕ} (f : Cn n → ℂ) (w η : Cn n) :
    leviAt f w 0 η = 0 := by
  simp [leviAt_def]

private theorem leviAt_add_left {n : ℕ} (f : Cn n → ℂ) (w ξ₁ ξ₂ η : Cn n) :
    leviAt f w (ξ₁ + ξ₂) η = leviAt f w ξ₁ η + leviAt f w ξ₂ η := by
  simp only [leviAt_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem leviAt_smul_left {n : ℕ} (f : Cn n → ℂ) (w : Cn n) (c : ℂ) (ξ η : Cn n) :
    leviAt f w (c • ξ) η = c * leviAt f w ξ η := by
  simp only [leviAt_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem satisfiesTOn_zero {n : ℕ} (D : BoundaryData n) (p μ : ℕ) (hn : 0 < n)
    (S : Set (Cn n)) : D.SatisfiesTOn p μ hn S 0 := by
  refine ⟨fun w _ => vfield_apply_zero _ w, fun j _ _ w _ => ?_, fun k _ _ w _ => ?_⟩
  · rw [CVField.ddbar_ofHol_ofBar]
    exact leviAt_zero_left _ w _
  · exact vfield_apply_zero _ w

private theorem satisfiesTOn_add {n : ℕ} {D : BoundaryData n} {p μ : ℕ} {hn : 0 < n}
    {S : Set (Cn n)} {X Y : VField n}
    (hX : D.SatisfiesTOn p μ hn S X) (hY : D.SatisfiesTOn p μ hn S Y) :
    D.SatisfiesTOn p μ hn S (fun z => X z + Y z) := by
  refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
  · rw [vfield_apply_add, hX.1 w hw, hY.1 w hw, add_zero]
  · rw [CVField.ddbar_ofHol_ofBar]
    have hXj := hX.2.1 j hj1 hjp w hw
    have hYj := hY.2.1 j hj1 hjp w hw
    rw [CVField.ddbar_ofHol_ofBar] at hXj hYj
    change leviAt (cplx (D.r ⟨0, hn⟩)) w (X w + Y w) (D.L j w) = 0
    rw [leviAt_add_left, hXj, hYj, add_zero]
  · rw [vfield_apply_add, hX.2.2 k hk1 hkμ w hw, hY.2.2 k hk1 hkμ w hw, add_zero]

private theorem satisfiesTOn_smul {n : ℕ} {D : BoundaryData n} {p μ : ℕ} {hn : 0 < n}
    {S : Set (Cn n)} (c : ℂ) {X : VField n}
    (hX : D.SatisfiesTOn p μ hn S X) :
    D.SatisfiesTOn p μ hn S (fun z => c • X z) := by
  refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
  · rw [vfield_apply_smul, hX.1 w hw, mul_zero]
  · rw [CVField.ddbar_ofHol_ofBar]
    have hXj := hX.2.1 j hj1 hjp w hw
    rw [CVField.ddbar_ofHol_ofBar] at hXj
    change leviAt (cplx (D.r ⟨0, hn⟩)) w (c • X w) (D.L j w) = 0
    rw [leviAt_smul_left, hXj, mul_zero]
  · rw [vfield_apply_smul, hX.2.2 k hk1 hkμ w hw, mul_zero]

private theorem satisfiesTOn_sum {n : ℕ} {ι : Type*} (s : Finset ι) {D : BoundaryData n}
    {p μ : ℕ} {hn : 0 < n} {S : Set (Cn n)} {X : ι → VField n}
    (hX : ∀ i ∈ s, D.SatisfiesTOn p μ hn S (X i)) :
    D.SatisfiesTOn p μ hn S (fun z => ∑ i ∈ s, X i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact satisfiesTOn_zero D p μ hn S
  | insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, X i z) = fun z => X a z + ∑ i ∈ s, X i z := by
      funext z
      exact Finset.sum_insert ha
    rw [heq]
    exact satisfiesTOn_add (hX a (Finset.mem_insert_self a s))
      (ih fun b hb => hX b (Finset.mem_insert_of_mem hb))

private theorem sum_get_word {n : ℕ} (u : Word n) (f : Fin n → ℝ) :
    ∑ i : Fin u.length, f (u.get i).1 = ∑ k : Fin n, (u.countIdx k : ℝ) * f k := by
  induction u with
  | nil => simp [Word.countIdx]
  | cons x xs ih =>
    change (∑ i : Fin (xs.length + 1), f ((x :: xs).get i).1) = _
    rw [Fin.sum_univ_succ]
    have ih' : (∑ i : Fin xs.length, f ((x :: xs).get i.succ).1) =
        ∑ k : Fin n, (Word.countIdx xs k : ℝ) * f k := by
      simpa using ih
    rw [show ((x :: xs).get 0).1 = x.1 from rfl, ih']
    have hcount : ∀ k : Fin n,
        ((Word.countIdx (x :: xs) k : ℕ) : ℝ) =
          (if x.1 = k then (1 : ℝ) else 0) + (Word.countIdx xs k : ℝ) := by
      intro k
      have hc : Word.countIdx (x :: xs) k = (if x.1 = k then 1 else 0) + Word.countIdx xs k := by
        by_cases hxk : x.1 = k <;> simp [Word.countIdx, hxk, add_comm]
      rw [hc]
      push_cast
      split_ifs <;> simp
    simp only [hcount, add_mul, Finset.sum_add_distrib]
    have hfst : (∑ k : Fin n, (if x.1 = k then (1 : ℝ) else 0) * f k) = f x.1 := by
      simp
    rw [hfst]

private theorem countIdx_eq_zero_of_forall {n : ℕ} {u : Word n} {k : Fin n}
    (h : ∀ x ∈ u, x.1 ≠ k) : u.countIdx k = 0 := by
  unfold Word.countIdx
  rw [_root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
  intro x hx
  simp [h x hx]

private theorem evalListD_append_of_two_le {n : ℕ} (f : Cn n → ℂ)
    (P Ls : _root_.List (CVField n)) (hLs : 2 ≤ Ls.length) :
    evalListD f (P ++ Ls) = CVField.applyList P (evalListD f Ls) := by
  induction P with
  | nil => rfl
  | cons X P ih =>
    have hlen : 2 ≤ (P ++ Ls).length := by simp; omega
    rw [_root_.List.cons_append, evalListD_cons_of_two_le f X hlen, ih, CVField.applyList_cons]

private theorem list_ofFn_ite_decide {α : Type*} (s t : ℕ) (a_hol a_bar : α) :
    _root_.List.ofFn (fun r : Fin (s + t) => if decide (s ≤ r.val) then a_bar else a_hol) =
      _root_.List.replicate s a_hol ++ _root_.List.replicate t a_bar := by
  apply _root_.List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [_root_.List.getElem_ofFn, _root_.List.getElem_append,
      _root_.List.length_replicate, _root_.List.getElem_replicate]
    by_cases his : i < s
    · have hnot : ¬ s ≤ i := not_le.mpr his
      simp [his, hnot]
    · have hle : s ≤ i := le_of_not_gt his
      simp [his, hle]

private theorem applyList_replicate_dhol {q : ℕ} (b : Cn q) (s t : ℕ) (f : Cn q → ℂ) :
    CVField.applyList
      (_root_.List.replicate s (CVField.ofHol (fun _ => b)) ++
       _root_.List.replicate t (CVField.ofBar (fun _ => b))) f =
      ((dzDir b)^[s] ((dzbarDir b)^[t] f)) := by
  let Dholb : VField q := fun _ => b
  have hbar : ∀ (k : ℕ) (h : Cn q → ℂ),
      CVField.applyList (_root_.List.replicate k (CVField.ofBar Dholb)) h =
        (dzbarDir b)^[k] h := by
    intro k h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [_root_.List.replicate_succ, CVField.applyList_cons, ih, Function.iterate_succ_apply']
      funext ζ
      rw [CVField.apply_ofBar, VField.applyBar_eq_dzbarDir]
  have hhol : ∀ (k : ℕ) (h : Cn q → ℂ),
      CVField.applyList (_root_.List.replicate k (CVField.ofHol Dholb)) h =
        (dzDir b)^[k] h := by
    intro k h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [_root_.List.replicate_succ, CVField.applyList_cons, ih, Function.iterate_succ_apply']
      funext ζ
      rw [CVField.apply_ofHol, VField.apply_eq_dzDir]
  change CVField.applyList
    (_root_.List.replicate s (CVField.ofHol Dholb) ++
     _root_.List.replicate t (CVField.ofBar Dholb)) f = _
  unfold CVField.applyList
  rw [_root_.List.foldr_append]
  change CVField.applyList (_root_.List.replicate s (CVField.ofHol Dholb))
    (CVField.applyList (_root_.List.replicate t (CVField.ofBar Dholb)) f) = _
  rw [hbar, hhol]

private theorem eval_aeval_poly {σ τ : Type*} (f : σ → Poly τ) (y : τ ⊕ τ → ℂ)
    (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval y (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun s => MvPolynomial.eval y (f s)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p s hp => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

private noncomputable def polyRestrictTail (n η : ℕ) (p : Poly (Fin n)) : Poly (Fin (n - η)) :=
  MvPolynomial.aeval
    (Sum.elim
      (fun k : Fin n => if hk : η ≤ k.val then Poly.z ⟨k.val - η, by have := k.isLt; omega⟩ else 0)
      (fun k : Fin n => if hk : η ≤ k.val then Poly.zbar ⟨k.val - η, by have := k.isLt; omega⟩ else 0)) p

private theorem toFn_polyRestrictTail (n η : ℕ) (p : Poly (Fin n)) (ζ : Cn (n - η)) :
    Poly.toFn (polyRestrictTail n η p) ζ =
      Poly.toFn p (Cn.mk fun k : Fin n =>
        if hk : η ≤ k.val then ζ ⟨k.val - η, by have := k.isLt; omega⟩ else 0) := by
  let ιζ : Cn n := Cn.mk fun k : Fin n =>
    if hk : η ≤ k.val then ζ ⟨k.val - η, by have := k.isLt; omega⟩ else 0
  unfold polyRestrictTail Poly.toFn Poly.zeval
  rw [eval_aeval_poly]
  refine congrArg (fun φ => MvPolynomial.eval φ p) (funext fun s => ?_)
  rcases s with k | k
  · by_cases hk : η ≤ k.val
    · simp [hk, Poly.z]
    · simp [hk]
  · by_cases hk : η ≤ k.val
    · simp [hk, Poly.zbar]
    · simp [hk]

private noncomputable def polyAlongLine {q : ℕ} (b : Cn q) (G : Poly (Fin q)) : Poly (Fin 1) :=
  MvPolynomial.aeval
    (Sum.elim
      (fun j : Fin q => MvPolynomial.C (b j) * Poly.z (0 : Fin 1))
      (fun j : Fin q => MvPolynomial.C (conj (b j)) * Poly.zbar (0 : Fin 1))) G

private theorem toFn_polyAlongLine {q : ℕ} (b : Cn q) (G : Poly (Fin q)) (τ : ℂ) :
    Poly.toFn (polyAlongLine b G) (τ • (Cn.e (0 : Fin 1) : Cn 1)) = Poly.toFn G (τ • b) := by
  let u : Cn 1 := τ • (Cn.e (0 : Fin 1) : Cn 1)
  have hu0 : u 0 = τ := by
    change (τ • (Cn.e (0 : Fin 1) : Cn 1)) 0 = τ
    rw [PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
    simp
  unfold polyAlongLine Poly.toFn Poly.zeval
  rw [eval_aeval_poly]
  refine congrArg (fun φ => MvPolynomial.eval φ G) (funext fun s => ?_)
  rcases s with j | j
  · change MvPolynomial.eval (Sum.elim (fun i => u i) (fun i => conj (u i)))
      (MvPolynomial.C (b j) * Poly.z 0) = (τ • b) j
    simp [Poly.z, hu0, PiLp.smul_apply, smul_eq_mul, mul_comm]
  · change MvPolynomial.eval (Sum.elim (fun i => u i) (fun i => conj (u i)))
      (MvPolynomial.C (conj (b j)) * Poly.zbar 0) = conj ((τ • b) j)
    simp [Poly.zbar, hu0, PiLp.smul_apply, smul_eq_mul, mul_comm]

private theorem wirt_fin1 (a b : Fin 1 → ℕ) (f : Cn 1 → ℂ) :
    wirt a b f = (dzDir (Cn.e (0 : Fin 1)))^[a 0] ((dzbarDir (Cn.e (0 : Fin 1)))^[b 0] f) := by
  simp [wirt, wirtDir, _root_.List.finRange_succ]

private theorem get_realize {n : ℕ} (X : Fin n → VField n) (w : Word n)
    (i : Fin (Word.realize X w).length) :
    (Word.realize X w).get i =
      let xb := w.get ⟨i.val, by simpa [Word.length_realize] using i.isLt⟩
      if xb.2 then CVField.ofBar (X xb.1) else CVField.ofHol (X xb.1) := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    exact Fin.cases rfl (fun j => ih j) i

/-- [c84:aux:W4-83] Under `(6.2)_η` and the standing hypotheses of Theorem 6.1 at level `η`, for every ordered `[p + 2, η]`-word `w` of length `ℓ ≥ 2` with `∑_{k = p+2}^η l_k(w) / λ_k < 1`, `(ℒ(w; L_{p+2}, …, L_η) ∂r_1)(z) = 0` for every `z ∈ A = A_{η+1}` (Catlin 1984, (8.3)). -/
theorem eq83 {n p η : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p η}
    (h : Thm61Hyp p η Λ B) (h62 : Level62 p η)
    (w : Word n)
    (hw_range : w.IsRangeWord (p + 1) (η - 1))
    (hw_ord : w.IsOrdered)
    (hw_wt :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η),
        (w.countIdx k : ℝ) / Λ.toRealTuple k) < 1) :
    ∀ z ∈ tailSubspace n η,
      evalListD (cplx B.r1) (Word.realize B.L w) z = 0 := by
  let g : Cn n → ℂ := evalListD (cplx B.r1) (Word.realize B.L w)
  let σ_sum : ℝ :=
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η),
      (w.countIdx k : ℝ) / Λ.toRealTuple k
  -- Step 1: g is a polynomial in ℋ(1 - ∑ l_k(w)/λ_k; Λ) with positive weight, so g(0) = 0.
  have step1 :
      (∃ P : Poly (Fin n), P ∈ Hclass Λ.recip (1 - σ_sum) ∧ g = Poly.toFn P) ∧
      g 0 = 0 := by
    have hfin : Λ.IsFinite := h.isStandard.isFinite
    have hhom := (isHomogRelativeTo_univ_iff Λ B).mp h.isHomog.2
    have hrecip0 : Λ.recip ⟨0, B.hn⟩ = 1 := by
      rw [Weight.recip_apply, h.isStandard.hasBaseWeights.1 B.hn, wtRecip_one]
    have hr1 : cplx B.r1 ∈ HclassFn Λ.recip 1 := by
      change cplx (B.r ⟨0, B.hn⟩) ∈ HclassFn Λ.recip 1
      rw [← hrecip0]
      exact hhom.1
    let Ls : _root_.List (CVField n) := Word.realize B.L w
    have hlen : 2 ≤ Ls.length := by
      simpa [Ls, Word.length_realize] using hw_range.1
    let σ : Fin Ls.length → ℝ := fun i =>
      Λ.recip (w.get ⟨i.val, by simpa [Ls, Word.length_realize] using i.isLt⟩).1
    have hLs : ∀ i : Fin Ls.length, Ls.get i ∈ HclassVF Λ.recip (σ i) ∧ (Ls.get i).IsPure := by
      intro i
      let idx : Fin w.length := ⟨i.val, by simpa [Ls, Word.length_realize] using i.isLt⟩
      let xb : Fin n × Bool := w.get idx
      have hxb_mem : xb ∈ w := _root_.List.get_mem w idx
      have hxb_range := hw_range.2 xb hxb_mem
      have hη : 1 ≤ η := by have := B.hpv; omega
      have hL_hom : B.L xb.1 ∈ HclassVF10 Λ.recip (Λ.recip xb.1) :=
        hhom.2.2 xb.1 (by omega) (by omega)
      have hget : Ls.get i =
          (if xb.2 then CVField.ofBar (B.L xb.1) else CVField.ofHol (B.L xb.1)) :=
        get_realize B.L w i
      refine ⟨?_, Word.isPure_of_mem_realize B.L (_root_.List.get_mem Ls i)⟩
      rw [hget]
      cases xb.2
      · exact ofHol_mem_HclassVF hL_hom
      · exact ofBar_mem_HclassVF hL_hom
    have hsum_eq : (∑ i : Fin Ls.length, σ i) = σ_sum := by
      have hreindex : (∑ i : Fin Ls.length, σ i) = ∑ i : Fin w.length, Λ.recip (w.get i).1 := by
        refine Fintype.sum_equiv (finCongr (Word.length_realize B.L w)) _ _ fun i => rfl
      rw [hreindex, sum_get_word w Λ.recip]
      dsimp only [σ_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · simp [Weight.toRealTuple, div_inv_eq_mul]
      · have hzero : w.countIdx k = 0 := by
          refine countIdx_eq_zero_of_forall fun x hx hxk => hk ?_
          have hxr := hw_range.2 x hx
          have hη : 1 ≤ η := by have := B.hpv; omega
          subst hxk
          omega
        simp [hzero]
    have hLW := listWeight Λ hfin hr1 Ls hlen σ hLs
    rw [hsum_eq] at hLW
    rcases hLW.1 with ⟨P, hP_mem, hP_fn⟩
    exact ⟨⟨P, hP_mem, hP_fn⟩, (hLW.2.2.1 hw_wt).1⟩
  -- Step 2: For b ∈ ℂ^{n-η} \ {0}, L(b) := ∑_{j > η} b_j L^c_j ∈ ℋ^{vf}(1/λ_{η+1}; Λ) ∩ 𝒯_{η+1}(ℬ_η)
  -- with L(b)(0) ≠ 0, tail entries equal to b, and head entries vanishing on A.
  let L : Cn (n - η) → VField n := fun b z =>
    ∑ j : Fin (n - η),
      b j • canonicalField B.toBoundaryData p η B.hvn
        ⟨j.val + η, by have := j.isLt; have := h.hv; omega⟩ z
  have step2 : ∀ b : Cn (n - η), b ≠ 0 →
      L b ∈ HclassVF10 Λ.recip (Λ.recip ⟨η, h.hv⟩) ∧
      B.toBoundaryData.SatisfiesTOn p η B.hn Set.univ (L b) ∧
      L b 0 ≠ 0 ∧
      (∀ z : Cn n, ∀ (j : Fin n) (hj : η ≤ j.val),
        L b z j = b ⟨j.val - η, by have := j.isLt; omega⟩) ∧
      (∀ z ∈ tailSubspace n η, ∀ i : Fin n, i.val < η → L b z i = 0) := by
    intro b hb
    have hcanon := canonicalFields h.hv Λ h.isStandard h.inGammaNV B h.isHomog h.isNormalized
    have hcanonA := canonicalOnA h h62
    have hhomVF : L b ∈ HclassVF10 Λ.recip (Λ.recip ⟨η, h.hv⟩) := by
      intro k
      have hcoeff_eq : (L b).coeff k = fun z =>
          ∑ j : Fin (n - η), b j *
            (canonicalField B.toBoundaryData p η B.hvn
              ⟨j.val + η, by have := j.isLt; have := h.hv; omega⟩).coeff k z := by
        funext z
        change L b z k = _
        dsimp only [L]
        rw [cn_sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PiLp.smul_apply, smul_eq_mul]
        rfl
      rw [hcoeff_eq]
      refine hclassFn_sum Finset.univ fun j _ => ?_
      have hj_ge : η ≤ (⟨j.val + η, by have := j.isLt; have := h.hv; omega⟩ : Fin n).val := by
        simp
      have hLc_hom := (hcanon.2.1 ⟨j.val + η, by have := j.isLt; have := h.hv; omega⟩ hj_ge).2.2.2.1
      exact hclassFn_smul (b j) (hLc_hom k)
    have hsat : B.toBoundaryData.SatisfiesTOn p η B.hn Set.univ (L b) := by
      refine satisfiesTOn_sum Finset.univ fun j _ => ?_
      have hj_ge : η ≤ (⟨j.val + η, by have := j.isLt; have := h.hv; omega⟩ : Fin n).val := by
        simp
      exact satisfiesTOn_smul (b j)
        (hcanon.2.1 ⟨j.val + η, by have := j.isLt; have := h.hv; omega⟩ hj_ge).2.1
    have htail : ∀ z : Cn n, ∀ (j : Fin n) (hj : η ≤ j.val),
        L b z j = b ⟨j.val - η, by have := j.isLt; omega⟩ := by
      intro z j hj
      dsimp only [L]
      rw [cn_sum_apply]
      let j₀ : Fin (n - η) := ⟨j.val - η, by have := j.isLt; omega⟩
      have hsum : (∑ i : Fin (n - η),
          (b i • canonicalField B.toBoundaryData p η B.hvn
            ⟨i.val + η, by have := i.isLt; have := h.hv; omega⟩ z) j) =
          ∑ i : Fin (n - η), if i = j₀ then b i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PiLp.smul_apply, smul_eq_mul]
        have hi_ge : η ≤ (⟨i.val + η, by have := i.isLt; have := h.hv; omega⟩ : Fin n).val := by
          simp
        have hLc_eq := (hcanon.2.1 ⟨i.val + η, by have := i.isLt; have := h.hv; omega⟩ hi_ge).1
          j hj z
        rw [hLc_eq]
        have heq_iff : j = ⟨i.val + η, by have := i.isLt; have := h.hv; omega⟩ ↔ i = j₀ := by
          simp only [Fin.ext_iff, j₀]
          omega
        by_cases hij : i = j₀
        · have hij' : j = ⟨i.val + η, by have := i.isLt; have := h.hv; omega⟩ := heq_iff.mpr hij
          simp [hij, hij']
        · have hij' : j ≠ ⟨i.val + η, by have := i.isLt; have := h.hv; omega⟩ :=
            fun h' => hij (heq_iff.mp h')
          simp [hij, hij']
      rw [hsum]
      simp [j₀]
    have hnz : L b 0 ≠ 0 := by
      have hex : ∃ i : Fin (n - η), b i ≠ 0 := by
        by_contra h0
        apply hb
        apply Cn.ext
        intro i
        by_contra hbi
        exact h0 ⟨i, hbi⟩
      rcases hex with ⟨i, hbi⟩
      intro hL0
      let j : Fin n := ⟨i.val + η, by have := i.isLt; have := h.hv; omega⟩
      have hj : η ≤ j.val := by simp [j]
      have hcoord := htail 0 j hj
      rw [hL0] at hcoord
      have hij : (⟨j.val - η, by have := j.isLt; omega⟩ : Fin (n - η)) = i := by
        apply Fin.ext
        simp [j]
      rw [hij] at hcoord
      exact hbi hcoord.symm
    have hhead : ∀ z ∈ tailSubspace n η, ∀ i : Fin n, i.val < η → L b z i = 0 := by
      intro z hz i hi
      dsimp only [L]
      rw [cn_sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul]
      have hj_ge : η ≤ (⟨j.val + η, by have := j.isLt; have := h.hv; omega⟩ : Fin n).val := by
        simp
      have h0 := (hcanonA ⟨j.val + η, by have := j.isLt; have := h.hv; omega⟩ hj_ge z hz).1 i hi
      rw [h0, mul_zero]
    exact ⟨hhomVF, hsat, hnz, htail, hhead⟩
  -- Step 3: For s + t ≥ 1, w_{s,t} is ordered and (η + 1)-admissible.
  let w_st : ℕ → ℕ → Word n := fun s t =>
    _root_.List.replicate s (⟨η, h.hv⟩, false) ++
    _root_.List.replicate t (⟨η, h.hv⟩, true) ++ w
  have step3 : ∀ s t : ℕ, 1 ≤ s + t →
      (w_st s t).IsOrdered ∧
      (w_st s t).IsAdmissible p ⟨η, h.hv⟩ Λ.toRealTuple := by
    intro s t hst
    have hη : 1 ≤ η := by have := B.hpv; omega
    have hord : (w_st s t).IsOrdered := by
      unfold Word.IsOrdered
      dsimp only [w_st]
      rw [_root_.List.map_append, _root_.List.map_append, _root_.List.map_replicate,
        _root_.List.map_replicate]
      rw [_root_.List.pairwise_append]
      refine ⟨?_, hw_ord, ?_⟩
      · rw [_root_.List.pairwise_append]
        refine ⟨_root_.List.pairwise_replicate.mpr (Or.inr le_rfl),
          _root_.List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
        intro a ha b hb
        rw [(_root_.List.mem_replicate.mp ha).2, (_root_.List.mem_replicate.mp hb).2]
      · intro a ha b hb
        have ha_eq : a = ⟨η, h.hv⟩ := by
          rcases _root_.List.mem_append.mp ha with ha1 | ha2
          · exact (_root_.List.mem_replicate.mp ha1).2
          · exact (_root_.List.mem_replicate.mp ha2).2
        rcases _root_.List.mem_map.mp hb with ⟨xb, hxb, rfl⟩
        have hxb_r := hw_range.2 xb hxb
        rw [ha_eq]
        change xb.1 ≤ (⟨η, h.hv⟩ : Fin n)
        exact Fin.le_def.mpr (le_trans hxb_r.2 (Nat.sub_le η 1))
    have hadm : (w_st s t).IsAdmissible p ⟨η, h.hv⟩ Λ.toRealTuple := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · have := hw_range.1
        simp [w_st]
        omega
      · intro x hx
        rcases _root_.List.mem_append.mp hx with hx12 | hxw
        · rcases _root_.List.mem_append.mp hx12 with hx1 | hx2
          · rw [(_root_.List.mem_replicate.mp hx1).2]
            exact ⟨B.hpv, le_rfl⟩
          · rw [(_root_.List.mem_replicate.mp hx2).2]
            exact ⟨B.hpv, le_rfl⟩
        · have hxr := hw_range.2 x hxw
          exact ⟨hxr.1, le_trans hxr.2 (Nat.sub_le η 1)⟩
      · have hcnt : (w_st s t).countIdx ⟨η, h.hv⟩ = s + t := by
          unfold Word.countIdx
          dsimp only [w_st]
          rw [_root_.List.filter_append, _root_.List.filter_append,
            _root_.List.length_append, _root_.List.length_append]
          have hf1 : (_root_.List.replicate s ((⟨η, h.hv⟩ : Fin n), false)).filter
              (fun x => x.1 = (⟨η, h.hv⟩ : Fin n)) =
              _root_.List.replicate s ((⟨η, h.hv⟩ : Fin n), false) := by
            rw [_root_.List.filter_eq_self]
            intro x hx
            have hxeq := (_root_.List.mem_replicate.mp hx).2
            subst hxeq
            simp
          have hf2 : (_root_.List.replicate t ((⟨η, h.hv⟩ : Fin n), true)).filter
              (fun x => x.1 = (⟨η, h.hv⟩ : Fin n)) =
              _root_.List.replicate t ((⟨η, h.hv⟩ : Fin n), true) := by
            rw [_root_.List.filter_eq_self]
            intro x hx
            have hxeq := (_root_.List.mem_replicate.mp hx).2
            subst hxeq
            simp
          have hfw : (w.filter (fun x => x.1 = ⟨η, h.hv⟩)).length = 0 := by
            exact countIdx_eq_zero_of_forall fun x hx hxeq => by
              have hxr := hw_range.2 x hx
              have hxval : x.1.val = η := congrArg Fin.val hxeq
              omega
          rw [hf1, hf2, hfw, _root_.List.length_replicate, _root_.List.length_replicate, add_zero]
        omega
      · unfold Word.lowerWeightSum
        have hlow_eq :
            (∑ j : Fin n,
              if p + 1 ≤ j.val ∧ j.val < η then ((w_st s t).countIdx j : ℝ) / Λ.toRealTuple j
              else 0) = σ_sum := by
          dsimp only [σ_sum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · have hj_ne : j ≠ ⟨η, h.hv⟩ := fun heq => by
              have hjval : j.val = η := congrArg Fin.val heq
              omega
            have hcnt_j : (w_st s t).countIdx j = w.countIdx j := by
              unfold Word.countIdx
              dsimp only [w_st]
              rw [_root_.List.filter_append, _root_.List.filter_append,
                _root_.List.length_append, _root_.List.length_append]
              have hf1 : (_root_.List.replicate s (⟨η, h.hv⟩, false)).filter
                  (fun x => x.1 = j) = [] := by
                rw [_root_.List.filter_eq_nil_iff]
                intro x hx
                have hxeq := (_root_.List.mem_replicate.mp hx).2
                subst hxeq
                simp [hj_ne.symm]
              have hf2 : (_root_.List.replicate t (⟨η, h.hv⟩, true)).filter
                  (fun x => x.1 = j) = [] := by
                rw [_root_.List.filter_eq_nil_iff]
                intro x hx
                have hxeq := (_root_.List.mem_replicate.mp hx).2
                subst hxeq
                simp [hj_ne.symm]
              rw [hf1, hf2]
              simp
            rw [hcnt_j]
          · rfl
        rw [hlow_eq]
        exact hw_wt
    exact ⟨hord, hadm⟩
  -- Step 4: By Thm61Hyp.lists_vanish, (ℒ(w_{s,t}; ..., L(b)) ∂r_1)(0) = 0 for s + t ≥ 1.
  have step4 : ∀ b : Cn (n - η), b ≠ 0 → ∀ s t : ℕ, 1 ≤ s + t →
      evalListD (cplx B.r1) (Word.realizeWith B.L ⟨η, h.hv⟩ (L b) (w_st s t)) 0 = 0 := by
    intro b hb s t hst
    have h2 := step2 b hb
    have h3 := step3 s t hst
    exact h.lists_vanish h.hv (w_st s t) (L b) h3.1 h3.2 h2.1 h2.2.1
  -- Step 5: ℒ(w_{s,t}; ..., L(b)) ∂r_1 = L(b)^s L̄(b)^t g.
  have step5 : ∀ b : Cn (n - η), ∀ s t : ℕ,
      evalListD (cplx B.r1) (Word.realizeWith B.L ⟨η, h.hv⟩ (L b) (w_st s t)) =
        CVField.applyList
          (_root_.List.replicate s (CVField.ofHol (L b)) ++
           _root_.List.replicate t (CVField.ofBar (L b))) g := by
    intro b s t
    have hη : 1 ≤ η := by have := B.hpv; omega
    have hreal :
        Word.realizeWith B.L ⟨η, h.hv⟩ (L b) (w_st s t) =
          (_root_.List.replicate s (CVField.ofHol (L b)) ++
           _root_.List.replicate t (CVField.ofBar (L b))) ++
          Word.realize B.L w := by
      unfold Word.realizeWith Word.realize
      dsimp only [w_st]
      rw [_root_.List.map_append, _root_.List.map_append, _root_.List.map_replicate,
        _root_.List.map_replicate]
      congr 1
      · congr 1
        · simp
        · simp
      · refine _root_.List.map_congr_left fun xb hxb => ?_
        have hxr := hw_range.2 xb hxb
        have hne : xb.1 ≠ ⟨η, h.hv⟩ := fun heq => by
          have hxval : xb.1.val = η := congrArg Fin.val heq
          omega
        simp [Function.update_of_ne hne]
    rw [hreal]
    have hlen : 2 ≤ (Word.realize B.L w).length := by
      simpa [Word.length_realize] using hw_range.1
    exact evalListD_append_of_two_le (cplx B.r1) _ _ hlen
  -- Step 6: Along A, (L(b)^s L̄(b)^t g)(ι ζ) = (D_b^s D̄_b^t (g ∘ ι)) ζ.
  let ι : Cn (n - η) → Cn n := fun ζ =>
    Cn.mk fun k : Fin n =>
      if hk : η ≤ k.val then ζ ⟨k.val - η, by have := k.isLt; omega⟩ else 0
  have step6 : ∀ b : Cn (n - η), b ≠ 0 → ∀ s t : ℕ, ∀ ζ : Cn (n - η),
      CVField.applyList
        (_root_.List.replicate s (CVField.ofHol (L b)) ++
         _root_.List.replicate t (CVField.ofBar (L b))) g (ι ζ) =
      ((dzDir b)^[s] ((dzbarDir b)^[t] (g ∘ ι))) ζ := by
    intro b hb s t ζ
    have h2 := step2 b hb
    have hL_smooth : ContDiffOn ℝ ∞ (L b) Set.univ := by
      rw [VField.contDiffOn_iff_coeff]
      intro k
      obtain ⟨q, _, hq_fn⟩ := h2.1 k
      rw [hq_fn]
      exact (Poly.contDiff_toFn_real q).contDiffOn
    have hg_smooth : ContDiffOn ℝ ∞ g Set.univ := by
      obtain ⟨P, _, hP_fn⟩ := step1.1
      rw [hP_fn]
      exact (Poly.contDiff_toFn_real P).contDiffOn
    have hres := (restrictSubspace h.hv isOpen_univ).2.1 (s + t) (fun _ => b) (fun _ => L b)
      (fun r => decide (s ≤ r.val))
      (fun _ => ⟨hL_smooth, fun z _ j hj => h2.2.2.2.1 z j hj,
        fun z hz i hi => h2.2.2.2.2 z hz.2 i hi⟩)
      g hg_smooth ζ (Set.mem_univ _)
    have hY_eq :
        _root_.List.ofFn (fun r : Fin (s + t) =>
          if decide (s ≤ r.val) then CVField.ofBar (L b) else CVField.ofHol (L b)) =
          _root_.List.replicate s (CVField.ofHol (L b)) ++
          _root_.List.replicate t (CVField.ofBar (L b)) :=
      list_ofFn_ite_decide s t (CVField.ofHol (L b)) (CVField.ofBar (L b))
    have hE_eq :
        _root_.List.ofFn (fun r : Fin (s + t) =>
          if decide (s ≤ r.val) then CVField.ofBar (fun _ : Cn (n - η) => b)
          else CVField.ofHol (fun _ : Cn (n - η) => b)) =
          _root_.List.replicate s (CVField.ofHol (fun _ : Cn (n - η) => b)) ++
          _root_.List.replicate t (CVField.ofBar (fun _ : Cn (n - η) => b)) :=
      list_ofFn_ite_decide s t (CVField.ofHol (fun _ : Cn (n - η) => b))
        (CVField.ofBar (fun _ : Cn (n - η) => b))
    dsimp only at hres
    rw [hY_eq, hE_eq, applyList_replicate_dhol b s t (g ∘ ι)] at hres
    exact hres
  -- Step 7: ϕ(τ) := g(ι(τ • b)) vanishes identically for every b ≠ 0.
  have step7 : ∀ b : Cn (n - η), b ≠ 0 → ∀ τ : ℂ, g (ι (τ • b)) = 0 := by
    intro b hb τ
    obtain ⟨P, _, hP_fn⟩ := step1.1
    let G : Poly (Fin (n - η)) := polyRestrictTail n η P
    have hG_fn : Poly.toFn G = g ∘ ι := by
      funext ζ
      rw [hP_fn]
      exact toFn_polyRestrictTail n η P ζ
    let Φ : Poly (Fin 1) := polyAlongLine b G
    have hΦ_line :
        (fun z : ℂ => Poly.toFn Φ (z • (Cn.e (0 : Fin 1) : Cn 1))) =
          (fun z : ℂ => Poly.toFn G (z • b)) := by
      funext z
      exact toFn_polyAlongLine b G z
    have hι0 : ι 0 = 0 := by
      apply Cn.ext
      intro k
      by_cases hk : η ≤ k.val <;> simp [ι, hk]
    have hwirt0 : ∀ a' b' : Fin 1 → ℕ, wirt a' b' (Poly.toFn Φ) 0 = 0 := by
      intro a' b'
      let s : ℕ := a' 0
      let t : ℕ := b' 0
      rw [wirt_fin1]
      have h0e : (0 : Cn 1) = (0 : ℂ) • (Cn.e (0 : Fin 1) : Cn 1) := (zero_smul ℂ _).symm
      conv_lhs => rw [h0e]
      change ((dzDir (Cn.e (0 : Fin 1)))^[s] ((dzbarDir (Cn.e (0 : Fin 1)))^[t] (Poly.toFn Φ)))
        ((0 : ℂ) • (Cn.e (0 : Fin 1) : Cn 1)) = 0
      rw [← (polyLine Φ).2 (Cn.e (0 : Fin 1)) s t 0, hΦ_line, (polyLine G).2 b s t 0,
        zero_smul, hG_fn]
      by_cases hst : s + t = 0
      · have hs0 : s = 0 := by omega
        have ht0 : t = 0 := by omega
        rw [hs0, ht0]
        change g (ι 0) = 0
        rw [hι0]
        exact step1.2
      · have hst1 : 1 ≤ s + t := by omega
        rw [← step6 b hb s t 0, hι0, ← congrFun (step5 b s t) 0]
        exact step4 b hb s t hst1
    have hΦ0 : Poly.toFn Φ = 0 := ((polyLine Φ).1 hwirt0).2
    have hval := congrFun hΦ0 (τ • (Cn.e (0 : Fin 1) : Cn 1))
    rw [toFn_polyAlongLine, hG_fn] at hval
    exact hval
  -- Step 8: Every z ∈ A is ι ζ; conclude g z = 0 using Step 1 (ζ = 0) and Step 7 (ζ ≠ 0).
  have step8 : ∀ z ∈ tailSubspace n η, g z = 0 := by
    intro z hz
    let ζ : Cn (n - η) := Cn.mk fun j : Fin (n - η) =>
      z ⟨j.val + η, by have := j.isLt; have := h.hv; omega⟩
    have hz_eq : ι ζ = z := by
      apply Cn.ext
      intro k
      by_cases hk : η ≤ k.val
      · simp [ι, ζ, hk]
      · have hk_lt : k.val < η := not_le.mp hk
        simp [ι, hk, hz k hk_lt]
    rw [← hz_eq]
    by_cases hζ : ζ = 0
    · have hι0 : ι 0 = 0 := by
        apply Cn.ext
        intro k
        by_cases hk : η ≤ k.val <;> simp [ι, hk]
      rw [hζ, hι0]
      exact step1.2
    · simpa using step7 ζ hζ 1
  exact step8

end Catlin.C84.W4
