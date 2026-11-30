import Mathlib
import Catlin.C84.W1b.Cor35
import Catlin.C84.W1b.LetterWeights
import Catlin.C84.W1c.HypT
import Catlin.C84.W1c.Lem41
import Catlin.C84.W1c.PiCalculus

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

private theorem get_realize {n : ℕ} (X : Fin n → VField n) (w : Word n)
    (i : Fin (Word.realize X w).length) :
    (Word.realize X w).get i =
      let xb := w.get (i.cast (Word.length_realize X w))
      if xb.2 then CVField.ofBar (X xb.1) else CVField.ofHol (X xb.1) := by
  rw [_root_.List.get_eq_getElem]
  simp [Word.realize]
  rfl

private theorem sum_get_eq_weightVal {n : ℕ} (μ : Fin n → ℝ) (w : Word n) :
    (∑ i : Fin w.length, μ (w.get i).1) = w.weightVal μ := by
  induction w with
  | nil =>
    simp [Word.weightVal, Word.countIdx]
  | cons a tail ih =>
    have hhead : (∑ i : Fin (a :: tail).length, μ ((a :: tail).get i).1) =
        μ a.1 + ∑ i : Fin tail.length, μ (tail.get i).1 := by
      change (∑ i : Fin (tail.length + 1), μ ((a :: tail).get i).1) =
        μ a.1 + ∑ i : Fin tail.length, μ (tail.get i).1
      rw [Fin.sum_univ_succ]
      simp
    have hterm : ∀ j : Fin n,
        (Word.countIdx (a :: tail) j : ℝ) * μ j =
          (if j = a.1 then μ j else 0) + (Word.countIdx tail j : ℝ) * μ j := by
      intro j
      by_cases hj : j = a.1
      · subst hj
        have hc : Word.countIdx (a :: tail) a.1 = Word.countIdx tail a.1 + 1 := by
          simp [Word.countIdx]
        simp [hc]
        ring
      · have hc : Word.countIdx (a :: tail) j = Word.countIdx tail j := by
          have hne : a.1 ≠ j := Ne.symm hj
          simp [Word.countIdx, hne]
        simp [hj, hc]
    rw [hhead, ih]
    unfold Word.weightVal
    simp_rw [hterm]
    simp [Finset.sum_add_distrib]

private theorem piVF_ofHol {n : ℕ} (μ : Fin n → ℝ) (w : ℝ) (X : VField n) :
    piVF μ w (CVField.ofHol X) = CVField.ofHol (piVF10 μ w X) := by
  apply CVField.ext
  · rfl
  · funext z
    apply Cn.ext
    intro k
    have hcb : (CVField.ofHol X).coeffBar k = 0 := by
      funext y
      simp [CVField.coeffBar]
    change conj (piFn μ (μ k - w) ((CVField.ofHol X).coeffBar k) z) = 0
    rw [hcb]
    simp [piFn, pi_zero, Poly.toFn, Poly.zeval]

private theorem piVF_ofBar {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite) (w : ℝ) {X : VField n}
    (hX : X ∈ Vclass10 Λ.recip w) :
    piVF Λ.recip w (CVField.ofBar X) = CVField.ofBar (piVF10 Λ.recip w X) := by
  have hhol : CVField.ofHol X ∈ Vclass Λ.recip w := ofHol_mem_Vclass_iff.mpr hX
  have hsm : CVFieldSmoothNear (CVField.ofHol X) 0 := Vclass.cvfieldSmoothNear hhol
  have hconj := ((C84.pi.calculus hfin).2.2.2.1 w (CVField.ofHol X)).2.1 hsm
  rw [← CVField.conjugate_ofHol X, hconj, piVF_ofHol]
  rfl

/-- [c84:lem:4.2] Under `(T_v)`, for any full `[2, v+1]`-word `w` and `L ∈ 𝒯_{v+1}(ℬ_v)_0` when
`v ≤ n - 1` (and for any `[2, v]`-word without `L`, also when `v = n`), `ℒ̃ ∂r̃₁` equals
`Π_{1 - c_Λ(w)}(ℒ ∂r₁)` and is the `C^∞_{\mathrm{loc}}(ℂⁿ)` limit of
`t^{-1 + c_Λ(w)} (ℒ ∂r₁) ∘ Λ_t` as `t → 0⁺`. -/
theorem lem42 {n : ℕ} {U : Set (Cn n)} {p v : ℕ} {Λ : Weight n}
    {B : BoundarySystem n U 0 p v} (hT : HypT Λ B) :
    let r1Tilde : Cn n → ℝ := truncFunR Λ B.toBoundaryData ⟨0, B.hn⟩
    let Λt : ℝ → Cn n → Cn n := weightDilation Λ.recip
    (∀ (hv : v < n) (g : GermConvention n U 0) (w : Word n),
      B.toBoundaryData.IsSectionT U p v B.hn 0 g →
      w.IsFullWord v →
      let Ls : _root_.List (CVField n) := Word.realizeWith B.L ⟨v, hv⟩ g.field w
      let LsTilde : _root_.List (CVField n) :=
        truncWordList Λ v B.toBoundaryData g.field w
      let cL : ℝ := w.weightVal Λ.recip
      let Ft : ℝ → Cn n → ℂ := fun t z =>
        ((Real.rpow t (-1 + cL) : ℝ) : ℂ) * evalListD (cplx B.r1) Ls (Λt t z)
      evalListD (cplx r1Tilde) LsTilde = piFn Λ.recip (1 - cL) (evalListD (cplx B.r1) Ls) ∧
      ∀ R : ℝ, 0 < R →
        (∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
          ∀ t ∈ Set.Ioc (0 : ℝ) tR,
            ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
              ContDiffOn ℝ ∞ (Ft t) V) ∧
        (∀ (k : ℕ) (ε : ℝ), 0 < ε →
          ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
            ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ m ≤ k, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
              ‖iteratedFDeriv ℝ m (Ft t) z -
                iteratedFDeriv ℝ m (evalListD (cplx r1Tilde) LsTilde) z‖ ≤ ε)) ∧
    (∀ w : Word n,
      2 ≤ w.length →
      (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v) →
      let Ls : _root_.List (CVField n) := Word.realize B.L w
      let LsTilde : _root_.List (CVField n) :=
        Word.realize (truncSpecialField Λ B.toBoundaryData) w
      let cL : ℝ := w.weightVal Λ.recip
      let Ft : ℝ → Cn n → ℂ := fun t z =>
        ((Real.rpow t (-1 + cL) : ℝ) : ℂ) * evalListD (cplx B.r1) Ls (Λt t z)
      evalListD (cplx r1Tilde) LsTilde = piFn Λ.recip (1 - cL) (evalListD (cplx B.r1) Ls) ∧
      ∀ R : ℝ, 0 < R →
        (∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
          ∀ t ∈ Set.Ioc (0 : ℝ) tR,
            ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
              ContDiffOn ℝ ∞ (Ft t) V) ∧
        (∀ (k : ℕ) (ε : ℝ), 0 < ε →
          ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
            ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ m ≤ k, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
              ‖iteratedFDeriv ℝ m (Ft t) z -
                iteratedFDeriv ℝ m (evalListD (cplx r1Tilde) LsTilde) z‖ ≤ ε)) := by
  intro r1Tilde Λt
  -- Step 1: Each letter L^i lies in Vclass(1 / λ_{σ_i}), and piVF_{1 / λ_{σ_i}}(L^i) = L̃^i
  -- (for conjugate letters by pi.calculus(4)), via letterWeights and truncation.
  have step1 :
      (∀ (X : Fin n → VField n) (w : Word n),
        (∀ xb ∈ w, X xb.1 ∈ Vclass10 Λ.recip (Λ.recip xb.1)) →
        let Ls := Word.realize X w
        let hlen : Ls.length = w.length := Word.length_realize X w
        (∀ i : Fin Ls.length,
          Ls.get i ∈ Vclass Λ.recip (Λ.recip (w.get (i.cast hlen)).1)) ∧
        (_root_.List.ofFn fun i : Fin Ls.length =>
          piVF Λ.recip (Λ.recip (w.get (i.cast hlen)).1) (Ls.get i)) =
          Word.realize (fun j => piVF10 Λ.recip (Λ.recip j) (X j)) w) ∧
      (∀ (hv : v < n) (g : GermConvention n U 0) (w : Word n),
        B.toBoundaryData.IsSectionT U p v B.hn 0 g →
        w.IsFullWord v →
        (∀ xb ∈ w,
          Function.update B.L ⟨v, hv⟩ g.field xb.1 ∈ Vclass10 Λ.recip (Λ.recip xb.1)) ∧
        truncWordList Λ v B.toBoundaryData g.field w =
          Word.realize
            (fun j => piVF10 Λ.recip (Λ.recip j) (Function.update B.L ⟨v, hv⟩ g.field j)) w) ∧
      (∀ w : Word n,
        (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v) →
        ∀ xb ∈ w, B.L xb.1 ∈ Vclass10 Λ.recip (Λ.recip xb.1)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro X w hX Ls hlen
      refine ⟨fun i => ?_, ?_⟩
      · let i' : Fin w.length := i.cast hlen
        have hmem : w.get i' ∈ w := by simp
        have hXi : X (w.get i').1 ∈ Vclass10 Λ.recip (Λ.recip (w.get i').1) :=
          hX (w.get i') hmem
        have hhol : CVField.ofHol (X (w.get i').1) ∈ Vclass Λ.recip (Λ.recip (w.get i').1) :=
          ofHol_mem_Vclass_iff.mpr hXi
        rw [get_realize X w i]
        dsimp only
        cases (w.get i').2
        · exact hhol
        · exact ((Vclass.calculus Λ).1.2.2.2.2.1 (Λ.recip (w.get i').1)).2.2.2.1
            (CVField.ofHol (X (w.get i').1)) hhol
      · refine _root_.List.ext_getElem (by simp [Ls]) fun i h₁ h₂ => ?_
        have hiw : i < w.length := by simpa [Word.length_realize] using h₂
        have hLs_i : i < Ls.length := by simpa using h₁
        have hget_eq : w.get (Fin.cast hlen ⟨i, hLs_i⟩) = w[i] := by
          rw [_root_.List.get_eq_getElem]
          rfl
        have hLs_get : Ls.get ⟨i, hLs_i⟩ =
            if w[i].2 then CVField.ofBar (X w[i].1) else CVField.ofHol (X w[i].1) := by
          change (Word.realize X w).get ⟨i, hLs_i⟩ = _
          rw [_root_.List.get_eq_getElem]
          simp [Word.realize]
        have hmem : w[i] ∈ w := by simp
        have hXi : X w[i].1 ∈ Vclass10 Λ.recip (Λ.recip w[i].1) := hX w[i] hmem
        rw [_root_.List.getElem_ofFn, hget_eq, hLs_get]
        simp only [Word.realize, _root_.List.getElem_map]
        cases w[i].2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact piVF_ofHol Λ.recip (Λ.recip w[i].1) (X w[i].1)
        · simp only [↓reduceIte]
          exact piVF_ofBar hT.isFinite (Λ.recip w[i].1) hXi
    · intro hv g w hg hw
      refine ⟨fun xb hxb => ?_, ?_⟩
      · obtain ⟨h1, hle⟩ := hw.2 xb hxb
        by_cases hjv : xb.1 = ⟨v, hv⟩
        · rw [hjv, Function.update_self]
          exact ofHol_mem_Vclass_iff.mp
            (((letterWeights Λ B hT.hypWv).1 ⟨v, hv⟩ g (Or.inr ⟨B.hpv, le_rfl, hg⟩)).1)
        · rw [Function.update_of_ne hjv]
          have hlt : xb.1.val < v :=
            Nat.lt_of_le_of_ne hle (fun hval => hjv (Fin.ext hval))
          exact ofHol_mem_Vclass_iff.mp (((letterWeights Λ B hT.hypWv).2 xb.1 h1 hlt).1)
      · rw [truncWordList_of_lt Λ hv B.toBoundaryData g.field w, Word.realizeWith]
        congr 1
        funext j
        by_cases hj : j = ⟨v, hv⟩
        · subst hj
          simp [truncStepField, hv]
        · simp [Function.update_of_ne hj, truncSpecialField]
    · intro w hw xb hxb
      obtain ⟨h1, hlt⟩ := hw xb hxb
      exact ofHol_mem_Vclass_iff.mp (((letterWeights Λ B hT.hypWv).2 xb.1 h1 hlt).1)
  -- Step 2: With f = r_1 ∈ Aclass(1) and ∑_i w_i = c(ℒ), pi.calculus(7) gives (a).
  have step2 :
      (∀ (hv : v < n) (g : GermConvention n U 0) (w : Word n),
        B.toBoundaryData.IsSectionT U p v B.hn 0 g →
        w.IsFullWord v →
        evalListD (cplx r1Tilde) (truncWordList Λ v B.toBoundaryData g.field w) =
          piFn Λ.recip (1 - w.weightVal Λ.recip)
            (evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w))) ∧
      (∀ w : Word n,
        2 ≤ w.length →
        (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v) →
        evalListD (cplx r1Tilde) (Word.realize (truncSpecialField Λ B.toBoundaryData) w) =
          piFn Λ.recip (1 - w.weightVal Λ.recip)
            (evalListD (cplx B.r1) (Word.realize B.L w))) := by
    have hr1_eq : cplx r1Tilde = piFn Λ.recip 1 (cplx B.r1) := by
      have hre := ((C84.pi.calculus hT.isFinite).1.2.2.1 1 hT.r1_mem_one.1).2.1
      have hcplx : (cplx fun z => (cplx B.r1 z).re) = cplx B.r1 := by
        funext z
        simp [cplx]
      rw [hcplx] at hre
      have hr1T : cplx r1Tilde = cplx fun z => (piFn Λ.recip 1 (cplx B.r1) z).re := by
        funext z
        simp [r1Tilde, hT.truncFunR_zero_eq, cplx]
      exact hr1T.trans hre.symm
    have hgen : ∀ (X : Fin n → VField n) (w : Word n),
        2 ≤ w.length →
        (∀ xb ∈ w, X xb.1 ∈ Vclass10 Λ.recip (Λ.recip xb.1)) →
        evalListD (cplx r1Tilde)
            (Word.realize (fun j => piVF10 Λ.recip (Λ.recip j) (X j)) w) =
          piFn Λ.recip (1 - w.weightVal Λ.recip)
            (evalListD (cplx B.r1) (Word.realize X w)) := by
      intro X w hlen2 hX
      let Ls := Word.realize X w
      let hlen : Ls.length = w.length := Word.length_realize X w
      have hLs2 : 2 ≤ Ls.length := by
        rw [hlen]
        exact hlen2
      obtain ⟨hV, hofFn⟩ := step1.1 X w hX
      have hcalc := (C84.pi.calculus hT.isFinite).2.2.2.2.2.2 Ls
        (fun i => Λ.recip (w.get (i.cast hlen)).1) hLs2 hV hT.r1_mem_one
      have hsum : (∑ i : Fin Ls.length, Λ.recip (w.get (i.cast hlen)).1) =
          w.weightVal Λ.recip := by
        have hcast : (∑ i : Fin Ls.length, Λ.recip (w.get (i.cast hlen)).1) =
            ∑ i : Fin w.length, Λ.recip (w.get i).1 :=
          Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ => rfl
        rw [hcast, sum_get_eq_weightVal]
      rw [hsum, ← hr1_eq, hofFn] at hcalc
      exact hcalc.symm
    refine ⟨fun hv g w hg hw => ?_, fun w hlen2 hw => ?_⟩
    · obtain ⟨hX, htrunc⟩ := step1.2.1 hv g w hg hw
      rw [htrunc, Word.realizeWith]
      exact hgen (Function.update B.L ⟨v, hv⟩ g.field) w hw.1 hX
    · exact hgen B.L w hlen2 (step1.2.2 w hw)
  -- Step 3: ℒ ∂r_1 ∈ Aclass(1 - c(ℒ)) by cor35; lem41(1) with s = 1 - c(ℒ) combined with (a)
  -- gives (b).
  have step3 :
      (∀ (hv : v < n) (g : GermConvention n U 0) (w : Word n),
        B.toBoundaryData.IsSectionT U p v B.hn 0 g →
        w.IsFullWord v →
        let Ls : _root_.List (CVField n) := Word.realizeWith B.L ⟨v, hv⟩ g.field w
        let LsTilde : _root_.List (CVField n) :=
          truncWordList Λ v B.toBoundaryData g.field w
        let cL : ℝ := w.weightVal Λ.recip
        let Ft : ℝ → Cn n → ℂ := fun t z =>
          ((Real.rpow t (-1 + cL) : ℝ) : ℂ) * evalListD (cplx B.r1) Ls (Λt t z)
        ∀ R : ℝ, 0 < R →
          (∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
            ∀ t ∈ Set.Ioc (0 : ℝ) tR,
              ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
                ContDiffOn ℝ ∞ (Ft t) V) ∧
          (∀ (k : ℕ) (ε : ℝ), 0 < ε →
            ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
              ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ m ≤ k, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
                ‖iteratedFDeriv ℝ m (Ft t) z -
                  iteratedFDeriv ℝ m (evalListD (cplx r1Tilde) LsTilde) z‖ ≤ ε)) ∧
      (∀ w : Word n,
        2 ≤ w.length →
        (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v) →
        let Ls : _root_.List (CVField n) := Word.realize B.L w
        let LsTilde : _root_.List (CVField n) :=
          Word.realize (truncSpecialField Λ B.toBoundaryData) w
        let cL : ℝ := w.weightVal Λ.recip
        let Ft : ℝ → Cn n → ℂ := fun t z =>
          ((Real.rpow t (-1 + cL) : ℝ) : ℂ) * evalListD (cplx B.r1) Ls (Λt t z)
        ∀ R : ℝ, 0 < R →
          (∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
            ∀ t ∈ Set.Ioc (0 : ℝ) tR,
              ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
                ContDiffOn ℝ ∞ (Ft t) V) ∧
          (∀ (k : ℕ) (ε : ℝ), 0 < ε →
            ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
              ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ m ≤ k, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
                ‖iteratedFDeriv ℝ m (Ft t) z -
                  iteratedFDeriv ℝ m (evalListD (cplx r1Tilde) LsTilde) z‖ ≤ ε)) := by
    have hconv : ∀ (F Ftilde : Cn n → ℂ) (cL : ℝ),
        Ftilde = piFn Λ.recip (1 - cL) F →
        F ∈ Aclass Λ.recip (1 - cL) →
        let Ft : ℝ → Cn n → ℂ := fun t z =>
          ((Real.rpow t (-1 + cL) : ℝ) : ℂ) * F (Λt t z)
        ∀ R : ℝ, 0 < R →
          (∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
            ∀ t ∈ Set.Ioc (0 : ℝ) tR,
              ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
                ContDiffOn ℝ ∞ (Ft t) V) ∧
          (∀ (k : ℕ) (ε : ℝ), 0 < ε →
            ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
              ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ m ≤ k, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
                ‖iteratedFDeriv ℝ m (Ft t) z -
                  iteratedFDeriv ℝ m Ftilde z‖ ≤ ε) := by
      intro F Ftilde cL hEq hMem Ft R hR
      obtain ⟨W, hW_open, h0W, hW_smooth⟩ := hMem.1
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
      have hl41 := ((lem41 hT.isFinite).1 (1 - cL) hρ (hW_smooth.mono hball) hMem).2 R hR
      have hgt : ∀ t : ℝ,
          (fun z : Cn n =>
            ((Real.rpow t (-(1 - cL)) : ℝ) : ℂ) * F (weightDilation Λ.recip t z)) = Ft t := by
        intro t
        funext z
        have hexp : -(1 - cL) = -1 + cL := by ring
        change ((Real.rpow t (-(1 - cL)) : ℝ) : ℂ) * F (Λt t z) =
          ((Real.rpow t (-1 + cL) : ℝ) : ℂ) * F (Λt t z)
        rw [hexp]
      refine ⟨?_, ?_⟩
      · obtain ⟨tR, htR0, htR1, htR⟩ := hl41.1
        refine ⟨tR, htR0, htR1, fun t ht => ?_⟩
        obtain ⟨_, V, hV_open, hV_sub, hV_smooth⟩ := htR t ht
        change ContDiffOn ℝ ∞
          (fun z : Cn n =>
            ((Real.rpow t (-(1 - cL)) : ℝ) : ℂ) * F (weightDilation Λ.recip t z)) V at hV_smooth
        rw [hgt t] at hV_smooth
        exact ⟨V, hV_open, hV_sub, hV_smooth⟩
      · intro k ε hε
        obtain ⟨t₀, ht₀0, ht₀1, ht₀⟩ := hl41.2 k ε hε
        refine ⟨t₀, ht₀0, ht₀1, fun t ht m hm z hz => ?_⟩
        have hbound := ht₀ t ht m hm z hz
        change ‖iteratedFDeriv ℝ m
            (fun y : Cn n =>
              ((Real.rpow t (-(1 - cL)) : ℝ) : ℂ) * F (weightDilation Λ.recip t y)) z -
          iteratedFDeriv ℝ m (piFn Λ.recip (1 - cL) F) z‖ ≤ ε at hbound
        rwa [hgt t, ← hEq] at hbound
    refine ⟨fun hv g w hg hw => ?_, fun w hlen2 hw => ?_⟩
    · have hA : evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w) ∈
          Aclass Λ.recip (1 - w.weightVal Λ.recip) :=
        ((cor35 Λ B hT.hypWv).2 hv w g hw hg).1
      exact hconv _ _ (w.weightVal Λ.recip) (step2.1 hv g w hg hw) hA
    · let Ls := Word.realize B.L w
      let hlen : Ls.length = w.length := Word.length_realize B.L w
      have hLs2 : 2 ≤ Ls.length := by
        rw [hlen]
        exact hlen2
      have h0w : 0 < w.length := by omega
      have h1n : 1 < n := by
        have hmem0 : w.get ⟨0, h0w⟩ ∈ w := by simp
        exact Nat.lt_of_le_of_lt (hw (w.get ⟨0, h0w⟩) hmem0).1 (w.get ⟨0, h0w⟩).1.isLt
      let η : Fin Ls.length → Fin n := fun i =>
        let j := (w.get (i.cast hlen)).1
        if j.val ≤ p then ⟨1, h1n⟩ else j
      have hsec : ∀ i : Fin Ls.length, ∃ g : GermConvention n U 0,
          (((η i).val = 1 ∧ IsSectionT2 B.r1 g) ∨
            (p + 1 ≤ (η i).val ∧ (η i).val ≤ v ∧
              B.toBoundaryData.IsSectionT U p (η i).val B.hn 0 g)) ∧
          (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field) := by
        intro i
        let i' : Fin w.length := i.cast hlen
        let xb := w.get i'
        have hmem_w : xb ∈ w := by simp [xb]
        obtain ⟨hj1, hjv⟩ := hw xb hmem_w
        let gL : GermConvention n U 0 :=
          GermConvention.ofGlobal B.isOpen_ambient B.hz₀ (B.L xb.1) (B.Lj_smooth xb.1 hj1 hjv)
        refine ⟨gL, ?_, ?_⟩
        · by_cases hjp : xb.1.val ≤ p
          · left
            have hη : η i = ⟨1, h1n⟩ := by
              change (if xb.1.val ≤ p then (⟨1, h1n⟩ : Fin n) else xb.1) = ⟨1, h1n⟩
              simp only [hjp, ↓reduceIte]
            rw [hη]
            exact ⟨rfl, B.bs1_tang xb.1 hj1 hjp⟩
          · right
            have hjp' : p + 1 ≤ xb.1.val := by omega
            have hη : η i = xb.1 := by
              change (if xb.1.val ≤ p then (⟨1, h1n⟩ : Fin n) else xb.1) = xb.1
              simp only [hjp, ↓reduceIte]
            rw [hη]
            exact ⟨hjp', Nat.le_of_lt hjv, B.bs2_a xb.1 hjp' hjv⟩
        · rw [get_realize B.L w i]
          dsimp only
          cases xb.2
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hmem_sum : evalListD (cplx B.r1) Ls ∈
          Aclass Λ.recip (1 - ∑ i : Fin Ls.length, Λ.recip (η i)) :=
        ((cor35 Λ B hT.hypWv).1 Ls η hLs2 hsec).1
      have hsum_eq : (∑ i : Fin Ls.length, Λ.recip (η i)) = w.weightVal Λ.recip := by
        have hterm_eq : ∀ i : Fin Ls.length,
            Λ.recip (η i) = Λ.recip (w.get (i.cast hlen)).1 := by
          intro i
          let i' : Fin w.length := i.cast hlen
          let xb := w.get i'
          have hmem_w : xb ∈ w := by simp [xb]
          obtain ⟨hj1, _⟩ := hw xb hmem_w
          by_cases hjp : xb.1.val ≤ p
          · have hη : η i = ⟨1, h1n⟩ := by
              change (if xb.1.val ≤ p then (⟨1, h1n⟩ : Fin n) else xb.1) = ⟨1, h1n⟩
              simp only [hjp, ↓reduceIte]
            rw [hη]
            exact (hT.hypW.recip_eq_recip_one hj1 hjp).symm
          · have hη : η i = xb.1 := by
              change (if xb.1.val ≤ p then (⟨1, h1n⟩ : Fin n) else xb.1) = xb.1
              simp only [hjp, ↓reduceIte]
            rw [hη]
        simp_rw [hterm_eq]
        have hcast : (∑ i : Fin Ls.length, Λ.recip (w.get (i.cast hlen)).1) =
            ∑ i : Fin w.length, Λ.recip (w.get i).1 :=
          Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ => rfl
        rw [hcast, sum_get_eq_weightVal]
      rw [hsum_eq] at hmem_sum
      exact hconv _ _ (w.weightVal Λ.recip) (step2.2 w hlen2 hw) hmem_sum
  exact ⟨fun hv g w hg hw => ⟨step2.1 hv g w hg hw, step3.1 hv g w hg hw⟩,
    fun w hlen hw => ⟨step2.2 w hlen hw, step3.2 w hlen hw⟩⟩

end Catlin.C84
