import Catlin.C84.W1a.BracketEqLevi
import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.Notation
import Catlin.C84.W4a.Thm61
import Catlin.C84.W4b.ListWeight

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-interface-for-1987] Interface for Catlin 1987, Proposition 7.2: if a normalized
plurisubharmonic homogeneous boundary system `B ∈ ℋ_{p, n-v}(Λ)` (`p + 1 ≤ v ≤ n - 1`,
`Λ ∈ Γ_{n, v+1}` finite and standard) with `𝒞^v(B) = (λ_1, …, λ_v)` satisfies
`(ℒ(w; L_{p+2}, …, L_v, X) ∂∂̄r_1)(0) = 0` for every homogeneous ordered `(v + 1)`-admissible list
of `Λ`-weight `1`, then `(a)` the same vanishing (both for `∂∂̄r_1` and for `∂r_1`) holds for every
homogeneous ordered `(v + 1)`-admissible list, and `(b)` every `r_k` (`k ∈ {1, p + 2, …, v}`) is
independent of `z_{v+1}, …, z_n`. -/
theorem interface1987 {n p v : ℕ} (hv : v < n)
    (Λ : Weight n)
    (hNV : Λ.InGammaNV (v + 1))
    (hStd : IsStandardWeight p Λ)
    (B : BoundarySystem n Set.univ 0 p v)
    (hHomog : B ∈ HomogeneousSystem p v Λ)
    (hNorm : Normalized p v B.toBoundaryData)
    (hPsh : IsPshOn Set.univ B.r1)
    (hComm : commutatorMultitypeV B = Λ.prefixTuple v)
    (hWt1 : ∀ (w : Word n) (X : VField n),
      w.IsOrdered →
      w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
      w.lowerWeightSum p ⟨v, hv⟩ Λ.toRealTuple +
          (w.countIdx ⟨v, hv⟩ : ℝ) / Λ.toRealTuple ⟨v, hv⟩ = 1 →
      X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
      B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
      evalListDdbar (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 = 0) :
    (AllHomogAdmissibleListsVanish p v Λ B.toBoundaryData ∧
      ∀ (w : Word n) (X : VField n),
        w.IsOrdered →
        w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
        X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
        evalListDdbar (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 = 0) ∧
    (∀ k : Fin n, IsActiveSystemIdx p v k → IsTailFree v (B.r k)) := by
  have hfin : Λ.IsFinite := hStd.isFinite
  have hHomog_univ := (isHomogRelativeTo_univ_iff Λ B).mp hHomog.2
  have hOfHol : ∀ {s : ℝ} {L : VField n},
      L ∈ HclassVF10 Λ.recip s → CVField.ofHol L ∈ HclassVF Λ.recip s := by
    intro s L hL k
    refine ⟨hL k, ⟨0, zero_mem_Hclass Λ.recip (Λ.recip k - s), ?_⟩⟩
    funext z
    simp [CVField.coeffBar, Poly.toFn, Poly.zeval]
  have hOfBar : ∀ {s : ℝ} {L : VField n},
      L ∈ HclassVF10 Λ.recip s → CVField.ofBar L ∈ HclassVF Λ.recip s := by
    intro s L hL k
    refine ⟨⟨0, zero_mem_Hclass Λ.recip (Λ.recip k - s), ?_⟩, HclassFn.conj (hL k)⟩
    funext z
    simp [CVField.coeff, VField.coeff, Poly.toFn, Poly.zeval]
  -- Step 1: Letters `L_k, L̄_k` are homogeneous of weight shift `1/λ_k`, `X, X̄` of weight shift
  -- `1/λ_{v+1}`, their weight shifts sum to `c_Λ(w)`, and `r_1 ∈ ℋ(1; Λ)`.
  have step1 :
      cplx B.r1 ∈ HclassFn Λ.recip 1 ∧
      ∀ (w : Word n) (X : VField n),
        w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
        X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
        2 ≤ (Word.realizeWith B.L ⟨v, hv⟩ X w).length ∧
        (∀ i : Fin (Word.realizeWith B.L ⟨v, hv⟩ X w).length,
          (Word.realizeWith B.L ⟨v, hv⟩ X w).get i ∈
            HclassVF Λ.recip (Λ.recip (w.get ⟨i.val,
              i.isLt.trans_eq (Word.length_realize (Function.update B.L ⟨v, hv⟩ X) w)⟩).1) ∧
          ((Word.realizeWith B.L ⟨v, hv⟩ X w).get i).IsPure) ∧
        (∑ i : Fin (Word.realizeWith B.L ⟨v, hv⟩ X w).length,
            Λ.recip (w.get ⟨i.val,
              i.isLt.trans_eq (Word.length_realize (Function.update B.L ⟨v, hv⟩ X) w)⟩).1 =
          w.lowerWeightSum p ⟨v, hv⟩ Λ.toRealTuple +
            (w.countIdx ⟨v, hv⟩ : ℝ) / Λ.toRealTuple ⟨v, hv⟩) := by
    have hr1_mem : cplx B.r1 ∈ HclassFn Λ.recip 1 := by
      have hlam0 : Λ ⟨0, B.hn⟩ = 1 := hStd.hasBaseWeights.1 B.hn
      have hrec0 : Λ.recip ⟨0, B.hn⟩ = 1 := by simp [Weight.recip_apply, hlam0]
      change cplx (B.r ⟨0, B.hn⟩) ∈ HclassFn Λ.recip 1
      rw [← hrec0]
      exact hHomog_univ.1
    refine ⟨hr1_mem, ?_⟩
    intro w X hw_adm hX_hom
    let L₀ : Fin n → VField n := Function.update B.L ⟨v, hv⟩ X
    let Ls : _root_.List (CVField n) := Word.realizeWith B.L ⟨v, hv⟩ X w
    have hlen_eq : Ls.length = w.length := Word.length_realize L₀ w
    have hLs_len : 2 ≤ Ls.length := by
      rw [hlen_eq]
      exact hw_adm.1.1
    have hLs_mem : ∀ i : Fin Ls.length,
        Ls.get i ∈ HclassVF Λ.recip (Λ.recip (w.get ⟨i.val, i.isLt.trans_eq hlen_eq⟩).1) ∧
        (Ls.get i).IsPure := by
      intro i
      let idx : Fin w.length := ⟨i.val, i.isLt.trans_eq hlen_eq⟩
      let x : Fin n × Bool := w.get idx
      have hx_rng := hw_adm.1.2 x (_root_.List.get_mem w idx)
      have hLx : L₀ x.1 ∈ HclassVF10 Λ.recip (Λ.recip x.1) := by
        by_cases hxv : x.1 = ⟨v, hv⟩
        · simp only [L₀, hxv, Function.update_self]
          exact hX_hom
        · have hx_lt : x.1.val < v := lt_of_le_of_ne hx_rng.2 (fun h => hxv (Fin.ext h))
          have hx_ge1 : 1 ≤ x.1.val := by omega
          simp only [L₀, Function.update_of_ne hxv]
          exact hHomog_univ.2.2 x.1 hx_ge1 hx_lt
      have hget : Ls.get i =
          if x.2 then CVField.ofBar (L₀ x.1) else CVField.ofHol (L₀ x.1) := by
        rw [_root_.List.get_eq_getElem]
        simp only [Ls, Word.realizeWith, Word.realize, _root_.List.getElem_map]
        dsimp [x, idx, L₀]
      rw [hget]
      cases hx2 : x.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hOfHol hLx, CVField.isPure_ofHol (L₀ x.1)⟩
      · simp only [↓reduceIte]
        exact ⟨hOfBar hLx, CVField.isPure_ofBar (L₀ x.1)⟩
    have hsum : (∑ i : Fin Ls.length,
        Λ.recip (w.get ⟨i.val, i.isLt.trans_eq hlen_eq⟩).1) =
        w.lowerWeightSum p ⟨v, hv⟩ Λ.toRealTuple +
          (w.countIdx ⟨v, hv⟩ : ℝ) / Λ.toRealTuple ⟨v, hv⟩ := by
      have hsum_cast : (∑ i : Fin Ls.length,
          Λ.recip (w.get ⟨i.val, i.isLt.trans_eq hlen_eq⟩).1) =
          ∑ i : Fin w.length, Λ.recip (w.get i).1 :=
        Finset.sum_bij (fun i _ => ⟨i.val, i.isLt.trans_eq hlen_eq⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun b _ => ⟨⟨b.val, b.isLt.trans_eq hlen_eq.symm⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hsum_word : ∀ u : Word n,
          (∑ i : Fin u.length, Λ.recip (u.get i).1) =
            ∑ j : Fin n, (u.countIdx j : ℝ) * Λ.recip j := by
        intro u
        induction u with
        | nil => simp [Word.countIdx]
        | cons a rest ih =>
          change (∑ i : Fin (rest.length + 1), Λ.recip ((a :: rest).get i).1) = _
          rw [Fin.sum_univ_succ]
          change Λ.recip a.1 + (∑ i : Fin rest.length, Λ.recip (rest.get i).1) = _
          rw [ih]
          have hcnt : ∀ j : Fin n,
              (Word.countIdx (a :: rest) j : ℝ) =
                (if a.1 = j then (1 : ℝ) else 0) + (Word.countIdx rest j : ℝ) := by
            intro j
            unfold Word.countIdx
            by_cases haj : a.1 = j
            · simp [haj, add_comm]
            · simp [haj]
          simp_rw [hcnt, add_mul, Finset.sum_add_distrib]
          congr 1
          have hite : (∑ j : Fin n, (if a.1 = j then (1 : ℝ) else 0) * Λ.recip j) =
              ∑ j : Fin n, if a.1 = j then Λ.recip j else 0 :=
            Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          rw [hite, Finset.sum_ite_eq]
          simp
      rw [hsum_cast, hsum_word w]
      have hdiv : ∀ j : Fin n,
          (w.countIdx j : ℝ) / Λ.toRealTuple j = (w.countIdx j : ℝ) * Λ.recip j := by
        intro j
        simp [Weight.toRealTuple, div_inv_eq_mul]
      have hlast : (w.countIdx ⟨v, hv⟩ : ℝ) / Λ.toRealTuple ⟨v, hv⟩ =
          ∑ j : Fin n, if j = ⟨v, hv⟩ then (w.countIdx j : ℝ) * Λ.recip j else 0 := by
        rw [Finset.sum_ite_eq']
        simp [hdiv]
      rw [hlast]
      unfold Word.lowerWeightSum
      simp_rw [hdiv]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : p + 1 ≤ j.val ∧ j.val < v
      · have hjne : j ≠ ⟨v, hv⟩ := Fin.ne_of_val_ne (Nat.ne_of_lt hj.2)
        simp [hj, hjne]
      · by_cases hjv : j = ⟨v, hv⟩
        · have hjnot : ¬ (p + 1 ≤ j.val ∧ j.val < v) := fun h => by
            subst hjv
            exact Nat.lt_irrefl _ h.2
          simp [hjv]
        · have hj_out : ∀ x ∈ w, x.1 ≠ j := by
            intro x hx hxj
            have hx_rng := hw_adm.1.2 x hx
            rw [hxj] at hx_rng
            dsimp only at hx_rng
            have hj_eq_v : j.val = v := Nat.le_antisymm hx_rng.2 (not_lt.mp fun hlt => hj ⟨hx_rng.1, hlt⟩)
            exact hjv (Fin.ext hj_eq_v)
          have hcnt0 : w.countIdx j = 0 := by
            unfold Word.countIdx
            rw [_root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
            intro x hx
            simpa using hj_out x hx
          simp [hjv, hcnt0]
    exact ⟨hLs_len, hLs_mem, hsum⟩
  -- Step 2: By Lemma `listWeight`, `ℒ ∂r_1 ∈ ℋ(1 - c_Λ(w); Λ)`, vanishing at `0` for
  -- `c_Λ(w) < 1` and identically `0` for `c_Λ(w) > 1`.
  have step2 :
      ∀ (w : Word n) (X : VField n),
        w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
        X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
        let Ls := Word.realizeWith B.L ⟨v, hv⟩ X w
        let c := w.lowerWeightSum p ⟨v, hv⟩ Λ.toRealTuple +
          (w.countIdx ⟨v, hv⟩ : ℝ) / Λ.toRealTuple ⟨v, hv⟩
        evalListD (cplx B.r1) Ls ∈ HclassFn Λ.recip (1 - c) ∧
        (c < 1 → evalListD (cplx B.r1) Ls 0 = 0 ∧ evalListDdbar (cplx B.r1) Ls 0 = 0) ∧
        (1 < c → evalListD (cplx B.r1) Ls = 0 ∧ evalListDdbar (cplx B.r1) Ls = 0) := by
    intro w X hw_adm hX_hom
    obtain ⟨hLs_len, hLs_mem, hsum⟩ := step1.2 w X hw_adm hX_hom
    have hlw := listWeight Λ hfin step1.1 (Word.realizeWith B.L ⟨v, hv⟩ X w) hLs_len
      (fun i => Λ.recip (w.get ⟨i.val,
        i.isLt.trans_eq (Word.length_realize (Function.update B.L ⟨v, hv⟩ X) w)⟩).1)
      hLs_mem
    rw [hsum] at hlw
    exact ⟨hlw.1, hlw.2.2.1, hlw.2.2.2.1⟩
  -- Step 3: Combining with `hWt1` (`c_Λ(w) = 1`) and `bracketEqLevi` (`ℒ ∂r_1 = ℒ ∂∂̄r_1`),
  -- every homogeneous ordered `(v + 1)`-admissible list vanishes on both `∂r_1` and `∂∂̄r_1` at `0`.
  have step3 :
      AllHomogAdmissibleListsVanish p v Λ B.toBoundaryData ∧
      ∀ (w : Word n) (X : VField n),
        w.IsOrdered →
        w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
        X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
        evalListDdbar (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 = 0 := by
    have heq_all : ∀ (w : Word n) (X : VField n),
        w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
        X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
        evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 =
          evalListDdbar (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 := by
      intro w X hw_adm hX_hom hX_sat
      let L₀ : Fin n → VField n := Function.update B.L ⟨v, hv⟩ X
      let Ls : _root_.List (CVField n) := Word.realizeWith B.L ⟨v, hv⟩ X w
      have hX_smooth : ContDiffOn ℝ ∞ X Set.univ := by
        refine (VField.contDiffOn_iff_coeff X Set.univ).mpr fun k => ?_
        obtain ⟨P, _, hP⟩ := hX_hom k
        rw [hP]
        exact (Poly.contDiff_toFn_real P).contDiffOn
      have hPure : IsPureFieldList Set.univ Ls := by
        refine ⟨(step1.2 w X hw_adm hX_hom).1, fun Z hZ => ?_⟩
        rcases _root_.List.mem_map.mp hZ with ⟨x, hx, rfl⟩
        have hx_rng := hw_adm.1.2 x hx
        have hsm : ContDiffOn ℝ ∞ (L₀ x.1) Set.univ := by
          by_cases hxv : x.1 = ⟨v, hv⟩
          · simp only [L₀, hxv, Function.update_self]
            exact hX_smooth
          · have hx_lt : x.1.val < v := lt_of_le_of_ne hx_rng.2 (fun h => hxv (Fin.ext h))
            have hx_ge1 : 1 ≤ x.1.val := by omega
            simp only [L₀, Function.update_of_ne hxv]
            exact B.Lj_smooth x.1 hx_ge1 hx_lt
        cases x.2
        · exact ⟨⟨hsm, contDiffOn_const⟩, CVField.isPure_ofHol _⟩
        · exact ⟨⟨contDiffOn_const, hsm⟩, CVField.isPure_ofBar _⟩
      have hHolKill : ∀ Z ∈ Ls, Z.IsHol → ∀ z ∈ Set.univ, Z.apply (cplx B.r1) z = 0 := by
        intro Z hZ hZ_hol z hz
        rcases _root_.List.mem_map.mp hZ with ⟨x, hx, rfl⟩
        have hx_rng := hw_adm.1.2 x hx
        have hkill : (L₀ x.1).apply (cplx B.r1) z = 0 := by
          by_cases hxv : x.1 = ⟨v, hv⟩
          · simp only [L₀, hxv, Function.update_self]
            exact hX_sat.1 z hz
          · have hx_lt : x.1.val < v := lt_of_le_of_ne hx_rng.2 (fun h => hxv (Fin.ext h))
            simp only [L₀, Function.update_of_ne hxv]
            exact (B.bs2_a x.1 hx_rng.1 hx_lt).1 z hz
        cases hx2 : x.2
        · simpa [hx2, CVField.apply_ofHol] using hkill
        · simp only [hx2, ↓reduceIte] at hZ_hol ⊢
          have hbar0 : Function.update B.L ⟨v, hv⟩ X x.1 = 0 := hZ_hol
          rw [CVField.apply_ofBar, hbar0]
          simp [VField.applyBar_def]
      exact (bracketEqLevi isOpen_univ B.r1_def.smooth.cplx).2 Ls hPure hHolKill 0 (Set.mem_univ 0)
    have hboth : ∀ (w : Word n) (X : VField n),
        w.IsOrdered →
        w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
        X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
        evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 = 0 ∧
        evalListDdbar (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 = 0 := by
      intro w X hw_ord hw_adm hX_hom hX_sat
      let c := w.lowerWeightSum p ⟨v, hv⟩ Λ.toRealTuple +
        (w.countIdx ⟨v, hv⟩ : ℝ) / Λ.toRealTuple ⟨v, hv⟩
      rcases lt_trichotomy c 1 with hlt | heq | hgt
      · exact (step2 w X hw_adm hX_hom).2.1 hlt
      · have hddb : evalListDdbar (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 = 0 :=
          hWt1 w X hw_ord hw_adm heq hX_hom hX_sat
        exact ⟨(heq_all w X hw_adm hX_hom hX_sat).trans hddb, hddb⟩
      · have h0 := (step2 w X hw_adm hX_hom).2.2 hgt
        exact ⟨congrFun h0.1 0, congrFun h0.2 0⟩
    refine ⟨?_, ?_⟩
    · intro hv' w X hw_ord hw_adm hX_hom hX_sat
      exact (hboth w X hw_ord hw_adm hX_hom hX_sat).1
    · intro w X hw_ord hw_adm hX_hom hX_sat
      exact (hboth w X hw_ord hw_adm hX_hom hX_sat).2
  -- Step 4: All hypotheses of Theorem `thm61` hold, giving tail-freeness of `B.r k`.
  have step4 : ∀ k : Fin n, IsActiveSystemIdx p v k → IsTailFree v (B.r k) :=
    thm61 hv Λ hNV hStd B hHomog hNorm hPsh hComm step3.1
  exact ⟨step3, step4⟩

end Catlin.C84.W4
