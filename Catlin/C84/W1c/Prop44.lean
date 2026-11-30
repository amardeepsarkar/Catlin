import Mathlib
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.Truncation
import Catlin.C84.W1a.CStarAttained
import Catlin.C84.W1b.Prop36
import Catlin.C84.W1b.LetterWeights
import Catlin.C84.W1b.VclassCalculus
import Catlin.C84.W1c.HypT
import Catlin.C84.W1c.PiCalculus
import Catlin.C84.W1c.TruncIdentities
import Catlin.C84.W1c.TruncT
import Catlin.C84.W1c.HomogLift
import Catlin.C84.W1c.TruncPsh
import Catlin.C84.W1c.Prop43

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84

section Prop44Helpers

private theorem p44_recip_eq_inv_c {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    {k : Fin n} (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) :
    Λ.recip k = (B.c k)⁻¹ := by
  have hget := congrArg (fun T => WeightTuple.get T ⟨k.val, hkv⟩) hC
  rw [commutatorMultitypeV_get, commutatorEntry_of_between B k hk1 hkv,
    Weight.prefixTuple_get_of_lt Λ ⟨k.val, hkv⟩ k.isLt] at hget
  have hk_eq : (⟨k.val, k.isLt⟩ : Fin n) = k := Fin.ext rfl
  rw [hk_eq] at hget
  rw [Weight.recip_apply, ← hget, wtRecip_coe]

private theorem p44_countIdx_eq_zero_of_forall_ne {n : ℕ} {w : Word n} {j : Fin n}
    (hne : ∀ x ∈ w, x.1 ≠ j) : Word.countIdx w j = 0 := by
  induction w with
  | nil => rfl
  | cons a tail ih =>
    have ha : a.1 ≠ j := hne a (by simp)
    have htail : Word.countIdx tail j = 0 :=
      ih fun x hx => hne x (by simp [hx])
    simpa [Word.countIdx, ha] using htail

private theorem p44_exists_mem_of_one_le_countIdx {n : ℕ} {w : Word n} {k : Fin n}
    (hcnt : 1 ≤ Word.countIdx w k) : ∃ x ∈ w, x.1 = k := by
  by_contra hall
  have h0 : Word.countIdx w k = 0 :=
    p44_countIdx_eq_zero_of_forall_ne fun x hx hxk => hall ⟨x, hx, hxk⟩
  omega

private theorem p44_weightVal_cons {n : ℕ} (μ : Fin n → ℝ) (a : Fin n × Bool) (tail : Word n) :
    Word.weightVal μ (a :: tail) = μ a.1 + Word.weightVal μ tail := by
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
  unfold Word.weightVal
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp [Finset.sum_add_distrib]

private theorem p44_head_fst_eq {n : ℕ} {p : ℕ} {k : Fin n} {c : Fin n → ℝ}
    {a : Fin n × Bool} {tail : Word n}
    (hord : Word.IsOrdered (a :: tail)) (hadm : Word.IsAdmissible p k c (a :: tail)) :
    a.1 = k := by
  have ha_le : a.1.val ≤ k.val := (hadm.1.2 a (by simp)).2
  obtain ⟨x, hx, hxk⟩ := p44_exists_mem_of_one_le_countIdx hadm.2.1
  have hk_le : k.val ≤ a.1.val := by
    rcases _root_.List.mem_cons.mp hx with rfl | hxtail
    · rw [← hxk]
    · have hpair : ∀ j ∈ tail.map Prod.fst, a.1 ≥ j :=
        (_root_.List.pairwise_cons.mp hord).1
      have hge : a.1 ≥ x.1 := hpair x.1 (_root_.List.mem_map.mpr ⟨x, hxtail, rfl⟩)
      rw [← hxk]
      exact hge
  exact Fin.ext (by omega)

private theorem p44_weightVal_eq_lowerWeightSum_add {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    {k : Fin n} (hkv : k.val ≤ v) {w : Word n} (hadm : Word.IsAdmissible p k B.c w) :
    Word.weightVal Λ.recip w =
      Word.lowerWeightSum p k B.c w + (Word.countIdx w k : ℝ) * Λ.recip k := by
  have hterm : ∀ j : Fin n,
      (Word.countIdx w j : ℝ) * Λ.recip j =
        (if p + 1 ≤ j.val ∧ j.val < k.val then (Word.countIdx w j : ℝ) / B.c j else 0) +
          (if j = k then (Word.countIdx w k : ℝ) * Λ.recip k else 0) := by
    intro j
    by_cases hlt : p + 1 ≤ j.val ∧ j.val < k.val
    · have hjne : j ≠ k := fun h => by subst h; omega
      have hrec : Λ.recip j = (B.c j)⁻¹ :=
        p44_recip_eq_inv_c Λ B hC hlt.1 (Nat.lt_of_lt_of_le hlt.2 hkv)
      rw [ite_eq_left hlt, ite_eq_right hjne, hrec, div_eq_mul_inv, add_zero]
    · by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_right hlt, ite_eq_left rfl, zero_add]
      · have h0 : Word.countIdx w j = 0 := by
          refine p44_countIdx_eq_zero_of_forall_ne fun x hx hxj => ?_
          have hrange := hadm.1.2 x hx
          have hxval : x.1.val = j.val := congrArg Fin.val hxj
          have hjval_ne : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
          omega
        rw [ite_eq_right hlt, ite_eq_right hjk, h0, Nat.cast_zero, zero_mul, add_zero]
  unfold Word.weightVal Word.lowerWeightSum
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
  simp

/-- An admissible word whose `c(w)` equals `λ_k` has `Λ`-weight `1`. -/
private theorem p44_weightVal_eq_one_of_cVal {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    {k : Fin n} (hkv : k.val ≤ v) {w : Word n} (hadm : Word.IsAdmissible p k B.c w)
    (hcv : Λ.recip k = (w.cVal p k B.c)⁻¹) :
    Word.weightVal Λ.recip w = 1 := by
  rw [p44_weightVal_eq_lowerWeightSum_add Λ B hC hkv hadm, hcv, ← div_eq_mul_inv]
  exact Word.lowerWeightSum_add_div_cVal_eq_one hadm

/-- Conversely, an admissible word of `Λ`-weight `1` has `1/c(w) = 1/λ_k`. -/
private theorem p44_recip_eq_inv_cVal_of_weightVal {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    {k : Fin n} (hkv : k.val ≤ v) {w : Word n} (hadm : Word.IsAdmissible p k B.c w)
    (hwt : Word.weightVal Λ.recip w = 1) :
    Λ.recip k = (w.cVal p k B.c)⁻¹ := by
  have h1 := p44_weightVal_eq_lowerWeightSum_add Λ B hC hkv hadm
  have h2 := Word.lowerWeightSum_add_div_cVal_eq_one hadm
  have hcnt : (1 : ℝ) ≤ (w.countIdx k : ℝ) := by exact_mod_cast hadm.2.1
  have h3 : (w.countIdx k : ℝ) * Λ.recip k = (w.countIdx k : ℝ) * (w.cVal p k B.c)⁻¹ := by
    rw [← div_eq_mul_inv]
    linarith
  exact mul_left_cancel₀ (ne_of_gt (by linarith : (0 : ℝ) < (w.countIdx k : ℝ))) h3

private theorem p44_coe_eq_iff_recip {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite) (k : Fin n)
    (x : ℝ) : ((x : ℝ) : WithTop ℝ) = Λ k ↔ Λ.recip k = x⁻¹ := by
  rw [← Λ.coe_toRealTuple_of_ne_top (hfin k), WithTop.coe_inj]
  change x = (Λ.recip k)⁻¹ ↔ Λ.recip k = x⁻¹
  constructor
  · intro h
    rw [h, inv_inv]
  · intro h
    rw [h, inv_inv]

private theorem p44_isFullWord_of_admissible {n : ℕ} {p v : ℕ} {hv : v < n}
    {c : Fin n → ℝ} {w : Word n} (hadm : w.IsAdmissible p ⟨v, hv⟩ c) : w.IsFullWord v := by
  refine ⟨hadm.1.1, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hadm.1.2 x hx
  exact ⟨by omega, h2⟩

private theorem p44_contDiffOn_of_mem_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {w : ℝ}
    {X : VField n} (hX : X ∈ HclassVF10 μ w) : ContDiffOn ℝ ∞ X Set.univ := by
  refine (VField.contDiffOn_iff_coeff X Set.univ).mpr ?_
  intro k
  obtain ⟨P, _, hP_eq⟩ := hX k
  rw [hP_eq]
  exact (Poly.contDiff_toFn_real P).contDiffOn

private theorem p44_get_realize {n : ℕ} (X : Fin n → VField n) (w : Word n)
    (i : Fin (Word.realize X w).length) :
    (Word.realize X w).get i =
      let xb := w.get (i.cast (Word.length_realize X w))
      if xb.2 then CVField.ofBar (X xb.1) else CVField.ofHol (X xb.1) := by
  rw [_root_.List.get_eq_getElem]
  simp [Word.realize]
  rfl

private theorem p44_cplx_truncFunR_eq_toFn {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    (D : BoundaryData n) (k : Fin n) (hsm : SmoothNear (cplx (D.r k)) 0) :
    cplx ((truncation Λ D).r k) = Poly.toFn (truncPolyR Λ D k) := by
  have hre := ((C84.pi.calculus hfin).1.2.2.1 (Λ.recip k) hsm).2.1
  have hcplx : (cplx fun z => (cplx (D.r k) z).re) = cplx (D.r k) := by
    funext z
    simp [cplx]
  rw [hcplx] at hre
  have htr : cplx ((truncation Λ D).r k) =
      cplx fun z => (piFn Λ.recip (Λ.recip k) (cplx (D.r k)) z).re := by
    funext z
    simp [truncation_r, truncFunR, truncPolyR, piFn, cplx]
  change cplx ((truncation Λ D).r k) = piFn Λ.recip (Λ.recip k) (cplx (D.r k))
  exact htr.trans hre.symm

end Prop44Helpers

/-- [c84:prop:4.4] Truncation `B̃_v` of a boundary system `ℬ_v ∈ 𝒜_{p,n-v}(Λ)` with
`𝒞^v(ℬ_v) = (λ₁, …, λ_v)` (`Λ` finite, `Λ ∈ Γ_{n,v+1}` if `v ≤ n - 1`, `λ₁ = 1`, `λ_{2..p+1} = 2`,
`λ_i ≥ 3` for `i ≥ p + 2`) lies in `ℋ_{p,n-v}(Λ)` with `𝒞^v(B̃_v) = (λ₁, …, λ_v)`, preserves
`c*_{v+1} = λ_{v+1}`, has vanishing homogeneous ordered `(v + 1)`-admissible lists when
`c*_{v+1} > λ_{v+1}`, and makes `r̃₁` plurisubharmonic on `ℂⁿ` when `r₁` is Levi pseudoconvex
near `0`. -/
theorem prop44 {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (B : BoundarySystem n U 0 p v) (Λ : Weight n)
    (hfin : Λ.IsFinite)
    (hNV : v < n → Λ.InGammaNV (v + 1))
    (h1 : Λ ⟨0, B.hn⟩ = 1)
    (h2 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λ j = 2)
    (h3 : ∀ i : Fin n, p + 1 ≤ i.val → (3 : WithTop ℝ) ≤ Λ i)
    (hA : B ∈ AclassSystem U p v Λ)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v) :
    ∃ Btilde : BoundarySystem n Set.univ 0 p v,
      Btilde.toBoundaryData = truncation Λ B.toBoundaryData ∧
      Btilde ∈ HomogeneousSystem p v Λ ∧
      commutatorMultitypeV Btilde = Λ.prefixTuple v ∧
      (∀ hv : v < n,
        B.toBoundaryData.cStar U p v 0 = Λ ⟨v, hv⟩ →
        Btilde.toBoundaryData.cStar Set.univ p v 0 = Λ ⟨v, hv⟩) ∧
      (∀ hv : v < n,
        Λ ⟨v, hv⟩ < B.toBoundaryData.cStar U p v 0 →
        ∀ (w : Word n) (L' : VField n) {V : Set (Cn n)},
          w.IsOrdered →
          w.IsAdmissible p ⟨v, hv⟩ Btilde.c →
          IsHomogStepField Λ.recip ⟨v, hv⟩ L' →
          IsOpen V →
          (0 : Cn n) ∈ V →
          Btilde.toBoundaryData.SatisfiesTOn p v Btilde.hn V L' →
          evalListD (cplx Btilde.r1) (Word.realizeWith Btilde.L ⟨v, hv⟩ L' w) 0 = 0) ∧
      (LeviPscNear U B.r1 0 →
        IsPshOn Set.univ Btilde.r1 ∧
        IsDefiningFunction {z : Cn n | Btilde.r1 z < 0} Btilde.r1 ∧
        LeviPscOn Btilde.r1 Set.univ) := by
  classical
  -- The proof does not need `h2`; the weight facts it uses come from `HypT` / `HypW`.
  have _h2 := h2
  have hpv := B.hpv
  have hvn := B.hvn
  -- Setup: `(T_v)` and the truncation identities
  have hT : HypT Λ B := HypT.of_three_le_of_mem_aclassSystem hfin h3 hA
  have hW : HypW p Λ := hT.hypW
  obtain ⟨hTa, hTb, hTc, hTd, hTe, ⟨_, _, hdr, _, hrA⟩, hrank, hTh, _⟩ := truncIdentities hT
  obtain ⟨hP43a, hP43b⟩ := prop43 hT
  have hBc : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ((B.c k : ℝ) : WithTop ℝ) = Λ k := by
    intro k hk1 hkv
    rw [p44_coe_eq_iff_recip hfin]
    exact p44_recip_eq_inv_c Λ B hC hk1 hkv
  have hsm_r : ∀ k : Fin n,
      ContDiffOn ℝ ∞ ((truncation Λ B.toBoundaryData).r k) Set.univ := by
    intro k
    have heq : (truncation Λ B.toBoundaryData).r k =
        fun z => Complex.reCLM (Poly.toFn (truncPolyR Λ B.toBoundaryData k) z) := by
      funext z
      simp [truncation_r, truncFunR]
    rw [heq]
    exact (Complex.reCLM.contDiff.comp
      (Poly.contDiff_toFn (k := ∞) (truncPolyR Λ B.toBoundaryData k))).contDiffOn
  have hsm_L : ∀ j : Fin n,
      ContDiffOn ℝ ∞ ((truncation Λ B.toBoundaryData).L j) Set.univ := fun j =>
    p44_contDiffOn_of_mem_HclassVF10 (truncSpecialField_mem_HclassVF10 Λ B.toBoundaryData j)
  -- Step 1: `r̃₁` is a global defining function vanishing at `0` with Levi rank `p` there.
  have step1a : IsLocalDefining Set.univ ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩) :=
    ⟨isOpen_univ, hsm_r _, fun z _ => hdr z⟩
  have step1b : (truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩ 0 = 0 := by
    have hz : piFn Λ.recip (Λ.recip ⟨0, B.hn⟩) (cplx (B.r ⟨0, B.hn⟩)) 0 = 0 :=
      (C84.pi.calculus hfin).1.2.2.2.2.2.2.1 (s := Λ.recip ⟨0, B.hn⟩) (cplx (B.r ⟨0, B.hn⟩))
        (by rw [hW.recip_zero B.hn]; norm_num)
    change (Poly.toFn (truncPolyR Λ B.toBoundaryData ⟨0, B.hn⟩) 0).re = 0
    have hz' : Poly.toFn (truncPolyR Λ B.toBoundaryData ⟨0, B.hn⟩) 0 = 0 := hz
    rw [hz']
    simp
  -- Step 2: (BS1) for the truncation.
  have step2a : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → ∀ z ∈ (Set.univ : Set (Cn n)),
      ((truncation Λ B.toBoundaryData).L j).apply
        (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩)) z = 0 :=
    fun j hj1 hjp z _ => hTa j hj1 (by omega) z
  have step2b : IsUnit (Matrix.of fun (i j : Fin p) =>
      CVField.ddbar (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩))
        (CVField.ofHol ((truncation Λ B.toBoundaryData).L ⟨i.val + 1, by omega⟩))
        (CVField.ofBar ((truncation Λ B.toBoundaryData).L ⟨j.val + 1, by omega⟩)) 0).det := by
    have heq : (Matrix.of fun (i j : Fin p) =>
        CVField.ddbar (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩))
          (CVField.ofHol ((truncation Λ B.toBoundaryData).L ⟨i.val + 1, by omega⟩))
          (CVField.ofBar ((truncation Λ B.toBoundaryData).L ⟨j.val + 1, by omega⟩)) 0) =
        Matrix.of fun (i j : Fin p) =>
          CVField.ddbar (cplx (B.r ⟨0, B.hn⟩))
            (CVField.ofHol (B.L ⟨i.val + 1, by omega⟩))
            (CVField.ofBar (B.L ⟨j.val + 1, by omega⟩)) 0 := by
      ext i j
      simp only [Matrix.of_apply]
      exact hTe ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (Nat.le_add_left 1 _) i.isLt
        (Nat.le_add_left 1 _) j.isLt 0
    rw [heq]
    exact B.bs1_inv
  -- Identities of `𝒯_k(B̃_{k-1})` for `L̃_k`, and (BS2)(b),(d),(e) for every `k ≤ v`.
  have stepA : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (truncation Λ B.toBoundaryData).SatisfiesTOn p k.val B.hn Set.univ
        ((truncation Λ B.toBoundaryData).L k) :=
    fun k hk1 hkv => ⟨fun z _ => hTa k (by omega) hkv z,
      fun j hj1 hjp z _ => hTb k j hk1 hkv hj1 hjp z,
      fun k' hk'1 hk'k z _ => hTc k' k hk'1 hk'k hkv z⟩
  have stepB : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      3 ≤ ((truncation Λ B.toBoundaryData).w k).length ∧
      ((truncation Λ B.toBoundaryData).w k).IsOrdered ∧
      ((truncation Λ B.toBoundaryData).w k).IsAdmissible p k
        (truncation Λ B.toBoundaryData).c ∧
      ((truncation Λ B.toBoundaryData).w k).cVal p k (truncation Λ B.toBoundaryData).c =
        (truncation Λ B.toBoundaryData).c k ∧
      evalListD (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩))
        (Word.realize (truncation Λ B.toBoundaryData).L
          ((truncation Λ B.toBoundaryData).w k)) 0 ≠ 0 := by
    intro k hk1 hkv
    obtain ⟨h3w, hord, hadm, hcv, hne⟩ := B.bs2_b k hk1 hkv
    refine ⟨h3w, hord, hadm, hcv, ?_⟩
    have hwt : (B.w k).weightVal Λ.recip = 1 :=
      p44_weightVal_eq_one_of_cVal Λ B hC (le_of_lt hkv) hadm
        (by rw [hcv]; exact p44_recip_eq_inv_c Λ B hC hk1 hkv)
    have hrange : ∀ x ∈ B.w k, 1 ≤ x.1.val ∧ x.1.val < v := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hadm.1.2 x hx
      constructor <;> omega
    obtain ⟨-, hPeq⟩ := hP43b (B.w k) (by omega) hrange
    have heq := (hPeq hwt).2
    exact fun h => hne (heq.symm.trans h)
  have stepD : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ (Set.univ : Set (Cn n)),
      (truncation Λ B.toBoundaryData).r k z =
        realPartChoice ((truncation Λ B.toBoundaryData).useIm k)
          (evalListD (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩))
            (Word.realize (truncation Λ B.toBoundaryData).L
              ((truncation Λ B.toBoundaryData).w k).tail) z) := by
    intro k hk1 hkv z _
    obtain ⟨h3w, hord, hadm, hcv, _⟩ := B.bs2_b k hk1 hkv
    have hwt : (B.w k).weightVal Λ.recip = 1 :=
      p44_weightVal_eq_one_of_cVal Λ B hC (le_of_lt hkv) hadm
        (by rw [hcv]; exact p44_recip_eq_inv_c Λ B hC hk1 hkv)
    obtain ⟨a, tl, hw⟩ : ∃ a tl, B.w k = a :: tl := by
      cases h : B.w k with
      | nil => rw [h] at h3w; simp at h3w
      | cons a tl => exact ⟨a, tl, rfl⟩
    have ha : a.1 = k := p44_head_fst_eq (a := a) (tail := tl)
      (by rw [← hw]; exact hord) (by rw [← hw]; exact hadm)
    have hwt' : Word.weightVal Λ.recip tl = 1 - Λ.recip k := by
      have := hwt
      rw [hw, p44_weightVal_cons, ha] at this
      linarith
    have hlen' : 2 ≤ tl.length := by
      have := h3w
      rw [hw, _root_.List.length_cons] at this
      omega
    have hrange : ∀ x ∈ tl, 1 ≤ x.1.val ∧ x.1.val < v := by
      intro x hx
      have hx' : x ∈ B.w k := by
        rw [hw]
        exact _root_.List.mem_cons_of_mem a hx
      obtain ⟨hx1, hx2⟩ := hadm.1.2 x hx'
      constructor <;> omega
    have hH := hTh k tl hlen' hrange hwt'
    -- smoothness of `F = ℒ(w_k'; L) ∂r₁` near `0`
    have hFA : evalListD (cplx B.r1) (Word.realize B.L tl) ∈ Aclass Λ.recip
        (1 - ∑ i : Fin (Word.realize B.L tl).length,
          Λ.recip (tl.get (i.cast (Word.length_realize B.L tl))).1) := by
      refine ((Vclass.calculus Λ).1.2.2.2.2.2 1 (cplx B.r1) hT.r1_mem_one).1
        (Word.realize B.L tl)
        (fun i => Λ.recip (tl.get (i.cast (Word.length_realize B.L tl))).1)
        (by simpa using hlen') ?_
      intro i
      rw [p44_get_realize]
      have hmem : tl.get (i.cast (Word.length_realize B.L tl)) ∈ tl := _root_.List.get_mem _ _
      obtain ⟨hm1, hm2⟩ := hrange _ hmem
      have hLW := (letterWeights Λ B hT.hypWv).2 _ hm1 hm2
      dsimp only
      split
      · exact hLW.2
      · exact hLW.1
    have hFsm := hFA.1
    have hev : cplx (B.r k) =ᶠ[nhds 0]
        cplx fun z => realPartChoice (B.useIm k) (evalListD (cplx B.r1) (Word.realize B.L tl) z) := by
      filter_upwards [B.isOpen_ambient.mem_nhds B.hz₀] with z hz
      have h : B.r k z =
          realPartChoice (B.useIm k) (evalListD (cplx B.r1) (Word.realize B.L tl) z) := by
        rw [B.bs2_d k hk1 hkv z hz, hw]
        all_goals rfl
      show ((B.r k z : ℝ) : ℂ) =
        ((realPartChoice (B.useIm k) (evalListD (cplx B.r1) (Word.realize B.L tl) z) : ℝ) : ℂ)
      rw [h]
    have hpi : truncPolyR Λ B.toBoundaryData k = pi Λ.recip (Λ.recip k)
        (cplx fun z => realPartChoice (B.useIm k) (evalListD (cplx B.r1) (Word.realize B.L tl) z)) :=
      pi_congr_of_eventuallyEq Λ.recip (Λ.recip k) hev
    have hHz : piFn Λ.recip (Λ.recip k) (evalListD (cplx B.r1) (Word.realize B.L tl)) z =
        evalListD (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩))
          (Word.realize (truncation Λ B.toBoundaryData).L tl) z := congrFun hH z
    change (Poly.toFn (truncPolyR Λ B.toBoundaryData k) z).re = realPartChoice (B.useIm k)
      (evalListD (cplx ((truncation Λ B.toBoundaryData).r ⟨0, B.hn⟩))
        (Word.realize (truncation Λ B.toBoundaryData).L (B.w k).tail) z)
    rw [hw, _root_.List.tail_cons, ← hHz, hpi]
    obtain ⟨-, hre, him⟩ := (C84.pi.calculus hfin).1.2.2.1 (Λ.recip k) hFsm
    cases hb : B.useIm k
    · have h' := congrFun hre z
      simp only [realPartChoice_false]
      change (piFn Λ.recip (Λ.recip k)
        (cplx fun z => (evalListD (cplx B.r1) (Word.realize B.L tl) z).re) z).re = _
      rw [h']
      simp [cplx]
    · have h' := congrFun him z
      simp only [realPartChoice_true]
      change (piFn Λ.recip (Λ.recip k)
        (cplx fun z => (evalListD (cplx B.r1) (Word.realize B.L tl) z).im) z).re = _
      rw [h']
      simp [cplx]
  have stepE : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      ((truncation Λ B.toBoundaryData).L k).apply
        (cplx ((truncation Λ B.toBoundaryData).r k)) 0 ≠ 0 := by
    intro k hk1 hkv
    rw [(hTd k hk1 hkv).1 0]
    exact (hTd k hk1 hkv).2
  -- Step 3 (assembly): given (BS2)(c) below `j`, `B̃_j` is a boundary system on `ℂⁿ`.
  have mkSys : ∀ j : ℕ, p + 1 ≤ j → j ≤ v →
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < j →
        ((B.c k : ℝ) : WithTop ℝ) = (truncation Λ B.toBoundaryData).cStar Set.univ p k.val 0) →
      ∃ B' : BoundarySystem n Set.univ 0 p j,
        B'.toBoundaryData = truncation Λ B.toBoundaryData := by
    intro j hpj hjv hc
    exact ⟨{ toBoundaryData := truncation Λ B.toBoundaryData
             hn := B.hn
             hpv := hpj
             hvn := le_trans hjv B.hvn
             hz₀ := Set.mem_univ 0
             r1_def := step1a
             r1_zero := step1b
             rank_eq := hrank
             rk_smooth := fun k _ _ => hsm_r k
             Lj_smooth := fun j' _ _ => hsm_L j'
             ck_pos := fun k hk1 hkj => B.ck_pos k hk1 (by omega)
             bs1_tang := step2a
             bs1_inv := step2b
             bs2_a := fun k hk1 hkj => stepA k hk1 (by omega)
             bs2_b := fun k hk1 hkj => stepB k hk1 (by omega)
             bs2_c := hc
             bs2_d := fun k hk1 hkj => stepD k hk1 (by omega)
             bs2_e := fun k hk1 hkj => stepE k hk1 (by omega) }, rfl⟩
  -- Auxiliary: `r̃₁ ∈ 𝒜(1)` and `𝒞^j(B̃_j) = Λ^j` for systems with the truncated data.
  have hr1' : ∀ {j : ℕ} (B' : BoundarySystem n Set.univ 0 p j),
      B'.toBoundaryData = truncation Λ B.toBoundaryData → cplx B'.r1 ∈ Aclass Λ.recip 1 := by
    intro j B' hB'
    show cplx (B'.toBoundaryData.r ⟨0, B'.hn⟩) ∈ Aclass Λ.recip 1
    rw [hB']
    exact hrA
  have hCsame : ∀ {U' : Set (Cn n)} {j : ℕ} (B' : BoundarySystem n U' 0 p j), j ≤ v →
      B'.c = B.c → commutatorMultitypeV B' = Λ.prefixTuple j := by
    intro U' j B' hjv hc
    ext i
    have hi := i.isLt
    have hiv : i.val < v := lt_of_lt_of_le hi hjv
    have e1 : commutatorEntry B' i.val = commutatorEntry B i.val := by
      unfold commutatorEntry
      rw [hc]
      split_ifs <;> rfl
    have e3 := congrArg (fun T => WeightTuple.get T ⟨i.val, hiv⟩) hC
    change commutatorEntry B i.val = (if h : i.val < n then Λ ⟨i.val, h⟩ else ⊤) at e3
    change commutatorEntry B' i.val = (if h : i.val < n then Λ ⟨i.val, h⟩ else ⊤)
    rw [e1]
    exact e3
  -- Step 5: the upper bound `c*_{k}(B̃_{k-1}; 0) ≤ λ_k`, witnessed by `w_k` and `L̃_k`.
  have hupper : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (truncation Λ B.toBoundaryData).cStar Set.univ p k.val 0 ≤ Λ k := by
    intro k hk1 hkv
    obtain ⟨_, hord, hadm, hcv, _⟩ := B.bs2_b k hk1 hkv
    have hne := (stepB k hk1 hkv).2.2.2.2
    have e : Word.realizeWith (truncation Λ B.toBoundaryData).L ⟨k.val, k.isLt⟩
        ((truncation Λ B.toBoundaryData).L k) ((truncation Λ B.toBoundaryData).w k) =
        Word.realize (truncation Λ B.toBoundaryData).L ((truncation Λ B.toBoundaryData).w k) :=
      Word.realizeWith_self _ k _
    have hle := BoundaryData.cStar_le_of_witness (truncation Λ B.toBoundaryData) B.hn k.isLt
      (g := (⟨Set.univ, (truncation Λ B.toBoundaryData).L k, isOpen_univ, Set.mem_univ _,
        Set.Subset.rfl, hsm_L k⟩ : GermConvention n Set.univ 0))
      hord hadm (stepA k hk1 hkv) (fun h => hne (by rw [← e]; exact h))
    refine hle.trans (le_of_eq ?_)
    show ((Word.cVal p k B.c (B.w k) : ℝ) : WithTop ℝ) = Λ k
    rw [hcv]
    exact hBc k hk1 hkv
  -- Steps 3–6: induction on `j` for (BS2)(c) `c_k = c*_k(B̃_{k-1}; 0)`.
  have hInd : ∀ j : ℕ, p + 1 ≤ j → j ≤ v → ∀ k : Fin n, p + 1 ≤ k.val → k.val < j →
      ((B.c k : ℝ) : WithTop ℝ) = (truncation Λ B.toBoundaryData).cStar Set.univ p k.val 0 := by
    intro j hpj
    induction j, hpj using Nat.le_induction with
    | base =>
      intro _ k hk1 hk
      omega
    | succ j hpj ih =>
      intro hjv k hk1 hkj
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | heq
      · exact ih' k hk1 hlt
      · obtain ⟨B', hB'⟩ := mkSys j hpj (by omega) ih'
        have hjn : j < n := by omega
        -- Step 4: Proposition 3.6 for `B̃_j` gives `c*_{j+1}(B̃_j; 0) ≥ λ_{j+1}`.
        have hlow := (prop36 Λ B' hW (hr1' B' hB')
          (hCsame B' (by omega) ((congrArg BoundaryData.c hB').trans
            (truncation_c Λ B.toBoundaryData)))).2 hjn
        rw [hB'] at hlow
        obtain rfl : k = ⟨j, hjn⟩ := Fin.ext heq
        rw [hBc _ hk1 (show j < v by omega)]
        -- Step 6: combine with Step 5.
        exact le_antisymm hlow (hupper _ hk1 (show j < v by omega))
  -- Step 8: `B̃_v` itself.
  obtain ⟨Bt, hBt⟩ := mkSys v hpv le_rfl (hInd v hpv le_rfl)
  have hBtc : Bt.c = B.c :=
    (congrArg BoundaryData.c hBt).trans (truncation_c Λ B.toBoundaryData)
  have hBtL : Bt.L = truncSpecialField Λ B.toBoundaryData := congrArg BoundaryData.L hBt
  have hBtr : ∀ k : Fin n, Bt.r k = (truncation Λ B.toBoundaryData).r k := fun k =>
    congrFun (congrArg BoundaryData.r hBt) k
  have hr1Bt : cplx Bt.r1 ∈ Aclass Λ.recip 1 := hr1' Bt hBt
  have hCBt : commutatorMultitypeV Bt = Λ.prefixTuple v := hCsame Bt le_rfl hBtc
  have hP36 := prop36 Λ Bt hW hr1Bt hCBt
  refine ⟨Bt, hBt, ?_, hCBt, ?_, ?_, ?_⟩
  · -- Part A (1): homogeneity, `B̃_v ∈ ℋ_{p,n-v}(Λ)`.
    refine ⟨⟨hA.1, ?_, hP36.1⟩, ?_⟩
    · rw [hW.recip_zero Bt.hn]
      exact hr1Bt
    · refine hT.isHomogRelativeTo_of_toBoundaryData_eq_truncation hBt ?_ ?_
      · rw [hBtr]
        exact p44_cplx_truncFunR_eq_toFn hfin _ _ hT.r1_mem.1
      · intro k hk1 hkv
        rw [hBtr]
        exact p44_cplx_truncFunR_eq_toFn hfin _ _ (hT.rk_mem k hk1 hkv).1
  · -- Part B (2), Steps 9–10.
    intro hv hcs
    rw [hBt]
    have hlt : B.toBoundaryData.cStar U p v 0 < ⊤ := by
      rw [hcs]
      exact lt_top_iff_ne_top.mpr (hfin _)
    obtain ⟨w, g, hord, hadm, hsec, hne, hcv⟩ := ((cStarAttained B).1 hv).2.1 hlt
    have hrec : Λ.recip ⟨v, hv⟩ = (w.cVal p ⟨v, hv⟩ B.c)⁻¹ :=
      (p44_coe_eq_iff_recip hfin _ _).mp (hcv.trans hcs)
    have hwt : w.weightVal Λ.recip = 1 := p44_weightVal_eq_one_of_cVal Λ B hC le_rfl hadm hrec
    have hfull : w.IsFullWord v := p44_isFullWord_of_admissible hadm
    obtain ⟨_, hPeq⟩ := hP43a hv g w hsec hfull
    have heq := (hPeq hwt).2
    rw [truncWordList_of_lt Λ hv] at heq
    obtain ⟨hLhom, hLT, -, -⟩ := truncT hT hv (hNV hv) hsec
    have hup : (truncation Λ B.toBoundaryData).cStar Set.univ p v 0 ≤
        ((w.cVal p ⟨v, hv⟩ B.c : ℝ) : WithTop ℝ) :=
      BoundaryData.cStar_le_of_witness (truncation Λ B.toBoundaryData) B.hn hv
        (g := (⟨Set.univ, truncStepField Λ v g.field, isOpen_univ, Set.mem_univ _,
          Set.Subset.rfl, p44_contDiffOn_of_mem_HclassVF10 hLhom⟩ : GermConvention n Set.univ 0))
        hord hadm hLT (fun h => hne (heq.symm.trans h))
    have hlow := hP36.2 hv
    rw [hBt] at hlow
    exact le_antisymm (hup.trans (le_of_eq (hcv.trans hcs))) hlow
  · -- Part C (3), Steps 11–14.
    intro hv hgt w L' V hord hadm hL' hVo h0V hLT
    have hadm' : w.IsAdmissible p ⟨v, hv⟩ B.c := by
      rw [hBtc] at hadm
      exact hadm
    have hfull : w.IsFullWord v := p44_isFullWord_of_admissible hadm'
    have hLT' : (truncation Λ B.toBoundaryData).SatisfiesTOn p v B.hn V L' := by
      have h := hLT
      rw [hBt] at h
      exact h
    obtain ⟨g, hsec, hgL⟩ := homogLift hT hv (hNV hv) ⟨Bt, hBt⟩ hL' hVo h0V hLT'
    obtain ⟨hPne, hPeq⟩ := hP43a hv g w hsec hfull
    rw [truncWordList_of_lt Λ hv, hgL] at hPne hPeq
    have hgoal : evalListD (cplx Bt.r1) (Word.realizeWith Bt.L ⟨v, hv⟩ L' w) 0 =
        evalListD (cplx (truncFunR Λ B.toBoundaryData ⟨0, B.hn⟩))
          (Word.realizeWith (truncSpecialField Λ B.toBoundaryData) ⟨v, hv⟩ L' w) 0 := by
      rw [hBtL]
      show evalListD (cplx (Bt.r ⟨0, Bt.hn⟩)) _ 0 = _
      rw [hBtr]
      all_goals rfl
    rw [hgoal]
    by_cases hwt : w.weightVal Λ.recip = 1
    · rw [(hPeq hwt).2]
      by_contra hne
      have hle := BoundaryData.cStar_le_of_witness B.toBoundaryData B.hn hv hord hadm' hsec hne
      have hrec := p44_recip_eq_inv_cVal_of_weightVal Λ B hC le_rfl hadm' hwt
      have hcv : ((w.cVal p ⟨v, hv⟩ B.c : ℝ) : WithTop ℝ) = Λ ⟨v, hv⟩ :=
        (p44_coe_eq_iff_recip hfin _ _).mpr hrec
      rw [hcv] at hle
      exact absurd hgt (not_lt_of_ge hle)
    · exact hPne hwt
  · -- Part D (4), Step 15.
    intro hpsc
    obtain ⟨hpsh, hdef, hlevi⟩ := truncPsh B.hn hfin h1 (fun j hj => hT.two_le_of_one_le hj)
      (r₁ := B.r1) B.isOpen_ambient B.hz₀ B.r1_def.smooth B.r1_zero
      (B.r1_def.dr_ne 0 B.hz₀) hT.r1_mem_one hpsc
    have hBr : Bt.r1 = fun z => (piFn Λ.recip 1 (cplx B.r1) z).re := by
      funext z
      have h1' : Bt.r1 z = truncFunR Λ B.toBoundaryData ⟨0, B.hn⟩ z := by
        show Bt.r ⟨0, Bt.hn⟩ z = _
        rw [hBtr]
        all_goals rfl
      rw [h1', hT.truncFunR_zero_eq z]
    rw [hBr]
    exact ⟨hpsh, hdef, hlevi⟩

end Catlin.C84
