import Mathlib
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.LeviBlock
import Catlin.C84.W1c.HypT
import Catlin.C84.W1c.PiCalculus
import Catlin.C84.W1c.TruncIdentities
import Catlin.Cited.MatrixInverse
import Catlin.Standard.Polynomials.PolyDomain
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

section HomogUniqueHelpers

private theorem cplx_truncFunR_eq_toFn {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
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

private theorem dz_toFn_zero_of_weight_ne {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {m l : Fin n} {P : Poly (Fin n)} (hP : P ∈ Hclass Λ.recip (Λ.recip m))
    (hne : Λ l ≠ Λ m) :
    dz l (Poly.toFn P) 0 = 0 := by
  have hpderiv : MvPolynomial.pderiv (Sum.inl l) P ∈ Hclass Λ.recip (Λ.recip m - Λ.recip l) :=
    Poly.IsHomog.pderivZ hP l
  have hrecip_ne : Λ.recip m - Λ.recip l ≠ 0 := by
    intro hsub
    exact hne (wtRecip_inj (Λ.one_le l) (Λ.one_le m) (sub_eq_zero.mp hsub).symm)
  rw [Poly.dz_toFn]
  exact ((Aclass.basic Λ).2.2.2.2.1.2.2.2 hfin).2 _ hrecip_ne _ hpderiv

private theorem coeff_zero_of_weight_ne {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {i l : Fin n} {X : VField n} (hX : X ∈ HclassVF10 Λ.recip (Λ.recip i))
    (hne : Λ l ≠ Λ i) :
    X.coeff l 0 = 0 := by
  obtain ⟨P, hP, hP_eq⟩ := hX l
  have hrecip_ne : Λ.recip l - Λ.recip i ≠ 0 := by
    intro hsub
    exact hne (wtRecip_inj (Λ.one_le l) (Λ.one_le i) (sub_eq_zero.mp hsub))
  rw [hP_eq]
  exact ((Aclass.basic Λ).2.2.2.2.1.2.2.2 hfin).2 _ hrecip_ne P hP

private theorem smoothNear_of_mem_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {w : ℝ}
    {L : VField n} (hL : L ∈ HclassVF10 μ w) : SmoothNear L 0 := by
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ 0, (VField.contDiffOn_iff_coeff L Set.univ).mpr ?_⟩
  intro k
  obtain ⟨P, _, hP_eq⟩ := hL k
  rw [hP_eq]
  exact (Poly.contDiff_toFn_real P).contDiffOn

private theorem sum_threeBlock_eq {n p κ : ℕ} (hn : 0 < n) (hκp : p + 1 ≤ κ) (hκn : κ ≤ n)
    (g : Fin n → ℂ) (hvan : ∀ k : Fin n, κ ≤ k.val → g k = 0) :
    ∑ b : (Unit ⊕ Fin p) ⊕ Fin (κ - (p + 1)),
      g (Sum.elim (Sum.elim (fun _ => ⟨0, hn⟩) (fun j => ⟨j.val + 1, by omega⟩))
          (fun r => ⟨p + 1 + r.val, by omega⟩) b) =
      ∑ k : Fin n, g k := by
  let emb1 : Unit ⊕ Fin p → Fin n :=
    Sum.elim (fun _ => ⟨0, hn⟩) (fun j => ⟨j.val + 1, by omega⟩)
  let emb : (Unit ⊕ Fin p) ⊕ Fin (κ - (p + 1)) → Fin n :=
    Sum.elim emb1 (fun r => ⟨p + 1 + r.val, by omega⟩)
  have hemb_inj : Function.Injective emb := by
    rintro (⟨⟨⟩ | j₁⟩ | r₁) (⟨⟨⟩ | j₂⟩ | r₂) h <;>
      simp only [emb, emb1, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] at h
    · rfl
    · omega
    · omega
    · omega
    · exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let e : ((Unit ⊕ Fin p) ⊕ Fin (κ - (p + 1))) ↪ Fin n := ⟨emb, hemb_inj⟩
  change ∑ b, g (e b) = ∑ k : Fin n, g k
  rw [← Finset.sum_map Finset.univ e]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hvan k ?_
  by_contra hlt
  apply hk
  rw [Finset.mem_map]
  by_cases hk0 : k.val = 0
  · exact ⟨Sum.inl (Sum.inl ()), Finset.mem_univ _, Fin.ext hk0.symm⟩
  · by_cases hkp : k.val ≤ p
    · exact ⟨Sum.inl (Sum.inr ⟨k.val - 1, by omega⟩), Finset.mem_univ _,
        Fin.ext (by dsimp [e, emb, emb1]; omega)⟩
    · exact ⟨Sum.inr ⟨k.val - (p + 1), by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [e, emb]; omega)⟩

private theorem sum_leviRange_eq {n p : ℕ} (hp : p + 1 ≤ n) (g : Fin n → ℂ)
    (h0 : g ⟨0, Nat.zero_lt_of_lt hp⟩ = 0)
    (hge : ∀ q : Fin n, p + 1 ≤ q.val → g q = 0) :
    ∑ q : Fin n, g q = ∑ j : Fin p, g ⟨j.val + 1, by omega⟩ := by
  let emb : Fin p ↪ Fin n :=
    ⟨fun j => ⟨j.val + 1, by omega⟩, fun a b h => Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩
  change ∑ q : Fin n, g q = ∑ j : Fin p, g (emb j)
  rw [← Finset.sum_map Finset.univ emb]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
  by_cases hq0 : q.val = 0
  · have hq_eq : q = ⟨0, Nat.zero_lt_of_lt hp⟩ := Fin.ext hq0
    rw [hq_eq]
    exact h0
  · by_cases hqp : q.val ≤ p
    · exfalso
      apply hq
      rw [Finset.mem_map]
      exact ⟨⟨q.val - 1, by omega⟩, Finset.mem_univ _,
        Fin.ext (by change (q.val - 1) + 1 = q.val; omega)⟩
    · exact hge q (by omega)

private theorem sum_higherRange_eq {n p κ : ℕ} (hκp : p + 1 ≤ κ) (hκn : κ ≤ n)
    (g : Fin n → ℂ)
    (hle : ∀ l : Fin n, l.val ≤ p → g l = 0)
    (hge : ∀ l : Fin n, κ ≤ l.val → g l = 0) :
    ∑ l : Fin n, g l = ∑ r : Fin (κ - (p + 1)), g ⟨p + 1 + r.val, by omega⟩ := by
  let emb : Fin (κ - (p + 1)) ↪ Fin n :=
    ⟨fun r => ⟨p + 1 + r.val, by omega⟩, fun a b h => Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩
  change ∑ l : Fin n, g l = ∑ r : Fin (κ - (p + 1)), g (emb r)
  rw [← Finset.sum_map Finset.univ emb]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
  by_cases hlp : l.val ≤ p
  · exact hle l hlp
  · by_cases hlκ : l.val < κ
    · exfalso
      apply hl
      rw [Finset.mem_map]
      exact ⟨⟨l.val - (p + 1), by omega⟩, Finset.mem_univ _,
        Fin.ext (by change p + 1 + (l.val - (p + 1)) = l.val; omega)⟩
    · exact hge l (by omega)

private theorem trunc_leviBlock {n : ℕ} {U : Set (Cn n)} {p v : ℕ} {Λ : Weight n}
    {B : BoundarySystem n U 0 p v} (hT : HypT Λ B) :
    let Dtilde : BoundaryData n := truncation Λ B.toBoundaryData
    let r1Tilde : Cn n → ℝ := Dtilde.r ⟨0, B.hn⟩
    let idxP : Fin p → Fin n := fun m => ⟨m.val + 1, by have := hT.hp; omega⟩
    let Htilde : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun m q => dz (idxP m) (dzbar (idxP q) (cplx r1Tilde)) 0
    let Btilde : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun m j => (Dtilde.L (idxP j)).coeff (idxP m) 0
    (∀ m q : Fin n, 1 ≤ m.val → 1 ≤ q.val → (p + 1 ≤ m.val ∨ p + 1 ≤ q.val) →
      dz m (dzbar q (cplx r1Tilde)) 0 = 0) ∧
    IsUnit (Htilde * Btilde.map (starRingEnd ℂ)) := by
  intro Dtilde r1Tilde idxP Htilde Btilde
  have hTI := truncIdentities hT
  have hr1A : cplx r1Tilde ∈ Aclass Λ.recip 1 := hTI.2.2.2.2.2.1.2.2.2.2
  have hr10 : r1Tilde 0 = 0 := by
    have h0 : cplx r1Tilde 0 = 0 := Aclass.eval_zero_eq_zero zero_lt_one hr1A
    simpa [cplx] using congrArg Complex.re h0
  have hdr1 : fderiv ℝ r1Tilde 0 ≠ 0 := hTI.2.2.2.2.2.1.2.2.1 0
  let Lt : Fin p → VField n := fun j => Dtilde.L (idxP j)
  have hLt_sm : ∀ j : Fin p, SmoothNear (Lt j) 0 := fun j =>
    smoothNear_of_mem_HclassVF10
      (truncSpecialField_mem_HclassVF10 Λ B.toBoundaryData (idxP j))
  have hLt_tang : ∀ j : Fin p, (Lt j).apply (cplx r1Tilde) =ᶠ[nhds 0] 0 := fun j =>
    Filter.Eventually.of_forall fun z =>
      hTI.1 (idxP j) (Nat.le_add_left 1 j.val)
        (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt j.isLt) B.hpv) z
  have hGt_eq : (Matrix.of fun a b : Fin p =>
      CVField.ddbar (cplx r1Tilde) (CVField.ofHol (Lt a)) (CVField.ofBar (Lt b)) 0) =
      Matrix.of fun a b : Fin p =>
        CVField.ddbar (cplx B.r1)
          (CVField.ofHol (B.L (idxP a)))
          (CVField.ofBar (B.L (idxP b))) 0 := by
    ext a b
    exact hTI.2.2.2.2.1 (idxP a) (idxP b)
      (Nat.le_add_left 1 a.val) (Nat.succ_le_of_lt a.isLt)
      (Nat.le_add_left 1 b.val) (Nat.succ_le_of_lt b.isLt) 0
  have hGt : IsUnit (Matrix.of fun a b : Fin p =>
      CVField.ddbar (cplx r1Tilde) (CVField.ofHol (Lt a)) (CVField.ofBar (Lt b)) 0) := by
    rw [hGt_eq]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr B.bs1_inv
  have hLB := leviBlock Λ hT.hypW r1Tilde hr1A hr10 hdr1 Lt hLt_sm hLt_tang hGt
  exact ⟨hLB.2.1, hLB.2.2.2.1.2⟩

end HomogUniqueHelpers

/-- [c84:aux:W1-homog-unique] Under `(T_v)`, `v ≤ n - 1`, and `Λ ∈ Γ_{n,v+1}`, any `(1,0)` field
`D ∈ ℋ^{\mathrm{vf}}(1/λ_{v+1}; Λ)` satisfying the identities of `𝒯_{v+1}(B̃_v)` near `0` with
`D(0) = 0` vanishes identically on `ℂⁿ`. -/
theorem homogUnique {n : ℕ} {U : Set (Cn n)} {p v : ℕ} {Λ : Weight n}
    {B : BoundarySystem n U 0 p v} (hT : HypT Λ B) (hv : v < n)
    (hNV : Λ.InGammaNV (v + 1)) {D : VField n}
    (hD_hom : D ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩))
    {V : Set (Cn n)} (hV_open : IsOpen V) (h0V : (0 : Cn n) ∈ V)
    (hD_T : (truncation Λ B.toBoundaryData).SatisfiesTOn p v B.hn V D)
    (hD0 : D 0 = 0) :
    D = 0 := by
  classical
  let vIdx : Fin n := ⟨v, hv⟩
  let Dtilde : BoundaryData n := truncation Λ B.toBoundaryData
  let r1Tilde : Cn n → ℝ := Dtilde.r ⟨0, B.hn⟩
  let c : ℂ := dz ⟨0, B.hn⟩ (cplx B.r1) 0
  let dPoly : Fin n → Poly (Fin n) := fun k => (hD_hom k).choose
  -- Step 1: Let d_k ∈ ℋ(1/λ_k - 1/λ_{v+1}); if λ_k = λ_{v+1} then d_k ∈ ℋ(0) = ℂ, so d_k = d_k(0) = 0
  have step1 :
      (∀ k : Fin n, dPoly k ∈ Hclass Λ.recip (Λ.recip k - Λ.recip vIdx) ∧
        D.coeff k = Poly.toFn (dPoly k)) ∧
      (∀ k : Fin n, Λ k = Λ vIdx → D.coeff k = 0) := by
    refine ⟨fun k => (hD_hom k).choose_spec, fun k hk_eq => ?_⟩
    have hrecip0 : Λ.recip k - Λ.recip vIdx = 0 := by
      simp [Weight.recip, hk_eq]
    have hp0 : dPoly k ∈ Hclass Λ.recip 0 := by
      rw [← hrecip0]
      exact (hD_hom k).choose_spec.1
    rw [((Aclass.basic Λ).2.2.2.2.1.2.2.2 hT.isFinite).1] at hp0
    obtain ⟨a, ha⟩ := hp0
    have hd_eq : D.coeff k = Poly.toFn (MvPolynomial.C a) :=
      (hD_hom k).choose_spec.2.trans (congrArg Poly.toFn ha.symm)
    have ha0 : a = 0 := by
      have h0 : D.coeff k 0 = 0 := by
        change D 0 k = 0
        rw [hD0]
        simp
      have hC0 : D.coeff k 0 = a := by
        rw [hd_eq, Poly.toFn_C]
      exact hC0.symm.trans h0
    funext z
    rw [hd_eq, ha0, Poly.toFn_C]
    rfl
  -- Step 2: κ := max{k : λ_k < λ_{v+1}} satisfies p + 1 ≤ κ ≤ v, and D vanishes in coordinates ≥ κ
  let S_lt : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => Λ k < Λ vIdx)
  have hi0_mem : (⟨0, B.hn⟩ : Fin n) ∈ S_lt :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.lt_step_of_le_p hv (Nat.zero_le p)⟩
  let kmax : Fin n := S_lt.max' ⟨⟨0, B.hn⟩, hi0_mem⟩
  let κ : ℕ := kmax.val + 1
  have step2 :
      p + 1 ≤ κ ∧ κ ≤ v ∧
      (∀ k : Fin n, k.val < κ ↔ Λ k < Λ vIdx) ∧
      (∀ k : Fin n, κ ≤ k.val → Λ k = Λ vIdx) ∧
      (∀ k : Fin n, κ ≤ k.val → D.coeff k = 0) := by
    have hkmax_lt : Λ kmax < Λ vIdx :=
      (Finset.mem_filter.mp (Finset.max'_mem S_lt ⟨⟨0, B.hn⟩, hi0_mem⟩)).2
    have hp_mem : (⟨p, by have := B.hpv; omega⟩ : Fin n) ∈ S_lt :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.lt_step_of_le_p hv le_rfl⟩
    have hp_le : p ≤ kmax.val := Fin.le_def.mp (Finset.le_max' S_lt _ hp_mem)
    have hkmax_lt_v : kmax.val < v := by
      by_contra hge
      have heq : Λ kmax = Λ vIdx := hT.eq_step_of_ge_of_inGammaNV hv hNV (by omega)
      exact absurd heq (ne_of_lt hkmax_lt)
    have hiff : ∀ k : Fin n, k.val < κ ↔ Λ k < Λ vIdx := by
      intro k
      constructor
      · intro hk
        have hle : k ≤ kmax := Fin.le_def.mpr (Nat.le_of_lt_succ hk)
        exact lt_of_le_of_lt (Λ.mono hle) hkmax_lt
      · intro hlt
        have hk_mem : k ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle : k.val ≤ kmax.val := Fin.le_def.mp (Finset.le_max' S_lt k hk_mem)
        omega
    have heq_step : ∀ k : Fin n, κ ≤ k.val → Λ k = Λ vIdx := by
      intro k hk
      have hnot_lt : ¬ Λ k < Λ vIdx := fun hlt => by
        have := (hiff k).mpr hlt
        omega
      exact eq_of_le_of_not_lt (hT.le_step_of_inGammaNV hv hNV k) hnot_lt
    exact ⟨by omega, by omega, hiff, heq_step, fun k hk => step1.2 k (heq_step k hk)⟩
  have hκp : p + 1 ≤ κ := step2.1
  have hκv : κ ≤ v := step2.2.1
  let ι₁ := Unit ⊕ Fin p
  let ι := ι₁ ⊕ Fin (κ - (p + 1))
  let idx0 : Fin n := ⟨0, B.hn⟩
  let idxP : Fin p → Fin n := fun j => ⟨j.val + 1, by omega⟩
  let idxR : Fin (κ - (p + 1)) → Fin n := fun r => ⟨p + 1 + r.val, by omega⟩
  let emb1 : ι₁ → Fin n := Sum.elim (fun _ => idx0) idxP
  let emb : ι → Fin n := Sum.elim emb1 idxR
  let dVec : Cn n → ι → ℂ := fun z b => D.coeff (emb b) z
  let G : Cn n → Matrix ι ι ℂ := fun z => Matrix.of fun row col =>
    match row with
    | Sum.inl (Sum.inl _) => dz (emb col) (cplx r1Tilde) z
    | Sum.inl (Sum.inr j) =>
        ∑ q : Fin n, dz (emb col) (dzbar q (cplx r1Tilde)) z *
          conj ((Dtilde.L (idxP j)).coeff q z)
    | Sum.inr r => dz (emb col) (cplx (Dtilde.r (idxR r))) z
  let rPoly : Fin n → Poly (Fin n) := truncPolyR Λ B.toBoundaryData
  let LPoly : Fin n → Fin n → Poly (Fin n) := fun m q =>
    pi Λ.recip (Λ.recip q - Λ.recip m) ((B.L m).coeff q)
  let Gpoly : Matrix ι ι (Poly (Fin n)) := Matrix.of fun row col =>
    match row with
    | Sum.inl (Sum.inl _) => MvPolynomial.pderiv (Sum.inl (emb col)) (rPoly idx0)
    | Sum.inl (Sum.inr j) =>
        ∑ q : Fin n,
          MvPolynomial.pderiv (Sum.inl (emb col))
            (MvPolynomial.pderiv (Sum.inr q) (rPoly idx0)) *
          Poly.conjPoly (LPoly (idxP j) q)
    | Sum.inr r => MvPolynomial.pderiv (Sum.inl (emb col)) (rPoly (idxR r))
  have hr1T_eq : cplx r1Tilde = Poly.toFn (rPoly idx0) :=
    cplx_truncFunR_eq_toFn hT.isFinite B.toBoundaryData idx0 hT.r1_mem.1
  have hrkT_eq : ∀ r : Fin (κ - (p + 1)),
      cplx (Dtilde.r (idxR r)) = Poly.toFn (rPoly (idxR r)) :=
    fun r => cplx_truncFunR_eq_toFn hT.isFinite B.toBoundaryData (idxR r)
      (hT.rk_mem (idxR r) (by dsimp [idxR]; omega) (by dsimp [idxR]; omega)).1
  -- Step 3: Polynomial linear system G(z) d(z) = 0 on V from the κ identities of 𝒯_{v+1}(B̃_v)
  have step3 :
      (∀ z : Cn n, ∀ row col : ι, G z row col = Poly.toFn (Gpoly row col) z) ∧
      (∀ z ∈ V, (G z).mulVec (dVec z) = 0) := by
    refine ⟨?_, ?_⟩
    · intro z row col
      rcases row with (⟨⟨⟩ | j⟩) | r
      · dsimp only [G, Gpoly, Matrix.of_apply]
        rw [hr1T_eq, Poly.dz_toFn]
      · dsimp only [G, Gpoly, Matrix.of_apply]
        rw [Poly.toFn_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Poly.toFn_mul, Poly.toFn_conjPoly, hr1T_eq, Poly.dzbar_toFn, Poly.dz_toFn]
        rfl
      · dsimp only [G, Gpoly, Matrix.of_apply]
        rw [hrkT_eq r, Poly.dz_toFn]
    · intro z hz
      funext row
      change ∑ col : ι, G z row col * dVec z col = 0
      rcases row with (⟨⟨⟩ | j⟩) | r
      · have hsum := sum_threeBlock_eq B.hn hκp (hκv.trans B.hvn)
          (fun k => dz k (cplx r1Tilde) z * D.coeff k z)
          (fun k hk => by
            have h0 : D.coeff k z = 0 := congrFun (step2.2.2.2.2 k hk) z
            rw [h0, mul_zero])
        dsimp only [G, dVec, emb, emb1, idx0, idxP, idxR, Matrix.of_apply]
        rw [hsum]
        have happly : (∑ k : Fin n, dz k (cplx r1Tilde) z * D.coeff k z) =
            D.apply (cplx r1Tilde) z := by
          rw [VField.apply_def]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [happly]
        exact hD_T.1 z hz
      · have hsum := sum_threeBlock_eq B.hn hκp (hκv.trans B.hvn)
          (fun k => (∑ q : Fin n, dz k (dzbar q (cplx r1Tilde)) z *
            conj ((Dtilde.L (idxP j)).coeff q z)) * D.coeff k z)
          (fun k hk => by
            have h0 : D.coeff k z = 0 := congrFun (step2.2.2.2.2 k hk) z
            rw [h0, mul_zero])
        dsimp only [G, dVec, emb, emb1, idx0, idxP, idxR, Matrix.of_apply]
        rw [hsum]
        have hddbar : (∑ k : Fin n, (∑ q : Fin n, dz k (dzbar q (cplx r1Tilde)) z *
            conj ((Dtilde.L (idxP j)).coeff q z)) * D.coeff k z) =
            CVField.ddbar (cplx r1Tilde) (CVField.ofHol D)
              (CVField.ofBar (Dtilde.L (idxP j))) z := by
          rw [CVField.ddbar_ofHol_ofBar, leviAt_def]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp only [VField.coeff]
          ring
        rw [hddbar]
        exact hD_T.2.1 (idxP j) (by dsimp [idxP]; omega) (by dsimp [idxP]; omega) z hz
      · have hsum := sum_threeBlock_eq B.hn hκp (hκv.trans B.hvn)
          (fun k => dz k (cplx (Dtilde.r (idxR r))) z * D.coeff k z)
          (fun k hk => by
            have h0 : D.coeff k z = 0 := congrFun (step2.2.2.2.2 k hk) z
            rw [h0, mul_zero])
        dsimp only [G, dVec, emb, emb1, idx0, idxP, idxR, Matrix.of_apply]
        rw [hsum]
        have happly : (∑ k : Fin n, dz k (cplx (Dtilde.r (idxR r))) z * D.coeff k z) =
            D.apply (cplx (Dtilde.r (idxR r))) z := by
          rw [VField.apply_def]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [happly]
        exact hD_T.2.2 (idxR r) (by dsimp [idxR]; omega) (by dsimp [idxR]; omega) z hz
  -- Step 4: Block form of G(0) with blocks c, (H̃ conj(B̃))ᵀ, and R
  let Htilde : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.of fun m q => dz (idxP m) (dzbar (idxP q) (cplx r1Tilde)) 0
  let Btilde : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.of fun m j => (Dtilde.L (idxP j)).coeff (idxP m) 0
  let R : Matrix (Fin (κ - (p + 1))) (Fin (κ - (p + 1))) ℂ :=
    Matrix.of fun r s => dz (idxR s) (cplx (Dtilde.r (idxR r))) 0
  let cMat : Matrix Unit Unit ℂ := Matrix.of fun _ _ => c
  let starBlock : Matrix (Fin p) Unit ℂ :=
    Matrix.of fun j _ => G 0 (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl ()))
  let A₁ : Matrix ι₁ ι₁ ℂ :=
    Matrix.fromBlocks cMat 0 starBlock (Htilde * Btilde.map (starRingEnd ℂ)).transpose
  have step4 : G 0 = Matrix.fromBlocks A₁ 0 0 R := by
    have hdz_i0 : dz idx0 (cplx r1Tilde) 0 = c := by
      have hpi : cplx r1Tilde = piFn Λ.recip 1 (cplx B.r1) := by
        rw [hr1T_eq]
        dsimp only [rPoly, truncPolyR, piFn]
        rw [hT.hypW.recip_zero B.hn]
        rfl
      have hcalc := congrFun (((C84.pi.calculus hT.isFinite).2.1 1 hT.r1_mem_one.1 idx0).1) 0
      rw [← hpi, hT.hypW.recip_zero B.hn, sub_self] at hcalc
      have h0wt := (C84.pi.calculus hT.isFinite).1.2.2.2.2.2.1 (dz idx0 (cplx B.r1))
      exact hcalc.trans (by simp [piFn, h0wt, c, idx0])
    have hLevi_row : ∀ (j : Fin p) (col : ι),
        G 0 (Sum.inl (Sum.inr j)) col =
          ∑ q : Fin p, dz (emb col) (dzbar (idxP q) (cplx r1Tilde)) 0 *
            conj ((Dtilde.L (idxP j)).coeff (idxP q) 0) := by
      intro j col
      have hLj_H : Dtilde.L (idxP j) ∈ HclassVF10 Λ.recip (Λ.recip (idxP j)) :=
        truncSpecialField_mem_HclassVF10 Λ B.toBoundaryData (idxP j)
      dsimp only [G, Matrix.of_apply]
      refine sum_leviRange_eq hT.hp _ ?_ ?_
      · have hne : Λ ⟨0, Nat.zero_lt_of_lt hT.hp⟩ ≠ Λ (idxP j) :=
          ne_of_lt (hT.hypW.lt_of_zero_of_one_le rfl (Nat.le_add_left 1 j.val))
        rw [coeff_zero_of_weight_ne hT.isFinite hLj_H hne, map_zero, mul_zero]
      · intro q hq
        have hne : Λ q ≠ Λ (idxP j) :=
          ne_of_gt (hT.hypW.lt_of_le_p_of_ge (Nat.succ_le_of_lt j.isLt) hq)
        rw [coeff_zero_of_weight_ne hT.isFinite hLj_H hne, map_zero, mul_zero]
    ext row col
    rcases row with (⟨⟨⟩ | j⟩) | r <;> rcases col with (⟨⟨⟩ | m⟩) | s
    · dsimp only [G, A₁, cMat, emb, emb1, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Sum.elim_inl]
      exact hdz_i0
    · dsimp only [G, A₁, emb, emb1, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr]
      rw [hr1T_eq]
      exact dz_toFn_zero_of_weight_ne hT.isFinite (truncPolyR_mem_Hclass Λ B.toBoundaryData idx0)
        (ne_of_gt (hT.hypW.lt_of_zero_of_one_le rfl (Nat.le_add_left 1 m.val)))
    · dsimp only [G, emb, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Sum.elim_inr]
      rw [hr1T_eq]
      exact dz_toFn_zero_of_weight_ne hT.isFinite (truncPolyR_mem_Hclass Λ B.toBoundaryData idx0)
        (ne_of_gt (hT.hypW.lt_of_zero_of_one_le rfl (by dsimp [idxR]; omega)))
    · rfl
    · rw [hLevi_row j (Sum.inl (Sum.inr m))]
      simp only [A₁, Htilde, Btilde, emb, emb1, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [hLevi_row j (Sum.inr s)]
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, emb, Sum.elim_inr]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [(trunc_leviBlock hT).1 (idxR s) (idxP q) (by dsimp [idxR]; omega)
        (by dsimp [idxP]; omega) (Or.inl (by dsimp [idxR]; omega)), zero_mul]
    · dsimp only [G, emb, emb1, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Sum.elim_inl]
      rw [hrkT_eq r]
      exact dz_toFn_zero_of_weight_ne hT.isFinite
        (truncPolyR_mem_Hclass Λ B.toBoundaryData (idxR r))
        (ne_of_lt (hT.hypW.lt_of_le_p_of_ge (Nat.zero_le p) (by dsimp [idxR]; omega)))
    · dsimp only [G, emb, emb1, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Sum.elim_inl, Sum.elim_inr]
      rw [hrkT_eq r]
      exact dz_toFn_zero_of_weight_ne hT.isFinite
        (truncPolyR_mem_Hclass Λ B.toBoundaryData (idxR r))
        (ne_of_lt (hT.hypW.lt_of_le_p_of_ge (Nat.succ_le_of_lt m.isLt) (by dsimp [idxR]; omega)))
    · rfl
  -- Step 5: H̃ conj(B̃) is invertible
  have step5 : IsUnit (Htilde * Btilde.map (starRingEnd ℂ)) :=
    (trunc_leviBlock hT).2
  -- Step 6: R is invertible via P = U Rᵀ upper triangular with nonzero diagonal
  have step6 : IsUnit R := by
    have hTI := truncIdentities hT
    let Pmat : Matrix (Fin (κ - (p + 1))) (Fin (κ - (p + 1))) ℂ :=
      Matrix.of fun i m => (Dtilde.L (idxR i)).apply (cplx (Dtilde.r (idxR m))) 0
    let Umat : Matrix (Fin (κ - (p + 1))) (Fin (κ - (p + 1))) ℂ :=
      Matrix.of fun i s => (Dtilde.L (idxR i)).coeff (idxR s) 0
    have hP_eq : Pmat = Umat * R.transpose := by
      ext i m
      dsimp only [Pmat, Umat, R, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [VField.apply_def]
      have hLi_H : Dtilde.L (idxR i) ∈ HclassVF10 Λ.recip (Λ.recip (idxR i)) :=
        truncSpecialField_mem_HclassVF10 Λ B.toBoundaryData (idxR i)
      have hLi_lt : Λ (idxR i) < Λ vIdx := (step2.2.2.1 (idxR i)).mp (by dsimp [idxR]; omega)
      refine sum_higherRange_eq hκp (hκv.trans B.hvn)
        (fun l => Dtilde.L (idxR i) 0 l * dz l (cplx (Dtilde.r (idxR m))) 0) ?_ ?_
      · intro l hlp
        have hne : Λ l ≠ Λ (idxR i) :=
          ne_of_lt (hT.hypW.lt_of_le_p_of_ge hlp (by dsimp [idxR]; omega))
        have h0 : (Dtilde.L (idxR i)).coeff l 0 = 0 :=
          coeff_zero_of_weight_ne hT.isFinite hLi_H hne
        change (Dtilde.L (idxR i)).coeff l 0 * _ = 0
        rw [h0, zero_mul]
      · intro l hlκ
        have hl_eq : Λ l = Λ vIdx := step2.2.2.2.1 l hlκ
        have hne : Λ l ≠ Λ (idxR i) := by
          rw [hl_eq]
          exact ne_of_gt hLi_lt
        have h0 : (Dtilde.L (idxR i)).coeff l 0 = 0 :=
          coeff_zero_of_weight_ne hT.isFinite hLi_H hne
        change (Dtilde.L (idxR i)).coeff l 0 * _ = 0
        rw [h0, zero_mul]
    have hP_tri : Pmat.IsUpperTriangular := by
      intro i m hmi
      have hlt : (idxR m).val < (idxR i).val := by
        have : m.val < i.val := hmi
        dsimp [idxR]
        omega
      exact hTI.2.2.1 (idxR m) (idxR i) (by dsimp [idxR]; omega) hlt (by dsimp [idxR]; omega) 0
    have hP_diag : ∀ i : Fin (κ - (p + 1)), Pmat i i ≠ 0 := by
      intro i
      have hd := hTI.2.2.2.1 (idxR i) (by dsimp [idxR]; omega) (by dsimp [idxR]; omega)
      dsimp only [Pmat, Matrix.of_apply]
      rw [hd.1 0]
      exact hd.2
    have hP_det : Pmat.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hP_tri]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hP_diag i
    have hR_det : R.det ≠ 0 := by
      rw [hP_eq, Matrix.det_mul, Matrix.det_transpose] at hP_det
      exact right_ne_zero_of_mul hP_det
    exact (Catlin.Cited.matrix_isUnit_iff_det_ne_zero R).mpr hR_det
  -- Step 7: det G(0) ≠ 0, so G is invertible near 0, d = 0 near 0, and polynomial d ≡ 0
  have step7 : ∀ b : ι, D.coeff (emb b) = 0 := by
    have hc_ne : c ≠ 0 := (truncIdentities hT).2.2.2.2.2.1.1
    have hHB_det : (Htilde * Btilde.map (starRingEnd ℂ)).det ≠ 0 :=
      (Catlin.Cited.matrix_isUnit_iff_det_ne_zero _).mp step5
    have hR_det : R.det ≠ 0 :=
      (Catlin.Cited.matrix_isUnit_iff_det_ne_zero R).mp step6
    have hA1_det : A₁.det = c * (Htilde * Btilde.map (starRingEnd ℂ)).det := by
      dsimp only [A₁]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.det_transpose]
      rfl
    have hG0_det : (G 0).det ≠ 0 := by
      rw [step4, Matrix.det_fromBlocks_zero₁₂, hA1_det]
      exact mul_ne_zero (mul_ne_zero hc_ne hHB_det) hR_det
    have hGpoly0_det : (Matrix.of fun row col => Poly.toFn (Gpoly row col) 0).det ≠ 0 := by
      have heq : (Matrix.of fun row col => Poly.toFn (Gpoly row col) 0) = G 0 := by
        ext row col
        exact (step3.1 0 row col).symm
      rwa [heq]
    obtain ⟨V', hV'_open, h0V', hV'_sub, hV'_det, _, _⟩ :=
      Catlin.Cited.matrixInverse_poly Gpoly hV_open h0V hGpoly0_det
    have hdVec_zero : ∀ z ∈ V', dVec z = 0 := by
      intro z hz
      have hGz_eq : (Matrix.of fun row col => Poly.toFn (Gpoly row col) z) = G z := by
        ext row col
        exact (step3.1 z row col).symm
      have hdet_z : IsUnit (G z).det := by
        rw [isUnit_iff_ne_zero, ← hGz_eq]
        exact hV'_det z hz
      have hmul0 : (G z).mulVec (dVec z) = 0 := step3.2 z (hV'_sub hz)
      calc dVec z
          = (1 : Matrix ι ι ℂ).mulVec (dVec z) := (Matrix.one_mulVec (dVec z)).symm
        _ = ((G z)⁻¹ * G z).mulVec (dVec z) := by rw [Matrix.nonsing_inv_mul _ hdet_z]
        _ = (G z)⁻¹.mulVec ((G z).mulVec (dVec z)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (G z)⁻¹.mulVec 0 := by rw [hmul0]
        _ = 0 := Matrix.mulVec_zero _
    intro b
    have hp_zero : dPoly (emb b) = 0 := by
      refine Poly.eq_zero_of_toFn_eqOn_zero hV'_open ⟨0, h0V'⟩ fun z hz => ?_
      rw [← (step1.1 (emb b)).2]
      exact congrFun (hdVec_zero z hz) b
    rw [(step1.1 (emb b)).2, hp_zero]
    funext z
    exact Poly.toFn_zero_poly z
  funext z
  apply Cn.ext
  intro k
  by_cases hk : k.val < κ
  · by_cases hk0 : k.val = 0
    · have hk_eq : k = emb (Sum.inl (Sum.inl ())) := Fin.ext hk0
      rw [hk_eq]
      exact congrFun (step7 (Sum.inl (Sum.inl ()))) z
    · by_cases hkp : k.val ≤ p
      · let j : Fin p := ⟨k.val - 1, by omega⟩
        have hk_eq : k = emb (Sum.inl (Sum.inr j)) := Fin.ext (by dsimp [emb, emb1, idxP, j]; omega)
        rw [hk_eq]
        exact congrFun (step7 (Sum.inl (Sum.inr j))) z
      · let r : Fin (κ - (p + 1)) := ⟨k.val - (p + 1), by omega⟩
        have hk_eq : k = emb (Sum.inr r) := Fin.ext (by dsimp [emb, idxR, r]; omega)
        rw [hk_eq]
        exact congrFun (step7 (Sum.inr r)) z
  · exact congrFun (step2.2.2.2.2 k (by omega)) z

end Catlin.C84
