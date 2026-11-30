import Catlin.C84.W1a.BracketEqLevi
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4b.AdmProps
import Catlin.C84.W4b.Slice
import Catlin.C84.W4b.SliceConstants
import Catlin.C84.W4d.Model10
import Catlin.C84.W4d.Thm63codimOne
import Catlin.Cited.W4PshRestriction

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private def sliceEquiv {n : ℕ} (η : ℕ) (j : Fin n) (hj : η ≤ j.val) :
    Fin (η + 1) ⊕ Fin (n - (η + 1)) ≃ Fin n where
  toFun := Sum.elim
    (fun a => if ha : a.val < η then ⟨a.val, lt_trans (Nat.lt_of_lt_of_le ha hj) j.isLt⟩ else j)
    (fun b =>
      if h : η + b.val < j.val then ⟨η + b.val, lt_trans h j.isLt⟩
      else ⟨η + b.val + 1, by have := b.isLt; omega⟩)
  invFun k :=
    if hk : k.val < η then Sum.inl ⟨k.val, Nat.lt_succ_of_lt hk⟩
    else if hkj : k = j then Sum.inl (Fin.last η)
    else if hlt : k.val < j.val then Sum.inr ⟨k.val - η, by have := j.isLt; omega⟩
    else Sum.inr ⟨k.val - η - 1, by have := k.isLt; omega⟩
  left_inv x := by
    rcases x with a | b
    · simp only [Sum.elim_inl]
      by_cases ha : a.val < η
      · simp [ha]
      · have halast : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
        have hnj : ¬ j.val < η := not_lt.mpr hj
        simp [hnj, halast]
    · simp only [Sum.elim_inr]
      by_cases hlt : η + b.val < j.val
      · have h1 : ¬ (η + b.val) < η := by omega
        have h2 : (⟨η + b.val, lt_trans hlt j.isLt⟩ : Fin n) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hlt, h1, h2]
      · have h1 : ¬ (η + b.val + 1) < η := by omega
        have h2 : (⟨η + b.val + 1, by have := b.isLt; omega⟩ : Fin n) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h3 : ¬ (η + b.val + 1) < j.val := by omega
        simp [hlt, h1, h2, h3, Fin.ext_iff]
        omega
  right_inv k := by
    by_cases hk : k.val < η
    · simp [hk]
    · by_cases hkj : k = j
      · rw [hkj]; simp [not_lt.mpr hj]
      · by_cases hlt : k.val < j.val
        · have hsum : η + (k.val - η) < j.val := by omega
          simp [hk, hkj, hlt, hsum, Fin.ext_iff]
          omega
        · have hk_ne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          have hsum : ¬ (η + (k.val - η - 1) < j.val) := by omega
          simp [hk, hkj, hlt, hsum, Fin.ext_iff]
          omega

private def sliceTheta {n : ℕ} (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1))) :
    Cn (n - (η + 1)) :=
  Cn.mk fun b : Fin (n - (η + 1)) =>
    if h : η + b.val < j.val then 0
    else θ ⟨η + b.val - j.val, by have := b.isLt; omega⟩

private theorem sliceEquiv_range_inr {n : ℕ} (η : ℕ) {j : Fin n} (hj : η ≤ j.val) :
    Set.range (fun b : Fin (n - (η + 1)) => sliceEquiv η j hj (Sum.inr b)) =
      sliceComplement η j := by
  ext k
  constructor
  · rintro ⟨b, rfl⟩
    dsimp only [sliceComplement, sliceEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
    rw [Set.mem_ofPred_eq]
    by_cases h : η + b.val < j.val
    · simp only [h, ↓reduceDIte, Fin.val_mk]
      refine ⟨by omega, ?_⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    · simp only [h, ↓reduceDIte, Fin.val_mk]
      refine ⟨by omega, ?_⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      have := hj
      omega
  · rintro ⟨hkη, hkj⟩
    rw [Set.mem_range]
    by_cases hlt : k.val < j.val
    · refine ⟨(⟨k.val - η, by have := j.isLt; omega⟩ : Fin (n - (η + 1))), ?_⟩
      dsimp only [sliceEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
      have hcond : η + (k.val - η) < j.val := by omega
      simp only [hcond, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
    · have hk_ne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      refine ⟨(⟨k.val - η - 1, by have := k.isLt; omega⟩ : Fin (n - (η + 1))), ?_⟩
      dsimp only [sliceEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
      have hcond : ¬ (η + (k.val - η - 1) < j.val) := by omega
      simp only [hcond, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)

private theorem sliceEquiv_sliceVField_eq {n : ℕ} (η : ℕ) {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) :
    (fun (L : VField n) (u : Cn (η + 1)) =>
      Cn.mk fun a : Fin (η + 1) => L (sliceEmbed η j θ u) (sliceEquiv η j hj (Sum.inl a))) =
      sliceVField η j θ := by
  funext L u
  apply Cn.ext
  intro a
  dsimp only [sliceEquiv, Equiv.coe_fn_mk, Sum.elim_inl, sliceVField]
  by_cases ha : a.val < η
  · have han : a.val < n := lt_trans (Nat.lt_of_lt_of_le ha hj) j.isLt
    simp [ha, han]
  · simp [ha]

private theorem isTangentToSlices_zero {n : ℕ} (J : Set (Fin n)) (V : Set (Cn n)) :
    IsTangentToSlices J V (0 : VField n) :=
  fun _ _ _ _ => rfl

private theorem contDiffOn_sliceVField {n : ℕ} (η : ℕ) (hη : η ≤ n) (j : Fin n)
    (θ : Cn (n - (j.val + 1))) {X : VField n} (hX : ContDiff ℝ ∞ X) :
    ContDiffOn ℝ ∞ (sliceVField η j θ X) Set.univ := by
  rw [contDiffOn_univ, contDiff_piLp (𝕜 := ℝ) 2]
  intro b
  by_cases hb : b.val < η
  · have hbn : b.val < n := lt_of_lt_of_le hb hη
    let pr : Cn n →L[ℝ] ℂ :=
      (EuclideanSpace.proj ⟨b.val, hbn⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ
    have hbeq : (fun u : Cn (η + 1) => sliceVField η j θ X u b) =
        fun u => pr (X (sliceEmbed η j θ u)) := by
      funext u
      simp [sliceVField, hb, hbn, pr]
    rw [hbeq]
    exact pr.contDiff.comp (hX.comp (contDiff_sliceEmbed η j θ))
  · let pr : Cn n →L[ℝ] ℂ :=
      (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ
    have hbeq : (fun u : Cn (η + 1) => sliceVField η j θ X u b) =
        fun u => pr (X (sliceEmbed η j θ u)) := by
      funext u
      simp [sliceVField, hb, pr]
    rw [hbeq]
    exact pr.contDiff.comp (hX.comp (contDiff_sliceEmbed η j θ))

private theorem dz_r1_eq_one {n p η : ℕ} (M : model10 n p η) (z : Cn n) :
    dz ⟨0, M.hn⟩ (cplx M.rho1) z = 1 := by
  have hpη := M.hpη
  have hηn := M.hηn
  rcases M.sys_norm with ⟨W⟩
  let i₀ : Fin n := ⟨0, M.hn⟩
  have hr1_smooth : ContDiff ℝ ∞ (cplx M.rho1) :=
    Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp M.sys.r1_def.smooth)
  have hdiff : DifferentiableAt ℝ (cplx M.rho1) z :=
    (hr1_smooth.differentiable (by simp)) z
  have hline : ∀ (v : Cn n), (∀ k : Fin n, 1 ≤ k.val → v k = 0) →
      ∀ t : ℝ, cplx M.rho1 (z + t • v) =
        cplx M.rho1 z + ((2 * ((t : ℂ) * v i₀).re : ℝ) : ℂ) := by
    intro v hv t
    have hcoord_ge : ∀ k : Fin n, 1 ≤ k.val → (z + t • v) k = z k := by
      intro k hk
      simp [PiLp.add_apply, PiLp.smul_apply, hv k hk]
    have hproj : W2.projCoords {m : Fin n | p + 1 ≤ m.val} (z + t • v) =
        W2.projCoords {m : Fin n | p + 1 ≤ m.val} z := by
      apply Cn.ext
      intro m
      simp only [W2.projCoords_apply]
      split_ifs with hm
      · exact hcoord_ge m (by dsimp at hm; omega)
      · rfl
    have hf_eq : ∀ i : Fin n, i.val ≤ p →
        Poly.toFn (W.f i) (z + t • v) = Poly.toFn (W.f i) z := by
      intro i hi
      have hdep := W.dep_base i hi
      rw [← hdep.toFn_projCoords (z + t • v), hproj, hdep.toFn_projCoords z]
    change cplx (M.sys.r ⟨0, M.hn⟩) (z + t • v) =
      cplx (M.sys.r ⟨0, M.hn⟩) z + ((2 * ((t : ℂ) * v i₀).re : ℝ) : ℂ)
    rw [W.eq_r1 (z + t • v), W.eq_r1 z]
    have h0 : ((z + t • v) i₀).re = (z i₀).re + ((t : ℂ) * v i₀).re := by
      simp [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
    have hsum1 :
        (∑ k : Fin p, ‖(z + t • v) ⟨k.val + 1, by omega⟩‖ ^ 2) =
          ∑ k : Fin p, ‖z ⟨k.val + 1, by omega⟩‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoord_ge ⟨k.val + 1, by omega⟩ (by simp)]
    have hsum2 :
        (∑ k : Fin p, ((2 * ((z + t • v) ⟨k.val + 1, by omega⟩ *
            Poly.toFn (W.f ⟨k.val + 1, by omega⟩) (z + t • v)).re : ℝ) : ℂ)) =
          ∑ k : Fin p, ((2 * (z ⟨k.val + 1, by omega⟩ *
            Poly.toFn (W.f ⟨k.val + 1, by omega⟩) z).re : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkp : k.val + 1 ≤ p := by have := k.isLt; omega
      rw [hcoord_ge ⟨k.val + 1, by omega⟩ (by simp), hf_eq ⟨k.val + 1, by omega⟩ hkp]
    have h0' : (⟨0, by omega⟩ : Fin n) = i₀ := rfl
    rw [h0', hf_eq i₀ (Nat.zero_le p), hsum1, hsum2, h0]
    push_cast
    ring
  have hf_e : fderiv ℝ (cplx M.rho1) z (Cn.e i₀) = 2 := by
    have hv : ∀ k : Fin n, 1 ≤ k.val → (Cn.e i₀ : Cn n) k = 0 := by
      intro k hk
      have hki : k ≠ i₀ := fun h => by subst h; simp [i₀] at hk
      simp [hki]
    have hfun : (fun t : ℝ => cplx M.rho1 (z + t • Cn.e i₀)) =
        fun t : ℝ => cplx M.rho1 z + ((2 * t : ℝ) : ℂ) := by
      ext t
      rw [hline (Cn.e i₀) hv t]
      simp [i₀]
    have hγ : HasDerivAt (fun t : ℝ => z + t • (Cn.e i₀ : Cn n)) (Cn.e i₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Cn.e i₀ : Cn n)).const_add z
    have hcomp : HasDerivAt (fun t : ℝ => cplx M.rho1 (z + t • (Cn.e i₀ : Cn n)))
        (fderiv ℝ (cplx M.rho1) z (Cn.e i₀)) 0 := by
      have hz0 : z + (0 : ℝ) • (Cn.e i₀ : Cn n) = z := by simp
      have hfd : HasFDerivAt (cplx M.rho1) (fderiv ℝ (cplx M.rho1) z)
          (z + (0 : ℝ) • (Cn.e i₀ : Cn n)) := by
        simpa only [hz0] using hdiff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ
    have hderiv : HasDerivAt (fun t : ℝ => cplx M.rho1 z + ((2 * t : ℝ) : ℂ)) (2 : ℂ) 0 := by
      have h2t : HasDerivAt (fun t : ℝ => ((2 * t : ℝ) : ℂ)) (2 : ℂ) 0 := by
        have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
        simpa [Function.comp_def] using hd
      simpa using h2t.const_add (cplx M.rho1 z)
    rw [hfun] at hcomp
    exact hcomp.unique hderiv
  have hf_Ie : fderiv ℝ (cplx M.rho1) z (Complex.I • Cn.e i₀) = 0 := by
    have hv : ∀ k : Fin n, 1 ≤ k.val → (Complex.I • (Cn.e i₀ : Cn n)) k = 0 := by
      intro k hk
      have hki : k ≠ i₀ := fun h => by subst h; simp [i₀] at hk
      simp [PiLp.smul_apply, hki]
    have hfun : (fun t : ℝ => cplx M.rho1 (z + t • (Complex.I • Cn.e i₀))) =
        fun _ : ℝ => cplx M.rho1 z := by
      ext t
      rw [hline (Complex.I • Cn.e i₀) hv t]
      simp [i₀]
    have hγ : HasDerivAt (fun t : ℝ => z + t • (Complex.I • (Cn.e i₀ : Cn n)))
        (Complex.I • Cn.e i₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.I • (Cn.e i₀ : Cn n))).const_add z
    have hcomp : HasDerivAt (fun t : ℝ => cplx M.rho1 (z + t • (Complex.I • (Cn.e i₀ : Cn n))))
        (fderiv ℝ (cplx M.rho1) z (Complex.I • Cn.e i₀)) 0 := by
      have hz0 : z + (0 : ℝ) • (Complex.I • (Cn.e i₀ : Cn n)) = z := by simp
      have hfd : HasFDerivAt (cplx M.rho1) (fderiv ℝ (cplx M.rho1) z)
          (z + (0 : ℝ) • (Complex.I • (Cn.e i₀ : Cn n))) := by
        simpa only [hz0] using hdiff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ
    rw [hfun] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (cplx M.rho1 z))
  change dz i₀ (cplx M.rho1) z = 1
  simp only [dz, dzDir, hf_e, hf_Ie]
  norm_num

private theorem leviForm_symm' {n : ℕ} {ρ : Cn n → ℝ} {z : Cn n}
    (hρ : ContDiffAt ℝ 2 (cplx ρ) z) (x y : Cn n) :
    LeviForm ρ z y x = conj (LeviForm ρ z x y) := by
  simp only [LeviForm_def, map_sum, map_mul, Complex.conj_conj]
  have hcoeff : ∀ a b : Fin n,
      conj (dz a (dzbar b (cplx ρ)) z) = dz b (dzbar a (cplx ρ)) z := by
    intro a b
    rw [conj_dz]
    have hfun : (fun w => conj (dzbar b (cplx ρ) w)) = dz b (cplx ρ) := by
      funext w
      rw [conj_dzbar]
      simp [cplx]
    rw [hfun, ← dz_dzbar_comm hρ b a]
  simp only [hcoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private theorem sum_fin_length_eq_sum_countIdx {n : ℕ} (w : Word n) (f : Fin n → ℝ) :
    (∑ i : Fin w.length, f (w.get i).1) = ∑ k : Fin n, (w.countIdx k : ℝ) * f k := by
  induction w with
  | nil => simp [Word.countIdx]
  | cons xb tl ih =>
    simp only [_root_.List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [_root_.List.get_eq_getElem, Fin.val_zero, _root_.List.getElem_cons_zero,
      Fin.val_succ, _root_.List.getElem_cons_succ]
    change f xb.1 + ∑ i : Fin tl.length, f (tl.get i).1 = _
    rw [ih]
    have hcnt : ∀ k : Fin n,
        Word.countIdx (xb :: tl) k = (if xb.1 = k then 1 else 0) + Word.countIdx tl k := by
      intro k
      by_cases hxk : xb.1 = k <;> simp [Word.countIdx, hxk, add_comm]
    simp_rw [hcnt, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    have hsingle : (∑ k : Fin n, ((if xb.1 = k then (1 : ℕ) else 0 : ℕ) : ℝ) * f k) = f xb.1 := by
      rw [Finset.sum_eq_single xb.1]
      · simp
      · intro k _ hkx
        simp [Ne.symm hkx]
      · intro hm
        exact absurd (Finset.mem_univ xb.1) hm
    exact hsingle.symm

local macro "prove_slice_pt_eq_ι" η:ident j:ident hj:ident θ:ident e:ident u:ident : tactic =>
  `(tactic| (
    apply Cn.ext
    intro k
    try dsimp only
    rcases hsymm : ($e).symm k with i | b
    · try rw [hsymm]
      try dsimp only
      have heq : k = sliceEquiv $η $j $hj (Sum.inl i) :=
        (($e).apply_symm_apply k).symm.trans (congrArg ($e) hsymm)
      dsimp only [sliceEquiv, Equiv.coe_fn_mk, Sum.elim_inl] at heq
      by_cases hi : i.val < $η
      · simp only [hi, ↓reduceDIte] at heq
        rw [heq, sliceEmbed_apply_lt_eta $η $j $θ $u hi]
      · simp only [hi, ↓reduceDIte] at heq
        have halast : i = Fin.last $η := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
        rw [heq, sliceEmbed_apply_self $hj $θ $u, halast]
    · try rw [hsymm]
      try dsimp only
      have heq : k = sliceEquiv $η $j $hj (Sum.inr b) :=
        (($e).apply_symm_apply k).symm.trans (congrArg ($e) hsymm)
      dsimp only [sliceEquiv, Equiv.coe_fn_mk, Sum.elim_inr] at heq
      by_cases hb : $η + b.val < ($j).val
      · simp only [hb, ↓reduceDIte] at heq
        rw [heq, sliceEmbed_apply_between $η $j $θ $u (by try dsimp; omega) hb]
        change _ = sliceTheta $η $j $θ b
        dsimp [sliceTheta]
        simp only [hb, ↓reduceDIte]
      · simp only [hb, ↓reduceDIte] at heq
        rw [heq, sliceEmbed_apply_gt $hj $θ $u (by try dsimp; omega)]
        change _ = sliceTheta $η $j $θ b
        dsimp [sliceTheta]
        simp only [hb, ↓reduceDIte]
        exact congrArg $θ (Fin.ext (by try dsimp; omega))))

local macro "prove_slice_eq_ι" η:ident j:ident hj:ident θ:ident e:ident : tactic =>
  `(tactic| (funext u; prove_slice_pt_eq_ι $η $j $hj $θ $e u))

/-- [c84:aux:W4-63-slice-verify] Verification of the hypotheses of Theorem 6.3 on the slices of a §10-model (Catlin 1984, pp. 584–585): under `V_j(θ)` (`M.HypVj j θ`) for `j ≥ η + 1`, `T_j(θ)` satisfies `Thm63Hyp` on `ℂ^{η+1}` at `0` with weight `(λ_1, …, λ_η, N)` for every integer `N ≥ max(λ_η, 3)`, and if `(6.3)_{η-1}` holds when `η ≥ p + 2`, then `T_j(θ)_η` is a boundary system about `0` in `ℂ^{η+1}` with `𝒞^η = Λ_η` and `c*_{η+1} = ∞`. -/
theorem sliceVerify {n p η : ℕ} (M : model10 n p η) {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) (hV : M.HypVj j θ) :
    (∀ (N : ℤ)
       (hN : max (M.Λ_eta.toRealTuple ⟨η - 1, Nat.sub_lt M.hη_pos Nat.zero_lt_one⟩) 3 ≤ (N : ℝ)),
       Thm63Hyp Set.univ 0 p η
         (extendWeight (η + 1) M.Λ_eta
           (intCast_mem_adm_of_last_le M.hη_pos M.Λ_eta_isFinite (le_of_max_le_left hN)))
         (M.sliceData j θ)) ∧
    ((p + 2 ≤ η → Level63 p (η - 1)) →
      ∃ B : BoundarySystem (η + 1) Set.univ 0 p η,
        B.toBoundaryData = M.sliceData j θ ∧
        commutatorMultitypeV B = M.Λ_eta.toTuple ∧
        (M.sliceData j θ).cStar Set.univ p η 0 = ⊤) := by
  let D : BoundaryData (η + 1) := M.sliceData j θ
  let r1 : Cn (η + 1) → ℝ := D.r ⟨0, Nat.succ_pos η⟩
  have hr1_eq : r1 = M.rho1 ∘ sliceEmbed η j θ := by
    funext u
    exact M.sliceData_r_zero j θ u
  have hcplx_r1_eq : cplx r1 = cplx M.rho1 ∘ sliceEmbed η j θ := by
    funext u
    exact congrArg (fun x : ℝ => (x : ℂ)) (congrFun hr1_eq u)
  have hr1_smooth_n : ContDiffOn ℝ ∞ (cplx M.rho1) Set.univ :=
    (Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp M.sys.r1_def.smooth)).contDiffOn
  have hcplx_r1_smooth : ContDiffOn ℝ ∞ (cplx r1) Set.univ := by
    rw [hcplx_r1_eq]
    exact (contDiffOn_univ.mp hr1_smooth_n |>.comp (contDiff_sliceEmbed η j θ)).contDiffOn
  have hsc := sliceConstants M.Λ' M.Λ'_std M.sys M.sys_homog
  have hsl :
      (∀ (X Y : CVField n) (f : Cn n → ℂ),
        X.SmoothOn Set.univ → Y.SmoothOn Set.univ →
        (IsTangentToSlices (sliceComplement η j) Set.univ X.hol ∧
          IsTangentToSlices (sliceComplement η j) Set.univ X.bar) →
        (IsTangentToSlices (sliceComplement η j) Set.univ Y.hol ∧
          IsTangentToSlices (sliceComplement η j) Set.univ Y.bar) →
        ContDiffOn ℝ ∞ f Set.univ →
        ∀ u : Cn (η + 1),
          CVField.d f X (sliceEmbed η j θ u) =
            CVField.d (f ∘ sliceEmbed η j θ) (sliceCVField η j θ X) u ∧
          CVField.ddbar f X Y (sliceEmbed η j θ u) =
            CVField.ddbar (f ∘ sliceEmbed η j θ) (sliceCVField η j θ X) (sliceCVField η j θ Y) u) ∧
      (∀ (Ls : _root_.List (CVField n)) (f : Cn n → ℂ),
        (∀ L ∈ Ls, L.SmoothOn Set.univ ∧ L.IsPure ∧
          (IsTangentToSlices (sliceComplement η j) Set.univ L.hol ∧
            IsTangentToSlices (sliceComplement η j) Set.univ L.bar)) →
        ContDiffOn ℝ ∞ f Set.univ →
        ∀ u : Cn (η + 1),
          evalListD f Ls (sliceEmbed η j θ u) =
            evalListD (f ∘ sliceEmbed η j θ) (Ls.map (sliceCVField η j θ)) u) ∧
      (∀ (k : ℕ) (L : Fin k → VField n) (u : Cn (η + 1)),
        (∀ r : Fin k, IsTangentToSlices (sliceComplement η j) Set.univ (L r)) →
        LinearIndependent ℂ (fun r : Fin k => L r (sliceEmbed η j θ u)) →
        LinearIndependent ℂ (fun r : Fin k => sliceVField η j θ (L r) u)) := by
    let e := sliceEquiv η j hj
    let θ' := sliceTheta η j θ
    have hs := slice e isOpen_univ θ'
    dsimp only at hs
    have hJ : Set.range (fun b : Fin (n - (η + 1)) => e (Sum.inr b)) =
        sliceComplement η j := sliceEquiv_range_inr η hj
    rw [hJ] at hs
    have hvf_app : ∀ L : VField n, (fun u : Cn (η + 1) =>
        Cn.mk fun a : Fin (η + 1) => L (sliceEmbed η j θ u) (e (Sum.inl a))) =
        sliceVField η j θ L := by
      intro L
      exact congrFun (sliceEquiv_sliceVField_eq η hj θ) L
    have hcvf_app : ∀ Z : CVField n,
        ({ hol := fun u : Cn (η + 1) =>
              Cn.mk fun a : Fin (η + 1) => Z.hol (sliceEmbed η j θ u) (e (Sum.inl a)),
           bar := fun u : Cn (η + 1) =>
              Cn.mk fun a : Fin (η + 1) => Z.bar (sliceEmbed η j θ u) (e (Sum.inl a)) } :
          CVField (η + 1)) = sliceCVField η j θ Z := by
      intro Z
      change ({ hol := (fun u => Cn.mk fun a => Z.hol (sliceEmbed η j θ u) (e (Sum.inl a))),
                bar := (fun u => Cn.mk fun a => Z.bar (sliceEmbed η j θ u) (e (Sum.inl a))) } :
              CVField (η + 1)) = ⟨sliceVField η j θ Z.hol, sliceVField η j θ Z.bar⟩
      rw [hvf_app Z.hol, hvf_app Z.bar]
    have hcvf_app_fun :
        (fun Z : CVField n =>
          ({ hol := fun u : Cn (η + 1) =>
                Cn.mk fun a : Fin (η + 1) => Z.hol (sliceEmbed η j θ u) (e (Sum.inl a)),
             bar := fun u : Cn (η + 1) =>
                Cn.mk fun a : Fin (η + 1) => Z.bar (sliceEmbed η j θ u) (e (Sum.inl a)) } :
            CVField (η + 1))) = sliceCVField η j θ :=
      funext hcvf_app
    have hvf_pt : ∀ (M' : VField n) (v : Cn (η + 1)),
        (Cn.mk fun a : Fin (η + 1) => M' (sliceEmbed η j θ v) (e (Sum.inl a))) =
          sliceVField η j θ M' v := fun M' v => congrFun (hvf_app M') v
    refine ⟨?_, ?_, ?_⟩
    · intro X Y f hXs hYs hXt hYt hf u
      rcases hs.2.2.1 X Y f hXs hYs hXt hYt hf u (Set.mem_univ _) with ⟨hd, hdd⟩
      refine ⟨?_, ?_⟩
      · convert hd using 2
        · prove_slice_pt_eq_ι η j hj θ e u
        · apply congrArg (f ∘ ·)
          prove_slice_eq_ι η j hj θ e
        · rw [← hcvf_app X]
          apply congrArg (fun g : Cn (η + 1) → Cn n =>
            ({ hol := fun v => Cn.mk fun a => X.hol (g v) (e (Sum.inl a)),
               bar := fun v => Cn.mk fun a => X.bar (g v) (e (Sum.inl a)) } : CVField (η + 1)))
          prove_slice_eq_ι η j hj θ e
      · convert hdd using 2
        · prove_slice_pt_eq_ι η j hj θ e u
        · apply congrArg (f ∘ ·)
          prove_slice_eq_ι η j hj θ e
        · rw [← hcvf_app X]
          apply congrArg (fun g : Cn (η + 1) → Cn n =>
            ({ hol := fun v => Cn.mk fun a => X.hol (g v) (e (Sum.inl a)),
               bar := fun v => Cn.mk fun a => X.bar (g v) (e (Sum.inl a)) } : CVField (η + 1)))
          prove_slice_eq_ι η j hj θ e
        · rw [← hcvf_app Y]
          apply congrArg (fun g : Cn (η + 1) → Cn n =>
            ({ hol := fun v => Cn.mk fun a => Y.hol (g v) (e (Sum.inl a)),
               bar := fun v => Cn.mk fun a => Y.bar (g v) (e (Sum.inl a)) } : CVField (η + 1)))
          prove_slice_eq_ι η j hj θ e
    · intro Ls f hLs hf u
      have h2 := (hs.2.2.2.1 Ls f hLs hf u (Set.mem_univ _)).1
      convert h2 using 2
      · prove_slice_pt_eq_ι η j hj θ e u
      · apply congrArg (f ∘ ·)
        prove_slice_eq_ι η j hj θ e
      · rw [← hcvf_app_fun]
        apply congrArg (fun g : Cn (η + 1) → Cn n =>
          Ls.map fun Z =>
            ({ hol := fun v => Cn.mk fun a => Z.hol (g v) (e (Sum.inl a)),
               bar := fun v => Cn.mk fun a => Z.bar (g v) (e (Sum.inl a)) } : CVField (η + 1)))
        prove_slice_eq_ι η j hj θ e
    · intro k L u hLtan hlin
      have h3 := hs.2.2.2.2.1 k L u (Set.mem_univ _) hLtan <| by
        convert hlin using 1
        funext r
        apply congrArg (L r)
        symm
        prove_slice_pt_eq_ι η j hj θ e u
      simp only [← hvf_pt]
      convert h3 using 1
      funext r
      apply congrArg (fun z : Cn n => Cn.mk fun a : Fin (η + 1) => z (e (Sum.inl a)))
      apply congrArg (L r)
      prove_slice_pt_eq_ι η j hj θ e u
  -- Step 1 (Weight): for N ≥ max(λ_η, 3), extendWeight (η+1) Λ_η N ∈ Γ_{η+1} is finite and standard
  have step1 : ∀ (N : ℤ)
      (hN : max (M.Λ_eta.toRealTuple ⟨η - 1, Nat.sub_lt M.hη_pos Nat.zero_lt_one⟩) 3 ≤ (N : ℝ)),
      let Λ_ext := extendWeight (η + 1) M.Λ_eta
        (intCast_mem_adm_of_last_le M.hη_pos M.Λ_eta_isFinite (le_of_max_le_left hN))
      Λ_ext.InGammaNV (η + 1) ∧ IsStandardWeight p Λ_ext ∧
      ∀ a : Fin (η + 1), p + 1 ≤ a.val → a.val < η → D.c a = Λ_ext.toRealTuple a := by
    intro N hN Λ_ext
    have hN_adm := intCast_mem_adm_of_last_le M.hη_pos M.Λ_eta_isFinite (le_of_max_le_left hN)
    refine ⟨extendWeight_inGammaNV M.Λ_eta hN_adm, ⟨extendWeight_isFinite M.Λ_eta hN_adm, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro h0
      rw [extendWeight_apply_of_lt M.Λ_eta hN_adm ⟨0, h0⟩ M.hη_pos]
      change M.Λ_eta ⟨0, M.hη_pos⟩ = 1
      rw [model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨0, M.hη_pos⟩ M.hn]
      exact M.Λ'_std.hasBaseWeights.1 M.hn
    · intro a ha1 hap
      have haη : a.val < η := by have := M.hpη; omega
      have han : a.val < n := lt_of_lt_of_le haη M.hη_le_n
      rw [extendWeight_apply_of_lt M.Λ_eta hN_adm a haη]
      change M.Λ_eta ⟨a.val, haη⟩ = 2
      rw [model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨a.val, haη⟩ han]
      exact M.Λ'_std.hasBaseWeights.2 ⟨a.val, han⟩ ha1 hap
    · intro a ha1
      by_cases haη : a.val < η
      · have han : a.val < n := lt_of_lt_of_le haη M.hη_le_n
        rw [extendWeight_apply_of_lt M.Λ_eta hN_adm a haη]
        change ((3 : ℝ) : WithTop ℝ) ≤ M.Λ_eta ⟨a.val, haη⟩
        rw [model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨a.val, haη⟩ han]
        exact M.Λ'_std.three_le (j := ⟨a.val, han⟩) ha1
      · rw [extendWeight_apply_of_ge M.Λ_eta hN_adm a (not_lt.mp haη)]
        exact WithTop.coe_le_coe.mpr (le_of_max_le_right hN)
    · intro a ha1 haη
      have han : a.val < n := lt_of_lt_of_le haη M.hη_le_n
      let k : Fin n := ⟨a.val, han⟩
      rw [M.sliceData_c_lt j θ haη, M.sys_c_eq ha1 haη]
      have hcoe : ((M.Λ'.toRealTuple k : ℝ) : WithTop ℝ) = ((Λ_ext.toRealTuple a : ℝ) : WithTop ℝ) := by
        rw [Λ_ext.coe_toRealTuple_of_ne_top (extendWeight_isFinite M.Λ_eta hN_adm a),
          M.Λ'.coe_toRealTuple_of_ne_top (M.Λ'_std.isFinite k),
          extendWeight_apply_of_lt M.Λ_eta hN_adm a haη]
        rw [model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨a.val, haη⟩ han]
      exact WithTop.coe_inj.mp hcoe
  -- Step 2 ((4)): sub-unit ordered words on the slice vanish at 0 by V_j(θ)
  have step2 : ∀ (N : ℤ)
      (hN : max (M.Λ_eta.toRealTuple ⟨η - 1, Nat.sub_lt M.hη_pos Nat.zero_lt_one⟩) 3 ≤ (N : ℝ)),
      let Λ_ext := extendWeight (η + 1) M.Λ_eta
        (intCast_mem_adm_of_last_le M.hη_pos M.Λ_eta_isFinite (le_of_max_le_left hN))
      ∀ w' : Word (η + 1),
        w'.IsRangeWord (p + 1) ((η + 1) - 1) →
        w'.IsOrdered →
        (∑ k ∈ Finset.univ.filter (fun k : Fin (η + 1) => p + 1 ≤ k.val),
          (w'.countIdx k : ℝ) * Λ_ext.recip k) < 1 →
        evalListD (cplx r1) (Word.realize D.L w') 0 = 0 := by
    intro N hN Λ_ext w' hw_range hw_ord hw_wt
    have hw_step : w'.IsStepWord p (Fin.last η) := by
      simpa [Word.IsStepWord] using hw_range
    let w : Word n := wordFromSlice η j w'
    have hw_slice : IsSliceWord p η j w := isSliceWord_wordFromSlice hj hw_step
    have hw_w_ord : w.IsOrdered := (isOrdered_wordFromSlice_iff hj w').mpr hw_ord
    have hw_w_eq : wordToSlice η w = w' := wordToSlice_wordFromSlice hj w'
    have hw_low : M.lowerWtSum w < 1 := by
      have hlow_eq : M.lowerWtSum w = w'.lowerWeightSum p (Fin.last η) D.c := by
        rw [← M.lowerWeightSum_wordToSlice_eq j θ w, hw_w_eq]
      rw [hlow_eq]
      unfold Word.lowerWeightSum
      have hcongr :
          (∑ a ∈ Finset.univ.filter (fun a : Fin (η + 1) => p + 1 ≤ a.val ∧ a.val < (Fin.last η).val),
              (w'.countIdx a : ℝ) / D.c a) =
            ∑ a ∈ Finset.univ.filter (fun a : Fin (η + 1) => p + 1 ≤ a.val ∧ a.val < (Fin.last η).val),
              (w'.countIdx a : ℝ) * Λ_ext.recip a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rcases Finset.mem_filter.mp ha with ⟨_, ha1, haη⟩
        have haη' : a.val < η := by simpa [Fin.last] using haη
        have hce := (step1 N hN).2.2 a ha1 haη'
        rw [hce]
        simp only [Weight.toRealTuple, div_inv_eq_mul]
        rfl
      have hle_sum :
          (∑ a : Fin (η + 1),
              if p + 1 ≤ a.val ∧ a.val < (Fin.last η).val then (w'.countIdx a : ℝ) / D.c a else 0) ≤
            ∑ a ∈ Finset.univ.filter (fun a : Fin (η + 1) => p + 1 ≤ a.val),
              (w'.countIdx a : ℝ) * Λ_ext.recip a := by
        rw [← Finset.sum_filter, hcongr]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact ha.1
        · intro a _ _
          exact mul_nonneg (Nat.cast_nonneg _) (Λ_ext.recip_nonneg a)
      exact lt_of_le_of_lt hle_sum hw_wt
    have hzero := hV.2 w hw_slice hw_w_ord hw_low
    have hw_supp : ∀ x ∈ w, (1 ≤ x.1.val ∧ x.1.val < η) ∨ x.1 = j := by
      intro x hx
      rcases hw_slice.2 x hx with ⟨hx1, hxη⟩ | hxj
      · exact Or.inl ⟨by omega, hxη⟩
      · exact Or.inr hxj
    have hreal : Word.realize D.L w' = (Word.realize M.L' w).map (sliceCVField η j θ) := by
      rw [← hw_w_eq]
      exact M.realize_wordToSlice hj θ hw_supp
    have hLs : ∀ Z ∈ Word.realize M.L' w,
        Z.SmoothOn Set.univ ∧ Z.IsPure ∧
        (IsTangentToSlices (sliceComplement η j) Set.univ Z.hol ∧
          IsTangentToSlices (sliceComplement η j) Set.univ Z.bar) := by
      intro Z hZ
      rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, b⟩, hmem, rfl⟩
      have hidx : (1 ≤ idx.val ∧ idx.val < η) ∨ idx = j := hw_supp (idx, b) hmem
      have h1 : 1 ≤ idx.val := by
        rcases hidx with ⟨h, _⟩ | rfl
        · exact h
        · have := M.hpη; omega
      have hcont : ContDiffOn ℝ ∞ (M.L' idx) Set.univ := (M.L'_contDiff h1).contDiffOn
      have htan : IsTangentToSlices (sliceComplement η j) Set.univ (M.L' idx) :=
        M.L'_tangent_sliceComplement hj hidx
      cases b
      · refine ⟨⟨hcont, contDiffOn_const⟩, CVField.isPure_ofHol _, htan, isTangentToSlices_zero _ _⟩
      · refine ⟨⟨contDiffOn_const, hcont⟩, CVField.isPure_ofBar _, isTangentToSlices_zero _ _, htan⟩
    have hsl_d := hsl.2.1 (Word.realize M.L' w) (cplx M.rho1) hLs hr1_smooth_n 0
    rw [hreal, hcplx_r1_eq]
    change evalListD (cplx M.rho1 ∘ sliceEmbed η j θ) ((Word.realize M.L' w).map (sliceCVField η j θ)) 0 = 0
    rw [← hsl_d]
    exact hzero
  -- Step 3 ((2)): smoothness, lower tangency, and linear independence at 0 of sliced fields
  have step3 :
      (∀ a : Fin (η + 1), 1 ≤ a.val → ContDiffOn ℝ ∞ (D.L a) Set.univ) ∧
      (∀ k a : Fin (η + 1), IsActiveSystemIdx p η k → 1 ≤ a.val → k.val < a.val →
        ∀ u ∈ Set.univ, (D.L a).apply (cplx (D.r k)) u = 0) ∧
      LinearIndependent ℂ (fun i : {a : Fin (η + 1) // 1 ≤ a.val} => D.L i.1 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha1
      by_cases haη : a.val < η
      · rw [M.sliceData_L_lt j θ ha1 haη]
        exact contDiffOn_sliceVField η M.hη_le_n j θ (M.L'_contDiff ha1)
      · have halast : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
        subst halast
        rw [M.sliceData_L_last j θ]
        have hj1 : 1 ≤ j.val := by have := M.hpη; omega
        exact contDiffOn_sliceVField η M.hη_le_n j θ (M.L'_contDiff hj1)
    · intro k a hk ha1 hka u _
      have hkη : k.val < η := by
        rcases hk with h0 | ⟨_, hη⟩
        · rw [h0]; exact M.hη_pos
        · exact hη
      let k' : Fin n := ⟨k.val, lt_of_lt_of_le hkη M.hη_le_n⟩
      have hrk_comp : D.r k = M.rho k' ∘ sliceEmbed η j θ := by
        funext y
        exact M.sliceData_r_lt j θ hkη y
      have hck_eq : cplx (D.r k) = cplx (M.rho k') ∘ sliceEmbed η j θ := by
        funext y
        exact congrArg (fun x : ℝ => (x : ℂ)) (congrFun hrk_comp y)
      have hdiff_rk : DifferentiableAt ℝ (cplx (M.rho k')) (sliceEmbed η j θ u) := by
        rcases hk with h0 | ⟨hk1, _⟩
        · have hk'0 : k' = ⟨0, M.hn⟩ := Fin.ext h0
          rw [hk'0]
          exact ((hr1_smooth_n.differentiableOn (by simp)) _ (Set.mem_univ _)).differentiableAt
            (isOpen_univ.mem_nhds (Set.mem_univ _))
        · have hsm := M.sys.rk_smooth k' hk1 hkη
          have hsm_c : ContDiffOn ℝ ∞ (cplx (M.rho k')) Set.univ :=
            (Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp hsm)).contDiffOn
          exact ((hsm_c.differentiableOn (by simp)) _ (Set.mem_univ _)).differentiableAt
            (isOpen_univ.mem_nhds (Set.mem_univ _))
      by_cases haη : a.val < η
      · let a' : Fin n := ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩
        have htan : IsTangentToSlices (sliceComplement η j) Set.univ (M.L' a') :=
          M.L'_tangent_sliceComplement hj (Or.inl ⟨ha1, haη⟩)
        rw [M.sliceData_L_lt j θ ha1 haη, hck_eq, sliceVField_apply hj θ htan hdiff_rk,
          M.L'_of_lt haη]
        by_cases hap : a'.val ≤ p
        · have hk0 : k.val = 0 := by
            rcases hk with h0 | ⟨hk1, _⟩
            · exact h0
            · dsimp [a'] at hap; omega
          have hk'0 : k' = ⟨0, M.sys.hn⟩ := Fin.ext hk0
          rw [hk'0]
          exact M.sys.bs1_tang a' ha1 hap (sliceEmbed η j θ u) (Set.mem_univ _)
        · have ha_p1 : p + 1 ≤ a'.val := by dsimp [a'] at hap ⊢; omega
          have hsat := M.sys.bs2_a a' ha_p1 haη
          rcases hk with h0 | ⟨hk1, _⟩
          · have hk'0 : k' = ⟨0, M.sys.hn⟩ := Fin.ext h0
            rw [hk'0]
            exact hsat.1 (sliceEmbed η j θ u) (Set.mem_univ _)
          · exact hsat.2.2 k' hk1 (by dsimp [k', a']; exact hka) (sliceEmbed η j θ u) (Set.mem_univ _)
      · have halast : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
        rw [halast, M.sliceData_L_last j θ, hck_eq]
        have htan : IsTangentToSlices (sliceComplement η j) Set.univ (M.L' j) :=
          M.L'_tangent_sliceComplement hj (Or.inr rfl)
        rw [sliceVField_apply hj θ htan hdiff_rk]
        have hsat := M.L'_satisfiesT hj
        rcases hk with h0 | ⟨hk1, _⟩
        · have hk'0 : k' = ⟨0, M.sys.hn⟩ := Fin.ext h0
          rw [hk'0]
          exact hsat.1 (sliceEmbed η j θ u) (Set.mem_univ _)
        · exact hsat.2.2 k' hk1 hkη (sliceEmbed η j θ u) (Set.mem_univ _)
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have hlast_coord := congrArg (fun v : Cn (η + 1) => v (Fin.last η)) hc
      have hc_last : c ⟨Fin.last η, by simp [Fin.last]; exact M.hη_pos⟩ = 0 := by
        have hsum_last :
            (∑ i : {a : Fin (η + 1) // 1 ≤ a.val}, c i • D.L i.1 0) (Fin.last η) =
              ∑ i : {a : Fin (η + 1) // 1 ≤ a.val}, c i * D.L i.1 0 (Fin.last η) := by
          simp [PiLp.smul_apply, smul_eq_mul]
        rw [hsum_last] at hlast_coord
        have hterm : ∀ i : {a : Fin (η + 1) // 1 ≤ a.val},
            c i * D.L i.1 0 (Fin.last η) =
              if i = ⟨Fin.last η, by simp [Fin.last]; exact M.hη_pos⟩ then
                c ⟨Fin.last η, by simp [Fin.last]; exact M.hη_pos⟩ else 0 := by
          intro i
          by_cases hi_last : i = ⟨Fin.last η, by simp [Fin.last]; exact M.hη_pos⟩
          · subst hi_last
            dsimp only [D]
            simp only [↓reduceIte, M.sliceData_L_last j θ, sliceVField_apply_last]
            rw [M.L'_tail_coeff hj hj (sliceEmbed η j θ 0)]
            simp
          · have hiη : i.1.val < η := by
              have hne : i.1 ≠ Fin.last η := fun h => hi_last (Subtype.ext h)
              have := i.1.isLt
              simp [Fin.ext_iff, Fin.last] at hne
              omega
            simp only [hi_last, ↓reduceIte]
            rw [M.sliceData_L_lt j θ i.2 hiη, sliceVField_apply_last, M.L'_of_lt hiη,
              M.sys_L_tangent ⟨i.1.val, lt_of_lt_of_le hiη M.hη_le_n⟩ i.2 hiη j hj (sliceEmbed η j θ 0),
              mul_zero]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hlast_coord
        exact hlast_coord
      have hlin_head : LinearIndependent ℂ (fun a : Fin (η - 1) =>
          D.L ⟨a.val + 1, by omega⟩ 0) := by
        have hlin_n := hsc.2.2.1.2.2 (M.q j θ)
        have htan_n : ∀ a : Fin (η - 1),
            IsTangentToSlices (sliceComplement η j) Set.univ
              (M.sys.L ⟨a.val + 1, by have := M.hη_le_n; omega⟩) := by
          intro a
          have ha1 : 1 ≤ (⟨a.val + 1, by have := M.hη_le_n; omega⟩ : Fin n).val := by simp
          have haη : (⟨a.val + 1, by have := M.hη_le_n; omega⟩ : Fin n).val < η := by
            simp; omega
          have hL := M.L'_tangent_sliceComplement hj (Or.inl ⟨ha1, haη⟩)
          rwa [M.L'_of_lt haη] at hL
        have hlin_sl := hsl.2.2 (η - 1)
          (fun a : Fin (η - 1) => M.sys.L ⟨a.val + 1, by have := M.hη_le_n; omega⟩)
          0 htan_n hlin_n
        have heq_f : (fun a : Fin (η - 1) =>
            sliceVField η j θ (M.sys.L ⟨a.val + 1, by have := M.hη_le_n; omega⟩) 0) =
            (fun a : Fin (η - 1) => D.L ⟨a.val + 1, by omega⟩ 0) := by
          funext a
          have ha1 : 1 ≤ (⟨a.val + 1, by omega⟩ : Fin (η + 1)).val := by simp
          have haη : (⟨a.val + 1, by omega⟩ : Fin (η + 1)).val < η := by simp; omega
          rw [M.sliceData_L_lt j θ ha1 haη, M.L'_of_lt haη]
        rwa [heq_f] at hlin_sl
      have hsum_head : (∑ a : Fin (η - 1),
          c ⟨⟨a.val + 1, by omega⟩, by simp⟩ • D.L ⟨a.val + 1, by omega⟩ 0) = 0 := by
        trans (∑ i : {a : Fin (η + 1) // 1 ≤ a.val}, c i • D.L i.1 0)
        · symm
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ⟨Fin.last η, by simp [Fin.last]; exact M.hη_pos⟩)]
          rw [hc_last, zero_smul, add_zero]
          refine Finset.sum_bij (fun i hi => ⟨i.1.val - 1, by
              have hne : i ≠ ⟨Fin.last η, by simp [Fin.last]; exact M.hη_pos⟩ :=
                Finset.ne_of_mem_erase hi
              have hi_ne : i.1 ≠ Fin.last η := fun h => hne (Subtype.ext h)
              have := i.1.isLt
              simp [Fin.ext_iff, Fin.last] at hi_ne
              omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ heq
            apply Subtype.ext; apply Fin.ext
            have := congrArg (fun x : Fin (η - 1) => x.val) heq
            dsimp at this
            have h1 := i₁.2; have h2 := i₂.2
            omega
          · intro a _
            refine ⟨⟨⟨a.val + 1, by omega⟩, by simp⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · intro h
              have := congrArg (fun x : {a : Fin (η + 1) // 1 ≤ a.val} => x.1.val) h
              simp [Fin.last] at this
              omega
            · apply Fin.ext; simp
          · intro i _
            have h1 := i.2
            have hfin : (⟨⟨i.1.val - 1 + 1, by omega⟩, by simp⟩ : {a : Fin (η + 1) // 1 ≤ a.val}) = i := by
              apply Subtype.ext; apply Fin.ext; simp; omega
            have hfin1 : (⟨(i.1.val - 1 : ℕ) + 1, by omega⟩ : Fin (η + 1)) = i.1 := by
              apply Fin.ext; simp; omega
            dsimp only
            rw [hfin, hfin1]
        · exact hc
      have hhead_zero := (Fintype.linearIndependent_iff.mp hlin_head) _ hsum_head
      intro i
      by_cases hi_last : i = ⟨Fin.last η, by simp [Fin.last]; exact M.hη_pos⟩
      · rw [hi_last, hc_last]
      · have hiη : i.1.val < η := by
          have hne : i.1 ≠ Fin.last η := fun h => hi_last (Subtype.ext h)
          have := i.1.isLt
          simp [Fin.ext_iff, Fin.last] at hne
          omega
        have hi_eq : (⟨⟨(i.1.val - 1 : ℕ) + 1, by omega⟩, by simp⟩ :
            {a : Fin (η + 1) // 1 ≤ a.val}) = i := by
          apply Subtype.ext; apply Fin.ext; simp; have := i.2; omega
        have := hhead_zero ⟨i.1.val - 1, by have := i.2; omega⟩
        rwa [hi_eq] at this
  -- Step 4 ((1)): r_1(0) = 0, IsLocalDefining, LeviPscNear, special Levi block invertibility, and mixed/nonspecial Levi vanishing
  have step4 :
      r1 0 = 0 ∧
      IsLocalDefining Set.univ r1 ∧
      LeviPscNear Set.univ r1 0 ∧
      IsUnit (Matrix.of fun (i k : Fin p) =>
        CVField.ddbar (cplx r1)
          (CVField.ofHol (D.L ⟨i.val + 1, by have := M.hpη; omega⟩))
          (CVField.ofBar (D.L ⟨k.val + 1, by have := M.hpη; omega⟩)) 0).det ∧
      (∀ a b : Fin (η + 1), 1 ≤ a.val → 1 ≤ b.val → (p + 1 ≤ a.val ∨ p + 1 ≤ b.val) →
        CVField.ddbar (cplx r1) (CVField.ofHol (D.L a)) (CVField.ofBar (D.L b)) 0 = 0) ∧
      (∀ a b : Fin (η + 1), p + 1 ≤ a.val → 1 ≤ b.val → b.val ≤ p → ∀ u ∈ Set.univ,
        CVField.ddbar (cplx r1) (CVField.ofHol (D.L a)) (CVField.ofBar (D.L b)) u = 0) := by
    have hr1_0 : r1 0 = 0 := by
      rw [hr1_eq]
      exact hV.1.1
    have hr1_def : IsLocalDefining Set.univ r1 := {
      isOpen := isOpen_univ
      smooth := by
        rw [hr1_eq]
        exact ((contDiffOn_univ.mp M.sys.r1_def.smooth).comp (contDiff_sliceEmbed η j θ)).contDiffOn
      dr_ne := fun u _ => by
        rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
        refine ⟨⟨0, Nat.succ_pos η⟩, ?_⟩
        have hdiff_n : DifferentiableAt ℝ (cplx M.rho1) (sliceEmbed η j θ u) :=
          ((hr1_smooth_n.differentiableOn (by simp)) _ (Set.mem_univ _)).differentiableAt
            (isOpen_univ.mem_nhds (Set.mem_univ _))
        rw [hcplx_r1_eq, dz_comp_sliceEmbed_lt hj θ hdiff_n M.hη_pos]
        have h0_eq : (⟨(⟨0, Nat.succ_pos η⟩ : Fin (η + 1)).val,
            lt_of_lt_of_le M.hη_pos (le_of_lt (lt_of_le_of_lt hj j.isLt))⟩ : Fin n) =
            ⟨0, M.hn⟩ := rfl
        rw [h0_eq, dz_r1_eq_one M _]
        exact one_ne_zero
    }
    have hr1_psc : LeviPscNear Set.univ r1 0 := by
      rw [hr1_eq]
      exact Catlin.Cited.w4PshRestriction_leviPscNear_univ_of_differentiable
        (differentiable_sliceEmbed η j θ) M.rho1_psh 0
    have hlevi_inv : IsUnit (Matrix.of fun (i k : Fin p) =>
        CVField.ddbar (cplx r1)
          (CVField.ofHol (D.L ⟨i.val + 1, by have := M.hpη; omega⟩))
          (CVField.ofBar (D.L ⟨k.val + 1, by have := M.hpη; omega⟩)) 0).det := by
      have hmat_eq :
          (Matrix.of fun (i k : Fin p) =>
            CVField.ddbar (cplx r1)
              (CVField.ofHol (D.L ⟨i.val + 1, by have := M.hpη; omega⟩))
              (CVField.ofBar (D.L ⟨k.val + 1, by have := M.hpη; omega⟩)) 0) =
          (Matrix.of fun (i k : Fin p) =>
            CVField.ddbar (cplx M.sys.r1)
              (CVField.ofHol (M.sys.L ⟨i.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (le_trans M.sys.hpv M.sys.hvn)⟩))
              (CVField.ofBar (M.sys.L ⟨k.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ k.isLt) (le_trans M.sys.hpv M.sys.hvn)⟩)) 0) := by
        ext i k
        dsimp only [Matrix.of_apply]
        have hi1 : 1 ≤ (⟨i.val + 1, by have := M.hpη; omega⟩ : Fin (η + 1)).val := by simp
        have hiη : (⟨i.val + 1, by have := M.hpη; omega⟩ : Fin (η + 1)).val < η := by
          simp; have := M.hpη; omega
        have hk1 : 1 ≤ (⟨k.val + 1, by have := M.hpη; omega⟩ : Fin (η + 1)).val := by simp
        have hkη : (⟨k.val + 1, by have := M.hpη; omega⟩ : Fin (η + 1)).val < η := by
          simp; have := M.hpη; omega
        let i' : Fin n := ⟨i.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (le_trans M.sys.hpv M.sys.hvn)⟩
        let k' : Fin n := ⟨k.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ k.isLt) (le_trans M.sys.hpv M.sys.hvn)⟩
        have hLi : D.L ⟨i.val + 1, by have := M.hpη; omega⟩ = sliceVField η j θ (M.sys.L i') := by
          rw [M.sliceData_L_lt j θ hi1 hiη, M.L'_of_lt hiη]
        have hLk : D.L ⟨k.val + 1, by have := M.hpη; omega⟩ = sliceVField η j θ (M.sys.L k') := by
          rw [M.sliceData_L_lt j θ hk1 hkη, M.L'_of_lt hkη]
        have hXsm : (CVField.ofHol (M.sys.L i')).SmoothOn Set.univ := by
          have hi'_ge : 1 ≤ i'.val := by simp [i']
          have hi'_lt : i'.val < η := by simp [i']; have := M.hpη; omega
          have hc : ContDiff ℝ ∞ (M.sys.L i') := by
            rw [← M.L'_of_lt hi'_lt]; exact M.L'_contDiff hi'_ge
          exact ⟨hc.contDiffOn, contDiffOn_const⟩
        have hYsm : (CVField.ofBar (M.sys.L k')).SmoothOn Set.univ := by
          have hk'_ge : 1 ≤ k'.val := by simp [k']
          have hk'_lt : k'.val < η := by simp [k']; have := M.hpη; omega
          have hc : ContDiff ℝ ∞ (M.sys.L k') := by
            rw [← M.L'_of_lt hk'_lt]; exact M.L'_contDiff hk'_ge
          exact ⟨contDiffOn_const, hc.contDiffOn⟩
        have hXtan : IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofHol (M.sys.L i')).hol ∧
            IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofHol (M.sys.L i')).bar := by
          have hi'_ge : 1 ≤ i'.val := by simp [i']
          have hi'_lt : i'.val < η := by simp [i']; have := M.hpη; omega
          refine ⟨?_, isTangentToSlices_zero _ _⟩
          have h := M.L'_tangent_sliceComplement hj (Or.inl ⟨hi'_ge, hi'_lt⟩)
          rwa [M.L'_of_lt hi'_lt] at h
        have hYtan : IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofBar (M.sys.L k')).hol ∧
            IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofBar (M.sys.L k')).bar := by
          have hk'_ge : 1 ≤ k'.val := by simp [k']
          have hk'_lt : k'.val < η := by simp [k']; have := M.hpη; omega
          refine ⟨isTangentToSlices_zero _ _, ?_⟩
          have h := M.L'_tangent_sliceComplement hj (Or.inl ⟨hk'_ge, hk'_lt⟩)
          rwa [M.L'_of_lt hk'_lt] at h
        have hsl_dd := (hsl.1 (CVField.ofHol (M.sys.L i')) (CVField.ofBar (M.sys.L k'))
          (cplx M.rho1) hXsm hYsm hXtan hYtan hr1_smooth_n 0).2
        have hXsl : sliceCVField η j θ (CVField.ofHol (M.sys.L i')) =
            CVField.ofHol (D.L ⟨i.val + 1, by have := M.hpη; omega⟩) := by
          rw [sliceCVField_ofHol, hLi]
        have hYsl : sliceCVField η j θ (CVField.ofBar (M.sys.L k')) =
            CVField.ofBar (D.L ⟨k.val + 1, by have := M.hpη; omega⟩) := by
          rw [sliceCVField_ofBar, hLk]
        rw [hcplx_r1_eq, ← hXsl, ← hYsl, ← hsl_dd]
        exact hsc.1.1 i' k' ⟨by simp [i'], by have := i.isLt; simp [i']⟩
          ⟨by simp [k'], by have := k.isLt; simp [k']⟩ (sliceEmbed η j θ 0)
      rw [hmat_eq]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hsc.1.2
    have hmixed : ∀ a b : Fin (η + 1), p + 1 ≤ a.val → 1 ≤ b.val → b.val ≤ p → ∀ u ∈ Set.univ,
        CVField.ddbar (cplx r1) (CVField.ofHol (D.L a)) (CVField.ofBar (D.L b)) u = 0 := by
      intro a b ha1 hb1 hbp u _
      have hbη : b.val < η := by have := M.hpη; omega
      let b' : Fin n := ⟨b.val, lt_of_lt_of_le hbη M.hη_le_n⟩
      have hLb : D.L b = sliceVField η j θ (M.sys.L b') := by
        rw [M.sliceData_L_lt j θ hb1 hbη, M.L'_of_lt hbη]
      have hYsm : (CVField.ofBar (M.sys.L b')).SmoothOn Set.univ := by
        have hc : ContDiff ℝ ∞ (M.sys.L b') := by
          rw [← M.L'_of_lt (show b'.val < η from hbη)]; exact M.L'_contDiff hb1
        exact ⟨contDiffOn_const, hc.contDiffOn⟩
      have hYtan : IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofBar (M.sys.L b')).hol ∧
          IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofBar (M.sys.L b')).bar := by
        refine ⟨isTangentToSlices_zero _ _, ?_⟩
        have h := M.L'_tangent_sliceComplement hj (Or.inl ⟨hb1, (show b'.val < η from hbη)⟩)
        rwa [M.L'_of_lt (show b'.val < η from hbη)] at h
      have hYsl : sliceCVField η j θ (CVField.ofBar (M.sys.L b')) = CVField.ofBar (D.L b) := by
        rw [sliceCVField_ofBar, hLb]
      by_cases haη : a.val < η
      · have ha1' : 1 ≤ a.val := by omega
        let a' : Fin n := ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩
        have hLa : D.L a = sliceVField η j θ (M.sys.L a') := by
          rw [M.sliceData_L_lt j θ ha1' haη, M.L'_of_lt haη]
        have hXsm : (CVField.ofHol (M.sys.L a')).SmoothOn Set.univ := by
          have hc : ContDiff ℝ ∞ (M.sys.L a') := by
            rw [← M.L'_of_lt (show a'.val < η from haη)]; exact M.L'_contDiff ha1'
          exact ⟨hc.contDiffOn, contDiffOn_const⟩
        have hXtan : IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofHol (M.sys.L a')).hol ∧
            IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofHol (M.sys.L a')).bar := by
          refine ⟨?_, isTangentToSlices_zero _ _⟩
          have h := M.L'_tangent_sliceComplement hj (Or.inl ⟨ha1', (show a'.val < η from haη)⟩)
          rwa [M.L'_of_lt (show a'.val < η from haη)] at h
        have hXsl : sliceCVField η j θ (CVField.ofHol (M.sys.L a')) = CVField.ofHol (D.L a) := by
          rw [sliceCVField_ofHol, hLa]
        have hsl_dd := (hsl.1 (CVField.ofHol (M.sys.L a')) (CVField.ofBar (M.sys.L b'))
          (cplx M.rho1) hXsm hYsm hXtan hYtan hr1_smooth_n u).2
        rw [hcplx_r1_eq, ← hXsl, ← hYsl, ← hsl_dd]
        exact hsc.2.2.2.2.1.2.2 a' b' ha1 haη ⟨hb1, hbp⟩ (sliceEmbed η j θ u)
      · have halast : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
        have hLa : D.L a = sliceVField η j θ (M.L' j) := by
          rw [halast, M.sliceData_L_last j θ]
        have hXsm : (CVField.ofHol (M.L' j)).SmoothOn Set.univ := by
          have hj1 : 1 ≤ j.val := by have := M.hpη; omega
          exact ⟨(M.L'_contDiff hj1).contDiffOn, contDiffOn_const⟩
        have hXtan : IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofHol (M.L' j)).hol ∧
            IsTangentToSlices (sliceComplement η j) Set.univ (CVField.ofHol (M.L' j)).bar :=
          ⟨M.L'_tangent_sliceComplement hj (Or.inr rfl), isTangentToSlices_zero _ _⟩
        have hXsl : sliceCVField η j θ (CVField.ofHol (M.L' j)) = CVField.ofHol (D.L a) := by
          rw [sliceCVField_ofHol, hLa]
        have hsl_dd := (hsl.1 (CVField.ofHol (M.L' j)) (CVField.ofBar (M.sys.L b'))
          (cplx M.rho1) hXsm hYsm hXtan hYtan hr1_smooth_n u).2
        rw [hcplx_r1_eq, ← hXsl, ← hYsl, ← hsl_dd]
        exact (M.L'_satisfiesT hj).2.1 b' hb1 hbp (sliceEmbed η j θ u) (Set.mem_univ _)
    have hnonspec : ∀ a b : Fin (η + 1), 1 ≤ a.val → 1 ≤ b.val → (p + 1 ≤ a.val ∨ p + 1 ≤ b.val) →
        CVField.ddbar (cplx r1) (CVField.ofHol (D.L a)) (CVField.ofBar (D.L b)) 0 = 0 := by
      have hge : ∀ a b : Fin (η + 1), p + 1 ≤ a.val → p + 1 ≤ b.val → b ≤ a →
          CVField.ddbar (cplx r1) (CVField.ofHol (D.L a)) (CVField.ofBar (D.L b)) 0 = 0 := by
        intro a b ha1 hb1 hba
        let m₀ : ℝ := max (M.Λ_eta.toRealTuple ⟨η - 1, Nat.sub_lt M.hη_pos Nat.zero_lt_one⟩) 3
        let N₀ : ℤ := Int.ceil m₀
        have hN₀ : m₀ ≤ (N₀ : ℝ) := Int.le_ceil m₀
        let hN₀_adm := intCast_mem_adm_of_last_le M.hη_pos M.Λ_eta_isFinite (le_of_max_le_left hN₀)
        let Λ_ext := extendWeight (η + 1) M.Λ_eta hN₀_adm
        let w' : Word (η + 1) := [(a, false), (b, true)]
        have hw_range : w'.IsRangeWord (p + 1) ((η + 1) - 1) := by
          refine ⟨by simp [w'], ?_⟩
          intro x hx
          simp only [w', _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨ha1, by have := a.isLt; omega⟩
          · exact ⟨hb1, by have := b.isLt; omega⟩
        have hw_ord : w'.IsOrdered := by
          change ([a, b] : _root_.List (Fin (η + 1))).Pairwise (· ≥ ·)
          simp [hba]
        have hw_wt :
            (∑ k ∈ Finset.univ.filter (fun k : Fin (η + 1) => p + 1 ≤ k.val),
              (w'.countIdx k : ℝ) * Λ_ext.recip k) < 1 := by
          have hcnt : ∀ k : Fin (η + 1),
              (w'.countIdx k : ℝ) = (if a = k then 1 else 0) + (if b = k then 1 else 0) := by
            intro k
            by_cases hak : a = k <;> by_cases hbk : b = k <;>
              simp [w', Word.countIdx, hak, hbk]
            norm_num
          simp_rw [hcnt, add_mul, Finset.sum_add_distrib]
          have hsum_a :
              (∑ k ∈ Finset.univ.filter (fun k : Fin (η + 1) => p + 1 ≤ k.val),
                (if a = k then (1 : ℝ) else 0) * Λ_ext.recip k) = Λ_ext.recip a := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro k _ hka
              simp [Ne.symm hka]
            · intro ha_mem
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha1⟩) ha_mem
          have hsum_b :
              (∑ k ∈ Finset.univ.filter (fun k : Fin (η + 1) => p + 1 ≤ k.val),
                (if b = k then (1 : ℝ) else 0) * Λ_ext.recip k) = Λ_ext.recip b := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro k _ hkb
              simp [Ne.symm hkb]
            · intro hb_mem
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb1⟩) hb_mem
          rw [hsum_a, hsum_b]
          have hstd := (step1 N₀ hN₀).2.1
          have hle_a : Λ_ext.recip a ≤ (3 : ℝ)⁻¹ := hstd.recip_le_third ha1
          have hle_b : Λ_ext.recip b ≤ (3 : ℝ)⁻¹ := hstd.recip_le_third hb1
          linarith
        have heval := step2 N₀ hN₀ w' hw_range hw_ord hw_wt
        have heval' : CVField.d (cplx r1)
            ((CVField.ofHol (D.L a)).bracket (CVField.ofBar (D.L b))) 0 = 0 := by
          simpa [w', Word.realize] using heval
        have hXsm : (CVField.ofHol (D.L a)).SmoothOn Set.univ :=
          ⟨step3.1 a (by omega), contDiffOn_const⟩
        have hYsm : (CVField.ofBar (D.L b)).SmoothOn Set.univ :=
          ⟨contDiffOn_const, step3.1 b (by omega)⟩
        have hXann : (CVField.ofHol (D.L a)).IsHol →
            ∀ u ∈ Set.univ, (CVField.ofHol (D.L a)).apply (cplx r1) u = 0 := by
          intro _ u hu
          have htan := step3.2.1 ⟨0, Nat.succ_pos η⟩ a
            (zero_isActiveSystemIdx (Nat.succ_pos η) p η) (by omega) (by change 0 < a.val; omega) u hu
          change (D.L a).apply (cplx r1) u + VField.applyBar 0 (cplx r1) u = 0
          have hbar0 : VField.applyBar (0 : VField (η + 1)) (cplx r1) u = 0 := by
            simp [VField.applyBar_def]
          rw [hbar0, add_zero]
          exact htan
        have hYann : (CVField.ofBar (D.L b)).IsHol →
            ∀ u ∈ Set.univ, (CVField.ofBar (D.L b)).apply (cplx r1) u = 0 := by
          intro hhol u _
          rw [CVField.IsHol, CVField.ofBar_bar] at hhol
          simp [CVField.apply, CVField.ofBar, hhol, VField.apply_def, VField.applyBar_def]
        have hbr_eq := (bracketEqLevi isOpen_univ hcplx_r1_smooth).1
          (CVField.ofHol (D.L a)) (CVField.ofBar (D.L b))
          hXsm hYsm (CVField.isPure_ofHol _) (CVField.isPure_ofBar _) hXann hYann 0 (Set.mem_univ 0)
        rw [← hbr_eq]
        exact heval'
      have hsymm : ∀ a b : Fin (η + 1),
          CVField.ddbar (cplx r1) (CVField.ofHol (D.L a)) (CVField.ofBar (D.L b)) 0 =
            conj (CVField.ddbar (cplx r1) (CVField.ofHol (D.L b)) (CVField.ofBar (D.L a)) 0) := by
        intro a b
        have hc2 : ContDiffAt ℝ 2 (cplx r1) 0 :=
          ((hcplx_r1_smooth.of_le (by simp)).contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ 0)))
        rw [CVField.ddbar_ofHol_ofBar, CVField.ddbar_ofHol_ofBar]
        exact leviForm_symm' hc2 (D.L b 0) (D.L a 0)
      intro a b ha1 hb1 hor
      rcases hor with ha_ge | hb_ge
      · by_cases hb_le : b.val ≤ p
        · exact hmixed a b ha_ge hb1 hb_le 0 (Set.mem_univ 0)
        · have hb_ge' : p + 1 ≤ b.val := by omega
          rcases le_total b a with hba | hab
          · exact hge a b ha_ge hb_ge' hba
          · rw [hsymm a b, hge b a hb_ge' ha_ge hab, map_zero]
      · by_cases ha_le : a.val ≤ p
        · rw [hsymm a b, hmixed b a hb_ge ha1 ha_le 0 (Set.mem_univ 0), map_zero]
        · have ha_ge' : p + 1 ≤ a.val := by omega
          rcases le_total b a with hba | hab
          · exact hge a b ha_ge' hb_ge hba
          · rw [hsymm a b, hge b a hb_ge ha_ge' hab, map_zero]
    exact ⟨hr1_0, hr1_def, hr1_psc, hlevi_inv, hnonspec, hmixed⟩
  -- Step 5 ((3), (3') & smoothness): defining function smoothness, word properties, nonzero word eval, r_j identity, and pivot condition
  have step5 : ∀ (N : ℤ)
      (hN : max (M.Λ_eta.toRealTuple ⟨η - 1, Nat.sub_lt M.hη_pos Nat.zero_lt_one⟩) 3 ≤ (N : ℝ)),
      let Λ_ext := extendWeight (η + 1) M.Λ_eta
        (intCast_mem_adm_of_last_le M.hη_pos M.Λ_eta_isFinite (le_of_max_le_left hN))
      (∀ k : Fin (η + 1), p + 1 ≤ k.val → k.val < η → ContDiffOn ℝ ∞ (D.r k) Set.univ) ∧
      (∀ a : Fin (η + 1), p + 1 ≤ a.val → a.val < η →
        (D.w a).IsStepWord p a ∧
        (D.w a).IsOrdered ∧
        (D.w a).head?.map Prod.fst = some a ∧
        (∑ k ∈ Finset.univ.filter (fun k : Fin (η + 1) => p + 1 ≤ k.val ∧ k.val ≤ a.val),
          ((D.w a).countIdx k : ℝ) * Λ_ext.recip k) = 1) ∧
      (∀ a : Fin (η + 1), p + 1 ≤ a.val → a.val < η →
        evalListD (cplx r1) (Word.realize D.L (D.w a)) 0 ≠ 0) ∧
      (∀ a : Fin (η + 1), p + 1 ≤ a.val → a.val < η → ∀ u ∈ Set.univ,
        D.r a u = realPartChoice (D.useIm a)
          (evalListD (cplx r1) (Word.realize D.L (D.w a).tail) u)) ∧
      (∀ a : Fin (η + 1), p + 1 ≤ a.val → a.val < η →
        (D.L a).apply (cplx (D.r a)) 0 ≠ 0) := by
    intro N hN Λ_ext
    have hw_sum_one : ∀ (a : Fin (η + 1)) (ha1 : p + 1 ≤ a.val) (haη : a.val < η),
        let k : Fin n := ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩
        (∑ b ∈ Finset.univ.filter (fun b : Fin (η + 1) => p + 1 ≤ b.val ∧ b.val ≤ a.val),
          ((D.w a).countIdx b : ℝ) * Λ_ext.recip b) = 1 ∧
        (∑ i : Fin (M.sys.w k).length, M.Λ'.recip ((M.sys.w k).get i).1) = 1 := by
      intro a ha1 haη k
      rcases M.sys.bs2_b k ha1 haη with ⟨_, _, hadm, hcval, _⟩
      have heq_sys := Word.lowerWeightSum_add_div_cVal_eq_one hadm
      rw [hcval] at heq_sys
      have hsum_k :
          (∑ m : Fin n, ((M.sys.w k).countIdx m : ℝ) * M.Λ'.recip m) = 1 := by
        have hsplit : (∑ m : Fin n, ((M.sys.w k).countIdx m : ℝ) * M.Λ'.recip m) =
            (M.sys.w k).lowerWeightSum p k M.sys.c + ((M.sys.w k).countIdx k : ℝ) / M.sys.c k := by
          unfold Word.lowerWeightSum
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
          have hk_term : ((M.sys.w k).countIdx k : ℝ) * M.Λ'.recip k =
              ((M.sys.w k).countIdx k : ℝ) / M.sys.c k := by
            rw [M.sys_c_eq ha1 haη]
            simp [Weight.toRealTuple, div_inv_eq_mul]
          rw [hk_term]
          congr 1
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
          have hk_zero : (if p + 1 ≤ k.val ∧ k.val < k.val then
              ((M.sys.w k).countIdx k : ℝ) / M.sys.c k else 0) = 0 := by simp
          rw [hk_zero, add_zero]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmk : m ≠ k := Finset.ne_of_mem_erase hm
          by_cases hm_range : p + 1 ≤ m.val ∧ m.val < k.val
          · have hmη : m.val < η := lt_trans hm_range.2 haη
            simp only [hm_range, and_self, ↓reduceIte, M.sys_c_eq hm_range.1 hmη,
              Weight.toRealTuple, div_inv_eq_mul]
          · have hcnt0 : (M.sys.w k).countIdx m = 0 := by
              rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
              intro x hx
              have hxb := hadm.1.2 x hx
              simp only [decide_eq_true_eq]
              intro hxm
              apply hm_range
              rw [← hxm]
              exact ⟨hxb.1, lt_of_le_of_ne hxb.2 (fun h => hmk (Fin.ext (by rw [← hxm, h])))⟩
            simp [hcnt0]
        rw [hsplit]
        exact heq_sys
      have hsum_slice :
          (∑ b ∈ Finset.univ.filter (fun b : Fin (η + 1) => p + 1 ≤ b.val ∧ b.val ≤ a.val),
            ((D.w a).countIdx b : ℝ) * Λ_ext.recip b) = 1 := by
        rw [← hsum_k]
        rw [M.sliceData_w_lt j θ haη]
        have hsub : (∑ m : Fin n, ((M.sys.w k).countIdx m : ℝ) * M.Λ'.recip m) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin n => p + 1 ≤ m.val ∧ m.val ≤ k.val),
              ((M.sys.w k).countIdx m : ℝ) * M.Λ'.recip m := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hcnt0 : (M.sys.w k).countIdx m = 0 := by
            rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
            intro x hx
            have hxb := hadm.1.2 x hx
            simp only [decide_eq_true_eq]
            intro hxm
            apply hm
            rw [← hxm]
            exact hxb
          simp [hcnt0]
        rw [hsub]
        symm
        refine Finset.sum_bij (fun m hm => ⟨m.val, lt_of_le_of_lt (Finset.mem_filter.mp hm).2.2 (Nat.lt_succ_of_lt haη)⟩)
          ?_ ?_ ?_ ?_
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨_, hm1, hmk⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hmk⟩
        · intro m₁ _ m₂ _ heq
          exact Fin.ext (congrArg (fun b : Fin (η + 1) => b.val) heq)
        · intro b hb
          rcases Finset.mem_filter.mp hb with ⟨_, hb1, hba⟩
          have hbη : b.val < η := lt_of_le_of_lt hba haη
          exact ⟨⟨b.val, lt_of_lt_of_le hbη M.hη_le_n⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1, hba⟩, Fin.ext rfl⟩
        · intro m hm
          have hmk : m.val ≤ k.val := (Finset.mem_filter.mp hm).2.2
          have hmη : m.val < η := lt_of_le_of_lt hmk haη
          let b : Fin (η + 1) := ⟨m.val, Nat.lt_succ_of_lt hmη⟩
          have hcnt_eq : (wordToSlice η (M.sys.w k)).countIdx b = (M.sys.w k).countIdx m := by
            have hbη : b.val < η := hmη
            have := countIdx_wordToSlice_lt M.hη_le_n (M.sys.w k) hbη
            exact this
          have hrec_eq : Λ_ext.recip b = M.Λ'.recip m := by
            have hN_adm := intCast_mem_adm_of_last_le M.hη_pos M.Λ_eta_isFinite (le_of_max_le_left hN)
            change (extendWeight (η + 1) M.Λ_eta hN_adm).recip b = M.Λ'.recip m
            rw [extendWeight_recip_of_lt M.Λ_eta hN_adm b hmη]
            simp only [Weight.recip_apply, model10.Λ_eta,
              prefixWeight_apply_of_lt M.Λ' ⟨b.val, hmη⟩ m.isLt]
            rfl
          rw [hcnt_eq, hrec_eq]
      exact ⟨hsum_slice, by rw [sum_fin_length_eq_sum_countIdx, hsum_k]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hkη
      let k' : Fin n := ⟨k.val, lt_of_lt_of_le hkη M.hη_le_n⟩
      have hrk : D.r k = M.rho k' ∘ sliceEmbed η j θ := by
        funext u
        exact M.sliceData_r_lt j θ hkη u
      rw [hrk]
      exact ((contDiffOn_univ.mp (M.sys.rk_smooth k' hk1 hkη)).comp (contDiff_sliceEmbed η j θ)).contDiffOn
    · intro a ha1 haη
      let k : Fin n := ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩
      rcases M.sys.bs2_b k ha1 haη with ⟨hlen, hord, hadm, _, _⟩
      have hw_supp_lt : ∀ x ∈ M.sys.w k, x.1.val < η := by
        intro x hx
        exact lt_of_le_of_lt (hadm.1.2 x hx).2 haη
      have hstep_a : (D.w a).IsStepWord p a := by
        rw [M.sliceData_w_lt j θ haη]
        refine ⟨by simpa using hadm.1.1, ?_⟩
        intro y hy
        rcases _root_.List.mem_map.mp hy with ⟨xb, hxb, rfl⟩
        have hxbη : xb.1.val < η := hw_supp_lt xb hxb
        simp only [hxbη, ↓reduceDIte]
        exact hadm.1.2 xb hxb
      have hord_a : (D.w a).IsOrdered := by
        rw [M.sliceData_w_lt j θ haη]
        exact (isOrdered_wordToSlice_iff hj fun x hx => Or.inl (hw_supp_lt x hx)).mpr hord
      have hhead_a : (D.w a).head?.map Prod.fst = some a := by
        rw [M.sliceData_w_lt j θ haη]
        cases hwk : M.sys.w k with
        | nil => simp [hwk] at hlen
        | cons xb tl =>
          have hxb_lt : xb.1.val < η := hw_supp_lt xb (by simp [hwk])
          have hxb_le : xb.1 ≤ k := (hadm.1.2 xb (by simp [hwk])).2
          have hex : ∃ y ∈ M.sys.w k, y.1 = k := by
            by_contra hno
            push Not at hno
            have hcnt0 : (M.sys.w k).countIdx k = 0 := by
              rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
              intro y hy
              simp [hno y hy]
            have := hadm.2.1
            omega
          rcases hex with ⟨y, hy, hyk⟩
          have hxb_ge : k ≤ xb.1 := by
            rw [hwk] at hy
            rcases _root_.List.mem_cons.mp hy with rfl | hytl
            · exact le_of_eq hyk.symm
            · have hp := hord
              rw [Word.IsOrdered, hwk, _root_.List.map_cons, _root_.List.pairwise_cons] at hp
              have hxy := hp.1 y.1 (_root_.List.mem_map_of_mem hytl)
              rwa [hyk] at hxy
          have hxb_eq : xb.1 = k := le_antisymm hxb_le hxb_ge
          simp [wordToSlice_cons, hxb_eq, k, haη]
      exact ⟨hstep_a, hord_a, hhead_a, (hw_sum_one a ha1 haη).1⟩
    · intro a ha1 haη
      let k : Fin n := ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩
      rcases M.sys.bs2_b k ha1 haη with ⟨hlen, _, hadm, _, heval⟩
      have hw_supp : ∀ x ∈ M.sys.w k, (1 ≤ x.1.val ∧ x.1.val < η) ∨ x.1 = j := by
        intro x hx
        have hxb := hadm.1.2 x hx
        exact Or.inl ⟨by omega, lt_of_le_of_lt hxb.2 haη⟩
      have hreal_slice : Word.realize D.L (D.w a) =
          (Word.realize M.L' (M.sys.w k)).map (sliceCVField η j θ) := by
        rw [M.sliceData_w_lt j θ haη]
        exact M.realize_wordToSlice hj θ hw_supp
      have hreal_L : Word.realize M.L' (M.sys.w k) = Word.realize M.sys.L (M.sys.w k) := by
        unfold Word.realize
        refine _root_.List.map_congr_left fun xb hxb => ?_
        have hxbη : xb.1.val < η := lt_of_le_of_lt (hadm.1.2 xb hxb).2 haη
        rw [M.L'_of_lt hxbη]
      have hLs : ∀ Z ∈ Word.realize M.sys.L (M.sys.w k),
          Z.SmoothOn Set.univ ∧ Z.IsPure ∧
          (IsTangentToSlices (sliceComplement η j) Set.univ Z.hol ∧
            IsTangentToSlices (sliceComplement η j) Set.univ Z.bar) := by
        intro Z hZ
        rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, b⟩, hmem, rfl⟩
        have h1p := (hadm.1.2 (idx, b) hmem).1
        have h1 : 1 ≤ idx.val := by dsimp only at h1p; omega
        have hlt : idx.val < η := lt_of_le_of_lt (hadm.1.2 (idx, b) hmem).2 haη
        have hcont : ContDiffOn ℝ ∞ (M.sys.L idx) Set.univ := by
          have hc := M.L'_contDiff h1
          rw [M.L'_of_lt hlt] at hc
          exact hc.contDiffOn
        have htan : IsTangentToSlices (sliceComplement η j) Set.univ (M.sys.L idx) := by
          have ht := M.L'_tangent_sliceComplement hj (Or.inl ⟨h1, hlt⟩)
          rwa [M.L'_of_lt hlt] at ht
        cases b
        · refine ⟨⟨hcont, contDiffOn_const⟩, CVField.isPure_ofHol _, htan, isTangentToSlices_zero _ _⟩
        · refine ⟨⟨contDiffOn_const, hcont⟩, CVField.isPure_ofBar _, isTangentToSlices_zero _ _, htan⟩
      have hsl_d := hsl.2.1 (Word.realize M.sys.L (M.sys.w k)) (cplx M.rho1) hLs hr1_smooth_n 0
      rw [hreal_slice, hreal_L, hcplx_r1_eq]
      change evalListD (cplx M.rho1 ∘ sliceEmbed η j θ)
        ((Word.realize M.sys.L (M.sys.w k)).map (sliceCVField η j θ)) 0 ≠ 0
      rw [← hsl_d]
      let Ls := Word.realize M.sys.L (M.sys.w k)
      have hlen_Ls : 2 ≤ Ls.length := by
        change 2 ≤ (Word.realize M.sys.L (M.sys.w k)).length
        rw [Word.length_realize]
        omega
      let idx : Fin Ls.length → Fin n := fun i =>
        ((M.sys.w k).get ⟨i.val, by simpa [Ls, Word.length_realize] using i.isLt⟩).1
      have hidx_props : ∀ i : Fin Ls.length,
          1 ≤ (idx i).val ∧ (idx i).val < η ∧
          (Ls.get i = CVField.ofHol (M.sys.L (idx i)) ∨ Ls.get i = CVField.ofBar (M.sys.L (idx i))) := by
        rintro ⟨iv, hiv⟩
        have hiv' : iv < (M.sys.w k).length := by simpa [Ls, Word.length_realize] using hiv
        let i' : Fin (M.sys.w k).length := ⟨iv, hiv'⟩
        have hmem := _root_.List.get_mem (M.sys.w k) i'
        have hxb := hadm.1.2 ((M.sys.w k).get i') hmem
        refine ⟨le_trans (Nat.le_add_left 1 p) hxb.1, lt_of_le_of_lt hxb.2 haη, ?_⟩
        have hLs_eq : Ls = (M.sys.w k).map (fun xb : Fin n × Bool =>
            if xb.2 = true then CVField.ofBar (M.sys.L xb.1)
            else CVField.ofHol (M.sys.L xb.1)) := by
          dsimp only [Ls]; unfold Word.realize; rfl
        have hget : Ls.get ⟨iv, hiv⟩ =
            let xb := (M.sys.w k)[iv]'hiv'
            if xb.2 = true then CVField.ofBar (M.sys.L xb.1) else CVField.ofHol (M.sys.L xb.1) := by
          have hcongr : ∀ (l₁ l₂ : _root_.List (CVField n)), l₁ = l₂ →
              ∀ (h1 : iv < l₁.length) (h2 : iv < l₂.length), l₁[iv]'h1 = l₂[iv]'h2 := by
            rintro l₁ _ rfl h1 h2; rfl
          change Ls[iv]'hiv = _
          rw [hcongr Ls _ hLs_eq hiv (by rw [_root_.List.length_map]; exact hiv'), _root_.List.getElem_map]
        have hidx_eq : idx ⟨iv, hiv⟩ = ((M.sys.w k)[iv]'hiv').1 := by
          dsimp only [idx]
          change ((M.sys.w k)[iv]'_).1 = _
          rfl
        rw [hget, hidx_eq]
        by_cases hb : ((M.sys.w k)[iv]'hiv').2 = true
        · exact Or.inr (by simp [hb])
        · exact Or.inl (by simp [hb])
      have hsum_idx : (∑ i : Fin Ls.length, M.Λ'.recip (idx i)) = 1 := by
        have heq_len : Ls.length = (M.sys.w k).length := Word.length_realize M.sys.L (M.sys.w k)
        have hbij : (∑ i : Fin Ls.length, M.Λ'.recip (idx i)) =
            ∑ i' : Fin (M.sys.w k).length, M.Λ'.recip ((M.sys.w k).get i').1 := by
          refine Finset.sum_bij (fun i _ => ⟨i.val, heq_len ▸ i.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i' _ => ⟨⟨i'.val, heq_len.symm ▸ i'.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hbij]
        exact (hw_sum_one a ha1 haη).2
      have hconst := (hsc.2.2.2.1 Ls hlen_Ls idx hidx_props).1 hsum_idx (M.q j θ)
      change evalListD (cplx M.sys.r1) Ls (M.q j θ) ≠ 0
      rw [hconst]
      exact heval
    · intro a ha1 haη u _
      let k : Fin n := ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩
      rcases M.sys.bs2_b k ha1 haη with ⟨hlen, _, hadm, _, _⟩
      have hdt := M.sys.bs2_d k ha1 haη (sliceEmbed η j θ u) (Set.mem_univ _)
      have hr_eq : D.r a u = M.sys.r k (sliceEmbed η j θ u) := M.sliceData_r_lt j θ haη u
      have hu_eq : D.useIm a = M.sys.useIm k := M.sliceData_useIm_lt j θ haη
      have hw_tail_eq : (D.w a).tail = wordToSlice η (M.sys.w k).tail := by
        rw [M.sliceData_w_lt j θ haη, wordToSlice_tail]
      have hw_supp : ∀ x ∈ (M.sys.w k).tail, (1 ≤ x.1.val ∧ x.1.val < η) ∨ x.1 = j := by
        intro x hx
        have hx' := _root_.List.mem_of_mem_tail hx
        have hxb := hadm.1.2 x hx'
        exact Or.inl ⟨by omega, lt_of_le_of_lt hxb.2 haη⟩
      have hreal_slice : Word.realize D.L (D.w a).tail =
          (Word.realize M.L' (M.sys.w k).tail).map (sliceCVField η j θ) := by
        rw [hw_tail_eq]
        exact M.realize_wordToSlice hj θ hw_supp
      have hreal_L : Word.realize M.L' (M.sys.w k).tail = Word.realize M.sys.L (M.sys.w k).tail := by
        unfold Word.realize
        refine _root_.List.map_congr_left fun xb hxb => ?_
        have hx' := _root_.List.mem_of_mem_tail hxb
        have hxbη : xb.1.val < η := lt_of_le_of_lt (hadm.1.2 xb hx').2 haη
        rw [M.L'_of_lt hxbη]
      have hLs : ∀ Z ∈ Word.realize M.sys.L (M.sys.w k).tail,
          Z.SmoothOn Set.univ ∧ Z.IsPure ∧
          (IsTangentToSlices (sliceComplement η j) Set.univ Z.hol ∧
            IsTangentToSlices (sliceComplement η j) Set.univ Z.bar) := by
        intro Z hZ
        rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, b⟩, hmem, rfl⟩
        have hmem' := _root_.List.mem_of_mem_tail hmem
        have h1p := (hadm.1.2 (idx, b) hmem').1
        have h1 : 1 ≤ idx.val := by dsimp only at h1p; omega
        have hlt : idx.val < η := lt_of_le_of_lt (hadm.1.2 (idx, b) hmem').2 haη
        have hcont : ContDiffOn ℝ ∞ (M.sys.L idx) Set.univ := by
          have hc := M.L'_contDiff h1
          rw [M.L'_of_lt hlt] at hc
          exact hc.contDiffOn
        have htan : IsTangentToSlices (sliceComplement η j) Set.univ (M.sys.L idx) := by
          have ht := M.L'_tangent_sliceComplement hj (Or.inl ⟨h1, hlt⟩)
          rwa [M.L'_of_lt hlt] at ht
        cases b
        · refine ⟨⟨hcont, contDiffOn_const⟩, CVField.isPure_ofHol _, htan, isTangentToSlices_zero _ _⟩
        · refine ⟨⟨contDiffOn_const, hcont⟩, CVField.isPure_ofBar _, isTangentToSlices_zero _ _, htan⟩
      have hsl_d := hsl.2.1 (Word.realize M.sys.L (M.sys.w k).tail) (cplx M.rho1) hLs hr1_smooth_n u
      rw [hr_eq, hdt, hu_eq, hreal_slice, hreal_L, hcplx_r1_eq]
      congr 1
    · intro a ha1 haη
      let k : Fin n := ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩
      have ha1' : 1 ≤ a.val := by omega
      have hLa : D.L a = sliceVField η j θ (M.sys.L k) := by
        rw [M.sliceData_L_lt j θ ha1' haη, M.L'_of_lt haη]
      have hra : cplx (D.r a) = cplx (M.sys.r k) ∘ sliceEmbed η j θ := by
        funext u
        exact congrArg (fun x : ℝ => (x : ℂ)) (M.sliceData_r_lt j θ haη u)
      have htan : IsTangentToSlices (sliceComplement η j) Set.univ (M.sys.L k) := by
        have ht := M.L'_tangent_sliceComplement hj (Or.inl ⟨ha1', (show k.val < η from haη)⟩)
        rwa [M.L'_of_lt (show k.val < η from haη)] at ht
      have hsm_c : ContDiffOn ℝ ∞ (cplx (M.sys.r k)) Set.univ :=
        (Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp (M.sys.rk_smooth k ha1 haη))).contDiffOn
      have hdiff_rk : DifferentiableAt ℝ (cplx (M.sys.r k)) (sliceEmbed η j θ 0) :=
        ((hsm_c.differentiableOn (by simp)) _ (Set.mem_univ _)).differentiableAt
          (isOpen_univ.mem_nhds (Set.mem_univ _))
      rw [hLa, hra, sliceVField_apply hj θ htan hdiff_rk]
      have hsc_piv := hsc.2.1 k ha1 haη
      rw [hsc_piv.2 (sliceEmbed η j θ 0)]
      exact hsc_piv.1
  -- Combine Steps 1–5 into Thm63Hyp
  have part1 : ∀ (N : ℤ)
      (hN : max (M.Λ_eta.toRealTuple ⟨η - 1, Nat.sub_lt M.hη_pos Nat.zero_lt_one⟩) 3 ≤ (N : ℝ)),
      Thm63Hyp Set.univ 0 p η
        (extendWeight (η + 1) M.Λ_eta
          (intCast_mem_adm_of_last_le M.hη_pos M.Λ_eta_isFinite (le_of_max_le_left hN)))
        D := by
    intro N hN
    rcases step1 N hN with ⟨hgamma, hstd, hceq⟩
    rcases step5 N hN with ⟨hrk, hwp, hweval, hrj, hpiv⟩
    exact {
      hpv := M.hpη
      hvn := Nat.le_succ η
      hz₀ := Set.mem_univ 0
      rk_smooth := hrk
      Lj_smooth := step3.1
      inGammaNV := hgamma
      isStandard := hstd
      c_eq := hceq
      r1_zero := step4.1
      r1_def := step4.2.1
      r1_psc := step4.2.2.1
      levi_special_inv := step4.2.2.2.1
      levi_nonspecial_zero_at := step4.2.2.2.2.1
      levi_mixed_zero_on := step4.2.2.2.2.2
      tang_lower := step3.2.1
      fields_linIndep := step3.2.2
      word_props := hwp
      word_eval_ne_zero := hweval
      rj_eq := hrj
      pivot_ne_zero := hpiv
      subweight_lists_zero := step2 N hN
    }
  -- Step 6: apply thm63codimOne and let N → ∞ for c*_{η+1} = ⊤
  have step6 : (p + 2 ≤ η → Level63 p (η - 1)) →
      ∃ B : BoundarySystem (η + 1) Set.univ 0 p η,
        B.toBoundaryData = D ∧
        commutatorMultitypeV B = M.Λ_eta.toTuple ∧
        D.cStar Set.univ p η 0 = ⊤ := by
    intro hPrev
    let m₀ : ℝ := max (M.Λ_eta.toRealTuple ⟨η - 1, Nat.sub_lt M.hη_pos Nat.zero_lt_one⟩) 3
    let N₀ : ℤ := Int.ceil m₀
    have hN₀ : m₀ ≤ (N₀ : ℝ) := Int.le_ceil m₀
    rcases thm63codimOne (part1 N₀ hN₀) hPrev le_rfl with ⟨B, hBD, hBC, _⟩
    have hBC' : commutatorMultitypeV B = M.Λ_eta.toTuple := by
      rw [hBC]
      apply WeightTuple.ext
      intro i
      rw [Weight.prefixTuple_get_of_lt _ i (Nat.lt_succ_of_lt i.isLt),
        extendWeight_apply_of_lt M.Λ_eta _ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt]
      rfl
    have hcStar : D.cStar Set.univ p η 0 = ⊤ := by
      cases hc : D.cStar Set.univ p η 0 with
      | top => rfl
      | coe r =>
        let N : ℤ := Int.ceil (max m₀ (r + 1))
        have hN : m₀ ≤ (N : ℝ) := le_trans (le_max_left _ _) (Int.le_ceil _)
        have hNr : r + 1 ≤ (N : ℝ) := le_trans (le_max_right _ _) (Int.le_ceil _)
        rcases thm63codimOne (part1 N hN) hPrev le_rfl with ⟨_, _, _, hcN⟩
        have hle := hcN (Nat.lt_succ_self η)
        rw [extendWeight_apply_of_ge M.Λ_eta _ ⟨η, Nat.lt_succ_self η⟩ le_rfl, hc,
          WithTop.coe_le_coe] at hle
        linarith
    exact ⟨B, hBD, hBC', hcStar⟩
  exact ⟨part1, step6⟩

end Catlin.C84.W4
