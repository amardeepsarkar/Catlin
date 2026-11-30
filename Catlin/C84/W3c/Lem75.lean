import Mathlib
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W2a.Conventions
import Catlin.C84.W3a.WeightVars
import Catlin.DF78.W3b.GraphData
import Catlin.Cited.PolyIdentity
import Catlin.Cited.Leibniz
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

section Lem75Helpers

private theorem poly_toFn_add {m : ℕ} (p q : Poly (Fin m)) (z : Cn m) :
    Poly.toFn (p + q) z = Poly.toFn p z + Poly.toFn q z :=
  Poly.zeval_add p q _

private theorem poly_toFn_sub {m : ℕ} (p q : Poly (Fin m)) (z : Cn m) :
    Poly.toFn (p - q) z = Poly.toFn p z - Poly.toFn q z := by
  simp [Poly.toFn, Poly.zeval]

private theorem poly_toFn_mul {m : ℕ} (p q : Poly (Fin m)) (z : Cn m) :
    Poly.toFn (p * q) z = Poly.toFn p z * Poly.toFn q z :=
  Poly.zeval_mul p q _

private theorem applyBar_add {n : ℕ} (L : VField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L.applyBar (fun y => f y + g y) z = L.applyBar f z + L.applyBar g z := by
  simp only [VField.applyBar_def]
  have h : ∀ k : Fin n, dzbar k (fun y => f y + g y) z = dzbar k f z + dzbar k g z :=
    fun k => ((Catlin.Cited.leibniz.2.1 hf hg).1 k).2.1
  simp_rw [h, mul_add, Finset.sum_add_distrib]

private theorem applyBar_mul {n : ℕ} (L : VField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L.applyBar (fun y => f y * g y) z = L.applyBar f z * g z + f z * L.applyBar g z := by
  have h := Catlin.Cited.leibniz_cvfield_mul hf hg (CVField.ofBar L)
  simp only [CVField.apply_ofBar] at h
  exact h

private theorem cplx_im_eq (z : ℂ) :
    (z.im : ℂ) = (-Complex.I / 2 : ℂ) * (z - conj z) := by
  have hz : z - conj z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> ring
  rw [hz]
  push_cast
  ring_nf
  simp [Complex.I_sq]

private theorem cplx_re_eq (z : ℂ) :
    (z.re : ℂ) = (1 / 2 : ℂ) * (z + conj z) := by
  have hz : z + conj z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  rw [hz]
  push_cast
  ring

private theorem hclass_sub {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p q : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) (hq : q ∈ Hclass μ t) : p - q ∈ Hclass μ t := by
  have hneg : (-1 : ℂ) • q ∈ Hclass μ t := Hclass.smul (-1 : ℂ) hq
  have heq : p - q = p + (-1 : ℂ) • q := by simp [sub_eq_add_neg]
  rw [heq]
  exact Hclass.add hp hneg

private theorem isWeightedHomogeneous_smul {ι R : Type*} [CommRing R]
    {w : ι → ℝ} {t : ℝ} (c : R) {p : MvPolynomial ι R}
    (hp : p.IsWeightedHomogeneous w t) :
    (c • p).IsWeightedHomogeneous w t := by
  intro d hd
  apply hp
  intro h0
  apply hd
  simp [h0]

private theorem isWeightedHomogeneous_sum {ι κ R : Type*} [CommRing R]
    {w : ι → ℝ} {t : ℝ} (S : Finset κ) (f : κ → MvPolynomial ι R)
    (hf : ∀ k ∈ S, (f k).IsWeightedHomogeneous w t) :
    (∑ k ∈ S, f k).IsWeightedHomogeneous w t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa using MvPolynomial.isWeightedHomogeneous_zero R w t
  | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem isWeightedHomogeneous_aeval {ι κ R : Type*} [CommRing R]
    {w₁ : ι → ℝ} {w₂ : κ → ℝ} {f : ι → MvPolynomial κ R}
    (hf : ∀ i : ι, (f i).IsWeightedHomogeneous w₂ (w₁ i))
    {t : ℝ} {p : MvPolynomial ι R} (hp : p.IsWeightedHomogeneous w₁ t) :
    (MvPolynomial.aeval f p).IsWeightedHomogeneous w₂ t := by
  classical
  have hpow : ∀ (q : MvPolynomial κ R) (s : ℝ) (k : ℕ),
      q.IsWeightedHomogeneous w₂ s → (q ^ k).IsWeightedHomogeneous w₂ ((k : ℝ) * s) := by
    intro q s k hq
    induction k with
    | zero =>
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        exact MvPolynomial.isWeightedHomogeneous_one R w₂
    | succ k ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact ih.mul hq
  rw [p.as_sum, map_sum]
  refine isWeightedHomogeneous_sum p.support _ fun d hd => ?_
  have hd_wt : Finsupp.weight w₁ d = t := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul', Finsupp.prod]
  refine isWeightedHomogeneous_smul (p.coeff d) ?_
  have hprod : ∀ T : Finset ι,
      (∏ i ∈ T, (f i) ^ d i).IsWeightedHomogeneous w₂ (∑ i ∈ T, (d i : ℝ) * w₁ i) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact MvPolynomial.isWeightedHomogeneous_one R w₂
    | insert i T hiT ihT =>
        rw [Finset.prod_insert hiT, Finset.sum_insert hiT]
        exact (hpow (f i) (w₁ i) (d i) (hf i)).mul ihT
  have hp_wt := hprod d.support
  have hwt_eq : (∑ i ∈ d.support, (d i : ℝ) * w₁ i) = t := by
    rw [← hd_wt, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nsmul_eq_mul]
  rwa [hwt_eq] at hp_wt

private theorem isWeightedHomogeneous_map_ofReal {ι : Type*} {w : ι → ℝ} {t : ℝ}
    {p : MvPolynomial ι ℝ} (hp : p.IsWeightedHomogeneous w t) :
    (MvPolynomial.map Complex.ofRealHom p).IsWeightedHomogeneous w t := by
  intro d hd
  apply hp
  intro h0
  apply hd
  simp [MvPolynomial.coeff_map, h0]

private theorem eval_map_ofReal_elim {α β : Type*} (y₁ : α → ℝ) (y₂ : β → ℝ)
    (p : MvPolynomial (α ⊕ β) ℝ) :
    MvPolynomial.eval (Sum.elim (fun a => (y₁ a : ℂ)) (fun b => (y₂ b : ℂ)))
      (MvPolynomial.map Complex.ofRealHom p) =
      (MvPolynomial.eval (Sum.elim y₁ y₂) p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp =>
      cases s <;> simp [hp]

private theorem mvPoly_cplx_eq_zero_of_eval_real {ι : Type*} [Finite ι]
    {P : MvPolynomial ι ℂ}
    (h : ∀ x : ι → ℝ, MvPolynomial.eval (fun i => (x i : ℂ)) P = 0) :
    P = 0 := by
  cases nonempty_fintype ι
  let s : ι → Set ℂ := fun _ => Set.range (Complex.ofReal : ℝ → ℂ)
  have hs : ∀ i : ι, (s i).Infinite := fun _ =>
    Set.infinite_range_of_injective Complex.ofReal_injective
  refine MvPolynomial.funext_set s hs fun x hx => ?_
  have hx' : ∀ i : ι, ∃ r : ℝ, (r : ℂ) = x i := fun i => hx i (Set.mem_univ i)
  choose y hy using hx'
  have heq : x = fun i => (y i : ℂ) := funext fun i => (hy i).symm
  rw [heq]
  exact h y

private theorem pderivZ_eq_zero_of_notMem_dependsOnZ {m : ℕ} {S : Set (Fin m)} {p : Poly (Fin m)}
    (hp : W2.DependsOnZ S p) {b : Fin m} (hb : b ∉ S) :
    MvPolynomial.pderiv (Sum.inl b) p = 0 := by
  rw [Poly.pderivZ_eq_zero_iff]
  intro α β hc
  exact (hp α β hc b hb).1

private theorem finQ_sum_split {Q : ℕ} (hQ : 2 ≤ Q) (f : Fin Q → ℂ) :
    (∑ k : Fin Q, f k) =
      (∑ a : Fin (Q - 1), f (a.castLE (Nat.sub_le Q 1))) + f ⟨Q - 1, by omega⟩ := by
  let lastIdx : Fin Q := ⟨Q - 1, by omega⟩
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ lastIdx)]
  congr 1
  refine (Finset.sum_bij (fun (a : Fin (Q - 1)) _ => a.castLE (Nat.sub_le Q 1)) ?_ ?_ ?_ ?_).symm
  · intro a _
    rw [Finset.mem_erase]
    exact ⟨fun heq => a.isLt.ne (congrArg Fin.val heq), Finset.mem_univ _⟩
  · intro a₁ _ a₂ _ h
    exact Fin.castLE_injective (Nat.sub_le Q 1) h
  · intro k hk
    rw [Finset.mem_erase] at hk
    have hklt : k.val < Q - 1 := by
      have := k.isLt
      have hne : k.val ≠ Q - 1 := fun h => hk.1 (Fin.ext h)
      omega
    exact ⟨⟨k.val, hklt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private noncomputable def realSubstXY (m : ℕ) :
    Fin m ⊕ Fin m → MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  Sum.elim
    (fun r => MvPolynomial.X (Sum.inl r) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr r))
    (fun r => MvPolynomial.X (Sum.inl r) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr r))

private noncomputable def polyToRealMv {m : ℕ} (p : Poly (Fin m)) :
    MvPolynomial (Fin m ⊕ Fin m) ℝ :=
  let rC : MvPolynomial (Fin m ⊕ Fin m) ℂ := MvPolynomial.aeval (realSubstXY m) p
  ∑ d ∈ rC.support, MvPolynomial.monomial d (rC.coeff d).re

private theorem eval_polyToRealMv {m : ℕ} (p : Poly (Fin m)) (u : Cn m) :
    MvPolynomial.eval (Sum.elim (fun r => (u r).re) (fun r => (u r).im)) (polyToRealMv p) =
      (Poly.toFn p u).re := by
  classical
  let rC : MvPolynomial (Fin m ⊕ Fin m) ℂ := MvPolynomial.aeval (realSubstXY m) p
  let realCoordsU : Fin m ⊕ Fin m → ℝ := Sum.elim (fun r => (u r).re) (fun r => (u r).im)
  let xyC : Fin m ⊕ Fin m → ℂ := fun s => (realCoordsU s : ℂ)
  have hrC : MvPolynomial.eval xyC rC = Poly.toFn p u := by
    change MvPolynomial.eval xyC (MvPolynomial.aeval (realSubstXY m) p) =
      MvPolynomial.eval (Sum.elim (fun j => u j) (fun j => conj (u j))) p
    have hcomp : (MvPolynomial.eval xyC).comp (MvPolynomial.aeval (realSubstXY m)).toRingHom =
        MvPolynomial.eval (Sum.elim (fun j => u j) (fun j => conj (u j))) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro s
        cases s with
        | inl r =>
            simp only [RingHom.coe_comp, Function.comp_apply, realSubstXY, Sum.elim_inl,
              MvPolynomial.eval_X, xyC, realCoordsU]
            apply Complex.ext <;> simp
        | inr r =>
            simp only [RingHom.coe_comp, Function.comp_apply, realSubstXY, Sum.elim_inr,
              MvPolynomial.eval_X, xyC, realCoordsU]
            apply Complex.ext <;> simp
    exact RingHom.congr_fun hcomp p
  rw [← hrC]
  change MvPolynomial.eval realCoordsU
      (∑ d ∈ rC.support, MvPolynomial.monomial d (rC.coeff d).re) =
    (MvPolynomial.eval xyC rC).re
  conv_rhs => rw [rC.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hprod : (d.prod fun s e => (realCoordsU s : ℂ) ^ e) =
      ((d.prod fun s e => realCoordsU s ^ e : ℝ) : ℂ) := by
    simp [Finsupp.prod]
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem isWeightedHomogeneous_polyToRealMv {m : ℕ} {μ : Fin m → ℝ} {t : ℝ}
    {p : Poly (Fin m)} (hp : p ∈ Hclass μ t) :
    (polyToRealMv p).IsWeightedHomogeneous (Sum.elim μ μ) t := by
  classical
  let rC : MvPolynomial (Fin m ⊕ Fin m) ℂ := MvPolynomial.aeval (realSubstXY m) p
  have hsubst : ∀ s : Fin m ⊕ Fin m,
      (realSubstXY m s).IsWeightedHomogeneous (Sum.elim μ μ) (Sum.elim μ μ s) := by
    rintro (r | r)
    · refine MvPolynomial.IsWeightedHomogeneous.add
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl r)) ?_
      rw [← MvPolynomial.smul_eq_C_mul]
      exact isWeightedHomogeneous_smul Complex.I
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inr r))
    · refine MvPolynomial.IsWeightedHomogeneous.sub
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl r)) ?_
      rw [← MvPolynomial.smul_eq_C_mul]
      exact isWeightedHomogeneous_smul Complex.I
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inr r))
  have hrC : rC.IsWeightedHomogeneous (Sum.elim μ μ) t :=
    isWeightedHomogeneous_aeval hsubst hp
  change (∑ d ∈ rC.support, MvPolynomial.monomial d (rC.coeff d).re).IsWeightedHomogeneous
    (Sum.elim μ μ) t
  refine isWeightedHomogeneous_sum rC.support _ fun d hd => ?_
  exact MvPolynomial.isWeightedHomogeneous_monomial (Sum.elim μ μ) d (rC.coeff d).re
    (hrC (MvPolynomial.mem_support_iff.mp hd))

private theorem vars_polyToRealMv {m : ℕ} {S : Set (Fin m)} {p : Poly (Fin m)}
    (hp : W2.DependsOnZ S p) :
    ∀ s ∈ (polyToRealMv p).vars, Sum.elim (· ∈ S) (· ∈ S) s := by
  classical
  let rC : MvPolynomial (Fin m ⊕ Fin m) ℂ := MvPolynomial.aeval (realSubstXY m) p
  intro s hs
  have hs_bi : s ∈ rC.support.biUnion fun d => (MvPolynomial.monomial d (rC.coeff d).re).vars :=
    MvPolynomial.vars_sum_subset _ _ hs
  obtain ⟨d, hd, hsd⟩ := Finset.mem_biUnion.mp hs_bi
  have hs_d : s ∈ d.support := by
    by_cases hc0 : (rC.coeff d).re = 0
    · simp [hc0] at hsd
    · simpa [MvPolynomial.vars_monomial hc0] using hsd
  have hs_rC : s ∈ rC.vars := (MvPolynomial.mem_vars_iff_mem_support s).mpr ⟨d, hd, hs_d⟩
  dsimp only [rC] at hs_rC
  rw [MvPolynomial.aeval_eq_bind₁] at hs_rC
  obtain ⟨v, hv, hsv⟩ := MvPolynomial.mem_vars_bind₁ (realSubstXY m) p hs_rC
  have hvS : Sum.elim (· ∈ S) (· ∈ S) v := by
    obtain ⟨d', hd', hvd'⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
    have hc' : Poly.zcoeff p (fun i => d' (Sum.inl i)) (fun i => d' (Sum.inr i)) ≠ 0 := by
      simpa [Poly.zcoeff, Poly.biIdx_surj] using MvPolynomial.mem_support_iff.mp hd'
    rcases v with r | r
    · by_contra hr
      have h0 := (hp _ _ hc' r hr).1
      rw [← Poly.biIdx_inl (fun i => d' (Sum.inl i)) (fun i => d' (Sum.inr i)) r,
        Poly.biIdx_surj] at h0
      exact Finsupp.mem_support_iff.mp hvd' h0
    · by_contra hr
      have h0 := (hp _ _ hc' r hr).2
      rw [← Poly.biIdx_inr (fun i => d' (Sum.inl i)) (fun i => d' (Sum.inr i)) r,
        Poly.biIdx_surj] at h0
      exact Finsupp.mem_support_iff.mp hvd' h0
  rcases v with r | r
  · have hv' : s ∈ (MvPolynomial.X (Sum.inl r) +
        MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr r) :
        MvPolynomial (Fin m ⊕ Fin m) ℂ).vars := by
      simpa [realSubstXY] using hsv
    have hv'' := MvPolynomial.vars_add_subset _ _ hv'
    rcases Finset.mem_union.mp hv'' with h1 | h2
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1
      subst h1; exact hvS
    · have h2' := MvPolynomial.vars_mul _ _ h2
      simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
        Finset.mem_singleton] at h2'
      subst h2'; exact hvS
  · have hv' : s ∈ (MvPolynomial.X (Sum.inl r) +
        -(MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr r)) :
        MvPolynomial (Fin m ⊕ Fin m) ℂ).vars := by
      simpa [realSubstXY, sub_eq_add_neg] using hsv
    have hv'' := MvPolynomial.vars_add_subset _ _ hv'
    rcases Finset.mem_union.mp hv'' with h1 | h2
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1
      subst h1; exact hvS
    · rw [MvPolynomial.vars_neg] at h2
      have h2' := MvPolynomial.vars_mul _ _ h2
      simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
        Finset.mem_singleton] at h2'
      subst h2'; exact hvS

private theorem det_eq_one_of_triangular {d : ℕ} (f : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℂ)
    (hdiag : ∀ i : Fin d, A i i = 1)
    (hoff : ∀ i j : Fin d, A i j ≠ 0 → i = j ∨ f i < f j) :
    A.det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp [hdiag]
  · intro σ _ hσ1
    by_cases hprod : (∏ c : Fin d, A (σ c) c) = 0
    · simp [hprod]
    · exfalso
      have hle : ∀ c : Fin d, f (σ c) ≤ f c := by
        intro c
        have hnz : A (σ c) c ≠ 0 :=
          Finset.prod_ne_zero_iff.mp hprod c (Finset.mem_univ c)
        rcases hoff (σ c) c hnz with heq | hlt
        · rw [heq]
        · exact le_of_lt hlt
      have hne : ∃ c₀ : Fin d, σ c₀ ≠ c₀ := by
        by_contra h
        push Not at h
        exact hσ1 (Equiv.ext h)
      obtain ⟨c₀, hc₀⟩ := hne
      have hnz₀ : A (σ c₀) c₀ ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hprod c₀ (Finset.mem_univ c₀)
      have hlt₀ : f (σ c₀) < f c₀ := (hoff (σ c₀) c₀ hnz₀).resolve_left hc₀
      have hsum_lt : (∑ c : Fin d, f (σ c)) < ∑ c : Fin d, f c :=
        Finset.sum_lt_sum (fun c _ => hle c) ⟨c₀, Finset.mem_univ c₀, hlt₀⟩
      have hsum_eq : (∑ c : Fin d, f (σ c)) = ∑ c : Fin d, f c :=
        Equiv.sum_comp σ f
      linarith
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ 1))

private noncomputable def rankAbove {Q : ℕ} (μ : Fin Q → ℝ) (r : Fin Q) : ℕ :=
  (Finset.univ.filter fun i : Fin Q => μ r < μ i).card

private theorem rankAbove_lt {Q : ℕ} (μ : Fin Q → ℝ) (r : Fin Q) :
    rankAbove μ r < Q := by
  have hsub : Finset.univ.filter (fun i : Fin Q => μ r < μ i) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hr : r ∈ Finset.univ.filter (fun i : Fin Q => μ r < μ i) := by
      rw [heq]; exact Finset.mem_univ r
    simp at hr
  simpa [rankAbove, Finset.card_fin] using Finset.card_lt_card hsub

private theorem rankAbove_lt_of_lt {Q : ℕ} {μ : Fin Q → ℝ} {r r' : Fin Q}
    (h : μ r < μ r') : rankAbove μ r' < rankAbove μ r := by
  have hsub : Finset.univ.filter (fun i : Fin Q => μ r' < μ i) ⊂
      Finset.univ.filter (fun i : Fin Q => μ r < μ i) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact h.trans hi
    · have hr' : r' ∈ Finset.univ.filter (fun i : Fin Q => μ r < μ i) := by
        simp [h]
      rw [← heq] at hr'
      simp at hr'
  exact Finset.card_lt_card hsub

private noncomputable def imPoly {Q : ℕ} (_hQ : 2 ≤ Q) (r : Fin Q) :
    MvPolynomial (Fin (Q - 1) ⊕ Fin (Q + 1)) ℝ :=
  if hr : r.val < Q - 1 then
    MvPolynomial.X (Sum.inr ⟨r.val, by omega⟩)
  else
    MvPolynomial.X (Sum.inr ⟨Q, by omega⟩)

private noncomputable def rePolyStep {Q : ℕ} (hQ : 2 ≤ Q)
    (σRe : Fin (Q - 1) → MvPolynomial (Fin Q ⊕ Fin Q) ℝ) (k : ℕ) :
    Fin Q → MvPolynomial (Fin (Q - 1) ⊕ Fin (Q + 1)) ℝ :=
  Nat.rec
    (fun _ => 0)
    (fun _ prev r =>
      if hr : r.val < Q - 1 then
        MvPolynomial.C (1 / 2 : ℝ) *
          (MvPolynomial.X (Sum.inl ⟨r.val, hr⟩) -
            MvPolynomial.aeval (Sum.elim prev (imPoly hQ)) (σRe ⟨r.val, hr⟩))
      else
        MvPolynomial.X (Sum.inr ⟨Q - 1, by omega⟩))
    k

private theorem rePolyStep_succ {Q : ℕ} (hQ : 2 ≤ Q)
    (σRe : Fin (Q - 1) → MvPolynomial (Fin Q ⊕ Fin Q) ℝ) (k : ℕ) (r : Fin Q) :
    rePolyStep hQ σRe (k + 1) r =
      if hr : r.val < Q - 1 then
        MvPolynomial.C (1 / 2 : ℝ) *
          (MvPolynomial.X (Sum.inl ⟨r.val, hr⟩) -
            MvPolynomial.aeval (Sum.elim (rePolyStep hQ σRe k) (imPoly hQ)) (σRe ⟨r.val, hr⟩))
      else
        MvPolynomial.X (Sum.inr ⟨Q - 1, by omega⟩) :=
  rfl

private theorem rePolyStep_eq_of_le {Q : ℕ} (hQ : 2 ≤ Q) (μ : Fin Q → ℝ)
    {σRe : Fin (Q - 1) → MvPolynomial (Fin Q ⊕ Fin Q) ℝ}
    (hvars : ∀ a : Fin (Q - 1), ∀ s ∈ (σRe a).vars,
      Sum.elim (fun r' : Fin Q => μ (a.castLE (Nat.sub_le Q 1)) < μ r')
        (fun r' : Fin Q => μ (a.castLE (Nat.sub_le Q 1)) < μ r') s) :
    ∀ k m : ℕ, k ≤ m → ∀ r : Fin Q, rankAbove μ r < k →
      rePolyStep hQ σRe m r = rePolyStep hQ σRe k r := by
  intro k
  induction k with
  | zero =>
      intro m _ r hr
      omega
  | succ k ih =>
      intro m hkm r hr
      cases m with
      | zero => omega
      | succ m =>
          have hkm' : k ≤ m := Nat.le_of_succ_le_succ hkm
          rw [rePolyStep_succ, rePolyStep_succ]
          by_cases hrv : r.val < Q - 1
          · simp only [hrv, ↓reduceDIte]
            congr 2
            apply MvPolynomial.hom_congr_vars
            · ext x; simp
            · intro s hs _
              have hsv := hvars ⟨r.val, hrv⟩ s hs
              rcases s with r' | r'
              · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
                  Sum.elim_inl] at hsv ⊢
                have hr' : μ r < μ r' := by simpa using hsv
                have hrk : rankAbove μ r' < k :=
                  Nat.lt_of_lt_of_le (rankAbove_lt_of_lt hr') (Nat.le_of_lt_succ hr)
                exact ih m hkm' r' hrk
              · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
                  Sum.elim_inr]
            · rfl
          · simp [hrv]

private theorem imPoly_isWeightedHomogeneous {Q : ℕ} (hQ : 2 ≤ Q) (μ : Fin Q → ℝ) (r : Fin Q) :
    let wtVT : Fin (Q - 1) ⊕ Fin (Q + 1) → ℝ := Sum.elim
      (fun a => (μ (a.castLE (Nat.sub_le Q 1)))⁻¹)
      (fun k => if hk : k.val < Q - 1 then (μ ⟨k.val, by omega⟩)⁻¹ else (μ ⟨Q - 1, by omega⟩)⁻¹)
    (imPoly hQ r).IsWeightedHomogeneous wtVT (μ r)⁻¹ := by
  intro wtVT
  dsimp only [imPoly]
  split_ifs with hr
  · have h : wtVT (Sum.inr ⟨r.val, by omega⟩) = (μ r)⁻¹ := by
      simp [wtVT, hr]
    rw [← h]
    exact MvPolynomial.isWeightedHomogeneous_X ℝ wtVT _
  · have hrval : r.val = Q - 1 := by have := r.isLt; omega
    have hrlast : r = ⟨Q - 1, by omega⟩ := Fin.ext hrval
    have hnl : ¬ (Q < Q - 1) := by omega
    have h : wtVT (Sum.inr ⟨Q, by omega⟩) = (μ r)⁻¹ := by
      simp [wtVT, hnl, hrlast]
    rw [← h]
    exact MvPolynomial.isWeightedHomogeneous_X ℝ wtVT _

private theorem rePolyStep_isWeightedHomogeneous {Q : ℕ} (hQ : 2 ≤ Q) (μ : Fin Q → ℝ)
    {σRe : Fin (Q - 1) → MvPolynomial (Fin Q ⊕ Fin Q) ℝ}
    (hσ : ∀ a : Fin (Q - 1),
      (σRe a).IsWeightedHomogeneous (Sum.elim (fun i => (μ i)⁻¹) (fun i => (μ i)⁻¹))
        (μ (a.castLE (Nat.sub_le Q 1)))⁻¹) :
    let wtVT : Fin (Q - 1) ⊕ Fin (Q + 1) → ℝ := Sum.elim
      (fun a => (μ (a.castLE (Nat.sub_le Q 1)))⁻¹)
      (fun k => if hk : k.val < Q - 1 then (μ ⟨k.val, by omega⟩)⁻¹ else (μ ⟨Q - 1, by omega⟩)⁻¹)
    ∀ k : ℕ, ∀ r : Fin Q, (rePolyStep hQ σRe k r).IsWeightedHomogeneous wtVT (μ r)⁻¹ := by
  intro wtVT k
  induction k with
  | zero =>
      intro r
      exact MvPolynomial.isWeightedHomogeneous_zero ℝ wtVT _
  | succ k ih =>
      intro r
      dsimp only [rePolyStep]
      split_ifs with hr
      · rw [← MvPolynomial.smul_eq_C_mul]
        refine isWeightedHomogeneous_smul (1 / 2 : ℝ) ?_
        have hX : (MvPolynomial.X (Sum.inl ⟨r.val, hr⟩) :
            MvPolynomial (Fin (Q - 1) ⊕ Fin (Q + 1)) ℝ).IsWeightedHomogeneous wtVT (μ r)⁻¹ := by
          have hwt : wtVT (Sum.inl ⟨r.val, hr⟩) = (μ r)⁻¹ := rfl
          rw [← hwt]
          exact MvPolynomial.isWeightedHomogeneous_X ℝ wtVT _
        refine MvPolynomial.IsWeightedHomogeneous.sub hX ?_
        have hsubst : ∀ s : Fin Q ⊕ Fin Q,
            (Sum.elim (rePolyStep hQ σRe k) (imPoly hQ) s).IsWeightedHomogeneous wtVT
              (Sum.elim (fun i => (μ i)⁻¹) (fun i => (μ i)⁻¹) s) := by
          rintro (i | i)
          · exact ih i
          · exact imPoly_isWeightedHomogeneous hQ μ i
        exact isWeightedHomogeneous_aeval hsubst (hσ ⟨r.val, hr⟩)
      · have hrval : r.val = Q - 1 := by have := r.isLt; omega
        have hrlast : r = ⟨Q - 1, by omega⟩ := Fin.ext hrval
        have hnl : ¬ (Q - 1 < Q - 1) := lt_irrefl _
        have h : wtVT (Sum.inr ⟨Q - 1, by omega⟩) = (μ r)⁻¹ := by
          simp [wtVT, hnl, hrlast]
        rw [← h]
        exact MvPolynomial.isWeightedHomogeneous_X ℝ wtVT _

private noncomputable def vDeg {d m : ℕ} (e : (Fin d ⊕ Fin m) →₀ ℕ) : ℕ :=
  ∑ a : Fin d, e (Sum.inl a)

private theorem vDeg_add {d m : ℕ} (e₁ e₂ : (Fin d ⊕ Fin m) →₀ ℕ) :
    vDeg (e₁ + e₂) = vDeg e₁ + vDeg e₂ := by
  simp [vDeg, Finset.sum_add_distrib]

private theorem vDeg_single_inl {d m : ℕ} (a : Fin d) :
    vDeg (Finsupp.single (Sum.inl a : Fin d ⊕ Fin m) 1) = 1 := by
  simp [vDeg, Finsupp.single_apply]

private theorem vDeg_single_inr {d m : ℕ} (k : Fin m) :
    vDeg (Finsupp.single (Sum.inr k : Fin d ⊕ Fin m) 1) = 0 := by
  simp [vDeg, Finsupp.single_apply]

private def isOrder {d m : ℕ} (q : ℕ) (P : MvPolynomial (Fin d ⊕ Fin m) ℂ) : Prop :=
  ∀ e, P.coeff e ≠ 0 → q ≤ vDeg e

private theorem isOrder_zero {d m : ℕ} (P : MvPolynomial (Fin d ⊕ Fin m) ℂ) :
    isOrder 0 P := fun _ _ => Nat.zero_le _

private theorem zero_isOrder {d m : ℕ} (q : ℕ) :
    isOrder q (0 : MvPolynomial (Fin d ⊕ Fin m) ℂ) := by
  intro e h
  simp at h

private theorem isOrder_mono {d m : ℕ} {q₁ q₂ : ℕ} (h : q₁ ≤ q₂)
    {P : MvPolynomial (Fin d ⊕ Fin m) ℂ} (hP : isOrder q₂ P) : isOrder q₁ P :=
  fun e he => h.trans (hP e he)

private theorem isOrder_add {d m : ℕ} {q : ℕ} {P R : MvPolynomial (Fin d ⊕ Fin m) ℂ}
    (hP : isOrder q P) (hR : isOrder q R) : isOrder q (P + R) := by
  intro e he
  have hadd : (P + R).coeff e = P.coeff e + R.coeff e := rfl
  rw [hadd] at he
  by_cases h1 : P.coeff e = 0
  · exact hR e (fun h2 => he (by rw [h1, h2, add_zero]))
  · exact hP e h1

private theorem isOrder_smul {d m : ℕ} {q : ℕ} (c : ℂ) {P : MvPolynomial (Fin d ⊕ Fin m) ℂ}
    (hP : isOrder q P) : isOrder q (c • P) := by
  intro e he
  apply hP e
  intro h0
  apply he
  simp [h0]

private theorem isOrder_sub {d m : ℕ} {q : ℕ} {P R : MvPolynomial (Fin d ⊕ Fin m) ℂ}
    (hP : isOrder q P) (hR : isOrder q R) : isOrder q (P - R) := by
  simpa [sub_eq_add_neg, neg_one_smul] using isOrder_add hP (isOrder_smul (-1 : ℂ) hR)

private theorem isOrder_sum {d m : ℕ} {q : ℕ} {κ : Type*} (S : Finset κ)
    (f : κ → MvPolynomial (Fin d ⊕ Fin m) ℂ)
    (hf : ∀ k ∈ S, isOrder q (f k)) : isOrder q (∑ k ∈ S, f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero_isOrder q
  | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact isOrder_add (hf a (Finset.mem_insert_self a S))
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem isOrder_mul {d m : ℕ} {q₁ q₂ : ℕ} {P R : MvPolynomial (Fin d ⊕ Fin m) ℂ}
    (hP : isOrder q₁ P) (hR : isOrder q₂ R) : isOrder (q₁ + q₂) (P * R) := by
  classical
  rw [P.as_sum, R.as_sum, Finset.sum_mul]
  refine isOrder_sum P.support _ fun e₁ he₁ => ?_
  rw [Finset.mul_sum]
  refine isOrder_sum R.support _ fun e₂ he₂ => ?_
  rw [MvPolynomial.monomial_mul]
  intro e he
  rw [MvPolynomial.coeff_monomial] at he
  split_ifs at he with h
  · rw [← h, vDeg_add]
    exact Nat.add_le_add (hP e₁ (MvPolynomial.mem_support_iff.mp he₁))
      (hR e₂ (MvPolynomial.mem_support_iff.mp he₂))
  · exact False.elim (he rfl)

private theorem isOrder_pderiv_inr {d m : ℕ} {q : ℕ} (k : Fin m)
    {P : MvPolynomial (Fin d ⊕ Fin m) ℂ} (hP : isOrder q P) :
    isOrder q (MvPolynomial.pderiv (Sum.inr k) P) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have hne : P.coeff (e + Finsupp.single (Sum.inr k) 1) ≠ 0 := left_ne_zero_of_mul he
  have hle := hP _ hne
  rwa [vDeg_add, vDeg_single_inr, add_zero] at hle

private theorem isOrder_pderiv_inl {d m : ℕ} {q : ℕ} (b : Fin d)
    {P : MvPolynomial (Fin d ⊕ Fin m) ℂ} (hP : isOrder (q + 1) P) :
    isOrder q (MvPolynomial.pderiv (Sum.inl b) P) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have hne : P.coeff (e + Finsupp.single (Sum.inl b) 1) ≠ 0 := left_ne_zero_of_mul he
  have hle := hP _ hne
  rw [vDeg_add, vDeg_single_inl] at hle
  omega

private noncomputable def vHomogPart {d m : ℕ} (q : ℕ)
    (P : MvPolynomial (Fin d ⊕ Fin m) ℂ) : MvPolynomial (Fin d ⊕ Fin m) ℂ :=
  ∑ e ∈ P.support with vDeg e = q, MvPolynomial.monomial e (P.coeff e)

private theorem coeff_vHomogPart {d m : ℕ} (q : ℕ)
    (P : MvPolynomial (Fin d ⊕ Fin m) ℂ) (e : (Fin d ⊕ Fin m) →₀ ℕ) :
    (vHomogPart q P).coeff e = if vDeg e = q then P.coeff e else 0 := by
  classical
  rw [vHomogPart, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases h : vDeg e = q
  · by_cases he : e ∈ P.support
    · have hmem : e ∈ P.support.filter (fun u => vDeg u = q) :=
        Finset.mem_filter.mpr ⟨he, h⟩
      rw [Finset.sum_eq_single e]
      · simp [h]
      · intro u _ hue
        simp [hue]
      · intro hnot
        exact False.elim (hnot hmem)
    · have hc0 : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
      rw [Finset.sum_eq_zero]
      · simp [h, hc0]
      · intro u hu
        have hu_supp := (Finset.mem_filter.mp hu).1
        have hue : u ≠ e := fun heq => he (heq ▸ hu_supp)
        simp [hue]
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro u hu
      have hu_deg := (Finset.mem_filter.mp hu).2
      have hue : u ≠ e := fun heq => h (heq ▸ hu_deg)
      simp [hue]

private theorem vHomogPart_add {d m : ℕ} (q : ℕ)
    (P R : MvPolynomial (Fin d ⊕ Fin m) ℂ) :
    vHomogPart q (P + R) = vHomogPart q P + vHomogPart q R := by
  apply MvPolynomial.ext
  intro e
  have h1 : (P + R).coeff e = P.coeff e + R.coeff e := rfl
  have h2 : (vHomogPart q P + vHomogPart q R).coeff e =
      (vHomogPart q P).coeff e + (vHomogPart q R).coeff e := rfl
  rw [coeff_vHomogPart, h1, h2, coeff_vHomogPart, coeff_vHomogPart]
  split_ifs <;> simp

private theorem vHomogPart_isWeightedHomogeneous {d m : ℕ} (q : ℕ)
    {w : Fin d ⊕ Fin m → ℝ} {t : ℝ} {P : MvPolynomial (Fin d ⊕ Fin m) ℂ}
    (hP : P.IsWeightedHomogeneous w t) :
    (vHomogPart q P).IsWeightedHomogeneous w t := by
  classical
  refine isWeightedHomogeneous_sum _ _ fun e he => ?_
  exact MvPolynomial.isWeightedHomogeneous_monomial w e (P.coeff e)
    (hP (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp he).1))

private theorem vHomogPart_eq_zero_of_isOrder {d m : ℕ} {q r : ℕ} (hrq : r < q)
    {P : MvPolynomial (Fin d ⊕ Fin m) ℂ} (hP : isOrder q P) :
    vHomogPart r P = 0 := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_vHomogPart, MvPolynomial.coeff_zero]
  split_ifs with he
  · by_contra hc
    have := hP e hc
    omega
  · rfl

private theorem vHomogPart_eq_self {d m : ℕ} {q : ℕ}
    {P : MvPolynomial (Fin d ⊕ Fin m) ℂ}
    (hP : ∀ e, P.coeff e ≠ 0 → vDeg e = q) :
    vHomogPart q P = P := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_vHomogPart]
  split_ifs with he
  · rfl
  · by_contra hne
    exact he (hP e (Ne.symm hne))

private theorem isOrder_sub_vHomogPart {d m : ℕ} {q : ℕ}
    {P : MvPolynomial (Fin d ⊕ Fin m) ℂ} (hP : isOrder q P) :
    isOrder (q + 1) (P - vHomogPart q P) := by
  intro e he
  rw [MvPolynomial.coeff_sub, coeff_vHomogPart] at he
  by_cases hdeg : vDeg e = q
  · simp [hdeg] at he
  · have hc0 : P.coeff e ≠ 0 := by simpa [hdeg] using he
    have := hP e hc0
    omega

private theorem aeval_zero_X_eq_vHomogPart_zero {d m : ℕ}
    (P : MvPolynomial (Fin d ⊕ Fin m) ℂ) :
    MvPolynomial.rename Sum.inr
        (MvPolynomial.aeval (Sum.elim 0 MvPolynomial.X) P) =
      vHomogPart 0 P := by
  classical
  have hcomp :
      (MvPolynomial.rename (Sum.inr : Fin m → Fin d ⊕ Fin m)).comp
        (MvPolynomial.aeval (Sum.elim (0 : Fin d → MvPolynomial (Fin m) ℂ) MvPolynomial.X)) =
        MvPolynomial.aeval (Sum.elim (0 : Fin d → MvPolynomial (Fin d ⊕ Fin m) ℂ)
          fun k => MvPolynomial.X (Sum.inr k)) := by
    apply MvPolynomial.algHom_ext
    rintro (a | k) <;> simp
  change ((MvPolynomial.rename Sum.inr).comp
      (MvPolynomial.aeval (Sum.elim 0 MvPolynomial.X))) P = vHomogPart 0 P
  rw [hcomp]
  conv_lhs => rw [P.as_sum, map_sum]
  dsimp only [vHomogPart]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul',
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  by_cases he0 : vDeg e = 0
  · have he_inl : ∀ a : Fin d, e (Sum.inl a) = 0 := fun a => by
      have hle : e (Sum.inl a) ≤ vDeg e :=
        Finset.single_le_sum (fun x _ => Nat.zero_le (e (Sum.inl x))) (Finset.mem_univ a)
      omega
    have h1 : (∏ a : Fin d, Sum.elim (0 : Fin d → MvPolynomial (Fin d ⊕ Fin m) ℂ)
        (fun k => MvPolynomial.X (Sum.inr k)) (Sum.inl a) ^ e (Sum.inl a)) = 1 :=
      Finset.prod_eq_one fun a _ => by simp [he_inl a]
    have h2 : (∏ k : Fin m, Sum.elim (0 : Fin d → MvPolynomial (Fin d ⊕ Fin m) ℂ)
        (fun k => MvPolynomial.X (Sum.inr k)) (Sum.inr k) ^ e (Sum.inr k)) =
        MvPolynomial.monomial e 1 := by
      have hprod : (∏ k : Fin m, (MvPolynomial.X (Sum.inr k) : MvPolynomial (Fin d ⊕ Fin m) ℂ) ^
          e (Sum.inr k)) =
          ∏ s : Fin d ⊕ Fin m, (MvPolynomial.X s : MvPolynomial (Fin d ⊕ Fin m) ℂ) ^ e s := by
        rw [Fintype.prod_sum_type]
        have h1' : (∏ a : Fin d, (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin d ⊕ Fin m) ℂ) ^
            e (Sum.inl a)) = 1 :=
          Finset.prod_eq_one fun a _ => by simp [he_inl a]
        rw [h1', one_mul]
      simpa [Sum.elim_inr] using hprod.trans
        (MvPolynomial.monomial_eq.trans (by simp [Finsupp.prod_fintype])).symm
    rw [h1, one_mul, h2, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, if_pos he0]
  · have hex : ∃ a : Fin d, 0 < e (Sum.inl a) := by
      by_contra hnone
      push Not at hnone
      exact he0 (Finset.sum_eq_zero fun a _ => Nat.eq_zero_of_le_zero (hnone a))
    obtain ⟨a, ha⟩ := hex
    have h0 : (∏ a' : Fin d, Sum.elim (0 : Fin d → MvPolynomial (Fin d ⊕ Fin m) ℂ)
        (fun k => MvPolynomial.X (Sum.inr k)) (Sum.inl a') ^ e (Sum.inl a')) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simp [zero_pow ha.ne'])
    rw [h0]
    simp [he0]

private theorem vHomogPart_pderiv_inl_isHomog {d m : ℕ} {q : ℕ} (k : Fin d)
    {g : MvPolynomial (Fin d ⊕ Fin m) ℂ}
    (hg : ∀ e, g.coeff e ≠ 0 → vDeg e = q) :
    ∀ e, (MvPolynomial.pderiv (Sum.inl k) g).coeff e ≠ 0 → vDeg e = q - 1 := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have hne : g.coeff (e + Finsupp.single (Sum.inl k) 1) ≠ 0 := left_ne_zero_of_mul he
  have hdeg := hg _ hne
  rw [vDeg_add, vDeg_single_inl] at hdeg
  omega

private theorem euler_vHomog {d m : ℕ} (q : ℕ) {g : MvPolynomial (Fin d ⊕ Fin m) ℂ}
    (hg : ∀ e, g.coeff e ≠ 0 → vDeg e = q) :
    (∑ j : Fin d, MvPolynomial.X (Sum.inl j) * MvPolynomial.pderiv (Sum.inl j) g) =
      (q : ℂ) • g := by
  classical
  conv_lhs =>
    arg 2; ext j
    rw [g.as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [g.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_deg : vDeg e = q := hg e (MvPolynomial.mem_support_iff.mp he)
  have hterm : ∀ j : Fin d,
      MvPolynomial.X (Sum.inl j) * MvPolynomial.pderiv (Sum.inl j)
        (MvPolynomial.monomial e (g.coeff e)) =
        (e (Sum.inl j) : ℂ) • MvPolynomial.monomial e (g.coeff e) := by
    intro j
    rw [MvPolynomial.X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul ℂ]
  simp_rw [hterm, ← Finset.sum_smul]
  have hsum : (∑ j : Fin d, (e (Sum.inl j) : ℂ)) = (q : ℂ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast he_deg
  rw [hsum]

private theorem isOrder_succ_of_pderiv_inl_isOrder {d m : ℕ} {q : ℕ}
    {H : MvPolynomial (Fin d ⊕ Fin m) ℂ}
    (hH : isOrder (q + 1) H)
    (hp : ∀ k : Fin d, isOrder (q + 1) (MvPolynomial.pderiv (Sum.inl k) H)) :
    isOrder (q + 2) H := by
  intro e he
  have h1 := hH e he
  by_contra hlt
  have hdeg : vDeg e = q + 1 := by omega
  have hex : ∃ k : Fin d, 1 ≤ e (Sum.inl k) := by
    by_contra hnone
    push Not at hnone
    have h0 : vDeg e = 0 := Finset.sum_eq_zero fun k _ => by have := hnone k; omega
    omega
  obtain ⟨k, hk⟩ := hex
  let e' : (Fin d ⊕ Fin m) →₀ ℕ := e - Finsupp.single (Sum.inl k) 1
  have he' : e' + Finsupp.single (Sum.inl k) 1 = e := by
    ext s
    rcases s with a | l
    · by_cases ha : a = k
      · subst ha; simp [e', Nat.sub_add_cancel hk]
      · simp [e', Finsupp.single_apply, ha]
    · simp [e', Finsupp.single_apply]
  have hv' : vDeg e' = q := by
    have hadd := congrArg vDeg he'
    rw [vDeg_add, vDeg_single_inl, hdeg] at hadd
    omega
  have hc0 : (MvPolynomial.pderiv (Sum.inl k) H).coeff e' = 0 := by
    by_contra hnz
    have hle := hp k e' hnz
    omega
  rw [MvPolynomial.coeff_pderiv, he'] at hc0
  have hk_ne : ((e' (Sum.inl k) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e' (Sum.inl k))
  exact he ((mul_eq_zero.mp hc0).resolve_right hk_ne)

private theorem chain_frame_aux {Q d m : ℕ}
    (toVT : Poly (Fin Q) →ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin m) ℂ)
    (fromVT : MvPolynomial (Fin d ⊕ Fin m) ℂ →ₐ[ℂ] Poly (Fin Q))
    (htoVT_fromVT : ∀ P, toVT (fromVT P) = P)
    (dbarF : Fin d → Poly (Fin Q) → Poly (Fin Q))
    (hdbarF_C : ∀ b c, dbarF b (MvPolynomial.C c) = 0)
    (hdbarF_add : ∀ b p q, dbarF b (p + q) = dbarF b p + dbarF b q)
    (hdbarF_mul : ∀ b p q, dbarF b (p * q) = dbarF b p * q + p * dbarF b q)
    (S_poly : Fin d → Poly (Fin Q))
    (tPoly : Fin m → Poly (Fin Q))
    (hfrom_inl : ∀ a : Fin d, fromVT (MvPolynomial.X (Sum.inl a)) = S_poly a)
    (hfrom_inr : ∀ k : Fin m, fromVT (MvPolynomial.X (Sum.inr k)) = tPoly k)
    (hdbarF_S : ∀ b a : Fin d, dbarF b (S_poly a) = if a = b then 1 else 0)
    (b : Fin d) (P : MvPolynomial (Fin d ⊕ Fin m) ℂ) :
    toVT (dbarF b (fromVT P)) =
      MvPolynomial.pderiv (Sum.inl b) P +
        ∑ k : Fin m, toVT (dbarF b (tPoly k)) * MvPolynomial.pderiv (Sum.inr k) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have hfromC : fromVT (MvPolynomial.C c) = MvPolynomial.C c := by simp
      rw [hfromC, hdbarF_C, map_zero, MvPolynomial.pderiv_C]
      simp [MvPolynomial.pderiv_C]
  | add P R hP hR =>
      simp only [map_add, hdbarF_add, hP, hR, mul_add, Finset.sum_add_distrib]
      abel
  | mul_X P s hP =>
      rw [map_mul, hdbarF_mul, map_add, map_mul, map_mul, hP, htoVT_fromVT P,
        htoVT_fromVT (MvPolynomial.X s)]
      simp_rw [MvPolynomial.pderiv_mul]
      cases s with
      | inl a =>
          have hdf : toVT (dbarF b (fromVT (MvPolynomial.X (Sum.inl a)))) =
              if a = b then 1 else 0 := by
            rw [hfrom_inl, hdbarF_S]
            split_ifs <;> simp
          rw [hdf]
          have hpd1 : MvPolynomial.pderiv (Sum.inl b) (MvPolynomial.X (Sum.inl a) :
              MvPolynomial (Fin d ⊕ Fin m) ℂ) = if a = b then 1 else 0 := by
            rw [MvPolynomial.pderiv_X]
            by_cases hab : a = b
            · simp [hab]
            · simp [hab, Ne.symm hab]
          have hpd2 : ∀ k : Fin m,
              MvPolynomial.pderiv (Sum.inr k) (MvPolynomial.X (Sum.inl a) :
                MvPolynomial (Fin d ⊕ Fin m) ℂ) = 0 := fun k => by
            rw [MvPolynomial.pderiv_X]; simp
          simp only [hpd1, hpd2, mul_zero, add_zero]
          have hsum_l :
              (∑ k : Fin m, toVT (dbarF b (tPoly k)) * MvPolynomial.pderiv (Sum.inr k) P) *
                  MvPolynomial.X (Sum.inl a) =
                ∑ k : Fin m, MvPolynomial.X (Sum.inl a) * toVT (dbarF b (tPoly k)) *
                  MvPolynomial.pderiv (Sum.inr k) P := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
          by_cases hab : a = b
          · subst hab
            simp only [↓reduceIte, mul_one, add_mul, hsum_l]
            ring
          · simp only [hab, ↓reduceIte, mul_zero, add_zero, add_mul, hsum_l]
            ring
      | inr k₀ =>
          have hdf : toVT (dbarF b (fromVT (MvPolynomial.X (Sum.inr k₀)))) =
              toVT (dbarF b (tPoly k₀)) := by
            rw [hfrom_inr]
          rw [hdf]
          have hpd1 : MvPolynomial.pderiv (Sum.inl b) (MvPolynomial.X (Sum.inr k₀) :
              MvPolynomial (Fin d ⊕ Fin m) ℂ) = 0 := by
            rw [MvPolynomial.pderiv_X]; simp
          have hpd2 : ∀ k : Fin m,
              MvPolynomial.pderiv (Sum.inr k) (MvPolynomial.X (Sum.inr k₀) :
                MvPolynomial (Fin d ⊕ Fin m) ℂ) = if k = k₀ then 1 else 0 := fun k => by
            rw [MvPolynomial.pderiv_X]
            by_cases hk : k = k₀
            · simp [hk]
            · simp [hk, Ne.symm hk]
          simp only [hpd1, mul_zero, add_zero, hpd2, mul_add]
          have hsum_1 : (∑ x : Fin m, toVT (dbarF b (tPoly x)) *
              (MvPolynomial.pderiv (Sum.inr x) P * MvPolynomial.X (Sum.inr k₀))) =
              (∑ k : Fin m, toVT (dbarF b (tPoly k)) * MvPolynomial.pderiv (Sum.inr k) P) *
                MvPolynomial.X (Sum.inr k₀) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => by ring
          have hsum_2 : (∑ x : Fin m, toVT (dbarF b (tPoly x)) *
              (P * (if x = k₀ then 1 else 0))) = P * toVT (dbarF b (tPoly k₀)) := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            exact mul_comm _ P
          rw [Finset.sum_add_distrib, hsum_1, hsum_2]
          ring

private theorem chain_0_aux {Q d m : ℕ}
    (toVT : Poly (Fin Q) →ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin m) ℂ)
    (fromVT : MvPolynomial (Fin d ⊕ Fin m) ℂ →ₐ[ℂ] Poly (Fin Q))
    (htoVT_fromVT : ∀ P, toVT (fromVT P) = P)
    (dbar0 : Poly (Fin Q) → Poly (Fin Q))
    (hdbar0_C : ∀ c, dbar0 (MvPolynomial.C c) = 0)
    (hdbar0_add : ∀ p q, dbar0 (p + q) = dbar0 p + dbar0 q)
    (hdbar0_mul : ∀ p q, dbar0 (p * q) = dbar0 p * q + p * dbar0 q)
    (S_poly : Fin d → Poly (Fin Q))
    (tPoly : Fin m → Poly (Fin Q))
    (hfrom_inl : ∀ a : Fin d, fromVT (MvPolynomial.X (Sum.inl a)) = S_poly a)
    (hfrom_inr : ∀ k : Fin m, fromVT (MvPolynomial.X (Sum.inr k)) = tPoly k)
    (hdbar0_S : ∀ a : Fin d, dbar0 (S_poly a) = 0)
    (P : MvPolynomial (Fin d ⊕ Fin m) ℂ) :
    toVT (dbar0 (fromVT P)) =
      ∑ k : Fin m, toVT (dbar0 (tPoly k)) * MvPolynomial.pderiv (Sum.inr k) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have hfromC : fromVT (MvPolynomial.C c) = MvPolynomial.C c := by simp
      rw [hfromC, hdbar0_C, map_zero]
      simp [MvPolynomial.pderiv_C]
  | add P R hP hR =>
      simp only [map_add, hdbar0_add, hP, hR, mul_add, Finset.sum_add_distrib]
  | mul_X P s hP =>
      rw [map_mul, hdbar0_mul, map_add, map_mul, map_mul, hP, htoVT_fromVT P,
        htoVT_fromVT (MvPolynomial.X s)]
      simp_rw [MvPolynomial.pderiv_mul]
      cases s with
      | inl a =>
          have hdf : toVT (dbar0 (fromVT (MvPolynomial.X (Sum.inl a)))) = 0 := by
            rw [hfrom_inl, hdbar0_S, map_zero]
          have hpd : ∀ k : Fin m,
              MvPolynomial.pderiv (Sum.inr k) (MvPolynomial.X (Sum.inl a) :
                MvPolynomial (Fin d ⊕ Fin m) ℂ) = 0 := fun k => by
            rw [MvPolynomial.pderiv_X]; simp
          simp only [hdf, mul_zero, add_zero, hpd, mul_add, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      | inr k₀ =>
          have hdf : toVT (dbar0 (fromVT (MvPolynomial.X (Sum.inr k₀)))) =
              toVT (dbar0 (tPoly k₀)) := by
            rw [hfrom_inr]
          have hpd : ∀ k : Fin m,
              MvPolynomial.pderiv (Sum.inr k) (MvPolynomial.X (Sum.inr k₀) :
                MvPolynomial (Fin d ⊕ Fin m) ℂ) = if k = k₀ then 1 else 0 := fun k => by
            rw [MvPolynomial.pderiv_X]
            by_cases hk : k = k₀
            · simp [hk]
            · simp [hk, Ne.symm hk]
          rw [hdf]
          simp only [hpd, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun k _ => by ring
          · ring

private theorem step4_closed_aux {Q d m : ℕ} {μinv : Fin Q → ℝ} {wtV : Fin d → ℝ}
    {wtVT : Fin d ⊕ Fin m → ℝ} {τ : ℝ}
    (toVT : Poly (Fin Q) →ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin m) ℂ)
    (fromVT : MvPolynomial (Fin d ⊕ Fin m) ℂ →ₐ[ℂ] Poly (Fin Q))
    (hfromVT_toVT : ∀ p, fromVT (toVT p) = p)
    (htoVT_hom : ∀ w p, p ∈ Hclass μinv w → (toVT p).IsWeightedHomogeneous wtVT w)
    (dbarF : Fin d → Poly (Fin Q) → Poly (Fin Q))
    (hdbarF_add : ∀ b p q, dbarF b (p + q) = dbarF b p + dbarF b q)
    (hdbarF_hom : ∀ b {w : ℝ} {p : Poly (Fin Q)}, p ∈ Hclass μinv w → dbarF b p ∈ Hclass μinv (w - wtV b))
    (hcomm : ∀ k j p, dbarF k (dbarF j p) = dbarF j (dbarF k p))
    (A : Fin d → Fin m → MvPolynomial (Fin d ⊕ Fin m) ℂ)
    (hA : ∀ b P, toVT (dbarF b (fromVT P)) =
      MvPolynomial.pderiv (Sum.inl b) P + ∑ k : Fin m, A b k * MvPolynomial.pderiv (Sum.inr k) P)
    (q : ℕ) (Fq : Poly (Fin Q))
    (hFq_hom : Fq ∈ Hclass μinv τ)
    (hFq_ord : ∀ j : Fin d, isOrder q (toVT (dbarF j Fq))) :
    let gq : Fin d → MvPolynomial (Fin d ⊕ Fin m) ℂ := fun j => vHomogPart q (toVT (dbarF j Fq))
    (∀ j : Fin d, (gq j).IsWeightedHomogeneous wtVT (τ - wtV j)) ∧
    (∀ j : Fin d, ∀ e, (gq j).coeff e ≠ 0 → vDeg e = q) ∧
    (∀ j : Fin d, isOrder (q + 1) (toVT (dbarF j Fq) - gq j)) ∧
    (∀ k j : Fin d,
      MvPolynomial.pderiv (Sum.inl k) (gq j) = MvPolynomial.pderiv (Sum.inl j) (gq k)) := by
  intro gq
  have hgq_hom : ∀ j : Fin d, (gq j).IsWeightedHomogeneous wtVT (τ - wtV j) := fun j =>
    vHomogPart_isWeightedHomogeneous q (htoVT_hom _ _ (hdbarF_hom j hFq_hom))
  have hgq_deg : ∀ j : Fin d, ∀ e, (gq j).coeff e ≠ 0 → vDeg e = q := by
    intro j e he
    rw [coeff_vHomogPart] at he
    by_contra hne
    simp [hne] at he
  have hgq_rem : ∀ j : Fin d, isOrder (q + 1) (toVT (dbarF j Fq) - gq j) := fun j =>
    isOrder_sub_vHomogPart (hFq_ord j)
  have hgq_closed : ∀ k j : Fin d,
      MvPolynomial.pderiv (Sum.inl k) (gq j) = MvPolynomial.pderiv (Sum.inl j) (gq k) := by
    intro k j
    rcases q with _ | q'
    · have h0 : ∀ a b : Fin d, MvPolynomial.pderiv (Sum.inl a) (gq b) = 0 := by
        intro a b
        apply MvPolynomial.ext
        intro e
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
        by_contra hne
        have hc : (gq b).coeff (e + Finsupp.single (Sum.inl a) 1) ≠ 0 :=
          left_ne_zero_of_mul hne
        have hdeg := hgq_deg b _ hc
        rw [vDeg_add, vDeg_single_inl] at hdeg
        omega
      rw [h0 k j, h0 j k]
    · have hexp : ∀ a b : Fin d,
          vHomogPart q' (toVT (dbarF a (dbarF b Fq))) =
            MvPolynomial.pderiv (Sum.inl a) (gq b) := by
        intro a b
        let rb := toVT (dbarF b Fq) - gq b
        have hsplit : dbarF b Fq = fromVT (gq b) + fromVT rb := by
          rw [← map_add, add_sub_cancel, hfromVT_toVT]
        have hder : toVT (dbarF a (dbarF b Fq)) =
            MvPolynomial.pderiv (Sum.inl a) (gq b) +
              ((∑ l : Fin m, A a l * MvPolynomial.pderiv (Sum.inr l) (gq b)) +
                toVT (dbarF a (fromVT rb))) := by
          conv_lhs => rw [hsplit]
          rw [hdbarF_add, map_add, hA a (gq b)]
          ring
        have herr1 : isOrder (q' + 1)
            (∑ l : Fin m, A a l * MvPolynomial.pderiv (Sum.inr l) (gq b)) := by
          refine isOrder_sum Finset.univ _ fun l _ => ?_
          have hgb_ord : isOrder (q' + 1) (gq b) := fun e he => (hgq_deg b e he).ge
          exact Nat.zero_add (q' + 1) ▸ isOrder_mul (isOrder_zero (A a l)) (isOrder_pderiv_inr l hgb_ord)
        have herr2 : isOrder (q' + 1) (toVT (dbarF a (fromVT rb))) := by
          rw [hA a rb]
          refine isOrder_add (isOrder_pderiv_inl a (hgq_rem b)) ?_
          refine isOrder_sum Finset.univ _ fun l _ => ?_
          exact Nat.zero_add (q' + 1) ▸ isOrder_mul (isOrder_zero (A a l))
            (isOrder_pderiv_inr l (isOrder_mono (Nat.le_succ _) (hgq_rem b)))
        have herr : isOrder (q' + 1)
            ((∑ l : Fin m, A a l * MvPolynomial.pderiv (Sum.inr l) (gq b)) +
              toVT (dbarF a (fromVT rb))) := isOrder_add herr1 herr2
        rw [hder, vHomogPart_add, vHomogPart_eq_zero_of_isOrder (Nat.lt_succ_self q') herr,
          add_zero]
        exact vHomogPart_eq_self (vHomogPart_pderiv_inl_isHomog a (hgq_deg b))
      rw [← hexp k j, ← hexp j k, hcomm k j Fq]
  exact ⟨hgq_hom, hgq_deg, hgq_rem, hgq_closed⟩

private theorem step5_euler_aux {Q d m : ℕ} {μinv : Fin Q → ℝ} {wtV : Fin d → ℝ}
    {wtVT : Fin d ⊕ Fin m → ℝ} (hwtVT_inl : ∀ j : Fin d, wtVT (Sum.inl j) = wtV j)
    {τ : ℝ} {F : Poly (Fin Q)}
    (toVT : Poly (Fin Q) →ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin m) ℂ)
    (fromVT : MvPolynomial (Fin d ⊕ Fin m) ℂ →ₐ[ℂ] Poly (Fin Q))
    (hfromVT_toVT : ∀ p, fromVT (toVT p) = p)
    (htoVT_fromVT : ∀ P, toVT (fromVT P) = P)
    (htoVT_hom : ∀ w p, p ∈ Hclass μinv w → (toVT p).IsWeightedHomogeneous wtVT w)
    (hfromVT_hom : ∀ w P, P.IsWeightedHomogeneous wtVT w → fromVT P ∈ Hclass μinv w)
    (dbarF : Fin d → Poly (Fin Q) → Poly (Fin Q))
    (dbar0 : Poly (Fin Q) → Poly (Fin Q))
    (hdbarF_C : ∀ b c, dbarF b (MvPolynomial.C c) = 0)
    (hdbarF_add : ∀ b p q, dbarF b (p + q) = dbarF b p + dbarF b q)
    (hdbarF_mul : ∀ b p q, dbarF b (p * q) = dbarF b p * q + p * dbarF b q)
    (hdbar0_C : ∀ c, dbar0 (MvPolynomial.C c) = 0)
    (hdbar0_add : ∀ p q, dbar0 (p + q) = dbar0 p + dbar0 q)
    (hdbar0_mul : ∀ p q, dbar0 (p * q) = dbar0 p * q + p * dbar0 q)
    (hdbarF_hom : ∀ b {w : ℝ} {p : Poly (Fin Q)}, p ∈ Hclass μinv w → dbarF b p ∈ Hclass μinv (w - wtV b))
    (hcomm_jj : ∀ k j p, dbarF k (dbarF j p) = dbarF j (dbarF k p))
    (hcomm_0j : ∀ j p, dbar0 (dbarF j p) = dbarF j (dbar0 p))
    (A : Fin d → Fin m → MvPolynomial (Fin d ⊕ Fin m) ℂ)
    (hA : ∀ b P, toVT (dbarF b (fromVT P)) =
      MvPolynomial.pderiv (Sum.inl b) P + ∑ k : Fin m, A b k * MvPolynomial.pderiv (Sum.inr k) P)
    (B : Fin m → MvPolynomial (Fin d ⊕ Fin m) ℂ)
    (hB : ∀ P, toVT (dbar0 (fromVT P)) = ∑ k : Fin m, B k * MvPolynomial.pderiv (Sum.inr k) P)
    (q : ℕ) (Fq : Poly (Fin Q))
    (hFq_hom : Fq ∈ Hclass μinv τ)
    (hFq_N : isOrder 1 (toVT (Fq - F)))
    (hFq_ord : ∀ j : Fin d, isOrder q (toVT (dbarF j Fq)))
    (hFq_0 : isOrder (q + 1) (toVT (dbar0 Fq))) :
    ∃ Fq1 : Poly (Fin Q),
      Fq1 ∈ Hclass μinv τ ∧
      isOrder 1 (toVT (Fq1 - F)) ∧
      (∀ j : Fin d, isOrder (q + 1) (toVT (dbarF j Fq1))) ∧
      isOrder (q + 2) (toVT (dbar0 Fq1)) := by
  let gq : Fin d → MvPolynomial (Fin d ⊕ Fin m) ℂ :=
    fun j => vHomogPart q (toVT (dbarF j Fq))
  obtain ⟨hgq_hom, hgq_deg, hgq_rem, hgq_closed⟩ :=
    step4_closed_aux toVT fromVT hfromVT_toVT htoVT_hom dbarF hdbarF_add hdbarF_hom hcomm_jj A hA q Fq
      hFq_hom hFq_ord
  let G_vt : MvPolynomial (Fin d ⊕ Fin m) ℂ :=
    ((1 : ℂ) / ((q : ℂ) + 1)) • ∑ j : Fin d, MvPolynomial.X (Sum.inl j) * gq j
  let g : Poly (Fin Q) := fromVT G_vt
  let Fq1 : Poly (Fin Q) := Fq - g
  have hG_hom : G_vt.IsWeightedHomogeneous wtVT τ := by
    refine isWeightedHomogeneous_smul _ (isWeightedHomogeneous_sum Finset.univ _ fun j _ => ?_)
    have hXj : (MvPolynomial.X (Sum.inl j) :
        MvPolynomial (Fin d ⊕ Fin m) ℂ).IsWeightedHomogeneous wtVT (wtV j) := by
      rw [← hwtVT_inl j]
      exact MvPolynomial.isWeightedHomogeneous_X ℂ wtVT (Sum.inl j)
    have hwt : wtV j + (τ - wtV j) = τ := by ring
    rw [← hwt]
    exact hXj.mul (hgq_hom j)
  have hg_hom : g ∈ Hclass μinv τ := hfromVT_hom τ G_vt hG_hom
  have hFq1_hom : Fq1 ∈ Hclass μinv τ := hclass_sub hFq_hom hg_hom
  have hG_ord : isOrder (q + 1) G_vt := by
    refine isOrder_smul _ (isOrder_sum Finset.univ _ fun j _ => ?_)
    have hXj : isOrder 1 (MvPolynomial.X (Sum.inl j) :
        MvPolynomial (Fin d ⊕ Fin m) ℂ) := by
      intro e he
      rw [MvPolynomial.coeff_X] at he
      split_ifs at he with h
      · subst h; rw [vDeg_single_inl]
      · exact False.elim (he rfl)
    have hgj : isOrder q (gq j) := fun e he => (hgq_deg j e he).ge
    exact Nat.add_comm 1 q ▸ isOrder_mul hXj hgj
  have hFq1_N : isOrder 1 (toVT (Fq1 - F)) := by
    have heq : Fq1 - F = (Fq - F) - g := by dsimp only [Fq1]; ring
    rw [heq, map_sub, htoVT_fromVT]
    exact isOrder_sub hFq_N (isOrder_mono (by omega : 1 ≤ q + 1) hG_ord)
  have hG_pderiv : ∀ k : Fin d, MvPolynomial.pderiv (Sum.inl k) G_vt = gq k := by
    intro k
    dsimp only [G_vt]
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, ← MvPolynomial.smul_eq_C_mul,
      map_sum]
    have hsum_step : (∑ j : Fin d, MvPolynomial.pderiv (Sum.inl k)
        (MvPolynomial.X (Sum.inl j) * gq j)) = ((q : ℂ) + 1) • gq k := by
      have hterm : ∀ j : Fin d,
          MvPolynomial.pderiv (Sum.inl k) (MvPolynomial.X (Sum.inl j) * gq j) =
            (if j = k then gq k else 0) +
              MvPolynomial.X (Sum.inl j) * MvPolynomial.pderiv (Sum.inl j) (gq k) := by
        intro j
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, hgq_closed k j]
        by_cases hjk : j = k
        · subst hjk
          dsimp only [gq]
          simp [add_comm]
        · have hne : (Sum.inl j : Fin d ⊕ Fin m) ≠ Sum.inl k := by simp [hjk]
          dsimp only [gq]
          simp [hjk, hne]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [euler_vHomog q (hgq_deg k), add_smul, one_smul, add_comm]
    rw [hsum_step, smul_smul]
    have hq_ne : (q : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero q
    simp [hq_ne]
  have hFq1_ord : ∀ k : Fin d, isOrder (q + 1) (toVT (dbarF k Fq1)) := by
    intro k
    have heq : toVT (dbarF k Fq1) = (toVT (dbarF k Fq) - gq k) -
        ∑ l : Fin m, A k l * MvPolynomial.pderiv (Sum.inr l) G_vt := by
      dsimp only [Fq1]
      rw [show Fq - g = Fq + (-1 : ℂ) • g by simp [sub_eq_add_neg]]
      have hsmul : ∀ (c : ℂ) (p : Poly (Fin Q)), dbarF k (c • p) = c • dbarF k p := by
        intro c p
        rw [MvPolynomial.smul_eq_C_mul, hdbarF_mul, hdbarF_C, zero_mul, zero_add,
          ← MvPolynomial.smul_eq_C_mul]
      rw [hdbarF_add, hsmul, map_add, map_smul, neg_one_smul, ← sub_eq_add_neg]
      dsimp only [g]
      rw [hA k G_vt, hG_pderiv k]
      ring
    rw [heq]
    refine isOrder_sub (hgq_rem k) (isOrder_sum Finset.univ _ fun l _ => ?_)
    exact Nat.zero_add (q + 1) ▸ isOrder_mul (isOrder_zero (A k l)) (isOrder_pderiv_inr l hG_ord)
  have hFq1_0 : isOrder (q + 2) (toVT (dbar0 Fq1)) := by
    have h0_ord : isOrder (q + 1) (toVT (dbar0 Fq1)) := by
      dsimp only [Fq1]
      rw [show Fq - g = Fq + (-1 : ℂ) • g by simp [sub_eq_add_neg]]
      have hsmul : ∀ (c : ℂ) (p : Poly (Fin Q)), dbar0 (c • p) = c • dbar0 p := by
        intro c p
        rw [MvPolynomial.smul_eq_C_mul, hdbar0_mul, hdbar0_C, zero_mul, zero_add,
          ← MvPolynomial.smul_eq_C_mul]
      rw [hdbar0_add, hsmul, map_add, map_smul, neg_one_smul, ← sub_eq_add_neg]
      refine isOrder_sub hFq_0 ?_
      dsimp only [g]
      rw [hB G_vt]
      refine isOrder_sum Finset.univ _ fun l _ => ?_
      exact Nat.zero_add (q + 1) ▸ isOrder_mul (isOrder_zero (B l)) (isOrder_pderiv_inr l hG_ord)
    refine isOrder_succ_of_pderiv_inl_isOrder h0_ord fun k => ?_
    have hk_lhs : isOrder (q + 1) (toVT (dbarF k (dbar0 Fq1))) := by
      rw [← hcomm_0j k Fq1, ← hfromVT_toVT (dbarF k Fq1), hB (toVT (dbarF k Fq1))]
      refine isOrder_sum Finset.univ _ fun l _ => ?_
      exact Nat.zero_add (q + 1) ▸ isOrder_mul (isOrder_zero (B l)) (isOrder_pderiv_inr l (hFq1_ord k))
    have hk_eq : MvPolynomial.pderiv (Sum.inl k) (toVT (dbar0 Fq1)) =
        toVT (dbarF k (dbar0 Fq1)) -
          ∑ l : Fin m, A k l * MvPolynomial.pderiv (Sum.inr l) (toVT (dbar0 Fq1)) := by
      conv_lhs => rw [← hfromVT_toVT (dbar0 Fq1)]
      rw [htoVT_fromVT]
      conv_rhs =>
        arg 1; arg 2; rw [← hfromVT_toVT (dbar0 Fq1)]
      rw [hA k (toVT (dbar0 Fq1))]
      ring
    rw [hk_eq]
    refine isOrder_sub hk_lhs (isOrder_sum Finset.univ _ fun l _ => ?_)
    exact Nat.zero_add (q + 1) ▸ isOrder_mul (isOrder_zero (A k l)) (isOrder_pderiv_inr l h0_ord)
  exact ⟨Fq1, hFq1_hom, hFq1_N, hFq1_ord, hFq1_0⟩

end Lem75Helpers

section Lem75Data

private noncomputable def lem75_t (Q : ℕ) (hQ : 2 ≤ Q) : Fin (Q + 1) → Cn Q → ℝ := fun k u =>
  if hk : k.val < Q - 1 then (u ⟨k.val, by omega⟩).im
  else if k.val = Q - 1 then (u ⟨Q - 1, by omega⟩).re
  else (u ⟨Q - 1, by omega⟩).im

private noncomputable def lem75_tPoly (Q : ℕ) (hQ : 2 ≤ Q) : Fin (Q + 1) → Poly (Fin Q) := fun k =>
  if hk : k.val < Q - 1 then
    (-Complex.I / 2 : ℂ) • (Poly.z ⟨k.val, by omega⟩ - Poly.zbar ⟨k.val, by omega⟩)
  else if k.val = Q - 1 then
    (1 / 2 : ℂ) • (Poly.z ⟨Q - 1, by omega⟩ + Poly.zbar ⟨Q - 1, by omega⟩)
  else
    (-Complex.I / 2 : ℂ) • (Poly.z ⟨Q - 1, by omega⟩ - Poly.zbar ⟨Q - 1, by omega⟩)

private noncomputable def lem75_wtV {Q : ℕ} (μ : Fin Q → ℝ) : Fin (Q - 1) → ℝ := fun a =>
  (μ (a.castLE (Nat.sub_le Q 1)))⁻¹

private noncomputable def lem75_wtT {Q : ℕ} (hQ : 2 ≤ Q) (μ : Fin Q → ℝ) : Fin (Q + 1) → ℝ := fun k =>
  if hk : k.val < Q - 1 then (μ ⟨k.val, by omega⟩)⁻¹ else (μ ⟨Q - 1, by omega⟩)⁻¹

private noncomputable def lem75_wtVT {Q : ℕ} (hQ : 2 ≤ Q) (μ : Fin Q → ℝ) :
    Fin (Q - 1) ⊕ Fin (Q + 1) → ℝ :=
  Sum.elim (lem75_wtV μ) (lem75_wtT hQ μ)

private noncomputable def lem75_UPoly {Q : ℕ} (S_poly : Fin (Q - 1) → Poly (Fin Q))
    (a b : Fin (Q - 1)) : Poly (Fin Q) :=
  MvPolynomial.pderiv (Sum.inl (b.castLE (Nat.sub_le Q 1))) (S_poly a)

private noncomputable def lem75_UinvPoly {Q : ℕ} (S_poly : Fin (Q - 1) → Poly (Fin Q))
    (a b : Fin (Q - 1)) : Poly (Fin Q) :=
  (Matrix.of (lem75_UPoly S_poly)).adjugate a b

private noncomputable def lem75_dbarFrame {Q : ℕ} (S_poly : Fin (Q - 1) → Poly (Fin Q))
    (b : Fin (Q - 1)) (p : Poly (Fin Q)) : Poly (Fin Q) :=
  ∑ a : Fin (Q - 1), Poly.conjPoly (lem75_UinvPoly S_poly a b) *
    MvPolynomial.pderiv (Sum.inr (a.castLE (Nat.sub_le Q 1))) p

private noncomputable def lem75_dbar0 {Q : ℕ} (hQ : 2 ≤ Q) (S_poly : Fin (Q - 1) → Poly (Fin Q))
    (p : Poly (Fin Q)) : Poly (Fin Q) :=
  let lastIdx : Fin Q := ⟨Q - 1, by omega⟩
  MvPolynomial.pderiv (Sum.inr lastIdx) p -
    ∑ b : Fin (Q - 1), Poly.conjPoly (MvPolynomial.pderiv (Sum.inl lastIdx) (S_poly b)) *
      lem75_dbarFrame S_poly b p

private noncomputable def lem75_toVT {Q : ℕ}
    (rePoly imPoly' : Fin Q → MvPolynomial (Fin (Q - 1) ⊕ Fin (Q + 1)) ℝ) :
    Poly (Fin Q) →ₐ[ℂ] MvPolynomial (Fin (Q - 1) ⊕ Fin (Q + 1)) ℂ :=
  let zPoly : Fin Q → MvPolynomial (Fin (Q - 1) ⊕ Fin (Q + 1)) ℂ := fun r =>
    MvPolynomial.map Complex.ofRealHom (rePoly r) +
      Complex.I • MvPolynomial.map Complex.ofRealHom (imPoly' r)
  let zbarPoly : Fin Q → MvPolynomial (Fin (Q - 1) ⊕ Fin (Q + 1)) ℂ := fun r =>
    MvPolynomial.map Complex.ofRealHom (rePoly r) -
      Complex.I • MvPolynomial.map Complex.ofRealHom (imPoly' r)
  MvPolynomial.aeval (Sum.elim zPoly zbarPoly)

private noncomputable def lem75_fromVT {Q : ℕ} (hQ : 2 ≤ Q)
    (S_poly : Fin (Q - 1) → Poly (Fin Q)) :
    MvPolynomial (Fin (Q - 1) ⊕ Fin (Q + 1)) ℂ →ₐ[ℂ] Poly (Fin Q) :=
  MvPolynomial.aeval (Sum.elim S_poly (lem75_tPoly Q hQ))

end Lem75Data

/-- [c84:lem:7.5] Catlin's Lemma 7.5: weighted holomorphic polynomial extension on `ℂ^Q` (`Q ≥ 1`) of a polynomial `F ∈ ℋ(τ; μ)` satisfying the tangential CR condition `Ē F = 0` along `N = {s = 0}` defined by triangular weighted polynomials `s_j = 2 Re z_j + σ_j ∈ ℋ(1/μ_j; μ)` (`1 ≤ j ≤ Q - 1`). -/
theorem lem75 {Q : ℕ} (hQ : 1 ≤ Q)
    (μ : Fin Q → ℝ) (hμ : ∀ i : Fin Q, 0 < μ i)
    (s : Fin (Q - 1) → Cn Q → ℝ)
    (hs : ∀ j : Fin (Q - 1),
      ∃ S σ : Poly (Fin Q),
        cplx (s j) = Poly.toFn S ∧
        S ∈ Hclass (fun i => (μ i)⁻¹) (μ (j.castLE (Nat.sub_le Q 1)))⁻¹ ∧
        W2.DependsOnZ {i : Fin Q | μ (j.castLE (Nat.sub_le Q 1)) < μ i} σ ∧
        ∀ z : Cn Q,
          cplx (s j) z =
            ((2 * (z (j.castLE (Nat.sub_le Q 1))).re : ℝ) : ℂ) + Poly.toFn σ z)
    {τ : ℝ} {F : Poly (Fin Q)}
    (hF : F ∈ Hclass (fun i => (μ i)⁻¹) τ)
    (hCR : ∀ E : VField Q,
      (∀ z ∈ {w : Cn Q | ∀ j : Fin (Q - 1), s j w = 0},
        E z ∈ crTangent {w : Cn Q | ∀ j : Fin (Q - 1), s j w = 0} z) →
      ∀ z ∈ {w : Cn Q | ∀ j : Fin (Q - 1), s j w = 0},
        E.applyBar (Poly.toFn F) z = 0) :
    ∃ Ftilde : Poly (Fin Q),
      Ftilde ∈ Hclass (fun i => (μ i)⁻¹) τ ∧
      Ftilde.IsHolomorphic ∧
      ∀ z ∈ {w : Cn Q | ∀ j : Fin (Q - 1), s j w = 0},
        Poly.toFn Ftilde z = Poly.toFn F z := by
  let N : Set (Cn Q) := {w : Cn Q | ∀ j : Fin (Q - 1), s j w = 0}
  by_cases hQ2 : 2 ≤ Q
  · classical
    let d : ℕ := Q - 1
    let lastIdx : Fin Q := ⟨Q - 1, by omega⟩
    let μinv : Fin Q → ℝ := fun i => (μ i)⁻¹
    have hμinv_pos : ∀ i : Fin Q, 0 < μinv i := fun i => inv_pos.mpr (hμ i)
    choose S_poly σ_poly hS_eq hS_hom hσ_dep hσ_eval using hs
    have hS_decomp : ∀ j : Fin d,
        S_poly j = Poly.z (j.castLE (Nat.sub_le Q 1)) + Poly.zbar (j.castLE (Nat.sub_le Q 1)) +
          σ_poly j := by
      intro j
      apply Poly.toFn_injective
      funext z
      rw [← hS_eq j, hσ_eval j z]
      simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar]
      congr 1
      apply Complex.ext <;> simp <;> ring
    have hσ_hom : ∀ j : Fin d, σ_poly j ∈ Hclass μinv (μ (j.castLE (Nat.sub_le Q 1)))⁻¹ := by
      intro j
      have hz : Poly.z (j.castLE (Nat.sub_le Q 1)) ∈
          Hclass μinv (μ (j.castLE (Nat.sub_le Q 1)))⁻¹ :=
        MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μinv μinv) _
      have hzbar : Poly.zbar (j.castLE (Nat.sub_le Q 1)) ∈
          Hclass μinv (μ (j.castLE (Nat.sub_le Q 1)))⁻¹ :=
        MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μinv μinv) _
      have heq : σ_poly j = S_poly j -
          (Poly.z (j.castLE (Nat.sub_le Q 1)) + Poly.zbar (j.castLE (Nat.sub_le Q 1))) := by
        rw [hS_decomp j]; ring
      rw [heq]
      exact hclass_sub (hS_hom j) (Hclass.add hz hzbar)
    have hs_zero : ∀ j : Fin d, s j 0 = 0 := by
      intro j
      have h0 : Poly.toFn (S_poly j) 0 = 0 := by
        have hpos : (0 : ℝ) < (μ (j.castLE (Nat.sub_le Q 1)))⁻¹ :=
          inv_pos.mpr (hμ _)
        exact (W3.weightVars hμ (by simpa [one_div] using hS_hom j)).2.2.2.2 hpos
      have hc : cplx (s j) 0 = 0 := by rw [hS_eq j, h0]
      exact Complex.ofReal_eq_zero.mp hc
    let t := lem75_t Q hQ2
    let tPoly := lem75_tPoly Q hQ2
    let wtV := lem75_wtV μ
    let wtT := lem75_wtT hQ2 μ
    let wtVT := lem75_wtVT hQ2 μ
    have hwtVT_pos : ∀ x : Fin d ⊕ Fin (Q + 1), 0 < wtVT x := by
      rintro (a | k)
      · exact hμinv_pos _
      · dsimp only [wtVT, lem75_wtVT, Sum.elim_inr, wtT, lem75_wtT]
        split_ifs <;> exact hμinv_pos _
    have ht_eq : ∀ k : Fin (Q + 1), cplx (t k) = Poly.toFn (tPoly k) := by
      intro k
      funext u
      dsimp only [t, tPoly, lem75_t, lem75_tPoly, cplx]
      by_cases hk1 : k.val < Q - 1
      · simp only [hk1, ↓reduceDIte, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar,
          MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sub,
          MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
        exact cplx_im_eq _
      · by_cases hk2 : k.val = Q - 1
        · simp only [hk1, ↓reduceDIte]
          simp only [hk2, ↓reduceIte, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar,
            MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_add,
            MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
          exact cplx_re_eq _
        · simp only [hk1, ↓reduceDIte]
          simp only [hk2, ↓reduceIte, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar,
            MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sub,
            MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
          exact cplx_im_eq _
    have ht_hom : ∀ k : Fin (Q + 1), tPoly k ∈ Hclass μinv (wtT k) := by
      intro k
      dsimp only [tPoly, wtT, lem75_tPoly, lem75_wtT]
      split_ifs with hk1 hk2
      · exact Hclass.smul _ (hclass_sub
          (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μinv μinv) _)
          (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μinv μinv) _))
      · exact Hclass.smul _ (Hclass.add
          (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μinv μinv) _)
          (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μinv μinv) _))
      · exact Hclass.smul _ (hclass_sub
          (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μinv μinv) _)
          (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μinv μinv) _))
    have ht_zero : ∀ k : Fin (Q + 1), t k 0 = 0 := by
      intro k; dsimp only [t, lem75_t]; split_ifs <;> simp
    let σRe : Fin d → MvPolynomial (Fin Q ⊕ Fin Q) ℝ := fun a => polyToRealMv (σ_poly a)
    have hσRe_vars : ∀ a : Fin d, ∀ x ∈ (σRe a).vars,
        Sum.elim (fun r' : Fin Q => μ (a.castLE (Nat.sub_le Q 1)) < μ r')
          (fun r' : Fin Q => μ (a.castLE (Nat.sub_le Q 1)) < μ r') x :=
      fun a => vars_polyToRealMv (hσ_dep a)
    have hσRe_hom : ∀ a : Fin d,
        (σRe a).IsWeightedHomogeneous (Sum.elim μinv μinv) (wtV a) :=
      fun a => isWeightedHomogeneous_polyToRealMv (hσ_hom a)
    let rePoly : Fin Q → MvPolynomial (Fin d ⊕ Fin (Q + 1)) ℝ := rePolyStep hQ2 σRe Q
    let imPoly' : Fin Q → MvPolynomial (Fin d ⊕ Fin (Q + 1)) ℝ := imPoly hQ2
    let Ψ : (Fin d → ℝ) × (Fin (Q + 1) → ℝ) → Cn Q := fun y =>
      Cn.mk fun r =>
        ⟨MvPolynomial.eval (Sum.elim y.1 y.2) (rePoly r),
          MvPolynomial.eval (Sum.elim y.1 y.2) (imPoly' r)⟩
    have hre_unfold : ∀ a : Fin d,
        rePoly (a.castLE (Nat.sub_le Q 1)) =
          MvPolynomial.C (1 / 2 : ℝ) *
            (MvPolynomial.X (Sum.inl a) -
              MvPolynomial.aeval (Sum.elim rePoly imPoly') (σRe a)) := by
      intro a
      let a' : Fin Q := a.castLE (Nat.sub_le Q 1)
      have ha'_lt : a'.val < Q - 1 := a.isLt
      have hrank : rankAbove μ a' < Q := rankAbove_lt μ a'
      have hstep : rePolyStep hQ2 σRe Q a' = rePolyStep hQ2 σRe (Q + 1) a' :=
        (rePolyStep_eq_of_le hQ2 μ hσRe_vars Q (Q + 1) (Nat.le_succ Q) a' hrank).symm
      change rePolyStep hQ2 σRe Q a' = _
      rw [hstep, rePolyStep_succ, dif_pos ha'_lt]
      rfl
    have hre_last : rePoly lastIdx = MvPolynomial.X (Sum.inr ⟨Q - 1, by omega⟩) := by
      have hstep : rePolyStep hQ2 σRe Q lastIdx =
          rePolyStep hQ2 σRe ((Q - 1) + 1) lastIdx := by
        rw [Nat.sub_add_cancel (by omega)]
      have hnl : ¬ (lastIdx.val < Q - 1) := by dsimp [lastIdx]; omega
      change rePolyStep hQ2 σRe Q lastIdx = _
      rw [hstep, rePolyStep_succ, dif_neg hnl]
    have hΨ_poly : DF78.IsRealPolyMap Ψ := by
      intro r
      exact ⟨⟨rePoly r, fun y => rfl⟩, ⟨imPoly' r, fun y => rfl⟩⟩
    have hΨ_right : ∀ y : (Fin d → ℝ) × (Fin (Q + 1) → ℝ),
        (fun a => s a (Ψ y), fun k => t k (Ψ y)) = y := by
      intro y
      ext1
      · funext a
        let a' : Fin Q := a.castLE (Nat.sub_le Q 1)
        have hσa := congrArg Complex.re (hσ_eval a (Ψ y))
        simp only [cplx, Complex.ofReal_re, Complex.add_re] at hσa
        rw [← eval_polyToRealMv (σ_poly a) (Ψ y)] at hσa
        have heval :
            MvPolynomial.eval (Sum.elim (fun r => (Ψ y r).re) (fun r => (Ψ y r).im)) (σRe a) =
              MvPolynomial.eval (Sum.elim y.1 y.2)
                (MvPolynomial.aeval (Sum.elim rePoly imPoly') (σRe a)) := by
          have hcomp :
              (MvPolynomial.eval (Sum.elim y.1 y.2)).comp
                (MvPolynomial.aeval (Sum.elim rePoly imPoly')).toRingHom =
                MvPolynomial.eval (Sum.elim (fun r => (Ψ y r).re) (fun r => (Ψ y r).im)) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro x; rcases x with r | r <;> simp [Ψ]
          exact (RingHom.congr_fun hcomp (σRe a)).symm
        have hre_a' : (Ψ y a').re = (1 / 2 : ℝ) * (y.1 a -
            MvPolynomial.eval (Sum.elim y.1 y.2)
              (MvPolynomial.aeval (Sum.elim rePoly imPoly') (σRe a))) := by
          change MvPolynomial.eval (Sum.elim y.1 y.2) (rePoly a') = _
          rw [hre_unfold a]
          simp
        dsimp only
        rw [hσa, heval, hre_a']
        ring
      · funext k
        dsimp only [t, lem75_t]
        split_ifs with hk1 hk2
        · change (Ψ y ⟨k.val, _⟩).im = y.2 k
          simp only [Ψ, imPoly', imPoly]
          rw [dif_pos hk1]
          simp only [MvPolynomial.eval_X, Sum.elim_inr]
        · change (Ψ y ⟨Q - 1, _⟩).re = y.2 k
          have hrl : (⟨Q - 1, by omega⟩ : Fin Q) = lastIdx := rfl
          rw [hrl]
          simp only [Ψ, hre_last, MvPolynomial.eval_X, Sum.elim_inr]
          exact congrArg y.2 (Fin.ext hk2.symm)
        · change (Ψ y ⟨Q - 1, _⟩).im = y.2 k
          simp only [Ψ, imPoly', imPoly]
          have hnl : ¬ ((⟨Q - 1, by omega⟩ : Fin Q).val < Q - 1) := by simp
          rw [dif_neg hnl]
          simp only [MvPolynomial.eval_X, Sum.elim_inr]
          have hkQ : k.val = Q := by have := k.isLt; omega
          exact congrArg y.2 (Fin.ext hkQ.symm)
    have hΘ_inj : ∀ u v : Cn Q,
        (fun a => s a u, fun k => t k u) = (fun a => s a v, fun k => t k v) → u = v := by
      intro u v huv
      have hs_eq : ∀ a : Fin d, s a u = s a v := fun a => congrFun (congrArg Prod.fst huv) a
      have ht_eq : ∀ k : Fin (Q + 1), t k u = t k v := fun k => congrFun (congrArg Prod.snd huv) k
      have him_eq : ∀ r : Fin Q, (u r).im = (v r).im := by
        intro r
        by_cases hr : r.val < Q - 1
        · have h := ht_eq ⟨r.val, by omega⟩
          simpa [t, lem75_t, hr] using h
        · have hrval : r.val = Q - 1 := by have := r.isLt; omega
          have hrlast : r = ⟨Q - 1, by omega⟩ := Fin.ext hrval
          have h := ht_eq ⟨Q, by omega⟩
          have hnl : ¬ (Q < Q - 1) := by omega
          have hne : Q ≠ Q - 1 := by omega
          simpa [t, lem75_t, hnl, hne, hrlast] using h
      have hind : ∀ m : ℕ, ∀ r : Fin Q, rankAbove μ r < m → (u r).re = (v r).re := by
        intro m
        induction m with
        | zero => intro r hr; omega
        | succ m ih =>
            intro r hrm
            by_cases hr : r.val < Q - 1
            · let a : Fin d := ⟨r.val, hr⟩
              have hsu := congrArg Complex.re (hσ_eval a u)
              have hsv := congrArg Complex.re (hσ_eval a v)
              simp only [cplx, Complex.ofReal_re, Complex.add_re] at hsu hsv
              rw [← eval_polyToRealMv (σ_poly a) u] at hsu
              rw [← eval_polyToRealMv (σ_poly a) v] at hsv
              have hev :
                  MvPolynomial.eval (Sum.elim (fun r' => (u r').re) (fun r' => (u r').im)) (σRe a) =
                    MvPolynomial.eval (Sum.elim (fun r' => (v r').re) (fun r' => (v r').im)) (σRe a) := by
                apply MvPolynomial.hom_congr_vars
                · ext x; simp
                · intro x hx _
                  have hxv := hσRe_vars a x hx
                  rcases x with r' | r'
                  · simp only [Sum.elim_inl] at hxv
                    have hr' : μ r < μ r' := by simpa [a] using hxv
                    have hrk : rankAbove μ r' < m :=
                      Nat.lt_of_lt_of_le (rankAbove_lt_of_lt hr') (Nat.le_of_lt_succ hrm)
                    simp [ih r' hrk]
                  · simp [him_eq r']
                · rfl
              have heq_s := hs_eq a
              change (u (a.castLE (Nat.sub_le Q 1))).re = (v (a.castLE (Nat.sub_le Q 1))).re
              linarith
            · have hrval : r.val = Q - 1 := by have := r.isLt; omega
              have hrlast : r = ⟨Q - 1, by omega⟩ := Fin.ext hrval
              have h := ht_eq ⟨Q - 1, by omega⟩
              have hnl : ¬ (Q - 1 < Q - 1) := lt_irrefl _
              simpa [t, lem75_t, hnl, hrlast] using h
      apply Cn.ext
      intro r
      exact Complex.ext (hind Q r (rankAbove_lt μ r)) (him_eq r)
    have hΨ_left : ∀ u : Cn Q, Ψ (fun a => s a u, fun k => t k u) = u :=
      fun u => hΘ_inj _ u (hΨ_right (fun a => s a u, fun k => t k u))
    let UPoly := lem75_UPoly S_poly
    have hUPoly_eval : ∀ w : Cn Q, ∀ a b : Fin d,
        Poly.toFn (UPoly a b) w = DF78.graphMatrixU s w a b := by
      intro w a b
      rw [DF78.graphMatrixU_apply, hS_eq a, Poly.dz_toFn]
      rfl
    have hUPoly_diag : ∀ a : Fin d, UPoly a a = 1 := by
      intro a
      dsimp only [UPoly, lem75_UPoly]
      rw [hS_decomp a, map_add, map_add]
      have h1 : MvPolynomial.pderiv (Sum.inl (a.castLE (Nat.sub_le Q 1)))
          (Poly.z (a.castLE (Nat.sub_le Q 1))) = 1 := by
        simp [Poly.z]
      have h2 : MvPolynomial.pderiv (Sum.inl (a.castLE (Nat.sub_le Q 1)))
          (Poly.zbar (a.castLE (Nat.sub_le Q 1))) = 0 := by
        simp [Poly.zbar]
      have h3 : MvPolynomial.pderiv (Sum.inl (a.castLE (Nat.sub_le Q 1))) (σ_poly a) = 0 :=
        pderivZ_eq_zero_of_notMem_dependsOnZ (hσ_dep a) (by simp)
      rw [h1, h2, h3, add_zero, add_zero]
    have hUPoly_off : ∀ a b : Fin d,
        UPoly a b ≠ 0 → a = b ∨ μ (a.castLE (Nat.sub_le Q 1)) < μ (b.castLE (Nat.sub_le Q 1)) := by
      intro a b hne
      by_cases hab : a = b
      · exact Or.inl hab
      · right
        by_contra hnl
        apply hne
        dsimp only [UPoly, lem75_UPoly]
        rw [hS_decomp a, map_add, map_add]
        have hne' : b.castLE (Nat.sub_le Q 1) ≠ a.castLE (Nat.sub_le Q 1) :=
          fun heq => hab (Fin.castLE_injective (Nat.sub_le Q 1) heq).symm
        have h1 : MvPolynomial.pderiv (Sum.inl (b.castLE (Nat.sub_le Q 1)))
            (Poly.z (a.castLE (Nat.sub_le Q 1))) = 0 := by
          simp [Poly.z, hne'.symm]
        have h2 : MvPolynomial.pderiv (Sum.inl (b.castLE (Nat.sub_le Q 1)))
            (Poly.zbar (a.castLE (Nat.sub_le Q 1))) = 0 := by
          simp [Poly.zbar]
        have h3 : MvPolynomial.pderiv (Sum.inl (b.castLE (Nat.sub_le Q 1))) (σ_poly a) = 0 :=
          pderivZ_eq_zero_of_notMem_dependsOnZ (hσ_dep a) hnl
        rw [h1, h2, h3, add_zero, add_zero]
    have hU_det : ∀ w : Cn Q, (DF78.graphMatrixU s w).det = 1 := by
      intro w
      refine det_eq_one_of_triangular (fun a => μ (a.castLE (Nat.sub_le Q 1)))
        (DF78.graphMatrixU s w) ?_ ?_
      · intro a
        rw [← hUPoly_eval w a a, hUPoly_diag a]
        simp [Poly.toFn, Poly.zeval]
      · intro a b hnz
        apply hUPoly_off a b
        intro h0
        apply hnz
        rw [← hUPoly_eval w a b, h0]
        simp [Poly.toFn, Poly.zeval]
    have hU_unit : ∀ w : Cn Q, IsUnit (DF78.graphMatrixU s w) := fun w =>
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hU_det w]; exact isUnit_one)
    let G : DF78.GraphData Q :=
      { two_le := hQ2
        s := s
        t := t
        s_poly := fun j => ⟨S_poly j, hS_eq j⟩
        t_poly := fun k => ⟨tPoly k, ht_eq k⟩
        g1 := ⟨Ψ, hΨ_poly, hΨ_left, hΨ_right⟩
        g2 := hU_unit
        s_zero := hs_zero
        t_zero := ht_zero }
    have hG_M : G.M = N := rfl
    have hUPoly_hom : ∀ a b : Fin d, UPoly a b ∈ Hclass μinv (wtV a - wtV b) :=
      fun a b => Poly.IsHomog.pderivZ (hS_hom a) _
    let UMat : Matrix (Fin d) (Fin d) (Poly (Fin Q)) := Matrix.of UPoly
    let UinvPoly := lem75_UinvPoly S_poly
    have hUinv_eval : ∀ w : Cn Q, ∀ a b : Fin d,
        Poly.toFn (UinvPoly a b) w = (G.U w)⁻¹ a b := by
      intro w a b
      let evalHom : Poly (Fin Q) →+* ℂ :=
        { toFun := fun p => Poly.toFn p w
          map_zero' := by simp [Poly.toFn, Poly.zeval]
          map_one' := by simp [Poly.toFn, Poly.zeval]
          map_add' := fun p q => by simp [Poly.toFn]
          map_mul' := fun p q => by simp [Poly.toFn] }
      have hmap : UMat.map evalHom = G.U w := by
        ext j k
        exact hUPoly_eval w j k
      have hadj : evalHom (UinvPoly a b) = (G.U w).adjugate a b := by
        rw [← hmap]
        exact congrFun (congrFun (RingHom.map_adjugate evalHom UMat) a) b
      have hinv : (G.U w)⁻¹ = (G.U w).adjugate := by
        simp [Matrix.inv_def, show (G.U w).det = 1 from hU_det w]
      rw [hinv]
      exact hadj
    have hUinv_hom : ∀ a b : Fin d, UinvPoly a b ∈ Hclass μinv (wtV a - wtV b) := by
      intro a b
      dsimp only [UinvPoly, lem75_UinvPoly]
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine isWeightedHomogeneous_sum Finset.univ _ fun σ _ => ?_
      have hzsmul : ∀ (n : ℤ) (p : Poly (Fin Q)),
          p ∈ Hclass μinv (wtV a - wtV b) → n • p ∈ Hclass μinv (wtV a - wtV b) := by
        intro n p hp
        rw [← Int.cast_smul_eq_zsmul ℂ n p]
        exact Hclass.smul (n : ℂ) hp
      refine hzsmul _ _ ?_
      by_cases hσab : σ a = b
      · have hprod : ∀ T : Finset (Fin d),
            (∏ c ∈ T, ((Matrix.of (lem75_UPoly S_poly)).updateRow b (Pi.single a 1)) (σ c) c) ∈
              Hclass μinv (∑ c ∈ T, if c = a then 0 else wtV (σ c) - wtV c) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
              simp only [Finset.prod_empty, Finset.sum_empty]
              exact MvPolynomial.isWeightedHomogeneous_one ℂ _
          | insert c T hcT ihT =>
              rw [Finset.prod_insert hcT, Finset.sum_insert hcT]
              refine Hclass.mul ?_ ihT
              by_cases hca : c = a
              · subst hca
                simp only [hσab, Matrix.updateRow_self, Pi.single_eq_same, ↓reduceIte]
                exact MvPolynomial.isWeightedHomogeneous_one ℂ _
              · have hσcb : σ c ≠ b := fun h => hca (σ.injective (h.trans hσab.symm))
                simp only [Matrix.updateRow_ne hσcb, hca, ↓reduceIte]
                exact hUPoly_hom (σ c) c
        have hp_wt := hprod Finset.univ
        have hwt_eq : (∑ c : Fin d, if c = a then 0 else wtV (σ c) - wtV c) = wtV a - wtV b := by
          have h1 : (∑ c : Fin d, if c = a then 0 else wtV (σ c) - wtV c) =
              ∑ c ∈ Finset.univ.erase a, (wtV (σ c) - wtV c) := by
            rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a)]
            simp only [↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hca : c ≠ a := (Finset.mem_erase.mp hc).1
            simp [hca]
          rw [h1, Finset.sum_sub_distrib]
          have hσ_sum : ∑ c ∈ Finset.univ.erase a, wtV (σ c) =
              ∑ r ∈ Finset.univ.erase b, wtV r := by
            refine Finset.sum_bij (fun c _ => σ c) ?_ ?_ ?_ ?_
            · intro c hc
              rw [Finset.mem_erase] at hc ⊢
              exact ⟨fun h => hc.1 (σ.injective (h.trans hσab.symm)), Finset.mem_univ _⟩
            · intro c₁ _ c₂ _ h
              exact σ.injective h
            · intro r hr
              rw [Finset.mem_erase] at hr
              refine ⟨σ.symm r, Finset.mem_erase.mpr ⟨fun h => hr.1 ?_, Finset.mem_univ _⟩, by simp⟩
              rw [← hσab, ← h]; simp
            · intro _ _; rfl
          rw [hσ_sum]
          have ha_sum := Finset.add_sum_erase Finset.univ wtV (Finset.mem_univ a)
          have hb_sum := Finset.add_sum_erase Finset.univ wtV (Finset.mem_univ b)
          linarith
        rwa [hwt_eq] at hp_wt
      · have hprod0 : (∏ c : Fin d, ((Matrix.of (lem75_UPoly S_poly)).updateRow b (Pi.single a 1)) (σ c) c) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm b)) ?_
          have hne : σ.symm b ≠ a := fun h => hσab (by rw [← h]; simp)
          simp [Matrix.updateRow_self, hne]
        rw [hprod0]
        exact zero_mem_Hclass μinv _
    let dbarFrame := lem75_dbarFrame S_poly
    let dbar0 := lem75_dbar0 hQ2 S_poly
    have hdbarFrame_toFn : ∀ b : Fin d, ∀ p : Poly (Fin Q),
        Poly.toFn (dbarFrame b p) = (G.E b).applyBar (Poly.toFn p) := by
      intro b p
      funext w
      simp only [dbarFrame, lem75_dbarFrame, Poly.toFn, Poly.zeval, map_sum, map_mul]
      change ∑ a : Fin d, Poly.toFn (Poly.conjPoly (UinvPoly a b)) w *
          Poly.toFn (MvPolynomial.pderiv (Sum.inr (a.castLE (Nat.sub_le Q 1))) p) w =
        ∑ k : Fin Q, conj (G.E b w k) * dzbar k (Poly.toFn p) w
      have hlast : (⟨Q - 1, by omega⟩ : Fin Q) = G.lastIdx := rfl
      rw [finQ_sum_split hQ2 (fun k => conj (G.E b w k) * dzbar k (Poly.toFn p) w),
        hlast, G.E_coord_lastIdx, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Poly.toFn_conjPoly, hUinv_eval w a b, G.E_coord_castLE b a w, Poly.dzbar_toFn]
    have hdbar0_toFn : ∀ p : Poly (Fin Q),
        Poly.toFn (dbar0 p) = G.E0.applyBar (Poly.toFn p) := by
      intro p
      funext w
      simp only [dbar0, lem75_dbar0, Poly.toFn, Poly.zeval, map_sub, map_sum, map_mul]
      change Poly.toFn (MvPolynomial.pderiv (Sum.inr lastIdx) p) w -
          ∑ b : Fin d, Poly.toFn (Poly.conjPoly (MvPolynomial.pderiv (Sum.inl lastIdx) (S_poly b))) w *
            Poly.toFn (dbarFrame b p) w =
        G.E0.applyBar (Poly.toFn p) w
      rw [← Poly.dzbar_toFn lastIdx p]
      have hlast : G.lastIdx = lastIdx := rfl
      have hE0_bar : G.E0.applyBar (Poly.toFn p) w =
          dzbar lastIdx (Poly.toFn p) w -
            ∑ b : Fin d, conj (dz lastIdx (cplx (s b)) w) * (G.E b).applyBar (Poly.toFn p) w := by
        rw [VField.applyBar_eq_dzbarDir, G.E0_apply w, hlast]
        have hsub : Cn.e lastIdx - ∑ b : Fin d, dz lastIdx (cplx (s b)) w • G.E b w =
            Cn.e lastIdx + (-1 : ℂ) • ∑ b : Fin d, dz lastIdx (cplx (s b)) w • G.E b w := by
          simp [sub_eq_add_neg]
        rw [hsub, dzbarDir_add_dir, dzbarDir_smul_dir]
        have hlin : ∀ T : Finset (Fin d),
            dzbarDir (∑ b ∈ T, dz lastIdx (cplx (s b)) w • G.E b w) (Poly.toFn p) w =
              ∑ b ∈ T, conj (dz lastIdx (cplx (s b)) w) * (G.E b).applyBar (Poly.toFn p) w := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp [dzbarDir]
          | insert b T hb ih =>
              rw [Finset.sum_insert hb, Finset.sum_insert hb, dzbarDir_add_dir,
                dzbarDir_smul_dir, ih, VField.applyBar_eq_dzbarDir]
        rw [hlin Finset.univ]
        simp only [map_neg, map_one, neg_one_mul]
        have hlast' : dzbarDir (Cn.e lastIdx) (Poly.toFn p) w = dzbar lastIdx (Poly.toFn p) w := rfl
        rw [hlast', sub_eq_add_neg]
      rw [hE0_bar]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Poly.toFn_conjPoly, ← Poly.dz_toFn lastIdx (S_poly b), ← hS_eq b, hdbarFrame_toFn b p]
    have hdbarFrame_hom : ∀ (b : Fin d) {w : ℝ} {p : Poly (Fin Q)},
        p ∈ Hclass μinv w → dbarFrame b p ∈ Hclass μinv (w - wtV b) := by
      intro b w p hp
      refine isWeightedHomogeneous_sum Finset.univ _ fun a _ => ?_
      have h1 : Poly.conjPoly (UinvPoly a b) ∈ Hclass μinv (wtV a - wtV b) :=
        Poly.IsHomog.conjPoly (hUinv_hom a b)
      have h2 : MvPolynomial.pderiv (Sum.inr (a.castLE (Nat.sub_le Q 1))) p ∈
          Hclass μinv (w - wtV a) :=
        Poly.IsHomog.pderivZbar hp (a.castLE (Nat.sub_le Q 1))
      have heq : (wtV a - wtV b) + (w - wtV a) = w - wtV b := by ring
      rw [← heq]
      exact Hclass.mul h1 h2
    have hdbar0_hom : ∀ {w : ℝ} {p : Poly (Fin Q)},
        p ∈ Hclass μinv w → dbar0 p ∈ Hclass μinv (w - μinv lastIdx) := by
      intro w p hp
      refine hclass_sub (Poly.IsHomog.pderivZbar hp lastIdx) ?_
      refine isWeightedHomogeneous_sum Finset.univ _ fun b _ => ?_
      have h1 : Poly.conjPoly (MvPolynomial.pderiv (Sum.inl lastIdx) (S_poly b)) ∈
          Hclass μinv (wtV b - μinv lastIdx) :=
        Poly.IsHomog.conjPoly (Poly.IsHomog.pderivZ (hS_hom b) lastIdx)
      have h2 : dbarFrame b p ∈ Hclass μinv (w - wtV b) := hdbarFrame_hom b hp
      have heq : (wtV b - μinv lastIdx) + (w - wtV b) = w - μinv lastIdx := by ring
      rw [← heq]
      exact Hclass.mul h1 h2
    have hE_bar_s : ∀ (b m : Fin d) (w : Cn Q),
        (G.E b).applyBar (cplx (s m)) w = if m = b then 1 else 0 := by
      intro b m w
      have hconj_s : (fun y : Cn Q => conj (cplx (s m) y)) = cplx (s m) :=
        funext fun y => Complex.conj_ofReal (s m y)
      have hc := VField.conj_apply (G.E b) (cplx (s m)) w
      rw [hconj_s, VField.apply_eq_dzDir, ← dAt_eq_dzDir, G.dAt_s_E m b w] at hc
      rw [← hc]
      split_ifs <;> simp
    have hE0_bar_s : ∀ (m : Fin d) (w : Cn Q),
        G.E0.applyBar (cplx (s m)) w = 0 := by
      intro m w
      have hconj_s : (fun y : Cn Q => conj (cplx (s m) y)) = cplx (s m) :=
        funext fun y => Complex.conj_ofReal (s m y)
      have hc := VField.conj_apply G.E0 (cplx (s m)) w
      rw [hconj_s, VField.apply_eq_dzDir, ← dAt_eq_dzDir, G.dAt_s_E0 m w, map_zero] at hc
      exact hc.symm
    have hcomm_aux : ∀ (L₁ L₂ : VField Q),
        ContDiffOn ℝ ∞ L₁ Set.univ → ContDiffOn ℝ ∞ L₂ Set.univ →
        (∃ a₁ : ℂ, ∀ w : Cn Q, L₁ w lastIdx = a₁) →
        (∃ a₂ : ℂ, ∀ w : Cn Q, L₂ w lastIdx = a₂) →
        (∃ c₁ : Fin d → ℂ, ∀ m : Fin d, ∀ w : Cn Q, L₁.applyBar (cplx (s m)) w = c₁ m) →
        (∃ c₂ : Fin d → ℂ, ∀ m : Fin d, ∀ w : Cn Q, L₂.applyBar (cplx (s m)) w = c₂ m) →
        ∀ p : Poly (Fin Q),
          L₁.applyBar (L₂.applyBar (Poly.toFn p)) = L₂.applyBar (L₁.applyBar (Poly.toFn p)) := by
      rintro L₁ L₂ hL1 hL2 ⟨a₁, ha1⟩ ⟨a₂, ha2⟩ ⟨c₁, hc1⟩ ⟨c₂, hc2⟩ p
      let X : CVField Q := CVField.ofBar L₁
      let Y : CVField Q := CVField.ofBar L₂
      have hX_sm : X.SmoothOn Set.univ := ⟨contDiffOn_const, hL1⟩
      have hY_sm : Y.SmoothOn Set.univ := ⟨contDiffOn_const, hL2⟩
      have hconst : ∀ (Z : CVField Q) (c : ℂ) (w : Cn Q), Z.apply (fun _ => c) w = 0 := by
        intro Z c w
        have hdz : ∀ k : Fin Q, dz k (fun _ : Cn Q => c) w = 0 := fun k => by
          change dzDir (Cn.e k) (fun _ : Cn Q => c) w = 0; simp [dzDir]
        have hdzbar : ∀ k : Fin Q, dzbar k (fun _ : Cn Q => c) w = 0 := fun k => by
          change dzbarDir (Cn.e k) (fun _ : Cn Q => c) w = 0; simp [dzbarDir]
        simp [CVField.apply_def, hdz, hdzbar]
      have hbr_hol : (X.bracket Y).hol = 0 := by
        ext z k
        have hc0 : (0 : VField Q).coeff k = fun _ => (0 : ℂ) := rfl
        have hdz0 : ∀ (L : VField Q), L.applyBar (fun _ => (0 : ℂ)) z = 0 := fun L => by
          simpa [CVField.apply_ofBar] using hconst (CVField.ofBar L) 0 z
        simp [X, Y, CVField.bracket, CVField.apply_ofBar, hc0, hdz0]
      have hbr_last : ∀ w : Cn Q, (X.bracket Y).bar w lastIdx = 0 := by
        intro w
        change X.conjugate.apply (L₂.coeff lastIdx) w - Y.conjugate.apply (L₁.coeff lastIdx) w = 0
        have hl2 : L₂.coeff lastIdx = fun _ => a₂ := funext ha2
        have hl1 : L₁.coeff lastIdx = fun _ => a₁ := funext ha1
        rw [hl2, hl1, hconst X.conjugate a₂ w, hconst Y.conjugate a₁ w, sub_self]
      have hbr_bar : ∀ w : Cn Q, (X.bracket Y).bar w = 0 := by
        intro w
        have hsm : ∀ m : Fin d, (X.bracket Y).bar.applyBar (cplx (s m)) w = 0 := by
          intro m
          have hf2 : ContDiffAt ℝ 2 (cplx (s m)) w := by
            rw [hS_eq m]
            exact (Poly.contDiff_toFn_real (S_poly m)).contDiffAt
          have hbr := CVField.bracket_apply_eq isOpen_univ hX_sm hY_sm (Set.mem_univ w) hf2
          have hl : (X.bracket Y).apply (cplx (s m)) w =
              (X.bracket Y).bar.applyBar (cplx (s m)) w := by
            simp [CVField.apply, hbr_hol, VField.apply_def]
          rw [← hl, hbr]
          have hx : Y.apply (cplx (s m)) = fun _ => c₂ m := funext fun y => by
            simpa [Y] using hc2 m y
          have hy : X.apply (cplx (s m)) = fun _ => c₁ m := funext fun y => by
            simpa [X] using hc1 m y
          rw [hx, hy, hconst X (c₂ m) w, hconst Y (c₁ m) w, sub_self]
        have hmul : (G.U w).mulVec (fun a => (X.bracket Y).bar w (a.castLE (Nat.sub_le Q 1))) = 0 := by
          ext m
          have hm := hsm m
          rw [VField.applyBar_def,
            finQ_sum_split hQ2 (fun k => conj ((X.bracket Y).bar w k) * dzbar k (cplx (s m)) w),
            show (⟨Q - 1, by omega⟩ : Fin Q) = lastIdx from rfl,
            hbr_last w, map_zero, zero_mul, add_zero] at hm
          have hconj := congrArg conj hm
          simp only [map_sum, map_mul, map_zero, Complex.conj_conj] at hconj
          have hdz_eq : ∀ a : Fin d,
              conj (dzbar (a.castLE (Nat.sub_le Q 1)) (cplx (s m)) w) = G.U w m a := by
            intro a
            rw [DF78.GraphData.U_apply]
            have hconj_s : (fun y : Cn Q => conj (cplx (s m) y)) = cplx (s m) :=
              funext fun y => Complex.conj_ofReal (s m y)
            have hc := conj_dzbar (a.castLE (Nat.sub_le Q 1)) (cplx (s m)) w
            rw [hconj_s] at hc
            exact hc
          simpa [Matrix.mulVec, dotProduct, hdz_eq, mul_comm] using hconj
        have hinv := congrArg (fun x => (G.U w)⁻¹.mulVec x) hmul
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp (G.isUnit_U w)), Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
        apply Cn.ext
        intro k
        by_cases hk : k.val < Q - 1
        · exact congrFun hinv ⟨k.val, hk⟩
        · have hkval : k.val = Q - 1 := by have := k.isLt; omega
          have hklast : k = lastIdx := Fin.ext hkval
          rw [hklast]; exact hbr_last w
      funext w
      have hf2 : ContDiffAt ℝ 2 (Poly.toFn p) w := (Poly.contDiff_toFn_real p).contDiffAt
      have hbr := CVField.bracket_apply_eq isOpen_univ hX_sm hY_sm (Set.mem_univ w) hf2
      have h0 : (X.bracket Y).apply (Poly.toFn p) w = 0 := by
        simp [CVField.apply, hbr_hol, hbr_bar w, VField.apply_def, VField.applyBar_def]
      rw [h0] at hbr
      simp only [X, Y, CVField.apply_ofBar] at hbr
      exact sub_eq_zero.mp hbr.symm
    -- Step 1: Coordinate isomorphism `toVT` / `fromVT`, derivation laws, commutation, and `O(s)` characterization.
    let toVT := lem75_toVT rePoly imPoly'
    let fromVT := lem75_fromVT hQ2 S_poly
    have htoVT_eval : ∀ (y : (Fin d → ℝ) × (Fin (Q + 1) → ℝ)) (p : Poly (Fin Q)),
        MvPolynomial.eval (Sum.elim (fun a => (y.1 a : ℂ)) (fun k => (y.2 k : ℂ))) (toVT p) =
          Poly.toFn p (Ψ y) := by
      intro y p
      have hcomp :
          (MvPolynomial.eval (Sum.elim (fun a => (y.1 a : ℂ)) (fun k => (y.2 k : ℂ)))).comp
            toVT.toRingHom =
            MvPolynomial.eval (Sum.elim (fun r => Ψ y r) (fun r => conj (Ψ y r))) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · rintro (r | r)
          · have hre : (Ψ y r).re = MvPolynomial.eval (Sum.elim y.1 y.2) (rePoly r) := rfl
            have him : (Ψ y r).im = MvPolynomial.eval (Sum.elim y.1 y.2) (imPoly' r) := rfl
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, toVT, lem75_toVT, MvPolynomial.aeval_X, Sum.elim_inl, map_add,
              MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_map_ofReal_elim,
              ← hre, ← him, MvPolynomial.eval_X]
            apply Complex.ext <;> simp
          · have hre : (Ψ y r).re = MvPolynomial.eval (Sum.elim y.1 y.2) (rePoly r) := rfl
            have him : (Ψ y r).im = MvPolynomial.eval (Sum.elim y.1 y.2) (imPoly' r) := rfl
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, toVT, lem75_toVT, MvPolynomial.aeval_X, Sum.elim_inr, map_sub,
              MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_map_ofReal_elim,
              ← hre, ← him, MvPolynomial.eval_X]
            apply Complex.ext <;> simp
      exact RingHom.congr_fun hcomp p
    have hfromVT_eval : ∀ (z : Cn Q) (P : MvPolynomial (Fin d ⊕ Fin (Q + 1)) ℂ),
        Poly.toFn (fromVT P) z =
          MvPolynomial.eval (Sum.elim (fun a => (s a z : ℂ)) (fun k => (t k z : ℂ))) P := by
      intro z P
      have hcomp :
          (MvPolynomial.eval (Sum.elim (fun r => z r) (fun r => conj (z r)))).comp
            fromVT.toRingHom =
            MvPolynomial.eval (Sum.elim (fun a => (s a z : ℂ)) (fun k => (t k z : ℂ))) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · rintro (a | k)
          · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, fromVT, lem75_fromVT, MvPolynomial.aeval_X, Sum.elim_inl,
              MvPolynomial.eval_X]
            exact congrFun (hS_eq a).symm z
          · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, fromVT, lem75_fromVT, MvPolynomial.aeval_X, Sum.elim_inr,
              MvPolynomial.eval_X]
            exact congrFun (ht_eq k).symm z
      exact RingHom.congr_fun hcomp P
    have hfromVT_toVT : ∀ p, fromVT (toVT p) = p := by
      intro p
      apply Poly.toFn_injective
      funext z
      rw [hfromVT_eval z (toVT p), htoVT_eval (fun a => s a z, fun k => t k z) p, hΨ_left z]
    have htoVT_fromVT : ∀ P, toVT (fromVT P) = P := by
      intro P
      rw [← sub_eq_zero]
      apply mvPoly_cplx_eq_zero_of_eval_real
      intro x
      let y : (Fin d → ℝ) × (Fin (Q + 1) → ℝ) := (fun a => x (Sum.inl a), fun k => x (Sum.inr k))
      have hx : (fun i => (x i : ℂ)) = Sum.elim (fun a => (y.1 a : ℂ)) (fun k => (y.2 k : ℂ)) := by
        ext (a | k) <;> rfl
      rw [map_sub, hx, htoVT_eval y (fromVT P), hfromVT_eval (Ψ y) P]
      have hy := hΨ_right y
      have h1 : (fun a => (s a (Ψ y) : ℂ)) = fun a => (y.1 a : ℂ) :=
        funext fun a => congrArg Complex.ofReal (congrFun (congrArg Prod.fst hy) a)
      have h2 : (fun k => (t k (Ψ y) : ℂ)) = fun k => (y.2 k : ℂ) :=
        funext fun k => congrArg Complex.ofReal (congrFun (congrArg Prod.snd hy) k)
      rw [h1, h2, sub_self]
    have htoVT_hom : ∀ w p, p ∈ Hclass μinv w → (toVT p).IsWeightedHomogeneous wtVT w := by
      intro w p hp
      dsimp only [toVT, lem75_toVT]
      refine isWeightedHomogeneous_aeval ?_ hp
      rintro (r | r)
      · exact (isWeightedHomogeneous_map_ofReal
          (rePolyStep_isWeightedHomogeneous hQ2 μ hσRe_hom Q r)).add
          (isWeightedHomogeneous_smul Complex.I
            (isWeightedHomogeneous_map_ofReal (imPoly_isWeightedHomogeneous hQ2 μ r)))
      · exact (isWeightedHomogeneous_map_ofReal
          (rePolyStep_isWeightedHomogeneous hQ2 μ hσRe_hom Q r)).sub
          (isWeightedHomogeneous_smul Complex.I
            (isWeightedHomogeneous_map_ofReal (imPoly_isWeightedHomogeneous hQ2 μ r)))
    have hfromVT_hom : ∀ w P, P.IsWeightedHomogeneous wtVT w → fromVT P ∈ Hclass μinv w := by
      intro w P hP
      dsimp only [fromVT, lem75_fromVT]
      refine isWeightedHomogeneous_aeval ?_ hP
      rintro (a | k)
      · exact hS_hom a
      · exact ht_hom k
    have hisOrder1 : ∀ p, (∀ z ∈ N, Poly.toFn p z = 0) ↔ isOrder 1 (toVT p) := by
      intro p
      constructor
      · intro hN
        let P₀ : MvPolynomial (Fin (Q + 1)) ℂ :=
          MvPolynomial.aeval (Sum.elim 0 MvPolynomial.X) (toVT p)
        have hP₀ : P₀ = 0 := by
          apply mvPoly_cplx_eq_zero_of_eval_real
          intro y
          have hyN : Ψ (0, y) ∈ N := fun a =>
            congrFun (congrArg Prod.fst (hΨ_right (0, y))) a
          have heval := hN (Ψ (0, y)) hyN
          rw [← htoVT_eval (0, y) p] at heval
          have hcomp :
              (MvPolynomial.eval (fun k => (y k : ℂ))).comp
                (MvPolynomial.aeval (Sum.elim (0 : Fin d → MvPolynomial (Fin (Q + 1)) ℂ)
                  MvPolynomial.X)).toRingHom =
                MvPolynomial.eval (Sum.elim (fun _ : Fin d => (0 : ℂ)) (fun k => (y k : ℂ))) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · rintro (a | k) <;> simp
          change (MvPolynomial.eval (fun k => (y k : ℂ))).comp
              (MvPolynomial.aeval (Sum.elim 0 MvPolynomial.X)).toRingHom (toVT p) = 0
          rw [hcomp]
          exact heval
        have hv0 : vHomogPart 0 (toVT p) = 0 := by
          rw [← aeval_zero_X_eq_vHomogPart_zero]
          change MvPolynomial.rename Sum.inr P₀ = 0
          rw [hP₀, map_zero]
        have hsub := isOrder_sub_vHomogPart (isOrder_zero (toVT p))
        simp only [hv0, sub_zero] at hsub
        exact hsub
      · intro hord z hz
        rw [← hfromVT_toVT p, hfromVT_eval z (toVT p), (toVT p).as_sum, map_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        have hc : (toVT p).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        have h1 := hord e hc
        have hex : ∃ a : Fin d, 1 ≤ e (Sum.inl a) := by
          by_contra hnone; push Not at hnone
          have h0 : vDeg e = 0 := Finset.sum_eq_zero fun a _ => by have := hnone a; omega
          omega
        obtain ⟨a, ha⟩ := hex
        simp only [MvPolynomial.eval_monomial]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
        have hpow : (s a z : ℂ) ^ e (Sum.inl a) = 0 := by
          rw [hz a]; simp [zero_pow (by omega : e (Sum.inl a) ≠ 0)]
        have hprod0 : (∏ b : Fin d, Sum.elim (fun a => (s a z : ℂ)) (fun k => (t k z : ℂ))
            (Sum.inl b) ^ e (Sum.inl b)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (by simpa [Sum.elim_inl] using hpow)
        rw [hprod0, zero_mul, mul_zero]
    have hisHol : ∀ p, p.IsHolomorphic ↔ (∀ b, dbarFrame b p = 0) ∧ dbar0 p = 0 := by
      intro p
      constructor
      · intro hp
        rw [Poly.isHolomorphic_iff_pderivZbar] at hp
        constructor
        · intro b; simp [dbarFrame, lem75_dbarFrame, hp]
        · simp [dbar0, lem75_dbar0, dbarFrame, lem75_dbarFrame, hp]
      · rintro ⟨hb, h0⟩
        rw [Poly.isHolomorphic_iff_dzbar_toFn]
        intro i
        funext w
        have hspan : Submodule.span ℂ (Set.range fun j : Option (Fin d) => G.frameByOption j w) = ⊤ := by
          rw [eq_top_iff]
          intro v _
          let c0 : ℂ := v lastIdx
          let cb : Fin d → ℂ := fun b => dAt (cplx (s b)) w (v - c0 • G.E0 w)
          have hdecomp : v = c0 • G.E0 w + ∑ b : Fin d, cb b • G.E b w := by
            have hdiff_last : (v - (c0 • G.E0 w + ∑ b : Fin d, cb b • G.E b w)) lastIdx = 0 := by
              simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                Finset.sum_apply]
              have hlast : G.lastIdx = lastIdx := rfl
              have hE0l : G.E0 w lastIdx = 1 := hlast ▸ G.E0_coord_lastIdx w
              have hEl : ∀ b : Fin d, G.E b w lastIdx = 0 := fun b => hlast ▸ G.E_coord_lastIdx b w
              simp [c0, hE0l, hEl]
            have hdiff_s : ∀ j : Fin d,
                dAt (cplx (s j)) w (v - (c0 • G.E0 w + ∑ b : Fin d, cb b • G.E b w)) = 0 := by
              intro j
              rw [dAt_eq_dzDir, sub_eq_add_neg, dzDir_add_dir,
                (neg_one_smul ℂ (c0 • G.E0 w + ∑ b : Fin d, cb b • G.E b w)).symm,
                dzDir_smul_dir, dzDir_add_dir, dzDir_smul_dir]
              have hsum_s : ∀ T : Finset (Fin d),
                  dAt (cplx (s j)) w (∑ b ∈ T, cb b • G.E b w) =
                    ∑ b ∈ T, cb b * dAt (cplx (s j)) w (G.E b w) := by
                intro T
                rw [dAt_eq_dzDir]
                induction T using Finset.induction_on with
                | empty => simp [dzDir]
                | insert b T hbT ihT =>
                    rw [Finset.sum_insert hbT, Finset.sum_insert hbT, dzDir_add_dir,
                      dzDir_smul_dir, ← dAt_eq_dzDir, ihT]
              have hE0s : dAt (cplx (s j)) w (G.E0 w) = 0 := G.dAt_s_E0 j w
              have hcb : cb j = dAt (cplx (s j)) w v := by
                dsimp only [cb]
                rw [dAt_eq_dzDir, sub_eq_add_neg, dzDir_add_dir,
                  (neg_one_smul ℂ (c0 • G.E0 w)).symm, dzDir_smul_dir, dzDir_smul_dir]
                simp_rw [← dAt_eq_dzDir]
                rw [hE0s]
                ring
              have hEs : ∀ b : Fin d, dAt (cplx (s j)) w (G.E b w) = if j = b then 1 else 0 :=
                fun b => G.dAt_s_E j b w
              simp_rw [← dAt_eq_dzDir]
              rw [hsum_s Finset.univ, hE0s]
              simp only [hEs, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              rw [hcb]
              ring
            let u := v - (c0 • G.E0 w + ∑ b : Fin d, cb b • G.E b w)
            have hu_cast : ∀ a : Fin d, u (a.castLE (Nat.sub_le Q 1)) = 0 := by
              have hmul : (G.U w).mulVec (fun a => u (a.castLE (Nat.sub_le Q 1))) = 0 := by
                ext j
                have hsj := hdiff_s j
                change dAt (cplx (s j)) w u = 0 at hsj
                rw [dAt_def, finQ_sum_split hQ2 (fun k => dz k (cplx (s j)) w * u k),
                  show (⟨Q - 1, by omega⟩ : Fin Q) = lastIdx from rfl,
                  show u lastIdx = 0 from hdiff_last, mul_zero, add_zero] at hsj
                simpa [Matrix.mulVec, dotProduct, DF78.GraphData.U_apply] using hsj
              have hinv := congrArg (fun x => (G.U w)⁻¹.mulVec x) hmul
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
                ((Matrix.isUnit_iff_isUnit_det _).mp (G.isUnit_U w)), Matrix.one_mulVec,
                Matrix.mulVec_zero] at hinv
              exact fun a => congrFun hinv a
            have hu0 : u = 0 := by
              apply Cn.ext
              intro k
              by_cases hk : k.val < Q - 1
              · exact hu_cast ⟨k.val, hk⟩
              · have hkval : k.val = Q - 1 := by have := k.isLt; omega
                have hklast : k = lastIdx := Fin.ext hkval
                rw [hklast]; exact hdiff_last
            exact sub_eq_zero.mp hu0
          rw [hdecomp]
          refine Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩))
            (Submodule.sum_mem _ fun b _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨some b, rfl⟩))
        have hdz_zero : ∀ j : Option (Fin d), dzbarDir (G.frameByOption j w) (Poly.toFn p) w = 0 := by
          rintro (none | b)
          · change dzbarDir (G.E0 w) (Poly.toFn p) w = 0
            rw [← VField.applyBar_eq_dzbarDir, ← hdbar0_toFn p, h0]
            simp [Poly.toFn, Poly.zeval]
          · change dzbarDir (G.E b w) (Poly.toFn p) w = 0
            rw [← VField.applyBar_eq_dzbarDir, ← hdbarFrame_toFn b p, hb b]
            simp [Poly.toFn, Poly.zeval]
        have hmem : Cn.e i ∈ Submodule.span ℂ (Set.range fun j : Option (Fin d) => G.frameByOption j w) := by
          rw [hspan]; trivial
        change dzbarDir (Cn.e i) (Poly.toFn p) w = 0
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        rw [← hc]
        have hlin : ∀ T : Finset (Option (Fin d)),
            dzbarDir (∑ j ∈ T, c j • G.frameByOption j w) (Poly.toFn p) w =
              ∑ j ∈ T, conj (c j) * dzbarDir (G.frameByOption j w) (Poly.toFn p) w := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp [dzbarDir]
          | insert j T hjT ihT =>
              rw [Finset.sum_insert hjT, Finset.sum_insert hjT, dzbarDir_add_dir,
                dzbarDir_smul_dir, ihT]
        rw [hlin Finset.univ]
        exact Finset.sum_eq_zero fun j _ => by rw [hdz_zero j, mul_zero]
    have hcomm_jj : ∀ k j p, dbarFrame k (dbarFrame j p) = dbarFrame j (dbarFrame k p) := by
      intro k j p
      apply Poly.toFn_injective
      rw [hdbarFrame_toFn, hdbarFrame_toFn, hdbarFrame_toFn, hdbarFrame_toFn]
      exact hcomm_aux (G.E k) (G.E j) (G.contDiffOn_E k) (G.contDiffOn_E j)
        ⟨0, fun w => G.E_coord_lastIdx k w⟩ ⟨0, fun w => G.E_coord_lastIdx j w⟩
        ⟨fun m => if m = k then 1 else 0, hE_bar_s k⟩
        ⟨fun m => if m = j then 1 else 0, hE_bar_s j⟩ p
    have hcomm_0j : ∀ j p, dbar0 (dbarFrame j p) = dbarFrame j (dbar0 p) := by
      intro j p
      apply Poly.toFn_injective
      rw [hdbar0_toFn, hdbarFrame_toFn, hdbarFrame_toFn, hdbar0_toFn]
      exact hcomm_aux G.E0 (G.E j) G.contDiffOn_E0 (G.contDiffOn_E j)
        ⟨1, fun w => G.E0_coord_lastIdx w⟩ ⟨0, fun w => G.E_coord_lastIdx j w⟩
        ⟨fun _ => 0, hE0_bar_s⟩
        ⟨fun m => if m = j then 1 else 0, hE_bar_s j⟩ p
    have hdbarFrame_C : ∀ b c, dbarFrame b (MvPolynomial.C c) = 0 := fun b c => by
      apply Poly.toFn_injective
      rw [hdbarFrame_toFn]
      funext z
      have hC : Poly.toFn (MvPolynomial.C c : Poly (Fin Q)) = fun _ => c := by
        funext y; simp [Poly.toFn, Poly.zeval]
      rw [hC, VField.applyBar_eq_dzbarDir]
      simp [dzbarDir, fderiv_const_apply, Poly.toFn, Poly.zeval]
    have hdbarFrame_add : ∀ b p q, dbarFrame b (p + q) = dbarFrame b p + dbarFrame b q := by
      intro b p q
      apply Poly.toFn_injective
      funext z
      have hadd1 : Poly.toFn (p + q) = fun y => Poly.toFn p y + Poly.toFn q y :=
        funext (poly_toFn_add p q)
      rw [poly_toFn_add, hdbarFrame_toFn, hdbarFrame_toFn, hdbarFrame_toFn, hadd1]
      exact applyBar_add (G.E b) (Poly.differentiable_toFn p z) (Poly.differentiable_toFn q z)
    have hdbarFrame_mul : ∀ b p q, dbarFrame b (p * q) = dbarFrame b p * q + p * dbarFrame b q := by
      intro b p q
      apply Poly.toFn_injective
      funext z
      have hmul1 : Poly.toFn (p * q) = fun y => Poly.toFn p y * Poly.toFn q y :=
        funext (poly_toFn_mul p q)
      rw [poly_toFn_add, poly_toFn_mul, poly_toFn_mul, hdbarFrame_toFn, hdbarFrame_toFn,
        hdbarFrame_toFn, hmul1]
      exact applyBar_mul (G.E b) (Poly.differentiable_toFn p z) (Poly.differentiable_toFn q z)
    have hdbarFrame_S : ∀ b a : Fin d, dbarFrame b (S_poly a) = if a = b then 1 else 0 := by
      intro b a
      apply Poly.toFn_injective
      funext z
      rw [hdbarFrame_toFn, ← hS_eq a, hE_bar_s b a z]
      split_ifs <;> simp [Poly.toFn, Poly.zeval]
    have hdbar0_C : ∀ c, dbar0 (MvPolynomial.C c) = 0 := fun c => by
      apply Poly.toFn_injective
      rw [hdbar0_toFn]
      funext z
      have hC : Poly.toFn (MvPolynomial.C c : Poly (Fin Q)) = fun _ => c := by
        funext y; simp [Poly.toFn, Poly.zeval]
      rw [hC, VField.applyBar_eq_dzbarDir]
      simp [dzbarDir, fderiv_const_apply, Poly.toFn, Poly.zeval]
    have hdbar0_add : ∀ p q, dbar0 (p + q) = dbar0 p + dbar0 q := by
      intro p q
      apply Poly.toFn_injective
      funext z
      have hadd1 : Poly.toFn (p + q) = fun y => Poly.toFn p y + Poly.toFn q y :=
        funext (poly_toFn_add p q)
      rw [poly_toFn_add, hdbar0_toFn, hdbar0_toFn, hdbar0_toFn, hadd1]
      exact applyBar_add G.E0 (Poly.differentiable_toFn p z) (Poly.differentiable_toFn q z)
    have hdbar0_mul : ∀ p q, dbar0 (p * q) = dbar0 p * q + p * dbar0 q := by
      intro p q
      apply Poly.toFn_injective
      funext z
      have hmul1 : Poly.toFn (p * q) = fun y => Poly.toFn p y * Poly.toFn q y :=
        funext (poly_toFn_mul p q)
      rw [poly_toFn_add, poly_toFn_mul, poly_toFn_mul, hdbar0_toFn, hdbar0_toFn, hdbar0_toFn,
        hmul1]
      exact applyBar_mul G.E0 (Poly.differentiable_toFn p z) (Poly.differentiable_toFn q z)
    have hdbar0_S : ∀ a : Fin d, dbar0 (S_poly a) = 0 := by
      intro a
      apply Poly.toFn_injective
      funext z
      rw [hdbar0_toFn, ← hS_eq a, hE0_bar_s a z]
      simp [Poly.toFn, Poly.zeval]
    have hfrom_inl : ∀ a : Fin d, fromVT (MvPolynomial.X (Sum.inl a)) = S_poly a := fun a => by
      simp [fromVT, lem75_fromVT]
    have hfrom_inr : ∀ k : Fin (Q + 1), fromVT (MvPolynomial.X (Sum.inr k)) = tPoly k := fun k => by
      simp [fromVT, lem75_fromVT, tPoly]
    have step1 :
        (∀ b : Fin d, ∃ A : Fin (Q + 1) → MvPolynomial (Fin d ⊕ Fin (Q + 1)) ℂ,
          ∀ P, toVT (dbarFrame b (fromVT P)) =
            MvPolynomial.pderiv (Sum.inl b) P +
              ∑ k : Fin (Q + 1), A k * MvPolynomial.pderiv (Sum.inr k) P) ∧
        (∃ B : Fin (Q + 1) → MvPolynomial (Fin d ⊕ Fin (Q + 1)) ℂ,
          ∀ P, toVT (dbar0 (fromVT P)) =
            ∑ k : Fin (Q + 1), B k * MvPolynomial.pderiv (Sum.inr k) P) := by
      refine ⟨fun b => ⟨fun k => toVT (dbarFrame b (tPoly k)), fun P => ?_⟩,
        ⟨fun k => toVT (dbar0 (tPoly k)), fun P => ?_⟩⟩
      · exact chain_frame_aux toVT fromVT htoVT_fromVT dbarFrame hdbarFrame_C hdbarFrame_add
          hdbarFrame_mul S_poly tPoly hfrom_inl hfrom_inr hdbarFrame_S b P
      · exact chain_0_aux toVT fromVT htoVT_fromVT dbar0 hdbar0_C hdbar0_add hdbar0_mul
          S_poly tPoly hfrom_inl hfrom_inr hdbar0_S P
    choose A hA using step1.1
    obtain ⟨B, hB⟩ := step1.2
    -- Step 2: Hypothesis in the frame: `E₀ ∈ crTangent N` along `N`, hence `dbar0 F = O(s)`.
    have step2 : isOrder 1 (toVT (dbar0 F)) := by
      rw [← hisOrder1 (dbar0 F)]
      intro z hz
      rw [hdbar0_toFn F]
      refine hCR G.E0 ?_ z hz
      intro w hw
      have hwM : w ∈ G.M := hw
      have h1 : G.E0 w ∈ realTangent N w := by
        rw [← hG_M, G.mem_realTangent_M_iff hwM]
        intro j
        rw [fderiv_eq_two_re_dAt, G.dAt_s_E0 j w]
        simp
      have h2 : Complex.I • G.E0 w ∈ realTangent N w := by
        rw [← hG_M, G.mem_realTangent_M_iff hwM]
        intro j
        rw [fderiv_eq_two_re_dAt, ← Catlin.Cited.dAtCLM_apply, map_smul,
          Catlin.Cited.dAtCLM_apply, G.dAt_s_E0 j w, smul_eq_mul, mul_zero]
        simp
      exact ⟨h1, h2⟩
    -- Step 3: Induction claim `C(q)` and base case `C(0)` with `F^0 = F`.
    let C : ℕ → Prop := fun q =>
      ∃ Fq : Poly (Fin Q),
        Fq ∈ Hclass μinv τ ∧
        isOrder 1 (toVT (Fq - F)) ∧
        (∀ j : Fin d, isOrder q (toVT (dbarFrame j Fq))) ∧
        isOrder (q + 1) (toVT (dbar0 Fq))
    have step3 : C 0 := by
      refine ⟨F, hF, ?_, fun _ => isOrder_zero _, step2⟩
      simp [zero_isOrder]
    -- Step 4: Closedness at order `q`: `∂g^q_j / ∂v_k = ∂g^q_k / ∂v_j`.
    have step4 : ∀ (q : ℕ) (Fq : Poly (Fin Q)),
        Fq ∈ Hclass μinv τ →
        (∀ j : Fin d, isOrder q (toVT (dbarFrame j Fq))) →
        let gq : Fin d → MvPolynomial (Fin d ⊕ Fin (Q + 1)) ℂ :=
          fun j => vHomogPart q (toVT (dbarFrame j Fq))
        (∀ j : Fin d, (gq j).IsWeightedHomogeneous wtVT (τ - wtV j)) ∧
        (∀ j : Fin d, ∀ e, (gq j).coeff e ≠ 0 → vDeg e = q) ∧
        (∀ j : Fin d, isOrder (q + 1) (toVT (dbarFrame j Fq) - gq j)) ∧
        (∀ k j : Fin d,
          MvPolynomial.pderiv (Sum.inl k) (gq j) = MvPolynomial.pderiv (Sum.inl j) (gq k)) :=
      fun q Fq hFq_hom hFq_ord =>
        step4_closed_aux toVT fromVT hfromVT_toVT htoVT_hom dbarFrame hdbarFrame_add
          hdbarFrame_hom hcomm_jj A hA q Fq hFq_hom hFq_ord
    -- Step 5: Euler primitive: `C(q) → C(q + 1)`.
    have step5 : ∀ q : ℕ, C q → C (q + 1) := by
      rintro q ⟨Fq, hFq_hom, hFq_N, hFq_ord, hFq_0⟩
      exact step5_euler_aux (fun _ => rfl) toVT fromVT hfromVT_toVT htoVT_fromVT htoVT_hom
        hfromVT_hom dbarFrame dbar0 hdbarFrame_C hdbarFrame_add hdbarFrame_mul hdbar0_C
        hdbar0_add hdbar0_mul hdbarFrame_hom hcomm_jj hcomm_0j A hA B hB q Fq hFq_hom hFq_N
        hFq_ord hFq_0
    -- Step 6: Termination for `q > τ * max_j μ_j`.
    have step6 : ∃ Ftilde : Poly (Fin Q),
        Ftilde ∈ Hclass μinv τ ∧
        Ftilde.IsHolomorphic ∧
        ∀ z ∈ N, Poly.toFn Ftilde z = Poly.toFn F z := by
      have hall : ∀ q : ℕ, C q := fun q => Nat.rec step3 step5 q
      let i0 : Fin Q := ⟨0, by omega⟩
      let μ_max : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ μ
      have hμ_le_max : ∀ i : Fin Q, μ i ≤ μ_max := fun i =>
        Finset.le_sup' μ (Finset.mem_univ i)
      have hμ_max_pos : 0 < μ_max := lt_of_lt_of_le (hμ i0) (hμ_le_max i0)
      let q : ℕ := Nat.floor (max 0 (τ * μ_max)) + 1
      have hq_gt : τ * μ_max < (q : ℝ) := by
        have h1 : max 0 (τ * μ_max) < (Nat.floor (max 0 (τ * μ_max)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        exact lt_of_le_of_lt (le_max_right 0 (τ * μ_max)) (by simpa [q, Nat.cast_add, Nat.cast_one] using h1)
      obtain ⟨Fq, hFq_hom, hFq_N, hFq_ord, hFq_0⟩ := hall q
      have hvanish_high : ∀ {w : ℝ} {P : MvPolynomial (Fin d ⊕ Fin (Q + 1)) ℂ},
          w ≤ τ → P.IsWeightedHomogeneous wtVT w → isOrder q P → P = 0 := by
        intro w P hwτ hPw hPq
        apply MvPolynomial.ext
        intro e
        rw [MvPolynomial.coeff_zero]
        by_contra hne
        have he_ord := hPq e hne
        have he_wt : Finsupp.weight wtVT e = w := hPw hne
        have hle_wt : (q : ℝ) * μ_max⁻¹ ≤ w := by
          rw [← he_wt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
          have hsum_inr_nn : 0 ≤ ∑ k : Fin (Q + 1), e (Sum.inr k) • wtVT (Sum.inr k) :=
            Finset.sum_nonneg fun k _ => by
              rw [nsmul_eq_mul]
              exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hwtVT_pos (Sum.inr k)))
          have hsum_inl_ge : (q : ℝ) * μ_max⁻¹ ≤
              ∑ a : Fin d, e (Sum.inl a) • wtVT (Sum.inl a) := by
            have hterm : ∀ a : Fin d, (e (Sum.inl a) : ℝ) * μ_max⁻¹ ≤
                e (Sum.inl a) • wtVT (Sum.inl a) := by
              intro a
              rw [nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              change μ_max⁻¹ ≤ (μ (a.castLE (Nat.sub_le Q 1)))⁻¹
              exact inv_anti₀ (hμ _) (hμ_le_max _)
            calc (q : ℝ) * μ_max⁻¹
                ≤ (vDeg e : ℝ) * μ_max⁻¹ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast he_ord) (inv_nonneg.mpr hμ_max_pos.le)
              _ = ∑ a : Fin d, (e (Sum.inl a) : ℝ) * μ_max⁻¹ := by
                  simp [vDeg, Nat.cast_sum, Finset.sum_mul]
              _ ≤ ∑ a : Fin d, e (Sum.inl a) • wtVT (Sum.inl a) :=
                  Finset.sum_le_sum fun a _ => hterm a
          linarith
        have hq_le : (q : ℝ) ≤ w * μ_max := by
          have := mul_le_mul_of_nonneg_right hle_wt hμ_max_pos.le
          rwa [mul_assoc, inv_mul_cancel₀ hμ_max_pos.ne', mul_one] at this
        have hw_le : w * μ_max ≤ τ * μ_max := mul_le_mul_of_nonneg_right hwτ hμ_max_pos.le
        linarith
      have hdbar_j_zero : ∀ j : Fin d, dbarFrame j Fq = 0 := by
        intro j
        have hwj : τ - wtV j ≤ τ := by
          have : 0 < wtV j := hμinv_pos _
          linarith
        have hP0 := hvanish_high hwj (htoVT_hom _ _ (hdbarFrame_hom j hFq_hom)) (hFq_ord j)
        rw [← hfromVT_toVT (dbarFrame j Fq), hP0, map_zero]
      have hdbar_0_zero : dbar0 Fq = 0 := by
        have hw0 : τ - μinv lastIdx ≤ τ := by
          have : 0 < μinv lastIdx := hμinv_pos _
          linarith
        have hP0 := hvanish_high hw0 (htoVT_hom _ _ (hdbar0_hom hFq_hom))
          (isOrder_mono (Nat.le_succ q) hFq_0)
        rw [← hfromVT_toVT (dbar0 Fq), hP0, map_zero]
      have hFq_hol : Fq.IsHolomorphic := (hisHol Fq).mpr ⟨hdbar_j_zero, hdbar_0_zero⟩
      have hFq_eq_N : ∀ z ∈ N, Poly.toFn Fq z = Poly.toFn F z := by
        intro z hz
        have hdiff : Poly.toFn (Fq - F) z = 0 := (hisOrder1 (Fq - F)).mpr hFq_N z hz
        rw [poly_toFn_sub] at hdiff
        exact sub_eq_zero.mp hdiff
      exact ⟨Fq, hFq_hom, hFq_hol, hFq_eq_N⟩
    exact step6
  · -- Case Q = 1: d = 0, N = Set.univ, so F itself is holomorphic.
    have hQ1 : Q = 1 := by omega
    subst hQ1
    have hCR_e0 : ∀ z : Cn 1, (fun _ : Cn 1 => Cn.e 0) z ∈ crTangent N z := by
      intro z
      have hvan_zero : ∀ φ ∈ localVanishingFns N z, fderiv ℝ φ z = 0 := by
        rintro φ ⟨W, hW_open, hzW, _, hφ_van⟩
        have hN_univ : N = Set.univ := by ext w; simp [N]
        rw [hN_univ, Set.univ_inter] at hφ_van
        have hev : φ =ᶠ[nhds z] 0 := Filter.eventually_of_mem (hW_open.mem_nhds hzW) hφ_van
        rw [hev.fderiv_eq]
        simp
      exact ⟨fun φ hφ => by simp [hvan_zero φ hφ], fun φ hφ => by simp [hvan_zero φ hφ]⟩
    have hdzbar0 : ∀ z : Cn 1, dzbar 0 (Poly.toFn F) z = 0 := by
      intro z
      have h := hCR (fun _ => Cn.e 0) (fun w _ => hCR_e0 w) z (by intro j; exact Fin.elim0 j)
      simpa [VField.applyBar_def, Cn.e] using h
    have hF_hol : F.IsHolomorphic := by
      rw [Poly.isHolomorphic_iff_dzbar_toFn]
      intro i
      fin_cases i
      funext z
      exact hdzbar0 z
    exact ⟨F, hF, hF_hol, fun _ _ => rfl⟩

end Catlin.C84
