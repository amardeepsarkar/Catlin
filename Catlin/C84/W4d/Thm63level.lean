import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W1a.BoundarySystemPullback
import Catlin.C84.W1a.RkVanish
import Catlin.C84.W1a.MultitypeLowEntries
import Catlin.C84.W1b.Prop36
import Catlin.C84.W1b.Thm37
import Catlin.C84.W1c.Prop44
import Catlin.C84.W1c.PiCalculus
import Catlin.C84.W2a.Lem51
import Catlin.C84.W2a.Lem52
import Catlin.C84.W2a.Prop53
import Catlin.C84.W4b.Adm
import Catlin.C84.W4b.AdmProps
import Catlin.C84.W4b.CanonicalFields
import Catlin.C84.W4b.Dominating
import Catlin.C84.W4b.Hcalculus
import Catlin.C84.W4b.HomIndep
import Catlin.C84.W4b.KFields
import Catlin.C84.W4b.ListWeight
import Catlin.C84.W4b.NoTailFree
import Catlin.C84.W4b.NormalizedFacts
import Catlin.C84.W4b.NormalizedLinear
import Catlin.C84.W4b.PolyLine
import Catlin.C84.W4b.PshNull
import Catlin.C84.W4b.RestrictSubspace
import Catlin.C84.W4b.SliceConstants
import Catlin.C84.W4b.TopLinear
import Catlin.C84.W4b.TruncLists
import Catlin.C84.W4b.TruncTail
import Catlin.C84.W4d.Model10
import Catlin.C84.W4d.SliceVerify
import Catlin.C84.W4d.Thm63codimOne
import Catlin.C84.W4d.Thm63partI
import Catlin.Cited.ChainHolomorphic
import Catlin.Cited.W4PshRestriction

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem multitype_comp_add {n : ℕ} (r₁ : Cn n → ℝ) (z₀ : Cn n) :
    multitype (r₁ ∘ fun w => z₀ + w) 0 = multitype r₁ z₀ := by
  have hdist : Distinguished (r₁ ∘ fun w => z₀ + w) 0 = Distinguished r₁ z₀ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro W ⟨V, V', Φ, Ψ, hbi, h0V, hΦ0, hA⟩
      refine ⟨(fun z => z - z₀) ⁻¹' V, V', Φ ∘ (fun z => z - z₀), fun y => z₀ + Ψ y,
        ⟨hbi.isOpen_source.preimage (continuous_id.sub continuous_const), hbi.isOpen_target,
         hbi.holo_to.comp (differentiable_id.sub (differentiable_const z₀)).differentiableOn
           (fun _ hz => hz),
         ((differentiable_const z₀).add differentiable_id).differentiableOn.comp hbi.holo_inv
           (fun _ _ => Set.mem_univ _),
         fun z hz => hbi.mapsTo_to hz,
         fun w hw => by change (z₀ + Ψ w) - z₀ ∈ V; rw [add_sub_cancel_left]; exact hbi.mapsTo_inv hw,
         fun z hz => by change z₀ + Ψ (Φ (z - z₀)) = z; rw [hbi.left_inv _ hz, add_sub_cancel],
         fun w hw => by change Φ ((z₀ + Ψ w) - z₀) = w; rw [add_sub_cancel_left, hbi.right_inv w hw]⟩,
        by change z₀ - z₀ ∈ V; simpa using h0V, by change Φ (z₀ - z₀) = 0; simpa using hΦ0, hA⟩
    · rintro W ⟨V, V', Φ, Ψ, hbi, hz₀V, hΦ0, hA⟩
      refine ⟨(fun w => z₀ + w) ⁻¹' V, V', Φ ∘ (fun w => z₀ + w), fun y => Ψ y - z₀,
        ⟨hbi.isOpen_source.preimage (continuous_const.add continuous_id), hbi.isOpen_target,
         hbi.holo_to.comp ((differentiable_const z₀).add differentiable_id).differentiableOn
           (fun _ hz => hz),
         (differentiable_id.sub (differentiable_const z₀)).differentiableOn.comp hbi.holo_inv
           (fun _ _ => Set.mem_univ _),
         fun w hw => hbi.mapsTo_to hw,
         fun y hy => by change z₀ + (Ψ y - z₀) ∈ V; rw [add_sub_cancel]; exact hbi.mapsTo_inv hy,
         fun w hw => by change Ψ (Φ (z₀ + w)) - z₀ = w; rw [hbi.left_inv _ hw, add_sub_cancel_left],
         fun y hy => by change Φ (z₀ + (Ψ y - z₀)) = y; rw [add_sub_cancel, hbi.right_inv y hy]⟩,
        by change z₀ + 0 ∈ V; simpa using hz₀V, by change Φ (z₀ + 0) = 0; simpa using hΦ0, ?_⟩
      convert hA using 1
      funext y
      simp
  simp only [multitype, hdist]

private theorem leviPscNear_mono {n : ℕ} {U V : Set (Cn n)} {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hV : IsOpen V) (hz₀ : z₀ ∈ V) (_hVU : V ⊆ U) (h : LeviPscNear U r₁ z₀) :
    LeviPscNear V r₁ z₀ := by
  rcases h with ⟨U', hU'open, hz₀U', _hU'U, hPsc⟩
  exact ⟨U' ∩ V, hU'open.inter hV, ⟨hz₀U', hz₀⟩, Set.inter_subset_right,
    hPsc.mono Set.inter_subset_left⟩

private theorem thm63Hyp_mono {n p v : ℕ} {U V : Set (Cn n)} {z₀ : Cn n} {Λ : Weight n}
    {D : BoundaryData n} (h : Thm63Hyp U z₀ p v Λ D) (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (hVU : V ⊆ U) : Thm63Hyp V z₀ p v Λ D where
  hpv := h.hpv
  hvn := h.hvn
  hz₀ := hz₀
  rk_smooth := fun k hk1 hkv => (h.rk_smooth k hk1 hkv).mono hVU
  Lj_smooth := fun j hj1 => (h.Lj_smooth j hj1).mono hVU
  inGammaNV := h.inGammaNV
  isStandard := h.isStandard
  c_eq := h.c_eq
  r1_zero := h.r1_zero
  r1_def := ⟨hV, h.r1_def.smooth.mono hVU, fun z hz => h.r1_def.dr_ne z (hVU hz)⟩
  r1_psc := leviPscNear_mono hV hz₀ hVU h.r1_psc
  levi_special_inv := h.levi_special_inv
  levi_nonspecial_zero_at := h.levi_nonspecial_zero_at
  levi_mixed_zero_on := fun i j hi hj1 hjp z hz => h.levi_mixed_zero_on i j hi hj1 hjp z (hVU hz)
  tang_lower := fun k j hk hj1 hkj z hz => h.tang_lower k j hk hj1 hkj z (hVU hz)
  fields_linIndep := h.fields_linIndep
  word_props := h.word_props
  word_eval_ne_zero := h.word_eval_ne_zero
  rj_eq := fun j hj1 hjv z hz => h.rj_eq j hj1 hjv z (hVU hz)
  pivot_ne_zero := h.pivot_ne_zero
  subweight_lists_zero := h.subweight_lists_zero

private theorem satisfiesTOn_pullback_chain {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ V U) {D : BoundaryData n} {p μ : ℕ} (hn : 0 < n)
    (hr0 : ContDiffOn ℝ ∞ (D.r ⟨0, hn⟩) U)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ContDiffOn ℝ ∞ (D.r k) U)
    {X : VField n} (hX : D.SatisfiesTOn p μ hn U X) :
    (D.pullback Φ).SatisfiesTOn p μ hn V (VField.pullback Φ X) := by
  have hc := (Catlin.Cited.chainHolomorphic hΦ.isOpen_source hΦ.isOpen_target
    hΦ.differentiableOn hΦ.mapsTo).2 hΦ
  have hr0c : ContDiffOn ℝ ∞ (cplx (D.r ⟨0, hn⟩)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hr0
  refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
  · have happ := hc.2.1 (CVField.ofHol X) hr0c hw
    rw [CVField.pullback_ofHol] at happ
    have hcomp : cplx ((D.pullback Φ).r ⟨0, hn⟩) = cplx (D.r ⟨0, hn⟩) ∘ Φ := rfl
    rw [hcomp, ← CVField.apply_ofHol, happ, CVField.apply_ofHol]
    exact hX.1 (Φ w) (hΦ.mapsTo hw)
  · have hdd := (hc.2.2.2.2 (CVField.ofHol X) (CVField.ofBar (D.L j)) (CVField.ofHol X)
      hr0c hw).2
    rw [CVField.pullback_ofHol, CVField.pullback_ofBar] at hdd
    have hcomp : cplx ((D.pullback Φ).r ⟨0, hn⟩) = cplx (D.r ⟨0, hn⟩) ∘ Φ := rfl
    change CVField.ddbar (cplx ((D.pullback Φ).r ⟨0, hn⟩))
        (CVField.ofHol (VField.pullback Φ X))
        (CVField.ofBar (VField.pullback Φ (D.L j))) w = 0
    rw [hcomp, hdd]
    exact hX.2.1 j hj1 hjp (Φ w) (hΦ.mapsTo hw)
  · have hrkc : ContDiffOn ℝ ∞ (cplx (D.r k)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hrk k hk1 hkμ)
    have happ := hc.2.1 (CVField.ofHol X) hrkc hw
    rw [CVField.pullback_ofHol] at happ
    have hcomp : cplx ((D.pullback Φ).r k) = cplx (D.r k) ∘ Φ := rfl
    rw [hcomp, ← CVField.apply_ofHol, happ, CVField.apply_ofHol]
    exact hX.2.2 k hk1 hkμ (Φ w) (hΦ.mapsTo hw)

private theorem sum_fin_length_eq_sum_countIdx' {n : ℕ} (w : Word n) (f : Fin n → ℝ) :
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

private theorem isBiholomorphOn_of_mem_kmaps' {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps Λ.recip) :
    IsBiholomorphOn Φ Set.univ Set.univ ∧ Φ 0 = 0 := by
  let W : W2.CnWeight n := W2.CnWeight.ofWeight hfin
  have hΦW : Φ ∈ W.kmaps := by rwa [W2.CnWeight.kmaps_ofWeight]
  obtain ⟨hBij, hInvW⟩ := (lem51 W).2 Φ hΦW
  have hInv : kmapInvCn Φ ∈ Kmaps Λ.recip := by rwa [W2.CnWeight.kmaps_ofWeight] at hInvW
  refine ⟨⟨isOpen_univ, isOpen_univ, (Kmaps.differentiable hΦ).differentiableOn,
    Set.mapsTo_univ Φ Set.univ, kmapInvCn Φ, (Kmaps.differentiable hInv).differentiableOn,
    Set.mapsTo_univ (kmapInvCn Φ) Set.univ,
    fun w _ => kmapInvCn_apply_self hBij w,
    fun z _ => apply_kmapInvCn_self hBij z⟩, W.map_zero_of_mem_kmaps hΦW⟩

private theorem ofHol_mem_HclassVF' {n : ℕ} {μ : Fin n → ℝ} {w : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ w) : CVField.ofHol L ∈ HclassVF μ w := by
  intro k
  refine ⟨hL k, ?_⟩
  refine ⟨0, zero_mem_Hclass μ (μ k - w), ?_⟩
  funext z
  simp [CVField.coeffBar, Poly.toFn, Poly.zeval]

private theorem vfield_pullback_mem_HclassVF10 {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps Λ.recip) {σ : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 Λ.recip σ) : VField.pullback Φ L ∈ HclassVF10 Λ.recip σ := by
  have hk := (KFields Λ hfin hΦ (ofHol_mem_HclassVF' hL) (CVField.isPure_ofHol L)).1
  intro k
  have hmem := (hk k).1
  rwa [CVField.pullback_ofHol] at hmem

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (i : Fin n) :
    (∑ b ∈ s, v b) i = ∑ b ∈ s, v b i :=
  map_sum (EuclideanSpace.proj i) v s

private theorem satisfiesTOn_iff_pointwiseT {n : ℕ} (D : BoundaryData n) (p μ : ℕ) (hn : 0 < n)
    (S : Set (Cn n)) (X : VField n) :
    D.SatisfiesTOn p μ hn S X ↔ ∀ w ∈ S, X w ∈ D.pointwiseT p μ w := by
  have happ : ∀ (f : Cn n → ℂ) (w : Cn n), X.apply f w = dAt f w (X w) := by
    intro f w
    rw [VField.apply_def, dAt_def]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  constructor
  · rintro ⟨h1, h2, h3⟩ w hw
    refine ⟨fun _ => ?_, fun _ j hj1 hjp => ?_, fun k hk1 hkμ => ?_⟩
    · rw [← happ]; exact h1 w hw
    · have hd := h2 j hj1 hjp w hw
      rwa [CVField.ddbar_ofHol_ofBar] at hd
    · rw [← happ]; exact h3 k hk1 hkμ w hw
  · intro h
    refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
    · rw [happ]; exact (h w hw).1 hn
    · rw [CVField.ddbar_ofHol_ofBar]; exact (h w hw).2.1 hn j hj1 hjp
    · rw [happ]; exact (h w hw).2.2 k hk1 hkμ

private theorem isWeightedHomog_finset_sum {ι κ : Type*} (w : ι → ℝ) (t : ℝ)
    (s : Finset κ) (f : κ → MvPolynomial ι ℂ)
    (hf : ∀ k ∈ s, MvPolynomial.IsWeightedHomogeneous w (f k) t) :
    MvPolynomial.IsWeightedHomogeneous w (∑ k ∈ s, f k) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isWeightedHomogeneous_zero ℂ w t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact MvPolynomial.IsWeightedHomogeneous.add
      (hf a (Finset.mem_insert_self a s))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem isWeightedHomog_X_pow {ι : Type*} (w : ι → ℝ) (y : ι) :
    ∀ k : ℕ, MvPolynomial.IsWeightedHomogeneous w ((MvPolynomial.X y : MvPolynomial ι ℂ) ^ k) ((k : ℝ) * w y)
  | 0 => by simpa using MvPolynomial.isWeightedHomogeneous_one ℂ w
  | k + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (isWeightedHomog_X_pow w y k).mul (MvPolynomial.isWeightedHomogeneous_X ℂ w y)

private theorem isWeightedHomog_finset_prod_pow {ι κ : Type*} (w : ι → ℝ)
    (s : Finset κ) (y : κ → ι) (d : κ → ℕ) :
    MvPolynomial.IsWeightedHomogeneous w
      (∏ k ∈ s, (MvPolynomial.X (y k) : MvPolynomial ι ℂ) ^ (d k))
      (∑ k ∈ s, (d k : ℝ) * w (y k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isWeightedHomogeneous_one ℂ w
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (isWeightedHomog_X_pow w (y a) (d a)).mul ih

private theorem eval₂_isWeightedHomog_fin {n : ℕ} {ι₂ : Type*}
    (μ : Fin n → ℝ) (w₂ : ι₂ → ℝ) (g : Fin n ⊕ Fin n → MvPolynomial ι₂ ℂ)
    (hg : ∀ x : Fin n ⊕ Fin n, g x = 0 ∨ ∃ y : ι₂, g x = MvPolynomial.X y ∧ w₂ y = Sum.elim μ μ x)
    {t : ℝ} {p : Poly (Fin n)} (hp : p ∈ Hclass μ t) :
    MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.eval₂Hom MvPolynomial.C g p) t := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine isWeightedHomog_finset_sum w₂ t p.support _ fun d hd => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C]
  change MvPolynomial.IsWeightedHomogeneous w₂
    (MvPolynomial.C (p.coeff d) * (MvPolynomial.eval₂Hom MvPolynomial.C g)
      (∏ i ∈ d.support, MvPolynomial.X i ^ d i)) t
  rw [map_prod]
  simp_rw [map_pow, MvPolynomial.eval₂Hom_X']
  by_cases hzero : ∃ x ∈ d.support, g x = 0
  · rcases hzero with ⟨x, hx, hgx⟩
    have hdx : d x ≠ 0 := Finsupp.mem_support_iff.mp hx
    have hpow0 : (g x) ^ (d x) = 0 := by rw [hgx, zero_pow hdx]
    have hprod0 : (∏ i ∈ d.support, g i ^ (d i)) = 0 :=
      Finset.prod_eq_zero hx hpow0
    rw [hprod0, mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero ℂ w₂ t
  · push Not at hzero
    have hy_all : ∀ x : d.support, ∃ y₀ : ι₂, g x.1 = MvPolynomial.X y₀ ∧ w₂ y₀ = Sum.elim μ μ x.1 :=
      fun x => (hg x.1).resolve_left (hzero x.1 x.2)
    let y₀ : d.support → ι₂ := fun x => Classical.choose (hy_all x)
    have hy_spec : ∀ x : d.support, g x.1 = MvPolynomial.X (y₀ x) ∧ w₂ (y₀ x) = Sum.elim μ μ x.1 :=
      fun x => Classical.choose_spec (hy_all x)
    have hprod_eq : (∏ i ∈ d.support, g i ^ (d i)) =
        ∏ x ∈ (d.support.attach : Finset d.support),
          (MvPolynomial.X (y₀ x) : MvPolynomial ι₂ ℂ) ^ (d x.1) := by
      rw [← Finset.prod_attach d.support (fun i => g i ^ (d i))]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [(hy_spec x).1]
    have hwt_eq : (∑ x ∈ (d.support.attach : Finset d.support), (d x.1 : ℝ) * w₂ (y₀ x)) = t := by
      have h1 : (∑ x ∈ (d.support.attach : Finset d.support), (d x.1 : ℝ) * w₂ (y₀ x)) =
          ∑ i ∈ d.support, (d i : ℝ) * Sum.elim μ μ i := by
        rw [← Finset.sum_attach d.support (fun i => (d i : ℝ) * Sum.elim μ μ i)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [(hy_spec x).2]
      rw [h1]
      have h2 : (∑ i ∈ d.support, (d i : ℝ) * Sum.elim μ μ i) =
          ∑ i : Fin n ⊕ Fin n, (d i : ℝ) * Sum.elim μ μ i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hdi : d i = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hi)
        simp [hdi]
      rw [h2, Fintype.sum_sum_type]
      let α : Fin n → ℕ := fun i => d (Sum.inl i)
      let β : Fin n → ℕ := fun i => d (Sum.inr i)
      have hne : p.zcoeff α β ≠ 0 := by
        change p.coeff (Poly.biIdx α β) ≠ 0
        rw [Poly.biIdx_surj d]
        exact MvPolynomial.mem_support_iff.mp hd
      have hwt := (Poly.isHomog_iff μ t p).mp hp α β hne
      rw [← hwt]
      unfold wt
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [α, β, add_mul]
    rw [hprod_eq]
    have hpow_hom := isWeightedHomog_finset_prod_pow w₂ (d.support.attach : Finset d.support) y₀ (fun x => d x.1)
    rw [hwt_eq] at hpow_hom
    exact hpow_hom.C_mul (p.coeff d)

private noncomputable def toHolVar {α : Type*} (isBar : Bool) (a : α) : α ⊕ α :=
  if isBar then Sum.inr a else Sum.inl a

private theorem sliceEmbed_mem_HclassParamFn {n p η : ℕ} (M : model10 n p η)
    {j : Fin n} (hj : η ≤ j.val) {t : ℝ} {f : Cn n → ℂ} (hf : f ∈ HclassFn M.Λ'.recip t) :
    (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => f (sliceEmbed η j x.2 x.1)) ∈
      HclassParamFn (extendWeight (η + 1) M.Λ_eta M.m_mem_adm).recip M.m t := by
  classical
  rcases hf with ⟨P, hP, rfl⟩
  let Λ_slice : Weight (η + 1) := extendWeight (η + 1) M.Λ_eta M.m_mem_adm
  let gVar : Bool → Fin n → Poly (Fin (η + 1) ⊕ Fin (n - (j.val + 1))) := fun isBar k =>
    if hk1 : k.val < η then
      MvPolynomial.X (toHolVar isBar (Sum.inl ⟨k.val, Nat.lt_succ_of_lt hk1⟩))
    else if hk2 : k.val < j.val then 0
    else if hk3 : k.val = j.val then
      MvPolynomial.X (toHolVar isBar (Sum.inl (Fin.last η)))
    else
      MvPolynomial.X (toHolVar isBar (Sum.inr ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩))
  let g : Fin n ⊕ Fin n → Poly (Fin (η + 1) ⊕ Fin (n - (j.val + 1))) :=
    Sum.elim (gVar false) (gVar true)
  let Q : Poly (Fin (η + 1) ⊕ Fin (n - (j.val + 1))) := MvPolynomial.eval₂Hom MvPolynomial.C g P
  have hg_w : ∀ x : Fin n ⊕ Fin n, g x = 0 ∨
      ∃ y : (Fin (η + 1) ⊕ Fin (n - (j.val + 1))) ⊕ (Fin (η + 1) ⊕ Fin (n - (j.val + 1))),
        g x = MvPolynomial.X y ∧
        Sum.elim (paramWt Λ_slice.recip M.m) (paramWt Λ_slice.recip M.m) y =
          Sum.elim M.Λ'.recip M.Λ'.recip x := by
    have hsub : ∀ (isBar : Bool) (k : Fin n), gVar isBar k = 0 ∨
        ∃ y, gVar isBar k = MvPolynomial.X y ∧
          Sum.elim (paramWt Λ_slice.recip M.m) (paramWt Λ_slice.recip M.m) y = M.Λ'.recip k := by
      intro isBar k
      dsimp only [gVar]
      split_ifs with hk1 hk2 hk3
      · refine Or.inr ⟨toHolVar isBar (Sum.inl ⟨k.val, Nat.lt_succ_of_lt hk1⟩), rfl, ?_⟩
        have hsum : Sum.elim (paramWt (N := n - (j.val + 1)) Λ_slice.recip M.m)
              (paramWt (N := n - (j.val + 1)) Λ_slice.recip M.m)
            (toHolVar isBar (Sum.inl ⟨k.val, Nat.lt_succ_of_lt hk1⟩ :
              Fin (η + 1) ⊕ Fin (n - (j.val + 1)))) =
            Λ_slice.recip ⟨k.val, Nat.lt_succ_of_lt hk1⟩ := by
          cases isBar <;> rfl
        rw [hsum, Weight.recip_apply, Weight.recip_apply]
        dsimp only [Λ_slice]
        rw [extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm ⟨k.val, Nat.lt_succ_of_lt hk1⟩ hk1,
          model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨k.val, hk1⟩ k.isLt]
      · exact Or.inl rfl
      · refine Or.inr ⟨toHolVar isBar (Sum.inl (Fin.last η)), rfl, ?_⟩
        have hsum : Sum.elim (paramWt (N := n - (j.val + 1)) Λ_slice.recip M.m)
              (paramWt (N := n - (j.val + 1)) Λ_slice.recip M.m)
            (toHolVar isBar (Sum.inl (Fin.last η) : Fin (η + 1) ⊕ Fin (n - (j.val + 1)))) =
            Λ_slice.recip (Fin.last η) := by
          cases isBar <;> rfl
        rw [hsum, Weight.recip_apply]
        dsimp only [Λ_slice]
        rw [extendWeight_apply_of_ge M.Λ_eta M.m_mem_adm (Fin.last η) (by simp),
          M.Λ'_recip_of_ge (by omega)]
        simp [wtRecip]
      · refine Or.inr ⟨toHolVar isBar (Sum.inr ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩), rfl, ?_⟩
        have hsum : Sum.elim (paramWt (N := n - (j.val + 1)) Λ_slice.recip M.m)
              (paramWt (N := n - (j.val + 1)) Λ_slice.recip M.m)
            (toHolVar isBar (Sum.inr ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩ :
              Fin (η + 1) ⊕ Fin (n - (j.val + 1)))) = 1 / M.m := by
          cases isBar <;> rfl
        rw [hsum, @model10.Λ'_recip_of_ge _ _ _ M k (by omega), one_div]
    intro x
    cases x with
    | inl k => exact hsub false k
    | inr k => exact hsub true k
  refine ⟨Q, eval₂_isWeightedHomog_fin M.Λ'.recip _ g hg_w hP, ?_⟩
  funext ⟨u, θ⟩
  dsimp only [Poly.toFnParam, Poly.toFn, Poly.zeval, Q]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval (Sum.elim (Sum.elim (fun a => u a) (fun b => θ b))
      (fun a => conj (Sum.elim (fun a => u a) (fun b => θ b) a)))).comp MvPolynomial.C = RingHom.id ℂ := by
    ext z; simp
  rw [hcomp]
  change MvPolynomial.eval _ P = MvPolynomial.eval _ P
  congr 2
  funext x
  cases x with
  | inl k =>
    dsimp only [g, Sum.elim_inl, gVar]
    by_cases hk1 : k.val < η
    · simp [hk1, toHolVar]
    · by_cases hk2 : k.val < j.val
      · simp [hk1, hk2, sliceEmbed_apply_between η j θ u (not_lt.mp hk1) hk2]
      · by_cases hk3 : k.val = j.val
        · have hkj : k = j := Fin.ext hk3
          have hnot1 : ¬ j.val < η := not_lt.mpr hj
          simp [hnot1, toHolVar, hkj, sliceEmbed_apply_self hj θ u]
        · have hgt : j.val < k.val := by omega
          simp [hk1, hk2, hk3, toHolVar, sliceEmbed_apply_gt hj θ u hgt]
  | inr k =>
    dsimp only [g, Sum.elim_inr, gVar]
    by_cases hk1 : k.val < η
    · simp [hk1, toHolVar]
    · by_cases hk2 : k.val < j.val
      · simp [hk1, hk2, sliceEmbed_apply_between η j θ u (not_lt.mp hk1) hk2]
      · by_cases hk3 : k.val = j.val
        · have hkj : k = j := Fin.ext hk3
          have hnot1 : ¬ j.val < η := not_lt.mpr hj
          simp [hnot1, toHolVar, hkj, sliceEmbed_apply_self hj θ u]
        · have hgt : j.val < k.val := by omega
          simp [hk1, hk2, hk3, toHolVar, sliceEmbed_apply_gt hj θ u hgt]

private theorem sliceEmbed_last_zero_mem_HclassFn {n p η : ℕ} (M : model10 n p η)
    {j_last : Fin n} (hj : j_last.val = n - 1) (hjη : η ≤ j_last.val)
    {t : ℝ} {f : Cn n → ℂ} (hf : f ∈ HclassFn M.Λ'.recip t) :
    (fun u : Cn (η + 1) => f (sliceEmbed η j_last 0 u)) ∈
      HclassFn (extendWeight (η + 1) M.Λ_eta M.m_mem_adm).recip t := by
  classical
  rcases hf with ⟨P, hP, rfl⟩
  let Λ_slice : Weight (η + 1) := extendWeight (η + 1) M.Λ_eta M.m_mem_adm
  let gVar : Bool → Fin n → Poly (Fin (η + 1)) := fun isBar k =>
    if hk1 : k.val < η then
      MvPolynomial.X (toHolVar isBar ⟨k.val, Nat.lt_succ_of_lt hk1⟩)
    else if k.val = j_last.val then
      MvPolynomial.X (toHolVar isBar (Fin.last η))
    else 0
  let g : Fin n ⊕ Fin n → Poly (Fin (η + 1)) := Sum.elim (gVar false) (gVar true)
  let Q : Poly (Fin (η + 1)) := MvPolynomial.eval₂Hom MvPolynomial.C g P
  have hg_w : ∀ x : Fin n ⊕ Fin n, g x = 0 ∨
      ∃ y : Fin (η + 1) ⊕ Fin (η + 1), g x = MvPolynomial.X y ∧
        Sum.elim Λ_slice.recip Λ_slice.recip y = Sum.elim M.Λ'.recip M.Λ'.recip x := by
    have hsub : ∀ (isBar : Bool) (k : Fin n), gVar isBar k = 0 ∨
        ∃ y : Fin (η + 1) ⊕ Fin (η + 1), gVar isBar k = MvPolynomial.X y ∧
          Sum.elim Λ_slice.recip Λ_slice.recip y = M.Λ'.recip k := by
      intro isBar k
      dsimp only [gVar]
      split_ifs with hk1 hk2
      · refine Or.inr ⟨toHolVar isBar ⟨k.val, Nat.lt_succ_of_lt hk1⟩, rfl, ?_⟩
        have hsum : Sum.elim Λ_slice.recip Λ_slice.recip
            (toHolVar isBar ⟨k.val, Nat.lt_succ_of_lt hk1⟩) =
            Λ_slice.recip ⟨k.val, Nat.lt_succ_of_lt hk1⟩ := by cases isBar <;> rfl
        rw [hsum, Weight.recip_apply, Weight.recip_apply]
        dsimp only [Λ_slice]
        rw [extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm ⟨k.val, Nat.lt_succ_of_lt hk1⟩ hk1,
          model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨k.val, hk1⟩ k.isLt]
      · refine Or.inr ⟨toHolVar isBar (Fin.last η), rfl, ?_⟩
        have hsum : Sum.elim Λ_slice.recip Λ_slice.recip (toHolVar isBar (Fin.last η)) =
            Λ_slice.recip (Fin.last η) := by cases isBar <;> rfl
        rw [hsum, Weight.recip_apply]
        dsimp only [Λ_slice]
        rw [extendWeight_apply_of_ge M.Λ_eta M.m_mem_adm (Fin.last η) (by simp),
          M.Λ'_recip_of_ge (by omega)]
        simp [wtRecip]
      · exact Or.inl rfl
    intro x
    cases x with
    | inl k => exact hsub false k
    | inr k => exact hsub true k
  refine ⟨Q, eval₂_isWeightedHomog_fin M.Λ'.recip (Sum.elim Λ_slice.recip Λ_slice.recip) g hg_w hP, ?_⟩
  funext u
  dsimp only [Poly.toFn, Poly.zeval, Q]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval (Sum.elim (fun a => u a) (fun a => conj (u a)))).comp MvPolynomial.C =
      RingHom.id ℂ := by ext z; simp
  rw [hcomp]
  change MvPolynomial.eval _ P = MvPolynomial.eval _ P
  congr 2
  funext x
  cases x with
  | inl k =>
    dsimp only [g, Sum.elim_inl, gVar]
    by_cases hk1 : k.val < η
    · simp [hk1, toHolVar]
    · by_cases hk2 : k.val = j_last.val
      · have hkj : k = j_last := Fin.ext hk2
        have hnot1 : ¬ j_last.val < η := not_lt.mpr hjη
        simp [hnot1, toHolVar, hkj, sliceEmbed_apply_self hjη 0 u]
      · have hk_lt : k.val < j_last.val := by have := k.isLt; omega
        simp [hk1, hk2, sliceEmbed_apply_between η j_last 0 u (not_lt.mp hk1) hk_lt]
  | inr k =>
    dsimp only [g, Sum.elim_inr, gVar]
    by_cases hk1 : k.val < η
    · simp [hk1, toHolVar]
    · by_cases hk2 : k.val = j_last.val
      · have hkj : k = j_last := Fin.ext hk2
        have hnot1 : ¬ j_last.val < η := not_lt.mpr hjη
        simp [hnot1, toHolVar, hkj, sliceEmbed_apply_self hjη 0 u]
      · have hk_lt : k.val < j_last.val := by have := k.isLt; omega
        simp [hk1, hk2, sliceEmbed_apply_between η j_last 0 u (not_lt.mp hk1) hk_lt]

private theorem sliceEmbed_mem_Hclass_join3 {n p η : ℕ} (M : model10 n p η)
    {j : Fin n} (hj : η ≤ j.val) {t : ℝ} {f : Cn n → ℂ} (hf : f ∈ HclassFn M.Λ'.recip t) :
    ∃ F : Poly (Fin (η + 1 + (n - (j.val + 1)))),
      F ∈ Hclass (fun k : Fin (η + 1 + (n - (j.val + 1))) =>
        if hk : k.val < η then (M.Λ_eta.recip ⟨k.val, hk⟩) else M.m⁻¹) t ∧
      ∀ (u : Cn η) (x : Cn 1) (y : Cn (n - (j.val + 1))),
        Poly.toFn F (Cn.mk fun k : Fin (η + 1 + (n - (j.val + 1))) =>
          if hk1 : k.val < η then u ⟨k.val, hk1⟩
          else if hk2 : k.val < η + 1 then x ⟨k.val - η, by omega⟩
          else y ⟨k.val - (η + 1), by have := k.isLt; omega⟩) =
        f (sliceEmbed η j y (Cn.mk fun a : Fin (η + 1) =>
          if ha : a.val < η then u ⟨a.val, ha⟩ else x 0)) := by
  classical
  rcases hf with ⟨P, hP, rfl⟩
  let q : ℕ := n - (j.val + 1)
  let mdim : ℕ := η + 1 + q
  let μ' : Fin mdim → ℝ := fun k =>
    if hk : k.val < η then (M.Λ_eta.recip ⟨k.val, hk⟩) else M.m⁻¹
  let gVar : Bool → Fin n → Poly (Fin mdim) := fun isBar k =>
    if hk1 : k.val < η then
      MvPolynomial.X (toHolVar isBar ⟨k.val, by omega⟩)
    else if hk2 : k.val < j.val then 0
    else if hk3 : k.val = j.val then
      MvPolynomial.X (toHolVar isBar ⟨η, by omega⟩)
    else
      MvPolynomial.X (toHolVar isBar ⟨η + 1 + (k.val - (j.val + 1)), by have := k.isLt; omega⟩)
  let g : Fin n ⊕ Fin n → Poly (Fin mdim) := Sum.elim (gVar false) (gVar true)
  let F : Poly (Fin mdim) := MvPolynomial.eval₂Hom MvPolynomial.C g P
  have hg_w : ∀ x : Fin n ⊕ Fin n, g x = 0 ∨
      ∃ y : Fin mdim ⊕ Fin mdim, g x = MvPolynomial.X y ∧
        Sum.elim μ' μ' y = Sum.elim M.Λ'.recip M.Λ'.recip x := by
    have hsub : ∀ (isBar : Bool) (k : Fin n), gVar isBar k = 0 ∨
        ∃ y : Fin mdim ⊕ Fin mdim, gVar isBar k = MvPolynomial.X y ∧
          Sum.elim μ' μ' y = M.Λ'.recip k := by
      intro isBar k
      dsimp only [gVar]
      split_ifs with hk1 hk2 hk3
      · refine Or.inr ⟨toHolVar isBar ⟨k.val, by omega⟩, rfl, ?_⟩
        have hsum : Sum.elim μ' μ' (toHolVar isBar ⟨k.val, by omega⟩) =
            μ' ⟨k.val, by omega⟩ := by cases isBar <;> rfl
        rw [hsum]
        dsimp only [μ']
        simp only [hk1, ↓reduceDIte, Weight.recip_apply, model10.Λ_eta,
          prefixWeight_apply_of_lt M.Λ' ⟨k.val, hk1⟩ k.isLt]
      · exact Or.inl rfl
      · refine Or.inr ⟨toHolVar isBar ⟨η, by omega⟩, rfl, ?_⟩
        have hsum : Sum.elim μ' μ' (toHolVar isBar ⟨η, by omega⟩) = μ' ⟨η, by omega⟩ := by
          cases isBar <;> rfl
        rw [hsum]
        dsimp only [μ']
        simp only [lt_irrefl, ↓reduceDIte]
        exact (@model10.Λ'_recip_of_ge _ _ _ M k (by omega)).symm
      · refine Or.inr ⟨toHolVar isBar ⟨η + 1 + (k.val - (j.val + 1)), by have := k.isLt; omega⟩, rfl, ?_⟩
        have hsum : Sum.elim μ' μ' (toHolVar isBar ⟨η + 1 + (k.val - (j.val + 1)), by have := k.isLt; omega⟩) =
            μ' ⟨η + 1 + (k.val - (j.val + 1)), by have := k.isLt; omega⟩ := by cases isBar <;> rfl
        rw [hsum]
        dsimp only [μ']
        have hnot : ¬ η + 1 + (k.val - (j.val + 1)) < η := by omega
        simp only [hnot, ↓reduceDIte]
        exact (@model10.Λ'_recip_of_ge _ _ _ M k (by omega)).symm
    intro x
    cases x with
    | inl k => exact hsub false k
    | inr k => exact hsub true k
  refine ⟨F, eval₂_isWeightedHomog_fin M.Λ'.recip (Sum.elim μ' μ') g hg_w hP, fun u x y => ?_⟩
  dsimp only [Poly.toFn, Poly.zeval, F]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval (Sum.elim
      (fun k : Fin mdim => (Cn.mk fun k : Fin mdim =>
        if hk1 : k.val < η then u ⟨k.val, hk1⟩
        else if hk2 : k.val < η + 1 then x ⟨k.val - η, by omega⟩
        else y ⟨k.val - (η + 1), by have := k.isLt; omega⟩) k)
      (fun k : Fin mdim => conj ((Cn.mk fun k : Fin mdim =>
        if hk1 : k.val < η then u ⟨k.val, hk1⟩
        else if hk2 : k.val < η + 1 then x ⟨k.val - η, by omega⟩
        else y ⟨k.val - (η + 1), by have := k.isLt; omega⟩) k)))).comp MvPolynomial.C =
      RingHom.id ℂ := by
    ext z; simp
  rw [hcomp]
  change MvPolynomial.eval _ P = MvPolynomial.eval _ P
  congr 2
  funext s
  cases s with
  | inl k =>
    dsimp only [g, Sum.elim_inl, gVar]
    by_cases hk1 : k.val < η
    · simp [hk1, toHolVar]
    · by_cases hk2 : k.val < j.val
      · simp [hk1, hk2, sliceEmbed_apply_between η j y _ (not_lt.mp hk1) hk2]
      · by_cases hk3 : k.val = j.val
        · have hkj : k = j := Fin.ext hk3
          have hnot1 : ¬ j.val < η := not_lt.mpr hj
          simp [hnot1, toHolVar, hkj, sliceEmbed_apply_self hj y _]
        · have hgt : j.val < k.val := by omega
          have hn1 : ¬ η + 1 + (k.val - (j.val + 1)) < η := by omega
          have hn2 : ¬ η + 1 + (k.val - (j.val + 1)) ≤ η := by omega
          have hsub : η + 1 + (k.val - (j.val + 1)) - (η + 1) = k.val - (j.val + 1) := by omega
          simp [hk1, hk2, hk3, toHolVar, hn1, hn2, hsub, sliceEmbed_apply_gt hj y _ hgt]
  | inr k =>
    dsimp only [g, Sum.elim_inr, gVar]
    by_cases hk1 : k.val < η
    · simp [hk1, toHolVar]
    · by_cases hk2 : k.val < j.val
      · simp [hk1, hk2, sliceEmbed_apply_between η j y _ (not_lt.mp hk1) hk2]
      · by_cases hk3 : k.val = j.val
        · have hkj : k = j := Fin.ext hk3
          have hnot1 : ¬ j.val < η := not_lt.mpr hj
          simp [hnot1, toHolVar, hkj, sliceEmbed_apply_self hj y _]
        · have hgt : j.val < k.val := by omega
          have hn1 : ¬ η + 1 + (k.val - (j.val + 1)) < η := by omega
          have hn2 : ¬ η + 1 + (k.val - (j.val + 1)) ≤ η := by omega
          have hsub : η + 1 + (k.val - (j.val + 1)) - (η + 1) = k.val - (j.val + 1) := by omega
          simp [hk1, hk2, hk3, toHolVar, hn1, hn2, hsub, sliceEmbed_apply_gt hj y _ hgt]

private noncomputable def tailEmbed' (n m : ℕ) (ζ : Cn (n - m)) : Cn n :=
  Cn.mk fun k : Fin n => if hk : m ≤ k.val then ζ ⟨k.val - m, by have := k.isLt; omega⟩ else 0

private theorem tailEmbed'_apply_of_ge {n m : ℕ} (ζ : Cn (n - m)) (k : Fin n) (hk : m ≤ k.val) :
    tailEmbed' n m ζ k = ζ ⟨k.val - m, by have := k.isLt; omega⟩ := by
  simp [tailEmbed', hk]

private theorem tailEmbed'_apply_of_lt {n m : ℕ} (ζ : Cn (n - m)) (k : Fin n) (hk : k.val < m) :
    tailEmbed' n m ζ k = 0 := by
  simp [tailEmbed', not_le.mpr hk]

private theorem tailEmbed'_mem_tailSubspace {n m : ℕ} (ζ : Cn (n - m)) :
    tailEmbed' n m ζ ∈ tailSubspace n m := by
  intro k hk
  exact tailEmbed'_apply_of_lt ζ k hk

private noncomputable def tailEmbedPoly {n m : ℕ} (P : Poly (Fin n)) : Poly (Fin (n - m)) :=
  let gVar : Bool → Fin n → Poly (Fin (n - m)) := fun isBar k =>
    if hk : m ≤ k.val then MvPolynomial.X (toHolVar isBar ⟨k.val - m, by have := k.isLt; omega⟩)
    else 0
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (gVar false) (gVar true)) P

private theorem toFn_tailEmbedPoly {n m : ℕ} (P : Poly (Fin n)) (θ : Cn (n - m)) :
    Poly.toFn (tailEmbedPoly (m := m) P) θ = Poly.toFn P (tailEmbed' n m θ) := by
  dsimp only [tailEmbedPoly, Poly.toFn, Poly.zeval]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval (Sum.elim (fun a => θ a) (fun a => conj (θ a)))).comp MvPolynomial.C =
      RingHom.id ℂ := by ext z; simp
  rw [hcomp]
  change MvPolynomial.eval _ P = MvPolynomial.eval _ P
  congr 2
  funext x
  cases x with
  | inl k =>
    by_cases hk : m ≤ k.val
    · simp [toHolVar, hk, tailEmbed'_apply_of_ge θ k hk]
    · simp [hk, tailEmbed'_apply_of_lt θ k (not_le.mp hk)]
  | inr k =>
    by_cases hk : m ≤ k.val
    · simp [toHolVar, hk, tailEmbed'_apply_of_ge θ k hk]
    · simp [hk, tailEmbed'_apply_of_lt θ k (not_le.mp hk)]

private noncomputable def smulCV' {n : ℕ} (c : ℂ) (Z : CVField n) : CVField n where
  hol := fun z => c • Z.hol z
  bar := fun z => conj c • Z.bar z

private theorem cvfield_ofHol_smul {n : ℕ} (c : ℂ) (X : VField n) :
    CVField.ofHol (fun u => c • X u) = smulCV' c (CVField.ofHol X) := by
  apply CVField.ext
  · rfl
  · funext u; simp [smulCV', CVField.ofHol]

private theorem cvfield_ofBar_smul {n : ℕ} (c : ℂ) (X : VField n) :
    CVField.ofBar (fun u => c • X u) = smulCV' (conj c) (CVField.ofBar X) := by
  apply CVField.ext
  · funext u; simp [smulCV', CVField.ofBar]
  · funext u; simp [smulCV', CVField.ofBar]

private theorem fderiv_const_mul {n : ℕ} (c : ℂ) (g : Cn n → ℂ) (z : Cn n) :
    fderiv ℝ (fun y => c * g y) z =
      (c • ContinuousLinearMap.id ℝ ℂ).comp (fderiv ℝ g z) := by
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hfn : (fun y => c * g y) = L ∘ g := by
    funext y
    change c * g y = c • g y
    simp [smul_eq_mul]
  rw [hfn]
  by_cases hc : c = 0
  · subst hc
    ext v
    simp [L]
  · by_cases hd : DifferentiableAt ℝ g z
    · exact (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    · let L_inv : ℂ →L[ℝ] ℂ := c⁻¹ • ContinuousLinearMap.id ℝ ℂ
      have hnd : ¬ DifferentiableAt ℝ (L ∘ g) z := by
        intro hcomp
        apply hd
        have hg_eq : g = L_inv ∘ (L ∘ g) := by
          funext y
          simp [L_inv, L, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc]
        rw [hg_eq]
        exact L_inv.differentiableAt.comp z hcomp
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
      simp

private theorem dz_const_mul {n : ℕ} (c : ℂ) (k : Fin n) (g : Cn n → ℂ) (z : Cn n) :
    dz k (fun y => c * g y) z = c * dz k g z := by
  simp only [dz, dzDir, fderiv_const_mul, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

private theorem dzbar_const_mul {n : ℕ} (c : ℂ) (k : Fin n) (g : Cn n → ℂ) (z : Cn n) :
    dzbar k (fun y => c * g y) z = c * dzbar k g z := by
  simp only [dzbar, dzbarDir, fderiv_const_mul, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

private theorem cvfield_apply_const_mul {n : ℕ} (Z : CVField n) (c : ℂ) (g : Cn n → ℂ) (z : Cn n) :
    Z.apply (fun y => c * g y) z = c * Z.apply g z := by
  simp only [CVField.apply_def, dz_const_mul, dzbar_const_mul, ← mul_assoc]
  rw [show (∑ k : Fin n, Z.coeff k z * c * dz k g z) = c * ∑ k : Fin n, Z.coeff k z * dz k g z by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring,
      show (∑ k : Fin n, Z.coeffBar k z * c * dzbar k g z) = c * ∑ k : Fin n, Z.coeffBar k z * dzbar k g z by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring,
      ← mul_add]

private theorem smulCV'_apply {n : ℕ} (c : ℂ) (Z : CVField n) (g : Cn n → ℂ) (z : Cn n) :
    (smulCV' c Z).apply g z = c * Z.apply g z := by
  simp only [CVField.apply_def, smulCV', CVField.coeff, VField.coeff_apply, CVField.coeffBar,
    PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj, mul_assoc, ← Finset.mul_sum, ← mul_add]

private theorem smulCV'_conjugate {n : ℕ} (c : ℂ) (Z : CVField n) :
    (smulCV' c Z).conjugate = smulCV' (conj c) Z.conjugate := by
  ext z k <;> simp [smulCV', CVField.conjugate]

private theorem bracket_smulCV'_left {n : ℕ} (c : ℂ) (A B : CVField n) :
    (smulCV' c A).bracket B = smulCV' c (A.bracket B) := by
  refine CVField.ext (funext fun z => Cn.ext fun k => ?_) (funext fun z => Cn.ext fun k => ?_)
  · change (smulCV' c A).apply (B.hol.coeff k) z - B.apply ((smulCV' c A).hol.coeff k) z =
      c * (A.apply (B.hol.coeff k) z - B.apply (A.hol.coeff k) z)
    have hh : (smulCV' c A).hol.coeff k = fun y => c * A.hol.coeff k y := rfl
    rw [smulCV'_apply, hh, cvfield_apply_const_mul]
    ring
  · change (smulCV' c A).conjugate.apply (B.bar.coeff k) z - B.conjugate.apply ((smulCV' c A).bar.coeff k) z =
      conj c * (A.conjugate.apply (B.bar.coeff k) z - B.conjugate.apply (A.bar.coeff k) z)
    have hb : (smulCV' c A).bar.coeff k = fun y => conj c * A.bar.coeff k y := rfl
    rw [smulCV'_conjugate, smulCV'_apply, hb, cvfield_apply_const_mul]
    ring

private theorem bracket_smulCV'_right {n : ℕ} (c : ℂ) (A B : CVField n) :
    A.bracket (smulCV' c B) = smulCV' c (A.bracket B) := by
  refine CVField.ext (funext fun z => Cn.ext fun k => ?_) (funext fun z => Cn.ext fun k => ?_)
  · change A.apply ((smulCV' c B).hol.coeff k) z - (smulCV' c B).apply (A.hol.coeff k) z =
      c * (A.apply (B.hol.coeff k) z - B.apply (A.hol.coeff k) z)
    have hh : (smulCV' c B).hol.coeff k = fun y => c * B.hol.coeff k y := rfl
    rw [hh, cvfield_apply_const_mul, smulCV'_apply]
    ring
  · change A.conjugate.apply ((smulCV' c B).bar.coeff k) z - (smulCV' c B).conjugate.apply (A.bar.coeff k) z =
      conj c * (A.conjugate.apply (B.bar.coeff k) z - B.conjugate.apply (A.bar.coeff k) z)
    have hb : (smulCV' c B).bar.coeff k = fun y => conj c * B.bar.coeff k y := rfl
    rw [hb, cvfield_apply_const_mul, smulCV'_conjugate, smulCV'_apply]
    ring

private theorem cvfield_d_smulCV' {n : ℕ} (f : Cn n → ℂ) (c : ℂ) (Z : CVField n) (z : Cn n) :
    CVField.d f (smulCV' c Z) z = c * CVField.d f Z z := by
  simp only [CVField.d, dAt_def, smulCV', PiLp.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum]

private theorem evalListD_cons_of_two_le {n : ℕ} (f : Cn n → ℂ) (L : CVField n)
    (rest : _root_.List (CVField n)) (hrest : 2 ≤ rest.length) :
    evalListD f (L :: rest) = L.apply (evalListD f rest) := by
  cases rest with
  | nil => simp at hrest
  | cons a rest' =>
    cases rest' with
    | nil => simp at hrest
    | cons b rest'' => rfl

private theorem evalListD_scale {n : ℕ} (f : Cn n → ℂ) :
    ∀ (k : ℕ) (Ls₁ Ls₂ : _root_.List (CVField n)),
      Ls₁.length = k →
      _root_.List.Forall₂ (fun A B => ∃ α : ℂ, A = smulCV' α B) Ls₁ Ls₂ →
      ∃ β : ℂ, ∀ z : Cn n, evalListD f Ls₁ z = β * evalListD f Ls₂ z := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Ls₁ Ls₂ hklen hF
    have hlen_eq : Ls₁.length = Ls₂.length := hF.length_eq
    by_cases hk2 : k < 2
    · refine ⟨1, fun z => ?_⟩
      have h10 : evalListD f Ls₁ z = 0 := by
        cases Ls₁ with
        | nil => rfl
        | cons _ tl =>
          cases tl with
          | nil => rfl
          | cons _ _ => simp at hklen; omega
      have h20 : evalListD f Ls₂ z = 0 := by
        cases Ls₂ with
        | nil => rfl
        | cons _ tl =>
          cases tl with
          | nil => rfl
          | cons _ _ => simp at hklen hlen_eq; omega
      rw [h10, h20, mul_zero]
    · by_cases hkeq2 : k = 2
      · subst hkeq2
        cases Ls₁ with
        | nil => simp at hklen
        | cons A₁ r₁ =>
          cases r₁ with
          | nil => simp at hklen
          | cons B₁ t₁ =>
            cases t₁ with
            | cons _ _ => simp at hklen
            | nil =>
              cases Ls₂ with
              | nil => simp at hlen_eq
              | cons A₂ r₂ =>
                cases r₂ with
                | nil => simp at hlen_eq
                | cons B₂ t₂ =>
                  cases t₂ with
                  | cons _ _ => simp at hlen_eq
                  | nil =>
                    rw [_root_.List.forall₂_cons, _root_.List.forall₂_cons] at hF
                    rcases hF with ⟨⟨α₁, hA⟩, ⟨α₂, hB⟩, -⟩
                    refine ⟨α₁ * α₂, fun z => ?_⟩
                    change CVField.d f (A₁.bracket B₁) z = α₁ * α₂ * CVField.d f (A₂.bracket B₂) z
                    rw [hA, hB, bracket_smulCV'_left, bracket_smulCV'_right, cvfield_d_smulCV',
                      cvfield_d_smulCV']
                    ring
      · have hk3 : 3 ≤ k := by omega
        cases Ls₁ with
        | nil => simp at hklen; omega
        | cons A₁ r₁ =>
          cases Ls₂ with
          | nil => simp at hlen_eq
          | cons A₂ r₂ =>
            rw [_root_.List.forall₂_cons] at hF
            rcases hF with ⟨⟨α, hA⟩, hrF⟩
            have hrlen : r₁.length < k := by simp [← hklen]
            have h2r₁ : 2 ≤ r₁.length := by simp at hklen; omega
            have h2r₂ : 2 ≤ r₂.length := by rwa [← hrF.length_eq]
            obtain ⟨β, hβ⟩ := ih r₁.length hrlen r₁ r₂ rfl hrF
            refine ⟨α * β, fun z => ?_⟩
            rw [evalListD_cons_of_two_le f A₁ r₁ h2r₁, evalListD_cons_of_two_le f A₂ r₂ h2r₂]
            have hr_fun : evalListD f r₁ = fun y => β * evalListD f r₂ y := funext hβ
            rw [hA, smulCV'_apply, hr_fun, cvfield_apply_const_mul]
            ring

private theorem evalListD_append_applyList {n : ℕ} (f : Cn n → ℂ)
    (L₁ L₂ : _root_.List (CVField n)) (h₂ : 2 ≤ L₂.length) :
    evalListD f (L₁ ++ L₂) = CVField.applyList L₁ (evalListD f L₂) := by
  induction L₁ with
  | nil => rfl
  | cons A rest ih =>
    have hrest : 2 ≤ (rest ++ L₂).length := by simp; omega
    rw [_root_.List.cons_append, evalListD_cons_of_two_le f A (rest ++ L₂) hrest, ih]
    rfl

private theorem cvfield_apply_contDiffOn_univ {n : ℕ} {Z : CVField n} {g : Cn n → ℂ}
    (hZ : Z.SmoothOn Set.univ) (hg : ContDiffOn ℝ ∞ g Set.univ) :
    ContDiffOn ℝ ∞ (Z.apply g) Set.univ := by
  have hfn : Z.apply g = fun z =>
      (∑ k : Fin n, Z.hol.coeff k z * dz k g z) +
      ∑ k : Fin n, conj (Z.bar.coeff k z) * dzbar k g z := by
    funext z
    rfl
  rw [hfn]
  refine ContDiffOn.add (ContDiffOn.sum fun k _ => ?_) (ContDiffOn.sum fun k _ => ?_)
  · exact ((VField.contDiffOn_iff_coeff Z.hol Set.univ).mp hZ.1 k).mul (hg.dz isOpen_univ k)
  · have hbar := ((VField.contDiffOn_iff_coeff Z.bar Set.univ).mp hZ.2 k)
    exact (Complex.conjCLE.contDiff.comp_contDiffOn hbar).mul (hg.dzbar isOpen_univ k)

private theorem evalListD_contDiffOn_univ {n : ℕ} {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ)
    (Ls : _root_.List (CVField n)) (hLs : ∀ Z ∈ Ls, Z.SmoothOn Set.univ) :
    ContDiffOn ℝ ∞ (evalListD f Ls) Set.univ := by
  suffices h : ∀ (k : ℕ) (Ls : _root_.List (CVField n)),
      Ls.length = k → (∀ Z ∈ Ls, Z.SmoothOn Set.univ) →
      ContDiffOn ℝ ∞ (evalListD f Ls) Set.univ from h Ls.length Ls rfl hLs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Ls hk hLs
    cases Ls with
    | nil => change ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) Set.univ; exact contDiffOn_const
    | cons A rest =>
      cases rest with
      | nil => change ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) Set.univ; exact contDiffOn_const
      | cons B tl =>
        cases tl with
        | nil =>
          have hA := hLs A (by simp)
          have hB := hLs B (by simp)
          have hd_fn : evalListD f [A, B] = fun z => ∑ m : Fin n, dz m f z * (A.bracket B).hol z m := by
            funext z; rfl
          rw [hd_fn]
          refine ContDiffOn.sum fun m _ => (hf.dz isOpen_univ m).mul ?_
          have hm : (fun z => (A.bracket B).hol z m) =
              fun z => A.apply (B.hol.coeff m) z - B.apply (A.hol.coeff m) z := rfl
          rw [hm]
          exact (cvfield_apply_contDiffOn_univ hA
              ((VField.contDiffOn_iff_coeff B.hol Set.univ).mp hB.1 m)).sub
            (cvfield_apply_contDiffOn_univ hB
              ((VField.contDiffOn_iff_coeff A.hol Set.univ).mp hA.1 m))
        | cons C tl' =>
          have hrest_sm : ContDiffOn ℝ ∞ (evalListD f (B :: C :: tl')) Set.univ :=
            ih (B :: C :: tl').length (by simp [← hk]) (B :: C :: tl') rfl
              fun Z hZ => hLs Z (_root_.List.mem_cons_of_mem _ hZ)
          have hcons : evalListD f (A :: B :: C :: tl') = A.apply (evalListD f (B :: C :: tl')) := rfl
          rw [hcons]
          exact cvfield_apply_contDiffOn_univ (hLs A (by simp)) hrest_sm

private theorem sliceCVField_apply_of_tangent {n η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) {Z : CVField n}
    (htan : IsTangentToSlices (sliceComplement η j) Set.univ Z.hol ∧
      IsTangentToSlices (sliceComplement η j) Set.univ Z.bar)
    {h : Cn n → ℂ} (hh : ContDiffOn ℝ ∞ h Set.univ) (u : Cn (η + 1)) :
    (sliceCVField η j θ Z).apply (h ∘ sliceEmbed η j θ) u =
      Z.apply h (sliceEmbed η j θ u) := by
  have hdiff : DifferentiableAt ℝ h (sliceEmbed η j θ u) :=
    ((hh.differentiableOn (by simp)) _ (Set.mem_univ _)).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ _))
  have hdiff_conj : DifferentiableAt ℝ (fun y => conj (h y)) (sliceEmbed η j θ u) :=
    Complex.conjCLE.differentiableAt.comp _ hdiff
  have h1 : (sliceVField η j θ Z.hol).apply (h ∘ sliceEmbed η j θ) u =
      Z.hol.apply h (sliceEmbed η j θ u) := sliceVField_apply hj θ htan.1 hdiff
  have h2 : (sliceVField η j θ Z.bar).applyBar (h ∘ sliceEmbed η j θ) u =
      Z.bar.applyBar h (sliceEmbed η j θ u) := by
    have hconj1 : conj ((sliceVField η j θ Z.bar).apply ((fun y => conj (h y)) ∘ sliceEmbed η j θ) u) =
        (sliceVField η j θ Z.bar).applyBar (h ∘ sliceEmbed η j θ) u :=
      (VField.conj_apply (sliceVField η j θ Z.bar) ((fun y => conj (h y)) ∘ sliceEmbed η j θ) u).trans
        (congrArg (fun fn => (sliceVField η j θ Z.bar).applyBar fn u)
          (funext fun v => Complex.conj_conj (h (sliceEmbed η j θ v))))
    have hconj2 : conj (Z.bar.apply (fun y => conj (h y)) (sliceEmbed η j θ u)) =
        Z.bar.applyBar h (sliceEmbed η j θ u) :=
      (VField.conj_apply Z.bar (fun y => conj (h y)) (sliceEmbed η j θ u)).trans
        (congrArg (fun fn => Z.bar.applyBar fn (sliceEmbed η j θ u))
          (funext fun y => Complex.conj_conj (h y)))
    exact hconj1.symm.trans ((congrArg conj (sliceVField_apply hj θ htan.2 hdiff_conj)).trans hconj2)
  change (sliceVField η j θ Z.hol).apply (h ∘ sliceEmbed η j θ) u +
      (sliceVField η j θ Z.bar).applyBar (h ∘ sliceEmbed η j θ) u =
    Z.hol.apply h (sliceEmbed η j θ u) + Z.bar.applyBar h (sliceEmbed η j θ u)
  rw [h1, h2]

private theorem bracket_isTangentToSlices {n η : ℕ} {j : Fin n}
    {X Y : CVField n}
    (htX : IsTangentToSlices (sliceComplement η j) Set.univ X.hol ∧
      IsTangentToSlices (sliceComplement η j) Set.univ X.bar)
    (htY : IsTangentToSlices (sliceComplement η j) Set.univ Y.hol ∧
      IsTangentToSlices (sliceComplement η j) Set.univ Y.bar) :
    IsTangentToSlices (sliceComplement η j) Set.univ (X.bracket Y).hol ∧
      IsTangentToSlices (sliceComplement η j) Set.univ (X.bracket Y).bar := by
  constructor <;> intro k hk z _
  · change X.apply (Y.hol.coeff k) z - Y.apply (X.hol.coeff k) z = 0
    have hYk : Y.hol.coeff k = 0 := funext fun w => htY.1 k hk w (Set.mem_univ _)
    have hXk : X.hol.coeff k = 0 := funext fun w => htX.1 k hk w (Set.mem_univ _)
    rw [hYk, hXk]
    simp [CVField.apply_def, dz, dzDir, dzbar, dzbarDir]
  · change X.conjugate.apply (Y.bar.coeff k) z - Y.conjugate.apply (X.bar.coeff k) z = 0
    have hYk : Y.bar.coeff k = 0 := funext fun w => htY.2 k hk w (Set.mem_univ _)
    have hXk : X.bar.coeff k = 0 := funext fun w => htX.2 k hk w (Set.mem_univ _)
    rw [hYk, hXk]
    simp [CVField.apply_def, dz, dzDir, dzbar, dzbarDir]

private theorem sliceCVField_bracket_of_tangent {n η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) {X Y : CVField n}
    (hXsm : X.SmoothOn Set.univ) (hYsm : Y.SmoothOn Set.univ)
    (htX : IsTangentToSlices (sliceComplement η j) Set.univ X.hol ∧
      IsTangentToSlices (sliceComplement η j) Set.univ X.bar)
    (htY : IsTangentToSlices (sliceComplement η j) Set.univ Y.hol ∧
      IsTangentToSlices (sliceComplement η j) Set.univ Y.bar) :
    (sliceCVField η j θ X).bracket (sliceCVField η j θ Y) =
      sliceCVField η j θ (X.bracket Y) := by
  have hηn : η ≤ n := le_of_lt (lt_of_le_of_lt hj j.isLt)
  have hcoeff_hol : ∀ (A B : CVField n) (htA : IsTangentToSlices (sliceComplement η j) Set.univ A.hol ∧
        IsTangentToSlices (sliceComplement η j) Set.univ A.bar)
      (hBsm : B.SmoothOn Set.univ) (a : Fin (η + 1)) (u : Cn (η + 1)),
      (sliceCVField η j θ A).apply ((sliceCVField η j θ B).hol.coeff a) u =
        (sliceVField η j θ (VField.ofCoeff fun k z => A.apply (B.hol.coeff k) z)) u a := by
    intro A B htA hBsm a u
    by_cases ha : a.val < η
    · let a' : Fin n := ⟨a.val, lt_of_lt_of_le ha hηn⟩
      have hcf : (sliceCVField η j θ B).hol.coeff a = (B.hol.coeff a') ∘ sliceEmbed η j θ := by
        funext v
        exact sliceVField_apply_lt hηn j θ B.hol v ha
      rw [hcf, sliceCVField_apply_of_tangent hj θ htA
          ((VField.contDiffOn_iff_coeff B.hol Set.univ).mp hBsm.1 a') u,
        sliceVField_apply_lt hηn j θ _ u ha]
      rfl
    · have hal : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
      subst hal
      have hcf : (sliceCVField η j θ B).hol.coeff (Fin.last η) = (B.hol.coeff j) ∘ sliceEmbed η j θ := by
        funext v
        exact sliceVField_apply_last η j θ B.hol v
      rw [hcf, sliceCVField_apply_of_tangent hj θ htA
          ((VField.contDiffOn_iff_coeff B.hol Set.univ).mp hBsm.1 j) u,
        sliceVField_apply_last]
      rfl
  have hcoeff_bar : ∀ (A B : CVField n) (htA : IsTangentToSlices (sliceComplement η j) Set.univ A.hol ∧
        IsTangentToSlices (sliceComplement η j) Set.univ A.bar)
      (hBsm : B.SmoothOn Set.univ) (a : Fin (η + 1)) (u : Cn (η + 1)),
      (sliceCVField η j θ A).conjugate.apply ((sliceCVField η j θ B).bar.coeff a) u =
        (sliceVField η j θ (VField.ofCoeff fun k z => A.conjugate.apply (B.bar.coeff k) z)) u a := by
    intro A B htA hBsm a u
    have htAc : IsTangentToSlices (sliceComplement η j) Set.univ A.conjugate.hol ∧
        IsTangentToSlices (sliceComplement η j) Set.univ A.conjugate.bar := ⟨htA.2, htA.1⟩
    by_cases ha : a.val < η
    · let a' : Fin n := ⟨a.val, lt_of_lt_of_le ha hηn⟩
      have hcf : (sliceCVField η j θ B).bar.coeff a = (B.bar.coeff a') ∘ sliceEmbed η j θ := by
        funext v
        exact sliceVField_apply_lt hηn j θ B.bar v ha
      rw [hcf, ← sliceCVField_conjugate,
        sliceCVField_apply_of_tangent hj θ htAc
          ((VField.contDiffOn_iff_coeff B.bar Set.univ).mp hBsm.2 a') u,
        sliceVField_apply_lt hηn j θ _ u ha]
      rfl
    · have hal : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
      subst hal
      have hcf : (sliceCVField η j θ B).bar.coeff (Fin.last η) = (B.bar.coeff j) ∘ sliceEmbed η j θ := by
        funext v
        exact sliceVField_apply_last η j θ B.bar v
      rw [hcf, ← sliceCVField_conjugate,
        sliceCVField_apply_of_tangent hj θ htAc
          ((VField.contDiffOn_iff_coeff B.bar Set.univ).mp hBsm.2 j) u,
        sliceVField_apply_last]
      rfl
  refine CVField.ext (funext fun u => Cn.ext fun a => ?_) (funext fun u => Cn.ext fun a => ?_)
  · change (sliceCVField η j θ X).apply ((sliceCVField η j θ Y).hol.coeff a) u -
        (sliceCVField η j θ Y).apply ((sliceCVField η j θ X).hol.coeff a) u =
      (sliceVField η j θ (X.bracket Y).hol) u a
    rw [hcoeff_hol X Y htX hYsm a u, hcoeff_hol Y X htY hXsm a u]
    by_cases ha : a.val < η
    · rw [sliceVField_apply_lt hηn j θ _ u ha, sliceVField_apply_lt hηn j θ _ u ha,
        sliceVField_apply_lt hηn j θ _ u ha]; rfl
    · have hal : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
      subst hal
      simp only [sliceVField_apply_last]; rfl
  · change (sliceCVField η j θ X).conjugate.apply ((sliceCVField η j θ Y).bar.coeff a) u -
        (sliceCVField η j θ Y).conjugate.apply ((sliceCVField η j θ X).bar.coeff a) u =
      (sliceVField η j θ (X.bracket Y).bar) u a
    rw [hcoeff_bar X Y htX hYsm a u, hcoeff_bar Y X htY hXsm a u]
    by_cases ha : a.val < η
    · rw [sliceVField_apply_lt hηn j θ _ u ha, sliceVField_apply_lt hηn j θ _ u ha,
        sliceVField_apply_lt hηn j θ _ u ha]; rfl
    · have hal : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
      subst hal
      simp only [sliceVField_apply_last]; rfl

private theorem evalListD_map_sliceCVField {n η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ) :
    ∀ (k : ℕ) (Ls : _root_.List (CVField n)),
      Ls.length = k →
      (∀ Z ∈ Ls, Z.SmoothOn Set.univ ∧
        IsTangentToSlices (sliceComplement η j) Set.univ Z.hol ∧
        IsTangentToSlices (sliceComplement η j) Set.univ Z.bar) →
      ∀ u : Cn (η + 1),
        evalListD (f ∘ sliceEmbed η j θ) (Ls.map (sliceCVField η j θ)) u =
          evalListD f Ls (sliceEmbed η j θ u) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Ls hk hLs u
    cases Ls with
    | nil => rfl
    | cons A rest =>
      cases rest with
      | nil => rfl
      | cons B tl =>
        cases tl with
        | nil =>
          rcases hLs A (by simp) with ⟨hAsm, htA⟩
          rcases hLs B (by simp) with ⟨hBsm, htB⟩
          change CVField.d (f ∘ sliceEmbed η j θ)
              ((sliceCVField η j θ A).bracket (sliceCVField η j θ B)) u =
            CVField.d f (A.bracket B) (sliceEmbed η j θ u)
          rw [sliceCVField_bracket_of_tangent hj θ hAsm hBsm htA htB]
          have htBr := bracket_isTangentToSlices htA htB
          have hd_f : DifferentiableAt ℝ f (sliceEmbed η j θ u) :=
            ((hf.differentiableOn (by simp)) _ (Set.mem_univ _)).differentiableAt
              (isOpen_univ.mem_nhds (Set.mem_univ _))
          have h1 : CVField.d (f ∘ sliceEmbed η j θ) (sliceCVField η j θ (A.bracket B)) u =
              (sliceVField η j θ (A.bracket B).hol).apply (f ∘ sliceEmbed η j θ) u := by
            rw [CVField.d, dAt_def, VField.apply_def]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _
          have h2 : CVField.d f (A.bracket B) (sliceEmbed η j θ u) =
              (A.bracket B).hol.apply f (sliceEmbed η j θ u) := by
            rw [CVField.d, dAt_def, VField.apply_def]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _
          rw [h1, h2]
          exact sliceVField_apply hj θ htBr.1 hd_f
        | cons C tl' =>
          have hlen_rest : (B :: C :: tl').length < k := by simp [← hk]
          have hrest_eq : ∀ v : Cn (η + 1),
              evalListD (f ∘ sliceEmbed η j θ) ((B :: C :: tl').map (sliceCVField η j θ)) v =
                evalListD f (B :: C :: tl') (sliceEmbed η j θ v) :=
            ih (B :: C :: tl').length hlen_rest (B :: C :: tl') rfl
              fun Z hZ => hLs Z (_root_.List.mem_cons_of_mem _ hZ)
          have hcons1 : evalListD (f ∘ sliceEmbed η j θ)
                ((A :: B :: C :: tl').map (sliceCVField η j θ)) =
              (sliceCVField η j θ A).apply
                (evalListD (f ∘ sliceEmbed η j θ) ((B :: C :: tl').map (sliceCVField η j θ))) := rfl
          have hcons2 : evalListD f (A :: B :: C :: tl') =
              A.apply (evalListD f (B :: C :: tl')) := rfl
          rw [hcons1, hcons2, funext hrest_eq]
          have hsm_rest := evalListD_contDiffOn_univ hf (B :: C :: tl')
            fun Z hZ => (hLs Z (_root_.List.mem_cons_of_mem _ hZ)).1
          exact sliceCVField_apply_of_tangent hj θ (hLs A (by simp)).2 hsm_rest u

private def thm63K {n p η : ℕ} (M : model10 n p η) (jv : ℕ) : Prop :=
  ∀ (k : Fin n), IsActiveSystemIdx p η k → ∀ z : Cn n,
    M.rho k (Cn.mk fun i => if η ≤ i.val ∧ i.val < jv then 0 else z i) =
      M.rho k (headProj η z)

private theorem thm63_stepC10 {n p η : ℕ} (M : model10 n p η)
    (hη_pos : 0 < η)
    (hM_gamma : M.Λ'.InGammaNV (η + 1))
    (hPrev : p + 2 ≤ η → Level63 p (η - 1))
    (h61 : Level61 p η)
    (hC8_iii : ∀ w : Word n, w.IsRangeWord (p + 1) (n - 1) → w.IsOrdered →
      M.lowerWtSum w < 1 → (∃ i : Fin n, η ≤ i.val ∧ 1 ≤ w.countIdx i) →
      evalListD (cplx M.rho1) (Word.realize M.L' w) 0 = 0)
    (hC8_iv : ∀ w : Word n, w.IsRangeWord (p + 1) (η - 1) → w.IsOrdered →
      M.lowerWtSum w < 1 → evalListD (cplx M.rho1) (Word.realize M.L' w) 0 = 0) :
    thm63K M (n - 1) := by
  have hη : p + 1 ≤ η := M.hpη
  let j_last : Fin n := ⟨n - 1, by have := M.hηn; omega⟩
  have hj_last_eq : j_last.val = n - 1 := rfl
  have hj_last : η ≤ j_last.val := by dsimp [j_last]; have := M.hηn; omega
  let θ₀ : Cn (n - (j_last.val + 1)) := 0
  have hq_last : M.q j_last θ₀ = 0 := by
    apply Cn.ext
    intro k
    dsimp [model10.q, sliceBasePoint]
    by_cases hk1 : k.val < η
    · rw [sliceEmbed_apply_lt_eta η j_last θ₀ 0 hk1]; simp
    · by_cases hk2 : k.val < j_last.val
      · rw [sliceEmbed_apply_between η j_last θ₀ 0 (not_lt.mp hk1) hk2]
      · have hkeq : k = j_last := Fin.ext (by dsimp [j_last]; omega)
        rw [hkeq, sliceEmbed_apply_self hj_last θ₀ 0]; simp
  have hM_rho_hom : ∀ k : Fin n, IsActiveSystemIdx p η k →
      cplx (M.rho k) ∈ HclassFn M.Λ'.recip (M.Λ'.recip k) := by
    intro k hk
    have hrel := (isHomogRelativeTo_univ_iff M.Λ' M.sys).mp M.sys_homog.2
    rcases hk with hk0 | ⟨hk1, hkη⟩
    · have hk_eq : k = ⟨0, M.hn⟩ := Fin.ext hk0
      rw [hk_eq]
      exact hrel.1
    · exact hrel.2.1 k hk1 hkη
  have hM_rho_zero : ∀ k : Fin n, IsActiveSystemIdx p η k → M.rho k 0 = 0 := by
    intro k hk
    have h0c : cplx (M.rho k) 0 = 0 :=
      (Hcalculus M.Λ' M.Λ'_std.isFinite).2.2.2.1 (M.Λ'.recip k)
        ((Weight.isFinite_iff_recip_pos M.Λ').mp M.Λ'_std.isFinite k) |>.2 _
        (hM_rho_hom k hk)
    exact Complex.ofReal_eq_zero.mp h0c
  have hV_last : M.HypVj j_last θ₀ := by
    refine ⟨⟨?_, fun k hk1 hkη => ?_⟩, fun w hw_slice hw_ord hw_low => ?_⟩
    · rw [hq_last]
      exact hM_rho_zero ⟨0, M.hn⟩ (zero_isActiveSystemIdx M.hn p η)
    · rw [hq_last]
      exact hM_rho_zero k (Or.inr ⟨hk1, hkη⟩)
    · rw [hq_last]
      have hw_range : w.IsRangeWord (p + 1) (n - 1) := by
        refine ⟨hw_slice.1, fun x hx => ?_⟩
        rcases hw_slice.2 x hx with ⟨hx1, _⟩ | hxj
        · exact ⟨hx1, by omega⟩
        · rw [hxj]; dsimp [j_last]; omega
      by_cases hex : ∃ i : Fin n, η ≤ i.val ∧ 1 ≤ w.countIdx i
      · exact hC8_iii w hw_range hw_ord hw_low hex
      · push Not at hex
        have hw_head : w.IsRangeWord (p + 1) (η - 1) := by
          refine ⟨hw_slice.1, fun x hx => ?_⟩
          rcases hw_slice.2 x hx with ⟨hx1, hxη⟩ | hxj
          · exact ⟨hx1, by omega⟩
          · exfalso
            have hcnt : 1 ≤ w.countIdx x.1 := by
              rw [Word.countIdx]
              exact _root_.List.length_pos_of_mem (_root_.List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩)
            have h0 := hex j_last hj_last
            rw [hxj] at hcnt
            omega
        exact hC8_iv w hw_head hw_ord hw_low
  obtain ⟨B_slice, hBs_data, hBs_cm, -⟩ := (sliceVerify M hj_last θ₀ hV_last).2 hPrev
  let Λ_slice : Weight (η + 1) := extendWeight (η + 1) M.Λ_eta M.m_mem_adm
  have hΛs_fin : Λ_slice.IsFinite := extendWeight_isFinite M.Λ_eta M.m_mem_adm
  have hΛs_gamma : Λ_slice.InGammaNV (η + 1) := extendWeight_inGammaNV M.Λ_eta M.m_mem_adm
  have hΛs_std : IsStandardWeight p Λ_slice := by
    refine ⟨hΛs_fin, ⟨fun h0 => ?_, fun i hi1 hip => ?_⟩, fun i hi => ?_⟩
    · have hi_η : (⟨0, h0⟩ : Fin (η + 1)).val < η := hη_pos
      rw [extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm ⟨0, h0⟩ hi_η,
        model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨0, hi_η⟩ M.hn]
      exact M.Λ'_std.hasBaseWeights.1 M.hn
    · have hi_η : i.val < η := by omega
      rw [extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm i hi_η,
        model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨i.val, hi_η⟩ (lt_trans hi_η M.hη_lt_n)]
      exact M.Λ'_std.hasBaseWeights.2 ⟨i.val, lt_trans hi_η M.hη_lt_n⟩ hi1 hip
    · by_cases hi_η : i.val < η
      · rw [extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm i hi_η,
          model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨i.val, hi_η⟩ (lt_trans hi_η M.hη_lt_n)]
        exact M.Λ'_std.three_le hi
      · rw [extendWeight_apply_of_ge M.Λ_eta M.m_mem_adm i (not_lt.mp hi_η)]
        exact WithTop.coe_le_coe.mpr M.three_le_m
  have hBs_rel : IsHomogRelativeTo Λ_slice B_slice := by
    rw [isHomogRelativeTo_univ_iff]
    have hrel := (isHomogRelativeTo_univ_iff M.Λ' M.sys).mp M.sys_homog.2
    refine ⟨?_, fun k hk1 hkη => ?_, fun k hk1 hkη => ?_⟩
    · have hr1_eq : cplx (B_slice.r ⟨0, B_slice.hn⟩) =
          fun u : Cn (η + 1) => cplx M.rho1 (sliceEmbed η j_last θ₀ u) := by
        funext u
        rw [show B_slice.r ⟨0, B_slice.hn⟩ = B_slice.toBoundaryData.r ⟨0, B_slice.hn⟩ from rfl, hBs_data]
        exact congrArg (fun x : ℝ => (x : ℂ)) (M.sliceData_r_zero j_last θ₀ u)
      have hrec0 : Λ_slice.recip ⟨0, B_slice.hn⟩ = M.Λ'.recip ⟨0, M.hn⟩ := by
        rw [Weight.recip_apply, Weight.recip_apply,
          extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm _ hη_pos,
          model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨0, hη_pos⟩ M.hn]
      rw [hr1_eq, hrec0]
      exact sliceEmbed_last_zero_mem_HclassFn M hj_last_eq hj_last hrel.1
    · let k' : Fin n := ⟨k.val, lt_trans hkη M.hη_lt_n⟩
      have hrk_eq : cplx (B_slice.r k) =
          fun u : Cn (η + 1) => cplx (M.rho k') (sliceEmbed η j_last θ₀ u) := by
        funext u
        rw [show B_slice.r k = B_slice.toBoundaryData.r k from rfl, hBs_data]
        exact congrArg (fun x : ℝ => (x : ℂ)) (M.sliceData_r_lt j_last θ₀ hkη u)
      have hreck : Λ_slice.recip k = M.Λ'.recip k' := by
        rw [Weight.recip_apply, Weight.recip_apply,
          extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm k hkη,
          model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨k.val, hkη⟩ k'.isLt]
      rw [hrk_eq, hreck]
      exact sliceEmbed_last_zero_mem_HclassFn M hj_last_eq hj_last (hrel.2.1 k' hk1 hkη)
    · let k' : Fin n := ⟨k.val, lt_trans hkη M.hη_lt_n⟩
      have hLk_eq : B_slice.L k = sliceVField η j_last θ₀ (M.sys.L k') := by
        have hL0 : B_slice.L k = (M.sliceData j_last θ₀).L k := congrArg (fun D => D.L k) hBs_data
        rw [hL0, M.sliceData_L_lt j_last θ₀ hk1 hkη, M.L'_of_lt hkη]
      intro a
      by_cases ha : a.val < η
      · let a' : Fin n := ⟨a.val, lt_trans ha M.hη_lt_n⟩
        have hcf_eq : (B_slice.L k).coeff a =
            fun u : Cn (η + 1) => (M.sys.L k').coeff a' (sliceEmbed η j_last θ₀ u) := by
          funext u
          rw [hLk_eq]
          exact sliceVField_apply_lt M.hη_le_n j_last θ₀ (M.sys.L k') u ha
        have hreca : Λ_slice.recip a - Λ_slice.recip k = M.Λ'.recip a' - M.Λ'.recip k' := by
          rw [Weight.recip_apply, Weight.recip_apply, Weight.recip_apply, Weight.recip_apply,
            extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm a ha,
            extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm k hkη,
            model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨a.val, ha⟩ a'.isLt,
            prefixWeight_apply_of_lt M.Λ' ⟨k.val, hkη⟩ k'.isLt]
        rw [hcf_eq, hreca]
        exact sliceEmbed_last_zero_mem_HclassFn M hj_last_eq hj_last (hrel.2.2 k' hk1 hkη a')
      · have hal : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
        have hcf0 : (B_slice.L k).coeff a = 0 := by
          funext u
          rw [hLk_eq, hal]
          change sliceVField η j_last θ₀ (M.sys.L k') u (Fin.last η) = 0
          rw [sliceVField_apply_last]
          exact M.sys_L_tangent k' hk1 hkη j_last hj_last (sliceEmbed η j_last θ₀ u)
        rw [hcf0]
        exact ⟨0, zero_mem_Hclass _ _, rfl⟩
  have hBs_hom : B_slice ∈ HomogeneousSystem p η Λ_slice := by
    have hrel := (isHomogRelativeTo_univ_iff Λ_slice B_slice).mp hBs_rel
    refine ⟨⟨hΛs_std.hasBaseWeights, HclassFn_subset_Aclass _ _ hrel.1,
      fun k hk1 hkη => HclassFn_subset_Aclass _ _ (hrel.2.1 k hk1 hkη)⟩, hBs_rel⟩
  have hBs_norm : Normalized p η B_slice.toBoundaryData := by
    let emb' : Fin 1 ↪ Fin n := ⟨fun _ => j_last, fun a b _ => Subsingleton.elim a b⟩
    let emb'' : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun a => a.elim0⟩
    have hnl2 := (normalizedLinear M.hη_lt_n M.Λ' M.Λ'_std hM_gamma M.sys M.sys_homog M.sys_norm).2
      1 0 emb' emb'' (fun _ => hj_last) (fun b => b.elim0)
      (by rw [Set.disjoint_right]; rintro _ ⟨b, _⟩; exact b.elim0)
    apply hnl2.2 rfl B_slice.toBoundaryData
    intro k hk u
    have hkn : k.val < η := by
      rcases hk with h0 | ⟨_, hkη⟩
      · rw [h0]; exact hη_pos
      · exact hkη
    have hemb_eq : ((∑ i : Fin η,
          u ⟨i.val, Nat.lt_add_right 1 i.isLt⟩ • Cn.e ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩) +
        (∑ a : Fin 1, u ⟨η + a.val, Nat.add_lt_add_left a.isLt η⟩ • Cn.e (emb' a)) +
        (∑ b : Fin 0, (0 : Cn 0) b • Cn.e (emb'' b))) = sliceEmbed η j_last θ₀ u := by
      apply Cn.ext
      intro l
      have h0b : (∑ b : Fin 0, (0 : Cn 0) b • Cn.e (emb'' b)) = 0 := Fintype.sum_empty _
      rw [h0b, add_zero, Fin.sum_univ_one]
      simp only [Fin.val_zero, add_zero]
      rw [show emb' 0 = j_last from rfl]
      have hadd : ∀ v₁ v₂ : Cn n, (v₁ + v₂) l = v₁ l + v₂ l := fun _ _ => rfl
      rw [hadd, cn_sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
      by_cases hl1 : l.val < η
      · have hlne : l ≠ j_last := fun h => by subst h; omega
        rw [sliceEmbed_apply_lt_eta η j_last θ₀ u hl1, Finset.sum_eq_single ⟨l.val, hl1⟩]
        · simp [hlne]
        · intro i _ hi
          have hne : l ≠ ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩ := fun h =>
            hi (Fin.ext (by have := congrArg Fin.val h; exact this.symm))
          simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · by_cases hlj : l = j_last
        · subst hlj
          rw [sliceEmbed_apply_self hj_last θ₀ u]
          have hsum0 : ∑ i : Fin η, u ⟨i.val, Nat.lt_add_right 1 i.isLt⟩ *
              (if j_last = ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩ then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : j_last ≠ ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          rw [hsum0, zero_add]
          simp [Fin.last]
        · have hne_val : l.val ≠ j_last.val := Fin.val_ne_of_ne hlj
          have hlj_lt : l.val < j_last.val := by have := l.isLt; dsimp [j_last] at *; omega
          rw [sliceEmbed_apply_between η j_last θ₀ u (not_lt.mp hl1) hlj_lt]
          have hsum0 : ∑ i : Fin η, u ⟨i.val, Nat.lt_add_right 1 i.isLt⟩ *
              (if l = ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩ then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : l ≠ ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          rw [hsum0, zero_add]
          simp [hlj]
    have hr_slice : B_slice.toBoundaryData.r k u =
        M.sys.r ⟨k.val, lt_trans hkn M.hη_lt_n⟩ (sliceEmbed η j_last θ₀ u) := by
      rw [hBs_data]
      exact M.sliceData_r_lt j_last θ₀ hkn u
    exact hr_slice.trans (congrArg (M.sys.r ⟨k.val, _⟩) hemb_eq.symm)
  have hBs_psh : IsPshOn Set.univ B_slice.r1 := by
    have hr1_eq : B_slice.r1 = M.rho1 ∘ sliceEmbed η j_last θ₀ := by
      funext u
      unfold BoundarySystem.r1
      rw [congrArg BoundaryData.r hBs_data]
      exact M.sliceData_r_zero j_last θ₀ u
    rw [hr1_eq]
    exact Catlin.Cited.w4PshRestriction_univ_of_differentiable (differentiable_sliceEmbed η j_last θ₀) M.rho1_psh
  have hBs_C : commutatorMultitypeV B_slice = Λ_slice.prefixTuple η := by
    rw [hBs_cm]
    apply WeightTuple.ext
    intro i
    rw [Weight.prefixTuple_get_of_lt _ i (Nat.lt_succ_of_lt i.isLt)]
    change M.Λ_eta ⟨i.val, i.isLt⟩ = Λ_slice ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    exact (extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt).symm
  have hBs_lists : AllHomogAdmissibleListsVanish p η Λ_slice B_slice.toBoundaryData := by
    intro _ w' X hw'_ord hw'_adm hX_hom hX_T
    have hX_last_const : ∃ c : ℂ, ∀ u : Cn (η + 1), X u (Fin.last η) = c := by
      have hmem0 : X.coeff (Fin.last η) ∈ HclassFn Λ_slice.recip 0 := by
        have := hX_hom (Fin.last η)
        have hlast : (Fin.last η : Fin (η + 1)) = ⟨η, Nat.lt_succ_self η⟩ := Fin.ext rfl
        rw [hlast, sub_self] at this
        exact this
      rw [(Hcalculus Λ_slice hΛs_fin).1.2.2.2] at hmem0
      rcases hmem0 with ⟨c, hc⟩
      exact ⟨c, fun u => (congrFun hc u).symm⟩
    rcases hX_last_const with ⟨c, hc_last⟩
    have hLlast_eq : B_slice.L (Fin.last η) = sliceVField η j_last θ₀ (M.L' j_last) := by
      rw [congrArg BoundaryData.L hBs_data, M.sliceData_L_last j_last θ₀]
    have hLlast_one : ∀ u : Cn (η + 1), B_slice.L (Fin.last η) u (Fin.last η) = 1 := by
      intro u
      rw [hLlast_eq, sliceVField_apply_last, M.L'_tail_coeff hj_last hj_last (sliceEmbed η j_last θ₀ u)]
      simp
    have hLlast_T : B_slice.toBoundaryData.SatisfiesTOn p η B_slice.hn Set.univ (B_slice.L (Fin.last η)) := by
      have hsat := M.L'_satisfiesT hj_last
      have htan_last : IsTangentToSlices (sliceComplement η j_last) Set.univ (M.L' j_last) :=
        M.L'_tangent_sliceComplement hj_last (Or.inr rfl)
      have hfd_slice : ∀ (u : Cn (η + 1)) (Z : VField n),
          IsTangentToSlices (sliceComplement η j_last) Set.univ Z →
          fderiv ℂ (sliceEmbed η j_last θ₀) u (sliceVField η j_last θ₀ Z u) =
            Z (sliceEmbed η j_last θ₀ u) := by
        intro u Z htanZ
        apply Cn.ext
        intro l
        have hproj : (fderiv ℂ (sliceEmbed η j_last θ₀) u (sliceVField η j_last θ₀ Z u)) l =
            fderiv ℂ (fun y => sliceEmbed η j_last θ₀ y l) u (sliceVField η j_last θ₀ Z u) := by
          have hcomp := (EuclideanSpace.proj l : Cn n →L[ℂ] ℂ).hasFDerivAt.comp u
            ((differentiable_sliceEmbed η j_last θ₀ u).hasFDerivAt)
          change (EuclideanSpace.proj l : Cn n →L[ℂ] ℂ) (fderiv ℂ (sliceEmbed η j_last θ₀) u (sliceVField η j_last θ₀ Z u)) =
            fderiv ℂ ((EuclideanSpace.proj l : Cn n →L[ℂ] ℂ) ∘ sliceEmbed η j_last θ₀) u (sliceVField η j_last θ₀ Z u)
          rw [hcomp.fderiv]
          rfl
        rw [hproj]
        by_cases hl1 : l.val < η
        · have heq : (fun y => sliceEmbed η j_last θ₀ y l) =
              (EuclideanSpace.proj ⟨l.val, Nat.lt_succ_of_lt hl1⟩ : Cn (η + 1) →L[ℂ] ℂ) := by
            funext y; exact sliceEmbed_apply_lt_eta η j_last θ₀ y hl1
          rw [heq, ContinuousLinearMap.fderiv]
          exact sliceVField_apply_lt M.hη_le_n j_last θ₀ Z u hl1
        · by_cases hlj : l = j_last
          · subst hlj
            have heq : (fun y => sliceEmbed η j_last θ₀ y j_last) =
                (EuclideanSpace.proj (Fin.last η) : Cn (η + 1) →L[ℂ] ℂ) := by
              funext y; exact sliceEmbed_apply_self hj_last θ₀ y
            rw [heq, ContinuousLinearMap.fderiv]
            exact sliceVField_apply_last η j_last θ₀ Z u
          · have hl_bt : l.val < j_last.val := by
              have hlt := l.isLt
              rw [hj_last_eq]
              have hne : l.val ≠ n - 1 := fun h => hlj (Fin.ext (by rw [hj_last_eq]; exact h))
              omega
            have heq : (fun y => sliceEmbed η j_last θ₀ y l) = Function.const (Cn (η + 1)) (0 : ℂ) := by
              funext y; exact sliceEmbed_apply_between η j_last θ₀ y (not_lt.mp hl1) hl_bt
            rw [heq, fderiv_const]
            exact (htanZ l ⟨not_lt.mp hl1, hlj⟩ (sliceEmbed η j_last θ₀ u) (Set.mem_univ _)).symm
      have hr1_comp : cplx (B_slice.toBoundaryData.r ⟨0, B_slice.hn⟩) =
          cplx M.rho1 ∘ sliceEmbed η j_last θ₀ := by
        funext u
        rw [hBs_data]
        exact congrArg (fun x : ℝ => (x : ℂ)) (M.sliceData_r_zero j_last θ₀ u)
      refine ⟨fun u _ => ?_, fun a ha1 hap u _ => ?_, fun k hk1 hkη u _ => ?_⟩
      · rw [hLlast_eq, hr1_comp]
        have hdr1 : DifferentiableAt ℝ (cplx M.rho1) (sliceEmbed η j_last θ₀ u) :=
          ((Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp M.sys.r1_def.smooth)).differentiable
            (by simp) _).restrictScalars ℝ
        rw [sliceVField_apply hj_last θ₀ htan_last hdr1]
        exact hsat.1 (sliceEmbed η j_last θ₀ u) (Set.mem_univ _)
      · rw [CVField.ddbar_ofHol_ofBar]
        have haη : a.val < η := by omega
        let a' : Fin n := ⟨a.val, lt_trans haη M.hη_lt_n⟩
        have ha'1 : 1 ≤ a'.val := ha1
        have ha'η : a'.val < η := haη
        have hLa_eq : B_slice.toBoundaryData.L a = sliceVField η j_last θ₀ (M.sys.L a') := by
          rw [hBs_data, M.sliceData_L_lt j_last θ₀ ha1 haη, M.L'_of_lt ha'η]
        have htan_a : IsTangentToSlices (sliceComplement η j_last) Set.univ (M.sys.L a') :=
          fun l hl z _ => M.sys_L_tangent a' ha'1 ha'η l hl.1 z
        have hr1_real : B_slice.toBoundaryData.r ⟨0, B_slice.hn⟩ = M.rho1 ∘ sliceEmbed η j_last θ₀ := by
          funext v; rw [hBs_data]; exact M.sliceData_r_zero j_last θ₀ v
        have hr1_c2 : ContDiffAt ℝ 2 (cplx M.rho1) (sliceEmbed η j_last θ₀ u) :=
          ((Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp M.sys.r1_def.smooth)).of_le (by simp)).contDiffAt
        change LeviForm (B_slice.toBoundaryData.r ⟨0, B_slice.hn⟩) u (B_slice.L (Fin.last η) u) (B_slice.toBoundaryData.L a u) = 0
        rw [hr1_real, LeviForm,
          show cplx (M.rho1 ∘ sliceEmbed η j_last θ₀) = cplx M.rho1 ∘ sliceEmbed η j_last θ₀ from rfl,
          leviAt_comp_holomorphic isOpen_univ
          (differentiable_sliceEmbed η j_last θ₀).differentiableOn (Set.mem_univ u) hr1_c2]
        rw [hLlast_eq, hLa_eq, hfd_slice u (M.L' j_last) htan_last, hfd_slice u _ htan_a]
        have := hsat.2.1 a' ha'1 hap (sliceEmbed η j_last θ₀ u) (Set.mem_univ _)
        rwa [CVField.ddbar_ofHol_ofBar] at this
      · let k' : Fin n := ⟨k.val, lt_trans hkη M.hη_lt_n⟩
        have hrk_comp : cplx (B_slice.toBoundaryData.r k) =
            cplx (M.rho k') ∘ sliceEmbed η j_last θ₀ := by
          funext v; rw [hBs_data]; exact congrArg (fun x : ℝ => (x : ℂ)) (M.sliceData_r_lt j_last θ₀ hkη v)
        have hdrk : DifferentiableAt ℝ (cplx (M.rho k')) (sliceEmbed η j_last θ₀ u) :=
          ((Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp (M.sys.rk_smooth k' hk1 hkη))).differentiable
            (by simp) _).restrictScalars ℝ
        rw [hLlast_eq, hrk_comp, sliceVField_apply hj_last θ₀ htan_last hdrk]
        exact hsat.2.2 k' hk1 hkη (sliceEmbed η j_last θ₀ u) (Set.mem_univ _)
    have hcanon := canonicalFields (Nat.lt_succ_self η) Λ_slice hΛs_std hΛs_gamma B_slice hBs_hom hBs_norm
    have hX_eq_smul : X = fun u => c • B_slice.L (Fin.last η) u := by
      funext u
      have hXu : X u ∈ B_slice.toBoundaryData.pointwiseT p η u :=
        (satisfiesTOn_iff_pointwiseT B_slice.toBoundaryData p η B_slice.hn Set.univ X).mp hX_T u (Set.mem_univ u)
      have hLu : B_slice.L (Fin.last η) u ∈ B_slice.toBoundaryData.pointwiseT p η u :=
        (satisfiesTOn_iff_pointwiseT B_slice.toBoundaryData p η B_slice.hn Set.univ _).mp hLlast_T u (Set.mem_univ u)
      have hdiff_u : X u - c • B_slice.L (Fin.last η) u ∈ B_slice.toBoundaryData.pointwiseT p η u :=
        Submodule.sub_mem _ hXu (Submodule.smul_mem _ c hLu)
      have htail0 : ∀ l : Fin (η + 1), η ≤ l.val → (X u - c • B_slice.L (Fin.last η) u) l = 0 := by
        intro l hl
        have hl_eq : l = Fin.last η := Fin.ext (by have := l.isLt; simp [Fin.last]; omega)
        subst hl_eq
        simp [hc_last u, hLlast_one u]
      have hunit : IsUnit (canonicalMatrix B_slice.toBoundaryData p η (Nat.le_succ η) u) :=
        (hcanon.1.2.1 u).2
      have hzero := ((isUnit_canonicalMatrix_iff_pointwiseT B_slice.toBoundaryData hη
        (Nat.le_succ η) u).mp hunit) _ hdiff_u htail0
      exact sub_eq_zero.mp hzero
    have hF2 : _root_.List.Forall₂ (fun A B => ∃ α : ℂ, A = smulCV' α B)
        (Word.realizeWith B_slice.toBoundaryData.L (Fin.last η) X w')
        (Word.realize B_slice.toBoundaryData.L w') := by
      unfold Word.realizeWith Word.realize
      rw [_root_.List.forall₂_map_left_iff, _root_.List.forall₂_map_right_iff]
      refine _root_.List.forall₂_same.mpr fun ⟨a, b⟩ _ => ?_
      by_cases ha : a = Fin.last η
      · subst ha
        cases b
        · refine ⟨c, ?_⟩
          simp [Function.update_self, hX_eq_smul, cvfield_ofHol_smul]
        · refine ⟨conj c, ?_⟩
          simp [Function.update_self, hX_eq_smul, cvfield_ofBar_smul]
      · cases b
        · refine ⟨1, ?_⟩
          simp [Function.update_of_ne ha]
          ext z k <;> simp [smulCV', CVField.ofHol]
        · refine ⟨1, ?_⟩
          simp [Function.update_of_ne ha]
          ext z k <;> simp [smulCV', CVField.ofBar]
    obtain ⟨β, hβ⟩ := evalListD_scale (cplx (B_slice.toBoundaryData.r ⟨0, B_slice.hn⟩))
      (Word.realizeWith B_slice.toBoundaryData.L (Fin.last η) X w').length _ _ rfl hF2
    have hlast : (⟨η, Nat.lt_succ_self η⟩ : Fin (η + 1)) = Fin.last η := Fin.ext rfl
    rw [show (Word.realizeWith B_slice.toBoundaryData.L ⟨η, by omega⟩ X w') =
      Word.realizeWith B_slice.toBoundaryData.L (Fin.last η) X w' from by rw [hlast]]
    rw [hβ 0]
    let w : Word n := wordFromSlice η j_last w'
    have hw_slice : IsSliceWord p η j_last w := isSliceWord_wordFromSlice hj_last hw'_adm.1
    have hw_ord : w.IsOrdered := (isOrdered_wordFromSlice_iff hj_last w').mpr hw'_ord
    have hw_low : M.lowerWtSum w < 1 := by
      have h1 := M.lowerWeightSum_wordToSlice_eq j_last θ₀ w
      rw [wordToSlice_wordFromSlice hj_last w'] at h1
      rw [← h1]
      have hc_eq : Word.lowerWeightSum p (Fin.last η) (M.sliceData j_last θ₀).c w' =
          Word.lowerWeightSum p (Fin.last η) Λ_slice.toRealTuple w' := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with ha
        · have haη : a.val < η := ha.2
          let a' : Fin n := ⟨a.val, lt_trans haη M.hη_lt_n⟩
          rw [M.sliceData_c_lt j_last θ₀ haη, M.sys_c_eq ha.1 haη]
          have hval_eq : M.Λ'.toRealTuple a' = Λ_slice.toRealTuple a := by
            rw [← WithTop.coe_inj,
              M.Λ'.coe_toRealTuple_of_ne_top (M.Λ'_std.isFinite a'),
              Λ_slice.coe_toRealTuple_of_ne_top (hΛs_fin a),
              extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm a haη,
              model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨a.val, haη⟩ a'.isLt]
          rw [hval_eq]
        · rfl
      rw [hc_eq]
      exact hw'_adm.2.2
    have hzero_slice : evalListD (cplx (B_slice.toBoundaryData.r ⟨0, B_slice.hn⟩))
        (Word.realize B_slice.toBoundaryData.L w') 0 = 0 := by
      have hw_supp : ∀ x ∈ w, (1 ≤ x.1.val ∧ x.1.val < η) ∨ x.1 = j_last := fun x hx => by
        rcases hw_slice.2 x hx with ⟨hx1, hxη⟩ | hxj
        · exact Or.inl ⟨by omega, hxη⟩
        · exact Or.inr hxj
      have hreal : Word.realize B_slice.toBoundaryData.L w' =
          (Word.realize M.L' w).map (sliceCVField η j_last θ₀) := by
        rw [hBs_data, ← wordToSlice_wordFromSlice hj_last w']
        exact M.realize_wordToSlice hj_last θ₀ hw_supp
      have hr1_slice : cplx (B_slice.toBoundaryData.r ⟨0, B_slice.hn⟩) =
          cplx M.rho1 ∘ sliceEmbed η j_last θ₀ := by
        funext u
        rw [hBs_data]
        exact congrArg (fun x : ℝ => (x : ℂ)) (M.sliceData_r_zero j_last θ₀ u)
      have hLs_ok : ∀ Z ∈ Word.realize M.L' w, Z.SmoothOn Set.univ ∧
          IsTangentToSlices (sliceComplement η j_last) Set.univ Z.hol ∧
          IsTangentToSlices (sliceComplement η j_last) Set.univ Z.bar := by
        intro Z hZ
        rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, b⟩, hmem, rfl⟩
        have hidx := hw_supp (idx, b) hmem
        have h1 : 1 ≤ idx.val := by
          rcases hidx with ⟨h, _⟩ | rfl
          · exact h
          · have := M.hpη; omega
        have hcont : ContDiffOn ℝ ∞ (M.L' idx) Set.univ := (M.L'_contDiff h1).contDiffOn
        have htan := M.L'_tangent_sliceComplement hj_last hidx
        cases b
        · exact ⟨⟨hcont, contDiffOn_const⟩, htan, fun _ _ _ _ => rfl⟩
        · exact ⟨⟨contDiffOn_const, hcont⟩, fun _ _ _ _ => rfl, htan⟩
      have hsm_r1 : ContDiffOn ℝ ∞ (cplx M.rho1) Set.univ :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          (contDiffOn_univ.mpr (contDiffOn_univ.mp M.sys.r1_def.smooth))
      rw [hreal, hr1_slice, evalListD_map_sliceCVField hj_last θ₀ hsm_r1
          _ (Word.realize M.L' w) rfl hLs_ok 0]
      exact hV_last.2 w hw_slice hw_ord hw_low
    rw [hzero_slice, mul_zero]
  have hThm61 : Thm61Hyp p η Λ_slice B_slice :=
    ⟨Nat.lt_succ_self η, hΛs_gamma, hΛs_std, hBs_hom, hBs_norm, hBs_psh, hBs_C, hBs_lists⟩
  have hconc61 := h61 Λ_slice B_slice hThm61
  intro k hk z
  have hkη : k.val < η := by
    rcases hk with h0 | ⟨_, hkη⟩
    · rw [h0]; exact hη_pos
    · exact hkη
  let k' : Fin (η + 1) := ⟨k.val, Nat.lt_succ_of_lt hkη⟩
  have hk' : IsActiveSystemIdx p η k' := by
    rcases hk with h0 | ⟨hk1, hkη'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hk1, hkη'⟩
  have htf_k := hconc61 k' hk'
  let u : Cn (η + 1) := Cn.mk fun a : Fin (η + 1) =>
    if ha : a.val < η then z ⟨a.val, lt_trans ha M.hη_lt_n⟩ else z j_last
  have hslice_u : sliceEmbed η j_last θ₀ u =
      Cn.mk fun i : Fin n => if η ≤ i.val ∧ i.val < n - 1 then 0 else z i := by
    apply Cn.ext
    intro i
    by_cases hi1 : i.val < η
    · have hnot : ¬ (η ≤ i.val ∧ i.val < n - 1) := by omega
      rw [sliceEmbed_apply_lt_eta η j_last θ₀ u hi1]
      simp [u, hi1, hnot]
    · by_cases hi2 : i.val < j_last.val
      · have hcond : η ≤ i.val ∧ i.val < n - 1 := ⟨not_lt.mp hi1, hi2⟩
        rw [sliceEmbed_apply_between η j_last θ₀ u (not_lt.mp hi1) hi2]
        simp [hcond]
      · have hieq : i = j_last := Fin.ext (by dsimp [j_last] at *; omega)
        subst hieq
        have hnot : ¬ (η ≤ j_last.val ∧ j_last.val < n - 1) := by dsimp [j_last]; omega
        rw [sliceEmbed_apply_self hj_last θ₀ u]
        simp [u, hnot]
  have hslice_head : sliceEmbed η j_last θ₀ (headProj η u) = headProj η z := by
    apply Cn.ext
    intro i
    by_cases hi1 : i.val < η
    · rw [sliceEmbed_apply_lt_eta η j_last θ₀ (headProj η u) hi1,
        headProj_apply_of_lt η u _ hi1, headProj_apply_of_lt η z i hi1]
      simp [u, hi1]
    · rw [headProj_apply_of_ge η z i (not_lt.mp hi1)]
      by_cases hi2 : i.val < j_last.val
      · exact sliceEmbed_apply_between η j_last θ₀ (headProj η u) (not_lt.mp hi1) hi2
      · have hieq : i = j_last := Fin.ext (by dsimp [j_last] at *; omega)
        subst hieq
        rw [sliceEmbed_apply_self hj_last θ₀ (headProj η u),
          headProj_apply_of_ge η u (Fin.last η) (by simp)]
  have htf_u := htf_k u
  have hL_eq : B_slice.toBoundaryData.r k' u =
      M.rho k (Cn.mk fun i => if η ≤ i.val ∧ i.val < n - 1 then 0 else z i) := by
    rw [hBs_data, M.sliceData_r_lt j_last θ₀ hkη u, hslice_u]
  have hR_eq : B_slice.toBoundaryData.r k' (headProj η u) = M.rho k (headProj η z) := by
    rw [hBs_data, M.sliceData_r_lt j_last θ₀ hkη (headProj η u), hslice_head]
  rw [← hL_eq, ← hR_eq]
  exact htf_u

private theorem thm63_stepC11 {n p η : ℕ} (M : model10 n p η)
    (hη_pos : 0 < η)
    (hM_gamma : M.Λ'.InGammaNV (η + 1))
    (hPrev : p + 2 ≤ η → Level63 p (η - 1))
    (h64 : Level64 p η)
    (hC8_iii : ∀ w : Word n, w.IsRangeWord (p + 1) (n - 1) → w.IsOrdered →
      M.lowerWtSum w < 1 → (∃ i : Fin n, η ≤ i.val ∧ 1 ≤ w.countIdx i) →
      evalListD (cplx M.rho1) (Word.realize M.L' w) 0 = 0)
    (hC8_iv : ∀ w : Word n, w.IsRangeWord (p + 1) (η - 1) → w.IsOrdered →
      M.lowerWtSum w < 1 → evalListD (cplx M.rho1) (Word.realize M.L' w) 0 = 0)
    (j : Fin n) (hj : η ≤ j.val) (hj1 : j.val + 1 < n)
    (hK_succ : thm63K M (j.val + 1)) : thm63K M j.val := by
  have hη : p + 1 ≤ η := M.hpη
  have hM_rho_hom : ∀ k : Fin n, IsActiveSystemIdx p η k →
      cplx (M.rho k) ∈ HclassFn M.Λ'.recip (M.Λ'.recip k) := by
    intro k hk
    have hrel := (isHomogRelativeTo_univ_iff M.Λ' M.sys).mp M.sys_homog.2
    rcases hk with hk0 | ⟨hk1, hkη⟩
    · have hk_eq : k = ⟨0, M.hn⟩ := Fin.ext hk0
      rw [hk_eq]
      exact hrel.1
    · exact hrel.2.1 k hk1 hkη
  have hM_rho_zero : ∀ k : Fin n, IsActiveSystemIdx p η k → M.rho k 0 = 0 := by
    intro k hk
    have h0c : cplx (M.rho k) 0 = 0 :=
      (Hcalculus M.Λ' M.Λ'_std.isFinite).2.2.2.1 (M.Λ'.recip k)
        ((Weight.isFinite_iff_recip_pos M.Λ').mp M.Λ'_std.isFinite k) |>.2 _
        (hM_rho_hom k hk)
    exact Complex.ofReal_eq_zero.mp h0c
  -- C11(a): ρ_k vanishes on A_{j+2} = tailSubspace n (j.val + 1)
  have stepC11a : ∀ k : Fin n, IsActiveSystemIdx p η k →
      ∀ z ∈ tailSubspace n (j.val + 1), M.rho k z = 0 := by
    intro k hk z hz
    have hz_eq : z = Cn.mk fun i : Fin n => if η ≤ i.val ∧ i.val < j.val + 1 then 0 else z i := by
      apply Cn.ext
      intro i
      dsimp only
      split_ifs with hi
      · exact hz i (by omega)
      · rfl
    have hhead0 : headProj η z = 0 := by
      apply Cn.ext
      intro i
      by_cases hi : i.val < η
      · rw [headProj_apply_of_lt η z i hi]; exact hz i (by omega)
      · rw [headProj_apply_of_ge η z i (not_lt.mp hi)]; rfl
    rw [hz_eq, hK_succ k hk z, hhead0]
    exact hM_rho_zero k hk
  -- C11(b): L'_l(z) = e_l on tailSubspace n (j.val + 1) for l ≥ j.val + 1
  have hdz_vanish_tail : ∀ (f : Cn n → ℂ), ContDiffOn ℝ ∞ f Set.univ →
      (∀ z ∈ tailSubspace n (j.val + 1), f z = 0) →
      ∀ (l : Fin n), j.val + 1 ≤ l.val → ∀ z ∈ tailSubspace n (j.val + 1), dz l f z = 0 := by
    intro f hf hf0 l hl z hz
    have hdir : ∀ (v : Cn n), (∀ i : Fin n, i.val < j.val + 1 → v i = 0) →
        fderiv ℝ f z v = 0 := by
      intro v hv
      have hdiff : DifferentiableAt ℝ f z :=
        ((hf.differentiableOn (by simp)) z (Set.mem_univ z)).differentiableAt
          (isOpen_univ.mem_nhds (Set.mem_univ z))
      have hline : (fun t : ℝ => f (z + t • v)) = fun _ => 0 := by
        funext t
        apply hf0
        intro i hi
        simp [hz i hi, hv i hi]
      have hd1 : HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
        have hline_at : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
          have hsm := (hasDerivAt_id (0 : ℝ)).smul_const v
          simpa using hsm.const_add z
        have hf0' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]
          exact hdiff.hasFDerivAt
        exact hf0'.comp_hasDerivAt 0 hline_at
      have hd2 : HasDerivAt (fun t : ℝ => f (z + t • v)) 0 0 := by
        rw [hline]; exact hasDerivAt_const 0 (0 : ℂ)
      exact hd1.unique hd2
    have h1 : fderiv ℝ f z (Cn.e l) = 0 := hdir (Cn.e l) fun i hi => by
      have hne : i ≠ l := fun h => by subst h; omega
      simp [hne]
    have h2 : fderiv ℝ f z (Complex.I • Cn.e l) = 0 := hdir (Complex.I • Cn.e l) fun i hi => by
      have hne : i ≠ l := fun h => by subst h; omega
      simp [PiLp.smul_apply, smul_eq_mul, hne]
    simp [dz, dzDir, h1, h2]
  have stepC11b : ∀ l : Fin n, j.val + 1 ≤ l.val →
      ∀ z ∈ tailSubspace n (j.val + 1), M.L' l z = Cn.e l := by
    intro l hl z hz
    refine M.L'_eq_coord_of_deriv_zero (by omega) ?_ (fun k hk1 hkη => ?_) (fun m hm1 hmp => ?_)
    · exact hdz_vanish_tail (cplx M.rho1)
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_univ.mpr (contDiffOn_univ.mp M.sys.r1_def.smooth)))
        (fun w hw => by
          change ((M.rho ⟨0, M.hn⟩ w : ℝ) : ℂ) = 0
          rw [stepC11a ⟨0, M.hn⟩ (zero_isActiveSystemIdx M.hn p η) w hw, Complex.ofReal_zero]) l hl z hz
    · exact hdz_vanish_tail (cplx (M.rho k))
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_univ.mpr (contDiffOn_univ.mp (M.sys.rk_smooth k hk1 hkη))))
        (fun w hw => by
          change ((M.rho k w : ℝ) : ℂ) = 0
          rw [stepC11a k (Or.inr ⟨hk1, hkη⟩) w hw, Complex.ofReal_zero]) l hl z hz
    · have hpnull := (pshNull hj1 isOpen_univ M.rho1_psh
        (fun w hw => stepC11a ⟨0, M.hn⟩ (zero_isActiveSystemIdx M.hn p η) w hw.2)
        z ⟨Set.mem_univ z, hz⟩ l hl).1 (M.sys.L m z)
      unfold LeviForm leviAt
      have hsum_e : ∀ (ξ : Cn n), (∑ a : Fin n, ∑ k' : Fin n,
          dz a (dzbar k' (cplx M.rho1)) z * (Cn.e l : Cn n) a * conj (ξ k')) =
          ∑ k' : Fin n, dz l (dzbar k' (cplx M.rho1)) z * conj (ξ k') := by
        intro ξ
        rw [Finset.sum_eq_single l]
        · simp
        · intro a _ hal
          simp [Ne.symm hal]
        · intro hm; exact False.elim (hm (Finset.mem_univ l))
      rw [hsum_e]
      exact hpnull
  -- C11(c): HypVj j θ holds for all θ
  let qdim : ℕ := n - (j.val + 1)
  have hq_tail : ∀ θ : Cn qdim, M.q j θ = tailEmbed' n (j.val + 1) θ := by
    intro θ
    apply Cn.ext
    intro k
    dsimp [model10.q, sliceBasePoint]
    by_cases hk1 : k.val < η
    · rw [sliceEmbed_apply_lt_eta η j θ 0 hk1, tailEmbed'_apply_of_lt θ k (by omega)]; rfl
    · by_cases hk2 : k.val < j.val
      · rw [sliceEmbed_apply_between η j θ 0 (not_lt.mp hk1) hk2,
          tailEmbed'_apply_of_lt θ k (by omega)]
      · by_cases hk3 : k.val = j.val
        · have hkj : k = j := Fin.ext hk3
          rw [hkj, sliceEmbed_apply_self hj θ 0, tailEmbed'_apply_of_lt θ j (by omega)]; rfl
        · have hgt : j.val < k.val := by omega
          rw [sliceEmbed_apply_gt hj θ 0 hgt, tailEmbed'_apply_of_ge θ k (by omega)]
  have stepC11c : ∀ θ : Cn qdim, M.HypVj j θ := by
    intro θ
    refine ⟨⟨?_, fun k hk1 hkη => ?_⟩, fun w hw_slice hw_ord hw_low => ?_⟩
    · rw [hq_tail θ]
      exact stepC11a ⟨0, M.hn⟩ (zero_isActiveSystemIdx M.hn p η) _ (tailEmbed'_mem_tailSubspace θ)
    · rw [hq_tail θ]
      exact stepC11a k (Or.inr ⟨hk1, hkη⟩) _ (tailEmbed'_mem_tailSubspace θ)
    · let h : Cn n → ℂ := evalListD (cplx M.rho1) (Word.realize M.L' w)
      have hr1_H : cplx M.rho1 ∈ HclassFn M.Λ'.recip 1 := by
        have h1 := hM_rho_hom ⟨0, M.hn⟩ (zero_isActiveSystemIdx M.hn p η)
        have hrec0 : M.Λ'.recip ⟨0, M.hn⟩ = 1 := by
          rw [Weight.recip_apply, M.Λ'_std.hasBaseWeights.1 M.hn, wtRecip_one]
        rwa [hrec0] at h1
      have hidx_ge1 : ∀ x ∈ w, 1 ≤ x.1.val := by
        intro x hmem
        rcases hw_slice.2 x hmem with ⟨hlo, _⟩ | hxj
        · exact le_trans (by omega : 1 ≤ p + 1) hlo
        · rw [hxj]; exact le_trans (by omega : 1 ≤ p + 1) (le_trans M.hpη hj)
      have hL'_VF : ∀ x ∈ w,
          (if x.2 then CVField.ofBar (M.L' x.1) else CVField.ofHol (M.L' x.1)) ∈
            HclassVF M.Λ'.recip (M.Λ'.recip x.1) ∧
          (if x.2 then CVField.ofBar (M.L' x.1) else CVField.ofHol (M.L' x.1)).IsPure := by
        intro ⟨idx, b⟩ hmem
        have h1 : 1 ≤ idx.val := hidx_ge1 (idx, b) hmem
        have hhom := M.L'_homog h1
        cases b
        · exact ⟨ofHol_mem_HclassVF' hhom, CVField.isPure_ofHol _⟩
        · refine ⟨fun m => ⟨⟨0, zero_mem_Hclass _ _, funext fun _ => by simp [CVField.coeff]⟩, ?_⟩,
            CVField.isPure_ofBar _⟩
          have hc : (fun z : Cn n => conj (M.L' idx z m)) ∈
              HclassFn M.Λ'.recip (M.Λ'.recip m - M.Λ'.recip idx) := by
            have himg := ((Hcalculus M.Λ' M.Λ'_std.isFinite).2.1.2 (M.Λ'.recip m - M.Λ'.recip idx)).2
            rw [← himg]
            exact ⟨(M.L' idx).coeff m, hhom m, rfl⟩
          exact hc
      have hw_len : 2 ≤ (Word.realize M.L' w).length := by simpa [Word.realize] using hw_slice.1
      let σ : Fin (Word.realize M.L' w).length → ℝ := fun i =>
        M.Λ'.recip (w[i.val]'(by simpa [Word.realize] using i.isLt)).1
      have hLW := listWeight M.Λ' M.Λ'_std.isFinite hr1_H (Word.realize M.L' w) hw_len σ
        (fun i => by
          have hget : (Word.realize M.L' w).get i =
              if (w[i.val]'(by simpa [Word.realize] using i.isLt)).2 then
                CVField.ofBar (M.L' (w[i.val]'(by simpa [Word.realize] using i.isLt)).1)
              else CVField.ofHol (M.L' (w[i.val]'(by simpa [Word.realize] using i.isLt)).1) := by
            have hi : i.val < w.length := by simpa [Word.realize] using i.isLt
            have h1 : (Word.realize M.L' w).get i =
                (w.map (fun xb => if xb.2 then CVField.ofBar (M.L' xb.1) else CVField.ofHol (M.L' xb.1)))[i.val]'(by simpa using hi) := rfl
            rw [h1, _root_.List.getElem_map]
          rw [hget]
          exact hL'_VF _ (_root_.List.getElem_mem (by simpa [Word.realize] using i.isLt)))
      rcases hLW.1 with ⟨P, _, hP_eq⟩
      let Q : Poly (Fin qdim) := tailEmbedPoly (m := j.val + 1) P
      have hQ_eq : ∀ θ' : Cn qdim, h (M.q j θ') = Poly.toFn Q θ' := by
        intro θ'
        dsimp only [h]
        rw [hq_tail θ', hP_eq, toFn_tailEmbedPoly]
      suffices hQ0 : Poly.toFn Q = 0 by
        have := congrFun hQ0 θ
        rwa [← hQ_eq θ] at this
      refine ((polyLine Q).1 fun α β => ?_).2
      let rs := restrictSubspace hj1 isOpen_univ
      let X_const : Fin qdim × Bool → CVField qdim := fun bu =>
        if bu.2 then CVField.ofBar (fun _ => Cn.e bu.1) else CVField.ofHol (fun _ => Cn.e bu.1)
      let ls_hol : _root_.List (Fin qdim × Bool) :=
        (_root_.List.finRange qdim).flatMap fun b => _root_.List.replicate (α b) (b, false)
      let ls_bar : _root_.List (Fin qdim × Bool) :=
        (_root_.List.finRange qdim).flatMap fun b => _root_.List.replicate (β b) (b, true)
      let ls_wirt : _root_.List (Fin qdim × Bool) := ls_hol ++ ls_bar
      let ls_ord : _root_.List (Fin qdim × Bool) :=
        (_root_.List.finRange qdim).reverse.flatMap fun b =>
          _root_.List.replicate (α b) (b, false) ++ _root_.List.replicate (β b) (b, true)
      have happly_rep : ∀ (Z : CVField qdim) (k : ℕ) (g : Cn qdim → ℂ),
          CVField.applyList (_root_.List.replicate k Z) g = (Z.apply)^[k] g := by
        intro Z k g
        induction k with
        | zero => rfl
        | succ k ih => rw [_root_.List.replicate_succ, CVField.applyList_cons, ih, Function.iterate_succ_apply']
      have happly_append : ∀ (L₁ L₂ : _root_.List (CVField qdim)) (g : Cn qdim → ℂ),
          CVField.applyList (L₁ ++ L₂) g = CVField.applyList L₁ (CVField.applyList L₂ g) := by
        intro L₁ L₂ g
        induction L₁ with
        | nil => rfl
        | cons A tl ih => rw [_root_.List.cons_append, CVField.applyList_cons, ih, CVField.applyList_cons]
      have happly_flatMap : ∀ {γ : Type} (l : _root_.List γ) (F : γ → _root_.List (CVField qdim))
          (step : γ → (Cn qdim → ℂ) → (Cn qdim → ℂ)) (g : Cn qdim → ℂ),
          (∀ c h, CVField.applyList (F c) h = step c h) →
          CVField.applyList (l.flatMap F) g = l.foldr step g := by
        intro γ l F step g hstep
        induction l with
        | nil => rfl
        | cons c tl ih =>
          rw [_root_.List.flatMap_cons, happly_append, ih, _root_.List.foldr_cons, hstep]
      have hwirt_eq : wirt α β (Poly.toFn Q) =
          CVField.applyList (ls_wirt.map X_const) (Poly.toFn Q) := by
        dsimp only [ls_wirt, ls_hol, ls_bar]
        rw [_root_.List.map_append, happly_append, _root_.List.map_flatMap, _root_.List.map_flatMap]
        have hhol_eq : ∀ g : Cn qdim → ℂ,
            CVField.applyList ((_root_.List.finRange qdim).flatMap
                (fun b => (_root_.List.replicate (α b) (b, false)).map X_const)) g =
              (_root_.List.finRange qdim).foldr (fun b fn => (dzDir (Cn.e b))^[α b] fn) g := by
          intro g
          refine happly_flatMap _ _ _ g fun b fn => ?_
          rw [_root_.List.map_replicate, happly_rep]
          have hax : (X_const (b, false)).apply = dzDir (Cn.e b) := by
            funext f z
            change (CVField.ofHol (fun _ => Cn.e b)).apply f z = _
            rw [CVField.apply_ofHol, VField.apply_eq_dzDir]
          rw [hax]
        have hbar_eq : ∀ g : Cn qdim → ℂ,
            CVField.applyList ((_root_.List.finRange qdim).flatMap
                (fun b => (_root_.List.replicate (β b) (b, true)).map X_const)) g =
              (_root_.List.finRange qdim).foldr (fun b fn => (dzbarDir (Cn.e b))^[β b] fn) g := by
          intro g
          refine happly_flatMap _ _ _ g fun b fn => ?_
          rw [_root_.List.map_replicate, happly_rep]
          have hax : (X_const (b, true)).apply = dzbarDir (Cn.e b) := by
            funext f z
            change (CVField.ofBar (fun _ => Cn.e b)).apply f z = _
            rw [CVField.apply_ofBar, VField.applyBar_eq_dzbarDir]
          rw [hax]
        rw [hbar_eq, hhol_eq]
        rfl
      have hperm_wirt : ls_wirt.Perm ls_ord := by
        rw [_root_.List.perm_iff_count]
        intro ⟨b₀, u₀⟩
        have hcount_flat : ∀ (l : _root_.List (Fin qdim)) (f : Fin qdim → _root_.List (Fin qdim × Bool)),
            (l.flatMap f).count (b₀, u₀) = (l.map fun x => (f x).count (b₀, u₀)).sum := by
          intro l f
          induction l with
          | nil => simp
          | cons a tl ih => simp [_root_.List.count_append, ih]
        simp only [ls_wirt, ls_hol, ls_bar, ls_ord, _root_.List.count_append, hcount_flat]
        have hrev : (((_root_.List.finRange qdim).reverse.map fun x =>
              ((_root_.List.replicate (α x) (x, false)).count (b₀, u₀) +
                (_root_.List.replicate (β x) (x, true)).count (b₀, u₀))).sum) =
            ((_root_.List.finRange qdim).map fun x =>
              ((_root_.List.replicate (α x) (x, false)).count (b₀, u₀) +
                (_root_.List.replicate (β x) (x, true)).count (b₀, u₀))).sum := by
          rw [_root_.List.map_reverse, _root_.List.sum_reverse]
        rw [hrev]
        clear hrev
        induction (_root_.List.finRange qdim) with
        | nil => simp
        | cons a tl ih =>
          simp only [_root_.List.map_cons, _root_.List.sum_cons]
          omega
      have happly_perm : ∀ {l₁ l₂ : _root_.List (Fin qdim × Bool)}, l₁.Perm l₂ →
          ∀ {g : Cn qdim → ℂ}, ContDiffOn ℝ ∞ g Set.univ →
          CVField.applyList (l₁.map X_const) g = CVField.applyList (l₂.map X_const) g := by
        intro l₁ l₂ hp
        induction hp with
        | nil => intro _ _; rfl
        | cons x _ ih =>
          intro g hg
          simp only [_root_.List.map_cons, CVField.applyList_cons, ih hg]
        | swap x y tl =>
          intro g hg
          simp only [_root_.List.map_cons, CVField.applyList_cons]
          have htl_sm : ContDiffOn ℝ ∞ (CVField.applyList (tl.map X_const) g) Set.univ := by
            clear x y
            induction tl with
            | nil => exact hg
            | cons z tl' ih' =>
              rw [_root_.List.map_cons, CVField.applyList_cons]
              refine cvfield_apply_contDiffOn_univ ?_ ih'
              cases hbz : z.2
              · have hx : X_const z = CVField.ofHol (fun _ => Cn.e z.1) := by simp [X_const, hbz]
                rw [hx]; exact ⟨contDiffOn_const, contDiffOn_const⟩
              · have hx : X_const z = CVField.ofBar (fun _ => Cn.e z.1) := by simp [X_const, hbz]
                rw [hx]; exact ⟨contDiffOn_const, contDiffOn_const⟩
          funext ζ
          exact rs.2.2 (Cn.e y.1) (Cn.e x.1) y.2 x.2 isOpen_univ htl_sm ζ (Set.mem_univ ζ)
        | trans _ _ ih1 ih2 =>
          intro g hg
          exact (ih1 hg).trans (ih2 hg)
      have hQ_sm : ContDiffOn ℝ ∞ (Poly.toFn Q) Set.univ := (Poly.contDiff_toFn_real Q).contDiffOn
      rw [hwirt_eq, happly_perm hperm_wirt hQ_sm]
      let w_tail : Word n := ls_ord.map fun bu => (⟨j.val + 1 + bu.1.val, by have := bu.1.isLt; omega⟩, bu.2)
      by_cases hwt_empty : w_tail = []
      · have hls_empty : ls_ord = [] := by simpa [w_tail] using hwt_empty
        rw [hls_empty]
        change Poly.toFn Q 0 = 0
        rw [← hQ_eq 0]
        have hq0 : M.q j 0 = 0 := by
          rw [hq_tail 0]
          apply Cn.ext; intro k
          by_cases hk : j.val + 1 ≤ k.val
          · rw [tailEmbed'_apply_of_ge 0 k hk]; rfl
          · rw [tailEmbed'_apply_of_lt 0 k (not_le.mp hk)]; rfl
        rw [hq0]
        by_cases hj_cnt : 1 ≤ w.countIdx j
        · have hw_range : w.IsRangeWord (p + 1) (n - 1) := by
            refine ⟨hw_slice.1, fun x hx => ?_⟩
            rcases hw_slice.2 x hx with ⟨hx1, hxη⟩ | hxj
            · exact ⟨hx1, by omega⟩
            · rw [hxj]; exact ⟨by omega, by omega⟩
          exact hC8_iii w hw_range hw_ord hw_low ⟨j, hj, hj_cnt⟩
        · have hw_head : w.IsRangeWord (p + 1) (η - 1) := by
            refine ⟨hw_slice.1, fun x hx => ?_⟩
            rcases hw_slice.2 x hx with ⟨hx1, hxη⟩ | hxj
            · exact ⟨hx1, by omega⟩
            · exfalso
              have hcnt : 1 ≤ w.countIdx x.1 := by
                rw [Word.countIdx]
                exact _root_.List.length_pos_of_mem (_root_.List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩)
              rw [hxj] at hcnt
              omega
          exact hC8_iv w hw_head hw_ord hw_low
      · have hwt_ne : w_tail ≠ [] := hwt_empty
        have hQ_comp : Poly.toFn Q = h ∘ tailEmbed' n (j.val + 1) := by
          funext θ'
          rw [← hQ_eq θ', hq_tail θ']
          rfl
        rw [hQ_comp]
        let ℓ' : ℕ := ls_ord.length
        let l_idx : Fin ℓ' → Fin n := fun r => ⟨j.val + 1 + (ls_ord[r.val]).1.val, by
          have := (ls_ord[r.val]).1.isLt; omega⟩
        let b_fn : Fin ℓ' → Cn qdim := fun r => Cn.e (ls_ord[r.val]).1
        let u_fn : Fin ℓ' → Bool := fun r => (ls_ord[r.val]).2
        let X_fn : Fin ℓ' → VField n := fun r => M.L' (l_idx r)
        have hX_cond : ∀ r : Fin ℓ',
            ContDiffOn ℝ ∞ (X_fn r) Set.univ ∧
            (∀ z ∈ (Set.univ : Set (Cn n)), ∀ i : Fin n, j.val + 1 ≤ i.val →
              X_fn r z i = b_fn r ⟨i.val - (j.val + 1), by have := i.isLt; omega⟩) ∧
            (∀ z ∈ Set.univ ∩ tailSubspace n (j.val + 1), ∀ i : Fin n, i.val < j.val + 1 →
              X_fn r z i = 0) := by
          intro r
          have hr_ge : η ≤ (l_idx r).val := by dsimp [l_idx]; omega
          have hr_ge' : j.val + 1 ≤ (l_idx r).val := by dsimp [l_idx]; omega
          have hr_1 : 1 ≤ (l_idx r).val := by dsimp [l_idx]; omega
          refine ⟨(M.L'_contDiff hr_1).contDiffOn, fun z _ i hi => ?_, fun z hz i hi => ?_⟩
          · rw [M.L'_tail_coeff hr_ge (by omega) z]
            have hcn : (b_fn r).ofLp ⟨i.val - (j.val + 1), by have := i.isLt; omega⟩ =
                if ⟨i.val - (j.val + 1), by have := i.isLt; omega⟩ = (ls_ord[r.val]).1 then (1 : ℂ) else 0 :=
              Cn.e_apply (ls_ord[r.val]).1 ⟨i.val - (j.val + 1), by have := i.isLt; omega⟩
            rw [hcn]
            have hiff : (⟨i.val - (j.val + 1), by have := i.isLt; omega⟩ : Fin qdim) = (ls_ord[r.val]).1 ↔
                i = l_idx r := by
              dsimp only [l_idx]; simp [Fin.ext_iff]; omega
            exact ite_congr (propext hiff.symm) (fun _ => rfl) (fun _ => rfl)
          · have hstep : M.L' (l_idx r) z = Cn.e (l_idx r) := stepC11b (l_idx r) hr_ge' z hz.2
            have hi_eq : (X_fn r z).ofLp i = (Cn.e (l_idx r)).ofLp i :=
              congrArg (fun v : Cn n => v.ofLp i) hstep
            rw [hi_eq, Cn.e_apply]
            have hne : i ≠ l_idx r := fun h => by
              have := congrArg Fin.val h; dsimp [l_idx] at this; omega
            simp [hne]
        have hLs_h : ContDiffOn ℝ ∞ h Set.univ := by
          dsimp only [h]; rw [hP_eq]; exact (Poly.contDiff_toFn_real P).contDiffOn
        have hrs1 := rs.2.1 ℓ' b_fn X_fn u_fn hX_cond h hLs_h 0 (Set.mem_univ (tailEmbed' n (j.val + 1) 0))
        have hL_ord_map : ls_ord.map X_const =
            _root_.List.ofFn (fun r : Fin ℓ' => if u_fn r then CVField.ofBar (fun _ => b_fn r) else CVField.ofHol (fun _ => b_fn r)) := by
          refine _root_.List.ext_get (by simp [ℓ']) fun m hm1 hm2 => ?_
          simp [ℓ', X_const, u_fn, b_fn]
        have hL_tail_map : Word.realize M.L' w_tail =
            _root_.List.ofFn (fun r : Fin ℓ' => if u_fn r then CVField.ofBar (X_fn r) else CVField.ofHol (X_fn r)) := by
          refine _root_.List.ext_get (by simp [ℓ', w_tail, Word.realize]) fun m hm1 hm2 => ?_
          simp [ℓ', w_tail, Word.realize, u_fn, X_fn, l_idx]
        have hrs1' : CVField.applyList (ls_ord.map X_const) (h ∘ tailEmbed' n (j.val + 1)) 0 =
            CVField.applyList (Word.realize M.L' w_tail) h (tailEmbed' n (j.val + 1) 0) := by
          rw [hL_ord_map, hL_tail_map]
          exact hrs1.symm
        rw [hrs1']
        have h0_eq : tailEmbed' n (j.val + 1) (0 : Cn qdim) = 0 := by
          apply Cn.ext; intro i
          by_cases hi : j.val + 1 ≤ i.val
          · rw [tailEmbed'_apply_of_ge 0 i hi]; rfl
          · rw [tailEmbed'_apply_of_lt 0 i (not_le.mp hi)]; rfl
        rw [h0_eq, ← evalListD_append_applyList (cplx M.rho1) (Word.realize M.L' w_tail) (Word.realize M.L' w) hw_len]
        have hreal_app : Word.realize M.L' w_tail ++ Word.realize M.L' w =
            Word.realize M.L' (w_tail ++ w) := by
          simp [Word.realize]
        rw [hreal_app]
        have hfull_range : (w_tail ++ w).IsRangeWord (p + 1) (n - 1) := by
          refine ⟨by have := hw_slice.1; simp only [_root_.List.length_append]; omega, fun x hx => ?_⟩
          rcases _root_.List.mem_append.mp hx with hx_t | hx_w
          · rcases _root_.List.mem_map.mp hx_t with ⟨bu, _, rfl⟩
            exact ⟨by dsimp; omega, by have := bu.1.isLt; dsimp; omega⟩
          · rcases hw_slice.2 x hx_w with ⟨hx1, hxη⟩ | hxj
            · exact ⟨hx1, by omega⟩
            · rw [hxj]; exact ⟨by omega, by omega⟩
        have hwt_ord : w_tail.IsOrdered := by
          dsimp only [w_tail, ls_ord, Word.IsOrdered]
          rw [_root_.List.map_map, _root_.List.map_flatMap]
          have hpw : ∀ (l : _root_.List (Fin qdim)), l.Pairwise (· ≥ ·) →
              (l.flatMap fun b =>
                (_root_.List.replicate (α b) (b, false) ++ _root_.List.replicate (β b) (b, true)).map
                  (fun bu => (⟨j.val + 1 + bu.1.val, by have := bu.1.isLt; omega⟩ : Fin n))).Pairwise (· ≥ ·) := by
            intro l hl
            induction l with
            | nil => simp
            | cons a tl ih =>
              rw [_root_.List.pairwise_cons] at hl
              rw [_root_.List.flatMap_cons, _root_.List.pairwise_append]
              refine ⟨?_, ih hl.2, fun x hx y hy => ?_⟩
              · have hc : ∀ (k : ℕ) (u : Bool),
                    ((_root_.List.replicate k (a, u)).map fun bu =>
                      (⟨j.val + 1 + bu.1.val, by have := bu.1.isLt; omega⟩ : Fin n)).Pairwise (· ≥ ·) := by
                  intro k u
                  rw [_root_.List.map_replicate, _root_.List.pairwise_replicate]
                  exact Or.inr le_rfl
                rw [_root_.List.map_append, _root_.List.pairwise_append]
                refine ⟨hc _ _, hc _ _, fun x hx y hy => ?_⟩
                simp only [_root_.List.map_replicate, _root_.List.mem_replicate] at hx hy
                rw [hx.2, hy.2]
              · simp only [_root_.List.map_append, _root_.List.mem_append, _root_.List.map_replicate,
                  _root_.List.mem_replicate] at hx
                rcases _root_.List.mem_flatMap.mp hy with ⟨b, hb, hy'⟩
                simp only [_root_.List.map_append, _root_.List.mem_append, _root_.List.map_replicate,
                  _root_.List.mem_replicate] at hy'
                have hba : b ≤ a := hl.1 b hb
                rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hy' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                  exact Fin.mk_le_mk.mpr (by omega)
          refine hpw _ ?_
          rw [_root_.List.pairwise_reverse]
          have hfin : (_root_.List.finRange qdim).Pairwise (· ≤ ·) := by
            rw [_root_.List.pairwise_iff_getElem]
            intro i₁ i₂ h₁ h₂ hlt
            simp [hlt.le]
          exact hfin
        have hfull_ord : (w_tail ++ w).IsOrdered := by
          unfold Word.IsOrdered
          rw [_root_.List.map_append, _root_.List.pairwise_append]
          refine ⟨hwt_ord, hw_ord, fun x hx y hy => ?_⟩
          rcases _root_.List.mem_map.mp hx with ⟨xb, hxb, rfl⟩
          rcases _root_.List.mem_map.mp hxb with ⟨bu, _, hbu⟩
          rcases _root_.List.mem_map.mp hy with ⟨yb, hyb, rfl⟩
          have hy_le : yb.1.val ≤ j.val := by
            rcases hw_slice.2 yb hyb with ⟨_, hyη⟩ | hyj
            · omega
            · rw [hyj]
          have hxb_eq : xb.1 = ⟨j.val + 1 + bu.1.val, by have := bu.1.isLt; omega⟩ := by
            rw [← hbu]
          rw [hxb_eq]
          exact Fin.le_def.mpr (show yb.1.val ≤ j.val + 1 + bu.1.val by omega)
        have hfull_low : M.lowerWtSum (w_tail ++ w) < 1 := by
          have hwt_eq : M.lowerWtSum (w_tail ++ w) = M.lowerWtSum w := by
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with hk
            · have hk_cnt0 : w_tail.countIdx k = 0 := by
                rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
                intro x hx hdec
                simp only [decide_eq_true_eq] at hdec
                rcases _root_.List.mem_map.mp hx with ⟨bu, _, rfl⟩
                have hval := congrArg Fin.val hdec
                dsimp at hval
                omega
              have hcnt : (w_tail ++ w).countIdx k = w_tail.countIdx k + w.countIdx k := by
                simp only [Word.countIdx, _root_.List.filter_append, _root_.List.length_append]
              rw [hcnt, hk_cnt0, zero_add]
            · rfl
          rw [hwt_eq]
          exact hw_low
        have hfull_tail : ∃ i : Fin n, η ≤ i.val ∧ 1 ≤ (w_tail ++ w).countIdx i := by
          obtain ⟨hd, tl, hdt⟩ := _root_.List.exists_cons_of_ne_nil hwt_ne
          have hhd_mem : hd ∈ w_tail := by rw [hdt]; exact _root_.List.mem_cons_self
          rcases _root_.List.mem_map.mp hhd_mem with ⟨bu, _, rfl⟩
          refine ⟨⟨j.val + 1 + bu.1.val, by have := bu.1.isLt; omega⟩, by dsimp; omega, ?_⟩
          rw [Word.countIdx]
          exact _root_.List.length_pos_of_mem
            (_root_.List.mem_filter.mpr ⟨_root_.List.mem_append_left w hhd_mem, decide_eq_true rfl⟩)
        exact hC8_iii (w_tail ++ w) hfull_range hfull_ord hfull_low hfull_tail
  -- C11(d): Apply sliceVerify for all θ to get BoundarySystem B_θ and cStar = ⊤
  have stepC11d : ∀ θ : Cn qdim, ∃ B : BoundarySystem (η + 1) Set.univ 0 p η,
      B.toBoundaryData = M.sliceData j θ ∧
      commutatorMultitypeV B = M.Λ_eta.toTuple ∧
      (M.sliceData j θ).cStar Set.univ p η 0 = ⊤ :=
    fun θ => (sliceVerify M hj θ (stepC11c θ)).2 hPrev
  -- C11(e): Apply (6.4)_η via Level64.apply_extendWeight to M.toSliceParamFamily j
  have hSys : ∀ θ : Cn qdim, (M.sliceData j θ).IsSystemAt Set.univ 0 p η := by
    intro θ
    obtain ⟨B, hBdata, -⟩ := stepC11d θ
    rw [← hBdata]
    exact B.isSystemAt
  let F : ParamFamily (η + 1) qdim p η := M.toSliceParamFamily j hSys
  let Λ_base : Weight (η + 1) := extendWeight (η + 1) M.Λ_eta M.m_mem_adm
  have hΛb_fin : Λ_base.IsFinite := extendWeight_isFinite M.Λ_eta M.m_mem_adm
  have hΛb_std : IsStandardWeight p Λ_base := by
    refine ⟨hΛb_fin, ⟨fun h0 => ?_, fun i hi1 hip => ?_⟩, fun i hi => ?_⟩
    · rw [extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm ⟨0, h0⟩ hη_pos,
        model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨0, hη_pos⟩ M.hn]
      exact M.Λ'_std.hasBaseWeights.1 M.hn
    · have hi_η : i.val < η := by omega
      rw [extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm i hi_η,
        model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨i.val, hi_η⟩ (lt_trans hi_η M.hη_lt_n)]
      exact M.Λ'_std.hasBaseWeights.2 ⟨i.val, lt_trans hi_η M.hη_lt_n⟩ hi1 hip
    · by_cases hi_η : i.val < η
      · rw [extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm i hi_η,
          model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨i.val, hi_η⟩ (lt_trans hi_η M.hη_lt_n)]
        exact M.Λ'_std.three_le hi
      · rw [extendWeight_apply_of_ge M.Λ_eta M.m_mem_adm i (not_lt.mp hi_η)]
        exact WithTop.coe_le_coe.mpr M.three_le_m
  have hF_homog : F ∈ HomogParamFamily (η + 1) qdim p η Λ_base.recip M.m := by
    have hrel := (isHomogRelativeTo_univ_iff M.Λ' M.sys).mp M.sys_homog.2
    refine ⟨?_, fun k hk1 hkη => ?_, fun k hk1 hkη a => ?_⟩
    · have hr1_eq : cplx (F.r ⟨0, F.hn⟩) =
          fun x : Cn (η + 1) × Cn qdim => cplx M.rho1 (sliceEmbed η j x.2 x.1) := by
        funext x
        change cplx ((M.sliceParamData j).r ⟨0, F.hn⟩) x = _
        simp [model10.sliceParamData, hη_pos, model10.rho1, BoundarySystem.r1, model10.rho]
      have hrec0 : Λ_base.recip ⟨0, F.hn⟩ = M.Λ'.recip ⟨0, M.hn⟩ := by
        rw [Weight.recip_apply, Weight.recip_apply,
          extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm _ hη_pos,
          model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨0, hη_pos⟩ M.hn]
      rw [hr1_eq, hrec0]
      exact sliceEmbed_mem_HclassParamFn M hj hrel.1
    · let k' : Fin n := ⟨k.val, lt_trans hkη M.hη_lt_n⟩
      have hrk_eq : cplx (F.r k) =
          fun x : Cn (η + 1) × Cn qdim => cplx (M.rho k') (sliceEmbed η j x.2 x.1) := by
        funext x
        change cplx ((M.sliceParamData j).r k) x = _
        simp [model10.sliceParamData, hkη, k', model10.rho]
      have hreck : Λ_base.recip k = M.Λ'.recip k' := by
        rw [Weight.recip_apply, Weight.recip_apply,
          extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm k hkη,
          model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨k.val, hkη⟩ k'.isLt]
      rw [hrk_eq, hreck]
      exact sliceEmbed_mem_HclassParamFn M hj (hrel.2.1 k' hk1 hkη)
    · let k' : Fin n := ⟨k.val, lt_trans hkη M.hη_lt_n⟩
      have hk0 : k.val ≠ 0 := by omega
      by_cases ha : a.val < η
      · let a' : Fin n := ⟨a.val, lt_trans ha M.hη_lt_n⟩
        have hcf_eq : (fun x : Cn (η + 1) × Cn qdim => F.L k x a) =
            fun x : Cn (η + 1) × Cn qdim =>
              (M.sys.L k').coeff a' (sliceEmbed η j x.2 x.1) := by
          funext x
          change (M.sliceParamData j).L k x a = _
          dsimp only [model10.sliceParamData]
          simp only [hk0, ↓reduceIte, hkη, ↓reduceDIte]
          rw [M.L'_of_lt hkη, sliceVField_apply_lt M.hη_le_n j x.2 (M.sys.L k') x.1 ha]
          rfl
        have hreca : Λ_base.recip a - Λ_base.recip k = M.Λ'.recip a' - M.Λ'.recip k' := by
          rw [Weight.recip_apply, Weight.recip_apply, Weight.recip_apply, Weight.recip_apply,
            extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm a ha,
            extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm k hkη,
            model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨a.val, ha⟩ a'.isLt,
            prefixWeight_apply_of_lt M.Λ' ⟨k.val, hkη⟩ k'.isLt]
        rw [hcf_eq, hreca]
        exact sliceEmbed_mem_HclassParamFn M hj (hrel.2.2 k' hk1 hkη a')
      · have hal : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
        have hcf0 : (fun x : Cn (η + 1) × Cn qdim => F.L k x a) = 0 := by
          funext x
          change (M.sliceParamData j).L k x a = 0
          dsimp only [model10.sliceParamData]
          simp only [hk0, ↓reduceIte, hkη, ↓reduceDIte]
          rw [hal, sliceVField_apply_last, M.L'_of_lt hkη]
          exact M.sys_L_tangent k' hk1 hkη j hj (sliceEmbed η j x.2 x.1)
        rw [hcf0]
        exact ⟨0, zero_mem_HclassParam _ _ _, rfl⟩
  have hF_C : ∀ θ : Cn qdim, commutatorMultitypeV (F.slice θ) = Λ_base.prefixTuple η := by
    intro θ
    obtain ⟨B, hBdata, hBcm, -⟩ := stepC11d θ
    have hslice_data : (F.slice θ).toBoundaryData = B.toBoundaryData := by
      rw [hBdata]
      exact M.sliceParamData_sliceData j θ
    have hcm_eq : commutatorMultitypeV (F.slice θ) = commutatorMultitypeV B := by
      apply WeightTuple.ext
      intro i
      simp only [commutatorMultitypeV_get, commutatorEntry]
      split_ifs with h0 hp hlt
      · rfl
      · rfl
      · exact congrArg (fun D => (D.c ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self η)⟩ : WithTop ℝ)) hslice_data
      · rfl
    rw [hcm_eq, hBcm]
    apply WeightTuple.ext
    intro i
    rw [Weight.prefixTuple_get_of_lt _ i (Nat.lt_succ_of_lt i.isLt)]
    change M.Λ_eta ⟨i.val, i.isLt⟩ = Λ_base ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    exact (extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt).symm
  have hF_cStar : ∀ lam : ℝ, ∀ θ : Cn qdim,
      (lam : WithTop ℝ) ≤ (F.slice θ).toBoundaryData.cStar Set.univ p η 0 := by
    intro lam θ
    obtain ⟨-, -, -, hcS⟩ := stepC11d θ
    have hsd : (F.slice θ).toBoundaryData = M.sliceData j θ := M.sliceParamData_sliceData j θ
    rw [hsd, hcS]
    exact le_top
  have hF_norm : F.IsNormalized := by
    let emb' : Fin 1 ↪ Fin n := ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
    let emb'' : Fin qdim ↪ Fin n := ⟨fun b => ⟨j.val + 1 + b.val, by have := b.isLt; omega⟩,
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hemb'_val : ∀ a : Fin 1, emb' a = j := fun _ => rfl
    have hemb''_val : ∀ b : Fin qdim, (emb'' b).val = j.val + 1 + b.val := fun _ => rfl
    have hdisj : Disjoint (Set.range emb') (Set.range emb'') := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, h⟩
      have h1 := congrArg Fin.val h
      rw [hemb'_val, hemb''_val] at h1
      omega
    have hnl2 := (normalizedLinear M.hη_lt_n M.Λ' M.Λ'_std hM_gamma M.sys M.sys_homog M.sys_norm).2
      1 qdim emb' emb'' (fun a => by rw [hemb'_val]; exact hj)
      (fun b => by rw [hemb''_val]; omega) hdisj
    apply hnl2.1 F.toParamData
    intro k hk u θ
    have hkn : k.val < η := by
      rcases hk with h0 | ⟨_, hkη⟩
      · rw [h0]; exact hη_pos
      · exact hkη
    have hemb_eq : ((∑ i : Fin η,
          u ⟨i.val, Nat.lt_add_right 1 i.isLt⟩ • Cn.e ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩) +
        (∑ a : Fin 1, u ⟨η + a.val, Nat.add_lt_add_left a.isLt η⟩ • Cn.e (emb' a)) +
        (∑ b : Fin qdim, θ b • Cn.e (emb'' b))) = sliceEmbed η j θ u := by
      apply Cn.ext
      intro l
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, add_zero, hemb'_val]
      have hadd : ∀ v₁ v₂ : Cn n, (v₁ + v₂) l = v₁ l + v₂ l := fun _ _ => rfl
      rw [hadd, hadd, cn_sum_apply, cn_sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
      by_cases hl1 : l.val < η
      · have hne1 : l ≠ j := fun h => by subst h; omega
        have hsum1 : (∑ i : Fin η, u ⟨i.val, Nat.lt_add_right 1 i.isLt⟩ *
            (if l = ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩ then 1 else 0)) = u ⟨l.val, Nat.lt_succ_of_lt hl1⟩ := by
          rw [Finset.sum_eq_single ⟨l.val, hl1⟩]
          · simp
          · intro i _ hi
            have hne : l ≠ ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩ := fun h =>
              hi (Fin.ext (by have := congrArg Fin.val h; exact this.symm))
            simp [hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hsum3 : (∑ b : Fin qdim, θ b * (if l = emb'' b then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : l ≠ emb'' b := fun h => by
            have := congrArg Fin.val h; rw [hemb''_val] at this; omega
          simp [hne]
        rw [sliceEmbed_apply_lt_eta η j θ u hl1, hsum1, hsum3]
        simp [hne1]
      · have hsum1 : (∑ i : Fin η, u ⟨i.val, Nat.lt_add_right 1 i.isLt⟩ *
            (if l = ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩ then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : l ≠ ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        rw [hsum1, zero_add]
        by_cases hl2 : l.val < j.val
        · have hnej : l ≠ j := fun h => by subst h; omega
          have hsum3 : (∑ b : Fin qdim, θ b * (if l = emb'' b then 1 else 0)) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            have hne : l ≠ emb'' b := fun h => by
              have := congrArg Fin.val h; rw [hemb''_val] at this; omega
            simp [hne]
          rw [sliceEmbed_apply_between η j θ u (not_lt.mp hl1) hl2, hsum3]
          simp [hnej]
        · by_cases hl3 : l = j
          · rw [hl3]
            have hsum3 : (∑ b : Fin qdim, θ b * (if j = emb'' b then 1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              have hne : j ≠ emb'' b := fun h => by
                have := congrArg Fin.val h; rw [hemb''_val] at this; omega
              simp [hne]
            rw [sliceEmbed_apply_self hj θ u, hsum3, add_zero]
            simp [Fin.last]
          · have hgt : j.val < l.val := by have := Fin.ext_iff.not.mp hl3; omega
            have hsum3 : (∑ b : Fin qdim, θ b * (if l = emb'' b then 1 else 0)) =
                θ ⟨l.val - (j.val + 1), by have := l.isLt; omega⟩ := by
              rw [Finset.sum_eq_single ⟨l.val - (j.val + 1), by have := l.isLt; omega⟩]
              · have heq : l = emb'' ⟨l.val - (j.val + 1), by have := l.isLt; omega⟩ :=
                  Fin.ext (by rw [hemb''_val]; dsimp; omega)
                rw [← heq]
                simp
              · intro b _ hb
                have hne : l ≠ emb'' b := fun h => hb (Fin.ext (by
                  have := congrArg Fin.val h; rw [hemb''_val] at this; dsimp; omega))
                simp [hne]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            rw [sliceEmbed_apply_gt hj θ u hgt, hsum3]
            simp [hl3]
    have hr_param : F.toParamData.r k (u, θ) = M.sys.r ⟨k.val, lt_trans hkn M.hη_lt_n⟩ (sliceEmbed η j θ u) := by
      change (M.sliceParamData j).r k (u, θ) = _
      simp [model10.sliceParamData, hkn]
      rfl
    exact hr_param.trans (congrArg (M.sys.r ⟨k.val, _⟩) hemb_eq.symm)
  have hF_psh : IsPshParam (F.r ⟨0, F.hn⟩) := by
    have heq : F.r ⟨0, F.hn⟩ = fun x : Cn (η + 1) × Cn qdim => M.rho1 (sliceEmbed η j x.2 x.1) := by
      funext x
      change (M.sliceParamData j).r ⟨0, F.hn⟩ x = _
      simp [model10.sliceParamData, hη_pos, model10.rho1, BoundarySystem.r1, model10.rho]
    rw [heq]
    exact Catlin.Cited.w4PshRestriction_param_of_differentiable (differentiable_sliceEmbed_uncurry η j) M.rho1_psh
  have hpref_base : prefixWeight η Λ_base = M.Λ_eta := by
    ext i
    rw [prefixWeight_apply_of_lt Λ_base i (Nat.lt_succ_of_lt i.isLt)]
    exact extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt
  have h64_all : ∀ (lam : ℝ) (hlam : lam ∈ adm M.Λ_eta),
      Thm64Concl p η F (extendWeight (η + 1) M.Λ_eta hlam) := fun lam hlam => by
    have hlam' : lam ∈ adm (prefixWeight η Λ_base) := hpref_base.symm ▸ hlam
    have hconcl := Level64.apply_extendWeight h64 hΛb_std M.m_pos (Nat.lt_succ_self η)
      hF_homog hlam' hF_C (hF_cStar lam) hF_norm hF_psh
    have hext_eq : ∀ {W₁ W₂ : Weight η} (h₁ : lam ∈ adm W₁) (h₂ : lam ∈ adm W₂),
        W₁ = W₂ → extendWeight (η + 1) W₁ h₁ = extendWeight (η + 1) W₂ h₂ := by
      rintro _ _ h₁ h₂ rfl; rfl
    rwa [hext_eq hlam' hlam hpref_base] at hconcl
  -- C11(f): Homogeneity-independence (homIndep) over S = adm M.Λ_eta gives K(j)
  intro k hk z
  have hkη : k.val < η := by
    rcases hk with h0 | ⟨_, hkη⟩
    · rw [h0]; exact hη_pos
    · exact hkη
  obtain ⟨F_pol, hF_pol_H, hF_pol_eq⟩ :=
    sliceEmbed_mem_Hclass_join3 M hj (hM_rho_hom k hk)
  have hμ_pos : ∀ i : Fin η, 0 < M.Λ_eta.toRealTuple i := fun i =>
    inv_pos.mpr ((Weight.isFinite_iff_recip_pos M.Λ_eta).mp M.Λ_eta_isFinite i)
  have hF_pol_H' : F_pol ∈ Hclass (fun s : Fin (η + 1 + qdim) =>
      if hs : s.val < η then (M.Λ_eta.toRealTuple ⟨s.val, hs⟩)⁻¹ else M.m⁻¹) (M.Λ'.recip k) := by
    have hw_eq : (fun s : Fin (η + 1 + qdim) =>
        if hs : s.val < η then (M.Λ_eta.toRealTuple ⟨s.val, hs⟩)⁻¹ else M.m⁻¹) =
        (fun s : Fin (η + 1 + qdim) =>
          if hs : s.val < η then M.Λ_eta.recip ⟨s.val, hs⟩ else M.m⁻¹) := by
      funext s
      split_ifs with hs
      · exact inv_inv _
      · rfl
    rwa [hw_eq]
  have hhi := homIndep hμ_pos M.m_pos (M.Λ'.recip k) F_pol hF_pol_H'
    (fun _ hx => pos_of_mem_adm hx) (not_bddAbove_adm M.Λ_eta_isFinite)
    (fun y lam hlam => by
      have hconc := h64_all lam hlam y
      let k' : Fin (η + 1) := ⟨k.val, Nat.lt_succ_of_lt hkη⟩
      have hrec_eq : M.Λ'.recip k = (extendWeight (η + 1) M.Λ_eta hlam).recip k' := by
        rw [Weight.recip_apply, Weight.recip_apply,
          extendWeight_apply_of_lt M.Λ_eta hlam k' hkη,
          model10.Λ_eta, prefixWeight_apply_of_lt M.Λ' ⟨k.val, hkη⟩ k.isLt]
      have hA : cplx ((F.slice y).r k') ∈
          Aclass (extendWeight (η + 1) M.Λ_eta hlam).recip (M.Λ'.recip k) := by
        rw [hrec_eq]
        rcases hk with h0 | ⟨hk1, hkη'⟩
        · have hk'0 : k' = ⟨0, (F.slice y).hn⟩ := Fin.ext h0
          rw [hk'0]
          exact hconc.2.1
        · exact hconc.2.2 k' hk1 hkη'
      have hfn_eq : (fun ux : Cn (η + 1) =>
          Poly.toFn F_pol (Cn.mk fun s : Fin (η + 1 + qdim) =>
            if hs : s.val < η + 1 then ux ⟨s.val, hs⟩
            else y ⟨s.val - (η + 1), by have := s.isLt; omega⟩)) =
          cplx ((F.slice y).r k') := by
        funext ux
        let u0 : Cn η := Cn.mk fun a : Fin η => ux ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
        let x0 : Cn 1 := Cn.mk fun _ => ux (Fin.last η)
        have h1 : (Cn.mk fun s : Fin (η + 1 + qdim) =>
            if hs : s.val < η + 1 then ux ⟨s.val, hs⟩
            else y ⟨s.val - (η + 1), by have := s.isLt; omega⟩) =
            (Cn.mk fun s : Fin (η + 1 + qdim) =>
              if hs1 : s.val < η then u0 ⟨s.val, hs1⟩
              else if hs2 : s.val < η + 1 then x0 ⟨s.val - η, by omega⟩
              else y ⟨s.val - (η + 1), by have := s.isLt; omega⟩) := by
          apply Cn.ext; intro s
          by_cases hs1 : s.val < η
          · have hs : s.val < η + 1 := by omega
            simp [hs, hs1, u0]
          · by_cases hs2 : s.val < η + 1
            · have hseq : s.val = η := by omega
              simp [x0, hseq, Fin.last]
            · simp [hs1, hs2]
        have h2 : (Cn.mk fun a : Fin (η + 1) =>
            if ha : a.val < η then u0 ⟨a.val, ha⟩ else x0 0) = ux := by
          apply Cn.ext; intro a
          by_cases ha : a.val < η
          · simp [ha, u0]
          · have haeq : a = Fin.last η := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
            simp [x0, haeq]
        rw [h1, hF_pol_eq u0 x0 y, h2]
        have hsd : (F.slice y).toBoundaryData = M.sliceData j y := M.sliceParamData_sliceData j y
        change _ = ((F.slice y).toBoundaryData.r k' ux : ℂ)
        rw [hsd, M.sliceData_r_lt j y hkη ux]
      have hwt_eq : (fun s : Fin (η + 1) =>
          if hs : s.val < η then (M.Λ_eta.toRealTuple ⟨s.val, hs⟩)⁻¹ else lam⁻¹) =
          (extendWeight (η + 1) M.Λ_eta hlam).recip := by
        funext s
        split_ifs with hs
        · rw [extendWeight_recip_of_lt M.Λ_eta hlam s hs]
          exact inv_inv _
        · rw [Weight.recip_apply, extendWeight_apply_of_ge M.Λ_eta hlam s (not_lt.mp hs),
            wtRecip_coe]
      rw [hfn_eq, hwt_eq]
      exact hA)
  let u_z : Cn η := Cn.mk fun i => z ⟨i.val, lt_trans i.isLt M.hη_lt_n⟩
  let x_z : Cn 1 := Cn.mk fun _ => z j
  let y_z : Cn qdim := Cn.mk fun b => z ⟨j.val + 1 + b.val, by have := b.isLt; omega⟩
  have hhi_z := hhi u_z x_z y_z
  dsimp only at hhi_z
  rw [hF_pol_eq u_z x_z y_z, hF_pol_eq u_z 0 0] at hhi_z
  have hL_pt : sliceEmbed η j y_z (Cn.mk fun a : Fin (η + 1) =>
      if ha : a.val < η then u_z ⟨a.val, ha⟩ else x_z 0) =
      Cn.mk fun i : Fin n => if η ≤ i.val ∧ i.val < j.val then 0 else z i := by
    apply Cn.ext
    intro i
    by_cases hi1 : i.val < η
    · rw [sliceEmbed_apply_lt_eta η j y_z _ hi1]
      simp [u_z, hi1]
    · by_cases hi2 : i.val < j.val
      · have hcond : η ≤ i.val ∧ i.val < j.val := ⟨not_lt.mp hi1, hi2⟩
        rw [sliceEmbed_apply_between η j y_z _ (not_lt.mp hi1) hi2]
        simp [hcond]
      · by_cases hi3 : i = j
        · rw [hi3, sliceEmbed_apply_self hj y_z _]
          simp [x_z, Fin.last]
        · have hgt : j.val < i.val := by have := Fin.ext_iff.not.mp hi3; omega
          rw [sliceEmbed_apply_gt hj y_z _ hgt]
          simp [y_z, hi2, show j.val + 1 + (i.val - (j.val + 1)) = i.val by omega]
  have hR_pt : sliceEmbed η j 0 (Cn.mk fun a : Fin (η + 1) =>
      if ha : a.val < η then u_z ⟨a.val, ha⟩ else (0 : Cn 1) 0) = headProj η z := by
    apply Cn.ext
    intro i
    by_cases hi1 : i.val < η
    · rw [sliceEmbed_apply_lt_eta η j 0 _ hi1, headProj_apply_of_lt η z i hi1]
      simp [u_z, hi1]
    · rw [headProj_apply_of_ge η z i (not_lt.mp hi1)]
      by_cases hi2 : i.val < j.val
      · exact sliceEmbed_apply_between η j 0 _ (not_lt.mp hi1) hi2
      · by_cases hi3 : i = j
        · rw [hi3, sliceEmbed_apply_self hj 0 _]
          simp
        · have hgt : j.val < i.val := by have := Fin.ext_iff.not.mp hi3; omega
          rw [sliceEmbed_apply_gt hj 0 _ hgt]
          rfl
  rw [hL_pt, hR_pt] at hhi_z
  exact Complex.ofReal_inj.mp hhi_z

/-- [c84:aux:W4-63-level] Theorem 6.3 at level `η` (Catlin 1984, §10): for `η ≥ p + 1`, assuming `(6.3)_{η-1}` when `η ≥ p + 2` together with `(2.2a)_η`, `(6.1)_η`, and `(6.4)_η`, the level statement `(6.3)_η` holds. -/
theorem thm63level {p η : ℕ} (hη : p + 1 ≤ η)
    (hPrev : p + 2 ≤ η → Level63 p (η - 1))
    (h22a : Level22a p η) (h61 : Level61 p η) (h64 : Level64 p η) :
    Level63 p η := by
  intro n U z₀ Λ D hHyp
  -- Step C0: B₀ from thm63partI, handle codimension ≤ 1 via thm63codimOne, assume n ≥ η + 2
  have stepC0 : ∃ B : BoundarySystem n U z₀ p η,
      B.toBoundaryData = D ∧
      commutatorMultitypeV B = Λ.prefixTuple η ∧
      ∀ i : Fin n, η ≤ i.val → B.toBoundaryData.SatisfiesTOn p η B.hn U (D.L i) :=
    thm63partI hHyp hPrev
  rcases stepC0 with ⟨B₀, hB₀_data, hB₀_C, hB₀_T⟩
  by_cases hcodim : n ≤ η + 1
  · exact thm63codimOne hHyp hPrev hcodim
  have hηn2 : η + 2 ≤ n := by omega
  have hηn : η < n := by omega
  have hη_pos : 0 < η := by omega
  -- Step C1: ℳ^η(z₀) = Λ_η via (2.2a)_η
  let r₁ : Cn n → ℝ := D.r ⟨0, hHyp.hn⟩
  have hr₁_eq : B₀.r1 = r₁ := by
    change B₀.toBoundaryData.r ⟨0, B₀.hn⟩ = D.r ⟨0, hHyp.hn⟩
    rw [hB₀_data]
  have stepC1 : multitypePrefix η r₁ z₀ = Λ.prefixTuple η := by
    have hpsc : LeviPscNear U B₀.r1 z₀ := by
      rw [hr₁_eq]
      exact hHyp.r1_psc
    have heq := h22a U z₀ B₀ hpsc
    rw [hr₁_eq, hB₀_C] at heq
    exact heq.symm
  -- Step C2–C12: Contradiction assuming m_{η+1}(z₀) < λ_{η+1}
  have stepC12 : Λ ⟨η, hηn⟩ ≤ multitype r₁ z₀ ⟨η, hηn⟩ := by
    by_contra hlt_not
    have hlt : multitype r₁ z₀ ⟨η, hηn⟩ < Λ ⟨η, hηn⟩ := lt_of_not_ge hlt_not
    -- Step C2: contradiction hypothesis and properties of m and Λ'
    have stepC2 :
        ∃ (hm_fin : multitype r₁ z₀ ⟨η, hηn⟩ < ⊤)
          (hm_adm : (multitype r₁ z₀).toRealTuple ⟨η, hηn⟩ ∈ adm (prefixWeight η (multitype r₁ z₀))),
          let m : ℝ := (multitype r₁ z₀).toRealTuple ⟨η, hηn⟩
          let Λ' : Weight n := extendWeight n (prefixWeight η (multitype r₁ z₀)) hm_adm
          (m : WithTop ℝ) = multitype r₁ z₀ ⟨η, hηn⟩ ∧
          m < Λ.toRealTuple ⟨η, hηn⟩ ∧
          3 ≤ m ∧
          Λ'.IsFinite ∧
          Λ'.InGammaNV (η + 1) ∧
          IsStandardWeight p Λ' ∧
          (∀ i : Fin n, i.val < η → Λ' i = Λ i) := by
      have hΛ_lt_top : Λ ⟨η, hηn⟩ < ⊤ :=
        lt_top_iff_ne_top.mpr (hHyp.isStandard.isFinite ⟨η, hηn⟩)
      have hm_fin : multitype r₁ z₀ ⟨η, hηn⟩ < ⊤ := hlt.trans hΛ_lt_top
      have hm_adm : (multitype r₁ z₀).toRealTuple ⟨η, hηn⟩ ∈
          adm (prefixWeight η (multitype r₁ z₀)) :=
        toRealTuple_mem_adm_prefixWeight (multitype r₁ z₀) hηn (ne_of_lt hm_fin)
      let m : ℝ := (multitype r₁ z₀).toRealTuple ⟨η, hηn⟩
      let Λ' : Weight n := extendWeight n (prefixWeight η (multitype r₁ z₀)) hm_adm
      have hm_coe : (m : WithTop ℝ) = multitype r₁ z₀ ⟨η, hηn⟩ :=
        (multitype r₁ z₀).coe_toRealTuple_of_ne_top (ne_of_lt hm_fin)
      have hm_lt : m < Λ.toRealTuple ⟨η, hηn⟩ := by
        rw [← WithTop.coe_lt_coe, hm_coe,
          Λ.coe_toRealTuple_of_ne_top (hHyp.isStandard.isFinite ⟨η, hηn⟩)]
        exact hlt
      have hm3_top : (3 : WithTop ℝ) ≤ (m : WithTop ℝ) := by
        rw [hm_coe]
        by_cases hη_eq : η = p + 1
        · have hlow := (multitypeLowEntries hHyp.r1_def hHyp.hz₀ hHyp.r1_zero).2.2.2.2
          have hrk : leviRank r₁ z₀ = p := hr₁_eq ▸ B₀.rank_eq
          have h3 := hlow (by change leviRank r₁ z₀ + 2 ≤ n; rw [hrk]; omega)
          exact h3.trans_eq (congrArg (multitype r₁ z₀) (Fin.ext (by
            simp only
            change leviRank r₁ z₀ + 1 = η
            rw [hrk, hη_eq])))
        · have hp2 : p + 2 ≤ η := by omega
          have h3Λ : ((3 : ℝ) : WithTop ℝ) ≤ Λ ⟨η - 1, by omega⟩ :=
            hHyp.isStandard.three_le (j := ⟨η - 1, by omega⟩) (by simp; omega)
          have hpref : multitype r₁ z₀ ⟨η - 1, by omega⟩ = Λ ⟨η - 1, by omega⟩ := by
            have hget := congrArg (fun T => WeightTuple.get T ⟨η - 1, by omega⟩) stepC1
            rw [multitypePrefix, Weight.prefixTuple_get_of_lt _ ⟨η - 1, by omega⟩ (by omega),
              Weight.prefixTuple_get_of_lt _ ⟨η - 1, by omega⟩ (by omega)] at hget
            exact hget
          have hmono : multitype r₁ z₀ ⟨η - 1, by omega⟩ ≤ multitype r₁ z₀ ⟨η, hηn⟩ :=
            (multitype r₁ z₀).mono (Fin.mk_le_mk.mpr (by omega))
          exact le_trans (by simpa using h3Λ) (hpref ▸ hmono)
      have hm3 : 3 ≤ m := WithTop.coe_le_coe.mp hm3_top
      have hΛ'_pref : ∀ i : Fin n, i.val < η → Λ' i = Λ i := by
        intro i hi
        rw [extendWeight_apply_of_lt _ hm_adm i hi,
          prefixWeight_apply_of_lt _ ⟨i.val, hi⟩ (lt_trans hi hηn)]
        have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, hi⟩) stepC1
        rw [multitypePrefix, Weight.prefixTuple_get_of_lt _ ⟨i.val, hi⟩ (lt_trans hi hηn),
          Weight.prefixTuple_get_of_lt _ ⟨i.val, hi⟩ (lt_trans hi hηn)] at hget
        exact hget
      have hΛ'_std : IsStandardWeight p Λ' := by
        refine ⟨extendWeight_isFinite _ hm_adm, ⟨fun hn => ?_, fun j hj1 hjp => ?_⟩, fun j hj => ?_⟩
        · rw [hΛ'_pref ⟨0, hn⟩ hη_pos]
          exact hHyp.isStandard.hasBaseWeights.1 hn
        · rw [hΛ'_pref j (by omega)]
          exact hHyp.isStandard.hasBaseWeights.2 j hj1 hjp
        · by_cases hjη : j.val < η
          · rw [hΛ'_pref j hjη]
            exact hHyp.isStandard.three_le hj
          · rw [extendWeight_apply_of_ge _ hm_adm j (not_lt.mp hjη)]
            exact WithTop.coe_le_coe.mpr hm3
      exact ⟨hm_fin, hm_adm, hm_coe, hm_lt, hm3,
        extendWeight_isFinite _ hm_adm, extendWeight_inGammaNV _ hm_adm, hΛ'_std, hΛ'_pref⟩
    rcases stepC2 with ⟨hm_fin, hm_adm, hm_coe, hm_lt, hm3, hΛ'fin, hΛ'gamma, hΛ'std, hΛ'_pref⟩
    let Λ' : Weight n := extendWeight n (prefixWeight η (multitype r₁ z₀)) hm_adm
    -- Step C3: Weighted coordinates χ : V → V' with inverse ψ : V' → V, and pulled-back system B'
    have stepC3 : ∃ (V V' : Set (Cn n)) (χ ψ : Cn n → Cn n),
        IsBiholomorphismOn V V' χ ψ ∧ z₀ ∈ V ∧ χ z₀ = 0 ∧
        (fun w => cplx r₁ (ψ w)) ∈ Aclass Λ'.recip 1 ∧
        ∃ (V₀ V'₀ : Set (Cn n)) (B' : BoundarySystem n V'₀ 0 p η),
          IsOpen V₀ ∧ z₀ ∈ V₀ ∧ V₀ ⊆ U ∧ V₀ ⊆ V ∧
          IsOpen V'₀ ∧ (0 : Cn n) ∈ V'₀ ∧ V'₀ ⊆ V' ∧
          IsBiholomorphOn ψ V'₀ V₀ ∧
          ψ 0 = z₀ ∧
          B'.toBoundaryData = D.pullback ψ ∧
          B' ∈ AclassSystem V'₀ p η Λ' ∧
          commutatorMultitypeV B' = Λ'.prefixTuple η ∧
          LeviPscNear V'₀ B'.r1 0 ∧
          (∀ i : Fin n, 1 ≤ i.val → ContDiffOn ℝ ∞ (B'.L i) V'₀) ∧
          (∀ i : Fin n, η ≤ i.val → B'.toBoundaryData.SatisfiesTOn p η B'.hn V'₀ (B'.L i)) ∧
          LinearIndependent ℂ (fun i : {j : Fin n // 1 ≤ j.val} => B'.L i.1 0) ∧
          (∀ w : Word n, w.IsRangeWord (p + 1) (n - 1) → w.IsOrdered →
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
              (w.countIdx k : ℝ) * Λ.recip k) < 1 →
            evalListD (cplx B'.r1) (Word.realize B'.L w) 0 = 0) := by
      have hmv_lt : multitype r₁ z₀ ⟨η - 1, by omega⟩ < ⊤ := by
        have hget := congrArg (fun T => WeightTuple.get T ⟨η - 1, by omega⟩) stepC1
        rw [multitypePrefix, Weight.prefixTuple_get_of_lt _ ⟨η - 1, by omega⟩ (by omega),
          Weight.prefixTuple_get_of_lt _ ⟨η - 1, by omega⟩ (by omega)] at hget
        rw [hget]
        exact lt_top_iff_ne_top.mpr (hHyp.isStandard.isFinite _)
      obtain ⟨-, V, V', χ, ψ, hbi, hz₀V, hχ0, hr₁_A⟩ :=
        dominating hη_pos hηn hHyp.r1_def hHyp.hz₀ hHyp.r1_zero hmv_lt hm_adm (le_of_eq hm_coe)
      let V₀ : Set (Cn n) := V ∩ U
      let V'₀ : Set (Cn n) := V' ∩ ψ ⁻¹' U
      have hV₀ : IsOpen V₀ := hbi.isOpen_source.inter hHyp.r1_def.isOpen
      have hz₀V₀ : z₀ ∈ V₀ := ⟨hz₀V, hHyp.hz₀⟩
      have hV₀U : V₀ ⊆ U := Set.inter_subset_right
      have hV₀V : V₀ ⊆ V := Set.inter_subset_left
      have hV'₀ : IsOpen V'₀ :=
        hbi.holo_inv.continuousOn.isOpen_inter_preimage hbi.isOpen_target hHyp.r1_def.isOpen
      have hψ0 : ψ 0 = z₀ := hbi.inv_zero_eq hz₀V hχ0
      have h0V'₀ : (0 : Cn n) ∈ V'₀ :=
        ⟨hbi.zero_mem_target hz₀V hχ0, by change ψ 0 ∈ U; rw [hψ0]; exact hHyp.hz₀⟩
      have hV'₀V' : V'₀ ⊆ V' := Set.inter_subset_left
      have hBi_ψ : IsBiholomorphOn ψ V'₀ V₀ :=
        ⟨hV'₀, hV₀, hbi.holo_inv.mono hV'₀V',
         fun w hw => ⟨hbi.mapsTo_inv hw.1, hw.2⟩,
         χ, hbi.holo_to.mono hV₀V,
         fun z hz => ⟨hbi.mapsTo_to hz.1, by change ψ (χ z) ∈ U; rw [hbi.left_inv z hz.1]; exact hz.2⟩,
         fun w hw => hbi.right_inv w hw.1,
         fun z hz => hbi.left_inv z hz.1⟩
      have hHyp_V₀ : Thm63Hyp V₀ z₀ p η Λ D := thm63Hyp_mono hHyp hV₀ hz₀V₀ hV₀U
      obtain ⟨B₀_V₀, hB₀_V₀_data, hB₀_V₀_C, hB₀_V₀_T⟩ := thm63partI hHyp_V₀ hPrev
      obtain ⟨hEval_pb, -, B', hB'_data_raw, hB'_cm, -⟩ :=
        BoundarySystem.pullback B₀_V₀ hBi_ψ h0V'₀ hψ0
      have hB'_data : B'.toBoundaryData = D.pullback ψ := by
        rw [hB'_data_raw, hB₀_V₀_data]
      have hB'_C : commutatorMultitypeV B' = Λ'.prefixTuple η := by
        apply WeightTuple.ext
        intro i
        have hi_lt : i.val < η := i.isLt
        have hi_n : i.val < n := lt_trans hi_lt hηn
        have hcm := congrArg (fun T : WeightTuple n => T.get ⟨i.val, hi_n⟩) hB'_cm
        have hB₀_i := congrArg (fun T => WeightTuple.get T i) hB₀_V₀_C
        change (commutatorMultitypeV B').get i = (Λ'.prefixTuple η).get i
        rw [commutatorMultitypeV_get, ← commutatorMultitype_get B' ⟨i.val, hi_n⟩, hcm,
          commutatorMultitype_get B₀_V₀ ⟨i.val, hi_n⟩, ← commutatorMultitypeV_get B₀_V₀ i,
          hB₀_i, Weight.prefixTuple_get_of_lt Λ i hi_n,
          Weight.prefixTuple_get_of_lt Λ' i hi_n, hΛ'_pref ⟨i.val, hi_n⟩ hi_lt]
      have hW' : HypW p Λ' :=
        HypW.of_hasBaseWeights (by omega) hΛ'std.hasBaseWeights (fun j hj => hΛ'std.three_le hj)
      have hr1_B' : cplx B'.r1 ∈ Aclass Λ'.recip 1 := by
        have hr1_eq' : cplx B'.r1 = fun w => cplx r₁ (ψ w) := by
          unfold BoundarySystem.r1
          rw [congrArg BoundaryData.r hB'_data]
          rfl
        rw [hr1_eq']
        exact hr₁_A
      have hrk_B' := (prop36 Λ' B' hW' hr1_B' hB'_C).1
      have hB'_A : B' ∈ AclassSystem V'₀ p η Λ' := by
        refine ⟨hΛ'std.hasBaseWeights, ?_, hrk_B'⟩
        change cplx B'.r1 ∈ Aclass Λ'.recip (Λ'.recip ⟨0, B'.hn⟩)
        rw [hW'.recip_zero B'.hn]
        exact hr1_B'
      have hB'_psc : LeviPscNear V'₀ B'.r1 0 := by
        rcases hHyp_V₀.r1_psc with ⟨U₁, hU₁open, hz₀U₁, hU₁V₀, hPscU₁⟩
        let W₁ : Set (Cn n) := V'₀ ∩ ψ ⁻¹' U₁
        have hW₁open : IsOpen W₁ :=
          hBi_ψ.differentiableOn.continuousOn.isOpen_inter_preimage hV'₀ hU₁open
        have h0W₁ : (0 : Cn n) ∈ W₁ := ⟨h0V'₀, by change ψ 0 ∈ U₁; rw [hψ0]; exact hz₀U₁⟩
        refine ⟨W₁, hW₁open, h0W₁, Set.inter_subset_left, fun w hw hrw ξ hξ => ?_⟩
        have hr1_B'_eq : cplx B'.r1 = cplx r₁ ∘ ψ := by
          unfold BoundarySystem.r1
          rw [congrArg BoundaryData.r hB'_data]
          rfl
        have hψ_at : DifferentiableAt ℂ ψ w :=
          hBi_ψ.differentiableOn.differentiableAt (hV'₀.mem_nhds hw.1)
        have hr₁_c2 : ContDiffAt ℝ 2 (cplx r₁) (ψ w) :=
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn hHyp_V₀.r1_def.smooth).of_le
            (by simp)).contDiffAt (hV₀.mem_nhds (hU₁V₀ hw.2))
        have hr₁_diff : DifferentiableAt ℝ (cplx r₁) (ψ w) :=
          hr₁_c2.differentiableAt (by decide)
        have htan : dAt (cplx r₁) (ψ w) (fderiv ℂ ψ w ξ) = 0 := by
          rw [← dAt_comp_holomorphic hr₁_diff hψ_at ξ, ← hr1_B'_eq]
          exact hξ
        have hlev : LeviForm B'.r1 w ξ ξ =
            LeviForm r₁ (ψ w) (fderiv ℂ ψ w ξ) (fderiv ℂ ψ w ξ) := by
          unfold LeviForm
          rw [hr1_B'_eq]
          exact leviAt_comp_holomorphic hV'₀ hBi_ψ.differentiableOn hw.1 hr₁_c2 ξ ξ
        have hrψw : r₁ (ψ w) = 0 := by
          have hrw' : B'.r1 w = 0 := hrw
          unfold BoundarySystem.r1 at hrw'
          have := congrArg Complex.re (congrFun hr1_B'_eq w)
          simpa [cplx, BoundarySystem.r1, hrw'] using this.symm
        simp only [LeviForm] at hlev ⊢
        rw [hlev]
        exact hPscU₁ (ψ w) hw.2 hrψw (fderiv ℂ ψ w ξ) htan
      have hB'_L_sm : ∀ i : Fin n, 1 ≤ i.val → ContDiffOn ℝ ∞ (B'.L i) V'₀ := by
        intro i hi
        have hLi_eq : B'.L i = VField.pullback ψ (D.L i) := by
          rw [congrArg BoundaryData.L hB'_data]
          rfl
        rw [hLi_eq]
        exact VField.pullback_contDiffOn hBi_ψ ((hHyp.Lj_smooth i hi).mono hV₀U)
      have hB'_T : ∀ i : Fin n, η ≤ i.val →
          B'.toBoundaryData.SatisfiesTOn p η B'.hn V'₀ (B'.L i) := by
        intro i hi
        have hBi_eq : B'.toBoundaryData = B₀_V₀.toBoundaryData.pullback ψ := by
          rw [hB'_data, hB₀_V₀_data]
        have hDL : B₀_V₀.L i = D.L i := congrArg (fun bd => bd.L i) hB₀_V₀_data
        have hLi_eq : B'.L i = VField.pullback ψ (B₀_V₀.L i) := by
          rw [congrArg BoundaryData.L hBi_eq]
          rfl
        rw [hLi_eq, hBi_eq]
        exact satisfiesTOn_pullback_chain hBi_ψ B₀_V₀.hn
          B₀_V₀.r1_def.smooth
          (fun k hk1 hkη => B₀_V₀.rk_smooth k hk1 hkη)
          (hDL.symm ▸ hB₀_V₀_T i hi)
      have hB'_lin : LinearIndependent ℂ (fun i : {j : Fin n // 1 ≤ j.val} => B'.L i.1 0) := by
        let e : Cn n ≃ₗ[ℂ] Cn n :=
          LinearEquiv.ofBijective (fderiv ℂ ψ 0) (hBi_ψ.bijective_fderiv h0V'₀)
        have hL0 : ∀ i : {j : Fin n // 1 ≤ j.val}, B'.L i.1 0 = e.symm (D.L i.1 z₀) := by
          intro i
          have hLi_eq : B'.L i.1 = VField.pullback ψ (D.L i.1) := by
            rw [congrArg BoundaryData.L hB'_data]
            rfl
          rw [hLi_eq]
          change clmInv (fderiv ℂ ψ 0) (D.L i.1 (ψ 0)) = e.symm (D.L i.1 z₀)
          rw [hψ0]
          apply e.injective
          change fderiv ℂ ψ 0 (clmInv (fderiv ℂ ψ 0) (D.L i.1 z₀)) = e (e.symm (D.L i.1 z₀))
          rw [apply_clmInv (hBi_ψ.bijective_fderiv h0V'₀), e.apply_symm_apply]
        simp_rw [hL0]
        exact (hHyp.fields_linIndep).map' e.symm.toLinearMap e.symm.ker
      have hB'_subwt : ∀ w : Word n, w.IsRangeWord (p + 1) (n - 1) → w.IsOrdered →
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
            (w.countIdx k : ℝ) * Λ.recip k) < 1 →
          evalListD (cplx B'.r1) (Word.realize B'.L w) 0 = 0 := by
        intro w hw_range hw_ord hw_wt
        let Ls : _root_.List (CVField n) := Word.realize B₀_V₀.L w
        have hLs : IsPureFieldList V₀ Ls := by
          refine ⟨by simpa [Ls, Word.realize] using hw_range.1, fun Z hZ => ?_⟩
          rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, b⟩, hmem, rfl⟩
          have hidx_p1 : p + 1 ≤ idx.val := (hw_range.2 (idx, b) hmem).1
          have hidx1 : 1 ≤ idx.val := by omega
          have hL_sm : ContDiffOn ℝ ∞ (B₀_V₀.L idx) V₀ := by
            rw [congrArg BoundaryData.L hB₀_V₀_data]
            exact (hHyp.Lj_smooth idx hidx1).mono hV₀U
          cases b
          · exact ⟨⟨hL_sm, contDiffOn_const⟩, CVField.isPure_ofHol _⟩
          · exact ⟨⟨contDiffOn_const, hL_sm⟩, CVField.isPure_ofBar _⟩
        have hev := hEval_pb Ls hLs 0 h0V'₀
        have hmap : Ls.map (CVField.pullback ψ) = Word.realize B'.L w := by
          unfold Ls Word.realize
          rw [_root_.List.map_map]
          refine _root_.List.map_congr_left fun ⟨idx, b⟩ _ => ?_
          have hLi : B'.L idx = VField.pullback ψ (B₀_V₀.L idx) := by
            rw [congrArg BoundaryData.L hB'_data, congrArg BoundaryData.L hB₀_V₀_data]
            rfl
          cases b <;> simp [hLi]
        have hr1_comp : B₀_V₀.r1 ∘ ψ = B'.r1 := by
          unfold BoundarySystem.r1
          rw [congrArg BoundaryData.r hB'_data, congrArg BoundaryData.r hB₀_V₀_data]
          rfl
        have hr1_B₀_eq : B₀_V₀.r1 = r₁ := by
          unfold BoundarySystem.r1
          rw [congrArg BoundaryData.r hB₀_V₀_data]
        have hL_B₀_eq : B₀_V₀.L = D.L := congrArg BoundaryData.L hB₀_V₀_data
        rw [hmap, hr1_comp] at hev
        rw [hev, hψ0, hr1_B₀_eq]
        change evalListD (cplx r₁) (Word.realize B₀_V₀.L w) z₀ = 0
        rw [hL_B₀_eq]
        exact hHyp.subweight_lists_zero w hw_range hw_ord hw_wt
      exact ⟨V, V', χ, ψ, hbi, hz₀V, hχ0, hr₁_A, V₀, V'₀, B',
        hV₀, hz₀V₀, hV₀U, hV₀V, hV'₀, h0V'₀, hV'₀V', hBi_ψ, hψ0,
        hB'_data, hB'_A, hB'_C, hB'_psc, hB'_L_sm, hB'_T, hB'_lin, hB'_subwt⟩
    rcases stepC3 with ⟨V, V', χ, ψ, hbi, hz₀V, hχ0, hr₁_A, V₀, V'₀, B', hV₀, hz₀V₀, hV₀U, hV₀V,
      hV'₀, h0V'₀, hV'₀V', hBi_ψ, hψ0, hB'_data, hB'_A, hB'_C, hB'_psc, hB'_L_sm, hB'_T, hB'_lin,
      hB'_subwt⟩
    -- Step C4: Truncation Btilde of B' and truncated tail fields Ltilde
    have stepC4 : ∃ (Btilde : BoundarySystem n Set.univ 0 p η) (Ltilde : Fin n → VField n),
        Btilde.toBoundaryData = truncation Λ' B'.toBoundaryData ∧
        Btilde ∈ HomogeneousSystem p η Λ' ∧
        commutatorMultitypeV Btilde = Λ'.prefixTuple η ∧
        IsPshOn Set.univ Btilde.r1 ∧
        cplx Btilde.r1 = piFn Λ'.recip 1 (fun w => cplx r₁ (ψ w)) ∧
        (∀ i : Fin n, η ≤ i.val → Ltilde i = piVF10 Λ'.recip (Λ'.recip ⟨η, hηn⟩) (B'.L i)) ∧
        (∀ i : Fin n, η ≤ i.val → Ltilde i ∈ HclassVF10 Λ'.recip (Λ'.recip i)) ∧
        (∀ i : Fin n, η ≤ i.val → Btilde.toBoundaryData.SatisfiesTOn p η Btilde.hn Set.univ (Ltilde i)) ∧
        (∀ i : Fin n, η ≤ i.val → Ltilde i 0 = B'.L i 0) := by
      obtain ⟨Btilde, hBt_data, hBt_hom, hBt_C, -, -, hBt_psc_imp⟩ :=
        prop44 B' Λ' hΛ'fin (fun _ => hΛ'gamma) (hΛ'std.hasBaseWeights.1 B'.hn)
          hΛ'std.hasBaseWeights.2 (fun i hi => hΛ'std.three_le hi) hB'_A hB'_C
      have hBt_psh : IsPshOn Set.univ Btilde.r1 := (hBt_psc_imp hB'_psc).1
      have hBt_r1_pi : cplx Btilde.r1 = piFn Λ'.recip 1 (fun w => cplx r₁ (ψ w)) := by
        have hcalc := (Catlin.C84.pi.calculus hΛ'fin).1.2.2.1 1 hr₁_A.1
        have hr1_re : cplx (fun z => ((fun w => cplx r₁ (ψ w)) z).re) =
            fun w => cplx r₁ (ψ w) := by
          funext w
          simp [cplx]
        rw [hr1_re] at hcalc
        have hr1_Bt : Btilde.r1 = fun z => (piFn Λ'.recip 1 (fun w => cplx r₁ (ψ w)) z).re := by
          funext z
          change Btilde.toBoundaryData.r ⟨0, Btilde.hn⟩ z = _
          rw [hBt_data]
          change (Poly.toFn (pi Λ'.recip (Λ'.recip ⟨0, B'.hn⟩) (cplx (B'.r ⟨0, B'.hn⟩))) z).re = _
          have hr1_eq' : cplx (B'.r ⟨0, B'.hn⟩) = fun w => cplx r₁ (ψ w) := by
            rw [congrArg BoundaryData.r hB'_data]
            rfl
          have hrec0 : Λ'.recip ⟨0, B'.hn⟩ = 1 := by
            rw [Weight.recip_apply, hΛ'std.hasBaseWeights.1 B'.hn, wtRecip_one]
          rw [hr1_eq', hrec0]
          rfl
        rw [hr1_Bt]
        exact hcalc.2.1.symm
      let Ltilde : Fin n → VField n := fun i => piVF10 Λ'.recip (Λ'.recip ⟨η, hηn⟩) (B'.L i)
      have hLt_props : ∀ i : Fin n, η ≤ i.val →
          Ltilde i ∈ HclassVF10 Λ'.recip (Λ'.recip i) ∧
          Btilde.toBoundaryData.SatisfiesTOn p η Btilde.hn Set.univ (Ltilde i) ∧
          Ltilde i 0 = B'.L i 0 := by
        intro i hi
        have hLsm := hB'_L_sm i (by omega)
        have hLT := hB'_T i hi
        have htr := truncTail hηn Λ' hΛ'std hΛ'gamma B' hB'_A hB'_C hV'₀ h0V'₀ hLsm hLT
        have hrec_i : Λ'.recip ⟨η, hηn⟩ = Λ'.recip i := by
          rw [Weight.recip_apply, Weight.recip_apply,
            hΛ'gamma ⟨η, hηn⟩ i le_rfl (by omega)]
        refine ⟨?_, ?_, htr.2.2⟩
        · rw [← hrec_i]
          exact htr.1.1
        · rw [hBt_data]
          exact htr.2.1
      exact ⟨Btilde, Ltilde, hBt_data, hBt_hom, hBt_C, hBt_psh, hBt_r1_pi,
        fun _ _ => rfl,
        fun i hi => (hLt_props i hi).1,
        fun i hi => (hLt_props i hi).2.1,
        fun i hi => (hLt_props i hi).2.2⟩
    rcases stepC4 with ⟨Btilde, Ltilde, hBt_data, hBt_hom, hBt_C, hBt_psh, hBt_r1_pi,
      hLt_eq, hLt_hom, hLt_T, hLt_0⟩
    -- Step C5: (10.3) ⇒ (10.4)
    have stepC5 : ∀ w : Word n,
        w.IsRangeWord (p + 1) (n - 1) →
        w.IsOrdered →
        (∑ k : Fin n, if p + 1 ≤ k.val ∧ k.val < η then (w.countIdx k : ℝ) * Λ'.recip k else 0) < 1 →
        (∃ i : Fin n, η ≤ i.val ∧ 1 ≤ w.countIdx i) →
        evalListD (cplx Btilde.r1)
          (Word.realize (fun k => if k.val < η then Btilde.L k else Ltilde k) w) 0 = 0 := by
      intro w hw_range hw_ord _ ⟨i₀, hi₀, hc_i₀⟩
      let q : ℕ := n - η
      let V_tail : Fin q → Set (Cn n) := fun _ => V'₀
      let Y_tail : Fin q → VField n := fun a => B'.L ⟨η + a.val, by omega⟩
      have hY : ∀ a : Fin q, IsOpen (V_tail a) ∧ (0 : Cn n) ∈ V_tail a ∧
          ContDiffOn ℝ ∞ (Y_tail a) (V_tail a) ∧
          B'.toBoundaryData.SatisfiesTOn p η B'.hn (V_tail a) (Y_tail a) := by
        intro a
        have ha : a.val < n - η := a.isLt
        exact ⟨hV'₀, h0V'₀, hB'_L_sm ⟨η + a.val, by omega⟩ (by dsimp; omega),
          hB'_T ⟨η + a.val, by omega⟩ (by simp)⟩
      let ℓ : ℕ := w.length
      have hℓ : 2 ≤ ℓ := hw_range.1
      let src : Fin ℓ → {k : Fin n // 1 ≤ k.val ∧ k.val < η} ⊕ Fin q := fun t =>
        let idx := (w[t.val]'t.isLt).1
        if h : idx.val < η then
          Sum.inl ⟨idx, ⟨by
            have hmem : w[t.val]'t.isLt ∈ w := _root_.List.getElem_mem t.isLt
            have := (hw_range.2 _ hmem).1
            omega, h⟩⟩
        else
          Sum.inr ⟨idx.val - η, by omega⟩
      let useBar : Fin ℓ → Bool := fun t => (w[t.val]'t.isLt).2
      have htl := truncLists hηn Λ' hΛ'std hΛ'gamma B' hB'_A hB'_C V_tail Y_tail hY ℓ hℓ src useBar
      dsimp only at htl
      have hr1_Bt : cplx ((truncation Λ' B'.toBoundaryData).r ⟨0, B'.hn⟩) = cplx Btilde.r1 := by
        rw [← hBt_data]
        rfl
      have hsum_tl : ∀ σ_tl : Fin ℓ → ℝ,
          (∀ (t : Fin ℓ) (k : {k : Fin n // 1 ≤ k.val ∧ k.val < η}),
            src t = Sum.inl k → σ_tl t = Λ'.recip k.1) →
          (∀ (t : Fin ℓ) (a : Fin q), src t = Sum.inr a → σ_tl t = Λ'.recip ⟨η, hηn⟩) →
          (∑ t : Fin ℓ, σ_tl t) = ∑ k : Fin n, (w.countIdx k : ℝ) * Λ'.recip k := by
        intro σ_tl h_inl h_inr
        rw [← sum_fin_length_eq_sum_countIdx' w Λ'.recip]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hget : (w.get t).1 = (w[t.val]'t.isLt).1 :=
          congrArg Prod.fst _root_.List.get_eq_getElem
        by_cases h : (w[t.val]'t.isLt).1.val < η
        · have hsrc : src t = Sum.inl ⟨(w[t.val]'t.isLt).1, ⟨by
              have hmem : w[t.val]'t.isLt ∈ w := _root_.List.getElem_mem t.isLt
              have := (hw_range.2 _ hmem).1
              omega, h⟩⟩ := by
            simp only [src, h, ↓reduceDIte]
          rw [h_inl t _ hsrc, hget]
        · have hsrc : src t = Sum.inr ⟨(w[t.val]'t.isLt).1.val - η, by omega⟩ := by
            simp only [src, h, ↓reduceDIte]
          rw [h_inr t _ hsrc, hget, Weight.recip_apply, Weight.recip_apply,
            hΛ'gamma ⟨η, hηn⟩ _ le_rfl (not_lt.mp h)]
      have hlist_tilde : ∀ F_tl : Fin ℓ → CVField n,
          (∀ (t : Fin ℓ) (k : {k : Fin n // 1 ≤ k.val ∧ k.val < η}), src t = Sum.inl k →
            F_tl t = if useBar t then CVField.ofBar ((truncation Λ' B'.toBoundaryData).L k.1)
                     else CVField.ofHol ((truncation Λ' B'.toBoundaryData).L k.1)) →
          (∀ (t : Fin ℓ) (a : Fin q), src t = Sum.inr a →
            F_tl t = if useBar t then CVField.ofBar (piVF10 Λ'.recip (Λ'.recip ⟨η, hηn⟩) (Y_tail a))
                     else CVField.ofHol (piVF10 Λ'.recip (Λ'.recip ⟨η, hηn⟩) (Y_tail a))) →
          _root_.List.ofFn F_tl =
            Word.realize (fun k => if k.val < η then Btilde.L k else Ltilde k) w := by
        intro F_tl h_inl h_inr
        refine _root_.List.ext_get (by simp [ℓ, Word.realize]) fun m hm1 _ => ?_
        have hm_len : m < ℓ := by simp [ℓ] at hm1; exact hm1
        let t : Fin ℓ := ⟨m, hm_len⟩
        simp only [_root_.List.get_eq_getElem, _root_.List.getElem_ofFn, Word.realize, _root_.List.getElem_map]
        have huse : useBar t = (w[m]'hm_len).2 := rfl
        by_cases hlt_m : (w[m]'hm_len).1.val < η
        · have hsrc_inl : src t = Sum.inl ⟨(w[m]'hm_len).1, ⟨by
              have := (hw_range.2 _ (_root_.List.getElem_mem hm_len)).1; omega, hlt_m⟩⟩ := by
            simp only [src, t, hlt_m, ↓reduceDIte]
          rw [h_inl t _ hsrc_inl, huse]
          have hBtL : (truncation Λ' B'.toBoundaryData).L (w[m]'hm_len).1 = Btilde.L (w[m]'hm_len).1 := by
            rw [← congrArg BoundaryData.L hBt_data]
          simp [hlt_m, hBtL]
        · have hsrc_inr : src t = Sum.inr ⟨(w[m]'hm_len).1.val - η, by omega⟩ := by
            simp only [src, t, hlt_m, ↓reduceDIte]
          rw [h_inr t _ hsrc_inr, huse]
          have hge : η ≤ (w[m]'hm_len).1.val := not_lt.mp hlt_m
          have hLt_m : piVF10 Λ'.recip (Λ'.recip ⟨η, hηn⟩) (Y_tail ⟨(w[m]'hm_len).1.val - η, by omega⟩) =
              Ltilde (w[m]'hm_len).1 := by
            dsimp only [Y_tail]
            rw [hLt_eq _ hge]
            congr 2
            exact Fin.ext (by dsimp; omega)
          rw [hLt_m]
          simp [hlt_m]
      have hlist_X : ∀ F_X : Fin ℓ → CVField n,
          (∀ (t : Fin ℓ) (k : {k : Fin n // 1 ≤ k.val ∧ k.val < η}), src t = Sum.inl k →
            F_X t = if useBar t then CVField.ofBar (B'.L k.1) else CVField.ofHol (B'.L k.1)) →
          (∀ (t : Fin ℓ) (a : Fin q), src t = Sum.inr a →
            F_X t = if useBar t then CVField.ofBar (Y_tail a) else CVField.ofHol (Y_tail a)) →
          _root_.List.ofFn F_X = Word.realize B'.L w := by
        intro F_X h_inl h_inr
        refine _root_.List.ext_get (by simp [ℓ, Word.realize]) fun m hm1 _ => ?_
        have hm_len : m < ℓ := by simp [ℓ] at hm1; exact hm1
        let t : Fin ℓ := ⟨m, hm_len⟩
        simp only [_root_.List.get_eq_getElem, _root_.List.getElem_ofFn, Word.realize, _root_.List.getElem_map]
        have huse : useBar t = (w[m]'hm_len).2 := rfl
        by_cases hlt_m : (w[m]'hm_len).1.val < η
        · have hsrc_inl : src t = Sum.inl ⟨(w[m]'hm_len).1, ⟨by
              have := (hw_range.2 _ (_root_.List.getElem_mem hm_len)).1; omega, hlt_m⟩⟩ := by
            simp only [src, t, hlt_m, ↓reduceDIte]
          rw [h_inl t _ hsrc_inl, huse]
        · have hsrc_inr : src t = Sum.inr ⟨(w[m]'hm_len).1.val - η, by omega⟩ := by
            simp only [src, t, hlt_m, ↓reduceDIte]
          rw [h_inr t _ hsrc_inr, huse]
          have hge : η ≤ (w[m]'hm_len).1.val := not_lt.mp hlt_m
          have hY_eq : Y_tail ⟨(w[m]'hm_len).1.val - η, by omega⟩ = B'.L (w[m]'hm_len).1 := by
            dsimp only [Y_tail]
            congr 1
            exact Fin.ext (by dsimp; omega)
          simp [hY_eq]
      by_cases hs : (∑ k : Fin n, (w.countIdx k : ℝ) * Λ'.recip k) = 1
      · have heval_eq : evalListD (cplx Btilde.r1)
            (Word.realize (fun k => if k.val < η then Btilde.L k else Ltilde k) w) 0 =
            evalListD (cplx B'.r1) (Word.realize B'.L w) 0 := by
          have h2 := htl.2 (by rw [hsum_tl _ (fun t k htk => by rw [htk]) (fun t a hta => by rw [hta])]; exact hs)
          rw [hr1_Bt] at h2
          rw [hlist_tilde _ (fun t k htk => by rw [htk]) (fun t a hta => by rw [hta]),
              hlist_X _ (fun t k htk => by rw [htk]) (fun t a hta => by rw [hta])] at h2
          exact h2
        rw [heval_eq]
        have hlt_Λ : (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
            (w.countIdx k : ℝ) * Λ.recip k) < 1 := by
          rw [← hs]
          have hi₀_mem : i₀ ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hη hi₀⟩
          have hstrict_term : (w.countIdx i₀ : ℝ) * Λ.recip i₀ <
              (w.countIdx i₀ : ℝ) * Λ'.recip i₀ := by
            have hle_Λ : Λ ⟨η, hηn⟩ ≤ Λ i₀ := Λ.mono (Fin.mk_le_mk.mpr hi₀)
            have hlt_Λ' : Λ' i₀ < Λ i₀ := by
              rw [extendWeight_apply_of_ge _ hm_adm i₀ hi₀, hm_coe]
              exact lt_of_lt_of_le hlt hle_Λ
            have hrec_lt : Λ.recip i₀ < Λ'.recip i₀ :=
              (wtRecip_lt_wtRecip_iff (Λ'.one_le i₀) (Λ.one_le i₀)).mpr hlt_Λ'
            have hc_pos : (0 : ℝ) < (w.countIdx i₀ : ℝ) := by exact_mod_cast hc_i₀
            exact mul_lt_mul_of_pos_left hrec_lt hc_pos
          have hlt_filt : (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
              (w.countIdx k : ℝ) * Λ.recip k) <
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
                (w.countIdx k : ℝ) * Λ'.recip k := by
            refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i₀, hi₀_mem, hstrict_term⟩
            by_cases hkη : k.val < η
            · rw [Weight.recip_apply, Weight.recip_apply, hΛ'_pref k hkη]
            · have hkge : η ≤ k.val := not_lt.mp hkη
              have hle_Λ : Λ ⟨η, hηn⟩ ≤ Λ k := Λ.mono (Fin.mk_le_mk.mpr hkge)
              have hlt_Λ' : Λ' k < Λ k := by
                rw [extendWeight_apply_of_ge _ hm_adm k hkge, hm_coe]
                exact lt_of_lt_of_le hlt hle_Λ
              exact mul_le_mul_of_nonneg_left
                (le_of_lt ((wtRecip_lt_wtRecip_iff (Λ'.one_le k) (Λ.one_le k)).mpr hlt_Λ'))
                (Nat.cast_nonneg _)
          have hfilt_le : (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
              (w.countIdx k : ℝ) * Λ'.recip k) ≤
              ∑ k : Fin n, (w.countIdx k : ℝ) * Λ'.recip k :=
            Finset.sum_le_univ_sum_of_nonneg fun k =>
              mul_nonneg (Nat.cast_nonneg _) (Λ'.recip_nonneg k)
          exact lt_of_lt_of_le hlt_filt hfilt_le
        exact hB'_subwt w hw_range hw_ord hlt_Λ
      · have h1 := htl.1 (by rw [hsum_tl _ (fun t k htk => by rw [htk]) (fun t a hta => by rw [hta])]; exact hs)
        rw [hr1_Bt] at h1
        rw [hlist_tilde _ (fun t k htk => by rw [htk]) (fun t a hta => by rw [hta])] at h1
        exact h1
    -- Step C6: Normalization ψ_norm and topLinear Φ_lin
    have stepC6 : ∃ (ψ_norm : Cn n → Cn n) (Φ_lin : Cn n ≃L[ℂ] Cn n) (μ : Fin n)
        (Btilde2 : BoundarySystem n Set.univ 0 p η)
        (B'' : BoundarySystem n Set.univ 0 p η) (L'' : Fin n → VField n),
        ψ_norm ∈ Kmaps Λ'.recip ∧
        (⇑Φ_lin : Cn n → Cn n) ∈ Kmaps Λ'.recip ∧
        Λ' μ = Λ' ⟨η, hηn⟩ ∧
        (∀ i : Fin n, Λ' i = Λ' ⟨η, hηn⟩ → μ ≤ i) ∧
        Btilde2.toBoundaryData = Btilde.toBoundaryData.pullback ψ_norm ∧
        B''.toBoundaryData = Btilde2.toBoundaryData.pullback ⇑Φ_lin ∧
        B''.toBoundaryData = (Btilde.toBoundaryData.pullback ψ_norm).pullback ⇑Φ_lin ∧
        B'' ∈ HomogeneousSystem p η Λ' ∧
        Normalized p η B''.toBoundaryData ∧
        IsPshOn Set.univ B''.r1 ∧
        commutatorMultitypeV B'' = Λ'.prefixTuple η ∧
        (∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (B''.L k)) ∧
        (∀ i : Fin n, η ≤ i.val → L'' i = VField.pullback ⇑Φ_lin (VField.pullback ψ_norm (Ltilde i))) ∧
        (∀ i : Fin n, η ≤ i.val → L'' i ∈ HclassVF10 Λ'.recip (Λ'.recip i)) ∧
        (∀ i : Fin n, η ≤ i.val → B''.toBoundaryData.SatisfiesTOn p η B''.hn Set.univ (L'' i)) ∧
        LinearIndependent ℂ (fun a : Fin (n - η) => L'' ⟨η + a.val, by omega⟩ 0) := by
      obtain ⟨ψ_norm, hψ_norm_K, Btilde2, hBt2_normSys, hBt2_data⟩ :=
        prop53 hΛ'std hBt_hom hBt_psh
      rcases hBt2_normSys with ⟨-, hBt2_hom, hBt2_psh, hBt2_norm⟩
      obtain ⟨hBi_ψ_norm, hψ_norm_0⟩ := isBiholomorphOn_of_mem_kmaps' hΛ'fin hψ_norm_K
      obtain ⟨Btilde2', hBt2'_data, -, hBt2'_cm, -, -⟩ :=
        (lem52 hΛ'fin hΛ'std.hasBaseWeights).1 Btilde hBt_hom ψ_norm hψ_norm_K
      have hBt2_C : commutatorMultitypeV Btilde2 = Λ'.prefixTuple η := by
        have hce : Btilde2.c = Btilde2'.c := by rw [congrArg BoundaryData.c hBt2_data, ← congrArg BoundaryData.c hBt2'_data]
        have heq1 : commutatorMultitypeV Btilde2 = commutatorMultitypeV Btilde2' := by
          apply WeightTuple.ext
          intro i
          simp only [commutatorMultitypeV_get, commutatorEntry]
          split_ifs with h0 hp hlt
          · rfl
          · rfl
          · exact congrArg (fun c : Fin n → ℝ => (c ⟨i.val, _⟩ : WithTop ℝ)) hce
          · rfl
        have heq2 : commutatorMultitypeV Btilde2' = commutatorMultitypeV Btilde := by
          apply WeightTuple.ext
          intro i
          have hget := congrArg (fun T : WeightTuple n => T.get ⟨i.val, lt_trans i.isLt hηn⟩) hBt2'_cm
          simpa [commutatorMultitype] using hget
        rw [heq1, heq2, hBt_C]
      obtain ⟨Φ_lin, μ, hμ_eq, hμ_min, -, -, hΦ_lin_K,
        ⟨B'', hB''_pb, hB''_hom, hB''_norm, hB''_C_eq, -, hB''_psh_imp⟩, hB''_tan_raw, -, -⟩ :=
        topLinear hηn Λ' hΛ'std hΛ'gamma Btilde2 hBt2_hom hBt2_norm
      have hB''_data : B''.toBoundaryData = (Btilde.toBoundaryData.pullback ψ_norm).pullback ⇑Φ_lin := by
        rw [hB''_pb, hBt2_data]
      have hB''_psh : IsPshOn Set.univ B''.r1 := hB''_psh_imp hBt2_psh
      have hB''_C : commutatorMultitypeV B'' = Λ'.prefixTuple η := hB''_C_eq.trans hBt2_C
      have hB''_tan : ∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (B''.L k) := by
        intro k hk1 hkη
        have hLk : B''.L k = VField.pullback ⇑Φ_lin (Btilde2.L k) := by
          rw [congrArg BoundaryData.L hB''_pb]
          rfl
        rw [hLk]
        exact hB''_tan_raw k hk1 hkη
      obtain ⟨hBi_Φ_lin, hΦ_lin_0⟩ := isBiholomorphOn_of_mem_kmaps' hΛ'fin hΦ_lin_K
      let L'' : Fin n → VField n := fun i => VField.pullback ⇑Φ_lin (VField.pullback ψ_norm (Ltilde i))
      have hL''_hom : ∀ i : Fin n, η ≤ i.val → L'' i ∈ HclassVF10 Λ'.recip (Λ'.recip i) := by
        intro i hi
        exact vfield_pullback_mem_HclassVF10 Λ' hΛ'fin hΦ_lin_K
          (vfield_pullback_mem_HclassVF10 Λ' hΛ'fin hψ_norm_K (hLt_hom i hi))
      have hL''_T : ∀ i : Fin n, η ≤ i.val →
          B''.toBoundaryData.SatisfiesTOn p η B''.hn Set.univ (L'' i) := by
        intro i hi
        have hT1 : Btilde2.toBoundaryData.SatisfiesTOn p η Btilde2.hn Set.univ
            (VField.pullback ψ_norm (Ltilde i)) := by
          rw [hBt2_data]
          exact satisfiesTOn_pullback_chain hBi_ψ_norm Btilde.hn
            Btilde.r1_def.smooth
            (fun k hk1 hkη => Btilde.rk_smooth k hk1 hkη) (hLt_T i hi)
        rw [hB''_pb]
        exact satisfiesTOn_pullback_chain hBi_Φ_lin Btilde2.hn Btilde2.r1_def.smooth
          (fun k hk1 hkη => Btilde2.rk_smooth k hk1 hkη) hT1
      have hL''_lin : LinearIndependent ℂ (fun a : Fin (n - η) => L'' ⟨η + a.val, by omega⟩ 0) := by
        let emb_tail : Fin (n - η) → {j : Fin n // 1 ≤ j.val} :=
          fun a => ⟨⟨η + a.val, by omega⟩, by simp; omega⟩
        have hemb_inj : Function.Injective emb_tail := by
          intro a₁ a₂ h
          exact Fin.ext (by have := congrArg (fun x => x.1.val) h; dsimp [emb_tail] at this; omega)
        have hLt_tail_lin : LinearIndependent ℂ (fun a : Fin (n - η) => Ltilde ⟨η + a.val, by omega⟩ 0) := by
          have hsub := hB'_lin.comp emb_tail hemb_inj
          convert hsub using 1
          funext a
          exact hLt_0 ⟨η + a.val, by omega⟩ (by simp)
        let e₁ : Cn n ≃ₗ[ℂ] Cn n :=
          LinearEquiv.ofBijective (fderiv ℂ ψ_norm 0) (hBi_ψ_norm.bijective_fderiv (Set.mem_univ 0))
        let e₂ : Cn n ≃ₗ[ℂ] Cn n :=
          LinearEquiv.ofBijective (fderiv ℂ (⇑Φ_lin) 0) (hBi_Φ_lin.bijective_fderiv (Set.mem_univ 0))
        have hcomp_lin : ∀ a : Fin (n - η),
            L'' ⟨η + a.val, by omega⟩ 0 = e₂.symm (e₁.symm (Ltilde ⟨η + a.val, by omega⟩ 0)) := by
          intro a
          have h1 : VField.pullback ψ_norm (Ltilde ⟨η + a.val, by omega⟩) 0 =
              e₁.symm (Ltilde ⟨η + a.val, by omega⟩ 0) := by
            change clmInv (fderiv ℂ ψ_norm 0) (Ltilde ⟨η + a.val, by omega⟩ (ψ_norm 0)) = _
            rw [hψ_norm_0]
            apply e₁.injective
            change fderiv ℂ ψ_norm 0 (clmInv (fderiv ℂ ψ_norm 0) _) = e₁ (e₁.symm _)
            rw [apply_clmInv (hBi_ψ_norm.bijective_fderiv (Set.mem_univ 0)), e₁.apply_symm_apply]
          have h2 : VField.pullback (⇑Φ_lin) (VField.pullback ψ_norm (Ltilde ⟨η + a.val, by omega⟩)) 0 =
              e₂.symm (VField.pullback ψ_norm (Ltilde ⟨η + a.val, by omega⟩) 0) := by
            change clmInv (fderiv ℂ (⇑Φ_lin) 0) (VField.pullback ψ_norm _ (Φ_lin 0)) = _
            rw [hΦ_lin_0]
            apply e₂.injective
            change fderiv ℂ (⇑Φ_lin) 0 (clmInv (fderiv ℂ (⇑Φ_lin) 0) _) = e₂ (e₂.symm _)
            rw [apply_clmInv (hBi_Φ_lin.bijective_fderiv (Set.mem_univ 0)), e₂.apply_symm_apply]
          exact h2.trans (congrArg e₂.symm h1)
        simp_rw [hcomp_lin]
        exact ((hLt_tail_lin.map' e₁.symm.toLinearMap e₁.symm.ker).map'
          e₂.symm.toLinearMap e₂.symm.ker)
      exact ⟨ψ_norm, Φ_lin, μ, Btilde2, B'', L'', hψ_norm_K, hΦ_lin_K, hμ_eq, hμ_min,
        hBt2_data, hB''_pb, hB''_data, hB''_hom, hB''_norm, hB''_psh, hB''_C, hB''_tan,
        fun _ _ => rfl, hL''_hom, hL''_T, hL''_lin⟩
    rcases stepC6 with ⟨ψ_norm, Φ_lin, μ, Btilde2, B'', L'', hψ_norm_K, hΦ_lin_K, hμ_eq, hμ_min,
      hBt2_data, hB''_pb, hB''_data, hB''_hom, hB''_norm, hB''_psh, hB''_C, hB''_tan, hL''_eq, hL''_hom, hL''_T, hL''_lin⟩
    -- Step C7: Head components of L''_i(0) vanish for l < η
    have stepC7 : ∀ i l : Fin n, η ≤ i.val → l.val < η → L'' i 0 l = 0 := by
      intro i l hi hl
      have hl_le_i : Λ' l ≤ Λ' i := Λ'.mono (Fin.mk_le_mk.mpr (le_trans (le_of_lt hl) hi))
      rcases lt_or_eq_of_le hl_le_i with hlt_li | heq_li
      · have hrec_lt : Λ'.recip i < Λ'.recip l :=
          (wtRecip_lt_wtRecip_iff (Λ'.one_le l) (Λ'.one_le i)).mpr hlt_li
        have hpos : 0 < Λ'.recip l - Λ'.recip i := sub_pos.mpr hrec_lt
        exact (Hcalculus Λ' hΛ'fin).2.2.2.1 _ hpos |>.2 _ (hL''_hom i hi l)
      · have hp1l : p + 1 ≤ l.val := by
          by_contra hnot
          have hlp : l.val ≤ p := by omega
          have hle2 : Λ' l ≤ 2 := by
            by_cases hl0 : l.val = 0
            · have h0 : l = ⟨0, B''.hn⟩ := Fin.ext hl0
              rw [h0, hΛ'std.hasBaseWeights.1 B''.hn]
              norm_num
            · rw [hΛ'std.hasBaseWeights.2 l (by omega) hlp]
          have hge3 : (3 : WithTop ℝ) ≤ Λ' i := hΛ'std.three_le (le_trans hη hi)
          have h23 : (2 : WithTop ℝ) < (3 : WithTop ℝ) := WithTop.coe_lt_coe.mpr (by norm_num)
          exact not_lt_of_ge (le_trans hge3 (heq_li ▸ hle2)) h23
        have hact : IsActiveSystemIdx p η l := Or.inr ⟨hp1l, hl⟩
        have hdz := (normalizedFacts Λ' hΛ'std hΛ'gamma B'' hB''_hom).2.2 hB''_norm |>.2.1 l hact
        have hzero := (hL''_T i hi).2.2 l hp1l hl 0 (Set.mem_univ 0)
        unfold VField.apply at hzero
        simp only [hdz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          at hzero
        exact hzero
    -- Step C8: Linear map φ and §10-model M
    have stepC8 : ∃ (M : model10 n p η) (Ψ_tot : Cn n → Cn n),
        M.Λ' = Λ' ∧
        Ψ_tot ∈ Kmaps Λ'.recip ∧
        cplx M.rho1 = cplx Btilde.r1 ∘ Ψ_tot ∧
        (∀ w : Word n,
          w.IsRangeWord (p + 1) (n - 1) →
          w.IsOrdered →
          M.lowerWtSum w < 1 →
          (∃ i : Fin n, η ≤ i.val ∧ 1 ≤ w.countIdx i) →
          evalListD (cplx M.rho1) (Word.realize M.L' w) 0 = 0) ∧
        (∀ w : Word n,
          w.IsRangeWord (p + 1) (η - 1) →
          w.IsOrdered →
          M.lowerWtSum w < 1 →
          evalListD (cplx M.rho1) (Word.realize M.L' w) 0 = 0) := by
      let φ_lm : Cn n →ₗ[ℂ] Cn n :=
        { toFun := fun w => Cn.mk fun l =>
            if l.val < η then w l
            else ∑ a : Fin (n - η), w ⟨η + a.val, by omega⟩ * L'' ⟨η + a.val, by omega⟩ 0 l
          map_add' := fun w₁ w₂ => by
            apply Cn.ext
            intro l
            by_cases hl : l.val < η
            · simp [hl]
            · simp [hl, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            apply Cn.ext
            intro l
            by_cases hl : l.val < η
            · simp [hl]
            · simp [hl, smul_eq_mul, mul_assoc, Finset.mul_sum] }
      have hφ_inj : Function.Injective φ_lm := by
        rw [injective_iff_map_eq_zero]
        intro w hw
        have hw_head : ∀ l : Fin n, l.val < η → w l = 0 := by
          intro l hl
          have h := congrArg (fun v : Cn n => v l) hw
          simpa [φ_lm, hl] using h
        have hsum_zero : (∑ a : Fin (n - η), w ⟨η + a.val, by omega⟩ •
            L'' ⟨η + a.val, by omega⟩ 0) = 0 := by
          apply Cn.ext
          intro l
          rw [cn_sum_apply]
          by_cases hl : l.val < η
          · refine Finset.sum_eq_zero fun a _ => ?_
            simp [PiLp.smul_apply, smul_eq_mul, stepC7 ⟨η + a.val, by omega⟩ l (by simp) hl]
          · have h := congrArg (fun v : Cn n => v l) hw
            simpa [φ_lm, hl, PiLp.smul_apply, smul_eq_mul] using h
        have hw_tail := Fintype.linearIndependent_iff.mp hL''_lin _ hsum_zero
        apply Cn.ext
        intro l
        by_cases hl : l.val < η
        · exact hw_head l hl
        · have hlge : η ≤ l.val := not_lt.mp hl
          have heq : l = ⟨η + (l.val - η), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]
          exact hw_tail ⟨l.val - η, by omega⟩
      have hφ_bij : Function.Bijective φ_lm :=
        ⟨hφ_inj, LinearMap.injective_iff_surjective.mp hφ_inj⟩
      let φ_eq : Cn n ≃ₗ[ℂ] Cn n := LinearEquiv.ofBijective φ_lm hφ_bij
      have hμ_le_η : μ ≤ ⟨η, hηn⟩ := hμ_min ⟨η, hηn⟩ rfl
      have hφ_lt : ∀ j : Fin n, j.val < η → ∀ w : Cn n, φ_lm w j = w j := fun j hj w => by
        simp [φ_lm, hj]
      have hφ_ge : ∀ l : Fin n, η ≤ l.val →
          ∃ c : Fin n → ℂ, (∀ i : Fin n, i < μ → c i = 0) ∧
            ∀ w : Cn n, φ_lm w l = ∑ i : Fin n, c i * w i := by
        intro l hl
        refine ⟨fun i => if η ≤ i.val then L'' i 0 l else 0, fun i hi => ?_, fun w => ?_⟩
        · have hi_lt : i.val < η := Fin.lt_def.mp (lt_of_lt_of_le hi hμ_le_η)
          simp [not_le.mpr hi_lt]
        · have hnot : ¬ l.val < η := not_lt.mpr hl
          change (if l.val < η then w l
            else ∑ a : Fin (n - η), w ⟨η + a.val, by omega⟩ * L'' ⟨η + a.val, by omega⟩ 0 l) = _
          simp only [hnot, ↓reduceIte]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => η ≤ i.val)]
          have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ η ≤ i.val),
              (if η ≤ i.val then L'' i 0 l else 0) * w i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hni : ¬ η ≤ i.val := (Finset.mem_filter.mp hi).2
            simp [hni]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun (a : Fin (n - η)) _ => ⟨η + a.val, by omega⟩)
            ?_ ?_ ?_ ?_
          · intro a _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
          · intro a₁ _ a₂ _ h
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro i hi
            have hi_ge : η ≤ i.val := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.val - η, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro a _
            simp [mul_comm]
      have hnl := (normalizedLinear hηn Λ' hΛ'std hΛ'gamma B'' hB''_hom hB''_norm).1
        hμ_eq hμ_min φ_lm hφ_bij hφ_lt hφ_ge
      obtain ⟨hφ_K, BSigma, hBS_pb, hBS_hom, hBS_norm, hBS_C_eq, -, hBS_psh_imp⟩ := hnl
      have hBS_psh : IsPshOn Set.univ BSigma.r1 := hBS_psh_imp hB''_psh
      have hBS_C : commutatorMultitypeV BSigma = Λ'.prefixTuple η := hBS_C_eq.trans hB''_C
      have hBi_φ : IsBiholomorphOn (⇑φ_lm) Set.univ Set.univ :=
        ⟨isOpen_univ, isOpen_univ,
         φ_lm.toContinuousLinearMap.differentiable.differentiableOn,
         Set.mapsTo_univ _ _,
         ⇑φ_eq.symm,
         φ_eq.symm.toLinearMap.toContinuousLinearMap.differentiable.differentiableOn,
         Set.mapsTo_univ _ _,
         fun w _ => φ_eq.symm_apply_apply w,
         fun z _ => φ_eq.apply_symm_apply z⟩
      have hφ_headProj : ∀ v : Cn n, (∀ l : Fin n, η ≤ l.val → v l = 0) →
          φ_lm (headProj η v) = v := by
        intro v hv
        apply Cn.ext
        intro l
        by_cases hl : l.val < η
        · simp [φ_lm, hl]
        · have hlge : η ≤ l.val := not_lt.mp hl
          change (if l.val < η then headProj η v l else
            ∑ a : Fin (n - η), headProj η v ⟨η + a.val, by omega⟩ * L'' ⟨η + a.val, by omega⟩ 0 l) = v l
          simp only [hl, ↓reduceIte, hv l hlge]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [headProj_apply_of_ge η v ⟨η + a.val, by omega⟩ (by simp), zero_mul]
      have hBS_tan : ∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (BSigma.L k) := by
        intro k hk1 hkη l hl z
        have hLk : BSigma.L k = VField.pullback (⇑φ_lm) (B''.L k) := by
          rw [congrArg BoundaryData.L hBS_pb]
          rfl
        rw [hLk]
        have hBi_eq : fderiv ℂ (⇑φ_lm) z = φ_lm.toContinuousLinearMap :=
          φ_lm.toContinuousLinearMap.fderiv
        have hclm : clmInv (fderiv ℂ (⇑φ_lm) z) (B''.L k (φ_lm z)) =
            φ_eq.symm (B''.L k (φ_lm z)) := by
          apply φ_eq.injective
          change (φ_lm.toContinuousLinearMap) (clmInv (fderiv ℂ (⇑φ_lm) z) (B''.L k (φ_lm z))) =
            φ_eq (φ_eq.symm (B''.L k (φ_lm z)))
          rw [← hBi_eq, apply_clmInv (hBi_φ.bijective_fderiv (Set.mem_univ z)),
            φ_eq.apply_symm_apply]
        change (clmInv (fderiv ℂ (⇑φ_lm) z) (B''.L k (φ_lm z))) l = 0
        rw [hclm]
        have htan_pt := hB''_tan k hk1 hkη
        have hsym : φ_eq.symm (B''.L k (φ_lm z)) = headProj η (B''.L k (φ_lm z)) := by
          apply φ_eq.injective
          rw [φ_eq.apply_symm_apply]
          exact (hφ_headProj _ fun l' hl' => htan_pt l' hl' (φ_lm z)).symm
        rw [hsym, headProj_apply_of_ge η _ l hl]
      have hcanon := canonicalFields hηn Λ' hΛ'std hΛ'gamma BSigma hBS_hom hBS_norm
      have hcanon_unit : ∀ z : Cn n, IsUnit (canonicalMatrix BSigma.toBoundaryData p η (by omega) z) :=
        fun z => (hcanon.1.2.1 z).2
      let L'_tail : Fin n → VField n := fun i => VField.pullback (⇑φ_lm) (L'' i)
      have hL'_hom : ∀ i : Fin n, η ≤ i.val → L'_tail i ∈ HclassVF10 Λ'.recip (Λ'.recip i) :=
        fun i hi => vfield_pullback_mem_HclassVF10 Λ' hΛ'fin hφ_K (hL''_hom i hi)
      have hL'_T : ∀ i : Fin n, η ≤ i.val →
          BSigma.toBoundaryData.SatisfiesTOn p η BSigma.hn Set.univ (L'_tail i) := by
        intro i hi
        rw [hBS_pb]
        exact satisfiesTOn_pullback_chain hBi_φ B''.hn B''.r1_def.smooth
          (fun k hk1 hkη => B''.rk_smooth k hk1 hkη) (hL''_T i hi)
      have hL'_0 : ∀ i : Fin n, η ≤ i.val → L'_tail i 0 = Cn.e i := by
        intro i hi
        have hφ_e : φ_lm (Cn.e i) = L'' i 0 := by
          apply Cn.ext
          intro l
          by_cases hl : l.val < η
          · have hil : l ≠ i := fun h => by subst h; omega
            simp [φ_lm, hl, hil, stepC7 i l hi hl]
          · have hlge : η ≤ l.val := not_lt.mp hl
            change (if l.val < η then (Cn.e i : Cn n) l else
              ∑ a : Fin (n - η), (Cn.e i : Cn n) ⟨η + a.val, by omega⟩ * L'' ⟨η + a.val, by omega⟩ 0 l) = L'' i 0 l
            simp only [hl, ↓reduceIte]
            let a₀ : Fin (n - η) := ⟨i.val - η, by omega⟩
            have ha₀ : (⟨η + a₀.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [a₀]; omega)
            rw [Finset.sum_eq_single a₀]
            · rw [ha₀, Cn.e_apply]
              simp
            · intro a _ ha
              have hne : (⟨η + a.val, by omega⟩ : Fin n) ≠ i := fun h =>
                ha (Fin.ext (by have hval := congrArg Fin.val h; simp only at hval; dsimp [a₀]; omega))
              simp [hne]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ a₀))
        have hφ0 : φ_lm 0 = 0 := map_zero φ_lm
        change clmInv (fderiv ℂ (⇑φ_lm) 0) (L'' i (φ_lm 0)) = Cn.e i
        rw [hφ0, ← hφ_e]
        apply φ_eq.injective
        have hfd : fderiv ℂ (⇑φ_lm) 0 = φ_lm.toContinuousLinearMap :=
          φ_lm.toContinuousLinearMap.fderiv
        change (φ_lm.toContinuousLinearMap) (clmInv (fderiv ℂ (⇑φ_lm) 0) (φ_lm (Cn.e i))) = φ_lm (Cn.e i)
        rw [← hfd, apply_clmInv (hBi_φ.bijective_fderiv (Set.mem_univ 0))]
      have hL'_tail_coeff : ∀ i : Fin n, η ≤ i.val → ∀ l : Fin n, η ≤ l.val →
          ∀ z : Cn n, L'_tail i z l = if l = i then 1 else 0 := by
        intro i hi l hl z
        have hmem0 : (L'_tail i).coeff l ∈ HclassFn Λ'.recip 0 := by
          have hmem := hL'_hom i hi l
          have heq_w : Λ' l = Λ' i := hΛ'gamma l i (by omega) (by omega)
          have hsub0 : Λ'.recip l - Λ'.recip i = 0 := by
            simp [Weight.recip_apply, heq_w]
          rwa [hsub0] at hmem
        rw [(Hcalculus Λ' hΛ'fin).1.2.2.2] at hmem0
        rcases hmem0 with ⟨c, hc⟩
        have hconst : L'_tail i z l = L'_tail i 0 l := by
          have hcz := congrFun hc z
          have hc0 := congrFun hc 0
          change c = (L'_tail i).coeff l z at hcz
          change c = (L'_tail i).coeff l 0 at hc0
          exact hcz.symm.trans hc0
        rw [hconst, hL'_0 i hi, Cn.e_apply]
      let M : model10 n p η :=
        model10.ofTailFields hη hηn2 Λ' hΛ'std hΛ'gamma BSigma hBS_hom hBS_norm hBS_psh hBS_C
          hBS_tan hcanon_unit L'_tail hL'_tail_coeff hL'_T hL'_hom
      have hM_L'_tail : ∀ i : Fin n, η ≤ i.val → M.L' i = L'_tail i := by
        intro i hi
        exact (M.L'_eq_of_satisfiesTOn hi (hL'_T i hi) (hL'_tail_coeff i hi)).symm
      let Ψ_tot : Cn n → Cn n := ψ_norm ∘ ⇑Φ_lin ∘ ⇑φ_lm
      let W : W2.CnWeight n := W2.CnWeight.ofWeight hΛ'fin
      have hcomp_K : ∀ {f g : Cn n → Cn n}, f ∈ Kmaps Λ'.recip → g ∈ Kmaps Λ'.recip →
          f ∘ g ∈ Kmaps Λ'.recip := by
        intro f g hf hg
        have hfW : f ∈ W.kmaps := by rwa [W2.CnWeight.kmaps_ofWeight]
        have hgW : g ∈ W.kmaps := by rwa [W2.CnWeight.kmaps_ofWeight]
        have hfg := (lem51 W).1 f hfW g hgW
        dsimp only [W] at hfg
        rw [W2.CnWeight.kmaps_ofWeight] at hfg
        exact hfg
      have hΨ_tot_K : Ψ_tot ∈ Kmaps Λ'.recip :=
        hcomp_K hψ_norm_K (hcomp_K hΦ_lin_K hφ_K)
      have hM_rho1_eq : cplx M.rho1 = cplx Btilde.r1 ∘ Ψ_tot := by
        funext z
        change cplx BSigma.r1 z = cplx Btilde.r1 (ψ_norm (Φ_lin (φ_lm z)))
        change cplx (BSigma.toBoundaryData.r ⟨0, BSigma.hn⟩) z = _
        rw [hBS_pb]
        change cplx (B''.toBoundaryData.r ⟨0, B''.hn⟩) (φ_lm z) = _
        rw [hB''_data]
        rfl
      have hC8_iii : ∀ w : Word n, w.IsRangeWord (p + 1) (n - 1) → w.IsOrdered →
          M.lowerWtSum w < 1 → (∃ i : Fin n, η ≤ i.val ∧ 1 ≤ w.countIdx i) →
          evalListD (cplx M.rho1) (Word.realize M.L' w) 0 = 0 := by
        intro w hw_range hw_ord hw_low hw_tail
        obtain ⟨hBi_ψ_norm, hψ_norm_0⟩ := isBiholomorphOn_of_mem_kmaps' hΛ'fin hψ_norm_K
        obtain ⟨hBi_Φ_lin, hΦ_lin_0⟩ := isBiholomorphOn_of_mem_kmaps' hΛ'fin hΦ_lin_K
        have hLs_sm : ∀ (S : BoundaryData n) (L_src : Fin n → VField n),
            (∀ k : Fin n, 1 ≤ k.val → ContDiff ℝ ∞ (L_src k)) →
            IsPureFieldList Set.univ (Word.realize L_src w) := by
          intro _ L_src hsm
          refine ⟨by simpa [Word.realize] using hw_range.1, fun Z hZ => ?_⟩
          rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, b⟩, hmem, rfl⟩
          have hidx_p1 : p + 1 ≤ idx.val := (hw_range.2 (idx, b) hmem).1
          have hidx1 : 1 ≤ idx.val := by omega
          cases b
          · exact ⟨⟨(hsm idx hidx1).contDiffOn, contDiffOn_const⟩, CVField.isPure_ofHol _⟩
          · exact ⟨⟨contDiffOn_const, (hsm idx hidx1).contDiffOn⟩, CVField.isPure_ofBar _⟩
        let L_mid1 : Fin n → VField n := fun k =>
          if k.val < η then Btilde2.L k else VField.pullback ψ_norm (Ltilde k)
        let L_mid2 : Fin n → VField n := fun k =>
          if k.val < η then B''.L k else L'' k
        let L_bt : Fin n → VField n := fun k =>
          if k.val < η then Btilde.L k else Ltilde k
        have hsm_bt : ∀ k : Fin n, 1 ≤ k.val → ContDiff ℝ ∞ (L_bt k) := by
          intro k hk1
          dsimp only [L_bt]
          split_ifs with hkη
          · exact contDiffOn_univ.mp (Btilde.Lj_smooth k hk1 hkη)
          · exact contDiff_of_mem_HclassVF10 (hLt_hom k (not_lt.mp hkη))
        have hsm_m1 : ∀ k : Fin n, 1 ≤ k.val → ContDiff ℝ ∞ (L_mid1 k) := by
          intro k hk1
          dsimp only [L_mid1]
          split_ifs with hkη
          · exact contDiffOn_univ.mp (Btilde2.Lj_smooth k hk1 hkη)
          · exact contDiff_of_mem_HclassVF10
              (vfield_pullback_mem_HclassVF10 Λ' hΛ'fin hψ_norm_K (hLt_hom k (not_lt.mp hkη)))
        have hsm_m2 : ∀ k : Fin n, 1 ≤ k.val → ContDiff ℝ ∞ (L_mid2 k) := by
          intro k hk1
          dsimp only [L_mid2]
          split_ifs with hkη
          · exact contDiffOn_univ.mp (B''.Lj_smooth k hk1 hkη)
          · exact contDiff_of_mem_HclassVF10 (hL''_hom k (not_lt.mp hkη))
        have hpb1 := (BoundarySystem.pullback Btilde hBi_ψ_norm (Set.mem_univ 0) hψ_norm_0).1
          (Word.realize L_bt w) (hLs_sm Btilde.toBoundaryData L_bt hsm_bt) 0 (Set.mem_univ 0)
        have hpb2 := (BoundarySystem.pullback Btilde2 hBi_Φ_lin (Set.mem_univ 0) hΦ_lin_0).1
          (Word.realize L_mid1 w) (hLs_sm Btilde2.toBoundaryData L_mid1 hsm_m1) 0 (Set.mem_univ 0)
        have hpb3 := (BoundarySystem.pullback B'' hBi_φ (Set.mem_univ 0) (map_zero φ_lm)).1
          (Word.realize L_mid2 w) (hLs_sm B''.toBoundaryData L_mid2 hsm_m2) 0 (Set.mem_univ 0)
        have hm1_map : (Word.realize L_bt w).map (CVField.pullback ψ_norm) = Word.realize L_mid1 w := by
          unfold Word.realize
          rw [_root_.List.map_map]
          refine _root_.List.map_congr_left fun ⟨idx, b⟩ _ => ?_
          have hL : L_mid1 idx = VField.pullback ψ_norm (L_bt idx) := by
            dsimp only [L_mid1, L_bt]
            split_ifs with h
            · rw [congrArg BoundaryData.L hBt2_data]
              rfl
            · rfl
          cases b <;> simp [hL]
        have hm2_map : (Word.realize L_mid1 w).map (CVField.pullback ⇑Φ_lin) = Word.realize L_mid2 w := by
          unfold Word.realize
          rw [_root_.List.map_map]
          refine _root_.List.map_congr_left fun ⟨idx, b⟩ _ => ?_
          have hL : L_mid2 idx = VField.pullback ⇑Φ_lin (L_mid1 idx) := by
            dsimp only [L_mid2, L_mid1]
            split_ifs with h
            · rw [congrArg BoundaryData.L hB''_pb]
              rfl
            · exact hL''_eq idx (not_lt.mp h)
          cases b <;> simp [hL]
        have hm3_map : (Word.realize L_mid2 w).map (CVField.pullback ⇑φ_lm) = Word.realize M.L' w := by
          unfold Word.realize
          rw [_root_.List.map_map]
          refine _root_.List.map_congr_left fun ⟨idx, b⟩ _ => ?_
          have hL : M.L' idx = VField.pullback ⇑φ_lm (L_mid2 idx) := by
            dsimp only [L_mid2]
            split_ifs with h
            · rw [M.L'_of_lt h]
              change BSigma.L idx = VField.pullback ⇑φ_lm (B''.L idx)
              rw [congrArg BoundaryData.L hBS_pb]
              rfl
            · rw [hM_L'_tail idx (not_lt.mp h)]
          cases b <;> simp [hL]
        have hr1_1 : Btilde.r1 ∘ ψ_norm = Btilde2.r1 := by
          unfold BoundarySystem.r1
          rw [congrArg BoundaryData.r hBt2_data]
          rfl
        have hr1_2 : Btilde2.r1 ∘ ⇑Φ_lin = B''.r1 := by
          unfold BoundarySystem.r1
          rw [congrArg BoundaryData.r hB''_pb]
          rfl
        have hr1_3 : B''.r1 ∘ ⇑φ_lm = M.rho1 := by
          change (fun z => B''.r1 (φ_lm z)) = BSigma.r1
          unfold BoundarySystem.r1
          rw [congrArg BoundaryData.r hBS_pb]
          rfl
        rw [hm3_map, hr1_3, map_zero φ_lm] at hpb3
        rw [hm2_map, hr1_2, hΦ_lin_0] at hpb2
        rw [hm1_map, hr1_1, hψ_norm_0] at hpb1
        rw [hpb3, hpb2, hpb1]
        exact stepC5 w hw_range hw_ord (by simpa [model10.lowerWtSum, show M.Λ' = Λ' from rfl] using hw_low) hw_tail
      have hC8_iv : ∀ w : Word n, w.IsRangeWord (p + 1) (η - 1) → w.IsOrdered →
          M.lowerWtSum w < 1 → evalListD (cplx M.rho1) (Word.realize M.L' w) 0 = 0 := by
        intro w hw_range _ hw_low
        let Ls : _root_.List (CVField n) := Word.realize M.L' w
        have hlen : 2 ≤ Ls.length := by simpa [Ls, Word.realize] using hw_range.1
        let idx : Fin Ls.length → Fin n := fun t => (w.get ⟨t.val, by simpa [Ls, Word.realize] using t.isLt⟩).1
        have hidx : ∀ t : Fin Ls.length, 1 ≤ (idx t).val ∧ (idx t).val < η ∧
            (Ls.get t = CVField.ofHol (BSigma.L (idx t)) ∨ Ls.get t = CVField.ofBar (BSigma.L (idx t))) := by
          intro t
          let t' : Fin w.length := ⟨t.val, by simpa [Ls, Word.realize] using t.isLt⟩
          have hmem : w.get t' ∈ w := _root_.List.get_mem w t'
          have hbounds := hw_range.2 (w.get t') hmem
          have hidx_eq : idx t = (w.get t').1 := rfl
          have ht1 : 1 ≤ (idx t).val := by rw [hidx_eq]; exact le_trans (by omega : 1 ≤ p + 1) hbounds.1
          have htη : (idx t).val < η := by rw [hidx_eq]; have := hbounds.2; omega
          refine ⟨ht1, htη, ?_⟩
          have hget_Ls : Ls.get t =
              if (w.get t').2 then CVField.ofBar (M.L' (idx t)) else CVField.ofHol (M.L' (idx t)) := by
            have ht : t.val < w.length := by simpa [Ls, Word.realize] using t.isLt
            have h1 : Ls.get t =
                (w.map (fun xb => if xb.2 then CVField.ofBar (M.L' xb.1) else CVField.ofHol (M.L' xb.1)))[t.val]'(by simpa using ht) := rfl
            rw [h1, _root_.List.getElem_map]
            rfl
          rw [hget_Ls, M.L'_of_lt htη]
          cases (w.get t').2
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hsum_lt : (∑ t : Fin Ls.length, Λ'.recip (idx t)) < 1 := by
          have hlen_eq : Ls.length = w.length := by simp [Ls, Word.realize]
          have hsum_eq : (∑ t : Fin Ls.length, Λ'.recip (idx t)) =
              ∑ t' : Fin w.length, Λ'.recip (w.get t').1 := by
            refine Finset.sum_bij (fun t _ => ⟨t.val, by rw [← hlen_eq]; exact t.isLt⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro t₁ _ t₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this)
            · intro t' _; exact ⟨⟨t'.val, by rw [hlen_eq]; exact t'.isLt⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hsum_eq, sum_fin_length_eq_sum_countIdx']
          have hwt_eq : (∑ k : Fin n, (w.countIdx k : ℝ) * Λ'.recip k) = M.lowerWtSum w := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : p + 1 ≤ k.val ∧ k.val < η
            · simp [hk, show M.Λ' = Λ' from rfl]
            · have hk_cnt : w.countIdx k = 0 := by
                rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
                intro x hx
                simp only [decide_eq_true_eq]
                intro hxk
                have hb := hw_range.2 x hx
                rw [hxk] at hb
                apply hk
                omega
              simp [hk_cnt]
          rw [hwt_eq]
          exact hw_low
        have hsc := (sliceConstants Λ' hΛ'std BSigma hBS_hom).2.2.2.1 Ls hlen idx hidx
        exact hsc.2 hsum_lt
      exact ⟨M, Ψ_tot, rfl, hΨ_tot_K, hM_rho1_eq, hC8_iii, hC8_iv⟩
    rcases stepC8 with ⟨M, Ψ_tot, hM_Λ', hΨ_tot_K, hM_rho1_eq, hC8_iii, hC8_iv⟩
    -- Step C9: Downward induction predicate K(j)
    let K : ℕ → Prop := thm63K M
    -- Step C10: Base case K(n - 1) via (6.1)_η on the last slice
    have stepC10 : K (n - 1) :=
      thm63_stepC10 M hη_pos (hM_Λ'.symm ▸ hΛ'gamma) hPrev h61 hC8_iii hC8_iv
    -- Step C11: Inductive step K(j + 1) → K(j) via sliceVerify, (6.4)_η, homIndep
    have stepC11 : ∀ j : Fin n, η ≤ j.val → j.val + 1 < n → K (j.val + 1) → K j.val :=
      thm63_stepC11 M hη_pos (hM_Λ'.symm ▸ hΛ'gamma) hPrev h64 hC8_iii hC8_iv
    -- Step C12: K(η) yields tail-freeness of ρ_1, contradicting noTailFree
    have hK_down : ∀ d : ℕ, η ≤ n - 1 - d → K (n - 1 - d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa using stepC10
      | succ d ih =>
        intro hd
        have hd_prev : η ≤ n - 1 - d := by omega
        have hlt_n : n - 1 - (d + 1) < n := by omega
        have hsucc_lt : (n - 1 - (d + 1)) + 1 < n := by omega
        have hstep := stepC11 ⟨n - 1 - (d + 1), hlt_n⟩ hd hsucc_lt
          (by
            have heq : (⟨n - 1 - (d + 1), hlt_n⟩ : Fin n).val + 1 = n - 1 - d := by
              dsimp; omega
            rw [heq]
            exact ih hd_prev)
        exact hstep
    have hK_eta : K η := by
      have heq : n - 1 - (n - 1 - η) = η := by omega
      have h := hK_down (n - 1 - η) (by omega)
      rwa [heq] at h
    have htf : IsTailFree η (piFn Λ'.recip 1 (fun w => cplx r₁ (ψ w)) ∘ Ψ_tot) := by
      rw [← hBt_r1_pi, ← hM_rho1_eq, isTailFree_cplx_iff]
      intro z
      have hz := hK_eta ⟨0, M.hn⟩ (zero_isActiveSystemIdx M.hn p η) z
      have hid : (Cn.mk fun i : Fin n => if η ≤ i.val ∧ i.val < η then 0 else z i) = z := by
        apply Cn.ext
        intro i
        simp
      rw [hid] at hz
      exact hz
    exact noTailFree (by omega) hηn hHyp.r1_def hHyp.hz₀ hHyp.r1_zero hm_fin hbi hz₀V hχ0 hr₁_A
      ⟨Ψ_tot, hΨ_tot_K, htf⟩
  -- Step C13: Conclusion (10.2) via Theorem 3.7 after translating z₀ to 0
  have stepC13 : Λ ⟨η, hηn⟩ ≤ D.cStar U p η z₀ := by
    let T : Cn n → Cn n := fun w => z₀ + w
    let T_inv : Cn n → Cn n := fun z => z - z₀
    have hBiT : IsBiholomorphOn T (T ⁻¹' U) U :=
      ⟨hHyp.r1_def.isOpen.preimage (continuous_const.add continuous_id),
       hHyp.r1_def.isOpen,
       ((differentiable_const z₀).add differentiable_id).differentiableOn,
       fun _ hw => hw,
       T_inv,
       (differentiable_id.sub (differentiable_const z₀)).differentiableOn,
       fun z hz => by change z₀ + (z - z₀) ∈ U; simpa [add_sub_cancel] using hz,
       fun w _ => add_sub_cancel_left z₀ w,
       fun z _ => add_sub_cancel z₀ z⟩
    have h0T : (0 : Cn n) ∈ T ⁻¹' U := by
      change z₀ + 0 ∈ U
      simpa using hHyp.hz₀
    obtain ⟨B₀', hB₀'_data, hB₀'_cm, hB₀'_cStar⟩ :=
      (BoundarySystem.pullback B₀ hBiT h0T (add_zero z₀)).2.2
    have h37 := thm37 B₀' hηn
    have hr1_T : B₀'.r1 = r₁ ∘ T := by
      unfold BoundarySystem.r1
      rw [congrArg BoundaryData.r hB₀'_data]
      change (fun w => B₀.r ⟨0, B₀.hn⟩ (T w)) = r₁ ∘ T
      rw [← hr₁_eq]
      rfl
    have hmt_eq : multitype B₀'.r1 0 = multitype r₁ z₀ := by
      rw [hr1_T]
      exact multitype_comp_add r₁ z₀
    have hpref_eq : multitypePrefix (η + 1) B₀'.r1 0 = multitypePrefix (η + 1) r₁ z₀ := by
      simp only [multitypePrefix, hmt_eq]
    rw [hpref_eq] at h37
    have hcStar_eq : B₀'.toBoundaryData.cStar (T ⁻¹' U) p η 0 = D.cStar U p η z₀ := by
      rw [hB₀'_cStar hηn, hB₀_data]
    have hsucc_eq : commutatorMultitypeSucc B₀' = commutatorMultitypeSucc B₀ := by
      apply WeightTuple.ext
      intro i
      by_cases hi : i.val < η
      · rw [commutatorMultitypeSucc_get_of_lt B₀' i hi,
          commutatorMultitypeSucc_get_of_lt B₀ i hi]
        have hget := congrArg (fun T : WeightTuple n => T.get ⟨i.val, lt_trans hi hηn⟩) hB₀'_cm
        simpa [commutatorMultitype] using hget
      · have hil : i = ⟨η, Nat.lt_succ_self η⟩ :=
          Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hi) i.isLt)
        subst hil
        rw [commutatorMultitypeSucc_last, commutatorMultitypeSucc_last,
          commutatorNextEntry, commutatorNextEntry]
        simp only [hηn, ↓reduceIte]
        rw [hcStar_eq, hB₀_data]
    rw [hsucc_eq] at h37
    have hm_le_cStar : multitype r₁ z₀ ⟨η, hηn⟩ ≤ D.cStar U p η z₀ := by
      by_contra hlt_not
      have hlt_c : D.cStar U p η z₀ < multitype r₁ z₀ ⟨η, hηn⟩ := lt_of_not_ge hlt_not
      have hlt_succ : commutatorMultitypeSucc B₀ < multitypePrefix (η + 1) r₁ z₀ := by
        rw [WeightTuple.lt_iff]
        refine ⟨⟨η, Nat.lt_succ_self η⟩, fun j hj => ?_, ?_⟩
        · have hj_lt : j.val < η := Fin.lt_def.mp hj
          rw [commutatorMultitypeSucc_get_of_lt B₀ j hj_lt]
          have hget1 := congrArg (fun T => WeightTuple.get T ⟨j.val, hj_lt⟩) stepC1
          have hget2 := congrArg (fun T => WeightTuple.get T ⟨j.val, hj_lt⟩) hB₀_C
          have hj_n : j.val < n := lt_trans hj_lt hηn
          have hLHS : (commutatorMultitypeV B₀).get ⟨j.val, hj_lt⟩ = commutatorEntry B₀ j.val := rfl
          have hRHS : (multitypePrefix η r₁ z₀).get ⟨j.val, hj_lt⟩ = multitype r₁ z₀ ⟨j.val, hj_n⟩ := by
            rw [multitypePrefix, Weight.prefixTuple_get_of_lt _ ⟨j.val, hj_lt⟩ hj_n]
          have hM : (multitypePrefix (η + 1) r₁ z₀).get j = multitype r₁ z₀ ⟨j.val, hj_n⟩ := by
            rw [multitypePrefix, Weight.prefixTuple_get_of_lt _ j hj_n]
          rw [hM, ← hRHS, hget1, ← hget2, hLHS]
        · rw [commutatorMultitypeSucc_last, commutatorNextEntry]
          simp only [hηn, ↓reduceIte, hB₀_data]
          have hM : (multitypePrefix (η + 1) r₁ z₀).get ⟨η, Nat.lt_succ_self η⟩ =
              multitype r₁ z₀ ⟨η, hηn⟩ := by
            rw [multitypePrefix, Weight.prefixTuple_get_of_lt _ ⟨η, Nat.lt_succ_self η⟩ hηn]
          rw [hM]
          exact hlt_c
      exact not_lt_of_ge h37 hlt_succ
    exact le_trans stepC12 hm_le_cStar
  exact ⟨B₀, hB₀_data, hB₀_C, fun _ => stepC13⟩

end Catlin.C84.W4
