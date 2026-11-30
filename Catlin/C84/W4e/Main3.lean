import Mathlib
import Catlin.C84.W1a.MainTheorem
import Catlin.C84.W1a.BoundarySystemPullback
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.MultitypeExists
import Catlin.C84.W1a.MultitypeLowEntries
import Catlin.C84.W1b.HypW
import Catlin.C84.W1b.Prop36
import Catlin.C84.W1c.PiCalculus
import Catlin.C84.W1c.Prop44
import Catlin.C84.W2a.HomListTransfer
import Catlin.C84.W2a.Lem51
import Catlin.C84.W2a.Lem52
import Catlin.C84.W2a.Prop53
import Catlin.C84.W4a.Thm22
import Catlin.C84.W4a.Thm61
import Catlin.C84.W4b.Adm
import Catlin.C84.W4b.AdmProps
import Catlin.C84.W4b.Dominating
import Catlin.C84.W4b.InitialSystem
import Catlin.C84.W4b.KTaylor
import Catlin.C84.W4b.RaiseWeight
import Catlin.C84.W4e.Renormalize
import Catlin.Cited.W4FormalInverse
import Catlin.Cited.W4JetComposition

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.C84 Catlin.Standard.Calculus Catlin.Standard.Holomorphic Catlin.Cited

namespace Catlin.C84.W4

/-! ### Private helpers for `main3` -/

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp; ring
  · simp

private theorem mul_conj_eq_norm_sq (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem cStar_eq_of_subset {n : ℕ} (D : BoundaryData n) {U U' : Set (Cn n)} {z : Cn n}
    (p μ : ℕ) (hU' : IsOpen U') (hz : z ∈ U') (hU'U : U' ⊆ U) :
    D.cStar U' p μ z = D.cStar U p μ z := by
  unfold BoundaryData.cStar
  congr 1
  by_cases hμ : 0 < n ∧ μ < n
  · simp only [BoundaryData.cStarENNReal, hμ, and_self, ↓reduceDIte]
    congr 1
    ext t
    constructor
    · rintro ⟨w, g, hord, hadm, hsec, hne, ht⟩
      exact ⟨w, g.monoAmbient hU'U, hord, hadm, hsec, hne, ht⟩
    · rintro ⟨w, g, hord, hadm, hsec, hne, ht⟩
      refine ⟨w, ⟨g.nhd ∩ U', g.field, g.isOpen_nhd.inter hU', ⟨g.mem_nhd, hz⟩,
        Set.inter_subset_right, g.smooth_field.mono Set.inter_subset_left⟩,
        hord, hadm, BoundaryData.SatisfiesTOn.mono hsec Set.inter_subset_left, hne, ht⟩
  · simp only [BoundaryData.cStarENNReal, hμ, ↓reduceDIte]

private theorem leviPscNear_mono {n : ℕ} {U V : Set (Cn n)} {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hV : IsOpen V) (hz₀ : z₀ ∈ V) (h : LeviPscNear U r₁ z₀) :
    LeviPscNear V r₁ z₀ := by
  rcases h with ⟨U', hU'open, hz₀U', _, hPsc⟩
  exact ⟨U' ∩ V, hU'open.inter hV, ⟨hz₀U', hz₀⟩, Set.inter_subset_right,
    hPsc.mono Set.inter_subset_left⟩

private theorem leviPscNear_pullback {n : ℕ} {V U : Set (Cn n)} {ψ : Cn n → Cn n}
    {w₀ z₀ : Cn n} {r₁ : Cn n → ℝ}
    (hBi : IsBiholomorphOn ψ V U) (hw₀ : w₀ ∈ V) (hψ0 : ψ w₀ = z₀)
    (hr₁ : ContDiffOn ℝ ∞ r₁ U) (hpsc : LeviPscNear U r₁ z₀) :
    LeviPscNear V (r₁ ∘ ψ) w₀ := by
  rcases hpsc with ⟨U₁, hU₁open, hz₀U₁, hU₁U, hPscU₁⟩
  let W₁ : Set (Cn n) := V ∩ ψ ⁻¹' U₁
  have hW₁open : IsOpen W₁ :=
    hBi.differentiableOn.continuousOn.isOpen_inter_preimage hBi.isOpen_source hU₁open
  have hw₀W₁ : w₀ ∈ W₁ := ⟨hw₀, by change ψ w₀ ∈ U₁; rwa [hψ0]⟩
  refine ⟨W₁, hW₁open, hw₀W₁, Set.inter_subset_left, fun w hw hrw ξ hξ => ?_⟩
  have hψ_at : DifferentiableAt ℂ ψ w :=
    hBi.differentiableOn.differentiableAt (hBi.isOpen_source.mem_nhds hw.1)
  have hr₁_c2 : ContDiffAt ℝ 2 (cplx r₁) (ψ w) :=
    (hr₁.cplx.of_le (by simp)).contDiffAt (hBi.isOpen_target.mem_nhds (hU₁U hw.2))
  have hr₁_diff : DifferentiableAt ℝ (cplx r₁) (ψ w) :=
    hr₁_c2.differentiableAt (by decide)
  have htan : dAt (cplx r₁) (ψ w) (fderiv ℂ ψ w ξ) = 0 := by
    rw [← dAt_comp_holomorphic hr₁_diff hψ_at ξ]
    exact hξ
  have hlev : LeviForm (r₁ ∘ ψ) w ξ ξ =
      LeviForm r₁ (ψ w) (fderiv ℂ ψ w ξ) (fderiv ℂ ψ w ξ) := by
    unfold LeviForm
    exact leviAt_comp_holomorphic hBi.isOpen_source hBi.differentiableOn hw.1 hr₁_c2 ξ ξ
  simp only [LeviForm] at hlev ⊢
  rw [hlev]
  exact hPscU₁ (ψ w) hw.2 hrw (fderiv ℂ ψ w ξ) htan

private theorem commutatorMultitypeV_eq_of_c_eq {n p μ : ℕ} {U₁ U₂ : Set (Cn n)}
    {z₁ z₂ : Cn n} {B₁ : BoundarySystem n U₁ z₁ p μ} {B₂ : BoundarySystem n U₂ z₂ p μ}
    (hc : B₁.c = B₂.c) :
    commutatorMultitypeV B₁ = commutatorMultitypeV B₂ := by
  apply WeightTuple.ext
  intro i
  simp only [commutatorMultitypeV_get, commutatorEntry]
  split_ifs with h0 hp hlt
  · rfl
  · rfl
  · exact congrArg (fun c : Fin n → ℝ => ((c ⟨i.val, Nat.lt_of_lt_of_le hlt B₁.hvn⟩ : ℝ) : WithTop ℝ)) hc
  · rfl

private theorem isTailFreePoly_of_isTailFree_toFn {n v : ℕ} {p : Poly (Fin n)}
    (htf : IsTailFree v (Poly.toFn p)) : IsTailFreePoly v p := by
  intro α β hc
  rw [tailDeg_eq_zero_iff]
  intro s hs
  refine Poly.zcoeff_eq_zero_of_toFn_indep (fun z c => ?_) hc
  refine isTailFree_iff_congr.mp htf (z + c • Cn.e s) z fun i hi => ?_
  have his : i ≠ s := fun heq => by
    have : i.val = s.val := congrArg Fin.val heq
    omega
  simp [his]

private theorem zcoeff_z_eq_zero_of_eq_zero {n : ℕ} (k : Fin n) {α β : Fin n → ℕ}
    (hα : α k = 0) : Poly.zcoeff (Poly.z k : Poly (Fin n)) α β = 0 := by
  classical
  have hz : (Poly.z k : Poly (Fin n)) = Poly.zmono (Pi.single k 1) 0 := by
    have h1 : (MvPolynomial.X (Sum.inl k) : Poly (Fin n)) ^ 1 =
        MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) :=
      MvPolynomial.X_pow_eq_monomial
    rw [Poly.z, Poly.zmono, Poly.biIdx_single_inl]
    simpa using h1
  rw [hz, Poly.zcoeff_zmono]
  have hne : Pi.single k (1 : ℕ) ≠ α := fun h => by
    have := congrFun h k
    simp [hα] at this
  simp [hne]

private theorem zcoeff_zbar_eq_zero_of_eq_zero {n : ℕ} (k : Fin n) {α β : Fin n → ℕ}
    (hβ : β k = 0) : Poly.zcoeff (Poly.zbar k : Poly (Fin n)) α β = 0 := by
  rw [← Poly.conjPoly_z, Poly.zcoeff_conjPoly, zcoeff_z_eq_zero_of_eq_zero k hβ, map_zero]

private theorem zcoeff_z_mul_of_eq_zero {n : ℕ} (m : Fin n) (q : Poly (Fin n))
    {α β : Fin n → ℕ} (hα : α m = 0) :
    Poly.zcoeff (Poly.z m * q) α β = 0 := by
  unfold Poly.zcoeff Poly.z
  rw [mul_comm, MvPolynomial.coeff_mul_X']
  have hnot : Sum.inl m ∉ (Poly.biIdx α β).support := by
    rw [Finsupp.mem_support_iff, Poly.biIdx_inl]
    exact not_not.mpr hα
  simp [hnot]

private theorem zcoeff_zbar_mul_of_eq_zero {n : ℕ} (m : Fin n) (q : Poly (Fin n))
    {α β : Fin n → ℕ} (hβ : β m = 0) :
    Poly.zcoeff (Poly.zbar m * q) α β = 0 := by
  unfold Poly.zcoeff Poly.zbar
  rw [mul_comm, MvPolynomial.coeff_mul_X']
  have hnot : Sum.inr m ∉ (Poly.biIdx α β).support := by
    rw [Finsupp.mem_support_iff, Poly.biIdx_inr]
    exact not_not.mpr hβ
  simp [hnot]

private theorem zcoeff_z_mul_add_single {n : ℕ} (i : Fin n) (q : Poly (Fin n))
    (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z i * q) (α + Pi.single i 1) β = Poly.zcoeff q α β := by
  unfold Poly.zcoeff Poly.z
  have hbi : Poly.biIdx (α + Pi.single i 1) β = Poly.biIdx α β + Finsupp.single (Sum.inl i) 1 := by
    rw [← Poly.biIdx_single_inl, ← Poly.biIdx_add, add_zero]
  rw [mul_comm, hbi, MvPolynomial.coeff_mul_X]

private theorem zeval_sum {ι : Type*} [Finite ι] {κ : Type*} (s : Finset κ)
    (f : κ → Poly ι) (x : ι → ℂ) :
    Poly.zeval (∑ j ∈ s, f j) x = ∑ j ∈ s, Poly.zeval (f j) x :=
  map_sum (MvPolynomial.eval _) f s

private theorem zcoeff_sum {ι : Type*} [Finite ι] {κ : Type*} (s : Finset κ)
    (f : κ → Poly ι) (α β : ι → ℕ) :
    Poly.zcoeff (∑ j ∈ s, f j) α β = ∑ j ∈ s, Poly.zcoeff (f j) α β :=
  MvPolynomial.coeff_sum _ _ _

private theorem hclass_sub {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p q : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) (hq : q ∈ Hclass μ t) : p - q ∈ Hclass μ t := by
  rw [mem_Hclass_iff] at hp hq ⊢
  intro α β hne
  rw [Poly.zcoeff_sub] at hne
  by_cases hp0 : Poly.zcoeff p α β = 0
  · rw [hp0, zero_sub, neg_ne_zero] at hne
    exact hq α β hne
  · exact hp α β hp0

private theorem isTailFreePoly_normalFormWitness {n p v : ℕ}
    (B : BoundarySystem n Set.univ 0 p v)
    (W : NormalFormWitness p v B.toBoundaryData)
    (htf : ∀ k : Fin n, IsActiveSystemIdx p v k → IsTailFree v (B.r k)) :
    (∀ i : Fin n, i.val ≤ p → IsTailFreePoly v (W.f i)) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → IsTailFreePoly v (W.f k)) := by
  have hpv : p + 1 ≤ v := B.hpv
  have hvn : v ≤ n := B.hvn
  have hn : 0 < n := B.hn
  let i₀ : Fin n := ⟨0, hn⟩
  let specIdx : Fin p → Fin n := fun j =>
    ⟨j.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) (le_trans hpv hvn)⟩
  have hspec_bounds : ∀ j : Fin p, 1 ≤ (specIdx j).val ∧ (specIdx j).val ≤ p :=
    fun j => ⟨Nat.succ_pos j.val, j.isLt⟩
  have hspec_inj : Function.Injective specIdx :=
    fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  let P₁ : Poly (Fin n) :=
    (Poly.z i₀ + Poly.zbar i₀) +
    (∑ j : Fin p, Poly.z (specIdx j) * Poly.zbar (specIdx j)) +
    W.f i₀ +
    ∑ j : Fin p, (Poly.z (specIdx j) * W.f (specIdx j) +
      Poly.zbar (specIdx j) * Poly.conjPoly (W.f (specIdx j)))
  have hP₁_fn : Poly.toFn P₁ = cplx B.r1 := by
    funext z
    have heq := W.eq_r1 z
    change cplx B.r1 z = _ at heq
    rw [heq]
    dsimp only [P₁]
    simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar,
      add_conj_eq_two_re, Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    · congr 1
      · congr 1
        dsimp only [specIdx]
        simp only [zeval_sum, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar,
          ← mul_conj_eq_norm_sq]
    · dsimp only [specIdx]
      simp only [zeval_sum, Poly.zeval_add, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar,
        Poly.zeval_conjPoly, ← map_mul, ← add_conj_eq_two_re]
  have hP₁_tf : IsTailFreePoly v P₁ := by
    apply isTailFreePoly_of_isTailFree_toFn
    rw [hP₁_fn]
    exact isTailFree_cplx_iff.mpr (htf i₀ (Or.inl rfl))
  have hbase : ∀ i : Fin n, i.val ≤ p → IsTailFreePoly v (W.f i) := by
    intro i hip α β hc
    have hdep := W.dep_base i hip α β hc
    have hmem_of_le : ∀ {m : Fin n}, m.val ≤ p → m ∉ {j : Fin n | p + 1 ≤ j.val} :=
      fun hm => by simp only [Set.mem_ofPred_eq, not_le]; exact Nat.lt_succ_of_le hm
    by_cases hi0 : i.val = 0
    · have hieq : i = i₀ := Fin.ext hi0
      subst hieq
      have hcoeff : Poly.zcoeff P₁ α β = Poly.zcoeff (W.f i₀) α β := by
        dsimp only [P₁]
        simp only [Poly.zcoeff_add, zcoeff_sum]
        have h1 : Poly.zcoeff (Poly.z i₀) α β = 0 :=
          zcoeff_z_eq_zero_of_eq_zero i₀ (hdep i₀ (hmem_of_le (Nat.zero_le p))).1
        have h2 : Poly.zcoeff (Poly.zbar i₀) α β = 0 :=
          zcoeff_zbar_eq_zero_of_eq_zero i₀ (hdep i₀ (hmem_of_le (Nat.zero_le p))).2
        have h3 : ∑ j : Fin p, Poly.zcoeff (Poly.z (specIdx j) * Poly.zbar (specIdx j)) α β = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          exact zcoeff_z_mul_of_eq_zero (specIdx j) _
            (hdep (specIdx j) (hmem_of_le (hspec_bounds j).2)).1
        have h4 : ∑ j : Fin p, (Poly.zcoeff (Poly.z (specIdx j) * W.f (specIdx j)) α β +
            Poly.zcoeff (Poly.zbar (specIdx j) * Poly.conjPoly (W.f (specIdx j))) α β) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [zcoeff_z_mul_of_eq_zero (specIdx j) _
              (hdep (specIdx j) (hmem_of_le (hspec_bounds j).2)).1,
            zcoeff_zbar_mul_of_eq_zero (specIdx j) _
              (hdep (specIdx j) (hmem_of_le (hspec_bounds j).2)).2,
            add_zero]
        rw [h1, h2, h3, h4]
        ring
      exact hP₁_tf α β (hcoeff ▸ hc)
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      let j₀ : Fin p := ⟨i.val - 1, by omega⟩
      have hj₀ : specIdx j₀ = i := Fin.ext (by dsimp [specIdx, j₀]; omega)
      let α' : Fin n → ℕ := α + Pi.single i 1
      have hα'_i : α' i = 1 := by simp [α', (hdep i (hmem_of_le hip)).1]
      have hα'_ne : ∀ m : Fin n, m.val ≤ p → m ≠ i → α' m = 0 := by
        intro m hmp hmi
        simp [α', Pi.single_eq_of_ne hmi, (hdep m (hmem_of_le hmp)).1]
      have hcoeff : Poly.zcoeff P₁ α' β = Poly.zcoeff (W.f i) α β := by
        dsimp only [P₁]
        simp only [Poly.zcoeff_add, zcoeff_sum]
        have hi_ne_0 : i₀ ≠ i := fun h => hi0 (congrArg Fin.val h).symm
        have h1 : Poly.zcoeff (Poly.z i₀) α' β = 0 :=
          zcoeff_z_eq_zero_of_eq_zero i₀ (hα'_ne i₀ (Nat.zero_le p) hi_ne_0)
        have h2 : Poly.zcoeff (Poly.zbar i₀) α' β = 0 :=
          zcoeff_zbar_eq_zero_of_eq_zero i₀ (hdep i₀ (hmem_of_le (Nat.zero_le p))).2
        have h3 : ∑ j : Fin p, Poly.zcoeff (Poly.z (specIdx j) * Poly.zbar (specIdx j)) α' β = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [mul_comm]
          exact zcoeff_zbar_mul_of_eq_zero (specIdx j) _
            (hdep (specIdx j) (hmem_of_le (hspec_bounds j).2)).2
        have h4 : Poly.zcoeff (W.f i₀) α' β = 0 := by
          by_contra hc0
          have hdep0 := W.dep_base i₀ (Nat.zero_le p) α' β hc0 i (hmem_of_le hip)
          rw [hα'_i] at hdep0
          exact Nat.one_ne_zero hdep0.1
        have h5 : ∑ j : Fin p, (Poly.zcoeff (Poly.z (specIdx j) * W.f (specIdx j)) α' β +
            Poly.zcoeff (Poly.zbar (specIdx j) * Poly.conjPoly (W.f (specIdx j))) α' β) =
            Poly.zcoeff (W.f i) α β := by
          rw [Finset.sum_eq_single j₀]
          · rw [hj₀, zcoeff_z_mul_add_single,
              zcoeff_zbar_mul_of_eq_zero i _ (hdep i (hmem_of_le hip)).2, add_zero]
          · intro j _ hjj₀
            have hne : specIdx j ≠ i := fun h => hjj₀ (hspec_inj (h.trans hj₀.symm))
            rw [zcoeff_z_mul_of_eq_zero (specIdx j) _ (hα'_ne (specIdx j) (hspec_bounds j).2 hne),
              zcoeff_zbar_mul_of_eq_zero (specIdx j) _
                (hdep (specIdx j) (hmem_of_le (hspec_bounds j).2)).2,
              add_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ j₀))
        rw [h1, h2, h3, h4, h5]
        ring
      have htd' : tailDeg v α' β = 0 := hP₁_tf α' β (hcoeff ▸ hc)
      rw [tailDeg_eq_zero_iff] at htd' ⊢
      intro m hm
      have hmi : m ≠ i := fun h => by
        have hv : m.val = i.val := congrArg Fin.val h
        omega
      have hm' := htd' m hm
      simpa [α', Pi.single_eq_of_ne hmi] using hm'
  have hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → IsTailFreePoly v (W.f k) := by
    intro k hk1 hkv α β hc
    have hnot_ge : k ∉ {i : Fin n | k.val + 1 ≤ i.val} := by
      simp only [Set.mem_ofPred_eq, not_le]; exact Nat.lt_succ_self k.val
    have hdep := W.dep_rk k hk1 hkv α β hc k hnot_ge
    let Pk : Poly (Fin n) := Poly.z k + Poly.zbar k + W.f k
    have hPk_fn : Poly.toFn Pk = cplx (B.r k) := by
      funext z
      rw [W.eq_rk k hk1 hkv z]
      dsimp only [Pk]
      simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar, add_conj_eq_two_re]
    have hPk_tf : IsTailFreePoly v Pk := by
      apply isTailFreePoly_of_isTailFree_toFn
      rw [hPk_fn]
      exact isTailFree_cplx_iff.mpr (htf k (Or.inr ⟨hk1, hkv⟩))
    have hcoeff : Poly.zcoeff Pk α β = Poly.zcoeff (W.f k) α β := by
      dsimp only [Pk]
      rw [Poly.zcoeff_add, Poly.zcoeff_add,
        zcoeff_z_eq_zero_of_eq_zero k hdep.1,
        zcoeff_zbar_eq_zero_of_eq_zero k hdep.2,
        zero_add, zero_add]
    exact hPk_tf α β (hcoeff ▸ hc)
  exact ⟨hbase, hrk⟩

private theorem hclass_of_isTailFreePoly_of_prefix_eq {n v : ℕ}
    {Λ₁ Λ₂ : Weight n} (hpref : ∀ i : Fin n, i.val < v → Λ₁ i = Λ₂ i)
    {t : ℝ} {p : Poly (Fin n)} (hp : p ∈ Hclass Λ₁.recip t) (htf : IsTailFreePoly v p) :
    p ∈ Hclass Λ₂.recip t := by
  rw [mem_Hclass_iff] at hp ⊢
  intro α β hne
  have hwt := hp α β hne
  have htd := tailDeg_eq_zero_iff.mp (htf α β hne)
  rw [← hwt]
  unfold wt
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < v
  · rw [Weight.recip_apply, Weight.recip_apply, hpref i hi]
  · obtain ⟨ha, hb⟩ := htd i (not_lt.mp hi)
    simp [ha, hb]

private theorem allHomogAdmissibleListsVanish_pullback {n p v : ℕ} (hv : v < n)
    (Λ : Weight n) (hfin : Λ.IsFinite) (hgamma : Λ.InGammaNV (v + 1))
    (Btilde : BoundarySystem n Set.univ 0 p v)
    (hBt_hom : Btilde ∈ HomogeneousSystem p v Λ)
    (hBt_C : commutatorMultitypeV Btilde = Λ.prefixTuple v)
    (hBt_vanish : AllHomogAdmissibleListsVanish p v Λ Btilde.toBoundaryData)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Λ.kmaps)
    (Bnorm : BoundarySystem n Set.univ 0 p v)
    (hBnorm_data : Bnorm.toBoundaryData = Btilde.toBoundaryData.pullback Φ) :
    commutatorMultitypeV Bnorm = Λ.prefixTuple v ∧
    AllHomogAdmissibleListsVanish p v Λ Bnorm.toBoundaryData := by
  have hBnorm_C : commutatorMultitypeV Bnorm = Λ.prefixTuple v := by
    have hc : Bnorm.c = Btilde.c := by
      rw [congrArg BoundaryData.c hBnorm_data]
      rfl
    exact (commutatorMultitypeV_eq_of_c_eq hc).trans hBt_C
  refine ⟨hBnorm_C, ?_⟩
  have hTrans := W2.homListTransfer hv hfin hgamma hBt_hom hΦ
  have hVanishBt :
      ∀ (w : Word n) (X : VField n),
        w.IsOrdered →
        w.IsAdmissible p ⟨v, hv⟩ Btilde.c →
        IsHomogStepField Λ.recip ⟨v, hv⟩ X →
        Btilde.toBoundaryData.SatisfiesTOn p v (Nat.zero_lt_of_lt hv) Set.univ X →
        evalListD (cplx (Btilde.toBoundaryData.r ⟨0, Nat.zero_lt_of_lt hv⟩))
          (Word.realizeWith Btilde.toBoundaryData.L ⟨v, hv⟩ X w) 0 = 0 := by
    intro w X hord hadm hX hT
    have hadm' : w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple :=
      (isAdmissible_c_iff_toRealTuple hv hfin hBt_C w).mp hadm
    exact hBt_vanish hv w X hord hadm' hX hT
  have hVanishNorm := hTrans hVanishBt
  rw [← hBnorm_data] at hVanishNorm
  intro hv' w X hord hadm hX hT
  have hadm' : w.IsAdmissible p ⟨v, hv'⟩ Bnorm.c :=
    (isAdmissible_c_iff_toRealTuple hv' hfin hBnorm_C w).mpr hadm
  exact hVanishNorm w X hord hadm' hX hT

private theorem cplx_truncFunR_eq_piFn {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    (D : BoundaryData n) (k : Fin n) (hsm : SmoothNear (cplx (D.r k)) 0) :
    cplx (truncFunR Λ D k) = piFn Λ.recip (Λ.recip k) (cplx (D.r k)) := by
  have hcalc := ((Catlin.C84.pi.calculus hfin).1.2.2.1 (Λ.recip k) hsm).2.1
  have hre : cplx (fun z => (cplx (D.r k) z).re) = cplx (D.r k) := by
    funext z; simp [cplx]
  rw [hre] at hcalc
  exact hcalc.symm

private theorem kmaps_biholomorphOn_preimage {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Λ.kmaps) {U : Set (Cn n)} (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U) :
    let U' : Set (Cn n) := Φ ⁻¹' U
    IsOpen U' ∧ (0 : Cn n) ∈ U' ∧ Φ 0 = 0 ∧
    IsBiholomorphOn Φ U' U ∧ Differentiable ℂ Φ := by
  let W : W2.CnWeight n := W2.CnWeight.ofWeight hfin
  have hΦW : Φ ∈ W.kmaps := by rwa [W2.CnWeight.kmaps_ofWeight]
  obtain ⟨hBij, hInvW⟩ := (lem51 W).2 Φ hΦW
  have hΨ : kmapInvCn Φ ∈ Λ.kmaps := by rwa [W2.CnWeight.kmaps_ofWeight] at hInvW
  have hΦ0 : Φ 0 = 0 := W.map_zero_of_mem_kmaps hΦW
  have hΦ_diff : Differentiable ℂ Φ := Kmaps.differentiable hΦ
  have hΨ_diff : Differentiable ℂ (kmapInvCn Φ) := Kmaps.differentiable hΨ
  let U' : Set (Cn n) := Φ ⁻¹' U
  have hU' : IsOpen U' := hU.preimage hΦ_diff.continuous
  have h0U' : (0 : Cn n) ∈ U' := by change Φ 0 ∈ U; rwa [hΦ0]
  have hBi : IsBiholomorphOn Φ U' U :=
    ⟨hU', hU, hΦ_diff.differentiableOn, fun _ hw => hw,
     kmapInvCn Φ, hΨ_diff.differentiableOn,
     fun z hz => by change Φ (kmapInvCn Φ z) ∈ U; rwa [apply_kmapInvCn_self hBij z],
     fun w _ => kmapInvCn_apply_self hBij w,
     fun z _ => apply_kmapInvCn_self hBij z⟩
  exact ⟨hU', h0U', hΦ0, hBi, hΦ_diff⟩

private structure StageData (n p v : ℕ) where
  U : Set (Cn n)
  B : BoundarySystem n U 0 p v
  Ψ : Cn n → Cn n
  Φ : Cn n → Cn n
  BnormNext : BoundarySystem n Set.univ 0 p v

private structure StageProp {n p v : ℕ} (hv : v < n)
    (Λ : ℕ → Weight n) (r₀ : Cn n → ℝ) (i : ℕ) (d : StageData n p v) : Prop where
  hU_open : IsOpen d.U
  h0U : (0 : Cn n) ∈ d.U
  hB_A : d.B ∈ AclassSystem d.U p v (Λ i)
  hB_C : commutatorMultitypeV d.B = (Λ i).prefixTuple v
  hB_cStar : d.B.toBoundaryData.cStar d.U p v 0 = ⊤
  hB_psc : LeviPscNear d.U d.B.r1 0
  hΨ_hol : DifferentiableOn ℂ d.Ψ d.U
  hΨ_bij : Function.Bijective (fderiv ℂ d.Ψ 0)
  hΨ_zero : d.Ψ 0 = 0
  hB_r1_eq : d.B.r1 = r₀ ∘ d.Ψ
  hΦ_K : d.Φ ∈ (Λ i).kmaps
  hBnorm_sys : d.BnormNext ∈ NormalizedSystem p v (Λ i)
  hBnorm_data : d.BnormNext.toBoundaryData = (truncation (Λ i) d.B.toBoundaryData).pullback d.Φ
  hBnorm_tf : ∀ k : Fin n, IsActiveSystemIdx p v k → IsTailFree v (d.BnormNext.r k)
  htail_shift : 0 < i →
    (∀ l : Fin n, v ≤ l.val → ∀ w : Cn n, d.Φ w l = w l) ∧
    (∀ l : Fin n, l.val < v →
      ∃ q : Poly (Fin n), (∀ w : Cn n, d.Φ w l - w l = Poly.toFn q w) ∧ HasPosTailDeg v q)

private theorem prop44_vanish_to_allHomog {n p v : ℕ} (hv : v < n)
    (Λ : Weight n) (hfin : Λ.IsFinite) {U : Set (Cn n)}
    (B : BoundarySystem n U 0 p v) (Btilde : BoundarySystem n Set.univ 0 p v)
    (hBt_C : commutatorMultitypeV Btilde = Λ.prefixTuple v)
    (hcStar : B.toBoundaryData.cStar U p v 0 = ⊤)
    (hvanish : ∀ hv' : v < n,
      Λ ⟨v, hv'⟩ < B.toBoundaryData.cStar U p v 0 →
      ∀ (w : Word n) (L' : VField n) {V : Set (Cn n)},
        w.IsOrdered →
        w.IsAdmissible p ⟨v, hv'⟩ Btilde.c →
        IsHomogStepField Λ.recip ⟨v, hv'⟩ L' →
        IsOpen V →
        (0 : Cn n) ∈ V →
        Btilde.toBoundaryData.SatisfiesTOn p v Btilde.hn V L' →
        evalListD (cplx Btilde.r1) (Word.realizeWith Btilde.L ⟨v, hv'⟩ L' w) 0 = 0) :
    AllHomogAdmissibleListsVanish p v Λ Btilde.toBoundaryData := by
  have _hv := hv
  intro hv' w X hord hadm hX hT
  have hlt : Λ ⟨v, hv'⟩ < B.toBoundaryData.cStar U p v 0 := by
    rw [hcStar]
    exact WithTop.lt_top_iff_ne_top.mpr (hfin ⟨v, hv'⟩)
  have hadm' : w.IsAdmissible p ⟨v, hv'⟩ Btilde.c :=
    (isAdmissible_c_iff_toRealTuple hv' hfin hBt_C w).mpr hadm
  exact hvanish hv' hlt w X hord hadm' hX isOpen_univ (Set.mem_univ 0) hT

private theorem stage_zero {n p v : ℕ} (hpv : p + 1 ≤ v) (hv : v < n)
    (Λ : ℕ → Weight n) (hΛ_std : ∀ i, IsStandardWeight p (Λ i))
    (hΛ_gamma : ∀ i, (Λ i).InGammaNV (v + 1))
    {U₀ : Set (Cn n)} (B₀ : BoundarySystem n U₀ 0 p v)
    (hU₀_open : IsOpen U₀) (h0U₀ : (0 : Cn n) ∈ U₀)
    (hB₀_A : B₀ ∈ AclassSystem U₀ p v (Λ 0))
    (hB₀_C : commutatorMultitypeV B₀ = (Λ 0).prefixTuple v)
    (hB₀_cStar : B₀.toBoundaryData.cStar U₀ p v 0 = ⊤)
    (hB₀_psc : LeviPscNear U₀ B₀.r1 0)
    (Ψ₀ : Cn n → Cn n) (hΨ₀_hol : DifferentiableOn ℂ Ψ₀ U₀)
    (hΨ₀_bij : Function.Bijective (fderiv ℂ Ψ₀ 0)) (hΨ₀_zero : Ψ₀ 0 = 0)
    (r₀ : Cn n → ℝ) (hB₀_r1 : B₀.r1 = r₀ ∘ Ψ₀) :
    ∃ d : StageData n p v, d.Ψ = Ψ₀ ∧ StageProp hv Λ r₀ 0 d := by
  have _hpv := hpv
  have hstd0 := hΛ_std 0
  have hfin0 : (Λ 0).IsFinite := hstd0.isFinite
  obtain ⟨Btilde0, hBt0_data, hBt0_hom, hBt0_C, -, hBt0_vanish_raw, hBt0_psh_raw⟩ :=
    prop44 B₀ (Λ 0) hfin0 (fun _ => hΛ_gamma 0)
      (hstd0.hasBaseWeights.1 B₀.hn) hstd0.hasBaseWeights.2 (fun _ hj => hstd0.three_le hj)
      hB₀_A hB₀_C
  have hBt0_psh : IsPshOn Set.univ Btilde0.r1 := (hBt0_psh_raw hB₀_psc).1
  have hBt0_vanish : AllHomogAdmissibleListsVanish p v (Λ 0) Btilde0.toBoundaryData :=
    prop44_vanish_to_allHomog hv (Λ 0) hfin0 B₀ Btilde0 hBt0_C hB₀_cStar hBt0_vanish_raw
  obtain ⟨Φ0, hΦ0_K, Bnorm0, hBn0_sys, hBn0_data_bt⟩ :=
    prop53 hstd0 hBt0_hom hBt0_psh
  have hBn0_data : Bnorm0.toBoundaryData = (truncation (Λ 0) B₀.toBoundaryData).pullback Φ0 := by
    rw [hBn0_data_bt, hBt0_data]
  obtain ⟨hBn0_C, hBn0_vanish⟩ :=
    allHomogAdmissibleListsVanish_pullback hv (Λ 0) hfin0 (hΛ_gamma 0)
      Btilde0 hBt0_hom hBt0_C hBt0_vanish hΦ0_K Bnorm0 hBn0_data_bt
  have hBn0_tf : ∀ k : Fin n, IsActiveSystemIdx p v k → IsTailFree v (Bnorm0.r k) :=
    thm61 hv (Λ 0) (hΛ_gamma 0) hstd0 Bnorm0 hBn0_sys.2.1 hBn0_sys.2.2.2 hBn0_sys.2.2.1
      hBn0_C hBn0_vanish
  refine ⟨⟨U₀, B₀, Ψ₀, Φ0, Bnorm0⟩, rfl, ?_⟩
  exact
    { hU_open := hU₀_open
      h0U := h0U₀
      hB_A := hB₀_A
      hB_C := hB₀_C
      hB_cStar := hB₀_cStar
      hB_psc := hB₀_psc
      hΨ_hol := hΨ₀_hol
      hΨ_bij := hΨ₀_bij
      hΨ_zero := hΨ₀_zero
      hB_r1_eq := hB₀_r1
      hΦ_K := hΦ0_K
      hBnorm_sys := hBn0_sys
      hBnorm_data := hBn0_data
      hBnorm_tf := hBn0_tf
      htail_shift := fun h => False.elim (Nat.not_lt_zero 0 h) }

private theorem stage_succ {n p v : ℕ} (hpv : p + 1 ≤ v) (hv : v < n)
    (π : Weight v) (hπ_fin : π.IsFinite)
    (lam : ℕ → ℝ) (hlam : ∀ j, lam j ∈ adm π)
    (hlam_succ : ∀ j, lam (j + 1) = succ π (lam j))
    (hlam0_ge : π.toRealTuple ⟨v - 1, Nat.sub_lt (Nat.zero_lt_of_lt hpv) Nat.zero_lt_one⟩ ≤ lam 0)
    (Λ : ℕ → Weight n) (hΛ_eq : ∀ j, Λ j = extendWeight n π (hlam j))
    (hΛ_std : ∀ j, IsStandardWeight p (Λ j))
    (hΛ_gamma : ∀ j, (Λ j).InGammaNV (v + 1))
    (r₀ : Cn n → ℝ) (i : ℕ) (d : StageData n p v) (hd : StageProp hv Λ r₀ i d) :
    ∃ d' : StageData n p v, d'.Ψ = d.Ψ ∘ d.Φ ∧ StageProp hv Λ r₀ (i + 1) d' := by
  have hv_pos : 0 < v := Nat.zero_lt_of_lt hpv
  have hn : 0 < n := d.B.hn
  have hlam_le : ∀ j : ℕ, π.toRealTuple ⟨v - 1, Nat.sub_lt hv_pos Nat.zero_lt_one⟩ ≤ lam j :=
    Nat.rec hlam0_ge fun k ih =>
      le_trans ih (le_of_lt (by rw [hlam_succ k]; exact lt_succ hπ_fin (lam k)))
  have hfin_i : (Λ i).IsFinite := (hΛ_std i).isFinite
  have hfin_next : (Λ (i + 1)).IsFinite := (hΛ_std (i + 1)).isFinite
  have hpos_i : ∀ m : Fin n, 0 < (Λ i).recip m := (Weight.isFinite_iff_recip_pos (Λ i)).mp hfin_i
  have hpos_next : ∀ m : Fin n, 0 < (Λ (i + 1)).recip m :=
    (Weight.isFinite_iff_recip_pos (Λ (i + 1))).mp hfin_next
  have hpref_eq : ∀ m : Fin n, m.val < v → Λ i m = Λ (i + 1) m := by
    intro m hm
    rw [hΛ_eq i, hΛ_eq (i + 1), extendWeight_apply_of_lt _ _ m hm,
      extendWeight_apply_of_lt _ _ m hm]
  have hlam_lt : lam i < lam (i + 1) := by
    rw [hlam_succ i]
    exact lt_succ hπ_fin (lam i)
  have hgt_next : Λ (i + 1) ⟨v - 1, lt_trans (Nat.sub_lt hv_pos Nat.zero_lt_one) hv⟩ <
      Λ (i + 1) ⟨v, hv⟩ := by
    have hlt_v1 : π ⟨v - 1, Nat.sub_lt hv_pos Nat.zero_lt_one⟩ < (lam (i + 1) : WithTop ℝ) := by
      rw [← π.coe_toRealTuple_of_ne_top (hπ_fin ⟨v - 1, Nat.sub_lt hv_pos Nat.zero_lt_one⟩)]
      exact WithTop.coe_lt_coe.mpr (lt_of_le_of_lt (hlam_le i) hlam_lt)
    rw [hΛ_eq (i + 1),
      extendWeight_apply_of_lt π (hlam (i + 1)) ⟨v - 1, lt_trans (Nat.sub_lt hv_pos Nat.zero_lt_one) hv⟩
        (Nat.sub_lt hv_pos Nat.zero_lt_one),
      extendWeight_apply_of_ge π (hlam (i + 1)) ⟨v, hv⟩ le_rfl]
    exact hlt_v1
  -- Step A: Pull back d.B along d.Φ on preimage U_prev := d.Φ ⁻¹' d.U.
  let U_prev : Set (Cn n) := d.Φ ⁻¹' d.U
  obtain ⟨hU_prev_open, h0U_prev, hΦ0, hBiΦ, hΦ_diff⟩ :=
    kmaps_biholomorphOn_preimage hfin_i hd.hΦ_K hd.hU_open hd.h0U
  obtain ⟨-, -, B_prev, hBprev_data, -, hBprev_cStar_fn⟩ :=
    BoundarySystem.pullback d.B hBiΦ h0U_prev hΦ0
  let Ψ_next : Cn n → Cn n := d.Ψ ∘ d.Φ
  have hΨ_next_hol : DifferentiableOn ℂ Ψ_next U_prev :=
    hd.hΨ_hol.comp hΦ_diff.differentiableOn hBiΦ.mapsTo
  have hΨ_next_zero : Ψ_next 0 = 0 := by
    change d.Ψ (d.Φ 0) = 0
    rw [hΦ0, hd.hΨ_zero]
  have hΨ_at : DifferentiableAt ℂ d.Ψ 0 :=
    hd.hΨ_hol.differentiableAt (hd.hU_open.mem_nhds hd.h0U)
  have hΨ_at_phi0 : DifferentiableAt ℂ d.Ψ (d.Φ 0) := by
    simpa [hΦ0] using hΨ_at
  have hΦ_at : DifferentiableAt ℂ d.Φ 0 := hΦ_diff.differentiableAt
  have hΦ_bij : Function.Bijective (fderiv ℂ d.Φ 0) :=
    (bijective_fderiv_complex_iff_isUnit_holJacMatrix hΦ_at).mpr hd.hΦ_K.2
  have hΨ_next_bij : Function.Bijective (fderiv ℂ Ψ_next 0) := by
    have hcomp : fderiv ℂ Ψ_next 0 = (fderiv ℂ d.Ψ (d.Φ 0)).comp (fderiv ℂ d.Φ 0) :=
      fderiv_comp (0 : Cn n) hΨ_at_phi0 hΦ_at
    change Function.Bijective ((fderiv ℂ Ψ_next 0) : Cn n → Cn n)
    rw [hcomp, hΦ0]
    exact hd.hΨ_bij.comp hΦ_bij
  have hBprev_r : ∀ k : Fin n, B_prev.r k = d.B.r k ∘ d.Φ := fun k => by
    have hr := congrArg BoundaryData.r hBprev_data
    exact congrFun hr k
  have hBprev_r1 : B_prev.r1 = r₀ ∘ Ψ_next := by
    change B_prev.r ⟨0, B_prev.hn⟩ = r₀ ∘ (d.Ψ ∘ d.Φ)
    rw [hBprev_r ⟨0, B_prev.hn⟩]
    change d.B.r1 ∘ d.Φ = r₀ ∘ (d.Ψ ∘ d.Φ)
    rw [hd.hB_r1_eq]
    rfl
  have hBprev_cStar : B_prev.toBoundaryData.cStar U_prev p v 0 = ⊤ :=
    (hBprev_cStar_fn hv).trans hd.hB_cStar
  have hBprev_psc : LeviPscNear U_prev B_prev.r1 0 := by
    have heq : B_prev.r1 = d.B.r1 ∘ d.Φ := hBprev_r ⟨0, B_prev.hn⟩
    rw [heq]
    exact leviPscNear_pullback hBiΦ h0U_prev hΦ0 d.B.r1_def.smooth hd.hB_psc
  have hBprev_C : commutatorMultitypeV B_prev = (Λ (i + 1)).prefixTuple v := by
    have hc : B_prev.c = d.B.c :=
      (congrArg BoundaryData.c hBprev_data).trans (BoundaryData.pullback_c d.Φ d.B.toBoundaryData)
    have hC_i : commutatorMultitypeV B_prev = (Λ i).prefixTuple v :=
      (commutatorMultitypeV_eq_of_c_eq hc).trans hd.hB_C
    rw [hC_i]
    apply WeightTuple.ext
    intro m
    rw [Weight.prefixTuple_get_of_lt (Λ i) m (lt_trans m.isLt hv),
      Weight.prefixTuple_get_of_lt (Λ (i + 1)) m (lt_trans m.isLt hv)]
    exact hpref_eq ⟨m.val, lt_trans m.isLt hv⟩ m.isLt
  -- Step B: Raise weight of cplx B_prev.r1 via raiseWeight, then apply prop36.
  have hr1_mem_next : cplx B_prev.r1 ∈ Aclass (Λ (i + 1)).recip 1 := by
    have hr1_eq : cplx B_prev.r1 = cplx d.B.r1 ∘ d.Φ := by
      funext w
      change cplx (B_prev.r ⟨0, B_prev.hn⟩) w = cplx d.B.r1 (d.Φ w)
      rw [hBprev_r ⟨0, B_prev.hn⟩]
      rfl
    have htf_r1 : IsTailFree v (piFn (Λ i).recip 1 (cplx d.B.r1) ∘ d.Φ) := by
      have hsm_r1 : SmoothNear (cplx d.B.r1) 0 :=
        ⟨d.U, hd.hU_open, hd.h0U, d.B.r1_def.smooth.cplx⟩
      have hrecip0 : (Λ i).recip ⟨0, hn⟩ = 1 := by
        rw [Weight.recip_apply, (hΛ_std i).hasBaseWeights.1 hn, wtRecip_one]
      have hpi_eq : piFn (Λ i).recip 1 (cplx d.B.r1) ∘ d.Φ =
          cplx (d.BnormNext.r ⟨0, hn⟩) := by
        have htr0 := cplx_truncFunR_eq_piFn (Λ i) hfin_i d.B.toBoundaryData ⟨0, hn⟩ hsm_r1
        change cplx (truncFunR (Λ i) d.B.toBoundaryData ⟨0, hn⟩) =
          piFn (Λ i).recip ((Λ i).recip ⟨0, hn⟩) (cplx d.B.r1) at htr0
        rw [← hrecip0, ← htr0]
        funext w
        have hr0 := congrArg BoundaryData.r hd.hBnorm_data
        have hr0_k := congrFun hr0 ⟨0, hn⟩
        change cplx (truncFunR (Λ i) d.B.toBoundaryData ⟨0, hn⟩) (d.Φ w) =
          cplx (d.BnormNext.r ⟨0, hn⟩) w
        rw [hr0_k]
        rfl
      rw [hpi_eq]
      exact isTailFree_cplx_iff.mpr (hd.hBnorm_tf ⟨0, hn⟩ (Or.inl rfl))
    rw [hr1_eq, hΛ_eq (i + 1)]
    have hsucc_eq : extendWeight n π (succ_mem_adm hπ_fin (lam i)) =
        extendWeight n π (hlam (i + 1)) := by
      ext m
      by_cases hm : m.val < v
      · rw [extendWeight_apply_of_lt _ _ m hm, extendWeight_apply_of_lt _ _ m hm]
      · rw [extendWeight_apply_of_ge _ _ m (not_lt.mp hm),
          extendWeight_apply_of_ge _ _ m (not_lt.mp hm), hlam_succ i]
    rw [← hsucc_eq]
    have hrecip0_i : (Λ i).recip ⟨0, hn⟩ = 1 := by
      rw [Weight.recip_apply, (hΛ_std i).hasBaseWeights.1 hn, wtRecip_one]
    have hr1_mem_i : cplx d.B.r1 ∈ Aclass (Λ i).recip 1 := by
      have h0 := hd.hB_A.2.1
      change cplx d.B.r1 ∈ Aclass (Λ i).recip ((Λ i).recip ⟨0, hn⟩) at h0
      rwa [hrecip0_i] at h0
    refine raiseWeight hv_pos hv π hπ_fin (hlam i) ?_ ?_ ?_
    · rw [← hΛ_eq i]; exact hr1_mem_i
    · rw [← hΛ_eq i]; exact hd.hΦ_K
    · rw [← hΛ_eq i]; exact htf_r1
  have hBprev_A : B_prev ∈ AclassSystem U_prev p v (Λ (i + 1)) := by
    have hhypW : HypW p (Λ (i + 1)) :=
      HypW.of_hasBaseWeights (le_trans hpv hv.le) (hΛ_std (i + 1)).hasBaseWeights
        (fun _ hj => (hΛ_std (i + 1)).three_le hj)
    have hrecip0 : (Λ (i + 1)).recip ⟨0, B_prev.hn⟩ = 1 := by
      rw [Weight.recip_apply, (hΛ_std (i + 1)).hasBaseWeights.1 B_prev.hn, wtRecip_one]
    have hr1_mem : cplx B_prev.r1 ∈ Aclass (Λ (i + 1)).recip ((Λ (i + 1)).recip ⟨0, B_prev.hn⟩) := by
      rw [hrecip0]
      exact hr1_mem_next
    have hrk_mem := (prop36 (Λ (i + 1)) B_prev hhypW hr1_mem_next hBprev_C).1
    exact ⟨(hΛ_std (i + 1)).hasBaseWeights, hr1_mem, hrk_mem⟩
  -- Step C: Apply prop44 to B_prev with weight Λ (i + 1).
  have hstd_next := hΛ_std (i + 1)
  obtain ⟨BhatNext, hBhat_data, hBhat_hom, hBhat_C, -, hBhat_vanish_raw, hBhat_psh_raw⟩ :=
    prop44 B_prev (Λ (i + 1)) hfin_next (fun _ => hΛ_gamma (i + 1))
      (hstd_next.hasBaseWeights.1 B_prev.hn) hstd_next.hasBaseWeights.2
      (fun _ hj => hstd_next.three_le hj) hBprev_A hBprev_C
  have hBhat_psh : IsPshOn Set.univ BhatNext.r1 := (hBhat_psh_raw hBprev_psc).1
  have hBhat_vanish : AllHomogAdmissibleListsVanish p v (Λ (i + 1)) BhatNext.toBoundaryData :=
    prop44_vanish_to_allHomog hv (Λ (i + 1)) hfin_next B_prev BhatNext hBhat_C
      hBprev_cStar hBhat_vanish_raw
  -- Step D: Construct normal-form decomposition N + T of BhatNext relative to d.BnormNext.
  obtain ⟨W⟩ := hd.hBnorm_sys.2.2.2
  let specIdx : Fin p → Fin n := fun j =>
    ⟨j.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) (le_trans hpv hv.le)⟩
  let P₁ : Poly (Fin n) :=
    (Poly.z ⟨0, hn⟩ + Poly.zbar ⟨0, hn⟩) +
    (∑ j : Fin p, Poly.z (specIdx j) * Poly.zbar (specIdx j)) +
    W.f ⟨0, hn⟩ +
    ∑ j : Fin p, (Poly.z (specIdx j) * W.f (specIdx j) +
      Poly.zbar (specIdx j) * Poly.conjPoly (W.f (specIdx j)))
  let N : Fin n → Poly (Fin n) := fun k =>
    if k.val = 0 then P₁
    else if p + 1 ≤ k.val ∧ k.val < v then Poly.z k + Poly.zbar k + W.f k
    else 0
  let T : Fin n → Poly (Fin n) := fun k =>
    C84.pi (Λ (i + 1)).recip ((Λ (i + 1)).recip k) (cplx (B_prev.r k)) - N k
  have hf0_tf := isTailFreePoly_normalFormWitness d.BnormNext W hd.hBnorm_tf
  have hN_fn : ∀ k : Fin n, IsActiveSystemIdx p v k →
      Poly.toFn (N k) = cplx (d.BnormNext.r k) := by
    intro k hk
    rcases hk with hk0 | ⟨hk1, hkv⟩
    · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
      subst hk_eq
      dsimp only [N]
      simp only [↓reduceIte]
      funext z
      have heq := W.eq_r1 z
      change cplx (d.BnormNext.r ⟨0, hn⟩) z = _ at heq
      rw [heq]
      dsimp only [P₁, specIdx]
      simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar,
        add_conj_eq_two_re, Complex.ofReal_add, Complex.ofReal_sum]
      congr 1
      · congr 1
        · congr 1
          simp only [zeval_sum, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar,
            ← mul_conj_eq_norm_sq]
      · simp only [zeval_sum, Poly.zeval_add, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar,
          Poly.zeval_conjPoly, ← map_mul, ← add_conj_eq_two_re]
    · have hk0 : k.val ≠ 0 := by omega
      dsimp only [N]
      simp only [hk0, ↓reduceIte, hk1, hkv, and_self]
      funext z
      rw [W.eq_rk k hk1 hkv z]
      simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar, add_conj_eq_two_re]
  have hN_eq_pi : ∀ k : Fin n, IsActiveSystemIdx p v k →
      N k = C84.pi (Λ i).recip ((Λ i).recip k) (cplx (B_prev.r k)) := by
    intro k hk
    apply Poly.toFn_injective
    have hsm_k : SmoothNear (cplx (d.B.r k)) 0 := by
      rcases hk with hk0 | ⟨hk1, hkv⟩
      · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
        rw [hk_eq]
        exact ⟨d.U, hd.hU_open, hd.h0U, d.B.r1_def.smooth.cplx⟩
      · exact ⟨d.U, hd.hU_open, hd.h0U, (d.B.rk_smooth k hk1 hkv).cplx⟩
    have hKT := (KTaylor (Λ i) hfin_i hd.hΦ_K).1 (cplx (d.B.r k)) hsm_k ((Λ i).recip k)
    have htrunc : cplx (d.BnormNext.r k) = piFn (Λ i).recip ((Λ i).recip k) (cplx (d.B.r k)) ∘ d.Φ := by
      rw [← cplx_truncFunR_eq_piFn (Λ i) hfin_i d.B.toBoundaryData k hsm_k]
      funext w
      have hr := congrArg BoundaryData.r hd.hBnorm_data
      have hrk := congrFun hr k
      change cplx (d.BnormNext.r k) w = cplx (truncFunR (Λ i) d.B.toBoundaryData k) (d.Φ w)
      rw [hrk]
      rfl
    have hBprev_cplx : cplx (B_prev.r k) = cplx (d.B.r k) ∘ d.Φ := by
      funext w; rw [hBprev_r k]; rfl
    rw [hN_fn k hk, htrunc, ← hKT, hBprev_cplx]
    rfl
  have hN_real_tf : ∀ k : Fin n, IsActiveSystemIdx p v k →
      IsTailFreePoly v (N k) ∧ Poly.conjPoly (N k) = N k := by
    intro k hk
    have htf_Nk : IsTailFreePoly v (N k) := by
      apply isTailFreePoly_of_isTailFree_toFn
      rw [hN_fn k hk]
      exact isTailFree_cplx_iff.mpr (hd.hBnorm_tf k hk)
    refine ⟨htf_Nk, ?_⟩
    apply Poly.toFn_injective
    funext z
    rw [Poly.toFn_conjPoly, hN_fn k hk]
    exact Complex.conj_ofReal _
  have hBhat_fn : ∀ k : Fin n, IsActiveSystemIdx p v k →
      cplx (BhatNext.r k) = Poly.toFn (C84.pi (Λ (i + 1)).recip ((Λ (i + 1)).recip k) (cplx (B_prev.r k))) := by
    intro k hk
    have hsm_k : SmoothNear (cplx (B_prev.r k)) 0 := by
      rcases hk with hk0 | ⟨hk1, hkv⟩
      · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
        rw [hk_eq]
        exact ⟨U_prev, hU_prev_open, h0U_prev, B_prev.r1_def.smooth.cplx⟩
      · exact ⟨U_prev, hU_prev_open, h0U_prev, (B_prev.rk_smooth k hk1 hkv).cplx⟩
    have hr : BhatNext.r k = truncFunR (Λ (i + 1)) B_prev.toBoundaryData k :=
      congrFun (congrArg BoundaryData.r hBhat_data) k
    change cplx (BhatNext.r k) = piFn (Λ (i + 1)).recip ((Λ (i + 1)).recip k) (cplx (B_prev.r k))
    rw [hr, cplx_truncFunR_eq_piFn (Λ (i + 1)) hfin_next B_prev.toBoundaryData k hsm_k]
  have hdecomp : ∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z : Cn n,
      cplx (BhatNext.r k) z = Poly.toFn (N k) z + Poly.toFn (T k) z := by
    intro k hk z
    rw [hBhat_fn k hk]
    dsimp only [T]
    rw [Poly.toFn_sub]
    ring
  have hT_pos : ∀ k : Fin n, IsActiveSystemIdx p v k → HasPosTailDeg v (T k) := by
    intro k hk α β hne
    by_contra h0
    have htd0 : tailDeg v α β = 0 := Nat.eq_zero_of_not_pos h0
    have hk_lt : k.val < v := by
      rcases hk with hk0 | ⟨_, hkv⟩
      · exact hk0 ▸ hv_pos
      · exact hkv
    have htk_eq : (Λ i).recip k = (Λ (i + 1)).recip k := by
      rw [Weight.recip_apply, Weight.recip_apply, hpref_eq k hk_lt]
    have hwt_eq : wt (Λ i).recip α β = wt (Λ (i + 1)).recip α β := by
      have htd := tailDeg_eq_zero_iff.mp htd0
      unfold wt
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m.val < v
      · rw [Weight.recip_apply, Weight.recip_apply, hpref_eq m hm]
      · obtain ⟨ha, hb⟩ := htd m (not_lt.mp hm)
        simp [ha, hb]
    have hQ_mem := pi_mem_Hclass (Λ (i + 1)).recip ((Λ (i + 1)).recip k) (cplx (B_prev.r k))
    have hN_mem : N k ∈ Hclass (Λ (i + 1)).recip ((Λ (i + 1)).recip k) := by
      apply hclass_of_isTailFreePoly_of_prefix_eq hpref_eq _ (hN_real_tf k hk).1
      rw [hN_eq_pi k hk, htk_eq]
      rw [← htk_eq]
      exact pi_mem_Hclass (Λ i).recip ((Λ i).recip k) (cplx (B_prev.r k))
    have hT_mem : T k ∈ Hclass (Λ (i + 1)).recip ((Λ (i + 1)).recip k) :=
      hclass_sub hQ_mem hN_mem
    have hwt_val : wt (Λ (i + 1)).recip α β = (Λ (i + 1)).recip k :=
      (mem_Hclass_iff.mp hT_mem) α β hne
    have hwt_val_i : wt (Λ i).recip α β = (Λ i).recip k := hwt_eq.trans (hwt_val.trans htk_eq.symm)
    have hcQ : Poly.zcoeff (C84.pi (Λ (i + 1)).recip ((Λ (i + 1)).recip k) (cplx (B_prev.r k))) α β =
        wirt α β (cplx (B_prev.r k)) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
      rw [zcoeff_pi hpos_next]
      simp [hwt_val]
    have hcN : Poly.zcoeff (N k) α β =
        wirt α β (cplx (B_prev.r k)) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
      rw [hN_eq_pi k hk, zcoeff_pi hpos_i]
      simp [hwt_val_i]
    have hcT : Poly.zcoeff (T k) α β = 0 := by
      dsimp only [T]
      rw [Poly.zcoeff_sub, hcQ, hcN, sub_self]
    exact hne hcT
  have hN_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z : Cn n,
      Poly.toFn (N k) z = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (W.f k) z := by
    intro k hk1 hkv z
    have hk0 : k.val ≠ 0 := by omega
    dsimp only [N]
    simp only [hk0, ↓reduceIte, hk1, hkv, and_self]
    simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar, add_conj_eq_two_re]
  have hN_r1 : ∀ z : Cn n,
      Poly.toFn (N ⟨0, BhatNext.hn⟩) z =
        ((2 * (z ⟨0, BhatNext.hn⟩).re +
          ∑ j : Fin p, ‖z ⟨j.val + 1, by have := BhatNext.hpv; omega⟩‖ ^ 2 : ℝ) : ℂ) +
        Poly.toFn (W.f ⟨0, BhatNext.hn⟩) z +
        ∑ j : Fin p,
          ((2 * (z ⟨j.val + 1, by have := BhatNext.hpv; omega⟩ *
            Poly.toFn (W.f ⟨j.val + 1, by have := BhatNext.hpv; omega⟩) z).re : ℝ) : ℂ) := by
    intro z
    dsimp only [N]
    simp only [↓reduceIte]
    dsimp only [P₁, specIdx]
    simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar,
      add_conj_eq_two_re, Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    · congr 1
      · congr 1
        simp only [zeval_sum, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar,
          ← mul_conj_eq_norm_sq]
    · simp only [zeval_sum, Poly.zeval_add, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar,
        Poly.zeval_conjPoly, ← map_mul, ← add_conj_eq_two_re]
  have hf0_base : ∀ m : Fin n, m.val ≤ p → W2.DependsOnZFrom (p + 1) (W.f m) ∧ IsTailFreePoly v (W.f m) :=
    fun m hm => ⟨W.dep_base m hm, hf0_tf.1 m hm⟩
  have hf0_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      W2.DependsOnZFrom (k.val + 1) (W.f k) ∧ IsTailFreePoly v (W.f k) :=
    fun k hk1 hkv => ⟨W.dep_rk k hk1 hkv, hf0_tf.2 k hk1 hkv⟩
  -- Step E: Renormalize BhatNext -> Φ_next, BnormNext, then apply thm61.
  obtain ⟨Φ_next, hΦnext_K, hshift_tail, hshift_head, BnormNext, hBnNext_sys, hBnNext_data⟩ :=
    renormalize hv (hΛ_gamma (i + 1)) hstd_next BhatNext hgt_next hBhat_hom hBhat_psh
      hdecomp hN_real_tf W.noPure hf0_base hf0_rk hN_rk hN_r1 hT_pos
  have hBnNext_data_trunc :
      BnormNext.toBoundaryData = (truncation (Λ (i + 1)) B_prev.toBoundaryData).pullback Φ_next := by
    rw [hBnNext_data, hBhat_data]
  obtain ⟨hBnNext_C, hBnNext_vanish⟩ :=
    allHomogAdmissibleListsVanish_pullback hv (Λ (i + 1)) hfin_next (hΛ_gamma (i + 1))
      BhatNext hBhat_hom hBhat_C hBhat_vanish hΦnext_K BnormNext hBnNext_data
  have hBnNext_tf : ∀ k : Fin n, IsActiveSystemIdx p v k → IsTailFree v (BnormNext.r k) :=
    thm61 hv (Λ (i + 1)) (hΛ_gamma (i + 1)) hstd_next BnormNext hBnNext_sys.2.1 hBnNext_sys.2.2.2
      hBnNext_sys.2.2.1 hBnNext_C hBnNext_vanish
  refine ⟨⟨U_prev, B_prev, Ψ_next, Φ_next, BnormNext⟩, rfl, ?_⟩
  exact
    { hU_open := hU_prev_open
      h0U := h0U_prev
      hB_A := hBprev_A
      hB_C := hBprev_C
      hB_cStar := hBprev_cStar
      hB_psc := hBprev_psc
      hΨ_hol := hΨ_next_hol
      hΨ_bij := hΨ_next_bij
      hΨ_zero := hΨ_next_zero
      hB_r1_eq := hBprev_r1
      hΦ_K := hΦnext_K
      hBnorm_sys := hBnNext_sys
      hBnorm_data := hBnNext_data_trunc
      hBnorm_tf := hBnNext_tf
      htail_shift := fun _ => ⟨hshift_tail, hshift_head⟩ }

private theorem truncTotal_eq_of_le {σ : Type*} [Finite σ] {R : Type*} [CommRing R]
    {f g : MvPowerSeries σ R} {M K : ℕ} (hMK : M ≤ K)
    (h : MvPowerSeries.truncTotal K f = MvPowerSeries.truncTotal K g) :
    MvPowerSeries.truncTotal M f = MvPowerSeries.truncTotal M g := by
  ext e
  by_cases he : e.degree < M
  · rw [MvPowerSeries.coeff_truncTotal _ he, MvPowerSeries.coeff_truncTotal _ he]
    exact coeff_eq_of_truncTotal_eq h (lt_of_lt_of_le he hMK)
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp he),
      MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp he)]

private noncomputable def headGapMin {v : ℕ} (π : Weight v) : ℝ :=
  let Bbox : Finset (Fin v → ℕ) :=
    Fintype.piFinset fun m : Fin v => Finset.Iic (Nat.floor (π.toRealTuple m))
  let gaps : Finset ℝ :=
    (((Finset.univ : Finset (Fin v)) ×ˢ Bbox).image fun lc =>
      π.recip lc.1 - ∑ m : Fin v, (lc.2 m : ℝ) * π.recip m).filter (fun r => 0 < r)
  if h : gaps.Nonempty then gaps.min' h else 1

private theorem headGapMin_pos {v : ℕ} (π : Weight v) : 0 < headGapMin π := by
  dsimp only [headGapMin]
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact one_pos

private theorem tailDeg_ge_mul_headGapMin {n v : ℕ} (hv : v ≤ n)
    (π : Weight v) (hπ_fin : π.IsFinite) {μ : ℝ} (hμ : μ ∈ adm π)
    {l : Fin n} (hl : l.val < v) {α : Fin n → ℕ}
    (hwt : wt (extendWeight n π hμ).recip α 0 = (extendWeight n π hμ).recip l)
    (htd : 0 < tailDeg v α 0) :
    μ * headGapMin π ≤ (tailDeg v α 0 : ℝ) := by
  have hvn := hv
  have hwt_eq := wt_extendWeight_eq_add_tailDeg π hμ hvn α 0
  simp only [Pi.zero_apply, add_zero] at hwt_eq
  rw [hwt] at hwt_eq
  let l' : Fin v := ⟨l.val, hl⟩
  have hrecip_l : (extendWeight n π hμ).recip l = π.recip l' := by
    rw [Weight.recip_apply, Weight.recip_apply, extendWeight_apply_of_lt π hμ l hl]
  have hμ_pos : 0 < μ := pos_of_mem_adm hμ
  have hπ_pos : ∀ m : Fin v, 0 < π.recip m := (Weight.isFinite_iff_recip_pos π).mp hπ_fin
  have hπ_le_one : π.recip l' ≤ 1 := by
    rw [Weight.recip_apply]
    have h1 : (1 : WithTop ℝ) ≤ π l' := π.one_le l'
    have := (wtRecip_le_wtRecip_iff le_rfl h1).mpr h1
    simpa [wtRecip_one] using this
  have hhead_lt : ∑ m : Fin v, (α ⟨m.val, lt_of_lt_of_le m.isLt hvn⟩ : ℝ) * π.recip m < π.recip l' := by
    have hb_pos : (0 : ℝ) < (tailDeg v α 0 : ℝ) * μ⁻¹ :=
      mul_pos (Nat.cast_pos.mpr htd) (inv_pos.mpr hμ_pos)
    linarith [hwt_eq, hrecip_l]
  have hbox_mem : (fun m : Fin v => α ⟨m.val, lt_of_lt_of_le m.isLt hvn⟩) ∈
      Fintype.piFinset fun m : Fin v => Finset.Iic (Nat.floor (π.toRealTuple m)) := by
    rw [Fintype.mem_piFinset]
    intro m
    rw [Finset.mem_Iic]
    have hterm_le : (α ⟨m.val, lt_of_lt_of_le m.isLt hvn⟩ : ℝ) * π.recip m ≤
        ∑ k : Fin v, (α ⟨k.val, lt_of_lt_of_le k.isLt hvn⟩ : ℝ) * π.recip k :=
      Finset.single_le_sum (f := fun k : Fin v => (α ⟨k.val, lt_of_lt_of_le k.isLt hvn⟩ : ℝ) * π.recip k)
        (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hπ_pos k).le) (Finset.mem_univ m)
    have hmul_lt : (α ⟨m.val, lt_of_lt_of_le m.isLt hvn⟩ : ℝ) * π.recip m < 1 :=
      lt_of_le_of_lt hterm_le (lt_of_lt_of_le hhead_lt hπ_le_one)
    have hle_real : (α ⟨m.val, lt_of_lt_of_le m.isLt hvn⟩ : ℝ) ≤ π.toRealTuple m := by
      have hdiv : (α ⟨m.val, lt_of_lt_of_le m.isLt hvn⟩ : ℝ) < 1 / π.recip m :=
        (lt_div_iff₀ (hπ_pos m)).mpr hmul_lt
      simpa [Weight.toRealTuple, one_div] using hdiv.le
    exact Nat.le_floor hle_real
  let gval : ℝ := π.recip l' -
    ∑ m : Fin v, (α ⟨m.val, lt_of_lt_of_le m.isLt hvn⟩ : ℝ) * π.recip m
  have hgval_eq : gval = (tailDeg v α 0 : ℝ) * μ⁻¹ := by
    dsimp only [gval]
    linarith [hwt_eq, hrecip_l]
  have hgval_pos : 0 < gval := by
    dsimp only [gval]
    linarith
  have hgval_mem : gval ∈
      ((((Finset.univ : Finset (Fin v)) ×ˢ
        (Fintype.piFinset fun m : Fin v => Finset.Iic (Nat.floor (π.toRealTuple m)))).image
          fun lc => π.recip lc.1 - ∑ m : Fin v, (lc.2 m : ℝ) * π.recip m).filter
        fun r => 0 < r) := by
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨(l', fun m => α ⟨m.val, lt_of_lt_of_le m.isLt hvn⟩), ?_, rfl⟩, hgval_pos⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ l', hbox_mem⟩
  have hmin_le : headGapMin π ≤ gval := by
    dsimp only [headGapMin]
    split_ifs with hne
    · exact Finset.min'_le _ _ hgval_mem
    · exact False.elim (hne ⟨gval, hgval_mem⟩)
  rw [hgval_eq] at hmin_le
  exact mul_comm μ (headGapMin π) ▸ (le_mul_inv_iff₀ hμ_pos).mp hmin_le

private theorem truncTotal_formalHolSeries_kmap_eq {n v : ℕ} (hv0 : 0 < v) (hv : v < n)
    (π : Weight v) (hπ_fin : π.IsFinite) {μ : ℝ} (hμ : μ ∈ adm π)
    (hμ_gt : π.toRealTuple ⟨v - 1, Nat.sub_lt hv0 Nat.zero_lt_one⟩ < μ)
    {Φ : Cn n → Cn n} (hΦ_K : Φ ∈ (extendWeight n π hμ).kmaps)
    (hshift_tail : ∀ l : Fin n, v ≤ l.val → ∀ w : Cn n, Φ w l = w l)
    (hshift_head : ∀ l : Fin n, l.val < v →
      ∃ q : Poly (Fin n), (∀ w : Cn n, Φ w l - w l = Poly.toFn q w) ∧ HasPosTailDeg v q)
    {Ψ : Cn n → Cn n} (hΨ_hol : HolomorphicNear Ψ 0) (_hΨ0 : Ψ 0 = 0)
    (N : ℕ) (hN_le : N ≤ max 1 (Nat.ceil (μ * headGapMin π) - 1)) (k : Fin n) :
    (formalHolSeries (Ψ ∘ Φ) 0 k).truncTotal (N + 1) =
      (formalHolSeries Ψ 0 k).truncTotal (N + 1) := by
  let Λ : Weight n := extendWeight n π hμ
  have hΛ_fin : Λ.IsFinite := extendWeight_isFinite π hμ
  have hΦ_hol : HolomorphicNear Φ 0 :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ 0, (Kmaps.differentiable hΦ_K).differentiableOn⟩
  have hΦ0 : Φ 0 = 0 := Kmaps.map_zero ((Weight.isFinite_iff_recip_pos Λ).mp hΛ_fin) hΦ_K
  have hid_hol : HolomorphicNear (id : Cn n → Cn n) 0 :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ 0, differentiable_id.differentiableOn⟩
  have hΨΦ_hol : HolomorphicNear (Ψ ∘ Φ) 0 := by
    obtain ⟨U, hU, h0U, hΨU⟩ := hΨ_hol
    refine ⟨Φ ⁻¹' U, hU.preimage (Kmaps.differentiable hΦ_K).continuous, ?_, ?_⟩
    · change Φ 0 ∈ U; rwa [hΦ0]
    · exact hΨU.comp (Kmaps.differentiable hΦ_K).differentiableOn fun _ hw => hw
  have hcoord_poly : ∀ l : Fin n,
      wirtTaylorPoly N (fun w => Φ w l) 0 = wirtTaylorPoly N (fun w => w l) 0 := by
    intro l
    rw [wirtTaylorPoly_eq_iff]
    intro α β hαβ
    by_cases hβ0 : β = 0
    · subst hβ0
      simp only [midxAbs_zero, add_zero] at hαβ
      by_cases hl : l.val < v
      · obtain ⟨q, hq_fn, hq_pos⟩ := hshift_head l hl
        obtain ⟨p, hp_hom, _, hp_fn⟩ := hΦ_K.1 l
        have hz_hom : (Poly.z l : Poly (Fin n)) ∈ Hclass Λ.recip (Λ.recip l) := by
          simpa [Hclass, Poly.IsHomog, Poly.z] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim Λ.recip Λ.recip) (Sum.inl l))
        have hq_eq : q = p - Poly.z l := by
          apply Poly.toFn_injective
          funext w
          have hp_w := congrFun hp_fn w
          have hz_w : Poly.toFn (Poly.z l : Poly (Fin n)) w = w l := by
            simp [Poly.toFn, Poly.zeval_z]
          rw [Poly.toFn_sub, ← hp_w, hz_w]
          exact (hq_fn w).symm
        have hq_hom : q ∈ Hclass Λ.recip (Λ.recip l) := hq_eq ▸ hclass_sub hp_hom hz_hom
        have hcoeff0 : Poly.zcoeff q α 0 = 0 := by
          by_contra hne
          have hwt : wt Λ.recip α 0 = Λ.recip l := (mem_Hclass_iff.mp hq_hom) α 0 hne
          have htd : 0 < tailDeg v α 0 := hq_pos α 0 hne
          have hge_mul : μ * headGapMin π ≤ (tailDeg v α 0 : ℝ) :=
            tailDeg_ge_mul_headGapMin hv.le π hπ_fin hμ hl hwt htd
          have htd_le_abs : tailDeg v α 0 ≤ midxAbs α := by
            simp only [tailDeg, midxAbs, Pi.zero_apply, add_zero]
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          rcases le_or_gt (midxAbs α) 1 with h1 | h2
          · have htd1 : tailDeg v α 0 = 1 := by omega
            have hα_tail : ∀ i : Fin n, i.val < v → α i = 0 := by
              intro i hi
              by_contra hnz
              have : 1 ≤ α i := Nat.pos_of_ne_zero hnz
              have : tailDeg v α 0 + α i ≤ midxAbs α := by
                simp only [tailDeg, midxAbs, Pi.zero_apply, add_zero]
                have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => v ≤ j.val)) ({i} : Finset (Fin n)) := by
                  simp [Finset.disjoint_singleton_right, hi]
                have hsub : Finset.univ.filter (fun j : Fin n => v ≤ j.val) ∪ {i} ⊆ Finset.univ :=
                  Finset.subset_univ _
                calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => v ≤ j.val), α j + α i
                    = ∑ j ∈ Finset.univ.filter (fun j : Fin n => v ≤ j.val) ∪ {i}, α j := by
                        rw [Finset.sum_union hdisj, Finset.sum_singleton]
                  _ ≤ ∑ j : Fin n, α j := Finset.sum_le_sum_of_subset hsub
              omega
            have hhead0 : ∑ m : Fin v, (α ⟨m.val, lt_of_lt_of_le m.isLt hv.le⟩ : ℝ) * π.recip m = 0 := by
              refine Finset.sum_eq_zero fun m _ => ?_
              rw [hα_tail ⟨m.val, lt_of_lt_of_le m.isLt hv.le⟩ m.isLt]
              simp
            have hwt1 := wt_extendWeight_eq_add_tailDeg π hμ hv.le α 0
            simp only [Pi.zero_apply, add_zero] at hwt1
            rw [hwt, hhead0, zero_add, htd1, Nat.cast_one, one_mul] at hwt1
            have hlt_recip : μ⁻¹ < (extendWeight n π hμ).recip l := by
              rw [Weight.recip_apply, extendWeight_apply_of_lt π hμ l hl]
              have hπ_le : π ⟨l.val, hl⟩ ≤ π ⟨v - 1, Nat.sub_lt hv0 Nat.zero_lt_one⟩ :=
                π.mono (Fin.mk_le_mk.mpr (by omega))
              have hπ_lt : π ⟨l.val, hl⟩ < (μ : WithTop ℝ) := by
                refine lt_of_le_of_lt hπ_le ?_
                rw [← π.coe_toRealTuple_of_ne_top (hπ_fin ⟨v - 1, Nat.sub_lt hv0 Nat.zero_lt_one⟩)]
                exact WithTop.coe_lt_coe.mpr hμ_gt
              have h1π : (1 : WithTop ℝ) ≤ π ⟨l.val, hl⟩ := π.one_le ⟨l.val, hl⟩
              have h1μ : (1 : WithTop ℝ) ≤ (μ : WithTop ℝ) :=
                WithTop.coe_le_coe.mpr (one_le_of_mem_adm hμ)
              have hlt_wt := (wtRecip_lt_wtRecip_iff h1π h1μ).mpr hπ_lt
              change wtRecip (μ : WithTop ℝ) < wtRecip (π ⟨l.val, hl⟩) at hlt_wt
              simpa [wtRecip] using hlt_wt
            exact hlt_recip.ne' hwt1
          · have hlt_ceil : midxAbs α < Nat.ceil (μ * headGapMin π) := by
              have : N ≤ Nat.ceil (μ * headGapMin π) - 1 := by omega
              omega
            have hlt_real : (midxAbs α : ℝ) < μ * headGapMin π := Nat.lt_ceil.mp hlt_ceil
            have hle_real : μ * headGapMin π ≤ (midxAbs α : ℝ) :=
              le_trans hge_mul (Nat.cast_le.mpr htd_le_abs)
            linarith
        have hwirt_sub : wirt α 0 (fun w => Φ w l) 0 - wirt α 0 (fun w => w l) 0 =
            wirt α 0 (Poly.toFn q) 0 := by
          have hsub_fn : Poly.toFn q = (fun w => Φ w l) - (fun w => w l) := by
            funext w; exact (hq_fn w).symm
          rw [hsub_fn]
          exact (Catlin.wirt_sub α 0
            (HolomorphicNear.coord hΦ_hol l).smoothNear
            (HolomorphicNear.coord hid_hol l).smoothNear).symm
        have hwirt_q : wirt α 0 (Poly.toFn q) 0 = 0 := by
          have hc := Poly.zcoeff_eq_wirt_div q α 0
          rw [hcoeff0] at hc
          have hfact_ne : ((midxFact α : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ)) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (midxFact_pos α).ne')
              (Nat.cast_ne_zero.mpr (midxFact_pos 0).ne')
          exact (div_eq_zero_iff.mp hc.symm).resolve_right hfact_ne
        exact sub_eq_zero.mp (hwirt_sub.trans hwirt_q)
      · have hfn_eq : (fun w : Cn n => Φ w l) = (fun w => w l) :=
          funext fun w => hshift_tail l (not_lt.mp hl) w
        rw [hfn_eq]
    · change wirt α β (fun w => Φ w l) 0 = wirt α β (fun w => (id : Cn n → Cn n) w l) 0
      rw [wirt_eq_zero_of_holomorphicNear (HolomorphicNear.coord hΦ_hol l) α β hβ0,
        wirt_eq_zero_of_holomorphicNear (HolomorphicNear.coord hid_hol l) α β hβ0]
  have hf_sm : SmoothNear (fun w => Ψ w k) 0 := (HolomorphicNear.coord hΨ_hol k).smoothNear
  have hcomp_poly := w4JetComposition_right hf_sm hΦ_hol hid_hol hΦ0 rfl N hcoord_poly
  have hL := rename_inl_truncTotal_formalHolSeries N hΨΦ_hol k
  have hR := rename_inl_truncTotal_formalHolSeries N hΨ_hol k
  change MvPolynomial.rename Sum.inl ((formalHolSeries (Ψ ∘ Φ) 0 k).truncTotal (N + 1)) =
      wirtTaylorPoly N (fun w => ((fun w => Ψ w k) ∘ Φ) w) 0 at hL
  change MvPolynomial.rename Sum.inl ((formalHolSeries Ψ 0 k).truncTotal (N + 1)) =
      wirtTaylorPoly N (fun w => ((fun w => Ψ w k) ∘ id) w) 0 at hR
  exact MvPolynomial.rename_injective Sum.inl Sum.inl_injective (hL.trans (hcomp_poly.trans hR.symm))

private theorem isBiholomorphismOn_fderiv_bijective {n : ℕ} {V V' : Set (Cn n)}
    {χ ψ : Cn n → Cn n} {z₀ : Cn n}
    (hbi : IsBiholomorphismOn V V' χ ψ) (hz₀ : z₀ ∈ V) (hχ0 : χ z₀ = 0) :
    Function.Bijective (fderiv ℂ ψ 0) := by
  have hψ0 : ψ 0 = z₀ := hbi.inv_zero_eq hz₀ hχ0
  have h0V' : (0 : Cn n) ∈ V' := hbi.zero_mem_target hz₀ hχ0
  have hψ_at : DifferentiableAt ℂ ψ 0 :=
    hbi.holo_inv.differentiableAt (hbi.isOpen_target.mem_nhds h0V')
  have hχ_at : DifferentiableAt ℂ χ z₀ :=
    hbi.holo_to.differentiableAt (hbi.isOpen_source.mem_nhds hz₀)
  have hevR : χ ∘ ψ =ᶠ[nhds (0 : Cn n)] id := by
    filter_upwards [hbi.isOpen_target.mem_nhds h0V'] with w hw
    exact hbi.right_inv w hw
  have hevL : ψ ∘ χ =ᶠ[nhds z₀] id := by
    filter_upwards [hbi.isOpen_source.mem_nhds hz₀] with z hz
    exact hbi.left_inv z hz
  have hfderivR : (fderiv ℂ χ z₀).comp (fderiv ℂ ψ 0) = ContinuousLinearMap.id ℂ (Cn n) := by
    rw [← hψ0, ← fderiv_comp 0 (hψ0 ▸ hχ_at) hψ_at, hevR.fderiv_eq, fderiv_id]
  have hfderivL : (fderiv ℂ ψ 0).comp (fderiv ℂ χ z₀) = ContinuousLinearMap.id ℂ (Cn n) := by
    rw [← hχ0, ← fderiv_comp z₀ (hχ0 ▸ hψ_at) hχ_at, hevL.fderiv_eq, fderiv_id]
  exact Function.bijective_iff_has_inverse.mpr ⟨fderiv ℂ χ z₀,
    fun x => congrArg (· x) hfderivR, fun y => congrArg (· y) hfderivL⟩

private theorem isBiholomorphOn_of_sub {n : ℕ} {V V' U₂ : Set (Cn n)} {χ ψ : Cn n → Cn n}
    (hbi : IsBiholomorphismOn V V' χ ψ) (hU₂ : IsOpen U₂) :
    IsBiholomorphOn ψ (V' ∩ ψ ⁻¹' U₂) (V ∩ U₂) := by
  have hW_open : IsOpen (V' ∩ ψ ⁻¹' U₂) := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    exact Filter.inter_mem (hbi.isOpen_target.mem_nhds hw.1)
      ((hbi.holo_inv.continuousOn.continuousAt (hbi.isOpen_target.mem_nhds hw.1)).preimage_mem_nhds
        (hU₂.mem_nhds hw.2))
  refine ⟨hW_open, hbi.isOpen_source.inter hU₂,
    hbi.holo_inv.mono Set.inter_subset_left,
    fun w hw => ⟨hbi.mapsTo_inv hw.1, hw.2⟩,
    χ, hbi.holo_to.mono Set.inter_subset_left,
    fun z hz => ⟨hbi.mapsTo_to hz.1, by change ψ (χ z) ∈ U₂; rw [hbi.left_inv z hz.1]; exact hz.2⟩,
    fun w hw => hbi.right_inv w hw.1,
    fun z hz => hbi.left_inv z hz.1⟩

private theorem fderiv_sub_const_zero_eq {n : ℕ} (ψ : Cn n → Cn n) (z₀ : Cn n) :
    fderiv ℂ (fun w => ψ w - z₀) 0 = fderiv ℂ ψ 0 := by
  have hsub : (fun w : Cn n => ψ w - z₀) = fun w => (-z₀) + ψ w := by
    funext w; simp [sub_eq_neg_add]
  rw [hsub, fderiv_const_add]

private theorem constantCoeff_formalHolSeries_eq_zero {n : ℕ} {G : Cn n → Cn n}
    (hG0 : G 0 = 0) (k : Fin n) :
    MvPowerSeries.constantCoeff (formalHolSeries G 0 k) = 0 := by
  change MvPowerSeries.coeff 0 (formalHolSeries G 0 k) = 0
  have h0 : (fun i : Fin n => (0 : Fin n →₀ ℕ) i) = 0 := rfl
  change wirt (fun i => (0 : Fin n →₀ ℕ) i) 0 (fun w => G w k) 0 / _ = 0
  rw [h0, wirt_zero, hG0]
  simp

/-- [c84:aux:W4-main-3] Clause (3) of Catlin 1984's Main Theorem: `𝓜(z₀)` is distinguished when `m_n(z₀) < ∞`, and in general a formal holomorphic coordinate change at `z₀` eliminates all Taylor coefficients of `r` of `𝓜(z₀)`-weight `< 1` (Catlin 1984, pp. 555–556). -/
theorem main3 ⦃n : ℕ⦄ {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsLocalDefining U₀ r)
    (hpsc : ∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z)
    (z₀ : Cn n) (hz₀ : z₀ ∈ U₀) (hr₀ : r z₀ = 0) :
    MainTheoremClause3 r z₀ := by
  classical
  have hsmooth : SmoothNear r z₀ := ⟨U₀, hdef.isOpen, hz₀, hdef.smooth⟩
  have hn : 0 < n := by
    obtain ⟨q, -⟩ := (fderiv_ne_zero_iff_exists_dz_ne_zero r z₀).mp (hdef.dr_ne z₀ hz₀)
    exact Nat.zero_lt_of_lt q.isLt
  -- Step 1: Finite-multitype case m_n(z₀) < ∞: multitypeExists attains ℳ(z₀) ∈ 𝒟(r, z₀).
  have step1 : ∀ hn' : 0 < n,
      multitype r z₀ ⟨n - 1, Nat.sub_lt hn' Nat.zero_lt_one⟩ < ⊤ →
      multitype r z₀ ∈ Distinguished r z₀ := by
    intro hn' hmn
    have hD : (Distinguished r z₀).Nonempty := Distinguished.nonempty hsmooth hr₀
    obtain ⟨M, hLUB, -, hAttain, -⟩ := multitypeExists hD
    have hM_eq : multitype r z₀ = M := multitype_eq_of_isLUB hLUB
    have hMn_lt : M ⟨n - 1, Nat.sub_lt hn' Nat.zero_lt_one⟩ < ⊤ := hM_eq ▸ hmn
    obtain ⟨Λ, hΛD, hΛpref⟩ := hAttain ⟨n - 1, Nat.sub_lt hn' Nat.zero_lt_one⟩ hMn_lt
    have hΛ_eq : Λ = multitype r z₀ := by
      ext j
      rw [hM_eq]
      exact hΛpref j (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
    exact hΛ_eq ▸ hΛD
  by_cases hmn_fin : multitype r z₀ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ < ⊤
  · refine ⟨step1, ?_⟩
    obtain ⟨V, V', Φ, Ψ, hbi, hz₀V, hΦ0, hA⟩ := step1 hn hmn_fin
    have hψ0 : Ψ 0 = z₀ := hbi.inv_zero_eq hz₀V hΦ0
    have h0V' : (0 : Cn n) ∈ V' := hbi.zero_mem_target hz₀V hΦ0
    have hΨ_hol : HolomorphicNear Ψ 0 := ⟨V', hbi.isOpen_target, h0V', hbi.holo_inv⟩
    have hΨ_diff : DifferentiableAt ℂ Ψ 0 :=
      hbi.holo_inv.differentiableAt (hbi.isOpen_target.mem_nhds h0V')
    have hΨ_bij : Function.Bijective (fderiv ℂ Ψ 0) :=
      isBiholomorphismOn_fderiv_bijective hbi hz₀V hΦ0
    let Ψhat : FormalHolMap n := formalHolSeries (fun w => Ψ w - z₀) 0
    have hΨsub0 : (fun w => Ψ w - z₀) 0 = 0 := sub_eq_zero.mpr hψ0
    have hΨhat0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0 :=
      fun k => constantCoeff_formalHolSeries_eq_zero hΨsub0 k
    have hΨhat_unit : IsUnit (formalLinearPart Ψhat) :=
      isUnit_formalLinearPart_formalHolSeries_sub_const z₀ hΨ_diff hΨ_bij
    obtain ⟨Φhat, hbi_hat, -⟩ := w4FormalInverse_isFormalBiholomorphism Ψhat hΨhat0 hΨhat_unit
    refine ⟨Φhat, Ψhat, hbi_hat, fun α β hlt => ?_⟩
    have hid_const0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (formalId k) = 0 := by
      intro k; simp [formalId]
    have hbp := w4JetComposition_formalPullback_comp_basepoint (r := r) (z₀ := z₀) (ψ := Ψ)
      hsmooth hΨ_hol hψ0 hid_const0
    dsimp only at hbp
    rw [formalComp_id_right] at hbp
    rw [hbp]
    have hg_sm : SmoothNear (fun w => cplx r (Ψ w)) 0 := hA.1
    have hid_hol : HolomorphicNear (id : Cn n → Cn n) 0 :=
      ⟨Set.univ, isOpen_univ, Set.mem_univ 0, differentiable_id.differentiableOn⟩
    have hid_tr : ∀ k : Fin n,
        (formalId k).truncTotal (midxAbs α + midxAbs β + 1) =
          (formalHolSeries (id : Cn n → Cn n) 0 k).truncTotal (midxAbs α + midxAbs β + 1) := by
      intro k
      have hfun_eq : (formalHolSeries (id : Cn n → Cn n) 0 k) = formalId k := by
        ext d
        dsimp only [formalHolSeries, formalId]
        rw [MvPowerSeries.coeff_X]
        change wirt (fun i => d i) 0 (fun w : Cn n => w k) 0 /
            (midxFact (fun i => d i) : ℂ) = if d = Finsupp.single k 1 then 1 else 0
        by_cases hd : d = Finsupp.single k 1
        · subst hd
          have ha : (fun i : Fin n => (Finsupp.single k 1 : Fin n →₀ ℕ) i) = Pi.single k 1 := by
            ext i; by_cases hik : i = k <;> simp [hik]
          rw [ha]
          have hfact : midxFact (Pi.single k 1) = 1 := by
            change ∏ i : Fin n, ((Pi.single k 1 : Fin n → ℕ) i).factorial = 1
            refine Finset.prod_eq_one fun i _ => ?_
            by_cases hik : i = k <;> simp [hik]
          rw [hfact, Nat.cast_one, div_one]
          have hw : wirt (Pi.single k 1) 0 (fun w : Cn n => w k) 0 = 1 := by
            have hd0 := dz_wirt k 0 0 (HolomorphicNear.coord hid_hol k).smoothNear
            have hw0 : wirt 0 0 (fun w : Cn n => (id w) k) = fun w => w k :=
              funext fun w => by simp [wirt_zero]
            rw [hw0] at hd0
            have hdz : dz k (fun w : Cn n => w k) 0 = 1 := by simp [dz_coord]
            simpa using hd0.symm.trans hdz
          simp [hw]
        · simp only [hd, ↓reduceIte]
          let α' : Fin n → ℕ := fun i => d i
          have hα'_ne : α' ≠ Pi.single k 1 := by
            intro heq
            apply hd
            ext i
            have hi := congrFun heq i
            by_cases hik : i = k <;> simp [α', hik] at hi ⊢ <;> omega
          have hzero : wirt α' 0 (fun w : Cn n => w k) 0 = 0 := by
            have hlin : Poly.toFn (Poly.z k : Poly (Fin n)) = fun w => w k :=
              funext fun w => by simp [Poly.toFn, Poly.zeval_z]
            rw [← hlin]
            have hz : Poly.zcoeff (Poly.z k : Poly (Fin n)) α' 0 = 0 := by
              simp only [Poly.zcoeff, Poly.z, MvPolynomial.coeff_X]
              split_ifs with heq
              · exfalso
                apply hα'_ne
                ext i
                have hi := congrArg (fun u : (Fin n ⊕ Fin n) →₀ ℕ => u (Sum.inl i)) heq
                by_cases hik : i = k
                · subst hik; simpa [Poly.biIdx_inl] using hi.symm
                · simpa [Poly.biIdx_inl, hik] using hi.symm
              · rfl
            have hc := Poly.zcoeff_eq_wirt_div (Poly.z k : Poly (Fin n)) α' 0
            rw [hz] at hc
            have hfact_ne : ((midxFact α' : ℂ) * (midxFact (0 : Fin n → ℕ) : ℂ)) ≠ 0 :=
              mul_ne_zero (Nat.cast_ne_zero.mpr (midxFact_pos α').ne')
                (Nat.cast_ne_zero.mpr (midxFact_pos 0).ne')
            exact (div_eq_zero_iff.mp hc.symm).resolve_right hfact_ne
          change wirt α' 0 (fun w : Cn n => w k) 0 / (midxFact α' : ℂ) = 0
          rw [hzero, zero_div]
      rw [hfun_eq]
    exact w4JetComposition_formalBicoeff_eq_zero_of_mem_Aclass (midxAbs α + midxAbs β)
      hg_sm hid_hol rfl (by simpa using hA) formalId hid_tr le_rfl hlt
  -- Step 2: Infinite-multitype case m_n(z₀) = ∞: maximal boundary system, v < n, cStar = ⊤.
  have step2 : ∃ (U₂ : Set (Cn n)) (v : ℕ) (B_init : BoundarySystem n U₂ z₀ (leviRank r z₀) v),
      leviRank r z₀ + 1 ≤ v ∧ v < n ∧ IsOpen U₂ ∧ z₀ ∈ U₂ ∧ U₂ ⊆ U₀ ∧
      B_init.r1 = r ∧ B_init.toBoundaryData.cStar U₂ (leviRank r z₀) v z₀ = ⊤ ∧
      commutatorMultitypeV B_init = multitypePrefix v r z₀ ∧
      multitype r z₀ ⟨v - 1, lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt B_init.hpv) Nat.zero_lt_one) B_init.hvn⟩ < ⊤ ∧
      (∀ i : Fin n, v ≤ i.val → multitype r z₀ i = ⊤) := by
    let p' := leviRank r z₀
    obtain ⟨U₁, -, hU₁_open, hz₀U₁, hU₁U₀, -, U₂, v, B_init, hpv, -, hU₂_open, hz₀U₂, hU₂U₁,
      hBr1, -, hBmax⟩ := initialSystem hdef hz₀ hr₀
    have hpsc₂ : LeviPscNear U₂ B_init.r1 z₀ := by
      rw [hBr1]
      exact leviPscNear_mono hU₂_open hz₀U₂ (hpsc z₀ hz₀ hr₀)
    obtain ⟨h22_C, h22_cStar, h22_max⟩ := thm22 B_init hpsc₂
    have hM_eq : (multitype r z₀).toTuple = commutatorMultitype B_init := by
      simpa [hBr1] using h22_max hBmax
    have hv_lt : v < n := by
      by_contra hv_ge
      have hvn_eq : v = n := le_antisymm B_init.hvn (not_lt.mp hv_ge)
      let n1 : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      have hlt_top : multitype r z₀ n1 < ⊤ := by
        have h1 : (multitype r z₀) n1 = commutatorEntry B_init (n - 1) :=
          congrArg (fun (t : WeightTuple n) => t.get n1) hM_eq
        rw [h1]
        unfold commutatorEntry
        split_ifs with h0 hp hlt
        · exact WithTop.coe_lt_top 1
        · exact WithTop.coe_lt_top 2
        · exact WithTop.coe_lt_top _
        · exfalso; apply hlt; rw [hvn_eq]; exact Nat.sub_lt hn Nat.zero_lt_one
      exact hmn_fin hlt_top
    have hcStar_top : B_init.toBoundaryData.cStar U₂ p' v z₀ = ⊤ := by
      rcases hBmax with hvn_eq | hc
      · exact False.elim (hv_lt.ne hvn_eq)
      · exact hc
    have hmv_lt : multitype r z₀
        ⟨v - 1, lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt B_init.hpv) Nat.zero_lt_one) B_init.hvn⟩ < ⊤ := by
      let v1 : Fin n :=
        ⟨v - 1, lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt B_init.hpv) Nat.zero_lt_one) B_init.hvn⟩
      have h1 : multitype r z₀ v1 = commutatorEntry B_init (v - 1) :=
        congrArg (fun (t : WeightTuple n) => t.get v1) hM_eq
      change multitype r z₀ v1 < ⊤
      rw [h1]
      unfold commutatorEntry
      split_ifs with h0 hp hlt
      · exact WithTop.coe_lt_top 1
      · exact WithTop.coe_lt_top 2
      · exact WithTop.coe_lt_top _
      · exact False.elim (hlt (Nat.sub_lt (Nat.zero_lt_of_lt hpv) Nat.zero_lt_one))
    have htail_top : ∀ i : Fin n, v ≤ i.val → multitype r z₀ i = ⊤ := by
      intro i hi
      have hm_v : multitype r z₀ ⟨v, hv_lt⟩ = ⊤ := by
        rw [← hBr1, h22_cStar hv_lt, hcStar_top]
      exact top_le_iff.mp (hm_v ▸ (multitype r z₀).mono (Fin.mk_le_mk.mpr hi))
    have hC_r : commutatorMultitypeV B_init = multitypePrefix v r z₀ := by
      simpa [hBr1] using h22_C
    exact ⟨U₂, v, B_init, hpv, hv_lt, hU₂_open, hz₀U₂, hU₂U₁.trans hU₁U₀, hBr1, hcStar_top,
      hC_r, hmv_lt, htail_top⟩
  obtain ⟨U₂, v, B_init, hpv, hv_lt, hU₂_open, hz₀U₂, hU₂U₀, hBr1, hcStar_top,
    hBinit_C, hmv_lt, htail_top⟩ := step2
  let p := leviRank r z₀
  have hv_pos : 0 < v := Nat.zero_lt_of_lt hpv
  let π : Weight v := prefixWeight v (multitype r z₀)
  have hπ_fin : π.IsFinite :=
    prefixWeight_isFinite_of_ne_top hv_pos hv_lt.le (ne_of_lt hmv_lt)
  let lastIdx : Fin v := ⟨v - 1, Nat.sub_lt hv_pos Nat.zero_lt_one⟩
  let μ₀ : ℝ := max (π.toRealTuple lastIdx) 3
  have hμ₀_adm : μ₀ ∈ adm π := by
    by_cases hle : π.toRealTuple lastIdx ≤ 3
    · have hmu_eq : μ₀ = ((3 : ℕ) : ℝ) := by simp [μ₀, hle]
      rw [hmu_eq]
      exact natCast_mem_adm_of_last_le hv_pos hπ_fin (N := 3) (by simpa [lastIdx] using hle)
    · have hmu_eq : μ₀ = π.toRealTuple lastIdx := by simp [μ₀, le_of_not_ge hle]
      rw [hmu_eq]
      exact last_mem_adm hv_pos hπ_fin
  let lam : ℕ → ℝ := fun i => (succ π)^[i] μ₀
  have hlam : ∀ i, lam i ∈ adm π := fun i => iterate_succ_mem_adm hπ_fin hμ₀_adm i
  have hlam_succ : ∀ i, lam (i + 1) = succ π (lam i) :=
    fun i => Function.iterate_succ_apply' (succ π) i μ₀
  have hlam0_ge : π.toRealTuple lastIdx ≤ lam 0 := le_max_left _ _
  have h3_lam : ∀ i, 3 ≤ lam i := by
    intro i
    induction i with
    | zero => exact le_max_right _ _
    | succ k ih => exact le_trans ih (le_of_lt (by rw [hlam_succ k]; exact lt_succ hπ_fin (lam k)))
  have hlam_strict : StrictMono lam := strictMono_iterate_succ hπ_fin μ₀
  let Λ : ℕ → Weight n := fun i => extendWeight n π (hlam i)
  have hlow := multitypeLowEntries hdef hz₀ hr₀
  have hΛ_std : ∀ i, IsStandardWeight p (Λ i) := by
    intro i
    refine ⟨extendWeight_isFinite π (hlam i), ⟨fun hn' => ?_, fun j hj1 hjp => ?_⟩, fun j hj => ?_⟩
    · rw [extendWeight_apply_of_lt π (hlam i) ⟨0, hn'⟩ hv_pos,
        prefixWeight_apply_of_lt _ ⟨0, hv_pos⟩ (lt_trans hv_pos hv_lt)]
      exact hlow.2.2.1 hn'
    · have hjv : j.val < v := lt_of_le_of_lt hjp hpv
      rw [extendWeight_apply_of_lt π (hlam i) j hjv,
        prefixWeight_apply_of_lt _ ⟨j.val, hjv⟩ (lt_trans hjv hv_lt)]
      exact hlow.2.2.2.1 j hj1 hjp
    · by_cases hjv : j.val < v
      · have hp2 : p + 2 ≤ n := by omega
        rw [extendWeight_apply_of_lt π (hlam i) j hjv,
          prefixWeight_apply_of_lt _ ⟨j.val, hjv⟩ (lt_trans hjv hv_lt)]
        exact le_trans (hlow.2.2.2.2 hp2) ((multitype r z₀).mono (Fin.mk_le_mk.mpr hj))
      · rw [extendWeight_apply_of_ge π (hlam i) j (not_lt.mp hjv)]
        exact WithTop.coe_le_coe.mpr (h3_lam i)
  have hΛ_gamma : ∀ i, (Λ i).InGammaNV (v + 1) :=
    fun i => ((admProps hv_pos π hπ_fin).2.1 (hlam i) n (Nat.succ_le_of_lt hv_lt)).2
  -- Step 3: Dominating chart ψ from dominating + BoundarySystem.pullback + prop36 -> B₀ ∈ 𝒜(Λ₀).
  have step3 : ∃ (W : Set (Cn n)) (B₀ : BoundarySystem n W 0 p v) (ψ : Cn n → Cn n),
      IsOpen W ∧ (0 : Cn n) ∈ W ∧ DifferentiableOn ℂ ψ W ∧ Function.Bijective (fderiv ℂ ψ 0) ∧
      ψ 0 = z₀ ∧ B₀.r1 = r ∘ ψ ∧ B₀ ∈ AclassSystem W p v (Λ 0) ∧
      commutatorMultitypeV B₀ = (Λ 0).prefixTuple v ∧
      B₀.toBoundaryData.cStar W p v 0 = ⊤ ∧ LeviPscNear W B₀.r1 0 := by
    have hμ₀_le : (μ₀ : WithTop ℝ) ≤ multitype r z₀ ⟨v, hv_lt⟩ := by
      rw [htail_top ⟨v, hv_lt⟩ le_rfl]
      exact le_top
    obtain ⟨-, V, V', χ, ψ, hbi, hz₀V, hχ0, hA₀⟩ :=
      dominating hv_pos hv_lt hdef hz₀ hr₀ hmv_lt hμ₀_adm hμ₀_le
    let W := V' ∩ ψ ⁻¹' U₂
    have hψ0 : ψ 0 = z₀ := hbi.inv_zero_eq hz₀V hχ0
    have h0V' : (0 : Cn n) ∈ V' := hbi.zero_mem_target hz₀V hχ0
    have h0W : (0 : Cn n) ∈ W := ⟨h0V', by change ψ 0 ∈ U₂; rwa [hψ0]⟩
    have hBi_ψ : IsBiholomorphOn ψ W (V ∩ U₂) := isBiholomorphOn_of_sub hbi hU₂_open
    have hW_open : IsOpen W := hBi_ψ.isOpen_source
    have hψ_hol : DifferentiableOn ℂ ψ W := hBi_ψ.differentiableOn
    have hψ_bij : Function.Bijective (fderiv ℂ ψ 0) :=
      isBiholomorphismOn_fderiv_bijective hbi hz₀V hχ0
    let B_init_sub : BoundarySystem n (V ∩ U₂) z₀ p v :=
      { toBoundaryData := B_init.toBoundaryData
        hn := B_init.hn
        hpv := B_init.hpv
        hvn := B_init.hvn
        hz₀ := ⟨hz₀V, hz₀U₂⟩
        r1_def := B_init.r1_def.mono (hbi.isOpen_source.inter hU₂_open) Set.inter_subset_right
        r1_zero := B_init.r1_zero
        rank_eq := B_init.rank_eq
        rk_smooth := fun k hk1 hkv => (B_init.rk_smooth k hk1 hkv).mono Set.inter_subset_right
        Lj_smooth := fun j hj1 hjv => (B_init.Lj_smooth j hj1 hjv).mono Set.inter_subset_right
        ck_pos := B_init.ck_pos
        bs1_tang := fun j hj1 hjp w hw => B_init.bs1_tang j hj1 hjp w hw.2
        bs1_inv := B_init.bs1_inv
        bs2_a := fun k hk1 hkv => (B_init.bs2_a k hk1 hkv).mono Set.inter_subset_right
        bs2_b := B_init.bs2_b
        bs2_c := fun k hk1 hkv => by
          rw [cStar_eq_of_subset B_init.toBoundaryData p k.val
            (hbi.isOpen_source.inter hU₂_open) ⟨hz₀V, hz₀U₂⟩ Set.inter_subset_right]
          exact B_init.bs2_c k hk1 hkv
        bs2_d := fun k hk1 hkv w hw => B_init.bs2_d k hk1 hkv w hw.2
        bs2_e := B_init.bs2_e }
    obtain ⟨-, -, B₀, hB₀_data, -, hB₀_cStar_fn⟩ :=
      BoundarySystem.pullback B_init_sub hBi_ψ h0W hψ0
    have hB₀_r1 : B₀.r1 = r ∘ ψ := by
      have hr_eq := congrFun (congrArg BoundaryData.r hB₀_data) ⟨0, B₀.hn⟩
      change B₀.r1 = B_init.r1 ∘ ψ at hr_eq
      rw [hr_eq, hBr1]
    have hB₀_cStar : B₀.toBoundaryData.cStar W p v 0 = ⊤ := by
      rw [hB₀_cStar_fn hv_lt]
      change B_init.toBoundaryData.cStar (V ∩ U₂) p v z₀ = ⊤
      rw [cStar_eq_of_subset B_init.toBoundaryData p v
        (hbi.isOpen_source.inter hU₂_open) ⟨hz₀V, hz₀U₂⟩ Set.inter_subset_right]
      exact hcStar_top
    have hB₀_C : commutatorMultitypeV B₀ = (Λ 0).prefixTuple v := by
      have hc : B₀.c = B_init.c :=
        (congrArg BoundaryData.c hB₀_data).trans (BoundaryData.pullback_c ψ B_init_sub.toBoundaryData)
      have hC_eq := (commutatorMultitypeV_eq_of_c_eq hc).trans hBinit_C
      rw [hC_eq]
      apply WeightTuple.ext
      intro m
      rw [Weight.prefixTuple_get_of_lt (Λ 0) m (lt_trans m.isLt hv_lt),
        extendWeight_apply_of_lt π (hlam 0) ⟨m.val, lt_trans m.isLt hv_lt⟩ m.isLt,
        prefixWeight_apply_of_lt (multitype r z₀) m (lt_trans m.isLt hv_lt)]
      rw [multitypePrefix, Weight.prefixTuple_get_of_lt (multitype r z₀) m (lt_trans m.isLt hv_lt)]
    have hB₀_psc : LeviPscNear W B₀.r1 0 := by
      have hr_sub : B_init_sub.r1 = r := hBr1
      have hpsc_sub : LeviPscNear (V ∩ U₂) B_init_sub.r1 z₀ := by
        rw [hr_sub]
        exact leviPscNear_mono (hbi.isOpen_source.inter hU₂_open) ⟨hz₀V, hz₀U₂⟩ (hpsc z₀ hz₀ hr₀)
      have heq_r1 : B₀.r1 = B_init_sub.r1 ∘ ψ := by rw [hr_sub, hB₀_r1]
      rw [heq_r1]
      exact leviPscNear_pullback hBi_ψ h0W hψ0 B_init_sub.r1_def.smooth hpsc_sub
    have hhypW0 : HypW p (Λ 0) :=
      HypW.of_hasBaseWeights (le_trans hpv hv_lt.le) (hΛ_std 0).hasBaseWeights
        (fun _ hj => (hΛ_std 0).three_le hj)
    have hr1_mem0_one : cplx B₀.r1 ∈ Aclass (Λ 0).recip 1 := by
      have hfun : cplx B₀.r1 = fun w => cplx r (ψ w) := by
        funext w; rw [hB₀_r1]; rfl
      rw [hfun]
      exact hA₀
    have hr1_mem0 : cplx B₀.r1 ∈ Aclass (Λ 0).recip ((Λ 0).recip ⟨0, B₀.hn⟩) := by
      have hrecip0 : (Λ 0).recip ⟨0, B₀.hn⟩ = 1 := by
        rw [Weight.recip_apply, (hΛ_std 0).hasBaseWeights.1 B₀.hn, wtRecip_one]
      rwa [hrecip0]
    have hB₀_A : B₀ ∈ AclassSystem W p v (Λ 0) :=
      ⟨(hΛ_std 0).hasBaseWeights, hr1_mem0, (prop36 (Λ 0) B₀ hhypW0 hr1_mem0_one hB₀_C).1⟩
    exact ⟨W, B₀, ψ, hW_open, h0W, hψ_hol, hψ_bij, hψ0, hB₀_r1, hB₀_A, hB₀_C, hB₀_cStar, hB₀_psc⟩
  obtain ⟨W, B₀, ψ, hW_open, h0W, hψ_hol, hψ_bij, hψ0, hB₀_r1, hB₀_A, hB₀_C, hB₀_cStar, hB₀_psc⟩ :=
    step3
  -- Step 4: Recursive construction of StageData sequence (d_seq i) for all i : ℕ.
  let r₀ : Cn n → ℝ := fun w => r (z₀ + w)
  let Ψ₀ : Cn n → Cn n := fun w => ψ w - z₀
  have hΨ₀_hol : DifferentiableOn ℂ Ψ₀ W := hψ_hol.sub (differentiableOn_const z₀)
  have hΨ₀_bij : Function.Bijective (fderiv ℂ Ψ₀ 0) := by
    rw [fderiv_sub_const_zero_eq ψ z₀]; exact hψ_bij
  have hΨ₀_zero : Ψ₀ 0 = 0 := sub_eq_zero.mpr hψ0
  have hB₀_r0 : B₀.r1 = r₀ ∘ Ψ₀ := by
    funext w
    rw [hB₀_r1]
    simp [r₀, Ψ₀]
  have hd0_ex := stage_zero hpv hv_lt Λ hΛ_std hΛ_gamma B₀ hW_open h0W hB₀_A hB₀_C hB₀_cStar
    hB₀_psc Ψ₀ hΨ₀_hol hΨ₀_bij hΨ₀_zero r₀ hB₀_r0
  let stepFn : ∀ i : ℕ, { d : StageData n p v // StageProp hv_lt Λ r₀ i d } →
      { d' : StageData n p v // StageProp hv_lt Λ r₀ (i + 1) d' } :=
    fun i p =>
      let hex := stage_succ hpv hv_lt π hπ_fin lam hlam hlam_succ hlam0_ge Λ (fun _ => rfl)
        hΛ_std hΛ_gamma r₀ i p.1 p.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  let d_seq : ∀ i : ℕ, { d : StageData n p v // StageProp hv_lt Λ r₀ i d } :=
    Nat.rec ⟨Classical.choose hd0_ex, (Classical.choose_spec hd0_ex).2⟩ stepFn
  have hd_succ_ψ : ∀ i : ℕ, (d_seq (i + 1)).1.Ψ = (d_seq i).1.Ψ ∘ (d_seq i).1.Φ := by
    intro i
    change (Classical.choose (stage_succ hpv hv_lt π hπ_fin lam hlam hlam_succ hlam0_ge
      Λ (fun _ => rfl) hΛ_std hΛ_gamma r₀ i (d_seq i).1 (d_seq i).2)).Ψ = _
    exact (Classical.choose_spec (stage_succ hpv hv_lt π hπ_fin lam hlam hlam_succ hlam0_ge
      Λ (fun _ => rfl) hΛ_std hΛ_gamma r₀ i (d_seq i).1 (d_seq i).2)).1
  -- Step 5 & 6: Order-of-vanishing bound N i and formal-jet agreement along Ψ^i.
  let S : ℕ → FormalHolMap n := fun i => formalHolSeries (d_seq i).1.Ψ 0
  have hS0 : ∀ i k, MvPowerSeries.constantCoeff (S i k) = 0 :=
    fun i k => constantCoeff_formalHolSeries_eq_zero (d_seq i).2.hΨ_zero k
  let Nseq : ℕ → ℕ := fun i => max 1 (Nat.ceil (lam i * headGapMin π) - 1)
  have hNseq_mono : Monotone Nseq := by
    intro i j hij
    apply max_le_max_left 1
    apply Nat.sub_le_sub_right
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_right (hlam_strict.monotone hij) (headGapMin_pos π).le
  have hstep_trunc : ∀ i : ℕ, 1 ≤ i → ∀ k : Fin n,
      (S (i + 1) k).truncTotal (Nseq i + 1) = (S i k).truncTotal (Nseq i + 1) := by
    intro i hi1 k
    have hlam_gt : π.toRealTuple lastIdx < lam i := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi1) with ⟨m, rfl⟩
      have hle_m : ∀ j : ℕ, π.toRealTuple lastIdx ≤ lam j :=
        Nat.rec hlam0_ge fun a ih =>
          le_trans ih (le_of_lt (by rw [hlam_succ a]; exact lt_succ hπ_fin (lam a)))
      exact lt_of_le_of_lt (hle_m m) (by rw [hlam_succ m]; exact lt_succ hπ_fin (lam m))
    have hshift := (d_seq i).2.htail_shift hi1
    have hΨ_hol : HolomorphicNear (d_seq i).1.Ψ 0 :=
      ⟨(d_seq i).1.U, (d_seq i).2.hU_open, (d_seq i).2.h0U, (d_seq i).2.hΨ_hol⟩
    change (formalHolSeries (d_seq (i + 1)).1.Ψ 0 k).truncTotal (Nseq i + 1) =
      (formalHolSeries (d_seq i).1.Ψ 0 k).truncTotal (Nseq i + 1)
    rw [hd_succ_ψ i]
    exact truncTotal_formalHolSeries_kmap_eq hv_pos hv_lt π hπ_fin (hlam i) hlam_gt
      (d_seq i).2.hΦ_K hshift.1 hshift.2 hΨ_hol (d_seq i).2.hΨ_zero (Nseq i) le_rfl k
  have htail_trunc : ∀ {i₀ i : ℕ}, 1 ≤ i₀ → i₀ ≤ i → ∀ k : Fin n,
      (S i k).truncTotal (Nseq i₀ + 1) = (S i₀ k).truncTotal (Nseq i₀ + 1) := by
    intro i₀ i hi₀ hii₀ k
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hii₀
    induction m with
    | zero => simp
    | succ m ih =>
      have hge1 : 1 ≤ i₀ + m := le_trans hi₀ (Nat.le_add_right i₀ m)
      have hstep := hstep_trunc (i₀ + m) hge1 k
      have hle : Nseq i₀ + 1 ≤ Nseq (i₀ + m) + 1 :=
        Nat.add_le_add_right (hNseq_mono (Nat.le_add_right i₀ m)) 1
      have hstep' := truncTotal_eq_of_le hle hstep
      rw [← Nat.add_assoc, hstep', ih (Nat.le_add_right i₀ m)]
  -- Step 7: Formal limit Ψhat_inf and formal inverse Φhat_inf.
  have hstab : ∀ M : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ k : Fin n,
      MvPowerSeries.truncTotal (M + 1) (S i k) = MvPowerSeries.truncTotal (M + 1) (S i₀ k) := by
    intro M
    obtain ⟨m, hm⟩ := exists_iterate_succ_gt hπ_fin μ₀ ((M + 2 : ℝ) / headGapMin π)
    let i₀ := max 1 m
    refine ⟨i₀, fun i hii k => ?_⟩
    have hm_le : lam m ≤ lam i₀ := hlam_strict.monotone (le_max_right 1 m)
    have hlam_gt : (M + 2 : ℝ) / headGapMin π < lam i₀ := lt_of_lt_of_le hm hm_le
    have hmul : (M + 2 : ℝ) < lam i₀ * headGapMin π := (div_lt_iff₀ (headGapMin_pos π)).mp hlam_gt
    have hceil : M + 2 ≤ Nat.ceil (lam i₀ * headGapMin π) := by
      have h1 : (M + 1 : ℕ) < Nat.ceil (lam i₀ * headGapMin π) :=
        Nat.lt_ceil.mpr (by push_cast; linarith)
      omega
    have hMN : M + 1 ≤ Nseq i₀ + 1 := by
      have : M + 1 ≤ Nat.ceil (lam i₀ * headGapMin π) - 1 := by omega
      exact Nat.add_le_add_right (le_trans (by omega : M ≤ Nat.ceil (lam i₀ * headGapMin π) - 1)
        (le_max_right 1 _)) 1
    exact truncTotal_eq_of_le hMN (htail_trunc (le_max_left 1 m) hii k)
  let Ψhat_inf : FormalHolMap n := formalHolMapLimit S hstab
  have hΨhat_inf0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat_inf k) = 0 :=
    constantCoeff_formalHolMapLimit S hstab hS0
  have hlin_eq : formalLinearPart Ψhat_inf = formalLinearPart (S 1) := by
    refine formalLinearPart_formalHolMapLimit_eq S hstab ?_
    intro i hi k
    have hle : 2 ≤ Nseq 1 + 1 := Nat.add_le_add_right (le_max_left 1 _) 1
    exact truncTotal_eq_of_le hle (htail_trunc le_rfl hi k)
  have hΨhat_inf_unit : IsUnit (formalLinearPart Ψhat_inf) := by
    rw [hlin_eq]
    dsimp only [S]
    rw [formalLinearPart_formalHolSeries,
      ← bijective_fderiv_complex_iff_isUnit_holJacMatrix
        ((d_seq 1).2.hΨ_hol.differentiableAt ((d_seq 1).2.hU_open.mem_nhds (d_seq 1).2.h0U))]
    exact (d_seq 1).2.hΨ_bij
  obtain ⟨Φhat_inf, hbi_inf, -⟩ :=
    w4FormalInverse_isFormalBiholomorphism Ψhat_inf hΨhat_inf0 hΨhat_inf_unit
  -- Step 8 & 9: Every coefficient with (multitype r z₀).monomWt α β < 1 vanishes under Ψhat_inf.
  refine ⟨fun hn' hmn => False.elim (hmn_fin hmn), Φhat_inf, Ψhat_inf, hbi_inf, fun α β hlt => ?_⟩
  let a : ℝ := ∑ m : Fin v,
    ((α ⟨m.val, lt_trans m.isLt hv_lt⟩ : ℝ) + (β ⟨m.val, lt_trans m.isLt hv_lt⟩ : ℝ)) * π.recip m
  have ha_eq : a = (multitype r z₀).monomWt α β := by
    change _ = Catlin.wt (multitype r z₀).recip α β
    unfold Catlin.wt
    have hsplit : (∑ i : Fin n, ((α i : ℝ) + (β i : ℝ)) * (multitype r z₀).recip i) =
        ∑ j : Fin (v + (n - v)),
          ((α (Fin.cast (Nat.add_sub_of_le hv_lt.le) j) : ℝ) +
           (β (Fin.cast (Nat.add_sub_of_le hv_lt.le) j) : ℝ)) *
            (multitype r z₀).recip (Fin.cast (Nat.add_sub_of_le hv_lt.le) j) := by
      refine Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_of_le hv_lt.le)).symm.toEquiv _ _
        fun i => ?_
      simp
    rw [hsplit, Fin.sum_univ_add]
    have hhead : ∑ m : Fin v,
        ((α (Fin.cast (Nat.add_sub_of_le hv_lt.le) (Fin.castAdd (n - v) m)) : ℝ) +
         (β (Fin.cast (Nat.add_sub_of_le hv_lt.le) (Fin.castAdd (n - v) m)) : ℝ)) *
          (multitype r z₀).recip (Fin.cast (Nat.add_sub_of_le hv_lt.le) (Fin.castAdd (n - v) m)) = a := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hid : Fin.cast (Nat.add_sub_of_le hv_lt.le) (Fin.castAdd (n - v) m) =
          ⟨m.val, lt_trans m.isLt hv_lt⟩ := Fin.ext rfl
      rw [hid, Weight.recip_apply, Weight.recip_apply,
        prefixWeight_apply_of_lt (multitype r z₀) m (lt_trans m.isLt hv_lt)]
    have htail0 : ∑ k : Fin (n - v),
        ((α (Fin.cast (Nat.add_sub_of_le hv_lt.le) (Fin.natAdd v k)) : ℝ) +
         (β (Fin.cast (Nat.add_sub_of_le hv_lt.le) (Fin.natAdd v k)) : ℝ)) *
          (multitype r z₀).recip (Fin.cast (Nat.add_sub_of_le hv_lt.le) (Fin.natAdd v k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hge : v ≤ (Fin.cast (Nat.add_sub_of_le hv_lt.le) (Fin.natAdd v k)).val := by
        simp [Fin.natAdd]
      rw [Weight.recip_apply, htail_top _ hge, wtRecip_top, mul_zero]
    rw [hhead, htail0, add_zero]
  rw [← ha_eq] at hlt
  have h1a_pos : 0 < 1 - a := by linarith
  let Bnd : ℝ := max ((tailDeg v α β : ℝ) / (1 - a))
    ((midxAbs α + midxAbs β + 2 : ℝ) / headGapMin π)
  obtain ⟨m, hm⟩ := exists_iterate_succ_gt hπ_fin μ₀ Bnd
  let i₀ := max 1 m
  have hi₀_1 : 1 ≤ i₀ := le_max_left 1 m
  have hlam_gt_Bnd : Bnd < lam i₀ := lt_of_lt_of_le hm (hlam_strict.monotone (le_max_right 1 m))
  have hwt_lt : wt (Λ i₀).recip α β < 1 := by
    rw [wt_extendWeight_eq_add_tailDeg π (hlam i₀) hv_lt.le α β]
    simp only [Nat.cast_add]
    have ha_rw : ∑ i : Fin v,
        ((α ⟨i.val, lt_of_lt_of_le i.isLt hv_lt.le⟩ : ℝ) +
          (β ⟨i.val, lt_of_lt_of_le i.isLt hv_lt.le⟩ : ℝ)) * π.recip i = a := rfl
    rw [ha_rw]
    have h1 : (tailDeg v α β : ℝ) / (1 - a) < lam i₀ := lt_of_le_of_lt (le_max_left _ _) hlam_gt_Bnd
    have hlam_pos : 0 < lam i₀ := pos_of_mem_adm (hlam i₀)
    have hmul : (tailDeg v α β : ℝ) < lam i₀ * (1 - a) := (div_lt_iff₀ h1a_pos).mp h1
    have h2 : (tailDeg v α β : ℝ) * (lam i₀)⁻¹ < 1 - a := by
      rw [mul_inv_lt_iff₀ hlam_pos]
      linarith
    linarith
  have htr_agree : ∀ k : Fin n,
      (Ψhat_inf k).truncTotal (midxAbs α + midxAbs β + 1) =
        (S i₀ k).truncTotal (midxAbs α + midxAbs β + 1) := by
    intro k
    have h2 : ((midxAbs α + midxAbs β + 2 : ℝ) / headGapMin π) < lam i₀ :=
      lt_of_le_of_lt (le_max_right _ _) hlam_gt_Bnd
    have hmul : (midxAbs α + midxAbs β + 2 : ℝ) < lam i₀ * headGapMin π :=
      (div_lt_iff₀ (headGapMin_pos π)).mp h2
    have hceil : midxAbs α + midxAbs β + 2 ≤ Nat.ceil (lam i₀ * headGapMin π) := by
      have hltc : midxAbs α + midxAbs β + 1 < Nat.ceil (lam i₀ * headGapMin π) :=
        Nat.lt_ceil.mpr (by push_cast; linarith)
      omega
    have hMN : midxAbs α + midxAbs β + 1 ≤ Nseq i₀ + 1 := by
      have : midxAbs α + midxAbs β + 1 ≤ Nat.ceil (lam i₀ * headGapMin π) - 1 := by omega
      exact Nat.add_le_add_right
        (le_trans (by omega : midxAbs α + midxAbs β ≤ Nat.ceil (lam i₀ * headGapMin π) - 1)
          (le_max_right 1 _)) 1
    exact truncTotal_eq_of_le hMN
      (truncTotal_formalHolMapLimit_eq S hstab (fun i hii k' => htail_trunc hi₀_1 hii k') k)
  have hpb_eq : formalPullback (cplx r) z₀ Ψhat_inf = formalPullback (cplx r₀) 0 Ψhat_inf := by
    unfold formalPullback formalTaylorSeries
    have hser := formalWirtingerSeries_comp_add_left (cplx r) z₀
    have hr0_eq : (fun x : Cn n => cplx r (z₀ + x)) = cplx r₀ := rfl
    rw [hr0_eq] at hser
    change MvPowerSeries.subst (formalPairSubst Ψhat_inf) (formalWirtingerSeries (cplx r) z₀) =
      MvPowerSeries.subst (formalPairSubst Ψhat_inf) (formalWirtingerSeries (cplx r₀) 0)
    rw [← hser]
  rw [hpb_eq]
  have hr₀_sm : SmoothNear (cplx r₀) 0 := smoothNear_comp_add_left hsmooth.cplx
  have hΨi₀_hol : HolomorphicNear (d_seq i₀).1.Ψ 0 :=
    ⟨(d_seq i₀).1.U, (d_seq i₀).2.hU_open, (d_seq i₀).2.h0U, (d_seq i₀).2.hΨ_hol⟩
  have hA_i₀ : ((cplx r₀) ∘ (d_seq i₀).1.Ψ) ∈ Aclass (Λ i₀).recip 1 := by
    have hfun : (cplx r₀) ∘ (d_seq i₀).1.Ψ = cplx (d_seq i₀).1.B.r1 := by
      funext w
      change cplx r₀ ((d_seq i₀).1.Ψ w) = cplx (d_seq i₀).1.B.r1 w
      rw [(d_seq i₀).2.hB_r1_eq]
      rfl
    rw [hfun]
    have hrecip0 : (Λ i₀).recip ⟨0, (d_seq i₀).1.B.hn⟩ = 1 := by
      rw [Weight.recip_apply, (hΛ_std i₀).hasBaseWeights.1 (d_seq i₀).1.B.hn, wtRecip_one]
    have h0 := (d_seq i₀).2.hB_A.2.1
    change cplx (d_seq i₀).1.B.r1 ∈ Aclass (Λ i₀).recip ((Λ i₀).recip ⟨0, (d_seq i₀).1.B.hn⟩) at h0
    rwa [hrecip0] at h0
  exact w4JetComposition_formalBicoeff_eq_zero_of_mem_Aclass (midxAbs α + midxAbs β)
    hr₀_sm hΨi₀_hol (d_seq i₀).2.hΨ_zero hA_i₀ Ψhat_inf htr_agree le_rfl hwt_lt

end Catlin.C84.W4
