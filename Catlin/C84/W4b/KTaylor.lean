import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W4b.Hcalculus
import Catlin.Cited.Taylor

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem smoothNear_comp_kmap {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps μ) {f : Cn n → ℂ} (hf : SmoothNear f 0) :
    SmoothNear (f ∘ Φ) 0 := by
  obtain ⟨U, hU_open, h0U, hfU⟩ := hf
  have hΦ_smooth : ContDiff ℝ ∞ Φ := Kmaps.contDiff hΦ
  have hΦ0 : Φ 0 = 0 := Kmaps.map_zero hμ hΦ
  refine ⟨Φ ⁻¹' U, hU_open.preimage hΦ_smooth.continuous, ?_, ?_⟩
  · simp [hΦ0, h0U]
  · exact hfU.comp hΦ_smooth.contDiffOn fun _ hz => hz

private theorem toFn_smul {n : ℕ} (c : ℂ) (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (c • p) z = c * Poly.toFn p z := by
  change MvPolynomial.eval _ (c • p) = c * MvPolynomial.eval _ p
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

private theorem hclassFn_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (0 : Cn n → ℂ) ∈ HclassFn μ t :=
  ⟨0, zero_mem_Hclass μ t, by funext z; simp [Poly.toFn, Poly.zeval]⟩

private theorem hclassFn_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (hg : g ∈ HclassFn μ t) :
    f + g ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨p + q, Hclass.add hp hq, ?_⟩
  funext z
  exact (Poly.zeval_add p q (fun j => z j)).symm

private theorem hclassFn_smul {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} (c : ℂ) {f : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) :
    (fun z => c * f z) ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨c • p, Hclass.smul c hp, ?_⟩
  funext z
  exact (toFn_smul c p z).symm

private theorem hclassFn_sum {n : ℕ} {ι : Type*} {μ : Fin n → ℝ} {t : ℝ}
    (S : Finset ι) {g : ι → Cn n → ℂ} (hg : ∀ i ∈ S, g i ∈ HclassFn μ t) :
    (fun z => ∑ i ∈ S, g i z) ∈ HclassFn μ t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun z : Cn n => ∑ i ∈ (∅ : Finset ι), g i z) = 0 := by
      funext z; simp
    rw [h0]
    exact hclassFn_zero μ t
  | insert a S ha ih =>
    have hfn : (fun z => ∑ i ∈ insert a S, g i z) =
        g a + fun z => ∑ i ∈ S, g i z := by
      funext z
      exact Finset.sum_insert ha
    rw [hfn]
    exact hclassFn_add (hg a (Finset.mem_insert_self a S))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem hclassFn_one {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite) :
    (fun _ : Cn n => (1 : ℂ)) ∈ HclassFn Λ.recip 0 := by
  rw [(Hcalculus Λ hfin).1.2.2.2]
  exact ⟨1, rfl⟩

private theorem hclassFn_mul {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite) {s t : ℝ}
    {f g : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip s) (hg : g ∈ HclassFn Λ.recip t) :
    f * g ∈ HclassFn Λ.recip (s + t) :=
  ((Hcalculus Λ hfin).2.1.1 s t).2 f hf g hg

private theorem hclassFn_conj {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite) {t : ℝ}
    {f : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip t) :
    (fun z => conj (f z)) ∈ HclassFn Λ.recip t := by
  rw [← ((Hcalculus Λ hfin).2.1.2 t).2]
  exact ⟨f, hf, rfl⟩

private theorem hclassFn_pow {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite) {s : ℝ}
    {g : Cn n → ℂ} (hg : g ∈ HclassFn Λ.recip s) (m : ℕ) :
    (fun z => g z ^ m) ∈ HclassFn Λ.recip ((m : ℝ) * s) := by
  induction m with
  | zero =>
    simpa using hclassFn_one Λ hfin
  | succ m ih =>
    have hm : (fun z => g z ^ (m + 1)) = (fun z => g z ^ m) * g := by
      funext z
      exact pow_succ (g z) m
    have hwt : ((m + 1 : ℕ) : ℝ) * s = (m : ℝ) * s + s := by push_cast; ring
    rw [hm, hwt]
    exact hclassFn_mul Λ hfin ih hg

private theorem hclassFn_prod {n : ℕ} {ι : Type*} (Λ : Weight n) (hfin : Λ.IsFinite)
    (S : Finset ι) {w : ι → ℝ} {g : ι → Cn n → ℂ}
    (hg : ∀ i ∈ S, g i ∈ HclassFn Λ.recip (w i)) :
    (fun z => ∏ i ∈ S, g i z) ∈ HclassFn Λ.recip (∑ i ∈ S, w i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hclassFn_one Λ hfin
  | insert a S ha ih =>
    have hfn : (fun z => ∏ i ∈ insert a S, g i z) =
        g a * fun z => ∏ i ∈ S, g i z := by
      funext z
      exact Finset.prod_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact hclassFn_mul Λ hfin (hg a (Finset.mem_insert_self a S))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem zcoeff_pi_toFn {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    (p : Poly (Fin n)) (s : ℝ) (α β : Fin n → ℕ) :
    Poly.zcoeff (C84.pi μ s (Poly.toFn p)) α β =
      if wt μ α β = s then Poly.zcoeff p α β else 0 := by
  rw [zcoeff_pi hμ, ← Poly.zcoeff_eq_wirt_div]

private theorem eq_pi_toFn_of_mem_Hclass {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    {t : ℝ} {p : Poly (Fin n)} (hp : p ∈ Hclass μ t) :
    p = C84.pi μ t (Poly.toFn p) := by
  apply Poly.ext_coeff
  intro α β
  rw [zcoeff_pi_toFn hμ]
  by_cases hwt : wt μ α β = t
  · simp [hwt]
  · simp only [hwt, ↓reduceIte]
    by_contra hne
    exact hwt (mem_Hclass_iff.mp hp α β hne)

private theorem pi_eq_sum_of_nonneg {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    {s : ℝ} (hs : 0 ≤ s) (f : Cn n → ℂ) :
    C84.pi μ s f =
      ∑ ab ∈ (piSupportBox μ s).filter (fun ab => wt μ ab.1 ab.2 = s),
        (wirt ab.1 ab.2 f 0 / ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))) •
          Poly.zmono ab.1 ab.2 := by
  have hcond : (∀ i : Fin n, 0 < μ i) ∧ 0 ≤ s := ⟨hμ, hs⟩
  unfold C84.pi
  simp [hcond]

private theorem zcoeff_sum {n : ℕ} {ι : Type*} (S : Finset ι) (q : ι → Poly (Fin n))
    (α β : Fin n → ℕ) :
    Poly.zcoeff (∑ s ∈ S, q s) α β = ∑ s ∈ S, Poly.zcoeff (q s) α β := by
  unfold Poly.zcoeff
  exact MvPolynomial.coeff_sum S q (Poly.biIdx α β)

private theorem toFn_sum {n : ℕ} {ι : Type*} (S : Finset ι) (q : ι → Poly (Fin n)) (z : Cn n) :
    Poly.toFn (∑ s ∈ S, q s) z = ∑ s ∈ S, Poly.toFn (q s) z := by
  unfold Poly.toFn Poly.zeval
  exact map_sum (MvPolynomial.eval _) q S

open Classical in
private theorem pi_toFn_sum_of_mem_Hclass {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    (S : Finset ℝ) {Q : ℝ → Poly (Fin n)} (hQ : ∀ s', Q s' ∈ Hclass μ s') (s : ℝ) :
    C84.pi μ s (Poly.toFn (∑ s' ∈ S, Q s')) = if s ∈ S then Q s else 0 := by
  apply Poly.ext_coeff
  intro α β
  rw [zcoeff_pi_toFn hμ, zcoeff_sum]
  by_cases hwt : wt μ α β = s
  · simp only [hwt, ↓reduceIte]
    by_cases hs : s ∈ S
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_single s (fun s' _ hs' => ?_) (fun hns => False.elim (hns hs))
      by_contra hne
      exact hs' ((mem_Hclass_iff.mp (hQ s') α β hne).symm.trans hwt)
    · simp only [hs, ↓reduceIte, Poly.zcoeff_zero]
      refine Finset.sum_eq_zero fun s' hs' => ?_
      by_contra hne
      have heq : s' = s := (mem_Hclass_iff.mp (hQ s') α β hne).symm.trans hwt
      exact hs (heq ▸ hs')
  · simp only [hwt, ↓reduceIte]
    by_cases hs : s ∈ S
    · simp only [hs, ↓reduceIte]
      symm
      by_contra hne
      exact hwt (mem_Hclass_iff.mp (hQ s) α β hne)
    · simp [hs]

private noncomputable def lamMaxOf {n : ℕ} (Λ : Weight n) : ℝ :=
  if h : 0 < n then Λ.toRealTuple ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 1

private theorem lamMaxOf_pos {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite) :
    0 < lamMaxOf Λ := by
  unfold lamMaxOf
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    exact lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (hfin _))
  · simp only [hn, ↓reduceDIte]
    exact zero_lt_one

private theorem deg_le_lamMaxOf_mul_wt {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    (α β : Fin n → ℕ) :
    ((midxAbs α + midxAbs β : ℕ) : ℝ) ≤ lamMaxOf Λ * wt Λ.recip α β := by
  have hpos : ∀ i : Fin n, 0 < Λ.recip i := (Weight.isFinite_iff_recip_pos Λ).mp hfin
  have hlhs : ((midxAbs α + midxAbs β : ℕ) : ℝ) =
      ∑ i : Fin n, ((α i : ℝ) + (β i : ℝ)) := by
    simp [midxAbs, Finset.sum_add_distrib]
  have hrhs : lamMaxOf Λ * wt Λ.recip α β =
      ∑ i : Fin n, lamMaxOf Λ * (((α i : ℝ) + (β i : ℝ)) * Λ.recip i) := by
    simp [Catlin.wt, Finset.mul_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : 0 < n := i.pos
  let iMax : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hi_le : i ≤ iMax := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)
  have hlam : lamMaxOf Λ = (Λ.recip iMax)⁻¹ := by
    simp [lamMaxOf, hn, iMax, Weight.toRealTuple]
  have h1 : 1 ≤ lamMaxOf Λ * Λ.recip i := by
    rw [hlam]
    calc (1 : ℝ) = (Λ.recip iMax)⁻¹ * Λ.recip iMax :=
          (inv_mul_cancel₀ (hpos iMax).ne').symm
      _ ≤ (Λ.recip iMax)⁻¹ * Λ.recip i :=
          mul_le_mul_of_nonneg_left (Λ.antitone_recip hi_le) (inv_nonneg.mpr (hpos iMax).le)
  have hnn : 0 ≤ (α i : ℝ) + (β i : ℝ) := by positivity
  calc (α i : ℝ) + (β i : ℝ)
      = ((α i : ℝ) + (β i : ℝ)) * 1 := (mul_one _).symm
    _ ≤ ((α i : ℝ) + (β i : ℝ)) * (lamMaxOf Λ * Λ.recip i) :=
        mul_le_mul_of_nonneg_left h1 hnn
    _ = lamMaxOf Λ * (((α i : ℝ) + (β i : ℝ)) * Λ.recip i) := by ring

/-- [c84:aux:W4-K-taylor] Weighted polynomial automorphisms `Φ ∈ 𝒦(Λ)` commute with weighted Taylor
parts `π_s` and preserve `𝒜(t; Λ)`, `ℋ(t; Λ)`, and smooth germs with `π_s(f) = 0` for `s ≤ s₀`. -/
theorem KTaylor {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps Λ.recip) :
    (∀ (f : Cn n → ℂ), SmoothNear f 0 →
      ∀ s : ℝ, piFn Λ.recip s (f ∘ Φ) = piFn Λ.recip s f ∘ Φ) ∧
    (∀ t : ℝ, ∀ f ∈ Aclass Λ.recip t, (f ∘ Φ) ∈ Aclass Λ.recip t) ∧
    (∀ t : ℝ, ∀ f ∈ HclassFn Λ.recip t, (f ∘ Φ) ∈ HclassFn Λ.recip t) ∧
    (∀ (s₀ : ℝ) (f : Cn n → ℂ), SmoothNear f 0 →
      (∀ s : ℝ, s ≤ s₀ → C84.pi Λ.recip s f = 0) →
      SmoothNear (f ∘ Φ) 0 ∧ ∀ s : ℝ, s ≤ s₀ → C84.pi Λ.recip s (f ∘ Φ) = 0) := by
  have hpos : ∀ i : Fin n, 0 < Λ.recip i := (Weight.isFinite_iff_recip_pos Λ).mp hfin
  -- Step 1: Monomials z^α z̄^β of weight s satisfy (z^α z̄^β) ∘ Φ ∈ HclassFn(s; Λ), so Φ* preserves HclassFn(s; Λ)
  have step1 : ∀ s : ℝ, ∀ g ∈ HclassFn Λ.recip s, (g ∘ Φ) ∈ HclassFn Λ.recip s := by
    have hΦ_mem : ∀ k : Fin n, (fun w => Φ w k) ∈ HclassFn Λ.recip (Λ.recip k) := by
      intro k
      obtain ⟨p, hp, _, hp_fn⟩ := hΦ.1 k
      exact ⟨p, hp, hp_fn⟩
    have hmono : ∀ α β : Fin n → ℕ,
        (Poly.toFn (Poly.zmono α β) ∘ Φ) ∈ HclassFn Λ.recip (wt Λ.recip α β) := by
      intro α β
      have h1 : (fun w => ∏ k : Fin n, (Φ w k) ^ α k) ∈
          HclassFn Λ.recip (∑ k : Fin n, (α k : ℝ) * Λ.recip k) :=
        hclassFn_prod Λ hfin Finset.univ fun k _ => hclassFn_pow Λ hfin (hΦ_mem k) (α k)
      have h2 : (fun w => ∏ k : Fin n, conj (Φ w k) ^ β k) ∈
          HclassFn Λ.recip (∑ k : Fin n, (β k : ℝ) * Λ.recip k) :=
        hclassFn_prod Λ hfin Finset.univ fun k _ =>
          hclassFn_pow Λ hfin (hclassFn_conj Λ hfin (hΦ_mem k)) (β k)
      have hmul := hclassFn_mul Λ hfin h1 h2
      have hwt : (∑ k : Fin n, (α k : ℝ) * Λ.recip k) +
          (∑ k : Fin n, (β k : ℝ) * Λ.recip k) = wt Λ.recip α β := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hfn : ((fun w => ∏ k : Fin n, (Φ w k) ^ α k) *
          fun w => ∏ k : Fin n, conj (Φ w k) ^ β k) =
          Poly.toFn (Poly.zmono α β) ∘ Φ := by
        funext w
        exact (Poly.zeval_mono α β (fun k => Φ w k)).symm
      rwa [hwt, hfn] at hmul
    intro s g hg
    by_cases hs : 0 ≤ s
    · classical
      obtain ⟨p, hp, rfl⟩ := hg
      have hp_eq : p =
          ∑ ab ∈ (piSupportBox Λ.recip s).filter (fun ab => wt Λ.recip ab.1 ab.2 = s),
            (wirt ab.1 ab.2 (Poly.toFn p) 0 /
              ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))) •
              Poly.zmono ab.1 ab.2 :=
        (eq_pi_toFn_of_mem_Hclass hpos hp).trans (pi_eq_sum_of_nonneg hpos hs (Poly.toFn p))
      have hfn : Poly.toFn p ∘ Φ =
          fun w => ∑ ab ∈ (piSupportBox Λ.recip s).filter (fun ab => wt Λ.recip ab.1 ab.2 = s),
            (wirt ab.1 ab.2 (Poly.toFn p) 0 /
              ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))) *
              (Poly.toFn (Poly.zmono ab.1 ab.2) ∘ Φ) w := by
        funext w
        change Poly.toFn p (Φ w) = _
        conv_lhs => rw [hp_eq]
        rw [toFn_sum]
        refine Finset.sum_congr rfl fun ab _ => ?_
        exact toFn_smul _ _ (Φ w)
      rw [hfn]
      refine hclassFn_sum _ fun ab hab => ?_
      have hwt_ab : wt Λ.recip ab.1 ab.2 = s := (Finset.mem_filter.mp hab).2
      refine hclassFn_smul _ ?_
      rw [← hwt_ab]
      exact hmono ab.1 ab.2
    · have hH0 : HclassFn Λ.recip s = {0} := ((Hcalculus Λ hfin).1.2.1 s (lt_of_not_ge hs)).2
      rw [hH0, Set.mem_singleton_iff] at hg
      subst hg
      have h0 : ((0 : Cn n → ℂ) ∘ Φ) = 0 := rfl
      rw [h0]
      exact hclassFn_zero Λ.recip s
  -- Step 2: For D ≥ s * λ_max, every monomial of weight ≤ s has degree ≤ D, so π_{s'}(g) = π_{s'}(T_D g) for s' ≤ s
  have step2 : ∀ (s : ℝ) (D : ℕ), s * lamMaxOf Λ ≤ (D : ℝ) →
      (∀ α β : Fin n → ℕ, wt Λ.recip α β ≤ s → midxAbs α + midxAbs β ≤ D) ∧
      (∀ (g : Cn n → ℂ) (s' : ℝ), s' ≤ s →
        C84.pi Λ.recip s' g =
          C84.pi Λ.recip s' (Poly.toFn (Catlin.Standard.Calculus.wirtTaylorPoly D g 0))) := by
    intro s D hD
    have hdeg : ∀ α β : Fin n → ℕ, wt Λ.recip α β ≤ s → midxAbs α + midxAbs β ≤ D := by
      intro α β hwt
      have hle_real : ((midxAbs α + midxAbs β : ℕ) : ℝ) ≤ (D : ℝ) := by
        calc ((midxAbs α + midxAbs β : ℕ) : ℝ)
            ≤ lamMaxOf Λ * wt Λ.recip α β := deg_le_lamMaxOf_mul_wt hfin α β
          _ ≤ lamMaxOf Λ * s :=
              mul_le_mul_of_nonneg_left hwt (lamMaxOf_pos hfin).le
          _ = s * lamMaxOf Λ := mul_comm _ _
          _ ≤ (D : ℝ) := hD
      exact Nat.cast_le.mp hle_real
    refine ⟨hdeg, fun g s' hs' => ?_⟩
    apply Poly.ext_coeff
    intro α β
    rw [zcoeff_pi hpos, zcoeff_pi_toFn hpos, Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly]
    by_cases hwt : wt Λ.recip α β = s'
    · have hle : midxAbs α + midxAbs β ≤ D := hdeg α β (hwt.le.trans hs')
      simp [hwt, hle]
    · simp [hwt]
  -- Step 3: Writing f = T_D f + R, R ∘ Φ = O(‖w‖^{D+1}) near 0 so T_D(R ∘ Φ) = 0 and low-order Wirtinger jets agree
  have step3 : ∀ (f : Cn n → ℂ), SmoothNear f 0 → ∀ D : ℕ,
      let TD := Catlin.Standard.Calculus.wirtTaylorPoly D f 0
      let R : Cn n → ℂ := fun z => f z - Poly.toFn TD z
      Catlin.Standard.Calculus.wirtTaylorPoly D (R ∘ Φ) 0 = 0 ∧
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ D →
        wirt α β (f ∘ Φ) 0 = wirt α β (Poly.toFn TD ∘ Φ) 0 := by
    intro f hf D
    dsimp only
    set TD := Catlin.Standard.Calculus.wirtTaylorPoly D f 0
    set R : Cn n → ℂ := fun z => f z - Poly.toFn TD z
    have hR_smooth : SmoothNear R 0 := hf.sub (Poly.smoothNear_toFn TD 0)
    obtain ⟨Uf, hUf_open, h0Uf, hf_Uf⟩ : SmoothNear f 0 := hf
    have hR_bigO : R =O[𝓝 (0 : Cn n)] fun z : Cn n => ‖z‖ ^ (D + 1) :=
      Catlin.Standard.Calculus.wirtTaylorPoly_isBigO hUf_open h0Uf (hf_Uf.of_le (by simp))
    have hΦ_smooth : ContDiff ℝ ∞ Φ := Kmaps.contDiff hΦ
    have hΦ0 : Φ 0 = 0 := Kmaps.map_zero hpos hΦ
    have hΦ_tendsto : Filter.Tendsto Φ (𝓝 0) (𝓝 0) := by
      simpa [hΦ0] using (hΦ_smooth.continuous.continuousAt (x := (0 : Cn n))).tendsto
    have hΦ_diffAt : DifferentiableAt ℝ Φ 0 :=
      hΦ_smooth.contDiffAt.differentiableAt (by simp)
    have hΦ_bigO : Φ =O[𝓝 (0 : Cn n)] (fun w : Cn n => w) := by
      simpa [hΦ0, sub_zero] using hΦ_diffAt.isBigO_sub
    have hRΦ_bigO : (R ∘ Φ) =O[𝓝 (0 : Cn n)] fun w : Cn n => ‖w‖ ^ (D + 1) :=
      (hR_bigO.comp_tendsto hΦ_tendsto).trans ((hΦ_bigO.norm_norm).pow (D + 1))
    have hRΦ_smooth : SmoothNear (R ∘ Φ) 0 := smoothNear_comp_kmap hpos hΦ hR_smooth
    obtain ⟨W, hW_open, h0W, hRΦ_W⟩ := id hRΦ_smooth
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    have hRΦ_ball : ContDiffOn ℝ ∞ (R ∘ Φ) (Metric.ball 0 r) := hRΦ_W.mono hball
    have hbigO_zero : (fun w : Cn n => (R ∘ Φ) w - Poly.toFn (0 : Poly (Fin n)) w) =O[𝓝 0]
        fun w : Cn n => ‖w‖ ^ (D + 1) := by
      have h0fn : (fun w : Cn n => (R ∘ Φ) w - Poly.toFn (0 : Poly (Fin n)) w) = R ∘ Φ := by
        funext w
        simp [Poly.toFn, Poly.zeval]
      rwa [h0fn]
    have hTD_zero : Catlin.Standard.Calculus.wirtTaylorPoly D (R ∘ Φ) 0 = 0 :=
      (Catlin.Cited.taylor_c_unique hr_pos hRΦ_ball D (by simp) hbigO_zero).symm
    refine ⟨hTD_zero, fun α β hαβ => ?_⟩
    have hz := Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly D (R ∘ Φ) 0 α β
    rw [hTD_zero, Poly.zcoeff_zero] at hz
    simp only [hαβ, ↓reduceIte] at hz
    have hfact_ne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (midxFact_pos α).ne')
        (by exact_mod_cast (midxFact_pos β).ne')
    have hwR : wirt α β (R ∘ Φ) 0 = 0 := (div_eq_zero_iff.mp hz.symm).resolve_right hfact_ne
    have hTDΦ_smooth : SmoothNear (Poly.toFn TD ∘ Φ) 0 :=
      smoothNear_comp_kmap hpos hΦ (Poly.smoothNear_toFn TD 0)
    have hfΦ_eq : f ∘ Φ = (Poly.toFn TD ∘ Φ) + (R ∘ Φ) := by
      funext w
      change f (Φ w) = Poly.toFn TD (Φ w) + (f (Φ w) - Poly.toFn TD (Φ w))
      ring
    rw [hfΦ_eq, wirt_add α β hTDΦ_smooth hRΦ_smooth, hwR, add_zero]
  -- Step 4: π_s(f ∘ Φ) = π_s((T_D f) ∘ Φ) = π_s(f) ∘ Φ by homogeneous decomposition of T_D f
  have step4 : ∀ (f : Cn n → ℂ), SmoothNear f 0 →
      ∀ s : ℝ, piFn Λ.recip s (f ∘ Φ) = piFn Λ.recip s f ∘ Φ := by
    classical
    intro f hf s
    let D : ℕ := ⌈s * lamMaxOf Λ⌉₊
    have hD : s * lamMaxOf Λ ≤ (D : ℝ) := Nat.le_ceil (s * lamMaxOf Λ)
    let TD : Poly (Fin n) := Catlin.Standard.Calculus.wirtTaylorPoly D f 0
    have hpi_fΦ_TD : C84.pi Λ.recip s (f ∘ Φ) = C84.pi Λ.recip s (Poly.toFn TD ∘ Φ) := by
      apply Poly.ext_coeff
      intro α β
      rw [zcoeff_pi hpos, zcoeff_pi hpos]
      by_cases hwt : wt Λ.recip α β = s
      · have hdeg : midxAbs α + midxAbs β ≤ D := (step2 s D hD).1 α β hwt.le
        have hw : wirt α β (f ∘ Φ) 0 = wirt α β (Poly.toFn TD ∘ Φ) 0 :=
          (step3 f hf D).2 α β hdeg
        simp [hwt, hw]
      · simp [hwt]
    obtain ⟨S, hS_out, hTD_sum⟩ := ((Hcalculus Λ hfin).2.2.2.2.1 TD).2.1
    have hcomp_mem : ∀ s' : ℝ, (piFn Λ.recip s' (Poly.toFn TD) ∘ Φ) ∈ HclassFn Λ.recip s' :=
      fun s' => step1 s' _ (piFn_mem_HclassFn Λ.recip s' (Poly.toFn TD))
    choose Q hQ_mem hQ_fn using hcomp_mem
    have hTDΦ_eq : Poly.toFn TD ∘ Φ = Poly.toFn (∑ s' ∈ S, Q s') := by
      funext w
      change Poly.toFn TD (Φ w) = Poly.toFn (∑ s' ∈ S, Q s') w
      conv_lhs => rw [hTD_sum]
      rw [toFn_sum, toFn_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      exact congrFun (hQ_fn s') w
    have hpi_TD : C84.pi Λ.recip s f = C84.pi Λ.recip s (Poly.toFn TD) :=
      (step2 s D hD).2 f s le_rfl
    unfold piFn
    rw [hpi_fΦ_TD, hTDΦ_eq, pi_toFn_sum_of_mem_Hclass hpos S hQ_mem s, hpi_TD]
    by_cases hs : s ∈ S
    · simp only [hs, ↓reduceIte]
      exact (hQ_fn s).symm
    · simp only [hs, ↓reduceIte]
      have h0 : C84.pi Λ.recip s (Poly.toFn TD) = 0 := hS_out s hs
      rw [h0]
      funext w
      simp [Poly.toFn, Poly.zeval]
  have hpi_zero_comp : ∀ {f : Cn n → ℂ}, SmoothNear f 0 → ∀ {s : ℝ},
      C84.pi Λ.recip s f = 0 → C84.pi Λ.recip s (f ∘ Φ) = 0 := by
    intro f hf s h0
    rw [← Poly.toFn_eq_zero_iff]
    change piFn Λ.recip s (f ∘ Φ) = 0
    rw [step4 f hf s]
    funext w
    change Poly.toFn (C84.pi Λ.recip s f) (Φ w) = 0
    rw [h0]
    simp [Poly.toFn, Poly.zeval]
  refine ⟨step4, ?_, step1, ?_⟩
  · intro t f hf
    refine ⟨smoothNear_comp_kmap hpos hΦ hf.1, fun α β hlt => ?_⟩
    have hpi_f : C84.pi Λ.recip (wt Λ.recip α β) f = 0 := by
      apply Poly.ext_coeff
      intro α' β'
      rw [zcoeff_pi hpos, Poly.zcoeff_zero]
      by_cases hwt : wt Λ.recip α' β' = wt Λ.recip α β
      · simp only [hwt, ↓reduceIte, hf.2 α' β' (hwt.trans_lt hlt), zero_div]
      · simp only [hwt, ↓reduceIte]
    have hpi_fΦ : C84.pi Λ.recip (wt Λ.recip α β) (f ∘ Φ) = 0 :=
      hpi_zero_comp hf.1 hpi_f
    have hz := congrArg (fun p => Poly.zcoeff p α β) hpi_fΦ
    simp only [zcoeff_pi hpos, ↓reduceIte, Poly.zcoeff_zero] at hz
    have hfact_ne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (midxFact_pos α).ne')
        (by exact_mod_cast (midxFact_pos β).ne')
    exact (div_eq_zero_iff.mp hz).resolve_right hfact_ne
  · intro s₀ f hf hvan
    exact ⟨smoothNear_comp_kmap hpos hΦ hf, fun s hs => hpi_zero_comp hf (hvan s hs)⟩

end Catlin.C84.W4
