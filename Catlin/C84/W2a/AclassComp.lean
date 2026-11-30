import Mathlib
import Catlin.C84.W2a.Kmaps
import Catlin.Cited.Taylor
import Catlin.Cited.Leibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem aclass_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) (hg : g ∈ Aclass μ t) : f + g ∈ Aclass μ t := by
  refine ⟨hf.1.add hg.1, fun α β hlt => ?_⟩
  rw [wirt_add α β hf.1 hg.1, hf.2 α β hlt, hg.2 α β hlt, add_zero]

private theorem aclass_smul {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} (c : ℂ) {f : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) : c • f ∈ Aclass μ t := by
  refine ⟨hf.1.smul c, fun α β hlt => ?_⟩
  rw [wirt_smul α β c f, Pi.smul_apply, smul_eq_mul, hf.2 α β hlt, mul_zero]

private theorem aclass_sum {n : ℕ} {ι : Type*} {μ : Fin n → ℝ} {t : ℝ}
    (s : Finset ι) {g : ι → Cn n → ℂ} (hg : ∀ i ∈ s, g i ∈ Aclass μ t) :
    (fun z => ∑ i ∈ s, g i z) ∈ Aclass μ t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_mem_Aclass μ t
  | insert a s ha ih =>
    have hfn : (fun z => ∑ i ∈ insert a s, g i z) =
        g a + fun z => ∑ i ∈ s, g i z := by
      funext z
      exact Finset.sum_insert ha
    rw [hfn]
    exact aclass_add (hg a (Finset.mem_insert_self a s))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem aclass_conj {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) : (fun z => conj (f z)) ∈ Aclass μ t := by
  refine ⟨hf.1.conj, fun α β hlt => ?_⟩
  rw [wirt_conj α β hf.1, hf.2 β α ((wt_comm μ β α).trans_lt hlt), map_zero]

private theorem aclass_mul {n : ℕ} {μ : Fin n → ℝ} {t₁ t₂ : ℝ} {f₁ f₂ : Cn n → ℂ}
    (hf₁ : f₁ ∈ Aclass μ t₁) (hf₂ : f₂ ∈ Aclass μ t₂) :
    f₁ * f₂ ∈ Aclass μ (t₁ + t₂) := by
  refine ⟨hf₁.1.mul hf₂.1, fun α β hlt => ?_⟩
  rw [Catlin.Cited.leibniz_wirt_mul hf₁.1 hf₂.1 α β]
  refine Finset.sum_eq_zero fun γ hγ => Finset.sum_eq_zero fun δ hδ => ?_
  have hγle : γ ≤ α := Finset.mem_Iic.mp hγ
  have hδle : δ ≤ β := Finset.mem_Iic.mp hδ
  have hγadd : γ + (α - γ) = α := funext fun i => Nat.add_sub_of_le (hγle i)
  have hδadd : δ + (β - δ) = β := funext fun i => Nat.add_sub_of_le (hδle i)
  have hwt : wt μ γ δ + wt μ (α - γ) (β - δ) = wt μ α β := by
    have h := wt_add μ γ δ (α - γ) (β - δ)
    rwa [hγadd, hδadd, eq_comm] at h
  by_cases h1 : wt μ γ δ < t₁
  · rw [hf₁.2 γ δ h1]
    ring
  · have h2 : wt μ (α - γ) (β - δ) < t₂ := by linarith
    rw [hf₂.2 (α - γ) (β - δ) h2]
    ring

private theorem aclass_pow {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i) {s : ℝ}
    {g : Cn n → ℂ} (hg : g ∈ Aclass μ s) (m : ℕ) :
    (fun z => g z ^ m) ∈ Aclass μ ((m : ℝ) * s) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_Aclass_of_nonpos hμ le_rfl (SmoothNear.const 1 0)
  | succ m ih =>
    have hm : (fun z => g z ^ (m + 1)) = (fun z => g z ^ m) * g := by
      funext z
      exact pow_succ (g z) m
    rw [hm, show ((m + 1 : ℕ) : ℝ) * s = (m : ℝ) * s + s by push_cast; ring]
    exact aclass_mul ih hg

private theorem aclass_prod {n : ℕ} {ι : Type*} {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (s : Finset ι) {w : ι → ℝ} {g : ι → Cn n → ℂ}
    (hg : ∀ i ∈ s, g i ∈ Aclass μ (w i)) :
    (fun z => ∏ i ∈ s, g i z) ∈ Aclass μ (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact mem_Aclass_of_nonpos hμ le_rfl (SmoothNear.const 1 0)
  | insert a s ha ih =>
    have hfn : (fun z => ∏ i ∈ insert a s, g i z) =
        g a * fun z => ∏ i ∈ s, g i z := by
      funext z
      exact Finset.prod_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact aclass_mul (hg a (Finset.mem_insert_self a s))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem aclass_wirtMonomial_comp {n : ℕ} (Λ : CnWeight n) {Φ : Cn n → Cn n}
    (hΦA : ∀ k : Fin n, (fun z => Φ z k) ∈ Aclass Λ.recip (Λ.recip k))
    (α β : Fin n → ℕ) :
    (fun z => Catlin.Standard.Calculus.wirtMonomial α β (Φ z)) ∈
      Aclass Λ.recip (Λ.monomWt α β) := by
  have hμ : ∀ i : Fin n, 0 ≤ Λ.recip i := fun i => (Λ.recip_pos i).le
  have h1 : (fun z => ∏ i : Fin n, (Φ z i) ^ α i) ∈
      Aclass Λ.recip (∑ i : Fin n, (α i : ℝ) * Λ.recip i) :=
    aclass_prod hμ Finset.univ fun i _ => aclass_pow hμ (hΦA i) (α i)
  have h2 : (fun z => ∏ i : Fin n, conj (Φ z i) ^ β i) ∈
      Aclass Λ.recip (∑ i : Fin n, (β i : ℝ) * Λ.recip i) :=
    aclass_prod hμ Finset.univ fun i _ => aclass_pow hμ (aclass_conj (hΦA i)) (β i)
  have hmul := aclass_mul h1 h2
  have hwt : (∑ i : Fin n, (α i : ℝ) * Λ.recip i) +
      (∑ i : Fin n, (β i : ℝ) * Λ.recip i) = Λ.monomWt α β := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hfn : ((fun z => ∏ i : Fin n, (Φ z i) ^ α i) *
      fun z => ∏ i : Fin n, conj (Φ z i) ^ β i) =
      fun z => Catlin.Standard.Calculus.wirtMonomial α β (Φ z) := by
    funext z
    rw [← Catlin.Standard.Calculus.toFn_zmono_eq_wirtMonomial]
    exact (Poly.zeval_mono α β fun j => Φ z j).symm
  rwa [hwt, hfn] at hmul

private theorem hclassFn_sub_aclass {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} :
    HclassFn μ s ⊆ Aclass μ s := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨Poly.smoothNear_toFn p 0, fun α β hlt => ?_⟩
  have hc : Poly.zcoeff p α β = 0 := by
    by_contra hne
    exact hlt.ne (mem_Hclass_iff.mp hp α β hne)
  rw [Poly.wirt_toFn_zero, hc, zero_mul]

/-- [c84:aux:W2-A-composition] For any `ℂⁿ`-weight `Λ`, composing `f ∈ 𝒜(t; Λ)` on the right with
a holomorphic map `Φ` near `0` satisfying `Φ_k ∈ 𝒜(1/λ_k; Λ)` (in particular any `Φ ∈ 𝒦(Λ)`)
gives `Φ(0) = 0` and `f ∘ Φ ∈ 𝒜(t; Λ)`. -/
theorem AclassComp {n : ℕ} (Λ : CnWeight n) {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ Aclass Λ.recip t) :
    (∀ Φ : Cn n → Cn n,
      (∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧ DifferentiableOn ℂ Φ V) →
      (∀ k : Fin n, (fun z => Φ z k) ∈ Aclass Λ.recip (Λ.recip k)) →
      Φ 0 = 0 ∧ (f ∘ Φ) ∈ Aclass Λ.recip t) ∧
    (∀ Φ ∈ Λ.kmaps, Φ 0 = 0 ∧ (f ∘ Φ) ∈ Aclass Λ.recip t) := by
  let lamMax : ℝ := if h : 0 < n then Λ ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 1
  have hlamMax_pos : 0 < lamMax := by
    by_cases hn : 0 < n
    · simp only [lamMax, hn, ↓reduceDIte]
      exact Λ.pos _
    · simp only [lamMax, hn, ↓reduceDIte]
      exact zero_lt_one
  let K : ℕ := ⌊t * lamMax⌋₊ + 1
  let TK : Poly (Fin n) := Catlin.Standard.Calculus.wirtTaylorPoly K f 0
  let R : Cn n → ℂ := fun z => f z - Poly.toFn TK z
  -- Step 2: Taylor decomposition f = T_K f + R with R(z) = O(‖z‖^{K+1})
  have step2 :
      t * lamMax < (K : ℝ) ∧
      (∀ z : Cn n, f z = Poly.toFn TK z + R z) ∧
      SmoothNear R 0 ∧
      (R =O[𝓝 (0 : Cn n)] fun z : Cn n => ‖z‖ ^ (K + 1)) := by
    have hK_gt : t * lamMax < (K : ℝ) := by
      simpa [K] using Nat.lt_floor_add_one (t * lamMax)
    obtain ⟨Uf, hUf_open, h0Uf, hf_Uf⟩ := hf.1
    have hR_smooth : SmoothNear R 0 := hf.1.sub (Poly.smoothNear_toFn TK 0)
    have hR_bigO : R =O[𝓝 (0 : Cn n)] fun z : Cn n => ‖z‖ ^ (K + 1) :=
      Catlin.Standard.Calculus.wirtTaylorPoly_isBigO hUf_open h0Uf (hf_Uf.of_le (by simp))
    exact ⟨hK_gt, fun z => (add_sub_cancel (Poly.toFn TK z) (f z)).symm, hR_smooth, hR_bigO⟩
  -- Step 3: Non-vanishing Taylor coefficients of T_K f have weight >= t
  have step3 : ∀ α β : Fin n → ℕ, Poly.zcoeff TK α β ≠ 0 → t ≤ Λ.monomWt α β := by
    intro α β hc
    rw [Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly] at hc
    by_contra hlt
    have hw0 : wirt α β f 0 = 0 := hf.2 α β (lt_of_not_ge hlt)
    simp [hw0] at hc
  have hpart1 : ∀ Φ : Cn n → Cn n,
      (∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧ DifferentiableOn ℂ Φ V) →
      (∀ k : Fin n, (fun z => Φ z k) ∈ Aclass Λ.recip (Λ.recip k)) →
      Φ 0 = 0 ∧ (f ∘ Φ) ∈ Aclass Λ.recip t := by
    intro Φ hΦ_hol hΦA
    -- Step 1: Φ(0) = 0 since wt_Λ(0, 0) = 0 < 1 / λ_k
    have step1 : Φ 0 = 0 := by
      apply Cn.ext
      intro k
      simpa using Aclass.eval_zero_eq_zero (Λ.recip_pos k) (hΦA k)
    -- Step 4: (T_K f) ∘ Φ ∈ Aclass(t; Λ) via conjugation and product closure
    have step4 : (Poly.toFn TK ∘ Φ) ∈ Aclass Λ.recip t := by
      have hfn : (Poly.toFn TK ∘ Φ) =
          fun z => ∑ p ∈ Catlin.Standard.Calculus.biMidxLe n K,
            (wirt p.1 p.2 f 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
              Catlin.Standard.Calculus.wirtMonomial p.1 p.2 (Φ z) := by
        funext z
        exact Catlin.Standard.Calculus.toFn_wirtTaylorPoly K f 0 (Φ z)
      rw [hfn]
      refine aclass_sum (Catlin.Standard.Calculus.biMidxLe n K) fun p hp => ?_
      set c : ℂ := wirt p.1 p.2 f 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))
      by_cases hc : c = 0
      · have h0fn : (fun z => c * Catlin.Standard.Calculus.wirtMonomial p.1 p.2 (Φ z)) =
            (0 : Cn n → ℂ) := by
          funext z
          simp [hc]
        rw [h0fn]
        exact zero_mem_Aclass Λ.recip t
      · have hle : midxAbs p.1 + midxAbs p.2 ≤ K :=
          Catlin.Standard.Calculus.mem_biMidxLe.mp hp
        have hzcoeff : Poly.zcoeff TK p.1 p.2 ≠ 0 := by
          rw [Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly]
          simp only [hle, ↓reduceIte]
          exact hc
        have hwt_ge : t ≤ Λ.monomWt p.1 p.2 := step3 p.1 p.2 hzcoeff
        have hmono : (fun z => Catlin.Standard.Calculus.wirtMonomial p.1 p.2 (Φ z)) ∈
            Aclass Λ.recip t :=
          Aclass.mono hwt_ge (aclass_wirtMonomial_comp Λ hΦA p.1 p.2)
        exact aclass_smul c hmono
    -- Step 5: R ∘ Φ = O(‖z‖^{K+1}) near 0, so T_K(R ∘ Φ) = 0 by Taylor uniqueness
    have step5 : SmoothNear (R ∘ Φ) 0 ∧
        ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ K → wirt α β (R ∘ Φ) 0 = 0 := by
      obtain ⟨V, hV_open, h0V, hΦV⟩ := hΦ_hol
      have hΦ_smoothV : ContDiffOn ℝ ∞ Φ V :=
        (hΦV.contDiffOn_complex hV_open le_rfl).restrict_scalars ℝ
      obtain ⟨UR, hUR_open, h0UR, hR_UR⟩ := step2.2.2.1
      let W : Set (Cn n) := V ∩ Φ ⁻¹' UR
      have hW_open : IsOpen W := hΦ_smoothV.continuousOn.isOpen_inter_preimage hV_open hUR_open
      have h0W : (0 : Cn n) ∈ W := ⟨h0V, by simp [step1, h0UR]⟩
      have hRΦ_W : ContDiffOn ℝ ∞ (R ∘ Φ) W :=
        hR_UR.comp (hΦ_smoothV.mono Set.inter_subset_left) (fun _ hz => hz.2)
      have hRΦ_smooth : SmoothNear (R ∘ Φ) 0 := ⟨W, hW_open, h0W, hRΦ_W⟩
      have hΦ_contAt : ContinuousAt Φ 0 :=
        hΦ_smoothV.continuousOn.continuousAt (hV_open.mem_nhds h0V)
      have hΦ_tendsto : Filter.Tendsto Φ (𝓝 0) (𝓝 0) := by
        simpa [step1] using hΦ_contAt.tendsto
      have hΦ_diffAt : DifferentiableAt ℝ Φ 0 :=
        (hΦ_smoothV.contDiffAt (hV_open.mem_nhds h0V)).differentiableAt (by simp)
      have hΦ_bigO : Φ =O[𝓝 (0 : Cn n)] (fun z : Cn n => z) := by
        simpa [step1, sub_zero] using hΦ_diffAt.isBigO_sub
      have hRΦ_bigO : (R ∘ Φ) =O[𝓝 (0 : Cn n)] fun z : Cn n => ‖z‖ ^ (K + 1) :=
        (step2.2.2.2.comp_tendsto hΦ_tendsto).trans ((hΦ_bigO.norm_norm).pow (K + 1))
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
      have hRΦ_ball : ContDiffOn ℝ ∞ (R ∘ Φ) (Metric.ball 0 r) := hRΦ_W.mono hball
      have hbigO_zero : (fun z : Cn n => (R ∘ Φ) z - Poly.toFn (0 : Poly (Fin n)) z) =O[𝓝 0]
          fun z : Cn n => ‖z‖ ^ (K + 1) := by
        have h0fn : (fun z : Cn n => (R ∘ Φ) z - Poly.toFn (0 : Poly (Fin n)) z) = R ∘ Φ := by
          funext z
          simp [Poly.toFn, Poly.zeval]
        rwa [h0fn]
      have hTK_zero : (0 : Poly (Fin n)) =
          Catlin.Standard.Calculus.wirtTaylorPoly K (R ∘ Φ) 0 :=
        Catlin.Cited.taylor_c_unique hr_pos hRΦ_ball K (by simp) hbigO_zero
      refine ⟨hRΦ_smooth, fun α β hαβ => ?_⟩
      have hz := Catlin.Standard.Calculus.zcoeff_wirtTaylorPoly K (R ∘ Φ) 0 α β
      rw [← hTK_zero, Poly.zcoeff_zero] at hz
      simp only [hαβ, ↓reduceIte] at hz
      have hfact_ne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (midxFact_pos α).ne')
          (by exact_mod_cast (midxFact_pos β).ne')
      exact (div_eq_zero_iff.mp hz.symm).resolve_right hfact_ne
    -- Step 6: wt_Λ(α, β) < t implies |α| + |β| <= K, giving R ∘ Φ ∈ Aclass(t; Λ) and f ∘ Φ ∈ Aclass(t; Λ)
    have step6 : (R ∘ Φ) ∈ Aclass Λ.recip t ∧ (f ∘ Φ) ∈ Aclass Λ.recip t := by
      have hdeg_wt : ∀ α β : Fin n → ℕ,
          ((midxAbs α + midxAbs β : ℕ) : ℝ) ≤ lamMax * Λ.monomWt α β := by
        intro α β
        have hlhs : ((midxAbs α + midxAbs β : ℕ) : ℝ) =
            ∑ i : Fin n, ((α i : ℝ) + (β i : ℝ)) := by
          simp [midxAbs, Finset.sum_add_distrib]
        have hrhs : lamMax * Λ.monomWt α β =
            ∑ i : Fin n, lamMax * (((α i : ℝ) + (β i : ℝ)) * Λ.recip i) := by
          simp [CnWeight.monomWt, Catlin.wt, Finset.mul_sum]
        rw [hlhs, hrhs]
        refine Finset.sum_le_sum fun i _ => ?_
        have hn : 0 < n := i.pos
        have hi_le : i ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
          Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)
        have hΛ_le : Λ i ≤ lamMax := by
          simp only [lamMax, hn, ↓reduceDIte]
          exact Λ.mono hi_le
        have h1 : 1 ≤ lamMax * Λ.recip i := by
          calc (1 : ℝ) = Λ i * (Λ i)⁻¹ := (mul_inv_cancel₀ (Λ.pos i).ne').symm
            _ ≤ lamMax * Λ.recip i :=
                mul_le_mul_of_nonneg_right hΛ_le (Λ.recip_pos i).le
        have hnn : 0 ≤ (α i : ℝ) + (β i : ℝ) := by positivity
        calc (α i : ℝ) + (β i : ℝ)
            = ((α i : ℝ) + (β i : ℝ)) * 1 := (mul_one _).symm
          _ ≤ ((α i : ℝ) + (β i : ℝ)) * (lamMax * Λ.recip i) :=
              mul_le_mul_of_nonneg_left h1 hnn
          _ = lamMax * (((α i : ℝ) + (β i : ℝ)) * Λ.recip i) := by ring
      have hRΦ_mem : (R ∘ Φ) ∈ Aclass Λ.recip t := by
        refine ⟨step5.1, fun α β hlt => step5.2 α β ?_⟩
        have hlt_real : ((midxAbs α + midxAbs β : ℕ) : ℝ) < (K : ℝ) := by
          calc ((midxAbs α + midxAbs β : ℕ) : ℝ)
              ≤ lamMax * Λ.monomWt α β := hdeg_wt α β
            _ < lamMax * t := mul_lt_mul_of_pos_left hlt hlamMax_pos
            _ = t * lamMax := mul_comm _ _
            _ < (K : ℝ) := step2.1
        exact le_of_lt (Nat.cast_lt.mp hlt_real)
      have hfΦ_eq : f ∘ Φ = (Poly.toFn TK ∘ Φ) + (R ∘ Φ) := by
        funext z
        exact step2.2.1 (Φ z)
      refine ⟨hRΦ_mem, ?_⟩
      rw [hfΦ_eq]
      exact aclass_add step4 hRΦ_mem
    exact ⟨step1, step6.2⟩
  -- Step 7: Φ ∈ K(Λ) implies Φ_k ∈ H(1/λ_k; Λ) ⊆ A(1/λ_k; Λ) and Φ holomorphic
  have step7 : ∀ Φ ∈ Λ.kmaps, Φ 0 = 0 ∧ (f ∘ Φ) ∈ Aclass Λ.recip t := by
    intro Φ hΦ
    refine hpart1 Φ
      ⟨Set.univ, isOpen_univ, Set.mem_univ 0, (Kmaps.differentiable hΦ).differentiableOn⟩
      fun k => ?_
    obtain ⟨p, hp, _, hp_fn⟩ := Kmaps.coord_poly hΦ k
    exact hclassFn_sub_aclass ⟨p, hp, hp_fn⟩
  exact ⟨hpart1, step7⟩

end Catlin.C84.W2
