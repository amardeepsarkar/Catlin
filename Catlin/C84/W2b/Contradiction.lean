import Mathlib
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Lem51
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2a.Subst
import Catlin.C84.W2b.GammaGap
import Catlin.C84.W2b.NF

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W2

/-- [c84:aux:W2-contradiction] No weighted automorphism `Ψ ∈ 𝒦(Λ')` of a real polynomial
`s ∈ ℋ(1; Λ')` satisfying `s(0) = 0`, `ds(0) ≠ 0`, and `NF(s; λ_1, …, λ_v)` can force every
monomial of `s ∘ Ψ` involving variables of index `≥ q` (`1 ≤ q ≤ v`) to also involve an index
`μ > q` with `λ'_μ > λ_q`. -/
theorem contradiction {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v < n)
    {Λ₀ : Weight n} (hfin : Λ₀.IsFinite)
    {lam' : ℝ} (hlam' : Λ₀.toRealTuple ⟨v - 1, by omega⟩ ≤ lam')
    (Λ' : CnWeight n)
    (hΛ' : ∀ i : Fin n, Λ' i = if i.val < v then Λ₀.toRealTuple i else lam')
    {s : Cn n → ℝ} {P : Poly (Fin n)}
    (hP : P ∈ Hclass Λ'.recip 1)
    (hs_eq : cplx s = Poly.toFn P)
    (hs0 : s 0 = 0)
    (hds : fderiv ℝ s 0 ≠ 0)
    (hNF : NF s (Λ₀.prefixTuple v))
    (q : Fin n) (hq : q.val < v)
    {Ψ : Cn n → Cn n} (hΨ : Ψ ∈ Λ'.kmaps)
    {Q : Poly (Fin n)} (hQ : cplx (s ∘ Ψ) = Poly.toFn Q)
    (hmon : ∀ α β : Fin n → ℕ, Poly.zcoeff Q α β ≠ 0 →
      (∃ j : Fin n, q ≤ j ∧ 1 ≤ α j + β j) →
      ∃ μ : Fin n, q < μ ∧ Λ₀.toRealTuple q < Λ' μ ∧ 1 ≤ α μ + β μ) :
    False := by
  let _ := hlam'; let _ := hs0; let _ := hds
  let A : (Fin n → ℕ) → (Fin n → ℕ) → ℝ := fun α β =>
    ∑ i ∈ Finset.Iio q, ((α i : ℝ) + (β i : ℝ)) / Λ₀.toRealTuple i
  let b : (Fin n → ℕ) → (Fin n → ℕ) → ℕ := fun α β =>
    ∑ j ∈ Finset.Ici q, (α j + β j)
  have hdisj : Disjoint (Finset.Iio q) (Finset.Ici q) :=
    Finset.disjoint_left.mpr fun _ hi1 hi2 =>
      not_lt_of_ge (Finset.mem_Ici.mp hi2) (Finset.mem_Iio.mp hi1)
  have hunion : Finset.Iio q ∪ Finset.Ici q = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ, iff_true]
    exact lt_or_ge i q
  have hwt_Λ' : ∀ α β : Fin n → ℕ,
      wt Λ'.recip α β = A α β + ∑ j ∈ Finset.Ici q, ((α j : ℝ) + (β j : ℝ)) / Λ' j := by
    intro α β
    unfold wt
    rw [← hunion, Finset.sum_union hdisj]
    refine congr_arg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt_v : i.val < v := lt_trans (Fin.lt_def.mp (Finset.mem_Iio.mp hi)) hq
      have hΛ'i : Λ' i = Λ₀.toRealTuple i := by simp [hΛ' i, hi_lt_v]
      simp [CnWeight.recip_apply, hΛ'i, div_eq_mul_inv]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [CnWeight.recip_apply, div_eq_mul_inv]
  -- Step 1: `σ := s ∘ Ψ ∈ ℋ(1; Λ')` (`Q ∈ Hclass Λ'.recip 1`) by `W2.subst` (`N = 0`).
  have step1 : Q ∈ Hclass Λ'.recip 1 := by
    let Ls : ParamWeight n := ⟨Λ', 1, zero_lt_one⟩
    let P₀ : Poly (Fin n ⊕ Fin 0) := Poly.equivZero.symm P
    have hP₀ : P₀ ∈ Ls.hclass 0 1 :=
      (Poly.isHomog_paramWt_zero_iff Ls.recip Ls.eps 1 P₀).mpr
        (by simpa [P₀, Hclass, Ls, ParamWeight.recip] using hP)
    choose Fi hFi_hom _ hFi_fn using hΨ.1
    let F : Fin n → Poly (Fin n ⊕ Fin 0) := fun i => Poly.equivZero.symm (Fi i)
    have hF_mem : ∀ i : Fin n, F i ∈ Ls.hclass 0 (Ls.recip i) := fun i =>
      (Poly.isHomog_paramWt_zero_iff Ls.recip Ls.eps (Ls.recip i) (F i)).mpr
        (by simpa [F, Hclass, Ls, ParamWeight.recip] using hFi_hom i)
    have hex : ∃ R : Poly (Fin n ⊕ Fin 0),
        (∀ (w : Cn n) (θ : Cn 0),
          Poly.toFnParam R (w, θ) =
            Poly.toFnParam P₀ (Cn.mk (fun i => Poly.toFnParam (F i) (w, θ)), θ)) ∧
        R ∈ Ls.hclass 0 1 := by
      obtain ⟨heval, hsub_mem, _⟩ := (subst Ls hP₀).1 F hF_mem
      exact ⟨_, heval, hsub_mem⟩
    obtain ⟨R, heval, hR_mem⟩ := hex
    let Q' : Poly (Fin n) := Poly.equivZero R
    have hQ'_mem : Q' ∈ Hclass Λ'.recip 1 := by
      have hhom : Q'.IsHomog Ls.recip 1 :=
        (Poly.isHomog_paramWt_zero_iff Ls.recip Ls.eps 1 R).mp hR_mem
      simpa [Hclass, Ls, ParamWeight.recip] using hhom
    have hQ'_eq : Q' = Q := by
      apply Poly.toFn_injective
      funext w
      have hw : Cn.mk (fun i => Poly.toFnParam (F i) (w, 0)) = Ψ w := by
        apply Cn.ext
        intro i
        calc (Cn.mk (fun j => Poly.toFnParam (F j) (w, 0))) i
            = Poly.toFnParam (F i) (w, 0) := rfl
          _ = Poly.toFn (Fi i) w := Poly.toFnParam_equivZero_symm (Fi i) w 0
          _ = Ψ w i := (congrFun (hFi_fn i) w).symm
      calc Poly.toFn Q' w
          = Poly.toFnParam R (w, 0) := (Poly.toFnParam_zero_right R w 0).symm
        _ = Poly.toFnParam P₀ (Cn.mk (fun i => Poly.toFnParam (F i) (w, 0)), 0) := heval w 0
        _ = Poly.toFnParam P₀ (Ψ w, 0) := by rw [hw]
        _ = Poly.toFn P (Ψ w) := Poly.toFnParam_equivZero_symm P (Ψ w) 0
        _ = cplx s (Ψ w) := (congrFun hs_eq (Ψ w)).symm
        _ = cplx (s ∘ Ψ) w := rfl
        _ = Poly.toFn Q w := congrFun hQ w
    rwa [← hQ'_eq]
  -- Step 2: If `b = 0` for an occurring monomial of `Q`, then `A = wt_{Λ'}(α, β) = 1`.
  have step2 : ∀ α β : Fin n → ℕ, Poly.zcoeff Q α β ≠ 0 → b α β = 0 → A α β = 1 := by
    intro α β hc hb0
    have hwt1 : wt Λ'.recip α β = 1 := (mem_Hclass_iff.mp step1) α β hc
    have htail0 : ∑ j ∈ Finset.Ici q, ((α j : ℝ) + (β j : ℝ)) / Λ' j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hle : α j + β j ≤ b α β :=
        Finset.single_le_sum (fun k _ => Nat.zero_le (α k + β k)) hj
      have hα0 : α j = 0 := by omega
      have hβ0 : β j = 0 := by omega
      simp [hα0, hβ0]
    linarith [hwt_Λ' α β]
  -- Step 3: If `b ≥ 1` for an occurring monomial of `Q`, then `1 < A + b / λ_q`.
  have step3 : ∀ α β : Fin n → ℕ, Poly.zcoeff Q α β ≠ 0 → 1 ≤ b α β →
      1 < A α β + (b α β : ℝ) / Λ₀.toRealTuple q := by
    intro α β hc hb1
    have hwt1 : wt Λ'.recip α β = 1 := (mem_Hclass_iff.mp step1) α β hc
    have hex_j : ∃ j : Fin n, q ≤ j ∧ 1 ≤ α j + β j := by
      by_contra hno
      have hb0 : b α β = 0 := Finset.sum_eq_zero fun j hj => by
        by_contra hne
        exact hno ⟨j, Finset.mem_Ici.mp hj, Nat.pos_of_ne_zero hne⟩
      omega
    obtain ⟨μ, hq_lt_μ, hlam_lt_μ, hαβ_μ⟩ := hmon α β hc hex_j
    have hΛ'q : Λ' q = Λ₀.toRealTuple q := by simp [hΛ' q, hq]
    have hlam_q_pos : 0 < Λ₀.toRealTuple q :=
      lt_of_lt_of_le zero_lt_one (Λ₀.one_le_toRealTuple (hfin q))
    have hsum_lt :
        (∑ j ∈ Finset.Ici q, ((α j : ℝ) + (β j : ℝ)) / Λ' j) <
          ∑ j ∈ Finset.Ici q, ((α j : ℝ) + (β j : ℝ)) / Λ₀.toRealTuple q := by
      refine Finset.sum_lt_sum (fun j hj => ?_) ⟨μ, Finset.mem_Ici.mpr (le_of_lt hq_lt_μ), ?_⟩
      · have hle_j : Λ₀.toRealTuple q ≤ Λ' j := hΛ'q ▸ Λ'.mono (Finset.mem_Ici.mp hj)
        have hinv_le : (Λ' j)⁻¹ ≤ (Λ₀.toRealTuple q)⁻¹ :=
          (inv_le_inv₀ (lt_of_lt_of_le hlam_q_pos hle_j) hlam_q_pos).mpr hle_j
        have hnonneg : 0 ≤ (α j : ℝ) + (β j : ℝ) :=
          add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le hnonneg
      · have hinv_lt : (Λ' μ)⁻¹ < (Λ₀.toRealTuple q)⁻¹ :=
          (inv_lt_inv₀ (lt_trans hlam_q_pos hlam_lt_μ) hlam_q_pos).mpr hlam_lt_μ
        have hpos_num : 0 < (α μ : ℝ) + (β μ : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((α μ + β μ : ℕ) : ℝ) := by exact_mod_cast hαβ_μ
          push_cast at h1
          linarith
        simpa only [div_eq_mul_inv] using mul_lt_mul_of_pos_left hinv_lt hpos_num
    have hrhs :
        (∑ j ∈ Finset.Ici q, ((α j : ℝ) + (β j : ℝ)) / Λ₀.toRealTuple q) =
          (b α β : ℝ) / Λ₀.toRealTuple q := by
      rw [← Finset.sum_div]
      congr 1
      simp [b, Nat.cast_sum, Nat.cast_add]
    linarith [hwt_Λ' α β]
  -- Step 4: By `gammaGap`, there exist `lamBar > λ_q` and `Λbar ∈ Γ_n` with `A + b / lamBar ≥ 1`.
  have step4 : ∃ (lamBar : ℝ) (Λbar : Weight n),
      Λ₀.toRealTuple q < lamBar ∧
      (∀ i : Fin n, i < q → Λbar i = Λ₀ i) ∧
      (∀ i : Fin n, q ≤ i → Λbar i = (lamBar : WithTop ℝ)) ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff Q α β ≠ 0 → 1 ≤ b α β →
        1 ≤ A α β + (b α β : ℝ) / lamBar) := by
    classical
    let αOf : ((Fin n ⊕ Fin n) →₀ ℕ) → Fin n → ℕ := fun d i => d (Sum.inl i)
    let βOf : ((Fin n ⊕ Fin n) →₀ ℕ) → Fin n → ℕ := fun d i => d (Sum.inr i)
    let suppGe1 : Finset ((Fin n ⊕ Fin n) →₀ ℕ) :=
      Q.support.filter (fun d => 1 ≤ b (αOf d) (βOf d))
    let S : Finset (ℝ × ℕ) :=
      suppGe1.image (fun d => (A (αOf d) (βOf d), b (αOf d) (βOf d)))
    have hlam_q :
        if hq0 : 0 < q.val then
          Λ₀.toRealTuple ⟨q.val - 1, lt_trans (Nat.sub_lt hq0 Nat.zero_lt_one) q.isLt⟩ ≤
            Λ₀.toRealTuple q
        else 1 ≤ Λ₀.toRealTuple q := by
      split_ifs with hq0
      · exact (isCnWeight_toRealTuple hfin).2 (Fin.mk_le_mk.mpr (Nat.sub_le q.val 1))
      · exact Λ₀.one_le_toRealTuple (hfin q)
    have hS : ∀ p ∈ S,
        (∃ c : Fin n → ℕ, p.1 = ∑ i ∈ Finset.Iio q, (c i : ℝ) / Λ₀.toRealTuple i) ∧
        1 ≤ p.2 ∧
        1 < p.1 + (p.2 : ℝ) / Λ₀.toRealTuple q := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
      rcases Finset.mem_filter.mp hd with ⟨hd_supp, hb_ge1⟩
      have hc_ne : Poly.zcoeff Q (αOf d) (βOf d) ≠ 0 := by
        rw [Poly.zcoeff, Poly.biIdx_surj d]
        exact MvPolynomial.mem_support_iff.mp hd_supp
      refine ⟨⟨fun i => αOf d i + βOf d i, ?_⟩, hb_ge1, step3 (αOf d) (βOf d) hc_ne hb_ge1⟩
      simp [A, Nat.cast_add]
    obtain ⟨lamBar, Λbar, hlt, hlt_eq, hge_eq, hbound⟩ :=
      gammaGap q hfin (Λ₀.toRealTuple q) hlam_q S hS
    refine ⟨lamBar, Λbar, hlt, hlt_eq, hge_eq, fun α β hc hb1 => ?_⟩
    let d : (Fin n ⊕ Fin n) →₀ ℕ := Poly.biIdx α β
    have hαd : αOf d = α := funext fun i => Poly.biIdx_inl α β i
    have hβd : βOf d = β := funext fun i => Poly.biIdx_inr α β i
    have hd_supp : d ∈ Q.support := MvPolynomial.mem_support_iff.mpr hc
    have hd_ge1 : d ∈ suppGe1 := Finset.mem_filter.mpr ⟨hd_supp, by rwa [hαd, hβd]⟩
    have hp_mem : (A α β, b α β) ∈ S := by
      rw [← hαd, ← hβd]
      exact Finset.mem_image_of_mem _ hd_ge1
    exact hbound (A α β, b α β) hp_mem
  obtain ⟨lamBar, Λbar, hlt_lam, hΛbar_lt, hΛbar_ge, hS_bound⟩ := step4
  -- Step 5: Every monomial of `Q` has `Λbar`-weight `≥ 1`, so `s ∘ Ψ ∈ 𝒜(1; Λbar)`.
  have step5 : (fun w => cplx s (Ψ w)) ∈ Aclass Λbar.recip 1 := by
    have hΛbar_fin : Λbar.IsFinite := by
      intro i
      by_cases hi : i < q
      · rw [hΛbar_lt i hi]; exact hfin i
      · rw [hΛbar_ge i (not_lt.mp hi)]; exact WithTop.coe_ne_top
    have hwt_Λbar : ∀ α β : Fin n → ℕ,
        wt Λbar.recip α β = A α β + (b α β : ℝ) / lamBar := by
      intro α β
      unfold wt
      rw [← hunion, Finset.sum_union hdisj]
      refine congr_arg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < q := Finset.mem_Iio.mp hi
        have hreci : Λbar.recip i = (Λ₀.toRealTuple i)⁻¹ := by
          change wtRecip (Λbar i) = ((Λ₀.recip i)⁻¹)⁻¹
          rw [hΛbar_lt i hi_lt, inv_inv]
          rfl
        rw [hreci, div_eq_mul_inv]
      · have htail_sum :
            (∑ j ∈ Finset.Ici q, ((α j : ℝ) + (β j : ℝ)) * Λbar.recip j) =
              ∑ j ∈ Finset.Ici q, ((α j : ℝ) + (β j : ℝ)) / lamBar := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hrecj : Λbar.recip j = lamBar⁻¹ := by
            change wtRecip (Λbar j) = lamBar⁻¹
            rw [hΛbar_ge j (Finset.mem_Ici.mp hj), wtRecip_coe]
          rw [hrecj, div_eq_mul_inv]
        rw [htail_sum, ← Finset.sum_div]
        congr 1
        simp [b, Nat.cast_sum, Nat.cast_add]
    have hmon_wt : ∀ α β : Fin n → ℕ, Poly.zcoeff Q α β ≠ 0 → 1 ≤ wt Λbar.recip α β := by
      intro α β hc
      rw [hwt_Λbar α β]
      by_cases hb0 : b α β = 0
      · rw [step2 α β hc hb0, hb0]
        simp
      · exact hS_bound α β hc (Nat.pos_of_ne_zero hb0)
    let Ls_bar : ParamWeight n := ParamWeight.ofWeight hΛbar_fin zero_lt_one
    have hbase_rec : Ls_bar.base.recip = Λbar.recip := CnWeight.recip_ofWeight hΛbar_fin
    have hQ_aclass : Poly.toFn Q ∈ Aclass Ls_bar.recip 1 :=
      ((monomialCalculus (N := 0) Ls_bar 0 0 1 0).2.2.2.2.2.2.2.2.2 Q).2.mpr fun α β hc => by
        rw [CnWeight.monomWt, hbase_rec]
        exact hmon_wt α β hc
    have hrec_eq : Ls_bar.recip = Λbar.recip := ParamWeight.recip_ofWeight hΛbar_fin zero_lt_one
    have hfn_eq : (fun w => cplx s (Ψ w)) = Poly.toFn Q := hQ
    rwa [← hrec_eq, hfn_eq]
  -- Step 6: `Φ := Ψ⁻¹` witnesses `Λbar ∈ Distinguished s 0`, contradicting `NF s (Λ₀.prefixTuple v)`.
  have step6 : False := by
    obtain ⟨hBij, hΦ_mem⟩ := (lem51 Λ').2 Ψ hΨ
    let Φ : Cn n → Cn n := kmapInvCn Ψ
    have hBiholo : IsBiholomorphismOn Set.univ Set.univ Φ Ψ :=
      ⟨isOpen_univ, isOpen_univ, (Kmaps.differentiable hΦ_mem).differentiableOn,
        (Kmaps.differentiable hΨ).differentiableOn,
        fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _,
        fun z _ => apply_kmapInvCn_self hBij z, fun w _ => kmapInvCn_apply_self hBij w⟩
    have hΦ0 : Φ 0 = 0 := Λ'.map_zero_of_mem_kmaps hΦ_mem
    have hDist : Λbar ∈ Distinguished s 0 :=
      ⟨Set.univ, Set.univ, Φ, Ψ, hBiholo, Set.mem_univ 0, hΦ0, step5⟩
    have hΛ₀q_lt : Λ₀ q < (lamBar : WithTop ℝ) := by
      rw [← Λ₀.coe_toRealTuple_of_ne_top (hfin q)]
      exact WithTop.coe_lt_coe.mpr hlt_lam
    have hNotDist : Λbar ∉ Distinguished s 0 :=
      (nf_iff_forall_real_prefixTuple s v Λ₀).mp hNF q hq Λbar lamBar hΛbar_lt hΛbar_ge hΛ₀q_lt
    exact hNotDist hDist
  exact step6

end Catlin.C84.W2
