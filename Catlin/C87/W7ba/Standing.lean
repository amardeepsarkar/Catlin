import Catlin.C87.W7a1.ApproxBoundarySystem
import Catlin.C87.W7bb.Thm73Setting
import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.Notation

/-!
# Catlin.C87.W7ba.Standing

Standing ambient data, discrete exponents `(T₀, T, d, N_Γ)`, extended coordinate weights
`λ̃ = (λ̃_1, …, λ̃_n)`, `Γ'(T)` → `C84.Weight n` bridge, and step-field word realization for
Chapters `W7ba`–`W7bc` (Catlin 1987, §§7–8, blueprint convention `c87:aux:W7b-standing`,
Convention 30.1):

* `NGamma n q T = (GammaPrime n q T).ncard`: finite cardinality `N_Γ := |Γ'(T)| ≥ 1`.
* `GammaPrime_anti_q` and `GammaPrime_subset_one`: monotonicity of `Γ'(T)` in `q`, allowing
  `RescaledClass` (`c87:aux:W7b-class`) to be stated without a form-degree parameter `q`.
* `tildeLambdaVec n Λ_ext`: extended coordinate weight vector `λ̃_j = λ_j` (`j < |Λ_ext|`) and
  `λ̃_j = λ_{|Λ_ext|}` (`j ≥ |Λ_ext|`), agreeing with `tildeWeightOf` on `Λ ++ [λ_{v+1}]` and with
  `(listRecip n Λ_ext)⁻¹` whenever `Λ_ext ≠ []`.
* `c84WeightOfGammaPrime`: canonical promotion of any `Λ_ext ∈ GammaPrime n q T` to a finite
  Catlin 1984 weight `C84.Weight n` in `Γ_{n, |Λ_ext|}` with `.recip = listRecip n Λ_ext` and
  `C84.IsStandardWeight p` when `λ_{2..p+1} = 2` and `λ_{p+2..} ≥ 3`.
* `realize_sharpFieldOf_eq_realizeWith`: exact agreement between `Word.realize (sharpFieldOf v L Lθ)`
  and `C84.Word.realizeWith L ⟨v, hv⟩ Lθ` (`c87:aux:W7b-standing` (6)).
* `standing n`: primary convention structure for `c87:aux:W7b-standing`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Cardinality `N_Γ = |Γ'(T)|` and `q`-monotonicity of `Γ'(T)` -/

/-- Cardinality `N_Γ := |Γ'(T)|` of the finite multitype set `Γ'(T)` (`c87:aux:W7b-standing` (3)). -/
noncomputable def NGamma (n q T : ℕ) : ℕ :=
  (GammaPrime n q T).ncard

theorem NGamma_pos (n q T : ℕ) : 0 < NGamma n q T :=
  (Set.ncard_pos (GammaPrime_finite n q T)).mpr (GammaPrime_nonempty n q T)

theorem one_le_NGamma (n q T : ℕ) : 1 ≤ NGamma n q T :=
  NGamma_pos n q T

/-- Antimonotonicity of `GammaPrime n q T` in the form degree `q`. -/
theorem GammaPrime_anti_q {n q₁ q₂ T : ℕ} (hq : q₁ ≤ q₂) :
    GammaPrime n q₂ T ⊆ GammaPrime n q₁ T := by
  intro Λ hΛ
  refine ⟨hΛ.1, ?_, hΛ.2.2.1, hΛ.2.2.2.1, hΛ.2.2.2.2.1, hΛ.2.2.2.2.2⟩
  have hle := hΛ.2.1
  omega

/-- Every sequence in `Γ'(T)` for `q ≥ 1` belongs to the `q = 1` ambient set `GammaPrime n 1 T`
(`Λ.length ≤ n` when `1 ≤ n`), used to state `RescaledClass` independently of `q`. -/
theorem GammaPrime_subset_one {n q T : ℕ} (hq : 1 ≤ q) :
    GammaPrime n q T ⊆ GammaPrime n 1 T :=
  GammaPrime_anti_q hq

/-! ### 2. Extended coordinate weight vector `λ̃` and multi-index weight bridges -/

private theorem list_getLastD_eq_getLast {α : Type*} (l : _root_.List α) (d : α) (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => exact ih (_root_.List.cons_ne_nil b u)

private theorem list_getLast_eq_getElem {α : Type*} (l : _root_.List α) (hl : l ≠ []) :
    l.getLast hl = l[l.length - 1]'(Nat.sub_lt (_root_.List.length_pos_iff.mpr hl) Nat.one_pos) := by
  rw [_root_.List.getLast_eq_getElem]

private theorem list_getLastD_append_singleton {α : Type*} (l : _root_.List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => exact ih

/-- Extended coordinate weight vector `λ̃ = (λ̃_1, …, λ̃_n)` associated to a list
`Λ_ext = (λ_1, …, λ_m)` (`c87:aux:W7b-standing` (5)): `λ̃_j = λ_j` for `j < m` and `λ̃_j = λ_m` for
`j ≥ m` (with junk value `1` when `Λ_ext = []`). -/
def tildeLambdaVec (n : ℕ) (Λ_ext : _root_.List ℝ) : Fin n → ℝ :=
  fun j => Λ_ext.getD j.val (Λ_ext.getLastD 1)

section TildeLambdaAPI

variable {n : ℕ}

@[simp] theorem tildeLambdaVec_nil (j : Fin n) :
    tildeLambdaVec n [] j = 1 := by
  simp [tildeLambdaVec]

theorem tildeLambdaVec_of_lt (Λ_ext : _root_.List ℝ) {j : Fin n} (hj : j.val < Λ_ext.length) :
    tildeLambdaVec n Λ_ext j = Λ_ext[j.val]'hj := by
  simp [tildeLambdaVec, hj]

theorem tildeLambdaVec_of_ge {Λ_ext : _root_.List ℝ} (hne : Λ_ext ≠ []) {j : Fin n}
    (hj : Λ_ext.length ≤ j.val) :
    tildeLambdaVec n Λ_ext j = Λ_ext.getLast hne := by
  have hget : Λ_ext.getD j.val (Λ_ext.getLastD 1) = Λ_ext.getLastD 1 := by
    simp [hj]
  rw [tildeLambdaVec, hget, list_getLastD_eq_getLast Λ_ext 1 hne]

/-- Exact agreement between `tildeLambdaVec n (Λ ++ [lam_next])` and `tildeWeightOf Λ lam_next`
from `Catlin.C87.W7bb.Thm73Setting`. -/
theorem tildeLambdaVec_append_eq_tildeWeightOf (Λ : _root_.List ℝ) (lam_next : ℝ) :
    tildeLambdaVec n (Λ ++ [lam_next]) = tildeWeightOf Λ lam_next := by
  funext j
  by_cases hj : j.val < Λ.length
  · have hj' : j.val < (Λ ++ [lam_next]).length := by simp; omega
    rw [tildeLambdaVec_of_lt _ hj', _root_.List.getElem_append_left hj]
    simp [tildeWeightOf, hj]
  · have hge : Λ.length ≤ j.val := Nat.le_of_not_lt hj
    by_cases heq : j.val = Λ.length
    · have hj' : j.val < (Λ ++ [lam_next]).length := by simp [heq]
      rw [tildeLambdaVec_of_lt _ hj']
      have hval : (Λ ++ [lam_next])[j.val]'hj' = lam_next := by
        simp [_root_.List.getElem_append_right hge, heq]
      rw [hval]
      simp [tildeWeightOf, hj]
    · have hge' : (Λ ++ [lam_next]).length ≤ j.val := by simp; omega
      have hne : Λ ++ [lam_next] ≠ [] := by simp
      rw [tildeLambdaVec_of_ge hne hge', ← list_getLastD_eq_getLast (Λ ++ [lam_next]) 1 hne,
        list_getLastD_append_singleton Λ lam_next 1]
      simp [tildeWeightOf, hj]

/-- Whenever `Λ_ext ≠ []`, `(tildeLambdaVec n Λ_ext j)⁻¹ = listRecip n Λ_ext j`. -/
theorem inv_tildeLambdaVec_eq_listRecip {Λ_ext : _root_.List ℝ} (hne : Λ_ext ≠ []) (j : Fin n) :
    (tildeLambdaVec n Λ_ext j)⁻¹ = listRecip n Λ_ext j := by
  by_cases hj : j.val < Λ_ext.length
  · rw [tildeLambdaVec_of_lt Λ_ext hj, listRecip_of_lt Λ_ext hj]
  · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hj),
      listRecip_of_ge Λ_ext hne (Nat.le_of_not_lt hj)]

theorem one_div_tildeLambdaVec_eq_listRecip {Λ_ext : _root_.List ℝ} (hne : Λ_ext ≠ [])
    (j : Fin n) :
    1 / tildeLambdaVec n Λ_ext j = listRecip n Λ_ext j := by
  rw [one_div, inv_tildeLambdaVec_eq_listRecip hne j]

/-- `|ν|_{Λ̃} = ∑_j ν_j / λ̃_j` agrees identically with `listWt Λ_ext ν` whenever `Λ_ext ≠ []`
(`c87:aux:W7b-standing` (5)). -/
theorem listWt_eq_sum_div_tildeLambdaVec {Λ_ext : _root_.List ℝ} (hne : Λ_ext ≠ [])
    (ν : Fin n → ℕ) :
    listWt Λ_ext ν = ∑ j : Fin n, (ν j : ℝ) / tildeLambdaVec n Λ_ext j := by
  unfold listWt
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← inv_tildeLambdaVec_eq_listRecip hne j, div_eq_mul_inv]

/-- `tailAbs v (α + β)` (`|α + β|''` in `W7a`/`W7b`) equals `C84.W4.tailDeg v α β`. -/
theorem tailAbs_add_eq_tailDeg (v : ℕ) (α β : Fin n → ℕ) :
    tailAbs v (α + β) = C84.W4.tailDeg v α β := by
  unfold tailAbs C84.W4.tailDeg
  rw [Finset.sum_filter]
  rfl

end TildeLambdaAPI

/-! ### 3. Promotion `Γ'(T) → C84.Weight n` and `Word.realizeWith` bridge -/

theorem one_le_tildeLambdaVec_of_mem_GammaPrime {n q T : ℕ} {Λ_ext : _root_.List ℝ}
    (hΛ : Λ_ext ∈ GammaPrime n q T) (j : Fin n) :
    1 ≤ tildeLambdaVec n Λ_ext j := by
  have hne := ne_nil_of_mem_GammaPrime hΛ
  by_cases hj : j.val < Λ_ext.length
  · rw [tildeLambdaVec_of_lt Λ_ext hj]
    exact one_le_entry_of_mem_GammaPrime hΛ j.val hj
  · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hj), list_getLast_eq_getElem Λ_ext hne]
    exact one_le_entry_of_mem_GammaPrime hΛ _ _

theorem tildeLambdaVec_pos_of_mem_GammaPrime {n q T : ℕ} {Λ_ext : _root_.List ℝ}
    (hΛ : Λ_ext ∈ GammaPrime n q T) (j : Fin n) :
    0 < tildeLambdaVec n Λ_ext j :=
  lt_of_lt_of_le zero_lt_one (one_le_tildeLambdaVec_of_mem_GammaPrime hΛ j)

theorem isWeightTuple_of_mem_GammaPrime {n q T : ℕ} {Λ_ext : _root_.List ℝ}
    (hΛ : Λ_ext ∈ GammaPrime n q T) :
    C84.IsWeightTuple (fun j : Fin n => ((tildeLambdaVec n Λ_ext j : ℝ) : WithTop ℝ)) := by
  have hne : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ
  have hlen1 : 1 ≤ Λ_ext.length := hΛ.1
  refine ⟨fun j => ?_, fun i j hij => ?_, fun k => Or.inr ?_⟩
  · exact WithTop.coe_le_coe.mpr (one_le_tildeLambdaVec_of_mem_GammaPrime hΛ j)
  · rw [WithTop.coe_le_coe]
    by_cases hj : j.val < Λ_ext.length
    · have hi : i.val < Λ_ext.length := Nat.lt_of_le_of_lt hij hj
      rw [tildeLambdaVec_of_lt Λ_ext hi, tildeLambdaVec_of_lt Λ_ext hj]
      exact mono_of_mem_GammaPrime hΛ hi hj hij
    · by_cases hi : i.val < Λ_ext.length
      · rw [tildeLambdaVec_of_lt Λ_ext hi, tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hj),
          list_getLast_eq_getElem Λ_ext hne]
        exact mono_of_mem_GammaPrime hΛ hi _ (by omega)
      · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hi),
          tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hj)]
  · by_cases hk0 : k.val = 0
    · refine ⟨Pi.single k 1, by simp, ?_⟩
      have hk_mem : k ∈ Finset.Iic k := Finset.mem_Iic.mpr le_rfl
      rw [Finset.sum_eq_single k]
      · have hval1 : tildeLambdaVec n Λ_ext k = 1 := by
          have hk_lt : k.val < Λ_ext.length := by omega
          rw [tildeLambdaVec_of_lt Λ_ext hk_lt]
          simpa [hk0] using hΛ.2.2.1 (by omega)
        dsimp only
        rw [Pi.single_eq_same, Nat.cast_one, one_mul, hval1, C84.wtRecip_coe, inv_one]
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · intro hnot
        exact False.elim (hnot hk_mem)
    · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
      by_cases hk_lt : k.val < Λ_ext.length
      · obtain ⟨a₀, ha₀_pos, ha₀_sum⟩ := hΛ.2.2.2.2.2 k.val hk1 hk_lt
        let a : Fin n → ℕ := fun j => if 1 ≤ j.val ∧ j.val ≤ k.val then a₀ j.val else 0
        refine ⟨a, by simp [a, hk1, ha₀_pos], ?_⟩
        calc (∑ j ∈ Finset.Iic k, (a j : ℝ) * C84.wtRecip ((tildeLambdaVec n Λ_ext j : ℝ) : WithTop ℝ))
            = ∑ m ∈ Finset.Icc 1 k.val, (a₀ m : ℝ) / Λ_ext.getD m 0 := by
              have hfilter :
                  (∑ j ∈ Finset.Iic k,
                    (a j : ℝ) * C84.wtRecip ((tildeLambdaVec n Λ_ext j : ℝ) : WithTop ℝ)) =
                  ∑ j ∈ (Finset.Iic k).filter (fun j : Fin n => 1 ≤ j.val),
                    (a₀ j.val : ℝ) * (tildeLambdaVec n Λ_ext j)⁻¹ := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjk : j.val ≤ k.val := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)
                by_cases hj1 : 1 ≤ j.val
                · simp only [a, hj1, hjk, and_self, ↓reduceIte, C84.wtRecip_coe]
                · simp [a, hj1]
              rw [hfilter]
              refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
              · intro j hj
                obtain ⟨hjk, hj1⟩ := Finset.mem_filter.mp hj
                exact Finset.mem_Icc.mpr ⟨hj1, Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hjk)⟩
              · intro j₁ _ j₂ _ heq
                exact Fin.ext heq
              · intro m hm
                obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
                have hmn : m < n := Nat.lt_of_le_of_lt hmk k.isLt
                exact ⟨⟨m, hmn⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr hmk), hm1⟩, rfl⟩
              · intro j hj
                obtain ⟨hjk, _⟩ := Finset.mem_filter.mp hj
                have hj_lt : j.val < Λ_ext.length :=
                  Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hjk)) hk_lt
                have hget : Λ_ext.getD j.val 0 = Λ_ext[j.val]'hj_lt := by simp [hj_lt]
                rw [tildeLambdaVec_of_lt Λ_ext hj_lt, hget, div_eq_mul_inv]
          _ = 1 := ha₀_sum
      · have hk_ge : Λ_ext.length ≤ k.val := Nat.le_of_not_lt hk_lt
        by_cases hlen_eq : Λ_ext.length = 1
        · refine ⟨Pi.single k 1, by simp, ?_⟩
          have hk_mem : k ∈ Finset.Iic k := Finset.mem_Iic.mpr le_rfl
          rw [Finset.sum_eq_single k]
          · have hlast1 : tildeLambdaVec n Λ_ext k = 1 := by
              rw [tildeLambdaVec_of_ge hne hk_ge, list_getLast_eq_getElem Λ_ext hne]
              simpa [hlen_eq] using hΛ.2.2.1 (by omega)
            dsimp only
            rw [Pi.single_eq_same, Nat.cast_one, one_mul, hlast1, C84.wtRecip_coe, inv_one]
          · intro j _ hjk
            simp [Pi.single_eq_of_ne hjk]
          · intro hnot
            exact False.elim (hnot hk_mem)
        · have hlen2 : 2 ≤ Λ_ext.length := by omega
          set r := Λ_ext.length - 1
          have hr1 : 1 ≤ r := by omega
          have hr_lt : r < Λ_ext.length := by omega
          obtain ⟨a₀, ha₀_pos, ha₀_sum⟩ := hΛ.2.2.2.2.2 r hr1 hr_lt
          let a : Fin n → ℕ := fun j =>
            if j = k then a₀ r
            else if 1 ≤ j.val ∧ j.val < r then a₀ j.val
            else 0
          refine ⟨a, by simp [a, ha₀_pos], ?_⟩
          have hsplit_sum :
              (∑ m ∈ Finset.Icc 1 r, (a₀ m : ℝ) / Λ_ext.getD m 0) =
                (∑ m ∈ Finset.Ico 1 r, (a₀ m : ℝ) / Λ_ext.getD m 0) +
                  (a₀ r : ℝ) / Λ_ext.getD r 0 := by
            have hins : Finset.Icc 1 r = insert r (Finset.Ico 1 r) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
            have hnot : r ∉ Finset.Ico 1 r := by simp
            rw [hins, Finset.sum_insert hnot, add_comm]
          have hIic_split :
              Finset.Iic k = insert k (Finset.Iio k) := by
            ext j
            simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
            constructor
            · intro hjk
              rcases eq_or_lt_of_le hjk with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr hlt
            · rintro (rfl | hlt)
              · exact le_rfl
              · exact le_of_lt hlt
          rw [hIic_split, Finset.sum_insert (by simp)]
          have hk_term :
              (a k : ℝ) * C84.wtRecip ((tildeLambdaVec n Λ_ext k : ℝ) : WithTop ℝ) =
                (a₀ r : ℝ) / Λ_ext.getD r 0 := by
            have htl : tildeLambdaVec n Λ_ext k = Λ_ext[r]'hr_lt := by
              rw [tildeLambdaVec_of_ge hne hk_ge, list_getLast_eq_getElem Λ_ext hne]
            have hget : Λ_ext.getD r 0 = Λ_ext[r]'hr_lt := by simp [hr_lt]
            simp only [a, ↓reduceIte, htl, hget, C84.wtRecip_coe, div_eq_mul_inv]
          have hrest_term :
              (∑ j ∈ Finset.Iio k,
                (a j : ℝ) * C84.wtRecip ((tildeLambdaVec n Λ_ext j : ℝ) : WithTop ℝ)) =
                ∑ m ∈ Finset.Ico 1 r, (a₀ m : ℝ) / Λ_ext.getD m 0 := by
            have hfilter :
                (∑ j ∈ Finset.Iio k,
                  (a j : ℝ) * C84.wtRecip ((tildeLambdaVec n Λ_ext j : ℝ) : WithTop ℝ)) =
                ∑ j ∈ (Finset.Iio k).filter (fun j : Fin n => 1 ≤ j.val ∧ j.val < r),
                  (a₀ j.val : ℝ) * (tildeLambdaVec n Λ_ext j)⁻¹ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjk : j ≠ k := ne_of_lt (Finset.mem_Iio.mp hj)
              by_cases hjr : 1 ≤ j.val ∧ j.val < r
              · simp only [a, hjk, hjr, and_self, ↓reduceIte, C84.wtRecip_coe]
              · simp [a, hjk, hjr]
            rw [hfilter]
            refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
            · intro j₁ _ j₂ _ heq
              exact Fin.ext heq
            · intro m hm
              obtain ⟨hm1, hmr⟩ := Finset.mem_Ico.mp hm
              have hmk : m < k.val := by omega
              have hmn : m < n := Nat.lt_trans hmk k.isLt
              exact ⟨⟨m, hmn⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hmk, hm1, hmr⟩, rfl⟩
            · intro j hj
              obtain ⟨_, _, hjr⟩ := Finset.mem_filter.mp hj
              have hj_lt : j.val < Λ_ext.length := Nat.lt_trans hjr hr_lt
              have hget : Λ_ext.getD j.val 0 = Λ_ext[j.val]'hj_lt := by simp [hj_lt]
              rw [tildeLambdaVec_of_lt Λ_ext hj_lt, hget, div_eq_mul_inv]
          rw [hk_term, hrest_term, add_comm, ← hsplit_sum]
          exact ha₀_sum

/-- Canonical promotion of `Λ_ext ∈ GammaPrime n q T` to a Catlin 1984 weight `C84.Weight n`
(`c87:aux:W7b-standing` (5), `c87:aux:W7b-interface-1984`). -/
noncomputable def c84WeightOfGammaPrime {n q T : ℕ} {Λ_ext : _root_.List ℝ}
    (hΛ : Λ_ext ∈ GammaPrime n q T) : C84.Weight n :=
  C84.Weight.ofIsWeightTuple (isWeightTuple_of_mem_GammaPrime hΛ)

section C84WeightBridgeAPI

variable {n q T : ℕ} {Λ_ext : _root_.List ℝ}

@[simp] theorem c84WeightOfGammaPrime_apply (hΛ : Λ_ext ∈ GammaPrime n q T) (j : Fin n) :
    c84WeightOfGammaPrime hΛ j = ((tildeLambdaVec n Λ_ext j : ℝ) : WithTop ℝ) := rfl

theorem c84WeightOfGammaPrime_isFinite (hΛ : Λ_ext ∈ GammaPrime n q T) :
    (c84WeightOfGammaPrime hΛ).IsFinite :=
  fun _ => WithTop.coe_ne_top

@[simp] theorem c84WeightOfGammaPrime_recip (hΛ : Λ_ext ∈ GammaPrime n q T) :
    (c84WeightOfGammaPrime hΛ).recip = listRecip n Λ_ext := by
  funext j
  change C84.wtRecip ((tildeLambdaVec n Λ_ext j : ℝ) : WithTop ℝ) = listRecip n Λ_ext j
  rw [C84.wtRecip_coe, inv_tildeLambdaVec_eq_listRecip (ne_nil_of_mem_GammaPrime hΛ) j]

@[simp] theorem c84WeightOfGammaPrime_toRealTuple (hΛ : Λ_ext ∈ GammaPrime n q T) :
    (c84WeightOfGammaPrime hΛ).toRealTuple = tildeLambdaVec n Λ_ext := by
  funext j
  rw [C84.Weight.toRealTuple, c84WeightOfGammaPrime_recip,
    ← inv_tildeLambdaVec_eq_listRecip (ne_nil_of_mem_GammaPrime hΛ) j, inv_inv]

theorem c84WeightOfGammaPrime_inGammaNV (hΛ : Λ_ext ∈ GammaPrime n q T) :
    (c84WeightOfGammaPrime hΛ).InGammaNV Λ_ext.length := by
  have hne := ne_nil_of_mem_GammaPrime hΛ
  have hval : ∀ j : Fin n, Λ_ext.length - 1 ≤ j.val →
      tildeLambdaVec n Λ_ext j = Λ_ext.getLast hne := by
    intro j hj
    by_cases hlt : j.val < Λ_ext.length
    · have heq : j.val = Λ_ext.length - 1 := by omega
      rw [tildeLambdaVec_of_lt Λ_ext hlt, list_getLast_eq_getElem Λ_ext hne]
      congr 1
    · exact tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hlt)
  intro i j hi hj
  simp [c84WeightOfGammaPrime_apply, hval i hi, hval j hj]

/-- When `Λ_ext ∈ GammaPrime n q T` has length `≥ p + 2`, `λ_{2..p+1} = 2`, and `λ_{p+2} ≥ 3`,
the promoted weight `c84WeightOfGammaPrime hΛ` satisfies `C84.IsStandardWeight p`. -/
theorem c84WeightOfGammaPrime_isStandardWeight {p : ℕ} (hΛ : Λ_ext ∈ GammaPrime n q T)
    (hlen : p + 2 ≤ Λ_ext.length)
    (htwo : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2)
    (hge3 : 3 ≤ Λ_ext[p + 1]'(by omega)) :
    C84.IsStandardWeight p (c84WeightOfGammaPrime hΛ) := by
  refine ⟨c84WeightOfGammaPrime_isFinite hΛ, ⟨?_, ?_⟩, ?_⟩
  · intro hn0
    have h0 : 0 < Λ_ext.length := by omega
    rw [c84WeightOfGammaPrime_apply, tildeLambdaVec_of_lt Λ_ext h0, hΛ.2.2.1 h0]
    norm_cast
  · intro j hj1 hjp
    have hj_lt : j.val < Λ_ext.length := by omega
    rw [c84WeightOfGammaPrime_apply, tildeLambdaVec_of_lt Λ_ext hj_lt, htwo j.val hj_lt hj1 hjp]
    norm_cast
  · intro j hjp
    have hne := ne_nil_of_mem_GammaPrime hΛ
    rw [c84WeightOfGammaPrime_apply, WithTop.coe_le_coe]
    by_cases hj_lt : j.val < Λ_ext.length
    · rw [tildeLambdaVec_of_lt Λ_ext hj_lt]
      exact hge3.trans (mono_of_mem_GammaPrime hΛ (by omega) hj_lt hjp)
    · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hj_lt), list_getLast_eq_getElem Λ_ext hne]
      exact hge3.trans (mono_of_mem_GammaPrime hΛ (by omega) _ (by omega))

end C84WeightBridgeAPI

/-- Realizing a word `w` with `sharpFieldOf v LPrime Lθ` agrees identically with
`C84.Word.realizeWith LPrime ⟨v, hv⟩ Lθ w` (`c87:aux:W7b-standing` (6): the index of `L_θ, L̄_θ`
is `v + 1`, i.e., `0`-based `v`). -/
theorem realize_sharpFieldOf_eq_realizeWith {n v : ℕ} (hv : v < n)
    (LPrime : Fin n → VField n) (Lθ : VField n) (w : C84.Word n) :
    C84.Word.realize (sharpFieldOf v LPrime Lθ) w =
      C84.Word.realizeWith LPrime ⟨v, hv⟩ Lθ w := by
  have hupd : sharpFieldOf v LPrime Lθ = Function.update LPrime ⟨v, hv⟩ Lθ := by
    funext j
    by_cases hj : j = ⟨v, hv⟩
    · subst hj; simp [sharpFieldOf]
    · have hjv : j.val ≠ v := fun h => hj (Fin.ext h)
      simp [sharpFieldOf, hj, hjv]
  rw [C84.Word.realizeWith, hupd]

/-! ### 4. Primary convention node `Catlin.C87.W7b.standing` (`c87:aux:W7b-standing`) -/

/-- [c87:aux:W7b-standing] Standing ambient data for Chapters `W7ba`–`W7bc` (Catlin 1987, §§7–8,
Convention 30.1): ambient dimension `n ≥ 2`, form degree `1 ≤ q ≤ n - 1`, local smooth
Levi-pseudoconvex boundary data `(Ω, U₀, r)` around `z₀ ∈ U₀ ∩ bΩ`, and finite `q`-type
`D_q(z₀) < ∞`. -/
structure standing (n : ℕ) where
  /-- Form degree `q` (`1 ≤ q ≤ n - 1`). -/
  q : ℕ
  /-- Ambient dimension satisfies `2 ≤ n`. -/
  two_le_n : 2 ≤ n
  /-- Form degree satisfies `1 ≤ q`. -/
  one_le_q : 1 ≤ q
  /-- Non-trivial top dimension bound `q ≤ n - 1` (so `d = n - q + 1 ≥ 2`). -/
  q_le_n_sub_one : q ≤ n - 1
  /-- Ambient domain `Ω ⊆ ℂⁿ`. -/
  Ω : Set (Cn n)
  /-- Open chart neighbourhood `U₀ ⊆ ℂⁿ` of `z₀`. -/
  U₀ : Set (Cn n)
  /-- Smooth local defining function `r : ℂⁿ → ℝ` of `Ω` on `U₀`. -/
  r : Cn n → ℝ
  /-- `r` is a smooth local defining function of `Ω` on `U₀`. -/
  isDefiningOn : IsDefiningOn Ω U₀ r
  /-- `bΩ ∩ U₀` is Levi pseudoconvex (`LeviPscOn r U₀`). -/
  leviPscOn : LeviPscOn r U₀
  /-- Reference boundary point `z₀ ∈ U₀ ∩ bΩ`. -/
  z₀ : Cn n
  /-- `z₀ ∈ U₀`. -/
  z₀_mem_U₀ : z₀ ∈ U₀
  /-- `z₀ ∈ bΩ` (`frontier Ω`). -/
  z₀_mem_frontier : z₀ ∈ frontier Ω
  /-- Finite `q`-type hypothesis `D_q(z₀) < ∞` (`c87:def:Dq`). -/
  Dq_lt_top : Dq r z₀ q < ⊤

namespace standing

variable {n : ℕ}

theorem one_le_n (S : standing n) : 1 ≤ n :=
  Nat.le_trans (by decide : 1 ≤ 2) S.two_le_n

theorem n_pos (S : standing n) : 0 < n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_two S.two_le_n

theorem q_lt_n (S : standing n) : S.q < n := by
  have hn := S.two_le_n
  have hq := S.q_le_n_sub_one
  omega

theorem q_le_n (S : standing n) : S.q ≤ n :=
  Nat.le_of_lt S.q_lt_n

theorem toNotation (S : standing n) : Notation n S.q :=
  ⟨S.two_le_n, S.one_le_q, S.q_le_n⟩

/-- Integer `T₀ := ⌊2 (D_q(z₀) / 2)^{n - q} + 1⌋` (`c87:aux:W7b-standing` (2)). -/
noncomputable def T₀ (S : standing n) : ℕ :=
  W7a.T0 S.r S.z₀ S.q

/-- Jet truncation order `T := T₀ + n` (`c87:aux:W7b-standing` (2)). -/
noncomputable def T (S : standing n) : ℕ :=
  W7a.T S.r S.z₀ S.q

/-- Top boundary-system dimension `d := n - q + 1` (`c87:aux:W7b-standing` (2)). -/
def d (S : standing n) : ℕ :=
  n - S.q + 1

/-- Cardinality `N_Γ := |Γ'(T)|` (`c87:aux:W7b-standing` (3)). -/
noncomputable def NGammaVal (S : standing n) : ℕ :=
  NGamma n S.q S.T

theorem toT0Params (S : standing n) : W7a.T0Params n S.q S.T₀ S.T :=
  W7a.T0Params.of_Dq S.toNotation S.r S.z₀

theorem one_le_T₀ (S : standing n) : 1 ≤ S.T₀ :=
  S.toT0Params.one_le_T0

theorem T_eq (S : standing n) : S.T = S.T₀ + n := rfl

theorem n_add_one_le_T (S : standing n) : n + 1 ≤ S.T := by
  have h0 := S.one_le_T₀
  have heq := S.T_eq
  omega

theorem three_le_T (S : standing n) : 3 ≤ S.T :=
  S.toT0Params.three_le_T

theorem two_le_T (S : standing n) : 2 ≤ S.T :=
  S.toT0Params.two_le_T

theorem one_le_T (S : standing n) : 1 ≤ S.T :=
  S.toT0Params.one_le_T

theorem two_le_d (S : standing n) : 2 ≤ S.d := by
  unfold d
  have hlt := S.q_lt_n
  omega

theorem d_le_n (S : standing n) : S.d ≤ n := by
  unfold d
  have hq1 := S.one_le_q
  have hlt := S.q_lt_n
  omega

theorem NGammaVal_pos (S : standing n) : 0 < S.NGammaVal :=
  NGamma_pos n S.q S.T

theorem r_z₀_eq_zero (S : standing n) : S.r S.z₀ = 0 :=
  (S.isDefiningOn.mem_frontier_iff_eq_zero S.z₀_mem_U₀).mp S.z₀_mem_frontier

theorem toW6Setting (S : standing n) : W6.setting n S.q S.Ω S.U₀ S.z₀ S.r where
  hq_pos := S.one_le_q
  hq_le := S.q_le_n
  mem_nhd := S.z₀_mem_U₀
  mem_frontier := S.z₀_mem_frontier
  isDefiningOn := S.isDefiningOn

/-- Instantiate `Catlin.C87.StandingData n` (`c87:conv:W7a-data`) from `S : standing n` at any
scale parameter `δ₀ ∈ (0, 1)` and boundary point `z₀' ∈ U₀ ∩ bΩ`. -/
noncomputable def toStandingData (S : standing n) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    (z₀' : Cn n) (hzU : z₀' ∈ S.U₀) (hzf : z₀' ∈ frontier S.Ω) : StandingData n where
  q := S.q
  T₀ := S.T₀
  T := S.T
  params := S.toT0Params
  δ₀ := δ₀
  δ₀_pos := hδ₀_pos
  δ₀_lt_one := hδ₀_lt
  Ω := S.Ω
  U₀ := S.U₀
  r := S.r
  isDefiningOn := S.isDefiningOn
  leviPscOn := S.leviPscOn
  z₀' := z₀'
  z₀'_mem_U₀ := hzU
  z₀'_mem_frontier := hzf

/-- Instantiate `StandingData n` at the reference point `z₀` itself. -/
noncomputable def toStandingDataAtBase (S : standing n) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀_lt : δ₀ < 1) : StandingData n :=
  S.toStandingData hδ₀_pos hδ₀_lt S.z₀ S.z₀_mem_U₀ S.z₀_mem_frontier

end standing

end Catlin.C87.W7b
