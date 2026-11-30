import Catlin.C84.W3c.MapPhi

/-!
# Catlin.C84.W3c.DefMu

The integer `μ` (`Catlin.C84.W3.defMu`, blueprint `c84:aux:W3-def-mu`, Catlin 1984 (7.8)–(7.9),
p. 567), the expansion coefficients `d_i` of `∂/∂w_{j_1} = ∑_{i=p+2}^μ d_i L'_i(0)`, and
*property `(j)`* for words and lists of complex vector fields, together with the companion index
finder `defNu` for `c84:aux:W3-nu` and `c84:aux:W3-def-barlambda`.

## Index & Weight Conventions
* Coordinates and vector fields `(L'_i)_{i : Fin n}` on `ℂⁿ = Cn n` are `0`-indexed: blueprint
  `L'_{p+2}, …, L'_m` correspond to `i : Fin n` with `p + 1 ≤ i.val ∧ i.val < m`
  (`fieldZeroFinset n p m`).
* Following `BoundarySystem`, `InGammaNV`, and `W4.extendWeight`, `defMu p L' j₁ : ℕ` returns the
  1-based blueprint integer `μ` (`p + 2 ≤ μ ≤ n` whenever `e_{j_1} ∈ span {L'_{p+2}(0), …, L'_n(0)}`;
  defaults to `n` otherwise), so the slice ambient space of `c84:aux:W3-def-slice` is `Cn (μ - 1)`
  and `barLambdaWeight` in `Catlin.C84.W3c.BarLambda` has type `Weight (μ - 1)`.
* Reciprocal weights `recip : Fin n → ℝ` satisfy `recip k = 1 / λ_k` (e.g. `Λ.recip` for
  `Λ : Weight n`), so `1 / min(λ_k, λ_j) = max (recip k) (recip j)` with no division by zero.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

variable {n : ℕ}

/-! ## 1. Span of `{L'_{p+2}(0), …, L'_m(0)}` and the integer `μ` (`c84:aux:W3-def-mu`, (7.8)) -/

/-- `0`-based index set `{i : Fin n | p + 1 ≤ i.val ∧ i.val < m}` corresponding to blueprint
indices `{p + 2, …, m}`. -/
def fieldZeroFinset (n p m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => p + 1 ≤ i.val ∧ i.val < m

@[simp] theorem mem_fieldZeroFinset_iff {n p m : ℕ} {i : Fin n} :
    i ∈ fieldZeroFinset n p m ↔ p + 1 ≤ i.val ∧ i.val < m := by
  simp [fieldZeroFinset]

theorem fieldZeroFinset_mono {n p m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    fieldZeroFinset n p m₁ ⊆ fieldZeroFinset n p m₂ := by
  intro i hi
  rw [mem_fieldZeroFinset_iff] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 h⟩

theorem fieldZeroFinset_eq_empty_of_le {n p m : ℕ} (h : m ≤ p + 1) :
    fieldZeroFinset n p m = ∅ := by
  ext i
  simp only [mem_fieldZeroFinset_iff, Finset.notMem_empty, iff_false]
  omega

theorem mem_fieldZeroFinset_sub_one_iff {n p μ : ℕ} {i : Fin n} :
    i ∈ fieldZeroFinset n p (μ - 1) ↔ p + 1 ≤ i.val ∧ i.val + 1 < μ := by
  rw [mem_fieldZeroFinset_iff]
  omega

/-- Complex subspace `span_ℂ {L'_{p+2}(0), …, L'_m(0)} ≤ ℂⁿ` (`c84:aux:W3-def-mu`, (7.8)). -/
noncomputable def fieldZeroSpan (p m : ℕ) (L' : Fin n → VField n) : Submodule ℂ (Cn n) :=
  Submodule.span ℂ ((fun i : Fin n => L' i 0) '' (↑(fieldZeroFinset n p m) : Set (Fin n)))

private theorem mem_span_image_finset_iff (S : Finset (Fin n)) (v : Fin n → Cn n) (x : Cn n) :
    x ∈ Submodule.span ℂ (v '' (↑S : Set (Fin n))) ↔
      ∃ d : Fin n → ℂ, (∀ i ∉ S, d i = 0) ∧ x = ∑ i ∈ S, d i • v i := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
      simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot,
        Finset.sum_empty]
      exact ⟨fun hx => ⟨0, fun _ _ => rfl, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
  | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, Submodule.mem_sup]
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        rw [Submodule.mem_span_singleton] at hy
        rcases hy with ⟨t, rfl⟩
        rcases (ih z).mp hz with ⟨d₀, hd₀_out, rfl⟩
        let d : Fin n → ℂ := fun i => if i = a then t else d₀ i
        refine ⟨d, ?_, ?_⟩
        · intro i hi
          have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
          have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
          simp [d, hia, hd₀_out i his]
        · rw [Finset.sum_insert ha]
          have hda : d a = t := by simp [d]
          rw [hda]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [d, hia]
      · rintro ⟨d, _, rfl⟩
        rw [Finset.sum_insert ha]
        refine ⟨d a • v a, Submodule.mem_span_singleton.mpr ⟨d a, rfl⟩,
          ∑ i ∈ s, d i • v i, ?_, rfl⟩
        refine (ih _).mpr ⟨fun i => if i ∈ s then d i else 0, fun i hi => by simp [hi], ?_⟩
        exact Finset.sum_congr rfl fun i hi => by simp [hi]

theorem mem_fieldZeroSpan_iff {p m : ℕ} {L' : Fin n → VField n} {x : Cn n} :
    x ∈ fieldZeroSpan p m L' ↔
      ∃ d : Fin n → ℂ, (∀ i ∉ fieldZeroFinset n p m, d i = 0) ∧
        x = ∑ i : Fin n, d i • L' i 0 := by
  rw [fieldZeroSpan, mem_span_image_finset_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, hd, ?_⟩
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hd i hi]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, hd, ?_⟩
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hd i hi]).symm

theorem fieldZeroSpan_mono {p m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (L' : Fin n → VField n) :
    fieldZeroSpan p m₁ L' ≤ fieldZeroSpan p m₂ L' :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (fieldZeroFinset_mono h)))

theorem fieldZeroSpan_eq_bot_of_le {p m : ℕ} (h : m ≤ p + 1) (L' : Fin n → VField n) :
    fieldZeroSpan p m L' = ⊥ := by
  simp [fieldZeroSpan, fieldZeroFinset_eq_empty_of_le h]

theorem cn_e_ne_zero (j₁ : Fin n) : (Cn.e j₁ : Cn n) ≠ 0 := by
  intro h0
  have h1 : (Cn.e j₁ : Cn n) j₁ = (0 : Cn n) j₁ := congrArg (fun v : Cn n => v j₁) h0
  simp at h1

theorem cn_e_notMem_fieldZeroSpan_of_le {p m : ℕ} (h : m ≤ p + 1) (L' : Fin n → VField n)
    (j₁ : Fin n) :
    (Cn.e j₁ : Cn n) ∉ fieldZeroSpan p m L' := by
  rw [fieldZeroSpan_eq_bot_of_le h, Submodule.mem_bot]
  exact cn_e_ne_zero j₁

open Classical in
/-- [c84:aux:W3-def-mu] The least integer `μ` (`p + 2 ≤ μ ≤ n` in 1-based blueprint indexing)
such that `∂/∂w_{j_1} = e_{j_1} ∈ span_ℂ {L'_{p+2}(0), …, L'_μ(0)}` (Catlin 1984 (7.8), p. 567;
returns `n` if `e_{j_1} ∉ span_ℂ {L'_{p+2}(0), …, L'_n(0)}`). -/
noncomputable def defMu (p : ℕ) (L' : Fin n → VField n) (j₁ : Fin n) : ℕ :=
  if h : ∃ m : ℕ, m ≤ n ∧ (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p m L' then Nat.find h else n

/-- Convenience wrapper computing `defMu` directly from `(p, D, recip, L_n)` via `fieldLPrime` and
`orbitFirstIdx` (`0` when `n = 0`). -/
noncomputable def defMuOfSystem (p : ℕ) (D : BoundaryData n) (recip : Fin n → ℝ)
    (L_n : VField n) : ℕ :=
  if hn : 0 < n then defMu p (fieldLPrime D recip L_n) (orbitFirstIdx hn recip L_n) else 0

theorem defMu_le_n (p : ℕ) (L' : Fin n → VField n) (j₁ : Fin n) :
    defMu p L' j₁ ≤ n := by
  classical
  by_cases h : ∃ m : ℕ, m ≤ n ∧ (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p m L'
  · simp only [defMu, h, ↓reduceDIte]
    exact (Nat.find_spec h).1
  · simp [defMu, h]

theorem defMu_eq_n_of_notMem {p : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    (hnot : (Cn.e j₁ : Cn n) ∉ fieldZeroSpan p n L') :
    defMu p L' j₁ = n := by
  classical
  have hno : ¬ ∃ m : ℕ, m ≤ n ∧ (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p m L' := by
    rintro ⟨m, hmn, hm⟩
    exact hnot (fieldZeroSpan_mono hmn L' hm)
  simp [defMu, hno]

theorem mem_fieldZeroSpan_defMu {p : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    (h : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L') :
    (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p (defMu p L' j₁) L' := by
  classical
  have hex : ∃ m : ℕ, m ≤ n ∧ (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p m L' := ⟨n, le_rfl, h⟩
  simp only [defMu, hex, ↓reduceDIte]
  exact (Nat.find_spec hex).2

/-- Unconditional minimality: for every `m < defMu p L' j₁`, `e_{j_1} ∉ fieldZeroSpan p m L'`. -/
theorem notMem_fieldZeroSpan_of_lt_defMu {p : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    {m : ℕ} (hm : m < defMu p L' j₁) :
    (Cn.e j₁ : Cn n) ∉ fieldZeroSpan p m L' := by
  classical
  by_cases hex : ∃ k : ℕ, k ≤ n ∧ (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p k L'
  · simp only [defMu, hex, ↓reduceDIte] at hm
    have hmn : m ≤ n := le_trans (le_of_lt hm) (Nat.find_spec hex).1
    intro hmem
    exact Nat.find_min hex hm ⟨hmn, hmem⟩
  · simp only [defMu, hex, ↓reduceDIte] at hm
    intro hmem
    exact hex ⟨m, le_of_lt hm, hmem⟩

theorem defMu_le_of_mem {p m : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    (hmem : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p m L') :
    defMu p L' j₁ ≤ m := by
  by_contra hlt
  exact notMem_fieldZeroSpan_of_lt_defMu (lt_of_not_ge hlt) hmem

theorem two_add_p_le_defMu {p : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    (h : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L') :
    p + 2 ≤ defMu p L' j₁ := by
  by_contra hlt
  have hle : defMu p L' j₁ ≤ p + 1 := by omega
  exact cn_e_notMem_fieldZeroSpan_of_le hle L' j₁ (mem_fieldZeroSpan_defMu h)

theorem defMu_eq_iff {p m : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    (h : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L') :
    defMu p L' j₁ = m ↔
      (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p m L' ∧
        ∀ k < m, (Cn.e j₁ : Cn n) ∉ fieldZeroSpan p k L' := by
  constructor
  · rintro rfl
    exact ⟨mem_fieldZeroSpan_defMu h, fun _ hk => notMem_fieldZeroSpan_of_lt_defMu hk⟩
  · rintro ⟨hmem, hmin⟩
    apply le_antisymm (defMu_le_of_mem hmem)
    by_contra hlt
    exact hmin (defMu p L' j₁) (lt_of_not_ge hlt) (mem_fieldZeroSpan_defMu h)

/-! ## 2. Expansion coefficients `d_i` in Catlin (7.8) -/

open Classical in
/-- Coefficients `d : Fin n → ℂ` of `∂/∂w_{j_1} = ∑_{i=p+2}^μ d_i L'_i(0)` (Catlin 1984 (7.8),
supported on `fieldZeroFinset n p (defMu p L' j₁)`; `0` if `e_{j_1} ∉ fieldZeroSpan p n L'`). -/
noncomputable def defMuCoeff (p : ℕ) (L' : Fin n → VField n) (j₁ : Fin n) : Fin n → ℂ :=
  if h : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L' then
    Classical.choose (mem_fieldZeroSpan_iff.mp (mem_fieldZeroSpan_defMu h))
  else 0

theorem defMuCoeff_eq_zero_of_notMem_finset (p : ℕ) (L' : Fin n → VField n) (j₁ : Fin n)
    {i : Fin n} (hi : i ∉ fieldZeroFinset n p (defMu p L' j₁)) :
    defMuCoeff p L' j₁ i = 0 := by
  classical
  by_cases h : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L'
  · simp only [defMuCoeff, h, ↓reduceDIte]
    exact (Classical.choose_spec (mem_fieldZeroSpan_iff.mp (mem_fieldZeroSpan_defMu h))).1 i hi
  · simp [defMuCoeff, h]

theorem defMuCoeff_eq_zero_of_lt (p : ℕ) (L' : Fin n → VField n) (j₁ : Fin n)
    {i : Fin n} (hi : i.val < p + 1) :
    defMuCoeff p L' j₁ i = 0 :=
  defMuCoeff_eq_zero_of_notMem_finset p L' j₁ (by simp; omega)

theorem defMuCoeff_eq_zero_of_ge (p : ℕ) (L' : Fin n → VField n) (j₁ : Fin n)
    {i : Fin n} (hi : defMu p L' j₁ ≤ i.val) :
    defMuCoeff p L' j₁ i = 0 :=
  defMuCoeff_eq_zero_of_notMem_finset p L' j₁ (by simp; omega)

/-- Catlin (7.8): `e_{j_1} = ∑_i d_i L'_i(0)`. -/
theorem eq_sum_defMuCoeff {p : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    (h : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L') :
    (Cn.e j₁ : Cn n) = ∑ i : Fin n, defMuCoeff p L' j₁ i • L' i 0 := by
  classical
  simp only [defMuCoeff, h, ↓reduceDIte]
  exact (Classical.choose_spec (mem_fieldZeroSpan_iff.mp (mem_fieldZeroSpan_defMu h))).2

theorem eq_sum_finset_defMuCoeff {p : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    (h : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L') :
    (Cn.e j₁ : Cn n) =
      ∑ i ∈ fieldZeroFinset n p (defMu p L' j₁), defMuCoeff p L' j₁ i • L' i 0 := by
  rw [eq_sum_defMuCoeff h]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    by simp [defMuCoeff_eq_zero_of_notMem_finset p L' j₁ hi]).symm

/-- Nonvanishing of the top coefficient `d_μ ≠ 0` (`0`-based index `defMu p L' j₁ - 1`) in (7.8),
used in `c84:aux:W3-Lmu-tangent` and `c84:aux:W3-zeta`. -/
theorem defMuCoeff_last_ne_zero {p : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    (h : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L') :
    defMuCoeff p L' j₁
      ⟨defMu p L' j₁ - 1, by
        have h1 := two_add_p_le_defMu h
        have h2 := defMu_le_n p L' j₁
        omega⟩ ≠ 0 := by
  have hge := two_add_p_le_defMu h
  have hle := defMu_le_n p L' j₁
  intro hzero
  have hmem_prev : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p (defMu p L' j₁ - 1) L' := by
    refine mem_fieldZeroSpan_iff.mpr ⟨defMuCoeff p L' j₁, fun i hi => ?_, eq_sum_defMuCoeff h⟩
    by_cases hlt : i.val < p + 1
    · exact defMuCoeff_eq_zero_of_lt p L' j₁ hlt
    · by_cases hge_mu : defMu p L' j₁ ≤ i.val
      · exact defMuCoeff_eq_zero_of_ge p L' j₁ hge_mu
      · have heq_val : i.val = defMu p L' j₁ - 1 := by
          rw [mem_fieldZeroFinset_iff] at hi
          omega
        have hi_eq : i = ⟨defMu p L' j₁ - 1, by omega⟩ := Fin.ext heq_val
        rwa [hi_eq]
  exact notMem_fieldZeroSpan_of_lt_defMu (by omega : defMu p L' j₁ - 1 < defMu p L' j₁) hmem_prev

theorem defMuCoeff_unique {p : ℕ} {L' : Fin n → VField n} {j₁ : Fin n}
    (h : (Cn.e j₁ : Cn n) ∈ fieldZeroSpan p n L')
    (hlin : LinearIndependent ℂ
      (fun i : ↥(fieldZeroFinset n p (defMu p L' j₁)) => L' i.1 0))
    {c : Fin n → ℂ}
    (hc_supp : ∀ i ∉ fieldZeroFinset n p (defMu p L' j₁), c i = 0)
    (hc_sum : (Cn.e j₁ : Cn n) = ∑ i : Fin n, c i • L' i 0) :
    c = defMuCoeff p L' j₁ := by
  let S := fieldZeroFinset n p (defMu p L' j₁)
  have hc_S : ∑ i ∈ S, c i • L' i 0 = ∑ i ∈ S, defMuCoeff p L' j₁ i • L' i 0 := by
    have h1 : ∑ i ∈ S, c i • L' i 0 = ∑ i : Fin n, c i • L' i 0 :=
      Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hc_supp i hi]
    rw [h1, ← hc_sum, eq_sum_finset_defMuCoeff h]
  have hsub : ∑ x : ↥S, c x.1 • L' x.1 0 = ∑ x : ↥S, defMuCoeff p L' j₁ x.1 • L' x.1 0 :=
    (Finset.sum_coe_sort S (fun i => c i • L' i 0)).trans
      (hc_S.trans (Finset.sum_coe_sort S (fun i => defMuCoeff p L' j₁ i • L' i 0)).symm)
  have hdiff : ∑ x : ↥S, (c x.1 - defMuCoeff p L' j₁ x.1) • L' x.1 0 = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [hsub, sub_self]
  have heq_on := (Fintype.linearIndependent_iff.mp hlin)
    (fun x : ↥S => c x.1 - defMuCoeff p L' j₁ x.1) hdiff
  funext i
  by_cases hi : i ∈ S
  · exact sub_eq_zero.mp (heq_on ⟨i, hi⟩)
  · rw [hc_supp i hi, defMuCoeff_eq_zero_of_notMem_finset p L' j₁ hi]

/-! ## 3. Word letter-count utilities and Property `(j)` (Catlin 1984 (7.9)) -/

@[simp] theorem Word.countIdx_nil (k : Fin n) : Word.countIdx ([] : Word n) k = 0 := rfl

theorem Word.countIdx_cons (xb : Fin n × Bool) (w : Word n) (k : Fin n) :
    Word.countIdx (xb :: w) k = (if xb.1 = k then 1 else 0) + Word.countIdx w k := by
  unfold Word.countIdx
  by_cases h : xb.1 = k
  · simp [h]
    omega
  · simp [h]

theorem Word.countIdx_eq_zero_of_forall_ne {w : Word n} {k : Fin n}
    (h : ∀ x ∈ w, x.1 ≠ k) :
    Word.countIdx w k = 0 := by
  induction w with
  | nil => rfl
  | cons xb rest ih =>
      rw [Word.countIdx_cons]
      have h1 : xb.1 ≠ k := h xb (by simp)
      have h2 : Word.countIdx rest k = 0 := ih fun x hx => h x (by simp [hx])
      simp [h1, h2]

theorem Word.exists_mem_of_countIdx_pos {w : Word n} {k : Fin n} (h : 0 < w.countIdx k) :
    ∃ x ∈ w, x.1 = k := by
  by_contra hno
  have h0 := Word.countIdx_eq_zero_of_forall_ne (fun x hx hxk => hno ⟨x, hx, hxk⟩)
  omega

theorem Word.countIdx_pos_of_mem {w : Word n} {xb : Fin n × Bool} (h : xb ∈ w) :
    0 < w.countIdx xb.1 := by
  induction w with
  | nil => cases h
  | cons y rest ih =>
      rw [Word.countIdx_cons]
      rcases _root_.List.mem_cons.mp h with rfl | hrest
      · simp
      · have := ih hrest
        omega

theorem Word.sum_countIdx (w : Word n) :
    ∑ k : Fin n, w.countIdx k = w.length := by
  induction w with
  | nil => simp
  | cons xb rest ih =>
      have hstep : ∀ k : Fin n,
          Word.countIdx (xb :: rest) k = (if xb.1 = k then 1 else 0) + Word.countIdx rest k :=
        Word.countIdx_cons xb rest
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change 1 + ∑ k : Fin n, Word.countIdx rest k = rest.length + 1
      rw [ih]
      omega

theorem Word.sum_countIdx_finset_of_subset {w : Word n} {S : Finset (Fin n)}
    (h : ∀ x ∈ w, x.1 ∈ S) :
    ∑ k ∈ S, w.countIdx k = w.length := by
  rw [← Word.sum_countIdx w]
  exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk =>
    Word.countIdx_eq_zero_of_forall_ne fun x hx hxk => hk (hxk ▸ h x hx)

/-- Weight sum `∑_{k=p+2}^{μ-1} l_k(w) / min(λ_k, λ_j)` in Catlin (7.9), written in terms of
reciprocal weights `recip : Fin n → ℝ` (`recip k = 1 / λ_k`) as
`∑_{p+1 ≤ k < μ-1} l_k(w) * max(recip k, recip j)` so no division by zero occurs. -/
def propJWeightSum (p μ : ℕ) (recip : Fin n → ℝ) (j : Fin n) (w : Word n) : ℝ :=
  ∑ k ∈ fieldZeroFinset n p (μ - 1), (w.countIdx k : ℝ) * max (recip k) (recip j)

theorem propJWeightSum_nonneg (p μ : ℕ) {recip : Fin n → ℝ} (hrecip : ∀ k, 0 ≤ recip k)
    (j : Fin n) (w : Word n) :
    0 ≤ propJWeightSum p μ recip j w :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (Nat.cast_nonneg _) (le_trans (hrecip k) (le_max_left _ _))

/-- Equivalence of `propJWeightSum` with the blueprint formula `∑ l_k / min(λ_k, λ_j)` whenever
`lam k > 0` and `recip k = (lam k)⁻¹`. -/
theorem propJWeightSum_eq_sum_div_min (p μ : ℕ) {lam : Fin n → ℝ} (hpos : ∀ k, 0 < lam k)
    (j : Fin n) (w : Word n) :
    propJWeightSum p μ (fun k => (lam k)⁻¹) j w =
      ∑ k ∈ fieldZeroFinset n p (μ - 1), (w.countIdx k : ℝ) / min (lam k) (lam j) := by
  unfold propJWeightSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_eq_mul_inv]
  congr 1
  rcases le_total (lam k) (lam j) with hle | hle
  · have hinv : (lam j)⁻¹ ≤ (lam k)⁻¹ := inv_anti₀ (hpos k) hle
    rw [min_eq_left hle, max_eq_left hinv]
  · have hinv : (lam k)⁻¹ ≤ (lam j)⁻¹ := inv_anti₀ (hpos j) hle
    rw [min_eq_right hle, max_eq_right hinv]

/-- Property `(j)` of `c84:aux:W3-def-mu` (Catlin 1984 (7.9), p. 567) for a `0`-based index
`j : Fin n` (representing blueprint index `j.val + 1 ∈ {p + 2, …, μ - 1}`). -/
def Word.HasPropertyJ (p μ : ℕ) (recip : Fin n → ℝ) (j : Fin n) (w : Word n) : Prop :=
  p + 1 ≤ j.val ∧ j.val + 1 < μ ∧
  2 ≤ w.length ∧ w.IsOrdered ∧
  (∀ x ∈ w, p + 1 ≤ x.1.val ∧ x.1.val + 1 < μ) ∧
  propJWeightSum p μ recip j w < 1

/-- 1-based index wrapper for Property `(j_bp)` (`j_bp ∈ {p + 2, …, μ - 1}`, e.g. `j_bp = ν + 1`
in `c84:aux:W3-nu` and `c84:aux:W3-def-barlambda`). -/
def Word.HasPropertyJNat (p μ j_bp : ℕ) (recip : Fin n → ℝ) (w : Word n) : Prop :=
  ∃ hj : 0 < j_bp ∧ j_bp - 1 < n,
    Word.HasPropertyJ p μ recip ⟨j_bp - 1, hj.2⟩ w

/-- Property `(j)` directly on a list `Ls : _root_.List (CVField n)` of complex vector fields
realized from `L'` (`c84:aux:W3-def-mu`). -/
def HasPropertyJList (p μ : ℕ) (recip : Fin n → ℝ) (L' : Fin n → VField n)
    (j : Fin n) (Ls : _root_.List (CVField n)) : Prop :=
  ∃ w : Word n, Word.HasPropertyJ p μ recip j w ∧ Ls = Word.realize L' w

@[simp] theorem Word.hasPropertyJNat_succ_val_iff (p μ : ℕ) (recip : Fin n → ℝ) (j : Fin n)
    (w : Word n) :
    Word.HasPropertyJNat p μ (j.val + 1) recip w ↔ Word.HasPropertyJ p μ recip j w := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨⟨Nat.succ_pos _, j.isLt⟩, h⟩

theorem Word.hasPropertyJNat_succ_iff (p μ ν : ℕ) (recip : Fin n → ℝ) (w : Word n) :
    Word.HasPropertyJNat p μ (ν + 1) recip w ↔
      ∃ hν : ν < n, Word.HasPropertyJ p μ recip ⟨ν, hν⟩ w := by
  constructor
  · rintro ⟨⟨_, hν⟩, hw⟩
    exact ⟨hν, hw⟩
  · rintro ⟨hν, hw⟩
    exact ⟨⟨Nat.succ_pos _, hν⟩, hw⟩

theorem Word.HasPropertyJ.not_of_mu_le {p μ : ℕ} (hμ : μ ≤ p + 2) (recip : Fin n → ℝ)
    (j : Fin n) (w : Word n) :
    ¬ Word.HasPropertyJ p μ recip j w := by
  rintro ⟨hj1, hj2, _⟩
  omega

theorem Word.HasPropertyJ.mem_fieldZeroFinset {p μ : ℕ} {recip : Fin n → ℝ} {j : Fin n}
    {w : Word n} (hw : Word.HasPropertyJ p μ recip j w) {xb : Fin n × Bool} (hxb : xb ∈ w) :
    xb.1 ∈ fieldZeroFinset n p (μ - 1) :=
  mem_fieldZeroFinset_sub_one_iff.mpr (hw.2.2.2.2.1 xb hxb)

/-- Monotonicity of Property `(j)` when `recip j₂ ≤ recip j₁` (`λ_{j_1} ≤ λ_{j_2}`): if `w` has
property `(j₁)` and `j₂` lies in the valid range `[p+1, μ-2]`, then `w` also has property `(j₂)`. -/
theorem Word.HasPropertyJ.of_recip_le {p μ : ℕ} {recip : Fin n → ℝ} {j₁ j₂ : Fin n}
    {w : Word n} (hw : Word.HasPropertyJ p μ recip j₁ w)
    (hj₂_lo : p + 1 ≤ j₂.val) (hj₂_hi : j₂.val + 1 < μ)
    (hrec : recip j₂ ≤ recip j₁) :
    Word.HasPropertyJ p μ recip j₂ w := by
  rcases hw with ⟨_, _, hlen, hord, hletters, hsum⟩
  refine ⟨hj₂_lo, hj₂_hi, hlen, hord, hletters, lt_of_le_of_lt ?_ hsum⟩
  unfold propJWeightSum
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_left (max_le_max_left (recip k) hrec) (Nat.cast_nonneg _)

/-! ## 4. Non-vanishing on `R` and the companion witness finder `defNu` (`c84:aux:W3-nu`) -/

/-- Predicate that some word `w` with property `(ν + 1)` has `ℒ(w) ∂ρ₁` not identically zero on `R`
(`c84:aux:W3-nu`, `c84:aux:W3-def-barlambda`). -/
def ExistsNonzeroPropJOn (p μ ν : ℕ) (recip : Fin n → ℝ) (L' : Fin n → VField n)
    (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) : Prop :=
  ∃ w : Word n, Word.HasPropertyJNat p μ (ν + 1) recip w ∧
    ∃ z ∈ R, evalListD (cplx ρ₁) (Word.realize L' w) z ≠ 0

open Classical in
/-- Least integer `ν` (`p + 1 ≤ ν` and `ν + 2 ≤ μ`) for which `ExistsNonzeroPropJOn` holds
(`c84:aux:W3-nu`; defaults to `p + 1` if no such `ν` exists). -/
noncomputable def defNu (p μ : ℕ) (recip : Fin n → ℝ) (L' : Fin n → VField n)
    (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) : ℕ :=
  if h : ∃ ν : ℕ, p + 1 ≤ ν ∧ ν + 2 ≤ μ ∧ ExistsNonzeroPropJOn p μ ν recip L' ρ₁ R then
    Nat.find h
  else p + 1

theorem le_defNu (p μ : ℕ) (recip : Fin n → ℝ) (L' : Fin n → VField n)
    (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) :
    p + 1 ≤ defNu p μ recip L' ρ₁ R := by
  classical
  dsimp only [defNu]
  split
  · next h => exact (Nat.find_spec h).1
  · exact le_rfl

theorem defNu_spec {p μ : ℕ} {recip : Fin n → ℝ} {L' : Fin n → VField n}
    {ρ₁ : Cn n → ℝ} {R : Set (Cn n)}
    (h : ∃ ν : ℕ, p + 1 ≤ ν ∧ ν + 2 ≤ μ ∧ ExistsNonzeroPropJOn p μ ν recip L' ρ₁ R) :
    defNu p μ recip L' ρ₁ R + 2 ≤ μ ∧
    ExistsNonzeroPropJOn p μ (defNu p μ recip L' ρ₁ R) recip L' ρ₁ R ∧
    ∀ ν' < defNu p μ recip L' ρ₁ R, p + 1 ≤ ν' → ¬ ExistsNonzeroPropJOn p μ ν' recip L' ρ₁ R := by
  classical
  simp only [defNu, h, ↓reduceDIte]
  refine ⟨(Nat.find_spec h).2.1, (Nat.find_spec h).2.2, fun ν' hlt hlo hex => ?_⟩
  have hnu_hi : ν' + 2 ≤ μ := le_trans (by omega) (Nat.find_spec h).2.1
  exact Nat.find_min h hlt ⟨hlo, hnu_hi, hex⟩

end Catlin.C84.W3
