import Catlin.Core.Basic

/-!
# Catlin.Cited.BasisExtension

Extension of a linearly independent family in `ℂⁿ` to a basis by standard basis vectors in
strictly increasing index order (blueprint leaf `found:basis-extension`, Chapter W1), proved from
Mathlib's Steinitz exchange (`Module.Basis.extendLe`), together with row-space and matrix-block
corollaries for `W1`, `W2`, and `W3`.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.Cited

private theorem strictMono_fin_add_le {m n : ℕ} {j : Fin m → Fin n} (hj : StrictMono j)
    (a : Fin m) : ∀ (d : ℕ) (hd : a.val + d < m),
      (j a).val + d ≤ (j ⟨a.val + d, hd⟩).val
  | 0, _ => by simp
  | d + 1, hd => by
      have hd' : a.val + d < m := by omega
      have ih := strictMono_fin_add_le hj a d hd'
      have hlt : (j ⟨a.val + d, hd'⟩).val < (j ⟨a.val + (d + 1), hd⟩).val :=
        hj (show (⟨a.val + d, hd'⟩ : Fin m) < ⟨a.val + (d + 1), hd⟩ by simp [Fin.lt_def])
      omega

private theorem strictMono_fin_bound {n k : ℕ} (hk : k ≤ n) {j : Fin (n - k) → Fin n}
    (hj : StrictMono j) (i : Fin (n - k)) : (j i).val ≤ k + i.val := by
  have hd : i.val + (n - k - 1 - i.val) < n - k := by omega
  have h1 := strictMono_fin_add_le hj i (n - k - 1 - i.val) hd
  have h2 : (j ⟨i.val + (n - k - 1 - i.val), hd⟩).val < n := (j _).isLt
  omega

private theorem basis_inr_notMem_span_inl {K V κ μ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {v : κ → V} {w : μ → V}
    (b : Module.Basis (κ ⊕ μ) K V) (hb : ⇑b = Sum.elim v w) (i : μ) :
    w i ∉ Submodule.span K (Set.range v) := by
  intro hmem
  have hle : Submodule.span K (Set.range v) ≤
      LinearMap.ker ((Finsupp.lapply (R := K) (Sum.inr i)).comp b.repr.toLinearMap) := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hbm : v m = b (Sum.inl m) := by rw [hb]; rfl
    simp [LinearMap.mem_ker, hbm]
  have hzero : ((Finsupp.lapply (R := K) (Sum.inr i)).comp b.repr.toLinearMap) (w i) = 0 :=
    hle hmem
  have hone : ((Finsupp.lapply (R := K) (Sum.inr i)).comp b.repr.toLinearMap) (w i) = 1 := by
    have hbi : w i = b (Sum.inr i) := by rw [hb]; rfl
    simp [hbi]
  exact one_ne_zero (hone.symm.trans hzero)

private theorem isUnit_matrix_of_row_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ (ι → ℂ)) :
    IsUnit (Matrix.of (fun i j => b i j)) := by
  let e₀ : Module.Basis ι ℂ (ι → ℂ) := Pi.basisFun ℂ ι
  have hmul : e₀.toMatrix b * b.toMatrix e₀ = 1 := e₀.toMatrix_mul_toMatrix_flip b
  have hmul' : b.toMatrix e₀ * e₀.toMatrix b = 1 := b.toMatrix_mul_toMatrix_flip e₀
  have htr : Matrix.transpose (e₀.toMatrix b) = Matrix.of (fun i j => b i j) := by
    ext i j
    simp [e₀, Module.Basis.toMatrix_apply]
  rw [← htr]
  exact ⟨⟨Matrix.transpose (e₀.toMatrix b), Matrix.transpose (b.toMatrix e₀),
    by rw [← Matrix.transpose_mul, hmul', Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]⟩, rfl⟩

private theorem basisExtension_card {K V ι κ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Fintype ι] [LinearOrder ι] [Fintype κ]
    {m l : ℕ} (hm : Fintype.card ι = m) (hl : Fintype.card κ = l)
    (b₀ : Module.Basis ι K V) {v : κ → V} (hv : LinearIndependent K v) :
    l ≤ m ∧ ∃ (j : Fin (m - l) → ι) (b : Module.Basis (κ ⊕ Fin (m - l)) K V),
      StrictMono j ∧ ⇑b = Sum.elim v (fun i => b₀ (j i)) := by
  classical
  let s : Set V := Set.range v
  let t : Set V := s ∪ Set.range b₀
  have hs : LinearIndepOn K id s := hv.linearIndepOn_id
  have hst : s ⊆ t := Set.subset_union_left
  have ht : ⊤ ≤ Submodule.span K t := by
    rw [← b₀.span_eq]
    exact Submodule.span_mono Set.subset_union_right
  let B : Module.Basis (hs.extend hst) K V := Module.Basis.extendLe hs hst ht
  let d : Set V := hs.extend hst \ s
  let J : Finset ι := Finset.univ.filter (fun r => b₀ r ∈ d)
  have hJd : ∀ r : ι, r ∈ J ↔ b₀ r ∈ d := by
    intro r
    simp [J]
  have hd_sub : d ⊆ Set.range b₀ := by
    intro x hx
    rcases hs.extend_subset hst hx.1 with hxs | hxb
    · exact False.elim (hx.2 hxs)
    · exact hxb
  have heJ_bij : Function.Bijective (fun r : J => (⟨b₀ r.1, (hJd r.1).mp r.2⟩ : d)) := by
    refine ⟨fun r₁ r₂ h => Subtype.ext (b₀.injective (congrArg Subtype.val h)), ?_⟩
    intro x
    obtain ⟨r, hr⟩ := hd_sub x.2
    refine ⟨⟨r, (hJd r).mpr (hr.symm ▸ x.2)⟩, Subtype.ext hr⟩
  let eJ : J ≃ d := Equiv.ofBijective _ heJ_bij
  let es : κ ≃ s := Equiv.ofInjective v hv.injective
  let eSum : κ ⊕ J ≃ hs.extend hst :=
    (Equiv.sumCongr es eJ).trans (Equiv.Set.sumDiffSubset (hs.subset_extend hst))
  let B₁ : Module.Basis (κ ⊕ J) K V := B.reindex eSum.symm
  have hcard_eq : Fintype.card (κ ⊕ J) = Fintype.card ι :=
    Fintype.card_eq.mpr ⟨B₁.indexEquiv b₀⟩
  rw [Fintype.card_sum, Fintype.card_coe, hm, hl] at hcard_eq
  have hle : l ≤ m := by omega
  have hJ_card : J.card = m - l := by omega
  let oJ : Fin (m - l) ≃o J := J.orderIsoOfFin hJ_card
  let j : Fin (m - l) → ι := fun i => (oJ i).1
  have hj : StrictMono j := fun a b hab => oJ.strictMono hab
  let B₂ : Module.Basis (κ ⊕ Fin (m - l)) K V :=
    B₁.reindex (Equiv.sumCongr (Equiv.refl κ) oJ.toEquiv.symm)
  refine ⟨hle, j, B₂, hj, ?_⟩
  funext x
  cases x with
  | inl c =>
      simp [B₂, B₁, B, eSum, es]
      rfl
  | inr i =>
      simp [B₂, B₁, B, eSum, eJ, j]
      rfl

/-- [found:basis-extension] If `v₀, …, v_{k-1} ∈ ℂⁿ` are `ℂ`-linearly independent, there are
strictly increasing indices `j₀ < ⋯ < j_{n-k-1}` in `Fin n` such that
`v₀, …, v_{k-1}, e_{j₀}, …, e_{j_{n-k-1}}` is a `ℂ`-basis of `ℂⁿ`.
Reference: Axler, *Linear Algebra Done Right*, 2.33 (Steinitz exchange). -/
theorem basisExtension {n k : ℕ} {v : Fin k → Cn n} (hv : LinearIndependent ℂ v) :
    ∃ (j : Fin (n - k) → Fin n) (b : Module.Basis (Fin k ⊕ Fin (n - k)) ℂ (Cn n)),
      StrictMono j ∧ ⇑b = Sum.elim v (fun i => Cn.e (j i)) := by
  let b₀ : Module.Basis (Fin n) ℂ (Cn n) := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  obtain ⟨_, j, b, hj, hb⟩ :=
    basisExtension_card (Fintype.card_fin n) (Fintype.card_fin k) b₀ hv
  refine ⟨j, b, hj, ?_⟩
  rw [hb]
  funext x
  cases x with
  | inl m => rfl
  | inr i => simp [b₀, Cn.e, EuclideanSpace.basisFun_apply]

/-- General basis extension along any finite linearly ordered basis `b₀`: any finite linearly
independent family `v : κ → V` extends to a basis of `V` by appending strictly increasing
elements `b₀ (j i)` of `b₀`. -/
theorem basisExtension_of_basis {K V ι κ : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [Fintype ι] [LinearOrder ι] [Fintype κ]
    (b₀ : Module.Basis ι K V) {v : κ → V} (hv : LinearIndependent K v) :
    ∃ (j : Fin (Fintype.card ι - Fintype.card κ) → ι)
      (b : Module.Basis (κ ⊕ Fin (Fintype.card ι - Fintype.card κ)) K V),
      StrictMono j ∧ ⇑b = Sum.elim v (fun i => b₀ (j i)) :=
  (basisExtension_card rfl rfl b₀ hv).2

/-- Coordinate-tuple (`Fin n → ℂ`) form of `basisExtension`, extending linearly independent row
vectors `v : Fin k → (Fin n → ℂ)` to a basis by standard basis tuples `Pi.single (j i) 1` with
strictly increasing `j`. -/
theorem basisExtension_pi {n k : ℕ} {v : Fin k → (Fin n → ℂ)} (hv : LinearIndependent ℂ v) :
    ∃ (j : Fin (n - k) → Fin n) (b : Module.Basis (Fin k ⊕ Fin (n - k)) ℂ (Fin n → ℂ)),
      StrictMono j ∧ ⇑b = Sum.elim v (fun i => Pi.single (j i) 1) := by
  obtain ⟨_, j, b, hj, hb⟩ :=
    basisExtension_card (Fintype.card_fin n) (Fintype.card_fin k) (Pi.basisFun ℂ (Fin n)) hv
  refine ⟨j, b, hj, ?_⟩
  rw [hb]
  funext x
  cases x with
  | inl m => rfl
  | inr i => simp [Pi.basisFun_apply]

/-- Matrix-row completion form of `basisExtension`: given `k` linearly independent rows
`v : Fin k → (Fin n → ℂ)`, returns `k ≤ n`, strictly increasing column indices `j` satisfying the
upper bound `(j i).val ≤ k + i.val` and linear independence from `span(range v)`, and an invertible
matrix `A : Matrix (Fin n) (Fin n) ℂ` whose first `k` rows are `v` and whose remaining `n - k`
rows are `Pi.single (j i) 1`. -/
theorem basisExtension_matrix {n k : ℕ} {v : Fin k → (Fin n → ℂ)} (hv : LinearIndependent ℂ v) :
    ∃ (hk : k ≤ n) (j : Fin (n - k) → Fin n) (A : Matrix (Fin n) (Fin n) ℂ),
      StrictMono j ∧
      (∀ i : Fin (n - k), (j i).val ≤ k + i.val) ∧
      (∀ i : Fin (n - k), Pi.single (j i) (1 : ℂ) ∉ Submodule.span ℂ (Set.range v)) ∧
      IsUnit A ∧
      (∀ m : Fin k, A ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩ = v m) ∧
      (∀ i : Fin (n - k), A ⟨k + i.val, by omega⟩ = Pi.single (j i) 1) := by
  obtain ⟨hk, j, b, hj, hb⟩ :=
    basisExtension_card (Fintype.card_fin n) (Fintype.card_fin k) (Pi.basisFun ℂ (Fin n)) hv
  have hb' : ⇑b = Sum.elim v (fun i => Pi.single (j i) 1) := by
    rw [hb]
    funext x
    cases x with
    | inl m => rfl
    | inr i => simp [Pi.basisFun_apply]
  let eFin : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let bFin : Module.Basis (Fin n) ℂ (Fin n → ℂ) := b.reindex eFin
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun r c => bFin r c)
  refine ⟨hk, j, A, hj, strictMono_fin_bound hk hj, basis_inr_notMem_span_inl b hb',
    isUnit_matrix_of_row_basis bFin, ?_, ?_⟩
  · intro m
    ext c
    have he : eFin.symm ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩ = Sum.inl m := by
      apply eFin.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [eFin]
    simp [A, bFin, he, hb']
  · intro i
    ext c
    have he : eFin.symm ⟨k + i.val, by omega⟩ = Sum.inr i := by
      apply eFin.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [eFin]
    simp [A, bFin, he, hb']

/-- Square sub-block row completion form of `basisExtension`: on any finite linearly ordered index
type `ι` (such as a weight block `{k : Fin n // λ k = μ}`), linearly independent rows prescribed on
`{k : ι // P k}` extend by standard basis rows `Pi.single (j k) 1` on `{k : ι // ¬ P k}` (with
`StrictMono j`) to an invertible matrix `D : Matrix ι ι ℂ`. -/
theorem basisExtension_block {ι : Type*} [Fintype ι] [LinearOrder ι]
    (P : ι → Prop) [DecidablePred P]
    {d : {k : ι // P k} → (ι → ℂ)} (hd : LinearIndependent ℂ d) :
    ∃ (j : {k : ι // ¬ P k} → ι) (D : Matrix ι ι ℂ),
      StrictMono j ∧
      (∀ k : {k : ι // ¬ P k}, Pi.single (j k) (1 : ℂ) ∉ Submodule.span ℂ (Set.range d)) ∧
      IsUnit D ∧
      (∀ (k : ι) (hk : P k), D k = d ⟨k, hk⟩) ∧
      (∀ (k : ι) (hk : ¬ P k), D k = Pi.single (j ⟨k, hk⟩) 1) := by
  have hsum : Fintype.card {k : ι // P k} + Fintype.card {k : ι // ¬ P k} = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl P)
  obtain ⟨_, j₀, b₀, hj₀, hb₀⟩ :=
    basisExtension_card (rfl : Fintype.card ι = Fintype.card ι)
      (rfl : Fintype.card {k : ι // P k} = Fintype.card {k : ι // P k})
      (Pi.basisFun ℂ ι) hd
  have hrem : (Finset.univ : Finset {k : ι // ¬ P k}).card =
      Fintype.card ι - Fintype.card {k : ι // P k} := by
    rw [Finset.card_univ]
    omega
  let oUniv : (↑(Finset.univ : Finset {k : ι // ¬ P k}) : Set {k : ι // ¬ P k}) ≃o
      {k : ι // ¬ P k} :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro a b; rfl }
  let oRem : Fin (Fintype.card ι - Fintype.card {k : ι // P k}) ≃o {k : ι // ¬ P k} :=
    ((Finset.univ : Finset {k : ι // ¬ P k}).orderIsoOfFin hrem).trans oUniv
  let j : {k : ι // ¬ P k} → ι := fun k => j₀ (oRem.symm k)
  have hj : StrictMono j := hj₀.comp oRem.symm.strictMono
  let eCompl : {k : ι // P k} ⊕ Fin (Fintype.card ι - Fintype.card {k : ι // P k}) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl _) oRem.toEquiv).trans (Equiv.sumCompl P)
  let b : Module.Basis ι ℂ (ι → ℂ) := b₀.reindex eCompl
  let D : Matrix ι ι ℂ := Matrix.of (fun r c => b r c)
  have hb₀' : ⇑b₀ = Sum.elim d (fun i => Pi.single (j₀ i) 1) := by
    rw [hb₀]
    funext x
    cases x with
    | inl m => rfl
    | inr i => simp [Pi.basisFun_apply]
  refine ⟨j, D, hj, ?_, isUnit_matrix_of_row_basis b, ?_, ?_⟩
  · intro k
    exact basis_inr_notMem_span_inl b₀ hb₀' (oRem.symm k)
  · intro k hk
    ext c
    have he : eCompl.symm k = Sum.inl ⟨k, hk⟩ := by
      apply eCompl.injective
      rw [Equiv.apply_symm_apply]
      simp [eCompl, Equiv.sumCompl_apply_inl]
    simp [D, b, he, hb₀']
  · intro k hk
    ext c
    have he : eCompl.symm k = Sum.inr (oRem.symm ⟨k, hk⟩) := by
      apply eCompl.injective
      rw [Equiv.apply_symm_apply]
      simp [eCompl, Equiv.sumCompl_apply_inr]
    simp [D, b, he, hb₀', j]

end Catlin.Cited
