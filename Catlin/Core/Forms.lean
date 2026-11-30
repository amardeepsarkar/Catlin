import Mathlib
import CConvexGromov.Foundations.Pluripotential
import Catlin.Core.Basic

/-!
# Catlin.Core.Forms

The index sets, coefficient types, sign conventions, antisymmetric tuple extensions, and
permutation pullbacks of `(p,q)`-forms (carrying
`(p,q)` natively throughout W5, W6b, W8c, W9).

Shared algebra for:
* `c87:def:W5-forms`, `c87:def:W5-dbar`, `pde:def:frame-coefficients`, `pde:lem:car`,
  `c87:def:Hq`, `pde:def:W5-frame-ops`, `pde:lem:W5-counting` (chapters W5a–W5b);
* `c87:aux:W8-permute` and `found:exterior-algebra-contraction` (chapter W8);
* `c83:aux:W9-setting` (8), `c83:aux:W9-bidegree-parameter` `(B1)`–`(B3)`, `c83:aux:W9-frame-dbar`,
  `c83:aux:W9-green`, `c83:aux:W9-leibniz`, `c83:aux:W9-normal-algebra` (chapter W9a).

## Main declarations

### 1. Core types and `(B1)`, `(B3)` degree facts
* `MultiIdx n q`: strictly increasing multi-indices `J = (j_1 < ⋯ < j_q)` in `{0, …, n - 1}`, as
  `q`-element `Finset (Fin n)` (`CConvexGromov.MultiIdx n q`).
* `FormIdx n p q = MultiIdx n p × MultiIdx n q`: index pairs `(I, J)`.
* `FormFiber n p q = EuclideanSpace ℂ (FormIdx n p q)`: fibre `Λ^{p,q}_z` in an orthonormal or
  coordinate coframe (`FormFiber.coeff`, `FormFiber.ofCoeff`, `FormFiber.norm_sq_eq`).
* `PQForm n p q = Cn n → FormFiber n p q`: `(p,q)`-form with total coefficient functions
  (`PQForm.coeff`, `PQForm.ofCoeff`, `PQForm.contDiffOn_iff_coeff`).
* `(B1)` (`c83:aux:W9-bidegree-parameter`): `card_multiIdx` (`#(MultiIdx n q) = n.choose q`),
  `MultiIdx.card_filter_mem` (`q`), `MultiIdx.card_filter_notMem` (`n - q`), `MultiIdx.card_compl`.
* `(B3)` (`c83:aux:W9-bidegree-parameter`): `isEmpty_multiIdx`, `FormFiber.eq_zero_of_lt_left`,
  `FormFiber.eq_zero_of_lt_right`, `PQForm.eq_zero_of_lt_left`, `PQForm.eq_zero_of_lt_right`.

### 2. Multi-index insertion, removal, and signs (`(B2)`)
* `MultiIdx.erase`, `MultiIdx.insert`, `MultiIdx.erasePred`, `MultiIdx.insertPred`, and the
  reindexing identity `MultiIdx.sum_attach_eq_sum_insert` / `MultiIdx.sum_mem_eq_sum_insert`.
* `wedgeSign J j` (`= CConvexGromov.wedgeSign J j = (-1 : ℂ) ^ #{i ∈ J : i < j}`) and integer
  counterpart `wedgeSignInt J j : ℤ`. Note the argument order: `Finset (Fin n)` first, `Fin n`
  second (matching `CConvexGromov`); `wedgeSign (J.erase j) j = wedgeSign J j` and
  `wedgeSign (insert j K) j = wedgeSign K j` hold unconditionally (`@[simp]`).
* Swap/anticommutativity identities `wedgeSign_erase_swap_ne` and `wedgeSign_insert_swap` (for
  `∂̄ ∘ ∂̄ = 0` and canonical anticommutation relations `pde:lem:car` (2)).
* `(B2)` (`c83:aux:W9-bidegree-parameter`): at the maximal coordinate index `⟨n - 1, hn⟩`
  (blueprint index `n`), `wedgeSign_last_mem` proves
  `wedgeSign (L.erase ⟨n - 1, hn⟩) ⟨n - 1, hn⟩ = (-1) ^ (L.card - 1)` (hence `(-1) ^ q` when
  `|L| = q + 1`), and `wedgeSign_last_notMem` proves `wedgeSign K ⟨n - 1, hn⟩ = (-1) ^ K.card`.
* `koszulSign p = (-1 : ℂ) ^ p` (and `koszulSignInt p : ℤ`): the Koszul sign from
  `d z̄_k ∧ dz_I = (-1)^p dz_I ∧ d z̄_k` (`c87:def:W5-dbar`, `pde:lem:car` (1),
  `c83:aux:W9-frame-dbar`).

### 3. Single-slot and arbitrary-tuple antisymmetric extensions
* `formCoeffExt η j K` (`= CConvexGromov.formCoeffExt η j K`, for `η : MultiIdx n (q + 1) → ℂ` and
  `K : MultiIdx n q`) and uniform-in-`q` `prependCoeff c j K` (for `c : MultiIdx n q → ℂ` and
  `K : MultiIdx n (q - 1)`, returning `0` when `q = 0` or `j ∈ K.1`), wrapped on fibres and forms
  as `FormFiber.prependBar` / `PQForm.prependBar` (`f_{I, jK}`) and `FormFiber.prependHol` /
  `PQForm.prependHol` (`f_{iM, J}`).
* Counting identities (`pde:lem:W5-counting`, `c83:aux:W9-leibniz` Steps 5 & 7):
  `sum_norm_sq_formCoeffExt`, `sum_norm_sq_prependCoeff`, `FormFiber.sum_norm_sq_prependBar`, and
  `MultiIdx.sum_erase_eq_sub_smul` (all valid for every `n, q : ℕ` without side conditions).
* `MultiIdx.toTuple`, `MultiIdx.ofTuple`, `sortPerm`, `tupleSign`, `tupleExt1`, and the two-slot
  antisymmetric extension `tupleExt c tI tJ` (`FormFiber.tupleCoeff`, `PQForm.tupleCoeff`) for
  arbitrary tuples `tI : Fin p → Fin n`, `tJ : Fin q → Fin n` (`pde:def:frame-coefficients`).
  Proved: vanishing on non-injective tuples, agreement on strictly increasing multi-indices
  (`tupleExt_toTuple_toTuple`), full permutation antisymmetry (`tupleExt_comp_perm`), and exact
  agreement with single-slot `formCoeffExt` / `prependCoeff` on `Fin.cons j K.toTuple`
  (`tupleExt1_cons`, `tupleExt_toTuple_cons`).
* Coordinate-permutation pullback `MultiIdx.mapPerm`, `FormFiber.pullbackPerm`,
  `PQForm.pullbackPerm` (`c87:aux:W8-permute` Steps 6–9), with functoriality, invertibility, norm
  preservation, and the `∂̄`-commutation sign identity `wedgeSign_mul_tupleSign_erase`.

## Junk values and safeguards

| Case / Construct | Value / Behavior | Safeguard |
|---|---|---|
| `q > n` or `p > n` | `MultiIdx` is empty (`isEmpty_multiIdx`); `FormFiber` is `{0}` | Matches `(B3)`: `Λ^{p, n+1} = 0`, so `dbar u : PQForm n p (q + 1)` is automatically `0` at `q = n`. |
| `q = 0` or `p = 0` | `Unique (MultiIdx n 0)` (`default = ⟨∅, rfl⟩`) | `(0, q)`-forms have a single holomorphic index `default`; `(0, 0)`-forms have 1 component. |
| `q = 0` in `q - 1` | In `ℕ`, `0 - 1 = 0`, so `MultiIdx n (0 - 1)` is **nonempty** (`{∅}`)! | `prependCoeff`, `FormFiber.prependBar`, and `PQForm.prependBar` explicitly return `0` when `q = 0`, so sums over `K : MultiIdx n (q - 1)` weighted by `f_{I, jK}` vanish at `q = 0` (`(B3)`). Never sum an unguarded expression over `MultiIdx n (q - 1)` expecting emptiness at `q = 0`. |
| `j ∈ K` in `f_{I, jK}` | `0` (`formCoeffExt_of_mem`, `prependCoeff_of_mem`) | Matches `c83:aux:W9-setting` (8) and `pde:def:frame-coefficients`. |
| Repeated entry in `tI` or `tJ` | `tupleSign = 0`, `tupleExt = 0` | Matches `pde:def:frame-coefficients`. |
| `inner ℂ` on `FormFiber` | Mathlib `inner ℂ u v` is **conjugate-linear in slot 1** | Blueprint `⟨u, v⟩_g` (`c87:def:W5-forms`) is **linear in slot 1** (`= inner ℂ v u` in an orthonormal frame). Chapter W5a must define `⟨u, v⟩_g` linear in `u`. |

Metric inner products, `dV_g`, `L²` spaces, `∂̄`, `ϑ`, `𝒟^{p,q}`, charts, and tangential norms stay
in chapters W5a and W9a.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

variable {n p q : ℕ}

/-! ## 1. Multi-indices, fibre, `(p,q)`-forms, and `(B1)`, `(B3)` -/

/-- Strictly increasing multi-indices of length `q` in `{1, …, n}`, as `q`-element subsets of `Fin n`
(CConvexGromov's type). -/
abbrev MultiIdx (n q : ℕ) := CConvexGromov.MultiIdx n q

/-- The index set of the coefficients of a `(p,q)`-form: pairs `(I, J)` of increasing multi-indices
with `|I| = p`, `|J| = q`. -/
abbrev FormIdx (n p q : ℕ) := MultiIdx n p × MultiIdx n q

/-- The fibre `Λ^{p,q}_z` in the coframe `dz_I ∧ dz̄_J`: coefficient tuples `(u_{I,J})`, with the
Euclidean norm `|u|² = ∑' |u_{I,J}|²`. -/
abbrev FormFiber (n p q : ℕ) := EuclideanSpace ℂ (FormIdx n p q)

/-- A `(p,q)`-form `u = ∑' u_{I,J} dz_I ∧ dz̄_J` on `ℂⁿ`, as the map `z ↦ (u_{I,J}(z))`. -/
abbrev PQForm (n p q : ℕ) := Cn n → FormFiber n p q

/-- Extensionality for `MultiIdx`. -/
theorem MultiIdx.ext {I J : MultiIdx n q} (h : I.1 = J.1) : I = J :=
  Subtype.ext h

@[simp] theorem MultiIdx.card_val (I : MultiIdx n q) : I.1.card = q := I.2

/-- Any multi-index of length `q` in `Fin n` satisfies `q ≤ n`. -/
theorem MultiIdx.le_dim (I : MultiIdx n q) : q ≤ n := by
  have h := Finset.card_le_univ I.1
  rw [I.2, Fintype.card_fin] at h
  exact h

/-- There is exactly one multi-index of length `0`. -/
instance : Unique (MultiIdx n 0) where
  default := ⟨∅, rfl⟩
  uniq I := Subtype.ext (Finset.card_eq_zero.mp I.2)

@[simp] theorem MultiIdx.coe_default : (default : MultiIdx n 0).1 = ∅ := rfl

/-- There is no multi-index of length `q > n`. -/
theorem isEmpty_multiIdx (h : n < q) : IsEmpty (MultiIdx n q) :=
  ⟨fun I => Nat.not_le_of_gt h I.le_dim⟩

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B1): there are `n.choose q` increasing multi-indices
of length `q` in `Fin n`. -/
@[simp] theorem card_multiIdx (n q : ℕ) : Fintype.card (MultiIdx n q) = n.choose q := by
  let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard q
  let e : MultiIdx n q ≃ {I : Finset (Fin n) // I ∈ S} :=
    { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
      invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

@[simp] theorem card_formIdx (n p q : ℕ) :
    Fintype.card (FormIdx n p q) = n.choose p * n.choose q := by
  rw [Fintype.card_prod, card_multiIdx, card_multiIdx]

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B1): for `J : MultiIdx n q`, there are `n - q`
indices `j ∉ J`. -/
@[simp] theorem MultiIdx.card_compl (J : MultiIdx n q) : J.1ᶜ.card = n - q := by
  rw [Finset.card_compl, Fintype.card_fin, J.2]

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B1): exactly `q` indices in `Fin n` belong to `J`. -/
theorem MultiIdx.card_filter_mem (J : MultiIdx n q) :
    (Finset.univ.filter (fun j : Fin n => j ∈ J.1)).card = q := by
  have h : Finset.univ.filter (fun j : Fin n => j ∈ J.1) = J.1 := by
    ext j; simp
  rw [h, J.2]

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B1): exactly `n - q` indices in `Fin n` do not
belong to `J`. -/
theorem MultiIdx.card_filter_notMem (J : MultiIdx n q) :
    (Finset.univ.filter (fun j : Fin n => j ∉ J.1)).card = n - q := by
  have h : Finset.univ.filter (fun j : Fin n => j ∉ J.1) = J.1ᶜ := by
    ext j; simp
  rw [h, J.card_compl]

/-- Read the `(I, J)`-coefficient of a fibre element `f : FormFiber n p q`. -/
def FormFiber.coeff (f : FormFiber n p q) (I : MultiIdx n p) (J : MultiIdx n q) : ℂ :=
  f (I, J)

/-- Build a fibre element `f : FormFiber n p q` from its coefficients `c I J`. -/
def FormFiber.ofCoeff (c : MultiIdx n p → MultiIdx n q → ℂ) : FormFiber n p q :=
  WithLp.toLp 2 fun IJ => c IJ.1 IJ.2

@[simp] theorem FormFiber.coeff_apply (f : FormFiber n p q) (I : MultiIdx n p)
    (J : MultiIdx n q) : FormFiber.coeff f I J = f (I, J) := rfl

@[simp] theorem FormFiber.coeff_ofCoeff (c : MultiIdx n p → MultiIdx n q → ℂ)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.coeff (FormFiber.ofCoeff c) I J = c I J := rfl

@[simp] theorem FormFiber.ofCoeff_apply (c : MultiIdx n p → MultiIdx n q → ℂ)
    (IJ : FormIdx n p q) : (FormFiber.ofCoeff c) IJ = c IJ.1 IJ.2 := rfl

@[simp] theorem FormFiber.ofLp_ofCoeff (c : MultiIdx n p → MultiIdx n q → ℂ)
    (IJ : FormIdx n p q) : (FormFiber.ofCoeff c).ofLp IJ = c IJ.1 IJ.2 := rfl

@[simp] theorem FormFiber.ofCoeff_coeff (f : FormFiber n p q) :
    FormFiber.ofCoeff (FormFiber.coeff f) = f := rfl

theorem FormFiber.ext {f g : FormFiber n p q}
    (h : ∀ I J, FormFiber.coeff f I J = FormFiber.coeff g I J) : f = g := by
  apply (WithLp.equiv 2 (FormIdx n p q → ℂ)).injective
  funext IJ
  exact h IJ.1 IJ.2

@[simp] theorem FormFiber.coeff_zero (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.coeff (0 : FormFiber n p q) I J = 0 := rfl

@[simp] theorem FormFiber.coeff_add (f g : FormFiber n p q) (I : MultiIdx n p)
    (J : MultiIdx n q) :
    FormFiber.coeff (f + g) I J = FormFiber.coeff f I J + FormFiber.coeff g I J := rfl

@[simp] theorem FormFiber.coeff_sub (f g : FormFiber n p q) (I : MultiIdx n p)
    (J : MultiIdx n q) :
    FormFiber.coeff (f - g) I J = FormFiber.coeff f I J - FormFiber.coeff g I J := rfl

@[simp] theorem FormFiber.coeff_neg (f : FormFiber n p q) (I : MultiIdx n p)
    (J : MultiIdx n q) :
    FormFiber.coeff (-f) I J = -FormFiber.coeff f I J := rfl

@[simp] theorem FormFiber.coeff_smul (a : ℂ) (f : FormFiber n p q) (I : MultiIdx n p)
    (J : MultiIdx n q) :
    FormFiber.coeff (a • f) I J = a * FormFiber.coeff f I J := rfl

/-- Squared Euclidean norm on `FormFiber n p q` as the double sum `∑_I ∑_J ‖f_{I,J}‖²`. -/
theorem FormFiber.norm_sq_eq (f : FormFiber n p q) :
    ‖f‖ ^ 2 = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖FormFiber.coeff f I J‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

/-- The coefficient function `u_{I,J}`. -/
def PQForm.coeff (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) : Cn n → ℂ :=
  fun z => u z (I, J)

/-- The form with coefficient functions `c`. -/
def PQForm.ofCoeff (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ) : PQForm n p q :=
  fun z => WithLp.toLp 2 fun IJ => c IJ.1 IJ.2 z

@[simp] theorem PQForm.coeff_apply (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q)
    (z : Cn n) : PQForm.coeff u I J z = u z (I, J) := rfl

@[simp] theorem PQForm.coeff_ofCoeff (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ)
    (I : MultiIdx n p) (J : MultiIdx n q) : PQForm.coeff (PQForm.ofCoeff c) I J = c I J := rfl

@[simp] theorem PQForm.ofCoeff_coeff (u : PQForm n p q) :
    PQForm.ofCoeff (PQForm.coeff u) = u := rfl

theorem PQForm.ext {u v : PQForm n p q}
    (h : ∀ I J, PQForm.coeff u I J = PQForm.coeff v I J) : u = v := by
  funext z
  exact FormFiber.ext fun I J => congrFun (h I J) z

@[simp] theorem PQForm.coeff_zero (I : MultiIdx n p) (J : MultiIdx n q) :
    PQForm.coeff (0 : PQForm n p q) I J = 0 := rfl

@[simp] theorem PQForm.coeff_add (u v : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    PQForm.coeff (u + v) I J = PQForm.coeff u I J + PQForm.coeff v I J := rfl

@[simp] theorem PQForm.coeff_sub (u v : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    PQForm.coeff (u - v) I J = PQForm.coeff u I J - PQForm.coeff v I J := rfl

@[simp] theorem PQForm.coeff_neg (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    PQForm.coeff (-u) I J = -PQForm.coeff u I J := rfl

@[simp] theorem PQForm.coeff_smul (a : ℂ) (u : PQForm n p q) (I : MultiIdx n p)
    (J : MultiIdx n q) :
    PQForm.coeff (a • u) I J = fun z => a * PQForm.coeff u I J z := rfl

/-- A form is smooth on `U` iff its coefficient functions are. -/
theorem PQForm.contDiffOn_iff_coeff (u : PQForm n p q) (U : Set (Cn n)) :
    ContDiffOn ℝ ∞ u U ↔ ∀ I J, ContDiffOn ℝ ∞ (PQForm.coeff u I J) U := by
  have h : ContDiffOn ℝ ∞ u U ↔ ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞ (fun z => (u z).ofLp IJ) U :=
    contDiffOn_piLp (𝕜 := ℝ) 2
  rw [h]
  exact ⟨fun h I J => h (I, J), fun h IJ => h IJ.1 IJ.2⟩

theorem isEmpty_formIdx_left (hp : n < p) : IsEmpty (FormIdx n p q) :=
  ⟨fun IJ => (isEmpty_multiIdx hp).false IJ.1⟩

theorem isEmpty_formIdx_right (hq : n < q) : IsEmpty (FormIdx n p q) :=
  ⟨fun IJ => (isEmpty_multiIdx hq).false IJ.2⟩

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B3): for `p > n`, `FormFiber n p q` is `{0}`. -/
theorem FormFiber.eq_zero_of_lt_left (hp : n < p) (f : FormFiber n p q) : f = 0 :=
  FormFiber.ext fun I => (isEmpty_multiIdx hp).elim I

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B3): for `q > n`, `FormFiber n p q` is `{0}`. -/
theorem FormFiber.eq_zero_of_lt_right (hq : n < q) (f : FormFiber n p q) : f = 0 :=
  FormFiber.ext fun _ J => (isEmpty_multiIdx hq).elim J

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B3): for `p > n`, every `(p,q)`-form is `0`. -/
theorem PQForm.eq_zero_of_lt_left (hp : n < p) (u : PQForm n p q) : u = 0 :=
  funext fun z => FormFiber.eq_zero_of_lt_left hp (u z)

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B3): for `q > n`, every `(p,q)`-form is `0` (in
particular, any `(p, n + 1)`-form such as `∂̄ u` at `q = n` is automatically `0`). -/
theorem PQForm.eq_zero_of_lt_right (hq : n < q) (u : PQForm n p q) : u = 0 :=
  funext fun z => FormFiber.eq_zero_of_lt_right hq (u z)

/-! ## 2. Multi-index removal, insertion, and sum reindexing -/

/-- Remove `j ∈ J` from `J : MultiIdx n (q + 1)` (re-exporting `CConvexGromov.MultiIdx.erase`). -/
abbrev MultiIdx.erase (J : MultiIdx n (q + 1)) (j : Fin n) (hj : j ∈ J.1) : MultiIdx n q :=
  CConvexGromov.MultiIdx.erase J j hj

@[simp] theorem MultiIdx.coe_erase (J : MultiIdx n (q + 1)) (j : Fin n) (hj : j ∈ J.1) :
    (MultiIdx.erase J j hj).1 = J.1.erase j := rfl

theorem MultiIdx.notMem_erase (J : MultiIdx n (q + 1)) (j : Fin n) (hj : j ∈ J.1) :
    j ∉ (MultiIdx.erase J j hj).1 :=
  Finset.notMem_erase j J.1

/-- Insert `j ∉ K` into `K : MultiIdx n q` to obtain `MultiIdx n (q + 1)`. -/
def MultiIdx.insert (j : Fin n) (K : MultiIdx n q) (hj : j ∉ K.1) : MultiIdx n (q + 1) :=
  ⟨Insert.insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩

@[simp] theorem MultiIdx.coe_insert (j : Fin n) (K : MultiIdx n q) (hj : j ∉ K.1) :
    (MultiIdx.insert j K hj).1 = Insert.insert j K.1 := rfl

theorem MultiIdx.mem_insert_self (j : Fin n) (K : MultiIdx n q) (hj : j ∉ K.1) :
    j ∈ (MultiIdx.insert j K hj).1 :=
  Finset.mem_insert_self j K.1

@[simp] theorem MultiIdx.erase_insert (j : Fin n) (K : MultiIdx n q) (hj : j ∉ K.1)
    (hmem : j ∈ (MultiIdx.insert j K hj).1 := MultiIdx.mem_insert_self j K hj) :
    MultiIdx.erase (MultiIdx.insert j K hj) j hmem = K :=
  MultiIdx.ext (Finset.erase_insert hj)

@[simp] theorem MultiIdx.insert_erase (J : MultiIdx n (q + 1)) (j : Fin n) (hj : j ∈ J.1)
    (hnot : j ∉ (MultiIdx.erase J j hj).1 := MultiIdx.notMem_erase J j hj) :
    MultiIdx.insert j (MultiIdx.erase J j hj) hnot = J :=
  MultiIdx.ext (Finset.insert_erase hj)

/-- Remove `j ∈ J` from `J : MultiIdx n q` to obtain `MultiIdx n (q - 1)` (valid for every `q`,
since `j ∈ J` implies `1 ≤ q`). -/
def MultiIdx.erasePred (J : MultiIdx n q) (j : Fin n) (hj : j ∈ J.1) : MultiIdx n (q - 1) :=
  ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2]⟩

@[simp] theorem MultiIdx.coe_erasePred (J : MultiIdx n q) (j : Fin n) (hj : j ∈ J.1) :
    (MultiIdx.erasePred J j hj).1 = J.1.erase j := rfl

theorem MultiIdx.notMem_erasePred (J : MultiIdx n q) (j : Fin n) (hj : j ∈ J.1) :
    j ∉ (MultiIdx.erasePred J j hj).1 :=
  Finset.notMem_erase j J.1

/-- Insert `j ∉ K` into `K : MultiIdx n (q - 1)` when `1 ≤ q`, giving `MultiIdx n q`. -/
def MultiIdx.insertPred (hq : 1 ≤ q) (j : Fin n) (K : MultiIdx n (q - 1)) (hj : j ∉ K.1) :
    MultiIdx n q :=
  ⟨Insert.insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]; omega⟩

@[simp] theorem MultiIdx.coe_insertPred (hq : 1 ≤ q) (j : Fin n) (K : MultiIdx n (q - 1))
    (hj : j ∉ K.1) : (MultiIdx.insertPred hq j K hj).1 = Insert.insert j K.1 := rfl

theorem MultiIdx.mem_insertPred_self (hq : 1 ≤ q) (j : Fin n) (K : MultiIdx n (q - 1))
    (hj : j ∉ K.1) : j ∈ (MultiIdx.insertPred hq j K hj).1 :=
  Finset.mem_insert_self j K.1

@[simp] theorem MultiIdx.erasePred_insertPred (hq : 1 ≤ q) (j : Fin n) (K : MultiIdx n (q - 1))
    (hj : j ∉ K.1)
    (hmem : j ∈ (MultiIdx.insertPred hq j K hj).1 := MultiIdx.mem_insertPred_self hq j K hj) :
    MultiIdx.erasePred (MultiIdx.insertPred hq j K hj) j hmem = K :=
  MultiIdx.ext (Finset.erase_insert hj)

@[simp] theorem MultiIdx.insertPred_erasePred (J : MultiIdx n q) (j : Fin n) (hj : j ∈ J.1)
    (hq : 1 ≤ q := J.2 ▸ Finset.card_pos.mpr ⟨j, hj⟩)
    (hnot : j ∉ (MultiIdx.erasePred J j hj).1 := MultiIdx.notMem_erasePred J j hj) :
    MultiIdx.insertPred hq j (MultiIdx.erasePred J j hj) hnot = J :=
  MultiIdx.ext (Finset.insert_erase hj)

/-- The canonical bijection `(j, K)` with `j ∉ K` (`|K| = q`) `≃` `(j, L)` with `j ∈ L`
(`|L| = q + 1`). -/
def MultiIdx.insertEquiv (n q : ℕ) :
    {p : Fin n × MultiIdx n q // p.1 ∉ p.2.1} ≃
      {s : Fin n × MultiIdx n (q + 1) // s.1 ∈ s.2.1} where
  toFun p := ⟨(p.1.1, MultiIdx.insert p.1.1 p.1.2 p.2),
    MultiIdx.mem_insert_self p.1.1 p.1.2 p.2⟩
  invFun s := ⟨(s.1.1, MultiIdx.erase s.1.2 s.1.1 s.2),
    MultiIdx.notMem_erase s.1.2 s.1.1 s.2⟩
  left_inv := fun ⟨⟨j, K⟩, hj⟩ =>
    Subtype.ext (Prod.ext rfl (MultiIdx.erase_insert j K hj))
  right_inv := fun ⟨⟨j, L⟩, hj⟩ =>
    Subtype.ext (Prod.ext rfl (MultiIdx.insert_erase L j hj))

/-- Reindexing `∑_{|L|=q+1} ∑_{j ∈ L} F(j, L)` to `∑_{|K|=q} ∑_{j ∉ K} F(j, insert j K)`
(dependent version, used in `c83:aux:W9-green` Step 3 and `c83:aux:W9-leibniz` Step 5). -/
theorem MultiIdx.sum_attach_eq_sum_insert {M : Type*} [AddCommMonoid M]
    (F : (j : Fin n) → (L : MultiIdx n (q + 1)) → j ∈ L.1 → M) :
    (∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1.attach, F j.1 L j.2) =
      ∑ K : MultiIdx n q, ∑ j : Fin n,
        if hj : j ∉ K.1 then
          F j (MultiIdx.insert j K hj) (MultiIdx.mem_insert_self j K hj)
        else 0 := by
  let S := {s : Fin n × MultiIdx n (q + 1) // s.1 ∈ s.2.1}
  let P := {p : Fin n × MultiIdx n q // p.1 ∉ p.2.1}
  have hlhs : (∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1.attach, F j.1 L j.2) =
      ∑ s : S, F s.1.1 s.1.2 s.2 := by
    calc (∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1.attach, F j.1 L j.2)
        = ∑ L : MultiIdx n (q + 1), ∑ j : Fin n, if hj : j ∈ L.1 then F j L hj else 0 := by
          refine Finset.sum_congr rfl fun L _ => ?_
          let g : Fin n → M := fun j => if hj : j ∈ L.1 then F j L hj else 0
          have hg1 : (∑ j ∈ L.1.attach, F j.1 L j.2) = ∑ j ∈ L.1.attach, g j.1 :=
            Finset.sum_congr rfl fun j _ => by simp [g, j.2]
          have hg2 : L.1 = Finset.univ.filter (· ∈ L.1) := by ext j; simp
          rw [hg1, Finset.sum_attach L.1 g]
          conv_lhs => rw [hg2]
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ L.1 <;> simp [g, hj]
      _ = ∑ s : Fin n × MultiIdx n (q + 1), if hs : s.1 ∈ s.2.1 then F s.1 s.2 hs else 0 := by
          rw [Finset.sum_comm, Fintype.sum_prod_type]
      _ = ∑ s : S, F s.1.1 s.1.2 s.2 := by
          rw [← Fintype.sum_subtype_add_sum_subtype
            (fun s : Fin n × MultiIdx n (q + 1) => s.1 ∈ s.2.1)]
          have h0 : (∑ s : {s : Fin n × MultiIdx n (q + 1) // ¬ s.1 ∈ s.2.1},
              if hs : s.1.1 ∈ s.1.2.1 then F s.1.1 s.1.2 hs else 0) = 0 :=
            Finset.sum_eq_zero fun s _ => by simp [s.2]
          rw [h0, add_zero]
          exact Finset.sum_congr rfl fun s _ => by simp [s.2]
  have hrhs : (∑ K : MultiIdx n q, ∑ j : Fin n,
        if hj : j ∉ K.1 then
          F j (MultiIdx.insert j K hj) (MultiIdx.mem_insert_self j K hj)
        else 0) =
      ∑ p : P, F p.1.1 (MultiIdx.insert p.1.1 p.1.2 p.2)
        (MultiIdx.mem_insert_self p.1.1 p.1.2 p.2) := by
    calc _ = ∑ p : Fin n × MultiIdx n q,
          if hj : p.1 ∉ p.2.1 then
            F p.1 (MultiIdx.insert p.1 p.2 hj) (MultiIdx.mem_insert_self p.1 p.2 hj)
          else 0 := by
          rw [Finset.sum_comm, Fintype.sum_prod_type]
      _ = _ := by
          rw [← Fintype.sum_subtype_add_sum_subtype
            (fun p : Fin n × MultiIdx n q => p.1 ∉ p.2.1)]
          have h0 : (∑ p : {p : Fin n × MultiIdx n q // ¬ p.1 ∉ p.2.1},
              if hj : p.1.1 ∉ p.1.2.1 then
                F p.1.1 (MultiIdx.insert p.1.1 p.1.2 hj) (MultiIdx.mem_insert_self p.1.1 p.1.2 hj)
              else 0) = 0 :=
            Finset.sum_eq_zero fun p _ => by simp [p.2]
          rw [h0, add_zero]
          exact Finset.sum_congr rfl fun p _ => by simp [p.2]
  rw [hlhs, hrhs]
  exact ((MultiIdx.insertEquiv n q).sum_comp (fun s : S => F s.1.1 s.1.2 s.2)).symm

/-- Non-dependent version of `MultiIdx.sum_attach_eq_sum_insert`. -/
theorem MultiIdx.sum_mem_eq_sum_insert {M : Type*} [AddCommMonoid M]
    (F : Fin n → MultiIdx n (q + 1) → M) :
    (∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1, F j L) =
      ∑ K : MultiIdx n q, ∑ j : Fin n,
        if hj : j ∉ K.1 then F j (MultiIdx.insert j K hj) else 0 := by
  have h := MultiIdx.sum_attach_eq_sum_insert (n := n) (q := q) (fun j L _ => F j L)
  have hlhs : (∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1, F j L) =
      ∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1.attach, F j.1 L :=
    Finset.sum_congr rfl fun L _ => (Finset.sum_attach L.1 (fun j => F j L)).symm
  rw [hlhs, h]

/-- Blueprint `c83:aux:W9-leibniz` (Step 5): every `J : MultiIdx n q` arises as `L.erase j` from
exactly `n - q` pairs `(L, j)` (`j ∉ J`, `L = insert j J`); valid for all `n, q : ℕ` (including
`q ≥ n`, where both sides vanish). -/
theorem MultiIdx.sum_erase_eq_sub_smul {M : Type*} [AddCommMonoid M]
    (f : MultiIdx n q → M) :
    (∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1.attach, f (MultiIdx.erase L j.1 j.2)) =
      (n - q) • ∑ J : MultiIdx n q, f J := by
  rw [MultiIdx.sum_attach_eq_sum_insert (fun j L hj => f (MultiIdx.erase L j hj))]
  simp only [MultiIdx.erase_insert]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h : (∑ j : Fin n, if _ : j ∉ J.1 then f J else 0) =
      (Finset.univ.filter (fun j : Fin n => j ∉ J.1)).sum (fun _ => f J) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∉ J.1 <;> simp [hj]
  rw [h, Finset.sum_const, J.card_filter_notMem]

/-! ## 3. Wedge signs, `(B2)` normal-index sign, and Koszul `(-1)^p` sign -/

/-- The insertion/removal sign `(-1)^{#{i ∈ J : i < j}}` in `ℂ` (`CConvexGromov.wedgeSign`).
Note the argument order: `J : Finset (Fin n)` first, `j : Fin n` second. -/
abbrev wedgeSign (J : Finset (Fin n)) (j : Fin n) : ℂ := CConvexGromov.wedgeSign J j

/-- Integer counterpart of `wedgeSign`: `(-1)^{#{i ∈ J : i < j}} ∈ {-1, 1}`. -/
def wedgeSignInt (J : Finset (Fin n)) (j : Fin n) : ℤ :=
  (-1) ^ (J.filter (· < j)).card

theorem wedgeSign_def (J : Finset (Fin n)) (j : Fin n) :
    wedgeSign J j = (-1 : ℂ) ^ (J.filter (· < j)).card := rfl

theorem wedgeSign_eq_intCast (J : Finset (Fin n)) (j : Fin n) :
    wedgeSign J j = (wedgeSignInt J j : ℂ) := by
  simp [wedgeSign, CConvexGromov.wedgeSign, wedgeSignInt]

theorem wedgeSignInt_eq_one_or_neg_one (J : Finset (Fin n)) (j : Fin n) :
    wedgeSignInt J j = 1 ∨ wedgeSignInt J j = -1 :=
  neg_one_pow_eq_or ℤ (J.filter (· < j)).card

theorem wedgeSign_eq_one_or_neg_one (J : Finset (Fin n)) (j : Fin n) :
    wedgeSign J j = 1 ∨ wedgeSign J j = -1 :=
  neg_one_pow_eq_or ℂ (J.filter (· < j)).card

@[simp] theorem norm_wedgeSign (J : Finset (Fin n)) (j : Fin n) : ‖wedgeSign J j‖ = 1 := by
  simp [wedgeSign, CConvexGromov.wedgeSign]

@[simp] theorem conj_wedgeSign (J : Finset (Fin n)) (j : Fin n) :
    conj (wedgeSign J j) = wedgeSign J j := by
  simp [wedgeSign, CConvexGromov.wedgeSign]

@[simp] theorem wedgeSign_mul_self (J : Finset (Fin n)) (j : Fin n) :
    wedgeSign J j * wedgeSign J j = 1 := by
  rcases wedgeSign_eq_one_or_neg_one J j with h | h <;> rw [h] <;> norm_num

@[simp] theorem wedgeSignInt_mul_self (J : Finset (Fin n)) (j : Fin n) :
    wedgeSignInt J j * wedgeSignInt J j = 1 := by
  rcases wedgeSignInt_eq_one_or_neg_one J j with h | h <;> rw [h] <;> norm_num

theorem wedgeSign_ne_zero (J : Finset (Fin n)) (j : Fin n) : wedgeSign J j ≠ 0 := by
  intro h
  have hn := norm_wedgeSign J j
  rw [h, norm_zero] at hn
  norm_num at hn

@[simp] theorem wedgeSign_empty (j : Fin n) : wedgeSign ∅ j = 1 := by
  simp [wedgeSign, CConvexGromov.wedgeSign]

/-- Strict inequality `· < j` ignores `j` itself, so `wedgeSign (J.erase j) j = wedgeSign J j`. -/
@[simp] theorem wedgeSign_erase_self (J : Finset (Fin n)) (j : Fin n) :
    wedgeSign (J.erase j) j = wedgeSign J j := by
  simp only [wedgeSign, CConvexGromov.wedgeSign]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hi⟩, hlt⟩ => ⟨hi, hlt⟩, fun ⟨hi, hlt⟩ => ⟨⟨hlt.ne, hi⟩, hlt⟩⟩

/-- Strict inequality `· < j` ignores `j` itself, so `wedgeSign (insert j K) j = wedgeSign K j`. -/
@[simp] theorem wedgeSign_insert_self (K : Finset (Fin n)) (j : Fin n) :
    wedgeSign (Insert.insert j K) j = wedgeSign K j := by
  simp only [wedgeSign, CConvexGromov.wedgeSign]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hlt⟩ => ⟨h.resolve_left hlt.ne, hlt⟩, fun ⟨hi, hlt⟩ => ⟨Or.inr hi, hlt⟩⟩

/-- Swap sign when erasing two ordered elements `j < k` from `K` (`∂̄ ∘ ∂̄ = 0`). -/
theorem wedgeSign_erase_swap {K : Finset (Fin n)} {j k : Fin n}
    (hj : j ∈ K) (_hk : k ∈ K) (hjk : j < k) :
    wedgeSign K k * wedgeSign (K.erase k) j =
      -(wedgeSign K j * wedgeSign (K.erase j) k) := by
  simp only [wedgeSign, CConvexGromov.wedgeSign]
  have hf1 : (K.erase k).filter (· < j) = K.filter (· < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hiK⟩, hij⟩ => ⟨hiK, hij⟩,
      fun ⟨hiK, hij⟩ => ⟨⟨(lt_trans hij hjk).ne, hiK⟩, hij⟩⟩
  have hf2 : K.filter (· < k) = Insert.insert j ((K.erase j).filter (· < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hiK, hik⟩
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr ⟨⟨hij, hiK⟩, hik⟩
    · rintro (rfl | ⟨⟨_, hiK⟩, hik⟩)
      · exact ⟨hj, hjk⟩
      · exact ⟨hiK, hik⟩
  have hjnot : j ∉ (K.erase j).filter (· < k) := by simp
  rw [hf1, hf2, Finset.card_insert_of_notMem hjnot, pow_succ]
  ring

/-- Symmetric (`j ≠ k`) erase-swap sign identity. -/
theorem wedgeSign_erase_swap_ne {K : Finset (Fin n)} {j k : Fin n}
    (hj : j ∈ K) (hk : k ∈ K) (hjk : j ≠ k) :
    wedgeSign K k * wedgeSign (K.erase k) j =
      -(wedgeSign K j * wedgeSign (K.erase j) k) := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact wedgeSign_erase_swap hj hk hlt
  · have h := wedgeSign_erase_swap hk hj hgt
    linear_combination h

/-- Insert-swap sign identity for `j ∉ K`, `k ∉ K`, `j ≠ k` (used directly in `pde:lem:car` (2)
for `ῑ_k ē_j + ē_j ῑ_k = δ_{jk} id`). -/
theorem wedgeSign_insert_swap {K : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ K) (hk : k ∉ K) (hjk : j ≠ k) :
    wedgeSign K k * wedgeSign (Insert.insert k K) j =
      -(wedgeSign K j * wedgeSign (Insert.insert j K) k) := by
  let L : Finset (Fin n) := Insert.insert j (Insert.insert k K)
  have hjL : j ∈ L := Finset.mem_insert_self j _
  have hkL : k ∈ L := Finset.mem_insert_of_mem (Finset.mem_insert_self k K)
  have hLj : L.erase j = Insert.insert k K :=
    Finset.erase_insert (by simp [Finset.mem_insert, hjk, hj])
  have hLk : L.erase k = Insert.insert j K := by
    have hcomm : L = Insert.insert k (Insert.insert j K) := Finset.insert_comm j k K
    rw [hcomm]
    exact Finset.erase_insert (by simp [Finset.mem_insert, hjk.symm, hk])
  have hswap := wedgeSign_erase_swap_ne hjL hkL hjk
  rw [← wedgeSign_erase_self L k, ← wedgeSign_erase_self L j, hLk, hLj,
    wedgeSign_insert_self, wedgeSign_insert_self] at hswap
  linear_combination hswap

/-- If `j` is strictly greater than every element of `K`, `wedgeSign K j = (-1) ^ K.card`. -/
theorem wedgeSign_of_forall_lt {K : Finset (Fin n)} {j : Fin n} (h : ∀ k ∈ K, k < j) :
    wedgeSign K j = (-1 : ℂ) ^ K.card := by
  have hf : K.filter (· < j) = K := Finset.filter_eq_self.mpr h
  simp only [wedgeSign, CConvexGromov.wedgeSign, hf]

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B2): at the maximal coordinate index `⟨n - 1, _⟩`
(blueprint index `n`), if `⟨n - 1, _⟩ ∉ K` then `wedgeSign K ⟨n - 1, _⟩ = (-1) ^ K.card`
(used in `c83:aux:W9-normal-algebra`, Step 3). -/
theorem wedgeSign_last_notMem (hn : 0 < n) {K : Finset (Fin n)}
    (h : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∉ K) :
    wedgeSign K ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = (-1 : ℂ) ^ K.card := by
  apply wedgeSign_of_forall_lt
  intro k hk
  have hne : k ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := fun heq => h (heq ▸ hk)
  have hval : k.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
  have hlt := k.isLt
  simp only [Fin.lt_def]
  omega

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B2): at the maximal coordinate index `⟨n - 1, _⟩`
(blueprint index `n`), if `⟨n - 1, _⟩ ∈ L` then
`wedgeSign (L.erase ⟨n - 1, _⟩) ⟨n - 1, _⟩ = (-1) ^ (L.card - 1)` (and likewise without `.erase`,
used in `c83:aux:W9-normal-algebra`, Step 1). -/
theorem wedgeSign_last_mem (hn : 0 < n) {L : Finset (Fin n)}
    (h : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∈ L) :
    wedgeSign (L.erase ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = (-1 : ℂ) ^ (L.card - 1) := by
  rw [wedgeSign_last_notMem hn (Finset.notMem_erase _ _), Finset.card_erase_of_mem h]

/-- Blueprint `c83:aux:W9-bidegree-parameter` (B2): MultiIdx version of `wedgeSign_last_mem` for
`L : MultiIdx n (q + 1)` containing the normal index `⟨n - 1, _⟩`: the sign is `(-1) ^ q`. -/
theorem MultiIdx.wedgeSign_last_mem (hn : 0 < n) (L : MultiIdx n (q + 1))
    (h : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∈ L.1) :
    wedgeSign (L.1.erase ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = (-1 : ℂ) ^ q := by
  rw [Catlin.wedgeSign_last_mem hn h, L.2, Nat.add_sub_cancel]

/-- `Fin.last` corollary of `(B2)` when the dimension is written `m + 1`. -/
theorem wedgeSign_finLast_mem {m : ℕ} {L : Finset (Fin (m + 1))} (h : Fin.last m ∈ L) :
    wedgeSign (L.erase (Fin.last m)) (Fin.last m) = (-1 : ℂ) ^ (L.card - 1) :=
  wedgeSign_last_mem (Nat.succ_pos m) h

/-- The Koszul sign `(-1)^p ∈ ℂ` from `dz̄_k ∧ dz_I = (-1)^p dz_I ∧ dz̄_k`
(`c87:def:W5-dbar`, `pde:lem:car` (1), `c83:aux:W9-frame-dbar`). -/
def koszulSign (p : ℕ) : ℂ := (-1) ^ p

/-- Integer counterpart of `koszulSign`: `(-1)^p ∈ {-1, 1}`. -/
def koszulSignInt (p : ℕ) : ℤ := (-1) ^ p

theorem koszulSign_eq_intCast (p : ℕ) : koszulSign p = (koszulSignInt p : ℂ) := by
  simp [koszulSign, koszulSignInt]

@[simp] theorem koszulSign_zero : koszulSign 0 = 1 := rfl

@[simp] theorem koszulSign_one : koszulSign 1 = -1 := by simp [koszulSign]

theorem koszulSign_succ (p : ℕ) : koszulSign (p + 1) = -koszulSign p := by
  simp [koszulSign, pow_succ]

theorem koszulSign_add (p q : ℕ) : koszulSign (p + q) = koszulSign p * koszulSign q := by
  simp [koszulSign, pow_add]

@[simp] theorem koszulSign_mul_self (p : ℕ) : koszulSign p * koszulSign p = 1 := by
  simp [koszulSign, ← pow_add, ← two_mul]

@[simp] theorem norm_koszulSign (p : ℕ) : ‖koszulSign p‖ = 1 := by
  simp [koszulSign]

@[simp] theorem conj_koszulSign (p : ℕ) : conj (koszulSign p) = koszulSign p := by
  simp [koszulSign]

/-! ## 4. Single-slot antisymmetric extension `f_{I, jK}` and counting lemmas -/

/-- Single-slot antisymmetric extension of a `(q + 1)`-coefficient tuple `η : MultiIdx n (q + 1) → ℂ`
to `(j, K)` with `|K| = q` (re-exporting `CConvexGromov.formCoeffExt`). -/
noncomputable abbrev formCoeffExt (η : MultiIdx n (q + 1) → ℂ) (j : Fin n) (K : MultiIdx n q) : ℂ :=
  CConvexGromov.formCoeffExt η j K

@[simp] theorem formCoeffExt_of_mem (η : MultiIdx n (q + 1) → ℂ) {j : Fin n} {K : MultiIdx n q}
    (hj : j ∈ K.1) : formCoeffExt η j K = 0 := by
  simp [formCoeffExt, CConvexGromov.formCoeffExt, hj]

theorem formCoeffExt_of_notMem (η : MultiIdx n (q + 1) → ℂ) {j : Fin n} {K : MultiIdx n q}
    (hj : j ∉ K.1) :
    formCoeffExt η j K = wedgeSign K.1 j * η (MultiIdx.insert j K hj) := by
  simp [formCoeffExt, CConvexGromov.formCoeffExt, hj, MultiIdx.insert, wedgeSign]

/-- Uniform-in-`q` single-slot antisymmetric extension `c_{jK}` of `c : MultiIdx n q → ℂ` for
`j : Fin n` and `K : MultiIdx n (q - 1)`:
* `0` when `q = 0` (safeguarding against `0 - 1 = 0` in `ℕ`, per `(B3)`) or `j ∈ K.1`;
* `wedgeSign K.1 j * c (insertPred hq j K hj)` when `1 ≤ q` and `j ∉ K.1`. -/
noncomputable def prependCoeff (c : MultiIdx n q → ℂ) (j : Fin n) (K : MultiIdx n (q - 1)) : ℂ :=
  if hq : 1 ≤ q then
    if hj : j ∈ K.1 then 0
    else wedgeSign K.1 j * c (MultiIdx.insertPred hq j K hj)
  else 0

@[simp] theorem prependCoeff_zero (c : MultiIdx n 0 → ℂ) (j : Fin n) (K : MultiIdx n 0) :
    prependCoeff (q := 0) c j K = 0 := rfl

@[simp] theorem prependCoeff_succ (c : MultiIdx n (q + 1) → ℂ) (j : Fin n) (K : MultiIdx n q) :
    prependCoeff (q := q + 1) c j K = formCoeffExt c j K := by
  have hq : 1 ≤ q + 1 := Nat.succ_pos q
  simp only [prependCoeff, hq, ↓reduceDIte, formCoeffExt, CConvexGromov.formCoeffExt]
  split_ifs with hj <;> rfl

@[simp] theorem prependCoeff_of_mem (c : MultiIdx n q → ℂ) {j : Fin n} {K : MultiIdx n (q - 1)}
    (hj : j ∈ K.1) : prependCoeff c j K = 0 := by
  simp [prependCoeff, hj]

theorem prependCoeff_of_notMem (hq : 1 ≤ q) (c : MultiIdx n q → ℂ) {j : Fin n}
    {K : MultiIdx n (q - 1)} (hj : j ∉ K.1) :
    prependCoeff c j K = wedgeSign K.1 j * c (MultiIdx.insertPred hq j K hj) := by
  simp [prependCoeff, hq, hj]

@[simp] theorem prependCoeff_zero_fn (j : Fin n) (K : MultiIdx n (q - 1)) :
    prependCoeff (0 : MultiIdx n q → ℂ) j K = 0 := by
  by_cases hq : 1 ≤ q <;> by_cases hj : j ∈ K.1 <;> simp [prependCoeff, hq, hj]

theorem prependCoeff_add (c₁ c₂ : MultiIdx n q → ℂ) (j : Fin n) (K : MultiIdx n (q - 1)) :
    prependCoeff (c₁ + c₂) j K = prependCoeff c₁ j K + prependCoeff c₂ j K := by
  by_cases hq : 1 ≤ q
  · by_cases hj : j ∈ K.1
    · simp [prependCoeff, hq, hj]
    · simp [prependCoeff, hq, hj, mul_add]
  · simp [prependCoeff, hq]

theorem prependCoeff_sub (c₁ c₂ : MultiIdx n q → ℂ) (j : Fin n) (K : MultiIdx n (q - 1)) :
    prependCoeff (c₁ - c₂) j K = prependCoeff c₁ j K - prependCoeff c₂ j K := by
  by_cases hq : 1 ≤ q
  · by_cases hj : j ∈ K.1
    · simp [prependCoeff, hq, hj]
    · simp [prependCoeff, hq, hj, mul_sub]
  · simp [prependCoeff, hq]

theorem prependCoeff_smul (a : ℂ) (c : MultiIdx n q → ℂ) (j : Fin n) (K : MultiIdx n (q - 1)) :
    prependCoeff (fun J => a * c J) j K = a * prependCoeff c j K := by
  by_cases hq : 1 ≤ q
  · by_cases hj : j ∈ K.1
    · simp [prependCoeff, hq, hj]
    · simp only [prependCoeff, hq, ↓reduceDIte, hj]
      ring
  · simp [prependCoeff, hq]

theorem conj_prependCoeff (c : MultiIdx n q → ℂ) (j : Fin n) (K : MultiIdx n (q - 1)) :
    conj (prependCoeff c j K) = prependCoeff (fun J => conj (c J)) j K := by
  by_cases hq : 1 ≤ q
  · by_cases hj : j ∈ K.1
    · simp [prependCoeff, hq, hj]
    · simp [prependCoeff, hq, hj]
  · simp [prependCoeff, hq]

/-- Norm of `formCoeffExt`: `0` if `j ∈ K`, `‖η (insert j K)‖` if `j ∉ K`. -/
theorem norm_formCoeffExt (η : MultiIdx n (q + 1) → ℂ) (j : Fin n) (K : MultiIdx n q) :
    ‖formCoeffExt η j K‖ =
      if hj : j ∈ K.1 then 0 else ‖η (MultiIdx.insert j K hj)‖ := by
  by_cases hj : j ∈ K.1
  · simp [hj]
  · simp only [hj, ↓reduceDIte, formCoeffExt_of_notMem η hj, norm_mul, norm_wedgeSign, one_mul]

/-- Blueprint `pde:lem:W5-counting` and `c83:aux:W9-leibniz` (Step 7): sum of squared norms of
`η_{jK}` over all `|K| = q` and `j : Fin n` equals `(q + 1) ∑_{|J| = q + 1} ‖η_J‖²`. -/
theorem sum_norm_sq_formCoeffExt (η : MultiIdx n (q + 1) → ℂ) :
    (∑ K : MultiIdx n q, ∑ j : Fin n, ‖formCoeffExt η j K‖ ^ 2) =
      ((q : ℝ) + 1) * ∑ J : MultiIdx n (q + 1), ‖η J‖ ^ 2 := by
  have h1 : (∑ K : MultiIdx n q, ∑ j : Fin n, ‖formCoeffExt η j K‖ ^ 2) =
      ∑ K : MultiIdx n q, ∑ j : Fin n,
        if hj : j ∉ K.1 then ‖η (MultiIdx.insert j K hj)‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun j _ => ?_
    rw [norm_formCoeffExt]
    by_cases hj : j ∈ K.1 <;> simp [hj]
  rw [h1, ← MultiIdx.sum_mem_eq_sum_insert (fun _ J => ‖η J‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_const, J.2, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Blueprint `pde:lem:W5-counting` and `c83:aux:W9-leibniz` (Step 7): uniform-in-`q` counting
identity `∑_{|K| = q - 1} ∑_j ‖c_{jK}‖² = q ∑_{|J| = q} ‖c_J‖²`, valid for **every** `q : ℕ`
(including `q = 0` and `q > n`). -/
theorem sum_norm_sq_prependCoeff (c : MultiIdx n q → ℂ) :
    (∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ‖prependCoeff c j K‖ ^ 2) =
      (q : ℝ) * ∑ J : MultiIdx n q, ‖c J‖ ^ 2 := by
  cases q with
  | zero => simp
  | succ r =>
    simp only [prependCoeff_succ, Nat.cast_add, Nat.cast_one]
    exact sum_norm_sq_formCoeffExt c

/-- Single-slot antiholomorphic coefficient `f_{I, jK}` of `f : FormFiber n p q` for
`I : MultiIdx n p`, `j : Fin n`, `K : MultiIdx n (q - 1)` (`pde:def:frame-coefficients`,
`c87:def:Hq`, `c83:aux:W9-setting` (8)). -/
noncomputable def FormFiber.prependBar (f : FormFiber n p q) (I : MultiIdx n p) (j : Fin n)
    (K : MultiIdx n (q - 1)) : ℂ :=
  prependCoeff (FormFiber.coeff f I) j K

/-- Single-slot holomorphic coefficient `f_{iM, J}` of `f : FormFiber n p q` for `i : Fin n`,
`M : MultiIdx n (p - 1)`, `J : MultiIdx n q` (`found:exterior-algebra-contraction` (c)). -/
noncomputable def FormFiber.prependHol (f : FormFiber n p q) (i : Fin n) (M : MultiIdx n (p - 1))
    (J : MultiIdx n q) : ℂ :=
  prependCoeff (fun I => FormFiber.coeff f I J) i M

/-- Blueprint `pde:lem:W5-counting`: pointwise counting identity on `FormFiber n p q`,
`∑_I ∑_K ∑_j ‖f_{I, jK}‖² = q ‖f‖²`, valid for every `n, p, q : ℕ`. -/
theorem FormFiber.sum_norm_sq_prependBar (f : FormFiber n p q) :
    (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
      ‖FormFiber.prependBar f I j K‖ ^ 2) = (q : ℝ) * ‖f‖ ^ 2 := by
  simp only [FormFiber.prependBar, sum_norm_sq_prependCoeff, ← Finset.mul_sum,
    FormFiber.norm_sq_eq]

/-- Single-slot antiholomorphic coefficient function `u_{I, jK}` of `u : PQForm n p q`. -/
noncomputable def PQForm.prependBar (u : PQForm n p q) (I : MultiIdx n p) (j : Fin n)
    (K : MultiIdx n (q - 1)) : Cn n → ℂ :=
  fun z => FormFiber.prependBar (u z) I j K

/-- Single-slot holomorphic coefficient function `u_{iM, J}` of `u : PQForm n p q`. -/
noncomputable def PQForm.prependHol (u : PQForm n p q) (i : Fin n) (M : MultiIdx n (p - 1))
    (J : MultiIdx n q) : Cn n → ℂ :=
  fun z => FormFiber.prependHol (u z) i M J

@[simp] theorem PQForm.prependBar_apply (u : PQForm n p q) (I : MultiIdx n p) (j : Fin n)
    (K : MultiIdx n (q - 1)) (z : Cn n) :
    PQForm.prependBar u I j K z = FormFiber.prependBar (u z) I j K := rfl

@[simp] theorem PQForm.prependHol_apply (u : PQForm n p q) (i : Fin n) (M : MultiIdx n (p - 1))
    (J : MultiIdx n q) (z : Cn n) :
    PQForm.prependHol u i M J z = FormFiber.prependHol (u z) i M J := rfl

/-! ## 5. Arbitrary-tuple antisymmetric extension (`pde:def:frame-coefficients`) -/

/-- View a strictly increasing multi-index `I : MultiIdx n q` as its strictly increasing tuple
`Fin q → Fin n` via `Finset.orderEmbOfFin`. -/
def MultiIdx.toTuple (I : MultiIdx n q) : Fin q → Fin n :=
  I.1.orderEmbOfFin I.2

theorem MultiIdx.strictMono_toTuple (I : MultiIdx n q) : StrictMono I.toTuple :=
  (I.1.orderEmbOfFin I.2).strictMono

theorem MultiIdx.injective_toTuple (I : MultiIdx n q) : Function.Injective I.toTuple :=
  I.strictMono_toTuple.injective

theorem MultiIdx.toTuple_mem (I : MultiIdx n q) (r : Fin q) : I.toTuple r ∈ I.1 :=
  Finset.orderEmbOfFin_mem I.1 I.2 r

theorem MultiIdx.range_toTuple (I : MultiIdx n q) :
    Set.range I.toTuple = (I.1 : Set (Fin n)) :=
  Finset.range_orderEmbOfFin I.1 I.2

theorem MultiIdx.mem_iff_exists_toTuple (I : MultiIdx n q) (x : Fin n) :
    x ∈ I.1 ↔ ∃ r : Fin q, I.toTuple r = x := by
  rw [← Finset.mem_coe, ← I.range_toTuple, Set.mem_range]

/-- Build the underlying `MultiIdx n q` of an injective tuple `t : Fin q → Fin n`. -/
def MultiIdx.ofTuple {t : Fin q → Fin n} (ht : Function.Injective t) : MultiIdx n q :=
  ⟨Finset.univ.map ⟨t, ht⟩, by simp⟩

@[simp] theorem MultiIdx.mem_ofTuple {t : Fin q → Fin n} (ht : Function.Injective t) (x : Fin n) :
    x ∈ (MultiIdx.ofTuple ht).1 ↔ ∃ r : Fin q, t r = x := by
  simp [MultiIdx.ofTuple]

@[simp] theorem MultiIdx.ofTuple_toTuple (I : MultiIdx n q)
    (ht : Function.Injective I.toTuple := I.injective_toTuple) :
    MultiIdx.ofTuple ht = I := by
  apply MultiIdx.ext
  ext x
  rw [MultiIdx.mem_ofTuple, I.mem_iff_exists_toTuple]

theorem MultiIdx.toTuple_ofTuple_of_strictMono {t : Fin q → Fin n} (ht : StrictMono t) :
    (MultiIdx.ofTuple ht.injective).toTuple = t :=
  (Finset.orderEmbOfFin_unique _ (fun x => (MultiIdx.mem_ofTuple ht.injective (t x)).mpr ⟨x, rfl⟩)
    ht).symm

@[simp] theorem MultiIdx.ofTuple_comp_perm {t : Fin q → Fin n} (ht : Function.Injective t)
    (π : Equiv.Perm (Fin q))
    (htπ : Function.Injective (t ∘ π) := ht.comp π.injective) :
    MultiIdx.ofTuple htπ = MultiIdx.ofTuple ht := by
  apply MultiIdx.ext
  ext x
  simp only [MultiIdx.mem_ofTuple, Function.comp_apply]
  exact ⟨fun ⟨r, hr⟩ => ⟨π r, hr⟩, fun ⟨r, hr⟩ => ⟨π.symm r, by simpa using hr⟩⟩

/-- The unique sorting permutation `σ : Equiv.Perm (Fin q)` of an injective tuple
`t : Fin q → Fin n`, characterized by `(MultiIdx.ofTuple ht).toTuple ∘ σ = t` (equivalently,
`t ∘ σ.symm = (MultiIdx.ofTuple ht).toTuple` sorts `t` into strictly increasing order). -/
noncomputable def sortPerm {t : Fin q → Fin n} (ht : Function.Injective t) :
    Equiv.Perm (Fin q) :=
  let I := MultiIdx.ofTuple ht
  let e₁ : Fin q ≃ I.1 :=
    Equiv.ofBijective (fun r => ⟨t r, (MultiIdx.mem_ofTuple ht (t r)).mpr ⟨r, rfl⟩⟩)
      ⟨fun r₁ r₂ h => ht (Subtype.mk.inj h),
        fun ⟨x, hx⟩ => by
          obtain ⟨r, rfl⟩ := (MultiIdx.mem_ofTuple ht x).mp hx
          exact ⟨r, rfl⟩⟩
  let e₂ : Fin q ≃ I.1 :=
    Equiv.ofBijective (fun r => ⟨I.toTuple r, I.toTuple_mem r⟩)
      ⟨fun r₁ r₂ h => I.injective_toTuple (Subtype.mk.inj h),
        fun ⟨x, hx⟩ => by
          obtain ⟨r, rfl⟩ := (I.mem_iff_exists_toTuple x).mp hx
          exact ⟨r, rfl⟩⟩
  e₁.trans e₂.symm

@[simp] theorem toTuple_sortPerm_apply {t : Fin q → Fin n} (ht : Function.Injective t)
    (r : Fin q) : (MultiIdx.ofTuple ht).toTuple (sortPerm ht r) = t r := by
  let I := MultiIdx.ofTuple ht
  let e₁ : Fin q ≃ I.1 :=
    Equiv.ofBijective (fun r => ⟨t r, (MultiIdx.mem_ofTuple ht (t r)).mpr ⟨r, rfl⟩⟩)
      ⟨fun r₁ r₂ h => ht (Subtype.mk.inj h),
        fun ⟨x, hx⟩ => by
          obtain ⟨r, rfl⟩ := (MultiIdx.mem_ofTuple ht x).mp hx
          exact ⟨r, rfl⟩⟩
  let e₂ : Fin q ≃ I.1 :=
    Equiv.ofBijective (fun r => ⟨I.toTuple r, I.toTuple_mem r⟩)
      ⟨fun r₁ r₂ h => I.injective_toTuple (Subtype.mk.inj h),
        fun ⟨x, hx⟩ => by
          obtain ⟨r, rfl⟩ := (I.mem_iff_exists_toTuple x).mp hx
          exact ⟨r, rfl⟩⟩
  have he₂ : ∀ s : Fin q, (e₂ s).1 = I.toTuple s := fun _ => rfl
  have he₁ : (e₁ r).1 = t r := rfl
  have h : (e₂ (e₂.symm (e₁ r))).1 = t r := by
    rw [Equiv.apply_symm_apply]
    exact he₁
  rw [← he₂]
  exact h

@[simp] theorem toTuple_comp_sortPerm {t : Fin q → Fin n} (ht : Function.Injective t) :
    (MultiIdx.ofTuple ht).toTuple ∘ sortPerm ht = t :=
  funext (toTuple_sortPerm_apply ht)

@[simp] theorem comp_sortPerm_symm {t : Fin q → Fin n} (ht : Function.Injective t) :
    t ∘ (sortPerm ht).symm = (MultiIdx.ofTuple ht).toTuple := by
  funext r
  simpa using (toTuple_sortPerm_apply ht ((sortPerm ht).symm r)).symm

theorem sortPerm_unique {t : Fin q → Fin n} (ht : Function.Injective t)
    {σ : Equiv.Perm (Fin q)} (hσ : (MultiIdx.ofTuple ht).toTuple ∘ σ = t) :
    σ = sortPerm ht := by
  apply Equiv.Perm.ext
  intro r
  apply (MultiIdx.ofTuple ht).injective_toTuple
  have h1 := congrFun hσ r
  simp only [Function.comp_apply] at h1
  rw [h1, toTuple_sortPerm_apply]

theorem sortPerm_of_strictMono {t : Fin q → Fin n} (ht : StrictMono t) :
    sortPerm ht.injective = 1 := by
  symm
  apply sortPerm_unique
  rw [MultiIdx.toTuple_ofTuple_of_strictMono ht]
  rfl

@[simp] theorem sortPerm_toTuple (I : MultiIdx n q)
    (ht : Function.Injective I.toTuple := I.injective_toTuple) :
    sortPerm ht = 1 :=
  sortPerm_of_strictMono I.strictMono_toTuple

theorem sortPerm_comp_perm {t : Fin q → Fin n} (ht : Function.Injective t)
    (π : Equiv.Perm (Fin q))
    (htπ : Function.Injective (t ∘ π) := ht.comp π.injective) :
    sortPerm htπ = sortPerm ht * π := by
  symm
  apply sortPerm_unique
  funext r
  simp only [Function.comp_apply, Equiv.Perm.coe_mul, MultiIdx.ofTuple_comp_perm ht π]
  exact toTuple_sortPerm_apply ht (π r)

/-- Integer sorting sign of an arbitrary tuple `t : Fin q → Fin n`: `0` if `t` repeats an index,
and `Equiv.Perm.sign (sortPerm ht) ∈ {-1, 1}` when `t` is injective. -/
noncomputable def tupleSignInt (t : Fin q → Fin n) : ℤ :=
  if ht : Function.Injective t then (Equiv.Perm.sign (sortPerm ht) : ℤ) else 0

/-- Complex sorting sign of an arbitrary tuple `t : Fin q → Fin n`. -/
noncomputable def tupleSign (t : Fin q → Fin n) : ℂ :=
  (tupleSignInt t : ℂ)

theorem tupleSign_eq_intCast (t : Fin q → Fin n) :
    tupleSign t = (tupleSignInt t : ℂ) := rfl

theorem tupleSign_of_not_injective {t : Fin q → Fin n} (h : ¬ Function.Injective t) :
    tupleSign t = 0 := by
  simp [tupleSign, tupleSignInt, h]

theorem tupleSign_of_injective {t : Fin q → Fin n} (ht : Function.Injective t) :
    tupleSign t = ((Equiv.Perm.sign (sortPerm ht) : ℤ) : ℂ) := by
  simp [tupleSign, tupleSignInt, ht]

theorem tupleSign_of_strictMono {t : Fin q → Fin n} (ht : StrictMono t) :
    tupleSign t = 1 := by
  simp [tupleSign, tupleSignInt, ht.injective, sortPerm_of_strictMono ht]

@[simp] theorem tupleSign_toTuple (I : MultiIdx n q) : tupleSign I.toTuple = 1 :=
  tupleSign_of_strictMono I.strictMono_toTuple

@[simp] theorem conj_tupleSign (t : Fin q → Fin n) : conj (tupleSign t) = tupleSign t := by
  simp [tupleSign]

theorem norm_tupleSign_of_injective {t : Fin q → Fin n} (ht : Function.Injective t) :
    ‖tupleSign t‖ = 1 := by
  rw [tupleSign_of_injective ht]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (sortPerm ht)) with h | h <;> simp [h]

theorem tupleSign_mul_self_of_injective {t : Fin q → Fin n} (ht : Function.Injective t) :
    tupleSign t * tupleSign t = 1 := by
  rw [tupleSign_of_injective ht]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (sortPerm ht)) with h | h <;> simp [h]

theorem tupleSign_comp_perm (t : Fin q → Fin n) (π : Equiv.Perm (Fin q)) :
    tupleSign (t ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * tupleSign t := by
  by_cases ht : Function.Injective t
  · have htπ : Function.Injective (t ∘ π) := ht.comp π.injective
    rw [tupleSign_of_injective htπ, tupleSign_of_injective ht, sortPerm_comp_perm ht π, map_mul]
    push_cast
    ring
  · have htπ : ¬ Function.Injective (t ∘ π) := fun h =>
      ht fun a b hab => π.symm.injective (h (by simpa using hab))
    rw [tupleSign_of_not_injective htπ, tupleSign_of_not_injective ht, mul_zero]

/-- Single-factor antisymmetric extension of `c : MultiIdx n q → ℂ` to arbitrary tuples
`t : Fin q → Fin n`: `0` if `t` repeats an entry, otherwise `tupleSign t * c (ofTuple ht)`. -/
noncomputable def tupleExt1 (c : MultiIdx n q → ℂ) (t : Fin q → Fin n) : ℂ :=
  if ht : Function.Injective t then
    tupleSign t * c (MultiIdx.ofTuple ht)
  else 0

theorem tupleExt1_of_not_injective (c : MultiIdx n q → ℂ) {t : Fin q → Fin n}
    (h : ¬ Function.Injective t) : tupleExt1 c t = 0 := by
  simp [tupleExt1, h]

theorem tupleExt1_eq_zero_of_eq (c : MultiIdx n q → ℂ) {t : Fin q → Fin n} {i j : Fin q}
    (hij : i ≠ j) (ht : t i = t j) : tupleExt1 c t = 0 :=
  tupleExt1_of_not_injective c fun hinj => hij (hinj ht)

theorem tupleExt1_of_injective (c : MultiIdx n q → ℂ) {t : Fin q → Fin n}
    (ht : Function.Injective t) :
    tupleExt1 c t = tupleSign t * c (MultiIdx.ofTuple ht) := by
  simp [tupleExt1, ht]

theorem tupleExt1_of_strictMono (c : MultiIdx n q → ℂ) {t : Fin q → Fin n} (ht : StrictMono t) :
    tupleExt1 c t = c (MultiIdx.ofTuple ht.injective) := by
  rw [tupleExt1_of_injective c ht.injective, tupleSign_of_strictMono ht, one_mul]

@[simp] theorem tupleExt1_toTuple (c : MultiIdx n q → ℂ) (I : MultiIdx n q) :
    tupleExt1 c I.toTuple = c I := by
  rw [tupleExt1_of_strictMono c I.strictMono_toTuple, MultiIdx.ofTuple_toTuple]

theorem tupleExt1_comp_perm (c : MultiIdx n q → ℂ) (t : Fin q → Fin n) (π : Equiv.Perm (Fin q)) :
    tupleExt1 c (t ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * tupleExt1 c t := by
  by_cases ht : Function.Injective t
  · have htπ : Function.Injective (t ∘ π) := ht.comp π.injective
    rw [tupleExt1_of_injective c htπ, tupleExt1_of_injective c ht,
      MultiIdx.ofTuple_comp_perm ht π, tupleSign_comp_perm, mul_assoc]
  · have htπ : ¬ Function.Injective (t ∘ π) := fun h =>
      ht fun a b hab => π.symm.injective (h (by simpa using hab))
    rw [tupleExt1_of_not_injective c htπ, tupleExt1_of_not_injective c ht, mul_zero]

theorem tupleExt1_swap (c : MultiIdx n q → ℂ) (t : Fin q → Fin n) {i j : Fin q} (hij : i ≠ j) :
    tupleExt1 c (t ∘ Equiv.swap i j) = -tupleExt1 c t := by
  rw [tupleExt1_comp_perm, Equiv.Perm.sign_swap hij]
  simp

@[simp] theorem tupleExt1_zero (t : Fin q → Fin n) :
    tupleExt1 (0 : MultiIdx n q → ℂ) t = 0 := by
  by_cases ht : Function.Injective t <;> simp [tupleExt1, ht]

theorem tupleExt1_add (c₁ c₂ : MultiIdx n q → ℂ) (t : Fin q → Fin n) :
    tupleExt1 (c₁ + c₂) t = tupleExt1 c₁ t + tupleExt1 c₂ t := by
  by_cases ht : Function.Injective t
  · simp [tupleExt1, ht, mul_add]
  · simp [tupleExt1, ht]

theorem tupleExt1_sub (c₁ c₂ : MultiIdx n q → ℂ) (t : Fin q → Fin n) :
    tupleExt1 (c₁ - c₂) t = tupleExt1 c₁ t - tupleExt1 c₂ t := by
  by_cases ht : Function.Injective t
  · simp [tupleExt1, ht, mul_sub]
  · simp [tupleExt1, ht]

theorem tupleExt1_smul (a : ℂ) (c : MultiIdx n q → ℂ) (t : Fin q → Fin n) :
    tupleExt1 (fun I => a * c I) t = a * tupleExt1 c t := by
  by_cases ht : Function.Injective t
  · simp only [tupleExt1, ht, ↓reduceDIte]
    ring
  · simp [tupleExt1, ht]

theorem conj_tupleExt1 (c : MultiIdx n q → ℂ) (t : Fin q → Fin n) :
    conj (tupleExt1 c t) = tupleExt1 (fun I => conj (c I)) t := by
  by_cases ht : Function.Injective t <;> simp [tupleExt1, ht]

/-- Helper: injectivity of `(j, K.toTuple)` when `j ∉ K`. -/
theorem MultiIdx.injective_cons_toTuple {j : Fin n} {K : MultiIdx n q} (hj : j ∉ K.1) :
    Function.Injective (Fin.cons (α := fun _ => Fin n) j K.toTuple) := by
  intro a b
  refine Fin.cases ?_ (fun r₁ => ?_) a <;> refine Fin.cases ?_ (fun r₂ => ?_) b <;> intro hab
  · rfl
  · exfalso
    simp only [Fin.cons_zero, Fin.cons_succ] at hab
    exact hj (hab ▸ K.toTuple_mem r₂)
  · exfalso
    simp only [Fin.cons_zero, Fin.cons_succ] at hab
    exact hj (hab.symm ▸ K.toTuple_mem r₁)
  · simp only [Fin.cons_succ] at hab
    exact congrArg Fin.succ (K.injective_toTuple hab)

@[simp] theorem MultiIdx.ofTuple_cons_toTuple {j : Fin n} {K : MultiIdx n q} (hj : j ∉ K.1)
    (ht : Function.Injective (Fin.cons (α := fun _ => Fin n) j K.toTuple) :=
      MultiIdx.injective_cons_toTuple hj) :
    MultiIdx.ofTuple ht = MultiIdx.insert j K hj := by
  apply MultiIdx.ext
  ext x
  rw [MultiIdx.mem_ofTuple, MultiIdx.coe_insert, Finset.mem_insert, Fin.exists_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, K.mem_iff_exists_toTuple]
  exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

/-- Sorting sign of a prepended tuple `Fin.cons j K.toTuple` equals `0` if `j ∈ K` and
`wedgeSign K.1 j` if `j ∉ K`. -/
theorem tupleSign_cons (j : Fin n) (K : MultiIdx n q) :
    tupleSign (Fin.cons (α := fun _ => Fin n) j K.toTuple) =
      if j ∈ K.1 then 0 else wedgeSign K.1 j := by
  by_cases hj : j ∈ K.1
  · simp only [hj, ↓reduceIte]
    obtain ⟨r, rfl⟩ := (K.mem_iff_exists_toTuple j).mp hj
    apply tupleSign_of_not_injective
    intro hinj
    have h0 : Fin.cons (α := fun _ => Fin n) (K.toTuple r) K.toTuple 0 =
        Fin.cons (α := fun _ => Fin n) (K.toTuple r) K.toTuple r.succ := rfl
    exact Fin.succ_ne_zero r (hinj h0).symm
  · simp only [hj, ↓reduceIte]
    have ht : Function.Injective (Fin.cons (α := fun _ => Fin n) j K.toTuple) :=
      MultiIdx.injective_cons_toTuple hj
    let m_nat : ℕ := (K.1.filter (· < j)).card
    have hm_le : m_nat ≤ q := by
      calc m_nat ≤ K.1.card := Finset.card_filter_le _ _
        _ = q := K.2
    let m : Fin (q + 1) := ⟨m_nat, Nat.lt_succ_of_le hm_le⟩
    let S : Finset (Fin q) := Finset.univ.filter (fun r : Fin q => K.toTuple r < j)
    have hS_card : S.card = m_nat := by
      have hmap : Finset.map ⟨K.toTuple, K.injective_toTuple⟩ S = K.1.filter (· < j) := by
        ext x
        simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, K.mem_iff_exists_toTuple]
        exact ⟨fun ⟨r, hr, hx⟩ => ⟨⟨r, hx⟩, hx ▸ hr⟩,
          fun ⟨⟨r, hx⟩, hlt⟩ => ⟨r, hx.symm ▸ hlt, hx⟩⟩
      change S.card = (K.1.filter (· < j)).card
      rw [← hmap, Finset.card_map]
    have hr_lt_iff : ∀ r : Fin q, K.toTuple r < j ↔ r.val < m_nat := by
      intro r
      constructor
      · intro hr
        by_contra hge
        push Not at hge
        have hsub : Finset.Iic r ⊆ S := by
          intro s hs
          simp only [Finset.mem_Iic] at hs
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact lt_of_le_of_lt (K.strictMono_toTuple.monotone hs) hr
        have hcard := Finset.card_le_card hsub
        rw [Fin.card_Iic, hS_card] at hcard
        omega
      · intro hr
        by_contra hge
        have hjlt : j < K.toTuple r :=
          lt_of_le_of_ne (le_of_not_gt hge) fun heq => hj (heq ▸ K.toTuple_mem r)
        have hsub : S ⊆ Finset.Iio r := by
          intro s hs
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          simp only [Finset.mem_Iio]
          exact K.strictMono_toTuple.lt_iff_lt.mp (lt_trans hs hjlt)
        have hcard := Finset.card_le_card hsub
        rw [Fin.card_Iio, hS_card] at hcard
        omega
    have hr_gt_iff : ∀ r : Fin q, j < K.toTuple r ↔ m_nat ≤ r.val := by
      intro r
      constructor
      · intro hgt
        have := (hr_lt_iff r).not.mp (not_lt_of_gt hgt)
        omega
      · intro hge
        have hnot : ¬ K.toTuple r < j := (hr_lt_iff r).not.mpr (by omega)
        exact lt_of_le_of_ne (le_of_not_gt hnot) fun heq => hj (heq ▸ K.toTuple_mem r)
    let f : Fin (q + 1) → Fin n :=
      Fin.cons (α := fun _ => Fin n) j K.toTuple ∘ m.cycleRange
    have hf_val : ∀ a : Fin (q + 1),
        f a = if ha : a.val < m_nat then K.toTuple ⟨a.val, Nat.lt_of_lt_of_le ha hm_le⟩
              else if _ : a.val = m_nat then j
              else K.toTuple ⟨a.val - 1, by omega⟩ := by
      intro a
      change Fin.cons (α := fun _ => Fin n) j K.toTuple (m.cycleRange a) = _
      split_ifs with hlt heq
      · have ham : a < m := Fin.lt_def.mpr hlt
        have hcyc : (m.cycleRange a).val = a.val + 1 := Fin.coe_cycleRange_of_lt ham
        have hsucc : m.cycleRange a = (⟨a.val, Nat.lt_of_lt_of_le hlt hm_le⟩ : Fin q).succ :=
          Fin.ext hcyc
        rw [hsucc, Fin.cons_succ]
      · have ham : a = m := Fin.ext heq
        rw [ham, Fin.cycleRange_self, Fin.cons_zero]
      · have hgt : m < a := by simp only [Fin.lt_def, m]; omega
        rw [Fin.cycleRange_of_gt hgt]
        have hsucc : a = (⟨a.val - 1, by omega⟩ : Fin q).succ := Fin.ext (by simp; omega)
        conv_lhs => rw [hsucc, Fin.cons_succ]
    have hf_strict : StrictMono f := by
      intro a b hab
      have hab_val : a.val < b.val := Fin.lt_def.mp hab
      rw [hf_val a, hf_val b]
      split_ifs with ha1 ha2 hb1 hb2 hb3 hb4 hb5 hb6
      · exact K.strictMono_toTuple (by simp only [Fin.lt_def]; omega)
      · exact (hr_lt_iff _).mpr ha1
      · exact lt_trans ((hr_lt_iff _).mpr ha1)
          ((hr_gt_iff ⟨b.val - 1, by omega⟩).mpr (by dsimp; omega))
      · omega
      · omega
      · exact (hr_gt_iff ⟨b.val - 1, by omega⟩).mpr (by dsimp; omega)
      · omega
      · omega
      · exact K.strictMono_toTuple (by simp only [Fin.lt_def]; omega)
    have hf_mem : ∀ a : Fin (q + 1), f a ∈ (MultiIdx.ofTuple ht).1 := fun a =>
      (MultiIdx.mem_ofTuple ht (f a)).mpr ⟨m.cycleRange a, rfl⟩
    have hf_eq : f = (MultiIdx.ofTuple ht).toTuple :=
      Finset.orderEmbOfFin_unique _ hf_mem hf_strict
    have hsort : sortPerm ht = m.cycleRange.symm := by
      symm
      apply sortPerm_unique
      funext a
      change (MultiIdx.ofTuple ht).toTuple (m.cycleRange.symm a) =
        Fin.cons (α := fun _ => Fin n) j K.toTuple a
      rw [← hf_eq]
      simp [f]
    rw [tupleSign_of_injective ht, hsort]
    have hsign : Equiv.Perm.sign m.cycleRange.symm = (-1) ^ m_nat := by
      rw [← Equiv.Perm.inv_def, map_inv, Fin.sign_cycleRange, Int.units_inv_eq_self]
    rw [hsign]
    simp [wedgeSign, CConvexGromov.wedgeSign, m_nat]

/-- **Agreement theorem**: the general arbitrary-tuple antisymmetric extension `tupleExt1` evaluated
on `Fin.cons j K.toTuple` (`(j, k_1, …, k_q)`) equals `formCoeffExt c j K` (`c_{jK}`). -/
@[simp] theorem tupleExt1_cons (c : MultiIdx n (q + 1) → ℂ) (j : Fin n) (K : MultiIdx n q) :
    tupleExt1 c (Fin.cons (α := fun _ => Fin n) j K.toTuple) = formCoeffExt c j K := by
  by_cases hj : j ∈ K.1
  · have hnot : ¬ Function.Injective (Fin.cons (α := fun _ => Fin n) j K.toTuple) := by
      intro hinj
      have hts := norm_tupleSign_of_injective hinj
      simp [tupleSign_cons, hj] at hts
    rw [tupleExt1_of_not_injective c hnot, formCoeffExt_of_mem c hj]
  · have hinj : Function.Injective (Fin.cons (α := fun _ => Fin n) j K.toTuple) :=
      MultiIdx.injective_cons_toTuple hj
    rw [tupleExt1_of_injective c hinj, tupleSign_cons]
    simp only [hj, ↓reduceIte, MultiIdx.ofTuple_cons_toTuple hj, formCoeffExt_of_notMem c hj]

/-- Two-slot `(p,q)` antisymmetric coefficient extension (`pde:def:frame-coefficients`) of
`c : MultiIdx n p → MultiIdx n q → ℂ` to arbitrary tuples `tI : Fin p → Fin n`,
`tJ : Fin q → Fin n`: vanishes if an index repeats in `tI` or in `tJ`, and otherwise equals
`tupleSign tI * tupleSign tJ * c (ofTuple hI) (ofTuple hJ)`. -/
noncomputable def tupleExt (c : MultiIdx n p → MultiIdx n q → ℂ)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n) : ℂ :=
  tupleExt1 (fun I => tupleExt1 (c I) tJ) tI

/-- Explicit characterization of `tupleExt` matching `pde:def:frame-coefficients` verbatim. -/
theorem tupleExt_eq (c : MultiIdx n p → MultiIdx n q → ℂ)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n) :
    tupleExt c tI tJ =
      if hI : Function.Injective tI then
        if hJ : Function.Injective tJ then
          tupleSign tI * tupleSign tJ * c (MultiIdx.ofTuple hI) (MultiIdx.ofTuple hJ)
        else 0
      else 0 := by
  unfold tupleExt
  by_cases hI : Function.Injective tI
  · simp only [hI, ↓reduceDIte, tupleExt1_of_injective _ hI]
    by_cases hJ : Function.Injective tJ
    · simp only [hJ, ↓reduceDIte, tupleExt1_of_injective _ hJ]
      ring
    · simp [hJ, tupleExt1_of_not_injective _ hJ]
  · simp [hI, tupleExt1_of_not_injective _ hI]

theorem tupleExt_of_not_injective_left (c : MultiIdx n p → MultiIdx n q → ℂ)
    {tI : Fin p → Fin n} (hI : ¬ Function.Injective tI) (tJ : Fin q → Fin n) :
    tupleExt c tI tJ = 0 :=
  tupleExt1_of_not_injective _ hI

theorem tupleExt_of_not_injective_right (c : MultiIdx n p → MultiIdx n q → ℂ)
    (tI : Fin p → Fin n) {tJ : Fin q → Fin n} (hJ : ¬ Function.Injective tJ) :
    tupleExt c tI tJ = 0 := by
  simp [tupleExt_eq, hJ]

@[simp] theorem tupleExt_toTuple_left (c : MultiIdx n p → MultiIdx n q → ℂ)
    (I : MultiIdx n p) (tJ : Fin q → Fin n) :
    tupleExt c I.toTuple tJ = tupleExt1 (c I) tJ :=
  tupleExt1_toTuple _ I

@[simp] theorem tupleExt_toTuple_right (c : MultiIdx n p → MultiIdx n q → ℂ)
    (tI : Fin p → Fin n) (J : MultiIdx n q) :
    tupleExt c tI J.toTuple = tupleExt1 (fun I => c I J) tI := by
  unfold tupleExt
  congr 1
  funext I
  exact tupleExt1_toTuple (c I) J

@[simp] theorem tupleExt_toTuple_toTuple (c : MultiIdx n p → MultiIdx n q → ℂ)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    tupleExt c I.toTuple J.toTuple = c I J := by
  rw [tupleExt_toTuple_left, tupleExt1_toTuple]

/-- Full permutation antisymmetry in both `I`-tuple and `J`-tuple slots. -/
theorem tupleExt_comp_perm (c : MultiIdx n p → MultiIdx n q → ℂ)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n)
    (π₁ : Equiv.Perm (Fin p)) (π₂ : Equiv.Perm (Fin q)) :
    tupleExt c (tI ∘ π₁) (tJ ∘ π₂) =
      ((Equiv.Perm.sign π₁ : ℤ) : ℂ) * ((Equiv.Perm.sign π₂ : ℤ) : ℂ) * tupleExt c tI tJ := by
  unfold tupleExt
  rw [tupleExt1_comp_perm]
  have h2 : (fun I => tupleExt1 (c I) (tJ ∘ π₂)) =
      fun I => ((Equiv.Perm.sign π₂ : ℤ) : ℂ) * tupleExt1 (c I) tJ := by
    funext I
    exact tupleExt1_comp_perm (c I) tJ π₂
  rw [h2, tupleExt1_smul]
  ring

theorem tupleExt_swap_left (c : MultiIdx n p → MultiIdx n q → ℂ)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n) {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) :
    tupleExt c (tI ∘ Equiv.swap i₁ i₂) tJ = -tupleExt c tI tJ := by
  simpa [Equiv.Perm.sign_swap hi] using
    tupleExt_comp_perm c tI tJ (Equiv.swap i₁ i₂) 1

theorem tupleExt_swap_right (c : MultiIdx n p → MultiIdx n q → ℂ)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n) {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) :
    tupleExt c tI (tJ ∘ Equiv.swap j₁ j₂) = -tupleExt c tI tJ := by
  simpa [Equiv.Perm.sign_swap hj] using
    tupleExt_comp_perm c tI tJ 1 (Equiv.swap j₁ j₂)

/-- `tupleExt` on `(I.toTuple, Fin.cons j K.toTuple)` agrees with `formCoeffExt (c I) j K`. -/
@[simp] theorem tupleExt_toTuple_cons (c : MultiIdx n p → MultiIdx n (q + 1) → ℂ)
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n q) :
    tupleExt c I.toTuple (Fin.cons (α := fun _ => Fin n) j K.toTuple) =
      formCoeffExt (c I) j K := by
  rw [tupleExt_toTuple_left, tupleExt1_cons]

/-- `tupleExt` on `(Fin.cons i M.toTuple, J.toTuple)` agrees with holomorphic single-slot
extension `formCoeffExt (fun I => c I J) i M` (`found:exterior-algebra-contraction` (c)). -/
@[simp] theorem tupleExt_cons_toTuple (c : MultiIdx n (p + 1) → MultiIdx n q → ℂ)
    (i : Fin n) (M : MultiIdx n p) (J : MultiIdx n q) :
    tupleExt c (Fin.cons (α := fun _ => Fin n) i M.toTuple) J.toTuple =
      formCoeffExt (fun I => c I J) i M := by
  rw [tupleExt_toTuple_right, tupleExt1_cons]

/-- Arbitrary-tuple coefficient `f_{tI, tJ}` of a fibre element `f : FormFiber n p q`. -/
noncomputable def FormFiber.tupleCoeff (f : FormFiber n p q)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n) : ℂ :=
  tupleExt (FormFiber.coeff f) tI tJ

/-- Arbitrary-tuple coefficient function `u_{tI, tJ}` of a `(p,q)`-form `u : PQForm n p q`. -/
noncomputable def PQForm.tupleCoeff (u : PQForm n p q)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n) : Cn n → ℂ :=
  fun z => FormFiber.tupleCoeff (u z) tI tJ

@[simp] theorem FormFiber.tupleCoeff_toTuple (f : FormFiber n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.tupleCoeff f I.toTuple J.toTuple = FormFiber.coeff f I J :=
  tupleExt_toTuple_toTuple (FormFiber.coeff f) I J

theorem FormFiber.tupleCoeff_comp_perm (f : FormFiber n p q)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n)
    (π₁ : Equiv.Perm (Fin p)) (π₂ : Equiv.Perm (Fin q)) :
    FormFiber.tupleCoeff f (tI ∘ π₁) (tJ ∘ π₂) =
      ((Equiv.Perm.sign π₁ : ℤ) : ℂ) * ((Equiv.Perm.sign π₂ : ℤ) : ℂ) *
        FormFiber.tupleCoeff f tI tJ :=
  tupleExt_comp_perm (FormFiber.coeff f) tI tJ π₁ π₂

@[simp] theorem FormFiber.tupleCoeff_cons_bar (f : FormFiber n p (q + 1))
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n q) :
    FormFiber.tupleCoeff f I.toTuple (Fin.cons (α := fun _ => Fin n) j K.toTuple) =
      FormFiber.prependBar f I j K := by
  simp [FormFiber.tupleCoeff, FormFiber.prependBar]

@[simp] theorem FormFiber.tupleCoeff_cons_hol (f : FormFiber n (p + 1) q)
    (i : Fin n) (M : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.tupleCoeff f (Fin.cons (α := fun _ => Fin n) i M.toTuple) J.toTuple =
      FormFiber.prependHol f i M J := by
  simp [FormFiber.tupleCoeff, FormFiber.prependHol]

@[simp] theorem PQForm.tupleCoeff_apply (u : PQForm n p q)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n) (z : Cn n) :
    PQForm.tupleCoeff u tI tJ z = FormFiber.tupleCoeff (u z) tI tJ := rfl

@[simp] theorem PQForm.tupleCoeff_toTuple (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    PQForm.tupleCoeff u I.toTuple J.toTuple = PQForm.coeff u I J := by
  funext z
  exact FormFiber.tupleCoeff_toTuple (u z) I J

/-! ## 6. Coordinate-permutation pullback (`c87:aux:W8-permute`) -/

/-- Image of a multi-index `I : MultiIdx n q` under a coordinate permutation `σ : Perm (Fin n)`. -/
def MultiIdx.mapPerm (σ : Equiv.Perm (Fin n)) (I : MultiIdx n q) : MultiIdx n q :=
  ⟨I.1.map σ.toEmbedding, by simp [I.2]⟩

@[simp] theorem MultiIdx.mem_mapPerm (σ : Equiv.Perm (Fin n)) (I : MultiIdx n q) (j : Fin n) :
    j ∈ (MultiIdx.mapPerm σ I).1 ↔ σ.symm j ∈ I.1 := by
  simp only [MultiIdx.mapPerm, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨a, ha, h⟩ => by subst h; simpa using ha,
    fun h => ⟨σ.symm j, h, σ.apply_symm_apply j⟩⟩

/-- Multi-index bijection induced by `σ : Equiv.Perm (Fin n)`. -/
def MultiIdx.permEquiv (σ : Equiv.Perm (Fin n)) (q : ℕ) : MultiIdx n q ≃ MultiIdx n q where
  toFun := MultiIdx.mapPerm σ
  invFun := MultiIdx.mapPerm σ.symm
  left_inv I := by apply MultiIdx.ext; ext x; simp
  right_inv I := by apply MultiIdx.ext; ext x; simp

@[simp] theorem MultiIdx.ofTuple_comp_perm_left (σ : Equiv.Perm (Fin n)) (I : MultiIdx n q)
    (ht : Function.Injective (σ ∘ I.toTuple) := σ.injective.comp I.injective_toTuple) :
    MultiIdx.ofTuple ht = MultiIdx.mapPerm σ I := by
  apply MultiIdx.ext
  ext x
  simp only [MultiIdx.mem_ofTuple, Function.comp_apply, MultiIdx.mem_mapPerm,
    I.mem_iff_exists_toTuple]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, by rw [← hr, σ.symm_apply_apply]⟩,
    fun ⟨r, hr⟩ => ⟨r, by rw [hr, σ.apply_symm_apply]⟩⟩

/-- Coordinate-permutation linear map `A_σ(w)_a = w_{σ(a)}` on `ℂⁿ` (`c87:aux:W8-permute`). -/
def Cn.permCoord (σ : Equiv.Perm (Fin n)) (w : Cn n) : Cn n :=
  Cn.mk fun a => w (σ a)

@[simp] theorem Cn.permCoord_apply (σ : Equiv.Perm (Fin n)) (w : Cn n) (a : Fin n) :
    Cn.permCoord σ w a = w (σ a) := rfl

@[simp] theorem Cn.permCoord_one (w : Cn n) : Cn.permCoord (1 : Equiv.Perm (Fin n)) w = w :=
  Cn.ext fun _ => rfl

theorem Cn.permCoord_mul (τ σ : Equiv.Perm (Fin n)) (w : Cn n) :
    Cn.permCoord τ (Cn.permCoord σ w) = Cn.permCoord (σ * τ) w :=
  Cn.ext fun _ => rfl

@[simp] theorem Cn.permCoord_symm_apply (σ : Equiv.Perm (Fin n)) (w : Cn n) :
    Cn.permCoord σ.symm (Cn.permCoord σ w) = w :=
  Cn.ext fun a => by simp [Cn.permCoord]

/-- Fibrewise pullback `σ^* f` of `f : FormFiber n p q` under `A_σ(w)_a = w_{σ(a)}`
(`A_σ^* dz_a = dw_{σ(a)}`, `c87:aux:W8-permute` Step 6):
`(σ^* f)_{I', J'} = f_{σ⁻¹(I'), σ⁻¹(J')}`. -/
noncomputable def FormFiber.pullbackPerm (σ : Equiv.Perm (Fin n)) (f : FormFiber n p q) :
    FormFiber n p q :=
  FormFiber.ofCoeff fun I' J' => FormFiber.tupleCoeff f (σ.symm ∘ I'.toTuple) (σ.symm ∘ J'.toTuple)

@[simp] theorem FormFiber.coeff_pullbackPerm (σ : Equiv.Perm (Fin n)) (f : FormFiber n p q)
    (I' : MultiIdx n p) (J' : MultiIdx n q) :
    FormFiber.coeff (FormFiber.pullbackPerm σ f) I' J' =
      FormFiber.tupleCoeff f (σ.symm ∘ I'.toTuple) (σ.symm ∘ J'.toTuple) := rfl

/-- Evaluating `(σ^* f).tupleCoeff` on arbitrary tuples composes both tuples on the left with
`σ⁻¹`. -/
theorem FormFiber.tupleCoeff_pullbackPerm (σ : Equiv.Perm (Fin n)) (f : FormFiber n p q)
    (tI : Fin p → Fin n) (tJ : Fin q → Fin n) :
    FormFiber.tupleCoeff (FormFiber.pullbackPerm σ f) tI tJ =
      FormFiber.tupleCoeff f (σ.symm ∘ tI) (σ.symm ∘ tJ) := by
  by_cases hI : Function.Injective tI
  · by_cases hJ : Function.Injective tJ
    · have hI_eq : tI = (MultiIdx.ofTuple hI).toTuple ∘ sortPerm hI :=
        (toTuple_comp_sortPerm hI).symm
      have hJ_eq : tJ = (MultiIdx.ofTuple hJ).toTuple ∘ sortPerm hJ :=
        (toTuple_comp_sortPerm hJ).symm
      conv_lhs => rw [hI_eq, hJ_eq]
      rw [FormFiber.tupleCoeff_comp_perm, FormFiber.tupleCoeff_toTuple,
        FormFiber.coeff_pullbackPerm]
      have hcompI : σ.symm ∘ tI = (σ.symm ∘ (MultiIdx.ofTuple hI).toTuple) ∘ sortPerm hI := by
        conv_lhs => rw [hI_eq]
        rfl
      have hcompJ : σ.symm ∘ tJ = (σ.symm ∘ (MultiIdx.ofTuple hJ).toTuple) ∘ sortPerm hJ := by
        conv_lhs => rw [hJ_eq]
        rfl
      rw [hcompI, hcompJ, FormFiber.tupleCoeff_comp_perm]
    · have hJ' : ¬ Function.Injective (σ.symm ∘ tJ) := fun h => hJ h.of_comp
      simp [FormFiber.tupleCoeff, tupleExt_of_not_injective_right _ _ hJ,
        tupleExt_of_not_injective_right _ _ hJ']
  · have hI' : ¬ Function.Injective (σ.symm ∘ tI) := fun h => hI h.of_comp
    simp [FormFiber.tupleCoeff, tupleExt_of_not_injective_left _ hI,
      tupleExt_of_not_injective_left _ hI']

@[simp] theorem FormFiber.pullbackPerm_one (f : FormFiber n p q) :
    FormFiber.pullbackPerm (1 : Equiv.Perm (Fin n)) f = f := by
  apply FormFiber.ext
  intro I J
  exact FormFiber.tupleCoeff_toTuple f I J

/-- Contravariant functoriality: `τ^* (σ^* f) = (τ * σ)^* f` (matching
`A_σ ∘ A_τ = A_{τ * σ}`, since `(A_σ (A_τ w))_a = w_{τ(σ(a))}`). -/
theorem FormFiber.pullbackPerm_mul (τ σ : Equiv.Perm (Fin n)) (f : FormFiber n p q) :
    FormFiber.pullbackPerm τ (FormFiber.pullbackPerm σ f) =
      FormFiber.pullbackPerm (τ * σ) f := by
  apply FormFiber.ext
  intro I J
  rw [FormFiber.coeff_pullbackPerm, FormFiber.tupleCoeff_pullbackPerm,
    FormFiber.coeff_pullbackPerm]
  have hI : (σ.symm ∘ τ.symm ∘ I.toTuple) = ((τ * σ).symm ∘ I.toTuple) := by
    funext r
    apply (τ * σ).injective
    simp
  have hJ : (σ.symm ∘ τ.symm ∘ J.toTuple) = ((τ * σ).symm ∘ J.toTuple) := by
    funext r
    apply (τ * σ).injective
    simp
  rw [hI, hJ]

@[simp] theorem FormFiber.pullbackPerm_symm_apply (σ : Equiv.Perm (Fin n))
    (f : FormFiber n p q) :
    FormFiber.pullbackPerm σ.symm (FormFiber.pullbackPerm σ f) = f := by
  rw [FormFiber.pullbackPerm_mul]
  have h : σ.symm * σ = 1 := by ext x; simp
  rw [h, FormFiber.pullbackPerm_one]

/-- Euclidean norm invariance `‖σ^* f‖ = ‖f‖`. -/
@[simp] theorem FormFiber.norm_pullbackPerm (σ : Equiv.Perm (Fin n)) (f : FormFiber n p q) :
    ‖FormFiber.pullbackPerm σ f‖ = ‖f‖ := by
  have hsq : ‖FormFiber.pullbackPerm σ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [FormFiber.norm_sq_eq, FormFiber.norm_sq_eq]
    have hterm : ∀ I' J',
        ‖FormFiber.coeff (FormFiber.pullbackPerm σ f) I' J'‖ ^ 2 =
          ‖FormFiber.coeff f ((MultiIdx.permEquiv σ.symm p) I')
            ((MultiIdx.permEquiv σ.symm q) J')‖ ^ 2 := by
      intro I' J'
      have hI : Function.Injective (σ.symm ∘ I'.toTuple) :=
        σ.symm.injective.comp I'.injective_toTuple
      have hJ : Function.Injective (σ.symm ∘ J'.toTuple) :=
        σ.symm.injective.comp J'.injective_toTuple
      simp only [FormFiber.coeff_pullbackPerm, FormFiber.tupleCoeff,
        tupleExt_eq, hI, hJ, ↓reduceDIte, MultiIdx.ofTuple_comp_perm_left,
        norm_mul, norm_tupleSign_of_injective hI, norm_tupleSign_of_injective hJ, one_mul]
      rfl
    simp_rw [hterm]
    rw [Equiv.sum_comp (MultiIdx.permEquiv σ.symm p)
      (fun I => ∑ J', ‖FormFiber.coeff f I ((MultiIdx.permEquiv σ.symm q) J')‖ ^ 2)]
    refine Finset.sum_congr rfl fun I _ => ?_
    exact Equiv.sum_comp (MultiIdx.permEquiv σ.symm q) fun J => ‖FormFiber.coeff f I J‖ ^ 2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pullback `A_σ^* u` of a `(p,q)`-form `u : PQForm n p q` under `A_σ(w)_a = w_{σ(a)}`
(`c87:aux:W8-permute` Step 6). -/
noncomputable def PQForm.pullbackPerm (σ : Equiv.Perm (Fin n)) (u : PQForm n p q) :
    PQForm n p q :=
  fun w => FormFiber.pullbackPerm σ (u (Cn.permCoord σ w))

@[simp] theorem PQForm.pullbackPerm_one (u : PQForm n p q) :
    PQForm.pullbackPerm (1 : Equiv.Perm (Fin n)) u = u := by
  funext w
  simp [PQForm.pullbackPerm]

theorem PQForm.pullbackPerm_mul (τ σ : Equiv.Perm (Fin n)) (u : PQForm n p q) :
    PQForm.pullbackPerm τ (PQForm.pullbackPerm σ u) = PQForm.pullbackPerm (τ * σ) u := by
  funext w
  simp [PQForm.pullbackPerm, FormFiber.pullbackPerm_mul, Cn.permCoord_mul]

@[simp] theorem PQForm.pullbackPerm_symm_apply (σ : Equiv.Perm (Fin n)) (u : PQForm n p q) :
    PQForm.pullbackPerm σ.symm (PQForm.pullbackPerm σ u) = u := by
  rw [PQForm.pullbackPerm_mul]
  have h : σ.symm * σ = 1 := by ext x; simp
  rw [h, PQForm.pullbackPerm_one]

/-- Combinatorial sign commutation identity underlying `∂̄(A_σ^* u) = A_σ^*(∂̄ u)`
(`c87:aux:W8-permute`, Step 7): for `m ∈ L'`, erasing `m` then pulling back by `σ⁻¹` has the
same sign as pulling back `L'` by `σ⁻¹` then erasing `σ⁻¹(m)`. -/
theorem wedgeSign_mul_tupleSign_erase (σ : Equiv.Perm (Fin n)) (L' : MultiIdx n (q + 1))
    {m : Fin n} (hm : m ∈ L'.1) :
    wedgeSign L'.1 m * tupleSign (σ.symm ∘ (MultiIdx.erase L' m hm).toTuple) =
      tupleSign (σ.symm ∘ L'.toTuple) * wedgeSign (MultiIdx.mapPerm σ.symm L').1 (σ.symm m) := by
  let L := MultiIdx.mapPerm σ.symm L'
  have hmL : σ.symm m ∈ L.1 :=
    (MultiIdx.mem_mapPerm σ.symm L' (σ.symm m)).mpr (by simpa using hm)
  let c : MultiIdx n (q + 1) → ℂ := fun M => if M = L then 1 else 0
  let t : Fin (q + 1) → Fin n :=
    σ.symm ∘ Fin.cons (α := fun _ => Fin n) m (MultiIdx.erase L' m hm).toTuple
  -- Way 1: sort `Fin.cons m (L'.erase m).toTuple` into `L'.toTuple` first
  have hnot_m : m ∉ (MultiIdx.erase L' m hm).1 := MultiIdx.notMem_erase L' m hm
  have hcons1 : Function.Injective
      (Fin.cons (α := fun _ => Fin n) m (MultiIdx.erase L' m hm).toTuple) :=
    MultiIdx.injective_cons_toTuple hnot_m
  have hof1 : MultiIdx.ofTuple hcons1 = L' := by
    rw [MultiIdx.ofTuple_cons_toTuple hnot_m, MultiIdx.insert_erase]
  have hway1 : tupleExt1 c t = wedgeSign L'.1 m * tupleSign (σ.symm ∘ L'.toTuple) := by
    have ht_eq : t = (σ.symm ∘ L'.toTuple) ∘ sortPerm hcons1 := by
      funext a
      simp only [t, Function.comp_apply]
      have ha := toTuple_sortPerm_apply hcons1 a
      rw [hof1] at ha
      rw [ha]
    have hs1 : ((Equiv.Perm.sign (sortPerm hcons1) : ℤ) : ℂ) = wedgeSign L'.1 m := by
      rw [← tupleSign_of_injective hcons1, tupleSign_cons]
      simp
    have hL_inj : Function.Injective (σ.symm ∘ L'.toTuple) :=
      σ.symm.injective.comp L'.injective_toTuple
    rw [ht_eq, tupleExt1_comp_perm, hs1, tupleExt1_of_injective c hL_inj,
      MultiIdx.ofTuple_comp_perm_left]
    simp [c, L]
  -- Way 2: rewrite `t = Fin.cons (σ⁻¹ m) (σ⁻¹ ∘ (L'.erase m).toTuple)` and sort the tail
  have hway2 : tupleExt1 c t =
      tupleSign (σ.symm ∘ (MultiIdx.erase L' m hm).toTuple) * wedgeSign L.1 (σ.symm m) := by
    have htail_inj : Function.Injective (σ.symm ∘ (MultiIdx.erase L' m hm).toTuple) :=
      σ.symm.injective.comp (MultiIdx.erase L' m hm).injective_toTuple
    have hof2 : MultiIdx.ofTuple htail_inj = MultiIdx.erase L (σ.symm m) hmL := by
      rw [MultiIdx.ofTuple_comp_perm_left]
      apply MultiIdx.ext
      ext x
      simp only [MultiIdx.mem_mapPerm, MultiIdx.coe_erase, Finset.mem_erase, Equiv.symm_symm, L]
      exact ⟨fun ⟨hne, hx⟩ => ⟨fun h => hne (by rw [h, σ.apply_symm_apply]), hx⟩,
        fun ⟨hne, hx⟩ => ⟨fun h => hne (by rw [← h, σ.symm_apply_apply]), hx⟩⟩
    let ρ := sortPerm htail_inj
    let π : Equiv.Perm (Fin (q + 1)) := Equiv.Perm.decomposeFin.symm (0, ρ)
    have ht_perm : t =
        Fin.cons (α := fun _ => Fin n) (σ.symm m)
          (MultiIdx.erase L (σ.symm m) hmL).toTuple ∘ π := by
      funext a
      refine Fin.cases ?_ (fun r => ?_) a
      · simp [t, π]
      · simp only [t, π, Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
          Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
        have hr := toTuple_sortPerm_apply htail_inj r
        rw [hof2] at hr
        exact hr.symm
    have hπ_sign : ((Equiv.Perm.sign π : ℤ) : ℂ) =
        tupleSign (σ.symm ∘ (MultiIdx.erase L' m hm).toTuple) := by
      rw [tupleSign_of_injective htail_inj]
      simp [π, ρ]
    rw [ht_perm, tupleExt1_comp_perm, hπ_sign, tupleExt1_cons,
      formCoeffExt_of_notMem c (MultiIdx.notMem_erase L (σ.symm m) hmL),
      MultiIdx.insert_erase, MultiIdx.coe_erase, wedgeSign_erase_self]
    simp [c]
  have heq : wedgeSign L'.1 m * tupleSign (σ.symm ∘ L'.toTuple) =
      tupleSign (σ.symm ∘ (MultiIdx.erase L' m hm).toTuple) * wedgeSign L.1 (σ.symm m) :=
    hway1.symm.trans hway2
  calc wedgeSign L'.1 m * tupleSign (σ.symm ∘ (MultiIdx.erase L' m hm).toTuple)
      = wedgeSign L'.1 m *
          (tupleSign (σ.symm ∘ (MultiIdx.erase L' m hm).toTuple) *
            wedgeSign L.1 (σ.symm m)) * wedgeSign L.1 (σ.symm m) := by
          have hw := wedgeSign_mul_self L.1 (σ.symm m)
          linear_combination
            wedgeSign L'.1 m * tupleSign (σ.symm ∘ (MultiIdx.erase L' m hm).toTuple) * hw.symm
    _ = wedgeSign L'.1 m * (wedgeSign L'.1 m * tupleSign (σ.symm ∘ L'.toTuple)) *
          wedgeSign L.1 (σ.symm m) := by rw [← heq]
    _ = tupleSign (σ.symm ∘ L'.toTuple) * wedgeSign L.1 (σ.symm m) := by
          have hw := wedgeSign_mul_self L'.1 m
          linear_combination
            tupleSign (σ.symm ∘ L'.toTuple) * wedgeSign L.1 (σ.symm m) * hw

end Catlin
