import Mathlib
import Catlin.Core.Forms
import Catlin.Core.Wirtinger
import Catlin.Core.VectorField
import Catlin.Standard.Algebra.HermitianExterior
import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.Standard.Holomorphic.ExteriorCalculus

Elementary exterior calculus for `∂̄` on open subsets of `ℂⁿ` (`found:exterior-calculus`):
1. Coordinate `dbarCoord` (`rfl`-equal to `Catlin.C87.dbarCoord`) and `dHolCoord`, scalar forms,
   multi-index singletons, and smoothness/linearity properties.
2. Wedge product on `FormFiber` (`wedgeFiber`, degree-clean `wedgeZeroOne`) and `PQForm`
   (`wedgeForm`), basis contraction compatibility (`createBarCoeff`), and functoriality under
   `exteriorMap` (`exteriorMap_wedgeZeroOne`).
3. **(a)** Frame formula `∂̄ f = ∑_j (L̄_j f) ω̄_j` for any pointwise invertible `(1,0)`-frame `L`
   and dual `(1,0)`-coframe `ω`, and **(b)** Leibniz rule `∂̄(f β) = ∂̄ f ∧ β + f ∂̄ β`.
4. **(c)** Complexified `(p, q)`-decomposition of real-linear alternating `k`-forms
   `Cn n [⋀^Fin k]→L[ℝ] ℂ ≃ ⨁_{p+q=k} FormFiber n p q` (`bidegreeInject`, `bidegreeProj`)
   and identification of `dbarCoord` (and `dHolCoord`) as the `(p, q + 1)`- (and `(p + 1, q)`-)
   component of Mathlib's exterior derivative `extDeriv`.
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Algebra
open scoped ContDiff ComplexConjugate BigOperators

namespace Catlin.Standard.Holomorphic

/-! ## 1. Multi-index singletons, scalar forms, `dbarCoord`, and `dHolCoord` -/

section MultiIdxAndOperators

variable {n p q : ℕ}

/-- Single-element multi-index `{j} : MultiIdx n 1`. -/
def multiIdxSingleton (j : Fin n) : MultiIdx n 1 :=
  ⟨{j}, Finset.card_singleton j⟩

@[simp] theorem coe_multiIdxSingleton (j : Fin n) :
    (multiIdxSingleton j).1 = {j} := rfl

theorem multiIdxSingleton_toTuple (j : Fin n) (a : Fin 1) :
    (multiIdxSingleton j).toTuple a = j := by
  have hm := (multiIdxSingleton j).toTuple_mem a
  simpa using hm

theorem multiIdxSingleton_injective : Function.Injective (multiIdxSingleton (n := n)) := by
  intro j₁ j₂ h
  have h1 : ({j₁} : Finset (Fin n)) = {j₂} := congrArg Subtype.val h
  exact Finset.singleton_injective h1

theorem exists_multiIdxSingleton (J : MultiIdx n 1) : ∃ j : Fin n, J = multiIdxSingleton j := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp J.2
  exact ⟨j, MultiIdx.ext hj⟩

/-- Convert a scalar complex number `c : ℂ` into a `(0,0)`-covector `FormFiber n 0 0`. -/
def scalarFiber (c : ℂ) : FormFiber n 0 0 :=
  FormFiber.ofCoeff fun _ _ => c

/-- Convert a scalar function `f : Cn n → ℂ` into a `(0,0)`-form `PQForm n 0 0`. -/
def scalarForm (f : Cn n → ℂ) : PQForm n 0 0 :=
  PQForm.ofCoeff fun _ _ => f

@[simp] theorem scalarFiber_coeff (c : ℂ) (I J : MultiIdx n 0) :
    FormFiber.coeff (scalarFiber c) I J = c := rfl

@[simp] theorem scalarForm_coeff (f : Cn n → ℂ) (I J : MultiIdx n 0) :
    PQForm.coeff (scalarForm f) I J = f := rfl

@[simp] theorem scalarForm_apply (f : Cn n → ℂ) (z : Cn n) :
    scalarForm f z = scalarFiber (f z) := rfl

/-- Helper: `(J.toTuple ∘ b.succAbove)` equals `(MultiIdx.erase J (J.toTuple b) _).toTuple`. -/
theorem toTuple_comp_succAbove_eq_erase {r : ℕ} (J : MultiIdx n (r + 1)) (b : Fin (r + 1)) :
    J.toTuple ∘ b.succAbove = (MultiIdx.erase J (J.toTuple b) (J.toTuple_mem b)).toTuple := by
  let K := MultiIdx.erase J (J.toTuple b) (J.toTuple_mem b)
  let f : Fin r ↪o Fin n :=
    ⟨⟨J.toTuple ∘ b.succAbove, J.injective_toTuple.comp (Fin.succAbove_right_injective)⟩,
      fun {x y} => by
        simp only [Function.Embedding.coeFn_mk, Function.comp_apply]
        exact J.strictMono_toTuple.le_iff_le.trans (Fin.strictMono_succAbove b).le_iff_le⟩
  have hrange : Set.range f = (K.1 : Set (Fin n)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, K, MultiIdx.coe_erase, Finset.mem_erase,
      f, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨fun heq => Fin.succAbove_ne b a (J.injective_toTuple heq), J.toTuple_mem _⟩
    · rintro ⟨hne, hx⟩
      obtain ⟨c, rfl⟩ := (J.mem_iff_exists_toTuple x).mp hx
      have hcb : c ≠ b := fun h => hne (by subst h; rfl)
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hcb
      exact ⟨a, rfl⟩
  have heq_emb : K.1.orderEmbOfFin K.2 = f :=
    (Finset.orderEmbOfFin_unique' K.2 fun y => by
      have hy : f y ∈ Set.range f := Set.mem_range_self y
      rw [hrange] at hy
      exact hy).symm
  have hfn := congrArg (fun (e : Fin r ↪o Fin n) => (e : Fin r → Fin n)) heq_emb
  exact hfn.symm

/-- Helper: `wedgeSign J.1 (J.toTuple b) = (-1 : ℂ) ^ (b : ℕ)` for `J : MultiIdx n r`. -/
theorem wedgeSign_toTuple {r : ℕ} (J : MultiIdx n r) (b : Fin r) :
    wedgeSign J.1 (J.toTuple b) = (-1 : ℂ) ^ (b : ℕ) := by
  rw [wedgeSign_def]
  congr 1
  have hfilt : J.1.filter (· < J.toTuple b) = (Finset.univ.filter (· < b)).image J.toTuple := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨a, rfl⟩ := (J.mem_iff_exists_toTuple x).mp hx
      exact ⟨a, J.strictMono_toTuple.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨a, hlt, rfl⟩
      exact ⟨J.toTuple_mem a, J.strictMono_toTuple hlt⟩
  rw [hfilt, Finset.card_image_of_injective _ J.injective_toTuple]
  have hcard : (Finset.univ.filter (· < b)).card = (b : ℕ) := by
    have hset : Finset.univ.filter (· < b) = Finset.Iio b := by
      ext a; simp
    rw [hset, Fin.card_Iio]
  rw [hcard]

/-- Reindex a sum over `b : Fin r` into a sum over `k ∈ J.1.attach` along `J.toTuple`. -/
theorem sum_fin_eq_sum_attach {M : Type*} [AddCommMonoid M] {r : ℕ} (J : MultiIdx n r)
    (F : (k : Fin n) → k ∈ J.1 → M) :
    (∑ b : Fin r, F (J.toTuple b) (J.toTuple_mem b)) =
      ∑ k ∈ J.1.attach, F k.1 k.2 := by
  let e : Fin r ≃ {k : Fin n // k ∈ J.1} :=
    { toFun := fun b => ⟨J.toTuple b, J.toTuple_mem b⟩
      invFun := fun k => Classical.choose ((J.mem_iff_exists_toTuple k.1).mp k.2)
      left_inv := fun b =>
        J.injective_toTuple
          (Classical.choose_spec ((J.mem_iff_exists_toTuple (J.toTuple b)).mp (J.toTuple_mem b)))
      right_inv := fun k =>
        Subtype.ext (Classical.choose_spec ((J.mem_iff_exists_toTuple k.1).mp k.2)) }
  rw [← Finset.univ_eq_attach]
  exact Fintype.sum_equiv e _ (fun k => F k.1 k.2) (fun _ => rfl)

/-- Coordinate `∂̄` operator on `(p,q)`-forms (definitionally equal to `Catlin.C87.dbarCoord`). -/
noncomputable def dbarCoord (u : PQForm n p q) : PQForm n p (q + 1) :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z

/-- Coordinate `∂` operator on `(p,q)`-forms. -/
noncomputable def dHolCoord (u : PQForm n p q) : PQForm n (p + 1) q :=
  PQForm.ofCoeff fun I J z =>
    ∑ k ∈ I.1.attach,
      wedgeSign I.1 k.1 * dz k.1 (PQForm.coeff u (MultiIdx.erase I k.1 k.2) J) z

@[simp] theorem dbarCoord_coeff (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n (q + 1))
    (z : Cn n) :
    PQForm.coeff (dbarCoord u) I J z =
      koszulSign p *
        ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z := rfl

@[simp] theorem dHolCoord_coeff (u : PQForm n p q) (I : MultiIdx n (p + 1)) (J : MultiIdx n q)
    (z : Cn n) :
    PQForm.coeff (dHolCoord u) I J z =
      ∑ k ∈ I.1.attach,
        wedgeSign I.1 k.1 * dz k.1 (PQForm.coeff u (MultiIdx.erase I k.1 k.2) J) z := rfl

@[simp] theorem dbarCoord_scalarForm_coeff (f : Cn n → ℂ) (k : Fin n) (z : Cn n) :
    FormFiber.coeff (dbarCoord (scalarForm f) z) default (multiIdxSingleton k) = dzbar k f z := by
  change PQForm.coeff (dbarCoord (scalarForm f)) default (multiIdxSingleton k) z = dzbar k f z
  rw [dbarCoord_coeff]
  have h1 : (∑ m ∈ (multiIdxSingleton k).1.attach,
      wedgeSign (multiIdxSingleton k).1 m.1 *
        dzbar m.1 (PQForm.coeff (scalarForm f) default (MultiIdx.erase (multiIdxSingleton k) m.1 m.2)) z) =
      ∑ m ∈ (multiIdxSingleton k).1, wedgeSign (multiIdxSingleton k).1 m * dzbar m f z := by
    change (∑ m ∈ (multiIdxSingleton k).1.attach,
        wedgeSign (multiIdxSingleton k).1 m.1 * dzbar m.1 f z) = _
    exact Finset.sum_attach (multiIdxSingleton k).1 fun m => wedgeSign (multiIdxSingleton k).1 m * dzbar m f z
  have hws : wedgeSign ({k} : Finset (Fin n)) k = 1 := by
    rw [wedgeSign_def]
    have hf : ({k} : Finset (Fin n)).filter (· < k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx => not_lt_of_ge (Finset.mem_singleton.mp hx ▸ le_rfl)
    simp [hf]
  rw [h1]
  simp [koszulSign, coe_multiIdxSingleton, hws]

@[simp] theorem dHolCoord_scalarForm_coeff (f : Cn n → ℂ) (k : Fin n) (z : Cn n) :
    FormFiber.coeff (dHolCoord (scalarForm f) z) (multiIdxSingleton k) default = dz k f z := by
  change PQForm.coeff (dHolCoord (scalarForm f)) (multiIdxSingleton k) default z = dz k f z
  rw [dHolCoord_coeff]
  have h1 : (∑ m ∈ (multiIdxSingleton k).1.attach,
      wedgeSign (multiIdxSingleton k).1 m.1 *
        dz m.1 (PQForm.coeff (scalarForm f) (MultiIdx.erase (multiIdxSingleton k) m.1 m.2) default) z) =
      ∑ m ∈ (multiIdxSingleton k).1, wedgeSign (multiIdxSingleton k).1 m * dz m f z := by
    change (∑ m ∈ (multiIdxSingleton k).1.attach,
        wedgeSign (multiIdxSingleton k).1 m.1 * dz m.1 f z) = _
    exact Finset.sum_attach (multiIdxSingleton k).1 fun m => wedgeSign (multiIdxSingleton k).1 m * dz m f z
  have hws : wedgeSign ({k} : Finset (Fin n)) k = 1 := by
    rw [wedgeSign_def]
    have hf : ({k} : Finset (Fin n)).filter (· < k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx => not_lt_of_ge (Finset.mem_singleton.mp hx ▸ le_rfl)
    simp [hf]
  rw [h1]
  simp [coe_multiIdxSingleton, hws]

@[simp] theorem dbarCoord_zero : dbarCoord (0 : PQForm n p q) = 0 := by
  apply PQForm.ext
  intro I J
  funext z
  have h0 : ∀ K : MultiIdx n q, PQForm.coeff (0 : PQForm n p q) I K = 0 := fun _ => rfl
  rw [dbarCoord_coeff]
  simp [h0, dzbar, dzbarDir]

theorem dbarCoord_add {u₁ u₂ : PQForm n p q} {z : Cn n}
    (h₁ : DifferentiableAt ℝ u₁ z) (h₂ : DifferentiableAt ℝ u₂ z) :
    dbarCoord (u₁ + u₂) z = dbarCoord u₁ z + dbarCoord u₂ z := by
  apply FormFiber.ext
  intro I J
  have hc₁ : ∀ K : MultiIdx n q, DifferentiableAt ℝ (PQForm.coeff u₁ I K) z := fun K =>
    ((EuclideanSpace.proj (I, K) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp
      z h₁
  have hc₂ : ∀ K : MultiIdx n q, DifferentiableAt ℝ (PQForm.coeff u₂ I K) z := fun K =>
    ((EuclideanSpace.proj (I, K) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp
      z h₂
  change PQForm.coeff (dbarCoord (u₁ + u₂)) I J z =
    PQForm.coeff (dbarCoord u₁) I J z + PQForm.coeff (dbarCoord u₂) I J z
  simp only [dbarCoord_coeff]
  have hsum_add : ∀ K : MultiIdx n q,
      PQForm.coeff (u₁ + u₂) I K = PQForm.coeff u₁ I K + PQForm.coeff u₂ I K := fun _ => rfl
  simp_rw [hsum_add]
  have hdz : ∀ k ∈ J.1.attach,
      dzbar k.1 (PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) +
        PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2)) z =
      dzbar k.1 (PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2)) z +
        dzbar k.1 (PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2)) z := fun k _ =>
    dzbar_add k.1 (hc₁ _) (hc₂ _)
  have hsum_congr : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) +
          PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2)) z) =
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2)) z) +
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2)) z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hdz k hk, mul_add]
  rw [hsum_congr]
  ring

theorem dbarCoord_const_smul (c : ℂ) (u : PQForm n p q) (z : Cn n) :
    dbarCoord (c • u) z = c • dbarCoord u z := by
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dbarCoord (c • u)) I J z = c * PQForm.coeff (dbarCoord u) I J z
  simp only [dbarCoord_coeff]
  have hc : ∀ K : MultiIdx n q,
      PQForm.coeff (c • u) I K = c • PQForm.coeff u I K := fun _ => rfl
  simp_rw [hc, dzbar_smul, mul_left_comm, ← Finset.mul_sum]
  ring

theorem dbarCoord_sum {ι : Type*} (s : Finset ι) {F : ι → PQForm n p q} {z : Cn n}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    dbarCoord (∑ i ∈ s, F i) z = ∑ i ∈ s, dbarCoord (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_diff : DifferentiableAt ℝ (F a) z := hF a (Finset.mem_insert_self a s)
    have hs_eq : (∑ i ∈ s, F i) = fun y => ∑ i ∈ s, F i y := by
      funext y; simp
    have hs_diff : DifferentiableAt ℝ (∑ i ∈ s, F i) z :=
      hs_eq ▸ DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [dbarCoord_add ha_diff hs_diff, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem dbarCoord_congr_of_eventuallyEq {u v : PQForm n p q} {z : Cn n}
    (h : u =ᶠ[nhds z] v) : dbarCoord u z = dbarCoord v z := by
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dbarCoord u) I J z = PQForm.coeff (dbarCoord v) I J z
  simp only [dbarCoord_coeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact dzbar_congr_of_eventuallyEq
    (h.mono fun w hw => congrArg (fun f : FormFiber n p q => f (I, _)) hw) k.1

theorem contDiffOn_dbarCoord_top {U : Set (Cn n)} (hU : IsOpen U) {g : PQForm n p q}
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (dbarCoord g) U := by
  rw [PQForm.contDiffOn_iff_coeff] at hg ⊢
  intro I J
  have hc : PQForm.coeff (dbarCoord g) I J =
      fun z => koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff g I (MultiIdx.erase J k.1 k.2)) z := rfl
  rw [hc]
  exact contDiffOn_const.mul
    (ContDiffOn.sum fun k _ => contDiffOn_const.mul ((hg I _).dzbar hU k.1))

theorem contDiffOn_dbarCoord_of_add {U : Set (Cn n)} (hU : IsOpen U) {k : ℕ∞ω}
    {g : PQForm n p q} (hg : ContDiffOn ℝ (k + 1) g U) : ContDiffOn ℝ k (dbarCoord g) U := by
  rw [show ContDiffOn ℝ k (dbarCoord g) U ↔
      ∀ IJ : FormIdx n p (q + 1), ContDiffOn ℝ k (PQForm.coeff (dbarCoord g) IJ.1 IJ.2) U from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, J⟩
  have hgIJ : ∀ K : MultiIdx n q, ContDiffOn ℝ (k + 1) (PQForm.coeff g I K) U := fun K =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hg (I, K)
  have hc : PQForm.coeff (dbarCoord g) I J =
      fun z => koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff g I (MultiIdx.erase J k.1 k.2)) z := rfl
  rw [hc]
  exact contDiffOn_const.mul
    (ContDiffOn.sum fun m _ => contDiffOn_const.mul ((hgIJ _).dzbarDir_of_add hU (Cn.e m.1)))

end MultiIdxAndOperators

/-! ## 2. Exterior wedge product on `FormFiber` and `PQForm` -/

section WedgeProduct

variable {n : ℕ}

/-- Shuffle sign `(-1)^{#{(a, b) ∈ A × B : b < a}}` for merging sorted index sets `A, B`. -/
noncomputable def shuffleSign (A B : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ ((A ×ˢ B).filter fun ab => ab.2 < ab.1).card

@[simp] theorem shuffleSign_empty_left (B : Finset (Fin n)) :
    shuffleSign ∅ B = 1 := by
  simp [shuffleSign]

@[simp] theorem shuffleSign_empty_right (A : Finset (Fin n)) :
    shuffleSign A ∅ = 1 := by
  simp [shuffleSign]

@[simp] theorem shuffleSign_singleton_left (a : Fin n) (B : Finset (Fin n)) :
    shuffleSign {a} B = wedgeSign B a := by
  rw [shuffleSign, wedgeSign_def]
  congr 1
  have hcard : (({a} ×ˢ B).filter fun ab => ab.2 < ab.1) =
      (B.filter (· < a)).map ⟨fun b => (a, b), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_map,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨rfl, hy⟩, hlt⟩
      exact ⟨y, ⟨hy, hlt⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨hb, hlt⟩, rfl, rfl⟩
      exact ⟨⟨rfl, hb⟩, hlt⟩
  rw [hcard, Finset.card_map]

theorem shuffleSign_mul_self (A B : Finset (Fin n)) (hdisj : Disjoint A B) :
    shuffleSign A B * shuffleSign B A = (-1 : ℂ) ^ (A.card * B.card) := by
  rw [shuffleSign, shuffleSign, ← pow_add]
  have hdisj_f : Disjoint ((A ×ˢ B).filter fun ab => ab.2 < ab.1)
      ((A ×ˢ B).filter fun ab => ab.1 < ab.2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hunion : ((A ×ˢ B).filter fun ab => ab.2 < ab.1) ∪
      ((A ×ˢ B).filter fun ab => ab.1 < ab.2) = A ×ˢ B := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨ha, hb⟩
      have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inl ⟨⟨ha, hb⟩, hgt⟩
  have hswap : ((B ×ˢ A).filter fun ba => ba.2 < ba.1).card =
      ((A ×ˢ B).filter fun ab => ab.1 < ab.2).card := by
    have hmap : ((B ×ˢ A).filter fun ba => ba.2 < ba.1) =
        ((A ×ˢ B).filter fun ab => ab.1 < ab.2).map
          ⟨Prod.swap, Prod.swap_injective⟩ := by
      ext ⟨b, a⟩
      simp [and_comm]
    rw [hmap, Finset.card_map]
  rw [hswap, ← Finset.card_union_of_disjoint hdisj_f, hunion, Finset.card_product]

/-- General wedge product on `FormFiber`: `Λ^{p₁, q₁} → Λ^{p₂, q₂} → Λ^{p₁+p₂, q₁+q₂}`. -/
noncomputable def wedgeFiber {p₁ q₁ p₂ q₂ : ℕ}
    (f : FormFiber n p₁ q₁) (g : FormFiber n p₂ q₂) :
    FormFiber n (p₁ + p₂) (q₁ + q₂) :=
  FormFiber.ofCoeff fun I J =>
    (-1 : ℂ) ^ (q₁ * p₂) *
      ∑ I₁ : MultiIdx n p₁, ∑ I₂ : MultiIdx n p₂,
        if Disjoint I₁.1 I₂.1 ∧ I₁.1 ∪ I₂.1 = I.1 then
          ∑ J₁ : MultiIdx n q₁, ∑ J₂ : MultiIdx n q₂,
            if Disjoint J₁.1 J₂.1 ∧ J₁.1 ∪ J₂.1 = J.1 then
              shuffleSign I₁.1 I₂.1 * shuffleSign J₁.1 J₂.1 *
                FormFiber.coeff f I₁ J₁ * FormFiber.coeff g I₂ J₂
            else 0
        else 0

/-- Form-level wedge product `u ∧ v` on `ℂⁿ`. -/
noncomputable def wedgeForm {p₁ q₁ p₂ q₂ : ℕ}
    (u : PQForm n p₁ q₁) (v : PQForm n p₂ q₂) :
    PQForm n (p₁ + p₂) (q₁ + q₂) :=
  fun z => wedgeFiber (u z) (v z)

/-- Degree-clean left wedge product by a `(0,1)`-covector: `Λ^{0,1}_z → Λ^{p,q}_z → Λ^{p,q+1}_z`. -/
noncomputable def wedgeZeroOne {p q : ℕ}
    (α : FormFiber n 0 1) (β : FormFiber n p q) : FormFiber n p (q + 1) :=
  FormFiber.ofCoeff fun I J =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * FormFiber.coeff α default (multiIdxSingleton k.1) *
          FormFiber.coeff β I (MultiIdx.erase J k.1 k.2)

/-- Degree-clean left wedge product by a `(1,0)`-covector: `Λ^{1,0}_z → Λ^{p,q}_z → Λ^{p+1,q}_z`. -/
noncomputable def wedgeOneZero {p q : ℕ}
    (α : FormFiber n 1 0) (β : FormFiber n p q) : FormFiber n (p + 1) q :=
  FormFiber.ofCoeff fun I J =>
    ∑ k ∈ I.1.attach,
      wedgeSign I.1 k.1 * FormFiber.coeff α (multiIdxSingleton k.1) default *
        FormFiber.coeff β (MultiIdx.erase I k.1 k.2) J

/-- Degree-clean form-level wedge product `(0,1) ∧ (p,q) → (p, q + 1)`. -/
noncomputable def wedgeFormZeroOne {p q : ℕ}
    (α : PQForm n 0 1) (β : PQForm n p q) : PQForm n p (q + 1) :=
  fun z => wedgeZeroOne (α z) (β z)

@[simp] theorem wedgeZeroOne_zero_left {p q : ℕ} (β : FormFiber n p q) :
    wedgeZeroOne (0 : FormFiber n 0 1) β = 0 := by
  apply FormFiber.ext
  intro I J
  simp [wedgeZeroOne]

@[simp] theorem wedgeZeroOne_zero_right {p q : ℕ} (α : FormFiber n 0 1) :
    wedgeZeroOne α (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [wedgeZeroOne]

theorem wedgeZeroOne_add_left {p q : ℕ} (α₁ α₂ : FormFiber n 0 1) (β : FormFiber n p q) :
    wedgeZeroOne (α₁ + α₂) β = wedgeZeroOne α₁ β + wedgeZeroOne α₂ β := by
  apply FormFiber.ext
  intro I J
  simp only [wedgeZeroOne, FormFiber.coeff_ofCoeff, FormFiber.coeff_add,
    add_mul, mul_add, Finset.sum_add_distrib]

theorem wedgeZeroOne_add_right {p q : ℕ} (α : FormFiber n 0 1) (β₁ β₂ : FormFiber n p q) :
    wedgeZeroOne α (β₁ + β₂) = wedgeZeroOne α β₁ + wedgeZeroOne α β₂ := by
  apply FormFiber.ext
  intro I J
  simp only [wedgeZeroOne, FormFiber.coeff_ofCoeff, FormFiber.coeff_add,
    mul_add, Finset.sum_add_distrib]

theorem wedgeZeroOne_smul_left {p q : ℕ} (c : ℂ) (α : FormFiber n 0 1) (β : FormFiber n p q) :
    wedgeZeroOne (c • α) β = c • wedgeZeroOne α β := by
  apply FormFiber.ext
  intro I J
  simp only [wedgeZeroOne, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul]
  have h : ∀ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * (c * FormFiber.coeff α default (multiIdxSingleton k.1)) *
        FormFiber.coeff β I (MultiIdx.erase J k.1 k.2) =
      c * (wedgeSign J.1 k.1 * FormFiber.coeff α default (multiIdxSingleton k.1) *
        FormFiber.coeff β I (MultiIdx.erase J k.1 k.2)) := fun k _ => by ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  ring

theorem wedgeZeroOne_smul_right {p q : ℕ} (c : ℂ) (α : FormFiber n 0 1) (β : FormFiber n p q) :
    wedgeZeroOne α (c • β) = c • wedgeZeroOne α β := by
  apply FormFiber.ext
  intro I J
  simp only [wedgeZeroOne, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul]
  have h : ∀ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * FormFiber.coeff α default (multiIdxSingleton k.1) *
        (c * FormFiber.coeff β I (MultiIdx.erase J k.1 k.2)) =
      c * (wedgeSign J.1 k.1 * FormFiber.coeff α default (multiIdxSingleton k.1) *
        FormFiber.coeff β I (MultiIdx.erase J k.1 k.2)) := fun k _ => by ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  ring

theorem wedgeZeroOne_sum_left {ι : Type*} (s : Finset ι) (f : ι → FormFiber n 0 1)
    {p q : ℕ} (β : FormFiber n p q) :
    wedgeZeroOne (∑ i ∈ s, f i) β = ∑ i ∈ s, wedgeZeroOne (f i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, wedgeZeroOne_add_left, ih]

theorem wedgeZeroOne_sum_right {ι : Type*} {p q : ℕ} (α : FormFiber n 0 1) (s : Finset ι)
    (g : ι → FormFiber n p q) :
    wedgeZeroOne α (∑ i ∈ s, g i) = ∑ i ∈ s, wedgeZeroOne α (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, wedgeZeroOne_add_right, ih]

/-- `wedgeZeroOne` coincides with `wedgeFiber` up to `0 + p = p` and `1 + q = q + 1`. -/
theorem wedgeZeroOne_eq_recast_wedgeFiber {p q : ℕ} (α : FormFiber n 0 1) (β : FormFiber n p q)
    (I : MultiIdx n p) (J : MultiIdx n (q + 1)) :
    FormFiber.coeff (wedgeZeroOne α β) I J =
      FormFiber.coeff (wedgeFiber α β)
        ⟨I.1, by rw [I.2, Nat.zero_add]⟩
        ⟨J.1, by rw [J.2, Nat.add_comm]⟩ := by
  simp only [wedgeZeroOne, wedgeFiber, FormFiber.coeff_ofCoeff]
  have hIsum : (∑ I₁ : MultiIdx n 0, ∑ I₂ : MultiIdx n p,
      if Disjoint I₁.1 I₂.1 ∧ I₁.1 ∪ I₂.1 = I.1 then
        ∑ J₁ : MultiIdx n 1, ∑ J₂ : MultiIdx n q,
          if Disjoint J₁.1 J₂.1 ∧ J₁.1 ∪ J₂.1 = J.1 then
            shuffleSign I₁.1 I₂.1 * shuffleSign J₁.1 J₂.1 *
              FormFiber.coeff α I₁ J₁ * FormFiber.coeff β I₂ J₂
          else 0
      else 0) =
      ∑ J₁ : MultiIdx n 1, ∑ J₂ : MultiIdx n q,
        if Disjoint J₁.1 J₂.1 ∧ J₁.1 ∪ J₂.1 = J.1 then
          shuffleSign J₁.1 J₂.1 *
            FormFiber.coeff α default J₁ * FormFiber.coeff β I J₂
        else 0 := by
    rw [Fintype.sum_unique]
    rw [Fintype.sum_eq_single I]
    · simp [MultiIdx.coe_default]
    · intro I₂ hI₂
      simp [MultiIdx.coe_default]
      intro hEq
      exact False.elim (hI₂ (MultiIdx.ext hEq))
  rw [hIsum]
  have h1p : (-1 : ℂ) ^ (1 * p) = koszulSign p := by simp [koszulSign]
  rw [h1p]
  congr 1
  have hJsum : (∑ J₁ : MultiIdx n 1, ∑ J₂ : MultiIdx n q,
      if Disjoint J₁.1 J₂.1 ∧ J₁.1 ∪ J₂.1 = J.1 then
        shuffleSign J₁.1 J₂.1 * FormFiber.coeff α default J₁ * FormFiber.coeff β I J₂
      else 0) =
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * FormFiber.coeff α default (multiIdxSingleton k.1) *
          FormFiber.coeff β I (MultiIdx.erase J k.1 k.2) := by
    have heq1 : (∑ J₁ : MultiIdx n 1, ∑ J₂ : MultiIdx n q,
        if Disjoint J₁.1 J₂.1 ∧ J₁.1 ∪ J₂.1 = J.1 then
          shuffleSign J₁.1 J₂.1 * FormFiber.coeff α default J₁ * FormFiber.coeff β I J₂
        else 0) =
        ∑ k : Fin n,
          if hk : k ∈ J.1 then
            wedgeSign J.1 k * FormFiber.coeff α default (multiIdxSingleton k) *
              FormFiber.coeff β I (MultiIdx.erase J k hk)
          else 0 := by
      let e : Fin n ≃ MultiIdx n 1 :=
        Equiv.ofBijective multiIdxSingleton
          ⟨multiIdxSingleton_injective, fun J => (exists_multiIdxSingleton J).imp fun _ h => h.symm⟩
      rw [← Fintype.sum_equiv e (fun k => ∑ J₂ : MultiIdx n q,
        if Disjoint (multiIdxSingleton k).1 J₂.1 ∧ (multiIdxSingleton k).1 ∪ J₂.1 = J.1 then
          shuffleSign (multiIdxSingleton k).1 J₂.1 *
            FormFiber.coeff α default (multiIdxSingleton k) * FormFiber.coeff β I J₂
        else 0) (fun J₁ => ∑ J₂ : MultiIdx n q,
        if Disjoint J₁.1 J₂.1 ∧ J₁.1 ∪ J₂.1 = J.1 then
          shuffleSign J₁.1 J₂.1 * FormFiber.coeff α default J₁ * FormFiber.coeff β I J₂
        else 0) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ J.1
      · simp only [hk, ↓reduceDIte]
        rw [Fintype.sum_eq_single (MultiIdx.erase J k hk)]
        · have hdisj' : Disjoint ({k} : Finset (Fin n)) (J.1.erase k) := by
            simp [Finset.disjoint_singleton_left]
          have hunion' : ({k} : Finset (Fin n)) ∪ J.1.erase k = J.1 := by
            simp [Finset.insert_erase hk]
          simp only [coe_multiIdxSingleton, MultiIdx.coe_erase, hdisj', hunion', and_self,
            ↓reduceIte, shuffleSign_singleton_left, wedgeSign_erase_self]
        · intro J₂ hJ₂
          split_ifs with h
          · exfalso
            apply hJ₂
            apply MultiIdx.ext
            have hdisj : k ∉ J₂.1 := by
              simpa [Finset.disjoint_singleton_left] using h.1
            have hun : insert k J₂.1 = J.1 := by
              simpa [Finset.singleton_union] using h.2
            rw [MultiIdx.coe_erase, ← hun, Finset.erase_insert hdisj]
          · rfl
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun J₂ _ => ?_
        split_ifs with h
        · exfalso
          apply hk
          rw [← h.2]
          simp
        · rfl
    rw [heq1]
    have h1 : (∑ k : Fin n,
        if hk : k ∈ J.1 then
          wedgeSign J.1 k * FormFiber.coeff α default (multiIdxSingleton k) *
            FormFiber.coeff β I (MultiIdx.erase J k hk)
        else 0) =
        ∑ k : {k : Fin n // k ∈ J.1},
          wedgeSign J.1 k.1 * FormFiber.coeff α default (multiIdxSingleton k.1) *
            FormFiber.coeff β I (MultiIdx.erase J k.1 k.2) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ J.1)
        (fun k => if hk : k ∈ J.1 then
          wedgeSign J.1 k * FormFiber.coeff α default (multiIdxSingleton k) *
            FormFiber.coeff β I (MultiIdx.erase J k hk)
        else 0)]
      have h0 : (∑ k : {k : Fin n // k ∉ J.1},
          if hk : k.1 ∈ J.1 then
            wedgeSign J.1 k.1 * FormFiber.coeff α default (multiIdxSingleton k.1) *
              FormFiber.coeff β I (MultiIdx.erase J k.1 hk)
          else 0) = 0 := Finset.sum_eq_zero fun k _ => by simp [k.2]
      rw [h0, add_zero]
      refine Finset.sum_congr (by ext x; simp) fun (k : {k : Fin n // k ∈ J.1}) _ => by simp [k.2]
    exact h1
  exact hJsum.symm

/-- Wedging on the left by `dz̄_j = single (default, {j}) 1` reproduces `createBarCoeff j`. -/
theorem wedgeZeroOne_basis_eq {p q : ℕ} (j : Fin n) (c : FormFiber n p q) :
    wedgeZeroOne (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ)) c =
      FormFiber.ofCoeff fun I J =>
        if hj : j ∈ J.1 then
          koszulSign p * wedgeSign J.1 j * FormFiber.coeff c I (MultiIdx.erase J j hj)
        else 0 := by
  apply FormFiber.ext
  intro I J
  simp only [wedgeZeroOne, FormFiber.coeff_ofCoeff]
  have hsingle : ∀ k : Fin n,
      FormFiber.coeff (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
        default (multiIdxSingleton k) = if k = j then 1 else 0 := by
    intro k
    rw [coeff_single_formIdx]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [show multiIdxSingleton k ≠ multiIdxSingleton j from
        fun h => hkj (multiIdxSingleton_injective h), hkj]
  by_cases hj : j ∈ J.1
  · simp only [hj, ↓reduceDIte]
    have hsum : (∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 *
          FormFiber.coeff (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
            default (multiIdxSingleton k.1) *
          FormFiber.coeff c I (MultiIdx.erase J k.1 k.2)) =
        wedgeSign J.1 j * FormFiber.coeff c I (MultiIdx.erase J j hj) := by
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · rw [hsingle j]; simp
      · rintro ⟨k, hk⟩ _ hne
        have hkj : k ≠ j := fun h => hne (Subtype.ext h)
        rw [hsingle k]; simp [hkj]
      · intro hnot
        exact False.elim (hnot (Finset.mem_attach J.1 ⟨j, hj⟩))
    rw [hsum]
    ring
  · simp only [hj, ↓reduceDIte]
    have hsum : (∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 *
          FormFiber.coeff (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
            default (multiIdxSingleton k.1) *
          FormFiber.coeff c I (MultiIdx.erase J k.1 k.2)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hkj : k.1 ≠ j := fun h => hj (h ▸ k.2)
      rw [hsingle k.1]; simp [hkj]
    rw [hsum, mul_zero]

/-- Explicit expansion of `f : FormFiber n p q` in the standard basis `single (I, J) 1`. -/
theorem eq_sum_single_formFiber {p q : ℕ} (f : FormFiber n p q) :
    f = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      FormFiber.coeff f I J • (EuclideanSpace.single (I, J) (1 : ℂ) : FormFiber n p q) := by
  apply FormFiber.ext
  intro I₀ J₀
  simp only [coeff_sum_finset, FormFiber.coeff_smul, coeff_single_formIdx]
  rw [Finset.sum_eq_single I₀]
  · rw [Finset.sum_eq_single J₀]
    · simp
    · intro J _ hJ
      simp [hJ.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ J₀))
  · intro I _ hI
    refine Finset.sum_eq_zero fun J _ => ?_
    simp [hI.symm]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ I₀))

/-- Functoriality of `wedgeZeroOne` under `exteriorMap A B`:
`exteriorMap A B (α ∧ β) = exteriorMap A B α ∧ exteriorMap A B β`. -/
theorem exteriorMap_wedgeZeroOne {p q : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (α : FormFiber n 0 1) (β : FormFiber n p q) :
    exteriorMap A B (wedgeZeroOne α β) =
      wedgeZeroOne (exteriorMap A B α) (exteriorMap A B β) := by
  have hbasis : ∀ (j₀ : Fin n) (I₀ : MultiIdx n p) (J₀ : MultiIdx n q),
      exteriorMap A B (wedgeZeroOne
        (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j₀) (1 : ℂ))
        (EuclideanSpace.single (I₀, J₀) (1 : ℂ))) =
      wedgeZeroOne
        (exteriorMap A B (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j₀) (1 : ℂ)))
        (exteriorMap A B (EuclideanSpace.single (I₀, J₀) (1 : ℂ))) := by
    intro j₀ I₀ J₀
    apply FormFiber.ext
    intro I' J'
    have hα : ∀ k : Fin n,
        FormFiber.coeff
          (exteriorMap A B (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j₀) (1 : ℂ)))
          (default : MultiIdx n 0) (multiIdxSingleton k) = B j₀ k := by
      intro k
      simp only [exteriorMap, FormFiber.coeff_ofCoeff]
      rw [Fintype.sum_unique]
      rw [Fintype.sum_eq_single (multiIdxSingleton j₀)]
      · have hA0 : (A.submatrix (default : MultiIdx n 0).toTuple
            (default : MultiIdx n 0).toTuple).det = 1 := by simp [Matrix.det_isEmpty]
        have hB1 : (B.submatrix (multiIdxSingleton j₀).toTuple
            (multiIdxSingleton k).toTuple).det = B j₀ k := by
          rw [Matrix.det_unique, Matrix.submatrix_apply, multiIdxSingleton_toTuple,
            multiIdxSingleton_toTuple]
        simp only [coeff_single_formIdx]
        rw [hA0, hB1]
        simp
      · intro J₁ hJ₁
        simp [hJ₁.symm]
    have hβ : ∀ K : MultiIdx n q,
        FormFiber.coeff (exteriorMap A B (EuclideanSpace.single (I₀, J₀) (1 : ℂ))) I' K =
          (A.submatrix I₀.toTuple I'.toTuple).det * (B.submatrix J₀.toTuple K.toTuple).det := by
      intro K
      simp only [exteriorMap, FormFiber.coeff_ofCoeff]
      rw [Fintype.sum_eq_single I₀]
      · rw [Fintype.sum_eq_single J₀]
        · simp
        · intro J₁ hJ₁
          simp [hJ₁.symm]
      · intro I₁ hI₁
        refine Finset.sum_eq_zero fun J₁ _ => ?_
        simp [hI₁.symm]
    have hrhs : FormFiber.coeff
        (wedgeZeroOne
          (exteriorMap A B (EuclideanSpace.single (default, multiIdxSingleton j₀) (1 : ℂ)))
          (exteriorMap A B (EuclideanSpace.single (I₀, J₀) (1 : ℂ)))) I' J' =
        koszulSign p * (A.submatrix I₀.toTuple I'.toTuple).det *
          (B.submatrix (Fin.cons j₀ J₀.toTuple) J'.toTuple).det := by
      simp only [wedgeZeroOne, FormFiber.coeff_ofCoeff, hα, hβ]
      have hdet_row := Matrix.det_succ_row_zero (B.submatrix (Fin.cons j₀ J₀.toTuple) J'.toTuple)
      have hrow_eq : (B.submatrix (Fin.cons j₀ J₀.toTuple) J'.toTuple).det =
          ∑ b : Fin (q + 1), (-1 : ℂ) ^ (b : ℕ) * B j₀ (J'.toTuple b) *
            (B.submatrix J₀.toTuple (J'.toTuple ∘ b.succAbove)).det := by
        rw [hdet_row]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hsub : (B.submatrix (Fin.cons j₀ J₀.toTuple) J'.toTuple).submatrix Fin.succ b.succAbove =
            B.submatrix J₀.toTuple (J'.toTuple ∘ b.succAbove) := by
          ext r s; rfl
        simp only [Matrix.submatrix_apply, Fin.cons_zero, hsub]
      have hsum_b : (∑ k ∈ J'.1.attach,
          wedgeSign J'.1 k.1 * B j₀ k.1 *
            ((A.submatrix I₀.toTuple I'.toTuple).det *
              (B.submatrix J₀.toTuple (MultiIdx.erase J' k.1 k.2).toTuple).det)) =
          (A.submatrix I₀.toTuple I'.toTuple).det *
            (B.submatrix (Fin.cons j₀ J₀.toTuple) J'.toTuple).det := by
        rw [hrow_eq, Finset.mul_sum]
        rw [← sum_fin_eq_sum_attach J' (fun k hk =>
          wedgeSign J'.1 k * B j₀ k *
            ((A.submatrix I₀.toTuple I'.toTuple).det *
              (B.submatrix J₀.toTuple (MultiIdx.erase J' k hk).toTuple).det))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [wedgeSign_toTuple J' b, ← toTuple_comp_succAbove_eq_erase J' b]
        ring
      rw [hsum_b]
      ring
    rw [hrhs, wedgeZeroOne_basis_eq]
    by_cases hj₀ : j₀ ∈ J₀.1
    · have hlhs : FormFiber.coeff
          (exteriorMap A B (FormFiber.ofCoeff fun I J =>
            if hj : j₀ ∈ J.1 then
              koszulSign p * wedgeSign J.1 j₀ *
                FormFiber.coeff (EuclideanSpace.single (I₀, J₀) (1 : ℂ)) I (MultiIdx.erase J j₀ hj)
            else 0)) I' J' = 0 := by
        simp only [exteriorMap, FormFiber.coeff_ofCoeff]
        refine Finset.sum_eq_zero fun I₁ _ => Finset.sum_eq_zero fun J₁ _ => ?_
        by_cases hj₁ : j₀ ∈ J₁.1
        · simp only [hj₁, ↓reduceDIte, coeff_single_formIdx]
          by_cases hI : I₁ = I₀ ∧ MultiIdx.erase J₁ j₀ hj₁ = J₀
          · exfalso
            have := hI.2 ▸ MultiIdx.notMem_erase J₁ j₀ hj₁
            exact this hj₀
          · simp [hI]
        · simp [hj₁]
      rw [hlhs]
      obtain ⟨r, hr⟩ := (J₀.mem_iff_exists_toTuple j₀).mp hj₀
      have hdet0 : (B.submatrix (Fin.cons j₀ J₀.toTuple) J'.toTuple).det = 0 := by
        apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm
        funext c
        simp [Matrix.submatrix_apply, hr]
      rw [hdet0, mul_zero]
    · let Jins := MultiIdx.insert j₀ J₀ hj₀
      have hlhs : FormFiber.coeff
          (exteriorMap A B (FormFiber.ofCoeff fun I J =>
            if hj : j₀ ∈ J.1 then
              koszulSign p * wedgeSign J.1 j₀ *
                FormFiber.coeff (EuclideanSpace.single (I₀, J₀) (1 : ℂ)) I (MultiIdx.erase J j₀ hj)
            else 0)) I' J' =
          koszulSign p * wedgeSign J₀.1 j₀ *
            (A.submatrix I₀.toTuple I'.toTuple).det * (B.submatrix Jins.toTuple J'.toTuple).det := by
        simp only [exteriorMap, FormFiber.coeff_ofCoeff]
        rw [Fintype.sum_eq_single I₀]
        · rw [Fintype.sum_eq_single Jins]
          · have hmem : j₀ ∈ Jins.1 := MultiIdx.mem_insert_self j₀ J₀ hj₀
            have her : MultiIdx.erase Jins j₀ hmem = J₀ :=
              MultiIdx.ext (by simp [Jins])
            simp only [hmem, ↓reduceDIte]
            rw [her, coeff_single_formIdx]
            simp only [and_self, ↓reduceIte, mul_one, Jins, MultiIdx.coe_insert,
              wedgeSign_insert_self]
          · intro J₁ hJ₁
            by_cases hj₁ : j₀ ∈ J₁.1
            · simp only [hj₁, ↓reduceDIte, coeff_single_formIdx]
              split_ifs with h
              · exfalso
                apply hJ₁
                apply MultiIdx.ext
                simp only [Jins, MultiIdx.coe_insert, ← h.2, MultiIdx.coe_erase,
                  Finset.insert_erase hj₁]
              · simp
            · simp [hj₁]
        · intro I₁ hI₁
          refine Finset.sum_eq_zero fun J₁ _ => ?_
          by_cases hj₁ : j₀ ∈ J₁.1
          · simp [hj₁, hI₁]
          · simp [hj₁]
      rw [hlhs]
      have hinj : Function.Injective (Fin.cons j₀ J₀.toTuple) :=
        MultiIdx.injective_cons_toTuple hj₀
      have hperm_row : B.submatrix (Fin.cons j₀ J₀.toTuple) J'.toTuple =
          (B.submatrix Jins.toTuple J'.toTuple).submatrix (sortPerm hinj) id := by
        ext r s
        have htr := toTuple_sortPerm_apply hinj r
        rw [MultiIdx.ofTuple_cons_toTuple hj₀] at htr
        simp only [Matrix.submatrix_apply, id_eq]
        exact congrArg (fun x => B x (J'.toTuple s)) htr.symm
      have hdet_row : (B.submatrix (Fin.cons j₀ J₀.toTuple) J'.toTuple).det =
          wedgeSign J₀.1 j₀ * (B.submatrix Jins.toTuple J'.toTuple).det := by
        rw [hperm_row]
        have htr : ((B.submatrix Jins.toTuple J'.toTuple).submatrix (sortPerm hinj) id) =
            ((B.submatrix Jins.toTuple J'.toTuple).transpose.submatrix id (id ∘ sortPerm hinj)).transpose := by
          ext r s; rfl
        rw [htr, Matrix.det_transpose, det_submatrix_comp_perm, Matrix.submatrix_id_id,
          Matrix.det_transpose]
        have hs : ((Equiv.Perm.sign (sortPerm hinj) : ℤ) : ℂ) = wedgeSign J₀.1 j₀ := by
          rw [← tupleSign_of_injective hinj, tupleSign_cons]
          simp [hj₀]
        rw [hs]
      rw [hdet_row]
      ring
  have hα_exp : α = ∑ j₀ : Fin n, FormFiber.coeff α (default : MultiIdx n 0) (multiIdxSingleton j₀) •
      (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j₀) (1 : ℂ) : FormFiber n 0 1) := by
    apply FormFiber.ext
    intro I₀ J₀
    have hI0 : I₀ = (default : MultiIdx n 0) := Subsingleton.elim _ _
    subst hI0
    obtain ⟨j₁, rfl⟩ := exists_multiIdxSingleton J₀
    simp only [coeff_sum_finset, FormFiber.coeff_smul, coeff_single_formIdx]
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro j₀ _ hj₀
      simp [show multiIdxSingleton j₁ ≠ multiIdxSingleton j₀ from
        fun h => hj₀ (multiIdxSingleton_injective h).symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j₁))
  conv_lhs => rw [hα_exp, eq_sum_single_formFiber β]
  conv_rhs => rw [hα_exp, eq_sum_single_formFiber β]
  simp only [wedgeZeroOne_sum_left, wedgeZeroOne_sum_right, wedgeZeroOne_smul_left,
    wedgeZeroOne_smul_right, exteriorMap_sum, exteriorMap_smul]
  simp_rw [hbasis]

/-- `wedgeZeroOne` in the dual coframe `ω_1, …, ω_n` of an invertible frame `L` equals
`ofFrameCoeff L` of `createBarCoeff` in frame coefficients. -/
theorem wedgeZeroOne_dualCoframe_ofFrameCoeff {p q : ℕ} {L : Fin n → Cn n}
    (hdet : (frameMatrix L).det ≠ 0) (j : Fin n) (c : FormFiber n p q) :
    wedgeZeroOne (wedgeBasisElem (dualCoframeAt L) (default : MultiIdx n 0) (multiIdxSingleton j))
        (ofFrameCoeff L c) =
      ofFrameCoeff L
        (wedgeZeroOne (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ)) c) := by
  have hω : wedgeBasisElem (dualCoframeAt L) (default : MultiIdx n 0) (multiIdxSingleton j) =
      ofFrameCoeff L (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ)) := by
    simp [wedgeBasisElem, ofFrameCoeff, coframeMatrix_dualCoframeAt,
      map_conj_nonsing_inv hdet.isUnit]
  rw [hω]
  exact (exteriorMap_wedgeZeroOne (frameMatrix L)⁻¹ ((frameMatrix L)⁻¹.map conj)
    (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ)) c).symm

end WedgeProduct

/-! ## 3. Frame formula `(a)` and Leibniz rule `(b)` -/

section FrameAndLeibniz

variable {n p q : ℕ}

/-- Smoothness of `dualCoframeAt` on any open set `U` where `L` is `C^∞` and `(frameMatrix L).det ≠ 0`. -/
theorem contDiffOn_dualCoframeAt {U : Set (Cn n)} {L : Fin n → VField n}
    (hL : ∀ a : Fin n, ContDiffOn ℝ ∞ (L a) U)
    (hdet : ∀ z ∈ U, (frameMatrix fun a => L a z).det ≠ 0)
    (a i : Fin n) :
    ContDiffOn ℝ ∞ (fun z => dualCoframeAt (fun b => L b z) a i) U := by
  have hM : ∀ r c : Fin n, ContDiffOn ℝ ∞ (fun z => frameMatrix (fun j => L j z) r c) U :=
    fun r c => (contDiffOn_piLp (𝕜 := ℝ) 2).mp (hL c) r
  have hdetC : ContDiffOn ℝ ∞ (fun z => (frameMatrix fun j => L j z).det) U := by
    have heq : (fun z => (frameMatrix fun j => L j z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ c : Fin n, frameMatrix (fun j => L j z) (σ c) c := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => hM (σ c) c)
  have hadj : ContDiffOn ℝ ∞ (fun z => (frameMatrix fun j => L j z).adjugate a i) U := by
    have heq : (fun z => (frameMatrix fun j => L j z).adjugate a i) =
        fun z => (Matrix.updateRow (frameMatrix fun j => L j z) i (Pi.single a 1)).det := by
      funext z
      rw [Matrix.adjugate_apply]
    rw [heq]
    have hdet' : (fun z => (Matrix.updateRow (frameMatrix fun j => L j z) i (Pi.single a 1)).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ c : Fin n,
              Matrix.updateRow (frameMatrix fun j => L j z) i (Pi.single a 1) (σ c) c := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet']
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => ?_)
    by_cases hσ : σ c = i
    · simp [hσ, Matrix.updateRow_self, contDiffOn_const]
    · simp [Matrix.updateRow_ne hσ, hM (σ c) c]
  have hinv : (fun z => dualCoframeAt (fun b => L b z) a i) =
      fun z => ((frameMatrix fun j => L j z).det)⁻¹ *
        (frameMatrix fun j => L j z).adjugate a i := by
    funext z
    change (frameMatrix fun j => L j z)⁻¹ a i = _
    simp [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv]
  exact (hdetC.inv hdet).mul hadj

/-- Smoothness of the wedge basis forms `z ↦ wedgeBasisElem (dualCoframeAt (L · z)) I J` on `U`. -/
theorem contDiffOn_wedgeBasisElem_dualCoframe {U : Set (Cn n)} {L : Fin n → VField n}
    (hL : ∀ a : Fin n, ContDiffOn ℝ ∞ (L a) U)
    (hdet : ∀ z ∈ U, (frameMatrix fun a => L a z).det ≠ 0)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    ContDiffOn ℝ ∞ (fun z => wedgeBasisElem (dualCoframeAt fun a => L a z) I J) U := by
  rw [show ContDiffOn ℝ ∞ (fun z => wedgeBasisElem (dualCoframeAt fun a => L a z) I J) U ↔
      ∀ IJ₀ : FormIdx n p q,
        ContDiffOn ℝ ∞ (fun z => FormFiber.coeff (wedgeBasisElem (dualCoframeAt fun a => L a z) I J) IJ₀.1 IJ₀.2) U from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I₀, J₀⟩
  have hco : ∀ a i : Fin n,
      ContDiffOn ℝ ∞ (fun z => coframeMatrix (dualCoframeAt fun b => L b z) a i) U :=
    contDiffOn_dualCoframeAt hL hdet
  have hc : (fun z => FormFiber.coeff (wedgeBasisElem (dualCoframeAt fun a => L a z) I J) I₀ J₀) =
      fun z => ((coframeMatrix (dualCoframeAt fun a => L a z)).submatrix I.toTuple I₀.toTuple).det *
        (((coframeMatrix (dualCoframeAt fun a => L a z)).map conj).submatrix J.toTuple J₀.toTuple).det := by
    funext z
    exact coeff_wedgeBasisElem (dualCoframeAt fun a => L a z) I I₀ J J₀
  rw [hc]
  have hd1 : ContDiffOn ℝ ∞
      (fun z => ((coframeMatrix (dualCoframeAt fun a => L a z)).submatrix I.toTuple I₀.toTuple).det) U := by
    have heq : (fun z => ((coframeMatrix (dualCoframeAt fun a => L a z)).submatrix I.toTuple I₀.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, coframeMatrix (dualCoframeAt fun a => L a z) (I.toTuple (σ r)) (I₀.toTuple r) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hco _ _)
  have hd2 : ContDiffOn ℝ ∞
      (fun z => (((coframeMatrix (dualCoframeAt fun a => L a z)).map conj).submatrix J.toTuple J₀.toTuple).det) U := by
    have heq : (fun z => (((coframeMatrix (dualCoframeAt fun a => L a z)).map conj).submatrix J.toTuple J₀.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, conj (coframeMatrix (dualCoframeAt fun a => L a z) (J.toTuple (σ r)) (J₀.toTuple r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hco _ _))
  exact hd1.mul hd2

/-- Algebraic frame expansion of a `(0,1)`-covector given arbitrary coefficients `c_k` and dual
`(L, ω)` at a point: `∑_k c_k dz̄_k = ∑_j (∑_k conj(L j k) c_k) ω̄_j`. -/
theorem oneForm_eq_sum_dualCoframe {L om : Fin n → Cn n}
    (hdual : IsDualCoframeAt L om) (c : Fin n → ℂ) :
    FormFiber.ofCoeff (fun _ J => ∑ k : Fin n, if J = multiIdxSingleton k then c k else 0) =
      ∑ j : Fin n, (∑ k : Fin n, conj (L j k) * c k) •
        wedgeBasisElem om (default : MultiIdx n 0) (multiIdxSingleton j) := by
  apply FormFiber.ext
  intro I J
  have hI : I = default := Subsingleton.elim I default
  subst hI
  obtain ⟨m, rfl⟩ := exists_multiIdxSingleton J
  have hdual_mul : frameMatrix L * coframeMatrix om = 1 := by
    have hdet : IsUnit (coframeMatrix om).det := hdual.det_coframeMatrix_ne_zero.isUnit
    rw [hdual.frameMatrix_eq_inv, Matrix.nonsing_inv_mul _ hdet]
  have hcoeff : ∀ j : Fin n,
      FormFiber.coeff (wedgeBasisElem om (default : MultiIdx n 0) (multiIdxSingleton j))
        (default : MultiIdx n 0) (multiIdxSingleton m) = conj (om j m) := by
    intro j
    rw [coeff_wedgeBasisElem]
    have h0 : ((coframeMatrix om).submatrix (default : MultiIdx n 0).toTuple
        (default : MultiIdx n 0).toTuple).det = 1 := by simp [Matrix.det_isEmpty]
    have h1 : (((coframeMatrix om).map conj).submatrix (multiIdxSingleton j).toTuple
        (multiIdxSingleton m).toTuple).det = conj (om j m) := by
      rw [Matrix.det_unique]
      simp [multiIdxSingleton_toTuple, coframeMatrix]
    rw [h0, h1, one_mul]
  rw [FormFiber.coeff_ofCoeff, coeff_sum_finset]
  have hlhs : (∑ k : Fin n, if multiIdxSingleton m = multiIdxSingleton k then c k else 0) = c m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      simp [show multiIdxSingleton m ≠ multiIdxSingleton k from
        fun h => hk (multiIdxSingleton_injective h).symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ m))
  rw [hlhs]
  simp only [FormFiber.coeff_smul, hcoeff]
  calc c m = ∑ k : Fin n, conj (if k = m then (1 : ℂ) else 0) * c k := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hk; simp [hk]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ m))
    _ = ∑ k : Fin n, conj (∑ j : Fin n, L j k * om j m) * c k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hkm := congrFun (congrFun hdual_mul k) m
        simp only [Matrix.mul_apply, frameMatrix, coframeMatrix, Matrix.one_apply] at hkm
        rw [hkm]
    _ = ∑ k : Fin n, ∑ j : Fin n, (conj (L j k) * c k) * conj (om j m) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_sum, map_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin n, (∑ k : Fin n, conj (L j k) * c k) * conj (om j m) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]

/-- **`found:exterior-calculus` (a):** On any open set `U ⊆ ℂⁿ`, for `f : Cn n → ℂ` and any
`(1,0)`-frame `L : Fin n → VField n` with dual `(1,0)`-coframe `ω` at `z`,
`dbarCoord (scalarForm f) z = ∑ j : Fin n, ((L j).applyBar f z) • wedgeBasisElem (fun a => ω a z) default (multiIdxSingleton j)`. -/
theorem dbarCoord_scalarForm_eq_frame {L : Fin n → VField n} {om : Fin n → Cn n → Cn n}
    (f : Cn n → ℂ) {z : Cn n} (hdual : IsDualCoframeAt (fun a => L a z) (fun a => om a z)) :
    dbarCoord (scalarForm f) z =
      ∑ j : Fin n, ((L j).applyBar f z) •
        wedgeBasisElem (fun a => om a z) (default : MultiIdx n 0) (multiIdxSingleton j) := by
  have heq : dbarCoord (scalarForm f) z =
      FormFiber.ofCoeff (fun _ J => ∑ k : Fin n, if J = multiIdxSingleton k then dzbar k f z else 0) := by
    apply FormFiber.ext
    intro I J
    have hI : I = default := Subsingleton.elim I default
    subst hI
    obtain ⟨m, rfl⟩ := exists_multiIdxSingleton J
    rw [dbarCoord_scalarForm_coeff, FormFiber.coeff_ofCoeff, Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      simp [show multiIdxSingleton m ≠ multiIdxSingleton k from
        fun h => hk (multiIdxSingleton_injective h).symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ m))
  rw [heq, oneForm_eq_sum_dualCoframe hdual (fun k => dzbar k f z)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [VField.applyBar_def]

/-- **`found:exterior-calculus` (b) (Leibniz rule):** for `f : Cn n → ℂ` differentiable at `z` and
`β : PQForm n p q` differentiable at `z`,
`dbarCoord (fun w => f w • β w) z = wedgeZeroOne (dbarCoord (scalarForm f) z) (β z) + f z • dbarCoord β z`. -/
theorem dbarCoord_smul_form {f : Cn n → ℂ} {β : PQForm n p q} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hβ : DifferentiableAt ℝ β z) :
    dbarCoord (fun w => f w • β w) z =
      wedgeZeroOne (dbarCoord (scalarForm f) z) (β z) + f z • dbarCoord β z := by
  apply FormFiber.ext
  intro I J
  have hβ_coeff : ∀ K : MultiIdx n q, DifferentiableAt ℝ (PQForm.coeff β I K) z := fun K =>
    ((EuclideanSpace.proj (I, K) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp
      z hβ
  change PQForm.coeff (dbarCoord (fun w => f w • β w)) I J z =
    FormFiber.coeff (wedgeZeroOne (dbarCoord (scalarForm f) z) (β z)) I J +
      f z * PQForm.coeff (dbarCoord β) I J z
  rw [dbarCoord_coeff, wedgeZeroOne, FormFiber.coeff_ofCoeff, dbarCoord_coeff]
  have hprod : ∀ k : {x : Fin n // x ∈ J.1},
      dzbar k.1 (PQForm.coeff (fun w => f w • β w) I (MultiIdx.erase J k.1 k.2)) z =
        dzbar k.1 f z * FormFiber.coeff (β z) I (MultiIdx.erase J k.1 k.2) +
          f z * dzbar k.1 (PQForm.coeff β I (MultiIdx.erase J k.1 k.2)) z := by
    intro k
    have hc : PQForm.coeff (fun w => f w • β w) I (MultiIdx.erase J k.1 k.2) =
        fun w => f w * PQForm.coeff β I (MultiIdx.erase J k.1 k.2) w := rfl
    rw [hc]
    exact dzbar_mul hf (hβ_coeff _) k.1
  have hsc : ∀ k : {x : Fin n // x ∈ J.1},
      FormFiber.coeff (dbarCoord (scalarForm f) z) default (multiIdxSingleton k.1) =
        dzbar k.1 f z := fun k => dbarCoord_scalarForm_coeff f k.1 z
  have hsum_eq : (∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff (fun w => f w • β w) I (MultiIdx.erase J k.1 k.2)) z) =
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 *
          (FormFiber.coeff (dbarCoord (scalarForm f) z) default (multiIdxSingleton k.1) *
              FormFiber.coeff (β z) I (MultiIdx.erase J k.1 k.2) +
            f z * dzbar k.1 (PQForm.coeff β I (MultiIdx.erase J k.1 k.2)) z) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hprod k, hsc k]
  rw [hsum_eq]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- Open-set version of `(b)` under `ContDiffOn ℝ 1 f U` and `ContDiffOn ℝ 1 β U`. -/
theorem dbarCoord_smul_form_on {U : Set (Cn n)} (hU : IsOpen U) {f : Cn n → ℂ}
    (hf : ContDiffOn ℝ 1 f U) {β : PQForm n p q} (hβ : ContDiffOn ℝ 1 β U)
    {z : Cn n} (hz : z ∈ U) :
    dbarCoord (fun w => f w • β w) z =
      wedgeZeroOne (dbarCoord (scalarForm f) z) (β z) + f z • dbarCoord β z :=
  dbarCoord_smul_form
    ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz))
    ((hβ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz))

/-- General frame-coefficient decomposition of `dbarCoord g` on an open set `U` for any smooth
invertible frame `L` on `U` and `g ∈ C¹(U, Λ^{p,q})` (`pde:lem:dbar-frame` core). -/
theorem dbarCoord_frame_decomp {U : Set (Cn n)} (hU : IsOpen U) {L : Fin n → VField n}
    (hL : ∀ a : Fin n, ContDiffOn ℝ ∞ (L a) U)
    (hdet : ∀ z ∈ U, (frameMatrix fun a => L a z).det ≠ 0)
    {g : PQForm n p q} (hg : ContDiffOn ℝ 1 g U) {z : Cn n} (hz : z ∈ U) :
    let β : MultiIdx n p → MultiIdx n q → PQForm n p q :=
      fun I J w => wedgeBasisElem (dualCoframeAt fun a => L a w) I J
    let gCoeff : MultiIdx n p → MultiIdx n q → Cn n → ℂ :=
      fun I J w => FormFiber.coeff (frameCoeff (fun a => L a w) (g w)) I J
    dbarCoord g z =
      ofFrameCoeff (fun a => L a z)
        (∑ j : Fin n,
          wedgeZeroOne (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
            (FormFiber.ofCoeff fun I J => (L j).applyBar (gCoeff I J) z)) +
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, gCoeff I J z • dbarCoord (β I J) z := by
  intro β gCoeff
  have hβ_smooth : ∀ I J, ContDiffOn ℝ ∞ (β I J) U :=
    contDiffOn_wedgeBasisElem_dualCoframe hL hdet
  have hframe_smooth : ContDiffOn ℝ 1 (fun w => frameCoeff (fun a => L a w) (g w)) U := by
    rw [show ContDiffOn ℝ 1 (fun w => frameCoeff (fun a => L a w) (g w)) U ↔
        ∀ IJ : FormIdx n p q, ContDiffOn ℝ 1 (fun w => gCoeff IJ.1 IJ.2 w) U from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    rintro ⟨I, J⟩
    have hLa : ∀ a i : Fin n, ContDiffOn ℝ 1 (fun w => L a w i) U := fun a i =>
      ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (hL a) i).of_le (by simp)
    have hgIJ : ∀ I' J', ContDiffOn ℝ 1 (PQForm.coeff g I' J') U := fun I' J' =>
      (contDiffOn_piLp (𝕜 := ℝ) 2).mp hg (I', J')
    have hd1 : ∀ I' : MultiIdx n p, ContDiffOn ℝ 1
        (fun w => ((frameMatrix fun a => L a w).submatrix I'.toTuple I.toTuple).det) U := by
      intro I'
      have heq : (fun w => ((frameMatrix fun a => L a w).submatrix I'.toTuple I.toTuple).det) =
          fun w => ∑ σ : Equiv.Perm (Fin p),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ r : Fin p, L (I.toTuple r) w (I'.toTuple (σ r)) := by
        funext w
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [frameMatrix, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hLa _ _)
    have hd2 : ∀ J' : MultiIdx n q, ContDiffOn ℝ 1
        (fun w => (((frameMatrix fun a => L a w).map conj).submatrix J'.toTuple J.toTuple).det) U := by
      intro J'
      have heq : (fun w => (((frameMatrix fun a => L a w).map conj).submatrix J'.toTuple J.toTuple).det) =
          fun w => ∑ σ : Equiv.Perm (Fin q),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ r : Fin q, conj (L (J.toTuple r) w (J'.toTuple (σ r))) := by
        funext w
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [frameMatrix, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
        (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hLa _ _))
    have hc : (fun w => gCoeff I J w) =
        fun w => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          PQForm.coeff g I' J' w *
            ((frameMatrix fun a => L a w).submatrix I'.toTuple I.toTuple).det *
            (((frameMatrix fun a => L a w).map conj).submatrix J'.toTuple J.toTuple).det := rfl
    rw [hc]
    exact ContDiffOn.sum fun (I' : MultiIdx n p) _ => ContDiffOn.sum fun (J' : MultiIdx n q) _ =>
      ((hgIJ I' J').mul (hd1 I')).mul (hd2 J')
  have hgCoeff_diff : ∀ I J, DifferentiableAt ℝ (gCoeff I J) z := fun I J =>
    (((contDiffOn_piLp (𝕜 := ℝ) 2).mp hframe_smooth (I, J)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz)
  have hβ_diff : ∀ I J, DifferentiableAt ℝ (β I J) z := fun I J =>
    ((hβ_smooth I J).of_le (by simp) |>.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hterm_diff : ∀ I J, DifferentiableAt ℝ (fun w => gCoeff I J w • β I J w) z := fun I J =>
    (hgCoeff_diff I J).smul (hβ_diff I J)
  have heq_sum : g =ᶠ[nhds z] fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      gCoeff I J w • β I J w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hrec : ofFrameCoeff (fun a => L a w) (frameCoeff (fun a => L a w) (g w)) = g w :=
      ofFrameCoeff_frameCoeff (hdet w hw) (g w)
    calc g w
        = ofFrameCoeff (fun a => L a w) (frameCoeff (fun a => L a w) (g w)) := hrec.symm
      _ = ofFrameCoeff (fun a => L a w)
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              gCoeff I J w • (EuclideanSpace.single (I, J) (1 : ℂ) : FormFiber n p q)) := by
            rw [← eq_sum_single_formFiber]
      _ = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, gCoeff I J w • β I J w := by
            simp only [ofFrameCoeff, exteriorMap_sum, exteriorMap_smul]
            refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
            have hrec2 : exteriorMap (frameMatrix fun a => L a w)⁻¹
                ((frameMatrix fun a => L a w)⁻¹.map conj)
                (EuclideanSpace.single (I, J) (1 : ℂ)) = β I J w := by
              change ofFrameCoeff (fun a => L a w) (EuclideanSpace.single (I, J) (1 : ℂ)) = β I J w
              apply FormFiber.ext
              intro I' J'
              simp [β, wedgeBasisElem, ofFrameCoeff, coframeMatrix_dualCoframeAt,
                map_conj_nonsing_inv (hdet w hw).isUnit]
            rw [hrec2]
  rw [dbarCoord_congr_of_eventuallyEq heq_sum]
  have hfun1 : (fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, gCoeff I J w • β I J w) =
      ∑ I : MultiIdx n p, fun w => ∑ J : MultiIdx n q, gCoeff I J w • β I J w := by
    funext w; simp
  rw [hfun1, dbarCoord_sum Finset.univ (fun I _ => DifferentiableAt.fun_sum fun J _ => hterm_diff I J)]
  have hinner : (∑ I : MultiIdx n p, dbarCoord (fun w => ∑ J : MultiIdx n q, gCoeff I J w • β I J w) z) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (wedgeZeroOne (dbarCoord (scalarForm (gCoeff I J)) z) (β I J z) +
          gCoeff I J z • dbarCoord (β I J) z) := by
    refine Finset.sum_congr rfl fun I _ => ?_
    have hfun2 : (fun w => ∑ J : MultiIdx n q, gCoeff I J w • β I J w) =
        ∑ J : MultiIdx n q, fun w => gCoeff I J w • β I J w := by
      funext w; simp
    rw [hfun2, dbarCoord_sum Finset.univ (fun J _ => hterm_diff I J)]
    refine Finset.sum_congr rfl fun J _ => ?_
    exact dbarCoord_smul_form (hgCoeff_diff I J) (hβ_diff I J)
  rw [hinner]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  have hframe_eq : ∀ I J,
      wedgeZeroOne (dbarCoord (scalarForm (gCoeff I J)) z) (β I J z) =
        ∑ j : Fin n, ((L j).applyBar (gCoeff I J) z) •
          ofFrameCoeff (fun a => L a z)
            (wedgeZeroOne
              (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
              (EuclideanSpace.single (I, J) (1 : ℂ))) := by
    intro I J
    have hdual : IsDualCoframeAt (fun a => L a z) (dualCoframeAt fun a => L a z) :=
      isDualCoframeAt_dualCoframeAt (hdet z hz)
    rw [dbarCoord_scalarForm_eq_frame (om := fun a _ => dualCoframeAt (fun b => L b z) a)
      (gCoeff I J) hdual, wedgeZeroOne_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wedgeZeroOne_smul_left]
    congr 1
    have hβ_of : β I J z = ofFrameCoeff (fun a => L a z) (EuclideanSpace.single (I, J) (1 : ℂ)) := by
      apply FormFiber.ext
      intro I' J'
      simp [β, wedgeBasisElem, ofFrameCoeff, coframeMatrix_dualCoframeAt,
        map_conj_nonsing_inv (hdet z hz).isUnit]
    rw [hβ_of]
    exact wedgeZeroOne_dualCoframe_ofFrameCoeff (hdet z hz) j _
  simp_rw [hframe_eq]
  have hswap0 : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
      ((L j).applyBar (gCoeff I J) z) •
        ofFrameCoeff (fun a => L a z)
          (wedgeZeroOne
            (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
            (EuclideanSpace.single (I, J) (1 : ℂ)))) =
      ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ((L j).applyBar (gCoeff I J) z) •
          ofFrameCoeff (fun a => L a z)
            (wedgeZeroOne
              (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
              (EuclideanSpace.single (I, J) (1 : ℂ))) := by
    rw [show (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
        ((L j).applyBar (gCoeff I J) z) •
          ofFrameCoeff (fun a => L a z)
            (wedgeZeroOne
              (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
              (EuclideanSpace.single (I, J) (1 : ℂ)))) =
        ∑ I : MultiIdx n p, ∑ j : Fin n, ∑ J : MultiIdx n q,
          ((L j).applyBar (gCoeff I J) z) •
            ofFrameCoeff (fun a => L a z)
              (wedgeZeroOne
                (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
                (EuclideanSpace.single (I, J) (1 : ℂ))) from
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    exact Finset.sum_comm
  rw [hswap0]
  have hswap2 : (∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      ((L j).applyBar (gCoeff I J) z) •
        ofFrameCoeff (fun a => L a z)
          (wedgeZeroOne
            (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
            (EuclideanSpace.single (I, J) (1 : ℂ)))) =
      ∑ j : Fin n,
        ofFrameCoeff (fun a => L a z)
          (wedgeZeroOne
            (EuclideanSpace.single ((default : MultiIdx n 0), multiIdxSingleton j) (1 : ℂ))
            (FormFiber.ofCoeff fun I J => (L j).applyBar (gCoeff I J) z)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ofFrameCoeff]
    simp_rw [← exteriorMap_smul, ← exteriorMap_sum]
    congr 1
    simp_rw [← wedgeZeroOne_smul_right, ← wedgeZeroOne_sum_right]
    congr 1
    apply FormFiber.ext
    intro I₀ J₀
    simp only [coeff_sum_finset, FormFiber.coeff_smul, coeff_single_formIdx, FormFiber.coeff_ofCoeff]
    rw [Finset.sum_eq_single I₀]
    · rw [Finset.sum_eq_single J₀]
      · simp
      · intro J _ hJ; simp [hJ.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ J₀))
    · intro I _ hI
      refine Finset.sum_eq_zero fun J _ => ?_
      simp [hI.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ I₀))
  rw [hswap2]
  simp [ofFrameCoeff, exteriorMap_sum]

end FrameAndLeibniz

/-! ## 4. Alternating differential forms, `(p, q)`-decomposition, and `extDeriv` -/

section AlternatingFormsAndExtDeriv

variable {n : ℕ}

/-- Coordinate `(1,0)` 1-form `dz_j : Cn n →L[ℝ] ℂ`, `v ↦ v j`. -/
noncomputable def dzAltForm (j : Fin n) : Cn n →L[ℝ] ℂ :=
  ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)).restrictScalars ℝ

/-- Coordinate `(0,1)` 1-form `dz̄_j : Cn n →L[ℝ] ℂ`, `v ↦ conj (v j)`. -/
noncomputable def dzbarAltForm (j : Fin n) : Cn n →L[ℝ] ℂ :=
  { toFun := fun v => conj (v j)
    map_add' := fun u v => by simp
    map_smul' := fun r v => by simp [Complex.real_smul]
    cont := Complex.continuous_conj.comp (dzAltForm j).continuous }

@[simp] theorem dzAltForm_apply (j : Fin n) (v : Cn n) :
    dzAltForm j v = v j := rfl

@[simp] theorem dzbarAltForm_apply (j : Fin n) (v : Cn n) :
    dzbarAltForm j v = conj (v j) := rfl

private theorem wedge1Forms_det_update_add {n r : ℕ} (α : Fin r → (Cn n →L[ℝ] ℂ))
    (v : Fin r → Cn n) (j : Fin r) (x y : Cn n) :
    (Matrix.of fun a b => α a (Function.update v j (x + y) b)).det =
      (Matrix.of fun a b => α a (Function.update v j x b)).det +
        (Matrix.of fun a b => α a (Function.update v j y b)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, Matrix.det_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, ← mul_add]
  congr 1
  have hmul_j : ∀ (w : Cn n), (∏ i : Fin r, α (σ i) (Function.update v j w i)) =
      α (σ j) w * ∏ i ∈ Finset.univ.erase j, α (σ i) (v i) := by
    intro w
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hmul_j (x + y), hmul_j x, hmul_j y, map_add, add_mul]

private theorem wedge1Forms_det_update_smul {n r : ℕ} (α : Fin r → (Cn n →L[ℝ] ℂ))
    (v : Fin r → Cn n) (j : Fin r) (c : ℝ) (x : Cn n) :
    (Matrix.of fun a b => α a (Function.update v j (c • x) b)).det =
      c • (Matrix.of fun a b => α a (Function.update v j x b)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hprod : (∏ i : Fin r, α (σ i) (Function.update v j (c • x) i)) =
      (c : ℂ) * ∏ i : Fin r, α (σ i) (Function.update v j x i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, map_smul, Complex.real_smul]
    have hrest : (∏ i ∈ Finset.univ.erase j, α (σ i) (Function.update v j (c • x) i)) =
        ∏ i ∈ Finset.univ.erase j, α (σ i) (Function.update v j x i) :=
      Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest, mul_assoc]
  rw [hprod]
  ring

/-- Exterior wedge of `r` real-linear 1-forms `α : Fin r → (Cn n →L[ℝ] ℂ)` as a continuous
alternating `r`-form via `det(α_a(v_b))`. -/
noncomputable def wedge1Forms {r : ℕ} (α : Fin r → (Cn n →L[ℝ] ℂ)) :
    Cn n [⋀^Fin r]→L[ℝ] ℂ :=
  let M : AlternatingMap ℝ (Cn n) ℂ (Fin r) :=
    { toFun := fun v => (Matrix.of fun a b => α a (v b)).det
      map_update_add' := fun v j x y => by
        convert wedge1Forms_det_update_add α v j x y
      map_update_smul' := fun v j c x => by
        convert wedge1Forms_det_update_smul α v j c x
      map_eq_zero_of_eq' := fun v i j hv hij =>
        Matrix.det_zero_of_column_eq hij fun a => by simp [hv] }
  AlternatingMap.mkContinuous M ((r.factorial : ℝ) * ∏ a : Fin r, ‖α a‖) fun v => by
    change ‖(Matrix.of fun a b => α a (v b)).det‖ ≤ _
    rw [Matrix.det_apply]
    simp only [Matrix.of_apply]
    calc ‖∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ a : Fin r, α (σ a) (v a)‖
        ≤ ∑ σ : Equiv.Perm (Fin r), ‖Equiv.Perm.sign σ • ∏ a : Fin r, α (σ a) (v a)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin r), (∏ a : Fin r, ‖α a‖) * (∏ b : Fin r, ‖v b‖) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : ‖Equiv.Perm.sign σ • ∏ a : Fin r, α (σ a) (v a)‖ =
              ∏ a : Fin r, ‖α (σ a) (v a)‖ := by
            rw [Units.smul_def, zsmul_eq_mul, norm_mul]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
              simp [h, norm_prod]
          rw [hsign]
          have hle_prod : ∀ s : Finset (Fin r),
              (∏ a ∈ s, ‖α (σ a) (v a)‖) ≤ ∏ a ∈ s, ‖α (σ a)‖ * ‖v a‖ := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul ((α (σ a)).le_opNorm (v a)) ih
                (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          calc ∏ a : Fin r, ‖α (σ a) (v a)‖
              ≤ ∏ a : Fin r, ‖α (σ a)‖ * ‖v a‖ := hle_prod Finset.univ
            _ = (∏ a : Fin r, ‖α (σ a)‖) * ∏ a : Fin r, ‖v a‖ := Finset.prod_mul_distrib
            _ = (∏ a : Fin r, ‖α a‖) * ∏ b : Fin r, ‖v b‖ := by
                congr 1
                exact Fintype.prod_equiv σ (fun a => ‖α (σ a)‖) (fun a => ‖α a‖) (fun _ => rfl)
      _ = (r.factorial : ℝ) * (∏ a : Fin r, ‖α a‖) * ∏ b : Fin r, ‖v b‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            mul_assoc]

@[simp] theorem wedge1Forms_apply {r : ℕ} (α : Fin r → (Cn n →L[ℝ] ℂ)) (v : Fin r → Cn n) :
    wedge1Forms α v = (Matrix.of fun a b => α a (v b)).det := rfl

/-- Coordinate basis `(p,q)`-form `dz_I ∧ dz̄_J` as a continuous alternating `(p + q)`-form. -/
noncomputable def dzDzbarAlt {p q : ℕ} (I : MultiIdx n p) (J : MultiIdx n q) :
    Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ :=
  wedge1Forms (Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ J.toTuple))

/-- Complexified evaluation of `η : Cn n [⋀^Fin k]→L[ℝ] ℂ` on `ℂⁿ ⊗_ℝ ℂ ≅ Cn n × Cn n`
(`(u, w)` represents `u ⊗ 1 + w ⊗ i`). -/
noncomputable def complexifyAlt {k : ℕ} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ)
    (w : Fin k → Cn n × Cn n) : ℂ :=
  ∑ s : Fin k → Bool,
    (∏ a : Fin k, if s a then Complex.I else 1) *
      η (fun a => if s a then (w a).2 else (w a).1)

/-- Complex scalar multiplication on `Cn n × Cn n` representing `Cn n ⊗_ℝ ℂ`. -/
noncomputable def cSmul (c : ℂ) (p : Cn n × Cn n) : Cn n × Cn n :=
  (c.re • p.1 - c.im • p.2, c.im • p.1 + c.re • p.2)

/-- Complexified `(1,0)` tangent basis vector `∂/∂z_a = ½ (e_a ⊗ 1 - (i e_a) ⊗ i)`. -/
noncomputable def holBasisVec (a : Fin n) : Cn n × Cn n :=
  ((1 / 2 : ℝ) • Cn.e a, (-1 / 2 : ℝ) • (Complex.I • Cn.e a))

/-- Complexified `(0,1)` tangent basis vector `∂/∂z̄_a = ½ (e_a ⊗ 1 + (i e_a) ⊗ i)`. -/
noncomputable def barBasisVec (a : Fin n) : Cn n × Cn n :=
  ((1 / 2 : ℝ) • Cn.e a, (1 / 2 : ℝ) • (Complex.I • Cn.e a))

/-- Embed `FormFiber n p q` into `Cn n [⋀^Fin k]→L[ℝ] ℂ` for `p + q = k`. -/
noncomputable def bidegreeInject {k p q : ℕ} (hpq : p + q = k) :
    FormFiber n p q →ₗ[ℂ] (Cn n [⋀^Fin k]→L[ℝ] ℂ) where
  toFun f :=
    ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      FormFiber.coeff f I J •
        wedge1Forms (Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ J.toTuple) ∘ Fin.cast hpq.symm)
  map_add' f g := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [FormFiber.coeff_add, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [FormFiber.coeff_smul, RingHom.id_apply, smul_smul, Finset.smul_sum]

@[simp] theorem bidegreeInject_apply {k p q : ℕ} (hpq : p + q = k) (f : FormFiber n p q)
    (v : Fin k → Cn n) :
    bidegreeInject hpq f v =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, FormFiber.coeff f I J *
        wedge1Forms (Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ J.toTuple) ∘
          Fin.cast hpq.symm) v := by
  simp [bidegreeInject]

/-- Project `Cn n [⋀^Fin k]→L[ℝ] ℂ` onto `FormFiber n p q` for `p + q = k`. -/
noncomputable def bidegreeProj {k p q : ℕ} (hpq : p + q = k) :
    (Cn n [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] FormFiber n p q where
  toFun η :=
    FormFiber.ofCoeff fun I J =>
      complexifyAlt η
        (Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple) ∘ Fin.cast hpq.symm)
  map_add' η₁ η₂ := by
    apply FormFiber.ext
    intro I J
    simp [complexifyAlt, mul_add, Finset.sum_add_distrib]
  map_smul' c η := by
    apply FormFiber.ext
    intro I J
    simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_smul, RingHom.id_apply, complexifyAlt,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring

/-- Embedding `FormFiber n p q →ₗ[ℂ] (Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ)` (`bidegreeInject rfl`). -/
noncomputable abbrev formFiberToAlt (p q : ℕ) :
    FormFiber n p q →ₗ[ℂ] (Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ) :=
  bidegreeInject rfl

/-- Projection `(Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ) →ₗ[ℂ] FormFiber n p q` (`bidegreeProj rfl`). -/
noncomputable abbrev altToFormFiber (p q : ℕ) :
    (Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ) →ₗ[ℂ] FormFiber n p q :=
  bidegreeProj rfl

theorem bidegreeInject_cast_eq {k₁ k₂ p q : ℕ} (h1 : p + q = k₁) (h2 : p + q = k₂)
    (heq : k₁ = k₂) (f : FormFiber n p q) (v : Fin k₂ → Cn n) :
    bidegreeInject h2 f v = bidegreeInject h1 f (v ∘ Fin.cast heq) := by
  subst heq
  rfl

theorem formFiberToAlt_scalarFiber (c : ℂ) :
    formFiberToAlt (n := n) 0 0 (scalarFiber c) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Cn n) (Fin 0) c := by
  ext v
  simp [formFiberToAlt, bidegreeInject, Matrix.det_isEmpty, scalarFiber]

theorem complexifyAlt_real {k : ℕ} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → Cn n) :
    complexifyAlt η (fun a => (v a, 0)) = η v := by
  rw [complexifyAlt, Finset.sum_eq_single (fun _ : Fin k => false)]
  · simp
  · intro s _ hs
    have hex : ∃ a : Fin k, s a = true := by
      by_contra hnot
      push Not at hnot
      apply hs
      funext a
      cases hsa : s a
      · rfl
      · exact False.elim (hnot a hsa)
    obtain ⟨a, ha⟩ := hex
    have hzero : η (fun b => if s b then (0 : Cn n) else v b) = 0 :=
      η.map_coord_zero a (by simp [ha])
    simp [hzero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

theorem complexifyAlt_update_add {k : ℕ} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ)
    (w : Fin k → Cn n × Cn n) (a₀ : Fin k) (p₁ p₂ : Cn n × Cn n) :
    complexifyAlt η (Function.update w a₀ (p₁ + p₂)) =
      complexifyAlt η (Function.update w a₀ p₁) +
        complexifyAlt η (Function.update w a₀ p₂) := by
  classical
  simp only [complexifyAlt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsa : s a₀ = true
  · have harg : (fun a => if s a then (Function.update w a₀ (p₁ + p₂) a).2 else
        (Function.update w a₀ (p₁ + p₂) a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ (p₁.2 + p₂.2) := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsa]
    have harg1 : (fun a => if s a then (Function.update w a₀ p₁ a).2 else
        (Function.update w a₀ p₁ a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ p₁.2 := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsa]
    have harg2 : (fun a => if s a then (Function.update w a₀ p₂ a).2 else
        (Function.update w a₀ p₂ a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ p₂.2 := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsa]
    rw [harg, harg1, harg2, η.map_update_add, mul_add]
  · have hsf : s a₀ = false := Bool.eq_false_iff.mpr hsa
    have harg : (fun a => if s a then (Function.update w a₀ (p₁ + p₂) a).2 else
        (Function.update w a₀ (p₁ + p₂) a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ (p₁.1 + p₂.1) := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsf]
    have harg1 : (fun a => if s a then (Function.update w a₀ p₁ a).2 else
        (Function.update w a₀ p₁ a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ p₁.1 := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsf]
    have harg2 : (fun a => if s a then (Function.update w a₀ p₂ a).2 else
        (Function.update w a₀ p₂ a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ p₂.1 := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsf]
    rw [harg, harg1, harg2, η.map_update_add, mul_add]

theorem complexifyAlt_update_smul_real {k : ℕ} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ)
    (w : Fin k → Cn n × Cn n) (a₀ : Fin k) (r : ℝ) (p : Cn n × Cn n) :
    complexifyAlt η (Function.update w a₀ (r • p)) =
      (r : ℂ) * complexifyAlt η (Function.update w a₀ p) := by
  classical
  simp only [complexifyAlt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsa : s a₀ = true
  · have harg : (fun a => if s a then (Function.update w a₀ (r • p) a).2 else
        (Function.update w a₀ (r • p) a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ (r • p.2) := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsa]
    have harg1 : (fun a => if s a then (Function.update w a₀ p a).2 else
        (Function.update w a₀ p a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ p.2 := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsa]
    rw [harg, harg1, η.map_update_smul, Complex.real_smul]
    ring
  · have hsf : s a₀ = false := Bool.eq_false_iff.mpr hsa
    have harg : (fun a => if s a then (Function.update w a₀ (r • p) a).2 else
        (Function.update w a₀ (r • p) a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ (r • p.1) := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsf]
    have harg1 : (fun a => if s a then (Function.update w a₀ p a).2 else
        (Function.update w a₀ p a).1) =
        Function.update (fun a => if s a then (w a).2 else (w a).1) a₀ p.1 := by
      funext a; by_cases ha : a = a₀ <;> simp [ha, hsf]
    rw [harg, harg1, η.map_update_smul, Complex.real_smul]
    ring

theorem complexifyAlt_update_i {k : ℕ} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ)
    (w : Fin k → Cn n × Cn n) (a₀ : Fin k) (p : Cn n × Cn n) :
    complexifyAlt η (Function.update w a₀ (-p.2, p.1)) =
      Complex.I * complexifyAlt η (Function.update w a₀ p) := by
  classical
  let S0 : Finset (Fin k → Bool) := Finset.univ.filter (fun s => s a₀ = false)
  let S1 : Finset (Fin k → Bool) := Finset.univ.filter (fun s => s a₀ = true)
  have hsplit : ∀ F : (Fin k → Bool) → ℂ,
      (∑ s : Fin k → Bool, F s) = ∑ s ∈ S0, (F s + F (Function.update s a₀ true)) := by
    intro F
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin k → Bool => s a₀ = false)]
    have hS1_eq : Finset.univ.filter (fun s : Fin k → Bool => ¬ s a₀ = false) = S1 := by
      ext s; simp [S1]
    rw [hS1_eq]
    have hbij : (∑ s ∈ S1, F s) = ∑ s ∈ S0, F (Function.update s a₀ true) := by
      refine Finset.sum_bij (fun s _ => Function.update s a₀ false) ?_ ?_ ?_ ?_
      · intro s _; simp [S0]
      · intro s₁ hs₁ s₂ hs₂ heq
        funext a
        by_cases ha : a = a₀
        · subst ha
          have h1 := (Finset.mem_filter.mp hs₁).2
          have h2 := (Finset.mem_filter.mp hs₂).2
          exact h1.trans h2.symm
        · have := congrFun heq a
          simpa [ha] using this
      · intro s hs
        refine ⟨Function.update s a₀ true, by simp [S1], ?_⟩
        funext a
        by_cases ha : a = a₀
        · simp [ha, (Finset.mem_filter.mp hs).2]
        · simp [ha]
      · intro s hs
        congr 1
        funext a
        by_cases ha : a = a₀
        · simp [ha, (Finset.mem_filter.mp hs).2]
        · simp [ha]
    rw [hbij, ← Finset.sum_add_distrib]
  rw [complexifyAlt, complexifyAlt, hsplit, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs0 : s a₀ = false := (Finset.mem_filter.mp hs).2
  let restProd : ℂ := ∏ a ∈ Finset.univ.erase a₀, if s a then Complex.I else 1
  have hp0 : (∏ a : Fin k, if s a then Complex.I else 1) = restProd := by
    rw [← Finset.mul_prod_erase Finset.univ (fun a => if s a then Complex.I else 1) (Finset.mem_univ a₀)]
    simp [hs0, restProd]
  have hp1 : (∏ a : Fin k, if Function.update s a₀ true a then Complex.I else 1) =
      Complex.I * restProd := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun a => if Function.update s a₀ true a then Complex.I else 1) (Finset.mem_univ a₀)]
    simp only [Function.update_self, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    simp [(Finset.mem_erase.mp ha).1]
  let vRest : Fin k → Cn n := fun a => if s a then (w a).2 else (w a).1
  have hv0L : (fun a => if s a then (Function.update w a₀ (-p.2, p.1) a).2 else
      (Function.update w a₀ (-p.2, p.1) a).1) = Function.update vRest a₀ (-p.2) := by
    funext a; by_cases ha : a = a₀ <;> simp [ha, hs0, vRest]
  have hv1L : (fun a => if Function.update s a₀ true a then (Function.update w a₀ (-p.2, p.1) a).2 else
      (Function.update w a₀ (-p.2, p.1) a).1) = Function.update vRest a₀ p.1 := by
    funext a; by_cases ha : a = a₀ <;> simp [ha, vRest]
  have hv0R : (fun a => if s a then (Function.update w a₀ p a).2 else
      (Function.update w a₀ p a).1) = Function.update vRest a₀ p.1 := by
    funext a; by_cases ha : a = a₀ <;> simp [ha, hs0, vRest]
  have hv1R : (fun a => if Function.update s a₀ true a then (Function.update w a₀ p a).2 else
      (Function.update w a₀ p a).1) = Function.update vRest a₀ p.2 := by
    funext a; by_cases ha : a = a₀ <;> simp [ha, vRest]
  rw [hp0, hp1, hv0L, hv1L, hv0R, hv1R]
  have hneg : η (Function.update vRest a₀ (-p.2)) = -η (Function.update vRest a₀ p.2) := by
    simpa [neg_one_smul] using η.map_update_smul vRest a₀ (-1 : ℝ) p.2
  rw [hneg]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem complexifyAlt_update_cSmul {k : ℕ} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ)
    (w : Fin k → Cn n × Cn n) (a₀ : Fin k) (c : ℂ) (p : Cn n × Cn n) :
    complexifyAlt η (Function.update w a₀ (cSmul c p)) =
      c * complexifyAlt η (Function.update w a₀ p) := by
  have heq : cSmul c p = c.re • p + c.im • (-p.2, p.1) := by
    ext <;> simp [cSmul, sub_eq_add_neg, add_comm]
  rw [heq, complexifyAlt_update_add, complexifyAlt_update_smul_real,
    complexifyAlt_update_smul_real, complexifyAlt_update_i]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

theorem complexifyAlt_comp_perm {k : ℕ} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ)
    (w : Fin k → Cn n × Cn n) (π : Equiv.Perm (Fin k)) :
    complexifyAlt η (w ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * complexifyAlt η w := by
  rw [complexifyAlt, complexifyAlt, Finset.mul_sum]
  let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun s => s ∘ π
      invFun := fun s => s ∘ π.symm
      left_inv := fun s => by funext a; simp
      right_inv := fun s => by funext a; simp }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hprod : (∏ a : Fin k, if (e s) a then Complex.I else 1) =
      ∏ a : Fin k, if s a then Complex.I else 1 :=
    Fintype.prod_equiv π _ _ (fun _ => rfl)
  have hη : η (fun a => if (e s) a then (w (π a)).2 else (w (π a)).1) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * η (fun a => if s a then (w a).2 else (w a).1) := by
    have hfun : (fun a => if (e s) a then (w (π a)).2 else (w (π a)).1) =
        (fun b => if s b then (w b).2 else (w b).1) ∘ π := rfl
    rw [hfun]
    change η.toAlternatingMap ((fun b => if s b then (w b).2 else (w b).1) ∘ π) = _
    rw [η.toAlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul]
    rfl
  simp only [Function.comp_apply] at hη ⊢
  rw [hprod, hη]
  ring

theorem complexifyAlt_eq_zero_of_eq {k : ℕ} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ)
    (w : Fin k → Cn n × Cn n) {a b : Fin k} (hab : a ≠ b) (heq : w a = w b) :
    complexifyAlt η w = 0 := by
  have hw : w ∘ Equiv.swap a b = w := by
    funext i
    by_cases hia : i = a
    · subst hia; simp [heq]
    · by_cases hib : i = b
      · subst hib; simp [heq]
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
  have h := complexifyAlt_comp_perm η w (Equiv.swap a b)
  rw [hw, Equiv.Perm.sign_swap hab] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
  have h2 : (2 : ℂ) * complexifyAlt η w = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem complexifyAlt_sum_slot {k : ℕ} {ι : Type*} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ)
    (w : Fin k → Cn n × Cn n) (a₀ : Fin k) (s : Finset ι) (F : ι → Cn n × Cn n) :
    complexifyAlt η (Function.update w a₀ (∑ i ∈ s, F i)) =
      ∑ i ∈ s, complexifyAlt η (Function.update w a₀ (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp only [complexifyAlt]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hzero : η (fun a => if t a then (Function.update w a₀ (0 : Cn n × Cn n) a).2 else
        (Function.update w a₀ (0 : Cn n × Cn n) a).1) = 0 :=
      η.map_coord_zero a₀ (by simp)
    simp [hzero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, complexifyAlt_update_add, ih]

theorem complexifyAlt_cSmul_all {k : ℕ} (η : Cn n [⋀^Fin k]→L[ℝ] ℂ)
    (c : Fin k → ℂ) (w : Fin k → Cn n × Cn n) :
    complexifyAlt η (fun a => cSmul (c a) (w a)) =
      (∏ a : Fin k, c a) * complexifyAlt η w := by
  classical
  have hS : ∀ s : Finset (Fin k),
      complexifyAlt η (fun a => if a ∈ s then cSmul (c a) (w a) else w a) =
        (∏ a ∈ s, c a) * complexifyAlt η w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a₀ s ha₀ ih =>
      have hupd : (fun a => if a ∈ insert a₀ s then cSmul (c a) (w a) else w a) =
          Function.update (fun a => if a ∈ s then cSmul (c a) (w a) else w a) a₀
            (cSmul (c a₀) (w a₀)) := by
        funext a
        by_cases ha : a = a₀
        · subst ha; simp
        · simp [ha]
      have hupd2 : Function.update (fun a => if a ∈ s then cSmul (c a) (w a) else w a) a₀ (w a₀) =
          fun a => if a ∈ s then cSmul (c a) (w a) else w a := by
        funext a
        by_cases ha : a = a₀
        · subst ha; simp [ha₀]
        · simp [ha]
      rw [hupd, complexifyAlt_update_cSmul, hupd2, ih, Finset.prod_insert ha₀, mul_assoc]
  simpa using hS Finset.univ

theorem complexifyAlt_linear_expand {k : ℕ} {ι : Type*} [Fintype ι]
    (η : Cn n [⋀^Fin k]→L[ℝ] ℂ) (c : Fin k → ι → ℂ) (B : ι → Cn n × Cn n) :
    complexifyAlt η (fun a => ∑ x : ι, cSmul (c a x) (B x)) =
      ∑ f : Fin k → ι, (∏ a : Fin k, c a (f a)) * complexifyAlt η (fun a => B (f a)) := by
  classical
  calc complexifyAlt η (fun a => ∑ x : ι, cSmul (c a x) (B x))
      = ∑ s : Fin k → Bool, (∏ a : Fin k, if s a then Complex.I else 1) *
          η.toMultilinearMap (fun a => ∑ x : ι,
            if s a then (cSmul (c a x) (B x)).2 else (cSmul (c a x) (B x)).1) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          have heq : (fun a => if s a then (∑ x : ι, cSmul (c a x) (B x)).2 else
              (∑ x : ι, cSmul (c a x) (B x)).1) =
              fun a => ∑ x : ι, if s a then (cSmul (c a x) (B x)).2 else
                (cSmul (c a x) (B x)).1 := by
            funext a
            cases s a <;> simp [Prod.fst_sum, Prod.snd_sum]
          rw [heq]
          rfl
    _ = ∑ s : Fin k → Bool, ∑ f : Fin k → ι, (∏ a : Fin k, if s a then Complex.I else 1) *
          η (fun a => if s a then (cSmul (c a (f a)) (B (f a))).2 else
            (cSmul (c a (f a)) (B (f a))).1) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [η.toMultilinearMap.map_sum, Finset.mul_sum]
          rfl
    _ = ∑ f : Fin k → ι, complexifyAlt η (fun a => cSmul (c a (f a)) (B (f a))) := by
          rw [Finset.sum_comm]
          rfl
    _ = ∑ f : Fin k → ι, (∏ a : Fin k, c a (f a)) * complexifyAlt η (fun a => B (f a)) := by
          refine Finset.sum_congr rfl fun f _ => complexifyAlt_cSmul_all η (fun a => c a (f a)) (fun a => B (f a))

theorem complexifyAlt_wedge1Forms {k : ℕ} (α : Fin k → (Cn n →L[ℝ] ℂ))
    (w : Fin k → Cn n × Cn n) :
    complexifyAlt (wedge1Forms α) w =
      (Matrix.of fun a b => α a (w b).1 + Complex.I * α a (w b).2).det := by
  classical
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hsplit : ∀ (σ : Equiv.Perm (Fin k)),
      (∏ b : Fin k, (α (σ b) (w b).1 + Complex.I * α (σ b) (w b).2)) =
        ∑ s : Fin k → Bool, (∏ b : Fin k, if s b then Complex.I else 1) *
          ∏ b : Fin k, α (σ b) (if s b then (w b).2 else (w b).1) := by
    intro σ
    have hb : (fun b => α (σ b) (w b).1 + Complex.I * α (σ b) (w b).2) =
        fun b => ∑ t : Bool, (if t then Complex.I else 1) *
          α (σ b) (if t then (w b).2 else (w b).1) := by
      funext b; rw [Fintype.sum_bool]; simp [add_comm]
    rw [Finset.prod_congr rfl (fun b _ => congrFun hb b), Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hsplit, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [wedge1Forms_apply, Matrix.det_apply]
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem dzAltForm_holBasisVec (j m : Fin n) :
    dzAltForm j (holBasisVec m).1 + Complex.I * dzAltForm j (holBasisVec m).2 =
      if m = j then 1 else 0 := by
  simp only [dzAltForm_apply, holBasisVec, PiLp.smul_apply, smul_eq_mul, Cn.e, Complex.real_smul,
    PiLp.single_apply]
  by_cases hmj : m = j
  · subst hmj
    simp only [↓reduceIte, mul_one]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    norm_num
  · simp [hmj, Ne.symm hmj]

theorem dzAltForm_barBasisVec (j m : Fin n) :
    dzAltForm j (barBasisVec m).1 + Complex.I * dzAltForm j (barBasisVec m).2 = 0 := by
  simp only [dzAltForm_apply, barBasisVec, PiLp.smul_apply, smul_eq_mul, Cn.e, Complex.real_smul,
    PiLp.single_apply]
  by_cases hmj : m = j
  · subst hmj
    simp only [↓reduceIte, mul_one]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    norm_num
  · simp [Ne.symm hmj]

theorem dzbarAltForm_holBasisVec (j m : Fin n) :
    dzbarAltForm j (holBasisVec m).1 + Complex.I * dzbarAltForm j (holBasisVec m).2 = 0 := by
  simp only [dzbarAltForm_apply, holBasisVec, PiLp.smul_apply, smul_eq_mul, Cn.e, Complex.real_smul,
    PiLp.single_apply]
  by_cases hmj : m = j
  · subst hmj
    simp [Complex.conj_I, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  · simp [Ne.symm hmj]

theorem dzbarAltForm_barBasisVec (j m : Fin n) :
    dzbarAltForm j (barBasisVec m).1 + Complex.I * dzbarAltForm j (barBasisVec m).2 =
      if m = j then 1 else 0 := by
  simp only [dzbarAltForm_apply, barBasisVec, PiLp.smul_apply, smul_eq_mul, Cn.e, Complex.real_smul,
    PiLp.single_apply]
  by_cases hmj : m = j
  · subst hmj
    simp [Complex.conj_I, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  · simp [hmj, Ne.symm hmj]

/-- Orthogonality of `(p,q)`-projections and `(p',q')`-embeddings on `Cn n [⋀^Fin k]→L[ℝ] ℂ`. -/
theorem bidegreeProj_bidegreeInject {k p q p' q' : ℕ} (hpq : p + q = k) (hpq' : p' + q' = k)
    (f : FormFiber n p' q') :
    bidegreeProj hpq (bidegreeInject hpq' f) =
      if h : p = p' then
        FormFiber.ofCoeff fun I J =>
          FormFiber.coeff f ⟨I.1, by rw [I.2, h]⟩ ⟨J.1, by rw [J.2]; omega⟩
      else 0 := by
  have hbasis : ∀ (I' : MultiIdx n p') (J' : MultiIdx n q') (I : MultiIdx n p) (J : MultiIdx n q),
      complexifyAlt
          (wedge1Forms (Fin.append (dzAltForm ∘ I'.toTuple) (dzbarAltForm ∘ J'.toTuple) ∘ Fin.cast hpq'.symm))
          (Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple) ∘ Fin.cast hpq.symm) =
        if p = p' ∧ I.1 = I'.1 ∧ J.1 = J'.1 then 1 else 0 := by
    intro I' J' I J
    rw [complexifyAlt_wedge1Forms, Matrix.det_apply]
    simp only [Matrix.of_apply, Function.comp_apply]
    let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b =>
      (Fin.append (dzAltForm ∘ I'.toTuple) (dzbarAltForm ∘ J'.toTuple) (Fin.cast hpq'.symm a))
          ((Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple) (Fin.cast hpq.symm b)).1) +
        Complex.I *
        (Fin.append (dzAltForm ∘ I'.toTuple) (dzbarAltForm ∘ J'.toTuple) (Fin.cast hpq'.symm a))
          ((Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple) (Fin.cast hpq.symm b)).2)
    have hM_entry : ∀ a b : Fin k,
        M a b =
          if h1 : (a : ℕ) < p' then
            if h2 : (b : ℕ) < p then
              if I.toTuple ⟨b, h2⟩ = I'.toTuple ⟨a, h1⟩ then 1 else 0
            else 0
          else
            if h2 : (b : ℕ) < p then 0
            else
              if J.toTuple ⟨b - p, by omega⟩ = J'.toTuple ⟨a - p', by omega⟩ then 1 else 0 := by
      intro a b
      dsimp [M]
      by_cases h1 : (a : ℕ) < p' <;> by_cases h2 : (b : ℕ) < p
      · have ha : Fin.cast hpq'.symm a = Fin.castAdd q' ⟨a, h1⟩ := by ext; rfl
        have hb : Fin.cast hpq.symm b = Fin.castAdd q ⟨b, h2⟩ := by ext; rfl
        simp only [ha, hb, Fin.append_left, Function.comp_apply, h1, h2, ↓reduceDIte]
        exact dzAltForm_holBasisVec _ _
      · have ha : Fin.cast hpq'.symm a = Fin.castAdd q' ⟨a, h1⟩ := by ext; rfl
        have hb : Fin.cast hpq.symm b = Fin.natAdd p ⟨b - p, by omega⟩ := by
          ext; simp; omega
        simp only [ha, hb, Fin.append_left, Fin.append_right, Function.comp_apply, h1, h2, ↓reduceDIte]
        exact dzAltForm_barBasisVec _ _
      · have ha : Fin.cast hpq'.symm a = Fin.natAdd p' ⟨a - p', by omega⟩ := by
          ext; simp; omega
        have hb : Fin.cast hpq.symm b = Fin.castAdd q ⟨b, h2⟩ := by ext; rfl
        simp only [ha, hb, Fin.append_right, Fin.append_left, Function.comp_apply, h1, h2, ↓reduceDIte]
        exact dzbarAltForm_holBasisVec _ _
      · have ha : Fin.cast hpq'.symm a = Fin.natAdd p' ⟨a - p', by omega⟩ := by
          ext; simp; omega
        have hb : Fin.cast hpq.symm b = Fin.natAdd p ⟨b - p, by omega⟩ := by
          ext; simp; omega
        simp only [ha, hb, Fin.append_right, Function.comp_apply, h1, h2, ↓reduceDIte]
        exact dzbarAltForm_barBasisVec _ _
    rw [show (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        ∏ i : Fin k,
          ((Fin.append (dzAltForm ∘ I'.toTuple) (dzbarAltForm ∘ J'.toTuple) (Fin.cast hpq'.symm (σ i)))
            ((Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple) (Fin.cast hpq.symm i)).1) +
          Complex.I *
            (Fin.append (dzAltForm ∘ I'.toTuple) (dzbarAltForm ∘ J'.toTuple) (Fin.cast hpq'.symm (σ i)))
              ((Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple) (Fin.cast hpq.symm i)).2))) =
        ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin k, M (σ a) a from
      Finset.sum_congr rfl fun σ _ => by
        rw [Units.smul_def, zsmul_eq_mul]
        rfl]
    by_cases hcond : p = p' ∧ I.1 = I'.1 ∧ J.1 = J'.1
    · rcases hcond with ⟨hp_eq, hI_eq, hJ_eq⟩
      simp only [hp_eq, hI_eq, hJ_eq, and_self, ↓reduceIte]
      have hI' : I = ⟨I'.1, by rw [I'.2, hp_eq]⟩ := MultiIdx.ext hI_eq
      have hJ' : J = ⟨J'.1, by rw [J'.2]; omega⟩ := MultiIdx.ext hJ_eq
      rw [Finset.sum_eq_single 1]
      · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
        refine Finset.prod_eq_one fun a _ => ?_
        rw [hM_entry]
        by_cases h1 : (a : ℕ) < p'
        · have h2 : (a : ℕ) < p := hp_eq ▸ h1
          simp only [h1, ↓reduceDIte, h2]
          have hsub : I.toTuple ⟨a, h2⟩ = I'.toTuple ⟨a, h1⟩ := by
            subst hp_eq
            have : I = I' := MultiIdx.ext hI_eq
            subst this; rfl
          simp [hsub]
        · have h2 : ¬ (a : ℕ) < p := hp_eq ▸ h1
          simp only [h1, ↓reduceDIte, h2]
          have hsub : J.toTuple ⟨a - p, by omega⟩ = J'.toTuple ⟨a - p', by omega⟩ := by
            subst hp_eq
            have hq_eq : q = q' := by omega
            subst hq_eq
            have : J = J' := MultiIdx.ext hJ_eq
            subst this; rfl
          simp [hsub]
      · intro σ _ hσ1
        suffices hzero : ∏ a : Fin k, M (σ a) a = 0 by simp [hzero]
        by_contra hne
        have hne' : ∀ a : Fin k, M (σ a) a ≠ 0 :=
          fun a ha => hne (Finset.prod_eq_zero (Finset.mem_univ a) ha)
        apply hσ1
        ext a
        have ha := hne' a
        rw [hM_entry] at ha
        by_cases h1 : (σ a : ℕ) < p'
        · simp only [h1, ↓reduceDIte] at ha
          by_cases h2 : ((a : ℕ) < p)
          · simp only [h2, ↓reduceDIte] at ha
            have heq_tup : I.toTuple ⟨(a : ℕ), h2⟩ = I'.toTuple ⟨(σ a : ℕ), h1⟩ := by
              by_contra hnt; simp [hnt] at ha
            have : (⟨(a : ℕ), h2⟩ : Fin p) = ⟨(σ a : ℕ), hp_eq ▸ h1⟩ := by
              apply I.injective_toTuple
              rw [heq_tup]
              subst hp_eq
              have : I = I' := MultiIdx.ext hI_eq
              subst this; rfl
            exact (congrArg Fin.val this).symm
          · simp [h2] at ha
        · simp only [h1, ↓reduceDIte] at ha
          by_cases h2 : ((a : ℕ) < p)
          · simp [h2] at ha
          · simp only [h2, ↓reduceDIte] at ha
            have heq_tup : J.toTuple ⟨(a : ℕ) - p, by omega⟩ = J'.toTuple ⟨(σ a : ℕ) - p', by omega⟩ := by
              by_contra hnt; simp [hnt] at ha
            have hidx : (⟨(a : ℕ) - p, by omega⟩ : Fin q) = ⟨(σ a : ℕ) - p', by omega⟩ := by
              apply J.injective_toTuple
              rw [heq_tup]
              subst hp_eq
              have hq_eq : q = q' := by omega
              subst hq_eq
              have : J = J' := MultiIdx.ext hJ_eq
              subst this; rfl
            have hv := congrArg Fin.val hidx
            dsimp at hv
            simp only [Equiv.Perm.one_apply]
            omega
      · intro hnot; exact False.elim (hnot (Finset.mem_univ 1))
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ => ?_
      suffices hzero : ∏ a : Fin k, M (σ a) a = 0 by simp [hzero]
      by_contra hne
      have hne' : ∀ a : Fin k, M (σ a) a ≠ 0 :=
        fun a ha => hne (Finset.prod_eq_zero (Finset.mem_univ a) ha)
      have hiff : ∀ a : Fin k, (σ a : ℕ) < p' ↔ ((a : ℕ) < p) := by
        intro a
        have ha := hne' a
        rw [hM_entry] at ha
        by_cases h1 : (σ a : ℕ) < p' <;> by_cases h2 : ((a : ℕ) < p)
        · exact iff_of_true h1 h2
        · simp [h1, h2] at ha
        · simp [h1, h2] at ha
        · exact iff_of_false h1 h2
      have hp_eq : p = p' := by
        have hcard1 : (Finset.univ.filter fun b : Fin k => (b : ℕ) < p').card = p' := by
          have heq : (Finset.univ.filter fun b : Fin k => (b : ℕ) < p') =
              (Finset.univ : Finset (Fin p')).map
                ⟨fun (x : Fin p') => Fin.cast hpq' (Fin.castAdd q' x),
                  (Fin.cast_injective hpq').comp (Fin.castAdd_injective p' q')⟩ := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hb
              exact ⟨⟨b.1, hb⟩, rfl⟩
            · rintro ⟨x, rfl⟩
              exact x.2
          rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hcard2 : (Finset.univ.filter fun a : Fin k => (a : ℕ) < p).card = p := by
          have heq : (Finset.univ.filter fun a : Fin k => (a : ℕ) < p) =
              (Finset.univ : Finset (Fin p)).map
                ⟨fun (x : Fin p) => Fin.cast hpq (Fin.castAdd q x),
                  (Fin.cast_injective hpq).comp (Fin.castAdd_injective p q)⟩ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro ha
              exact ⟨⟨a.1, ha⟩, rfl⟩
            · rintro ⟨x, rfl⟩
              exact x.2
          rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hmap : (Finset.univ.filter fun b : Fin k => (b : ℕ) < p') =
            (Finset.univ.filter fun a : Fin k => (a : ℕ) < p).image σ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hb
            refine ⟨σ.symm b, (hiff (σ.symm b)).mp (by simpa using hb), by simp⟩
          · rintro ⟨a, ha, rfl⟩
            exact (hiff a).mpr ha
        rw [← hcard1, hmap, Finset.card_image_of_injective _ σ.injective, hcard2]
      have hI_sub : I'.1 ⊆ I.1 := by
        intro x hx
        obtain ⟨b₀, rfl⟩ := (I'.mem_iff_exists_toTuple x).mp hx
        let b : Fin k := Fin.cast hpq' (Fin.castAdd q' b₀)
        let a : Fin k := σ.symm b
        have h1 : (σ a : ℕ) < p' := by simp [a, b]
        have h2 : (a : ℕ) < p := (hiff a).mp h1
        have ha := hne' a
        rw [hM_entry] at ha
        simp only [h1, ↓reduceDIte, h2] at ha
        have heq_tup : I.toTuple ⟨(a : ℕ), h2⟩ = I'.toTuple ⟨(σ a : ℕ), h1⟩ := by
          by_contra hnt; simp [hnt] at ha
        have hb₀ : (⟨(σ a : ℕ), h1⟩ : Fin p') = b₀ := by ext; simp [a, b]
        rw [← hb₀, ← heq_tup]
        exact I.toTuple_mem _
      have hI_eq : I.1 = I'.1 :=
        (Finset.eq_of_subset_of_card_le hI_sub (by rw [I.2, I'.2, hp_eq])).symm
      have hJ_sub : J'.1 ⊆ J.1 := by
        intro y hy
        obtain ⟨b₀, rfl⟩ := (J'.mem_iff_exists_toTuple y).mp hy
        let b : Fin k := Fin.cast hpq' (Fin.natAdd p' b₀)
        let a : Fin k := σ.symm b
        have h1 : ¬ (σ a : ℕ) < p' := by simp [a, b]
        have h2 : ¬ (a : ℕ) < p := fun h => h1 ((hiff a).mpr h)
        have ha := hne' a
        rw [hM_entry] at ha
        simp only [h1, ↓reduceDIte, h2] at ha
        have heq_tup : J.toTuple ⟨(a : ℕ) - p, by omega⟩ = J'.toTuple ⟨(σ a : ℕ) - p', by omega⟩ := by
          by_contra hnt; simp [hnt] at ha
        have hb₀ : (⟨(σ a : ℕ) - p', by omega⟩ : Fin q') = b₀ := by
          ext; simp [a, b]
        rw [← hb₀, ← heq_tup]
        exact J.toTuple_mem _
      have hJ_eq : J.1 = J'.1 :=
        (Finset.eq_of_subset_of_card_le hJ_sub (by rw [J.2, J'.2]; omega)).symm
      exact hcond ⟨hp_eq, hI_eq, hJ_eq⟩
  apply FormFiber.ext
  intro I J
  have hlin : complexifyAlt (bidegreeInject hpq' f)
      (Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple) ∘ Fin.cast hpq.symm) =
      ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q', FormFiber.coeff f I' J' *
        complexifyAlt
          (wedge1Forms (Fin.append (dzAltForm ∘ I'.toTuple) (dzbarAltForm ∘ J'.toTuple) ∘ Fin.cast hpq'.symm))
          (Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple) ∘ Fin.cast hpq.symm) := by
    change complexifyAlt
      (∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q', FormFiber.coeff f I' J' •
        wedge1Forms (Fin.append (dzAltForm ∘ I'.toTuple) (dzbarAltForm ∘ J'.toTuple) ∘ Fin.cast hpq'.symm)) _ = _
    simp only [complexifyAlt, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  change FormFiber.coeff (bidegreeProj hpq (bidegreeInject hpq' f)) I J = _
  have hproj : FormFiber.coeff (bidegreeProj hpq (bidegreeInject hpq' f)) I J =
      complexifyAlt (bidegreeInject hpq' f)
        (Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple) ∘ Fin.cast hpq.symm) := rfl
  rw [hproj, hlin]
  simp_rw [hbasis]
  by_cases hp_eq : p = p'
  · simp only [hp_eq, ↓reduceDIte, FormFiber.coeff_ofCoeff]
    have hq_eq : q = q' := by omega
    let I'₀ : MultiIdx n p' := ⟨I.1, by rw [I.2, hp_eq]⟩
    let J'₀ : MultiIdx n q' := ⟨J.1, by rw [J.2, hq_eq]⟩
    rw [Finset.sum_eq_single I'₀]
    · rw [Finset.sum_eq_single J'₀]
      · simp [I'₀, J'₀]
      · intro J' _ hJ'
        have hne : J.1 ≠ J'.1 := fun h => hJ' (MultiIdx.ext h.symm)
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ J'₀))
    · intro I' _ hI'
      refine Finset.sum_eq_zero fun J' _ => ?_
      have hne : I.1 ≠ I'.1 := fun h => hI' (MultiIdx.ext h.symm)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ I'₀))
  · simp only [hp_eq, ↓reduceDIte, FormFiber.coeff_zero]
    exact Finset.sum_eq_zero fun I' _ => Finset.sum_eq_zero fun J' _ => by simp

theorem bidegreeProj_bidegreeInject_self {k p q : ℕ} (hpq : p + q = k)
    (f : FormFiber n p q) :
    bidegreeProj hpq (bidegreeInject hpq f) = f := by
  rw [bidegreeProj_bidegreeInject]
  split_ifs with h
  · apply FormFiber.ext
    intro I J
    rw [FormFiber.coeff_ofCoeff]
  · exact absurd rfl h

theorem bidegreeProj_bidegreeInject_ne {k p q p' q' : ℕ} (hpq : p + q = k) (hpq' : p' + q' = k)
    (hne : p ≠ p') (f : FormFiber n p' q') :
    bidegreeProj hpq (bidegreeInject hpq' f) = 0 := by
  rw [bidegreeProj_bidegreeInject]
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- Completeness of the `(p,q)`-decomposition: every alternating real-linear `k`-form
equals the sum of its `(p, k - p)`-components. -/
theorem sum_bidegreeInject_bidegreeProj (k : ℕ) (η : Cn n [⋀^Fin k]→L[ℝ] ℂ) :
    (∑ p : Fin (k + 1),
      bidegreeInject (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
        (bidegreeProj (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) η)) = η := by
  classical
  ext v
  let sumBasis : Fin n ⊕ Fin n → Cn n × Cn n := Sum.elim holBasisVec barBasisVec
  let coeffFn : Fin k → (Fin n ⊕ Fin n) → ℂ := fun r =>
    Sum.elim (fun a => dzAltForm a (v r)) (fun a => dzbarAltForm a (v r))
  have hv_exp : ∀ r : Fin k, (v r, (0 : Cn n)) = ∑ x : Fin n ⊕ Fin n, cSmul (coeffFn r x) (sumBasis x) := by
    intro r
    rw [Fintype.sum_sum_type]
    have hsplit : ∀ a : Fin n,
        cSmul (v r a) (holBasisVec a) + cSmul (conj (v r a)) (barBasisVec a) =
          ((v r a) • Cn.e a, (0 : Cn n)) := by
      intro a
      ext i
      · simp only [Prod.fst_add, cSmul, holBasisVec, barBasisVec, Complex.conj_re, Complex.conj_im,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Cn.e]
        by_cases hia : i = a
        · subst hia
          apply Complex.ext
          · simp [Complex.real_smul]; ring
          · simp [Complex.real_smul]; ring
        · simp [hia]
      · simp only [Prod.snd_add, cSmul, holBasisVec, barBasisVec, Complex.conj_re, Complex.conj_im,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Cn.e, PiLp.zero_apply]
        by_cases hia : i = a
        · subst hia
          apply Complex.ext
          · simp [Complex.real_smul]
          · simp [Complex.real_smul]; ring
        · simp [hia]
    have hsum_a : (∑ a : Fin n, (cSmul (coeffFn r (Sum.inl a)) (sumBasis (Sum.inl a)) +
        cSmul (coeffFn r (Sum.inr a)) (sumBasis (Sum.inr a)))) =
        (∑ a : Fin n, ((v r a) • Cn.e a, (0 : Cn n))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simpa [coeffFn, sumBasis] using hsplit a
    rw [← Finset.sum_add_distrib, hsum_a]
    ext i
    · rw [Prod.fst_sum]
      have hsum_ofLp : ∀ (s : Finset (Fin n)) (g : Fin n → Cn n),
          (∑ a ∈ s, g a).ofLp i = ∑ a ∈ s, (g a).ofLp i := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum_ofLp]
      change v r i = ∑ a : Fin n, v r a * Cn.e a i
      rw [Finset.sum_eq_single i]
      · simp [Cn.e]
      · intro a _ ha; simp [Cn.e, ha]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    · rw [Prod.snd_sum]; simp
  have hsumBasis_inj : Function.Injective sumBasis := by
    rintro (a | a) (b | b) h
    · have hf := congrArg (fun p : Cn n × Cn n => p.1 a) h
      simp only [sumBasis, Sum.elim_inl, holBasisVec, PiLp.smul_apply] at hf
      by_cases hab : a = b
      · subst hab; rfl
      · exfalso
        simp [hab, Cn.e] at hf
    · have hf := congrArg (fun p : Cn n × Cn n => p.2 a) h
      simp only [sumBasis, Sum.elim_inl, Sum.elim_inr, holBasisVec, barBasisVec,
        PiLp.smul_apply, smul_eq_mul, Cn.e, Complex.real_smul] at hf
      by_cases hab : a = b
      · subst hab
        simp only [PiLp.single_apply, ↓reduceIte, mul_one] at hf
        have hI0 : Complex.I = 0 := by norm_num at hf; linear_combination -hf
        exact False.elim (Complex.I_ne_zero hI0)
      · simp [hab] at hf
    · have hf := congrArg (fun p : Cn n × Cn n => p.2 a) h
      simp only [sumBasis, Sum.elim_inl, Sum.elim_inr, holBasisVec, barBasisVec,
        PiLp.smul_apply, smul_eq_mul, Cn.e, Complex.real_smul] at hf
      by_cases hab : a = b
      · subst hab
        simp only [PiLp.single_apply, ↓reduceIte, mul_one] at hf
        have hI0 : Complex.I = 0 := by norm_num at hf; linear_combination hf
        exact False.elim (Complex.I_ne_zero hI0)
      · simp [hab] at hf
    · have hf := congrArg (fun p : Cn n × Cn n => p.1 a) h
      simp only [sumBasis, Sum.elim_inr, barBasisVec, PiLp.smul_apply] at hf
      by_cases hab : a = b
      · subst hab; rfl
      · exfalso
        simp [hab, Cn.e] at hf
  have hη_exp : η v =
      ∑ f : {f : Fin k → Fin n ⊕ Fin n // Function.Injective f},
        (∏ r : Fin k, coeffFn r (f.1 r)) * complexifyAlt η (sumBasis ∘ f.1) := by
    calc η v = complexifyAlt η (fun r => (v r, 0)) := (complexifyAlt_real η v).symm
      _ = complexifyAlt η (fun r => ∑ x : Fin n ⊕ Fin n, cSmul (coeffFn r x) (sumBasis x)) := by
            congr 1; funext r; exact hv_exp r
      _ = ∑ f : Fin k → Fin n ⊕ Fin n,
            (∏ r : Fin k, coeffFn r (f r)) * complexifyAlt η (sumBasis ∘ f) :=
            complexifyAlt_linear_expand η coeffFn sumBasis
      _ = ∑ f : {f : Fin k → Fin n ⊕ Fin n // Function.Injective f},
            (∏ r : Fin k, coeffFn r (f.1 r)) * complexifyAlt η (sumBasis ∘ f.1) := by
            rw [← Fintype.sum_subtype_add_sum_subtype Function.Injective
              (fun f => (∏ r : Fin k, coeffFn r (f r)) * complexifyAlt η (sumBasis ∘ f))]
            have h0 : (∑ f : {f : Fin k → Fin n ⊕ Fin n // ¬ Function.Injective f},
                (∏ r : Fin k, coeffFn r (f.1 r)) * complexifyAlt η (sumBasis ∘ f.1)) = 0 := by
              refine Finset.sum_eq_zero fun f _ => ?_
              have hnot := f.2
              simp only [Function.Injective, not_forall] at hnot
              obtain ⟨r₁, r₂, hfr, hrne⟩ := hnot
              rw [complexifyAlt_eq_zero_of_eq η (sumBasis ∘ f.1) hrne (by simp [hfr]), mul_zero]
            rw [h0, add_zero]
  let Dom := Σ p : Fin (k + 1), MultiIdx n p.1 × MultiIdx n (k - p.1) × Equiv.Perm (Fin k)
  let tupOf : ∀ (p : Fin (k + 1)), MultiIdx n p.1 → MultiIdx n (k - p.1) →
      Fin k → Fin n ⊕ Fin n := fun p I J =>
    Fin.append (Sum.inl ∘ I.toTuple) (Sum.inr ∘ J.toTuple) ∘
      Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm
  have htup_inj : ∀ (p : Fin (k + 1)) (I : MultiIdx n p.1) (J : MultiIdx n (k - p.1)),
      Function.Injective (tupOf p I J) := by
    intro p I J r₁ r₂ h
    apply Fin.cast_injective (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm
    have happ : Fin.append (Sum.inl ∘ I.toTuple) (Sum.inr ∘ J.toTuple)
        (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm r₁) =
        Fin.append (Sum.inl ∘ I.toTuple) (Sum.inr ∘ J.toTuple)
        (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm r₂) := h
    generalize Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm r₁ = x₁ at happ ⊢
    generalize Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm r₂ = x₂ at happ ⊢
    induction x₁ using Fin.addCases with
    | left a₁ =>
      induction x₂ using Fin.addCases with
      | left a₂ =>
        simp only [Fin.append_left, Function.comp_apply, Sum.inl.injEq] at happ
        rw [I.injective_toTuple happ]
      | right b₂ =>
        simp at happ
    | right b₁ =>
      induction x₂ using Fin.addCases with
      | left a₂ =>
        simp at happ
      | right b₂ =>
        simp only [Fin.append_right, Function.comp_apply, Sum.inr.injEq] at happ
        rw [J.injective_toTuple happ]
  let bij : Dom ≃ {f : Fin k → Fin n ⊕ Fin n // Function.Injective f} := by
    refine Equiv.ofBijective
      (fun ⟨p, I, J, τ⟩ => ⟨tupOf p I J ∘ τ, (htup_inj p I J).comp τ.injective⟩) ⟨?_, ?_⟩
    · rintro ⟨p₁, I₁, J₁, τ₁⟩ ⟨p₂, I₂, J₂, τ₂⟩ heq
      have hfn : tupOf p₁ I₁ J₁ ∘ τ₁ = tupOf p₂ I₂ J₂ ∘ τ₂ := Subtype.ext_iff.mp heq
      have hI_set : I₁.1 = I₂.1 := by
        ext a
        rw [I₁.mem_iff_exists_toTuple, I₂.mem_iff_exists_toTuple]
        constructor
        · rintro ⟨i, rfl⟩
          let r := τ₁.symm (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2))
            (Fin.castAdd (k - p₁.1) i))
          have hr := congrFun hfn r
          simp only [Function.comp_apply, tupOf, r, Equiv.apply_symm_apply,
            Fin.cast_cast, Fin.cast_refl, id_eq, Fin.append_left] at hr
          generalize Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₂.2)).symm (τ₂ r) = y at hr
          induction y using Fin.addCases with
          | left j =>
            simp only [Fin.append_left, Function.comp_apply, Sum.inl.injEq] at hr
            exact ⟨j, hr.symm⟩
          | right _ => simp at hr
        · rintro ⟨j, rfl⟩
          let r := τ₂.symm (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₂.2))
            (Fin.castAdd (k - p₂.1) j))
          have hr := congrFun hfn r
          simp only [Function.comp_apply, tupOf, r, Equiv.apply_symm_apply,
            Fin.cast_cast, Fin.cast_refl, id_eq, Fin.append_left] at hr
          generalize Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2)).symm (τ₁ r) = y at hr
          induction y using Fin.addCases with
          | left i =>
            simp only [Fin.append_left, Function.comp_apply, Sum.inl.injEq] at hr
            exact ⟨i, hr⟩
          | right _ => simp at hr
      have hp_eq : p₁ = p₂ := Fin.ext (by rw [← I₁.2, ← I₂.2, hI_set])
      subst hp_eq
      have hJ_set : J₁.1 = J₂.1 := by
        ext b
        rw [J₁.mem_iff_exists_toTuple, J₂.mem_iff_exists_toTuple]
        constructor
        · rintro ⟨i, rfl⟩
          let r := τ₁.symm (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2))
            (Fin.natAdd p₁.1 i))
          have hr := congrFun hfn r
          simp only [Function.comp_apply, tupOf, r, Equiv.apply_symm_apply,
            Fin.cast_cast, Fin.cast_refl, id_eq, Fin.append_right] at hr
          generalize Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2)).symm (τ₂ r) = y at hr
          induction y using Fin.addCases with
          | left _ => simp at hr
          | right j =>
            simp only [Fin.append_right, Function.comp_apply, Sum.inr.injEq] at hr
            exact ⟨j, hr.symm⟩
        · rintro ⟨j, rfl⟩
          let r := τ₂.symm (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2))
            (Fin.natAdd p₁.1 j))
          have hr := congrFun hfn r
          simp only [Function.comp_apply, tupOf, r, Equiv.apply_symm_apply,
            Fin.cast_cast, Fin.cast_refl, id_eq, Fin.append_right] at hr
          generalize Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2)).symm (τ₁ r) = y at hr
          induction y using Fin.addCases with
          | left _ => simp at hr
          | right i =>
            simp only [Fin.append_right, Function.comp_apply, Sum.inr.injEq] at hr
            exact ⟨i, hr⟩
      have hI : I₁ = I₂ := MultiIdx.ext hI_set
      have hJ : J₁ = J₂ := MultiIdx.ext hJ_set
      subst hI hJ
      refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext rfl (Equiv.ext fun r => ?_))))
      exact htup_inj p₁ I₁ J₁ (congrFun hfn r)
    · rintro ⟨f, hf⟩
      let S₁ : Finset (Fin n) := Finset.univ.filter fun a => ∃ r, f r = Sum.inl a
      let S₂ : Finset (Fin n) := Finset.univ.filter fun b => ∃ r, f r = Sum.inr b
      have hcard12 : S₁.card + S₂.card = k := by
        let S := Finset.univ.image f
        have hScard : S.card = k := by
          rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
        have hdisj : Disjoint (S₁.map ⟨(Sum.inl : Fin n → Fin n ⊕ Fin n), Sum.inl_injective⟩)
            (S₂.map ⟨(Sum.inr : Fin n → Fin n ⊕ Fin n), Sum.inr_injective⟩) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 => by
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
            rcases hx1 with ⟨a, _, rfl⟩
            rcases hx2 with ⟨b, _, h⟩
            cases h
        have hun : S₁.map ⟨(Sum.inl : Fin n → Fin n ⊕ Fin n), Sum.inl_injective⟩ ∪
            S₂.map ⟨(Sum.inr : Fin n → Fin n ⊕ Fin n), Sum.inr_injective⟩ = S := by
          ext (a | b) <;> simp [S₁, S₂, S]
        have hc1 : (S₁.map ⟨(Sum.inl : Fin n → Fin n ⊕ Fin n), Sum.inl_injective⟩).card =
            S₁.card := Finset.card_map _
        have hc2 : (S₂.map ⟨(Sum.inr : Fin n → Fin n ⊕ Fin n), Sum.inr_injective⟩).card =
            S₂.card := Finset.card_map _
        rw [← hc1, ← hc2, ← Finset.card_union_of_disjoint hdisj, hun, hScard]
      let p₀ : Fin (k + 1) := ⟨S₁.card, Nat.lt_succ_of_le (by omega)⟩
      have hp0_val : p₀.1 = S₁.card := rfl
      let I : MultiIdx n p₀.1 := ⟨S₁, rfl⟩
      let J : MultiIdx n (k - p₀.1) := ⟨S₂, by rw [hp0_val]; omega⟩
      have hmem_tup : ∀ r : Fin k, ∃ s : Fin k, tupOf p₀ I J s = f r := by
        intro r
        cases hfr : f r with
        | inl a =>
          have ha : a ∈ I.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ a, r, hfr⟩
          obtain ⟨i, hi⟩ := (I.mem_iff_exists_toTuple a).mp ha
          refine ⟨Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₀.2))
            (Fin.castAdd (k - p₀.1) i), ?_⟩
          simp [tupOf, hi]
        | inr b =>
          have hb : b ∈ J.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ b, r, hfr⟩
          obtain ⟨j, hj⟩ := (J.mem_iff_exists_toTuple b).mp hb
          refine ⟨Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p₀.2))
            (Fin.natAdd p₀.1 j), ?_⟩
          simp [tupOf, hj]
      choose g hg using hmem_tup
      have hg_inj : Function.Injective g := fun r₁ r₂ h =>
        hf (by rw [← hg r₁, ← hg r₂, h])
      let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨⟨p₀, I, J, τ⟩, Subtype.ext (funext fun r => hg r)⟩
  rw [hη_exp, ← bij.sum_comp, Fintype.sum_sigma]
  simp only [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bidegreeInject_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hperm_sum : (∑ τ : Equiv.Perm (Fin k),
      (∏ r : Fin k, coeffFn r (tupOf p I J (τ r))) *
        complexifyAlt η (sumBasis ∘ (tupOf p I J ∘ τ))) =
      FormFiber.coeff (bidegreeProj (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) η) I J *
        (wedge1Forms (Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ J.toTuple) ∘
          Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm)) v := by
    have hcoeff : ∀ τ : Equiv.Perm (Fin k),
        complexifyAlt η (sumBasis ∘ (tupOf p I J ∘ τ)) =
          ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            FormFiber.coeff (bidegreeProj (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) η) I J := by
      intro τ
      change complexifyAlt η ((sumBasis ∘ tupOf p I J) ∘ τ) = _
      rw [complexifyAlt_comp_perm]
      congr 2
      funext x
      change (Sum.elim holBasisVec barBasisVec)
        (Fin.append (Sum.inl ∘ I.toTuple) (Sum.inr ∘ J.toTuple)
          (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm x)) =
        Fin.append (holBasisVec ∘ I.toTuple) (barBasisVec ∘ J.toTuple)
          (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm x)
      generalize Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)).symm x = y
      induction y using Fin.addCases <;> simp
    simp_rw [hcoeff]
    have hmul : (∑ τ : Equiv.Perm (Fin k),
        (∏ r : Fin k, coeffFn r (tupOf p I J (τ r))) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) *
            FormFiber.coeff (bidegreeProj (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) η) I J)) =
        FormFiber.coeff (bidegreeProj (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) η) I J *
          ∑ τ : Equiv.Perm (Fin k),
            ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ r : Fin k, coeffFn r (tupOf p I J (τ r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [hmul]
    congr 1
    rw [wedge1Forms_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    have happ : ∀ y : Fin (p.1 + (k - p.1)),
        Sum.elim (fun i => dzAltForm i (v r)) (fun i => dzbarAltForm i (v r))
          (Fin.append (Sum.inl ∘ I.toTuple) (Sum.inr ∘ J.toTuple) y) =
          (Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ J.toTuple) y) (v r) :=
      fun y => by induction y using Fin.addCases <;> simp
    exact happ _
  rw [← hperm_sum]
  rfl

theorem extDeriv_finset_sum {ι : Type*} {r : ℕ} (s : Finset ι)
    {F : ι → Cn n → Cn n [⋀^Fin r]→L[ℝ] ℂ} {z : Cn n}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    extDeriv (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, extDeriv (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_diff : DifferentiableAt ℝ (F a) z := hF a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun w => ∑ i ∈ s, F i w) z :=
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [show (fun w => ∑ i ∈ insert a s, F i w) = F a + fun w => ∑ i ∈ s, F i w by
      funext w; simp [Finset.sum_insert ha]]
    rw [extDeriv_add ha_diff hs_diff, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem extDeriv_smul_const {r : ℕ} {f : Cn n → ℂ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (η : Cn n [⋀^Fin r]→L[ℝ] ℂ) (v : Fin (r + 1) → Cn n) :
    extDeriv (fun w => f w • η) z v =
      ∑ i : Fin (r + 1), (-1 : ℂ) ^ (i : ℕ) * fderiv ℝ f z (v i) * η (i.removeNth v) := by
  have hdiff : DifferentiableAt ℝ (fun w => f w • η) z := hf.smul_const η
  rw [extDeriv_apply hdiff v]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfc : (fun w => (f w • η) (i.removeNth v)) = fun w => f w * η (i.removeNth v) := rfl
  have hf_mul : fderiv ℝ (fun w => f w * η (i.removeNth v)) z (v i) =
      fderiv ℝ f z (v i) * η (i.removeNth v) := by
    rw [(hf.hasFDerivAt.mul_const (η (i.removeNth v))).fderiv]
    simp [mul_comm]
  rw [hfc, hf_mul, zsmul_eq_mul]
  simp [mul_assoc]

theorem cofactor_dzAltForm {p q : ℕ} (m : Fin n) (I : MultiIdx n p) (J : MultiIdx n q)
    (v : Fin (p + q + 1) → Cn n) :
    (∑ i : Fin (p + q + 1),
        (-1 : ℂ) ^ (i : ℕ) * dzAltForm m (v i) * dzDzbarAlt I J (i.removeNth v)) =
      if hm : m ∈ I.1 then 0
      else wedgeSign I.1 m *
        wedge1Forms (Fin.append (dzAltForm ∘ (MultiIdx.insert m I hm).toTuple)
          (dzbarAltForm ∘ J.toTuple) ∘ Fin.cast (by omega)) v := by
  classical
  have hpq1 : (p + 1) + q = p + q + 1 := by omega
  let α : Fin (p + q + 1) → (Cn n →L[ℝ] ℂ) :=
    Fin.cons (dzAltForm m) (Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ J.toTuple))
  let M : Matrix (Fin (p + q + 1)) (Fin (p + q + 1)) ℂ := Matrix.of fun a b => α a (v b)
  have hdet_exp : M.det =
      ∑ i : Fin (p + q + 1),
        (-1 : ℂ) ^ (i : ℕ) * dzAltForm m (v i) * dzDzbarAlt I J (i.removeNth v) := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : M 0 i = dzAltForm m (v i) := rfl
    have hsub : (M.submatrix Fin.succ i.succAbove).det = dzDzbarAlt I J (i.removeNth v) := rfl
    rw [h0, hsub]
  rw [← hdet_exp]
  by_cases hm : m ∈ I.1
  · simp only [hm, ↓reduceDIte]
    obtain ⟨r, hr⟩ := (I.mem_iff_exists_toTuple m).mp hm
    let r' : Fin (p + q) := Fin.castAdd q r
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r').symm
    funext b
    simp [M, α, r', hr]
  · simp only [hm, ↓reduceDIte]
    let Iins := MultiIdx.insert m I hm
    have hinj : Function.Injective (Fin.cons m I.toTuple) := MultiIdx.injective_cons_toTuple hm
    let ρ : Equiv.Perm (Fin (p + 1)) := sortPerm hinj
    let π0 : Equiv.Perm (Fin (p + 1) ⊕ Fin q) := Equiv.Perm.sumCongr ρ 1
    let eqv : (Fin (p + 1) ⊕ Fin q) ≃ Fin (p + q + 1) :=
      finSumFinEquiv.trans (finCongr hpq1)
    let π : Equiv.Perm (Fin (p + q + 1)) := eqv.permCongr π0
    have heqv_symm : ∀ w : Fin (p + q + 1),
        eqv.symm w = finSumFinEquiv.symm (Fin.cast hpq1.symm w) := fun _ => rfl
    have hrow : α =
        (Fin.append (dzAltForm ∘ Iins.toTuple) (dzbarAltForm ∘ J.toTuple) ∘
          Fin.cast hpq1.symm) ∘ π := by
      funext x
      induction x using Fin.cases with
        | zero =>
          simp only [α, Fin.cons_zero, Function.comp_apply, π, Equiv.permCongr_apply,
            heqv_symm]
          have h0 : finSumFinEquiv.symm (Fin.cast hpq1.symm (0 : Fin (p + q + 1))) = Sum.inl 0 := by
            apply finSumFinEquiv.injective
            ext; simp
          rw [h0]
          simp only [eqv, Equiv.trans_apply, finCongr_apply, π0, Equiv.Perm.sumCongr_apply,
            Sum.map_inl, finSumFinEquiv_apply_left, Fin.cast_cast, Fin.cast_refl, id_eq,
            Fin.append_left]
          have htr := toTuple_sortPerm_apply hinj 0
          rw [MultiIdx.ofTuple_cons_toTuple hm] at htr
          simpa [ρ, Iins] using congrArg dzAltForm htr.symm
        | succ y =>
          induction y using Fin.addCases with
          | left a =>
            simp only [α, Fin.cons_succ, Fin.append_left, Function.comp_apply, π,
              Equiv.permCongr_apply, heqv_symm]
            have hy : finSumFinEquiv.symm (Fin.cast hpq1.symm (Fin.castAdd q a).succ) =
                Sum.inl a.succ := by
              apply finSumFinEquiv.injective
              ext; simp
            rw [hy]
            simp only [eqv, Equiv.trans_apply, finCongr_apply, π0, Equiv.Perm.sumCongr_apply,
              Sum.map_inl, finSumFinEquiv_apply_left, Fin.cast_cast, Fin.cast_refl, id_eq,
              Fin.append_left]
            have htr := toTuple_sortPerm_apply hinj a.succ
            rw [MultiIdx.ofTuple_cons_toTuple hm] at htr
            simpa [ρ, Iins] using congrArg dzAltForm htr.symm
          | right b =>
            simp only [α, Fin.cons_succ, Fin.append_right, Function.comp_apply, π,
              Equiv.permCongr_apply, heqv_symm]
            have hy : finSumFinEquiv.symm (Fin.cast hpq1.symm (Fin.natAdd p b).succ) =
                Sum.inr b := by
              apply finSumFinEquiv.injective
              ext; simp; omega
            rw [hy]
            simp only [eqv, Equiv.trans_apply, finCongr_apply, π0, Equiv.Perm.sumCongr_apply,
              Sum.map_inr, Equiv.Perm.coe_one, id_eq, finSumFinEquiv_apply_right, Fin.cast_cast,
              Fin.cast_refl, Fin.append_right]
            rfl
    have hM_perm : M = (Matrix.of fun a b =>
        (Fin.append (dzAltForm ∘ Iins.toTuple) (dzbarAltForm ∘ J.toTuple)
          (Fin.cast hpq1.symm a)) (v b)).submatrix π id := by
      ext a b
      simp [M, hrow]
    rw [hM_perm]
    have htr : ((Matrix.of fun a b =>
        (Fin.append (dzAltForm ∘ Iins.toTuple) (dzbarAltForm ∘ J.toTuple)
          (Fin.cast hpq1.symm a)) (v b)).submatrix π id) =
        ((Matrix.of fun a b =>
          (Fin.append (dzAltForm ∘ Iins.toTuple) (dzbarAltForm ∘ J.toTuple)
            (Fin.cast hpq1.symm a)) (v b)).transpose.submatrix id (id ∘ π)).transpose := by
      ext a b; rfl
    rw [htr, Matrix.det_transpose, det_submatrix_comp_perm, Matrix.submatrix_id_id,
      Matrix.det_transpose, ← wedge1Forms_apply]
    congr 1
    have hsign : ((Equiv.Perm.sign π : ℤ) : ℂ) = wedgeSign I.1 m := by
      have hp1 : Equiv.Perm.sign π = Equiv.Perm.sign π0 := Equiv.Perm.sign_permCongr _ _
      have hp2 : Equiv.Perm.sign π0 = Equiv.Perm.sign ρ := by
        simp [π0, Equiv.Perm.sign_sumCongr]
      rw [hp1, hp2, ← tupleSign_of_injective hinj, tupleSign_cons]
      simp [hm]
    exact hsign

theorem cofactor_dzbarAltForm {p q : ℕ} (m : Fin n) (I : MultiIdx n p) (J : MultiIdx n q)
    (v : Fin (p + q + 1) → Cn n) :
    (∑ i : Fin (p + q + 1),
        (-1 : ℂ) ^ (i : ℕ) * dzbarAltForm m (v i) * dzDzbarAlt I J (i.removeNth v)) =
      if hm : m ∈ J.1 then 0
      else koszulSign p * wedgeSign J.1 m *
        dzDzbarAlt I (MultiIdx.insert m J hm) v := by
  classical
  let α : Fin (p + (q + 1)) → (Cn n →L[ℝ] ℂ) :=
    Fin.append (dzAltForm ∘ I.toTuple) (Fin.cons (dzbarAltForm m) (dzbarAltForm ∘ J.toTuple))
  let M : Matrix (Fin (p + (q + 1))) (Fin (p + (q + 1))) ℂ := Matrix.of fun a b => α a (v b)
  let rowP : Fin (p + (q + 1)) := Fin.natAdd p 0
  have hdet_exp : koszulSign p * M.det =
      ∑ i : Fin (p + q + 1),
        (-1 : ℂ) ^ (i : ℕ) * dzbarAltForm m (v i) * dzDzbarAlt I J (i.removeNth v) := by
    rw [Matrix.det_succ_row M rowP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hMrow : M rowP i = dzbarAltForm m (v i) := by
      simp [M, α, rowP]
    have hsub : (M.submatrix rowP.succAbove i.succAbove).det = dzDzbarAlt I J (i.removeNth v) := by
      rw [dzDzbarAlt, wedge1Forms_apply]
      congr 1
      ext a b
      dsimp only [M, Matrix.submatrix_apply, Matrix.of_apply]
      rw [show i.removeNth v b = v (i.succAbove b) from rfl]
      congr 1
      induction a using Fin.addCases with
      | left a₁ =>
        have hlt : (a₁ : ℕ) < p := a₁.2
        have hsucc : rowP.succAbove (Fin.castAdd q a₁) = Fin.castAdd (q + 1) a₁ := by
          rw [Fin.succAbove_of_castSucc_lt]
          · ext; rfl
          · simp [Fin.lt_def, rowP, hlt]
        simp [α, hsucc]
      | right b₁ =>
        have hsucc : rowP.succAbove (Fin.natAdd p b₁) = Fin.natAdd p b₁.succ := by
          rw [Fin.succAbove_of_le_castSucc]
          · ext; simp; omega
          · simp [Fin.le_def, rowP]
        simp [α, hsucc]
    rw [hMrow, hsub]
    have hsign : koszulSign p * (-1 : ℂ) ^ ((rowP : ℕ) + (i : ℕ)) = (-1 : ℂ) ^ (i : ℕ) := by
      have hp0 : (rowP : ℕ) = p := by simp [rowP]
      rw [koszulSign, hp0, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (dzbarAltForm m (v i) * dzDzbarAlt I J (i.removeNth v)) * hsign
  rw [← hdet_exp]
  by_cases hm : m ∈ J.1
  · simp only [hm, ↓reduceDIte]
    obtain ⟨r, hr⟩ := (J.mem_iff_exists_toTuple m).mp hm
    have hne : rowP ≠ Fin.natAdd p r.succ := by
      intro h
      have := congrArg Fin.val h
      simp [rowP] at this
    have hdet0 : M.det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      funext b
      simp [M, α, rowP, hr]
    rw [hdet0, mul_zero]
  · simp only [hm, ↓reduceDIte]
    let Jins := MultiIdx.insert m J hm
    have hinj : Function.Injective (Fin.cons m J.toTuple) := MultiIdx.injective_cons_toTuple hm
    let ρ : Equiv.Perm (Fin (q + 1)) := sortPerm hinj
    let π0 : Equiv.Perm (Fin p ⊕ Fin (q + 1)) := Equiv.Perm.sumCongr 1 ρ
    let eqv : (Fin p ⊕ Fin (q + 1)) ≃ Fin (p + (q + 1)) := finSumFinEquiv
    let π : Equiv.Perm (Fin (p + (q + 1))) := eqv.permCongr π0
    have hrow : α =
        Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ Jins.toTuple) ∘ π := by
      funext x
      induction x using Fin.addCases with
      | left a =>
        simp only [α, Fin.append_left, Function.comp_apply, π, eqv, Equiv.permCongr_apply]
        have hx : finSumFinEquiv.symm (Fin.castAdd (q + 1) a) = Sum.inl a := by
          apply finSumFinEquiv.injective; ext; simp
        rw [hx]
        simp [π0]
      | right b =>
        simp only [α, Fin.append_right, Function.comp_apply, π, eqv, Equiv.permCongr_apply]
        have hx : finSumFinEquiv.symm (Fin.natAdd p b) = Sum.inr b := by
          apply finSumFinEquiv.injective; ext; simp
        rw [hx]
        simp only [π0, Equiv.Perm.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
          Fin.append_right]
        have htr := toTuple_sortPerm_apply hinj b
        rw [MultiIdx.ofTuple_cons_toTuple hm] at htr
        induction b using Fin.cases with
          | zero => simpa [ρ, Jins] using congrArg dzbarAltForm htr.symm
          | succ b' => simpa [ρ, Jins] using congrArg dzbarAltForm htr.symm
    have hM_perm : M = (Matrix.of fun a b =>
        (Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ Jins.toTuple) a) (v b)).submatrix π id := by
      ext a b
      simp [M, hrow]
    rw [hM_perm]
    have htr : ((Matrix.of fun a b =>
        (Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ Jins.toTuple) a) (v b)).submatrix π id) =
        ((Matrix.of fun a b =>
          (Fin.append (dzAltForm ∘ I.toTuple) (dzbarAltForm ∘ Jins.toTuple) a) (v b)).transpose.submatrix id (id ∘ π)).transpose := by
      ext a b; rfl
    rw [htr, Matrix.det_transpose, det_submatrix_comp_perm, Matrix.submatrix_id_id,
      Matrix.det_transpose]
    change koszulSign p * (((Equiv.Perm.sign π : ℤ) : ℂ) * dzDzbarAlt I Jins v) = _
    have hsign : ((Equiv.Perm.sign π : ℤ) : ℂ) = wedgeSign J.1 m := by
      have hp1 : Equiv.Perm.sign π = Equiv.Perm.sign π0 := Equiv.Perm.sign_permCongr _ _
      have hp2 : Equiv.Perm.sign π0 = Equiv.Perm.sign ρ := by
        simp [π0, Equiv.Perm.sign_sumCongr]
      rw [hp1, hp2, ← tupleSign_of_injective hinj, tupleSign_cons]
      simp [hm]
    rw [hsign]
    ring

/-- **`found:exterior-calculus` (c) (exterior derivative decomposition):**
For any `u : PQForm n p q` differentiable at `z` (in particular `C¹` on an open `U ∋ z`),
`extDeriv (fun w => formFiberToAlt p q (u w)) z = bidegreeInject (by omega) (dHolCoord u z) + formFiberToAlt p (q + 1) (dbarCoord u z)`. -/
theorem extDeriv_formFiberToAlt {p q : ℕ} {u : PQForm n p q} {z : Cn n}
    (hu : DifferentiableAt ℝ u z) :
    extDeriv (fun w => formFiberToAlt p q (u w)) z =
      bidegreeInject (by omega) (dHolCoord u z) + formFiberToAlt p (q + 1) (dbarCoord u z) := by
  have hu_coeff : ∀ I J, DifferentiableAt ℝ (PQForm.coeff u I J) z := fun I J =>
    ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp
      z hu
  have hexp : (fun w => formFiberToAlt p q (u w)) =
      fun w => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        PQForm.coeff u I J w • dzDzbarAlt I J := by
    funext w
    rfl
  rw [hexp]
  rw [extDeriv_finset_sum Finset.univ (fun I _ =>
    DifferentiableAt.fun_sum fun J _ => (hu_coeff I J).smul_const (dzDzbarAlt I J))]
  have hinner : (∑ I : MultiIdx n p, extDeriv (fun w => ∑ J : MultiIdx n q,
      PQForm.coeff u I J w • dzDzbarAlt I J) z) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        extDeriv (fun w => PQForm.coeff u I J w • dzDzbarAlt I J) z := by
    refine Finset.sum_congr rfl fun I _ => ?_
    exact extDeriv_finset_sum Finset.univ (fun J _ => (hu_coeff I J).smul_const (dzDzbarAlt I J))
  rw [hinner]
  ext v
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply]
  have hterm : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      extDeriv (fun w => PQForm.coeff u I J w • dzDzbarAlt I J) z v =
        (∑ m : Fin n, dz m (PQForm.coeff u I J) z *
          (if hm : m ∈ I.1 then 0 else wedgeSign I.1 m *
            wedge1Forms (Fin.append (dzAltForm ∘ (MultiIdx.insert m I hm).toTuple)
              (dzbarAltForm ∘ J.toTuple) ∘ Fin.cast (by omega)) v)) +
        (∑ m : Fin n, dzbar m (PQForm.coeff u I J) z *
          (if hm : m ∈ J.1 then 0 else koszulSign p * wedgeSign J.1 m *
            dzDzbarAlt I (MultiIdx.insert m J hm) v)) := by
    intro I J
    rw [extDeriv_smul_const (hu_coeff I J) (dzDzbarAlt I J) v]
    have hfderiv : ∀ w : Cn n, fderiv ℝ (PQForm.coeff u I J) z w =
        (∑ m : Fin n, dzAltForm m w * dz m (PQForm.coeff u I J) z) +
        (∑ m : Fin n, dzbarAltForm m w * dzbar m (PQForm.coeff u I J) z) := by
      intro w
      rw [← dzDir_add_dzbarDir w (PQForm.coeff u I J) z,
        dzDir_eq_sum w (PQForm.coeff u I J) z, dzbarDir_eq_sum w (PQForm.coeff u I J) z]
      simp [dzAltForm_apply, dzbarAltForm_apply, mul_comm]
    simp only [hfderiv, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun m _ => ?_
    · rw [← cofactor_dzAltForm m I J v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← cofactor_dzbarAltForm m I J v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · -- Holomorphic `(p + 1, q)` part
    have hswap1 : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ m : Fin n,
        dz m (PQForm.coeff u I J) z *
          if hm : m ∈ I.1 then 0 else wedgeSign I.1 m *
            wedge1Forms (Fin.append (dzAltForm ∘ (MultiIdx.insert m I hm).toTuple)
              (dzbarAltForm ∘ J.toTuple) ∘ Fin.cast (by omega)) v) =
        ∑ J : MultiIdx n q, ∑ I : MultiIdx n p, ∑ m : Fin n,
          if hm : m ∉ I.1 then
            (wedgeSign (MultiIdx.insert m I hm).1 m * dz m (PQForm.coeff u I J) z) *
              wedge1Forms (Fin.append (dzAltForm ∘ (MultiIdx.insert m I hm).toTuple)
                (dzbarAltForm ∘ J.toTuple) ∘ Fin.cast (by omega)) v
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ =>
        Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m ∈ I.1
      · simp [hm]
      · simp only [hm, ↓reduceDIte, not_false_eq_true, MultiIdx.coe_insert, wedgeSign_insert_self]
        ring
    rw [hswap1]
    have hreidx : ∀ J : MultiIdx n q,
        (∑ I : MultiIdx n p, ∑ m : Fin n,
          if hm : m ∉ I.1 then
            (wedgeSign (MultiIdx.insert m I hm).1 m * dz m (PQForm.coeff u I J) z) *
              wedge1Forms (Fin.append (dzAltForm ∘ (MultiIdx.insert m I hm).toTuple)
                (dzbarAltForm ∘ J.toTuple) ∘ Fin.cast (by omega)) v
          else 0) =
        ∑ I' : MultiIdx n (p + 1),
          (∑ k ∈ I'.1.attach, wedgeSign I'.1 k.1 * dz k.1 (PQForm.coeff u (MultiIdx.erase I' k.1 k.2) J) z) *
            wedge1Forms (Fin.append (dzAltForm ∘ I'.toTuple) (dzbarAltForm ∘ J.toTuple) ∘
              Fin.cast (by omega)) v := by
      intro J
      let F : Fin n → MultiIdx n (p + 1) → ℂ := fun m I' =>
        if hm : m ∈ I'.1 then
          (wedgeSign I'.1 m * dz m (PQForm.coeff u (MultiIdx.erase I' m hm) J) z) *
            wedge1Forms (Fin.append (dzAltForm ∘ I'.toTuple) (dzbarAltForm ∘ J.toTuple) ∘
              Fin.cast (by omega)) v
        else 0
      have h1 := MultiIdx.sum_mem_eq_sum_insert F
      have h2 : (∑ I : MultiIdx n p, ∑ m : Fin n,
          if hm : m ∉ I.1 then F m (MultiIdx.insert m I hm) else 0) =
          ∑ I' : MultiIdx n (p + 1), ∑ m ∈ I'.1, F m I' := h1.symm
      have hL : (∑ I : MultiIdx n p, ∑ m : Fin n,
          if hm : m ∉ I.1 then
            (wedgeSign (MultiIdx.insert m I hm).1 m * dz m (PQForm.coeff u I J) z) *
              wedge1Forms (Fin.append (dzAltForm ∘ (MultiIdx.insert m I hm).toTuple)
                (dzbarAltForm ∘ J.toTuple) ∘ Fin.cast (by omega)) v
          else 0) =
          ∑ I : MultiIdx n p, ∑ m : Fin n,
            if hm : m ∉ I.1 then F m (MultiIdx.insert m I hm) else 0 := by
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m ∉ I.1
        · simp [hm, F]
        · simp [hm]
      rw [hL, h2]
      refine Finset.sum_congr rfl fun I' _ => ?_
      rw [← Finset.sum_attach I'.1 (fun m => F m I'), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [F, k.2]
    simp_rw [hreidx]
    rw [Finset.sum_comm, bidegreeInject_apply]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
    rw [show FormFiber.coeff (dHolCoord u z) I' J' = PQForm.coeff (dHolCoord u) I' J' z from rfl,
      dHolCoord_coeff]
  · -- Antiholomorphic `(p, q + 1)` part
    have hreidx : ∀ I : MultiIdx n p,
        (∑ J : MultiIdx n q, ∑ m : Fin n,
          dzbar m (PQForm.coeff u I J) z *
            if hm : m ∈ J.1 then 0 else koszulSign p * wedgeSign J.1 m *
              dzDzbarAlt I (MultiIdx.insert m J hm) v) =
        ∑ J' : MultiIdx n (q + 1),
          (koszulSign p * ∑ k ∈ J'.1.attach,
            wedgeSign J'.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J' k.1 k.2)) z) *
            dzDzbarAlt I J' v := by
      intro I
      let F : Fin n → MultiIdx n (q + 1) → ℂ := fun m J' =>
        if hm : m ∈ J'.1 then
          (koszulSign p * wedgeSign J'.1 m *
            dzbar m (PQForm.coeff u I (MultiIdx.erase J' m hm)) z) *
              dzDzbarAlt I J' v
        else 0
      have h1 := MultiIdx.sum_mem_eq_sum_insert F
      have hL : (∑ J : MultiIdx n q, ∑ m : Fin n,
          dzbar m (PQForm.coeff u I J) z *
            if hm : m ∈ J.1 then 0 else koszulSign p * wedgeSign J.1 m *
              dzDzbarAlt I (MultiIdx.insert m J hm) v) =
          ∑ J : MultiIdx n q, ∑ m : Fin n,
            if hm : m ∉ J.1 then F m (MultiIdx.insert m J hm) else 0 := by
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m ∈ J.1
        · simp [hm]
        · have hmem : m ∈ (MultiIdx.insert m J hm).1 := MultiIdx.mem_insert_self m J hm
          have her : MultiIdx.erase (MultiIdx.insert m J hm) m hmem = J :=
            MultiIdx.ext (by simp)
          simp only [hm, ↓reduceDIte, not_false_eq_true, F, hmem]
          rw [her, MultiIdx.coe_insert, wedgeSign_insert_self]
          ring
      rw [hL, h1.symm]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [← Finset.sum_attach J'.1 (fun m => F m J'), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [F, k.2, ↓reduceDIte]
      ring
    simp_rw [hreidx]
    rw [bidegreeInject_apply]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
    rw [show FormFiber.coeff (dbarCoord u z) I' J' = PQForm.coeff (dbarCoord u) I' J' z from rfl,
      dbarCoord_coeff]
    rfl

/-- `dbarCoord u z` is the `(p, q + 1)`-component of `extDeriv (formFiberToAlt p q ∘ u) z`. -/
theorem altToFormFiber_extDeriv {p q : ℕ} {u : PQForm n p q} {z : Cn n}
    (hu : DifferentiableAt ℝ u z) :
    altToFormFiber p (q + 1) (extDeriv (fun w => formFiberToAlt p q (u w)) z) = dbarCoord u z := by
  rw [extDeriv_formFiberToAlt hu, map_add]
  have h1 : altToFormFiber p (q + 1)
      (bidegreeInject (p := p + 1) (q := q) (by omega) (dHolCoord u z)) = 0 :=
    bidegreeProj_bidegreeInject_ne (k := p + (q + 1)) (p := p) (q := q + 1)
      (p' := p + 1) (q' := q) rfl (by omega) (by omega) (dHolCoord u z)
  have h2 : altToFormFiber p (q + 1) (formFiberToAlt p (q + 1) (dbarCoord u z)) = dbarCoord u z :=
    bidegreeProj_bidegreeInject_self rfl (dbarCoord u z)
  rw [h1, h2, zero_add]

/-- `dHolCoord u z` is the `(p + 1, q)`-component of `extDeriv (formFiberToAlt p q ∘ u) z`. -/
theorem bidegreeProj_extDeriv_hol {p q : ℕ} {u : PQForm n p q} {z : Cn n}
    (hu : DifferentiableAt ℝ u z) :
    bidegreeProj (k := p + q + 1) (p := p + 1) (q := q) (by omega)
      (extDeriv (fun w => formFiberToAlt p q (u w)) z) = dHolCoord u z := by
  rw [extDeriv_formFiberToAlt hu, map_add]
  have h1 : bidegreeProj (k := p + q + 1) (p := p + 1) (q := q) (by omega)
      (bidegreeInject (p := p + 1) (q := q) (by omega) (dHolCoord u z)) = dHolCoord u z :=
    bidegreeProj_bidegreeInject_self (by omega) (dHolCoord u z)
  have h2 : bidegreeProj (k := p + q + 1) (p := p + 1) (q := q) (by omega)
      (formFiberToAlt p (q + 1) (dbarCoord u z)) = 0 :=
    bidegreeProj_bidegreeInject_ne (k := p + q + 1) (p := p + 1) (q := q)
      (p' := p) (q' := q + 1) (by omega) (by omega) (by omega) (dbarCoord u z)
  rw [h1, h2, add_zero]

/-- All other `(p', q')`-components of `extDeriv (formFiberToAlt p q ∘ u) z` vanish. -/
theorem bidegreeProj_extDeriv_ne {p q p' q' : ℕ} (hpq : p' + q' = p + q + 1)
    (h1 : p' ≠ p + 1) (h2 : p' ≠ p) {u : PQForm n p q} {z : Cn n}
    (hu : DifferentiableAt ℝ u z) :
    bidegreeProj hpq (extDeriv (fun w => formFiberToAlt p q (u w)) z) = 0 := by
  rw [extDeriv_formFiberToAlt hu, map_add]
  have ha : bidegreeProj hpq (bidegreeInject (p := p + 1) (q := q) (by omega) (dHolCoord u z)) = 0 :=
    bidegreeProj_bidegreeInject_ne hpq (by omega) h1 (dHolCoord u z)
  have hb : bidegreeProj hpq (formFiberToAlt p (q + 1) (dbarCoord u z)) = 0 :=
    bidegreeProj_bidegreeInject_ne hpq (by omega) h2 (dbarCoord u z)
  rw [ha, hb, add_zero]

/-- On `0`-forms (`scalarForm f`), `altToFormFiber 0 1` of Mathlib's `extDeriv (constOfIsEmpty ∘ f)`
is `dbarCoord (scalarForm f)`. -/
theorem altToFormFiber_extDeriv_scalar {f : Cn n → ℂ} {z : Cn n} (hf : DifferentiableAt ℝ f z) :
    altToFormFiber 0 1
        (extDeriv (fun w => ContinuousAlternatingMap.constOfIsEmpty ℝ (Cn n) (Fin 0) (f w)) z) =
      dbarCoord (scalarForm f) z := by
  have heq : (fun w => ContinuousAlternatingMap.constOfIsEmpty ℝ (Cn n) (Fin 0) (f w)) =
      fun w => formFiberToAlt 0 0 (scalarForm f w) := by
    funext w
    exact (formFiberToAlt_scalarFiber (f w)).symm
  rw [heq]
  have hdiff : DifferentiableAt ℝ (scalarForm f) z := by
    let L : ℂ →L[ℝ] FormFiber n 0 0 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun c => WithLp.toLp 2 fun _ : FormIdx n 0 0 => c
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    change DifferentiableAt ℝ (fun w => L (f w)) z
    exact L.differentiableAt.comp z hf
  exact altToFormFiber_extDeriv hdiff

end AlternatingFormsAndExtDeriv

end Catlin.Standard.Holomorphic
