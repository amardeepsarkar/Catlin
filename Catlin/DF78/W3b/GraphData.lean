import Mathlib
import Catlin.Core.Poly
import Catlin.DF78.W3b.NullTangentFields
import Catlin.Cited.MatrixInverse
import Catlin.Cited.PolyIdentity
import Catlin.Cited.RegularValue

/-!
# Catlin.DF78.W3b.GraphData

Generic graph data `(s, t)` on `ℂᴺ = ℝ²ᴺ` (`N ≥ 2`, `d = N - 1`), the real-analytic submanifold
`M = {w : s(w) = 0}`, the `(1,0)` frame fields `E₁, …, E_d, E₀`, and the coefficient functions
`λ_j = ∂∂̄s_j(E₀, Ē₀)` and `μ_{jb} = ∂∂̄s_j(E₀, Ē_b)` (Diederich–Fornæss 1978, blueprint
Definition 9.9).

Index convention:
* Blueprint coordinates `w₁, …, w_N` on `ℂᴺ` are indexed by `0, …, N - 1` in `Fin N`.
* Blueprint indices `1 ≤ j, a, b ≤ d` (`d = N - 1`) are indexed by `0, …, N - 2` in `Fin (N - 1)`,
  embedded into `Fin N` via `Fin.castLE (Nat.sub_le N 1)`; the last coordinate `w_N` has index
  `⟨N - 1, _⟩ : Fin N`.
* Blueprint indices `1 ≤ k ≤ N + 1` for `t = (t₁, …, t_{N+1})` are indexed by `Fin (N + 1)`.

Junk values: `GraphData N` carries the explicit field `two_le : 2 ≤ N`, so `GraphData 0` and
`GraphData 1` are empty (`IsEmpty`). The standalone auxiliary constructors `graphMatrixU`,
`graphFieldE`, and `graphFieldE0` are total for all `N : ℕ` (for `N = 0`, `graphFieldE0 s = 0`;
for `N = 1`, `Fin 0` is empty and `graphFieldE0 s` is the coordinate field `∂_{w_1}`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.DF78

/-! ### Real polynomials on `ℂᴺ` and polynomial maps `ℝᵈ × ℝᵐ → ℂᴺ` -/

/-- A real-valued function `f : Cn N → ℝ` is a real polynomial on `ℂᴺ = ℝ²ᴺ` if `cplx f` is the
polynomial function `Poly.toFn p` of some `p : Poly (Fin N)` (equivalently, `f` is given by a
formal real polynomial in `(Re w_a, Im w_a)`; see `isRealPoly_iff_mvPoly`). -/
def IsRealPoly {N : ℕ} (f : Cn N → ℝ) : Prop :=
  ∃ p : Poly (Fin N), cplx f = Poly.toFn p

/-- A map `Ψ : (Fin d → ℝ) × (Fin m → ℝ) → Cn N` is a polynomial map `ℝᵈ × ℝᵐ → ℝ²ᴺ` if for each
coordinate `a : Fin N`, both `Re (Ψ · a)` and `Im (Ψ · a)` are given by formal real polynomials in
`MvPolynomial (Fin d ⊕ Fin m) ℝ`. -/
def IsRealPolyMap {d m N : ℕ} (Ψ : (Fin d → ℝ) × (Fin m → ℝ) → Cn N) : Prop :=
  ∀ a : Fin N,
    (∃ pRe : MvPolynomial (Fin d ⊕ Fin m) ℝ,
      ∀ y : (Fin d → ℝ) × (Fin m → ℝ),
        (Ψ y a).re = MvPolynomial.eval (Sum.elim y.1 y.2) pRe) ∧
    (∃ pIm : MvPolynomial (Fin d ⊕ Fin m) ℝ,
      ∀ y : (Fin d → ℝ) × (Fin m → ℝ),
        (Ψ y a).im = MvPolynomial.eval (Sum.elim y.1 y.2) pIm)

section RealPolyAPI

variable {N : ℕ}

theorem IsRealPoly.const (c : ℝ) : IsRealPoly (fun _ : Cn N => c) := by
  refine ⟨MvPolynomial.C (c : ℂ), ?_⟩
  funext w
  simp [Poly.toFn]

theorem IsRealPoly.zero : IsRealPoly (0 : Cn N → ℝ) :=
  IsRealPoly.const 0

theorem IsRealPoly.add {f g : Cn N → ℝ} (hf : IsRealPoly f) (hg : IsRealPoly g) :
    IsRealPoly (fun w => f w + g w) := by
  rcases hf with ⟨p, hp⟩
  rcases hg with ⟨q, hq⟩
  refine ⟨p + q, ?_⟩
  funext w
  have hpw := congrFun hp w
  have hqw := congrFun hq w
  simp only [cplx] at hpw hqw ⊢
  rw [Complex.ofReal_add, hpw, hqw]
  simp [Poly.toFn]

theorem IsRealPoly.neg {f : Cn N → ℝ} (hf : IsRealPoly f) :
    IsRealPoly (fun w => -f w) := by
  rcases hf with ⟨p, hp⟩
  refine ⟨-p, ?_⟩
  funext w
  have hpw := congrFun hp w
  simp only [cplx] at hpw ⊢
  rw [Complex.ofReal_neg, hpw]
  simp [Poly.toFn, Poly.zeval]

theorem IsRealPoly.sub {f g : Cn N → ℝ} (hf : IsRealPoly f) (hg : IsRealPoly g) :
    IsRealPoly (fun w => f w - g w) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsRealPoly.mul {f g : Cn N → ℝ} (hf : IsRealPoly f) (hg : IsRealPoly g) :
    IsRealPoly (fun w => f w * g w) := by
  rcases hf with ⟨p, hp⟩
  rcases hg with ⟨q, hq⟩
  refine ⟨p * q, ?_⟩
  funext w
  have hpw := congrFun hp w
  have hqw := congrFun hq w
  simp only [cplx] at hpw hqw ⊢
  rw [Complex.ofReal_mul, hpw, hqw]
  simp [Poly.toFn]

theorem IsRealPoly.smul (c : ℝ) {f : Cn N → ℝ} (hf : IsRealPoly f) :
    IsRealPoly (fun w => c * f w) :=
  (IsRealPoly.const c).mul hf

theorem isRealPoly_re (a : Fin N) : IsRealPoly (fun w : Cn N => (w a).re) := by
  refine ⟨MvPolynomial.C (1 / 2 : ℂ) * (Poly.z a + Poly.zbar a), ?_⟩
  funext w
  simp only [cplx, Poly.toFn, Poly.zeval_mul, Poly.zeval_C, Poly.zeval_add, Poly.zeval_z,
    Poly.zeval_zbar]
  apply Complex.ext
  · simp; ring
  · simp

theorem isRealPoly_im (a : Fin N) : IsRealPoly (fun w : Cn N => (w a).im) := by
  refine ⟨MvPolynomial.C ((1 : ℂ) / (2 * Complex.I)) * (Poly.z a - Poly.zbar a), ?_⟩
  funext w
  have hsub : Poly.zeval (Poly.z a - Poly.zbar a : Poly (Fin N)) (fun j => w j) =
      w a - conj (w a) := by
    simp [Poly.zeval, Poly.z, Poly.zbar]
  have hcoeff : (1 : ℂ) / (2 * Complex.I) = -(Complex.I / 2) := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    calc
      (1 : ℂ) = -(Complex.I * Complex.I) := by simp
      _ = -(Complex.I / 2) * (2 * Complex.I) := by ring
  simp only [cplx, Poly.toFn, Poly.zeval_mul, Poly.zeval_C, hsub, hcoeff]
  apply Complex.ext
  · simp; ring
  · simp

/-- Every real polynomial on `ℂᴺ` is `C^k` (in particular `C^∞`) over `ℝ`. -/
theorem IsRealPoly.contDiff {k : WithTop ℕ∞} {f : Cn N → ℝ} (hf : IsRealPoly f) :
    ContDiff ℝ k f := by
  rcases hf with ⟨p, hp⟩
  have hcplx : ContDiff ℝ k (cplx f) := by
    rw [hp]
    exact Catlin.Cited.contDiff_polyToFn p
  have hre : f = Complex.reCLM ∘ cplx f := rfl
  rw [hre]
  exact Complex.reCLM.contDiff.comp hcplx

/-- Equivalence between `IsRealPoly f` (`cplx f = Poly.toFn p`) and representation by a formal
real polynomial `MvPolynomial (Fin N ⊕ Fin N) ℝ` in `(Re w_a, Im w_a)`. -/
theorem isRealPoly_iff_mvPoly (f : Cn N → ℝ) :
    IsRealPoly f ↔
      ∃ p : MvPolynomial (Fin N ⊕ Fin N) ℝ,
        ∀ w : Cn N, f w = MvPolynomial.eval (Sum.elim (fun a => (w a).re) (fun a => (w a).im)) p := by
  constructor
  · rintro ⟨q, hq⟩
    let substXY : (Fin N ⊕ Fin N) → MvPolynomial (Fin N ⊕ Fin N) ℂ :=
      Sum.elim
        (fun a => MvPolynomial.X (Sum.inl a) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr a))
        (fun a => MvPolynomial.X (Sum.inl a) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr a))
    let rC : MvPolynomial (Fin N ⊕ Fin N) ℂ := MvPolynomial.aeval substXY q
    let realCoords : Cn N → (Fin N ⊕ Fin N) → ℝ :=
      fun w => Sum.elim (fun a => (w a).re) (fun a => (w a).im)
    have hrC : ∀ w : Cn N,
        MvPolynomial.eval (fun s => (realCoords w s : ℂ)) rC = Poly.toFn q w := by
      intro w
      let xyC : Fin N ⊕ Fin N → ℂ := fun s => (realCoords w s : ℂ)
      change MvPolynomial.eval xyC (MvPolynomial.aeval substXY q) =
        MvPolynomial.eval (Sum.elim (fun j => w j) (fun j => conj (w j))) q
      have hcomp : (MvPolynomial.eval xyC).comp (MvPolynomial.aeval substXY).toRingHom =
          MvPolynomial.eval (Sum.elim (fun j => w j) (fun j => conj (w j))) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro s
          cases s with
          | inl a =>
              simp only [RingHom.coe_comp, Function.comp_apply, substXY, Sum.elim_inl,
                MvPolynomial.eval_X, xyC, realCoords]
              apply Complex.ext <;> simp
          | inr a =>
              simp only [RingHom.coe_comp, Function.comp_apply, substXY, Sum.elim_inr,
                MvPolynomial.eval_X, xyC, realCoords]
              apply Complex.ext <;> simp
      exact RingHom.congr_fun hcomp q
    classical
    let p : MvPolynomial (Fin N ⊕ Fin N) ℝ :=
      ∑ d ∈ rC.support, MvPolynomial.monomial d (rC.coeff d).re
    refine ⟨p, fun w => ?_⟩
    have hfw : (f w : ℂ) = MvPolynomial.eval (fun s => (realCoords w s : ℂ)) rC := by
      rw [hrC w]
      exact congrFun hq w
    have hre_eq : f w = (MvPolynomial.eval (fun s => (realCoords w s : ℂ)) rC).re := by
      simpa using congrArg Complex.re hfw
    change f w = MvPolynomial.eval (realCoords w) p
    rw [hre_eq, rC.as_sum]
    simp only [p, map_sum, MvPolynomial.eval_monomial, Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprod : (d.prod fun n e => (realCoords w n : ℂ) ^ e) =
        ((d.prod fun n e => realCoords w n ^ e : ℝ) : ℂ) := by
      simp [Finsupp.prod]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · rintro ⟨p, hp⟩
    have hind : ∀ r : MvPolynomial (Fin N ⊕ Fin N) ℝ,
        IsRealPoly (fun w : Cn N =>
          MvPolynomial.eval (Sum.elim (fun a => (w a).re) (fun a => (w a).im)) r) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
          simpa using (IsRealPoly.const (N := N) c)
      | add r₁ r₂ hr₁ hr₂ =>
          simpa [map_add] using hr₁.add hr₂
      | mul_X r₁ s hr₁ =>
          cases s with
          | inl a =>
              simpa [map_mul] using hr₁.mul (isRealPoly_re a)
          | inr a =>
              simpa [map_mul] using hr₁.mul (isRealPoly_im a)
    have hfeq : f = fun w : Cn N =>
        MvPolynomial.eval (Sum.elim (fun a => (w a).re) (fun a => (w a).im)) p :=
      funext hp
    rw [hfeq]
    exact hind p

theorem contDiff_mvPoly_prod {d m : ℕ} {k : WithTop ℕ∞}
    (p : MvPolynomial (Fin d ⊕ Fin m) ℝ) :
    ContDiff ℝ k (fun y : (Fin d → ℝ) × (Fin m → ℝ) => MvPolynomial.eval (Sum.elim y.1 y.2) p) := by
  have hvar : ∀ s : Fin d ⊕ Fin m,
      ContDiff ℝ k (fun y : (Fin d → ℝ) × (Fin m → ℝ) => Sum.elim y.1 y.2 s) := by
    intro s
    cases s with
    | inl j => exact (contDiff_apply ℝ ℝ j).comp contDiff_fst
    | inr l => exact (contDiff_apply ℝ ℝ l).comp contDiff_snd
  induction p using MvPolynomial.induction_on with
  | C c =>
      simpa using (contDiff_const : ContDiff ℝ k fun _ : (Fin d → ℝ) × (Fin m → ℝ) => c)
  | add p₁ p₂ hp₁ hp₂ =>
      have : (fun y : (Fin d → ℝ) × (Fin m → ℝ) =>
          MvPolynomial.eval (Sum.elim y.1 y.2) (p₁ + p₂)) =
          fun y => MvPolynomial.eval (Sum.elim y.1 y.2) p₁ +
            MvPolynomial.eval (Sum.elim y.1 y.2) p₂ := by
        funext y; simp
      rw [this]
      exact hp₁.add hp₂
  | mul_X q s hq =>
      have : (fun y : (Fin d → ℝ) × (Fin m → ℝ) =>
          MvPolynomial.eval (Sum.elim y.1 y.2) (q * MvPolynomial.X s)) =
          fun y => MvPolynomial.eval (Sum.elim y.1 y.2) q * Sum.elim y.1 y.2 s := by
        funext y; simp
      rw [this]
      exact hq.mul (hvar s)

/-- Every polynomial map `Ψ : ℝᵈ × ℝᵐ → ℂᴺ` (`IsRealPolyMap Ψ`) is `C^k` (hence `C^∞`) over `ℝ`. -/
theorem IsRealPolyMap.contDiff {d m : ℕ} {k : WithTop ℕ∞}
    {Ψ : (Fin d → ℝ) × (Fin m → ℝ) → Cn N} (hΨ : IsRealPolyMap Ψ) :
    ContDiff ℝ k Ψ := by
  rw [show ContDiff ℝ k Ψ ↔ ∀ a : Fin N, ContDiff ℝ k (fun y => (Ψ y).ofLp a) from
    contDiff_piLp (𝕜 := ℝ) 2]
  intro a
  rcases hΨ a with ⟨⟨pRe, hpRe⟩, ⟨pIm, hpIm⟩⟩
  have hre : ContDiff ℝ k (fun y => (Ψ y a).re) := by
    rw [show (fun y => (Ψ y a).re) = fun y => MvPolynomial.eval (Sum.elim y.1 y.2) pRe from
      funext hpRe]
    exact contDiff_mvPoly_prod pRe
  have him : ContDiff ℝ k (fun y => (Ψ y a).im) := by
    rw [show (fun y => (Ψ y a).im) = fun y => MvPolynomial.eval (Sum.elim y.1 y.2) pIm from
      funext hpIm]
    exact contDiff_mvPoly_prod pIm
  have hcoord : (fun y => (Ψ y).ofLp a) =
      fun y => Complex.ofRealCLM (Ψ y a).re + Complex.I • Complex.ofRealCLM (Ψ y a).im := by
    funext y
    change Ψ y a = ((Ψ y a).re : ℂ) + Complex.I * ((Ψ y a).im : ℂ)
    apply Complex.ext <;> simp
  rw [hcoord]
  exact (Complex.ofRealCLM.contDiff.comp hre).add
    ((Complex.ofRealCLM.contDiff.comp him).const_smul Complex.I)

/-- Composition of a real polynomial `ψ : Cn N → ℝ` with a polynomial map
`Ψ : ℝᵈ × ℝᵐ → Cn N` is represented by a formal real polynomial `MvPolynomial (Fin d ⊕ Fin m) ℝ`. -/
theorem IsRealPoly.comp_isRealPolyMap {d m : ℕ} {ψ : Cn N → ℝ} (hψ : IsRealPoly ψ)
    {Ψ : (Fin d → ℝ) × (Fin m → ℝ) → Cn N} (hΨ : IsRealPolyMap Ψ) :
    ∃ Q : MvPolynomial (Fin d ⊕ Fin m) ℝ,
      ∀ y : (Fin d → ℝ) × (Fin m → ℝ),
        ψ (Ψ y) = MvPolynomial.eval (Sum.elim y.1 y.2) Q := by
  obtain ⟨P, hP⟩ := (isRealPoly_iff_mvPoly ψ).mp hψ
  choose pRe hpRe using fun a : Fin N => (hΨ a).1
  choose pIm hpIm using fun a : Fin N => (hΨ a).2
  let Q : MvPolynomial (Fin d ⊕ Fin m) ℝ := MvPolynomial.aeval (Sum.elim pRe pIm) P
  refine ⟨Q, fun y => ?_⟩
  rw [hP (Ψ y)]
  have hcomp : (MvPolynomial.eval (Sum.elim y.1 y.2)).comp
      (MvPolynomial.aeval (Sum.elim pRe pIm)).toRingHom =
      MvPolynomial.eval (Sum.elim (fun a => (Ψ y a).re) (fun a => (Ψ y a).im)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro s
      cases s with
      | inl a => simp [hpRe a y]
      | inr a => simp [hpIm a y]
  exact (RingHom.congr_fun hcomp P).symm

end RealPolyAPI

/-! ### Standalone matrix `U(w)` and `(1,0)` fields `E_b`, `E₀` built from `s` -/

/-- The `d × d` (`d = N - 1`) complex Jacobian block
`U(w) = (∂s_j / ∂w_a(w))_{1 ≤ j, a ≤ d}` associated with `s : Fin (N - 1) → Cn N → ℝ`. -/
noncomputable def graphMatrixU {N : ℕ} (s : Fin (N - 1) → Cn N → ℝ) (w : Cn N) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
  Matrix.of fun j a => dz (a.castLE (Nat.sub_le N 1)) (cplx (s j)) w

@[simp] theorem graphMatrixU_apply {N : ℕ} (s : Fin (N - 1) → Cn N → ℝ) (w : Cn N)
    (j a : Fin (N - 1)) :
    graphMatrixU s w j a = dz (a.castLE (Nat.sub_le N 1)) (cplx (s j)) w :=
  rfl

/-- The `(1,0)` vector fields `E_b = ∑_{a=1}^d (U(w)⁻¹)_{ab} ∂_{w_a}` (`1 ≤ b ≤ d = N - 1`). -/
noncomputable def graphFieldE {N : ℕ} (s : Fin (N - 1) → Cn N → ℝ) (b : Fin (N - 1)) :
    VField N :=
  fun w => ∑ a : Fin (N - 1), ((graphMatrixU s w)⁻¹ a b) • Cn.e (a.castLE (Nat.sub_le N 1))

/-- The `(1,0)` vector field `E₀ = ∂_{w_N} - ∑_{b=1}^d (∂s_b / ∂w_N) E_b` (`0` if `N = 0`). -/
noncomputable def graphFieldE0 {N : ℕ} (s : Fin (N - 1) → Cn N → ℝ) : VField N :=
  if hN : 0 < N then
    fun w =>
      Cn.e ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ -
        ∑ b : Fin (N - 1), dz ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ (cplx (s b)) w • graphFieldE s b w
  else 0

/-! ### Main structure: Generic graph data -/

/-- [df78:def:graph-data] Generic graph data `(s, t)` on `ℂᴺ = ℝ²ᴺ` (`N ≥ 2`, `d = N - 1`):
real polynomials `s₁, …, s_d` and `t₁, …, t_{N+1}` on `ℂᴺ` such that (G1) `Θ = (s, t)` is a
bijection `ℝ²ᴺ → ℝᵈ × ℝᴺ⁺¹` with polynomial inverse, (G2) `U(w) = (∂s_j / ∂w_a(w))_{1 ≤ j, a ≤ d}`
is invertible for every `w ∈ ℂᴺ`, and (G3) `Θ(0) = (0, 0)`. -/
structure GraphData (N : ℕ) where
  /-- Dimension bound `N ≥ 2` (so `d = N - 1 ≥ 1`). -/
  two_le : 2 ≤ N
  /-- Defining real polynomials `s₁, …, s_d` (`d = N - 1`) on `ℂᴺ`. -/
  s : Fin (N - 1) → Cn N → ℝ
  /-- Complementary real coordinate polynomials `t₁, …, t_{N+1}` on `ℂᴺ`. -/
  t : Fin (N + 1) → Cn N → ℝ
  /-- Each `s_j` is a real polynomial on `ℂᴺ = ℝ²ᴺ`. -/
  s_poly : ∀ j : Fin (N - 1), IsRealPoly (s j)
  /-- Each `t_k` is a real polynomial on `ℂᴺ = ℝ²ᴺ`. -/
  t_poly : ∀ k : Fin (N + 1), IsRealPoly (t k)
  /-- `(G1)`: `Θ = (s, t) : ℝ²ᴺ → ℝᵈ × ℝᴺ⁺¹` is bijective and its inverse is a polynomial map. -/
  g1 : ∃ Ψ : (Fin (N - 1) → ℝ) × (Fin (N + 1) → ℝ) → Cn N,
    IsRealPolyMap Ψ ∧
    (∀ w : Cn N, Ψ (fun j => s j w, fun k => t k w) = w) ∧
    (∀ y : (Fin (N - 1) → ℝ) × (Fin (N + 1) → ℝ),
      (fun j => s j (Ψ y), fun k => t k (Ψ y)) = y)
  /-- `(G2)`: the `d × d` matrix `U(w) = (∂s_j / ∂w_a(w))_{1 ≤ j, a ≤ d}` is invertible for every `w ∈ ℂᴺ`. -/
  g2 : ∀ w : Cn N, IsUnit (graphMatrixU s w)
  /-- `(G3)` first component: `s(0) = 0`. -/
  s_zero : ∀ j : Fin (N - 1), s j 0 = 0
  /-- `(G3)` second component: `t(0) = 0`. -/
  t_zero : ∀ k : Fin (N + 1), t k 0 = 0

namespace GraphData

variable {N : ℕ} (G : GraphData N)

theorem pos_N (G : GraphData N) : 0 < N :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) G.two_le

theorem pos_d (G : GraphData N) : 0 < N - 1 := by
  have := G.two_le
  omega

/-- Index `⟨N - 1, _⟩ : Fin N` of the last complex coordinate `w_N`. -/
def lastIdx (G : GraphData N) : Fin N :=
  ⟨N - 1, Nat.sub_lt G.pos_N Nat.one_pos⟩

@[simp] theorem lastIdx_val (G : GraphData N) : G.lastIdx.val = N - 1 := rfl

theorem castLE_ne_lastIdx (G : GraphData N) (a : Fin (N - 1)) :
    a.castLE (Nat.sub_le N 1) ≠ G.lastIdx := by
  intro h
  have hval := congrArg Fin.val h
  exact a.isLt.ne hval

/-- Tuple `s(w) ∈ ℝᵈ` (`d = N - 1`). -/
def sVec (w : Cn N) : Fin (N - 1) → ℝ :=
  fun j => G.s j w

/-- Tuple `t(w) ∈ ℝᴺ⁺¹`. -/
def tVec (w : Cn N) : Fin (N + 1) → ℝ :=
  fun k => G.t k w

/-- Global polynomial coordinate map `Θ = (s, t) : ℂᴺ → ℝᵈ × ℝᴺ⁺¹`. -/
def theta (w : Cn N) : (Fin (N - 1) → ℝ) × (Fin (N + 1) → ℝ) :=
  (G.sVec w, G.tVec w)

@[simp] theorem theta_fst (w : Cn N) : (G.theta w).1 = G.sVec w := rfl
@[simp] theorem theta_snd (w : Cn N) : (G.theta w).2 = G.tVec w := rfl

/-- `(G3)`: `Θ(0) = (0, 0)`. -/
@[simp] theorem theta_zero : G.theta 0 = (0, 0) := by
  ext j
  · exact G.s_zero j
  · exact G.t_zero j

/-- The polynomial inverse `Θ⁻¹ : ℝᵈ × ℝᴺ⁺¹ → ℂᴺ` given by `(G1)`. -/
noncomputable def thetaInv : (Fin (N - 1) → ℝ) × (Fin (N + 1) → ℝ) → Cn N :=
  G.g1.choose

theorem thetaInv_poly : IsRealPolyMap G.thetaInv :=
  G.g1.choose_spec.1

@[simp] theorem thetaInv_theta (w : Cn N) : G.thetaInv (G.theta w) = w :=
  G.g1.choose_spec.2.1 w

@[simp] theorem theta_thetaInv (y : (Fin (N - 1) → ℝ) × (Fin (N + 1) → ℝ)) :
    G.theta (G.thetaInv y) = y :=
  G.g1.choose_spec.2.2 y

@[simp] theorem s_thetaInv (u : Fin (N - 1) → ℝ) (v : Fin (N + 1) → ℝ) (j : Fin (N - 1)) :
    G.s j (G.thetaInv (u, v)) = u j := by
  have h := congrArg Prod.fst (G.theta_thetaInv (u, v))
  exact congrFun h j

@[simp] theorem t_thetaInv (u : Fin (N - 1) → ℝ) (v : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    G.t k (G.thetaInv (u, v)) = v k := by
  have h := congrArg Prod.snd (G.theta_thetaInv (u, v))
  exact congrFun h k

theorem theta_bijective : Function.Bijective G.theta :=
  ⟨Function.LeftInverse.injective G.thetaInv_theta,
    Function.RightInverse.surjective G.theta_thetaInv⟩

@[simp] theorem thetaInv_zero : G.thetaInv (0, 0) = 0 := by
  rw [← G.theta_zero, G.thetaInv_theta]

/-- Uniqueness of the inverse: any right inverse `Ψ` of `G.theta` equals `G.thetaInv`. -/
theorem thetaInv_eq_of_rightInverse
    {Ψ : (Fin (N - 1) → ℝ) × (Fin (N + 1) → ℝ) → Cn N}
    (hΨ : ∀ y, G.theta (Ψ y) = y) :
    G.thetaInv = Ψ := by
  funext y
  apply G.theta_bijective.1
  rw [G.theta_thetaInv, hΨ]

theorem contDiff_s {k : WithTop ℕ∞} (j : Fin (N - 1)) : ContDiff ℝ k (G.s j) :=
  (G.s_poly j).contDiff

theorem contDiff_t {k : WithTop ℕ∞} (l : Fin (N + 1)) : ContDiff ℝ k (G.t l) :=
  (G.t_poly l).contDiff

theorem contDiff_theta {k : WithTop ℕ∞} : ContDiff ℝ k G.theta :=
  (contDiff_pi.mpr fun j => G.contDiff_s j).prodMk (contDiff_pi.mpr fun l => G.contDiff_t l)

theorem contDiff_thetaInv {k : WithTop ℕ∞} : ContDiff ℝ k G.thetaInv :=
  G.thetaInv_poly.contDiff

/-- The submanifold `M = {w ∈ ℂᴺ : s(w) = 0}` defined by generic graph data. -/
def M : Set (Cn N) :=
  {w : Cn N | ∀ j : Fin (N - 1), G.s j w = 0}

theorem mem_M_iff (w : Cn N) : w ∈ G.M ↔ ∀ j : Fin (N - 1), G.s j w = 0 :=
  Iff.rfl

theorem zero_mem_M : (0 : Cn N) ∈ G.M :=
  fun j => G.s_zero j

/-- `M` is the image of `ℝᴺ⁺¹` under `v ↦ Θ⁻¹(0, v)`. -/
theorem mem_M_iff_exists_thetaInv (w : Cn N) :
    w ∈ G.M ↔ ∃ v : Fin (N + 1) → ℝ, G.thetaInv (0, v) = w := by
  constructor
  · intro hw
    refine ⟨G.tVec w, ?_⟩
    have hs0 : G.sVec w = 0 := funext hw
    calc
      G.thetaInv (0, G.tVec w) = G.thetaInv (G.sVec w, G.tVec w) := by rw [hs0]
      _ = G.thetaInv (G.theta w) := rfl
      _ = w := G.thetaInv_theta w
  · rintro ⟨v, rfl⟩ j
    exact G.s_thetaInv 0 v j

/-! ### The matrix `U(w)`, the `(1,0)` frame `E_b, E₀`, and the functions `λ_j, μ_{jb}` -/

/-- The invertible `d × d` matrix `U(w) = (∂s_j / ∂w_a(w))_{1 ≤ j, a ≤ d}`. -/
noncomputable def U (w : Cn N) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
  graphMatrixU G.s w

@[simp] theorem U_apply (w : Cn N) (j a : Fin (N - 1)) :
    G.U w j a = dz (a.castLE (Nat.sub_le N 1)) (cplx (G.s j)) w :=
  rfl

theorem isUnit_U (w : Cn N) : IsUnit (G.U w) :=
  G.g2 w

theorem det_U_ne_zero (w : Cn N) : (G.U w).det ≠ 0 :=
  (Catlin.Cited.matrix_isUnit_iff_det_ne_zero (G.U w)).mp (G.isUnit_U w)

/-- The `(1,0)` fields `E_b = ∑_{a=1}^d (U(w)⁻¹)_{ab} ∂_{w_a}` (`1 ≤ b ≤ d = N - 1`). -/
noncomputable def E (b : Fin (N - 1)) : VField N :=
  graphFieldE G.s b

/-- The `(1,0)` field `E₀ = ∂_{w_N} - ∑_{b=1}^d (∂s_b / ∂w_N) E_b`. -/
noncomputable def E0 : VField N :=
  graphFieldE0 G.s

theorem E_apply (b : Fin (N - 1)) (w : Cn N) :
    G.E b w = ∑ a : Fin (N - 1), ((G.U w)⁻¹ a b) • Cn.e (a.castLE (Nat.sub_le N 1)) :=
  rfl

theorem E0_apply (w : Cn N) :
    G.E0 w =
      Cn.e G.lastIdx - ∑ b : Fin (N - 1), dz G.lastIdx (cplx (G.s b)) w • G.E b w := by
  simp [E0, graphFieldE0, G.pos_N, lastIdx, E]

/-- Combined `N`-tuple `(E₀, E₁, …, E_d)` indexed by `Option (Fin (N - 1))` (`none` carries `E₀`
and `some b` carries `E_b`). -/
noncomputable def frameByOption : Option (Fin (N - 1)) → VField N
  | none => G.E0
  | some b => G.E b

/-- The real functions `λ_j = ∂∂̄s_j(E₀, Ē₀)` (`1 ≤ j ≤ d`), taking values in `ℝ`
(see `coe_lam` for `(G.lam j w : ℂ) = leviAt (cplx (G.s j)) w (G.E0 w) (G.E0 w)`). -/
noncomputable def lam (j : Fin (N - 1)) (w : Cn N) : ℝ :=
  (leviAt (cplx (G.s j)) w (G.E0 w) (G.E0 w)).re

/-- Vector `λ(w) ∈ ℝᵈ` with components `λ_j(w)`. -/
noncomputable def lamVec (w : Cn N) : Fin (N - 1) → ℝ :=
  fun j => G.lam j w

/-- The complex functions `μ_{jb} = ∂∂̄s_j(E₀, Ē_b)` (`1 ≤ j, b ≤ d`). -/
noncomputable def mu (j b : Fin (N - 1)) (w : Cn N) : ℂ :=
  leviAt (cplx (G.s j)) w (G.E0 w) (G.E b w)

/-- Reality of `∂∂̄s_j(E₀, Ē₀)`: `(G.lam j w : ℂ)` equals the full complex Hessian value
`leviAt (cplx (G.s j)) w (G.E0 w) (G.E0 w)`. -/
theorem coe_lam (j : Fin (N - 1)) (w : Cn N) :
    (G.lam j w : ℂ) = leviAt (cplx (G.s j)) w (G.E0 w) (G.E0 w) := by
  have hH : (complexHessian (G.s j) w).IsHermitian :=
    complexHessian_isHermitian ((G.contDiff_s (k := 2) j).contDiffAt)
  have him : (leviAt (cplx (G.s j)) w (G.E0 w) (G.E0 w)).im = 0 := by
    rw [leviAt_eq_dotProduct_complexHessian]
    exact isHermitian_dotProduct_mulVec_im_zero hH.transpose fun a => G.E0 w a
  apply Complex.ext
  · rfl
  · simp [him]

private theorem cn_sum_apply {ι : Type*} (S : Finset ι) (f : ι → Cn N) (k : Fin N) :
    (∑ i ∈ S, f i) k = ∑ i ∈ S, f i k := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

/-- Coordinate of `E_b(w)` along `a < N - 1` is `(U(w)⁻¹)_{ab}`. -/
theorem E_coord_castLE (b a : Fin (N - 1)) (w : Cn N) :
    G.E b w (a.castLE (Nat.sub_le N 1)) = (G.U w)⁻¹ a b := by
  rw [E_apply, cn_sum_apply, Finset.sum_eq_single a]
  · simp
  · intro c _ hca
    have hne : a.castLE (Nat.sub_le N 1) ≠ c.castLE (Nat.sub_le N 1) :=
      fun heq => hca (Fin.castLE_injective (Nat.sub_le N 1) heq).symm
    simp [hne]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- Coordinate of `E_b(w)` along `w_N` (`lastIdx`) is `0`. -/
@[simp] theorem E_coord_lastIdx (b : Fin (N - 1)) (w : Cn N) :
    G.E b w G.lastIdx = 0 := by
  rw [E_apply, cn_sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [(G.castLE_ne_lastIdx a).symm]

/-- Coordinate of `E₀(w)` along `w_N` (`lastIdx`) is `1`. -/
@[simp] theorem E0_coord_lastIdx (w : Cn N) :
    G.E0 w G.lastIdx = 1 := by
  rw [E0_apply]
  simp only [PiLp.sub_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul, Cn.e_apply, ↓reduceIte,
    G.E_coord_lastIdx, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Dual pairing `∂s_j(w)(E_b(w)) = δ_{jb}` on all of `ℂᴺ`. -/
theorem dAt_s_E (j b : Fin (N - 1)) (w : Cn N) :
    dAt (cplx (G.s j)) w (G.E b w) = if j = b then 1 else 0 := by
  rw [dAt_eq_dzDir, E_apply]
  have hlin : ∀ (S : Finset (Fin (N - 1))),
      dzDir (∑ a ∈ S, ((G.U w)⁻¹ a b) • Cn.e (a.castLE (Nat.sub_le N 1))) (cplx (G.s j)) w =
        ∑ a ∈ S, G.U w j a * (G.U w)⁻¹ a b := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [dzDir]
    | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, dzDir_add_dir, dzDir_smul_dir, ih, U_apply,
          dz, mul_comm]
  rw [hlin Finset.univ]
  have hmul : ∑ a : Fin (N - 1), G.U w j a * (G.U w)⁻¹ a b = (G.U w * (G.U w)⁻¹) j b := by
    simp [Matrix.mul_apply]
  have hdet : IsUnit (G.U w).det := (Matrix.isUnit_iff_isUnit_det (G.U w)).mp (G.isUnit_U w)
  rw [hmul, Matrix.mul_nonsing_inv (G.U w) hdet, Matrix.one_apply]

/-- `∂s_j(w)(E₀(w)) = 0` on all of `ℂᴺ`. -/
theorem dAt_s_E0 (j : Fin (N - 1)) (w : Cn N) :
    dAt (cplx (G.s j)) w (G.E0 w) = 0 := by
  rw [dAt_eq_dzDir, E0_apply]
  have hsub : Cn.e G.lastIdx - ∑ b : Fin (N - 1), dz G.lastIdx (cplx (G.s b)) w • G.E b w =
      Cn.e G.lastIdx + (-1 : ℂ) • ∑ b : Fin (N - 1), dz G.lastIdx (cplx (G.s b)) w • G.E b w := by
    simp [sub_eq_add_neg]
  rw [hsub, dzDir_add_dir, dzDir_smul_dir]
  have hlin : ∀ S : Finset (Fin (N - 1)),
      dzDir (∑ b ∈ S, dz G.lastIdx (cplx (G.s b)) w • G.E b w) (cplx (G.s j)) w =
        ∑ b ∈ S, dz G.lastIdx (cplx (G.s b)) w * dAt (cplx (G.s j)) w (G.E b w) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [dzDir]
    | insert b S hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, dzDir_add_dir, dzDir_smul_dir, ih,
          dAt_eq_dzDir]
  rw [hlin Finset.univ]
  simp only [G.dAt_s_E j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← dz]
  ring

/-- Smoothness (`C^∞`) of every `(1,0)` frame field `E_b` on `ℂᴺ`. -/
theorem contDiffOn_E (b : Fin (N - 1)) :
    ContDiffOn ℝ ∞ (G.E b) Set.univ := by
  have hU_smooth : ∀ j a : Fin (N - 1),
      ContDiffOn ℝ ∞ (fun w : Cn N => G.U w j a) Set.univ := by
    intro j a
    exact (G.contDiff_s j).contDiffOn.cplx.dz isOpen_univ (a.castLE (Nat.sub_le N 1))
  have hinv : ∀ a : Fin (N - 1),
      ContDiffOn ℝ ∞ (fun w : Cn N => (G.U w)⁻¹ a b) Set.univ :=
    fun a => Catlin.Cited.contDiffOn_matrix_inv hU_smooth (fun w _ => G.det_U_ne_zero w) a b
  rw [VField.contDiffOn_iff_coeff]
  intro k
  by_cases hk : k.val < N - 1
  · let a : Fin (N - 1) := ⟨k.val, hk⟩
    have hka : k = a.castLE (Nat.sub_le N 1) := rfl
    have heq : (G.E b).coeff k = fun w => (G.U w)⁻¹ a b := by
      funext w
      rw [VField.coeff_apply, hka, G.E_coord_castLE b a w]
    rw [heq]
    exact hinv a
  · have hklast : k = G.lastIdx := by
      have hklt : k.val < N := k.isLt
      have : k.val = N - 1 := by omega
      exact Fin.ext this
    have heq : (G.E b).coeff k = 0 := by
      funext w
      rw [VField.coeff_apply, hklast, G.E_coord_lastIdx b w]
      rfl
    rw [heq]
    exact contDiffOn_const

/-- Smoothness (`C^∞`) of `E₀` on `ℂᴺ`. -/
theorem contDiffOn_E0 :
    ContDiffOn ℝ ∞ G.E0 Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  have hterm : ∀ b : Fin (N - 1),
      ContDiffOn ℝ ∞ (fun w : Cn N => dz G.lastIdx (cplx (G.s b)) w * G.E b w k) Set.univ := by
    intro b
    have h1 := (G.contDiff_s b).contDiffOn.cplx.dz isOpen_univ G.lastIdx
    have h2 := (VField.contDiffOn_iff_coeff (G.E b) Set.univ).mp (G.contDiffOn_E b) k
    exact h1.mul h2
  have heq : G.E0.coeff k = fun w =>
      (Cn.e G.lastIdx : Cn N) k -
        ∑ b : Fin (N - 1), dz G.lastIdx (cplx (G.s b)) w * G.E b w k := by
    funext w
    change G.E0 w k = _
    rw [G.E0_apply w]
    simp only [PiLp.sub_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [heq]
  exact contDiffOn_const.sub (ContDiffOn.sum fun b _ => hterm b)

/-! ### Submanifold and tangent-space properties of `M = {s = 0}` -/

/-- `(G2)` implies `ℂ`-linear independence of `∂s₁(w), …, ∂s_d(w)` at every `w ∈ ℂᴺ`. -/
theorem linearIndependent_dAt_s (w : Cn N) :
    LinearIndependent ℂ (fun j : Fin (N - 1) => Catlin.Cited.dAtCLM (cplx (G.s j)) w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have hb : (∑ j : Fin (N - 1), c j • Catlin.Cited.dAtCLM (cplx (G.s j)) w) (G.E b w) = 0 := by
    rw [hc]; rfl
  simpa [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, Catlin.Cited.dAtCLM_apply, G.dAt_s_E] using hb

/-- `(G2)` implies `ℝ`-linear independence of `ds₁(w), …, ds_d(w)` at every `w ∈ ℂᴺ`. -/
theorem linearIndependent_fderiv_s (w : Cn N) :
    LinearIndependent ℝ (fun j : Fin (N - 1) => fderiv ℝ (G.s j) w) :=
  Catlin.Cited.linearIndependent_fderiv_of_dAtCLM (G.linearIndependent_dAt_s w)

/-- `M = {w : s(w) = 0}` is an embedded `C^∞` submanifold of `ℂᴺ` of real codimension `d = N - 1`. -/
theorem isEmbeddedSubmanifoldCodim_M :
    Catlin.C84.IsEmbeddedSubmanifoldCodim (N - 1) G.M := by
  intro z _
  refine ⟨Set.univ, G.s, isOpen_univ, Set.mem_univ z,
    fun j => (G.contDiff_s j).contDiffOn,
    fun w _ => G.linearIndependent_fderiv_s w, ?_⟩
  ext w
  simp [M]

theorem isEmbeddedSubmanifold_M :
    Catlin.C84.IsEmbeddedSubmanifold G.M :=
  ⟨N - 1, G.isEmbeddedSubmanifoldCodim_M⟩

/-- At every `w ∈ M`, `T_w M = {X ∈ ℂᴺ : ds_j(w)(X) = 0 ∀ j}` (`realTangent G.M w`). -/
theorem mem_realTangent_M_iff {w : Cn N} (hw : w ∈ G.M) (X : Cn N) :
    X ∈ Catlin.C84.realTangent G.M w ↔ ∀ j : Fin (N - 1), fderiv ℝ (G.s j) w X = 0 := by
  have hM : {z ∈ (Set.univ : Set (Cn N)) | ∀ j : Fin (N - 1), G.s j z = 0} = G.M := by
    ext z; simp [M]
  have hw' : w ∈ {z ∈ (Set.univ : Set (Cn N)) | ∀ j : Fin (N - 1), G.s j z = 0} :=
    ⟨Set.mem_univ w, hw⟩
  have hiff := Catlin.Cited.regularValue_tangent_vanishing (U := Set.univ) isOpen_univ
    (f := G.s) (fun j => (G.contDiff_s j).contDiffOn)
    (fun z _ => G.linearIndependent_fderiv_s z) hw' X
  rw [hM] at hiff
  exact hiff.symm

/-- At every `w ∈ M`, `dim_ℝ T_w M = N + 1`. -/
theorem finrank_realTangent_M {w : Cn N} (hw : w ∈ G.M) :
    Module.finrank ℝ (Catlin.C84.realTangent G.M w) = N + 1 := by
  have hker : Catlin.C84.realTangent G.M w =
      (⨅ j : Fin (N - 1), LinearMap.ker (fderiv ℝ (G.s j) w).toLinearMap : Submodule ℝ (Cn N)) := by
    ext X
    simp [G.mem_realTangent_M_iff hw, Submodule.mem_iInf]
  rw [hker]
  have hcodim := (Catlin.Cited.regularValue_codim (U := Set.univ) (f := G.s)
    (fun z _ => G.linearIndependent_fderiv_s z) (Set.mem_univ w)).2
  have hN := G.two_le
  omega

/-! ### Polynomial expansion `ψ(Θ⁻¹(u, v)) = ∑_{α ∈ S} c_α(v) u^α` in `(s, t)` coordinates -/

/-- By `(G1)`, for every real polynomial `ψ` on `ℂᴺ` there exist a finite multi-index set
`S ⊆ (Fin (N - 1) → ℕ)` and real polynomials `c α : MvPolynomial (Fin (N + 1)) ℝ` such that
`ψ(Θ⁻¹(u, v)) = ∑_{α ∈ S} c_α(v) ∏_j u_j^{α_j}`, and hence
`ψ(w) = ∑_{α ∈ S} c_α(t(w)) ∏_j s_j(w)^{α_j}` on `ℂᴺ`. -/
theorem exists_poly_expansion {ψ : Cn N → ℝ} (hψ : IsRealPoly ψ) :
    ∃ (S : Finset (Fin (N - 1) → ℕ))
      (c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ),
      (∀ (u : Fin (N - 1) → ℝ) (v : Fin (N + 1) → ℝ),
        ψ (G.thetaInv (u, v)) =
          ∑ α ∈ S, MvPolynomial.eval v (c α) * ∏ j : Fin (N - 1), u j ^ α j) ∧
      (∀ w : Cn N,
        ψ w =
          ∑ α ∈ S, MvPolynomial.eval (G.tVec w) (c α) * ∏ j : Fin (N - 1), G.s j w ^ α j) := by
  classical
  obtain ⟨Q, hQ⟩ := hψ.comp_isRealPolyMap G.thetaInv_poly
  let fstExp : ((Fin (N - 1) ⊕ Fin (N + 1)) →₀ ℕ) → (Fin (N - 1) → ℕ) :=
    fun d j => d (Sum.inl j)
  let sndExp : ((Fin (N - 1) ⊕ Fin (N + 1)) →₀ ℕ) → ((Fin (N + 1)) →₀ ℕ) :=
    fun d => Finsupp.equivFunOnFinite.symm fun k => d (Sum.inr k)
  let S : Finset (Fin (N - 1) → ℕ) := Q.support.image fstExp
  let c : (Fin (N - 1) → ℕ) → MvPolynomial (Fin (N + 1)) ℝ := fun α =>
    ∑ d ∈ Q.support with fstExp d = α, MvPolynomial.monomial (sndExp d) (Q.coeff d)
  have key : ∀ (u : Fin (N - 1) → ℝ) (v : Fin (N + 1) → ℝ),
      ψ (G.thetaInv (u, v)) =
        ∑ α ∈ S, MvPolynomial.eval v (c α) * ∏ j : Fin (N - 1), u j ^ α j := by
    intro u v
    rw [hQ (u, v), Q.as_sum, map_sum]
    have hterm : ∀ d ∈ Q.support,
        MvPolynomial.eval (Sum.elim u v) (MvPolynomial.monomial d (Q.coeff d)) =
          MvPolynomial.eval v (MvPolynomial.monomial (sndExp d) (Q.coeff d)) *
            ∏ j : Fin (N - 1), u j ^ fstExp d j := by
      intro d _
      simp only [MvPolynomial.eval_monomial]
      rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type,
        Finsupp.prod_fintype _ _ (by simp)]
      have hsnd : ∀ k : Fin (N + 1), sndExp d k = d (Sum.inr k) := fun _ => rfl
      have hfst : ∀ j : Fin (N - 1), fstExp d j = d (Sum.inl j) := fun _ => rfl
      simp only [hsnd, hfst, Sum.elim_inl, Sum.elim_inr]
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fstExp)
      (fun d hd => Finset.mem_image_of_mem fstExp hd)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [c, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.mp hd).2]
  refine ⟨S, c, key, fun w => ?_⟩
  have hw := key (G.sVec w) (G.tVec w)
  rwa [show (G.sVec w, G.tVec w) = G.theta w from rfl, G.thetaInv_theta w] at hw

end GraphData

end Catlin.DF78
