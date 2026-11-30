import Catlin.Standard.Polynomials.PolyIdentity
import Catlin.Standard.Calculus.Taylor

/-!
# Catlin.Cited.PolyDerivativesZero

Foundational result `found:poly-derivatives-zero` (Chapter W3 Foundations): a real multivariate
polynomial all of whose partial derivatives of all orders vanish at one point is the zero
polynomial, and Taylor's formula around any point is exact for polynomials.

We also provide companion interfaces for:
* Taylor coefficients at `x₀` and at `0`, and correspondence between analytic coordinate partial
  derivatives and formal `MvPolynomial.pderiv`;
* word-ordered and variable-subset (`S ⊆ ι`) partial derivatives over arbitrary finite index types
  `[Fintype ι] [DecidableEq ι]` (directly serving `c84:lem:7.1` Step 9 in `W3a`);
* `EuclideanSpace ℝ (Fin k)` (`Catlin.Standard.Calculus.realPartDeriv`) and `iteratedFDeriv ℝ`
  formulations (re-exporting `Catlin.Standard.Polynomials.PolyIdentity`).
-/

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- Coordinate partial derivative `∂g/∂x_i` of a real-valued function `g : (ι → ℝ) → ℝ` at
`x : ι → ℝ`. -/
noncomputable abbrev realCoordPartial {ι : Type*} [DecidableEq ι] (i : ι)
    (g : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

/-- Iterated multi-index partial derivative `∂^α g = ∂_{x_0}^{α_0} ⋯ ∂_{x_{k-1}}^{α_{k-1}} g`
of `g : (Fin k → ℝ) → ℝ`. -/
noncomputable abbrev realCoordPartDeriv {k : ℕ} (α : Fin k → ℕ)
    (g : (Fin k → ℝ) → ℝ) : (Fin k → ℝ) → ℝ :=
  (_root_.List.finRange k).foldr (fun i h => (realCoordPartial i)^[α i] h) g

section Aux

private noncomputable def shiftMvPoly {ι : Type*} (a : ι → ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i)) p

private theorem shiftMvPoly_C {ι : Type*} (a : ι → ℝ) (c : ℝ) :
    shiftMvPoly a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [shiftMvPoly]

private theorem shiftMvPoly_add {ι : Type*} (a : ι → ℝ) (p q : MvPolynomial ι ℝ) :
    shiftMvPoly a (p + q) = shiftMvPoly a p + shiftMvPoly a q := by
  simp [shiftMvPoly]

private theorem shiftMvPoly_mul {ι : Type*} (a : ι → ℝ) (p q : MvPolynomial ι ℝ) :
    shiftMvPoly a (p * q) = shiftMvPoly a p * shiftMvPoly a q := by
  simp [shiftMvPoly]

private theorem shiftMvPoly_X {ι : Type*} (a : ι → ℝ) (i : ι) :
    shiftMvPoly a (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (a i) := by
  simp [shiftMvPoly]

private theorem eval_shiftMvPoly {ι : Type*} (a x : ι → ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial.eval x (shiftMvPoly a p) = MvPolynomial.eval (x + a) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shiftMvPoly_C]
  | add p q hp hq => simp [shiftMvPoly_add, hp, hq]
  | mul_X q i hq =>
      rw [shiftMvPoly_mul, shiftMvPoly_X, map_mul, hq, map_add, MvPolynomial.eval_X,
        MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, Pi.add_apply]

private theorem shiftMvPoly_neg_cancel {ι : Type*} (a : ι → ℝ) (p : MvPolynomial ι ℝ) :
    shiftMvPoly (-a) (shiftMvPoly a p) = p := by
  let φ : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C ((-a) i))).comp
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i)))
  have hφ : φ = AlgHom.id ℝ (MvPolynomial ι ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [φ, add_assoc]
  exact congrArg (fun ψ : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ => ψ p) hφ

private theorem pderiv_shiftMvPoly {ι : Type*} (a : ι → ℝ) (i : ι) (p : MvPolynomial ι ℝ) :
    MvPolynomial.pderiv i (shiftMvPoly a p) = shiftMvPoly a (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [shiftMvPoly]
  | add p q hp hq => simp [shiftMvPoly_add, hp, hq]
  | mul_X q j hq =>
      rw [shiftMvPoly_mul, shiftMvPoly_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        shiftMvPoly_add, shiftMvPoly_mul, shiftMvPoly_mul, shiftMvPoly_X, hq]
      congr 1
      rw [map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_X]
      by_cases hji : j = i
      · subst hji; simp [shiftMvPoly]
      · simp [Pi.single_eq_of_ne hji, shiftMvPoly]

private theorem iterate_pderiv_shiftMvPoly {ι : Type*} (a : ι → ℝ) (i : ι) (n : ℕ)
    (p : MvPolynomial ι ℝ) :
    ((MvPolynomial.pderiv i)^[n] (shiftMvPoly a p)) =
      shiftMvPoly a ((MvPolynomial.pderiv i)^[n] p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, pderiv_shiftMvPoly, ih, ← Function.iterate_succ_apply]

private theorem foldr_iterate_pderiv_shiftMvPoly {ι : Type*} (a : ι → ℝ) (l : _root_.List ι)
    (α : ι → ℕ) (p : MvPolynomial ι ℝ) :
    l.foldr (fun i q => (MvPolynomial.pderiv i)^[α i] q) (shiftMvPoly a p) =
      shiftMvPoly a (l.foldr (fun i q => (MvPolynomial.pderiv i)^[α i] q) p) := by
  induction l with
  | nil => rfl
  | cons i l' ih =>
      simp only [_root_.List.foldr_cons, ih]
      exact iterate_pderiv_shiftMvPoly a i (α i) _

private theorem foldr_word_pderiv_shiftMvPoly {ι : Type*} (a : ι → ℝ) (L : _root_.List ι)
    (p : MvPolynomial ι ℝ) :
    L.foldr (fun i q => MvPolynomial.pderiv i q) (shiftMvPoly a p) =
      shiftMvPoly a (L.foldr (fun i q => MvPolynomial.pderiv i q) p) := by
  induction L with
  | nil => rfl
  | cons i L' ih =>
      simp only [_root_.List.foldr_cons, ih]
      exact pderiv_shiftMvPoly a i _

private theorem foldr_flatMap_replicate_pderiv {ι : Type*} (l : _root_.List ι) (α : ι → ℕ)
    (p : MvPolynomial ι ℝ) :
    (l.flatMap fun i => _root_.List.replicate (α i) i).foldr
      (fun i q => MvPolynomial.pderiv i q) p =
      l.foldr (fun i q => (MvPolynomial.pderiv i)^[α i] q) p := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
      simp only [_root_.List.flatMap_cons, _root_.List.foldr_append, _root_.List.foldr_cons, ih]
      have hrep : ∀ n (q : MvPolynomial ι ℝ),
          (_root_.List.replicate n a).foldr (fun i r => MvPolynomial.pderiv i r) q =
            ((MvPolynomial.pderiv a)^[n]) q := by
        intro n q
        induction n with
        | zero => rfl
        | succ n ihn => simp [_root_.List.replicate_succ, ihn, Function.iterate_succ_apply']
      exact hrep (α a) _

private theorem pderiv_comm_mvPoly {R σ : Type*} [CommSemiring R] (i j : σ)
    (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  by_cases hij : i = j
  · subst hij; rfl
  · apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
    have h1 : (d + Finsupp.single i 1 : σ →₀ ℕ) j = d j := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    have h2 : (d + Finsupp.single j 1 : σ →₀ ℕ) i = d i := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero]
    have hadd : d + Finsupp.single i 1 + Finsupp.single j 1 =
        d + Finsupp.single j 1 + Finsupp.single i 1 := add_right_comm d _ _
    rw [h1, h2, hadd]
    exact mul_right_comm _ _ _

private theorem foldr_word_pderiv_eq_zero_of_mem {ι : Type*} {L : _root_.List ι} {s : ι}
    (hs : s ∈ L) {p : MvPolynomial ι ℝ} (hp : MvPolynomial.pderiv s p = 0) :
    L.foldr (fun i q => MvPolynomial.pderiv i q) p = 0 := by
  have hcomm : ∀ q : MvPolynomial ι ℝ,
      MvPolynomial.pderiv s q = 0 →
        ∀ j : ι, MvPolynomial.pderiv s (MvPolynomial.pderiv j q) = 0 := by
    intro q hq j
    rw [pderiv_comm_mvPoly, hq, map_zero]
  have hpderiv_preserve : ∀ (M : _root_.List ι) {q : MvPolynomial ι ℝ},
      MvPolynomial.pderiv s q = 0 →
        MvPolynomial.pderiv s (M.foldr (fun i r => MvPolynomial.pderiv i r) q) = 0 := by
    intro M
    induction M with
    | nil => intro q hq; exact hq
    | cons j M' ihM =>
        intro q hq
        simp only [_root_.List.foldr_cons]
        exact hcomm _ (ihM hq) j
  induction L with
  | nil => cases hs
  | cons j L' ih =>
      simp only [_root_.List.foldr_cons]
      by_cases hjs : j = s
      · subst hjs
        exact hpderiv_preserve L' hp
      · have hs' : s ∈ L' := (_root_.List.mem_cons.mp hs).resolve_left (Ne.symm hjs)
        rw [ih hs', map_zero]

private theorem totalDegree_shiftMvPoly_le {ι : Type*} (a : ι → ℝ) (p : MvPolynomial ι ℝ) :
    (shiftMvPoly a p).totalDegree ≤ p.totalDegree := by
  classical
  let f : ι → MvPolynomial ι ℝ := fun i => MvPolynomial.X i + MvPolynomial.C (a i)
  have hf_deg : ∀ i : ι, (f i).totalDegree ≤ 1 := fun i => by
    calc (MvPolynomial.X i + MvPolynomial.C (a i)).totalDegree
        ≤ max (MvPolynomial.X i : MvPolynomial ι ℝ).totalDegree
            (MvPolynomial.C (a i) : MvPolynomial ι ℝ).totalDegree :=
          MvPolynomial.totalDegree_add _ _
      _ = max 1 0 := by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
      _ = 1 := by simp
  change (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum p.support _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine (MvPolynomial.totalDegree_smul_le (p.coeff d) _).trans ?_
  rw [Finsupp.prod]
  refine (MvPolynomial.totalDegree_finsetProd d.support (fun i => f i ^ d i)).trans ?_
  have hsum : (∑ i ∈ d.support, (f i ^ d i).totalDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc (f i ^ d i).totalDegree
        ≤ d i * (f i).totalDegree := MvPolynomial.totalDegree_pow (f i) (d i)
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hf_deg i)
      _ = d i := Nat.mul_one (d i)
  exact hsum.trans (MvPolynomial.le_totalDegree hd)

private theorem contDiff_mvPoly_eval {ι : Type*} [Fintype ι] {m : WithTop ℕ∞}
    (p : MvPolynomial ι ℝ) :
    ContDiff ℝ m (fun x : ι → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have : (fun x : ι → ℝ => MvPolynomial.eval x (MvPolynomial.C a)) = fun _ => a := by
        funext x; simp
      rw [this]
      exact contDiff_const
  | add p q hp hq =>
      have : (fun x : ι → ℝ => MvPolynomial.eval x (p + q)) =
          fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := by
        funext x; simp
      rw [this]
      exact hp.add hq
  | mul_X q i hq =>
      have : (fun x : ι → ℝ => MvPolynomial.eval x (q * MvPolynomial.X i)) =
          fun x => MvPolynomial.eval x q * x i := by
        funext x; simp
      rw [this]
      exact hq.mul (contDiff_apply ℝ ℝ i)

private theorem realCoordPartial_mvPoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (p : MvPolynomial ι ℝ) :
    realCoordPartial i (fun y : ι → ℝ => MvPolynomial.eval y p) =
      fun x => MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
  funext x
  induction p using MvPolynomial.induction_on with
  | C a =>
      have hc : (fun y : ι → ℝ => MvPolynomial.eval y (MvPolynomial.C a)) = fun _ => a := by
        funext y; simp
      rw [realCoordPartial, hc, fderiv_const_apply, MvPolynomial.pderiv_C]
      simp
  | add p q hp hq =>
      have ha : (fun y : ι → ℝ => MvPolynomial.eval y (p + q)) =
          fun y => MvPolynomial.eval y p + MvPolynomial.eval y q := by
        funext y; simp
      have hdp : DifferentiableAt ℝ (fun y : ι → ℝ => MvPolynomial.eval y p) x :=
        (contDiff_mvPoly_eval (m := 1) p).differentiable (by norm_num) x
      have hdq : DifferentiableAt ℝ (fun y : ι → ℝ => MvPolynomial.eval y q) x :=
        (contDiff_mvPoly_eval (m := 1) q).differentiable (by norm_num) x
      change fderiv ℝ (fun y : ι → ℝ => MvPolynomial.eval y (p + q)) x (Pi.single i 1) = _
      rw [ha, fderiv_fun_add hdp hdq]
      simp only [add_apply, map_add]
      exact congrArg₂ (· + ·) hp hq
  | mul_X q j hq =>
      have hm : (fun y : ι → ℝ => MvPolynomial.eval y (q * MvPolynomial.X j)) =
          fun y => MvPolynomial.eval y q * y j := by
        funext y; simp
      have hdq : DifferentiableAt ℝ (fun y : ι → ℝ => MvPolynomial.eval y q) x :=
        (contDiff_mvPoly_eval (m := 1) q).differentiable (by norm_num) x
      have hdj : DifferentiableAt ℝ (fun y : ι → ℝ => y j) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).differentiableAt
      have hfj : fderiv ℝ (fun y : ι → ℝ => y j) x =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).fderiv
      change fderiv ℝ (fun y : ι → ℝ => MvPolynomial.eval y (q * MvPolynomial.X j)) x
        (Pi.single i 1) = _
      rw [hm, fderiv_fun_mul hdq hdj]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, hfj,
        MvPolynomial.pderiv_mul, ContinuousLinearMap.proj_apply, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply]
      rw [show (fderiv ℝ (fun y : ι → ℝ => MvPolynomial.eval y q) x) (Pi.single i 1) =
          MvPolynomial.eval x (MvPolynomial.pderiv i q) from hq]
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [hji]; ring

private theorem iterate_realCoordPartial_mvPoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (n : ℕ) (p : MvPolynomial ι ℝ) :
    ((realCoordPartial i)^[n] (fun y : ι → ℝ => MvPolynomial.eval y p)) =
      fun x => MvPolynomial.eval x ((MvPolynomial.pderiv i)^[n] p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, realCoordPartial_mvPoly_eval, ih,
        ← Function.iterate_succ_apply]

private theorem foldr_iterate_realCoordPartial_mvPoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : _root_.List ι) (α : ι → ℕ) (p : MvPolynomial ι ℝ) :
    l.foldr (fun i h => (realCoordPartial i)^[α i] h) (fun y : ι → ℝ => MvPolynomial.eval y p) =
      fun x => MvPolynomial.eval x (l.foldr (fun i q => (MvPolynomial.pderiv i)^[α i] q) p) := by
  induction l with
  | nil => rfl
  | cons i l' ih =>
      simp only [_root_.List.foldr_cons, ih]
      exact iterate_realCoordPartial_mvPoly_eval i (α i) _

private theorem foldr_word_realCoordPartial_mvPoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : _root_.List ι) (p : MvPolynomial ι ℝ) :
    L.foldr (fun i h => realCoordPartial i h) (fun y : ι → ℝ => MvPolynomial.eval y p) =
      fun x => MvPolynomial.eval x (L.foldr (fun i q => MvPolynomial.pderiv i q) p) := by
  induction L with
  | nil => rfl
  | cons i L' ih =>
      simp only [_root_.List.foldr_cons, ih]
      exact realCoordPartial_mvPoly_eval i _

private theorem shiftMvPoly_coeff_mul_midxFact {k : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (x₀ : Fin k → ℝ) (α : Fin k → ℕ) :
    (shiftMvPoly x₀ p).coeff (Finsupp.equivFunOnFinite.symm α) * (midxFact α : ℝ) =
      realCoordPartDeriv α (fun y => MvPolynomial.eval y p) x₀ := by
  rw [realCoordPartDeriv, foldr_iterate_realCoordPartial_mvPoly_eval]
  dsimp only
  have hshift := foldr_iterate_pderiv_shiftMvPoly x₀ (_root_.List.finRange k) α p
  have heval := eval_shiftMvPoly x₀ 0
    ((_root_.List.finRange k).foldr (fun i q => (MvPolynomial.pderiv i)^[α i] q) p)
  rw [zero_add] at heval
  rw [← heval, ← hshift, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  have hc := Catlin.coeff_foldr_iterate_pderiv (R := ℝ) (g := id) Function.injective_id
    (_root_.List.nodup_finRange k) α (shiftMvPoly x₀ p) (d := 0) (fun _ _ => rfl)
  have hsum : ((_root_.List.finRange k).map fun i => Finsupp.single i (α i)).sum =
      Finsupp.equivFunOnFinite.symm α := by
    rw [← Fin.sum_univ_def]
    ext j
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply, eq_comm]
  have hprod : ((_root_.List.finRange k).map fun i => ((α i).factorial : ℝ)).prod =
      (midxFact α : ℝ) := by
    rw [← Fin.prod_univ_def, midxFact, Nat.cast_prod]
  simpa only [id_eq, zero_add, hsum, hprod] using hc.symm

private theorem shiftMvPoly_coeff_eq_div {k : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (x₀ : Fin k → ℝ) (α : Fin k → ℕ) :
    (shiftMvPoly x₀ p).coeff (Finsupp.equivFunOnFinite.symm α) =
      realCoordPartDeriv α (fun y => MvPolynomial.eval y p) x₀ / (midxFact α : ℝ) := by
  have hne : (midxFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
  rw [← shiftMvPoly_coeff_mul_midxFact p x₀ α, mul_div_cancel_right₀ _ hne]

private theorem taylor_exact_real_poly {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (x₀ : Fin k → ℝ)
    {N : ℕ} (hdeg : p.totalDegree ≤ N) (x : Fin k → ℝ) :
    MvPolynomial.eval x p =
      ∑ α ∈ midxLe (Fin k) N,
        (realCoordPartDeriv α (fun y => MvPolynomial.eval y p) x₀ / (midxFact α : ℝ)) *
          ∏ i : Fin k, (x i - x₀ i) ^ α i := by
  let q : MvPolynomial (Fin k) ℝ := shiftMvPoly x₀ p
  have hq_eval : MvPolynomial.eval (x - x₀) q = MvPolynomial.eval x p := by
    rw [eval_shiftMvPoly, sub_add_cancel]
  rw [← hq_eval, MvPolynomial.eval_eq']
  have hq_deg : q.totalDegree ≤ N := (totalDegree_shiftMvPoly_le x₀ p).trans hdeg
  let emb : (Fin k →₀ ℕ) ↪ (Fin k → ℕ) := Finsupp.equivFunOnFinite.toEmbedding
  have hsub : q.support.map emb ⊆ midxLe (Fin k) N := by
    intro α hα
    rcases Finset.mem_map.mp hα with ⟨d, hd, rfl⟩
    rw [mem_midxLe]
    have hd_le : (d.sum fun _ e => e) ≤ N := (MvPolynomial.le_totalDegree hd).trans hq_deg
    have hsum_eq : midxAbs (emb d) = (d.sum fun _ e => e) := by
      rw [midxAbs, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rfl
    exact hsum_eq ▸ hd_le
  have hmap : ∑ d ∈ q.support, q.coeff d * ∏ i : Fin k, (x - x₀) i ^ d i =
      ∑ α ∈ q.support.map emb,
        q.coeff (Finsupp.equivFunOnFinite.symm α) * ∏ i : Fin k, (x i - x₀ i) ^ α i := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [emb, Pi.sub_apply]
  rw [hmap]
  have hexpand : ∑ α ∈ q.support.map emb,
        q.coeff (Finsupp.equivFunOnFinite.symm α) * ∏ i : Fin k, (x i - x₀ i) ^ α i =
      ∑ α ∈ midxLe (Fin k) N,
        q.coeff (Finsupp.equivFunOnFinite.symm α) * ∏ i : Fin k, (x i - x₀ i) ^ α i := by
    refine Finset.sum_subset hsub fun α _ hnotmem => ?_
    have hc0 : q.coeff (Finsupp.equivFunOnFinite.symm α) = 0 := by
      by_contra hne
      apply hnotmem
      rw [Finset.mem_map]
      exact ⟨Finsupp.equivFunOnFinite.symm α, MvPolynomial.mem_support_iff.mpr hne, by simp [emb]⟩
    rw [hc0, zero_mul]
  rw [hexpand]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [shiftMvPoly_coeff_eq_div p x₀ α]

end Aux

/-- [found:poly-derivatives-zero] Polynomials: Taylor coefficients.
A real polynomial `p : MvPolynomial (Fin k) ℝ` all of whose partial derivatives of all orders
vanish at one point `x₀ : Fin k → ℝ` is the zero polynomial; moreover, Taylor's formula around `x₀`
is exact for `p` of any order `N ≥ p.totalDegree`. -/
theorem polyDerivativesZero {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (x₀ : Fin k → ℝ) :
    ((∀ α : Fin k → ℕ, realCoordPartDeriv α (fun x => MvPolynomial.eval x p) x₀ = 0) → p = 0) ∧
    (∀ ⦃N : ℕ⦄, p.totalDegree ≤ N → ∀ x : Fin k → ℝ,
      MvPolynomial.eval x p =
        ∑ α ∈ midxLe (Fin k) N,
          (realCoordPartDeriv α (fun y => MvPolynomial.eval y p) x₀ / (midxFact α : ℝ)) *
            ∏ i : Fin k, (x i - x₀ i) ^ α i) := by
  refine ⟨fun hvan => ?_, fun _ hdeg x => taylor_exact_real_poly p x₀ hdeg x⟩
  refine mvPoly_real_eq_zero_of_eval_eqOn_zero isOpen_univ Set.univ_nonempty fun x _ => ?_
  rw [taylor_exact_real_poly p x₀ le_rfl x]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [hvan α, zero_div, zero_mul]

/-- First part of `Catlin.Cited.polyDerivativesZero` (`found:poly-derivatives-zero`): if all
multi-index partial derivatives of `p : MvPolynomial (Fin k) ℝ` vanish at `x₀ : Fin k → ℝ`, then
`p = 0`. -/
theorem polyDerivativesZero_of_partDeriv_eq_zero {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (x₀ : Fin k → ℝ)
    (h : ∀ α : Fin k → ℕ, realCoordPartDeriv α (fun x => MvPolynomial.eval x p) x₀ = 0) :
    p = 0 :=
  (polyDerivativesZero p x₀).1 h

/-- Second part of `Catlin.Cited.polyDerivativesZero` (`found:poly-derivatives-zero`): Taylor's
formula around `x₀` of any order `N ≥ p.totalDegree` is exact for a real polynomial `p`. -/
theorem polyDerivativesZero_taylor_exact {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (x₀ : Fin k → ℝ)
    {N : ℕ} (hdeg : p.totalDegree ≤ N) (x : Fin k → ℝ) :
    MvPolynomial.eval x p =
      ∑ α ∈ midxLe (Fin k) N,
        (realCoordPartDeriv α (fun y => MvPolynomial.eval y p) x₀ / (midxFact α : ℝ)) *
          ∏ i : Fin k, (x i - x₀ i) ^ α i :=
  (polyDerivativesZero p x₀).2 hdeg x

/-- Exact Taylor expansion of `p : MvPolynomial (Fin k) ℝ` around `x₀` up to `p.totalDegree`. -/
theorem polyDerivativesZero_taylor_self {k : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (x₀ x : Fin k → ℝ) :
    MvPolynomial.eval x p =
      ∑ α ∈ midxLe (Fin k) p.totalDegree,
        (realCoordPartDeriv α (fun y => MvPolynomial.eval y p) x₀ / (midxFact α : ℝ)) *
          ∏ i : Fin k, (x i - x₀ i) ^ α i :=
  (polyDerivativesZero p x₀).2 le_rfl x

/-- Taylor coefficient formula at `0` for `p : MvPolynomial (Fin k) ℝ`:
`p.coeff α = (∂^α p)(0) / α!`. -/
theorem polyDerivativesZero_coeff_zero {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (α : Fin k → ℕ) :
    p.coeff (Finsupp.equivFunOnFinite.symm α) =
      realCoordPartDeriv α (fun y => MvPolynomial.eval y p) 0 / (midxFact α : ℝ) := by
  have h0 : shiftMvPoly (0 : Fin k → ℝ) p = p := by
    let φ : MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin k) ℝ :=
      MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C ((0 : Fin k → ℝ) i))
    have hφ : φ = AlgHom.id ℝ (MvPolynomial (Fin k) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro i; simp [φ]
    exact congrArg (fun ψ : MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin k) ℝ => ψ p) hφ
  rw [← shiftMvPoly_coeff_eq_div p 0 α, h0]

/-- Analytic multi-index partial derivatives of `x ↦ p.eval x` agree with formal iterated
`MvPolynomial.pderiv`. -/
theorem polyDerivativesZero_pderiv_eval {k : ℕ} (α : Fin k → ℕ) (p : MvPolynomial (Fin k) ℝ) :
    realCoordPartDeriv α (fun y => MvPolynomial.eval y p) =
      fun x => MvPolynomial.eval x
        ((_root_.List.finRange k).foldr (fun i q => (MvPolynomial.pderiv i)^[α i] q) p) :=
  foldr_iterate_realCoordPartial_mvPoly_eval (_root_.List.finRange k) α p

/-- Word-ordered formal `MvPolynomial.pderiv` criterion over any finite index type `ι`: if every
iterated formal partial derivative of `p : MvPolynomial ι ℝ` vanishes when evaluated at `x₀ : ι → ℝ`,
then `p = 0`. -/
theorem polyDerivativesZero_of_word_pderiv {ι : Type*} [Fintype ι]
    {p : MvPolynomial ι ℝ} (x₀ : ι → ℝ)
    (h : ∀ L : _root_.List ι,
      MvPolynomial.eval x₀ (L.foldr (fun i q => MvPolynomial.pderiv i q) p) = 0) :
    p = 0 := by
  let q : MvPolynomial ι ℝ := shiftMvPoly x₀ p
  have hq : q = 0 := by
    apply MvPolynomial.ext
    intro d
    change q.coeff d = 0
    let L : _root_.List ι :=
      Finset.univ.toList.flatMap fun i => _root_.List.replicate (d i) i
    have hzero : MvPolynomial.eval 0 (L.foldr (fun i r => MvPolynomial.pderiv i r) q) = 0 := by
      rw [foldr_word_pderiv_shiftMvPoly x₀ L p, eval_shiftMvPoly, zero_add]
      exact h L
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      foldr_flatMap_replicate_pderiv Finset.univ.toList (fun i => d i) q] at hzero
    have hc := Catlin.coeff_foldr_iterate_pderiv (R := ℝ) (g := id) Function.injective_id
      (Finset.nodup_toList Finset.univ) (fun i => d i) q (d := 0) (fun _ _ => rfl)
    have hsum : (Finset.univ.toList.map fun i => Finsupp.single i (d i)).sum = d := by
      rw [Finset.sum_map_toList]
      ext i
      rw [Finsupp.finsetSum_apply]
      classical
      simp [Finsupp.single_apply, eq_comm]
    have hprod_ne : (Finset.univ.toList.map fun i => ((d i).factorial : ℝ)).prod ≠ 0 := by
      rw [Finset.prod_map_toList]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      exact_mod_cast (Nat.factorial_pos (d i)).ne'
    simp only [id_eq, zero_add] at hc
    rw [hsum] at hc
    rw [hc] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right hprod_ne
  have hcancel := shiftMvPoly_neg_cancel x₀ p
  have h0 : shiftMvPoly (-x₀) 0 = 0 := by simp [shiftMvPoly]
  rw [show shiftMvPoly x₀ p = q from rfl, hq, h0] at hcancel
  exact hcancel.symm

/-- Variable-subset word-derivative criterion (`c84:lem:7.1` Step 9): if `p : MvPolynomial ι ℝ`
has formal partial derivative `0` in all coordinates outside `S ⊆ ι`, and every word-ordered
partial derivative in coordinates from `S` vanishes at `x₀`, then `p = 0`. -/
theorem polyDerivativesZero_of_supported_word_pderiv {ι : Type*} [Fintype ι]
    {p : MvPolynomial ι ℝ} {S : Set ι} (x₀ : ι → ℝ)
    (hpS : ∀ i : ι, i ∉ S → MvPolynomial.pderiv i p = 0)
    (hvan : ∀ L : _root_.List ι, (∀ i ∈ L, i ∈ S) →
      MvPolynomial.eval x₀ (L.foldr (fun i q => MvPolynomial.pderiv i q) p) = 0) :
    p = 0 := by
  refine polyDerivativesZero_of_word_pderiv x₀ fun L => ?_
  by_cases hLS : ∀ i ∈ L, i ∈ S
  · exact hvan L hLS
  · rcases not_forall.mp hLS with ⟨s, hs⟩
    rw [not_imp] at hs
    rw [foldr_word_pderiv_eq_zero_of_mem hs.1 (hpS s hs.2), map_zero]

/-- Analytic word-derivative criterion over any finite index type `ι`: if every word-ordered
coordinate partial derivative of `x ↦ p.eval x` vanishes at `x₀ : ι → ℝ`, then `p = 0`. -/
theorem polyDerivativesZero_of_word_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} (x₀ : ι → ℝ)
    (h : ∀ L : _root_.List ι,
      (L.foldr (fun i g => realCoordPartial i g) (fun x => MvPolynomial.eval x p)) x₀ = 0) :
    p = 0 := by
  refine polyDerivativesZero_of_word_pderiv x₀ fun L => ?_
  have hL := congrFun (foldr_word_realCoordPartial_mvPoly_eval L p) x₀
  exact hL.symm.trans (h L)

/-- `EuclideanSpace ℝ (Fin k)` (`Catlin.Standard.Calculus.realPartDeriv`) version of
`Catlin.Cited.polyDerivativesZero`: if all `realPartDeriv α` of `cplx (x ↦ p.eval x)` vanish at
`x₀ : EuclideanSpace ℝ (Fin k)`, then `p = 0`. -/
theorem polyDerivativesZero_of_euclidean_realPartDeriv {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin k))
    (h : ∀ α : Fin k → ℕ,
      realPartDeriv α (cplx fun x : EuclideanSpace ℝ (Fin k) =>
        MvPolynomial.eval (fun i => x i) p) x₀ = 0) :
    p = 0 := by
  have hsingle : ∀ (i : Fin k) (q : MvPolynomial (Fin k) ℝ),
      realPartial i (cplx fun x : EuclideanSpace ℝ (Fin k) =>
        MvPolynomial.eval (fun j => x j) q) =
        cplx fun x : EuclideanSpace ℝ (Fin k) =>
          MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q) := by
    intro i q
    funext x
    let projCLM : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ) :=
      (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap
    let g : (Fin k → ℝ) → ℝ := fun y => MvPolynomial.eval y q
    have hg : DifferentiableAt ℝ g (projCLM x) :=
      (contDiff_mvPoly_eval (m := 1) q).differentiable (by norm_num) (projCLM x)
    have hcomp : (cplx fun w : EuclideanSpace ℝ (Fin k) =>
        MvPolynomial.eval (fun j => w j) q) =
        Complex.ofRealCLM ∘ g ∘ projCLM := rfl
    rw [realPartial, hcomp]
    have hfd : HasFDerivAt (Complex.ofRealCLM ∘ g ∘ projCLM)
        (Complex.ofRealCLM.toContinuousLinearMap.comp
          ((fderiv ℝ g (projCLM x)).comp projCLM)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hg.hasFDerivAt.comp x projCLM.hasFDerivAt)
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    change ((fderiv ℝ g (projCLM x) (projCLM (EuclideanSpace.single i 1)) : ℝ) : ℂ) = _
    have hproj_single : projCLM (EuclideanSpace.single i 1) = Pi.single i (1 : ℝ) := by
      ext j
      change (EuclideanSpace.single i (1 : ℝ)) j = Pi.single (M := fun _ : Fin k => ℝ) i (1 : ℝ) j
      simp [Pi.single_apply]
    have hproj_x : projCLM x = fun j => x j := rfl
    rw [hproj_single, hproj_x]
    exact congrArg (fun r : ℝ => (r : ℂ))
      (congrFun (realCoordPartial_mvPoly_eval i q) (fun j => x j))
  have hiter : ∀ (i : Fin k) (n : ℕ) (q : MvPolynomial (Fin k) ℝ),
      ((realPartial i)^[n] (cplx fun x : EuclideanSpace ℝ (Fin k) =>
        MvPolynomial.eval (fun j => x j) q)) =
        cplx fun x : EuclideanSpace ℝ (Fin k) =>
          MvPolynomial.eval (fun j => x j) ((MvPolynomial.pderiv i)^[n] q) := by
    intro i n q
    induction n generalizing q with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply, hsingle, ih, ← Function.iterate_succ_apply]
  have hfold : ∀ (l : _root_.List (Fin k)) (α : Fin k → ℕ) (q : MvPolynomial (Fin k) ℝ),
      l.foldr (fun i f => (realPartial i)^[α i] f)
        (cplx fun x : EuclideanSpace ℝ (Fin k) => MvPolynomial.eval (fun j => x j) q) =
        cplx fun x : EuclideanSpace ℝ (Fin k) =>
          MvPolynomial.eval (fun j => x j)
            (l.foldr (fun i r => (MvPolynomial.pderiv i)^[α i] r) q) := by
    intro l α q
    induction l with
    | nil => rfl
    | cons i l' ih =>
        simp only [_root_.List.foldr_cons, ih]
        exact hiter i (α i) _
  refine polyDerivativesZero_of_partDeriv_eq_zero (fun i => x₀ i) fun α => ?_
  rw [polyDerivativesZero_pderiv_eval]
  have hα := h α
  rw [realPartDeriv, hfold] at hα
  exact Complex.ofReal_eq_zero.mp hα

/-- `iteratedFDeriv ℝ` version of `Catlin.Cited.polyDerivativesZero` on `Fin k → ℝ`
(re-exporting `Catlin.mvPoly_real_eq_zero_of_iteratedFDeriv_zero`). -/
theorem polyDerivativesZero_of_iteratedFDeriv {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (x₀ : Fin k → ℝ)
    (h : ∀ m : ℕ, iteratedFDeriv ℝ m (fun x => MvPolynomial.eval x p) x₀ = 0) :
    p = 0 :=
  mvPoly_real_eq_zero_of_iteratedFDeriv_zero x₀ h

/-- `iteratedFDeriv ℝ` version of `Catlin.Cited.polyDerivativesZero` on `EuclideanSpace ℝ (Fin k)`
(re-exporting `Catlin.mvPoly_real_eq_zero_of_euclidean_iteratedFDeriv_zero`). -/
theorem polyDerivativesZero_of_euclidean_iteratedFDeriv {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin k))
    (h : ∀ m : ℕ, iteratedFDeriv ℝ m
      (fun x : EuclideanSpace ℝ (Fin k) => MvPolynomial.eval (fun i => x i) p) x₀ = 0) :
    p = 0 :=
  mvPoly_real_eq_zero_of_euclidean_iteratedFDeriv_zero x₀ h

end Catlin.Cited
