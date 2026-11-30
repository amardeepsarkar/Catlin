import Catlin.Standard.Calculus.Taylor

/-!
# Taylor's theorem with remainder (`found:taylor`)

Canonical merged statement of Taylor's theorem with remainder (`Catlin.Cited.taylor`), merging the
real parametric form (part (a), W6), the complex Wirtinger integral-remainder form (part (b), W7b),
and the remainder-derivative bounds and polynomial uniqueness (part (c), W1/W2/W4), together with
projection corollaries for direct downstream use.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

universe u

/-- [found:taylor] Taylor's theorem with remainder (canonical merged statement).
(a) Real form, uniform in parameters `p ∈ P` (`P` a compact metric space), on convex compact
    `K ⊂ Ω ⊂ ℝ^m` (`k ≥ 1`), together with the vanishing-jet consequence `|g(x)| ≤ C |x - x₀|^k`.
(b) Complex Wirtinger form with integral remainder on a convex open set `B ⊂ ℂ^n` containing `0`
    (`f ∈ C^{N+1}(B; ℂ)`), together with the Euclidean and coordinatewise remainder bounds on
    `[0, w]`.
(c) Derivative bounds `|∂^γ(f - T_N f)(z)| ≤ C |z|^{N + 1 - |γ|}` (`|γ| ≤ N + 1`) on compact balls
    `B̄ ⊂ V ⊂ ℂ^n` centred at `0` for `f ∈ C^∞(V; ℂ)`, and uniqueness of `T_N f` among polynomials
    `P ∈ ℂ[z, z̄]` of total degree `≤ N` with `|f(z) - P(z)| = O(|z|^{N+1})` as `z → 0`.
Reference: Hörmander, *The Analysis of Linear Partial Differential Operators I*, (1.1.7)–(1.1.8);
Dieudonné, *Foundations of Modern Analysis*, (8.14.3). -/
theorem taylor :
    ((∀ {m k : ℕ}, 1 ≤ k →
      ∀ {Ω K : Set (EuclideanSpace ℝ (Fin m))}, IsOpen Ω → K ⊆ Ω → Convex ℝ K → IsCompact K →
      ∀ {P : Type u} [MetricSpace P] [CompactSpace P]
        {f : EuclideanSpace ℝ (Fin m) × P → ℂ},
        (∀ p : P, ContDiffOn ℝ (k : ℕ) (fun x => f (x, p)) Ω) →
        (∀ α : Fin m → ℕ, midxAbs α ≤ k →
          ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × P =>
            realPartDeriv α (fun y => f (y, q.2)) q.1) (Ω ×ˢ Set.univ)) →
        ∀ x₀ ∈ K, ∀ x ∈ K, ∀ p : P,
          ‖f (x, p) - ∑ α ∈ midxLt (Fin m) k,
              (realPartDeriv α (fun y => f (y, p)) x₀ / (midxFact α : ℂ)) *
                realMonomial α (x - x₀)‖ ≤
            ((m : ℝ) ^ k / (k.factorial : ℝ) *
              sSup ((fun q : EuclideanSpace ℝ (Fin m) × P =>
                maxRealPartDerivNorm k (fun y => f (y, q.2)) q.1) '' (K ×ˢ Set.univ))) *
              ‖x - x₀‖ ^ k) ∧
     (∀ {m k : ℕ}, 1 ≤ k →
      ∀ {Ω K : Set (EuclideanSpace ℝ (Fin m))}, IsOpen Ω → K ⊆ Ω → Convex ℝ K → IsCompact K →
      ∀ {g : EuclideanSpace ℝ (Fin m) → ℂ}, ContDiffOn ℝ (k : ℕ) g Ω →
      ∀ {x₀ : EuclideanSpace ℝ (Fin m)}, x₀ ∈ K →
        (∀ α : Fin m → ℕ, midxAbs α < k → realPartDeriv α g x₀ = 0) →
        ∃ C > 0, ∀ x ∈ K, ‖g x‖ ≤ C * ‖x - x₀‖ ^ k)) ∧
    (∀ {n N : ℕ} {B : Set (Cn n)}, IsOpen B → Convex ℝ B → (0 : Cn n) ∈ B →
      ∀ {f : Cn n → ℂ}, ContDiffOn ℝ (N + 1 : ℕ) f B →
      ∀ w ∈ B,
        (f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w =
          ∑ p ∈ biMidxEq n (N + 1),
            wirtMonomial p.1 p.2 w *
              ((((N : ℂ) + 1) / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
                ∫ t in (0 : ℝ)..1,
                  ((1 - t) ^ N : ℝ) • wirt p.1 p.2 f (t • w))) ∧
        (‖f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w‖ ≤
          wirtTaylorConst n N * ‖w‖ ^ (N + 1) *
            sSup ((fun z => maxWirtNorm (N + 1) f z) '' segment ℝ 0 w)) ∧
        (‖f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w‖ ≤
          ∑ p ∈ biMidxEq n (N + 1),
            (∏ j : Fin n, ‖w j‖ ^ (p.1 j + p.2 j)) *
              ((1 / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) *
                sSup ((fun z => ‖wirt p.1 p.2 f z‖) '' segment ℝ 0 w)))) ∧
    (∀ {n : ℕ} {R : ℝ}, 0 < R →
      ∀ {f : Cn n → ℂ}, ContDiffOn ℝ ∞ f (Metric.ball 0 R) →
      ∀ N : ℕ,
        (∀ {r : ℝ}, 0 ≤ r → Metric.closedBall (0 : Cn n) r ⊆ Metric.ball (0 : Cn n) R →
          ∀ {γ : Fin n ⊕ Fin n → ℕ}, midxAbs γ ≤ N + 1 →
            ∃ C > 0, ∀ z ∈ Metric.closedBall (0 : Cn n) r,
              ‖cnRealPartDeriv γ
                  (fun w => f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w) z‖ ≤
                C * ‖z‖ ^ (N + 1 - midxAbs γ)) ∧
        ((wirtTaylorPoly N f 0).totalDegree ≤ N ∧
          ((fun z : Cn n => f z - Catlin.Poly.toFn (wirtTaylorPoly N f 0) z) =O[𝓝 0]
            (fun z : Cn n => ‖z‖ ^ (N + 1))) ∧
          ∀ P : Catlin.Poly (Fin n), P.totalDegree ≤ N →
            ((fun z : Cn n => f z - Catlin.Poly.toFn P z) =O[𝓝 0]
              (fun z : Cn n => ‖z‖ ^ (N + 1))) →
            P = wirtTaylorPoly N f 0)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro m k hk Ω K hΩ hKΩ hK_conv hK_comp P _ _ f hf_x hf_cont
    exact real_taylor_uniform_param hk hΩ hKΩ hK_conv hK_comp hf_x hf_cont
  · intro m k hk Ω K hΩ hKΩ hK_conv hK_comp g hg x₀ hx₀ hvan
    exact real_taylor_vanish_bound hk hΩ hKΩ hK_conv hK_comp hg hx₀ hvan
  · intro n N B hB_open hB_conv h0B f hf w hw
    have hseg : segment ℝ (0 : Cn n) w ⊆ B := hB_conv.segment_subset h0B hw
    refine ⟨?_, ?_, ?_⟩
    · have heq := wirt_taylor_integral_remainder_at hB_open hf hseg
      simpa only [sub_zero, zero_add] using heq
    · have hnorm := wirt_taylor_norm_bound_at hB_open hf hseg
      simpa only [sub_zero] using hnorm
    · have hcoord := wirt_taylor_coord_bound_at hB_open hf hseg
      simpa only [sub_zero] using hcoord
  · intro n R hR f hf N
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr hBV γ hγ
      exact cnRealPartDeriv_remainder_bound hR hr hBV hf N hγ
    · exact totalDegree_wirtTaylorPoly_le N f 0
    · exact wirtTaylorPoly_isBigO Metric.isOpen_ball (Metric.mem_ball_self hR) (hf.of_le (by simp))
    · intro P hdeg hbigO
      exact wirtTaylorPoly_unique Metric.isOpen_ball (Metric.mem_ball_self hR)
        (hf.of_le (by simp)) hdeg hbigO

/-- Part (a) of `Catlin.Cited.taylor`: real Taylor's theorem with remainder uniform in a compact
parameter space `P`. -/
theorem taylor_a {m k : ℕ} (hk : 1 ≤ k)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {P : Type u} [MetricSpace P] [CompactSpace P]
    {f : EuclideanSpace ℝ (Fin m) × P → ℂ}
    (hf_x : ∀ p : P, ContDiffOn ℝ (k : ℕ) (fun x => f (x, p)) Ω)
    (hf_cont : ∀ α : Fin m → ℕ, midxAbs α ≤ k →
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × P =>
        realPartDeriv α (fun y => f (y, q.2)) q.1) (Ω ×ˢ Set.univ))
    {x₀ x : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ K) (hx : x ∈ K) (p : P) :
    ‖f (x, p) - ∑ α ∈ midxLt (Fin m) k,
        (realPartDeriv α (fun y => f (y, p)) x₀ / (midxFact α : ℂ)) *
          realMonomial α (x - x₀)‖ ≤
      ((m : ℝ) ^ k / (k.factorial : ℝ) *
        sSup ((fun q : EuclideanSpace ℝ (Fin m) × P =>
          maxRealPartDerivNorm k (fun y => f (y, q.2)) q.1) '' (K ×ˢ Set.univ))) *
        ‖x - x₀‖ ^ k :=
  taylor.{u}.1.1 hk hΩ hKΩ hK_conv hK_comp hf_x hf_cont x₀ hx₀ x hx p

/-- Vanishing-jet corollary of `Catlin.Cited.taylor` part (a): if `g` is `C^k` on open `Ω ⊃ K`
(`K` convex compact) and all partials of order `< k` vanish at `x₀ ∈ K`, then `‖g x‖ ≤ C ‖x - x₀‖^k`
on `K`. -/
theorem taylor_a_vanish {m k : ℕ} (hk : 1 ≤ k)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {g : EuclideanSpace ℝ (Fin m) → ℂ} (hg : ContDiffOn ℝ (k : ℕ) g Ω)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ K)
    (hvanish : ∀ α : Fin m → ℕ, midxAbs α < k → realPartDeriv α g x₀ = 0) :
    ∃ C > 0, ∀ x ∈ K, ‖g x‖ ≤ C * ‖x - x₀‖ ^ k :=
  taylor.{0}.1.2 hk hΩ hKΩ hK_conv hK_comp hg hx₀ hvanish

/-- Part (b) of `Catlin.Cited.taylor` (integral remainder identity). -/
theorem taylor_b_eq {n N : ℕ} {B : Set (Cn n)} (hB_open : IsOpen B) (hB_conv : Convex ℝ B)
    (h0B : (0 : Cn n) ∈ B) {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f B)
    {w : Cn n} (hw : w ∈ B) :
    f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w =
      ∑ p ∈ biMidxEq n (N + 1),
        wirtMonomial p.1 p.2 w *
          ((((N : ℂ) + 1) / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            ∫ t in (0 : ℝ)..1,
              ((1 - t) ^ N : ℝ) • wirt p.1 p.2 f (t • w)) :=
  (taylor.{0}.2.1 hB_open hB_conv h0B hf w hw).1

/-- Part (b) of `Catlin.Cited.taylor` (Euclidean norm remainder bound). -/
theorem taylor_b_norm {n N : ℕ} {B : Set (Cn n)} (hB_open : IsOpen B) (hB_conv : Convex ℝ B)
    (h0B : (0 : Cn n) ∈ B) {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f B)
    {w : Cn n} (hw : w ∈ B) :
    ‖f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w‖ ≤
      wirtTaylorConst n N * ‖w‖ ^ (N + 1) *
        sSup ((fun z => maxWirtNorm (N + 1) f z) '' segment ℝ 0 w) :=
  (taylor.{0}.2.1 hB_open hB_conv h0B hf w hw).2.1

/-- Part (b) of `Catlin.Cited.taylor` (coordinatewise remainder bound). -/
theorem taylor_b_coord {n N : ℕ} {B : Set (Cn n)} (hB_open : IsOpen B) (hB_conv : Convex ℝ B)
    (h0B : (0 : Cn n) ∈ B) {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f B)
    {w : Cn n} (hw : w ∈ B) :
    ‖f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w‖ ≤
      ∑ p ∈ biMidxEq n (N + 1),
        (∏ j : Fin n, ‖w j‖ ^ (p.1 j + p.2 j)) *
          ((1 / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) *
            sSup ((fun z => ‖wirt p.1 p.2 f z‖) '' segment ℝ 0 w)) :=
  (taylor.{0}.2.1 hB_open hB_conv h0B hf w hw).2.2

/-- Part (c) of `Catlin.Cited.taylor` (real-coordinate derivative bounds on the remainder). -/
theorem taylor_c_deriv {n : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hBV : Metric.closedBall (0 : Cn n) r ⊆ Metric.ball (0 : Cn n) R)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (N : ℕ) {γ : Fin n ⊕ Fin n → ℕ} (hγ : midxAbs γ ≤ N + 1) :
    ∃ C > 0, ∀ z ∈ Metric.closedBall (0 : Cn n) r,
      ‖cnRealPartDeriv γ
          (fun w => f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w) z‖ ≤
        C * ‖z‖ ^ (N + 1 - midxAbs γ) :=
  (taylor.{0}.2.2 hR hf N).1 hr hBV hγ

/-- Companion to `taylor_c_deriv` for Wirtinger derivatives `D^α D̄^β(f - T_N f)` on `B̄ ⊂ V`. -/
theorem taylor_c_wirt {n : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hBV : Metric.closedBall (0 : Cn n) r ⊆ Metric.ball (0 : Cn n) R)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (N : ℕ) {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ N + 1) :
    ∃ C > 0, ∀ z ∈ Metric.closedBall (0 : Cn n) r,
      ‖wirt α β (fun w => f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w) z‖ ≤
        C * ‖z‖ ^ (N + 1 - (midxAbs α + midxAbs β)) :=
  wirt_remainder_bound hR hr hBV hf N hαβ

/-- Part (c) of `Catlin.Cited.taylor` (uniqueness of the Taylor polynomial `T_N f` in `Poly (Fin n)`).
Also holds under finite regularity `ContDiffOn ℝ (N + 1) f U` on any open `U ∋ 0` via
`Catlin.Standard.Calculus.wirtTaylorPoly_unique`. -/
theorem taylor_c_unique {n : ℕ} {R : ℝ} (hR : 0 < R)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (N : ℕ) {P : Catlin.Poly (Fin n)} (hdeg : P.totalDegree ≤ N)
    (hbigO : (fun z : Cn n => f z - Catlin.Poly.toFn P z) =O[𝓝 0]
      (fun z : Cn n => ‖z‖ ^ (N + 1))) :
    P = wirtTaylorPoly N f 0 :=
  (taylor.{0}.2.2 hR hf N).2.2.2 P hdeg hbigO

end Catlin.Cited
