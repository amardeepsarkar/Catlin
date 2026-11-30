import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.C83.W9a.Subelliptic
import Catlin.Standard.FourierSobolev.KN.InteriorElliptic
import Catlin.Standard.FourierSobolev.KN.SubellipticGain

/-!
# Catlin.Standard.FourierSobolev.KN.LocalBootstrap

Full Kohn–Nirenberg local pseudolocal regularity theorem (`pf-p10-kn-localBootstrap`),
matching the exact target signature of `Catlin.Cited.w9KohnNirenberg` (`rm-w9KohnNirenberg`).
-/

set_option autoImplicit false

open Catlin

namespace Catlin.Standard.FourierSobolev.KN.LocalBootstrap

open Catlin.Standard.FourierSobolev.W9KohnNirenberg

/-- **Exit theorem (`pf-p10-kn-localBootstrap`)**: full local pseudolocal regularity boost
`MemHsFormOn S.Ω s (ζ₁ • α) → MemHsFormOn S.Ω (s + 2 * ε) (ζ • W)` under `SubellipticOnOpen`,
matching `Catlin.Cited.w9KohnNirenberg` verbatim. -/
theorem kohn_nirenberg_full {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε C)
    {α W : PQForm n p q}
    (hα : C83.W9.MemL2Form S α)
    (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {ζ ζ₁ : Cn n → ℂ}
    (hζ : C87.IsTestFnOn U ζ)
    (hζ₁ : C87.IsTestFnOn U ζ₁)
    (hζ_eq : ∀ z ∈ tsupport ζ, ζ₁ z = 1)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : MemHsFormOn S.Ω s (fun z => ζ₁ z • α z)) :
    MemHsFormOn S.Ω (s + 2 * ε) (fun z => ζ z • W z) :=
  Catlin.Standard.FourierSobolev.KN.SubellipticGain.single_step_two_eps_gain
    S sys hsub hα hW hQ1 hζ hζ₁ hζ_eq hs hα_hs

end Catlin.Standard.FourierSobolev.KN.LocalBootstrap
