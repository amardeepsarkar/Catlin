import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.KmapComp
import Catlin.C84.W2a.KmapInv

set_option autoImplicit false

open Catlin

namespace Catlin.C84

private theorem kmapsParam_slice_coord_holomorphic {n N : ℕ} {Ls : W2.ParamWeight n}
    {Φ : Cn n × Cn N → Cn n} (hΦ : Φ ∈ Ls.kmaps N) (θ : Cn N) (k : Fin n) :
    ∃ p : Poly (Fin n),
      p.IsHolomorphic ∧ (fun z => paramSlice Φ θ z k) = Poly.toFn p := by
  obtain ⟨p, _, hp_hol, hp_fn⟩ := hΦ.1 k
  refine ⟨Poly.slice p θ, hp_hol.slice θ, ?_⟩
  funext z
  rw [Poly.toFn_slice]
  exact congrFun hp_fn (z, θ)

/-- [c84:lem:6.5] For any parameter weight `Λ*` with `N ≥ 1`, `𝒦(Λ*)` is closed under fiberwise
composition, and for every `Φ ∈ 𝒦(Λ*)`, each slice `Φ_θ` is a polynomial automorphism of `ℂⁿ`
fixing `0` and `Φ⁻¹ ∈ 𝒦(Λ*)`. -/
theorem lem65 {n N : ℕ} (hN : 1 ≤ N) (Ls : W2.ParamWeight n) :
    (∀ Φ' ∈ Ls.kmaps N, ∀ Φ'' ∈ Ls.kmaps N, kmapComp Φ' Φ'' ∈ Ls.kmaps N) ∧
    (∀ Φ ∈ Ls.kmaps N,
      (∀ θ : Cn N,
        Function.Bijective (paramSlice Φ θ) ∧
        paramSlice Φ θ 0 = 0 ∧
        (∀ k : Fin n, ∃ p : Poly (Fin n),
          p.IsHolomorphic ∧ (fun z => paramSlice Φ θ z k) = Poly.toFn p) ∧
        (∀ k : Fin n, ∃ q : Poly (Fin n),
          q.IsHolomorphic ∧ (fun z => kmapInvCn (paramSlice Φ θ) z k) = Poly.toFn q)) ∧
      (∀ (z : Cn n) (θ : Cn N), Φ (kmapInv Φ (z, θ), θ) = z) ∧
      (∀ (w : Cn n) (θ : Cn N), kmapInv Φ (Φ (w, θ), θ) = w) ∧
      kmapInv Φ ∈ Ls.kmaps N) := by
  let _ := hN
  -- Step 1: (i) follows from `W2.KmapComp`; (ii) follows from `W2.KmapInv` together with `(K1*)` and `(K2*)`.
  have step1 :
      (∀ Φ' ∈ Ls.kmaps N, ∀ Φ'' ∈ Ls.kmaps N, kmapComp Φ' Φ'' ∈ Ls.kmaps N) ∧
      (∀ Φ ∈ Ls.kmaps N,
        (∀ θ : Cn N,
          Function.Bijective (paramSlice Φ θ) ∧
          paramSlice Φ θ 0 = 0 ∧
          (∀ k : Fin n, ∃ p : Poly (Fin n),
            p.IsHolomorphic ∧ (fun z => paramSlice Φ θ z k) = Poly.toFn p) ∧
          (∀ k : Fin n, ∃ q : Poly (Fin n),
            q.IsHolomorphic ∧ (fun z => kmapInvCn (paramSlice Φ θ) z k) = Poly.toFn q)) ∧
        (∀ (z : Cn n) (θ : Cn N), Φ (kmapInv Φ (z, θ), θ) = z) ∧
        (∀ (w : Cn n) (θ : Cn N), kmapInv Φ (Φ (w, θ), θ) = w) ∧
        kmapInv Φ ∈ Ls.kmaps N) := by
    refine ⟨fun _ hΦ' _ hΦ'' => W2.KmapComp Ls hΦ' hΦ'', fun Φ hΦ => ?_⟩
    obtain ⟨Ψ, hΨ_mem, hΦΨ, hΨΦ, hBij, hΨ_eq, _⟩ := W2.KmapInv Ls hΦ
    subst hΨ_eq
    refine ⟨fun θ => ⟨hBij θ, hΦ.2.1 θ,
      fun k => kmapsParam_slice_coord_holomorphic hΦ θ k,
      fun k => kmapsParam_slice_coord_holomorphic hΨ_mem θ k⟩,
      hΦΨ, hΨΦ, hΨ_mem⟩
  exact step1

end Catlin.C84
