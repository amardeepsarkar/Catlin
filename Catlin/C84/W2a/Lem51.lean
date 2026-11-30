import Mathlib
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.KmapComp
import Catlin.C84.W2a.KmapInv

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- [c84:lem:5.1] For any `ℂⁿ`-weight `Λ`, `𝒦(Λ)` is closed under composition, and every
`Φ ∈ 𝒦(Λ)` is a bijection of `ℂⁿ` whose inverse `Φ⁻¹` lies in `𝒦(Λ)`. -/
theorem lem51 {n : ℕ} (Λ : W2.CnWeight n) :
    (∀ Φ' ∈ Λ.kmaps, ∀ Φ'' ∈ Λ.kmaps, (Φ' ∘ Φ'') ∈ Λ.kmaps) ∧
    (∀ Φ ∈ Λ.kmaps, Function.Bijective Φ ∧ kmapInvCn Φ ∈ Λ.kmaps) := by
  -- Step 1: Take `N = 0` in `W2.KmapComp` and `W2.KmapInv`, using `𝒦(Λ*) = 𝒦(Λ)` for `N = 0`.
  have step1 :
      (∀ Φ' ∈ Λ.kmaps, ∀ Φ'' ∈ Λ.kmaps, (Φ' ∘ Φ'') ∈ Λ.kmaps) ∧
      (∀ Φ ∈ Λ.kmaps, Function.Bijective Φ ∧ kmapInvCn Φ ∈ Λ.kmaps) := by
    let Ls : W2.ParamWeight n := ⟨Λ, 1, zero_lt_one⟩
    have hiff : ∀ F : Cn n × Cn 0 → Cn n, F ∈ Ls.kmaps 0 ↔ paramSlice F 0 ∈ Λ.kmaps :=
      mem_KmapsParam_zero_iff Λ.recip_pos 1
    refine ⟨?_, ?_⟩
    · intro Φ' hΦ' Φ'' hΦ''
      let F' : Cn n × Cn 0 → Cn n := fun x => Φ' x.1
      let F'' : Cn n × Cn 0 → Cn n := fun x => Φ'' x.1
      have hslice' : paramSlice F' 0 = Φ' := rfl
      have hslice'' : paramSlice F'' 0 = Φ'' := rfl
      have hF' : F' ∈ Ls.kmaps 0 := (hiff F').mpr (by rw [hslice']; exact hΦ')
      have hF'' : F'' ∈ Ls.kmaps 0 := (hiff F'').mpr (by rw [hslice'']; exact hΦ'')
      have hcomp : paramSlice (kmapComp F' F'') 0 ∈ Λ.kmaps :=
        (hiff (kmapComp F' F'')).mp (W2.KmapComp Ls hF' hF'')
      simpa only [paramSlice_kmapComp, hslice', hslice''] using hcomp
    · intro Φ hΦ
      let F : Cn n × Cn 0 → Cn n := fun x => Φ x.1
      have hslice : paramSlice F 0 = Φ := rfl
      have hF : F ∈ Ls.kmaps 0 := (hiff F).mpr (by rw [hslice]; exact hΦ)
      obtain ⟨Ψ, hΨ_mem, _, _, hBij, hΨ_eq, _⟩ := W2.KmapInv Ls hF
      rw [hΨ_eq] at hΨ_mem
      have hinv : paramSlice (kmapInv F) 0 ∈ Λ.kmaps := (hiff (kmapInv F)).mp hΨ_mem
      refine ⟨?_, ?_⟩
      · simpa only [hslice] using hBij 0
      · simpa only [paramSlice_kmapInv, hslice] using hinv
  exact step1

end Catlin.C84
