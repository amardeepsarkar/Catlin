import Catlin.C87.W5a.BoundaryChart
import Catlin.Cited.GramSchmidt
import Catlin.Cited.InverseFunctionTheorem

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [pde:lem:chart-exists] Every boundary point `z₀ ∈ bΩ` and open neighbourhood `U ∋ z₀` admit an admissible boundary chart `(W, V, Φ, L)` at `z₀` with `W ⊆ U`. -/
theorem existsBoundaryChart {n : ℕ} (S : Setting n) {z₀ : Cn n} (hz₀ : z₀ ∈ frontier S.Ω)
    {U : Set (Cn n)} (hU : IsOpen U) (hz₀U : z₀ ∈ U) :
    ∃ chart : BoundaryChart S z₀, chart.W ⊆ U := by
  -- Step 1: `dr(z₀) ≠ 0` at the boundary point (hence `∂r(z₀) ≠ 0`, used inside Steps 2–4).
  have step1 : fderiv ℝ S.r z₀ ≠ 0 := S.isDef.fderiv_ne z₀ hz₀
  have hO : IsOpen (U ∩ S.Nhd) := hU.inter S.isOpen_Nhd
  have hz₀O : z₀ ∈ U ∩ S.Nhd := ⟨hz₀U, S.frontier_sub_Nhd hz₀⟩
  -- Steps 2–4: a ball `B ⊆ U ∩ 𝒩` around `z₀` carrying a strongly adapted frame `L`
  -- (tangential fields `∂_j - (r_j/r_m) ∂_m`, Gram–Schmidt, normal field).
  obtain ⟨ρ, L, hρ, hBO, hL_smooth, hL_orth, hL_tan, hL_im, hL_pos, -⟩ :=
    Catlin.Standard.Algebra.exists_strongly_adapted_frame_ball S.hn hO hz₀O
      S.isDef.smooth.contDiffOn step1
      (fun a b => (S.smooth_G a b).mono Set.inter_subset_right)
      (fun z hz => S.posDef_G z hz.2)
  -- Steps 5–6: the straightening map `Φ = (ℓ₁, …, ℓ_{2n-1}, r)` and the inverse function theorem.
  obtain ⟨ℓ, W, V, W', Ψ, hW, hz₀W, hWB, hV, hz₀V, hVcomp, hVW, hW'open, -, hW'eq, -,
      hΦsmooth, hΨsmooth, -, -, hΨΦ, -, -, hΦ2, -, -, -⟩ :=
    Catlin.Cited.inverseFunctionTheorem_boundary_chart_prod (Nat.lt_of_lt_of_le Nat.one_pos S.hn)
      (Metric.isOpen_ball) (Metric.mem_ball_self hρ) S.isDef.smooth.contDiffOn step1
  have hWO : W ⊆ U ∩ S.Nhd := hWB.trans hBO
  have hadapted : AdaptedFrame S W L :=
    { isOpen_W := hW
      W_sub := fun z hz => (hWO hz).2
      smooth_L := fun j => (hL_smooth j).mono hWB
      orthonormal := fun z hz => hL_orth z (hWB hz)
      tangential := fun j hj z hz => hL_tan j hj z (hWB hz)
      normal_im := fun z hz => hL_im z (hWB hz)
      normal_pos := fun z hz => hL_pos z (hWB hz) }
  refine ⟨{ W := W
            V := V
            Φ := fun z => (WithLp.toLp 2 (fun i => ℓ i z), S.r z)
            Φinv := Ψ
            L := L
            hz₀ := hz₀
            isOpen_W := hW
            W_sub := fun z hz => (hWO hz).2
            isOpen_image := hW'eq ▸ hW'open
            smooth_Φ := hΦsmooth
            smooth_Φinv := hW'eq ▸ hΨsmooth
            left_inv := hΨΦ
            last_eq_r := fun z _ => hΦ2 z
            adapted := hadapted
            isOpen_V := hV
            z₀_mem_V := hz₀V
            compact_clV := hVcomp
            clV_sub_W := hVW }, fun z hz => (hWO hz).1⟩

end Catlin.C87
