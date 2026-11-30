import Catlin.C87.W7ba.InterfaceW7a
import Catlin.C87.W7ba.InClass
import Catlin.C87.W7ba.Prop72Class

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C87

private lemma castT_rSys {n T₁ T₂ v p : ℕ} {Λ_ext : _root_.List ℝ} {K : ℕ → ℝ} {ε : ℝ}
    (hT : T₁ = T₂) (res : W7b.RescaledClass (n := n) T₁ v p Λ_ext K ε) :
    (hT ▸ res).rSys = res.rSys := by
  subst hT
  rfl

private lemma castT_L {n T₁ T₂ v p : ℕ} {Λ_ext : _root_.List ℝ} {K : ℕ → ℝ} {ε : ℝ}
    (hT : T₁ = T₂) (res : W7b.RescaledClass (n := n) T₁ v p Λ_ext K ε) :
    (hT ▸ res).L = res.L := by
  subst hT
  rfl

private lemma castT_lamNext {n T₁ T₂ v p : ℕ} {Λ_ext : _root_.List ℝ} {K : ℕ → ℝ} {ε : ℝ}
    (hT : T₁ = T₂) (res : W7b.RescaledClass (n := n) T₁ v p Λ_ext K ε) :
    (hT ▸ res).lamNext = res.lamNext := by
  subst hT
  rfl

/-- [c87:prop:7.2] Catlin 1987, Proposition 7.2: for every `(n, T, K)` there exist `δ_{7.2} > 0` and `c_{7.2} > 0` such that whenever `ℬ_v` is a tracked approximate boundary system with package `K`, `v ≤ n - q`, and `δ₀ ≤ δ_{7.2}`, the rescaled system `ℬ'_v` of Proposition 6.5 admits a unit tail direction `θ` and an ordered `(v + 1)`-admissible weight-`1` word `𝓛_θ` with `|𝓛_θ ∂∂̄ s_1(0)| ≥ c_{7.2}`. -/
theorem prop72 (n T : ℕ) (K : W7b.ConstPackage) :
    ∃ (δ72 c72 ρ₀ : ℝ) (U_θ : Set (Cn n)) (K'' : ℕ → ℝ),
      0 < δ72 ∧
      0 < c72 ∧
      ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      IsOpen U_θ ∧
      U_θ ⊆ unitPolydisc n ∧
      closedPolydiscR n ρ₀ ⊆ U_θ ∧
      (∀ m : ℕ, 0 < K'' m) ∧
      ∀ {R : ℝ} {S : StandingData n},
        S.T = T →
        ∀ {p v : ℕ} (sys : W7b.Tracked R S K p v) (hv : v ≤ n - S.q),
          S.δ₀ ≤ δ72 →
          let H : Sec5Standing S K.B p v := sys.toSec5Standing hv
          (∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
            W7b.IsProp53Crossing H i₀ hi_succ) ∧
          ∀ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
            W7b.IsProp53Crossing H i₀ hi_succ →
            let lam_next : ℝ := H.candLam i₀
            let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
            let δ'' : ℝ := S.delta (sys.Λ ++ [lam_next])
            let γ : ℝ := (S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
            let sSys : Fin n → Cn n → ℝ := W7b.rescaledFnOf sys.Λ lam_next γ (H.DReal γ) sys.rSys
            let L' : Fin n → VField n := W7b.rescaledFieldOf sys.Λ lam_next γ (H.DReal γ) sys.L
            ∃ (θ : Cn n) (Lθ : VField n) (w_θ : C84.Word n),
              (∀ j : Fin n, j.val < v → θ j = 0) ∧
              ‖θ‖ = 1 ∧
              ContDiffOn ℝ ∞ Lθ U_θ ∧
              (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s) ∧
              (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                ∀ w ∈ U_θ, Lθ.apply (cplx (sSys i)) w = 0) ∧
              (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
                ∀ w ∈ U_θ,
                  CVField.ddbar (cplx (sSys ⟨0, S.n_pos⟩))
                    (CVField.ofHol Lθ) (CVField.ofBar (L' j)) w = 0) ∧
              (∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
                ‖wirt α β (Lθ.coeff k) w‖ ≤ K'' (midxAbs α + midxAbs β)) ∧
              Lθ.coeff ⟨0, S.n_pos⟩ 0 = 0 ∧
              (3 ≤ lam_next → ∀ k : Fin n, k.val < v →
                ‖Lθ.coeff k 0‖ ≤ K'' 0 * Real.rpow (δ'' / γ) ((1 : ℝ) / 3)) ∧
              2 ≤ w_θ.length ∧
              w_θ.IsRangeWord (p + 1) v ∧
              w_θ.IsOrdered ∧
              (1 ≤ w_θ.countIdx ⟨v, Nat.lt_of_le_of_lt hv (Nat.sub_lt S.n_pos S.one_le_q)⟩ ∧
                (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
                  (w_θ.countIdx μ : ℝ) / (sys.Λ ++ [lam_next]).getD μ.val 0 else 0) = 1) ∧
              c72 ≤
                ‖C84.evalListDdbar (cplx (sSys ⟨0, S.n_pos⟩))
                  (C84.Word.realize (W7b.sharpFieldOf v L' Lθ) w_θ) 0‖ := by
  -- Step 1: `ℬ'_v ∈ 𝒮(v, p, Λ_{v+1}, K', ε)` with `ε ≤ δ₀^{1/2}` (`c87:aux:W7b-in-class`).
  obtain ⟨K', hK'_seq, hinClass⟩ := W7b.inClass n T K
  -- Step 2: Take `δ_{7.2} := min(ε_*(n, T, K')^2, min_{1 ≤ q ≤ n} δ_6(n, q, T, K.B))` and
  -- `c_{7.2} := c_*(n, T, K')` (`c87:aux:W7b-72-class`).
  obtain ⟨ε_star, c_star, ρ₀, U_θ, K'', hε_star, hc_star, hρ₀, hU_θ_open, hU_θ_unit, hρ₀_sub,
    hK''_pos, h72Class⟩ := W7b.prop72Class n T hK'_seq
  let δ_six_min : ℝ :=
    if h : 2 ≤ n ∧ 2 ≤ T then
      (Finset.Icc 1 n).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun q => deltaSix n q T K.B)
    else 1
  have hδ_six_min_pos : 0 < δ_six_min := by
    dsimp only [δ_six_min]
    split_ifs with h
    · exact (Finset.lt_inf'_iff _).2 fun q hq =>
        deltaSix_pos (by omega) (Finset.mem_Icc.mp hq).1 (by omega) K.B
    · exact zero_lt_one
  let δ72 : ℝ := min (ε_star ^ 2) δ_six_min
  let c72 : ℝ := c_star
  have hδ72_pos : 0 < δ72 :=
    lt_min (sq_pos_of_pos hε_star.1) hδ_six_min_pos
  refine ⟨δ72, c72, ρ₀, U_θ, K'', hδ72_pos, hc_star, hρ₀, hU_θ_open, hU_θ_unit, hρ₀_sub,
    hK''_pos, ?_⟩
  intro R S hTeq p v sys hv hδ₀
  let H : Sec5Standing S K.B p v := sys.toSec5Standing hv
  have hδ₆ : S.δ₀ ≤ H.deltaSix := by
    have hnT : 2 ≤ n ∧ 2 ≤ T := ⟨S.two_le_n, hTeq ▸ S.two_le_T⟩
    have hq_mem : S.q ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨S.one_le_q, S.q_le_n⟩
    have hmin_le : δ_six_min ≤ deltaSix n S.q T K.B := by
      dsimp only [δ_six_min]
      split_ifs
      exact Finset.inf'_le (fun q => deltaSix n q T K.B) hq_mem
    have hH_eq : H.deltaSix = deltaSix n S.q T K.B := by
      change deltaSix n S.q S.T K.B = deltaSix n S.q T K.B
      rw [hTeq]
    exact (hδ₀.trans (min_le_right _ _)).trans (hmin_le.trans hH_eq.symm.le)
  have step1 := hinClass hTeq sys hv hδ₆
  refine ⟨step1.1, ?_⟩
  intro i₀ hi_succ hcross
  let lam_next : ℝ := H.candLam i₀
  let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
  let δ'' : ℝ := S.delta (sys.Λ ++ [lam_next])
  let γ : ℝ := (S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
  let ε : ℝ := δ'' / γ
  let sSys : Fin n → Cn n → ℝ := W7b.rescaledFnOf sys.Λ lam_next γ (H.DReal γ) sys.rSys
  let L' : Fin n → VField n := W7b.rescaledFieldOf sys.Λ lam_next γ (H.DReal γ) sys.L
  have step1_res := step1.2 i₀ hi_succ hcross
  have hε_le : ε ≤ ε_star := by
    have hε_half : ε ≤ Real.rpow S.δ₀ (1 / 2) :=
      step1_res.2.1.trans step1_res.2.2.1
    have hsqrt_le : Real.rpow S.δ₀ (1 / 2) ≤ ε_star := by
      change S.δ₀ ^ (1 / 2 : ℝ) ≤ ε_star
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨hε_star.1.le, hδ₀.trans (min_le_left _ _)⟩
    exact hε_half.trans hsqrt_le
  obtain ⟨res, hres_rSys, hres_L, _, _⟩ := step1_res.2.2.2
  have step2 :
      ∃ (θ : Cn n) (Lθ : VField n) (w_θ : C84.Word n),
        (∀ j : Fin n, j.val < v → θ j = 0) ∧
        ‖θ‖ = 1 ∧
        ContDiffOn ℝ ∞ Lθ U_θ ∧
        (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s) ∧
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ w ∈ U_θ, Lθ.apply (cplx (sSys i)) w = 0) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          ∀ w ∈ U_θ,
            CVField.ddbar (cplx (sSys ⟨0, S.n_pos⟩))
              (CVField.ofHol Lθ) (CVField.ofBar (L' j)) w = 0) ∧
        (∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
          ‖wirt α β (Lθ.coeff k) w‖ ≤ K'' (midxAbs α + midxAbs β)) ∧
        Lθ.coeff ⟨0, S.n_pos⟩ 0 = 0 ∧
        (3 ≤ lam_next → ∀ k : Fin n, k.val < v →
          ‖Lθ.coeff k 0‖ ≤ K'' 0 * Real.rpow (δ'' / γ) ((1 : ℝ) / 3)) ∧
        2 ≤ w_θ.length ∧
        w_θ.IsRangeWord (p + 1) v ∧
        w_θ.IsOrdered ∧
        (1 ≤ w_θ.countIdx ⟨v, Nat.lt_of_le_of_lt hv (Nat.sub_lt S.n_pos S.one_le_q)⟩ ∧
          (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
            (w_θ.countIdx μ : ℝ) / (sys.Λ ++ [lam_next]).getD μ.val 0 else 0) = 1) ∧
        c72 ≤
          ‖C84.evalListDdbar (cplx (sSys ⟨0, S.n_pos⟩))
            (C84.Word.realize (W7b.sharpFieldOf v L' Lθ) w_θ) 0‖ := by
    let resT : W7b.RescaledClass (n := n) T v p (sys.Λ ++ [lam_next]) K' ε := hTeq ▸ res
    have hresT_rSys : resT.rSys = sSys := (castT_rSys hTeq res).trans hres_rSys
    have hresT_L : resT.L = L' := (castT_L hTeq res).trans hres_L
    have hresT_s1 : resT.s1 = sSys ⟨0, S.n_pos⟩ := by
      change resT.rSys ⟨0, resT.n_pos⟩ = sSys ⟨0, S.n_pos⟩
      rw [hresT_rSys]
    have hresT_lamNext : resT.lamNext = lam_next := by
      refine (castT_lamNext hTeq res).trans ?_
      simp [W7b.RescaledClass.lamNext, sys.cl_i_len]
      rfl
    obtain ⟨θ, Lθ, w_θ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      h72Class resT hε_le
    refine ⟨θ, Lθ, w_θ, h1, h2, h3, h4, ?_, ?_, h7, h8, ?_, h10, h11, h12, h13, ?_⟩
    · intro i hi w hw
      rw [← hresT_rSys]
      exact h5 i hi w hw
    · intro j hj1 hjp w hw
      rw [← hresT_s1, ← hresT_L]
      exact h6 j hj1 hjp w hw
    · intro hlam
      rw [← hresT_lamNext] at hlam
      exact h9 hlam
    · rw [← hresT_s1, ← hresT_L]
      exact h14
  exact step2

end Catlin.C87
