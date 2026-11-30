import Catlin.C87.W7bc.ConstantOrder

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:thm:7.4] Repaired Theorem 7.4: for every `z₀' ∈ V ∩ bΩ` and `δ₀ ∈ (0, δ₀^*]`, there exists a generation-`0` boundary-system tower `𝓣(z₀')` at `z₀'` and hence an approximate boundary system of dimension `n - q + 1` at `z₀'` with package dominated by `K^*`. -/
theorem thm74 {n : ℕ} {S : W7b.standing n} (ord : W7b.constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    (z₀' : Cn n) (hzV : z₀' ∈ ord.V) (hzf : z₀' ∈ frontier S.Ω) :
    ∃ (Λ_d : _root_.List ℝ) (T₀ : ord.TowerAt hδ₀ z₀' hzV hzf 0 Λ_d) (P : W7b.ConstPackage),
      P.Dominates ord.KStarAll ∧
      Nonempty (W7b.Tracked 2 (ord.standingAt hδ₀ z₀' hzV hzf) P T₀.topRank (n - S.q + 1)) ∧
      Nonempty
        (ApproxBoundarySystem (ord.standingAt hδ₀ z₀' hzV hzf) P.B T₀.topRank (n - S.q + 1)) := by
  let S_pt := ord.standingAt hδ₀ z₀' hzV hzf
  -- Step 1 (`c87:aux:W7b-initial`): `ℬ₁` on `P_{R₀} = P₂`.
  have step1 :
      ∃ sys₁ : W7b.Tracked 2 S_pt ord.ops.K₁ 0 1,
        sys₁.Λ = [1] ∧
        sys₁.ψ = ord.ψ₁ z₀' ∧
        sys₁.ψInv = ord.ψ₁Inv z₀' ∧
        sys₁.κ = ord.r₀ ∧
        sys₁.M = fun _ => ord.r₀ :=
    ord.exists_initial hδ₀ z₀' hzV hzf
  -- Step 2 (`c87:thm:7.3`, Stage 4): for `μ = 1, …, d - 1` (`m < n - q`), extend `ℬ_μ` on `P₂`
  -- (`K_μ ∈ 𝔎 ↦ K_{μ+1} = F_{7.3}(n, T, K_μ)`), yielding a generation-`0` tower `T₀`.
  have step2 :
      (∀ {m : ℕ} (hm : m < n - S.q) {p : ℕ}
          (sys : W7b.Tracked 2 S_pt (ord.K_mu m) p (m + 1)),
        ∃ (out : W7b.ExtStepCoreOut 2 (ord.K_mu (m + 1)) (Nat.succ_le_of_lt hm) sys
              (ord.ops.κ_fn (ord.K_mu m)) (ord.ops.C_E_fn (ord.K_mu m)))
            (hiv : out.pre.SatisfiesIv),
          let sys_next := out.pre.toTracked hiv out.satX
          W7b.IsTowerLinkTW2 S.NGammaVal S.T 0 (m + 1) (ord.Ctow 0) ord.C_E_star ord.κ_star
            sys.Λ sys.ψ sys_next.ψ out.E out.E out.EInv
            _root_.id _root_.id _root_.id _root_.id out.γ out.κ ∧
          W7b.IsTowerLinkTW3 2 p (m + 1) sys.Λ sys.rSys sys_next.rSys sys.Pi sys_next.Pi
            out.E out.γ out.κ ∧
          W7b.IsTowerLinkTW4 S_pt sys.Λ out.lamNext out.lamSucc out.γ) ∧
      (∃ Λ_d : _root_.List ℝ, Nonempty (ord.TowerAt hδ₀ z₀' hzV hzf 0 Λ_d)) :=
    ⟨fun {m} hm {p} sys =>
      ord.exists_freshLink hδ₀ hzV hzf (ord.ops.K_mu_mem_frakK S hm) (Nat.succ_le_of_lt hm)
        sys ⟨by norm_num, le_rfl⟩ 0,
     ord.exists_tower_gen_zero hδ₀ z₀' hzV hzf⟩
  obtain ⟨Λ_d, ⟨T₀⟩⟩ := step2.2
  -- Step 3 (TW1 at generation `0`, Stage 4 upward closure): each `ℬ_μ` is tracked on `P₂` with
  -- package `K^*(0) ≤ K^*`, yielding the top system and `ApproxBoundarySystem`.
  have step3 :
      (ord.KStar 0).Dominates ord.KStarAll ∧
      (∀ idx : Fin (n - S.q + 1),
        (T₀.sys idx).Λ = Λ_d.take (idx.val + 1)) ∧
      Nonempty (W7b.Tracked 2 S_pt (ord.KStar 0) T₀.topRank (n - S.q + 1)) ∧
      Nonempty (ApproxBoundarySystem S_pt (ord.KStar 0).B T₀.topRank (n - S.q + 1)) :=
    ⟨ord.ops.KStar_dominates_KStarAll S (Nat.zero_le _),
     T₀.tw1_multitype,
     ⟨(W7b.towerRg_zero _) ▸ T₀.topSys⟩,
     ⟨T₀.topApproxBoundarySystem⟩⟩
  -- Step 4 (`c87:aux:W7b-fresh-link`): `(TW2)` at generation `0`, `(TW3)`, `(TW4)` for each link
  -- `1 ≤ μ ≤ d - 1`: `H_μ(P̄₂) ⊂ P_{1/2}`, `‖E_μ‖_{C^T(P̄₄)} ≤ C_E^* γ_μ^{1/T}`, `κ_μ ≥ κ_*`.
  have step4 :
      ∀ idx : Fin (n - S.q),
        Set.MapsTo (T₀.H idx) (closedPolydiscR n 2) (polydiscR n (1 / 2)) ∧
        W7b.CTnorm S.T (closedPolydiscR n 4) (T₀.E idx) ≤
          ord.C_E_star * Real.rpow (T₀.γ idx) (1 / (S.T : ℝ)) ∧
        ord.κ_star ≤ T₀.κ idx ∧
        W7b.IsTowerLinkTW2 S.NGammaVal S.T 0 (idx.val + 1) (ord.Ctow 0) ord.C_E_star ord.κ_star
          (Λ_d.take (idx.val + 1)) (T₀.sys idx.castSucc).ψ (T₀.sys idx.succ).ψ
          (T₀.H idx) (T₀.E idx) (T₀.E_inv idx)
          (T₀.Θ_L idx) (T₀.Θ_L_inv idx) (T₀.Θ_R idx) (T₀.Θ_R_inv idx)
          (T₀.γ idx) (T₀.κ idx) ∧
        W7b.IsTowerLinkTW3 2 (T₀.rank idx.castSucc) (idx.val + 1)
          (Λ_d.take (idx.val + 1)) (T₀.sys idx.castSucc).rSys (T₀.sys idx.succ).rSys
          (T₀.sys idx.castSucc).Pi (T₀.sys idx.succ).Pi (T₀.H idx) (T₀.γ idx) (T₀.κ idx) ∧
        W7b.IsTowerLinkTW4 S_pt (Λ_d.take (idx.val + 1))
          (Λ_d[idx.val + 1]'(by rw [T₀.hΛ_d_len]; exact Nat.succ_lt_succ idx.isLt))
          (T₀.lam_prime idx) (T₀.γ idx) := fun idx =>
    ⟨(W7b.towerImgRadius_zero _) ▸ (T₀.tw2 idx).H_mapsTo,
     (T₀.tw2 idx).E_norm,
     (T₀.tw2 idx).κ_mem.1,
     T₀.tw2 idx,
     (W7b.towerRg_zero _) ▸ T₀.tw3 idx,
     T₀.tw4 idx⟩
  -- Step 5 (lexicographic consequence of `(TW4)`): `Λ_d^+ < Λ_μ^{\mathrm{next}}`.
  have step5 :
      ∀ idx : Fin (n - S.q), seqPlus S.T Λ_d < T₀.Λ_next idx :=
    T₀.seqPlus_Λ_d_lt_Λ_next
  exact ⟨Λ_d, T₀, ord.KStar 0, step3.1, step3.2.2.1, step3.2.2.2⟩

end Catlin.C87
