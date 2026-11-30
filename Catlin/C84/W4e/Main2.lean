import Mathlib
import Catlin.C84.W1a.MainTheorem
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.RkVanish
import Catlin.C84.W1a.BoundarySystemExtend
import Catlin.C84.W1a.Prop21
import Catlin.C84.W4a.Thm22
import Catlin.C84.W4b.InitialSystem

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-main-2] Clause (2) of Catlin 1984's Main Theorem: when `m_{n - q}(z₀) < ∞` (`0 ≤ q ≤ n - 1`), the equimultitype boundary locus near `z₀` lies in an embedded submanifold of constant CR dimension and holomorphic dimension `≤ q` (Catlin 1984, p. 555). -/
theorem main2 ⦃n : ℕ⦄ {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsLocalDefining U₀ r)
    (hpsc : ∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z)
    (z₀ : Cn n) (hz₀ : z₀ ∈ U₀) (hr₀ : r z₀ = 0) :
    MainTheoremClause2 U₀ r z₀ := by
  intro q hq hfin
  have hn : 0 < n := Nat.zero_lt_of_lt hq
  have hpsc_sub : ∀ {V : Set (Cn n)} {z : Cn n},
      IsOpen V → z ∈ V → V ⊆ U₀ → r z = 0 → LeviPscNear V r z := by
    intro V z hV hzV hVU hrz
    obtain ⟨U', hU', hzU', _, hpsc'⟩ := hpsc z (hVU hzV) hrz
    exact ⟨U' ∩ V, hU'.inter hV, ⟨hzU', hzV⟩, Set.inter_subset_right,
      hpsc'.mono Set.inter_subset_left⟩
  -- Step 1: Maximal boundary system `Bw` at `z₀` of rank `p = leviRank r z₀` and `v := max (n - q) (p + 1)`.
  let p : ℕ := leviRank r z₀
  obtain ⟨_, _, _, _, hU₁_sub, _, U₂, w, Bw, hpw, _, hU₂_open, hz₀_U₂, hU₂_sub, hBw_r1, _, hBw_max⟩ :=
    initialSystem hdef hz₀ hr₀
  change Bw.r1 = r at hBw_r1
  let v : ℕ := max (n - q) (p + 1)
  have step1 : p + 1 ≤ v ∧ v ≤ n :=
    ⟨le_max_right _ _, max_le (Nat.sub_le n q) (le_trans Bw.hpv Bw.hvn)⟩
  -- Step 2: `p + 1 ≤ w`.
  have step2 : p + 1 ≤ w := hpw
  -- Step 3: `v ≤ w`, since `m_{n - q}(z₀) < ⊤` while `ℳ(z₀) = 𝒞(ℬ_w)` has `⊤` past `w`.
  have hU₂_sub_U₀ : U₂ ⊆ U₀ := hU₂_sub.trans hU₁_sub
  have hpsc_Bw : LeviPscNear U₂ Bw.r1 z₀ := by
    rw [hBw_r1]
    exact hpsc_sub hU₂_open hz₀_U₂ hU₂_sub_U₀ hr₀
  have hmt_Bw : (multitype r z₀).toTuple = commutatorMultitype Bw := by
    have h := (thm22 Bw hpsc_Bw).2.2 hBw_max
    rwa [hBw_r1] at h
  have step3 : v ≤ w := by
    refine max_le ?_ step2
    by_contra hlt
    have hwnq : w ≤ n - 1 - q := by omega
    let idx : Fin n := ⟨n - 1 - q,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn Nat.zero_lt_one)⟩
    have hget := congrArg (fun T => WeightTuple.get T idx) hmt_Bw
    have hlhs : (multitype r z₀).toTuple.get idx = multitype r z₀ idx := rfl
    have hrhs : (commutatorMultitype Bw).get idx = ⊤ := by
      rw [commutatorMultitype_get]
      exact commutatorEntry_of_ge Bw hwnq
    rw [hlhs, hrhs] at hget
    exact absurd hget (ne_of_lt hfin)
  -- Step 4: Truncate `Bw` to `Bv` of length `v` (`p + 1 ≤ v ≤ n`).
  obtain ⟨Bv, hBv_data⟩ := (BoundarySystem.trunc Bw step1.1 step3).1
  have hBv_r1 : Bv.r1 = r := by
    change Bv.toBoundaryData.r ⟨0, Bv.hn⟩ = r
    rw [hBv_data]
    exact hBw_r1
  have hpsc_Bv : LeviPscNear U₂ Bv.r1 z₀ := by
    rw [hBv_r1]
    exact hpsc_sub hU₂_open hz₀_U₂ hU₂_sub_U₀ hr₀
  have hthm22_Bv := thm22 Bv hpsc_Bv
  -- Step 5: Apply Proposition 2.1 (`prop21`) to `Bv`, setting `M := Mv`.
  obtain ⟨U, hU_open, hz₀_U, hU_sub_U₂, _, hP21_notM, hM_emb, hM_cr, hM_hol, _, _⟩ :=
    prop21 Bv
  let M : Set (Cn n) :=
    {z ∈ U | Bv.r1 z = 0 ∧ ∀ j : Fin n, p + 1 ≤ j.val → j.val < v → Bv.r j z = 0}
  have hU_sub_U₀ : U ⊆ U₀ := hU_sub_U₂.trans hU₂_sub_U₀
  have hM_sub : M ⊆ U ∩ {w ∈ U₀ | r w = 0} := by
    intro z hz
    refine ⟨hz.1, hU_sub_U₀ hz.1, ?_⟩
    rw [← hBv_r1]
    exact hz.2.1
  have hM_isEmb : IsEmbeddedSubmanifold M := ⟨v - p, hM_emb⟩
  have hM_constCR : HasConstCRDim M := hM_cr.hasConstCRDim
  -- Step 6: `holomorphicDim r M = n - v ≤ q`.
  have step6 : holomorphicDim r M ≤ q := by
    have h_eq : holomorphicDim r M = n - v := by
      rw [← hBv_r1]
      exact hM_hol
    rw [h_eq]
    change n - max (n - q) (p + 1) ≤ q
    omega
  -- Step 7: `z₀ ∈ M` by `rkVanish`.
  have step7 : z₀ ∈ M := by
    refine ⟨hz₀_U, Bv.r1_zero, fun j hj1 hjv => ?_⟩
    exact (rkVanish Bv).2 j (Or.inr ⟨hj1, hjv⟩)
  -- Steps 8–14: Every `z ∈ U ∩ {r = 0}` with `ℳ(z) = ℳ(z₀)` lies in `M`.
  have step14 : {z ∈ U ∩ {w ∈ U₀ | r w = 0} | multitype r z = multitype r z₀} ⊆ M := by
    intro z hz
    rcases hz with ⟨⟨hzU, hzU₀, hrz⟩, hmt_z⟩
    by_contra hzM
    -- Step 8: `(A0)` or `(A1)` holds at `z ∈ (U ∩ bΩ) \ M`.
    have hrz_Bv : Bv.r1 z = 0 := by rw [hBv_r1]; exact hrz
    have step8 := hP21_notM z hzU hrz_Bv hzM
    rcases step8 with hA0 | hA1
    · -- Steps 9–11: Case (A0).
      rcases hA0 with ⟨hp_lt, hA0_cmp⟩
      have hp_lt_r : p < leviRank r z := by rwa [← hBv_r1]
      obtain ⟨U₁', _, _, _, hU₁'_sub, _, U₂', v', B', _, _, hU₂'_open, hz_U₂', hU₂'_sub, hB'_r1, _, hB'_max⟩ :=
        initialSystem hdef hzU₀ hrz
      change B'.r1 = r at hB'_r1
      have hv'_ge : p + 2 ≤ v' := by
        have : p + 1 ≤ leviRank r z := hp_lt_r
        have := B'.hpv
        omega
      have hB'_r1_Bv : B'.r1 = Bv.r1 := hB'_r1.trans hBv_r1.symm
      -- Step 9: `(c'₁, ..., c'_{p+2}) < (c₁, ..., c_{p+2})`.
      have step9 :
          WeightTuple.mk (fun i : Fin (p + 2) => commutatorEntry B' i.val) <
            WeightTuple.mk (fun i : Fin (p + 2) =>
              if i.val < v then commutatorEntry Bv i.val else commutatorNextEntry Bv) :=
        hA0_cmp U₂' (leviRank r z) v' hv'_ge B' hB'_r1_Bv
      -- Step 10: The RHS equals `ℳ^{p+2}(z₀)`.
      have hpn2 : p + 2 ≤ n := le_trans hv'_ge B'.hvn
      have step10 :
          WeightTuple.mk (fun i : Fin (p + 2) =>
            if i.val < v then commutatorEntry Bv i.val else commutatorNextEntry Bv) =
          multitypePrefix (p + 2) r z₀ := by
        apply WeightTuple.ext
        intro i
        rw [WeightTuple.get_mk, multitypePrefix,
          Weight.prefixTuple_get_of_lt _ i (lt_of_lt_of_le i.isLt hpn2)]
        by_cases hiv : i.val < v
        · simp only [hiv, ↓reduceIte]
          have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, hiv⟩) hthm22_Bv.1
          rw [commutatorMultitypeV_get, multitypePrefix,
            Weight.prefixTuple_get_of_lt _ ⟨i.val, hiv⟩ (lt_of_lt_of_le i.isLt hpn2),
            hBv_r1] at hget
          exact hget
        · simp only [hiv, ↓reduceIte]
          have hv_eq : v = p + 1 := by
            have := Bv.hpv
            have := i.isLt
            omega
          have hv_lt_n : v < n := by omega
          have hiv_eq : i.val = v := by
            have := i.isLt
            omega
          have hnext : commutatorNextEntry Bv = Bv.toBoundaryData.cStar U₂ (leviRank r z₀) v z₀ := by
            simp [commutatorNextEntry, hv_lt_n]
          have hidx : (⟨v, hv_lt_n⟩ : Fin n) = ⟨i.val, lt_of_lt_of_le i.isLt hpn2⟩ :=
            Fin.ext hiv_eq.symm
          rw [hnext, ← hthm22_Bv.2.1 hv_lt_n, hBv_r1, hidx]
      -- Step 11: The LHS equals `ℳ^{p+2}(z)`, giving `ℳ^{p+2}(z) < ℳ^{p+2}(z₀)` and a contradiction.
      have hpsc_B' : LeviPscNear U₂' B'.r1 z := by
        rw [hB'_r1]
        exact hpsc_sub hU₂'_open hz_U₂' (hU₂'_sub.trans hU₁'_sub) hrz
      have hthm22_B' := (thm22 B' hpsc_B').1
      have h_lhs_eq :
          WeightTuple.mk (fun i : Fin (p + 2) => commutatorEntry B' i.val) =
            multitypePrefix (p + 2) r z := by
        apply WeightTuple.ext
        intro i
        rw [WeightTuple.get_mk, multitypePrefix,
          Weight.prefixTuple_get_of_lt _ i (lt_of_lt_of_le i.isLt hpn2)]
        have hiv' : i.val < v' := lt_of_lt_of_le i.isLt hv'_ge
        have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, hiv'⟩) hthm22_B'
        rw [commutatorMultitypeV_get, multitypePrefix,
          Weight.prefixTuple_get_of_lt _ ⟨i.val, hiv'⟩ (lt_of_lt_of_le i.isLt hpn2),
          hB'_r1] at hget
        exact hget
      have step11 : multitypePrefix (p + 2) r z < multitypePrefix (p + 2) r z₀ := by
        rw [← h_lhs_eq, ← step10]
        exact step9
      dsimp only [multitypePrefix] at step11
      rw [hmt_z] at step11
      exact lt_irrefl _ step11
    · -- Steps 12–13: Case (A1).
      rcases hA1 with ⟨_, k, hpk, hkv, hsys_k, hcstar_k, hA1_cmp⟩
      obtain ⟨Bk, hBk_data⟩ := hsys_k
      have hc_lt_top : Bk.toBoundaryData.cStar U p k.val z < ⊤ := by
        rw [hBk_data]
        exact lt_trans hcstar_k (WithTop.coe_lt_top _)
      obtain ⟨U', B', hU'_open, hz_U', hU'_sub, hB'_r0, _, hB'_L, hB'_rest⟩ :=
        BoundarySystem.extend Bk k.isLt hc_lt_top
      have hB'_r0_Bv : B'.r ⟨0, B'.hn⟩ = Bv.r ⟨0, Bv.hn⟩ := by
        rw [hB'_r0]
        rw [hBk_data]
      have hB'_L_Bv : ∀ j : Fin n, 1 ≤ j.val → j.val < k.val → B'.L j = Bv.L j := by
        intro j hj1 hjk
        rw [hB'_L j hj1 hjk]
        rw [hBk_data]
      have hB'_rest_Bv : ∀ j : Fin n, p + 1 ≤ j.val → j.val < k.val →
          B'.r j = Bv.r j ∧ B'.c j = Bv.c j ∧ B'.w j = Bv.w j ∧ B'.useIm j = Bv.useIm j := by
        intro j hj1 hjk
        have h := hB'_rest j hj1 hjk
        change B'.r j = Bk.toBoundaryData.r j ∧ B'.c j = Bk.toBoundaryData.c j ∧
            B'.w j = Bk.toBoundaryData.w j ∧ B'.useIm j = Bk.toBoundaryData.useIm j at h
        rw [hBk_data] at h
        exact h
      -- Step 12: `(c'₁, ..., c'_k) < (c₁, ..., c_k)`.
      have step12 :
          WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry B' i.val) <
            WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry Bv i.val) :=
        hA1_cmp U' (k.val + 1) le_rfl B' hB'_r0_Bv hB'_L_Bv hB'_rest_Bv
      -- Step 13: LHS is `ℳ^k(z)` and RHS is `ℳ^k(z₀)`, giving `ℳ^k(z) < ℳ^k(z₀)` and a contradiction.
      have hB'_r1 : B'.r1 = r := by
        change B'.r ⟨0, B'.hn⟩ = r
        rw [hB'_r0_Bv]
        exact hBv_r1
      have hU'_sub_U₀ : U' ⊆ U₀ := hU'_sub.trans hU_sub_U₀
      have hpsc_B' : LeviPscNear U' B'.r1 z := by
        rw [hB'_r1]
        exact hpsc_sub hU'_open hz_U' hU'_sub_U₀ hrz
      have hthm22_B' := (thm22 B' hpsc_B').1
      have hkn : k.val + 1 ≤ n := k.isLt
      have h_lhs_eq :
          WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry B' i.val) =
            multitypePrefix (k.val + 1) r z := by
        change commutatorMultitypeV B' = multitypePrefix (k.val + 1) r z
        rw [hthm22_B', hB'_r1]
      have h_rhs_eq :
          WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry Bv i.val) =
            multitypePrefix (k.val + 1) r z₀ := by
        apply WeightTuple.ext
        intro i
        rw [WeightTuple.get_mk, multitypePrefix,
          Weight.prefixTuple_get_of_lt _ i (lt_of_lt_of_le i.isLt hkn)]
        have hiv : i.val < v := lt_of_lt_of_le i.isLt hkv
        have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, hiv⟩) hthm22_Bv.1
        rw [commutatorMultitypeV_get, multitypePrefix,
          Weight.prefixTuple_get_of_lt _ ⟨i.val, hiv⟩ (lt_of_lt_of_le i.isLt hkn),
          hBv_r1] at hget
        exact hget
      have step13 : multitypePrefix (k.val + 1) r z < multitypePrefix (k.val + 1) r z₀ := by
        rw [← h_lhs_eq, ← h_rhs_eq]
        exact step12
      dsimp only [multitypePrefix] at step13
      rw [hmt_z] at step13
      exact lt_irrefl _ step13
  exact ⟨U, M, hU_open, hz₀_U, hM_sub, hM_isEmb, hM_constCR, step6, step7, step14⟩

end Catlin.C84.W4
