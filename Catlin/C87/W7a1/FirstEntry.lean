import Catlin.C87.W7a1.ApproxBoundarySystem

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-first-entry] For `p + 2 ≤ k ≤ v`, the first entry `L^k_1` of `𝓛_k` lies in
`{L_k, L̄_k}`, the letter counts of `𝓛_k'` are `l^k_μ - δ_{μ k}`, and
`∑_{μ=p+2}^k (l^k_μ - δ_{μ k}) / λ_μ = 1 - 1 / λ_k`. -/
theorem firstEntry {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (sys : ApproxBoundarySystem S B p v)
    (k : Fin n) (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) :
    (∃ b : Bool, sys.w k = (k, b) :: (sys.w k).tail) ∧
    (∀ h0 : 0 < (sys.listLk k).length,
      (sys.listLk k)[0]'h0 = CVField.ofHol (sys.L k) ∨
      (sys.listLk k)[0]'h0 = CVField.ofBar (sys.L k)) ∧
    (∀ μ : Fin n,
      C84.Word.countIdx (sys.w k).tail μ = (sys.w k).countIdx μ - (if μ = k then 1 else 0)) ∧
    (∑ μ : Fin n,
      if p + 1 ≤ μ.val ∧ μ ≤ k then
        (C84.Word.countIdx (sys.w k).tail μ : ℝ) / sys.Λ.getD μ.val 0
      else 0) = 1 - 1 / sys.Λ.getD k.val 0 := by
  have halpha : (sys.w k).IsRangeWord (p + 1) k.val := sys.cl_xi_alpha k hk1 hkv
  have hbeta : (sys.w k).IsOrdered := sys.cl_xi_beta k hk1 hkv
  have hgamma := sys.cl_xi_gamma k hk1 hkv
  -- Step 1: By (xi)(α)–(γ), `μ_1 = k` and hence `L^k_1 ∈ {L_k, L̄_k}`.
  have step1 :
      (∃ b : Bool, sys.w k = (k, b) :: (sys.w k).tail) ∧
      (∀ h0 : 0 < (sys.listLk k).length,
        (sys.listLk k)[0]'h0 = CVField.ofHol (sys.L k) ∨
        (sys.listLk k)[0]'h0 = CVField.ofBar (sys.L k)) := by
    have hfirst : ∃ b : Bool, sys.w k = (k, b) :: (sys.w k).tail := by
      cases hw : sys.w k with
      | nil =>
        have hlen : 2 ≤ ([] : C84.Word n).length := hw ▸ halpha.1
        simp at hlen
      | cons hd tl =>
        rcases hd with ⟨j, b⟩
        have hjk : j ≤ k := (halpha.2 (j, b) (by simp [hw])).2
        have hkj : k ≤ j := by
          cases hfilt : (sys.w k).filter (fun x => decide (x.1 = k)) with
          | nil =>
            have hcnt0 : (sys.w k).countIdx k = 0 := by
              change ((sys.w k).filter (fun x => decide (x.1 = k))).length = 0
              simp [hfilt]
            linarith [hgamma.1]
          | cons x xs =>
            have hx_filt : x ∈ (sys.w k).filter (fun x => decide (x.1 = k)) := by
              simp [hfilt]
            rcases _root_.List.mem_filter.mp hx_filt with ⟨hx_mem, hx_eq⟩
            have hxk : x.1 = k := of_decide_eq_true hx_eq
            rw [hw] at hx_mem
            rcases _root_.List.mem_cons.mp hx_mem with rfl | hx_tl
            · exact hxk.symm.le
            · have hpair : (j :: tl.map Prod.fst).Pairwise (· ≥ ·) := by
                have hb' := hbeta
                unfold C84.Word.IsOrdered at hb'
                rw [hw, _root_.List.map_cons] at hb'
                exact hb'
              have hx_map : k ∈ tl.map Prod.fst :=
                _root_.List.mem_map.mpr ⟨x, hx_tl, hxk⟩
              exact (_root_.List.pairwise_cons.mp hpair).1 k hx_map
        have hj_eq : j = k := le_antisymm hjk hkj
        subst hj_eq
        exact ⟨b, rfl⟩
    refine ⟨hfirst, ?_⟩
    intro h0
    rcases hfirst with ⟨b, hb⟩
    have hlist : sys.listLk k =
        (if b then CVField.ofBar (sys.L k) else CVField.ofHol (sys.L k)) ::
          C84.Word.realize sys.L (sys.w k).tail := by
      unfold ApproxBoundarySystem.listLk
      conv_lhs => rw [hb]
      exact C84.Word.realize_cons sys.L (k, b) (sys.w k).tail
    cases b
    · left
      simp [hlist]
    · right
      simp [hlist]
  -- Step 2: Deleting `L^k_1` lowers `l^k_k` by 1 and leaves the other counts unchanged; by (xi)(γ),
  -- the weighted sum of `𝓛_k'` is `1 - 1 / λ_k`.
  have step2 :
      (∀ μ : Fin n,
        C84.Word.countIdx (sys.w k).tail μ = (sys.w k).countIdx μ - (if μ = k then 1 else 0)) ∧
      (∑ μ : Fin n,
        if p + 1 ≤ μ.val ∧ μ ≤ k then
          (C84.Word.countIdx (sys.w k).tail μ : ℝ) / sys.Λ.getD μ.val 0
        else 0) = 1 - 1 / sys.Λ.getD k.val 0 := by
    rcases step1.1 with ⟨b, hb⟩
    have hcount : ∀ μ : Fin n,
        C84.Word.countIdx (sys.w k).tail μ =
          (sys.w k).countIdx μ - (if μ = k then 1 else 0) := by
      intro μ
      conv_rhs => rw [hb]
      by_cases hμ : μ = k
      · rw [hμ]
        simp [C84.Word.countIdx]
      · have hne : k ≠ μ := Ne.symm hμ
        simp [C84.Word.countIdx, hμ, hne]
    refine ⟨hcount, ?_⟩
    have hterm : ∀ μ : Fin n,
        (if p + 1 ≤ μ.val ∧ μ ≤ k then
          (C84.Word.countIdx (sys.w k).tail μ : ℝ) / sys.Λ.getD μ.val 0
        else 0) =
        (if p + 1 ≤ μ.val ∧ μ ≤ k then
          ((sys.w k).countIdx μ : ℝ) / sys.Λ.getD μ.val 0
        else 0) - (if μ = k then 1 / sys.Λ.getD k.val 0 else 0) := by
      intro μ
      rw [hcount μ]
      by_cases hμ : μ = k
      · rw [hμ]
        simp [hk1]
        rw [Nat.cast_sub hgamma.1, Nat.cast_one, sub_div, one_div]
      · simp [hμ]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hgamma.2, Finset.sum_ite_eq']
    simp
  exact ⟨step1.1, step1.2, step2.1, step2.2⟩

end Catlin.C87
