import Mathlib
import Catlin.C84.W1a.MainTheorem
import Catlin.C84.W1a.Prop21
import Catlin.C84.W1a.BoundarySystemExtend
import Catlin.C84.W4a.Thm22
import Catlin.C84.W4b.InitialSystem

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem leviPscNear_of_open_mem {n : ℕ} {U₀ U : Set (Cn n)} {r : Cn n → ℝ} {z : Cn n}
    (hpsc : LeviPscNear U₀ r z) (hU : IsOpen U) (hz : z ∈ U) :
    LeviPscNear U r z := by
  rcases hpsc with ⟨V, hV_open, hzV, _, hV_psc⟩
  exact ⟨V ∩ U, hV_open.inter hU, ⟨hzV, hz⟩, Set.inter_subset_right,
    hV_psc.mono Set.inter_subset_left⟩

private theorem weightTuple_lt_of_prefix {n m : ℕ} (hmn : m ≤ n) (f g : ℕ → WithTop ℝ)
    (hlt : WeightTuple.mk (fun i : Fin m => f i.val) <
      WeightTuple.mk (fun i : Fin m => g i.val)) :
    WeightTuple.mk (fun i : Fin n => f i.val) <
      WeightTuple.mk (fun i : Fin n => g i.val) := by
  rw [WeightTuple.lt_iff] at hlt ⊢
  rcases hlt with ⟨k, hprev, hk⟩
  refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt hmn⟩, fun j hj => ?_, hk⟩
  have hj_lt_m : j.val < m := Nat.lt_trans hj k.isLt
  exact hprev ⟨j.val, hj_lt_m⟩ hj

private theorem weightTuple_le_of_prefix_top {n : ℕ} (w : ℕ) (A B : WeightTuple n)
    (hpref : ∀ i : Fin n, i.val < w → A.get i = B.get i)
    (htop : ∀ i : Fin n, w ≤ i.val → B.get i = ⊤) :
    A ≤ B := by
  classical
  rw [WeightTuple.le_iff]
  by_cases hAB : A = B
  · exact Or.inr hAB
  · left
    rw [WeightTuple.lt_iff]
    have hex : ∃ i : Fin n, A.get i ≠ B.get i := by
      by_contra hall
      rw [not_exists] at hall
      exact hAB (WeightTuple.ext fun i => not_not.mp (hall i))
    let S := Finset.univ.filter fun i : Fin n => A.get i ≠ B.get i
    have hSne : S.Nonempty :=
      let ⟨i, hi⟩ := hex
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let k := S.min' hSne
    have hk_ne : A.get k ≠ B.get k := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    refine ⟨k, fun j hj => ?_, ?_⟩
    · by_contra hj_ne
      exact not_le_of_gt hj (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
    · have hkw : w ≤ k.val := by
        by_contra hlt
        exact hk_ne (hpref k (Nat.lt_of_not_ge hlt))
      rw [htop k hkw]
      exact lt_top_iff_ne_top.mpr (by rw [htop k hkw] at hk_ne; exact hk_ne)

private theorem exists_maximal_extension {n : ℕ} {U₀ : Set (Cn n)} {z : Cn n} {p μ : ℕ}
    (Bμ : BoundarySystem n U₀ z p μ) :
    ∃ (U' : Set (Cn n)) (v' : ℕ) (B' : BoundarySystem n U' z p v'),
      μ ≤ v' ∧
      IsOpen U' ∧ z ∈ U' ∧ U' ⊆ U₀ ∧
      B'.r1 = Bμ.r1 ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val < μ → B'.L j = Bμ.L j) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
        B'.r k = Bμ.r k ∧ B'.c k = Bμ.c k ∧ B'.w k = Bμ.w k ∧ B'.useIm k = Bμ.useIm k) ∧
      B'.IsMaximal := by
  have hrec : ∀ (d v : ℕ) (Uv : Set (Cn n)) (Bv : BoundarySystem n Uv z p v),
      n - v ≤ d →
      μ ≤ v →
      IsOpen Uv → z ∈ Uv → Uv ⊆ U₀ →
      Bv.r1 = Bμ.r1 →
      (∀ j : Fin n, 1 ≤ j.val → j.val < μ → Bv.L j = Bμ.L j) →
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
        Bv.r k = Bμ.r k ∧ Bv.c k = Bμ.c k ∧ Bv.w k = Bμ.w k ∧ Bv.useIm k = Bμ.useIm k) →
      ∃ (U' : Set (Cn n)) (v' : ℕ) (B' : BoundarySystem n U' z p v'),
        μ ≤ v' ∧
        IsOpen U' ∧ z ∈ U' ∧ U' ⊆ U₀ ∧
        B'.r1 = Bμ.r1 ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val < μ → B'.L j = Bμ.L j) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
          B'.r k = Bμ.r k ∧ B'.c k = Bμ.c k ∧ B'.w k = Bμ.w k ∧ B'.useIm k = Bμ.useIm k) ∧
        B'.IsMaximal := by
    intro d
    induction d with
    | zero =>
      intro v Uv Bv hdv hμv hUv hzUv hUvU₀ hBvr hBvL hBv_rest
      have hvn : v = n := by
        have := Bv.hvn
        omega
      exact ⟨Uv, v, Bv, hμv, hUv, hzUv, hUvU₀, hBvr, hBvL, hBv_rest, Or.inl hvn⟩
    | succ d ih =>
      intro v Uv Bv hdv hμv hUv hzUv hUvU₀ hBvr hBvL hBv_rest
      by_cases hmax : Bv.IsMaximal
      · exact ⟨Uv, v, Bv, hμv, hUv, hzUv, hUvU₀, hBvr, hBvL, hBv_rest, hmax⟩
      · have hne_n : v ≠ n := fun h => hmax (Or.inl h)
        have hv_lt : v < n := lt_of_le_of_ne Bv.hvn hne_n
        have hc_ne_top : Bv.toBoundaryData.cStar Uv p v z ≠ ⊤ := fun h => hmax (Or.inr h)
        have hc_lt : Bv.toBoundaryData.cStar Uv p v z < ⊤ := lt_top_iff_ne_top.mpr hc_ne_top
        obtain ⟨Uw, Bw, hUw, hzUw, hUwUv, hBwr, _, hBwL, hBw_rest⟩ :=
          BoundarySystem.extend Bv hv_lt hc_lt
        refine ih (v + 1) Uw Bw (by omega) (Nat.le_succ_of_le hμv) hUw hzUw
          (hUwUv.trans hUvU₀) ?_ ?_ ?_
        · exact hBwr.trans hBvr
        · intro j hj1 hjμ
          exact (hBwL j hj1 (lt_of_lt_of_le hjμ hμv)).trans (hBvL j hj1 hjμ)
        · intro k hpk hkμ
          have hk1 := hBw_rest k hpk (lt_of_lt_of_le hkμ hμv)
          have hk2 := hBv_rest k hpk hkμ
          exact ⟨hk1.1.trans hk2.1, hk1.2.1.trans hk2.2.1,
            hk1.2.2.1.trans hk2.2.2.1, hk1.2.2.2.trans hk2.2.2.2⟩
  exact hrec (n - μ) μ U₀ Bμ le_rfl le_rfl Bμ.isOpen_ambient Bμ.hz₀ Set.Subset.rfl rfl
    (fun _ _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)

/-- [c84:aux:W4-main-1] Clause (1) of Catlin 1984's Main Theorem: upper semicontinuity of the multitype `𝓜(z) ≤ 𝓜(z₀)` along the pseudoconvex boundary near `z₀` (Catlin 1984, p. 555). -/
theorem main1 ⦃n : ℕ⦄ {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsLocalDefining U₀ r)
    (hpsc : ∀ z ∈ U₀, r z = 0 → LeviPscNear U₀ r z)
    (z₀ : Cn n) (hz₀ : z₀ ∈ U₀) (hr₀ : r z₀ = 0) :
    MainTheoremClause1 U₀ r z₀ := by
  let p : ℕ := leviRank r z₀
  obtain ⟨U₁, B₀, _, _, hU₁_sub, _, U₂, w, Bw, hpw, _, hU₂_open, hz₀_U₂, hU₂_sub,
    hBw_r, _, hBw_max⟩ := initialSystem hdef hz₀ hr₀
  -- Step 1: 𝓜(z₀) = 𝒞(ℬ_w) for a maximal boundary system ℬ_w of rank p at z₀.
  have step1 : (multitype r z₀).toTuple = commutatorMultitype Bw := by
    have hpsc_Bw : LeviPscNear U₂ Bw.r1 z₀ := by
      rw [hBw_r]
      exact leviPscNear_of_open_mem (hpsc z₀ hz₀ hr₀) hU₂_open hz₀_U₂
    simpa [hBw_r] using (thm22 Bw hpsc_Bw).2.2 hBw_max
  -- Step 2: Neighbourhood U from Prop 2.1, and 𝓜(z) = 𝒞(ℬ') for maximal systems ℬ' at z (plus existence & extension).
  obtain ⟨U, hU_open, hz₀_U, _, hprop⟩ := prop21 Bw
  dsimp only at hprop
  rcases hprop with ⟨hCases, _, _, _, _, _, _⟩
  have step2 :
      (∀ z ∈ U ∩ {y ∈ U₀ | r y = 0}, ∀ (U' : Set (Cn n)) (p' v' : ℕ)
        (B' : BoundarySystem n U' z p' v'),
        B'.r1 = r → B'.IsMaximal → (multitype r z).toTuple = commutatorMultitype B') ∧
      (∀ z ∈ U ∩ {y ∈ U₀ | r y = 0},
        (∃ (U' : Set (Cn n)) (v' : ℕ) (B' : BoundarySystem n U' z (leviRank r z) v'),
          leviRank r z + 1 ≤ v' ∧ B'.r1 = r ∧ B'.IsMaximal) ∧
        (∀ (U_B : Set (Cn n)) (p' μ : ℕ) (Bμ : BoundarySystem n U_B z p' μ),
          ∃ (U' : Set (Cn n)) (v' : ℕ) (B' : BoundarySystem n U' z p' v'),
            μ ≤ v' ∧
            B'.r1 = Bμ.r1 ∧
            (∀ j : Fin n, 1 ≤ j.val → j.val < μ → B'.L j = Bμ.L j) ∧
            (∀ k : Fin n, p' + 1 ≤ k.val → k.val < μ →
              B'.r k = Bμ.r k ∧ B'.c k = Bμ.c k ∧ B'.w k = Bμ.w k ∧ B'.useIm k = Bμ.useIm k) ∧
            B'.IsMaximal)) := by
    refine ⟨?_, ?_⟩
    · intro z hz U' p' v' B' hB'r hB'max
      have hpsc' : LeviPscNear U' B'.r1 z :=
        hB'r ▸ leviPscNear_of_open_mem (hpsc z hz.2.1 hz.2.2) B'.isOpen_ambient B'.hz₀
      simpa [hB'r] using (thm22 B' hpsc').2.2 hB'max
    · intro z hz
      refine ⟨?_, ?_⟩
      · obtain ⟨_, _, _, _, _, _, U', v', B', hp'v', _, _, _, _, hB'r, _, hB'max⟩ :=
          initialSystem hdef hz.2.1 hz.2.2
        exact ⟨U', v', B', hp'v', hB'r, hB'max⟩
      · intro U_B p' μ Bμ
        obtain ⟨U', v', B', hμv', _, _, _, hB'r, hB'L, hB'rest, hB'max⟩ :=
          exists_maximal_extension Bμ
        exact ⟨U', v', B', hμv', hB'r, hB'L, hB'rest, hB'max⟩
  -- Step 3: Case (A0) gives 𝓜(z) < 𝓜(z₀).
  have step3 : ∀ z ∈ U ∩ {y ∈ U₀ | r y = 0},
      (p < leviRank Bw.r1 z ∧
        ∀ (U' : Set (Cn n)) (p' v' : ℕ), p + 2 ≤ v' →
          ∀ B' : BoundarySystem n U' z p' v', B'.r1 = Bw.r1 →
            WeightTuple.mk (fun i : Fin (p + 2) => commutatorEntry B' i.val) <
              WeightTuple.mk (fun i : Fin (p + 2) =>
                if i.val < w then commutatorEntry Bw i.val else commutatorNextEntry Bw)) →
      multitype r z < multitype r z₀ := by
    intro z hz ⟨hp_lt, hlex⟩
    obtain ⟨U', v', B', hp'v', hB'r, hB'max⟩ := (step2.2 z hz).1
    have hrank_lt : p < leviRank r z := by rwa [← hBw_r]
    have hp2_v' : p + 2 ≤ v' := by omega
    have hp2_n : p + 2 ≤ n := le_trans hp2_v' B'.hvn
    have hlt_pref := hlex U' (leviRank r z) v' hp2_v' B' (hB'r.trans hBw_r.symm)
    have hrhs_eq :
        (fun i : Fin (p + 2) =>
          if i.val < w then commutatorEntry Bw i.val else commutatorNextEntry Bw) =
        (fun i : Fin (p + 2) => commutatorEntry Bw i.val) := by
      funext i
      by_cases hiw : i.val < w
      · rw [ite_eq_left hiw]
      · rw [ite_eq_right hiw]
        rw [(BoundarySystem.isMaximal_iff_nextEntry_eq_top Bw).mp hBw_max,
          commutatorEntry_of_ge Bw (Nat.le_of_not_lt hiw)]
    rw [hrhs_eq] at hlt_pref
    have hlt_full : commutatorMultitype B' < commutatorMultitype Bw :=
      weightTuple_lt_of_prefix hp2_n _ _ hlt_pref
    rw [Weight.lt_def, step2.1 z hz U' (leviRank r z) v' B' hB'r hB'max, step1]
    exact hlt_full
  -- Step 4: Case (A1) gives 𝓜(z) < 𝓜(z₀).
  have step4 : ∀ z ∈ U ∩ {y ∈ U₀ | r y = 0},
      (leviRank Bw.r1 z = p ∧
        ∃ k : Fin n, p + 1 ≤ k.val ∧ k.val < w ∧
          Bw.toBoundaryData.IsSystemAt U z p k.val ∧
          Bw.toBoundaryData.cStar U p k.val z < ((Bw.c k : ℝ) : WithTop ℝ) ∧
          ∀ (U' : Set (Cn n)) (v' : ℕ), k.val + 1 ≤ v' →
            ∀ B' : BoundarySystem n U' z p v',
              B'.r ⟨0, B'.hn⟩ = Bw.r ⟨0, Bw.hn⟩ →
              (∀ j : Fin n, 1 ≤ j.val → j.val < k.val → B'.L j = Bw.L j) →
              (∀ j : Fin n, p + 1 ≤ j.val → j.val < k.val →
                B'.r j = Bw.r j ∧ B'.c j = Bw.c j ∧ B'.w j = Bw.w j ∧
                  B'.useIm j = Bw.useIm j) →
              WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry B' i.val) <
                WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry Bw i.val)) →
      multitype r z < multitype r z₀ := by
    intro z hz ⟨_, k, hpk, _, ⟨Bk, hBk⟩, hcstar_lt, hlex⟩
    have hcstar_Bk_lt : Bk.toBoundaryData.cStar U p k.val z < ⊤ := by
      rw [hBk]
      exact lt_trans hcstar_lt (WithTop.coe_lt_top (Bw.c k))
    obtain ⟨Uk1, Bk1, _, _, _, hBk1_r0, _, hBk1_L, hBk1_rest⟩ :=
      BoundarySystem.extend Bk k.isLt hcstar_Bk_lt
    obtain ⟨U', v', B', hk1_v', hB'r1, hB'L, hB'rest, hB'max⟩ :=
      (step2.2 z hz).2 Uk1 p (k.val + 1) Bk1
    have hBk_r : Bk.r = Bw.r := congrArg BoundaryData.r hBk
    have hBk_L : Bk.L = Bw.L := congrArg BoundaryData.L hBk
    have hBk_c : Bk.c = Bw.c := congrArg BoundaryData.c hBk
    have hBk_w : Bk.w = Bw.w := congrArg BoundaryData.w hBk
    have hBk_useIm : Bk.useIm = Bw.useIm := congrArg BoundaryData.useIm hBk
    have hB'r0 : B'.r ⟨0, B'.hn⟩ = Bw.r ⟨0, Bw.hn⟩ := by
      change B'.r1 = Bw.r ⟨0, Bw.hn⟩
      rw [hB'r1]
      change Bk1.r ⟨0, Bk1.hn⟩ = Bw.r ⟨0, Bw.hn⟩
      rw [hBk1_r0, hBk_r]
    have hB'r_eq : B'.r1 = r := by
      change B'.r ⟨0, B'.hn⟩ = r
      rw [hB'r0]
      exact hBw_r
    have hB'L_lt : ∀ j : Fin n, 1 ≤ j.val → j.val < k.val → B'.L j = Bw.L j := by
      intro j hj1 hjk
      rw [hB'L j hj1 (Nat.lt_succ_of_lt hjk), hBk1_L j hj1 hjk, hBk_L]
    have hB'rest_lt : ∀ j : Fin n, p + 1 ≤ j.val → j.val < k.val →
        B'.r j = Bw.r j ∧ B'.c j = Bw.c j ∧ B'.w j = Bw.w j ∧ B'.useIm j = Bw.useIm j := by
      intro j hpj hjk
      have h1 := hB'rest j hpj (Nat.lt_succ_of_lt hjk)
      have h2 := hBk1_rest j hpj hjk
      refine ⟨h1.1.trans (h2.1.trans (congrFun hBk_r j)),
        h1.2.1.trans (h2.2.1.trans (congrFun hBk_c j)),
        h1.2.2.1.trans (h2.2.2.1.trans (congrFun hBk_w j)),
        h1.2.2.2.trans (h2.2.2.2.trans (congrFun hBk_useIm j))⟩
    have hlt_pref := hlex U' v' hk1_v' B' hB'r0 hB'L_lt hB'rest_lt
    have hlt_full : commutatorMultitype B' < commutatorMultitype Bw :=
      weightTuple_lt_of_prefix (Nat.succ_le_of_lt k.isLt) _ _ hlt_pref
    rw [Weight.lt_def, step2.1 z hz U' p v' B' hB'r_eq hB'max, step1]
    exact hlt_full
  -- Step 5: Case (B) gives 𝓜(z) ≤ 𝓜(z₀).
  have step5 : ∀ z ∈ U ∩ {y ∈ U₀ | r y = 0},
      (leviRank Bw.r1 z = p ∧
        Bw.toBoundaryData.IsSystemAt U z p w ∧
        z ∈ {y ∈ U | Bw.r1 y = 0 ∧ ∀ j : Fin n, p + 1 ≤ j.val → j.val < w → Bw.r j y = 0}) →
      multitype r z ≤ multitype r z₀ := by
    intro z hz ⟨_, ⟨Bw_z, hBw_z⟩, _⟩
    obtain ⟨U', v', B', hw_v', hB'r1, _, hB'rest, hB'max⟩ :=
      (step2.2 z hz).2 U p w Bw_z
    have hBw_z_r : Bw_z.r = Bw.r := congrArg BoundaryData.r hBw_z
    have hBw_z_c : Bw_z.c = Bw.c := congrArg BoundaryData.c hBw_z
    have hB'r_eq : B'.r1 = r := by
      rw [hB'r1]
      change Bw_z.r ⟨0, Bw_z.hn⟩ = r
      rw [hBw_z_r]
      exact hBw_r
    have hle_full : commutatorMultitype B' ≤ commutatorMultitype Bw := by
      refine weightTuple_le_of_prefix_top w (commutatorMultitype B') (commutatorMultitype Bw) ?_ ?_
      · intro i hiw
        simp only [commutatorMultitype_get]
        by_cases hi0 : i.val = 0
        · rw [hi0, commutatorEntry_zero, commutatorEntry_zero]
        · by_cases hip : i.val ≤ p
          · rw [commutatorEntry_of_le_p B' (Nat.pos_of_ne_zero hi0) hip,
              commutatorEntry_of_le_p Bw (Nat.pos_of_ne_zero hi0) hip]
          · have hpi : p + 1 ≤ i.val := by omega
            have hi_v' : i.val < v' := lt_of_lt_of_le hiw hw_v'
            rw [commutatorEntry_of_between B' i hpi hi_v',
              commutatorEntry_of_between Bw i hpi hiw,
              (hB'rest i hpi hiw).2.1, hBw_z_c]
      · intro i hwi
        simp only [commutatorMultitype_get]
        exact commutatorEntry_of_ge Bw hwi
    rw [Weight.le_def, step2.1 z hz U' p v' B' hB'r_eq hB'max, step1]
    exact hle_full
  refine ⟨U, hU_open, hz₀_U, fun z hz => ?_⟩
  rcases hCases z hz.1 (hBw_r.symm ▸ hz.2.2) with hA0 | hA1 | hB
  · exact le_of_lt (step3 z hz hA0)
  · exact le_of_lt (step4 z hz hA1)
  · exact step5 z hz hB

end Catlin.C84.W4
