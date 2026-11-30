import Catlin.C87.W6a.Invariance
import Catlin.Standard.Calculus.MeanValue
import Catlin.Standard.Psh.PshHolomorphicPullback
import Catlin.C87.W6d.Thm34Uniform
import Catlin.C87.W7a1.DerivBounds
import Catlin.C87.W7a2.Lem51
import Catlin.C87.W7a2.CandidatesFacts
import Catlin.C87.W7a2.Prop53
import Catlin.C87.W7a3.DeltaSix
import Catlin.C87.W7a3.Prop63
import Catlin.C87.W7a3.Prop65
import Catlin.C87.W7ba.Def41Bridge
import Catlin.C87.W7ba.InClass
import Catlin.C87.W7ba.InterfaceW7a
import Catlin.C87.W7bb.Initial
import Catlin.C87.W7bb.NearIdComp
import Catlin.C87.W7bb.NormalPureJet
import Catlin.C87.W7bb.TailDisc
import Catlin.C87.W7bb.Thm73
import Catlin.C87.W7bb.Thm74
import Catlin.C87.W7bc.ConstantOrder
import Catlin.C87.W7bc.Lift
import Catlin.C87.W7bc.Renormalize
import Catlin.C87.W7bc.Thm81
import Catlin.C87.W7bc.Thm82
import Catlin.C87.W7bc.Transfer
import Catlin.C87.W8b.ScaleFacts
import Catlin.C87.W8b.SystemSupply

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W8

private noncomputable def supplyStanding {n : ℕ} (S : Setting n)
    (hDq : Catlin.C87.Dq S.r S.z₀ S.q < ⊤) (hn : 2 ≤ n) (hq : S.q ≤ n - 1) :
    Catlin.C87.W7b.standing n where
  q := S.q
  two_le_n := hn
  one_le_q := S.hq_pos
  q_le_n_sub_one := hq
  Ω := S.Ω
  U₀ := S.U₀
  r := S.r
  isDefiningOn := S.isDefiningOn
  leviPscOn := S.leviPscOn
  z₀ := S.z₀
  z₀_mem_U₀ := S.z₀_mem_U₀
  z₀_mem_frontier := S.z₀_mem_frontier
  Dq_lt_top := hDq

private noncomputable def towerLWClass {n : ℕ} {S₇ : Catlin.C87.W7b.standing n}
    (ord : Catlin.C87.W7b.constantOrder S₇) : LWClass :=
  let B := ord.KStarAll.B
  let C_der : ℝ := max (B.C 1) (max (B.C 2) (B.C 3)) + (n : ℝ) + 2
  { C_N := max B.CSharp C_der
    c_N := min B.c_iii B.CSharp⁻¹
    c_D := 1
    one_le_C_N := B.one_le_CSharp.trans (le_max_left _ _)
    c_N_pos := lt_min B.c_iii_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one B.one_le_CSharp))
    c_N_le_one := (min_le_left _ _).trans B.c_iii_le_one
    c_D_pos := zero_lt_one }

private theorem supply_of_constantOrder {n : ℕ} (S : Setting n)
    (hDq : Catlin.C87.Dq S.r S.z₀ S.q < ⊤) (hn : 2 ≤ n) (hq : S.q ≤ n - 1)
    (ord : Catlin.C87.W7b.constantOrder (supplyStanding S hDq hn hq)) :
    let s₀ : ℝ := min ord.δ₀_star (1 / 2)
    ∃ (K : LWClass) (sup : SystemSupply S S.T K ord.V s₀),
      K.c_D = 1 ∧
      ∀ {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) s₀) {γ : ℕ},
        γ ≤ topCountL n S.q S.T →
        ∀ {p : Cn n} {Θ : _root_.List ℝ},
          sup.Sys s γ p Θ ↔
            ∃ (hpV : p ∈ ord.V) (hpf : p ∈ frontier S.Ω) (g : ℕ),
              g ≤ γ ∧
              Nonempty
                (ord.TowerAt ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ p hpV hpf g Θ) := by
  intro s₀
  let S₇ := supplyStanding S hDq hn hq
  let K : LWClass := towerLWClass ord
  let Sys : ℝ → ℕ → Cn n → _root_.List ℝ → Prop := fun s γ p Θ =>
    ∃ (hs : s ∈ Set.Ioc (0 : ℝ) s₀) (hpV : p ∈ ord.V) (hpf : p ∈ frontier S.Ω) (g : ℕ),
      g ≤ γ ∧
      Nonempty (ord.TowerAt ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ p hpV hpf g Θ)
  -- Step 1 (Order of choices): `ord.V`, `s₀ = min δ₀^* (1/2) ∈ (0, 1)`, `2 ≤ S.T`.
  have step1 :
      2 ≤ S.T ∧ IsOpen ord.V ∧ S.z₀ ∈ ord.V ∧ ord.V ⊆ S.U₀ ∧ 0 < s₀ ∧ s₀ < 1 :=
    ⟨S.two_le_T, ord.isOpen_V, ord.z₀_mem_V, ord.V_subset_U₀,
      lt_min ord.δ₀_star_pos (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  -- Step 2: `L = |Γ'_d(T)| ≤ |Γ'(T)| = N_Γ`, and any tower has `Λ_d ∈ Γ'_d(T)`.
  have step2 :
      topCountL n S.q S.T ≤ S₇.NGammaVal ∧
      ∀ {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
        {p : Cn n} {hpV : p ∈ ord.V} {hpf : p ∈ frontier S.Ω}
        {g : ℕ} {Θ : _root_.List ℝ},
        ord.TowerAt hδ₀ p hpV hpf g Θ → Θ ∈ gammaPrimeTop n S.q S.T := by
    refine ⟨?_, ?_⟩
    · change (gammaPrimeTopFinset n S.q S.T).card ≤ (GammaPrime n S.q S.T).ncard
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (GammaPrime_finite n S.q S.T)
      intro Λ hΛ
      rw [Finset.mem_coe, mem_gammaPrimeTopFinset] at hΛ
      exact hΛ.1
    · intro δ₀ hδ₀ p hpV hpf g Θ T₀
      exact ⟨T₀.hΛ_d_mem, T₀.hΛ_d_len⟩
  -- Step 3 (SYS1): every `p ∈ bΩ ∩ V` carries a generation-`0` tower.
  have step3 :
      ∀ {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) s₀), ∀ p ∈ frontier S.Ω ∩ ord.V,
        ∃ Θ ∈ gammaPrimeTop n S.q S.T, Sys s 0 p Θ := by
    intro s hs p ⟨hpf, hpV⟩
    let hδ₀ : s ∈ Set.Ioc (0 : ℝ) ord.δ₀_star := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    obtain ⟨Θ, ⟨T₀⟩⟩ := ord.stage8Concl.thm74 hδ₀ p hpV hpf
    exact ⟨Θ, step2.2 hδ₀ T₀, hs, hpV, hpf, 0, le_rfl, ⟨T₀⟩⟩
  -- Step 4 (LW1)-(LW4): top system `ℬ_d` of a tower gives `LWData` fields up to `(LW5)`.
  have step4 :
      ∀ {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) s₀) {γ : ℕ}
        (hγ : γ < topCountL n S.q S.T) {a : Cn n} {Θ : _root_.List ℝ}
        (haΘ : Sys s γ a Θ)
        (P : Set (Cn n)) (hP_sub : P ⊆ frontier S.Ω)
        (hdrop : ∀ {hpV : a ∈ ord.V} {hpf : a ∈ frontier S.Ω} {g : ℕ}
          (T₀ : ord.TowerAt ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ a hpV hpf g Θ),
          g ≤ γ →
          ∀ w' ∈ unitPolydisc n,
            T₀.topSys.ψ w' ∈ frontier S.Ω →
            ‖T₀.topSys.ψ w' - a‖ < Real.rpow (scales n S.q S.T s (listPlus S.T Θ)) ((1 : ℝ) / 2) →
            K.c_D * (scales n S.q S.T s (listPlus S.T Θ)) ^ 4 ≤
              maxAbsRk T₀.topRank S.d T₀.topSys.rSys w' →
            T₀.topSys.ψ w' ∈ P),
        Nonempty (LWData S K a (scales n S.q S.T s (listPlus S.T Θ)) P) := by
    intro s hs γ _ a Θ ⟨_, haV, haf, g, hgγ, ⟨T₀⟩⟩ P hP_sub hdrop
    let hδ₀ : s ∈ Set.Ioc (0 : ℝ) ord.δ₀_star := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    let sys := (T₀.topSys.mono_package (ord.ops.KStar_dominates_KStarAll S₇ T₀.hg)).toApproxBoundarySystem
    let B := ord.KStarAll.B
    have hδ_pos : 0 < scales n S.q S.T s (listPlus S.T Θ) := scales_pos hs.1 _
    have hs_le_one : s ≤ 1 := (hs.2.trans (min_le_right _ _)).trans (by norm_num)
    have hδ_le_one : scales n S.q S.T s (listPlus S.T Θ) ≤ 1 :=
      (scales_le_self (le_trans (by decide) step1.1) hs.1.le hs_le_one _).trans hs_le_one
    have hCSharp_pos : 0 < B.CSharp := lt_of_lt_of_le zero_lt_one B.one_le_CSharp
    have hC_der_le : max (B.C 1) (max (B.C 2) (B.C 3)) + (n : ℝ) + 2 ≤ K.C_N :=
      le_max_right _ _
    have hCSharp_le : B.CSharp ≤ K.C_N := le_max_left _ _
    have hCiii_le : B.C_iii ≤ K.C_N := (le_max_left B.C_iii B.C_ord).trans hCSharp_le
    have hCord_le : B.C_ord ≤ K.C_N := (le_max_right B.C_iii B.C_ord).trans hCSharp_le
    have hciii_ge : K.c_N ≤ B.c_iii := min_le_left _ _
    have hc_inv_ge : K.c_N ≤ B.CSharp⁻¹ := min_le_right _ _
    have hderiv_le : ∀ {m : ℕ}, 1 ≤ m → m ≤ 3 → B.C m + (n : ℝ) + 2 ≤ K.C_N := by
      intro m hm1 hm3
      have hm_le : B.C m ≤ max (B.C 1) (max (B.C 2) (B.C 3)) := by
        interval_cases m
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      linarith
    refine ⟨{
      a_mem_frontier := haf
      a_mem_U₀ := ord.V_subset_U₀ haV
      δ_pos := hδ_pos
      δ_le_one := hδ_le_one
      P_sub_frontier := hP_sub
      p := T₀.topRank
      hp := by
        have hpv := sys.hpv
        change T₀.topRank + 1 ≤ S.d at hpv
        omega
      ψ := sys.ψ
      hol_ψ := sys.cl_ii_hol_ψ.differentiableOn
      injOn_ψ := fun x _ y _ h => by
        have hx := sys.cl_ii_leftInv x
        have hy := sys.cl_ii_leftInv y
        rw [← hx, ← hy, h]
      mapsTo_ψ := sys.cl_ii_mapsTo
      det_ne_zero := fun w hw =>
        norm_pos_iff.mp (lt_of_lt_of_le (mul_pos B.c_iii_pos sys.prod_M_pos) (sys.cl_iii_e w hw).1)
      ψ_zero := sys.cl_ii_origin
      M := sys.M
      M_lower := fun j => by
        have hΛ_eq : sys.Λ = Θ := T₀.topSys_Λ
        have ha1 : Real.rpow (scales n S.q S.T s (listPlus S.T Θ)) (1 / 4 : ℝ) ≤
            sys.M ⟨0, S.n_pos⟩ := by
          have h0 := sys.cl_iii_a.1
          rw [hΛ_eq] at h0
          exact h0
        have hord := sys.cl_iii_c ⟨0, S.n_pos⟩ j (Nat.zero_le _)
        have hMj_nn : 0 ≤ sys.M j := (sys.M_pos j).le
        have hSharp_mul :
            Real.rpow (scales n S.q S.T s (listPlus S.T Θ)) (1 / 4 : ℝ) ≤ B.CSharp * sys.M j :=
          ha1.trans (hord.trans (mul_le_mul_of_nonneg_right (le_max_right B.C_iii B.C_ord) hMj_nn))
        have hinv_le : B.CSharp⁻¹ * Real.rpow (scales n S.q S.T s (listPlus S.T Θ)) (1 / 4 : ℝ) ≤
            sys.M j := by
          have := mul_le_mul_of_nonneg_left hSharp_mul (inv_nonneg.mpr hCSharp_pos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hCSharp_pos.ne', one_mul] at this
        have hrp_nn : 0 ≤ Real.rpow (scales n S.q S.T s (listPlus S.T Θ)) (1 / 4 : ℝ) :=
          Real.rpow_nonneg hδ_pos.le _
        exact (mul_le_mul_of_nonneg_right hc_inv_ge hrp_nn).trans hinv_le
      M_upper := fun j => (sys.cl_iii_a.2 j).trans K.one_le_C_N
      dz_ψ_le := fun i j w hw =>
        (sys.cl_iii_d i j w hw).trans (mul_le_mul_of_nonneg_right hCiii_le (sys.M_pos j).le)
      det_ge := fun w hw =>
        (mul_le_mul_of_nonneg_right hciii_ge sys.prod_M_pos.le).trans (sys.cl_iii_e w hw).1
      r₁ := sys.r1
      rk := sys.rSys
      h_ψ := fun _ => sys.κ⁻¹
      R₁ := sys.R₁
      Rk := sys.Rk
      smooth_r₁ := sys.smooth_r1
      smooth_rk := sys.smooth_rk
      smooth_h_ψ := contDiffOn_const
      h_ψ_pos := fun _ _ => inv_pos.mpr sys.cl_ii_κ_pos
      r₁_eq_mul := sys.cl_ii_r1
      wirt_r₁_le := fun α β h1 h3 w hw =>
        (Catlin.C87.derivBounds sys α β hw).1.trans (hderiv_le h1 h3)
      wirt_rk_le := fun k hk1 hk2 α β h1 h3 w hw =>
        ((Catlin.C87.derivBounds sys α β hw).2 k hk1 hk2).trans (hderiv_le h1 h3)
      r₁_decomp := sys.cl_v_eq
      R₁_zero := sys.cl_v_zero
      dz_R₁_zero := sys.dz_R1_zero
      dz_dzbar_R₁_zero := fun j k hj1 hjp hjk => by
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact sys.cl_v_b j hj1 hjp
        · have hT1 : 1 ≤ S.T - 1 := by have := S.two_le_T; omega
          have hz : ∀ i : Fin n, i ≤ j → unitMidx k i = 0 := fun i hij => by
            have hik : i ≠ k := ne_of_lt (lt_of_le_of_lt hij hlt)
            simp [unitMidx, Pi.single_eq_of_ne hik]
          rw [← wirt_unitMidx_left k (dzbar j (cplx sys.R₁))]
          exact sys.cl_v_c j (unitMidx k) hj1 hjp (by rw [midxAbs_unitMidx]; exact hT1) hz
      rk_decomp := sys.cl_vi_eq
      dz_Rk_zero := fun k j hk1 hk2 hkj => by
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · exact sys.cl_vi_b k hk1 hk2
        · have hT1 : 1 ≤ S.T := le_trans (by decide) S.two_le_T
          have hz : ∀ i : Fin n, i ≤ k → unitMidx j i = 0 := fun i hik => by
            have hij : i ≠ j := ne_of_lt (lt_of_le_of_lt hik hlt)
            simp [unitMidx, Pi.single_eq_of_ne hij]
          rw [← wirt_unitMidx_left j (cplx (sys.Rk k))]
          exact sys.cl_vi_a k hk1 hk2 (unitMidx j)
            (by rw [midxAbs_unitMidx]) (by rw [midxAbs_unitMidx]; exact hT1) hz
      drop := fun w' hw' hwf hdist hmax => hdrop T₀ hgγ w' hw' hwf hdist hmax }⟩
  -- Step 5 (LW5): drop set `P^s_γ(Θ)` holds via `Thm81` & `Thm82`.
  have step5 :
      ∀ {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) s₀) {γ : ℕ}
        (hγ : γ < topCountL n S.q S.T) {a : Cn n} {Θ : _root_.List ℝ}
        {hpV : a ∈ ord.V} {hpf : a ∈ frontier S.Ω} {g : ℕ}
        (T₀ : ord.TowerAt ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ a hpV hpf g Θ),
        g ≤ γ →
        ∀ w' ∈ unitPolydisc n,
          T₀.topSys.ψ w' ∈ frontier S.Ω →
          ‖T₀.topSys.ψ w' - a‖ < Real.rpow (scales n S.q S.T s (listPlus S.T Θ)) ((1 : ℝ) / 2) →
          K.c_D * (scales n S.q S.T s (listPlus S.T Θ)) ^ 4 ≤
            maxAbsRk T₀.topRank S.d T₀.topSys.rSys w' →
          T₀.topSys.ψ w' ∈ sysDropSet S S.T ord.V Sys s γ Θ := by
    intro s hs γ hγ a Θ haV haf g T₀ hgγ w' _ hz'f hdist hmax
    let z' : Cn n := T₀.topSys.ψ w'
    by_cases hz'V : z' ∈ ord.V
    · let hδ₀ : s ∈ Set.Ioc (0 : ℝ) ord.δ₀_star := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      have hg_lt : g < S₇.NGammaVal := lt_of_le_of_lt hgγ (lt_of_lt_of_le hγ step2.1)
      have hδ_pos : 0 < scales n S.q S.T s (listPlus S.T Θ) := scales_pos hs.1 _
      have hpow_pos : 0 < K.c_D * (scales n S.q S.T s (listPlus S.T Θ)) ^ 4 := by
        have hcD : K.c_D = 1 := rfl
        rw [hcD, one_mul]
        exact pow_pos hδ_pos 4
      obtain ⟨i, hi_mem, hi_ge⟩ := (le_maxAbsRk_iff_exists hpow_pos).mp hmax
      rw [mem_indexSetI] at hi_mem
      have hcD : K.c_D = 1 := rfl
      rw [hcD, one_mul] at hi_ge
      have hw'_eq : T₀.topSys.ψInv z' = w' := T₀.topSys.cl_ii_leftInv w'
      have hi_ge' :
          ((ord.standingAt hδ₀ a haV haf).delta (seqPlus S₇.T Θ)) ^ 4 ≤
            |T₀.topSys.rSys i (T₀.topSys.ψInv z')| := by
        rw [hw'_eq]
        exact hi_ge
      obtain ⟨Λ_d', _, ⟨T'⟩, hdrop_lt⟩ :=
        ord.stage8Concl.thm81_82 hδ₀ haV haf hg_lt T₀ hz'V hz'f hdist
      have hlt : Λ_d' < Θ := hdrop_lt ⟨i, hi_mem.1, hi_mem.2, hi_ge'⟩
      refine Or.inl ⟨⟨hz'f, hz'V⟩, Λ_d', step2.2 hδ₀ T', hlt, hs, hz'V, hz'f, g + 1,
        Nat.succ_le_succ hgγ, ⟨T'⟩⟩
    · exact Or.inr ⟨hz'f, hz'V⟩
  have sys_mem :
      ∀ {s : ℝ}, s ∈ Set.Ioc 0 s₀ → ∀ {γ : ℕ}, γ ≤ topCountL n S.q S.T →
        ∀ {p : Cn n} {Θ : _root_.List ℝ}, Sys s γ p Θ →
          p ∈ frontier S.Ω ∩ ord.V ∧ Θ ∈ gammaPrimeTop n S.q S.T := by
    intro s hs γ _ p Θ ⟨_, hpV, hpf, g, _, ⟨T₀⟩⟩
    exact ⟨⟨hpf, hpV⟩, step2.2 _ T₀⟩
  let sup : SystemSupply S S.T K ord.V s₀ :=
    { two_le_T := step1.1
      isOpen_V_s := step1.2.1
      V_s_sub_U₀ := step1.2.2.2.1
      z₀_mem_V_s := step1.2.2.1
      s₀_pos := step1.2.2.2.2.1
      s₀_lt_one := step1.2.2.2.2.2
      Sys := Sys
      sys_mem := sys_mem
      sys1 := fun {s} hs p hp => step3 hs p hp
      sys2 := fun {s} hs {γ} hγ {a} {Θ} haΘ =>
        step4 hs hγ haΘ (sysDropSet S S.T ord.V Sys s γ Θ) sysDropSet_sub_frontier
          (fun T₀ hg => step5 hs hγ T₀ hg) }
  refine ⟨K, sup, rfl, ?_⟩
  intro s hs γ _ p Θ
  constructor
  · rintro ⟨_, hpV, hpf, g, hg, hT⟩
    exact ⟨hpV, hpf, g, hg, hT⟩
  · rintro ⟨hpV, hpf, g, hg, hT⟩
    exact ⟨hs, hpV, hpf, g, hg, hT⟩


private def swapCoord {n : ℕ} (i₀ i₁ : Fin n) : Cn n ≃ₗᵢ[ℂ] Cn n :=
  { LinearEquiv.piCongrLeft' ℂ (fun _ : Fin n => ℂ) (Equiv.swap i₀ i₁) with
    toFun := fun z => Cn.mk fun j => z (Equiv.swap i₀ i₁ j)
    invFun := fun z => Cn.mk fun j => z (Equiv.swap i₀ i₁ j)
    left_inv := fun z => by apply Cn.ext; intro j; simp
    right_inv := fun z => by apply Cn.ext; intro j; simp
    map_add' := fun x y => by apply Cn.ext; intro j; rfl
    map_smul' := fun c x => by apply Cn.ext; intro j; rfl
    norm_map' := fun z => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      exact Equiv.sum_comp (Equiv.swap i₀ i₁) (fun j => ‖z j‖ ^ 2) }

private theorem holJacMatrix_comp_swapCoord {n : ℕ} (i₀ i₁ : Fin n) (ψ : Cn n → Cn n) (w : Cn n) :
    holJacMatrix (fun z => swapCoord i₀ i₁ (ψ z)) w =
      (holJacMatrix ψ w).submatrix (Equiv.swap i₀ i₁) id := by
  ext i j
  rfl

private theorem norm_det_holJacMatrix_comp_swapCoord {n : ℕ} (i₀ i₁ : Fin n)
    (ψ : Cn n → Cn n) (w : Cn n) :
    ‖(holJacMatrix (fun z => swapCoord i₀ i₁ (ψ z)) w).det‖ =
      ‖(holJacMatrix ψ w).det‖ := by
  rw [holJacMatrix_comp_swapCoord, Matrix.det_permute, norm_mul]
  have hsign : ‖((Equiv.Perm.sign (Equiv.swap i₀ i₁) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i₀ i₁)) with h | h <;>
      simp [h]
  rw [hsign, one_mul]

private theorem exists_dz_ne_zero {n : ℕ} {r : Cn n → ℝ} {z₀ : Cn n}
    (hsm : DifferentiableAt ℝ r z₀) (hr : fderiv ℝ r z₀ ≠ 0) :
    ∃ i₀ : Fin n, dz i₀ (cplx r) z₀ ≠ 0 := by
  by_contra h
  push Not at h
  apply hr
  ext v
  rw [zero_apply,
    Catlin.Standard.Calculus.MeanValue.fderiv_real_apply_eq_two_re_dAt hsm v]
  simp [dAt_def, h]

private theorem pushforward_systemSupply {n : ℕ} (S S' : Setting n)
    (i₀ i₁ : Fin n) (hU₀_sub : S'.U₀ ⊆ (swapCoord i₀ i₁).symm '' S.U₀)
    (hΩ_eq : S'.Ω = (swapCoord i₀ i₁).symm '' S.Ω)
    (hz₀_eq : S'.z₀ = (swapCoord i₀ i₁).symm S.z₀)
    (hq_eq : S'.q = S.q)
    (hT_eq : S'.T = S.T)
    (hr_eq : ∀ z, S'.r z = S.r (swapCoord i₀ i₁ z))
    {K : LWClass} {V' : Set (Cn n)} {s₀ : ℝ}
    (sup' : SystemSupply S' S'.T K V' s₀) :
    let U := swapCoord i₀ i₁
    IsOpen (U '' V') ∧ S.z₀ ∈ U '' V' ∧ U '' V' ⊆ S.U₀ ∧
    Nonempty (SystemSupply S S.T K (U '' V') s₀) := by
  dsimp only
  let V_s : Set (Cn n) := swapCoord i₀ i₁ '' V'
  have hV_open : IsOpen V_s := (swapCoord i₀ i₁).toHomeomorph.isOpenMap V' sup'.isOpen_V_s
  have hz₀_mem : S.z₀ ∈ V_s := ⟨S'.z₀, sup'.z₀_mem_V_s, by simp [hz₀_eq]⟩
  have hV_sub : V_s ⊆ S.U₀ := by
    rintro _ ⟨x, hxV, rfl⟩
    obtain ⟨y, hyU, hyx⟩ := hU₀_sub (sup'.V_s_sub_U₀ hxV)
    have hxy : swapCoord i₀ i₁ x = y := by rw [← hyx, (swapCoord i₀ i₁).apply_symm_apply]
    rwa [hxy]
  have hfr_im : frontier ((swapCoord i₀ i₁).symm '' S.Ω) =
      (swapCoord i₀ i₁).symm '' frontier S.Ω :=
    ((swapCoord i₀ i₁).symm.toHomeomorph.image_frontier S.Ω).symm
  have hfr_iff : ∀ p : Cn n, (swapCoord i₀ i₁).symm p ∈ frontier S'.Ω ↔ p ∈ frontier S.Ω := by
    intro p
    rw [hΩ_eq, hfr_im]
    exact ⟨fun ⟨q, hq, hqp⟩ => by simpa [(swapCoord i₀ i₁).symm.injective hqp] using hq,
      fun hp => ⟨p, hp, rfl⟩⟩
  let Sys : ℝ → ℕ → Cn n → _root_.List ℝ → Prop := fun s γ p Θ =>
    sup'.Sys s γ ((swapCoord i₀ i₁).symm p) Θ
  have hdrop_map : ∀ {s γ Θ} {w : Cn n},
      w ∈ sysDropSet S' S'.T V' sup'.Sys s γ Θ →
      swapCoord i₀ i₁ w ∈ sysDropSet S S.T V_s Sys s γ Θ := by
    intro s γ Θ w hw
    rcases hw with ⟨⟨hwf, hwV⟩, Θ', hΘ', hlt, hsys'⟩ | ⟨hwf, hwV⟩
    · refine Or.inl ⟨⟨?_, ⟨w, hwV, rfl⟩⟩, Θ', ?_, hlt, ?_⟩
      · have : (swapCoord i₀ i₁).symm (swapCoord i₀ i₁ w) ∈ frontier S'.Ω := by simpa using hwf
        exact (hfr_iff (swapCoord i₀ i₁ w)).mp this
      · simpa [hq_eq, hT_eq] using hΘ'
      · simpa [Sys] using hsys'
    · refine Or.inr ⟨?_, ?_⟩
      · have : (swapCoord i₀ i₁).symm (swapCoord i₀ i₁ w) ∈ frontier S'.Ω := by simpa using hwf
        exact (hfr_iff (swapCoord i₀ i₁ w)).mp this
      · rintro ⟨x, hxV, hxw⟩
        exact hwV (by simpa [(swapCoord i₀ i₁).injective hxw] using hxV)
  refine ⟨hV_open, hz₀_mem, hV_sub, ⟨{
    two_le_T := hT_eq ▸ sup'.two_le_T
    isOpen_V_s := hV_open
    V_s_sub_U₀ := hV_sub
    z₀_mem_V_s := hz₀_mem
    s₀_pos := sup'.s₀_pos
    s₀_lt_one := sup'.s₀_lt_one
    Sys := Sys
    sys_mem := by
      intro s hs γ hγ p Θ hpΘ
      have hγ' : γ ≤ topCountL n S'.q S'.T := by simpa [hq_eq, hT_eq] using hγ
      obtain ⟨⟨hpf', hpV'⟩, hΘ'⟩ := sup'.sys_mem hs hγ' hpΘ
      refine ⟨⟨(hfr_iff p).mp hpf', ⟨(swapCoord i₀ i₁).symm p, hpV',
        (swapCoord i₀ i₁).apply_symm_apply p⟩⟩, ?_⟩
      simpa [hq_eq, hT_eq] using hΘ'
    sys1 := by
      intro s hs p ⟨hpf, x, hxV, hxp⟩
      subst hxp
      have hx_fr : x ∈ frontier S'.Ω := by
        have h := (hfr_iff (swapCoord i₀ i₁ x)).mpr hpf
        simpa using h
      have hx_mem : x ∈ frontier S'.Ω ∩ V' := ⟨hx_fr, hxV⟩
      obtain ⟨Θ, hΘ, hsys⟩ := sup'.sys1 hs x hx_mem
      refine ⟨Θ, ?_, ?_⟩
      · simpa [hq_eq, hT_eq] using hΘ
      · simpa [Sys] using hsys
    sys2 := by
      intro s hs γ hγ a Θ haΘ
      have hγ' : γ < topCountL n S'.q S'.T := by simpa [hq_eq, hT_eq] using hγ
      obtain ⟨D'⟩ := sup'.sys2 hs hγ' haΘ
      have h_scale_eq :
          scales n S'.q S'.T s (listPlus S'.T Θ) = scales n S.q S.T s (listPlus S.T Θ) := by
        simp [hq_eq, hT_eq]
      have hd_eq : S'.d = S.d := by simp [Setting.d, topDim, hq_eq]
      refine ⟨{
        a_mem_frontier := (hfr_iff a).mp D'.a_mem_frontier
        a_mem_U₀ := by
          obtain ⟨y, hyU, hya⟩ := hU₀_sub D'.a_mem_U₀
          have : a = y := ((swapCoord i₀ i₁).symm.injective hya).symm
          exact this ▸ hyU
        δ_pos := h_scale_eq ▸ D'.δ_pos
        δ_le_one := h_scale_eq ▸ D'.δ_le_one
        P_sub_frontier := sysDropSet_sub_frontier
        p := D'.p
        hp := hd_eq ▸ D'.hp
        ψ := fun w => swapCoord i₀ i₁ (D'.ψ w)
        hol_ψ :=
          (swapCoord i₀ i₁).toContinuousLinearMap.differentiable.comp_differentiableOn D'.hol_ψ
        injOn_ψ := fun x hx y hy h => D'.injOn_ψ hx hy ((swapCoord i₀ i₁).injective h)
        mapsTo_ψ := fun w hw => by
          obtain ⟨y, hyU, hyψ⟩ := hU₀_sub (D'.mapsTo_ψ hw)
          have h1 := congrArg (swapCoord i₀ i₁) hyψ
          have : swapCoord i₀ i₁ (D'.ψ w) = y := by
            simpa using h1.symm
          change swapCoord i₀ i₁ (D'.ψ w) ∈ S.U₀
          rw [this]
          exact hyU
        det_ne_zero := fun w hw => by
          rw [← norm_pos_iff, norm_det_holJacMatrix_comp_swapCoord]
          exact norm_pos_iff.mpr (D'.det_ne_zero w hw)
        ψ_zero := by simp [D'.ψ_zero]
        M := D'.M
        M_lower := fun j => h_scale_eq ▸ D'.M_lower j
        M_upper := D'.M_upper
        dz_ψ_le := fun i j w hw => by
          change ‖dz j (fun z => D'.ψ z (Equiv.swap i₀ i₁ i)) w‖ ≤ K.C_N * D'.M j
          exact D'.dz_ψ_le (Equiv.swap i₀ i₁ i) j w hw
        det_ge := fun w hw => by
          rw [norm_det_holJacMatrix_comp_swapCoord]
          exact D'.det_ge w hw
        r₁ := D'.r₁
        rk := D'.rk
        h_ψ := D'.h_ψ
        R₁ := D'.R₁
        Rk := D'.Rk
        smooth_r₁ := D'.smooth_r₁
        smooth_rk := fun k hk1 hk2 => D'.smooth_rk k hk1 (hd_eq.symm ▸ hk2)
        smooth_h_ψ := D'.smooth_h_ψ
        h_ψ_pos := D'.h_ψ_pos
        r₁_eq_mul := fun w hw => by
          rw [D'.r₁_eq_mul w hw, hr_eq]
        wirt_r₁_le := D'.wirt_r₁_le
        wirt_rk_le := fun k hk1 hk2 => D'.wirt_rk_le k hk1 (hd_eq.symm ▸ hk2)
        r₁_decomp := D'.r₁_decomp
        R₁_zero := D'.R₁_zero
        dz_R₁_zero := D'.dz_R₁_zero
        dz_dzbar_R₁_zero := D'.dz_dzbar_R₁_zero
        rk_decomp := fun k hk1 hk2 => D'.rk_decomp k hk1 (hd_eq.symm ▸ hk2)
        dz_Rk_zero := fun k j hk1 hk2 => D'.dz_Rk_zero k j hk1 (hd_eq.symm ▸ hk2)
        drop := fun w' hw' hwf hdist hmax => by
          have hwf' : D'.ψ w' ∈ frontier S'.Ω := by
            have : (swapCoord i₀ i₁).symm (swapCoord i₀ i₁ (D'.ψ w')) ∈ frontier S'.Ω :=
              (hfr_iff _).mpr hwf
            simpa using this
          have hdist' : ‖D'.ψ w' - (swapCoord i₀ i₁).symm a‖ <
              Real.rpow (scales n S'.q S'.T s (listPlus S'.T Θ)) ((1 : ℝ) / 2) := by
            have hnorm : ‖D'.ψ w' - (swapCoord i₀ i₁).symm a‖ = ‖swapCoord i₀ i₁ (D'.ψ w') - a‖ := by
              have h1 : D'.ψ w' - (swapCoord i₀ i₁).symm a =
                  (swapCoord i₀ i₁).symm (swapCoord i₀ i₁ (D'.ψ w') - a) := by
                simp [map_sub]
              rw [h1, (swapCoord i₀ i₁).symm.norm_map]
            rw [hnorm]
            exact lt_of_lt_of_eq hdist (congrArg (fun x => Real.rpow x ((1 : ℝ) / 2)) h_scale_eq.symm)
          have hmax' : K.c_D * (scales n S'.q S'.T s (listPlus S'.T Θ)) ^ 4 ≤
              maxAbsRk D'.p S'.d D'.rk w' := by
            simpa [h_scale_eq, hd_eq] using hmax
          exact hdrop_map (D'.drop w' hw' hwf' hdist' hmax') }⟩ }⟩⟩

private theorem reduce_setting {n : ℕ} (S : Setting n) (hDq : Catlin.C87.Dq S.r S.z₀ S.q < ⊤) :
    ∃ (i₀ : Fin n) (ρ₀ : ℝ) (S' : Setting n),
      0 < ρ₀ ∧
      let U := swapCoord ⟨0, S.n_pos⟩ i₀
      S'.q = S.q ∧
      S'.Ω = U.symm '' S.Ω ∧
      S'.z₀ = U.symm S.z₀ ∧
      S'.U₀ = Metric.ball S'.z₀ ρ₀ ∧
      Metric.closedBall S'.z₀ ρ₀ ⊆ U.symm '' S.U₀ ∧
      (∀ z, S'.r z = S.r (U z)) ∧
      Catlin.C87.Dq S'.r S'.z₀ S'.q < ⊤ ∧
      S'.T = S.T ∧
      (∀ z ∈ closure S'.U₀, fderiv ℝ S'.r z ≠ 0) ∧
      ContDiffOn ℝ ∞ S'.r (U.symm '' S.U₀) ∧
      dz ⟨0, S.n_pos⟩ (cplx S'.r) S'.z₀ ≠ 0 := by
  have hsm_z₀ : DifferentiableAt ℝ S.r S.z₀ :=
    (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds S.z₀_mem_U₀)).differentiableAt (by simp)
  obtain ⟨i₀, hi₀⟩ := exists_dz_ne_zero hsm_z₀ (S.dr_ne S.z₀_mem_U₀)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp S.isOpen_U₀ S.z₀ S.z₀_mem_U₀
  let ρ₀ : ℝ := ρ₁ / 2
  have hρ₀_pos : 0 < ρ₀ := by positivity
  let U : Cn n ≃ₗᵢ[ℂ] Cn n := swapCoord ⟨0, S.n_pos⟩ i₀
  let U₀' : Set (Cn n) := Metric.ball (U.symm S.z₀) ρ₀
  have hcl_sub : Metric.closedBall (U.symm S.z₀) ρ₀ ⊆ U.symm '' S.U₀ := by
    intro z hz
    have hiso : dist (U z) S.z₀ = dist z (U.symm S.z₀) := by
      rw [dist_eq_norm, dist_eq_norm, ← U.norm_map (z - U.symm S.z₀), map_sub, U.apply_symm_apply]
    have hdist : dist (U z) S.z₀ < ρ₁ := by
      have hle : dist z (U.symm S.z₀) ≤ ρ₀ := Metric.mem_closedBall.mp hz
      have hρ₀_lt : ρ₀ < ρ₁ := half_lt_self hρ₁_pos
      linarith
    exact ⟨U z, hρ₁_sub (Metric.mem_ball.mpr hdist), U.symm_apply_apply z⟩
  have hU₀'_sub : U₀' ⊆ U.symm '' S.U₀ :=
    Metric.ball_subset_closedBall.trans hcl_sub
  have hr_smooth_img : ContDiffOn ℝ ∞ (fun z => S.r (U z)) (U.symm '' S.U₀) :=
    S.smooth_r.comp (U.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
      (fun z ⟨y, hy, hyz⟩ => by
        have h : U z = y := by rw [← hyz, U.apply_symm_apply]
        rwa [h])
  have h_dr_img : ∀ z ∈ U.symm '' S.U₀, fderiv ℝ (fun w => S.r (U w)) z ≠ 0 := by
    rintro z ⟨y, hy, rfl⟩ h0
    apply S.dr_ne hy
    ext v
    have hUy : U (U.symm y) = y := U.apply_symm_apply y
    have hsm_y : DifferentiableAt ℝ S.r (U (U.symm y)) :=
      (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds (hUy.symm ▸ hy))).differentiableAt (by simp)
    have hcomp := (hsm_y.hasFDerivAt.comp (U.symm y)
      ((U.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt)).fderiv
    change fderiv ℝ (S.r ∘ U) (U.symm y) = 0 at h0
    have hval := congrArg (fun L : Cn n →L[ℝ] ℝ => L (U.symm v)) h0
    rw [hcomp] at hval
    simpa [hUy] using hval
  have hdef' : IsDefiningOn (U.symm '' S.Ω) U₀' (fun z => S.r (U z)) :=
    { isOpen := Metric.isOpen_ball
      smooth := hr_smooth_img.mono hU₀'_sub
      dr_ne := fun z hz => h_dr_img z (hU₀'_sub hz)
      mem_iff := fun z hz => by
        obtain ⟨y, hy, hyz⟩ := hU₀'_sub hz
        have hUy : U z = y := by rw [← hyz, U.apply_symm_apply]
        have hmem_iff : z ∈ U.symm '' S.Ω ↔ U z ∈ S.Ω :=
          ⟨fun ⟨w, hw, hwz⟩ => by
            have : U z = w := by rw [← hwz, U.apply_symm_apply]
            rwa [this],
          fun hUz => ⟨U z, hUz, U.symm_apply_apply z⟩⟩
        rw [hmem_iff]
        exact S.mem_Ω_iff (hUy.symm ▸ hy) }
  have hlevi' : LeviPscOn (fun z => S.r (U z)) U₀' := by
    intro z hz hr0 ξ hξ
    obtain ⟨y, hy, hyz⟩ := hU₀'_sub hz
    have hUy : U z = y := by rw [← hyz, U.apply_symm_apply]
    have hyU₀ : U z ∈ S.U₀ := hUy.symm ▸ hy
    have hsm_r : ContDiffAt ℝ 2 S.r (U z) :=
      (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds hyU₀)).of_le (by simp)
    have hsm_rc : DifferentiableAt ℝ (cplx S.r) (U z) :=
      Complex.ofRealCLM.differentiableAt.comp (U z) (hsm_r.differentiableAt (by decide))
    have hfd_U : fderiv ℂ (⇑U) z = U.toContinuousLinearMap := U.toContinuousLinearMap.fderiv
    have hd_eq : dAt (cplx (fun w => S.r (U w))) z ξ = dAt (cplx S.r) (U z) (U ξ) := by
      rw [dAt_eq_dzDir, dAt_eq_dzDir]
      have h1 := dzDir_comp_holomorphic hsm_rc U.toContinuousLinearMap.differentiableAt ξ
      rw [hfd_U] at h1
      exact h1
    rw [mem_holTangent, hd_eq] at hξ
    have hlevi_S : 0 ≤ (leviAt (cplx S.r) (U z) (U ξ) (U ξ)).re :=
      S.leviPscOn (U z) hyU₀ hr0 (U ξ) hξ
    have hfd_U' : fderiv ℂ (⇑U.toContinuousLinearMap) z = U.toContinuousLinearMap :=
      U.toContinuousLinearMap.fderiv
    have hcomp := Catlin.Standard.Psh.LeviForm_comp_holomorphic isOpen_univ
      U.toContinuousLinearMap.differentiable.differentiableOn (Set.mem_univ z) hsm_r ξ ξ
    rw [hfd_U'] at hcomp
    have h1 : leviAt (cplx (fun w => S.r (U w))) z ξ ξ = C84.LeviForm (fun w => S.r (U w)) z ξ ξ := by
      simp [leviAt_def, C84.LeviForm_def]
    have h2 : leviAt (cplx S.r) (U z) (U ξ) (U ξ) = C84.LeviForm S.r (U z) (U ξ) (U ξ) := by
      simp [leviAt_def, C84.LeviForm_def]
    have hcomp_eq : C84.LeviForm (fun w => S.r (U w)) z ξ ξ =
        C84.LeviForm (S.r ∘ ⇑U.toContinuousLinearMap) z ξ ξ := rfl
    have hcomp_eq2 : C84.LeviForm S.r (U.toContinuousLinearMap z)
        (U.toContinuousLinearMap ξ) (U.toContinuousLinearMap ξ) =
        C84.LeviForm S.r (U z) (U ξ) (U ξ) := rfl
    change 0 ≤ (leviAt (cplx (fun w => S.r (U w))) z ξ ξ).re
    rw [h1, hcomp_eq, hcomp, hcomp_eq2, ← h2]
    exact hlevi_S
  have hDq_eq : Catlin.C87.Dq (fun z => S.r (U z)) (U.symm S.z₀) S.q =
      Catlin.C87.Dq S.r S.z₀ S.q := by
    have h1 := Catlin.C87.Dq_eq_Dq_shiftedDefining (fun z => S.r (U z)) (U.symm S.z₀) S.q
    have h2 := Catlin.C87.Dq_eq_Dq_shiftedDefining S.r S.z₀ S.q
    let Λ : Cn n ≃L[ℂ] Cn n := U.symm.toContinuousLinearEquiv
    have hsh : W6.shiftedDefining (fun z => S.r (U z)) (U.symm S.z₀) =
        (W6.shiftedDefining S.r S.z₀) ∘ Λ.symm := by
      funext w
      change S.r (U (U.symm S.z₀ + w)) = S.r (S.z₀ + U w)
      rw [map_add, U.apply_symm_apply]
    have hsm_sh : Catlin.SmoothNear (W6.shiftedDefining S.r S.z₀) 0 := by
      let W : Set (Cn n) := (fun w : Cn n => S.z₀ + w) ⁻¹' S.U₀
      refine ⟨W, S.isOpen_U₀.preimage (continuous_const.add continuous_id),
        by simpa [W] using S.z₀_mem_U₀, ?_⟩
      exact S.smooth_r.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hw => hw)
    have hinv := W6.invariance.2.1 hsm_sh Λ S.q
    rw [h1, h2, hsh]
    exact hinv
  have hdz0 : dz ⟨0, S.n_pos⟩ (cplx (fun z => S.r (U z))) (U.symm S.z₀) ≠ 0 := by
    have hsm_rc : DifferentiableAt ℝ (cplx S.r) (U (U.symm S.z₀)) := by
      rw [U.apply_symm_apply]
      exact Complex.ofRealCLM.differentiableAt.comp S.z₀ hsm_z₀
    have h1 : dz ⟨0, S.n_pos⟩ (cplx (fun z => S.r (U z))) (U.symm S.z₀) =
        dzDir (U (Cn.e ⟨0, S.n_pos⟩)) (cplx S.r) (U (U.symm S.z₀)) := by
      change dzDir (Cn.e ⟨0, S.n_pos⟩) (cplx S.r ∘ U) (U.symm S.z₀) = _
      have h := dzDir_comp_holomorphic hsm_rc U.toContinuousLinearMap.differentiableAt
        (Cn.e ⟨0, S.n_pos⟩)
      have hfd : fderiv ℂ (⇑U) (U.symm S.z₀) = U.toContinuousLinearMap :=
        U.toContinuousLinearMap.fderiv
      rw [hfd] at h
      simpa using h
    have hUe : U (Cn.e ⟨0, S.n_pos⟩) = Cn.e i₀ := by
      apply Cn.ext; intro j
      change (Cn.e ⟨0, S.n_pos⟩) (Equiv.swap ⟨0, S.n_pos⟩ i₀ j) = (Cn.e i₀) j
      simp [Cn.e]
      by_cases hji : j = i₀
      · subst hji; simp
      · have hne : Equiv.swap ⟨0, S.n_pos⟩ i₀ j ≠ ⟨0, S.n_pos⟩ := by
          intro heq
          apply hji
          have := congrArg (Equiv.swap ⟨0, S.n_pos⟩ i₀) heq
          simpa using this
        simp [hji, hne]
    rw [h1, hUe, U.apply_symm_apply]
    exact hi₀
  have hfr_z₀ : U.symm S.z₀ ∈ frontier (U.symm '' S.Ω) := by
    have hfr_im : frontier (U.symm '' S.Ω) = U.symm '' frontier S.Ω :=
      (U.symm.toHomeomorph.image_frontier S.Ω).symm
    rw [hfr_im]
    exact ⟨S.z₀, S.z₀_mem_frontier, rfl⟩
  let S' : Setting n :=
    { q := S.q
      hq_pos := S.hq_pos
      hq_le := S.hq_le
      Ω := U.symm '' S.Ω
      z₀ := U.symm S.z₀
      U₀ := U₀'
      isBounded_U₀ := Metric.isBounded_ball
      z₀_mem_U₀ := Metric.mem_ball_self hρ₀_pos
      z₀_mem_frontier := hfr_z₀
      r := fun z => S.r (U z)
      isDefiningOn := hdef'
      leviPscOn := hlevi' }
  have hDq' : Catlin.C87.Dq S'.r S'.z₀ S'.q < ⊤ := by
    change Catlin.C87.Dq (fun z => S.r (U z)) (U.symm S.z₀) S.q < ⊤
    rw [hDq_eq]
    exact hDq
  have hT_eq : S'.T = S.T := by
    change listT (fun z => S.r (U z)) (U.symm S.z₀) S.q = listT S.r S.z₀ S.q
    unfold listT Catlin.C87.W7a.T
    simp [W6.TNotation.ofDq, hDq_eq]
  exact ⟨i₀, ρ₀, S', hρ₀_pos, rfl, rfl, rfl, rfl, hcl_sub, fun _ => rfl, hDq', hT_eq,
    fun z hz => h_dr_img z (hcl_sub (closure_minimal Metric.ball_subset_closedBall
      Metric.isClosed_closedBall hz)),
    hr_smooth_img, hdz0⟩

private theorem dz_two_re {n : ℕ} (k j : Fin n) (x : Cn n) :
    dz j (cplx (fun w : Cn n => 2 * (w k).re)) x = if j = k then 1 else 0 := by
  have heq : cplx (fun w : Cn n => 2 * (w k).re) =
      (fun w : Cn n => w k) + (fun w : Cn n => conj (w k)) := by
    funext w
    apply Complex.ext
    · simp [cplx]; ring
    · simp [cplx]
  have hd1 : DifferentiableAt ℝ (fun w : Cn n => w k) x :=
    ((EuclideanSpace.proj (𝕜 := ℂ) k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun w : Cn n => conj (w k)) x :=
    Complex.conjCLE.differentiableAt.comp x hd1
  rw [heq, dz_add j hd1 hd2]
  have h1 : dz j (fun w : Cn n => w k) x = if k = j then 1 else 0 := dz_coord j k x
  have h2 : dz j (fun w : Cn n => conj (w k)) x = 0 := by
    have hbar := dzbar_of_differentiableAt_complex (x := x)
      (EuclideanSpace.proj (𝕜 := ℂ) k).differentiableAt j
    change dzbar j (fun w : Cn n => w k) x = 0 at hbar
    have hc : dz j (fun w : Cn n => conj (w k)) x = conj (dzbar j (fun w : Cn n => w k) x) := by
      rw [conj_dzbar]
    rw [hc, hbar, map_zero]
  rw [h1, h2, add_zero]
  simp only [eq_comm]

private theorem norm_wirt_comp_affine_le {n : ℕ} {U V : Set (Cn n)} (hU : IsOpen U) (hV : IsOpen V)
    (a : Cn n) (A : Cn n →L[ℂ] Cn n) (hMaps : Set.MapsTo (fun w => a + A w) V U)
    {C_A : ℝ} (hCA : 0 ≤ C_A) (hA : ∀ i j : Fin n, ‖A (Cn.e j) i‖ ≤ C_A)
    {M_g : ℝ} (_hMg : 0 ≤ M_g) :
    ∀ (k : ℕ) (g : Cn n → ℂ),
      ContDiffOn ℝ ∞ g U →
      (∀ (α' β' : Fin n → ℕ), midxAbs α' + midxAbs β' = k → ∀ z ∈ U, ‖wirt α' β' g z‖ ≤ M_g) →
      ∀ (α β : Fin n → ℕ), midxAbs α + midxAbs β = k → ∀ w ∈ V,
        ‖wirt α β (fun w => g (a + A w)) w‖ ≤ ((n : ℝ) * C_A) ^ k * M_g := by
  intro k
  induction k with
  | zero =>
    intro g _ hgb α β hαβ w hw
    have hα0 : α = 0 := funext fun j => by
      have hj : α j ≤ midxAbs α :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change α j = 0; omega
    have hβ0 : β = 0 := funext fun j => by
      have hj : β j ≤ midxAbs β :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change β j = 0; omega
    subst hα0; subst hβ0
    simpa [wirt_zero] using hgb 0 0 (by simp) (a + A w) (hMaps hw)
  | succ k ih =>
    intro g hg hgb α β hαβ w hw
    let ψ : Cn n → Cn n := fun y => a + A y
    have hψ_diff : Differentiable ℂ ψ := (differentiable_const a).add A.differentiable
    have hfd_ψ : ∀ y : Cn n, fderiv ℂ ψ y = A := fun y => by
      have h1 : HasFDerivAt ψ (0 + A) y := (hasFDerivAt_const a y).add A.hasFDerivAt
      rw [zero_add] at h1
      exact h1.fderiv
    have hdz_ψ : ∀ (i j : Fin n) (y : Cn n), dz j (fun z => ψ z i) y = A (Cn.e j) i := by
      intro i j y
      change dzDir (Cn.e j) (fun z => ψ z i) y = A (Cn.e j) i
      rw [← fderiv_complex_coord (hψ_diff y), hfd_ψ y]
    have hψ_cd : ContDiffOn ℝ ∞ ψ V :=
      hψ_diff.differentiableOn.contDiffOn_real hV le_rfl
    have hαβ_pos : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h
      push Not at h
      simp [h.1, h.2] at hαβ
    have hsm_gψ : ContDiffOn ℝ ∞ (g ∘ ψ) V := hg.comp hψ_cd hMaps
    rcases hαβ_pos with hα | hβ
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, α j ≠ 0 := by
        by_contra h; push Not at h; exact hα (funext h)
      let α₀ : Fin n → ℕ := fun i => if i = j then α i - 1 else α i
      have hα_eq : α = α₀ + Pi.single j 1 := funext fun i => by
        by_cases hij : i = j <;> simp [α₀, hij]; omega
      have hα₀_abs : midxAbs α₀ + midxAbs β = k := by
        have h1 : midxAbs (α₀ + Pi.single j 1) = midxAbs α₀ + 1 := by
          simp [midxAbs, Finset.sum_add_distrib]
        rw [hα_eq, h1] at hαβ
        omega
      have hev : dz j (g ∘ ψ) =ᶠ[nhds w]
          fun y => ∑ i : Fin n, A (Cn.e j) i * (dz i g (ψ y)) := by
        filter_upwards [hV.mem_nhds hw] with y hy
        have hgy : DifferentiableAt ℝ g (ψ y) :=
          (hg.contDiffAt (hU.mem_nhds (hMaps hy))).differentiableAt (by simp)
        rw [dz_comp_holomorphic hgy (hψ_diff y)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdz_ψ i j y, mul_comm]
      have hwirt_dz : wirt α β (g ∘ ψ) w = wirt α₀ β (dz j (g ∘ ψ)) w := by
        rw [hα_eq]
        exact (wirt_dz_on j α₀ β hsm_gψ hV (by simp) hw).symm
      change ‖wirt α β (g ∘ ψ) w‖ ≤ _
      rw [hwirt_dz, wirt_congr_of_eventuallyEq α₀ β hev]
      have hsum_cd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ContDiffOn ℝ ∞ (fun y => A (Cn.e j) i * (dz i g (ψ y))) V := by
        intro i _
        have hdz_i : ContDiffOn ℝ ∞ (dz i g) U := hg.dz hU i
        exact contDiffOn_const.mul (hdz_i.comp hψ_cd hMaps)
      rw [wirt_sum_on α₀ β Finset.univ hsum_cd hV (by simp) hw]
      calc ‖∑ i : Fin n, wirt α₀ β (fun y => A (Cn.e j) i * (dz i g (ψ y))) w‖
          ≤ ∑ i : Fin n, ‖wirt α₀ β (fun y => A (Cn.e j) i * (dz i g (ψ y))) w‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, C_A * (((n : ℝ) * C_A) ^ k * M_g) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [wirt_const_mul, norm_mul]
          have hdz_i : ContDiffOn ℝ ∞ (dz i g) U := hg.dz hU i
          have hdz_b : ∀ (α' β' : Fin n → ℕ), midxAbs α' + midxAbs β' = k →
              ∀ z ∈ U, ‖wirt α' β' (dz i g) z‖ ≤ M_g := by
            intro α' β' h' z hz
            rw [wirt_dz_on i α' β' hg hU (by simp) hz]
            refine hgb (α' + Pi.single i 1) β' ?_ z hz
            have hs : midxAbs (α' + Pi.single i 1) = midxAbs α' + 1 := by
              simp [midxAbs, Finset.sum_add_distrib]
            omega
          exact mul_le_mul (hA i j) (ih (dz i g) hdz_i hdz_b α₀ β hα₀_abs w hw)
            (norm_nonneg _) hCA
        _ = ((n : ℝ) * C_A) ^ (k + 1) * M_g := by
          simp [Finset.sum_const, nsmul_eq_mul, pow_succ]
          ring
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, β j ≠ 0 := by
        by_contra h; push Not at h; exact hβ (funext h)
      let β₀ : Fin n → ℕ := fun i => if i = j then β i - 1 else β i
      have hβ_eq : β = β₀ + Pi.single j 1 := funext fun i => by
        by_cases hij : i = j <;> simp [β₀, hij]; omega
      have hβ₀_abs : midxAbs α + midxAbs β₀ = k := by
        have h1 : midxAbs (β₀ + Pi.single j 1) = midxAbs β₀ + 1 := by
          simp [midxAbs, Finset.sum_add_distrib]
        rw [hβ_eq, h1] at hαβ
        omega
      have hev : dzbar j (g ∘ ψ) =ᶠ[nhds w]
          fun y => ∑ i : Fin n, conj (A (Cn.e j) i) * (dzbar i g (ψ y)) := by
        filter_upwards [hV.mem_nhds hw] with y hy
        have hgy : DifferentiableAt ℝ g (ψ y) :=
          (hg.contDiffAt (hU.mem_nhds (hMaps hy))).differentiableAt (by simp)
        rw [dzbar_comp_holomorphic hgy (hψ_diff y)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdz_ψ i j y, mul_comm]
      have hwirt_dzbar : wirt α β (g ∘ ψ) w = wirt α β₀ (dzbar j (g ∘ ψ)) w := by
        rw [hβ_eq]
        exact (wirt_dzbar_on j α β₀ hsm_gψ hV (by simp) hw).symm
      change ‖wirt α β (g ∘ ψ) w‖ ≤ _
      rw [hwirt_dzbar, wirt_congr_of_eventuallyEq α β₀ hev]
      have hsum_cd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ContDiffOn ℝ ∞ (fun y => conj (A (Cn.e j) i) * (dzbar i g (ψ y))) V := by
        intro i _
        have hdzb_i : ContDiffOn ℝ ∞ (dzbar i g) U := hg.dzbar hU i
        exact contDiffOn_const.mul (hdzb_i.comp hψ_cd hMaps)
      rw [wirt_sum_on α β₀ Finset.univ hsum_cd hV (by simp) hw]
      calc ‖∑ i : Fin n, wirt α β₀ (fun y => conj (A (Cn.e j) i) * (dzbar i g (ψ y))) w‖
          ≤ ∑ i : Fin n, ‖wirt α β₀ (fun y => conj (A (Cn.e j) i) * (dzbar i g (ψ y))) w‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, C_A * (((n : ℝ) * C_A) ^ k * M_g) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [wirt_const_mul, norm_mul, RCLike.norm_conj]
          have hdzb_i : ContDiffOn ℝ ∞ (dzbar i g) U := hg.dzbar hU i
          have hdzb_b : ∀ (α' β' : Fin n → ℕ), midxAbs α' + midxAbs β' = k →
              ∀ z ∈ U, ‖wirt α' β' (dzbar i g) z‖ ≤ M_g := by
            intro α' β' h' z hz
            rw [wirt_dzbar_on i α' β' hg hU (by simp) hz]
            refine hgb α' (β' + Pi.single i 1) ?_ z hz
            have hs : midxAbs (β' + Pi.single i 1) = midxAbs β' + 1 := by
              simp [midxAbs, Finset.sum_add_distrib]
            omega
          exact mul_le_mul (hA i j) (ih (dzbar i g) hdzb_i hdzb_b α β₀ hβ₀_abs w hw)
            (norm_nonneg _) hCA
        _ = ((n : ℝ) * C_A) ^ (k + 1) * M_g := by
          simp [Finset.sum_const, nsmul_eq_mul, pow_succ]
          ring

private theorem supply_case_q_eq_n {n : ℕ} (S : Setting n)
    (hDq : Catlin.C87.Dq S.r S.z₀ S.q < ⊤) (hqn : S.q = n) :
    ∃ (K : LWClass) (V_s : Set (Cn n)) (s₀ : ℝ),
      IsOpen V_s ∧ S.z₀ ∈ V_s ∧ V_s ⊆ S.U₀ ∧
      s₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ K.c_D = 1 ∧
      Nonempty (SystemSupply S S.T K V_s s₀) := by
  obtain ⟨i₀, ρ₀, S', hρ₀_pos, hq_eq, hΩ_eq, hz₀_eq, hU₀_eq, hcl_sub, hr_eq,
    _, hT_eq, _, _, hdz0⟩ := reduce_setting S hDq
  have hS'_qn : S'.q = n := hq_eq.trans hqn
  have hd_eq : S'.d = 1 := by simp [Setting.d, topDim, hS'_qn]
  have hS'_one_le_T : 1 ≤ S'.T := le_trans (by decide) S'.two_le_T
  let idx0 : Fin n := ⟨0, S'.n_pos⟩
  let c_dz1 : ℝ := ‖dz idx0 (cplx S'.r) S'.z₀‖ / 2
  have hc_dz1_pos : 0 < c_dz1 := by
    have : 0 < ‖dz idx0 (cplx S'.r) S'.z₀‖ := norm_pos_iff.mpr hdz0
    positivity
  have hcont_dz : ContinuousAt (fun z => ‖dz idx0 (cplx S'.r) z‖) S'.z₀ :=
    ((S'.smooth_r.cplx.dz S'.isOpen_U₀ idx0).continuousOn.continuousAt
      (S'.isOpen_U₀.mem_nhds S'.z₀_mem_U₀)).norm
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := Metric.continuousAt_iff.mp hcont_dz c_dz1 hc_dz1_pos
  let rad₁ : ℝ := min (ρ₀ / 3) (δ₁ / 2)
  have hrad₁_pos : 0 < rad₁ := lt_min (by positivity) (by positivity)
  let V' : Set (Cn n) := Metric.ball S'.z₀ rad₁
  have hV'_open : IsOpen V' := Metric.isOpen_ball
  have hz₀_mem_V' : S'.z₀ ∈ V' := Metric.mem_ball_self hrad₁_pos
  let U_ball : Set (Cn n) := Metric.ball S'.z₀ (2 * rad₁)
  let K_cb : Set (Cn n) := Metric.closedBall S'.z₀ (2 * rad₁)
  have hU_ball_open : IsOpen U_ball := Metric.isOpen_ball
  have hU_ball_sub_Kcb : U_ball ⊆ K_cb := Metric.ball_subset_closedBall
  have hKcb_sub : K_cb ⊆ S'.U₀ := by
    intro z hz
    rw [hU₀_eq, Metric.mem_ball]
    have hle : dist z S'.z₀ ≤ 2 * rad₁ := Metric.mem_closedBall.mp hz
    have hrad_le : rad₁ ≤ ρ₀ / 3 := min_le_left _ _
    linarith
  have hV'_sub : V' ⊆ S'.U₀ := fun z hz =>
    hKcb_sub (Metric.mem_closedBall.mpr (by
      have := Metric.mem_ball.mp hz
      linarith))
  have hdz1_ge : ∀ z ∈ V', c_dz1 ≤ ‖dz idx0 (cplx S'.r) z‖ := by
    intro z hz
    have hlt : dist z S'.z₀ < δ₁ := by
      have h1 : dist z S'.z₀ < rad₁ := Metric.mem_ball.mp hz
      have h2 : rad₁ ≤ δ₁ / 2 := min_le_right _ _
      linarith
    have hdiff := hδ₁_lt hlt
    rw [Real.dist_eq, abs_lt] at hdiff
    dsimp only [c_dz1] at *
    linarith
  have hKcb_compact : IsCompact K_cb := isCompact_closedBall S'.z₀ (2 * rad₁)
  let termMax : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p =>
    sSup ((fun z => ‖wirt p.1 p.2 (cplx S'.r) z‖) '' K_cb)
  let M_r : ℝ := 1 + ∑ p ∈ Catlin.Standard.Calculus.biMidxLe n 3, termMax p
  have hterm_nonneg : ∀ p, 0 ≤ termMax p := by
    intro p
    refine Real.sSup_nonneg ?_
    rintro _ ⟨z, _, rfl⟩
    exact norm_nonneg _
  have hM_r_ge1 : 1 ≤ M_r := by
    have : 0 ≤ ∑ p ∈ Catlin.Standard.Calculus.biMidxLe n 3, termMax p :=
      Finset.sum_nonneg fun p _ => hterm_nonneg p
    dsimp [M_r]
    linarith
  have hM_r_pos : 0 < M_r := lt_of_lt_of_le zero_lt_one hM_r_ge1
  have hwirt_r_le : ∀ (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ 3 → ∀ z ∈ K_cb,
      ‖wirt α β (cplx S'.r) z‖ ≤ M_r := by
    intro α β hαβ z hz
    have hcont : ContinuousOn (fun w => ‖wirt α β (cplx S'.r) w‖) K_cb :=
      ((S'.smooth_r.cplx.wirt S'.isOpen_U₀ α β).continuousOn.mono hKcb_sub).norm
    have hbdd : BddAbove ((fun w => ‖wirt α β (cplx S'.r) w‖) '' K_cb) :=
      (hKcb_compact.image_of_continuousOn hcont).bddAbove
    have hle1 : ‖wirt α β (cplx S'.r) z‖ ≤ termMax (α, β) :=
      le_csSup hbdd ⟨z, hz, rfl⟩
    have hmem : (α, β) ∈ Catlin.Standard.Calculus.biMidxLe n 3 := Catlin.Standard.Calculus.mem_biMidxLe.mpr hαβ
    have hle2 : termMax (α, β) ≤ ∑ p ∈ Catlin.Standard.Calculus.biMidxLe n 3, termMax p :=
      Finset.single_le_sum (fun p _ => hterm_nonneg p) hmem
    dsimp [M_r]
    linarith
  let C_A : ℝ := max 1 (c_dz1⁻¹ * M_r)
  have hCA_ge1 : 1 ≤ C_A := le_max_left _ _
  have hCA_pos : 0 < C_A := lt_of_lt_of_le zero_lt_one hCA_ge1
  let K_op : ℝ := (Real.sqrt n + 1) * ((n : ℝ) + 1) * C_A
  have hKop_pos : 0 < K_op := by positivity
  let r₀ : ℝ := min 1 (rad₁ / (2 * K_op))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (by positivity)
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  let s₀ : ℝ := min (r₀ ^ 4) (1 / 2)
  have hs₀_pos : 0 < s₀ := lt_min (pow_pos hr₀_pos 4) (by norm_num)
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let C_der : ℝ := r₀⁻¹ * ((n : ℝ) * C_A) ^ 3 * M_r
  let K : LWClass :=
    { C_N := max 1 (max C_A C_der)
      c_N := min 1 M_r⁻¹
      c_D := 1
      one_le_C_N := le_max_left _ _
      c_N_pos := lt_min zero_lt_one (inv_pos.mpr hM_r_pos)
      c_N_le_one := min_le_left _ _
      c_D_pos := zero_lt_one }
  let A_fn : Cn n → (Cn n →L[ℂ] Cn n) := fun a =>
    ({ toFun := fun v => Cn.mk fun j =>
        if j = idx0 then
          (dz idx0 (cplx S'.r) a)⁻¹ *
            (v idx0 - ∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * v k else 0)
        else v j
       map_add' := fun x y => by
         apply Cn.ext; intro j
         by_cases hj : j = idx0
         · subst hj
           simp only [PiLp.add_apply, ↓reduceIte]
           have hsum : (∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * (x k + y k) else 0) =
               (∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * x k else 0) +
                 ∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * y k else 0 := by
             rw [← Finset.sum_add_distrib]
             refine Finset.sum_congr rfl fun k _ => ?_
             split_ifs <;> ring
           change (dz idx0 (cplx S'.r) a)⁻¹ *
               ((x idx0 + y idx0) -
                 ∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * (x k + y k) else 0) = _
           rw [hsum]
           ring
         · simp [hj]
       map_smul' := fun c x => by
         apply Cn.ext; intro j
         by_cases hj : j = idx0
         · subst hj
           simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte]
           have hsum : (∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * (c * x k) else 0) =
               c * ∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * x k else 0 := by
             rw [Finset.mul_sum]
             refine Finset.sum_congr rfl fun k _ => ?_
             split_ifs <;> ring
           change (dz idx0 (cplx S'.r) a)⁻¹ *
               (c * x idx0 -
                 ∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * (c * x k) else 0) = _
           rw [hsum]
           ring
         · simp [hj] } : Cn n →ₗ[ℂ] Cn n).toContinuousLinearMap
  let Sys : ℝ → ℕ → Cn n → _root_.List ℝ → Prop := fun _ _ p Θ =>
    p ∈ frontier S'.Ω ∩ V' ∧ Θ = [1]
  have h1_mem_top : ([1] : _root_.List ℝ) ∈ gammaPrimeTop n S'.q S'.T := by
    refine ⟨Catlin.C87.singleton_one_mem_GammaPrime n S'.q S'.T, ?_⟩
    have htop : topDim n S'.q = 1 := by simp [topDim, hS'_qn]
    rw [htop]
    rfl
  let sup' : SystemSupply S' S'.T K V' s₀ :=
    { two_le_T := S'.two_le_T
      isOpen_V_s := hV'_open
      V_s_sub_U₀ := hV'_sub
      z₀_mem_V_s := hz₀_mem_V'
      s₀_pos := hs₀_pos
      s₀_lt_one := hs₀_lt1
      Sys := Sys
      sys_mem := by
        intro _ _ _ _ _ _ ⟨hp, hΘ⟩
        exact ⟨hp, hΘ ▸ h1_mem_top⟩
      sys1 := fun _ p hp => ⟨[1], h1_mem_top, hp, rfl⟩
      sys2 := by
        intro s hs γ _ a Θ ⟨⟨haf, haV⟩, hΘ⟩
        subst hΘ
        let δ : ℝ := scales n S'.q S'.T s (listPlus S'.T [1])
        have hδ_pos : 0 < δ := scales_pos hs.1 _
        have hs_le_one : s ≤ 1 := hs.2.trans hs₀_lt1.le
        have hδ_le_s : δ ≤ s := scales_le_self hS'_one_le_T hs.1.le hs_le_one _
        have hδ_le_one : δ ≤ 1 := hδ_le_s.trans hs_le_one
        have ha_Kcb : a ∈ K_cb := Metric.mem_closedBall.mpr (by
          have := Metric.mem_ball.mp haV; linarith)
        have hdz0_a_ge : c_dz1 ≤ ‖dz idx0 (cplx S'.r) a‖ := hdz1_ge a haV
        have hdz0_a_ne : dz idx0 (cplx S'.r) a ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le hc_dz1_pos hdz0_a_ge)
        have hdz_k_le : ∀ k : Fin n, ‖dz k (cplx S'.r) a‖ ≤ M_r := fun k => by
          rw [← Catlin.C87.wirt_unitMidx_left k (cplx S'.r)]
          exact hwirt_r_le (Catlin.C87.unitMidx k) 0
            (by rw [Catlin.C87.midxAbs_unitMidx]; simp) a ha_Kcb
        have hA_apply0 : ∀ v : Cn n,
            A_fn a v idx0 = (dz idx0 (cplx S'.r) a)⁻¹ *
              (v idx0 - ∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * v k else 0) :=
          fun _ => rfl
        have hA_apply_ne : ∀ {j : Fin n} (_ : j ≠ idx0) (v : Cn n), A_fn a v j = v j :=
          fun hj _ => by change (if _ = idx0 then _ else _) = _; simp [hj]
        have hA_entry_le : ∀ i j : Fin n, ‖A_fn a (Cn.e j) i‖ ≤ C_A := by
          intro i j
          by_cases hi : i = idx0
          · subst hi
            rw [hA_apply0]
            by_cases hj : j = idx0
            · subst hj
              have hsum0 : (∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * (Cn.e idx0) k else 0) = 0 :=
                Finset.sum_eq_zero fun k _ => by
                  split_ifs with hk
                  · have hkne : k ≠ idx0 := fun h => by
                      have := congrArg Fin.val h; change k.val = 0 at this; omega
                    simp [hkne]
                  · rfl
              rw [hsum0]; simp
              have hinv_le : ‖dz idx0 (cplx S'.r) a‖⁻¹ ≤ c_dz1⁻¹ := inv_anti₀ hc_dz1_pos hdz0_a_ge
              have hle1 : c_dz1⁻¹ ≤ c_dz1⁻¹ * M_r :=
                le_mul_of_one_le_right (inv_nonneg.mpr hc_dz1_pos.le) hM_r_ge1
              exact (hinv_le.trans hle1).trans (le_max_right _ _)
            · have hj_pos : 0 < j.val := by
                have := Fin.val_ne_of_ne hj
                change j.val ≠ 0 at this
                omega
              have he0 : (Cn.e j) idx0 = 0 := by simp [Ne.symm hj]
              have hsumj : (∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * (Cn.e j) k else 0) =
                  dz j (cplx S'.r) a := by
                rw [Finset.sum_eq_single j]
                · simp [hj_pos]
                · intro k _ hkj
                  simp [hkj]
                · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
              rw [he0, hsumj, zero_sub, mul_neg, norm_neg, norm_mul, norm_inv]
              have hinv_le : ‖dz idx0 (cplx S'.r) a‖⁻¹ ≤ c_dz1⁻¹ := inv_anti₀ hc_dz1_pos hdz0_a_ge
              exact (mul_le_mul hinv_le (hdz_k_le j) (norm_nonneg _)
                (inv_nonneg.mpr hc_dz1_pos.le)).trans (le_max_right _ _)
          · rw [hA_apply_ne hi]
            by_cases hij : i = j
            · subst hij; simp [hCA_ge1]
            · simp [hij, hCA_pos.le]
        let A_scl : Cn n →L[ℂ] Cn n := (r₀ : ℂ) • A_fn a
        let ψ : Cn n → Cn n := fun w => a + A_scl w
        have hψ_maps_Uball : Set.MapsTo ψ (unitPolydisc n) U_ball := by
          intro w hw
          have hw_le1 : ∀ j : Fin n, ‖w j‖ ≤ 1 := fun j => (hw j).le
          have h0_norm : ‖A_fn a w idx0‖ ≤ ((n : ℝ) + 1) * C_A := by
            rw [hA_apply0, norm_mul, norm_inv]
            have h1 : ‖w idx0 - ∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * w k else 0‖ ≤
                1 + (n : ℝ) * M_r := by
              refine (norm_sub_le _ _).trans (add_le_add (hw_le1 idx0) ?_)
              calc ‖∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * w k else 0‖
                  ≤ ∑ k : Fin n, ‖if 0 < k.val then dz k (cplx S'.r) a * w k else 0‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ _ : Fin n, M_r := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    by_cases hk : 0 < k.val
                    · simp only [hk, ↓reduceIte, norm_mul]
                      rw [mul_comm]
                      exact (mul_le_mul (hw_le1 k) (hdz_k_le k) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                    · simp [hk, hM_r_pos.le]
                _ = (n : ℝ) * M_r := by simp
            have hinv_le : ‖dz idx0 (cplx S'.r) a‖⁻¹ ≤ c_dz1⁻¹ := inv_anti₀ hc_dz1_pos hdz0_a_ge
            have hmul_le : ‖dz idx0 (cplx S'.r) a‖⁻¹ *
                ‖w idx0 - ∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * w k else 0‖ ≤
                c_dz1⁻¹ * (1 + (n : ℝ) * M_r) :=
              mul_le_mul hinv_le h1 (norm_nonneg _) (inv_nonneg.mpr hc_dz1_pos.le)
            have hc1 : c_dz1⁻¹ ≤ C_A :=
              (le_mul_of_one_le_right (inv_nonneg.mpr hc_dz1_pos.le) hM_r_ge1).trans
                (le_max_right _ _)
            have hc2 : c_dz1⁻¹ * M_r ≤ C_A := le_max_right _ _
            have hring : c_dz1⁻¹ * (1 + (n : ℝ) * M_r) = c_dz1⁻¹ + (n : ℝ) * (c_dz1⁻¹ * M_r) := by
              ring
            rw [hring] at hmul_le
            have hn_le : (n : ℝ) * (c_dz1⁻¹ * M_r) ≤ (n : ℝ) * C_A :=
              mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg n)
            linarith
          have hj_norm : ∀ j : Fin n, ‖A_fn a w j‖ ≤ ((n : ℝ) + 1) * C_A := by
            intro j
            by_cases hj : j = idx0
            · exact hj ▸ h0_norm
            · rw [hA_apply_ne hj]
              have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              exact (hw_le1 j).trans (one_le_mul_of_one_le_of_one_le h1 hCA_ge1)
          have hsq : ‖A_fn a w‖ ^ 2 ≤ K_op ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            have hsum_le : ∑ j : Fin n, ‖A_fn a w j‖ ^ 2 ≤
                (n : ℝ) * (((n : ℝ) + 1) * C_A) ^ 2 := by
              calc ∑ j : Fin n, ‖A_fn a w j‖ ^ 2
                  ≤ ∑ _ : Fin n, (((n : ℝ) + 1) * C_A) ^ 2 :=
                    Finset.sum_le_sum fun j _ =>
                      pow_le_pow_left₀ (norm_nonneg _) (hj_norm j) 2
                _ = (n : ℝ) * (((n : ℝ) + 1) * C_A) ^ 2 := by simp
            have hn_le_sq : (n : ℝ) ≤ (Real.sqrt n + 1) ^ 2 := by
              have hsq_n : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
              nlinarith [Real.sqrt_nonneg n]
            have hfac_nn : 0 ≤ (((n : ℝ) + 1) * C_A) ^ 2 := sq_nonneg _
            calc ∑ j : Fin n, ‖A_fn a w j‖ ^ 2
                ≤ (n : ℝ) * (((n : ℝ) + 1) * C_A) ^ 2 := hsum_le
              _ ≤ (Real.sqrt n + 1) ^ 2 * (((n : ℝ) + 1) * C_A) ^ 2 :=
                  mul_le_mul_of_nonneg_right hn_le_sq hfac_nn
              _ = K_op ^ 2 := by dsimp [K_op]; ring
          have hAnorm : ‖A_fn a w‖ ≤ K_op := by nlinarith [norm_nonneg (A_fn a w), hKop_pos]
          have hdist_a : dist (ψ w) a ≤ rad₁ := by
            rw [dist_eq_norm, show ψ w - a = (r₀ : ℂ) • A_fn a w from by simp [ψ, A_scl],
              norm_smul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
            have hr0_le : r₀ ≤ rad₁ / (2 * K_op) := min_le_right _ _
            calc r₀ * ‖A_fn a w‖
                ≤ (rad₁ / (2 * K_op)) * K_op :=
                  mul_le_mul hr0_le hAnorm (norm_nonneg _) (by positivity)
              _ = rad₁ / 2 := by field_simp [hKop_pos.ne']
              _ ≤ rad₁ := by linarith
          have ha_dist : dist a S'.z₀ < rad₁ := Metric.mem_ball.mp haV
          rw [Metric.mem_ball]
          exact (dist_triangle (ψ w) a S'.z₀).trans_lt (by linarith)
        have hψ_maps_U₀ : Set.MapsTo ψ (unitPolydisc n) S'.U₀ :=
          fun w hw => hKcb_sub (hU_ball_sub_Kcb (hψ_maps_Uball hw))
        have hψ_diff : Differentiable ℂ ψ := (differentiable_const a).add A_scl.differentiable
        have hfd_ψ : ∀ w : Cn n, fderiv ℂ ψ w = A_scl := fun w => by
          have h1 : HasFDerivAt ψ (0 + A_scl) w := (hasFDerivAt_const a w).add A_scl.hasFDerivAt
          rw [zero_add] at h1
          exact h1.fderiv
        have hdz_ψ : ∀ (i j : Fin n) (w : Cn n),
            dz j (fun z => ψ z i) w = (r₀ : ℂ) * A_fn a (Cn.e j) i := by
          intro i j w
          change dzDir (Cn.e j) (fun z => ψ z i) w = (r₀ : ℂ) * A_fn a (Cn.e j) i
          rw [← fderiv_complex_coord (hψ_diff w), hfd_ψ w]
          simp [A_scl]
        have hdet_eq : ∀ w : Cn n,
            (holJacMatrix ψ w).det = ((r₀ : ℂ) ^ n) * (dz idx0 (cplx S'.r) a)⁻¹ := by
          intro w
          have hup : (holJacMatrix ψ w).IsUpperTriangular := by
            intro i j hji
            have hi_ne0 : i ≠ idx0 := by
              intro h
              have := hji
              rw [h] at this
              exact Nat.not_lt_zero j.val this
            have hij : i ≠ j := ne_of_gt hji
            rw [holJacMatrix_apply, hdz_ψ i j w, hA_apply_ne hi_ne0]
            simp [hij]
          rw [Matrix.det_of_isUpperTriangular hup]
          have hidx0_mem : idx0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ idx0
          rw [← Finset.mul_prod_erase Finset.univ _ hidx0_mem]
          have hdiag0 : holJacMatrix ψ w idx0 idx0 = (r₀ : ℂ) * (dz idx0 (cplx S'.r) a)⁻¹ := by
            rw [holJacMatrix_apply, hdz_ψ idx0 idx0 w, hA_apply0]
            have hsum0 : (∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * (Cn.e idx0) k else 0) = 0 :=
              Finset.sum_eq_zero fun k _ => by
                split_ifs with hk
                · have hkne : k ≠ idx0 := fun h => by
                    have := congrArg Fin.val h; change k.val = 0 at this; omega
                  simp [hkne]
                · rfl
            rw [hsum0]; simp
          have hdiag_other : ∏ x ∈ Finset.univ.erase idx0, holJacMatrix ψ w x x =
              (r₀ : ℂ) ^ (n - 1) := by
            have hprod : ∏ x ∈ Finset.univ.erase idx0, holJacMatrix ψ w x x =
                ∏ _ ∈ Finset.univ.erase idx0, (r₀ : ℂ) := by
              refine Finset.prod_congr rfl fun x hx => ?_
              have hxne : x ≠ idx0 := (Finset.mem_erase.mp hx).1
              rw [holJacMatrix_apply, hdz_ψ x x w, hA_apply_ne hxne]; simp
            rw [hprod, Finset.prod_const, Finset.card_erase_of_mem hidx0_mem, Finset.card_univ,
              Fintype.card_fin]
          rw [hdiag0, hdiag_other]
          have hn1 : 1 ≤ n := S'.n_pos
          calc ((r₀ : ℂ) * (dz idx0 (cplx S'.r) a)⁻¹) * (r₀ : ℂ) ^ (n - 1)
              = ((r₀ : ℂ) ^ 1 * (r₀ : ℂ) ^ (n - 1)) * (dz idx0 (cplx S'.r) a)⁻¹ := by ring
            _ = (r₀ : ℂ) ^ (1 + (n - 1)) * (dz idx0 (cplx S'.r) a)⁻¹ := by rw [pow_add]
            _ = (r₀ : ℂ) ^ n * (dz idx0 (cplx S'.r) a)⁻¹ := by rw [Nat.add_sub_of_le hn1]
        let r₁ : Cn n → ℝ := fun w => r₀⁻¹ * S'.r (ψ w)
        let R₁ : Cn n → ℝ := fun w => r₁ w - 2 * (w idx0).re
        have hψ_cd : ContDiffOn ℝ ∞ ψ (unitPolydisc n) :=
          hψ_diff.differentiableOn.contDiffOn_real isOpen_unitPolydisc le_rfl
        have hr₁_smooth : ContDiffOn ℝ ∞ r₁ (unitPolydisc n) :=
          contDiffOn_const.mul (S'.smooth_r.comp hψ_cd hψ_maps_U₀)
        have hAscl_entry : ∀ i j : Fin n, ‖A_scl (Cn.e j) i‖ ≤ C_A := fun i j => by
          have : A_scl (Cn.e j) i = (r₀ : ℂ) * A_fn a (Cn.e j) i := rfl
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
          exact (mul_le_mul_of_nonneg_right hr₀_le1 (norm_nonneg _)).trans
            ((one_mul _).trans_le (hA_entry_le i j))
        refine ⟨{
          a_mem_frontier := haf
          a_mem_U₀ := hV'_sub haV
          δ_pos := hδ_pos
          δ_le_one := hδ_le_one
          P_sub_frontier := sysDropSet_sub_frontier
          p := 0
          hp := by omega
          ψ := ψ
          hol_ψ := hψ_diff.differentiableOn
          injOn_ψ := fun x _ y _ hxy => by
            have hsm : (r₀ : ℂ) • A_fn a x = (r₀ : ℂ) • A_fn a y := add_left_cancel hxy
            have hr₀_c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
            have hAeq : A_fn a x = A_fn a y := smul_right_injective (Cn n) hr₀_c hsm
            have hother : ∀ j : Fin n, j ≠ idx0 → x j = y j := fun j hj => by
              have h := congrArg (fun v : Cn n => v j) hAeq
              simpa [hA_apply_ne hj] using h
            have h0eq : A_fn a x idx0 = A_fn a y idx0 :=
              congrArg (fun v : Cn n => v idx0) hAeq
            rw [hA_apply0, hA_apply0] at h0eq
            have hinv_ne : (dz idx0 (cplx S'.r) a)⁻¹ ≠ 0 := inv_ne_zero hdz0_a_ne
            have hsub := mul_left_cancel₀ hinv_ne h0eq
            have hsum_eq :
                (∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * x k else 0) =
                  ∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * y k else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs with hk
              · have hkne : k ≠ idx0 := fun h => by
                  have := congrArg Fin.val h; change k.val = 0 at this; omega
                rw [hother k hkne]
              · rfl
            rw [hsum_eq] at hsub
            apply Cn.ext; intro j
            by_cases hj : j = idx0
            · exact hj ▸ sub_left_inj.mp hsub
            · exact hother j hj
          mapsTo_ψ := hψ_maps_U₀
          det_ne_zero := fun w _ => by
            rw [hdet_eq w]
            exact mul_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr₀_pos.ne'))
              (inv_ne_zero hdz0_a_ne)
          ψ_zero := by simp [ψ, A_scl]
          M := fun _ => r₀
          M_lower := fun j => by
            have hδ_le_r₀ : δ ≤ r₀ ^ 4 := hδ_le_s.trans (hs.2.trans (min_le_left _ _))
            have hrp_le : Real.rpow δ (1 / 4 : ℝ) ≤ Real.rpow (r₀ ^ 4) (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hδ_pos.le hδ_le_r₀ (by norm_num)
            have hrp_eq : Real.rpow (r₀ ^ 4) (1 / 4 : ℝ) = r₀ := by
              change (r₀ ^ 4) ^ (1 / 4 : ℝ) = r₀
              rw [← Real.rpow_natCast r₀ 4, ← Real.rpow_mul hr₀_pos.le]
              norm_num
            have hcN_le : K.c_N ≤ 1 := K.c_N_le_one
            calc K.c_N * Real.rpow δ (1 / 4 : ℝ)
                ≤ 1 * r₀ := mul_le_mul hcN_le (hrp_le.trans_eq hrp_eq)
                  (Real.rpow_nonneg hδ_pos.le _) zero_le_one
              _ = r₀ := one_mul r₀
          M_upper := fun _ => hr₀_le1.trans K.one_le_C_N
          dz_ψ_le := fun i j w _ => by
            rw [hdz_ψ i j w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
            have hc1 : C_A ≤ K.C_N := (le_max_left C_A C_der).trans (le_max_right _ _)
            exact (mul_comm r₀ _).trans_le
              (mul_le_mul_of_nonneg_right ((hA_entry_le i j).trans hc1) hr₀_pos.le)
          det_ge := fun w _ => by
            rw [hdet_eq w, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
              norm_inv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hc_le : K.c_N ≤ M_r⁻¹ := min_le_right _ _
            have hinv_le : M_r⁻¹ ≤ ‖dz idx0 (cplx S'.r) a‖⁻¹ :=
              inv_anti₀ (norm_pos_iff.mpr hdz0_a_ne) (hdz_k_le idx0)
            calc K.c_N * r₀ ^ n
                ≤ M_r⁻¹ * r₀ ^ n := mul_le_mul_of_nonneg_right hc_le (pow_nonneg hr₀_pos.le n)
              _ = r₀ ^ n * M_r⁻¹ := mul_comm _ _
              _ ≤ r₀ ^ n * ‖dz idx0 (cplx S'.r) a‖⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hr₀_pos.le n)
          r₁ := r₁
          rk := fun _ _ => 0
          h_ψ := fun _ => r₀⁻¹
          R₁ := R₁
          Rk := fun _ _ => 0
          smooth_r₁ := hr₁_smooth
          smooth_rk := fun k hk1 hk2 => by omega
          smooth_h_ψ := contDiffOn_const
          h_ψ_pos := fun _ _ => inv_pos.mpr hr₀_pos
          r₁_eq_mul := fun _ _ => rfl
          wirt_r₁_le := fun α β h1 h3 w hw => by
            have heq : cplx r₁ = fun y => (r₀⁻¹ : ℂ) * cplx S'.r (a + A_scl y) := by
              funext y; simp [r₁, cplx, ψ]
            rw [heq, Catlin.wirt_const_mul, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hr₀_pos.le]
            have hU_sub_Kcb : U_ball ⊆ K_cb := hU_ball_sub_Kcb
            have hS'r_cd : ContDiffOn ℝ ∞ (cplx S'.r) U_ball :=
              (S'.smooth_r.mono (hU_sub_Kcb.trans hKcb_sub)).cplx
            have hS'r_b : ∀ (α' β' : Fin n → ℕ),
                midxAbs α' + midxAbs β' = midxAbs α + midxAbs β →
                ∀ z ∈ U_ball, ‖wirt α' β' (cplx S'.r) z‖ ≤ M_r := fun α' β' h' z hz =>
              hwirt_r_le α' β' (by omega) z (hU_sub_Kcb hz)
            have hbd := norm_wirt_comp_affine_le hU_ball_open isOpen_unitPolydisc a A_scl
              hψ_maps_Uball hCA_pos.le hAscl_entry hM_r_pos.le (midxAbs α + midxAbs β) (cplx S'.r)
              hS'r_cd hS'r_b α β rfl w hw
            have hnCA1 : 1 ≤ (n : ℝ) * C_A :=
              one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr S'.n_pos) hCA_ge1
            have hpow_le : ((n : ℝ) * C_A) ^ (midxAbs α + midxAbs β) ≤ ((n : ℝ) * C_A) ^ 3 :=
              pow_le_pow_right₀ hnCA1 h3
            have h1_le : r₀⁻¹ * ‖wirt α β (fun y => cplx S'.r (a + A_scl y)) w‖ ≤ C_der := by
              calc r₀⁻¹ * ‖wirt α β (fun y => cplx S'.r (a + A_scl y)) w‖
                  ≤ r₀⁻¹ * (((n : ℝ) * C_A) ^ (midxAbs α + midxAbs β) * M_r) :=
                    mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hr₀_pos.le)
                _ ≤ r₀⁻¹ * (((n : ℝ) * C_A) ^ 3 * M_r) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hpow_le hM_r_pos.le)
                      (inv_nonneg.mpr hr₀_pos.le)
                _ = C_der := by dsimp [C_der]; ring
            exact h1_le.trans ((le_max_right C_A C_der).trans (le_max_right _ _))
          wirt_rk_le := fun k hk1 hk2 => by omega
          r₁_decomp := fun w _ => by
            have hsum0 : (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ 0 then ‖w j‖ ^ 2 else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                split_ifs with hj0
                · omega
                · rfl
            rw [hsum0, add_zero]
            dsimp [R₁]
            ring
          R₁_zero := by
            have hra : S'.r a = 0 := (S'.mem_frontier_iff (hV'_sub haV)).mp haf
            simp [R₁, r₁, ψ, A_scl, hra]
          dz_R₁_zero := fun j => by
            have hR1_eq : cplx R₁ = cplx r₁ + (fun w => -cplx (fun u : Cn n => 2 * (u idx0).re) w) := by
              funext w; simp [R₁, cplx, sub_eq_add_neg]
            have hr1_d : DifferentiableAt ℝ (cplx r₁) 0 :=
              (hr₁_smooth.cplx.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
                (by simp)
            have hre_d : DifferentiableAt ℝ (fun w => -cplx (fun u : Cn n => 2 * (u idx0).re) w) 0 := by
              have hc : ContDiff ℝ ∞ (fun w : Cn n => -cplx (fun u : Cn n => 2 * (u idx0).re) w) :=
                (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
                  (Complex.reCLM.contDiff.comp
                    ((EuclideanSpace.proj (𝕜 := ℂ) idx0 : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff))).neg
              exact hc.differentiable (by simp) |>.differentiableAt
            rw [hR1_eq, dz_add j hr1_d hre_d]
            have hdz_re : dz j (fun w => -cplx (fun u : Cn n => 2 * (u idx0).re) w) 0 =
                -(if j = idx0 then 1 else 0) := by
              change dz j (-cplx (fun u : Cn n => 2 * (u idx0).re)) 0 = -
                (if j = idx0 then 1 else 0)
              rw [dz_neg j (cplx (fun u : Cn n => 2 * (u idx0).re)) 0, dz_two_re idx0 j 0]
            have hdz_r1 : dz j (cplx r₁) 0 = if j = idx0 then 1 else 0 := by
              have hc : cplx r₁ = fun w => (r₀⁻¹ : ℂ) * (cplx S'.r ∘ ψ) w := by
                funext w; simp [r₁, cplx]
              rw [hc, show (fun w => (r₀⁻¹ : ℂ) * (cplx S'.r ∘ ψ) w) = (r₀⁻¹ : ℂ) • (cplx S'.r ∘ ψ) from rfl,
                dz_smul]
              have hSa_d : DifferentiableAt ℝ (cplx S'.r) (ψ 0) := by
                have hψ0 : ψ 0 = a := by simp [ψ, A_scl]
                rw [hψ0]
                exact (S'.smooth_r.cplx.contDiffAt (S'.isOpen_U₀.mem_nhds (hV'_sub haV))).differentiableAt
                  (by simp)
              rw [dz_comp_holomorphic hSa_d (hψ_diff 0)]
              simp only [show ψ 0 = a from by simp [ψ, A_scl]]
              have hsimp : (r₀⁻¹ : ℂ) * ∑ k : Fin n, dz k (cplx S'.r) a * dz j (fun y => ψ y k) 0 =
                  ∑ k : Fin n, dz k (cplx S'.r) a * A_fn a (Cn.e j) k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [hdz_ψ k j 0]
                have hr₀_c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
                calc (r₀⁻¹ : ℂ) * (dz k (cplx S'.r) a * ((r₀ : ℂ) * A_fn a (Cn.e j) k))
                    = ((r₀⁻¹ : ℂ) * (r₀ : ℂ)) * (dz k (cplx S'.r) a * A_fn a (Cn.e j) k) := by ring
                  _ = dz k (cplx S'.r) a * A_fn a (Cn.e j) k := by
                      rw [inv_mul_cancel₀ hr₀_c, one_mul]
              rw [hsimp]
              by_cases hj : j = idx0
              · subst hj
                simp only [↓reduceIte]
                rw [Finset.sum_eq_single idx0]
                · rw [hA_apply0]
                  have hsum0 : (∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * (Cn.e idx0) k else 0) = 0 :=
                    Finset.sum_eq_zero fun k _ => by
                      split_ifs with hk
                      · have hkne : k ≠ idx0 := fun h => by
                          have := congrArg Fin.val h; change k.val = 0 at this; omega
                        simp [hkne]
                      · rfl
                  rw [hsum0]; simp [mul_inv_cancel₀ hdz0_a_ne]
                · intro k _ hkne
                  rw [hA_apply_ne hkne]; simp [hkne]
                · intro hnot; exact False.elim (hnot (Finset.mem_univ idx0))
              · simp only [hj, ↓reduceIte]
                have hj_pos : 0 < j.val := by
                  have := Fin.val_ne_of_ne hj
                  change j.val ≠ 0 at this
                  omega
                have hj_erase : j ∈ Finset.univ.erase idx0 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0),
                  ← Finset.add_sum_erase (Finset.univ.erase idx0) _ hj_erase]
                have hrest : ∑ k ∈ (Finset.univ.erase idx0).erase j,
                    dz k (cplx S'.r) a * A_fn a (Cn.e j) k = 0 :=
                  Finset.sum_eq_zero fun k hk => by
                    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
                    have hk0 : k ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                    rw [hA_apply_ne hk0]; simp [hkj]
                have hsumj : (∑ k : Fin n, if 0 < k.val then dz k (cplx S'.r) a * (Cn.e j) k else 0) =
                    dz j (cplx S'.r) a := by
                  rw [Finset.sum_eq_single j]
                  · simp [hj_pos]
                  · intro k _ hkj; simp [hkj]
                  · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
                rw [hrest, add_zero, hA_apply0, hA_apply_ne hj, hsumj]
                simp only [Cn.e_apply, ↓reduceIte, mul_one, Ne.symm hj]
                rw [zero_sub, mul_neg, mul_neg, ← mul_assoc, mul_inv_cancel₀ hdz0_a_ne,
                  one_mul, neg_add_cancel]
            rw [hdz_r1, hdz_re, add_neg_cancel]
          dz_dzbar_R₁_zero := fun j _ hj1 hjp => by omega
          rk_decomp := fun k hk1 hk2 => by omega
          dz_Rk_zero := fun k _ hk1 hk2 => by omega
          drop := fun w' _ _ _ hmax => by
            have h_emp : maxAbsRk 0 S'.d (fun _ _ => (0 : ℝ)) w' = 0 :=
              maxAbsRk_of_empty (by rw [hd_eq]) _ _
            rw [h_emp] at hmax
            have hpos : 0 < K.c_D * δ ^ 4 := by
              have : K.c_D = 1 := rfl
              rw [this, one_mul]
              exact pow_pos hδ_pos 4
            linarith }⟩ }
  have hpf := pushforward_systemSupply S S' ⟨0, S'.n_pos⟩ i₀
    (by
      intro z hz
      exact hcl_sub (Metric.ball_subset_closedBall (hU₀_eq ▸ hz)))
    hΩ_eq hz₀_eq hq_eq hT_eq hr_eq sup'
  refine ⟨K, _, s₀, hpf.1, hpf.2.1, hpf.2.2.1, ⟨hs₀_pos, hs₀_lt1⟩, rfl, hpf.2.2.2⟩

section W7bHelpers

open Catlin.C87 Catlin.C87.W7b

private theorem list_getLast_eq_getLastD' (l : _root_.List ℝ) (hl : l ≠ []) (d : ℝ) :
    l.getLast hl = l.getLastD d := by
  cases l with
  | nil => contradiction
  | cons a t =>
    induction t generalizing a with
    | nil => rfl
    | cons b t ih => simpa using ih b (by simp)

private theorem inv_tildeWeightOf_eq_listRecip' {n : ℕ} (Λ : _root_.List ℝ) (lam : ℝ)
    (j : Fin n) :
    1 / tildeWeightOf Λ lam j = listRecip n (Λ ++ [lam]) j := by
  rw [← tildeLambdaVec_append_eq_tildeWeightOf Λ lam,
    one_div_tildeLambdaVec_eq_listRecip (by simp)]

private theorem rescaledFnOf_eq_of_lt' {n : ℕ} (Λ : _root_.List ℝ) (lam γ Dγ : ℝ)
    (rSys : Fin n → Cn n → ℝ) {i : Fin n} (hi : i.val < Λ.length) :
    rescaledFnOf Λ lam γ Dγ rSys i =
      fun w => Real.rpow γ (-listRecip n Λ i) * rSys i (phiMapOf Λ γ Dγ w) := by
  funext w
  simp only [rescaledFnOf, tildeWeightOf, hi, ↓reduceDIte, listRecip_of_lt Λ hi, one_div]

private theorem rescaledFieldOf_eq_of_lt' {n : ℕ} (Λ : _root_.List ℝ) (lam γ Dγ : ℝ)
    (L : Fin n → VField n) (he : ∀ k : Fin n, 0 < scaleVec n Λ γ Dγ k)
    {j : Fin n} (hj : j.val < Λ.length) :
    rescaledFieldOf Λ lam γ Dγ L j =
      VField.ofCoeff fun k w =>
        ((Real.rpow γ (listRecip n Λ j) * (scaleVec n Λ γ Dγ k)⁻¹ : ℝ) : ℂ) *
          (L j).coeff k (phiMapOf Λ γ Dγ w) := by
  funext w
  apply Cn.ext
  intro k
  have hphi : ∀ z m, phiMapOf Λ γ Dγ z m = (scaleVec n Λ γ Dγ m : ℂ) * z m := fun _ _ => rfl
  have hpb := Catlin.Standard.Holomorphic.VField.pullback_coeff_of_eq_diagReal he hphi (L j) w k
  have hcoeff :
      (rescaledFieldOf Λ lam γ Dγ L j).coeff k w =
        (Real.rpow γ (1 / tildeWeightOf Λ lam j) : ℂ) *
          (VField.pullback (phiMapOf Λ γ Dγ) (L j)).coeff k w := rfl
  change (rescaledFieldOf Λ lam γ Dγ L j).coeff k w =
    ((Real.rpow γ (listRecip n Λ j) * (scaleVec n Λ γ Dγ k)⁻¹ : ℝ) : ℂ) *
      (L j).coeff k (phiMapOf Λ γ Dγ w)
  rw [hcoeff, hpb]
  simp only [tildeWeightOf, hj, ↓reduceDIte, listRecip_of_lt Λ hj, one_div,
    Complex.ofReal_mul, Complex.ofReal_inv]
  ring

private theorem realize_rescaledFieldOf_eq' {n : ℕ} (Λ : _root_.List ℝ) (lam γ Dγ : ℝ)
    (L : Fin n → VField n) (he : ∀ k : Fin n, 0 < scaleVec n Λ γ Dγ k)
    (u : C84.Word n) (hu : ∀ x ∈ u, x.1.val < Λ.length) :
    C84.Word.realize (rescaledFieldOf Λ lam γ Dγ L) u =
      C84.Word.realize (fun j =>
        VField.ofCoeff fun k w =>
          ((Real.rpow γ (listRecip n Λ j) * (scaleVec n Λ γ Dγ k)⁻¹ : ℝ) : ℂ) *
            (L j).coeff k (phiMapOf Λ γ Dγ w)) u := by
  unfold C84.Word.realize
  refine _root_.List.map_congr_left fun x hx => ?_
  rw [rescaledFieldOf_eq_of_lt' Λ lam γ Dγ L he (hu x hx)]

private theorem inst_stmtW7aLem51 : StmtW7aLem51 := by
  intro n S B p v H hδ₀
  refine ⟨?_, fun ε hε => ?_⟩
  · have h1 : 1 ≤ H.candCount := one_le_candidateCount S.two_le_T H.cl_i_mem
    have hε₀ : H.candScale ⟨0, h1⟩ ∈
        Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)) :=
      (candidatesFacts H hδ₀).2.1.2 ⟨0, h1⟩
    obtain ⟨_, q, hq, _⟩ := (Lem51 H hδ₀ hε₀).2.1.2.1
    exact ⟨q, hq⟩
  · obtain ⟨_, ⟨_, _, _, _, hDpos, hDle1, hle2, hle3⟩, ⟨hpair, hmT⟩, _⟩ := Lem51 H hδ₀ hε
    refine ⟨hDpos, ?_, ?_, ?_, hmT, fun α β hp hD => ?_⟩
    · simpa only [one_div] using hDle1
    · simpa only [one_div] using hle2
    · simpa only [one_div] using hle3
    · have h := hpair α β hp hD.symm
      simpa only [Nat.cast_add] using h

private theorem inst_stmtW7aProp53 : StmtW7aProp53 := by
  intro n S B p v H hδ₀
  obtain ⟨i₀, hi_succ, hi₀_least, step1, step2, _, αBar, βBar,
      ⟨hF_mem, _, _, hDσ⟩, ⟨hσ_bounds, _, _⟩⟩ := Prop53 H hδ₀
  refine ⟨i₀, hi_succ, ?_⟩
  have h1 : ∀ j ∈ H.candMinSet ⟨i₀.val + 1, hi_succ⟩, j.val < i₀.val + 1 :=
    hi₀_least.1.2
  have h2 : ∀ (i : Fin H.candCount) (hi : i.val + 1 < H.candCount),
      (∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1) → i₀ ≤ i :=
    fun i hi hji => hi₀_least.2 ⟨hi, hji⟩
  have hΛ_succ_GammaT : H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩] ∈ GammaT n S.q S.T :=
    subset_GammaT n S.q S.T step1.2.2.2.1
  have hgetLast : H.Λ.getLast (ne_nil_of_mem_GammaPrime H.cl_i_mem) ≤ H.candLam i₀ := by
    rw [list_getLast_eq_getLastD' H.Λ (ne_nil_of_mem_GammaPrime H.cl_i_mem) 1]
    exact (le_max_right (2 : ℝ) _).trans step1.1
  have hlam_le_T0v : H.candLam i₀ ≤ (S.T₀ + v : ℝ) := by
    exact_mod_cast step1.2.1
  have hlam_lt : H.candLam i₀ < H.candLam ⟨i₀.val + 1, hi_succ⟩ :=
    candidateLam_strictMono S.T H.Λ (Fin.lt_def.mpr (Nat.lt_succ_self i₀.val))
  have hlam_succ_le_T : H.candLam ⟨i₀.val + 1, hi_succ⟩ ≤ (S.T : ℝ) := by
    have hmem := step1.2.2.2.1
    have hlen1 : 1 ≤ H.Λ.length := H.cl_i_mem.1
    have hidx : H.Λ.length < (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]).length := by simp
    simpa using (hmem.2.2.2.1 H.Λ.length hidx hlen1).2
  have hδ_le : S.delta (H.Λ ++ [H.candLam i₀]) ≤
      S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]) :=
    step2.2.1.trans step2.2.2.1.le
  refine ⟨h1, h2, step1.2.2.1, hΛ_succ_GammaT, hgetLast, step1.1, hlam_le_T0v,
    hlam_lt, hlam_succ_le_T, αBar, βBar, hF_mem,
    (hσ_bounds _ ⟨le_rfl, hδ_le⟩).2.2.2, fun σ hσ => ?_⟩
  exact ⟨(hDσ σ hσ).2.2, (hσ_bounds σ hσ).1, (hσ_bounds σ hσ).2.1, (hσ_bounds σ hσ).2.2.1⟩

private theorem inst_stmtW7aProp63 : StmtW7aProp63 := by
  obtain ⟨K63, hK63_nn, _, h63⟩ := Prop63
  let Kseq : ℕ → ℕ → BoundDatum → ℕ → ℝ := fun n T B m =>
    1 + ∑ j ∈ Finset.range (m + 1), K63 n T B.c_viii B.C_x B.C j
  refine ⟨Kseq, fun n T B => ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab)) ?_)
    intro j _ _
    exact hK63_nn n T B.c_viii B.C_x B.C j
  · have hnn : 0 ≤ K63 n T B.c_viii B.C_x B.C 0 := hK63_nn n T B.c_viii B.C_x B.C 0
    change 1 ≤ 1 + ∑ j ∈ Finset.range 1, K63 n T B.c_viii B.C_x B.C j
    rw [Finset.sum_range_one]
    linarith
  · intro n S B p v sys hcond
    have h := h63 sys hcond
    have hmono : ∀ N : ℕ, K63 n S.T B.c_viii B.C_x B.C N ≤ Kseq n S.T B N := fun N => by
      dsimp [Kseq]
      have hle : K63 n S.T B.c_viii B.C_x B.C N ≤
          ∑ j ∈ Finset.range (N + 1), K63 n S.T B.c_viii B.C_x B.C j :=
        Finset.single_le_sum (fun j _ => hK63_nn n S.T B.c_viii B.C_x B.C j)
          (Finset.mem_range.mpr (Nat.lt_succ_self N))
      linarith
    refine ⟨fun i hi α β => ?_, fun j k hj1 hjv α β => ?_⟩
    · have hbd := (h (midxAbs α + midxAbs β)).1 i hi α β le_rfl
      exact hbd.trans (mul_le_mul_of_nonneg_right (hmono _) (Real.rpow_nonneg (S.delta_pos _).le _))
    · have hbd := (h (midxAbs α + midxAbs β)).2 j k hj1 hjv α β le_rfl
      exact hbd.trans (mul_le_mul_of_nonneg_right (hmono _) (Real.rpow_nonneg (S.delta_pos _).le _))

private theorem inst_stmtW7aProp65 : StmtW7aProp65 := by
  obtain ⟨K64, K65_raw, _, _, _, _, hProp65⟩ := Prop65
  let base0 : BoundDatum → ℝ := fun B =>
    max 1 (max B.c_viii⁻¹ (max B.C_viii (max B.c_xi⁻¹ B.C_xi)))
  let rawK : ℕ → ℕ → BoundDatum → ℕ → ℝ := fun n T B m =>
    max (base0 B)
      (max (K64 n T B.c_viii B.C_x B.C m)
        (K65_raw n T 1 B.c_viii B.C_x B.C m + (n : ℝ) + 4))
  let Kseq : ℕ → ℕ → BoundDatum → ℕ → ℝ := fun n T B m =>
    (Finset.Iic m).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩ (rawK n T B)
  refine ⟨Kseq, fun n T B => ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    refine Finset.sup'_le _ _ fun m hm => ?_
    exact Finset.le_sup' (rawK n T B) (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hm).trans hab))
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans
      (Finset.le_sup' (rawK n T B) (Finset.mem_Iic.mpr le_rfl)))
  · intro n S B p v H i₀ hi_succ hδ₆ hcross
    let lam_next := H.candLam i₀
    let lam_succ := H.candLam ⟨i₀.val + 1, hi_succ⟩
    let δ'' := S.delta (H.Λ ++ [lam_next])
    let δ' := S.delta (H.Λ ++ [lam_succ])
    let γ := δ' ^ S.T ^ (n - 1)
    let Dγ := H.DReal γ
    have hraw_le : ∀ m : ℕ, rawK n S.T B m ≤ Kseq n S.T B m :=
      fun m => Finset.le_sup' (rawK n S.T B) (Finset.mem_Iic.mpr le_rfl)
    have hbase0_le : base0 B ≤ Kseq n S.T B 0 := (le_max_left _ _).trans (hraw_le 0)
    have hinv_le : ∀ {c : ℝ}, 0 < c → c⁻¹ ≤ base0 B → (Kseq n S.T B 0)⁻¹ ≤ c := by
      intro c hc hle
      simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hc) (hle.trans hbase0_le)
    have hcviii : (Kseq n S.T B 0)⁻¹ ≤ B.c_viii ∧ B.C_viii ≤ Kseq n S.T B 0 :=
      ⟨hinv_le B.c_viii_pos ((le_max_left _ _).trans (le_max_right _ _)),
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hbase0_le⟩
    have hcxi : (Kseq n S.T B 0)⁻¹ ≤ B.c_xi ∧ B.C_xi ≤ Kseq n S.T B 0 :=
      ⟨hinv_le B.c_xi_pos
          ((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))),
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))).trans hbase0_le⟩
    have hK64 : ∀ m : ℕ, K64 n S.T B.c_viii B.C_x B.C m ≤ Kseq n S.T B m :=
      fun m => ((le_max_left _ _).trans (le_max_right _ _)).trans (hraw_le m)
    have hC'_le : ∀ m : ℕ, K65_raw n S.T 1 B.c_viii B.C_x B.C m + (n : ℝ) * 1 ^ 2 + 2 * 1 + 2 ≤
        Kseq n S.T B m := fun m => by
      have h1 : K65_raw n S.T 1 B.c_viii B.C_x B.C m + (n : ℝ) + 4 ≤ Kseq n S.T B m :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (hraw_le m)
      linarith
    have hleast : IsLeast
        {i : Fin H.candCount | ∃ (hi : i.val + 1 < H.candCount), ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1} i₀ :=
      ⟨⟨hi_succ, hcross.1⟩, fun i hi => hcross.2.1 i hi.1 hi.2⟩
    obtain ⟨αBar, βBar, hFset, _, hσ_eq⟩ := hcross.2.2.2.2.2.2.2.2.2
    have hDReal_eq : ∀ σ ∈ Set.Icc δ'' δ',
        H.DReal σ = σ.rpow (1 / lam_next) * ‖H.c αBar βBar‖.rpow (-(1 / ↑(H.b (αBar + βBar)))) :=
      fun σ hσ => (hσ_eq σ hσ).1
    have hRδ : (1 : ℝ) * S.δ₀.rpow (1 / ↑S.T) < 1 := by
      rw [one_mul]
      have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) S.two_le_T)
      exact Real.rpow_lt_one S.δ₀_pos.le S.δ₀_lt_one (one_div_pos.mpr hT_pos)
    obtain ⟨⟨hδ''_γ, hγ_δ', _, hsm_s, hsm_L⟩, hjet_s, hjet_b, hbd, ⟨_, hR1_ex, hRk_ex, _,
        hviii, hix, hxi_xii⟩, _⟩ :=
      hProp65 H hδ₆ i₀ hi_succ hleast αBar βBar hFset hDReal_eq le_rfl hRδ
    have hγ_mem : γ ∈ Set.Icc δ'' δ' := ⟨hδ''_γ, hγ_δ'⟩
    have hDγ_bds := hσ_eq γ hγ_mem
    have hδ''_pos : 0 < δ'' := S.delta_pos _
    have hδ'_pos : 0 < δ' := S.delta_pos _
    have hγ_pos : 0 < γ := pow_pos hδ'_pos _
    have hDγ_pos : 0 < Dγ :=
      lt_of_lt_of_le (mul_pos H.mT_pos (Real.rpow_pos_of_pos hγ_pos _)) hDγ_bds.2.1
    have he_pos : ∀ k : Fin n, 0 < scaleVec n H.Λ γ Dγ k :=
      scaleVec_pos (fun i hi => entry_pos_of_mem_GammaPrime H.cl_i_mem i hi) hγ_pos hDγ_pos
    have hpoly1 : polydiscR n 1 = unitPolydisc n := by
      ext w; simp [polydiscR, unitPolydisc]
    let e := scaleVec n H.Λ γ Dγ
    let Φ : Cn n → Cn n := fun w => Cn.mk fun k => ↑(e k) * w.ofLp k
    let s := fun i w => γ.rpow (-listRecip n H.Λ i) * H.rSys i (Φ w)
    let L' := fun i => VField.ofCoeff fun k w =>
      ↑(γ.rpow (listRecip n H.Λ i) * (e k)⁻¹) * (H.L i).coeff k (Φ w)
    have hs_eq : ∀ i : Fin n, i.val < H.Λ.length →
        rescaledFnOf H.Λ lam_next γ Dγ H.rSys i = s i := fun i hi => by
      rw [rescaledFnOf_eq_of_lt' H.Λ lam_next γ Dγ H.rSys hi]
      rfl
    have hL'_eq : ∀ j : Fin n, j.val < H.Λ.length →
        rescaledFieldOf H.Λ lam_next γ Dγ H.L j = L' j := fun j hj => by
      rw [rescaledFieldOf_eq_of_lt' H.Λ lam_next γ Dγ H.L he_pos hj]
      rfl
    have hs0_eq : rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩ = s ⟨0, S.n_pos⟩ :=
      hs_eq ⟨0, S.n_pos⟩ (by rw [H.cl_i_len]; exact H.one_le_v)
    have hW_eq : ∀ ν : Fin n → ℕ, H.a ν + (H.b ν : ℝ) / lam_next = listWt (H.Λ ++ [lam_next]) ν := by
      intro ν
      dsimp only [Sec5Standing.a, Sec5Standing.b]
      rw [listWt_append_singleton, H.cl_i_len]
    refine
      { γ_mem := hγ_mem
        Dγ_bounds := hDγ_bds.2
        smooth_s1 := by
          dsimp only
          rw [hs0_eq, ← hpoly1]
          exact hsm_s ⟨0, S.n_pos⟩ (Or.inl rfl)
        smooth_sk := fun k hk1 hkv => by
          rw [hs_eq k (by rw [H.cl_i_len]; exact hkv), ← hpoly1]
          exact hsm_s k (Or.inr ⟨hk1, hkv⟩)
        smooth_L := fun j hj1 hjv => by
          rw [hL'_eq j (by rw [H.cl_i_len]; exact hjv), ← hpoly1]
          have hL_eq : L' j = fun w => ∑ k : Fin n, (L' j).coeff k w • Cn.e k := by
            funext w; apply Cn.ext; intro m
            have hsum_ofLp : ∀ (s : Finset (Fin n)) (f : Fin n → Cn n),
                (∑ k ∈ s, f k).ofLp m = ∑ k ∈ s, (f k).ofLp m := fun s f => by
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih => simp [Finset.sum_insert ha, ih]
            rw [hsum_ofLp]
            rw [Finset.sum_eq_single m]
            · simp [VField.coeff]
            · intro k _ hkm
              simp [PiLp.smul_apply, Ne.symm hkm]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ m))
          rw [hL_eq]
          exact ContDiffOn.sum fun k _ => (hsm_L j k hj1 hjv).smul contDiffOn_const
        bound_s := fun i hi α β w hw => by
          rw [hs_eq i (by
            rw [H.cl_i_len]
            rcases hi with h0 | ⟨_, hlt⟩
            · rw [h0]; exact H.one_le_v
            · exact hlt)]
          rw [← hpoly1] at hw
          have h1 := hbd.1 i hi α β w hw
          have h2 : K65_raw n S.T 1 B.c_viii B.C_x B.C (midxAbs α + midxAbs β) ≤
              Kseq n S.T B (midxAbs α + midxAbs β) :=
            le_trans (by linarith) (hC'_le _)
          exact h1.trans h2
        bound_b := fun j k hj1 hjv α β w hw => by
          rw [hL'_eq j (by rw [H.cl_i_len]; exact hjv)]
          rw [← hpoly1] at hw
          have h1 := hbd.2 j k hj1 hjv α β w hw
          have h2 : K65_raw n S.T 1 B.c_viii B.C_x B.C (midxAbs α + midxAbs β) ≤
              Kseq n S.T B (midxAbs α + midxAbs β) :=
            le_trans (by linarith) (hC'_le _)
          exact h1.trans h2
        exists_R1 := by
          dsimp only
          obtain ⟨R₁', hsm, hz, hdz, heq, hva, hvb, hvc, hvd⟩ := hR1_ex
          rw [hpoly1] at hsm heq hvd
          refine ⟨R₁', hsm, hz, hdz, ?_, hva, hvb, hvc, fun α β w hw => (hvd α β w hw).trans (hC'_le _)⟩
          intro w hw
          rw [hs0_eq]
          exact heq w hw
        exists_Rk := by
          obtain ⟨Rk', hsm, heq, hvia, hvib, hvic⟩ := hRk_ex
          refine ⟨Rk', fun k hk1 hkv => hpoly1 ▸ hsm k hk1 hkv, ?_, hvia, hvib,
            fun k hk1 hkv α β w hw => (hvic k hk1 hkv α β w (hpoly1.symm ▸ hw)).trans (hC'_le _)⟩
          intro k hk1 hkv w hw
          rw [hs_eq k (by rw [H.cl_i_len]; exact hkv)]
          exact heq k hk1 hkv w (hpoly1.symm ▸ hw)
        cl_viii_levi := fun k hk1 hkp w hw => by
          have hklen : k.val < H.Λ.length := by rw [H.cl_i_len]; exact lt_of_le_of_lt hkp H.hpv
          rw [hs0_eq, hL'_eq k hklen]
          have hdt := hviii.1 k hk1 hkp w (hpoly1.symm ▸ hw)
          exact ⟨hcviii.1.trans hdt.1, hdt.2.trans hcviii.2⟩
        cl_viii_det := fun w hw => by
          have hmat :
              leviSubmatrix (rescaledFieldOf H.Λ lam_next γ Dγ H.L) p H.toApproxBoundarySystem.p_lt_n w =
                leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w := by
            ext a b
            have hav : a.val + 1 < v := Nat.lt_of_le_of_lt a.isLt H.hpv
            have hav' : a.val + 1 < n := lt_of_lt_of_le hav H.hvn
            simp only [leviSubmatrix_apply]
            rw [hL'_eq ⟨a.val + 1, hav'⟩ (by simp [H.cl_i_len, hav])]
          rw [hmat]
          have hdt := hviii.2 w (hpoly1.symm ▸ hw)
          exact ⟨hcviii.1.trans hdt.1, hdt.2.trans hcviii.2⟩
        cl_ix_tang := fun i k hi1 hiv hk hki w hw => by
          have hk_len : k.val < H.Λ.length := by
            rw [H.cl_i_len]
            rcases hk with h0 | ⟨_, hlt⟩
            · rw [h0]; exact H.one_le_v
            · exact hlt
          rw [hL'_eq i (by rw [H.cl_i_len]; exact hiv), hs_eq k hk_len]
          exact hix.1 i k hi1 hiv hk hki w (hpoly1.symm ▸ hw)
        cl_ix_orth := fun i j hj1 hjp hi1 hiv hij w hw => by
          have hjv : j.val < v := Nat.lt_of_le_of_lt hjp H.hpv
          rw [hs0_eq, hL'_eq i (by rw [H.cl_i_len]; exact hiv),
            hL'_eq j (by rw [H.cl_i_len]; exact hjv)]
          exact hix.2 i j hj1 hjp hi1 hiv hij w (hpoly1.symm ▸ hw)
        cl_xi_delta := fun k hk1 hkv => by
          have hrange : ∀ x ∈ H.w k, x.1.val < H.Λ.length := by
            intro x hx
            have hx_le := ((hxi_xii.2.1 k hk1 hkv).2 x hx).2
            rw [H.cl_i_len]
            exact Nat.lt_of_le_of_lt hx_le hkv
          rw [hs0_eq, realize_rescaledFieldOf_eq' H.Λ lam_next γ Dγ H.L he_pos (H.w k) hrange]
          have hamp := hxi_xii.2.2.2.2.1 k hk1 hkv
          exact ⟨hcxi.1.trans hamp.1, hamp.2.trans hcxi.2⟩
        cl_xii := fun k hk1 hkv w hw => by
          have hrange_tail : ∀ x ∈ (H.w k).tail, x.1.val < H.Λ.length := by
            intro x hx
            have hx_mem : x ∈ H.w k := _root_.List.mem_of_mem_tail hx
            have hx_le := ((hxi_xii.2.1 k hk1 hkv).2 x hx_mem).2
            rw [H.cl_i_len]
            exact Nat.lt_of_le_of_lt hx_le hkv
          rw [hs_eq k (by rw [H.cl_i_len]; exact hkv), hs0_eq,
            realize_rescaledFieldOf_eq' H.Λ lam_next γ Dγ H.L he_pos (H.w k).tail hrange_tail]
          exact hxi_xii.2.2.2.2.2 k hk1 hkv w (hpoly1.symm ▸ hw)
        eq_6_17 := fun i α β => by
          dsimp
          have hphi : ∀ z k, Φ z k = (e k : ℂ) * z k := fun _ _ => rfl
          have hΦ0 : Φ 0 = 0 := Cn.ext fun k => by simp [Φ]
          have hs_eq_all :
              cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys i) =
                fun y =>
                  ((Real.rpow γ (-(1 / tildeWeightOf H.Λ lam_next i)) : ℝ) : ℂ) *
                    (cplx (H.rSys i) ∘ Φ) y := by
            funext y
            simp only [rescaledFnOf, cplx, Function.comp_apply, Complex.ofReal_mul]
            rfl
          have hde := Catlin.Cited.chainRule_diag_wirt he_pos hphi (cplx (H.rSys i)) α β 0
          have hsp :
              scaleProd e (α + β) =
                Real.rpow γ (headWt H.Λ (α + β)) * Dγ ^ tailAbs v (α + β) := by
            rw [show scaleProd e (α + β) = scaleProd (scaleVec n H.Λ γ Dγ) (α + β) from rfl,
              scaleProd_scaleVec_eq_pow H.Λ hγ_pos Dγ (α + β), H.cl_i_len]
          rw [hs_eq_all, congrFun (wirt_const_mul α β
            ((Real.rpow γ (-(1 / tildeWeightOf H.Λ lam_next i)) : ℝ) : ℂ)
            (cplx (H.rSys i) ∘ Φ)) 0, hde, hΦ0]
          change ((Real.rpow γ (-(1 / tildeWeightOf H.Λ lam_next i)) : ℝ) : ℂ) *
              (((scaleProd e (α + β) : ℝ) : ℂ) * wirt α β (cplx (H.rSys i)) 0) = _
          have hrp : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
          rw [hsp, ← mul_assoc]
          congr 1
          rw [← Complex.ofReal_mul]
          congr 1
          rw [← mul_assoc]
          simp only [hrp]
          rw [← Real.rpow_add hγ_pos]
        jet_6_28 := fun i hi α β => by
          have hi_len : i.val < H.Λ.length := by
            rw [H.cl_i_len]
            rcases hi with h0 | ⟨_, hlt⟩
            · rw [h0]; exact H.one_le_v
            · exact hlt
          have hrec_eq : listRecip n H.Λ i = listRecip n (H.Λ ++ [lam_next]) i := by
            have hi_len' : i.val < (H.Λ ++ [lam_next]).length := by simp; omega
            rw [listRecip_of_lt H.Λ hi_len, listRecip_of_lt (H.Λ ++ [lam_next]) hi_len',
              _root_.List.getElem_append_left hi_len]
          rw [hs_eq i hi_len, inv_tildeWeightOf_eq_listRecip' H.Λ lam_next i, ← hrec_eq]
          have hjt := hjet_s i hi α β
          dsimp only at hjt
          rw [hW_eq (α + β)] at hjt
          have hnn : 0 ≤ Real.rpow (δ'' / γ)
              (listRecip n H.Λ i - listWt (H.Λ ++ [lam_next]) (α + β)) :=
            Real.rpow_nonneg (div_pos (S.delta_pos _) hγ_pos).le _
          exact hjt.trans (mul_le_mul_of_nonneg_right (hK64 _) hnn)
        jet_6_29 := fun j k hj1 hjv α β => by
          have hj_len : j.val < H.Λ.length := by rw [H.cl_i_len]; exact hjv
          have hj_rec : listRecip n H.Λ j = listRecip n (H.Λ ++ [lam_next]) j := by
            have hj_len' : j.val < (H.Λ ++ [lam_next]).length := by simp; omega
            rw [listRecip_of_lt H.Λ hj_len, listRecip_of_lt (H.Λ ++ [lam_next]) hj_len',
              _root_.List.getElem_append_left hj_len]
          rw [hL'_eq j hj_len, inv_tildeWeightOf_eq_listRecip' H.Λ lam_next k,
            inv_tildeWeightOf_eq_listRecip' H.Λ lam_next j, ← hj_rec]
          have hjt := hjet_b j k hj1 hjv α β
          dsimp only at hjt
          rw [hW_eq (α + β)] at hjt
          have hnn : 0 ≤ Real.rpow (δ'' / γ)
              (listRecip n (H.Λ ++ [lam_next]) k - listRecip n H.Λ j -
                listWt (H.Λ ++ [lam_next]) (α + β)) :=
            Real.rpow_nonneg (div_pos (S.delta_pos _) hγ_pos).le _
          exact hjt.trans (mul_le_mul_of_nonneg_right (hK64 _) hnn) }

private theorem inst_interfaceW7a : interfaceW7a where
  lem51 := inst_stmtW7aLem51
  prop53 := inst_stmtW7aProp53
  prop63 := inst_stmtW7aProp63
  prop65 := inst_stmtW7aProp65
  thm34Uniform := stmtW6Thm34Uniform_of_w6 Catlin.C87.W6.thm34Uniform

private theorem dz_two_re' {n : ℕ} (k j : Fin n) (x : Cn n) :
    dz j (cplx (fun w : Cn n => 2 * (w k).re)) x = if j = k then 1 else 0 := by
  have heq : cplx (fun w : Cn n => 2 * (w k).re) =
      (fun w : Cn n => w k) + (fun w : Cn n => conj (w k)) := by
    funext w
    apply Complex.ext
    · simp [cplx]; ring
    · simp [cplx]
  have hd1 : DifferentiableAt ℝ (fun w : Cn n => w k) x :=
    ((EuclideanSpace.proj (𝕜 := ℂ) k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun w : Cn n => conj (w k)) x :=
    Complex.conjCLE.differentiableAt.comp x hd1
  rw [heq, dz_add j hd1 hd2]
  have h1 : dz j (fun w : Cn n => w k) x = if k = j then 1 else 0 := dz_coord j k x
  have h2 : dz j (fun w : Cn n => conj (w k)) x = 0 := by
    have hbar := dzbar_of_differentiableAt_complex (x := x)
      (EuclideanSpace.proj (𝕜 := ℂ) k).differentiableAt j
    change dzbar j (fun w : Cn n => w k) x = 0 at hbar
    have hc : dz j (fun w : Cn n => conj (w k)) x = conj (dzbar j (fun w : Cn n => w k) x) := by
      rw [conj_dzbar]
    rw [hc, hbar, map_zero]
  rw [h1, h2, add_zero]
  simp only [eq_comm]

private theorem wirt_comp_add_left' {n : ℕ} (a : Cn n) {U V : Set (Cn n)}
    (hU : IsOpen U) (hV : IsOpen V) (hMaps : Set.MapsTo (fun u => a + u) V U) :
    ∀ (k : ℕ) (g : Cn n → ℂ), ContDiffOn ℝ ∞ g U →
      ∀ (α β : Fin n → ℕ), midxAbs α + midxAbs β = k →
        ∀ u ∈ V, wirt α β (fun x => g (a + x)) u = wirt α β g (a + u) := by
  intro k
  induction k with
  | zero =>
    intro g _ α β hαβ u _
    have hα0 : α = 0 := funext fun j => by
      have hj : α j ≤ midxAbs α :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change α j = 0; omega
    have hβ0 : β = 0 := funext fun j => by
      have hj : β j ≤ midxAbs β :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change β j = 0; omega
    subst hα0; subst hβ0
    simp [wirt_zero]
  | succ k ih =>
    intro g hg α β hαβ u hu
    let ψ : Cn n → Cn n := fun y => a + y
    have hψ_diff : Differentiable ℂ ψ := (differentiable_const a).add differentiable_id
    have hfd_ψ : ∀ y : Cn n, fderiv ℂ ψ y = ContinuousLinearMap.id ℂ (Cn n) := fun y => by
      have h1 : HasFDerivAt ψ (0 + ContinuousLinearMap.id ℂ (Cn n)) y :=
        (hasFDerivAt_const a y).add (hasFDerivAt_id y)
      rw [zero_add] at h1
      exact h1.fderiv
    have hdz_ψ : ∀ (i j : Fin n) (y : Cn n), dz j (fun z => ψ z i) y = (Cn.e j : Cn n) i := by
      intro i j y
      change dzDir (Cn.e j) (fun z => ψ z i) y = (Cn.e j : Cn n) i
      rw [← fderiv_complex_coord (hψ_diff y), hfd_ψ y, ContinuousLinearMap.id_apply]
    have hψ_cd : ContDiffOn ℝ ∞ ψ V := hψ_diff.differentiableOn.contDiffOn_real hV le_rfl
    have hsm_gψ : ContDiffOn ℝ ∞ (g ∘ ψ) V := hg.comp hψ_cd hMaps
    have hαβ_pos : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h
      push Not at h
      simp [h.1, h.2] at hαβ
    rcases hαβ_pos with hα | hβ
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, α j ≠ 0 := by
        by_contra h; push Not at h; exact hα (funext h)
      let α₀ : Fin n → ℕ := fun i => if i = j then α i - 1 else α i
      have hα_eq : α = α₀ + Pi.single j 1 := funext fun i => by
        by_cases hij : i = j <;> simp [α₀, hij]; omega
      have hα₀_abs : midxAbs α₀ + midxAbs β = k := by
        have h1 : midxAbs (α₀ + Pi.single j 1) = midxAbs α₀ + 1 := by
          simp [midxAbs, Finset.sum_add_distrib]
        rw [hα_eq, h1] at hαβ
        omega
      have hev : dz j (g ∘ ψ) =ᶠ[nhds u] fun y => dz j g (ψ y) := by
        filter_upwards [hV.mem_nhds hu] with y hy
        have hgy : DifferentiableAt ℝ g (ψ y) :=
          (hg.contDiffAt (hU.mem_nhds (hMaps hy))).differentiableAt (by simp)
        rw [dz_comp_holomorphic hgy (hψ_diff y), Finset.sum_eq_single j]
        · rw [hdz_ψ j j y, Cn.e_apply]; simp
        · intro i _ hij
          rw [hdz_ψ i j y, Cn.e_apply]; simp [hij]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
      have hwirt_dz : wirt α β (g ∘ ψ) u = wirt α₀ β (dz j (g ∘ ψ)) u := by
        rw [hα_eq]
        exact (wirt_dz_on j α₀ β hsm_gψ hV (by simp) hu).symm
      change wirt α β (g ∘ ψ) u = wirt α β g (ψ u)
      rw [hwirt_dz, wirt_congr_of_eventuallyEq α₀ β hev,
        ih (dz j g) (hg.dz hU j) α₀ β hα₀_abs u hu, hα_eq,
        ← wirt_dz_on j α₀ β hg hU (by simp) (hMaps hu)]
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, β j ≠ 0 := by
        by_contra h; push Not at h; exact hβ (funext h)
      let β₀ : Fin n → ℕ := fun i => if i = j then β i - 1 else β i
      have hβ_eq : β = β₀ + Pi.single j 1 := funext fun i => by
        by_cases hij : i = j <;> simp [β₀, hij]; omega
      have hβ₀_abs : midxAbs α + midxAbs β₀ = k := by
        have h1 : midxAbs (β₀ + Pi.single j 1) = midxAbs β₀ + 1 := by
          simp [midxAbs, Finset.sum_add_distrib]
        rw [hβ_eq, h1] at hαβ
        omega
      have hev : dzbar j (g ∘ ψ) =ᶠ[nhds u] fun y => dzbar j g (ψ y) := by
        filter_upwards [hV.mem_nhds hu] with y hy
        have hgy : DifferentiableAt ℝ g (ψ y) :=
          (hg.contDiffAt (hU.mem_nhds (hMaps hy))).differentiableAt (by simp)
        rw [dzbar_comp_holomorphic hgy (hψ_diff y), Finset.sum_eq_single j]
        · rw [hdz_ψ j j y, Cn.e_apply]; simp
        · intro i _ hij
          rw [hdz_ψ i j y, Cn.e_apply]; simp [hij]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
      have hwirt_dzbar : wirt α β (g ∘ ψ) u = wirt α β₀ (dzbar j (g ∘ ψ)) u := by
        rw [hβ_eq]
        exact (wirt_dzbar_on j α β₀ hsm_gψ hV (by simp) hu).symm
      change wirt α β (g ∘ ψ) u = wirt α β g (ψ u)
      rw [hwirt_dzbar, wirt_congr_of_eventuallyEq α β₀ hev,
        ih (dzbar j g) (hg.dzbar hU j) α β₀ hβ₀_abs u hu, hβ_eq,
        ← wirt_dzbar_on j α β₀ hg hU (by simp) (hMaps hu)]

private theorem buildStage3 {n : ℕ} (S' : standing n)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    {U_open : Set (Cn n)} (hU_open : IsOpen U_open)
    (hU₀_eq : S'.U₀ = Metric.ball S'.z₀ ρ₀)
    (hcl_sub : Metric.closedBall S'.z₀ ρ₀ ⊆ U_open)
    (hsm_r' : ContDiffOn ℝ ∞ S'.r U_open)
    (hdr_ne_cl : ∀ z ∈ closure S'.U₀, fderiv ℝ S'.r z ≠ 0)
    (hdz0' : dz ⟨0, S'.n_pos⟩ (cplx S'.r) S'.z₀ ≠ 0) :
    Nonempty (Stage3Data S') := by
  let idx0 : Fin n := ⟨0, S'.n_pos⟩
  let K_cb : Set (Cn n) := Metric.closedBall S'.z₀ ρ₀
  have hKcb_compact : IsCompact K_cb := isCompact_closedBall S'.z₀ ρ₀
  have hcl_sub_Kcb : closure S'.U₀ ⊆ K_cb := by
    rw [hU₀_eq]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  let termMax : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p =>
    sSup ((fun z => ‖wirt p.1 p.2 (cplx S'.r) z‖) '' K_cb)
  have hterm_nonneg : ∀ p, 0 ≤ termMax p := fun p =>
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  let r_norm : ℕ → ℝ := fun m =>
    1 + ∑ p ∈ Catlin.Standard.Calculus.biMidxLe n m, termMax p
  have hr_norm_nonneg : ∀ m : ℕ, 0 ≤ r_norm m := fun m => by
    have : 0 ≤ ∑ p ∈ Catlin.Standard.Calculus.biMidxLe n m, termMax p :=
      Finset.sum_nonneg fun p _ => hterm_nonneg p
    dsimp [r_norm]
    linarith
  have hr_norm_bound : ∀ (m : ℕ) (α β : Fin n → ℕ),
      midxAbs α + midxAbs β ≤ m → ∀ z ∈ closure S'.U₀, ‖wirt α β (cplx S'.r) z‖ ≤ r_norm m := by
    intro m α β hαβ z hz
    have hzK : z ∈ K_cb := hcl_sub_Kcb hz
    have hcont : ContinuousOn (fun w => ‖wirt α β (cplx S'.r) w‖) K_cb :=
      ((hsm_r'.cplx.wirt hU_open α β).continuousOn.mono hcl_sub).norm
    have hbdd : BddAbove ((fun w => ‖wirt α β (cplx S'.r) w‖) '' K_cb) :=
      (hKcb_compact.image_of_continuousOn hcont).bddAbove
    have hle1 : ‖wirt α β (cplx S'.r) z‖ ≤ termMax (α, β) :=
      le_csSup hbdd ⟨z, hzK, rfl⟩
    have hmem : (α, β) ∈ Catlin.Standard.Calculus.biMidxLe n m :=
      Catlin.Standard.Calculus.mem_biMidxLe.mpr hαβ
    have hle2 : termMax (α, β) ≤ ∑ p ∈ Catlin.Standard.Calculus.biMidxLe n m, termMax p :=
      Finset.single_le_sum (fun p _ => hterm_nonneg p) hmem
    dsimp [r_norm]
    linarith
  let c_dz1 : ℝ := ‖dz idx0 (cplx S'.r) S'.z₀‖ / 2
  have hc_dz1_pos : 0 < c_dz1 := by
    have : 0 < ‖dz idx0 (cplx S'.r) S'.z₀‖ := norm_pos_iff.mpr hdz0'
    positivity
  have hS'_U₀_open : IsOpen S'.U₀ := S'.isDefiningOn.isOpen
  have hS'_sm : ContDiffOn ℝ ∞ S'.r S'.U₀ := S'.isDefiningOn.smooth
  have hS'_z₀_U₀ : S'.z₀ ∈ S'.U₀ := S'.z₀_mem_U₀
  have hcont_dz : ContinuousAt (fun z => ‖dz idx0 (cplx S'.r) z‖) S'.z₀ :=
    ((hS'_sm.cplx.dz hS'_U₀_open idx0).continuousOn.continuousAt
      (hS'_U₀_open.mem_nhds hS'_z₀_U₀)).norm
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := Metric.continuousAt_iff.mp hcont_dz c_dz1 hc_dz1_pos
  let rad_U₁ : ℝ := min (ρ₀ / 2) (δ₁ / 2)
  have hrad_pos : 0 < rad_U₁ := lt_min (by positivity) (by positivity)
  have hclosedBall_sub : Metric.closedBall S'.z₀ rad_U₁ ⊆ S'.U₀ := by
    intro z hz
    rw [hU₀_eq, Metric.mem_ball]
    have hle1 : dist z S'.z₀ ≤ rad_U₁ := Metric.mem_closedBall.mp hz
    have hle2 : rad_U₁ ≤ ρ₀ / 2 := min_le_left _ _
    linarith
  have hdz1_ge : ∀ z ∈ Metric.closedBall S'.z₀ rad_U₁, c_dz1 ≤ ‖dz idx0 (cplx S'.r) z‖ := by
    intro z hz
    have h1 : dist z S'.z₀ ≤ rad_U₁ := Metric.mem_closedBall.mp hz
    have h2 : rad_U₁ ≤ δ₁ / 2 := min_le_right _ _
    have hlt : dist z S'.z₀ < δ₁ := by linarith
    have hdiff := hδ₁_lt hlt
    rw [Real.dist_eq, abs_lt] at hdiff
    dsimp only [c_dz1] at *
    linarith
  have hS'_one_le_T : 1 ≤ S'.T := le_trans (by decide) S'.two_le_T
  obtain ⟨C_gen, _, hC_gen_pos, _, hnp_all⟩ := normalPureJet n S'.T hS'_one_le_T
  let f_pt : Cn n → Cn n → ℝ := fun z₀' u => S'.r (z₀' + u)
  have hf_at : ∀ z₀' ∈ Metric.closedBall S'.z₀ rad_U₁ ∩ frontier S'.Ω,
      ContDiffAt ℝ (↑(S'.T + 1)) (f_pt z₀') 0 := fun z₀' hz₀' => by
    have h1 : ContDiffAt ℝ ∞ S'.r z₀' :=
      hS'_sm.contDiffAt (hS'_U₀_open.mem_nhds (hclosedBall_sub hz₀'.1))
    have h1' : ContDiffAt ℝ ∞ S'.r (z₀' + 0) := by rw [add_zero]; exact h1
    have h2 : ContDiffAt ℝ ∞ (fun u : Cn n => z₀' + u) 0 :=
      (contDiff_const.add contDiff_id).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (f_pt z₀') 0 := h1'.comp 0 h2
    exact h3.of_le (by simp)
  have hwirt_fpt : ∀ z₀' ∈ Metric.closedBall S'.z₀ rad_U₁ ∩ frontier S'.Ω,
      ∀ (α β : Fin n → ℕ), wirt α β (cplx (f_pt z₀')) 0 = wirt α β (cplx S'.r) z₀' := by
    intro z₀' hz₀' α β
    have hmaps : Set.MapsTo (fun u : Cn n => z₀' + u) (Metric.ball 0 (ρ₀ / 2)) S'.U₀ := by
      intro u hu
      rw [hU₀_eq, Metric.mem_ball]
      have h1 : dist z₀' S'.z₀ ≤ rad_U₁ := Metric.mem_closedBall.mp hz₀'.1
      have h2 : rad_U₁ ≤ ρ₀ / 2 := min_le_left _ _
      have h3 : ‖u‖ < ρ₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      calc dist (z₀' + u) S'.z₀
          ≤ dist (z₀' + u) z₀' + dist z₀' S'.z₀ := dist_triangle _ _ _
        _ = ‖u‖ + dist z₀' S'.z₀ := by simp [dist_eq_norm]
        _ < ρ₀ / 2 + ρ₀ / 2 := by linarith
        _ = ρ₀ := by ring
    have hceq : cplx (f_pt z₀') = fun u => cplx S'.r (z₀' + u) := rfl
    rw [hceq]
    simpa using wirt_comp_add_left' z₀' hS'_U₀_open Metric.isOpen_ball hmaps
      (midxAbs α + midxAbs β) (cplx S'.r) hS'_sm.cplx α β rfl 0
      (Metric.mem_ball_self (by positivity))
  have hdz_fpt : ∀ z₀' ∈ Metric.closedBall S'.z₀ rad_U₁ ∩ frontier S'.Ω,
      dz idx0 (cplx (f_pt z₀')) 0 = dz idx0 (cplx S'.r) z₀' := by
    intro z₀' hz₀'
    rw [← wirt_unitMidx_left idx0 (cplx (f_pt z₀')), hwirt_fpt z₀' hz₀' (unitMidx idx0) 0,
      wirt_unitMidx_left]
  have hdz_fpt_ne : ∀ z₀' ∈ Metric.closedBall S'.z₀ rad_U₁ ∩ frontier S'.Ω,
      dz idx0 (cplx (f_pt z₀')) 0 ≠ 0 := by
    intro z₀' hz₀'
    rw [hdz_fpt z₀' hz₀']
    exact norm_pos_iff.mp (lt_of_lt_of_le hc_dz1_pos (hdz1_ge z₀' hz₀'.1))
  let initShearPoly : Cn n → Cn n → ℂ := fun z₀' =>
    @dite _ (z₀' ∈ Metric.closedBall S'.z₀ rad_U₁ ∩ frontier S'.Ω) (Classical.propDecidable _)
      (fun hz => Classical.choose (hnp_all (k := idx0) (f := f_pt z₀') (hf_at z₀' hz) (hdz_fpt_ne z₀' hz)).1)
      (fun _ => 0)
  have hinit_spec : ∀ z₀' (hz : z₀' ∈ Metric.closedBall S'.z₀ rad_U₁ ∩ frontier S'.Ω),
      IsHolPolyFn (initShearPoly z₀') ∧
      initShearPoly z₀' 0 = 0 ∧
      (∀ z w : Cn n, (∀ i : Fin n, idx0 < i → z.ofLp i = w.ofLp i) →
        initShearPoly z₀' z = initShearPoly z₀' w) ∧
      (∀ ν : Fin n → ℕ, S'.T < midxAbs ν → wirt ν 0 (initShearPoly z₀') = 0) ∧
      SatisfiesPJ S'.T idx0 (f_pt z₀' ∘ coordShear idx0 (dz idx0 (cplx (f_pt z₀')) 0)⁻¹ (initShearPoly z₀')) := by
    intro z₀' hz
    dsimp only [initShearPoly]
    rw [dite_eq_left_of_eq_true (eq_true hz)]
    exact (Classical.choose_spec
      (hnp_all (k := idx0) (f := f_pt z₀') (hf_at z₀' hz) (hdz_fpt_ne z₀' hz)).1).1
  let C_χ : ℝ := C_gen c_dz1⁻¹ (r_norm S'.T)
  have hC_χ_pos : 0 < C_χ := hC_gen_pos c_dz1⁻¹ (r_norm S'.T)
  let r₀ : ℝ := min 1 ((ρ₀ / 4) / (2 * (n : ℝ) * (n : ℝ) * C_χ + 1))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (by positivity)
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  have hr₀_mem : r₀ ∈ Set.Ioc 0 1 := ⟨hr₀_pos, hr₀_le1⟩
  obtain ⟨C_comp, _, hnear⟩ := nearIdComp n S'.T
  exact ⟨{
    dr_ne_closure := hdr_ne_cl
    r_norm := r_norm
    hr_norm_nonneg := hr_norm_nonneg
    hr_norm_bound := hr_norm_bound
    rad_U₁ := rad_U₁
    hrad_U₁_pos := hrad_pos
    closedBall_U₁_sub := hclosedBall_sub
    c_dz1 := c_dz1
    hc_dz1_pos := hc_dz1_pos
    h_dz1_ge := hdz1_ge
    initShearPoly := initShearPoly
    h_initShear_poly := fun z₀' hz => (hinit_spec z₀' hz).1
    h_initShear_zero := fun z₀' hz => (hinit_spec z₀' hz).2.1
    h_initShear_tail := fun z₀' hz z w hzw => by
      refine (hinit_spec z₀' hz).2.2.1 z w fun i hi => hzw i ?_
      exact Nat.succ_le_of_lt hi
    h_initShear_deg := fun z₀' hz => (hinit_spec z₀' hz).2.2.2.1
    h_initShear_pj := fun z₀' hz => by
      have h := (hinit_spec z₀' hz).2.2.2.2
      rwa [hdz_fpt z₀' hz] at h
    r₀ := r₀
    hr₀_mem := hr₀_mem
    h_initChart_mapsTo := fun z₀' hz ζ hζ => by
      have hsp := hinit_spec z₀' hz
      have hnp_z := (hnp_all (k := idx0) (f := f_pt z₀') (hf_at z₀' hz) (hdz_fpt_ne z₀' hz)).2
        (initShearPoly z₀') hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2
      let a := dz idx0 (cplx (f_pt z₀')) 0
      let χ := coordShear idx0 a⁻¹ (initShearPoly z₀')
      let χInv := coordShearInv idx0 a⁻¹ (initShearPoly z₀')
      have hadm : AdmissibleMap idx0 χ := hnp_z.1.1
      have hχ0 : χ 0 = 0 := hadm.map_zero
      have hχ_diff : Differentiable ℂ χ := hadm.isPolyAutomorphism.1.differentiable
      have hfull_le : fullCTnormScalar S'.T {0} (cplx (f_pt z₀')) ≤ r_norm S'.T := by
        unfold fullCTnormScalar
        have hnn : (Standard.Calculus.biMidxLe n S'.T).sup
            (fun p => (sSup ((fun z => ‖wirt p.1 p.2 (cplx (f_pt z₀')) z‖) '' {0})).toNNReal) ≤
            (⟨r_norm S'.T, hr_norm_nonneg S'.T⟩ : NNReal) := by
          refine Finset.sup_le fun p hp => ?_
          refine Real.toNNReal_le_iff_le_coe.mpr ?_
          change sSup _ ≤ r_norm S'.T
          refine csSup_le (Set.image_nonempty.mpr ⟨0, rfl⟩) ?_
          rintro _ ⟨u, hu, rfl⟩
          rw [Set.mem_singleton_iff] at hu
          subst hu
          dsimp only
          rw [hwirt_fpt z₀' hz p.1 p.2]
          have hp_le : midxAbs p.1 + midxAbs p.2 ≤ S'.T :=
            Catlin.Standard.Calculus.mem_biMidxLe.mp hp
          exact hr_norm_bound S'.T p.1 p.2 hp_le z₀' (subset_closure (hclosedBall_sub hz.1))
        exact NNReal.coe_le_coe.mpr hnn
      have ha_ge : (c_dz1⁻¹)⁻¹ ≤ ‖a‖ := by
        rw [inv_inv]
        simpa only [a, hdz_fpt z₀' hz] using hdz1_ge z₀' hz.1
      have hct_sum : CTnorm S'.T (closedPolydiscR n 8) χ +
          CTnorm S'.T (closedPolydiscR n 8) χInv ≤ C_χ :=
        hnp_z.2.2.1 (inv_pos.mpr hc_dz1_pos) ha_ge hfull_le
      have hct_le : CTnorm S'.T (closedPolydiscR n 8) χ ≤ C_χ := by
        have hnn := CTnorm_nonneg S'.T (closedPolydiscR n 8) χInv
        linarith
      have hnr := hnear (ρ := 2) (s := 1) (by norm_num) ⟨zero_lt_one, le_rfl⟩
        (F := χ) (G := _root_.id) (f := χ) hχ_diff differentiable_id hχ_diff
        (by rw [sub_self, CTnorm_zero]; exact zero_le_one)
      have hu_mem : (r₀ : ℂ) • ζ ∈ closedPolydiscR n 2 := fun j => by
        rw [PiLp.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
        have h1 : r₀ * ‖ζ j‖ ≤ 1 * 2 := mul_le_mul hr₀_le1 (hζ j) (norm_nonneg _) zero_le_one
        linarith
      have h0_mem : (0 : Cn n) ∈ closedPolydiscR n 2 := zero_mem_closedPolydiscR (by norm_num)
      have hsup_diff := hnr.2.2.2.1 ((r₀ : ℂ) • ζ) hu_mem 0 h0_mem
      rw [hχ0, sub_zero, sub_zero] at hsup_diff
      have hC1_le : C1seminorm (closedPolydiscR n 2) χ ≤ C_χ := by
        have h1 := hnr.2.2.2.2
        have h2 : CTnorm 1 (closedPolydiscR n 2) χ ≤ CTnorm S'.T (closedPolydiscR n 2) χ :=
          CTnorm_mono_deg hS'_one_le_T _ _
        have h3 : CTnorm S'.T (closedPolydiscR n 2) χ ≤ CTnorm S'.T (closedPolydiscR n 8) χ :=
          CTnorm_mono_set (closedPolydiscR_mono (by norm_num)) (isCompact_closedPolydiscR 8) hχ_diff
        exact h1.trans (h2.trans (h3.trans hct_le))
      have hsup_u : supNorm ((r₀ : ℂ) • ζ) ≤ 2 * r₀ := by
        rw [Catlin.Cited.cnSupNorm_le_iff (by positivity)]
        intro j
        rw [PiLp.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
        exact (mul_le_mul_of_nonneg_left (hζ j) hr₀_pos.le).trans_eq (mul_comm _ _)
      have hsup_χ : supNorm (χ ((r₀ : ℂ) • ζ)) ≤ (n : ℝ) * C_χ * (2 * r₀) := by
        have h1 : (n : ℝ) * C1seminorm (closedPolydiscR n 2) χ * supNorm ((r₀ : ℂ) • ζ) ≤
            (n : ℝ) * C_χ * (2 * r₀) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hC1_le (Nat.cast_nonneg (α := ℝ) n))
            hsup_u (Catlin.Cited.cnSupNorm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC_χ_pos.le)
        exact hsup_diff.trans h1
      have hnorm_χ : ‖χ ((r₀ : ℂ) • ζ)‖ ≤ (n : ℝ) * supNorm (χ ((r₀ : ℂ) • ζ)) := by
        have hsq : ‖χ ((r₀ : ℂ) • ζ)‖ ^ 2 ≤ ((n : ℝ) * supNorm (χ ((r₀ : ℂ) • ζ))) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have hsum : ∑ j : Fin n, ‖χ ((r₀ : ℂ) • ζ) j‖ ^ 2 ≤
              ∑ _ : Fin n, supNorm (χ ((r₀ : ℂ) • ζ)) ^ 2 :=
            Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (norm_nonneg _) (Catlin.Cited.norm_coord_le_cnSupNorm _ j) 2
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S'.n_pos
          have hnn : 0 ≤ supNorm (χ ((r₀ : ℂ) • ζ)) ^ 2 := sq_nonneg _
          calc ∑ j : Fin n, ‖χ ((r₀ : ℂ) • ζ) j‖ ^ 2
              ≤ (n : ℝ) * supNorm (χ ((r₀ : ℂ) • ζ)) ^ 2 := hsum
            _ ≤ (n : ℝ) ^ 2 * supNorm (χ ((r₀ : ℂ) • ζ)) ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ hnn
                nlinarith
            _ = ((n : ℝ) * supNorm (χ ((r₀ : ℂ) • ζ))) ^ 2 := by ring
        have hrhs : 0 ≤ (n : ℝ) * supNorm (χ ((r₀ : ℂ) • ζ)) :=
          mul_nonneg (Nat.cast_nonneg _) (Catlin.Cited.cnSupNorm_nonneg _)
        nlinarith [norm_nonneg (χ ((r₀ : ℂ) • ζ))]
      have hχ_lt : ‖χ ((r₀ : ℂ) • ζ)‖ < ρ₀ / 2 := by
        have h1 : ‖χ ((r₀ : ℂ) • ζ)‖ ≤ 2 * (n : ℝ) * (n : ℝ) * C_χ * r₀ := by
          calc ‖χ ((r₀ : ℂ) • ζ)‖
              ≤ (n : ℝ) * supNorm (χ ((r₀ : ℂ) • ζ)) := hnorm_χ
            _ ≤ (n : ℝ) * ((n : ℝ) * C_χ * (2 * r₀)) :=
                mul_le_mul_of_nonneg_left hsup_χ (Nat.cast_nonneg _)
            _ = 2 * (n : ℝ) * (n : ℝ) * C_χ * r₀ := by ring
        have hr0_bd : r₀ ≤ (ρ₀ / 4) / (2 * (n : ℝ) * (n : ℝ) * C_χ + 1) := min_le_right _ _
        have hden_pos : 0 < 2 * (n : ℝ) * (n : ℝ) * C_χ + 1 := by positivity
        have h2 : (2 * (n : ℝ) * (n : ℝ) * C_χ) * r₀ < ρ₀ / 2 := by
          calc (2 * (n : ℝ) * (n : ℝ) * C_χ) * r₀
              ≤ (2 * (n : ℝ) * (n : ℝ) * C_χ) * ((ρ₀ / 4) / (2 * (n : ℝ) * (n : ℝ) * C_χ + 1)) :=
                mul_le_mul_of_nonneg_left hr0_bd (by positivity)
            _ < (2 * (n : ℝ) * (n : ℝ) * C_χ + 1) * ((ρ₀ / 4) / (2 * (n : ℝ) * (n : ℝ) * C_χ + 1)) := by
                have hlt : 2 * (n : ℝ) * (n : ℝ) * C_χ < 2 * (n : ℝ) * (n : ℝ) * C_χ + 1 := by linarith
                exact mul_lt_mul_of_pos_right hlt (by positivity)
            _ = ρ₀ / 4 := by field_simp [hden_pos.ne']
            _ < ρ₀ / 2 := by linarith
        linarith
      have hdist_z₀' : dist z₀' S'.z₀ ≤ ρ₀ / 2 :=
        (Metric.mem_closedBall.mp hz.1).trans (min_le_left _ _)
      rw [hU₀_eq, Metric.mem_ball]
      calc dist (z₀' + coordShear idx0 (dz idx0 (cplx S'.r) z₀')⁻¹ (initShearPoly z₀') ((r₀ : ℂ) • ζ)) S'.z₀
          = dist (z₀' + χ ((r₀ : ℂ) • ζ)) S'.z₀ := by simp only [χ, a, hdz_fpt z₀' hz]
        _ ≤ dist (z₀' + χ ((r₀ : ℂ) • ζ)) z₀' + dist z₀' S'.z₀ := dist_triangle _ _ _
        _ = ‖χ ((r₀ : ℂ) • ζ)‖ + dist z₀' S'.z₀ := by simp [dist_eq_norm]
        _ < ρ₀ / 2 + ρ₀ / 2 := by linarith
        _ = ρ₀ := by ring
  }⟩

private theorem dz_zero_of_fderiv_zero {n : ℕ} (idx : Fin n) {g : Cn n → ℝ}
    (hg : DifferentiableAt ℝ g 0) (h0 : fderiv ℝ g 0 = 0) :
    dz idx (cplx g) 0 = 0 := by
  have hc : HasFDerivAt (cplx g) (Complex.ofRealCLM.comp (fderiv ℝ g 0)) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp 0 hg.hasFDerivAt
  rw [h0, ContinuousLinearMap.comp_zero] at hc
  change dzDir (Cn.e idx) (cplx g) 0 = 0
  simp [dzDir, hc.fderiv]

private theorem hasFDerivAt_coord_norm_sq_zero {n : ℕ} (k : Fin n) :
    HasFDerivAt (fun w : Cn n => ‖w k‖ ^ 2) (0 : Cn n →L[ℝ] ℝ) 0 := by
  let hp : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) k : Cn n →L[ℂ] ℂ).restrictScalars ℝ
  have hsq : HasFDerivAt (fun w : Cn n => ‖hp w‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ (hp 0)).comp hp)) 0 :=
    (hp.hasFDerivAt (x := (0 : Cn n))).norm_sq
  have h0 : hp 0 = 0 := map_zero hp
  rw [h0, map_zero, ContinuousLinearMap.zero_comp, smul_zero] at hsq
  exact hsq

private theorem buildConstantOrder {n : ℕ} (S' : standing n)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    {U_open : Set (Cn n)} (hU_open : IsOpen U_open)
    (hU₀_eq : S'.U₀ = Metric.ball S'.z₀ ρ₀)
    (hcl_sub : Metric.closedBall S'.z₀ ρ₀ ⊆ U_open)
    (hsm_r' : ContDiffOn ℝ ∞ S'.r U_open)
    (hdr_ne_cl : ∀ z ∈ closure S'.U₀, fderiv ℝ S'.r z ≠ 0)
    (hdz0' : dz ⟨0, S'.n_pos⟩ (cplx S'.r) S'.z₀ ≠ 0)
    (hI : interfaceW7a) :
    Nonempty (constantOrder S') := by
  obtain ⟨st3⟩ := buildStage3 S' hρ₀_pos hU_open hU₀_eq hcl_sub hsm_r' hdr_ne_cl hdz0'
  obtain ⟨C_comp, hC_comp1, hnear⟩ := nearIdComp n S'.T
  let C_lift_fn : ConstPackage → ℝ := fun P => Classical.choose (lift n P)
  have hC_lift_pos : ∀ P : ConstPackage, 0 < C_lift_fn P :=
    fun P => (Classical.choose_spec (lift n P)).1
  obtain ⟨F_ren, η_ren, C_ren, hren_pos, hren⟩ := renormalize n S'.T
  obtain ⟨K₁_fn, hinit⟩ := initial
  obtain ⟨F73, κ_fn, C_E_fn, δ_73_core, h73_pos, h73⟩ := thm73 n S'.T
  let ops : Stage4Ops :=
    { K₁ := K₁_fn n S'.T st3.r₀ st3.c_dz1 st3.r_norm
      F73 := F73
      Fren := F_ren
      κ_fn := κ_fn
      hκ_fn := fun K => (h73_pos K).1
      C_E_fn := C_E_fn
      hCE_fn := fun K => (h73_pos K).2.1
      C_ren_fn := C_ren
      hC_ren_fn := fun K => (hren_pos K).2
      η_ren_fn := η_ren
      hη_ren_fn := fun K => (hren_pos K).1
      C_lift_fn := C_lift_fn
      hC_lift_fn := hC_lift_pos
      C_comp := C_comp
      hC_comp := hC_comp1 }
  have hinit_S' := hinit S' st3
  obtain ⟨δ_init_core, hδ_init_pos, hinit_at, _⟩ := hinit_S'.1
  have h73_S' := h73.1 (S := S') rfl
  have h4 : Stage4Sound S' st3 ops :=
    { comp_sound := fun {ρ s} hρ hs {f G} hf hG hle =>
        (hnear hρ hs differentiable_id hG hf hle).2.1
      lift_sound := fun {δ₀} _ _ {z₀'} _ _ {g P Ctow C_E_star κ_star Λ_d} T₀ {z'} hClt hz' idx =>
        (((Classical.choose_spec (lift n P)).2 T₀ hz').1 hClt.le idx).1.trans
          (((Classical.choose_spec (lift n P)).2 T₀ hz').1 hClt.le idx).2
      ren_sound := fun {δ₀} hδ₀_pos hδ₀_lt {z₀'} hz₀U hz₀f {R R' K p μ} sys {w₀ η}
          _ hR _ hη_le hw₀ hz'U hz'f hR'1 hR'_le => by
        obtain ⟨hz'U', Θ, ΘInv, N_step, _, _, hΘp, hΘIp, hL, hRinv, hUT, hTT, h0,
          hThmN, hThmIN, _, hpre⟩ :=
          hren K rfl hR sys hw₀ hη_le hz'f
        obtain ⟨pre, hr, _, hψ, _, _, hPi, hΛ, hsat1, _⟩ := hpre hR'1 hR'_le
        exact ⟨⟨pre, hΛ, hPi, hsat1, Θ, ΘInv, hΘp, hΘIp, hL, hRinv, hUT, hTT, h0,
          hThmN, hThmIN, hψ, fun i _ z _ => by rw [hr]; rfl⟩⟩
      init_sound := ⟨δ_init_core, hδ_init_pos, hinit_at⟩
      ext_sound := h73_S'.1 }
  let st6 : ConstantOrderUpToStage6 S' :=
    ConstantOrderUpToStage6.ofInterfaceW7a st3 ops h4 hI
  obtain ⟨δ_tail, hδ_tail_pos, htail_fn⟩ :=
    Catlin.C87.W7b.tailDisc n S'.T (ops.one_le_C_star S') (ops.c_star_mem_Ioc S')
      ⟨(ops.KStarAll S').c_Pi_pos, (ops.KStarAll S').c_Pi_le_one⟩
      st6.hc34_pos (st3.hr_norm_nonneg 1)
  obtain ⟨C_jet, N_fdb, hC_jet_pos, hN_fdb_ge1, htransfer⟩ := transfer
  let δ_tr_fn : ℕ → ℝ := fun g =>
    let C_val := C_jet n S'.T (st6.Ctow (g + 1)) st6.C_E_star
    let c1_flat := st6.κ_star / (C_val ^ S'.T * N_fdb n S'.T ^ 2)
    let K_T := (st6.KStar (g + 1)).toSeq S'.T
    let m_tr := min (1 / 2) (min (c1_flat / 2) (c1_flat / (2 * max 1 K_T)))
    m_tr ^ (6 * S'.T ^ n)
  have hδ_tr_bounds : ∀ g : ℕ,
      let C_val := C_jet n S'.T (st6.Ctow (g + 1)) st6.C_E_star
      let c1_flat := st6.κ_star / (C_val ^ S'.T * N_fdb n S'.T ^ 2)
      let K_T := (st6.KStar (g + 1)).toSeq S'.T
      0 < δ_tr_fn g ∧
      (δ_tr_fn g).rpow ((S'.T : ℝ) ^ n)⁻¹ < c1_flat ∧
      c1_flat⁻¹ * max 1 K_T * (δ_tr_fn g).rpow (((S'.T : ℝ) ^ n)⁻¹ / 6) < 1 := by
    intro g
    dsimp only [δ_tr_fn]
    set C_val := C_jet n S'.T (st6.Ctow (g + 1)) st6.C_E_star
    set c1_flat := st6.κ_star / (C_val ^ S'.T * N_fdb n S'.T ^ 2)
    set K_T := (st6.KStar (g + 1)).toSeq S'.T
    set m_tr := min (1 / 2) (min (c1_flat / 2) (c1_flat / (2 * max 1 K_T)))
    have hCv : 0 < C_val := hC_jet_pos n S'.T (st6.Ctow (g + 1)) st6.C_E_star
    have hNf : 0 < N_fdb n S'.T := lt_of_lt_of_le zero_lt_one (hN_fdb_ge1 n S'.T)
    have hκ_pos : 0 < st6.κ_star := st6.ops.κ_star_mem_Ioc S' |>.1
    have hc1_pos : 0 < c1_flat := div_pos hκ_pos (mul_pos (pow_pos hCv _) (pow_pos hNf 2))
    have hmax1 : 1 ≤ max 1 K_T := le_max_left _ _
    have hm_pos : 0 < m_tr :=
      lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hm_le_half : m_tr ≤ 1 / 2 := min_le_left _ _
    have hm_lt1 : m_tr < 1 := hm_le_half.trans_lt (by norm_num)
    have hm_le_c1 : m_tr ≤ c1_flat / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hm_le_c2 : m_tr ≤ c1_flat / (2 * max 1 K_T) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hT_pos : (0 : ℝ) < (S'.T : ℝ) ^ n := by
      have : 0 < S'.T := lt_of_lt_of_le (by norm_num) S'.two_le_T
      positivity
    have hpow6_eq : (m_tr ^ (6 * S'.T ^ n)).rpow (((S'.T : ℝ) ^ n)⁻¹ / 6) = m_tr := by
      rw [← Real.rpow_natCast m_tr (6 * S'.T ^ n), Real.rpow_eq_pow, ← Real.rpow_mul hm_pos.le]
      have hexp : ((6 * S'.T ^ n : ℕ) : ℝ) * (((S'.T : ℝ) ^ n)⁻¹ / 6) = 1 := by
        push_cast
        field_simp [hT_pos.ne']
      rw [hexp, Real.rpow_one]
    have hpow_eq : (m_tr ^ (6 * S'.T ^ n)).rpow ((S'.T : ℝ) ^ n)⁻¹ = m_tr ^ (6 : ℝ) := by
      rw [← Real.rpow_natCast m_tr (6 * S'.T ^ n), Real.rpow_eq_pow, ← Real.rpow_mul hm_pos.le]
      have hexp : ((6 * S'.T ^ n : ℕ) : ℝ) * ((S'.T : ℝ) ^ n)⁻¹ = 6 := by
        push_cast
        field_simp [hT_pos.ne']
      rw [hexp]
    refine ⟨pow_pos hm_pos _, ?_, ?_⟩
    · rw [hpow_eq]
      have h6_le : m_tr ^ (6 : ℝ) ≤ m_tr := by
        calc m_tr ^ (6 : ℝ) ≤ m_tr ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hm_pos hm_lt1.le (by norm_num)
          _ = m_tr := Real.rpow_one m_tr
      exact h6_le.trans_lt (hm_le_c1.trans_lt (by linarith))
    · rw [hpow6_eq]
      calc c1_flat⁻¹ * max 1 K_T * m_tr
          ≤ c1_flat⁻¹ * max 1 K_T * (c1_flat / (2 * max 1 K_T)) :=
            mul_le_mul_of_nonneg_left hm_le_c2 (by positivity)
        _ = 1 / 2 := by field_simp [hc1_pos.ne', (zero_lt_one.trans_le hmax1).ne']
        _ < 1 := by norm_num
  obtain ⟨K63, hK63_nn, _, h63⟩ := Prop63
  let C_63_val : ℝ := 1 + ∑ g ∈ Finset.Iic S'.NGammaVal,
    K63 n S'.T (st6.KStar g).B.c_viii (st6.KStar g).B.C_x (st6.KStar g).B.C 0
  have hC_63_pos : 0 < C_63_val := by
    have hnn : 0 ≤ ∑ g ∈ Finset.Iic S'.NGammaVal,
        K63 n S'.T (st6.KStar g).B.c_viii (st6.KStar g).B.C_x (st6.KStar g).B.C 0 :=
      Finset.sum_nonneg fun g _ => hK63_nn _ _ _ _ _ 0
    dsimp [C_63_val]
    linarith
  let thr : Stage7Thresholds :=
    { δ_init := δ_init_core
      hδ_init_pos := hδ_init_pos
      δ_tail := δ_tail
      hδ_tail_pos := hδ_tail_pos
      δ_73 := δ_73_core
      hδ_73_pos := fun K => (h73_pos K).2.2
      δ_tr := δ_tr_fn
      hδ_tr_pos := fun g => (hδ_tr_bounds g).1
      C_63 := C_63_val
      hC_63_pos := hC_63_pos }
  have h7 : Stage7Sound st6 thr :=
    { init_thr_sound := hinit_at
      ext_thr_sound := fun K _ => h73_S'.2.1 K
      tail_sound := fun {δ₀} hδ₀_pos hδ₀_lt hδ₀ {z₀'} hzV hzf {R P p μ} pre hdom hμ_le => by
        let S_pt := st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf
        have hunit_R : unitPolydisc n ⊆ polydiscR n R := fun w hw j =>
          lt_of_lt_of_le (hw j) pre.hR.1
        have hcl_R : closedPolydiscR n 1 ⊆ closedPolydiscR n R := closedPolydiscR_mono pre.hR.1
        have hdz1 : dz ⟨0, S_pt.n_pos⟩ (cplx (pre.rSys ⟨0, S_pt.n_pos⟩)) 0 = 1 := by
          have hev : pre.rSys ⟨0, S_pt.n_pos⟩ =ᶠ[nhds 0]
              fun w => (2 * (w ⟨0, S_pt.n_pos⟩).re +
                ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + pre.R₁ w := by
            have hpoly_open : IsOpen (polydiscR n R) := isOpen_polydiscR (n := n) R
            have h0_mem : (0 : Cn n) ∈ polydiscR n R :=
              zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one pre.hR.1)
            filter_upwards [hpoly_open.mem_nhds h0_mem] with w hw
            exact pre.cl_v_eq w hw
          have hev_c : cplx (pre.rSys ⟨0, S_pt.n_pos⟩) =ᶠ[nhds 0]
              (cplx (fun u : Cn n => 2 * (u ⟨0, S_pt.n_pos⟩).re) +
                (cplx (fun u : Cn n => ∑ k : Fin n,
                  if 1 ≤ k.val ∧ k.val ≤ p then ‖u k‖ ^ 2 else 0) + cplx pre.R₁)) := by
            filter_upwards [hev] with w hw
            change cplx (pre.rSys ⟨0, S_pt.n_pos⟩) w =
              cplx (fun u : Cn n => 2 * (u ⟨0, S_pt.n_pos⟩).re) w +
                (cplx (fun u : Cn n => ∑ k : Fin n,
                  if 1 ≤ k.val ∧ k.val ≤ p then ‖u k‖ ^ 2 else 0) w + cplx pre.R₁ w)
            simp only [cplx, hw, Complex.ofReal_add]
            ring
          rw [dz_congr_of_eventuallyEq hev_c ⟨0, S_pt.n_pos⟩]
          have hd_re : DifferentiableAt ℝ (cplx fun u : Cn n => 2 * (u ⟨0, S_pt.n_pos⟩).re) 0 := by
            have hc : ContDiff ℝ ∞ (fun u : Cn n => 2 * (u ⟨0, S_pt.n_pos⟩).re) :=
              contDiff_const.mul (Complex.reCLM.contDiff.comp
                ((EuclideanSpace.proj (𝕜 := ℂ) ⟨0, S_pt.n_pos⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
            exact (Complex.ofRealCLM.contDiff.comp hc).differentiable (by simp) |>.differentiableAt
          have hsum_fderiv : HasFDerivAt
              (fun u : Cn n => ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖u k‖ ^ 2 else 0)
              (0 : Cn n →L[ℝ] ℝ) 0 := by
            have hterm : ∀ k : Fin n,
                HasFDerivAt (fun u : Cn n => if 1 ≤ k.val ∧ k.val ≤ p then ‖u k‖ ^ 2 else 0)
                  (0 : Cn n →L[ℝ] ℝ) 0 := fun k => by
              by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
              · simpa [hk] using hasFDerivAt_coord_norm_sq_zero k
              · simpa [hk] using hasFDerivAt_const (0 : ℝ) (0 : Cn n)
            have h := HasFDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) => hterm k
            have hfun : (∑ k : Fin n, fun u : Cn n =>
                if 1 ≤ k.val ∧ k.val ≤ p then ‖u k‖ ^ 2 else 0) =
                fun u : Cn n => ∑ k : Fin n,
                  if 1 ≤ k.val ∧ k.val ≤ p then ‖u k‖ ^ 2 else 0 :=
              funext fun u => Finset.sum_apply u Finset.univ _
            rw [← hfun]
            simpa using h
          have hd_sum : DifferentiableAt ℝ
              (cplx fun u : Cn n => ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖u k‖ ^ 2 else 0) 0 :=
            Complex.ofRealCLM.differentiableAt.comp 0 hsum_fderiv.differentiableAt
          have hd_R1 : DifferentiableAt ℝ (cplx pre.R₁) 0 := by
            have h0_mem : (0 : Cn n) ∈ polydiscR n R :=
              zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one pre.hR.1)
            have hR1_at := pre.cl_v_smooth.contDiffAt ((isOpen_polydiscR (n := n) R).mem_nhds h0_mem)
            exact (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hR1_at).differentiableAt (by simp)
          have hd_R1_real : DifferentiableAt ℝ pre.R₁ 0 :=
            (pre.cl_v_smooth.contDiffAt ((isOpen_polydiscR (n := n) R).mem_nhds
              (zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one pre.hR.1)))).differentiableAt (by simp)
          rw [dz_add ⟨0, S_pt.n_pos⟩ hd_re (hd_sum.add hd_R1),
            dz_add ⟨0, S_pt.n_pos⟩ hd_sum hd_R1,
            dz_two_re' ⟨0, S_pt.n_pos⟩ ⟨0, S_pt.n_pos⟩ 0,
            dz_zero_of_fderiv_zero ⟨0, S_pt.n_pos⟩ hsum_fderiv.differentiableAt hsum_fderiv.fderiv,
            dz_zero_of_fderiv_zero ⟨0, S_pt.n_pos⟩ hd_R1_real pre.cl_v_dzero]
          simp
        exact htail_fn S_pt rfl hδ₀
          (fun {_} hζ {_} hσ {_} hnorm hmaps hg0 hbdd =>
            st6.thm34_est_on_V hζ hσ hnorm hmaps hg0 hbdd)
          (fun z hz α β hαβ => st3.hr_norm_bound 1 α β hαβ z (subset_closure hz))
          (pre.cl_i_len ▸ pre.cl_i_mem.1) (Nat.le_succ_of_le hμ_le)
          pre.cl_i_len pre.cl_i_mem
          pre.cl_ii_hol_ψ.differentiableOn pre.cl_ii_hol_ψ.continuous.continuousOn
          ⟨by rw [pre.cl_ii_origin]; exact hzV, by rw [pre.cl_ii_origin]; exact hzf⟩
          (pre.mapsTo_closed.mono_left hcl_R)
          pre.cl_iii_a.1 pre.cl_iii_a.2 pre.cl_iii_b
          (fun i j hij => by
            have h1 := pre.cl_iii_c i j hij
            have hM0_pos : 0 < pre.M ⟨0, S_pt.n_pos⟩ :=
              lt_of_lt_of_le (Real.rpow_pos_of_pos (S_pt.delta_pos _) _) pre.cl_iii_a.1
            have hMj_nn : 0 ≤ pre.M j := by
              have h0j := pre.cl_iii_c ⟨0, S_pt.n_pos⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
              have hC_pos : 0 < P.B.C_ord := lt_of_lt_of_le zero_lt_one P.B.one_le_C_ord
              nlinarith
            have hord : P.B.C_ord ≤ st6.C_star :=
              hdom.B_dom.C_ord_le.trans (le_max_right _ _)
            exact h1.trans (mul_le_mul_of_nonneg_right hord hMj_nn))
          (fun i j z hz => by
            have h1 := pre.cl_iii_d i j z (hunit_R hz)
            have hMj_nn : 0 ≤ pre.M j := by
              have hM0_pos : 0 < pre.M ⟨0, S_pt.n_pos⟩ :=
                lt_of_lt_of_le (Real.rpow_pos_of_pos (S_pt.delta_pos _) _) pre.cl_iii_a.1
              have h0j := pre.cl_iii_c ⟨0, S_pt.n_pos⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
              have hC_pos : 0 < P.B.C_ord := lt_of_lt_of_le zero_lt_one P.B.one_le_C_ord
              nlinarith
            have hiii : P.B.C_iii ≤ st6.C_star :=
              hdom.B_dom.C_iii_le.trans (le_max_left _ _)
            exact h1.trans (mul_le_mul_of_nonneg_right hiii hMj_nn))
          (fun z hz => by
            have h1 := (pre.cl_iii_e z (hunit_R hz)).1
            have hprod_nn : 0 ≤ ∏ j : Fin n, pre.M j := Finset.prod_nonneg fun j _ => by
              have hM0_pos : 0 < pre.M ⟨0, S_pt.n_pos⟩ :=
                lt_of_lt_of_le (Real.rpow_pos_of_pos (S_pt.delta_pos _) _) pre.cl_iii_a.1
              have h0j := pre.cl_iii_c ⟨0, S_pt.n_pos⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
              have hC_pos : 0 < P.B.C_ord := lt_of_lt_of_le zero_lt_one P.B.one_le_C_ord
              nlinarith
            exact (mul_le_mul_of_nonneg_right hdom.B_dom.c_iii_ge hprod_nn).trans h1)
          pre.cl_ii_κ_pos (hdom.c_Pi_ge |> fun hc =>
            (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (S_pt.delta_pos _).le _)).trans
              pre.record_ge)
          (fun z hz => pre.cl_ii_r1 z (hunit_R hz)) hdz1
      tr_sound := fun {g} hg {δ₀} hδ₀_pos hδ₀_lt hδ_tr hδ6g hδ6g1 hCt hCE
          {z₀'} hz₀V hz₀f {Λ_d} T₀ {z'} hz'V hz'f hz'dist idx {η} ren_v ren_succ sys_v
          hsys_data hsys_Λ hnsat htw2 htw3 hv l hl => by
        let S_pt := st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f
        let H := sys_v.toSec5Standing hv
        have hδ51 : S_pt.δ₀ ≤ H.deltaFiveOne :=
          hδ6g1.trans (deltaSix_le_deltaFiveOne n S_pt.q S_pt.T (st6.KStar (g + 1)).B)
        have hcf := candidatesFacts H hδ51
        refine ⟨(hcf.2.2.1 l).1, fun j hj => ?_⟩
        have hsat_v : ren_v.pre.SatisfiesX := fun α β hwt => by
          have hclx := sys_v.cl_x α β (hsys_Λ ▸ hwt)
          have hr1_eq : sys_v.rSys ⟨0, S_pt.n_pos⟩ = ren_v.pre.rSys ⟨0, S_pt.n_pos⟩ := by
            rw [hsys_data]
          rw [hr1_eq, hsys_Λ] at hclx
          have hCx_ge1 : (st6.KStar (g + 1)).B.C_x ≤ (ops.Fren (st6.KStar g)).B.C_x := by
            rw [(st6.KStar (g + 1)).hCx]
            exact (ops.Fren (st6.KStar g)).B.one_le_C_x
          exact hclx.trans (mul_le_mul_of_nonneg_right hCx_ge1 (Real.rpow_nonneg (S_pt.delta_pos _).le _))
        have htr_concl := htransfer st6 hg (hδ_tr_bounds g).1 (hδ_tr_bounds g).2.1
          (hδ_tr_bounds g).2.2 hδ₀_pos hδ₀_lt hδ_tr hCt hCE hz₀V hz₀f T₀ hz'V hz'f
          hz'dist idx ren_v ren_succ hsat_v hnsat htw2 htw3
        have hj_eq : envelopeT S_pt.T H.Λ H.r1 (H.candScale l) =
            tauT S_pt.T H.Λ H.r1 (H.candLam j) (H.candScale l) :=
          (mem_candidateMinSet_iff (n := n) (q := S_pt.q) (T := S_pt.T)
            (δ₀ := S_pt.δ₀) (Λ := H.Λ) (r₁ := H.r1) (i := l) (j := j)).mp hj
        have hlen : idx.val + 1 < Λ_d.length := by
          rw [T₀.hΛ_d_len]
          exact Nat.succ_lt_succ idx.isLt
        have hΛ_succ_eq : (T₀.sys idx.succ).Λ = H.Λ ++ [H.candLam l] := by
          have h1 : (T₀.sys idx.succ).Λ = Λ_d.take (idx.val + 2) := T₀.tw1_multitype idx.succ
          have h0 : (T₀.sys idx.castSucc).Λ = Λ_d.take (idx.val + 1) := T₀.tw1_multitype idx.castSucc
          have htake : Λ_d.take (idx.val + 2) = Λ_d.take (idx.val + 1) ++ [Λ_d[idx.val + 1]'hlen] :=
            _root_.List.take_add_one.trans (by simp [hlen])
          change _ = sys_v.Λ ++ [H.candLam l]
          rw [hsys_Λ, ren_v.pre_Λ, h0, h1, htake, hl]
        have hr1_eq : H.r1 = ren_v.pre.rSys ⟨0, S_pt.n_pos⟩ := by
          change sys_v.rSys ⟨0, S_pt.n_pos⟩ = _
          rw [hsys_data]
        have hΛv_eq : H.Λ = ren_v.pre.Λ := hsys_Λ
        have hscale_eq : H.candScale l = S_pt.delta (T₀.sys idx.succ).Λ := by
          change S_pt.delta (H.Λ ++ [H.candLam l]) = _
          rw [← hΛ_succ_eq]
        rw [hΛv_eq, hr1_eq, hscale_eq] at hj_eq
        have hlam_lt : H.candLam j < Λ_d[idx.val + 1]'hlen := htr_concl.2.1 (H.candLam j) hj_eq
        rw [← hl] at hlam_lt
        exact (candidateLam_strictMono S_pt.T H.Λ).lt_iff_lt.mp hlam_lt
      c63_sound := fun {g} hg {δ₀} hδ₀_pos hδ₀_lt {z₀'} hz₀U hz₀f hδ6 {p v} sys i hi1 hiv => by
        let S_pt := S'.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f
        have hcond : p + 2 ≤ v →
            S_pt.δ₀.rpow (1 / 2) ≤
              epsSixTwo n S_pt.T 1 (st6.KStar g).B.c_viii
                (max (st6.KStar g).B.C_x ((st6.KStar g).B.derivBoundMax n 2))
                ((st6.KStar g).B.C 0) ((st6.KStar g).B.derivBoundMax n 2) := fun _ => by
          have h := deltaSix_sqrt_le_epsSixTwo_one n S'.q S'.T (st6.KStar g).B hδ6
          rw [Real.sqrt_eq_rpow] at h
          exact h
        have hbd := (h63 sys hcond 0).1 i (Or.inr ⟨hi1, hiv⟩) 0 0 (by simp)
        simp only [wirt_zero, cplx, Complex.norm_real, add_zero, listWt_zero, sub_zero] at hbd
        have hle : K63 n S'.T (st6.KStar g).B.c_viii (st6.KStar g).B.C_x (st6.KStar g).B.C 0 ≤
            C_63_val := by
          have hgmem : g ∈ Finset.Iic S'.NGammaVal := Finset.mem_Iic.mpr hg
          have h1 : K63 n S'.T (st6.KStar g).B.c_viii (st6.KStar g).B.C_x (st6.KStar g).B.C 0 ≤
              ∑ j ∈ Finset.Iic S'.NGammaVal,
                K63 n S'.T (st6.KStar j).B.c_viii (st6.KStar j).B.C_x (st6.KStar j).B.C 0 :=
            Finset.single_le_sum
              (fun j _ => hK63_nn n S'.T (st6.KStar j).B.c_viii (st6.KStar j).B.C_x (st6.KStar j).B.C 0) hgmem
          dsimp [C_63_val]
          linarith
        exact hbd.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (S_pt.delta_pos _).le _)) }
  exact Nonempty.intro (st6.toConstantOrder thr h7)

end W7bHelpers

private theorem supply_case_q_le_sub_one {n : ℕ} (S : Setting n)
    (hDq : Catlin.C87.Dq S.r S.z₀ S.q < ⊤) (hn : 2 ≤ n) (hq : S.q ≤ n - 1) :
    ∃ (K : LWClass) (V_s : Set (Cn n)) (s₀ : ℝ),
      IsOpen V_s ∧ S.z₀ ∈ V_s ∧ V_s ⊆ S.U₀ ∧
      s₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ K.c_D = 1 ∧
      Nonempty (SystemSupply S S.T K V_s s₀) := by
  obtain ⟨i₀, ρ₀, S', hρ₀_pos, hq_eq, hΩ_eq, hz₀_eq, hU₀_eq, hcl_sub, hr_eq,
    hDq', hT_eq, hdr_ne_cl, hsm_r', hdz0'⟩ := reduce_setting S hDq
  let U := swapCoord ⟨0, S.n_pos⟩ i₀
  have hU_open : IsOpen (U.symm '' S.U₀) :=
    U.symm.toHomeomorph.isOpenMap S.U₀ S.isOpen_U₀
  have hq'_le : S'.q ≤ n - 1 := hq_eq.symm ▸ hq
  let S₇' : Catlin.C87.W7b.standing n := supplyStanding S' hDq' hn hq'_le
  have hdz0'_S₇ : dz ⟨0, S₇'.n_pos⟩ (cplx S₇'.r) S₇'.z₀ ≠ 0 := hdz0'
  obtain ⟨ord'⟩ := buildConstantOrder S₇' hρ₀_pos hU_open hU₀_eq hcl_sub hsm_r' hdr_ne_cl hdz0'_S₇
    inst_interfaceW7a
  let s₀' : ℝ := min ord'.δ₀_star (1 / 2)
  have hs₀'_pos : 0 < s₀' := lt_min ord'.δ₀_star_pos (by norm_num)
  have hs₀'_lt1 : s₀' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨K', sup', hcD', _⟩ := supply_of_constantOrder S' hDq' hn hq'_le ord'
  have hpf := pushforward_systemSupply S S' ⟨0, S'.n_pos⟩ i₀
    (fun z hz => hcl_sub (Metric.ball_subset_closedBall (hU₀_eq ▸ hz)))
    hΩ_eq hz₀_eq hq_eq hT_eq hr_eq sup'
  exact ⟨K', _, s₀', hpf.1, hpf.2.1, hpf.2.2.1, ⟨hs₀'_pos, hs₀'_lt1⟩, hcD', hpf.2.2.2⟩

/-- [c87:aux:W8-supply] Existence of a system supply of some class `K` with `c_D = 1` near a Levi-pseudoconvex boundary point of finite `q`-type, realized via boundary-system towers of Sections 4–8 when `q ≤ n - 1`. -/
theorem supply {n : ℕ} (S : Setting n) (hDq : Catlin.C87.Dq S.r S.z₀ S.q < ⊤) :
    (∃ (K : LWClass) (V_s : Set (Cn n)) (s₀ : ℝ),
      IsOpen V_s ∧ S.z₀ ∈ V_s ∧ V_s ⊆ S.U₀ ∧
      s₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ K.c_D = 1 ∧
      Nonempty (SystemSupply S S.T K V_s s₀)) ∧
    (∀ (hn : 2 ≤ n) (hq : S.q ≤ n - 1),
      let S₇ : Catlin.C87.W7b.standing n :=
        { q := S.q
          two_le_n := hn
          one_le_q := S.hq_pos
          q_le_n_sub_one := hq
          Ω := S.Ω
          U₀ := S.U₀
          r := S.r
          isDefiningOn := S.isDefiningOn
          leviPscOn := S.leviPscOn
          z₀ := S.z₀
          z₀_mem_U₀ := S.z₀_mem_U₀
          z₀_mem_frontier := S.z₀_mem_frontier
          Dq_lt_top := hDq }
      ∀ (ord : Catlin.C87.W7b.constantOrder S₇),
        let s₀ : ℝ := min ord.δ₀_star (1 / 2)
        ∃ (K : LWClass) (sup : SystemSupply S S.T K ord.V s₀),
          K.c_D = 1 ∧
          ∀ {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) s₀) {γ : ℕ},
            γ ≤ topCountL n S.q S.T →
            ∀ {p : Cn n} {Θ : _root_.List ℝ},
              sup.Sys s γ p Θ ↔
                ∃ (hpV : p ∈ ord.V) (hpf : p ∈ frontier S.Ω) (g : ℕ),
                  g ≤ γ ∧
                  Nonempty
                    (ord.TowerAt ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ p hpV hpf g Θ)) := by
  refine ⟨?_, fun hn hq ord => supply_of_constantOrder S hDq hn hq ord⟩
  by_cases hqn : S.q = n
  · exact supply_case_q_eq_n S hDq hqn
  · have hq_sub : S.q ≤ n - 1 := by
      have := S.hq_le
      omega
    have hn2 : 2 ≤ n := by
      have := S.hq_pos
      omega
    exact supply_case_q_le_sub_one S hDq hn2 hq_sub

end Catlin.C87.W8
