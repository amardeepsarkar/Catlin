import Catlin.C87.W7a3.EpsSixTwo
import Catlin.C87.W7a3.Propagation
import Catlin.C87.W7a1.DerivBounds

set_option autoImplicit false

open Catlin

namespace Catlin.C87

private noncomputable def propPrK :
    ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ :=
  Classical.choose propagation

private noncomputable def cstarFn (C : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.Iic N).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le N)⟩ C

private theorem cstarFn_mono (C : ℕ → ℝ) : Monotone (cstarFn C) := by
  intro a b hab
  refine Finset.sup'_le _ _ fun k hk => ?_
  exact Finset.le_sup' C (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans hab))

private theorem cstarFn_congr {C₁ C₂ : ℕ → ℝ} {N : ℕ}
    (h : ∀ k : ℕ, k ≤ N → C₁ k = C₂ k) :
    cstarFn C₁ N = cstarFn C₂ N := by
  unfold cstarFn
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [h k (Finset.mem_Iic.mp hk)]
    exact Finset.le_sup' C₂ hk
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [← h k (Finset.mem_Iic.mp hk)]
    exact Finset.le_sup' C₁ hk

private noncomputable def k63Fn (n T : ℕ) (c_viii C_x : ℝ) (C : ℕ → ℝ) (N : ℕ) : ℝ :=
  propPrK n T 1 c_viii C (fun k => max C_x (cstarFn C k + (n : ℝ) + 2)) N

/-- [c87:prop:6.3] Origin Wirtinger derivative bounds `(6.9)`–`(6.10)` at the single scale `δ(Λ_v)^{1/2}` for an approximate boundary system `ℬ_v` (`1 ≤ v ≤ n`) (Catlin 1987, Proposition 6.3, p. 166). -/
theorem Prop63 :
    ∃ K63 : ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ,
      (∀ n T c_viii C_x C N, 0 ≤ K63 n T c_viii C_x C N) ∧
      (∀ (n T N : ℕ) (c_viii C_x : ℝ) {C₁ C₂ : ℕ → ℝ},
        (∀ k : ℕ, k ≤ N + n * (T + 2) → C₁ k = C₂ k) →
        K63 n T c_viii C_x C₁ N = K63 n T c_viii C_x C₂ N) ∧
      ∀ ⦃n : ℕ⦄ {S : StandingData n} {B : BoundDatum} {p v : ℕ}
        (sys : ApproxBoundarySystem S B p v),
        (p + 2 ≤ v →
          Real.rpow S.δ₀ (1 / 2) ≤
            epsSixTwo n S.T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
              (B.derivBoundMax n 2)) →
        ∀ N : ℕ,
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
              ‖wirt α β (cplx (sys.rSys i)) 0‖ ≤
                K63 n S.T B.c_viii B.C_x B.C N *
                  Real.rpow (S.delta sys.Λ)
                    ((listRecip n sys.Λ i - listWt sys.Λ (α + β)) / 2)) ∧
          (∀ (i j : Fin n), 1 ≤ i.val → i.val < v →
            ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
              ‖wirt α β ((sys.L i).coeff j) 0‖ ≤
                K63 n S.T B.c_viii B.C_x B.C N *
                  Real.rpow (S.delta sys.Λ)
                    ((listRecip n sys.Λ j - listRecip n sys.Λ i - listWt sys.Λ (α + β)) / 2)) := by
  refine ⟨k63Fn, ?_, ?_, ?_⟩
  · intro n T c_viii C_x C N
    exact (Classical.choose_spec propagation).1 n T 1 c_viii C _ N
  · intro n T N c_viii C_x C₁ C₂ hC
    refine (Classical.choose_spec propagation).2.1 n T N 1 c_viii fun k hk => ?_
    refine ⟨hC k hk, ?_⟩
    rw [cstarFn_congr fun m hm => hC m (hm.trans hk)]
  · intro n S B p v sys hH4 N
    let ε : ℝ := Real.rpow (S.delta sys.Λ) (1 / 2)
    have step1 :
        0 < ε ∧ ε < 1 ∧ ε ≤ Real.rpow S.δ₀ (1 / 2) ∧
          ∃ (hε_pos : 0 < ε) (hε_lt : ε < 1),
            let D := ScaleData.ofEqualTail sys ε hε_pos hε_lt
            (∀ ν : Fin n → ℕ, scaleInvProd D.d ν = ε ^ (-listWt sys.Λ ν)) ∧
            (∀ j : Fin n, D.d j = ε ^ (listRecip n sys.Λ j)) := by
      have hdelta_pos : 0 < S.delta sys.Λ := S.delta_pos sys.Λ
      have hdelta_le : S.delta sys.Λ ≤ S.δ₀ := S.delta_le_δ₀ sys.Λ
      have hdelta_lt : S.delta sys.Λ < 1 := S.delta_lt_one sys.Λ
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos hdelta_pos _
      have hε_lt : ε < 1 := Real.rpow_lt_one hdelta_pos.le hdelta_lt (by norm_num)
      have hε_le : ε ≤ Real.rpow S.δ₀ (1 / 2) :=
        Real.rpow_le_rpow hdelta_pos.le hdelta_le (by norm_num)
      refine ⟨hε_pos, hε_lt, hε_le, hε_pos, hε_lt,
        ScaleData.scaleInvProd_ofEqualTail sys hε_pos hε_lt, fun j => ?_⟩
      set D := ScaleData.ofEqualTail sys ε hε_pos hε_lt
      by_cases hj : j.val < v
      · have hj_len : j.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hj
        rw [D.d_of_lt hj, listRecip_of_lt sys.Λ hj_len, one_div]
        rfl
      · have hj_ge : v ≤ j.val := Nat.le_of_not_lt hj
        have hj_len : sys.Λ.length ≤ j.val := by rw [sys.cl_i_len]; exact hj_ge
        rw [D.d_of_ge hj_ge, ScaleData.ofEqualTail_τ, listRecip_of_ge sys.Λ sys.Λ_ne_nil hj_len, one_div]
        rfl
    rcases step1 with ⟨hε_pos, hε_lt, hε_le, _, _, hinv, hd_eq⟩
    let D : ScaleData S B p v := ScaleData.ofEqualTail sys ε hε_pos hε_lt
    let K₁ : ℕ → ℝ := fun k => max B.C_x (cstarFn B.C k + (n : ℝ) + 2)
    have step2 :
        Monotone K₁ ∧ (∀ M : ℕ, 1 ≤ K₁ M) ∧
          (∀ M : ℕ, cplx D.r1 ∈ ScaledJet D.d M D.ε (K₁ M)) := by
      have hK1_mono : Monotone K₁ := by
        intro a b hab
        exact max_le_max le_rfl (by linarith [cstarFn_mono B.C hab])
      have hK1_ge1 : ∀ M : ℕ, 1 ≤ K₁ M := fun M =>
        B.one_le_C_x.trans (le_max_left _ _)
      refine ⟨hK1_mono, hK1_ge1, fun M => ?_⟩
      refine ScaledJet.cplx_of_contDiffOn sys.smooth_r1 isOpen_unitPolydisc
        zero_mem_unitPolydisc fun α β hαβ => ?_
      have hscale_eq : D.ε * scaleInvProd D.d (α + β) =
          ε ^ (1 - listWt sys.Λ (α + β)) := by
        change ε * scaleInvProd D.d (α + β) = _
        rw [hinv (α + β)]
        calc ε * ε ^ (-listWt sys.Λ (α + β))
            = ε ^ (1 : ℝ) * ε ^ (-listWt sys.Λ (α + β)) := by
              rw [Real.rpow_one]
          _ = ε ^ (1 + -listWt sys.Λ (α + β)) :=
              (Real.rpow_add hε_pos _ _).symm
          _ = ε ^ (1 - listWt sys.Λ (α + β)) := by ring_nf
      have hrpow_delta : ε ^ (1 - listWt sys.Λ (α + β)) =
          Real.rpow (S.delta sys.Λ) ((1 - listWt sys.Λ (α + β)) / 2) := by
        change ((S.delta sys.Λ) ^ ((1 : ℝ) / 2)) ^ (1 - listWt sys.Λ (α + β)) =
          (S.delta sys.Λ) ^ ((1 - listWt sys.Λ (α + β)) / 2)
        rw [← Real.rpow_mul (S.delta_pos sys.Λ).le]
        congr 1
        ring
      by_cases hwt : listWt sys.Λ (α + β) < 1
      · have hclx := sys.cl_x α β hwt
        have hCx_le : B.C_x ≤ K₁ M := le_max_left _ _
        have hrp_nn : 0 ≤ Real.rpow (S.delta sys.Λ) ((1 - listWt sys.Λ (α + β)) / 2) :=
          Real.rpow_nonneg (S.delta_pos sys.Λ).le _
        calc ‖wirt α β (cplx D.r1) 0‖
            ≤ B.C_x * Real.rpow (S.delta sys.Λ) ((1 - listWt sys.Λ (α + β)) / 2) := hclx
          _ ≤ K₁ M * Real.rpow (S.delta sys.Λ) ((1 - listWt sys.Λ (α + β)) / 2) :=
              mul_le_mul_of_nonneg_right hCx_le hrp_nn
          _ = K₁ M * (D.ε * scaleInvProd D.d (α + β)) := by
              rw [hscale_eq, hrpow_delta]
          _ = K₁ M * D.ε * scaleInvProd D.d (α + β) := by ring
      · have hwt_ge : 1 ≤ listWt sys.Λ (α + β) := not_lt.mp hwt
        have hge1 : 1 ≤ D.ε * scaleInvProd D.d (α + β) := by
          rw [hscale_eq]
          calc (1 : ℝ) = ε ^ (0 : ℝ) := (Real.rpow_zero ε).symm
            _ ≤ ε ^ (1 - listWt sys.Λ (α + β)) :=
                Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt.le (by linarith)
        have hdb := (derivBounds sys α β zero_mem_unitPolydisc).1
        have hC_le : B.C (midxAbs α + midxAbs β) ≤ cstarFn B.C M := B.le_Cstar hαβ
        have hbound : ‖wirt α β (cplx D.r1) 0‖ ≤ K₁ M := by
          have h1 : ‖wirt α β (cplx D.r1) 0‖ ≤ cstarFn B.C M + (n : ℝ) + 2 :=
            hdb.trans (by linarith)
          exact h1.trans (le_max_right _ _)
        have hK1_nn : 0 ≤ K₁ M := zero_le_one.trans (hK1_ge1 M)
        calc ‖wirt α β (cplx D.r1) 0‖
            ≤ K₁ M := hbound
          _ = K₁ M * 1 := (mul_one _).symm
          _ ≤ K₁ M * (D.ε * scaleInvProd D.d (α + β)) :=
              mul_le_mul_of_nonneg_left hge1 hK1_nn
          _ = K₁ M * D.ε * scaleInvProd D.d (α + β) := by ring
    rcases step2 with ⟨hK1_mono, hK1_ge1, hr1⟩
    have step3 :
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
            ‖wirt α β (cplx (sys.rSys i)) 0‖ ≤
              k63Fn n S.T B.c_viii B.C_x B.C N *
                Real.rpow (S.delta sys.Λ)
                  ((listRecip n sys.Λ i - listWt sys.Λ (α + β)) / 2)) ∧
        (∀ (i j : Fin n), 1 ≤ i.val → i.val < v →
          ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
            ‖wirt α β ((sys.L i).coeff j) 0‖ ≤
              k63Fn n S.T B.c_viii B.C_x B.C N *
                Real.rpow (S.delta sys.Λ)
                  ((listRecip n sys.Λ j - listRecip n sys.Λ i - listWt sys.Λ (α + β)) / 2)) := by
      have hH4_D :
          p + 2 ≤ v →
            D.ε ≤ epsSixTwo n S.T D.c_tau B.c_viii (K₁ 2) (B.C 0) (B.derivBoundMax n 2) := by
        intro hpv
        have hK1_2 : K₁ 2 = max B.C_x (B.derivBoundMax n 2) := by
          dsimp [K₁]
          rw [B.derivBoundMax_eq_Cstar_add n 2]
          rfl
        rw [hK1_2, ScaleData.ofEqualTail_c_tau]
        exact hε_le.trans (hH4 hpv)
      have hprop := (Classical.choose_spec propagation).2.2 D hK1_mono hK1_ge1 hr1 hH4_D N
      refine ⟨fun i hi α β hαβ => ?_, fun i j hi1 hiv α β hαβ => ?_⟩
      · have hjet := (hprop.1 i hi).2 α β hαβ
        change ‖wirt α β (cplx (sys.rSys i)) 0‖ ≤
          k63Fn n S.T B.c_viii B.C_x B.C N * D.d i * scaleInvProd D.d (α + β) at hjet
        rw [mul_assoc, hd_eq i, hinv (α + β), ← Real.rpow_add hε_pos] at hjet
        have hexp :
            ε ^ (listRecip n sys.Λ i + -listWt sys.Λ (α + β)) =
              Real.rpow (S.delta sys.Λ) ((listRecip n sys.Λ i - listWt sys.Λ (α + β)) / 2) := by
          change ((S.delta sys.Λ) ^ ((1 : ℝ) / 2)) ^ (listRecip n sys.Λ i + -listWt sys.Λ (α + β)) =
            (S.delta sys.Λ) ^ ((listRecip n sys.Λ i - listWt sys.Λ (α + β)) / 2)
          rw [← Real.rpow_mul (S.delta_pos sys.Λ).le]
          congr 1
          ring
        simpa [hexp] using hjet
      · have hjet := (hprop.2 i j hi1 hiv).2 α β hαβ
        change ‖wirt α β ((sys.L i).coeff j) 0‖ ≤
          k63Fn n S.T B.c_viii B.C_x B.C N * (D.d j / D.d i) * scaleInvProd D.d (α + β) at hjet
        rw [mul_assoc, hd_eq j, hd_eq i, hinv (α + β), ← Real.rpow_sub hε_pos,
          ← Real.rpow_add hε_pos] at hjet
        have hexp :
            ε ^ (listRecip n sys.Λ j - listRecip n sys.Λ i + -listWt sys.Λ (α + β)) =
              Real.rpow (S.delta sys.Λ)
                ((listRecip n sys.Λ j - listRecip n sys.Λ i - listWt sys.Λ (α + β)) / 2) := by
          change ((S.delta sys.Λ) ^ ((1 : ℝ) / 2)) ^
              (listRecip n sys.Λ j - listRecip n sys.Λ i + -listWt sys.Λ (α + β)) =
            (S.delta sys.Λ) ^
              ((listRecip n sys.Λ j - listRecip n sys.Λ i - listWt sys.Λ (α + β)) / 2)
          rw [← Real.rpow_mul (S.delta_pos sys.Λ).le]
          congr 1
          ring
        simpa [hexp] using hjet
    exact step3

end Catlin.C87
