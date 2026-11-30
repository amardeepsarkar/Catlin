import Catlin.C87.W7bb.CTnorm
import Catlin.C87.W7bb.AdmissibleMap
import Catlin.C87.W7a2.Sec5Standing

/-!
# Catlin.C87.W7bb.Thm73Setting

Standing setting and Step 1–7 objects for Lemmas `c87:aux:W7b-73-E`–`c87:aux:W7b-73-Q5` in the
repaired one-step extension proof of Theorem `c87:thm:7.3` (Chapter W7bb, Catlin 1987, §7 (II),
blueprint convention `c87:aux:W7b-73-setting`):

* `tildeWeightOf`: coordinate weight extension `λ̃_j = λ_j` (`j < v`) and `λ̃_j = λ_{v+1}`
  (`j ≥ v`), matching `(listRecip n (Λ ++ [λ_{v+1}]) j)⁻¹`.
* `phiScaleOf`, `phiMapOf`, `phiInvOf`, `rescaledFnOf`, `rescaledFieldOf`: Step 3 anisotropic
  dilation `Φ` and rescaled system `ℬ'_v = {s_i; L'_j}`.
* `Catlin.C87.W7b.thm73Setting`: primary convention node `c87:aux:W7b-73-setting`, bundling a
  tracked system `ℬ_v` on `P_{R₀}` (`R₀ ∈ [1, 2]`), target radius `R ∈ [1, 2]`, and the Step 1–6
  witnesses (`λ_{v+1}`, `λ'_{v+1}`, `D(γ)`, `K'`, `θ`, `L_θ`, `𝓛_θ`, `A`, `χ`, `C_{Γχ}`, `ρ_3`),
  with deterministic definitions in `namespace thm73Setting` for every Step 1–7 object
  (`Λ_ext`, `Λ_prime`, `δ''`, `δ'`, `γ`, `ε`, `Φ`, `s`, `LPrime`, `ell`, `pPlus`, `LSharp`,
  `sNext`, `sFull`, `Γ`, `ρSys`, `LDoublePrime`, `χ`, `G`, `ρ₂`, `κ`, `DeltaKappa`, `rTilde`,
  `LTilde`, `rHat`, `LHat`, `E`, `ψNext`, `PiNext`, `MPlus`, `wNext`, `useImNext`, `newSysData`)
  and complete structural/scale/domain API lemmas.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Deterministic Step 3 construction helpers (before `thm73Setting`) -/

/-- Extended coordinate weights `λ̃_j := λ_j` for `j < |Λ|` and `λ̃_j := λ_{v+1}` for `j ≥ |Λ|`
(`c87:aux:W7b-standing` (5), `c87:aux:W7b-73-setting`). -/
noncomputable def tildeWeightOf {n : ℕ} (Λ : _root_.List ℝ) (lam_next : ℝ) (j : Fin n) : ℝ :=
  if h : j.val < Λ.length then Λ[j.val]'h else lam_next

/-- Step 3 dilation entries `e_j := γ^{1/λ_j}` (`j < |Λ|`) and `e_j := D(γ)` (`j ≥ |Λ|`)
(`c87:prop:6.5`, `c87:thm:7.3` Step 3). -/
noncomputable def phiScaleOf {n : ℕ} (Λ : _root_.List ℝ) (γ Dγ : ℝ) (j : Fin n) : ℝ :=
  if h : j.val < Λ.length then Real.rpow γ (1 / (Λ[j.val]'h)) else Dγ

/-- Step 3 diagonal dilation `Φ(w) = (e_1 w_1, …, e_n w_n)` (`c87:prop:6.5`). -/
noncomputable def phiMapOf {n : ℕ} (Λ : _root_.List ℝ) (γ Dγ : ℝ) (w : Cn n) : Cn n :=
  Cn.mk fun j => (phiScaleOf Λ γ Dγ j : ℂ) * w j

/-- Explicit inverse `Φ⁻¹(z) = (e_1⁻¹ z_1, …, e_n⁻¹ z_n)` of `phiMapOf`. -/
noncomputable def phiInvOf {n : ℕ} (Λ : _root_.List ℝ) (γ Dγ : ℝ) (z : Cn n) : Cn n :=
  Cn.mk fun j => ((phiScaleOf Λ γ Dγ j)⁻¹ : ℂ) * z j

/-- Step 3 rescaled function `s_i := γ^{-1/λ̃_i} r_i ∘ Φ` (`c87:prop:6.5`). -/
noncomputable def rescaledFnOf {n : ℕ} (Λ : _root_.List ℝ) (lam_next γ Dγ : ℝ)
    (rSys : Fin n → Cn n → ℝ) (i : Fin n) (w : Cn n) : ℝ :=
  Real.rpow γ (-(1 / tildeWeightOf Λ lam_next i)) * rSys i (phiMapOf Λ γ Dγ w)

/-- Step 3 rescaled `(1, 0)` vector field `L'_j := γ^{1/λ̃_j} Φ^* L_j` (`c87:prop:6.5`). -/
noncomputable def rescaledFieldOf {n : ℕ} (Λ : _root_.List ℝ) (lam_next γ Dγ : ℝ)
    (L : Fin n → VField n) (j : Fin n) : VField n :=
  (Real.rpow γ (1 / tildeWeightOf Λ lam_next j) : ℂ) • VField.pullback (phiMapOf Λ γ Dγ) (L j)

/-- Augmented `(1, 0)` field family `L♯_j := L'_j` (`j ≠ v`) and `L♯_v := L_θ`
(`c87:aux:W7b-73-setting`). -/
noncomputable def sharpFieldOf {n : ℕ} (v : ℕ) (LPrime : Fin n → VField n) (Lθ : VField n)
    (j : Fin n) : VField n :=
  if j.val = v then Lθ else LPrime j

/-- Step 5 candidate auxiliary function `s_{v+1} := Re(𝓛'_θ ∂∂̄ s_1)` or `Im(𝓛'_θ ∂∂̄ s_1)`
(`c87:aux:W7b-case-lgt2`, `c87:thm:7.3` Step 5). -/
noncomputable def auxFnNextOf {n : ℕ} (s1 : Cn n → ℝ) (LSharp : Fin n → VField n)
    (w_θ : C84.Word n) (useIm_θ : Bool) (w : Cn n) : ℝ :=
  C84.realPartChoice useIm_θ
    (C84.evalListDdbar (cplx s1) (C84.Word.realize LSharp w_θ.tail) w)

/-! ### 2. Primary convention `thm73Setting` (`c87:aux:W7b-73-setting`) -/

/-- [c87:aux:W7b-73-setting] Standing setting and Step 1–7 construction data for Lemmas
`c87:aux:W7b-73-E`–`c87:aux:W7b-73-Q5` in the proof of Theorem `c87:thm:7.3`
(Catlin 1987, §7 (II), Convention 31.16). -/
structure thm73Setting {n : ℕ} (S : StandingData n) (B : BoundDatum) (p v : ℕ)
    (R₀ R : ℝ) (sys : ApproxBoundarySystemOnR R₀ S B p v) where
  /-- Source polydisc radius satisfies `R₀ ∈ [1, 2]`. -/
  hR₀ : R₀ ∈ Set.Icc (1 : ℝ) 2
  /-- Target polydisc radius satisfies `R ∈ [1, 2]`. -/
  hR : R ∈ Set.Icc (1 : ℝ) 2
  /-- Non-terminal dimension hypothesis `v ≤ n - q` (so `1 ≤ v < n`). -/
  hv_le : v ≤ n - S.q
  /-- Closed-polydisc chart inclusion `ψ_v(P̄_{R₀}) ⊆ U₀` (`c87:aux:W7b-tracked` (T1)). -/
  hψ_closed : Set.MapsTo sys.ψ (closedPolydiscR n R₀) S.U₀
  /-- Tracked record lower-bound constant `c_Π ∈ (0, 1]` (`c87:aux:W7b-tracked` (T1)). -/
  c_Pi : ℝ
  /-- `c_Π ∈ (0, 1]`. -/
  hc_Pi : c_Pi ∈ Set.Ioc (0 : ℝ) 1
  /-- Tracked record inequality `Π_v ≥ c_Π δ(Λ_v⁺)^{(v-1) T^{-(n+1)}}`. -/
  hPi_ge :
    c_Pi * Real.rpow (S.delta (seqPlus S.T sys.Λ))
      (((v - 1 : ℕ) : ℝ) * ((S.T : ℝ) ^ (n + 1))⁻¹) ≤ sys.κ
  /-- Tracked pivot lower-bound constant `c_piv > 0` (`c87:aux:W7b-tracked` (T2)). -/
  c_piv : ℝ
  /-- `0 < c_piv`. -/
  hc_piv_pos : 0 < c_piv
  /-- Tracked pivot lower bounds `|L_k r_k(0)| ≥ c_piv` for `p + 2 ≤ k ≤ v`. -/
  hpiv : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    c_piv ≤ ‖(sys.L k).apply (cplx (sys.rSys k)) 0‖
  /-- Step 1 selected weight `λ_{v+1} := λ^{i₀}` (`c87:prop:5.3`). -/
  lam_next : ℝ
  /-- Step 1 next candidate weight `λ^{i₀+1}` forming `Λ'_{v+1} = (Λ_v, λ^{i₀+1})`. -/
  lam_succ : ℝ
  /-- `Λ_{v+1} = (Λ_v, λ_{v+1}) ∈ Γ'(T)`. -/
  hΛ_ext_mem : sys.Λ ++ [lam_next] ∈ GammaPrime n S.q S.T
  /-- `Λ'_{v+1} = (Λ_v, λ^{i₀+1}) ∈ Γ(T)`. -/
  hΛ_prime_mem : sys.Λ ++ [lam_succ] ∈ GammaT n S.q S.T
  /-- Monotonicity `λ_v ≤ λ_{v+1}`. -/
  hlam_ge_prev : sys.Λ.getLast (ne_nil_of_mem_GammaPrime sys.cl_i_mem) ≤ lam_next
  /-- Lower bound `2 ≤ λ_{v+1}` (`λ̃_v ≤ λ_{v+1}`). -/
  hlam_ge_two : 2 ≤ lam_next
  /-- Contact upper bound `λ_{v+1} ≤ T₀ + v` (`< T`). -/
  hlam_le_T0v : lam_next ≤ (S.T₀ + v : ℝ)
  /-- Strict candidate step `λ_{v+1} < λ^{i₀+1}` (`c87:thm:7.3` Step 2 / (E3)). -/
  hlam_lt_succ : lam_next < lam_succ
  /-- Upper bound `λ^{i₀+1} ≤ T`. -/
  hlam_succ_le_T : lam_succ ≤ (S.T : ℝ)
  /-- Step 3 tail dilation factor `D(γ) := D^{(T)}_{v+1}(γ)` (`c87:prop:5.3`, `c87:prop:6.5`). -/
  Dγ : ℝ
  /-- Lower envelope bound `m_T γ^{1/λ_{v+1}} ≤ D(γ)` (`c87:prop:5.3` (5)). -/
  hDγ_lower :
    B.mScale n S.T *
      Real.rpow ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) (1 / lam_next) ≤ Dγ
  /-- Upper envelope bound `D(γ) ≤ γ^{1/T}` (`c87:prop:5.3` (5)). -/
  hDγ_upper :
    Dγ ≤ Real.rpow ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) (1 / (S.T : ℝ))
  /-- Step 3 rescaled-class bound sequence `K' = (K'_m)_{m ≥ 0}` (`c87:prop:6.5`,
  `c87:aux:W7b-in-class`). -/
  K' : ℕ → ℝ
  /-- `K'` is nondecreasing. -/
  hK'_mono : Monotone K'
  /-- `1 ≤ K'_0`. -/
  hK'0 : 1 ≤ K' 0
  /-- `(S1)` derivative bounds on `P_1` for `s_i` (`i ∈ {1, p+2, …, v}`). -/
  hS1_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
    ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
      ‖wirt α β (cplx (rescaledFnOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys i)) w‖ ≤
        K' (midxAbs α + midxAbs β)
  /-- `(S1)` derivative bounds on `P_1` for the coefficients `b^j_k` of `L'_j` (`2 ≤ j ≤ v`). -/
  hS1_b : ∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
    ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
      ‖wirt α β ((rescaledFieldOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L j).coeff k) w‖ ≤
        K' (midxAbs α + midxAbs β)
  /-- `(S2)` `(P1)` jet normal form for `s_1` at `0`. -/
  hS2_P1 :
    SatisfiesP1 S.T (rescaledFnOf sys.Λ lam_next
      ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩)
  /-- `(S2)` `(P2)` Levi jet normal form for `s_1` at `0` (`2 ≤ j ≤ p + 1`). -/
  hS2_P2 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
    SatisfiesP2At S.T j (rescaledFnOf sys.Λ lam_next
      ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩)
  /-- `(S3)` pure-jet normal form for `s_i` at `0` (`p + 2 ≤ i ≤ v`). -/
  hS3 : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
    dz i (cplx (rescaledFnOf sys.Λ lam_next
      ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys i)) 0 = 1 ∧
    SatisfiesPJ S.T i (rescaledFnOf sys.Λ lam_next
      ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys i)
  /-- `(S4)` lower bound on `∂∂̄ s_1(L'_k, L̄'_k)(0)` (`2 ≤ k ≤ p + 1`). -/
  hS4_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
    (K' 0)⁻¹ ≤
      (CVField.ddbar
        (cplx (rescaledFnOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩))
        (CVField.ofHol (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L k))
        (CVField.ofBar (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L k)) 0).re
  /-- `(S4)` lower bound on `|det [b^k_i(0)]_{2 ≤ k, i ≤ p + 1}|`. -/
  hS4_det :
    (K' 0)⁻¹ ≤
      ‖(leviSubmatrix (rescaledFieldOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L)
        p (sys.hpv.trans sys.hvn) 0).det‖
  /-- `(S5)` annihilation `L'_i s_k ≡ 0` on `P_1` for `k < i`. -/
  hS5_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
    (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
    ∀ w ∈ unitPolydisc n,
      (rescaledFieldOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L i).apply
        (cplx (rescaledFnOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys k)) w = 0
  /-- `(S5)` Levi orthogonality `∂∂̄ s_1(L'_i, L̄'_j) ≡ 0` on `P_1` for `i ≠ j`. -/
  hS5_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
    ∀ w ∈ unitPolydisc n,
      CVField.ddbar
        (cplx (rescaledFnOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩))
        (CVField.ofHol (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L i))
        (CVField.ofBar (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L j)) w = 0
  /-- `(S6)` list amplitude lower bound `|𝓛_k ∂∂̄ s_1(0)| ≥ (K'_0)⁻¹` (`p + 2 ≤ k ≤ v`). -/
  hS6_amp : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (K' 0)⁻¹ ≤
      ‖C84.evalListDdbar
        (cplx (rescaledFnOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩))
        (C84.Word.realize (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) (sys.w k)) 0‖
  /-- `(S6)` clause (xii) representation of `s_k` on `P_1` (`p + 2 ≤ k ≤ v`). -/
  hS6_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ unitPolydisc n,
    rescaledFnOf sys.Λ lam_next
      ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys k w =
      C84.realPartChoice (sys.useIm k)
        (C84.evalListDdbar
          (cplx (rescaledFnOf sys.Λ lam_next
            ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩))
          (C84.Word.realize (rescaledFieldOf sys.Λ lam_next
            ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) (sys.w k).tail) w)
  /-- `(S8)` scaled origin jet bounds for `s_i` (`c87:prop:6.5` (6.28), `c87:aux:W7b-73-Q5`). -/
  hS8_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
    ∀ (α β : Fin n → ℕ),
      ‖wirt α β (cplx (rescaledFnOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys i)) 0‖ ≤
        K' (midxAbs α + midxAbs β) *
          Real.rpow
            (S.delta (sys.Λ ++ [lam_next]) /
              ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))))
            (1 / tildeWeightOf sys.Λ lam_next i - listWt (sys.Λ ++ [lam_next]) (α + β))
  /-- `(S8)` scaled origin jet bounds for `b^j_k` (`c87:prop:6.5` (6.29)). -/
  hS8_b : ∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
    ∀ (α β : Fin n → ℕ),
      ‖wirt α β ((rescaledFieldOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L j).coeff k) 0‖ ≤
        K' (midxAbs α + midxAbs β) *
          Real.rpow
            (S.delta (sys.Λ ++ [lam_next]) /
              ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))))
            (1 / tildeWeightOf sys.Λ lam_next k -
              1 / tildeWeightOf sys.Λ lam_next j -
              listWt (sys.Λ ++ [lam_next]) (α + β))
  /-- `(S10)` Levi pseudoconvexity of `s_1` on `P_1`. -/
  hS10 :
    LeviPscOn
      (rescaledFnOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩)
      (unitPolydisc n)
  /-- Step 4 Proposition 7.2 lower constant `c_{7.2} > 0` (`c87:prop:7.2`). -/
  c72 : ℝ
  /-- `0 < c_{7.2}`. -/
  hc72_pos : 0 < c72
  /-- Step 4 radius `ρ₀ ∈ (0, 1/2]` on which `L_θ` is controlled (`c87:aux:W7b-Ltheta`). -/
  ρ₀ : ℝ
  /-- `ρ₀ ∈ (0, 1/2]`. -/
  hρ₀ : ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 2)
  /-- Open neighbourhood `U_θ ⊆ P_1` of `P̄_{ρ₀}` on which `L_θ` is smooth. -/
  U_θ : Set (Cn n)
  /-- `U_θ` is open. -/
  hU_θ_open : IsOpen U_θ
  /-- `U_θ ⊆ P_1`. -/
  hU_θ_sub : U_θ ⊆ unitPolydisc n
  /-- `P̄_{ρ₀} ⊆ U_θ`. -/
  hρ₀_sub_U_θ : closedPolydiscR n ρ₀ ⊆ U_θ
  /-- Step 4 derivative bound sequence `K''` for `L_θ` (`c87:aux:W7b-Ltheta` (a)). -/
  K'' : ℕ → ℝ
  /-- `0 < K''_m` for every `m`. -/
  hK''_pos : ∀ m : ℕ, 0 < K'' m
  /-- Step 4 unit tail direction `θ ∈ S^{2(n-v)-1}` (stored in `ℂⁿ` with zero head coordinates). -/
  θ : Cn n
  /-- `θ_j = 0` for `j < v`. -/
  hθ_head : ∀ j : Fin n, j.val < v → θ j = 0
  /-- `‖θ‖ = 1` (`θ ∈ S^{2(n-v)-1}`). -/
  hθ_norm : ‖θ‖ = 1
  /-- Step 4 `(1, 0)` vector field `L_θ` (`c87:aux:W7b-Ltheta`). -/
  Lθ : VField n
  /-- Smoothness of `L_θ` on `U_θ ⊇ P̄_{ρ₀}`. -/
  hLθ_smooth : ContDiffOn ℝ ∞ Lθ U_θ
  /-- Tail coefficients of `L_θ` equal `θ_s` (`s ≥ v`). -/
  hLθ_tail : ∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s
  /-- Annihilation `L_θ s_i ≡ 0` on `U_θ` (`i ∈ {1, p+2, …, v}`). -/
  hLθ_tang : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
    ∀ w ∈ U_θ,
      Lθ.apply (cplx (rescaledFnOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys i)) w = 0
  /-- Levi orthogonality `∂∂̄ s_1(L_θ, L̄'_j) ≡ 0` on `U_θ` (`2 ≤ j ≤ p + 1`). -/
  hLθ_orth : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
    ∀ w ∈ U_θ,
      CVField.ddbar
        (cplx (rescaledFnOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩))
        (CVField.ofHol Lθ)
        (CVField.ofBar (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L j)) w = 0
  /-- Derivative bounds `|D^α D̄^β (L_θ)^k| ≤ K''_{|α+β|}` on `U_θ` (`c87:aux:W7b-Ltheta` (a)). -/
  hLθ_bound : ∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
    ‖wirt α β (Lθ.coeff k) w‖ ≤ K'' (midxAbs α + midxAbs β)
  /-- `a_1(0) = 0` (`c87:aux:W7b-Ltheta` (b)). -/
  hLθ_a0 : Lθ.coeff ⟨0, S.n_pos⟩ 0 = 0
  /-- Head smallness `|a_k(0)| ≤ K''_0 ε^{1/3}` when `λ_{v+1} ≥ 3` (`c87:aux:W7b-Ltheta` (c)). -/
  hLθ_head_zero : 3 ≤ lam_next → ∀ k : Fin n, k.val < v →
    ‖Lθ.coeff k 0‖ ≤ K'' 0 *
      Real.rpow
        (S.delta (sys.Λ ++ [lam_next]) /
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))))
        ((1 : ℝ) / 3)
  /-- Step 4 ordered `(v + 1)`-admissible word `𝓛_θ` (`c87:prop:7.2`). -/
  w_θ : C84.Word n
  /-- `2 ≤ |𝓛_θ|`. -/
  hw_θ_len : 2 ≤ w_θ.length
  /-- `𝓛_θ` uses only indices in `[p + 1, v]` (`{p + 2, …, v + 1}` in 1-based indexing). -/
  hw_θ_range : w_θ.IsRangeWord (p + 1) v
  /-- `𝓛_θ` is ordered (indices nonincreasing left to right). -/
  hw_θ_ord : w_θ.IsOrdered
  /-- `𝓛_θ` contains at least one occurrence of `v` (`L_θ` or `L̄_θ`) and has `Λ_{v+1}`-weight `1`. -/
  hw_θ_wt :
    1 ≤ w_θ.countIdx ⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩ ∧
    (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
      (w_θ.countIdx μ : ℝ) / (sys.Λ ++ [lam_next]).getD μ.val 0 else 0) = 1
  /-- Proposition 7.2 lower bound `|𝓛_θ ∂∂̄ s_1(0)| ≥ c_{7.2}`. -/
  hw_θ_amp :
    c72 ≤
      ‖C84.evalListDdbar
        (cplx (rescaledFnOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩))
        (C84.Word.realize
          (sharpFieldOf v (rescaledFieldOf sys.Λ lam_next
            ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) Lθ) w_θ) 0‖
  /-- Step 5 tail matrix `A ∈ M_{n-v}(ℂ)` defining `Γ` (`c87:aux:W7b-Gamma`). -/
  A : Matrix
    {i : Fin n // (⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩ : Fin n) ≤ i}
    {i : Fin n // (⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩ : Fin n) ≤ i} ℂ
  /-- Explicit inverse `A⁻¹ ∈ M_{n-v}(ℂ)` of `A`. -/
  AInv : Matrix
    {i : Fin n // (⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩ : Fin n) ≤ i}
    {i : Fin n // (⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩ : Fin n) ≤ i} ℂ
  /-- `A * A⁻¹ = 1`. -/
  hA_mul_inv : A * AInv = 1
  /-- `A⁻¹ * A = 1`. -/
  hAInv_mul : AInv * A = 1
  /-- First tail column of `A` equals `θ` (`dΓ e_{v+1} = (0, θ)`). -/
  hA_col : ∀ s :
      {i : Fin n // (⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩ : Fin n) ≤ i},
    A s ⟨⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩, le_rfl⟩ = θ s.1
  /-- Entries of `A` have modulus `≤ 1` (`c87:aux:W7b-Gamma`). -/
  hA_entry : ∀ i j, ‖A i j‖ ≤ 1
  /-- Entries of `A⁻¹` have modulus `≤ (n - 1)! √n` (`c87:aux:W7b-Gamma`). -/
  hAInv_entry : ∀ i j, ‖AInv i j‖ ≤ ((n - 1).factorial : ℝ) * Real.sqrt (n : ℝ)
  /-- Determinant lower bound `|det A| ≥ n^{-1/2}` (`c87:aux:W7b-Gamma`, `c87:aux:W7b-73-scales`). -/
  hA_det : (Real.sqrt (n : ℝ))⁻¹ ≤ ‖A.det‖
  /-- Case `ℓ = 2` (`c87:aux:W7b-case-l2`): `λ_{v+1} = 2` and `v = p + 1`. -/
  h_l2_lam : w_θ.length = 2 → lam_next = 2 ∧ v = p + 1
  /-- Lower Levi constant `c_{ℓ2} > 0` of `c87:aux:W7b-case-l2` (1). -/
  c_l2 : ℝ
  /-- `0 < c_{ℓ2}`. -/
  hc_l2_pos : 0 < c_l2
  /-- Case `ℓ > 2` (`c87:aux:W7b-case-lgt2`): `λ_{v+1} ≥ 3`. -/
  h_lgt2_lam : 2 < w_θ.length → 3 ≤ lam_next
  /-- Choice `Re` (`false`) vs `Im` (`true`) for `s_{v+1}` when `ℓ > 2`
  (`c87:aux:W7b-case-lgt2`). -/
  useIm_θ : Bool
  /-- New pivot lower bound `|L_θ s_{v+1}(0)| ≥ c_{7.2} / 2` when `ℓ > 2`
  (`c87:aux:W7b-case-lgt2`). -/
  h_lgt2_piv : 2 < w_θ.length →
    c72 / 2 ≤
      ‖Lθ.apply (cplx (auxFnNextOf
        (rescaledFnOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩)
        (sharpFieldOf v (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) Lθ)
        w_θ useIm_θ)) 0‖
  /-- Step 5 diagonal scalar `χ'_{v+1} ≠ 0` of `χ` at coordinate `v`
  (`c_{v+1}^{-1/2}` if `ℓ = 2`, `d_{v+1}^{-1}` if `ℓ > 2`). -/
  chiDiag : ℂ
  /-- `χ'_{v+1} ≠ 0`. -/
  hchiDiag_ne : chiDiag ≠ 0
  /-- Lower bound constant `c_χ > 0` for `|χ'_{v+1}|` (`c87:aux:W7b-73-scales` Step 6). -/
  c_chi : ℝ
  /-- `0 < c_χ`. -/
  hc_chi_pos : 0 < c_chi
  /-- `c_χ ≤ |χ'_{v+1}|`. -/
  hchiDiag_ge : c_chi ≤ ‖chiDiag‖
  /-- Step 5 strict-tail polynomial shear `h` of `χ` at coordinate `v`
  (`χ_v(z) = χ'_{v+1} z_v + h(z_{v+1..n-1})`, `c87:aux:W7b-N1`, `c87:aux:W7b-N2`). -/
  chiShear : Cn n → ℂ
  /-- `chiShear` is a holomorphic polynomial function. -/
  hchiShear_poly : IsHolPolyFn chiShear
  /-- `chiShear 0 = 0`. -/
  hchiShear_zero : chiShear 0 = 0
  /-- `chiShear` depends only on coordinates strictly above `v` (`v < i.val`). -/
  hchiShear_strict : ∀ z w : Cn n, (∀ i : Fin n, v < i.val → z i = w i) → chiShear z = chiShear w
  /-- `chiShear` has degree `≤ T` (`∂_z^ν chiShear = 0` for `|ν| > T`). -/
  hchiShear_deg : ∀ ν : Fin n → ℕ, S.T < midxAbs ν → wirt ν 0 chiShear = 0
  /-- Case `ℓ = 2` (`c87:aux:W7b-case-l2` (2)): normal-form properties of `r̃_1 = s_1 ∘ (Γ ∘ χ)`
  and `L̃_j = (Γ ∘ χ)⁻¹_* L♯_j` at `0`. -/
  h_l2_norm : (hl2 : w_θ.length = 2) →
    let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩
    let G0 : Cn n → Cn n := tailLinear vIdx A ∘ coordShear vIdx chiDiag chiShear
    let rT1 : Cn n → ℝ :=
      rescaledFnOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩ ∘ G0
    let LT : Fin n → VField n := fun j =>
      VField.pullback G0
        (sharpFieldOf v (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) Lθ j)
    SatisfiesP1 S.T rT1 ∧
    (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p + 1 → SatisfiesP2At S.T j rT1) ∧
    c72 ≤ (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) 0).re ∧
    (K' 0)⁻¹ * Real.sqrt c_l2 ≤
      ‖(leviSubmatrix LT (p + 1)
        (by
          have hv_eq := (h_l2_lam hl2).2
          have hlt := Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)
          omega) 0).det‖
  /-- Case `ℓ > 2` (`c87:aux:W7b-N1` applied to `ρ_{v+1}`): pure-jet normalization of
  `r̃_{v+1} = s_{v+1} ∘ (Γ ∘ χ)` at `0`. -/
  h_lgt2_norm : 2 < w_θ.length →
    let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩
    let G0 : Cn n → Cn n := tailLinear vIdx A ∘ coordShear vIdx chiDiag chiShear
    let rTv : Cn n → ℝ :=
      auxFnNextOf
        (rescaledFnOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩)
        (sharpFieldOf v (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) Lθ)
        w_θ useIm_θ ∘ G0
    dz vIdx (cplx rTv) 0 = 1 ∧ SatisfiesPJ S.T vIdx rTv
  /-- Step 5 `C^T(P̄_2)` constant `C_{Γχ} ≥ n` for `G = Γ ∘ χ` (`c87:thm:7.3` Step 5). -/
  C_Gchi : ℝ
  /-- `n ≤ C_{Γχ}`. -/
  hC_Gchi_ge : (n : ℝ) ≤ C_Gchi
  /-- `‖Γ ∘ χ‖_{C^T(P̄_2)} ≤ C_{Γχ} / n` (`c87:thm:7.3` Step 5). -/
  hG_CTnorm :
    let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩
    CTnorm S.T (closedPolydiscR n 2)
      (tailLinear vIdx A ∘ coordShear vIdx chiDiag chiShear) ≤ C_Gchi / (n : ℝ)
  /-- `C^T(P̄_2)` bound constant `C_{G⁻¹} > 0` for `G⁻¹ = χ⁻¹ ∘ Γ⁻¹`
  (`c87:aux:W7b-73-transport` Step 11). -/
  C_GInv : ℝ
  /-- `0 < C_{G⁻¹}`. -/
  hC_GInv_pos : 0 < C_GInv
  /-- `‖(Γ ∘ χ)⁻¹‖_{C^T(P̄_2)} ≤ C_{G⁻¹}`. -/
  hGInv_CTnorm :
    let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩
    CTnorm S.T (closedPolydiscR n 2)
      (coordShearInv vIdx chiDiag chiShear ∘ tailLinear vIdx AInv) ≤ C_GInv
  /-- Step 6 radius `ρ_3 ∈ (0, ρ_2]` (`ρ_2 = ρ₀ / C_{Γχ}`) on which the Levi diagonal and
  determinant lower bounds hold with half their origin constants (`c87:thm:7.3` Step 6). -/
  ρ₃ : ℝ
  /-- `0 < ρ_3`. -/
  hρ₃_pos : 0 < ρ₃
  /-- `ρ_3 ≤ ρ₀ / C_{Γχ}` (`= ρ_2`). -/
  hρ₃_le : ρ₃ ≤ ρ₀ / C_Gchi
  /-- Step 6 Levi diagonal lower bounds on `P̄_{ρ_3}` (`1 ≤ k.val ≤ p`). -/
  hρ₃_levi_old : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ closedPolydiscR n ρ₃,
    let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩
    let G0 : Cn n → Cn n := tailLinear vIdx A ∘ coordShear vIdx chiDiag chiShear
    let rT1 : Cn n → ℝ :=
      rescaledFnOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩ ∘ G0
    let LT : Fin n → VField n := fun j =>
      VField.pullback G0
        (sharpFieldOf v (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) Lθ j)
    (2 : ℝ)⁻¹ * (K' 0)⁻¹ ≤
      (CVField.ddbar (cplx rT1) (CVField.ofHol (LT k)) (CVField.ofBar (LT k)) z).re
  /-- Step 6 new Levi diagonal lower bound on `P̄_{ρ_3}` when `ℓ = 2` (`k = v`). -/
  hρ₃_levi_l2 : w_θ.length = 2 → ∀ z ∈ closedPolydiscR n ρ₃,
    let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩
    let G0 : Cn n → Cn n := tailLinear vIdx A ∘ coordShear vIdx chiDiag chiShear
    let rT1 : Cn n → ℝ :=
      rescaledFnOf sys.Λ lam_next
        ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.rSys ⟨0, S.n_pos⟩ ∘ G0
    let LT : Fin n → VField n := fun j =>
      VField.pullback G0
        (sharpFieldOf v (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) Lθ j)
    (2 : ℝ)⁻¹ * c72 ≤
      (CVField.ddbar (cplx rT1) (CVField.ofHol (LT vIdx)) (CVField.ofBar (LT vIdx)) z).re
  /-- Step 6 Levi determinant lower bound on `P̄_{ρ_3}` when `ℓ > 2` (rank `p`). -/
  hρ₃_det_lgt2 : 2 < w_θ.length → ∀ z ∈ closedPolydiscR n ρ₃,
    let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩
    let G0 : Cn n → Cn n := tailLinear vIdx A ∘ coordShear vIdx chiDiag chiShear
    let LT : Fin n → VField n := fun j =>
      VField.pullback G0
        (sharpFieldOf v (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) Lθ j)
    (2 : ℝ)⁻¹ * (K' 0)⁻¹ ≤ ‖(leviSubmatrix LT p (sys.hpv.trans sys.hvn) z).det‖
  /-- Step 6 Levi determinant lower bound on `P̄_{ρ_3}` when `ℓ = 2` (rank `p + 1`). -/
  hρ₃_det_l2 : (hl2 : w_θ.length = 2) → ∀ z ∈ closedPolydiscR n ρ₃,
    let vIdx : Fin n := ⟨v, Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)⟩
    let G0 : Cn n → Cn n := tailLinear vIdx A ∘ coordShear vIdx chiDiag chiShear
    let LT : Fin n → VField n := fun j =>
      VField.pullback G0
        (sharpFieldOf v (rescaledFieldOf sys.Λ lam_next
          ((S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))) Dγ sys.L) Lθ j)
    (2 : ℝ)⁻¹ * ((K' 0)⁻¹ * Real.sqrt c_l2) ≤
      ‖(leviSubmatrix LT (p + 1)
        (by
          have hv_eq := (h_l2_lam hl2).2
          have hlt := Nat.lt_of_le_of_lt hv_le (Nat.sub_lt S.n_pos S.one_le_q)
          omega) z).det‖

namespace thm73Setting

section ObjectsAndAPI

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ} {R₀ R : ℝ}
  {sys : ApproxBoundarySystemOnR R₀ S B p v}
  (st : thm73Setting S B p v R₀ R sys)

/-! #### 2.1 Dimension, index, and rank helpers -/

theorem one_le_v (st : thm73Setting S B p v R₀ R sys) : 1 ≤ v := by
  have _ := st.hv_le
  have := sys.hpv
  omega

theorem v_lt_n (st : thm73Setting S B p v R₀ R sys) : v < n :=
  Nat.lt_of_le_of_lt st.hv_le (Nat.sub_lt S.n_pos S.one_le_q)

theorem v_add_one_le_n (st : thm73Setting S B p v R₀ R sys) : v + 1 ≤ n :=
  st.v_lt_n

theorem v_sub_one_lt_n (st : thm73Setting S B p v R₀ R sys) : v - 1 < n := by
  have := st.v_lt_n; omega

/-- The `0`-based `Fin n` index `⟨v, st.v_lt_n⟩` corresponding to `v + 1` in 1-based indexing. -/
def vIdx (st : thm73Setting S B p v R₀ R sys) : Fin n :=
  ⟨v, st.v_lt_n⟩

@[simp] theorem vIdx_val (st : thm73Setting S B p v R₀ R sys) : st.vIdx.val = v := rfl

theorem v_add_one_le_topDim (st : thm73Setting S B p v R₀ R sys) : v + 1 ≤ n - S.q + 1 :=
  Nat.add_le_add_right st.hv_le 1

theorem T0_add_v_lt_T (st : thm73Setting S B p v R₀ R sys) : S.T₀ + v < S.T := by
  have hTeq := S.params.T_eq
  have hv := st.v_lt_n
  omega

/-- Length `ℓ := |𝓛_θ| ≥ 2` (`c87:aux:W7b-73-setting`). -/
def ell : ℕ :=
  st.w_θ.length

/-- New Levi rank `p^+ := p + 1` if `ℓ = 2` and `p^+ := p` if `ℓ > 2`
(`c87:aux:W7b-73-setting`). -/
def pPlus : ℕ :=
  if st.ell = 2 then p + 1 else p

theorem two_le_ell : 2 ≤ st.ell :=
  st.hw_θ_len

theorem ell_eq_two_or_gt_two : st.ell = 2 ∨ 2 < st.ell :=
  eq_or_lt_of_le' st.two_le_ell

theorem pPlus_eq_of_l2 (h : st.ell = 2) : st.pPlus = p + 1 := by
  simp [pPlus, h]

theorem pPlus_eq_of_lgt2 (h : 2 < st.ell) : st.pPlus = p := by
  have hne : st.ell ≠ 2 := h.ne'
  simp [pPlus, hne]

theorem pPlus_add_one_le_v_add_one : st.pPlus + 1 ≤ v + 1 := by
  rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
  · rw [st.pPlus_eq_of_l2 hl2]
    have hv_eq := (st.h_l2_lam hl2).2
    omega
  · rw [st.pPlus_eq_of_lgt2 hlgt2]
    exact Nat.le_succ_of_le sys.hpv

theorem pPlus_add_one_le_n : st.pPlus + 1 ≤ n :=
  st.pPlus_add_one_le_v_add_one.trans st.v_add_one_le_n

/-! #### 2.2 Step 1–7 named objects of `c87:aux:W7b-73-setting` -/

/-- Extended multitype `Λ_{v+1} := (Λ_v, λ_{v+1})`. -/
def Λ_ext : _root_.List ℝ :=
  sys.Λ ++ [st.lam_next]

/-- Tower-link multitype `Λ^{\mathrm{next}}_v := Λ'_{v+1} = (Λ_v, λ^{i₀+1})` (`(E3)`). -/
def Λ_prime : _root_.List ℝ :=
  sys.Λ ++ [st.lam_succ]

/-- Scale `δ'' := δ(Λ_{v+1})`. -/
noncomputable def δ'' : ℝ :=
  S.delta st.Λ_ext

/-- Scale `δ' := δ(Λ'_{v+1})`. -/
noncomputable def δ' : ℝ :=
  S.delta st.Λ_prime

/-- Step 3 dilation base `γ := (δ')^{T^{n-1}}`. -/
noncomputable def γ : ℝ :=
  st.δ' ^ (S.T ^ (n - 1))

/-- Rescaled parameter `ε := δ'' / γ`. -/
noncomputable def ε : ℝ :=
  st.δ'' / st.γ

/-- Extended coordinate weight `λ̃_j` (`λ_j` for `j < v`, `λ_{v+1}` for `j ≥ v`). -/
noncomputable def tildeWeight (j : Fin n) : ℝ :=
  tildeWeightOf sys.Λ st.lam_next j

/-- Step 3 diagonal entries `e_j` of `Φ` (`γ^{1/λ_j}` for `j < v`, `D(γ)` for `j ≥ v`). -/
noncomputable def phiScale (j : Fin n) : ℝ :=
  phiScaleOf sys.Λ st.γ st.Dγ j

/-- Step 3 anisotropic dilation `Φ` (`c87:prop:6.5`). -/
noncomputable def Φ (w : Cn n) : Cn n :=
  phiMapOf sys.Λ st.γ st.Dγ w

/-- Inverse `Φ⁻¹` of `Φ`. -/
noncomputable def ΦInv (z : Cn n) : Cn n :=
  phiInvOf sys.Λ st.γ st.Dγ z

/-- Step 3 rescaled functions `s_i = γ^{-1/λ_i} r_i ∘ Φ`. -/
noncomputable def s (i : Fin n) : Cn n → ℝ :=
  rescaledFnOf sys.Λ st.lam_next st.γ st.Dγ sys.rSys i

/-- Step 3 rescaled `(1, 0)` vector fields `L'_j = γ^{1/λ_j} Φ^* L_j`. -/
noncomputable def LPrime (j : Fin n) : VField n :=
  rescaledFieldOf sys.Λ st.lam_next st.γ st.Dγ sys.L j

/-- Augmented `(1, 0)` field tuple `L♯_j := L'_j` (`j ≠ v`) and `L♯_v := L_θ`
(`c87:aux:W7b-73-setting`). -/
noncomputable def LSharp (j : Fin n) : VField n :=
  sharpFieldOf v st.LPrime st.Lθ j

/-- Step 5 candidate function `s_{v+1}` (used when `ℓ > 2`). -/
noncomputable def sNext : Cn n → ℝ :=
  auxFnNextOf (st.s ⟨0, S.n_pos⟩) st.LSharp st.w_θ st.useIm_θ

/-- Full rescaled function family `sFull_i := s_i` (`i ≠ v`) and `sFull_v := s_{v+1}`. -/
noncomputable def sFull (i : Fin n) : Cn n → ℝ :=
  if i.val = v then st.sNext else st.s i

/-- Step 5 linear map `Γ(z) = (z_1, …, z_v, A z_tail)` (`c87:aux:W7b-Gamma`). -/
noncomputable def Γ : Cn n → Cn n :=
  tailLinear st.vIdx st.A

/-- Explicit inverse `Γ⁻¹(z) = (z_1, …, z_v, A⁻¹ z_tail)`. -/
noncomputable def ΓInv : Cn n → Cn n :=
  tailLinear st.vIdx st.AInv

/-- Step 5 functions `ρ_i := s_i ∘ Γ` (including `ρ_{v+1} = s_{v+1} ∘ Γ`). -/
noncomputable def ρSys (i : Fin n) : Cn n → ℝ :=
  st.sFull i ∘ st.Γ

/-- Step 5 fields `L''_j := Γ⁻¹_* L♯_j` (`2 ≤ j ≤ v + 1`). -/
noncomputable def LDoublePrime (j : Fin n) : VField n :=
  VField.pullback st.Γ (st.LSharp j)

/-- Step 5 coordinate shear `χ` at level `v + 1` (`0`-based index `v`). -/
noncomputable def χ : Cn n → Cn n :=
  coordShear st.vIdx st.chiDiag st.chiShear

/-- Explicit inverse `χ⁻¹` of `χ`. -/
noncomputable def χInv : Cn n → Cn n :=
  coordShearInv st.vIdx st.chiDiag st.chiShear

/-- Combined Step 5 map `G := Γ ∘ χ` (`c87:aux:W7b-73-setting`). -/
noncomputable def G : Cn n → Cn n :=
  st.Γ ∘ st.χ

/-- Explicit inverse `G⁻¹ := χ⁻¹ ∘ Γ⁻¹` of `G`. -/
noncomputable def GInv : Cn n → Cn n :=
  st.χInv ∘ st.ΓInv

/-- Step 6 radius `ρ_2 := ρ₀ / C_{Γχ}`. -/
noncomputable def ρ₂ : ℝ :=
  st.ρ₀ / st.C_Gchi

/-- Step 6 isotropic-in-weight contraction parameter `κ := (ρ_3 / 2)^T`. -/
noncomputable def κ : ℝ :=
  (st.ρ₃ / 2) ^ S.T

/-- Step 7 diagonal entries `κ^{1/λ̃_j}` of `Δ_κ`. -/
noncomputable def deltaKappaScale (j : Fin n) : ℝ :=
  Real.rpow st.κ (1 / st.tildeWeight j)

/-- Step 7 anisotropic contraction `Δ_κ(z) = (κ^{1/λ̃_j} z_j)_j` (`c87:thm:7.3` (E1)). -/
noncomputable def DeltaKappa (z : Cn n) : Cn n :=
  Cn.mk fun j => (st.deltaKappaScale j : ℂ) * z j

/-- Explicit inverse `Δ_κ⁻¹(w) = (κ^{-1/λ̃_j} w_j)_j` of `DeltaKappa`. -/
noncomputable def DeltaKappaInv (w : Cn n) : Cn n :=
  Cn.mk fun j => ((st.deltaKappaScale j)⁻¹ : ℂ) * w j

/-- Step 6 functions `r̃_i := ρ_i ∘ χ = s_i ∘ G`. -/
noncomputable def rTilde (i : Fin n) : Cn n → ℝ :=
  st.ρSys i ∘ st.χ

/-- Step 6 fields `L̃_j := G⁻¹_* L♯_j` (`2 ≤ j ≤ v + 1`, `c87:aux:W7b-73-setting`). -/
noncomputable def LTilde (j : Fin n) : VField n :=
  VField.pullback st.G (st.LSharp j)

/-- Step 7 new functions `r̂_i := κ^{-1/λ̃_i} r̃_i ∘ Δ_κ` (`c87:thm:7.3` Step 7). -/
noncomputable def rHat (i : Fin n) (z : Cn n) : ℝ :=
  Real.rpow st.κ (-(1 / st.tildeWeight i)) * st.rTilde i (st.DeltaKappa z)

/-- Step 7 new `(1, 0)` vector fields `L̂_j := κ^{1/λ̃_j} Δ_κ^* L̃_j` (`2 ≤ j ≤ v + 1`). -/
noncomputable def LHat (j : Fin n) : VField n :=
  (Real.rpow st.κ (1 / st.tildeWeight j) : ℂ) • VField.pullback st.DeltaKappa (st.LTilde j)

/-- Step 7 transition map `E := Φ ∘ G ∘ Δ_κ = Φ ∘ Γ ∘ χ ∘ Δ_κ` (`c87:thm:7.3` (E1),
`c87:aux:W7b-73-E`). -/
noncomputable def E : Cn n → Cn n :=
  st.Φ ∘ st.G ∘ st.DeltaKappa

/-- Explicit inverse `E⁻¹ := Δ_κ⁻¹ ∘ G⁻¹ ∘ Φ⁻¹` of `E`. -/
noncomputable def EInv : Cn n → Cn n :=
  st.DeltaKappaInv ∘ st.GInv ∘ st.ΦInv

/-- Step 7 chart map `ψ_{v+1} := ψ_v ∘ E` (`c87:thm:7.3` (E1)). -/
noncomputable def ψNext : Cn n → Cn n :=
  sys.ψ ∘ st.E

/-- Explicit inverse `ψ_{v+1}⁻¹ := E⁻¹ ∘ ψ_v⁻¹` of `ψNext`. -/
noncomputable def ψNextInv : Cn n → Cn n :=
  st.EInv ∘ sys.ψInv

/-- Step 8 new record `Π_{v+1} := Π_v γ κ` (`c87:thm:7.3` (E2)). -/
noncomputable def PiNext : ℝ :=
  sys.κ * st.γ * st.κ

/-- Step 7 new scale tuple `M^+_j := M_j (γ κ)^{1/λ_j}` (`j < v`) and
`M^+_j := M_v D(γ) κ^{1/λ_{v+1}}` (`j ≥ v`, `c87:thm:7.3` Step 7, `c87:aux:W7b-73-scales`). -/
noncomputable def MPlus (j : Fin n) : ℝ :=
  if j.val < v then
    sys.M j * Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j)
  else
    sys.M ⟨v - 1, st.v_sub_one_lt_n⟩ * st.Dγ * Real.rpow st.κ (1 / st.lam_next)

/-- Transported / new word tuple `wNext_k := w_k` (`k < v`) and `wNext_v := 𝓛_θ` (`ℓ > 2`). -/
def wNext (k : Fin n) : C84.Word n :=
  if k.val = v then st.w_θ else sys.w k

/-- Transported / new `Re`/`Im` selector `useImNext_k`. -/
def useImNext (k : Fin n) : Bool :=
  if k.val = v then st.useIm_θ else sys.useIm k

/-- Raw `ApproxSystemData` `{r̂_i; L̂_j}` of the Step 7 system `ℬ_{v+1}`. -/
noncomputable def newSysData : ApproxSystemData n where
  rSys := st.rHat
  L := st.LHat

/-! #### 2.3 Multitype order `(E3)` and scale inequalities -/

@[simp] theorem Λ_ext_length : st.Λ_ext.length = v + 1 := by
  simp [Λ_ext, sys.cl_i_len]

@[simp] theorem Λ_prime_length : st.Λ_prime.length = v + 1 := by
  simp [Λ_prime, sys.cl_i_len]

private theorem append_lt_append_of_head_lt (l t₁ t₂ : _root_.List ℝ) {a b : ℝ} (hab : a < b) :
    l ++ (a :: t₁) < l ++ (b :: t₂) := by
  rw [Catlin.Cited.listLex_iff]
  refine Or.inr ⟨l.length, by simp, by simp, fun i hi => ?_, ?_⟩
  · rw [_root_.List.getElem_append_left hi, _root_.List.getElem_append_left hi]
  · simp [_root_.List.getElem_append_right le_rfl]
    exact hab

/-- Lexicographic inequality `Λ_{v+1} < Λ'_{v+1}`. -/
theorem Λ_ext_lt_Λ_prime : st.Λ_ext < st.Λ_prime :=
  append_lt_append_of_head_lt sys.Λ [] [] st.hlam_lt_succ

/-- Tower-link inequality `Λ_{v+1}^+ < Λ'_{v+1}` (`c87:thm:7.3` (E3)). -/
theorem seqPlus_Λ_ext_lt_Λ_prime : seqPlus S.T st.Λ_ext < st.Λ_prime := by
  simpa [seqPlus, Λ_ext, Λ_prime] using
    append_lt_append_of_head_lt sys.Λ [(S.T : ℝ)] [] st.hlam_lt_succ

/-- Upper bound `Λ'_{v+1} ≤ Λ_v^+` in `Γ(T)` (`c87:prop:5.3` (1)). -/
theorem Λ_prime_le_seqPlus_Λ : st.Λ_prime ≤ seqPlus S.T sys.Λ := by
  rcases eq_or_lt_of_le st.hlam_succ_le_T with heq | hlt
  · exact le_of_eq (by simp [Λ_prime, seqPlus, heq])
  · exact le_of_lt (append_lt_append_of_head_lt sys.Λ [] [] hlt)

theorem tildeWeight_of_lt {j : Fin n} (hj : j.val < v) :
    st.tildeWeight j = sys.Λ[j.val]'(by rw [sys.cl_i_len]; exact hj) := by
  have hj' : j.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hj
  simp [tildeWeight, tildeWeightOf, hj']

theorem tildeWeight_of_ge {j : Fin n} (hj : v ≤ j.val) :
    st.tildeWeight j = st.lam_next := by
  have hnj : ¬ j.val < sys.Λ.length := by rw [sys.cl_i_len]; omega
  simp [tildeWeight, tildeWeightOf, hnj]

@[simp] theorem tildeWeight_zero : st.tildeWeight ⟨0, S.n_pos⟩ = 1 := by
  rw [st.tildeWeight_of_lt (j := ⟨0, S.n_pos⟩) st.one_le_v]
  exact sys.cl_i_mem.2.2.1 _

theorem one_le_tildeWeight (j : Fin n) : 1 ≤ st.tildeWeight j := by
  by_cases hj : j.val < v
  · rw [st.tildeWeight_of_lt hj]
    exact one_le_entry_of_mem_GammaPrime sys.cl_i_mem j.val _
  · rw [st.tildeWeight_of_ge (not_lt.mp hj)]
    linarith [st.hlam_ge_two]

theorem tildeWeight_pos (j : Fin n) : 0 < st.tildeWeight j :=
  lt_of_lt_of_le zero_lt_one (st.one_le_tildeWeight j)

theorem tildeWeight_le_T (j : Fin n) : st.tildeWeight j ≤ (S.T : ℝ) := by
  by_cases hj : j.val < v
  · rw [st.tildeWeight_of_lt hj]
    rcases Nat.eq_zero_or_pos j.val with hj0 | hpos
    · have h1 : sys.Λ[j.val]'(by rw [sys.cl_i_len]; exact hj) = 1 := by
        simpa [hj0] using sys.cl_i_mem.2.2.1 (by rw [sys.cl_i_len]; exact st.one_le_v)
      rw [h1]
      exact_mod_cast S.one_le_T
    · exact (sys.cl_i_mem.2.2.2.1 j.val _ hpos).2
  · rw [st.tildeWeight_of_ge (not_lt.mp hj)]
    exact st.hlam_le_T0v.trans (by exact_mod_cast st.T0_add_v_lt_T.le)

/-- Exact reciprocal-weight bridge `listRecip n st.Λ_ext j = (st.tildeWeight j)⁻¹`. -/
theorem listRecip_Λ_ext_eq (j : Fin n) :
    listRecip n st.Λ_ext j = (st.tildeWeight j)⁻¹ := by
  by_cases hj : j.val < v
  · have hj_ext : j.val < st.Λ_ext.length := by rw [st.Λ_ext_length]; omega
    have hj_sys : j.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hj
    rw [listRecip_of_lt st.Λ_ext hj_ext, st.tildeWeight_of_lt hj]
    congr 1
    exact _root_.List.getElem_append_left hj_sys
  · have hge : v ≤ j.val := not_lt.mp hj
    rw [st.tildeWeight_of_ge hge]
    by_cases heq : j.val = v
    · have hj_ext : j.val < st.Λ_ext.length := by rw [st.Λ_ext_length]; omega
      rw [listRecip_of_lt st.Λ_ext hj_ext]
      congr 1
      have hlen : sys.Λ.length = j.val := sys.cl_i_len.trans heq.symm
      simp [Λ_ext, _root_.List.getElem_append_right hlen.le, hlen]
    · have hge_ext : st.Λ_ext.length ≤ j.val := by rw [st.Λ_ext_length]; omega
      have hne : st.Λ_ext ≠ [] := by simp [Λ_ext]
      rw [listRecip_of_ge st.Λ_ext hne hge_ext]
      congr 1
      simp [Λ_ext]

theorem δ''_pos : 0 < st.δ'' := S.delta_pos _
theorem δ''_lt_one : st.δ'' < 1 := S.delta_lt_one _
theorem δ'_pos : 0 < st.δ' := S.delta_pos _
theorem δ'_lt_one : st.δ' < 1 := S.delta_lt_one _

/-- Catlin (4.4) power separation `δ'' ≤ (δ')^{T^{2n}}`. -/
theorem δ''_le_pow_δ' : st.δ'' ≤ st.δ' ^ deltaExpBase S.T n :=
  deltaScale_le_pow_of_lt S.one_le_T S.δ₀_pos.le S.δ₀_lt_one.le st.hΛ_prime_mem st.Λ_ext_lt_Λ_prime

theorem δ''_lt_δ' : st.δ'' < st.δ' :=
  deltaScale_lt_of_lt S.two_le_T S.one_le_n S.δ₀_pos S.δ₀_lt_one
    st.hΛ_prime_mem st.Λ_ext_lt_Λ_prime

theorem γ_pos : 0 < st.γ :=
  pow_pos st.δ'_pos _

theorem γ_lt_one : st.γ < 1 := by
  have hexp : 1 ≤ S.T ^ (n - 1) :=
    Nat.one_le_pow _ _ S.one_le_T
  exact pow_lt_one₀ st.δ'_pos.le st.δ'_lt_one (by omega)

theorem δ''_le_γ : st.δ'' ≤ st.γ := by
  have hexp : S.T ^ (n - 1) ≤ deltaExpBase S.T n := by
    unfold deltaExpBase
    exact Nat.pow_le_pow_right S.one_le_T (by have := S.two_le_n; omega)
  exact st.δ''_le_pow_δ'.trans (pow_le_pow_of_le_one st.δ'_pos.le st.δ'_lt_one.le hexp)

theorem γ_le_δ' : st.γ ≤ st.δ' := by
  calc st.γ = st.δ' ^ (S.T ^ (n - 1)) := rfl
    _ ≤ st.δ' ^ 1 :=
        pow_le_pow_of_le_one st.δ'_pos.le st.δ'_lt_one.le (Nat.one_le_pow _ _ S.one_le_T)
    _ = st.δ' := pow_one st.δ'

theorem ε_pos : 0 < st.ε :=
  div_pos st.δ''_pos st.γ_pos

theorem ε_le_one : st.ε ≤ 1 :=
  (div_le_one st.γ_pos).mpr st.δ''_le_γ

theorem Dγ_pos : 0 < st.Dγ := by
  have hm : 0 < B.mScale n S.T := B.mScale_pos n S.T
  have hr : 0 < Real.rpow st.γ (1 / st.lam_next) := Real.rpow_pos_of_pos st.γ_pos _
  exact lt_of_lt_of_le (mul_pos hm hr) st.hDγ_lower

theorem Dγ_lt_one : st.Dγ < 1 := by
  have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
  have hr_lt : Real.rpow st.γ (1 / (S.T : ℝ)) < 1 :=
    Real.rpow_lt_one st.γ_pos.le st.γ_lt_one (one_div_pos.mpr hT_pos)
  exact lt_of_le_of_lt st.hDγ_upper hr_lt

theorem phiScale_pos (j : Fin n) : 0 < st.phiScale j := by
  unfold phiScale phiScaleOf
  split_ifs with hj
  · exact Real.rpow_pos_of_pos st.γ_pos _
  · exact st.Dγ_pos

theorem phiScale_le_rpow_T (j : Fin n) :
    st.phiScale j ≤ Real.rpow st.γ (1 / (S.T : ℝ)) := by
  unfold phiScale phiScaleOf
  split_ifs with hj
  · have hpos : 0 < sys.Λ[j.val]'hj := entry_pos_of_mem_GammaPrime sys.cl_i_mem j.val hj
    have hleT : sys.Λ[j.val]'hj ≤ (S.T : ℝ) := by
      have hjv : j.val < v := by rwa [← sys.cl_i_len]
      simpa [st.tildeWeight_of_lt hjv] using st.tildeWeight_le_T j
    have hdiv : 1 / (S.T : ℝ) ≤ 1 / (sys.Λ[j.val]'hj) :=
      one_div_le_one_div_of_le hpos hleT
    exact Real.rpow_le_rpow_of_exponent_ge st.γ_pos st.γ_lt_one.le hdiv
  · exact st.hDγ_upper

theorem C_Gchi_pos : 0 < st.C_Gchi := by
  have hn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.two_le_n
  linarith [st.hC_Gchi_ge]

theorem ρ₂_pos : 0 < st.ρ₂ :=
  div_pos st.hρ₀.1 st.C_Gchi_pos

theorem ρ₃_le_quarter : st.ρ₃ ≤ 1 / 4 := by
  have hρ₀_le : st.ρ₀ ≤ 1 / 2 := st.hρ₀.2
  have hC : (2 : ℝ) ≤ st.C_Gchi := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.two_le_n
    linarith [st.hC_Gchi_ge]
  have hρ₂_le : st.ρ₂ ≤ 1 / 4 := by
    unfold ρ₂
    rw [div_le_iff₀ st.C_Gchi_pos]
    linarith
  exact st.hρ₃_le.trans hρ₂_le

theorem κ_pos : 0 < st.κ :=
  pow_pos (half_pos st.hρ₃_pos) S.T

theorem κ_lt_one : st.κ < 1 := by
  have hhalf_lt : st.ρ₃ / 2 < 1 := by linarith [st.ρ₃_le_quarter]
  have hT_ne : S.T ≠ 0 := by have := S.one_le_T; omega
  exact pow_lt_one₀ (half_pos st.hρ₃_pos).le hhalf_lt hT_ne

theorem rpow_κ_inv_T : Real.rpow st.κ (1 / (S.T : ℝ)) = st.ρ₃ / 2 := by
  change ((st.ρ₃ / 2) ^ S.T) ^ (1 / (S.T : ℝ)) = st.ρ₃ / 2
  rw [← Real.rpow_natCast (st.ρ₃ / 2) S.T,
    ← Real.rpow_mul (half_pos st.hρ₃_pos).le]
  have hT_ne : (S.T : ℝ) ≠ 0 := by
    have : 1 ≤ S.T := S.one_le_T
    exact_mod_cast (by omega : S.T ≠ 0)
  rw [mul_one_div_cancel hT_ne, Real.rpow_one]

theorem deltaKappaScale_pos (j : Fin n) : 0 < st.deltaKappaScale j :=
  Real.rpow_pos_of_pos st.κ_pos _

theorem deltaKappaScale_le_half_ρ₃ (j : Fin n) :
    st.deltaKappaScale j ≤ st.ρ₃ / 2 := by
  unfold deltaKappaScale
  rw [← st.rpow_κ_inv_T]
  exact Real.rpow_le_rpow_of_exponent_ge st.κ_pos st.κ_lt_one.le
    (one_div_le_one_div_of_le (st.tildeWeight_pos j) (st.tildeWeight_le_T j))

/-! #### 2.4 Polynomial automorphism, admissibility, and clause `(E1)`–`(E2)` API -/

theorem isUnit_A : IsUnit st.A :=
  ⟨⟨st.A, st.AInv, st.hA_mul_inv, st.hAInv_mul⟩, rfl⟩

/-- `Γ` is admissible at level `v + 1` (`st.vIdx`). -/
theorem admissible_Γ : AdmissibleMap st.vIdx st.Γ :=
  AdmissibleMap.tailLinear_of_isUnit st.vIdx st.isUnit_A

theorem leftInverse_ΓInv : Function.LeftInverse st.ΓInv st.Γ := fun z => by
  change (st.ΓInv ∘ st.Γ) z = z
  unfold ΓInv Γ vIdx
  rw [tailLinear_comp, st.hAInv_mul, tailLinear_one]; rfl

theorem rightInverse_ΓInv : Function.RightInverse st.ΓInv st.Γ := fun z => by
  change (st.Γ ∘ st.ΓInv) z = z
  unfold Γ ΓInv vIdx
  rw [tailLinear_comp, st.hA_mul_inv, tailLinear_one]; rfl

/-- `χ` is admissible at level `v + 1` (`st.vIdx`) and upper-triangular. -/
theorem admissible_χ :
    AdmissibleMap st.vIdx st.χ ∧
    AdmissibleMap st.vIdx st.χInv ∧
    IsUpperTriangularMap st.χ :=
  AdmissibleMap.coordShear st.vIdx st.hchiDiag_ne st.hchiShear_poly st.hchiShear_zero
    fun z w hzw => st.hchiShear_strict z w fun i hi => hzw i hi

theorem leftInverse_χInv : Function.LeftInverse st.χInv st.χ :=
  coordShear_leftInv st.vIdx st.hchiDiag_ne fun z w hzw => st.hchiShear_strict z w fun i hi => hzw i hi

theorem rightInverse_χInv : Function.RightInverse st.χInv st.χ :=
  coordShear_rightInv st.vIdx st.hchiDiag_ne fun z w hzw => st.hchiShear_strict z w fun i hi => hzw i hi

/-- `G = Γ ∘ χ` is admissible at level `v + 1` (`c87:aux:W7b-73-E` Step 2). -/
theorem admissible_G : AdmissibleMap st.vIdx st.G :=
  st.admissible_Γ.comp st.admissible_χ.1

theorem leftInverse_GInv : Function.LeftInverse st.GInv st.G := fun z => by
  simp only [GInv, G, Function.comp_apply]
  rw [st.leftInverse_ΓInv, st.leftInverse_χInv]

theorem rightInverse_GInv : Function.RightInverse st.GInv st.G := fun z => by
  simp only [GInv, G, Function.comp_apply]
  rw [st.rightInverse_χInv, st.rightInverse_ΓInv]

theorem admissible_GInv : AdmissibleMap st.vIdx st.GInv :=
  st.admissible_G.inv_of_leftInv st.leftInverse_GInv

theorem isBiholomorphOn_G : IsBiholomorphOn st.G Set.univ Set.univ :=
  st.admissible_G.isBiholomorphOn_univ

/-- `L̃_j = χ⁻¹_* L''_j` agrees with `G⁻¹_* L♯_j` on all of `ℂⁿ` (`c87:aux:W7b-73-setting`). -/
theorem LTilde_eq_pullback_χ (j : Fin n) :
    st.LTilde j = VField.pullback st.χ (st.LDoublePrime j) := by
  funext w
  exact VField.pullback_comp st.admissible_Γ.isBiholomorphOn_univ
    st.admissible_χ.1.isBiholomorphOn_univ (st.LSharp j) (Set.mem_univ w)

theorem leftInverse_ΦInv : Function.LeftInverse st.ΦInv st.Φ := fun w => by
  apply Cn.ext; intro j
  have hne : (phiScaleOf sys.Λ st.γ st.Dγ j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (st.phiScale_pos j).ne'
  simp only [ΦInv, Φ, phiInvOf, phiMapOf, Cn.mk_apply, inv_mul_cancel_left₀ hne]

theorem rightInverse_ΦInv : Function.RightInverse st.ΦInv st.Φ := fun z => by
  apply Cn.ext; intro j
  have hne : (phiScaleOf sys.Λ st.γ st.Dγ j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (st.phiScale_pos j).ne'
  simp only [Φ, ΦInv, phiMapOf, phiInvOf, Cn.mk_apply, mul_inv_cancel_left₀ hne]

theorem isPolyAutomorphism_Φ : IsPolyAutomorphism st.Φ :=
  IsPolyAutomorphism.diag fun j => Complex.ofReal_ne_zero.mpr (st.phiScale_pos j).ne'

theorem leftInverse_DeltaKappaInv : Function.LeftInverse st.DeltaKappaInv st.DeltaKappa := fun z => by
  apply Cn.ext; intro j
  have hne : (st.deltaKappaScale j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (st.deltaKappaScale_pos j).ne'
  simp [DeltaKappaInv, DeltaKappa, inv_mul_cancel_left₀ hne]

theorem rightInverse_DeltaKappaInv : Function.RightInverse st.DeltaKappaInv st.DeltaKappa := fun w => by
  apply Cn.ext; intro j
  have hne : (st.deltaKappaScale j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (st.deltaKappaScale_pos j).ne'
  simp [DeltaKappa, DeltaKappaInv, mul_inv_cancel_left₀ hne]

theorem isPolyAutomorphism_DeltaKappa : IsPolyAutomorphism st.DeltaKappa :=
  IsPolyAutomorphism.diag fun j => Complex.ofReal_ne_zero.mpr (st.deltaKappaScale_pos j).ne'

/-- `E = Φ ∘ G ∘ Δ_κ` is a polynomial automorphism of `ℂⁿ` (`c87:aux:W7b-73-E` Step 1). -/
theorem isPolyAutomorphism_E : IsPolyAutomorphism st.E :=
  st.isPolyAutomorphism_Φ.comp (st.admissible_G.isPolyAutomorphism.comp st.isPolyAutomorphism_DeltaKappa)

theorem leftInverse_EInv : Function.LeftInverse st.EInv st.E := fun z => by
  simp only [EInv, E, Function.comp_apply]
  rw [st.leftInverse_ΦInv, st.leftInverse_GInv, st.leftInverse_DeltaKappaInv]

theorem rightInverse_EInv : Function.RightInverse st.EInv st.E := fun w => by
  simp only [EInv, E, Function.comp_apply]
  rw [st.rightInverse_DeltaKappaInv, st.rightInverse_GInv, st.rightInverse_ΦInv]

/-- `E⁻¹ = Δ_κ⁻¹ ∘ G⁻¹ ∘ Φ⁻¹` is a polynomial automorphism of `ℂⁿ`. -/
theorem isPolyAutomorphism_EInv : IsPolyAutomorphism st.EInv :=
  (st.isPolyAutomorphism_E.inv_of_leftInv st.leftInverse_EInv).1

theorem differentiable_E : Differentiable ℂ st.E :=
  st.isPolyAutomorphism_E.differentiable

theorem differentiable_EInv : Differentiable ℂ st.EInv :=
  st.isPolyAutomorphism_EInv.differentiable

theorem isBiholomorphOn_E : IsBiholomorphOn st.E Set.univ Set.univ :=
  st.isPolyAutomorphism_E.isBiholomorphOn_univ

/-- `ψ_{v+1} = ψ_v ∘ E` is globally `ℂ`-differentiable on `ℂⁿ` (`c87:thm:7.3` clause (ii)). -/
theorem differentiable_ψNext : Differentiable ℂ st.ψNext :=
  sys.cl_ii_hol_ψ.comp st.differentiable_E

/-- `ψ_{v+1}⁻¹ = E⁻¹ ∘ ψ_v⁻¹` is globally `ℂ`-differentiable on `ℂⁿ` (`c87:thm:7.3` clause (ii)). -/
theorem differentiable_ψNextInv : Differentiable ℂ st.ψNextInv :=
  st.differentiable_EInv.comp sys.cl_ii_hol_ψInv

theorem leftInverse_ψNextInv : Function.LeftInverse st.ψNextInv st.ψNext := fun z => by
  simp only [ψNextInv, ψNext, Function.comp_apply]
  rw [sys.cl_ii_leftInv, st.leftInverse_EInv]

theorem rightInverse_ψNextInv : Function.RightInverse st.ψNextInv st.ψNext := fun w => by
  simp only [ψNextInv, ψNext, Function.comp_apply]
  rw [st.rightInverse_EInv, sys.cl_ii_rightInv]

/-- `ψ_{v+1} = ψ_v ∘ E` is a global biholomorphism of `ℂⁿ` (`c87:thm:7.3` clause (ii)). -/
theorem isBiholomorphOn_ψNext : IsBiholomorphOn st.ψNext Set.univ Set.univ :=
  ⟨isOpen_univ, isOpen_univ, st.differentiable_ψNext.differentiableOn, Set.mapsTo_univ _ _,
    st.ψNextInv, st.differentiable_ψNextInv.differentiableOn, Set.mapsTo_univ _ _,
    fun w _ => st.leftInverse_ψNextInv w, fun z _ => st.rightInverse_ψNextInv z⟩

/-- When `sys.ψ` is a polynomial automorphism, `ψ_{v+1} = ψ_v ∘ E` is also a polynomial
automorphism of `ℂⁿ`. -/
theorem isPolyAutomorphism_ψNext (hψ : IsPolyAutomorphism sys.ψ) :
    IsPolyAutomorphism st.ψNext :=
  hψ.comp st.isPolyAutomorphism_E

@[simp] theorem Φ_zero : st.Φ 0 = 0 := by
  apply Cn.ext; intro j; simp [Φ, phiMapOf]

@[simp] theorem DeltaKappa_zero : st.DeltaKappa 0 = 0 := by
  apply Cn.ext; intro j; simp [DeltaKappa]

@[simp] theorem E_zero : st.E 0 = 0 := by
  simp [E, st.admissible_G.map_zero]

@[simp] theorem ψNext_zero : st.ψNext 0 = S.z₀' := by
  simp [ψNext, sys.cl_ii_origin]

/-- Clause `(E1)(a)` (`c87:aux:W7b-73-E` (a)): `E_j(z) = (γ κ)^{1/λ_j} z_j` for `j < v`. -/
theorem E_apply_lt {j : Fin n} (hj : j.val < v) (z : Cn n) :
    st.E z j = (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) : ℂ) * z j := by
  have hj_idx : j < st.vIdx := hj
  have hG : st.G (st.DeltaKappa z) j = st.DeltaKappa z j :=
    st.admissible_G.fix_lt j (st.DeltaKappa z) hj_idx
  have hj_len : j.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hj
  have hphi : st.phiScale j = Real.rpow st.γ (1 / st.tildeWeight j) := by
    simp [phiScale, phiScaleOf, hj_len, st.tildeWeight_of_lt hj]
  calc st.E z j
      = (st.phiScale j : ℂ) * st.G (st.DeltaKappa z) j := rfl
    _ = (Real.rpow st.γ (1 / st.tildeWeight j) : ℂ) *
          ((Real.rpow st.κ (1 / st.tildeWeight j) : ℂ) * z j) := by
        rw [hG, hphi]; rfl
    _ = (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) : ℂ) * z j := by
        have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
        rw [← mul_assoc, ← Complex.ofReal_mul]
        simp only [hrp, ← Real.mul_rpow st.γ_pos.le st.κ_pos.le]

/-- Clause `(E1)(b)` (`c87:aux:W7b-73-E` (b)): for `v ≤ j.val`, `E_j(z) = D(γ) G_j(Δ_κ z)` and
depends only on `(z_{v+1}, …, z_n)`. -/
theorem E_apply_ge {j : Fin n} (hj : v ≤ j.val) :
    (∀ z : Cn n, st.E z j = (st.Dγ : ℂ) * st.G (st.DeltaKappa z) j) ∧
    DependsOnTailFrom st.vIdx (fun z => st.E z j) := by
  have hnj : ¬ j.val < sys.Λ.length := by rw [sys.cl_i_len]; omega
  have hphi : st.phiScale j = st.Dγ := by simp [phiScale, phiScaleOf, hnj]
  have heq : ∀ z : Cn n, st.E z j = (st.Dγ : ℂ) * st.G (st.DeltaKappa z) j := fun z => by
    change (st.phiScale j : ℂ) * st.G (st.DeltaKappa z) j = _
    rw [hphi]
  refine ⟨heq, fun z w hzw => ?_⟩
  dsimp only
  rw [heq z, heq w]
  congr 1
  exact st.admissible_G.tail_dep j hj (st.DeltaKappa z) (st.DeltaKappa w) fun i hi => by
    simp [DeltaKappa, hzw i hi]

/-- Clause `(E2)` (`c87:thm:7.3` (E2)): for `i.val < v`,
`r̂_i(z) = (γ κ)^{-1/λ_i} r_i(E z)`. -/
theorem rHat_eq_comp_E {i : Fin n} (hi : i.val < v) (z : Cn n) :
    st.rHat i z = Real.rpow (st.γ * st.κ) (-(1 / st.tildeWeight i)) * sys.rSys i (st.E z) := by
  have hni : i.val ≠ v := hi.ne
  calc st.rHat i z
      = Real.rpow st.κ (-(1 / st.tildeWeight i)) * st.sFull i (st.G (st.DeltaKappa z)) := rfl
    _ = Real.rpow st.κ (-(1 / st.tildeWeight i)) *
          (Real.rpow st.γ (-(1 / st.tildeWeight i)) * sys.rSys i (st.E z)) := by
        simp [sFull, hni, s, rescaledFnOf, E, Φ, tildeWeight]
    _ = Real.rpow (st.γ * st.κ) (-(1 / st.tildeWeight i)) * sys.rSys i (st.E z) := by
        have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
        rw [← mul_assoc, mul_comm (Real.rpow st.κ _)]
        simp only [hrp, ← Real.mul_rpow st.γ_pos.le st.κ_pos.le]

/-- Step 5(a)–(b) (`c87:thm:7.3` Step 5): `[G]_{1, 2} ≤ C_{Γχ}` and `|G(z)|_∞ ≤ C_{Γχ} |z|_∞` for
all `z ∈ P̄_2`. -/
theorem G_C1_and_lip_on_closedPolydiscR_two :
    C1seminorm (closedPolydiscR n 2) st.G ≤ st.C_Gchi ∧
    ∀ z ∈ closedPolydiscR n 2, supNorm (st.G z) ≤ st.C_Gchi * supNorm z := by
  have hC1_le_CT : C1seminorm (closedPolydiscR n 2) st.G ≤ CTnorm S.T (closedPolydiscR n 2) st.G :=
    C1seminorm_le_CTnorm S.one_le_T _ st.G
  have hdiv_le : st.C_Gchi / (n : ℝ) ≤ st.C_Gchi :=
    div_le_self st.C_Gchi_pos.le (by exact_mod_cast S.one_le_n)
  have hC1 : C1seminorm (closedPolydiscR n 2) st.G ≤ st.C_Gchi :=
    hC1_le_CT.trans (st.hG_CTnorm.trans hdiv_le)
  refine ⟨hC1, fun z hz => ?_⟩
  have hmv := supNorm_sub_le_C1seminorm_closedPolydiscR st.admissible_G.differentiable hz
    (zero_mem_closedPolydiscR (by norm_num : (0 : ℝ) ≤ 2))
  simp only [st.admissible_G.map_zero, sub_zero] at hmv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast S.n_pos
  have hnC1 : (n : ℝ) * C1seminorm (closedPolydiscR n 2) st.G ≤ st.C_Gchi := by
    calc (n : ℝ) * C1seminorm (closedPolydiscR n 2) st.G
        ≤ (n : ℝ) * (st.C_Gchi / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hC1_le_CT.trans st.hG_CTnorm) hn_pos.le
      _ = st.C_Gchi := mul_div_cancel₀ st.C_Gchi hn_pos.ne'
  exact hmv.trans (mul_le_mul_of_nonneg_right hnC1 (Catlin.Cited.cnSupNorm_nonneg z))

/-- Domain mapping `Δ_κ(P̄_2) ⊆ P̄_{ρ_3}` and `Δ_κ(P̄_4) ⊆ P̄_{2 ρ_3} ⊆ P̄_2`
(`c87:aux:W7b-73-E` Steps 5, 10). -/
theorem DeltaKappa_mapsTo_closedPolydiscR_two :
    Set.MapsTo st.DeltaKappa (closedPolydiscR n 2) (closedPolydiscR n st.ρ₃) ∧
    Set.MapsTo st.DeltaKappa (closedPolydiscR n 4) (closedPolydiscR n 2) := by
  refine ⟨fun z hz j => ?_, fun z hz j => ?_⟩
  · simp only [DeltaKappa, Cn.mk_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (st.deltaKappaScale_pos j).le]
    have h1 := st.deltaKappaScale_le_half_ρ₃ j
    have h2 : ‖z j‖ ≤ 2 := hz j
    nlinarith [st.deltaKappaScale_pos j, norm_nonneg (z j)]
  · simp only [DeltaKappa, Cn.mk_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (st.deltaKappaScale_pos j).le]
    have h1 := st.deltaKappaScale_le_half_ρ₃ j
    have h2 : ‖z j‖ ≤ 4 := hz j
    have h3 := st.ρ₃_le_quarter
    nlinarith [st.deltaKappaScale_pos j, norm_nonneg (z j)]

/-- Domain mapping `(G ∘ Δ_κ)(P̄_2) ⊆ P̄_{ρ₀} ⊆ U_θ ⊆ P_1`
(`c87:thm:7.3` Step 7, `c87:aux:W7b-73-E` Step 10, `c87:aux:W7b-73-transport` Step 12). -/
theorem G_comp_DeltaKappa_mapsTo_closedPolydiscR_ρ₀ :
    Set.MapsTo (st.G ∘ st.DeltaKappa) (closedPolydiscR n 2) (closedPolydiscR n st.ρ₀) := by
  intro z hz
  have hdk : st.DeltaKappa z ∈ closedPolydiscR n st.ρ₃ :=
    st.DeltaKappa_mapsTo_closedPolydiscR_two.1 hz
  have hdk2 : st.DeltaKappa z ∈ closedPolydiscR n 2 :=
    closedPolydiscR_mono (by linarith [st.ρ₃_le_quarter]) hdk
  have hlip := st.G_C1_and_lip_on_closedPolydiscR_two.2 (st.DeltaKappa z) hdk2
  have hsup_dk : supNorm (st.DeltaKappa z) ≤ st.ρ₃ :=
    supNorm_le_of_mem_closedPolydiscR st.hρ₃_pos.le hdk
  have hbound : supNorm (st.G (st.DeltaKappa z)) ≤ st.ρ₀ := by
    calc supNorm (st.G (st.DeltaKappa z))
        ≤ st.C_Gchi * supNorm (st.DeltaKappa z) := hlip
      _ ≤ st.C_Gchi * st.ρ₃ := mul_le_mul_of_nonneg_left hsup_dk st.C_Gchi_pos.le
      _ ≤ st.C_Gchi * (st.ρ₀ / st.C_Gchi) :=
          mul_le_mul_of_nonneg_left st.hρ₃_le st.C_Gchi_pos.le
      _ = st.ρ₀ := mul_div_cancel₀ st.ρ₀ st.C_Gchi_pos.ne'
  exact (mem_closedPolydiscR_iff_supNorm_le st.hρ₀.1.le).mpr hbound

/-- Clause `(E1)(e)` (`c87:aux:W7b-73-E` (e)):
`E(P̄_2) ⊆ P̄_{ρ₀ γ^{1/T}} ⊆ P̄_{γ^{1/T} / 2} ⊆ P_{1/2}`. -/
theorem E_mapsTo_closedPolydiscR_two :
    Set.MapsTo st.E (closedPolydiscR n 2)
      (closedPolydiscR n (st.ρ₀ * Real.rpow st.γ (1 / (S.T : ℝ)))) ∧
    closedPolydiscR n (st.ρ₀ * Real.rpow st.γ (1 / (S.T : ℝ))) ⊆
      closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2) ∧
    closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2) ⊆ polydiscR n (1 / 2) := by
  have hr_pos : 0 < Real.rpow st.γ (1 / (S.T : ℝ)) := Real.rpow_pos_of_pos st.γ_pos _
  have hr_lt : Real.rpow st.γ (1 / (S.T : ℝ)) < 1 :=
    Real.rpow_lt_one st.γ_pos.le st.γ_lt_one
      (one_div_pos.mpr (by exact_mod_cast S.one_le_T))
  refine ⟨fun z hz j => ?_, ?_, ?_⟩
  · have hG := st.G_comp_DeltaKappa_mapsTo_closedPolydiscR_ρ₀ hz j
    have hps_nn : 0 ≤ phiScaleOf sys.Λ st.γ st.Dγ j := (st.phiScale_pos j).le
    simp only [E, Φ, phiMapOf, Function.comp_apply, Cn.mk_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hps_nn]
    calc phiScaleOf sys.Λ st.γ st.Dγ j * ‖st.G (st.DeltaKappa z) j‖
        = st.phiScale j * ‖st.G (st.DeltaKappa z) j‖ := rfl
      _ ≤ Real.rpow st.γ (1 / (S.T : ℝ)) * st.ρ₀ :=
          mul_le_mul (st.phiScale_le_rpow_T j) hG (norm_nonneg _) hr_pos.le
      _ = st.ρ₀ * Real.rpow st.γ (1 / (S.T : ℝ)) := mul_comm _ _
  · refine closedPolydiscR_mono ?_
    have hρ₀_le : st.ρ₀ ≤ 1 / 2 := st.hρ₀.2
    nlinarith
  · exact closedPolydiscR_subset_polydiscR_of_lt (by linarith)

/-- Closed-polydisc chart inclusion `ψ_{v+1}(P̄_R) ⊆ U₀` (`c87:thm:7.3` Step 11). -/
theorem ψNext_mapsTo_closedPolydiscR :
    Set.MapsTo st.ψNext (closedPolydiscR n R) S.U₀ := by
  intro z hz
  have hz2 : z ∈ closedPolydiscR n 2 := closedPolydiscR_mono st.hR.2 hz
  have hEz : st.E z ∈ polydiscR n (1 / 2) :=
    st.E_mapsTo_closedPolydiscR_two.2.2
      (st.E_mapsTo_closedPolydiscR_two.2.1 (st.E_mapsTo_closedPolydiscR_two.1 hz2))
  have hER₀ : st.E z ∈ closedPolydiscR n R₀ :=
    closedPolydiscR_mono (by linarith [st.hR₀.1]) (polydiscR_subset_closedPolydiscR (1 / 2) hEz)
  exact st.hψ_closed hER₀

end ObjectsAndAPI

end thm73Setting

end Catlin.C87.W7b
