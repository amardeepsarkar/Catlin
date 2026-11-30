import Catlin.C87.W7ba.Tracked
import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a3.DeltaSix
import Catlin.C87.W6b.NormalizedFamily

/-!
# Catlin.C87.W7ba.InterfaceW7a

Bundled `Prop` specifications of the external statements from Chapters `W6` and `W7a` used across
`W7ba`–`W7bc` (Catlin 1987, §§3, 5, 6, blueprint convention `c87:aux:W7b-interface-W7a`,
Convention 30.7):

* `StmtW7aLem51`: Lemma 5.1 (`c87:lem:5.1`) on the degree-`T` envelope `D^{(T)}_{v+1}(ε)`.
* `StmtW7aProp53`: Proposition 5.3 (`c87:prop:5.3`) and crossing-index selection
  (`c87:aux:W7a-crossing`) yielding `λ_{v+1} = λ^{i₀}`, `λ^{i₀+1}`, and common active pair
  `(ᾱ, β̄) ∈ F^{(T)}_{v+1}(λ_{v+1})` on `[δ'', δ']`.
* `StmtW7aProp63`: Proposition 6.3 (`c87:prop:6.3`) with package-uniform constant sequence
  `K63 n T B`.
* `StmtW7aProp65`: Proposition 6.5 (`c87:prop:6.5`) and exact origin identity `(6.17)`
  (`c87:aux:W7a-dilation-equivariance` (1)) with package-uniform constant sequence `K65 n T B`.
* `StmtW6Thm34Uniform`: Theorem 3.4 in uniform ball form (`c87:thm:3.4`,
  `c87:aux:W6-thm34-uniform`).
* `interfaceW7a`: primary `Prop`-valued convention structure bundling all five statements, together
  with direct specializations to `def41Reading`, `Tracked`, and `standing`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Individual external statements `(5.1)`, `(5.3)`, `(6.3)`, `(6.5)`, `(3.4)` -/

/-- Item `(5.1)` of `c87:aux:W7b-interface-W7a` (`c87:lem:5.1`): for any `H : Sec5Standing S B p v`
with `S.δ₀ ≤ H.deltaFiveOne`, `P^{(T)}` is nonempty and for every
`ε ∈ [δ((Λ_v, λ̃_v)), δ(Λ_v⁺)]`, `0 < D^{(T)}(ε) ≤ C_ct ε^{1/(T₀+v)} ≤ ε^{1/T} ≤ 1`,
`m_T ε^{1/λ̃_v} ≤ D^{(T)}(ε)`, and every attaining pair `(α, β) ∈ P^{(T)}` satisfies
`λ̃_v ≤ λ(α, β) ≤ T₀ + v`. -/
def StmtW7aLem51 : Prop :=
  ∀ ⦃n : ℕ⦄ (S : StandingData n) (B : BoundDatum) (p v : ℕ) (H : Sec5Standing S B p v),
    S.δ₀ ≤ H.deltaFiveOne →
    H.Pset.Nonempty ∧
    ∀ ε ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)),
      0 < H.DReal ε ∧
      H.DReal ε ≤ H.Cct * Real.rpow ε (((S.T₀ + v : ℕ) : ℝ)⁻¹) ∧
      H.Cct * Real.rpow ε (((S.T₀ + v : ℕ) : ℝ)⁻¹) ≤ Real.rpow ε ((S.T : ℝ)⁻¹) ∧
      Real.rpow ε ((S.T : ℝ)⁻¹) ≤ 1 ∧
      H.mT * Real.rpow ε (1 / H.tildeLamV) ≤ H.DReal ε ∧
      ∀ (α β : Fin n → ℕ), (α, β) ∈ H.Pset →
        H.D ε = ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) →
        H.tildeLamV ≤ pairWeight H.Λ α β ∧ pairWeight H.Λ α β ≤ (S.T₀ + v : ℝ)

/-- Crossing-index conclusion of `c87:prop:5.3` and `c87:aux:W7a-crossing` for a fixed index
`i₀ : Fin H.candCount` with `hi_succ : i₀.val + 1 < H.candCount`. -/
def IsProp53Crossing {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount) :
    Prop :=
  let lam_next := H.candLam i₀
  let lam_succ := H.candLam ⟨i₀.val + 1, hi_succ⟩
  let δ'' := S.delta (H.Λ ++ [lam_next])
  let δ' := S.delta (H.Λ ++ [lam_succ])
  (∀ j ∈ H.candMinSet ⟨i₀.val + 1, hi_succ⟩, j.val < i₀.val + 1) ∧
  (∀ (i : Fin H.candCount) (hi : i.val + 1 < H.candCount),
    (∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1) → i₀ ≤ i) ∧
  H.Λ ++ [lam_next] ∈ GammaPrime n S.q S.T ∧
  H.Λ ++ [lam_succ] ∈ GammaT n S.q S.T ∧
  H.Λ.getLast (ne_nil_of_mem_GammaPrime H.cl_i_mem) ≤ lam_next ∧
  H.tildeLamV ≤ lam_next ∧
  lam_next ≤ (S.T₀ + v : ℝ) ∧
  lam_next < lam_succ ∧
  lam_succ ≤ (S.T : ℝ) ∧
  ∃ αBar βBar : Fin n → ℕ,
    (αBar, βBar) ∈ H.Fset lam_next ∧
    δ'' ≤ ‖H.c αBar βBar‖ ∧
    ∀ σ ∈ Set.Icc δ'' δ',
      H.DReal σ =
        Real.rpow σ (1 / lam_next) *
          Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ))) ∧
      H.mT * Real.rpow σ (1 / lam_next) ≤ H.DReal σ ∧
      H.DReal σ ≤ Real.rpow σ (1 / (S.T : ℝ)) ∧
      Real.rpow σ (1 / (S.T : ℝ)) ≤ 1

/-- Item `(5.3)` of `c87:aux:W7b-interface-W7a` (`c87:prop:5.3`, `c87:aux:W7a-crossing`): for any
`H : Sec5Standing S B p v` with `S.δ₀ ≤ H.deltaFiveOne`, there exists a crossing index `i₀` with
`i₀.val + 1 < H.candCount` satisfying `IsProp53Crossing`. -/
def StmtW7aProp53 : Prop :=
  ∀ ⦃n : ℕ⦄ (S : StandingData n) (B : BoundDatum) (p v : ℕ) (H : Sec5Standing S B p v),
    S.δ₀ ≤ H.deltaFiveOne →
    ∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
      IsProp53Crossing H i₀ hi_succ

/-- Item `(6.3)` of `c87:aux:W7b-interface-W7a` (`c87:prop:6.3`): there is a package sequence
`K63 n T B` depending only on `(n, T, B)` bounding all origin Wirtinger jets of `r_i` and `a^j_k`
whenever `p + 2 ≤ v → δ₀^{1/2} ≤ ε_{6.2}(n, T, 1, c_viii, max(C_x, B^*_2), C_0, B^*_2)` (no
hypothesis `r_i(0) = 0`, valid for every `v ≤ n`). -/
def StmtW7aProp63 : Prop :=
  ∃ K63 : ℕ → ℕ → BoundDatum → ℕ → ℝ,
    (∀ n T B, IsPackageSeq (K63 n T B)) ∧
    ∀ ⦃n : ℕ⦄ (S : StandingData n) (B : BoundDatum) (p v : ℕ)
      (sys : ApproxBoundarySystem S B p v),
      (p + 2 ≤ v →
        Real.rpow S.δ₀ (1 / 2) ≤
          epsSixTwo n S.T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
            (B.derivBoundMax n 2)) →
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ α β : Fin n → ℕ,
          ‖wirt α β (cplx (sys.rSys i)) 0‖ ≤
            K63 n S.T B (midxAbs α + midxAbs β) *
              Real.rpow (S.delta sys.Λ)
                ((listRecip n sys.Λ i - listWt sys.Λ (α + β)) / 2)) ∧
      (∀ j k : Fin n, 1 ≤ j.val → j.val < v →
        ∀ α β : Fin n → ℕ,
          ‖wirt α β ((sys.L j).coeff k) 0‖ ≤
            K63 n S.T B (midxAbs α + midxAbs β) *
              Real.rpow (S.delta sys.Λ)
                ((listRecip n sys.Λ k - listRecip n sys.Λ j - listWt sys.Λ (α + β)) / 2))

/-- Bundled conclusion of Proposition 6.5 (`c87:prop:6.5`) together with `(6.17)`
(`c87:aux:W7a-dilation-equivariance` (1) at `w = 0`) on `unitPolydisc n` for a rescaled system
`ℬ'_v = {s_i; L'_j}` with package sequence `K' : ℕ → ℝ`. -/
structure Prop65RescaledConcl {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (lam_next lam_succ : ℝ) (K' : ℕ → ℝ) : Prop where
  /-- Scale `γ = δ'^{T^{n-1}}` lies in `[δ'', δ']`. -/
  γ_mem :
    let δ'' := S.delta (H.Λ ++ [lam_next])
    let δ' := S.delta (H.Λ ++ [lam_succ])
    (δ' ^ (S.T ^ (n - 1))) ∈ Set.Icc δ'' δ'
  /-- Envelope bounds `m_T γ^{1/λ_{v+1}} ≤ D(γ) ≤ γ^{1/T} ≤ 1`. -/
  Dγ_bounds :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    let Dγ := H.DReal γ
    H.mT * Real.rpow γ (1 / lam_next) ≤ Dγ ∧
    Dγ ≤ Real.rpow γ (1 / (S.T : ℝ)) ∧
    Real.rpow γ (1 / (S.T : ℝ)) ≤ 1
  /-- Smoothness of `s_1` on `P_1`. -/
  smooth_s1 :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    ContDiffOn ℝ ∞ (rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys ⟨0, S.n_pos⟩) (unitPolydisc n)
  /-- Smoothness of `s_k` (`p + 2 ≤ k ≤ v`) on `P_1`. -/
  smooth_sk :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      ContDiffOn ℝ ∞ (rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys k) (unitPolydisc n)
  /-- Smoothness of `L'_j` (`2 ≤ j ≤ v`) on `P_1`. -/
  smooth_L :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      ContDiffOn ℝ ∞ (rescaledFieldOf H.Λ lam_next γ (H.DReal γ) H.L j) (unitPolydisc n)
  /-- Uniform derivative bounds on `P_1` for `s_i` (`i ∈ {1, p + 2, …, v}`). -/
  bound_s :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx (rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys i)) w‖ ≤
          K' (midxAbs α + midxAbs β)
  /-- Clause (vii) derivative bounds on `P_1` for the coefficients `b^j_k` of `L'_j`. -/
  bound_b :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    ∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
      ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β ((rescaledFieldOf H.Λ lam_next γ (H.DReal γ) H.L j).coeff k) w‖ ≤
          K' (midxAbs α + midxAbs β)
  /-- Clause (v) remainder `R₁'` for `s_1` on `P_1`. -/
  exists_R1 :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    let s1 := rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys ⟨0, S.n_pos⟩
    ∃ R₁' : Cn n → ℝ,
      ContDiffOn ℝ ∞ R₁' (unitPolydisc n) ∧
      R₁' 0 = 0 ∧
      fderiv ℝ R₁' 0 = 0 ∧
      (∀ w ∈ unitPolydisc n,
        s1 w = 2 * (w ⟨0, S.n_pos⟩).re +
          (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁' w) ∧
      (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
        wirt α 0 (cplx R₁') 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁')) 0 = 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx R₁')) 0 = 0) ∧
      (∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx R₁') w‖ ≤ K' (midxAbs α + midxAbs β))
  /-- Clause (vi) remainders `Rk'` for `s_k` (`p + 2 ≤ k ≤ v`) on `P_1`. -/
  exists_Rk :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    ∃ Rk' : Fin n → Cn n → ℝ,
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ContDiffOn ℝ ∞ (Rk' k) (unitPolydisc n)) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ unitPolydisc n,
        rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys k w = 2 * (w k).re + Rk' k w) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
          (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk' k)) 0 = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → dz k (cplx (Rk' k)) 0 = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
          ‖wirt α β (cplx (Rk' k)) w‖ ≤ K' (midxAbs α + midxAbs β))
  /-- Clause (viii) Levi diagonal bounds on `P_1`. -/
  cl_viii_levi :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    let s1 := rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys ⟨0, S.n_pos⟩
    let L' := rescaledFieldOf H.Λ lam_next γ (H.DReal γ) H.L
    ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ w ∈ unitPolydisc n,
      (K' 0)⁻¹ ≤ (CVField.ddbar (cplx s1) (CVField.ofHol (L' k)) (CVField.ofBar (L' k)) w).re ∧
      (CVField.ddbar (cplx s1) (CVField.ofHol (L' k)) (CVField.ofBar (L' k)) w).re ≤ K' 0
  /-- Clause (viii) Levi submatrix determinant bounds on `P_1`. -/
  cl_viii_det :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    let L' := rescaledFieldOf H.Λ lam_next γ (H.DReal γ) H.L
    ∀ w ∈ unitPolydisc n,
      (K' 0)⁻¹ ≤ ‖(leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w).det‖ ∧
      ‖(leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w).det‖ ≤ K' 0
  /-- Clause (ix) tangential annihilation `L'_i s_k ≡ 0` on `P_1` for `k < i`. -/
  cl_ix_tang :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
      (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
      ∀ w ∈ unitPolydisc n,
        (rescaledFieldOf H.Λ lam_next γ (H.DReal γ) H.L i).apply
          (cplx (rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys k)) w = 0
  /-- Clause (ix) Levi orthogonality `∂∂̄ s_1(L'_i, L̄'_j) ≡ 0` on `P_1` for `i ≠ j`. -/
  cl_ix_orth :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    let s1 := rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys ⟨0, S.n_pos⟩
    let L' := rescaledFieldOf H.Λ lam_next γ (H.DReal γ) H.L
    ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
      ∀ w ∈ unitPolydisc n,
        CVField.ddbar (cplx s1) (CVField.ofHol (L' i)) (CVField.ofBar (L' j)) w = 0
  /-- Clause (xi-δ) list amplitude bounds on `s_1` at `0`. -/
  cl_xi_delta :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    let s1 := rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys ⟨0, S.n_pos⟩
    let L' := rescaledFieldOf H.Λ lam_next γ (H.DReal γ) H.L
    ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (K' 0)⁻¹ ≤ ‖C84.evalListDdbar (cplx s1) (C84.Word.realize L' (H.w k)) 0‖ ∧
      ‖C84.evalListDdbar (cplx s1) (C84.Word.realize L' (H.w k)) 0‖ ≤ K' 0
  /-- Clause (xii) representation of `s_k` on `P_1` (`p + 2 ≤ k ≤ v`). -/
  cl_xii :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    let s1 := rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys ⟨0, S.n_pos⟩
    let L' := rescaledFieldOf H.Λ lam_next γ (H.DReal γ) H.L
    ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ unitPolydisc n,
      rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys k w =
        C84.realPartChoice (H.useIm k)
          (C84.evalListDdbar (cplx s1) (C84.Word.realize L' (H.w k).tail) w)
  /-- Exact origin Wirtinger equivariance `(6.17)` (`c87:aux:W7a-dilation-equivariance` (1)). -/
  eq_6_17 :
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    let Dγ := H.DReal γ
    ∀ (i : Fin n) (α β : Fin n → ℕ),
      wirt α β (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys i)) 0 =
        ((Real.rpow γ (-(1 / tildeWeightOf H.Λ lam_next i) + headWt H.Λ (α + β)) *
          Dγ ^ tailAbs v (α + β) : ℝ) : ℂ) *
          wirt α β (cplx (H.rSys i)) 0
  /-- Scaled origin jet bounds `(6.28)` for `s_i`. -/
  jet_6_28 :
    let δ'' := S.delta (H.Λ ++ [lam_next])
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ (α β : Fin n → ℕ),
        ‖wirt α β (cplx (rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys i)) 0‖ ≤
          K' (midxAbs α + midxAbs β) *
            Real.rpow (δ'' / γ)
              (1 / tildeWeightOf H.Λ lam_next i - listWt (H.Λ ++ [lam_next]) (α + β))
  /-- Scaled origin jet bounds `(6.29)` for `b^j_k`. -/
  jet_6_29 :
    let δ'' := S.delta (H.Λ ++ [lam_next])
    let γ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    ∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
      ∀ (α β : Fin n → ℕ),
        ‖wirt α β ((rescaledFieldOf H.Λ lam_next γ (H.DReal γ) H.L j).coeff k) 0‖ ≤
          K' (midxAbs α + midxAbs β) *
            Real.rpow (δ'' / γ)
              (1 / tildeWeightOf H.Λ lam_next k -
                1 / tildeWeightOf H.Λ lam_next j -
                listWt (H.Λ ++ [lam_next]) (α + β))

/-- Item `(6.5)` of `c87:aux:W7b-interface-W7a` (`c87:prop:6.5`,
`c87:aux:W7a-dilation-equivariance`): there is a package sequence `K65 n T B` depending only on
`(n, T, B)` (independent of `c_{3.4}`, `V`, and `δ₀`) such that whenever `H : Sec5Standing S B p v`
satisfies `S.δ₀ ≤ H.deltaSix` and `(i₀, hi_succ)` is a Proposition 5.3 crossing index, the rescaled
system `ℬ'_v` on `P_1` satisfies `Prop65RescaledConcl` with `K' = K65 n S.T B`. -/
def StmtW7aProp65 : Prop :=
  ∃ K65 : ℕ → ℕ → BoundDatum → ℕ → ℝ,
    (∀ n T B, IsPackageSeq (K65 n T B)) ∧
    ∀ ⦃n : ℕ⦄ (S : StandingData n) (B : BoundDatum) (p v : ℕ) (H : Sec5Standing S B p v)
      (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
      S.δ₀ ≤ H.deltaSix →
      IsProp53Crossing H i₀ hi_succ →
      Prop65RescaledConcl H (H.candLam i₀) (H.candLam ⟨i₀.val + 1, hi_succ⟩) (K65 n S.T B)

/-- Item `(3.4)` of `c87:aux:W7b-interface-W7a` (`c87:thm:3.4` in uniform ball form
`c87:aux:W6-thm34-uniform`): for any local Levi-pseudoconvex defining setting with `D_q(z₀) < ∞`
and any normalization constants `C ≥ 1`, `c₀ ∈ (0, 1]`, there exist an open ball
`V = Metric.ball z₀ rad ⊆ U₀` (`rad > 0`) and `c_{3.4} > 0` such that every boundary point
`ζ ∈ V ∩ bΩ`, radius `σ ∈ (0, 1]`, and holomorphic `q`-manifold `g : B(0, σ) → U₀` through `ζ` in
class `(C, c₀)` satisfies `sup_{|u| < σ} |r(g(u))| ≥ c_{3.4} σ^{T₀}` (stated in `ℝ≥0∞` supremum
form matching `Catlin.C87.W6.thm34Uniform` so no boundedness of `r` on open `U₀` is assumed). -/
def StmtW6Thm34Uniform : Prop :=
  ∀ ⦃n q : ℕ⦄ {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ},
    W6.setting n q Ω U₀ z₀ r →
    W6.IsLeviPseudoconvexNear r z₀ →
    Dq r z₀ q < ⊤ →
    ∀ {C c₀ : ℝ}, 1 ≤ C → c₀ ∈ Set.Ioc (0 : ℝ) 1 →
    ∃ (rad c34 : ℝ), 0 < rad ∧ 0 < c34 ∧
      Metric.ball z₀ rad ⊆ U₀ ∧
      ∀ {ζ : Cn n}, ζ ∈ Metric.ball z₀ rad ∩ frontier Ω →
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {g : Cn q → Cn n},
        DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ) →
        Set.MapsTo g (Metric.ball (0 : Cn q) σ) U₀ →
        g 0 = ζ →
        (∀ u ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g u‖ ≤ C) →
        (∃ idx : Fin q → Fin n, StrictMono idx ∧ c₀ ≤ ‖holJacMinor g 0 idx‖) →
        ENNReal.ofReal (c34 * σ ^ (W7a.T0 r z₀ q)) ≤
          ⨆ u ∈ Metric.ball (0 : Cn q) σ, ENNReal.ofReal |r (g u)|

/-- Direct bridge from the statement of `Catlin.C87.W6.thm34Uniform` (`c87:aux:W6-thm34-uniform`)
to `StmtW6Thm34Uniform` (`(W6.TNotation.ofDq r z₀ q).T₀ = W7a.T0 r z₀ q` holds by `rfl`). -/
theorem stmtW6Thm34Uniform_of_w6
    (h34 :
      ∀ {n q : ℕ} {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ},
        W6.setting n q Ω U₀ z₀ r →
        W6.IsLeviPseudoconvexNear r z₀ →
        Dq r z₀ q < ⊤ →
        ∀ {C c₀ : ℝ}, 1 ≤ C → c₀ ∈ Set.Ioc (0 : ℝ) 1 →
        let T₀ : ℕ := (W6.TNotation.ofDq r z₀ q).T₀
        ∃ (ρ_V c_34 : ℝ),
          0 < ρ_V ∧ 0 < c_34 ∧
          let V : Set (Cn n) := Metric.ball z₀ ρ_V
          V ⊆ U₀ ∧
          ∀ ζ ∈ V, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ∀ g : Cn q → Cn n,
            DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ) →
            Set.MapsTo g (Metric.ball (0 : Cn q) σ) U₀ →
            g 0 = ζ →
            (∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ C) →
            (∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖holJacMinor g 0 i‖) →
            ENNReal.ofReal (c_34 * σ ^ T₀) ≤
              ⨆ x ∈ Metric.ball (0 : Cn q) σ, ENNReal.ofReal |r (g x)|) :
    StmtW6Thm34Uniform := by
  intro n q Ω U₀ z₀ r hset hlevi hDq C c₀ hC hc₀
  obtain ⟨rad, c34, hrad, hc34, hsub, hest⟩ := h34 hset hlevi hDq hC hc₀
  refine ⟨rad, c34, hrad, hc34, hsub, ?_⟩
  intro ζ hζ σ hσ g hg_holo hmaps hg0 hdf hmin
  exact hest ζ hζ.1 σ hσ g hg_holo hmaps hg0 hdf hmin

/-! ### 2. Primary convention node `Catlin.C87.W7b.interfaceW7a` (`c87:aux:W7b-interface-W7a`) -/

/-- [c87:aux:W7b-interface-W7a] Bundled external statements `(5.1)`, `(5.3)`, `(6.3)`, `(6.5)`,
and `(3.4)` from Chapters `W6` and `W7a` used across `W7ba`–`W7bc` (Catlin 1987, §§3, 5, 6,
Convention 30.7). -/
structure interfaceW7a : Prop where
  /-- Item `(5.1)`: Lemma 5.1 (`c87:lem:5.1`). -/
  lem51 : StmtW7aLem51
  /-- Item `(5.3)`: Proposition 5.3 and crossing index (`c87:prop:5.3`, `c87:aux:W7a-crossing`). -/
  prop53 : StmtW7aProp53
  /-- Item `(6.3)`: Proposition 6.3 (`c87:prop:6.3`). -/
  prop63 : StmtW7aProp63
  /-- Item `(6.5)`: Proposition 6.5 and `(6.17)` (`c87:prop:6.5`,
  `c87:aux:W7a-dilation-equivariance`). -/
  prop65 : StmtW7aProp65
  /-- Item `(3.4)`: Theorem 3.4 in uniform ball form (`c87:thm:3.4`,
  `c87:aux:W6-thm34-uniform`). -/
  thm34Uniform : StmtW6Thm34Uniform

namespace interfaceW7a

/-- Specialize `(3.4)` directly to `S : standing n` (`c87:aux:W7b-order` Stage 6). -/
theorem thm34_standing (hI : interfaceW7a) {n : ℕ} (S : standing n)
    {C c₀ : ℝ} (hC : 1 ≤ C) (hc₀ : c₀ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (rad c34 : ℝ), 0 < rad ∧ 0 < c34 ∧
      Metric.ball S.z₀ rad ⊆ S.U₀ ∧
      ∀ {ζ : Cn n}, ζ ∈ Metric.ball S.z₀ rad ∩ frontier S.Ω →
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {g : Cn S.q → Cn n},
        IsNormalizedManifold σ g C c₀ →
        Set.MapsTo g (Metric.ball (0 : Cn S.q) σ) S.U₀ →
        g 0 = ζ →
        ENNReal.ofReal (c34 * σ ^ S.T₀) ≤
          ⨆ u ∈ Metric.ball (0 : Cn S.q) σ, ENNReal.ofReal |S.r (g u)| := by
  obtain ⟨rad, c34, hrad, hc34, hsub, hest⟩ :=
    hI.thm34Uniform S.toW6Setting ⟨S.U₀, S.isDefiningOn.isOpen, S.z₀_mem_U₀, S.leviPscOn⟩
      S.Dq_lt_top hC hc₀
  refine ⟨rad, c34, hrad, hc34, hsub, ?_⟩
  intro ζ hζ σ hσ g hnorm hmaps hg0
  exact hest hζ hσ hnorm.holo hmaps hg0 hnorm.fderiv_le hnorm.exists_minor

/-- `BddAbove`-guarded `Real.sSup` specialization of `(3.4)` to `S : standing n` (for compact
polydisc restrictions such as `c87:aux:W7b-tail-disc`). -/
theorem thm34_standing_sSup (hI : interfaceW7a) {n : ℕ} (S : standing n)
    {C c₀ : ℝ} (hC : 1 ≤ C) (hc₀ : c₀ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (rad c34 : ℝ), 0 < rad ∧ 0 < c34 ∧
      Metric.ball S.z₀ rad ⊆ S.U₀ ∧
      ∀ {ζ : Cn n}, ζ ∈ Metric.ball S.z₀ rad ∩ frontier S.Ω →
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {g : Cn S.q → Cn n},
        IsNormalizedManifold σ g C c₀ →
        Set.MapsTo g (Metric.ball (0 : Cn S.q) σ) S.U₀ →
        g 0 = ζ →
        BddAbove ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ) →
        c34 * σ ^ S.T₀ ≤ sSup ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ) := by
  obtain ⟨rad, c34, hrad, hc34, hsub, hest⟩ := hI.thm34_standing S hC hc₀
  refine ⟨rad, c34, hrad, hc34, hsub, ?_⟩
  intro ζ hζ σ hσ g hnorm hmaps hg0 hbdd
  let img := (fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ
  have h0_mem : (0 : Cn S.q) ∈ Metric.ball (0 : Cn S.q) σ := Metric.mem_ball_self hσ.1
  have hsup_nn : 0 ≤ sSup img :=
    (abs_nonneg (S.r (g 0))).trans (le_csSup hbdd ⟨0, h0_mem, rfl⟩)
  have hiSup_le : (⨆ u ∈ Metric.ball (0 : Cn S.q) σ, ENNReal.ofReal |S.r (g u)|) ≤
      ENNReal.ofReal (sSup img) :=
    iSup₂_le fun u hu => ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨u, hu, rfl⟩)
  exact (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp ((hest hζ hσ hnorm hmaps hg0).trans hiSup_le)

/-- Specialize `(5.3)` directly to any `def41Reading` system on `P_R` (`R ∈ [1, 2]`) with
`v ≤ n - q` and `S.δ₀ ≤ B.deltaFiveOne n S.q S.T`. -/
theorem prop53_def41Reading (hI : interfaceW7a) {n : ℕ} {R : ℝ} {S : StandingData n}
    {B : BoundDatum} {p v : ℕ} (sys : def41Reading R S B p v) (hv : v ≤ n - S.q)
    (hδ₀ : S.δ₀ ≤ B.deltaFiveOne n S.q S.T) :
    ∃ (i₀ : Fin (sys.toSec5Standing hv).candCount)
      (hi_succ : i₀.val + 1 < (sys.toSec5Standing hv).candCount),
      IsProp53Crossing (sys.toSec5Standing hv) i₀ hi_succ :=
  hI.prop53 S B p v (sys.toSec5Standing hv) hδ₀

/-- Under `S.δ₀ ≤ S.deltaSix B`, `(5.1)`'s threshold `S.δ₀ ≤ H.deltaFiveOne` holds automatically
(`DeltaSix.deltaSix_le_deltaFiveOne`), yielding both `(5.3)` and `(6.5)` at once. -/
theorem prop53_and_prop65 (hI : interfaceW7a) {n : ℕ} {S : StandingData n} {B : BoundDatum}
    {p v : ℕ} (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaSix) :
    ∃ (K' : ℕ → ℝ) (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
      IsPackageSeq K' ∧
      IsProp53Crossing H i₀ hi_succ ∧
      Prop65RescaledConcl H (H.candLam i₀) (H.candLam ⟨i₀.val + 1, hi_succ⟩) K' := by
  have hδ51 : S.δ₀ ≤ H.deltaFiveOne :=
    hδ₀.trans (deltaSix_le_deltaFiveOne n S.q S.T B)
  obtain ⟨i₀, hi_succ, hcross⟩ := hI.prop53 S B p v H hδ51
  obtain ⟨K65, hK65_seq, hK65_apply⟩ := hI.prop65
  exact ⟨K65 n S.T B, i₀, hi_succ, hK65_seq n S.T B, hcross,
    hK65_apply S B p v H i₀ hi_succ hδ₀ hcross⟩

end interfaceW7a

end Catlin.C87.W7b
