import Catlin.C87.W7ba.InterfaceW7a
import Catlin.C87.W7ba.RescaledClass
import Catlin.C87.W7ba.Lem71
import Catlin.C87.W7ba.PscRecord
import Catlin.C87.W7ba.DeltaMonotone
import Catlin.C87.W7a3.Prop65

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem list_getLast_eq_getLastD (l : _root_.List ℝ) (hl : l ≠ []) (d : ℝ) :
    l.getLast hl = l.getLastD d := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => exact ih (_root_.List.cons_ne_nil b u)

private theorem inv_tildeWeightOf_eq_listRecip {n : ℕ} (Λ : _root_.List ℝ) (lam : ℝ)
    (j : Fin n) :
    1 / tildeWeightOf Λ lam j = listRecip n (Λ ++ [lam]) j := by
  rw [← tildeLambdaVec_append_eq_tildeWeightOf Λ lam,
    one_div_tildeLambdaVec_eq_listRecip (by simp)]

private theorem rescaledFnOf_eq_of_lt {n : ℕ} (Λ : _root_.List ℝ) (lam γ Dγ : ℝ)
    (rSys : Fin n → Cn n → ℝ) {i : Fin n} (hi : i.val < Λ.length) :
    rescaledFnOf Λ lam γ Dγ rSys i =
      fun w => Real.rpow γ (-listRecip n Λ i) * rSys i (phiMapOf Λ γ Dγ w) := by
  funext w
  simp only [rescaledFnOf, tildeWeightOf, hi, ↓reduceDIte, listRecip_of_lt Λ hi, one_div]

private theorem rescaledFieldOf_eq_of_lt {n : ℕ} (Λ : _root_.List ℝ) (lam γ Dγ : ℝ)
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

private theorem realize_rescaledFieldOf_eq {n : ℕ} (Λ : _root_.List ℝ) (lam γ Dγ : ℝ)
    (L : Fin n → VField n) (he : ∀ k : Fin n, 0 < scaleVec n Λ γ Dγ k)
    (u : C84.Word n) (hu : ∀ x ∈ u, x.1.val < Λ.length) :
    C84.Word.realize (rescaledFieldOf Λ lam γ Dγ L) u =
      C84.Word.realize (fun j =>
        VField.ofCoeff fun k w =>
          ((Real.rpow γ (listRecip n Λ j) * (scaleVec n Λ γ Dγ k)⁻¹ : ℝ) : ℂ) *
            (L j).coeff k (phiMapOf Λ γ Dγ w)) u := by
  unfold C84.Word.realize
  refine _root_.List.map_congr_left fun x hx => ?_
  rw [rescaledFieldOf_eq_of_lt Λ lam γ Dγ L he (hu x hx)]

private theorem isProp53Crossing_of_prop53 {n : ℕ} {S : StandingData n} {B : BoundDatum}
    {p v : ℕ} (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne) :
    ∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
      IsProp53Crossing H i₀ hi_succ := by
  obtain ⟨i₀, hi_succ, hi₀_least, step1, step2, _, αBar, βBar,
      ⟨hF_mem, _, _, hDσ⟩, ⟨hσ_bounds, _, _⟩⟩ := Prop53 H hδ₀
  refine ⟨i₀, hi_succ, ?_⟩
  have h1 : ∀ j ∈ H.candMinSet ⟨i₀.val + 1, hi_succ⟩, j.val < i₀.val + 1 := by
    obtain ⟨hi', h'⟩ := hi₀_least.1
    exact h'
  have h2 : ∀ (i : Fin H.candCount) (hi : i.val + 1 < H.candCount),
      (∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1) → i₀ ≤ i :=
    fun i hi hji => hi₀_least.2 ⟨hi, hji⟩
  have hΛ_succ_GammaT : H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩] ∈ GammaT n S.q S.T :=
    subset_GammaT n S.q S.T step1.2.2.2.1
  have hgetLast : H.Λ.getLast (ne_nil_of_mem_GammaPrime H.cl_i_mem) ≤ H.candLam i₀ := by
    rw [list_getLast_eq_getLastD H.Λ (ne_nil_of_mem_GammaPrime H.cl_i_mem) 1]
    exact (le_max_right (2 : ℝ) _).trans step1.1
  have hlam_le_T0v : H.candLam i₀ ≤ (S.T₀ + v : ℝ) := by
    exact_mod_cast step1.2.1
  have hlam_lt : H.candLam i₀ < H.candLam ⟨i₀.val + 1, hi_succ⟩ :=
    candidateLam_strictMono S.T H.Λ (Fin.lt_def.mpr (Nat.lt_succ_self i₀.val))
  have hlam_succ_le_T : H.candLam ⟨i₀.val + 1, hi_succ⟩ ≤ (S.T : ℝ) := by
    have hmem := step1.2.2.2.1
    have hlen1 : 1 ≤ H.Λ.length := H.cl_i_mem.1
    have hidx : H.Λ.length < (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]).length := by simp
    have hbd := (hmem.2.2.2.1 H.Λ.length hidx hlen1).2
    simpa using hbd
  have hδ_le : S.delta (H.Λ ++ [H.candLam i₀]) ≤
      S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]) :=
    step2.2.1.trans step2.2.2.1.le
  refine ⟨h1, h2, step1.2.2.1, hΛ_succ_GammaT, hgetLast, step1.1, hlam_le_T0v,
    hlam_lt, hlam_succ_le_T, αBar, βBar, hF_mem,
    (hσ_bounds _ ⟨le_rfl, hδ_le⟩).2.2.2, fun σ hσ => ?_⟩
  exact ⟨(hDσ σ hσ).2.2, (hσ_bounds σ hσ).1, (hσ_bounds σ hσ).2.1, (hσ_bounds σ hσ).2.2.1⟩

private theorem prop65RescaledConcl_of_prop65
    {K64 : ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ}
    {K65 : ℕ → ℕ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ}
    (hProp65 :
      ∀ ⦃n : ℕ⦄ {S : StandingData n} {B : BoundDatum} {p v : ℕ}
        (H : Sec5Standing S B p v),
        S.δ₀ ≤ H.deltaSix →
        ∀ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
          IsLeast
            {i : Fin H.candCount |
              ∃ hi : i.val + 1 < H.candCount,
                ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1}
            i₀ →
          let lam_star : ℝ := H.candLam i₀
          let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
          let Λ_next : _root_.List ℝ := H.Λ ++ [lam_star]
          let δ'' : ℝ := S.delta Λ_next
          let δ' : ℝ := S.delta (H.Λ ++ [lam_succ])
          ∀ (αBar βBar : Fin n → ℕ),
            (αBar, βBar) ∈ H.Fset lam_star →
            (∀ σ ∈ Set.Icc δ'' δ',
              H.DReal σ =
                Real.rpow σ (1 / lam_star) *
                  Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ)))) →
            ∀ {R : ℝ}, 1 ≤ R → R * Real.rpow S.δ₀ (1 / (S.T : ℝ)) < 1 →
              let γ : ℝ := δ' ^ (S.T ^ (n - 1))
              let e : Fin n → ℝ := scaleVec n H.Λ γ (H.DReal γ)
              let Φ : Cn n → Cn n := fun w => Cn.mk fun k => (e k : ℂ) * w k
              let s : Fin n → Cn n → ℝ := fun i w =>
                Real.rpow γ (-listRecip n H.Λ i) * H.rSys i (Φ w)
              let L' : Fin n → VField n := fun i =>
                VField.ofCoeff fun k w =>
                  ((Real.rpow γ (listRecip n H.Λ i) * (e k)⁻¹ : ℝ) : ℂ) *
                    (H.L i).coeff k (Φ w)
              let W : (Fin n → ℕ) → ℝ := fun ν => H.a ν + (H.b ν : ℝ) / lam_star
              let K'_seq : ℕ → ℝ := K65 n S.T R B.c_viii B.C_x B.C
              let C' : ℕ → ℝ := fun k => K'_seq k + (n : ℝ) * R ^ 2 + 2 * R + 2
              (δ'' ≤ γ ∧
                γ ≤ δ' ∧
                Set.MapsTo Φ (polydiscR n R) (unitPolydisc n) ∧
                (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  ContDiffOn ℝ ∞ (s i) (polydiscR n R)) ∧
                (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
                  ContDiffOn ℝ ∞ ((L' i).coeff k) (polydiscR n R))) ∧
              (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                ∀ α β : Fin n → ℕ,
                  ‖wirt α β (cplx (s i)) 0‖ ≤
                    K64 n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
                      Real.rpow (δ'' / γ) (listRecip n H.Λ i - W (α + β))) ∧
              (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
                ∀ α β : Fin n → ℕ,
                  ‖wirt α β ((L' i).coeff k) 0‖ ≤
                    K64 n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
                      Real.rpow (δ'' / γ)
                        (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β))) ∧
              ((∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β (cplx (s i)) w‖ ≤ K'_seq (midxAbs α + midxAbs β)) ∧
                (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
                  ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β ((L' i).coeff k) w‖ ≤ K'_seq (midxAbs α + midxAbs β))) ∧
              ((H.Λ.length = v ∧
                  H.Λ ∈ GammaPrime n S.q S.T ∧
                  ∀ (i : ℕ) (hi : i < H.Λ.length), 1 ≤ i → i ≤ p → H.Λ[i]'hi = 2) ∧
                (∃ R₁' : Cn n → ℝ,
                  ContDiffOn ℝ ∞ R₁' (polydiscR n R) ∧
                  R₁' 0 = 0 ∧
                  fderiv ℝ R₁' 0 = 0 ∧
                  (∀ w ∈ polydiscR n R,
                    s ⟨0, S.n_pos⟩ w =
                      2 * (w ⟨0, S.n_pos⟩).re +
                        (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) +
                        R₁' w) ∧
                  (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
                    wirt α 0 (cplx R₁') 0 = 0) ∧
                  (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
                    dz j (dzbar j (cplx R₁')) 0 = 0) ∧
                  (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
                    midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
                    wirt α 0 (dzbar j (cplx R₁')) 0 = 0) ∧
                  (∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β (cplx R₁') w‖ ≤ C' (midxAbs α + midxAbs β))) ∧
                (∃ Rk' : Fin n → Cn n → ℝ,
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    ContDiffOn ℝ ∞ (Rk' k) (polydiscR n R)) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ polydiscR n R,
                    s k w = 2 * (w k).re + Rk' k w) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
                      (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk' k)) 0 = 0) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    dz k (cplx (Rk' k)) 0 = 0) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                      ‖wirt α β (cplx (Rk' k)) w‖ ≤ C' (midxAbs α + midxAbs β))) ∧
                (∀ (k i : Fin n), 1 ≤ k.val → k.val < v →
                  ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β ((L' k).coeff i) w‖ ≤ C' (midxAbs α + midxAbs β)) ∧
                ((∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ w ∈ polydiscR n R,
                    B.c_viii ≤
                      (CVField.ddbar (cplx (s ⟨0, S.n_pos⟩))
                        (CVField.ofHol (L' k)) (CVField.ofBar (L' k)) w).re ∧
                    (CVField.ddbar (cplx (s ⟨0, S.n_pos⟩))
                      (CVField.ofHol (L' k)) (CVField.ofBar (L' k)) w).re ≤ B.C_viii) ∧
                  (∀ w ∈ polydiscR n R,
                    B.c_viii ≤ ‖(leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w).det‖ ∧
                    ‖(leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w).det‖ ≤ B.C_viii)) ∧
                ((∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
                    (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
                    ∀ w ∈ polydiscR n R, (L' i).apply (cplx (s k)) w = 0) ∧
                  (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
                    ∀ w ∈ polydiscR n R,
                      CVField.ddbar (cplx (s ⟨0, S.n_pos⟩))
                        (CVField.ofHol (L' i)) (CVField.ofBar (L' j)) w = 0)) ∧
                ((∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (H.w k).length) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    (H.w k).IsRangeWord (p + 1) k.val) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (H.w k).IsOrdered) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    1 ≤ (H.w k).countIdx k ∧
                    (∑ μ : Fin n,
                      if p + 1 ≤ μ.val ∧ μ ≤ k then
                        ((H.w k).countIdx μ : ℝ) / H.Λ.getD μ.val 0
                      else 0) = 1) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    B.c_xi ≤
                      ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                        (C84.Word.realize L' (H.w k)) 0‖ ∧
                    ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                      (C84.Word.realize L' (H.w k)) 0‖ ≤ B.C_xi) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ polydiscR n R,
                    s k w =
                      C84.realPartChoice (H.useIm k)
                        (C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                          (C84.Word.realize L' (H.w k).tail) w)))) ∧
              ‖wirt αBar βBar (cplx (s ⟨0, S.n_pos⟩)) 0‖ = 1)
    {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaSix)
    {i₀ : Fin H.candCount} {hi_succ : i₀.val + 1 < H.candCount}
    (hcross : IsProp53Crossing H i₀ hi_succ)
    {K' : ℕ → ℝ}
    (hK64 : ∀ m : ℕ, K64 n S.T B.c_viii B.C_x B.C m ≤ K' m)
    (hK65 : ∀ m : ℕ, K65 n S.T 1 B.c_viii B.C_x B.C m + (n : ℝ) + 4 ≤ K' m)
    (hcviii : (K' 0)⁻¹ ≤ B.c_viii ∧ B.C_viii ≤ K' 0)
    (hcxi : (K' 0)⁻¹ ≤ B.c_xi ∧ B.C_xi ≤ K' 0) :
    Prop65RescaledConcl H (H.candLam i₀) (H.candLam ⟨i₀.val + 1, hi_succ⟩) K' := by
  let lam_next : ℝ := H.candLam i₀
  let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
  let δ'' : ℝ := S.delta (H.Λ ++ [lam_next])
  let δ' : ℝ := S.delta (H.Λ ++ [lam_succ])
  let γ : ℝ := δ' ^ (S.T ^ (n - 1))
  let Dγ : ℝ := H.DReal γ
  let e : Fin n → ℝ := scaleVec n H.Λ γ Dγ
  let Φ : Cn n → Cn n := fun w => Cn.mk fun k => (e k : ℂ) * w k
  let s : Fin n → Cn n → ℝ := fun i w =>
    Real.rpow γ (-listRecip n H.Λ i) * H.rSys i (Φ w)
  let L' : Fin n → VField n := fun i =>
    VField.ofCoeff fun k w =>
      ((Real.rpow γ (listRecip n H.Λ i) * (e k)⁻¹ : ℝ) : ℂ) * (H.L i).coeff k (Φ w)
  have hi₀_least :
      IsLeast
        {i : Fin H.candCount |
          ∃ hi : i.val + 1 < H.candCount,
            ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1}
        i₀ :=
    ⟨⟨hi_succ, hcross.1⟩, fun i ⟨hi, hji⟩ => hcross.2.1 i hi hji⟩
  obtain ⟨αBar, βBar, hF_mem, _, hσ_eqs⟩ := hcross.2.2.2.2.2.2.2.2.2
  have hDReal_eq :
      ∀ σ ∈ Set.Icc δ'' δ',
        H.DReal σ =
          Real.rpow σ (1 / lam_next) *
            Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ))) :=
    fun σ hσ => (hσ_eqs σ hσ).1
  have hRδ : 1 * Real.rpow S.δ₀ (1 / (S.T : ℝ)) < 1 := by
    rw [one_mul]
    exact Real.rpow_lt_one S.δ₀_pos.le S.δ₀_lt_one
      (one_div_pos.mpr (by exact_mod_cast S.one_le_T))
  obtain ⟨hstep1, hjet_s, hjet_b, hbd, ⟨_, hR1_ex, hRk_ex, _, hviii, hix, hxi_xii⟩, _⟩ :=
    hProp65 H hδ₀ i₀ hi_succ hi₀_least αBar βBar hF_mem hDReal_eq (R := 1) le_rfl hRδ
  have hδ'_pos : 0 < δ' := S.delta_pos _
  have hγ_pos : 0 < γ := pow_pos hδ'_pos _
  have hγ_mem : γ ∈ Set.Icc δ'' δ' := ⟨hstep1.1, hstep1.2.1⟩
  have hDγ_bounds := hσ_eqs γ hγ_mem
  have hDγ_pos : 0 < Dγ :=
    lt_of_lt_of_le (mul_pos H.mT_pos (Real.rpow_pos_of_pos hγ_pos _)) hDγ_bounds.2.1
  have he_pos : ∀ k : Fin n, 0 < e k :=
    scaleVec_pos (fun i hi => entry_pos_of_mem_GammaPrime H.cl_i_mem i hi) hγ_pos hDγ_pos
  have hs_eq : ∀ i : Fin n, i.val < H.Λ.length →
      rescaledFnOf H.Λ lam_next γ Dγ H.rSys i = s i :=
    fun i hi => rescaledFnOf_eq_of_lt H.Λ lam_next γ Dγ H.rSys hi
  have hL'_eq : ∀ j : Fin n, j.val < H.Λ.length →
      rescaledFieldOf H.Λ lam_next γ Dγ H.L j = L' j :=
    fun j hj => rescaledFieldOf_eq_of_lt H.Λ lam_next γ Dγ H.L he_pos hj
  have h0_len : (⟨0, S.n_pos⟩ : Fin n).val < H.Λ.length := by
    rw [H.cl_i_len]
    exact H.one_le_v
  have hs0_eq : rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩ = s ⟨0, S.n_pos⟩ :=
    hs_eq ⟨0, S.n_pos⟩ h0_len
  have hC'_le : ∀ m : ℕ,
      K65 n S.T 1 B.c_viii B.C_x B.C m + (n : ℝ) * 1 ^ 2 + 2 * 1 + 2 ≤ K' m := by
    intro m
    have hm := hK65 m
    linarith
  have hK65_le : ∀ m : ℕ, K65 n S.T 1 B.c_viii B.C_x B.C m ≤ K' m := by
    intro m
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [hK65 m]
  have hW_eq : ∀ ν : Fin n → ℕ,
      H.a ν + (H.b ν : ℝ) / lam_next = listWt (H.Λ ++ [lam_next]) ν := by
    intro ν
    rw [listWt_append_singleton, H.cl_i_len]
    rfl
  refine
    { γ_mem := hγ_mem
      Dγ_bounds := ⟨hDγ_bounds.2.1, hDγ_bounds.2.2.1, hDγ_bounds.2.2.2⟩
      smooth_s1 := by
        change ContDiffOn ℝ ∞ (rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩) (unitPolydisc n)
        rw [hs0_eq, unitPolydisc_eq_polydiscR_one]
        exact hstep1.2.2.2.1 ⟨0, S.n_pos⟩ (Or.inl rfl)
      smooth_sk := fun k hk1 hkv => by
        change ContDiffOn ℝ ∞ (rescaledFnOf H.Λ lam_next γ Dγ H.rSys k) (unitPolydisc n)
        rw [hs_eq k (by rw [H.cl_i_len]; exact hkv), unitPolydisc_eq_polydiscR_one]
        exact hstep1.2.2.2.1 k (Or.inr ⟨hk1, hkv⟩)
      smooth_L := fun j hj1 hjv => by
        change ContDiffOn ℝ ∞ (rescaledFieldOf H.Λ lam_next γ Dγ H.L j) (unitPolydisc n)
        rw [hL'_eq j (by rw [H.cl_i_len]; exact hjv), unitPolydisc_eq_polydiscR_one,
          VField.contDiffOn_iff_coeff]
        intro k
        exact hstep1.2.2.2.2 j k hj1 hjv
      bound_s := fun i hi α β w hw => by
        change ‖wirt α β (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys i)) w‖ ≤
          K' (midxAbs α + midxAbs β)
        have hi_len : i.val < H.Λ.length := by
          rw [H.cl_i_len]
          rcases hi with h0 | ⟨_, hlt⟩
          · rw [h0]; exact H.one_le_v
          · exact hlt
        rw [hs_eq i hi_len]
        exact (hbd.1 i hi α β w hw).trans (hK65_le _)
      bound_b := fun j k hj1 hjv α β w hw => by
        change ‖wirt α β ((rescaledFieldOf H.Λ lam_next γ Dγ H.L j).coeff k) w‖ ≤
          K' (midxAbs α + midxAbs β)
        rw [hL'_eq j (by rw [H.cl_i_len]; exact hjv)]
        exact (hbd.2 j k hj1 hjv α β w hw).trans (hK65_le _)
      exists_R1 := by
        obtain ⟨R₁', hsm, hz, hdz, heq, hva, hvb, hvc, hvd⟩ := hR1_ex
        refine ⟨R₁', hsm, hz, hdz, ?_, hva, hvb, hvc, fun α β w hw => (hvd α β w hw).trans (hC'_le _)⟩
        intro w hw
        change rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩ w =
          2 * (w ⟨0, S.n_pos⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁' w
        rw [hs0_eq]
        exact heq w hw
      exists_Rk := by
        obtain ⟨Rk', hsm, heq, hvia, hvib, hvic⟩ := hRk_ex
        refine ⟨Rk', hsm, ?_, hvia, hvib, fun k hk1 hkv α β w hw =>
          (hvic k hk1 hkv α β w hw).trans (hC'_le _)⟩
        intro k hk1 hkv w hw
        change rescaledFnOf H.Λ lam_next γ Dγ H.rSys k w = 2 * (w k).re + Rk' k w
        rw [hs_eq k (by rw [H.cl_i_len]; exact hkv)]
        exact heq k hk1 hkv w hw
      cl_viii_levi := fun k hk1 hkp w hw => by
        change (K' 0)⁻¹ ≤
            (CVField.ddbar (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩))
              (CVField.ofHol (rescaledFieldOf H.Λ lam_next γ Dγ H.L k))
              (CVField.ofBar (rescaledFieldOf H.Λ lam_next γ Dγ H.L k)) w).re ∧
          (CVField.ddbar (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩))
            (CVField.ofHol (rescaledFieldOf H.Λ lam_next γ Dγ H.L k))
            (CVField.ofBar (rescaledFieldOf H.Λ lam_next γ Dγ H.L k)) w).re ≤ K' 0
        have hkv : k.val < v := Nat.lt_of_le_of_lt hkp H.hpv
        rw [hs0_eq, hL'_eq k (by rw [H.cl_i_len]; exact hkv)]
        have hlv := hviii.1 k hk1 hkp w hw
        exact ⟨hcviii.1.trans hlv.1, hlv.2.trans hcviii.2⟩
      cl_viii_det := fun w hw => by
        change (K' 0)⁻¹ ≤
            ‖(leviSubmatrix (rescaledFieldOf H.Λ lam_next γ Dγ H.L) p
              H.toApproxBoundarySystem.p_lt_n w).det‖ ∧
          ‖(leviSubmatrix (rescaledFieldOf H.Λ lam_next γ Dγ H.L) p
            H.toApproxBoundarySystem.p_lt_n w).det‖ ≤ K' 0
        have hmat :
            leviSubmatrix (rescaledFieldOf H.Λ lam_next γ Dγ H.L) p H.toApproxBoundarySystem.p_lt_n w =
              leviSubmatrix L' p H.toApproxBoundarySystem.p_lt_n w := by
          ext a b
          have hav : a.val + 1 < v := Nat.lt_of_le_of_lt a.isLt H.hpv
          have hav' : a.val + 1 < n := lt_of_lt_of_le hav H.hvn
          simp only [leviSubmatrix_apply]
          rw [hL'_eq ⟨a.val + 1, hav'⟩ (by simp [H.cl_i_len, hav])]
        rw [hmat]
        have hdt := hviii.2 w hw
        exact ⟨hcviii.1.trans hdt.1, hdt.2.trans hcviii.2⟩
      cl_ix_tang := fun i k hi1 hiv hk hki w hw => by
        change (rescaledFieldOf H.Λ lam_next γ Dγ H.L i).apply
          (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys k)) w = 0
        have hk_len : k.val < H.Λ.length := by
          rw [H.cl_i_len]
          rcases hk with h0 | ⟨_, hlt⟩
          · rw [h0]; exact H.one_le_v
          · exact hlt
        rw [hL'_eq i (by rw [H.cl_i_len]; exact hiv), hs_eq k hk_len]
        exact hix.1 i k hi1 hiv hk hki w hw
      cl_ix_orth := fun i j hj1 hjp hi1 hiv hij w hw => by
        change CVField.ddbar (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩))
          (CVField.ofHol (rescaledFieldOf H.Λ lam_next γ Dγ H.L i))
          (CVField.ofBar (rescaledFieldOf H.Λ lam_next γ Dγ H.L j)) w = 0
        have hjv : j.val < v := Nat.lt_of_le_of_lt hjp H.hpv
        rw [hs0_eq, hL'_eq i (by rw [H.cl_i_len]; exact hiv),
          hL'_eq j (by rw [H.cl_i_len]; exact hjv)]
        exact hix.2 i j hj1 hjp hi1 hiv hij w hw
      cl_xi_delta := fun k hk1 hkv => by
        change (K' 0)⁻¹ ≤
            ‖C84.evalListDdbar (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩))
              (C84.Word.realize (rescaledFieldOf H.Λ lam_next γ Dγ H.L) (H.w k)) 0‖ ∧
          ‖C84.evalListDdbar (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩))
            (C84.Word.realize (rescaledFieldOf H.Λ lam_next γ Dγ H.L) (H.w k)) 0‖ ≤ K' 0
        have hrange : ∀ x ∈ H.w k, x.1.val < H.Λ.length := by
          intro x hx
          have hx_le := ((hxi_xii.2.1 k hk1 hkv).2 x hx).2
          rw [H.cl_i_len]
          exact Nat.lt_of_le_of_lt hx_le hkv
        rw [hs0_eq, realize_rescaledFieldOf_eq H.Λ lam_next γ Dγ H.L he_pos (H.w k) hrange]
        have hamp := hxi_xii.2.2.2.2.1 k hk1 hkv
        exact ⟨hcxi.1.trans hamp.1, hamp.2.trans hcxi.2⟩
      cl_xii := fun k hk1 hkv w hw => by
        change rescaledFnOf H.Λ lam_next γ Dγ H.rSys k w =
          C84.realPartChoice (H.useIm k)
            (C84.evalListDdbar (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys ⟨0, S.n_pos⟩))
              (C84.Word.realize (rescaledFieldOf H.Λ lam_next γ Dγ H.L) (H.w k).tail) w)
        have hrange_tail : ∀ x ∈ (H.w k).tail, x.1.val < H.Λ.length := by
          intro x hx
          have hx_mem : x ∈ H.w k := _root_.List.mem_of_mem_tail hx
          have hx_le := ((hxi_xii.2.1 k hk1 hkv).2 x hx_mem).2
          rw [H.cl_i_len]
          exact Nat.lt_of_le_of_lt hx_le hkv
        rw [hs_eq k (by rw [H.cl_i_len]; exact hkv), hs0_eq,
          realize_rescaledFieldOf_eq H.Λ lam_next γ Dγ H.L he_pos (H.w k).tail hrange_tail]
        exact hxi_xii.2.2.2.2.2 k hk1 hkv w hw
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
        change ‖wirt α β (cplx (rescaledFnOf H.Λ lam_next γ Dγ H.rSys i)) 0‖ ≤
          K' (midxAbs α + midxAbs β) *
            Real.rpow (δ'' / γ)
              (1 / tildeWeightOf H.Λ lam_next i - listWt (H.Λ ++ [lam_next]) (α + β))
        have hi_len : i.val < H.Λ.length := by
          rw [H.cl_i_len]
          rcases hi with h0 | ⟨_, hlt⟩
          · rw [h0]; exact H.one_le_v
          · exact hlt
        have hrec_eq : listRecip n H.Λ i = listRecip n (H.Λ ++ [lam_next]) i := by
          have hi_len' : i.val < (H.Λ ++ [lam_next]).length := by simp; omega
          rw [listRecip_of_lt H.Λ hi_len, listRecip_of_lt (H.Λ ++ [lam_next]) hi_len',
            _root_.List.getElem_append_left hi_len]
        rw [hs_eq i hi_len, inv_tildeWeightOf_eq_listRecip H.Λ lam_next i, ← hrec_eq]
        have hjt := hjet_s i hi α β
        dsimp only at hjt
        rw [hW_eq (α + β)] at hjt
        have hnn : 0 ≤ Real.rpow (δ'' / γ)
            (listRecip n H.Λ i - listWt (H.Λ ++ [lam_next]) (α + β)) :=
          Real.rpow_nonneg (div_pos (S.delta_pos _) hγ_pos).le _
        exact hjt.trans (mul_le_mul_of_nonneg_right (hK64 _) hnn)
      jet_6_29 := fun j k hj1 hjv α β => by
        change ‖wirt α β ((rescaledFieldOf H.Λ lam_next γ Dγ H.L j).coeff k) 0‖ ≤
          K' (midxAbs α + midxAbs β) *
            Real.rpow (δ'' / γ)
              (1 / tildeWeightOf H.Λ lam_next k - 1 / tildeWeightOf H.Λ lam_next j -
                listWt (H.Λ ++ [lam_next]) (α + β))
        have hj_len : j.val < H.Λ.length := by rw [H.cl_i_len]; exact hjv
        have hj_rec : listRecip n H.Λ j = listRecip n (H.Λ ++ [lam_next]) j := by
          have hj_len' : j.val < (H.Λ ++ [lam_next]).length := by simp; omega
          rw [listRecip_of_lt H.Λ hj_len, listRecip_of_lt (H.Λ ++ [lam_next]) hj_len',
            _root_.List.getElem_append_left hj_len]
        rw [hL'_eq j hj_len, inv_tildeWeightOf_eq_listRecip H.Λ lam_next k,
          inv_tildeWeightOf_eq_listRecip H.Λ lam_next j, ← hj_rec]
        have hjt := hjet_b j k hj1 hjv α β
        dsimp only at hjt
        change ‖wirt α β ((L' j).coeff k) 0‖ ≤
          K64 n S.T B.c_viii B.C_x B.C (midxAbs α + midxAbs β) *
            Real.rpow (δ'' / γ)
              (listRecip n (H.Λ ++ [lam_next]) k - listRecip n H.Λ j -
                (H.a (α + β) + (H.b (α + β) : ℝ) / lam_next)) at hjt
        rw [hW_eq (α + β)] at hjt
        have hnn : 0 ≤ Real.rpow (δ'' / γ)
            (listRecip n (H.Λ ++ [lam_next]) k - listRecip n H.Λ j -
              listWt (H.Λ ++ [lam_next]) (α + β)) :=
          Real.rpow_nonneg (div_pos (S.delta_pos _) hγ_pos).le _
        exact hjt.trans (mul_le_mul_of_nonneg_right (hK64 _) hnn) }

private theorem eps_bound_of_crossing {n : ℕ} {S : StandingData n} {B : BoundDatum}
    {p v : ℕ} (H : Sec5Standing S B p v)
    {i₀ : Fin H.candCount} {hi_succ : i₀.val + 1 < H.candCount}
    (hcross : IsProp53Crossing H i₀ hi_succ) :
    let lam_next : ℝ := H.candLam i₀
    let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
    let δ'' : ℝ := S.delta (H.Λ ++ [lam_next])
    let γ : ℝ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    δ'' / γ ≤ Real.rpow δ'' (1 - ((S.T : ℝ) ^ (n + 1))⁻¹) ∧
    Real.rpow δ'' (1 - ((S.T : ℝ) ^ (n + 1))⁻¹) ≤ Real.rpow S.δ₀ (1 / 2) := by
  intro lam_next lam_succ δ'' γ
  let δ' : ℝ := S.delta (H.Λ ++ [lam_succ])
  have hδ''_pos : 0 < δ'' := S.delta_pos _
  have hδ''_le_δ₀ : δ'' ≤ S.δ₀ := S.delta_le_δ₀ _
  have hδ''_lt_one : δ'' < 1 := S.delta_lt_one _
  have hδ'_pos : 0 < δ' := S.delta_pos _
  have hγ_pos : 0 < γ := pow_pos hδ'_pos _
  have hlex : H.Λ ++ [lam_next] < H.Λ ++ [lam_succ] := by
    rw [Catlin.Cited.listLex_append_left_lt_iff]
    exact _root_.List.Lex.rel hcross.2.2.2.2.2.2.2.1
  have hmono_δ : δ'' ≤ δ' ^ (S.T ^ (2 * n)) :=
    ((deltaMonotone S).1 (subset_GammaT n S.q S.T hcross.2.2.1) hcross.2.2.2.1 hlex).1
  have h2n : n - 1 + (n + 1) = 2 * n := by
    have := S.two_le_n
    omega
  have hδ''_le_γpow : δ'' ≤ γ ^ (S.T ^ (n + 1)) := by
    have hpow_eq : δ' ^ (S.T ^ (2 * n)) = γ ^ (S.T ^ (n + 1)) := by
      change δ' ^ (S.T ^ (2 * n)) = (δ' ^ (S.T ^ (n - 1))) ^ (S.T ^ (n + 1))
      rw [← pow_mul, ← pow_add, h2n]
    exact hmono_δ.trans_eq hpow_eq
  let a : ℝ := (S.T : ℝ) ^ (n + 1)
  have hT_ge2 : (2 : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.two_le_T
  have ha_ge2 : (2 : ℝ) ≤ a := by
    have hn1 : 1 ≤ n + 1 := by omega
    have hpow : (2 : ℝ) ^ 1 ≤ (S.T : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) hn1
        _ ≤ (S.T : ℝ) ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hT_ge2 (n + 1)
    simpa [a] using hpow
  have ha_pos : 0 < a := by linarith
  have hrpow_le_γ : Real.rpow δ'' a⁻¹ ≤ γ := by
    have hr := Real.rpow_le_rpow hδ''_pos.le hδ''_le_γpow (inv_nonneg.mpr ha_pos.le)
    rw [← Real.rpow_natCast γ (S.T ^ (n + 1)), ← Real.rpow_mul hγ_pos.le] at hr
    push_cast at hr
    have ha_eq : (S.T : ℝ) ^ (n + 1) * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
    rw [ha_eq, Real.rpow_one] at hr
    exact hr
  have hrpow_pos : 0 < Real.rpow δ'' a⁻¹ := Real.rpow_pos_of_pos hδ''_pos _
  have hstep_eps : δ'' / γ ≤ Real.rpow δ'' (1 - a⁻¹) := by
    have hdiv : δ'' / γ ≤ δ'' / Real.rpow δ'' a⁻¹ :=
      div_le_div_of_nonneg_left hδ''_pos.le hrpow_pos hrpow_le_γ
    have heq : δ'' / Real.rpow δ'' a⁻¹ = Real.rpow δ'' (1 - a⁻¹) := by
      have hrp : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
      simp only [hrp]
      rw [div_eq_mul_inv, ← Real.rpow_neg hδ''_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one δ'']
      rw [← Real.rpow_add hδ''_pos, sub_eq_add_neg]
    exact hdiv.trans_eq heq
  have ha_inv_le : a⁻¹ ≤ 1 / 2 := by
    rw [inv_le_iff_one_le_mul₀ ha_pos]
    linarith
  have hexp_ge : (1 : ℝ) / 2 ≤ 1 - a⁻¹ := by linarith
  have hstep_δ0 : Real.rpow δ'' (1 - a⁻¹) ≤ Real.rpow S.δ₀ (1 / 2) := by
    have h1 : Real.rpow δ'' (1 - a⁻¹) ≤ Real.rpow δ'' (1 / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hδ''_pos hδ''_lt_one.le hexp_ge
    have h2 : Real.rpow δ'' (1 / 2) ≤ Real.rpow S.δ₀ (1 / 2) :=
      Real.rpow_le_rpow hδ''_pos.le hδ''_le_δ₀ (by norm_num)
    exact h1.trans h2
  exact ⟨hstep_eps, hstep_δ0⟩

/-- [c87:aux:W7b-in-class] For any tracked approximate boundary system `ℬ_v` with package `K` and `v ≤ n - q` at `δ₀ ≤ δ_6`, the rescaled system `ℬ'_v` of Proposition 6.5 belongs to `𝒮(v, p, Λ_{v+1}, K', ε)` with `ε = δ'' / γ ≤ δ₀^{1/2}` and `K'` depending only on `(n, T, K)`. -/
theorem inClass (n T : ℕ) (K : ConstPackage) :
    ∃ K' : ℕ → ℝ,
      IsPackageSeq K' ∧
      ∀ {R : ℝ} {S : StandingData n},
        S.T = T →
        ∀ {p v : ℕ} (sys : Tracked R S K p v) (hv : v ≤ n - S.q),
          S.δ₀ ≤ (sys.toSec5Standing hv).deltaSix →
          let H : Sec5Standing S K.B p v := sys.toSec5Standing hv
          (∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
            IsProp53Crossing H i₀ hi_succ) ∧
          ∀ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
            IsProp53Crossing H i₀ hi_succ →
            let lam_next : ℝ := H.candLam i₀
            let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
            let δ'' : ℝ := S.delta (sys.Λ ++ [lam_next])
            let γ : ℝ := (S.delta (sys.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
            let ε : ℝ := δ'' / γ
            Prop65RescaledConcl H lam_next lam_succ K' ∧
            ε ≤ Real.rpow δ'' (1 - ((S.T : ℝ) ^ (n + 1))⁻¹) ∧
            Real.rpow δ'' (1 - ((S.T : ℝ) ^ (n + 1))⁻¹) ≤ Real.rpow S.δ₀ (1 / 2) ∧
            ∃ res : RescaledClass S.T v p (sys.Λ ++ [lam_next]) K' ε,
              res.rSys = rescaledFnOf sys.Λ lam_next γ (H.DReal γ) sys.rSys ∧
              res.L = rescaledFieldOf sys.Λ lam_next γ (H.DReal γ) sys.L ∧
              res.w = sys.w ∧
              res.useIm = sys.useIm := by
  obtain ⟨K64, K65, _, _, _, _, hProp65⟩ := Prop65
  let base0 : ℝ :=
    max 1
      (max (K.B.c_viii)⁻¹
        (max K.B.C_viii
          (max (K.B.c_xi)⁻¹
            (max K.B.C_xi (K.c_piv)⁻¹))))
  let rawK : ℕ → ℝ := fun m =>
    max base0
      (max (K64 n T K.B.c_viii K.B.C_x K.B.C m)
        (K65 n T 1 K.B.c_viii K.B.C_x K.B.C m + (n : ℝ) + 4))
  let K' : ℕ → ℝ := fun m =>
    (Finset.Iic m).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩ rawK
  have hK'_mono : Monotone K' := by
    intro a b hab
    refine Finset.sup'_le _ _ fun m hm => ?_
    exact Finset.le_sup' rawK (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hm).trans hab))
  have hraw_le : ∀ m : ℕ, rawK m ≤ K' m :=
    fun m => Finset.le_sup' rawK (Finset.mem_Iic.mpr le_rfl)
  have hbase0_le : base0 ≤ K' 0 := (le_max_left _ _).trans (hraw_le 0)
  have hK'0 : 1 ≤ K' 0 := (le_max_left _ _).trans hbase0_le
  have hinv_le : ∀ {c : ℝ}, 0 < c → c⁻¹ ≤ base0 → (K' 0)⁻¹ ≤ c := by
    intro c hc hle
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hc) (hle.trans hbase0_le)
  have hcviii : (K' 0)⁻¹ ≤ K.B.c_viii ∧ K.B.C_viii ≤ K' 0 :=
    ⟨hinv_le K.B.c_viii_pos ((le_max_left _ _).trans (le_max_right _ _)),
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hbase0_le⟩
  have hcxi : (K' 0)⁻¹ ≤ K.B.c_xi ∧ K.B.C_xi ≤ K' 0 :=
    ⟨hinv_le K.B.c_xi_pos
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))),
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans
        hbase0_le⟩
  have hcpiv : (K' 0)⁻¹ ≤ K.c_piv :=
    hinv_le K.c_piv_pos
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  refine ⟨K', ⟨hK'_mono, hK'0⟩, ?_⟩
  intro R S hTeq p v sys hv hδ₆
  let H : Sec5Standing S K.B p v := sys.toSec5Standing hv
  have hδ₅₁ : S.δ₀ ≤ H.deltaFiveOne :=
    hδ₆.trans (deltaSix_le_deltaFiveOne n S.q S.T K.B)
  refine ⟨isProp53Crossing_of_prop53 H hδ₅₁, ?_⟩
  intro i₀ hi_succ hcross
  let lam_next : ℝ := H.candLam i₀
  let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
  let δ'' : ℝ := S.delta (sys.Λ ++ [lam_next])
  let δ' : ℝ := S.delta (sys.Λ ++ [lam_succ])
  let γ : ℝ := δ' ^ (S.T ^ (n - 1))
  let ε : ℝ := δ'' / γ
  let sSys : Fin n → Cn n → ℝ := rescaledFnOf sys.Λ lam_next γ (H.DReal γ) sys.rSys
  let L' : Fin n → VField n := rescaledFieldOf sys.Λ lam_next γ (H.DReal γ) sys.L
  -- Step 1: (S1)–(S6), (S8) via Proposition 6.5 with ε = δ'' / γ.
  have step1 : Prop65RescaledConcl H lam_next lam_succ K' := by
    have hK64 : ∀ m : ℕ, K64 n S.T K.B.c_viii K.B.C_x K.B.C m ≤ K' m := by
      intro m
      rw [hTeq]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hraw_le m)
    have hK65 : ∀ m : ℕ, K65 n S.T 1 K.B.c_viii K.B.C_x K.B.C m + (n : ℝ) + 4 ≤ K' m := by
      intro m
      rw [hTeq]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hraw_le m)
    exact prop65RescaledConcl_of_prop65 hProp65 H hδ₆ hcross hK64 hK65 hcviii hcxi
  have hvn : v < n := by
    have hq := S.one_le_q
    have hn := S.two_le_n
    omega
  have h0_lt_len : 0 < sys.Λ.length := by
    rw [sys.cl_i_len]
    exact sys.toApproxBoundarySystem.one_le_v
  have hδ''_pos : 0 < δ'' := S.delta_pos _
  have hδ'_pos : 0 < δ' := S.delta_pos _
  have hγ_pos : 0 < γ := pow_pos hδ'_pos _
  have hγ_mem : γ ∈ Set.Icc δ'' δ' := step1.γ_mem
  have hDγ_pos : 0 < H.DReal γ :=
    lt_of_lt_of_le (mul_pos H.mT_pos (Real.rpow_pos_of_pos hγ_pos _)) step1.Dγ_bounds.1
  have he_pos : ∀ k : Fin n, 0 < scaleVec n sys.Λ γ (H.DReal γ) k :=
    scaleVec_pos (fun i hi => entry_pos_of_mem_GammaPrime sys.cl_i_mem i hi) hγ_pos hDγ_pos
  -- Step 2: s_1(0) = γ⁻¹ r_1(0) = 0 since ψ(0) = z₀' ∈ bΩ.
  have step2 : sSys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0 := by
    have hΦ0 : phiMapOf (n := n) sys.Λ γ (H.DReal γ) 0 = (0 : Cn n) :=
      Cn.ext fun k => by simp [phiMapOf]
    change Real.rpow γ (-(1 / tildeWeightOf sys.Λ lam_next ⟨0, Nat.zero_lt_of_lt hvn⟩)) *
        sys.rSys ⟨0, Nat.zero_lt_of_lt hvn⟩ (phiMapOf sys.Λ γ (H.DReal γ) 0) = 0
    rw [hΦ0]
    have hr0 : sys.rSys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0 := sys.r1_zero_eq_zero
    rw [hr0, mul_zero]
  -- Step 3: (S7): L'_i s_i = γ^{1/λ_i} γ^{-1/λ_i} (L_i r_i) ∘ Φ, so L'_i s_i(0) = L_i r_i(0).
  have step3 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (K' 0)⁻¹ ≤ ‖(L' k).apply (cplx (sSys k)) 0‖ := by
    intro k hk1 hkv
    have hk_len : k.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hkv
    let c : ℝ := Real.rpow γ (listRecip n sys.Λ k)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hγ_pos _
    have hΦ0 : phiMapOf (n := n) sys.Λ γ (H.DReal γ) 0 = (0 : Cn n) :=
      Cn.ext fun m => by simp [phiMapOf]
    have hphi : ∀ z m, phiMapOf sys.Λ γ (H.DReal γ) z m =
        (scaleVec n sys.Λ γ (H.DReal γ) m : ℂ) * z m := fun _ _ => rfl
    let pullLk : VField n :=
      VField.ofCoeff fun m w =>
        (sys.L k).coeff m (phiMapOf sys.Λ γ (H.DReal γ) w) *
          ((scaleVec n sys.Λ γ (H.DReal γ) m : ℂ))⁻¹
    have hL'_eq : L' k = (c : ℂ) • pullLk := by
      rw [show L' k = rescaledFieldOf sys.Λ lam_next γ (H.DReal γ) sys.L k from rfl,
        rescaledFieldOf_eq_of_lt sys.Λ lam_next γ (H.DReal γ) sys.L he_pos hk_len]
      funext w
      apply Cn.ext
      intro m
      change ((c * (scaleVec n sys.Λ γ (H.DReal γ) m)⁻¹ : ℝ) : ℂ) *
          (sys.L k).coeff m (phiMapOf sys.Λ γ (H.DReal γ) w) =
        (c : ℂ) * ((sys.L k).coeff m (phiMapOf sys.Λ γ (H.DReal γ) w) *
          ((scaleVec n sys.Λ γ (H.DReal γ) m : ℂ))⁻¹)
      push_cast
      ring
    have hsk_eq : cplx (sSys k) = fun y => (c⁻¹ : ℂ) * (cplx (sys.rSys k) ∘ phiMapOf sys.Λ γ (H.DReal γ)) y := by
      funext y
      change ((rescaledFnOf sys.Λ lam_next γ (H.DReal γ) sys.rSys k y : ℝ) : ℂ) =
        (c⁻¹ : ℂ) * ((sys.rSys k (phiMapOf sys.Λ γ (H.DReal γ) y) : ℝ) : ℂ)
      have hrp : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
      rw [rescaledFnOf_eq_of_lt sys.Λ lam_next γ (H.DReal γ) sys.rSys hk_len]
      simp only [c, hrp, Real.rpow_neg hγ_pos.le, Complex.ofReal_mul, Complex.ofReal_inv]
    have hL'_apply : (L' k).apply (cplx (sSys k)) 0 = (sys.L k).apply (cplx (sys.rSys k)) 0 := by
      rw [hL'_eq, hsk_eq]
      have hsm : ((c : ℂ) • pullLk).apply
          (fun y => (c⁻¹ : ℂ) * (cplx (sys.rSys k) ∘ phiMapOf sys.Λ γ (H.DReal γ)) y) 0 =
          (c : ℂ) * pullLk.apply
            (fun y => (c⁻¹ : ℂ) * (cplx (sys.rSys k) ∘ phiMapOf sys.Λ γ (H.DReal γ)) y) 0 := by
        simp only [VField.apply_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum]
      rw [hsm, VField.apply_const_mul,
        Catlin.Cited.chainRule_diag_vfield_apply he_pos hphi (sys.L k) (cplx (sys.rSys k)) 0,
        hΦ0, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_mul]
    rw [hL'_apply]
    exact hcpiv.trans (sys.pivots_ge k hk1 hkv)
  -- Step 4: (S9) via Lemma 7.1 (`lem71`).
  obtain ⟨αBar, βBar, hF_mem, _, hσ_eqs⟩ := hcross.2.2.2.2.2.2.2.2.2
  have step4 :
      0 < tailAbs v (αBar + βBar) ∧
      listWt (sys.Λ ++ [lam_next]) (αBar + βBar) = 1 ∧
      (K' 0)⁻¹ ≤ ‖wirt αBar βBar (cplx (sSys ⟨0, Nat.zero_lt_of_lt hvn⟩)) 0‖ := by
    have h71 := lem71 H step1 hF_mem fun σ hσ => (hσ_eqs σ hσ).1
    have hinv1 : (K' 0)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ zero_lt_one hK'0
    exact ⟨h71.1, h71.2.1, hinv1.trans_eq h71.2.2.symm⟩
  -- Step 5: (S10) via `pscRecord` with `G = Φ`, `c = γ`.
  have step5 : LeviPscOn (sSys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n) := by
    let Φ : Cn n → Cn n := phiMapOf sys.Λ γ (H.DReal γ)
    have he_c : ∀ k : Fin n, (scaleVec n sys.Λ γ (H.DReal γ) k : ℂ) ≠ 0 :=
      fun k => Complex.ofReal_ne_zero.mpr (he_pos k).ne'
    have hΦ_holo : DifferentiableOn ℂ Φ (polydiscR n 1) := by
      let eCLE := Catlin.Standard.Holomorphic.diagCLE
        (fun k => (scaleVec n sys.Λ γ (H.DReal γ) k : ℂ)) he_c
      have heq : Φ = (eCLE : Cn n → Cn n) := by
        funext z
        apply Cn.ext
        intro k
        rfl
      rw [heq]
      exact eCLE.differentiable.differentiableOn
    have hΦ_maps : Set.MapsTo Φ (polydiscR n 1) (polydiscR n R) := by
      have hmaps1 : Set.MapsTo Φ (polydiscR n 1) (unitPolydisc n) := by
        obtain ⟨hstep1_65, _⟩ :=
          hProp65 H hδ₆ i₀ hi_succ ⟨⟨hi_succ, hcross.1⟩, fun i ⟨hi, hji⟩ => hcross.2.1 i hi hji⟩
            αBar βBar hF_mem (fun σ hσ => (hσ_eqs σ hσ).1) (R := 1) le_rfl (by
              rw [one_mul]
              exact Real.rpow_lt_one S.δ₀_pos.le S.δ₀_lt_one
                (one_div_pos.mpr (by exact_mod_cast S.one_le_T)))
        exact hstep1_65.2.2.1
      exact hmaps1.mono_right (polydiscR_mono sys.one_le_R)
    have hpsc := pscRecord sys hΦ_holo hΦ_maps hγ_pos
    have hs1_eq : sSys ⟨0, Nat.zero_lt_of_lt hvn⟩ = fun w => γ⁻¹ * sys.r1 (Φ w) := by
      funext w
      have hlam0 : sys.Λ[0]'h0_lt_len = 1 := sys.cl_i_mem.2.2.1 h0_lt_len
      change Real.rpow γ (-(1 / tildeWeightOf sys.Λ lam_next ⟨0, Nat.zero_lt_of_lt hvn⟩)) *
          sys.rSys ⟨0, Nat.zero_lt_of_lt hvn⟩ (Φ w) = γ⁻¹ * sys.r1 (Φ w)
      have htw0 : tildeWeightOf sys.Λ lam_next ⟨0, Nat.zero_lt_of_lt hvn⟩ = 1 := by
        simp [tildeWeightOf, h0_lt_len, hlam0]
      have hrp : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
      rw [htw0, div_one, hrp, Real.rpow_neg_one]
      rfl
    rw [hs1_eq, unitPolydisc_eq_polydiscR_one]
    exact hpsc
  -- Step 6: `δ'' / γ ≤ δ''^{1 - T^{-n-1}} ≤ δ₀^{1/2}`.
  have step6 :
      ε ≤ Real.rpow δ'' (1 - ((S.T : ℝ) ^ (n + 1))⁻¹) ∧
      Real.rpow δ'' (1 - ((S.T : ℝ) ^ (n + 1))⁻¹) ≤ Real.rpow S.δ₀ (1 / 2) :=
    eps_bound_of_crossing H hcross
  have hε_mem : ε ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos hδ''_pos hγ_pos, ?_⟩
    exact (div_le_one hγ_pos).mpr hγ_mem.1
  have hs6_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      1 ≤ (sys.w k).countIdx k ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((sys.w k).countIdx μ : ℝ) / (sys.Λ ++ [lam_next]).getD μ.val 0 else 0) = 1 := by
    intro k hk1 hkv
    refine ⟨(sys.cl_xi_gamma k hk1 hkv).1, ?_⟩
    rw [← (sys.cl_xi_gamma k hk1 hkv).2]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hcond : p + 1 ≤ μ.val ∧ μ ≤ k
    · have hμ_len : μ.val < sys.Λ.length := by
        rw [sys.cl_i_len]
        exact Nat.lt_of_le_of_lt (Fin.le_def.mp hcond.2) hkv
      have hμ_len' : μ.val < (sys.Λ ++ [lam_next]).length := by simp; omega
      simp only [hcond, and_self, ↓reduceIte]
      have h1 : (sys.Λ ++ [lam_next]).getD μ.val 0 = (sys.Λ ++ [lam_next])[μ.val]'hμ_len' := by
        rw [_root_.List.getD_eq_getElem?_getD, _root_.List.getElem?_eq_getElem hμ_len']
        rfl
      have h2 : sys.Λ.getD μ.val 0 = sys.Λ[μ.val]'hμ_len := by
        rw [_root_.List.getD_eq_getElem?_getD, _root_.List.getElem?_eq_getElem hμ_len]
        rfl
      rw [h1, h2, _root_.List.getElem_append_left hμ_len]
    · simp only [hcond, ↓reduceIte]
  have hs8_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ (α β : Fin n → ℕ),
        ‖wirt α β (cplx (sSys i)) 0‖ ≤
          K' (midxAbs α + midxAbs β) *
            Real.rpow ε (listRecip n (sys.Λ ++ [lam_next]) i - listWt (sys.Λ ++ [lam_next]) (α + β)) := by
    intro i hi α β
    have hjt := step1.jet_6_28 i hi α β
    rw [inv_tildeWeightOf_eq_listRecip H.Λ lam_next i] at hjt
    exact hjt
  have hs8_b : ∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
      ∀ (α β : Fin n → ℕ),
        ‖wirt α β ((L' j).coeff k) 0‖ ≤
          K' (midxAbs α + midxAbs β) *
            Real.rpow ε
              (listRecip n (sys.Λ ++ [lam_next]) k - listRecip n (sys.Λ ++ [lam_next]) j -
                listWt (sys.Λ ++ [lam_next]) (α + β)) := by
    intro j k hj1 hjv α β
    have hjt := step1.jet_6_29 j k hj1 hjv α β
    rw [inv_tildeWeightOf_eq_listRecip H.Λ lam_next k,
      inv_tildeWeightOf_eq_listRecip H.Λ lam_next j] at hjt
    exact hjt
  obtain ⟨R₁', hR1_sm, hR1_0, hR1_d0, hR1_eq, hR1_va, hR1_vb, hR1_vc, hR1_vd⟩ := step1.exists_R1
  obtain ⟨Rk', hRk_sm, hRk_eq, hRk_via, hRk_vib, hRk_vic⟩ := step1.exists_Rk
  refine ⟨step1, step6.1, step6.2, ?_⟩
  refine ⟨{
      rSys := sSys
      L := L'
      hpv := sys.hpv
      hvn := hvn
      hΛ_len := by simp [sys.cl_i_len]
      hΛ_mem := GammaPrime_subset_one S.one_le_q hcross.2.2.1
      hΛ_two := fun i hi h1 hp => by
        have hi_len : i < sys.Λ.length := by
          rw [sys.cl_i_len]
          exact Nat.lt_of_le_of_lt hp sys.hpv
        rw [_root_.List.getElem_append_left hi_len]
        exact sys.cl_i_two i hi_len h1 hp
      hK_mono := hK'_mono
      hK0 := hK'0
      hε := hε_mem
      smooth_s1 := step1.smooth_s1
      smooth_si := step1.smooth_sk
      smooth_L := step1.smooth_L
      s1_bound_s := step1.bound_s
      s1_bound_b := step1.bound_b
      s2_zero := step2
      R₁ := R₁'
      s2_smooth := hR1_sm
      s2_R1_zero := hR1_0
      s2_R1_dzero := hR1_d0
      s2_eq := hR1_eq
      s2_va := hR1_va
      s2_vb := hR1_vb
      s2_vc := hR1_vc
      s2_vd := hR1_vd
      Rk := Rk'
      s3_smooth := hRk_sm
      s3_eq := hRk_eq
      s3_via := hRk_via
      s3_vib := hRk_vib
      s3_vic := hRk_vic
      s4_levi := fun k hk1 hkp => (step1.cl_viii_levi k hk1 hkp 0 zero_mem_unitPolydisc).1
      s4_det := (step1.cl_viii_det 0 zero_mem_unitPolydisc).1
      s5_tang := step1.cl_ix_tang
      s5_orth := step1.cl_ix_orth
      w := sys.w
      useIm := sys.useIm
      s6_len := sys.cl_xi_len
      s6_alpha := sys.cl_xi_alpha
      s6_beta := sys.cl_xi_beta
      s6_gamma := hs6_gamma
      s6_amp := fun k hk1 hkv => (step1.cl_xi_delta k hk1 hkv).1
      s6_xii := step1.cl_xii
      s7_piv := step3
      s8_s := hs8_s
      s8_b := hs8_b
      alphaBar := αBar
      betaBar := βBar
      s9_wt := step4.2.1
      s9_tail_pos := step4.1
      s9_amp := step4.2.2
      s10_psc := step5 }, rfl, rfl, rfl, rfl⟩

end Catlin.C87.W7b
