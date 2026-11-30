import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a2.Lem51
import Catlin.C87.W7a2.Prop53
import Catlin.C87.W7a3.DeltaSix
import Catlin.C87.W7a3.Prop63
import Catlin.C87.W7a3.Prop64
import Catlin.C87.W7a3.Prop65

set_option autoImplicit false

open scoped ContDiff ENNReal
open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-dag] For fixed `(n, q, T₀)` with `T = T₀ + n`, bound datum `𝔅`, and `R ≥ 1`, the
threshold `δ_* = min(δ_6(n, q, T, 𝔅), (2R)^(-T))` is positive, and for `0 < δ₀ ≤ δ_*` Lemma 5.1 and
Propositions 5.3, 6.3, 6.4, and 6.5 (at radius `R`) apply to every approximate boundary system `ℬ_v`
(`1 ≤ v ≤ n - q`) with constants depending only on `(n, q, T, 𝔅, R, N)`. -/
theorem constantDag {n q T₀ T : ℕ} (hparams : W7a.T0Params n q T₀ T)
    (B : BoundDatum) {R : ℝ} (hR : 1 ≤ R) :
    let δStar : ℝ := min (deltaSix n q T B) (((2 * R) ^ T)⁻¹)
    0 < δStar ∧
    ∃ (K63 K64 K' : ℕ → ℝ),
      ∀ {δ₀ : ℝ}, δ₀ ∈ Set.Ioc (0 : ℝ) δStar →
        (δ₀ ≤ B.deltaFiveOne n q T ∧
          Real.rpow δ₀ (1 / 2) ≤
            epsSixTwo n T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
              (B.derivBoundMax n 2) ∧
          δ₀ ≤ deltaSix n q T B ∧
          R * Real.rpow δ₀ (1 / (T : ℝ)) < 1) ∧
        ∀ (S : StandingData n),
          S.q = q → S.T₀ = T₀ → S.δ₀ = δ₀ →
          ∀ (p v : ℕ) (sys : ApproxBoundarySystem S B p v) (hv : v ≤ n - S.q),
            let H : Sec5Standing S B p v := Sec5Standing.ofSystem sys hv
            ((∀ ε ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)),
                (∃ α₀ β₀ : Fin n → ℕ,
                  (α₀, β₀) ∈ H.Pset ∧
                  (∀ j : Fin n, j.val < n - S.q → α₀ j = 0 ∧ β₀ j = 0) ∧
                  1 ≤ midxAbs (α₀ + β₀) ∧
                  midxAbs (α₀ + β₀) ≤ S.T₀ + v ∧
                  thetaPair H.Λ H.r1 ε α₀ β₀ ≤
                    contactConst q T * Real.rpow ε (1 / (S.T₀ + v : ℝ))) ∧
                (H.Pset.Finite ∧
                  H.Pset.Nonempty ∧
                  ENNReal.ofReal (H.DReal ε) = H.D ε ∧
                  IsLeast
                    ((fun pair : (Fin n → ℕ) × (Fin n → ℕ) =>
                        thetaPair H.Λ H.r1 ε pair.1 pair.2) '' H.Pset)
                    (H.DReal ε) ∧
                  0 < H.DReal ε ∧
                  H.DReal ε ≤ contactConst q T * Real.rpow ε (1 / (S.T₀ + v : ℝ)) ∧
                  contactConst q T * Real.rpow ε (1 / (S.T₀ + v : ℝ)) ≤
                    Real.rpow ε (1 / (T : ℝ)) ∧
                  Real.rpow ε (1 / (T : ℝ)) ≤ 1) ∧
                ((∀ α β : Fin n → ℕ,
                    (α, β) ∈ H.Pset →
                    thetaPair H.Λ H.r1 ε α β = H.DReal ε →
                    H.tildeLamV ≤ pairWeight H.Λ α β ∧
                      pairWeight H.Λ α β ≤ (S.T₀ + v : ℝ)) ∧
                  B.mScale n T * Real.rpow ε (1 / H.tildeLamV) ≤ H.DReal ε)) ∧
              (H.tildeLamV ≤ (S.T₀ + v : ℝ) ∧ S.T₀ + v < T)) ∧
            (∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
              (∀ j ∈ H.candMinSet ⟨i₀.val + 1, hi_succ⟩, j.val < i₀.val + 1) ∧
              (∀ (i : Fin H.candCount) (hi : i.val + 1 < H.candCount),
                (∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1) → i₀ ≤ i) ∧
              i₀ ∈ H.candMinSet i₀ ∧
              i₀ ∈ H.candMinSet ⟨i₀.val + 1, hi_succ⟩ ∧
              let lam_next : ℝ := H.candLam i₀
              let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
              let Λ_next : _root_.List ℝ := H.Λ ++ [lam_next]
              let Λ'_next : _root_.List ℝ := H.Λ ++ [lam_succ]
              let δ'' : ℝ := S.delta Λ_next
              let δ' : ℝ := S.delta Λ'_next
              (H.tildeLamV ≤ lam_next ∧
                lam_next ≤ (S.T₀ + v : ℝ) ∧
                Λ_next ∈ GammaPrime n S.q S.T ∧
                Λ'_next ∈ GammaPrime n S.q S.T ∧
                Λ_next < Λ'_next ∧
                Λ'_next ≤ seqPlus S.T H.Λ) ∧
              (0 < δ'' ∧
                δ'' ≤ δ' ^ deltaExpBase S.T n ∧
                δ' ^ deltaExpBase S.T n < δ' ∧
                δ' ≤ S.delta (seqPlus S.T H.Λ) ∧
                S.delta H.Λ ≤ δ'' ^ deltaExpBase S.T n) ∧
              (H.D δ' = H.tau lam_next δ' ∧
                H.D δ'' = H.tau lam_next δ'') ∧
              ∃ αBar βBar : Fin n → ℕ,
                ((αBar, βBar) ∈ H.Fset lam_next ∧
                  1 ≤ H.b (αBar + βBar) ∧
                  H.a (αBar + βBar) = 1 - (H.b (αBar + βBar) : ℝ) / lam_next ∧
                  (∀ σ ∈ Set.Icc δ'' δ',
                    H.D σ = H.tau lam_next σ ∧
                    H.D σ =
                      ENNReal.ofReal
                        (Real.rpow σ (1 / lam_next) *
                          Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ)))) ∧
                    H.DReal σ =
                      Real.rpow σ (1 / lam_next) *
                        Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ))))) ∧
                ((∀ σ ∈ Set.Icc δ'' δ',
                    B.mScale n T * Real.rpow σ (1 / lam_next) ≤ H.DReal σ ∧
                    H.DReal σ ≤ Real.rpow σ (1 / (T : ℝ)) ∧
                    Real.rpow σ (1 / (T : ℝ)) ≤ 1 ∧
                    σ ≤ ‖H.c αBar βBar‖) ∧
                  δ' ≤ ‖H.c αBar βBar‖ ∧
                  (∀ γ' ∈ Set.Icc δ'' δ',
                    H.DReal γ' / H.DReal δ'' = Real.rpow (γ' / δ'') (1 / lam_next))) ∧
                (∀ N : ℕ,
                  (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                    ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                      ‖wirt α β (cplx (H.rSys i)) 0‖ ≤
                        K63 N *
                          Real.rpow (S.delta H.Λ)
                            ((listRecip n H.Λ i - listWt H.Λ (α + β)) / 2)) ∧
                  (∀ i j : Fin n, 1 ≤ i.val → i.val < v →
                    ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                      ‖wirt α β ((H.L i).coeff j) 0‖ ≤
                        K63 N *
                          Real.rpow (S.delta H.Λ)
                            ((listRecip n H.Λ j - listRecip n H.Λ i - listWt H.Λ (α + β)) / 2))) ∧
                (∀ N : ℕ,
                  (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                    ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                      ‖wirt α β (cplx (H.rSys i)) 0‖ ≤
                        K64 N *
                          Real.rpow δ'' (listRecip n H.Λ i - H.a (α + β)) *
                          Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ))) ∧
                  (∀ i k : Fin n, 1 ≤ i.val → i.val < v →
                    ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                      ‖wirt α β ((H.L i).coeff k) 0‖ ≤
                        K64 N *
                          scaleVec n H.Λ δ'' (H.DReal δ'') k *
                          Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) *
                          Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)))) ∧
                let γ : ℝ := δ' ^ (S.T ^ (n - 1))
                let e : Fin n → ℝ := scaleVec n H.Λ γ (H.DReal γ)
                let Φ : Cn n → Cn n := fun w => Cn.mk fun k => (e k : ℂ) * w k
                let s : Fin n → Cn n → ℝ := fun i w =>
                  Real.rpow γ (-listRecip n H.Λ i) * H.rSys i (Φ w)
                let L' : Fin n → VField n := fun i =>
                  VField.ofCoeff fun k w =>
                    ((Real.rpow γ (listRecip n H.Λ i) * (e k)⁻¹ : ℝ) : ℂ) *
                      (H.L i).coeff k (Φ w)
                let W : (Fin n → ℕ) → ℝ := fun ν => H.a ν + (H.b ν : ℝ) / lam_next
                let C' : ℕ → ℝ := fun k => K' k + (n : ℝ) * R ^ 2 + 2 * R + 2
                (δ'' ≤ γ ∧
                  γ ≤ δ' ∧
                  Set.MapsTo Φ (polydiscR n R) (unitPolydisc n) ∧
                  (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                    ContDiffOn ℝ ∞ (s i) (polydiscR n R)) ∧
                  (∀ i k : Fin n, 1 ≤ i.val → i.val < v →
                    ContDiffOn ℝ ∞ ((L' i).coeff k) (polydiscR n R))) ∧
                (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  ∀ α β : Fin n → ℕ,
                    ‖wirt α β (cplx (s i)) 0‖ ≤
                      K64 (midxAbs α + midxAbs β) *
                        Real.rpow (δ'' / γ) (listRecip n H.Λ i - W (α + β))) ∧
                (∀ i k : Fin n, 1 ≤ i.val → i.val < v →
                  ∀ α β : Fin n → ℕ,
                    ‖wirt α β ((L' i).coeff k) 0‖ ≤
                      K64 (midxAbs α + midxAbs β) *
                        Real.rpow (δ'' / γ)
                          (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β))) ∧
                ((∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                    ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                      ‖wirt α β (cplx (s i)) w‖ ≤ K' (midxAbs α + midxAbs β)) ∧
                  (∀ i k : Fin n, 1 ≤ i.val → i.val < v →
                    ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                      ‖wirt α β ((L' i).coeff k) w‖ ≤ K' (midxAbs α + midxAbs β))) ∧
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
                  (∃ (w' : Fin n → C84.Word n) (useIm' : Fin n → Bool),
                    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w' k).length) ∧
                    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                      (w' k).IsRangeWord (p + 1) k.val) ∧
                    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (w' k).IsOrdered) ∧
                    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                      1 ≤ (w' k).countIdx k ∧
                      (∑ μ : Fin n,
                        if p + 1 ≤ μ.val ∧ μ ≤ k then
                          ((w' k).countIdx μ : ℝ) / H.Λ.getD μ.val 0
                        else 0) = 1) ∧
                    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                      B.c_xi ≤
                        ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                          (C84.Word.realize L' (w' k)) 0‖ ∧
                      ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                        (C84.Word.realize L' (w' k)) 0‖ ≤ B.C_xi) ∧
                    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ polydiscR n R,
                      s k w =
                        C84.realPartChoice (useIm' k)
                          (C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                            (C84.Word.realize L' (w' k).tail) w)))) ∧
                ‖wirt αBar βBar (cplx (s ⟨0, S.n_pos⟩)) 0‖ = 1) := by
  intro δStar
  -- Step 1: Positivity of `δStar = min(δ₆(n, q, T, 𝔅), (2R)^(-T))`.
  have step1 : 0 < δStar := by
    have hδ6_pos : 0 < deltaSix n q T B :=
      deltaSix_pos hparams.one_le_n hparams.one_le_q hparams.one_le_T B
    have h2R_pos : 0 < 2 * R := by linarith
    exact lt_min hδ6_pos (inv_pos.mpr (pow_pos h2R_pos T))
  obtain ⟨K63_fn, -, -, hProp63⟩ := Prop63
  obtain ⟨K64_1_fn, -, -, hProp64⟩ := Prop64
  obtain ⟨K64_2_fn, K'_fn, -, -, -, -, hProp65⟩ := Prop65
  let K63 : ℕ → ℝ := K63_fn n T B.c_viii B.C_x B.C
  let K64 : ℕ → ℝ := fun N =>
    max (K64_1_fn n T B.c_viii B.C_x B.C N) (K64_2_fn n T B.c_viii B.C_x B.C N)
  let K' : ℕ → ℝ := K'_fn n T R B.c_viii B.C_x B.C
  refine ⟨step1, K63, K64, K', ?_⟩
  intro δ₀ hδ₀
  have hδ₀_pos : 0 < δ₀ := hδ₀.1
  have hδ₀_le : δ₀ ≤ δStar := hδ₀.2
  -- Step 2: Threshold consequences for Lemma 5.1, Prop. 5.3, Prop. 6.3, and Prop. 6.4.
  have step2 :
      δ₀ ≤ B.deltaFiveOne n q T ∧
      Real.rpow δ₀ (1 / 2) ≤
        epsSixTwo n T 1 B.c_viii (max B.C_x (B.derivBoundMax n 2)) (B.C 0)
          (B.derivBoundMax n 2) ∧
      δ₀ ≤ deltaSix n q T B := by
    have hδ6 : δ₀ ≤ deltaSix n q T B := hδ₀_le.trans (min_le_left _ _)
    exact ⟨hδ6.trans (deltaSix_le_deltaFiveOne n q T B),
      deltaSix_rpow_half_le_epsSixTwo_one n q T B hδ₀_pos.le hδ6, hδ6⟩
  -- Step 3: Extra smallness hypothesis `R * δ₀^(1/T) < 1` for Prop. 6.5.
  have step3 : R * Real.rpow δ₀ (1 / (T : ℝ)) < 1 := by
    have hδ₀_inv : δ₀ ≤ ((2 * R) ^ T)⁻¹ := hδ₀_le.trans (min_le_right _ _)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hparams.T_pos
    have h2R_pos : (0 : ℝ) < 2 * R := by linarith
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hrpow_le : Real.rpow δ₀ (1 / (T : ℝ)) ≤ Real.rpow (((2 * R) ^ T)⁻¹) (1 / (T : ℝ)) :=
      Real.rpow_le_rpow hδ₀_pos.le hδ₀_inv (by positivity)
    have hrpow_rhs : Real.rpow (((2 * R) ^ T)⁻¹) (1 / (T : ℝ)) = (2 * R)⁻¹ := by
      change (((2 * R) ^ T)⁻¹ : ℝ) ^ (1 / (T : ℝ)) = (2 * R)⁻¹
      rw [Real.inv_rpow (pow_nonneg h2R_pos.le T), ← Real.rpow_natCast (2 * R) T,
        ← Real.rpow_mul h2R_pos.le]
      have hexp : (T : ℝ) * (1 / (T : ℝ)) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    rw [hrpow_rhs] at hrpow_le
    calc R * Real.rpow δ₀ (1 / (T : ℝ))
        ≤ R * (2 * R)⁻¹ := mul_le_mul_of_nonneg_left hrpow_le hR_pos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  -- Step 4: Instantiate Lemma 5.1, Prop. 5.3, Prop. 6.3, Prop. 6.4, and Prop. 6.5 with constants
  -- depending only on `(n, q, T, 𝔅, R, N)`.
  have step4 :
      ∀ (S : StandingData n),
        S.q = q → S.T₀ = T₀ → S.δ₀ = δ₀ →
        ∀ (p v : ℕ) (sys : ApproxBoundarySystem S B p v) (hv : v ≤ n - S.q),
          let H : Sec5Standing S B p v := Sec5Standing.ofSystem sys hv
          ((∀ ε ∈ Set.Icc (S.delta (H.Λ ++ [H.tildeLamV])) (S.delta (seqPlus S.T H.Λ)),
              (∃ α₀ β₀ : Fin n → ℕ,
                (α₀, β₀) ∈ H.Pset ∧
                (∀ j : Fin n, j.val < n - S.q → α₀ j = 0 ∧ β₀ j = 0) ∧
                1 ≤ midxAbs (α₀ + β₀) ∧
                midxAbs (α₀ + β₀) ≤ S.T₀ + v ∧
                thetaPair H.Λ H.r1 ε α₀ β₀ ≤
                  contactConst q T * Real.rpow ε (1 / (S.T₀ + v : ℝ))) ∧
              (H.Pset.Finite ∧
                H.Pset.Nonempty ∧
                ENNReal.ofReal (H.DReal ε) = H.D ε ∧
                IsLeast
                  ((fun pair : (Fin n → ℕ) × (Fin n → ℕ) =>
                      thetaPair H.Λ H.r1 ε pair.1 pair.2) '' H.Pset)
                  (H.DReal ε) ∧
                0 < H.DReal ε ∧
                H.DReal ε ≤ contactConst q T * Real.rpow ε (1 / (S.T₀ + v : ℝ)) ∧
                contactConst q T * Real.rpow ε (1 / (S.T₀ + v : ℝ)) ≤
                  Real.rpow ε (1 / (T : ℝ)) ∧
                Real.rpow ε (1 / (T : ℝ)) ≤ 1) ∧
              ((∀ α β : Fin n → ℕ,
                  (α, β) ∈ H.Pset →
                  thetaPair H.Λ H.r1 ε α β = H.DReal ε →
                  H.tildeLamV ≤ pairWeight H.Λ α β ∧
                    pairWeight H.Λ α β ≤ (S.T₀ + v : ℝ)) ∧
                B.mScale n T * Real.rpow ε (1 / H.tildeLamV) ≤ H.DReal ε)) ∧
            (H.tildeLamV ≤ (S.T₀ + v : ℝ) ∧ S.T₀ + v < T)) ∧
          (∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
            (∀ j ∈ H.candMinSet ⟨i₀.val + 1, hi_succ⟩, j.val < i₀.val + 1) ∧
            (∀ (i : Fin H.candCount) (hi : i.val + 1 < H.candCount),
              (∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1) → i₀ ≤ i) ∧
            i₀ ∈ H.candMinSet i₀ ∧
            i₀ ∈ H.candMinSet ⟨i₀.val + 1, hi_succ⟩ ∧
            let lam_next : ℝ := H.candLam i₀
            let lam_succ : ℝ := H.candLam ⟨i₀.val + 1, hi_succ⟩
            let Λ_next : _root_.List ℝ := H.Λ ++ [lam_next]
            let Λ'_next : _root_.List ℝ := H.Λ ++ [lam_succ]
            let δ'' : ℝ := S.delta Λ_next
            let δ' : ℝ := S.delta Λ'_next
            (H.tildeLamV ≤ lam_next ∧
              lam_next ≤ (S.T₀ + v : ℝ) ∧
              Λ_next ∈ GammaPrime n S.q S.T ∧
              Λ'_next ∈ GammaPrime n S.q S.T ∧
              Λ_next < Λ'_next ∧
              Λ'_next ≤ seqPlus S.T H.Λ) ∧
            (0 < δ'' ∧
              δ'' ≤ δ' ^ deltaExpBase S.T n ∧
              δ' ^ deltaExpBase S.T n < δ' ∧
              δ' ≤ S.delta (seqPlus S.T H.Λ) ∧
              S.delta H.Λ ≤ δ'' ^ deltaExpBase S.T n) ∧
            (H.D δ' = H.tau lam_next δ' ∧
              H.D δ'' = H.tau lam_next δ'') ∧
            ∃ αBar βBar : Fin n → ℕ,
              ((αBar, βBar) ∈ H.Fset lam_next ∧
                1 ≤ H.b (αBar + βBar) ∧
                H.a (αBar + βBar) = 1 - (H.b (αBar + βBar) : ℝ) / lam_next ∧
                (∀ σ ∈ Set.Icc δ'' δ',
                  H.D σ = H.tau lam_next σ ∧
                  H.D σ =
                    ENNReal.ofReal
                      (Real.rpow σ (1 / lam_next) *
                        Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ)))) ∧
                  H.DReal σ =
                    Real.rpow σ (1 / lam_next) *
                      Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ))))) ∧
              ((∀ σ ∈ Set.Icc δ'' δ',
                  B.mScale n T * Real.rpow σ (1 / lam_next) ≤ H.DReal σ ∧
                  H.DReal σ ≤ Real.rpow σ (1 / (T : ℝ)) ∧
                  Real.rpow σ (1 / (T : ℝ)) ≤ 1 ∧
                  σ ≤ ‖H.c αBar βBar‖) ∧
                δ' ≤ ‖H.c αBar βBar‖ ∧
                (∀ γ' ∈ Set.Icc δ'' δ',
                  H.DReal γ' / H.DReal δ'' = Real.rpow (γ' / δ'') (1 / lam_next))) ∧
              (∀ N : ℕ,
                (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                    ‖wirt α β (cplx (H.rSys i)) 0‖ ≤
                      K63 N *
                        Real.rpow (S.delta H.Λ)
                          ((listRecip n H.Λ i - listWt H.Λ (α + β)) / 2)) ∧
                (∀ i j : Fin n, 1 ≤ i.val → i.val < v →
                  ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                    ‖wirt α β ((H.L i).coeff j) 0‖ ≤
                      K63 N *
                        Real.rpow (S.delta H.Λ)
                          ((listRecip n H.Λ j - listRecip n H.Λ i - listWt H.Λ (α + β)) / 2))) ∧
              (∀ N : ℕ,
                (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                    ‖wirt α β (cplx (H.rSys i)) 0‖ ≤
                      K64 N *
                        Real.rpow δ'' (listRecip n H.Λ i - H.a (α + β)) *
                        Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ))) ∧
                (∀ i k : Fin n, 1 ≤ i.val → i.val < v →
                  ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                    ‖wirt α β ((H.L i).coeff k) 0‖ ≤
                      K64 N *
                        scaleVec n H.Λ δ'' (H.DReal δ'') k *
                        Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) *
                        Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)))) ∧
              let γ : ℝ := δ' ^ (S.T ^ (n - 1))
              let e : Fin n → ℝ := scaleVec n H.Λ γ (H.DReal γ)
              let Φ : Cn n → Cn n := fun w => Cn.mk fun k => (e k : ℂ) * w k
              let s : Fin n → Cn n → ℝ := fun i w =>
                Real.rpow γ (-listRecip n H.Λ i) * H.rSys i (Φ w)
              let L' : Fin n → VField n := fun i =>
                VField.ofCoeff fun k w =>
                  ((Real.rpow γ (listRecip n H.Λ i) * (e k)⁻¹ : ℝ) : ℂ) *
                    (H.L i).coeff k (Φ w)
              let W : (Fin n → ℕ) → ℝ := fun ν => H.a ν + (H.b ν : ℝ) / lam_next
              let C' : ℕ → ℝ := fun k => K' k + (n : ℝ) * R ^ 2 + 2 * R + 2
              (δ'' ≤ γ ∧
                γ ≤ δ' ∧
                Set.MapsTo Φ (polydiscR n R) (unitPolydisc n) ∧
                (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  ContDiffOn ℝ ∞ (s i) (polydiscR n R)) ∧
                (∀ i k : Fin n, 1 ≤ i.val → i.val < v →
                  ContDiffOn ℝ ∞ ((L' i).coeff k) (polydiscR n R))) ∧
              (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                ∀ α β : Fin n → ℕ,
                  ‖wirt α β (cplx (s i)) 0‖ ≤
                    K64 (midxAbs α + midxAbs β) *
                      Real.rpow (δ'' / γ) (listRecip n H.Λ i - W (α + β))) ∧
              (∀ i k : Fin n, 1 ≤ i.val → i.val < v →
                ∀ α β : Fin n → ℕ,
                  ‖wirt α β ((L' i).coeff k) 0‖ ≤
                    K64 (midxAbs α + midxAbs β) *
                      Real.rpow (δ'' / γ)
                        (listRecip n Λ_next k - listRecip n H.Λ i - W (α + β))) ∧
              ((∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                  ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β (cplx (s i)) w‖ ≤ K' (midxAbs α + midxAbs β)) ∧
                (∀ i k : Fin n, 1 ≤ i.val → i.val < v →
                  ∀ (α β : Fin n → ℕ), ∀ w ∈ polydiscR n R,
                    ‖wirt α β ((L' i).coeff k) w‖ ≤ K' (midxAbs α + midxAbs β))) ∧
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
                (∃ (w' : Fin n → C84.Word n) (useIm' : Fin n → Bool),
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w' k).length) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    (w' k).IsRangeWord (p + 1) k.val) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (w' k).IsOrdered) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    1 ≤ (w' k).countIdx k ∧
                    (∑ μ : Fin n,
                      if p + 1 ≤ μ.val ∧ μ ≤ k then
                        ((w' k).countIdx μ : ℝ) / H.Λ.getD μ.val 0
                      else 0) = 1) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
                    B.c_xi ≤
                      ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                        (C84.Word.realize L' (w' k)) 0‖ ∧
                    ‖C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                      (C84.Word.realize L' (w' k)) 0‖ ≤ B.C_xi) ∧
                  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w ∈ polydiscR n R,
                    s k w =
                      C84.realPartChoice (useIm' k)
                        (C84.evalListDdbar (cplx (s ⟨0, S.n_pos⟩))
                          (C84.Word.realize L' (w' k).tail) w)))) ∧
              ‖wirt αBar βBar (cplx (s ⟨0, S.n_pos⟩)) 0‖ = 1) := by
    intro S hq_eq hT0_eq hδ0_eq p v sys hv H
    have hT_eq : S.T = T := by
      rw [S.params.T_eq, hparams.T_eq, hT0_eq]
    have hSδ₀_le_51 : S.δ₀ ≤ H.deltaFiveOne := by
      rw [hδ0_eq]
      change δ₀ ≤ B.deltaFiveOne n S.q S.T
      rw [hq_eq, hT_eq]
      exact step2.1
    have hSδ₀_le_6 : S.δ₀ ≤ H.deltaSix := by
      rw [hδ0_eq]
      change δ₀ ≤ Catlin.C87.deltaSix n S.q S.T B
      rw [hq_eq, hT_eq]
      exact step2.2.2
    have hCct_eq : H.Cct = contactConst q T := by
      change contactConst S.q S.T = contactConst q T
      rw [hq_eq, hT_eq]
    have hmT_eq : H.mT = B.mScale n T := by
      change B.mScale n S.T = B.mScale n T
      rw [hT_eq]
    obtain ⟨i₀, hi_succ, hi₀_least, h53_lam, h53_delta, h53_D, αBar, βBar, h53_F, h53_DReal⟩ :=
      Prop53 H hSδ₀_le_51
    obtain ⟨_, i₀', hi_succ', hi₀'_least, hi₀'_mem0, hi₀'_mem1⟩ := crossingIndex H hSδ₀_le_51
    have hi₀_eq : i₀' = i₀ := hi₀'_least.unique hi₀_least
    have hi₀_mem0 : i₀ ∈ H.candMinSet i₀ := by simpa [hi₀_eq] using hi₀'_mem0
    have hi₀_mem1 : i₀ ∈ H.candMinSet ⟨i₀.val + 1, hi_succ⟩ := by
      have hfin : (⟨i₀'.val + 1, hi_succ'⟩ : Fin H.candCount) = ⟨i₀.val + 1, hi_succ⟩ :=
        Fin.ext (by simp [hi₀_eq])
      rw [← hfin, ← hi₀_eq]
      exact hi₀'_mem1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro ε hε
      have h51 := Lem51 H hSδ₀_le_51 hε
      obtain ⟨α₀, β₀, hmem, htail, hge1, hlem, htheta⟩ := h51.1
      obtain ⟨_, _, hIsLeast, hD_eq, hDReal_pos, hDReal_le, hCct_le, hrpow_le_one⟩ := h51.2.1
      refine ⟨⟨α₀, β₀, hmem, htail, hge1, hlem, ?_⟩, ?_, ?_⟩
      · simpa [hCct_eq, Nat.cast_add] using htheta
      · refine ⟨(envelopeTBasic H).1.1, ⟨(α₀, β₀), hmem⟩, hD_eq.symm, hIsLeast, hDReal_pos, ?_, ?_, ?_⟩
        · simpa [hCct_eq, Nat.cast_add] using hDReal_le
        · simpa [hCct_eq, Nat.cast_add, hT_eq] using hCct_le
        · simpa [hT_eq] using hrpow_le_one
      · refine ⟨?_, ?_⟩
        · intro α β hp h_eq
          have hAtt : ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) = H.D ε := by
            rw [h_eq, ← hD_eq]
          simpa [Nat.cast_add] using h51.2.2.1.1 α β hp hAtt
        · simpa [hmT_eq] using h51.2.2.1.2
    · refine ⟨h53_lam.1.trans ?_, ?_⟩
      · simpa [Nat.cast_add] using h53_lam.2.1
      · rw [← hT_eq]
        exact H.T0_add_v_lt_T
    · refine ⟨i₀, hi_succ, ?_, ?_, hi₀_mem0, hi₀_mem1, ?_⟩
      · obtain ⟨_, h_upper⟩ := hi₀_least.1
        exact h_upper
      · intro i hi h_upper_i
        exact hi₀_least.2 ⟨hi, h_upper_i⟩
      · dsimp only
        refine ⟨⟨h53_lam.1, ?_, h53_lam.2.2⟩, h53_delta, h53_D, αBar, βBar, h53_F, ?_, ?_, ?_, ?_⟩
        · simpa [Nat.cast_add] using h53_lam.2.1
        · refine ⟨fun σ hσ => ?_, h53_DReal.2⟩
          have hσ := h53_DReal.1 σ hσ
          refine ⟨?_, ?_, ?_, hσ.2.2.2⟩
          · simpa [hmT_eq] using hσ.1
          · simpa [hT_eq] using hσ.2.1
          · simpa [hT_eq] using hσ.2.2.1
        · have h63 := hProp63 H.toApproxBoundarySystem (fun _ => by
            rw [hδ0_eq, hT_eq]
            exact step2.2.1)
          intro N
          simpa [K63, hT_eq] using h63 N
        · have hδ''_pos : 0 < S.delta (H.Λ ++ [H.candLam i₀]) := h53_delta.1
          have hδ''_le_δ' : S.delta (H.Λ ++ [H.candLam i₀]) ≤
              S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]) :=
            h53_delta.2.1.trans h53_delta.2.2.1.le
          have hDRealδ''_pos : 0 < H.DReal (S.delta (H.Λ ++ [H.candLam i₀])) := by
            have h := (h53_DReal.1 _ (Set.left_mem_Icc.mpr hδ''_le_δ')).1
            have hrp_pos : 0 < Real.rpow (S.delta (H.Λ ++ [H.candLam i₀])) (1 / H.candLam i₀) :=
              Real.rpow_pos_of_pos hδ''_pos _
            linarith [mul_pos H.mT_pos hrp_pos]
          have h64 := hProp64 H hSδ₀_le_6 i₀ hi₀_least
          intro N
          have h64N := h64 N
          have hK64_le : K64_1_fn n S.T B.c_viii B.C_x B.C N ≤ K64 N := by
            dsimp only [K64]
            rw [hT_eq]
            exact le_max_left _ _
          refine ⟨?_, ?_⟩
          · intro i hi α β hαβ
            have hbound := h64N.1 i hi α β hαβ
            have hfac_nn :
                0 ≤ Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                    (listRecip n H.Λ i - H.a (α + β)) *
                  Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀]))) (-(H.b (α + β) : ℝ)) :=
              mul_nonneg (Real.rpow_nonneg hδ''_pos.le _) (Real.rpow_nonneg hDRealδ''_pos.le _)
            calc ‖wirt α β (cplx (H.rSys i)) 0‖
                ≤ K64_1_fn n S.T B.c_viii B.C_x B.C N *
                    Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                      (listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀])))
                      (-(H.b (α + β) : ℝ)) := hbound
              _ = K64_1_fn n S.T B.c_viii B.C_x B.C N *
                    (Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                      (listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀])))
                      (-(H.b (α + β) : ℝ))) := by ring
              _ ≤ K64 N *
                    (Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                      (listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀])))
                      (-(H.b (α + β) : ℝ))) := mul_le_mul_of_nonneg_right hK64_le hfac_nn
              _ = K64 N *
                    Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                      (listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀])))
                      (-(H.b (α + β) : ℝ)) := by ring
          · intro i k hi1 hik α β hαβ
            have hbound := h64N.2 i k hi1 hik α β hαβ
            have hsc_pos :
                0 < scaleVec n H.Λ (S.delta (H.Λ ++ [H.candLam i₀]))
                  (H.DReal (S.delta (H.Λ ++ [H.candLam i₀]))) k :=
              scaleVec_pos (fun j hj => entry_pos_of_mem_GammaPrime H.cl_i_mem j hj)
                hδ''_pos hDRealδ''_pos k
            have hfac_nn :
                0 ≤ scaleVec n H.Λ (S.delta (H.Λ ++ [H.candLam i₀]))
                      (H.DReal (S.delta (H.Λ ++ [H.candLam i₀]))) k *
                    Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                      (-listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀])))
                      (-(H.b (α + β) : ℝ)) :=
              mul_nonneg (mul_nonneg hsc_pos.le (Real.rpow_nonneg hδ''_pos.le _))
                (Real.rpow_nonneg hDRealδ''_pos.le _)
            calc ‖wirt α β ((H.L i).coeff k) 0‖
                ≤ K64_1_fn n S.T B.c_viii B.C_x B.C N *
                    scaleVec n H.Λ (S.delta (H.Λ ++ [H.candLam i₀]))
                      (H.DReal (S.delta (H.Λ ++ [H.candLam i₀]))) k *
                    Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                      (-listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀])))
                      (-(H.b (α + β) : ℝ)) := hbound
              _ = K64_1_fn n S.T B.c_viii B.C_x B.C N *
                    (scaleVec n H.Λ (S.delta (H.Λ ++ [H.candLam i₀]))
                      (H.DReal (S.delta (H.Λ ++ [H.candLam i₀]))) k *
                    Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                      (-listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀])))
                      (-(H.b (α + β) : ℝ))) := by ring
              _ ≤ K64 N *
                    (scaleVec n H.Λ (S.delta (H.Λ ++ [H.candLam i₀]))
                      (H.DReal (S.delta (H.Λ ++ [H.candLam i₀]))) k *
                    Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                      (-listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀])))
                      (-(H.b (α + β) : ℝ))) := mul_le_mul_of_nonneg_right hK64_le hfac_nn
              _ = K64 N *
                    scaleVec n H.Λ (S.delta (H.Λ ++ [H.candLam i₀]))
                      (H.DReal (S.delta (H.Λ ++ [H.candLam i₀]))) k *
                    Real.rpow (S.delta (H.Λ ++ [H.candLam i₀]))
                      (-listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal (S.delta (H.Λ ++ [H.candLam i₀])))
                      (-(H.b (α + β) : ℝ)) := by ring
        · have hSR_lt_one : R * Real.rpow S.δ₀ (1 / (S.T : ℝ)) < 1 := by
            rw [hδ0_eq, hT_eq]
            exact step3
          have hDReal_Icc : ∀ σ ∈ Set.Icc (S.delta (H.Λ ++ [H.candLam i₀]))
              (S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩])),
              H.DReal σ =
                Real.rpow σ (1 / H.candLam i₀) *
                  Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ))) :=
            fun σ hσ => (h53_F.2.2.2 σ hσ).2.2
          have h65 := hProp65 H hSδ₀_le_6 i₀ hi_succ hi₀_least αBar βBar h53_F.1 hDReal_Icc hR
            hSR_lt_one
          have hδ''_pos : 0 < S.delta (H.Λ ++ [H.candLam i₀]) := h53_delta.1
          have hγ_pos :
              0 < S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]) ^ (S.T ^ (n - 1)) :=
            lt_of_lt_of_le hδ''_pos h65.1.1
          have hK64_le : ∀ N : ℕ, K64_2_fn n S.T B.c_viii B.C_x B.C N ≤ K64 N := by
            intro N
            dsimp only [K64]
            rw [hT_eq]
            exact le_max_right _ _
          refine ⟨h65.1, ?_, ?_, ?_, ?_, h65.2.2.2.2.2⟩
          · intro i hi α β
            have hbound := h65.2.1 i hi α β
            have hfac_nn :
                0 ≤ Real.rpow
                    (S.delta (H.Λ ++ [H.candLam i₀]) /
                      S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]) ^ (S.T ^ (n - 1)))
                    (listRecip n H.Λ i - (H.a (α + β) + (H.b (α + β) : ℝ) / H.candLam i₀)) :=
              Real.rpow_nonneg (div_nonneg hδ''_pos.le hγ_pos.le) _
            exact hbound.trans (mul_le_mul_of_nonneg_right (hK64_le _) hfac_nn)
          · intro i k hi1 hik α β
            have hbound := h65.2.2.1 i k hi1 hik α β
            have hfac_nn :
                0 ≤ Real.rpow
                    (S.delta (H.Λ ++ [H.candLam i₀]) /
                      S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]) ^ (S.T ^ (n - 1)))
                    (listRecip n (H.Λ ++ [H.candLam i₀]) k - listRecip n H.Λ i -
                      (H.a (α + β) + (H.b (α + β) : ℝ) / H.candLam i₀)) :=
              Real.rpow_nonneg (div_nonneg hδ''_pos.le hγ_pos.le) _
            exact hbound.trans (mul_le_mul_of_nonneg_right (hK64_le _) hfac_nn)
          · simpa [K', hT_eq] using h65.2.2.2.1
          · refine ⟨h65.2.2.2.2.1.1, ?_, ?_, ?_, h65.2.2.2.2.1.2.2.2.2.1,
              h65.2.2.2.2.1.2.2.2.2.2.1, ⟨H.w, H.useIm, h65.2.2.2.2.1.2.2.2.2.2.2⟩⟩
            · simpa [K', hT_eq] using h65.2.2.2.2.1.2.1
            · simpa [K', hT_eq] using h65.2.2.2.2.1.2.2.1
            · simpa [K', hT_eq] using h65.2.2.2.2.1.2.2.2.1
  exact ⟨⟨step2.1, step2.2.1, step2.2.2, step3⟩, step4⟩

end Catlin.C87
