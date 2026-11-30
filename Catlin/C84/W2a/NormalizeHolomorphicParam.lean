import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.Normalization
import Catlin.C84.W2a.NormalizationNatural
import Catlin.C84.W2a.ThetaSubstitution
import Catlin.C84.W2a.Structure
import Catlin.C84.W2a.KmapStructure
import Catlin.C84.W2a.KmapInv
import Catlin.C84.W2a.Lem52
import Catlin.C84.W2a.Lem66
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2b.PshOps
import Catlin.Cited.BasisExtension
import Catlin.Cited.BlockTriangularDet
import Catlin.Cited.HermitianCongruence
import Catlin.Cited.PolyIdentity
import Catlin.Standard.Holomorphic.WirtingerChainParam

set_option autoImplicit false

open scoped ComplexConjugate ComplexOrder
open Catlin Catlin.C84

namespace Catlin.C84.W2

/-! ### Helpers -/

private theorem dite_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P)
    (t : P → α) (e : ¬P → α) : @dite α P inst t e = t h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

private theorem dite_false {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬P)
    (t : P → α) (e : ¬P → α) : @dite α P inst t e = e h := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem ite_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P) (t e : α) :
    @ite α P inst t e = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

private theorem ite_false {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬P) (t e : α) :
    @ite α P inst t e = e := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-- Complete linearly independent pivot rows `(d^k_j)` in each weight block `μ ≥ 3` to an
invertible `Λ`-block-diagonal matrix `D` (`c84:aux:W2-normalization` Step 1). -/
private theorem exists_block_completion {n p v : ℕ} (Ls : ParamWeight n)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    {d : Matrix (Fin n) (Fin n) ℂ}
    (hd_diag : ∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → d k j = 0)
    (hli : ∀ μ : ℝ, 3 ≤ μ →
      LinearIndependent ℂ
        (fun (k : {k : Fin n // p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam k = μ})
          (j : {j : Fin n // Ls.lam j = μ}) => d k.1 j.1)) :
    ∃ D : Matrix (Fin n) (Fin n) ℂ,
      LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) D ∧
      IsUnit D ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ j : Fin n, D k j = d k j) := by
  classical
  have hex_blk : ∀ (μ : ℝ), 3 ≤ μ →
      ∃ Dμ : Matrix {j : Fin n // Ls.lam j = μ} {j : Fin n // Ls.lam j = μ} ℂ,
        IsUnit Dμ ∧
        ∀ (k : {j : Fin n // Ls.lam j = μ}), p + 1 ≤ k.1.val ∧ k.1.val < v →
          ∀ (j : {j : Fin n // Ls.lam j = μ}), Dμ k j = d k.1 j.1 := by
    intro μ h3μ
    let Pμ : {j : Fin n // Ls.lam j = μ} → Prop := fun k => p + 1 ≤ k.1.val ∧ k.1.val < v
    let emb : {k : {j : Fin n // Ls.lam j = μ} // Pμ k} →
        {k : Fin n // p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam k = μ} :=
      fun k => ⟨k.1.1, k.2.1, k.2.2, k.1.2⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h))
    have hli_μ := (hli μ h3μ).comp emb hemb_inj
    obtain ⟨_, Dμ, _, _, hDμ_unit, hDμ_eq, _⟩ := Catlin.Cited.basisExtension_block Pμ hli_μ
    exact ⟨Dμ, hDμ_unit, fun k hk j => congrFun (hDμ_eq k hk) j⟩
  choose Dblk hDblk_unit hDblk_eq using hex_blk
  let d_ext : ℝ → Fin n → Fin n → ℂ := fun μ k j =>
    if h3μ : 3 ≤ μ then
      if hk : Ls.lam k = μ then
        if hj : Ls.lam j = μ then
          Dblk μ h3μ ⟨k, hk⟩ ⟨j, hj⟩
        else 0
      else 0
    else if k = j then 1 else 0
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j => d_ext (Ls.lam k) k j
  have hD_lam : ∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → D k j = 0 := by
    intro k j hne
    dsimp only [D, d_ext, Matrix.of_apply]
    by_cases h3k : 3 ≤ Ls.lam k
    · rw [dite_true h3k, dite_true rfl, dite_false hne]
    · rw [dite_false h3k]
      have hkj : k ≠ j := fun h => hne (h ▸ rfl)
      exact ite_false hkj _ _
  refine ⟨D, ?_, ?_, ?_⟩
  · intro k j hne
    exact hD_lam k j (fun h => hne (by dsimp; rw [h]))
  · have hD_bt : D.BlockTriangular Ls.lam :=
      Catlin.Cited.blockTriangular_of_blockDiag (fun k j hne => hD_lam k j hne.symm)
    rw [Catlin.Cited.isUnit_of_blockTriangular_iff hD_bt]
    intro μ _
    by_cases h3μ : 3 ≤ μ
    · have hblk : D.toSquareBlock Ls.lam μ = Dblk μ h3μ := by
        ext x y
        simp only [Matrix.toSquareBlock_def, Matrix.of_apply, D]
        rw [x.2]
        simp [d_ext, h3μ, x.2, y.2]
      rw [hblk]
      exact hDblk_unit μ h3μ
    · have hblk : D.toSquareBlock Ls.lam μ = 1 := by
        ext x y
        simp only [Matrix.toSquareBlock_def, Matrix.of_apply, D]
        rw [x.2]
        simp [d_ext, h3μ, Matrix.one_apply, Subtype.ext_iff]
      rw [hblk]
      exact isUnit_one
  · intro k hk1 hkv j
    have h3k : 3 ≤ Ls.lam k := h3 k hk1
    by_cases hj : Ls.lam j = Ls.lam k
    · dsimp only [D, d_ext, Matrix.of_apply]
      rw [dite_true h3k, dite_true rfl, dite_true hj]
      exact hDblk_eq (Ls.lam k) h3k ⟨k, rfl⟩ ⟨hk1, hkv⟩ ⟨j, hj⟩
    · rw [hD_lam k j hj, hd_diag k j hj]

private theorem toFn_zero_eq_zcoeff {n : ℕ} (q : Poly (Fin n)) :
    Poly.toFn q 0 = Poly.zcoeff q 0 0 := by
  have hz0 : (fun i : Fin n => (0 : Cn n) i) = 0 := funext fun _ => by simp
  rw [Poly.toFn, hz0, Poly.zeval_zero_eq_zcoeff]

private theorem dz_toFn_zero {n : ℕ} (q : Poly (Fin n)) (j : Fin n) :
    dz j (Poly.toFn q) 0 = Poly.zcoeff q (Pi.single j 1) 0 := by
  have h := congrFun (Catlin.Cited.polyIdentity_dz q j) 0
  have hz0 : (fun i : Fin n => (0 : Cn n) i) = 0 := funext fun _ => by simp
  rw [Poly.toFn, hz0, Poly.zeval_zero_eq_zcoeff, Poly.zcoeff_pderivZ] at h
  simpa using h

private theorem dz_dzbar_toFn_zero {n : ℕ} (q : Poly (Fin n)) (u w : Fin n) :
    dz u (dzbar w (Poly.toFn q)) 0 = Poly.zcoeff q (Pi.single u 1) (Pi.single w 1) := by
  rw [Catlin.Cited.polyIdentity_dzbar q w, dz_toFn_zero, Poly.zcoeff_pderivZbar]
  simp

private theorem slice_smul {n N : ℕ} (c : ℂ) (p : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.slice (c • p) θ = c • Poly.slice p θ :=
  map_smul (Poly.sliceHom θ) c p

private theorem zcoeff_slice_eq_zero {n N : ℕ} {f : Poly (Fin n ⊕ Fin N)} (θ : Cn N)
    {α β : Fin n → ℕ} (h : ∀ γ δ : Fin N → ℕ, Poly.zcoeffParam f α β γ δ = 0) :
    Poly.zcoeff (Poly.slice f θ) α β = 0 := by
  by_contra hc
  obtain ⟨γ, δ, hne⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
  exact hne (h γ δ)

open Classical in
private theorem zcoeff_mul_z_of_zero {ι : Type*} [Finite ι] (g : Poly ι) (m : ι)
    {A B : ι → ℕ} (hAm : A m = 0) :
    Poly.zcoeff (g * Poly.z m) A B = 0 := by
  unfold Poly.zcoeff Poly.z
  rw [MvPolynomial.coeff_mul_X']
  have hnot : Sum.inl m ∉ (Poly.biIdx A B).support := by
    rw [Finsupp.mem_support_iff, Poly.biIdx_inl]
    exact not_not.mpr hAm
  exact ite_false hnot _ _

open Classical in
private theorem zcoeff_z {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z k : Poly (Fin n)) α β =
      if α = Pi.single k 1 ∧ β = 0 then 1 else 0 := by
  have hX1 : (MvPolynomial.X (Sum.inl k) : Poly (Fin n)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.z k : Poly (Fin n)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) := by
    simpa [Poly.z] using hX1
  rw [hX, Poly.zcoeff, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.single (Sum.inl k) 1 = Poly.biIdx α β ↔ α = Pi.single k 1 ∧ β = 0 := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · have hi := congrArg (fun d => d (Sum.inl i)) h
        simpa [Poly.biIdx_inl, Finsupp.single_apply, Pi.single_apply, eq_comm] using hi.symm
      · have hi := congrArg (fun d => d (Sum.inr i)) h
        simpa [Poly.biIdx_inr, Finsupp.single_apply] using hi.symm
    · rintro ⟨rfl, rfl⟩
      ext s
      cases s with
      | inl i => simp [Poly.biIdx_inl, Finsupp.single_apply, Pi.single_apply, eq_comm]
      | inr i => simp [Poly.biIdx_inr]
  by_cases hab : α = Pi.single k 1 ∧ β = 0
  · rw [ite_true (hiff.mpr hab), ite_true hab]
  · rw [ite_false (fun h => hab (hiff.mp h)), ite_false hab]

open Classical in
private theorem zcoeff_z_mul_zbar {n : ℕ} (u w u' w' : Fin n) :
    Poly.zcoeff ((Poly.z u : Poly (Fin n)) * Poly.zbar w)
      (Pi.single u' 1) (Pi.single w' 1) =
    if u' = u ∧ w' = w then 1 else 0 := by
  unfold Poly.zcoeff Poly.z Poly.zbar
  rw [MvPolynomial.coeff_mul_X']
  let d := Poly.biIdx (Pi.single u' 1) (Pi.single w' 1)
  by_cases hw : w' = w
  · subst hw
    have hmem : Sum.inr w' ∈ d.support := by
      rw [Finsupp.mem_support_iff]
      change (Pi.single w' 1 : Fin n → ℕ) w' ≠ 0
      simp
    have hsub : d - Finsupp.single (Sum.inr w') 1 = Poly.biIdx (Pi.single u' 1) 0 := by
      ext s
      rcases s with i | i
      · simp [d, Poly.biIdx_inl]
      · change (Pi.single w' 1 : Fin n → ℕ) i - (Finsupp.single (Sum.inr w') 1) (Sum.inr i) = 0
        by_cases hi : i = w' <;> simp [hi]
    change (if Sum.inr w' ∈ d.support then
      (MvPolynomial.X (Sum.inl u) : Poly (Fin n)).coeff (d - Finsupp.single (Sum.inr w') 1)
      else 0) = _
    rw [ite_true hmem, hsub]
    have hz := zcoeff_z u (Pi.single u' 1) 0
    unfold Poly.zcoeff Poly.z at hz
    rw [hz]
    by_cases hu : u' = u
    · subst hu; simp
    · have hne : ¬ (Pi.single u' 1 : Fin n → ℕ) = Pi.single u 1 := fun h =>
        hu (by by_contra hc; have := congrFun h u'; simp [hc] at this)
      simp [hu, hne]
  · have hnot : Sum.inr w ∉ d.support := by
      rw [Finsupp.mem_support_iff]
      change ¬ (Pi.single w' 1 : Fin n → ℕ) w ≠ 0
      simp [Pi.single_eq_of_ne (Ne.symm hw)]
    change (if Sum.inr w ∈ d.support then _ else 0) = _
    rw [ite_false hnot]
    simp [hw]

open Classical in
private theorem zcoeffParam_zParam_mul_eq_zero_of_beta {n N : ℕ}
    (u : Fin n) (q : Poly (Fin n ⊕ Fin N)) {α β : Fin n → ℕ} {γ δ : Fin N → ℕ}
    (h : ∀ α' : Fin n → ℕ, Poly.zcoeffParam q α' β γ δ = 0) :
    Poly.zcoeffParam (Poly.zParam u * q) α β γ δ = 0 := by
  let α' : Fin n → ℕ := fun i => α i - (Pi.single u 1 : Fin n → ℕ) i
  rw [mul_comm]
  unfold Poly.zcoeffParam Poly.zcoeff Poly.zParam Poly.z
  rw [MvPolynomial.coeff_mul_X']
  let d := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  change (if Sum.inl (Sum.inl u) ∈ d.support then
    q.coeff (d - Finsupp.single (Sum.inl (Sum.inl u)) 1) else 0) = 0
  split_ifs with hmem
  · have hsub : d - Finsupp.single (Sum.inl (Sum.inl u)) 1 =
        Poly.biIdx (Sum.elim α' γ) (Sum.elim β δ) := by
      ext s
      rcases s with (i | l) | (i | l)
      · change α i - (Finsupp.single (Sum.inl (Sum.inl u)) 1) (Sum.inl (Sum.inl i)) = α' i
        by_cases hi : i = u <;> simp [α', hi]
      · simp [d, Poly.biIdx_inl]
      · simp [d, Poly.biIdx_inr]
      · simp [d, Poly.biIdx_inr]
    rw [hsub]
    exact h α'
  · rfl

/-- The substitution `σ : θ̄ ↦ θ` of `c84:aux:W2-theta-substitution`. -/
private noncomputable abbrev sig {n N : ℕ} : Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin n ⊕ Fin N) :=
  MvPolynomial.aeval
    (Sum.elim (Sum.elim Poly.zParam Poly.theta) (Sum.elim Poly.zbarParam Poly.theta))

private def sigmaIdx {n N : ℕ} :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)
  | Sum.inl (Sum.inl j) => Sum.inl (Sum.inl j)
  | Sum.inl (Sum.inr l) => Sum.inl (Sum.inr l)
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
  | Sum.inr (Sum.inr l) => Sum.inl (Sum.inr l)

private theorem sig_eq_rename {n N : ℕ} :
    (sig (n := n) (N := N)) = MvPolynomial.rename sigmaIdx := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [MvPolynomial.aeval_X, MvPolynomial.rename_X]
  rcases s with (j | l) | (j | l) <;> rfl

private theorem mapDomain_sigmaIdx_biIdx {n N : ℕ}
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Finsupp.mapDomain sigmaIdx (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) =
      Poly.biIdx (Sum.elim α (γ + δ)) (Sum.elim β 0) := by
  classical
  ext t
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases t with (j | l) | (j | l)
  · simp [sigmaIdx, Finsupp.single_apply, Poly.biIdx_inl]
  · simp [sigmaIdx, Finsupp.single_apply, Poly.biIdx_inl, Poly.biIdx_inr]
  · simp [sigmaIdx, Finsupp.single_apply, Poly.biIdx_inr]
  · simp [sigmaIdx, Poly.biIdx_inr]

private theorem exists_of_zcoeffParam_sig_ne_zero {n N : ℕ}
    {p : Poly (Fin n ⊕ Fin N)} {α β : Fin n → ℕ} {κ δ' : Fin N → ℕ}
    (hc : Poly.zcoeffParam (sig p) α β κ δ' ≠ 0) :
    δ' = 0 ∧ ∃ γ δ : Fin N → ℕ, γ + δ = κ ∧ Poly.zcoeffParam p α β γ δ ≠ 0 := by
  classical
  have hsum_ne :
      (∑ d ∈ p.support,
        (sig (MvPolynomial.monomial d (p.coeff d))).coeff
          (Poly.biIdx (Sum.elim α κ) (Sum.elim β δ'))) ≠ 0 := by
    rw [← MvPolynomial.coeff_sum, ← map_sum, ← p.as_sum]
    exact hc
  obtain ⟨d, hd_mem, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  let α₀ : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
  let β₀ : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
  let γ₀ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ₀ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hd_eq : d = Poly.biIdx (Sum.elim α₀ γ₀) (Sum.elim β₀ δ₀) := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hmon : sig (MvPolynomial.monomial d (p.coeff d)) =
      MvPolynomial.monomial (Poly.biIdx (Sum.elim α₀ (γ₀ + δ₀)) (Sum.elim β₀ 0)) (p.coeff d) := by
    rw [hd_eq, sig_eq_rename, MvPolynomial.rename_monomial, mapDomain_sigmaIdx_biIdx]
  rw [hmon, MvPolynomial.coeff_monomial] at hd_ne
  split_ifs at hd_ne with hbi
  · have hα : α₀ = α := funext fun j => by
      simpa [Poly.biIdx_inl] using congrArg (fun x => x (Sum.inl (Sum.inl j))) hbi
    have hκ : γ₀ + δ₀ = κ := funext fun l => by
      simpa [Poly.biIdx_inl] using congrArg (fun x => x (Sum.inl (Sum.inr l))) hbi
    have hβ : β₀ = β := funext fun j => by
      simpa [Poly.biIdx_inr] using congrArg (fun x => x (Sum.inr (Sum.inl j))) hbi
    have hδ' : (0 : Fin N → ℕ) = δ' := funext fun l => by
      simpa [Poly.biIdx_inr] using congrArg (fun x => x (Sum.inr (Sum.inr l))) hbi
    refine ⟨hδ'.symm, γ₀, δ₀, hκ, ?_⟩
    rw [Poly.zcoeffParam, Poly.zcoeff, ← hα, ← hβ, ← hd_eq]
    exact MvPolynomial.mem_support_iff.mp hd_mem
  · exact absurd rfl hd_ne

/-- The data "`Φ` normalizes `F`" of `c84:aux:W2-normalization`. -/
private def NormBody {n N p v : ℕ} (Ls : ParamWeight n) (F : ParamFamily n N p v)
    (Φ : Cn n × Cn N → Cn n) : Prop :=
  Φ ∈ Ls.kmaps N ∧
  ∃ (F' : ParamFamily n N p v) (f : Fin n → Poly (Fin n ⊕ Fin N)),
    F'.toParamData = F.toParamData.pullback Φ ∧
    F' ∈ Ls.homogFamily N p v ∧
    (∀ i : Fin n, i.val < v → IsZMixedParam (f i)) ∧
    (∀ i : Fin n, i.val ≤ p → DependsOnZParamFrom (p + 1) (f i)) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (f k) ∧
      ∀ (w : Cn n) (θ : Cn N),
        cplx (F'.r k) (w, θ) =
          ((2 * (w k).re : ℝ) : ℂ) + Poly.toFnParam (f k) (w, θ)) ∧
    (∀ (w : Cn n) (θ : Cn N),
      cplx (F'.r ⟨0, F'.hn⟩) (w, θ) =
        ((2 * (w ⟨0, F'.hn⟩).re +
          ∑ j : Fin p,
            ‖w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩‖ ^ 2 : ℝ) : ℂ) +
        Poly.toFnParam (f ⟨0, F'.hn⟩) (w, θ) +
        ∑ j : Fin p,
          ((2 * (w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩ *
            Poly.toFnParam
              (f ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩) (w, θ)).re : ℝ) : ℂ))

/-- Step 1: a normalizing map `Φ` of Prop. 5.22 with `Φ_θ ∈ 𝒦(Λ^♮)` for all `θ`
(Lemma 5.28, or Prop. 5.22 Supplement (d) when `ℬ_v(0)` is normalized). -/
private theorem exists_natural_normalizer {n N p v : ℕ}
    (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (F : ParamFamily n N p v) (hF : F ∈ Ls.homogFamily N p v)
    (hpsh : IsPshOn Set.univ (F.slice 0).r1)
    (Λnat : CnWeight n)
    (hnat1 : ∀ j : Fin n, j.val < v → Λnat j = Ls.lam j)
    (hnat2 : ∀ θ : Cn N,
      cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ HclassFn Λnat.recip 1 ∧
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        cplx ((F.slice θ).r k) ∈ HclassFn Λnat.recip (Ls.recip k))
    (hnat3 :
      v = n ∨
      (∃ hv : v < n,
        Ls.lam ⟨v - 1, by have := F.hpv; omega⟩ < Ls.lam ⟨v, hv⟩ ∧
        ∀ j k : Fin n, v ≤ j.val → v ≤ k.val → Ls.lam j = Ls.lam k → Λnat j = Λnat k) ∨
      (F.slice 0).IsNormalized) :
    ∃ Φ : Cn n × Cn N → Cn n, NormBody Ls F Φ ∧ ∀ θ : Cn N, paramSlice Φ θ ∈ Λnat.kmaps := by
  have hsplit :
      (v = n ∨
        ∃ hv : v < n,
          Ls.lam ⟨v - 1, by have := F.hpv; omega⟩ < Ls.lam ⟨v, hv⟩ ∧
          ∀ j k : Fin n, v ≤ j.val → v ≤ k.val → Ls.lam j = Ls.lam k → Λnat j = Λnat k) ∨
      (F.slice 0).IsNormalized := by
    rcases hnat3 with hvn | hgap | hnorm0
    · exact Or.inl (Or.inl hvn)
    · exact Or.inl (Or.inr hgap)
    · exact Or.inr hnorm0
  rcases hsplit with h12 | hnorm0
  · obtain ⟨a, G, M, M₀, C, A, Gk, Mk, d, ha', hb', hc', hli⟩ :=
      «structure» Ls h1 hp h3 F hF hpsh
    have ha : a ≠ 0 ∧ G ∈ Ls.hclass N 1 ∧ G.IsHolomorphicInZ ∧ DependsOnZParamFrom 1 G ∧
        (∀ α β γ δ, Poly.zcoeffParam G α β γ δ ≠ 0 → α ≠ 0) ∧
        M ∈ Ls.hclass N 1 ∧ DependsOnZParamFrom 1 M ∧ IsZMixedParam M ∧ M = Poly.conjPoly M ∧
        cplx (F.r ⟨0, F.hn⟩) =
          Poly.toFnParam
            (a • Poly.zParam ⟨0, F.hn⟩ + G +
              Poly.conjPoly (a • Poly.zParam ⟨0, F.hn⟩ + G) + M) :=
      ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.1, ha'.2.2.2.2.1,
       ha'.2.2.2.2.2.2.1, ha'.2.2.2.2.2.2.2.1, ha'.2.2.2.2.2.2.2.2.1,
       ha'.2.2.2.2.2.2.2.2.2.1, ha'.2.2.2.2.2.2.2.2.2.2.2.1⟩
    have hb : C.PosDef ∧ M₀ ∈ Ls.hclass N 1 ∧ DependsOnZParamFrom (p + 1) M₀ ∧
        IsZMixedParam M₀ ∧ M₀ = Poly.conjPoly M₀ ∧
        (∀ j : Fin p,
          A j ∈ Ls.hclass N (1 / 2) ∧
          DependsOnZParamFrom (p + 1) (A j) ∧
          ∀ α β γ δ, Poly.zcoeffParam (A j) α β γ δ ≠ 0 →
            ∃ k : Fin n, p + 1 ≤ k.val ∧ β k ≠ 0) ∧
        M =
          (∑ i : Fin p, ∑ j : Fin p,
            C i j •
              (Poly.zParam ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩ *
                Poly.zbarParam ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩)) +
          (∑ j : Fin p,
            (Poly.zParam ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩ * A j +
              Poly.zbarParam ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩ *
                Poly.conjPoly (A j))) +
          M₀ :=
      ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1,
       hb'.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2⟩
    have hc : (∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → d k j = 0) ∧
        ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          Gk k ∈ Ls.hclass N (Ls.recip k) ∧
          (Gk k).IsHolomorphicInZ ∧
          (∀ α β γ δ, Poly.zcoeffParam (Gk k) α β γ δ ≠ 0 → α ≠ 0) ∧
          Mk k ∈ Ls.hclass N (Ls.recip k) ∧
          IsZMixedParam (Mk k) ∧
          Mk k = Poly.conjPoly (Mk k) ∧
          DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (Gk k) ∧
          DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (Mk k) ∧
          DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
            (Gk k - ∑ j : Fin n, d k j • Poly.zParam j) ∧
          cplx (F.r k) = Poly.toFnParam (Gk k + Poly.conjPoly (Gk k) + Mk k) :=
      ⟨hc'.1, fun k hk1 hkv =>
        let h := hc'.2 k hk1 hkv
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
    obtain ⟨D, hD_diag, hD_unit, hD_ext⟩ := exists_block_completion Ls h3 hc.1 hli
    obtain ⟨B, hB_unit, _, hB_cong, _⟩ := Catlin.Cited.hermitianCongruence hb.1
    obtain ⟨_, _, _, K, H, hKH, _, hNorm⟩ :=
      (normalization Ls h1 hp h3 F hF hpsh).2.2 a G M M₀ C A Gk Mk d D B
        ha hb hc hD_diag hD_unit hD_ext hB_unit hB_cong
    have hNat := normalizationNatural Ls h1 hp h3 F hF hpsh a G M M₀ C A Gk Mk d D B K H
      ha hb hc hD_diag hD_unit hD_ext hB_unit hB_cong hKH Λnat hnat1 hnat2
      (h12.imp id Or.inl)
    exact ⟨_, hNorm, hNat⟩
  · obtain ⟨Φ, hNorm, _, _, _, hNat⟩ := (normalization Ls h1 hp h3 F hF hpsh).2.1 hnorm0
    exact ⟨Φ, hNorm, hNat Λnat hnat1 hnat2⟩

/-- Steps 2–5: `Υ := σ(Φ)` is jointly holomorphic, in `𝒦(Λ*)`, slice-wise in `𝒦(Λ^♮)` with
constant Jacobian determinant, and agrees with `Φ` on real parameters. -/
private theorem sigma_forward {n N : ℕ} (hN : 1 ≤ N) (Ls : ParamWeight n) (Λnat : CnWeight n)
    {Φ : Cn n × Cn N → Cn n} (hΦ : Φ ∈ Ls.kmaps N)
    (hnat : ∀ θ : Cn N, paramSlice Φ θ ∈ Λnat.kmaps) :
    ∃ Upsilon : Cn n × Cn N → Cn n,
      ((∀ k : Fin n, ∃ q ∈ Ls.hclass N (Ls.recip k),
          q.IsHolomorphic ∧ (fun x => Upsilon x k) = Poly.toFnParam q) ∧
        Upsilon ∈ Ls.kmaps N) ∧
      ((∀ θ : Cn N, paramSlice Upsilon θ ∈ Λnat.kmaps) ∧
        ∃ δ₀ : ℂ, δ₀ ≠ 0 ∧ ∀ θ : Cn N, (holJacMatrix (paramSlice Upsilon θ) 0).det = δ₀) ∧
      (∀ θ : Cn N, (∀ l : Fin N, (θ l).im = 0) → paramSlice Upsilon θ = paramSlice Φ θ) := by
  classical
  obtain ⟨⟨P, c, R, C₀, hP, hc, _, hC₀_eq, _, _, hC₀_unit, _⟩, _, _⟩ := KmapStructure Ls hΦ
  let q : Fin n → Poly (Fin n ⊕ Fin N) := fun k => sig (P k)
  let Upsilon : Cn n × Cn N → Cn n := fun x => Cn.mk fun k => Poly.toFnParam (q k) x
  -- Step 2: `q_k = σ(P_k)` is jointly holomorphic and in `ℋ(1/λ_k; Λ*)`.
  have hq_hom : ∀ k : Fin n, q k ∈ Ls.hclass N (Ls.recip k) := fun k =>
    (thetaSubstitution hN Ls (P k) 0 (Ls.recip k)).2.2.2.1 (hP k).1
  have hq_hol : ∀ k : Fin n, (q k).IsHolomorphic := fun k =>
    (thetaSubstitution hN Ls (P k) 0 (Ls.recip k)).2.2.1 (hP k).2.1
  have hq_fn : ∀ k : Fin n, (fun x => Upsilon x k) = Poly.toFnParam (q k) := fun k => by
    funext x
    simp [Upsilon]
  -- Step 3: `(K2*)` `Υ(0, θ) = 0`.
  have hΥ_zero : ∀ θ : Cn N, Upsilon (0, θ) = 0 := by
    intro θ
    apply Cn.ext
    intro k
    have hval : Upsilon (0, θ) k = Poly.toFn (Poly.slice (q k) θ) 0 := by
      rw [Poly.toFn_slice, paramSlice_apply]
    have hz0 : (0 : Cn n) k = 0 := by simp
    rw [hval, toFn_zero_eq_zcoeff, hz0]
    refine zcoeff_slice_eq_zero θ fun κ δ' => ?_
    by_contra hne
    obtain ⟨_, γ, δ, _, hPne⟩ := exists_of_zcoeffParam_sig_ne_zero hne
    apply hPne
    rw [(hP k).2.2.2.1]
    have hsum0 : Poly.zcoeffParam (∑ j : Fin n, c k j * Poly.zParam j) 0 0 γ δ = 0 := by
      have hs : Poly.zcoeffParam (∑ j : Fin n, c k j * Poly.zParam j) 0 0 γ δ =
          ∑ j : Fin n, Poly.zcoeffParam (c k j * Poly.zParam j) 0 0 γ δ := by
        simp [Poly.zcoeffParam, Poly.zcoeff]
      rw [hs]
      exact Finset.sum_eq_zero fun j _ =>
        zcoeff_mul_z_of_zero (c k j) (Sum.inl j) (A := Sum.elim 0 γ) (B := Sum.elim 0 δ) rfl
    have hR0 : Poly.zcoeffParam (R k) 0 0 γ δ = 0 := by
      rw [(hP k).2.2.2.2.2]
      simp
    have hadd : Poly.zcoeffParam ((∑ j : Fin n, c k j * Poly.zParam j) + R k) 0 0 γ δ =
        Poly.zcoeffParam (∑ j : Fin n, c k j * Poly.zParam j) 0 0 γ δ +
          Poly.zcoeffParam (R k) 0 0 γ δ := by
      simp [Poly.zcoeffParam, Poly.zcoeff]
    rw [hadd, hsum0, hR0, add_zero]
  -- Step 4: `(K3*)` block-triangular Jacobian with constant determinant `det C₀ ≠ 0`.
  have hsig_zParam : ∀ m : Fin n, sig (Poly.zParam m : Poly (Fin n ⊕ Fin N)) = Poly.zParam m := by
    intro m
    simp [sig, Poly.zParam, Poly.z]
  have hjac_entry : ∀ (θ : Cn N) (k j : Fin n),
      holJacMatrix (paramSlice Upsilon θ) 0 k j =
        Poly.zcoeff (Poly.slice (sig (c k j)) θ * Poly.z j) (Pi.single j 1) 0 := by
    intro θ k j
    rw [holJacMatrix_apply]
    have hfn_eq : (fun z : Cn n => paramSlice Upsilon θ z k) = Poly.toFn (Poly.slice (q k) θ) := by
      funext z
      simp [Upsilon]
    rw [hfn_eq, dz_toFn_zero]
    have hq_decomp : q k = (∑ m : Fin n, sig (c k m) * Poly.zParam m) + sig (R k) := by
      dsimp only [q]
      rw [(hP k).2.2.2.1, map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, hsig_zParam]
    have hsl_decomp : Poly.slice (q k) θ =
        (∑ m : Fin n, Poly.slice (sig (c k m)) θ * Poly.z m) + Poly.slice (sig (R k)) θ := by
      rw [hq_decomp, Poly.slice_add,
        show Poly.slice (∑ m : Fin n, sig (c k m) * Poly.zParam m) θ =
          ∑ m : Fin n, Poly.slice (sig (c k m) * Poly.zParam m) θ
          from map_sum (Poly.sliceHom θ) _ _]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Poly.slice_mul, Poly.slice_zParam]
    rw [hsl_decomp, Poly.zcoeff_add]
    have hR0 : Poly.zcoeff (Poly.slice (sig (R k)) θ) (Pi.single j 1) 0 = 0 := by
      refine zcoeff_slice_eq_zero θ fun κ δ' => ?_
      by_contra hne
      obtain ⟨_, γ, δ, _, hRne⟩ := exists_of_zcoeffParam_sig_ne_zero hne
      rw [(hP k).2.2.2.2.2] at hRne
      have hnot : ¬ (2 ≤ (∑ i : Fin n, (Pi.single j 1 : Fin n → ℕ) i) +
          ∑ i : Fin n, (0 : Fin n → ℕ) i) := by
        simp [Pi.single_apply]
      simp only [hnot, ↓reduceIte] at hRne
      exact hRne rfl
    rw [hR0, add_zero]
    have hsum_zc : Poly.zcoeff (∑ m : Fin n, Poly.slice (sig (c k m)) θ * Poly.z m)
        (Pi.single j 1) 0 =
        ∑ m : Fin n, Poly.zcoeff (Poly.slice (sig (c k m)) θ * Poly.z m) (Pi.single j 1) 0 := by
      simp [Poly.zcoeff]
    rw [hsum_zc, Finset.sum_eq_single j]
    · intro m _ hmj
      exact zcoeff_mul_z_of_zero _ m (by simp [hmj])
    · intro hj_abs
      exact absurd (Finset.mem_univ j) hj_abs
  have hdet : ∀ θ : Cn N, (holJacMatrix (paramSlice Upsilon θ) 0).det = C₀.det := by
    intro θ
    refine Catlin.Cited.det_eq_of_blockTriangular_blockDiag (b := Ls.lam) ?_ ?_ ?_
    · intro k j hjk
      rw [hjac_entry θ k j, (hc k j).2.2.2.1 hjk, map_zero, Poly.slice_zero_poly, zero_mul,
        Poly.zcoeff_zero]
    · intro k j hkj
      exact (hC₀_eq k j).2 (Ne.symm hkj)
    · intro k j hkj
      rw [hjac_entry θ k j, (hC₀_eq k j).1 hkj.symm, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Poly.slice_C, ← MvPolynomial.smul_eq_C_mul,
        Poly.zcoeff_smul, zcoeff_z, ite_true ⟨rfl, rfl⟩, mul_one]
  have hC₀_det_ne : C₀.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det C₀).mp hC₀_unit)
  have hΥK : Upsilon ∈ Ls.kmaps N :=
    ⟨fun k => ⟨q k, hq_hom k, (hq_hol k).isHolomorphicInZ, hq_fn k⟩,
      hΥ_zero, fun θ => by rw [hdet θ]; exact hC₀_det_ne⟩
  -- Step 5: slice membership `Υ_θ ∈ 𝒦(Λ^♮)` and agreement on real `θ`.
  have hΥnat : ∀ θ : Cn N, paramSlice Upsilon θ ∈ Λnat.kmaps := by
    intro θ
    rw [CnWeight.kmaps, mem_Kmaps_iff_det_ne_zero]
    refine ⟨fun k => ?_, by rw [hdet θ]; exact hC₀_det_ne⟩
    have hP_sl : ∀ θ' : Cn N, Poly.slice (P k) θ' ∈ Hclass Λnat.recip (Λnat.recip k) := by
      intro θ'
      obtain ⟨p_θ, hp_hom, _, hp_fn⟩ := (hnat θ').1 k
      have hfn_eq : Poly.toFn (Poly.slice (P k) θ') = Poly.toFn p_θ := by
        funext z
        rw [Poly.toFn_slice, paramSlice_apply, ← congrFun (hP k).2.2.1 (z, θ'), ← hp_fn]
      rwa [Poly.toFn_injective hfn_eq]
    have hq_sl : Poly.slice (q k) θ ∈ Hclass Λnat.recip (Λnat.recip k) :=
      (thetaSubstitution hN Ls (P k) 0 (Λnat.recip k)).2.2.2.2.1 Λnat hP_sl θ
    refine ⟨Poly.slice (q k) θ, hq_sl, (hq_hol k).isHolomorphicInZ.slice θ, ?_⟩
    funext z
    simp [Upsilon]
  have hreal : ∀ θ : Cn N, (∀ l : Fin N, (θ l).im = 0) →
      paramSlice Upsilon θ = paramSlice Φ θ := by
    intro θ hθ
    funext w
    apply Cn.ext
    intro k
    rw [paramSlice_apply, paramSlice_apply, congrFun (hq_fn k) (w, θ),
      congrFun (hP k).2.2.1 (w, θ)]
    exact (thetaSubstitution hN Ls (P k) 0 0).1 w θ hθ
  exact ⟨Upsilon, ⟨fun k => ⟨q k, hq_hom k, hq_hol k, hq_fn k⟩, hΥK⟩,
    ⟨hΥnat, C₀.det, hC₀_det_ne, hdet⟩, hreal⟩

/-- Step 7: the fibrewise inverse of `Υ` is in `𝒦(Λ*)` and jointly holomorphic. -/
private theorem sigma_inverse {n N : ℕ} (Ls : ParamWeight n) {Υ : Cn n × Cn N → Cn n}
    (hpoly : ∀ k : Fin n, ∃ q ∈ Ls.hclass N (Ls.recip k),
      q.IsHolomorphic ∧ (fun x => Υ x k) = Poly.toFnParam q)
    (hK : Υ ∈ Ls.kmaps N) :
    kmapInv Υ ∈ Ls.kmaps N ∧
    (∀ k : Fin n, ∃ q ∈ Ls.hclass N (Ls.recip k),
      q.IsHolomorphic ∧ (fun x => kmapInv Υ x k) = Poly.toFnParam q) ∧
    (∀ (z : Cn n) (θ : Cn N), Υ (kmapInv Υ (z, θ), θ) = z) ∧
    (∀ (w : Cn n) (θ : Cn N), kmapInv Υ (Υ (w, θ), θ) = w) := by
  classical
  obtain ⟨Ψ, hΨK, hR, hL, _, rfl, _⟩ := KmapInv Ls hK
  choose p hp_hom hp_hol hp_fn using hpoly
  choose q hq_hom hq_holZ hq_fn using hΨK.1
  have hInv : ∀ x : Cn n × Cn N, ∀ k : Fin n,
      Poly.toFnParam (p k) (Cn.mk (fun i => Poly.toFnParam (q i) x), x.2) = x.1 k := by
    rintro ⟨z, θ⟩ k
    have hmk : Cn.mk (fun i => Poly.toFnParam (q i) (z, θ)) = kmapInv Υ (z, θ) := by
      apply Cn.ext
      intro i
      simpa using (congrFun (hq_fn i) (z, θ)).symm
    rw [hmk, ← congrFun (hp_fn k) (kmapInv Υ (z, θ), θ), hR z θ]
  have hq_hol : ∀ i : Fin n, (q i).IsHolomorphic :=
    Poly.isHolomorphic_of_fiber_right_inv hp_hol hq_holZ hInv
  exact ⟨hΨK, fun k => ⟨q k, hq_hom k, hq_hol k, hq_fn k⟩, hR, hL⟩

/-- Step 8: `F(w, θ) = (Υ(w, θ), θ)` is a biholomorphism of `ℂ^{n+N}` and preserves
plurisubharmonicity. -/
private theorem biholo_psh {n N : ℕ} (hm : 1 ≤ n + N) {Υ Ψ : Cn n × Cn N → Cn n}
    (hΥ : ∀ k : Fin n, ∃ q : Poly (Fin n ⊕ Fin N),
      q.IsHolomorphic ∧ (fun x => Υ x k) = Poly.toFnParam q)
    (hΨ : ∀ k : Fin n, ∃ q : Poly (Fin n ⊕ Fin N),
      q.IsHolomorphic ∧ (fun x => Ψ x k) = Poly.toFnParam q)
    (hR : ∀ (z : Cn n) (θ : Cn N), Υ (Ψ (z, θ), θ) = z)
    (hL : ∀ (w : Cn n) (θ : Cn N), Ψ (Υ (w, θ), θ) = w) :
    IsBiholomorphOn
        (fun y : Cn (n + N) =>
          paramEquiv (Υ (paramEquiv.symm y), (paramEquiv.symm y).2))
        Set.univ Set.univ ∧
      ∀ r : Cn n × Cn N → ℝ, IsPshParam r → IsPshParam (fun x => r (Υ x, x.2)) := by
  have hΥ_diff : Differentiable ℂ Υ := by
    intro x
    rw [differentiableAt_complex_param_cn_iff]
    intro k
    obtain ⟨q, hq, heq⟩ := hΥ k
    rw [heq]
    exact hq.differentiable_toFnParam x
  have hΨ_diff : Differentiable ℂ Ψ := by
    intro x
    rw [differentiableAt_complex_param_cn_iff]
    intro k
    obtain ⟨q, hq, heq⟩ := hΨ k
    rw [heq]
    exact hq.differentiable_toFnParam x
  let Fbig : Cn (n + N) → Cn (n + N) :=
    fun y => paramEquiv (Υ (paramEquiv.symm y), (paramEquiv.symm y).2)
  let Gbig : Cn (n + N) → Cn (n + N) :=
    fun y => paramEquiv (Ψ (paramEquiv.symm y), (paramEquiv.symm y).2)
  have hF_diff : Differentiable ℂ Fbig := by
    intro y
    have h1 : DifferentiableAt ℂ (fun y' : Cn (n + N) => Υ (paramEquiv.symm y')) y :=
      (hΥ_diff _).comp y paramEquiv.symm.differentiableAt
    have h2 : DifferentiableAt ℂ (fun y' : Cn (n + N) => (paramEquiv.symm y').2) y :=
      (ContinuousLinearMap.snd ℂ (Cn n) (Cn N)).differentiableAt.comp y
        paramEquiv.symm.differentiableAt
    exact paramEquiv.differentiableAt.comp y (h1.hasFDerivAt.prodMk h2.hasFDerivAt).differentiableAt
  have hG_diff : Differentiable ℂ Gbig := by
    intro y
    have h1 : DifferentiableAt ℂ (fun y' : Cn (n + N) => Ψ (paramEquiv.symm y')) y :=
      (hΨ_diff _).comp y paramEquiv.symm.differentiableAt
    have h2 : DifferentiableAt ℂ (fun y' : Cn (n + N) => (paramEquiv.symm y').2) y :=
      (ContinuousLinearMap.snd ℂ (Cn n) (Cn N)).differentiableAt.comp y
        paramEquiv.symm.differentiableAt
    exact paramEquiv.differentiableAt.comp y (h1.hasFDerivAt.prodMk h2.hasFDerivAt).differentiableAt
  have hGF : ∀ w : Cn (n + N), Gbig (Fbig w) = w := by
    intro w
    dsimp only [Fbig, Gbig]
    rw [paramEquiv.symm_apply_apply]
    have hw : paramEquiv.symm w = ((paramEquiv.symm w).1, (paramEquiv.symm w).2) := rfl
    conv_lhs => rw [hw, hL]
    exact paramEquiv.apply_symm_apply w
  have hFG : ∀ z : Cn (n + N), Fbig (Gbig z) = z := by
    intro z
    dsimp only [Fbig, Gbig]
    rw [paramEquiv.symm_apply_apply]
    have hz : paramEquiv.symm z = ((paramEquiv.symm z).1, (paramEquiv.symm z).2) := rfl
    conv_lhs => rw [hz, hR]
    exact paramEquiv.apply_symm_apply z
  have hbiholo : IsBiholomorphOn Fbig Set.univ Set.univ :=
    ⟨isOpen_univ, isOpen_univ, hF_diff.differentiableOn, Set.mapsTo_univ _ _,
      Gbig, hG_diff.differentiableOn, Set.mapsTo_univ _ _,
      fun w _ => hGF w, fun z _ => hFG z⟩
  refine ⟨hbiholo, fun r hr => ?_⟩
  have hpsh' : IsPshOn Set.univ ((r ∘ paramEquiv.symm) ∘ Fbig) :=
    ((pshOps hm).1 hr).1 hbiholo
  have hcomp_eq : (r ∘ paramEquiv.symm) ∘ Fbig = (fun x => r (Υ x, x.2)) ∘ paramEquiv.symm := by
    funext y
    simp [Fbig]
  simpa [IsPshParam, hcomp_eq] using hpsh'

/-- Step 9 (e): the inverted quantities `a`, `C`, `D_μ` are constant in `θ` and nondegenerate. -/
private theorem nondegeneracy {n N p v : ℕ}
    (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (F : ParamFamily n N p v) (hF : F ∈ Ls.homogFamily N p v)
    (hpsh : IsPshOn Set.univ (F.slice 0).r1) :
    (∃ a : ℂ, a ≠ 0 ∧ ∀ θ : Cn N, dz ⟨0, F.hn⟩ (cplx (F.slice θ).r1) 0 = a) ∧
      (∃ C : Matrix (Fin p) (Fin p) ℂ, C.PosDef ∧
        ∀ (θ : Cn N) (i j : Fin p),
          dz ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩
            (dzbar ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩
              (cplx (F.slice θ).r1)) 0 = C i j) ∧
      (∃ D : Matrix (Fin n) (Fin n) ℂ,
        LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) D ∧
        IsUnit D ∧
        ∀ (θ : Cn N) (k : Fin n), p + 1 ≤ k.val → k.val < v →
          ∀ j : Fin n, Ls.lam j = Ls.lam k →
            dz j (cplx ((F.slice θ).r k)) 0 = D k j) := by
  classical
  obtain ⟨a, G, M, M₀, C, A, Gk, Mk, d, ha', hb', hc', hli⟩ :=
    «structure» Ls h1 hp h3 F hF hpsh
  let i₀ : Fin n := ⟨0, F.hn⟩
  let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩
  have hidxP_inj : Function.Injective idxP := fun i₁ i₂ h => by
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only [idxP] at hv
    omega
  have ha_ne : a ≠ 0 := ha'.1
  have hG_hol : G.IsHolomorphicInZ := ha'.2.2.1
  have hG_dep : DependsOnZParamFrom 1 G := ha'.2.2.2.1
  have hM_mix : IsZMixedParam M := ha'.2.2.2.2.2.2.2.2.1
  have hr1_eq : cplx (F.r i₀) =
      Poly.toFnParam
        (a • Poly.zParam i₀ + G + Poly.conjPoly (a • Poly.zParam i₀ + G) + M) :=
    ha'.2.2.2.2.2.2.2.2.2.2.2.1
  have hC_pos : C.PosDef := hb'.1
  have hM₀_dep : DependsOnZParamFrom (p + 1) M₀ := hb'.2.2.1
  have hA_props := hb'.2.2.2.2.2.2.1
  have hM_eq : M =
      (∑ i : Fin p, ∑ j : Fin p, C i j • (Poly.zParam (idxP i) * Poly.zbarParam (idxP j))) +
      (∑ j : Fin p,
        (Poly.zParam (idxP j) * A j + Poly.zbarParam (idxP j) * Poly.conjPoly (A j))) +
      M₀ := hb'.2.2.2.2.2.2.2
  let P₁ : Poly (Fin n ⊕ Fin N) := a • Poly.zParam i₀ + G
  have hP₁_hol : P₁.IsHolomorphicInZ := by
    have haC : (a • Poly.zParam i₀ : Poly (Fin n ⊕ Fin N)) =
        MvPolynomial.C a * Poly.zParam i₀ := MvPolynomial.smul_eq_C_mul _ _
    dsimp only [P₁]
    rw [haC]
    exact ((Poly.isHolomorphicInZ_C a).mul (Poly.isHolomorphicInZ_zParam i₀)).add hG_hol
  have hr1_slice : ∀ θ : Cn N,
      cplx (F.slice θ).r1 = Poly.toFn (Poly.slice (P₁ + Poly.conjPoly P₁ + M) θ) := by
    intro θ
    funext z
    rw [Poly.toFn_slice]
    exact congrFun hr1_eq (z, θ)
  have hsingle_ne : ∀ m : Fin n, (Pi.single m 1 : Fin n → ℕ) ≠ 0 := by
    intro m h0
    have := congrFun h0 m
    simp at this
  refine ⟨⟨a, ha_ne, ?_⟩, ⟨C, hC_pos, ?_⟩, ?_⟩
  · -- Conjunct 1: `∂_{z_1} r_1(0, θ) = a`.
    intro θ
    rw [hr1_slice θ, dz_toFn_zero, Poly.slice_add, Poly.slice_add, Poly.zcoeff_add, Poly.zcoeff_add]
    have hconj0 : Poly.zcoeff (Poly.slice (Poly.conjPoly P₁) θ) (Pi.single i₀ 1) 0 = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      change Poly.zcoeff (Poly.conjPoly P₁) (Sum.elim (Pi.single i₀ 1) γ) (Sum.elim 0 δ) = 0
      rw [Poly.zcoeff_conjPoly]
      have h0 : Poly.zcoeffParam P₁ 0 (Pi.single i₀ 1) δ γ = 0 := by
        by_contra hc
        exact hsingle_ne i₀ (hP₁_hol 0 (Pi.single i₀ 1) δ γ hc)
      simpa [Poly.zcoeffParam] using h0
    have hM0 : Poly.zcoeff (Poly.slice M θ) (Pi.single i₀ 1) 0 = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      by_contra hc
      exact (hM_mix (Pi.single i₀ 1) 0 γ δ hc).2 rfl
    have hG0 : Poly.zcoeff (Poly.slice G θ) (Pi.single i₀ 1) 0 = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      by_contra hc
      have hi₀ := (hG_dep (Pi.single i₀ 1) 0 γ δ hc i₀ (by simp [i₀])).1
      simp at hi₀
    have hP₁_val : Poly.zcoeff (Poly.slice P₁ θ) (Pi.single i₀ 1) 0 = a := by
      dsimp only [P₁]
      rw [Poly.slice_add, slice_smul, Poly.slice_zParam, Poly.zcoeff_add,
        Poly.zcoeff_smul, zcoeff_z, ite_true ⟨rfl, rfl⟩, mul_one, hG0, add_zero]
    rw [hP₁_val, hconj0, hM0, add_zero, add_zero]
  · -- Conjunct 2: `∂_{z_{i+2}} ∂_{z̄_{j+2}} r_1(0, θ) = C i j`.
    intro θ i j
    change dz (idxP i) (dzbar (idxP j) (cplx (F.slice θ).r1)) 0 = C i j
    rw [hr1_slice θ, dz_dzbar_toFn_zero, Poly.slice_add, Poly.slice_add,
      Poly.zcoeff_add, Poly.zcoeff_add]
    have hP₁_0 : Poly.zcoeff (Poly.slice P₁ θ) (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      by_contra hc
      exact hsingle_ne (idxP j) (hP₁_hol (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) γ δ hc)
    have hconj_0 : Poly.zcoeff (Poly.slice (Poly.conjPoly P₁) θ)
        (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      change Poly.zcoeff (Poly.conjPoly P₁)
        (Sum.elim (Pi.single (idxP i) 1) γ) (Sum.elim (Pi.single (idxP j) 1) δ) = 0
      rw [Poly.zcoeff_conjPoly]
      have h0 : Poly.zcoeffParam P₁ (Pi.single (idxP j) 1) (Pi.single (idxP i) 1) δ γ = 0 := by
        by_contra hc
        exact hsingle_ne (idxP i) (hP₁_hol (Pi.single (idxP j) 1) (Pi.single (idxP i) 1) δ γ hc)
      simpa [Poly.zcoeffParam] using h0
    rw [hP₁_0, hconj_0, add_zero, zero_add, hM_eq, Poly.slice_add, Poly.slice_add,
      Poly.zcoeff_add, Poly.zcoeff_add]
    have hM₀_0 : Poly.zcoeff (Poly.slice M₀ θ)
        (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      by_contra hc
      have hnot : idxP i ∉ {m : Fin n | p + 1 ≤ m.val} := by
        simp only [Set.mem_ofPred_eq, idxP]
        omega
      have hi := (hM₀_dep (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) γ δ hc (idxP i) hnot).1
      simp at hi
    have hA_van : ∀ (m u w : Fin p) (γ δ : Fin N → ℕ),
        Poly.zcoeffParam (Poly.zParam (idxP m) * A m)
          (Pi.single (idxP u) 1) (Pi.single (idxP w) 1) γ δ = 0 := by
      intro m u w γ δ
      refine zcoeffParam_zParam_mul_eq_zero_of_beta (idxP m) (A m) fun α' => ?_
      by_contra hc
      obtain ⟨k, hk_ge, hβk⟩ := (hA_props m).2.2 α' (Pi.single (idxP w) 1) γ δ hc
      have hkw : k ≠ idxP w := by
        intro h
        subst h
        dsimp only [idxP] at hk_ge
        omega
      exact hβk (by simp [hkw])
    have hSA_0 : Poly.zcoeff
        (Poly.slice (∑ m : Fin p,
          (Poly.zParam (idxP m) * A m + Poly.zbarParam (idxP m) * Poly.conjPoly (A m))) θ)
        (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      have hsum : Poly.zcoeffParam
          (∑ m : Fin p,
            (Poly.zParam (idxP m) * A m + Poly.zbarParam (idxP m) * Poly.conjPoly (A m)))
          (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) γ δ =
          ∑ m : Fin p,
            (Poly.zcoeffParam (Poly.zParam (idxP m) * A m)
              (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) γ δ +
            Poly.zcoeffParam (Poly.zbarParam (idxP m) * Poly.conjPoly (A m))
              (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) γ δ) := by
        simp [Poly.zcoeffParam, Poly.zcoeff]
      rw [hsum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [hA_van m i j γ δ, zero_add]
      have hconj_eq : Poly.zbarParam (idxP m) * Poly.conjPoly (A m) =
          Poly.conjPoly (Poly.zParam (idxP m) * A m) := by
        simp [Poly.zParam, Poly.zbarParam]
      rw [hconj_eq]
      change Poly.zcoeff (Poly.conjPoly (Poly.zParam (idxP m) * A m))
        (Sum.elim (Pi.single (idxP i) 1) γ) (Sum.elim (Pi.single (idxP j) 1) δ) = 0
      rw [Poly.zcoeff_conjPoly]
      simpa [Poly.zcoeffParam] using hA_van m j i δ γ
    rw [hSA_0, hM₀_0, add_zero, add_zero]
    let cEntry : Fin p → Fin p → ℂ := fun i' j' => C i' j'
    have hsl_C : Poly.slice
        (∑ i' : Fin p, ∑ j' : Fin p,
          cEntry i' j' • (Poly.zParam (idxP i') * Poly.zbarParam (idxP j'))) θ =
        ∑ i' : Fin p, ∑ j' : Fin p,
          cEntry i' j' • (Poly.z (idxP i') * Poly.zbar (idxP j')) := by
      rw [show Poly.slice
          (∑ i' : Fin p, ∑ j' : Fin p,
            cEntry i' j' • (Poly.zParam (idxP i') * Poly.zbarParam (idxP j'))) θ =
          ∑ i' : Fin p, Poly.slice
            (∑ j' : Fin p, cEntry i' j' • (Poly.zParam (idxP i') * Poly.zbarParam (idxP j'))) θ
          from map_sum (Poly.sliceHom θ) _ _]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [show Poly.slice
          (∑ j' : Fin p, cEntry i' j' • (Poly.zParam (idxP i') * Poly.zbarParam (idxP j'))) θ =
          ∑ j' : Fin p, Poly.slice
            (cEntry i' j' • (Poly.zParam (idxP i') * Poly.zbarParam (idxP j'))) θ
          from map_sum (Poly.sliceHom θ) _ _]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [slice_smul, Poly.slice_mul, Poly.slice_zParam, Poly.slice_zbarParam]
    change Poly.zcoeff (Poly.slice
        (∑ i' : Fin p, ∑ j' : Fin p,
          cEntry i' j' • (Poly.zParam (idxP i') * Poly.zbarParam (idxP j'))) θ)
        (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = cEntry i j
    rw [hsl_C]
    have hzc_C : Poly.zcoeff
        (∑ i' : Fin p, ∑ j' : Fin p, cEntry i' j' • (Poly.z (idxP i') * Poly.zbar (idxP j')))
        (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) =
        ∑ i' : Fin p, ∑ j' : Fin p,
          cEntry i' j' * Poly.zcoeff (Poly.z (idxP i') * Poly.zbar (idxP j'))
            (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) := by
      simp [Poly.zcoeff]
    rw [hzc_C]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [zcoeff_z_mul_zbar, ite_true ⟨rfl, rfl⟩, mul_one]
      · intro j' _ hj'
        have hne : ¬ (idxP i = idxP i ∧ idxP j = idxP j') := fun h => hj' (hidxP_inj h.2).symm
        rw [zcoeff_z_mul_zbar, ite_false hne, mul_zero]
      · intro hj_abs
        exact absurd (Finset.mem_univ j) hj_abs
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hne : ¬ (idxP i = idxP i' ∧ idxP j = idxP j') := fun h => hi' (hidxP_inj h.1).symm
      rw [zcoeff_z_mul_zbar, ite_false hne, mul_zero]
    · intro hi_abs
      exact absurd (Finset.mem_univ i) hi_abs
  · -- Conjunct 3: completed block-diagonal matrix `D` with `∂_{z_j} r_k(0, θ) = D k j`.
    obtain ⟨D, hD_diag, hD_unit, hD_ext⟩ := exists_block_completion Ls h3 hc'.1 hli
    refine ⟨D, hD_diag, hD_unit, fun θ k hk1 hkv j hjk => ?_⟩
    have hk := hc'.2 k hk1 hkv
    have hGk_hol : (Gk k).IsHolomorphicInZ := hk.2.1
    have hMk_mix : IsZMixedParam (Mk k) := hk.2.2.2.2.2.1
    have hGlin_dep : DependsOnZParam {m : Fin n | Ls.lam k < Ls.lam m}
        (Gk k - ∑ m : Fin n, d k m • Poly.zParam m) := hk.2.2.2.2.2.2.2.2.2.2.1
    have hrk_eq : cplx (F.r k) = Poly.toFnParam (Gk k + Poly.conjPoly (Gk k) + Mk k) :=
      hk.2.2.2.2.2.2.2.2.2.2.2.1
    have hrk_slice : cplx ((F.slice θ).r k) =
        Poly.toFn (Poly.slice (Gk k + Poly.conjPoly (Gk k) + Mk k) θ) := by
      funext z
      rw [Poly.toFn_slice]
      exact congrFun hrk_eq (z, θ)
    rw [hrk_slice, dz_toFn_zero, Poly.slice_add, Poly.slice_add, Poly.zcoeff_add, Poly.zcoeff_add]
    have hconj0 : Poly.zcoeff (Poly.slice (Poly.conjPoly (Gk k)) θ) (Pi.single j 1) 0 = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      change Poly.zcoeff (Poly.conjPoly (Gk k)) (Sum.elim (Pi.single j 1) γ) (Sum.elim 0 δ) = 0
      rw [Poly.zcoeff_conjPoly]
      have h0 : Poly.zcoeffParam (Gk k) 0 (Pi.single j 1) δ γ = 0 := by
        by_contra hc
        exact hsingle_ne j (hGk_hol 0 (Pi.single j 1) δ γ hc)
      simpa [Poly.zcoeffParam] using h0
    have hMk0 : Poly.zcoeff (Poly.slice (Mk k) θ) (Pi.single j 1) 0 = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      by_contra hc
      exact (hMk_mix (Pi.single j 1) 0 γ δ hc).2 rfl
    rw [hconj0, hMk0, add_zero, add_zero]
    have hGk_split : Gk k =
        (∑ m : Fin n, d k m • Poly.zParam m) + (Gk k - ∑ m : Fin n, d k m • Poly.zParam m) := by
      abel
    rw [hGk_split, Poly.slice_add, Poly.zcoeff_add]
    have hrem0 : Poly.zcoeff
        (Poly.slice (Gk k - ∑ m : Fin n, d k m • Poly.zParam m) θ) (Pi.single j 1) 0 = 0 := by
      refine zcoeff_slice_eq_zero θ fun γ δ => ?_
      by_contra hc
      have hj_not : j ∉ {m : Fin n | Ls.lam k < Ls.lam m} := by
        simp [Set.mem_ofPred_eq, hjk]
      have hj0 := (hGlin_dep (Pi.single j 1) 0 γ δ hc j hj_not).1
      simp at hj0
    rw [hrem0, add_zero]
    let dRow : Fin n → ℂ := fun m => d k m
    have hsl_lin : Poly.slice (∑ m : Fin n, dRow m • Poly.zParam m) θ =
        ∑ m : Fin n, dRow m • Poly.z m := by
      rw [show Poly.slice (∑ m : Fin n, dRow m • Poly.zParam m) θ =
          ∑ m : Fin n, Poly.slice (dRow m • Poly.zParam m) θ from map_sum (Poly.sliceHom θ) _ _]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [slice_smul, Poly.slice_zParam]
    have hzc_lin : Poly.zcoeff (∑ m : Fin n, dRow m • Poly.z m) (Pi.single j 1) 0 =
        ∑ m : Fin n, dRow m * Poly.zcoeff (Poly.z m) (Pi.single j 1) 0 := by
      simp [Poly.zcoeff]
    change Poly.zcoeff (Poly.slice (∑ m : Fin n, dRow m • Poly.zParam m) θ) (Pi.single j 1) 0 =
      D k j
    rw [hsl_lin, hzc_lin, Finset.sum_eq_single j]
    · rw [zcoeff_z, ite_true ⟨rfl, rfl⟩, mul_one]
      exact (hD_ext k hk1 hkv j).symm
    · intro m _ hmj
      have hne : ¬ ((Pi.single j 1 : Fin n → ℕ) = Pi.single m 1 ∧ (0 : Fin n → ℕ) = 0) := by
        rintro ⟨heq, _⟩
        have h1 := congrFun heq j
        simp [hmj.symm] at h1
      rw [zcoeff_z, ite_false hne, mul_zero]
    · intro hj_abs
      exact absurd (Finset.mem_univ j) hj_abs

/-- [c84:aux:W2-normalize-holomorphic-param] Under conditions `(♮1)`–`(♮3)` on `Λ^♮`, the
normalizing map of `ℬ_v ∈ ℋ_{p,n-v}(Λ*)` (`N ≥ 1`, `r_1(·, 0)` plurisubharmonic) can be chosen as
`Υ ∈ 𝒦(Λ*)` jointly holomorphic in `(w, θ)` with `Υ_θ ∈ 𝒦(Λ^♮)` for all `θ ∈ ℂᴺ`, normalizing all
real slices `θ ∈ ℝᴺ` and inducing a global biholomorphism `(w, θ) ↦ (Υ(w, θ), θ)`. -/
theorem normalizeHolomorphicParam {n N p v : ℕ} (hN : 1 ≤ N)
    (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (F : ParamFamily n N p v) (hF : F ∈ Ls.homogFamily N p v)
    (hpsh : IsPshOn Set.univ (F.slice 0).r1)
    (Λnat : CnWeight n)
    (hnat1 : ∀ j : Fin n, j.val < v → Λnat j = Ls.lam j)
    (hnat2 : ∀ θ : Cn N,
      cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ HclassFn Λnat.recip 1 ∧
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        cplx ((F.slice θ).r k) ∈ HclassFn Λnat.recip (Ls.recip k))
    (hnat3 :
      v = n ∨
      (∃ hv : v < n,
        Ls.lam ⟨v - 1, by have := F.hpv; omega⟩ < Ls.lam ⟨v, hv⟩ ∧
        ∀ j k : Fin n, v ≤ j.val → v ≤ k.val → Ls.lam j = Ls.lam k → Λnat j = Λnat k) ∨
      (F.slice 0).IsNormalized) :
    ∃ Upsilon : Cn n × Cn N → Cn n,
      ((∀ k : Fin n, ∃ q ∈ Ls.hclass N (Ls.recip k),
          q.IsHolomorphic ∧ (fun x => Upsilon x k) = Poly.toFnParam q) ∧
        Upsilon ∈ Ls.kmaps N) ∧
      ((∀ θ : Cn N, paramSlice Upsilon θ ∈ Λnat.kmaps) ∧
        ∃ δ₀ : ℂ, δ₀ ≠ 0 ∧ ∀ θ : Cn N, (holJacMatrix (paramSlice Upsilon θ) 0).det = δ₀) ∧
      ((∃ Φ ∈ Ls.kmaps N,
          (∃ (F' : ParamFamily n N p v) (f : Fin n → Poly (Fin n ⊕ Fin N)),
            F'.toParamData = F.toParamData.pullback Φ ∧
            F' ∈ Ls.homogFamily N p v ∧
            F'.IsNormalized ∧
            (∀ i : Fin n, i.val < v → IsZMixedParam (f i)) ∧
            (∀ i : Fin n, i.val ≤ p → DependsOnZParamFrom (p + 1) (f i)) ∧
            (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
              DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (f k) ∧
              ∀ (w : Cn n) (θ : Cn N),
                cplx (F'.r k) (w, θ) =
                  ((2 * (w k).re : ℝ) : ℂ) + Poly.toFnParam (f k) (w, θ)) ∧
            (∀ (w : Cn n) (θ : Cn N),
              cplx (F'.r ⟨0, F'.hn⟩) (w, θ) =
                ((2 * (w ⟨0, F'.hn⟩).re +
                  ∑ j : Fin p,
                    ‖w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩‖ ^ 2 : ℝ) : ℂ) +
                Poly.toFnParam (f ⟨0, F'.hn⟩) (w, θ) +
                ∑ j : Fin p,
                  ((2 * (w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩ *
                    Poly.toFnParam
                      (f ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩)
                      (w, θ)).re : ℝ) : ℂ))) ∧
          ∀ θ : Cn N, (∀ l : Fin N, (θ l).im = 0) →
            paramSlice Upsilon θ = paramSlice Φ θ) ∧
        (∀ θ : Cn N, (∀ l : Fin N, (θ l).im = 0) →
          Normalized p v ((F.toParamData.pullback Upsilon).sliceData θ)) ∧
        (∀ (Wnat : Weight n) (hfin : Wnat.IsFinite),
          IsStandardWeight p Wnat →
          Λnat = CnWeight.ofWeight hfin →
          (∀ θ : Cn N, F.slice θ ∈ HomogeneousSystem p v Wnat) →
          (∀ θ : Cn N, (∀ l : Fin N, (θ l).im = 0) → IsPshOn Set.univ (F.slice θ).r1) →
          ∀ θ : Cn N, (∀ l : Fin N, (θ l).im = 0) →
            ∃ B' ∈ NormalizedSystem p v Wnat,
              B'.toBoundaryData =
                (F.slice θ).toBoundaryData.pullback (paramSlice Upsilon θ))) ∧
      (kmapInv Upsilon ∈ Ls.kmaps N ∧
        (∀ k : Fin n, ∃ q ∈ Ls.hclass N (Ls.recip k),
          q.IsHolomorphic ∧ (fun x => kmapInv Upsilon x k) = Poly.toFnParam q) ∧
        IsBiholomorphOn
          (fun y : Cn (n + N) =>
            paramEquiv (Upsilon (paramEquiv.symm y), (paramEquiv.symm y).2))
          Set.univ Set.univ ∧
        (IsPshParam (F.r ⟨0, F.hn⟩) →
          IsPshParam (fun x => F.r ⟨0, F.hn⟩ (Upsilon x, x.2))) ∧
        (∃ F'' ∈ Ls.homogFamily N p v,
          F''.toParamData = F.toParamData.pullback Upsilon)) ∧
      ((∃ a : ℂ, a ≠ 0 ∧ ∀ θ : Cn N, dz ⟨0, F.hn⟩ (cplx (F.slice θ).r1) 0 = a) ∧
        (∃ C : Matrix (Fin p) (Fin p) ℂ, C.PosDef ∧
          ∀ (θ : Cn N) (i j : Fin p),
            dz ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩
              (dzbar ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩
                (cplx (F.slice θ).r1)) 0 = C i j) ∧
        (∃ D : Matrix (Fin n) (Fin n) ℂ,
          LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) D ∧
          IsUnit D ∧
          ∀ (θ : Cn N) (k : Fin n), p + 1 ≤ k.val → k.val < v →
            ∀ j : Fin n, Ls.lam j = Ls.lam k →
              dz j (cplx ((F.slice θ).r k)) 0 = D k j)) := by
  classical
  -- Step 1: the normalizing map `Φ` of Prop. 5.22, natural for `Λ^♮` (Lemma 5.28).
  obtain ⟨Φ, ⟨hΦK, F', f, hF'eq, hF'hom, hmix, hdb, hrk, hr1⟩, hΦnat⟩ :=
    exists_natural_normalizer Ls h1 hp h3 F hF hpsh Λnat hnat1 hnat2 hnat3
  -- Steps 2–5: `Υ := σ(Φ)`.
  obtain ⟨Υ, ⟨hΥpoly, hΥK⟩, ⟨hΥnat, δ₀, hδ₀, hdet⟩, hreal⟩ :=
    sigma_forward hN Ls Λnat hΦK hΦnat
  -- Step 6 (c): `F'` is normalized, and so is every real slice of `Υ^* ℬ_v`.
  have hF'norm : F'.IsNormalized :=
    ⟨{ hpv := F'.hpv, hvn := F'.hvn, f := f
       noPure := fun i hi => (hmix i hi).withoutPureTerms
       dep_base := hdb
       eq_rk := fun k hk1 hkv => (hrk k hk1 hkv).2
       eq_r1 := hr1 }⟩
  have hsub : ∀ k : Fin n,
      {j : Fin n | Ls.lam k < Ls.lam j} ⊆ {j : Fin n | k.val + 1 ≤ j.val} := by
    intro k j hj
    simp only [Set.mem_ofPred_eq] at hj ⊢
    by_contra hcon
    have hjk : j ≤ k := Fin.le_iff_val_le_val.mpr (by omega)
    exact absurd hj (not_lt.mpr (Ls.base.mono hjk))
  have hslice : ∀ θ : Cn N, (∀ l : Fin N, (θ l).im = 0) →
      Normalized p v ((F.toParamData.pullback Υ).sliceData θ) := by
    intro θ hθ
    rw [ParamData.sliceData_pullback, hreal θ hθ, ← ParamData.sliceData_pullback, ← hF'eq]
    exact ⟨{ hpv := F.hpv
             hvn := F.hvn
             f := fun i => Poly.slice (f i) θ
             noPure := fun i hi => ((hmix i hi).slice θ).withoutPureTerms
             dep_base := fun i hi => (hdb i hi).slice θ
             dep_rk := fun k hk1 hkv => ((hrk k hk1 hkv).1.slice θ).mono (hsub k)
             eq_rk := fun k hk1 hkv z => by
               simp only [cplx_apply, ParamData.sliceData_r, Poly.toFn_slice]
               exact (hrk k hk1 hkv).2 z θ
             eq_r1 := fun z => by
               simp only [cplx_apply, ParamData.sliceData_r, Poly.toFn_slice]
               exact hr1 z θ }⟩
  -- Step 7 (d): the fibrewise inverse.
  obtain ⟨hInvK, hInvPoly, hRight, hLeft⟩ := sigma_inverse Ls hΥpoly hΥK
  -- Step 8: biholomorphism, plurisubharmonicity, pull-back family.
  obtain ⟨hbiholo, hpshop⟩ := biholo_psh (by omega)
    (fun k => let ⟨q, _, hq, he⟩ := hΥpoly k; ⟨q, hq, he⟩)
    (fun k => let ⟨q, _, hq, he⟩ := hInvPoly k; ⟨q, hq, he⟩) hRight hLeft
  obtain ⟨F'', hF''eq, hF''hom, _⟩ := lem66 Ls h1 hp hF hΥK
  refine ⟨Υ, ⟨hΥpoly, hΥK⟩, ⟨hΥnat, δ₀, hδ₀, hdet⟩,
    ⟨⟨Φ, hΦK, ⟨F', f, hF'eq, hF'hom, hF'norm, hmix, hdb, hrk, hr1⟩, hreal⟩, hslice, ?_⟩,
    ⟨hInvK, hInvPoly, hbiholo, hpshop _, ⟨F'', hF''hom, hF''eq⟩⟩,
    nondegeneracy Ls h1 hp h3 F hF hpsh⟩
  -- Step 6 (c), second half: normalized systems for standard `Λ^♮`.
  intro Wnat hfin hstd hΛ hhomθ hpshθ θ hθ
  have hΥW : paramSlice Υ θ ∈ Wnat.kmaps := by
    have h := hΥnat θ
    rwa [hΛ, CnWeight.kmaps_ofWeight] at h
  obtain ⟨B', hB'eq, hB'hom, _, _, hB'psh_imp⟩ :=
    (lem52 hfin hstd.hasBaseWeights).1 (F.slice θ) (hhomθ θ) (paramSlice Υ θ) hΥW
  have hB'norm : Normalized p v B'.toBoundaryData := by
    rw [hB'eq, ParamFamily.slice_toBoundaryData, ← ParamData.sliceData_pullback]
    exact hslice θ hθ
  exact ⟨B', ⟨hstd, hB'hom, hB'psh_imp (hpshθ θ hθ), hB'norm⟩, hB'eq⟩

end Catlin.C84.W2
