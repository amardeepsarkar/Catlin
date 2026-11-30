import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.Cited.MatrixInverse
import Catlin.Cited.Hermitian
import Catlin.Cited.BasisExtension

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84.BoundarySystem

@[simp]
private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (q : Fin n) :
    (∑ i ∈ s, v i) q = ∑ i ∈ s, v i q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def leviGramMat {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) (z : Cn n) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j : Fin p =>
    CVField.ddbar (cplx B.r1)
      (CVField.ofHol (B.L ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩))
      (CVField.ofBar (B.L ⟨j.val + 1, by have := B.hpv; have := B.hvn; omega⟩)) z

private noncomputable def covecFn {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) (μ : ℕ) (hμv : μ ≤ v) (z : Cn n) :
    Fin μ → Cn n → ℂ :=
  fun m ξ =>
    if m.val = 0 then dAt (cplx B.r1) z ξ
    else if m.val ≤ p then
      LeviForm B.r1 z ξ
        (B.L ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩ z)
    else
      dAt (cplx (B.r ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩)) z ξ

private noncomputable def covecMat {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) (μ : ℕ) (hμv : μ ≤ v) (z : Cn n) :
    Matrix (Fin μ) (Fin n) ℂ :=
  Matrix.of fun m q => covecFn B μ hμv z m (Cn.e q)

private noncomputable def frameAugMat {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) (μ : ℕ) (hμv : μ ≤ v)
    (j : Fin (n - μ) → Fin n) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r q =>
    if hr : r.val < μ then covecMat B μ hμv z ⟨r.val, hr⟩ q
    else (Pi.single (j ⟨r.val - μ, by omega⟩) (1 : ℂ) : Fin n → ℂ) q

private noncomputable def frameField {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) (μ : ℕ) (hμv : μ ≤ v) (hμn : μ < n)
    (j : Fin (n - μ) → Fin n) (i : Fin (n - μ)) : VField n :=
  fun z => Cn.mk fun r => (frameAugMat B μ hμv j z)⁻¹ r ⟨μ + i.val, by omega⟩

private theorem contDiffOn_vfield_apply {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L.apply f) U := by
  have hcoeff := (VField.contDiffOn_iff_coeff L U).mp hL
  change ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n, L z k * dz k f z) U
  exact ContDiffOn.sum fun k _ => (hcoeff k).mul (hf.dz hU k)

private theorem contDiffOn_ddbar_ofHol_ofBar {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {X Y : VField n} (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y)) U := by
  have hXc := (VField.contDiffOn_iff_coeff X U).mp hX
  have hYc := (VField.contDiffOn_iff_coeff Y U).mp hY
  have heq : CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) =
      fun z => ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) z * X z j * conj (Y z k) := by
    funext z
    rw [CVField.ddbar_ofHol_ofBar, leviAt_def]
  rw [heq]
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    (((hf.dzbar hU k).dz hU j).mul (hXc j)).mul
      (Complex.conjCLE.contDiff.comp_contDiffOn (hYc k))

private noncomputable def dAtLin {n : ℕ} (f : Cn n → ℂ) (z : Cn n) : Cn n →ₗ[ℂ] ℂ where
  toFun ξ := dAt f z ξ
  map_add' ξ₁ ξ₂ := by simp only [dAt_eq_dzDir, dzDir_add_dir]
  map_smul' c ξ := by simp only [dAt_eq_dzDir, dzDir_smul_dir, RingHom.id_apply, smul_eq_mul]

private noncomputable def covecLin {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) (μ : ℕ) (hμv : μ ≤ v) (z : Cn n) (m : Fin μ) :
    Cn n →ₗ[ℂ] ℂ where
  toFun ξ := covecFn B μ hμv z m ξ
  map_add' ξ₁ ξ₂ := by
    simp only [covecFn]
    split_ifs with hm0 hmp
    · simp only [dAt_eq_dzDir, dzDir_add_dir]
    · exact LeviForm_add_left B.r1 z ξ₁ ξ₂ _
    · simp only [dAt_eq_dzDir, dzDir_add_dir]
  map_smul' c ξ := by
    simp only [covecFn, RingHom.id_apply, smul_eq_mul]
    split_ifs with hm0 hmp
    · simp only [dAt_eq_dzDir, dzDir_smul_dir]
    · exact LeviForm_smul_left B.r1 z c ξ _
    · simp only [dAt_eq_dzDir, dzDir_smul_dir]

private theorem covecFn_eq_mulVec {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) (μ : ℕ) (hμv : μ ≤ v) (z ξ : Cn n) (m : Fin μ) :
    covecFn B μ hμv z m ξ = ((covecMat B μ hμv z).mulVec ξ.ofLp) m := by
  change covecLin B μ hμv z m ξ = _
  conv_lhs => rw [Cn.eq_sum_smul_e ξ]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, covecMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun q _ => mul_comm (ξ q) _

private theorem contDiffOn_covecMat {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) (μ : ℕ) (hμv : μ ≤ v) (m : Fin μ) (q : Fin n) :
    ContDiffOn ℝ ∞ (fun z => covecMat B μ hμv z m q) U := by
  have hU : IsOpen U := B.r1_def.isOpen
  have hr1 : ContDiffOn ℝ ∞ (cplx B.r1) U := B.r1_def.smooth.cplx
  simp only [covecMat, Matrix.of_apply, covecFn]
  split_ifs with hm0 hmp
  · simp only [dAt_def]
    exact ContDiffOn.sum fun j _ => (hr1.dz hU j).mul contDiffOn_const
  · have hm1 : 1 ≤ m.val := by omega
    have hmv : m.val < v := by have := B.hpv; omega
    have hL := (VField.contDiffOn_iff_coeff
      (B.L ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩) U).mp
      (B.Lj_smooth ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩ hm1 hmv)
    simp only [LeviForm_def]
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
      (((hr1.dzbar hU k).dz hU j).mul contDiffOn_const).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn (hL k))
  · have hmp1 : p + 1 ≤ m.val := by omega
    have hrk : ContDiffOn ℝ ∞
        (cplx (B.r ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩)) U :=
      (B.rk_smooth ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩
        hmp1 (Nat.lt_of_lt_of_le m.isLt hμv)).cplx
    simp only [dAt_def]
    exact ContDiffOn.sum fun j _ => (hrk.dz hU j).mul contDiffOn_const

private theorem mem_pointwiseT_iff_covecFn {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v μ : ℕ}
    (B : BoundarySystem n U z₀ p v) (hpμ : p + 1 ≤ μ) (hμv : μ ≤ v) (z ξ : Cn n) :
    ξ ∈ B.toBoundaryData.pointwiseT p μ z ↔ ∀ m : Fin μ, covecFn B μ hμv z m ξ = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩ m
    simp only [covecFn]
    split_ifs with hm0 hmp
    · exact h1 B.hn
    · have hm1 : 1 ≤ m.val := by omega
      exact h2 B.hn ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩ hm1 hmp
    · have hmp1 : p + 1 ≤ m.val := by omega
      exact h3 ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩ hmp1 m.isLt
  · intro h
    refine ⟨fun hn => ?_, fun hn j hj1 hjp => ?_, fun k hk1 hkμ => ?_⟩
    · have h0 : (⟨0, hn⟩ : Fin n) = ⟨0, B.hn⟩ := rfl
      rw [h0]
      change dAt (cplx B.r1) z ξ = 0
      simpa [covecFn] using h ⟨0, by omega⟩
    · have h0 : (⟨0, hn⟩ : Fin n) = ⟨0, B.hn⟩ := rfl
      rw [h0]
      change LeviForm B.r1 z ξ (B.L j z) = 0
      have hm := h ⟨j.val, by omega⟩
      have hj0 : ¬ j.val = 0 := by omega
      simpa [covecFn, hj0, hjp] using hm
    · have hm := h ⟨k.val, hkμ⟩
      have hk0 : ¬ k.val = 0 := by omega
      have hkp : ¬ k.val ≤ p := by omega
      simpa [covecFn, hk0, hkp] using hm

private theorem satisfiesTOn_iff_pointwiseT {n : ℕ} (D : BoundaryData n) (p μ : ℕ) (hn : 0 < n)
    (S : Set (Cn n)) (X : VField n) :
    D.SatisfiesTOn p μ hn S X ↔ ∀ w ∈ S, X w ∈ D.pointwiseT p μ w := by
  constructor
  · exact fun h w hw => BoundaryData.mem_pointwiseT_of_satisfiesTOn hn h hw
  · intro h
    refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
    · rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
      exact (h w hw).1 hn
    · rw [CVField.ddbar_ofHol_ofBar, ← LeviForm]
      exact (h w hw).2.1 hn j hj1 hjp
    · rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
      exact (h w hw).2.2 k hk1 hkμ

private theorem leviForm_add_right {n : ℕ} (r₁ : Cn n → ℝ) (z ξ η₁ η₂ : Cn n) :
    LeviForm r₁ z ξ (η₁ + η₂) = LeviForm r₁ z ξ η₁ + LeviForm r₁ z ξ η₂ := by
  simp only [LeviForm_def, PiLp.add_apply, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem leviForm_smul_right {n : ℕ} (r₁ : Cn n → ℝ) (z : Cn n) (c : ℂ) (ξ η : Cn n) :
    LeviForm r₁ z ξ (c • η) = conj c * LeviForm r₁ z ξ η := by
  simp only [LeviForm_def, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private noncomputable def leviSesq {n : ℕ} (r₁ : Cn n → ℝ) (z : Cn n) :
    holTangent r₁ z →ₗ[ℂ] holTangent r₁ z →ₗ⋆[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => LeviForm r₁ z x.1 y.1
      map_add' := fun y₁ y₂ => leviForm_add_right r₁ z x.1 y₁.1 y₂.1
      map_smul' := fun c y => by
        simpa [smul_eq_mul] using leviForm_smul_right r₁ z c x.1 y.1 }
  map_add' x₁ x₂ := by
    ext y
    exact LeviForm_add_left r₁ z x₁.1 x₂.1 y.1
  map_smul' c x := by
    ext y
    simpa [smul_eq_mul] using LeviForm_smul_left r₁ z c x.1 y.1

/-- [c84:aux:W1-frames] Local nonvanishing of the special Levi determinant and `L_k r_k`,
`ℂ`-linear independence of the defining covectors, local smooth frames of `𝒯_{μ+1}(ℬ_μ)`, and
Levi-rank/null-space properties near `z₀`. -/
theorem frames {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) :
    ∃ U₁ : Set (Cn n), IsOpen U₁ ∧ z₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      (∀ z ∈ U₁,
        (Matrix.of fun i j : Fin p =>
          CVField.ddbar (cplx B.r1)
            (CVField.ofHol (B.L ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩))
            (CVField.ofBar (B.L ⟨j.val + 1, by have := B.hpv; have := B.hvn; omega⟩)) z).det ≠ 0 ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          (B.L k).apply (cplx (B.r k)) z ≠ 0)) ∧
      (∀ μ : ℕ, p + 1 ≤ μ → ∀ hμv : μ ≤ v, ∀ z ∈ U₁,
        LinearIndependent ℂ
          (fun m : Fin μ => fun ξ : Cn n =>
            if m.val = 0 then dAt (cplx B.r1) z ξ
            else if m.val ≤ p then
              LeviForm B.r1 z ξ
                (B.L ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩ z)
            else
              dAt (cplx (B.r ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩)) z ξ) ∧
        Module.finrank ℂ (B.toBoundaryData.pointwiseT p μ z) = n - μ) ∧
      (∀ μ : ℕ, p + 1 ≤ μ → μ ≤ v → μ < n →
        ∃ X : Fin (n - μ) → VField n,
          (∀ i : Fin (n - μ), ContDiffOn ℝ ∞ (X i) U₁ ∧
            B.toBoundaryData.SatisfiesTOn p μ B.hn U₁ (X i)) ∧
          (∀ z ∈ U₁,
            LinearIndependent ℂ (fun i : Fin (n - μ) => X i z) ∧
            Submodule.span ℂ (Set.range fun i : Fin (n - μ) => X i z) =
              B.toBoundaryData.pointwiseT p μ z) ∧
          (∀ z' ∈ U₁, ∀ Y : GermConvention n U z',
            B.toBoundaryData.IsSectionT U p μ B.hn z' Y →
            ∃ (W : Set (Cn n)) (g : Fin (n - μ) → Cn n → ℂ),
              IsOpen W ∧ z' ∈ W ∧
              (∀ i : Fin (n - μ), ContDiffOn ℝ ∞ (g i) W) ∧
              ∀ w ∈ W, Y.field w = ∑ i : Fin (n - μ), g i w • X i w) ∧
          (∀ z ∈ U₁, ∀ ξ ∈ B.toBoundaryData.pointwiseT p μ z,
            ∃ Z : VField n, ContDiffOn ℝ ∞ Z U₁ ∧
              B.toBoundaryData.SatisfiesTOn p μ B.hn U₁ Z ∧ Z z = ξ)) ∧
      (∀ z ∈ U₁, B.r1 z = 0 →
        p ≤ leviRank B.r1 z ∧
        (leviRank B.r1 z = p →
          leviNull B.r1 z = B.toBoundaryData.pointwiseT p (p + 1) z)) := by
  have step1 : ∃ Ua : Set (Cn n), IsOpen Ua ∧ z₀ ∈ Ua ∧ Ua ⊆ U ∧
      ∀ z ∈ Ua, (leviGramMat B z).det ≠ 0 ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (B.L k).apply (cplx (B.r k)) z ≠ 0) := by
    have hU : IsOpen U := B.r1_def.isOpen
    have hr1 : ContDiffOn ℝ ∞ (cplx B.r1) U := B.r1_def.smooth.cplx
    have hdet_smooth : ContDiffOn ℝ ∞ (fun z => (leviGramMat B z).det) U := by
      refine Catlin.Cited.contDiffOn_matrix_det fun i j => ?_
      have hi1 : 1 ≤ i.val + 1 := by omega
      have hiv : i.val + 1 < v := by have := i.isLt; have := B.hpv; omega
      have hj1 : 1 ≤ j.val + 1 := by omega
      have hjv : j.val + 1 < v := by have := j.isLt; have := B.hpv; omega
      exact contDiffOn_ddbar_ofHol_ofBar hU hr1
        (B.Lj_smooth ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩ hi1 hiv)
        (B.Lj_smooth ⟨j.val + 1, by have := B.hpv; have := B.hvn; omega⟩ hj1 hjv)
    let KIdx := {k : Fin n // p + 1 ≤ k.val ∧ k.val < v}
    let Udet : Set (Cn n) := U ∩ (fun z => (leviGramMat B z).det) ⁻¹' ({0}ᶜ)
    let Uk : KIdx → Set (Cn n) :=
      fun s => U ∩ ((B.L s.1).apply (cplx (B.r s.1))) ⁻¹' ({0}ᶜ)
    have hUdet_open : IsOpen Udet :=
      hdet_smooth.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    have hUk_open : ∀ s : KIdx, IsOpen (Uk s) := fun s =>
      (contDiffOn_vfield_apply hU
        (B.Lj_smooth s.1 (by have := s.2.1; omega) s.2.2)
        (B.rk_smooth s.1 s.2.1 s.2.2).cplx).continuousOn.isOpen_inter_preimage
          hU isOpen_compl_singleton
    refine ⟨Udet ∩ ⋂ s : KIdx, Uk s,
      hUdet_open.inter (isOpen_iInter_of_finite hUk_open),
      ⟨⟨B.hz₀, isUnit_iff_ne_zero.mp B.bs1_inv⟩,
        Set.mem_iInter.mpr fun s => ⟨B.hz₀, B.bs2_e s.1 s.2.1 s.2.2⟩⟩,
      Set.inter_subset_left.trans Set.inter_subset_left, ?_⟩
    intro z hz
    refine ⟨hz.1.2, fun k hk1 hkv => ?_⟩
    exact (Set.mem_iInter.mp hz.2 ⟨k, hk1, hkv⟩).2
  obtain ⟨Ua, hUa_open, hz₀_Ua, hUa_sub, hUa_prop⟩ := step1
  have step2 : ∀ z ∈ Ua, ∀ μ : ℕ, p + 1 ≤ μ → ∀ hμv : μ ≤ v,
      ∀ g : Fin μ → ℂ, (∀ ξ : Cn n, ∑ m : Fin μ, g m * covecFn B μ hμv z m ξ = 0) →
        ∀ k : Fin μ, p + 1 ≤ k.val → (∀ m : Fin μ, k.val < m.val → g m = 0) → g k = 0 := by
    intro z hz μ _ hμv g hg k hkp hgt
    have hzU : z ∈ U := hUa_sub hz
    let kFin : Fin n := ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans hμv B.hvn)⟩
    have hkv : k.val < v := Nat.lt_of_lt_of_le k.isLt hμv
    have hLk_mem : B.L kFin z ∈ B.toBoundaryData.pointwiseT p k.val z :=
      BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn (B.bs2_a kFin hkp hkv) hzU
    have heval := hg (B.L kFin z)
    have hsingle : ∑ m : Fin μ, g m * covecFn B μ hμv z m (B.L kFin z) =
        g k * covecFn B μ hμv z k (B.L kFin z) := by
      refine Finset.sum_eq_single k (fun m _ hmk => ?_) (fun hk => False.elim (hk (Finset.mem_univ k)))
      have hne : m.val ≠ k.val := fun h => hmk (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have hzero : covecFn B μ hμv z m (B.L kFin z) = 0 := by
          simp only [covecFn]
          split_ifs with hm0 hmp
          · exact hLk_mem.1 B.hn
          · have hm1 : 1 ≤ m.val := by omega
            exact hLk_mem.2.1 B.hn
              ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩ hm1 hmp
          · have hmp1 : p + 1 ≤ m.val := by omega
            exact hLk_mem.2.2
              ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans hμv B.hvn)⟩ hmp1 hlt
        rw [hzero, mul_zero]
      · rw [hgt m hgt', zero_mul]
    rw [hsingle] at heval
    have hk_covec : covecFn B μ hμv z k (B.L kFin z) = (B.L kFin).apply (cplx (B.r kFin)) z := by
      have hk0 : ¬ k.val = 0 := by omega
      have hkp' : ¬ k.val ≤ p := by omega
      simp only [covecFn, hk0, hkp', ↓reduceIte]
      rw [dAt_eq_dzDir, ← VField.apply_eq_dzDir]
    rw [hk_covec] at heval
    exact (mul_eq_zero.mp heval).resolve_right ((hUa_prop z hz).2 kFin hkp hkv)
  have step3 : ∀ μ : ℕ, p + 1 ≤ μ → ∀ hμv : μ ≤ v, ∀ z ∈ Ua,
      LinearIndependent ℂ (covecFn B μ hμv z) ∧
        Module.finrank ℂ (B.toBoundaryData.pointwiseT p μ z) = n - μ := by
    intro μ hpμ hμv z hz
    have hzU : z ∈ U := hUa_sub hz
    have hli : LinearIndependent ℂ (covecFn B μ hμv z) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg0
      have hg : ∀ ξ : Cn n, ∑ m : Fin μ, g m * covecFn B μ hμv z m ξ = 0 := by
        intro ξ
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg0 ξ
      have hc_ind : ∀ d : ℕ, ∀ k : Fin μ, p + 1 ≤ k.val → μ - 1 - k.val ≤ d → g k = 0 := by
        intro d
        induction d with
        | zero =>
          intro k hkp hd
          exact step2 z hz μ hpμ hμv g hg k hkp fun m hkm => by omega
        | succ d ih =>
          intro k hkp hd
          exact step2 z hz μ hpμ hμv g hg k hkp fun m hkm =>
            ih m (by omega) (by omega)
      have hc : ∀ m : Fin μ, p + 1 ≤ m.val → g m = 0 :=
        fun m hm => hc_ind (μ - 1 - m.val) m hm le_rfl
      let a : Fin p → ℂ := fun j => g ⟨j.val + 1, by omega⟩
      have hmul : (leviGramMat B z).mulVec a = 0 := by
        ext i
        let iFin : Fin n := ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩
        have hi1 : 1 ≤ i.val + 1 := by omega
        have hip : i.val + 1 ≤ p := by have := i.isLt; omega
        have heval := hg (B.L iFin z)
        let emb : Fin p → Fin μ := fun j => ⟨j.val + 1, by omega⟩
        have hemb_inj : Function.Injective emb := fun j₁ j₂ h =>
          Fin.ext (by simpa [emb] using congrArg Fin.val h)
        have hsub : ∑ m : Fin μ, g m * covecFn B μ hμv z m (B.L iFin z) =
            ∑ m ∈ Finset.univ.image emb, g m * covecFn B μ hμv z m (B.L iFin z) := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro m _ hm_not
          by_cases hm0 : m.val = 0
          · have h0 : covecFn B μ hμv z m (B.L iFin z) = 0 := by
              simp only [covecFn, hm0, ↓reduceIte, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
              exact B.bs1_tang iFin hi1 hip z hzU
            rw [h0, mul_zero]
          · by_cases hmp : m.val ≤ p
            · exfalso
              apply hm_not
              exact Finset.mem_image.mpr ⟨⟨m.val - 1, by omega⟩, Finset.mem_univ _,
                Fin.ext (by simp [emb]; omega)⟩
            · rw [hc m (by omega), zero_mul]
        rw [hsub, Finset.sum_image (fun j₁ _ j₂ _ h => hemb_inj h)] at heval
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, leviGramMat, Matrix.of_apply]
        rw [← heval]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj0 : ¬ (emb j).val = 0 := by simp [emb]
        have hjp : (emb j).val ≤ p := by simp [emb]
        simp only [covecFn, hj0, hjp, ↓reduceIte, emb, a]
        rw [CVField.ddbar_ofHol_ofBar, ← LeviForm, mul_comm]
      have hdet : IsUnit (leviGramMat B z).det := isUnit_iff_ne_zero.mpr (hUa_prop z hz).1
      have ha_zero : a = 0 := by
        have hinv := congrArg (leviGramMat B z)⁻¹.mulVec hmul
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
      have ha : ∀ m : Fin μ, 1 ≤ m.val → m.val ≤ p → g m = 0 := by
        intro m hm1 hmp
        have := congrFun ha_zero ⟨m.val - 1, by omega⟩
        have hm_eq : (⟨(⟨m.val - 1, by omega⟩ : Fin p).val + 1, by omega⟩ : Fin μ) = m :=
          Fin.ext (by simp; omega)
        simpa [a, hm_eq] using this
      let m0 : Fin μ := ⟨0, by omega⟩
      have hb : g m0 = 0 := by
        obtain ⟨q, hq⟩ :=
          (fderiv_ne_zero_iff_exists_dz_ne_zero B.r1 z).mp (B.r1_def.dr_ne z hzU)
        have heval := hg (Cn.e q)
        have hsingle : ∑ m : Fin μ, g m * covecFn B μ hμv z m (Cn.e q) =
            g m0 * covecFn B μ hμv z m0 (Cn.e q) := by
          refine Finset.sum_eq_single m0 (fun m _ hm0 => ?_)
            (fun h0 => False.elim (h0 (Finset.mem_univ _)))
          have hm_pos : 1 ≤ m.val := by
            have : m.val ≠ 0 := fun h => hm0 (Fin.ext h)
            omega
          by_cases hmp : m.val ≤ p
          · rw [ha m hm_pos hmp, zero_mul]
          · rw [hc m (by omega), zero_mul]
        rw [hsingle] at heval
        have hcov0 : covecFn B μ hμv z m0 (Cn.e q) = dz q (cplx B.r1) z := by
          simp [m0, covecFn, dAt_def]
        rw [hcov0] at heval
        exact (mul_eq_zero.mp heval).resolve_right hq
      intro m
      by_cases hm0 : m.val = 0
      · have hm_eq : m = m0 := Fin.ext hm0
        rw [hm_eq]
        exact hb
      · by_cases hmp : m.val ≤ p
        · exact ha m (by omega) hmp
        · exact hc m (by omega)
    refine ⟨hli, ?_⟩
    let L : Cn n →ₗ[ℂ] EuclideanSpace ℂ (Fin μ) :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin μ => ℂ)).symm.toLinearMap.comp
        (LinearMap.pi fun m : Fin μ => covecLin B μ hμv z m)
    have hL_apply : ∀ (ξ : Cn n) (m : Fin μ), L ξ m = covecFn B μ hμv z m ξ := fun _ _ => rfl
    have hsurj : Function.Surjective L := by
      rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro c hc
      have hsum : ∑ m : Fin μ, conj (c m) • covecFn B μ hμv z m = 0 := by
        funext ξ
        have hinner : inner ℂ c (L ξ) = 0 :=
          (Submodule.mem_orthogonal' _ c).mp hc _ ⟨ξ, rfl⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simp only [Pi.star_def, RCLike.star_def, dotProduct, hL_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hinner ⊢
        simpa [mul_comm] using hinner
      have hc0 : ∀ m : Fin μ, conj (c m) = 0 := Fintype.linearIndependent_iff.mp hli _ hsum
      ext m
      have hcm : c m = 0 := by simpa using congrArg conj (hc0 m)
      simpa using hcm
    have hker : LinearMap.ker L = B.toBoundaryData.pointwiseT p μ z := by
      ext ξ
      rw [mem_pointwiseT_iff_covecFn B hpμ hμv z ξ, LinearMap.mem_ker]
      exact ⟨fun hL0 m => by simpa [hL_apply] using congrArg (fun y : EuclideanSpace ℂ (Fin μ) => y m) hL0,
        fun hm => Cn.ext fun m => hm m⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, hker] at hrn
    omega
  have step4 : ∀ (μ : ℕ), p + 1 ≤ μ → ∀ (hμv : μ ≤ v), μ < n →
      ∃ (j : Fin (n - μ) → Fin n) (Ub : Set (Cn n)),
        IsOpen Ub ∧ z₀ ∈ Ub ∧ Ub ⊆ U ∧
        (∀ z ∈ Ub, (frameAugMat B μ hμv j z).det ≠ 0) ∧
        (∀ r c : Fin n, ContDiffOn ℝ ∞ (fun z => (frameAugMat B μ hμv j z)⁻¹ r c) Ub) := by
    intro μ hpμ hμv _
    have hli_fn : LinearIndependent ℂ (covecFn B μ hμv z₀) :=
      (step3 μ hpμ hμv z₀ hz₀_Ua).1
    have hli_rows : LinearIndependent ℂ (fun m : Fin μ => covecMat B μ hμv z₀ m) := by
      rw [Fintype.linearIndependent_iff] at hli_fn ⊢
      intro c hc
      refine hli_fn c ?_
      funext ξ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, covecFn_eq_mulVec,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hzero : ∀ q : Fin n, ∑ m : Fin μ, c m * covecMat B μ hμv z₀ m q = 0 := fun q => by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc q
      refine Finset.sum_eq_zero fun q _ => ?_
      have hq : (∑ m : Fin μ, c m * (covecMat B μ hμv z₀ m q * ξ q)) =
          (∑ m : Fin μ, c m * covecMat B μ hμv z₀ m q) * ξ q := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hq, hzero q, zero_mul]
    obtain ⟨_, j, A, _, _, _, hA_unit, hA_top, hA_bot⟩ :=
      Catlin.Cited.basisExtension_matrix hli_rows
    have hGA : frameAugMat B μ hμv j z₀ = A := by
      ext r q
      simp only [frameAugMat, Matrix.of_apply]
      split_ifs with hr
      · exact (congrFun (hA_top ⟨r.val, hr⟩) q).symm
      · let i : Fin (n - μ) := ⟨r.val - μ, by omega⟩
        have hr_eq : (⟨μ + i.val, by omega⟩ : Fin n) = r := Fin.ext (by simp [i]; omega)
        have hb := congrFun (hA_bot i) q
        rw [hr_eq] at hb
        exact hb.symm
    have hdet0 : (frameAugMat B μ hμv j z₀).det ≠ 0 := by
      rw [hGA]
      exact (Catlin.Cited.matrix_isUnit_iff_det_ne_zero A).mp hA_unit
    have hG_smooth : ∀ r q : Fin n, ContDiffOn ℝ ∞ (fun z => frameAugMat B μ hμv j z r q) U := by
      intro r q
      simp only [frameAugMat, Matrix.of_apply]
      split_ifs with hr
      · exact contDiffOn_covecMat B μ hμv ⟨r.val, hr⟩ q
      · exact contDiffOn_const
    obtain ⟨Ub, hUb_open, hz₀_Ub, hUb_sub, hUb_det, hUb_inv, _⟩ :=
      Catlin.Cited.matrixInverse B.r1_def.isOpen B.hz₀ hG_smooth hdet0
    exact ⟨j, Ub, hUb_open, hz₀_Ub, hUb_sub, hUb_det, hUb_inv⟩
  have step5 : ∀ (μ : ℕ) (hpμ : p + 1 ≤ μ) (hμv : μ ≤ v) (hμn : μ < n)
      (j : Fin (n - μ) → Fin n) (Ub : Set (Cn n)),
      (∀ z ∈ Ub, (frameAugMat B μ hμv j z).det ≠ 0) →
      (∀ r c : Fin n, ContDiffOn ℝ ∞ (fun z => (frameAugMat B μ hμv j z)⁻¹ r c) Ub) →
      (∀ i : Fin (n - μ), ContDiffOn ℝ ∞ (frameField B μ hμv hμn j i) Ub ∧
        B.toBoundaryData.SatisfiesTOn p μ B.hn Ub (frameField B μ hμv hμn j i) ∧
        ∀ z ∈ Ub, ∀ i' : Fin (n - μ),
          frameField B μ hμv hμn j i z (j i') = if i' = i then 1 else 0) := by
    intro μ hpμ hμv hμn j Ub hUb_det hUb_inv i
    let col : Fin n := ⟨μ + i.val, by omega⟩
    refine ⟨(VField.contDiffOn_iff_coeff _ Ub).mpr fun r => hUb_inv r col, ?_, ?_⟩
    · rw [satisfiesTOn_iff_pointwiseT]
      intro z hz
      rw [mem_pointwiseT_iff_covecFn B hpμ hμv z]
      intro m
      rw [covecFn_eq_mulVec]
      let G := frameAugMat B μ hμv j z
      have hmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr (hUb_det z hz))
      let r : Fin n := ⟨m.val, Nat.lt_trans m.isLt hμn⟩
      have hrc := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M r col) hmul
      have hr_lt : r.val < μ := m.isLt
      have hr_ne : r ≠ col := fun h => by
        have := congrArg Fin.val h
        simp only [r, col] at this
        omega
      simpa [Matrix.mul_apply, G, frameAugMat, hr_lt, Matrix.mulVec, dotProduct,
        frameField, col, Matrix.one_apply, hr_ne] using hrc
    · intro z hz i'
      let G := frameAugMat B μ hμv j z
      have hmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr (hUb_det z hz))
      let r : Fin n := ⟨μ + i'.val, by omega⟩
      have hrc := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M r col) hmul
      have hr_nlt : ¬ r.val < μ := by simp [r]
      have hsub : (⟨r.val - μ, by omega⟩ : Fin (n - μ)) = i' := Fin.ext (by simp [r])
      have hrc_iff : (r = col) ↔ (i' = i) := by
        constructor
        · intro h
          exact Fin.ext (by have := congrArg Fin.val h; simp only [r, col] at this; omega)
        · intro h
          subst h
          rfl
      have hGr : ∀ q : Fin n, G r q = (Pi.single (j i') (1 : ℂ) : Fin n → ℂ) q := by
        intro q
        simp [G, frameAugMat, hr_nlt, hsub]
      simp only [Matrix.mul_apply, hGr, Matrix.one_apply, hrc_iff] at hrc
      rw [← hrc]
      symm
      rw [Finset.sum_eq_single (j i')]
      · simp [frameField, col, G]
      · intro q _ hq
        simp [Pi.single_eq_of_ne hq]
      · intro hj
        exact False.elim (hj (Finset.mem_univ _))
  have step6 : ∀ (μ : ℕ) (hpμ : p + 1 ≤ μ) (hμv : μ ≤ v) (hμn : μ < n)
      (j : Fin (n - μ) → Fin n) (Ub : Set (Cn n)),
      (∀ z ∈ Ub, (frameAugMat B μ hμv j z).det ≠ 0) →
      (∀ i : Fin (n - μ), ContDiffOn ℝ ∞ (frameField B μ hμv hμn j i) Ub ∧
        B.toBoundaryData.SatisfiesTOn p μ B.hn Ub (frameField B μ hμv hμn j i) ∧
        ∀ z ∈ Ub, ∀ i' : Fin (n - μ),
          frameField B μ hμv hμn j i z (j i') = if i' = i then 1 else 0) →
      (∀ z ∈ Ub,
        (∀ ξ ∈ B.toBoundaryData.pointwiseT p μ z,
          ξ = ∑ i : Fin (n - μ), ξ (j i) • frameField B μ hμv hμn j i z) ∧
        LinearIndependent ℂ (fun i : Fin (n - μ) => frameField B μ hμv hμn j i z) ∧
        Submodule.span ℂ (Set.range fun i : Fin (n - μ) => frameField B μ hμv hμn j i z) =
          B.toBoundaryData.pointwiseT p μ z) ∧
      (∀ {U' : Set (Cn n)}, U' ⊆ Ub → ∀ z ∈ U', ∀ ξ ∈ B.toBoundaryData.pointwiseT p μ z,
        ∃ Z : VField n, ContDiffOn ℝ ∞ Z U' ∧
          B.toBoundaryData.SatisfiesTOn p μ B.hn U' Z ∧ Z z = ξ) := by
    intro μ hpμ hμv hμn j Ub hUb_det hs5
    let X := frameField B μ hμv hμn j
    have hexp : ∀ z ∈ Ub, ∀ ξ ∈ B.toBoundaryData.pointwiseT p μ z,
        ξ = ∑ i : Fin (n - μ), ξ (j i) • X i z := by
      intro z hz ξ hξ
      let η : Cn n := ξ - ∑ i : Fin (n - μ), ξ (j i) • X i z
      have hη_mem : η ∈ B.toBoundaryData.pointwiseT p μ z :=
        Submodule.sub_mem _ hξ (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn (hs5 i).2.1 hz))
      let G := frameAugMat B μ hμv j z
      have hGη : G.mulVec η.ofLp = 0 := by
        ext r
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, G, frameAugMat, Matrix.of_apply]
        split_ifs with hr
        · have hmul_eq : ∑ q : Fin n, covecMat B μ hμv z ⟨r.val, hr⟩ q * η q =
              covecFn B μ hμv z ⟨r.val, hr⟩ η := by
            rw [covecFn_eq_mulVec]
            rfl
          rw [hmul_eq]
          exact (mem_pointwiseT_iff_covecFn B hpμ hμv z η).mp hη_mem ⟨r.val, hr⟩
        · let i' : Fin (n - μ) := ⟨r.val - μ, by omega⟩
          have hsub : (⟨r.val - μ, by omega⟩ : Fin (n - μ)) = i' := rfl
          rw [hsub, Finset.sum_eq_single (j i')]
          · have hη_apply : η (j i') = ξ (j i') - ∑ i : Fin (n - μ), ξ (j i) * X i z (j i') := by
              simp [η]
            have hXk : ∀ i : Fin (n - μ), X i z (j i') = if i' = i then 1 else 0 :=
              fun i => (hs5 i).2.2 z hz i'
            simp only [Pi.single_eq_same, one_mul]
            rw [hη_apply]
            simp [hXk]
          · intro q _ hq
            simp [Pi.single_eq_of_ne hq]
          · intro hj
            exact False.elim (hj (Finset.mem_univ _))
      have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (hUb_det z hz)
      have hη0 : η.ofLp = 0 := by
        have hinv := congrArg G⁻¹.mulVec hGη
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
      have hη_eq : η = 0 := Cn.ext fun q => congrFun hη0 q
      exact sub_eq_zero.mp hη_eq
    refine ⟨fun z hz => ⟨hexp z hz, ?_, ?_⟩, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc i'
      have hval : (∑ i : Fin (n - μ), c i • X i z) (j i') = 0 := by rw [hc]; rfl
      have hXk : ∀ i : Fin (n - μ), X i z (j i') = if i' = i then 1 else 0 :=
        fun i => (hs5 i).2.2 z hz i'
      simpa [hXk] using hval
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn (hs5 i).2.1 hz
      · intro ξ hξ
        rw [hexp z hz ξ hξ]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro U' hU'Ub z hz ξ hξ
      let Z : VField n := fun w => ∑ i : Fin (n - μ), ξ (j i) • X i w
      refine ⟨Z, ?_, ?_, (hexp z (hU'Ub hz) ξ hξ).symm⟩
      · rw [VField.contDiffOn_iff_coeff]
        intro q
        have hZq : Z.coeff q = fun w => ∑ i : Fin (n - μ), ξ (j i) * (X i).coeff q w := by
          funext w
          simp [Z, VField.coeff]
        rw [hZq]
        exact ContDiffOn.sum fun i _ =>
          contDiffOn_const.mul (((VField.contDiffOn_iff_coeff (X i) Ub).mp (hs5 i).1 q).mono hU'Ub)
      · rw [satisfiesTOn_iff_pointwiseT]
        intro w hw
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn (hs5 i).2.1 (hU'Ub hw))
  have step7 : ∀ (μ : ℕ) (hpμ : p + 1 ≤ μ) (hμv : μ ≤ v) (hμn : μ < n)
      (j : Fin (n - μ) → Fin n) (Ub : Set (Cn n)),
      (∀ z ∈ Ub, ∀ ξ ∈ B.toBoundaryData.pointwiseT p μ z,
        ξ = ∑ i : Fin (n - μ), ξ (j i) • frameField B μ hμv hμn j i z) →
      ∀ {U' : Set (Cn n)}, IsOpen U' → U' ⊆ Ub →
        ∀ z' ∈ U', ∀ Y : GermConvention n U z',
          B.toBoundaryData.IsSectionT U p μ B.hn z' Y →
          ∃ (W : Set (Cn n)) (g : Fin (n - μ) → Cn n → ℂ),
            IsOpen W ∧ z' ∈ W ∧
            (∀ i : Fin (n - μ), ContDiffOn ℝ ∞ (g i) W) ∧
            ∀ w ∈ W, Y.field w = ∑ i : Fin (n - μ), g i w • frameField B μ hμv hμn j i w := by
    intro μ _ hμv hμn j Ub hexp U' hU' hU'Ub z' hz' Y hY
    refine ⟨Y.nhd ∩ U', fun i w => Y.field w (j i), Y.isOpen_nhd.inter hU', ⟨Y.mem_nhd, hz'⟩,
      fun i => (((VField.contDiffOn_iff_coeff Y.field Y.nhd).mp Y.smooth_field) (j i)).mono
        Set.inter_subset_left, ?_⟩
    intro w hw
    exact hexp w (hU'Ub hw.2) (Y.field w)
      (BoundaryData.mem_pointwiseT_of_satisfiesTOn B.hn hY hw.1)
  have step8 : ∃ U₁ : Set (Cn n), IsOpen U₁ ∧ z₀ ∈ U₁ ∧ U₁ ⊆ Ua ∧
      (∀ z ∈ U₁, (leviGramMat B z).det ≠ 0 ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (B.L k).apply (cplx (B.r k)) z ≠ 0)) ∧
      (∀ μ : ℕ, p + 1 ≤ μ → ∀ hμv : μ ≤ v, ∀ z ∈ U₁,
        LinearIndependent ℂ (covecFn B μ hμv z) ∧
        Module.finrank ℂ (B.toBoundaryData.pointwiseT p μ z) = n - μ) ∧
      (∀ μ : ℕ, p + 1 ≤ μ → μ ≤ v → μ < n →
        ∃ X : Fin (n - μ) → VField n,
          (∀ i : Fin (n - μ), ContDiffOn ℝ ∞ (X i) U₁ ∧
            B.toBoundaryData.SatisfiesTOn p μ B.hn U₁ (X i)) ∧
          (∀ z ∈ U₁,
            LinearIndependent ℂ (fun i : Fin (n - μ) => X i z) ∧
            Submodule.span ℂ (Set.range fun i : Fin (n - μ) => X i z) =
              B.toBoundaryData.pointwiseT p μ z) ∧
          (∀ z' ∈ U₁, ∀ Y : GermConvention n U z',
            B.toBoundaryData.IsSectionT U p μ B.hn z' Y →
            ∃ (W : Set (Cn n)) (g : Fin (n - μ) → Cn n → ℂ),
              IsOpen W ∧ z' ∈ W ∧
              (∀ i : Fin (n - μ), ContDiffOn ℝ ∞ (g i) W) ∧
              ∀ w ∈ W, Y.field w = ∑ i : Fin (n - μ), g i w • X i w) ∧
          (∀ z ∈ U₁, ∀ ξ ∈ B.toBoundaryData.pointwiseT p μ z,
            ∃ Z : VField n, ContDiffOn ℝ ∞ Z U₁ ∧
              B.toBoundaryData.SatisfiesTOn p μ B.hn U₁ Z ∧ Z z = ξ)) := by
    let Idx := {μ : Fin n // p + 1 ≤ μ.val ∧ μ.val ≤ v}
    have h4 : ∀ s : Idx, ∃ (j : Fin (n - s.1.val) → Fin n) (Ub : Set (Cn n)),
        IsOpen Ub ∧ z₀ ∈ Ub ∧ Ub ⊆ U ∧
        (∀ z ∈ Ub, (frameAugMat B s.1.val s.2.2 j z).det ≠ 0) ∧
        (∀ r c : Fin n, ContDiffOn ℝ ∞ (fun z => (frameAugMat B s.1.val s.2.2 j z)⁻¹ r c) Ub) :=
      fun s => step4 s.1.val s.2.1 s.2.2 s.1.isLt
    choose jFn UbFn hUb_open hz₀_Ub _ hUb_det hUb_inv using h4
    let U₁ : Set (Cn n) := Ua ∩ ⋂ s : Idx, UbFn s
    have hU₁_open : IsOpen U₁ := hUa_open.inter (isOpen_iInter_of_finite hUb_open)
    have hz₀_U₁ : z₀ ∈ U₁ := ⟨hz₀_Ua, Set.mem_iInter.mpr hz₀_Ub⟩
    have hU₁_Ua : U₁ ⊆ Ua := Set.inter_subset_left
    refine ⟨U₁, hU₁_open, hz₀_U₁, hU₁_Ua,
      fun z hz => hUa_prop z (hU₁_Ua hz),
      fun μ hpμ hμv z hz => step3 μ hpμ hμv z (hU₁_Ua hz), ?_⟩
    intro μ hpμ hμv hμn
    let s : Idx := ⟨⟨μ, hμn⟩, hpμ, hμv⟩
    have hU₁_Ub : U₁ ⊆ UbFn s := Set.inter_subset_right.trans (Set.iInter_subset UbFn s)
    have hs5 := step5 μ hpμ hμv hμn (jFn s) (UbFn s) (hUb_det s) (hUb_inv s)
    have hs6 := step6 μ hpμ hμv hμn (jFn s) (UbFn s) (hUb_det s) hs5
    refine ⟨frameField B μ hμv hμn (jFn s),
      fun i => ⟨(hs5 i).1.mono hU₁_Ub, (hs5 i).2.1.mono hU₁_Ub⟩,
      fun z hz => ⟨(hs6.1 z (hU₁_Ub hz)).2.1, (hs6.1 z (hU₁_Ub hz)).2.2⟩,
      step7 μ hpμ hμv hμn (jFn s) (UbFn s) (fun z hz => (hs6.1 z hz).1) hU₁_open hU₁_Ub,
      hs6.2 hU₁_Ub⟩
  obtain ⟨U₁, hU₁_open, hz₀_U₁, hU₁_Ua, hU₁_1, hU₁_2, hU₁_3⟩ := step8
  have step9 : ∀ z ∈ U₁, B.r1 z = 0 →
      p ≤ leviRank B.r1 z ∧
      (leviRank B.r1 z = p →
        leviNull B.r1 z = B.toBoundaryData.pointwiseT p (p + 1) z) := by
    intro z hz _
    have hzU : z ∈ U := hUa_sub (hU₁_Ua hz)
    let W := holTangent B.r1 z
    let h := leviSesq B.r1 z
    have hmap_ker : Submodule.map W.subtype (LinearMap.ker h) = leviNull B.r1 z := by
      ext ξ
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply, mem_leviNull_iff]
      constructor
      · rintro ⟨⟨x, hxW⟩, hxker, rfl⟩
        exact ⟨hxW, fun η hη => LinearMap.congr_fun hxker ⟨η, hη⟩⟩
      · rintro ⟨hξW, hξnull⟩
        refine ⟨⟨ξ, hξW⟩, ?_, rfl⟩
        ext ⟨η, hη⟩
        exact hξnull η hη
    have hfin_ker : Module.finrank ℂ (LinearMap.ker h) = Module.finrank ℂ (leviNull B.r1 z) := by
      rw [← hmap_ker]
      exact (Submodule.equivMapOfInjective W.subtype W.subtype_injective (LinearMap.ker h)).finrank_eq
    have hLi_tang : ∀ i : Fin p,
        B.L ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩ z ∈ W := by
      intro i
      have hi1 : 1 ≤ i.val + 1 := by omega
      have hip : i.val + 1 ≤ p := by have := i.isLt; omega
      rw [mem_holTangent, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
      exact B.bs1_tang ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩ hi1 hip z hzU
    let ξ : Fin p → W :=
      fun i => ⟨B.L ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩ z, hLi_tang i⟩
    have hGram_eq : (Matrix.of fun i j : Fin p => h (ξ i) (ξ j)) = leviGramMat B z := by
      ext i j
      simp [h, leviSesq, ξ, leviGramMat, LeviForm, CVField.ddbar_ofHol_ofBar]
    have hGram_unit : IsUnit (Matrix.of fun i j : Fin p => h (ξ i) (ξ j)) := by
      rw [hGram_eq]
      exact (Catlin.Cited.matrix_isUnit_iff_det_ne_zero _).mpr (hU₁_1 z hz).1
    have hp_le : p ≤ leviRank B.r1 z := by
      have ha := (Catlin.Cited.hermitian_a h ξ hGram_unit).1
      simpa [leviRank, W, hfin_ker] using ha
    refine ⟨hp_le, fun hrank => ?_⟩
    have hle : leviNull B.r1 z ≤ B.toBoundaryData.pointwiseT p (p + 1) z := by
      intro w hw
      rw [mem_leviNull_iff] at hw
      refine ⟨fun hn => ?_, fun hn j hj1 hjp => ?_, fun k hk1 hk2 => by omega⟩
      · have h0 : (⟨0, hn⟩ : Fin n) = ⟨0, B.hn⟩ := rfl
        rw [h0]
        exact hw.1
      · have h0 : (⟨0, hn⟩ : Fin n) = ⟨0, B.hn⟩ := rfl
        rw [h0]
        have hLj : B.L j z ∈ holTangent B.r1 z := by
          rw [mem_holTangent, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
          exact B.bs1_tang j hj1 hjp z hzU
        exact hw.2 (B.L j z) hLj
    have hfin_W : Module.finrank ℂ (holTangent B.r1 z) = n - 1 := by
      have hker1 : LinearMap.ker (dAtLin (cplx B.r1) z) = holTangent B.r1 z := rfl
      obtain ⟨q, hq⟩ :=
        (fderiv_ne_zero_iff_exists_dz_ne_zero B.r1 z).mp (B.r1_def.dr_ne z hzU)
      have hsurj1 : Function.Surjective (dAtLin (cplx B.r1) z) := by
        intro c
        refine ⟨(c / dz q (cplx B.r1) z) • Cn.e q, ?_⟩
        have hqe : dAtLin (cplx B.r1) z (Cn.e q) = dz q (cplx B.r1) z := by
          simp [dAtLin, dAt_def]
        rw [map_smul, hqe, smul_eq_mul, div_mul_cancel₀ c hq]
      have hrn := LinearMap.finrank_range_add_finrank_ker (dAtLin (cplx B.r1) z)
      rw [LinearMap.range_eq_top.mpr hsurj1, finrank_top, Module.finrank_self,
        finrank_euclideanSpace_fin, hker1] at hrn
      omega
    have hadd := finrank_leviNull_add_leviRank B.r1 z
    have hfin_T := (hU₁_2 (p + 1) le_rfl B.hpv z hz).2
    have hpn : p + 1 ≤ n := le_trans B.hpv B.hvn
    have hfin_eq : Module.finrank ℂ (leviNull B.r1 z) =
        Module.finrank ℂ (B.toBoundaryData.pointwiseT p (p + 1) z) := by
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  exact ⟨U₁, hU₁_open, hz₀_U₁, hU₁_Ua.trans hUa_sub, hU₁_1, hU₁_2, hU₁_3, step9⟩

end Catlin.C84.BoundarySystem
