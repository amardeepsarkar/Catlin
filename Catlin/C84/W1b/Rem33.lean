import Mathlib
import Catlin.C84.W1b.HypW
import Catlin.C84.W1a.LambdaTriangular
import Catlin.C84.W1b.LambdaTriangularProps
import Catlin.C84.W1b.AdaptedCoords
import Catlin.C84.W1b.WeightedFrame
import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

@[simp]
private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (q : Fin n) :
    (∑ i ∈ s, v i) q = ∑ i ∈ s, v i q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem frame_apply_lt {n v : ℕ}
    (e : Fin n → Fin n → Cn n → ℂ) {i l : Fin n} (hi : v ≤ i.val) (hl : l.val < v)
    (z : Cn n) :
    (Cn.e i + ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < v), e i m z • Cn.e m) l =
      e i l z := by
  have hli : l ≠ i := fun h => by have := congrArg Fin.val h; omega
  have hl_mem : l ∈ Finset.univ.filter (fun m : Fin n => m.val < v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
  simp only [PiLp.add_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul,
    Cn.e_apply, hli, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single l]
  · simp
  · intro m _ hml
    simp [hml.symm]
  · intro hnot
    exact False.elim (hnot hl_mem)

private theorem frame_apply_ge {n v : ℕ}
    (e : Fin n → Fin n → Cn n → ℂ) (i : Fin n) {k : Fin n} (hk : v ≤ k.val)
    (z : Cn n) :
    (Cn.e i + ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < v), e i m z • Cn.e m) k =
      (Cn.e i : Cn n) k := by
  simp only [PiLp.add_apply, cn_sum_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < v),
      e i m z * (Cn.e m : Cn n) k = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hlt : m.val < v := (Finset.mem_filter.mp hm).2
    have hkm : k ≠ m := fun h => by have := congrArg Fin.val h; omega
    simp [hkm]
  rw [hsum, add_zero]

private theorem satisfiesTOn_sub {n p μ : ℕ} {D : BoundaryData n} {hn : 0 < n}
    {S : Set (Cn n)} {X Y : VField n}
    (hX : D.SatisfiesTOn p μ hn S X) (hY : D.SatisfiesTOn p μ hn S Y) :
    D.SatisfiesTOn p μ hn S (X - Y) := by
  refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
  · have h1 := hX.1 w hw
    have h2 := hY.1 w hw
    have hexp : (X - Y).apply (cplx (D.r ⟨0, hn⟩)) w =
        X.apply (cplx (D.r ⟨0, hn⟩)) w - Y.apply (cplx (D.r ⟨0, hn⟩)) w := by
      simp only [VField.apply_def, Pi.sub_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hexp, h1, h2, sub_zero]
  · have h1 := hX.2.1 j hj1 hjp w hw
    have h2 := hY.2.1 j hj1 hjp w hw
    rw [CVField.ddbar_ofHol_ofBar] at h1 h2 ⊢
    have hexp : leviAt (cplx (D.r ⟨0, hn⟩)) w ((X - Y) w) (D.L j w) =
        leviAt (cplx (D.r ⟨0, hn⟩)) w (X w) (D.L j w) -
          leviAt (cplx (D.r ⟨0, hn⟩)) w (Y w) (D.L j w) := by
      simp only [leviAt_def, Pi.sub_apply, PiLp.sub_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hexp, h1, h2, sub_zero]
  · have h1 := hX.2.2 k hk1 hkμ w hw
    have h2 := hY.2.2 k hk1 hkμ w hw
    have hexp : (X - Y).apply (cplx (D.r k)) w =
        X.apply (cplx (D.r k)) w - Y.apply (cplx (D.r k)) w := by
      simp only [VField.apply_def, Pi.sub_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hexp, h1, h2, sub_zero]

private theorem contDiffOn_of_mem_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ}
    {X : VField n} (hX : X ∈ HclassVF10 μ s) (U : Set (Cn n)) :
    ContDiffOn ℝ ∞ X U := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  obtain ⟨q, _, hq⟩ := hX k
  rw [hq]
  exact (Poly.contDiff_toFn_real q).contDiffOn

private theorem psiMap_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    psiMap A 0 = 0 := by
  apply Cn.ext
  intro k
  simp [psiMap]

private theorem poly_toFn_sub {n : ℕ} (p q : Poly (Fin n)) :
    Poly.toFn (p - q) = Poly.toFn p - Poly.toFn q := by
  funext z
  simp [Poly.toFn, Poly.zeval]

private theorem poly_toFn_zero {n : ℕ} :
    Poly.toFn (0 : Poly (Fin n)) = 0 := by
  funext z
  simp [Poly.toFn, Poly.zeval]

/-- [c84:rem:3.3] Global polynomial frames in `ℋ^{\mathrm{vf}}(1/λ_i; Λ)` for `𝒯_{v+1}(ℬ_v)` of a homogeneous boundary system (Catlin 1984, Remark 3.3). -/
theorem rem33 {n p v : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite) (hW : HypW p Λ)
    (hv : v < n) (B : BoundarySystem n Set.univ 0 p v)
    (hB : B ∈ HomogeneousSystem p v Λ) :
    (∃ (A : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → Fin n → Cn n → ℂ),
      IsUnit A ∧
      LambdaBlockDiag Λ A ∧
      (∀ i : Fin n, v ≤ i.val → ∀ l : Fin n, l.val < v →
        e i l ∈ HclassFn Λ.recip (Λ.recip l - Λ.recip i)) ∧
      let Z : Fin n → VField n := fun i w =>
        Cn.e i + ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < v), e i l w • Cn.e l
      let Y : Fin n → VField n := fun i => VField.pullback (psiMap A) (Z i)
      (∀ i : Fin n, v ≤ i.val →
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ (Y i) ∧
        Y i ∈ HclassVF10 Λ.recip (Λ.recip i)) ∧
      (∀ L : GermConvention n Set.univ 0,
        B.toBoundaryData.IsSectionT Set.univ p v B.hn 0 L →
        ∃ g : Fin n → Cn n → ℂ,
          (∀ i : Fin n, v ≤ i.val → SmoothNear (g i) 0) ∧
          (L.field =ᶠ[nhds 0] fun z =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val), g i z • Y i z))) ∧
    ((∃ c₀ : ℂ, ∀ ξ : Cn n, dAt (cplx B.r1) 0 ξ = c₀ * ξ ⟨0, B.hn⟩) →
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        ∀ ξ : Cn n, dAt (cplx (B.r k)) 0 ξ = ξ k) →
      ∃ e : Fin n → Fin n → Cn n → ℂ,
        let Y : Fin n → VField n := fun i z =>
          Cn.e i + ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < v), e i l z • Cn.e l
        (∀ i : Fin n, v ≤ i.val →
          (∀ l : Fin n, l.val < v → e i l ∈ HclassFn Λ.recip (Λ.recip l - Λ.recip i)) ∧
          B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ (Y i) ∧
          Y i ∈ HclassVF10 Λ.recip (Λ.recip i)) ∧
        (∀ L : GermConvention n Set.univ 0,
          B.toBoundaryData.IsSectionT Set.univ p v B.hn 0 L →
          ∃ g : Fin n → Cn n → ℂ,
            (∀ i : Fin n, v ≤ i.val → SmoothNear (g i) 0) ∧
            (L.field =ᶠ[nhds 0] fun z =>
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val), g i z • Y i z)) ∧
        (∀ e' : Fin n → Fin n → Cn n → ℂ,
          (∀ i : Fin n, v ≤ i.val →
            (∀ l : Fin n, l.val < v → ∃ q : Poly (Fin n), e' i l = Poly.toFn q) ∧
            B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ (fun z =>
              Cn.e i +
                ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < v),
                  e' i l z • Cn.e l)) →
          ∀ i : Fin n, v ≤ i.val → ∀ l : Fin n, l.val < v → e' i l = e i l)) := by
  have hWv : HypWv Λ B := HypWv.of_mem_homogeneousSystem hW hB
  have hhom : IsHomogRelativeTo Λ B := hB.2
  -- Step 1: Choose invertible Λ-block-diagonal A via adaptedCoords so B' is homogeneous and satisfies (N).
  have step1 :
      ∃ (A : Matrix (Fin n) (Fin n) ℂ) (B' : BoundarySystem n Set.univ 0 p v),
        IsUnit A ∧
        LambdaBlockDiag Λ A ∧
        HypWv Λ B' ∧
        IsHomogRelativeTo Λ B' ∧
        (∃ c₀ : ℂ, ∀ ξ : Cn n, dAt (cplx B'.r1) 0 ξ = c₀ * ξ ⟨0, B'.hn⟩) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          ∀ ξ : Cn n, dAt (cplx (B'.r k)) 0 ξ = ξ k) ∧
        (∀ g : GermConvention n Set.univ 0,
          B.toBoundaryData.IsSectionT Set.univ p v B.hn 0 g →
          ∃ g' : GermConvention n Set.univ 0,
            g'.nhd = psiMap A⁻¹ ⁻¹' g.nhd ∧
            g'.field = VField.pullback (psiMap A⁻¹) g.field ∧
            B'.toBoundaryData.IsSectionT Set.univ p v B'.hn 0 g') ∧
        (∀ g' : GermConvention n Set.univ 0,
          B'.toBoundaryData.IsSectionT Set.univ p v B'.hn 0 g' →
          ∃ g : GermConvention n Set.univ 0,
            g.nhd = psiMap A ⁻¹' g'.nhd ∧
            g.field = VField.pullback (psiMap A) g'.field ∧
            B.toBoundaryData.IsSectionT Set.univ p v B.hn 0 g ∧
            VField.pullback (psiMap A⁻¹) g.field = g'.field) ∧
        (∀ X : VField n,
          VField.pullback (psiMap A) (VField.pullback (psiMap A⁻¹) X) = X ∧
          VField.pullback (psiMap A⁻¹) (VField.pullback (psiMap A) X) = X) := by
    have hadapt := adaptedCoords Λ B hv hWv
    obtain ⟨A, hA_unit, hA_bd, hA_rows⟩ := hadapt.2.1 hfin hhom
    obtain ⟨B', _, hWv', ⟨c₀, _, hc₀⟩, hNk', hTrans, hHomTrans⟩ :=
      hadapt.2.2 A hA_unit hA_bd.toLambdaTriangular hA_rows
    have hTv := hTrans v B.hpv le_rfl
    exact ⟨A, B', hA_unit, hA_bd, hWv', hHomTrans hA_bd hhom,
      ⟨c₀, hc₀⟩, hNk', hTv.1, hTv.2.1, hTv.2.2⟩
  obtain ⟨A, B', hA_unit, hA_bd, hWv', hhom', hN1', hNk', hFwd, hBwd, hPullInv⟩ := step1
  -- Step 2: Apply weightedFrame (μ = v) to B' to obtain polynomial fields Z_i and local germ spanning.
  have step2 :
      ∃ e : Fin n → Fin n → Cn n → ℂ,
        let Z : Fin n → VField n := fun i w =>
          Cn.e i + ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < v), e i l w • Cn.e l
        (∀ i : Fin n, v ≤ i.val →
          (∀ l : Fin n, l.val < v → e i l ∈ HclassFn Λ.recip (Λ.recip l - Λ.recip i)) ∧
          Z i ∈ HclassVF10 Λ.recip (Λ.recip i) ∧
          B'.toBoundaryData.SatisfiesTOn p v B'.hn Set.univ (Z i)) ∧
        (∀ L' : GermConvention n Set.univ 0,
          B'.toBoundaryData.IsSectionT Set.univ p v B'.hn 0 L' →
          (L'.field =ᶠ[nhds 0] fun w =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val),
              L'.field.coeff i w • Z i w)) :=
    ((weightedFrame Λ B' hv hWv' hN1' hNk' v B'.hpv le_rfl).2.2 hfin hhom').1
  obtain ⟨e, hZ_props, hZ_span⟩ := step2
  let Z : Fin n → VField n := fun i w =>
    Cn.e i + ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < v), e i l w • Cn.e l
  let Y : Fin n → VField n := fun i => VField.pullback (psiMap A) (Z i)
  -- Step 3: Pull back Z_i along ψ_A (push forward by A⁻¹) to get Y_i ∈ HclassVF10 satisfying T on ℂⁿ.
  have step3 :
      ∀ i : Fin n, v ≤ i.val →
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ (Y i) ∧
        Y i ∈ HclassVF10 Λ.recip (Λ.recip i) := by
    intro i hi
    have hZi_H : Z i ∈ HclassVF10 Λ.recip (Λ.recip i) := (hZ_props i hi).2.1
    have hZi_T : B'.toBoundaryData.SatisfiesTOn p v B'.hn Set.univ (Z i) := (hZ_props i hi).2.2
    have hZi_cd : ContDiffOn ℝ ∞ (Z i) Set.univ := contDiffOn_of_mem_HclassVF10 hZi_H Set.univ
    let gZ : GermConvention n Set.univ 0 :=
      GermConvention.ofGlobal isOpen_univ (Set.mem_univ 0) (Z i) hZi_cd
    obtain ⟨gY, hgY_nhd, hgY_field, hgY_sec, -⟩ := hBwd gZ hZi_T
    have hYi_T : B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ (Y i) := by
      have hsec : B.toBoundaryData.SatisfiesTOn p v B.hn gY.nhd gY.field := hgY_sec
      have hnhd_univ : gY.nhd = Set.univ := hgY_nhd
      rwa [hnhd_univ, hgY_field] at hsec
    have hProps := LambdaTriangular.props Λ
    have hAinv_bd : LambdaBlockDiag Λ A⁻¹ := (hProps.1.2.2 A hA_unit).2 hA_bd
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
    have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
    have hAinv_unit : IsUnit A⁻¹ := ⟨⟨A⁻¹, A, hAinvA, hAAinv⟩, rfl⟩
    have hAinv_det : IsUnit A⁻¹.det := (Matrix.isUnit_iff_isUnit_det A⁻¹).mp hAinv_unit
    have hAinv_inv : (A⁻¹)⁻¹ = A := by
      calc (A⁻¹)⁻¹ = (A * A⁻¹) * (A⁻¹)⁻¹ := by rw [hAAinv, one_mul]
        _ = A * (A⁻¹ * (A⁻¹)⁻¹) := Matrix.mul_assoc A A⁻¹ (A⁻¹)⁻¹
        _ = A := by rw [Matrix.mul_nonsing_inv A⁻¹ hAinv_det, mul_one]
    have hYi_H : VField.pullback (psiMap (A⁻¹)⁻¹) (Z i) ∈ HclassVF10 Λ.recip (Λ.recip i) :=
      (hProps.2.2 A⁻¹ hAinv_unit).2.2 hAinv_bd (Λ.recip i) (Z i) hZi_H
    rw [hAinv_inv] at hYi_H
    exact ⟨hYi_T, hYi_H⟩
  -- Step 4: Expand any germ L ∈ 𝒯_{v+1}(ℬ_v)_0 in the pulled-back frame Y_i near 0.
  have step4 :
      ∀ L : GermConvention n Set.univ 0,
        B.toBoundaryData.IsSectionT Set.univ p v B.hn 0 L →
        ∃ g : Fin n → Cn n → ℂ,
          (∀ i : Fin n, v ≤ i.val → SmoothNear (g i) 0) ∧
          (L.field =ᶠ[nhds 0] fun z =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val), g i z • Y i z) := by
    intro L hL
    obtain ⟨L', _, hL'_field, hL'_sec⟩ := hFwd L hL
    have hL_inv : VField.pullback (psiMap A) L'.field = L.field := by
      rw [hL'_field]
      exact (hPullInv L.field).1
    have hL'_exp := hZ_span L' hL'_sec
    let g : Fin n → Cn n → ℂ := fun i z => L'.field.coeff i (psiMap A z)
    have hpsi_cd : ContDiff ℝ ∞ (psiMap A) := contDiff_psiMap A
    have hpsi_0 : psiMap A 0 = 0 := psiMap_zero_right A
    refine ⟨g, fun i _ => ?_, ?_⟩
    · have hcoeff_cd : ContDiffOn ℝ ∞ (L'.field.coeff i) L'.nhd :=
        (VField.contDiffOn_iff_coeff L'.field L'.nhd).mp L'.smooth_field i
      refine ⟨psiMap A ⁻¹' L'.nhd, L'.isOpen_nhd.preimage hpsi_cd.continuous, ?_,
        hcoeff_cd.comp hpsi_cd.contDiffOn (fun _ hz => hz)⟩
      show psiMap A 0 ∈ L'.nhd
      rw [hpsi_0]
      exact L'.mem_nhd
    · have hpsi_tendsto : Filter.Tendsto (psiMap A) (nhds 0) (nhds 0) := by
        have hcont : ContinuousAt (psiMap A) 0 := hpsi_cd.continuous.continuousAt
        simpa [ContinuousAt, hpsi_0] using hcont
      have hev_comp : ∀ᶠ z in nhds (0 : Cn n),
          L'.field (psiMap A z) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val),
              L'.field.coeff i (psiMap A z) • Z i (psiMap A z) :=
        hpsi_tendsto.eventually hL'_exp
      refine hev_comp.mono fun z hz => ?_
      calc L.field z
          = clmInv (fderiv ℂ (psiMap A) z) (L'.field (psiMap A z)) := by
              change L.field z = VField.pullback (psiMap A) L'.field z
              rw [hL_inv]
        _ = clmInv (fderiv ℂ (psiMap A) z)
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val),
                L'.field.coeff i (psiMap A z) • Z i (psiMap A z)) :=
              congrArg (clmInv (fderiv ℂ (psiMap A) z)) hz
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val),
              g i z • Y i z := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul]
              rfl
  -- Step 5: Under normalization (N) with A = I, obtain the canonical polynomial frame and its uniqueness.
  have step5 :
      (∃ c₀ : ℂ, ∀ ξ : Cn n, dAt (cplx B.r1) 0 ξ = c₀ * ξ ⟨0, B.hn⟩) →
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        ∀ ξ : Cn n, dAt (cplx (B.r k)) 0 ξ = ξ k) →
      ∃ e : Fin n → Fin n → Cn n → ℂ,
        let Y : Fin n → VField n := fun i z =>
          Cn.e i + ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < v), e i l z • Cn.e l
        (∀ i : Fin n, v ≤ i.val →
          (∀ l : Fin n, l.val < v → e i l ∈ HclassFn Λ.recip (Λ.recip l - Λ.recip i)) ∧
          B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ (Y i) ∧
          Y i ∈ HclassVF10 Λ.recip (Λ.recip i)) ∧
        (∀ L : GermConvention n Set.univ 0,
          B.toBoundaryData.IsSectionT Set.univ p v B.hn 0 L →
          ∃ g : Fin n → Cn n → ℂ,
            (∀ i : Fin n, v ≤ i.val → SmoothNear (g i) 0) ∧
            (L.field =ᶠ[nhds 0] fun z =>
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val), g i z • Y i z)) ∧
        (∀ e' : Fin n → Fin n → Cn n → ℂ,
          (∀ i : Fin n, v ≤ i.val →
            (∀ l : Fin n, l.val < v → ∃ q : Poly (Fin n), e' i l = Poly.toFn q) ∧
            B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ (fun z =>
              Cn.e i +
                ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < v),
                  e' i l z • Cn.e l)) →
          ∀ i : Fin n, v ≤ i.val → ∀ l : Fin n, l.val < v → e' i l = e i l) := by
    intro hN1 hNk
    obtain ⟨⟨e₀, hY₀_props, hY₀_span⟩, hY₀_uniq⟩ :=
      (weightedFrame Λ B hv hWv hN1 hNk v B.hpv le_rfl).2.2 hfin hhom
    let Y₀ : Fin n → VField n := fun i z =>
      Cn.e i + ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < v), e₀ i l z • Cn.e l
    refine ⟨e₀, fun i hi => ⟨(hY₀_props i hi).1, (hY₀_props i hi).2.2, (hY₀_props i hi).2.1⟩,
      fun L hL => ⟨fun i => L.field.coeff i, fun i _ => ?_, hY₀_span L hL⟩,
      fun e' he' i hi l hl => ?_⟩
    · exact SmoothNear.of_contDiffOn
        ((VField.contDiffOn_iff_coeff L.field L.nhd).mp L.smooth_field i)
        L.isOpen_nhd L.mem_nhd
    · let Y' : VField n := fun z =>
        Cn.e i + ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < v), e' i m z • Cn.e m
      have hdiff_zero : Y' - Y₀ i = 0 := by
        refine hY₀_uniq (Y' - Y₀ i) (fun k => ?_)
          (satisfiesTOn_sub (he' i hi).2 (hY₀_props i hi).2.2)
          (fun m hm z => ?_)
        · by_cases hk : k.val < v
          · obtain ⟨q₁, hq₁⟩ := (he' i hi).1 k hk
            obtain ⟨q₂, _, hq₂⟩ := (hY₀_props i hi).1 k hk
            refine ⟨q₁ - q₂, ?_⟩
            rw [poly_toFn_sub, ← hq₁, ← hq₂]
            funext z
            change Y' z k - Y₀ i z k = e' i k z - e₀ i k z
            rw [frame_apply_lt e' hi hk z, frame_apply_lt e₀ hi hk z]
          · have hk_ge : v ≤ k.val := Nat.le_of_not_lt hk
            refine ⟨0, ?_⟩
            rw [poly_toFn_zero]
            funext z
            change Y' z k - Y₀ i z k = 0
            rw [frame_apply_ge e' i hk_ge z, frame_apply_ge e₀ i hk_ge z, sub_self]
        · change Y' z m - Y₀ i z m = 0
          rw [frame_apply_ge e' i hm z, frame_apply_ge e₀ i hm z, sub_self]
      have hY_eq : Y' = Y₀ i := sub_eq_zero.mp hdiff_zero
      funext z
      calc e' i l z = Y' z l := (frame_apply_lt e' hi hl z).symm
        _ = Y₀ i z l := by rw [hY_eq]
        _ = e₀ i l z := frame_apply_lt e₀ hi hl z
  exact ⟨⟨A, e, hA_unit, hA_bd, fun i hi l hl => (hZ_props i hi).1 l hl, step3, step4⟩, step5⟩

end Catlin.C84
