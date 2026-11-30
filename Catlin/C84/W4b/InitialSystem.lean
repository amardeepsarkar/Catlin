import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.BoundarySystemExtend
import Catlin.Cited.Hermitian
import Catlin.Standard.Algebra.Hermitian
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem leviForm_symm {n : ℕ} {ρ : Cn n → ℝ} {z : Cn n}
    (hρ : ContDiffAt ℝ 2 (cplx ρ) z) (x y : Cn n) :
    LeviForm ρ z y x = conj (LeviForm ρ z x y) := by
  simp only [LeviForm_def, map_sum, map_mul, Complex.conj_conj]
  have hcoeff : ∀ a b : Fin n,
      conj (dz a (dzbar b (cplx ρ)) z) = dz b (dzbar a (cplx ρ)) z := by
    intro a b
    rw [conj_dz]
    have hfun : (fun w => conj (dzbar b (cplx ρ) w)) = dz b (cplx ρ) := by
      funext w
      rw [conj_dzbar]
      simp [cplx]
    rw [hfun, ← dz_dzbar_comm hρ b a]
  simp only [hcoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private noncomputable def leviHermitianForm {n : ℕ} (r : Cn n → ℝ) (z : Cn n)
    (hr : ContDiffAt ℝ 2 (cplx r) z) :
    (holTangent r z) →ₗ[ℂ] (holTangent r z) →ₗ⋆[ℂ] ℂ :=
  Catlin.Standard.Algebra.mkHermitianForm
    (fun x y : holTangent r z => LeviForm r z x.1 y.1)
    (fun x₁ x₂ y => LeviForm_add_left r z x₁.1 x₂.1 y.1)
    (fun c x y => LeviForm_smul_left r z c x.1 y.1)
    (fun x y => leviForm_symm hr x.1 y.1)

private theorem leviRank_eq_hermitian_rank {n : ℕ} {r : Cn n → ℝ} {z : Cn n}
    (hr : ContDiffAt ℝ 2 (cplx r) z) :
    leviRank r z =
      Module.finrank ℂ (holTangent r z) -
        Module.finrank ℂ (LinearMap.ker (leviHermitianForm r z hr)) := by
  have heq : Module.finrank ℂ (LinearMap.ker (leviHermitianForm r z hr)) =
      Module.finrank ℂ (leviNull r z) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun x =>
          ⟨x.1.1, x.1.2, fun η hη =>
            (Catlin.Standard.Algebra.mem_ker_hermitianForm_iff
              (leviHermitianForm r z hr) x.1).mp x.2 ⟨η, hη⟩⟩
        invFun := fun y =>
          ⟨⟨y.1, y.2.1⟩,
            (Catlin.Standard.Algebra.mem_ker_hermitianForm_iff
              (leviHermitianForm r z hr) ⟨y.1, y.2.1⟩).mpr fun η =>
              y.2.2 η.1 η.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  rw [leviRank, heq]

private noncomputable def dAtLin {n : ℕ} (f : Cn n → ℂ) (z : Cn n) : Cn n →ₗ[ℂ] ℂ where
  toFun ξ := dAt f z ξ
  map_add' ξ₁ ξ₂ := by simp only [dAt_eq_dzDir, dzDir_add_dir]
  map_smul' c ξ := by simp only [dAt_eq_dzDir, dzDir_smul_dir, RingHom.id_apply, smul_eq_mul]

/-- [c84:aux:W4-initial-system] Existence of an initial boundary system `ℬ_{p'+1}` of rank
`p' = leviRank r₁ z` at every boundary point `z ∈ U ∩ {r₁ = 0}`, and extension in at most `n`
steps to a maximal boundary system at `z`. -/
theorem initialSystem {n : ℕ} {U : Set (Cn n)} {r₁ : Cn n → ℝ} {z : Cn n}
    (hr₁ : IsLocalDefining U r₁) (hz : z ∈ U) (hr₁0 : r₁ z = 0) :
    let p' : ℕ := leviRank r₁ z
    ∃ (U₁ : Set (Cn n)) (B₀ : BoundarySystem n U₁ z p' (p' + 1)),
      IsOpen U₁ ∧ z ∈ U₁ ∧ U₁ ⊆ U ∧ B₀.r1 = r₁ ∧
      ∃ (U₂ : Set (Cn n)) (v : ℕ) (B : BoundarySystem n U₂ z p' v),
        p' + 1 ≤ v ∧ v - (p' + 1) ≤ n ∧
        IsOpen U₂ ∧ z ∈ U₂ ∧ U₂ ⊆ U₁ ∧
        B.r1 = r₁ ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p' → B.L j = B₀.L j) ∧
        B.IsMaximal := by
  intro p'
  obtain ⟨q, hq⟩ := (fderiv_ne_zero_iff_exists_dz_ne_zero r₁ z).mp (hr₁.dr_ne z hz)
  have hn : 0 < n := Nat.zero_lt_of_lt q.isLt
  have hp' : p' + 1 ≤ n := by
    have hker : LinearMap.ker (dAtLin (cplx r₁) z) = holTangent r₁ z := rfl
    have hsurj : Function.Surjective (dAtLin (cplx r₁) z) := by
      intro c
      refine ⟨(c / dz q (cplx r₁) z) • Cn.e q, ?_⟩
      have hqe : dAtLin (cplx r₁) z (Cn.e q) = dz q (cplx r₁) z := by
        simp [dAtLin, dAt_def]
      rw [map_smul, hqe, smul_eq_mul, div_mul_cancel₀ c hq]
    have hrn := LinearMap.finrank_range_add_finrank_ker (dAtLin (cplx r₁) z)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      finrank_Cn, hker] at hrn
    have hle : p' ≤ Module.finrank ℂ (holTangent r₁ z) := Nat.sub_le _ _
    omega
  have step1 :
      ∃ (U₁ : Set (Cn n)) (X : holTangent r₁ z → VField n),
        IsOpen U₁ ∧ z ∈ U₁ ∧ U₁ ⊆ U ∧
        (∀ ξ : holTangent r₁ z,
          ContDiffOn ℝ ∞ (X ξ) U₁ ∧
          (∀ w ∈ U₁, (X ξ).apply (cplx r₁) w = 0) ∧
          X ξ z = ξ.1) := by
    let f : Cn n → ℂ := dz q (cplx r₁)
    have hf_smooth : ContDiffOn ℝ ∞ f U := hr₁.smooth.cplx.dz hr₁.isOpen q
    let U₁ : Set (Cn n) := U ∩ f ⁻¹' ({0}ᶜ)
    have hU₁_open : IsOpen U₁ :=
      hf_smooth.continuousOn.isOpen_inter_preimage hr₁.isOpen isOpen_compl_singleton
    have hzU₁ : z ∈ U₁ := ⟨hz, hq⟩
    have hU₁U : U₁ ⊆ U := Set.inter_subset_left
    let N : Cn n := Cn.e q
    let X : holTangent r₁ z → VField n :=
      fun ξ w => ξ.1 - (dAt (cplx r₁) w ξ.1 / f w) • N
    refine ⟨U₁, X, hU₁_open, hzU₁, hU₁U, fun ξ => ⟨?_, ?_, ?_⟩⟩
    · rw [VField.contDiffOn_iff_coeff]
      intro k
      have hcoeff : (X ξ).coeff k =
          fun w => ξ.1 k - (dAt (cplx r₁) w ξ.1 * (f w)⁻¹) * N k := by
        funext w
        simp [X, VField.coeff, div_eq_mul_inv]
      rw [hcoeff]
      have hd_smooth : ContDiffOn ℝ ∞ (fun w => dAt (cplx r₁) w ξ.1) U₁ := by
        simp only [dAt_def]
        exact ContDiffOn.sum fun j _ =>
          ((hr₁.smooth.cplx.dz hr₁.isOpen j).mono hU₁U).mul contDiffOn_const
      have hf_inv : ContDiffOn ℝ ∞ (fun w => (f w)⁻¹) U₁ :=
        (hf_smooth.mono hU₁U).inv fun w hw => hw.2
      exact contDiffOn_const.sub ((hd_smooth.mul hf_inv).mul contDiffOn_const)
    · intro w hw
      rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
      change dAtLin (cplx r₁) w (ξ.1 - (dAt (cplx r₁) w ξ.1 / f w) • N) = 0
      have hN : dAtLin (cplx r₁) w N = f w := by
        simp [dAtLin, dAt_def, N, f]
      rw [map_sub, map_smul, smul_eq_mul, hN]
      change dAt (cplx r₁) w ξ.1 - (dAt (cplx r₁) w ξ.1 / f w) * f w = 0
      rw [div_mul_cancel₀ _ hw.2, sub_self]
    · have hξz : dAt (cplx r₁) z ξ.1 = 0 := ξ.2
      simp [X, hξz]
  obtain ⟨U₁, X, hU₁_open, hzU₁, hU₁U, hX⟩ := step1
  have step2 :
      ∃ (B₀ : BoundarySystem n U₁ z p' (p' + 1)),
        B₀.r1 = r₁ := by
    have hr_c2 : ContDiffAt ℝ 2 (cplx r₁) z :=
      (hr₁.smooth.cplx.contDiffAt (hr₁.isOpen.mem_nhds hz)).of_le (by simp)
    let h := leviHermitianForm r₁ z hr_c2
    have hh : ∀ x y : holTangent r₁ z, h y x = conj (h x y) :=
      fun x y => leviForm_symm hr_c2 x.1 y.1
    obtain ⟨b, H, hH_unit, hb_mat, _⟩ := Catlin.Cited.hermitian_d h hh
    have hq₁ : Module.finrank ℂ (holTangent r₁ z) - Module.finrank ℂ (LinearMap.ker h) = p' :=
      (leviRank_eq_hermitian_rank hr_c2).symm
    let e := finCongr hq₁
    let ξ : Fin p' → holTangent r₁ z := fun i => b (Sum.inl (e.symm i))
    let L₀ : Fin n → VField n := fun j =>
      if hj : 1 ≤ j.val ∧ j.val ≤ p' then X (ξ ⟨j.val - 1, by omega⟩) else 0
    have hL₀ : ∀ (j : Fin n) (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p'),
        L₀ j = X (ξ ⟨j.val - 1, by omega⟩) := by
      intro j hj1 hjp
      simp only [L₀, hj1, hjp, and_self, ↓reduceDIte]
    have hmat_eq :
        (Matrix.of fun i j : Fin p' =>
          CVField.ddbar (cplx r₁)
            (CVField.ofHol (L₀ ⟨i.val + 1, by omega⟩))
            (CVField.ofBar (L₀ ⟨j.val + 1, by omega⟩)) z) =
        Matrix.reindex e e H := by
      ext i j
      have hi_lt : i.val < p' := i.isLt
      have hj_lt : j.val < p' := j.isLt
      have hi : L₀ ⟨i.val + 1, by omega⟩ = X (ξ i) := by
        simpa using hL₀ ⟨i.val + 1, by omega⟩ (Nat.succ_pos i.val) hi_lt
      have hj : L₀ ⟨j.val + 1, by omega⟩ = X (ξ j) := by
        simpa using hL₀ ⟨j.val + 1, by omega⟩ (Nat.succ_pos j.val) hj_lt
      rw [Matrix.of_apply, hi, hj, CVField.ddbar_ofHol_ofBar, (hX (ξ i)).2.2, (hX (ξ j)).2.2]
      change h (ξ i) (ξ j) = H (e.symm i) (e.symm j)
      have hcell := congrFun (congrFun hb_mat (Sum.inl (e.symm i))) (Sum.inl (e.symm j))
      simpa [ξ] using hcell
    let B₀ : BoundarySystem n U₁ z p' (p' + 1) :=
      { r := fun _ => r₁
        L := L₀
        c := fun _ => 1
        w := fun _ => []
        useIm := fun _ => false
        hn := hn
        hpv := le_rfl
        hvn := hp'
        hz₀ := hzU₁
        r1_def := hr₁.mono hU₁_open hU₁U
        r1_zero := hr₁0
        rank_eq := rfl
        rk_smooth := fun k hk1 hk2 => by omega
        Lj_smooth := fun j hj1 hj2 => by
          have hjp : j.val ≤ p' := by omega
          rw [hL₀ j hj1 hjp]
          exact (hX (ξ ⟨j.val - 1, by omega⟩)).1
        ck_pos := fun k hk1 hk2 => by omega
        bs1_tang := fun j hj1 hjp w hw => by
          rw [hL₀ j hj1 hjp]
          exact (hX (ξ ⟨j.val - 1, by omega⟩)).2.1 w hw
        bs1_inv := by
          change IsUnit (Matrix.of fun i j : Fin p' =>
            CVField.ddbar (cplx r₁)
              (CVField.ofHol (L₀ ⟨i.val + 1, by omega⟩))
              (CVField.ofBar (L₀ ⟨j.val + 1, by omega⟩)) z).det
          rw [hmat_eq, Matrix.det_reindex_self]
          exact (Matrix.isUnit_iff_isUnit_det H).mp hH_unit
        bs2_a := fun k hk1 hk2 => by omega
        bs2_b := fun k hk1 hk2 => by omega
        bs2_c := fun k hk1 hk2 => by omega
        bs2_d := fun k hk1 hk2 => by omega
        bs2_e := fun k hk1 hk2 => by omega }
    exact ⟨B₀, rfl⟩
  obtain ⟨B₀, hB₀_r⟩ := step2
  have step3 :
      ∀ (k v : ℕ) (Uv : Set (Cn n)) (Bv : BoundarySystem n Uv z p' v),
        n - v ≤ k →
        p' + 1 ≤ v →
        IsOpen Uv → z ∈ Uv → Uv ⊆ U₁ →
        Bv.r1 = r₁ →
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p' → Bv.L j = B₀.L j) →
        ∃ (U₂ : Set (Cn n)) (v' : ℕ) (B : BoundarySystem n U₂ z p' v'),
          p' + 1 ≤ v' ∧ v' - (p' + 1) ≤ n ∧
          IsOpen U₂ ∧ z ∈ U₂ ∧ U₂ ⊆ U₁ ∧
          B.r1 = r₁ ∧
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p' → B.L j = B₀.L j) ∧
          B.IsMaximal := by
    intro k
    induction k with
    | zero =>
      intro v Uv Bv hkv hpv hUv_open hzUv hUvU₁ hBvr hBvL
      have hvn : v = n := by
        have := Bv.hvn
        omega
      refine ⟨Uv, v, Bv, hpv, by omega, hUv_open, hzUv, hUvU₁, hBvr, hBvL, Or.inl hvn⟩
    | succ k ih =>
      intro v Uv Bv hkv hpv hUv_open hzUv hUvU₁ hBvr hBvL
      by_cases hmax : Bv.IsMaximal
      · have hvn := Bv.hvn
        exact ⟨Uv, v, Bv, hpv, by omega, hUv_open, hzUv, hUvU₁, hBvr, hBvL, hmax⟩
      · have hne_n : v ≠ n := fun h => hmax (Or.inl h)
        have hv_lt : v < n := lt_of_le_of_ne Bv.hvn hne_n
        have hc_ne_top : Bv.toBoundaryData.cStar Uv p' v z ≠ ⊤ := fun h => hmax (Or.inr h)
        have hc_lt : Bv.toBoundaryData.cStar Uv p' v z < ⊤ := lt_top_iff_ne_top.mpr hc_ne_top
        obtain ⟨Uw, Bw, hUw_open, hzUw, hUwUv, hBwr, _, hBwL, _⟩ :=
          BoundarySystem.extend Bv hv_lt hc_lt
        refine ih (v + 1) Uw Bw (by omega) (by omega) hUw_open hzUw (hUwUv.trans hUvU₁) ?_ ?_
        · change Bw.r ⟨0, Bw.hn⟩ = r₁
          rw [hBwr]
          exact hBvr
        · intro j hj1 hjp
          have hjv : j.val < v := by omega
          rw [hBwL j hj1 hjv]
          exact hBvL j hj1 hjp
  obtain ⟨U₂, v, B, hv1, hv2, hU₂_open, hzU₂, hU₂U₁, hBr, hBL, hBmax⟩ :=
    step3 (n - (p' + 1)) (p' + 1) U₁ B₀ le_rfl le_rfl hU₁_open hzU₁ Set.Subset.rfl hB₀_r
      (fun _ _ _ => rfl)
  exact ⟨U₁, B₀, hU₁_open, hzU₁, hU₁U, hB₀_r, U₂, v, B, hv1, hv2, hU₂_open, hzU₂, hU₂U₁, hBr,
    hBL, hBmax⟩

end Catlin.C84.W4
