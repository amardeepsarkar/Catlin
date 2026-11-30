import Catlin.C87.W6a.Setting
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Cited.QuantitativeInverse
import Catlin.Cited.CauchyEstimates

set_option autoImplicit false

open scoped Topology
open Catlin

namespace Catlin.C87.W6

private noncomputable def stdPlaneIncl {n q : ℕ} (hq_le : q ≤ n) :
    Cn q →ₗ[ℂ] (Gr.stdPlane hq_le).subspace where
  toFun y :=
    ⟨∑ k : Fin q, y k • (Cn.e ⟨k.val, Nat.lt_of_lt_of_le k.isLt hq_le⟩ : Cn n),
      Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ (y k) (Submodule.subset_span ⟨k, rfl⟩)⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by
    apply Subtype.ext
    simp only [SetLike.val_smul, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.smul_sum, mul_smul]

private theorem stdPlaneIncl_coe_apply {n q : ℕ} (hq_le : q ≤ n) (y : Cn q) (i : Fin n) :
    ((stdPlaneIncl hq_le y : (Gr.stdPlane hq_le).subspace) : Cn n) i =
      if hi : i.val < q then y ⟨i.val, hi⟩ else 0 := by
  change (∑ k : Fin q, y k • (Cn.e ⟨k.val, Nat.lt_of_lt_of_le k.isLt hq_le⟩ : Cn n)) i = _
  have hproj :
      (∑ k : Fin q, y k • (Cn.e ⟨k.val, Nat.lt_of_lt_of_le k.isLt hq_le⟩ : Cn n)) i =
        ∑ k : Fin q, (y k • (Cn.e ⟨k.val, Nat.lt_of_lt_of_le k.isLt hq_le⟩ : Cn n)) i :=
    map_sum (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ) _ _
  rw [hproj]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin q)]
    · simp
    · intro k _ hk
      have hne : i ≠ (⟨k.val, Nat.lt_of_lt_of_le k.isLt hq_le⟩ : Fin n) := by
        intro heq
        apply hk
        ext
        exact (congrArg Fin.val heq).symm
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hne : i ≠ (⟨k.val, Nat.lt_of_lt_of_le k.isLt hq_le⟩ : Fin n) := by
      intro heq
      exact hi (heq ▸ k.isLt)
    simp [hne]

private theorem stdPlaneIncl_bijective {n q : ℕ} (hq_le : q ≤ n) :
    Function.Bijective (stdPlaneIncl hq_le) := by
  constructor
  · intro y₁ y₂ h
    apply Cn.ext
    intro j
    have hi := congrArg
      (fun v : (Gr.stdPlane hq_le).subspace =>
        (v : Cn n) ⟨j.val, Nat.lt_of_lt_of_le j.isLt hq_le⟩) h
    simpa [stdPlaneIncl_coe_apply, j.isLt] using hi
  · intro v
    let S₀ : Submodule ℂ (Cn n) :=
      { carrier := { z : Cn n | ∀ i : Fin n, ¬ i.val < q → z i = 0 }
        zero_mem' := fun _ _ => rfl
        add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
        smul_mem' := fun _ _ ha i hi => by simp [ha i hi] }
    have hle : (Gr.stdPlane hq_le).subspace ≤ S₀ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩ i hi
      have hne : i ≠ (⟨k.val, Nat.lt_of_lt_of_le k.isLt hq_le⟩ : Fin n) := fun heq =>
        hi (heq ▸ k.isLt)
      simp [hne]
    have hv₀ : ∀ i : Fin n, ¬ i.val < q → (v : Cn n) i = 0 := hle v.2
    refine ⟨Cn.mk (fun k : Fin q => (v : Cn n) ⟨k.val, Nat.lt_of_lt_of_le k.isLt hq_le⟩), ?_⟩
    apply Subtype.ext
    apply Cn.ext
    intro i
    rw [stdPlaneIncl_coe_apply]
    split_ifs with hi
    · simp
    · exact (hv₀ i hi).symm

private theorem clmInv_norm_pos_of_bijective {q : ℕ} (hq_pos : 1 ≤ q)
    {B : Cn q →L[ℂ] Cn q} (hB : Function.Bijective B) :
    0 < ‖clmInv B‖ := by
  rw [norm_pos_iff]
  intro h0
  let idx₀ : Fin q := ⟨0, by omega⟩
  have he₀ : (Cn.e idx₀ : Cn q) ≠ 0 := by
    intro h
    have h1 : (Cn.e idx₀ : Cn q) idx₀ = (0 : Cn q) idx₀ :=
      congrArg (fun v : Cn q => v idx₀) h
    simp at h1
  have happ : B (clmInv B (Cn.e idx₀)) = Cn.e idx₀ := apply_clmInv hB (Cn.e idx₀)
  rw [h0, zero_apply, map_zero] at happ
  exact he₀ happ.symm

private noncomputable def sliceAInf {n q : ℕ} (B_inf : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin n) (Fin q) ℂ :=
  Matrix.of fun i j => if h : i.val < q then B_inf ⟨i.val, h⟩ j else 0

private noncomputable def sliceProjForms {n q : ℕ}
    (ωForms : Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ)) (ℓ : Cn n →ₗ[ℂ] ℂ) :
    Cn n →ₗ[ℂ] Cn q :=
  (WithLp.linearEquiv 2 ℂ (Fin q → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun μ : Fin q =>
      if hμ : μ.val < q - 1 then ωForms ⟨μ.val, hμ⟩ else ℓ)

private noncomputable def sliceProjCLM {n q : ℕ}
    (ωForms : Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ)) (ℓ : Cn n →ₗ[ℂ] ℂ) :
    Cn n →L[ℂ] Cn q :=
  (sliceProjForms ωForms ℓ).toContinuousLinearMap

private noncomputable def sliceBProj {n q : ℕ}
    (B_inf : Matrix (Fin q) (Fin q) ℂ)
    (ωForms : Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ)) (ℓ : Cn n →ₗ[ℂ] ℂ) :
    Cn q →L[ℂ] Cn q :=
  (sliceProjCLM ωForms ℓ).comp (matrixToCLM (sliceAInf B_inf))

private theorem sliceProjCLM_apply_omega {n q : ℕ}
    (ωForms : Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ)) (ℓ : Cn n →ₗ[ℂ] ℂ)
    (z : Cn n) (i : Fin (q - 1)) :
    sliceProjCLM ωForms ℓ z ⟨i.val, by omega⟩ = ωForms i z := by
  change sliceProjForms ωForms ℓ z ⟨i.val, by omega⟩ = ωForms i z
  simp [sliceProjForms, i.isLt]

private theorem sliceProjCLM_apply_ell {n q : ℕ} (hq_pos : 1 ≤ q)
    (ωForms : Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ)) (ℓ : Cn n →ₗ[ℂ] ℂ)
    (z : Cn n) :
    sliceProjCLM ωForms ℓ z ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ = ℓ z := by
  change sliceProjForms ωForms ℓ z ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ = ℓ z
  simp [sliceProjForms]

private theorem sliceBProj_bijective {n q : ℕ} (hq_le : q ≤ n)
    {B_inf : Matrix (Fin q) (Fin q) ℂ} (hB_inf : IsUnit B_inf)
    (ωForms : Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ)) (ℓ : Cn n →ₗ[ℂ] ℂ)
    (hproj : Function.Bijective
      ((sliceProjForms ωForms ℓ).domRestrict (Gr.stdPlane hq_le).subspace)) :
    Function.Bijective (sliceBProj B_inf ωForms ℓ) := by
  have hA_eq : ∀ x : Cn q,
      matrixToCLM (sliceAInf B_inf) x =
        (stdPlaneIncl hq_le (matrixToCLM B_inf x) : Cn n) := by
    intro x
    apply Cn.ext
    intro i
    rw [matrixToCLM_apply, stdPlaneIncl_coe_apply]
    split_ifs with hi
    · simp [sliceAInf, hi]
    · simp [sliceAInf, hi]
  have hB_eq : (sliceBProj B_inf ωForms ℓ : Cn q → Cn q) =
      ((sliceProjForms ωForms ℓ).domRestrict (Gr.stdPlane hq_le).subspace) ∘
        (stdPlaneIncl hq_le) ∘ (matrixToCLM B_inf) := by
    funext x
    change sliceProjForms ωForms ℓ (matrixToCLM (sliceAInf B_inf) x) = _
    rw [hA_eq x]
    rfl
  rw [hB_eq]
  exact hproj.comp ((stdPlaneIncl_bijective hq_le).comp
    (Catlin.Standard.Calculus.bijective_and_clmInv_matrixToCLM hB_inf).1)

private theorem slicePhi_hasFDeriv {n q : ℕ} (L : Cn n →L[ℂ] Cn q)
    {g : Cn q → Cn n} {r : ℝ} {w : Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) r)) (hw : g 0 = w) :
    L (g 0 - w) = 0 ∧
    DifferentiableOn ℂ (fun x => L (g x - w)) (Metric.ball (0 : Cn q) r) ∧
    ∀ x ∈ Metric.ball (0 : Cn q) r,
      fderiv ℂ (fun x => L (g x - w)) x = L.comp (fderiv ℂ g x) := by
  have hfd : ∀ x ∈ Metric.ball (0 : Cn q) r,
      HasFDerivAt (fun y => L (g y - w)) (L.comp (fderiv ℂ g x)) x := by
    intro x hx
    have hgx : DifferentiableAt ℂ g x := hg.differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    exact L.hasFDerivAt.comp x (hgx.hasFDerivAt.sub_const w)
  refine ⟨by simp [hw], fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt,
    fun x hx => (hfd x hx).fderiv⟩

private theorem slicePerturb_eventually {n q : ℕ} {C₀ c_S : ℝ} {ρ : ℕ → ℝ}
    {g_hat : ℕ → Cn q → Cn n}
    (L : Cn n →L[ℂ] Cn q) (A : Cn q →L[ℂ] Cn n)
    (hdg_le : ∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k), ‖fderiv ℂ (g_hat k) x‖ ≤ 3 * C₀)
    (heps : Filter.Tendsto
      (fun k => sSup ((fun x => ‖fderiv ℂ (g_hat k) x - A‖) '' Metric.ball (0 : Cn q) (ρ k)))
      Filter.atTop (𝓝 (0 : ℝ)))
    (hc_S : 0 < c_S) :
    ∃ k_S : ℕ, ∀ k : ℕ, k_S ≤ k →
      ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
        ‖L.comp (fderiv ℂ (g_hat k) x) - L.comp A‖ ≤ c_S := by
  have hbdd : ∀ k : ℕ, BddAbove
      ((fun x => ‖fderiv ℂ (g_hat k) x - A‖) '' Metric.ball (0 : Cn q) (ρ k)) := by
    intro k
    refine ⟨3 * C₀ + ‖A‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (norm_sub_le (fderiv ℂ (g_hat k) x) A).trans (add_le_add (hdg_le k x hx) le_rfl)
  have hlim_prod : Filter.Tendsto
      (fun k => ‖L‖ * sSup ((fun x => ‖fderiv ℂ (g_hat k) x - A‖) '' Metric.ball (0 : Cn q) (ρ k)))
      Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using heps.const_mul ‖L‖
  obtain ⟨k_S, hk_S⟩ := Filter.eventually_atTop.mp (hlim_prod.eventually (Iio_mem_nhds hc_S))
  refine ⟨k_S, fun k hk x hx => ?_⟩
  have hsub : L.comp (fderiv ℂ (g_hat k) x) - L.comp A = L.comp (fderiv ℂ (g_hat k) x - A) := by
    ext v
    simp
  rw [hsub]
  exact (ContinuousLinearMap.opNorm_comp_le L (fderiv ℂ (g_hat k) x - A)).trans
    ((mul_le_mul_of_nonneg_left (le_csSup (hbdd k) ⟨x, hx, rfl⟩) (norm_nonneg L)).trans
      (hk_S k hk).le)

private noncomputable def sliceEmbedLast {q : ℕ} (hq_pos : 1 ≤ q) : ℂ →L[ℂ] Cn q :=
  ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Cn.e ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩)

private theorem sliceEmbedLast_norm {q : ℕ} (hq_pos : 1 ≤ q) (t : ℂ) :
    ‖sliceEmbedLast hq_pos t‖ = ‖t‖ := by
  change ‖t • (Cn.e ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ : Cn q)‖ = ‖t‖
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one]

private theorem sliceEmbedLast_apply_lt {q : ℕ} (hq_pos : 1 ≤ q) (t : ℂ) (i : Fin (q - 1)) :
    sliceEmbedLast hq_pos t ⟨i.val, by omega⟩ = 0 := by
  change (t • (Cn.e ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ : Cn q)) ⟨i.val, by omega⟩ = 0
  have hne : (⟨i.val, by omega⟩ : Fin q) ≠ ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ := by
    intro heq
    exact Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
  simp [hne]

private theorem sliceEmbedLast_apply_last {q : ℕ} (hq_pos : 1 ≤ q) (t : ℂ) :
    sliceEmbedLast hq_pos t ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ = t := by
  change (t • (Cn.e ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ : Cn q))
    ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ = t
  simp

private theorem sliceMeanValue {n q : ℕ} {M r : ℝ} {g : Cn q → Cn n} {w : Cn n} {y : Cn q}
    (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) r))
    (hw : g 0 = w)
    (hdg : ∀ x ∈ Metric.ball (0 : Cn q) r, ‖fderiv ℂ g x‖ ≤ M)
    (hy : y ∈ Metric.ball (0 : Cn q) r) :
    ‖g y - w‖ ≤ M * r := by
  have h0 : (0 : Cn q) ∈ Metric.ball (0 : Cn q) r := Metric.mem_ball_self hr
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hdg 0 h0)
  have hmvt : ‖g y - g 0‖ ≤ M * ‖y - 0‖ :=
    (convex_ball (0 : Cn q) r).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ)
      (fun x hx => hg.differentiableAt (Metric.isOpen_ball.mem_nhds hx))
      hdg h0 hy
  have hy_le : ‖y‖ ≤ r := by
    have hlt : dist y 0 < r := Metric.mem_ball.mp hy
    simpa [dist_zero_right] using hlt.le
  rw [← hw]
  rw [sub_zero] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left hy_le hM_nn)

/-- [c87:aux:W6-slice-curve] Holomorphic slice curves `γ_k : Δ_{c_S ρ_k} → B^q(0, ρ_k)` solving `ω(ĝ_k(γ_k(t)) - w_k) = 0` and `ℓ(ĝ_k(γ_k(t)) - w_k) = t` with Cauchy derivative bounds `|γ_k^{(j)}(0)| ≤ C_j ρ_k^{1 - j}`. -/
theorem sliceCurve {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n) {C₀ : ℝ}
    {ρ : ℕ → ℝ} (hρ_pos : ∀ k : ℕ, 0 < ρ k)
    (hρ_lim : Filter.Tendsto ρ Filter.atTop (𝓝 (0 : ℝ)))
    (w : ℕ → Cn n)
    {B_inf : Matrix (Fin q) (Fin q) ℂ} (hB_inf : IsUnit B_inf)
    {g_hat : ℕ → Cn q → Cn n}
    (hholo : ∀ k : ℕ, DifferentiableOn ℂ (g_hat k) (Metric.ball (0 : Cn q) (ρ k)))
    (hzero : ∀ k : ℕ, g_hat k 0 = w k)
    (hdg_le : ∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k), ‖fderiv ℂ (g_hat k) x‖ ≤ 3 * C₀)
    (heps :
      let A_inf : Matrix (Fin n) (Fin q) ℂ :=
        Matrix.of fun i j => if h : i.val < q then B_inf ⟨i.val, h⟩ j else 0
      Filter.Tendsto
        (fun k =>
          sSup ((fun x => ‖fderiv ℂ (g_hat k) x - matrixToCLM A_inf‖) ''
            Metric.ball (0 : Cn q) (ρ k)))
        Filter.atTop (𝓝 (0 : ℝ)))
    (ωForms : Fin (q - 1) → (Cn n →ₗ[ℂ] ℂ)) (ℓ : Cn n →ₗ[ℂ] ℂ)
    (hproj :
      let projForms : Cn n →ₗ[ℂ] Cn q :=
        (WithLp.linearEquiv 2 ℂ (Fin q → ℂ)).symm.toLinearMap.comp
          (LinearMap.pi fun μ : Fin q =>
            if hμ : μ.val < q - 1 then ωForms ⟨μ.val, hμ⟩ else ℓ)
      Function.Bijective (projForms.domRestrict (Gr.stdPlane hq_le).subspace)) :
    ∃ (c_S : ℝ) (k_S : ℕ) (C : ℕ → ℝ),
      0 < c_S ∧
      ∀ k : ℕ, k_S ≤ k →
        ∃ γ : ℂ → Cn q,
          let Γ : ℂ → Cn n := g_hat k ∘ γ
          DifferentiableOn ℂ γ (disc (c_S * ρ k)) ∧
          Set.MapsTo γ (disc (c_S * ρ k)) (Metric.ball (0 : Cn q) (ρ k)) ∧
          γ 0 = 0 ∧
          (∀ t ∈ disc (c_S * ρ k), ∀ i : Fin (q - 1), ωForms i (g_hat k (γ t) - w k) = 0) ∧
          (∀ t ∈ disc (c_S * ρ k), ℓ (g_hat k (γ t) - w k) = t) ∧
          (∀ j : ℕ, 1 ≤ j → ‖iteratedDeriv j γ 0‖ ≤ C j * (ρ k) ^ (1 - (j : ℤ))) ∧
          (∀ t ∈ disc (c_S * ρ k), ‖Γ t - w k‖ ≤ 3 * C₀ * ρ k) := by
  let _ := hρ_lim
  let φ : ℕ → Cn q → Cn q := fun k x => sliceProjCLM ωForms ℓ (g_hat k x - w k)
  -- Step 1: φ_k(0) = 0, dφ_k = Π ∘ dĝ_k on B_{ρ_k}, and B_Π = Π A_∞ is invertible.
  have step1 :
      (∀ k : ℕ, φ k 0 = 0 ∧
        DifferentiableOn ℂ (φ k) (Metric.ball (0 : Cn q) (ρ k)) ∧
        ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
          fderiv ℂ (φ k) x = (sliceProjCLM ωForms ℓ).comp (fderiv ℂ (g_hat k) x)) ∧
      Function.Bijective (sliceBProj B_inf ωForms ℓ) :=
    ⟨fun k => slicePhi_hasFDeriv (sliceProjCLM ωForms ℓ) (hholo k) (hzero k),
      sliceBProj_bijective hq_le hB_inf ωForms ℓ hproj⟩
  have hc_S : 0 < (2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ := by
    have hpos : 0 < ‖clmInv (sliceBProj B_inf ωForms ℓ)‖ :=
      clmInv_norm_pos_of_bijective hq_pos step1.2
    positivity
  -- Step 2: For k ≥ k_S, ‖dφ_k - B_Π‖ ≤ (2 ‖B_Π⁻¹‖)⁻¹ on B_{ρ_k}.
  have step2 :
      ∃ k_S : ℕ, ∀ k : ℕ, k_S ≤ k →
        ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
          ‖fderiv ℂ (φ k) x - sliceBProj B_inf ωForms ℓ‖ ≤
            (2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ := by
    obtain ⟨k_S, hk_S⟩ := slicePerturb_eventually
      (sliceProjCLM ωForms ℓ) (matrixToCLM (sliceAInf B_inf)) hdg_le heps hc_S
    refine ⟨k_S, fun k hk x hx => ?_⟩
    rw [(step1.1 k).2.2 x hx]
    exact hk_S k hk x hx
  obtain ⟨k_S, hk_S⟩ := step2
  -- Step 3: Quantitative inverse on B_{ρ_k} and slice curve γ_k(t) := φ_k⁻¹(0, …, 0, t).
  have step3 :
      ∀ k : ℕ, k_S ≤ k →
        ∃ γ : ℂ → Cn q,
          DifferentiableOn ℂ γ (disc ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ * ρ k)) ∧
          Set.MapsTo γ (disc ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ * ρ k))
            (Metric.ball (0 : Cn q) (ρ k)) ∧
          γ 0 = 0 ∧
          (∀ t ∈ disc ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ * ρ k),
            φ k (γ t) = sliceEmbedLast hq_pos t) := by
    intro k hk
    obtain ⟨_, _, _, _, hψ_diff, _, hψ_maps, _, hψ_left, hψ_right, _⟩ :=
      Catlin.Cited.quantitativeInverse_bijective step1.2 (step1.1 k).2.1 (hk_S k hk)
    have hembed_maps : Set.MapsTo (sliceEmbedLast hq_pos)
        (disc ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ * ρ k))
        (Metric.ball (φ k 0) (ρ k / (2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖))) := by
      intro t ht
      rw [(step1.1 k).1, Metric.mem_ball, dist_zero_right, sliceEmbedLast_norm hq_pos t,
        div_eq_inv_mul]
      simpa [disc, Metric.mem_ball, dist_zero_right] using ht
    refine ⟨Function.invFunOn (φ k) (Metric.ball (0 : Cn q) (ρ k)) ∘ sliceEmbedLast hq_pos,
      hψ_diff.comp (sliceEmbedLast hq_pos).differentiable.differentiableOn hembed_maps,
      hψ_maps.comp hembed_maps, ?_, fun t ht => hψ_right _ (hembed_maps ht)⟩
    change Function.invFunOn (φ k) (Metric.ball (0 : Cn q) (ρ k)) (sliceEmbedLast hq_pos 0) = 0
    rw [map_zero]
    have hleft0 := hψ_left 0 (Metric.mem_ball_self (hρ_pos k))
    rwa [(step1.1 k).1] at hleft0
  -- Step 4: Slicing identities, Cauchy jet bounds, and mean-value bound for Γ_k := ĝ_k ∘ γ_k.
  have step4 :
      ∀ k : ℕ, k_S ≤ k →
        ∃ γ : ℂ → Cn q,
          let Γ : ℂ → Cn n := g_hat k ∘ γ
          DifferentiableOn ℂ γ (disc ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ * ρ k)) ∧
          Set.MapsTo γ (disc ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ * ρ k))
            (Metric.ball (0 : Cn q) (ρ k)) ∧
          γ 0 = 0 ∧
          (∀ t ∈ disc ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ * ρ k),
            ∀ i : Fin (q - 1), ωForms i (g_hat k (γ t) - w k) = 0) ∧
          (∀ t ∈ disc ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ * ρ k),
            ℓ (g_hat k (γ t) - w k) = t) ∧
          (∀ j : ℕ, 1 ≤ j →
            ‖iteratedDeriv j γ 0‖ ≤
              ((j.factorial : ℝ) *
                ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹) ^ (-(j : ℤ))) *
                (ρ k) ^ (1 - (j : ℤ))) ∧
          (∀ t ∈ disc ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹ * ρ k),
            ‖Γ t - w k‖ ≤ 3 * C₀ * ρ k) := by
    intro k hk
    obtain ⟨γ, hγ_diff, hγ_maps, hγ_zero, hφγ⟩ := step3 k hk
    refine ⟨γ, hγ_diff, hγ_maps, hγ_zero, ?_, ?_, ?_, ?_⟩
    · intro t ht i
      have hcoord : φ k (γ t) ⟨i.val, by omega⟩ = sliceEmbedLast hq_pos t ⟨i.val, by omega⟩ :=
        congrArg (fun v : Cn q => v ⟨i.val, by omega⟩) (hφγ t ht)
      exact (sliceProjCLM_apply_omega ωForms ℓ (g_hat k (γ t) - w k) i).symm.trans
        (hcoord.trans (sliceEmbedLast_apply_lt hq_pos t i))
    · intro t ht
      have hcoord :
          φ k (γ t) ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ =
            sliceEmbedLast hq_pos t ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ :=
        congrArg (fun v : Cn q => v ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩) (hφγ t ht)
      exact (sliceProjCLM_apply_ell hq_pos ωForms ℓ (g_hat k (γ t) - w k)).symm.trans
        (hcoord.trans (sliceEmbedLast_apply_last hq_pos t))
    · intro j _
      exact Catlin.Cited.cauchyEstimates_slice_mapsTo hc_S (hρ_pos k) hγ_diff hγ_maps j
    · intro t ht
      exact sliceMeanValue (hρ_pos k) (hholo k) (hzero k) (hdg_le k) (hγ_maps ht)
  exact ⟨(2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹, k_S,
    fun j => (j.factorial : ℝ) * ((2 * ‖clmInv (sliceBProj B_inf ωForms ℓ)‖)⁻¹) ^ (-(j : ℤ)),
    hc_S, step4⟩

end Catlin.C87.W6
