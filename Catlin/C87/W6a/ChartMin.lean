import Catlin.C87.W6a.SliceContact
import Catlin.C87.W6a.Reparam
import Catlin.C87.W6d.Thm37Setting
import Catlin.Cited.AnalyticZeroSets
import Catlin.Cited.FaaDiBruno

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87.W6

section ChartMinHelpers

open scoped ContDiff ComplexConjugate Topology

private noncomputable def cCoeff {n q : ℕ} {V : SetGerm0 n} (C : Prop31Chart n q V)
    (f : Cn n → ℂ) (k : Fin C.P) (u w : ℕ) (a : Cn (Nq n q)) : ℂ :=
  (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun ζ : ℂ => f (C.γ k (ζ, a)))) (0 : ℂ)

private noncomputable def proj0CLM : Cn 1 →L[ℂ] ℂ :=
  EuclideanSpace.proj (0 : Fin 1)

private noncomputable def lift0CLM : ℂ →L[ℂ] Cn 1 :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e (0 : Fin 1))

@[simp] private theorem proj0CLM_apply (z : Cn 1) : proj0CLM z = z 0 := rfl

@[simp] private theorem lift0CLM_apply_zero (ζ : ℂ) : (lift0CLM ζ) 0 = ζ := by
  simp [lift0CLM]

@[simp] private theorem lift0CLM_proj0 (z : Cn 1) : lift0CLM (z 0) = z := by
  apply Cn.ext
  intro i
  fin_cases i
  simp

private theorem fderiv_comp_proj0 (h : ℂ → ℂ) (z v : Cn 1) :
    fderiv ℝ (fun y : Cn 1 => h (y 0)) z v = fderiv ℝ h (z 0) (v 0) := by
  let pR : Cn 1 →L[ℝ] ℂ := proj0CLM.restrictScalars ℝ
  let lR : ℂ →L[ℝ] Cn 1 := lift0CLM.restrictScalars ℝ
  by_cases hd : DifferentiableAt ℝ h (z 0)
  · have hfd : HasFDerivAt (fun y : Cn 1 => h (y 0)) ((fderiv ℝ h (z 0)).comp pR) z :=
      hd.hasFDerivAt.comp z pR.hasFDerivAt
    rw [hfd.fderiv]
    rfl
  · have hnd : ¬ DifferentiableAt ℝ (fun y : Cn 1 => h (y 0)) z := by
      intro hdz
      have hcomp : (fun y : Cn 1 => h (y 0)) ∘ (fun ζ : ℂ => lR ζ) = h := by
        funext ζ
        simp [lR]
      have hlat : DifferentiableAt ℝ (fun y : Cn 1 => h (y 0)) (lR (z 0)) := by
        simpa [lR] using hdz
      have hdh : DifferentiableAt ℝ ((fun y : Cn 1 => h (y 0)) ∘ fun ζ : ℂ => lR ζ) (z 0) :=
        hlat.comp (z 0) lR.differentiableAt
      rw [hcomp] at hdh
      exact hd hdh
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
    simp

private theorem dzDir_e0_comp_proj0 (h : ℂ → ℂ) (z : Cn 1) :
    dzDir (Cn.e (0 : Fin 1)) (fun y : Cn 1 => h (y 0)) z = dzDir (1 : ℂ) h (z 0) := by
  have h1 : (Cn.e (0 : Fin 1) : Cn 1) 0 = (1 : ℂ) := by simp
  have h2 : (Complex.I • (Cn.e (0 : Fin 1) : Cn 1)) 0 = Complex.I • (1 : ℂ) := by simp
  simp only [dzDir, fderiv_comp_proj0, h1, h2]

private theorem dzbarDir_e0_comp_proj0 (h : ℂ → ℂ) (z : Cn 1) :
    dzbarDir (Cn.e (0 : Fin 1)) (fun y : Cn 1 => h (y 0)) z = dzbarDir (1 : ℂ) h (z 0) := by
  have h1 : (Cn.e (0 : Fin 1) : Cn 1) 0 = (1 : ℂ) := by simp
  have h2 : (Complex.I • (Cn.e (0 : Fin 1) : Cn 1)) 0 = Complex.I • (1 : ℂ) := by simp
  simp only [dzbarDir, fderiv_comp_proj0, h1, h2]

private theorem iterate_dzbarDir_e0_comp_proj0 (h : ℂ → ℂ) (w : ℕ) :
    (dzbarDir (Cn.e (0 : Fin 1)))^[w] (fun y : Cn 1 => h (y 0)) =
      fun y : Cn 1 => (dzbarDir (1 : ℂ))^[w] h (y 0) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    funext z
    dsimp only
    rw [Function.iterate_succ_apply', ih, dzbarDir_e0_comp_proj0, Function.iterate_succ_apply']

private theorem iterate_dzDir_e0_comp_proj0 (h : ℂ → ℂ) (u : ℕ) :
    (dzDir (Cn.e (0 : Fin 1)))^[u] (fun y : Cn 1 => h (y 0)) =
      fun y : Cn 1 => (dzDir (1 : ℂ))^[u] h (y 0) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    funext z
    dsimp only
    rw [Function.iterate_succ_apply', ih, dzDir_e0_comp_proj0, Function.iterate_succ_apply']

private theorem wirt_cn1_eq (h : ℂ → ℂ) (u w : ℕ) :
    wirt (fun _ : Fin 1 => u) (fun _ : Fin 1 => w) (fun y : Cn 1 => h (y 0)) (0 : Cn 1) =
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] h) (0 : ℂ) := by
  have hfin1 : List.finRange 1 = [(0 : Fin 1)] := rfl
  unfold wirt wirtDir
  rw [hfin1]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [iterate_dzbarDir_e0_comp_proj0, iterate_dzDir_e0_comp_proj0]
  simp

private theorem dzDir_eventuallyEq_1d {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) (v : ℂ) :
    dzDir v f =ᶠ[𝓝 x₀] dzDir v g := by
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V, hVU, hVo, hx₀V⟩ := mem_nhds_iff.mp hU_nhds
  refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx => ?_
  have hx_eq : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (hVo.mem_nhds hx) fun y hy => hU_eq y (hVU hy)
  simp only [dzDir, hx_eq.fderiv_eq]

private theorem iterate_dzDir_one_eq_iteratedDeriv_on {U : Set ℂ} (hU : IsOpen U) :
    ∀ (m : ℕ) {g : ℂ → ℂ}, DifferentiableOn ℂ g U →
      Set.EqOn ((dzDir (1 : ℂ))^[m] g) (iteratedDeriv m g) U ∧
      DifferentiableOn ℂ (iteratedDeriv m g) U
  | 0, g, hg => ⟨fun _ _ => by simp [iteratedDeriv_zero], by simpa [iteratedDeriv_zero] using hg⟩
  | m + 1, g, hg => by
    obtain ⟨heq, hdm⟩ := iterate_dzDir_one_eq_iteratedDeriv_on hU m hg
    have hdm' : DifferentiableOn ℂ (iteratedDeriv (m + 1) g) U := by
      rw [iteratedDeriv_succ]
      exact (hdm.analyticOnNhd hU).deriv.differentiableOn
    refine ⟨fun z hz => ?_, hdm'⟩
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    have hnhd : (dzDir (1 : ℂ))^[m] g =ᶠ[𝓝 z] iteratedDeriv m g :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => heq hw
    rw [(dzDir_eventuallyEq_1d hnhd 1).self_of_nhds]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv m g) z := hdm.differentiableAt (hU.mem_nhds hz)
    rw [dzDir_of_differentiableAt_complex hdiff, hdiff.hasDerivAt.hasFDerivAt.fderiv]
    simp

private theorem wirt_cn1_holo_eq_iteratedDeriv {δ : ℝ} (hδ : 0 < δ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (disc δ)) (μ : Fin 1 → ℕ) :
    wirt μ 0 (fun y : Cn 1 => g (y 0)) (0 : Cn 1) = iteratedDeriv (μ 0) g 0 := by
  have hμ : μ = fun _ : Fin 1 => μ 0 := by
    ext i
    fin_cases i
    rfl
  rw [hμ]
  change wirt (fun _ : Fin 1 => μ 0) (fun _ : Fin 1 => 0) (fun y : Cn 1 => g (y 0)) (0 : Cn 1) = _
  rw [wirt_cn1_eq g (μ 0) 0]
  simp only [Function.iterate_zero_apply]
  exact (iterate_dzDir_one_eq_iteratedDeriv_on (isOpen_disc δ) (μ 0) hg).1
    (zero_mem_disc.mpr hδ)

private theorem prodK_cn1_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {γ : ℂ → Cn n}
    (hγ : DifferentiableOn ℂ γ (disc δ)) (L : List ((Fin 1 → ℕ) × Fin n)) :
    Catlin.Standard.Holomorphic.prodK (fun y : Cn 1 => γ (y 0)) L 0 =
      (L.map fun b => iteratedDeriv (b.1 0) (fun ζ : ℂ => γ ζ b.2) 0).prod := by
  induction L with
  | nil => simp
  | cons b tail ih =>
    rw [Catlin.Standard.Holomorphic.prodK_cons, List.map_cons, List.prod_cons, ih]
    congr 1
    have hb : DifferentiableOn ℂ (fun ζ : ℂ => γ ζ b.2) (disc δ) :=
      (EuclideanSpace.proj (𝕜 := ℂ) b.2).differentiable.comp_differentiableOn hγ
    exact wirt_cn1_holo_eq_iteratedDeriv hδ hb b.1

private theorem cCoeff_eq_faaDiBruno {n q : ℕ} {V : SetGerm0 n} (C : Prop31Chart n q V)
    {f : Cn n → ℂ} {U : Set (Cn n)} (hUo : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    (hfU : ContDiffOn ℝ ∞ f U) (k : Fin C.P) (u w : ℕ)
    {a : Cn (Nq n q)} (ha : a ∈ Metric.ball C.a₀ C.σ) :
    cCoeff C f k u w a =
      ∑ t ∈ Catlin.Cited.faaTerms 1 n (fun _ => u) (fun _ => w),
        (t.coeff : ℂ) * wirt t.α t.β f 0 *
          (t.holBlocks.map fun b =>
            iteratedDeriv (b.1 0) (fun ζ : ℂ => C.γ k (ζ, a) b.2) 0).prod *
          conj ((t.antiBlocks.map fun c =>
            iteratedDeriv (c.1 0) (fun ζ : ℂ => C.γ k (ζ, a) c.2) 0).prod) := by
  let γ_a : ℂ → Cn n := fun ζ => C.γ k (ζ, a)
  let K_a : Cn 1 → Cn n := fun y => γ_a (y 0)
  have hγ_diff : DifferentiableOn ℂ γ_a (disc (C.ϱ k)) := C.holo_γ_slice ha k
  let W_a : Set ℂ := disc (C.ϱ k) ∩ γ_a ⁻¹' U
  have hW_a : IsOpen W_a := by
    rw [isOpen_iff_mem_nhds]
    intro ζ ⟨hζ1, hζ2⟩
    have hcont : ContinuousAt γ_a ζ :=
      hγ_diff.continuousOn.continuousAt ((isOpen_disc (C.ϱ k)).mem_nhds hζ1)
    exact Filter.inter_mem ((isOpen_disc (C.ϱ k)).mem_nhds hζ1)
      (hcont.preimage_mem_nhds (hUo.mem_nhds hζ2))
  let V_a : Set (Cn 1) := proj0CLM ⁻¹' W_a
  have hV_a : IsOpen V_a := hW_a.preimage proj0CLM.continuous
  have h0V_a : (0 : Cn 1) ∈ V_a := by
    refine ⟨zero_mem_disc.mpr (C.hϱ k), ?_⟩
    simp [γ_a, C.γ_zero a ha k, h0U]
  have hK_a : DifferentiableOn ℂ K_a V_a :=
    hγ_diff.comp proj0CLM.differentiable.differentiableOn fun _ hy => hy.1
  have hMaps : Set.MapsTo K_a V_a U := fun _ hy => hy.2
  have hK_a0 : K_a 0 = 0 := by
    simpa [K_a, γ_a] using C.γ_zero a ha k
  have hfdb := Catlin.Cited.faaDiBruno_at_zero (N := u + w) hV_a hUo hK_a hMaps hK_a0 h0V_a
    (hfU.of_le (by simp)) (α₀ := fun _ : Fin 1 => u) (β₀ := fun _ : Fin 1 => w)
    (by simp [midxAbs])
  change (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun ζ : ℂ => f (γ_a ζ))) (0 : ℂ) = _
  rw [← wirt_cn1_eq (fun ζ => f (γ_a ζ)) u w]
  change wirt (fun _ : Fin 1 => u) (fun _ : Fin 1 => w) (f ∘ K_a) (0 : Cn 1) = _
  rw [hfdb]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (t.coeff : ℂ) * wirt t.α t.β f 0 *
      Catlin.Standard.Holomorphic.prodK K_a t.holBlocks 0 *
      Catlin.Standard.Holomorphic.antiProdK K_a t.antiBlocks 0 = _
  rw [Catlin.Standard.Holomorphic.antiProdK_eq_conj_prodK]
  rw [prodK_cn1_eq (C.hϱ k) hγ_diff t.holBlocks, prodK_cn1_eq (C.hϱ k) hγ_diff t.antiBlocks]

private theorem cCoeff_holo_eq {n q : ℕ} {V : SetGerm0 n} (C : Prop31Chart n q V)
    {f : Cn n → ℂ} {U : Set (Cn n)} (hUo : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    (hfU : DifferentiableOn ℂ f U) (k : Fin C.P) (u : ℕ)
    {a : Cn (Nq n q)} (ha : a ∈ Metric.ball C.a₀ C.σ) :
    cCoeff C f k u 0 a =
      ∑ t ∈ Catlin.Cited.faaTerms 1 n (fun _ => u) 0,
        (t.coeff : ℂ) * wirt t.α 0 f 0 *
          (t.holBlocks.map fun b =>
            iteratedDeriv (b.1 0) (fun ζ : ℂ => C.γ k (ζ, a) b.2) 0).prod := by
  let γ_a : ℂ → Cn n := fun ζ => C.γ k (ζ, a)
  let K_a : Cn 1 → Cn n := fun y => γ_a (y 0)
  have hγ_diff : DifferentiableOn ℂ γ_a (disc (C.ϱ k)) := C.holo_γ_slice ha k
  let W_a : Set ℂ := disc (C.ϱ k) ∩ γ_a ⁻¹' U
  have hW_a : IsOpen W_a := by
    rw [isOpen_iff_mem_nhds]
    intro ζ ⟨hζ1, hζ2⟩
    have hcont : ContinuousAt γ_a ζ :=
      hγ_diff.continuousOn.continuousAt ((isOpen_disc (C.ϱ k)).mem_nhds hζ1)
    exact Filter.inter_mem ((isOpen_disc (C.ϱ k)).mem_nhds hζ1)
      (hcont.preimage_mem_nhds (hUo.mem_nhds hζ2))
  let V_a : Set (Cn 1) := proj0CLM ⁻¹' W_a
  have hV_a : IsOpen V_a := hW_a.preimage proj0CLM.continuous
  have h0V_a : (0 : Cn 1) ∈ V_a := by
    refine ⟨zero_mem_disc.mpr (C.hϱ k), ?_⟩
    simp [γ_a, C.γ_zero a ha k, h0U]
  have hK_a : DifferentiableOn ℂ K_a V_a :=
    hγ_diff.comp proj0CLM.differentiable.differentiableOn fun _ hy => hy.1
  have hMaps : Set.MapsTo K_a V_a U := fun _ hy => hy.2
  have hK_a0 : K_a 0 = 0 := by
    simp [K_a, γ_a, C.γ_zero a ha k]
  have hfdb := Catlin.Cited.faaDiBruno_holomorphic hV_a hUo hK_a hMaps hfU
    (fun _ : Fin 1 => u) h0V_a
  change (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[0] (fun ζ : ℂ => f (γ_a ζ))) (0 : ℂ) = _
  rw [← wirt_cn1_eq (fun ζ => f (γ_a ζ)) u 0]
  change wirt (fun _ : Fin 1 => u) (fun _ : Fin 1 => 0) (f ∘ K_a) (0 : Cn 1) = _
  change wirt (fun _ : Fin 1 => u) 0 (f ∘ K_a) (0 : Cn 1) = _ at hfdb
  have h0eq : (fun _ : Fin 1 => (0 : ℕ)) = (0 : Fin 1 → ℕ) := rfl
  rw [h0eq, hfdb, hK_a0]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (t.coeff : ℂ) * wirt t.α 0 f 0 *
      Catlin.Standard.Holomorphic.prodK K_a t.holBlocks 0 = _
  rw [prodK_cn1_eq (C.hϱ k) hγ_diff t.holBlocks]

private theorem cCoeff_holo_eq_zero_of_pos {n q : ℕ} {V : SetGerm0 n} (C : Prop31Chart n q V)
    {f : Cn n → ℂ} {U : Set (Cn n)} (hUo : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    (hfU : DifferentiableOn ℂ f U) (k : Fin C.P) (u : ℕ) {w : ℕ} (hw : w ≠ 0)
    {a : Cn (Nq n q)} (ha : a ∈ Metric.ball C.a₀ C.σ) :
    cCoeff C f k u w a = 0 := by
  let γ_a : ℂ → Cn n := fun ζ => C.γ k (ζ, a)
  let K_a : Cn 1 → Cn n := fun y => γ_a (y 0)
  have hγ_diff : DifferentiableOn ℂ γ_a (disc (C.ϱ k)) := C.holo_γ_slice ha k
  let W_a : Set ℂ := disc (C.ϱ k) ∩ γ_a ⁻¹' U
  have hW_a : IsOpen W_a := by
    rw [isOpen_iff_mem_nhds]
    intro ζ ⟨hζ1, hζ2⟩
    have hcont : ContinuousAt γ_a ζ :=
      hγ_diff.continuousOn.continuousAt ((isOpen_disc (C.ϱ k)).mem_nhds hζ1)
    exact Filter.inter_mem ((isOpen_disc (C.ϱ k)).mem_nhds hζ1)
      (hcont.preimage_mem_nhds (hUo.mem_nhds hζ2))
  let V_a : Set (Cn 1) := proj0CLM ⁻¹' W_a
  have hV_a : IsOpen V_a := hW_a.preimage proj0CLM.continuous
  have h0V_a : (0 : Cn 1) ∈ V_a := by
    refine ⟨zero_mem_disc.mpr (C.hϱ k), ?_⟩
    simp [γ_a, C.γ_zero a ha k, h0U]
  have hK_a : DifferentiableOn ℂ K_a V_a :=
    hγ_diff.comp proj0CLM.differentiable.differentiableOn fun _ hy => hy.1
  have hMaps : Set.MapsTo K_a V_a U := fun _ hy => hy.2
  have hβ : (fun _ : Fin 1 => w) ≠ 0 := fun h0 => hw (congrFun h0 0)
  have hfdb := Catlin.Cited.faaDiBruno_holomorphic_zero hV_a hUo hK_a hMaps hfU
    (fun _ : Fin 1 => u) hβ h0V_a
  change (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun ζ : ℂ => f (γ_a ζ))) (0 : ℂ) = 0
  rw [← wirt_cn1_eq (fun ζ => f (γ_a ζ)) u w]
  exact hfdb

private theorem differentiableOn_gamma_deriv {n q : ℕ} {V : SetGerm0 n} (C : Prop31Chart n q V)
    (k : Fin C.P) (m : ℕ) (r : Fin n) :
    DifferentiableOn ℂ
      (fun a : Cn (Nq n q) => iteratedDeriv m (fun ζ : ℂ => C.γ k (ζ, a) r) 0)
      (Metric.ball C.a₀ C.σ) := by
  have hF : DifferentiableOn ℂ (fun p : ℂ × Cn (Nq n q) => C.γ k p r)
      (disc (C.ϱ k) ×ˢ Metric.ball C.a₀ C.σ) :=
    (EuclideanSpace.proj (𝕜 := ℂ) r).differentiable.comp_differentiableOn (C.holo_γ k)
  exact Catlin.Cited.analyticZeroSets_iteratedDeriv_param (isOpen_disc (C.ϱ k))
    Metric.isOpen_ball hF (zero_mem_disc.mpr (C.hϱ k)) m

private theorem differentiableOn_list_prod_gamma {n q : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n q V) (k : Fin C.P) (L : List ((Fin 1 → ℕ) × Fin n)) :
    DifferentiableOn ℂ
      (fun a : Cn (Nq n q) =>
        (L.map fun b => iteratedDeriv (b.1 0) (fun ζ : ℂ => C.γ k (ζ, a) b.2) 0).prod)
      (Metric.ball C.a₀ C.σ) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact differentiableOn_const (1 : ℂ)
  | cons b tail ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (differentiableOn_gamma_deriv C k (b.1 0) b.2).mul ih

private theorem differentiableOn_finset_sum_complex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (F : ι → E → ℂ) {D : Set E}
    (hF : ∀ t ∈ s, DifferentiableOn ℂ (F t) D) :
    DifferentiableOn ℂ (fun a => ∑ t ∈ s, F t a) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert t s ht ih =>
    have hsum : (fun a => ∑ x ∈ insert t s, F x a) = fun a => F t a + ∑ x ∈ s, F x a := by
      funext a; exact Finset.sum_insert ht
    rw [hsum]
    exact (hF t (Finset.mem_insert_self t s)).add
      (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))

private theorem analyticOnNhd_finset_sum_complex_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (F : ι → E → ℂ) {D : Set E}
    (hF : ∀ t ∈ s, AnalyticOnNhd ℝ (F t) D) :
    AnalyticOnNhd ℝ (fun a => ∑ t ∈ s, F t a) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | insert t s ht ih =>
    have hsum : (fun a => ∑ x ∈ insert t s, F x a) = fun a => F t a + ∑ x ∈ s, F x a := by
      funext a; exact Finset.sum_insert ht
    rw [hsum]
    exact (hF t (Finset.mem_insert_self t s)).add
      (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))

private theorem analyticOnNhd_finset_sum_real_val {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (F : ι → E → ℝ) {D : Set E}
    (hF : ∀ t ∈ s, AnalyticOnNhd ℝ (F t) D) :
    AnalyticOnNhd ℝ (fun a => ∑ t ∈ s, F t a) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | insert t s ht ih =>
    have hsum : (fun a => ∑ x ∈ insert t s, F x a) = fun a => F t a + ∑ x ∈ s, F x a := by
      funext a; exact Finset.sum_insert ht
    rw [hsum]
    exact (hF t (Finset.mem_insert_self t s)).add
      (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))

private theorem exists_cCoeff_ne_zero_of_chartBranchMin_eq_coe {n q : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n q V) (f : Cn n → ℂ) (k : Fin C.P) {m : ℕ}
    (hm : chartBranchMin C f k = (m : ℕ∞)) :
    ∃ u w : ℕ, u + w = m ∧ ∃ a ∈ Metric.ball C.a₀ C.σ, cCoeff C f k u w a ≠ 0 := by
  let S : Set ℕ∞ := {d : ℕ∞ | ∃ u w : ℕ,
    (∃ a ∈ Metric.ball C.a₀ C.σ, cCoeff C f k u w a ≠ 0) ∧ d = ((u + w : ℕ) : ℕ∞)}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hinf : chartBranchMin C f k = ⊤ := by
      change sInf S = ⊤
      rw [hemp, sInf_empty]
    rw [hinf] at hm
    exact ENat.natCast_ne_top m hm.symm
  have hmem : (m : ℕ∞) ∈ S := by
    rw [← hm]
    exact csInf_mem hS_ne
  obtain ⟨u, w, ha, hmuw⟩ := hmem
  exact ⟨u, w, by exact_mod_cast hmuw.symm, ha⟩

private theorem cCoeff_eq_zero_of_lt_chartBranchMin {n q : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n q V) (f : Cn n → ℂ) (k : Fin C.P) {u w : ℕ}
    (hlt : ((u + w : ℕ) : ℕ∞) < chartBranchMin C f k)
    {a : Cn (Nq n q)} (ha : a ∈ Metric.ball C.a₀ C.σ) :
    cCoeff C f k u w a = 0 := by
  by_contra hne
  have hle : chartBranchMin C f k ≤ ((u + w : ℕ) : ℕ∞) :=
    sInf_le ⟨u, w, ⟨a, ha, hne⟩, rfl⟩
  exact not_lt_of_ge hle hlt

private theorem lt_ord_iff_sum_norm_sq_eq_zero {n q : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n q V) (f : Cn n → ℂ) (k : Fin C.P) {m : ℕ}
    (hm : chartBranchMin C f k = (m : ℕ∞))
    {a : Cn (Nq n q)} (ha : a ∈ Metric.ball C.a₀ C.σ) :
    chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a))) ↔
      (∑ i ∈ Finset.range (m + 1), ‖cCoeff C f k i (m - i) a‖ ^ 2) = 0 := by
  have hlt_iff :
      chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a))) ↔
        ∀ u w : ℕ, u + w < m + 1 → cCoeff C f k u w a = 0 := by
    rw [hm, ord_complex_eq]
    have h_iff : ((m : ℕ∞) < ordScalar (fun ζ : ℂ => f (C.γ k (ζ, a)))) ↔
        ((m + 1 : ℕ) : ℕ∞) ≤ ordScalar (fun ζ : ℂ => f (C.γ k (ζ, a))) := by
      cases ordScalar (fun ζ : ℂ => f (C.γ k (ζ, a))) with
      | top => simp
      | coe d =>
        simp only [Nat.cast_lt, Nat.cast_le]
        omega
    rw [h_iff, le_ordScalar_iff]
    rfl
  rw [hlt_iff]
  constructor
  · intro h
    refine Finset.sum_eq_zero fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hci : cCoeff C f k i (m - i) a = 0 := h i (m - i) (by omega)
    simp [hci]
  · intro hsum u w huw
    have hterm : ∀ i ∈ Finset.range (m + 1), ‖cCoeff C f k i (m - i) a‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp huw) with hlt | heq
    · refine cCoeff_eq_zero_of_lt_chartBranchMin C f k ?_ ha
      rw [hm]
      exact_mod_cast hlt
    · have hu_mem : u ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hw_eq : w = m - u := by omega
      have hsq : ‖cCoeff C f k u (m - u) a‖ ^ 2 = 0 := hterm u hu_mem
      have hnorm : ‖cCoeff C f k u (m - u) a‖ = 0 := sq_eq_zero_iff.mp hsq
      rw [hw_eq]
      exact norm_eq_zero.mp hnorm

private theorem sliceContact_eq_iSup_branch {n q : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n q V) {f : Cn n → ℂ} (hf : SmoothNear f 0)
    {a : Cn (Nq n q)} (ha : a ∈ Metric.ball C.a₀ C.σ) :
    sliceContact f V (planeChart C.hm_pos a) =
      ⨆ k : Fin C.P, ((ord (fun ζ : ℂ => f (C.γ k (ζ, a))) : ℕ∞) : ℝ≥0∞) / (C.e k : ℝ≥0∞) := by
  have hadm := C.admissible_slice a ha
  rw [sliceContact_of_admissible f hadm, C.irredComponents_eq a ha]
  have hrange :
      (⨆ C_comp ∈ Set.range (fun j : Fin C.P =>
          SetGerm.ofSet ((fun ζ : ℂ => C.γ j (ζ, a)) '' disc (C.ϱ j))),
        componentContact f C_comp) =
      ⨆ k : Fin C.P, componentContact f (C.branchGerm k a) := by
    apply le_antisymm
    · refine iSup₂_le fun C_comp hC => ?_
      obtain ⟨k, rfl⟩ := hC
      exact le_iSup (fun k : Fin C.P => componentContact f (C.branchGerm k a)) k
    · refine iSup_le fun k => ?_
      exact le_iSup₂ (f := fun (C_comp : SetGerm0 n)
          (_ : C_comp ∈ Set.range (fun j : Fin C.P =>
            SetGerm.ofSet ((fun ζ : ℂ => C.γ j (ζ, a)) '' disc (C.ϱ j)))) =>
          componentContact f C_comp)
        (C.branchGerm k a) (Set.mem_range_self k)
  rw [hrange]
  refine iSup_congr fun k => ?_
  have hmem : C.branchGerm k a ∈
      (V ⊓ SetGerm.ofSet (planeChart C.hm_pos a : Set (Cn n))).irredComponents := by
    rw [C.irredComponents_eq a ha]
    exact Set.mem_range_self k
  have hirred : (C.branchGerm k a).IsIrreducibleAnalyticGerm := hmem.1
  have hdim : (C.branchGerm k a).dimWithBot = (1 : WithBot ℕ) := hadm.2.2 _ hmem
  have hparam : IsBranchParam (C.branchGerm k a) (fun ζ : ℂ => C.γ k (ζ, a)) :=
    C.isBranchParam_γ ha k
  have hconst : ∀ γ : ℂ → Cn n, IsBranchParam (C.branchGerm k a) γ →
      branchContactRatio f γ = branchContactRatio f (fun ζ : ℂ => C.γ k (ζ, a)) :=
    fun γ hγ => reparam hirred hdim hγ hparam hf
  rw [componentContact_eq_of_const hparam hconst]
  unfold branchContactRatio
  rw [C.ord_γ_eq ha k]
  norm_cast

end ChartMinHelpers

/-- [c87:aux:W6-chart-min] On a Proposition 3.1 chart, each branch vanishing order is generically its minimum `m_k(f)` outside a closed nowhere-dense subset `Y_k`. -/
theorem chartMin {n q : ℕ} {V : SetGerm0 n} (C : Prop31Chart n q V)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) :
    let B_chart : Set (Cn (Nq n q)) := Metric.ball C.a₀ C.σ
    let Y : Fin C.P → Set (Cn (Nq n q)) := fun k =>
      {a ∈ B_chart | chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a)))}
    let Y_sub : Fin C.P → Set B_chart := fun k =>
      {x : B_chart | chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, x.1)))}
    let O : Set (Cn (Nq n q)) := B_chart \ ⋃ k : Fin C.P, Y k
    let c_chart : ℝ≥0∞ :=
      ⨆ k : Fin C.P, ((chartBranchMin C f k : ℕ∞) : ℝ≥0∞) / (C.e k : ℝ≥0∞)
    (∀ k : Fin C.P, ∀ a ∈ B_chart,
      chartBranchMin C f k ≤ ord (fun ζ : ℂ => f (C.γ k (ζ, a)))) ∧
    (∀ k : Fin C.P, IsClosed (Y_sub k) ∧ IsNowhereDense (Y_sub k)) ∧
    ((∀ a ∈ B_chart, c_chart ≤ sliceContact f V (planeChart C.hm_pos a)) ∧
      IsOpen O ∧ B_chart ⊆ closure O ∧
      ∀ a ∈ O, sliceContact f V (planeChart C.hm_pos a) = c_chart) ∧
    ((∃ U : Set (Cn n), IsOpen U ∧ (0 : Cn n) ∈ U ∧ DifferentiableOn ℂ f U) →
      ∀ k : Fin C.P,
        ∃ g : Cn (Nq n q) → ℂ,
          DifferentiableOn ℂ g B_chart ∧
          (∃ a ∈ B_chart, g a ≠ 0) ∧
          Y k ⊆ {a ∈ B_chart | g a = 0}) := by
  dsimp only
  have hstep1 : ∀ (k : Fin C.P) (u w : ℕ),
      AnalyticOnNhd ℝ (cCoeff C f k u w) (Metric.ball C.a₀ C.σ) := by
    intro k u w
    obtain ⟨U, hUo, h0U, hfU⟩ := hf
    let g_sum : Cn (Nq n q) → ℂ := fun a =>
      ∑ t ∈ Catlin.Cited.faaTerms 1 n (fun _ => u) (fun _ => w),
        (t.coeff : ℂ) * wirt t.α t.β f 0 *
          (t.holBlocks.map fun b =>
            iteratedDeriv (b.1 0) (fun ζ : ℂ => C.γ k (ζ, a) b.2) 0).prod *
          starRingEnd ℂ ((t.antiBlocks.map fun c =>
            iteratedDeriv (c.1 0) (fun ζ : ℂ => C.γ k (ζ, a) c.2) 0).prod)
    have hg_an : AnalyticOnNhd ℝ g_sum (Metric.ball C.a₀ C.σ) := by
      refine analyticOnNhd_finset_sum_complex_real _ _ fun t _ => ?_
      have hhol : AnalyticOnNhd ℝ
          (fun a : Cn (Nq n q) =>
            (t.holBlocks.map fun b =>
              iteratedDeriv (b.1 0) (fun ζ : ℂ => C.γ k (ζ, a) b.2) 0).prod)
          (Metric.ball C.a₀ C.σ) :=
        Catlin.Cited.analyticZeroSets_differentiableOn_analyticOnNhd_real Metric.isOpen_ball
          (differentiableOn_list_prod_gamma C k t.holBlocks)
      have hanti_pre : AnalyticOnNhd ℝ
          (fun a : Cn (Nq n q) =>
            (t.antiBlocks.map fun c =>
              iteratedDeriv (c.1 0) (fun ζ : ℂ => C.γ k (ζ, a) c.2) 0).prod)
          (Metric.ball C.a₀ C.σ) :=
        Catlin.Cited.analyticZeroSets_differentiableOn_analyticOnNhd_real Metric.isOpen_ball
          (differentiableOn_list_prod_gamma C k t.antiBlocks)
      have hanti : AnalyticOnNhd ℝ
          (fun a : Cn (Nq n q) =>
            starRingEnd ℂ ((t.antiBlocks.map fun c =>
              iteratedDeriv (c.1 0) (fun ζ : ℂ => C.γ k (ζ, a) c.2) 0).prod))
          (Metric.ball C.a₀ C.σ) :=
        Catlin.Cited.analyticZeroSets_conj_real hanti_pre
      exact ((analyticOnNhd_const.mul hhol).mul hanti)
    exact hg_an.congr Metric.isOpen_ball fun a ha =>
      (cCoeff_eq_faaDiBruno C hUo h0U hfU k u w ha).symm
  have hstep2 : ∀ k : Fin C.P, ∀ a ∈ Metric.ball C.a₀ C.σ,
      chartBranchMin C f k ≤ ord (fun ζ : ℂ => f (C.γ k (ζ, a))) :=
    fun k a ha => chartBranchMin_le_ord C f k ha
  have hstep3 : ∀ k : Fin C.P,
      IsClosed ({x : Metric.ball C.a₀ C.σ |
        chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, x.1)))} :
          Set (Metric.ball C.a₀ C.σ)) ∧
      IsNowhereDense ({x : Metric.ball C.a₀ C.σ |
        chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, x.1)))} :
          Set (Metric.ball C.a₀ C.σ)) := by
    intro k
    cases hm : chartBranchMin C f k with
    | top =>
      have hemp : ({x : Metric.ball C.a₀ C.σ |
          (⊤ : ℕ∞) < ord (fun ζ : ℂ => f (C.γ k (ζ, x.1)))} :
            Set (Metric.ball C.a₀ C.σ)) = ∅ := by
        ext x
        simp
      rw [hemp]
      exact ⟨isClosed_empty, isNowhereDense_empty⟩
    | coe m =>
      let u_fn : Cn (Nq n q) → ℝ := fun a =>
        ∑ i ∈ Finset.range (m + 1), ‖cCoeff C f k i (m - i) a‖ ^ 2
      have hu_an : AnalyticOnNhd ℝ u_fn (Metric.ball C.a₀ C.σ) :=
        analyticOnNhd_finset_sum_real_val _ _ fun i _ =>
          Catlin.Cited.analyticZeroSets_norm_sq_real (hstep1 k i (m - i))
      have hu_ne : ∃ a ∈ Metric.ball C.a₀ C.σ, u_fn a ≠ 0 := by
        obtain ⟨u₀, w₀, huw, a₁, ha₁, hne⟩ :=
          exists_cCoeff_ne_zero_of_chartBranchMin_eq_coe C f k hm
        have hu₀_mem : u₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hw₀_eq : m - u₀ = w₀ := by omega
        have hpos : 0 < ‖cCoeff C f k u₀ (m - u₀) a₁‖ ^ 2 := by
          rw [hw₀_eq]
          exact sq_pos_of_pos (norm_pos_iff.mpr hne)
        have hle : ‖cCoeff C f k u₀ (m - u₀) a₁‖ ^ 2 ≤ u_fn a₁ :=
          Finset.single_le_sum (f := fun i => ‖cCoeff C f k i (m - i) a₁‖ ^ 2)
            (fun _ _ => sq_nonneg _) hu₀_mem
        exact ⟨a₁, ha₁, ne_of_gt (lt_of_lt_of_le hpos hle)⟩
      have hset_eq : ({x : Metric.ball C.a₀ C.σ |
          (m : ℕ∞) < ord (fun ζ : ℂ => f (C.γ k (ζ, x.1)))} :
            Set (Metric.ball C.a₀ C.σ)) =
          {x : Metric.ball C.a₀ C.σ | u_fn x.1 = 0} := by
        ext ⟨a, ha⟩
        rw [← hm]
        exact lt_ord_iff_sum_norm_sq_eq_zero C f k hm ha
      rw [hset_eq]
      exact Catlin.Cited.analyticZeroSets_real_cn Metric.isOpen_ball
        (Metric.isConnected_ball C.hσ) hu_an hu_ne
  have hstep4 :
      (∀ a ∈ Metric.ball C.a₀ C.σ,
        (⨆ k : Fin C.P, ((chartBranchMin C f k : ℕ∞) : ℝ≥0∞) / (C.e k : ℝ≥0∞)) ≤
          sliceContact f V (planeChart C.hm_pos a)) ∧
      IsOpen (Metric.ball C.a₀ C.σ \ ⋃ k : Fin C.P,
        {a ∈ Metric.ball C.a₀ C.σ | chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a)))}) ∧
      Metric.ball C.a₀ C.σ ⊆ closure (Metric.ball C.a₀ C.σ \ ⋃ k : Fin C.P,
        {a ∈ Metric.ball C.a₀ C.σ | chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a)))}) ∧
      ∀ a ∈ Metric.ball C.a₀ C.σ \ ⋃ k : Fin C.P,
          {a ∈ Metric.ball C.a₀ C.σ | chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a)))},
        sliceContact f V (planeChart C.hm_pos a) =
          ⨆ k : Fin C.P, ((chartBranchMin C f k : ℕ∞) : ℝ≥0∞) / (C.e k : ℝ≥0∞) := by
    let Y : Fin C.P → Set (Cn (Nq n q)) := fun k =>
      {a ∈ Metric.ball C.a₀ C.σ | chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a)))}
    have hY_sub_eq : ∀ k : Fin C.P,
        ({x : Metric.ball C.a₀ C.σ | x.1 ∈ Y k} : Set (Metric.ball C.a₀ C.σ)) =
          {x : Metric.ball C.a₀ C.σ |
            chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, x.1)))} := by
      intro k
      ext ⟨a, ha⟩
      exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
    have hOD := Catlin.Cited.analyticZeroSets_finite_union_compl_open_dense Metric.isOpen_ball Y
      (fun k => by rw [hY_sub_eq k]; exact (hstep3 k).1)
      (fun k => by rw [hY_sub_eq k]; exact (hstep3 k).2)
    refine ⟨?_, hOD.1, hOD.2, ?_⟩
    · intro a ha
      rw [sliceContact_eq_iSup_branch C hf ha]
      refine iSup_mono fun k => ?_
      exact ENNReal.div_le_div_right (ENat.toENNReal_mono (hstep2 k a ha)) _
    · intro a ⟨ha, ha_not⟩
      rw [sliceContact_eq_iSup_branch C hf ha]
      refine iSup_congr fun k => ?_
      have hnot_lt : ¬ (chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a)))) := by
        intro hlt
        exact ha_not (Set.mem_iUnion.mpr ⟨k, ha, hlt⟩)
      have heq : ord (fun ζ : ℂ => f (C.γ k (ζ, a))) = chartBranchMin C f k :=
        le_antisymm (not_lt.mp hnot_lt) (hstep2 k a ha)
      rw [heq]
  have hstep5 :
      (∃ U : Set (Cn n), IsOpen U ∧ (0 : Cn n) ∈ U ∧ DifferentiableOn ℂ f U) →
        ∀ k : Fin C.P,
          ∃ g : Cn (Nq n q) → ℂ,
            DifferentiableOn ℂ g (Metric.ball C.a₀ C.σ) ∧
            (∃ a ∈ Metric.ball C.a₀ C.σ, g a ≠ 0) ∧
            {a ∈ Metric.ball C.a₀ C.σ | chartBranchMin C f k < ord (fun ζ : ℂ => f (C.γ k (ζ, a)))} ⊆
              {a ∈ Metric.ball C.a₀ C.σ | g a = 0} := by
    rintro ⟨U, hUo, h0U, hfU⟩ k
    cases hm : chartBranchMin C f k with
    | top =>
      refine ⟨fun _ => (1 : ℂ), differentiableOn_const 1,
        ⟨C.a₀, Metric.mem_ball_self C.hσ, one_ne_zero⟩, ?_⟩
      intro a ⟨_, hlt⟩
      exact absurd hlt not_top_lt
    | coe m =>
      obtain ⟨u₀, w₀, huw, a₁, ha₁, hne⟩ :=
        exists_cCoeff_ne_zero_of_chartBranchMin_eq_coe C f k hm
      have hw₀ : w₀ = 0 := by
        by_contra hw_ne
        exact hne (cCoeff_holo_eq_zero_of_pos C hUo h0U hfU k u₀ hw_ne ha₁)
      have hu₀ : u₀ = m := by omega
      have hne_m : cCoeff C f k m 0 a₁ ≠ 0 := by simpa [hu₀, hw₀] using hne
      let g : Cn (Nq n q) → ℂ := fun a =>
        ∑ t ∈ Catlin.Cited.faaTerms 1 n (fun _ => m) 0,
          (t.coeff : ℂ) * wirt t.α 0 f 0 *
            (t.holBlocks.map fun b =>
              iteratedDeriv (b.1 0) (fun ζ : ℂ => C.γ k (ζ, a) b.2) 0).prod
      have hg_diff : DifferentiableOn ℂ g (Metric.ball C.a₀ C.σ) :=
        differentiableOn_finset_sum_complex _ _ fun t _ =>
          (differentiableOn_const _).mul (differentiableOn_list_prod_gamma C k t.holBlocks)
      have hg_eq : ∀ a ∈ Metric.ball C.a₀ C.σ, g a = cCoeff C f k m 0 a :=
        fun a ha => (cCoeff_holo_eq C hUo h0U hfU k m ha).symm
      refine ⟨g, hg_diff, ⟨a₁, ha₁, by rw [hg_eq a₁ ha₁]; exact hne_m⟩, ?_⟩
      intro a ⟨ha, hlt⟩
      refine ⟨ha, ?_⟩
      rw [hg_eq a ha]
      have hle : ((m + 1 : ℕ) : ℕ∞) ≤ ordScalar (fun ζ : ℂ => f (C.γ k (ζ, a))) := by
        rw [ord_complex_eq] at hlt
        cases hord : ordScalar (fun ζ : ℂ => f (C.γ k (ζ, a))) with
        | top => simp
        | coe d =>
          rw [hord] at hlt
          have hlt' : m < d := by exact_mod_cast hlt
          exact_mod_cast Nat.succ_le_of_lt hlt'
      exact (le_ordScalar_iff.mp hle) m 0 (by omega)
  exact ⟨hstep2, hstep3, hstep4, hstep5⟩

end Catlin.C87.W6
