import Catlin.C87.W6a.Ord
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin

namespace Catlin.C87.W6

/-! ### Bridges to the `wirtDir` calculus of `Catlin.Standard.Holomorphic.Leibniz` -/

private theorem iter_eq_wirtDir (a b : Fin 1 → ℕ) (f : ℂ → ℂ) :
    wirtDir (fun _ : Fin 1 => (1 : ℂ)) a b f =
      (dzDir (1 : ℂ))^[a 0] ((dzbarDir (1 : ℂ))^[b 0] f) := by
  unfold wirtDir
  rfl

private theorem natCast_le_infty' (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast le_top

private theorem le_ord_of_forall_nat {f : ℂ → ℂ} {a : ℕ∞}
    (h : ∀ k : ℕ, (k : ℕ∞) ≤ a → (k : ℕ∞) ≤ ord f) : a ≤ ord f :=
  ENat.forall_natCast_le_iff_le.mp h

/-! ### Part (c): sums and products -/

private theorem partC_add {f g : ℂ → ℂ} (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    min (ord f) (ord g) ≤ ord (fun t => f t + g t) := by
  refine le_ord_of_forall_nat fun k hk => ?_
  have hkf : (k : ℕ∞) ≤ ordScalar f := hk.trans (min_le_left _ _)
  have hkg : (k : ℕ∞) ≤ ordScalar g := hk.trans (min_le_right _ _)
  rw [le_ordScalar_iff] at hkf hkg
  rw [ord_complex_eq, le_ordScalar_iff]
  intro u w huw
  obtain ⟨U, hU, h0U, hfU⟩ := hf
  obtain ⟨V, hV, h0V, hgV⟩ := hg
  have hsum := wirtDir_add_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w)
    (hfU.mono Set.inter_subset_left) (hgV.mono Set.inter_subset_right) (hU.inter hV)
    (natCast_le_infty' _) (x := (0 : ℂ)) ⟨h0U, h0V⟩
  rw [iter_eq_wirtDir, iter_eq_wirtDir, iter_eq_wirtDir] at hsum
  change (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (f + g)) 0 = 0
  rw [hsum, hkf u w huw, hkg u w huw, add_zero]

private theorem partC_mul_le {f h : ℂ → ℂ} (hf : SmoothNear f 0) (hh : SmoothNear h 0) :
    ord f ≤ ord (fun t => h t * f t) := by
  refine le_ord_of_forall_nat fun k hk => ?_
  rw [ord_complex_eq, le_ordScalar_iff] at hk
  rw [ord_complex_eq, le_ordScalar_iff]
  intro u w huw
  obtain ⟨U, hU, h0U, hfU⟩ := hf
  obtain ⟨V, hV, h0V, hhV⟩ := hh
  have hprod := wirtDir_mul_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w)
    (hhV.mono Set.inter_subset_right) (hfU.mono Set.inter_subset_left) (hU.inter hV)
    (natCast_le_infty' _) (x := (0 : ℂ)) ⟨h0U, h0V⟩
  rw [iter_eq_wirtDir] at hprod
  change (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (h * f)) 0 = 0
  rw [hprod]
  refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  have key : ∀ a b : Fin 1 → ℕ, a 0 + b 0 < k →
      wirtDir (fun _ : Fin 1 => (1 : ℂ)) a b f 0 = 0 := fun a b hab => by
    rw [iter_eq_wirtDir]; exact hk _ _ hab
  rw [key _ _ (by simp only [Pi.sub_apply]; omega), mul_zero]

private theorem partC_mul {f h : ℂ → ℂ} (hf : SmoothNear f 0) (hh : SmoothNear h 0) :
    ord f ≤ ord (fun t => h t * f t) ∧
      (h 0 ≠ 0 → ord (fun t => h t * f t) = ord f) := by
  refine ⟨partC_mul_le hf hh, fun h0 => le_antisymm ?_ (partC_mul_le hf hh)⟩
  obtain ⟨V, hV, h0V, hhV⟩ := hh
  have hW : IsOpen (V ∩ h ⁻¹' {0}ᶜ) :=
    hhV.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  have h0W : (0 : ℂ) ∈ V ∩ h ⁻¹' {0}ᶜ := ⟨h0V, h0⟩
  have hinv : SmoothNear (fun t => (h t)⁻¹) 0 :=
    ⟨_, hW, h0W, (hhV.mono Set.inter_subset_left).inv fun t ht => ht.2⟩
  have hhf : SmoothNear (fun t => h t * f t) 0 :=
    (SmoothNear.mul ⟨V, hV, h0V, hhV⟩ hf :)
  have hcongr : f =ᶠ[𝓝 (0 : ℂ)] fun t => (h t)⁻¹ * (h t * f t) :=
    Filter.eventually_of_mem (hW.mem_nhds h0W) fun t ht => by
      have : h t ≠ 0 := ht.2
      field_simp
  rw [ord_congr_complex hcongr]
  exact partC_mul_le hhf hinv

/-! ### Part (a): order of vanishing versus polynomial decay -/

private theorem infty_add_one' : ((∞ : ℕ∞ω) + 1) = ∞ := by
  rfl

private theorem cdo_dzDir {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (dzDir (1 : ℂ) f) U :=
  ContDiffOn.dzDir_of_add (k := ∞) (by rw [infty_add_one']; exact hf) hU 1

private theorem cdo_dzbarDir {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (dzbarDir (1 : ℂ) f) U :=
  ContDiffOn.dzbarDir_of_add (k := ∞) (by rw [infty_add_one']; exact hf) hU 1

/-- `∂` commutes past `∂̄^w` for smooth functions. -/
private theorem iter_dzDir_comm {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : ℂ} (hx : x ∈ U) (u w : ℕ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (dzDir (1 : ℂ) f)) x =
      (dzDir (1 : ℂ))^[u + 1] ((dzbarDir (1 : ℂ))^[w] f) x := by
  have h := wirtDir_dzDir_on (fun _ : Fin 1 => (1 : ℂ)) 0 (fun _ => u) (fun _ => w) hf hU
    (natCast_le_infty' _) hx
  rw [iter_eq_wirtDir, iter_eq_wirtDir] at h
  simpa using h

private theorem norm_fderiv_le_dz (f : ℂ → ℂ) (x : ℂ) :
    ‖fderiv ℝ f x‖ ≤ ‖dzDir (1 : ℂ) f x‖ + ‖dzbarDir (1 : ℂ) f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : dzDir v f x = v * dzDir (1 : ℂ) f x := by
    simpa [smul_eq_mul] using dzDir_smul_dir v (1 : ℂ) f x
  have h2 : dzbarDir v f x = (starRingEnd ℂ) v * dzbarDir (1 : ℂ) f x := by
    simpa [smul_eq_mul] using dzbarDir_smul_dir v (1 : ℂ) f x
  rw [← dzDir_add_dzbarDir, h1, h2]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  ring

/-- Step 1 (`found:taylor` with `x₀ = 0`, by induction on `k` with the mean value inequality):
vanishing of all iterated Wirtinger derivatives of order `< k` at `0` gives `|f| ≤ C |t|^k`. -/
private theorem bound_of_vanish : ∀ (k : ℕ) {f : ℂ → ℂ} {U : Set ℂ}, IsOpen U → (0 : ℂ) ∈ U →
    ContDiffOn ℝ ∞ f U →
    (∀ u w : ℕ, u + w < k → (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) 0 = 0) →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖f t‖ ≤ C * ‖t‖ ^ k
  | 0, f, U, hU, h0, hf, _ => by
    have hc : ContinuousAt f 0 := hf.continuousOn.continuousAt (hU.mem_nhds h0)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    refine ⟨‖f 0‖ + 1, δ, by positivity, hδ, fun t ht => ?_⟩
    have ht' : dist t 0 < δ := by simpa [disc] using ht
    have h1 := hball ht'
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (f t) (f 0)
    rw [pow_zero, mul_one]
    linarith
  | k + 1, f, U, hU, h0, hf, hv => by
    have hf0 : f 0 = 0 := by simpa using hv 0 0 (by omega)
    obtain ⟨C1, δ1, hC1, hδ1, h1⟩ := bound_of_vanish k hU h0 (cdo_dzDir hU hf) fun u w huw => by
      rw [iter_dzDir_comm hU hf h0]; exact hv _ _ (by omega)
    obtain ⟨C2, δ2, hC2, hδ2, h2⟩ := bound_of_vanish k hU h0 (cdo_dzbarDir hU hf)
      fun u w huw => by
        rw [← Function.iterate_succ_apply]; exact hv _ _ (by omega)
    obtain ⟨δ3, hδ3, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    refine ⟨C1 + C2, min (min δ1 δ2) δ3, by positivity, by positivity, fun t ht => ?_⟩
    have ht' : ‖t‖ < min (min δ1 δ2) δ3 := by simpa [disc] using ht
    have hlt1 : ‖t‖ < δ1 := ht'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlt2 : ‖t‖ < δ2 := ht'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hlt3 : ‖t‖ < δ3 := ht'.trans_le (min_le_right _ _)
    have hsub : Metric.closedBall (0 : ℂ) ‖t‖ ⊆ U := fun s hs => by
      apply hball
      rw [Metric.mem_closedBall] at hs
      rw [Metric.mem_ball]
      exact hs.trans_lt hlt3
    have hdiff : ∀ s ∈ Metric.closedBall (0 : ℂ) ‖t‖, DifferentiableAt ℝ f s := fun s hs =>
      (hf.contDiffAt (hU.mem_nhds (hsub hs))).differentiableAt (by simp)
    have hbd : ∀ s ∈ Metric.closedBall (0 : ℂ) ‖t‖, ‖fderiv ℝ f s‖ ≤ (C1 + C2) * ‖t‖ ^ k :=
      fun s hs => by
        have hs' : ‖s‖ ≤ ‖t‖ := by simpa using hs
        have hsd1 : s ∈ disc δ1 := by
          simp only [disc, Metric.mem_ball, dist_zero_right]; exact hs'.trans_lt hlt1
        have hsd2 : s ∈ disc δ2 := by
          simp only [disc, Metric.mem_ball, dist_zero_right]; exact hs'.trans_lt hlt2
        calc ‖fderiv ℝ f s‖ ≤ ‖dzDir (1 : ℂ) f s‖ + ‖dzbarDir (1 : ℂ) f s‖ :=
              norm_fderiv_le_dz f s
          _ ≤ C1 * ‖s‖ ^ k + C2 * ‖s‖ ^ k := add_le_add (h1 s hsd1) (h2 s hsd2)
          _ ≤ C1 * ‖t‖ ^ k + C2 * ‖t‖ ^ k := by gcongr
          _ = (C1 + C2) * ‖t‖ ^ k := by ring
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (convex_closedBall (0 : ℂ) ‖t‖) (Metric.mem_closedBall_self (norm_nonneg t))
      (by simp : t ∈ Metric.closedBall (0 : ℂ) ‖t‖)
    rw [hf0, sub_zero, sub_zero] at hmv
    calc ‖f t‖ ≤ (C1 + C2) * ‖t‖ ^ k * ‖t‖ := hmv
      _ = (C1 + C2) * ‖t‖ ^ (k + 1) := by ring

private theorem partA_mp {f : ℂ → ℂ} (hf : SmoothNear f 0) (k : ℕ) (hk : (k : ℕ∞) ≤ ord f) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖f t‖ ≤ C * ‖t‖ ^ k := by
  rw [ord_complex_eq, le_ordScalar_iff] at hk
  obtain ⟨U, hU, h0, hfU⟩ := hf
  exact bound_of_vanish k hU h0 hfU hk

/-! #### Monomials `t^a t̄^b` and homogeneous Wirtinger polynomials -/

private noncomputable def mono (a b : ℕ) : ℂ → ℂ := fun t => t ^ a * (starRingEnd ℂ) (t ^ b)

private theorem contDiff_mono (a b : ℕ) : ContDiff ℝ ∞ (mono a b) := by
  unfold mono
  exact (contDiff_id.pow a).mul (Complex.conjCLE.contDiff.comp (contDiff_id.pow b))

private theorem dzDir_pow (b : ℕ) (x : ℂ) :
    dzDir (1 : ℂ) (fun t : ℂ => t ^ b) x = (b : ℂ) * x ^ (b - 1) := by
  rw [dzDir_of_differentiableAt_complex (by fun_prop) 1, (hasDerivAt_pow b x).hasFDerivAt.fderiv]
  simp

private theorem dzbar_mono (a b : ℕ) :
    dzbarDir (1 : ℂ) (mono a b) = fun t => (b : ℂ) * mono a (b - 1) t := by
  funext x
  have hA : DifferentiableAt ℂ (fun t : ℂ => t ^ a) x := by fun_prop
  have hB : DifferentiableAt ℂ (fun t : ℂ => t ^ b) x := by fun_prop
  have hBc : DifferentiableAt ℝ (fun t : ℂ => (starRingEnd ℂ) (t ^ b)) x :=
    Complex.conjCLE.differentiableAt.comp x (hB.restrictScalars ℝ)
  have h := dzbarDir_mul (hA.restrictScalars ℝ) hBc (1 : ℂ)
  have hc : dzbarDir (1 : ℂ) (fun t : ℂ => (starRingEnd ℂ) (t ^ b)) x =
      (starRingEnd ℂ) ((b : ℂ) * x ^ (b - 1)) := by
    rw [← dzDir_pow]; exact (conj_dzDir (1 : ℂ) (fun t : ℂ => t ^ b) x).symm
  unfold mono
  rw [h, hc, dzbarDir_of_differentiableAt_complex hA]
  simp only [map_mul, map_natCast, map_pow]
  ring

private theorem dz_mono (a b : ℕ) :
    dzDir (1 : ℂ) (mono a b) = fun t => (a : ℂ) * mono (a - 1) b t := by
  funext x
  have hA : DifferentiableAt ℂ (fun t : ℂ => t ^ a) x := by fun_prop
  have hB : DifferentiableAt ℂ (fun t : ℂ => t ^ b) x := by fun_prop
  have hBc : DifferentiableAt ℝ (fun t : ℂ => (starRingEnd ℂ) (t ^ b)) x :=
    Complex.conjCLE.differentiableAt.comp x (hB.restrictScalars ℝ)
  have h := dzDir_mul (hA.restrictScalars ℝ) hBc (1 : ℂ)
  have hc : dzDir (1 : ℂ) (fun t : ℂ => (starRingEnd ℂ) (t ^ b)) x = 0 := by
    have h' := conj_dzbarDir (1 : ℂ) (fun t : ℂ => t ^ b) x
    rw [dzbarDir_of_differentiableAt_complex hB, map_zero] at h'
    exact h'.symm
  unfold mono
  rw [h, hc, dzDir_pow]
  ring

private theorem iter_dzbar_mono (c : ℂ) (a b : ℕ) : ∀ w : ℕ,
    (dzbarDir (1 : ℂ))^[w] (fun t => c * mono a b t) =
      fun t => c * (b.descFactorial w : ℂ) * mono a (b - w) t
  | 0 => by funext t; simp
  | w + 1 => by
    rw [Function.iterate_succ_apply', iter_dzbar_mono c a b w]
    funext x
    rw [show (fun t => c * (b.descFactorial w : ℂ) * mono a (b - w) t) =
        (c * (b.descFactorial w : ℂ)) • mono a (b - w) from rfl, dzbarDir_smul_fn, dzbar_mono,
      Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring

private theorem iter_dz_mono (c : ℂ) (a b : ℕ) : ∀ u : ℕ,
    (dzDir (1 : ℂ))^[u] (fun t => c * mono a b t) =
      fun t => c * (a.descFactorial u : ℂ) * mono (a - u) b t
  | 0 => by funext t; simp
  | u + 1 => by
    rw [Function.iterate_succ_apply', iter_dz_mono c a b u]
    funext x
    rw [show (fun t => c * (a.descFactorial u : ℂ) * mono (a - u) b t) =
        (c * (a.descFactorial u : ℂ)) • mono (a - u) b from rfl, dzDir_smul_fn, dz_mono,
      Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring

private theorem mono_zero (p q : ℕ) (h : p ≠ 0 ∨ q ≠ 0) : mono p q 0 = 0 := by
  rcases h with h | h <;> simp [mono, zero_pow h]

private theorem iter_mono (c : ℂ) (a b u w : ℕ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun t => c * mono a b t)) 0 =
      c * (b.descFactorial w : ℂ) * (a.descFactorial u : ℂ) * mono (a - u) (b - w) 0 := by
  rw [iter_dzbar_mono, iter_dz_mono]

/-- The homogeneous polynomial `∑_{a ≤ j} c_a t^a t̄^{j-a}`. -/
private noncomputable def tpoly (j : ℕ) (c : ℕ → ℂ) : ℂ → ℂ :=
  fun t => ∑ a ∈ Finset.range (j + 1), c a * mono a (j - a) t

private theorem contDiff_tpoly (j : ℕ) (c : ℕ → ℂ) : ContDiff ℝ ∞ (tpoly j c) := by
  unfold tpoly
  exact ContDiff.sum fun a _ => contDiff_const.mul (contDiff_mono a (j - a))

private theorem iter_tpoly (j : ℕ) (c : ℕ → ℂ) (u w : ℕ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (tpoly j c)) 0 =
      ∑ a ∈ Finset.range (j + 1),
        (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun t => c a * mono a (j - a) t)) 0 := by
  have h := wirtDir_sum_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w)
    (Finset.range (j + 1)) (F := fun a t => c a * mono a (j - a) t) (U := Set.univ) (k := ∞)
    (fun a _ => (contDiff_const.mul (contDiff_mono a (j - a))).contDiffOn) isOpen_univ
    (natCast_le_infty' _) (Set.mem_univ 0)
  simp only [iter_eq_wirtDir] at h
  exact h

private theorem iter_tpoly_lt (j : ℕ) (c : ℕ → ℂ) {u w : ℕ} (h : u + w < j) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (tpoly j c)) 0 = 0 := by
  rw [iter_tpoly]
  refine Finset.sum_eq_zero fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  rw [iter_mono, mono_zero _ _ (by omega), mul_zero]

private theorem iter_tpoly_eq (j : ℕ) (c : ℕ → ℂ) {u : ℕ} (hu : u ≤ j) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[j - u] (tpoly j c)) 0 =
      c u * ((j - u).factorial : ℂ) * (u.factorial : ℂ) := by
  rw [iter_tpoly, Finset.sum_eq_single u]
  · rw [iter_mono, Nat.descFactorial_self, Nat.descFactorial_self, Nat.sub_self, Nat.sub_self]
    simp [mono]
  · intro a ha hau
    have ha' := Finset.mem_range.mp ha
    rw [iter_mono, mono_zero _ _ (by omega), mul_zero]
  · intro hu'
    exact absurd (Finset.mem_range.mpr (by omega)) hu'

private theorem tpoly_smul (j : ℕ) (c : ℕ → ℂ) (r : ℝ) (ζ : ℂ) :
    tpoly j c ((r : ℂ) * ζ) = (r : ℂ) ^ j * tpoly j c ζ := by
  unfold tpoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  have hj : (r : ℂ) ^ j = (r : ℂ) ^ a * (r : ℂ) ^ (j - a) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  simp only [mono, mul_pow, map_mul, map_pow, Complex.conj_ofReal]
  rw [hj]
  ring

/-- Steps 3–5: a homogeneous polynomial of degree `j` that is `O(|t|^{j+1})` vanishes. -/
private theorem tpoly_eq_zero (j : ℕ) (c : ℕ → ℂ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hb : ∀ t ∈ disc ε, ‖tpoly j c t‖ ≤ K * ‖t‖ ^ (j + 1)) (ζ : ℂ) : tpoly j c ζ = 0 := by
  by_contra hne
  have hpos : 0 < ‖tpoly j c ζ‖ := norm_pos_iff.mpr hne
  set L : ℝ := K * ‖ζ‖ ^ (j + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  set r : ℝ := min (ε / (2 * (‖ζ‖ + 1))) (‖tpoly j c ζ‖ / (2 * (L + 1))) with hr_def
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ ε / (2 * (‖ζ‖ + 1)) := min_le_left _ _
  have hr2 : r ≤ ‖tpoly j c ζ‖ / (2 * (L + 1)) := min_le_right _ _
  have hnorm : ‖(r : ℂ) * ζ‖ = r * ‖ζ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hmem : (r : ℂ) * ζ ∈ disc ε := by
    simp only [disc, Metric.mem_ball, dist_zero_right, hnorm]
    have h1 : r * ‖ζ‖ ≤ ε / (2 * (‖ζ‖ + 1)) * ‖ζ‖ :=
      mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
    have h2 : ε / (2 * (‖ζ‖ + 1)) * ‖ζ‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg ζ]
    linarith
  have h := hb _ hmem
  rw [tpoly_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, hnorm] at h
  have h' : r ^ j * ‖tpoly j c ζ‖ ≤ r ^ j * (r * L) := by
    calc r ^ j * ‖tpoly j c ζ‖ ≤ K * (r * ‖ζ‖) ^ (j + 1) := h
      _ = r ^ j * (r * L) := by rw [hL]; ring
  have h3 : ‖tpoly j c ζ‖ ≤ r * L := le_of_mul_le_mul_left h' (pow_pos hr j)
  have h5 : r * L ≤ ‖tpoly j c ζ‖ / (2 * (L + 1)) * L := mul_le_mul_of_nonneg_right hr2 hL0
  have h6 : ‖tpoly j c ζ‖ / (2 * (L + 1)) * L < ‖tpoly j c ζ‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem iter_zero_fn (u w : ℕ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (0 : ℂ → ℂ)) 0 = 0 :=
  ordScalar_eq_top_iff.mp ordScalar_zero u w

/-- Steps 2–5 (`a, ⇐`). -/
private theorem partA_mpr {f : ℂ → ℂ} (hf : SmoothNear f 0) (k : ℕ)
    (hb : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖f t‖ ≤ C * ‖t‖ ^ k) :
    (k : ℕ∞) ≤ ord f := by
  obtain ⟨C0, δ0, hC0, hδ0, hb⟩ := hb
  obtain ⟨U, hU, h0, hfU⟩ := hf
  rw [ord_complex_eq, le_ordScalar_iff]
  suffices H : ∀ j, j ≤ k → ∀ u w : ℕ, u + w < j →
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) 0 = 0 from H k le_rfl
  intro j
  induction j with
  | zero => intro _ u w h; omega
  | succ j ih =>
    intro hjk
    have ih' := ih (by omega)
    -- Step 2: the lowest homogeneous Taylor polynomial `P_j`.
    set c : ℕ → ℂ := fun a => (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[j - a] f) 0 /
      (((j - a).factorial : ℂ) * (a.factorial : ℂ)) with hc
    have hfact : ∀ a : ℕ, (((j - a).factorial : ℂ) * (a.factorial : ℂ)) ≠ 0 := fun a =>
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hP := contDiff_tpoly j c
    set g : ℂ → ℂ := fun t => f t + (-1) * tpoly j c t with hg_def
    have hg : ContDiffOn ℝ ∞ g U := hfU.add (contDiffOn_const.mul hP.contDiffOn)
    have hgv : ∀ u w : ℕ, u + w < j + 1 →
        (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] g) 0 = 0 := by
      intro u w huw
      have hadd := wirtDir_add_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w) hfU
        (contDiffOn_const.mul hP.contDiffOn : ContDiffOn ℝ ∞ (fun t => (-1 : ℂ) * tpoly j c t) U)
        hU (natCast_le_infty' _) h0
      have hcm := wirtDir_const_mul (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w)
        (-1 : ℂ) (tpoly j c)
      rw [iter_eq_wirtDir, iter_eq_wirtDir, iter_eq_wirtDir] at hadd
      rw [iter_eq_wirtDir, iter_eq_wirtDir] at hcm
      change (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w]
        (f + fun t => (-1 : ℂ) * tpoly j c t)) 0 = 0
      rw [hadd, hcm]
      dsimp only
      rcases Nat.lt_or_ge (u + w) j with h | h
      · rw [ih' u w h, iter_tpoly_lt j c h]; ring
      · obtain rfl : w = j - u := by omega
        rw [iter_tpoly_eq j c (by omega), hc]
        dsimp only
        rw [mul_assoc (_ / _), div_mul_cancel₀ _ (hfact u)]
        ring
    -- Step 4: `|f - P_j| ≤ C' |t|^{j+1}`.
    obtain ⟨Cg, δg, hCg, hδg, hgb⟩ := bound_of_vanish (j + 1) hU h0 hg hgv
    have hPb : ∀ t ∈ disc (min (min δ0 δg) 1), ‖tpoly j c t‖ ≤ (C0 + Cg) * ‖t‖ ^ (j + 1) := by
      intro t ht
      have ht' : ‖t‖ < min (min δ0 δg) 1 := by simpa [disc] using ht
      have hlt0 : ‖t‖ < δ0 := ht'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hltg : ‖t‖ < δg := ht'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hlt1 : ‖t‖ < 1 := ht'.trans_le (min_le_right _ _)
      have h1 := hb t (by simp only [disc, Metric.mem_ball, dist_zero_right]; exact hlt0)
      have h2 := hgb t (by simp only [disc, Metric.mem_ball, dist_zero_right]; exact hltg)
      have hPt : tpoly j c t = f t - g t := by simp only [hg_def]; ring
      have hpow : ‖t‖ ^ k ≤ ‖t‖ ^ (j + 1) :=
        pow_le_pow_of_le_one (norm_nonneg _) hlt1.le hjk
      calc ‖tpoly j c t‖ = ‖f t - g t‖ := by rw [hPt]
        _ ≤ ‖f t‖ + ‖g t‖ := norm_sub_le _ _
        _ ≤ C0 * ‖t‖ ^ k + Cg * ‖t‖ ^ (j + 1) := add_le_add h1 h2
        _ ≤ C0 * ‖t‖ ^ (j + 1) + Cg * ‖t‖ ^ (j + 1) := by gcongr
        _ = (C0 + Cg) * ‖t‖ ^ (j + 1) := by ring
    -- Steps 3, 5: `P_j ≡ 0`, so every derivative of order `j` vanishes.
    have hP0 : tpoly j c = 0 :=
      funext (tpoly_eq_zero j c (by positivity) (by positivity) hPb)
    have hj : ∀ u, u ≤ j → (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[j - u] f) 0 = 0 := by
      intro u hu
      have h := iter_tpoly_eq j c hu
      rw [hP0, iter_zero_fn] at h
      have hcu : c u = 0 := by
        rcases mul_eq_zero.mp h.symm with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact h''
          · exact absurd h'' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        · exact absurd h' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [hc] at hcu
      exact (div_eq_zero_iff.mp hcu).resolve_right (hfact u)
    intro u w huw
    rcases Nat.lt_or_ge (u + w) j with h | h
    · exact ih' u w h
    · obtain rfl : w = j - u := by omega
      exact hj u (by omega)

private theorem partA {f : ℂ → ℂ} (hf : SmoothNear f 0) (k : ℕ) :
    ((k : ℕ∞) ≤ ord f ↔
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖f t‖ ≤ C * ‖t‖ ^ k) :=
  ⟨partA_mp hf k, partA_mpr hf k⟩

/-! ### Part (b): derivative bounds -/

private theorem partB {f : ℂ → ℂ} (hf : SmoothNear f 0) (k : ℕ) (hk : (k : ℕ∞) ≤ ord f) :
    (1 ≤ k →
        ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
          ∀ t ∈ disc δ, ‖dzDir (1 : ℂ) f t‖ ≤ C * ‖t‖ ^ (k - 1)) ∧
      (2 ≤ k →
        ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
          ∀ t ∈ disc δ, ‖dzDir (1 : ℂ) (dzbarDir (1 : ℂ) f) t‖ ≤ C * ‖t‖ ^ (k - 2)) := by
  obtain ⟨U, hU, h0, hfU⟩ := hf
  rw [ord_complex_eq, le_ordScalar_iff] at hk
  refine ⟨fun hk1 => bound_of_vanish (k - 1) hU h0 (cdo_dzDir hU hfU) fun u w huw => ?_,
    fun hk2 => bound_of_vanish (k - 2) hU h0 (cdo_dzDir hU (cdo_dzbarDir hU hfU))
      fun u w huw => ?_⟩
  · rw [iter_dzDir_comm hU hfU h0]; exact hk _ _ (by omega)
  · rw [iter_dzDir_comm hU (cdo_dzbarDir hU hfU) h0, ← Function.iterate_succ_apply]
    exact hk _ _ (by omega)

/-! ### Part (d): composition with a holomorphic reparametrisation -/

private theorem smoothNear_holo {ψ : ℂ → ℂ}
    (hψ : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ ψ U) : SmoothNear ψ 0 := by
  obtain ⟨U, hU, h0, hψU⟩ := hψ
  exact ⟨U, hU, h0, (hψU.contDiffOn hU).restrict_scalars ℝ⟩

private theorem smoothNear_comp_holo {f ψ : ℂ → ℂ} (hf : SmoothNear f 0)
    (hψ : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ ψ U) (hψ0 : ψ 0 = 0) :
    SmoothNear (f ∘ ψ) 0 := by
  obtain ⟨U, hU, h0, hψU⟩ := hψ
  obtain ⟨V, hV, h0V, hfV⟩ := hf
  have hψs : ContDiffOn ℝ ∞ ψ U := (hψU.contDiffOn hU).restrict_scalars ℝ
  refine ⟨U ∩ ψ ⁻¹' V, hψs.continuousOn.isOpen_inter_preimage hU hV,
    ⟨h0, show ψ 0 ∈ V by rw [hψ0]; exact h0V⟩, ?_⟩
  exact hfV.comp (hψs.mono Set.inter_subset_left) fun x hx => hx.2

private theorem comp_bound {f ψ : ℂ → ℂ} {d n : ℕ} (hd : 1 ≤ d)
    (hf : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖f t‖ ≤ C * ‖t‖ ^ n)
    (hψ : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖ψ t‖ ≤ C * ‖t‖ ^ d) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖f (ψ t)‖ ≤ C * ‖t‖ ^ (d * n) := by
  obtain ⟨Cf, δf, hCf, hδf, hbf⟩ := hf
  obtain ⟨Cψ, δψ, hCψ, hδψ, hbψ⟩ := hψ
  refine ⟨Cf * Cψ ^ n, min δψ (min 1 (δf / (Cψ + 1))), by positivity,
    lt_min hδψ (lt_min one_pos (by positivity)), fun t ht => ?_⟩
  have ht' : ‖t‖ < min δψ (min 1 (δf / (Cψ + 1))) := by simpa [disc] using ht
  have h1 : ‖t‖ < δψ := ht'.trans_le (min_le_left _ _)
  have h2 : ‖t‖ < 1 := ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ‖t‖ < δf / (Cψ + 1) := ht'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hψt := hbψ t (by simp only [disc, Metric.mem_ball, dist_zero_right]; exact h1)
  have hpow : ‖t‖ ^ d ≤ ‖t‖ := pow_le_of_le_one (norm_nonneg _) h2.le (by omega)
  have hψδ : ‖ψ t‖ < δf := by
    have h4 : (Cψ + 1) * ‖t‖ < δf := by
      rwa [lt_div_iff₀ (by positivity), mul_comm] at h3
    calc ‖ψ t‖ ≤ Cψ * ‖t‖ ^ d := hψt
      _ ≤ Cψ * ‖t‖ := by gcongr
      _ ≤ (Cψ + 1) * ‖t‖ := by nlinarith [norm_nonneg t]
      _ < δf := h4
  have hft := hbf (ψ t) (by simp only [disc, Metric.mem_ball, dist_zero_right]; exact hψδ)
  calc ‖f (ψ t)‖ ≤ Cf * ‖ψ t‖ ^ n := hft
    _ ≤ Cf * (Cψ * ‖t‖ ^ d) ^ n := by gcongr
    _ = Cf * Cψ ^ n * ‖t‖ ^ (d * n) := by rw [mul_pow, pow_mul]; ring

/-- Coefficients of the degree-`j` Wirtinger Taylor polynomial of `f` at `0`. -/
private noncomputable def tcoef (f : ℂ → ℂ) (j : ℕ) : ℕ → ℂ := fun a =>
  (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[j - a] f) 0 /
    (((j - a).factorial : ℂ) * (a.factorial : ℂ))

private theorem iter_tpoly_tcoef (f : ℂ → ℂ) {j u : ℕ} (hu : u ≤ j) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[j - u] (tpoly j (tcoef f j))) 0 =
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[j - u] f) 0 := by
  have hfact : (((j - u).factorial : ℂ) * (u.factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [iter_tpoly_eq j _ hu]
  unfold tcoef
  rw [mul_assoc (_ / _), div_mul_cancel₀ _ hfact]

/-- Step 10 (`found:taylor` of order `j + 1`): `f = P_j + O(|x|^{j+1})`. -/
private theorem taylor_step {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hfU : ContDiffOn ℝ ∞ f U) (j : ℕ)
    (hv : ∀ u w : ℕ, u + w < j → (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) 0 = 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ t ∈ disc δ, ‖f t - tpoly j (tcoef f j) t‖ ≤ C * ‖t‖ ^ (j + 1) := by
  have hP := contDiff_tpoly j (tcoef f j)
  set g : ℂ → ℂ := fun t => f t + (-1) * tpoly j (tcoef f j) t with hg_def
  have hg : ContDiffOn ℝ ∞ g U := hfU.add (contDiffOn_const.mul hP.contDiffOn)
  have hgv : ∀ u w : ℕ, u + w < j + 1 →
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] g) 0 = 0 := by
    intro u w huw
    have hadd := wirtDir_add_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w) hfU
      (contDiffOn_const.mul hP.contDiffOn :
        ContDiffOn ℝ ∞ (fun t => (-1 : ℂ) * tpoly j (tcoef f j) t) U)
      hU (natCast_le_infty' _) h0
    have hcm := wirtDir_const_mul (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w)
      (-1 : ℂ) (tpoly j (tcoef f j))
    rw [iter_eq_wirtDir, iter_eq_wirtDir, iter_eq_wirtDir] at hadd
    rw [iter_eq_wirtDir, iter_eq_wirtDir] at hcm
    change (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w]
      (f + fun t => (-1 : ℂ) * tpoly j (tcoef f j) t)) 0 = 0
    rw [hadd, hcm]
    dsimp only
    rcases Nat.lt_or_ge (u + w) j with h | h
    · rw [hv u w h, iter_tpoly_lt j _ h]; ring
    · obtain rfl : w = j - u := by omega
      rw [iter_tpoly_tcoef f (by omega)]
      ring
  obtain ⟨C, δ, hC, hδ, hb⟩ := bound_of_vanish (j + 1) hU h0 hg hgv
  refine ⟨C, δ, hC, hδ, fun t ht => ?_⟩
  have h := hb t ht
  have hgt : g t = f t - tpoly j (tcoef f j) t := by simp only [hg_def]; ring
  rwa [hgt] at h

/-- Step 9: `ψ(ξ) = ξ^d h(ξ)` with `h(0) ≠ 0`. -/
private theorem psi_factor {ψ : ℂ → ℂ} {d : ℕ}
    (hψ : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ ψ U)
    (hord : ord ψ = (d : ℕ∞)) :
    ∃ h : ℂ → ℂ, ContinuousAt h 0 ∧ h 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = z ^ d * h z := by
  obtain ⟨U, hU, h0, hψU⟩ := hψ
  have hana : AnalyticAt ℂ ψ 0 := hψU.analyticAt (hU.mem_nhds h0)
  have hnot0 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = 0 := by
    intro h0'
    have h1 : ord ψ = ⊤ := by
      rw [ord_congr_complex (h0'.mono fun z hz => (by simpa using hz : ψ z = (0 : ℂ → ℂ) z))]
      exact ord_zero_complex
    rw [hord] at h1
    exact ENat.natCast_ne_top d h1
  obtain ⟨m, g, hg_an, hg_ne, hfg⟩ := (hana.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot0
  obtain ⟨V, hV_nhds, hg_an_V⟩ := Filter.eventually_iff_exists_mem.mp hg_an.eventually_analyticAt
  obtain ⟨W, hWV, hWo, h0W⟩ := mem_nhds_iff.mp hV_nhds
  have hg_diff : DifferentiableOn ℂ g W := fun z hz =>
    (hg_an_V z (hWV hz)).differentiableAt.differentiableWithinAt
  have hcongr : ψ =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * g z :=
    hfg.mono fun z hz => by simpa [sub_zero, smul_eq_mul] using hz
  have hm : ord ψ = (m : ℕ∞) := by
    rw [ord_congr_complex hcongr, ord_pow_mul_of_ne_zero hWo h0W hg_diff hg_ne m]
  rw [hord] at hm
  have hmd : m = d := by exact_mod_cast hm.symm
  subst hmd
  exact ⟨g, hg_an.continuousAt, hg_ne, hcongr⟩

/-- Steps 9–12: if `ord f = j < ∞` then `f ∘ ψ` is not `O(|ξ|^{dj+1})`. -/
private theorem partD_upper {f ψ : ℂ → ℂ} {d j : ℕ} (hd : 1 ≤ d)
    (hf : SmoothNear f 0) (hfj : ord f = (j : ℕ∞))
    (hψ : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ ψ U)
    (hord : ord ψ = (d : ℕ∞))
    (hb : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖f (ψ t)‖ ≤ C * ‖t‖ ^ (d * j + 1)) :
    False := by
  obtain ⟨U, hU, h0, hfU⟩ := hf
  have hv : ∀ u w : ℕ, u + w < j → (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) 0 = 0 := by
    have h1 : (j : ℕ∞) ≤ ordScalar f := by rw [← ord_complex_eq, hfj]
    exact le_ordScalar_iff.mp h1
  set P := tpoly j (tcoef f j) with hP
  -- Step 11: `P ≢ 0`.
  obtain ⟨ζ0, hζ0⟩ : ∃ ζ0, P ζ0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hPz : P = 0 := funext hall
    have h1 : ((j + 1 : ℕ) : ℕ∞) ≤ ordScalar f := by
      rw [le_ordScalar_iff]
      intro u w huw
      rcases Nat.lt_or_ge (u + w) j with h | h
      · exact hv u w h
      · obtain rfl : w = j - u := by omega
        rw [← iter_tpoly_tcoef f (by omega : u ≤ j), ← hP, hPz, iter_zero_fn]
    rw [← ord_complex_eq, hfj] at h1
    have h2 : j + 1 ≤ j := by exact_mod_cast h1
    omega
  -- Step 10: Taylor remainder, bounds on `ψ`, factorisation of `ψ`.
  obtain ⟨Cg, δg, hCg, hδg, hgb⟩ := taylor_step hU h0 hfU j hv
  obtain ⟨Cψ, δψ, hCψ, hδψ, hψb⟩ := partA_mp (smoothNear_holo hψ) d (by rw [hord])
  obtain ⟨h, hhc, hh0, hfac⟩ := psi_factor hψ hord
  obtain ⟨C1, δ1, hC1, hδ1, hb1⟩ := hb
  obtain ⟨U', hU', h0', hψU'⟩ := hψ
  have hψc : ContinuousAt ψ 0 :=
    (hψU'.differentiableAt (hU'.mem_nhds h0')).continuousAt
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_pow_nat_eq (ζ0 / h 0) (by omega : 0 < d)
  have hw0ζ : w0 ^ d * h 0 = ζ0 := by rw [hw0, div_mul_cancel₀ _ hh0]
  -- the path `ξ(s) = s w0`
  have hξ : Filter.Tendsto (fun s : ℝ => (s : ℂ) * w0) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have : Filter.Tendsto (fun s : ℝ => (s : ℂ) * w0) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) * w0)) :=
      (Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds
    simpa using this.mono_left nhdsWithin_le_nhds
  have hψ0' : ψ 0 = 0 := by
    have := hfac.self_of_nhds
    simpa [zero_pow (by omega : d ≠ 0)] using this
  have hψξ : Filter.Tendsto (fun s : ℝ => ψ ((s : ℂ) * w0)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have := hψc.tendsto.comp hξ
    rwa [hψ0'] at this
  set K : ℝ := C1 * ‖w0‖ ^ (d * j + 1) + Cg * Cψ ^ (j + 1) * ‖w0‖ ^ (d * (j + 1)) with hK
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ‖P (w0 ^ d * h ((s : ℂ) * w0))‖ ≤ s * K := by
    have e1 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (s : ℂ) * w0 ∈ disc (min (min δψ δ1) 1) :=
      hξ (Metric.ball_mem_nhds 0 (by positivity))
    have e2 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ψ ((s : ℂ) * w0) ∈ disc δg :=
      hψξ (Metric.ball_mem_nhds 0 hδg)
    have e3 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ψ ((s : ℂ) * w0) = ((s : ℂ) * w0) ^ d * h ((s : ℂ) * w0) :=
      hξ hfac
    have e4 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < s := self_mem_nhdsWithin
    have e5 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ≤ 1 :=
      Filter.mem_of_superset (nhdsWithin_le_nhds (Iic_mem_nhds one_pos)) fun s hs => hs
    filter_upwards [e1, e2, e3, e4, e5] with s hs1 hs2 hs3 hs4 hs5
    set ξ : ℂ := (s : ℂ) * w0 with hξdef
    have hnξ : ‖ξ‖ = s * ‖w0‖ := by
      rw [hξdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs4.le]
    have hξlt : ‖ξ‖ < min (min δψ δ1) 1 := by simpa [disc] using hs1
    have hξψ : ξ ∈ disc δψ := by
      simp only [disc, Metric.mem_ball, dist_zero_right]
      exact hξlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hξ1 : ξ ∈ disc δ1 := by
      simp only [disc, Metric.mem_ball, dist_zero_right]
      exact hξlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hq : ψ ξ = ((s ^ d : ℝ) : ℂ) * (w0 ^ d * h ξ) := by
      rw [hs3, hξdef]; push_cast; ring
    have hPψ : ‖P (ψ ξ)‖ = s ^ (d * j) * ‖P (w0 ^ d * h ξ)‖ := by
      rw [hq, hP, tpoly_smul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← pow_mul]
    have hr := hgb (ψ ξ) hs2
    have hψ' := hψb ξ hξψ
    have hf1 := hb1 ξ hξ1
    have tri : ‖P (ψ ξ)‖ ≤ ‖f (ψ ξ)‖ + ‖f (ψ ξ) - P (ψ ξ)‖ := by
      have := norm_sub_le (f (ψ ξ)) (f (ψ ξ) - P (ψ ξ))
      rwa [sub_sub_cancel] at this
    have hψpow : ‖ψ ξ‖ ^ (j + 1) ≤ (Cψ * (s * ‖w0‖) ^ d) ^ (j + 1) := by
      rw [← hnξ]; exact pow_le_pow_left₀ (norm_nonneg _) hψ' _
    have hsd : s ^ d ≤ s := pow_le_of_le_one hs4.le hs5 (by omega)
    have hA : 0 < s ^ (d * j) := pow_pos hs4 _
    have b1 : C1 * ‖ξ‖ ^ (d * j + 1) = s ^ (d * j) * (s * (C1 * ‖w0‖ ^ (d * j + 1))) := by
      rw [hnξ]; ring
    have b2 : Cg * (Cψ * (s * ‖w0‖) ^ d) ^ (j + 1) =
        s ^ (d * j) * (s ^ d * (Cg * Cψ ^ (j + 1) * ‖w0‖ ^ (d * (j + 1)))) := by
      ring
    have hK2 : 0 ≤ Cg * Cψ ^ (j + 1) * ‖w0‖ ^ (d * (j + 1)) := by positivity
    have key : s ^ (d * j) * ‖P (w0 ^ d * h ξ)‖ ≤ s ^ (d * j) * (s * K) := by
      rw [← hPψ]
      calc ‖P (ψ ξ)‖ ≤ ‖f (ψ ξ)‖ + ‖f (ψ ξ) - P (ψ ξ)‖ := tri
        _ ≤ C1 * ‖ξ‖ ^ (d * j + 1) + Cg * (Cψ * (s * ‖w0‖) ^ d) ^ (j + 1) := by
          exact add_le_add hf1 (hr.trans (mul_le_mul_of_nonneg_left hψpow hCg.le))
        _ = s ^ (d * j) * (s * (C1 * ‖w0‖ ^ (d * j + 1)) +
              s ^ d * (Cg * Cψ ^ (j + 1) * ‖w0‖ ^ (d * (j + 1)))) := by rw [b1, b2]; ring
        _ ≤ s ^ (d * j) * (s * (C1 * ‖w0‖ ^ (d * j + 1)) +
              s * (Cg * Cψ ^ (j + 1) * ‖w0‖ ^ (d * (j + 1)))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsd hK2)) hA.le
        _ = s ^ (d * j) * (s * K) := by rw [hK]; ring
    exact le_of_mul_le_mul_left key hA
  -- Step 12: let `s → 0`.
  have hlim1 : Filter.Tendsto (fun s : ℝ => ‖P (w0 ^ d * h ((s : ℂ) * w0))‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖P ζ0‖) := by
    have hPc : Continuous P := (contDiff_tpoly j (tcoef f j)).continuous
    have hh : Filter.Tendsto (fun s : ℝ => h ((s : ℂ) * w0)) (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) :=
      hhc.tendsto.comp hξ
    have := ((hPc.tendsto _).comp (hh.const_mul (w0 ^ d))).norm
    rwa [hw0ζ] at this
  have hlim2 : Filter.Tendsto (fun s : ℝ => s * K) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Filter.Tendsto (fun s : ℝ => s * K) (𝓝 (0 : ℝ)) (𝓝 (0 * K)) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hle : ‖P ζ0‖ ≤ 0 := le_of_tendsto_of_tendsto hlim1 hlim2 hev
  exact hζ0 (norm_le_zero_iff.mp hle)

private theorem dmul_top {a : ℕ∞} (h : a ≠ 0) : a * ⊤ = ⊤ := by
  first
  | exact ENat.mul_top h



private theorem partD_scalar {ψ : ℂ → ℂ} {d : ℕ}
    (hψ : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ ψ U)
    (hψ0 : ψ 0 = 0) (hd : 1 ≤ d) (hord : ord ψ = (d : ℕ∞)) {f : ℂ → ℂ} (hf : SmoothNear f 0) :
    ord (f ∘ ψ) = (d : ℕ∞) * ord f := by
  have hsm := smoothNear_comp_holo hf hψ hψ0
  have hψb := partA_mp (smoothNear_holo hψ) d (by rw [hord])
  have hge : ∀ n : ℕ, (n : ℕ∞) ≤ ord f → ((d * n : ℕ) : ℕ∞) ≤ ord (f ∘ ψ) := fun n hn =>
    partA_mpr hsm _ (comp_bound (f := f) (ψ := ψ) hd (partA_mp hf n hn) hψb)
  by_cases htop : ord f = ⊤
  · have hd0 : (d : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [htop, dmul_top hd0]
    refine top_le_iff.mp (le_ord_of_forall_nat fun m _ => ?_)
    exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_left m hd)).trans (hge m (by rw [htop]; exact le_top))
  · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hj]
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hlt' : ((d * j : ℕ) : ℕ∞) < ord (f ∘ ψ) := by push_cast; exact hlt
      have hle : ((d * j + 1 : ℕ) : ℕ∞) ≤ ord (f ∘ ψ) := by
        have := Order.add_one_le_of_lt hlt'
        exact_mod_cast this
      exact partD_upper hd hf hj.symm hψ hord (partA_mp hsm (d * j + 1) hle)
    · have := hge j hj.le
      push_cast at this
      exact this

private theorem partD {ψ : ℂ → ℂ} {d : ℕ}
    (hψ : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ ψ U)
    (hψ0 : ψ 0 = 0) (hd : 1 ≤ d) (hord : ord ψ = (d : ℕ∞)) :
    (∀ {f : ℂ → ℂ}, SmoothNear f 0 → ord (f ∘ ψ) = (d : ℕ∞) * ord f) ∧
      (∀ {m : ℕ} {f : ℂ → Cn m}, SmoothNear f 0 → ord (f ∘ ψ) = (d : ℕ∞) * ord f) := by
  have hscalar : ∀ {f : ℂ → ℂ}, SmoothNear f 0 → ord (f ∘ ψ) = (d : ℕ∞) * ord f :=
    fun hf => partD_scalar hψ hψ0 hd hord hf
  refine ⟨hscalar, fun {m} {f} hf => ?_⟩
  obtain ⟨V, hV, h0V, hfV⟩ := hf
  have hcomp : ∀ i : Fin m, ordScalar (fun t => (f ∘ ψ) t i) =
      (d : ℕ∞) * ordScalar (fun t => f t i) := fun i =>
    hscalar (f := fun t => f t i) ⟨V, hV, h0V,
      ((EuclideanSpace.proj i : Cn m →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hfV⟩
  rw [ord_cn_eq, ord_cn_eq]
  simp_rw [hcomp]
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · have hd0 : (d : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    simp only [iInf_of_empty]
    exact (dmul_top hd0).symm
  · obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin m => ordScalar (fun t => f t i))
    apply le_antisymm
    · rw [← hi0]; exact iInf_le (fun i : Fin m => (d : ℕ∞) * ordScalar (fun t => f t i)) i0
    · exact le_iInf fun i => by gcongr; exact iInf_le _ i

/-! ### Part (e): pullback along a holomorphic curve -/

private theorem coord_holo {n : ℕ} {γ : ℂ → Cn n} {U : Set ℂ} (hγ : DifferentiableOn ℂ γ U)
    (i : Fin n) : DifferentiableOn ℂ (fun t => γ t i) U :=
  (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp_differentiableOn hγ

/-- Second half of (e): `|γ(t)| ≤ C |t|^m` for `m ≤ ord γ` (part (a) coordinatewise). -/
private theorem partE_bound {n : ℕ} {γ : ℂ → Cn n}
    (hγ : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U) (m : ℕ)
    (hm : (m : ℕ∞) ≤ ord γ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖γ t‖ ≤ C * ‖t‖ ^ m := by
  obtain ⟨U, hU, h0, hγU⟩ := hγ
  rw [ord_cn_eq] at hm
  have hex : ∀ i : Fin n, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ‖γ t i‖ ≤ C * ‖t‖ ^ m := by
    intro i
    obtain ⟨C, δ, hC, hδ, hb⟩ :=
      partA_mp (⟨U, hU, h0, ((coord_holo hγU i).contDiffOn hU).restrict_scalars ℝ⟩ :
        SmoothNear (fun t => γ t i) 0) m
        (by rw [ord_complex_eq]; exact hm.trans (iInf_le _ i))
    exact ⟨C, hC, Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun t ht => hb t ht⟩
  choose C hC hev using hex
  have hall : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, ‖γ t i‖ ≤ C i * ‖t‖ ^ m := Filter.eventually_all.mpr hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨∑ i, C i + 1, δ,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hC i).le) one_pos, hδ,
    fun t ht => ?_⟩
  have hb := hball (show dist t 0 < δ from ht)
  calc ‖γ t‖ = ‖∑ i, γ t i • (Cn.e i : Cn n)‖ := by conv_lhs => rw [Cn.eq_sum_smul_e (γ t)]
    _ ≤ ∑ i, ‖γ t i • (Cn.e i : Cn n)‖ := norm_sum_le _ _
    _ = ∑ i, ‖γ t i‖ := by simp [norm_smul, Cn.e]
    _ ≤ ∑ i, C i * ‖t‖ ^ m := Finset.sum_le_sum fun i _ => hb i
    _ = (∑ i, C i) * ‖t‖ ^ m := by rw [Finset.sum_mul]
    _ ≤ (∑ i, C i + 1) * ‖t‖ ^ m := by gcongr; linarith

private theorem partE {n : ℕ} {γ : ℂ → Cn n}
    (hγ : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U) (hγ0 : γ 0 = 0) :
    (∀ {F : Cn n → ℂ},
        (∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧ ContDiffOn ℝ ∞ F V) →
        F 0 = 0 → ord γ ≤ ord (F ∘ γ)) ∧
      (∀ m : ℕ, (m : ℕ∞) ≤ ord γ →
        ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖γ t‖ ≤ C * ‖t‖ ^ m) := by
  refine ⟨fun {F} hF hF0 => ?_, fun m hm => partE_bound hγ m hm⟩
  obtain ⟨U, hU, h0U, hγU⟩ := hγ
  obtain ⟨V, hV, h0V, hFV⟩ := hF
  have hγs : ContDiffOn ℝ ∞ γ U := (hγU.contDiffOn hU).restrict_scalars ℝ
  have hFγ : SmoothNear (F ∘ γ) 0 :=
    ⟨U ∩ γ ⁻¹' V, hγs.continuousOn.isOpen_inter_preimage hU hV,
      ⟨h0U, show γ 0 ∈ V by rw [hγ0]; exact h0V⟩,
      hFV.comp (hγs.mono Set.inter_subset_left) fun _ hx => hx.2⟩
  have hFat : ContDiffAt ℝ ∞ F 0 := hFV.contDiffAt (hV.mem_nhds h0V)
  have hfc : ContinuousAt (fderiv ℝ F) 0 := hFat.continuousAt_fderiv (by simp)
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.continuousAt_iff.mp hfc 1 one_pos
  obtain ⟨δ2, hδ2, hball2⟩ := Metric.isOpen_iff.mp hV 0 h0V
  set δF := min δ1 δ2
  have hδF : 0 < δF := lt_min hδ1 hδ2
  set CF : ℝ := ‖fderiv ℝ F 0‖ + 1
  have hCF : 0 < CF := by positivity
  have hFb : ∀ z ∈ Metric.ball (0 : Cn n) δF, ‖F z‖ ≤ CF * ‖z‖ := by
    intro z hz
    have hsub : Metric.ball (0 : Cn n) δF ⊆ V := fun w hw =>
      hball2 (Metric.ball_subset_ball (min_le_right _ _) hw)
    have hdiff : ∀ w ∈ Metric.ball (0 : Cn n) δF, DifferentiableAt ℝ F w := fun w hw =>
      (hFV.contDiffAt (hV.mem_nhds (hsub hw))).differentiableAt (by simp)
    have hbd : ∀ w ∈ Metric.ball (0 : Cn n) δF, ‖fderiv ℝ F w‖ ≤ CF := fun w hw => by
      have hw1 : dist w 0 < δ1 := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)
      have hd1 := hball1 hw1
      rw [dist_eq_norm] at hd1
      have hsubn := norm_sub_norm_le (fderiv ℝ F w) (fderiv ℝ F 0)
      linarith
    have hmv := (convex_ball (0 : Cn n) δF).norm_image_sub_le_of_norm_fderiv_le
      hdiff hbd (Metric.mem_ball_self hδF) hz
    simpa [hF0] using hmv
  refine le_ord_of_forall_nat fun m hm => ?_
  rcases m with _ | m
  · simp
  · obtain ⟨Cγ, δγ, hCγ, hδγ, hbγ⟩ := partE_bound ⟨U, hU, h0U, hγU⟩ (m + 1) hm
    refine partA_mpr hFγ (m + 1)
      ⟨CF * Cγ, min δγ (min 1 (δF / (Cγ + 1))), by positivity,
        lt_min hδγ (lt_min one_pos (by positivity)), fun t ht => ?_⟩
    have ht' : ‖t‖ < min δγ (min 1 (δF / (Cγ + 1))) := by simpa [disc] using ht
    have h1 : ‖t‖ < δγ := ht'.trans_le (min_le_left _ _)
    have h2 : ‖t‖ < 1 := ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : ‖t‖ < δF / (Cγ + 1) := ht'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hγt : ‖γ t‖ ≤ Cγ * ‖t‖ ^ (m + 1) :=
      hbγ t (by simp only [disc, Metric.mem_ball, dist_zero_right]; exact h1)
    have hpow : ‖t‖ ^ (m + 1) ≤ ‖t‖ :=
      pow_le_of_le_one (norm_nonneg _) h2.le (Nat.succ_ne_zero m)
    have hγδ : γ t ∈ Metric.ball (0 : Cn n) δF := by
      rw [Metric.mem_ball, dist_zero_right]
      have h4 : (Cγ + 1) * ‖t‖ < δF := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at h3
      calc ‖γ t‖ ≤ Cγ * ‖t‖ ^ (m + 1) := hγt
        _ ≤ Cγ * ‖t‖ := by gcongr
        _ ≤ (Cγ + 1) * ‖t‖ := by nlinarith [norm_nonneg t]
        _ < δF := h4
    calc ‖(F ∘ γ) t‖ = ‖F (γ t)‖ := rfl
      _ ≤ CF * ‖γ t‖ := hFb (γ t) hγδ
      _ ≤ CF * (Cγ * ‖t‖ ^ (m + 1)) := by gcongr
      _ = (CF * Cγ) * ‖t‖ ^ (m + 1) := by ring

/-- [c87:aux:W6-order-props] Characterization of vanishing order by polynomial decay, derivative bounds, algebraic and composition rules, and curve pullback bounds. -/
theorem ordProps :
    (∀ {f : ℂ → ℂ}, SmoothNear f 0 → ∀ k : ℕ,
      ((k : ℕ∞) ≤ ord f ↔
        ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖f t‖ ≤ C * ‖t‖ ^ k)) ∧
    (∀ {f : ℂ → ℂ}, SmoothNear f 0 → ∀ k : ℕ, (k : ℕ∞) ≤ ord f →
      (1 ≤ k →
        ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
          ∀ t ∈ disc δ, ‖dzDir (1 : ℂ) f t‖ ≤ C * ‖t‖ ^ (k - 1)) ∧
      (2 ≤ k →
        ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
          ∀ t ∈ disc δ, ‖dzDir (1 : ℂ) (dzbarDir (1 : ℂ) f) t‖ ≤ C * ‖t‖ ^ (k - 2))) ∧
    (∀ {f g : ℂ → ℂ}, SmoothNear f 0 → SmoothNear g 0 →
      min (ord f) (ord g) ≤ ord (fun t => f t + g t)) ∧
    (∀ {f h : ℂ → ℂ}, SmoothNear f 0 → SmoothNear h 0 →
      ord f ≤ ord (fun t => h t * f t) ∧
      (h 0 ≠ 0 → ord (fun t => h t * f t) = ord f)) ∧
    (∀ {ψ : ℂ → ℂ} {d : ℕ},
      (∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ ψ U) →
      ψ 0 = 0 → 1 ≤ d → ord ψ = (d : ℕ∞) →
      (∀ {f : ℂ → ℂ}, SmoothNear f 0 → ord (f ∘ ψ) = (d : ℕ∞) * ord f) ∧
      (∀ {m : ℕ} {f : ℂ → Cn m}, SmoothNear f 0 → ord (f ∘ ψ) = (d : ℕ∞) * ord f)) ∧
    (∀ {n : ℕ} {γ : ℂ → Cn n},
      (∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U) →
      γ 0 = 0 →
      (∀ {F : Cn n → ℂ},
        (∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧ ContDiffOn ℝ ∞ F V) →
        F 0 = 0 → ord γ ≤ ord (F ∘ γ)) ∧
      (∀ m : ℕ, (m : ℕ∞) ≤ ord γ →
        ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ disc δ, ‖γ t‖ ≤ C * ‖t‖ ^ m)) :=
  ⟨fun hf k => partA hf k, fun hf k hk => partB hf k hk, fun hf hg => partC_add hf hg,
    fun hf hh => partC_mul hf hh, fun hψ hψ0 hd hord => partD hψ hψ0 hd hord,
    fun hγ hγ0 => partE hγ hγ0⟩

end Catlin.C87.W6
