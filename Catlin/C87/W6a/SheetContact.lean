import Catlin.C87.W6a.Ord
import Catlin.C87.W6a.OrdProps
import Catlin.C87.W6a.PlaneChart
import Catlin.Cited.ImplicitFunctionHolomorphic
import Catlin.Cited.Taylor
import Catlin.Standard.Holomorphic.WirtingerChainParam

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87.W6

private noncomputable def joinTUCLM (n q : ℕ) :
    Cn (q - 1) × ℂ × Cn (n - q) →L[ℂ] Cn n :=
  { toLinearMap :=
      { toFun := fun p => joinTU (n := n) (q := q) p.1 p.2.1 p.2.2
        map_add' := fun p₁ p₂ => by
          by_cases hcond : 1 ≤ q ∧ q ≤ n
          · apply Cn.ext
            intro k
            simp only [joinTU, dite_eq_left hcond, Cn.mk_apply, Prod.fst_add, Prod.snd_add,
              PiLp.add_apply]
            split_ifs <;> simp
          · simp [joinTU, hcond]
        map_smul' := fun c p => by
          by_cases hcond : 1 ≤ q ∧ q ≤ n
          · apply Cn.ext
            intro k
            simp only [joinTU, dite_eq_left hcond, Cn.mk_apply, Prod.smul_fst, Prod.smul_snd,
              PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp
          · simp [joinTU, hcond] }
    cont := by
      by_cases hcond : 1 ≤ q ∧ q ≤ n
      · have heq : (fun p : Cn (q - 1) × ℂ × Cn (n - q) =>
            joinTU (n := n) (q := q) p.1 p.2.1 p.2.2) =
            WithLp.toLp 2 ∘ fun p : Cn (q - 1) × ℂ × Cn (n - q) =>
              fun k : Fin n =>
                if hk1 : k.val < q - 1 then p.1 ⟨k.val, hk1⟩
                else if hk2 : k.val = q - 1 then p.2.1
                else p.2.2 ⟨k.val - q, by omega⟩ := by
          funext p
          apply Cn.ext
          intro k
          rw [joinTU, dite_eq_left hcond]
          rfl
        rw [heq]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp (continuous_pi fun k => ?_)
        split_ifs with hk1 hk2
        · exact ((PiLp.continuous_apply 2 (fun _ : Fin (q - 1) => ℂ) ⟨k.val, hk1⟩).comp
            continuous_fst)
        · exact continuous_fst.comp continuous_snd
        · exact ((PiLp.continuous_apply 2 (fun _ : Fin (n - q) => ℂ)
            ⟨k.val - q, by omega⟩).comp (continuous_snd.comp continuous_snd))
      · have heq : (fun p : Cn (q - 1) × ℂ × Cn (n - q) =>
            joinTU (n := n) (q := q) p.1 p.2.1 p.2.2) = fun _ => 0 := by
          funext p
          simp [joinTU, hcond]
        rw [heq]
        exact continuous_const }

private noncomputable def col0CLM (n q : ℕ) : Cn (q - 1) →L[ℂ] Cn (Nq n q) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => planeParamOfMatrix fun i j => if j.val = 0 then s i else 0
      map_add' := fun s₁ s₂ => by
        apply Cn.ext
        intro k
        simp only [planeParamOfMatrix, Cn.mk_apply, PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c s => by
        apply Cn.ext
        intro k
        simp only [planeParamOfMatrix, Cn.mk_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

private theorem planeCoeff_add {n q : ℕ} (a b : Cn (Nq n q)) (i : Fin (q - 1))
    (j : Fin (n + 1 - q)) :
    planeCoeff (a + b) i j = planeCoeff a i j + planeCoeff b i j := rfl

private theorem planeCoeff_col0CLM_zero {n q : ℕ} (hqn : q ≤ n) (s : Cn (q - 1))
    (i : Fin (q - 1)) :
    planeCoeff (col0CLM n q s) i ⟨0, by omega⟩ = s i := by
  let M : Matrix (Fin (q - 1)) (Fin (n + 1 - q)) ℂ := fun i j => if j.val = 0 then s i else 0
  have hcol : col0CLM n q s = planeParamOfMatrix M := rfl
  rw [hcol, planeCoeff_planeParamOfMatrix]
  simp [M]

private theorem planeCoeff_col0CLM_succ {n q : ℕ} (hqn : q ≤ n) (s : Cn (q - 1))
    (i : Fin (q - 1)) (l : Fin (n - q)) :
    planeCoeff (col0CLM n q s) i ⟨l.val + 1, by omega⟩ = 0 := by
  let M : Matrix (Fin (q - 1)) (Fin (n + 1 - q)) ℂ := fun i j => if j.val = 0 then s i else 0
  have hcol : col0CLM n q s = planeParamOfMatrix M := rfl
  rw [hcol, planeCoeff_planeParamOfMatrix]
  simp [M]

private theorem norm_col0CLM_eq {n q : ℕ} (hqn : q ≤ n) (s : Cn (q - 1)) :
    ‖col0CLM n q s‖ = ‖s‖ := by
  have hsq : ‖col0CLM n q s‖ ^ 2 = ‖s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ k : Fin (Nq n q), ‖(col0CLM n q s) k‖ ^ 2) =
        ∑ p : Fin (q - 1) × Fin (n + 1 - q),
          ‖if p.2.val = 0 then s p.1 else 0‖ ^ 2 := by
      refine Fintype.sum_equiv finProdFinEquiv.symm
        (fun k => ‖(col0CLM n q s) k‖ ^ 2)
        (fun p => ‖if p.2.val = 0 then s p.1 else 0‖ ^ 2)
        (fun k => rfl)
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n + 1 - q))]
    · simp
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  nlinarith [norm_nonneg (col0CLM n q s), norm_nonneg s]

private noncomputable def cToCn1 : ℂ ≃L[ℂ] Cn 1 :=
  { toFun := fun z => Cn.mk fun _ => z
    invFun := fun v => v 0
    map_add' := fun z₁ z₂ => by apply Cn.ext; intro _; simp
    map_smul' := fun c z => by apply Cn.ext; intro _; simp
    left_inv := fun _ => rfl
    right_inv := fun v => by apply Cn.ext; intro i; fin_cases i; rfl
    continuous_toFun :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℂ)).comp (continuous_pi fun _ => continuous_id)
    continuous_invFun := PiLp.continuous_apply 2 (fun _ : Fin 1 => ℂ) 0 }

private theorem differentiableOn_prod_contDiffOn_real {m : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {V : Set (ℂ × Cn m)} (hV : IsOpen V) {g : ℂ × Cn m → G} (hg : DifferentiableOn ℂ g V) :
    ContDiffOn ℝ ∞ g V := by
  let e : (ℂ × Cn m) ≃L[ℂ] (Cn 1 × Cn m) :=
    cToCn1.prodCongr (ContinuousLinearEquiv.refl ℂ (Cn m))
  let V' : Set (Cn 1 × Cn m) := e.symm ⁻¹' V
  have hV' : IsOpen V' := hV.preimage e.symm.continuous
  have hg' : DifferentiableOn ℂ (g ∘ e.symm) V' :=
    hg.comp e.symm.differentiableOn fun _ hy => hy
  have hc' : ContDiffOn ℝ ∞ (g ∘ e.symm) V' := hg'.contDiffOn_real_param hV' le_rfl
  have heq : g = (g ∘ e.symm) ∘ e := funext fun x => by simp
  rw [heq]
  exact hc'.comp ((e : (ℂ × Cn m) →L[ℂ] (Cn 1 × Cn m)).restrictScalars ℝ).contDiff.contDiffOn
    fun x hx => by simp [V', hx]

private noncomputable def toC : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  { toFun := fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
    invFun := fun z => WithLp.toLp 2 ![z.re, z.im]
    map_add' := fun x y => by simp [PiLp.add_apply]; ring
    map_smul' := fun r x => by simp [PiLp.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    left_inv := fun x => by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      ext i
      fin_cases i <;> simp
    right_inv := fun z => by simp [Complex.re_add_im]
    continuous_toFun :=
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
        ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mul
          continuous_const)
    continuous_invFun :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        (continuous_pi fun i => by
          fin_cases i
          · exact Complex.continuous_re
          · exact Complex.continuous_im) }

private theorem norm_toC (x : EuclideanSpace ℝ (Fin 2)) : ‖toC x‖ = ‖x‖ := by
  have hsq : ‖toC x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [toC]
    ring
  nlinarith [norm_nonneg (toC x), norm_nonneg x]

private theorem toC_single_zero : toC (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
  simp [toC]

private theorem toC_single_one : toC (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = Complex.I := by
  simp [toC]

private theorem realPartial_comp_toC_zero {φ : ℂ → ℂ} {y : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ (toC y)) :
    realPartial (0 : Fin 2) (fun x => φ (toC x)) y =
      dzDir (1 : ℂ) φ (toC y) + dzbarDir (1 : ℂ) φ (toC y) := by
  have hchain : fderiv ℝ (fun x => φ (toC x)) y =
      (fderiv ℝ φ (toC y)).comp (toC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    (hφ.hasFDerivAt.comp y (toC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt).fderiv
  rw [realPartial, hchain, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (toC y) (toC (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = _
  rw [toC_single_zero, dzDir_add_dzbarDir]

private theorem realPartial_comp_toC_one {φ : ℂ → ℂ} {y : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ (toC y)) :
    realPartial (1 : Fin 2) (fun x => φ (toC x)) y =
      Complex.I * dzDir (1 : ℂ) φ (toC y) + (-Complex.I) * dzbarDir (1 : ℂ) φ (toC y) := by
  have hchain : fderiv ℝ (fun x => φ (toC x)) y =
      (fderiv ℝ φ (toC y)).comp (toC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    (hφ.hasFDerivAt.comp y (toC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt).fderiv
  rw [realPartial, hchain, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (toC y) (toC (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) = _
  rw [toC_single_one]
  simp only [dzDir, dzbarDir]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem realPartial_congr_nhds {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : g₁ =ᶠ[𝓝 x] g₂) (i : Fin 2) :
    realPartial i g₁ x = realPartial i g₂ x := by
  simp only [realPartial, h.fderiv_eq]

private theorem iterate_realPartial_congr (i : Fin 2) :
    ∀ (k : ℕ) {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)},
      g₁ =ᶠ[𝓝 x] g₂ → (realPartial i)^[k] g₁ =ᶠ[𝓝 x] (realPartial i)^[k] g₂
  | 0, _, _, _, h => h
  | k + 1, g₁, g₂, x, h => by
    simp only [Function.iterate_succ_apply']
    exact (iterate_realPartial_congr i k h).eventually_nhds.mono fun y hy =>
      realPartial_congr_nhds hy i

private theorem smoothNear_realPartial {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hg : SmoothNear g x) (i : Fin 2) :
    SmoothNear (realPartial i g) x := by
  obtain ⟨U, hU, hx, hgU⟩ := hg
  refine ⟨U, hU, hx, ?_⟩
  have heq : realPartial i g = rdir (EuclideanSpace.single i 1) g := rfl
  rw [heq]
  exact rdir_contDiffOn_top hgU hU _

private theorem iterate_realPartial_add (i : Fin 2) :
    ∀ (k : ℕ) {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)},
      SmoothNear g₁ x → SmoothNear g₂ x →
      (realPartial i)^[k] (fun y => g₁ y + g₂ y) =ᶠ[𝓝 x]
        fun y => (realPartial i)^[k] g₁ y + (realPartial i)^[k] g₂ y
  | 0, _, _, _, _, _ => Filter.EventuallyEq.rfl
  | k + 1, g₁, g₂, x, hg₁, hg₂ => by
    obtain ⟨U₁, hU₁, hx₁, h₁⟩ := hg₁
    obtain ⟨U₂, hU₂, hx₂, h₂⟩ := hg₂
    have hev1 : realPartial i (fun y => g₁ y + g₂ y) =ᶠ[𝓝 x]
        fun y => realPartial i g₁ y + realPartial i g₂ y := by
      refine Filter.eventually_of_mem ((hU₁.inter hU₂).mem_nhds ⟨hx₁, hx₂⟩) fun y hy => ?_
      have hd₁ : DifferentiableAt ℝ g₁ y := (h₁.contDiffAt (hU₁.mem_nhds hy.1)).differentiableAt (by simp)
      have hd₂ : DifferentiableAt ℝ g₂ y := (h₂.contDiffAt (hU₂.mem_nhds hy.2)).differentiableAt (by simp)
      exact rdir_add hd₁ hd₂ (EuclideanSpace.single i 1)
    have hsm1 : SmoothNear (realPartial i g₁) x := smoothNear_realPartial ⟨U₁, hU₁, hx₁, h₁⟩ i
    have hsm2 : SmoothNear (realPartial i g₂) x := smoothNear_realPartial ⟨U₂, hU₂, hx₂, h₂⟩ i
    simp only [Function.iterate_succ_apply]
    exact (iterate_realPartial_congr i k hev1).trans (iterate_realPartial_add i k hsm1 hsm2)

private theorem iterate_realPartial_const_mul (i : Fin 2) (c : ℂ) :
    ∀ (k : ℕ) {g : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)},
      SmoothNear g x →
      (realPartial i)^[k] (fun y => c * g y) =ᶠ[𝓝 x]
        fun y => c * (realPartial i)^[k] g y
  | 0, _, _, _ => Filter.EventuallyEq.rfl
  | k + 1, g, x, hg => by
    obtain ⟨U, hU, hx, hgU⟩ := hg
    have hev1 : realPartial i (fun y => c * g y) =ᶠ[𝓝 x] fun y => c * realPartial i g y := by
      refine Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ?_
      have hd : DifferentiableAt ℝ g y := (hgU.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      exact rdir_const_mul hd c (EuclideanSpace.single i 1)
    have hsm : SmoothNear (realPartial i g) x := smoothNear_realPartial ⟨U, hU, hx, hgU⟩ i
    simp only [Function.iterate_succ_apply]
    exact (iterate_realPartial_congr i k hev1).trans (iterate_realPartial_const_mul i c k hsm)

private theorem smoothNear_comp_toC {φ : ℂ → ℂ} (hφ : SmoothNear φ 0) :
    SmoothNear (fun y => φ (toC y)) 0 := by
  obtain ⟨U, hU, h0, hφU⟩ := hφ
  refine ⟨toC ⁻¹' U, hU.preimage toC.continuous, by simpa using h0, ?_⟩
  exact hφU.comp (toC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).contDiff.contDiffOn fun _ hy => hy

private theorem natCast_le_infty' (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast le_top

private theorem iter_dzDir_comm_0 {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (h0 : (0 : ℂ) ∈ U) (u w : ℕ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (dzDir (1 : ℂ) f)) 0 =
      (dzDir (1 : ℂ))^[u + 1] ((dzbarDir (1 : ℂ))^[w] f) 0 := by
  have h := wirtDir_dzDir_on (fun _ : Fin 1 => (1 : ℂ)) 0 (fun _ => u) (fun _ => w) hf hU
    (natCast_le_infty' _) h0
  have hL : wirtDir (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w) (dzDir (1 : ℂ) f) =
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (dzDir (1 : ℂ) f)) := rfl
  have hR : wirtDir (fun _ : Fin 1 => (1 : ℂ)) ((fun _ => u) + Pi.single 0 1) (fun _ => w) f =
      (dzDir (1 : ℂ))^[u + 1] ((dzbarDir (1 : ℂ))^[w] f) := rfl
  rw [hL, hR] at h
  exact h

private theorem realPartial_iter_vanish :
    ∀ (k : ℕ) {φ : ℂ → ℂ}, SmoothNear φ 0 →
      (∀ u w : ℕ, u + w ≤ k → (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] φ) 0 = 0) →
      ∀ a b : ℕ, a + b ≤ k →
        (realPartial 0)^[a] ((realPartial 1)^[b] (fun y => φ (toC y))) 0 = 0
  | 0, φ, _, hvan, a, b, hab => by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simpa using hvan 0 0 (by omega)
  | k + 1, φ, hφ, hvan, a, b, hab => by
    have hφ1 : SmoothNear (dzDir (1 : ℂ) φ) 0 := SmoothNear.dzDir hφ 1
    have hφ2 : SmoothNear (dzbarDir (1 : ℂ) φ) 0 := SmoothNear.dzbarDir hφ 1
    obtain ⟨U, hU, h0U, hφU⟩ := hφ
    have hvan1 : ∀ u w : ℕ, u + w ≤ k →
        (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (dzDir (1 : ℂ) φ)) 0 = 0 := fun u w huw => by
      rw [iter_dzDir_comm_0 hU hφU h0U]
      exact hvan (u + 1) w (by omega)
    have hvan2 : ∀ u w : ℕ, u + w ≤ k →
        (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (dzbarDir (1 : ℂ) φ)) 0 = 0 := fun u w huw => by
      rw [← Function.iterate_succ_apply]
      exact hvan u (w + 1) (by omega)
    rcases b with _ | b
    · rcases a with _ | a
      · simpa using hvan 0 0 (by omega)
      · simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
        have hev : realPartial 0 (fun y => φ (toC y)) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))]
            fun y => dzDir (1 : ℂ) φ (toC y) + dzbarDir (1 : ℂ) φ (toC y) := by
          refine Filter.eventually_of_mem ((hU.preimage toC.continuous).mem_nhds (by simpa using h0U))
            fun y hy => ?_
          have hd : DifferentiableAt ℝ φ (toC y) :=
            (hφU.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
          exact realPartial_comp_toC_zero hd
        have hc := (iterate_realPartial_congr 0 a hev).trans
          (iterate_realPartial_add 0 a (smoothNear_comp_toC hφ1) (smoothNear_comp_toC hφ2))
        rw [hc.self_of_nhds]
        dsimp only
        have hz1 := realPartial_iter_vanish k hφ1 hvan1 a 0 (by omega)
        have hz2 := realPartial_iter_vanish k hφ2 hvan2 a 0 (by omega)
        simp only [Function.iterate_zero, id_eq] at hz1 hz2
        rw [hz1, hz2, add_zero]
    · rw [show (realPartial 1)^[b + 1] (fun y => φ (toC y)) =
          (realPartial 1)^[b] (realPartial 1 (fun y => φ (toC y))) from Function.iterate_succ_apply _ _ _]
      have hev : realPartial 1 (fun y => φ (toC y)) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))]
          fun y => Complex.I * dzDir (1 : ℂ) φ (toC y) +
            (-Complex.I) * dzbarDir (1 : ℂ) φ (toC y) := by
        refine Filter.eventually_of_mem ((hU.preimage toC.continuous).mem_nhds (by simpa using h0U))
          fun y hy => ?_
        have hd : DifferentiableAt ℝ φ (toC y) :=
          (hφU.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
        exact realPartial_comp_toC_one hd
      have hsm1c : SmoothNear (fun y => Complex.I * dzDir (1 : ℂ) φ (toC y)) 0 := by
        obtain ⟨V1, hV1, h0V1, hfV1⟩ := smoothNear_comp_toC hφ1
        exact ⟨V1, hV1, h0V1, contDiffOn_const.mul hfV1⟩
      have hsm2c : SmoothNear (fun y => (-Complex.I) * dzbarDir (1 : ℂ) φ (toC y)) 0 := by
        obtain ⟨V2, hV2, h0V2, hfV2⟩ := smoothNear_comp_toC hφ2
        exact ⟨V2, hV2, h0V2, contDiffOn_const.mul hfV2⟩
      have hc1 : (realPartial 1)^[b] (realPartial 1 (fun y => φ (toC y))) =ᶠ[𝓝 0]
          fun y => Complex.I * (realPartial 1)^[b] (fun z => dzDir (1 : ℂ) φ (toC z)) y +
            (-Complex.I) * (realPartial 1)^[b] (fun z => dzbarDir (1 : ℂ) φ (toC z)) y := by
        refine (iterate_realPartial_congr 1 b hev).trans ?_
        refine (iterate_realPartial_add 1 b hsm1c hsm2c).trans ?_
        exact (iterate_realPartial_const_mul 1 Complex.I b (smoothNear_comp_toC hφ1)).add
          (iterate_realPartial_const_mul 1 (-Complex.I) b (smoothNear_comp_toC hφ2))
      have hsm1b' : SmoothNear ((realPartial 1)^[b] (fun z => dzDir (1 : ℂ) φ (toC z))) 0 := by
        have h' := smoothNear_comp_toC hφ1
        clear * - h'
        induction b with
        | zero => exact h'
        | succ b ih => rw [Function.iterate_succ_apply']; exact smoothNear_realPartial ih 1
      have hsm2b' : SmoothNear ((realPartial 1)^[b] (fun z => dzbarDir (1 : ℂ) φ (toC z))) 0 := by
        have h' := smoothNear_comp_toC hφ2
        clear * - h'
        induction b with
        | zero => exact h'
        | succ b ih => rw [Function.iterate_succ_apply']; exact smoothNear_realPartial ih 1
      have hsm1b : SmoothNear (fun y => Complex.I *
          (realPartial 1)^[b] (fun z => dzDir (1 : ℂ) φ (toC z)) y) 0 := by
        obtain ⟨V1, hV1, h0V1, hfV1⟩ := hsm1b'
        exact ⟨V1, hV1, h0V1, contDiffOn_const.mul hfV1⟩
      have hsm2b : SmoothNear (fun y => (-Complex.I) *
          (realPartial 1)^[b] (fun z => dzbarDir (1 : ℂ) φ (toC z)) y) 0 := by
        obtain ⟨V2, hV2, h0V2, hfV2⟩ := hsm2b'
        exact ⟨V2, hV2, h0V2, contDiffOn_const.mul hfV2⟩
      have hc0 : (realPartial 0)^[a] ((realPartial 1)^[b] (realPartial 1 (fun y => φ (toC y)))) =ᶠ[𝓝 0]
          fun y => Complex.I * (realPartial 0)^[a] ((realPartial 1)^[b] (fun z => dzDir (1 : ℂ) φ (toC z))) y +
            (-Complex.I) * (realPartial 0)^[a] ((realPartial 1)^[b] (fun z => dzbarDir (1 : ℂ) φ (toC z))) y := by
        refine (iterate_realPartial_congr 0 a hc1).trans ?_
        refine (iterate_realPartial_add 0 a hsm1b hsm2b).trans ?_
        exact (iterate_realPartial_const_mul 0 Complex.I a hsm1b').add
          (iterate_realPartial_const_mul 0 (-Complex.I) a hsm2b')
      rw [hc0.self_of_nhds]
      dsimp only
      rw [realPartial_iter_vanish k hφ1 hvan1 a b (by omega),
        realPartial_iter_vanish k hφ2 hvan2 a b (by omega)]
      ring

private theorem iterate_realPartial_param_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {V : Set E} (hV : IsOpen V) :
    ∀ (k : ℕ) (i : Fin 2) {h : EuclideanSpace ℝ (Fin 2) × E → ℂ},
      ContDiffOn ℝ ∞ h (Ω ×ˢ V) →
      ContDiffOn ℝ ∞ ((rdir (EuclideanSpace.single i 1, (0 : E)))^[k] h) (Ω ×ˢ V) ∧
      ∀ x ∈ Ω, ∀ s ∈ V,
        (realPartial i)^[k] (fun y => h (y, s)) x =
          (rdir (EuclideanSpace.single i 1, (0 : E)))^[k] h (x, s)
  | 0, _, h, hh => ⟨hh, fun _ _ _ _ => rfl⟩
  | k + 1, i, h, hh => by
    obtain ⟨hcd_k, heq_k⟩ := iterate_realPartial_param_eq hΩ hV k i hh
    let ψ : EuclideanSpace ℝ (Fin 2) × E → ℂ :=
      (rdir (EuclideanSpace.single i 1, (0 : E)))^[k] h
    have hcd_succ : ContDiffOn ℝ ∞ (rdir (EuclideanSpace.single i 1, (0 : E)) ψ) (Ω ×ˢ V) :=
      rdir_contDiffOn_top hcd_k (hΩ.prod hV) _
    refine ⟨by simpa [Function.iterate_succ_apply'] using hcd_succ, fun x hx s hs => ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : (realPartial i)^[k] (fun y => h (y, s)) =ᶠ[𝓝 x] fun y => ψ (y, s) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => heq_k y hy s hs
    rw [realPartial_congr_nhds hev i]
    have hdiff_ψ : DifferentiableAt ℝ ψ (x, s) :=
      (hcd_k.contDiffAt ((hΩ.prod hV).mem_nhds ⟨hx, hs⟩)).differentiableAt (by simp)
    have hchain : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => ψ (y, s))
        ((fderiv ℝ ψ (x, s)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) E)) x :=
      hdiff_ψ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)
    change fderiv ℝ (fun y => ψ (y, s)) x (EuclideanSpace.single i 1) =
      fderiv ℝ ψ (x, s) (EuclideanSpace.single i 1, 0)
    rw [hchain.fderiv]
    rfl

private theorem realPartDeriv_param_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {V : Set E} (hV : IsOpen V)
    {h : EuclideanSpace ℝ (Fin 2) × E → ℂ} (hh : ContDiffOn ℝ ∞ h (Ω ×ˢ V))
    (α : Fin 2 → ℕ) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × E =>
      realPartDeriv α (fun y => h (y, q.2)) q.1) (Ω ×ˢ V) := by
  obtain ⟨hcd1, heq1⟩ := iterate_realPartial_param_eq hΩ hV (α 1) 1 hh
  let h1 : EuclideanSpace ℝ (Fin 2) × E → ℂ :=
    (rdir (EuclideanSpace.single (1 : Fin 2) 1, (0 : E)))^[α 1] h
  obtain ⟨hcd0, heq0⟩ := iterate_realPartial_param_eq hΩ hV (α 0) 0 hcd1
  refine hcd0.continuousOn.congr fun q hq => ?_
  have h1_ev : (realPartial 1)^[α 1] (fun y => h (y, q.2)) =ᶠ[𝓝 q.1] fun y => h1 (y, q.2) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hq.1) fun y hy => heq1 y hy q.2 hq.2
  have h0_eq : realPartDeriv α (fun y => h (y, q.2)) q.1 =
      (realPartial 0)^[α 0] (fun y => h1 (y, q.2)) q.1 := by
    change (realPartial 0)^[α 0] ((realPartial 1)^[α 1] (fun y => h (y, q.2))) q.1 = _
    exact (iterate_realPartial_congr 0 (α 0) h1_ev).self_of_nhds
  rw [h0_eq]
  exact heq0 q.1 hq.1 q.2 hq.2

private theorem step5_taylor_helper {q_minus_1 m : ℕ} (hm_pos : 1 ≤ m)
    {ϱ₅ σ₅ : ℝ} (hϱ₅_pos : 0 < ϱ₅) (hσ₅_pos : 0 < σ₅)
    {φ_fn : ℂ × Cn q_minus_1 → ℂ}
    (hφ_cd : ContDiffOn ℝ ∞ φ_fn (disc ϱ₅ ×ˢ Metric.ball (0 : Cn q_minus_1) σ₅))
    (hord_van : ∀ s ∈ Metric.closedBall (0 : Cn q_minus_1) (σ₅ / 2),
      ∀ u w : ℕ, u + w < m →
        (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun ζ => φ_fn (ζ, s))) 0 = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ζ ∈ Metric.closedBall (0 : ℂ) (ϱ₅ / 2),
        ∀ s ∈ Metric.closedBall (0 : Cn q_minus_1) (σ₅ / 2),
          ‖φ_fn (ζ, s)‖ ≤ C * ‖ζ‖ ^ m := by
  let ϱ₄ : ℝ := ϱ₅ / 2
  let σ₄ : ℝ := σ₅ / 2
  have hϱ₄_pos : 0 < ϱ₄ := by positivity
  have hσ₄_pos : 0 < σ₄ := by positivity
  let Ωx : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 ϱ₅
  let Kx : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 ϱ₄
  let Pset : Set (Cn q_minus_1) := Metric.closedBall 0 σ₄
  have compactP : CompactSpace Pset :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Cn q_minus_1) σ₄)
  let hTilde : EuclideanSpace ℝ (Fin 2) × Cn q_minus_1 → ℂ := fun p => φ_fn (toC p.1, p.2)
  let Ft : EuclideanSpace ℝ (Fin 2) × Pset → ℂ := fun p => hTilde (p.1, p.2.1)
  have hhTilde_cd : ContDiffOn ℝ ∞ hTilde (Ωx ×ˢ Metric.ball (0 : Cn q_minus_1) σ₅) := by
    let lin : EuclideanSpace ℝ (Fin 2) × Cn q_minus_1 →L[ℝ] ℂ × Cn q_minus_1 :=
      (toC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).prodMap
        (ContinuousLinearMap.id ℝ (Cn q_minus_1))
    have hlin_maps : Set.MapsTo lin (Ωx ×ˢ Metric.ball (0 : Cn q_minus_1) σ₅)
        (disc ϱ₅ ×ˢ Metric.ball (0 : Cn q_minus_1) σ₅) := by
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      refine ⟨?_, hs⟩
      rw [disc, Metric.mem_ball, dist_zero_right]
      change ‖toC x‖ < ϱ₅
      rw [norm_toC]
      simpa [Ωx, Metric.mem_ball, dist_zero_right] using hx
    exact hφ_cd.comp lin.contDiff.contDiffOn hlin_maps
  have hΩx_open : IsOpen Ωx := Metric.isOpen_ball
  have hKx_sub : Kx ⊆ Ωx := Metric.closedBall_subset_ball (by dsimp [ϱ₄]; linarith)
  have hKx_conv : Convex ℝ Kx := convex_closedBall 0 ϱ₄
  have hKx_comp : IsCompact Kx := isCompact_closedBall 0 ϱ₄
  have h0Kx : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Kx := Metric.mem_closedBall_self hϱ₄_pos.le
  have hσ₄_lt_σ₅ : σ₄ < σ₅ := by dsimp [σ₄]; linarith
  have hP_sub : ∀ p : Pset, p.1 ∈ Metric.ball (0 : Cn q_minus_1) σ₅ := fun p =>
    Metric.closedBall_subset_ball hσ₄_lt_σ₅ p.2
  have hfx_cd : ∀ p : Pset, ContDiffOn ℝ (m : ℕ) (fun x => Ft (x, p)) Ωx := by
    intro p
    have hp_cd : ContDiffOn ℝ ∞ (fun x => hTilde (x, p.1)) Ωx :=
      hhTilde_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx => ⟨hx, hP_sub p⟩
    exact hp_cd.of_le (by simp)
  have hf_cont : ∀ α : Fin 2 → ℕ, midxAbs α ≤ m →
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × Pset =>
        realPartDeriv α (fun y => Ft (y, q.2)) q.1) (Ωx ×ˢ Set.univ) := by
    intro α _
    have hcont0 := realPartDeriv_param_continuousOn hΩx_open Metric.isOpen_ball hhTilde_cd α
    have heq_fn : (fun q : EuclideanSpace ℝ (Fin 2) × Pset =>
        realPartDeriv α (fun y => Ft (y, q.2)) q.1) =
        (fun q : EuclideanSpace ℝ (Fin 2) × Cn q_minus_1 =>
          realPartDeriv α (fun y => hTilde (y, q.2)) q.1) ∘
          fun q : EuclideanSpace ℝ (Fin 2) × Pset => (q.1, q.2.1) := rfl
    rw [heq_fn]
    exact hcont0.comp (continuousOn_fst.prodMk
      (continuous_subtype_val.comp continuous_snd).continuousOn)
      fun q hq => ⟨hq.1, hP_sub q.2⟩
  have hvan : ∀ (p : Pset) (α : Fin 2 → ℕ), midxAbs α < m →
      realPartDeriv α (fun y => Ft (y, p)) 0 = 0 := by
    intro p α hα
    let φ : ℂ → ℂ := fun ζ => φ_fn (ζ, p.1)
    have hφ_slice_cd : ContDiffOn ℝ ∞ φ (disc ϱ₅) :=
      hφ_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun ζ hζ => ⟨hζ, hP_sub p⟩
    have hφ_sm : SmoothNear φ 0 :=
      ⟨disc ϱ₅, isOpen_disc ϱ₅, zero_mem_disc.mpr hϱ₅_pos, hφ_slice_cd⟩
    have hvan_w : ∀ u w : ℕ, u + w ≤ m - 1 →
        (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] φ) 0 = 0 :=
      fun u w huw => hord_van p.1 p.2 u w (by omega)
    have hα_le : α 0 + α 1 ≤ m - 1 := by
      have : midxAbs α = α 0 + α 1 := by simp [midxAbs, Fin.sum_univ_two]
      omega
    exact realPartial_iter_vanish (m - 1) hφ_sm hvan_w (α 0) (α 1) hα_le
  let C₀ : ℝ := ((2 : ℕ) : ℝ) ^ m / (m.factorial : ℝ) *
    sSup ((fun q : EuclideanSpace ℝ (Fin 2) × Pset =>
      maxRealPartDerivNorm m (fun y => Ft (y, q.2)) q.1) '' (Kx ×ˢ Set.univ))
  refine ⟨|C₀| + 1, by positivity, fun ζ hζ s hs => ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := toC.symm ζ
  have hx_norm : ‖x‖ = ‖ζ‖ := by
    have := norm_toC x
    simpa [x] using this.symm
  have hx_Kx : x ∈ Kx := by
    rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
    simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  have htay := Cited.taylor_a hm_pos hΩx_open hKx_sub hKx_conv hKx_comp hfx_cd hf_cont
    h0Kx hx_Kx ⟨s, hs⟩
  have hsum0 : (∑ α ∈ midxLt (Fin 2) m,
      (realPartDeriv α (fun y => Ft (y, ⟨s, hs⟩)) 0 / (midxFact α : ℂ)) *
        realMonomial α (x - 0)) = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [mem_midxLt] at hα
    simp [hvan ⟨s, hs⟩ α hα]
  rw [hsum0, sub_zero, sub_zero] at htay
  have htay' : ‖Ft (x, ⟨s, hs⟩)‖ ≤ C₀ * ‖x‖ ^ m := htay
  have hval : Ft (x, ⟨s, hs⟩) = φ_fn (ζ, s) := by
    dsimp [Ft, hTilde]
    rw [toC.apply_symm_apply ζ]
  rw [hval, hx_norm] at htay'
  have hC_le : C₀ ≤ |C₀| + 1 := (le_abs_self C₀).trans (by linarith)
  exact htay'.trans (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (norm_nonneg ζ) m))

private theorem step3_bij_helper {n q : ℕ} (hq_le : q ≤ n)
    {a₀ : Cn (Nq n q)} {σ ϱ_k : ℝ} (hσ : 0 < σ) (hϱ_k : 0 < ϱ_k)
    {t₀ : Cn (q - 1)} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {h_s : Cn (q - 1) → Cn (n - q)} {r_s : ℂ × Cn (q - 1) → Cn (n - q)}
    {t_star : ℂ × Cn (Nq n q) → Cn (q - 1)}
    (hh_s : DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀))
    (ht_holo : DifferentiableOn ℂ t_star (disc ϱ_k ×ˢ Metric.ball a₀ σ))
    (ht_zero : t_star (0, a₀) = t₀)
    (hF_zero : ∀ ζ ∈ disc ϱ_k, ∀ a ∈ Metric.ball a₀ σ,
      (Cn.mk fun i : Fin (q - 1) =>
        t_star (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
          ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ *
            (h_s (t_star (ζ, a)) l + ζ * r_s (ζ, t_star (ζ, a)) l)) = 0)
    (hB_bij : Function.Bijective (fderiv ℂ (fun t : Cn (q - 1) =>
      Cn.mk fun i : Fin (q - 1) =>
        t i - planeCoeff a₀ i ⟨0, by omega⟩ -
          ∑ l : Fin (n - q), planeCoeff a₀ i ⟨l.val + 1, by omega⟩ *
            (h_s t l + 0 * r_s (0, t) l)) t₀)) :
    Function.Bijective
      (fderiv ℂ (fun s : Cn (q - 1) => t_star (0, a₀ + col0CLM n q s)) 0) := by
  let aFun : Cn (q - 1) → Cn (Nq n q) := fun s => a₀ + col0CLM n q s
  have haFun_ball : ∀ s : Cn (q - 1), s ∈ Metric.ball (0 : Cn (q - 1)) σ ↔
      aFun s ∈ Metric.ball a₀ σ := by
    intro s
    simp only [Metric.mem_ball, dist_eq_norm, aFun, add_sub_cancel_left, sub_zero,
      norm_col0CLM_eq hq_le]
  have haFun_diff : Differentiable ℂ aFun :=
    (differentiable_const a₀).add (col0CLM n q).differentiable
  let F : Cn (q - 1) → ℂ × Cn (Nq n q) → Cn (q - 1) := fun t p =>
    Cn.mk fun i : Fin (q - 1) =>
      t i - planeCoeff p.2 i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q),
          planeCoeff p.2 i ⟨l.val + 1, by omega⟩ *
            (h_s t l + p.1 * r_s (p.1, t) l)
  let f₀ : Cn (q - 1) → Cn (q - 1) := fun t => F t (0, a₀)
  let g : Cn (q - 1) → Cn (q - 1) := fun s => t_star (0, aFun s)
  have hf₀_eq : ∀ s t : Cn (q - 1), F t (0, aFun s) = f₀ t - s := by
    intro s t
    apply Cn.ext
    intro i
    simp only [F, f₀, PiLp.sub_apply, zero_mul, add_zero]
    rw [planeCoeff_add, planeCoeff_col0CLM_zero hq_le]
    have hsum_eq : (∑ l : Fin (n - q),
        planeCoeff (a₀ + col0CLM n q s) i ⟨l.val + 1, by omega⟩ * h_s t l) =
        ∑ l : Fin (n - q), planeCoeff a₀ i ⟨l.val + 1, by omega⟩ * h_s t l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [planeCoeff_add, planeCoeff_col0CLM_succ hq_le, add_zero]
    rw [hsum_eq]
    ring
  have hf₀_diff : DifferentiableAt ℂ f₀ t₀ := by
    have hf₀_ball : DifferentiableOn ℂ f₀ (Metric.ball t₀ ε₀) := by
      have heq_f₀ : f₀ = fun t => Cn.mk fun i : Fin (q - 1) =>
          t i - planeCoeff a₀ i ⟨0, by omega⟩ -
            ∑ l : Fin (n - q), planeCoeff a₀ i ⟨l.val + 1, by omega⟩ * h_s t l := by
        funext t; apply Cn.ext; intro i; simp [f₀, F]
      rw [heq_f₀]
      have hsum_eq : (fun t : Cn (q - 1) => Cn.mk fun i : Fin (q - 1) =>
          t i - planeCoeff a₀ i ⟨0, by omega⟩ -
            ∑ l : Fin (n - q), planeCoeff a₀ i ⟨l.val + 1, by omega⟩ * h_s t l) =
          fun t => ∑ i : Fin (q - 1),
            (t i - planeCoeff a₀ i ⟨0, by omega⟩ -
              ∑ l : Fin (n - q), planeCoeff a₀ i ⟨l.val + 1, by omega⟩ * h_s t l) •
                (Cn.e i : Cn (q - 1)) := by
        funext t
        apply Cn.ext
        intro j
        simp [Cn.e, Pi.single_apply]
      rw [hsum_eq]
      refine DifferentiableOn.fun_sum fun i _ => ?_
      refine DifferentiableOn.smul_const ?_ (Cn.e i : Cn (q - 1))
      have hti : DifferentiableOn ℂ (fun t : Cn (q - 1) => t i) (Metric.ball t₀ ε₀) :=
        (EuclideanSpace.proj i : Cn (q - 1) →L[ℂ] ℂ).differentiable.differentiableOn
      have hh_i : ∀ l : Fin (n - q),
          DifferentiableOn ℂ (fun t : Cn (q - 1) => h_s t l) (Metric.ball t₀ ε₀) :=
        fun l => (EuclideanSpace.proj l : Cn (n - q) →L[ℂ] ℂ).differentiable.comp_differentiableOn hh_s
      exact (hti.sub (differentiableOn_const _)).sub
        (DifferentiableOn.fun_sum fun l _ => (differentiableOn_const _).mul (hh_i l))
    exact hf₀_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀))
  have hg_diff : DifferentiableAt ℂ g 0 := by
    have hg_ball : DifferentiableOn ℂ g (Metric.ball (0 : Cn (q - 1)) σ) :=
      ht_holo.comp (differentiableOn_const (0 : ℂ) |>.prodMk
        (haFun_diff.comp_differentiableOn differentiableOn_id))
        fun s hs => ⟨zero_mem_disc.mpr hϱ_k, (haFun_ball s).mp hs⟩
    exact hg_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ))
  have hcomp_eq : (f₀ ∘ g) =ᶠ[𝓝 (0 : Cn (q - 1))] id := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ))
      fun s hs => ?_
    have h0_mem : (0 : ℂ) ∈ disc ϱ_k := zero_mem_disc.mpr hϱ_k
    have ha_mem : aFun s ∈ Metric.ball a₀ σ := (haFun_ball s).mp hs
    have hz := hF_zero 0 h0_mem (aFun s) ha_mem
    have hz' : F (t_star (0, aFun s)) (0, aFun s) = 0 := hz
    rw [hf₀_eq s (t_star (0, aFun s))] at hz'
    exact sub_eq_zero.mp hz'
  have hfg0 : g 0 = t₀ := by
    have ha0 : aFun 0 = a₀ := by simp [aFun]
    dsimp [g]; rw [ha0, ht_zero]
  have hcomp_fd : (fderiv ℂ f₀ t₀).comp (fderiv ℂ g 0) =
      ContinuousLinearMap.id ℂ (Cn (q - 1)) := by
    have hf₀_diff' : DifferentiableAt ℂ f₀ (g 0) := by rwa [hfg0]
    have h1 : HasFDerivAt (f₀ ∘ g) ((fderiv ℂ f₀ (g 0)).comp (fderiv ℂ g 0)) 0 :=
      hf₀_diff'.hasFDerivAt.comp 0 hg_diff.hasFDerivAt
    have h1' : HasFDerivAt (f₀ ∘ g) ((fderiv ℂ f₀ t₀).comp (fderiv ℂ g 0)) 0 := by
      simpa [hfg0] using h1
    have h2 : HasFDerivAt id (ContinuousLinearMap.id ℂ (Cn (q - 1))) 0 :=
      (ContinuousLinearMap.id ℂ (Cn (q - 1))).hasFDerivAt
    exact (hcomp_eq.hasFDerivAt_iff.mp h1').unique h2
  have hcomp_apply : ∀ v : Cn (q - 1), fderiv ℂ f₀ t₀ (fderiv ℂ g 0 v) = v := fun v => by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun T : Cn (q - 1) →L[ℂ] Cn (q - 1) => T v) hcomp_fd
  constructor
  · intro x y hxy
    have hxy' : fderiv ℂ g 0 x = fderiv ℂ g 0 y := hxy
    rw [← hcomp_apply x, ← hcomp_apply y, hxy']
  · intro y
    refine ⟨fderiv ℂ f₀ t₀ y, ?_⟩
    apply hB_bij.1
    change fderiv ℂ f₀ t₀ (fderiv ℂ g 0 (fderiv ℂ f₀ t₀ y)) = fderiv ℂ f₀ t₀ y
    rw [hcomp_apply]

private theorem step4_inv_helper {n q : ℕ} (hq_le : q ≤ n)
    {a₀ : Cn (Nq n q)} {σ ϱ_k : ℝ} (hσ : 0 < σ) (hϱ_k : 0 < ϱ_k)
    {t₀ : Cn (q - 1)}
    {t_star : ℂ × Cn (Nq n q) → Cn (q - 1)}
    (ht_holo : DifferentiableOn ℂ t_star (disc ϱ_k ×ˢ Metric.ball a₀ σ))
    (ht_zero : t_star (0, a₀) = t₀)
    (hstep3 : Function.Bijective
      (fderiv ℂ (fun s : Cn (q - 1) => t_star (0, a₀ + col0CLM n q s)) 0)) :
    let aFun : Cn (q - 1) → Cn (Nq n q) := fun s => a₀ + col0CLM n q s
    ∃ (ϱ₀ ε₀' σ₀ : ℝ) (𝒮 : ℂ × Cn (q - 1) → Cn (q - 1)),
      0 < ϱ₀ ∧ 0 < ε₀' ∧ 0 < σ₀ ∧
      DifferentiableOn ℂ 𝒮 (disc ϱ₀ ×ˢ Metric.ball t₀ ε₀') ∧
      Set.MapsTo 𝒮 (disc ϱ₀ ×ˢ Metric.ball t₀ ε₀') (Metric.ball (0 : Cn (q - 1)) σ₀) ∧
      𝒮 (0, t₀) = 0 ∧
      (∀ ζ ∈ disc ϱ₀, ∀ t ∈ Metric.ball t₀ ε₀',
        t_star (ζ, aFun (𝒮 (ζ, t))) = t ∧
        aFun (𝒮 (ζ, t)) ∈ Metric.ball a₀ σ ∧
        ζ ∈ disc ϱ_k) := by
  intro aFun
  have haFun_ball : ∀ s : Cn (q - 1), s ∈ Metric.ball (0 : Cn (q - 1)) σ ↔
      aFun s ∈ Metric.ball a₀ σ := by
    intro s
    simp only [Metric.mem_ball, dist_eq_norm, aFun, add_sub_cancel_left, sub_zero,
      norm_col0CLM_eq hq_le]
  have haFun_diff : Differentiable ℂ aFun :=
    (differentiable_const a₀).add (col0CLM n q).differentiable
  let H : Cn (q - 1) → ℂ × Cn (q - 1) → Cn (q - 1) :=
    fun s p => t_star (p.1, aFun s) - p.2
  let ΩH : Set (Cn (q - 1) × (ℂ × Cn (q - 1))) :=
    Metric.ball (0 : Cn (q - 1)) σ ×ˢ (disc ϱ_k ×ˢ Set.univ)
  have hΩH_open : IsOpen ΩH := Metric.isOpen_ball.prod ((isOpen_disc ϱ_k).prod isOpen_univ)
  have h0H_mem : ((0 : Cn (q - 1)), ((0 : ℂ), t₀)) ∈ ΩH :=
    ⟨Metric.mem_ball_self hσ, zero_mem_disc.mpr hϱ_k, Set.mem_univ t₀⟩
  have hH_diff : DifferentiableOn ℂ (Function.uncurry H) ΩH := by
    have heqH : Function.uncurry H =
        fun q : Cn (q - 1) × (ℂ × Cn (q - 1)) => t_star (q.2.1, aFun q.1) - q.2.2 := rfl
    rw [heqH]
    have harg : DifferentiableOn ℂ
        (fun q : Cn (q - 1) × (ℂ × Cn (q - 1)) => (q.2.1, aFun q.1)) ΩH :=
      (differentiable_fst.comp differentiable_snd).differentiableOn.prodMk
        (haFun_diff.comp differentiable_fst).differentiableOn
    have htcomp : DifferentiableOn ℂ
        (fun q : Cn (q - 1) × (ℂ × Cn (q - 1)) => t_star (q.2.1, aFun q.1)) ΩH :=
      ht_holo.comp harg fun q hq => ⟨hq.2.1, (haFun_ball q.1).mp hq.1⟩
    exact htcomp.sub (differentiable_snd.comp differentiable_snd).differentiableOn
  have hH_zero : H 0 ((0 : ℂ), t₀) = 0 := by
    have ha0 : aFun 0 = a₀ := by simp [aFun]
    simp [H, ha0, ht_zero]
  have hH_bij : Function.Bijective (fderiv ℂ (fun s : Cn (q - 1) => H s ((0 : ℂ), t₀)) 0) := by
    have hg_diff : DifferentiableAt ℂ (fun s : Cn (q - 1) => t_star (0, aFun s)) 0 := by
      have hg_ball : DifferentiableOn ℂ (fun s : Cn (q - 1) => t_star (0, aFun s))
          (Metric.ball (0 : Cn (q - 1)) σ) :=
        ht_holo.comp (differentiableOn_const (0 : ℂ) |>.prodMk
          (haFun_diff.comp_differentiableOn differentiableOn_id))
          fun s hs => ⟨zero_mem_disc.mpr hϱ_k, (haFun_ball s).mp hs⟩
      exact hg_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ))
    have hfd : fderiv ℂ (fun s : Cn (q - 1) => H s ((0 : ℂ), t₀)) 0 =
        fderiv ℂ (fun s : Cn (q - 1) => t_star (0, aFun s)) 0 :=
      (hg_diff.hasFDerivAt.sub_const t₀).fderiv
    rw [hfd]
    exact hstep3
  obtain ⟨σ₀, ϱ₀, ε₀', 𝒮, hσ₀, hϱ₀, hε₀', hsubH, h𝒮_diff, h𝒮_maps, h𝒮_zero, h𝒮_iff, _, _⟩ :=
    Cited.implicitFunctionHolomorphic_prodParam hΩH_open h0H_mem hH_diff hH_zero hH_bij
  refine ⟨ϱ₀, ε₀', σ₀, 𝒮, hϱ₀, hε₀', hσ₀, h𝒮_diff, h𝒮_maps, h𝒮_zero, ?_⟩
  intro ζ hζ t ht
  have h𝒮_mem : 𝒮 (ζ, t) ∈ Metric.ball (0 : Cn (q - 1)) σ₀ := h𝒮_maps ⟨hζ, ht⟩
  have hΩ_mem : (𝒮 (ζ, t), (ζ, t)) ∈ ΩH := hsubH ⟨h𝒮_mem, ⟨hζ, ht⟩⟩
  have ht_eq : t_star (ζ, aFun (𝒮 (ζ, t))) = t :=
    sub_eq_zero.mp ((h𝒮_iff ζ hζ t ht (𝒮 (ζ, t)) h𝒮_mem).mpr rfl)
  exact ⟨ht_eq, (haFun_ball _).mp hΩ_mem.1, hΩ_mem.2.1⟩

private theorem sheetContact_one {n : ℕ} (hn : 1 ≤ n) {ϱ_k : ℝ} (hϱ_k : 0 < ϱ_k)
    {γ_k : ℂ → Cn n}
    (hγ_holo : DifferentiableOn ℂ γ_k (disc ϱ_k))
    (hγ_zero : γ_k 0 = 0)
    {f : Cn n → ℂ} (hf : SmoothNear f 0)
    {m : ℕ} (hord : (m : ℕ∞) ≤ ord (f ∘ γ_k)) :
    ∃ ϱ₃ C : ℝ,
      0 < ϱ₃ ∧ 0 < C ∧ ϱ₃ ≤ ϱ_k ∧
      ∀ ζ : ℂ, ‖ζ‖ ≤ ϱ₃ → ‖f (γ_k ζ)‖ ≤ C * ‖ζ‖ ^ m := by
  let _ := hn
  obtain ⟨Uf, hUf_open, h0Uf, hfUf⟩ := hf
  have hγs : ContDiffOn ℝ ∞ γ_k (disc ϱ_k) :=
    (hγ_holo.contDiffOn (isOpen_disc ϱ_k)).restrict_scalars ℝ
  have hfγ : SmoothNear (f ∘ γ_k) 0 :=
    ⟨disc ϱ_k ∩ γ_k ⁻¹' Uf,
      hγs.continuousOn.isOpen_inter_preimage (isOpen_disc ϱ_k) hUf_open,
      ⟨zero_mem_disc.mpr hϱ_k, by change γ_k 0 ∈ Uf; rw [hγ_zero]; exact h0Uf⟩,
      hfUf.comp (hγs.mono Set.inter_subset_left) fun _ hx => hx.2⟩
  obtain ⟨C, δ, hC, hδ, hbd⟩ := ordProps.1 hfγ m |>.mp hord
  refine ⟨min ϱ_k (δ / 2), C, by positivity, hC, min_le_left _ _, fun ζ hζ => ?_⟩
  have hζδ : ζ ∈ disc δ := by
    rw [disc, Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hζ.trans (min_le_right _ _)) (by linarith)
  exact hbd ζ hζδ

private theorem sheetContact_ge2_m0 {n q : ℕ} (hq2 : 2 ≤ q) (hq_le : q ≤ n)
    {e_k : ℕ} (he_k : 1 ≤ e_k)
    {t₀ : Cn (q - 1)} {ε₀ δ₀ : ℝ} (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀)
    {h_s : Cn (q - 1) → Cn (n - q)} {r_s : ℂ × Cn (q - 1) → Cn (n - q)}
    (hh_s : DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀))
    (hr_s : DifferentiableOn ℂ r_s
      (disc (δ₀ ^ ((1 : ℝ) / (e_k : ℝ))) ×ˢ Metric.ball t₀ ε₀))
    {f : Cn n → ℂ} (hf : SmoothNear f 0) :
    let G : ℂ × Cn (q - 1) → Cn n := fun p =>
      joinTU (n := n) (q := q) ((p.1 ^ e_k) • p.2) (p.1 ^ e_k)
        ((p.1 ^ e_k) • h_s p.2 + (p.1 ^ (e_k + 1)) • r_s p)
    ∃ ε₃ ϱ₃ C : ℝ,
      0 < ε₃ ∧ 0 < ϱ₃ ∧ 0 < C ∧
      ε₃ ≤ ε₀ ∧ ϱ₃ ≤ δ₀ ^ ((1 : ℝ) / (e_k : ℝ)) ∧
      ∀ (ζ : ℂ) (t : Cn (q - 1)),
        ‖ζ‖ ≤ ϱ₃ → ‖t - t₀‖ ≤ ε₃ →
          ‖f (G (ζ, t))‖ ≤ C * ‖ζ‖ ^ 0 := by
  intro G
  let _ := hq2; let _ := hq_le
  have hR_pos : 0 < δ₀ ^ ((1 : ℝ) / (e_k : ℝ)) := Real.rpow_pos_of_pos hδ₀ _
  have hG_holo : DifferentiableOn ℂ G
      (disc (δ₀ ^ ((1 : ℝ) / (e_k : ℝ))) ×ˢ Metric.ball t₀ ε₀) := by
    have heqG : G = fun p : ℂ × Cn (q - 1) =>
        joinTUCLM n q ((p.1 ^ e_k) • p.2, p.1 ^ e_k,
          (p.1 ^ e_k) • h_s p.2 + (p.1 ^ (e_k + 1)) • r_s p) := by
      funext p; rfl
    rw [heqG]
    let dom : Set (ℂ × Cn (q - 1)) :=
      disc (δ₀ ^ ((1 : ℝ) / (e_k : ℝ))) ×ˢ Metric.ball t₀ ε₀
    have hfst : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => p.1) dom := differentiableOn_fst
    have hsnd : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => p.2) dom := differentiableOn_snd
    have h1 : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => (p.1 ^ e_k) • p.2) dom :=
      (hfst.pow e_k).smul hsnd
    have h2 : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => p.1 ^ e_k) dom :=
      hfst.pow e_k
    have hh' : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => h_s p.2) dom :=
      hh_s.comp hsnd fun p hp => hp.2
    have h3 : DifferentiableOn ℂ
        (fun p : ℂ × Cn (q - 1) => (p.1 ^ e_k) • h_s p.2 + (p.1 ^ (e_k + 1)) • r_s p) dom :=
      ((hfst.pow e_k).smul hh').add ((hfst.pow (e_k + 1)).smul hr_s)
    exact (joinTUCLM n q).differentiable.comp_differentiableOn (h1.prodMk (h2.prodMk h3))
  have hG_zero : G ((0 : ℂ), t₀) = 0 := by
    have hek0 : e_k ≠ 0 := Nat.pos_iff_ne_zero.mp he_k
    have hek1 : e_k + 1 ≠ 0 := Nat.succ_ne_zero e_k
    change joinTU (n := n) (q := q) (((0 : ℂ) ^ e_k) • t₀) ((0 : ℂ) ^ e_k)
      (((0 : ℂ) ^ e_k) • h_s t₀ + ((0 : ℂ) ^ (e_k + 1)) • r_s (0, t₀)) = 0
    simp only [zero_pow hek0, zero_pow hek1, zero_smul, add_zero]
    exact (joinTUCLM n q).map_zero
  obtain ⟨Uf, hUf_open, h0Uf, hfUf⟩ := hf
  have hG_cont : ContinuousAt G ((0 : ℂ), t₀) :=
    hG_holo.continuousOn.continuousAt
      (((isOpen_disc _).prod Metric.isOpen_ball).mem_nhds
        ⟨zero_mem_disc.mpr hR_pos, Metric.mem_ball_self hε₀⟩)
  have hf_cont : ContinuousAt f 0 := hfUf.continuousOn.continuousAt (hUf_open.mem_nhds h0Uf)
  have hf_cont' : ContinuousAt f (G ((0 : ℂ), t₀)) := by
    simpa [hG_zero] using hf_cont
  have hcomp_cont : ContinuousAt (fun p : ℂ × Cn (q - 1) => f (G p)) ((0 : ℂ), t₀) :=
    hf_cont'.comp hG_cont
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hcomp_cont 1 one_pos
  refine ⟨min (ε₀ / 2) (η / 2), min (δ₀ ^ ((1 : ℝ) / (e_k : ℝ)) / 2) (η / 2), ‖f 0‖ + 1,
    by positivity, by positivity, by positivity,
    (min_le_left _ _).trans (by linarith),
    (min_le_left _ _).trans (by linarith), ?_⟩
  intro ζ t hζ ht
  have hdist : dist (ζ, t) ((0 : ℂ), t₀) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simpa [dist_zero_right] using lt_of_le_of_lt (hζ.trans (min_le_right _ _)) (by linarith)
    · simpa [dist_eq_norm] using lt_of_le_of_lt (ht.trans (min_le_right _ _)) (by linarith)
  have hdiff_lt := hη_ball hdist
  rw [hG_zero, dist_eq_norm] at hdiff_lt
  have hsub := norm_sub_norm_le (f (G (ζ, t))) (f 0)
  rw [pow_zero, mul_one]
  linarith

private theorem sheetContact_ge2_pos {n q : ℕ} (hq2 : 2 ≤ q) (hq_le : q ≤ n)
    {a₀ : Cn (Nq n q)} {σ ϱ_k : ℝ} {e_k : ℕ}
    (hσ : 0 < σ) (hϱ_k : 0 < ϱ_k) (he_k : 1 ≤ e_k)
    {t₀ : Cn (q - 1)} {ε₀ δ₀ ε₁ : ℝ}
    (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (hε₁ : 0 < ε₁)
    (hε₁_le : ε₁ ≤ ε₀)
    (hϱ_le : ϱ_k ≤ δ₀ ^ ((1 : ℝ) / (e_k : ℝ)))
    {h_s : Cn (q - 1) → Cn (n - q)}
    {r_s : ℂ × Cn (q - 1) → Cn (n - q)}
    {t_star : ℂ × Cn (Nq n q) → Cn (q - 1)}
    (hh_s : DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀))
    (hr_s : DifferentiableOn ℂ r_s
      (disc (δ₀ ^ ((1 : ℝ) / (e_k : ℝ))) ×ˢ Metric.ball t₀ ε₀))
    (ht_holo : DifferentiableOn ℂ t_star (disc ϱ_k ×ˢ Metric.ball a₀ σ))
    (ht_maps : Set.MapsTo t_star (disc ϱ_k ×ˢ Metric.ball a₀ σ)
      (Metric.ball t₀ ε₁))
    (ht_zero : t_star (0, a₀) = t₀)
    (hF_zero : ∀ ζ ∈ disc ϱ_k, ∀ a ∈ Metric.ball a₀ σ,
      (Cn.mk fun i : Fin (q - 1) =>
        t_star (ζ, a) i - planeCoeff a i ⟨0, by omega⟩ -
          ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ *
            (h_s (t_star (ζ, a)) l + ζ * r_s (ζ, t_star (ζ, a)) l)) = 0)
    (hB_bij : Function.Bijective (fderiv ℂ (fun t : Cn (q - 1) =>
      Cn.mk fun i : Fin (q - 1) =>
        t i - planeCoeff a₀ i ⟨0, by omega⟩ -
          ∑ l : Fin (n - q), planeCoeff a₀ i ⟨l.val + 1, by omega⟩ *
            (h_s t l + 0 * r_s (0, t) l)) t₀))
    {γ_k : ℂ × Cn (Nq n q) → Cn n}
    (hγ_eq : ∀ a ∈ Metric.ball a₀ σ, ∀ ζ ∈ disc ϱ_k,
      γ_k (ζ, a) =
        joinTU (n := n) (q := q) ((ζ ^ e_k) • t_star (ζ, a)) (ζ ^ e_k)
          ((ζ ^ e_k) • h_s (t_star (ζ, a)) + (ζ ^ (e_k + 1)) • r_s (ζ, t_star (ζ, a))))
    {f : Cn n → ℂ} (hf : SmoothNear f 0)
    {m : ℕ} (hm_pos : 1 ≤ m)
    (hord : ∀ a ∈ Metric.ball a₀ σ, (m : ℕ∞) ≤ ord (fun ζ : ℂ => f (γ_k (ζ, a)))) :
    let G : ℂ × Cn (q - 1) → Cn n := fun p =>
      joinTU (n := n) (q := q) ((p.1 ^ e_k) • p.2) (p.1 ^ e_k)
        ((p.1 ^ e_k) • h_s p.2 + (p.1 ^ (e_k + 1)) • r_s p)
    ∃ ε₃ ϱ₃ C : ℝ,
      0 < ε₃ ∧ 0 < ϱ₃ ∧ 0 < C ∧
      ε₃ ≤ ε₀ ∧ ϱ₃ ≤ δ₀ ^ ((1 : ℝ) / (e_k : ℝ)) ∧
      ∀ (ζ : ℂ) (t : Cn (q - 1)),
        ‖ζ‖ ≤ ϱ₃ → ‖t - t₀‖ ≤ ε₃ →
          ‖f (G (ζ, t))‖ ≤ C * ‖ζ‖ ^ m := by
  intro G
  let _ := hq2; let _ := hε₁
  have hR_pos : 0 < δ₀ ^ ((1 : ℝ) / (e_k : ℝ)) := Real.rpow_pos_of_pos hδ₀ _
  have hG_holo : DifferentiableOn ℂ G
      (disc (δ₀ ^ ((1 : ℝ) / (e_k : ℝ))) ×ˢ Metric.ball t₀ ε₀) := by
    have heqG : G = fun p : ℂ × Cn (q - 1) =>
        joinTUCLM n q ((p.1 ^ e_k) • p.2, p.1 ^ e_k,
          (p.1 ^ e_k) • h_s p.2 + (p.1 ^ (e_k + 1)) • r_s p) := by
      funext p; rfl
    rw [heqG]
    let dom : Set (ℂ × Cn (q - 1)) :=
      disc (δ₀ ^ ((1 : ℝ) / (e_k : ℝ))) ×ˢ Metric.ball t₀ ε₀
    have hfst : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => p.1) dom := differentiableOn_fst
    have hsnd : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => p.2) dom := differentiableOn_snd
    have h1 : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => (p.1 ^ e_k) • p.2) dom :=
      (hfst.pow e_k).smul hsnd
    have h2 : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => p.1 ^ e_k) dom :=
      hfst.pow e_k
    have hh' : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => h_s p.2) dom :=
      hh_s.comp hsnd fun p hp => hp.2
    have h3 : DifferentiableOn ℂ
        (fun p : ℂ × Cn (q - 1) => (p.1 ^ e_k) • h_s p.2 + (p.1 ^ (e_k + 1)) • r_s p) dom :=
      ((hfst.pow e_k).smul hh').add ((hfst.pow (e_k + 1)).smul hr_s)
    exact (joinTUCLM n q).differentiable.comp_differentiableOn (h1.prodMk (h2.prodMk h3))
  have hG_zero : ∀ t : Cn (q - 1), G (0, t) = 0 := by
    intro t
    have hek0 : e_k ≠ 0 := Nat.pos_iff_ne_zero.mp he_k
    have hek1 : e_k + 1 ≠ 0 := Nat.succ_ne_zero e_k
    change joinTU (n := n) (q := q) (((0 : ℂ) ^ e_k) • t) ((0 : ℂ) ^ e_k)
      (((0 : ℂ) ^ e_k) • h_s t + ((0 : ℂ) ^ (e_k + 1)) • r_s (0, t)) = 0
    simp only [zero_pow hek0, zero_pow hek1, zero_smul, add_zero]
    exact (joinTUCLM n q).map_zero
  let aFun : Cn (q - 1) → Cn (Nq n q) := fun s => a₀ + col0CLM n q s
  have haFun_ball : ∀ s : Cn (q - 1), s ∈ Metric.ball (0 : Cn (q - 1)) σ ↔
      aFun s ∈ Metric.ball a₀ σ := by
    intro s
    simp only [Metric.mem_ball, dist_eq_norm, aFun, add_sub_cancel_left, sub_zero,
      norm_col0CLM_eq hq_le]
  have haFun_diff : Differentiable ℂ aFun :=
    (differentiable_const a₀).add (col0CLM n q).differentiable
  have hstep3 := step3_bij_helper hq_le hσ hϱ_k hε₀ hh_s ht_holo ht_zero hF_zero hB_bij
  obtain ⟨ϱ₀, ε₀', σ₀, 𝒮, hϱ₀, hε₀', hσ₀, h𝒮_diff, h𝒮_maps, h𝒮_zero, h𝒮_eq⟩ :=
    step4_inv_helper hq_le hσ hϱ_k ht_holo ht_zero hstep3
  let ψ : ℂ × Cn (q - 1) → Cn n := fun p => G (p.1, t_star (p.1, aFun p.2))
  let D0 : Set (ℂ × Cn (q - 1)) := disc ϱ_k ×ˢ Metric.ball (0 : Cn (q - 1)) σ
  have hD0_open : IsOpen D0 := (isOpen_disc ϱ_k).prod Metric.isOpen_ball
  have hψ_diff : DifferentiableOn ℂ ψ D0 := by
    have hpair : DifferentiableOn ℂ (fun p : ℂ × Cn (q - 1) => (p.1, t_star (p.1, aFun p.2))) D0 :=
      differentiableOn_fst.prodMk
        (ht_holo.comp (differentiableOn_fst.prodMk (haFun_diff.comp_differentiableOn
          differentiableOn_snd)) fun p hp => ⟨hp.1, (haFun_ball p.2).mp hp.2⟩)
    refine hG_holo.comp hpair fun p hp => ?_
    exact ⟨Metric.ball_subset_ball hϱ_le hp.1,
      Metric.ball_subset_ball hε₁_le (ht_maps ⟨hp.1, (haFun_ball p.2).mp hp.2⟩)⟩
  have hψ_cd : ContDiffOn ℝ ∞ ψ D0 := differentiableOn_prod_contDiffOn_real hD0_open hψ_diff
  obtain ⟨Uf, hUf_open, h0Uf, hfUf⟩ := hf
  have hψ0 : ψ (0, 0) = 0 := by dsimp [ψ]; exact hG_zero _
  have hpre_open : IsOpen (D0 ∩ ψ ⁻¹' Uf) :=
    hψ_diff.continuousOn.isOpen_inter_preimage hD0_open hUf_open
  have h0_pre : ((0 : ℂ), (0 : Cn (q - 1))) ∈ D0 ∩ ψ ⁻¹' Uf :=
    ⟨⟨zero_mem_disc.mpr hϱ_k, Metric.mem_ball_self hσ⟩, by change ψ (0, 0) ∈ Uf; rw [hψ0]; exact h0Uf⟩
  obtain ⟨δu, hδu_pos, hδu_ball⟩ := Metric.isOpen_iff.mp hpre_open _ h0_pre
  let ϱ₅ : ℝ := min ϱ₀ (min ϱ_k (δu / 2))
  let σ₅ : ℝ := min σ₀ (min σ (δu / 2))
  have hϱ₅_pos : 0 < ϱ₅ := by positivity
  have hσ₅_pos : 0 < σ₅ := by positivity
  let D5 : Set (ℂ × Cn (q - 1)) := disc ϱ₅ ×ˢ Metric.ball (0 : Cn (q - 1)) σ₅
  have hD5_sub : D5 ⊆ D0 ∩ ψ ⁻¹' Uf := fun p hp => by
    apply hδu_ball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hp1 : ‖p.1‖ < ϱ₅ := by simpa [disc, Metric.mem_ball, dist_zero_right] using hp.1
    have hp2 : ‖p.2‖ < σ₅ := by simpa [Metric.mem_ball, dist_zero_right] using hp.2
    have hϱ₅_le : ϱ₅ ≤ δu / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hσ₅_le : σ₅ ≤ δu / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · rw [dist_zero_right]; linarith
    · rw [dist_zero_right]; linarith
  have hgTilde_cd : ContDiffOn ℝ ∞ (fun p : ℂ × Cn (q - 1) => f (ψ p)) D5 :=
    hfUf.comp ((hψ_cd.mono (hD5_sub.trans Set.inter_subset_left)))
      fun p hp => (hD5_sub hp).2
  have hord_van : ∀ s ∈ Metric.closedBall (0 : Cn (q - 1)) (σ₅ / 2),
      ∀ u w : ℕ, u + w < m →
        (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w]
          (fun ζ => f (ψ (ζ, s)))) 0 = 0 := by
    intro s hs u w huw
    have hs_mem : s ∈ Metric.ball (0 : Cn (q - 1)) σ₅ :=
      Metric.closedBall_subset_ball (by linarith) hs
    have ha_mem : aFun s ∈ Metric.ball a₀ σ := by
      rw [← haFun_ball]
      exact Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hs_mem
    have hcongr : (fun ζ => f (γ_k (ζ, aFun s))) =ᶠ[𝓝 (0 : ℂ)] fun ζ => f (ψ (ζ, s)) := by
      refine Filter.eventually_of_mem ((isOpen_disc ϱ₅).mem_nhds (zero_mem_disc.mpr hϱ₅_pos))
        fun ζ hζ => ?_
      have hζ_k : ζ ∈ disc ϱ_k :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hζ
      dsimp only
      rw [hγ_eq (aFun s) ha_mem ζ hζ_k]
    have hord_φ : (m : ℕ∞) ≤ ord (fun ζ => f (ψ (ζ, s))) := by
      rw [← ord_congr_complex hcongr]
      exact hord (aFun s) ha_mem
    rw [ord_complex_eq, le_ordScalar_iff] at hord_φ
    exact hord_φ u w huw
  obtain ⟨C, hC, hbound⟩ := step5_taylor_helper hm_pos hϱ₅_pos hσ₅_pos hgTilde_cd hord_van
  let ϱ₄ : ℝ := ϱ₅ / 2
  let σ₄ : ℝ := σ₅ / 2
  have hσ₄_pos : 0 < σ₄ := by positivity
  have h𝒮_cont : ContinuousAt 𝒮 ((0 : ℂ), t₀) :=
    h𝒮_diff.continuousOn.continuousAt
      (((isOpen_disc ϱ₀).prod Metric.isOpen_ball).mem_nhds
        ⟨zero_mem_disc.mpr hϱ₀, Metric.mem_ball_self hε₀'⟩)
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp h𝒮_cont σ₄ hσ₄_pos
  refine ⟨min ε₀ (min (ε₀' / 2) (η / 2)),
    min ϱ₄ (min (ϱ₀ / 2) (min (η / 2) (δ₀ ^ ((1 : ℝ) / (e_k : ℝ))))), C,
    by positivity, by positivity, hC,
    min_le_left _ _,
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro ζ t hζ ht
  have hζ_ϱ₄ : ζ ∈ Metric.closedBall (0 : ℂ) ϱ₄ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hζ.trans (min_le_left _ _)
  have hζ_ϱ₀ : ζ ∈ disc ϱ₀ := by
    rw [disc, Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hζ.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
  have ht_ε₀' : t ∈ Metric.ball t₀ ε₀' := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (ht.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
  have hdist : dist (ζ, t) ((0 : ℂ), t₀) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_zero_right]
      exact lt_of_le_of_lt (hζ.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))) (by linarith)
    · rw [dist_eq_norm]
      exact lt_of_le_of_lt (ht.trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
  have hs_mem : 𝒮 (ζ, t) ∈ Metric.closedBall (0 : Cn (q - 1)) σ₄ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs := hη_ball hdist
    rw [h𝒮_zero, dist_zero_right] at hs
    exact hs.le
  have hGeq : G (ζ, t) = G (ζ, t_star (ζ, aFun (𝒮 (ζ, t)))) := by
    rw [(h𝒮_eq ζ hζ_ϱ₀ t ht_ε₀').1]
  rw [hGeq]
  exact hbound ζ hζ_ϱ₄ (𝒮 (ζ, t)) hs_mem

/-- [c87:aux:W6-sheet-contact] Uniform polynomial decay `‖f(G(ζ, t))‖ ≤ C ‖ζ‖^m` on a Puiseux sheet when `ord(f ∘ γ_k(·, a)) ≥ m` across a Proposition 3.1 chart. -/
theorem sheetContact :
    (∀ {n q : ℕ} (hq2 : 2 ≤ q) (hq_le : q ≤ n)
        {a₀ : Cn (Nq n q)} {σ ϱ_k : ℝ} {e_k : ℕ}
        (hσ : 0 < σ) (hϱ_k : 0 < ϱ_k) (he_k : 1 ≤ e_k)
        {t₀ : Cn (q - 1)} {ε₀ δ₀ ε₁ : ℝ}
        (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (hε₁ : 0 < ε₁)
        (hε₁_le : ε₁ ≤ ε₀)
        (hϱ_le : ϱ_k ≤ δ₀ ^ ((1 : ℝ) / (e_k : ℝ)))
        {h_s : Cn (q - 1) → Cn (n - q)}
        {r_s : ℂ × Cn (q - 1) → Cn (n - q)}
        {t_star : ℂ × Cn (Nq n q) → Cn (q - 1)}
        (hh_s : DifferentiableOn ℂ h_s (Metric.ball t₀ ε₀))
        (hr_s : DifferentiableOn ℂ r_s
          (disc (δ₀ ^ ((1 : ℝ) / (e_k : ℝ))) ×ˢ Metric.ball t₀ ε₀))
        (ht_holo : DifferentiableOn ℂ t_star (disc ϱ_k ×ˢ Metric.ball a₀ σ))
        (ht_maps : Set.MapsTo t_star (disc ϱ_k ×ˢ Metric.ball a₀ σ)
          (Metric.ball t₀ ε₁))
        (ht_zero : t_star (0, a₀) = t₀),
      let G : ℂ × Cn (q - 1) → Cn n := fun p =>
        joinTU (n := n) (q := q) ((p.1 ^ e_k) • p.2) (p.1 ^ e_k)
          ((p.1 ^ e_k) • h_s p.2 + (p.1 ^ (e_k + 1)) • r_s p)
      let F : Cn (q - 1) → ℂ × Cn (Nq n q) → Cn (q - 1) := fun t p =>
        Cn.mk fun i : Fin (q - 1) =>
          t i - planeCoeff p.2 i ⟨0, by omega⟩ -
            ∑ l : Fin (n - q),
              planeCoeff p.2 i ⟨l.val + 1, by omega⟩ *
                (h_s t l + p.1 * r_s (p.1, t) l)
      (∀ ζ ∈ disc ϱ_k, ∀ a ∈ Metric.ball a₀ σ, F (t_star (ζ, a)) (ζ, a) = 0) →
      Function.Bijective (fderiv ℂ (fun t : Cn (q - 1) => F t (0, a₀)) t₀) →
      ∀ {γ_k : ℂ × Cn (Nq n q) → Cn n},
        (∀ a ∈ Metric.ball a₀ σ, ∀ ζ ∈ disc ϱ_k,
          γ_k (ζ, a) = G (ζ, t_star (ζ, a))) →
        ∀ {f : Cn n → ℂ}, SmoothNear f 0 →
          ∀ {m : ℕ},
            (∀ a ∈ Metric.ball a₀ σ,
              (m : ℕ∞) ≤ ord (fun ζ : ℂ => f (γ_k (ζ, a)))) →
            ∃ ε₃ ϱ₃ C : ℝ,
              0 < ε₃ ∧ 0 < ϱ₃ ∧ 0 < C ∧
              ε₃ ≤ ε₀ ∧ ϱ₃ ≤ δ₀ ^ ((1 : ℝ) / (e_k : ℝ)) ∧
              ∀ (ζ : ℂ) (t : Cn (q - 1)),
                ‖ζ‖ ≤ ϱ₃ → ‖t - t₀‖ ≤ ε₃ →
                  ‖f (G (ζ, t))‖ ≤ C * ‖ζ‖ ^ m) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) {ϱ_k : ℝ} (hϱ_k : 0 < ϱ_k)
        {γ_k : ℂ → Cn n}
        (hγ_holo : DifferentiableOn ℂ γ_k (disc ϱ_k))
        (hγ_zero : γ_k 0 = 0)
        {f : Cn n → ℂ} (hf : SmoothNear f 0)
        {m : ℕ} (hord : (m : ℕ∞) ≤ ord (f ∘ γ_k)),
      ∃ ϱ₃ C : ℝ,
        0 < ϱ₃ ∧ 0 < C ∧ ϱ₃ ≤ ϱ_k ∧
        ∀ ζ : ℂ, ‖ζ‖ ≤ ϱ₃ → ‖f (γ_k ζ)‖ ≤ C * ‖ζ‖ ^ m) := by
  refine ⟨?_, ?_⟩
  · intro n q hq2 hq_le a₀ σ ϱ_k e_k hσ hϱ_k he_k t₀ ε₀ δ₀ ε₁ hε₀ hδ₀ hε₁ hε₁_le hϱ_le
      h_s r_s t_star hh_s hr_s ht_holo ht_maps ht_zero G F hF_zero hB_bij γ_k hγ_eq f hf m hord
    by_cases hm : m = 0
    · subst hm
      let _ := hσ; let _ := hϱ_k; let _ := hε₁; let _ := hε₁_le; let _ := hϱ_le
      let _ := ht_holo; let _ := ht_maps; let _ := ht_zero; let _ := hF_zero; let _ := hB_bij
      let _ := hγ_eq; let _ := hord
      exact sheetContact_ge2_m0 hq2 hq_le he_k hε₀ hδ₀ hh_s hr_s hf
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      exact sheetContact_ge2_pos hq2 hq_le hσ hϱ_k he_k hε₀ hδ₀ hε₁ hε₁_le hϱ_le
        hh_s hr_s ht_holo ht_maps ht_zero hF_zero hB_bij hγ_eq hf hm_pos hord
  · intro n hn ϱ_k hϱ_k γ_k hγ_holo hγ_zero f hf m hord
    exact sheetContact_one hn hϱ_k hγ_holo hγ_zero hf hord

end Catlin.C87.W6
