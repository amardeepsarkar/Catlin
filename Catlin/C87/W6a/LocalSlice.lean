import Catlin.C87.W6a.GoodSet
import Catlin.C87.W6a.Leading
import Catlin.Cited.ImplicitFunctionHolomorphic
import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.AnalyticGeometry.TangentCone

set_option autoImplicit false

open scoped Topology
open Catlin

namespace Catlin.C87.W6

private theorem tildeD_smul {q : ℕ} (d : Cn q → ℂ) (c : ℂ) (w : Cn q) :
    tildeD d (c • w) = c ^ initialTaylorDeg d * tildeD d w := by
  dsimp [tildeD, initialTaylorPoly, homogTaylorPoly, Poly.toFn, Poly.zeval]
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hm : midxAbs α = initialTaylorDeg d := mem_homogMidxFinset.mp hα
  have hz : MvPolynomial.eval
      (Sum.elim (fun j => (c • w) j) fun j => starRingEnd ℂ ((c • w) j))
      (Poly.zmono α 0 : Poly (Fin q)) =
      c ^ initialTaylorDeg d *
        MvPolynomial.eval (Sum.elim (fun j => w j) fun j => starRingEnd ℂ (w j))
          (Poly.zmono α 0 : Poly (Fin q)) := by
    change Poly.zeval (Poly.zmono α 0 : Poly (Fin q)) (fun j => (c • w) j) =
      c ^ initialTaylorDeg d * Poly.zeval (Poly.zmono α 0 : Poly (Fin q)) (fun j => w j)
    rw [Poly.zeval_mono, Poly.zeval_mono]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
      PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : (∑ i : Fin q, α i) = initialTaylorDeg d := hm
    rw [hsum]
  have hz' : MvPolynomial.eval
      (Sum.elim (fun j => c * w j) fun i => starRingEnd ℂ c * starRingEnd ℂ (w i))
      (Poly.zmono α 0 : Poly (Fin q)) =
      c ^ initialTaylorDeg d *
        MvPolynomial.eval (Sum.elim (fun j => w j) fun i => starRingEnd ℂ (w i))
          (Poly.zmono α 0 : Poly (Fin q)) := by
    simpa [PiLp.smul_apply, smul_eq_mul, map_mul] using hz
  rw [hz']
  ring

private theorem joinTU_coord_lt {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) (i : Fin (q - 1)) :
    joinTU (n := n) (q := q) t s u ⟨i.val, by omega⟩ = t i := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  simp [joinTU, hcond, i.isLt]

private theorem joinTU_coord_q {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    joinTU (n := n) (q := q) t s u ⟨q - 1, by omega⟩ = s := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  simp [joinTU, hcond]

private theorem joinTU_coord_gt {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) (l : Fin (n - q)) :
    joinTU (n := n) (q := q) t s u ⟨q + l.val, by omega⟩ = u l := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  have h1 : ¬ (q + l.val < q - 1) := by omega
  have h2 : ¬ (q + l.val = q - 1) := by omega
  have h3 : (⟨q + l.val - q, by omega⟩ : Fin (n - q)) = l := Fin.ext (by dsimp; omega)
  rw [joinTU, dite_eq_left hcond, Cn.mk_apply, dite_eq_right h1, dite_eq_right h2, h3]

private theorem joinTU_eq_iff {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {t₁ t₂ : Cn (q - 1)} {s₁ s₂ : ℂ} {u₁ u₂ : Cn (n - q)} :
    joinTU (n := n) (q := q) t₁ s₁ u₁ = joinTU (n := n) (q := q) t₂ s₂ u₂ ↔
      t₁ = t₂ ∧ s₁ = s₂ ∧ u₁ = u₂ := by
  constructor
  · intro heq
    refine ⟨Cn.ext fun i => ?_, ?_, Cn.ext fun l => ?_⟩
    · have h := congrArg (fun z : Cn n => z ⟨i.val, by omega⟩) heq
      simpa [joinTU_coord_lt hq1 hqn] using h
    · have h := congrArg (fun z : Cn n => z ⟨q - 1, by omega⟩) heq
      simpa [joinTU_coord_q hq1 hqn] using h
    · have h := congrArg (fun z : Cn n => z ⟨q + l.val, by omega⟩) heq
      simpa [joinTU_coord_gt hq1 hqn] using h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem smul_joinTU {n q : ℕ} (c : ℂ) (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    c • joinTU (n := n) (q := q) t s u =
      joinTU (n := n) (q := q) (c • t) (c * s) (c • u) := by
  by_cases hcond : 1 ≤ q ∧ q ≤ n
  · apply Cn.ext
    intro k
    rw [PiLp.smul_apply, smul_eq_mul, joinTU, dite_eq_left hcond, joinTU, dite_eq_left hcond,
      Cn.mk_apply, Cn.mk_apply]
    split_ifs <;> simp [PiLp.smul_apply, smul_eq_mul]
  · simp [joinTU, hcond]

private theorem projFirst_joinTU {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    projFirst q (joinTU (n := n) (q := q) t s u) = joinTU (n := q) (q := q) t s 0 := by
  have hcn : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  have hcq : 1 ≤ q ∧ q ≤ q := ⟨hq1, le_rfl⟩
  apply Cn.ext
  intro k
  have hlt : k.val < n := lt_of_lt_of_le k.isLt hqn
  change (if h : k.val < n then joinTU (n := n) (q := q) t s u ⟨k.val, h⟩ else 0) = _
  rw [dite_eq_left hlt, joinTU, dite_eq_left hcn, joinTU, dite_eq_left hcq, Cn.mk_apply, Cn.mk_apply]
  split_ifs with hk1 hk2
  · rfl
  · rfl
  · exfalso
    have hk_q : k.val < q := k.isLt
    simp only at hk1 hk2
    omega

private theorem kappaT_joinTU {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) {s : ℂ} (hs : s ≠ 0) (u : Cn (n - q)) :
    kappaT q (joinTU (n := n) (q := q) (s • t) s (s • u)) = t := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  apply Cn.ext
  intro i
  rw [kappaT, dite_eq_left hcond, Cn.mk_apply,
    joinTU_coord_lt hq1 hqn, joinTU_coord_q hq1 hqn]
  simp [PiLp.smul_apply, smul_eq_mul, hs]

private theorem kappaU_joinTU {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) {s : ℂ} (hs : s ≠ 0) (u : Cn (n - q)) :
    kappaU q (joinTU (n := n) (q := q) (s • t) s (s • u)) = u := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  apply Cn.ext
  intro l
  rw [kappaU, dite_eq_left hcond, Cn.mk_apply,
    joinTU_coord_gt hq1 hqn, joinTU_coord_q hq1 hqn]
  simp [PiLp.smul_apply, smul_eq_mul, hs]

private theorem projFirst_eq_joinTU_of_ne {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {z : Cn n} (hzq : z ⟨q - 1, by omega⟩ ≠ 0) :
    projFirst q z =
      joinTU (n := q) (q := q) (z ⟨q - 1, by omega⟩ • kappaT q z) (z ⟨q - 1, by omega⟩) 0 := by
  have hcq : 1 ≤ q ∧ q ≤ q := ⟨hq1, le_rfl⟩
  have hcn : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  apply Cn.ext
  intro i
  have hlt : i.val < n := lt_of_lt_of_le i.isLt hqn
  change (if h : i.val < n then z ⟨i.val, h⟩ else 0) = _
  rw [dite_eq_left hlt, joinTU, dite_eq_left hcq]
  dsimp only
  split_ifs with hi1 hi2
  · simp [kappaT, hcn, mul_div_cancel₀ _ hzq]
  · exact congrArg z (Fin.ext hi2)
  · exfalso; have := i.isLt; omega

private theorem joinTU_eq_split {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (t : Cn (q - 1)) (s : ℂ) (u : Cn (n - q)) :
    joinTU (n := n) (q := q) t s u =
      joinTU (n := n) (q := q) 0 s 0 +
        (joinTU (n := n) (q := q) t 0 0 + joinTU (n := n) (q := q) 0 0 u) := by
  have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  apply Cn.ext
  intro k
  rw [PiLp.add_apply, PiLp.add_apply, joinTU, dite_eq_left hcond, joinTU, dite_eq_left hcond,
    joinTU, dite_eq_left hcond, joinTU, dite_eq_left hcond,
    Cn.mk_apply, Cn.mk_apply, Cn.mk_apply, Cn.mk_apply]
  split_ifs <;> simp

private noncomputable def joinTUTCLM {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Cn (q - 1) →L[ℂ] Cn n :=
  ({ toFun := fun t => joinTU (n := n) (q := q) t 0 0
     map_add' := fun t₁ t₂ => by
       have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
       apply Cn.ext; intro k
       rw [PiLp.add_apply, joinTU, dite_eq_left hcond, joinTU, dite_eq_left hcond,
         joinTU, dite_eq_left hcond, Cn.mk_apply, Cn.mk_apply, Cn.mk_apply]
       split_ifs <;> simp
     map_smul' := fun c t => by
       simpa [smul_zero, mul_zero] using (smul_joinTU (n := n) (q := q) c t 0 0).symm } :
    Cn (q - 1) →ₗ[ℂ] Cn n).toContinuousLinearMap

private noncomputable def joinTUUCLM {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Cn (n - q) →L[ℂ] Cn n :=
  ({ toFun := fun u => joinTU (n := n) (q := q) 0 0 u
     map_add' := fun u₁ u₂ => by
       have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
       apply Cn.ext; intro k
       rw [PiLp.add_apply, joinTU, dite_eq_left hcond, joinTU, dite_eq_left hcond,
         joinTU, dite_eq_left hcond, Cn.mk_apply, Cn.mk_apply, Cn.mk_apply]
       split_ifs <;> simp
     map_smul' := fun c u => by
       simpa [smul_zero, mul_zero] using (smul_joinTU (n := n) (q := q) c 0 0 u).symm } :
    Cn (n - q) →ₗ[ℂ] Cn n).toContinuousLinearMap

private noncomputable def planeUpperCLM {n q : ℕ} (hqn : q ≤ n) (a : Cn (Nq n q)) :
    Cn (n - q) →L[ℂ] Cn (q - 1) :=
  ({ toFun := fun u => Cn.mk fun i : Fin (q - 1) =>
       ∑ l : Fin (n - q), planeCoeff a i ⟨l.val + 1, by omega⟩ * u l
     map_add' := fun u₁ u₂ => by
       apply Cn.ext; intro i
       simp [mul_add, Finset.sum_add_distrib]
     map_smul' := fun c u => by
       apply Cn.ext; intro i
       simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
       refine Finset.sum_congr rfl fun l _ => by ring } :
    Cn (n - q) →ₗ[ℂ] Cn (q - 1)).toContinuousLinearMap

private theorem sum_fin_succ_cast {n q : ℕ} (hqn : q ≤ n) (f : Fin (n + 1 - q) → ℂ) :
    ∑ j : Fin (n + 1 - q), f j =
      f ⟨0, by omega⟩ + ∑ l : Fin (n - q), f ⟨l.val + 1, by omega⟩ := by
  have heq : n + 1 - q = (n - q) + 1 := by omega
  let e : Fin ((n - q) + 1) ≃ Fin (n + 1 - q) := finCongr heq.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_succ]
  congr 1

private theorem differentiableOn_cn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : E → Cn m} {s : Set E} :
    DifferentiableOn ℂ f s ↔ ∀ k : Fin m, DifferentiableOn ℂ (fun x => f x k) s := by
  constructor
  · intro hf k
    exact (EuclideanSpace.proj k : Cn m →L[ℂ] ℂ).differentiable.comp_differentiableOn hf
  · intro hcoord
    have hsum : f = fun x => ∑ k : Fin m, (f x k) • (Cn.e k : Cn m) := by
      funext x
      exact Cn.eq_sum_smul_e (f x)
    rw [hsum]
    exact DifferentiableOn.fun_sum fun k _ => (hcoord k).smul_const (Cn.e k)

private theorem finset_min_pos {α : Type*} (s : Finset α) {init : ℝ} (hinit : 0 < init)
    (f : α → ℝ) (hf : ∀ x ∈ s, 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ m ≤ init ∧ ∀ x ∈ s, m ≤ f x := by
  classical
  let S : Finset ℝ := insert init (s.image f)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.inf' hSne id, ?_, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact hinit
    · rcases Finset.mem_image.mp hr_img with ⟨x, hx, rfl⟩
      exact hf x hx
  · exact Finset.inf'_le id (Finset.mem_insert_self _ _)
  · intro x hx
    exact Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))

private theorem step7_holo {n q : ℕ} (hqn : q ≤ n)
    {hk : Cn (q - 1) → Cn (n - q)} {rk : ℂ × Cn (q - 1) → Cn (n - q)}
    {t₀ : Cn (q - 1)} {ε₀ Rk : ℝ}
    (hhk : DifferentiableOn ℂ hk (Metric.ball t₀ ε₀))
    (hrk : DifferentiableOn ℂ rk (disc Rk ×ˢ Metric.ball t₀ ε₀)) :
    DifferentiableOn ℂ
      (Function.uncurry fun (t : Cn (q - 1)) (p : ℂ × Cn (Nq n q)) =>
        Cn.mk fun i : Fin (q - 1) =>
          t i - planeCoeff p.2 i ⟨0, by omega⟩ -
            ∑ l : Fin (n - q),
              planeCoeff p.2 i ⟨l.val + 1, by omega⟩ * (hk t l + p.1 * rk (p.1, t) l))
      (Metric.ball t₀ ε₀ ×ˢ (disc Rk ×ˢ (Set.univ : Set (Cn (Nq n q))))) := by
  let Ωk : Set (Cn (q - 1) × (ℂ × Cn (Nq n q))) :=
    Metric.ball t₀ ε₀ ×ˢ (disc Rk ×ˢ Set.univ)
  change DifferentiableOn ℂ _ Ωk
  rw [differentiableOn_cn_iff]
  intro i
  change DifferentiableOn ℂ
    (fun x : Cn (q - 1) × (ℂ × Cn (Nq n q)) =>
      x.1 i - planeCoeff x.2.2 i ⟨0, by omega⟩ -
        ∑ l : Fin (n - q),
          planeCoeff x.2.2 i ⟨l.val + 1, by omega⟩ *
            (hk x.1 l + x.2.1 * rk (x.2.1, x.1) l)) Ωk
  have h_t : DifferentiableOn ℂ (fun x : Cn (q - 1) × (ℂ × Cn (Nq n q)) => x.1 i) Ωk :=
    ((EuclideanSpace.proj i : Cn (q - 1) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ (Cn (q - 1)) (ℂ × Cn (Nq n q)))).differentiable.differentiableOn
  have h_coeff : ∀ j : Fin (n + 1 - q),
      DifferentiableOn ℂ (fun x : Cn (q - 1) × (ℂ × Cn (Nq n q)) => planeCoeff x.2.2 i j) Ωk := by
    intro j
    exact ((EuclideanSpace.proj (finProdFinEquiv (i, j)) : Cn (Nq n q) →L[ℂ] ℂ).comp
      ((ContinuousLinearMap.snd ℂ ℂ (Cn (Nq n q))).comp
        (ContinuousLinearMap.snd ℂ (Cn (q - 1)) (ℂ × Cn (Nq n q))))).differentiable.differentiableOn
  have h_h : ∀ l : Fin (n - q),
      DifferentiableOn ℂ (fun x : Cn (q - 1) × (ℂ × Cn (Nq n q)) => hk x.1 l) Ωk := by
    intro l
    have hcomp : DifferentiableOn ℂ (fun x : Cn (q - 1) × (ℂ × Cn (Nq n q)) => hk x.1) Ωk :=
      hhk.comp differentiableOn_fst fun x hx => hx.1
    exact (EuclideanSpace.proj l : Cn (n - q) →L[ℂ] ℂ).differentiable.comp_differentiableOn hcomp
  have h_ζ : DifferentiableOn ℂ (fun x : Cn (q - 1) × (ℂ × Cn (Nq n q)) => x.2.1) Ωk :=
    ((ContinuousLinearMap.fst ℂ ℂ (Cn (Nq n q))).comp
      (ContinuousLinearMap.snd ℂ (Cn (q - 1)) (ℂ × Cn (Nq n q)))).differentiable.differentiableOn
  have h_r : ∀ l : Fin (n - q),
      DifferentiableOn ℂ (fun x : Cn (q - 1) × (ℂ × Cn (Nq n q)) => rk (x.2.1, x.1) l) Ωk := by
    intro l
    have hmap : DifferentiableOn ℂ
        (fun x : Cn (q - 1) × (ℂ × Cn (Nq n q)) => (x.2.1, x.1)) Ωk :=
      h_ζ.prodMk differentiableOn_fst
    have hcomp : DifferentiableOn ℂ
        (fun x : Cn (q - 1) × (ℂ × Cn (Nq n q)) => rk (x.2.1, x.1)) Ωk :=
      hrk.comp hmap fun x hx => ⟨hx.2.1, hx.1⟩
    exact (EuclideanSpace.proj l : Cn (n - q) →L[ℂ] ℂ).differentiable.comp_differentiableOn hcomp
  refine (h_t.sub (h_coeff ⟨0, by omega⟩)).sub (DifferentiableOn.fun_sum fun l _ => ?_)
  exact (h_coeff ⟨l.val + 1, by omega⟩).mul ((h_h l).add (h_ζ.mul (h_r l)))

private theorem step8_branch {n q : ℕ} (hq2 : 2 ≤ q)
    {F : Cn (q - 1) → ℂ × Cn (Nq n q) → Cn (q - 1)}
    {t₀ : Cn (q - 1)} {a₀ : Cn (Nq n q)} {ε₀ Rk : ℝ}
    (hε₀ : 0 < ε₀) (hRk : 0 < Rk)
    (hDiff : DifferentiableOn ℂ (Function.uncurry F)
      (Metric.ball t₀ ε₀ ×ˢ (disc Rk ×ˢ (Set.univ : Set (Cn (Nq n q))))))
    (hF0 : F t₀ (0, a₀) = 0)
    (hBij : Function.Bijective (fderiv ℂ (fun t : Cn (q - 1) => F t (0, a₀)) t₀)) :
    ∃ εk ϱk σk : ℝ, ∃ tk : ℂ × Cn (Nq n q) → Cn (q - 1),
      0 < εk ∧ 0 < ϱk ∧ 0 < σk ∧
      εk ≤ ε₀ ∧ ϱk ≤ Rk ∧
      DifferentiableOn ℂ tk (disc ϱk ×ˢ Metric.ball a₀ σk) ∧
      Set.MapsTo tk (disc ϱk ×ˢ Metric.ball a₀ σk) (Metric.ball t₀ εk) ∧
      tk (0, a₀) = t₀ ∧
      (∀ ζ ∈ disc ϱk, ∀ a ∈ Metric.ball a₀ σk, ∀ t ∈ Metric.ball t₀ εk,
        F t (ζ, a) = 0 ↔ t = tk (ζ, a)) := by
  have hΩ_open : IsOpen (Metric.ball t₀ ε₀ ×ˢ (disc Rk ×ˢ (Set.univ : Set (Cn (Nq n q))))) :=
    Metric.isOpen_ball.prod ((isOpen_disc Rk).prod isOpen_univ)
  have h0_mem : (t₀, (0, a₀)) ∈ Metric.ball t₀ ε₀ ×ˢ (disc Rk ×ˢ (Set.univ : Set (Cn (Nq n q)))) :=
    ⟨Metric.mem_ball_self hε₀, zero_mem_disc.mpr hRk, Set.mem_univ a₀⟩
  obtain ⟨εk, ϱk, σk, tk, hεk, hϱk, hσk, hsubk, hdiffk, hmapsk, hzerok, hiffk, _, _⟩ :=
    Cited.implicitFunctionHolomorphic_prodParam hΩ_open h0_mem hDiff hF0 hBij
  have ht0_mem : t₀ ∈ Metric.ball t₀ εk := Metric.mem_ball_self hεk
  have h0_disc : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ϱk := Metric.mem_ball_self hϱk
  have ha0_mem : a₀ ∈ Metric.ball a₀ σk := Metric.mem_ball_self hσk
  have hεk_le : εk ≤ ε₀ := by
    have hsub1 : Metric.ball t₀ εk ⊆ Metric.ball t₀ ε₀ := fun t ht =>
      (Set.mem_prod.mp (hsubk (Set.mk_mem_prod ht (Set.mk_mem_prod h0_disc ha0_mem)))).1
    by_contra hgt
    push Not at hgt
    have hq_sub : 0 < q - 1 := by omega
    let r : ℝ := (ε₀ + min εk (2 * ε₀)) / 2
    have hr_lt : r < εk := by
      dsimp [r]
      linarith [min_le_left εk (2 * ε₀), min_le_right εk (2 * ε₀)]
    have hr_gt : ε₀ < r := by
      dsimp [r]
      linarith [lt_min hgt (by linarith : ε₀ < 2 * ε₀)]
    have hr_pos : 0 < r := lt_trans hε₀ hr_gt
    let t' : Cn (q - 1) := t₀ + (r : ℂ) • Cn.e ⟨0, hq_sub⟩
    have hdist : dist t' t₀ = r := by
      simp [t', dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    have ht'_mem : t' ∈ Metric.ball t₀ εk := by rw [Metric.mem_ball, hdist]; exact hr_lt
    have ht'_mem0 : t' ∈ Metric.ball t₀ ε₀ := hsub1 ht'_mem
    rw [Metric.mem_ball, hdist] at ht'_mem0
    linarith
  have hϱk_le : ϱk ≤ Rk := by
    have hsub2 : disc ϱk ⊆ disc Rk := fun ζ hζ =>
      (Set.mem_prod.mp
        (Set.mem_prod.mp (hsubk (Set.mk_mem_prod ht0_mem (Set.mk_mem_prod hζ ha0_mem)))).2).1
    by_contra hgt
    push Not at hgt
    let r : ℝ := (Rk + min ϱk (2 * Rk)) / 2
    have hr_lt : r < ϱk := by
      dsimp [r]
      linarith [min_le_left ϱk (2 * Rk), min_le_right ϱk (2 * Rk)]
    have hr_gt : Rk < r := by
      dsimp [r]
      linarith [lt_min hgt (by linarith : Rk < 2 * Rk)]
    have hr_pos : 0 < r := lt_trans hRk hr_gt
    have hmem : (r : ℂ) ∈ disc ϱk := by
      rw [disc, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]
      exact hr_lt
    have hmem0 := hsub2 hmem
    rw [disc, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos] at hmem0
    linarith
  exact ⟨εk, ϱk, σk, tk, hεk, hϱk, hσk, hεk_le, hϱk_le, hdiffk, hmapsk, hzerok, hiffk⟩

private theorem step11_r_bound {n q : ℕ}
    {rk : ℂ × Cn (q - 1) → Cn (n - q)} {t₀ : Cn (q - 1)} {ε₀ ε₁ Rk target : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_lt : ε₁ < ε₀) (hRk_pos : 0 < Rk) (htarget : 0 < target)
    (hr : DifferentiableOn ℂ rk (disc Rk ×ˢ Metric.ball t₀ ε₀)) :
    ∃ r_bd : ℝ, 0 < r_bd ∧ ∀ ζ ∈ disc r_bd, ∀ t ∈ Metric.ball t₀ ε₁,
      ‖ζ‖ * ‖rk (ζ, t)‖ < target := by
  let r₀ : ℝ := Rk / 2
  have hr₀_pos : 0 < r₀ := half_pos hRk_pos
  have hr₀_lt : r₀ < Rk := half_lt_self hRk_pos
  let Kk : Set (ℂ × Cn (q - 1)) := Metric.closedBall (0 : ℂ) r₀ ×ˢ Metric.closedBall t₀ ε₁
  have hKk_comp : IsCompact Kk :=
    (isCompact_closedBall (0 : ℂ) r₀).prod (isCompact_closedBall t₀ ε₁)
  have hKk_sub : Kk ⊆ disc Rk ×ˢ Metric.ball t₀ ε₀ := by
    rintro ⟨ζ, t⟩ ⟨hζ, ht⟩
    refine ⟨?_, ?_⟩
    · rw [disc, Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      exact lt_of_le_of_lt hζ hr₀_lt
    · rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at ht
      exact lt_of_le_of_lt ht hε₁_lt
  have hcont : ContinuousOn rk Kk := hr.continuousOn.mono hKk_sub
  obtain ⟨Mk, hMk⟩ := hKk_comp.exists_bound_of_continuousOn hcont
  have hMk_nonneg : 0 ≤ Mk := by
    have hmem0 : ((0 : ℂ), t₀) ∈ Kk :=
      ⟨Metric.mem_closedBall_self hr₀_pos.le, Metric.mem_closedBall_self hε₁_pos.le⟩
    exact le_trans (norm_nonneg _) (hMk _ hmem0)
  let r_bd : ℝ := min r₀ (target / (Mk + 1))
  have hr_bd_pos : 0 < r_bd := lt_min hr₀_pos (div_pos htarget (by linarith))
  refine ⟨r_bd, hr_bd_pos, fun ζ hζ t ht => ?_⟩
  have hζ_norm : ‖ζ‖ < r_bd := by simpa [disc, Metric.mem_ball, dist_zero_right] using hζ
  have hmem_Kk : (ζ, t) ∈ Kk := by
    refine ⟨?_, Metric.ball_subset_closedBall ht⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans hζ_norm.le (min_le_left _ _)
  have hr_le : ‖rk (ζ, t)‖ ≤ Mk := hMk (ζ, t) hmem_Kk
  have hζ_lt_div : ‖ζ‖ < target / (Mk + 1) := lt_of_lt_of_le hζ_norm (min_le_right _ _)
  calc ‖ζ‖ * ‖rk (ζ, t)‖
      ≤ ‖ζ‖ * Mk := mul_le_mul_of_nonneg_left hr_le (norm_nonneg ζ)
    _ ≤ ‖ζ‖ * (Mk + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg ζ)
    _ < (target / (Mk + 1)) * (Mk + 1) := mul_lt_mul_of_pos_right hζ_lt_div (by linarith)
    _ = target := div_mul_cancel₀ target (by linarith)

private theorem step11_cont_rad {n q : ℕ}
    {hk : Cn (q - 1) → Cn (n - q)} {tk : ℂ × Cn (Nq n q) → Cn (q - 1)}
    {t₀ : Cn (q - 1)} {u₀ : Cn (n - q)} {a₀ : Cn (Nq n q)}
    {ε₀ ϱ'k σ'k ε₁ b : ℝ}
    (hε₀ : 0 < ε₀) (hϱ'k : 0 < ϱ'k) (hσ'k : 0 < σ'k) (hε₁ : 0 < ε₁) (hb : 0 < b)
    (hhk : DifferentiableOn ℂ hk (Metric.ball t₀ ε₀))
    (hhk0 : hk t₀ = u₀)
    (htk : DifferentiableOn ℂ tk (disc ϱ'k ×ˢ Metric.ball a₀ σ'k))
    (htk0 : tk (0, a₀) = t₀) :
    ∃ s : ℝ, 0 < s ∧ s ≤ ϱ'k ∧ s ≤ σ'k ∧
      ∀ ζ ∈ disc s, ∀ a ∈ Metric.ball a₀ s,
        tk (ζ, a) ∈ Metric.ball t₀ ε₁ ∧ ‖hk (tk (ζ, a)) - u₀‖ < b / 2 := by
  have hopen_k : IsOpen (disc ϱ'k ×ˢ Metric.ball a₀ σ'k) :=
    (isOpen_disc ϱ'k).prod Metric.isOpen_ball
  have h0_mem : ((0 : ℂ), a₀) ∈ disc ϱ'k ×ˢ Metric.ball a₀ σ'k :=
    ⟨zero_mem_disc.mpr hϱ'k, Metric.mem_ball_self hσ'k⟩
  have hcont_t : ContinuousAt tk ((0 : ℂ), a₀) :=
    htk.continuousOn.continuousAt (hopen_k.mem_nhds h0_mem)
  have hcont_h : ContinuousAt hk t₀ :=
    hhk.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀))
  have hcont_h' : ContinuousAt hk (tk ((0 : ℂ), a₀)) := by rwa [htk0]
  have hcont_ht : ContinuousAt (fun p => hk (tk p)) ((0 : ℂ), a₀) :=
    hcont_h'.comp hcont_t
  obtain ⟨s₁, hs₁_pos, hs₁⟩ := Metric.continuousAt_iff.mp hcont_t ε₁ hε₁
  obtain ⟨s₂, hs₂_pos, hs₂⟩ := Metric.continuousAt_iff.mp hcont_ht (b / 2) (half_pos hb)
  let s : ℝ := min (min s₁ s₂) (min ϱ'k σ'k)
  have hs_pos : 0 < s := lt_min (lt_min hs₁_pos hs₂_pos) (lt_min hϱ'k hσ'k)
  refine ⟨s, hs_pos, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun ζ hζ a ha => ?_⟩
  have hdist_prod : dist (ζ, a) ((0 : ℂ), a₀) < s := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [disc, Metric.mem_ball] using hζ, Metric.mem_ball.mp ha⟩
  have ht_ball : tk (ζ, a) ∈ Metric.ball t₀ ε₁ := by
    rw [Metric.mem_ball, ← htk0]
    exact hs₁ (lt_of_lt_of_le hdist_prod ((min_le_left _ _).trans (min_le_left _ _)))
  have hh_lt : ‖hk (tk (ζ, a)) - u₀‖ < b / 2 := by
    rw [← dist_eq_norm, ← hhk0, ← htk0]
    exact hs₂ (lt_of_lt_of_le hdist_prod ((min_le_left _ _).trans (min_le_right _ _)))
  exact ⟨ht_ball, hh_lt⟩

/-- [c87:aux:W6-local-slice] Local holomorphic branch parametrizations of `V_q ∩ S_a` near a single projective tangent direction `y ∈ ℙ(S_{a⁰}) ∩ ℙ(C_0 V_q)`. -/
theorem localSlice {n q : ℕ} (hq2 : 2 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) (hadm : admissibleCoords q V)
    (cd : CoverData n q V) {a₀ : Cn (Nq n q)} (ha₀ : a₀ ∈ goodSet V cd)
    {y : ProjCn n}
    (hy : y ∈ projOfSet (planeSubspace a₀ : Set (Cn n)) ∩
      projOfSet (tangentCone (V.purePart q))) :
    (∃! p : Cn (q - 1) × Cn (n - q),
      ∃ hne : joinTU (n := n) (q := q) p.1 1 p.2 ≠ 0,
        ProjCn.mk (joinTU (n := n) (q := q) p.1 1 p.2) hne = y ∧
        tildeD cd.d (joinTU (n := q) (q := q) p.1 1 0) ≠ 0) ∧
    (∀ (t₀ : Cn (q - 1)) (u₀ : Cn (n - q))
        (hne : joinTU (n := n) (q := q) t₀ 1 u₀ ≠ 0),
      ProjCn.mk (joinTU (n := n) (q := q) t₀ 1 u₀) hne = y →
      tildeD cd.d (joinTU (n := q) (q := q) t₀ 1 0) ≠ 0 ∧
      ∀ {ε₀ δ₀ : ℝ}, 0 < ε₀ → 0 < δ₀ →
        (∀ t ∈ Metric.ball t₀ ε₀, ∀ s ∈ puncturedDisc δ₀,
          joinTU (n := q) (q := q) (s • t) s 0 ∈ cd.U' ∧
          cd.d (joinTU (n := q) (q := q) (s • t) s 0) ≠ 0) →
        ∀ {K : ℕ} {E : Fin K → Set (Cn n)} {e : Fin K → ℕ}
          {h : Fin K → Cn (q - 1) → Cn (n - q)}
          {r : Fin K → ℂ × Cn (q - 1) → Cn (n - q)},
          Pairwise (fun k₁ k₂ : Fin K => Disjoint (E k₁) (E k₂)) →
          cd.repVq ∩
              {z : Cn n |
                projFirst q z ∈
                  (fun p : Cn (q - 1) × ℂ =>
                    joinTU (n := q) (q := q) (p.2 • p.1) p.2 0) ''
                    (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ₀)} =
            ⋃ k : Fin K, E k →
          (∀ k : Fin K, 1 ≤ e k) →
          (∀ k : Fin K, DifferentiableOn ℂ (h k) (Metric.ball t₀ ε₀)) →
          (∀ k : Fin K,
            DifferentiableOn ℂ (r k)
              (disc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball t₀ ε₀)) →
          (∀ k : Fin K,
            Set.BijOn
              (fun p : ℂ × Cn (q - 1) =>
                joinTU (n := n) (q := q) ((p.1 ^ e k) • p.2) (p.1 ^ e k)
                  ((p.1 ^ e k) • h k p.2 + (p.1 ^ (e k + 1)) • r k p))
              (puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball t₀ ε₀)
              (E k)) →
          let J : Set (Fin K) := {k : Fin K | h k t₀ = u₀}
          let G : Fin K → ℂ × Cn (q - 1) → Cn n := fun k p =>
            joinTU (n := n) (q := q) ((p.1 ^ e k) • p.2) (p.1 ^ e k)
              ((p.1 ^ e k) • h k p.2 + (p.1 ^ (e k + 1)) • r k p)
          let F : Fin K → Cn (q - 1) → ℂ × Cn (Nq n q) → Cn (q - 1) :=
            fun k t p =>
              Cn.mk fun i : Fin (q - 1) =>
                t i - planeCoeff p.2 i ⟨0, by omega⟩ -
                  ∑ l : Fin (n - q),
                    planeCoeff p.2 i ⟨l.val + 1, by omega⟩ *
                      (h k t l + p.1 * r k (p.1, t) l)
          ∀ {ε_star : ℝ}, 0 < ε_star →
            ∃ (ε₁ b δ₁ σ₁ : ℝ) (t_sol : Fin K → ℂ × Cn (Nq n q) → Cn (q - 1)),
              0 < ε₁ ∧ 0 < b ∧ 0 < δ₁ ∧ 0 < σ₁ ∧
              ε₁ + b < ε_star ∧ ε₁ ≤ ε₀ ∧ δ₁ ≤ δ₀ ∧
              let ϱ : Fin K → ℝ := fun k => δ₁ ^ ((1 : ℝ) / (e k : ℝ))
              let U_y : Set (Cn n) :=
                {z : Cn n |
                  0 < ‖z ⟨q - 1, by omega⟩‖ ∧
                  ‖z ⟨q - 1, by omega⟩‖ < δ₁ ∧
                  ‖kappaT q z - t₀‖ < ε₁ ∧
                  ‖kappaU q z - u₀‖ < b}
              let γ : Fin K → ℂ × Cn (Nq n q) → Cn n :=
                fun k p => G k (p.1, t_sol k p)
              (∀ k ∈ J,
                DifferentiableOn ℂ (t_sol k) (disc (ϱ k) ×ˢ Metric.ball a₀ σ₁) ∧
                Set.MapsTo (t_sol k) (disc (ϱ k) ×ˢ Metric.ball a₀ σ₁)
                  (Metric.ball t₀ ε₁)) ∧
              (∀ a ∈ Metric.ball a₀ σ₁,
                (∀ k ∈ J,
                  (∀ ζ ∈ disc (ϱ k), γ k (ζ, a) ∈ planeChart (by omega) a) ∧
                  (fun ζ : ℂ => γ k (ζ, a)) '' puncturedDisc (ϱ k) ⊆
                    U_y ∩ cd.repVq) ∧
                cd.repVq ∩ (planeChart (by omega) a : Set (Cn n)) ∩ U_y =
                  ⋃ k ∈ J, (fun ζ : ℂ => γ k (ζ, a)) '' puncturedDisc (ϱ k) ∧
                J.PairwiseDisjoint
                  (fun k => (fun ζ : ℂ => γ k (ζ, a)) '' puncturedDisc (ϱ k)) ∧
                (∀ k ∈ J, Set.InjOn (fun ζ : ℂ => γ k (ζ, a)) (disc (ϱ k)))) ∧
              (∀ k ∈ J,
                (∀ ζ ∈ disc (ϱ k), ∀ a ∈ Metric.ball a₀ σ₁,
                  ∀ t ∈ Metric.ball t₀ ε₁,
                    F k t (ζ, a) = 0 ↔ t = t_sol k (ζ, a)) ∧
                Function.Bijective
                  (fderiv ℂ (fun t : Cn (q - 1) => F k t (0, a₀)) t₀))) := by
  have hq1 : 1 ≤ q := Nat.one_le_of_lt hq2
  let _ := hV
  let _ := hadm
  -- Step 1: `y ∉ ℙ(X')` by (G2), so `y_q ≠ 0` and `d̃(t⁰, 1) ≠ 0`; write `y = [t⁰ : 1 : u⁰]`.
  have hStep1 :
      (∃! p : Cn (q - 1) × Cn (n - q),
        ∃ hne : joinTU (n := n) (q := q) p.1 1 p.2 ≠ 0,
          ProjCn.mk (joinTU (n := n) (q := q) p.1 1 p.2) hne = y ∧
          tildeD cd.d (joinTU (n := q) (q := q) p.1 1 0) ≠ 0) ∧
      (∀ (t₀ : Cn (q - 1)) (u₀ : Cn (n - q))
          (hne : joinTU (n := n) (q := q) t₀ 1 u₀ ≠ 0),
        ProjCn.mk (joinTU (n := n) (q := q) t₀ 1 u₀) hne = y →
        tildeD cd.d (joinTU (n := q) (q := q) t₀ 1 0) ≠ 0) := by
    have hconeS : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (planeSubspace a₀ : Set (Cn n)),
        c • z ∈ (planeSubspace a₀ : Set (Cn n)) :=
      fun c _ z hz => (planeSubspace a₀).smul_mem c hz
    have hconeC : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ tangentCone (V.purePart q),
        c • z ∈ tangentCone (V.purePart q) :=
      fun c _ z hz => smul_mem_tangentCone c hz
    have hyS : y.rep ∈ (planeSubspace a₀ : Set (Cn n)) :=
      (mem_projOfSet_of_cone hconeS y).mp hy.1
    have hyC : y.rep ∈ tangentCone (V.purePart q) :=
      (mem_projOfSet_of_cone hconeC y).mp hy.2
    have hy_not_exc : y.rep ∉ exceptionalCone (q := q) V cd.d := by
      intro hmem
      have h0 := ha₀.2.1 ⟨hyS, hmem⟩
      exact y.rep_nonzero (Set.mem_singleton_iff.mp h0)
    have hprod_ne : y.rep ⟨q - 1, by omega⟩ * tildeD cd.d (projFirst q y.rep) ≠ 0 := by
      intro h0
      apply hy_not_exc
      refine ⟨hyC, ?_⟩
      have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hq_le⟩
      simpa [exceptionalCone, hcond] using h0
    have hyq_ne : y.rep ⟨q - 1, by omega⟩ ≠ 0 := left_ne_zero_of_mul hprod_ne
    have htd_rep : tildeD cd.d (projFirst q y.rep) ≠ 0 := right_ne_zero_of_mul hprod_ne
    let t₀ : Cn (q - 1) := kappaT q y.rep
    let u₀ : Cn (n - q) := kappaU q y.rep
    let c₀ : ℂ := (y.rep ⟨q - 1, by omega⟩)⁻¹
    have hc₀_ne : c₀ ≠ 0 := inv_ne_zero hyq_ne
    have hkap : joinTU (n := n) (q := q) t₀ 1 u₀ = c₀ • y.rep := by
      rw [← kappa_eq_joinTU hq1 hq_le hyq_ne]
      simp [kappa, hq1, hq_le, c₀]
    have hne₀ : joinTU (n := n) (q := q) t₀ 1 u₀ ≠ 0 := by
      rw [hkap]
      exact smul_ne_zero hc₀_ne y.rep_nonzero
    have hmk₀ : ProjCn.mk (joinTU (n := n) (q := q) t₀ 1 u₀) hne₀ = y := by
      have hmk_eq : ProjCn.mk (c₀ • y.rep) (smul_ne_zero hc₀_ne y.rep_nonzero) =
          ProjCn.mk y.rep y.rep_nonzero := by
        unfold ProjCn.mk
        exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 c₀ hc₀_ne, rfl⟩
      simpa [hkap, ProjCn.mk_rep] using hmk_eq
    have htd₀ : tildeD cd.d (joinTU (n := q) (q := q) t₀ 1 0) ≠ 0 := by
      have hpf : joinTU (n := q) (q := q) t₀ 1 0 = c₀ • projFirst q y.rep := by
        rw [← projFirst_joinTU hq1 hq_le t₀ 1 u₀, hkap, map_smul]
      rw [hpf, tildeD_smul]
      exact mul_ne_zero (pow_ne_zero _ hc₀_ne) htd_rep
    have huniq : ∀ (t₁ : Cn (q - 1)) (u₁ : Cn (n - q))
        (hne₁ : joinTU (n := n) (q := q) t₁ 1 u₁ ≠ 0),
        ProjCn.mk (joinTU (n := n) (q := q) t₁ 1 u₁) hne₁ = y →
        t₁ = t₀ ∧ u₁ = u₀ := by
      intro t₁ u₁ hne₁ hmk₁
      have heq_mk : ProjCn.mk (joinTU (n := n) (q := q) t₁ 1 u₁) hne₁ =
          ProjCn.mk (joinTU (n := n) (q := q) t₀ 1 u₀) hne₀ := hmk₁.trans hmk₀.symm
      obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq_mk
      have hα' : (α : ℂ) • joinTU (n := n) (q := q) t₀ 1 u₀ =
          joinTU (n := n) (q := q) t₁ 1 u₁ := hα
      rw [smul_joinTU, mul_one, joinTU_eq_iff hq1 hq_le] at hα'
      rcases hα' with ⟨ht, hα1, hu⟩
      have hα_one : (α : ℂ) = 1 := hα1
      rw [hα_one, one_smul] at ht hu
      exact ⟨ht.symm, hu.symm⟩
    refine ⟨⟨(t₀, u₀), ⟨hne₀, hmk₀, htd₀⟩, ?_⟩, ?_⟩
    · rintro ⟨t₁, u₁⟩ ⟨hne₁, hmk₁, _⟩
      obtain ⟨rfl, rfl⟩ := huniq t₁ u₁ hne₁ hmk₁
      rfl
    · intro t₁ u₁ hne₁ hmk₁
      obtain ⟨rfl, rfl⟩ := huniq t₁ u₁ hne₁ hmk₁
      exact htd₀
  refine ⟨hStep1.1, fun t₀ u₀ hne hmk => ⟨hStep1.2 t₀ u₀ hne hmk, ?_⟩⟩
  intro ε₀ δ₀ hε₀ hδ₀ hbase K E e h r hE_disj hV_B he hh hr hG J G F ε_star hε_star
  let Y : Set (ProjCn n) := projOfSet (tangentCone (V.purePart q))
  -- Step 2: (G3) smooth point and transversality of projective tangent spaces at `y`.
  have hStep2 :
      IsProjSmoothPoint Y y ∧
      projTangentSpace Y y ⊓
        projTangentSpace (projOfSet (planeSubspace a₀ : Set (Cn n))) y = ⊥ := by
    exact ha₀.2.2.2 y hy
  -- Step 3: Leading directions `(t, 1, h^k(t))` map `B(t₀, ε₀)` into `C₀(V_q)`.
  have hStep3 :
      ∀ (k : Fin K) (t : Cn (q - 1)), t ∈ Metric.ball t₀ ε₀ →
        joinTU (n := n) (q := q) t 1 (h k t) ∈ tangentCone (V.purePart q) :=
    (leading hq1 hq_le cd t₀ hε₀ hδ₀ hbase hE_disj hV_B he hh hr hG).1
  -- Step 4: Tangent vectors `(τ, 0, dh^k(t₀) τ)` along `t ↦ (t, 1, h^k(t))` lie in `T_y Y`.
  have hStep4 :
      ∀ k ∈ J, ∀ τ : Cn (q - 1),
        y.submodule.mkQ (joinTU (n := n) (q := q) τ 0 (fderiv ℂ (h k) t₀ τ)) ∈
          projTangentSpace Y y := by
    intro k hkJ τ
    have hk_eq : h k t₀ = u₀ := hkJ
    have hmk_rep : ProjCn.mk y.rep y.rep_nonzero =
        ProjCn.mk (joinTU (n := n) (q := q) t₀ 1 u₀) hne := (ProjCn.mk_rep y).trans hmk.symm
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk_rep
    have hc_ne : (c : ℂ) ≠ 0 := c.ne_zero
    have hc_eq : (c : ℂ) • joinTU (n := n) (q := q) t₀ 1 u₀ = y.rep := hc
    let LT : Cn (q - 1) →L[ℂ] Cn n := joinTUTCLM hq1 hq_le
    let LU : Cn (n - q) →L[ℂ] Cn n := joinTUUCLM hq1 hq_le
    let φ : ℂ → Cn (q - 1) := fun s => t₀ + s • τ
    let γ : ℂ → Cn n := fun s =>
      (c : ℂ) • joinTU (n := n) (q := q) (φ s) 1 (h k (φ s))
    have hφ : HasDerivAt φ τ 0 := by
      simpa [φ] using ((hasDerivAt_id (0 : ℂ)).smul_const τ).const_add t₀
    have hh_at : DifferentiableAt ℂ (h k) t₀ :=
      (hh k).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀))
    have hh_at0 : HasFDerivAt (h k) (fderiv ℂ (h k) t₀) (φ 0) := by
      simpa [φ] using hh_at.hasFDerivAt
    have hhφ : HasDerivAt (fun s => h k (φ s)) ((fderiv ℂ (h k) t₀) τ) 0 :=
      hh_at0.comp_hasDerivAt 0 hφ
    have hγ_eq : γ = fun s =>
        ((c : ℂ) • joinTU (n := n) (q := q) 0 1 0 + ((c : ℂ) • LT) (φ s)) +
          ((c : ℂ) • LU) (h k (φ s)) := by
      funext s
      dsimp [γ, LT, LU, joinTUTCLM, joinTUUCLM]
      rw [joinTU_eq_split hq1 hq_le, smul_add, smul_add, add_assoc]
      rfl
    have hγ_deriv : HasDerivAt γ
        ((c : ℂ) • LT τ + (c : ℂ) • LU (fderiv ℂ (h k) t₀ τ)) 0 := by
      rw [hγ_eq]
      have h1 : HasDerivAt (fun s => (c : ℂ) • joinTU (n := n) (q := q) 0 1 0 +
          ((c : ℂ) • LT) (φ s)) ((c : ℂ) • LT τ) 0 :=
        (((c : ℂ) • LT).hasFDerivAt.comp_hasDerivAt 0 hφ).const_add _
      have h2 : HasDerivAt (fun s => ((c : ℂ) • LU) (h k (φ s)))
          ((c : ℂ) • LU (fderiv ℂ (h k) t₀ τ)) 0 :=
        ((c : ℂ) • LU).hasFDerivAt.comp_hasDerivAt 0 hhφ
      exact h1.add h2
    have hderiv_eq : (c : ℂ) • LT τ + (c : ℂ) • LU (fderiv ℂ (h k) t₀ τ) =
        (c : ℂ) • joinTU (n := n) (q := q) τ 0 (fderiv ℂ (h k) t₀ τ) := by
      rw [← smul_add]
      congr 1
      dsimp [LT, LU, joinTUTCLM, joinTUUCLM]
      have hz0 : joinTU (n := n) (q := q) (0 : Cn (q - 1)) 0 (0 : Cn (n - q)) = 0 := by
        apply Cn.ext; intro idx
        have hcond : 1 ≤ q ∧ q ≤ n := ⟨hq1, hq_le⟩
        rw [joinTU, dite_eq_left hcond, Cn.mk_apply]
        split_ifs <;> rfl
      have hsplit := joinTU_eq_split hq1 hq_le τ 0 (fderiv ℂ (h k) t₀ τ)
      rw [hz0, zero_add] at hsplit
      exact hsplit.symm
    have hγ0 : γ 0 = y.rep := by
      dsimp [γ, φ]
      rw [zero_smul, add_zero, hk_eq, hc_eq]
    have hγ_ev : ∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ affineCone Y := by
      have ht0_mem : φ 0 ∈ Metric.ball t₀ ε₀ := by
        dsimp [φ]
        rw [zero_smul, add_zero]
        exact Metric.mem_ball_self hε₀
      have hφ_ev : ∀ᶠ s in 𝓝 (0 : ℂ), φ s ∈ Metric.ball t₀ ε₀ :=
        hφ.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds ht0_mem)
      refine hφ_ev.mono fun s hs => ?_
      have htc : joinTU (n := n) (q := q) (φ s) 1 (h k (φ s)) ∈ tangentCone (V.purePart q) :=
        hStep3 k (φ s) hs
      have hne_s : joinTU (n := n) (q := q) (φ s) 1 (h k (φ s)) ≠ 0 := by
        intro h0
        have h1 := congrArg (fun z : Cn n => z ⟨q - 1, by omega⟩) h0
        rw [joinTU_coord_q hq1 hq_le] at h1
        exact one_ne_zero h1
      have haff_s : joinTU (n := n) (q := q) (φ s) 1 (h k (φ s)) ∈ affineCone Y :=
        ⟨hne_s, ⟨_, hne_s, htc, rfl⟩⟩
      exact Standard.AnalyticGeometry.TangentCone.affineCone_smul_mem Y hc_ne haff_s
    have htan : (c : ℂ) • joinTU (n := n) (q := q) τ 0 (fderiv ℂ (h k) t₀ τ) ∈
        holCurveTangentSet (affineCone Y) y.rep :=
      ⟨γ, hγ_deriv.differentiableAt, hγ0, hγ_ev, by rw [hγ_deriv.deriv, hderiv_eq]⟩
    have hspan : joinTU (n := n) (q := q) τ 0 (fderiv ℂ (h k) t₀ τ) ∈
        Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) := by
      have hsm := (Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep)).smul_mem
        (c : ℂ)⁻¹ (Submodule.subset_span htan)
      simpa [inv_smul_smul₀ hc_ne] using hsm
    exact Submodule.mem_map_of_mem hspan
  -- Step 5: Affine chart of `S_{a₀}` and its projective tangent space `T_y ℙ(S_{a₀})`.
  have hStep5 :
      projTangentSpace (projOfSet (planeSubspace a₀ : Set (Cn n))) y =
        Submodule.map y.submodule.mkQ (planeSubspace a₀) ∧
      (∀ (τ : Cn (q - 1)) (υ : Cn (n - q)),
        joinTU (n := n) (q := q) τ 0 υ ∈ planeSubspace a₀ ↔
          ∀ i : Fin (q - 1), τ i =
            ∑ l : Fin (n - q), planeCoeff a₀ i ⟨l.val + 1, by omega⟩ * υ l) := by
    constructor
    · let Sa₀ : Gr (n + 1 - q) n := planeChart hq1 a₀
      have hSa₀_sub : (Sa₀ : Set (Cn n)) = (planeSubspace a₀ : Set (Cn n)) :=
        congrArg (fun S : Submodule ℂ (Cn n) => (S : Set (Cn n)))
          (coe_planeChart_of_le hq1 hq_le a₀)
      have hy_Sa₀ : y ∈ projOfSet (Sa₀ : Set (Cn n)) := by
        rw [hSa₀_sub]; exact hy.1
      have hpg := Standard.AnalyticGeometry.ProjectiveGeneric.projTangentSpace_projOfSet_gr
        Sa₀ hy_Sa₀
      simpa [Sa₀, hSa₀_sub, coe_planeChart_of_le hq1 hq_le] using hpg
    · intro τ υ
      rw [mem_planeSubspace_iff hq1 hq_le]
      refine forall_congr' fun i => ?_
      rw [joinTU_coord_lt hq1 hq_le]
      rw [sum_fin_succ_cast hq_le]
      have h0 : (joinTU (n := n) (q := q) τ 0 υ) ⟨q - 1 + 0, by omega⟩ = 0 := by
        simpa [Nat.add_zero] using joinTU_coord_q hq1 hq_le τ 0 υ
      rw [h0, mul_zero, zero_add]
      refine iff_of_eq (congrArg (fun x => τ i = x) (Finset.sum_congr rfl fun l _ => ?_))
      have hidx : (⟨q - 1 + (l.val + 1), by omega⟩ : Fin n) = ⟨q + l.val, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx, joinTU_coord_gt hq1 hq_le]
  -- Step 6: `B_k := ∂_t F^k(t₀; 0, a₀)` is bijective for `k ∈ J`.
  have hStep6 :
      ∀ k ∈ J, Function.Bijective (fderiv ℂ (fun t : Cn (q - 1) => F k t (0, a₀)) t₀) := by
    intro k hkJ
    let f₀ : Cn (q - 1) → Cn (q - 1) := fun t => F k t (0, a₀)
    let cvec : Cn (q - 1) := Cn.mk fun i => planeCoeff a₀ i ⟨0, by omega⟩
    let U : Cn (n - q) →L[ℂ] Cn (q - 1) := planeUpperCLM hq_le a₀
    have hf₀_eq : f₀ = fun t => t - cvec - U (h k t) := by
      funext t
      apply Cn.ext
      intro i
      simp [f₀, F, cvec, U, planeUpperCLM, PiLp.sub_apply]
    have hh_at : DifferentiableAt ℂ (h k) t₀ :=
      (hh k).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀))
    let B : Cn (q - 1) →L[ℂ] Cn (q - 1) :=
      ContinuousLinearMap.id ℂ (Cn (q - 1)) - U.comp (fderiv ℂ (h k) t₀)
    have hfd_f₀ : HasFDerivAt f₀ B t₀ := by
      rw [hf₀_eq]
      exact ((hasFDerivAt_id t₀).sub_const cvec).sub (U.hasFDerivAt.comp t₀ hh_at.hasFDerivAt)
    have hB_eq : fderiv ℂ f₀ t₀ = B := hfd_f₀.fderiv
    have hinj : Function.Injective B := by
      rw [injective_iff_map_eq_zero]
      intro τ hτ
      have hτ_eq : ∀ i : Fin (q - 1),
          τ i = ∑ l : Fin (n - q), planeCoeff a₀ i ⟨l.val + 1, by omega⟩ * (fderiv ℂ (h k) t₀ τ) l := by
        intro i
        have hi := congrArg (fun w : Cn (q - 1) => w i) hτ
        change τ i -
          (∑ l : Fin (n - q), planeCoeff a₀ i ⟨l.val + 1, by omega⟩ * (fderiv ℂ (h k) t₀ τ) l) = 0 at hi
        exact sub_eq_zero.mp hi
      let v : Cn n := joinTU (n := n) (q := q) τ 0 (fderiv ℂ (h k) t₀ τ)
      have hv_Y : y.submodule.mkQ v ∈ projTangentSpace Y y := hStep4 k hkJ τ
      have hv_S_mem : v ∈ planeSubspace a₀ := (hStep5.2 τ (fderiv ℂ (h k) t₀ τ)).mpr hτ_eq
      have hv_S : y.submodule.mkQ v ∈ projTangentSpace (projOfSet (planeSubspace a₀ : Set (Cn n))) y := by
        rw [hStep5.1]
        exact Submodule.mem_map_of_mem hv_S_mem
      have hv_inf : y.submodule.mkQ v ∈ projTangentSpace Y y ⊓
          projTangentSpace (projOfSet (planeSubspace a₀ : Set (Cn n))) y := ⟨hv_Y, hv_S⟩
      rw [hStep2.2, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv_inf
      have hsub_y : y.submodule = Submodule.span ℂ {joinTU (n := n) (q := q) t₀ 1 u₀} := by
        rw [← hmk]
        exact Projectivization.submodule_mk (joinTU (n := n) (q := q) t₀ 1 u₀) hne
      rw [hsub_y, Submodule.mem_span_singleton] at hv_inf
      obtain ⟨α, hα⟩ := hv_inf
      have hq_coord := congrArg (fun z : Cn n => z ⟨q - 1, by omega⟩) hα
      rw [PiLp.smul_apply, smul_eq_mul, joinTU_coord_q hq1 hq_le,
        joinTU_coord_q hq1 hq_le, mul_one] at hq_coord
      rw [hq_coord, zero_smul] at hα
      apply Cn.ext
      intro i
      have hi := congrArg (fun z : Cn n => z ⟨i.val, by omega⟩) hα.symm
      simpa [v, joinTU_coord_lt hq1 hq_le] using hi
    rw [hB_eq]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Step 7: `F^k` is holomorphic on `D × Δ_{δ₀^{1/e_k}} × ℂ^{N_q}` and `F^k(t₀; 0, a₀) = 0`.
  have hStep7 :
      ∀ k ∈ J,
        let Ωk : Set (Cn (q - 1) × (ℂ × Cn (Nq n q))) :=
          Metric.ball t₀ ε₀ ×ˢ (disc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Set.univ)
        IsOpen Ωk ∧ (t₀, (0, a₀)) ∈ Ωk ∧
        DifferentiableOn ℂ (Function.uncurry (F k)) Ωk ∧
        F k t₀ (0, a₀) = 0 := by
    intro k hkJ Ωk
    have hRk_pos : 0 < δ₀ ^ ((1 : ℝ) / (e k : ℝ)) := Real.rpow_pos_of_pos hδ₀ _
    have hΩk_open : IsOpen Ωk :=
      Metric.isOpen_ball.prod ((isOpen_disc _).prod isOpen_univ)
    have h0_mem : (t₀, (0, a₀)) ∈ Ωk :=
      ⟨Metric.mem_ball_self hε₀, zero_mem_disc.mpr hRk_pos, Set.mem_univ a₀⟩
    have hDiff : DifferentiableOn ℂ (Function.uncurry (F k)) Ωk :=
      step7_holo hq_le (hh k) (hr k)
    have hF0 : F k t₀ (0, a₀) = 0 := by
      have hconeS : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (planeSubspace a₀ : Set (Cn n)),
          c • z ∈ (planeSubspace a₀ : Set (Cn n)) :=
        fun c _ z hz => (planeSubspace a₀).smul_mem c hz
      have hyS : y.rep ∈ planeSubspace a₀ := (mem_projOfSet_of_cone hconeS y).mp hy.1
      have hmk_rep : ProjCn.mk y.rep y.rep_nonzero =
          ProjCn.mk (joinTU (n := n) (q := q) t₀ 1 u₀) hne := (ProjCn.mk_rep y).trans hmk.symm
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk_rep
      have hw₀ : joinTU (n := n) (q := q) t₀ 1 u₀ ∈ planeSubspace a₀ := by
        have hsm : joinTU (n := n) (q := q) t₀ 1 u₀ = (c⁻¹ : ℂ) • y.rep := by
          have hc' : (c : ℂ) • joinTU (n := n) (q := q) t₀ 1 u₀ = y.rep := hc
          rw [← hc', inv_smul_smul₀ c.ne_zero]
        rw [hsm]
        exact (planeSubspace a₀).smul_mem _ hyS
      rw [mem_planeSubspace_iff hq1 hq_le] at hw₀
      apply Cn.ext
      intro i
      have hi := hw₀ i
      rw [joinTU_coord_lt hq1 hq_le, sum_fin_succ_cast hq_le] at hi
      have h0_coord : (joinTU (n := n) (q := q) t₀ 1 u₀) ⟨q - 1 + 0, by omega⟩ = 1 := by
        simpa [Nat.add_zero] using joinTU_coord_q hq1 hq_le t₀ 1 u₀
      rw [h0_coord, mul_one] at hi
      have hl_coord : ∀ l : Fin (n - q),
          (joinTU (n := n) (q := q) t₀ 1 u₀) ⟨q - 1 + (l.val + 1), by omega⟩ = h k t₀ l := by
        intro l
        have hidx : (⟨q - 1 + (l.val + 1), by omega⟩ : Fin n) = ⟨q + l.val, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx, joinTU_coord_gt hq1 hq_le, hkJ]
      simp only [F, zero_mul, add_zero, PiLp.zero_apply]
      rw [hi]
      simp only [hl_coord]
      ring
    exact ⟨hΩk_open, h0_mem, hDiff, hF0⟩
  -- Step 8: Holomorphic implicit function theorem produces local branches `t^k` for `k ∈ J`.
  have hStep8 :
      ∃ (ε' ϱ' σ' : Fin K → ℝ) (t_sol : Fin K → ℂ × Cn (Nq n q) → Cn (q - 1)),
        (∀ k ∈ J,
          0 < ε' k ∧ 0 < ϱ' k ∧ 0 < σ' k ∧
          ε' k ≤ ε₀ ∧ ϱ' k ≤ δ₀ ^ ((1 : ℝ) / (e k : ℝ)) ∧
          DifferentiableOn ℂ (t_sol k) (disc (ϱ' k) ×ˢ Metric.ball a₀ (σ' k)) ∧
          Set.MapsTo (t_sol k) (disc (ϱ' k) ×ˢ Metric.ball a₀ (σ' k)) (Metric.ball t₀ (ε' k)) ∧
          t_sol k (0, a₀) = t₀ ∧
          (∀ ζ ∈ disc (ϱ' k), ∀ a ∈ Metric.ball a₀ (σ' k), ∀ t ∈ Metric.ball t₀ (ε' k),
            F k t (ζ, a) = 0 ↔ t = t_sol k (ζ, a))) := by
    have hEx : ∀ k : Fin K, ∃ εk ϱk σk : ℝ, ∃ tk : ℂ × Cn (Nq n q) → Cn (q - 1),
        k ∈ J →
          0 < εk ∧ 0 < ϱk ∧ 0 < σk ∧
          εk ≤ ε₀ ∧ ϱk ≤ δ₀ ^ ((1 : ℝ) / (e k : ℝ)) ∧
          DifferentiableOn ℂ tk (disc ϱk ×ˢ Metric.ball a₀ σk) ∧
          Set.MapsTo tk (disc ϱk ×ˢ Metric.ball a₀ σk) (Metric.ball t₀ εk) ∧
          tk (0, a₀) = t₀ ∧
          (∀ ζ ∈ disc ϱk, ∀ a ∈ Metric.ball a₀ σk, ∀ t ∈ Metric.ball t₀ εk,
            F k t (ζ, a) = 0 ↔ t = tk (ζ, a)) := by
      intro k
      by_cases hkJ : k ∈ J
      · obtain ⟨_, _, hFk, hF0k⟩ := hStep7 k hkJ
        obtain ⟨εk, ϱk, σk, tk, hεk, hϱk, hσk, hεk_le, hϱk_le, hdiffk, hmapsk, hzerok, hiffk⟩ :=
          step8_branch hq2 hε₀ (Real.rpow_pos_of_pos hδ₀ _) hFk hF0k (hStep6 k hkJ)
        exact ⟨εk, ϱk, σk, tk, fun _ =>
          ⟨hεk, hϱk, hσk, hεk_le, hϱk_le, hdiffk, hmapsk, hzerok, hiffk⟩⟩
      · exact ⟨1, 1, 1, fun _ => t₀, fun hmem => absurd hmem hkJ⟩
    choose ε' ϱ' σ' t_sol hspec using hEx
    exact ⟨ε', ϱ', σ', t_sol, fun k hk => hspec k hk⟩
  obtain ⟨ε', ϱ', σ', t_sol, hStep8_prop⟩ := hStep8
  -- Step 9: Characterization `G^k(ζ, t) ∈ S_a ↔ F^k(t; ζ, a) = 0` for `ζ ≠ 0`, and `G^k(0, t) = 0`.
  have hStep9 :
      ∀ (k : Fin K) (t : Cn (q - 1)) (ζ : ℂ) (a : Cn (Nq n q)),
        (ζ ≠ 0 → (G k (ζ, t) ∈ planeChart hq1 a ↔ F k t (ζ, a) = 0)) ∧
        (G k (0, t) = 0 ∧ G k (0, t) ∈ planeChart hq1 a) := by
    intro k t ζ a
    constructor
    · intro hζ
      rw [mem_planeChart_iff hq1 hq_le]
      have hpow_ne : ζ ^ e k ≠ 0 := pow_ne_zero _ hζ
      have hcoord : ∀ i : Fin (q - 1),
          ((G k (ζ, t)) ⟨i.val, by omega⟩ =
            ∑ j : Fin (n + 1 - q), planeCoeff a i j * (G k (ζ, t)) ⟨q - 1 + j.val, by omega⟩) ↔
          F k t (ζ, a) i = 0 := by
        intro i
        rw [sum_fin_succ_cast hq_le]
        have hL : (G k (ζ, t)) ⟨i.val, by omega⟩ = (ζ ^ e k) * t i := by
          dsimp [G]
          rw [joinTU_coord_lt hq1 hq_le]
          simp [PiLp.smul_apply, smul_eq_mul]
        have h0 : (G k (ζ, t)) ⟨q - 1 + 0, by omega⟩ = ζ ^ e k := by
          dsimp [G]
          rw [joinTU_coord_q hq1 hq_le]
        have hl : ∀ l : Fin (n - q),
            (G k (ζ, t)) ⟨q - 1 + (l.val + 1), by omega⟩ =
              (ζ ^ e k) * (h k t l + ζ * r k (ζ, t) l) := by
          intro l
          dsimp [G]
          have hidx : (⟨q - 1 + (l.val + 1), by omega⟩ : Fin n) = ⟨q + l.val, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx, joinTU_coord_gt hq1 hq_le]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]
          ring
        rw [hL, h0]
        have hsum_eq : (∑ l : Fin (n - q),
            planeCoeff a i ⟨l.val + 1, by omega⟩ *
              (G k (ζ, t)) ⟨q - 1 + (l.val + 1), by omega⟩) =
            (ζ ^ e k) * ∑ l : Fin (n - q),
              planeCoeff a i ⟨l.val + 1, by omega⟩ * (h k t l + ζ * r k (ζ, t) l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hl l]
          ring
        rw [hsum_eq]
        have hF_coord : F k t (ζ, a) i =
            t i - planeCoeff a i ⟨0, by omega⟩ -
              ∑ l : Fin (n - q),
                planeCoeff a i ⟨l.val + 1, by omega⟩ * (h k t l + ζ * r k (ζ, t) l) := by
          simp [F]
        constructor
        · intro heq
          have hmul : (ζ ^ e k) * (F k t (ζ, a) i) = 0 := by
            rw [hF_coord]
            linear_combination heq
          exact (mul_eq_zero.mp hmul).resolve_left hpow_ne
        · intro hzero
          rw [hF_coord] at hzero
          linear_combination (ζ ^ e k) * hzero
      constructor
      · intro hall
        apply Cn.ext
        intro i
        exact (hcoord i).mp (hall i)
      · intro hF0 i
        exact (hcoord i).mpr (congrArg (fun w : Cn (q - 1) => w i) hF0)
    · have hek : e k ≠ 0 := Nat.pos_iff_ne_zero.mp (he k)
      have hG0 : G k (0, t) = 0 := by
        dsimp [G]
        simp [zero_pow hek, zero_pow (Nat.succ_ne_zero (e k))]
      refine ⟨hG0, ?_⟩
      rw [hG0]
      exact (planeChart hq1 a).subspace.zero_mem
  -- Step 10: Choice of `ε₁, b > 0` separating branches `k ∉ J` from `u₀`.
  have hStep10 :
      ∃ ε₁ b : ℝ,
        0 < ε₁ ∧ 0 < b ∧ ε₁ + b < ε_star ∧ ε₁ ≤ ε₀ / 2 ∧
        (∀ k ∈ J, ε₁ ≤ ε' k) ∧
        (∀ k : Fin K, k ∉ J →
          b ≤ ‖h k t₀ - u₀‖ / 3 ∧
          ∀ t ∈ Metric.ball t₀ ε₁, ‖h k t - h k t₀‖ < ‖h k t₀ - u₀‖ / 3) := by
    classical
    let Jc : Finset (Fin K) := Finset.univ.filter (fun k => k ∉ J)
    have hJc_pos : ∀ k ∈ Jc, 0 < ‖h k t₀ - u₀‖ / 3 := by
      intro k hk
      have hne_u : h k t₀ ≠ u₀ := (Finset.mem_filter.mp hk).2
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_u)) (by norm_num)
    obtain ⟨b, hb_pos, hb_le_star, hb_le_k⟩ :=
      finset_min_pos Jc (by positivity : 0 < ε_star / 3) (fun k => ‖h k t₀ - u₀‖ / 3) hJc_pos
    have hrad_ex : ∀ k : Fin K, ∃ rk : ℝ, 0 < rk ∧
        (k ∈ J → rk ≤ ε' k) ∧
        (k ∉ J → ∀ t ∈ Metric.ball t₀ rk, ‖h k t - h k t₀‖ < ‖h k t₀ - u₀‖ / 3) := by
      intro k
      by_cases hkJ : k ∈ J
      · exact ⟨ε' k, (hStep8_prop k hkJ).1, fun _ => le_rfl, fun hnot => absurd hkJ hnot⟩
      · have hcont : ContinuousAt (h k) t₀ :=
          (hh k).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀))
        have hpos_k : 0 < ‖h k t₀ - u₀‖ / 3 :=
          div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hkJ)) (by norm_num)
        obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont (‖h k t₀ - u₀‖ / 3) hpos_k
        refine ⟨η, hη_pos, fun hmem => absurd hmem hkJ, fun _ t ht => ?_⟩
        rw [← dist_eq_norm]
        exact hη (Metric.mem_ball.mp ht)
    choose rad hrad_pos hrad_in hrad_out using hrad_ex
    obtain ⟨ε₁, hε₁_pos, hε₁_init, hε₁_rad⟩ :=
      finset_min_pos Finset.univ (by positivity : 0 < min (ε₀ / 2) (ε_star / 3)) rad
        (fun k _ => hrad_pos k)
    have hε₁_half : ε₁ ≤ ε₀ / 2 := hε₁_init.trans (min_le_left _ _)
    have hε₁_star : ε₁ ≤ ε_star / 3 := hε₁_init.trans (min_le_right _ _)
    refine ⟨ε₁, b, hε₁_pos, hb_pos, by linarith, hε₁_half, ?_, ?_⟩
    · intro k hkJ
      exact (hε₁_rad k (Finset.mem_univ k)).trans (hrad_in k hkJ)
    · intro k hk_not
      refine ⟨hb_le_k k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_not⟩), fun t ht => ?_⟩
      apply hrad_out k hk_not t
      exact Metric.ball_subset_ball (hε₁_rad k (Finset.mem_univ k)) ht
  obtain ⟨ε₁, b, hε₁_pos, hb_pos, hε₁b_lt, hε₁_half, hε₁_le', hk_notin⟩ := hStep10
  have hε₁_le : ε₁ ≤ ε₀ := by linarith
  have hε₁_lt : ε₁ < ε₀ := lt_of_le_of_lt hε₁_half (half_lt_self hε₀)
  -- Step 11: Choice of `δ₁, σ₁ > 0` controlling `r^k`, `t^k`, and `h^k ∘ t^k`.
  have hStep11 :
      ∃ δ₁ σ₁ : ℝ,
        0 < δ₁ ∧ 0 < σ₁ ∧ δ₁ ≤ δ₀ ∧
        (∀ k ∈ J, σ₁ ≤ σ' k) ∧
        let ϱ : Fin K → ℝ := fun k => δ₁ ^ ((1 : ℝ) / (e k : ℝ))
        (∀ k ∈ J, ϱ k ≤ ϱ' k) ∧
        (∀ k ∈ J, ∀ ζ ∈ disc (ϱ k), ∀ t ∈ Metric.ball t₀ ε₁,
          ‖ζ‖ * ‖r k (ζ, t)‖ < b / 3) ∧
        (∀ k : Fin K, k ∉ J → ∀ ζ ∈ disc (ϱ k), ∀ t ∈ Metric.ball t₀ ε₁,
          ‖ζ‖ * ‖r k (ζ, t)‖ < ‖h k t₀ - u₀‖ / 3) ∧
        (∀ k ∈ J, ∀ ζ ∈ disc (ϱ k), ∀ a ∈ Metric.ball a₀ σ₁,
          t_sol k (ζ, a) ∈ Metric.ball t₀ ε₁ ∧ ‖h k (t_sol k (ζ, a)) - u₀‖ < b / 2) := by
    classical
    have hr_ex : ∀ k : Fin K, ∃ rk : ℝ, 0 < rk ∧
        ∀ ζ ∈ disc rk, ∀ t ∈ Metric.ball t₀ ε₁,
          ‖ζ‖ * ‖r k (ζ, t)‖ < (if k ∈ J then b / 3 else ‖h k t₀ - u₀‖ / 3) := by
      intro k
      have htarget_pos : 0 < (if k ∈ J then b / 3 else ‖h k t₀ - u₀‖ / 3) := by
        by_cases hkJ : k ∈ J
        · simp [hkJ, hb_pos]
        · simp only [hkJ, ↓reduceIte]
          exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hkJ)) (by norm_num)
      exact step11_r_bound hε₁_pos hε₁_lt (Real.rpow_pos_of_pos hδ₀ _) htarget_pos (hr k)
    choose r_rk hr_rk_pos hr_rk_bound using hr_ex
    have hcont_ex : ∀ k : Fin K, ∃ s : ℝ, 0 < s ∧
        (k ∈ J →
          s ≤ ϱ' k ∧ s ≤ σ' k ∧
          ∀ ζ ∈ disc s, ∀ a ∈ Metric.ball a₀ s,
            t_sol k (ζ, a) ∈ Metric.ball t₀ ε₁ ∧ ‖h k (t_sol k (ζ, a)) - u₀‖ < b / 2) := by
      intro k
      by_cases hkJ : k ∈ J
      · obtain ⟨_, hϱ'k, hσ'k, _, _, hdiff_tk, _, hzero_tk, _⟩ := hStep8_prop k hkJ
        obtain ⟨s, hs_pos, hs_ϱ, hs_σ, hs_prop⟩ :=
          step11_cont_rad hε₀ hϱ'k hσ'k hε₁_pos hb_pos (hh k) hkJ hdiff_tk hzero_tk
        exact ⟨s, hs_pos, fun _ => ⟨hs_ϱ, hs_σ, hs_prop⟩⟩
      · exact ⟨1, one_pos, fun hmem => absurd hmem hkJ⟩
    choose sk hsk_pos hsk_spec using hcont_ex
    let Jf : Finset (Fin K) := Finset.univ.filter (fun k => k ∈ J)
    obtain ⟨σ₁, hσ₁_pos, _, hσ₁_le⟩ :=
      finset_min_pos Jf one_pos sk (fun k _ => hsk_pos k)
    let r_fin : Fin K → ℝ := fun k => if k ∈ J then min (r_rk k) (sk k) else r_rk k
    have hr_fin_pos : ∀ k : Fin K, 0 < r_fin k := fun k => by
      by_cases hkJ : k ∈ J
      · simp [r_fin, hkJ, hr_rk_pos k, hsk_pos k]
      · simp [r_fin, hkJ, hr_rk_pos k]
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_pow⟩ :=
      finset_min_pos Finset.univ hδ₀ (fun k => (r_fin k) ^ (e k))
        (fun k _ => pow_pos (hr_fin_pos k) _)
    refine ⟨δ₁, σ₁, hδ₁_pos, hσ₁_pos, hδ₁_le, ?_, ?_⟩
    · intro k hkJ
      have hkJf : k ∈ Jf := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkJ⟩
      exact (hσ₁_le k hkJf).trans (hsk_spec k hkJ).2.1
    · intro ϱ
      have hϱ_le_rfin : ∀ k : Fin K, ϱ k ≤ r_fin k := by
        intro k
        have hk_pow : δ₁ ≤ (r_fin k) ^ (e k) := hδ₁_pow k (Finset.mem_univ k)
        have hek_pos : (0 : ℝ) < (e k : ℝ) := Nat.cast_pos.mpr (he k)
        have h1 : δ₁ ^ ((1 : ℝ) / (e k : ℝ)) ≤ ((r_fin k) ^ (e k)) ^ ((1 : ℝ) / (e k : ℝ)) :=
          Real.rpow_le_rpow hδ₁_pos.le hk_pow (by positivity)
        have h2 : ((r_fin k) ^ (e k)) ^ ((1 : ℝ) / (e k : ℝ)) = r_fin k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hr_fin_pos k).le,
            mul_one_div_cancel hek_pos.ne', Real.rpow_one]
        exact h1.trans_eq h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hkJ
        have hle1 : ϱ k ≤ r_fin k := hϱ_le_rfin k
        have hle2 : r_fin k ≤ sk k := by simp [r_fin, hkJ]
        exact (hle1.trans hle2).trans (hsk_spec k hkJ).1
      · intro k hkJ ζ hζ t ht
        have hle1 : ϱ k ≤ r_fin k := hϱ_le_rfin k
        have hle2 : r_fin k ≤ r_rk k := by simp [r_fin, hkJ]
        have hζ' : ζ ∈ disc (r_rk k) := Metric.ball_subset_ball (hle1.trans hle2) hζ
        simpa [hkJ] using hr_rk_bound k ζ hζ' t ht
      · intro k hk_not ζ hζ t ht
        have hle1 : ϱ k ≤ r_fin k := hϱ_le_rfin k
        have hle2 : r_fin k ≤ r_rk k := by simp [r_fin, hk_not]
        have hζ' : ζ ∈ disc (r_rk k) := Metric.ball_subset_ball (hle1.trans hle2) hζ
        simpa [hk_not] using hr_rk_bound k ζ hζ' t ht
      · intro k hkJ ζ hζ a ha
        have hkJf : k ∈ Jf := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkJ⟩
        have hle_sk : ϱ k ≤ sk k := (hϱ_le_rfin k).trans (by simp [r_fin, hkJ])
        have hζ' : ζ ∈ disc (sk k) := Metric.ball_subset_ball hle_sk hζ
        have ha' : a ∈ Metric.ball a₀ (sk k) := Metric.ball_subset_ball (hσ₁_le k hkJf) ha
        exact (hsk_spec k hkJ).2.2 ζ hζ' a ha'
  obtain ⟨δ₁, σ₁, hδ₁_pos, hσ₁_pos, hδ₁_le, hσ₁_le', hϱ_le', hr_in, hr_out, ht_sol_in⟩ := hStep11
  refine ⟨ε₁, b, δ₁, σ₁, t_sol, hε₁_pos, hb_pos, hδ₁_pos, hσ₁_pos, hε₁b_lt, hε₁_le, hδ₁_le, ?_⟩
  intro ϱ U_y γ
  -- Step 12: Part (i) — `γ^k(ζ, a) ∈ S_a` and `γ^k(Δ*_{ϱ_k}, a) ⊆ U_y ∩ V_q`.
  have hStep12 :
      (∀ k ∈ J,
        DifferentiableOn ℂ (t_sol k) (disc (ϱ k) ×ˢ Metric.ball a₀ σ₁) ∧
        Set.MapsTo (t_sol k) (disc (ϱ k) ×ˢ Metric.ball a₀ σ₁) (Metric.ball t₀ ε₁)) ∧
      (∀ a ∈ Metric.ball a₀ σ₁, ∀ k ∈ J,
        (∀ ζ ∈ disc (ϱ k), γ k (ζ, a) ∈ planeChart (by omega) a) ∧
        (fun ζ : ℂ => γ k (ζ, a)) '' puncturedDisc (ϱ k) ⊆ U_y ∩ cd.repVq) := by
    constructor
    · intro k hkJ
      obtain ⟨_, _, _, _, _, hdiff_k, _, _, _⟩ := hStep8_prop k hkJ
      have hsub : disc (ϱ k) ×ˢ Metric.ball a₀ σ₁ ⊆ disc (ϱ' k) ×ˢ Metric.ball a₀ (σ' k) :=
        Set.prod_mono (Metric.ball_subset_ball (hϱ_le' k hkJ))
          (Metric.ball_subset_ball (hσ₁_le' k hkJ))
      exact ⟨hdiff_k.mono hsub, fun p hp => (ht_sol_in k hkJ p.1 hp.1 p.2 hp.2).1⟩
    · intro a ha k hkJ
      obtain ⟨_, _, _, _, hϱ'_le, _, hmaps_k, _, hiff_k⟩ := hStep8_prop k hkJ
      constructor
      · intro ζ hζ
        by_cases hζ0 : ζ = 0
        · subst hζ0
          exact (hStep9 k (t_sol k (0, a)) 0 a).2.2
        · rw [(hStep9 k (t_sol k (ζ, a)) ζ a).1 hζ0]
          have hζ' : ζ ∈ disc (ϱ' k) := Metric.ball_subset_ball (hϱ_le' k hkJ) hζ
          have ha' : a ∈ Metric.ball a₀ (σ' k) := Metric.ball_subset_ball (hσ₁_le' k hkJ) ha
          have ht' : t_sol k (ζ, a) ∈ Metric.ball t₀ (ε' k) := hmaps_k ⟨hζ', ha'⟩
          exact (hiff_k ζ hζ' a ha' (t_sol k (ζ, a)) ht').mpr rfl
      · rintro _ ⟨ζ, hζ, rfl⟩
        have hζ_disc : ζ ∈ disc (ϱ k) := hζ.1
        have hζ_ne : ζ ≠ 0 := hζ.2
        have hpow_ne : ζ ^ e k ≠ 0 := pow_ne_zero _ hζ_ne
        have ht_in : t_sol k (ζ, a) ∈ Metric.ball t₀ ε₁ :=
          (ht_sol_in k hkJ ζ hζ_disc a ha).1
        have h_in : ‖h k (t_sol k (ζ, a)) - u₀‖ < b / 2 :=
          (ht_sol_in k hkJ ζ hζ_disc a ha).2
        have hr_lt : ‖ζ‖ * ‖r k (ζ, t_sol k (ζ, a))‖ < b / 3 :=
          hr_in k hkJ ζ hζ_disc (t_sol k (ζ, a)) ht_in
        have hz_q : γ k (ζ, a) ⟨q - 1, by omega⟩ = ζ ^ e k := by
          dsimp [γ, G]
          exact joinTU_coord_q hq1 hq_le _ _ _
        have hz_norm_pos : 0 < ‖γ k (ζ, a) ⟨q - 1, by omega⟩‖ := by
          rw [hz_q]
          exact norm_pos_iff.mpr hpow_ne
        have hz_norm_lt : ‖γ k (ζ, a) ⟨q - 1, by omega⟩‖ < δ₁ := by
          rw [hz_q, norm_pow]
          have hek_pos : (0 : ℝ) < (e k : ℝ) := Nat.cast_pos.mpr (he k)
          have hζ_lt : ‖ζ‖ < ϱ k := by simpa [disc, Metric.mem_ball, dist_zero_right] using hζ_disc
          have h1 : ‖ζ‖ ^ (e k : ℝ) < (ϱ k) ^ (e k : ℝ) :=
            Real.rpow_lt_rpow (norm_nonneg ζ) hζ_lt hek_pos
          have h2 : (ϱ k) ^ (e k : ℝ) = δ₁ := by
            dsimp [ϱ]
            rw [← Real.rpow_mul hδ₁_pos.le, one_div_mul_cancel hek_pos.ne', Real.rpow_one]
          rw [← Real.rpow_natCast]
          exact h1.trans_eq h2
        have hkapT : kappaT q (γ k (ζ, a)) = t_sol k (ζ, a) := by
          dsimp [γ, G]
          have heq : (ζ ^ e k) • h k (t_sol k (ζ, a)) + (ζ ^ (e k + 1)) • r k (ζ, t_sol k (ζ, a)) =
              (ζ ^ e k) • (h k (t_sol k (ζ, a)) + ζ • r k (ζ, t_sol k (ζ, a))) := by
            apply Cn.ext; intro l
            simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]
            ring
          rw [heq]
          exact kappaT_joinTU hq1 hq_le _ hpow_ne _
        have hkapU : kappaU q (γ k (ζ, a)) =
            h k (t_sol k (ζ, a)) + ζ • r k (ζ, t_sol k (ζ, a)) := by
          dsimp [γ, G]
          have heq : (ζ ^ e k) • h k (t_sol k (ζ, a)) + (ζ ^ (e k + 1)) • r k (ζ, t_sol k (ζ, a)) =
              (ζ ^ e k) • (h k (t_sol k (ζ, a)) + ζ • r k (ζ, t_sol k (ζ, a))) := by
            apply Cn.ext; intro l
            simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]
            ring
          rw [heq]
          exact kappaU_joinTU hq1 hq_le _ hpow_ne _
        have ht_dist : ‖kappaT q (γ k (ζ, a)) - t₀‖ < ε₁ := by
          rw [hkapT]
          simpa [Metric.mem_ball, dist_eq_norm] using ht_in
        have hu_dist : ‖kappaU q (γ k (ζ, a)) - u₀‖ < b := by
          rw [hkapU]
          calc ‖h k (t_sol k (ζ, a)) + ζ • r k (ζ, t_sol k (ζ, a)) - u₀‖
              = ‖(h k (t_sol k (ζ, a)) - u₀) + ζ • r k (ζ, t_sol k (ζ, a))‖ := by
                congr 1; abel
            _ ≤ ‖h k (t_sol k (ζ, a)) - u₀‖ + ‖ζ • r k (ζ, t_sol k (ζ, a))‖ := norm_add_le _ _
            _ = ‖h k (t_sol k (ζ, a)) - u₀‖ + ‖ζ‖ * ‖r k (ζ, t_sol k (ζ, a))‖ := by
                rw [norm_smul]
            _ < b / 2 + b / 3 := add_lt_add h_in hr_lt
            _ < b := by linarith
        have hmem_Uy : γ k (ζ, a) ∈ U_y := ⟨hz_norm_pos, hz_norm_lt, ht_dist, hu_dist⟩
        have hmem_E : γ k (ζ, a) ∈ E k := by
          have hζ_d0 : ζ ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) :=
            ⟨Metric.ball_subset_ball ((hϱ_le' k hkJ).trans hϱ'_le) hζ_disc, hζ_ne⟩
          have ht_d0 : t_sol k (ζ, a) ∈ Metric.ball t₀ ε₀ :=
            Metric.ball_subset_ball hε₁_le ht_in
          exact (hG k).mapsTo ⟨hζ_d0, ht_d0⟩
        have hmem_Vq : γ k (ζ, a) ∈ cd.repVq := by
          have hmem_uni : γ k (ζ, a) ∈ ⋃ k' : Fin K, E k' := Set.mem_iUnion.mpr ⟨k, hmem_E⟩
          rw [← hV_B] at hmem_uni
          exact hmem_uni.1
        exact ⟨hmem_Uy, hmem_Vq⟩
  -- Step 13: Part (ii, ⊆) sheet membership — any `z ∈ V_q ∩ S_a ∩ U_y` lies on some sheet `G^k`.
  have hStep13 :
      ∀ a ∈ Metric.ball a₀ σ₁, ∀ z ∈ cd.repVq ∩ (planeChart (by omega) a : Set (Cn n)) ∩ U_y,
        ∃ (k : Fin K) (ζ : ℂ) (t' : Cn (q - 1)),
          ζ ∈ puncturedDisc (ϱ k) ∧ t' ∈ Metric.ball t₀ ε₁ ∧ G k (ζ, t') = z := by
    intro a _ z ⟨⟨hz_Vq, _⟩, hz_Uy⟩
    rcases hz_Uy with ⟨hzq_pos, hzq_lt, ht_lt, _⟩
    have hzq_ne : z ⟨q - 1, by omega⟩ ≠ 0 := norm_pos_iff.mp hzq_pos
    have hzq_pd : z ⟨q - 1, by omega⟩ ∈ puncturedDisc δ₀ :=
      ⟨by rw [disc, Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hzq_lt hδ₁_le, hzq_ne⟩
    have htz_ball : kappaT q z ∈ Metric.ball t₀ ε₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le ht_lt hε₁_le
    have hpf_mem : projFirst q z ∈
        (fun p : Cn (q - 1) × ℂ => joinTU (n := q) (q := q) (p.2 • p.1) p.2 0) ''
          (Metric.ball t₀ ε₀ ×ˢ puncturedDisc δ₀) := by
      refine ⟨(kappaT q z, z ⟨q - 1, by omega⟩), ⟨htz_ball, hzq_pd⟩, ?_⟩
      exact (projFirst_eq_joinTU_of_ne hq1 hq_le hzq_ne).symm
    have hz_uni : z ∈ ⋃ k : Fin K, E k := by
      rw [← hV_B]
      exact ⟨hz_Vq, hpf_mem⟩
    obtain ⟨k, hz_Ek⟩ := Set.mem_iUnion.mp hz_uni
    obtain ⟨⟨ζ, t'⟩, ⟨hζ_pd, ht'_ball⟩, hG_eq⟩ := (hG k).surjOn hz_Ek
    have hζ_ne : ζ ≠ 0 := hζ_pd.2
    have hpow_ne : ζ ^ e k ≠ 0 := pow_ne_zero _ hζ_ne
    have hz_eq_G : G k (ζ, t') = z := hG_eq
    have hz_q_eq : z ⟨q - 1, by omega⟩ = ζ ^ e k := by
      rw [← hz_eq_G]
      exact joinTU_coord_q hq1 hq_le _ _ _
    have hζ_ϱ : ζ ∈ puncturedDisc (ϱ k) := by
      refine ⟨?_, hζ_ne⟩
      rw [disc, Metric.mem_ball, dist_zero_right]
      have hpow_lt : ‖ζ‖ ^ (e k : ℝ) < δ₁ := by
        rw [Real.rpow_natCast, ← norm_pow, ← hz_q_eq]
        exact hzq_lt
      have hek_pos : (0 : ℝ) < (e k : ℝ) := Nat.cast_pos.mpr (he k)
      have h1 : (‖ζ‖ ^ (e k : ℝ)) ^ ((1 : ℝ) / (e k : ℝ)) < δ₁ ^ ((1 : ℝ) / (e k : ℝ)) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg ζ) _) hpow_lt (by positivity)
      rw [← Real.rpow_mul (norm_nonneg ζ), mul_one_div_cancel hek_pos.ne', Real.rpow_one] at h1
      exact h1
    have ht'_eq : t' = kappaT q z := by
      rw [← hz_eq_G]
      dsimp [G]
      have heq : (ζ ^ e k) • h k t' + (ζ ^ (e k + 1)) • r k (ζ, t') =
          (ζ ^ e k) • (h k t' + ζ • r k (ζ, t')) := by
        apply Cn.ext; intro l
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]
        ring
      rw [heq]
      exact (kappaT_joinTU hq1 hq_le t' hpow_ne _).symm
    have ht'_ball1 : t' ∈ Metric.ball t₀ ε₁ := by
      rw [ht'_eq, Metric.mem_ball, dist_eq_norm]
      exact ht_lt
    exact ⟨k, ζ, t', hζ_ϱ, ht'_ball1, hz_eq_G⟩
  -- Step 14: Part (ii, ⊆) branch selection — any such `k` must belong to `J`.
  have hStep14 :
      ∀ a ∈ Metric.ball a₀ σ₁, ∀ z ∈ cd.repVq ∩ (planeChart (by omega) a : Set (Cn n)) ∩ U_y,
        ∀ (k : Fin K) (ζ : ℂ) (t' : Cn (q - 1)),
          ζ ∈ puncturedDisc (ϱ k) → t' ∈ Metric.ball t₀ ε₁ → G k (ζ, t') = z → k ∈ J := by
    intro a _ z ⟨_, hz_Uy⟩ k ζ t' hζ_pd ht'_ball hG_eq
    by_contra hk_not
    have hζ_ne : ζ ≠ 0 := hζ_pd.2
    have hpow_ne : ζ ^ e k ≠ 0 := pow_ne_zero _ hζ_ne
    have hkapU : kappaU q z = h k t' + ζ • r k (ζ, t') := by
      rw [← hG_eq]
      dsimp [G]
      have heq : (ζ ^ e k) • h k t' + (ζ ^ (e k + 1)) • r k (ζ, t') =
          (ζ ^ e k) • (h k t' + ζ • r k (ζ, t')) := by
        apply Cn.ext; intro l
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]
        ring
      rw [heq]
      exact kappaU_joinTU hq1 hq_le _ hpow_ne _
    obtain ⟨hb_le, hh_lt⟩ := hk_notin k hk_not
    have hh_lt' : ‖h k t' - h k t₀‖ < ‖h k t₀ - u₀‖ / 3 := hh_lt t' ht'_ball
    have hr_lt' : ‖ζ‖ * ‖r k (ζ, t')‖ < ‖h k t₀ - u₀‖ / 3 :=
      hr_out k hk_not ζ hζ_pd.1 t' ht'_ball
    have htri : ‖h k t₀ - u₀‖ ≤
        ‖h k t₀ - h k t'‖ + ‖kappaU q z - u₀‖ + ‖ζ • r k (ζ, t')‖ := by
      calc ‖h k t₀ - u₀‖
          = ‖(h k t₀ - h k t') + ((h k t' + ζ • r k (ζ, t') - u₀) - ζ • r k (ζ, t'))‖ := by
            congr 1; abel
        _ ≤ ‖h k t₀ - h k t'‖ + ‖(h k t' + ζ • r k (ζ, t') - u₀) - ζ • r k (ζ, t')‖ :=
            norm_add_le _ _
        _ ≤ ‖h k t₀ - h k t'‖ + (‖h k t' + ζ • r k (ζ, t') - u₀‖ + ‖ζ • r k (ζ, t')‖) := by
            gcongr; exact norm_sub_le _ _
        _ = ‖h k t₀ - h k t'‖ + ‖kappaU q z - u₀‖ + ‖ζ • r k (ζ, t')‖ := by
            rw [hkapU]; ring
    rw [norm_sub_rev (h k t₀) (h k t'), norm_smul] at htri
    have hu_lt : ‖kappaU q z - u₀‖ < b := hz_Uy.2.2.2
    linarith
  -- Step 15: Part (ii) — `V_q ∩ S_a ∩ U_y = ⋃ k ∈ J, γ^k(Δ*_{ϱ_k}, a)`.
  have hStep15 :
      ∀ a ∈ Metric.ball a₀ σ₁,
        cd.repVq ∩ (planeChart (by omega) a : Set (Cn n)) ∩ U_y =
          ⋃ k ∈ J, (fun ζ : ℂ => γ k (ζ, a)) '' puncturedDisc (ϱ k) := by
    intro a ha
    ext z
    constructor
    · intro hz
      obtain ⟨k, ζ, t', hζ_pd, ht'_ball, hG_eq⟩ := hStep13 a ha z hz
      have hkJ : k ∈ J := hStep14 a ha z hz k ζ t' hζ_pd ht'_ball hG_eq
      have hG_mem : G k (ζ, t') ∈ planeChart hq1 a := by
        rw [hG_eq]; exact hz.1.2
      have hF0 : F k t' (ζ, a) = 0 := ((hStep9 k t' ζ a).1 hζ_pd.2).mp hG_mem
      obtain ⟨_, _, _, _, _, _, _, _, hiff_k⟩ := hStep8_prop k hkJ
      have hζ' : ζ ∈ disc (ϱ' k) := Metric.ball_subset_ball (hϱ_le' k hkJ) hζ_pd.1
      have ha' : a ∈ Metric.ball a₀ (σ' k) := Metric.ball_subset_ball (hσ₁_le' k hkJ) ha
      have ht' : t' ∈ Metric.ball t₀ (ε' k) := Metric.ball_subset_ball (hε₁_le' k hkJ) ht'_ball
      have ht_sol_eq : t' = t_sol k (ζ, a) := (hiff_k ζ hζ' a ha' t' ht').mp hF0
      refine Set.mem_iUnion₂.mpr ⟨k, hkJ, ζ, hζ_pd, ?_⟩
      dsimp [γ]
      rw [← ht_sol_eq, hG_eq]
    · intro hz
      obtain ⟨k, hkJ, ζ, hζ_pd, rfl⟩ := Set.mem_iUnion₂.mp hz
      have hsub := hStep12.2 a ha k hkJ
      have hmem_UyVq := hsub.2 ⟨ζ, hζ_pd, rfl⟩
      have hmem_Sa : γ k (ζ, a) ∈ planeChart (by omega) a := hsub.1 ζ hζ_pd.1
      exact ⟨⟨hmem_UyVq.2, hmem_Sa⟩, hmem_UyVq.1⟩
  -- Step 16: Part (iii) — pairwise disjointness and injectivity of `γ^k(·, a)` on `Δ_{ϱ_k}`.
  have hStep16 :
      ∀ a ∈ Metric.ball a₀ σ₁,
        J.PairwiseDisjoint (fun k => (fun ζ : ℂ => γ k (ζ, a)) '' puncturedDisc (ϱ k)) ∧
        (∀ k ∈ J, Set.InjOn (fun ζ : ℂ => γ k (ζ, a)) (disc (ϱ k))) := by
    intro a ha
    have himg_sub : ∀ k ∈ J,
        (fun ζ : ℂ => γ k (ζ, a)) '' puncturedDisc (ϱ k) ⊆ E k := by
      rintro k hkJ _ ⟨ζ, hζ_pd, rfl⟩
      obtain ⟨_, _, _, _, hϱ'_le, _, _, _, _⟩ := hStep8_prop k hkJ
      have hζ_d0 : ζ ∈ puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) :=
        ⟨Metric.ball_subset_ball ((hϱ_le' k hkJ).trans hϱ'_le) hζ_pd.1, hζ_pd.2⟩
      have ht_d0 : t_sol k (ζ, a) ∈ Metric.ball t₀ ε₀ :=
        Metric.ball_subset_ball hε₁_le (ht_sol_in k hkJ ζ hζ_pd.1 a ha).1
      exact (hG k).mapsTo ⟨hζ_d0, ht_d0⟩
    constructor
    · intro k₁ hk₁ k₂ hk₂ hne_k
      exact (hE_disj hne_k).mono (himg_sub k₁ hk₁) (himg_sub k₂ hk₂)
    · intro k hkJ ζ₁ hζ₁ ζ₂ hζ₂ heq_γ
      by_cases h1 : ζ₁ = 0
      · by_cases h2 : ζ₂ = 0
        · exact h1.trans h2.symm
        · exfalso
          have hq_1 : γ k (ζ₁, a) ⟨q - 1, by omega⟩ = 0 := by
            subst h1
            dsimp [γ]
            rw [(hStep9 k (t_sol k (0, a)) 0 a).2.1]
            rfl
          have hq_2 : γ k (ζ₂, a) ⟨q - 1, by omega⟩ = ζ₂ ^ e k := by
            dsimp [γ, G]
            exact joinTU_coord_q hq1 hq_le _ _ _
          have heq_q := congrArg (fun z : Cn n => z ⟨q - 1, by omega⟩) heq_γ
          rw [hq_1, hq_2] at heq_q
          exact pow_ne_zero _ h2 heq_q.symm
      · by_cases h2 : ζ₂ = 0
        · exfalso
          have hq_1 : γ k (ζ₁, a) ⟨q - 1, by omega⟩ = ζ₁ ^ e k := by
            dsimp [γ, G]
            exact joinTU_coord_q hq1 hq_le _ _ _
          have hq_2 : γ k (ζ₂, a) ⟨q - 1, by omega⟩ = 0 := by
            subst h2
            dsimp [γ]
            rw [(hStep9 k (t_sol k (0, a)) 0 a).2.1]
            rfl
          have heq_q := congrArg (fun z : Cn n => z ⟨q - 1, by omega⟩) heq_γ
          rw [hq_1, hq_2] at heq_q
          exact pow_ne_zero _ h1 heq_q
        · obtain ⟨_, _, _, _, hϱ'_le, _, _, _, _⟩ := hStep8_prop k hkJ
          have hp₁ : (ζ₁, t_sol k (ζ₁, a)) ∈
              puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball t₀ ε₀ :=
            ⟨⟨Metric.ball_subset_ball ((hϱ_le' k hkJ).trans hϱ'_le) hζ₁, h1⟩,
             Metric.ball_subset_ball hε₁_le (ht_sol_in k hkJ ζ₁ hζ₁ a ha).1⟩
          have hp₂ : (ζ₂, t_sol k (ζ₂, a)) ∈
              puncturedDisc (δ₀ ^ ((1 : ℝ) / (e k : ℝ))) ×ˢ Metric.ball t₀ ε₀ :=
            ⟨⟨Metric.ball_subset_ball ((hϱ_le' k hkJ).trans hϱ'_le) hζ₂, h2⟩,
             Metric.ball_subset_ball hε₁_le (ht_sol_in k hkJ ζ₂ hζ₂ a ha).1⟩
          have heq_p := (hG k).injOn hp₁ hp₂ heq_γ
          exact congrArg Prod.fst heq_p
  -- Step 17: Part (iv) — implicit-equation uniqueness and invertibility of `∂_t F^k(t₀; 0, a₀)`.
  have hStep17 :
      ∀ k ∈ J,
        (∀ ζ ∈ disc (ϱ k), ∀ a ∈ Metric.ball a₀ σ₁, ∀ t ∈ Metric.ball t₀ ε₁,
          F k t (ζ, a) = 0 ↔ t = t_sol k (ζ, a)) ∧
        Function.Bijective (fderiv ℂ (fun t : Cn (q - 1) => F k t (0, a₀)) t₀) := by
    intro k hkJ
    obtain ⟨_, _, _, _, _, _, _, _, hiff_k⟩ := hStep8_prop k hkJ
    refine ⟨fun ζ hζ a ha t ht => ?_, hStep6 k hkJ⟩
    exact hiff_k ζ (Metric.ball_subset_ball (hϱ_le' k hkJ) hζ)
      a (Metric.ball_subset_ball (hσ₁_le' k hkJ) ha)
      t (Metric.ball_subset_ball (hε₁_le' k hkJ) ht)
  exact ⟨hStep12.1, fun a ha => ⟨hStep12.2 a ha, hStep15 a ha, (hStep16 a ha).1, (hStep16 a ha).2⟩, hStep17⟩

end Catlin.C87.W6
