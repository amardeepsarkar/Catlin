import Catlin.C87.W6c.Thm34Setting

/-!
# Catlin.C87.W8a.Setting

Standing local boundary, dimension, defining function, Wirtinger differential/Hessian notation,
and Levi pseudoconvexity setting for Catlin 1987, §9, Theorem 9.1
(blueprint convention `c87:aux:W8-setting`, Convention 33.1):

* `topDim n q = n - q + 1`: top boundary-system and coercive-subspace dimension `d := n - q + 1`.
* `dReal f z t`, `hessian f z s t`, `hessianDiag f z t`: reducible Chapter-W8 abbreviations for
  `∂f(z)(t) = dAt (cplx f) z t`, `Hf(z)(s, t) = leviAt (cplx f) z s t`, and
  `Hf(z; t) = (leviAt (cplx f) z t t).re` from `Catlin.Core.VectorField`.
* `Setting n` (`[c87:aux:W8-setting]`): bundled standing hypotheses (`1 ≤ q ≤ n`, `Ω ⊆ ℂⁿ`,
  `z₀ ∈ bΩ`, bounded open neighbourhood `U₀` of `z₀`, smooth local defining function `r` on `U₀`
  with `Ω ∩ U₀ = {r < 0}`, `bΩ ∩ U₀ = {r = 0}`, `dr ≠ 0` on `U₀`, and Levi pseudoconvexity
  `LeviPscOn r U₀`).
* Derived local boundary identities (`Ω_inter_U₀`, `frontier_inter_U₀`, `closure_inter_U₀`),
  equivalence between `LeviPscOn r U₀` and the boundary-point formulation on `bΩ ∩ U₀`, shrinking
  and base-point helpers (`shrinkU₀`, `withBasePoint`), and bridges to `Catlin.C87.W6.setting`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate Topology

namespace Catlin.C87.W8

/-! ## 1. Dimension `d = n - q + 1` and Wirtinger differential / Hessian abbreviations -/

/-- Top system and coercive-plane dimension `d := n - q + 1` (`c87:aux:W8-setting`). -/
def topDim (n q : ℕ) : ℕ :=
  n - q + 1

@[simp] theorem one_le_topDim (n q : ℕ) : 1 ≤ topDim n q :=
  Nat.le_add_left 1 (n - q)

theorem topDim_eq_add_one_sub {n q : ℕ} (hqn : q ≤ n) : topDim n q = n + 1 - q := by
  unfold topDim
  omega

theorem topDim_le_self {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) : topDim n q ≤ n := by
  unfold topDim
  omega

theorem topDim_add_eq {n q : ℕ} (hqn : q ≤ n) : topDim n q + q = n + 1 := by
  unfold topDim
  omega

/-- Reducible Chapter-W8 notation `∂f(z)(t) := ∑_a f_{z_a}(z) t_a` for a real function
`f : ℂⁿ → ℝ`, unfolding definitionally to `Catlin.dAt (cplx f) z t` (`c87:aux:W8-setting`). -/
noncomputable abbrev dReal {n : ℕ} (f : Cn n → ℝ) (z t : Cn n) : ℂ :=
  dAt (cplx f) z t

/-- Reducible Chapter-W8 notation `Hf(z)(s, t) := ∑_{a,b} f_{z_a z̄_b}(z) s_a conj(t_b)` for a real
function `f : ℂⁿ → ℝ`, unfolding definitionally to `Catlin.leviAt (cplx f) z s t`
(`c87:aux:W8-setting`). -/
noncomputable abbrev hessian {n : ℕ} (f : Cn n → ℝ) (z s t : Cn n) : ℂ :=
  leviAt (cplx f) z s t

/-- Reducible Chapter-W8 diagonal Hessian `Hf(z; t) := Re(Hf(z)(t, t)) ∈ ℝ` for a real function
`f : ℂⁿ → ℝ`, unfolding definitionally to `(Catlin.leviAt (cplx f) z t t).re`
(`c87:aux:W8-setting`). -/
noncomputable abbrev hessianDiag {n : ℕ} (f : Cn n → ℝ) (z t : Cn n) : ℝ :=
  (leviAt (cplx f) z t t).re

section HessianAPI

variable {n : ℕ}

@[simp] theorem dReal_zero_vec (f : Cn n → ℝ) (z : Cn n) :
    dReal f z 0 = 0 := by
  simp [dReal, dAt_def]

theorem dReal_add_vec (f : Cn n → ℝ) (z t₁ t₂ : Cn n) :
    dReal f z (t₁ + t₂) = dReal f z t₁ + dReal f z t₂ := by
  simp only [dReal, dAt_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem dReal_smul_vec (f : Cn n → ℝ) (z : Cn n) (c : ℂ) (t : Cn n) :
    dReal f z (c • t) = c * dReal f z t := by
  rw [dReal, dAt_eq_dzDir, dzDir_smul_dir, ← dAt_eq_dzDir]

@[simp] theorem hessian_zero_left (f : Cn n → ℝ) (z t : Cn n) :
    hessian f z 0 t = 0 := by
  simp [hessian, leviAt_def]

@[simp] theorem hessian_zero_right (f : Cn n → ℝ) (z s : Cn n) :
    hessian f z s 0 = 0 := by
  simp [hessian, leviAt_def]

@[simp] theorem hessianDiag_zero_vec (f : Cn n → ℝ) (z : Cn n) :
    hessianDiag f z 0 = 0 := by
  simp [hessianDiag, leviAt_def]

theorem hessian_add_left (f : Cn n → ℝ) (z s₁ s₂ t : Cn n) :
    hessian f z (s₁ + s₂) t = hessian f z s₁ t + hessian f z s₂ t := by
  simp only [hessian, leviAt_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem hessian_add_right (f : Cn n → ℝ) (z s t₁ t₂ : Cn n) :
    hessian f z s (t₁ + t₂) = hessian f z s t₁ + hessian f z s t₂ := by
  simp only [hessian, leviAt_def, PiLp.add_apply, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem hessian_smul_left (f : Cn n → ℝ) (z : Cn n) (c : ℂ) (s t : Cn n) :
    hessian f z (c • s) t = c * hessian f z s t := by
  simp only [hessian, leviAt_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem hessian_smul_right (f : Cn n → ℝ) (z : Cn n) (c : ℂ) (s t : Cn n) :
    hessian f z s (c • t) = conj c * hessian f z s t := by
  simp only [hessian, leviAt_def, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem hessianDiag_smul_vec (f : Cn n → ℝ) (z : Cn n) (c : ℂ) (t : Cn n) :
    hessianDiag f z (c • t) = ‖c‖ ^ 2 * hessianDiag f z t := by
  unfold hessianDiag
  have h1 : leviAt (cplx f) z (c • t) (c • t) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * leviAt (cplx f) z t t := by
    change hessian f z (c • t) (c • t) = _
    rw [hessian_smul_left, hessian_smul_right, ← mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [h1, Complex.re_ofReal_mul]

/-- When `f` is `C^2` at `z`, `Hf(z)(t, s) = conj(Hf(z)(s, t))`, so `Hf(z)(t, t)` has zero
imaginary part and coincides in `ℂ` with `(Hf(z; t) : ℂ)`. -/
theorem hessian_conj_symm {f : Cn n → ℝ} {z : Cn n} (hf : ContDiffAt ℝ 2 f z) (s t : Cn n) :
    hessian f z t s = conj (hessian f z s t) := by
  have hfc : ContDiffAt ℝ 2 (cplx f) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hf
  have hcplx : (fun w => conj (cplx f w)) = cplx f := by
    funext w; simp [cplx]
  simp only [hessian, leviAt_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hab : conj (dz b (dzbar a (cplx f)) z) = dz a (dzbar b (cplx f)) z := by
    rw [dz_dzbar_comm hfc b a, conj_dzbar,
      show (fun x => conj (dz b (cplx f) x)) = dzbar b (cplx f) from ?_]
    funext y
    rw [conj_dz, hcplx]
  rw [hab]
  ring

theorem hessian_self_eq_ofReal {f : Cn n → ℝ} {z : Cn n} (hf : ContDiffAt ℝ 2 f z) (t : Cn n) :
    hessian f z t t = (hessianDiag f z t : ℂ) := by
  have hsym := hessian_conj_symm hf t t
  apply Complex.ext
  · rfl
  · have him : (hessian f z t t).im = -(hessian f z t t).im := by
      conv_lhs => rw [hsym]
      simp
    rw [Complex.ofReal_im]
    linarith

/-- Equivalence between `Catlin.LeviPscOn r U₀` and the printed Levi condition of Convention 33.1
(`∀ p ∈ bΩ ∩ U₀, ∀ t, ∂r(p)(t) = 0 → Hr(p; t) ≥ 0`) whenever `IsDefiningOn Ω U₀ r`. -/
theorem leviPscOn_iff_frontier {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) :
    LeviPscOn r U₀ ↔
      ∀ p ∈ frontier Ω ∩ U₀, ∀ t : Cn n, dReal r p t = 0 → 0 ≤ hessianDiag r p t := by
  constructor
  · intro hpsc p ⟨hpf, hpU⟩ t ht
    exact hpsc p hpU ((hdef.mem_frontier_iff hpU).mp hpf) t ht
  · intro h p hpU hrp t ht
    exact h p ⟨(hdef.mem_frontier_iff hpU).mpr hrp, hpU⟩ t ht

end HessianAPI

/-! ## 2. Primary convention structure `Catlin.C87.W8.Setting` (`c87:aux:W8-setting`) -/

/-- [c87:aux:W8-setting] Standing local boundary, dimension, defining function, and Levi
pseudoconvexity setting for Catlin 1987, §9 (`1 ≤ q ≤ n`, `d = n - q + 1`, `z₀ ∈ bΩ`, bounded open
neighbourhood `U₀` of `z₀`, smooth local defining function `r` on `U₀` with `Ω ∩ U₀ = {r < 0}`,
`bΩ ∩ U₀ = {r = 0}`, `dr ≠ 0` on `U₀`, and Levi pseudoconvexity `LeviPscOn r U₀`). -/
structure Setting (n : ℕ) where
  /-- Form degree `q` (`1 ≤ q ≤ n`). -/
  q : ℕ
  /-- Lower bound `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- Upper bound `q ≤ n` (together with `hq_pos`, this implies `1 ≤ n`). -/
  hq_le : q ≤ n
  /-- Ambient domain `Ω ⊆ ℂⁿ`. -/
  Ω : Set (Cn n)
  /-- Base boundary point `z₀ ∈ bΩ`. -/
  z₀ : Cn n
  /-- Bounded open neighbourhood `U₀` of `z₀`. -/
  U₀ : Set (Cn n)
  /-- `U₀` is bounded in `ℂⁿ`. -/
  isBounded_U₀ : Bornology.IsBounded U₀
  /-- `z₀ ∈ U₀`. -/
  z₀_mem_U₀ : z₀ ∈ U₀
  /-- `z₀ ∈ bΩ` (`frontier Ω`). -/
  z₀_mem_frontier : z₀ ∈ frontier Ω
  /-- Smooth local defining function `r : ℂⁿ → ℝ` of `Ω` on `U₀`. -/
  r : Cn n → ℝ
  /-- `r` is a smooth local defining function of `Ω` on the open set `U₀`. -/
  isDefiningOn : IsDefiningOn Ω U₀ r
  /-- Levi pseudoconvexity of `bΩ ∩ U₀` (`Hr(p; t) ≥ 0` when `p ∈ bΩ ∩ U₀` and `∂r(p)(t) = 0`). -/
  leviPscOn : LeviPscOn r U₀

namespace Setting

variable {n : ℕ}

/-- Top dimension `d := n - q + 1` in `S : Setting n` (`c87:aux:W8-setting`). -/
def d (S : Setting n) : ℕ :=
  topDim n S.q

theorem one_le_n (S : Setting n) : 1 ≤ n :=
  Nat.le_trans S.hq_pos S.hq_le

theorem n_pos (S : Setting n) : 0 < n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one S.one_le_n

theorem one_le_d (S : Setting n) : 1 ≤ S.d :=
  one_le_topDim n S.q

theorem d_le_n (S : Setting n) : S.d ≤ n :=
  topDim_le_self S.hq_pos S.hq_le

theorem d_add_q (S : Setting n) : S.d + S.q = n + 1 :=
  topDim_add_eq S.hq_le

theorem isOpen_U₀ (S : Setting n) : IsOpen S.U₀ :=
  S.isDefiningOn.isOpen

theorem U₀_nonempty (S : Setting n) : S.U₀.Nonempty :=
  ⟨S.z₀, S.z₀_mem_U₀⟩

theorem frontier_nonempty (S : Setting n) : (frontier S.Ω).Nonempty :=
  ⟨S.z₀, S.z₀_mem_frontier⟩

theorem isCompact_closure_U₀ (S : Setting n) : IsCompact (closure S.U₀) :=
  S.isBounded_U₀.isCompact_closure

theorem smooth_r (S : Setting n) : ContDiffOn ℝ ∞ S.r S.U₀ :=
  S.isDefiningOn.smooth

theorem dr_ne (S : Setting n) {z : Cn n} (hz : z ∈ S.U₀) : fderiv ℝ S.r z ≠ 0 :=
  S.isDefiningOn.dr_ne z hz

theorem mem_Ω_iff (S : Setting n) {z : Cn n} (hz : z ∈ S.U₀) :
    z ∈ S.Ω ↔ S.r z < 0 :=
  S.isDefiningOn.mem_iff z hz

theorem Ω_inter_U₀ (S : Setting n) :
    S.Ω ∩ S.U₀ = {z ∈ S.U₀ | S.r z < 0} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_sep_iff]
  exact ⟨fun ⟨hzΩ, hzU⟩ => ⟨hzU, (S.mem_Ω_iff hzU).mp hzΩ⟩,
    fun ⟨hzU, hrz⟩ => ⟨(S.mem_Ω_iff hzU).mpr hrz, hzU⟩⟩

theorem isOpen_Ω_inter_U₀ (S : Setting n) : IsOpen (S.Ω ∩ S.U₀) := by
  rw [S.Ω_inter_U₀]
  exact S.smooth_r.continuousOn.isOpen_inter_preimage S.isOpen_U₀ isOpen_Iio

theorem mem_frontier_iff (S : Setting n) {z : Cn n} (hz : z ∈ S.U₀) :
    z ∈ frontier S.Ω ↔ S.r z = 0 :=
  S.isDefiningOn.mem_frontier_iff hz

theorem frontier_inter_U₀ (S : Setting n) :
    frontier S.Ω ∩ S.U₀ = {z ∈ S.U₀ | S.r z = 0} :=
  S.isDefiningOn.frontier_inter_eq

@[simp] theorem r_z₀ (S : Setting n) : S.r S.z₀ = 0 :=
  (S.mem_frontier_iff S.z₀_mem_U₀).mp S.z₀_mem_frontier

theorem mem_closure_iff (S : Setting n) {z : Cn n} (hz : z ∈ S.U₀) :
    z ∈ closure S.Ω ↔ S.r z ≤ 0 := by
  constructor
  · intro hzcl
    by_contra hnot
    have hgt : 0 < S.r z := lt_of_not_ge hnot
    have hopen : IsOpen {w ∈ S.U₀ | 0 < S.r w} :=
      S.smooth_r.continuousOn.isOpen_inter_preimage S.isOpen_U₀ isOpen_Ioi
    obtain ⟨w, ⟨hwU, hpos⟩, hwΩ⟩ :=
      _root_.mem_closure_iff.mp hzcl {w ∈ S.U₀ | 0 < S.r w} hopen ⟨hz, hgt⟩
    have hlt : S.r w < 0 := (S.mem_Ω_iff hwU).mp hwΩ
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact subset_closure ((S.mem_Ω_iff hz).mpr hlt)
    · exact frontier_subset_closure ((S.mem_frontier_iff hz).mpr heq)

theorem closure_inter_U₀ (S : Setting n) :
    closure S.Ω ∩ S.U₀ = {z ∈ S.U₀ | S.r z ≤ 0} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_sep_iff]
  exact ⟨fun ⟨hzcl, hzU⟩ => ⟨hzU, (S.mem_closure_iff hzU).mp hzcl⟩,
    fun ⟨hzU, hrz⟩ => ⟨(S.mem_closure_iff hzU).mpr hrz, hzU⟩⟩

/-- Boundary Levi condition as stated in Convention 33.1 (`c87:aux:W8-setting`): for every
`p ∈ bΩ ∩ U₀` and `t ∈ ℂⁿ` with `∂r(p)(t) = 0`, one has `Hr(p; t) ≥ 0`. -/
theorem levi_on_frontier (S : Setting n) {p : Cn n} (hp : p ∈ frontier S.Ω ∩ S.U₀)
    {t : Cn n} (ht : dReal S.r p t = 0) :
    0 ≤ hessianDiag S.r p t :=
  (leviPscOn_iff_frontier S.isDefiningOn).mp S.leviPscOn p hp t ht

/-- Underlying `Catlin.C87.W6.setting` (`c87:conv:W6-setting`) of `S : Setting n`. -/
theorem toW6Setting (S : Setting n) : W6.setting n S.q S.Ω S.U₀ S.z₀ S.r where
  hq_pos := S.hq_pos
  hq_le := S.hq_le
  mem_nhd := S.z₀_mem_U₀
  mem_frontier := S.z₀_mem_frontier
  isDefiningOn := S.isDefiningOn

/-- Build `Setting n` from a `W6.setting` witness together with `IsBounded U₀` and `LeviPscOn r U₀`. -/
def ofW6Setting {q : ℕ} {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hW6 : W6.setting n q Ω U₀ z₀ r) (hbdd : Bornology.IsBounded U₀)
    (hpsc : LeviPscOn r U₀) : Setting n where
  q := q
  hq_pos := hW6.hq_pos
  hq_le := hW6.hq_le
  Ω := Ω
  z₀ := z₀
  U₀ := U₀
  isBounded_U₀ := hbdd
  z₀_mem_U₀ := hW6.mem_nhd
  z₀_mem_frontier := hW6.mem_frontier
  r := r
  isDefiningOn := hW6.isDefiningOn
  leviPscOn := hpsc

/-- Shrink `U₀` to any open neighbourhood `U' ⊆ S.U₀` of `S.z₀` (`IsBounded U'` is automatic). -/
def shrinkU₀ (S : Setting n) {U' : Set (Cn n)} (hU' : IsOpen U') (hz₀ : S.z₀ ∈ U')
    (hsub : U' ⊆ S.U₀) : Setting n where
  q := S.q
  hq_pos := S.hq_pos
  hq_le := S.hq_le
  Ω := S.Ω
  z₀ := S.z₀
  U₀ := U'
  isBounded_U₀ := S.isBounded_U₀.subset hsub
  z₀_mem_U₀ := hz₀
  z₀_mem_frontier := S.z₀_mem_frontier
  r := S.r
  isDefiningOn := S.isDefiningOn.mono hU' hsub
  leviPscOn := S.leviPscOn.mono hsub

/-- Replace the base boundary point `z₀` by any `a ∈ bΩ ∩ U₀`. -/
def withBasePoint (S : Setting n) (a : Cn n) (haU : a ∈ S.U₀)
    (haf : a ∈ frontier S.Ω) : Setting n :=
  { S with z₀ := a, z₀_mem_U₀ := haU, z₀_mem_frontier := haf }

end Setting

end Catlin.C87.W8
