import Catlin.C87.W6a.Setting
import Catlin.C87.W6a.Dq

/-!
# Catlin.C87.W6c.Thm34Setting

Standing data and derived exponents for the proof of Theorem 3.4 at `z₀ = 0 ∈ bΩ`
(blueprint convention `c87:conv:W6-thm34`; Catlin 1987, §3, pp. 148–150).

* Boundary zero-locus lemmas for `IsDefiningOn`: `IsDefiningOn.mem_frontier_iff` and
  `IsDefiningOn.frontier_inter_eq` (`frontier Ω ∩ U₀ = {z ∈ U₀ | r z = 0}`).
* Standalone exponent definitions for `n, q : ℕ` and `D, ε : ℝ`:
  `thm34T' n q D = (D / 2) ^ (n - q)`, `thm34N n q D = ⌊thm34T' n q D⌋₊`,
  `thm34K n q D = max (thm34N n q D) (⌊D / 2⌋₊ + 1)`, and `thm34Eta0 ε = min ε 1`.
* Primary structure `Catlin.C87.W6.thm34Setting n q` bundling `(Ω, U₀, r, ε, C₀, c₀)` and the
  standing hypotheses at `z₀ = 0`, with projections `D`, `T'`, `N` (`T''`), `K`, `η₀`, translation
  constructor `thm34Setting.translate` from an arbitrary boundary point `z₀`, and unitary image
  constructor `thm34Setting.mapLinearIsometryEquiv`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

/-! ### Local boundary zero-locus characterization for `IsDefiningOn` -/

section BoundaryZeroLocus

variable {n : ℕ} {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}

/-- On `U₀`, any point of `frontier Ω` lies in `{r = 0}`. -/
theorem Catlin.IsDefiningOn.r_eq_zero_of_mem_frontier (h : IsDefiningOn Ω U₀ r)
    {z : Cn n} (hzU : z ∈ U₀) (hzf : z ∈ frontier Ω) : r z = 0 := by
  by_contra hne
  rcases lt_trichotomy (r z) 0 with hlt | heq | hgt
  · have hopen : IsOpen {w ∈ U₀ | r w < 0} :=
      h.smooth.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Iio
    have hsub : {w ∈ U₀ | r w < 0} ⊆ Ω := fun w ⟨hwU, hrw⟩ => (h.mem_iff w hwU).mpr hrw
    have hint : z ∈ interior Ω :=
      mem_interior.mpr ⟨{w ∈ U₀ | r w < 0}, hsub, hopen, ⟨hzU, hlt⟩⟩
    exact hzf.2 hint
  · exact hne heq
  · have hopen : IsOpen {w ∈ U₀ | 0 < r w} :=
      h.smooth.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Ioi
    have hdisj : Disjoint {w ∈ U₀ | 0 < r w} Ω := by
      rw [Set.disjoint_left]
      intro w ⟨hwU, hpos⟩ hwΩ
      have hlt := (h.mem_iff w hwU).mp hwΩ
      linarith
    have hnotcl : z ∉ closure Ω := by
      intro hcl
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hcl {w ∈ U₀ | 0 < r w} hopen ⟨hzU, hgt⟩
      exact Set.disjoint_left.mp hdisj hw1 hw2
    exact hnotcl hzf.1

/-- Since `dr ≠ 0` on `U₀`, any point `z ∈ U₀` with `r z = 0` belongs to `frontier Ω`. -/
theorem Catlin.IsDefiningOn.mem_frontier_of_r_eq_zero (h : IsDefiningOn Ω U₀ r)
    {z : Cn n} (hzU : z ∈ U₀) (hrz : r z = 0) : z ∈ frontier Ω := by
  have hdiff : DifferentiableAt ℝ r z :=
    (h.smooth.contDiffAt (h.isOpen.mem_nhds hzU)).differentiableAt (by simp)
  have hfderiv : HasFDerivAt r (fderiv ℝ r z) z := hdiff.hasFDerivAt
  obtain ⟨v₀, hv₀⟩ : ∃ v : Cn n, fderiv ℝ r z v ≠ 0 := by
    by_contra hall
    exact h.dr_ne z hzU (ContinuousLinearMap.ext fun v => by_contra fun hv => hall ⟨v, hv⟩)
  let w : Cn n := if 0 < fderiv ℝ r z v₀ then v₀ else -v₀
  have hw_pos : 0 < fderiv ℝ r z w := by
    dsimp [w]
    split_ifs with hpos
    · exact hpos
    · rw [map_neg, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hpos) hv₀
  let γ : ℝ → Cn n := fun t => z + t • w
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_deriv : HasDerivAt γ w 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hφ_deriv : HasDerivAt (fun t : ℝ => r (γ t)) (fderiv ℝ r z w) 0 := by
    have hf' : HasFDerivAt r (fderiv ℝ r z) (γ 0) := hγ0.symm ▸ hfderiv
    exact hf'.comp_hasDerivAt 0 hγ_deriv
  have hslope := hφ_deriv.tendsto_slope_zero
  have hφ0 : r (γ 0) = 0 := by rw [hγ0, hrz]
  let tPos : ℕ → ℝ := fun k => (((k + 1 : ℕ) : ℝ))⁻¹
  let tNeg : ℕ → ℝ := fun k => -tPos k
  have htPos_pos : ∀ k : ℕ, 0 < tPos k := fun k =>
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
  have htNeg_neg : ∀ k : ℕ, tNeg k < 0 := fun k => neg_lt_zero.mpr (htPos_pos k)
  have htPos_lim : Filter.Tendsto tPos Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have htNeg_lim : Filter.Tendsto tNeg Filter.atTop (𝓝 (0 : ℝ)) := by
    have hneg := htPos_lim.neg
    rw [neg_zero] at hneg
    exact hneg
  have htPos_nhdsWithin : Filter.Tendsto tPos Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tPos htPos_lim
      (Filter.Eventually.of_forall fun k => (htPos_pos k).ne')
  have htNeg_nhdsWithin : Filter.Tendsto tNeg Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tNeg htNeg_lim
      (Filter.Eventually.of_forall fun k => (htNeg_neg k).ne)
  have hγ_pos_lim : Filter.Tendsto (γ ∘ tPos) Filter.atTop (𝓝 z) := by
    have hc := (hγ_cont.continuousAt (x := (0 : ℝ))).tendsto.comp htPos_lim
    exact hγ0 ▸ hc
  have hγ_neg_lim : Filter.Tendsto (γ ∘ tNeg) Filter.atTop (𝓝 z) := by
    have hc := (hγ_cont.continuousAt (x := (0 : ℝ))).tendsto.comp htNeg_lim
    exact hγ0 ▸ hc
  refine ⟨?_, ?_⟩
  · have hev_slope := (hslope.comp htNeg_nhdsWithin).eventually (Ioi_mem_nhds hw_pos)
    have hev_U : ∀ᶠ k in Filter.atTop, γ (tNeg k) ∈ U₀ :=
      hγ_neg_lim.eventually (h.isOpen.mem_nhds hzU)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_slope.and hev_U)
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k => γ (tNeg (k + N₀)), fun k => ?_, ?_⟩
    · obtain ⟨hsl, hU⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      simp only [Function.comp_apply, zero_add, hφ0, sub_zero, smul_eq_mul] at hsl
      have hinv_neg : (tNeg (k + N₀))⁻¹ < 0 := inv_lt_zero.mpr (htNeg_neg (k + N₀))
      have hr_lt : r (γ (tNeg (k + N₀))) < 0 := by
        by_contra hge
        have hnn : 0 ≤ r (γ (tNeg (k + N₀))) := le_of_not_gt hge
        have hle : (tNeg (k + N₀))⁻¹ * r (γ (tNeg (k + N₀))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hinv_neg.le hnn
        linarith
      exact (h.mem_iff _ hU).mpr hr_lt
    · exact hγ_neg_lim.comp (Filter.tendsto_add_atTop_nat N₀)
  · intro hint
    have hev_Ω : ∀ᶠ k in Filter.atTop, γ (tPos k) ∈ Ω :=
      hγ_pos_lim.eventually (mem_interior_iff_mem_nhds.mp hint)
    have hev_slope := (hslope.comp htPos_nhdsWithin).eventually (Ioi_mem_nhds hw_pos)
    have hev_U : ∀ᶠ k in Filter.atTop, γ (tPos k) ∈ U₀ :=
      hγ_pos_lim.eventually (h.isOpen.mem_nhds hzU)
    obtain ⟨k, ⟨hΩ, hsl⟩, hU⟩ := ((hev_Ω.and hev_slope).and hev_U).exists
    simp only [Function.comp_apply, zero_add, hφ0, sub_zero, smul_eq_mul] at hsl
    have hinv_pos : 0 < (tPos k)⁻¹ := inv_pos.mpr (htPos_pos k)
    have hr_pos : 0 < r (γ (tPos k)) := (mul_pos_iff_of_pos_left hinv_pos).mp hsl
    have hr_lt : r (γ (tPos k)) < 0 := (h.mem_iff _ hU).mp hΩ
    linarith

/-- For a local defining function `r` of `Ω` on `U₀`, `z ∈ bΩ ↔ r z = 0` at every `z ∈ U₀`. -/
theorem Catlin.IsDefiningOn.mem_frontier_iff (h : IsDefiningOn Ω U₀ r)
    {z : Cn n} (hzU : z ∈ U₀) : z ∈ frontier Ω ↔ r z = 0 :=
  ⟨h.r_eq_zero_of_mem_frontier hzU, h.mem_frontier_of_r_eq_zero hzU⟩

/-- For a local defining function `r` of `Ω` on `U₀`, `bΩ ∩ U₀ = {z ∈ U₀ | r z = 0}`. -/
theorem Catlin.IsDefiningOn.frontier_inter_eq (h : IsDefiningOn Ω U₀ r) :
    frontier Ω ∩ U₀ = {z ∈ U₀ | r z = 0} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hzf, hzU⟩ => ⟨hzU, h.r_eq_zero_of_mem_frontier hzU hzf⟩,
    fun ⟨hzU, hrz⟩ => ⟨h.mem_frontier_of_r_eq_zero hzU hrz, hzU⟩⟩

end BoundaryZeroLocus

namespace Catlin.C87.W6

/-! ### Standalone exponent functions of convention `c87:conv:W6-thm34` -/

/-- Real exponent `T' := (D / 2) ^ (n - q)` of convention `c87:conv:W6-thm34` and Theorem 3.4. -/
noncomputable def thm34T' (n q : ℕ) (D : ℝ) : ℝ :=
  (D / 2) ^ (n - q)

/-- Integer part `N := ⌊T'⌋₊` (Catlin's `T'' = ⟦T'⟧`) of convention `c87:conv:W6-thm34`. -/
noncomputable def thm34N (n q : ℕ) (D : ℝ) : ℕ :=
  ⌊thm34T' n q D⌋₊

/-- Taylor truncation parameter `K := max(N, ⌊D / 2⌋₊ + 1)` of convention `c87:conv:W6-thm34`. -/
noncomputable def thm34K (n q : ℕ) (D : ℝ) : ℕ :=
  max (thm34N n q D) (⌊D / 2⌋₊ + 1)

/-- Capped slack `η₀ := min(ε, 1)` of convention `c87:conv:W6-thm34`. -/
noncomputable def thm34Eta0 (ε : ℝ) : ℝ :=
  min ε 1

section StandaloneAPI

@[simp] theorem thm34T'_def (n q : ℕ) (D : ℝ) : thm34T' n q D = (D / 2) ^ (n - q) := rfl

@[simp] theorem thm34T'_of_ge {n q : ℕ} (hq : n ≤ q) (D : ℝ) : thm34T' n q D = 1 := by
  have hsub : n - q = 0 := Nat.sub_eq_zero_of_le hq
  simp [thm34T', hsub]

@[simp] theorem thm34T'_self (n : ℕ) (D : ℝ) : thm34T' n n D = 1 :=
  thm34T'_of_ge le_rfl D

theorem thm34T'_nonneg {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) : 0 ≤ thm34T' n q D :=
  pow_nonneg (by linarith) (n - q)

@[simp] theorem thm34N_of_ge {n q : ℕ} (hq : n ≤ q) (D : ℝ) : thm34N n q D = 1 := by
  rw [thm34N, thm34T'_of_ge hq]
  exact Nat.floor_one

@[simp] theorem thm34N_self (n : ℕ) (D : ℝ) : thm34N n n D = 1 :=
  thm34N_of_ge le_rfl D

theorem thm34N_le_thm34T' {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    (thm34N n q D : ℝ) ≤ thm34T' n q D :=
  Nat.floor_le (thm34T'_nonneg hD)

theorem thm34T'_lt_thm34N_add_one (n q : ℕ) (D : ℝ) :
    thm34T' n q D < (thm34N n q D : ℝ) + 1 :=
  Nat.lt_floor_add_one (thm34T' n q D)

theorem intCast_thm34N {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    (thm34N n q D : ℤ) = ⌊thm34T' n q D⌋ :=
  Int.natCast_floor_eq_floor (thm34T'_nonneg hD)

theorem thm34N_le_thm34K (n q : ℕ) (D : ℝ) : thm34N n q D ≤ thm34K n q D :=
  le_max_left _ _

theorem two_mul_thm34N_le_two_mul_thm34K (n q : ℕ) (D : ℝ) :
    2 * thm34N n q D ≤ 2 * thm34K n q D :=
  Nat.mul_le_mul_left 2 (thm34N_le_thm34K n q D)

theorem floor_half_add_one_le_thm34K (n q : ℕ) (D : ℝ) :
    ⌊D / 2⌋₊ + 1 ≤ thm34K n q D :=
  le_max_right _ _

theorem one_le_thm34K (n q : ℕ) (D : ℝ) : 1 ≤ thm34K n q D :=
  le_trans (Nat.le_add_left 1 _) (floor_half_add_one_le_thm34K n q D)

theorem lt_two_mul_thm34K (n q : ℕ) (D : ℝ) : D < (2 * thm34K n q D : ℝ) := by
  have hlt : D / 2 < (⌊D / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (D / 2)
  have hle : ((⌊D / 2⌋₊ + 1 : ℕ) : ℝ) ≤ (thm34K n q D : ℝ) := by
    exact_mod_cast floor_half_add_one_le_thm34K n q D
  push_cast at hle ⊢
  linarith

theorem lt_two_mul_thm34K_add_one (n q : ℕ) (D : ℝ) : D < (2 * thm34K n q D : ℝ) + 1 := by
  linarith [lt_two_mul_thm34K n q D]

theorem one_le_thm34T'_of_two_le {n q : ℕ} {D : ℝ} (hqn : q ≤ n) (h2 : q < n → 2 ≤ D) :
    1 ≤ thm34T' n q D := by
  rcases eq_or_lt_of_le hqn with rfl | hlt
  · simp
  · have hD2 : 1 ≤ D / 2 := by linarith [h2 hlt]
    exact one_le_pow₀ hD2

theorem one_le_thm34N_of_two_le {n q : ℕ} {D : ℝ} (hqn : q ≤ n) (h2 : q < n → 2 ≤ D) :
    1 ≤ thm34N n q D := by
  have h1 : (1 : ℝ) ≤ thm34T' n q D := one_le_thm34T'_of_two_le hqn h2
  exact (Nat.le_floor_iff (by linarith)).mpr (by simpa using h1)

theorem thm34Eta0_pos {ε : ℝ} (hε : 0 < ε) : 0 < thm34Eta0 ε :=
  lt_min hε zero_lt_one

theorem thm34Eta0_le_left (ε : ℝ) : thm34Eta0 ε ≤ ε :=
  min_le_left ε 1

theorem thm34Eta0_le_one (ε : ℝ) : thm34Eta0 ε ≤ 1 :=
  min_le_right ε 1

theorem thm34Eta0_mem_Ioc {ε : ℝ} (hε : 0 < ε) : thm34Eta0 ε ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨thm34Eta0_pos hε, thm34Eta0_le_one ε⟩

end StandaloneAPI

/-! ### Primary convention `Catlin.C87.W6.thm34Setting` -/

/-- [c87:conv:W6-thm34] Standing data for the proof of Theorem 3.4 at `z₀ = 0 ∈ bΩ`:
`1 ≤ q ≤ n`, smooth local defining function `r` of `Ω` on an open neighbourhood `U₀` of `0` with
`dr ≠ 0` on `U₀` and `bΩ ∩ U₀ = {z ∈ U₀ | r z = 0}`, finite `q`-type `D_q(0) < ∞`, and
normalization constants `ε > 0`, `C₀ ≥ 1`, `c₀ > 0`. -/
structure thm34Setting (n q : ℕ) where
  /-- Ambient domain/subset `Ω ⊆ ℂⁿ`. -/
  Ω : Set (Cn n)
  /-- Open neighbourhood `U₀ ⊆ ℂⁿ` of `0` carrying the local defining function `r`. -/
  U₀ : Set (Cn n)
  /-- Smooth local defining function `r : ℂⁿ → ℝ` of `Ω` on `U₀`. -/
  r : Cn n → ℝ
  /-- Exponent slack `ε > 0` in `2T' + ε`. -/
  ε : ℝ
  /-- Derivative operator-norm upper bound `C₀ ≥ 1`. -/
  C₀ : ℝ
  /-- `q × q` Jacobian minor lower bound `c₀ > 0`. -/
  c₀ : ℝ
  /-- Lower bound `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- Upper bound `q ≤ n` (together with `hq_pos`, this entails `1 ≤ n`). -/
  hq_le : q ≤ n
  /-- `0 ∈ U₀`. -/
  zero_mem_U₀ : (0 : Cn n) ∈ U₀
  /-- `0 ∈ bΩ`. -/
  zero_mem_frontier : (0 : Cn n) ∈ frontier Ω
  /-- `r` is a smooth local defining function of `Ω` on `U₀` (`Ω ∩ U₀ = {r < 0}`, `dr ≠ 0` on `U₀`). -/
  isDefiningOn : IsDefiningOn Ω U₀ r
  /-- Finite `q`-type `D_q(0) < ∞` at the origin. -/
  Dq_lt_top : Catlin.C87.Dq r 0 q < ⊤
  /-- Normalization exponent slack `0 < ε`. -/
  ε_pos : 0 < ε
  /-- Normalization derivative bound `1 ≤ C₀`. -/
  one_le_C₀ : 1 ≤ C₀
  /-- Normalization minor bound `0 < c₀`. -/
  c₀_pos : 0 < c₀

namespace thm34Setting

variable {n q : ℕ}

/-- Underlying `c87:conv:W6-setting` witness at `z₀ = 0`. -/
theorem toSetting (S : thm34Setting n q) : setting n q S.Ω S.U₀ 0 S.r where
  hq_pos := S.hq_pos
  hq_le := S.hq_le
  mem_nhd := S.zero_mem_U₀
  mem_frontier := S.zero_mem_frontier
  isDefiningOn := S.isDefiningOn

/-- Build `thm34Setting n q` from `setting n q Ω U₀ 0 r`, finite `D_q(0)`, and `(ε, C₀, c₀)`. -/
def ofSetting {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ} (hset : setting n q Ω U₀ 0 r)
    (hDq : Catlin.C87.Dq r 0 q < ⊤) {ε C₀ c₀ : ℝ} (hε : 0 < ε) (hC₀ : 1 ≤ C₀)
    (hc₀ : 0 < c₀) : thm34Setting n q where
  Ω := Ω
  U₀ := U₀
  r := r
  ε := ε
  C₀ := C₀
  c₀ := c₀
  hq_pos := hset.hq_pos
  hq_le := hset.hq_le
  zero_mem_U₀ := hset.mem_nhd
  zero_mem_frontier := hset.mem_frontier
  isDefiningOn := hset.isDefiningOn
  Dq_lt_top := hDq
  ε_pos := hε
  one_le_C₀ := hC₀
  c₀_pos := hc₀

theorem isEmpty_of_lt_one (n : ℕ) {q : ℕ} (hq : q < 1) : IsEmpty (thm34Setting n q) :=
  ⟨fun S => by have := S.hq_pos; omega⟩

theorem isEmpty_of_gt {n q : ℕ} (hq : n < q) : IsEmpty (thm34Setting n q) :=
  ⟨fun S => by have := S.hq_le; omega⟩

theorem isEmpty_zero_dim (q : ℕ) : IsEmpty (thm34Setting 0 q) :=
  ⟨fun S => by have := S.hq_pos; have := S.hq_le; omega⟩

theorem one_le_n (S : thm34Setting n q) : 1 ≤ n :=
  le_trans S.hq_pos S.hq_le

theorem n_pos (S : thm34Setting n q) : 0 < n :=
  S.one_le_n

theorem q_pos (S : thm34Setting n q) : 0 < q :=
  S.hq_pos

section Derived

variable (S : thm34Setting n q)

theorem isOpen_U₀ : IsOpen S.U₀ :=
  S.isDefiningOn.isOpen

theorem smooth_r : ContDiffOn ℝ ∞ S.r S.U₀ :=
  S.isDefiningOn.smooth

theorem smoothNear_r : SmoothNear S.r 0 :=
  S.toSetting.smoothNear_r

theorem r_zero : S.r 0 = 0 :=
  S.toSetting.r_eq_zero

theorem dr_zero_ne : fderiv ℝ S.r 0 ≠ 0 :=
  S.isDefiningOn.dr_ne 0 S.zero_mem_U₀

theorem mem_frontier_iff {z : Cn n} (hz : z ∈ S.U₀) : z ∈ frontier S.Ω ↔ S.r z = 0 :=
  S.isDefiningOn.mem_frontier_iff hz

theorem frontier_inter_U₀ : frontier S.Ω ∩ S.U₀ = {z ∈ S.U₀ | S.r z = 0} :=
  S.isDefiningOn.frontier_inter_eq

theorem C₀_pos : 0 < S.C₀ :=
  lt_of_lt_of_le zero_lt_one S.one_le_C₀

theorem C₀_nonneg : 0 ≤ S.C₀ :=
  S.C₀_pos.le

theorem c₀_nonneg : 0 ≤ S.c₀ :=
  S.c₀_pos.le

/-- Finite real `q`-type `D := D_q(0).toReal` (`c87:conv:W6-thm34`). -/
noncomputable def D : ℝ :=
  (Catlin.C87.Dq S.r 0 q).toReal

/-- Real contact exponent `T' := (D / 2) ^ (n - q)` (`c87:conv:W6-thm34`). -/
noncomputable def T' : ℝ :=
  thm34T' n q S.D

/-- Integer part `N := ⌊T'⌋₊` (Catlin's `T'' = ⟦T'⟧`, `c87:conv:W6-thm34`). -/
noncomputable def N : ℕ :=
  thm34N n q S.D

/-- Alias `T''` for `N = ⌊T'⌋₊` matching Catlin's printed symbol `T''`. -/
noncomputable abbrev T'' : ℕ :=
  S.N

/-- Taylor degree parameter `K := max(N, ⌊D / 2⌋₊ + 1)` (`c87:conv:W6-thm34`). -/
noncomputable def K : ℕ :=
  thm34K n q S.D

/-- Capped slack `η₀ := min(ε, 1)` (`c87:conv:W6-thm34`). -/
noncomputable def η₀ : ℝ :=
  thm34Eta0 S.ε

theorem D_nonneg : 0 ≤ S.D :=
  ENNReal.toReal_nonneg

@[simp] theorem ofReal_D : ENNReal.ofReal S.D = Catlin.C87.Dq S.r 0 q :=
  ENNReal.ofReal_toReal S.Dq_lt_top.ne

theorem T'_eq : S.T' = (S.D / 2) ^ (n - q) := rfl

theorem N_eq : S.N = ⌊S.T'⌋₊ := rfl

theorem K_eq : S.K = max S.N (⌊S.D / 2⌋₊ + 1) := rfl

theorem η₀_eq : S.η₀ = min S.ε 1 := rfl

theorem T'_nonneg : 0 ≤ S.T' :=
  thm34T'_nonneg S.D_nonneg

theorem N_le_T' : (S.N : ℝ) ≤ S.T' :=
  thm34N_le_thm34T' S.D_nonneg

theorem T'_lt_N_add_one : S.T' < (S.N : ℝ) + 1 :=
  thm34T'_lt_thm34N_add_one n q S.D

theorem intCast_N : (S.N : ℤ) = ⌊S.T'⌋ :=
  intCast_thm34N S.D_nonneg

theorem N_le_K : S.N ≤ S.K :=
  thm34N_le_thm34K n q S.D

theorem two_mul_N_le_two_mul_K : 2 * S.N ≤ 2 * S.K :=
  two_mul_thm34N_le_two_mul_thm34K n q S.D

theorem one_le_K : 1 ≤ S.K :=
  one_le_thm34K n q S.D

theorem D_lt_two_mul_K : S.D < (2 * S.K : ℝ) :=
  lt_two_mul_thm34K n q S.D

theorem D_lt_two_mul_K_add_one : S.D < (2 * S.K : ℝ) + 1 :=
  lt_two_mul_thm34K_add_one n q S.D

theorem T'_eq_one_of_eq (hq : q = n) : S.T' = 1 := by
  subst hq
  exact thm34T'_self q S.D

theorem N_eq_one_of_eq (hq : q = n) : S.N = 1 := by
  subst hq
  exact thm34N_self q S.D

theorem one_le_N_of_eq (hq : q = n) : 1 ≤ S.N := by
  rw [S.N_eq_one_of_eq hq]

theorem one_le_T'_of_two_le_D (h2 : q < n → 2 ≤ S.D) : 1 ≤ S.T' :=
  one_le_thm34T'_of_two_le S.hq_le h2

theorem one_le_N_of_two_le_D (h2 : q < n → 2 ≤ S.D) : 1 ≤ S.N :=
  one_le_thm34N_of_two_le S.hq_le h2

/-- Once `c87:aux:W6-Dq-bounds` supplies `q < n → 2 ≤ D_q(0)`, `1 ≤ S.N` follows immediately. -/
theorem one_le_N_of_two_le_Dq (h2 : q < n → (2 : ℝ≥0∞) ≤ Catlin.C87.Dq S.r 0 q) :
    1 ≤ S.N := by
  refine S.one_le_N_of_two_le_D fun hlt => ?_
  have hle := ENNReal.toReal_mono S.Dq_lt_top.ne (h2 hlt)
  simpa [thm34Setting.D] using hle

theorem η₀_pos : 0 < S.η₀ :=
  thm34Eta0_pos S.ε_pos

theorem η₀_le_ε : S.η₀ ≤ S.ε :=
  thm34Eta0_le_left S.ε

theorem η₀_le_one : S.η₀ ≤ 1 :=
  thm34Eta0_le_one S.ε

theorem η₀_mem_Ioc : S.η₀ ∈ Set.Ioc (0 : ℝ) 1 :=
  thm34Eta0_mem_Ioc S.ε_pos

/-- Key exponent comparison `2N + η₀ ≤ 2T' + ε` used in `c87:prop:W6-reduction` Step 1. -/
theorem two_mul_N_add_η₀_le : (2 * S.N : ℝ) + S.η₀ ≤ 2 * S.T' + S.ε := by
  linarith [S.N_le_T', S.η₀_le_ε]

theorem two_mul_T'_add_ε_pos : 0 < 2 * S.T' + S.ε := by
  linarith [S.T'_nonneg, S.ε_pos]

end Derived

/-! ### Translation to `z₀ = 0` and unitary coordinate change -/

/-- Translate a boundary point `z₀ ∈ bΩ` to `0 ∈ ℂⁿ`, producing a `thm34Setting n q` with
`Ω₀ = (z₀ + ·)⁻¹' Ω`, `U₀' = (z₀ + ·)⁻¹' U₀`, and `r₀ = shiftedDefining r z₀`
(used in Step 1 of `c87:thm:3.4`). -/
def translate {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hset : setting n q Ω U₀ z₀ r) (hDq : Catlin.C87.Dq r z₀ q < ⊤)
    {ε C₀ c₀ : ℝ} (hε : 0 < ε) (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) : thm34Setting n q where
  Ω := (fun z : Cn n => z₀ + z) ⁻¹' Ω
  U₀ := (fun z : Cn n => z₀ + z) ⁻¹' U₀
  r := shiftedDefining r z₀
  ε := ε
  C₀ := C₀
  c₀ := c₀
  hq_pos := hset.hq_pos
  hq_le := hset.hq_le
  zero_mem_U₀ := by simpa using hset.mem_nhd
  zero_mem_frontier := by
    change (0 : Cn n) ∈ frontier (⇑(Homeomorph.addLeft z₀) ⁻¹' Ω)
    rw [← (Homeomorph.addLeft z₀).preimage_frontier Ω]
    simpa using hset.mem_frontier
  isDefiningOn :=
    { isOpen := hset.isDefiningOn.isOpen.preimage (continuous_const.add continuous_id)
      smooth := hset.isDefiningOn.smooth.comp
        (contDiff_const.add contDiff_id).contDiffOn fun _ hz => hz
      dr_ne := fun z hz h0 => by
        have hdiff : DifferentiableAt ℝ r (z₀ + z) :=
          (hset.isDefiningOn.smooth.contDiffAt
            (hset.isDefiningOn.isOpen.mem_nhds hz)).differentiableAt (by simp)
        have hadd := ((ContinuousLinearMap.id ℝ (Cn n)).hasFDerivAt (x := z)).const_add z₀
        have hcomp := hdiff.hasFDerivAt.comp z hadd
        have hf : fderiv ℝ (shiftedDefining r z₀) z =
            (fderiv ℝ r (z₀ + z)).comp (ContinuousLinearMap.id ℝ (Cn n)) :=
          hcomp.fderiv
        rw [ContinuousLinearMap.comp_id] at hf
        exact hset.isDefiningOn.dr_ne (z₀ + z) hz (hf.symm.trans h0)
      mem_iff := fun z hz => hset.isDefiningOn.mem_iff (z₀ + z) hz }
  Dq_lt_top := by simpa [Catlin.C87.Dq_eq_Dq_shiftedDefining r z₀ q] using hDq
  ε_pos := hε
  one_le_C₀ := hC₀
  c₀_pos := hc₀

@[simp] theorem D_translate {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hset : setting n q Ω U₀ z₀ r) (hDq : Catlin.C87.Dq r z₀ q < ⊤)
    {ε C₀ c₀ : ℝ} (hε : 0 < ε) (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) :
    (translate hset hDq hε hC₀ hc₀).D = (Catlin.C87.Dq r z₀ q).toReal := by
  simp [thm34Setting.D, translate, ← Catlin.C87.Dq_eq_Dq_shiftedDefining]

@[simp] theorem T'_translate {Ω U₀ : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hset : setting n q Ω U₀ z₀ r) (hDq : Catlin.C87.Dq r z₀ q < ⊤)
    {ε C₀ c₀ : ℝ} (hε : 0 < ε) (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) :
    (translate hset hDq hε hC₀ hc₀).T' = thm34T' n q (Catlin.C87.Dq r z₀ q).toReal := by
  simp [thm34Setting.T', D_translate]

/-- Transport `S : thm34Setting n q` along a complex unitary map `U : ℂⁿ ≃ₗᵢ[ℂ] ℂⁿ`, replacing
`Ω, U₀, r` by `U '' Ω, U '' U₀, r ∘ U⁻¹` (used in `c87:prop:W6-reduction`(B) Step 5). -/
noncomputable def mapLinearIsometryEquiv (S : thm34Setting n q) (U : Cn n ≃ₗᵢ[ℂ] Cn n)
    (hDq' : Catlin.C87.Dq (S.r ∘ U.symm) 0 q < ⊤) : thm34Setting n q where
  Ω := U '' S.Ω
  U₀ := U '' S.U₀
  r := S.r ∘ U.symm
  ε := S.ε
  C₀ := S.C₀
  c₀ := S.c₀
  hq_pos := S.hq_pos
  hq_le := S.hq_le
  zero_mem_U₀ := ⟨0, S.zero_mem_U₀, map_zero U⟩
  zero_mem_frontier := by
    change (0 : Cn n) ∈ frontier (⇑U.toHomeomorph '' S.Ω)
    rw [← U.toHomeomorph.image_frontier S.Ω]
    exact ⟨0, S.zero_mem_frontier, map_zero U⟩
  isDefiningOn :=
    { isOpen := U.toHomeomorph.isOpenMap S.U₀ S.isOpen_U₀
      smooth := by
        have hlin : ContDiff ℝ ∞ (fun w : Cn n => U.symm w) :=
          (U.symm.toContinuousLinearEquiv.restrictScalars ℝ).toContinuousLinearMap.contDiff
        refine S.smooth_r.comp hlin.contDiffOn ?_
        rintro _ ⟨z, hz, rfl⟩
        simpa using hz
      dr_ne := by
        rintro _ ⟨z, hz, rfl⟩ h0
        have hdiff : DifferentiableAt ℝ S.r z :=
          (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds hz)).differentiableAt (by simp)
        let L : Cn n ≃L[ℝ] Cn n := U.symm.toContinuousLinearEquiv.restrictScalars ℝ
        have hdiff' : DifferentiableAt ℝ S.r (L (U z)) := by
          change DifferentiableAt ℝ S.r (U.symm (U z))
          rw [U.symm_apply_apply]
          exact hdiff
        have hcomp := hdiff'.hasFDerivAt.comp (U z) L.toContinuousLinearMap.hasFDerivAt
        have hf : fderiv ℝ (S.r ∘ U.symm) (U z) =
            (fderiv ℝ S.r (U.symm (U z))).comp L.toContinuousLinearMap :=
          hcomp.fderiv
        rw [U.symm_apply_apply] at hf
        have heq : (fderiv ℝ S.r z).comp L.toContinuousLinearMap = 0 :=
          hf.symm.trans h0
        apply S.isDefiningOn.dr_ne z hz
        ext v
        have hv := congrArg (fun f : Cn n →L[ℝ] ℝ => f (U v)) heq
        simpa [L] using hv
      mem_iff := by
        rintro _ ⟨z, hz, rfl⟩
        constructor
        · rintro ⟨w, hwΩ, hw_eq⟩
          have hwz : w = z := U.injective hw_eq
          subst hwz
          simpa using (S.isDefiningOn.mem_iff w hz).mp hwΩ
        · intro hr
          rw [Function.comp_apply, U.symm_apply_apply] at hr
          exact ⟨z, (S.isDefiningOn.mem_iff z hz).mpr hr, rfl⟩ }
  Dq_lt_top := hDq'
  ε_pos := S.ε_pos
  one_le_C₀ := S.one_le_C₀
  c₀_pos := S.c₀_pos

end thm34Setting

end Catlin.C87.W6
