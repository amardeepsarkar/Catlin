import Catlin.C87.W6a.AdmissibleExist
import Catlin.C87.W6a.ChartMin
import Catlin.C87.W6a.GenericValue
import Catlin.C87.W6a.GoodSetGeneric
import Catlin.C87.W6a.IdealType
import Catlin.C87.W6a.Invariance
import Catlin.C87.W6a.OrdProps
import Catlin.C87.W6a.Prop31
import Catlin.C87.W6a.Reparam
import Catlin.C87.W6d.Thm37Setting
import Catlin.Cited.AnalyticZeroSets
import Catlin.Cited.Grassmannian

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open Catlin Catlin.Standard.Calculus.Grassmannian

namespace Catlin.C87.W6

section BranchIdealHelpers

/-! ### Holomorphic germ representative algebra -/

private theorem holoGerm_repFn_add {n : ℕ} (f₁ f₂ : HoloGerm n) :
    (f₁ + f₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => f₁.repFn z + f₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (f₁ + f₂).coe_repFn]
  change f₁.1 + f₂.1 = (↑(fun z => f₁.repFn z + f₂.repFn z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
  rw [← f₁.coe_repFn, ← f₂.coe_repFn]
  rfl

private theorem holoGerm_repFn_mul {n : ℕ} (f₁ f₂ : HoloGerm n) :
    (f₁ * f₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => f₁.repFn z * f₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (f₁ * f₂).coe_repFn]
  change f₁.1 * f₂.1 = (↑(fun z => f₁.repFn z * f₂.repFn z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
  rw [← f₁.coe_repFn, ← f₂.coe_repFn]
  rfl

private theorem holoGerm_repFn_zero {n : ℕ} :
    (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] (0 : Cn n → ℂ) := by
  rw [← Filter.Germ.coe_eq, (0 : HoloGerm n).coe_repFn]
  rfl

private theorem holoGerm_repFn_smul {n : ℕ} (c : ℂ) (g : HoloGerm n) :
    (c • g).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => c * g.repFn z := by
  rw [← Filter.Germ.coe_eq, (c • g).coe_repFn]
  have hsmul : c • g = HoloGerm.constRingHom n c * g := Algebra.smul_def c g
  rw [hsmul]
  change (HoloGerm.constRingHom n c).1 * g.1 =
    (↑(fun z => c * g.repFn z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
  rw [← g.coe_repFn]
  rfl

private theorem holoGerm_repFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → HoloGerm n) :
    (∑ i ∈ s, F i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ i ∈ s, (F i).repFn z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact holoGerm_repFn_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine (holoGerm_repFn_add (F i) (∑ j ∈ s, F j)).trans ?_
    exact ih.mono fun z hz => by dsimp only; rw [hz]

private theorem mem_ideal_span_range_iff {n M : ℕ} {g : Fin M → HoloGerm n}
    {f : HoloGerm n} :
    f ∈ Ideal.span (Set.range g) ↔ ∃ b : Fin M → HoloGerm n, f = ∑ l : Fin M, b l * g l := by
  constructor
  · intro hf
    change f ∈ Submodule.span (HoloGerm n) (Set.range g) at hf
    rw [Submodule.mem_span_range_iff_exists_fun] at hf
    obtain ⟨b, rfl⟩ := hf
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    refine Ideal.sum_mem _ fun l _ => ?_
    exact Ideal.mul_mem_left _ (b l) (Ideal.subset_span (Set.mem_range_self l))

private theorem sum_smul_mem_ideal_span_range {n M : ℕ} (g : Fin M → HoloGerm n) (lam : Cn M) :
    (∑ l : Fin M, lam l • g l) ∈ Ideal.span (Set.range g) := by
  rw [mem_ideal_span_range_iff]
  refine ⟨fun l => HoloGerm.constRingHom n (lam l), ?_⟩
  refine Finset.sum_congr rfl fun l _ => ?_
  exact Algebra.smul_def (lam l) (g l)

/-! ### Holomorphic curve pullbacks and vanishing orders -/

private theorem smoothNear_comp_holo_curve {n : ℕ} {f : Cn n → ℂ} (hf : SmoothNear f 0)
    {γ : ℂ → Cn n} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hγ : DifferentiableOn ℂ γ U) (hγ0 : γ 0 = 0) :
    SmoothNear (f ∘ γ) 0 := by
  obtain ⟨V, hVo, h0V, hfV⟩ := hf
  have hγs : ContDiffOn ℝ ∞ γ U := (hγ.contDiffOn hU).restrict_scalars ℝ
  refine ⟨U ∩ γ ⁻¹' V, hγs.continuousOn.isOpen_inter_preimage hU hVo,
    ⟨h0, show γ 0 ∈ V by rw [hγ0]; exact h0V⟩, ?_⟩
  exact hfV.comp (hγs.mono Set.inter_subset_left) fun _ hx => hx.2

private theorem differentiableOn_holoGerm_comp_curve {n : ℕ} (f : HoloGerm n)
    {γ : ℂ → Cn n} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hγ : DifferentiableOn ℂ γ U) (hγ0 : γ 0 = 0) :
    ∃ W : Set ℂ, IsOpen W ∧ (0 : ℂ) ∈ W ∧ DifferentiableOn ℂ (f.repFn ∘ γ) W := by
  have hcont : ContinuousOn γ U := hγ.continuousOn
  refine ⟨U ∩ γ ⁻¹' f.repDom, hcont.isOpen_inter_preimage hU f.isOpen_repDom,
    ⟨h0, by simpa [hγ0] using f.zero_mem_repDom⟩, ?_⟩
  exact f.differentiableOn_repFn.comp (hγ.mono Set.inter_subset_left) fun _ hx => hx.2

private theorem iInf_ord_le_ord_comp_curve {n M : ℕ} {I : Ideal (HoloGerm n)}
    {g : Fin M → HoloGerm n} (hI : I = Ideal.span (Set.range g))
    {f : HoloGerm n} (hf : f ∈ I)
    {γ : ℂ → Cn n} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hγ : DifferentiableOn ℂ γ U) (hγ0 : γ 0 = 0) :
    (⨅ l : Fin M, ord ((g l).repFn ∘ γ)) ≤ ord (f.repFn ∘ γ) := by
  rw [hI, mem_ideal_span_range_iff] at hf
  obtain ⟨b, rfl⟩ := hf
  have hsum_ev : (∑ l : Fin M, b l * g l).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => ∑ l : Fin M, (b l).repFn z * (g l).repFn z := by
    refine (holoGerm_repFn_sum Finset.univ (fun l => b l * g l)).trans ?_
    have hmul_all : ∀ l : Fin M, ∀ᶠ z in 𝓝 (0 : Cn n),
        (b l * g l).repFn z = (b l).repFn z * (g l).repFn z :=
      fun l => holoGerm_repFn_mul (b l) (g l)
    refine (Filter.eventually_all.mpr hmul_all).mono fun z hz => ?_
    exact Finset.sum_congr rfl fun l _ => hz l
  have hcont : ContinuousAt γ 0 := hγ.continuousOn.continuousAt (hU.mem_nhds h0)
  have htend : Filter.Tendsto γ (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) := hγ0 ▸ hcont.tendsto
  have hcomp_ev : (∑ l : Fin M, b l * g l).repFn ∘ γ =ᶠ[𝓝 (0 : ℂ)]
      fun ζ => ∑ l : Fin M, (b l).repFn (γ ζ) * (g l).repFn (γ ζ) :=
    htend.eventually hsum_ev
  rw [ord_congr_complex hcomp_ev]
  let μ : ℕ∞ := ⨅ l : Fin M, ord ((g l).repFn ∘ γ)
  have hterm : ∀ l : Fin M,
      SmoothNear (fun ζ => (b l).repFn (γ ζ) * (g l).repFn (γ ζ)) 0 ∧
      μ ≤ ord (fun ζ => (b l).repFn (γ ζ) * (g l).repFn (γ ζ)) := by
    intro l
    have hb_sm : SmoothNear ((b l).repFn ∘ γ) 0 :=
      smoothNear_comp_holo_curve (b l).smoothNear_repFn hU h0 hγ hγ0
    have hg_sm : SmoothNear ((g l).repFn ∘ γ) 0 :=
      smoothNear_comp_holo_curve (g l).smoothNear_repFn hU h0 hγ hγ0
    refine ⟨?_, ?_⟩
    · obtain ⟨W₁, hW₁o, h0₁, hbW⟩ := hb_sm
      obtain ⟨W₂, hW₂o, h0₂, hgW⟩ := hg_sm
      exact ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨h0₁, h0₂⟩,
        (hbW.mono Set.inter_subset_left).mul (hgW.mono Set.inter_subset_right)⟩
    · refine le_trans (iInf_le (fun l' : Fin M => ord ((g l').repFn ∘ γ)) l) ?_
      exact (ordProps.2.2.2.1 hg_sm hb_sm).1
  have hfin : ∀ s : Finset (Fin M),
      SmoothNear (fun ζ => ∑ l ∈ s, (b l).repFn (γ ζ) * (g l).repFn (γ ζ)) 0 ∧
      μ ≤ ord (fun ζ => ∑ l ∈ s, (b l).repFn (γ ζ) * (g l).repFn (γ ζ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ 0, contDiffOn_const⟩, ?_⟩
      change μ ≤ ordScalar (0 : ℂ → ℂ)
      rw [ordScalar_zero]
      exact le_top
    | insert l s hl ih =>
      have heq : (fun ζ => ∑ x ∈ insert l s, (b x).repFn (γ ζ) * (g x).repFn (γ ζ)) =
          fun ζ => ((b l).repFn (γ ζ) * (g l).repFn (γ ζ)) +
            (∑ x ∈ s, (b x).repFn (γ ζ) * (g x).repFn (γ ζ)) := by
        funext ζ
        exact Finset.sum_insert hl
      rw [heq]
      obtain ⟨hl_sm, hl_le⟩ := hterm l
      obtain ⟨hs_sm, hs_le⟩ := ih
      refine ⟨?_, ?_⟩
      · obtain ⟨W₁, hW₁o, h0₁, h1⟩ := hl_sm
        obtain ⟨W₂, hW₂o, h0₂, h2⟩ := hs_sm
        exact ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨h0₁, h0₂⟩,
          (h1.mono Set.inter_subset_left).add (h2.mono Set.inter_subset_right)⟩
      · exact le_trans (le_min hl_le hs_le) (ordProps.2.2.1 hl_sm hs_sm)
  exact (hfin Finset.univ).2

/-! ### Linear avoidance and branchwise order attainment -/

private theorem exists_lin_combo_ne_zero {ι : Type*} {M : ℕ} (s : Finset ι)
    (c : ι → Fin M → ℂ) (hc : ∀ j ∈ s, ∃ l : Fin M, c j l ≠ 0) :
    ∃ lam : Cn M, ∀ j ∈ s, (∑ l : Fin M, lam l * c j l) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ hmem => False.elim (Finset.notMem_empty _ hmem)⟩
  | insert j s hj ih =>
    have hc_s : ∀ i ∈ s, ∃ l : Fin M, c i l ≠ 0 :=
      fun i hi => hc i (Finset.mem_insert_of_mem hi)
    obtain ⟨lam₀, hlam₀⟩ := ih hc_s
    obtain ⟨l₀, hl₀⟩ := hc j (Finset.mem_insert_self j s)
    let v₀ : Cn M := Cn.e l₀
    let L : ι → Cn M → ℂ := fun i v => ∑ l : Fin M, v l * c i l
    have hLv₀ : L j v₀ ≠ 0 := by
      have hv₀ : ∀ l : Fin M, (v₀ l : ℂ) = if l = l₀ then 1 else 0 := by
        intro l
        simp [v₀]
      have hsum : L j v₀ = c j l₀ := by
        dsimp [L]
        rw [Finset.sum_eq_single l₀]
        · simp [hv₀ l₀]
        · intro l _ hl
          simp [hv₀ l, hl]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum]
      exact hl₀
    let bad : ι → Finset ℂ := fun i =>
      if L i v₀ = 0 then ∅ else {-(L i lam₀ / L i v₀)}
    let B : Finset ℂ := (insert j s).biUnion bad
    obtain ⟨t, htB⟩ := Infinite.exists_notMem_finset B
    let lam : Cn M := lam₀ + t • v₀
    refine ⟨lam, fun i hi => ?_⟩
    have hti : t ∉ bad i := fun hmem => htB (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
    have hL_eq : L i lam = L i lam₀ + t * L i v₀ := by
      dsimp [L, lam]
      calc ∑ l : Fin M, (lam₀ l + t * v₀ l) * c i l
          = ∑ l : Fin M, (lam₀ l * c i l + t * (v₀ l * c i l)) := by
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = (∑ l : Fin M, lam₀ l * c i l) + ∑ l : Fin M, t * (v₀ l * c i l) :=
            Finset.sum_add_distrib
        _ = L i lam₀ + t * L i v₀ := by
            rw [← Finset.mul_sum]
    change L i lam ≠ 0
    rw [hL_eq]
    by_cases hLiv₀ : L i v₀ = 0
    · have hi_s : i ∈ s := by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact False.elim (hLv₀ hLiv₀)
        · exact his
      rw [hLiv₀, mul_zero, add_zero]
      exact hlam₀ i hi_s
    · have ht_ne : t ≠ -(L i lam₀ / L i v₀) := by
        intro heq
        apply hti
        simp [bad, hLiv₀, heq]
      intro hzero
      apply ht_ne
      have hmul : t * L i v₀ = -L i lam₀ := eq_neg_of_add_eq_zero_right hzero
      rw [← neg_div]
      exact eq_div_of_mul_eq hLiv₀ hmul

private theorem iterate_deriv_eventuallyEq {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) :
    ∀ u : ℕ, deriv^[u] f =ᶠ[𝓝 x₀] deriv^[u] g
  | 0 => h
  | u + 1 => by
    simp only [Function.iterate_succ_apply']
    exact (iterate_deriv_eventuallyEq h u).deriv

private theorem iterate_deriv_linear_comb_on {M : ℕ} (lam : Cn M) (h : Fin M → ℂ → ℂ)
    {W : Set ℂ} (hW : IsOpen W)
    (hh : ∀ l : Fin M, DifferentiableOn ℂ (h l) W) :
    ∀ u : ℕ,
      Set.EqOn (deriv^[u] (fun ζ => ∑ l : Fin M, lam l * h l ζ))
        (fun ζ => ∑ l : Fin M, lam l * deriv^[u] (h l) ζ) W ∧
      ∀ l : Fin M, DifferentiableOn ℂ (deriv^[u] (h l)) W
  | 0 => ⟨fun _ _ => rfl, hh⟩
  | u + 1 => by
    obtain ⟨ih_eq, ih_diff⟩ := iterate_deriv_linear_comb_on lam h hW hh u
    have hdiff_succ : ∀ l : Fin M, DifferentiableOn ℂ (deriv^[u + 1] (h l)) W := by
      intro l
      have h' : DifferentiableOn ℂ (deriv (deriv^[u] (h l))) W :=
        ((ih_diff l).analyticOnNhd hW).deriv.differentiableOn
      simpa [Function.iterate_succ_apply'] using h'
    refine ⟨fun ζ hζ => ?_, hdiff_succ⟩
    have hev : deriv^[u] (fun w => ∑ l : Fin M, lam l * h l w) =ᶠ[𝓝 ζ]
        fun w => ∑ l : Fin M, lam l * deriv^[u] (h l) w :=
      Filter.eventually_of_mem (hW.mem_nhds hζ) fun w hw => ih_eq hw
    rw [Function.iterate_succ_apply', hev.deriv_eq]
    have hd : HasDerivAt (fun w => ∑ l : Fin M, lam l * deriv^[u] (h l) w)
        (∑ l : Fin M, lam l * deriv (deriv^[u] (h l)) ζ) ζ := by
      refine HasDerivAt.fun_sum fun l _ => ?_
      exact ((ih_diff l).differentiableAt (hW.mem_nhds hζ)).hasDerivAt.const_mul (lam l)
    rw [hd.deriv]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Function.iterate_succ_apply']

private theorem exists_lam_ord_eq_iInf {n M P : ℕ} (g : Fin M → HoloGerm n)
    (γ : Fin P → ℂ → Cn n) (U : Fin P → Set ℂ)
    (hU : ∀ j : Fin P, IsOpen (U j)) (h0 : ∀ j : Fin P, (0 : ℂ) ∈ U j)
    (hγ : ∀ j : Fin P, DifferentiableOn ℂ (γ j) (U j)) (hγ0 : ∀ j : Fin P, γ j 0 = 0) :
    ∃ lam : Cn M, ∀ j : Fin P,
      ord (fun ζ : ℂ => (∑ l : Fin M, lam l • g l).repFn (γ j ζ)) =
        ⨅ l : Fin M, ord ((g l).repFn ∘ γ j) := by
  classical
  let μ : Fin P → ℕ∞ := fun j => ⨅ l : Fin M, ord ((g l).repFn ∘ γ j)
  let s : Finset (Fin P) := Finset.univ.filter fun j => μ j ≠ ⊤
  have hholo : ∀ j : Fin P, ∃ W : Set ℂ, IsOpen W ∧ (0 : ℂ) ∈ W ∧
      ∀ l : Fin M, DifferentiableOn ℂ ((g l).repFn ∘ γ j) W := by
    intro j
    choose W_l hW_l using fun l : Fin M =>
      differentiableOn_holoGerm_comp_curve (g l) (hU j) (h0 j) (hγ j) (hγ0 j)
    refine ⟨⋂ l : Fin M, W_l l, isOpen_iInter_of_finite fun l => (hW_l l).1,
      Set.mem_iInter.mpr fun l => (hW_l l).2.1, fun l => ?_⟩
    exact (hW_l l).2.2.mono (Set.iInter_subset _ l)
  let c : Fin P → Fin M → ℂ := fun j l =>
    deriv^[(μ j).toNat] ((g l).repFn ∘ γ j) 0
  have hc : ∀ j ∈ s, ∃ l : Fin M, c j l ≠ 0 := by
    intro j hj
    have hμ_ne : μ j ≠ ⊤ := (Finset.mem_filter.mp hj).2
    let m : ℕ := (μ j).toNat
    have hm : (m : ℕ∞) = μ j := ENat.natCast_toNat hμ_ne
    have hex_l : ∃ l : Fin M, ord ((g l).repFn ∘ γ j) = (m : ℕ∞) := by
      by_contra hall
      push Not at hall
      have hsucc : ((m + 1 : ℕ) : ℕ∞) ≤ μ j := by
        refine le_iInf fun l => ?_
        have hle : μ j ≤ ord ((g l).repFn ∘ γ j) := iInf_le _ l
        have hne : ord ((g l).repFn ∘ γ j) ≠ (m : ℕ∞) := hall l
        have hlt : (m : ℕ∞) < ord ((g l).repFn ∘ γ j) :=
          lt_of_le_of_ne (hm.symm ▸ hle) hne.symm
        cases hord : ord ((g l).repFn ∘ γ j) with
        | top => simp
        | coe d =>
          rw [hord] at hlt
          have hlt' : m < d := by exact_mod_cast hlt
          exact_mod_cast Nat.succ_le_of_lt hlt'
      rw [← hm] at hsucc
      have : m + 1 ≤ m := by exact_mod_cast hsucc
      omega
    obtain ⟨l₀, hl₀⟩ := hex_l
    obtain ⟨W, hWo, h0W, hW_diff⟩ := hholo j
    have hord_eq := ord_of_differentiableOn_complex hWo h0W (hW_diff l₀)
    rw [hl₀] at hord_eq
    have hm_mem : (m : ℕ∞) ∈
        {k : ℕ∞ | ∃ u : ℕ, deriv^[u] ((g l₀).repFn ∘ γ j) 0 ≠ 0 ∧ k = (u : ℕ∞)} := by
      have hne_set : {k : ℕ∞ | ∃ u : ℕ,
          deriv^[u] ((g l₀).repFn ∘ γ j) 0 ≠ 0 ∧ k = (u : ℕ∞)}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, sInf_empty] at hord_eq
        exact ENat.natCast_ne_top m hord_eq
      rw [hord_eq]
      exact csInf_mem hne_set
    obtain ⟨u, hu_ne, hu_eq⟩ := hm_mem
    have hum : u = m := by exact_mod_cast hu_eq.symm
    exact ⟨l₀, by simpa [c, m, ← hum] using hu_ne⟩
  obtain ⟨lam, hlam⟩ := exists_lin_combo_ne_zero s c hc
  refine ⟨lam, fun j => ?_⟩
  let f_lam : HoloGerm n := ∑ l : Fin M, lam l • g l
  have hf_mem : f_lam ∈ Ideal.span (Set.range g) := sum_smul_mem_ideal_span_range g lam
  have hge : μ j ≤ ord (fun ζ : ℂ => f_lam.repFn (γ j ζ)) :=
    iInf_ord_le_ord_comp_curve (I := Ideal.span (Set.range g)) rfl hf_mem
      (hU j) (h0 j) (hγ j) (hγ0 j)
  by_cases hj : j ∈ s
  · have hμ_ne : μ j ≠ ⊤ := (Finset.mem_filter.mp hj).2
    let m : ℕ := (μ j).toNat
    have hm : (m : ℕ∞) = μ j := ENat.natCast_toNat hμ_ne
    obtain ⟨W, hWo, h0W, hW_diff⟩ := hholo j
    obtain ⟨Wf, hWfo, h0Wf, hf_diff⟩ :=
      differentiableOn_holoGerm_comp_curve f_lam (hU j) (h0 j) (hγ j) (hγ0 j)
    have hf_ev : f_lam.repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ l : Fin M, lam l * (g l).repFn z := by
      refine (holoGerm_repFn_sum Finset.univ (fun l => lam l • g l)).trans ?_
      have hsm : ∀ l : Fin M, ∀ᶠ z in 𝓝 (0 : Cn n),
          (lam l • g l).repFn z = lam l * (g l).repFn z :=
        fun l => holoGerm_repFn_smul (lam l) (g l)
      refine (Filter.eventually_all.mpr hsm).mono fun z hz => ?_
      exact Finset.sum_congr rfl fun l _ => hz l
    have hcont : ContinuousAt (γ j) 0 := (hγ j).continuousOn.continuousAt ((hU j).mem_nhds (h0 j))
    have htend : Filter.Tendsto (γ j) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) := (hγ0 j) ▸ hcont.tendsto
    have hcomp_ev : (fun ζ : ℂ => f_lam.repFn (γ j ζ)) =ᶠ[𝓝 (0 : ℂ)]
        fun ζ => ∑ l : Fin M, lam l * ((g l).repFn ∘ γ j) ζ :=
      htend.eventually hf_ev
    have hderiv_eq : deriv^[m] (fun ζ : ℂ => f_lam.repFn (γ j ζ)) 0 =
        ∑ l : Fin M, lam l * c j l := by
      rw [(iterate_deriv_eventuallyEq hcomp_ev m).self_of_nhds]
      exact (iterate_deriv_linear_comb_on lam (fun l => (g l).repFn ∘ γ j) hWo hW_diff m).1 h0W
    have hderiv_ne : deriv^[m] (fun ζ : ℂ => f_lam.repFn (γ j ζ)) 0 ≠ 0 := by
      rw [hderiv_eq]
      exact hlam j hj
    have hle : ord (fun ζ : ℂ => f_lam.repFn (γ j ζ)) ≤ μ j := by
      change ord (f_lam.repFn ∘ γ j) ≤ μ j
      rw [ord_of_differentiableOn_complex hWfo h0Wf hf_diff, ← hm]
      exact sInf_le ⟨m, hderiv_ne, rfl⟩
    exact le_antisymm hle hge
  · have hμ_top : μ j = ⊤ := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    change ord (fun ζ : ℂ => f_lam.repFn (γ j ζ)) = μ j
    rw [hμ_top] at hge ⊢
    exact top_unique hge

/-! ### Grassmannian chart topology and `Gr.mapCLE` homeomorphism -/

private lemma coordSubspaceQ_finrank' {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Module.finrank ℂ (coordSubspaceQ n q) = n - (n + 1 - q) := by
  have hsub : coordSubspaceQ n q = (Gr.stdPlane (show q - 1 ≤ n by omega)).subspace := by
    ext z
    change (∀ k : Fin n, q - 1 ≤ k.val → z k = 0) ↔
      z ∈ Submodule.span ℂ (Set.range fun i : Fin (q - 1) => (Cn.e ⟨i.val, by omega⟩ : Cn n))
    constructor
    · intro hz
      have hsum : z = ∑ i : Fin (q - 1), z ⟨i.val, by omega⟩ • (Cn.e ⟨i.val, by omega⟩ : Cn n) := by
        apply Cn.ext
        intro k
        change z k = (EuclideanSpace.proj (𝕜 := ℂ) k)
          (∑ i : Fin (q - 1), z ⟨i.val, by omega⟩ • (Cn.e ⟨i.val, by omega⟩ : Cn n))
        rw [map_sum]
        by_cases hk : k.val < q - 1
        · rw [Finset.sum_eq_single ⟨k.val, hk⟩]
          · simp
          · intro b _ hb
            have hne : k ≠ (⟨b.val, by omega⟩ : Fin n) := fun heq =>
              hb (Fin.ext (by simpa using (congrArg Fin.val heq).symm))
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · have hz0 : z k = 0 := hz k (by omega)
          rw [hz0]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hlt : b.val < q - 1 := b.isLt
          have hne : k ≠ (⟨b.val, by omega⟩ : Fin n) := by
            intro heq
            have hval : k.val = b.val := by simpa using congrArg Fin.val heq
            omega
          simp [hne]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_induction ?_ ?_ ?_ ?_
      · rintro _ ⟨i, rfl⟩ k hk
        have hlt : i.val < q - 1 := i.isLt
        have hne : k ≠ ⟨i.val, by omega⟩ := by
          intro heq
          have hval : k.val = i.val := by simpa using congrArg Fin.val heq
          omega
        simp [hne]
      · intro _ _; rfl
      · intro x y _ _ hx hy k hk; simp [hx k hk, hy k hk]
      · intro c x _ hx k hk; simp [hx k hk]
  rw [hsub, (Gr.stdPlane (show q - 1 ≤ n by omega)).finrank_eq]
  omega

private lemma planeChart_comp_equiv {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    ∃ (Q : Gr (n - (n + 1 - q)) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace)
      (e : Cn (Nq n q) ≃L[ℂ] (P →L[ℂ] Q.subspace)),
      ∀ a : Cn (Nq n q),
        planeChart (n := n) (q := q) hq1 a =
          graphChart (show n + 1 - q ≤ n by omega) Q P hPQ (e a) := by
  let m : ℕ := n + 1 - q
  have hm : m ≤ n := by omega
  let Q : Gr (n - m) n := ⟨coordSubspaceQ n q, coordSubspaceQ_finrank' hq1 hqn⟩
  let P : Submodule ℂ (Cn n) := planeSubspace (n := n) (q := q) 0
  have hdisj : Disjoint P Q.subspace :=
    disjoint_iff.mpr (planeSubspace_inf_coordSubspaceQ hq1 hqn 0)
  have hcodisj : Codisjoint P Q.subspace := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q.subspace
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_planeSubspace hq1 hqn 0, Q.finrank_eq] at hsum
    have hcn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
    rw [hsum, hcn]
    omega
  have hPQ : IsCompl P Q.subspace := ⟨hdisj, hcodisj⟩
  let φ_app : Cn (Nq n q) → P → Q.subspace := fun a p =>
    ⟨Cn.mk fun k : Fin n =>
        if hk : k.val < q - 1 then
          ∑ j : Fin (n + 1 - q), planeCoeff a ⟨k.val, hk⟩ j * (p : Cn n) ⟨q - 1 + j.val, by omega⟩
        else 0,
      by
        intro k hk
        have hlt : ¬ k.val < q - 1 := by omega
        simp [hlt]⟩
  let φ : Cn (Nq n q) →ₗ[ℂ] (P →L[ℂ] Q.subspace) :=
    { toFun := fun a =>
        LinearMap.toContinuousLinearMap
          { toFun := φ_app a
            map_add' := fun p₁ p₂ => by
              ext k
              change (φ_app a (p₁ + p₂) : Cn n) k = (φ_app a p₁ : Cn n) k + (φ_app a p₂ : Cn n) k
              dsimp [φ_app]
              split_ifs with hk
              · simp [mul_add, Finset.sum_add_distrib]
              · simp
            map_smul' := fun c p => by
              ext k
              change (φ_app a (c • p) : Cn n) k = c * (φ_app a p : Cn n) k
              dsimp [φ_app]
              split_ifs with hk
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
              · simp }
      map_add' := fun a₁ a₂ => by
        ext p k
        change (φ_app (a₁ + a₂) p : Cn n) k = (φ_app a₁ p : Cn n) k + (φ_app a₂ p : Cn n) k
        dsimp [φ_app]
        split_ifs with hk
        · simp [planeCoeff, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
        · simp
      map_smul' := fun c a => by
        ext p k
        change (φ_app (c • a) p : Cn n) k = c * (φ_app a p : Cn n) k
        dsimp [φ_app]
        split_ifs with hk
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [planeCoeff, PiLp.smul_apply, smul_eq_mul]
          ring
        · simp }
  have hP_zero : ∀ p : P, ∀ k : Fin n, k.val < q - 1 → (p : Cn n) k = 0 := by
    intro p k hk
    have hmem := (mem_planeSubspace_iff hq1 hqn 0 (p : Cn n)).mp p.2 ⟨k.val, hk⟩
    simpa [planeCoeff] using hmem
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply Cn.ext
    intro idx
    let ij := finProdFinEquiv.symm idx
    have hidx : finProdFinEquiv ij = idx := finProdFinEquiv.apply_symm_apply idx
    let v : Cn n := planeEmbed (n := n) (q := q) (0 : Cn (Nq n q)) (Cn.e ij.2)
    have hvP : v ∈ P := by
      have hps : P = LinearMap.range (planeEmbed (n := n) (q := q) 0) := by
        simp [P, planeSubspace, hq1, hqn]
      rw [hps]
      exact LinearMap.mem_range_self _ _
    have hφ0 := congrArg (fun T : P →L[ℂ] Q.subspace => (T ⟨v, hvP⟩ : Cn n) ⟨ij.1.val, by omega⟩) ha
    have hv_coord : ∀ j : Fin (n + 1 - q),
        v ⟨q - 1 + j.val, by omega⟩ = if j = ij.2 then 1 else 0 := by
      intro j
      have hlt : ¬ (q - 1 + j.val < q - 1) := by omega
      have hsub : q - 1 + j.val - (q - 1) = j.val := by omega
      simp only [v, planeEmbed, LinearMap.coe_mk, AddHom.coe_mk, hqn, ↓reduceDIte, Cn.mk_apply,
        hlt, hsub]
      have hfin : (⟨j.val, by omega⟩ : Fin (n + 1 - q)) = j := Fin.ext rfl
      rw [hfin, Cn.e_apply]
    have hval : (φ a ⟨v, hvP⟩ : Cn n) ⟨ij.1.val, by omega⟩ = planeCoeff a ij.1 ij.2 := by
      have hi_lt : ij.1.val < q - 1 := ij.1.isLt
      change (φ_app a ⟨v, hvP⟩ : Cn n) ⟨ij.1.val, by omega⟩ = _
      simp only [φ_app, hi_lt, ↓reduceDIte]
      rw [Finset.sum_eq_single ij.2]
      · simp [hv_coord ij.2]
      · intro j _ hj
        simp [hv_coord j, hj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ _))
    rw [hval] at hφ0
    simpa [planeCoeff, hidx] using hφ0
  have hfin_eq : Module.finrank ℂ (Cn (Nq n q)) = Module.finrank ℂ (P →L[ℂ] Q.subspace) := by
    rw [finrank_hom hm Q hPQ]
    have hcn : Module.finrank ℂ (Cn (Nq n q)) = Nq n q := by simp [Cn]
    have hQ : n - m = q - 1 := by dsimp [m]; omega
    rw [hcn, hQ, Nq]
    exact mul_comm (q - 1) m
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
  let e : Cn (Nq n q) ≃L[ℂ] (P →L[ℂ] Q.subspace) :=
    (LinearEquiv.ofBijective φ hbij).toContinuousLinearEquiv
  refine ⟨Q, P, hPQ, e, fun a => ?_⟩
  apply Gr.ext
  rw [coe_planeChart_of_le hq1 hqn]
  ext z
  rw [mem_planeSubspace_iff hq1 hqn, mem_graphChart_iff hm Q P hPQ (e a)]
  constructor
  · intro hz
    let p_vec : Cn n := Cn.mk fun k : Fin n => if k.val < q - 1 then 0 else z k
    have hpP : p_vec ∈ P := by
      rw [mem_planeSubspace_iff hq1 hqn]
      intro i
      have hi : i.val < q - 1 := i.isLt
      simp [p_vec, hi, planeCoeff]
    refine ⟨⟨p_vec, hpP⟩, ?_⟩
    apply Cn.ext
    intro k
    change z k = p_vec k + (φ_app a ⟨p_vec, hpP⟩ : Cn n) k
    by_cases hk : k.val < q - 1
    · have hz_eq := hz ⟨k.val, hk⟩
      have hp0 : p_vec k = 0 := by simp [p_vec, hk]
      have hφ_k : (φ_app a ⟨p_vec, hpP⟩ : Cn n) k =
          ∑ j : Fin (n + 1 - q), planeCoeff a ⟨k.val, hk⟩ j * p_vec ⟨q - 1 + j.val, by omega⟩ := by
        simp [φ_app, hk]
      rw [hp0, zero_add, hφ_k, hz_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (q - 1 + j.val < q - 1) := by omega
      simp [p_vec, hnot]
    · simp [p_vec, φ_app, hk]
  · rintro ⟨p, rfl⟩ i
    have hi : i.val < q - 1 := i.isLt
    have hp_i : (p : Cn n) ⟨i.val, by omega⟩ = 0 := hP_zero p ⟨i.val, by omega⟩ hi
    have hsum_j : ∀ j : Fin (n + 1 - q),
        ((p : Cn n) + (e a p : Cn n)) ⟨q - 1 + j.val, by omega⟩ =
          (p : Cn n) ⟨q - 1 + j.val, by omega⟩ := by
      intro j
      have hnot : ¬ (q - 1 + j.val < q - 1) := by omega
      change (p : Cn n) ⟨q - 1 + j.val, by omega⟩ +
          (φ_app a p : Cn n) ⟨q - 1 + j.val, by omega⟩ = _
      simp [φ_app, hnot]
    change (p : Cn n) ⟨i.val, by omega⟩ + (φ_app a p : Cn n) ⟨i.val, by omega⟩ = _
    rw [hp_i, zero_add]
    simp only [φ_app, hi, ↓reduceDIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsum_j j]

private lemma isOpenEmbedding_planeChart {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Topology.IsOpenEmbedding (planeChart (n := n) (q := q) hq1) := by
  obtain ⟨Q, P, hPQ, e, he⟩ := planeChart_comp_equiv hq1 hqn
  have hfun : planeChart (n := n) (q := q) hq1 =
      graphChart (show n + 1 - q ≤ n by omega) Q P hPQ ∘ e.toHomeomorph := by
    funext a
    exact he a
  rw [hfun]
  exact (isOpenEmbedding_graphChart (show n + 1 - q ≤ n by omega) Q P hPQ).comp
    e.toHomeomorph.isOpenEmbedding

private lemma denseRange_planeChart {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Dense (Set.range (planeChart (n := n) (q := q) hq1)) := by
  obtain ⟨Q, P, hPQ, e, he⟩ := planeChart_comp_equiv hq1 hqn
  have hrange : Set.range (planeChart (n := n) (q := q) hq1) =
      Set.range (graphChart (show n + 1 - q ≤ n by omega) Q P hPQ) := by
    ext S
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, (he a).symm⟩
    · rintro ⟨A, rfl⟩
      exact ⟨e.symm A, by simp [he]⟩
  rw [hrange, range_graphChart (show n + 1 - q ≤ n by omega) Q P hPQ]
  exact dense_setOf_inf_eq_bot (show n + 1 - q ≤ n by omega) Q

private lemma continuous_grMapCLE {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    Continuous (Gr.mapCLE Λ : Gr m n → Gr m n) := by
  rw [continuous_iff_continuousAt]
  intro S₀
  obtain ⟨B, hB_inj, hB_range⟩ := exists_frame S₀
  let F : Gr m n → (Cn m →L[ℂ] Cn n) := fun S => S.toProj ∘L B
  have hF_cont : Continuous F := continuous_toProj.clm_comp continuous_const
  let V : Set (Gr m n) := {S | Function.Injective (F S)}
  have hVo : IsOpen V :=
    (isOpen_setOf_injective_clm (E := Cn m) (F := Cn n)).preimage hF_cont
  have hFS₀ : F S₀ = B := by
    apply ContinuousLinearMap.ext
    intro u
    have hBu : B u ∈ S₀.subspace := by
      rw [← hB_range]
      exact LinearMap.mem_range_self B.toLinearMap u
    change S₀.subspace.starProjection (B u) = B u
    exact Submodule.starProjection_eq_self_iff.mpr hBu
  have hS₀V : S₀ ∈ V := by
    change Function.Injective (F S₀)
    rw [hFS₀]
    exact hB_inj
  let G : Gr m n → (Cn m →L[ℂ] Cn n) := fun S => Λ.toContinuousLinearMap ∘L F S
  have hG_cont : Continuous G := continuous_const.clm_comp hF_cont
  have hG_inj : ∀ S ∈ V, Function.Injective (G S) := fun S hS => Λ.injective.comp hS
  have hG_range : ∀ S ∈ V,
      (Gr.mapCLE Λ S).subspace = LinearMap.range (G S).toLinearMap := by
    intro S hS
    have hF_range : LinearMap.range (F S).toLinearMap = S.subspace := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨u, rfl⟩
        exact Submodule.starProjection_apply_mem S.subspace (B u)
      · rw [LinearMap.finrank_range_of_inj hS, S.finrank_eq]
        simp [Cn]
    rw [Gr.subspace_mapCLE, ← hF_range]
    ext w
    simp only [G, Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨F S u, ⟨u, rfl⟩, rfl⟩
  have hon : ContinuousOn (Gr.mapCLE Λ) V :=
    continuousOn_gr_of_range hG_cont.continuousOn hG_inj hG_range
  exact hon.continuousAt (hVo.mem_nhds hS₀V)

private noncomputable def grHomeomorph' {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    Gr m n ≃ₜ Gr m n where
  toFun := Gr.mapCLE Λ
  invFun := Gr.mapCLE Λ.symm
  left_inv := Gr.mapCLE_symm_mapCLE Λ
  right_inv := Gr.mapCLE_mapCLE_symm Λ
  continuous_toFun := continuous_grMapCLE Λ
  continuous_invFun := continuous_grMapCLE Λ.symm

/-! ### Steps 1–2 and Steps 3–6 -/

/-- Steps 1–2 (`c87:aux:W6-branch-ideal` (a)): slice contact formula for an ideal along any
admissible plane `S`. -/
private theorem branchIdeal_part_a {n q : ℕ}
    {I : Ideal (HoloGerm n)} {M : ℕ} {g : Fin M → HoloGerm n}
    (hI : I = Ideal.span (Set.range g))
    {V : SetGerm0 n} :
    ∀ (S : Gr (n + 1 - q) n), admissiblePlane V S →
      ∀ {P : ℕ} (C_comp : Fin P → SetGerm0 n) (γ : Fin P → ℂ → Cn n),
        (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents = Set.range C_comp →
        (∀ j : Fin P, IsBranchParam (C_comp j) (γ j)) →
        idealSliceContact I V S =
          ⨆ j : Fin P,
            ((⨅ l : Fin M, ord ((g l).repFn ∘ γ j) : ℕ∞) : ℝ≥0∞) /
              ((ord (γ j) : ℕ∞) : ℝ≥0∞) := by
  intro S hadmS P C_comp γ hcomp hγ
  have hslice_eq : ∀ f : HoloGerm n,
      holoSliceContact f V S = ⨆ j : Fin P, branchContactRatio f.repFn (γ j) := by
    intro f
    change sliceContact f.repFn V S = _
    rw [sliceContact_of_admissible f.repFn hadmS, hcomp]
    have hrange :
        (⨆ C ∈ Set.range C_comp, componentContact f.repFn C) =
          ⨆ j : Fin P, componentContact f.repFn (C_comp j) := by
      apply le_antisymm
      · refine iSup₂_le fun C hC => ?_
        obtain ⟨j, rfl⟩ := hC
        exact le_iSup (fun j : Fin P => componentContact f.repFn (C_comp j)) j
      · refine iSup_le fun j => ?_
        exact le_iSup₂ (f := fun (C : SetGerm0 n) (_ : C ∈ Set.range C_comp) =>
            componentContact f.repFn C)
          (C_comp j) (Set.mem_range_self j)
    rw [hrange]
    refine iSup_congr fun j => ?_
    have hmem : C_comp j ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents := by
      rw [hcomp]
      exact Set.mem_range_self j
    have hirred : (C_comp j).IsIrreducibleAnalyticGerm := hmem.1
    have hdim : (C_comp j).dimWithBot = (1 : WithBot ℕ) := hadmS.2.2 _ hmem
    have hconst : ∀ γ' : ℂ → Cn n, IsBranchParam (C_comp j) γ' →
        branchContactRatio f.repFn γ' = branchContactRatio f.repFn (γ j) :=
      fun γ' hγ' => reparam hirred hdim hγ' (hγ j) f.smoothNear_repFn
    exact componentContact_eq_of_const (hγ j) hconst
  have step1 :
      ⨆ j : Fin P,
        ((⨅ l : Fin M, ord ((g l).repFn ∘ γ j) : ℕ∞) : ℝ≥0∞) /
          ((ord (γ j) : ℕ∞) : ℝ≥0∞) ≤
        idealSliceContact I V S := by
    refine le_iInf₂ fun f hf => ?_
    rw [hslice_eq f]
    refine iSup_mono fun j => ?_
    obtain ⟨δ, hδ, hdiff, h0, _, _⟩ := hγ j
    have hle := iInf_ord_le_ord_comp_curve hI hf (isOpen_disc δ) (zero_mem_disc.mpr hδ) hdiff h0
    exact ENNReal.div_le_div_right (ENat.toENNReal_mono hle) _
  have step2 :
      idealSliceContact I V S ≤
        ⨆ j : Fin P,
          ((⨅ l : Fin M, ord ((g l).repFn ∘ γ j) : ℕ∞) : ℝ≥0∞) /
            ((ord (γ j) : ℕ∞) : ℝ≥0∞) := by
    choose δ hδ hdiff h0 _ _ using hγ
    obtain ⟨lam, hlam⟩ := exists_lam_ord_eq_iInf g γ (fun j => disc (δ j))
      (fun j => isOpen_disc (δ j)) (fun j => zero_mem_disc.mpr (hδ j)) hdiff h0
    let f_lam : HoloGerm n := ∑ l : Fin M, lam l • g l
    have hf_mem : f_lam ∈ I := by
      rw [hI]
      exact sum_smul_mem_ideal_span_range g lam
    refine le_trans (iInf₂_le f_lam hf_mem) ?_
    rw [hslice_eq f_lam]
    refine iSup_mono fun j => ?_
    unfold branchContactRatio
    have hord_eq : ord (f_lam.repFn ∘ γ j) = ⨅ l : Fin M, ord ((g l).repFn ∘ γ j) := hlam j
    rw [hord_eq]
  exact le_antisymm step2 step1

/-- Generic simultaneous attainment of `chartBranchMin` on a Prop 3.1 chart across all
generators `g_0, ..., g_{M-1}`. -/
private theorem chart_generators_good_set {n q M : ℕ} {V : SetGerm0 n}
    (C : Prop31Chart n q V) (g : Fin M → HoloGerm n) :
    let Y : Fin M × Fin C.P → Set (Cn (Nq n q)) := fun p =>
      {a ∈ Metric.ball C.a₀ C.σ |
        chartBranchMin C (g p.1).repFn p.2 < ord (fun ζ : ℂ => (g p.1).repFn (C.γ p.2 (ζ, a)))}
    let O_all : Set (Cn (Nq n q)) := Metric.ball C.a₀ C.σ \ ⋃ p : Fin M × Fin C.P, Y p
    IsOpen O_all ∧ Metric.ball C.a₀ C.σ ⊆ closure O_all ∧
      ∀ a ∈ O_all, ∀ (l : Fin M) (k : Fin C.P),
        ord (fun ζ : ℂ => (g l).repFn (C.γ k (ζ, a))) = chartBranchMin C (g l).repFn k := by
  dsimp only
  let Y : Fin M × Fin C.P → Set (Cn (Nq n q)) := fun p =>
    {a ∈ Metric.ball C.a₀ C.σ |
      chartBranchMin C (g p.1).repFn p.2 < ord (fun ζ : ℂ => (g p.1).repFn (C.γ p.2 (ζ, a)))}
  have hY_prop : ∀ p : Fin M × Fin C.P,
      IsClosed ({x : Metric.ball C.a₀ C.σ | x.1 ∈ Y p} : Set (Metric.ball C.a₀ C.σ)) ∧
      IsNowhereDense ({x : Metric.ball C.a₀ C.σ | x.1 ∈ Y p} : Set (Metric.ball C.a₀ C.σ)) := by
    intro p
    have hcm := chartMin C (g p.1).smoothNear_repFn
    have hset : ({x : Metric.ball C.a₀ C.σ | x.1 ∈ Y p} : Set (Metric.ball C.a₀ C.σ)) =
        {x : Metric.ball C.a₀ C.σ |
          chartBranchMin C (g p.1).repFn p.2 <
            ord (fun ζ : ℂ => (g p.1).repFn (C.γ p.2 (ζ, x.1)))} := by
      ext ⟨a, ha⟩
      exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
    rw [hset]
    exact hcm.2.1 p.2
  have hOD := Catlin.Cited.analyticZeroSets_finite_union_compl_open_dense Metric.isOpen_ball Y
    (fun p => (hY_prop p).1) (fun p => (hY_prop p).2)
  refine ⟨hOD.1, hOD.2, fun a ha l k => ?_⟩
  have ha_ball : a ∈ Metric.ball C.a₀ C.σ := ha.1
  have hnot : ¬ (chartBranchMin C (g l).repFn k <
      ord (fun ζ : ℂ => (g l).repFn (C.γ k (ζ, a)))) := by
    intro hlt
    exact ha.2 (Set.mem_iUnion.mpr ⟨(l, k), ha_ball, hlt⟩)
  exact le_antisymm (not_lt.mp hnot) (chartBranchMin_le_ord C (g l).repFn k ha_ball)

/-- Steps 3–6 (`c87:aux:W6-branch-ideal` (b)–(d)) in admissible coordinates. -/
private theorem branchIdeal_of_admissible {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {I : Ideal (HoloGerm n)} {M : ℕ} {g : Fin M → HoloGerm n}
    (hI : I = Ideal.span (Set.range g))
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) (hadm : admissibleCoords q V) :
    (∀ C : Prop31Chart n q V,
      (∀ f ∈ I, ∀ k : Fin C.P, ∀ a ∈ Metric.ball C.a₀ C.σ,
        (⨅ l : Fin M, chartBranchMin C (g l).repFn k) ≤
          ord (fun ζ : ℂ => f.repFn (C.γ k (ζ, a)))) ∧
      idealVarietyContact q I V =
        ⨆ k : Fin C.P,
          ((⨅ l : Fin M, chartBranchMin C (g l).repFn k : ℕ∞) : ℝ≥0∞) /
            (C.e k : ℝ≥0∞)) ∧
    (∃ lam : Cn M,
      holoVarietyContact q (∑ l : Fin M, lam l • g l) V =
        idealVarietyContact q I V) ∧
    (∃ E : Set (Gr (n + 1 - q) n),
      IsOpen E ∧ Dense E ∧
      (∀ S ∈ E, admissiblePlane V S) ∧
      (∀ S ∈ E, idealSliceContact I V S = idealVarietyContact q I V)) := by
  have step3 : ∀ C : Prop31Chart n q V, ∀ f ∈ I, ∀ k : Fin C.P, ∀ a ∈ Metric.ball C.a₀ C.σ,
      (⨅ l : Fin M, chartBranchMin C (g l).repFn k) ≤
        ord (fun ζ : ℂ => f.repFn (C.γ k (ζ, a))) := by
    intro C f hf k a ha
    refine le_trans (iInf_mono fun l => chartBranchMin_le_ord C (g l).repFn k ha) ?_
    exact iInf_ord_le_ord_comp_curve hI hf (isOpen_disc (C.ϱ k)) (zero_mem_disc.mpr (C.hϱ k))
      (C.holo_γ_slice ha k) (C.γ_zero a ha k)
  have step4 : ∀ C : Prop31Chart n q V,
      ⨆ k : Fin C.P,
        ((⨅ l : Fin M, chartBranchMin C (g l).repFn k : ℕ∞) : ℝ≥0∞) /
          (C.e k : ℝ≥0∞) ≤
        idealVarietyContact q I V := by
    intro C
    refine le_iInf₂ fun f hf => ?_
    have hgen := (genericValue hq_pos hq_le hV f.smoothNear_repFn).2 hadm
    change _ ≤ varietyContact q f.repFn V
    rw [hgen.2 C]
    refine iSup_mono fun k => ?_
    refine ENNReal.div_le_div_right (ENat.toENNReal_mono ?_) _
    rw [chartBranchMin_eq_iInf_ord]
    exact le_iInf₂ fun a ha => step3 C f hf k a ha
  have hchart_eq_and_attain : ∀ C : Prop31Chart n q V,
      idealVarietyContact q I V =
        (⨆ k : Fin C.P,
          ((⨅ l : Fin M, chartBranchMin C (g l).repFn k : ℕ∞) : ℝ≥0∞) /
            (C.e k : ℝ≥0∞)) ∧
      ∃ lam : Cn M,
        holoVarietyContact q (∑ l : Fin M, lam l • g l) V =
          idealVarietyContact q I V := by
    intro C
    obtain ⟨_, hO_dense, hO_eq⟩ := chart_generators_good_set C g
    let O_all := Metric.ball C.a₀ C.σ \ ⋃ p : Fin M × Fin C.P,
      {a ∈ Metric.ball C.a₀ C.σ |
        chartBranchMin C (g p.1).repFn p.2 < ord (fun ζ : ℂ => (g p.1).repFn (C.γ p.2 (ζ, a)))}
    have ha₀_cl : C.a₀ ∈ closure O_all := hO_dense (Metric.mem_ball_self C.hσ)
    obtain ⟨a₁, _, ha₁_O⟩ :=
      mem_closure_iff.mp ha₀_cl (Metric.ball C.a₀ C.σ) Metric.isOpen_ball
        (Metric.mem_ball_self C.hσ)
    have ha₁ : a₁ ∈ Metric.ball C.a₀ C.σ := ha₁_O.1
    obtain ⟨lam, hlam⟩ := exists_lam_ord_eq_iInf g (fun k ζ => C.γ k (ζ, a₁))
      (fun k => disc (C.ϱ k)) (fun k => isOpen_disc (C.ϱ k))
      (fun k => zero_mem_disc.mpr (C.hϱ k))
      (fun k => C.holo_γ_slice ha₁ k) (fun k => C.γ_zero a₁ ha₁ k)
    let f_lam : HoloGerm n := ∑ l : Fin M, lam l • g l
    have hf_mem : f_lam ∈ I := by
      rw [hI]
      exact sum_smul_mem_ideal_span_range g lam
    have hcbm_eq : ∀ k : Fin C.P,
        chartBranchMin C f_lam.repFn k = ⨅ l : Fin M, chartBranchMin C (g l).repFn k := by
      intro k
      apply le_antisymm
      · refine le_trans (chartBranchMin_le_ord C f_lam.repFn k ha₁) ?_
        rw [hlam k]
        refine iInf_mono fun l => ?_
        exact le_of_eq (hO_eq a₁ ha₁_O l k)
      · rw [chartBranchMin_eq_iInf_ord]
        exact le_iInf₂ fun a ha => step3 C f_lam hf_mem k a ha
    have hvc_eq : holoVarietyContact q f_lam V =
        ⨆ k : Fin C.P,
          ((⨅ l : Fin M, chartBranchMin C (g l).repFn k : ℕ∞) : ℝ≥0∞) /
            (C.e k : ℝ≥0∞) := by
      have hgen := (genericValue hq_pos hq_le hV f_lam.smoothNear_repFn).2 hadm
      change varietyContact q f_lam.repFn V = _
      rw [hgen.2 C]
      refine iSup_congr fun k => ?_
      rw [hcbm_eq k]
    have hle_ideal : idealVarietyContact q I V ≤ holoVarietyContact q f_lam V :=
      iInf₂_le f_lam hf_mem
    have hideal_eq : idealVarietyContact q I V =
        ⨆ k : Fin C.P,
          ((⨅ l : Fin M, chartBranchMin C (g l).repFn k : ℕ∞) : ℝ≥0∞) /
            (C.e k : ℝ≥0∞) :=
      le_antisymm (hle_ideal.trans (le_of_eq hvc_eq)) (step4 C)
    exact ⟨hideal_eq, lam, hvc_eq.trans hideal_eq.symm⟩
  have hprop := prop31 hq_pos hq_le hV hadm
  obtain ⟨cd₀⟩ := hprop.1
  obtain ⟨P₀, hP₀_ne, hP₀_good, hA₀_open, hA₀_dense, hA₀_conn⟩ :=
    goodSetGeneric hq_pos hq_le hV hadm cd₀
  let A₀ : Set (Cn (Nq n q)) := {a | MvPolynomial.eval (fun k => a k) P₀ ≠ 0}
  obtain ⟨_, _, hcharts⟩ := hprop.2 cd₀ P₀ hP₀_ne hP₀_good hA₀_open hA₀_dense hA₀_conn
  have step5 :
      (∀ C : Prop31Chart n q V,
        idealVarietyContact q I V =
          ⨆ k : Fin C.P,
            ((⨅ l : Fin M, chartBranchMin C (g l).repFn k : ℕ∞) : ℝ≥0∞) /
              (C.e k : ℝ≥0∞)) ∧
      (∃ lam : Cn M,
        holoVarietyContact q (∑ l : Fin M, lam l • g l) V =
          idealVarietyContact q I V) := by
    obtain ⟨a₀, ha₀⟩ := hA₀_conn.nonempty
    obtain ⟨C₀, _⟩ := hcharts a₀ ha₀
    exact ⟨fun C => (hchart_eq_and_attain C).1, (hchart_eq_and_attain C₀).2⟩
  have step6 :
      ∃ E : Set (Gr (n + 1 - q) n),
        IsOpen E ∧ Dense E ∧
        (∀ S ∈ E, admissiblePlane V S) ∧
        (∀ S ∈ E, idealSliceContact I V S = idealVarietyContact q I V) := by
    let C_at : A₀ → Prop31Chart n q V := fun x => Classical.choose (hcharts x.1 x.2)
    have hC_at : ∀ x : A₀, (C_at x).a₀ = x.1 := fun x =>
      (Classical.choose_spec (hcharts x.1 x.2)).1
    let O_at : A₀ → Set (Cn (Nq n q)) := fun x =>
      Metric.ball (C_at x).a₀ (C_at x).σ \ ⋃ p : Fin M × Fin (C_at x).P,
        {a ∈ Metric.ball (C_at x).a₀ (C_at x).σ |
          chartBranchMin (C_at x) (g p.1).repFn p.2 <
            ord (fun ζ : ℂ => (g p.1).repFn ((C_at x).γ p.2 (ζ, a)))}
    let O : Set (Cn (Nq n q)) := ⋃ x : A₀, O_at x
    have hO_open : IsOpen O := isOpen_iUnion fun x => (chart_generators_good_set (C_at x) g).1
    have hO_dense : Dense O := by
      rw [dense_iff_closure_eq]
      refine Set.Subset.antisymm (Set.subset_univ _) ?_
      have hA_sub : A₀ ⊆ closure O := by
        intro a ha
        let x : A₀ := ⟨a, ha⟩
        have ha_ball : a ∈ Metric.ball (C_at x).a₀ (C_at x).σ := by
          rw [hC_at x, Metric.mem_ball, dist_self]
          exact (C_at x).hσ
        have ha_cl : a ∈ closure (O_at x) :=
          (chart_generators_good_set (C_at x) g).2.1 ha_ball
        exact closure_mono (Set.subset_iUnion (fun y : A₀ => O_at y) x) ha_cl
      calc Set.univ = closure A₀ := hA₀_dense.closure_eq.symm
        _ ⊆ closure (closure O) := closure_mono hA_sub
        _ = closure O := closure_closure
    have hEmb := isOpenEmbedding_planeChart hq_pos hq_le
    have hRange := denseRange_planeChart hq_pos hq_le
    let E : Set (Gr (n + 1 - q) n) := planeChart hq_pos '' O
    have hE_open : IsOpen E := hEmb.isOpenMap O hO_open
    have hE_dense : Dense E := by
      rw [dense_iff_closure_eq]
      refine Set.Subset.antisymm (Set.subset_univ _) ?_
      have hsub : Set.range (planeChart (n := n) (q := q) hq_pos) ⊆ closure E := by
        calc Set.range (planeChart (n := n) (q := q) hq_pos)
            = planeChart hq_pos '' Set.univ := Set.image_univ.symm
          _ = planeChart hq_pos '' closure O := by rw [hO_dense.closure_eq]
          _ ⊆ closure E := image_closure_subset_closure_image hEmb.continuous
      calc Set.univ = closure (Set.range (planeChart (n := n) (q := q) hq_pos)) :=
            hRange.closure_eq.symm
        _ ⊆ closure (closure E) := closure_mono hsub
        _ = closure E := closure_closure
    refine ⟨E, hE_open, hE_dense, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp ha
      exact (C_at x).admissible_slice a hx.1
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp ha
      have ha_ball : a ∈ Metric.ball (C_at x).a₀ (C_at x).σ := hx.1
      have hadm_a := (C_at x).admissible_slice a ha_ball
      have hpart_a := branchIdeal_part_a hI (planeChart (C_at x).hm_pos a) hadm_a
        (fun k => (C_at x).branchGerm k a) (fun k ζ => (C_at x).γ k (ζ, a))
        ((C_at x).irredComponents_eq a ha_ball) ((C_at x).isBranchParam_γ ha_ball)
      change idealSliceContact I V (planeChart (C_at x).hm_pos a) = _
      rw [hpart_a, step5.1 (C_at x)]
      refine iSup_congr fun k => ?_
      have hord_num :
          (⨅ l : Fin M, ord ((g l).repFn ∘ fun ζ : ℂ => (C_at x).γ k (ζ, a))) =
            ⨅ l : Fin M, chartBranchMin (C_at x) (g l).repFn k := by
        refine iInf_congr fun l => ?_
        exact (chart_generators_good_set (C_at x) g).2.2 a hx l k
      have hord_den : ord (fun ζ : ℂ => (C_at x).γ k (ζ, a)) = ((C_at x).e k : ℕ∞) :=
        (C_at x).ord_γ_eq ha_ball k
      rw [hord_num, hord_den]
      norm_cast
  exact ⟨fun C => ⟨step3 C, step5.1 C⟩, step5.2, step6⟩

/-! ### Linear coordinate equivalence invariance for `HoloGerm` and ideal contacts -/

private lemma isBranchParam_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) {C : SetGerm0 n}
    {γ : ℂ → Cn n} (hγ : IsBranchParam C γ) :
    IsBranchParam (C.mapCLE Λ) (Λ ∘ γ) := by
  obtain ⟨δ, hδ, hdiff, h0, hnc, himg⟩ := hγ
  refine ⟨δ, hδ, Λ.differentiable.comp_differentiableOn hdiff, by simp [h0], ?_, ?_⟩
  · intro h0'
    apply hnc
    refine h0'.mono fun t ht => ?_
    have := congrArg Λ.symm ht
    simpa using this
  · have himg_eq : (Λ ∘ γ) '' disc δ = Λ '' (γ '' disc δ) := by
      ext w
      simp [Set.mem_image]
    rw [himg_eq]
    exact SetGerm.mapCLE_mono Λ himg

private lemma ord_le_ord_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) {γ : ℂ → Cn n}
    (hγ_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U)
    (hγ0 : γ 0 = 0) :
    ord γ ≤ ord (Λ ∘ γ) := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm => ?_
  obtain ⟨C, δ₁, hC, hδ₁, hbound⟩ := (ordProps.2.2.2.2.2 hγ_diff hγ0).2 m hm
  rw [ord_cn_eq]
  refine le_iInf fun i => ?_
  obtain ⟨U, hU, h0U, hdiff⟩ := hγ_diff
  have hi_diff : DifferentiableOn ℂ (fun t => (Λ (γ t)) i) U :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp
      Λ.differentiable).comp_differentiableOn hdiff
  have hi_smooth : SmoothNear (fun t => (Λ (γ t)) i) 0 :=
    ⟨U, hU, h0U, (hi_diff.contDiffOn hU).restrict_scalars ℝ⟩
  change (m : ℕ∞) ≤ ord (fun t => (Λ (γ t)) i)
  rw [ordProps.1 hi_smooth m]
  refine ⟨(‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * C, δ₁, by positivity, hδ₁, fun t ht => ?_⟩
  have h1 : ‖(Λ (γ t)) i‖ ≤ ‖Λ (γ t)‖ := PiLp.norm_apply_le (Λ (γ t)) i
  have h2 : ‖Λ (γ t)‖ ≤ ‖(Λ : Cn n →L[ℂ] Cn n)‖ * ‖γ t‖ :=
    Λ.toContinuousLinearMap.le_opNorm (γ t)
  have h3 : ‖(Λ : Cn n →L[ℂ] Cn n)‖ * ‖γ t‖ ≤ (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * ‖γ t‖ := by
    gcongr
    linarith
  have h4 : (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * ‖γ t‖ ≤
      (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * (C * ‖t‖ ^ m) := by
    gcongr
    exact hbound t ht
  calc ‖(Λ (γ t)) i‖ ≤ ‖Λ (γ t)‖ := h1
    _ ≤ ‖(Λ : Cn n →L[ℂ] Cn n)‖ * ‖γ t‖ := h2
    _ ≤ (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * ‖γ t‖ := h3
    _ ≤ (‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * (C * ‖t‖ ^ m) := h4
    _ = ((‖(Λ : Cn n →L[ℂ] Cn n)‖ + 1) * C) * ‖t‖ ^ m := by ring

private lemma ord_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) {γ : ℂ → Cn n}
    (hγ_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U)
    (hγ0 : γ 0 = 0) :
    ord (Λ ∘ γ) = ord γ := by
  refine le_antisymm ?_ (ord_le_ord_comp_cle Λ hγ_diff hγ0)
  obtain ⟨U, hU, h0U, hdiff⟩ := hγ_diff
  have hcomp_diff : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ (Λ ∘ γ) U :=
    ⟨U, hU, h0U, Λ.differentiable.comp_differentiableOn hdiff⟩
  have hcomp0 : (Λ ∘ γ) 0 = 0 := by simp [hγ0]
  have hle := ord_le_ord_comp_cle Λ.symm hcomp_diff hcomp0
  have heq : Λ.symm ∘ (Λ ∘ γ) = γ := by
    ext t i
    simp
  rwa [heq] at hle

private lemma branchContactRatio_comp_cle {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    {C : SetGerm0 n} {γ : ℂ → Cn n} (hγ : IsBranchParam C γ) :
    branchContactRatio (f ∘ Λ.symm) (Λ ∘ γ) = branchContactRatio f γ := by
  obtain ⟨δ, hδ, hdiff, h0, _, _⟩ := hγ
  have hcomp_fn : (f ∘ Λ.symm) ∘ (Λ ∘ γ) = f ∘ γ := by
    ext t
    simp
  have hord : ord (Λ ∘ γ) = ord γ :=
    ord_comp_cle Λ ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hdiff⟩ h0
  simp only [branchContactRatio, hcomp_fn, hord]

private lemma componentContact_mapCLE {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    (C : SetGerm0 n) :
    componentContact (f ∘ Λ.symm) (C.mapCLE Λ) = componentContact f C := by
  apply le_antisymm
  · refine iSup₂_le fun γ' hγ' => ?_
    have hγ : IsBranchParam C (Λ.symm ∘ γ') := by
      have h := isBranchParam_comp_cle Λ.symm hγ'
      rwa [SetGerm.mapCLE_symm_mapCLE] at h
    have hratio := branchContactRatio_comp_cle Λ f hγ
    have hcomp_eq : Λ ∘ (Λ.symm ∘ γ') = γ' := by
      ext t i
      simp
    rw [hcomp_eq] at hratio
    rw [hratio]
    exact le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsBranchParam C γ) => branchContactRatio f γ)
      (Λ.symm ∘ γ') hγ
  · refine iSup₂_le fun γ hγ => ?_
    rw [← branchContactRatio_comp_cle Λ f hγ]
    exact le_iSup₂ (f := fun (γ' : ℂ → Cn n) (_ : IsBranchParam (C.mapCLE Λ) γ') =>
        branchContactRatio (f ∘ Λ.symm) γ')
      (Λ ∘ γ) (isBranchParam_comp_cle Λ hγ)

private lemma sliceContact_mapCLE {n q : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : Cn n → ℂ)
    (V : SetGerm0 n) (S : Gr (n + 1 - q) n) :
    sliceContact (f ∘ Λ.symm) (V.mapCLE Λ) (Gr.mapCLE Λ S) = sliceContact f V S := by
  classical
  by_cases hS : admissiblePlane V S
  · have hS' : admissiblePlane (V.mapCLE Λ) (Gr.mapCLE Λ S) :=
      (admissiblePlane_mapCLE_iff Λ V S).mpr hS
    rw [sliceContact_of_admissible _ hS', sliceContact_of_admissible _ hS]
    have hinf : V.mapCLE Λ ⊓ SetGerm.ofSet (Gr.mapCLE Λ S : Set (Cn n)) =
        (V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ := by
      rw [SetGerm.mapCLE_inf, Gr.coe_mapCLE, SetGerm.mapCLE_ofSet]
    rw [hinf]
    apply le_antisymm
    · refine iSup₂_le fun C' hC' => ?_
      have hC : C'.mapCLE Λ.symm ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents :=
        (SetGerm.mem_irredComponents_mapCLE_iff Λ C' _).mp hC'
      have hcc := componentContact_mapCLE Λ f (C'.mapCLE Λ.symm)
      rw [SetGerm.mapCLE_mapCLE_symm] at hcc
      rw [hcc]
      exact le_iSup₂ (f := fun (C : SetGerm0 n)
          (_ : C ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents) =>
          componentContact f C)
        (C'.mapCLE Λ.symm) hC
    · refine iSup₂_le fun C hC => ?_
      have hC' : C.mapCLE Λ ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ).irredComponents := by
        rw [SetGerm.mem_irredComponents_mapCLE_iff, SetGerm.mapCLE_symm_mapCLE]
        exact hC
      rw [← componentContact_mapCLE Λ f C]
      exact le_iSup₂ (f := fun (C' : SetGerm0 n)
          (_ : C' ∈ ((V ⊓ SetGerm.ofSet (S : Set (Cn n))).mapCLE Λ).irredComponents) =>
          componentContact (f ∘ Λ.symm) C')
        (C.mapCLE Λ) hC'
  · have hS' : ¬ admissiblePlane (V.mapCLE Λ) (Gr.mapCLE Λ S) := by
      rwa [admissiblePlane_mapCLE_iff Λ V S]
    rw [sliceContact_of_not_admissible _ hS', sliceContact_of_not_admissible _ hS]

private noncomputable def holoGermCompCLE {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : HoloGerm n) :
    HoloGerm n :=
  HoloGerm.ofHoloOn (f.repFn ∘ Λ.symm) (f.isOpen_repDom.preimage Λ.symm.continuous)
    (by simpa using f.zero_mem_repDom)
    (f.differentiableOn_repFn.comp Λ.symm.differentiable.differentiableOn fun _ hx => hx)

private theorem holoGermCompCLE_repFn {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (f : HoloGerm n) :
    (holoGermCompCLE Λ f).repFn =ᶠ[𝓝 (0 : Cn n)] f.repFn ∘ Λ.symm :=
  HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _

private theorem tendsto_cle_zero {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    Filter.Tendsto Λ (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
  simpa using (Λ.continuous.continuousAt (x := (0 : Cn n))).tendsto

private noncomputable def holoGermAlgEquiv {n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) :
    HoloGerm n ≃ₐ[ℂ] HoloGerm n where
  toFun := holoGermCompCLE Λ
  invFun := holoGermCompCLE Λ.symm
  left_inv f := by
    apply Subtype.ext
    change (↑((holoGermCompCLE Λ f).repFn ∘ Λ.symm.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = f.1
    rw [← f.coe_repFn, Filter.Germ.coe_eq]
    have h1 := (tendsto_cle_zero Λ.symm.symm).eventually (holoGermCompCLE_repFn Λ f)
    refine h1.mono fun z hz => ?_
    simpa using hz
  right_inv f := by
    apply Subtype.ext
    change (↑((holoGermCompCLE Λ.symm f).repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = f.1
    rw [← f.coe_repFn, Filter.Germ.coe_eq]
    have h1 := (tendsto_cle_zero Λ.symm).eventually (holoGermCompCLE_repFn Λ.symm f)
    refine h1.mono fun z hz => ?_
    simpa using hz
  map_mul' f₁ f₂ := by
    apply Subtype.ext
    change (↑((f₁ * f₂).repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      (↑(f₁.repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) *
        (↑(f₂.repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
    change (↑((f₁ * f₂).repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun z => f₁.repFn (Λ.symm z) * f₂.repFn (Λ.symm z))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_cle_zero Λ.symm).eventually (holoGerm_repFn_mul f₁ f₂)
  map_add' f₁ f₂ := by
    apply Subtype.ext
    change (↑((f₁ + f₂).repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun z => f₁.repFn (Λ.symm z) + f₂.repFn (Λ.symm z))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_cle_zero Λ.symm).eventually (holoGerm_repFn_add f₁ f₂)
  commutes' c := by
    apply Subtype.ext
    change (↑((algebraMap ℂ (HoloGerm n) c).repFn ∘ Λ.symm) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun _ : Cn n => c)
    rw [Filter.Germ.coe_eq]
    have hc : (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c :=
      Filter.Germ.coe_eq.mp (algebraMap ℂ (HoloGerm n) c).coe_repFn
    exact (tendsto_cle_zero Λ.symm).eventually hc

private theorem holoSliceContact_mapCLE {n q : ℕ} (Λ : Cn n ≃L[ℂ] Cn n)
    (f : HoloGerm n) (V : SetGerm0 n) (S : Gr (n + 1 - q) n) :
    holoSliceContact (holoGermAlgEquiv Λ f) (V.mapCLE Λ) (Gr.mapCLE Λ S) =
      holoSliceContact f V S := by
  unfold holoSliceContact
  have hrep : (holoGermAlgEquiv Λ f).repFn =ᶠ[𝓝 (0 : Cn n)] f.repFn ∘ Λ.symm :=
    holoGermCompCLE_repFn Λ f
  rw [sliceContact_congr_of_eventuallyEq hrep]
  exact sliceContact_mapCLE Λ f.repFn V S

private theorem holoVarietyContact_mapCLE {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) (Λ : Cn n ≃L[ℂ] Cn n) (f : HoloGerm n) :
    holoVarietyContact q (holoGermAlgEquiv Λ f) (V.mapCLE Λ) =
      holoVarietyContact q f V := by
  unfold holoVarietyContact
  have hrep : (holoGermAlgEquiv Λ f).repFn =ᶠ[𝓝 (0 : Cn n)] f.repFn ∘ Λ.symm :=
    holoGermCompCLE_repFn Λ f
  rw [varietyContact_congr_of_eventuallyEq q hrep]
  exact invariance.1 hq_pos hq_le hV f.smoothNear_repFn Λ

private theorem idealSliceContact_mapCLE {n q : ℕ} (Λ : Cn n ≃L[ℂ] Cn n)
    (I : Ideal (HoloGerm n)) (V : SetGerm0 n) (S : Gr (n + 1 - q) n) :
    idealSliceContact (I.map (holoGermAlgEquiv Λ).toRingHom) (V.mapCLE Λ) (Gr.mapCLE Λ S) =
      idealSliceContact I V S := by
  apply le_antisymm
  · refine le_iInf₂ fun f hf => ?_
    rw [← holoSliceContact_mapCLE Λ f V S]
    exact iInf₂_le (holoGermAlgEquiv Λ f) (Ideal.mem_map_of_mem _ hf)
  · refine le_iInf₂ fun f' hf' => ?_
    rw [Ideal.mem_map_iff_of_surjective (holoGermAlgEquiv Λ).toRingHom
      (holoGermAlgEquiv Λ).surjective] at hf'
    obtain ⟨f, hf, hf_eq⟩ := hf'
    rw [← hf_eq, show (holoGermAlgEquiv Λ).toRingHom f = holoGermAlgEquiv Λ f from rfl,
      holoSliceContact_mapCLE Λ f V S]
    exact iInf₂_le f hf

private theorem idealVarietyContact_mapCLE {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) (Λ : Cn n ≃L[ℂ] Cn n)
    (I : Ideal (HoloGerm n)) :
    idealVarietyContact q (I.map (holoGermAlgEquiv Λ).toRingHom) (V.mapCLE Λ) =
      idealVarietyContact q I V := by
  apply le_antisymm
  · refine le_iInf₂ fun f hf => ?_
    rw [← holoVarietyContact_mapCLE hq_pos hq_le hV Λ f]
    exact iInf₂_le (holoGermAlgEquiv Λ f) (Ideal.mem_map_of_mem _ hf)
  · refine le_iInf₂ fun f' hf' => ?_
    rw [Ideal.mem_map_iff_of_surjective (holoGermAlgEquiv Λ).toRingHom
      (holoGermAlgEquiv Λ).surjective] at hf'
    obtain ⟨f, hf, hf_eq⟩ := hf'
    rw [← hf_eq, show (holoGermAlgEquiv Λ).toRingHom f = holoGermAlgEquiv Λ f from rfl,
      holoVarietyContact_mapCLE hq_pos hq_le hV Λ f]
    exact iInf₂_le f hf

end BranchIdealHelpers

/-- [c87:aux:W6-branch-ideal] Branch formulas for ideal slice and variety contact orders, attainment by a linear combination of generators, and existence of a generic admissible plane set. -/
theorem branchIdeal {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {I : Ideal (HoloGerm n)} {M : ℕ} {g : Fin M → HoloGerm n}
    (hI : I = Ideal.span (Set.range g))
    {V : SetGerm0 n} (hV : V.IsVarietyGerm q) :
    (∀ (S : Gr (n + 1 - q) n), admissiblePlane V S →
      ∀ {P : ℕ} (C_comp : Fin P → SetGerm0 n) (γ : Fin P → ℂ → Cn n),
        (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents = Set.range C_comp →
        (∀ j : Fin P, IsBranchParam (C_comp j) (γ j)) →
        idealSliceContact I V S =
          ⨆ j : Fin P,
            ((⨅ l : Fin M, ord ((g l).repFn ∘ γ j) : ℕ∞) : ℝ≥0∞) /
              ((ord (γ j) : ℕ∞) : ℝ≥0∞)) ∧
    (admissibleCoords q V →
      ∀ C : Prop31Chart n q V,
        (∀ f ∈ I, ∀ k : Fin C.P, ∀ a ∈ Metric.ball C.a₀ C.σ,
          (⨅ l : Fin M, chartBranchMin C (g l).repFn k) ≤
            ord (fun ζ : ℂ => f.repFn (C.γ k (ζ, a)))) ∧
        idealVarietyContact q I V =
          ⨆ k : Fin C.P,
            ((⨅ l : Fin M, chartBranchMin C (g l).repFn k : ℕ∞) : ℝ≥0∞) /
              (C.e k : ℝ≥0∞)) ∧
    (∃ lam : Cn M,
      holoVarietyContact q (∑ l : Fin M, lam l • g l) V =
        idealVarietyContact q I V) ∧
    (∃ E : Set (Gr (n + 1 - q) n),
      IsOpen E ∧ Dense E ∧
      (∀ S ∈ E, admissiblePlane V S) ∧
      (∀ S ∈ E, idealSliceContact I V S = idealVarietyContact q I V)) := by
  refine ⟨branchIdeal_part_a hI, fun hadm => (branchIdeal_of_admissible hq_pos hq_le hI hV hadm).1, ?_⟩
  by_cases hadm : admissibleCoords q V
  · exact (branchIdeal_of_admissible hq_pos hq_le hI hV hadm).2
  · have hq_lt : q < n := by
      rcases lt_or_eq_of_le hq_le with hlt | rfl
      · exact hlt
      · exact False.elim (hadm (admissibleCoords_self V))
    have hEx := admissibleExist hq_pos hq_lt hV
    have hL_ne : ({L : Gr (n - q) n |
        (L : Set (Cn n)) ∩ tangentCone (V.purePart q) = {(0 : Cn n)}}).Nonempty :=
      hEx.1.nonempty_of_le (Nat.sub_le n q)
    obtain ⟨L, hL⟩ := hL_ne
    obtain ⟨U, _, hUadm⟩ := hEx.2 L hL
    let Λ : Cn n ≃L[ℂ] Cn n := U.toContinuousLinearEquiv
    have hV' : (V.mapCLE Λ).IsVarietyGerm q := by
      rw [SetGerm.IsVarietyGerm, SetGerm.isAnalyticGerm_mapCLE_iff, SetGerm.dimWithBot_mapCLE]
      exact hV
    let eΛ : HoloGerm n ≃ₐ[ℂ] HoloGerm n := holoGermAlgEquiv Λ
    let g' : Fin M → HoloGerm n := fun l => eΛ (g l)
    let I' : Ideal (HoloGerm n) := Ideal.span (Set.range g')
    have hI' : I' = I.map eΛ.toRingHom := by
      rw [hI, Ideal.map_span]
      change Ideal.span (Set.range g') = Ideal.span (⇑eΛ '' Set.range g)
      rw [← Set.range_comp]
      rfl
    obtain ⟨_, ⟨lam, hlam'⟩, ⟨E', hE'o, hE'd, hE'adm, hE'val⟩⟩ :=
      branchIdeal_of_admissible hq_pos hq_le rfl hV' hUadm
    refine ⟨⟨lam, ?_⟩, ?_⟩
    · have hsum_map : eΛ (∑ l : Fin M, lam l • g l) = ∑ l : Fin M, lam l • g' l := by
        simp [g', map_sum, map_smul]
      rw [← holoVarietyContact_mapCLE hq_pos hq_le hV Λ (∑ l : Fin M, lam l • g l),
        show holoGermAlgEquiv Λ = eΛ from rfl, hsum_map, hlam']
      change idealVarietyContact q I' (V.mapCLE Λ) = idealVarietyContact q I V
      rw [hI']
      exact idealVarietyContact_mapCLE hq_pos hq_le hV Λ I
    · let hΛ := grHomeomorph' (m := n + 1 - q) (n := n) Λ
      refine ⟨hΛ ⁻¹' E', hE'o.preimage hΛ.continuous, hE'd.preimage hΛ.isOpenMap, ?_, ?_⟩
      · intro S hS
        exact (admissiblePlane_mapCLE_iff Λ V S).mp (hE'adm (Gr.mapCLE Λ S) hS)
      · intro S hS
        have hval := hE'val (Gr.mapCLE Λ S) hS
        change idealSliceContact I' (V.mapCLE Λ) (Gr.mapCLE Λ S) =
          idealVarietyContact q I' (V.mapCLE Λ) at hval
        rw [hI'] at hval
        rw [← idealSliceContact_mapCLE Λ I V S, ← idealVarietyContact_mapCLE hq_pos hq_le hV Λ I]
        exact hval

end Catlin.C87.W6
