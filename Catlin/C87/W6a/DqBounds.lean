import Catlin.C87.W6a.Dq
import Catlin.C87.W6a.OrdProps
import Catlin.Cited.CurveGerm
import Catlin.Cited.Grassmannian

set_option autoImplicit false

open scoped ENNReal ComplexConjugate Topology
open Catlin

namespace Catlin.C87.W6

private lemma ord_linear_ray {n : ℕ} {w : Cn n} (hw : w ≠ 0) :
    ord (fun ζ : ℂ => ζ • w) = 1 := by
  rw [ord_cn_eq]
  have hex : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h
    apply hw
    apply Cn.ext
    intro i
    exact Classical.not_not.mp fun hi => h ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hex
  apply le_antisymm
  · refine le_trans (iInf_le _ i₀) ?_
    have heq : (fun ζ : ℂ => (ζ • w) i₀) = fun ζ : ℂ => ζ ^ 1 * w i₀ := by
      funext ζ; simp [pow_one, smul_eq_mul]
    change ord (fun ζ : ℂ => (ζ • w) i₀) ≤ 1
    rw [heq, ord_pow_mul_of_ne_zero isOpen_univ (Set.mem_univ 0) (differentiableOn_const (w i₀)) hi₀ 1]
    simp
  · refine le_iInf fun i => one_le_ordScalar_of_eq_zero (by simp)

private lemma enatCast_le_cast {a b : ℕ∞} (h : a ≤ b) :
    ((a : ℕ∞) : ℝ≥0∞) ≤ ((b : ℕ∞) : ℝ≥0∞) := by
  cases a with
  | top =>
    have hb : b = ⊤ := top_unique h
    subst hb; exact le_rfl
  | coe a =>
    cases b with
    | top => exact le_top
    | coe b =>
      have hab : a ≤ b := WithTop.coe_le_coe.mp h
      exact_mod_cast hab

private lemma branchContactRatio_ge_one_of_zero {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsLocalDefining U₀ r) (h0U : (0 : Cn n) ∈ U₀) (hr0 : r 0 = 0)
    {C : SetGerm0 n} {γ : ℂ → Cn n} (hγ : IsBranchParam C γ) :
    (1 : ℝ≥0∞) ≤ branchContactRatio (cplx r) γ := by
  have hne0 := hγ.ord_coe_ne_zero
  have hnetop := hγ.ord_coe_ne_top
  obtain ⟨δ, hδ, hγ_diff, hγ0, _, _⟩ := hγ
  have hγ_hol : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U :=
    ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hγ_diff⟩
  have hF_sm : ∃ V : Set (Cn n),
      IsOpen V ∧ (0 : Cn n) ∈ V ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cplx r) V :=
    ⟨U₀, hr.isOpen, h0U, hr.smooth.cplx⟩
  have hF0 : cplx r 0 = 0 := by simp [cplx, hr0]
  have hord : ord γ ≤ ord (cplx r ∘ γ) :=
    (ordProps.2.2.2.2.2 hγ_hol hγ0).1 hF_sm hF0
  have hle : ((ord γ : ℕ∞) : ℝ≥0∞) ≤ ((ord (cplx r ∘ γ) : ℕ∞) : ℝ≥0∞) :=
    enatCast_le_cast hord
  unfold branchContactRatio
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), one_mul]
  exact hle

private lemma fderiv_cplx_apply {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsLocalDefining U₀ r) (h0U : (0 : Cn n) ∈ U₀) (v : Cn n) :
    fderiv ℝ (cplx r) 0 v = ((fderiv ℝ r 0 v : ℝ) : ℂ) := by
  have hr_diff : DifferentiableAt ℝ r 0 :=
    (hr.smooth.contDiffAt (hr.isOpen.mem_nhds h0U)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (cplx r) (Complex.ofRealCLM.comp (fderiv ℝ r 0)) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp 0 hr_diff.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

private lemma finrank_holTangent_eq {n : ℕ} (hn : 1 ≤ n) {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsLocalDefining U₀ r) (h0U : (0 : Cn n) ∈ U₀) :
    Module.finrank ℂ (holTangent r 0) = n - 1 := by
  let dAtLin : Cn n →ₗ[ℂ] ℂ :=
    { toFun := fun ξ => dAt (cplx r) 0 ξ
      map_add' := fun ξ η => by simp [dAt_def, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ξ => by
        simp only [dAt_def, RingHom.id_apply, smul_eq_mul, PiLp.smul_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hker : LinearMap.ker dAtLin = holTangent r 0 := rfl
  have hex_v : ∃ v : Cn n, fderiv ℝ r 0 v ≠ 0 := by
    by_contra h
    apply hr.dr_ne 0 h0U
    ext v
    exact Classical.not_not.mp fun hv => h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex_v
  have hdv : dAtLin v ≠ 0 := by
    change dAt (cplx r) 0 v ≠ 0
    rw [dAt_eq_dzDir]
    intro h0
    have hre : (dzDir v (cplx r) 0).re = (1 / 2 : ℝ) * fderiv ℝ r 0 v := by
      simp only [dzDir, fderiv_cplx_apply hr h0U]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [h0, Complex.zero_re] at hre
    exact hv (by linarith)
  have hrange : LinearMap.range dAtLin = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(c * (dAtLin v)⁻¹) • v, ?_⟩
    simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hdv]
  have hrk := LinearMap.finrank_range_add_finrank_ker dAtLin
  rw [hrange, finrank_top, hker] at hrk
  have hfin : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  rw [hfin] at hrk
  have hfinC : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  rw [hfinC] at hrk
  omega

private lemma exists_subspace_le_finrank_eq {n q : ℕ} (H : Submodule ℂ (Cn n))
    (hq : q ≤ Module.finrank ℂ H) :
    ∃ P : Submodule ℂ (Cn n), P ≤ H ∧ Module.finrank ℂ P = q := by
  let b := Module.finBasis ℂ H
  let incl : Fin q → Fin (Module.finrank ℂ H) := fun i => ⟨i.val, by omega⟩
  have hincl : Function.Injective incl := fun i j hij => Fin.ext (Fin.mk.inj hij)
  let v : Fin q → Cn n := fun i => (b (incl i) : Cn n)
  have hli : LinearIndependent ℂ v :=
    (b.linearIndependent.comp incl hincl).map' H.subtype H.ker_subtype
  refine ⟨Submodule.span ℂ (Set.range v), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (b (incl i)).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma dzDir_ray_eq {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsLocalDefining U₀ r) (h0U : (0 : Cn n) ∈ U₀) (w : Cn n) :
    dzDir (1 : ℂ) (fun ζ : ℂ => cplx r (ζ • w)) 0 = dAt (cplx r) 0 w ∧
    dzbarDir (1 : ℂ) (fun ζ : ℂ => cplx r (ζ • w)) 0 = conj (dAt (cplx r) 0 w) := by
  have hr_diff : DifferentiableAt ℝ r 0 :=
    (hr.smooth.contDiffAt (hr.isOpen.mem_nhds h0U)).differentiableAt (by simp)
  have hcplx_diff : DifferentiableAt ℝ (cplx r) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0 hr_diff
  let rayL : ℂ →L[ℝ] Cn n := ((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ
  have h1 : rayL (1 : ℂ) = w := by simp [rayL]
  have hI : rayL (Complex.I : ℂ) = Complex.I • w := by simp [rayL]
  have h0_ray : rayL (0 : ℂ) = 0 := map_zero rayL
  have hcplx_at : HasFDerivAt (cplx r) (fderiv ℝ (cplx r) 0) (rayL 0) := by
    rw [h0_ray]
    exact hcplx_diff.hasFDerivAt
  have hfderiv : fderiv ℝ (cplx r ∘ ⇑rayL) 0 =
      (fderiv ℝ (cplx r) 0).comp rayL :=
    (hcplx_at.comp (0 : ℂ) (rayL.hasFDerivAt (x := (0 : ℂ)))).fderiv
  have heq : (fun ζ : ℂ => cplx r (ζ • w)) = cplx r ∘ ⇑rayL := rfl
  have hdz : dzDir (1 : ℂ) (fun ζ : ℂ => cplx r (ζ • w)) 0 = dAt (cplx r) 0 w := by
    rw [dAt_eq_dzDir, heq]
    simp only [dzDir, hfderiv, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_one, h1, hI]
  have hconj : conj (dzDir w (cplx r) 0) = dzbarDir w (cplx r) 0 := by
    rw [conj_dzDir]
    congr 1
    funext y
    exact Complex.conj_ofReal (r y)
  have hdzbar : dzbarDir (1 : ℂ) (fun ζ : ℂ => cplx r (ζ • w)) 0 = conj (dAt (cplx r) 0 w) := by
    rw [dAt_eq_dzDir, hconj, heq]
    simp only [dzbarDir, hfderiv, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_one, h1, hI]
  exact ⟨hdz, hdzbar⟩

private lemma open_dense_not_le_hyperplane {n : ℕ} (hn : 1 ≤ n) (H : Submodule ℂ (Cn n))
    (hH : Module.finrank ℂ H = n - 1) :
    IsOpen {S : Gr (n + 1 - n) n | ¬ (S.subspace ≤ H)} ∧
    Dense {S : Gr (n + 1 - n) n | ¬ (S.subspace ≤ H)} := by
  let L : Gr (n - 1) n := ⟨H, hH⟩
  have heq : {S : Gr (n + 1 - n) n | ¬ (S.subspace ≤ H)} =
      {S : Gr (n + 1 - n) n | Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = (n + 1 - n) + (n - 1) - n} := by
    ext S
    have hs1 : Module.finrank ℂ S.subspace = 1 := by rw [S.finrank_eq]; omega
    have hz0 : (n + 1 - n) + (n - 1) - n = 0 := by omega
    simp only [Set.mem_ofPred_eq, hz0]
    constructor
    · intro hnot
      rw [Submodule.finrank_eq_zero]
      by_contra hne
      obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hwS : w ∈ S.subspace := hw_mem.1
      have hwH : w ∈ L.subspace := hw_mem.2
      have hspan_le : Submodule.span ℂ ({w} : Set (Cn n)) ≤ S.subspace :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwS)
      have hspan_eq : Submodule.span ℂ ({w} : Set (Cn n)) = S.subspace :=
        Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hw0, hs1])
      apply hnot
      rw [← hspan_eq, Submodule.span_le]
      exact Set.singleton_subset_iff.mpr hwH
    · intro hfin hle
      have hinf : S.subspace ⊓ L.subspace = S.subspace := inf_eq_left.mpr hle
      rw [hinf, hs1] at hfin
      omega
  rw [heq]
  have hgd := Catlin.Cited.grassmannian.2.2.2.2.1 L (by omega : n ≤ (n + 1 - n) + (n - 1))
  exact ⟨hgd.1, hgd.2.1⟩

/-- [c87:aux:W6-Dq-bounds] Elementary lower bounds `τ(V, 0) ≥ 1`, `D_q(0) ≥ 1`, `D_q(0) ≥ 2` for `1 ≤ q ≤ n - 1`, and the exact value `D_n(0) = 1`. -/
theorem DqBounds {n : ℕ} (hn : 1 ≤ n) {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsLocalDefining U₀ r) (h0U : (0 : Cn n) ∈ U₀) (hr0 : r 0 = 0) :
    (∀ {q : ℕ}, 1 ≤ q → q ≤ n →
      (∀ {V : SetGerm n 0}, V.IsVarietyGerm q →
        (1 : ℝ≥0∞) ≤ varietyContactAt q r 0 V) ∧
      (1 : ℝ≥0∞) ≤ Catlin.C87.Dq r 0 q) ∧
    (∀ {q : ℕ}, 1 ≤ q → q ≤ n - 1 →
      (2 : ℝ≥0∞) ≤ Catlin.C87.Dq r 0 q) ∧
    Catlin.C87.Dq r 0 n = 1 := by
  -- Step 1 (a): r(0) = 0 implies ord(r ∘ γ) ≥ ord(γ) so every ratio is ≥ 1; linear subspaces give q-dim germs.
  have step1 : ∀ {q : ℕ}, 1 ≤ q → q ≤ n →
      (∀ {V : SetGerm n 0}, V.IsVarietyGerm q →
        (1 : ℝ≥0∞) ≤ varietyContactAt q r 0 V) ∧
      (1 : ℝ≥0∞) ≤ Catlin.C87.Dq r 0 q := by
    intro q hq1 hqn
    have hV_ge_one : ∀ {V : SetGerm n 0}, V.IsVarietyGerm q →
        (1 : ℝ≥0∞) ≤ varietyContactAt q r 0 V := by
      intro V _
      rw [varietyContactAt, shiftedDefining_zero_base, SetGerm.subBase_zero, varietyContact]
      by_cases hgen : ∃ c : ℝ≥0∞,
          HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S}
            (sliceContact (cplx r) V) c
      · simp only [genericValOn, hgen, ↓reduceDIte]
        have hspec : HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V S}
            (sliceContact (cplx r) V) (Classical.choose hgen) := Classical.choose_spec hgen
        obtain ⟨U, _, hUd, hUD, hUeq⟩ := hspec
        have : Nonempty (Gr (n + 1 - q) n) := Gr.nonempty_of_le (by omega)
        obtain ⟨S, hSU⟩ := hUd.nonempty
        have hadm : admissiblePlane V S := hUD hSU
        have hSc : sliceContact (cplx r) V S = Classical.choose hgen := hUeq S hSU
        obtain ⟨C, hC⟩ := hadm.2.1
        have hC_ge : (1 : ℝ≥0∞) ≤ componentContact (cplx r) C := by
          obtain ⟨_, β, _, _, _, _, hβ, _, _⟩ :=
            Catlin.Cited.curveGerm_of_irreducible hC.1 (hadm.2.2 C hC)
          exact le_trans (branchContactRatio_ge_one_of_zero hr h0U hr0 hβ)
            (le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsBranchParam C γ) =>
              branchContactRatio (cplx r) γ) β hβ)
        have hS_ge : componentContact (cplx r) C ≤ sliceContact (cplx r) V S := by
          rw [sliceContact_of_admissible (cplx r) hadm]
          exact le_iSup₂
            (f := fun (C' : SetGerm0 n) (_ : C' ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents) =>
              componentContact (cplx r) C')
            C hC
        exact hC_ge.trans (hS_ge.trans hSc.le)
      · simp [genericValOn, hgen]
    refine ⟨hV_ge_one, ?_⟩
    have hV₀ : (SetGerm.ofSet (Gr.stdPlane hqn : Set (Cn n)) : SetGerm n 0).IsVarietyGerm q :=
      SetGerm.isVarietyGerm_gr (Gr.stdPlane hqn)
    exact (hV_ge_one hV₀).trans (Catlin.C87.le_Dq_of_isVarietyGerm hq1 hqn r 0 hV₀)
  -- Step 2 & 3 (b): choose P ≤ holTangent r 0 of dim q; generic S gives P ∩ S = ℂ w with ord(r(ζ w)) ≥ 2.
  have step2_3 : ∀ {q : ℕ}, 1 ≤ q → q ≤ n - 1 →
      (2 : ℝ≥0∞) ≤ Catlin.C87.Dq r 0 q := by
    intro q hq1 hqn1
    have hfinH : Module.finrank ℂ (holTangent r 0) = n - 1 := finrank_holTangent_eq hn hr h0U
    have step2 : ∃ P_gr : Gr q n,
        P_gr.subspace ≤ holTangent r 0 ∧
        IsOpen {S : Gr (n + 1 - q) n | Module.finrank ℂ ↥(S.subspace ⊓ P_gr.subspace) = (n + 1 - q) + q - n} ∧
        Dense {S : Gr (n + 1 - q) n | Module.finrank ℂ ↥(S.subspace ⊓ P_gr.subspace) = (n + 1 - q) + q - n} ∧
        ∀ S : Gr (n + 1 - q) n,
          Module.finrank ℂ ↥(S.subspace ⊓ P_gr.subspace) = (n + 1 - q) + q - n →
          ∃ (L : Gr 1 n) (w : Cn n),
            w ≠ 0 ∧ w ∈ L.subspace ∧ w ∈ P_gr.subspace ∧
            (SetGerm.ofSet (P_gr : Set (Cn n)) : SetGerm0 n) ⊓ SetGerm.ofSet (S : Set (Cn n)) =
              SetGerm.ofSet (L : Set (Cn n)) ∧
            IsBranchParam (SetGerm.ofSet (L : Set (Cn n))) (fun ζ : ℂ => ζ • w) ∧
            ord (fun ζ : ℂ => ζ • w) = 1 := by
      obtain ⟨P, hPH, hPfin⟩ := exists_subspace_le_finrank_eq (q := q) (holTangent r 0) (by omega)
      let P_gr : Gr q n := ⟨P, hPfin⟩
      have hUP := Catlin.Cited.grassmannian.2.2.2.2.1 P_gr (by omega : n ≤ (n + 1 - q) + q)
      refine ⟨P_gr, hPH, hUP.1, hUP.2.1, fun S hS => ?_⟩
      have hdim1 : Module.finrank ℂ ↥(P_gr.subspace ⊓ S.subspace) = 1 := by
        rw [inf_comm] at hS
        omega
      let L : Gr 1 n := ⟨P_gr.subspace ⊓ S.subspace, hdim1⟩
      have hL_pos : 0 < Module.finrank ℂ L.subspace := by rw [L.finrank_eq]; exact one_pos
      obtain ⟨⟨w, hwL⟩, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hL_pos
      have hw0 : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
      have hspanL : Submodule.span ℂ ({w} : Set (Cn n)) = L.subspace :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwL))
          (by rw [finrank_span_singleton hw0, L.finrank_eq])
      have hVS : (SetGerm.ofSet (P_gr : Set (Cn n)) : SetGerm0 n) ⊓ SetGerm.ofSet (S : Set (Cn n)) =
          SetGerm.ofSet (L : Set (Cn n)) := by
        change SetGerm.ofSet (P_gr.subspace : Set (Cn n)) ⊓ SetGerm.ofSet (S.subspace : Set (Cn n)) =
          SetGerm.ofSet (L.subspace : Set (Cn n))
        rw [← SetGerm.ofSet_inter]
        rfl
      have hγ : IsBranchParam (SetGerm.ofSet (L : Set (Cn n))) (fun ζ : ℂ => ζ • w) := by
        have hray := isBranchParam_linear_ray hw0
        change IsBranchParam (SetGerm.ofSet (L.subspace : Set (Cn n))) (fun ζ : ℂ => ζ • w)
        rw [← hspanL]
        exact hray
      exact ⟨L, w, hw0, hwL, hwL.1, hVS, hγ, ord_linear_ray hw0⟩
    obtain ⟨P_gr, hPH, hUP_open, hUP_dense, hslice⟩ := step2
    let V_P : SetGerm n 0 := SetGerm.ofSet (P_gr : Set (Cn n))
    have hVP : V_P.IsVarietyGerm q := SetGerm.isVarietyGerm_gr P_gr
    have step3 : (2 : ℝ≥0∞) ≤ varietyContactAt q r 0 V_P := by
      rw [varietyContactAt, shiftedDefining_zero_base, SetGerm.subBase_zero, varietyContact]
      by_cases hgen : ∃ c : ℝ≥0∞,
          HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V_P S}
            (sliceContact (cplx r) V_P) c
      · simp only [genericValOn, hgen, ↓reduceDIte]
        have hspec : HasGenericValueOn {S : Gr (n + 1 - q) n | admissiblePlane V_P S}
            (sliceContact (cplx r) V_P) (Classical.choose hgen) := Classical.choose_spec hgen
        obtain ⟨U₁, _, hU₁d, _, hU₁eq⟩ := hspec
        have : Nonempty (Gr (n + 1 - q) n) := Gr.nonempty_of_le (by omega)
        obtain ⟨S, hSU_P, hSU₁⟩ := hU₁d.inter_open_nonempty _ hUP_open hUP_dense.nonempty
        have hSc : sliceContact (cplx r) V_P S = Classical.choose hgen := hU₁eq S hSU₁
        obtain ⟨L, w, _, _, hwP, hVS, hγ, hord_γ⟩ := hslice S hSU_P
        let γ : ℂ → Cn n := fun ζ => ζ • w
        have hS_slice : sliceContact (cplx r) V_P S =
            componentContact (cplx r) (SetGerm.ofSet (L : Set (Cn n))) :=
          sliceContact_of_inter_eq_line (cplx r) L hVS
        have hwH : w ∈ holTangent r 0 := hPH hwP
        have hdz0 : dAt (cplx r) 0 w = 0 := (mem_holTangent r 0 w).mp hwH
        obtain ⟨hdz_ray, hdzbar_ray⟩ := dzDir_ray_eq hr h0U w
        have hord_r : (2 : ℕ∞) ≤ ord (cplx r ∘ γ) := by
          change (2 : ℕ∞) ≤ ordScalar (fun ζ : ℂ => cplx r (ζ • w))
          rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, le_ordScalar_iff]
          intro u k huk
          match u, k with
          | 0, 0 => simp [cplx, hr0]
          | 1, 0 => simpa [hdz0] using hdz_ray
          | 0, 1 => simpa [hdz0] using hdzbar_ray
          | u + 2, _ => omega
          | _, k + 2 => omega
          | 1, 1 => omega
        have hratio : (2 : ℝ≥0∞) ≤ branchContactRatio (cplx r) γ := by
          unfold branchContactRatio
          have hord_r' : (2 : ℝ≥0∞) ≤ ((ord (cplx r ∘ γ) : ℕ∞) : ℝ≥0∞) := by
            have := enatCast_le_cast hord_r
            simpa using this
          have hord_γ' : ((ord γ : ℕ∞) : ℝ≥0∞) = 1 := by rw [show ord γ = 1 from hord_γ]; simp
          rw [hord_γ', div_one]
          exact hord_r'
        have hcomp_ge : branchContactRatio (cplx r) γ ≤
            componentContact (cplx r) (SetGerm.ofSet (L : Set (Cn n))) :=
          le_iSup₂ (f := fun (g : ℂ → Cn n) (_ : IsBranchParam (SetGerm.ofSet (L : Set (Cn n))) g) =>
            branchContactRatio (cplx r) g) γ hγ
        rw [← hS_slice, hSc] at hcomp_ge
        exact hratio.trans hcomp_ge
      · simp [genericValOn, hgen]
    exact step3.trans (Catlin.C87.le_Dq_of_isVarietyGerm hq1 (by omega) r 0 hVP)
  -- Step 4 (c): for q = n, V = (ℂⁿ, 0); lines not in holTangent r 0 form a dense open set with contact ratio 1.
  have step4 : Catlin.C87.Dq r 0 n = 1 := by
    rw [Catlin.C87.Dq_self_eq_varietyContact_top hn r 0, shiftedDefining_zero_base]
    refine varietyContact_eq_of_hasGenericValueOn hn ?_
    have hfinH : Module.finrank ℂ (holTangent r 0) = n - 1 := finrank_holTangent_eq hn hr h0U
    obtain ⟨hUo_open, hUo_dense⟩ := open_dense_not_le_hyperplane hn (holTangent r 0) hfinH
    refine ⟨{S : Gr (n + 1 - n) n | ¬ (S.subspace ≤ holTangent r 0)}, hUo_open, hUo_dense,
      fun S _ => admissiblePlane_top_self S, ?_⟩
    intro S hSU
    change ¬ (S.subspace ≤ holTangent r 0) at hSU
    have hex_w : ∃ w ∈ S.subspace, w ∉ holTangent r 0 := by
      by_contra h
      apply hSU
      intro w hw
      exact Classical.not_not.mp fun hwn => h ⟨w, hw, hwn⟩
    obtain ⟨w, hwS, hwH⟩ := hex_w
    have hw0 : w ≠ 0 := fun h => hwH (h ▸ (holTangent r 0).zero_mem)
    let L : Gr 1 n := ⟨S.subspace, by rw [S.finrank_eq]; omega⟩
    have hVS : (⊤ : SetGerm0 n) ⊓ SetGerm.ofSet (S : Set (Cn n)) =
        SetGerm.ofSet (L : Set (Cn n)) := top_inf_eq _
    rw [sliceContact_of_inter_eq_line (cplx r) L hVS]
    have hspanL : Submodule.span ℂ ({w} : Set (Cn n)) = L.subspace :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwS))
        (by rw [finrank_span_singleton hw0, L.finrank_eq])
    have hratio_eq : ∀ γ : ℂ → Cn n,
        IsBranchParam (SetGerm.ofSet (L : Set (Cn n))) γ →
        branchContactRatio (cplx r) γ = 1 := by
      intro γ hγ
      have hγ' : IsBranchParam (SetGerm.ofSet (Submodule.span ℂ ({w} : Set (Cn n)) : Set (Cn n))) γ := by
        change IsBranchParam (SetGerm.ofSet (L.subspace : Set (Cn n))) γ at hγ
        rwa [hspanL]
      obtain ⟨δ, ψ, hδ, hψ_diff, hψ0, hψ_nc, heq_nhd⟩ :=
        isBranchParam_span_singleton_factor hw0 hγ'
      have hψ_hol : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ ψ U :=
        ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ, hψ_diff⟩
      have hord_ψ_pos : (1 : ℕ∞) ≤ ord ψ := by
        rw [ord_complex_eq]
        exact one_le_ordScalar_of_eq_zero hψ0
      have hord_ψ_lt : ord ψ < ⊤ :=
        ord_lt_top_of_holomorphic_nonconst hδ hψ_diff
          (fun h0 => hψ_nc (h0.mono fun _ hx => by simpa [hψ0] using hx))
      obtain ⟨d, hd_eq⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hord_ψ_lt)
      have hd_pos : 1 ≤ d := by
        have : (1 : ℕ∞) ≤ (d : ℕ∞) := hd_eq ▸ hord_ψ_pos
        exact_mod_cast this
      have hord_γ : ord γ = (d : ℕ∞) := by
        rw [ord_congr_cn heq_nhd, ord_cn_eq]
        have hex_i : ∃ i : Fin n, w i ≠ 0 := by
          by_contra h
          apply hw0
          apply Cn.ext
          intro i
          exact Classical.not_not.mp fun hi => h ⟨i, hi⟩
        obtain ⟨i₀, hi₀⟩ := hex_i
        have hψ_sm : SmoothNear ψ 0 :=
          ⟨disc δ, isOpen_disc δ, zero_mem_disc.mpr hδ,
            (hψ_diff.contDiffOn (isOpen_disc δ)).restrict_scalars ℝ⟩
        apply le_antisymm
        · refine le_trans (iInf_le _ i₀) ?_
          have heq_i : (fun ζ : ℂ => (ψ ζ • w) i₀) = fun ζ : ℂ => w i₀ * ψ ζ := by
            funext ζ; simp [smul_eq_mul, mul_comm]
          change ord (fun ζ : ℂ => (ψ ζ • w) i₀) ≤ (d : ℕ∞)
          rw [heq_i, (ordProps.2.2.2.1 hψ_sm (SmoothNear.of_contDiff contDiff_const 0)).2 hi₀]
          exact hd_eq.symm.le
        · refine le_iInf fun i => ?_
          by_cases hwi : w i = 0
          · have heq0 : (fun ζ : ℂ => (ψ ζ • w) i) = 0 := by
              funext ζ; simp [hwi]
            rw [heq0, ordScalar_zero]
            exact le_top
          · have heq_i : (fun ζ : ℂ => (ψ ζ • w) i) = fun ζ : ℂ => w i * ψ ζ := by
              funext ζ; simp [smul_eq_mul, mul_comm]
            change (d : ℕ∞) ≤ ord (fun ζ : ℂ => (ψ ζ • w) i)
            rw [heq_i, (ordProps.2.2.2.1 hψ_sm (SmoothNear.of_contDiff contDiff_const 0)).2 hwi]
            exact hd_eq.le
      let ray : ℂ → Cn n := fun ζ => ζ • w
      have hray_sm : SmoothNear (cplx r ∘ ray) 0 := by
        let rayL : ℂ →L[ℝ] Cn n := ((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ
        have hcont : Continuous rayL := rayL.continuous
        refine ⟨rayL ⁻¹' U₀, hr.isOpen.preimage hcont, by simpa [rayL] using h0U, ?_⟩
        exact hr.smooth.cplx.comp rayL.contDiff.contDiffOn (fun ζ hζ => hζ)
      have hdz_ne : dAt (cplx r) 0 w ≠ 0 := by
        simpa [mem_holTangent] using hwH
      have hord_ray : ord (cplx r ∘ ray) = 1 := by
        apply le_antisymm
        · change ordScalar (fun ζ : ℂ => cplx r (ζ • w)) ≤ ((1 + 0 : ℕ) : ℕ∞)
          refine ordScalar_le_of_ne_zero (u := 1) (w := 0) ?_
          simpa [(dzDir_ray_eq hr h0U w).1] using hdz_ne
        · rw [ord_complex_eq]
          exact one_le_ordScalar_of_eq_zero (by simp [ray, cplx, hr0])
      have hcomp_ev : (cplx r ∘ γ) =ᶠ[𝓝 (0 : ℂ)] (cplx r ∘ ray) ∘ ψ :=
        heq_nhd.mono fun ζ hζ => by simp [Function.comp, hζ, ray]
      have hord_comp : ord (cplx r ∘ γ) = (d : ℕ∞) := by
        rw [ord_congr_complex hcomp_ev,
          (ordProps.2.2.2.2.1 hψ_hol hψ0 hd_pos hd_eq.symm).1 hray_sm, hord_ray, mul_one]
      unfold branchContactRatio
      rw [hord_comp, hord_γ]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top d)
    have hγ₀ : IsBranchParam (SetGerm.ofSet (L : Set (Cn n))) (fun ζ : ℂ => ζ • w) := by
      have hray := isBranchParam_linear_ray hw0
      change IsBranchParam (SetGerm.ofSet (L.subspace : Set (Cn n))) (fun ζ : ℂ => ζ • w)
      rw [← hspanL]
      exact hray
    rw [componentContact_eq_of_const hγ₀ (fun γ hγ => (hratio_eq γ hγ).trans (hratio_eq _ hγ₀).symm)]
    exact hratio_eq _ hγ₀
  exact ⟨step1, step2_3, step4⟩

end Catlin.C87.W6
