import Mathlib
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Lem51
import Catlin.C84.W2a.PullbackClasses
import Catlin.C84.W2a.AclassComp
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W1a.BoundarySystemPullback

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

private theorem isBiholomorphOn_of_mem_kmaps {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Λ.kmaps) :
    IsBiholomorphOn Φ Set.univ Set.univ ∧ Φ 0 = 0 := by
  let W : W2.CnWeight n := W2.CnWeight.ofWeight hfin
  have hΦW : Φ ∈ W.kmaps := by rwa [W2.CnWeight.kmaps_ofWeight]
  obtain ⟨hBij, hInvW⟩ := (lem51 W).2 Φ hΦW
  have hInv : kmapInvCn Φ ∈ Λ.kmaps := by rwa [W2.CnWeight.kmaps_ofWeight] at hInvW
  refine ⟨⟨isOpen_univ, isOpen_univ, (Kmaps.differentiable hΦ).differentiableOn,
    Set.mapsTo_univ Φ Set.univ, kmapInvCn Φ, (Kmaps.differentiable hInv).differentiableOn,
    Set.mapsTo_univ (kmapInvCn Φ) Set.univ,
    fun w _ => kmapInvCn_apply_self hBij w,
    fun z _ => apply_kmapInvCn_self hBij z⟩, W.map_zero_of_mem_kmaps hΦW⟩

private theorem hclass_pullback_kmaps {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Λ.kmaps) :
    (∀ {t : ℝ} {f : Cn n → ℂ}, f ∈ HclassFn Λ.recip t → (f ∘ Φ) ∈ HclassFn Λ.recip t) ∧
    (∀ {s : ℝ} {L : VField n},
      L ∈ HclassVF10 Λ.recip s → VField.pullback Φ L ∈ HclassVF10 Λ.recip s) := by
  let Ls : W2.ParamWeight n := W2.ParamWeight.ofWeight hfin zero_lt_one
  have hrec : Ls.recip = Λ.recip := W2.ParamWeight.recip_ofWeight hfin zero_lt_one
  let F : Cn n × Cn 0 → Cn n := fun x => Φ x.1
  have hF_slice : paramSlice F 0 = Φ := rfl
  have hF : F ∈ Ls.kmaps 0 :=
    (mem_KmapsParam_zero_iff Ls.base.recip_pos Ls.eps F).mpr
      (by rw [hF_slice]; change Φ ∈ Kmaps Ls.recip; rwa [hrec])
  have hpull := W2.pullbackClasses Ls hF
  refine ⟨?_, ?_⟩
  · intro t f hf
    let fP : Cn n × Cn 0 → ℂ := fun x => f x.1
    have hfP : fP ∈ Ls.hclassFn 0 t :=
      (mem_HclassParamFn_zero_iff Ls.recip Ls.eps t fP).mpr
        (by change f ∈ HclassFn Ls.recip t; rwa [hrec])
    have hcomp := (mem_HclassParamFn_zero_iff Ls.recip Ls.eps t _).mp (hpull.1 t fP hfP)
    rwa [hrec] at hcomp
  · intro s L hL l
    let LP : Cn n × Cn 0 → Cn n := fun x => L x.1
    have hLP : ∀ j : Fin n, (fun x => LP x j) ∈ Ls.hclassFn 0 (Ls.recip j - s) := by
      intro j
      refine (mem_HclassParamFn_zero_iff Ls.recip Ls.eps (Ls.recip j - s) _).mpr ?_
      change L.coeff j ∈ HclassFn Ls.recip (Ls.recip j - s)
      rw [hrec]
      exact hL j
    obtain ⟨hb_eq, hb_mem⟩ := hpull.2 s LP hLP
    have hbl := (mem_HclassParamFn_zero_iff Ls.recip Ls.eps (Ls.recip l - s) _).mp (hb_mem l)
    rw [hrec] at hbl
    convert hbl using 1
    funext w
    exact hb_eq 0 w l

/-- [c84:lem:5.2] For finite `Λ ∈ Γ_n` with `λ_1 = 1` and `λ_2 = ⋯ = λ_{p+1} = 2`, pull-back by
`Φ ∈ 𝒦(Λ)` preserves `ℋ_{p,n-v}(Λ)` and pull-back by a biholomorphism `Φ` near `0` with
`Φ_i ∈ 𝒜(1/λ_i; Λ)` preserves `𝒜_{p,n-v}(Λ)`, keeping the commutator multitype, `c_{v+1}`, and
plurisubharmonicity of `r_1`. -/
theorem lem52 {n p v : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite) (hbase : HasBaseWeights p Λ) :
    (∀ B : BoundarySystem n Set.univ 0 p v, B ∈ HomogeneousSystem p v Λ →
      ∀ Φ ∈ Λ.kmaps, ∃ B' : BoundarySystem n Set.univ 0 p v,
        B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
        B' ∈ HomogeneousSystem p v Λ ∧
        commutatorMultitype B' = commutatorMultitype B ∧
        (∀ _ : v < n,
          B'.toBoundaryData.cStar Set.univ p v 0 = B.toBoundaryData.cStar Set.univ p v 0) ∧
        (IsPshOn Set.univ B.r1 → IsPshOn Set.univ B'.r1)) ∧
    (∀ (U V : Set (Cn n)) (B : BoundarySystem n U 0 p v), B ∈ AclassSystem U p v Λ →
      ∀ Φ : Cn n → Cn n,
        IsBiholomorphOn Φ V U →
        (0 : Cn n) ∈ V →
        (∀ i : Fin n, (fun z => Φ z i) ∈ Aclass Λ.recip (Λ.recip i)) →
        ∃ B' : BoundarySystem n V 0 p v,
          B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
          B' ∈ AclassSystem V p v Λ ∧
          commutatorMultitype B' = commutatorMultitype B ∧
          (∀ _ : v < n,
            B'.toBoundaryData.cStar V p v 0 = B.toBoundaryData.cStar U p v 0) ∧
          (IsPshOn U B.r1 → IsPshOn V B'.r1)) := by
  -- Step 1: In both cases `Φ(0) = 0` and `Φ` is a biholomorphism near `0` (case (a): Lemma 5.1(ii)),
  -- so `Φ^* B` is a boundary system about `0` with the same `c_k` and `c*_{v+1}` (`BoundarySystem.pullback`).
  have step1 :
      (∀ Φ ∈ Λ.kmaps, IsBiholomorphOn Φ Set.univ Set.univ ∧ Φ 0 = 0) ∧
      (∀ (U V : Set (Cn n)) (Φ : Cn n → Cn n),
        IsBiholomorphOn Φ V U → (0 : Cn n) ∈ V →
        (∀ i : Fin n, (fun z => Φ z i) ∈ Aclass Λ.recip (Λ.recip i)) → Φ 0 = 0) ∧
      (∀ (U V : Set (Cn n)) (B : BoundarySystem n U 0 p v) (Φ : Cn n → Cn n),
        IsBiholomorphOn Φ V U → (0 : Cn n) ∈ V → Φ 0 = 0 →
        ∃ B' : BoundarySystem n V 0 p v,
          B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
          commutatorMultitype B' = commutatorMultitype B ∧
          (∀ _ : v < n,
            B'.toBoundaryData.cStar V p v 0 = B.toBoundaryData.cStar U p v 0)) := by
    refine ⟨fun Φ hΦ => isBiholomorphOn_of_mem_kmaps hfin hΦ, ?_, ?_⟩
    · intro U V Φ hBi h0V hΦA
      let W : W2.CnWeight n := W2.CnWeight.ofWeight hfin
      have hrec : W.recip = Λ.recip := W2.CnWeight.recip_ofWeight hfin
      have h0A : (0 : Cn n → ℂ) ∈ Aclass W.recip 0 := zero_mem_Aclass W.recip 0
      exact ((W2.AclassComp W h0A).1 Φ ⟨V, hBi.isOpen_source, h0V, hBi.differentiableOn⟩
        fun k => by rw [hrec]; exact hΦA k).1
    · intro U V B Φ hBi h0V hΦ0
      exact (BoundarySystem.pullback B hBi h0V hΦ0).2.2
  -- Step 2: (a) `r_k ∘ Φ ∈ ℋ(1/λ_k; Λ)` and the coefficients of `Φ^* L_i` lie in
  -- `ℋ(1/λ_j - 1/λ_i; Λ)` (`W2.pullbackClasses` with `N = 0`, `s = 1/λ_i`).
  have step2 :
      ∀ (B B' : BoundarySystem n Set.univ 0 p v),
        B ∈ HomogeneousSystem p v Λ →
        ∀ Φ ∈ Λ.kmaps,
          B'.toBoundaryData = B.toBoundaryData.pullback Φ →
          B' ∈ HomogeneousSystem p v Λ := by
    intro B B' hB Φ hΦ hB'_data
    obtain ⟨hr0, hrk, hLi⟩ := (isHomogRelativeTo_univ_iff Λ B).mp hB.2
    obtain ⟨hfn, hvf⟩ := hclass_pullback_kmaps hfin hΦ
    have hr'_eq : ∀ k : Fin n, cplx (B'.r k) = cplx (B.r k) ∘ Φ := by
      intro k
      rw [congrArg BoundaryData.r hB'_data]
      rfl
    have hL'_eq : ∀ i : Fin n, B'.L i = VField.pullback Φ (B.L i) := by
      intro i
      rw [congrArg BoundaryData.L hB'_data]
      rfl
    have hr0' : cplx (B'.r ⟨0, B'.hn⟩) ∈ HclassFn Λ.recip (Λ.recip ⟨0, B'.hn⟩) := by
      rw [hr'_eq]
      exact hfn hr0
    have hrk' : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        cplx (B'.r k) ∈ HclassFn Λ.recip (Λ.recip k) := by
      intro k hk1 hkv
      rw [hr'_eq]
      exact hfn (hrk k hk1 hkv)
    have hLi' : ∀ i : Fin n, 1 ≤ i.val → i.val < v →
        B'.L i ∈ HclassVF10 Λ.recip (Λ.recip i) := by
      intro i hi1 hiv
      rw [hL'_eq]
      exact hvf (hLi i hi1 hiv)
    refine ⟨⟨hbase, HclassFn_subset_Aclass _ _ hr0',
      fun k hk1 hkv => HclassFn_subset_Aclass _ _ (hrk' k hk1 hkv)⟩,
      (isHomogRelativeTo_univ_iff Λ B').mpr ⟨hr0', hrk', hLi'⟩⟩
  -- Step 3: (b) `r_k ∘ Φ ∈ 𝒜(1/λ_k; Λ)` (`W2.AclassComp`).
  have step3 :
      ∀ (U V : Set (Cn n)) (B : BoundarySystem n U 0 p v) (B' : BoundarySystem n V 0 p v),
        B ∈ AclassSystem U p v Λ →
        ∀ Φ : Cn n → Cn n,
          IsBiholomorphOn Φ V U → (0 : Cn n) ∈ V →
          (∀ i : Fin n, (fun z => Φ z i) ∈ Aclass Λ.recip (Λ.recip i)) →
          B'.toBoundaryData = B.toBoundaryData.pullback Φ →
          B' ∈ AclassSystem V p v Λ := by
    intro U V B B' hB Φ hBi h0V hΦA hB'_data
    let W : W2.CnWeight n := W2.CnWeight.ofWeight hfin
    have hrec : W.recip = Λ.recip := W2.CnWeight.recip_ofWeight hfin
    have hdiff : ∃ V₀ : Set (Cn n), IsOpen V₀ ∧ (0 : Cn n) ∈ V₀ ∧ DifferentiableOn ℂ Φ V₀ :=
      ⟨V, hBi.isOpen_source, h0V, hBi.differentiableOn⟩
    have hΦW : ∀ k : Fin n, (fun z => Φ z k) ∈ Aclass W.recip (W.recip k) :=
      fun k => by rw [hrec]; exact hΦA k
    have hcompA : ∀ {t : ℝ} {f : Cn n → ℂ}, f ∈ Aclass Λ.recip t → (f ∘ Φ) ∈ Aclass Λ.recip t := by
      intro t f hf
      have hfW : f ∈ Aclass W.recip t := by rwa [hrec]
      have hres := ((W2.AclassComp W hfW).1 Φ hdiff hΦW).2
      rwa [hrec] at hres
    have hr'_eq : ∀ k : Fin n, cplx (B'.r k) = cplx (B.r k) ∘ Φ := by
      intro k
      rw [congrArg BoundaryData.r hB'_data]
      rfl
    refine ⟨hbase, ?_, ?_⟩
    · rw [hr'_eq]
      exact hcompA hB.2.1
    · intro k hk1 hkv
      rw [hr'_eq]
      exact hcompA (hB.2.2 k hk1 hkv)
  -- Step 4: Plurisubharmonicity of `r_1 ∘ Φ` under pull-back by a biholomorphism.
  have step4 :
      ∀ {U V : Set (Cn n)} {Φ : Cn n → Cn n} {r : Cn n → ℝ},
        IsBiholomorphOn Φ V U → IsPshOn U r → IsPshOn V (r ∘ Φ) := by
    intro U V Φ r hBi hr
    obtain ⟨hV, hU, hΦd, hMaps, Ψ, hΨd, hMapsΨ, hLeft, hRight⟩ := hBi
    have hBi' : IsBiholomorphOn Φ V U := ⟨hV, hU, hΦd, hMaps, Ψ, hΨd, hMapsΨ, hLeft, hRight⟩
    have hΦ_c2 : ContDiffOn ℝ 2 Φ V :=
      (hΦd.contDiffOn_real hV le_rfl).of_le (by simp)
    refine ⟨hr.1.comp hΦ_c2 hMaps, fun w hw ξ => ?_⟩
    let X : VField n := fun _ => ξ
    let Y : VField n := VField.pullback Ψ X
    have hYX : VField.pullback Φ Y w = ξ :=
      VField.pullback_inv_cancel hV hU hΦd hΨd hMaps hMapsΨ hLeft hRight X hw
    have hrc2 : ContDiffAt ℝ 2 (cplx r) (Φ w) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hr.1).contDiffAt (hU.mem_nhds (hMaps hw))
    have hddbar : LeviForm (r ∘ Φ) w ξ ξ = LeviForm r (Φ w) (Y (Φ w)) (Y (Φ w)) := by
      calc LeviForm (r ∘ Φ) w ξ ξ
          = leviAt (cplx r ∘ Φ) w (VField.pullback Φ Y w) (VField.pullback Φ Y w) := by
              rw [hYX]; rfl
        _ = CVField.ddbar (cplx r ∘ Φ)
              (CVField.pullback Φ (CVField.ofHol Y))
              (CVField.pullback Φ (CVField.ofBar Y)) w := by
              rw [CVField.pullback_ofHol, CVField.pullback_ofBar, CVField.ddbar_ofHol_ofBar]
        _ = CVField.ddbar (cplx r) (CVField.ofHol Y) (CVField.ofBar Y) (Φ w) :=
              CVField.pullback_ddbar hBi' (CVField.ofHol Y) (CVField.ofBar Y) hw hrc2
        _ = LeviForm r (Φ w) (Y (Φ w)) (Y (Φ w)) :=
              CVField.ddbar_ofHol_ofBar (cplx r) Y Y (Φ w)
    rw [hddbar]
    exact hr.2 (Φ w) (hMaps hw) (Y (Φ w))
  refine ⟨?_, ?_⟩
  · intro B hB Φ hΦ
    obtain ⟨hBi, hΦ0⟩ := step1.1 Φ hΦ
    obtain ⟨B', hB'_data, hB'_mt, hB'_cStar⟩ :=
      step1.2.2 Set.univ Set.univ B Φ hBi (Set.mem_univ 0) hΦ0
    have hr1 : B'.r1 = B.r1 ∘ Φ := by
      unfold BoundarySystem.r1
      rw [congrArg BoundaryData.r hB'_data]
      rfl
    exact ⟨B', hB'_data, step2 B B' hB Φ hΦ hB'_data, hB'_mt, hB'_cStar,
      fun hpsh => hr1 ▸ step4 hBi hpsh⟩
  · intro U V B hB Φ hBi h0V hΦA
    have hΦ0 : Φ 0 = 0 := step1.2.1 U V Φ hBi h0V hΦA
    obtain ⟨B', hB'_data, hB'_mt, hB'_cStar⟩ :=
      step1.2.2 U V B Φ hBi h0V hΦ0
    have hr1 : B'.r1 = B.r1 ∘ Φ := by
      unfold BoundarySystem.r1
      rw [congrArg BoundaryData.r hB'_data]
      rfl
    exact ⟨B', hB'_data, step3 U V B B' hB Φ hBi h0V hΦA hB'_data, hB'_mt, hB'_cStar,
      fun hpsh => hr1 ▸ step4 hBi hpsh⟩

end Catlin.C84
