import Mathlib
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W2a.Conventions

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin

namespace Catlin.C84.BoundarySystem

private theorem contDiffOn_cplx {n : ℕ} {U : Set (Cn n)} {r : Cn n → ℝ}
    (hr : ContDiffOn ℝ ∞ r U) : ContDiffOn ℝ ∞ (cplx r) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hr

private theorem bracket_smoothOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    (X.bracket Y).SmoothOn U := by
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  constructor
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hX.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.hol U).mp hY.1 k)).sub
      (hY.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 k))
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hXc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.bar U).mp hY.2 k)).sub
      (hYc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.bar U).mp hX.2 k))

private theorem evalListD_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U) :
    ContDiffOn ℝ ∞ (evalListD f Ls) U := by
  induction Ls with
  | nil => exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · have hL : L.SmoothOn U := hLs L (by simp)
        have hM : M.SmoothOn U := hLs M (by simp)
        have hbr : (L.bracket M).SmoothOn U := bracket_smoothOn hU hL hM
        have hhol := (VField.contDiffOn_iff_coeff (L.bracket M).hol U).mp hbr.1
        change ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n, dz k f z * (L.bracket M).hol z k) U
        exact ContDiffOn.sum fun k _ => (hf.dz hU k).mul (hhol k)
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [evalListD_cons_of_two_le f L hlen]
        exact (hLs L (by simp)).apply_contDiffOn hU
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

private theorem evalListD_pullback {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ V U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U)
    {w : Cn n} (hw : w ∈ V) :
    evalListD (f ∘ Φ) (Ls.map (CVField.pullback Φ)) w = evalListD f Ls (Φ w) := by
  induction Ls generalizing w with
  | nil => rfl
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · rfl
    · rcases tail with _ | ⟨N, tail'⟩
      · simp only [_root_.List.map_cons, _root_.List.map_nil, evalListD_pair]
        have hL : L.SmoothOn U := hLs L (by simp)
        have hM : M.SmoothOn U := hLs M (by simp)
        have hbr := (CVField.pullback_bracket hΦ hL hM hw).1
        have hEq : CVField.d (f ∘ Φ) ((CVField.pullback Φ L).bracket (CVField.pullback Φ M)) w =
            CVField.d (f ∘ Φ) (CVField.pullback Φ (L.bracket M)) w := by
          simp only [CVField.d, hbr]
        rw [hEq]
        exact CVField.pullback_d hΦ (L.bracket M) hw
          ((hf.contDiffAt (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hw))).differentiableAt (by simp))
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        have hlen_map : 2 ≤ ((M :: N :: tail').map (CVField.pullback Φ)).length := by simp
        change evalListD (f ∘ Φ)
            (CVField.pullback Φ L :: (M :: N :: tail').map (CVField.pullback Φ)) w =
          evalListD f (L :: M :: N :: tail') (Φ w)
        rw [evalListD_cons_of_two_le (f ∘ Φ) (CVField.pullback Φ L) hlen_map,
          evalListD_cons_of_two_le f L hlen]
        have hrest : ∀ K ∈ (M :: N :: tail'), K.SmoothOn U :=
          fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK)
        have hev : evalListD (f ∘ Φ) ((M :: N :: tail').map (CVField.pullback Φ)) =ᶠ[nhds w]
            (evalListD f (M :: N :: tail') ∘ Φ) := by
          filter_upwards [hΦ.isOpen_source.mem_nhds hw] with y hy
          exact ih hrest hy
        rw [CVField.apply_congr_of_eventuallyEq _ hev]
        have htail_smooth : ContDiffOn ℝ ∞ (evalListD f (M :: N :: tail')) U :=
          evalListD_contDiffOn hΦ.isOpen_target hf hrest
        exact CVField.pullback_apply hΦ L hw
          ((htail_smooth.contDiffAt (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hw))).differentiableAt
            (by simp))

private theorem realize_pullback {n : ℕ} (Φ : Cn n → Cn n) (X : Fin n → VField n)
    (u : Word n) :
    Word.realize (fun j => VField.pullback Φ (X j)) u =
      (Word.realize X u).map (CVField.pullback Φ) := by
  induction u with
  | nil => rfl
  | cons xb tail ih =>
    rcases xb with ⟨j, b⟩
    cases b <;> simp [Word.realize_cons, ih]

private theorem realizeWith_pullback {n : ℕ} (Φ : Cn n → Cn n) (X : Fin n → VField n)
    (k : Fin n) (X₀ : VField n) (u : Word n) :
    Word.realizeWith (fun j => VField.pullback Φ (X j)) k (VField.pullback Φ X₀) u =
      (Word.realizeWith X k X₀ u).map (CVField.pullback Φ) := by
  unfold Word.realizeWith
  have hupd : Function.update (fun j => VField.pullback Φ (X j)) k (VField.pullback Φ X₀) =
      fun j => VField.pullback Φ (Function.update X k X₀ j) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hupd, realize_pullback]

private theorem smoothOn_of_mem_realize {n : ℕ} {U : Set (Cn n)} {X : Fin n → VField n}
    {u : Word n} (hu : ∀ x ∈ u, ContDiffOn ℝ ∞ (X x.1) U)
    {Z : CVField n} (hZ : Z ∈ Word.realize X u) : Z.SmoothOn U := by
  rcases _root_.List.mem_map.mp hZ with ⟨⟨j, b⟩, hmem, rfl⟩
  have hj : ContDiffOn ℝ ∞ (X j) U := hu (j, b) hmem
  cases b
  · exact ⟨hj, contDiffOn_const⟩
  · exact ⟨contDiffOn_const, hj⟩

private def submoduleLinearEquiv {n : ℕ} (e : Cn n ≃ₗ[ℂ] Cn n)
    (S₁ S₂ : Submodule ℂ (Cn n)) (hS : ∀ v : Cn n, v ∈ S₁ ↔ e v ∈ S₂) : S₁ ≃ₗ[ℂ] S₂ where
  toFun x := ⟨e x.1, (hS x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (hS (e.symm y.1)).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (map_add e x₁.1 x₂.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)

private theorem leviRank_comp_biholo {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    {w₀ z₀ : Cn n} {r : Cn n → ℝ}
    (hΦ : IsBiholomorphOn Φ V U) (hw₀ : w₀ ∈ V) (hΦ0 : Φ w₀ = z₀)
    (hr : ContDiffOn ℝ ∞ r U) :
    leviRank (r ∘ Φ) w₀ = leviRank r z₀ := by
  have hΦ_diff : DifferentiableAt ℂ Φ w₀ :=
    hΦ.differentiableOn.differentiableAt (hΦ.isOpen_source.mem_nhds hw₀)
  have hr_Φ : ContDiffAt ℝ 2 (cplx r) (Φ w₀) :=
    ((contDiffOn_cplx hr).of_le (by simp)).contDiffAt
      (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hw₀))
  have hr_diff : DifferentiableAt ℝ (cplx r) (Φ w₀) := hr_Φ.differentiableAt (by norm_num)
  let e : Cn n ≃ₗ[ℂ] Cn n :=
    LinearEquiv.ofBijective (fderiv ℂ Φ w₀).toLinearMap (hΦ.bijective_fderiv hw₀)
  have he_apply : ∀ v : Cn n, e v = fderiv ℂ Φ w₀ v := fun _ => rfl
  have htan : ∀ v : Cn n, v ∈ holTangent (r ∘ Φ) w₀ ↔ e v ∈ holTangent r z₀ := by
    intro v
    rw [mem_holTangent, mem_holTangent, ← hΦ0, he_apply v]
    exact Iff.of_eq (congrArg (· = 0) (dAt_comp_holomorphic hr_diff hΦ_diff v))
  have hlevi : ∀ v u : Cn n, LeviForm (r ∘ Φ) w₀ v u = LeviForm r z₀ (e v) (e u) := by
    intro v u
    unfold LeviForm
    rw [he_apply, he_apply, ← hΦ0]
    exact leviAt_comp_holomorphic hΦ.isOpen_source hΦ.differentiableOn hw₀ hr_Φ v u
  have hnull : ∀ v : Cn n, v ∈ leviNull (r ∘ Φ) w₀ ↔ e v ∈ leviNull r z₀ := by
    intro v
    rw [mem_leviNull_iff, mem_leviNull_iff, htan v]
    refine and_congr_right fun _ => ⟨fun hv η hη => ?_, fun hev u hu => ?_⟩
    · have hu : e.symm η ∈ holTangent (r ∘ Φ) w₀ :=
        (htan (e.symm η)).mpr (by rw [e.apply_symm_apply]; exact hη)
      have h0 := hv (e.symm η) hu
      rwa [hlevi v (e.symm η), e.apply_symm_apply] at h0
    · rw [hlevi v u]
      exact hev (e u) ((htan u).mp hu)
  rw [leviRank, leviRank,
    (submoduleLinearEquiv e _ _ htan).finrank_eq,
    (submoduleLinearEquiv e _ _ hnull).finrank_eq]

private theorem isLocalDefining_comp_biholo {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    {r : Cn n → ℝ} (hΦ : IsBiholomorphOn Φ V U) (hr : IsLocalDefining U r) :
    IsLocalDefining V (r ∘ Φ) where
  isOpen := hΦ.isOpen_source
  smooth := hr.smooth.comp (hΦ.differentiableOn.contDiffOn_real hΦ.isOpen_source le_rfl)
    hΦ.mapsTo
  dr_ne := by
    intro w hw h0
    apply hr.dr_ne (Φ w) (hΦ.mapsTo hw)
    ext u
    have hr_at : DifferentiableAt ℝ r (Φ w) :=
      (hr.smooth.contDiffAt (hr.isOpen.mem_nhds (hΦ.mapsTo hw))).differentiableAt (by simp)
    have hΦ_at : DifferentiableAt ℂ Φ w :=
      hΦ.differentiableOn.differentiableAt (hΦ.isOpen_source.mem_nhds hw)
    have hcomp : HasFDerivAt (r ∘ Φ)
        ((fderiv ℝ r (Φ w)).comp ((fderiv ℂ Φ w).restrictScalars ℝ)) w :=
      hr_at.hasFDerivAt.comp w (hΦ_at.hasFDerivAt.restrictScalars ℝ)
    let v : Cn n := clmInv (fderiv ℂ Φ w) u
    have hv : fderiv ℂ Φ w v = u := apply_clmInv (hΦ.bijective_fderiv hw) u
    have hval : fderiv ℝ (r ∘ Φ) w v = fderiv ℝ r (Φ w) (fderiv ℂ Φ w v) :=
      congrArg (fun L : Cn n →L[ℝ] ℝ => L v) hcomp.fderiv
    rw [h0, zero_apply, hv] at hval
    exact hval.symm

private theorem isOpen_inter_preimage_of_biholo {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ V U) {U' : Set (Cn n)} (hU' : IsOpen U') :
    IsOpen (V ∩ Φ ⁻¹' U') := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hyV, hyU'⟩
  have hΦ_at : DifferentiableAt ℂ Φ y :=
    hΦ.differentiableOn.differentiableAt (hΦ.isOpen_source.mem_nhds hyV)
  exact Filter.inter_mem (hΦ.isOpen_source.mem_nhds hyV)
    (hΦ_at.continuousAt.preimage_mem_nhds (hU'.mem_nhds hyU'))

private theorem isBiholomorphOn_restrict_target {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ V U) {U' : Set (Cn n)} (hU' : IsOpen U') (hsub : U' ⊆ U) :
    IsBiholomorphOn Φ (V ∩ Φ ⁻¹' U') U' := by
  obtain ⟨hV, hU, hDiff, hMaps, Ψ, hΨ, hMapsΨ, hLeft, hRight⟩ := hΦ
  have hBi : IsBiholomorphOn Φ V U := ⟨hV, hU, hDiff, hMaps, Ψ, hΨ, hMapsΨ, hLeft, hRight⟩
  refine ⟨isOpen_inter_preimage_of_biholo hBi hU', hU',
    hDiff.mono Set.inter_subset_left, fun _ hy => hy.2,
    Ψ, hΨ.mono hsub, fun z hz => ⟨hMapsΨ (hsub hz), ?_⟩,
    fun y hy => hLeft y hy.1, fun z hz => hRight z (hsub hz)⟩
  show Φ (Ψ z) ∈ U'
  rw [hRight z (hsub hz)]
  exact hz

private theorem satisfiesTOn_pullback {n : ℕ} {V U S' S : Set (Cn n)} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ V U) (hS'V : S' ⊆ V) (hMapsS : Set.MapsTo Φ S' S)
    {D : BoundaryData n} {p μ : ℕ} (hn : 0 < n)
    (hr0 : ContDiffOn ℝ ∞ (D.r ⟨0, hn⟩) U)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ContDiffOn ℝ ∞ (D.r k) U)
    {X : VField n} (hX : D.SatisfiesTOn p μ hn S X) :
    (D.pullback Φ).SatisfiesTOn p μ hn S' (VField.pullback Φ X) := by
  refine ⟨fun w hw => ?_, fun j hj1 hjp w hw => ?_, fun k hk1 hkμ w hw => ?_⟩
  · have hwV : w ∈ V := hS'V hw
    have hr_diff : DifferentiableAt ℝ (cplx (D.r ⟨0, hn⟩)) (Φ w) :=
      ((contDiffOn_cplx hr0).contDiffAt
        (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hwV))).differentiableAt (by simp)
    change (VField.pullback Φ X).apply (cplx (D.r ⟨0, hn⟩) ∘ Φ) w = 0
    rw [VField.pullback_apply hΦ X hwV hr_diff]
    exact hX.1 (Φ w) (hMapsS hw)
  · have hwV : w ∈ V := hS'V hw
    have hr_c2 : ContDiffAt ℝ 2 (cplx (D.r ⟨0, hn⟩)) (Φ w) :=
      ((contDiffOn_cplx hr0).of_le (by simp)).contDiffAt
        (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hwV))
    simp only [BoundaryData.pullback_L, ← CVField.pullback_ofHol, ← CVField.pullback_ofBar]
    change CVField.ddbar (cplx (D.r ⟨0, hn⟩) ∘ Φ)
      (CVField.pullback Φ (CVField.ofHol X))
      (CVField.pullback Φ (CVField.ofBar (D.L j))) w = 0
    rw [CVField.pullback_ddbar hΦ _ _ hwV hr_c2]
    exact hX.2.1 j hj1 hjp (Φ w) (hMapsS hw)
  · have hwV : w ∈ V := hS'V hw
    have hr_diff : DifferentiableAt ℝ (cplx (D.r k)) (Φ w) :=
      ((contDiffOn_cplx (hrk k hk1 hkμ)).contDiffAt
        (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hwV))).differentiableAt (by simp)
    change (VField.pullback Φ X).apply (cplx (D.r k) ∘ Φ) w = 0
    rw [VField.pullback_apply hΦ X hwV hr_diff]
    exact hX.2.2 k hk1 hkμ (Φ w) (hMapsS hw)

private theorem cStarENNReal_pullback_le {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    {w₀ z₀ : Cn n} (hΦ : IsBiholomorphOn Φ V U) (hw₀ : w₀ ∈ V) (hΦ0 : Φ w₀ = z₀)
    {D : BoundaryData n} {p μ : ℕ} (hn : 0 < n) (hμ : μ < n)
    (hr0 : ContDiffOn ℝ ∞ (D.r ⟨0, hn⟩) U)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ContDiffOn ℝ ∞ (D.r k) U)
    (hLj : ∀ j : Fin n, 1 ≤ j.val → j.val < μ → ContDiffOn ℝ ∞ (D.L j) U) :
    (D.pullback Φ).cStarENNReal V p μ w₀ ≤ D.cStarENNReal U p μ z₀ := by
  have hcond : 0 < n ∧ μ < n := ⟨hn, hμ⟩
  simp only [BoundaryData.cStarENNReal, hcond, and_self, ↓reduceDIte]
  apply sInf_le_sInf
  rintro t ⟨u, g, hord, hadm, hsec, hne, ht⟩
  let μIdx : Fin n := ⟨μ, hμ⟩
  let V' : Set (Cn n) := V ∩ Φ ⁻¹' g.nhd
  have hBi' : IsBiholomorphOn Φ V' g.nhd :=
    isBiholomorphOn_restrict_target hΦ g.isOpen_nhd g.nhd_subset
  have hw₀_V' : w₀ ∈ V' := ⟨hw₀, by show Φ w₀ ∈ g.nhd; rw [hΦ0]; exact g.mem_nhd⟩
  let g' : GermConvention n V w₀ :=
    { nhd := V'
      field := VField.pullback Φ g.field
      isOpen_nhd := hBi'.isOpen_source
      mem_nhd := hw₀_V'
      nhd_subset := Set.inter_subset_left
      smooth_field := VField.pullback_contDiffOn hBi' g.smooth_field }
  refine ⟨u, g', hord, ?_, ?_, ?_, ?_⟩
  · simpa [BoundaryData.pullback_c] using hadm
  · exact satisfiesTOn_pullback hΦ Set.inter_subset_left (fun _ hy => hy.2) hn hr0 hrk hsec
  · have hL_eq : (D.pullback Φ).L = fun j => VField.pullback Φ (D.L j) := rfl
    have hreal : Word.realizeWith (D.pullback Φ).L μIdx g'.field u =
        (Word.realizeWith D.L μIdx g.field u).map (CVField.pullback Φ) := by
      rw [hL_eq]
      exact realizeWith_pullback Φ D.L μIdx g.field u
    have hLs_smooth : ∀ K ∈ Word.realizeWith D.L μIdx g.field u, K.SmoothOn g.nhd := by
      intro K hK
      refine smoothOn_of_mem_realize (fun xb hxb => ?_) hK
      have hxb_ge : p + 1 ≤ xb.1.val := (hadm.1.2 xb hxb).1
      have hxb_le : xb.1.val ≤ μ := (hadm.1.2 xb hxb).2
      by_cases hj : xb.1 = μIdx
      · rw [hj, Function.update_self]
        exact g.smooth_field
      · rw [Function.update_of_ne hj]
        have hne_val : xb.1.val ≠ μ := fun h => hj (Fin.ext h)
        exact (hLj xb.1 (by omega) (by omega)).mono g.nhd_subset
    have heval : evalListD (cplx ((D.pullback Φ).r ⟨0, hn⟩))
        (Word.realizeWith (D.pullback Φ).L μIdx g'.field u) w₀ =
        evalListD (cplx (D.r ⟨0, hn⟩)) (Word.realizeWith D.L μIdx g.field u) z₀ := by
      rw [hreal]
      exact (evalListD_pullback hBi' ((contDiffOn_cplx hr0).mono g.nhd_subset)
        hLs_smooth hw₀_V').trans (by rw [hΦ0])
    rw [heval]
    exact hne
  · simpa [BoundaryData.pullback_c] using ht

private theorem evalListD_congr_on_open {n : ℕ} {W : Set (Cn n)} (hW : IsOpen W)
    {f₁ f₂ : Cn n → ℂ} (hf : ∀ y ∈ W, f₁ y = f₂ y)
    {Ls₁ Ls₂ : _root_.List (CVField n)}
    (hLs : _root_.List.Forall₂
      (fun Z₁ Z₂ => ∀ y ∈ W, Z₁.hol y = Z₂.hol y ∧ Z₁.bar y = Z₂.bar y) Ls₁ Ls₂) :
    ∀ y ∈ W, evalListD f₁ Ls₁ y = evalListD f₂ Ls₂ y := by
  induction hLs with
  | nil => intro _ _; rfl
  | @cons L₁ L₂ rest₁ rest₂ hL hrest ih =>
    cases hrest with
    | nil => intro _ _; rfl
    | @cons M₁ M₂ tail₁ tail₂ hM htail =>
      cases htail with
      | nil =>
        intro y hy
        simp only [evalListD_pair, CVField.d, dAt_def]
        have hf_ev : f₁ =ᶠ[nhds y] f₂ := by
          filter_upwards [hW.mem_nhds hy] with x hx
          exact hf x hx
        have hL_ev : L₁.hol =ᶠ[nhds y] L₂.hol ∧ L₁.bar =ᶠ[nhds y] L₂.bar :=
          ⟨by filter_upwards [hW.mem_nhds hy] with x hx; exact (hL x hx).1,
           by filter_upwards [hW.mem_nhds hy] with x hx; exact (hL x hx).2⟩
        have hM_ev : M₁.hol =ᶠ[nhds y] M₂.hol ∧ M₁.bar =ᶠ[nhds y] M₂.bar :=
          ⟨by filter_upwards [hW.mem_nhds hy] with x hx; exact (hM x hx).1,
           by filter_upwards [hW.mem_nhds hy] with x hx; exact (hM x hx).2⟩
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdz : dz k f₁ y = dz k f₂ y := dz_congr_of_eventuallyEq hf_ev k
        have hMc : M₁.hol.coeff k =ᶠ[nhds y] M₂.hol.coeff k := by
          filter_upwards [hM_ev.1] with x hx
          exact congrArg (fun v : Cn n => v k) hx
        have hLc : L₁.hol.coeff k =ᶠ[nhds y] L₂.hol.coeff k := by
          filter_upwards [hL_ev.1] with x hx
          exact congrArg (fun v : Cn n => v k) hx
        have h1 : L₁.apply (M₁.hol.coeff k) y = L₂.apply (M₂.hol.coeff k) y :=
          (cvfield_apply_eventuallyEq hL_ev hMc).eq_of_nhds
        have h2 : M₁.apply (L₁.hol.coeff k) y = M₂.apply (L₂.hol.coeff k) y :=
          (cvfield_apply_eventuallyEq hM_ev hLc).eq_of_nhds
        simp only [CVField.bracket, VField.ofCoeff_apply, hdz, h1, h2]
      | @cons N₁ N₂ tail₁' tail₂' _ _ =>
        have hlen₁ : 2 ≤ (M₁ :: N₁ :: tail₁').length := by simp
        have hlen₂ : 2 ≤ (M₂ :: N₂ :: tail₂').length := by simp
        intro y hy
        rw [evalListD_cons_of_two_le f₁ L₁ hlen₁, evalListD_cons_of_two_le f₂ L₂ hlen₂]
        have hL_ev : L₁.hol =ᶠ[nhds y] L₂.hol ∧ L₁.bar =ᶠ[nhds y] L₂.bar :=
          ⟨by filter_upwards [hW.mem_nhds hy] with x hx; exact (hL x hx).1,
           by filter_upwards [hW.mem_nhds hy] with x hx; exact (hL x hx).2⟩
        have hrest_ev : evalListD f₁ (M₁ :: N₁ :: tail₁') =ᶠ[nhds y]
            evalListD f₂ (M₂ :: N₂ :: tail₂') := by
          filter_upwards [hW.mem_nhds hy] with x hx
          exact ih x hx
        exact (cvfield_apply_eventuallyEq hL_ev hrest_ev).eq_of_nhds

private theorem satisfiesTOn_congr_on_open {n : ℕ} {W : Set (Cn n)} (hW : IsOpen W)
    {D₁ D₂ : BoundaryData n} {p μ : ℕ} (hn : 0 < n)
    (hr : ∀ k : Fin n, ∀ y ∈ W, D₁.r k y = D₂.r k y)
    (hL : ∀ j : Fin n, ∀ y ∈ W, D₁.L j y = D₂.L j y)
    {X : VField n} (h : D₁.SatisfiesTOn p μ hn W X) :
    D₂.SatisfiesTOn p μ hn W X := by
  have hr_ev : ∀ (k : Fin n) {y : Cn n}, y ∈ W → cplx (D₂.r k) =ᶠ[nhds y] cplx (D₁.r k) := by
    intro k y hy
    filter_upwards [hW.mem_nhds hy] with x hx
    exact congrArg Complex.ofReal (hr k x hx).symm
  refine ⟨fun y hy => ?_, fun j hj1 hjp y hy => ?_, fun k hk1 hkμ y hy => ?_⟩
  · have hev := hr_ev ⟨0, hn⟩ hy
    have hdz : ∀ m : Fin n, dz m (cplx (D₂.r ⟨0, hn⟩)) y = dz m (cplx (D₁.r ⟨0, hn⟩)) y :=
      fun m => dz_congr_of_eventuallyEq hev m
    simpa [VField.apply_def, hdz] using h.1 y hy
  · have hev := hr_ev ⟨0, hn⟩ hy
    have h2 : ∀ a b : Fin n,
        dz a (dzbar b (cplx (D₂.r ⟨0, hn⟩))) y = dz a (dzbar b (cplx (D₁.r ⟨0, hn⟩))) y := by
      intro a b
      refine dz_congr_of_eventuallyEq ?_ a
      filter_upwards [hev.eventually_nhds] with x hx
      exact dzbar_congr_of_eventuallyEq hx b
    simpa [CVField.ddbar_ofHol_ofBar, leviAt_def, h2, ← hL j y hy] using h.2.1 j hj1 hjp y hy
  · have hev := hr_ev k hy
    have hdz : ∀ m : Fin n, dz m (cplx (D₂.r k)) y = dz m (cplx (D₁.r k)) y :=
      fun m => dz_congr_of_eventuallyEq hev m
    simpa [VField.apply_def, hdz] using h.2.2 k hk1 hkμ y hy

private theorem cStarENNReal_congr_on_open {n : ℕ} {U : Set (Cn n)}
    {D₁ D₂ : BoundaryData n} (hc : D₁.c = D₂.c)
    (hr : ∀ k : Fin n, ∀ z ∈ U, D₁.r k z = D₂.r k z)
    (hL : ∀ j : Fin n, ∀ z ∈ U, D₁.L j z = D₂.L j z)
    (p μ : ℕ) (z₀ : Cn n) :
    D₁.cStarENNReal U p μ z₀ = D₂.cStarENNReal U p μ z₀ := by
  by_cases hcond : 0 < n ∧ μ < n
  · simp only [BoundaryData.cStarENNReal, hcond, and_self, ↓reduceDIte]
    congr 1
    ext t
    have hsub : ∀ {A B : BoundaryData n}, A.c = B.c →
        (∀ k : Fin n, ∀ z ∈ U, A.r k z = B.r k z) →
        (∀ j : Fin n, ∀ z ∈ U, A.L j z = B.L j z) →
        (∃ (u : Word n) (g : GermConvention n U z₀),
          u.IsOrdered ∧ u.IsAdmissible p ⟨μ, hcond.2⟩ A.c ∧
          A.IsSectionT U p μ hcond.1 z₀ g ∧
          evalListD (cplx (A.r ⟨0, hcond.1⟩)) (Word.realizeWith A.L ⟨μ, hcond.2⟩ g.field u) z₀ ≠ 0 ∧
          t = ENNReal.ofReal (u.cVal p ⟨μ, hcond.2⟩ A.c)) →
        (∃ (u : Word n) (g : GermConvention n U z₀),
          u.IsOrdered ∧ u.IsAdmissible p ⟨μ, hcond.2⟩ B.c ∧
          B.IsSectionT U p μ hcond.1 z₀ g ∧
          evalListD (cplx (B.r ⟨0, hcond.1⟩)) (Word.realizeWith B.L ⟨μ, hcond.2⟩ g.field u) z₀ ≠ 0 ∧
          t = ENNReal.ofReal (u.cVal p ⟨μ, hcond.2⟩ B.c)) := by
      rintro A B hcAB hrAB hLAB ⟨u, g, hord, hadm, hsec, hne, ht⟩
      refine ⟨u, g, hord, hcAB ▸ hadm, ?_, ?_, hcAB ▸ ht⟩
      · exact satisfiesTOn_congr_on_open g.isOpen_nhd hcond.1
          (fun k y hy => hrAB k y (g.nhd_subset hy))
          (fun j y hy => hLAB j y (g.nhd_subset hy)) hsec
      · have hrel : _root_.List.Forall₂
            (fun Z₁ Z₂ => ∀ y ∈ g.nhd, Z₁.hol y = Z₂.hol y ∧ Z₁.bar y = Z₂.bar y)
            (Word.realizeWith A.L ⟨μ, hcond.2⟩ g.field u)
            (Word.realizeWith B.L ⟨μ, hcond.2⟩ g.field u) := by
          unfold Word.realizeWith Word.realize
          rw [_root_.List.forall₂_map_right_iff, _root_.List.forall₂_map_left_iff]
          refine _root_.List.forall₂_same.mpr fun xb _ y hy => ?_
          have hupd : Function.update A.L ⟨μ, hcond.2⟩ g.field xb.1 y =
              Function.update B.L ⟨μ, hcond.2⟩ g.field xb.1 y := by
            by_cases hj : xb.1 = ⟨μ, hcond.2⟩
            · simp [hj]
            · simp [hj, hLAB xb.1 y (g.nhd_subset hy)]
          cases xb.2 <;> simp [hupd]
        have heq := evalListD_congr_on_open g.isOpen_nhd
          (fun y hy => congrArg Complex.ofReal (hrAB ⟨0, hcond.1⟩ y (g.nhd_subset hy)))
          hrel z₀ g.mem_nhd
        rwa [← heq]
    exact ⟨hsub hc hr hL,
      hsub hc.symm (fun k z hz => (hr k z hz).symm) (fun j z hz => (hL j z hz).symm)⟩
  · simp [BoundaryData.cStarENNReal, hcond]

private theorem cStar_pullback_eq {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    {w₀ z₀ : Cn n} (hΦ : IsBiholomorphOn Φ V U) (hw₀ : w₀ ∈ V) (hΦ0 : Φ w₀ = z₀)
    {D : BoundaryData n} {p μ : ℕ} (hn : 0 < n)
    (hr0 : ContDiffOn ℝ ∞ (D.r ⟨0, hn⟩) U)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ContDiffOn ℝ ∞ (D.r k) U)
    (hLj : ∀ j : Fin n, 1 ≤ j.val → j.val < μ → ContDiffOn ℝ ∞ (D.L j) U) :
    (D.pullback Φ).cStar V p μ w₀ = D.cStar U p μ z₀ := by
  unfold BoundaryData.cStar
  congr 1
  by_cases hμ : μ < n
  · have hle1 := cStarENNReal_pullback_le hΦ hw₀ hΦ0 hn hμ hr0 hrk hLj
    obtain ⟨hV, hU, hDiffΦ, hMapsΦ, Ψ, hDiffΨ, hMapsΨ, hLeft, hRight⟩ := hΦ
    have hBiΦ : IsBiholomorphOn Φ V U :=
      ⟨hV, hU, hDiffΦ, hMapsΦ, Ψ, hDiffΨ, hMapsΨ, hLeft, hRight⟩
    have hBiΨ : IsBiholomorphOn Ψ U V :=
      ⟨hU, hV, hDiffΨ, hMapsΨ, Φ, hDiffΦ, hMapsΦ, hRight, hLeft⟩
    have hz₀ : z₀ ∈ U := hΦ0 ▸ hMapsΦ hw₀
    have hΨ0 : Ψ z₀ = w₀ := by rw [← hΦ0]; exact hLeft w₀ hw₀
    have hΦ_smooth : ContDiffOn ℝ ∞ Φ V := hDiffΦ.contDiffOn_real hV le_rfl
    let D' : BoundaryData n := D.pullback Φ
    have hr0' : ContDiffOn ℝ ∞ (D'.r ⟨0, hn⟩) V := hr0.comp hΦ_smooth hMapsΦ
    have hrk' : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ContDiffOn ℝ ∞ (D'.r k) V :=
      fun k hk1 hkμ => (hrk k hk1 hkμ).comp hΦ_smooth hMapsΦ
    have hLj' : ∀ j : Fin n, 1 ≤ j.val → j.val < μ → ContDiffOn ℝ ∞ (D'.L j) V :=
      fun j hj1 hjμ => VField.pullback_contDiffOn hBiΦ (hLj j hj1 hjμ)
    have hle2 := cStarENNReal_pullback_le hBiΨ hz₀ hΨ0 hn hμ hr0' hrk' hLj'
    have hcongr : (D'.pullback Ψ).cStarENNReal U p μ z₀ = D.cStarENNReal U p μ z₀ := by
      refine cStarENNReal_congr_on_open (by simp [D']) (fun k z hz => ?_) (fun j z hz => ?_) p μ z₀
      · simp [D', hRight z hz]
      · simp only [D', BoundaryData.pullback_L]
        exact VField.pullback_inv_cancel hU hV hDiffΨ hDiffΦ hMapsΨ hMapsΦ hRight hLeft
          (D.L j) hz
    exact le_antisymm hle1 (hcongr ▸ hle2)
  · have hcond : ¬ (0 < n ∧ μ < n) := fun h => hμ h.2
    simp [BoundaryData.cStarENNReal, hcond]

/-- [c84:aux:W1-biholo-invariance] Under a biholomorphism `Φ : V → U` sending `w₀` to `z₀`, list
evaluations pull back naturally, the Levi rank is preserved, and `Φ^* ℬ_v` is a boundary system at
`w₀` on `V` with the same commutator multitype and `c*_{v+1}`. -/
theorem pullback {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n} {w₀ z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v)
    (hΦ : IsBiholomorphOn Φ V U) (hw₀ : w₀ ∈ V) (hΦ0 : Φ w₀ = z₀) :
    (∀ Ls : _root_.List (CVField n), IsPureFieldList U Ls →
      ∀ w ∈ V,
        evalListD (cplx (B.r1 ∘ Φ)) (Ls.map (CVField.pullback Φ)) w =
          evalListD (cplx B.r1) Ls (Φ w)) ∧
    leviRank (B.r1 ∘ Φ) w₀ = leviRank B.r1 z₀ ∧
    (∃ B' : BoundarySystem n V w₀ p v,
      B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
      commutatorMultitype B' = commutatorMultitype B ∧
      (∀ _ : v < n,
        B'.toBoundaryData.cStar V p v w₀ = B.toBoundaryData.cStar U p v z₀)) := by
  have hpv : p + 1 ≤ v := B.hpv
  have hvn : v ≤ n := B.hvn
  have hr1_smooth : ContDiffOn ℝ ∞ B.r1 U := B.r1_def.smooth
  have hr1_cplx : ContDiffOn ℝ ∞ (cplx B.r1) U := contDiffOn_cplx hr1_smooth
  let D' : BoundaryData n := B.toBoundaryData.pullback Φ
  have step1 :
      (∀ Ls : _root_.List (CVField n), (∀ L ∈ Ls, L.SmoothOn U) →
        ∀ w ∈ V,
          evalListD (cplx (B.r1 ∘ Φ)) (Ls.map (CVField.pullback Φ)) w =
            evalListD (cplx B.r1) Ls (Φ w)) ∧
      (∀ (X : Fin n → VField n) (u : Word n),
        Word.realize (fun j => VField.pullback Φ (X j)) u =
          (Word.realize X u).map (CVField.pullback Φ)) ∧
      (∀ (X : Fin n → VField n) (k : Fin n) (X₀ : VField n) (u : Word n),
        Word.realizeWith (fun j => VField.pullback Φ (X j)) k (VField.pullback Φ X₀) u =
          (Word.realizeWith X k X₀ u).map (CVField.pullback Φ)) :=
    ⟨fun _ hLs _ hw => evalListD_pullback hΦ hr1_cplx hLs hw,
     realize_pullback Φ,
     realizeWith_pullback Φ⟩
  have step2 :
      leviRank (B.r1 ∘ Φ) w₀ = leviRank B.r1 z₀ ∧
      IsLocalDefining V (B.r1 ∘ Φ) :=
    ⟨leviRank_comp_biholo hΦ hw₀ hΦ0 hr1_smooth,
     isLocalDefining_comp_biholo hΦ B.r1_def⟩
  have step3 :
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w ∈ V, (D'.L j).apply (cplx (D'.r ⟨0, B.hn⟩)) w = 0) ∧
      IsUnit (Matrix.of fun (i j : Fin p) =>
        CVField.ddbar (cplx (D'.r ⟨0, B.hn⟩))
          (CVField.ofHol (D'.L ⟨i.val + 1, by omega⟩))
          (CVField.ofBar (D'.L ⟨j.val + 1, by omega⟩)) w₀).det := by
    refine ⟨fun j hj1 hjp w hw => ?_, ?_⟩
    · have hr_diff : DifferentiableAt ℝ (cplx B.r1) (Φ w) :=
        (hr1_cplx.contDiffAt (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hw))).differentiableAt (by simp)
      change (VField.pullback Φ (B.L j)).apply (cplx B.r1 ∘ Φ) w = 0
      rw [VField.pullback_apply hΦ (B.L j) hw hr_diff]
      exact B.bs1_tang j hj1 hjp (Φ w) (hΦ.mapsTo hw)
    · have hr_c2 : ContDiffAt ℝ 2 (cplx B.r1) (Φ w₀) :=
        (hr1_cplx.of_le (by simp)).contDiffAt (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hw₀))
      have hmat :
          (Matrix.of fun (i j : Fin p) =>
            CVField.ddbar (cplx (D'.r ⟨0, B.hn⟩))
              (CVField.ofHol (D'.L ⟨i.val + 1, by omega⟩))
              (CVField.ofBar (D'.L ⟨j.val + 1, by omega⟩)) w₀) =
          (Matrix.of fun (i j : Fin p) =>
            CVField.ddbar (cplx (B.r ⟨0, B.hn⟩))
              (CVField.ofHol (B.L ⟨i.val + 1, by omega⟩))
              (CVField.ofBar (B.L ⟨j.val + 1, by omega⟩)) z₀) := by
        ext i j
        simp only [Matrix.of_apply, D', BoundaryData.pullback_L,
          ← CVField.pullback_ofHol, ← CVField.pullback_ofBar]
        change CVField.ddbar (cplx B.r1 ∘ Φ)
          (CVField.pullback Φ (CVField.ofHol (B.L ⟨i.val + 1, by omega⟩)))
          (CVField.pullback Φ (CVField.ofBar (B.L ⟨j.val + 1, by omega⟩))) w₀ = _
        rw [CVField.pullback_ddbar hΦ _ _ hw₀ hr_c2, hΦ0]
        rfl
      rw [hmat]
      exact B.bs1_inv
  have step4 :
      ∀ μ : ℕ, p + 1 ≤ μ → μ ≤ v →
        D'.cStar V p μ w₀ = B.toBoundaryData.cStar U p μ z₀ := by
    intro μ _ hμv
    exact cStar_pullback_eq hΦ hw₀ hΦ0 B.hn hr1_smooth
      (fun k hk1 hkμ => B.rk_smooth k hk1 (lt_of_lt_of_le hkμ hμv))
      (fun j hj1 hjμ => B.Lj_smooth j hj1 (lt_of_lt_of_le hjμ hμv))
  have step5 :
      ∃ B' : BoundarySystem n V w₀ p v,
        B'.toBoundaryData = D' := by
    have hΦ_smooth : ContDiffOn ℝ ∞ Φ V :=
      hΦ.differentiableOn.contDiffOn_real hΦ.isOpen_source le_rfl
    refine ⟨{
      toBoundaryData := D'
      hn := B.hn
      hpv := B.hpv
      hvn := B.hvn
      hz₀ := hw₀
      r1_def := step2.2
      r1_zero := by
        change B.r ⟨0, B.hn⟩ (Φ w₀) = 0
        rw [hΦ0]
        exact B.r1_zero
      rank_eq := step2.1.trans B.rank_eq
      rk_smooth := fun k hk1 hkv => (B.rk_smooth k hk1 hkv).comp hΦ_smooth hΦ.mapsTo
      Lj_smooth := fun j hj1 hjv => VField.pullback_contDiffOn hΦ (B.Lj_smooth j hj1 hjv)
      ck_pos := fun k hk1 hkv => by simpa [D'] using B.ck_pos k hk1 hkv
      bs1_tang := step3.1
      bs1_inv := step3.2
      bs2_a := fun k hk1 hkv =>
        satisfiesTOn_pullback hΦ Set.Subset.rfl hΦ.mapsTo B.hn hr1_smooth
          (fun m hm1 hmk => B.rk_smooth m hm1 (lt_trans hmk hkv))
          (B.bs2_a k hk1 hkv)
      bs2_b := by
        intro k hk1 hkv
        obtain ⟨hlen, hord, hadm, hcval, hne⟩ := B.bs2_b k hk1 hkv
        refine ⟨by simpa [D'] using hlen, by simpa [D'] using hord,
          by simpa [D'] using hadm, by simpa [D'] using hcval, ?_⟩
        have hL_eq : D'.L = fun j => VField.pullback Φ (B.L j) := rfl
        have hwk : D'.w k = B.w k := rfl
        have hLs_smooth : ∀ K ∈ Word.realize B.L (B.w k), K.SmoothOn U :=
          fun _ hK => smoothOn_of_mem_realize (fun xb hxb =>
            B.Lj_smooth xb.1 (by have := (hadm.1.2 xb hxb).1; omega)
              (Nat.lt_of_le_of_lt (hadm.1.2 xb hxb).2 hkv)) hK
        have heval : evalListD (cplx (D'.r ⟨0, B.hn⟩)) (Word.realize D'.L (D'.w k)) w₀ =
            evalListD (cplx B.r1) (Word.realize B.L (B.w k)) z₀ := by
          rw [hwk, hL_eq, step1.2.1 B.L (B.w k)]
          exact (step1.1 _ hLs_smooth w₀ hw₀).trans (by rw [hΦ0])
        rw [heval]
        exact hne
      bs2_c := by
        intro k hk1 hkv
        have hc : D'.c k = B.c k := rfl
        rw [hc, B.bs2_c k hk1 hkv, (step4 k.val hk1 (le_of_lt hkv)).symm]
      bs2_d := by
        intro k hk1 hkv w hw
        obtain ⟨_, _, hadm, _, _⟩ := B.bs2_b k hk1 hkv
        have hL_eq : D'.L = fun j => VField.pullback Φ (B.L j) := rfl
        have hwk : D'.w k = B.w k := rfl
        have huim : D'.useIm k = B.useIm k := rfl
        have hLs_smooth : ∀ K ∈ Word.realize B.L (B.w k).tail, K.SmoothOn U :=
          fun _ hK => smoothOn_of_mem_realize (fun xb hxb => by
            have hmem := _root_.List.mem_of_mem_tail hxb
            exact B.Lj_smooth xb.1 (by have := (hadm.1.2 xb hmem).1; omega)
              (Nat.lt_of_le_of_lt (hadm.1.2 xb hmem).2 hkv)) hK
        have heval : evalListD (cplx (D'.r ⟨0, B.hn⟩)) (Word.realize D'.L (D'.w k).tail) w =
            evalListD (cplx B.r1) (Word.realize B.L (B.w k).tail) (Φ w) := by
          rw [hwk, hL_eq, step1.2.1 B.L (B.w k).tail]
          exact step1.1 _ hLs_smooth w hw
        change B.r k (Φ w) = _
        rw [huim, heval]
        exact B.bs2_d k hk1 hkv (Φ w) (hΦ.mapsTo hw)
      bs2_e := by
        intro k hk1 hkv
        have hrk_diff : DifferentiableAt ℝ (cplx (B.r k)) (Φ w₀) :=
          ((contDiffOn_cplx (B.rk_smooth k hk1 hkv)).contDiffAt
            (hΦ.isOpen_target.mem_nhds (hΦ.mapsTo hw₀))).differentiableAt (by simp)
        have heq : (D'.L k).apply (cplx (D'.r k)) w₀ = (B.L k).apply (cplx (B.r k)) z₀ :=
          (VField.pullback_apply hΦ (B.L k) hw₀ hrk_diff).trans (by rw [hΦ0])
        rw [heq]
        exact B.bs2_e k hk1 hkv
    }, rfl⟩
  rcases step5 with ⟨B', hB'⟩
  refine ⟨fun Ls hLs w hw => step1.1 Ls (fun L hL => (hLs.2 L hL).1) w hw, step2.1,
    ⟨B', hB', ?_, fun _ => ?_⟩⟩
  · have hc : B'.c = B.c :=
      (congrArg BoundaryData.c hB').trans (BoundaryData.pullback_c Φ B.toBoundaryData)
    apply WeightTuple.ext
    intro i
    simp [commutatorMultitype, commutatorEntry, hc]
  · rw [hB']
    exact step4 v hpv le_rfl

end Catlin.C84.BoundarySystem
