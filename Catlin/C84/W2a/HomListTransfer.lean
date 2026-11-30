import Mathlib
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Lem51
import Catlin.C84.W2a.PullbackClasses
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W1a.BoundarySystemPullback

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem contDiffOn_cplx {n : ℕ} {U : Set (Cn n)} {r : Cn n → ℝ}
    (hr : ContDiffOn ℝ ∞ r U) : ContDiffOn ℝ ∞ (cplx r) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hr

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

private theorem contDiffOn_of_mem_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {X : VField n}
    (hX : X ∈ HclassVF10 μ s) : ContDiffOn ℝ ∞ X Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  obtain ⟨q, _, hq_fn⟩ := hX k
  rw [hq_fn]
  exact (Poly.contDiff_toFn q).contDiffOn

private theorem isPureFieldList_realizeWith {n p v : ℕ} (hv : v < n)
    (B : BoundarySystem n Set.univ 0 p v) {w : Word n}
    (hadm : w.IsAdmissible p ⟨v, hv⟩ B.c) {X : VField n}
    (hX_smooth : ContDiffOn ℝ ∞ X Set.univ) :
    IsPureFieldList Set.univ (Word.realizeWith B.L ⟨v, hv⟩ X w) := by
  refine ⟨?_, fun K hK => ⟨?_, Word.isPure_of_mem_realize _ hK⟩⟩
  · simpa [Word.realizeWith] using hadm.1.1
  · unfold Word.realizeWith Word.realize at hK
    rcases _root_.List.mem_map.mp hK with ⟨⟨j, b⟩, hmem, rfl⟩
    have hj_ge : p + 1 ≤ j.val := (hadm.1.2 (j, b) hmem).1
    have hj_le : j.val ≤ v := (hadm.1.2 (j, b) hmem).2
    have hj_smooth : ContDiffOn ℝ ∞ (Function.update B.L ⟨v, hv⟩ X j) Set.univ := by
      by_cases hj : j = ⟨v, hv⟩
      · rw [hj, Function.update_self]
        exact hX_smooth
      · rw [Function.update_of_ne hj]
        have hj_ne : j.val ≠ v := fun h => hj (Fin.ext h)
        exact B.Lj_smooth j (by omega) (by omega)
    cases b
    · exact ⟨hj_smooth, contDiffOn_const⟩
    · exact ⟨contDiffOn_const, hj_smooth⟩

private theorem kmaps_biholo_and_inv {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Λ.kmaps) :
    let Ψ : Cn n → Cn n := kmapInvCn Φ
    Ψ ∈ Λ.kmaps ∧
    IsBiholomorphOn Φ Set.univ Set.univ ∧
    Φ 0 = 0 ∧
    (∀ w : Cn n, Ψ (Φ w) = w) ∧
    (∀ z : Cn n, Φ (Ψ z) = z) := by
  intro Ψ
  let W : CnWeight n := CnWeight.ofWeight hfin
  have hΦW : Φ ∈ W.kmaps := by rwa [CnWeight.kmaps_ofWeight]
  obtain ⟨hBij, hInvW⟩ := (lem51 W).2 Φ hΦW
  have hΨ : Ψ ∈ Λ.kmaps := by rwa [CnWeight.kmaps_ofWeight] at hInvW
  refine ⟨hΨ, ⟨isOpen_univ, isOpen_univ, (Kmaps.differentiable hΦ).differentiableOn,
    Set.mapsTo_univ Φ Set.univ, Ψ, (Kmaps.differentiable hΨ).differentiableOn,
    Set.mapsTo_univ Ψ Set.univ,
    fun w _ => kmapInvCn_apply_self hBij w,
    fun z _ => apply_kmapInvCn_self hBij z⟩,
    W.map_zero_of_mem_kmaps hΦW,
    kmapInvCn_apply_self hBij,
    apply_kmapInvCn_self hBij⟩

private theorem hclassVF10_pullback_kmaps {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {Ψ : Cn n → Cn n} (hΨ : Ψ ∈ Λ.kmaps) {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 Λ.recip s) :
    VField.pullback Ψ L ∈ HclassVF10 Λ.recip s := by
  let Ls : ParamWeight n := ParamWeight.ofWeight hfin zero_lt_one
  have hrec : Ls.recip = Λ.recip := ParamWeight.recip_ofWeight hfin zero_lt_one
  let F : Cn n × Cn 0 → Cn n := fun x => Ψ x.1
  have hF_slice : paramSlice F 0 = Ψ := rfl
  have hF : F ∈ Ls.kmaps 0 :=
    (mem_KmapsParam_zero_iff Ls.base.recip_pos Ls.eps F).mpr
      (by rw [hF_slice]; change Ψ ∈ Kmaps Ls.recip; rwa [hrec])
  have hLP : ∀ j : Fin n, (fun x : Cn n × Cn 0 => L x.1 j) ∈ Ls.hclassFn 0 (Ls.recip j - s) := by
    intro j
    refine (mem_HclassParamFn_zero_iff Ls.recip Ls.eps (Ls.recip j - s) _).mpr ?_
    change L.coeff j ∈ HclassFn Ls.recip (Ls.recip j - s)
    rw [hrec]
    exact hL j
  obtain ⟨hb_eq, hb_mem⟩ := (pullbackClasses Ls hF).2 s (fun x => L x.1) hLP
  intro l
  have hbl := (mem_HclassParamFn_zero_iff Ls.recip Ls.eps (Ls.recip l - s) _).mp (hb_mem l)
  rw [hrec] at hbl
  convert hbl using 1
  funext w
  exact hb_eq 0 w l

/-- [c84:aux:W2-hom-list-transfer] For finite `Λ ∈ Γ_{n,v+1}` (`v ≤ n - 1`), `ℬ_v ∈ ℋ_{p,n-v}(Λ)`,
and `Φ ∈ 𝒦(Λ)`, vanishing of `(ℒ ∂r_1)(0)` on all homogeneous `(v + 1)`-admissible ordered lists
transfers from `ℬ_v` to `Φ^* ℬ_v`. -/
theorem homListTransfer {n p v : ℕ} (hv : v < n) {Λ : Weight n}
    (hfin : Λ.IsFinite) (hγ : Λ.InGammaNV (v + 1))
    {B : BoundarySystem n Set.univ 0 p v} (hB : B ∈ HomogeneousSystem p v Λ)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Λ.kmaps) :
    let ListsVanish : BoundaryData n → Prop := fun D =>
      ∀ (w : Word n) (X : VField n),
        w.IsOrdered →
        w.IsAdmissible p ⟨v, hv⟩ D.c →
        IsHomogStepField Λ.recip ⟨v, hv⟩ X →
        D.SatisfiesTOn p v (Nat.zero_lt_of_lt hv) Set.univ X →
        evalListD (cplx (D.r ⟨0, Nat.zero_lt_of_lt hv⟩))
          (Word.realizeWith D.L ⟨v, hv⟩ X w) 0 = 0
    ListsVanish B.toBoundaryData → ListsVanish (B.toBoundaryData.pullback Φ) := by
  let _ := hγ
  let _ := hB
  intro ListsVanish hVanish w X' hord hadm' hhom' hT'
  -- Step 1: Unpack admissibility (`(Φ^* B).c = B.c`) and homogeneity of `X'`.
  have step1 :
      w.IsAdmissible p ⟨v, hv⟩ B.c ∧
      X' ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) :=
    ⟨by simpa [BoundaryData.pullback_c] using hadm', hhom'⟩
  -- Step 2: Put `Ψ := Φ⁻¹ ∈ 𝒦(Λ)` and `X := Ψ^* X'`; then `Φ^* X = X'` and `X ∈ 𝒯_{v+1}(B)_0`.
  let Ψ : Cn n → Cn n := kmapInvCn Φ
  let X : VField n := VField.pullback Ψ X'
  have step2 :
      Ψ ∈ Λ.kmaps ∧
      IsBiholomorphOn Φ Set.univ Set.univ ∧
      Φ 0 = 0 ∧
      VField.pullback Φ X = X' ∧
      B.toBoundaryData.SatisfiesTOn p v (Nat.zero_lt_of_lt hv) Set.univ X := by
    obtain ⟨hΨ, hBiΦ, hΦ0, hLeft, hRight⟩ := kmaps_biholo_and_inv hfin hΦ
    have hpull_X : VField.pullback Φ X = X' := by
      funext y
      exact VField.pullback_inv_cancel isOpen_univ isOpen_univ
        (Kmaps.differentiable hΦ).differentiableOn
        (Kmaps.differentiable hΨ).differentiableOn
        (Set.mapsTo_univ Φ Set.univ) (Set.mapsTo_univ Ψ Set.univ)
        (fun u _ => hLeft u) (fun z _ => hRight z) X' (Set.mem_univ y)
    have hn : 0 < n := Nat.zero_lt_of_lt hv
    have hr0_cplx : ContDiffOn ℝ ∞ (cplx (B.r ⟨0, hn⟩)) Set.univ :=
      contDiffOn_cplx B.r1_def.smooth
    refine ⟨hΨ, hBiΦ, hΦ0, hpull_X, fun z _ => ?_, fun j hj1 hjp z _ => ?_,
      fun k hk1 hkv z _ => ?_⟩
    · let y : Cn n := Ψ z
      have hy : Φ y = z := hRight z
      have hr_diff : DifferentiableAt ℝ (cplx (B.r ⟨0, hn⟩)) (Φ y) :=
        (hr0_cplx.contDiffAt Filter.univ_mem).differentiableAt (by simp)
      rw [← hy, ← VField.pullback_apply hBiΦ X (Set.mem_univ y) hr_diff, hpull_X]
      exact hT'.1 y (Set.mem_univ y)
    · let y : Cn n := Ψ z
      have hy : Φ y = z := hRight z
      have hr_c2 : ContDiffAt ℝ 2 (cplx (B.r ⟨0, hn⟩)) (Φ y) :=
        (hr0_cplx.of_le (by simp)).contDiffAt Filter.univ_mem
      rw [← hy, ← CVField.pullback_ddbar hBiΦ _ _ (Set.mem_univ y) hr_c2,
        CVField.pullback_ofHol, hpull_X, CVField.pullback_ofBar]
      exact hT'.2.1 j hj1 hjp y (Set.mem_univ y)
    · let y : Cn n := Ψ z
      have hy : Φ y = z := hRight z
      have hrk_cplx : ContDiffOn ℝ ∞ (cplx (B.r k)) Set.univ :=
        contDiffOn_cplx (B.rk_smooth k hk1 hkv)
      have hr_diff : DifferentiableAt ℝ (cplx (B.r k)) (Φ y) :=
        (hrk_cplx.contDiffAt Filter.univ_mem).differentiableAt (by simp)
      rw [← hy, ← VField.pullback_apply hBiΦ X (Set.mem_univ y) hr_diff, hpull_X]
      exact hT'.2.2 k hk1 hkv y (Set.mem_univ y)
  -- Step 3: `X` is homogeneous (`IsHomogStepField Λ.recip ⟨v, hv⟩ X`) by `pullbackClasses`.
  have step3 : IsHomogStepField Λ.recip ⟨v, hv⟩ X :=
    hclassVF10_pullback_kmaps hfin step2.1 step1.2
  -- Step 4: Naturality of list evaluation under `Φ` (`BoundarySystem.pullback`), `Φ(0) = 0`, and `hVanish`.
  have step4 :
      evalListD (cplx ((B.toBoundaryData.pullback Φ).r ⟨0, Nat.zero_lt_of_lt hv⟩))
        (Word.realizeWith (B.toBoundaryData.pullback Φ).L ⟨v, hv⟩ X' w) 0 = 0 := by
    have hL_eq : (B.toBoundaryData.pullback Φ).L = fun j => VField.pullback Φ (B.L j) := rfl
    have hreal :
        Word.realizeWith (B.toBoundaryData.pullback Φ).L ⟨v, hv⟩ X' w =
          (Word.realizeWith B.L ⟨v, hv⟩ X w).map (CVField.pullback Φ) := by
      rw [hL_eq, ← step2.2.2.2.1]
      exact realizeWith_pullback Φ B.L ⟨v, hv⟩ X w
    have hX_smooth : ContDiffOn ℝ ∞ X Set.univ := contDiffOn_of_mem_HclassVF10 step3
    have hPure : IsPureFieldList Set.univ (Word.realizeWith B.L ⟨v, hv⟩ X w) :=
      isPureFieldList_realizeWith hv B step1.1 hX_smooth
    have heval := (BoundarySystem.pullback B step2.2.1 (Set.mem_univ (0 : Cn n)) step2.2.2.1).1
      (Word.realizeWith B.L ⟨v, hv⟩ X w) hPure 0 (Set.mem_univ 0)
    change evalListD (cplx (B.r1 ∘ Φ))
      (Word.realizeWith (B.toBoundaryData.pullback Φ).L ⟨v, hv⟩ X' w) 0 = 0
    rw [hreal, heval, step2.2.2.1]
    exact hVanish w X hord step1.1 step3 step2.2.2.2.2
  exact step4

end Catlin.C84.W2
