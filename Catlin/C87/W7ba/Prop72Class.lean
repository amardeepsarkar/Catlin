import Catlin.C87.W7ba.RescaledClass
import Catlin.C87.W7ba.LambdaGeThree
import Catlin.C87.W7ba.Ltheta
import Catlin.C87.W7ba.LimitPsc
import Catlin.C87.W7ba.CaseLambdaTwo
import Catlin.C87.W7ba.HypCheck
import Catlin.C84.W4a.Interface1987
import Catlin.C84.W1c.PiCalculus
import Catlin.Cited.ArzelaAscoliSmooth
import Catlin.Cited.CompactnessSphere
import Catlin.Cited.PolyCoeff
import Catlin.Cited.LeibnizWirtinger

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

section Helpers

private def castRescaledClass {n T v₁ p₁ v₂ p₂ : ℕ} {Λ₁ Λ₂ : _root_.List ℝ}
    {K : ℕ → ℝ} {ε : ℝ}
    (hv : v₁ = v₂) (hp : p₁ = p₂) (hΛ : Λ₁ = Λ₂)
    (sys : RescaledClass (n := n) T v₁ p₁ Λ₁ K ε) :
    RescaledClass (n := n) T v₂ p₂ Λ₂ K ε :=
  { toApproxSystemData := sys.toApproxSystemData
    hpv := hv ▸ hp ▸ sys.hpv
    hvn := hv ▸ sys.hvn
    hΛ_len := hv ▸ hΛ ▸ sys.hΛ_len
    hΛ_mem := hΛ ▸ sys.hΛ_mem
    hΛ_two := hp ▸ hΛ ▸ sys.hΛ_two
    hK_mono := sys.hK_mono
    hK0 := sys.hK0
    hε := sys.hε
    smooth_s1 := hv ▸ sys.smooth_s1
    smooth_si := fun i hi1 hiv => sys.smooth_si i (hp ▸ hi1) (hv ▸ hiv)
    smooth_L := fun j hj1 hjv => sys.smooth_L j hj1 (hv ▸ hjv)
    s1_bound_s := fun i hi => sys.s1_bound_s i (by
      rcases hi with h0 | ⟨h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hp ▸ h1, hv ▸ h2⟩)
    s1_bound_b := fun j k hj1 hjv => sys.s1_bound_b j k hj1 (hv ▸ hjv)
    s2_zero := hv ▸ sys.s2_zero
    R₁ := sys.R₁
    s2_smooth := sys.s2_smooth
    s2_R1_zero := sys.s2_R1_zero
    s2_R1_dzero := sys.s2_R1_dzero
    s2_eq := hv ▸ hp ▸ sys.s2_eq
    s2_va := hv ▸ sys.s2_va
    s2_vb := hp ▸ sys.s2_vb
    s2_vc := hp ▸ sys.s2_vc
    s2_vd := sys.s2_vd
    Rk := sys.Rk
    s3_smooth := fun i hi1 hiv => sys.s3_smooth i (hp ▸ hi1) (hv ▸ hiv)
    s3_eq := fun i hi1 hiv => sys.s3_eq i (hp ▸ hi1) (hv ▸ hiv)
    s3_via := fun i hi1 hiv => sys.s3_via i (hp ▸ hi1) (hv ▸ hiv)
    s3_vib := fun i hi1 hiv => sys.s3_vib i (hp ▸ hi1) (hv ▸ hiv)
    s3_vic := fun i hi1 hiv => sys.s3_vic i (hp ▸ hi1) (hv ▸ hiv)
    s4_levi := fun k hk1 hkp => hv ▸ sys.s4_levi k hk1 (hp ▸ hkp)
    s4_det := hv ▸ hp ▸ sys.s4_det
    s5_tang := fun i k hi1 hiv hk => sys.s5_tang i k hi1 (hv ▸ hiv) (by
      rcases hk with h0 | ⟨h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hp ▸ h1, hv ▸ h2⟩)
    s5_orth := fun i j hj1 hjp hi1 hiv =>
      hv ▸ sys.s5_orth i j hj1 (hp ▸ hjp) hi1 (hv ▸ hiv)
    w := fun j => if p₂ + 1 ≤ j.val ∧ j.val < v₂ then sys.w j else []
    useIm := sys.useIm
    s6_len := fun k hk1 hkv => by
      simp only [hk1, hkv, and_self, ↓reduceIte]
      exact sys.s6_len k (hp ▸ hk1) (hv ▸ hkv)
    s6_alpha := fun k hk1 hkv => by
      simp only [hk1, hkv, and_self, ↓reduceIte]
      exact hp ▸ sys.s6_alpha k (hp ▸ hk1) (hv ▸ hkv)
    s6_beta := fun k hk1 hkv => by
      simp only [hk1, hkv, and_self, ↓reduceIte]
      exact sys.s6_beta k (hp ▸ hk1) (hv ▸ hkv)
    s6_gamma := fun k hk1 hkv => by
      simp only [hk1, hkv, and_self, ↓reduceIte]
      simpa [hp, hΛ] using sys.s6_gamma k (hp ▸ hk1) (hv ▸ hkv)
    s6_amp := fun k hk1 hkv => by
      simp only [hk1, hkv, and_self, ↓reduceIte]
      exact hv ▸ sys.s6_amp k (hp ▸ hk1) (hv ▸ hkv)
    s6_xii := fun k hk1 hkv => by
      simp only [hk1, hkv, and_self, ↓reduceIte]
      exact hv ▸ sys.s6_xii k (hp ▸ hk1) (hv ▸ hkv)
    s7_piv := fun k hk1 hkv => sys.s7_piv k (hp ▸ hk1) (hv ▸ hkv)
    s8_s := fun i hi => by
      subst hv hp hΛ
      exact sys.s8_s i hi
    s8_b := fun j k hj1 hjv => by
      subst hv hΛ
      exact sys.s8_b j k hj1 hjv
    alphaBar := sys.alphaBar
    betaBar := sys.betaBar
    s9_wt := hΛ ▸ sys.s9_wt
    s9_tail_pos := hv ▸ sys.s9_tail_pos
    s9_amp := hv ▸ sys.s9_amp
    s10_psc := hv ▸ sys.s10_psc }

private theorem finite_list_length_le {α : Type*} [Finite α] (M : ℕ) :
    {l : _root_.List α | l.length ≤ M}.Finite := by
  induction M with
  | zero =>
    have heq : {l : _root_.List α | l.length ≤ 0} = {[]} := by
      ext l
      simp
    rw [heq]
    exact Set.finite_singleton []
  | succ M ih =>
    have hprod : (Set.univ ×ˢ {l : _root_.List α | l.length ≤ M}).Finite :=
      (Set.finite_univ (α := α)).prod ih
    have himg : ((fun p : α × _root_.List α => p.1 :: p.2) ''
        (Set.univ ×ˢ {l : _root_.List α | l.length ≤ M})).Finite :=
      hprod.image _
    refine (Set.Finite.insert [] himg).subset ?_
    intro l hl
    cases l with
    | nil => exact Set.mem_insert _ _
    | cons a t =>
      refine Set.mem_insert_of_mem _ ⟨(a, t), ⟨Set.mem_univ a, ?_⟩, rfl⟩
      simpa using hl

private theorem sum_countIdx_eq_length {n : ℕ} (w : C84.Word n) :
    (∑ μ : Fin n, w.countIdx μ) = w.length := by
  induction w with
  | nil => simp [C84.Word.countIdx]
  | cons xb t ih =>
    have hstep : ∀ μ : Fin n,
        C84.Word.countIdx (xb :: t) μ = (if xb.1 = μ then 1 else 0) + C84.Word.countIdx t μ := by
      intro μ
      simp only [C84.Word.countIdx, _root_.List.filter_cons]
      by_cases h : xb.1 = μ <;> simp [h, Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [ih]
    have h1 : (∑ μ : Fin n, if xb.1 = μ then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single xb.1]
      · simp
      · intro μ _ hne
        simp [hne.symm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [h1, _root_.List.length_cons, Nat.add_comm]

private theorem countIdx_eq_zero_of_not_range {n a b : ℕ} {w : C84.Word n}
    (hw : w.IsRangeWord a b) {μ : Fin n} (hμ : ¬ (a ≤ μ.val ∧ μ.val ≤ b)) :
    w.countIdx μ = 0 := by
  unfold C84.Word.countIdx
  rw [_root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
  intro x hx hEq
  rw [decide_eq_true_eq] at hEq
  have hxb := hw.2 x hx
  rw [hEq] at hxb
  exact hμ hxb

private theorem tildeLambdaVec_le_T_of_mem_GammaPrime {n q T : ℕ} {Λ_ext : _root_.List ℝ}
    (hΛ : Λ_ext ∈ GammaPrime n q T) (hT : 1 ≤ T) (j : Fin n) :
    tildeLambdaVec n Λ_ext j ≤ (T : ℝ) := by
  have hne : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ
  have hentry : ∀ (i : ℕ) (hi : i < Λ_ext.length), Λ_ext[i]'hi ≤ (T : ℝ) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hΛ.2.2.1 hi]
      exact_mod_cast hT
    · exact (hΛ.2.2.2.1 i hi hpos).2
  by_cases hj : j.val < Λ_ext.length
  · rw [tildeLambdaVec_of_lt Λ_ext hj]
    exact hentry j.val hj
  · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hj), _root_.List.getLast_eq_getElem]
    exact hentry _ _

private theorem wirt_zero_fn_apply {n : ℕ} (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) z = 0 := by
  change wirt α β (0 : Cn n → ℂ) z = 0
  have h := congrFun (wirt_smul α β (0 : ℂ) (0 : Cn n → ℂ)) z
  rw [zero_smul, Pi.smul_apply, smul_eq_mul, zero_mul] at h
  exact h

private theorem castRescaledClass_lamNext {n T v₁ p₁ v₂ p₂ : ℕ} {Λ₁ Λ₂ : _root_.List ℝ}
    {K : ℕ → ℝ} {ε : ℝ} (hv : v₁ = v₂) (hp : p₁ = p₂) (hΛ : Λ₁ = Λ₂)
    (sys : RescaledClass (n := n) T v₁ p₁ Λ₁ K ε) :
    (castRescaledClass hv hp hΛ sys).lamNext = sys.lamNext := by
  subst hv hp hΛ
  rfl

private theorem smoothNear_zero_const {n : ℕ} (z : Cn n) :
    SmoothNear (0 : Cn n → ℂ) z :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ z, contDiffOn_const⟩

private theorem smoothNear_conj {n : ℕ} {f : Cn n → ℂ} {z : Cn n} (hf : SmoothNear f z) :
    SmoothNear (fun w => starRingEnd ℂ (f w)) z := by
  obtain ⟨U, hU, hz, hcd⟩ := hf
  exact ⟨U, hU, hz, Complex.conjCLE.contDiff.comp_contDiffOn hcd⟩

private theorem smoothNear_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → Cn n → ℂ} {z : Cn n} (hF : ∀ i ∈ s, SmoothNear (F i) z) :
    SmoothNear (fun w => ∑ i ∈ s, F i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun w : Cn n => ∑ i ∈ (∅ : Finset ι), F i w) = 0 := by funext w; simp
    rw [h0]
    exact smoothNear_zero_const z
  | @insert a t ha ih =>
    have hsum : (fun w => ∑ i ∈ insert a t, F i w) = F a + (fun w => ∑ i ∈ t, F i w) := by
      funext w
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem smoothNear_cvfield_apply {n : ℕ} {Z : CVField n} {g : Cn n → ℂ} {z : Cn n}
    (hZ : ∀ k : Fin n, SmoothNear (Z.hol.coeff k) z ∧ SmoothNear (Z.bar.coeff k) z)
    (hg : SmoothNear g z) : SmoothNear (Z.apply g) z := by
  have heq : Z.apply g =
      (fun w => ∑ k : Fin n, Z.hol.coeff k w * dz k g w) +
      (fun w => ∑ k : Fin n, starRingEnd ℂ (Z.bar.coeff k w) * dzbar k g w) := by
    funext w
    rfl
  rw [heq]
  refine (smoothNear_finset_sum Finset.univ fun k _ => ?_).add
    (smoothNear_finset_sum Finset.univ fun k _ => ?_)
  · exact (hZ k).1.mul (hg.dz k)
  · exact (smoothNear_conj (hZ k).2).mul (hg.dzbar k)

private theorem smoothNear_cvfield_ddbar {n : ℕ} {f : Cn n → ℂ} {X Y : CVField n} {z : Cn n}
    (hf : SmoothNear f z)
    (hX : ∀ k : Fin n, SmoothNear (X.hol.coeff k) z ∧ SmoothNear (X.bar.coeff k) z)
    (hY : ∀ k : Fin n, SmoothNear (Y.hol.coeff k) z ∧ SmoothNear (Y.bar.coeff k) z) :
    SmoothNear (CVField.ddbar f X Y) z := by
  have heq : CVField.ddbar f X Y =
      (fun w => ∑ j : Fin n, ∑ k : Fin n,
        dz j (dzbar k f) w * X.hol.coeff j w * starRingEnd ℂ (Y.bar.coeff k w)) -
      (fun w => ∑ j : Fin n, ∑ k : Fin n,
        dz j (dzbar k f) w * Y.hol.coeff j w * starRingEnd ℂ (X.bar.coeff k w)) := by
    funext w
    simp [CVField.ddbar, leviAt_def, VField.coeff]
  rw [heq]
  refine (smoothNear_finset_sum Finset.univ fun j _ =>
    smoothNear_finset_sum Finset.univ fun k _ => ?_).sub
    (smoothNear_finset_sum Finset.univ fun j _ =>
    smoothNear_finset_sum Finset.univ fun k _ => ?_)
  · exact (((hf.dzbar k).dz j).mul (hX j).1).mul (smoothNear_conj (hY k).2)
  · exact (((hf.dzbar k).dz j).mul (hY j).1).mul (smoothNear_conj (hX k).2)

private theorem smoothNear_evalListDdbar {n : ℕ} {f : Cn n → ℂ} {Ls : _root_.List (CVField n)}
    {z : Cn n} (hf : SmoothNear f z)
    (hLs : ∀ Z ∈ Ls, ∀ k : Fin n, SmoothNear (Z.hol.coeff k) z ∧ SmoothNear (Z.bar.coeff k) z) :
    SmoothNear (C84.evalListDdbar f Ls) z := by
  induction Ls with
  | nil => exact smoothNear_zero_const z
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact smoothNear_zero_const z
    · rcases tail with _ | ⟨N, tail'⟩
      · exact smoothNear_cvfield_ddbar hf
          (hLs L (by simp)) (hLs M (by simp))
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [C84.evalListDdbar_cons_of_two_le f L hlen]
        exact smoothNear_cvfield_apply (hLs L (by simp))
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

private def WirtTendstoAt {n : ℕ} (m : ℕ) (z : Cn n)
    (f_seq : ℕ → Cn n → ℂ) (f : Cn n → ℂ) : Prop :=
  ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m →
    Filter.Tendsto (fun k => wirt α β (f_seq k) z) Filter.atTop (nhds (wirt α β f z))

private theorem wirtTendstoAt_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {z : Cn n}
    {f_seq : ℕ → Cn n → ℂ} {f : Cn n → ℂ} (h : WirtTendstoAt m₂ z f_seq f) :
    WirtTendstoAt m₁ z f_seq f :=
  fun α β hαβ => h α β (hαβ.trans hm)

private theorem wirtTendstoAt_add {n m : ℕ} {z : Cn n}
    {f_seq g_seq : ℕ → Cn n → ℂ} {f g : Cn n → ℂ}
    (hf_sm : ∀ k, SmoothNear (f_seq k) z) (hf : SmoothNear f z)
    (hg_sm : ∀ k, SmoothNear (g_seq k) z) (hg : SmoothNear g z)
    (htf : WirtTendstoAt m z f_seq f) (htg : WirtTendstoAt m z g_seq g) :
    WirtTendstoAt m z (fun k => f_seq k + g_seq k) (f + g) := by
  intro α β hαβ
  have heq : (fun k => wirt α β (f_seq k + g_seq k) z) =
      (fun k => wirt α β (f_seq k) z + wirt α β (g_seq k) z) := by
    funext k
    exact wirt_add α β (hf_sm k) (hg_sm k)
  rw [heq, wirt_add α β hf hg]
  exact (htf α β hαβ).add (htg α β hαβ)

private theorem wirtTendstoAt_sub {n m : ℕ} {z : Cn n}
    {f_seq g_seq : ℕ → Cn n → ℂ} {f g : Cn n → ℂ}
    (hf_sm : ∀ k, SmoothNear (f_seq k) z) (hf : SmoothNear f z)
    (hg_sm : ∀ k, SmoothNear (g_seq k) z) (hg : SmoothNear g z)
    (htf : WirtTendstoAt m z f_seq f) (htg : WirtTendstoAt m z g_seq g) :
    WirtTendstoAt m z (fun k => f_seq k - g_seq k) (f - g) := by
  intro α β hαβ
  have heq : (fun k => wirt α β (f_seq k - g_seq k) z) =
      (fun k => wirt α β (f_seq k) z - wirt α β (g_seq k) z) := by
    funext k
    exact wirt_sub α β (hf_sm k) (hg_sm k)
  rw [heq, wirt_sub α β hf hg]
  exact (htf α β hαβ).sub (htg α β hαβ)

private theorem wirtTendstoAt_finset_sum {n m : ℕ} {ι : Type*} (s : Finset ι) {z : Cn n}
    {F_seq : ι → ℕ → Cn n → ℂ} {F : ι → Cn n → ℂ}
    (hF_sm : ∀ i ∈ s, ∀ k, SmoothNear (F_seq i k) z)
    (hF : ∀ i ∈ s, SmoothNear (F i) z)
    (htF : ∀ i ∈ s, WirtTendstoAt m z (F_seq i) (F i)) :
    WirtTendstoAt m z (fun k w => ∑ i ∈ s, F_seq i k w) (fun w => ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α β _
    simp [wirt_zero_fn_apply]
  | @insert a t ha ih =>
    have h1 : (fun k w => ∑ i ∈ insert a t, F_seq i k w) =
        fun k => F_seq a k + (fun w => ∑ i ∈ t, F_seq i k w) := by
      funext k w
      exact Finset.sum_insert ha
    have h2 : (fun w => ∑ i ∈ insert a t, F i w) =
        F a + (fun w => ∑ i ∈ t, F i w) := by
      funext w
      exact Finset.sum_insert ha
    rw [h1, h2]
    refine wirtTendstoAt_add
      (hF_sm a (Finset.mem_insert_self a t))
      (hF a (Finset.mem_insert_self a t))
      (fun k => smoothNear_finset_sum t fun i hi => hF_sm i (Finset.mem_insert_of_mem hi) k)
      (smoothNear_finset_sum t fun i hi => hF i (Finset.mem_insert_of_mem hi))
      (htF a (Finset.mem_insert_self a t))
      (ih (fun i hi => hF_sm i (Finset.mem_insert_of_mem hi))
          (fun i hi => hF i (Finset.mem_insert_of_mem hi))
          (fun i hi => htF i (Finset.mem_insert_of_mem hi)))

private theorem midxAbs_le_of_le_aux {n : ℕ} {μ α : Fin n → ℕ} (h : μ ≤ α) :
    midxAbs μ ≤ midxAbs α :=
  Finset.sum_le_sum fun i _ => h i

private theorem midxAbs_sub_le_aux {n : ℕ} (α μ : Fin n → ℕ) :
    midxAbs (α - μ) ≤ midxAbs α :=
  Finset.sum_le_sum fun i _ => Nat.sub_le (α i) (μ i)

private theorem wirtTendstoAt_mul {n m : ℕ} {z : Cn n}
    {f_seq g_seq : ℕ → Cn n → ℂ} {f g : Cn n → ℂ}
    (hf_sm : ∀ k, SmoothNear (f_seq k) z) (hf : SmoothNear f z)
    (hg_sm : ∀ k, SmoothNear (g_seq k) z) (hg : SmoothNear g z)
    (htf : WirtTendstoAt m z f_seq f) (htg : WirtTendstoAt m z g_seq g) :
    WirtTendstoAt m z (fun k => f_seq k * g_seq k) (f * g) := by
  intro α β hαβ
  have heq : (fun k => wirt α β (f_seq k * g_seq k) z) =
      (fun k => ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
          wirt μ ν (f_seq k) z * wirt (α - μ) (β - ν) (g_seq k) z) := by
    funext k
    exact wirt_mul α β (hf_sm k) (hg_sm k)
  rw [heq, wirt_mul α β hf hg]
  refine tendsto_finsetSum _ fun μ hμ => tendsto_finsetSum _ fun ν hν => ?_
  have hμle : μ ≤ α := Finset.mem_Iic.mp hμ
  have hνle : ν ≤ β := Finset.mem_Iic.mp hν
  have h1 : midxAbs μ + midxAbs ν ≤ m :=
    (Nat.add_le_add (midxAbs_le_of_le_aux hμle) (midxAbs_le_of_le_aux hνle)).trans hαβ
  have h2 : midxAbs (α - μ) + midxAbs (β - ν) ≤ m :=
    (Nat.add_le_add (midxAbs_sub_le_aux α μ) (midxAbs_sub_le_aux β ν)).trans hαβ
  exact ((tendsto_const_nhds.mul (htf μ ν h1)).mul (htg (α - μ) (β - ν) h2))

private theorem wirtTendstoAt_conj {n m : ℕ} {z : Cn n}
    {f_seq : ℕ → Cn n → ℂ} {f : Cn n → ℂ}
    (hf_sm : ∀ k, SmoothNear (f_seq k) z) (hf : SmoothNear f z)
    (htf : WirtTendstoAt m z f_seq f) :
    WirtTendstoAt m z (fun k w => starRingEnd ℂ (f_seq k w)) (fun w => starRingEnd ℂ (f w)) := by
  intro α β hαβ
  have heq : (fun k => wirt α β (fun w => starRingEnd ℂ (f_seq k w)) z) =
      (fun k => starRingEnd ℂ (wirt β α (f_seq k) z)) := by
    funext k
    exact wirt_conj α β (hf_sm k)
  rw [heq, wirt_conj α β hf]
  have hswap : midxAbs β + midxAbs α ≤ m := by omega
  exact Complex.continuous_conj.continuousAt.tendsto.comp (htf β α hswap)

private theorem wirtTendstoAt_dz {n m : ℕ} (j : Fin n) {z : Cn n}
    {f_seq : ℕ → Cn n → ℂ} {f : Cn n → ℂ}
    (hf_sm : ∀ k, SmoothNear (f_seq k) z) (hf : SmoothNear f z)
    (htf : WirtTendstoAt (m + 1) z f_seq f) :
    WirtTendstoAt m z (fun k => dz j (f_seq k)) (dz j f) := by
  intro α β hαβ
  have heq : (fun k => wirt α β (dz j (f_seq k)) z) =
      (fun k => wirt (α + Pi.single j 1) β (f_seq k) z) := by
    funext k
    exact wirt_dz j α β (hf_sm k)
  rw [heq, wirt_dz j α β hf]
  have hle : midxAbs (α + Pi.single j 1) + midxAbs β ≤ m + 1 := by
    have hadd : midxAbs (α + Pi.single j 1) = midxAbs α + 1 := by
      unfold midxAbs
      simp [Pi.single_apply, Finset.sum_add_distrib]
    omega
  exact htf (α + Pi.single j 1) β hle

private theorem wirtTendstoAt_dzbar {n m : ℕ} (j : Fin n) {z : Cn n}
    {f_seq : ℕ → Cn n → ℂ} {f : Cn n → ℂ}
    (hf_sm : ∀ k, SmoothNear (f_seq k) z) (hf : SmoothNear f z)
    (htf : WirtTendstoAt (m + 1) z f_seq f) :
    WirtTendstoAt m z (fun k => dzbar j (f_seq k)) (dzbar j f) := by
  intro α β hαβ
  have heq : (fun k => wirt α β (dzbar j (f_seq k)) z) =
      (fun k => wirt α (β + Pi.single j 1) (f_seq k) z) := by
    funext k
    exact wirt_dzbar j α β (hf_sm k)
  rw [heq, wirt_dzbar j α β hf]
  have hle : midxAbs α + midxAbs (β + Pi.single j 1) ≤ m + 1 := by
    have hadd : midxAbs (β + Pi.single j 1) = midxAbs β + 1 := by
      unfold midxAbs
      simp [Pi.single_apply, Finset.sum_add_distrib]
    omega
  exact htf α (β + Pi.single j 1) hle

private theorem wirtTendstoAt_cvfield_apply {n m : ℕ} {z : Cn n}
    {Z_seq : ℕ → CVField n} {Z : CVField n} {g_seq : ℕ → Cn n → ℂ} {g : Cn n → ℂ}
    (hZ_sm : ∀ k j, SmoothNear ((Z_seq k).hol.coeff j) z ∧ SmoothNear ((Z_seq k).bar.coeff j) z)
    (hZ : ∀ j, SmoothNear (Z.hol.coeff j) z ∧ SmoothNear (Z.bar.coeff j) z)
    (hg_sm : ∀ k, SmoothNear (g_seq k) z) (hg : SmoothNear g z)
    (htZ : ∀ j, WirtTendstoAt m z (fun k => (Z_seq k).hol.coeff j) (Z.hol.coeff j) ∧
      WirtTendstoAt m z (fun k => (Z_seq k).bar.coeff j) (Z.bar.coeff j))
    (htg : WirtTendstoAt (m + 1) z g_seq g) :
    WirtTendstoAt m z (fun k => (Z_seq k).apply (g_seq k)) (Z.apply g) := by
  have heq1 : (fun k => (Z_seq k).apply (g_seq k)) =
      fun k => (fun w => ∑ j : Fin n, (Z_seq k).hol.coeff j w * dz j (g_seq k) w) +
        (fun w => ∑ j : Fin n, starRingEnd ℂ ((Z_seq k).bar.coeff j w) * dzbar j (g_seq k) w) := by
    funext k w; rfl
  have heq2 : Z.apply g =
      (fun w => ∑ j : Fin n, Z.hol.coeff j w * dz j g w) +
        (fun w => ∑ j : Fin n, starRingEnd ℂ (Z.bar.coeff j w) * dzbar j g w) := by
    funext w; rfl
  rw [heq1, heq2]
  refine wirtTendstoAt_add
    (fun k => smoothNear_finset_sum Finset.univ fun j _ => (hZ_sm k j).1.mul ((hg_sm k).dz j))
    (smoothNear_finset_sum Finset.univ fun j _ => (hZ j).1.mul (hg.dz j))
    (fun k => smoothNear_finset_sum Finset.univ fun j _ =>
      (smoothNear_conj (hZ_sm k j).2).mul ((hg_sm k).dzbar j))
    (smoothNear_finset_sum Finset.univ fun j _ =>
      (smoothNear_conj (hZ j).2).mul (hg.dzbar j))
    (wirtTendstoAt_finset_sum Finset.univ
      (fun j _ k => (hZ_sm k j).1.mul ((hg_sm k).dz j))
      (fun j _ => (hZ j).1.mul (hg.dz j))
      (fun j _ => wirtTendstoAt_mul (fun k => (hZ_sm k j).1) (hZ j).1
        (fun k => (hg_sm k).dz j) (hg.dz j) (htZ j).1 (wirtTendstoAt_dz j hg_sm hg htg)))
    (wirtTendstoAt_finset_sum Finset.univ
      (fun j _ k => (smoothNear_conj (hZ_sm k j).2).mul ((hg_sm k).dzbar j))
      (fun j _ => (smoothNear_conj (hZ j).2).mul (hg.dzbar j))
      (fun j _ => wirtTendstoAt_mul (fun k => smoothNear_conj (hZ_sm k j).2)
        (smoothNear_conj (hZ j).2) (fun k => (hg_sm k).dzbar j) (hg.dzbar j)
        (wirtTendstoAt_conj (fun k => (hZ_sm k j).2) (hZ j).2 (htZ j).2)
        (wirtTendstoAt_dzbar j hg_sm hg htg)))

private theorem wirtTendstoAt_cvfield_ddbar {n m : ℕ} {z : Cn n}
    {f_seq : ℕ → Cn n → ℂ} {f : Cn n → ℂ} {X_seq Y_seq : ℕ → CVField n} {X Y : CVField n}
    (hf_sm : ∀ k, SmoothNear (f_seq k) z) (hf : SmoothNear f z)
    (hX_sm : ∀ k j, SmoothNear ((X_seq k).hol.coeff j) z ∧ SmoothNear ((X_seq k).bar.coeff j) z)
    (hX : ∀ j, SmoothNear (X.hol.coeff j) z ∧ SmoothNear (X.bar.coeff j) z)
    (hY_sm : ∀ k j, SmoothNear ((Y_seq k).hol.coeff j) z ∧ SmoothNear ((Y_seq k).bar.coeff j) z)
    (hY : ∀ j, SmoothNear (Y.hol.coeff j) z ∧ SmoothNear (Y.bar.coeff j) z)
    (htf : WirtTendstoAt (m + 2) z f_seq f)
    (htX : ∀ j, WirtTendstoAt m z (fun k => (X_seq k).hol.coeff j) (X.hol.coeff j) ∧
      WirtTendstoAt m z (fun k => (X_seq k).bar.coeff j) (X.bar.coeff j))
    (htY : ∀ j, WirtTendstoAt m z (fun k => (Y_seq k).hol.coeff j) (Y.hol.coeff j) ∧
      WirtTendstoAt m z (fun k => (Y_seq k).bar.coeff j) (Y.bar.coeff j)) :
    WirtTendstoAt m z (fun k => CVField.ddbar (f_seq k) (X_seq k) (Y_seq k))
      (CVField.ddbar f X Y) := by
  let T1_seq : ℕ → Cn n → ℂ := fun k w => ∑ j : Fin n, ∑ l : Fin n,
    dz j (dzbar l (f_seq k)) w * (X_seq k).hol.coeff j w * starRingEnd ℂ ((Y_seq k).bar.coeff l w)
  let T1 : Cn n → ℂ := fun w => ∑ j : Fin n, ∑ l : Fin n,
    dz j (dzbar l f) w * X.hol.coeff j w * starRingEnd ℂ (Y.bar.coeff l w)
  let T2_seq : ℕ → Cn n → ℂ := fun k w => ∑ j : Fin n, ∑ l : Fin n,
    dz j (dzbar l (f_seq k)) w * (Y_seq k).hol.coeff j w * starRingEnd ℂ ((X_seq k).bar.coeff l w)
  let T2 : Cn n → ℂ := fun w => ∑ j : Fin n, ∑ l : Fin n,
    dz j (dzbar l f) w * Y.hol.coeff j w * starRingEnd ℂ (X.bar.coeff l w)
  have heq1 : (fun k => CVField.ddbar (f_seq k) (X_seq k) (Y_seq k)) = fun k => T1_seq k - T2_seq k := by
    funext k w; simp [T1_seq, T2_seq, CVField.ddbar, leviAt_def, VField.coeff]
  have heq2 : CVField.ddbar f X Y = T1 - T2 := by
    funext w; simp [T1, T2, CVField.ddbar, leviAt_def, VField.coeff]
  have hterm : ∀ (A_seq B_seq : ℕ → CVField n) (A B : CVField n)
      (hA_sm : ∀ k j, SmoothNear ((A_seq k).hol.coeff j) z ∧ SmoothNear ((A_seq k).bar.coeff j) z)
      (hA : ∀ j, SmoothNear (A.hol.coeff j) z ∧ SmoothNear (A.bar.coeff j) z)
      (hB_sm : ∀ k j, SmoothNear ((B_seq k).hol.coeff j) z ∧ SmoothNear ((B_seq k).bar.coeff j) z)
      (hB : ∀ j, SmoothNear (B.hol.coeff j) z ∧ SmoothNear (B.bar.coeff j) z)
      (htA : ∀ j, WirtTendstoAt m z (fun k => (A_seq k).hol.coeff j) (A.hol.coeff j))
      (htB : ∀ j, WirtTendstoAt m z (fun k => (B_seq k).bar.coeff j) (B.bar.coeff j)),
      (∀ k, SmoothNear (fun w => ∑ j : Fin n, ∑ l : Fin n,
        dz j (dzbar l (f_seq k)) w * (A_seq k).hol.coeff j w *
          starRingEnd ℂ ((B_seq k).bar.coeff l w)) z) ∧
      SmoothNear (fun w => ∑ j : Fin n, ∑ l : Fin n,
        dz j (dzbar l f) w * A.hol.coeff j w * starRingEnd ℂ (B.bar.coeff l w)) z ∧
      WirtTendstoAt m z
        (fun k w => ∑ j : Fin n, ∑ l : Fin n,
          dz j (dzbar l (f_seq k)) w * (A_seq k).hol.coeff j w *
            starRingEnd ℂ ((B_seq k).bar.coeff l w))
        (fun w => ∑ j : Fin n, ∑ l : Fin n,
          dz j (dzbar l f) w * A.hol.coeff j w * starRingEnd ℂ (B.bar.coeff l w)) := by
    intro A_seq B_seq A B hA_sm hA hB_sm hB htA htB
    refine ⟨?_, ?_, ?_⟩
    · intro k
      exact smoothNear_finset_sum Finset.univ fun j _ =>
        smoothNear_finset_sum Finset.univ fun l _ =>
          (((hf_sm k).dzbar l).dz j).mul (hA_sm k j).1 |>.mul (smoothNear_conj (hB_sm k l).2)
    · exact smoothNear_finset_sum Finset.univ fun j _ =>
        smoothNear_finset_sum Finset.univ fun l _ =>
          ((hf.dzbar l).dz j).mul (hA j).1 |>.mul (smoothNear_conj (hB l).2)
    · refine wirtTendstoAt_finset_sum Finset.univ
        (fun j _ k => smoothNear_finset_sum Finset.univ fun l _ =>
          (((hf_sm k).dzbar l).dz j).mul (hA_sm k j).1 |>.mul (smoothNear_conj (hB_sm k l).2))
        (fun j _ => smoothNear_finset_sum Finset.univ fun l _ =>
          ((hf.dzbar l).dz j).mul (hA j).1 |>.mul (smoothNear_conj (hB l).2))
        (fun j _ => wirtTendstoAt_finset_sum Finset.univ
          (fun l _ k => (((hf_sm k).dzbar l).dz j).mul (hA_sm k j).1 |>.mul
            (smoothNear_conj (hB_sm k l).2))
          (fun l _ => ((hf.dzbar l).dz j).mul (hA j).1 |>.mul (smoothNear_conj (hB l).2))
          (fun l _ => ?_))
      refine wirtTendstoAt_mul
        (fun k => (((hf_sm k).dzbar l).dz j).mul (hA_sm k j).1)
        (((hf.dzbar l).dz j).mul (hA j).1)
        (fun k => smoothNear_conj (hB_sm k l).2)
        (smoothNear_conj (hB l).2) ?_
        (wirtTendstoAt_conj (fun k => (hB_sm k l).2) (hB l).2 (htB l))
      refine wirtTendstoAt_mul
        (fun k => (hf_sm k).dzbar l |>.dz j) (hf.dzbar l |>.dz j)
        (fun k => (hA_sm k j).1) (hA j).1 ?_ (htA j)
      exact wirtTendstoAt_dz j (fun k => (hf_sm k).dzbar l) (hf.dzbar l)
        (wirtTendstoAt_dzbar l hf_sm hf htf)
  have h1 := hterm X_seq Y_seq X Y hX_sm hX hY_sm hY (fun j => (htX j).1) (fun j => (htY j).2)
  have h2 := hterm Y_seq X_seq Y X hY_sm hY hX_sm hX (fun j => (htY j).1) (fun j => (htX j).2)
  rw [heq1, heq2]
  exact wirtTendstoAt_sub h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2 h2.2.2

private theorem contDiff_cplx {n : ℕ} {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cplx f) :=
  Complex.ofRealCLM.contDiff.comp hf

private theorem dz_eq_wirt {n : ℕ} (j : Fin n) {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x) :
    dz j f x = wirt (Pi.single j 1) 0 f x := by
  rw [← congrFun (wirt_zero (dz j f)) x, wirt_dz j 0 0 hf, zero_add]

private theorem dzbar_eq_wirt {n : ℕ} (j : Fin n) {f : Cn n → ℂ} {x : Cn n}
    (hf : SmoothNear f x) :
    dzbar j f x = wirt 0 (Pi.single j 1) f x := by
  rw [← congrFun (wirt_zero (dzbar j f)) x, wirt_dzbar j 0 0 hf, zero_add]

private theorem dz_dzbar_eq_wirt {n : ℕ} (j : Fin n) {f : Cn n → ℂ} {x : Cn n}
    (hf : SmoothNear f x) :
    dz j (dzbar j f) x = wirt (Pi.single j 1) (Pi.single j 1) f x := by
  rw [dz_eq_wirt j (hf.dzbar j), wirt_dzbar j (Pi.single j 1) 0 hf, zero_add]

private theorem wirtTendstoAt_vfield_apply {n m : ℕ} {z : Cn n}
    {L_seq : ℕ → VField n} {L : VField n} {g_seq : ℕ → Cn n → ℂ} {g : Cn n → ℂ}
    (hL_sm : ∀ k j, SmoothNear ((L_seq k).coeff j) z)
    (hL : ∀ j, SmoothNear (L.coeff j) z)
    (hg_sm : ∀ k, SmoothNear (g_seq k) z) (hg : SmoothNear g z)
    (htL : ∀ j, WirtTendstoAt m z (fun k => (L_seq k).coeff j) (L.coeff j))
    (htg : WirtTendstoAt (m + 1) z g_seq g) :
    WirtTendstoAt m z (fun k => (L_seq k).apply (g_seq k)) (L.apply g) := by
  have heq1 : (fun k => (L_seq k).apply (g_seq k)) =
      fun k => (CVField.ofHol (L_seq k)).apply (g_seq k) := by
    funext k w; simp [CVField.apply_ofHol]
  have heq2 : L.apply g = (CVField.ofHol L).apply g := by
    funext w; simp [CVField.apply_ofHol]
  rw [heq1, heq2]
  exact wirtTendstoAt_cvfield_apply
    (Z_seq := fun k => CVField.ofHol (L_seq k)) (Z := CVField.ofHol L)
    (fun k j => ⟨hL_sm k j, smoothNear_zero_const z⟩)
    (fun j => ⟨hL j, smoothNear_zero_const z⟩)
    hg_sm hg
    (fun j => ⟨htL j, fun α β _ => tendsto_const_nhds⟩)
    htg

private theorem wirtTendstoAt_vfield_ddbar {n m : ℕ} {z : Cn n}
    {f_seq : ℕ → Cn n → ℂ} {f : Cn n → ℂ}
    {X_seq Y_seq : ℕ → VField n} {X Y : VField n}
    (hf_sm : ∀ k, SmoothNear (f_seq k) z) (hf : SmoothNear f z)
    (hX_sm : ∀ k j, SmoothNear ((X_seq k).coeff j) z)
    (hX : ∀ j, SmoothNear (X.coeff j) z)
    (hY_sm : ∀ k j, SmoothNear ((Y_seq k).coeff j) z)
    (hY : ∀ j, SmoothNear (Y.coeff j) z)
    (htf : WirtTendstoAt (m + 2) z f_seq f)
    (htX : ∀ j, WirtTendstoAt m z (fun k => (X_seq k).coeff j) (X.coeff j))
    (htY : ∀ j, WirtTendstoAt m z (fun k => (Y_seq k).coeff j) (Y.coeff j)) :
    WirtTendstoAt m z
      (fun k => CVField.ddbar (f_seq k) (CVField.ofHol (X_seq k)) (CVField.ofBar (Y_seq k)))
      (CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y)) :=
  wirtTendstoAt_cvfield_ddbar
    (X_seq := fun k => CVField.ofHol (X_seq k)) (Y_seq := fun k => CVField.ofBar (Y_seq k))
    (X := CVField.ofHol X) (Y := CVField.ofBar Y)
    hf_sm hf
    (fun k j => ⟨hX_sm k j, smoothNear_zero_const z⟩)
    (fun j => ⟨hX j, smoothNear_zero_const z⟩)
    (fun k j => ⟨smoothNear_zero_const z, hY_sm k j⟩)
    (fun j => ⟨smoothNear_zero_const z, hY j⟩)
    htf
    (fun j => ⟨htX j, fun _ _ _ => tendsto_const_nhds⟩)
    (fun j => ⟨fun _ _ _ => tendsto_const_nhds, htY j⟩)

private theorem wirtTendstoAt_word_letter {n m : ℕ} {z : Cn n}
    (x : Fin n × Bool)
    {F_seq : ℕ → Fin n → VField n} {F : Fin n → VField n}
    (hF_sm : ∀ k (j : Fin n), SmoothNear ((F_seq k x.1).coeff j) z)
    (hF : ∀ (j : Fin n), SmoothNear ((F x.1).coeff j) z)
    (htF : ∀ (j : Fin n), WirtTendstoAt m z (fun k => (F_seq k x.1).coeff j) ((F x.1).coeff j)) :
    let Z_seq : ℕ → CVField n := fun k =>
      if x.2 then CVField.ofBar (F_seq k x.1) else CVField.ofHol (F_seq k x.1)
    let Z : CVField n := if x.2 then CVField.ofBar (F x.1) else CVField.ofHol (F x.1)
    (∀ k j, SmoothNear ((Z_seq k).hol.coeff j) z ∧ SmoothNear ((Z_seq k).bar.coeff j) z) ∧
    (∀ j, SmoothNear (Z.hol.coeff j) z ∧ SmoothNear (Z.bar.coeff j) z) ∧
    (∀ j, WirtTendstoAt m z (fun k => (Z_seq k).hol.coeff j) (Z.hol.coeff j) ∧
      WirtTendstoAt m z (fun k => (Z_seq k).bar.coeff j) (Z.bar.coeff j)) := by
  dsimp only
  cases hb : x.2
  · refine ⟨fun k j => ⟨hF_sm k j, smoothNear_zero_const z⟩,
      fun j => ⟨hF j, smoothNear_zero_const z⟩, fun j => ⟨htF j, fun α β _ => tendsto_const_nhds⟩⟩
  · refine ⟨fun k j => ⟨smoothNear_zero_const z, hF_sm k j⟩,
      fun j => ⟨smoothNear_zero_const z, hF j⟩, fun j => ⟨fun α β _ => tendsto_const_nhds, htF j⟩⟩

private theorem wirtTendstoAt_evalListDdbar_realize {n : ℕ} (w : C84.Word n) (m : ℕ) (z : Cn n)
    {f_seq : ℕ → Cn n → ℂ} {f : Cn n → ℂ}
    {F_seq : ℕ → Fin n → VField n} {F : Fin n → VField n}
    (hf_sm : ∀ k, SmoothNear (f_seq k) z) (hf : SmoothNear f z)
    (htf : WirtTendstoAt (m + w.length) z f_seq f)
    (hF_sm : ∀ x ∈ w, ∀ (k : ℕ) (j : Fin n), SmoothNear ((F_seq k x.1).coeff j) z)
    (hF : ∀ x ∈ w, ∀ (j : Fin n), SmoothNear ((F x.1).coeff j) z)
    (htF : ∀ x ∈ w, ∀ (j : Fin n),
      WirtTendstoAt (m + w.length) z (fun k => (F_seq k x.1).coeff j) ((F x.1).coeff j)) :
    WirtTendstoAt m z
      (fun k => C84.evalListDdbar (f_seq k) (C84.Word.realize (F_seq k) w))
      (C84.evalListDdbar f (C84.Word.realize F w)) := by
  induction w generalizing m with
  | nil =>
    intro α β _
    simp [C84.Word.realize]
  | cons x rest ih =>
    rcases rest with _ | ⟨y, tail⟩
    · intro α β _
      simp [C84.Word.realize]
    · rcases tail with _ | ⟨u, tail'⟩
      · simp only [C84.Word.realize_cons, C84.Word.realize_nil, C84.evalListDdbar_pair]
        have hx := wirtTendstoAt_word_letter x
          (hF_sm x (by simp)) (hF x (by simp))
          (fun j => wirtTendstoAt_mono (Nat.le_add_right m _) (htF x (by simp) j))
        have hy := wirtTendstoAt_word_letter y
          (hF_sm y (by simp)) (hF y (by simp))
          (fun j => wirtTendstoAt_mono (Nat.le_add_right m _) (htF y (by simp) j))
        exact wirtTendstoAt_cvfield_ddbar hf_sm hf hx.1 hx.2.1 hy.1 hy.2.1
          (by simpa using htf) hx.2.2 hy.2.2
      · have hlen : 2 ≤ (C84.Word.realize F (y :: u :: tail')).length := by simp
        have hlen_k : ∀ k, 2 ≤ (C84.Word.realize (F_seq k) (y :: u :: tail')).length :=
          fun k => by simp
        have heq1 : (fun k => C84.evalListDdbar (f_seq k)
            (C84.Word.realize (F_seq k) (x :: y :: u :: tail'))) =
            fun k =>
              (if x.2 then CVField.ofBar (F_seq k x.1) else CVField.ofHol (F_seq k x.1)).apply
                (C84.evalListDdbar (f_seq k) (C84.Word.realize (F_seq k) (y :: u :: tail'))) := by
          funext k
          rw [C84.Word.realize_cons, C84.evalListDdbar_cons_of_two_le _ _ (hlen_k k)]
        have heq2 : C84.evalListDdbar f (C84.Word.realize F (x :: y :: u :: tail')) =
            (if x.2 then CVField.ofBar (F x.1) else CVField.ofHol (F x.1)).apply
              (C84.evalListDdbar f (C84.Word.realize F (y :: u :: tail'))) := by
          rw [C84.Word.realize_cons, C84.evalListDdbar_cons_of_two_le _ _ hlen]
        rw [heq1, heq2]
        have hx := wirtTendstoAt_word_letter x
          (hF_sm x (by simp)) (hF x (by simp))
          (fun j => wirtTendstoAt_mono (Nat.le_add_right m _) (htF x (by simp) j))
        have ih_rest := ih (m + 1)
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htf)
          (fun a ha => hF_sm a (_root_.List.mem_cons_of_mem x ha))
          (fun a ha => hF a (_root_.List.mem_cons_of_mem x ha))
          (fun a ha j => by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              htF a (_root_.List.mem_cons_of_mem x ha) j)
        have hsm_k : ∀ k, SmoothNear
            (C84.evalListDdbar (f_seq k) (C84.Word.realize (F_seq k) (y :: u :: tail'))) z := by
          intro k
          refine smoothNear_evalListDdbar (hf_sm k) fun Z hZ => ?_
          rcases _root_.List.mem_map.mp hZ with ⟨a, ha, rfl⟩
          have ha' := hF_sm a (_root_.List.mem_cons_of_mem x ha) k
          cases ha2 : a.2
          · exact fun j => ⟨ha' j, smoothNear_zero_const z⟩
          · exact fun j => ⟨smoothNear_zero_const z, ha' j⟩
        have hsm : SmoothNear
            (C84.evalListDdbar f (C84.Word.realize F (y :: u :: tail'))) z := by
          refine smoothNear_evalListDdbar hf fun Z hZ => ?_
          rcases _root_.List.mem_map.mp hZ with ⟨a, ha, rfl⟩
          have ha' := hF a (_root_.List.mem_cons_of_mem x ha)
          cases ha2 : a.2
          · exact fun j => ⟨ha' j, smoothNear_zero_const z⟩
          · exact fun j => ⟨smoothNear_zero_const z, ha' j⟩
        exact wirtTendstoAt_cvfield_apply hx.1 hx.2.1 hsm_k hsm hx.2.2 ih_rest

private theorem norm_wirt_le_fullCTnormScalar_of_contDiffOn {n T : ℕ} {K_set U : Set (Cn n)}
    (hK_c : IsCompact K_set) (hU : IsOpen U) (hKU : K_set ⊆ U) {g : Cn n → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ T)
    {z : Cn n} (hz : z ∈ K_set) :
    ‖wirt α β g z‖ ≤ fullCTnormScalar T K_set g := by
  have hbdd : BddAbove ((fun u => ‖wirt α β g u‖) '' K_set) :=
    bddAbove_wirt_image_of_contDiffOn hK_c hU hKU (hg.of_le (by simp))
  have hle_sup : ‖wirt α β g z‖ ≤ sSup ((fun u => ‖wirt α β g u‖) '' K_set) :=
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hsup_nn : 0 ≤ sSup ((fun u => ‖wirt α β g u‖) '' K_set) :=
    (norm_nonneg _).trans hle_sup
  have hmem : (α, β) ∈ Catlin.Standard.Calculus.biMidxLe n T :=
    Catlin.Standard.Calculus.mem_biMidxLe.mpr hαβ
  have h1 : Real.toNNReal (sSup ((fun u => ‖wirt α β g u‖) '' K_set)) ≤
      (Catlin.Standard.Calculus.biMidxLe n T).sup fun p =>
        Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 g u‖) '' K_set)) :=
    Finset.le_sup (f := fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 g u‖) '' K_set))) hmem
  have hcoe : (Real.toNNReal (sSup ((fun u => ‖wirt α β g u‖) '' K_set)) : ℝ) ≤
      fullCTnormScalar T K_set g := by
    exact_mod_cast h1
  rw [Real.coe_toNNReal _ hsup_nn] at hcoe
  exact hle_sup.trans hcoe

private theorem rpow_tendsto_zero_of_le_inv_succ {ε_seq : ℕ → ℝ}
    (hε_pos : ∀ k : ℕ, 0 < ε_seq k)
    (hε_le : ∀ k : ℕ, ε_seq k ≤ 1 / ((k : ℝ) + 1))
    {e : ℝ} (he : 0 < e) :
    Filter.Tendsto (fun k : ℕ => Real.rpow (ε_seq k) e) Filter.atTop (nhds 0) := by
  have hε_tend : Filter.Tendsto ε_seq Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => (hε_pos k).le) hε_le tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont : Filter.Tendsto (fun x : ℝ => Real.rpow x e) (nhds 0) (nhds 0) := by
    simpa [Real.zero_rpow he.ne'] using (Real.continuous_rpow_const he.le).tendsto 0
  exact hcont.comp hε_tend

private theorem step4_arzela_ascoli {n T v p : ℕ} {K : ℕ → ℝ} (hK : IsPackageSeq K)
    {Λ_ext : _root_.List ℝ} {ε_sub : ℕ → ℝ}
    (sys_sub : ∀ k, RescaledClass (n := n) T v p Λ_ext K (ε_sub k))
    (hvn : v < n) :
    ∃ (S_sys : Fin n → Cn n → ℝ) (L_sys : Fin n → VField n) (φ₁ : ℕ → ℕ),
      StrictMono φ₁ ∧
      (∀ i : Fin n, ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n)) ∧
      (∀ j : Fin n, ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n)) ∧
      (∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ (Kc : Set (Cn n)), IsCompact Kc → Kc ⊆ unitPolydisc n →
        ∀ α β : Fin n → ℕ,
          TendstoUniformlyOn
            (fun j => wirt α β (cplx ((sys_sub (φ₁ j)).rSys i)))
            (wirt α β (cplx (S_sys i))) Filter.atTop Kc) ∧
      (∀ (j m : Fin n), 1 ≤ j.val → j.val < v →
        ∀ (Kc : Set (Cn n)), IsCompact Kc → Kc ⊆ unitPolydisc n →
        ∀ α β : Fin n → ℕ,
          TendstoUniformlyOn
            (fun r => wirt α β (((sys_sub (φ₁ r)).L j).coeff m))
            (wirt α β ((L_sys j).coeff m)) Filter.atTop Kc) := by
  let s_arg : Fin n → ℕ → Cn n → ℝ := fun i k w =>
    if (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) then (sys_sub k).rSys i w else 0
  let b_arg : Fin n × Fin n → ℕ → Cn n → ℂ := fun jm k w =>
    if (1 ≤ jm.1.val ∧ jm.1.val < v) then ((sys_sub k).L jm.1).coeff jm.2 w else 0
  have hs_sm : ∀ (i : Fin n) (k : ℕ), ContDiffOn ℝ ∞ (s_arg i k) (unitPolydisc n) := by
    intro i k
    by_cases hi : i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)
    · have heq : s_arg i k = (sys_sub k).rSys i := by
        funext w; dsimp only [s_arg]; split_ifs; rfl
      rw [heq]
      rcases hi with h0 | ⟨h1, h2⟩
      · have hi0 : i = ⟨0, Nat.zero_lt_of_lt hvn⟩ := Fin.ext h0
        rw [hi0]
        exact (sys_sub k).smooth_s1
      · exact (sys_sub k).smooth_si i h1 h2
    · have heq : s_arg i k = fun _ => 0 := by
        funext w; dsimp only [s_arg]; split_ifs; rfl
      rw [heq]
      exact contDiffOn_const
  have hb_sm : ∀ (jm : Fin n × Fin n) (k : ℕ), ContDiffOn ℝ ∞ (b_arg jm k) (unitPolydisc n) := by
    intro jm k
    by_cases hj : 1 ≤ jm.1.val ∧ jm.1.val < v
    · have heq : b_arg jm k = ((sys_sub k).L jm.1).coeff jm.2 := by
        funext w; dsimp only [b_arg]; split_ifs; rfl
      rw [heq]
      exact ((VField.contDiffOn_iff_coeff ((sys_sub k).L jm.1) (unitPolydisc n)).mp
        ((sys_sub k).smooth_L jm.1 hj.1 hj.2)) jm.2
    · have heq : b_arg jm k = fun _ => 0 := by
        funext w; dsimp only [b_arg]; split_ifs; rfl
      rw [heq]
      exact contDiffOn_const
  have hs_bd : ∀ (i : Fin n) (Kc : Set (Cn n)), IsCompact Kc → Kc ⊆ unitPolydisc n →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ Kc,
        ‖wirt α β (cplx (s_arg i k)) z‖ ≤ C := by
    intro i Kc _ hKcU α β
    refine ⟨K (midxAbs α + midxAbs β), fun k z hz => ?_⟩
    by_cases hi : i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)
    · have heq : s_arg i k = (sys_sub k).rSys i := by
        funext w; dsimp only [s_arg]; split_ifs; rfl
      rw [heq]
      exact (sys_sub k).s1_bound_s i hi α β z (hKcU hz)
    · have heq : cplx (s_arg i k) = fun _ => (0 : ℂ) := by
        funext w; dsimp only [cplx, s_arg]; split_ifs; norm_num
      rw [heq, wirt_zero_fn_apply, norm_zero]
      exact le_trans zero_le_one (hK.2.trans (hK.1 (Nat.zero_le _)))
  have hb_bd : ∀ (jm : Fin n × Fin n) (Kc : Set (Cn n)), IsCompact Kc → Kc ⊆ unitPolydisc n →
      ∀ α β : Fin n → ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ z ∈ Kc,
        ‖wirt α β (b_arg jm k) z‖ ≤ C := by
    intro jm Kc _ hKcU α β
    refine ⟨K (midxAbs α + midxAbs β), fun k z hz => ?_⟩
    by_cases hj : 1 ≤ jm.1.val ∧ jm.1.val < v
    · have heq : b_arg jm k = ((sys_sub k).L jm.1).coeff jm.2 := by
        funext w; dsimp only [b_arg]; split_ifs; rfl
      rw [heq]
      exact (sys_sub k).s1_bound_b jm.1 jm.2 hj.1 hj.2 α β z (hKcU hz)
    · have heq : b_arg jm k = fun _ => (0 : ℂ) := by
        funext w; dsimp only [b_arg]; split_ifs; rfl
      rw [heq, wirt_zero_fn_apply, norm_zero]
      exact le_trans zero_le_one (hK.2.trans (hK.1 (Nat.zero_le _)))
  obtain ⟨S_sys, B_lim, φ₁, hφ₁_mono, hS_sm, hB_sm, hS_conv, hB_conv⟩ :=
    Catlin.Cited.arzelaAscoliSmooth_cn_real_cplx_family isOpen_unitPolydisc
      hs_sm hb_sm hs_bd hb_bd
  let L_sys : Fin n → VField n := fun j => VField.ofCoeff (fun m => B_lim (j, m))
  refine ⟨S_sys, L_sys, φ₁, hφ₁_mono, hS_sm, ?_, ?_, ?_⟩
  · intro j
    rw [VField.contDiffOn_iff_coeff]
    intro m
    exact hB_sm (j, m)
  · intro i hi Kc hKc hKcU α β
    have harg_eq : (fun j => wirt α β (cplx ((sys_sub (φ₁ j)).rSys i))) =
        (fun j => wirt α β (cplx (s_arg i (φ₁ j)))) := by
      funext j
      congr 2
      funext w
      dsimp only [s_arg]
      split_ifs; rfl
    rw [harg_eq]
    exact hS_conv i Kc hKc hKcU α β
  · intro j m hj1 hjv Kc hKc hKcU α β
    have harg_eq : (fun r => wirt α β (((sys_sub (φ₁ r)).L j).coeff m)) =
        (fun r => wirt α β (b_arg (j, m) (φ₁ r))) := by
      funext r
      congr 2
      funext w
      dsimp only [b_arg]
      split_ifs
      · rfl
      · exact absurd (⟨hj1, hjv⟩ : 1 ≤ j.val ∧ j.val < v) (by assumption)
    rw [harg_eq]
    exact hB_conv (j, m) Kc hKc hKcU α β

private theorem contDiff_Q1 {n p : ℕ} (j₀ : Fin n) :
    ContDiff ℝ ∞ (fun w : Cn n =>
      2 * (w j₀).re + ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) := by
  have hre0 : ContDiff ℝ ∞ (fun w : Cn n => 2 * (w j₀).re) :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp
      ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  have hnorm : ∀ k : Fin n, ContDiff ℝ ∞ (fun w : Cn n => ‖w k‖ ^ 2) := fun k => by
    have hproj : ContDiff ℝ ∞ (fun w : Cn n => w k) :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    have heq : (fun w : Cn n => ‖w k‖ ^ 2) = fun w => (w k).re ^ 2 + (w k).im ^ 2 := by
      funext w
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp hproj).pow 2).add
      ((Complex.imCLM.contDiff.comp hproj).pow 2)
  refine hre0.add (ContDiff.sum fun k _ => ?_)
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
  · simp only [hk, and_self, ↓reduceIte]; exact hnorm k
  · simp only [hk, ↓reduceIte]; exact contDiff_const

private theorem limit_R1_props {n T v p : ℕ} {K : ℕ → ℝ} {Λ_ext : _root_.List ℝ} {ε_sub : ℕ → ℝ}
    (sys_sub : ∀ k, RescaledClass (n := n) T v p Λ_ext K (ε_sub k))
    (hvn : v < n) {φ₁ : ℕ → ℕ} {S_sys : Fin n → Cn n → ℝ}
    (hS_sm : ∀ i : Fin n, ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hS_pt : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ w ∈ unitPolydisc n, ∀ m : ℕ,
        WirtTendstoAt m w (fun k => cplx ((sys_sub (φ₁ k)).rSys i)) (cplx (S_sys i)))
    (hS_sm_near : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ {w : Cn n}, w ∈ unitPolydisc n →
        (∀ k, SmoothNear (cplx ((sys_sub (φ₁ k)).rSys i)) w) ∧ SmoothNear (cplx (S_sys i)) w)
    (hS2_zero : S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0) :
    ∃ R₁ : Cn n → ℝ,
      ContDiffOn ℝ ∞ R₁ (unitPolydisc n) ∧
      R₁ 0 = 0 ∧
      fderiv ℝ R₁ 0 = 0 ∧
      (∀ w ∈ unitPolydisc n,
        S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
          2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) ∧
      (∀ α : Fin n → ℕ, α ⟨0, Nat.zero_lt_of_lt hvn⟩ = 0 →
        1 ≤ midxAbs α → midxAbs α ≤ T → wirt α 0 (cplx R₁) 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx R₁) w‖ ≤ K (midxAbs α + midxAbs β)) := by
  let j₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  have hQ1_cd := contDiff_Q1 (p := p) j₀
  let Q₁ : Cn n → ℝ := fun w =>
    2 * (w j₀).re + ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0
  let R₁ : Cn n → ℝ := fun w => S_sys j₀ w - Q₁ w
  let R₁_seq : ℕ → Cn n → ℝ := fun k w => (sys_sub (φ₁ k)).rSys j₀ w - Q₁ w
  have hR₁_cd : ContDiffOn ℝ ∞ R₁ (unitPolydisc n) := (hS_sm j₀).sub hQ1_cd.contDiffOn
  have hR₁_eq_ev : ∀ (k : ℕ) {w : Cn n}, w ∈ unitPolydisc n →
      R₁_seq k =ᶠ[nhds w] (sys_sub (φ₁ k)).R₁ := by
    intro k w hw
    filter_upwards [isOpen_unitPolydisc.mem_nhds hw] with y hy
    dsimp only [R₁_seq, Q₁]
    rw [(sys_sub (φ₁ k)).s2_eq y hy]
    ring
  have hR₁_eq_ev_cplx : ∀ (k : ℕ) {w : Cn n}, w ∈ unitPolydisc n →
      cplx (R₁_seq k) =ᶠ[nhds w] cplx ((sys_sub (φ₁ k)).R₁) := by
    intro k w hw
    filter_upwards [hR₁_eq_ev k hw] with y hy
    simp [cplx, hy]
  have hR₁_wirt_eq : ∀ (k : ℕ) (α β : Fin n → ℕ) {w : Cn n}, w ∈ unitPolydisc n →
      wirt α β (cplx (R₁_seq k)) w = wirt α β (cplx ((sys_sub (φ₁ k)).R₁)) w :=
    fun k α β w hw => wirt_congr_of_eventuallyEq α β (hR₁_eq_ev_cplx k hw)
  have hR₁_tend : ∀ {w : Cn n}, w ∈ unitPolydisc n → ∀ (m : ℕ),
      WirtTendstoAt m w (fun k => cplx (R₁_seq k)) (cplx R₁) := by
    intro w hw m
    have h1 : cplx R₁ = cplx (S_sys j₀) - cplx Q₁ := by funext y; simp [R₁, cplx]
    have h2 : (fun k => cplx (R₁_seq k)) = fun k => cplx ((sys_sub (φ₁ k)).rSys j₀) - cplx Q₁ := by
      funext k y; simp [R₁_seq, cplx]
    rw [h1, h2]
    exact wirtTendstoAt_sub
      (hS_sm_near j₀ (Or.inl rfl) hw).1 (hS_sm_near j₀ (Or.inl rfl) hw).2
      (fun _ => SmoothNear.of_contDiff (contDiff_cplx hQ1_cd) w)
      (SmoothNear.of_contDiff (contDiff_cplx hQ1_cd) w)
      (hS_pt j₀ (Or.inl rfl) w hw m)
      (fun α β _ => tendsto_const_nhds)
  have hR₁_0 : R₁ 0 = 0 := by simp [R₁, Q₁, j₀, hS2_zero]
  have hR₁_dz0 : ∀ j : Fin n, dz j (cplx R₁) 0 = 0 ∧ dzbar j (cplx R₁) 0 = 0 := by
    intro j
    have hdz_k : ∀ k : ℕ, dz j (cplx (R₁_seq k)) 0 = 0 := fun k => by
      rw [dz_congr_of_eventuallyEq (hR₁_eq_ev_cplx k zero_mem_unitPolydisc) j]
      have hdiff : DifferentiableAt ℝ (sys_sub (φ₁ k)).R₁ 0 :=
        ((sys_sub (φ₁ k)).s2_smooth.contDiffAt
          (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp)
      have hcomp : fderiv ℝ (cplx (sys_sub (φ₁ k)).R₁) 0 =
          Complex.ofRealCLM.comp (fderiv ℝ (sys_sub (φ₁ k)).R₁ 0) :=
        (Complex.ofRealCLM.hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv
      simp [dz, dzDir, hcomp, (sys_sub (φ₁ k)).s2_R1_dzero]
    have hdzbar_k : ∀ k : ℕ, dzbar j (cplx (R₁_seq k)) 0 = 0 := fun k => by
      rw [dzbar_congr_of_eventuallyEq (hR₁_eq_ev_cplx k zero_mem_unitPolydisc) j]
      have hdiff : DifferentiableAt ℝ (sys_sub (φ₁ k)).R₁ 0 :=
        ((sys_sub (φ₁ k)).s2_smooth.contDiffAt
          (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp)
      have hcomp : fderiv ℝ (cplx (sys_sub (φ₁ k)).R₁) 0 =
          Complex.ofRealCLM.comp (fderiv ℝ (sys_sub (φ₁ k)).R₁ 0) :=
        (Complex.ofRealCLM.hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv
      simp [dzbar, dzbarDir, hcomp, (sys_sub (φ₁ k)).s2_R1_dzero]
    have h1' : Filter.Tendsto (fun k => dz j (cplx (R₁_seq k)) 0) Filter.atTop
        (nhds (dz j (cplx R₁) 0)) := by
      have heq_k : (fun k => dz j (cplx (R₁_seq k)) 0) =
          fun k => wirt (Pi.single j 1) 0 (cplx (R₁_seq k)) 0 := by
        funext k
        exact dz_eq_wirt j (SmoothNear.of_contDiffOn
          (((sys_sub (φ₁ k)).smooth_s1.sub hQ1_cd.contDiffOn).cplx)
          isOpen_unitPolydisc zero_mem_unitPolydisc)
      have heq_l : dz j (cplx R₁) 0 = wirt (Pi.single j 1) 0 (cplx R₁) 0 :=
        dz_eq_wirt j (SmoothNear.of_contDiffOn hR₁_cd.cplx isOpen_unitPolydisc zero_mem_unitPolydisc)
      rw [heq_k, heq_l]
      exact hR₁_tend zero_mem_unitPolydisc 1 (Pi.single j 1) 0 (by simp [midxAbs])
    have h2' : Filter.Tendsto (fun k => dzbar j (cplx (R₁_seq k)) 0) Filter.atTop
        (nhds (dzbar j (cplx R₁) 0)) := by
      have heq_k : (fun k => dzbar j (cplx (R₁_seq k)) 0) =
          fun k => wirt 0 (Pi.single j 1) (cplx (R₁_seq k)) 0 := by
        funext k
        exact dzbar_eq_wirt j (SmoothNear.of_contDiffOn
          (((sys_sub (φ₁ k)).smooth_s1.sub hQ1_cd.contDiffOn).cplx)
          isOpen_unitPolydisc zero_mem_unitPolydisc)
      have heq_l : dzbar j (cplx R₁) 0 = wirt 0 (Pi.single j 1) (cplx R₁) 0 :=
        dzbar_eq_wirt j (SmoothNear.of_contDiffOn hR₁_cd.cplx isOpen_unitPolydisc zero_mem_unitPolydisc)
      rw [heq_k, heq_l]
      exact hR₁_tend zero_mem_unitPolydisc 1 0 (Pi.single j 1) (by simp [midxAbs])
    simp_rw [hdz_k] at h1'
    simp_rw [hdzbar_k] at h2'
    exact ⟨tendsto_nhds_unique h1' tendsto_const_nhds,
      tendsto_nhds_unique h2' tendsto_const_nhds⟩
  have hR₁_df0 : fderiv ℝ R₁ 0 = 0 := by
    ext v_dir
    have hdiff : DifferentiableAt ℝ R₁ 0 :=
      (hR₁_cd.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
        (by simp)
    have hcomp : fderiv ℝ (cplx R₁) 0 v_dir = (fderiv ℝ R₁ 0 v_dir : ℂ) := by
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv
      exact congrArg (fun L => L v_dir) hc
    have h0c : fderiv ℝ (cplx R₁) 0 v_dir = 0 := by
      rw [← dzDir_add_dzbarDir v_dir (cplx R₁) 0, dzDir_eq_sum, dzbarDir_eq_sum]
      simp [hR₁_dz0]
    rw [h0c] at hcomp
    exact Complex.ofReal_eq_zero.mp hcomp.symm
  refine ⟨R₁, hR₁_cd, hR₁_0, hR₁_df0, fun w _ => by dsimp [R₁, Q₁]; ring, ?_, ?_, ?_, ?_⟩
  · intro α hα0 h1 hT
    have ht := hR₁_tend zero_mem_unitPolydisc T α 0 (by simpa)
    have h0k : (fun k => wirt α 0 (cplx (R₁_seq k)) 0) = fun _ => (0 : ℂ) := by
      funext k
      rw [hR₁_wirt_eq k α 0 zero_mem_unitPolydisc]
      exact (sys_sub (φ₁ k)).s2_va α hα0 h1 hT
    rw [h0k] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro j hj1 hjp
    have hsm_lim : SmoothNear (cplx R₁) 0 :=
      SmoothNear.of_contDiffOn hR₁_cd.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
    have heq_lim : dz j (dzbar j (cplx R₁)) 0 =
        wirt (Pi.single j 1) (Pi.single j 1) (cplx R₁) 0 :=
      dz_dzbar_eq_wirt j hsm_lim
    have heq_k : ∀ k, wirt (Pi.single j 1) (Pi.single j 1) (cplx (R₁_seq k)) 0 = 0 := fun k => by
      rw [hR₁_wirt_eq k (Pi.single j 1) (Pi.single j 1) zero_mem_unitPolydisc]
      have hsm_rk : SmoothNear (cplx (sys_sub (φ₁ k)).R₁) 0 :=
        SmoothNear.of_contDiffOn (sys_sub (φ₁ k)).s2_smooth.cplx
          isOpen_unitPolydisc zero_mem_unitPolydisc
      rw [← dz_dzbar_eq_wirt j hsm_rk]
      exact (sys_sub (φ₁ k)).s2_vb j hj1 hjp
    have ht := hR₁_tend zero_mem_unitPolydisc 2 (Pi.single j 1) (Pi.single j 1)
      (by simp [midxAbs])
    simp_rw [heq_k] at ht
    rw [heq_lim]
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro j α hj1 hjp hαT hα_le
    have hsm_lim : SmoothNear (cplx R₁) 0 :=
      SmoothNear.of_contDiffOn hR₁_cd.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
    have heq_lim : wirt α 0 (dzbar j (cplx R₁)) 0 = wirt α (Pi.single j 1) (cplx R₁) 0 := by
      rw [wirt_dzbar j α 0 hsm_lim, zero_add]
    have heq_k : ∀ k, wirt α (Pi.single j 1) (cplx (R₁_seq k)) 0 = 0 := fun k => by
      rw [hR₁_wirt_eq k α (Pi.single j 1) zero_mem_unitPolydisc]
      have hsm_rk : SmoothNear (cplx (sys_sub (φ₁ k)).R₁) 0 :=
        SmoothNear.of_contDiffOn (sys_sub (φ₁ k)).s2_smooth.cplx
          isOpen_unitPolydisc zero_mem_unitPolydisc
      rw [← zero_add (Pi.single j 1), ← wirt_dzbar j α 0 hsm_rk]
      exact (sys_sub (φ₁ k)).s2_vc j α hj1 hjp hαT hα_le
    have ht := hR₁_tend zero_mem_unitPolydisc (midxAbs α + 1) α (Pi.single j 1)
      (by simp [midxAbs])
    simp_rw [heq_k] at ht
    rw [heq_lim]
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro α β w hw
    have ht := hR₁_tend hw (midxAbs α + midxAbs β) α β le_rfl
    exact le_of_tendsto ht.norm (Filter.Eventually.of_forall fun k => by
      rw [hR₁_wirt_eq k α β hw]
      exact (sys_sub (φ₁ k)).s2_vd α β w hw)

private theorem limit_Rk_props {n T v p : ℕ} {K : ℕ → ℝ} {Λ_ext : _root_.List ℝ} {ε_sub : ℕ → ℝ}
    (sys_sub : ∀ k, RescaledClass (n := n) T v p Λ_ext K (ε_sub k))
    {φ₁ : ℕ → ℕ} {S_sys : Fin n → Cn n → ℝ}
    (hS_sm : ∀ i : Fin n, ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hS_pt : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ w ∈ unitPolydisc n, ∀ m : ℕ,
        WirtTendstoAt m w (fun k => cplx ((sys_sub (φ₁ k)).rSys i)) (cplx (S_sys i)))
    (hS_sm_near : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ {w : Cn n}, w ∈ unitPolydisc n →
        (∀ k, SmoothNear (cplx ((sys_sub (φ₁ k)).rSys i)) w) ∧ SmoothNear (cplx (S_sys i)) w) :
    ∃ Rk : Fin n → Cn n → ℝ,
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
        S_sys i w = 2 * (w i).re + Rk i w) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
          (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
          ‖wirt α β (cplx (Rk i)) w‖ ≤ K (midxAbs α + midxAbs β)) := by
  let Qi : Fin n → Cn n → ℝ := fun i w => 2 * (w i).re
  have hQi_cd : ∀ i : Fin n, ContDiff ℝ ∞ (Qi i) := fun i =>
    contDiff_const.mul (Complex.reCLM.contDiff.comp
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  let Rk : Fin n → Cn n → ℝ := fun i w => S_sys i w - Qi i w
  let Rk_seq : Fin n → ℕ → Cn n → ℝ := fun i k w => (sys_sub (φ₁ k)).rSys i w - Qi i w
  have hRk_eq_ev : ∀ (i : Fin n), p + 1 ≤ i.val → i.val < v →
      ∀ (k : ℕ) {w : Cn n}, w ∈ unitPolydisc n →
      Rk_seq i k =ᶠ[nhds w] (sys_sub (φ₁ k)).Rk i := by
    intro i hi1 hiv k w hw
    filter_upwards [isOpen_unitPolydisc.mem_nhds hw] with y hy
    dsimp only [Rk_seq, Qi]
    rw [(sys_sub (φ₁ k)).s3_eq i hi1 hiv y hy]
    ring
  have hRk_wirt_eq : ∀ (i : Fin n), p + 1 ≤ i.val → i.val < v →
      ∀ (k : ℕ) (α β : Fin n → ℕ) {w : Cn n}, w ∈ unitPolydisc n →
      wirt α β (cplx (Rk_seq i k)) w = wirt α β (cplx ((sys_sub (φ₁ k)).Rk i)) w := by
    intro i hi1 hiv k α β w hw
    refine wirt_congr_of_eventuallyEq α β ?_
    filter_upwards [hRk_eq_ev i hi1 hiv k hw] with y hy
    simp [cplx, hy]
  have hRk_tend : ∀ (i : Fin n), p + 1 ≤ i.val → i.val < v →
      ∀ {w : Cn n}, w ∈ unitPolydisc n → ∀ (m : ℕ),
      WirtTendstoAt m w (fun k => cplx (Rk_seq i k)) (cplx (Rk i)) := by
    intro i hi1 hiv w hw m
    have h1 : cplx (Rk i) = cplx (S_sys i) - cplx (Qi i) := by funext y; simp [Rk, cplx]
    have h2 : (fun k => cplx (Rk_seq i k)) =
        fun k => cplx ((sys_sub (φ₁ k)).rSys i) - cplx (Qi i) := by
      funext k y; simp [Rk_seq, cplx]
    rw [h1, h2]
    exact wirtTendstoAt_sub
      (hS_sm_near i (Or.inr ⟨hi1, hiv⟩) hw).1 (hS_sm_near i (Or.inr ⟨hi1, hiv⟩) hw).2
      (fun _ => SmoothNear.of_contDiff (contDiff_cplx (hQi_cd i)) w)
      (SmoothNear.of_contDiff (contDiff_cplx (hQi_cd i)) w)
      (hS_pt i (Or.inr ⟨hi1, hiv⟩) w hw m)
      (fun α β _ => tendsto_const_nhds)
  refine ⟨Rk, fun i _ _ => (hS_sm i).sub (hQi_cd i).contDiffOn,
    fun i _ _ w _ => by dsimp [Rk, Qi]; ring, ?_, ?_, ?_⟩
  · intro i hi1 hiv α h1 hT hα_le
    have ht := hRk_tend i hi1 hiv zero_mem_unitPolydisc T α 0 (by simpa)
    have h0k : (fun k => wirt α 0 (cplx (Rk_seq i k)) 0) = fun _ => (0 : ℂ) := by
      funext k
      rw [hRk_wirt_eq i hi1 hiv k α 0 zero_mem_unitPolydisc]
      exact (sys_sub (φ₁ k)).s3_via i hi1 hiv α h1 hT hα_le
    rw [h0k] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro i hi1 hiv
    have hsm_lim : SmoothNear (cplx (Rk i)) 0 :=
      SmoothNear.of_contDiffOn ((hS_sm i).sub (hQi_cd i).contDiffOn).cplx
        isOpen_unitPolydisc zero_mem_unitPolydisc
    have heq_lim : dz i (cplx (Rk i)) 0 = wirt (Pi.single i 1) 0 (cplx (Rk i)) 0 :=
      dz_eq_wirt i hsm_lim
    have heq_k : ∀ k, wirt (Pi.single i 1) 0 (cplx (Rk_seq i k)) 0 = 0 := fun k => by
      rw [hRk_wirt_eq i hi1 hiv k (Pi.single i 1) 0 zero_mem_unitPolydisc]
      have hsm_rk : SmoothNear (cplx ((sys_sub (φ₁ k)).Rk i)) 0 :=
        SmoothNear.of_contDiffOn ((sys_sub (φ₁ k)).s3_smooth i hi1 hiv).cplx
          isOpen_unitPolydisc zero_mem_unitPolydisc
      rw [← dz_eq_wirt i hsm_rk]
      exact (sys_sub (φ₁ k)).s3_vib i hi1 hiv
    have ht := hRk_tend i hi1 hiv zero_mem_unitPolydisc 1 (Pi.single i 1) 0 (by simp [midxAbs])
    simp_rw [heq_k] at ht
    rw [heq_lim]
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro i hi1 hiv α β w hw
    have ht := hRk_tend i hi1 hiv hw (midxAbs α + midxAbs β) α β le_rfl
    exact le_of_tendsto ht.norm (Filter.Eventually.of_forall fun k => by
      rw [hRk_wirt_eq i hi1 hiv k α β hw]
      exact (sys_sub (φ₁ k)).s3_vic i hi1 hiv α β w hw)

private theorem limit_psc_prop {n T v p : ℕ} {K : ℕ → ℝ} {Λ_ext : _root_.List ℝ} {ε_sub : ℕ → ℝ}
    (sys_sub : ∀ k, RescaledClass (n := n) T v p Λ_ext K (ε_sub k))
    (hvn : v < n) {φ₁ : ℕ → ℕ} {S_sys : Fin n → Cn n → ℝ}
    (hS_sm : ∀ i : Fin n, ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hS_lim : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ (Kc : Set (Cn n)), IsCompact Kc → Kc ⊆ unitPolydisc n →
      ∀ α β : Fin n → ℕ,
        TendstoUniformlyOn
          (fun j => wirt α β (cplx ((sys_sub (φ₁ j)).rSys i)))
          (wirt α β (cplx (S_sys i))) Filter.atTop Kc) :
    ∃ U_psc : Set (Cn n), IsOpen U_psc ∧ (0 : Cn n) ∈ U_psc ∧ U_psc ⊆ unitPolydisc n ∧
      LeviPscOn (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) U_psc := by
  let j₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hvn
  have hs_c2 : ∀ k : ℕ, ContDiffOn ℝ (2 : ℕ) ((sys_sub (φ₁ k)).s1) (unitPolydisc n) :=
    fun k => (sys_sub (φ₁ k)).smooth_s1.of_le (by simp)
  have hS_c2 : ContDiffOn ℝ (2 : ℕ) (S_sys j₀) (unitPolydisc n) :=
    (hS_sm j₀).of_le (by simp)
  have hhalf_sub : closedPolydiscR n (1 / 2) ⊆ unitPolydisc n :=
    closedPolydiscR_subset_polydiscR_of_lt (by norm_num)
  have hconv : Filter.Tendsto
      (fun k : ℕ => fullCTnormScalar 2 (closedPolydiscR n (1 / 2))
        (cplx ((sys_sub (φ₁ k)).s1 - S_sys j₀)))
      Filter.atTop (nhds 0) :=
    Catlin.Cited.arzelaAscoliSmooth_tendsto_sup_wirt_real_zero 2
      isOpen_unitPolydisc hhalf_sub hs_c2 hS_c2
      (fun α β _ => hS_lim j₀ (Or.inl rfl) (closedPolydiscR n (1 / 2))
        (isCompact_closedPolydiscR (1 / 2)) hhalf_sub α β)
  have hQ1_cd := contDiff_Q1 (p := p) j₀
  let Q₁ : Cn n → ℝ := fun w =>
    2 * (w j₀).re + ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0
  have hre_cd : ContDiff ℝ ∞ (fun w : Cn n => 2 * (w j₀).re) :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp
      ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  have hquad_cd : ContDiff ℝ ∞ (fun w : Cn n =>
      ∑ m : Fin n, if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0) := by
    refine ContDiff.sum fun m _ => ?_
    by_cases hm : 1 ≤ m.val ∧ m.val ≤ p
    · simp only [hm, and_self, ↓reduceIte]
      have hproj : ContDiff ℝ ∞ (fun w : Cn n => w m) :=
        ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
      have heq : (fun w : Cn n => ‖w m‖ ^ 2) = fun w => (w m).re ^ 2 + (w m).im ^ 2 := by
        funext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [heq]
      exact ((Complex.reCLM.contDiff.comp hproj).pow 2).add
        ((Complex.imCLM.contDiff.comp hproj).pow 2)
    · simp only [hm, ↓reduceIte]; exact contDiff_const
  have hdz0 : ∀ k : ℕ, dz j₀ (cplx ((sys_sub (φ₁ k)).s1)) 0 = 1 := by
    intro k
    have hS1_ev : cplx ((sys_sub (φ₁ k)).s1) =ᶠ[nhds 0]
        cplx Q₁ + cplx ((sys_sub (φ₁ k)).R₁) := by
      filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
      simp only [Pi.add_apply, cplx, RescaledClass.s1, (sys_sub (φ₁ k)).s2_eq w hw, Q₁, j₀,
        Complex.ofReal_add]
    rw [dz_congr_of_eventuallyEq hS1_ev j₀]
    have hQ1_diff : DifferentiableAt ℝ (cplx Q₁) 0 :=
      (contDiff_cplx hQ1_cd).differentiable (by simp) 0
    have hRk_diff : DifferentiableAt ℝ (cplx ((sys_sub (φ₁ k)).R₁)) 0 :=
      ((sys_sub (φ₁ k)).s2_smooth.cplx.contDiffAt
        (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp)
    rw [dz_add j₀ hQ1_diff hRk_diff]
    have hRk_0 : dz j₀ (cplx ((sys_sub (φ₁ k)).R₁)) 0 = 0 := by
      have hdiffR : DifferentiableAt ℝ ((sys_sub (φ₁ k)).R₁) 0 :=
        ((sys_sub (φ₁ k)).s2_smooth.contDiffAt
          (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt (by simp)
      have hc : fderiv ℝ (cplx ((sys_sub (φ₁ k)).R₁)) 0 =
          Complex.ofRealCLM.comp (fderiv ℝ ((sys_sub (φ₁ k)).R₁) 0) :=
        (Complex.ofRealCLM.hasFDerivAt.comp 0 hdiffR.hasFDerivAt).fderiv
      simp [dz, dzDir, hc, (sys_sub (φ₁ k)).s2_R1_dzero]
    have hre_0 : dz j₀ (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 = 1 := by
      have heq : cplx (fun w : Cn n => 2 * (w j₀).re) =
          (fun w => w j₀) + (fun w => starRingEnd ℂ (w j₀)) := by
        funext w; simp [cplx, Complex.add_conj]
      rw [heq]
      have hp : DifferentiableAt ℝ (fun w : Cn n => w j₀) 0 :=
        ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
      have hcp : DifferentiableAt ℝ (fun w : Cn n => starRingEnd ℂ (w j₀)) 0 :=
        (Complex.conjCLE.toContinuousLinearMap.comp
          ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).differentiableAt
      rw [dz_add j₀ hp hcp]
      have h1 : dz j₀ (fun w : Cn n => w j₀) 0 = 1 := by
        have hc : fderiv ℝ (fun w : Cn n => w j₀) 0 =
            ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ) :=
          ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.fderiv
        simp [dz, dzDir, hc, Cn.e]
        norm_num
      have h2 : dz j₀ (fun w : Cn n => starRingEnd ℂ (w j₀)) 0 = 0 := by
        have hc : fderiv ℝ (fun w : Cn n => starRingEnd ℂ (w j₀)) 0 =
            Complex.conjCLE.toContinuousLinearMap.comp
              ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ) :=
          (Complex.conjCLE.toContinuousLinearMap.comp
            ((EuclideanSpace.proj j₀ : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).hasFDerivAt.fderiv
        simp [dz, dzDir, hc, Cn.e]
      rw [h1, h2, add_zero]
    have hsum_0 : dz j₀ (cplx (fun w : Cn n =>
        ∑ m : Fin n, if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0)) 0 = 0 := by
      have hnorm_d : ∀ m : Fin n, DifferentiableAt ℝ (fun w : Cn n => ‖w m‖ ^ 2) 0 := fun m => by
        have heq : (fun w : Cn n => ‖w m‖ ^ 2) = fun w => (w m).re ^ 2 + (w m).im ^ 2 := by
          funext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [heq]
        have hproj :=
          ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt (x := (0 : Cn n))
        exact (((Complex.reCLM.hasFDerivAt.comp 0 hproj).pow 2).add
          ((Complex.imCLM.hasFDerivAt.comp 0 hproj).pow 2)).differentiableAt
      have hderiv_each : ∀ m : Fin n, fderiv ℝ (fun w : Cn n => ‖w m‖ ^ 2) 0 = 0 := fun m => by
        have heq : (fun w : Cn n => ‖w m‖ ^ 2) = fun w => (w m).re ^ 2 + (w m).im ^ 2 := by
          funext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [heq]
        have hproj :=
          ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt (x := (0 : Cn n))
        have hf : HasFDerivAt (fun w : Cn n => (w m).re ^ 2 + (w m).im ^ 2)
            ((2 • (Complex.reCLM ((0 : Cn n) m)) ^ (2 - 1)) •
                (Complex.reCLM.toContinuousLinearMap.comp
                  ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).restrictScalars ℝ)) +
              (2 • (Complex.imCLM ((0 : Cn n) m)) ^ (2 - 1)) •
                (Complex.imCLM.toContinuousLinearMap.comp
                  ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).restrictScalars ℝ))) 0 :=
          ((Complex.reCLM.hasFDerivAt.comp 0 hproj).pow 2).add
            ((Complex.imCLM.hasFDerivAt.comp 0 hproj).pow 2)
        rw [hf.fderiv]
        ext v; simp
      have hsum_d : fderiv ℝ (fun w : Cn n =>
          ∑ m : Fin n, if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0) 0 =
          ∑ m : Fin n, fderiv ℝ (fun w : Cn n =>
            if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0) 0 :=
        fderiv_fun_sum fun m _ => by
          split_ifs
          · exact hnorm_d m
          · exact differentiableAt_const 0
      have hf0 : fderiv ℝ (fun w : Cn n =>
          ∑ m : Fin n, if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0) 0 = 0 := by
        rw [hsum_d]
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs
        · exact hderiv_each m
        · exact fderiv_const_apply 0
      have hdiff_s : DifferentiableAt ℝ (fun w : Cn n =>
          ∑ m : Fin n, if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0) 0 :=
        (hquad_cd.differentiable (by simp)) 0
      have hc : fderiv ℝ (cplx fun w : Cn n =>
          ∑ m : Fin n, if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0) 0 =
          Complex.ofRealCLM.comp (fderiv ℝ (fun w : Cn n =>
            ∑ m : Fin n, if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0) 0) :=
        (Complex.ofRealCLM.hasFDerivAt.comp 0 hdiff_s.hasFDerivAt).fderiv
      rw [dz, dzDir, hc, hf0]
      simp
    have h1d : DifferentiableAt ℝ (cplx (fun w : Cn n => 2 * (w j₀).re)) 0 :=
      (contDiff_cplx hre_cd).differentiable (by simp) 0
    have h2d : DifferentiableAt ℝ (cplx (fun w : Cn n =>
        ∑ m : Fin n, if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0)) 0 :=
      (contDiff_cplx hquad_cd).differentiable (by simp) 0
    have hsplit : cplx Q₁ =
        cplx (fun w : Cn n => 2 * (w j₀).re) +
        cplx (fun w : Cn n => ∑ m : Fin n, if 1 ≤ m.val ∧ m.val ≤ p then ‖w m‖ ^ 2 else 0) := by
      funext w; simp [Q₁, cplx]
    rw [hsplit, dz_add j₀ h1d h2d, hre_0, hsum_0, add_zero, hRk_0, add_zero]
  obtain ⟨r_star, hr_star, hQ_open, h0_Q, hQ_sub, hQ_psc⟩ :=
    limitPsc hn_pos hs_c2 hS_c2 hconv (fun k => (sys_sub (φ₁ k)).s2_zero) hdz0
      (fun k => (sys_sub (φ₁ k)).s10_psc)
  exact ⟨_, hQ_open, h0_Q, hQ_sub, hQ_psc⟩

private theorem step5_limit_properties {n T v p : ℕ} {K : ℕ → ℝ} {Λ_ext : _root_.List ℝ}
    {ε_sub : ℕ → ℝ} (sys_sub : ∀ k, RescaledClass (n := n) T v p Λ_ext K (ε_sub k))
    (hpv : p + 1 ≤ v) (hvn : v < n) {w_sys : Fin n → C84.Word n} {useIm_sys : Fin n → Bool}
    (hfrozen : ∀ k, (sys_sub k).w = w_sys ∧ (sys_sub k).useIm = useIm_sys)
    {φ₁ : ℕ → ℕ} (hφ₁_mono : StrictMono φ₁)
    (hε_sub : ∀ k, ε_sub k ≤ 1 / ((k : ℝ) + 1))
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    (hS_sm : ∀ i : Fin n, ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hL_sm : ∀ j : Fin n, ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n))
    (hS_lim : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ (Kc : Set (Cn n)), IsCompact Kc → Kc ⊆ unitPolydisc n →
      ∀ α β : Fin n → ℕ,
        TendstoUniformlyOn
          (fun j => wirt α β (cplx ((sys_sub (φ₁ j)).rSys i)))
          (wirt α β (cplx (S_sys i))) Filter.atTop Kc)
    (hL_lim : ∀ (j m : Fin n), 1 ≤ j.val → j.val < v →
      ∀ (Kc : Set (Cn n)), IsCompact Kc → Kc ⊆ unitPolydisc n →
      ∀ α β : Fin n → ℕ,
        TendstoUniformlyOn
          (fun r => wirt α β (((sys_sub (φ₁ r)).L j).coeff m))
          (wirt α β ((L_sys j).coeff m)) Filter.atTop Kc) :
    (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx (S_sys i)) w‖ ≤ K (midxAbs α + midxAbs β)) ∧
    (∀ (j m : Fin n), 1 ≤ j.val → j.val < v →
      ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β ((L_sys j).coeff m) w‖ ≤ K (midxAbs α + midxAbs β)) ∧
    S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0 ∧
    (∃ R₁ : Cn n → ℝ,
      ContDiffOn ℝ ∞ R₁ (unitPolydisc n) ∧
      R₁ 0 = 0 ∧
      fderiv ℝ R₁ 0 = 0 ∧
      (∀ w ∈ unitPolydisc n,
        S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
          2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) ∧
      (∀ α : Fin n → ℕ, α ⟨0, Nat.zero_lt_of_lt hvn⟩ = 0 →
        1 ≤ midxAbs α → midxAbs α ≤ T → wirt α 0 (cplx R₁) 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx R₁) w‖ ≤ K (midxAbs α + midxAbs β))) ∧
    (∃ Rk : Fin n → Cn n → ℝ,
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
        S_sys i w = 2 * (w i).re + Rk i w) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
          (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
          ‖wirt α β (cplx (Rk i)) w‖ ≤ K (midxAbs α + midxAbs β))) ∧
    (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
      (K 0)⁻¹ ≤
        (CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (L_sys k)) (CVField.ofBar (L_sys k)) 0).re) ∧
    (K 0)⁻¹ ≤ ‖(leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).det‖ ∧
    (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
      (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
      ∀ w ∈ unitPolydisc n, (L_sys i).apply (cplx (S_sys k)) w = 0) ∧
    (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
      ∀ w ∈ unitPolydisc n,
        CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (L_sys i)) (CVField.ofBar (L_sys j)) w = 0) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (K 0)⁻¹ ≤
        ‖C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize L_sys (w_sys k)) 0‖) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ unitPolydisc n,
      S_sys k z = C84.realPartChoice (useIm_sys k)
        (C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize L_sys (w_sys k).tail) z)) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (K 0)⁻¹ ≤ ‖(L_sys k).apply (cplx (S_sys k)) 0‖) ∧
    (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      cplx (S_sys i) ∈ aclassList n Λ_ext (listRecip n Λ_ext i)) ∧
    (∀ j : Fin n, 1 ≤ j.val → j.val < v →
      L_sys j ∈ vclass10List n Λ_ext (listRecip n Λ_ext j)) ∧
    (∃ U_psc : Set (Cn n), IsOpen U_psc ∧ (0 : Cn n) ∈ U_psc ∧ U_psc ⊆ unitPolydisc n ∧
      LeviPscOn (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) U_psc) := by
  let j₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  have hS_pt : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ w ∈ unitPolydisc n, ∀ m : ℕ,
        WirtTendstoAt m w (fun k => cplx ((sys_sub (φ₁ k)).rSys i)) (cplx (S_sys i)) := by
    intro i hi w hw _ α β _
    exact (hS_lim i hi {w} isCompact_singleton (Set.singleton_subset_iff.mpr hw) α β).tendsto_at
      (Set.mem_singleton w)
  have hL_pt : ∀ (j r : Fin n), 1 ≤ j.val → j.val < v →
      ∀ w ∈ unitPolydisc n, ∀ m : ℕ,
        WirtTendstoAt m w (fun k => ((sys_sub (φ₁ k)).L j).coeff r) ((L_sys j).coeff r) := by
    intro j r hj1 hjv w hw _ α β _
    exact (hL_lim j r hj1 hjv {w} isCompact_singleton (Set.singleton_subset_iff.mpr hw) α β).tendsto_at
      (Set.mem_singleton w)
  have hS_sm_near : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ {w : Cn n}, w ∈ unitPolydisc n →
        (∀ k, SmoothNear (cplx ((sys_sub (φ₁ k)).rSys i)) w) ∧ SmoothNear (cplx (S_sys i)) w := by
    intro i hi w hw
    refine ⟨fun k => ?_, SmoothNear.of_contDiffOn (hS_sm i).cplx isOpen_unitPolydisc hw⟩
    rcases hi with h0 | ⟨h1, h2⟩
    · have hi0 : i = j₀ := Fin.ext h0
      rw [hi0]
      exact SmoothNear.of_contDiffOn (sys_sub (φ₁ k)).smooth_s1.cplx isOpen_unitPolydisc hw
    · exact SmoothNear.of_contDiffOn ((sys_sub (φ₁ k)).smooth_si i h1 h2).cplx
        isOpen_unitPolydisc hw
  have hL_sm_near : ∀ (j r : Fin n), 1 ≤ j.val → j.val < v →
      ∀ {w : Cn n}, w ∈ unitPolydisc n →
        (∀ k, SmoothNear (((sys_sub (φ₁ k)).L j).coeff r) w) ∧ SmoothNear ((L_sys j).coeff r) w := by
    intro j r hj1 hjv w hw
    exact ⟨fun k => SmoothNear.of_contDiffOn
        (((VField.contDiffOn_iff_coeff ((sys_sub (φ₁ k)).L j) (unitPolydisc n)).mp
          ((sys_sub (φ₁ k)).smooth_L j hj1 hjv)) r) isOpen_unitPolydisc hw,
      SmoothNear.of_contDiffOn
        (((VField.contDiffOn_iff_coeff (L_sys j) (unitPolydisc n)).mp (hL_sm j)) r)
        isOpen_unitPolydisc hw⟩
  have hS1_bds : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β (cplx (S_sys i)) w‖ ≤ K (midxAbs α + midxAbs β) := fun i hi α β w hw =>
    le_of_tendsto (hS_pt i hi w hw _ α β le_rfl).norm
      (Filter.Eventually.of_forall fun k => (sys_sub (φ₁ k)).s1_bound_s i hi α β w hw)
  have hS1_bdb : ∀ (j m : Fin n), 1 ≤ j.val → j.val < v →
      ∀ (α β : Fin n → ℕ), ∀ w ∈ unitPolydisc n,
        ‖wirt α β ((L_sys j).coeff m) w‖ ≤ K (midxAbs α + midxAbs β) := fun j m hj1 hjv α β w hw =>
    le_of_tendsto (hL_pt j m hj1 hjv w hw _ α β le_rfl).norm
      (Filter.Eventually.of_forall fun k => (sys_sub (φ₁ k)).s1_bound_b j m hj1 hjv α β w hw)
  have hS2_zero : S_sys j₀ 0 = 0 := by
    have ht := hS_pt j₀ (Or.inl rfl) 0 zero_mem_unitPolydisc 0 0 0 (by simp [midxAbs])
    have h0 : (fun k => wirt 0 0 (cplx ((sys_sub (φ₁ k)).rSys j₀)) 0) = fun _ => (0 : ℂ) := by
      funext k
      simp [j₀, (sys_sub (φ₁ k)).s2_zero, cplx]
    rw [h0] at ht
    have heq : wirt 0 0 (cplx (S_sys j₀)) 0 = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    simpa [cplx] using heq
  have hS2_R1 := limit_R1_props sys_sub hvn hS_sm hS_pt hS_sm_near hS2_zero
  have hS3_Rk := limit_Rk_props sys_sub hS_sm hS_pt hS_sm_near
  have hS4_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ p →
      (K 0)⁻¹ ≤
        (CVField.ddbar (cplx (S_sys j₀))
          (CVField.ofHol (L_sys k)) (CVField.ofBar (L_sys k)) 0).re := by
    intro k hk1 hkp
    have hkv : k.val < v := lt_of_le_of_lt hkp hpv
    have ht := wirtTendstoAt_vfield_ddbar
      (hS_sm_near j₀ (Or.inl rfl) zero_mem_unitPolydisc).1
      (hS_sm_near j₀ (Or.inl rfl) zero_mem_unitPolydisc).2
      (fun r m => (hL_sm_near k m hk1 hkv zero_mem_unitPolydisc).1 r)
      (fun m => (hL_sm_near k m hk1 hkv zero_mem_unitPolydisc).2)
      (fun r m => (hL_sm_near k m hk1 hkv zero_mem_unitPolydisc).1 r)
      (fun m => (hL_sm_near k m hk1 hkv zero_mem_unitPolydisc).2)
      (hS_pt j₀ (Or.inl rfl) 0 zero_mem_unitPolydisc 2)
      (fun m => hL_pt k m hk1 hkv 0 zero_mem_unitPolydisc 0)
      (fun m => hL_pt k m hk1 hkv 0 zero_mem_unitPolydisc 0)
    have ht0 := Complex.continuous_re.continuousAt.tendsto.comp (ht 0 0 (by simp [midxAbs]))
    simp only [wirt_zero] at ht0
    exact ge_of_tendsto ht0 (Filter.Eventually.of_forall fun r =>
      (sys_sub (φ₁ r)).s4_levi k hk1 hkp)
  have hS4_det :
      (K 0)⁻¹ ≤ ‖(leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0).det‖ := by
    have hmat : Filter.Tendsto
        (fun r => leviSubmatrix (sys_sub (φ₁ r)).L p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0)
        Filter.atTop
        (nhds (leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0)) := by
      change Filter.Tendsto
        (fun r (a b : Fin p) =>
          leviSubmatrix (sys_sub (φ₁ r)).L p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0 a b)
        Filter.atTop
        (nhds (fun a b : Fin p =>
          leviSubmatrix L_sys p (Nat.lt_of_lt_of_le hpv (Nat.le_of_lt hvn)) 0 a b))
      rw [tendsto_pi_nhds]; intro a
      rw [tendsto_pi_nhds]; intro b
      have ha1 : 1 ≤ (⟨a.val + 1, by omega⟩ : Fin n).val := by simp
      have hav : (⟨a.val + 1, by omega⟩ : Fin n).val < v := by
        change a.val + 1 < v; exact lt_of_le_of_lt a.isLt hpv
      have ht := hL_pt ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ ha1 hav
        0 zero_mem_unitPolydisc 0 0 0 (by simp [midxAbs])
      simpa [wirt_zero, leviSubmatrix] using ht
    have hdet := (continuous_id.matrix_det).continuousAt.tendsto.comp hmat
    exact ge_of_tendsto hdet.norm (Filter.Eventually.of_forall fun r => (sys_sub (φ₁ r)).s4_det)
  have hS5_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
      (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
      ∀ w ∈ unitPolydisc n, (L_sys i).apply (cplx (S_sys k)) w = 0 := by
    intro i k hi1 hiv hk hki w hw
    have ht := wirtTendstoAt_vfield_apply
      (fun r m => (hL_sm_near i m hi1 hiv hw).1 r)
      (fun m => (hL_sm_near i m hi1 hiv hw).2)
      (hS_sm_near k hk hw).1 (hS_sm_near k hk hw).2
      (fun m => hL_pt i m hi1 hiv w hw 0)
      (hS_pt k hk w hw 1)
    have ht0 := ht 0 0 (by simp [midxAbs])
    have h0r : (fun r => wirt 0 0 (((sys_sub (φ₁ r)).L i).apply
        (cplx ((sys_sub (φ₁ r)).rSys k))) w) = fun _ => (0 : ℂ) := by
      funext r
      simp only [wirt_zero]
      exact (sys_sub (φ₁ r)).s5_tang i k hi1 hiv hk hki w hw
    rw [h0r] at ht0
    have hres := tendsto_nhds_unique ht0 tendsto_const_nhds
    simpa only [wirt_zero] using hres
  have hS5_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
      ∀ w ∈ unitPolydisc n,
        CVField.ddbar (cplx (S_sys j₀))
          (CVField.ofHol (L_sys i)) (CVField.ofBar (L_sys j)) w = 0 := by
    intro i j hj1 hjp hi1 hiv hij w hw
    have hjv : j.val < v := lt_of_le_of_lt hjp hpv
    have ht := wirtTendstoAt_vfield_ddbar
      (hS_sm_near j₀ (Or.inl rfl) hw).1 (hS_sm_near j₀ (Or.inl rfl) hw).2
      (fun r m => (hL_sm_near i m hi1 hiv hw).1 r)
      (fun m => (hL_sm_near i m hi1 hiv hw).2)
      (fun r m => (hL_sm_near j m hj1 hjv hw).1 r)
      (fun m => (hL_sm_near j m hj1 hjv hw).2)
      (hS_pt j₀ (Or.inl rfl) w hw 2)
      (fun m => hL_pt i m hi1 hiv w hw 0)
      (fun m => hL_pt j m hj1 hjv w hw 0)
    have ht0 := ht 0 0 (by simp [midxAbs])
    have h0r : (fun r => wirt 0 0 (CVField.ddbar (cplx ((sys_sub (φ₁ r)).rSys j₀))
        (CVField.ofHol ((sys_sub (φ₁ r)).L i))
        (CVField.ofBar ((sys_sub (φ₁ r)).L j))) w) = fun _ => (0 : ℂ) := by
      funext r
      simp only [wirt_zero]
      exact (sys_sub (φ₁ r)).s5_orth i j hj1 hjp hi1 hiv hij w hw
    rw [h0r] at ht0
    have hres := tendsto_nhds_unique ht0 tendsto_const_nhds
    simpa only [wirt_zero] using hres
  have hS6_amp : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (K 0)⁻¹ ≤
        ‖C84.evalListDdbar (cplx (S_sys j₀)) (C84.Word.realize L_sys (w_sys k)) 0‖ := by
    intro k hk1 hkv
    have hα := (sys_sub 0).s6_alpha k hk1 hkv
    rw [(hfrozen 0).1] at hα
    have ht := wirtTendstoAt_evalListDdbar_realize (w_sys k) 0 0
      (hS_sm_near j₀ (Or.inl rfl) zero_mem_unitPolydisc).1
      (hS_sm_near j₀ (Or.inl rfl) zero_mem_unitPolydisc).2
      (hS_pt j₀ (Or.inl rfl) 0 zero_mem_unitPolydisc _)
      (fun x hx r m => (hL_sm_near x.1 m (by have := (hα.2 x hx).1; omega)
        (lt_of_le_of_lt (hα.2 x hx).2 hkv) zero_mem_unitPolydisc).1 r)
      (fun x hx m => (hL_sm_near x.1 m (by have := (hα.2 x hx).1; omega)
        (lt_of_le_of_lt (hα.2 x hx).2 hkv) zero_mem_unitPolydisc).2)
      (fun x hx m => hL_pt x.1 m (by have := (hα.2 x hx).1; omega)
        (lt_of_le_of_lt (hα.2 x hx).2 hkv) 0 zero_mem_unitPolydisc _)
    have ht0 := ht 0 0 (by simp [midxAbs])
    simp only [wirt_zero] at ht0
    exact ge_of_tendsto ht0.norm (Filter.Eventually.of_forall fun r => by
      have hwk : (sys_sub (φ₁ r)).w k = w_sys k := congrFun (hfrozen (φ₁ r)).1 k
      simpa [j₀, hwk] using (sys_sub (φ₁ r)).s6_amp k hk1 hkv)
  have hS6_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ unitPolydisc n,
      S_sys k z = C84.realPartChoice (useIm_sys k)
        (C84.evalListDdbar (cplx (S_sys j₀)) (C84.Word.realize L_sys (w_sys k).tail) z) := by
    intro k hk1 hkv z hz
    have hα := (sys_sub 0).s6_alpha k hk1 hkv
    rw [(hfrozen 0).1] at hα
    have htL := hS_pt k (Or.inr ⟨hk1, hkv⟩) z hz 0 0 0 (by simp [midxAbs])
    have htL' : Filter.Tendsto (fun r => ((sys_sub (φ₁ r)).rSys k z : ℂ)) Filter.atTop
        (nhds (S_sys k z : ℂ)) := by
      simpa [wirt_zero, cplx] using htL
    have htL_re := Complex.continuous_re.continuousAt.tendsto.comp htL'
    simp only [Complex.ofReal_re] at htL_re
    have htR := wirtTendstoAt_evalListDdbar_realize (w_sys k).tail 0 z
      (hS_sm_near j₀ (Or.inl rfl) hz).1 (hS_sm_near j₀ (Or.inl rfl) hz).2
      (hS_pt j₀ (Or.inl rfl) z hz _)
      (fun x hx r m => by
        have hx' := hα.2 x (_root_.List.mem_of_mem_tail hx)
        exact (hL_sm_near x.1 m (by omega) (lt_of_le_of_lt hx'.2 hkv) hz).1 r)
      (fun x hx m => by
        have hx' := hα.2 x (_root_.List.mem_of_mem_tail hx)
        exact (hL_sm_near x.1 m (by omega) (lt_of_le_of_lt hx'.2 hkv) hz).2)
      (fun x hx m => by
        have hx' := hα.2 x (_root_.List.mem_of_mem_tail hx)
        exact hL_pt x.1 m (by omega) (lt_of_le_of_lt hx'.2 hkv) z hz _)
    have htR0 := htR 0 0 (by simp [midxAbs])
    simp only [wirt_zero] at htR0
    have hcont_rc : Continuous (C84.realPartChoice (useIm_sys k)) := by
      cases useIm_sys k
      · exact Complex.continuous_re
      · exact Complex.continuous_im
    have htR_rc := hcont_rc.continuousAt.tendsto.comp htR0
    have heq_r : ∀ r, (sys_sub (φ₁ r)).rSys k z =
        C84.realPartChoice (useIm_sys k)
          (C84.evalListDdbar (cplx ((sys_sub (φ₁ r)).rSys j₀))
            (C84.Word.realize (sys_sub (φ₁ r)).L (w_sys k).tail) z) := fun r => by
      have hwk : (sys_sub (φ₁ r)).w k = w_sys k := congrFun (hfrozen (φ₁ r)).1 k
      have huim : (sys_sub (φ₁ r)).useIm k = useIm_sys k := congrFun (hfrozen (φ₁ r)).2 k
      simpa [hwk, huim] using (sys_sub (φ₁ r)).s6_xii k hk1 hkv z hz
    simp_rw [heq_r] at htL_re
    exact tendsto_nhds_unique htL_re htR_rc
  have hS7_piv : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (K 0)⁻¹ ≤ ‖(L_sys k).apply (cplx (S_sys k)) 0‖ := by
    intro k hk1 hkv
    have ht := wirtTendstoAt_vfield_apply
      (fun r m => (hL_sm_near k m (by omega) hkv zero_mem_unitPolydisc).1 r)
      (fun m => (hL_sm_near k m (by omega) hkv zero_mem_unitPolydisc).2)
      (hS_sm_near k (Or.inr ⟨hk1, hkv⟩) zero_mem_unitPolydisc).1
      (hS_sm_near k (Or.inr ⟨hk1, hkv⟩) zero_mem_unitPolydisc).2
      (fun m => hL_pt k m (by omega) hkv 0 zero_mem_unitPolydisc 0)
      (hS_pt k (Or.inr ⟨hk1, hkv⟩) 0 zero_mem_unitPolydisc 1)
    have ht0 := ht 0 0 (by simp [midxAbs])
    simp only [wirt_zero] at ht0
    exact ge_of_tendsto ht0.norm (Filter.Eventually.of_forall fun r =>
      (sys_sub (φ₁ r)).s7_piv k hk1 hkv)
  have hε_φ_le : ∀ k : ℕ, ε_sub (φ₁ k) ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have hk_le : k ≤ φ₁ k := hφ₁_mono.id_le k
    exact (hε_sub (φ₁ k)).trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hk_le))
  have hS8_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      cplx (S_sys i) ∈ aclassList n Λ_ext (listRecip n Λ_ext i) := by
    intro i hi
    refine ⟨(hS_sm_near i hi zero_mem_unitPolydisc).2, fun α β hwt => ?_⟩
    have hwt_eq : wt (listRecip n Λ_ext) α β = listWt Λ_ext (α + β) := by
      unfold wt listWt
      refine Finset.sum_congr rfl fun m _ => ?_
      simp
    have hexp_pos : 0 < listRecip n Λ_ext i - listWt Λ_ext (α + β) := by linarith
    have hrpow := rpow_tendsto_zero_of_le_inv_succ
      (fun k => (sys_sub (φ₁ k)).ε_pos) hε_φ_le hexp_pos
    have hrhs : Filter.Tendsto (fun k => K (midxAbs α + midxAbs β) *
        Real.rpow (ε_sub (φ₁ k)) (listRecip n Λ_ext i - listWt Λ_ext (α + β)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hrpow
    have hnorm0 : ‖wirt α β (cplx (S_sys i)) 0‖ ≤ 0 :=
      le_of_tendsto_of_tendsto (hS_pt i hi 0 zero_mem_unitPolydisc _ α β le_rfl).norm hrhs
        (Filter.Eventually.of_forall fun k => (sys_sub (φ₁ k)).s8_s i hi α β)
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  have hS8_b : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      L_sys j ∈ vclass10List n Λ_ext (listRecip n Λ_ext j) := by
    intro j hj1 hjv m
    refine ⟨(hL_sm_near j m hj1 hjv zero_mem_unitPolydisc).2, fun α β hwt => ?_⟩
    have hwt_eq : wt (listRecip n Λ_ext) α β = listWt Λ_ext (α + β) := by
      unfold wt listWt
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    have hexp_pos : 0 < listRecip n Λ_ext m - listRecip n Λ_ext j - listWt Λ_ext (α + β) := by
      linarith
    have hrpow := rpow_tendsto_zero_of_le_inv_succ
      (fun k => (sys_sub (φ₁ k)).ε_pos) hε_φ_le hexp_pos
    have hrhs : Filter.Tendsto (fun k => K (midxAbs α + midxAbs β) *
        Real.rpow (ε_sub (φ₁ k))
          (listRecip n Λ_ext m - listRecip n Λ_ext j - listWt Λ_ext (α + β)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hrpow
    have hnorm0 : ‖wirt α β ((L_sys j).coeff m) 0‖ ≤ 0 :=
      le_of_tendsto_of_tendsto (hL_pt j m hj1 hjv 0 zero_mem_unitPolydisc _ α β le_rfl).norm
        hrhs (Filter.Eventually.of_forall fun k => (sys_sub (φ₁ k)).s8_b j m hj1 hjv α β)
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  have hU_psc := limit_psc_prop sys_sub hvn hS_sm hS_lim
  exact ⟨hS1_bds, hS1_bdb, hS2_zero, hS2_R1, hS3_Rk, hS4_levi, hS4_det, hS5_tang, hS5_orth,
    hS6_amp, hS6_xii, hS7_piv, hS8_s, hS8_b, hU_psc⟩

private theorem step6_ltheta_convergence {n T v p : ℕ} {K : ℕ → ℝ} {Λ_ext : _root_.List ℝ}
    {ε_sub : ℕ → ℝ} (sys_sub : ∀ k, RescaledClass (n := n) T v p Λ_ext K (ε_sub k))
    {ρ₀ : ℝ} {U_θ : Set (Cn n)} {K''_L : ℕ → ℝ}
    (hρ₀ : ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hU_θ_open : IsOpen U_θ) (hρ₀_sub : closedPolydiscR n ρ₀ ⊆ U_θ)
    (hK''_L_pos : ∀ m, 0 < K''_L m)
    {φ₁ : ℕ → ℕ} {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    (hS_sm : ∀ i : Fin n, ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hL_sm : ∀ j : Fin n, ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n))
    (hS_lim : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ (Kc : Set (Cn n)), IsCompact Kc → Kc ⊆ unitPolydisc n →
      ∀ α β : Fin n → ℕ,
        TendstoUniformlyOn
          (fun j => wirt α β (cplx ((sys_sub (φ₁ j)).rSys i)))
          (wirt α β (cplx (S_sys i))) Filter.atTop Kc)
    (hL_lim : ∀ (j m : Fin n), 1 ≤ j.val → j.val < v →
      ∀ (Kc : Set (Cn n)), IsCompact Kc → Kc ⊆ unitPolydisc n →
      ∀ α β : Fin n → ℕ,
        TendstoUniformlyOn
          (fun r => wirt α β (((sys_sub (φ₁ r)).L j).coeff m))
          (wirt α β ((L_sys j).coeff m)) Filter.atTop Kc)
    (L_lim : Cn n → VField n)
    (hL_lim_cd : ∀ θ : Cn n, ContDiffOn ℝ ∞ (L_lim θ) U_θ)
    (hL_lim_pert : ∀ (m : ℕ) {η : ℝ}, 0 < η →
      ∃ δ_c : ℝ, 0 < δ_c ∧
        ∀ {s' : Fin n → Cn n → ℝ} {L' : Fin n → VField n},
          ContDiffOn ℝ ∞ (s' ⟨0, (sys_sub 0).n_pos⟩) (unitPolydisc n) →
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ContDiffOn ℝ ∞ (s' i) (unitPolydisc n)) →
          (∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L' j) (unitPolydisc n)) →
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2)) (cplx (s' i - S_sys i)) < δ_c) →
          (∀ (j k : Fin n), 1 ≤ j.val → j.val < v →
            fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2))
              ((L' j).coeff k - (L_sys j).coeff k) < δ_c) →
          ∃ L'_fn : Cn n → VField n,
            ∀ θ : Cn n,
              ContDiffOn ℝ ∞ (L'_fn θ) U_θ ∧
              (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (L'_fn θ).coeff s w = θ s) ∧
              (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
                ∀ w ∈ U_θ, (L'_fn θ).apply (cplx (s' i)) w = 0) ∧
              (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
                ∀ w ∈ U_θ,
                  CVField.ddbar (cplx (s' ⟨0, (sys_sub 0).n_pos⟩))
                    (CVField.ofHol (L'_fn θ)) (CVField.ofBar (L' j)) w = 0) ∧
              (∀ k : Fin n,
                fullCTnormScalar m (closedPolydiscR n ρ₀)
                  ((L'_fn θ).coeff k - (L_lim θ).coeff k) ≤ η * ‖θ‖))
    (Lθ_sub : ℕ → Cn n → VField n)
    (hLθ_spec : ∀ k : ℕ, ∀ θ : Cn n,
      ContDiffOn ℝ ∞ (Lθ_sub k θ) U_θ ∧
      (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (Lθ_sub k θ).coeff s w = θ s) ∧
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ w ∈ U_θ, (Lθ_sub k θ).apply (cplx ((sys_sub (φ₁ k)).rSys i)) w = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w ∈ U_θ,
          CVField.ddbar (cplx (sys_sub (φ₁ k)).s1)
            (CVField.ofHol (Lθ_sub k θ)) (CVField.ofBar ((sys_sub (φ₁ k)).L j)) w = 0) ∧
      (∀ (L' : VField n), ∀ w ∈ U_θ,
        (∀ s : Fin n, v ≤ s.val → L'.coeff s w = θ s) →
        (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          L'.apply (cplx ((sys_sub (φ₁ k)).rSys i)) w = 0) →
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          CVField.ddbar (cplx (sys_sub (φ₁ k)).s1)
            (CVField.ofHol L') (CVField.ofBar ((sys_sub (φ₁ k)).L j)) w = 0) →
        L' w = Lθ_sub k θ w) ∧
      (∀ (k' : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
        ‖wirt α β ((Lθ_sub k θ).coeff k') w‖ ≤
          (n : ℝ) * K''_L (midxAbs α + midxAbs β) * ‖θ‖) ∧
      (Lθ_sub k θ).coeff ⟨0, (sys_sub (φ₁ k)).n_pos⟩ 0 = 0 ∧
      (3 ≤ (sys_sub (φ₁ k)).lamNext → ∀ k' : Fin n, k'.val < v →
        ‖(Lθ_sub k θ).coeff k' 0‖ ≤
          K''_L 0 * Real.rpow (ε_sub (φ₁ k)) ((1 : ℝ) / 3) * ‖θ‖)) :
    (∀ (k : ℕ) (θ : Cn n),
      ‖θ‖ = 1 →
      ContDiffOn ℝ ∞ (Lθ_sub k θ) U_θ ∧
      (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (Lθ_sub k θ).coeff s w = θ s) ∧
      (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        ∀ w ∈ U_θ, (Lθ_sub k θ).apply (cplx ((sys_sub (φ₁ k)).rSys i)) w = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w ∈ U_θ,
          CVField.ddbar (cplx (sys_sub (φ₁ k)).s1)
            (CVField.ofHol (Lθ_sub k θ)) (CVField.ofBar ((sys_sub (φ₁ k)).L j)) w = 0) ∧
      (∀ (r : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
        ‖wirt α β ((Lθ_sub k θ).coeff r) w‖ ≤
          (max (1 : ℝ) (n : ℝ) * K''_L (midxAbs α + midxAbs β))) ∧
      (Lθ_sub k θ).coeff ⟨0, (sys_sub (φ₁ k)).n_pos⟩ 0 = 0 ∧
      (3 ≤ (sys_sub (φ₁ k)).lamNext → ∀ r : Fin n, r.val < v →
        ‖(Lθ_sub k θ).coeff r 0‖ ≤
          (max (1 : ℝ) (n : ℝ) * K''_L 0) * Real.rpow (ε_sub (φ₁ k)) ((1 : ℝ) / 3))) ∧
    (∀ (θ : Cn n),
      ‖θ‖ = 1 →
      ∀ (r : Fin n) (α β : Fin n → ℕ),
        Filter.Tendsto (fun k => wirt α β ((Lθ_sub k θ).coeff r) 0)
          Filter.atTop (nhds (wirt α β ((L_lim θ).coeff r) 0))) := by
  have h2n : 2 ≤ n := (sys_sub 0).two_le_n
  have hn_max : max (1 : ℝ) (n : ℝ) = (n : ℝ) := max_eq_right (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨?_, ?_⟩
  · intro k θ hθ1
    have hθ := hLθ_spec k θ
    refine ⟨hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, ?_, hθ.2.2.2.2.2.2.1, ?_⟩
    · intro r α β w hw
      have hbd := hθ.2.2.2.2.2.1 r α β w hw
      rw [hθ1, mul_one] at hbd
      simpa [hn_max] using hbd
    · intro h3 r hr
      have hbd := hθ.2.2.2.2.2.2.2 h3 r hr
      rw [hθ1, mul_one] at hbd
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hK0_nn : 0 ≤ K''_L 0 := (hK''_L_pos 0).le
      have hrp_nn : 0 ≤ Real.rpow (ε_sub (φ₁ k)) ((1 : ℝ) / 3) :=
        Real.rpow_nonneg (sys_sub (φ₁ k)).ε_pos.le _
      have hK_le : K''_L 0 ≤ max (1 : ℝ) (n : ℝ) * K''_L 0 := by
        rw [hn_max]; exact le_mul_of_one_le_left hK0_nn h1n
      exact hbd.trans (mul_le_mul_of_nonneg_right hK_le hrp_nn)
  · intro θ hθ1 r α β
    rw [Metric.tendsto_atTop]
    intro η hη
    let m := midxAbs α + midxAbs β
    obtain ⟨δ_c, hδ_c, hpert⟩ := hL_lim_pert m (η := η / 2) (half_pos hη)
    have hhalf_sub : closedPolydiscR n (1 / 2) ⊆ unitPolydisc n :=
      closedPolydiscR_subset_polydiscR_of_lt (by norm_num)
    have hS_ev : ∀ i : Fin n, ∀ᶠ k in Filter.atTop,
        (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
          fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2))
            (cplx ((sys_sub (φ₁ k)).rSys i - S_sys i)) < δ_c := by
      intro i
      by_cases hi : i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)
      · have hs_k_m2 : ∀ k, ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω)
            ((sys_sub (φ₁ k)).rSys i) (unitPolydisc n) := fun k => by
          rcases hi with h0 | ⟨h1, h2⟩
          · have hi0 : i = ⟨0, (sys_sub 0).n_pos⟩ := Fin.ext h0
            rw [hi0]; exact (sys_sub (φ₁ k)).smooth_s1.of_le (by simp)
          · exact ((sys_sub (φ₁ k)).smooth_si i h1 h2).of_le (by simp)
        have ht := Catlin.Cited.arzelaAscoliSmooth_tendsto_sup_wirt_real_zero (m + 2)
          isOpen_unitPolydisc hhalf_sub hs_k_m2 ((hS_sm i).of_le (by simp))
          (fun α' β' _ => hS_lim i hi (closedPolydiscR n (1 / 2))
            (isCompact_closedPolydiscR (1 / 2)) hhalf_sub α' β')
        exact ((tendsto_order.mp ht).2 δ_c hδ_c).mono fun k hk _ => hk
      · exact Filter.Eventually.of_forall fun k h => absurd h hi
    have hB_ev : ∀ jm : Fin n × Fin n, ∀ᶠ k in Filter.atTop,
        (1 ≤ jm.1.val ∧ jm.1.val < v) →
          fullCTnormScalar (m + 2) (closedPolydiscR n (1 / 2))
            (((sys_sub (φ₁ k)).L jm.1).coeff jm.2 - (L_sys jm.1).coeff jm.2) < δ_c := by
      intro jm
      by_cases hj : 1 ≤ jm.1.val ∧ jm.1.val < v
      · have hb_k_m2 : ∀ k, ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω)
            (((sys_sub (φ₁ k)).L jm.1).coeff jm.2) (unitPolydisc n) := fun k =>
          (((VField.contDiffOn_iff_coeff ((sys_sub (φ₁ k)).L jm.1) (unitPolydisc n)).mp
            ((sys_sub (φ₁ k)).smooth_L jm.1 hj.1 hj.2)) jm.2).of_le (by simp)
        have hB_m2 : ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω)
            ((L_sys jm.1).coeff jm.2) (unitPolydisc n) :=
          (((VField.contDiffOn_iff_coeff (L_sys jm.1) (unitPolydisc n)).mp
            (hL_sm jm.1)) jm.2).of_le (by simp)
        have ht := Catlin.Cited.arzelaAscoliSmooth_tendsto_sup_wirt_zero (m + 2)
          isOpen_unitPolydisc hhalf_sub hb_k_m2 hB_m2
          (fun α' β' _ => hL_lim jm.1 jm.2 hj.1 hj.2 (closedPolydiscR n (1 / 2))
            (isCompact_closedPolydiscR (1 / 2)) hhalf_sub α' β')
        exact ((tendsto_order.mp ht).2 δ_c hδ_c).mono fun k hk _ => hk
      · exact Filter.Eventually.of_forall fun k h => absurd h hj
    have hall_S := Filter.eventually_all.mpr hS_ev
    have hall_B := Filter.eventually_all.mpr hB_ev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hall_S.and hall_B)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hSk_dc, hBk_dc⟩ := hN k hk
    obtain ⟨L'_fn, hL'_fn⟩ := hpert (sys_sub (φ₁ k)).smooth_s1
      (fun i hi1 hiv => (sys_sub (φ₁ k)).smooth_si i hi1 hiv)
      (fun j hj1 hjv => (sys_sub (φ₁ k)).smooth_L j hj1 hjv)
      hSk_dc (fun j r' hj1 hjv => hBk_dc (j, r') ⟨hj1, hjv⟩)
    have hL'_eq : ∀ w ∈ U_θ, L'_fn θ w = Lθ_sub k θ w := fun w hw =>
      (hLθ_spec k θ).2.2.2.2.1 (L'_fn θ) w hw
        (fun s hs => (hL'_fn θ).2.1 s hs w hw)
        (fun i hi => (hL'_fn θ).2.2.1 i hi w hw)
        (fun j hj1 hjp => (hL'_fn θ).2.2.2.1 j hj1 hjp w hw)
    have h0ρ : (0 : Cn n) ∈ closedPolydiscR n ρ₀ := zero_mem_closedPolydiscR hρ₀.1.le
    have h0U : (0 : Cn n) ∈ U_θ := hρ₀_sub h0ρ
    have hev_0 : (L'_fn θ).coeff r =ᶠ[nhds 0] (Lθ_sub k θ).coeff r := by
      filter_upwards [hU_θ_open.mem_nhds h0U] with w hw
      simp only [VField.coeff_apply, hL'_eq w hw]
    have hwirt_eq : wirt α β ((Lθ_sub k θ).coeff r) 0 = wirt α β ((L'_fn θ).coeff r) 0 :=
      (wirt_congr_of_eventuallyEq α β hev_0).symm
    have hsub_sm : ContDiffOn ℝ ∞ ((L'_fn θ).coeff r - (L_lim θ).coeff r) U_θ :=
      (((VField.contDiffOn_iff_coeff (L'_fn θ) U_θ).mp (hL'_fn θ).1) r).sub
        (((VField.contDiffOn_iff_coeff (L_lim θ) U_θ).mp (hL_lim_cd θ)) r)
    have hbd_sub : ‖wirt α β ((L'_fn θ).coeff r - (L_lim θ).coeff r) 0‖ ≤
        fullCTnormScalar m (closedPolydiscR n ρ₀) ((L'_fn θ).coeff r - (L_lim θ).coeff r) :=
      norm_wirt_le_fullCTnormScalar_of_contDiffOn (isCompact_closedPolydiscR ρ₀)
        hU_θ_open hρ₀_sub hsub_sm le_rfl h0ρ
    have hsm1 : SmoothNear ((L'_fn θ).coeff r) 0 := SmoothNear.of_contDiffOn
      (((VField.contDiffOn_iff_coeff (L'_fn θ) U_θ).mp (hL'_fn θ).1) r) hU_θ_open h0U
    have hsm2 : SmoothNear ((L_lim θ).coeff r) 0 := SmoothNear.of_contDiffOn
      (((VField.contDiffOn_iff_coeff (L_lim θ) U_θ).mp (hL_lim_cd θ)) r) hU_θ_open h0U
    rw [Complex.dist_eq, hwirt_eq, ← wirt_sub α β hsm1 hsm2]
    have hpert_bd := (hL'_fn θ).2.2.2.2 r
    rw [hθ1, mul_one] at hpert_bd
    exact lt_of_le_of_lt (hbd_sub.trans hpert_bd) (half_lt_self hη)

end Helpers

/-- [c87:aux:W7b-72-class] Uniform class form of Catlin 1987, Proposition 7.2: for every `(n, T, K)` there exist `ε_* > 0` and `c_* > 0` such that every `ℬ ∈ 𝒮(v, p, Λ_{v+1}, K, ε)` (`v ≤ n - 1`, `ε ≤ ε_*`) admits a unit tail direction `θ ∈ S^{2(n-v)-1}` and an ordered `(v + 1)`-admissible weight-`1` word `𝓛_θ` with `|𝓛_θ ∂∂̄ s_1(0)| ≥ c_*`. -/
theorem prop72Class (n T : ℕ) {K : ℕ → ℝ} (hK : IsPackageSeq K) :
    ∃ (ε_star c_star ρ₀ : ℝ) (U_θ : Set (Cn n)) (K'' : ℕ → ℝ),
      ε_star ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      0 < c_star ∧
      ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      IsOpen U_θ ∧
      U_θ ⊆ unitPolydisc n ∧
      closedPolydiscR n ρ₀ ⊆ U_θ ∧
      (∀ m : ℕ, 0 < K'' m) ∧
      ∀ {v p : ℕ} {Λ_ext : _root_.List ℝ} {ε : ℝ}
        (sys : RescaledClass (n := n) T v p Λ_ext K ε),
        ε ≤ ε_star →
        ∃ (θ : Cn n) (Lθ : VField n) (w_θ : C84.Word n),
          (∀ j : Fin n, j.val < v → θ j = 0) ∧
          ‖θ‖ = 1 ∧
          ContDiffOn ℝ ∞ Lθ U_θ ∧
          (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s) ∧
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            ∀ w ∈ U_θ, Lθ.apply (cplx (sys.rSys i)) w = 0) ∧
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ w ∈ U_θ,
              CVField.ddbar (cplx sys.s1)
                (CVField.ofHol Lθ) (CVField.ofBar (sys.L j)) w = 0) ∧
          (∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
            ‖wirt α β (Lθ.coeff k) w‖ ≤ K'' (midxAbs α + midxAbs β)) ∧
          Lθ.coeff ⟨0, sys.n_pos⟩ 0 = 0 ∧
          (3 ≤ sys.lamNext → ∀ k : Fin n, k.val < v →
            ‖Lθ.coeff k 0‖ ≤ K'' 0 * Real.rpow ε ((1 : ℝ) / 3)) ∧
          2 ≤ w_θ.length ∧
          w_θ.IsRangeWord (p + 1) v ∧
          w_θ.IsOrdered ∧
          (1 ≤ w_θ.countIdx ⟨v, sys.hvn⟩ ∧
            (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
              (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1) ∧
          c_star ≤
            ‖C84.evalListDdbar (cplx sys.s1)
              (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ) 0‖ := by
  obtain ⟨ε₁, ρ₀, U_θ, K''_L, hε₁, hρ₀, hU_θ_open, hU_θ_half, hU_θ_unit, hρ₀_sub,
    hK''_L_pos, hK''_L_pkg, hLtheta_res, hLtheta_lim⟩ := Ltheta n T hK
  let K'' : ℕ → ℝ := fun m => max (1 : ℝ) (n : ℝ) * K''_L m
  have hK''_pos : ∀ m : ℕ, 0 < K'' m := fun m =>
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (hK''_L_pos m)
  suffices hmain : ∃ (ε_star c_star : ℝ),
      ε_star ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      0 < c_star ∧
      ∀ {v p : ℕ} {Λ_ext : _root_.List ℝ} {ε : ℝ}
        (sys : RescaledClass (n := n) T v p Λ_ext K ε),
        ε ≤ ε_star →
        ∃ (θ : Cn n) (Lθ : VField n) (w_θ : C84.Word n),
          (∀ j : Fin n, j.val < v → θ j = 0) ∧
          ‖θ‖ = 1 ∧
          ContDiffOn ℝ ∞ Lθ U_θ ∧
          (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s) ∧
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            ∀ w ∈ U_θ, Lθ.apply (cplx (sys.rSys i)) w = 0) ∧
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ w ∈ U_θ,
              CVField.ddbar (cplx sys.s1)
                (CVField.ofHol Lθ) (CVField.ofBar (sys.L j)) w = 0) ∧
          (∀ (k : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
            ‖wirt α β (Lθ.coeff k) w‖ ≤ K'' (midxAbs α + midxAbs β)) ∧
          Lθ.coeff ⟨0, sys.n_pos⟩ 0 = 0 ∧
          (3 ≤ sys.lamNext → ∀ k : Fin n, k.val < v →
            ‖Lθ.coeff k 0‖ ≤ K'' 0 * Real.rpow ε ((1 : ℝ) / 3)) ∧
          2 ≤ w_θ.length ∧
          w_θ.IsRangeWord (p + 1) v ∧
          w_θ.IsOrdered ∧
          (1 ≤ w_θ.countIdx ⟨v, sys.hvn⟩ ∧
            (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
              (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1) ∧
          c_star ≤
            ‖C84.evalListDdbar (cplx sys.s1)
              (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ) 0‖ by
    obtain ⟨ε_star, c_star, hε_star, hc_star, hres⟩ := hmain
    exact ⟨ε_star, c_star, ρ₀, U_θ, K'', hε_star, hc_star, hρ₀, hU_θ_open, hU_θ_unit, hρ₀_sub,
      hK''_pos, hres⟩
  by_contra hcontra
  -- Step 1 & 2 (Finiteness / Contradiction hypothesis): extract a sequence `sys_seq k` failing
  -- with `ε_k ≤ min ε₁ (1 / (k + 1))` and `c_* = 1 / (k + 1)`.
  have step1_2 :
      ∃ (v_seq p_seq : ℕ → ℕ) (Λ_seq : ℕ → _root_.List ℝ) (ε_seq : ℕ → ℝ)
        (sys_seq : ∀ k : ℕ, RescaledClass (n := n) T (v_seq k) (p_seq k) (Λ_seq k) K (ε_seq k)),
        ∀ k : ℕ, ε_seq k ≤ min ε₁ (1 / ((k : ℝ) + 1)) ∧
          ∀ (θ : Cn n) (w_θ : C84.Word n),
            (∀ j : Fin n, j.val < v_seq k → θ j = 0) →
            ‖θ‖ = 1 →
            2 ≤ w_θ.length →
            w_θ.IsRangeWord (p_seq k + 1) (v_seq k) →
            w_θ.IsOrdered →
            1 ≤ w_θ.countIdx ⟨v_seq k, (sys_seq k).hvn⟩ →
            (∑ μ : Fin n, if p_seq k + 1 ≤ μ.val ∧ μ.val ≤ v_seq k then
              (w_θ.countIdx μ : ℝ) / (Λ_seq k).getD μ.val 0 else 0) = 1 →
            ∀ (Lθ : VField n),
              (ContDiffOn ℝ ∞ Lθ U_θ ∧
              (∀ s : Fin n, v_seq k ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s) ∧
              (∀ i : Fin n, (i.val = 0 ∨ (p_seq k + 1 ≤ i.val ∧ i.val < v_seq k)) →
                ∀ w ∈ U_θ, Lθ.apply (cplx ((sys_seq k).rSys i)) w = 0) ∧
              (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p_seq k →
                ∀ w ∈ U_θ,
                  CVField.ddbar (cplx (sys_seq k).s1)
                    (CVField.ofHol Lθ) (CVField.ofBar ((sys_seq k).L j)) w = 0) ∧
              (∀ (r : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
                ‖wirt α β (Lθ.coeff r) w‖ ≤ K'' (midxAbs α + midxAbs β)) ∧
              Lθ.coeff ⟨0, (sys_seq k).n_pos⟩ 0 = 0 ∧
              (3 ≤ (sys_seq k).lamNext → ∀ r : Fin n, r.val < v_seq k →
                ‖Lθ.coeff r 0‖ ≤ K'' 0 * Real.rpow (ε_seq k) ((1 : ℝ) / 3))) →
              ‖C84.evalListDdbar (cplx (sys_seq k).s1)
                (C84.Word.realize (sharpFieldOf (v_seq k) (sys_seq k).L Lθ) w_θ) 0‖ <
                1 / ((k : ℝ) + 1) := by
    have hfail : ∀ k : ℕ, ∃ (v p : ℕ) (Λ_ext : _root_.List ℝ) (ε : ℝ)
        (sys : RescaledClass (n := n) T v p Λ_ext K ε),
        ε ≤ min ε₁ (1 / ((k : ℝ) + 1)) ∧
        ¬ ∃ (θ : Cn n) (Lθ : VField n) (w_θ : C84.Word n),
          (∀ j : Fin n, j.val < v → θ j = 0) ∧
          ‖θ‖ = 1 ∧
          ContDiffOn ℝ ∞ Lθ U_θ ∧
          (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s) ∧
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            ∀ w ∈ U_θ, Lθ.apply (cplx (sys.rSys i)) w = 0) ∧
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ w ∈ U_θ,
              CVField.ddbar (cplx sys.s1)
                (CVField.ofHol Lθ) (CVField.ofBar (sys.L j)) w = 0) ∧
          (∀ (r : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
            ‖wirt α β (Lθ.coeff r) w‖ ≤ K'' (midxAbs α + midxAbs β)) ∧
          Lθ.coeff ⟨0, sys.n_pos⟩ 0 = 0 ∧
          (3 ≤ sys.lamNext → ∀ r : Fin n, r.val < v →
            ‖Lθ.coeff r 0‖ ≤ K'' 0 * Real.rpow ε ((1 : ℝ) / 3)) ∧
          2 ≤ w_θ.length ∧
          w_θ.IsRangeWord (p + 1) v ∧
          w_θ.IsOrdered ∧
          (1 ≤ w_θ.countIdx ⟨v, sys.hvn⟩ ∧
            (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
              (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1) ∧
          1 / ((k : ℝ) + 1) ≤
            ‖C84.evalListDdbar (cplx sys.s1)
              (C84.Word.realize (sharpFieldOf v sys.L Lθ) w_θ) 0‖ := by
      intro k
      by_contra hk
      apply hcontra
      refine ⟨min ε₁ (1 / ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1),
        ⟨lt_min hε₁.1 (by positivity), (min_le_left _ _).trans hε₁.2⟩, by positivity, ?_⟩
      intro v p Λ_ext ε sys hε
      by_contra hno
      exact hk ⟨v, p, Λ_ext, ε, sys, hε, hno⟩
    let v_seq : ℕ → ℕ := fun k => (hfail k).choose
    let p_seq : ℕ → ℕ := fun k => (hfail k).choose_spec.choose
    let Λ_seq : ℕ → _root_.List ℝ := fun k => (hfail k).choose_spec.choose_spec.choose
    let ε_seq : ℕ → ℝ := fun k => (hfail k).choose_spec.choose_spec.choose_spec.choose
    let sys_seq : ∀ k : ℕ, RescaledClass (n := n) T (v_seq k) (p_seq k) (Λ_seq k) K (ε_seq k) :=
      fun k => (hfail k).choose_spec.choose_spec.choose_spec.choose_spec.choose
    refine ⟨v_seq, p_seq, Λ_seq, ε_seq, sys_seq, fun k => ?_⟩
    have hk := (hfail k).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    refine ⟨hk.1, fun θ w_θ hθ0 hθ1 hw_len hw_rng hw_ord hw_cnt hw_sum Lθ hLθ => ?_⟩
    by_contra hge
    rw [not_lt] at hge
    exact hk.2 ⟨θ, Lθ, w_θ, hθ0, hθ1, hLθ.1, hLθ.2.1, hLθ.2.2.1, hLθ.2.2.2.1, hLθ.2.2.2.2.1,
      hLθ.2.2.2.2.2.1, hLθ.2.2.2.2.2.2, hw_len, hw_rng, hw_ord, ⟨hw_cnt, hw_sum⟩, hge⟩
  obtain ⟨v_seq, p_seq, Λ_seq, ε_seq, sys_seq, hfail_seq⟩ := step1_2
  -- Step 3 (Freezing discrete data): pass to a subsequence `φ₀` on which
  -- `(v, p, Λ_ext, w_sys, useIm_sys, alphaBar, betaBar)` are constant.
  have step3 :
      ∃ (v p : ℕ) (Λ_ext : _root_.List ℝ) (ε_sub : ℕ → ℝ)
        (sys_sub : ∀ k : ℕ, RescaledClass (n := n) T v p Λ_ext K (ε_sub k))
        (w_sys : Fin n → C84.Word n) (useIm_sys : Fin n → Bool)
        (alphaBar betaBar : Fin n → ℕ) (φ₀ : ℕ → ℕ),
        StrictMono φ₀ ∧
        (∀ k : ℕ, ε_sub k ≤ min ε₁ (1 / ((k : ℝ) + 1))) ∧
        (∀ k : ℕ, (sys_sub k).w = w_sys ∧ (sys_sub k).useIm = useIm_sys ∧
          (sys_sub k).alphaBar = alphaBar ∧ (sys_sub k).betaBar = betaBar) ∧
        (∀ (k : ℕ) (θ : Cn n) (w_θ : C84.Word n) (Lθ : VField n),
          (∀ j : Fin n, j.val < v → θ j = 0) →
          ‖θ‖ = 1 →
          2 ≤ w_θ.length →
          w_θ.IsRangeWord (p + 1) v →
          w_θ.IsOrdered →
          1 ≤ w_θ.countIdx ⟨v, (sys_sub k).hvn⟩ →
          (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
            (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1 →
          ContDiffOn ℝ ∞ Lθ U_θ →
          (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, Lθ.coeff s w = θ s) →
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            ∀ w ∈ U_θ, Lθ.apply (cplx ((sys_sub k).rSys i)) w = 0) →
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ w ∈ U_θ,
              CVField.ddbar (cplx (sys_sub k).s1)
                (CVField.ofHol Lθ) (CVField.ofBar ((sys_sub k).L j)) w = 0) →
          (∀ (r : Fin n) (α β : Fin n → ℕ), ∀ w ∈ U_θ,
            ‖wirt α β (Lθ.coeff r) w‖ ≤ K'' (midxAbs α + midxAbs β)) →
          Lθ.coeff ⟨0, (sys_sub k).n_pos⟩ 0 = 0 →
          (3 ≤ (sys_sub k).lamNext → ∀ r : Fin n, r.val < v →
            ‖Lθ.coeff r 0‖ ≤ K'' 0 * Real.rpow (ε_sub k) ((1 : ℝ) / 3)) →
          ‖C84.evalListDdbar (cplx (sys_sub k).s1)
            (C84.Word.realize (sharpFieldOf v (sys_sub k).L Lθ) w_θ) 0‖ <
            1 / ((k : ℝ) + 1)) := by
    have hT_ge2 : 2 ≤ T := by
      have hpv0 := (sys_seq 0).hpv
      have hlen0 := (sys_seq 0).hΛ_len
      have h1_lt : 1 < (Λ_seq 0).length := by omega
      have h2 := ((sys_seq 0).hΛ_mem.2.2.2.1 1 h1_lt le_rfl).1
      have hle := ((sys_seq 0).hΛ_mem.2.2.2.1 1 h1_lt le_rfl).2
      have hR : (2 : ℝ) ≤ (T : ℝ) := h2.trans hle
      exact_mod_cast hR
    have hT_ge1 : 1 ≤ T := by omega
    have hGP_fin : (GammaPrime n 1 T).Finite := GammaPrime_finite n 1 T
    have hWords_fin : {w : C84.Word n | w.length ≤ n * T}.Finite := finite_list_length_le (n * T)
    let _ : Finite (GammaPrime n 1 T) := hGP_fin.to_subtype
    let _ : Finite {w : C84.Word n | w.length ≤ n * T} := hWords_fin.to_subtype
    let discType :=
      Fin n × Fin n × (GammaPrime n 1 T) ×
        (Fin n → {w : C84.Word n | w.length ≤ n * T}) ×
        (Fin n → Bool) × (Fin n → Fin (T + 1)) × (Fin n → Fin (T + 1))
    have hw_len_bound : ∀ (k : ℕ) (j : Fin n),
        (if p_seq k + 1 ≤ j.val ∧ j.val < v_seq k then (sys_seq k).w j else []).length ≤ n * T := by
      intro k j
      split_ifs with hj
      · have hα := (sys_seq k).s6_alpha j hj.1 hj.2
        have hγ := (sys_seq k).s6_gamma j hj.1 hj.2
        rw [← sum_countIdx_eq_length ((sys_seq k).w j)]
        have hterm : ∀ μ : Fin n, ((sys_seq k).w j).countIdx μ ≤ T := by
          intro μ
          by_cases hμ : p_seq k + 1 ≤ μ.val ∧ μ.val ≤ j.val
          · have hμ_len : μ.val < (Λ_seq k).length := by
              rw [(sys_seq k).hΛ_len]
              omega
            have hμ_ge1 : 1 ≤ μ.val := by omega
            have hΛ_bd := (sys_seq k).hΛ_mem.2.2.2.1 μ.val hμ_len hμ_ge1
            have hget : (Λ_seq k).getD μ.val 0 = (Λ_seq k)[μ.val]'hμ_len := by simp [hμ_len]
            have hsingle_ite :
                (if p_seq k + 1 ≤ μ.val ∧ μ ≤ j then
                  (((sys_seq k).w j).countIdx μ : ℝ) / (Λ_seq k).getD μ.val 0 else 0) ≤
                  ∑ m : Fin n, if p_seq k + 1 ≤ m.val ∧ m ≤ j then
                    (((sys_seq k).w j).countIdx m : ℝ) / (Λ_seq k).getD m.val 0 else 0 := by
              refine Finset.single_le_sum (f := fun m : Fin n =>
                if p_seq k + 1 ≤ m.val ∧ m ≤ j then
                  (((sys_seq k).w j).countIdx m : ℝ) / (Λ_seq k).getD m.val 0 else 0)
                (fun m _ => ?_) (Finset.mem_univ μ)
              split_ifs with hm
              · have hm_len : m.val < (Λ_seq k).length := by
                  rw [(sys_seq k).hΛ_len]
                  have : m ≤ j := hm.2
                  omega
                have hm_pos : 0 < (Λ_seq k).getD m.val 0 := by
                  have hgetm : (Λ_seq k).getD m.val 0 = (Λ_seq k)[m.val]'hm_len := by
                    simp [hm_len]
                  rw [hgetm]
                  exact entry_pos_of_mem_GammaPrime (sys_seq k).hΛ_mem m.val hm_len
                exact div_nonneg (Nat.cast_nonneg _) hm_pos.le
              · exact le_rfl
            have hsingle : (((sys_seq k).w j).countIdx μ : ℝ) / (Λ_seq k).getD μ.val 0 ≤ 1 := by
              have hcond : p_seq k + 1 ≤ μ.val ∧ μ ≤ j := ⟨hμ.1, hμ.2⟩
              simpa only [hcond, and_self, ↓reduceIte, hγ.2] using hsingle_ite
            rw [hget] at hsingle
            have hΛ_pos : 0 < (Λ_seq k)[μ.val]'hμ_len :=
              entry_pos_of_mem_GammaPrime (sys_seq k).hΛ_mem μ.val hμ_len
            have hle_Λ : (((sys_seq k).w j).countIdx μ : ℝ) ≤ (Λ_seq k)[μ.val]'hμ_len :=
              (div_le_one hΛ_pos).mp hsingle
            have hle_T : (((sys_seq k).w j).countIdx μ : ℝ) ≤ (T : ℝ) := hle_Λ.trans hΛ_bd.2
            exact_mod_cast hle_T
          · rw [countIdx_eq_zero_of_not_range hα hμ]
            exact Nat.zero_le T
        calc ∑ μ : Fin n, ((sys_seq k).w j).countIdx μ
            ≤ ∑ _ : Fin n, T := Finset.sum_le_sum fun μ _ => hterm μ
          _ = n * T := by simp
      · simp
    have hs9_bound : ∀ (k : ℕ) (j : Fin n),
        (sys_seq k).alphaBar j < T + 1 ∧ (sys_seq k).betaBar j < T + 1 := by
      intro k j
      have hwt := (sys_seq k).s9_wt
      have hne : Λ_seq k ≠ [] := ne_nil_of_mem_GammaPrime (sys_seq k).hΛ_mem
      rw [listWt_eq_sum_div_tildeLambdaVec hne] at hwt
      have hsingle_raw :
          (((sys_seq k).alphaBar + (sys_seq k).betaBar) j : ℝ) /
            tildeLambdaVec n (Λ_seq k) j ≤
            ∑ m : Fin n, (((sys_seq k).alphaBar + (sys_seq k).betaBar) m : ℝ) /
              tildeLambdaVec n (Λ_seq k) m := by
        refine Finset.single_le_sum (f := fun m : Fin n =>
          (((sys_seq k).alphaBar + (sys_seq k).betaBar) m : ℝ) / tildeLambdaVec n (Λ_seq k) m)
          (fun m _ => ?_) (Finset.mem_univ j)
        exact div_nonneg (Nat.cast_nonneg _)
          (tildeLambdaVec_pos_of_mem_GammaPrime (sys_seq k).hΛ_mem m).le
      have hsingle : (((sys_seq k).alphaBar j + (sys_seq k).betaBar j : ℕ) : ℝ) /
          tildeLambdaVec n (Λ_seq k) j ≤ 1 := by
        rw [hwt] at hsingle_raw
        simpa only [Pi.add_apply] using hsingle_raw
      have hpos := tildeLambdaVec_pos_of_mem_GammaPrime (sys_seq k).hΛ_mem j
      have hle_tl : (((sys_seq k).alphaBar j + (sys_seq k).betaBar j : ℕ) : ℝ) ≤
          tildeLambdaVec n (Λ_seq k) j :=
        (div_le_one hpos).mp hsingle
      have hle_T : (((sys_seq k).alphaBar j + (sys_seq k).betaBar j : ℕ) : ℝ) ≤ (T : ℝ) :=
        hle_tl.trans (tildeLambdaVec_le_T_of_mem_GammaPrime (sys_seq k).hΛ_mem hT_ge1 j)
      have hsum_le : (sys_seq k).alphaBar j + (sys_seq k).betaBar j ≤ T := by
        exact_mod_cast hle_T
      omega
    let x_disc : ℕ → discType := fun k =>
      (⟨v_seq k, (sys_seq k).hvn⟩,
       ⟨p_seq k, (sys_seq k).p_lt_n⟩,
       ⟨Λ_seq k, (sys_seq k).hΛ_mem⟩,
       fun j => ⟨if p_seq k + 1 ≤ j.val ∧ j.val < v_seq k then (sys_seq k).w j else [],
         hw_len_bound k j⟩,
       (sys_seq k).useIm,
       fun j => ⟨(sys_seq k).alphaBar j, (hs9_bound k j).1⟩,
       fun j => ⟨(sys_seq k).betaBar j, (hs9_bound k j).2⟩)
    obtain ⟨a_disc, φ₀, hφ₀_mono, hφ₀_const⟩ := Catlin.Cited.compactnessSphere_finite x_disc
    let v : ℕ := a_disc.1.val
    let p : ℕ := a_disc.2.1.val
    let Λ_ext : _root_.List ℝ := a_disc.2.2.1.val
    let w_sys : Fin n → C84.Word n := fun j => (a_disc.2.2.2.1 j).val
    let useIm_sys : Fin n → Bool := a_disc.2.2.2.2.1
    let alphaBar : Fin n → ℕ := fun j => (a_disc.2.2.2.2.2.1 j).val
    let betaBar : Fin n → ℕ := fun j => (a_disc.2.2.2.2.2.2 j).val
    have hv_eq : ∀ k : ℕ, v_seq (φ₀ k) = v := fun k =>
      congrArg (fun d : discType => d.1.val) (hφ₀_const k)
    have hp_eq : ∀ k : ℕ, p_seq (φ₀ k) = p := fun k =>
      congrArg (fun d : discType => d.2.1.val) (hφ₀_const k)
    have hΛ_eq : ∀ k : ℕ, Λ_seq (φ₀ k) = Λ_ext := fun k =>
      congrArg (fun d : discType => d.2.2.1.val) (hφ₀_const k)
    have hw_eq : ∀ k : ℕ,
        (fun j => if p_seq (φ₀ k) + 1 ≤ j.val ∧ j.val < v_seq (φ₀ k) then
          (sys_seq (φ₀ k)).w j else []) = w_sys := fun k => by
      funext j
      exact congrArg (fun d : discType => (d.2.2.2.1 j).val) (hφ₀_const k)
    have huim_eq : ∀ k : ℕ, (sys_seq (φ₀ k)).useIm = useIm_sys := fun k =>
      congrArg (fun d : discType => d.2.2.2.2.1) (hφ₀_const k)
    have haB_eq : ∀ k : ℕ, (sys_seq (φ₀ k)).alphaBar = alphaBar := fun k => by
      funext j
      exact congrArg (fun d : discType => (d.2.2.2.2.2.1 j).val) (hφ₀_const k)
    have hbB_eq : ∀ k : ℕ, (sys_seq (φ₀ k)).betaBar = betaBar := fun k => by
      funext j
      exact congrArg (fun d : discType => (d.2.2.2.2.2.2 j).val) (hφ₀_const k)
    let ε_sub : ℕ → ℝ := fun k => ε_seq (φ₀ k)
    let sys_sub : ∀ k : ℕ, RescaledClass (n := n) T v p Λ_ext K (ε_sub k) :=
      fun k => castRescaledClass (hv_eq k) (hp_eq k) (hΛ_eq k) (sys_seq (φ₀ k))
    refine ⟨v, p, Λ_ext, ε_sub, sys_sub, w_sys, useIm_sys, alphaBar, betaBar, φ₀,
      hφ₀_mono, ?_, ?_, ?_⟩
    · intro k
      have hk1 := (hfail_seq (φ₀ k)).1
      have hk_le : k ≤ φ₀ k := hφ₀_mono.id_le k
      have hdiv_le : (1 : ℝ) / ((φ₀ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_le)
      exact hk1.trans (min_le_min le_rfl hdiv_le)
    · intro k
      refine ⟨?_, huim_eq k, haB_eq k, hbB_eq k⟩
      change (fun j : Fin n => if p + 1 ≤ j.val ∧ j.val < v then (sys_seq (φ₀ k)).w j else []) =
        w_sys
      rw [← hw_eq k]
      funext j
      simp only [hp_eq k, hv_eq k]
    · intro k θ w_θ Lθ hθ0 hθ1 hw_len hw_rng hw_ord hw_cnt hw_sum
        hL_sm hL_tail hL_tan hL_orth hL_bd hL_0 hL_lam3
      have hk_le : k ≤ φ₀ k := hφ₀_mono.id_le k
      have hdiv_lt : (1 : ℝ) / ((φ₀ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_le)
      have hfail_k := (hfail_seq (φ₀ k)).2 θ w_θ
        (fun j hj => hθ0 j (hv_eq k ▸ hj)) hθ1 hw_len
        (hp_eq k ▸ hv_eq k ▸ hw_rng) hw_ord
        (by
          have hcnt_eq : (⟨v_seq (φ₀ k), (sys_seq (φ₀ k)).hvn⟩ : Fin n) = ⟨v, (sys_sub k).hvn⟩ :=
            Fin.ext (hv_eq k)
          rwa [hcnt_eq])
        (by
          have hsum' : (∑ μ : Fin n, if p_seq (φ₀ k) + 1 ≤ μ.val ∧ μ.val ≤ v_seq (φ₀ k) then
              (w_θ.countIdx μ : ℝ) / (Λ_seq (φ₀ k)).getD μ.val 0 else 0) =
              (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
              (w_θ.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) := by
            simp only [hv_eq k, hp_eq k, hΛ_eq k]
          exact hsum'.trans hw_sum)
        Lθ
        ⟨hL_sm,
          fun s hs => hL_tail s (hv_eq k ▸ hs),
          fun i hi => hL_tan i (by
            rcases hi with h0 | ⟨h1, h2⟩
            · exact Or.inl h0
            · exact Or.inr ⟨hp_eq k ▸ h1, hv_eq k ▸ h2⟩),
          fun j hj1 hjp => hL_orth j hj1 (hp_eq k ▸ hjp),
          hL_bd,
          hL_0,
          fun h3 r hr => hL_lam3 (h3.trans_eq (castRescaledClass_lamNext (hv_eq k) (hp_eq k) (hΛ_eq k)
            (sys_seq (φ₀ k))).symm) r (hv_eq k ▸ hr)⟩
      have h_eq :
          C84.evalListDdbar (cplx (sys_sub k).s1)
            (C84.Word.realize (sharpFieldOf v (sys_sub k).L Lθ) w_θ) 0 =
          C84.evalListDdbar (cplx (sys_seq (φ₀ k)).s1)
            (C84.Word.realize (sharpFieldOf (v_seq (φ₀ k)) (sys_seq (φ₀ k)).L Lθ) w_θ) 0 := by
        simp only [sys_sub, castRescaledClass, RescaledClass.s1, hv_eq k]
      rw [h_eq]
      exact lt_of_lt_of_le hfail_k hdiv_lt
  obtain ⟨v, p, Λ_ext, ε_sub, sys_sub, w_sys, useIm_sys, alphaBar, betaBar, φ₀,
    hφ₀_mono, hε_sub, hfrozen, hfail_sub⟩ := step3
  have hpv : p + 1 ≤ v := (sys_sub 0).hpv
  have hvn : v < n := (sys_sub 0).hvn
  have hΛ_len : Λ_ext.length = v + 1 := (sys_sub 0).hΛ_len
  have hΛ_mem : Λ_ext ∈ GammaPrime n 1 T := (sys_sub 0).hΛ_mem
  have hΛ_two : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2 :=
    (sys_sub 0).hΛ_two
  -- Step 4 (Compactness): extract `S_sys`, `L_sys`, and subsequence `φ₁` via `arzelaAscoliSmooth`.
  obtain ⟨S_sys, L_sys, φ₁, hφ₁_mono, hS_sm, hL_sm, hS_lim, hL_lim⟩ :=
    step4_arzela_ascoli hK sys_sub hvn
  have hS_pt : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ w ∈ unitPolydisc n, ∀ m : ℕ,
        WirtTendstoAt m w (fun k => cplx ((sys_sub (φ₁ k)).rSys i)) (cplx (S_sys i)) := by
    intro i hi w hw _ α β _
    exact (hS_lim i hi {w} isCompact_singleton (Set.singleton_subset_iff.mpr hw) α β).tendsto_at
      (Set.mem_singleton w)
  have hL_pt : ∀ (j r : Fin n), 1 ≤ j.val → j.val < v →
      ∀ w ∈ unitPolydisc n, ∀ m : ℕ,
        WirtTendstoAt m w (fun k => ((sys_sub (φ₁ k)).L j).coeff r) ((L_sys j).coeff r) := by
    intro j r hj1 hjv w hw _ α β _
    exact (hL_lim j r hj1 hjv {w} isCompact_singleton (Set.singleton_subset_iff.mpr hw) α β).tendsto_at
      (Set.mem_singleton w)
  have hS_sm_near : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ∀ {w : Cn n}, w ∈ unitPolydisc n →
        (∀ k, SmoothNear (cplx ((sys_sub (φ₁ k)).rSys i)) w) ∧ SmoothNear (cplx (S_sys i)) w := by
    intro i hi w hw
    refine ⟨fun k => ?_, SmoothNear.of_contDiffOn (hS_sm i).cplx isOpen_unitPolydisc hw⟩
    rcases hi with h0 | ⟨h1, h2⟩
    · have hi0 : i = ⟨0, Nat.zero_lt_of_lt hvn⟩ := Fin.ext h0
      rw [hi0]
      exact SmoothNear.of_contDiffOn (sys_sub (φ₁ k)).smooth_s1.cplx isOpen_unitPolydisc hw
    · exact SmoothNear.of_contDiffOn ((sys_sub (φ₁ k)).smooth_si i h1 h2).cplx
        isOpen_unitPolydisc hw
  have hL_sm_near : ∀ (j r : Fin n), 1 ≤ j.val → j.val < v →
      ∀ {w : Cn n}, w ∈ unitPolydisc n →
        (∀ k, SmoothNear (((sys_sub (φ₁ k)).L j).coeff r) w) ∧ SmoothNear ((L_sys j).coeff r) w := by
    intro j r hj1 hjv w hw
    exact ⟨fun k => SmoothNear.of_contDiffOn
        (((VField.contDiffOn_iff_coeff ((sys_sub (φ₁ k)).L j) (unitPolydisc n)).mp
          ((sys_sub (φ₁ k)).smooth_L j hj1 hjv)) r) isOpen_unitPolydisc hw,
      SmoothNear.of_contDiffOn
        (((VField.contDiffOn_iff_coeff (L_sys j) (unitPolydisc n)).mp (hL_sm j)) r)
        isOpen_unitPolydisc hw⟩
  -- Step 5 (Limit properties): verify `(S1)-(S8)` and limit pseudoconvexity via `limitPsc`.
  obtain ⟨hS1_bds, hS1_bdb, hS2_zero, hS2_R1, hS3_Rk, hS4_levi, hS4_det, hS5_tang, hS5_orth,
    hS6_amp, hS6_xii, hS7_piv, hS8_s, hS8_b, ⟨U_psc, hU_psc_open, h0_psc, hU_psc_sub, h_psc⟩⟩ :=
    step5_limit_properties sys_sub hpv hvn (fun k => ⟨(hfrozen k).1, (hfrozen k).2.1⟩)
      hφ₁_mono (fun k => (hε_sub k).trans (min_le_right _ _)) hS_sm hL_sm hS_lim hL_lim
  -- Step 6 (Limit fields): construct `L_lim` and prove jet convergence of `Lθ_k` to `L_lim` at `0`.
  have hΛ_ge3_lt : ∀ (i : ℕ), p + 1 ≤ i → ∀ (hiv : i < v),
      3 ≤ Λ_ext[i]'(by rw [hΛ_len]; exact Nat.lt_succ_of_lt hiv) :=
    (lambdaGeThree (sys_sub 0)).1
  obtain ⟨_, L_lim, _, hL_lim_all, hL_lim_pert⟩ := hLtheta_lim hpv hvn hΛ_len hΛ_mem
    hΛ_two hΛ_ge3_lt (hS_sm ⟨0, Nat.zero_lt_of_lt hvn⟩)
    (fun i _ _ => hS_sm i) (fun j _ _ => hL_sm j)
    hS1_bds hS1_bdb hS2_zero hS2_R1 hS3_Rk hS4_levi hS4_det hS5_tang hS5_orth
    hS7_piv hS8_s hS8_b
  let hres_k := fun k : ℕ =>
    hLtheta_res (sys_sub (φ₁ k)) ((hε_sub (φ₁ k)).trans (min_le_left _ _))
  let Lθ_sub : ℕ → Cn n → VField n := fun k => (hres_k k).choose_spec.choose
  obtain ⟨hLθ_sub, hLθ_conv⟩ := step6_ltheta_convergence sys_sub hρ₀ hU_θ_open hρ₀_sub hK''_L_pos
    hS_sm hL_sm hS_lim hL_lim L_lim (fun θ => (hL_lim_all θ).1) hL_lim_pert Lθ_sub
    (fun k θ => by
      have h := (hres_k k).choose_spec.choose_spec.2 θ
      exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)
  -- Step 7 ((7.5)): limit evaluation `V_P(ℬ, θ) = 0`.
  have step7 :
      ∀ (θ : Cn n) (w : C84.Word n),
        (∀ j : Fin n, j.val < v → θ j = 0) →
        ‖θ‖ = 1 →
        2 ≤ w.length →
        w.IsRangeWord (p + 1) v →
        w.IsOrdered →
        1 ≤ w.countIdx ⟨v, hvn⟩ →
        (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
          (w.countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1 →
        C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize (sharpFieldOf v L_sys (L_lim θ)) w) 0 = 0 := by
    intro θ w hθ0 hθ1 hw_len hw_rng hw_ord hw_cnt hw_sum
    let j₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
    have h0U_θ : (0 : Cn n) ∈ U_θ := hρ₀_sub (zero_mem_closedPolydiscR hρ₀.1.le)
    have ht_eval := wirtTendstoAt_evalListDdbar_realize w 0 0
      (F_seq := fun k => sharpFieldOf v (sys_sub (φ₁ k)).L (Lθ_sub k θ))
      (F := sharpFieldOf v L_sys (L_lim θ))
      (hS_sm_near j₀ (Or.inl rfl) zero_mem_unitPolydisc).1
      (hS_sm_near j₀ (Or.inl rfl) zero_mem_unitPolydisc).2
      (hS_pt j₀ (Or.inl rfl) 0 zero_mem_unitPolydisc (0 + w.length))
      (fun x hx k m => by
        have hxb := hw_rng.2 x hx
        by_cases hxv : x.1.val = v
        · simp only [sharpFieldOf, hxv, ↓reduceIte]
          exact SmoothNear.of_contDiffOn
            (((VField.contDiffOn_iff_coeff (Lθ_sub k θ) U_θ).mp
              (hLθ_sub k θ hθ1).1) m) hU_θ_open h0U_θ
        · have hlt : x.1.val < v := lt_of_le_of_ne hxb.2 hxv
          simp only [sharpFieldOf, hxv, ↓reduceIte]
          exact (hL_sm_near x.1 m (by omega) hlt zero_mem_unitPolydisc).1 k)
      (fun x hx m => by
        have hxb := hw_rng.2 x hx
        by_cases hxv : x.1.val = v
        · simp only [sharpFieldOf, hxv, ↓reduceIte]
          exact SmoothNear.of_contDiffOn
            (((VField.contDiffOn_iff_coeff (L_lim θ) U_θ).mp (hL_lim_all θ).1) m) hU_θ_open h0U_θ
        · have hlt : x.1.val < v := lt_of_le_of_ne hxb.2 hxv
          simp only [sharpFieldOf, hxv, ↓reduceIte]
          exact (hL_sm_near x.1 m (by omega) hlt zero_mem_unitPolydisc).2)
      (fun x hx m => by
        have hxb := hw_rng.2 x hx
        by_cases hxv : x.1.val = v
        · simp only [sharpFieldOf, hxv, ↓reduceIte]
          intro α β _
          exact hLθ_conv θ hθ1 m α β
        · have hlt : x.1.val < v := lt_of_le_of_ne hxb.2 hxv
          simp only [sharpFieldOf, hxv, ↓reduceIte]
          exact hL_pt x.1 m (by omega) hlt 0 zero_mem_unitPolydisc (0 + w.length))
    have ht0 := ht_eval 0 0 (by simp [midxAbs])
    simp only [wirt_zero] at ht0
    have hbd_k : ∀ k : ℕ,
        ‖C84.evalListDdbar (cplx ((sys_sub (φ₁ k)).rSys j₀))
          (C84.Word.realize (sharpFieldOf v (sys_sub (φ₁ k)).L (Lθ_sub k θ)) w) 0‖ ≤
          1 / ((k : ℝ) + 1) := by
      intro k
      have hLθk := hLθ_sub k θ hθ1
      have hlt := hfail_sub (φ₁ k) θ w (Lθ_sub k θ) hθ0 hθ1 hw_len hw_rng hw_ord
        (by simpa using hw_cnt) hw_sum hLθk.1 hLθk.2.1 hLθk.2.2.1 hLθk.2.2.2.1
        hLθk.2.2.2.2.1 hLθk.2.2.2.2.2.1 hLθk.2.2.2.2.2.2
      have hk_le : k ≤ φ₁ k := hφ₁_mono.id_le k
      have hdiv_le : (1 : ℝ) / ((φ₁ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_le)
      exact (hlt.le).trans hdiv_le
    have hnorm0 :
        ‖C84.evalListDdbar (cplx (S_sys j₀))
          (C84.Word.realize (sharpFieldOf v L_sys (L_lim θ)) w) 0‖ ≤ 0 :=
      le_of_tendsto_of_tendsto ht0.norm tendsto_one_div_add_atTop_nhds_zero_nat
        (Filter.Eventually.of_forall hbd_k)
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  -- Step 8 ((7.6)): `(K 0)⁻¹ ≤ ‖wirt alphaBar betaBar (cplx S₁) 0‖`.
  have step8 :
      listWt Λ_ext (alphaBar + betaBar) = 1 ∧
      0 < tailAbs v (alphaBar + betaBar) ∧
      (K 0)⁻¹ ≤ ‖wirt alphaBar betaBar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩)) 0‖ := by
    refine ⟨?_, ?_, ?_⟩
    · have ha := (hfrozen 0).2.2.1
      have hb := (hfrozen 0).2.2.2
      have hwt := (sys_sub 0).s9_wt
      rwa [ha, hb] at hwt
    · have ha := (hfrozen 0).2.2.1
      have hb := (hfrozen 0).2.2.2
      have htp := (sys_sub 0).s9_tail_pos
      rwa [ha, hb] at htp
    · let j₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
      have ht := hS_pt j₀ (Or.inl rfl) 0 zero_mem_unitPolydisc
        (midxAbs alphaBar + midxAbs betaBar) alphaBar betaBar le_rfl
      exact ge_of_tendsto ht.norm (Filter.Eventually.of_forall fun k => by
        have ha : (sys_sub (φ₁ k)).alphaBar = alphaBar := (hfrozen (φ₁ k)).2.2.1
        have hb : (sys_sub (φ₁ k)).betaBar = betaBar := (hfrozen (φ₁ k)).2.2.2
        simpa [j₀, ha, hb] using (sys_sub (φ₁ k)).s9_amp)
  -- Dichotomy: `Λ_ext[v] = 2 ∨ 3 ≤ Λ_ext[v]`.
  have hlam_dich :
      Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) = 2 ∨
      3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) := by
    have hv_lt : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
    by_cases hlt : p + 1 < v
    · right
      have h3p1 : 3 ≤ Λ_ext[p + 1]'(by rw [hΛ_len]; omega) :=
        (lambdaGeThree (sys_sub 0)).1 (p + 1) le_rfl hlt
      exact h3p1.trans (mono_of_mem_GammaPrime hΛ_mem (by rw [hΛ_len]; omega) hv_lt (by omega))
    · have hveq : v = p + 1 := Nat.le_antisymm (Nat.le_of_not_lt hlt) hpv
      have h1v : 1 ≤ v := by omega
      obtain ⟨a, ha1, ha_sum⟩ := hΛ_mem.2.2.2.2.2 v h1v hv_lt
      have hsplit : (∑ i ∈ Finset.Icc 1 v, (a i : ℝ) / Λ_ext.getD i 0) =
          (∑ i ∈ Finset.Icc 1 p, (a i : ℝ) / 2) +
            (a v : ℝ) / Λ_ext[v]'hv_lt := by
        conv_lhs => rw [hveq, Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1)]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          have hilt : i < Λ_ext.length := by rw [hΛ_len]; omega
          have hget : Λ_ext.getD i 0 = Λ_ext[i]'hilt := by simp [hilt]
          rw [hget, hΛ_two i hilt hi'.1 hi'.2]
        · conv_lhs => rw [← hveq]
          simp [hv_lt]
      let M : ℕ := ∑ i ∈ Finset.Icc 1 p, a i
      have hM_sum : (∑ i ∈ Finset.Icc 1 p, (a i : ℝ) / 2) = (M : ℝ) / 2 := by
        simp only [M, Nat.cast_sum, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hsplit, hM_sum] at ha_sum
      have h2lam : 2 ≤ Λ_ext[v]'hv_lt := (hΛ_mem.2.2.2.1 v hv_lt h1v).1
      have hlam_pos : 0 < Λ_ext[v]'hv_lt := by linarith
      have hav1 : 1 ≤ a v := ha1
      have hterm_pos : 0 < (a v : ℝ) / Λ_ext[v]'hv_lt :=
        div_pos (by exact_mod_cast Nat.succ_le_iff.mp (by omega)) hlam_pos
      have hM_lt : (M : ℝ) < 2 := by linarith
      have hM_nat : M < 2 := by exact_mod_cast hM_lt
      have hM_cases : M = 0 ∨ M = 1 := by omega
      rcases hM_cases with hM0 | hM1
      · have heq : (a v : ℝ) / Λ_ext[v]'hv_lt = 1 := by
          rw [hM0, Nat.cast_zero, zero_div, zero_add] at ha_sum
          exact ha_sum
        have hlam_eq : Λ_ext[v]'hv_lt = (a v : ℝ) := by
          field_simp at heq
          linarith
        have h2av : 2 ≤ a v := by exact_mod_cast (by linarith [h2lam, hlam_eq] : (2 : ℝ) ≤ (a v : ℝ))
        rcases eq_or_lt_of_le h2av with h2 | h3
        · left; rw [hlam_eq, ← h2]; norm_num
        · right; rw [hlam_eq]; exact_mod_cast h3
      · have heq : (a v : ℝ) / Λ_ext[v]'hv_lt = 1 / 2 := by
          rw [hM1, Nat.cast_one] at ha_sum
          linarith
        have hlam_eq : Λ_ext[v]'hv_lt = 2 * (a v : ℝ) := by
          field_simp at heq
          linarith
        rcases eq_or_lt_of_le hav1 with h1 | h2
        · left; rw [hlam_eq, ← h1]; norm_num
        · right
          have : (4 : ℝ) ≤ 2 * (a v : ℝ) := by
            have : (2 : ℝ) ≤ (a v : ℝ) := by exact_mod_cast h2
            linarith
          linarith
  have hS6_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w_sys k).length :=
    fun k hk1 hkv => by have h := (sys_sub 0).s6_len k hk1 hkv; rwa [(hfrozen 0).1] at h
  have hS6_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (w_sys k).IsRangeWord (p + 1) k.val :=
    fun k hk1 hkv => by have h := (sys_sub 0).s6_alpha k hk1 hkv; rwa [(hfrozen 0).1] at h
  have hS6_beta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (w_sys k).IsOrdered :=
    fun k hk1 hkv => by have h := (sys_sub 0).s6_beta k hk1 hkv; rwa [(hfrozen 0).1] at h
  have hS6_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      1 ≤ (w_sys k).countIdx k ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((w_sys k).countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1 :=
    fun k hk1 hkv => by have h := (sys_sub 0).s6_gamma k hk1 hkv; rwa [(hfrozen 0).1] at h
  have hS2_R1' : ∃ R₁ : Cn n → ℝ,
      ContDiffOn ℝ ∞ R₁ (unitPolydisc n) ∧
      R₁ 0 = 0 ∧
      fderiv ℝ R₁ 0 = 0 ∧
      (∀ w ∈ unitPolydisc n,
        S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
          2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) ∧
      (∀ α : Fin n → ℕ, α ⟨0, Nat.zero_lt_of_lt hvn⟩ = 0 →
        1 ≤ midxAbs α → midxAbs α ≤ T → wirt α 0 (cplx R₁) 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx R₁)) 0 = 0) := by
    obtain ⟨R₁, hR1⟩ := hS2_R1
    exact ⟨R₁, hR1.1, hR1.2.1, hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2.1,
      hR1.2.2.2.2.2.1, hR1.2.2.2.2.2.2.1⟩
  have hK0_inv_pos : 0 < (K 0)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hK.2)
  rcases hlam_dich with hlam2 | hlam_ge3
  · -- Step 9 (Case `λ_{v+1} = 2`): contradiction via `caseLambdaTwo`.
    have step9 : False := by
      have hL_lim_c2 : ∀ θ : Cn n,
          ContDiffOn ℝ ∞ (L_lim θ) U_θ ∧
          (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (L_lim θ).coeff s w = θ s) ∧
          (L_lim θ).coeff ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0 :=
        fun θ => ⟨(hL_lim_all θ).1, (hL_lim_all θ).2.2.1, (hL_lim_all θ).2.2.2.2.2.2.1⟩
      exact (caseLambdaTwo hpv hvn hΛ_len hΛ_mem hΛ_two hlam2 (hS_sm ⟨0, Nat.zero_lt_of_lt hvn⟩)
        hS2_zero hS2_R1' hS6_len hS6_alpha hS6_gamma (h_psc 0 h0_psc hS2_zero)
        hU_θ_open (hρ₀_sub (zero_mem_closedPolydiscR hρ₀.1.le)) hL_lim_c2 step7).2
        hK0_inv_pos step8.1 step8.2.1 step8.2.2
    exact step9
  · -- Step 10 (Case `λ_{v+1} ≥ 3`): `hypCheck` + `interface1987` give `IsTailFree v B_norm.r1`.
    let Λ_c84 : C84.Weight n := c84WeightOfGammaPrime hΛ_mem
    let D_lim : C84.BoundaryData n :=
      { r := S_sys
        L := L_sys
        c := tildeLambdaVec n Λ_ext
        w := w_sys
        useIm := useIm_sys }
    let U_mat : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j =>
        if p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v ∧
            tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i then
          dz j (cplx (S_sys i)) 0
        else 0
    let Φ' : Cn n → Cn n :=
      fun ζ => Cn.mk (((1 : Matrix (Fin n) (Fin n) ℂ) +
        ∑ m ∈ Finset.Ico 1 n, (-U_mat) ^ m).mulVec fun k => ζ k)
    have step10 :
        C84.W4.IsTailFree v (((C84.truncation Λ_c84 D_lim).pullback Φ').r ⟨0, Nat.zero_lt_of_lt hvn⟩) := by
      have hL_lim_hc : ∀ θ : Cn n,
          ContDiffOn ℝ ∞ (L_lim θ) U_θ ∧
          (∀ s : Fin n, v ≤ s.val → ∀ w ∈ U_θ, (L_lim θ).coeff s w = θ s) ∧
          (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
            ∀ w ∈ U_θ, (L_lim θ).apply (cplx (S_sys i)) w = 0) ∧
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
            ∀ w ∈ U_θ,
              CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
                (CVField.ofHol (L_lim θ)) (CVField.ofBar (L_sys j)) w = 0) :=
        fun θ => ⟨(hL_lim_all θ).1, (hL_lim_all θ).2.2.1,
          (hL_lim_all θ).2.2.2.1, (hL_lim_all θ).2.2.2.2.1⟩
      obtain ⟨_, _, B_star, B_norm, _,
          ⟨hB_star_bd, _, _, _, hB_norm_bd, hB_norm_hom, hB_norm_comm, hB_norm_psh⟩,
          hB_norm_norm, ⟨hWt1_eval, _⟩, _⟩ :=
        hypCheck hpv hvn hΛ_len hΛ_mem hΛ_two hlam_ge3 hK
          (hS_sm ⟨0, Nat.zero_lt_of_lt hvn⟩) (fun i _ _ => hS_sm i) (fun j _ _ => hL_sm j)
          hS1_bds hS1_bdb hS2_zero hS2_R1 hS3_Rk hS4_levi hS4_det hS5_tang hS5_orth
          hS6_len hS6_alpha hS6_beta hS6_gamma hS6_amp hS6_xii hS7_piv hS8_s hS8_b
          hU_psc_open h0_psc hU_psc_sub h_psc
          hU_θ_open (hρ₀_sub (zero_mem_closedPolydiscR hρ₀.1.le)) hU_θ_unit
          hL_lim_hc step7
      have hNV : Λ_c84.InGammaNV (v + 1) := by
        simpa [← hΛ_len] using c84WeightOfGammaPrime_inGammaNV hΛ_mem
      have hStd : C84.IsStandardWeight p Λ_c84 := by
        have hge3_p1 : 3 ≤ Λ_ext[p + 1]'(by rw [hΛ_len]; omega) := by
          by_cases hlt : p + 1 < v
          · exact (lambdaGeThree (sys_sub 0)).1 (p + 1) le_rfl hlt
          · have hveq : p + 1 = v := by omega
            simpa [hveq] using hlam_ge3
        exact c84WeightOfGammaPrime_isStandardWeight hΛ_mem (by rw [hΛ_len]; omega) hΛ_two hge3_p1
      have hiface := C84.W4.interface1987 hvn Λ_c84 hNV hStd B_norm
        hB_norm_hom hB_norm_norm hB_norm_psh hB_norm_comm
        (fun w X hord hadm _ hX hT => hWt1_eval w X hord hadm hX hT)
      have htf_norm : C84.W4.IsTailFree v (B_norm.r ⟨0, Nat.zero_lt_of_lt hvn⟩) :=
        hiface.2 ⟨0, Nat.zero_lt_of_lt hvn⟩ (Or.inl rfl)
      have hreq : B_norm.r ⟨0, Nat.zero_lt_of_lt hvn⟩ =
          ((C84.truncation Λ_c84 D_lim).pullback Φ').r ⟨0, Nat.zero_lt_of_lt hvn⟩ := by
        have hbd := hB_norm_bd.trans (congrArg (C84.BoundaryData.pullback Φ') hB_star_bd)
        exact congrArg (fun D : C84.BoundaryData n => D.r ⟨0, Nat.zero_lt_of_lt hvn⟩) hbd
      rwa [← hreq]
    -- Step 11 (Contradiction): pull back tail-freeness via `(Φ')⁻¹` and contradict Step 8 via `polyCoeff`.
    have step11 : False := by
      have hS3_Rk' : ∃ Rk : Fin n → Cn n → ℝ,
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
            ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
            S_sys i w = 2 * (w i).re + Rk i w) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
            ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
              (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
          (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0) := by
        obtain ⟨Rk, hRk⟩ := hS3_Rk
        exact ⟨Rk, hRk.1, hRk.2.1, hRk.2.2.1, hRk.2.2.2.1⟩
      have hNorm := normalization hpv hvn hΛ_len hΛ_mem hΛ_two hlam_ge3
        (hS_sm ⟨0, Nat.zero_lt_of_lt hvn⟩) (fun i _ _ => hS_sm i) (fun j _ _ => hL_sm j)
        hS2_zero hS2_R1' hS3_Rk' hS5_tang hS5_orth hS6_len hS6_alpha hS6_beta hS6_gamma
        hS6_xii hS8_s hS8_b
      let Φ'Inv : Cn n → Cn n :=
        fun w => Cn.mk (((1 : Matrix (Fin n) (Fin n) ℂ) + U_mat).mulVec fun k => w k)
      have hPhi_right : Function.RightInverse Φ'Inv Φ' := hNorm.2.2.2.2.1
      have hU_supp : ∀ i j : Fin n, U_mat i j ≠ 0 →
          p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v := by
        intro i j hij
        dsimp only [U_mat] at hij
        rw [Matrix.of_apply] at hij
        split_ifs at hij with hcond
        · exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
        · exact False.elim (hij rfl)
      have hcomm : ∀ w : Cn n, C84.W4.headProj v (Φ'Inv w) = Φ'Inv (C84.W4.headProj v w) := by
        intro w
        apply Cn.ext
        intro i
        by_cases hiv : i.val < v
        · simp only [C84.W4.headProj, Cn.mk_apply, hiv, ↓reduceIte]
          change (∑ j : Fin n, (1 + U_mat) i j * w j) =
            ∑ j : Fin n, (1 + U_mat) i j * (if j.val < v then w j else 0)
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjv : j.val < v
          · simp [hjv]
          · have hij : i ≠ j := fun h => hjv (h ▸ hiv)
            have hU0 : U_mat i j = 0 := by
              by_contra hne
              have hs := hU_supp i j hne
              omega
            simp [hjv, hij, hU0]
        · simp only [C84.W4.headProj, Cn.mk_apply, hiv, ↓reduceIte]
          symm
          change (∑ j : Fin n, (1 + U_mat) i j * (if j.val < v then w j else 0)) = 0
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hjv : j.val < v
          · have hij : i ≠ j := fun h => hiv (h ▸ hjv)
            have hU0 : U_mat i j = 0 := by
              by_contra hne
              have hs := hU_supp i j hne
              omega
            simp [hjv, hij, hU0]
          · simp [hjv]
      let j₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
      have htf_trunc : C84.W4.IsTailFree v ((C84.truncation Λ_c84 D_lim).r j₀) := by
        intro z
        calc (C84.truncation Λ_c84 D_lim).r j₀ z
            = ((C84.truncation Λ_c84 D_lim).pullback Φ').r j₀ (Φ'Inv z) := by
                change _ = (C84.truncation Λ_c84 D_lim).r j₀ (Φ' (Φ'Inv z))
                rw [hPhi_right z]
          _ = ((C84.truncation Λ_c84 D_lim).pullback Φ').r j₀ (C84.W4.headProj v (Φ'Inv z)) :=
                step10 (Φ'Inv z)
          _ = ((C84.truncation Λ_c84 D_lim).pullback Φ').r j₀ (Φ'Inv (C84.W4.headProj v z)) := by
                rw [hcomm z]
          _ = (C84.truncation Λ_c84 D_lim).r j₀ (C84.W4.headProj v z) := by
                change (C84.truncation Λ_c84 D_lim).r j₀ (Φ' (Φ'Inv (C84.W4.headProj v z))) = _
                rw [hPhi_right (C84.W4.headProj v z)]
      have hΛ0_rec : Λ_c84.recip j₀ = 1 := by
        rw [c84WeightOfGammaPrime_recip]
        have hne := ne_nil_of_mem_GammaPrime hΛ_mem
        rw [← inv_tildeLambdaVec_eq_listRecip hne j₀]
        have h0_lt : j₀.val < Λ_ext.length := by rw [hΛ_len]; exact Nat.succ_pos v
        rw [tildeLambdaVec_of_lt Λ_ext h0_lt, hΛ_mem.2.2.1 h0_lt, inv_one]
      let P : Poly (Fin n) := C84.pi Λ_c84.recip 1 (cplx (S_sys j₀))
      have hP_eq : Poly.toFn P = cplx ((C84.truncation Λ_c84 D_lim).r j₀) := by
        have hre_pi := (C84.pi.calculus (c84WeightOfGammaPrime_isFinite hΛ_mem)).1.2.2.1
          1 (hS_sm_near j₀ (Or.inl rfl) zero_mem_unitPolydisc).2
        have hcplx_s : cplx (fun z => (cplx (S_sys j₀) z).re) = cplx (S_sys j₀) := rfl
        have hpi_re : cplx (fun z => (C84.piFn Λ_c84.recip 1 (cplx (S_sys j₀)) z).re) =
            cplx ((C84.truncation Λ_c84 D_lim).r j₀) := by
          funext z
          change ((C84.piFn Λ_c84.recip 1 (cplx (S_sys j₀)) z).re : ℂ) =
            (((Poly.toFn (C84.pi Λ_c84.recip (Λ_c84.recip j₀) (cplx (S_sys j₀))) z).re : ℝ) : ℂ)
          rw [hΛ0_rec]
          rfl
        rw [hcplx_s] at hre_pi
        exact hre_pi.2.1.trans hpi_re
      have hP_indep : ∀ s : Fin n, v ≤ s.val → ∀ (z : Cn n) (c : ℂ),
          Poly.toFn P (z + c • Cn.e s) = Poly.toFn P z := by
        intro s hs z c
        rw [hP_eq]
        have hproj : C84.W4.headProj v (z + c • Cn.e s) = C84.W4.headProj v z := by
          apply Cn.ext
          intro i
          by_cases hiv : i.val < v
          · have his : i ≠ s := fun h => by omega
            simp [C84.W4.headProj, hiv, Cn.e, his]
          · simp [C84.W4.headProj, hiv]
        dsimp only [cplx]
        rw [htf_trunc (z + c • Cn.e s), htf_trunc z, hproj]
      have hs_pos : ∃ s : Fin n, v ≤ s.val ∧ 0 < alphaBar s + betaBar s := by
        by_contra hno
        have hzero : tailAbs v (alphaBar + betaBar) = 0 := by
          unfold tailAbs
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases hs : v ≤ s.val
          · have hle : alphaBar s + betaBar s = 0 :=
              Nat.eq_zero_of_le_zero (not_lt.mp fun h => hno ⟨s, hs, h⟩)
            simp [hs, hle]
          · simp [hs]
        have hpos := step8.2.1
        omega
      obtain ⟨s, hs_ge, hs_ab⟩ := hs_pos
      have hwirtP0 : wirt alphaBar betaBar (Poly.toFn P) 0 = 0 := by
        have h0 := Catlin.Cited.polyCoeff.2.2.1 (S := {s : Fin n | v ≤ s.val})
          (Poly.contDiff_toFn P) (fun s' hs' z c => hP_indep s' hs' z c)
          ⟨s, hs_ge, hs_ab⟩
        exact congrFun h0 0
      have hwirt_rel : wirt alphaBar betaBar (Poly.toFn P) 0 =
          wirt alphaBar betaBar (cplx (S_sys j₀)) 0 := by
        rw [Catlin.Cited.polyCoeff_wirt_zero P alphaBar betaBar]
        have hμpos : ∀ i : Fin n, 0 < Λ_c84.recip i :=
          (C84.Weight.isFinite_iff_recip_pos Λ_c84).mp (c84WeightOfGammaPrime_isFinite hΛ_mem)
        rw [C84.zcoeff_pi hμpos]
        have hwt1 : wt Λ_c84.recip alphaBar betaBar = 1 := by
          rw [c84WeightOfGammaPrime_recip]
          have hwt_eq : wt (listRecip n Λ_ext) alphaBar betaBar =
              listWt Λ_ext (alphaBar + betaBar) := by
            unfold wt listWt
            refine Finset.sum_congr rfl fun m _ => ?_
            simp
          rw [hwt_eq, step8.1]
        have hfact_ne : (midxFact alphaBar : ℂ) * (midxFact betaBar : ℂ) ≠ 0 := by
          refine mul_ne_zero ?_ ?_ <;>
            exact Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne'
        simp only [hwt1, ↓reduceIte]
        rw [div_mul_cancel₀ _ hfact_ne]
      have hwirtS0 : wirt alphaBar betaBar (cplx (S_sys j₀)) 0 = 0 :=
        hwirt_rel.symm.trans hwirtP0
      have hbd := step8.2.2
      change (K 0)⁻¹ ≤ ‖wirt alphaBar betaBar (cplx (S_sys j₀)) 0‖ at hbd
      rw [hwirtS0, norm_zero] at hbd
      linarith
    exact step11

end Catlin.C87.W7b
