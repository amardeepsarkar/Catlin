import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Wirtinger
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.Standard.Calculus.SchwarzMixed

General Schwarz mixed-derivative symmetry across four layers:

1. **Iterated Fréchet derivatives (`iteratedFDeriv`, `iteratedFDerivWithin`):**
   Full `Equiv.Perm (Fin n)` symmetry of `iteratedFDeriv 𝕜 n f x` for `ContDiffAt 𝕜 k f x` with
   `minSmoothness 𝕜 n ≤ k` (in particular, all `C^n` functions over `ℝ` or `ℂ`, and all `C^ω`
   functions over an arbitrary nontrivially normed field), together with `ContDiffOn` on open sets
   and `ContDiffWithinAt` at points accumulated by `interior s`.
2. **Real / general directional Fréchet derivatives (`fderivDir`, `rdir`):**
   Bridge identifying sequential directional derivatives `fderivDirSeq vs f x` with
   `iteratedFDeriv ℝ vs.length f x (fun i => vs[i])`, and permutation invariance of arbitrary
   finite directional derivative sequences.
3. **Abstract commuting first-order differential operators (`CommDiffOps`):**
   A lightweight `ℕ∞ω`-regularity framework proving that for any local first-order operator family
   whose pairs commute on `C^2` functions, any permutation of a finite operator sequence `L` of
   length `≤ k` yields the same value on `C^k(U)` (`U` open).
4. **Real coordinate partials and Wirtinger derivatives:**
   Instantiations to `FirstOrderOp E`, `realPartial`/`realPartDeriv`,
   `cnRealPartial`/`cnRealPartDeriv`, directional Wirtinger operators `dzDir`/`dzbarDir`/`wirtDir`,
   and coordinate Wirtinger operators `dz`/`dzbar`/`wirt` on `ℂ^N = Cn N`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Filter

namespace Catlin.Standard.Calculus.SchwarzMixed

/-! ### 1. Permutation symmetry of `iteratedFDeriv` and `iteratedFDerivWithin` for `C^k` maps -/

section IteratedFDerivSymm

private theorem swap_zero_last_eq {k : ℕ} :
    Equiv.swap (0 : Fin (k + 3)) (Fin.last (k + 2)) =
      Equiv.swap (0 : Fin (k + 3)) 1 * Equiv.swap (1 : Fin (k + 3)) (Fin.last (k + 2)) *
        Equiv.swap (0 : Fin (k + 3)) 1 := by
  have h01 : (0 : Fin (k + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have h1l : (1 : Fin (k + 3)) ≠ Fin.last (k + 2) := by
    intro h; have := congrArg Fin.val h; simp at this
  have h0l : (0 : Fin (k + 3)) ≠ Fin.last (k + 2) := by
    intro h; have := congrArg Fin.val h; simp at this
  ext i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hi0 : i = 0
  · subst hi0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h0l.symm h1l.symm]
  · by_cases hi1 : i = 1
    · subst hi1
      rw [Equiv.swap_apply_of_ne_of_ne h01.symm h1l, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h01 h0l, Equiv.swap_apply_left]
    · by_cases hil : i = Fin.last (k + 2)
      · subst hil
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h0l.symm h1l.symm,
          Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hil, Equiv.swap_apply_of_ne_of_ne hi0 hi1,
          Equiv.swap_apply_of_ne_of_ne hi1 hil, Equiv.swap_apply_of_ne_of_ne hi0 hi1]

private def permFixZeroEquiv {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (h0 : τ 0 = 0) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨(τ i.succ).val - 1, by
    have hne : τ i.succ ≠ 0 := by
      intro h
      exact Fin.succ_ne_zero i (τ.injective (h.trans h0.symm))
    have hpos : 0 < (τ i.succ).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
    omega⟩
  invFun i := ⟨(τ.symm i.succ).val - 1, by
    have h0sym : τ.symm 0 = 0 := τ.symm_apply_eq.mpr h0.symm
    have hne : τ.symm i.succ ≠ 0 := by
      intro h
      exact Fin.succ_ne_zero i (τ.symm.injective (h.trans h0sym.symm))
    have hpos : 0 < (τ.symm i.succ).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
    omega⟩
  left_inv i := by
    apply Fin.ext
    have hne : τ i.succ ≠ 0 := by
      intro h
      exact Fin.succ_ne_zero i (τ.injective (h.trans h0.symm))
    have hpos : 0 < (τ i.succ).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
    have hsucc : (⟨(τ i.succ).val - 1, by omega⟩ : Fin n).succ = τ i.succ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    simp [hsucc]
  right_inv i := by
    apply Fin.ext
    have h0sym : τ.symm 0 = 0 := τ.symm_apply_eq.mpr h0.symm
    have hne : τ.symm i.succ ≠ 0 := by
      intro h
      exact Fin.succ_ne_zero i (τ.symm.injective (h.trans h0sym.symm))
    have hpos : 0 < (τ.symm i.succ).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
    have hsucc : (⟨(τ.symm i.succ).val - 1, by omega⟩ : Fin n).succ = τ.symm i.succ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    simp [hsucc]

private theorem permFixZeroEquiv_succ {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (h0 : τ 0 = 0)
    (i : Fin n) :
    (permFixZeroEquiv τ h0 i).succ = τ i.succ := by
  apply Fin.ext
  have hne : τ i.succ ≠ 0 := by
    intro h
    exact Fin.succ_ne_zero i (τ.injective (h.trans h0.symm))
  have hpos : 0 < (τ i.succ).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
  simp only [permFixZeroEquiv, Equiv.coe_fn_mk, Fin.val_succ]
  omega

private def permFixLastEquiv {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hlast : τ (Fin.last n) = Fin.last n) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨(τ i.castSucc).val, by
    have hne : τ i.castSucc ≠ Fin.last n := by
      intro h
      exact (Fin.castSucc_lt_last i).ne (τ.injective (h.trans hlast.symm))
    have hlt := (τ i.castSucc).isLt
    have hne' : (τ i.castSucc).val ≠ n := Fin.val_ne_of_ne hne
    omega⟩
  invFun i := ⟨(τ.symm i.castSucc).val, by
    have hlsym : τ.symm (Fin.last n) = Fin.last n := τ.symm_apply_eq.mpr hlast.symm
    have hne : τ.symm i.castSucc ≠ Fin.last n := by
      intro h
      exact (Fin.castSucc_lt_last i).ne (τ.symm.injective (h.trans hlsym.symm))
    have hlt := (τ.symm i.castSucc).isLt
    have hne' : (τ.symm i.castSucc).val ≠ n := Fin.val_ne_of_ne hne
    omega⟩
  left_inv i := by
    apply Fin.ext
    have hcast : (⟨(τ i.castSucc).val, by
        have hne : τ i.castSucc ≠ Fin.last n := fun h =>
          (Fin.castSucc_lt_last i).ne (τ.injective (h.trans hlast.symm))
        have hlt := (τ i.castSucc).isLt
        have hne' : (τ i.castSucc).val ≠ n := Fin.val_ne_of_ne hne
        omega⟩ : Fin n).castSucc = τ i.castSucc := Fin.ext rfl
    simp [hcast]
  right_inv i := by
    apply Fin.ext
    have hlsym : τ.symm (Fin.last n) = Fin.last n := τ.symm_apply_eq.mpr hlast.symm
    have hcast : (⟨(τ.symm i.castSucc).val, by
        have hne : τ.symm i.castSucc ≠ Fin.last n := fun h =>
          (Fin.castSucc_lt_last i).ne (τ.symm.injective (h.trans hlsym.symm))
        have hlt := (τ.symm i.castSucc).isLt
        have hne' : (τ.symm i.castSucc).val ≠ n := Fin.val_ne_of_ne hne
        omega⟩ : Fin n).castSucc = τ.symm i.castSucc := Fin.ext rfl
    simp [hcast]

private theorem permFixLastEquiv_castSucc {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hlast : τ (Fin.last n) = Fin.last n) (i : Fin n) :
    (permFixLastEquiv τ hlast i).castSucc = τ i.castSucc :=
  Fin.ext rfl

private theorem iteratedFDeriv_comp_perm_of_isRCLikeNormedField
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      {f : E → F} {x : E},
      ContDiffAt 𝕜 (n : ℕ∞ω) f x → ∀ (v : Fin n → E) (σ : Equiv.Perm (Fin n)),
        iteratedFDeriv 𝕜 n f x (v ∘ σ) = iteratedFDeriv 𝕜 n f x v
  | 0, _, _, _, _, _, _, _, _, _, v, σ => by
    have h0 : σ = 1 := Subsingleton.elim _ _
    subst h0; rfl
  | 1, _, _, _, _, _, _, _, _, _, v, σ => by
    have h1 : σ = 1 := Subsingleton.elim _ _
    subst h1; rfl
  | 2, E, _, _, F, _, _, f, x, hf, v, σ => by
    have hsymm : IsSymmSndFDerivAt 𝕜 f x :=
      hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    have hrev : (iteratedFDeriv 𝕜 2 f x).domDomCongr Fin.revPerm = iteratedFDeriv 𝕜 2 f x :=
      isSymmSndFDerivAt_iff_iteratedFDeriv.mp hsymm
    have hrev01 : Equiv.swap (0 : Fin 2) 1 = Fin.revPerm := by
      ext i; fin_cases i <;> decide
    have hswap : ∀ (a b : Fin 2) (w : Fin 2 → E),
        iteratedFDeriv 𝕜 2 f x (w ∘ Equiv.swap a b) = iteratedFDeriv 𝕜 2 f x w := by
      intro a b w
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      interval_cases a <;> interval_cases b
      · simp
      · change iteratedFDeriv 𝕜 2 f x (w ∘ Equiv.swap (0 : Fin 2) 1) = iteratedFDeriv 𝕜 2 f x w
        rw [hrev01]
        have h := congrArg (fun M : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 => E) F =>
            M w) hrev
        simpa [ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def] using h
      · change iteratedFDeriv 𝕜 2 f x (w ∘ Equiv.swap (1 : Fin 2) 0) = iteratedFDeriv 𝕜 2 f x w
        rw [Equiv.swap_comm, hrev01]
        have h := congrArg (fun M : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 => E) F =>
            M w) hrev
        simpa [ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def] using h
      · simp
    induction σ using Equiv.Perm.swap_induction_on generalizing v with
    | one => rfl
    | swap_mul π a b _ ih =>
      simpa [Equiv.Perm.coe_mul, Function.comp_assoc] using (ih (v ∘ Equiv.swap a b)).trans (hswap a b v)
  | k + 3, E, _, _, F, _, _, f, x, hf, v, σ => by
    have hfix0 : ∀ (τ : Equiv.Perm (Fin (k + 3))), τ 0 = 0 → ∀ w : Fin (k + 3) → E,
        iteratedFDeriv 𝕜 (k + 3) f x (w ∘ τ) = iteratedFDeriv 𝕜 (k + 3) f x w := by
      intro τ h0 w
      let τ' := permFixZeroEquiv τ h0
      let iso : (E [×(k + 2)]→L[𝕜] F) ≃ₗᵢ[𝕜] (E [×(k + 2)]→L[𝕜] F) :=
        ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E F τ'
      have hne_inf : ((k + 3 : ℕ) : ℕ∞ω) ≠ ∞ := fun h =>
        ENat.natCast_ne_top (k + 3) (WithTop.coe_inj.mp h)
      have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 ((k + 3 : ℕ) : ℕ∞ω) f y :=
        hf.eventually hne_inf
      have hev : (iso ∘ iteratedFDeriv 𝕜 (k + 2) f) =ᶠ[𝓝 x] iteratedFDeriv 𝕜 (k + 2) f := by
        filter_upwards [hev_cd] with y hy
        ext m
        have hy' : ContDiffAt 𝕜 ((k + 2 : ℕ) : ℕ∞ω) f y := hy.of_le (by norm_cast; omega)
        simpa [iso, ContinuousMultilinearMap.domDomCongrₗᵢ,
          ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def] using
          iteratedFDeriv_comp_perm_of_isRCLikeNormedField (k + 2) hy' m τ'
      have hfderiv : fderiv 𝕜 (iso ∘ iteratedFDeriv 𝕜 (k + 2) f) x =
          fderiv 𝕜 (iteratedFDeriv 𝕜 (k + 2) f) x := hev.fderiv_eq
      rw [iso.comp_fderiv] at hfderiv
      have htail : Fin.tail (w ∘ τ) = Fin.tail w ∘ τ' := by
        ext i
        dsimp only [Fin.tail, Function.comp_apply]
        rw [← permFixZeroEquiv_succ τ h0 i]
      rw [iteratedFDeriv_succ_apply_left, Function.comp_apply, h0, htail]
      have happ := congrArg (fun L : E →L[𝕜] (E [×(k + 2)]→L[𝕜] F) => L (w 0) (Fin.tail w)) hfderiv
      simpa [iso, ContinuousMultilinearMap.domDomCongrₗᵢ,
        ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def,
        iteratedFDeriv_succ_apply_left] using happ
    have hfixLast : ∀ (τ : Equiv.Perm (Fin (k + 3))), τ (Fin.last (k + 2)) = Fin.last (k + 2) →
        ∀ w : Fin (k + 3) → E,
        iteratedFDeriv 𝕜 (k + 3) f x (w ∘ τ) = iteratedFDeriv 𝕜 (k + 3) f x w := by
      intro τ hlast w
      let τ'' := permFixLastEquiv τ hlast
      let ev : (E →L[𝕜] F) →L[𝕜] F := ContinuousLinearMap.apply 𝕜 F (w (Fin.last (k + 2)))
      have hfd : ContDiffAt 𝕜 ((k + 2 : ℕ) : ℕ∞ω) (fderiv 𝕜 f) x :=
        hf.fderiv_right (by norm_cast)
      have hg : ContDiffAt 𝕜 ((k + 2 : ℕ) : ℕ∞ω) (ev ∘ fderiv 𝕜 f) x :=
        ev.contDiff.contDiffAt.comp x hfd
      have hinit : Fin.init (w ∘ τ) = Fin.init w ∘ τ'' := by
        ext i
        dsimp only [Fin.init, Function.comp_apply]
        rw [← permFixLastEquiv_castSucc τ hlast i]
      have heq_it : ∀ m : Fin (k + 2) → E,
          iteratedFDeriv 𝕜 (k + 2) (fderiv 𝕜 f) x m (w (Fin.last (k + 2))) =
            iteratedFDeriv 𝕜 (k + 2) (ev ∘ fderiv 𝕜 f) x m := by
        intro m
        rw [ev.iteratedFDeriv_comp_left hfd le_rfl]
        rfl
      rw [iteratedFDeriv_succ_apply_right, Function.comp_apply, hlast, hinit]
      conv_rhs => rw [iteratedFDeriv_succ_apply_right]
      rw [heq_it, heq_it]
      exact iteratedFDeriv_comp_perm_of_isRCLikeNormedField (k + 2) hg (Fin.init w) τ''
    have hswap : ∀ (a b : Fin (k + 3)) (w : Fin (k + 3) → E),
        iteratedFDeriv 𝕜 (k + 3) f x (w ∘ Equiv.swap a b) = iteratedFDeriv 𝕜 (k + 3) f x w := by
      intro a b w
      have h0l : (0 : Fin (k + 3)) ≠ Fin.last (k + 2) := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1l : (1 : Fin (k + 3)) ≠ Fin.last (k + 2) := by
        intro h; have := congrArg Fin.val h; simp at this
      have h01 : (0 : Fin (k + 3)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hb0 : b = 0
        · subst hb0; simp
        · by_cases hbl : b = Fin.last (k + 2)
          · subst hbl
            rw [swap_zero_last_eq]
            simp only [Equiv.Perm.coe_mul, ← Function.comp_assoc]
            have hs01_l : Equiv.swap (0 : Fin (k + 3)) 1 (Fin.last (k + 2)) = Fin.last (k + 2) :=
              Equiv.swap_apply_of_ne_of_ne h0l.symm h1l.symm
            have hs1l_0 : Equiv.swap (1 : Fin (k + 3)) (Fin.last (k + 2)) 0 = 0 :=
              Equiv.swap_apply_of_ne_of_ne h01 h0l
            rw [hfixLast _ hs01_l, hfix0 _ hs1l_0, hfixLast _ hs01_l]
          · exact hfixLast _ (Equiv.swap_apply_of_ne_of_ne h0l.symm (Ne.symm hbl)) w
      · by_cases hb0 : b = 0
        · subst hb0
          rw [Equiv.swap_comm]
          by_cases hal : a = Fin.last (k + 2)
          · subst hal
            rw [swap_zero_last_eq]
            simp only [Equiv.Perm.coe_mul, ← Function.comp_assoc]
            have hs01_l : Equiv.swap (0 : Fin (k + 3)) 1 (Fin.last (k + 2)) = Fin.last (k + 2) :=
              Equiv.swap_apply_of_ne_of_ne h0l.symm h1l.symm
            have hs1l_0 : Equiv.swap (1 : Fin (k + 3)) (Fin.last (k + 2)) 0 = 0 :=
              Equiv.swap_apply_of_ne_of_ne h01 h0l
            rw [hfixLast _ hs01_l, hfix0 _ hs1l_0, hfixLast _ hs01_l]
          · exact hfixLast _ (Equiv.swap_apply_of_ne_of_ne h0l.symm (Ne.symm hal)) w
        · exact hfix0 _ (Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) (Ne.symm hb0)) w
    induction σ using Equiv.Perm.swap_induction_on generalizing v with
    | one => rfl
    | swap_mul π a b _ ih =>
      simpa [Equiv.Perm.coe_mul, Function.comp_assoc] using (ih (v ∘ Equiv.swap a b)).trans (hswap a b v)

/-- For `ContDiffAt 𝕜 k f x` with `minSmoothness 𝕜 n ≤ k` (in particular any `C^n` function over
`ℝ` or `ℂ`, or any `C^ω` function over an arbitrary nontrivially normed field), `iteratedFDeriv 𝕜 n f x`
is invariant under arbitrary permutations of its `n` arguments. -/
theorem iteratedFDeriv_comp_perm_of_contDiffAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : ℕ∞ω} {f : E → F} {x : E} (n : ℕ)
    (hf : ContDiffAt 𝕜 k f x) (hn : minSmoothness 𝕜 (n : ℕ∞ω) ≤ k)
    (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv 𝕜 n f x (v ∘ σ) = iteratedFDeriv 𝕜 n f x v := by
  by_cases hrc : IsRCLikeNormedField 𝕜
  · have hn' : (n : ℕ∞ω) ≤ k := by simpa [hrc] using hn
    exact iteratedFDeriv_comp_perm_of_isRCLikeNormedField n (hf.of_le hn') v σ
  · have hω : k = ω := by
      simp [minSmoothness, hrc] at hn
      exact hn
    subst hω
    exact hf.iteratedFDeriv_comp_perm v σ

/-- `domDomCongr` form of `iteratedFDeriv_comp_perm_of_contDiffAt`. -/
theorem domDomCongr_iteratedFDeriv_of_contDiffAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : ℕ∞ω} {f : E → F} {x : E} (n : ℕ)
    (hf : ContDiffAt 𝕜 k f x) (hn : minSmoothness 𝕜 (n : ℕ∞ω) ≤ k)
    (σ : Equiv.Perm (Fin n)) :
    (iteratedFDeriv 𝕜 n f x).domDomCongr σ = iteratedFDeriv 𝕜 n f x := by
  ext v
  simpa [ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def] using
    iteratedFDeriv_comp_perm_of_contDiffAt n hf hn v σ

/-- Open-set `ContDiffOn` form of `iteratedFDeriv` permutation symmetry. -/
theorem iteratedFDeriv_comp_perm_of_contDiffOn
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : ℕ∞ω} {f : E → F} {U : Set E} (n : ℕ)
    (hU : IsOpen U) (hf : ContDiffOn 𝕜 k f U) (hn : minSmoothness 𝕜 (n : ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv 𝕜 n f x (v ∘ σ) = iteratedFDeriv 𝕜 n f x v :=
  iteratedFDeriv_comp_perm_of_contDiffAt n (hf.contDiffAt (hU.mem_nhds hx)) hn v σ

/-- Open-set `domDomCongr` form of `iteratedFDeriv` permutation symmetry. -/
theorem domDomCongr_iteratedFDeriv_of_contDiffOn
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : ℕ∞ω} {f : E → F} {U : Set E} (n : ℕ)
    (hU : IsOpen U) (hf : ContDiffOn 𝕜 k f U) (hn : minSmoothness 𝕜 (n : ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) (σ : Equiv.Perm (Fin n)) :
    (iteratedFDeriv 𝕜 n f x).domDomCongr σ = iteratedFDeriv 𝕜 n f x :=
  domDomCongr_iteratedFDeriv_of_contDiffAt n (hf.contDiffAt (hU.mem_nhds hx)) hn σ

/-- Full `n`-th derivative generalization of Mathlib's `ContDiffWithinAt.isSymmSndFDerivWithinAt`:
if `f` is `C^k` within `s` at `x` with `minSmoothness 𝕜 n ≤ k`, `UniqueDiffOn 𝕜 s`,
`x ∈ closure (interior s)`, and `x ∈ s`, then `iteratedFDerivWithin 𝕜 n f s x` is symmetric under
all permutations `σ : Equiv.Perm (Fin n)`. -/
theorem domDomCongr_iteratedFDerivWithin_of_contDiffWithinAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : ℕ∞ω} {f : E → F} {s : Set E} {x : E} (n : ℕ)
    (hf : ContDiffWithinAt 𝕜 k f s x) (hn : minSmoothness 𝕜 (n : ℕ∞ω) ≤ k)
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s)
    (σ : Equiv.Perm (Fin n)) :
    (iteratedFDerivWithin 𝕜 n f s x).domDomCongr σ = iteratedFDerivWithin 𝕜 n f s x := by
  by_cases hrc : IsRCLikeNormedField 𝕜
  · have hn' : (n : ℕ∞ω) ≤ k := by simpa [hrc] using hn
    have hfm : ContDiffWithinAt 𝕜 (n : ℕ∞ω) f s x := hf.of_le hn'
    rcases hfm.contDiffOn' le_rfl (by simp) with ⟨u, u_open, xu, hu⟩
    simp only [Set.insert_eq_of_mem h'x] at hu
    have h'u : UniqueDiffOn 𝕜 (s ∩ u) := hs.inter u_open
    obtain ⟨y, hy, y_lim⟩ : ∃ y : ℕ → E, (∀ m, y m ∈ interior s) ∧ Tendsto y atTop (𝓝 x) :=
      mem_closure_iff_seq_limit.1 hx
    have L : ∀ᶠ m in atTop, y m ∈ u := y_lim (u_open.mem_nhds xu)
    have I : ∀ᶠ m in atTop,
        (iteratedFDerivWithin 𝕜 n f s (y m)).domDomCongr σ = iteratedFDerivWithin 𝕜 n f s (y m) := by
      filter_upwards [L] with m hm
      have s_mem : s ∈ 𝓝 (y m) := mem_of_superset (isOpen_interior.mem_nhds (hy m)) interior_subset
      have hy_cd : ContDiffAt 𝕜 (n : ℕ∞ω) f (y m) :=
        (hu (y m) ⟨interior_subset (hy m), hm⟩).contDiffAt (inter_mem s_mem (u_open.mem_nhds hm))
      have heq : iteratedFDerivWithin 𝕜 n f s (y m) = iteratedFDeriv 𝕜 n f (y m) :=
        iteratedFDerivWithin_eq_iteratedFDeriv hs (hy_cd.of_le le_rfl) (interior_subset (hy m))
      rw [heq]
      exact domDomCongr_iteratedFDeriv_of_contDiffAt n hy_cd (by simp) σ
    have A : ContinuousOn (iteratedFDerivWithin 𝕜 n f s) (s ∩ u) := by
      have hc : ContinuousOn (iteratedFDerivWithin 𝕜 n f (s ∩ u)) (s ∩ u) :=
        hu.continuousOn_iteratedFDerivWithin le_rfl h'u
      refine hc.congr fun z hz => ?_
      exact (iteratedFDerivWithin_inter_open u_open hz.2).symm
    have hy_tend : Tendsto y atTop (𝓝[s ∩ u] x) :=
      tendsto_nhdsWithin_iff.2 ⟨y_lim, L.mono fun m hm => ⟨interior_subset (hy m), hm⟩⟩
    have B : Tendsto (fun m => iteratedFDerivWithin 𝕜 n f s (y m)) atTop
        (𝓝 (iteratedFDerivWithin 𝕜 n f s x)) :=
      (A x ⟨h'x, xu⟩).tendsto.comp hy_tend
    let iso : (E [×n]→L[𝕜] F) ≃ₗᵢ[𝕜] (E [×n]→L[𝕜] F) :=
      ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E F σ
    have B' : Tendsto (fun m => (iteratedFDerivWithin 𝕜 n f s (y m)).domDomCongr σ) atTop
        (𝓝 ((iteratedFDerivWithin 𝕜 n f s x).domDomCongr σ)) :=
      (iso.continuous.tendsto _).comp B
    have B'' : Tendsto (fun m => (iteratedFDerivWithin 𝕜 n f s (y m)).domDomCongr σ) atTop
        (𝓝 (iteratedFDerivWithin 𝕜 n f s x)) :=
      B.congr' (I.mono fun _ h => h.symm)
    exact tendsto_nhds_unique B' B''
  · have hω : k = ω := by
      simp [minSmoothness, hrc] at hn
      exact hn
    subst hω
    exact hf.domDomCongr_iteratedFDerivWithin hs h'x σ

theorem iteratedFDerivWithin_comp_perm_of_contDiffWithinAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : ℕ∞ω} {f : E → F} {s : Set E} {x : E} (n : ℕ)
    (hf : ContDiffWithinAt 𝕜 k f s x) (hn : minSmoothness 𝕜 (n : ℕ∞ω) ≤ k)
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s)
    (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDerivWithin 𝕜 n f s x (v ∘ σ) = iteratedFDerivWithin 𝕜 n f s x v := by
  have h := congrArg (fun M : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) F => M v)
    (domDomCongr_iteratedFDerivWithin_of_contDiffWithinAt n hf hn hs hx h'x σ)
  simpa [ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def] using h

end IteratedFDerivSymm

/-! ### 2. Abstract commuting first-order differential operators on `C^k(U)` -/

section CommDiffOps

/-- A family of local first-order differential operators `apply i : (E → F) → (E → F)` that
depends only on germs (`congr_nhds`), lowers `C^{r+1}(U)` regularity to `C^r(U)` on open sets,
and satisfies second-order pairwise commutation on `C^2` functions at a point. -/
structure CommDiffOps (ι : Type*) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  apply : ι → (E → F) → (E → F)
  congr_nhds : ∀ (i : ι) {f g : E → F} {x : E}, f =ᶠ[𝓝 x] g → apply i f x = apply i g x
  contDiffOn_pred : ∀ (i : ι) {r : ℕ∞ω} {f : E → F} {U : Set E},
    IsOpen U → ContDiffOn ℝ (r + 1) f U → ContDiffOn ℝ r (apply i f) U
  comm_two : ∀ (i j : ι) {f : E → F} {x : E},
    ContDiffAt ℝ 2 f x → apply i (apply j f) x = apply j (apply i f) x

/-- Sequential composition of a list of operators in `CommDiffOps` (`L.foldr ops.apply f`). -/
def CommDiffOps.applySeq {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ops : CommDiffOps ι E F)
    (L : List ι) (f : E → F) : E → F :=
  L.foldr ops.apply f

@[simp] theorem CommDiffOps.applySeq_nil {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ops : CommDiffOps ι E F) (f : E → F) :
    ops.applySeq [] f = f := rfl

@[simp] theorem CommDiffOps.applySeq_cons {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ops : CommDiffOps ι E F)
    (i : ι) (L : List ι) (f : E → F) :
    ops.applySeq (i :: L) f = ops.apply i (ops.applySeq L f) := rfl

theorem CommDiffOps.applySeq_append {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ops : CommDiffOps ι E F)
    (L₁ L₂ : List ι) (f : E → F) :
    ops.applySeq (L₁ ++ L₂) f = ops.applySeq L₁ (ops.applySeq L₂ f) :=
  List.foldr_append

theorem CommDiffOps.applySeq_eventuallyEq {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ops : CommDiffOps ι E F) :
    ∀ (L : List ι) {f g : E → F} {x : E},
      f =ᶠ[𝓝 x] g → ops.applySeq L f =ᶠ[𝓝 x] ops.applySeq L g
  | [], _, _, _, h => h
  | i :: L, _, _, _, h =>
    (ops.applySeq_eventuallyEq L h).eventually_nhds.mono fun _ hy => ops.congr_nhds i hy

theorem CommDiffOps.applySeq_contDiffOn {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ops : CommDiffOps ι E F) :
    ∀ (L : List ι) {r : ℕ∞ω} {f : E → F} {U : Set E},
      IsOpen U → ContDiffOn ℝ (r + (L.length : ℕ∞ω)) f U →
        ContDiffOn ℝ r (ops.applySeq L f) U
  | [], _, _, _, _, hf => by simpa [applySeq] using hf
  | i :: L, r, f, U, hU, hf => by
    simp only [applySeq, List.foldr_cons]
    refine ops.contDiffOn_pred i hU (ops.applySeq_contDiffOn L hU ?_)
    have heq : (r + 1) + (L.length : ℕ∞ω) = r + (((i :: L).length : ℕ) : ℕ∞ω) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_assoc, add_comm (1 : ℕ∞ω)]
    exact heq ▸ hf

/-- Permuting any finite sequence `L₁ ~ L₂` of commuting operators preserves the result on `C^k(U)`
whenever `L₁.length ≤ k`. -/
theorem CommDiffOps.applySeq_perm_on {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ops : CommDiffOps ι E F)
    {L₁ L₂ : List ι} (hp : L₁.Perm L₂) {k : ℕ∞ω} {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hk : ((L₁.length : ℕ) : ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) :
    ops.applySeq L₁ f x = ops.applySeq L₂ f x := by
  induction hp generalizing k x with
  | nil => rfl
  | @cons a l₁ l₂ hp' ih =>
    have hk' : ((l₁.length : ℕ) : ℕ∞ω) ≤ k :=
      le_trans (by exact_mod_cast Nat.le_succ l₁.length) hk
    have hev : ops.applySeq l₁ f =ᶠ[𝓝 x] ops.applySeq l₂ f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hf hk' hy
    simpa [applySeq] using ops.congr_nhds a hev
  | swap a b l =>
    have hk' : (2 : ℕ∞ω) + (l.length : ℕ∞ω) ≤ k := by
      have hlen : (b :: a :: l).length = l.length + 2 := by simp
      rw [hlen, Nat.cast_add] at hk
      simpa [add_comm] using hk
    have hcd2 : ContDiffOn ℝ 2 (ops.applySeq l f) U :=
      ops.applySeq_contDiffOn l hU (hf.of_le hk')
    have hcd2_at : ContDiffAt ℝ 2 (ops.applySeq l f) x :=
      hcd2.contDiffAt (hU.mem_nhds hx)
    simpa [applySeq] using ops.comm_two b a hcd2_at
  | @trans l₁ l₂ l₃ hp₁₂ hp₂₃ ih₁₂ ih₂₃ =>
    have hk₂ : ((l₂.length : ℕ) : ℕ∞ω) ≤ k := hp₁₂.length_eq ▸ hk
    exact (ih₁₂ hf hk hx).trans (ih₂₃ hf hk₂ hx)

theorem CommDiffOps.applySeq_count_eq_on {ι E F : Type*} [BEq ι] [LawfulBEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ops : CommDiffOps ι E F) {L₁ L₂ : List ι} (hc : ∀ a : ι, L₁.count a = L₂.count a)
    {k : ℕ∞ω} {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hk : ((L₁.length : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    ops.applySeq L₁ f x = ops.applySeq L₂ f x :=
  ops.applySeq_perm_on (List.perm_iff_count.mpr hc) hU hf hk hx

theorem CommDiffOps.applySeq_comm_apply_on {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ops : CommDiffOps ι E F) (i : ι) (L : List ι) {k : ℕ∞ω} {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hk : ((L.length + 1 : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    ops.apply i (ops.applySeq L f) x = ops.applySeq L (ops.apply i f) x := by
  have hp : (i :: L).Perm (L ++ [i]) := (List.perm_append_singleton i L).symm
  have hlen : (((i :: L).length : ℕ) : ℕ∞ω) ≤ k := by simpa using hk
  simpa [applySeq_append] using ops.applySeq_perm_on hp hU hf hlen hx

theorem CommDiffOps.applySeq_comm_applySeq_on {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ops : CommDiffOps ι E F) (L₁ L₂ : List ι) {k : ℕ∞ω} {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hk : ((L₁.length + L₂.length : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    ops.applySeq L₁ (ops.applySeq L₂ f) x = ops.applySeq L₂ (ops.applySeq L₁ f) x := by
  have hp : (L₁ ++ L₂).Perm (L₂ ++ L₁) := List.perm_append_comm
  have hlen : (((L₁ ++ L₂).length : ℕ) : ℕ∞ω) ≤ k := by simpa using hk
  simpa [applySeq_append] using ops.applySeq_perm_on hp hU hf hlen hx

end CommDiffOps

/-! ### 3. Directional Fréchet derivatives, `FirstOrderOp`, and real partial derivatives -/

section DirectionalAndRealPartial

/-- Real directional derivative `Df(x)v` for `f : E → F`. -/
noncomputable def fderivDir {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x v

/-- Sequential application of real directional derivatives along `vs : List E`. -/
noncomputable def fderivDirSeq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (vs : List E) (f : E → F) : E → F :=
  vs.foldr fderivDir f

theorem fderivDir_comm_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderivDir u (fderivDir v f) x = fderivDir v (fderivDir u f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by simp)
  have heval : ∀ a w : E, fderivDir a (fderivDir w f) x = fderiv ℝ (fderiv ℝ f) x a w := by
    intro a w
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F w
    have hcomp : HasFDerivAt (fderivDir w f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hdf.hasFDerivAt
    simp only [fderivDir, hcomp.fderiv]
    rfl
  rw [heval u v, heval v u, hsymm.eq u v]

theorem fderivDir_comm_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hk : (2 : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) (u v : E) :
    fderivDir u (fderivDir v f) x = fderivDir v (fderivDir u f) x :=
  fderivDir_comm_at ((hf.contDiffAt (hU.mem_nhds hx)).of_le hk) u v

/-- `CommDiffOps` instance for real directional Fréchet derivatives `fderivDir v`. -/
noncomputable def fderivDirCommOps (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : CommDiffOps E E F where
  apply := fderivDir
  congr_nhds v _ _ _ h := by simp only [fderivDir, h.fderiv_eq]
  contDiffOn_pred v _ _ _ hU hf :=
    (hf.fderiv_of_isOpen hU le_rfl).clm_apply (contDiffOn_const (c := v))
  comm_two u v _ _ hf := fderivDir_comm_at hf u v

/-- A sequence of real directional derivatives equals `iteratedFDeriv` evaluated on `vs`. -/
theorem fderivDirSeq_eq_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (vs : List E) {k : ℕ∞ω} {f : E → F} {U : Set E},
      IsOpen U → ContDiffOn ℝ k f U → ((vs.length : ℕ) : ℕ∞ω) ≤ k → ∀ {x : E}, x ∈ U →
        fderivDirSeq vs f x = iteratedFDeriv ℝ vs.length f x (fun i => vs[i])
  | [], _, f, _, _, _, _, x, _ => by simp [fderivDirSeq]
  | v :: vs, k, f, U, hU, hf, hk, x, hx => by
    have hlen_vs : ((vs.length : ℕ) : ℕ∞ω) ≤ k :=
      le_trans (by exact_mod_cast Nat.le_succ vs.length) hk
    have hev : fderivDirSeq vs f =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ vs.length f y (fun i => vs[i]) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact fderivDirSeq_eq_iteratedFDeriv vs hU hf hlen_vs hy
    have hfx : ContDiffAt ℝ ((vs.length + 1 : ℕ) : ℕ∞ω) f x :=
      (hf.contDiffAt (hU.mem_nhds hx)).of_le hk
    have hdf : DifferentiableAt ℝ (iteratedFDeriv ℝ vs.length f) x :=
      hfx.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    have hstep : fderivDirSeq (v :: vs) f x =
        fderiv ℝ (fun y => iteratedFDeriv ℝ vs.length f y (fun i => vs[i])) x v := by
      simp only [fderivDirSeq, List.foldr_cons, fderivDir]
      exact congrArg (fun L : E →L[ℝ] F => L v) hev.fderiv_eq
    rw [hstep]
    have hleft := hdf.iteratedFDeriv_succ_apply_left' (m := fun i : Fin (vs.length + 1) => (v :: vs)[i.val])
    have htail : Fin.tail (fun i : Fin (vs.length + 1) => (v :: vs)[i.val]) =
        fun i : Fin vs.length => vs[i.val] := by
      ext i; rfl
    rw [htail] at hleft
    simpa using hleft.symm

/-- Real directional derivative sequences are invariant under arbitrary permutations of `vs`. -/
theorem fderivDirSeq_perm_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {vs₁ vs₂ : List E} (hp : vs₁.Perm vs₂) {k : ℕ∞ω} {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hk : ((vs₁.length : ℕ) : ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) :
    fderivDirSeq vs₁ f x = fderivDirSeq vs₂ f x :=
  (fderivDirCommOps E F).applySeq_perm_on hp hU hf hk hx

theorem rdir_eq_fderivDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    Catlin.Standard.Calculus.rdir v = fderivDir (F := ℂ) v := rfl

theorem rdir_comm_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    Catlin.Standard.Calculus.rdir u (Catlin.Standard.Calculus.rdir v f) x =
      Catlin.Standard.Calculus.rdir v (Catlin.Standard.Calculus.rdir u f) x :=
  fderivDir_comm_at hf u v

theorem rdirSeq_perm_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {vs₁ vs₂ : List E} (hp : vs₁.Perm vs₂) {k : ℕ∞ω} {f : E → ℂ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hk : ((vs₁.length : ℕ) : ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) :
    vs₁.foldr Catlin.Standard.Calculus.rdir f x =
      vs₂.foldr Catlin.Standard.Calculus.rdir f x :=
  fderivDirSeq_perm_on hp hU hf hk hx

theorem firstOrderOp_contDiffOn_pred {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Catlin.Standard.Calculus.FirstOrderOp E) {r : ℕ∞ω} {f : E → ℂ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (r + 1) f U) :
    ContDiffOn ℝ r (P.apply f) U := by
  have h1 : ContDiffOn ℝ r (fun x => fderiv ℝ f x) U := hf.fderiv_of_isOpen hU le_rfl
  exact (contDiffOn_const.mul (h1.clm_apply (contDiffOn_const (c := P.v₁)))).add
    (contDiffOn_const.mul (h1.clm_apply (contDiffOn_const (c := P.v₂))))

theorem firstOrderOp_comm_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Catlin.Standard.Calculus.FirstOrderOp E) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    P.apply (Q.apply f) x = Q.apply (P.apply f) x := by
  have h1 : ∀ w : E, DifferentiableAt ℝ (Catlin.Standard.Calculus.rdir w f) x := fun w =>
    ((hf.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).clm_apply
      (contDiffAt_const (c := w))).differentiableAt (by simp)
  have hmul : ∀ (c : ℂ) (w : E),
      DifferentiableAt ℝ (fun y => c * Catlin.Standard.Calculus.rdir w f y) x :=
    fun c w => (h1 w).const_mul c
  have expand_apply : ∀ (A B : Catlin.Standard.Calculus.FirstOrderOp E),
      A.apply (B.apply f) x =
        A.c₁ * (B.c₁ * Catlin.Standard.Calculus.rdir A.v₁ (Catlin.Standard.Calculus.rdir B.v₁ f) x +
          B.c₂ * Catlin.Standard.Calculus.rdir A.v₁ (Catlin.Standard.Calculus.rdir B.v₂ f) x) +
        A.c₂ * (B.c₁ * Catlin.Standard.Calculus.rdir A.v₂ (Catlin.Standard.Calculus.rdir B.v₁ f) x +
          B.c₂ * Catlin.Standard.Calculus.rdir A.v₂ (Catlin.Standard.Calculus.rdir B.v₂ f) x) := by
    intro A B
    unfold Catlin.Standard.Calculus.FirstOrderOp.apply
    rw [Catlin.Standard.Calculus.rdir_add (hmul _ _) (hmul _ _),
      Catlin.Standard.Calculus.rdir_add (hmul _ _) (hmul _ _),
      Catlin.Standard.Calculus.rdir_const_mul (h1 _),
      Catlin.Standard.Calculus.rdir_const_mul (h1 _),
      Catlin.Standard.Calculus.rdir_const_mul (h1 _),
      Catlin.Standard.Calculus.rdir_const_mul (h1 _)]
  rw [expand_apply P Q, expand_apply Q P,
    rdir_comm_at hf P.v₁ Q.v₁, rdir_comm_at hf P.v₁ Q.v₂,
    rdir_comm_at hf P.v₂ Q.v₁, rdir_comm_at hf P.v₂ Q.v₂]
  ring

/-- `CommDiffOps` instance for `Catlin.Standard.Calculus.FirstOrderOp E`. -/
noncomputable def firstOrderOpCommOps (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CommDiffOps (Catlin.Standard.Calculus.FirstOrderOp E) E ℂ where
  apply P := P.apply
  congr_nhds P _ _ _ h := P.congr_nhds h
  contDiffOn_pred P _ _ _ hU hf := firstOrderOp_contDiffOn_pred P hU hf
  comm_two P Q _ _ hf := firstOrderOp_comm_at P Q hf

theorem firstOrderOpSeq_perm_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : List (Catlin.Standard.Calculus.FirstOrderOp E)} (hp : L₁.Perm L₂)
    {k : ℕ∞ω} {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hk : ((L₁.length : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    L₁.foldr (fun P g => P.apply g) f x = L₂.foldr (fun P g => P.apply g) f x :=
  (firstOrderOpCommOps E).applySeq_perm_on hp hU hf hk hx

/-! #### Fold/count helpers for canonical multi-index lists -/

private theorem foldr_flatMap {α β γ : Type*} (l : List α) (g : α → List β)
    (step : β → γ → γ) (init : γ) :
    (l.flatMap g).foldr step init = l.foldr (fun a acc => (g a).foldr step acc) init := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.foldr_append, ih]

private theorem foldr_replicate {α γ : Type*} (k : ℕ) (a : α) (step : α → γ → γ) (init : γ) :
    (List.replicate k a).foldr step init = (step a)^[k] init := by
  induction k generalizing init with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, Function.iterate_succ_apply', ih]

private theorem count_flatMap {α β : Type*} [BEq β] (l : List α) (g : α → List β)
    (b : β) :
    (l.flatMap g).count b = (l.map (fun a => (g a).count b)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.count_append, ih]

private theorem length_flatMap {α β : Type*} (l : List α) (g : α → List β) :
    (l.flatMap g).length = (l.map (fun a => (g a).length)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem sum_lawfulBEq_mk {α β : Type*} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β] :
    LawfulBEq (α ⊕ β) where
  rfl {a} := by
    cases a with
    | inl v => exact beq_self_eq_true v
    | inr v => exact beq_self_eq_true v
  eq_of_beq {a b} h := by
    cases a with
    | inl u =>
      cases b with
      | inl v => exact congrArg Sum.inl (eq_of_beq (by exact h))
      | inr v => cases h
    | inr u =>
      cases b with
      | inl v => cases h
      | inr v => exact congrArg Sum.inr (eq_of_beq (by exact h))

/-! #### Real partial derivatives on `ℝ^m` and `ℂ^N` -/

/-- `CommDiffOps` instance for `realPartial` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def realPartialCommOps (m : ℕ) :
    CommDiffOps (Fin m) (EuclideanSpace ℝ (Fin m)) ℂ where
  apply := Catlin.Standard.Calculus.realPartial
  congr_nhds i _ _ _ h := by
    simp only [Catlin.Standard.Calculus.realPartial]
    exact Catlin.Standard.Calculus.rdir_congr_nhds h _
  contDiffOn_pred i _ _ _ hU hf :=
    (hf.fderiv_of_isOpen hU le_rfl).clm_apply (contDiffOn_const (c := EuclideanSpace.single i 1))
  comm_two i j _ _ hf := rdir_comm_at hf _ _

def canonicalRealList {m : ℕ} (α : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun j => List.replicate (α j) j)

theorem realPartialSeq_canonical {m : ℕ} (α : Fin m → ℕ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) :
    (canonicalRealList α).foldr Catlin.Standard.Calculus.realPartial f =
      Catlin.Standard.Calculus.realPartDeriv α f := by
  unfold canonicalRealList Catlin.Standard.Calculus.realPartDeriv
  rw [foldr_flatMap]
  congr 1
  funext j g
  exact foldr_replicate (α j) j Catlin.Standard.Calculus.realPartial g

theorem count_canonicalRealList {m : ℕ} (α : Fin m → ℕ) (j : Fin m) :
    (canonicalRealList α).count j = α j := by
  unfold canonicalRealList
  rw [count_flatMap]
  have hmap : (List.finRange m).map (fun i => (List.replicate (α i) i).count j) =
      (List.finRange m).map (fun i => if i = j then α i else 0) := by
    refine List.map_congr_left fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [List.count_replicate, beq_iff_eq, hij]
  rw [hmap, ← List.sum_toFinset _ (List.nodup_finRange m)]
  have huniv : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  rw [huniv]
  simp

theorem length_canonicalRealList {m : ℕ} (α : Fin m → ℕ) :
    (canonicalRealList α).length = Catlin.midxAbs α := by
  unfold canonicalRealList Catlin.midxAbs
  rw [length_flatMap]
  have hmap : (List.finRange m).map (fun i => (List.replicate (α i) i).length) =
      (List.finRange m).map α :=
    List.map_congr_left fun i _ => by simp
  rw [hmap, ← List.sum_toFinset _ (List.nodup_finRange m)]
  have huniv : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  rw [huniv]

theorem realPartialSeq_eq_realPartDeriv_on {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) {k : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : ContDiffOn ℝ k f U)
    (α : Fin m → ℕ) (hk : ((Catlin.midxAbs α : ℕ) : ℕ∞ω) ≤ k)
    (L : List (Fin m)) (hL : ∀ j : Fin m, L.count j = α j)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) :
    L.foldr Catlin.Standard.Calculus.realPartial f x =
      Catlin.Standard.Calculus.realPartDeriv α f x := by
  have hp : L.Perm (canonicalRealList α) :=
    List.perm_iff_count.mpr fun j => (hL j).trans (count_canonicalRealList α j).symm
  have hlen : ((L.length : ℕ) : ℕ∞ω) ≤ k := by
    rw [hp.length_eq, length_canonicalRealList]
    exact hk
  change (realPartialCommOps m).applySeq L f x = _
  rw [(realPartialCommOps m).applySeq_perm_on hp hU hf hlen hx]
  exact congrFun (realPartialSeq_canonical α f) x

theorem realPartDeriv_realPartDeriv_on {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) {k : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : ContDiffOn ℝ k f U)
    (α β : Fin m → ℕ) (hk : ((Catlin.midxAbs α + Catlin.midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) :
    Catlin.Standard.Calculus.realPartDeriv α (Catlin.Standard.Calculus.realPartDeriv β f) x =
      Catlin.Standard.Calculus.realPartDeriv (α + β) f x := by
  rw [← realPartialSeq_canonical α, ← realPartialSeq_canonical β]
  have hjoin : (canonicalRealList α).foldr Catlin.Standard.Calculus.realPartial
      ((canonicalRealList β).foldr Catlin.Standard.Calculus.realPartial f) x =
      (canonicalRealList α ++ canonicalRealList β).foldr Catlin.Standard.Calculus.realPartial f x := by
    rw [List.foldr_append]
  rw [hjoin]
  refine realPartialSeq_eq_realPartDeriv_on hU hf (α + β) ?_ _ (fun j => by
    simp [List.count_append, count_canonicalRealList]) hx
  simpa [Catlin.midxAbs, Finset.sum_add_distrib] using hk

theorem realPartDeriv_comm_on {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) {k : ℕ∞ω} {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : ContDiffOn ℝ k f U)
    (α β : Fin m → ℕ) (hk : ((Catlin.midxAbs α + Catlin.midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) :
    Catlin.Standard.Calculus.realPartDeriv α (Catlin.Standard.Calculus.realPartDeriv β f) x =
      Catlin.Standard.Calculus.realPartDeriv β (Catlin.Standard.Calculus.realPartDeriv α f) x := by
  have hk' : ((Catlin.midxAbs β + Catlin.midxAbs α : ℕ) : ℕ∞ω) ≤ k := by
    rwa [add_comm (Catlin.midxAbs β) (Catlin.midxAbs α)]
  rw [realPartDeriv_realPartDeriv_on hU hf α β hk hx,
    realPartDeriv_realPartDeriv_on hU hf β α hk' hx, add_comm]

/-- `CommDiffOps` instance for `cnRealPartial` on `Cn N = ℂ^N`. -/
noncomputable def cnRealPartialCommOps (N : ℕ) :
    CommDiffOps (Fin N ⊕ Fin N) (Catlin.Cn N) ℂ where
  apply := Catlin.Standard.Calculus.cnRealPartial
  congr_nhds s _ _ _ h := by
    cases s <;> simp only [Catlin.Standard.Calculus.cnRealPartial] <;>
      exact Catlin.Standard.Calculus.rdir_congr_nhds h _
  contDiffOn_pred s _ _ _ hU hf := by
    cases s with
    | inl j => exact (hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
    | inr j => exact (hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
  comm_two s₁ s₂ _ _ hf := by
    cases s₁ <;> cases s₂ <;> exact rdir_comm_at hf _ _

def canonicalCnRealList {N : ℕ} (γ : Fin N ⊕ Fin N → ℕ) : List (Fin N ⊕ Fin N) :=
  (Catlin.Standard.Calculus.enumSum N).flatMap (fun s => List.replicate (γ s) s)

theorem cnRealPartialSeq_canonical {N : ℕ} (γ : Fin N ⊕ Fin N → ℕ)
    (f : Catlin.Cn N → ℂ) :
    (canonicalCnRealList γ).foldr Catlin.Standard.Calculus.cnRealPartial f =
      Catlin.Standard.Calculus.cnRealPartDeriv γ f := by
  unfold canonicalCnRealList Catlin.Standard.Calculus.cnRealPartDeriv
  rw [foldr_flatMap]
  congr 1
  funext s g
  exact foldr_replicate (γ s) s Catlin.Standard.Calculus.cnRealPartial g

theorem count_canonicalCnRealList {N : ℕ} (γ : Fin N ⊕ Fin N → ℕ) (s : Fin N ⊕ Fin N) :
    (canonicalCnRealList γ).count s = γ s := by
  have : LawfulBEq (Fin N ⊕ Fin N) := sum_lawfulBEq_mk
  unfold canonicalCnRealList
  rw [count_flatMap]
  have hmap : (Catlin.Standard.Calculus.enumSum N).map
      (fun t => (List.replicate (γ t) t).count s) =
      (Catlin.Standard.Calculus.enumSum N).map (fun t => if t = s then γ t else 0) := by
    refine List.map_congr_left fun t _ => ?_
    by_cases hts : t = s
    · subst hts; simp
    · simp [List.count_replicate, beq_iff_eq, hts]
  rw [hmap, ← List.sum_toFinset _ (Catlin.Standard.Calculus.nodup_enumSum N)]
  have huniv : (Catlin.Standard.Calculus.enumSum N).toFinset = Finset.univ := by
    ext t; simp [Catlin.Standard.Calculus.mem_enumSum]
  rw [huniv]
  simp

theorem length_canonicalCnRealList {N : ℕ} (γ : Fin N ⊕ Fin N → ℕ) :
    (canonicalCnRealList γ).length = Catlin.midxAbs γ := by
  unfold canonicalCnRealList Catlin.midxAbs
  rw [length_flatMap]
  have hmap : (Catlin.Standard.Calculus.enumSum N).map
      (fun t => (List.replicate (γ t) t).length) =
      (Catlin.Standard.Calculus.enumSum N).map γ :=
    List.map_congr_left fun t _ => by simp
  rw [hmap, ← List.sum_toFinset _ (Catlin.Standard.Calculus.nodup_enumSum N)]
  have huniv : (Catlin.Standard.Calculus.enumSum N).toFinset = Finset.univ := by
    ext t; simp [Catlin.Standard.Calculus.mem_enumSum]
  rw [huniv]

theorem cnRealPartialSeq_eq_cnRealPartDeriv_on {N : ℕ} {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (γ : Fin N ⊕ Fin N → ℕ)
    (hk : ((Catlin.midxAbs γ : ℕ) : ℕ∞ω) ≤ k) (L : List (Fin N ⊕ Fin N))
    (hL : ∀ s : Fin N ⊕ Fin N, L.count s = γ s) {x : Catlin.Cn N} (hx : x ∈ U) :
    L.foldr Catlin.Standard.Calculus.cnRealPartial f x =
      Catlin.Standard.Calculus.cnRealPartDeriv γ f x := by
  have : LawfulBEq (Fin N ⊕ Fin N) := sum_lawfulBEq_mk
  have hp : L.Perm (canonicalCnRealList γ) :=
    List.perm_iff_count.mpr fun s => (hL s).trans (count_canonicalCnRealList γ s).symm
  have hlen : ((L.length : ℕ) : ℕ∞ω) ≤ k := by
    rw [hp.length_eq, length_canonicalCnRealList]
    exact hk
  change (cnRealPartialCommOps N).applySeq L f x = _
  rw [(cnRealPartialCommOps N).applySeq_perm_on hp hU hf hlen hx]
  exact congrFun (cnRealPartialSeq_canonical γ f) x

theorem cnRealPartDeriv_cnRealPartDeriv_on {N : ℕ} {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (γ₁ γ₂ : Fin N ⊕ Fin N → ℕ)
    (hk : ((Catlin.midxAbs γ₁ + Catlin.midxAbs γ₂ : ℕ) : ℕ∞ω) ≤ k)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.Standard.Calculus.cnRealPartDeriv γ₁
        (Catlin.Standard.Calculus.cnRealPartDeriv γ₂ f) x =
      Catlin.Standard.Calculus.cnRealPartDeriv (γ₁ + γ₂) f x := by
  have : LawfulBEq (Fin N ⊕ Fin N) := sum_lawfulBEq_mk
  rw [← cnRealPartialSeq_canonical γ₁, ← cnRealPartialSeq_canonical γ₂]
  have hjoin : (canonicalCnRealList γ₁).foldr Catlin.Standard.Calculus.cnRealPartial
      ((canonicalCnRealList γ₂).foldr Catlin.Standard.Calculus.cnRealPartial f) x =
      (canonicalCnRealList γ₁ ++ canonicalCnRealList γ₂).foldr
        Catlin.Standard.Calculus.cnRealPartial f x := by
    rw [List.foldr_append]
  rw [hjoin]
  refine cnRealPartialSeq_eq_cnRealPartDeriv_on hU hf (γ₁ + γ₂) ?_ _ (fun s => by
    simp [List.count_append, count_canonicalCnRealList]) hx
  simpa [Catlin.midxAbs, Finset.sum_add_distrib] using hk

theorem cnRealPartDeriv_comm_on {N : ℕ} {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (γ₁ γ₂ : Fin N ⊕ Fin N → ℕ)
    (hk : ((Catlin.midxAbs γ₁ + Catlin.midxAbs γ₂ : ℕ) : ℕ∞ω) ≤ k)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.Standard.Calculus.cnRealPartDeriv γ₁
        (Catlin.Standard.Calculus.cnRealPartDeriv γ₂ f) x =
      Catlin.Standard.Calculus.cnRealPartDeriv γ₂
        (Catlin.Standard.Calculus.cnRealPartDeriv γ₁ f) x := by
  have hk' : ((Catlin.midxAbs γ₂ + Catlin.midxAbs γ₁ : ℕ) : ℕ∞ω) ≤ k := by
    rwa [add_comm (Catlin.midxAbs γ₂) (Catlin.midxAbs γ₁)]
  rw [cnRealPartDeriv_cnRealPartDeriv_on hU hf γ₁ γ₂ hk hx,
    cnRealPartDeriv_cnRealPartDeriv_on hU hf γ₂ γ₁ hk' hx, add_comm]

end DirectionalAndRealPartial

/-! ### 4. Directional and coordinate Wirtinger derivative symmetry (`C^k(U)`) -/

section WirtingerSymm

/-- One directional Wirtinger step: `Sum.inl v ↦ dzDir v`, `Sum.inr v ↦ dzbarDir v`. -/
noncomputable def wirtDirStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    E ⊕ E → (E → ℂ) → E → ℂ
  | Sum.inl v => Catlin.dzDir v
  | Sum.inr v => Catlin.dzbarDir v

/-- Sequential application of directional Wirtinger steps along `L : List (E ⊕ E)`. -/
noncomputable def wirtDirSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : List (E ⊕ E)) (f : E → ℂ) : E → ℂ :=
  L.foldr wirtDirStep f

theorem contDiffOn_pred_dzDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ∞ω} {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ (r + 1) f U)
    (v : E) :
    ContDiffOn ℝ r (Catlin.dzDir v f) U := by
  have h1 : ContDiffOn ℝ r (fun x => fderiv ℝ f x) U := hf.fderiv_of_isOpen hU le_rfl
  have h2 : ∀ w : E, ContDiffOn ℝ r (fun x => fderiv ℝ f x w) U :=
    fun w => h1.clm_apply (contDiffOn_const (c := w))
  unfold Catlin.dzDir
  exact contDiffOn_const.mul ((h2 v).sub (contDiffOn_const.mul (h2 (Complex.I • v))))

theorem contDiffOn_pred_dzbarDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ∞ω} {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ (r + 1) f U)
    (v : E) :
    ContDiffOn ℝ r (Catlin.dzbarDir v f) U := by
  have h1 : ContDiffOn ℝ r (fun x => fderiv ℝ f x) U := hf.fderiv_of_isOpen hU le_rfl
  have h2 : ∀ w : E, ContDiffOn ℝ r (fun x => fderiv ℝ f x w) U :=
    fun w => h1.clm_apply (contDiffOn_const (c := w))
  unfold Catlin.dzbarDir
  exact contDiffOn_const.mul ((h2 v).add (contDiffOn_const.mul (h2 (Complex.I • v))))

/-- `CommDiffOps` instance for directional Wirtinger operators `dzDir` and `dzbarDir`. -/
noncomputable def wirtDirCommOps (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    CommDiffOps (E ⊕ E) E ℂ where
  apply := wirtDirStep
  congr_nhds s _ _ _ h := by
    cases s with
    | inl v => exact Catlin.dzDir_congr_of_eventuallyEq h v
    | inr v => exact Catlin.dzbarDir_congr_of_eventuallyEq h v
  contDiffOn_pred s _ _ _ hU hf := by
    cases s with
    | inl v => exact contDiffOn_pred_dzDir hU hf v
    | inr v => exact contDiffOn_pred_dzbarDir hU hf v
  comm_two s₁ s₂ _ _ hf := by
    cases s₁ with
    | inl u =>
      cases s₂ with
      | inl v => exact Catlin.dzDir_comm hf u v
      | inr v => exact Catlin.dzDir_dzbarDir_comm hf u v
    | inr u =>
      cases s₂ with
      | inl v => exact (Catlin.dzDir_dzbarDir_comm hf v u).symm
      | inr v => exact Catlin.dzbarDir_comm hf u v

/-- Canonical operator list for `wirtDir e α β`. -/
def canonicalWirtDirList {m : ℕ} {E : Type*} (e : Fin m → E) (α β : Fin m → ℕ) :
    List (E ⊕ E) :=
  ((List.finRange m).flatMap fun j => List.replicate (α j) (Sum.inl (e j))) ++
    ((List.finRange m).flatMap fun j => List.replicate (β j) (Sum.inr (e j)))

theorem wirtDirSeq_canonical {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : Fin m → E) (α β : Fin m → ℕ) (f : E → ℂ) :
    wirtDirSeq (canonicalWirtDirList e α β) f = Catlin.wirtDir e α β f := by
  unfold wirtDirSeq canonicalWirtDirList Catlin.wirtDir
  rw [List.foldr_append, foldr_flatMap, foldr_flatMap]
  have h1 : (fun j (g : E → ℂ) => (List.replicate (α j) (Sum.inl (e j))).foldr wirtDirStep g) =
      (fun j g => (Catlin.dzDir (e j))^[α j] g) := by
    funext j g
    exact foldr_replicate (α j) (Sum.inl (e j)) wirtDirStep g
  have h2 : (fun j (g : E → ℂ) => (List.replicate (β j) (Sum.inr (e j))).foldr wirtDirStep g) =
      (fun j g => (Catlin.dzbarDir (e j))^[β j] g) := by
    funext j g
    exact foldr_replicate (β j) (Sum.inr (e j)) wirtDirStep g
  rw [h1, h2]

theorem length_canonicalWirtDirList {m : ℕ} {E : Type*} (e : Fin m → E) (α β : Fin m → ℕ) :
    (canonicalWirtDirList e α β).length = Catlin.midxAbs α + Catlin.midxAbs β := by
  unfold canonicalWirtDirList Catlin.midxAbs
  rw [List.length_append, length_flatMap, length_flatMap]
  have h1 : (List.finRange m).map (fun j => (List.replicate (α j) (Sum.inl (e j) : E ⊕ E)).length) =
      (List.finRange m).map α := List.map_congr_left fun j _ => by simp
  have h2 : (List.finRange m).map (fun j => (List.replicate (β j) (Sum.inr (e j) : E ⊕ E)).length) =
      (List.finRange m).map β := List.map_congr_left fun j _ => by simp
  rw [h1, h2, ← List.sum_toFinset _ (List.nodup_finRange m),
    ← List.sum_toFinset _ (List.nodup_finRange m)]
  have huniv : (List.finRange m).toFinset = Finset.univ := by ext j; simp
  rw [huniv]

theorem wirtDirSeq_perm_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L₁ L₂ : List (E ⊕ E)} (hp : L₁.Perm L₂) {U : Set E} (hU : IsOpen U) {k : ℕ∞ω}
    {f : E → ℂ} (hf : ContDiffOn ℝ k f U) (hk : ((L₁.length : ℕ) : ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) :
    wirtDirSeq L₁ f x = wirtDirSeq L₂ f x :=
  (wirtDirCommOps E).applySeq_perm_on hp hU hf hk hx

theorem wirtDirSeq_eq_wirtDir_on {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : Fin m → E) (α β : Fin m → ℕ) {U : Set E} (hU : IsOpen U) {k : ℕ∞ω}
    {f : E → ℂ} (hf : ContDiffOn ℝ k f U)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    {L : List (E ⊕ E)} (hp : L.Perm (canonicalWirtDirList e α β))
    {x : E} (hx : x ∈ U) :
    wirtDirSeq L f x = Catlin.wirtDir e α β f x := by
  have hlen : ((L.length : ℕ) : ℕ∞ω) ≤ k := by
    rw [hp.length_eq, length_canonicalWirtDirList]
    exact hk
  rw [wirtDirSeq_perm_on hp hU hf hlen hx, wirtDirSeq_canonical]

theorem wirtDir_comm_on_of_le {m₁ m₂ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {k : ℕ∞ω} {f : E → ℂ} (hf : ContDiffOn ℝ k f U)
    (e₁ : Fin m₁ → E) (α β : Fin m₁ → ℕ) (e₂ : Fin m₂ → E) (γ δ : Fin m₂ → ℕ)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β + (Catlin.midxAbs γ + Catlin.midxAbs δ) : ℕ) :
      ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) :
    Catlin.wirtDir e₁ α β (Catlin.wirtDir e₂ γ δ f) x =
      Catlin.wirtDir e₂ γ δ (Catlin.wirtDir e₁ α β f) x := by
  simp_rw [← wirtDirSeq_canonical e₁ α β, ← wirtDirSeq_canonical e₂ γ δ]
  have hlen : (((canonicalWirtDirList e₁ α β).length +
      (canonicalWirtDirList e₂ γ δ).length : ℕ) : ℕ∞ω) ≤ k := by
    rw [length_canonicalWirtDirList, length_canonicalWirtDirList]
    exact hk
  change (wirtDirCommOps E).applySeq (canonicalWirtDirList e₁ α β)
      ((wirtDirCommOps E).applySeq (canonicalWirtDirList e₂ γ δ) f) x =
    (wirtDirCommOps E).applySeq (canonicalWirtDirList e₂ γ δ)
      ((wirtDirCommOps E).applySeq (canonicalWirtDirList e₁ α β) f) x
  exact (wirtDirCommOps E).applySeq_comm_applySeq_on
    (canonicalWirtDirList e₁ α β) (canonicalWirtDirList e₂ γ δ) hU hf hlen hx

/-! #### Coordinate Wirtinger operators on `ℂ^N = Cn N` -/

/-- One coordinate Wirtinger step on `ℂ^N`: `Sum.inl j ↦ ∂/∂z_j`, `Sum.inr j ↦ ∂/∂z̄_j`. -/
noncomputable def wirtStep {N : ℕ} : Fin N ⊕ Fin N → (Catlin.Cn N → ℂ) → Catlin.Cn N → ℂ :=
  Sum.elim Catlin.dz Catlin.dzbar

/-- Sequential application of coordinate Wirtinger operators along `L : List (Fin N ⊕ Fin N)`. -/
noncomputable def wirtSeq {N : ℕ} (L : List (Fin N ⊕ Fin N)) (f : Catlin.Cn N → ℂ) :
    Catlin.Cn N → ℂ :=
  L.foldr wirtStep f

/-- Canonical operator list for `wirt α β` (`D^α D̄^β`). -/
def canonicalWirtList {N : ℕ} (α β : Fin N → ℕ) : List (Fin N ⊕ Fin N) :=
  ((List.finRange N).flatMap fun j => List.replicate (α j) (Sum.inl j)) ++
    ((List.finRange N).flatMap fun j => List.replicate (β j) (Sum.inr j))

theorem wirtStep_eq_wirtFirstOrderOps {N : ℕ} (s : Fin N ⊕ Fin N) (f : Catlin.Cn N → ℂ) :
    wirtStep s f = (Catlin.Standard.Calculus.wirtFirstOrderOps N s).apply f := by
  cases s with
  | inl j => exact Catlin.Standard.Calculus.dz_eq_wirtOp j f
  | inr j => exact Catlin.Standard.Calculus.dzbar_eq_wirtOp j f

/-- Expressing `dz j` as a constant-coefficient linear combination of `cnRealPartial`. -/
theorem dz_eq_cnRealPartial {N : ℕ} (j : Fin N) (f : Catlin.Cn N → ℂ) (x : Catlin.Cn N) :
    Catlin.dz j f x =
      (1 / 2 : ℂ) * (Catlin.Standard.Calculus.cnRealPartial (Sum.inl j) f x -
        Complex.I * Catlin.Standard.Calculus.cnRealPartial (Sum.inr j) f x) := rfl

/-- Expressing `dzbar j` as a constant-coefficient linear combination of `cnRealPartial`. -/
theorem dzbar_eq_cnRealPartial {N : ℕ} (j : Fin N) (f : Catlin.Cn N → ℂ) (x : Catlin.Cn N) :
    Catlin.dzbar j f x =
      (1 / 2 : ℂ) * (Catlin.Standard.Calculus.cnRealPartial (Sum.inl j) f x +
        Complex.I * Catlin.Standard.Calculus.cnRealPartial (Sum.inr j) f x) := rfl

/-- `CommDiffOps` instance for coordinate Wirtinger operators `dz j` and `dzbar j` on `ℂ^N`. -/
noncomputable def wirtCommOps (N : ℕ) :
    CommDiffOps (Fin N ⊕ Fin N) (Catlin.Cn N) ℂ where
  apply := wirtStep
  congr_nhds s _ _ _ h := by
    cases s with
    | inl j => exact Catlin.dzDir_congr_of_eventuallyEq h (Catlin.Cn.e j)
    | inr j => exact Catlin.dzbarDir_congr_of_eventuallyEq h (Catlin.Cn.e j)
  contDiffOn_pred s _ _ _ hU hf := by
    cases s with
    | inl j => exact contDiffOn_pred_dzDir hU hf (Catlin.Cn.e j)
    | inr j => exact contDiffOn_pred_dzbarDir hU hf (Catlin.Cn.e j)
  comm_two s₁ s₂ _ _ hf := by
    cases s₁ with
    | inl j =>
      cases s₂ with
      | inl k => exact Catlin.dz_comm hf j k
      | inr k => exact Catlin.dz_dzbar_comm hf j k
    | inr j =>
      cases s₂ with
      | inl k => exact (Catlin.dz_dzbar_comm hf k j).symm
      | inr k => exact Catlin.dzbar_comm hf j k

theorem wirtSeq_canonical {N : ℕ} (α β : Fin N → ℕ) (f : Catlin.Cn N → ℂ) :
    wirtSeq (canonicalWirtList α β) f = Catlin.wirt α β f := by
  unfold wirtSeq canonicalWirtList Catlin.wirt Catlin.wirtDir
  rw [List.foldr_append, foldr_flatMap, foldr_flatMap]
  have h1 : (fun j (g : Catlin.Cn N → ℂ) =>
      (List.replicate (α j) (Sum.inl j)).foldr wirtStep g) =
      (fun j g => (Catlin.dzDir (Catlin.Cn.e j))^[α j] g) := by
    funext j g
    exact foldr_replicate (α j) (Sum.inl j) wirtStep g
  have h2 : (fun j (g : Catlin.Cn N → ℂ) =>
      (List.replicate (β j) (Sum.inr j)).foldr wirtStep g) =
      (fun j g => (Catlin.dzbarDir (Catlin.Cn.e j))^[β j] g) := by
    funext j g
    exact foldr_replicate (β j) (Sum.inr j) wirtStep g
  rw [h1, h2]

theorem count_inl_canonicalWirtList {N : ℕ} (α β : Fin N → ℕ) (j : Fin N) :
    (canonicalWirtList α β).count (Sum.inl j) = α j := by
  have : LawfulBEq (Fin N ⊕ Fin N) := sum_lawfulBEq_mk
  unfold canonicalWirtList
  rw [List.count_append, count_flatMap, count_flatMap]
  have h1 : (List.finRange N).map
      (fun i => (List.replicate (α i) (Sum.inl i : Fin N ⊕ Fin N)).count (Sum.inl j)) =
      (List.finRange N).map (fun i => if i = j then α i else 0) := by
    refine List.map_congr_left fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [List.count_replicate, beq_iff_eq, hij]
  have h2 : (List.finRange N).map
      (fun i => (List.replicate (β i) (Sum.inr i : Fin N ⊕ Fin N)).count (Sum.inl j)) =
      (List.finRange N).map (fun _ => 0) := by
    refine List.map_congr_left fun i _ => ?_
    simp [List.count_replicate, beq_iff_eq]
  rw [h1, h2, ← List.sum_toFinset _ (List.nodup_finRange N),
    ← List.sum_toFinset _ (List.nodup_finRange N)]
  have huniv : (List.finRange N).toFinset = Finset.univ := by ext i; simp
  rw [huniv]
  simp

theorem count_inr_canonicalWirtList {N : ℕ} (α β : Fin N → ℕ) (j : Fin N) :
    (canonicalWirtList α β).count (Sum.inr j) = β j := by
  have : LawfulBEq (Fin N ⊕ Fin N) := sum_lawfulBEq_mk
  unfold canonicalWirtList
  rw [List.count_append, count_flatMap, count_flatMap]
  have h1 : (List.finRange N).map
      (fun i => (List.replicate (α i) (Sum.inl i : Fin N ⊕ Fin N)).count (Sum.inr j)) =
      (List.finRange N).map (fun _ => 0) := by
    refine List.map_congr_left fun i _ => ?_
    simp [List.count_replicate, beq_iff_eq]
  have h2 : (List.finRange N).map
      (fun i => (List.replicate (β i) (Sum.inr i : Fin N ⊕ Fin N)).count (Sum.inr j)) =
      (List.finRange N).map (fun i => if i = j then β i else 0) := by
    refine List.map_congr_left fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [List.count_replicate, beq_iff_eq, hij]
  rw [h1, h2, ← List.sum_toFinset _ (List.nodup_finRange N),
    ← List.sum_toFinset _ (List.nodup_finRange N)]
  have huniv : (List.finRange N).toFinset = Finset.univ := by ext i; simp
  rw [huniv]
  simp

theorem length_canonicalWirtList {N : ℕ} (α β : Fin N → ℕ) :
    (canonicalWirtList α β).length = Catlin.midxAbs α + Catlin.midxAbs β := by
  unfold canonicalWirtList Catlin.midxAbs
  rw [List.length_append, length_flatMap, length_flatMap]
  have h1 : (List.finRange N).map
      (fun j => (List.replicate (α j) (Sum.inl j : Fin N ⊕ Fin N)).length) =
      (List.finRange N).map α := List.map_congr_left fun j _ => by simp
  have h2 : (List.finRange N).map
      (fun j => (List.replicate (β j) (Sum.inr j : Fin N ⊕ Fin N)).length) =
      (List.finRange N).map β := List.map_congr_left fun j _ => by simp
  rw [h1, h2, ← List.sum_toFinset _ (List.nodup_finRange N),
    ← List.sum_toFinset _ (List.nodup_finRange N)]
  have huniv : (List.finRange N).toFinset = Finset.univ := by ext j; simp
  rw [huniv]

theorem perm_canonicalWirtList_iff {N : ℕ} (L : List (Fin N ⊕ Fin N)) (α β : Fin N → ℕ) :
    L.Perm (canonicalWirtList α β) ↔
      (∀ j : Fin N, L.count (Sum.inl j) = α j) ∧
        (∀ j : Fin N, L.count (Sum.inr j) = β j) := by
  have : LawfulBEq (Fin N ⊕ Fin N) := sum_lawfulBEq_mk
  rw [List.perm_iff_count]
  constructor
  · intro h
    refine ⟨fun j => (h (Sum.inl j)).trans (count_inl_canonicalWirtList α β j),
      fun j => (h (Sum.inr j)).trans (count_inr_canonicalWirtList α β j)⟩
  · rintro ⟨h1, h2⟩ s
    cases s with
    | inl j => exact (h1 j).trans (count_inl_canonicalWirtList α β j).symm
    | inr j => exact (h2 j).trans (count_inr_canonicalWirtList α β j).symm

theorem canonicalWirtDirList_eq_map {m : ℕ} {E : Type*} (e : Fin m → E) (α β : Fin m → ℕ) :
    canonicalWirtDirList e α β = (canonicalWirtList α β).map (Sum.map e e) := by
  simp [canonicalWirtDirList, canonicalWirtList, List.map_append, List.map_flatMap,
    List.map_replicate]

theorem wirtDir_wirtDir_on {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : Fin m → E) (μ ν α β : Fin m → ℕ) {U : Set E} (hU : IsOpen U) {k : ℕ∞ω}
    {f : E → ℂ} (hf : ContDiffOn ℝ k f U)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β + (Catlin.midxAbs μ + Catlin.midxAbs ν) : ℕ) :
      ℕ∞ω) ≤ k)
    {x : E} (hx : x ∈ U) :
    Catlin.wirtDir e μ ν (Catlin.wirtDir e α β f) x =
      Catlin.wirtDir e (α + μ) (β + ν) f x := by
  rw [← wirtDirSeq_canonical e μ ν, ← wirtDirSeq_canonical e α β]
  have hjoin : wirtDirSeq (canonicalWirtDirList e μ ν)
      (wirtDirSeq (canonicalWirtDirList e α β) f) x =
      wirtDirSeq (canonicalWirtDirList e μ ν ++ canonicalWirtDirList e α β) f x := by
    simp [wirtDirSeq, List.foldr_append]
  rw [hjoin]
  have hp_fin : (canonicalWirtList μ ν ++ canonicalWirtList α β).Perm
      (canonicalWirtList (α + μ) (β + ν)) := by
    rw [perm_canonicalWirtList_iff]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simp [List.count_append, count_inl_canonicalWirtList, Nat.add_comm]
    · simp [List.count_append, count_inr_canonicalWirtList, Nat.add_comm]
  have hp : (canonicalWirtDirList e μ ν ++ canonicalWirtDirList e α β).Perm
      (canonicalWirtDirList e (α + μ) (β + ν)) := by
    rw [canonicalWirtDirList_eq_map, canonicalWirtDirList_eq_map, canonicalWirtDirList_eq_map,
      ← List.map_append]
    exact hp_fin.map _
  refine wirtDirSeq_eq_wirtDir_on e (α + μ) (β + ν) hU hf ?_ hp hx
  simpa [Catlin.midxAbs, Finset.sum_add_distrib, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm] using hk

/-- Any two permuted sequences of first-order coordinate Wirtinger operators give the same value
on `C^k(U)` whenever `L₁.length ≤ k`. -/
theorem wirtSeq_perm_on {N : ℕ} {L₁ L₂ : List (Fin N ⊕ Fin N)} (hp : L₁.Perm L₂)
    {U : Set (Catlin.Cn N)} (hU : IsOpen U) {k : ℕ∞ω} {f : Catlin.Cn N → ℂ}
    (hf : ContDiffOn ℝ k f U) (hk : ((L₁.length : ℕ) : ℕ∞ω) ≤ k)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    wirtSeq L₁ f x = wirtSeq L₂ f x :=
  (wirtCommOps N).applySeq_perm_on hp hU hf hk hx

/-- Any sequence `L` containing `α j` copies of `∂/∂z_j` and `β j` copies of `∂/∂z̄_j` evaluates
to `wirt α β f` on `C^k(U)` whenever `|α| + |β| ≤ k`. -/
theorem wirtSeq_eq_wirt_on {N : ℕ} {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (α β : Fin N → ℕ)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β : ℕ) : ℕ∞ω) ≤ k)
    (L : List (Fin N ⊕ Fin N))
    (hL_inl : ∀ j : Fin N, L.count (Sum.inl j) = α j)
    (hL_inr : ∀ j : Fin N, L.count (Sum.inr j) = β j)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    wirtSeq L f x = Catlin.wirt α β f x := by
  have hp : L.Perm (canonicalWirtList α β) :=
    (perm_canonicalWirtList_iff L α β).mpr ⟨hL_inl, hL_inr⟩
  have hlen : ((L.length : ℕ) : ℕ∞ω) ≤ k := by
    rw [hp.length_eq, length_canonicalWirtList]
    exact hk
  rw [wirtSeq_perm_on hp hU hf hlen hx, wirtSeq_canonical]

theorem wirt_wirt_on {N : ℕ} (μ ν α β : Fin N → ℕ) {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β + (Catlin.midxAbs μ + Catlin.midxAbs ν) : ℕ) :
      ℕ∞ω) ≤ k)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.wirt μ ν (Catlin.wirt α β f) x = Catlin.wirt (α + μ) (β + ν) f x := by
  unfold Catlin.wirt
  exact wirtDir_wirtDir_on (fun j => Catlin.Cn.e j) μ ν α β hU hf hk hx

theorem wirt_comm_on {N : ℕ} (μ ν α β : Fin N → ℕ) {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β + (Catlin.midxAbs μ + Catlin.midxAbs ν) : ℕ) :
      ℕ∞ω) ≤ k)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.wirt μ ν (Catlin.wirt α β f) x = Catlin.wirt α β (Catlin.wirt μ ν f) x := by
  have hk' : ((Catlin.midxAbs μ + Catlin.midxAbs ν + (Catlin.midxAbs α + Catlin.midxAbs β) : ℕ) :
      ℕ∞ω) ≤ k := by
    rwa [add_comm (Catlin.midxAbs μ + Catlin.midxAbs ν)]
  rw [wirt_wirt_on μ ν α β hU hf hk hx, wirt_wirt_on α β μ ν hU hf hk' hx,
    add_comm α μ, add_comm β ν]

theorem dz_wirt_on {N : ℕ} (j : Fin N) (α β : Fin N → ℕ) {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.dz j (Catlin.wirt α β f) x = Catlin.wirt (α + Pi.single j 1) β f x :=
  Catlin.dz_wirt_on j α β hf hU hk hx

theorem wirt_dz_on {N : ℕ} (j : Fin N) (α β : Fin N → ℕ) {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.wirt α β (Catlin.dz j f) x = Catlin.wirt (α + Pi.single j 1) β f x :=
  Catlin.wirt_dz_on j α β hf hU hk hx

theorem dzbar_wirt_on {N : ℕ} (j : Fin N) (α β : Fin N → ℕ) {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.dzbar j (Catlin.wirt α β f) x = Catlin.wirt α (β + Pi.single j 1) f x :=
  Catlin.dzbar_wirt_on j α β hf hU hk hx

theorem wirt_dzbar_on {N : ℕ} (j : Fin N) (α β : Fin N → ℕ) {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U)
    (hk : ((Catlin.midxAbs α + Catlin.midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k)
    {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.wirt α β (Catlin.dzbar j f) x = Catlin.wirt α (β + Pi.single j 1) f x :=
  Catlin.wirt_dzbar_on j α β hf hU hk hx

theorem dz_comm_on {N : ℕ} {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (hk : (2 : ℕ∞ω) ≤ k)
    (j l : Fin N) {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.dz j (Catlin.dz l f) x = Catlin.dz l (Catlin.dz j f) x :=
  Catlin.dz_comm ((hf.contDiffAt (hU.mem_nhds hx)).of_le hk) j l

theorem dzbar_comm_on {N : ℕ} {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (hk : (2 : ℕ∞ω) ≤ k)
    (j l : Fin N) {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.dzbar j (Catlin.dzbar l f) x = Catlin.dzbar l (Catlin.dzbar j f) x :=
  Catlin.dzbar_comm ((hf.contDiffAt (hU.mem_nhds hx)).of_le hk) j l

theorem dz_dzbar_comm_on {N : ℕ} {U : Set (Catlin.Cn N)} (hU : IsOpen U)
    {k : ℕ∞ω} {f : Catlin.Cn N → ℂ} (hf : ContDiffOn ℝ k f U) (hk : (2 : ℕ∞ω) ≤ k)
    (j l : Fin N) {x : Catlin.Cn N} (hx : x ∈ U) :
    Catlin.dz j (Catlin.dzbar l f) x = Catlin.dzbar l (Catlin.dz j f) x :=
  Catlin.dz_dzbar_comm ((hf.contDiffAt (hU.mem_nhds hx)).of_le hk) j l

end WirtingerSymm

end Catlin.Standard.Calculus.SchwarzMixed
