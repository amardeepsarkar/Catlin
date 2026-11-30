import Catlin.C87.W8a.LWData
import Catlin.C87.W8b.Scales

/-!
# Catlin.C87.W8b.SystemSupply

System supplies of class `K` on `V_s ⊆ U₀` for Chapter W8b, interfacing Sections 4–8 (`W6`, `W7a`,
`W7b`) with the exceptional-set assembly of Section 9 (Catlin 1987, §9, Definition 34.6, blueprint
label `c87:aux:W8-SYS`):

* `sysDropSet S T V_s Sys s γ Θ`: the generation-`(γ + 1)` multitype-drop set
  `P^s_γ(Θ) := {z' ∈ bΩ ∩ V_s : ∃ Θ' ∈ Γ'_d(T), Θ' < Θ ∧ Sys s (γ + 1) z' Θ'} ∪ (bΩ \ V_s)`.
* `SystemSupply S T K V_s s₀` (`[c87:aux:W8-SYS]`): bundled system supply of class `K` on an open
  neighbourhood `V_s ⊆ U₀` of `z₀` with `2 ≤ T`, `s₀ ∈ (0, 1)`, generation bound
  `G := L = |Γ'_d(T)|`, domain containment `Sys^s_γ ⊆ (bΩ ∩ V_s) × Γ'_d(T)`, initialization
  `(SYS1)` at `γ = 0`, and local-weight-datum supply `(SYS2)` for `γ < G` at scale `δ_s(Θ⁺)` and
  drop set `P^s_γ(Θ)`.
* Derived API: `chooseSys0` (Step 1 of `assembly`), `datum` (`Classical.choice` unpacker for
  `(SYS2)`), `drop_in_V_s` (Step 2 of `thm91Catlin` and Step 5 of `assembly`), and invariance under
  shrinking `s₀`, relaxing `K`, and shrinking `V_s`.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W8

/-! ## 1. Drop set `P^s_γ(Θ)` of Definition 34.6 `(SYS2)` -/

/-- Generation-`(γ + 1)` multitype-drop set
`P^s_γ(Θ) := {z' ∈ bΩ ∩ V_s : ∃ Θ' ∈ Γ'_d(T), Θ' < Θ ∧ Sys s (γ + 1) z' Θ'} ∪ (bΩ \ V_s)`
from Definition 34.6 `(SYS2)`. -/
def sysDropSet {n : ℕ} (S : Setting n) (T : ℕ) (V_s : Set (Cn n))
    (Sys : ℝ → ℕ → Cn n → _root_.List ℝ → Prop) (s : ℝ) (γ : ℕ) (Θ : _root_.List ℝ) :
    Set (Cn n) :=
  {z' ∈ frontier S.Ω ∩ V_s |
    ∃ Θ' ∈ gammaPrimeTop n S.q T, Θ' < Θ ∧ Sys s (γ + 1) z' Θ'} ∪
    (frontier S.Ω \ V_s)

section DropSetAPI

variable {n : ℕ} {S : Setting n} {T : ℕ} {V_s : Set (Cn n)}
  {Sys : ℝ → ℕ → Cn n → _root_.List ℝ → Prop} {s : ℝ} {γ : ℕ} {Θ : _root_.List ℝ}

theorem sysDropSet_sub_frontier :
    sysDropSet S T V_s Sys s γ Θ ⊆ frontier S.Ω := by
  rintro z' (⟨⟨hzf, _⟩, _⟩ | ⟨hzf, _⟩) <;> exact hzf

theorem mem_sysDropSet_of_notMem_V_s {z' : Cn n}
    (hzf : z' ∈ frontier S.Ω) (hnot : z' ∉ V_s) :
    z' ∈ sysDropSet S T V_s Sys s γ Θ :=
  Or.inr ⟨hzf, hnot⟩

theorem mem_sysDropSet_of_lt {z' : Cn n} (hz' : z' ∈ frontier S.Ω ∩ V_s)
    {Θ' : _root_.List ℝ} (hΘ' : Θ' ∈ gammaPrimeTop n S.q T)
    (hlt : Θ' < Θ) (hsys : Sys s (γ + 1) z' Θ') :
    z' ∈ sysDropSet S T V_s Sys s γ Θ :=
  Or.inl ⟨hz', Θ', hΘ', hlt, hsys⟩

/-- Inside `V_s`, membership in `P^s_γ(Θ)` forces a strict multitype drop `< Θ` at generation
`γ + 1` (used in `thm91Catlin` Step 2 and `assembly` Step 5). -/
theorem mem_sysDropSet_iff_of_mem_V_s {z' : Cn n} (hz'V : z' ∈ V_s) :
    z' ∈ sysDropSet S T V_s Sys s γ Θ ↔
      z' ∈ frontier S.Ω ∧
        ∃ Θ' ∈ gammaPrimeTop n S.q T, Θ' < Θ ∧ Sys s (γ + 1) z' Θ' := by
  constructor
  · rintro (⟨⟨hzf, _⟩, hex⟩ | ⟨_, hnot⟩)
    · exact ⟨hzf, hex⟩
    · exact False.elim (hnot hz'V)
  · rintro ⟨hzf, hex⟩
    exact Or.inl ⟨⟨hzf, hz'V⟩, hex⟩

/-- At `Θ = Θ_L = thetaLast`, no element of `Γ'_d(T)` lies strictly below `Θ_L`, so
`P^s_γ(Θ_L) = bΩ \ V_s`. -/
theorem sysDropSet_thetaLast_eq_diff :
    sysDropSet S T V_s Sys s γ (thetaLast n S.q T) = frontier S.Ω \ V_s := by
  ext z'
  constructor
  · rintro (⟨_, Θ', hΘ', hlt, _⟩ | hdiff)
    · exact False.elim (not_lt_thetaLast_of_mem_gammaPrimeTop hΘ' hlt)
    · exact hdiff
  · intro hdiff
    exact Or.inr hdiff

end DropSetAPI

/-! ## 2. Primary definition `Catlin.C87.W8.SystemSupply` (`c87:aux:W8-SYS`) -/

/-- [c87:aux:W8-SYS] System supply of class `K = (C_N, c_N, c_D)` on an open neighbourhood
`V_s ⊆ U₀` of `z₀` with truncation parameter `T ≥ 2`, threshold `s₀ ∈ (0, 1)`, and generation
bound `G := L = |Γ'_d(T)|`: a family of relations `Sys s γ ⊆ (bΩ ∩ V_s) × Γ'_d(T)` for
`s ∈ (0, s₀]` and `γ ∈ {0, …, G}` satisfying `(SYS1)` and `(SYS2)` (Definition 34.6,
Catlin 1987, §9). -/
structure SystemSupply {n : ℕ} (S : Setting n) (T : ℕ) (K : LWClass)
    (V_s : Set (Cn n)) (s₀ : ℝ) where
  /-- Truncation parameter satisfies `2 ≤ T` (Convention 34.1). -/
  two_le_T : 2 ≤ T
  /-- `V_s` is open in `ℂⁿ`. -/
  isOpen_V_s : IsOpen V_s
  /-- `V_s ⊆ U₀`. -/
  V_s_sub_U₀ : V_s ⊆ S.U₀
  /-- `z₀ ∈ V_s`. -/
  z₀_mem_V_s : S.z₀ ∈ V_s
  /-- Base scale bound satisfies `0 < s₀`. -/
  s₀_pos : 0 < s₀
  /-- Base scale bound satisfies `s₀ < 1`. -/
  s₀_lt_one : s₀ < 1
  /-- Family of relations `(p, Θ) ∈ Sys^s_γ` (`Sys s γ p Θ`). -/
  Sys : ℝ → ℕ → Cn n → _root_.List ℝ → Prop
  /-- Domain inclusion `Sys^s_γ ⊆ (bΩ ∩ V_s) × Γ'_d(T)` for `s ∈ (0, s₀]` and `γ ≤ G = L`. -/
  sys_mem : ∀ {s : ℝ}, s ∈ Set.Ioc 0 s₀ → ∀ {γ : ℕ}, γ ≤ topCountL n S.q T →
    ∀ {p : Cn n} {Θ : _root_.List ℝ}, Sys s γ p Θ →
      p ∈ frontier S.Ω ∩ V_s ∧ Θ ∈ gammaPrimeTop n S.q T
  /-- `(SYS1)` Every `p ∈ bΩ ∩ V_s` carries some `Θ ∈ Γ'_d(T)` at generation `0`. -/
  sys1 : ∀ {s : ℝ}, s ∈ Set.Ioc 0 s₀ → ∀ p ∈ frontier S.Ω ∩ V_s,
    ∃ Θ ∈ gammaPrimeTop n S.q T, Sys s 0 p Θ
  /-- `(SYS2)` For every `s ∈ (0, s₀]`, `γ < G = L`, and `(a, Θ) ∈ Sys^s_γ`, there is a local
  weight datum of class `K` at `a` with scale `δ_s(Θ⁺)` and drop set `P^s_γ(Θ)`. -/
  sys2 : ∀ {s : ℝ}, s ∈ Set.Ioc 0 s₀ → ∀ {γ : ℕ}, γ < topCountL n S.q T →
    ∀ {a : Cn n} {Θ : _root_.List ℝ}, Sys s γ a Θ →
      Nonempty (LWData S K a (scales n S.q T s (listPlus T Θ))
        (sysDropSet S T V_s Sys s γ Θ))

/-! ## 3. Derived API for `SystemSupply` -/

namespace SystemSupply

variable {n : ℕ} {S : Setting n} {T : ℕ} {K : LWClass} {V_s : Set (Cn n)} {s₀ : ℝ}

/-- Generation bound `G := L = |Γ'_d(T)|` of Definition 34.6. -/
noncomputable def G (_ : SystemSupply S T K V_s s₀) : ℕ :=
  topCountL n S.q T

/-- Top-list count alias `L = |Γ'_d(T)|` on a `SystemSupply`. -/
noncomputable abbrev L (sup : SystemSupply S T K V_s s₀) : ℕ :=
  sup.G

/-- Scoped drop set `P^s_γ(Θ)` of `sup : SystemSupply S T K V_s s₀`. -/
def dropSet (sup : SystemSupply S T K V_s s₀) (s : ℝ) (γ : ℕ) (Θ : _root_.List ℝ) :
    Set (Cn n) :=
  sysDropSet S T V_s sup.Sys s γ Θ

theorem toLists (sup : SystemSupply S T K V_s s₀) : lists n S.q T :=
  lists.ofSetting S sup.two_le_T

theorem one_le_T (sup : SystemSupply S T K V_s s₀) : 1 ≤ T :=
  sup.toLists.one_le_T

theorem one_le_G (sup : SystemSupply S T K V_s s₀) : 1 ≤ sup.G :=
  one_le_topCountL sup.two_le_T

theorem G_pos (sup : SystemSupply S T K V_s s₀) : 0 < sup.G :=
  sup.one_le_G

theorem s₀_mem_Ioo (sup : SystemSupply S T K V_s s₀) : s₀ ∈ Set.Ioo 0 1 :=
  ⟨sup.s₀_pos, sup.s₀_lt_one⟩

theorem s₀_mem_Ioc (sup : SystemSupply S T K V_s s₀) : s₀ ∈ Set.Ioc 0 1 :=
  ⟨sup.s₀_pos, sup.s₀_lt_one.le⟩

theorem V_s_nonempty (sup : SystemSupply S T K V_s s₀) : V_s.Nonempty :=
  ⟨S.z₀, sup.z₀_mem_V_s⟩

theorem z₀_mem_frontier_inter_V_s (sup : SystemSupply S T K V_s s₀) :
    S.z₀ ∈ frontier S.Ω ∩ V_s :=
  ⟨S.z₀_mem_frontier, sup.z₀_mem_V_s⟩

theorem dropSet_sub_frontier (sup : SystemSupply S T K V_s s₀)
    (s : ℝ) (γ : ℕ) (Θ : _root_.List ℝ) :
    sup.dropSet s γ Θ ⊆ frontier S.Ω :=
  sysDropSet_sub_frontier

theorem scale_pos (_ : SystemSupply S T K V_s s₀) {s : ℝ} (hs : s ∈ Set.Ioc 0 s₀)
    (Λ : _root_.List ℝ) :
    0 < scales n S.q T s Λ :=
  scales_pos hs.1 Λ

theorem scale_lt_one (sup : SystemSupply S T K V_s s₀) {s : ℝ} (hs : s ∈ Set.Ioc 0 s₀)
    (Λ : _root_.List ℝ) :
    scales n S.q T s Λ < 1 :=
  scales_lt_one sup.one_le_T hs.1.le (hs.2.trans_lt sup.s₀_lt_one) Λ

theorem scale_le_s (sup : SystemSupply S T K V_s s₀) {s : ℝ} (hs : s ∈ Set.Ioc 0 s₀)
    (Λ : _root_.List ℝ) :
    scales n S.q T s Λ ≤ s :=
  scales_le_self sup.one_le_T hs.1.le (hs.2.trans sup.s₀_lt_one.le) Λ

/-- Canonical generation-`0` multitype selector `Θ(p) ∈ Γ'_d(T)` for `p ∈ bΩ ∩ V_s` from `(SYS1)`
(`assembly` Step 1). -/
noncomputable def chooseSys0 (sup : SystemSupply S T K V_s s₀) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 s₀) {p : Cn n} (hp : p ∈ frontier S.Ω ∩ V_s) : _root_.List ℝ :=
  Classical.choose (sup.sys1 hs p hp)

theorem chooseSys0_mem_gammaPrimeTop (sup : SystemSupply S T K V_s s₀) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 s₀) {p : Cn n} (hp : p ∈ frontier S.Ω ∩ V_s) :
    sup.chooseSys0 hs hp ∈ gammaPrimeTop n S.q T :=
  (Classical.choose_spec (sup.sys1 hs p hp)).1

theorem chooseSys0_spec (sup : SystemSupply S T K V_s s₀) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 s₀) {p : Cn n} (hp : p ∈ frontier S.Ω ∩ V_s) :
    sup.Sys s 0 p (sup.chooseSys0 hs hp) :=
  (Classical.choose_spec (sup.sys1 hs p hp)).2

theorem chooseSys0_le_thetaFirst (sup : SystemSupply S T K V_s s₀) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 s₀) {p : Cn n} (hp : p ∈ frontier S.Ω ∩ V_s) :
    sup.chooseSys0 hs hp ≤ thetaFirst n S.q T :=
  le_thetaFirst_of_mem_gammaPrimeTop (sup.chooseSys0_mem_gammaPrimeTop hs hp)

/-- Extract a concrete `LWData` witness from `(SYS2)` via `Classical.choice`. -/
noncomputable def datum (sup : SystemSupply S T K V_s s₀) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 s₀) {γ : ℕ} (hγ : γ < sup.G) {a : Cn n} {Θ : _root_.List ℝ}
    (haΘ : sup.Sys s γ a Θ) :
    LWData S K a (scales n S.q T s (listPlus T Θ)) (sup.dropSet s γ Θ) :=
  Classical.choice (sup.sys2 hs hγ haΘ)

/-- If `z' ∈ P^s_γ(Θ)` and `z' ∈ V_s`, then `z' ∈ bΩ` and `z'` carries some `Θ' ∈ Γ'_d(T)` with
`Θ' < Θ` at generation `γ + 1` (`thm91Catlin` Step 2 and `assembly` Step 5). -/
theorem drop_in_V_s (sup : SystemSupply S T K V_s s₀) {s : ℝ} {γ : ℕ} {Θ : _root_.List ℝ}
    {z' : Cn n} (hz'P : z' ∈ sup.dropSet s γ Θ) (hz'V : z' ∈ V_s) :
    z' ∈ frontier S.Ω ∧
      ∃ Θ' ∈ gammaPrimeTop n S.q T, Θ' < Θ ∧ sup.Sys s (γ + 1) z' Θ' :=
  (mem_sysDropSet_iff_of_mem_V_s hz'V).mp hz'P

/-- Lowering the upper scale threshold `0 < s₀' ≤ s₀` preserves `SystemSupply`. -/
def shrink_s₀ (sup : SystemSupply S T K V_s s₀) {s₀' : ℝ}
    (hs₀'_pos : 0 < s₀') (hs₀'_le : s₀' ≤ s₀) :
    SystemSupply S T K V_s s₀' where
  two_le_T := sup.two_le_T
  isOpen_V_s := sup.isOpen_V_s
  V_s_sub_U₀ := sup.V_s_sub_U₀
  z₀_mem_V_s := sup.z₀_mem_V_s
  s₀_pos := hs₀'_pos
  s₀_lt_one := hs₀'_le.trans_lt sup.s₀_lt_one
  Sys := sup.Sys
  sys_mem := fun {_} hs {_} hγ {_ _} hpΘ => sup.sys_mem ⟨hs.1, hs.2.trans hs₀'_le⟩ hγ hpΘ
  sys1 := fun {_} hs p hp => sup.sys1 ⟨hs.1, hs.2.trans hs₀'_le⟩ p hp
  sys2 := fun {_} hs {_} hγ {_ _} haΘ => sup.sys2 ⟨hs.1, hs.2.trans hs₀'_le⟩ hγ haΘ

/-- Relaxing the constant class along `LWClass.Dominates K K'` preserves `SystemSupply`. -/
def mono_class (sup : SystemSupply S T K V_s s₀) {K' : LWClass}
    (hdom : LWClass.Dominates K K') :
    SystemSupply S T K' V_s s₀ where
  two_le_T := sup.two_le_T
  isOpen_V_s := sup.isOpen_V_s
  V_s_sub_U₀ := sup.V_s_sub_U₀
  z₀_mem_V_s := sup.z₀_mem_V_s
  s₀_pos := sup.s₀_pos
  s₀_lt_one := sup.s₀_lt_one
  Sys := sup.Sys
  sys_mem := sup.sys_mem
  sys1 := sup.sys1
  sys2 := fun {_} hs {_} hγ {_ _} haΘ =>
    let ⟨D⟩ := sup.sys2 hs hγ haΘ
    ⟨D.mono_class hdom⟩

/-- Restricting `V_s` to any smaller open neighbourhood `V' ⊆ V_s` of `z₀` preserves
`SystemSupply` (via the escape term `bΩ \ V'` in `sysDropSet` and `LWData.mono_P`). -/
def shrink_V_s (sup : SystemSupply S T K V_s s₀) {V' : Set (Cn n)}
    (hV'_open : IsOpen V') (hz₀ : S.z₀ ∈ V') (hsub : V' ⊆ V_s) :
    SystemSupply S T K V' s₀ where
  two_le_T := sup.two_le_T
  isOpen_V_s := hV'_open
  V_s_sub_U₀ := hsub.trans sup.V_s_sub_U₀
  z₀_mem_V_s := hz₀
  s₀_pos := sup.s₀_pos
  s₀_lt_one := sup.s₀_lt_one
  Sys := fun s γ p Θ => p ∈ V' ∧ sup.Sys s γ p Θ
  sys_mem := fun {_} hs {_} hγ {_ _} hpΘ =>
    let ⟨hpfV, hΘ⟩ := sup.sys_mem hs hγ hpΘ.2
    ⟨⟨hpfV.1, hpΘ.1⟩, hΘ⟩
  sys1 := fun {_} hs p hp =>
    let ⟨Θ, hΘ, hsys⟩ := sup.sys1 hs p ⟨hp.1, hsub hp.2⟩
    ⟨Θ, hΘ, hp.2, hsys⟩
  sys2 := by
    intro s hs γ hγ a Θ ⟨_, haΘ⟩
    obtain ⟨D⟩ := sup.sys2 hs hγ haΘ
    refine ⟨D.mono_P ?_ sysDropSet_sub_frontier⟩
    intro z' hz'
    by_cases hz'V' : z' ∈ V'
    · obtain ⟨hzf, Θ', hΘ', hlt, hsys'⟩ :=
        (mem_sysDropSet_iff_of_mem_V_s (hsub hz'V')).mp hz'
      exact Or.inl ⟨⟨hzf, hz'V'⟩, Θ', hΘ', hlt, hz'V', hsys'⟩
    · exact Or.inr ⟨sysDropSet_sub_frontier hz', hz'V'⟩

end SystemSupply

end Catlin.C87.W8
