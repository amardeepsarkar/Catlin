import Catlin.DF78.W3b.NullTangentFields
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.DF78

private def realSpanOn {N : ℕ} (U : Set (Cn N)) (S : Set (CVField N)) : Set (CVField N) :=
  {Z | ∃ (m : ℕ) (c : Fin m → ℝ) (B : Fin m → CVField N),
    (∀ i : Fin m, B i ∈ S) ∧
    ∀ z ∈ U, Z.hol z = (∑ i : Fin m, c i • B i).hol z ∧
      Z.bar z = (∑ i : Fin m, c i • B i).bar z}

private def cinftySpanOn {N : ℕ} (U : Set (Cn N)) (S : Set (CVField N)) : Set (CVField N) :=
  {Z | ∃ (m : ℕ) (f : Fin m → Cn N → ℝ) (B : Fin m → CVField N),
    (∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U) ∧
    (∀ i : Fin m, B i ∈ S) ∧
    ∀ z ∈ U, Z.hol z = (∑ i : Fin m, smulRealFn (f i) (B i)).hol z ∧
      Z.bar z = (∑ i : Fin m, smulRealFn (f i) (B i)).bar z}

private theorem sum_hol {N : ℕ} {ι : Type*} (s : Finset ι) (F : ι → CVField N) :
    (∑ i ∈ s, F i).hol = ∑ i ∈ s, (F i).hol := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_bar {N : ℕ} {ι : Type*} (s : Finset ι) (F : ι → CVField N) :
    (∑ i ∈ s, F i).bar = ∑ i ∈ s, (F i).bar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem smulRealFn_sum {N : ℕ} {ι : Type*} (f : Cn N → ℝ) (s : Finset ι)
    (F : ι → CVField N) :
    smulRealFn f (∑ i ∈ s, F i) = ∑ i ∈ s, smulRealFn f (F i) := by
  ext z k
  · simp [smulRealFn, sum_hol, Finset.sum_apply, Finset.smul_sum]
  · simp [smulRealFn, sum_bar, Finset.sum_apply, Finset.smul_sum]

private theorem cvfield_apply_eqOn {N : ℕ} {P Q : CVField N} {z : Cn N}
    (hh : P.hol z = Q.hol z) (hb : P.bar z = Q.bar z) (g : Cn N → ℂ) :
    P.apply g z = Q.apply g z := by
  simp [CVField.apply, VField.apply_def, VField.applyBar_def, hh, hb]

private theorem smoothOn_congr {N : ℕ} {U : Set (Cn N)} {P Q : CVField N}
    (hQ : Q.SmoothOn U) (heq : ∀ z ∈ U, P.hol z = Q.hol z ∧ P.bar z = Q.bar z) :
    P.SmoothOn U :=
  ⟨hQ.1.congr fun z hz => (heq z hz).1, hQ.2.congr fun z hz => (heq z hz).2⟩

private theorem isRealOn_congr {N : ℕ} {U : Set (Cn N)} {P Q : CVField N}
    (hQ : IsRealOn U Q) (heq : ∀ z ∈ U, P.hol z = Q.hol z ∧ P.bar z = Q.bar z) :
    IsRealOn U P :=
  fun z hz => by rw [(heq z hz).2, hQ z hz, (heq z hz).1]

private theorem smoothOn_zero {N : ℕ} (U : Set (Cn N)) : (0 : CVField N).SmoothOn U :=
  ⟨contDiffOn_const, contDiffOn_const⟩

private theorem isRealOn_zero {N : ℕ} (U : Set (Cn N)) : IsRealOn U (0 : CVField N) :=
  fun _ _ => rfl

private theorem smoothOn_add {N : ℕ} {U : Set (Cn N)} {X Y : CVField N}
    (hX : X.SmoothOn U) (hY : Y.SmoothOn U) : (X + Y).SmoothOn U :=
  ⟨hX.1.add hY.1, hX.2.add hY.2⟩

private theorem isRealOn_add {N : ℕ} {U : Set (Cn N)} {X Y : CVField N}
    (hX : IsRealOn U X) (hY : IsRealOn U Y) : IsRealOn U (X + Y) :=
  fun z hz => by simp [hX z hz, hY z hz]

private theorem isRealOn_sub {N : ℕ} {U : Set (Cn N)} {X Y : CVField N}
    (hX : IsRealOn U X) (hY : IsRealOn U Y) : IsRealOn U (X - Y) :=
  fun z hz => by simp [hX z hz, hY z hz]

private theorem smoothOn_smul {N : ℕ} {U : Set (Cn N)} (c : ℝ) {X : CVField N}
    (hX : X.SmoothOn U) : (c • X).SmoothOn U :=
  ⟨contDiffOn_const.smul hX.1, contDiffOn_const.smul hX.2⟩

private theorem isRealOn_smul {N : ℕ} {U : Set (Cn N)} (c : ℝ) {X : CVField N}
    (hX : IsRealOn U X) : IsRealOn U (c • X) :=
  fun z hz => by simp [hX z hz]

private theorem smoothOn_smulRealFn {N : ℕ} {U : Set (Cn N)} {f : Cn N → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {X : CVField N} (hX : X.SmoothOn U) :
    (smulRealFn f X).SmoothOn U :=
  ⟨hf.smul hX.1, hf.smul hX.2⟩

private theorem isRealOn_smulRealFn {N : ℕ} {U : Set (Cn N)} (f : Cn N → ℝ) {X : CVField N}
    (hX : IsRealOn U X) : IsRealOn U (smulRealFn f X) :=
  fun z hz => by simp [smulRealFn, hX z hz]

private theorem smoothOn_sum {N : ℕ} {U : Set (Cn N)} {ι : Type*} (s : Finset ι)
    {F : ι → CVField N} (hF : ∀ i ∈ s, (F i).SmoothOn U) :
    (∑ i ∈ s, F i).SmoothOn U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smoothOn_zero U
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact smoothOn_add (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem isRealOn_sum {N : ℕ} {U : Set (Cn N)} {ι : Type*} (s : Finset ι)
    {F : ι → CVField N} (hF : ∀ i ∈ s, IsRealOn U (F i)) :
    IsRealOn U (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRealOn_zero U
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isRealOn_add (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem bracket_smoothOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {X Y : CVField N} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    (X.bracket Y).SmoothOn U := by
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  refine ⟨(VField.contDiffOn_iff_coeff _ U).mpr fun k => ?_,
    (VField.contDiffOn_iff_coeff _ U).mpr fun k => ?_⟩
  · exact (hX.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.hol U).mp hY.1 k)).sub
      (hY.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 k))
  · exact (hXc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.bar U).mp hY.2 k)).sub
      (hYc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.bar U).mp hX.2 k))

private theorem iteratedBrackets_smoothOn_real {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {G : Set (CVField N)} (hG : ∀ X ∈ G, X.SmoothOn U ∧ IsRealOn U X) :
    ∀ B ∈ iteratedBrackets G, B.SmoothOn U ∧ IsRealOn U B := by
  refine iteratedBrackets_ind hG ?_
  intro X hX B _ ⟨hBs, hBr⟩
  exact ⟨bracket_smoothOn hU (hG X hX).1 hBs, IsRealOn.bracket hU (hG X hX).2 hBr⟩

private theorem realSpanOn_congr {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    {P Q : CVField N} (hQ : Q ∈ realSpanOn U S)
    (heq : ∀ z ∈ U, P.hol z = Q.hol z ∧ P.bar z = Q.bar z) :
    P ∈ realSpanOn U S := by
  rcases hQ with ⟨m, c, B, hB, hZ⟩
  refine ⟨m, c, B, hB, fun z hz => ?_⟩
  exact ⟨(heq z hz).1.trans (hZ z hz).1, (heq z hz).2.trans (hZ z hz).2⟩

private theorem realSpanOn_add {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    {X Y : CVField N} (hX : X ∈ realSpanOn U S) (hY : Y ∈ realSpanOn U S) :
    X + Y ∈ realSpanOn U S := by
  rcases hX with ⟨m, c₁, B₁, hB₁, hXeq⟩
  rcases hY with ⟨n, c₂, B₂, hB₂, hYeq⟩
  refine ⟨m + n, Fin.append c₁ c₂, Fin.append B₁ B₂, ?_, fun z hz => ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using hB₁ j
    · simpa [Fin.append_right] using hB₂ j
  · have hhol : (∑ i : Fin (m + n), Fin.append c₁ c₂ i • Fin.append B₁ B₂ i).hol =
        (∑ i : Fin m, c₁ i • B₁ i).hol + (∑ j : Fin n, c₂ j • B₂ j).hol := by
      rw [← add_hol]
      congr 1
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
    have hbar : (∑ i : Fin (m + n), Fin.append c₁ c₂ i • Fin.append B₁ B₂ i).bar =
        (∑ i : Fin m, c₁ i • B₁ i).bar + (∑ j : Fin n, c₂ j • B₂ j).bar := by
      rw [← add_bar]
      congr 1
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
    constructor
    · simp only [add_hol, Pi.add_apply, (hXeq z hz).1, (hYeq z hz).1, hhol]
    · simp only [add_bar, Pi.add_apply, (hXeq z hz).2, (hYeq z hz).2, hbar]

private theorem realSpanOn_smul {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    (r : ℝ) {X : CVField N} (hX : X ∈ realSpanOn U S) :
    r • X ∈ realSpanOn U S := by
  rcases hX with ⟨m, c, B, hB, hXeq⟩
  refine ⟨m, fun i => r * c i, B, hB, fun z hz => ?_⟩
  have hsum : (∑ i : Fin m, (r * c i) • B i) = r • ∑ i : Fin m, c i • B i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul]
  rw [hsum]
  simp [smul_hol, smul_bar, (hXeq z hz).1, (hXeq z hz).2]

private theorem realSpanOn_sub {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    {X Y : CVField N} (hX : X ∈ realSpanOn U S) (hY : Y ∈ realSpanOn U S) :
    X - Y ∈ realSpanOn U S := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Y]
  exact realSpanOn_add hX (realSpanOn_smul (-1) hY)

private theorem realSpanOn_smoothOn_real {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    (hS : ∀ B ∈ S, B.SmoothOn U ∧ IsRealOn U B)
    {Z : CVField N} (hZ : Z ∈ realSpanOn U S) :
    Z.SmoothOn U ∧ IsRealOn U Z := by
  rcases hZ with ⟨m, c, B, hB, hZeq⟩
  have hsum_sm : (∑ i : Fin m, c i • B i).SmoothOn U :=
    smoothOn_sum Finset.univ fun i _ => smoothOn_smul (c i) (hS (B i) (hB i)).1
  have hsum_real : IsRealOn U (∑ i : Fin m, c i • B i) :=
    isRealOn_sum Finset.univ fun i _ => isRealOn_smul (c i) (hS (B i) (hB i)).2
  exact ⟨smoothOn_congr hsum_sm hZeq, isRealOn_congr hsum_real hZeq⟩

private theorem realSpanOn_subset_cinftySpanOn {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    {Z : CVField N} (hZ : Z ∈ realSpanOn U S) :
    Z ∈ cinftySpanOn U S := by
  rcases hZ with ⟨m, c, B, hB, hZeq⟩
  refine ⟨m, fun i _ => c i, B, fun _ => contDiffOn_const, hB, fun z hz => ?_⟩
  have hsum : (∑ i : Fin m, smulRealFn (fun _ => c i) (B i)) = ∑ i : Fin m, c i • B i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ext w k <;> rfl
  rw [hsum]
  exact hZeq z hz

private theorem cinftySpanOn_congr {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    {P Q : CVField N} (hQ : Q ∈ cinftySpanOn U S)
    (heq : ∀ z ∈ U, P.hol z = Q.hol z ∧ P.bar z = Q.bar z) :
    P ∈ cinftySpanOn U S := by
  rcases hQ with ⟨m, f, B, hf, hB, hZ⟩
  refine ⟨m, f, B, hf, hB, fun z hz => ?_⟩
  exact ⟨(heq z hz).1.trans (hZ z hz).1, (heq z hz).2.trans (hZ z hz).2⟩

private theorem cinftySpanOn_zero {N : ℕ} (U : Set (Cn N)) (S : Set (CVField N)) :
    (0 : CVField N) ∈ cinftySpanOn U S :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ => by simp⟩

private theorem cinftySpanOn_add {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    {X Y : CVField N} (hX : X ∈ cinftySpanOn U S) (hY : Y ∈ cinftySpanOn U S) :
    X + Y ∈ cinftySpanOn U S := by
  rcases hX with ⟨m, f₁, B₁, hf₁, hB₁, hXeq⟩
  rcases hY with ⟨n, f₂, B₂, hf₂, hB₂, hYeq⟩
  refine ⟨m + n, Fin.append f₁ f₂, Fin.append B₁ B₂, ?_, ?_, fun z hz => ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using hf₁ j
    · simpa [Fin.append_right] using hf₂ j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using hB₁ j
    · simpa [Fin.append_right] using hB₂ j
  · have hhol :
        (∑ i : Fin (m + n), smulRealFn (Fin.append f₁ f₂ i) (Fin.append B₁ B₂ i)).hol =
          (∑ i : Fin m, smulRealFn (f₁ i) (B₁ i)).hol +
            (∑ j : Fin n, smulRealFn (f₂ j) (B₂ j)).hol := by
      rw [← add_hol]
      congr 1
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
    have hbar :
        (∑ i : Fin (m + n), smulRealFn (Fin.append f₁ f₂ i) (Fin.append B₁ B₂ i)).bar =
          (∑ i : Fin m, smulRealFn (f₁ i) (B₁ i)).bar +
            (∑ j : Fin n, smulRealFn (f₂ j) (B₂ j)).bar := by
      rw [← add_bar]
      congr 1
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
    constructor
    · simp only [add_hol, Pi.add_apply, (hXeq z hz).1, (hYeq z hz).1, hhol]
    · simp only [add_bar, Pi.add_apply, (hXeq z hz).2, (hYeq z hz).2, hbar]

private theorem cinftySpanOn_smulRealFn {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    {g : Cn N → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    {X : CVField N} (hX : X ∈ cinftySpanOn U S) :
    smulRealFn g X ∈ cinftySpanOn U S := by
  rcases hX with ⟨m, f, B, hf, hB, hXeq⟩
  refine ⟨m, fun i z => g z * f i z, B, fun i => hg.mul (hf i), hB, fun z hz => ?_⟩
  have hsum :
      (∑ i : Fin m, smulRealFn (fun w => g w * f i w) (B i)) =
        smulRealFn g (∑ i : Fin m, smulRealFn (f i) (B i)) := by
    rw [smulRealFn_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext w k <;> simp [smulRealFn, mul_smul]
  rw [hsum]
  simp [smulRealFn, (hXeq z hz).1, (hXeq z hz).2]

private theorem cinftySpanOn_sub {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    {X Y : CVField N} (hX : X ∈ cinftySpanOn U S) (hY : Y ∈ cinftySpanOn U S) :
    X - Y ∈ cinftySpanOn U S := by
  have hneg : smulRealFn (fun _ => (-1 : ℝ)) Y ∈ cinftySpanOn U S :=
    cinftySpanOn_smulRealFn contDiffOn_const hY
  have hadd : X + smulRealFn (fun _ => (-1 : ℝ)) Y ∈ cinftySpanOn U S :=
    cinftySpanOn_add hX hneg
  refine cinftySpanOn_congr hadd fun z _ => ?_
  simp [smulRealFn, sub_eq_add_neg]

private theorem cinftySpanOn_sum {N : ℕ} {U : Set (Cn N)} {S : Set (CVField N)}
    {ι : Type*} (s : Finset ι) {F : ι → CVField N} (hF : ∀ i ∈ s, F i ∈ cinftySpanOn U S) :
    (∑ i ∈ s, F i) ∈ cinftySpanOn U S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cinftySpanOn_zero U S
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact cinftySpanOn_add (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem bracket_congr_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {P₁ P₂ Q₁ Q₂ : CVField N}
    (hP : ∀ z ∈ U, P₁.hol z = P₂.hol z ∧ P₁.bar z = P₂.bar z)
    (hQ : ∀ z ∈ U, Q₁.hol z = Q₂.hol z ∧ Q₁.bar z = Q₂.bar z) :
    ∀ z ∈ U, (P₁.bracket Q₁).hol z = (P₂.bracket Q₂).hol z ∧
      (P₁.bracket Q₁).bar z = (P₂.bracket Q₂).bar z := by
  intro z hz
  have hP_ev : ∀ k : Fin N, P₁.hol.coeff k =ᶠ[nhds z] P₂.hol.coeff k := fun k => by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg (fun v : Cn N => v k) (hP w hw).1
  have hQ_ev : ∀ k : Fin N, Q₁.hol.coeff k =ᶠ[nhds z] Q₂.hol.coeff k := fun k => by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg (fun v : Cn N => v k) (hQ w hw).1
  have hP_ev_bar : ∀ k : Fin N, P₁.bar.coeff k =ᶠ[nhds z] P₂.bar.coeff k := fun k => by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg (fun v : Cn N => v k) (hP w hw).2
  have hQ_ev_bar : ∀ k : Fin N, Q₁.bar.coeff k =ᶠ[nhds z] Q₂.bar.coeff k := fun k => by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg (fun v : Cn N => v k) (hQ w hw).2
  constructor
  · apply Cn.ext
    intro k
    simp only [CVField.bracket, VField.ofCoeff_apply]
    rw [cvfield_apply_eqOn (hP z hz).1 (hP z hz).2,
      CVField.apply_congr_of_eventuallyEq P₂ (hQ_ev k),
      cvfield_apply_eqOn (hQ z hz).1 (hQ z hz).2,
      CVField.apply_congr_of_eventuallyEq Q₂ (hP_ev k)]
  · apply Cn.ext
    intro k
    simp only [CVField.bracket, VField.ofCoeff_apply]
    rw [@cvfield_apply_eqOn N P₁.conjugate P₂.conjugate z (hP z hz).2 (hP z hz).1,
      CVField.apply_congr_of_eventuallyEq P₂.conjugate (hQ_ev_bar k),
      @cvfield_apply_eqOn N Q₁.conjugate Q₂.conjugate z (hQ z hz).2 (hQ z hz).1,
      CVField.apply_congr_of_eventuallyEq Q₂.conjugate (hP_ev_bar k)]

private theorem bracket_antisymm {N : ℕ} (X Y : CVField N) :
    X.bracket Y = -(Y.bracket X) := by
  ext z k
  · simp [CVField.bracket, neg_sub]
  · simp [CVField.bracket, neg_sub]

private theorem bracket_zero_left {N : ℕ} (Y : CVField N) :
    (0 : CVField N).bracket Y = 0 := by
  ext z k
  · have hz : (0 : CVField N).apply (Y.hol.coeff k) z = 0 := by
      simp [CVField.apply, VField.apply_def, VField.applyBar_def]
    have h0 : Y.apply (VField.coeff 0 k) z = 0 :=
      Y.apply_const 0 z
    simp [CVField.bracket, hz, h0]
  · have hz : (0 : CVField N).conjugate.apply (Y.bar.coeff k) z = 0 := by
      simp [CVField.apply, CVField.conjugate, VField.apply_def, VField.applyBar_def]
    have h0 : Y.conjugate.apply (VField.coeff 0 k) z = 0 :=
      Y.conjugate.apply_const 0 z
    simp [CVField.bracket, hz, h0]

private theorem bracket_zero_right {N : ℕ} (X : CVField N) :
    X.bracket (0 : CVField N) = 0 := by
  rw [bracket_antisymm, bracket_zero_left, neg_zero]

private theorem bracket_smul_left {N : ℕ} (c : ℝ) (X Y : CVField N) :
    (c • X).bracket Y = c • (X.bracket Y) := by
  have hhol : ∀ k : Fin N, (c • X.hol).coeff k = fun w => (c : ℂ) * X.hol.coeff k w := fun k =>
    funext fun w => by simp [VField.coeff, Complex.real_smul]
  have hbar : ∀ k : Fin N, (c • X.bar).coeff k = fun w => (c : ℂ) * X.bar.coeff k w := fun k =>
    funext fun w => by simp [VField.coeff, Complex.real_smul]
  have happ : ∀ (Z : CVField N) (g : Cn N → ℂ) (z : Cn N),
      (c • Z).apply g z = (c : ℂ) * Z.apply g z := fun Z g z => by
    simp only [CVField.apply, smul_hol, smul_bar, VField.apply_def, VField.applyBar_def,
      Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
  ext z k
  · simp only [CVField.bracket, VField.ofCoeff_apply, smul_hol, Pi.smul_apply, PiLp.smul_apply,
      Complex.real_smul]
    rw [happ X, hhol, Y.apply_const_mul]
    ring
  · simp only [CVField.bracket, VField.ofCoeff_apply, smul_bar, Pi.smul_apply, PiLp.smul_apply,
      Complex.real_smul]
    have hconj : (c • X).conjugate = c • X.conjugate := by ext w j <;> rfl
    rw [hconj, happ X.conjugate, hbar, Y.conjugate.apply_const_mul]
    ring

private theorem bracket_smul_right {N : ℕ} (c : ℝ) (X Y : CVField N) :
    X.bracket (c • Y) = c • (X.bracket Y) := by
  rw [bracket_antisymm, bracket_smul_left, ← smul_neg, ← bracket_antisymm]

private theorem bracket_add_left_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {X₁ X₂ : CVField N} (hX₁ : X₁.SmoothOn U) (hX₂ : X₂.SmoothOn U)
    (Y : CVField N) {z : Cn N} (hz : z ∈ U) :
    ((X₁ + X₂).bracket Y).hol z = (X₁.bracket Y + X₂.bracket Y).hol z ∧
      ((X₁ + X₂).bracket Y).bar z = (X₁.bracket Y + X₂.bracket Y).bar z := by
  have happ : ∀ (A B : CVField N) (g : Cn N → ℂ),
      (A + B).apply g z = A.apply g z + B.apply g z := fun A B g => by
    simp only [CVField.apply, add_hol, add_bar, VField.apply_def, VField.applyBar_def,
      Pi.add_apply, PiLp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring
  have hdiff_hol : ∀ {Z : CVField N}, Z.SmoothOn U → ∀ k : Fin N,
      DifferentiableAt ℝ (Z.hol.coeff k) z := fun {Z} hZ k =>
    (((VField.contDiffOn_iff_coeff Z.hol U).mp hZ.1 k).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hdiff_bar : ∀ {Z : CVField N}, Z.SmoothOn U → ∀ k : Fin N,
      DifferentiableAt ℝ (Z.bar.coeff k) z := fun {Z} hZ k =>
    (((VField.contDiffOn_iff_coeff Z.bar U).mp hZ.2 k).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  constructor
  · apply Cn.ext
    intro k
    have hhol : (X₁.hol + X₂.hol).coeff k = X₁.hol.coeff k + X₂.hol.coeff k := rfl
    simp only [CVField.bracket, VField.ofCoeff_apply, add_hol, Pi.add_apply, PiLp.add_apply]
    rw [happ X₁ X₂, hhol, Y.apply_add (hdiff_hol hX₁ k) (hdiff_hol hX₂ k)]
    ring
  · apply Cn.ext
    intro k
    have hbar : (X₁.bar + X₂.bar).coeff k = X₁.bar.coeff k + X₂.bar.coeff k := rfl
    have hconj : (X₁ + X₂).conjugate = X₁.conjugate + X₂.conjugate := rfl
    simp only [CVField.bracket, VField.ofCoeff_apply, add_bar, Pi.add_apply, PiLp.add_apply]
    rw [hconj, happ X₁.conjugate X₂.conjugate, hbar,
      Y.conjugate.apply_add (hdiff_bar hX₁ k) (hdiff_bar hX₂ k)]
    ring

private theorem bracket_add_right_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    (X : CVField N) {Y₁ Y₂ : CVField N} (hY₁ : Y₁.SmoothOn U) (hY₂ : Y₂.SmoothOn U)
    {z : Cn N} (hz : z ∈ U) :
    (X.bracket (Y₁ + Y₂)).hol z = (X.bracket Y₁ + X.bracket Y₂).hol z ∧
      (X.bracket (Y₁ + Y₂)).bar z = (X.bracket Y₁ + X.bracket Y₂).bar z := by
  have h := bracket_add_left_on hU hY₁ hY₂ X hz
  constructor
  · rw [bracket_antisymm X (Y₁ + Y₂), neg_hol, Pi.neg_apply, h.1]
    simp [bracket_antisymm X Y₁, bracket_antisymm X Y₂]
    abel
  · rw [bracket_antisymm X (Y₁ + Y₂), neg_bar, Pi.neg_apply, h.2]
    simp [bracket_antisymm X Y₁, bracket_antisymm X Y₂]
    abel

private theorem bracket_sum_left_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {ι : Type*} (s : Finset ι) {F : ι → CVField N}
    (hF : ∀ i ∈ s, (F i).SmoothOn U) (Y : CVField N) {z : Cn N} (hz : z ∈ U) :
    ((∑ i ∈ s, F i).bracket Y).hol z = (∑ i ∈ s, (F i).bracket Y).hol z ∧
      ((∑ i ∈ s, F i).bracket Y).bar z = (∑ i ∈ s, (F i).bracket Y).bar z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket_zero_left]
  | insert a s ha ih =>
      have ha_sm : (F a).SmoothOn U := hF a (Finset.mem_insert_self a s)
      have hs_sm : (∑ i ∈ s, F i).SmoothOn U :=
        smoothOn_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hih := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hadd := bracket_add_left_on hU ha_sm hs_sm Y hz
      simp only [Finset.sum_insert ha, add_hol, add_bar, Pi.add_apply] at hadd ⊢
      exact ⟨hadd.1.trans (congrArg (fun v => ((F a).bracket Y).hol z + v) hih.1),
        hadd.2.trans (congrArg (fun v => ((F a).bracket Y).bar z + v) hih.2)⟩

private theorem bracket_sum_right_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    (X : CVField N) {ι : Type*} (s : Finset ι) {F : ι → CVField N}
    (hF : ∀ i ∈ s, (F i).SmoothOn U) {z : Cn N} (hz : z ∈ U) :
    (X.bracket (∑ i ∈ s, F i)).hol z = (∑ i ∈ s, X.bracket (F i)).hol z ∧
      (X.bracket (∑ i ∈ s, F i)).bar z = (∑ i ∈ s, X.bracket (F i)).bar z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket_zero_right]
  | insert a s ha ih =>
      have ha_sm : (F a).SmoothOn U := hF a (Finset.mem_insert_self a s)
      have hs_sm : (∑ i ∈ s, F i).SmoothOn U :=
        smoothOn_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hih := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hadd := bracket_add_right_on hU X ha_sm hs_sm hz
      simp only [Finset.sum_insert ha, add_hol, add_bar, Pi.add_apply] at hadd ⊢
      exact ⟨hadd.1.trans (congrArg (fun v => (X.bracket (F a)).hol z + v) hih.1),
        hadd.2.trans (congrArg (fun v => (X.bracket (F a)).bar z + v) hih.2)⟩

private theorem smulRealFn_bracket_smulRealFn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {f g : Cn N → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {P Q : CVField N} (hPs : P.SmoothOn U) (hPr : IsRealOn U P)
    (hQs : Q.SmoothOn U) (hQr : IsRealOn U Q) :
    let fg : Cn N → ℝ := fun z => f z * g z
    let fPg : Cn N → ℝ := fun z => f z * fderiv ℝ g z (P.hol z)
    let gQf : Cn N → ℝ := fun z => g z * fderiv ℝ f z (Q.hol z)
    ContDiffOn ℝ ∞ fg U ∧ ContDiffOn ℝ ∞ fPg U ∧ ContDiffOn ℝ ∞ gQf U ∧
    ∀ z ∈ U,
      ((smulRealFn f P).bracket (smulRealFn g Q)).hol z =
        (smulRealFn fg (P.bracket Q) + smulRealFn fPg Q - smulRealFn gQf P).hol z ∧
      ((smulRealFn f P).bracket (smulRealFn g Q)).bar z =
        (smulRealFn fg (P.bracket Q) + smulRealFn fPg Q - smulRealFn gQf P).bar z := by
  intro fg fPg gQf
  have hfg : ContDiffOn ℝ ∞ fg U := hf.mul hg
  have hfPg : ContDiffOn ℝ ∞ fPg U :=
    hf.mul ((hg.fderiv_of_isOpen hU le_rfl).clm_apply hPs.1)
  have hgQf : ContDiffOn ℝ ∞ gQf U :=
    hg.mul ((hf.fderiv_of_isOpen hU le_rfl).clm_apply hQs.1)
  refine ⟨hfg, hfPg, hgQf, fun z hz => ?_⟩
  have hhol :
      ((smulRealFn f P).bracket (smulRealFn g Q)).hol z =
        (smulRealFn fg (P.bracket Q) + smulRealFn fPg Q - smulRealFn gQf P).hol z := by
    apply Cn.ext
    intro k
    have hg_diff : DifferentiableAt ℝ (cplx g) z :=
      (hg.cplx.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hf_diff : DifferentiableAt ℝ (cplx f) z :=
      (hf.cplx.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hQk_diff : DifferentiableAt ℝ (Q.hol.coeff k) z :=
      (((VField.contDiffOn_iff_coeff Q.hol U).mp hQs.1 k).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by simp)
    have hPk_diff : DifferentiableAt ℝ (P.hol.coeff k) z :=
      (((VField.contDiffOn_iff_coeff P.hol U).mp hPs.1 k).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by simp)
    have hgQ_coeff : (smulRealFn g Q).hol.coeff k = cplx g * Q.hol.coeff k := by
      funext w
      simp [VField.coeff, smulRealFn, Complex.real_smul]
    have hfP_coeff : (smulRealFn f P).hol.coeff k = cplx f * P.hol.coeff k := by
      funext w
      simp [VField.coeff, smulRealFn, Complex.real_smul]
    simp only [CVField.bracket, VField.ofCoeff_apply, sub_hol, add_hol, smulRealFn_hol,
      Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      Complex.real_smul]
    rw [smulRealFn_apply, smulRealFn_apply, hgQ_coeff, hfP_coeff,
      P.apply_mul hg_diff hQk_diff, Q.apply_mul hf_diff hPk_diff,
      hPr.apply_cplx hz g, hQr.apply_cplx hz f]
    simp only [fg, fPg, gQf, cplx_apply, VField.coeff_apply]
    push_cast
    ring
  have hL_real : IsRealOn U ((smulRealFn f P).bracket (smulRealFn g Q)) :=
    IsRealOn.bracket hU (isRealOn_smulRealFn f hPr) (isRealOn_smulRealFn g hQr)
  have hR_real : IsRealOn U (smulRealFn fg (P.bracket Q) + smulRealFn fPg Q - smulRealFn gQf P) :=
    isRealOn_sub
      (isRealOn_add (isRealOn_smulRealFn fg (IsRealOn.bracket hU hPr hQr))
        (isRealOn_smulRealFn fPg hQr))
      (isRealOn_smulRealFn gQf hPr)
  exact ⟨hhol, by rw [hL_real z hz, hR_real z hz, hhol]⟩

private theorem bracket_right_apply_expand {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {A B C : CVField N} (hA : A.SmoothOn U) (hB : B.SmoothOn U) (hC : C.SmoothOn U)
    {f : Cn N → ℂ} (hf : ContDiffOn ℝ ∞ f U) {z : Cn N} (hz : z ∈ U) :
    (A.bracket (B.bracket C)).apply f z =
      A.apply (B.apply (C.apply f)) z - A.apply (C.apply (B.apply f)) z -
        (B.apply (C.apply (A.apply f)) z - C.apply (B.apply (A.apply f)) z) := by
  have hBC : (B.bracket C).SmoothOn U := bracket_smoothOn hU hB hC
  have hCf : ContDiffOn ℝ ∞ (C.apply f) U := hC.apply_contDiffOn hU hf
  have hBf : ContDiffOn ℝ ∞ (B.apply f) U := hB.apply_contDiffOn hU hf
  have hBCf : ContDiffOn ℝ ∞ (B.apply (C.apply f)) U := hB.apply_contDiffOn hU hCf
  have hCBf : ContDiffOn ℝ ∞ (C.apply (B.apply f)) U := hC.apply_contDiffOn hU hBf
  have hBCf_diff : DifferentiableAt ℝ (B.apply (C.apply f)) z :=
    (hBCf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hCBf_diff : DifferentiableAt ℝ (C.apply (B.apply f)) z :=
    (hCBf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hev : (B.bracket C).apply f =ᶠ[nhds z]
      (B.apply (C.apply f) - C.apply (B.apply f)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hB.bracket_apply hC hf hU hw
  rw [hA.bracket_apply hBC hf hU hz,
    CVField.apply_congr_of_eventuallyEq A hev,
    A.apply_sub hBCf_diff hCBf_diff,
    hB.bracket_apply hC (hA.apply_contDiffOn hU hf) hU hz]

private theorem jacobi_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {X Y Z : CVField N} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) (hZ : Z.SmoothOn U)
    {z : Cn N} (hz : z ∈ U) :
    ((X.bracket Y).bracket Z).hol z =
      (X.bracket (Y.bracket Z) - Y.bracket (X.bracket Z)).hol z ∧
    ((X.bracket Y).bracket Z).bar z =
      (X.bracket (Y.bracket Z) - Y.bracket (X.bracket Z)).bar z := by
  have hjac_hol : ∀ {A B C : CVField N}, A.SmoothOn U → B.SmoothOn U → C.SmoothOn U →
      ((A.bracket B).bracket C).hol z =
        (A.bracket (B.bracket C) - B.bracket (A.bracket C)).hol z := by
    intro A B C hA hB hC
    apply Cn.ext
    intro k
    let coordk : Cn N → ℂ := fun w => w k
    have hcoordk : ContDiffOn ℝ ∞ coordk U :=
      ((EuclideanSpace.proj k : Cn N →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
    have h1 := bracket_right_apply_expand hU hA hB hC hcoordk hz
    have h2 := bracket_right_apply_expand hU hB hC hA hcoordk hz
    have h3 := bracket_right_apply_expand hU hC hA hB hcoordk hz
    have hsum :
        (A.bracket (B.bracket C)).apply coordk z +
          (B.bracket (C.bracket A)).apply coordk z +
          (C.bracket (A.bracket B)).apply coordk z = 0 := by
      rw [h1, h2, h3]
      ring
    have heq1 : ((A.bracket B).bracket C).hol z k =
        -((C.bracket (A.bracket B)).apply coordk z) := by
      rw [bracket_antisymm (A.bracket B) C, neg_hol, Pi.neg_apply, PiLp.neg_apply,
        ← apply_coord_eq_hol (C.bracket (A.bracket B)) k z]
    have heq2 : (A.bracket (B.bracket C)).hol z k =
        (A.bracket (B.bracket C)).apply coordk z :=
      (apply_coord_eq_hol _ k z).symm
    have heq3 : (B.bracket (A.bracket C)).hol z k =
        -((B.bracket (C.bracket A)).apply coordk z) := by
      rw [bracket_antisymm A C, ← neg_one_smul ℝ (C.bracket A), bracket_smul_right (-1),
        neg_one_smul, neg_hol, Pi.neg_apply, PiLp.neg_apply]
      exact congrArg Neg.neg (apply_coord_eq_hol (B.bracket (C.bracket A)) k z).symm
    simp only [sub_hol, Pi.sub_apply, PiLp.sub_apply]
    rw [heq1, heq2, heq3]
    linear_combination -hsum
  refine ⟨hjac_hol hX hY hZ, ?_⟩
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  have hZc : Z.conjugate.SmoothOn U := ⟨hZ.2, hZ.1⟩
  have hbar := hjac_hol hXc hYc hZc
  rw [← Catlin.C84.conjugate_bracket, ← Catlin.C84.conjugate_bracket,
    ← Catlin.C84.conjugate_bracket, ← Catlin.C84.conjugate_bracket,
    ← Catlin.C84.conjugate_bracket, ← Catlin.C84.conjugate_bracket] at hbar
  rw [sub_bar, Pi.sub_apply]
  exact hbar

/-- [df78:aux:W3-right-normed] Closure under Lie brackets of the C^∞(U)-module spanned by right-normed iterated brackets of smooth real vector fields. -/
theorem rightNormedClosed {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {G : Set (CVField N)} (hG : ∀ X ∈ G, X.SmoothOn U ∧ IsRealOn U X) :
    let hMod : Set (CVField N) :=
      {Z | ∃ (m : ℕ) (f : Fin m → Cn N → ℝ) (B : Fin m → CVField N),
        (∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U) ∧
        (∀ i : Fin m, B i ∈ iteratedBrackets G) ∧
        ∀ z ∈ U, Z.hol z = (∑ i : Fin m, smulRealFn (f i) (B i)).hol z ∧
          Z.bar z = (∑ i : Fin m, smulRealFn (f i) (B i)).bar z}
    ∀ P ∈ hMod, ∀ Q ∈ hMod, P.bracket Q ∈ hMod := by
  intro hMod
  let h0 : Set (CVField N) := realSpanOn U (iteratedBrackets G)
  have hB_good : ∀ B ∈ iteratedBrackets G, B.SmoothOn U ∧ IsRealOn U B :=
    iteratedBrackets_smoothOn_real hU hG
  have h0_good : ∀ Q ∈ h0, Q.SmoothOn U ∧ IsRealOn U Q :=
    fun _ hQ => realSpanOn_smoothOn_real hB_good hQ
  have step1 :
      (∀ P ∈ iteratedBrackets G, ∀ Q ∈ h0, P.bracket Q ∈ h0) →
        ∀ P ∈ hMod, ∀ Q ∈ hMod, P.bracket Q ∈ hMod := by
    intro hclosed P hP Q hQ
    change P ∈ cinftySpanOn U (iteratedBrackets G) at hP
    change Q ∈ cinftySpanOn U (iteratedBrackets G) at hQ
    change P.bracket Q ∈ cinftySpanOn U (iteratedBrackets G)
    rcases hP with ⟨m, f, B, hf, hB, hPeq⟩
    rcases hQ with ⟨k, g, C, hg, hC, hQeq⟩
    let Psum : CVField N := ∑ i : Fin m, smulRealFn (f i) (B i)
    let Qsum : CVField N := ∑ j : Fin k, smulRealFn (g j) (C j)
    have hP_sm : ∀ i : Fin m, (smulRealFn (f i) (B i)).SmoothOn U := fun i =>
      smoothOn_smulRealFn (hf i) (hB_good (B i) (hB i)).1
    have hQ_sm : ∀ j : Fin k, (smulRealFn (g j) (C j)).SmoothOn U := fun j =>
      smoothOn_smulRealFn (hg j) (hB_good (C j) (hC j)).1
    have hpair : ∀ (i : Fin m) (j : Fin k),
        (smulRealFn (f i) (B i)).bracket (smulRealFn (g j) (C j)) ∈
          cinftySpanOn U (iteratedBrackets G) := by
      intro i j
      obtain ⟨hBs, hBr⟩ := hB_good (B i) (hB i)
      obtain ⟨hCs, hCr⟩ := hB_good (C j) (hC j)
      obtain ⟨hfg, hfPg, hgQf, hleib⟩ :=
        smulRealFn_bracket_smulRealFn hU (hf i) (hg j) hBs hBr hCs hCr
      have hBC_h0 : (B i).bracket (C j) ∈ h0 :=
        hclosed (B i) (hB i) (C j) (⟨1, fun _ => 1, fun _ => C j, fun _ => hC j,
          fun z _ => by simp⟩)
      have hBC_mod : (B i).bracket (C j) ∈ cinftySpanOn U (iteratedBrackets G) :=
        realSpanOn_subset_cinftySpanOn hBC_h0
      have hB_mod : B i ∈ cinftySpanOn U (iteratedBrackets G) :=
        realSpanOn_subset_cinftySpanOn
          ⟨1, fun _ => 1, fun _ => B i, fun _ => hB i, fun z _ => by simp⟩
      have hC_mod : C j ∈ cinftySpanOn U (iteratedBrackets G) :=
        realSpanOn_subset_cinftySpanOn
          ⟨1, fun _ => 1, fun _ => C j, fun _ => hC j, fun z _ => by simp⟩
      have hrhs :
          smulRealFn (fun z => f i z * g j z) ((B i).bracket (C j)) +
            smulRealFn (fun z => f i z * fderiv ℝ (g j) z ((B i).hol z)) (C j) -
            smulRealFn (fun z => g j z * fderiv ℝ (f i) z ((C j).hol z)) (B i) ∈
              cinftySpanOn U (iteratedBrackets G) :=
        cinftySpanOn_sub
          (cinftySpanOn_add
            (cinftySpanOn_smulRealFn hfg hBC_mod)
            (cinftySpanOn_smulRealFn hfPg hC_mod))
          (cinftySpanOn_smulRealFn hgQf hB_mod)
      exact cinftySpanOn_congr hrhs hleib
    have hsum_mod :
        (∑ i : Fin m, ∑ j : Fin k,
          (smulRealFn (f i) (B i)).bracket (smulRealFn (g j) (C j))) ∈
            cinftySpanOn U (iteratedBrackets G) :=
      cinftySpanOn_sum Finset.univ fun i _ =>
        cinftySpanOn_sum Finset.univ fun j _ => hpair i j
    refine cinftySpanOn_congr hsum_mod fun z hz => ?_
    have hc := bracket_congr_on hU hPeq hQeq z hz
    have hL := bracket_sum_left_on hU Finset.univ (fun i _ => hP_sm i) Qsum hz
    have hR : ∀ i : Fin m,
        ((smulRealFn (f i) (B i)).bracket Qsum).hol z =
          (∑ j : Fin k, (smulRealFn (f i) (B i)).bracket (smulRealFn (g j) (C j))).hol z ∧
        ((smulRealFn (f i) (B i)).bracket Qsum).bar z =
          (∑ j : Fin k, (smulRealFn (f i) (B i)).bracket (smulRealFn (g j) (C j))).bar z :=
      fun i => bracket_sum_right_on hU (smulRealFn (f i) (B i)) Finset.univ
        (fun j _ => hQ_sm j) hz
    constructor
    · rw [hc.1, hL.1]
      simp only [sum_hol, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by simpa [sum_hol, Finset.sum_apply] using (hR i).1
    · rw [hc.2, hL.2]
      simp only [sum_bar, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by simpa [sum_bar, Finset.sum_apply] using (hR i).2
  have step2 : ∀ P ∈ G, ∀ Q ∈ h0, P.bracket Q ∈ h0 := by
    intro P hP Q hQ
    rcases hQ with ⟨m, c, B, hB, hQeq⟩
    have hQsum_in : (∑ i : Fin m, c i • (P.bracket (B i))) ∈ h0 :=
      ⟨m, c, fun i => P.bracket (B i),
        fun i => bracket_mem_iteratedBrackets hP (hB i), fun z _ => ⟨rfl, rfl⟩⟩
    refine realSpanOn_congr hQsum_in fun z hz => ?_
    have hc := bracket_congr_on hU (P₁ := P) (P₂ := P) (fun _ _ => ⟨rfl, rfl⟩) hQeq z hz
    have hR := bracket_sum_right_on hU P Finset.univ
      (fun i _ => smoothOn_smul (c i) (hB_good (B i) (hB i)).1) hz
    constructor
    · rw [hc.1, hR.1]
      simp [sum_hol, bracket_smul_right]
    · rw [hc.2, hR.2]
      simp [sum_bar, bracket_smul_right]
  have step3 : ∀ X ∈ G, ∀ P' ∈ iteratedBrackets G, ∀ Q ∈ h0, ∀ z ∈ U,
      ((X.bracket P').bracket Q).hol z =
        (X.bracket (P'.bracket Q) - P'.bracket (X.bracket Q)).hol z ∧
      ((X.bracket P').bracket Q).bar z =
        (X.bracket (P'.bracket Q) - P'.bracket (X.bracket Q)).bar z := by
    intro X hX P' hP' Q hQ z hz
    exact jacobi_on hU (hG X hX).1 (hB_good P' hP').1 (h0_good Q hQ).1 hz
  have step4 : ∀ P ∈ iteratedBrackets G, ∀ Q ∈ h0, P.bracket Q ∈ h0 := by
    rintro P ⟨Xs, Y, hXs, hY, rfl⟩
    induction Xs with
    | nil =>
        intro Q hQ
        exact step2 Y hY Q hQ
    | cons X Xs ih =>
        intro Q hQ
        have hX : X ∈ G := hXs X List.mem_cons_self
        have hXs' : ∀ Z ∈ Xs, Z ∈ G := fun Z hZ => hXs Z (List.mem_cons_of_mem X hZ)
        let P' : CVField N := rightBracket Xs Y
        have hP' : P' ∈ iteratedBrackets G := ⟨Xs, Y, hXs', hY, rfl⟩
        have hih : ∀ Q' ∈ h0, P'.bracket Q' ∈ h0 := ih hXs'
        have h1 : X.bracket (P'.bracket Q) ∈ h0 := step2 X hX (P'.bracket Q) (hih Q hQ)
        have h2 : P'.bracket (X.bracket Q) ∈ h0 := hih (X.bracket Q) (step2 X hX Q hQ)
        have hdiff : X.bracket (P'.bracket Q) - P'.bracket (X.bracket Q) ∈ h0 :=
          realSpanOn_sub h1 h2
        exact realSpanOn_congr hdiff (step3 X hX P' hP' Q hQ)
  exact step1 step4

end Catlin.DF78
