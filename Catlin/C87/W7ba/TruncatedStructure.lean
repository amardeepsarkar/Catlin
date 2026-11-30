import Catlin.C87.W7ba.RescaledClass
import Catlin.C87.W7ba.ListWeight
import Catlin.Cited.LeibnizWirtinger
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

open Classical in
private noncomputable def filterPoly {n : ℕ} (P : Poly (Fin n))
    (pred : (Fin n → ℕ) → (Fin n → ℕ) → Prop) :
    Poly (Fin n) :=
  ∑ d ∈ P.support.filter
      (fun d => pred (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i))),
    MvPolynomial.monomial d (P.coeff d)

open Classical in
private theorem zcoeff_filterPoly {n : ℕ} (P : Poly (Fin n))
    (pred : (Fin n → ℕ) → (Fin n → ℕ) → Prop) (α β : Fin n → ℕ) :
    Poly.zcoeff (filterPoly P pred) α β =
      if pred α β then Poly.zcoeff P α β else 0 := by
  unfold filterPoly Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hpred : pred α β
  · simp only [hpred, ↓reduceIte]
    by_cases hmem : Poly.biIdx α β ∈ P.support
    · have hfilt : Poly.biIdx α β ∈ P.support.filter
          (fun d => pred (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i))) :=
        Finset.mem_filter.mpr ⟨hmem, by simpa [Poly.biIdx_inl, Poly.biIdx_inr] using hpred⟩
      rw [Finset.sum_eq_single (Poly.biIdx α β)]
      · simp
      · intro d _ hdne
        simp [hdne]
      · intro hnot
        exact False.elim (hnot hfilt)
    · have h0 : P.coeff (Poly.biIdx α β) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd_mem : d ∈ P.support := (Finset.mem_filter.mp hd).1
      have hdne : d ≠ Poly.biIdx α β := fun h => hmem (h ▸ hd_mem)
      simp [hdne]
  · simp only [hpred, ↓reduceIte]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd_pred : pred (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) :=
      (Finset.mem_filter.mp hd).2
    have hdne : d ≠ Poly.biIdx α β := by
      intro h
      subst h
      exact hpred (by simpa [Poly.biIdx_inl, Poly.biIdx_inr] using hd_pred)
    simp [hdne]

private theorem filterPoly_mem_Hclass {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {P : Poly (Fin n)}
    (hP : P ∈ C84.Hclass μ t)
    (pred : (Fin n → ℕ) → (Fin n → ℕ) → Prop) :
    filterPoly P pred ∈ C84.Hclass μ t := by
  classical
  rw [C84.mem_Hclass_iff] at hP ⊢
  intro α β hne
  rw [zcoeff_filterPoly] at hne
  split_ifs at hne with hp
  · exact hP α β hne
  · exact False.elim (hne rfl)

private theorem zcoeff_z_aux {n : ℕ} (i : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z i : Poly (Fin n)) α β =
      if α = Pi.single i 1 ∧ β = 0 then 1 else 0 := by
  have hz : (Poly.z i : Poly (Fin n)) = Poly.zmono (Pi.single i 1) 0 := by
    unfold Poly.z Poly.zmono
    rw [MvPolynomial.X]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun s => ?_)
    cases s with
    | inl m => simp [Poly.biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm]
    | inr m => simp [Poly.biIdx_inr]
  rw [hz, Poly.zcoeff_zmono]
  by_cases h : α = Pi.single i 1 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬(Pi.single i 1 = α ∧ (0 : Fin n → ℕ) = β) :=
      fun hc => h ⟨hc.1.symm, hc.2.symm⟩
    simp [h, h']

private theorem zcoeff_zbar_aux {n : ℕ} (i : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.zbar i : Poly (Fin n)) α β =
      if α = 0 ∧ β = Pi.single i 1 then 1 else 0 := by
  have hz : (Poly.zbar i : Poly (Fin n)) = Poly.zmono 0 (Pi.single i 1) := by
    unfold Poly.zbar Poly.zmono
    rw [MvPolynomial.X]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun s => ?_)
    cases s with
    | inl m => simp [Poly.biIdx_inl]
    | inr m => simp [Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [hz, Poly.zcoeff_zmono]
  by_cases h : α = 0 ∧ β = Pi.single i 1
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬((0 : Fin n → ℕ) = α ∧ Pi.single i 1 = β) :=
      fun hc => h ⟨hc.1.symm, hc.2.symm⟩
    simp [h, h']

private theorem zcoeff_z_mul_zbar_aux {n : ℕ} (j k : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff ((Poly.z j : Poly (Fin n)) * Poly.zbar k) α β =
      if α = Pi.single j 1 ∧ β = Pi.single k 1 then 1 else 0 := by
  have hmul : (Poly.z j : Poly (Fin n)) * Poly.zbar k =
      Poly.zmono (Pi.single j 1) (Pi.single k 1) := by
    unfold Poly.z Poly.zbar Poly.zmono
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun s => ?_)
    cases s with
    | inl m => simp [Poly.biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm]
    | inr m => simp [Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [hmul, Poly.zcoeff_zmono]
  by_cases h : α = Pi.single j 1 ∧ β = Pi.single k 1
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬(Pi.single j 1 = α ∧ Pi.single k 1 = β) :=
      fun hc => h ⟨hc.1.symm, hc.2.symm⟩
    simp [h, h']

private theorem zcoeff_z_mul_aux {n : ℕ} (j : Fin n) (g : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff ((Poly.z j : Poly (Fin n)) * g) α β =
      if 1 ≤ α j then Poly.zcoeff g (α - Pi.single j 1) β else 0 := by
  classical
  change ((Poly.z j : Poly (Fin n)) * g).coeff (Poly.biIdx α β) = _
  rw [Poly.z, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
  let e : (Fin n ⊕ Fin n) →₀ ℕ := Finsupp.single (Sum.inl j) 1
  have hle : e ≤ Poly.biIdx α β ↔ 1 ≤ α j := by
    constructor
    · intro h
      simpa [e, Poly.biIdx_inl] using h (Sum.inl j)
    · intro h s
      cases s with
      | inl m =>
        by_cases hm : m = j
        · subst hm; simpa [e, Poly.biIdx_inl] using h
        · simp [e, hm]
      | inr m => simp [e]
  have hsub : Poly.biIdx α β - e = Poly.biIdx (α - Pi.single j 1) β := by
    ext s
    cases s with
    | inl m => simp [e, Poly.biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm]
    | inr m => simp [e, Poly.biIdx_inr]
  split_ifs with h1 h2 h2
  · rw [one_mul, hsub]; rfl
  · exact False.elim (h2 (hle.mp h1))
  · exact False.elim (h1 (hle.mpr h2))
  · rfl

private theorem zcoeff_zbar_mul_aux {n : ℕ} (j : Fin n) (g : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff ((Poly.zbar j : Poly (Fin n)) * g) α β =
      if 1 ≤ β j then Poly.zcoeff g α (β - Pi.single j 1) else 0 := by
  classical
  change ((Poly.zbar j : Poly (Fin n)) * g).coeff (Poly.biIdx α β) = _
  rw [Poly.zbar, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
  let e : (Fin n ⊕ Fin n) →₀ ℕ := Finsupp.single (Sum.inr j) 1
  have hle : e ≤ Poly.biIdx α β ↔ 1 ≤ β j := by
    constructor
    · intro h
      simpa [e, Poly.biIdx_inr] using h (Sum.inr j)
    · intro h s
      cases s with
      | inl m => simp [e]
      | inr m =>
        by_cases hm : m = j
        · subst hm; simpa [e, Poly.biIdx_inr] using h
        · simp [e, hm]
  have hsub : Poly.biIdx α β - e = Poly.biIdx α (β - Pi.single j 1) := by
    ext s
    cases s with
    | inl m => simp [e, Poly.biIdx_inl]
    | inr m => simp [e, Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]
  split_ifs with h1 h2 h2
  · rw [one_mul, hsub]; rfl
  · exact False.elim (h2 (hle.mp h1))
  · exact False.elim (h1 (hle.mpr h2))
  · rfl

private theorem zcoeff_sum_aux {n : ℕ} {ι : Type*} (S : Finset ι) (F : ι → Poly (Fin n))
    (α β : Fin n → ℕ) :
    Poly.zcoeff (∑ x ∈ S, F x) α β = ∑ x ∈ S, Poly.zcoeff (F x) α β := by
  change (∑ x ∈ S, F x).coeff (Poly.biIdx α β) = _
  rw [MvPolynomial.coeff_sum]
  rfl

private theorem foldr_zero_exp_aux {m : ℕ} (l : _root_.List (Fin m))
    (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(0 : Fin m → ℕ) k] g) f = f := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [_root_.List.foldr_cons, Pi.zero_apply, Function.iterate_zero, id_eq]
    exact ih

private theorem foldr_single_notMem_aux {m : ℕ} (l : _root_.List (Fin m)) {j : Fin m}
    (hj : j ∉ l) (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(Pi.single j 1 : Fin m → ℕ) k] g) f = f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ j := fun h => hj (by simp [h])
    have hjt : j ∉ t := fun h => hj (by simp [h])
    simp [Pi.single_eq_of_ne hne, ih hjt]

private theorem foldr_single_of_mem_aux {m : ℕ} {l : _root_.List (Fin m)} (hl : l.Nodup) {j : Fin m}
    (hj : j ∈ l) (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(Pi.single j 1 : Fin m → ℕ) k] g) f = D j f := by
  induction l with
  | nil => nomatch hj
  | cons a t ih =>
    rw [_root_.List.nodup_cons] at hl
    rcases _root_.List.mem_cons.mp hj with rfl | hjt
    · simp [foldr_single_notMem_aux t hl.1 D f]
    · have hne : a ≠ j := fun h => hl.1 (h ▸ hjt)
      simp [Pi.single_eq_of_ne hne, ih hl.2 hjt]

private theorem wirt_single_zero_aux {n : ℕ} (j : Fin n) (f : Cn n → ℂ) :
    wirt (Pi.single j 1) 0 f = dz j f := by
  unfold wirt wirtDir
  rw [foldr_zero_exp_aux (_root_.List.finRange n) (fun k => dzbarDir (Cn.e k)) f,
    foldr_single_of_mem_aux (_root_.List.nodup_finRange n) (_root_.List.mem_finRange j)
      (fun k => dzDir (Cn.e k)) f]
  rfl

private theorem toFn_im_eq_zero_of_conj_symm {n : ℕ} {P : Poly (Fin n)}
    (hconj : ∀ α β : Fin n → ℕ, Poly.zcoeff P β α = conj (Poly.zcoeff P α β))
    (w : Cn n) : (Poly.toFn P w).im = 0 := by
  have hreal := (Poly.zcoeff_conj_symm_iff_toFn_real P isOpen_univ Set.univ_nonempty).mpr
    hconj w (Set.mem_univ w)
  have him := congrArg Complex.im hreal
  simp only [Complex.conj_im] at him
  linarith

private theorem toFn_smul_aux {n : ℕ} (c : ℂ) (p : Poly (Fin n)) (w : Cn n) :
    Poly.toFn (c • p) w = c * Poly.toFn p w := by
  rw [MvPolynomial.smul_eq_C_mul, Poly.toFn_mul, Poly.toFn_C]

private theorem midxAbs_single_one_aux {n : ℕ} (j : Fin n) :
    midxAbs (Pi.single j 1) = 1 := by
  unfold midxAbs
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne hr]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private theorem midxFact_single_one_aux {n : ℕ} (j : Fin n) :
    midxFact (Pi.single j 1) = 1 := by
  unfold midxFact
  rw [Finset.prod_eq_single j]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne hr]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private theorem midxFact_zero_aux {n : ℕ} :
    midxFact (0 : Fin n → ℕ) = 1 := by
  unfold midxFact
  simp

private theorem midxAbs_eq_one_exists_aux {n : ℕ} {γ : Fin n → ℕ} (h : midxAbs γ = 1) :
    ∃ a : Fin n, γ = Pi.single a 1 := by
  have hne : ∃ a : Fin n, γ a ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : midxAbs γ = 0 := Finset.sum_eq_zero fun i _ => hall i
    omega
  obtain ⟨a, ha⟩ := hne
  have ha1 : γ a = 1 := by
    have hle : γ a ≤ midxAbs γ :=
      Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  refine ⟨a, funext fun i => ?_⟩
  by_cases hia : i = a
  · subst hia; simp [ha1]
  · have h2 := (Finset.add_sum_erase Finset.univ γ (Finset.mem_univ a)).symm
    have hle : γ i ≤ ∑ j ∈ Finset.univ.erase a, γ j :=
      Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩)
    have hsum : (∑ j : Fin n, γ j) = 1 := h
    simp only [Pi.single_eq_of_ne hia]
    omega

private theorem truncPoly_congr_of_eventuallyEq_aux {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ i : Fin n, 0 < μ i) (s : ℝ) {f g : Cn n → ℂ} (hfg : f =ᶠ[nhds 0] g) :
    truncPoly μ s f = truncPoly μ s g := by
  apply Poly.ext_coeff
  intro α β
  change Poly.zcoeff (C84.pi μ s f) α β = Poly.zcoeff (C84.pi μ s g) α β
  rw [C84.zcoeff_pi hμ, C84.zcoeff_pi hμ, wirt_congr_of_eventuallyEq α β hfg]

private theorem truncFn_eq_zero_of_eventuallyEq_zero_aux {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ i : Fin n, 0 < μ i) (s : ℝ) {f : Cn n → ℂ} (hf : f =ᶠ[nhds 0] 0) :
    truncFn μ s f = 0 := by
  have hpoly : truncPoly μ s f = truncPoly μ s (0 : Cn n → ℂ) :=
    truncPoly_congr_of_eventuallyEq_aux hμ s hf
  have h0 : truncPoly μ s (0 : Cn n → ℂ) = 0 :=
    truncPoly_eq_zero_of_mem_AclassPlus (zero_mem_AclassPlus μ s)
  change (truncPoly μ s f).toFn = 0
  rw [hpoly, h0]
  funext z
  simp [Poly.toFn, Poly.zeval]

private theorem truncFn_congr_of_eventuallyEq_aux {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ i : Fin n, 0 < μ i) (s : ℝ) {f g : Cn n → ℂ} (hfg : f =ᶠ[nhds 0] g) :
    truncFn μ s f = truncFn μ s g := by
  change (truncPoly μ s f).toFn = (truncPoly μ s g).toFn
  rw [truncPoly_congr_of_eventuallyEq_aux hμ s hfg]

private theorem truncFn_add_aux {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i : Fin n, 0 < μ i) (s : ℝ)
    {f g : Cn n → ℂ} (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    truncFn μ s (f + g) = truncFn μ s f + truncFn μ s g := by
  have hpoly : truncPoly μ s (f + g) = truncPoly μ s f + truncPoly μ s g := by
    apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_add]
    change Poly.zcoeff (C84.pi μ s (f + g)) α β =
      Poly.zcoeff (C84.pi μ s f) α β + Poly.zcoeff (C84.pi μ s g) α β
    rw [C84.zcoeff_pi hμ, C84.zcoeff_pi hμ, C84.zcoeff_pi hμ]
    split_ifs
    · rw [wirt_add α β hf hg, add_div]
    · simp
  change (truncPoly μ s (f + g)).toFn = (truncPoly μ s f).toFn + (truncPoly μ s g).toFn
  rw [hpoly]
  funext z
  simp

private theorem truncFn_smul_aux {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i : Fin n, 0 < μ i) (s : ℝ)
    (c : ℂ) (f : Cn n → ℂ) :
    truncFn μ s (c • f) = c • truncFn μ s f := by
  have hpoly : truncPoly μ s (c • f) = c • truncPoly μ s f := by
    apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_smul]
    change Poly.zcoeff (C84.pi μ s (c • f)) α β = c * Poly.zcoeff (C84.pi μ s f) α β
    rw [C84.zcoeff_pi hμ, C84.zcoeff_pi hμ]
    split_ifs
    · rw [wirt_smul α β c f, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    · simp
  change (truncPoly μ s (c • f)).toFn = c • (truncPoly μ s f).toFn
  rw [hpoly]
  funext z
  simp [toFn_smul_aux]

private theorem word_wt_sum_eq_aux {n : ℕ} (μ : Fin n → ℝ) (w : C84.Word n) :
    (∑ idx : Fin w.length, μ (w.get idx).1) =
      ∑ m : Fin n, (C84.Word.countIdx w m : ℝ) * μ m := by
  induction w with
  | nil =>
    simp [C84.Word.countIdx]
  | cons xb tl ih =>
    have hsplit : (∑ idx : Fin (xb :: tl).length, μ ((xb :: tl).get idx).1) =
        μ xb.1 + ∑ idx : Fin tl.length, μ (tl.get idx).1 := by
      change (∑ idx : Fin (tl.length + 1), μ ((xb :: tl).get idx).1) = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, ih]
    have hcnt : ∀ m : Fin n,
        (C84.Word.countIdx (xb :: tl) m : ℝ) =
          (C84.Word.countIdx tl m : ℝ) + if xb.1 = m then 1 else 0 := by
      intro m
      unfold C84.Word.countIdx
      rw [_root_.List.filter_cons]
      by_cases hm : xb.1 = m
      · simp [hm, Nat.cast_add]
      · simp [hm]
    simp_rw [hcnt, add_mul, Finset.sum_add_distrib]
    have hsingle : (∑ m : Fin n, (if xb.1 = m then (1 : ℝ) else 0) * μ m) = μ xb.1 := by
      rw [Finset.sum_eq_single xb.1]
      · simp
      · intro m _ hm; simp [hm.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ xb.1))
    rw [hsingle, add_comm]

/-- [c87:aux:W7b-truncated-structure] Explicit polynomial structure `(1)`–`(3)` of the weighted truncation `(S*_i, L*_j) = (H_{1/λ_i} S_i, H^{\mathrm{vf}}_{1/λ_j} L_j)` of a limit system when `λ_{v+1} ≥ 3`. -/
theorem truncatedStructure {n T v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {Λ_ext : _root_.List ℝ} (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
    (hΛ_two : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2)
    (hlam_ge3 : 3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v))
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    {w_sys : Fin n → C84.Word n} {useIm_sys : Fin n → Bool}
    (hS1_smooth : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n))
    (hSi_smooth : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
      ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hL_smooth : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n))
    (hS2_zero : S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0)
    (hS2_R1 : ∃ R₁ : Cn n → ℝ,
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
        wirt α 0 (dzbar j (cplx R₁)) 0 = 0))
    (hS3_Rk : ∃ Rk : Fin n → Cn n → ℝ,
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
        S_sys i w = 2 * (w i).re + Rk i w) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
          (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0))
    (hS5_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
      (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
      ∀ w ∈ unitPolydisc n, (L_sys i).apply (cplx (S_sys k)) w = 0)
    (hS5_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
      ∀ w ∈ unitPolydisc n,
        CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (L_sys i)) (CVField.ofBar (L_sys j)) w = 0)
    (hS6_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w_sys k).length)
    (hS6_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (w_sys k).IsRangeWord (p + 1) k.val)
    (hS6_beta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (w_sys k).IsOrdered)
    (hS6_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      1 ≤ (w_sys k).countIdx k ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((w_sys k).countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1)
    (hS6_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ unitPolydisc n,
      S_sys k z = C84.realPartChoice (useIm_sys k)
        (C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize L_sys (w_sys k).tail) z))
    (hS8_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      cplx (S_sys i) ∈ aclassList n Λ_ext (listRecip n Λ_ext i))
    (hS8_b : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      L_sys j ∈ vclass10List n Λ_ext (listRecip n Λ_ext j)) :
    let S_star : Fin n → Cn n → ℝ := fun i w =>
      (truncFnList Λ_ext (listRecip n Λ_ext i) (cplx (S_sys i)) w).re
    let L_star : Fin n → VField n := fun j =>
      truncVF10List Λ_ext (listRecip n Λ_ext j) (L_sys j)
    (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      cplx (S_star i) = truncFnList Λ_ext (listRecip n Λ_ext i) (cplx (S_sys i))) ∧
    (∃ f : Fin n → Poly (Fin n),
      (∀ j : Fin n, j.val ≤ p →
        C84.W2.WithoutPureTerms (f j) ∧ C84.W2.DependsOnZFrom (p + 1) (f j)) ∧
      f ⟨0, Nat.zero_lt_of_lt hvn⟩ ∈ hclassList n Λ_ext 1 ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → f j ∈ hclassList n Λ_ext (1 / 2)) ∧
      (∀ w : Cn n, (Poly.toFn (f ⟨0, Nat.zero_lt_of_lt hvn⟩) w).im = 0) ∧
      ∀ w : Cn n,
        S_star ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
          2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
            (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then ‖w j‖ ^ 2 else 0) +
            (Poly.toFn (f ⟨0, Nat.zero_lt_of_lt hvn⟩) w).re +
            ∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then
              2 * (w j * conj (Poly.toFn (f j) w)).re else 0) ∧
    (∃ R_star : Fin n → Poly (Fin n),
      ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        R_star i ∈ hclassList n Λ_ext (listRecip n Λ_ext i) ∧
        C84.W2.WithoutPureTerms (R_star i) ∧
        (∀ w : Cn n, (Poly.toFn (R_star i) w).im = 0) ∧
        (∀ (α β : Fin n → ℕ), Poly.zcoeff (R_star i) α β ≠ 0 →
          ∀ r : Fin n, α r + β r ≠ 0 →
            tildeLambdaVec n Λ_ext i < tildeLambdaVec n Λ_ext r) ∧
        (tildeLambdaVec n Λ_ext i =
            Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) →
          R_star i = 0) ∧
        ∀ w : Cn n,
          S_star i w =
            2 * (w i +
              ∑ j ∈ (Finset.univ : Finset (Fin n)).filter
                (fun j => p + 1 ≤ j.val ∧ j.val < i.val ∧
                  tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i),
                dz j (cplx (S_sys i)) 0 * w j).re +
            (Poly.toFn (R_star i) w).re) ∧
    (∀ w : Cn n,
      (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
        (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
        (L_star i).apply (cplx (S_star k)) w = 0) ∧
      (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
        CVField.ddbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (L_star i)) (CVField.ofBar (L_star j)) w = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        CVField.ddbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (L_star j)) (CVField.ofBar (L_star j)) w =
        CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (L_sys j)) (CVField.ofBar (L_sys j)) 0) ∧
      (∀ (j k : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
        (L_star j).coeff k w = (L_sys j).coeff k 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        (L_star i).apply (cplx (S_star i)) w = (L_sys i).apply (cplx (S_sys i)) 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        C84.evalListDdbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize L_star (w_sys i)) w =
        C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize L_sys (w_sys i)) 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        S_star i w = C84.realPartChoice (useIm_sys i)
          (C84.evalListDdbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (C84.Word.realize L_star (w_sys i).tail) w))) := by
  intro S_star L_star
  let _ := hS1_smooth
  let _ := hSi_smooth
  let _ := hL_smooth
  let _ := hS2_zero
  let μ : Fin n → ℝ := listRecip n Λ_ext
  let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
  let P₀ : Poly (Fin n) := truncPolyList Λ_ext (μ i₀) (cplx (S_sys i₀))
  have hW : weightedDefs n μ := weightedDefs.ofGammaPrime hΛ_mem
  have hRules := weightedRules hW
  have hμ_pos : ∀ i : Fin n, 0 < μ i := hW.recip_pos
  -- Step 0: Reality of S_star and weight lower/upper bounds (3 ≤ λ̃_r ≤ T for r ≥ p + 1)
  have hS_real : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      cplx (S_star i) = truncFnList Λ_ext (listRecip n Λ_ext i) (cplx (S_sys i)) := by
    intro i hi
    have hmem := hS8_s i hi
    have hconj_fn : (fun z : Cn n => conj (cplx (S_sys i) z)) = cplx (S_sys i) := by
      funext z; simp [cplx]
    have hconj := (hRules.1 hmem).2.2.2.2
    rw [hconj_fn] at hconj
    funext w
    have hw : conj (truncFn μ (μ i) (cplx (S_sys i)) w) = truncFn μ (μ i) (cplx (S_sys i)) w :=
      (congrFun hconj w).symm
    have him : (truncFn μ (μ i) (cplx (S_sys i)) w).im = 0 := by
      have him' := congrArg Complex.im hw
      simp only [Complex.conj_im] at him'
      linarith
    apply Complex.ext
    · rfl
    · exact him.symm
  have step0_weights :
      μ i₀ = 1 ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → tildeLambdaVec n Λ_ext j = 2 ∧ μ j = 1 / 2) ∧
      (∀ r : Fin n, p + 1 ≤ r.val → 3 ≤ tildeLambdaVec n Λ_ext r) ∧
      (∀ r : Fin n, tildeLambdaVec n Λ_ext r ≤
        Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v)) ∧
      3 ≤ T ∧
      (∀ r : Fin n, (T : ℝ)⁻¹ ≤ μ r) := by
    have hne : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
    have hv_len : v < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_self v
    have hμ0 : μ i₀ = 1 := by
      have h0len : i₀.val < Λ_ext.length := by rw [hΛ_len]; exact Nat.succ_pos v
      change listRecip n Λ_ext i₀ = 1
      rw [listRecip_of_lt Λ_ext h0len, hΛ_mem.2.2.1 h0len, inv_one]
    have hlam_two : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        tildeLambdaVec n Λ_ext j = 2 ∧ μ j = 1 / 2 := by
      intro j hj1 hjp
      have hj_len : j.val < Λ_ext.length := by rw [hΛ_len]; omega
      have ht : tildeLambdaVec n Λ_ext j = 2 := by
        rw [tildeLambdaVec_of_lt Λ_ext hj_len]
        exact hΛ_two j.val hj_len hj1 hjp
      refine ⟨ht, ?_⟩
      change listRecip n Λ_ext j = 1 / 2
      rw [← inv_tildeLambdaVec_eq_listRecip hne j, ht]
      norm_num
    have hlam_ge3_lt : ∀ (k : ℕ), p + 1 ≤ k → ∀ (hkv : k < v),
        3 ≤ Λ_ext[k]'(by rw [hΛ_len]; exact Nat.lt_succ_of_lt hkv) := by
      intro k hk hkv
      let k₀ : Fin n := ⟨p + 1, by omega⟩
      have hk₀_lt : k₀.val < v := by change p + 1 < v; omega
      have hp1_len : p + 1 < Λ_ext.length := by rw [hΛ_len]; omega
      have hrange := (hS6_alpha k₀ le_rfl hk₀_lt).2
      have hcnt : (w_sys k₀).countIdx k₀ = (w_sys k₀).length := by
        simp only [C84.Word.countIdx, _root_.List.length_filter_eq_length_iff, decide_eq_true_eq]
        intro x hx
        have hxb := hrange x hx
        exact Fin.ext (Nat.le_antisymm hxb.2 hxb.1)
      have hgamma := (hS6_gamma k₀ le_rfl hk₀_lt).2
      have hsum_eq :
          (∑ m : Fin n,
            if p + 1 ≤ m.val ∧ m ≤ k₀ then
              ((w_sys k₀).countIdx m : ℝ) / Λ_ext.getD m.val 0
            else 0) =
            ((w_sys k₀).countIdx k₀ : ℝ) / Λ_ext.getD k₀.val 0 := by
        refine (Finset.sum_eq_single k₀
          (fun m _ hmne => ite_eq_right (fun ⟨h1, h2⟩ =>
            absurd (Fin.ext (Nat.le_antisymm (Fin.le_iff_val_le_val.mp h2) h1)) hmne))
          (fun hmem => absurd (Finset.mem_univ k₀) hmem)).trans ?_
        have hk_cond : p + 1 ≤ k₀.val ∧ k₀ ≤ k₀ := ⟨le_rfl, le_rfl⟩
        simp [hk_cond]
      have hgetD : Λ_ext.getD k₀.val 0 = Λ_ext[p + 1]'hp1_len := by
        change Λ_ext.getD (p + 1) 0 = Λ_ext[p + 1]'hp1_len
        simp [hp1_len]
      rw [hsum_eq, hcnt, hgetD] at hgamma
      have hlen3 : 3 ≤ (w_sys k₀).length := hS6_len k₀ le_rfl hk₀_lt
      have hpos : 0 < Λ_ext[p + 1]'hp1_len := entry_pos_of_mem_GammaPrime hΛ_mem (p + 1) hp1_len
      have heq_len : Λ_ext[p + 1]'hp1_len = ((w_sys k₀).length : ℝ) := by
        have hdiv := (div_eq_iff hpos.ne').mp hgamma
        rw [one_mul] at hdiv
        exact hdiv.symm
      have hge3_p1 : (3 : ℝ) ≤ Λ_ext[p + 1]'hp1_len := by
        rw [heq_len]; exact_mod_cast hlen3
      have hk_len : k < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_of_lt hkv
      exact hge3_p1.trans (mono_of_mem_GammaPrime hΛ_mem hp1_len hk_len hk)
    have hlam_ge3_tail : ∀ r : Fin n, p + 1 ≤ r.val → 3 ≤ tildeLambdaVec n Λ_ext r := by
      intro r hr
      by_cases hrv : r.val < v
      · have hr_len : r.val < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_of_lt hrv
        rw [tildeLambdaVec_of_lt Λ_ext hr_len]
        exact hlam_ge3_lt r.val hr hrv
      · by_cases hr_len : r.val < Λ_ext.length
        · rw [tildeLambdaVec_of_lt Λ_ext hr_len]
          have hrv_eq : r.val = v := by rw [hΛ_len] at hr_len; omega
          simpa [hrv_eq] using hlam_ge3
        · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hr_len), _root_.List.getLast_eq_getElem hne]
          simpa [hΛ_len] using hlam_ge3
    have hlam_le_v : ∀ r : Fin n, tildeLambdaVec n Λ_ext r ≤ Λ_ext[v]'hv_len := by
      intro r
      by_cases hr_len : r.val < Λ_ext.length
      · rw [tildeLambdaVec_of_lt Λ_ext hr_len]
        by_cases hr0 : r.val = 0
        · have h0 : Λ_ext[r.val]'hr_len = 1 := by
            have h0_pos : 0 < Λ_ext.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hr_len
            have := hΛ_mem.2.2.1 h0_pos
            simpa [hr0] using this
          rw [h0]
          linarith [hlam_ge3]
        · exact mono_of_mem_GammaPrime hΛ_mem hr_len hv_len (by rw [hΛ_len] at hr_len; omega)
      · rw [tildeLambdaVec_of_ge hne (Nat.le_of_not_lt hr_len), _root_.List.getLast_eq_getElem hne]
        simp [hΛ_len]
    have hT3 : 3 ≤ T := by
      have h1v : 1 ≤ v := by omega
      have hbd := (hΛ_mem.2.2.2.1 v hv_len h1v).2
      exact_mod_cast hlam_ge3.trans hbd
    have hμ_ge : ∀ r : Fin n, (T : ℝ)⁻¹ ≤ μ r := by
      intro r
      have h1v : 1 ≤ v := by omega
      have hbd := (hΛ_mem.2.2.2.1 v hv_len h1v).2
      have hr_le : tildeLambdaVec n Λ_ext r ≤ (T : ℝ) := (hlam_le_v r).trans hbd
      have hr_pos : 0 < tildeLambdaVec n Λ_ext r := tildeLambdaVec_pos_of_mem_GammaPrime hΛ_mem r
      change (T : ℝ)⁻¹ ≤ listRecip n Λ_ext r
      rw [← inv_tildeLambdaVec_eq_listRecip hne r]
      exact inv_anti₀ hr_pos hr_le
    exact ⟨hμ0, hlam_two, hlam_ge3_tail, hlam_le_v, hT3, hμ_ge⟩
  -- Step 1: Monomials of S_1^* have weight 1; w_1 enters only via 2 Re w_1
  obtain ⟨R₁, hR1_sm, hR1_0, hR1_df, hS1_eq, hR1_va, hR1_vb, hR1_vc⟩ := hS2_R1
  let leviSet : Finset (Fin n) := Finset.univ.filter fun k : Fin n => 1 ≤ k.val ∧ k.val ≤ p
  let Q₁ : Poly (Fin n) :=
    Poly.z i₀ + Poly.zbar i₀ + ∑ k ∈ leviSet, (Poly.z k * Poly.zbar k)
  have hS1_ev : cplx (S_sys i₀) =ᶠ[nhds 0] Poly.toFn Q₁ + cplx R₁ := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
    rw [cplx_apply, hS1_eq w hw]
    simp only [Pi.add_apply, cplx_apply, Q₁, Poly.toFn_add, Poly.toFn_sum, Poly.toFn_mul,
      Poly.toFn_z, Poly.toFn_zbar]
    have h1 : ((2 * (w i₀).re : ℝ) : ℂ) = w i₀ + conj (w i₀) := by
      apply Complex.ext <;> simp; ring
    have h2 : ((∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0 : ℝ) : ℂ) =
        ∑ k ∈ leviSet, w k * conj (w k) := by
      rw [Complex.ofReal_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp
    rw [Complex.ofReal_add, Complex.ofReal_add, h1, h2]
  have hsm_R1 : SmoothNear (cplx R₁) 0 :=
    SmoothNear.of_contDiffOn hR1_sm.cplx isOpen_unitPolydisc zero_mem_unitPolydisc
  have hwirt_S1_eq : ∀ α β : Fin n → ℕ,
      wirt α β (cplx (S_sys i₀)) 0 =
        Poly.zcoeff Q₁ α β * ((midxFact α : ℂ) * (midxFact β : ℂ)) +
          wirt α β (cplx R₁) 0 := by
    intro α β
    rw [wirt_congr_of_eventuallyEq α β hS1_ev,
      wirt_add α β (Poly.smoothNear_toFn Q₁ 0) hsm_R1,
      Poly.wirt_toFn_zero]
  have hdz_R1 : ∀ k : Fin n, dz k (cplx R₁) 0 = 0 := by
    intro k
    have hd : DifferentiableAt ℝ R₁ 0 :=
      (hR1_sm.contDiffAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).differentiableAt
        (by simp)
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp (0 : Cn n) hd.hasFDerivAt).fderiv
    change fderiv ℝ (cplx R₁) 0 = Complex.ofRealCLM.comp (fderiv ℝ R₁ 0) at hc
    rw [hR1_df] at hc
    have hc0 : fderiv ℝ (cplx R₁) 0 = 0 := by rw [hc]; ext w; simp
    simp [dz, dzDir, hc0]
  have hP0_eq : P₀ = truncPoly μ 1 (cplx (S_sys i₀)) := by
    change truncPolyList Λ_ext (μ i₀) (cplx (S_sys i₀)) = _
    rw [step0_weights.1]
  have hP0_zcoeff_eq : ∀ α β : Fin n → ℕ, wt μ α β = 1 →
      Poly.zcoeff P₀ α β =
        Poly.zcoeff Q₁ α β +
          wirt α β (cplx R₁) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
    intro α β hwt
    rw [hP0_eq]
    change Poly.zcoeff (C84.pi μ 1 (cplx (S_sys i₀))) α β = _
    rw [C84.zcoeff_pi hμ_pos, ite_eq_left_of_eq_true _ _ (eq_true hwt), hwirt_S1_eq α β]
    have hfa : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
    have hfb : (midxFact β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos β).ne'
    have hfab : (midxFact α : ℂ) * (midxFact β : ℂ) ≠ 0 := mul_ne_zero hfa hfb
    field_simp [hfab]
  have hQ1_zcoeff : ∀ α β : Fin n → ℕ,
      Poly.zcoeff Q₁ α β =
        (if α = Pi.single i₀ 1 ∧ β = 0 then 1 else 0) +
        (if α = 0 ∧ β = Pi.single i₀ 1 then 1 else 0) +
        ∑ k ∈ leviSet, (if α = Pi.single k 1 ∧ β = Pi.single k 1 then 1 else 0) := by
    intro α β
    dsimp only [Q₁]
    rw [Poly.zcoeff_add, Poly.zcoeff_add, zcoeff_z_aux, zcoeff_zbar_aux, zcoeff_sum_aux]
    simp_rw [zcoeff_z_mul_zbar_aux]
  have hP0_conj : ∀ α β : Fin n → ℕ, Poly.zcoeff P₀ β α = conj (Poly.zcoeff P₀ α β) := by
    intro α β
    have hconj_fn : (fun z : Cn n => conj (cplx (S_sys i₀) z)) = cplx (S_sys i₀) := by
      funext z; simp [cplx]
    have hmem := hS8_s i₀ (Or.inl rfl)
    have hconjP := (hRules.1 hmem).2.2.2.1
    rw [hconj_fn] at hconjP
    have hμ_i0 : listRecip n Λ_ext i₀ = 1 := step0_weights.1
    rw [hμ_i0] at hconjP
    have hP0c : P₀ = Poly.conjPoly P₀ := by
      simpa [hP0_eq] using hconjP
    conv_lhs => rw [hP0c]
    exact Poly.zcoeff_conjPoly P₀ β α
  have hP0_H : P₀ ∈ hclassList n Λ_ext 1 := by
    rw [hP0_eq]
    exact truncPoly_mem_Hclass μ 1 (cplx (S_sys i₀))
  have step1 :
      P₀ ∈ hclassList n Λ_ext 1 ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff P₀ β α = conj (Poly.zcoeff P₀ α β)) ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff P₀ α β ≠ 0 →
        0 < α i₀ + β i₀ →
        (α = Pi.single i₀ 1 ∧ β = 0 ∧ Poly.zcoeff P₀ α β = 1) ∨
        (α = 0 ∧ β = Pi.single i₀ 1 ∧ Poly.zcoeff P₀ α β = 1)) := by
    refine ⟨hP0_H, hP0_conj, ?_⟩
    intro α β hne hpos
    have hwt : wt μ α β = 1 := (C84.mem_Hclass_iff.mp hP0_H) α β hne
    have hsplit : ((α i₀ + β i₀ : ℕ) : ℝ) * μ i₀ +
        ∑ r ∈ Finset.univ.erase i₀, ((α r + β r : ℕ) : ℝ) * μ r = 1 := by
      rw [← hwt]
      unfold wt
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp [Nat.cast_add]
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.univ.erase i₀, ((α r + β r : ℕ) : ℝ) * μ r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (hμ_pos r).le
    rw [step0_weights.1, mul_one] at hsplit
    have hαβ0_le : ((α i₀ + β i₀ : ℕ) : ℝ) ≤ 1 := by linarith
    have hαβ0_eq : α i₀ + β i₀ = 1 := by
      have h1 : α i₀ + β i₀ ≤ 1 := by exact_mod_cast hαβ0_le
      omega
    have hrest_zero : ∀ r ∈ Finset.univ.erase i₀, ((α r + β r : ℕ) : ℝ) * μ r = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        mul_nonneg (Nat.cast_nonneg _) (hμ_pos r).le).mp ?_
      have h1 : ((α i₀ + β i₀ : ℕ) : ℝ) = 1 := by exact_mod_cast hαβ0_eq
      linarith
    have hrest : ∀ r : Fin n, r ≠ i₀ → α r = 0 ∧ β r = 0 := by
      intro r hr
      have hmul0 := hrest_zero r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
      have hsum0 : ((α r + β r : ℕ) : ℝ) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_right (hμ_pos r).ne'
      have hnat : α r + β r = 0 := by exact_mod_cast hsum0
      omega
    rcases (by omega : (α i₀ = 1 ∧ β i₀ = 0) ∨ (α i₀ = 0 ∧ β i₀ = 1)) with
      ⟨hα0, hβ0⟩ | ⟨hα0, hβ0⟩
    · left
      have hα : α = Pi.single i₀ 1 := funext fun r => by
        by_cases hr : r = i₀
        · subst hr; simp [hα0]
        · simp [(hrest r hr).1, hr]
      have hβ : β = 0 := funext fun r => by
        by_cases hr : r = i₀
        · subst hr; exact hβ0
        · exact (hrest r hr).2
      subst hα hβ
      refine ⟨rfl, rfl, ?_⟩
      rw [hP0_zcoeff_eq (Pi.single i₀ 1) 0 hwt, hQ1_zcoeff]
      have hsum0 : (∑ k ∈ leviSet,
          if (Pi.single i₀ 1 : Fin n → ℕ) = Pi.single k 1 ∧ (0 : Fin n → ℕ) = Pi.single k 1 then
            (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne_k : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
          have := congrFun h k
          simp at this
        simp [hne_k]
      have hR0 : wirt (Pi.single i₀ 1) 0 (cplx R₁) 0 = 0 := by
        have hw := wirt_dz i₀ 0 0 hsm_R1
        simp only [zero_add] at hw
        rw [← hw, wirt_zero, hdz_R1 i₀]
      simp [hsum0, hR0]
    · right
      have hα : α = 0 := funext fun r => by
        by_cases hr : r = i₀
        · subst hr; exact hα0
        · exact (hrest r hr).1
      have hβ : β = Pi.single i₀ 1 := funext fun r => by
        by_cases hr : r = i₀
        · subst hr; simp [hβ0]
        · simp [(hrest r hr).2, hr]
      subst hα hβ
      refine ⟨rfl, rfl, ?_⟩
      rw [hP0_conj (Pi.single i₀ 1) 0]
      have h10 : Poly.zcoeff P₀ (Pi.single i₀ 1) 0 = 1 := by
        have hwt10 : wt μ (Pi.single i₀ 1) 0 = 1 := by
          unfold wt
          rw [Finset.sum_eq_single i₀]
          · simp [step0_weights.1]
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
        rw [hP0_zcoeff_eq (Pi.single i₀ 1) 0 hwt10, hQ1_zcoeff]
        have hsum0 : (∑ k ∈ leviSet,
            if (Pi.single i₀ 1 : Fin n → ℕ) = Pi.single k 1 ∧ (0 : Fin n → ℕ) = Pi.single k 1 then
              (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne_k : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
            have := congrFun h k
            simp at this
          simp [hne_k]
        have hR0 : wirt (Pi.single i₀ 1) 0 (cplx R₁) 0 = 0 := by
          have hw := wirt_dz i₀ 0 0 hsm_R1
          simp only [zero_add] at hw
          rw [← hw, wirt_zero, hdz_R1 i₀]
        simp [hsum0, hR0]
      rw [h10, map_one]
  -- Step 2: Pure monomials of P₀ with α_1 = 0 vanish, and Levi / cross terms vanish
  have hpure_hol : ∀ α : Fin n → ℕ, α i₀ = 0 → wt μ α 0 = 1 → Poly.zcoeff P₀ α 0 = 0 := by
    intro α hα0 hwt
    have hpos : 1 ≤ midxAbs α := by
      by_contra hlt
      have h0 : midxAbs α = 0 := by omega
      have hαz : α = 0 := funext fun r => by
        have hle : α r ≤ midxAbs α :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        simp only [Pi.zero_apply]
        omega
      rw [hαz, wt_zero] at hwt
      linarith
    have hle_T : midxAbs α ≤ T := by
      have hsum_le : (midxAbs α : ℝ) * (T : ℝ)⁻¹ ≤ wt μ α 0 := by
        unfold wt midxAbs
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun r _ => ?_
        simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (step0_weights.2.2.2.2.2 r) (Nat.cast_nonneg _)
      rw [hwt] at hsum_le
      have hT_pos : (0 : ℝ) < (T : ℝ) := by
        exact_mod_cast (by have := step0_weights.2.2.2.2.1; omega : 0 < T)
      have hR : (midxAbs α : ℝ) ≤ (T : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hsum_le hT_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ hT_pos.ne', mul_one, one_mul] at hmul
      exact_mod_cast hR
    have hQ0 : Poly.zcoeff Q₁ α 0 = 0 := by
      rw [hQ1_zcoeff]
      have h1 : ¬(α = Pi.single i₀ 1 ∧ (0 : Fin n → ℕ) = 0) := fun h => by
        have := congrFun h.1 i₀
        simp [hα0] at this
      have h2 : ¬(α = 0 ∧ (0 : Fin n → ℕ) = Pi.single i₀ 1) := fun h => by
        have := congrFun h.2 i₀
        simp at this
      have h3 : (∑ k ∈ leviSet,
          if α = Pi.single k 1 ∧ (0 : Fin n → ℕ) = Pi.single k 1 then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne_k : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
          have := congrFun h k
          simp at this
        exact ite_eq_right (fun h => absurd h.2 hne_k)
      rw [ite_eq_right (fun h => absurd h h1), ite_eq_right (fun h => absurd h h2), h3]
      norm_num
    have hR0 : wirt α 0 (cplx R₁) 0 = 0 := hR1_va α hα0 hpos hle_T
    rw [hP0_zcoeff_eq α 0 hwt, hQ0, hR0, zero_div, add_zero]
  have hpure_anti : ∀ β : Fin n → ℕ, β i₀ = 0 → wt μ 0 β = 1 → Poly.zcoeff P₀ 0 β = 0 := by
    intro β hβ0 hwt
    rw [hP0_conj β 0]
    have hwt' : wt μ β 0 = 1 := by rwa [wt_comm μ β 0]
    rw [hpure_hol β hβ0 hwt', map_zero]
  have hR1_conj : ∀ α β : Fin n → ℕ,
      conj (wirt α β (cplx R₁) 0) = wirt β α (cplx R₁) 0 := by
    intro α β
    have hconj_fn : (fun y : Cn n => conj (cplx R₁ y)) = cplx R₁ := by
      funext y; simp [cplx]
    have hc := Catlin.Cited.leibnizWirtinger_conj_cplx_on isOpen_unitPolydisc hR1_sm
      α β (by simp) zero_mem_unitPolydisc
    simpa [hconj_fn] using hc
  have hlevi_cross : ∀ j k : Fin n, 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
      Poly.zcoeff P₀ (Pi.single j 1) (Pi.single k 1) = if j = k then 1 else 0 := by
    intro j k hj1 hjp hk1 hkp
    have hwt : wt μ (Pi.single j 1) (Pi.single k 1) = 1 := by
      have hj_eq : μ j = 1 / 2 := (step0_weights.2.1 j hj1 hjp).2
      have hk_eq : μ k = 1 / 2 := (step0_weights.2.1 k hk1 hkp).2
      have hadd := wt_add μ (Pi.single j 1) 0 0 (Pi.single k 1)
      have h1 : wt μ (Pi.single j 1) 0 = μ j := by
        unfold wt
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      have h2 : wt μ 0 (Pi.single k 1) = μ k := by
        unfold wt
        rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      simp only [add_zero, zero_add] at hadd
      rw [hadd, h1, h2, hj_eq, hk_eq]
      norm_num
    have hQ_jk : Poly.zcoeff Q₁ (Pi.single j 1) (Pi.single k 1) = if j = k then 1 else 0 := by
      rw [hQ1_zcoeff]
      have h1 : ¬((Pi.single j 1 : Fin n → ℕ) = Pi.single i₀ 1 ∧
          (Pi.single k 1 : Fin n → ℕ) = 0) := fun h => by
        have := congrFun h.2 k
        simp at this
      have h2 : ¬((Pi.single j 1 : Fin n → ℕ) = 0 ∧
          (Pi.single k 1 : Fin n → ℕ) = Pi.single i₀ 1) := fun h => by
        have := congrFun h.1 j
        simp at this
      have h3 : (∑ m ∈ leviSet,
          if (Pi.single j 1 : Fin n → ℕ) = Pi.single m 1 ∧
              (Pi.single k 1 : Fin n → ℕ) = Pi.single m 1 then
            (1 : ℂ) else 0) = if j = k then 1 else 0 := by
        by_cases hjk : j = k
        · subst hjk
          have hj_mem : j ∈ leviSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hjp⟩
          rw [Finset.sum_eq_single j]
          · simp
          · intro m _ hm
            have hne : (Pi.single j 1 : Fin n → ℕ) ≠ Pi.single m 1 := fun h => by
              have := congrFun h j
              simp [hm.symm] at this
            exact ite_eq_right (fun h => absurd h.1 hne)
          · intro hnot; exact False.elim (hnot hj_mem)
        · simp only [hjk, ↓reduceIte]
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hjm : j = m
          · subst hjm
            have hne : (Pi.single k 1 : Fin n → ℕ) ≠ Pi.single j 1 := fun h => by
              have := congrFun h k
              simp [hjk] at this
            exact ite_eq_right (fun h => absurd h.2 hne)
          · have hne : (Pi.single j 1 : Fin n → ℕ) ≠ Pi.single m 1 := fun h => by
              have := congrFun h j
              simp [hjm] at this
            exact ite_eq_right (fun h => absurd h.1 hne)
      rw [ite_eq_right (fun h => absurd h h1), ite_eq_right (fun h => absurd h h2), h3]
      norm_num
    have hR_off : ∀ a b : Fin n, 1 ≤ a.val → a.val ≤ p → a < b →
        wirt (Pi.single b 1) (Pi.single a 1) (cplx R₁) 0 = 0 := by
      intro a b ha1 hap hab
      have hw := wirt_dzbar a (Pi.single b 1) 0 hsm_R1
      simp only [zero_add] at hw
      rw [← hw]
      refine hR1_vc a (Pi.single b 1) ha1 hap ?_ ?_
      · have habs : midxAbs (Pi.single b 1) = 1 := by
          unfold midxAbs
          rw [Finset.sum_eq_single b]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro hb; exact False.elim (hb (Finset.mem_univ b))
        have hT3 := step0_weights.2.2.2.2.1
        omega
      · intro i hib
        have hne : i ≠ b := ne_of_lt (lt_of_le_of_lt hib hab)
        simp [Pi.single_eq_of_ne hne]
    have hR_jk : wirt (Pi.single j 1) (Pi.single k 1) (cplx R₁) 0 = 0 := by
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [← Complex.conj_conj (wirt (Pi.single j 1) (Pi.single k 1) (cplx R₁) 0),
          hR1_conj (Pi.single j 1) (Pi.single k 1), hR_off j k hj1 hjp hjk, map_zero]
      · have hw := wirt_dzbar j (Pi.single j 1) 0 hsm_R1
        simp only [zero_add] at hw
        rw [← hw, wirt_single_zero_aux]
        exact hR1_vb j hj1 hjp
      · exact hR_off k j hk1 hkp hkj
    rw [hP0_zcoeff_eq (Pi.single j 1) (Pi.single k 1) hwt, hQ_jk, hR_jk, zero_div, add_zero]
  have hmixed_pure : ∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
      (∀ r : Fin n, r.val ≤ p → α r = 0) →
      wt μ α (Pi.single j 1) = 1 →
      Poly.zcoeff P₀ α (Pi.single j 1) = 0 ∧ Poly.zcoeff P₀ (Pi.single j 1) α = 0 := by
    intro j α hj1 hjp hα_supp hwt
    have hα0 : α i₀ = 0 := hα_supp i₀ (Nat.zero_le p)
    have hαj : α j = 0 := hα_supp j hjp
    have hQ0 : Poly.zcoeff Q₁ α (Pi.single j 1) = 0 := by
      rw [hQ1_zcoeff]
      have h1 : ¬(α = Pi.single i₀ 1 ∧ (Pi.single j 1 : Fin n → ℕ) = 0) := fun h => by
        have := congrFun h.1 i₀
        simp [hα0] at this
      have h2 : ¬(α = 0 ∧ (Pi.single j 1 : Fin n → ℕ) = Pi.single i₀ 1) := fun h => by
        have := congrFun h.2 j
        have hji : j ≠ i₀ := fun he => by
          have := congrArg Fin.val he; simp [i₀] at this; omega
        simp [hji] at this
      have h3 : (∑ k ∈ leviSet,
          if α = Pi.single k 1 ∧ (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 then
            (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        by_cases hjk : j = k
        · subst hjk
          have hne : α ≠ Pi.single j 1 := fun h => by
            have := congrFun h j
            simp [hαj] at this
          exact ite_eq_right (fun h => absurd h.1 hne)
        · have hne : (Pi.single j 1 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
            have := congrFun h j
            simp [hjk] at this
          exact ite_eq_right (fun h => absurd h.2 hne)
      rw [ite_eq_right (fun h => absurd h h1), ite_eq_right (fun h => absurd h h2), h3]
      norm_num
    have hwt_half : wt μ α 0 = 1 / 2 := by
      have hadd := wt_add μ α 0 0 (Pi.single j 1)
      have hj_wt : wt μ 0 (Pi.single j 1) = μ j := by
        unfold wt
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      simp only [add_zero, zero_add] at hadd
      rw [hadd, hj_wt, (step0_weights.2.1 j hj1 hjp).2] at hwt
      linarith
    have hle_T1 : midxAbs α ≤ T - 1 := by
      have hsum_le : (midxAbs α : ℝ) * (T : ℝ)⁻¹ ≤ wt μ α 0 := by
        unfold wt midxAbs
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun r _ => ?_
        simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (step0_weights.2.2.2.2.2 r) (Nat.cast_nonneg _)
      rw [hwt_half] at hsum_le
      have hT_pos : (0 : ℝ) < (T : ℝ) := by
        exact_mod_cast (by have := step0_weights.2.2.2.2.1; omega : 0 < T)
      have h2m : (2 * midxAbs α : ℝ) ≤ (T : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hsum_le hT_pos.le
        have h2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
        have hclean : 2 * ((midxAbs α : ℝ) * (T : ℝ)⁻¹ * (T : ℝ)) = 2 * midxAbs α := by
          rw [mul_assoc, inv_mul_cancel₀ hT_pos.ne', mul_one]
        have hclean2 : 2 * ((1 / 2 : ℝ) * (T : ℝ)) = (T : ℝ) := by ring
        linarith
      have h2m_nat : 2 * midxAbs α ≤ T := by exact_mod_cast h2m
      have hT3 := step0_weights.2.2.2.2.1
      omega
    have hR0 : wirt α (Pi.single j 1) (cplx R₁) 0 = 0 := by
      have hw := wirt_dzbar j α 0 hsm_R1
      simp only [zero_add] at hw
      rw [← hw]
      refine hR1_vc j α hj1 hjp hle_T1 fun i hij => hα_supp i (le_trans hij hjp)
    have h01 : Poly.zcoeff P₀ α (Pi.single j 1) = 0 := by
      rw [hP0_zcoeff_eq α (Pi.single j 1) hwt, hQ0, hR0, zero_div, add_zero]
    refine ⟨h01, ?_⟩
    rw [hP0_conj α (Pi.single j 1), h01, map_zero]
  have step2 :
      (∀ α : Fin n → ℕ, α i₀ = 0 → wt μ α 0 = 1 → Poly.zcoeff P₀ α 0 = 0) ∧
      (∀ β : Fin n → ℕ, β i₀ = 0 → wt μ 0 β = 1 → Poly.zcoeff P₀ 0 β = 0) ∧
      (∀ j k : Fin n, 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
        Poly.zcoeff P₀ (Pi.single j 1) (Pi.single k 1) = if j = k then 1 else 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        (∀ r : Fin n, r.val ≤ p → α r = 0) →
        wt μ α (Pi.single j 1) = 1 →
        Poly.zcoeff P₀ α (Pi.single j 1) = 0 ∧ Poly.zcoeff P₀ (Pi.single j 1) α = 0) :=
    ⟨hpure_hol, hpure_anti, hlevi_cross, hmixed_pure⟩
  -- Step 3: Split P₀ by Levi-degree into (1) with f_1, ..., f_{p+1} without pure terms
  have step3 :
      ∃ f : Fin n → Poly (Fin n),
        (∀ j : Fin n, j.val ≤ p →
          C84.W2.WithoutPureTerms (f j) ∧ C84.W2.DependsOnZFrom (p + 1) (f j)) ∧
        f ⟨0, Nat.zero_lt_of_lt hvn⟩ ∈ hclassList n Λ_ext 1 ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → f j ∈ hclassList n Λ_ext (1 / 2)) ∧
        (∀ w : Cn n, (Poly.toFn (f ⟨0, Nat.zero_lt_of_lt hvn⟩) w).im = 0) ∧
        ∀ w : Cn n,
          S_star ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
            2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
              (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then ‖w j‖ ^ 2 else 0) +
              (Poly.toFn (f ⟨0, Nat.zero_lt_of_lt hvn⟩) w).re +
              ∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then
                2 * (w j * conj (Poly.toFn (f j) w)).re else 0 := by
    let tailPred : (Fin n → ℕ) → (Fin n → ℕ) → Prop :=
      fun α β => ∀ r : Fin n, r.val ≤ p → α r = 0 ∧ β r = 0
    let f : Fin n → Poly (Fin n) := fun j =>
      if j.val = 0 then filterPoly P₀ tailPred
      else filterPoly (MvPolynomial.pderiv (Sum.inr j) P₀) tailPred
    have hfz0 : ∀ α β : Fin n → ℕ,
        Poly.zcoeff (f i₀) α β = if tailPred α β then Poly.zcoeff P₀ α β else 0 := by
      intro α β
      dsimp only [f, i₀]
      simp only [↓reduceIte]
      convert zcoeff_filterPoly P₀ tailPred α β
    have hfzj : ∀ (j : Fin n) (α β : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        Poly.zcoeff (f j) α β =
          if tailPred α β then Poly.zcoeff P₀ α (β + Pi.single j 1) else 0 := by
      intro j α β hj1 hjp
      have hj0 : j.val ≠ 0 := by omega
      dsimp only [f]
      rw [ite_eq_right (fun h => absurd h hj0)]
      have hzf := zcoeff_filterPoly (MvPolynomial.pderiv (Sum.inr j) P₀) tailPred α β
      by_cases htp : tailPred α β
      · simp only [htp, ↓reduceIte] at hzf ⊢
        rw [hzf, Poly.zcoeff_pderivZbar, (htp j hjp).2]
        simp
      · simp only [htp, ↓reduceIte] at hzf ⊢
        exact hzf
    have hf_dep : ∀ j : Fin n, j.val ≤ p → C84.W2.DependsOnZFrom (p + 1) (f j) := by
      intro j hjp α β hne r hr
      have htp : tailPred α β := by
        by_contra hnot
        by_cases hj0 : j.val = 0
        · have hf_eq : f j = filterPoly P₀ tailPred := by
            dsimp only [f]; simp [hj0]
          rw [hf_eq] at hne
          have hzf := zcoeff_filterPoly P₀ tailPred α β
          rw [ite_eq_right (fun h => absurd h hnot)] at hzf
          exact hne hzf
        · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
          rw [hfzj j α β hj1 hjp, ite_eq_right (fun h => absurd h hnot)] at hne
          exact hne rfl
      have hrp : r.val ≤ p := by
        change ¬(p + 1 ≤ r.val) at hr
        omega
      exact htp r hrp
    have hf0_H : f i₀ ∈ hclassList n Λ_ext 1 := by
      have hf_eq : f i₀ = filterPoly P₀ tailPred := by dsimp only [f, i₀]; simp
      rw [hf_eq]
      exact filterPoly_mem_Hclass step1.1 tailPred
    have hfj_H : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → f j ∈ hclassList n Λ_ext (1 / 2) := by
      intro j hj1 hjp
      rw [C84.mem_Hclass_iff]
      intro α β hne
      rw [hfzj j α β hj1 hjp] at hne
      split_ifs at hne with htp
      · have hwt1 : wt μ α (β + Pi.single j 1) = 1 :=
          (C84.mem_Hclass_iff.mp step1.1) α (β + Pi.single j 1) hne
        have hadd := wt_add μ α β 0 (Pi.single j 1)
        have hj_wt : wt μ 0 (Pi.single j 1) = μ j := by
          unfold wt
          rw [Finset.sum_eq_single j]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        simp only [add_zero] at hadd
        rw [hadd, hj_wt, (step0_weights.2.1 j hj1 hjp).2] at hwt1
        linarith
      · exact False.elim (hne rfl)
    have hf_nopure : ∀ j : Fin n, j.val ≤ p → C84.W2.WithoutPureTerms (f j) := by
      intro j hjp
      rw [C84.W2.withoutPureTerms_iff]
      intro α β hne
      by_cases hj0 : j.val = 0
      · have hj_eq : j = i₀ := Fin.ext hj0
        subst hj_eq
        rw [hfz0 α β] at hne
        split_ifs at hne with htp
        · have hwt : wt μ α β = 1 := (C84.mem_Hclass_iff.mp step1.1) α β hne
          constructor
          · rintro rfl
            exact False.elim (hne (step2.1 α (htp i₀ (Nat.zero_le p)).1 hwt))
          · rintro rfl
            exact False.elim (hne (step2.2.1 β (htp i₀ (Nat.zero_le p)).2 hwt))
        · exact False.elim (hne rfl)
      · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
        rw [hfzj j α β hj1 hjp] at hne
        split_ifs at hne with htp
        · have hwt : wt μ α (β + Pi.single j 1) = 1 :=
            (C84.mem_Hclass_iff.mp step1.1) α (β + Pi.single j 1) hne
          constructor
          · rintro rfl
            simp only [zero_add] at hne hwt
            exact False.elim (hne (step2.2.2.2 j α hj1 hjp (fun r hr => (htp r hr).1) hwt).1)
          · rintro rfl
            have hji : j ≠ i₀ := fun h => hj0 (congrArg Fin.val h)
            have hβ0 : (β + (Pi.single j 1 : Fin n → ℕ)) i₀ = 0 := by
              rw [Pi.add_apply, (htp i₀ (Nat.zero_le p)).2, Pi.single_eq_of_ne hji.symm, add_zero]
            exact False.elim (hne (step2.2.1 (β + Pi.single j 1) hβ0 hwt))
        · exact False.elim (hne rfl)
    have hf0_im : ∀ w : Cn n, (Poly.toFn (f i₀) w).im = 0 := by
      apply toFn_im_eq_zero_of_conj_symm
      intro α β
      rw [hfz0 β α, hfz0 α β]
      have hsym : tailPred β α ↔ tailPred α β := by
        constructor <;> intro h r hr <;> exact ⟨(h r hr).2, (h r hr).1⟩
      by_cases htp : tailPred α β
      · have htp_sym : tailPred β α := hsym.mpr htp
        simp only [htp, htp_sym, ↓reduceIte]
        exact step1.2.1 α β
      · have htp_nsym : ¬ tailPred β α := fun h => htp (hsym.mp h)
        simp only [htp, htp_nsym, ↓reduceIte, map_zero]
    let P_rhs : Poly (Fin n) :=
      (Poly.z i₀ + Poly.zbar i₀) +
      (∑ j ∈ leviSet, Poly.z j * Poly.zbar j) +
      f i₀ +
      ∑ j ∈ leviSet, (Poly.zbar j * f j + Poly.z j * Poly.conjPoly (f j))
    have hP0_decomp : P₀ = P_rhs := by
      apply Poly.ext_coeff
      intro α β
      have hzbar_j : ∀ j ∈ leviSet,
          Poly.zcoeff (Poly.zbar j * f j) α β =
            if (β j = 1 ∧ α j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
            then Poly.zcoeff P₀ α β else 0 := by
        intro j hj
        obtain ⟨hj1, hjp⟩ := (Finset.mem_filter.mp hj).2
        rw [zcoeff_zbar_mul_aux]
        by_cases hcond : β j = 1 ∧ α j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0
        · obtain ⟨hβj, hαj, hrest⟩ := hcond
          have h1β : 1 ≤ β j := by omega
          have htp : tailPred α (β - Pi.single j 1) := by
            intro r hr
            by_cases hrj : r = j
            · subst hrj; simp [hαj, hβj]
            · simp [hrest r hr hrj, Pi.single_eq_of_ne hrj]
          have hadd_b : (β - Pi.single j 1) + Pi.single j 1 = β := by
            ext r
            by_cases hrj : r = j
            · subst hrj; simp [hβj]
            · simp [Pi.single_eq_of_ne hrj]
          have hcond' : β j = 1 ∧ α j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0 :=
            ⟨hβj, hαj, hrest⟩
          rw [hfzj j α (β - Pi.single j 1) hj1 hjp, hadd_b]
          split_ifs
          rfl
        · rw [ite_eq_right (fun h => absurd h hcond)]
          split_ifs with h1β
          · rw [hfzj j α (β - Pi.single j 1) hj1 hjp]
            refine ite_eq_right (fun htp => hcond ?_)
            have hαj := (htp j hjp).1
            have hβj_sub := (htp j hjp).2
            simp only [Pi.sub_apply, Pi.single_eq_same] at hβj_sub
            have hβj : β j = 1 := by omega
            refine ⟨hβj, hαj, fun r hr hrj => ?_⟩
            have := htp r hr
            simp only [Pi.sub_apply, Pi.single_eq_of_ne hrj, Nat.sub_zero] at this
            exact this
          · rfl
      have hz_conj_j : ∀ j ∈ leviSet,
          Poly.zcoeff (Poly.z j * Poly.conjPoly (f j)) α β =
            if (α j = 1 ∧ β j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
            then Poly.zcoeff P₀ α β else 0 := by
        intro j hj
        obtain ⟨hj1, hjp⟩ := (Finset.mem_filter.mp hj).2
        rw [zcoeff_z_mul_aux]
        by_cases hcond : α j = 1 ∧ β j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0
        · obtain ⟨hαj, hβj, hrest⟩ := hcond
          have h1α : 1 ≤ α j := by omega
          have htp : tailPred β (α - Pi.single j 1) := by
            intro r hr
            by_cases hrj : r = j
            · subst hrj; simp [hαj, hβj]
            · have hr' := hrest r hr hrj
              simp [hr'.1, hr'.2, Pi.single_eq_of_ne hrj]
          have hadd_a : (α - Pi.single j 1) + Pi.single j 1 = α := by
            ext r
            by_cases hrj : r = j
            · subst hrj; simp [hαj]
            · simp [Pi.single_eq_of_ne hrj]
          have hcond' : α j = 1 ∧ β j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0 :=
            ⟨hαj, hβj, hrest⟩
          rw [Poly.zcoeff_conjPoly, hfzj j β (α - Pi.single j 1) hj1 hjp, hadd_a]
          split_ifs
          rw [step1.2.1 α β, Complex.conj_conj]
        · rw [ite_eq_right (fun h => absurd h hcond)]
          split_ifs with h1α
          · rw [Poly.zcoeff_conjPoly, hfzj j β (α - Pi.single j 1) hj1 hjp]
            rw [ite_eq_right (fun htp => hcond ?_), map_zero]
            have hβj := (htp j hjp).1
            have hαj_sub := (htp j hjp).2
            simp only [Pi.sub_apply, Pi.single_eq_same] at hαj_sub
            have hαj : α j = 1 := by omega
            refine ⟨hαj, hβj, fun r hr hrj => ?_⟩
            have := htp r hr
            simp only [Pi.sub_apply, Pi.single_eq_of_ne hrj, Nat.sub_zero] at this
            exact ⟨this.2, this.1⟩
          · rfl
      have hrhs_coeff : Poly.zcoeff P_rhs α β =
          (if α = Pi.single i₀ 1 ∧ β = 0 then 1 else 0) +
          (if α = 0 ∧ β = Pi.single i₀ 1 then 1 else 0) +
          (∑ j ∈ leviSet, if α = Pi.single j 1 ∧ β = Pi.single j 1 then 1 else 0) +
          (if tailPred α β then Poly.zcoeff P₀ α β else 0) +
          ∑ j ∈ leviSet,
            ((if (β j = 1 ∧ α j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
              then Poly.zcoeff P₀ α β else 0) +
             (if (α j = 1 ∧ β j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
              then Poly.zcoeff P₀ α β else 0)) := by
        dsimp only [P_rhs]
        rw [Poly.zcoeff_add, Poly.zcoeff_add, Poly.zcoeff_add, Poly.zcoeff_add,
          zcoeff_z_aux, zcoeff_zbar_aux, zcoeff_sum_aux, hfz0 α β, zcoeff_sum_aux]
        congr 1
        · congr 1
          · congr 1
            exact Finset.sum_congr rfl fun j _ => zcoeff_z_mul_zbar_aux j j α β
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Poly.zcoeff_add, hzbar_j j hj, hz_conj_j j hj]
      rw [hrhs_coeff]
      by_cases hi0_pos : 0 < α i₀ + β i₀
      · have hnot_tp : ¬ tailPred α β := fun h => by
          have := h i₀ (Nat.zero_le p)
          omega
        have hnot_levi : ∀ j ∈ leviSet,
            ¬(α = Pi.single j 1 ∧ β = Pi.single j 1) := fun j hj h => by
          obtain ⟨hj1, _⟩ := (Finset.mem_filter.mp hj).2
          have hji : j ≠ i₀ := fun he => by
            have := congrArg Fin.val he; simp [i₀] at this; omega
          have h1 := congrFun h.1 i₀
          have h2 := congrFun h.2 i₀
          simp [Pi.single_eq_of_ne hji.symm] at h1 h2
          omega
        have hnot_rest1 : ∀ j ∈ leviSet,
            ¬(β j = 1 ∧ α j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0) :=
          fun j hj h => by
            obtain ⟨hj1, _⟩ := (Finset.mem_filter.mp hj).2
            have hji : i₀ ≠ j := fun he => by
              have := congrArg Fin.val he; simp [i₀] at this; omega
            have := h.2.2 i₀ (Nat.zero_le p) hji
            omega
        have hnot_rest2 : ∀ j ∈ leviSet,
            ¬(α j = 1 ∧ β j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0) :=
          fun j hj h => by
            obtain ⟨hj1, _⟩ := (Finset.mem_filter.mp hj).2
            have hji : i₀ ≠ j := fun he => by
              have := congrArg Fin.val he; simp [i₀] at this; omega
            have := h.2.2 i₀ (Nat.zero_le p) hji
            omega
        have hs1 : (∑ j ∈ leviSet, if α = Pi.single j 1 ∧ β = Pi.single j 1 then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => ite_eq_right (fun h => absurd h (hnot_levi j hj))
        have hs2 : (∑ j ∈ leviSet,
            ((if (β j = 1 ∧ α j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
              then Poly.zcoeff P₀ α β else 0) +
             (if (α j = 1 ∧ β j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
              then Poly.zcoeff P₀ α β else 0))) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [ite_eq_right (fun h => absurd h (hnot_rest1 j hj)),
              ite_eq_right (fun h => absurd h (hnot_rest2 j hj)), add_zero]
        rw [ite_eq_right (fun h => absurd h hnot_tp), hs1, hs2, add_zero, add_zero]
        by_cases hne : Poly.zcoeff P₀ α β = 0
        · have h1 : ¬(α = Pi.single i₀ 1 ∧ β = 0) := fun h => by
            have := step1.2.2 (Pi.single i₀ 1) 0 (by
              intro h0
              have hwt1 : wt μ (Pi.single i₀ 1) 0 = 1 := by
                unfold wt
                rw [Finset.sum_eq_single i₀]
                · simp [step0_weights.1]
                · intro r _ hr; simp [Pi.single_eq_of_ne hr]
                · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
              have h0' : Poly.zcoeff P₀ (Pi.single i₀ 1) 0 = 0 := h0
              rw [hP0_zcoeff_eq (Pi.single i₀ 1) 0 hwt1, hQ1_zcoeff] at h0'
              have hsum0 : (∑ k ∈ leviSet,
                  if (Pi.single i₀ 1 : Fin n → ℕ) = Pi.single k 1 ∧
                      (0 : Fin n → ℕ) = Pi.single k 1 then (1 : ℂ) else 0) = 0 :=
                Finset.sum_eq_zero fun k _ =>
                  ite_eq_right (fun hc => by have := congrFun hc.2 k; simp at this)
              have hR0 : wirt (Pi.single i₀ 1) 0 (cplx R₁) 0 = 0 := by
                have hw := wirt_dz i₀ 0 0 hsm_R1
                simp only [zero_add] at hw
                rw [← hw, wirt_zero, hdz_R1 i₀]
              simp [hsum0, hR0] at h0') (by simp)
            rw [h.1, h.2] at hne
            rcases this with ⟨_, _, h1v⟩ | ⟨habs, _, _⟩
            · exact one_ne_zero (h1v.symm.trans hne)
            · have := congrFun habs i₀; simp at this
          have h2 : ¬(α = 0 ∧ β = Pi.single i₀ 1) := fun h => by
            rw [h.1, h.2] at hne
            have h10 : Poly.zcoeff P₀ (Pi.single i₀ 1) 0 = 0 := by
              have := hP0_conj (Pi.single i₀ 1) 0
              rw [hne] at this
              simpa using (congrArg conj this).symm
            have hwt1 : wt μ (Pi.single i₀ 1) 0 = 1 := by
              unfold wt
              rw [Finset.sum_eq_single i₀]
              · simp [step0_weights.1]
              · intro r _ hr; simp [Pi.single_eq_of_ne hr]
              · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
            rw [hP0_zcoeff_eq (Pi.single i₀ 1) 0 hwt1, hQ1_zcoeff] at h10
            have hsum0 : (∑ k ∈ leviSet,
                if (Pi.single i₀ 1 : Fin n → ℕ) = Pi.single k 1 ∧
                    (0 : Fin n → ℕ) = Pi.single k 1 then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun k _ =>
                ite_eq_right (fun hc => by have := congrFun hc.2 k; simp at this)
            have hR0 : wirt (Pi.single i₀ 1) 0 (cplx R₁) 0 = 0 := by
              have hw := wirt_dz i₀ 0 0 hsm_R1
              simp only [zero_add] at hw
              rw [← hw, wirt_zero, hdz_R1 i₀]
            simp [hsum0, hR0] at h10
          rw [hne, ite_eq_right (fun h => absurd h h1), ite_eq_right (fun h => absurd h h2),
            add_zero, add_zero]
        · rcases step1.2.2 α β hne hi0_pos with ⟨rfl, rfl, h1v⟩ | ⟨rfl, rfl, h1v⟩
          · have h2 : ¬((Pi.single i₀ 1 : Fin n → ℕ) = 0 ∧ (0 : Fin n → ℕ) = Pi.single i₀ 1) :=
              fun h => by have := congrFun h.1 i₀; simp at this
            rw [h1v, ite_eq_right (fun h => absurd h h2)]
            simp
          · have h1 : ¬((0 : Fin n → ℕ) = Pi.single i₀ 1 ∧ (Pi.single i₀ 1 : Fin n → ℕ) = 0) :=
              fun h => by have := congrFun h.1 i₀; simp at this
            rw [h1v, ite_eq_right (fun h => absurd h h1)]
            simp
      · have hi0_eq : α i₀ = 0 ∧ β i₀ = 0 := by omega
        have h1_i0 : ¬(α = Pi.single i₀ 1 ∧ β = 0) := fun h => by
          have := congrFun h.1 i₀; simp [hi0_eq.1] at this
        have h2_i0 : ¬(α = 0 ∧ β = Pi.single i₀ 1) := fun h => by
          have := congrFun h.2 i₀; simp [hi0_eq.2] at this
        rw [ite_eq_right (fun h => absurd h h1_i0), ite_eq_right (fun h => absurd h h2_i0),
          add_zero, zero_add]
        let d_levi : ℕ := ∑ j ∈ leviSet, (α j + β j)
        by_cases hd0 : d_levi = 0
        · have htp : tailPred α β := by
            intro r hr
            by_cases hr0 : r.val = 0
            · have hr_eq : r = i₀ := Fin.ext hr0
              rwa [hr_eq]
            · have hr_mem : r ∈ leviSet := Finset.mem_filter.mpr
                ⟨Finset.mem_univ r, Nat.pos_of_ne_zero hr0, hr⟩
              have hle : α r + β r ≤ d_levi :=
                Finset.single_le_sum (f := fun j => α j + β j) (fun _ _ => Nat.zero_le _) hr_mem
              omega
          have hs1 : (∑ j ∈ leviSet, if α = Pi.single j 1 ∧ β = Pi.single j 1 then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => ite_eq_right (fun h => by
              have hle : α j + β j ≤ d_levi :=
                Finset.single_le_sum (f := fun x => α x + β x) (fun _ _ => Nat.zero_le _) hj
              have := congrFun h.1 j
              simp at this
              omega)
          have hs2 : (∑ j ∈ leviSet,
              ((if (β j = 1 ∧ α j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
                then Poly.zcoeff P₀ α β else 0) +
               (if (α j = 1 ∧ β j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
                then Poly.zcoeff P₀ α β else 0))) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hle : α j + β j ≤ d_levi :=
                Finset.single_le_sum (f := fun x => α x + β x) (fun _ _ => Nat.zero_le _) hj
              rw [ite_eq_right (fun h => by have := h.1; omega),
                ite_eq_right (fun h => by have := h.1; omega), add_zero]
          rw [hs1, hs2]
          simp only [htp, ↓reduceIte, zero_add, add_zero]
        · by_cases hd1 : d_levi = 1
          · have hnot_tp : ¬ tailPred α β := fun h => by
              have h0 : d_levi = 0 := Finset.sum_eq_zero fun j hj => by
                obtain ⟨_, hjp⟩ := (Finset.mem_filter.mp hj).2
                have := h j hjp
                omega
              omega
            have hs1 : (∑ j ∈ leviSet, if α = Pi.single j 1 ∧ β = Pi.single j 1 then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => ite_eq_right (fun h => by
                have hle : α j + β j ≤ d_levi :=
                  Finset.single_le_sum (f := fun x => α x + β x) (fun _ _ => Nat.zero_le _) hj
                have h1 := congrFun h.1 j
                have h2 := congrFun h.2 j
                simp only [Pi.single_eq_same] at h1 h2
                omega)
            have hex : ∃ j₀ ∈ leviSet, α j₀ + β j₀ = 1 := by
              by_contra hnone
              push Not at hnone
              have h0 : d_levi = 0 := Finset.sum_eq_zero fun j hj => by
                have hle : α j + β j ≤ d_levi :=
                  Finset.single_le_sum (f := fun x => α x + β x) (fun _ _ => Nat.zero_le _) hj
                have hne := hnone j hj
                omega
              omega
            obtain ⟨j₀, hj₀_mem, hj₀_sum⟩ := hex
            have hrest : ∀ r : Fin n, r.val ≤ p → r ≠ j₀ → α r = 0 ∧ β r = 0 := by
              intro r hr hrj
              by_cases hr0 : r.val = 0
              · have hr_eq : r = i₀ := Fin.ext hr0; rwa [hr_eq]
              · have hr_mem : r ∈ leviSet := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ r, Nat.pos_of_ne_zero hr0, hr⟩
                have h2 := (Finset.add_sum_erase leviSet (fun j => α j + β j) hj₀_mem).symm
                have hle : α r + β r ≤ ∑ j ∈ leviSet.erase j₀, (α j + β j) :=
                  Finset.single_le_sum (f := fun j => α j + β j)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hrj, hr_mem⟩)
                have hd_eq : (∑ j ∈ leviSet, (α j + β j)) = 1 := hd1
                omega
            rw [hs1, ite_eq_right (fun h => absurd h hnot_tp), add_zero, zero_add]
            rw [Finset.sum_eq_single j₀]
            · rcases (by omega : (β j₀ = 1 ∧ α j₀ = 0) ∨ (α j₀ = 1 ∧ β j₀ = 0)) with
                ⟨hβ, hα⟩ | ⟨hα, hβ⟩
              · have hc1 : β j₀ = 1 ∧ α j₀ = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j₀ → α r = 0 ∧ β r = 0 :=
                  ⟨hβ, hα, hrest⟩
                have hnot2 : ¬(α j₀ = 1 ∧ β j₀ = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j₀ → α r = 0 ∧ β r = 0) :=
                  fun h => by have := h.1; omega
                split_ifs
                rw [add_zero]
              · have hc2 : α j₀ = 1 ∧ β j₀ = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j₀ → α r = 0 ∧ β r = 0 :=
                  ⟨hα, hβ, hrest⟩
                have hnot1 : ¬(β j₀ = 1 ∧ α j₀ = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j₀ → α r = 0 ∧ β r = 0) :=
                  fun h => by have := h.1; omega
                split_ifs
                rw [zero_add]
            · intro j hj hjj₀
              have h0 : α j = 0 ∧ β j = 0 :=
                hrest j ((Finset.mem_filter.mp hj).2).2 hjj₀
              have hn1 : ¬(β j = 1 ∧ α j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0) :=
                fun h => by have := h.1; omega
              have hn2 : ¬(α j = 1 ∧ β j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0) :=
                fun h => by have := h.1; omega
              rw [ite_eq_right hn1, ite_eq_right hn2, add_zero]
            · intro hnot; exact False.elim (hnot hj₀_mem)
          · have hd2 : 2 ≤ d_levi := by omega
            have hnot_tp : ¬ tailPred α β := fun h => by
              have h0 : d_levi = 0 := Finset.sum_eq_zero fun j hj => by
                obtain ⟨_, hjp⟩ := (Finset.mem_filter.mp hj).2
                have := h j hjp
                omega
              omega
            have hs2 : (∑ j ∈ leviSet,
                ((if (β j = 1 ∧ α j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
                  then Poly.zcoeff P₀ α β else 0) +
                 (if (α j = 1 ∧ β j = 0 ∧ ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0)
                  then Poly.zcoeff P₀ α β else 0))) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hsum_bd : ∀ (h : ∀ r : Fin n, r.val ≤ p → r ≠ j → α r = 0 ∧ β r = 0),
                    α j + β j = d_levi := fun h => by
                  dsimp only [d_levi]
                  rw [Finset.sum_eq_single j]
                  · intro r hr hrj
                    obtain ⟨_, hrp⟩ := (Finset.mem_filter.mp hr).2
                    have := h r hrp hrj
                    omega
                  · intro hnot; exact False.elim (hnot hj)
                rw [ite_eq_right (fun h => by have := hsum_bd h.2.2; omega),
                  ite_eq_right (fun h => by have := hsum_bd h.2.2; omega), add_zero]
            rw [ite_eq_right (fun h => absurd h hnot_tp), hs2, add_zero, add_zero]
            by_cases hex_diag : ∃ j ∈ leviSet, α = Pi.single j 1 ∧ β = Pi.single j 1
            · obtain ⟨j₀, hj₀_mem, rfl, rfl⟩ := hex_diag
              obtain ⟨hj1, hjp⟩ := (Finset.mem_filter.mp hj₀_mem).2
              rw [step2.2.2.1 j₀ j₀ hj1 hjp hj1 hjp]
              simp only [↓reduceIte]
              rw [Finset.sum_eq_single j₀]
              · simp
              · intro j _ hjj₀
                refine ite_eq_right (fun h => hjj₀ ?_)
                have h1 := congrFun h.1 j
                simp [Pi.single_apply, eq_comm] at h1
                exact h1.symm
              · intro hnot; exact False.elim (hnot hj₀_mem)
            · have hs1 : (∑ j ∈ leviSet,
                  if α = Pi.single j 1 ∧ β = Pi.single j 1 then (1 : ℂ) else 0) = 0 :=
                Finset.sum_eq_zero fun j hj =>
                  ite_eq_right (fun h => hex_diag ⟨j, hj, h.1, h.2⟩)
              rw [hs1]
              by_contra hne
              have hwt : wt μ α β = 1 := (C84.mem_Hclass_iff.mp step1.1) α β hne
              have hlevi_le : (d_levi : ℝ) * (1 / 2) ≤ wt μ α β := by
                unfold wt
                dsimp only [d_levi]
                rw [Nat.cast_sum, Finset.sum_mul]
                have hsub : leviSet ⊆ Finset.univ := Finset.filter_subset _ _
                refine le_trans (Finset.sum_le_sum fun j hj => ?_)
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
                    mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ_pos r).le)
                obtain ⟨hj1, hjp⟩ := (Finset.mem_filter.mp hj).2
                rw [(step0_weights.2.1 j hj1 hjp).2, Nat.cast_add]
              rw [hwt] at hlevi_le
              have hd_le2 : d_levi ≤ 2 := by
                have : (d_levi : ℝ) ≤ 2 := by linarith
                exact_mod_cast this
              have hd_eq2 : d_levi = 2 := by omega
              have hrest_zero : ∀ r : Fin n, r ∉ leviSet → α r = 0 ∧ β r = 0 := by
                intro r hr
                have hsplit_wt : wt μ α β =
                    (∑ j ∈ leviSet, ((α j : ℝ) + (β j : ℝ)) * μ j) +
                    ∑ s ∈ Finset.univ \ leviSet, ((α s : ℝ) + (β s : ℝ)) * μ s := by
                  unfold wt
                  rw [← Finset.sum_sdiff (Finset.filter_subset _ Finset.univ : leviSet ⊆ Finset.univ)]
                  ring
                have hlevi_wt : (∑ j ∈ leviSet, ((α j : ℝ) + (β j : ℝ)) * μ j) = 1 := by
                  have : (∑ j ∈ leviSet, ((α j : ℝ) + (β j : ℝ)) * μ j) =
                      (d_levi : ℝ) * (1 / 2) := by
                    dsimp only [d_levi]
                    rw [Nat.cast_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j hj => ?_
                    obtain ⟨hj1, hjp⟩ := (Finset.mem_filter.mp hj).2
                    rw [(step0_weights.2.1 j hj1 hjp).2, Nat.cast_add]
                  rw [this, hd_eq2]
                  norm_num
                have hsdiff_zero : ∀ s ∈ Finset.univ \ leviSet,
                    ((α s : ℝ) + (β s : ℝ)) * μ s = 0 := by
                  refine (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
                    mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                      (hμ_pos s).le).mp ?_
                  linarith [hwt, hsplit_wt, hlevi_wt]
                have hmul0 := hsdiff_zero r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩)
                have hsum0 : (α r : ℝ) + (β r : ℝ) = 0 :=
                  (mul_eq_zero.mp hmul0).resolve_right (hμ_pos r).ne'
                have hnat : α r + β r = 0 := by
                  exact_mod_cast (by simpa [Nat.cast_add] using hsum0 : ((α r + β r : ℕ) : ℝ) = 0)
                omega
              have htot2 : midxAbs α + midxAbs β = 2 := by
                have hsum_all : (∑ r : Fin n, (α r + β r)) = d_levi := by
                  dsimp only [d_levi]
                  rw [← Finset.sum_sdiff (Finset.filter_subset _ Finset.univ : leviSet ⊆ Finset.univ)]
                  have hs0 : (∑ s ∈ Finset.univ \ leviSet, (α s + β s)) = 0 :=
                    Finset.sum_eq_zero fun s hs => by
                      have := hrest_zero s (Finset.mem_sdiff.mp hs).2
                      omega
                  rw [hs0, zero_add]
                unfold midxAbs
                rw [← Finset.sum_add_distrib, hsum_all, hd_eq2]
              rcases (by omega : midxAbs α = 2 ∨ midxAbs α = 0 ∨ (midxAbs α = 1 ∧ midxAbs β = 1)) with
                hα2 | hα0 | ⟨hα1, hβ1⟩
              · have hβ0 : β = 0 := funext fun r => by
                  have hle : β r ≤ midxAbs β :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                  simp only [Pi.zero_apply]
                  omega
                subst hβ0
                exact hne (step2.1 α hi0_eq.1 hwt)
              · have hα0' : α = 0 := funext fun r => by
                  have hle : α r ≤ midxAbs α :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                  simp only [Pi.zero_apply]
                  omega
                subst hα0'
                exact hne (step2.2.1 β hi0_eq.2 hwt)
              · have hex_a : ∃ j : Fin n, α = Pi.single j 1 := by
                  have hne_a : ∃ j : Fin n, 0 < α j := by
                    by_contra hall
                    push Not at hall
                    have : midxAbs α = 0 := Finset.sum_eq_zero fun r _ => by
                      have := hall r; omega
                    omega
                  obtain ⟨j, hjpos⟩ := hne_a
                  refine ⟨j, funext fun r => ?_⟩
                  by_cases hrj : r = j
                  · subst hrj
                    have hle : α r ≤ midxAbs α :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                    simp; omega
                  · have h2 := (Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)).symm
                    have hle : α r ≤ ∑ s ∈ Finset.univ.erase j, α s :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                        (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩)
                    have ha_eq : (∑ s : Fin n, α s) = 1 := hα1
                    simp only [Pi.single_eq_of_ne hrj]
                    omega
                have hex_b : ∃ k : Fin n, β = Pi.single k 1 := by
                  have hne_b : ∃ k : Fin n, 0 < β k := by
                    by_contra hall
                    push Not at hall
                    have : midxAbs β = 0 := Finset.sum_eq_zero fun r _ => by
                      have := hall r; omega
                    omega
                  obtain ⟨k, hkpos⟩ := hne_b
                  refine ⟨k, funext fun r => ?_⟩
                  by_cases hrk : r = k
                  · subst hrk
                    have hle : β r ≤ midxAbs β :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                    simp; omega
                  · have h2 := (Finset.add_sum_erase Finset.univ β (Finset.mem_univ k)).symm
                    have hle : β r ≤ ∑ s ∈ Finset.univ.erase k, β s :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                        (Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ r⟩)
                    have hb_eq : (∑ s : Fin n, β s) = 1 := hβ1
                    simp only [Pi.single_eq_of_ne hrk]
                    omega
                obtain ⟨j, rfl⟩ := hex_a
                obtain ⟨k, rfl⟩ := hex_b
                have hj_mem : j ∈ leviSet := by
                  by_contra hnot
                  have := (hrest_zero j hnot).1
                  simp at this
                have hk_mem : k ∈ leviSet := by
                  by_contra hnot
                  have := (hrest_zero k hnot).2
                  simp at this
                obtain ⟨hj1, hjp⟩ := (Finset.mem_filter.mp hj_mem).2
                obtain ⟨hk1, hkp⟩ := (Finset.mem_filter.mp hk_mem).2
                have hjk_ne : j ≠ k := fun h => hex_diag ⟨j, hj_mem, rfl, h ▸ rfl⟩
                have h0 := step2.2.2.1 j k hj1 hjp hk1 hkp
                rw [ite_eq_right (fun h => hjk_ne h)] at h0
                exact hne h0
    refine ⟨f, fun j hjp => ⟨hf_nopure j hjp, hf_dep j hjp⟩, hf0_H, hfj_H, hf0_im, ?_⟩
    intro w
    have hS0_re : S_star i₀ w = (Poly.toFn P₀ w).re := rfl
    rw [hS0_re, hP0_decomp]
    dsimp only [P_rhs]
    simp only [Poly.toFn_add, Poly.toFn_sum, Poly.toFn_mul, Poly.toFn_z, Poly.toFn_zbar,
      Poly.toFn_conjPoly]
    rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_sum]
    have h_i0 : (w i₀ + conj (w i₀)).re = 2 * (w i₀).re := by simp; ring
    have h_quad : (∑ j ∈ leviSet, (w j * conj (w j)).re) =
        ∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then ‖w j‖ ^ 2 else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      · simp
    have h_cross : (∑ j ∈ leviSet, (conj (w j) * Poly.toFn (f j) w + w j * conj (Poly.toFn (f j) w)).re) =
        ∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then
          2 * (w j * conj (Poly.toFn (f j) w)).re else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · simp [Complex.add_re, Complex.mul_re]; ring
      · simp
    rw [h_i0, h_quad, h_cross]
  -- Step 4: (2) Structure of S*_i for p + 2 ≤ i ≤ v
  obtain ⟨Rk, hRk_sm, hSi_eq, hRk_via, hRk_vib⟩ := hS3_Rk
  have step4 :
      ∃ R_star : Fin n → Poly (Fin n),
        ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          R_star i ∈ hclassList n Λ_ext (listRecip n Λ_ext i) ∧
          C84.W2.WithoutPureTerms (R_star i) ∧
          (∀ w : Cn n, (Poly.toFn (R_star i) w).im = 0) ∧
          (∀ (α β : Fin n → ℕ), Poly.zcoeff (R_star i) α β ≠ 0 →
            ∀ r : Fin n, α r + β r ≠ 0 →
              tildeLambdaVec n Λ_ext i < tildeLambdaVec n Λ_ext r) ∧
          (tildeLambdaVec n Λ_ext i =
              Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) →
            R_star i = 0) ∧
          ∀ w : Cn n,
            S_star i w =
              2 * (w i +
                ∑ j ∈ (Finset.univ : Finset (Fin n)).filter
                  (fun j => p + 1 ≤ j.val ∧ j.val < i.val ∧
                    tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i),
                  dz j (cplx (S_sys i)) 0 * w j).re +
              (Poly.toFn (R_star i) w).re := by
    let degGe2 : (Fin n → ℕ) → (Fin n → ℕ) → Prop :=
      fun α β => 2 ≤ midxAbs α + midxAbs β
    let P_of : Fin n → Poly (Fin n) := fun i => truncPolyList Λ_ext (μ i) (cplx (S_sys i))
    let R_star : Fin n → Poly (Fin n) := fun i => filterPoly (P_of i) degGe2
    refine ⟨R_star, ?_⟩
    intro i hi1 hiv
    have hPi_H : P_of i ∈ hclassList n Λ_ext (μ i) :=
      truncPoly_mem_Hclass μ (μ i) (cplx (S_sys i))
    have hRi_H : R_star i ∈ hclassList n Λ_ext (listRecip n Λ_ext i) :=
      filterPoly_mem_Hclass hPi_H degGe2
    have hRz : ∀ α β : Fin n → ℕ,
        Poly.zcoeff (R_star i) α β = if degGe2 α β then Poly.zcoeff (P_of i) α β else 0 := by
      intro α β
      convert zcoeff_filterPoly (P_of i) degGe2 α β
    have hPi_conj : ∀ α β : Fin n → ℕ, Poly.zcoeff (P_of i) β α = conj (Poly.zcoeff (P_of i) α β) := by
      intro α β
      have hconj_fn : (fun z : Cn n => conj (cplx (S_sys i) z)) = cplx (S_sys i) := by
        funext z; simp [cplx]
      have hmem := hS8_s i (Or.inr ⟨hi1, hiv⟩)
      have hconjP := (hRules.1 hmem).2.2.2.1
      rw [hconj_fn] at hconjP
      have hPic : P_of i = Poly.conjPoly (P_of i) := by
        simpa [P_of] using hconjP
      conv_lhs => rw [hPic]
      exact Poly.zcoeff_conjPoly (P_of i) β α
    have hRi_im : ∀ w : Cn n, (Poly.toFn (R_star i) w).im = 0 := by
      apply toFn_im_eq_zero_of_conj_symm
      intro α β
      rw [hRz β α, hRz α β]
      have hsym : degGe2 β α ↔ degGe2 α β := by
        dsimp only [degGe2]
        rw [add_comm (midxAbs β) (midxAbs α)]
      by_cases hdeg : degGe2 α β
      · have hdeg_b : degGe2 β α := hsym.mpr hdeg
        simp only [hdeg, hdeg_b, ↓reduceIte]
        exact hPi_conj α β
      · have hdeg_nb : ¬ degGe2 β α := fun h => hdeg (hsym.mp h)
        simp only [hdeg, hdeg_nb, ↓reduceIte, map_zero]
    have hwt_rise : ∀ (α β : Fin n → ℕ), Poly.zcoeff (R_star i) α β ≠ 0 →
        ∀ r : Fin n, α r + β r ≠ 0 → tildeLambdaVec n Λ_ext i < tildeLambdaVec n Λ_ext r := by
      intro α β hne r hr_pos
      rw [hRz α β] at hne
      split_ifs at hne with hdeg
      · have hwt : wt μ α β = μ i := (C84.mem_Hclass_iff.mp hPi_H) α β hne
        have hdiff_pos : 0 < wt μ α β - μ r := by
          have hr1 : 1 ≤ α r + β r := Nat.pos_of_ne_zero hr_pos
          have hwt_split : wt μ α β - μ r =
              ((α r + β r - 1 : ℕ) : ℝ) * μ r +
                ∑ s ∈ Finset.univ.erase r, ((α s + β s : ℕ) : ℝ) * μ s := by
            unfold wt
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
            have hcast : ((α r + β r - 1 : ℕ) : ℝ) = (α r : ℝ) + (β r : ℝ) - 1 := by
              rw [Nat.cast_sub hr1, Nat.cast_add, Nat.cast_one]
            rw [hcast]
            simp_rw [Nat.cast_add, add_mul]
            ring
          rw [hwt_split]
          by_cases hr2 : 2 ≤ α r + β r
          · have h1 : (1 : ℝ) ≤ ((α r + β r - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ α r + β r - 1)
            have hpos1 : 0 < ((α r + β r - 1 : ℕ) : ℝ) * μ r :=
              mul_pos (lt_of_lt_of_le zero_lt_one h1) (hμ_pos r)
            have hnn2 : 0 ≤ ∑ s ∈ Finset.univ.erase r, ((α s + β s : ℕ) : ℝ) * μ s :=
              Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hμ_pos s).le
            linarith
          · have hr_eq1 : α r + β r = 1 := by omega
            have hsum_rest_pos : 1 ≤ ∑ s ∈ Finset.univ.erase r, (α s + β s) := by
              have hsum_all : (∑ s : Fin n, (α s + β s)) = midxAbs α + midxAbs β := by
                unfold midxAbs
                rw [Finset.sum_add_distrib]
              have h2 := (Finset.add_sum_erase Finset.univ (fun s => α s + β s) (Finset.mem_univ r)).symm
              omega
            have hex_s : ∃ s ∈ Finset.univ.erase r, 1 ≤ α s + β s := by
              by_contra hnone
              push Not at hnone
              have h0 : (∑ s ∈ Finset.univ.erase r, (α s + β s)) = 0 :=
                Finset.sum_eq_zero fun s hs => by have := hnone s hs; omega
              omega
            obtain ⟨s, hs_mem, hs_pos⟩ := hex_s
            have hs_r : (1 : ℝ) ≤ ((α s + β s : ℕ) : ℝ) := by exact_mod_cast hs_pos
            have hs_term : 0 < ((α s + β s : ℕ) : ℝ) * μ s :=
              mul_pos (lt_of_lt_of_le zero_lt_one hs_r) (hμ_pos s)
            have hle_sum : ((α s + β s : ℕ) : ℝ) * μ s ≤
                ∑ t ∈ Finset.univ.erase r, ((α t + β t : ℕ) : ℝ) * μ t :=
              Finset.single_le_sum (f := fun t => ((α t + β t : ℕ) : ℝ) * μ t)
                (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hμ_pos t).le) hs_mem
            have hnn1 : 0 ≤ ((α r + β r - 1 : ℕ) : ℝ) * μ r :=
              mul_nonneg (Nat.cast_nonneg _) (hμ_pos r).le
            linarith
        have hμ_lt : μ r < μ i := by linarith
        have hne_list : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
        change listRecip n Λ_ext r < listRecip n Λ_ext i at hμ_lt
        rw [← inv_tildeLambdaVec_eq_listRecip hne_list r,
          ← inv_tildeLambdaVec_eq_listRecip hne_list i] at hμ_lt
        have hi_pos : 0 < tildeLambdaVec n Λ_ext i := tildeLambdaVec_pos_of_mem_GammaPrime hΛ_mem i
        exact (inv_lt_inv₀ (tildeLambdaVec_pos_of_mem_GammaPrime hΛ_mem r) hi_pos).mp hμ_lt
      · exact False.elim (hne rfl)
    have hQi_ev : cplx (S_sys i) =ᶠ[nhds 0] Poly.toFn (Poly.z i + Poly.zbar i) + cplx (Rk i) := by
      filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with w hw
      rw [cplx_apply, hSi_eq i hi1 hiv w hw]
      simp only [Pi.add_apply, cplx_apply, Poly.toFn_add, Poly.toFn_z, Poly.toFn_zbar]
      have h1 : ((2 * (w i).re : ℝ) : ℂ) = w i + conj (w i) := by
        apply Complex.ext <;> simp; ring
      rw [Complex.ofReal_add, h1]
    have hsm_Rk : SmoothNear (cplx (Rk i)) 0 :=
      SmoothNear.of_contDiffOn (hRk_sm i hi1 hiv).cplx isOpen_unitPolydisc zero_mem_unitPolydisc
    have hwirt_Si_eq : ∀ α β : Fin n → ℕ,
        wirt α β (cplx (S_sys i)) 0 =
          Poly.zcoeff (Poly.z i + Poly.zbar i) α β * ((midxFact α : ℂ) * (midxFact β : ℂ)) +
            wirt α β (cplx (Rk i)) 0 := by
      intro α β
      rw [wirt_congr_of_eventuallyEq α β hQi_ev,
        wirt_add α β (Poly.smoothNear_toFn (Poly.z i + Poly.zbar i) 0) hsm_Rk,
        Poly.wirt_toFn_zero]
    have hPi_zcoeff_eq : ∀ α β : Fin n → ℕ, wt μ α β = μ i →
        Poly.zcoeff (P_of i) α β =
          Poly.zcoeff (Poly.z i + Poly.zbar i) α β +
            wirt α β (cplx (Rk i)) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
      intro α β hwt
      change Poly.zcoeff (C84.pi μ (μ i) (cplx (S_sys i))) α β = _
      rw [C84.zcoeff_pi hμ_pos, ite_eq_left_of_eq_true _ _ (eq_true hwt), hwirt_Si_eq α β]
      have hfa : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
      have hfb : (midxFact β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos β).ne'
      have hfab : (midxFact α : ℂ) * (midxFact β : ℂ) ≠ 0 := mul_ne_zero hfa hfb
      field_simp [hfab]
    have hRi_nopure : C84.W2.WithoutPureTerms (R_star i) := by
      rw [C84.W2.withoutPureTerms_iff]
      intro α β hne
      have hne_copy := hne
      rw [hRz α β] at hne
      split_ifs at hne with hdeg
      · have hwt : wt μ α β = μ i := (C84.mem_Hclass_iff.mp hPi_H) α β hne
        have hhol_zero : ∀ γ : Fin n → ℕ,
            Poly.zcoeff (R_star i) γ 0 ≠ 0 → False := by
          intro γ hγ_ne
          have hγ_ne' := hγ_ne
          rw [hRz γ 0] at hγ_ne
          split_ifs at hγ_ne with hdeg_g
          · have hwt_g : wt μ γ 0 = μ i := (C84.mem_Hclass_iff.mp hPi_H) γ 0 hγ_ne
            have hγ_ge2 : 2 ≤ midxAbs γ := by
              have h0 : midxAbs (0 : Fin n → ℕ) = 0 := by simp [midxAbs]
              dsimp only [degGe2] at hdeg_g
              rw [h0, add_zero] at hdeg_g
              exact hdeg_g
            have hγ_le_T : midxAbs γ ≤ T := by
              have hsum_le : (midxAbs γ : ℝ) * (T : ℝ)⁻¹ ≤ wt μ γ 0 := by
                unfold wt midxAbs
                rw [Nat.cast_sum, Finset.sum_mul]
                refine Finset.sum_le_sum fun r _ => ?_
                simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
                exact mul_le_mul_of_nonneg_left (step0_weights.2.2.2.2.2 r) (Nat.cast_nonneg _)
              have hμi_le1 : μ i ≤ 1 := by
                have h3 : 3 ≤ tildeLambdaVec n Λ_ext i := step0_weights.2.2.1 i hi1
                have hne_list : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
                change listRecip n Λ_ext i ≤ 1
                rw [← inv_tildeLambdaVec_eq_listRecip hne_list i]
                have h1 : (1 : ℝ) ≤ tildeLambdaVec n Λ_ext i := by linarith
                exact inv_le_one_of_one_le₀ h1
              have hsum_le1 : (midxAbs γ : ℝ) * (T : ℝ)⁻¹ ≤ 1 := by linarith [hsum_le, hwt_g, hμi_le1]
              have hT_pos : (0 : ℝ) < (T : ℝ) := by
                exact_mod_cast (by have := step0_weights.2.2.2.2.1; omega : 0 < T)
              have hR : (midxAbs γ : ℝ) ≤ (T : ℝ) := by
                have hmul := mul_le_mul_of_nonneg_right hsum_le1 hT_pos.le
                rwa [mul_assoc, inv_mul_cancel₀ hT_pos.ne', mul_one, one_mul] at hmul
              exact_mod_cast hR
            have hγ_supp : ∀ m : Fin n, m ≤ i → γ m = 0 := by
              intro m hmi
              by_contra hm_ne
              have hlt := hwt_rise γ 0 hγ_ne' m (by simp [hm_ne])
              have hle : tildeLambdaVec n Λ_ext m ≤ tildeLambdaVec n Λ_ext i := by
                have hi_len : i.val < Λ_ext.length := by rw [hΛ_len]; exact Nat.lt_succ_of_lt hiv
                have hm_len : m.val < Λ_ext.length :=
                  Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hmi) hi_len
                rw [tildeLambdaVec_of_lt Λ_ext hm_len, tildeLambdaVec_of_lt Λ_ext hi_len]
                by_cases hm0 : m.val = 0
                · have h0_pos : 0 < Λ_ext.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hm_len
                  have hm1 : Λ_ext[m.val]'hm_len = 1 := by simpa [hm0] using hΛ_mem.2.2.1 h0_pos
                  rw [hm1]
                  exact one_le_entry_of_mem_GammaPrime hΛ_mem i.val hi_len
                · exact mono_of_mem_GammaPrime hΛ_mem hm_len hi_len hmi
              linarith
            have hQ0 : Poly.zcoeff (Poly.z i + Poly.zbar i) γ 0 = 0 := by
              rw [Poly.zcoeff_add, zcoeff_z_aux, zcoeff_zbar_aux]
              have h1 : ¬(γ = Pi.single i 1 ∧ (0 : Fin n → ℕ) = 0) := fun h => by
                have := hγ_supp i le_rfl
                have := congrFun h.1 i
                simp at this
                omega
              have h2 : ¬(γ = 0 ∧ (0 : Fin n → ℕ) = Pi.single i 1) := fun h => by
                have := congrFun h.2 i
                simp at this
              rw [ite_eq_right (fun h => absurd h h1), ite_eq_right (fun h => absurd h h2), add_zero]
            have hRk0 : wirt γ 0 (cplx (Rk i)) 0 = 0 :=
              hRk_via i hi1 hiv γ (by omega) hγ_le_T hγ_supp
            rw [hPi_zcoeff_eq γ 0 hwt_g, hQ0, hRk0, zero_div, add_zero] at hγ_ne
            exact hγ_ne rfl
          · exact hγ_ne rfl
        constructor
        · rintro rfl
          exact False.elim (hhol_zero α hne_copy)
        · rintro rfl
          have hne_ba : Poly.zcoeff (R_star i) β 0 ≠ 0 := by
            rw [hRz β 0]
            have hdeg_b : degGe2 β 0 := by
              dsimp only [degGe2] at hdeg ⊢
              rw [add_comm]
              exact hdeg
            simp only [hdeg_b, ↓reduceIte]
            rw [hPi_conj 0 β]
            exact fun h => hne (by simpa using congrArg conj h)
          exact False.elim (hhol_zero β hne_ba)
      · exact False.elim (hne rfl)
    have hRi_top : tildeLambdaVec n Λ_ext i =
        Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v) → R_star i = 0 := by
      intro htop
      apply Poly.ext_coeff
      intro α β
      rw [Poly.zcoeff_zero]
      by_contra hne
      have hne' := hne
      rw [hRz α β] at hne'
      split_ifs at hne' with hdeg
      · have hpos_sum : 0 < midxAbs α + midxAbs β := by dsimp only [degGe2] at hdeg; omega
        have hex : ∃ r : Fin n, α r + β r ≠ 0 := by
          by_contra hall
          push Not at hall
          have h0 : midxAbs α + midxAbs β = 0 := by
            unfold midxAbs
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun r _ => hall r
          omega
        obtain ⟨r, hr⟩ := hex
        have hlt := hwt_rise α β hne r hr
        have hle := step0_weights.2.2.2.1 r
        linarith
      · exact hne' rfl
    let sameWtSet : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter
      fun j => p + 1 ≤ j.val ∧ j.val < i.val ∧ tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i
    let P_i_rhs : Poly (Fin n) :=
      (Poly.z i + Poly.zbar i) +
      (∑ j ∈ sameWtSet,
        (dz j (cplx (S_sys i)) 0 • Poly.z j + conj (dz j (cplx (S_sys i)) 0) • Poly.zbar j)) +
      R_star i
    have hPi_decomp : P_of i = P_i_rhs := by
      apply Poly.ext_coeff
      intro α β
      have h_rhs_coeff : Poly.zcoeff P_i_rhs α β =
          (if α = Pi.single i 1 ∧ β = 0 then 1 else 0) +
          (if α = 0 ∧ β = Pi.single i 1 then 1 else 0) +
          (∑ j ∈ sameWtSet,
            ((if α = Pi.single j 1 ∧ β = 0 then dz j (cplx (S_sys i)) 0 else 0) +
             (if α = 0 ∧ β = Pi.single j 1 then conj (dz j (cplx (S_sys i)) 0) else 0))) +
          Poly.zcoeff (R_star i) α β := by
        dsimp only [P_i_rhs]
        rw [Poly.zcoeff_add, Poly.zcoeff_add, Poly.zcoeff_add, zcoeff_z_aux, zcoeff_zbar_aux,
          zcoeff_sum_aux]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Poly.zcoeff_add, Poly.zcoeff_smul, Poly.zcoeff_smul, zcoeff_z_aux, zcoeff_zbar_aux]
        simp [mul_ite]
      rw [h_rhs_coeff]
      by_cases hdeg2 : 2 ≤ midxAbs α + midxAbs β
      · have h_n1 : ∀ j : Fin n, ¬(α = Pi.single j 1 ∧ β = 0) := fun j h => by
          have : midxAbs α + midxAbs β = 1 := by
            rw [h.1, h.2]
            simp [midxAbs]
          omega
        have h_n2 : ∀ j : Fin n, ¬(α = 0 ∧ β = Pi.single j 1) := fun j h => by
          have : midxAbs α + midxAbs β = 1 := by
            rw [h.1, h.2]
            simp [midxAbs]
          omega
        have hs0 : (∑ j ∈ sameWtSet,
            ((if α = Pi.single j 1 ∧ β = 0 then dz j (cplx (S_sys i)) 0 else 0) +
             (if α = 0 ∧ β = Pi.single j 1 then conj (dz j (cplx (S_sys i)) 0) else 0))) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [ite_eq_right (fun h => h_n1 j h), ite_eq_right (fun h => h_n2 j h), add_zero]
        rw [ite_eq_right (fun h => h_n1 i h), ite_eq_right (fun h => h_n2 i h), hs0,
          hRz α β]
        have hdeg2' : degGe2 α β := hdeg2
        simp only [hdeg2', ↓reduceIte, zero_add]
      · by_cases hdeg0 : midxAbs α + midxAbs β = 0
        · have hα0 : α = 0 := funext fun r => by
            have hle : α r ≤ midxAbs α :=
              Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            simp only [Pi.zero_apply]; omega
          have hβ0 : β = 0 := funext fun r => by
            have hle : β r ≤ midxAbs β :=
              Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            simp only [Pi.zero_apply]; omega
          subst hα0 hβ0
          have hPi0 : Poly.zcoeff (P_of i) 0 0 = 0 := by
            by_contra hne
            have hwt := (C84.mem_Hclass_iff.mp hPi_H) 0 0 hne
            rw [wt_zero] at hwt
            exact (hμ_pos i).ne' hwt.symm
          have h_n1 : ∀ j : Fin n, ¬((0 : Fin n → ℕ) = Pi.single j 1 ∧ (0 : Fin n → ℕ) = 0) :=
            fun j h => by have := congrFun h.1 j; simp at this
          have h_n2 : ∀ j : Fin n, ¬((0 : Fin n → ℕ) = 0 ∧ (0 : Fin n → ℕ) = Pi.single j 1) :=
            fun j h => by have := congrFun h.2 j; simp at this
          have hndeg : ¬ degGe2 (0 : Fin n → ℕ) (0 : Fin n → ℕ) := by
            simp [degGe2, midxAbs]
          have hs0 : (∑ j ∈ sameWtSet,
              ((if (0 : Fin n → ℕ) = Pi.single j 1 ∧ (0 : Fin n → ℕ) = 0 then dz j (cplx (S_sys i)) 0 else 0) +
               (if (0 : Fin n → ℕ) = 0 ∧ (0 : Fin n → ℕ) = Pi.single j 1 then conj (dz j (cplx (S_sys i)) 0) else 0))) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              rw [ite_eq_right (h_n1 j), ite_eq_right (h_n2 j), add_zero]
          rw [hPi0, hRz 0 0, hs0, ite_eq_right hndeg, ite_eq_right (h_n1 i), ite_eq_right (h_n2 i)]
          norm_num
        · have hdeg1 : midxAbs α + midxAbs β = 1 := by omega
          have hndeg : ¬ degGe2 α β := by dsimp only [degGe2]; omega
          rw [hRz α β, ite_eq_right hndeg, add_zero]
          have hdz_i : dz i (cplx (S_sys i)) 0 = 1 := by
            rw [← wirt_single_zero_aux i (cplx (S_sys i)), hwirt_Si_eq (Pi.single i 1) 0,
              Poly.zcoeff_add, zcoeff_z_aux, zcoeff_zbar_aux,
              midxFact_single_one_aux i, midxFact_zero_aux]
            have hne_bar : ¬((Pi.single i 1 : Fin n → ℕ) = 0 ∧ (0 : Fin n → ℕ) = Pi.single i 1) :=
              fun h => by have := congrFun h.1 i; simp at this
            have hRk_i : wirt (Pi.single i 1) 0 (cplx (Rk i)) 0 = 0 := by
              rw [wirt_single_zero_aux]; exact hRk_vib i hi1 hiv
            rw [ite_eq_right hne_bar, hRk_i]
            split_ifs with h
            · norm_num
            · exact False.elim (h ⟨rfl, rfl⟩)
          have hdz_gt : ∀ j : Fin n, i < j → dz j (cplx (S_sys i)) 0 = 0 := by
            intro j hij
            rw [← wirt_single_zero_aux j (cplx (S_sys i)), hwirt_Si_eq (Pi.single j 1) 0,
              Poly.zcoeff_add, zcoeff_z_aux, zcoeff_zbar_aux]
            have hne_i : ¬((Pi.single j 1 : Fin n → ℕ) = Pi.single i 1 ∧ (0 : Fin n → ℕ) = 0) :=
              fun h => by have := congrFun h.1 j; simp [hij.ne'] at this
            have hne_bar : ¬((Pi.single j 1 : Fin n → ℕ) = 0 ∧ (0 : Fin n → ℕ) = Pi.single i 1) :=
              fun h => by have := congrFun h.1 j; simp at this
            have hRk_j : wirt (Pi.single j 1) 0 (cplx (Rk i)) 0 = 0 := by
              refine hRk_via i hi1 hiv (Pi.single j 1) ?_ ?_ ?_
              · rw [midxAbs_single_one_aux]
              · have hT3 := step0_weights.2.2.2.2.1; rw [midxAbs_single_one_aux]; omega
              · intro m hmi
                simp [ne_of_lt (lt_of_le_of_lt hmi hij)]
            rw [ite_eq_right hne_i, ite_eq_right hne_bar, add_zero, zero_mul, zero_add, hRk_j]
          have hPi_single : ∀ j : Fin n,
              Poly.zcoeff (P_of i) (Pi.single j 1) 0 =
                if tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i then
                  dz j (cplx (S_sys i)) 0 else 0 := by
            intro j
            have hne_list : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
            have hwt_j : wt μ (Pi.single j 1) 0 = μ j := by
              unfold wt
              rw [Finset.sum_eq_single j]
              · simp
              · intro r _ hr; simp [Pi.single_eq_of_ne hr]
              · intro hj; exact False.elim (hj (Finset.mem_univ j))
            have hwt_iff : wt μ (Pi.single j 1) 0 = μ i ↔
                tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i := by
              rw [hwt_j]
              change listRecip n Λ_ext j = listRecip n Λ_ext i ↔ _
              rw [← inv_tildeLambdaVec_eq_listRecip hne_list j,
                ← inv_tildeLambdaVec_eq_listRecip hne_list i, inv_inj]
            by_cases hlam : tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i
            · simp only [hlam, ↓reduceIte]
              change Poly.zcoeff (C84.pi μ (μ i) (cplx (S_sys i))) (Pi.single j 1) 0 = _
              rw [C84.zcoeff_pi hμ_pos]
              split_ifs with hwt
              · simp [wirt_single_zero_aux, midxFact_single_one_aux]
              · exact False.elim (hwt (hwt_iff.mpr hlam))
            · simp only [hlam, ↓reduceIte]
              change Poly.zcoeff (C84.pi μ (μ i) (cplx (S_sys i))) (Pi.single j 1) 0 = 0
              rw [C84.zcoeff_pi hμ_pos]
              have hwt_ne : wt μ (Pi.single j 1) 0 ≠ μ i := fun h => hlam (hwt_iff.mp h)
              exact ite_eq_right hwt_ne
          rcases (by omega : (midxAbs α = 1 ∧ midxAbs β = 0) ∨ (midxAbs α = 0 ∧ midxAbs β = 1)) with
            ⟨hα1, hβ0⟩ | ⟨hα0, hβ1⟩
          · have hβ_eq : β = 0 := funext fun r => by
              have hle : β r ≤ midxAbs β :=
                Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
              simp only [Pi.zero_apply]; omega
            subst hβ_eq
            obtain ⟨j, rfl⟩ := midxAbs_eq_one_exists_aux hα1
            have h_nbar : ∀ k : Fin n, ¬((Pi.single j 1 : Fin n → ℕ) = 0 ∧ (0 : Fin n → ℕ) = Pi.single k 1) :=
              fun k h => by have := congrFun h.1 j; simp at this
            have h_single_eq : ∀ k : Fin n, (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 ↔ j = k := by
              intro k
              constructor
              · intro h
                by_contra hjk
                have := congrFun h j
                simp [Pi.single_eq_of_ne hjk] at this
              · rintro rfl; rfl
            rw [hPi_single j, ite_eq_right (h_nbar i), add_zero]
            by_cases hji : j = i
            · subst hji
              have hs0 : (∑ k ∈ sameWtSet,
                  ((if (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 ∧ (0 : Fin n → ℕ) = 0 then
                      dz k (cplx (S_sys j)) 0 else 0) +
                   (if (Pi.single j 1 : Fin n → ℕ) = 0 ∧ (0 : Fin n → ℕ) = Pi.single k 1 then
                      conj (dz k (cplx (S_sys j)) 0) else 0))) = 0 :=
                Finset.sum_eq_zero fun k hk => by
                  have hlt : k.val < j.val := ((Finset.mem_filter.mp hk).2).2.1
                  have hne : k ≠ j := fun h => by subst h; omega
                  have hne1 : ¬((Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 ∧ (0 : Fin n → ℕ) = 0) :=
                    fun h => hne ((h_single_eq k).mp h.1).symm
                  rw [ite_eq_right hne1, ite_eq_right (h_nbar k), add_zero]
              rw [hs0, hdz_i]
              split_ifs with h1 h2
              · norm_num
              · exact False.elim (h2 ⟨rfl, rfl⟩)
              · exact False.elim (h1 rfl)
              · exact False.elim (h1 rfl)
            · have hne_ji : ¬((Pi.single j 1 : Fin n → ℕ) = Pi.single i 1 ∧ (0 : Fin n → ℕ) = 0) :=
                fun h => hji ((h_single_eq i).mp h.1)
              rw [ite_eq_right hne_ji, zero_add]
              by_cases hmem : j ∈ sameWtSet
              · have hlam_j := ((Finset.mem_filter.mp hmem).2).2.2
                have hrhs : (if tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i then
                    dz j (cplx (S_sys i)) 0 else 0) = dz j (cplx (S_sys i)) 0 := by
                  simp [hlam_j]
                rw [hrhs]
                rw [Finset.sum_eq_single j]
                · rw [ite_eq_right (h_nbar j), add_zero]
                  split_ifs with hself
                  · rfl
                  · exact False.elim (hself ⟨rfl, rfl⟩)
                · intro k _ hkj
                  have hne1 : ¬((Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 ∧ (0 : Fin n → ℕ) = 0) :=
                    fun h => hkj ((h_single_eq k).mp h.1).symm
                  rw [ite_eq_right hne1, ite_eq_right (h_nbar k), add_zero]
                · intro hnot; exact False.elim (hnot hmem)
              · have hs0 : (∑ k ∈ sameWtSet,
                    ((if (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 ∧ (0 : Fin n → ℕ) = 0 then
                        dz k (cplx (S_sys i)) 0 else 0) +
                     (if (Pi.single j 1 : Fin n → ℕ) = 0 ∧ (0 : Fin n → ℕ) = Pi.single k 1 then
                        conj (dz k (cplx (S_sys i)) 0) else 0))) = 0 :=
                  Finset.sum_eq_zero fun k hk => by
                    have hkj : k ≠ j := fun h => hmem (h ▸ hk)
                    have hne1 : ¬((Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 ∧ (0 : Fin n → ℕ) = 0) :=
                      fun h => hkj ((h_single_eq k).mp h.1).symm
                    rw [ite_eq_right hne1, ite_eq_right (h_nbar k), add_zero]
                rw [hs0]
                by_cases hlam : tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i
                · simp only [hlam, ↓reduceIte]
                  have hge_p1 : p + 1 ≤ j.val := by
                    by_contra hlt_p
                    have hj_le_p : j.val ≤ p := by omega
                    have hi3 : 3 ≤ tildeLambdaVec n Λ_ext i := step0_weights.2.2.1 i hi1
                    by_cases hj0 : j.val = 0
                    · have hne_list : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
                      have hj_eq : j = i₀ := Fin.ext hj0
                      have hj1' : tildeLambdaVec n Λ_ext i₀ = 1 := by
                        have h0_len : i₀.val < Λ_ext.length := by rw [hΛ_len]; exact Nat.succ_pos v
                        rw [tildeLambdaVec_of_lt Λ_ext h0_len]
                        exact hΛ_mem.2.2.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) h0_len)
                      rw [hj_eq, hj1'] at hlam
                      linarith
                    · have hj2 := (step0_weights.2.1 j (Nat.pos_of_ne_zero hj0) hj_le_p).1
                      linarith
                  have hij : i < j := by
                    have : ¬(j.val < i.val) := fun hjlt =>
                      hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge_p1, hjlt, hlam⟩)
                    exact Fin.lt_def.mpr (by omega : i.val < j.val)
                  exact hdz_gt j hij
                · exact ite_eq_right hlam
          · have hα_eq : α = 0 := funext fun r => by
              have hle : α r ≤ midxAbs α :=
                Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
              simp only [Pi.zero_apply]; omega
            subst hα_eq
            obtain ⟨j, rfl⟩ := midxAbs_eq_one_exists_aux hβ1
            have h_nhol : ∀ k : Fin n, ¬((0 : Fin n → ℕ) = Pi.single k 1 ∧ (Pi.single j 1 : Fin n → ℕ) = 0) :=
              fun k h => by have := congrFun h.2 j; simp at this
            have h_single_eq : ∀ k : Fin n, (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 ↔ j = k := by
              intro k
              constructor
              · intro h
                by_contra hjk
                have := congrFun h j
                simp [Pi.single_eq_of_ne hjk] at this
              · rintro rfl; rfl
            rw [hPi_conj (Pi.single j 1) 0, hPi_single j, ite_eq_right (h_nhol i), zero_add]
            by_cases hji : j = i
            · subst hji
              have hs0 : (∑ k ∈ sameWtSet,
                  ((if (0 : Fin n → ℕ) = Pi.single k 1 ∧ (Pi.single j 1 : Fin n → ℕ) = 0 then
                      dz k (cplx (S_sys j)) 0 else 0) +
                   (if (0 : Fin n → ℕ) = 0 ∧ (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 then
                      conj (dz k (cplx (S_sys j)) 0) else 0))) = 0 :=
                Finset.sum_eq_zero fun k hk => by
                  have hlt : k.val < j.val := ((Finset.mem_filter.mp hk).2).2.1
                  have hne : k ≠ j := fun h => by subst h; omega
                  have hne2 : ¬((0 : Fin n → ℕ) = 0 ∧ (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1) :=
                    fun h => hne ((h_single_eq k).mp h.2).symm
                  rw [ite_eq_right (h_nhol k), ite_eq_right hne2, add_zero]
              rw [hs0, hdz_i]
              split_ifs with h1 h2
              · simp
              · exact False.elim (h2 ⟨rfl, rfl⟩)
              · exact False.elim (h1 rfl)
              · exact False.elim (h1 rfl)
            · have hne_ji : ¬((0 : Fin n → ℕ) = 0 ∧ (Pi.single j 1 : Fin n → ℕ) = Pi.single i 1) :=
                fun h => hji ((h_single_eq i).mp h.2)
              rw [ite_eq_right hne_ji, zero_add]
              by_cases hmem : j ∈ sameWtSet
              · have hlam_j := ((Finset.mem_filter.mp hmem).2).2.2
                have hrhs : (if tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i then
                    dz j (cplx (S_sys i)) 0 else 0) = dz j (cplx (S_sys i)) 0 := by
                  simp [hlam_j]
                rw [hrhs]
                rw [Finset.sum_eq_single j]
                · rw [ite_eq_right (h_nhol j), zero_add]
                  split_ifs with hself
                  · rfl
                  · exact False.elim (hself ⟨rfl, rfl⟩)
                · intro k _ hkj
                  have hne2 : ¬((0 : Fin n → ℕ) = 0 ∧ (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1) :=
                    fun h => hkj ((h_single_eq k).mp h.2).symm
                  rw [ite_eq_right (h_nhol k), ite_eq_right hne2, add_zero]
                · intro hnot; exact False.elim (hnot hmem)
              · have hs0 : (∑ k ∈ sameWtSet,
                    ((if (0 : Fin n → ℕ) = Pi.single k 1 ∧ (Pi.single j 1 : Fin n → ℕ) = 0 then
                        dz k (cplx (S_sys i)) 0 else 0) +
                     (if (0 : Fin n → ℕ) = 0 ∧ (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 then
                        conj (dz k (cplx (S_sys i)) 0) else 0))) = 0 :=
                  Finset.sum_eq_zero fun k hk => by
                    have hkj : k ≠ j := fun h => hmem (h ▸ hk)
                    have hne2 : ¬((0 : Fin n → ℕ) = 0 ∧ (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1) :=
                      fun h => hkj ((h_single_eq k).mp h.2).symm
                    rw [ite_eq_right (h_nhol k), ite_eq_right hne2, add_zero]
                rw [hs0]
                by_cases hlam : tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i
                · simp only [hlam, ↓reduceIte]
                  have hge_p1 : p + 1 ≤ j.val := by
                    by_contra hlt_p
                    have hj_le_p : j.val ≤ p := by omega
                    have hi3 : 3 ≤ tildeLambdaVec n Λ_ext i := step0_weights.2.2.1 i hi1
                    by_cases hj0 : j.val = 0
                    · have hj_eq : j = i₀ := Fin.ext hj0
                      have hj1' : tildeLambdaVec n Λ_ext i₀ = 1 := by
                        have h0_len : i₀.val < Λ_ext.length := by rw [hΛ_len]; exact Nat.succ_pos v
                        rw [tildeLambdaVec_of_lt Λ_ext h0_len]
                        exact hΛ_mem.2.2.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) h0_len)
                      rw [hj_eq, hj1'] at hlam
                      linarith
                    · have hj2 := (step0_weights.2.1 j (Nat.pos_of_ne_zero hj0) hj_le_p).1
                      linarith
                  have hij : i < j := by
                    have : ¬(j.val < i.val) := fun hjlt =>
                      hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge_p1, hjlt, hlam⟩)
                    exact Fin.lt_def.mpr (by omega : i.val < j.val)
                  rw [hdz_gt j hij, map_zero]
                · rw [ite_eq_right hlam, map_zero]
    refine ⟨hRi_H, hRi_nopure, hRi_im, hwt_rise, hRi_top, ?_⟩
    intro w
    have hSi_re : S_star i w = (Poly.toFn (P_of i) w).re := rfl
    rw [hSi_re, hPi_decomp]
    dsimp only [P_i_rhs]
    simp only [Poly.toFn_add, Poly.toFn_sum, Poly.toFn_z, Poly.toFn_zbar, toFn_smul_aux]
    rw [Complex.add_re, Complex.add_re, Complex.re_sum]
    congr 1
    rw [Complex.add_re, Complex.add_re, Complex.re_sum, mul_add, Finset.mul_sum]
    have hi_re : (w.ofLp i).re + ((starRingEnd ℂ) (w.ofLp i)).re = 2 * (w.ofLp i).re := by
      simp; ring
    rw [hi_re]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change (dz j (cplx (S_sys i)) 0 * w.ofLp j +
        (starRingEnd ℂ) (dz j (cplx (S_sys i)) 0) * (starRingEnd ℂ) (w.ofLp j)).re =
      2 * (dz j (cplx (S_sys i)) 0 * w.ofLp j).re
    simp [Complex.mul_re]; ring
  -- Step 5: (3) Global identities for (S*, L*) on C^n via weightedRules and listWeight
  have step5 :
      ∀ w : Cn n,
        (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
          (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
          (L_star i).apply (cplx (S_star k)) w = 0) ∧
        (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
          CVField.ddbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol (L_star i)) (CVField.ofBar (L_star j)) w = 0) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
          CVField.ddbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol (L_star j)) (CVField.ofBar (L_star j)) w =
          CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (CVField.ofHol (L_sys j)) (CVField.ofBar (L_sys j)) 0) ∧
        (∀ (j k : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
          (L_star j).coeff k w = (L_sys j).coeff k 0) ∧
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          (L_star i).apply (cplx (S_star i)) w = (L_sys i).apply (cplx (S_sys i)) 0) ∧
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          C84.evalListDdbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (C84.Word.realize L_star (w_sys i)) w =
          C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
            (C84.Word.realize L_sys (w_sys i)) 0) ∧
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          S_star i w = C84.realPartChoice (useIm_sys i)
            (C84.evalListDdbar (cplx (S_star ⟨0, Nat.zero_lt_of_lt hvn⟩))
              (C84.Word.realize L_star (w_sys i).tail) w)) := by
    have hS_real' : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
        truncFn μ (μ i) (cplx (S_sys i)) = cplx (S_star i) :=
      fun i hi => (hS_real i hi).symm
    have hL_hol_mem : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
        CVField.ofHol (L_sys j) ∈ C84.Vclass μ (μ j) :=
      fun j hj1 hjv => C84.ofHol_mem_Vclass_iff.mpr (hS8_b j hj1 hjv)
    have hL_hol_trunc : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
        truncVF μ (μ j) (CVField.ofHol (L_sys j)) = CVField.ofHol (L_star j) := by
      intro j _ _
      apply CVField.ext
      · rfl
      · funext z
        apply Cn.ext
        intro k
        have hcb : (CVField.ofHol (L_sys j)).coeffBar k = 0 := by
          funext y; simp [CVField.coeffBar]
        change conj (truncFn μ (μ k - μ j) ((CVField.ofHol (L_sys j)).coeffBar k) z) = 0
        rw [hcb, truncFn_eq_zero_of_eventuallyEq_zero_aux hμ_pos _ Filter.EventuallyEq.rfl]
        simp
    have hL_bar_mem : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
        CVField.ofBar (L_sys j) ∈ C84.Vclass μ (μ j) := by
      intro j hj1 hjv k
      refine ⟨?_, ?_⟩
      · have h0 : (CVField.ofBar (L_sys j)).coeff k = 0 := by
          funext z; simp [CVField.coeff, CVField.ofBar]
        rw [h0]
        exact C84.zero_mem_Aclass μ (μ k - μ j)
      · have hcb : (CVField.ofBar (L_sys j)).coeffBar k = fun z => conj ((L_sys j).coeff k z) := by
          funext z; rfl
        rw [hcb]
        exact (hRules.1 (hS8_b j hj1 hjv k)).2.2.1
    have hL_bar_trunc : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
        truncVF μ (μ j) (CVField.ofBar (L_sys j)) = CVField.ofBar (L_star j) := by
      intro j hj1 hjv
      apply CVField.ext
      · funext z
        apply Cn.ext
        intro k
        have hc0 : (CVField.ofBar (L_sys j)).coeff k = 0 := by
          funext y; simp [CVField.coeff, CVField.ofBar]
        change truncFn μ (μ k - μ j) ((CVField.ofBar (L_sys j)).coeff k) z = 0
        rw [hc0, truncFn_eq_zero_of_eventuallyEq_zero_aux hμ_pos _ Filter.EventuallyEq.rfl]
        rfl
      · funext z
        apply Cn.ext
        intro k
        have hcb : (CVField.ofBar (L_sys j)).coeffBar k = fun y => conj ((L_sys j).coeff k y) := by
          funext y; rfl
        change conj (truncFn μ (μ k - μ j) ((CVField.ofBar (L_sys j)).coeffBar k) z) = (L_star j) z k
        rw [hcb, (hRules.1 (hS8_b j hj1 hjv k)).2.2.2.2]
        simp only [Complex.conj_conj]
        rfl
    have hofHol_apply : ∀ (L : VField n) (f : Cn n → ℂ) (w : Cn n),
        (CVField.ofHol L).apply f w = L.apply f w := by
      intro L f w
      unfold CVField.apply CVField.ofHol VField.applyBar
      simp
    have h5_1 : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
        (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
        ∀ w : Cn n, (L_star i).apply (cplx (S_star k)) w = 0 := by
      intro i k hi1 hiv hk hki w
      have hL_mem := hL_hol_mem i hi1 hiv
      have hSk_mem := hS8_s k hk
      have hd := (hRules.2.2.2.1 hSk_mem hL_mem).2
      have hev : (CVField.ofHol (L_sys i)).apply (cplx (S_sys k)) =ᶠ[nhds 0] 0 := by
        filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with z hz
        rw [hofHol_apply]
        exact hS5_tang i k hi1 hiv hk hki z hz
      have htrunc0 := truncFn_eq_zero_of_eventuallyEq_zero_aux hμ_pos (μ k - μ i) hev
      rw [htrunc0, hL_hol_trunc i hi1 hiv, hS_real' k hk] at hd
      have hd_w := congrFun hd w
      rw [hofHol_apply] at hd_w
      exact hd_w.symm
    have h5_2 : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
        ∀ w : Cn n, CVField.ddbar (cplx (S_star i₀))
          (CVField.ofHol (L_star i)) (CVField.ofBar (L_star j)) w = 0 := by
      intro i j hj1 hjp hi1 hiv hij w
      have hjv : j.val < v := by omega
      have hS0_mem := hS8_s i₀ (Or.inl rfl)
      have hLi := hL_hol_mem i hi1 hiv
      have hLj := hL_bar_mem j hj1 hjv
      have he := (hRules.2.2.2.2.1 hS0_mem hLi hLj (Or.inl rfl) (Or.inr rfl)).2
      have hev : CVField.ddbar (cplx (S_sys i₀))
          (CVField.ofHol (L_sys i)) (CVField.ofBar (L_sys j)) =ᶠ[nhds 0] 0 := by
        filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with z hz
        exact hS5_orth i j hj1 hjp hi1 hiv hij z hz
      have htrunc0 := truncFn_eq_zero_of_eventuallyEq_zero_aux hμ_pos (μ i₀ - μ i - μ j) hev
      rw [htrunc0, hL_hol_trunc i hi1 hiv, hL_bar_trunc j hj1 hjv, hS_real' i₀ (Or.inl rfl)] at he
      exact (congrFun he w).symm
    have h5_3 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        ∀ w : Cn n, CVField.ddbar (cplx (S_star i₀))
          (CVField.ofHol (L_star j)) (CVField.ofBar (L_star j)) w =
        CVField.ddbar (cplx (S_sys i₀))
          (CVField.ofHol (L_sys j)) (CVField.ofBar (L_sys j)) 0 := by
      intro j hj1 hjp w
      have hjv : j.val < v := by omega
      let Ls : _root_.List (CVField n) := [CVField.ofHol (L_sys j), CVField.ofBar (L_sys j)]
      have hlen : 2 ≤ Ls.length := by simp [Ls]
      let wt2 : Fin Ls.length → ℝ := fun _ => μ j
      have hLs : ∀ idx : Fin Ls.length, Ls.get idx ∈ C84.Vclass μ (wt2 idx) ∧ (Ls.get idx).IsPure := by
        intro idx
        fin_cases idx
        · exact ⟨hL_hol_mem j hj1 hjv, Or.inl rfl⟩
        · exact ⟨hL_bar_mem j hj1 hjv, Or.inr rfl⟩
      have hLW := listWeight hW (hS8_s i₀ (Or.inl rfl)) hlen wt2 hLs
      have hW_eq : (∑ idx : Fin Ls.length, wt2 idx) = μ i₀ := by
        change (∑ _ : Fin 2, μ j) = μ i₀
        rw [Fin.sum_univ_two, step0_weights.1, (step0_weights.2.1 j hj1 hjp).2]
        norm_num
      have hcrit := (hLW.2.2.2.1 hW_eq) w
      have hLsStar : _root_.List.ofFn (fun idx : Fin Ls.length => truncVF μ (wt2 idx) (Ls.get idx)) =
          [CVField.ofHol (L_star j), CVField.ofBar (L_star j)] := by
        refine _root_.List.ext_getElem (by simp [Ls]) fun k hk1 hk2 => ?_
        rw [_root_.List.getElem_ofFn]
        simp only [_root_.List.length_cons, _root_.List.length_nil] at hk2
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · simpa [Ls, wt2] using hL_hol_trunc j hj1 hjv
        · simpa [Ls, wt2] using hL_bar_trunc j hj1 hjv
      rw [hS_real' i₀ (Or.inl rfl)] at hcrit
      rw [hLsStar, C84.evalListDdbar_pair, C84.evalListDdbar_pair] at hcrit
      exact hcrit
    have h5_4 : ∀ (j k : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ k.val → k.val ≤ p →
        ∀ w : Cn n, (L_star j).coeff k w = (L_sys j).coeff k 0 := by
      intro j k hj1 hjp hk1 hkp w
      have hcoeff : (L_star j).coeff k w = truncFn μ (μ k - μ j) ((L_sys j).coeff k) w := rfl
      have hzero : μ k - μ j = 0 := by
        rw [(step0_weights.2.1 k hk1 hkp).2, (step0_weights.2.1 j hj1 hjp).2, sub_self]
      rw [hcoeff, hzero]
      exact (hRules.2.2.2.2.2.2 ((L_sys j).coeff k)).2 w
    have h5_5 : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ w : Cn n, (L_star i).apply (cplx (S_star i)) w = (L_sys i).apply (cplx (S_sys i)) 0 := by
      intro i hi1 hiv w
      have hi1' : 1 ≤ i.val := by omega
      have hL_mem := hL_hol_mem i hi1' hiv
      have hSi_mem := hS8_s i (Or.inr ⟨hi1, hiv⟩)
      have hd := (hRules.2.2.2.1 hSi_mem hL_mem).2
      rw [sub_self, hL_hol_trunc i hi1' hiv, hS_real' i (Or.inr ⟨hi1, hiv⟩)] at hd
      have h0 := (hRules.2.2.2.2.2.2 ((CVField.ofHol (L_sys i)).apply (cplx (S_sys i)))).2 w
      have hdw := congrFun hd w
      rw [hofHol_apply] at hdw
      rw [← hdw, h0, hofHol_apply]
    have hrealize_lw : ∀ u : C84.Word n, 2 ≤ u.length →
        (∀ x ∈ u, 1 ≤ x.1.val ∧ x.1.val < v) →
        C84.evalListDdbar (cplx (S_sys i₀)) (C84.Word.realize L_sys u) ∈
          C84.Aclass μ (μ i₀ - u.weightVal μ) ∧
        truncFn μ (μ i₀ - u.weightVal μ)
            (C84.evalListDdbar (cplx (S_sys i₀)) (C84.Word.realize L_sys u)) =
          C84.evalListDdbar (cplx (S_star i₀)) (C84.Word.realize L_star u) ∧
        (u.weightVal μ = μ i₀ → ∀ z : Cn n,
          C84.evalListDdbar (cplx (S_star i₀)) (C84.Word.realize L_star u) z =
          C84.evalListDdbar (cplx (S_sys i₀)) (C84.Word.realize L_sys u) 0) := by
      intro u hulen hu_rng
      let Ls := C84.Word.realize L_sys u
      have hlen_eq : Ls.length = u.length := C84.Word.length_realize L_sys u
      have hlen : 2 ≤ Ls.length := by simpa [hlen_eq] using hulen
      let wtf : Fin Ls.length → ℝ :=
        fun idx => μ (u.get (Fin.cast hlen_eq idx)).1
      have hLs : ∀ idx : Fin Ls.length, Ls.get idx ∈ C84.Vclass μ (wtf idx) ∧ (Ls.get idx).IsPure := by
        intro idx
        let j_u := Fin.cast hlen_eq idx
        have hx_mem : u.get j_u ∈ u := _root_.List.get_mem u j_u
        obtain ⟨hx1, hxv⟩ := hu_rng (u.get j_u) hx_mem
        have hLs_eq : Ls.get idx =
            if (u.get j_u).2 then CVField.ofBar (L_sys (u.get j_u).1)
            else CVField.ofHol (L_sys (u.get j_u).1) := by
          change (C84.Word.realize L_sys u).get idx = _
          rw [_root_.List.get_eq_getElem]
          simp [C84.Word.realize, j_u]
        change Ls.get idx ∈ C84.Vclass μ (μ (u.get j_u).1) ∧ (Ls.get idx).IsPure
        rw [hLs_eq]
        cases (u.get j_u).2
        · exact ⟨hL_hol_mem _ hx1 hxv, Or.inl rfl⟩
        · exact ⟨hL_bar_mem _ hx1 hxv, Or.inr rfl⟩
      have hLW := listWeight hW (hS8_s i₀ (Or.inl rfl)) hlen wtf hLs
      dsimp only at hLW
      have hW_eq : (∑ idx : Fin Ls.length, wtf idx) = u.weightVal μ := by
        have hsum : (∑ idx : Fin Ls.length, wtf idx) = ∑ j : Fin u.length, μ (u.get j).1 :=
          Fintype.sum_equiv (finCongr hlen_eq) (fun idx => wtf idx) (fun j => μ (u.get j).1)
            fun idx => by simp [wtf]
        rw [hsum, word_wt_sum_eq_aux]
        rfl
      have hLsStar : _root_.List.ofFn (fun idx : Fin Ls.length => truncVF μ (wtf idx) (Ls.get idx)) =
          C84.Word.realize L_star u := by
        refine _root_.List.ext_getElem (by simp [Ls, C84.Word.length_realize]) fun k hk1 hk2 => ?_
        have hk_u : k < u.length := by simpa [C84.Word.length_realize] using hk2
        have hk_Ls : k < Ls.length := by simpa using hk1
        obtain ⟨hx1, hxv⟩ := hu_rng u[k] (_root_.List.getElem_mem hk_u)
        have hget_eq : u.get (Fin.cast hlen_eq ⟨k, hk_Ls⟩) = u[k] := by
          rw [_root_.List.get_eq_getElem]
          rfl
        have hLs_get : Ls.get ⟨k, hk_Ls⟩ =
            if u[k].2 then CVField.ofBar (L_sys u[k].1) else CVField.ofHol (L_sys u[k].1) := by
          change (C84.Word.realize L_sys u).get ⟨k, hk_Ls⟩ = _
          rw [_root_.List.get_eq_getElem]
          simp [C84.Word.realize]
        rw [_root_.List.getElem_ofFn]
        dsimp only [wtf]
        rw [hget_eq, hLs_get]
        simp only [C84.Word.realize, _root_.List.getElem_map]
        cases u[k].2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hL_hol_trunc _ hx1 hxv
        · simp only [↓reduceIte]
          exact hL_bar_trunc _ hx1 hxv
      dsimp only [Ls] at hW_eq hLsStar
      have hLW1 : C84.evalListDdbar (cplx (S_sys i₀)) (C84.Word.realize L_sys u) ∈
          C84.Aclass μ (μ i₀ - u.weightVal μ) := by
        rw [← hW_eq]
        exact hLW.1
      have hLW2 : truncFn μ (μ i₀ - u.weightVal μ)
            (C84.evalListDdbar (cplx (S_sys i₀)) (C84.Word.realize L_sys u)) =
          C84.evalListDdbar (cplx (S_star i₀)) (C84.Word.realize L_star u) := by
        rw [← hW_eq, ← hLsStar, ← hS_real' i₀ (Or.inl rfl)]
        exact hLW.2.1
      have hLW3 : u.weightVal μ = μ i₀ → ∀ z : Cn n,
          C84.evalListDdbar (cplx (S_star i₀)) (C84.Word.realize L_star u) z =
          C84.evalListDdbar (cplx (S_sys i₀)) (C84.Word.realize L_sys u) 0 := by
        intro hw z
        rw [← hLsStar, ← hS_real' i₀ (Or.inl rfl)]
        exact hLW.2.2.2.1 (by rw [hW_eq, hw]) z
      exact ⟨hLW1, hLW2, hLW3⟩
    have hw_sys_wt : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        (w_sys i).weightVal μ = 1 := by
      intro i hi1 hiv
      have hgamma := (hS6_gamma i hi1 hiv).2
      have halpha := hS6_alpha i hi1 hiv
      unfold C84.Word.weightVal
      rw [← hgamma]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : p + 1 ≤ m.val ∧ m ≤ i
      · simp only [hm, and_self, ↓reduceIte]
        have hm_len : m.val < Λ_ext.length := by
          rw [hΛ_len]
          have : m.val ≤ i.val := hm.2
          omega
        have hne_list : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
        have hgetD : Λ_ext.getD m.val 0 = Λ_ext[m.val]'hm_len := by
          simp [_root_.List.getD_eq_getElem?_getD, hm_len]
        have hrecip : μ m = (Λ_ext.getD m.val 0)⁻¹ := by
          rw [hgetD]
          change listRecip n Λ_ext m = _
          rw [← inv_tildeLambdaVec_eq_listRecip hne_list m, tildeLambdaVec_of_lt Λ_ext hm_len]
        rw [hrecip, div_eq_mul_inv]
      · simp only [hm, ↓reduceIte]
        have hcnt0 : C84.Word.countIdx (w_sys i) m = 0 := by
          by_contra hne0
          have hpos : 0 < ((w_sys i).filter fun x => x.1 = m).length := Nat.pos_of_ne_zero hne0
          have hx := _root_.List.get_mem ((w_sys i).filter fun x => x.1 = m) ⟨0, hpos⟩
          have hmf := _root_.List.mem_filter.mp hx
          have hxm : (((w_sys i).filter fun x => x.1 = m).get ⟨0, hpos⟩).1 = m := by
            simpa using hmf.2
          have hrg := halpha.2 _ hmf.1
          rw [hxm] at hrg
          exact hm ⟨hrg.1, Fin.le_def.mpr hrg.2⟩
        simp [hcnt0]
    have h5_6 : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ w : Cn n,
          C84.evalListDdbar (cplx (S_star i₀)) (C84.Word.realize L_star (w_sys i)) w =
          C84.evalListDdbar (cplx (S_sys i₀)) (C84.Word.realize L_sys (w_sys i)) 0 := by
      intro i hi1 hiv w
      have hlen2 : 2 ≤ (w_sys i).length := (hS6_alpha i hi1 hiv).1
      have hrng : ∀ x ∈ w_sys i, 1 ≤ x.1.val ∧ x.1.val < v := by
        intro x hx
        have hrg := (hS6_alpha i hi1 hiv).2 x hx
        omega
      have hlw := hrealize_lw (w_sys i) hlen2 hrng
      exact hlw.2.2 (by rw [hw_sys_wt i hi1 hiv, step0_weights.1]) w
    have h5_7 : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ w : Cn n, S_star i w = C84.realPartChoice (useIm_sys i)
          (C84.evalListDdbar (cplx (S_star i₀)) (C84.Word.realize L_star (w_sys i).tail) w) := by
      intro i hi1 hiv w
      have hlen3 := hS6_len i hi1 hiv
      have hne : w_sys i ≠ [] := by intro h; rw [h] at hlen3; simp at hlen3
      cases hwi : w_sys i with
      | nil => exact False.elim (hne hwi)
      | cons xb tl =>
        have htl_len : 2 ≤ tl.length := by
          rw [hwi] at hlen3
          simp only [_root_.List.length_cons] at hlen3
          omega
        have htl_rng : ∀ x ∈ tl, 1 ≤ x.1.val ∧ x.1.val < v := by
          intro x hx
          have hx_in : x ∈ w_sys i := by rw [hwi]; exact _root_.List.mem_cons.mpr (Or.inr hx)
          have hrg := (hS6_alpha i hi1 hiv).2 x hx_in
          omega
        have hxb_eq : xb.1 = i := by
          have hxb_in : xb ∈ w_sys i := by rw [hwi]; exact _root_.List.mem_cons.mpr (Or.inl rfl)
          have hxb_le : xb.1.val ≤ i.val := ((hS6_alpha i hi1 hiv).2 xb hxb_in).2
          have hcnt_pos : 1 ≤ C84.Word.countIdx (xb :: tl) i := by
            rw [← hwi]; exact (hS6_gamma i hi1 hiv).1
          have hi_mem : i ∈ ((xb :: tl).map Prod.fst) := by
            by_contra hnot
            have h0 : C84.Word.countIdx (xb :: tl) i = 0 := by
              unfold C84.Word.countIdx
              by_contra hne0
              have hpos : 0 < ((xb :: tl).filter fun x => x.1 = i).length := Nat.pos_of_ne_zero hne0
              have hx := _root_.List.get_mem _ ⟨0, hpos⟩
              have hmf := _root_.List.mem_filter.mp hx
              exact hnot (_root_.List.mem_map.mpr ⟨_, hmf.1, by simpa using hmf.2⟩)
            omega
          rw [_root_.List.map_cons] at hi_mem
          rcases _root_.List.mem_cons.mp hi_mem with h1 | htl_mem
          · exact h1.symm
          · have hord : (xb.1 :: tl.map Prod.fst).Pairwise (· ≥ ·) := by
              rw [← _root_.List.map_cons, ← hwi]; exact hS6_beta i hi1 hiv
            have hxb_ge : xb.1 ≥ i := (_root_.List.pairwise_cons.mp hord).1 i htl_mem
            exact Fin.le_antisymm (Fin.le_def.mpr hxb_le) hxb_ge
        have hwt_sum : (w_sys i).weightVal μ = μ xb.1 + C84.Word.weightVal μ tl := by
          rw [hwi]
          unfold C84.Word.weightVal
          have hcnt : ∀ m : Fin n,
              (C84.Word.countIdx (xb :: tl) m : ℝ) =
                (C84.Word.countIdx tl m : ℝ) + if xb.1 = m then 1 else 0 := by
            intro m
            unfold C84.Word.countIdx
            rw [_root_.List.filter_cons]
            by_cases hm : xb.1 = m
            · simp [hm, Nat.cast_add]
            · simp [hm]
          simp_rw [hcnt, add_mul, Finset.sum_add_distrib]
          have hsingle : (∑ m : Fin n, (if xb.1 = m then (1 : ℝ) else 0) * μ m) = μ xb.1 := by
            rw [Finset.sum_eq_single xb.1]
            · simp
            · intro m _ hm; simp [hm.symm]
            · intro hn; exact False.elim (hn (Finset.mem_univ xb.1))
          rw [hsingle, add_comm]
        have hwt_tl : μ i₀ - C84.Word.weightVal μ tl = μ i := by
          have hw1 := hw_sys_wt i hi1 hiv
          rw [hwt_sum, hxb_eq] at hw1
          rw [step0_weights.1]
          linarith
        have hlw := hrealize_lw tl htl_len htl_rng
        rw [hwt_tl] at hlw
        let F : Cn n → ℂ := C84.evalListDdbar (cplx (S_sys i₀)) (C84.Word.realize L_sys tl)
        have hF_mem : F ∈ C84.Aclass μ (μ i) := hlw.1
        have hF_trunc : truncFn μ (μ i) F =
            C84.evalListDdbar (cplx (S_star i₀)) (C84.Word.realize L_star tl) := hlw.2.1
        have hF_sm : SmoothNear F 0 := hF_mem.1
        have hFc_mem : (fun z => conj (F z)) ∈ C84.Aclass μ (μ i) := (hRules.1 hF_mem).2.2.1
        have hFc_sm : SmoothNear (fun z => conj (F z)) 0 := hFc_mem.1
        have hFc_trunc : truncFn μ (μ i) (fun z => conj (F z)) = fun z => conj (truncFn μ (μ i) F z) :=
          (hRules.1 hF_mem).2.2.2.2
        have htail_eq : (w_sys i).tail = tl := by rw [hwi]; rfl
        simp only [_root_.List.tail_cons]
        have hS_star_eq : S_star i w = (truncFn μ (μ i) (cplx (S_sys i)) w).re := rfl
        rw [hS_star_eq]
        cases huse : useIm_sys i
        · have hev : cplx (S_sys i) =ᶠ[nhds 0] (1 / 2 : ℂ) • (F + fun z => conj (F z)) := by
            filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with z hz
            have hxii := hS6_xii i hi1 hiv z hz
            rw [huse, C84.realPartChoice_false, htail_eq] at hxii
            change S_sys i z = (F z).re at hxii
            change ((S_sys i z : ℝ) : ℂ) = (1 / 2 : ℂ) * (F z + conj (F z))
            rw [hxii]
            apply Complex.ext <;> simp; ring
          rw [truncFn_congr_of_eventuallyEq_aux hμ_pos (μ i) hev,
            truncFn_smul_aux hμ_pos (μ i) (1 / 2 : ℂ) _,
            truncFn_add_aux hμ_pos (μ i) hF_sm hFc_sm, hFc_trunc, hF_trunc]
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, C84.realPartChoice_false]
          simp [Complex.mul_re]; ring
        · have hFc_neg_sm : SmoothNear ((-1 : ℂ) • fun z => conj (F z)) 0 := by
            obtain ⟨U, hUo, h0U, hcd⟩ := hFc_sm
            exact ⟨U, hUo, h0U, contDiffOn_const.smul hcd⟩
          have hev : cplx (S_sys i) =ᶠ[nhds 0]
              (-Complex.I / 2 : ℂ) • (F + (-1 : ℂ) • fun z => conj (F z)) := by
            filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with z hz
            have hxii := hS6_xii i hi1 hiv z hz
            rw [huse, C84.realPartChoice_true, htail_eq] at hxii
            change S_sys i z = (F z).im at hxii
            change ((S_sys i z : ℝ) : ℂ) = (-Complex.I / 2 : ℂ) * (F z + (-1 : ℂ) * conj (F z))
            rw [hxii]
            apply Complex.ext <;> simp; ring
          rw [truncFn_congr_of_eventuallyEq_aux hμ_pos (μ i) hev,
            truncFn_smul_aux hμ_pos (μ i) (-Complex.I / 2 : ℂ) _,
            truncFn_add_aux hμ_pos (μ i) hF_sm hFc_neg_sm,
            truncFn_smul_aux hμ_pos (μ i) (-1 : ℂ) _, hFc_trunc, hF_trunc]
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, C84.realPartChoice_true]
          simp [Complex.mul_re]; ring
    intro w
    exact ⟨fun i k hi1 hiv hk hki => h5_1 i k hi1 hiv hk hki w,
      fun i j hj1 hjp hi1 hiv hij => h5_2 i j hj1 hjp hi1 hiv hij w,
      fun j hj1 hjp => h5_3 j hj1 hjp w,
      fun j k hj1 hjp hk1 hkp => h5_4 j k hj1 hjp hk1 hkp w,
      fun i hi1 hiv => h5_5 i hi1 hiv w,
      fun i hi1 hiv => h5_6 i hi1 hiv w,
      fun i hi1 hiv => h5_7 i hi1 hiv w⟩
  exact ⟨hS_real, step3, step4, step5⟩

end Catlin.C87.W7b
