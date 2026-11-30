import Catlin.C87.W7bb.AdmissibleMap
import Catlin.Standard.Calculus.Taylor
import Catlin.Cited.FaaDiBruno

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C87 Catlin.Standard.Calculus

namespace Catlin.C87.W7b

private theorem wirt_zero_fn_zero {n : ℕ} (α β : Fin n → ℕ) :
    wirt α β (0 : Cn n → ℂ) 0 = 0 := by
  have h0 : (0 : Cn n → ℂ) = Poly.toFn (0 : Poly (Fin n)) := by
    funext z; simp [Poly.toFn, Poly.zeval]
  rw [h0, Poly.wirt_toFn_zero]
  simp [Poly.zcoeff]

private theorem cplx_contDiffAt {n : ℕ} {k : WithTop ℕ∞} {f : Cn n → ℝ} {x : Cn n}
    (hf : ContDiffAt ℝ k f x) : ContDiffAt ℝ k (cplx f) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hf

private theorem midx_mem_le_sum {n : ℕ} {μ : Fin n → ℕ} :
    ∀ {L : _root_.List (Fin n → ℕ)}, μ ∈ L → ∀ i : Fin n, μ i ≤ L.sum i
  | [], h, _ => nomatch h
  | a :: tail, h, i => by
    rw [_root_.List.mem_cons] at h
    simp only [_root_.List.sum_cons, Pi.add_apply]
    rcases h with rfl | htail
    · exact Nat.le_add_right _ _
    · exact (midx_mem_le_sum htail i).trans (Nat.le_add_left _ _)

private theorem faa_hol_tail_of_holProd_ne_zero {n : ℕ} {k m : Fin n} (hmk : m < k)
    {G : Cn n → Cn n}
    (hG_lt : ∀ j : Fin n, j < k → ∀ μ : Fin n → ℕ,
      wirt μ 0 (fun w => G w j) 0 ≠ 0 → μ = Pi.single j 1)
    {α₀ β₀ : Fin n → ℕ} {t : Catlin.Standard.Holomorphic.FaaDiBrunoTerm n n}
    (ht : t ∈ Catlin.Standard.Holomorphic.faaTerms n n α₀ β₀)
    (hα₀ : ∀ i : Fin n, i ≤ m → α₀ i = 0)
    (hprod : t.holProd G 0 ≠ 0) :
    ∀ i : Fin n, i ≤ m → t.α i = 0 := by
  intro i him
  rw [t.α_apply i, _root_.List.countP_eq_zero]
  intro b hb hbi
  have hbi' : b.2 = i := of_decide_eq_true hbi
  have hbw : wirt b.1 0 (fun y => G y b.2) 0 ≠ 0 := fun hz =>
    hprod (t.holProd_eq_zero_of_mem hb hz)
  have hb_lt : b.2 < k := lt_of_le_of_lt (hbi' ▸ him) hmk
  have hb1 : b.1 = Pi.single b.2 1 := hG_lt b.2 hb_lt b.1 hbw
  have hsum := Catlin.Standard.Holomorphic.faaTerms_holBlocks_sum ht
  have hmem : b.1 ∈ t.holBlocks.map Prod.fst := _root_.List.mem_map.mpr ⟨b, hb, rfl⟩
  have hle : b.1 b.2 ≤ α₀ b.2 := by
    simpa [hsum] using midx_mem_le_sum hmem b.2
  have h0 : α₀ b.2 = 0 := hα₀ b.2 (hbi' ▸ him)
  rw [hb1, Pi.single_eq_same, h0] at hle
  omega

private def HolDegGe {n : ℕ} (d : ℕ) (p : Poly (Fin n)) : Prop :=
  ∀ α' β' : Fin n → ℕ, Poly.zcoeff p α' β' ≠ 0 → d ≤ midxAbs α' ∧ β' = 0

private theorem holDegGe_one {n : ℕ} : HolDegGe (n := n) 0 1 := by
  intro α' β' hc
  rw [Poly.zcoeff, MvPolynomial.coeff_one] at hc
  have hbi : Poly.biIdx α' β' = 0 := by
    by_contra h
    exact hc (by simp [Ne.symm h])
  refine ⟨Nat.zero_le _, ?_⟩
  funext i
  have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) hbi
  simpa [Poly.biIdx_inr] using hi

private theorem holDegGe_mul {n : ℕ} {d₁ d₂ : ℕ} {p q : Poly (Fin n)}
    (hp : HolDegGe d₁ p) (hq : HolDegGe d₂ q) : HolDegGe (d₁ + d₂) (p * q) := by
  intro α' β' hc
  rw [Poly.zcoeff, MvPolynomial.coeff_mul] at hc
  obtain ⟨x, hx_mem, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hx_add : x.1 + x.2 = Poly.biIdx α' β' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx_mem
  let α₁ : Fin n → ℕ := fun i => x.1 (Sum.inl i)
  let β₁ : Fin n → ℕ := fun i => x.1 (Sum.inr i)
  let α₂ : Fin n → ℕ := fun i => x.2 (Sum.inl i)
  let β₂ : Fin n → ℕ := fun i => x.2 (Sum.inr i)
  have hx1 : Poly.biIdx α₁ β₁ = x.1 := Poly.biIdx_surj x.1
  have hx2 : Poly.biIdx α₂ β₂ = x.2 := Poly.biIdx_surj x.2
  have hp_ne : Poly.zcoeff p α₁ β₁ ≠ 0 := by
    rw [Poly.zcoeff, hx1]
    exact left_ne_zero_of_mul hx_ne
  have hq_ne : Poly.zcoeff q α₂ β₂ ≠ 0 := by
    rw [Poly.zcoeff, hx2]
    exact right_ne_zero_of_mul hx_ne
  obtain ⟨h1α, h1β⟩ := hp α₁ β₁ hp_ne
  obtain ⟨h2α, h2β⟩ := hq α₂ β₂ hq_ne
  have hα_eq : α' = α₁ + α₂ := by
    funext i
    have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl i)) hx_add
    simpa [Poly.biIdx_inl, α₁, α₂] using hi.symm
  have hβ_eq : β' = β₁ + β₂ := by
    funext i
    have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) hx_add
    simpa [Poly.biIdx_inr, β₁, β₂] using hi.symm
  refine ⟨?_, by simp [hβ_eq, h1β, h2β]⟩
  have habs : midxAbs (α₁ + α₂) = midxAbs α₁ + midxAbs α₂ := by
    simp [midxAbs, Finset.sum_add_distrib]
  rw [hα_eq, habs]
  omega

private theorem holDegGe_pow {n : ℕ} {d : ℕ} {p : Poly (Fin n)} (hp : HolDegGe d p) :
    ∀ k : ℕ, HolDegGe (k * d) (p ^ k)
  | 0 => by simpa using holDegGe_one
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact holDegGe_mul (holDegGe_pow hp k) hp

private theorem holDegGe_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (P : ι → Poly (Fin n)) (hP : ∀ i ∈ s, HolDegGe (d i) (P i)) :
    HolDegGe (∑ i ∈ s, d i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using holDegGe_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact holDegGe_mul (hP a (Finset.mem_insert_self a s))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))

/-- [c87:aux:W7b-shear] Invariance of lower-coordinate pure-jet `(PJ_m)`, Levi-jet `(LJ_m)`, origin derivatives, and degree-bounded Wirtinger Taylor truncations under precomposition by a map admissible at level `k`. -/
theorem shear {n : ℕ} (T : ℕ) {k : Fin n} {G : Cn n → Cn n} (hG : AdmissibleMap k G) :
    (∀ m : Fin n, m < k → ∀ {f : Cn n → ℝ},
      (ContDiffAt ℝ (T + 1 : ℕ) f 0 → SatisfiesPJ T m f → SatisfiesPJ T m (f ∘ G)) ∧
      (ContDiffAt ℝ (T + 1 : ℕ) f 0 → SatisfiesLJ T m f → SatisfiesLJ T m (f ∘ G)) ∧
      ((f ∘ G) 0 = f 0 ∧
        (ContDiffAt ℝ (1 : ℕ) f 0 → dz m (cplx (f ∘ G)) 0 = dz m (cplx f) 0) ∧
        (ContDiffAt ℝ (2 : ℕ) f 0 →
          dz m (dzbar m (cplx (f ∘ G))) 0 = dz m (dzbar m (cplx f)) 0))) ∧
    (∀ N : ℕ,
      (∀ {f : Cn n → ℝ}, ContDiffAt ℝ (N + 1 : ℕ) f 0 →
        wirtTaylorPoly N (cplx (f ∘ G)) 0 =
          wirtTaylorPoly N (Poly.toFn (wirtTaylorPoly N (cplx f) 0) ∘ G) 0) ∧
      (∀ α β : Fin n → ℕ,
        ∃ Q : Poly (Fin n),
          Poly.toFn Q = Poly.toFn (Poly.zmono α β) ∘ G ∧
          ∀ α' β' : Fin n → ℕ, Poly.zcoeff Q α' β' ≠ 0 →
            midxAbs α ≤ midxAbs α' ∧
            midxAbs β ≤ midxAbs β' ∧
            (α = 0 → α' = 0) ∧
            (β = 0 → β' = 0))) := by
  have step1 :
      (∀ m : Fin n, m < k → ∀ i : Fin n, i ≤ m → ∀ z : Cn n, G z i = z i) ∧
      (∀ s j : Fin n, s < k → dz s (fun w => G w j) 0 = if j = s then 1 else 0) ∧
      (∀ j : Fin n, j < k → ∀ μ : Fin n → ℕ,
        wirt μ 0 (fun w => G w j) 0 ≠ 0 → μ = Pi.single j 1) ∧
      (∀ s j : Fin n, s < k → j ≠ s → ∀ μ : Fin n → ℕ, μ s ≠ 0 →
        wirt μ 0 (fun w => G w j) 0 = 0) := by
    refine ⟨fun m hmk i him z => hG.fix_lt i z (lt_of_le_of_lt him hmk),
      fun s j hsk => hG.dz_of_lt hsk 0, ?_, ?_⟩
    · intro j hjk μ hne
      have hG_eq : (fun w => G w j) = Poly.toFn (Poly.z j) := by
        funext w
        rw [hG.fix_lt j w hjk]
        simp [Poly.toFn, Poly.zeval_z]
      rw [hG_eq, Poly.wirt_toFn_zero] at hne
      have hcoeff : Poly.zcoeff (Poly.z j) μ 0 ≠ 0 := by
        intro hz
        apply hne
        simp [hz]
      rw [Poly.zcoeff, Poly.z, MvPolynomial.coeff_X] at hcoeff
      have hidx : Finsupp.single (Sum.inl j : Fin n ⊕ Fin n) 1 = Poly.biIdx μ 0 := by
        by_contra h
        exact hcoeff (by simp [h])
      funext i
      have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl i)) hidx
      simp only [Poly.biIdx_inl, Finsupp.single_apply] at hi
      rw [← hi]
      by_cases hij : j = i
      · subst hij; simp
      · have hne_sum : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h => hij (Sum.inl.inj h)
        simp [hne_sum, Pi.single_eq_of_ne (Ne.symm hij)]
    · intro s j hsk hjs μ hμs
      let μ' : Fin n → ℕ := μ - Pi.single s 1
      have hμ_eq : μ = μ' + Pi.single s 1 := by
        funext i
        simp only [μ', Pi.add_apply, Pi.sub_apply]
        by_cases his : i = s
        · subst his; simp only [Pi.single_eq_same]; omega
        · simp [Pi.single_eq_of_ne his]
      have hG_cd : ContDiffOn ℝ ∞ (fun w => G w j) Set.univ :=
        ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
          (hG.contDiff (r := ∞)).contDiffOn
      have hdz0 : dz s (fun w => G w j) = (0 : Cn n → ℂ) := by
        funext w
        rw [hG.dz_of_lt hsk w]
        simp [hjs]
      rw [hμ_eq, ← Catlin.wirt_dz_on s μ' 0 hG_cd isOpen_univ (by simp) (Set.mem_univ 0),
        hdz0, wirt_zero_fn_zero]
  have step2 :
      ∀ N : ℕ,
        (∀ {f : Cn n → ℝ}, ContDiffAt ℝ (N + 1 : ℕ) f 0 →
          wirtTaylorPoly N (cplx (f ∘ G)) 0 =
            wirtTaylorPoly N (Poly.toFn (wirtTaylorPoly N (cplx f) 0) ∘ G) 0) ∧
        (∀ α β : Fin n → ℕ,
          ∃ Q : Poly (Fin n),
            Poly.toFn Q = Poly.toFn (Poly.zmono α β) ∘ G ∧
            ∀ α' β' : Fin n → ℕ, Poly.zcoeff Q α' β' ≠ 0 →
              midxAbs α ≤ midxAbs α' ∧
              midxAbs β ≤ midxAbs β' ∧
              (α = 0 → α' = 0) ∧
              (β = 0 → β' = 0)) := by
    intro N
    constructor
    · intro f hf
      let P : Poly (Fin n) := wirtTaylorPoly N (cplx f) 0
      apply Poly.ext_coeff
      intro α₀ β₀
      simp only [zcoeff_wirtTaylorPoly]
      split_ifs with hord
      · congr 1
        have hfc : ContDiffAt ℝ (N : ℕ) (cplx f) 0 :=
          (cplx_contDiffAt hf).of_le (by exact_mod_cast Nat.le_succ N)
        have hPc : ContDiffAt ℝ (N : ℕ) (Poly.toFn P) 0 :=
          (Poly.contDiff_toFn_real P).contDiffAt
        have hcomp : cplx (f ∘ G) = cplx f ∘ G := rfl
        rw [hcomp,
          Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
            hG.differentiable.differentiableOn hG.map_zero hfc hord,
          Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
            hG.differentiable.differentiableOn hG.map_zero hPc hord]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hle : midxAbs t.α + midxAbs t.β ≤ N :=
          (Nat.add_le_add
            (Catlin.Standard.Holomorphic.faaTerms_midxAbs_α ht).1
            (Catlin.Standard.Holomorphic.faaTerms_midxAbs_β ht).1).trans hord
        have hw : wirt t.α t.β (cplx f) 0 = wirt t.α t.β (Poly.toFn P) 0 := by
          rw [Poly.wirt_toFn_zero]
          dsimp only [P]
          rw [zcoeff_wirtTaylorPoly]
          simp only [hle, ↓reduceIte]
          have hfact_ne : ((midxFact t.α : ℂ) * (midxFact t.β : ℂ)) ≠ 0 :=
            mul_ne_zero (by exact_mod_cast (midxFact_pos t.α).ne')
              (by exact_mod_cast (midxFact_pos t.β).ne')
          rw [div_mul_cancel₀ _ hfact_ne]
        rw [hw]
      · rfl
    · intro α β
      choose P hP_hol hP_fn using hG.isHolPolyMap
      have hP_deg : ∀ i : Fin n, HolDegGe 1 (P i) := by
        intro i γ δ hc
        have hδ : δ = 0 := hP_hol i γ δ hc
        have hz0 : Poly.zcoeff (P i) 0 0 = 0 := by
          have hg0 : G 0 i = 0 := congrArg (fun z : Cn n => z i) hG.map_zero
          have hp0 : Poly.toFn (P i) 0 = 0 := by
            rw [← hP_fn i]
            exact hg0
          have hev : Poly.toFn (P i) 0 = Poly.zcoeff (P i) 0 0 := by
            rw [Poly.toFn]
            change Poly.zeval (P i) 0 = Poly.zcoeff (P i) 0 0
            exact Poly.zeval_zero_eq_zcoeff (P i)
          rw [← hev, hp0]
        have hγ_ne : γ ≠ 0 := by
          intro hγ0
          apply hc
          rw [hγ0, hδ, hz0]
        have hγ_pos : 1 ≤ midxAbs γ := by
          by_contra hle0
          have h0 : midxAbs γ = 0 := by omega
          apply hγ_ne
          funext j
          exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
        exact ⟨hγ_pos, hδ⟩
      let Q_hol : Poly (Fin n) := ∏ i : Fin n, P i ^ α i
      let R_anti : Poly (Fin n) := ∏ i : Fin n, P i ^ β i
      let Q_anti : Poly (Fin n) := Poly.conjPoly R_anti
      let Q : Poly (Fin n) := Q_hol * Q_anti
      have hQ_hol : HolDegGe (midxAbs α) Q_hol := by
        have hsum : (∑ i : Fin n, α i * 1) = midxAbs α := by simp [midxAbs]
        rw [← hsum]
        exact holDegGe_finset_prod Finset.univ (fun i => α i * 1) (fun i => P i ^ α i)
          fun i _ => holDegGe_pow (hP_deg i) (α i)
      have hR_anti : HolDegGe (midxAbs β) R_anti := by
        have hsum : (∑ i : Fin n, β i * 1) = midxAbs β := by simp [midxAbs]
        rw [← hsum]
        exact holDegGe_finset_prod Finset.univ (fun i => β i * 1) (fun i => P i ^ β i)
          fun i _ => holDegGe_pow (hP_deg i) (β i)
      refine ⟨Q, ?_, ?_⟩
      · funext z
        change Poly.zeval (Q_hol * Q_anti) (fun i => z i) =
          Poly.zeval (Poly.zmono α β) (fun i => G z i)
        rw [Poly.zeval_mul, Poly.zeval_mono]
        have hhol_z : Poly.zeval Q_hol (fun i => z i) = ∏ i : Fin n, G z i ^ α i := by
          change Poly.toFn (∏ i : Fin n, P i ^ α i) z = _
          simp only [Poly.toFn, Poly.zeval, map_prod, map_pow]
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          exact congrFun (hP_fn i).symm z
        have hanti_z : Poly.zeval Q_anti (fun i => z i) =
            ∏ i : Fin n, (starRingEnd ℂ) (G z i) ^ β i := by
          change Poly.toFn (Poly.conjPoly R_anti) z = _
          rw [Poly.toFn_conjPoly]
          have hR : Poly.toFn R_anti z = ∏ i : Fin n, G z i ^ β i := by
            change Poly.toFn (∏ i : Fin n, P i ^ β i) z = _
            simp only [Poly.toFn, Poly.zeval, map_prod, map_pow]
            refine Finset.prod_congr rfl fun i _ => ?_
            congr 1
            exact congrFun (hP_fn i).symm z
          rw [hR, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow]
        rw [hhol_z, hanti_z]
      · intro α' β' hc
        rw [Poly.zcoeff, MvPolynomial.coeff_mul] at hc
        obtain ⟨x, hx_mem, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        have hx_add : x.1 + x.2 = Poly.biIdx α' β' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx_mem
        let α₁ : Fin n → ℕ := fun i => x.1 (Sum.inl i)
        let β₁ : Fin n → ℕ := fun i => x.1 (Sum.inr i)
        let α₂ : Fin n → ℕ := fun i => x.2 (Sum.inl i)
        let β₂ : Fin n → ℕ := fun i => x.2 (Sum.inr i)
        have hx1 : Poly.biIdx α₁ β₁ = x.1 := Poly.biIdx_surj x.1
        have hx2 : Poly.biIdx α₂ β₂ = x.2 := Poly.biIdx_surj x.2
        have h1_ne : Poly.zcoeff Q_hol α₁ β₁ ≠ 0 := by
          rw [Poly.zcoeff, hx1]
          exact left_ne_zero_of_mul hx_ne
        have h2_ne : Poly.zcoeff Q_anti α₂ β₂ ≠ 0 := by
          rw [Poly.zcoeff, hx2]
          exact right_ne_zero_of_mul hx_ne
        have h2'_ne : Poly.zcoeff R_anti β₂ α₂ ≠ 0 := by
          intro hz
          apply h2_ne
          rw [Poly.zcoeff_conjPoly, hz, map_zero]
        obtain ⟨hα_le, hβ₁⟩ := hQ_hol α₁ β₁ h1_ne
        obtain ⟨hβ_le, hα₂⟩ := hR_anti β₂ α₂ h2'_ne
        have hα_eq : α' = α₁ := by
          funext i
          have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl i)) hx_add
          have ha2i : α₂ i = 0 := congrFun hα₂ i
          simpa [Poly.biIdx_inl, α₁, α₂, ha2i] using hi.symm
        have hβ_eq : β' = β₂ := by
          funext i
          have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) hx_add
          have hb1i : β₁ i = 0 := congrFun hβ₁ i
          simpa [Poly.biIdx_inr, β₁, β₂, hb1i] using hi.symm
        refine ⟨hα_eq ▸ hα_le, hβ_eq ▸ hβ_le, ?_, ?_⟩
        · intro hα0
          have hQ_one : Q_hol = 1 := by simp [Q_hol, hα0]
          rw [hQ_one, Poly.zcoeff, MvPolynomial.coeff_one] at h1_ne
          have hbi1 : Poly.biIdx α₁ β₁ = 0 := by
            by_contra h
            exact h1_ne (by simp [Ne.symm h])
          rw [hα_eq]
          funext i
          have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl i)) hbi1
          simpa [Poly.biIdx_inl] using hi
        · intro hβ0
          have hR_one : R_anti = 1 := by simp [R_anti, hβ0]
          rw [hR_one, Poly.zcoeff, MvPolynomial.coeff_one] at h2'_ne
          have hbi2 : Poly.biIdx β₂ α₂ = 0 := by
            by_contra h
            exact h2'_ne (by simp [Ne.symm h])
          rw [hβ_eq]
          funext i
          have hi := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl i)) hbi2
          simpa [Poly.biIdx_inl] using hi
  have step3 :
      ∀ m : Fin n, m < k → ∀ {f : Cn n → ℝ},
        ContDiffAt ℝ (T + 1 : ℕ) f 0 → SatisfiesPJ T m f → SatisfiesPJ T m (f ∘ G) := by
    intro m hmk f hf hf_PJ α₀ h1 hle hzero
    have hfc : ContDiffAt ℝ (T : ℕ) (cplx f) 0 :=
      (cplx_contDiffAt hf).of_le (by exact_mod_cast Nat.le_succ T)
    have hord : midxAbs α₀ + midxAbs (0 : Fin n → ℕ) ≤ T := by simpa using hle
    have hcomp : cplx (f ∘ G) = cplx f ∘ G := rfl
    rw [hcomp, Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
      hG.differentiable.differentiableOn hG.map_zero hfc hord]
    refine Finset.sum_eq_zero fun t ht => ?_
    by_cases hprod : t.holProd G 0 = 0
    · simp [hprod]
    · obtain ⟨_, htβ⟩ := Catlin.Standard.Holomorphic.faaTerms_anti_zero ht
      have hα₀_ne : α₀ ≠ 0 := fun h0 => by simp [h0] at h1
      have hα_bounds := Catlin.Standard.Holomorphic.faaTerms_midxAbs_α ht
      have hα_pos : 1 ≤ midxAbs t.α := hα_bounds.2 hα₀_ne
      have hα_le : midxAbs t.α ≤ T := hα_bounds.1.trans hle
      have hα_zero_t := faa_hol_tail_of_holProd_ne_zero hmk step1.2.2.1 ht hzero hprod
      have hw : wirt t.α t.β (cplx f) 0 = 0 := by
        rw [htβ]
        exact hf_PJ t.α hα_pos hα_le hα_zero_t
      simp [hw]
  have step4 :
      ∀ m : Fin n, m < k → ∀ {f : Cn n → ℝ},
        ContDiffAt ℝ (T + 1 : ℕ) f 0 → SatisfiesLJ T m f → SatisfiesLJ T m (f ∘ G) := by
    intro m hmk f hf hf_LJ
    rw [satisfiesLJ_iff_unitMidx] at hf_LJ ⊢
    intro α₀ h1 hle hzero
    have hfc : ContDiffAt ℝ (T : ℕ) (cplx f) 0 :=
      (cplx_contDiffAt hf).of_le (by exact_mod_cast Nat.le_succ T)
    have hord : midxAbs α₀ + midxAbs (unitMidx m) ≤ T := by
      have hm1 : midxAbs (unitMidx m) = 1 := by simp [unitMidx, midxAbs]
      rw [hm1]
      omega
    have hcomp : cplx (f ∘ G) = cplx f ∘ G := rfl
    rw [hcomp, Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
      hG.differentiable.differentiableOn hG.map_zero hfc hord]
    refine Finset.sum_eq_zero fun t ht => ?_
    by_cases hhol : t.holProd G 0 = 0
    · simp [hhol]
    · by_cases hanti : t.antiProd G 0 = 0
      · simp [hanti]
      · have hα₀_ne : α₀ ≠ 0 := fun h0 => by simp [h0] at h1
        have hα_bounds := Catlin.Standard.Holomorphic.faaTerms_midxAbs_α ht
        have hα_pos : 1 ≤ midxAbs t.α := hα_bounds.2 hα₀_ne
        have hα_le : midxAbs t.α ≤ T - 1 := hα_bounds.1.trans hle
        have hα_zero_t := faa_hol_tail_of_holProd_ne_zero hmk step1.2.2.1 ht hzero hhol
        have hm_ne : (unitMidx m : Fin n → ℕ) ≠ 0 := fun h0 => by
          have := congrFun h0 m
          simp [unitMidx] at this
        have hβ_bounds := Catlin.Standard.Holomorphic.faaTerms_midxAbs_β ht
        have hβ_len : t.antiBlocks.length = 1 := by
          have hle1 : midxAbs t.β ≤ 1 := by simpa [unitMidx, midxAbs] using hβ_bounds.1
          have hge1 : 1 ≤ midxAbs t.β := hβ_bounds.2 hm_ne
          rw [← t.midxAbs_β]
          omega
        obtain ⟨c, hc_eq⟩ := _root_.List.length_eq_one_iff.mp hβ_len
        have hc_mem : c ∈ t.antiBlocks := by simp [hc_eq]
        have hsum_anti := Catlin.Standard.Holomorphic.faaTerms_antiBlocks_sum ht
        rw [hc_eq, _root_.List.map_singleton, _root_.List.sum_singleton] at hsum_anti
        have hc1 : c.1 = unitMidx m := hsum_anti
        have hcw : wirt c.1 0 (fun y => G y c.2) 0 ≠ 0 := fun hz =>
          hanti (t.antiProd_eq_zero_of_mem hc_mem hz)
        rw [hc1] at hcw
        change wirt (Pi.single m 1) 0 (fun y => G y c.2) 0 ≠ 0 at hcw
        rw [Catlin.Standard.Holomorphic.wirt_single_left m] at hcw
        rw [step1.2.1 m c.2 hmk] at hcw
        have hc2 : c.2 = m := by
          by_contra hne
          exact hcw (by simp [hne])
        have htβ : t.β = unitMidx m := by
          apply funext; intro r
          rw [t.β_apply r, hc_eq]
          simp [hc2, unitMidx, Pi.single_apply, eq_comm]
        have hw : wirt t.α t.β (cplx f) 0 = 0 := by
          rw [htβ]
          exact hf_LJ t.α hα_pos hα_le hα_zero_t
        simp [hw]
  have step5 :
      ∀ m : Fin n, m < k → ∀ {f : Cn n → ℝ},
        (f ∘ G) 0 = f 0 ∧
        (ContDiffAt ℝ (1 : ℕ) f 0 → dz m (cplx (f ∘ G)) 0 = dz m (cplx f) 0) ∧
        (ContDiffAt ℝ (2 : ℕ) f 0 →
          dz m (dzbar m (cplx (f ∘ G))) 0 = dz m (dzbar m (cplx f)) 0) := by
    intro m hmk f
    refine ⟨by simp [Function.comp_apply, hG.map_zero], ?_, ?_⟩
    · intro hf1
      have hfc : DifferentiableAt ℝ (cplx f) (G 0) := by
        rw [hG.map_zero]
        exact (cplx_contDiffAt hf1).differentiableAt (by simp)
      have hcomp : cplx (f ∘ G) = cplx f ∘ G := rfl
      rw [hcomp, Catlin.dz_comp_holomorphic hfc (hG.differentiable 0) m, hG.map_zero]
      simp [step1.2.1 m _ hmk]
    · intro hf2
      have hfc2 : ContDiffAt ℝ 2 (cplx f) (G 0) := by
        rw [hG.map_zero]
        exact_mod_cast cplx_contDiffAt hf2
      have hcomp : cplx (f ∘ G) = cplx f ∘ G := rfl
      rw [hcomp, Catlin.dz_dzbar_comp_holomorphic isOpen_univ hG.differentiable.differentiableOn
        (Set.mem_univ 0) hfc2 m m, hG.map_zero]
      simp [step1.2.1 m _ hmk]
  exact ⟨fun m hmk {f} => ⟨step3 m hmk, step4 m hmk, step5 m hmk⟩, step2⟩

end Catlin.C87.W7b
