import Catlin.C87.W6a.Setting
import Catlin.Cited.Grassmannian

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W6

private lemma isOpen_dense_iInter_of_finite {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {s : ι → Set X} (ho : ∀ i, IsOpen (s i)) (hd : ∀ i, Dense (s i)) :
    IsOpen (⋂ i, s i) ∧ Dense (⋂ i, s i) := by
  have hfin : ∀ t : Finset ι, IsOpen (⋂ i ∈ t, s i) ∧ Dense (⋂ i ∈ t, s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have heq : (⋂ i ∈ (∅ : Finset ι), s i) = Set.univ := by ext; simp
      rw [heq]
      exact ⟨isOpen_univ, dense_univ⟩
    | insert a t _ ih =>
      have heq : (⋂ i ∈ insert a t, s i) = s a ∩ ⋂ i ∈ t, s i := by
        ext x
        simp
      rw [heq]
      exact ⟨(ho a).inter ih.1, (hd a).inter_of_isOpen_left ih.2 (ho a)⟩
  have huniv : (⋂ i, s i) = ⋂ i ∈ (Finset.univ : Finset ι), s i := by
    ext x
    simp
  rw [huniv]
  exact hfin Finset.univ

/-- [c87:aux:W6-flags] Generic existence of flags `S_1 ⊂ ⋯ ⊂ S_d` whose `k`-dimensional steps lie in prescribed dense open subsets `E_k ⊆ Gr(k, n)`. -/
theorem flags {d n : ℕ} (hd_pos : 1 ≤ d) (hd_le : d ≤ n)
    {E : (k : ℕ) → Set (Gr k n)}
    (hE_open : ∀ k : ℕ, 1 ≤ k → k ≤ d → IsOpen (E k))
    (hE_dense : ∀ k : ℕ, 1 ≤ k → k ≤ d → Dense (E k)) :
    IsGenericSet {Sd : Gr d n |
      ∃ S : (k : ℕ) → 1 ≤ k → k ≤ d → Gr k n,
        S d hd_pos le_rfl = Sd ∧
        (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d), S k hk1 hkd ∈ E k) ∧
        (∀ (k : ℕ) (hk1 : 1 ≤ k) (hklt : k < d),
          (S k hk1 (le_of_lt hklt)).subspace ≤ (S (k + 1) (by omega) hklt).subspace)} := by
  rcases d with _ | d'
  · exfalso; omega
  have hfl := Catlin.Cited.grassmannian.2.2.1 (d := d' + 1) (n := n) hd_le
  let p : (k : Fin (d' + 1)) →
      Catlin.Standard.Calculus.Grassmannian.FlagSpace (d' + 1) n → Gr (k.val + 1) n :=
    Catlin.Standard.Calculus.Grassmannian.flagProj (d := d' + 1) (n := n)
  have step1 : ∀ k : Fin (d' + 1), IsOpen (p k ⁻¹' E (k.val + 1)) ∧ Dense (p k ⁻¹' E (k.val + 1)) := by
    intro k
    have hk_open : IsOpen (E (k.val + 1)) := hE_open (k.val + 1) (by omega) k.isLt
    have hk_dense : Dense (E (k.val + 1)) := hE_dense (k.val + 1) (by omega) k.isLt
    have hp := hfl.2 k
    refine ⟨hk_open.preimage hp.1, dense_iff_inter_open.mpr ?_⟩
    intro O hO_open hO_ne
    have hIm_open : IsOpen (p k '' O) := hp.2.1 O hO_open
    have hIm_ne : (p k '' O).Nonempty := hO_ne.image (p k)
    obtain ⟨y, hy_im, hy_E⟩ := (dense_iff_inter_open.mp hk_dense) (p k '' O) hIm_open hIm_ne
    obtain ⟨F, hFO, rfl⟩ := hy_im
    exact ⟨F, hFO, hy_E⟩
  let calE : Set (Catlin.Standard.Calculus.Grassmannian.FlagSpace (d' + 1) n) :=
    ⋂ k : Fin (d' + 1), p k ⁻¹' E (k.val + 1)
  have step2 : IsOpen calE ∧ Dense calE :=
    isOpen_dense_iInter_of_finite (fun k => (step1 k).1) (fun k => (step1 k).2)
  let pd := p ⟨d', Nat.lt_succ_self d'⟩
  have step3 : IsOpen (pd '' calE) ∧ Dense (pd '' calE) ∧
      pd '' calE ⊆ {Sd : Gr (d' + 1) n |
        ∃ S : (k : ℕ) → 1 ≤ k → k ≤ d' + 1 → Gr k n,
          S (d' + 1) hd_pos le_rfl = Sd ∧
          (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d' + 1), S k hk1 hkd ∈ E k) ∧
          (∀ (k : ℕ) (hk1 : 1 ≤ k) (hklt : k < d' + 1),
            (S k hk1 (le_of_lt hklt)).subspace ≤ (S (k + 1) (by omega) hklt).subspace)} := by
    have hpd := hfl.2 ⟨d', Nat.lt_succ_self d'⟩
    refine ⟨hpd.2.1 calE step2.1, dense_iff_inter_open.mpr ?_, ?_⟩
    · intro O' hO'_open hO'_ne
      obtain ⟨Sd, hSd⟩ := hO'_ne
      obtain ⟨F₀, hF₀⟩ := hpd.2.2 Sd
      have hF₀' : pd F₀ = Sd := hF₀
      have hpre_open : IsOpen (pd ⁻¹' O') := hO'_open.preimage hpd.1
      have hpre_ne : (pd ⁻¹' O').Nonempty := ⟨F₀, by rw [Set.mem_preimage, hF₀']; exact hSd⟩
      obtain ⟨F, hFO', hFcalE⟩ := (dense_iff_inter_open.mp step2.2) (pd ⁻¹' O') hpre_open hpre_ne
      exact ⟨pd F, hFO', F, hFcalE, rfl⟩
    · rintro Sd ⟨F, hFcalE, rfl⟩
      let S : (k : ℕ) → 1 ≤ k → k ≤ d' + 1 → Gr k n := fun k hk1 hkd =>
        { subspace := (F.1 ⟨k - 1, by omega⟩).subspace
          finrank_eq := by
            have h := (F.1 ⟨k - 1, by omega⟩).finrank_eq
            dsimp at h
            omega }
      refine ⟨S, ?_, ?_, ?_⟩
      · ext x
        rfl
      · intro k hk1 hkd
        rcases k with _ | k'
        · exfalso; omega
        have hkF : F.1 ⟨k', by omega⟩ ∈ E (k' + 1) := Set.mem_iInter.mp hFcalE ⟨k', by omega⟩
        have heq : S (k' + 1) hk1 hkd = F.1 ⟨k', by omega⟩ := by
          ext x
          rfl
        rw [heq]
        exact hkF
      · intro k hk1 hklt
        have hle := F.2 ⟨k - 1, by omega⟩ (by dsimp; omega)
        have hidx : (⟨(⟨k - 1, by omega⟩ : Fin (d' + 1)).val + 1, by dsimp; omega⟩ : Fin (d' + 1)) =
            ⟨(k + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        change (F.1 ⟨k - 1, by omega⟩).subspace ≤ (F.1 ⟨(k + 1) - 1, by omega⟩).subspace
        rw [← hidx]
        exact hle
  exact ⟨pd '' calE, step3.1, step3.2.1, step3.2.2⟩

end Catlin.C87.W6
