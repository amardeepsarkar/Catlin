import Catlin.C87.W5a.Hq
import Catlin.Cited.SpectralHermitian
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

private theorem cn_sum_apply {n : ℕ} (s : Finset (Fin n)) (v : Fin n → Cn n) (j : Fin n) :
    (∑ l ∈ s, v l) j = ∑ l ∈ s, v l j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

private theorem frameCoeff_sum {n p q : ℕ} (L : Fin n → Cn n) (s : Finset (Fin n))
    (g : Fin n → FormFiber n p q) :
    frameCoeff L (∑ l ∈ s, g l) = ∑ l ∈ s, frameCoeff L (g l) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, frameCoeff_add, ih]

private theorem fiberMetricInner_sum_left {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset (Fin n)) (g : Fin n → FormFiber n p q) (h : FormFiber n p q) :
    fiberMetricInner G (∑ l ∈ s, g l) h = ∑ l ∈ s, fiberMetricInner G (g l) h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, fiberMetricInner_add_left, ih]

private theorem fiberMetricInner_sum_right {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (f : FormFiber n p q) (s : Finset (Fin n)) (g : Fin n → FormFiber n p q) :
    fiberMetricInner G f (∑ m ∈ s, g m) = ∑ m ∈ s, fiberMetricInner G f (g m) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, fiberMetricInner_add_right, ih]

private theorem leviMatrixAt_unitary_transform {n : ℕ} (lam : Cn n → ℝ) (L L' : Fin n → Cn n)
    (z : Cn n) (U : Matrix (Fin n) (Fin n) ℂ)
    (hL' : ∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j) :
    leviMatrixAt lam L' z = U * leviMatrixAt lam L z * U.conjTranspose := by
  ext a b
  have hLa : ∀ j : Fin n, L' a j = ∑ l : Fin n, U a l * L l j := by
    intro j
    rw [hL' a, cn_sum_apply]
    rfl
  have hLb : ∀ k : Fin n, L' b k = ∑ m : Fin n, U b m * L m k := by
    intro k
    rw [hL' b, cn_sum_apply]
    rfl
  have hL : (leviMatrixAt lam L' z) a b =
      ∑ l : Fin n, ∑ m : Fin n,
        U a l * (∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k (cplx lam)) z * L l j * conj (L m k)) *
          conj (U b m) := by
    simp only [leviMatrixAt, Matrix.of_apply, leviAt_def, hLa, hLb]
    calc (∑ j : Fin n, ∑ k : Fin n,
          dz j (dzbar k (cplx lam)) z * (∑ l : Fin n, U a l * L l j) *
            conj (∑ m : Fin n, U b m * L m k))
        = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
            U a l * (dz j (dzbar k (cplx lam)) z * L l j * conj (L m k)) * conj (U b m) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            have h1 : dz j (dzbar k (cplx lam)) z * (∑ l : Fin n, U a l * L l j) =
                ∑ l : Fin n, dz j (dzbar k (cplx lam)) z * (U a l * L l j) := Finset.mul_sum _ _ _
            rw [h1, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by
              rw [map_mul]
              ring
      _ = ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            U a l * (dz j (dzbar k (cplx lam)) z * L l j * conj (L m k)) * conj (U b m) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            U a l * (dz j (dzbar k (cplx lam)) z * L l j * conj (L m k)) * conj (U b m) :=
            Finset.sum_comm
      _ = ∑ l : Fin n, ∑ m : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            U a l * (dz j (dzbar k (cplx lam)) z * L l j * conj (L m k)) * conj (U b m) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            calc _ = ∑ j : Fin n, ∑ m : Fin n, ∑ k : Fin n,
                      U a l * (dz j (dzbar k (cplx lam)) z * L l j * conj (L m k)) * conj (U b m) :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
  rw [hL]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, leviMatrixAt, Matrix.of_apply,
    leviAt_def, RCLike.star_def, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem frameMatrix_unitary_eq {n : ℕ} (L L' : Fin n → Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ)
    (hL' : ∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j) :
    frameMatrix L' = frameMatrix L * U.transpose := by
  ext i a
  simp only [frameMatrix, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hL' a, cn_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change U a j * L j i = L j i * U a j
  ring

private theorem isOrthonormalAt_unitary_transform {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    {L L' : Fin n → Cn n} (hL : IsOrthonormalAt G L)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hL' : ∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j) :
    IsOrthonormalAt G L' := by
  rw [isOrthonormalAt_iff_matrix]
  have hfm : frameMatrix L' = frameMatrix L * U.transpose := frameMatrix_unitary_eq L L' U hL'
  have hmat : (frameMatrix L).transpose * G * (frameMatrix L).map conj = 1 :=
    (isOrthonormalAt_iff_matrix G L).mp hL
  have hU1 : U * U.conjTranspose = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hmap : (frameMatrix L * U.transpose).map conj =
      (frameMatrix L).map conj * U.conjTranspose := by
    rw [Matrix.map_mul]
    rfl
  calc (frameMatrix L').transpose * G * (frameMatrix L').map conj
      = (frameMatrix L * U.transpose).transpose * G * (frameMatrix L * U.transpose).map conj := by
          rw [hfm]
    _ = (U * (frameMatrix L).transpose) * G * ((frameMatrix L).map conj * U.conjTranspose) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, hmap]
    _ = U * ((frameMatrix L).transpose * G * (frameMatrix L).map conj) * U.conjTranspose := by
          simp only [Matrix.mul_assoc]
    _ = U * 1 * U.conjTranspose := by rw [hmat]
    _ = 1 := by rw [Matrix.mul_one, hU1]

private theorem tupleCoeff_exteriorMap_left {n p s : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (c : FormFiber n p s)
    (I : MultiIdx n p) (t : Fin s → Fin n) :
    FormFiber.tupleCoeff (exteriorMap A B c) I.toTuple t =
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
        FormFiber.coeff c I' J' * (A.submatrix I'.toTuple I.toTuple).det *
          (B.submatrix J'.toTuple t).det := by
  by_cases ht : Function.Injective t
  · let J : MultiIdx n s := MultiIdx.ofTuple ht
    let π : Equiv.Perm (Fin s) := sortPerm ht
    have hπ : J.toTuple ∘ π = t := toTuple_comp_sortPerm ht
    have htc : FormFiber.tupleCoeff (exteriorMap A B c) I.toTuple t =
        ((Equiv.Perm.sign π : ℤ) : ℂ) * FormFiber.coeff (exteriorMap A B c) I J := by
      have h1 : FormFiber.tupleCoeff (exteriorMap A B c) (I.toTuple ∘ (1 : Equiv.Perm (Fin p)))
          (J.toTuple ∘ π) =
          ((Equiv.Perm.sign (1 : Equiv.Perm (Fin p)) : ℤ) : ℂ) *
            ((Equiv.Perm.sign π : ℤ) : ℂ) *
              FormFiber.tupleCoeff (exteriorMap A B c) I.toTuple J.toTuple :=
        FormFiber.tupleCoeff_comp_perm (exteriorMap A B c) I.toTuple J.toTuple 1 π
      simpa [hπ] using h1
    rw [htc]
    simp only [exteriorMap, FormFiber.coeff_ofCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
    have hdet : ((Equiv.Perm.sign π : ℤ) : ℂ) * (B.submatrix J'.toTuple J.toTuple).det =
        (B.submatrix J'.toTuple t).det := by
      rw [← det_submatrix_comp_perm B J'.toTuple J.toTuple π, hπ]
    rw [← hdet]
    ring
  · have hlhs : FormFiber.tupleCoeff (exteriorMap A B c) I.toTuple t = 0 := by
      unfold FormFiber.tupleCoeff
      exact tupleExt_of_not_injective_right _ I.toTuple ht
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun I' _ => Finset.sum_eq_zero fun J' _ => ?_
    simp only [Function.Injective, not_forall] at ht
    obtain ⟨a₁, a₂, hta, hne⟩ := ht
    have hdet0 : (B.submatrix J'.toTuple t).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i => by simp [hta])
    simp [hdet0]

private theorem toTuple_comp_succAbove {n r : ℕ} (J' : MultiIdx n (r + 1)) (i : Fin (r + 1)) :
    J'.toTuple ∘ i.succAbove = (J'.erase (J'.toTuple i) (J'.toTuple_mem i)).toTuple := by
  let l := J'.toTuple i
  have hl : l ∈ J'.1 := J'.toTuple_mem i
  let K' := J'.erase l hl
  have hmem : ∀ s : Fin r, J'.toTuple (i.succAbove s) ∈ K'.1 := by
    intro s
    rw [MultiIdx.coe_erase, Finset.mem_erase]
    refine ⟨?_, J'.toTuple_mem _⟩
    intro heq
    exact Fin.succAbove_ne i s (J'.injective_toTuple heq)
  have hmono : StrictMono (J'.toTuple ∘ i.succAbove) :=
    J'.strictMono_toTuple.comp (Fin.strictMono_succAbove i)
  exact Finset.orderEmbOfFin_unique K'.2 hmem hmono

private theorem neg_one_pow_eq_wedgeSign_erase {n r : ℕ} (J' : MultiIdx n (r + 1))
    (i : Fin (r + 1)) :
    (-1 : ℂ) ^ (i : ℕ) = wedgeSign (J'.erase (J'.toTuple i) (J'.toTuple_mem i)).1 (J'.toTuple i) := by
  let l := J'.toTuple i
  have hl : l ∈ J'.1 := J'.toTuple_mem i
  let K' := J'.erase l hl
  have hmap : Finset.map ⟨J'.toTuple, J'.injective_toTuple⟩ (Finset.Iio i) = K'.1.filter (· < l) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Iio, Function.Embedding.coeFn_mk, Finset.mem_filter,
      K', MultiIdx.coe_erase, Finset.mem_erase]
    constructor
    · rintro ⟨s, hsi, rfl⟩
      have hlt : J'.toTuple s < l := J'.strictMono_toTuple hsi
      exact ⟨⟨hlt.ne, J'.toTuple_mem s⟩, hlt⟩
    · rintro ⟨⟨_, hxJ⟩, hxl⟩
      obtain ⟨s, rfl⟩ := (J'.mem_iff_exists_toTuple x).mp hxJ
      exact ⟨s, J'.strictMono_toTuple.lt_iff_lt.mp hxl, rfl⟩
  have hcard : (K'.1.filter (· < l)).card = (i : ℕ) := by
    rw [← hmap, Finset.card_map, Fin.card_Iio]
  simp only [wedgeSign, CConvexGromov.wedgeSign]
  change (-1 : ℂ) ^ (i : ℕ) = (-1 : ℂ) ^ (K'.1.filter (· < l)).card
  rw [hcard]

private theorem annihilateBarCoeff_exteriorMap {n p r : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (c : FormFiber n p (r + 1)) (a : Fin n) :
    annihilateBarCoeff a (exteriorMap A B c) =
      ∑ l : Fin n, B l a • exteriorMap A B (annihilateBarCoeff l c) := by
  apply FormFiber.ext
  intro I K
  have hcoeff_sum : ∀ (s : Finset (Fin n)) (g : Fin n → FormFiber n p r),
      FormFiber.coeff (∑ l ∈ s, g l) I K = ∑ l ∈ s, FormFiber.coeff (g l) I K := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, FormFiber.coeff_add, ih]
  rw [hcoeff_sum]
  have hlhs : FormFiber.coeff (annihilateBarCoeff a (exteriorMap A B c)) I K =
      koszulSign p *
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          FormFiber.coeff c I' J' * (A.submatrix I'.toTuple I.toTuple).det *
            (B.submatrix J'.toTuple (Fin.cons (α := fun _ => Fin n) a K.toTuple)).det := by
    change koszulSign p * FormFiber.prependBar (exteriorMap A B c) I a K = _
    rw [← FormFiber.tupleCoeff_cons_bar, tupleCoeff_exteriorMap_left]
  rw [hlhs]
  have hdet_exp : ∀ J' : MultiIdx n (r + 1),
      (B.submatrix J'.toTuple (Fin.cons (α := fun _ => Fin n) a K.toTuple)).det =
        ∑ l ∈ J'.1.attach,
          B l.1 a * wedgeSign (J'.erase l.1 l.2).1 l.1 *
            (B.submatrix (J'.erase l.1 l.2).toTuple K.toTuple).det := by
    intro J'
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_bij (fun i _ => ⟨J'.toTuple i, J'.toTuple_mem i⟩)
      (fun i _ => Finset.mem_attach _ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ heq
      have hsub : J'.toTuple i₁ = J'.toTuple i₂ := congrArg Subtype.val heq
      exact J'.injective_toTuple hsub
    · rintro ⟨x, hx⟩ _
      obtain ⟨i, rfl⟩ := (J'.mem_iff_exists_toTuple x).mp hx
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro i _
      dsimp only
      have h0 : (B.submatrix J'.toTuple (Fin.cons (α := fun _ => Fin n) a K.toTuple)) i 0 =
          B (J'.toTuple i) a := rfl
      have hsub : (B.submatrix J'.toTuple (Fin.cons (α := fun _ => Fin n) a K.toTuple)).submatrix
          i.succAbove Fin.succ =
          B.submatrix (J'.erase (J'.toTuple i) (J'.toTuple_mem i)).toTuple K.toTuple := by
        ext x y
        change B (J'.toTuple (i.succAbove x)) (Fin.cons (α := fun _ => Fin n) a K.toTuple y.succ) =
          B ((J'.erase (J'.toTuple i) (J'.toTuple_mem i)).toTuple x) (K.toTuple y)
        rw [Fin.cons_succ]
        have hcomp := congrFun (toTuple_comp_succAbove J' i) x
        exact congrArg (fun u => B u (K.toTuple y)) hcomp
      rw [h0, hsub, neg_one_pow_eq_wedgeSign_erase J' i]
      ring
  have hinner : ∀ I' : MultiIdx n p,
      (∑ J' : MultiIdx n (r + 1),
        FormFiber.coeff c I' J' * (A.submatrix I'.toTuple I.toTuple).det *
          (B.submatrix J'.toTuple (Fin.cons (α := fun _ => Fin n) a K.toTuple)).det) =
      ∑ K' : MultiIdx n r, ∑ l : Fin n,
        B l a * FormFiber.prependBar c I' l K' *
          (A.submatrix I'.toTuple I.toTuple).det * (B.submatrix K'.toTuple K.toTuple).det := by
    intro I'
    simp_rw [hdet_exp, Finset.mul_sum]
    have hattach := MultiIdx.sum_attach_eq_sum_insert (n := n) (q := r) (fun l J' hl =>
      FormFiber.coeff c I' J' * (A.submatrix I'.toTuple I.toTuple).det *
        (B l a * wedgeSign (J'.erase l hl).1 l *
          (B.submatrix (J'.erase l hl).toTuple K.toTuple).det))
    have hrewrite : (∑ J' : MultiIdx n (r + 1), ∑ l ∈ J'.1.attach,
        FormFiber.coeff c I' J' * (A.submatrix I'.toTuple I.toTuple).det *
          (B l.1 a * wedgeSign (J'.erase l.1 l.2).1 l.1 *
            (B.submatrix (J'.erase l.1 l.2).toTuple K.toTuple).det)) =
        ∑ J' : MultiIdx n (r + 1), ∑ l ∈ J'.1.attach,
          (fun (j : Fin n) (L : MultiIdx n (r + 1)) (hj : j ∈ L.1) =>
            FormFiber.coeff c I' L * (A.submatrix I'.toTuple I.toTuple).det *
              (B j a * wedgeSign (L.erase j hj).1 j *
                (B.submatrix (L.erase j hj).toTuple K.toTuple).det)) l.1 J' l.2 :=
      rfl
    rw [hrewrite, hattach]
    refine Finset.sum_congr rfl fun K' _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ K'.1
    · have hp0 : FormFiber.prependBar c I' l K' = 0 := by
        simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hl]
      simp [hl, hp0]
    · have hp1 : FormFiber.prependBar c I' l K' =
          wedgeSign K'.1 l * FormFiber.coeff c I' (MultiIdx.insert l K' hl) := by
        simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hl]
      simp only [hl, not_false_eq_true, ↓reduceDIte, MultiIdx.erase_insert, hp1]
      ring
  simp_rw [hinner, Finset.mul_sum]
  calc (∑ I' : MultiIdx n p, ∑ K' : MultiIdx n r, ∑ l : Fin n,
        koszulSign p * (B l a * FormFiber.prependBar c I' l K' *
          (A.submatrix I'.toTuple I.toTuple).det * (B.submatrix K'.toTuple K.toTuple).det))
      = ∑ I' : MultiIdx n p, ∑ l : Fin n, ∑ K' : MultiIdx n r,
          B l a * (FormFiber.coeff (annihilateBarCoeff l c) I' K' *
            (A.submatrix I'.toTuple I.toTuple).det * (B.submatrix K'.toTuple K.toTuple).det) := by
          refine Finset.sum_congr rfl fun I' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun K' _ => ?_
          change _ = B l a * ((koszulSign p * FormFiber.prependBar c I' l K') * _ * _)
          ring
    _ = ∑ l : Fin n, ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n r,
          B l a * (FormFiber.coeff (annihilateBarCoeff l c) I' K' *
            (A.submatrix I'.toTuple I.toTuple).det * (B.submatrix K'.toTuple K.toTuple).det) :=
          Finset.sum_comm
    _ = ∑ l : Fin n, FormFiber.coeff (B l a • exteriorMap A B (annihilateBarCoeff l c)) I K := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [FormFiber.coeff_smul, exteriorMap, FormFiber.coeff_ofCoeff, Finset.mul_sum]
          exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => rfl

private theorem annihilateBar_unitary_transform {n p r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℂ} {L L' : Fin n → Cn n}
    (hL : IsOrthonormalAt G L)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hL' : ∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j)
    (f : FormFiber n p (r + 1)) (a : Fin n) :
    annihilateBar L' a f = ∑ l : Fin n, conj (U a l) • annihilateBar L l f := by
  have hL'orth : IsOrthonormalAt G L' := isOrthonormalAt_unitary_transform hL hU hL'
  have hdet := hL.det_frameMatrix_ne_zero
  have hdet' := hL'orth.det_frameMatrix_ne_zero
  have hfm : frameMatrix L' = frameMatrix L * U.transpose := frameMatrix_unitary_eq L L' U hL'
  have hconj_eq : U.transpose.map conj = U.conjTranspose := rfl
  have hfc : frameCoeff L' (annihilateBar L' a f) =
      frameCoeff L' (∑ l : Fin n, conj (U a l) • annihilateBar L l f) := by
    calc frameCoeff L' (annihilateBar L' a f)
        = annihilateBarCoeff a (frameCoeff L' f) := frameCoeff_ofFrameCoeff hdet' _
      _ = annihilateBarCoeff a (exteriorMap U.transpose U.conjTranspose (frameCoeff L f)) := by
            rw [frameCoeff_mul_matrix hfm f, hconj_eq]
      _ = ∑ l : Fin n, U.conjTranspose l a •
            exteriorMap U.transpose U.conjTranspose (annihilateBarCoeff l (frameCoeff L f)) :=
            annihilateBarCoeff_exteriorMap U.transpose U.conjTranspose (frameCoeff L f) a
      _ = ∑ l : Fin n, conj (U a l) • frameCoeff L' (annihilateBar L l f) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            have h1 : U.conjTranspose l a = conj (U a l) := rfl
            rw [h1, ← frameCoeff_ofFrameCoeff hdet (annihilateBarCoeff l (frameCoeff L f)),
              ← hconj_eq, ← frameCoeff_mul_matrix hfm]
            rfl
      _ = frameCoeff L' (∑ l : Fin n, conj (U a l) • annihilateBar L l f) := by
            rw [frameCoeff_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            exact (frameCoeff_smul L' (conj (U a l)) (annihilateBar L l f)).symm
  calc annihilateBar L' a f
      = ofFrameCoeff L' (frameCoeff L' (annihilateBar L' a f)) :=
          (ofFrameCoeff_frameCoeff hdet' _).symm
    _ = ofFrameCoeff L' (frameCoeff L' (∑ l : Fin n, conj (U a l) • annihilateBar L l f)) := by
          rw [hfc]
    _ = ∑ l : Fin n, conj (U a l) • annihilateBar L l f := ofFrameCoeff_frameCoeff hdet' _

private theorem HqOfMatrix_diagonal_succ {n p r : ℕ} (μ : Fin n → ℝ)
    (c : FormFiber n p (r + 1)) :
    HqOfMatrix (Matrix.diagonal (fun i => (μ i : ℂ))) c =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
        (∑ a ∈ J.1, μ a) * ‖FormFiber.coeff c I J‖ ^ 2 := by
  unfold HqOfMatrix
  have hdiag_inner : ∀ (I : MultiIdx n p) (K : MultiIdx n r) (a : Fin n),
      (∑ b : Fin n,
        Matrix.diagonal (fun i => (μ i : ℂ)) a b * FormFiber.prependBar c I a K *
          conj (FormFiber.prependBar c I b K)) =
      ((μ a * ‖FormFiber.prependBar c I a K‖ ^ 2 : ℝ) : ℂ) := by
    intro I K a
    rw [Fintype.sum_eq_single a (fun b hb => by simp [Matrix.diagonal_apply_ne _ hb.symm])]
    simp only [Matrix.diagonal_apply_eq]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  simp_rw [hdiag_inner, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hI : (∑ K : MultiIdx n r, ∑ a : Fin n, μ a * ‖FormFiber.prependBar c I a K‖ ^ 2) =
      ∑ K : MultiIdx n r, ∑ a : Fin n,
        if ha : a ∉ K.1 then μ a * ‖FormFiber.coeff c I (MultiIdx.insert a K ha)‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun a _ => ?_
    change μ a * ‖formCoeffExt (FormFiber.coeff c I) a K‖ ^ 2 = _
    rw [norm_formCoeffExt]
    by_cases ha : a ∈ K.1
    · simp [ha]
    · simp [ha]
  change (∑ K : MultiIdx n r, ∑ a : Fin n, μ a * ‖FormFiber.prependBar c I a K‖ ^ 2) = _
  rw [hI, ← MultiIdx.sum_mem_eq_sum_insert (fun a J => μ a * ‖FormFiber.coeff c I J‖ ^ 2)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.sum_mul]

/-- [pde:lem:Hq-eigen] Unitary frame invariance and eigenvalue bounds for `H_q(λ)(z, f)` in terms of the smallest-eigenvalue sums of `Λ(z) = (λ_{j k̄}(z))_{j,k}`. -/
theorem HqEigen {n p q : ℕ} (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n} (hL : IsOrthonormalAt G L)
    {lam : Cn n → ℝ} {z : Cn n}
    (hlam : ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ z ∈ U₀ ∧ ContDiffOn ℝ 2 lam U₀) :
    let Λ := leviMatrixAt lam L z
    (∀ (U : Matrix (Fin n) (Fin n) ℂ) (L' : Fin n → Cn n),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      (∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j) →
      (∀ f : FormFiber n p q, Hq lam L' z f = Hq lam L z f) ∧
      leviMatrixAt lam L' z = U * Λ * U.conjTranspose ∧
      ∀ r : ℕ, sumSmallestEig (leviMatrixAt lam L' z) r = sumSmallestEig Λ r) ∧
    ((∀ f : FormFiber n p q, sumSmallestEig Λ q * fiberMetricNormSq G f ≤ Hq lam L z f) ∧
      ∃ f : FormFiber n p q, f ≠ 0 ∧
        Hq lam L z f = sumSmallestEig Λ q * fiberMetricNormSq G f) ∧
    ((∀ c : ℝ,
        (∀ f : FormFiber n p q, c * fiberMetricNormSq G f ≤ Hq lam L z f) ↔
          c ≤ sumSmallestEig Λ q) ∧
      ((∀ f : FormFiber n p q, 0 ≤ Hq lam L z f) ↔ 0 ≤ sumSmallestEig Λ q)) ∧
    (∑ j : Fin n, Λ j j = (sumSmallestEig Λ n : ℂ) ∧
      ((n : ℝ) / (q : ℝ)) * sumSmallestEig Λ q ≤ sumSmallestEig Λ n) := by
  dsimp only
  set Λ : Matrix (Fin n) (Fin n) ℂ := leviMatrixAt lam L z
  have step1 : ∀ (U : Matrix (Fin n) (Fin n) ℂ) (L' : Fin n → Cn n),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      (∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j) →
      IsOrthonormalAt G L' ∧
      ∀ (f : FormFiber n p q) (a : Fin n),
        annihilateBar L' a f = ∑ l : Fin n, conj (U a l) • annihilateBar L l f := by
    intro U L' hU hL'
    refine ⟨isOrthonormalAt_unitary_transform hL hU hL', ?_⟩
    obtain ⟨r, hqr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    subst hqr
    exact fun f a => annihilateBar_unitary_transform hL hU hL' f a
  have step2 : Λ.IsHermitian ∧
      ∀ (U : Matrix (Fin n) (Fin n) ℂ) (L' : Fin n → Cn n),
        (∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j) →
        leviMatrixAt lam L' z = U * Λ * U.conjTranspose := by
    refine ⟨?_, ?_⟩
    · obtain ⟨U₀, hU₀, hzU₀, hlam_cd⟩ := hlam
      have hcplx : ContDiffAt ℝ 2 (cplx lam) z :=
        hlam_cd.cplx.contDiffAt (hU₀.mem_nhds hzU₀)
      exact isHermitian_leviMatrixAt (fun a b => dz_dzbar_comm hcplx b a) L
    · intro U L' hL'
      exact leviMatrixAt_unitary_transform lam L L' z U hL'
  have step3 : ∀ (U : Matrix (Fin n) (Fin n) ℂ) (L' : Fin n → Cn n),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      (∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j) →
      (∀ f : FormFiber n p q, Hq lam L' z f = Hq lam L z f) ∧
      leviMatrixAt lam L' z = U * Λ * U.conjTranspose ∧
      ∀ r : ℕ, sumSmallestEig (leviMatrixAt lam L' z) r = sumSmallestEig Λ r := by
    intro U L' hU hL'
    have hmat : leviMatrixAt lam L' z = U * Λ * U.conjTranspose := step2.2 U L' hL'
    refine ⟨?_, hmat, ?_⟩
    · intro f
      obtain ⟨hL'orth, hann⟩ := step1 U L' hU hL'
      rw [Hq_eq_sum_annihilateBar hL'orth, Hq_eq_sum_annihilateBar hL]
      congr 1
      have hterm : ∀ a b : Fin n,
          leviMatrixAt lam L' z a b * fiberMetricInner G (annihilateBar L' a f) (annihilateBar L' b f) =
            (U * Λ * U.conjTranspose) a b *
              ∑ l : Fin n, ∑ m : Fin n,
                conj (U a l) * U b m *
                  fiberMetricInner G (annihilateBar L l f) (annihilateBar L m f) := by
        intro a b
        rw [hmat, hann f a, hann f b, fiberMetricInner_sum_left]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [fiberMetricInner_sum_right]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [fiberMetricInner_smul_left, fiberMetricInner_smul_right, Complex.conj_conj]
        ring
      simp_rw [hterm]
      exact Catlin.Cited.unitary_conj_sesquilinear_sum hU Λ
        (fun l m => fiberMetricInner G (annihilateBar L l f) (annihilateBar L m f))
    · intro r
      rw [hmat]
      exact Catlin.Cited.spectralHermitian_sumSmallestEig_conj Λ hU r
  have step4 : ∃ (U : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ) (L' : Fin n → Cn n),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      Monotone μ ∧
      U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ)) ∧
      (∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j) ∧
      IsOrthonormalAt G L' ∧
      ∀ f : FormFiber n p q,
        Hq lam L z f =
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            (∑ a ∈ J.1, μ a) * ‖FormFiber.coeff (frameCoeff L' f) I J‖ ^ 2 := by
    obtain ⟨U, μ, hU, hμ, hdiag, _⟩ := Catlin.Cited.spectralHermitian step2.1
    let L' : Fin n → Cn n := fun a => ∑ j : Fin n, U a j • L j
    have hL'def : ∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j := fun _ => rfl
    have hL'orth : IsOrthonormalAt G L' := (step1 U L' hU hL'def).1
    obtain ⟨hHq_eq, hmat, _⟩ := step3 U L' hU hL'def
    refine ⟨U, μ, L', hU, hμ, hdiag, hL'def, hL'orth, ?_⟩
    obtain ⟨r, hqr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    subst hqr
    intro f
    rw [← hHq_eq f, Hq, hmat, hdiag]
    exact HqOfMatrix_diagonal_succ μ (frameCoeff L' f)
  obtain ⟨U, μ, L', hU, hμ, hdiag, hL'def, hL', hHq_diag⟩ := step4
  have step5 : ∀ J : MultiIdx n q, sumSmallestEig Λ q ≤ ∑ a ∈ J.1, μ a := by
    intro J
    rw [Catlin.Cited.spectralHermitian_sumSmallestEig_eq step2.1 hU hμ hdiag hqn]
    exact Catlin.Cited.spectralHermitian_subset_sum_ge hμ J.1 J.2 hqn
  have step6 :
      (∀ f : FormFiber n p q, sumSmallestEig Λ q * fiberMetricNormSq G f ≤ Hq lam L z f) ∧
      ∃ f : FormFiber n p q, f ≠ 0 ∧
        Hq lam L z f = sumSmallestEig Λ q * fiberMetricNormSq G f := by
    refine ⟨?_, ?_⟩
    · intro f
      have hnorm : fiberMetricNormSq G f =
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ‖FormFiber.coeff (frameCoeff L' f) I J‖ ^ 2 := by
        rw [fiberMetricNormSq_eq_norm_sq_frameCoeff hL' f, FormFiber.norm_sq_eq]
      calc sumSmallestEig Λ q * fiberMetricNormSq G f
          = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              sumSmallestEig Λ q * ‖FormFiber.coeff (frameCoeff L' f) I J‖ ^ 2 := by
              rw [hnorm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun I _ => Finset.mul_sum _ _ _
        _ ≤ ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              (∑ a ∈ J.1, μ a) * ‖FormFiber.coeff (frameCoeff L' f) I J‖ ^ 2 := by
              refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
              exact mul_le_mul_of_nonneg_right (step5 J) (sq_nonneg _)
        _ = Hq lam L z f := (hHq_diag f).symm
    · let I₀ : MultiIdx n p := ⟨Finset.univ.map (Fin.castLEEmb hp), by simp⟩
      let J₀ : MultiIdx n q := ⟨Finset.univ.map (Fin.castLEEmb hqn), by simp⟩
      let c₀ : FormFiber n p q := FormFiber.ofCoeff fun I J => if I = I₀ ∧ J = J₀ then 1 else 0
      let f : FormFiber n p q := ofFrameCoeff L' c₀
      have hdet' : (frameMatrix L').det ≠ 0 := hL'.det_frameMatrix_ne_zero
      have hc₀ : frameCoeff L' f = c₀ := frameCoeff_ofFrameCoeff hdet' c₀
      have hf_ne : f ≠ 0 := by
        intro hf0
        have h0 : FormFiber.coeff (frameCoeff L' f) I₀ J₀ = 0 := by
          rw [hf0, frameCoeff_zero, FormFiber.coeff_zero]
        rw [hc₀] at h0
        simp [c₀] at h0
      have hJ₀_sum : ∑ a ∈ J₀.1, μ a = sumSmallestEig Λ q := by
        rw [Catlin.Cited.spectralHermitian_sumSmallestEig_eq step2.1 hU hμ hdiag hqn]
        exact (Catlin.Cited.spectralHermitian_subset_sum_attained hqn μ).2
      have hnorm_f : fiberMetricNormSq G f = 1 := by
        rw [fiberMetricNormSq_eq_norm_sq_frameCoeff hL' f, hc₀, FormFiber.norm_sq_eq]
        rw [Fintype.sum_eq_single I₀ (fun I hI => Finset.sum_eq_zero fun J _ => by simp [c₀, hI])]
        rw [Fintype.sum_eq_single J₀ (fun J hJ => by simp [c₀, hJ])]
        simp [c₀]
      have hHq_f : Hq lam L z f = sumSmallestEig Λ q * fiberMetricNormSq G f := by
        rw [hHq_diag f, hc₀, hnorm_f, mul_one]
        rw [Fintype.sum_eq_single I₀ (fun I hI => Finset.sum_eq_zero fun J _ => by simp [c₀, hI])]
        rw [Fintype.sum_eq_single J₀ (fun J hJ => by simp [c₀, hJ])]
        simp [c₀, hJ₀_sum]
      exact ⟨f, hf_ne, hHq_f⟩
  have step7 :
      (∀ c : ℝ,
        (∀ f : FormFiber n p q, c * fiberMetricNormSq G f ≤ Hq lam L z f) ↔
          c ≤ sumSmallestEig Λ q) ∧
      ((∀ f : FormFiber n p q, 0 ≤ Hq lam L z f) ↔ 0 ≤ sumSmallestEig Λ q) := by
    obtain ⟨h_lb, ⟨f₀, hf₀_ne, hf₀_eq⟩⟩ := step6
    have hnorm_nonneg : ∀ f : FormFiber n p q, 0 ≤ fiberMetricNormSq G f := fun f => by
      rw [fiberMetricNormSq_eq_norm_sq_frameCoeff hL f]
      exact sq_nonneg _
    have hf₀_pos : 0 < fiberMetricNormSq G f₀ := by
      refine lt_of_le_of_ne (hnorm_nonneg f₀) ?_
      intro heq
      have hnorm0 : ‖frameCoeff L f₀‖ = 0 := by
        have hsq : ‖frameCoeff L f₀‖ ^ 2 = 0 := by
          rw [← fiberMetricNormSq_eq_norm_sq_frameCoeff hL f₀]
          exact heq.symm
        exact sq_eq_zero_iff.mp hsq
      have hfc0 : frameCoeff L f₀ = 0 := norm_eq_zero.mp hnorm0
      apply hf₀_ne
      calc f₀ = ofFrameCoeff L (frameCoeff L f₀) :=
              (ofFrameCoeff_frameCoeff hL.det_frameMatrix_ne_zero f₀).symm
        _ = ofFrameCoeff L 0 := by rw [hfc0]
        _ = 0 := by
              apply FormFiber.ext
              intro I J
              simp [ofFrameCoeff, exteriorMap]
    have hiff : ∀ c : ℝ,
        (∀ f : FormFiber n p q, c * fiberMetricNormSq G f ≤ Hq lam L z f) ↔
          c ≤ sumSmallestEig Λ q := by
      intro c
      constructor
      · intro hc
        have h0 := hc f₀
        rw [hf₀_eq] at h0
        exact le_of_mul_le_mul_right h0 hf₀_pos
      · intro hc f
        calc c * fiberMetricNormSq G f
            ≤ sumSmallestEig Λ q * fiberMetricNormSq G f :=
              mul_le_mul_of_nonneg_right hc (hnorm_nonneg f)
          _ ≤ Hq lam L z f := h_lb f
    refine ⟨hiff, ?_⟩
    simpa only [zero_mul] using hiff 0
  have step8 :
      ∑ j : Fin n, Λ j j = (sumSmallestEig Λ n : ℂ) ∧
      ((n : ℝ) / (q : ℝ)) * sumSmallestEig Λ q ≤ sumSmallestEig Λ n := by
    have htr := Catlin.Cited.spectralHermitian_trace_eq_sum hU hdiag
    have hsn : sumSmallestEig Λ n = ∑ i : Fin n, μ i := by
      simpa using Catlin.Cited.spectralHermitian_sumSmallestEig_eq step2.1 hU hμ hdiag le_rfl
    refine ⟨?_, ?_⟩
    · change Λ.trace = (sumSmallestEig Λ n : ℂ)
      rw [htr.1, hsn, Complex.ofReal_sum]
    · have havg := Catlin.Cited.spectralHermitian_trace_ge_sumSmallestEig step2.1 hq1 hqn
      rwa [htr.2, ← hsn] at havg
  exact ⟨step3, step6, step7, step8⟩

end Catlin.C87
