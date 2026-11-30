import Catlin.Standard.Calculus.Grassmannian

/-!
# Catlin.Cited.Grassmannian

Foundational result `found:grassmannian` (Chapter W6 Foundations,
`blueprint/src/chapters/W6_foundations.tex:148`; Griffiths–Harris, *Principles of Algebraic
Geometry*, Ch. 1 §5; Harris, *Algebraic Geometry: A First Course*, Lect. 6).

`Gr m n` is the project's Grassmannian (`Catlin.C87.W6.Gr`, metric induced by orthogonal
projections). The statement is the topological content of the blueprint leaf, which is all its
users need: the complex-manifold / biholomorphism clauses are replaced by "compact", "connected"
and "open embedding" (no `ChartedSpace` structure on `Gr m n` exists in the project and no user
uses holomorphy of charts).

Status: proved (all parts proved in `Catlin.Standard.Calculus.Grassmannian`). See
standard Grassmannian topology.
-/

set_option autoImplicit false

open Catlin Catlin.C87.W6 Catlin.Standard.Calculus.Grassmannian

namespace Catlin.Cited

/-- [found:grassmannian] Grassmannians, charts, flags.
`Gr m n` is the set of `m`-dimensional complex subspaces of `ℂⁿ`.
* **(a)** For `m ≤ n`, `Gr m n` is compact and connected. For `Q ∈ Gr(n - m, n)` the set
  `G_Q = {S : S ∩ Q = 0}` is open and dense, and for every complement `P` of `Q` the graph chart
  `graphChart : Hom(P, Q) → Gr m n`, `A ↦ {p + A p : p ∈ P}`, is an open embedding with range
  `G_Q`; `dim_ℂ Hom(P, Q) = m (n - m)`.
* **(b)** For `d ≤ n`, the flag space `FlagSpace d n` (`S_1 ⊂ ⋯ ⊂ S_d`, `S_k ∈ Gr(k, n)`) is
  compact and every projection `flagProj k` (onto `Gr(k + 1, n)`, `k : Fin d`) is continuous,
  open and surjective.
* **(c)** For `d ≤ l ≤ n`, the incidence space `{(R, L) : R ⊂ L} ⊆ Gr(d, n) × Gr(l, n)` is compact
  and both projections are continuous, open and surjective.
* **(d)** For `L ∈ Gr(l, n)` and `s + l ≥ n`, `U_L = {S ∈ Gr(s, n) : dim(S ∩ L) = s + l - n}` is
  open and dense, and `S ↦ S ∩ L` is continuous from `U_L` to `Gr(s + l - n, n)`.
* **(e)** If `Z ⊆ Gr m n` is Zariski closed (in every graph chart the common zero set of
  polynomial functions) and `Z ≠ Gr m n`, then `Z` is nowhere dense, its complement is connected,
  and in every graph chart `Z` lies in the zero set of a nonzero polynomial function.

Reference: Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 1 §5; Harris,
*Algebraic Geometry: A First Course*, Lect. 6. -/
theorem grassmannian :
    -- (a) compact, connected
    (∀ {m n : ℕ}, m ≤ n → CompactSpace (Gr m n) ∧ ConnectedSpace (Gr m n)) ∧
    -- (a) graph charts
    (∀ {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n))
        (hPQ : IsCompl P Q.subspace),
      IsOpen {S : Gr m n | S.subspace ⊓ Q.subspace = ⊥} ∧
      Dense {S : Gr m n | S.subspace ⊓ Q.subspace = ⊥} ∧
      (∀ (A : P →L[ℂ] Q.subspace) (z : Cn n),
        z ∈ (graphChart hm Q P hPQ A).subspace ↔ ∃ p : P, z = (p : Cn n) + (A p : Cn n)) ∧
      Topology.IsOpenEmbedding (graphChart hm Q P hPQ) ∧
      Set.range (graphChart hm Q P hPQ) = {S : Gr m n | S.subspace ⊓ Q.subspace = ⊥} ∧
      Module.finrank ℂ (P →L[ℂ] Q.subspace) = m * (n - m)) ∧
    -- (b) flags
    (∀ {d n : ℕ}, d ≤ n → CompactSpace (FlagSpace d n) ∧
      ∀ k : Fin d, Continuous (flagProj (n := n) k) ∧ IsOpenMap (flagProj (n := n) k) ∧
        Function.Surjective (flagProj (n := n) k)) ∧
    -- (c) incidence
    (∀ {d l n : ℕ}, d ≤ l → l ≤ n → CompactSpace (IncidenceSpace d l n) ∧
      Continuous (incidenceFst (d := d) (l := l) (n := n)) ∧
      IsOpenMap (incidenceFst (d := d) (l := l) (n := n)) ∧
      Function.Surjective (incidenceFst (d := d) (l := l) (n := n)) ∧
      Continuous (incidenceSnd (d := d) (l := l) (n := n)) ∧
      IsOpenMap (incidenceSnd (d := d) (l := l) (n := n)) ∧
      Function.Surjective (incidenceSnd (d := d) (l := l) (n := n))) ∧
    -- (d) generic intersections
    (∀ {s l n : ℕ} (L : Gr l n), n ≤ s + l →
      IsOpen {S : Gr s n | Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n} ∧
      Dense {S : Gr s n | Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n} ∧
      Continuous (fun S : {S : Gr s n //
          Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n} =>
        (⟨S.1.subspace ⊓ L.subspace, S.2⟩ : Gr (s + l - n) n))) ∧
    -- (e) proper Zariski-closed sets
    (∀ {m n : ℕ} (hm : m ≤ n) (Z : Set (Gr m n)), IsZariskiClosed hm Z → Z ≠ Set.univ →
      IsNowhereDense Z ∧ IsConnected Zᶜ ∧
      ∀ (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace),
        ∃ f : (P →L[ℂ] Q.subspace) → ℂ, IsPolynomialFn f ∧ f ≠ 0 ∧
          graphChart hm Q P hPQ ⁻¹' Z ⊆ {A | f A = 0}) := by
  refine ⟨fun {m n} hm => ⟨compactSpace_gr m n, ?_⟩,
    fun {m n} hm Q P hPQ => ⟨isOpen_setOf_inf_eq_bot hm Q, dense_setOf_inf_eq_bot hm Q,
      mem_graphChart_iff hm Q P hPQ, ?_, ?_, finrank_hom hm Q hPQ⟩,
    fun {d n} hd => ⟨compactSpace_flagSpace d n,
      fun k => ⟨continuous_flagProj k, isOpenMap_flagProj k, surjective_flagProj hd k⟩⟩,
    fun {d l n} hdl hln => ⟨compactSpace_incidenceSpace d l n,
      continuous_incidenceFst, isOpenMap_incidenceFst, surjective_incidenceFst hdl hln,
      continuous_incidenceSnd, isOpenMap_incidenceSnd, surjective_incidenceSnd hdl hln⟩,
    fun {s l n} L h => ⟨isOpen_setOf_finrank_inf L h, dense_setOf_finrank_inf L h,
      continuous_inf L⟩, ?_⟩
  · exact connectedSpace_gr hm
  · exact isOpenEmbedding_graphChart hm Q P hPQ
  · exact range_graphChart hm Q P hPQ
  · exact fun {m n} hm Z hZ hZne => zariskiClosed_ne_univ_prop hm hZ hZne

end Catlin.Cited
