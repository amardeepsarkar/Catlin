import Catlin

/-!
# Catlin Formalization — Independent Axiom Verification Entry Point

Run with:
```bash
lake env lean scripts/verify.lean
```
Every declaration below must report only subsets of the three standard Lean 4 axioms:
`[propext, Classical.choice, Quot.sound]`.
-/

-- Headline theorems
#print axioms Catlin.C87.thm11
#print axioms Catlin.C84.mainTheoremProof
#print axioms Catlin.C83.thm3
#print axioms Catlin.C87.thm33
#print axioms Catlin.C87.thm22
#print axioms Catlin.C87.thm34
#print axioms Catlin.C87.thm92

-- Discharged deep classical pillars (examples)
#print axioms Catlin.Cited.w9KohnNirenberg
#print axioms Catlin.Cited.w9Hormander
#print axioms Catlin.Cited.analyticGerms
#print axioms Catlin.Cited.analyticCover
#print axioms Catlin.Cited.curveGerm
#print axioms Catlin.Cited.tangentCone
#print axioms Catlin.Cited.finiteMapImage
#print axioms Catlin.Cited.projectiveGeneric
#print axioms Catlin.Cited.lengthFormula

-- Formalized counterexample theorems (printed statements refuted in Lean 4)
#print axioms Catlin.C87.counterexampleThm21
#print axioms Catlin.C87.envelopeCounterexample
#print axioms Catlin.C87.literalFailure
#print axioms Catlin.C87.curvedDiscCounterexample
#print axioms Catlin.C87.normalizeOrder
#print axioms Catlin.C87.W7b.sepModel
#print axioms Catlin.C87.W7b.sepRun
#print axioms Catlin.Sanity.W4a.thm63Hyp_rejects_zero_pivot
