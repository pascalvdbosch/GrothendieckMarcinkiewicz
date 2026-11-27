import GrothendieckMarcinkiewicz.Measure.AEIso

/-!
# Imported results from measure theory

**Isomorphism theorem for subsets of the line** (thesis, proof of Lemma 4.2, citing Royden,
*Real Analysis*, Chapter 15, Theorem 12 and Problem 18; for infinite measure, the
classification of σ-finite non-atomic standard measure spaces). Two measurable subsets of `ℝ`
of equal Lebesgue measure (finite or infinite) are isomorphic as measure spaces modulo null
sets.
-/

open MeasureTheory

namespace GM.Imported

def IsoTheorem : Prop :=
  ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B → volume A = volume B →
    Nonempty (AEIso (volume.restrict A) (volume.restrict B))

end GM.Imported
