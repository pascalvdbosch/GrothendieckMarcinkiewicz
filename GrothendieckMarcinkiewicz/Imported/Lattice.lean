import GrothendieckMarcinkiewicz.Lattice.Theorem27

/-!
# Imported results on Banach lattices

Statements that are used as named hypotheses. Each is a published theorem (or, for
`Prop233`, a proposition of the thesis that follows from published theorems by an argument not
yet formalized). Theorems that use them take them as explicit arguments, so every dependence is
visible in the statement.
-/

open Filter Topology

namespace GM.Imported

variable (E : Type*) [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- **Kühn's theorem, sufficiency** (thesis Theorem 2.21; Kühn, *Banach lattices with the
interpolation property*, Proposition 1; Meyer-Nieberg, Theorem 5.3.13). A Banach lattice with
the countable interpolation property whose dual has order continuous norm is Grothendieck as
soon as weak* null sequences of positive pairwise disjoint functionals are weakly null.

Formal reading: order continuity of the dual norm is taken for sequences (`DualOrderContinuous`)
and disjointness of positive functionals through the Riesz–Kantorovich formula (`FDisjoint`),
following the thesis. -/
def KuehnSufficiency : Prop :=
  CountableInterpolation E → DualOrderContinuous E →
    (∀ f : ℕ → StrongDual ℝ E, (∀ n, IsPosFun (f n)) →
      Pairwise (fun i j => FDisjoint (f i) (f j)) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) →
      ∀ Φ : StrongDual ℝ (StrongDual ℝ E), Tendsto (fun n => Φ (f n)) atTop (𝓝 0)) →
    IsGrothendieck E

/-- The statement of **Thesis, Proposition 2.33**: a finitely disjoint sequence of positive
functionals that are uniformly large at a positive `u₀` is uniformly large on a disjoint sequence
in `[0, u₀]`, along a subsequence. It is no longer an assumption: it is proved for every Banach
lattice in `Lattice/Prop233.lean` (`thesis_prop_2_33`). -/
def Prop233 : Prop :=
  ∀ (g : ℕ → StrongDual ℝ E) (u₀ : E) (δ : ℝ), 0 < δ → 0 ≤ u₀ → (∀ n, IsPosFun (g n)) →
    FinitelyDisjoint g → (∀ n, δ ≤ g n u₀) →
    ∃ (ν : ℕ → ℕ) (v : ℕ → E) (ε : ℝ), 0 < ε ∧ StrictMono ν ∧
      (∀ m, 0 ≤ v m ∧ v m ≤ u₀) ∧ Pairwise (fun i j => LDisjoint (v i) (v j)) ∧
      ∀ m, ε ≤ g (ν m) (v m)

end GM.Imported
