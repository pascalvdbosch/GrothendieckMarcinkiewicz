import GrothendieckMarcinkiewicz.Lattice.DualLattice
import GrothendieckMarcinkiewicz.Lattice.Prop233

/-!
# The dual of a principal ideal is an L-space

Lemma 2.12 and Theorem 2.13 (2), in the lattice `LDual`: the dual of `E_u` (order unit norm) is an
L-space (`isLSpace_dual_pIdeal`). This is the L-space to which the thesis applies Corollary 2.29 in
the proof of Proposition 2.33.
-/

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- **Lemma 2.12 + Theorem 2.13 (2).** The dual of the principal ideal `E_u` is an L-space. -/
theorem isLSpace_dual_pIdeal (u : E) [Fact (0 ≤ u)] : IsLSpace (LDual (PIdeal u)) := by
  intro f g hf hg
  exact thesis_theorem_2_13_ii (PIdeal.hunit (u := u)) (f := LDual.toDual f)
    (g := LDual.toDual g) hf hg

/-- The norm of a positive functional on `E_u` is its value at `u`. -/
theorem norm_dual_pIdeal (u : E) [Fact (0 ≤ u)] {f : LDual (PIdeal u)} (hf : 0 ≤ f) :
    ‖f‖ = f PIdeal.unit :=
  norm_eq_apply_unit (PIdeal.hunit (u := u)) (f := LDual.toDual f) hf

end GM
