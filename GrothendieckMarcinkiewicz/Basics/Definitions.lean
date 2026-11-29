import GrothendieckMarcinkiewicz.Lattice.Theorem131
import GrothendieckMarcinkiewicz.Rearrangement.Truncation
import GrothendieckMarcinkiewicz.Measure.AEIso

/-!
# The basic definitions of the thesis

Most definitions of Chapters 1–4 are standard notions that Mathlib or earlier files provide. This
file records the correspondence, with short checks where the thesis states a formula.

* **Definition 1.2** (continuous dual with the operator norm): `StrongDual ℝ E` with its norm.
* **Definition 1.3** (Banach space): `[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`;
  the dual is always complete (`thesis_def_1_3_dual_complete`).
* **Definition 1.4** (evaluation map `j_E`, an isometry by Hahn–Banach):
  `NormedSpace.inclusionInDoubleDual`, `thesis_def_1_4`.
* **Definition 1.5** (initial topology `σ(E, H)`): `TopologicalSpace.induced`/`⨅`; used through
  `WeakBilin` (see `Banach/WeakBasics`, Lemma 1.6).
* **Definition 1.7** (compact, relatively compact, sequentially compact): `IsCompact`,
  `IsCompact (closure A)`, `IsSeqCompact`.
* **Definition 1.11** (extremally disconnected, Stonean): `ExtremallyDisconnected`,
  with `CompactSpace` and `T2Space` (`thesis_theorem_1_31_stonean`).
* **Definition 1.12** (weak and weak* topologies): `WeakSpace ℝ E`, `WeakDual ℝ E`.
* **Definition 1.13** (weakly compact operators): `IsWeaklyCompactOperator` (`Banach/Gantmacher`).
* **Definition 1.21** (reflexivity): `IsReflexive` (`Banach/Grothendieck`).
* **Definition 2.1** (Banach lattice): `[Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]` on a
  Banach space.
* **Definition 2.2** (order dual and the Riesz–Kantorovich formulas): for continuous functionals,
  `LDual E`; `thesis_def_2_2_sup` is the formula
  `⟨w, f ⊔ g⟩ = sup {⟨u, f⟩ + ⟨v, g⟩ : u, v ≥ 0, u + v = w}`.
* **Definition 2.3** (lattice homomorphisms, order continuous norm): `IsLatHom`-style equalities
  `T (u ⊔ v) = T u ⊔ T v` (as in `Lattice/Kakutani`) and, for the dual,
  `DualOrderContinuous` (sequences, as allowed by the thesis for Dedekind complete lattices).
* **Definition 2.28** (finitely disjoint sequences): `FinitelyDisjoint`.
* **Definition 3.15** (maximal function `f**`, submajorization): `maxFun`; submajorization is the
  hypothesis of `IsFullySymmetric` (`Space/Symmetric`).
* **Definition 4.1** (measure preserving maps and isomorphisms): `MeasurePreserving`, `AEIso`.
-/

open Filter Topology Set MeasureTheory

namespace GM

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 1.3**: the continuous dual is complete. -/
theorem thesis_def_1_3_dual_complete : CompleteSpace (StrongDual ℝ E) := inferInstance

/-- **Definition 1.4**: the evaluation map `E → E''` is an isometry (Hahn–Banach). -/
theorem thesis_def_1_4 (x : E) : ‖NormedSpace.inclusionInDoubleDual ℝ E x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map x

end Banach

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- **Definition 2.2**: the Riesz–Kantorovich formula for the supremum of two functionals,
`⟨w, f ⊔ g⟩ = sup {⟨u, f⟩ + ⟨v, g⟩ : u, v ≥ 0, u + v = w}` for `w ≥ 0`. -/
theorem thesis_def_2_2_sup (f g : LDual E) {w : E} (hw : 0 ≤ w) :
    IsLUB {r | ∃ u v : E, 0 ≤ u ∧ 0 ≤ v ∧ u + v = w ∧ r = f u + g v} ((f ⊔ g) w) := by
  rw [LDual.sup_def, LDual.add_apply]
  constructor
  · rintro _ ⟨u, v, hu, hv, huv, rfl⟩
    have h1 := LDual.le_pos_apply (f - g) (x := w) hu
      (by rw [← huv]; exact le_add_of_nonneg_right hv)
    have hv' : v = w - u := by rw [← huv]; abel
    rw [hv', map_sub]
    simp only [LDual.sub_apply] at h1
    linarith
  · intro B hB
    have := LDual.pos_apply_le (f - g) hw (B := B - g w) fun y hy hyw => by
      have := hB ⟨y, w - y, hy, sub_nonneg.2 hyw, by abel, rfl⟩
      simp only [LDual.sub_apply, map_sub] at this ⊢
      linarith
    linarith

end Lattice

end GM
