import GrothendieckMarcinkiewicz.Banach.Grothendieck

/-!
# Theorem 1.27 (imported) and Lemma 1.30

* `WeaklyCompactOp T`: the image of the unit ball is relatively weakly sequentially compact
  (equivalently, by Eberlein–Šmulian, relatively weakly compact).
* `Imported.Theorem127`: a Banach space is Grothendieck iff every operator into `c₀` is weakly
  compact (thesis Theorem 1.27; Meyer-Nieberg, Proposition 5.3.10, with Eberlein–Šmulian and
  Gantmacher).
* `thesis_lemma_1_30`: if every sequence lies in a closed Grothendieck subspace, the space is
  Grothendieck.
-/

open Filter Topology

namespace GM

/-- Weakly (sequentially) compact operators. -/
def WeaklyCompactOp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) : Prop :=
  ∀ x : ℕ → E, (∃ C, ∀ n, ‖x n‖ ≤ C) → ∃ (φ : ℕ → ℕ) (y : F), StrictMono φ ∧
    ∀ g : StrongDual ℝ F, Tendsto (fun k => g (T (x (φ k)))) atTop (𝓝 (g y))

namespace Imported

/-- **Thesis, Theorem 1.27** ((i) ⇔ (iii)), for Banach spaces in `Type`. -/
def Theorem127 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    IsGrothendieck E ↔ ∀ T : E →L[ℝ] ZeroAtInftyContinuousMap ℕ ℝ, WeaklyCompactOp T

end Imported

/-- **Thesis, Lemma 1.30.** -/
theorem thesis_lemma_1_30 (h127 : Imported.Theorem127) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (h : ∀ x : ℕ → E, ∃ F : Submodule ℝ E, IsClosed (F : Set E) ∧ IsGrothendieck F ∧
      ∀ n, x n ∈ F) : IsGrothendieck E := by
  refine (h127 E).2 fun T x hx => ?_
  obtain ⟨F, hFc, hFG, hxF⟩ := h x
  have : CompleteSpace F := hFc.completeSpace_coe
  obtain ⟨C, hC⟩ := hx
  obtain ⟨φ, y, hφ, hy⟩ := (h127 F).1 hFG (T.comp F.subtypeL) (fun n => ⟨x n, hxF n⟩)
    ⟨C, fun n => by simpa using hC n⟩
  exact ⟨φ, y, hφ, fun g => by simpa using hy g⟩

end GM
