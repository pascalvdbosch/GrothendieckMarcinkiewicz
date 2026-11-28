import GrothendieckMarcinkiewicz.Banach.Theorem127

/-!
# Lemma 1.30

* `thesis_lemma_1_30`: if every sequence lies in a closed Grothendieck subspace, the space is
  Grothendieck. The proof uses the `c₀` criterion (Theorem 1.27, `Banach/Theorem127.lean`).
-/

open Filter Topology

namespace GM

/-- **Thesis, Lemma 1.30.** -/
theorem thesis_lemma_1_30 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : ∀ x : ℕ → E, ∃ F : Submodule ℝ E, IsClosed (F : Set E) ∧ IsGrothendieck F ∧
      ∀ n, x n ∈ F) : IsGrothendieck E := by
  refine thesis_theorem_1_27.2 fun T x hx => ?_
  obtain ⟨F, hFc, hFG, hxF⟩ := h x
  have : CompleteSpace F := hFc.completeSpace_coe
  obtain ⟨C, hC⟩ := hx
  obtain ⟨φ, y, hφ, hy⟩ := thesis_theorem_1_27.1 hFG (T.comp F.subtypeL)
    (fun n => ⟨x n, hxF n⟩) ⟨C, fun n => by simpa using hC n⟩
  exact ⟨φ, y, hφ, fun g => by simpa using hy g⟩

end GM
