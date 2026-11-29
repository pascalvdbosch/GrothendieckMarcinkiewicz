import GrothendieckMarcinkiewicz.Lattice.LotzThesis
import GrothendieckMarcinkiewicz.Lattice.Kuehn
import GrothendieckMarcinkiewicz.Lattice.Prop233Thesis

/-!
# Lotz's theorem without assumptions

**Thesis, Theorem 2.34 (Lotz)**, with every ingredient proved: Kühn's theorem (Theorem 2.21,
`kuehnSufficiency`) and Proposition 2.33 (`thesis_prop_2_33_via_criterion`) are supplied to the
thesis-route proof `thesis_theorem_2_34_via_lemma_2_31`.
-/

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- **Thesis, Theorem 2.34 (Lotz)**, with no imported hypotheses. -/
theorem thesis_theorem_2_34_complete [CompleteSpace E] (hCI : CountableInterpolation E)
    (hOC : DualOrderContinuous E)
    (G : Set (E →L[ℝ] E)) (hGpos : ∀ T ∈ G, ∀ x, 0 ≤ x → 0 ≤ T x)
    (hGdis : ∀ T ∈ G, ∀ f g : StrongDual ℝ E, IsPosFun f → IsPosFun g → FDisjoint f g →
      FDisjoint (f.comp T) (g.comp T))
    (u₀ : E) (hu₀ : 0 ≤ u₀)
    (h1 : ∀ u : E, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h2 : ∀ (u : ℕ → E) (T : ℕ → E →L[ℝ] E), (∀ n, 0 ≤ u n ∧ u n ≤ u₀) →
      Pairwise (fun i j => LDisjoint (u i) (u j)) → (∀ n, T n ∈ G) →
      ∃ v, 0 ≤ v ∧ ∀ n, T n (u n) ≤ v) :
    IsGrothendieck E :=
  thesis_theorem_2_34_via_lemma_2_31 kuehnSufficiency thesis_prop_2_33_via_criterion hCI hOC G
    hGpos hGdis u₀ hu₀ h1 h2

end GM
