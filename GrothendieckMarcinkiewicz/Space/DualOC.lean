import GrothendieckMarcinkiewicz.Space.Disjoint
import GrothendieckMarcinkiewicz.Imported.Lattice
import GrothendieckMarcinkiewicz.Gauge.Doubling

/-!
# Order continuity of the dual of `M_ψ`

**Thesis, Theorem 5.1, generalized.** Under condition (20), bounded disjoint sequences in
`M_ψ(μ)` are weakly null, for every s-finite measure `μ` (the thesis treats `(0, ∞)` with
Lebesgue measure). With Theorem 2.7 this is order continuity of the dual norm.
-/

open MeasureTheory

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : ℝ → ℝ} [SFinite μ]

theorem MSp.disjointWeaklyNull (hψ : IsGauge ψ) (hgap : ∃ s > 1, LowerGap ψ s) :
    DisjointWeaklyNull (MSp μ ψ) := by
  obtain ⟨α, hα, h2⟩ := hψ.thesis_lemma_3_29.1 hgap 2 one_lt_two
  have hgap' : ∀ t > 0, α * ψ (t / 2) ≤ ψ t := fun t ht => by
    have := h2 (t / 2) (by positivity)
    rwa [show 2 * (t / 2) = t by ring] at this
  refine thesis_lemma_2_8 (β := 2 / α) ((div_lt_iff₀ (by linarith)).2 (by linarith)) ?_
  intro u v huv
  exact MSp.norm_add_le_of_disjoint hψ (by linarith) hgap' huv

/-- **Thesis, Theorem 5.1** (for every s-finite measure space), using Theorem 2.7. -/
theorem MSp.dualOrderContinuous (h27 : Imported.Theorem27 (MSp μ ψ)) (hψ : IsGauge ψ)
    (hgap : ∃ s > 1, LowerGap ψ s) : DualOrderContinuous (MSp μ ψ) :=
  h27.2 (MSp.disjointWeaklyNull hψ hgap)

end GM
