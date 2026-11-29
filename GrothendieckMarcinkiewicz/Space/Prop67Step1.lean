import GrothendieckMarcinkiewicz.Space.Prop67
import GrothendieckMarcinkiewicz.Measure.Lemma65

/-!
# Proposition 6.7, step 1, along the thesis (Theorem 6.4 and Lemma 6.5)

For a σ-finite, non-atomic, separable measure space, Theorem 6.4 gives a Boolean isomorphism of
the measure algebra onto that of `(0, γ)`, and Lemma 6.5 turns it into a linear bijection `T` of
the function spaces preserving rearrangements; so `T` restricts to an isometry `E(μ) ≅ E(0, γ)`
and the Grothendieck property transfers.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ρ₀ : (ℝ → ℝ≥0∞) → ℝ≥0∞}

/-- **Thesis, Proposition 6.7, step 1.** -/
theorem thesis_prop_6_7_step_1 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    [IsSeparable μ] (hna : IsNonAtomic μ) (hρ : SymData (μ univ) ρ₀)
    (h : IsGrothendieck (ESp (μγ (μ univ)) ((μγ_univ (μ univ)).symm ▸ hρ))) :
    IsGrothendieck (ESp μ hρ) := by
  set hρ' : SymData ((μγ (μ univ)) univ) ρ₀ := (μγ_univ (μ univ)).symm ▸ hρ
  obtain ⟨e⟩ := thesis_theorem_6_4 μ hna
  obtain ⟨T, -, -, -, hT⟩ := thesis_lemma_6_5 e.symm
  have hnorm : ∀ g : ℝ →ₘ[μγ (μ univ)] ℝ,
      fnorm (symNorm μ ρ₀) (T g) = fnorm (symNorm (μγ (μ univ)) ρ₀) g := fun g => by
    unfold fnorm symNorm; rw [hT g]
  set F : ESp (μγ (μ univ)) hρ' →ₗ[ℝ] ESp μ hρ :=
    { toFun := fun g => ⟨T g, by show fnorm _ _ < ⊤; rw [hnorm]; exact g.2⟩
      map_add' := fun a b => Subtype.ext (T.map_add _ _)
      map_smul' := fun c a => Subtype.ext (T.map_smul _ _) }
  have hF : ∀ g, ‖F g‖ = ‖g‖ := fun g => by
    rw [FSp.norm_def, FSp.norm_def]
    show (fnorm (symNorm μ ρ₀) (T g)).toReal = _
    rw [hnorm]
  have hsurj : Function.Surjective F := fun f => by
    refine ⟨⟨T.symm f, ?_⟩, Subtype.ext (T.apply_symm_apply _)⟩
    show fnorm _ _ < ⊤
    rw [← hnorm, T.apply_symm_apply]; exact f.2
  exact h.of_surjective (F.mkContinuous 1 fun g => by rw [hF, one_mul]) hsurj

end GM
