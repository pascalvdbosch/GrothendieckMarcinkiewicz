import GrothendieckMarcinkiewicz.Space.Corollaries
import GrothendieckMarcinkiewicz.Space.DualOC
import GrothendieckMarcinkiewicz.Rearrangement.WeakLp

/-!
# Lemma 3.22

**Thesis, Lemma 3.22.** For `1 < p < ∞` the dual of `L^{p,∞}(μ)` has an order continuous norm.
Here `L^{p,∞}(μ) = M_ψ(μ)` with `ψ(t) = t^{1 - 1/p}` (`weakLpN_eq_marcNorm`), and the lemma is the
case `ψ(t) = t^{1/p'}` of Theorem 5.1 (`MSp.dualOrderContinuous`), which holds for every s-finite
measure. (The thesis argues through upper `p`-estimates; Theorem 5.1 uses Lemma 2.8 instead.)
-/

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X} [MeasureTheory.SFinite μ]

theorem rpow_one_sub_inv_eq {p : ℝ} (hp : 1 < p) :
    (fun t : ℝ => t ^ (1 - p⁻¹)) = fun t => t ^ (1 / (p / (p - 1))) := by
  funext t
  congr 1
  have : p - 1 ≠ 0 := by linarith
  field_simp

theorem one_lt_conj {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (by linarith)]; linarith

/-- **Thesis, Lemma 3.22.** -/
theorem thesis_lemma_3_22 {p : ℝ} (hp : 1 < p) :
    DualOrderContinuous (MSp μ fun t => t ^ (1 - p⁻¹)) := by
  rw [rpow_one_sub_inv_eq hp]
  exact MSp.dualOrderContinuous (isGauge_rpow (one_lt_conj hp))
    ⟨2, one_lt_two, lowerGap_rpow (one_lt_conj hp)⟩

end GM
