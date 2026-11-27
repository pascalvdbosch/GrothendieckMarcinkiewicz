import GrothendieckMarcinkiewicz.Space.Complete
import GrothendieckMarcinkiewicz.Lattice.Dual

/-!
# Countable interpolation in the Marcinkiewicz space

`M_ψ(μ)` has the countable interpolation property (thesis §2.1): for `uₙ ↑`, `vₙ ↓` with
`uₙ ≤ vₙ` there is `w` with `uₙ ≤ w ≤ vₙ`. Take `w = supₙ uₙ` pointwise; it lies between
`u₀` and `v₀`, hence in the space (it is an order ideal of `L⁰`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : ℝ → ℝ} [SFinite μ]

theorem MSp.countableInterpolation : CountableInterpolation (MSp μ ψ) := by
  intro u v hu hv huv
  set U : ℕ → X →ₘ[μ] ℝ := fun n => (u n : X →ₘ[μ] ℝ)
  set V : ℕ → X →ₘ[μ] ℝ := fun n => (v n : X →ₘ[μ] ℝ)
  -- pointwise order relations, a.e. for all indices at once
  have hle : ∀ᵐ x ∂μ, ∀ n m, U n x ≤ V m x := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro m
    have : u n ≤ v m := (hu (le_max_left n m)).trans ((huv _).trans (hv (le_max_right n m)))
    exact AEEqFun.coeFn_le.2 (MSp.coe_le_coe.2 this)
  set W : X → ℝ := fun x => ⨆ n, U n x
  have hW : AEStronglyMeasurable W μ :=
    (AEMeasurable.iSup fun n => (U n).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  set Wae : X →ₘ[μ] ℝ := AEEqFun.mk W hW
  have hWpt : ∀ᵐ x ∂μ, ∀ n m, U n x ≤ Wae x ∧ Wae x ≤ V m x := by
    filter_upwards [hle, AEEqFun.coeFn_mk W hW] with x hx hmk n m
    rw [hmk]
    have hbdd : BddAbove (range fun n => U n x) := ⟨V 0 x, by rintro _ ⟨k, rfl⟩; exact hx k 0⟩
    exact ⟨le_ciSup hbdd n, ciSup_le fun k => hx k m⟩
  have hmem : Wae ∈ MSubmodule μ ψ := by
    refine lt_of_le_of_lt (mnorm_le_add_of_ae (g := U 0) (h := V 0) ?_)
      (ENNReal.add_lt_top.2 ⟨(u 0).2, (v 0).2⟩)
    filter_upwards [hWpt] with x hx
    have h1 := (hx 0 0).1
    have h2 := (hx 0 0).2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (U 0 x), abs_nonneg (V 0 x)]
    · linarith [le_abs_self (V 0 x), abs_nonneg (U 0 x)]
  refine ⟨⟨Wae, hmem⟩, fun n => ⟨?_, ?_⟩⟩
  · rw [← MSp.coe_le_coe, ← AEEqFun.coeFn_le]
    filter_upwards [hWpt] with x hx using (hx n n).1
  · rw [← MSp.coe_le_coe, ← AEEqFun.coeFn_le]
    filter_upwards [hWpt] with x hx using (hx n n).2

end GM
