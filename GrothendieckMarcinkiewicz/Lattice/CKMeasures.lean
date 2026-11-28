import GrothendieckMarcinkiewicz.Lattice.FiniteBlock
import GrothendieckMarcinkiewicz.Space.Obstruction

/-!
# Positive functionals on `C(X)` and their measures

For a compact Hausdorff space `X` with its Borel σ-algebra:

* `C(X, ℝ)` has a solid norm (`ContinuousMap.instHasSolidNorm`), so the Banach lattice results
  of `Lattice/` apply to it.
* Every positive functional is integration against a finite regular measure
  (`exists_regular_rep`, from Mathlib's Riesz–Markov–Kakutani theorem `RealRMK`): thesis
  Theorem 2.19 for positive functionals.
* Comparisons between integrals of Urysohn functions and measures of sets.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

instance ContinuousMap.instHasSolidNorm : HasSolidNorm C(X, ℝ) where
  solid f g h := by
    refine (ContinuousMap.norm_le _ (norm_nonneg g)).2 fun x => ?_
    have hx : |f x| ≤ |g x| := by
      have := h x
      simpa [ContinuousMap.abs_apply] using this
    rw [Real.norm_eq_abs]
    exact hx.trans ((Real.norm_eq_abs (g x)).symm ▸ g.norm_coe_le_norm x)

theorem ContinuousMap.abs_le_norm_smul_one (f : C(X, ℝ)) : |f| ≤ ‖f‖ • (1 : C(X, ℝ)) := by
  intro x
  change |f x| ≤ ‖f‖ * 1
  rw [mul_one, ← Real.norm_eq_abs]; exact f.norm_coe_le_norm x

/-- A positive functional with `φ(1) = 1` has `|φ f| ≤ ‖f‖`. -/
theorem abs_apply_le_of_pos {φ : StrongDual ℝ C(X, ℝ)} (hφ : IsPosFun φ) (h1 : φ 1 = 1)
    (f : C(X, ℝ)) : |φ f| ≤ ‖f‖ := by
  have a := hφ.le_abs f
  have b := hφ.mono_apply (ContinuousMap.abs_le_norm_smul_one f)
  rw [map_smul, smul_eq_mul, h1, mul_one] at b
  exact a.trans b

variable [MeasurableSpace X] [BorelSpace X]

/-- **Riesz–Markov–Kakutani** (positive functionals on `C(X)`, `X` compact Hausdorff). -/
theorem exists_regular_rep (φ : StrongDual ℝ C(X, ℝ)) (hφ : IsPosFun φ) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.Regular ∧ ∀ f : C(X, ℝ), φ f = ∫ x, f x ∂ν := by
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun g => φ (g : C(X, ℝ))
      map_add' := fun g g' => by rw [← map_add]; rfl
      map_smul' := fun c g => by rw [RingHom.id_apply, ← map_smul]; rfl
      monotone' := fun g g' hgg' => hφ.mono_apply fun x => hgg' x }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, inferInstance, fun f => ?_⟩
  have := RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv f)
  exact this.symm

variable {ν : Measure X} [IsFiniteMeasure ν]

omit [T2Space X] in
theorem ContinuousMap.integrable' (f : C(X, ℝ)) : Integrable (fun x => f x) ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- `ν(C) ≤ ∫ f` for `0 ≤ f` with `f ≥ 1` on `C`. -/
theorem measureReal_le_integral {f : C(X, ℝ)} (hf0 : ∀ x, 0 ≤ f x) {C : Set X}
    (hC : MeasurableSet C) (hf1 : ∀ x ∈ C, 1 ≤ f x) : ν.real C ≤ ∫ x, f x ∂ν := by
  rw [← integral_indicator_one hC]
  refine integral_mono ((integrable_const 1).indicator hC) (ContinuousMap.integrable' f) fun x => ?_
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx]; exact hf1 x hx
  · rw [indicator_of_notMem hx]; exact hf0 x

/-- `∫ f ≤ ν(O)` for `f ≤ 1` vanishing off `O`. -/
theorem integral_le_measureReal {f : C(X, ℝ)} (hf1 : ∀ x, f x ≤ 1) {O : Set X}
    (hO : MeasurableSet O) (hf0 : ∀ x ∉ O, f x ≤ 0) : ∫ x, f x ∂ν ≤ ν.real O := by
  rw [← integral_indicator_one hO]
  refine integral_mono (ContinuousMap.integrable' f) ((integrable_const 1).indicator hO) fun x => ?_
  by_cases hx : x ∈ O
  · rw [indicator_of_mem hx]; exact hf1 x
  · rw [indicator_of_notMem hx]; exact hf0 x hx

end GM
