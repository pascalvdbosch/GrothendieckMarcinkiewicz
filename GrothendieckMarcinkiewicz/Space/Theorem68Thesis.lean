import GrothendieckMarcinkiewicz.Space.Prop67

/-!
# Theorem 6.8 along the thesis: Proposition 6.7 + Theorem 5.5

The Marcinkiewicz norm on `(0, γ)` is fully symmetric with the Fatou property, `E(μ)` for it is
`M_ψ(μ)` (isometrically), and `M_ψ(0, γ)` is Grothendieck by Theorem 5.5; Proposition 6.7 gives
Theorem 6.8 (`thesis_theorem_6_8_via_prop_6_7`). The earlier direct proof
(`thesis_theorem_6_8_general`) is kept.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ}

/-- The Marcinkiewicz norm is fully symmetric (Definition 3.21). -/
theorem isFullySymmetric_marcNorm {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsFullySymmetric μ (marcNorm μ ψ) := fun f g h => by
  unfold marcNorm
  exact iSup₂_mono fun t ht => mul_le_mul' le_rfl (h t ht)

theorem symData_marcNorm (γ : ℝ≥0∞) : SymData γ (marcNorm (μγ γ) ψ) :=
  ⟨isFunctionNorm_marcNorm ψ, hasFatou_marcNorm ψ, isFullySymmetric_marcNorm _⟩

/-- `M_ψ(μ) = E(μ)` for `E = M_ψ(0, μ(X))`. -/
theorem fnorm_symNorm_marc {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X →ₘ[μ] ℝ) : fnorm (symNorm μ (marcNorm (μγ (μ univ)) ψ)) f = mnorm μ ψ f := by
  unfold fnorm symNorm mnorm marcNorm
  simp_rw [rearr_μγ_rearr]

/-- **Thesis, Theorem 6.8**, by the thesis's route (Proposition 6.7 and Theorem 5.5). -/
theorem thesis_theorem_6_8_via_prop_6_7 {X : Type} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (hψ : IsGauge ψ) (hgap : ∃ s > 1, LowerGap ψ s) :
    IsGrothendieck (MSp μ ψ) := by
  set γ := μ univ
  have hρ : SymData γ (marcNorm (μγ γ) ψ) := symData_marcNorm γ
  haveI : CompleteSpace (FSp hρ.fn) := FSp.completeSpace _ hρ.fatou
  -- `M_ψ(0, γ)` is Grothendieck (Theorem 5.5), hence so is `FSp` of the Marcinkiewicz norm
  have h55 : IsGrothendieck (MSp (μγ γ) ψ) := thesis_theorem_5_5_sufficiency γ hψ hgap
  have hmf : ∀ f : ℝ →ₘ[μγ γ] ℝ, mnorm (μγ γ) ψ f = fnorm (marcNorm (μγ γ) ψ) f :=
    fun f => rfl
  have h1 : IsGrothendieck (FSp hρ.fn) := by
    have hsub : MSubmodule (μγ γ) ψ = FSubmodule hρ.fn := by
      ext f
      show mnorm (μγ γ) ψ f < ⊤ ↔ fnorm (marcNorm (μγ γ) ψ) f < ⊤
      rw [hmf]
    have hn : ∀ x : MSp (μγ γ) ψ, ‖LinearEquiv.ofEq _ _ hsub x‖ = ‖x‖ := fun x => by
      rw [MSp.norm_def, FSp.norm_def, LinearEquiv.coe_ofEq_apply, hmf]
    exact h55.of_equiv ((LinearEquiv.ofEq _ _ hsub).toContinuousLinearEquivOfBounds 1 1
      (fun x => by rw [one_mul, hn]) (fun y => by
        have := hn ((LinearEquiv.ofEq _ _ hsub).symm y)
        rw [LinearEquiv.apply_symm_apply] at this
        rw [one_mul, ← this]))
  -- Proposition 6.7
  have h2 := thesis_prop_6_7 μ hρ h1
  -- back to `M_ψ(μ)`
  have hsub : FSubmodule (isFunctionNorm_symNorm hρ) = MSubmodule μ ψ := by
    ext f
    show fnorm (symNorm μ (marcNorm (μγ γ) ψ)) f < ⊤ ↔ mnorm μ ψ f < ⊤
    rw [fnorm_symNorm_marc]
  have hn : ∀ x : ESp μ hρ, ‖LinearEquiv.ofEq _ _ hsub x‖ = ‖x‖ := fun x => by
    rw [MSp.norm_def, FSp.norm_def, LinearEquiv.coe_ofEq_apply, fnorm_symNorm_marc]
  exact h2.of_equiv ((LinearEquiv.ofEq _ _ hsub).toContinuousLinearEquivOfBounds 1 1
    (fun x => by rw [one_mul, hn]) (fun y => by
      have := hn ((LinearEquiv.ofEq _ _ hsub).symm y)
      rw [LinearEquiv.apply_symm_apply] at this
      rw [one_mul, ← this]))

end GM
