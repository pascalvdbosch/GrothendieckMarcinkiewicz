import GrothendieckMarcinkiewicz.Space.Product
import GrothendieckMarcinkiewicz.Space.Prop53

/-!
# Theorem 6.8 for standard Borel spaces

**Thesis, Theorem 6.8 and Corollary 6.9**, for σ-finite measures on standard Borel spaces.

Route (thesis, Proposition 6.7, steps 1–2): `M_ψ(μ)` is a retract of `M_ψ(μ ⊗ λ|(0,1])`
(`Space/Product.lean`); `μ ⊗ λ` is an atomless σ-finite measure on the standard Borel space
`X × ℝ`, hence isomorphic modulo null sets to Lebesgue measure on `(0, μ(X))` (imported
`IsoTheoremStd`, the measure-space version of thesis Theorem 6.4); and `M_ψ(0, μ(X))` is
Grothendieck by Theorem 5.5.

The general σ-finite case (step 3 of Proposition 6.7, via Lemma 1.30) is separate.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

namespace Imported

/-- **Isomorphism theorem for atomless σ-finite measures on standard Borel spaces**
(Kechris, *Classical Descriptive Set Theory*, Theorem 17.41, for probability measures; the
σ-finite case by splitting into pieces of finite measure; thesis Theorem 6.4 for measure
algebras). On a standard Borel space a σ-finite measure is atomless iff singletons are null. Such a measure space is isomorphic modulo null sets to `(0, ρ(Z))` with Lebesgue
measure. -/
def IsoTheoremStd : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (ρ : Measure Z) [SigmaFinite ρ]
    [NullSingletonClass ρ], ∃ (φ : Z → ℝ) (χ : ℝ → Z), MeasurePreserving φ ρ (μγ (ρ univ)) ∧
      MeasurePreserving χ (μγ (ρ univ)) ρ ∧ (∀ᵐ z ∂ρ, χ (φ z) = z) ∧
      ∀ᵐ t ∂(μγ (ρ univ)), φ (χ t) = t

end Imported

variable {ψ : ℝ → ℝ}

/-- Composing with a map and with its a.e. left inverse gives the identity. -/
theorem MSp.compMPL_compMPL {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μY : Measure Y} {μZ : Measure Z} [SFinite μY] [SFinite μZ] {φ : Z → Y} {χ : Y → Z}
    (hφ : MeasurePreserving φ μZ μY) (hχ : MeasurePreserving χ μY μZ)
    (hinv : ∀ᵐ z ∂μZ, χ (φ z) = z) (f : MSp μZ ψ) :
    MSp.compMPL hφ (MSp.compMPL (ψ := ψ) hχ f) = f := by
  apply Subtype.ext
  rw [MSp.coe_compMPL, MSp.coe_compMPL, AEEqFun.ext_iff]
  filter_upwards [AEEqFun'.coeFn_compMP hφ (AEEqFun'.compMP hχ (f : Z →ₘ[μZ] ℝ)),
    AEEqFun'.ae_compMP hφ (AEEqFun'.coeFn_compMP hχ (f : Z →ₘ[μZ] ℝ)), hinv] with z h1 h2 h3
  rw [h1, Function.comp_apply, h2, Function.comp_apply, h3]

/-- Transfer of the Grothendieck property along an isomorphism of measure spaces. -/
theorem MSp.isGrothendieck_of_iso {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μY : Measure Y} {μZ : Measure Z} [SFinite μY] [SFinite μZ] {φ : Z → Y} {χ : Y → Z}
    (hφ : MeasurePreserving φ μZ μY) (hχ : MeasurePreserving χ μY μZ)
    (hinv : ∀ᵐ z ∂μZ, χ (φ z) = z) (h : IsGrothendieck (MSp μY ψ)) :
    IsGrothendieck (MSp μZ ψ) :=
  h.of_retract (MSp.compMPL hφ) (MSp.compMPL hχ) (MSp.compMPL_compMPL hφ hχ hinv)

section

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [SigmaFinite μ]

omit [StandardBorelSpace X] [SigmaFinite μ] in
theorem prodI_univ : (prodI μ) univ = μ univ := by
  rw [← univ_prod_univ, Measure.prod_prod, lebI_univ, mul_one]

/-- `M_ψ(μ)` is Grothendieck whenever `M_ψ(0, μ(X))` is (standard Borel `X`). -/
theorem MSp.isGrothendieck_of_interval (hstd : Imported.IsoTheoremStd) (hψ : IsGauge ψ)
    (h : IsGrothendieck (MSp (μγ (μ univ)) ψ)) : IsGrothendieck (MSp μ ψ) := by
  obtain ⟨φ, χ, hφ, hχ, hinv, -⟩ := hstd (X × ℝ) (prodI μ)
  rw [prodI_univ] at hφ hχ
  exact MSp.isGrothendieck_of_prodI hψ (MSp.isGrothendieck_of_iso hφ hχ hinv h)

/-- **Thesis, Theorem 6.8, condition (20)**, for a σ-finite measure on a standard Borel space. -/
theorem thesis_theorem_6_8 (hstd : Imported.IsoTheoremStd) (hiso : Imported.IsoTheorem)
    (hK : Imported.KuehnSufficiency (MSp (μγ (μ univ)) ψ))
    (h233 : Imported.Prop233 (MSp (μγ (μ univ)) ψ))
    (h27 : Imported.Theorem27 (MSp (μγ (μ univ)) ψ)) (hψ : IsGauge ψ)
    (hgap : ∃ s > 1, LowerGap ψ s) : IsGrothendieck (MSp μ ψ) :=
  MSp.isGrothendieck_of_interval hstd hψ
    (thesis_theorem_5_5_sufficiency (μ univ) hiso hK h233 h27 hψ hgap)

/-- **Thesis, Theorem 6.8, finite measure**: the condition at `0` suffices. -/
theorem thesis_theorem_6_8_finite (hstd : Imported.IsoTheoremStd) (hiso : Imported.IsoTheorem)
    {γr : ℝ} (hγr : 0 < γr) (hμ : μ univ = ENNReal.ofReal γr)
    (hK : Imported.KuehnSufficiency (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h233 : Imported.Prop233 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h27 : Imported.Theorem27 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (hψ : IsGauge ψ) {s : ℝ} (hs : 1 < s) (h0 : LowerGapAtZero ψ s) :
    IsGrothendieck (MSp μ ψ) := by
  refine MSp.isGrothendieck_of_interval hstd hψ ?_
  rw [hμ]
  exact thesis_theorem_5_5_i hγr hiso hK h233 h27 hψ hs h0

/-- **Thesis, Corollary 6.9**: weak `Lᵖ(μ)` is Grothendieck for every σ-finite measure on a
standard Borel space. -/
theorem thesis_corollary_6_9 (hstd : Imported.IsoTheoremStd) (hiso : Imported.IsoTheorem)
    {p : ℝ} (hp : 1 < p)
    (hK : Imported.KuehnSufficiency (MSp (μγ (μ univ)) fun t => t ^ (1 / p)))
    (h233 : Imported.Prop233 (MSp (μγ (μ univ)) fun t => t ^ (1 / p)))
    (h27 : Imported.Theorem27 (MSp (μγ (μ univ)) fun t => t ^ (1 / p))) :
    IsGrothendieck (MSp μ fun t => t ^ (1 / p)) :=
  MSp.isGrothendieck_of_interval hstd (isGauge_rpow hp)
    (thesis_theorem_4_3 (μ univ) hp hiso hK h233 h27)

end

end GM
