import GrothendieckMarcinkiewicz.Space.Composition

/-!
# Composition with measure-preserving maps between different spaces

For a measure-preserving `f : (Y, ν) → (X, μ)`, `g ↦ g ∘ f` is a positive linear isometry
`M_ψ(μ) → M_ψ(ν)` (rearrangements are preserved).
-/

open MeasureTheory Set Filter

namespace GM

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {ψ : ℝ → ℝ}

namespace AEEqFun'

/-- `g ↦ g ∘ f` on a.e. classes. -/
noncomputable def compMP {f : Y → X} (hf : MeasurePreserving f ν μ) (g : X →ₘ[μ] ℝ) :
    Y →ₘ[ν] ℝ :=
  g.compMeasurePreserving f hf

variable {f : Y → X} (hf : MeasurePreserving f ν μ)
include hf

theorem coeFn_compMP (g : X →ₘ[μ] ℝ) : ⇑(compMP hf g) =ᵐ[ν] g ∘ f :=
  AEEqFun.coeFn_compMeasurePreserving g hf

theorem ae_compMP {p : X → Prop} (h : ∀ᵐ y ∂μ, p y) : ∀ᵐ x ∂ν, p (f x) :=
  hf.quasiMeasurePreserving.ae h

theorem compMP_add (g h : X →ₘ[μ] ℝ) : compMP hf (g + h) = compMP hf g + compMP hf h := by
  rw [AEEqFun.ext_iff]
  filter_upwards [coeFn_compMP hf (g + h), coeFn_compMP hf g, coeFn_compMP hf h,
    AEEqFun.coeFn_add (compMP hf g) (compMP hf h), ae_compMP hf (AEEqFun.coeFn_add g h)]
    with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3]; exact h5

theorem compMP_smul (c : ℝ) (g : X →ₘ[μ] ℝ) : compMP hf (c • g) = c • compMP hf g := by
  rw [AEEqFun.ext_iff]
  filter_upwards [coeFn_compMP hf (c • g), coeFn_compMP hf g,
    AEEqFun.coeFn_smul c (compMP hf g), ae_compMP hf (AEEqFun.coeFn_smul c g)]
    with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2]; exact h4

/-- Rearrangements are invariant under measure-preserving maps between spaces. -/
theorem rearr_comp {g : X → ENNReal} (hg : AEMeasurable g μ) :
    rearr ν (g ∘ f) = rearr μ g := by
  have hd : ∀ s, distrib ν (g ∘ f) s = distrib μ g s := fun s => by
    unfold distrib
    exact hf.measure_preimage (nullMeasurableSet_lt aemeasurable_const hg)
  unfold rearr
  simp_rw [hd]

theorem mnorm_compMP (g : X →ₘ[μ] ℝ) : mnorm ν ψ (compMP hf g) = mnorm μ ψ g := by
  have h1 : (fun x => ‖compMP hf g x‖ₑ) =ᵐ[ν] (fun y => ‖g y‖ₑ) ∘ f :=
    (coeFn_compMP hf g).mono fun x hx => by simp only [hx, Function.comp_apply]
  unfold mnorm marcNorm
  rw [rearr_congr_ae h1, rearr_comp hf g.aestronglyMeasurable.eNorm]

theorem compMP_nonneg {g : X →ₘ[μ] ℝ} (hg : 0 ≤ g) : 0 ≤ compMP hf g := by
  rw [← AEEqFun.coeFn_le] at hg ⊢
  filter_upwards [AEEqFun.coeFn_zero (μ := ν) (β := ℝ), coeFn_compMP hf g, ae_compMP hf hg,
    ae_compMP hf (AEEqFun.coeFn_zero (μ := μ) (β := ℝ))] with x h0 h1 h2 h3
  rw [h0, h1, Function.comp_apply]
  rw [h3] at h2
  exact h2

end AEEqFun'

namespace MSp

variable [SFinite μ] [SFinite ν] {f : Y → X} (hf : MeasurePreserving f ν μ)

/-- The isometry `g ↦ g ∘ f : M_ψ(μ) → M_ψ(ν)`. -/
noncomputable def compMPL : MSp μ ψ →L[ℝ] MSp ν ψ :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨AEEqFun'.compMP hf g, by
        show mnorm ν ψ _ < ⊤
        rw [AEEqFun'.mnorm_compMP]; exact g.2⟩
      map_add' := fun g h => Subtype.ext (AEEqFun'.compMP_add hf g h)
      map_smul' := fun c g => Subtype.ext (AEEqFun'.compMP_smul hf c g) }
    1 (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [norm_def, norm_def]
      show (mnorm ν ψ (AEEqFun'.compMP hf (g : X →ₘ[μ] ℝ))).toReal ≤ _
      rw [AEEqFun'.mnorm_compMP])

theorem coe_compMPL (g : MSp μ ψ) :
    ((compMPL (ψ := ψ) hf g : MSp ν ψ) : Y →ₘ[ν] ℝ) = AEEqFun'.compMP hf g := rfl

theorem norm_compMPL (g : MSp μ ψ) : ‖compMPL (ψ := ψ) hf g‖ = ‖g‖ := by
  rw [norm_def, norm_def, coe_compMPL, AEEqFun'.mnorm_compMP]

end MSp

end GM
