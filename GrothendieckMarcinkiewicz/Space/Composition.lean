import GrothendieckMarcinkiewicz.Space.DualOC
import GrothendieckMarcinkiewicz.Measure.AEIso

/-!
# Composition with measure-preserving isomorphisms

For an isomorphism `Φ` of `(X, μ)` modulo null sets, `T_Φ f = f ∘ Φ` is a positive linear
isometry of `M_ψ(μ)` with positive inverse `T_{Φ⁻¹}` (thesis, before Theorem 4.3).
-/

open MeasureTheory Set Filter

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : ℝ → ℝ}

/-- Rearrangements are invariant under measure-preserving maps. -/
theorem rearr_comp_measurePreserving {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ)
    {g : X → ENNReal} (hg : AEMeasurable g μ) : rearr μ (g ∘ Φ) = rearr μ g := by
  have hd : ∀ s, distrib μ (g ∘ Φ) s = distrib μ g s := fun s => by
    unfold distrib
    exact hΦ.measure_preimage (nullMeasurableSet_lt aemeasurable_const hg)
  unfold rearr
  simp_rw [hd]

namespace AEEqFun'

/-- `f ↦ f ∘ Φ` on a.e. classes. -/
noncomputable def comp (e : AEIso μ μ) (f : X →ₘ[μ] ℝ) : X →ₘ[μ] ℝ :=
  f.compMeasurePreserving e.toFun e.measurePreserving

theorem coeFn_comp (e : AEIso μ μ) (f : X →ₘ[μ] ℝ) : ⇑(comp e f) =ᵐ[μ] f ∘ e.toFun :=
  AEEqFun.coeFn_compMeasurePreserving f _

/-- Transport an a.e. property along `Φ`. -/
theorem ae_comp (e : AEIso μ μ) {p : X → Prop} (h : ∀ᵐ y ∂μ, p y) : ∀ᵐ x ∂μ, p (e.toFun x) :=
  e.measurePreserving.quasiMeasurePreserving.ae h

theorem comp_add (e : AEIso μ μ) (f g : X →ₘ[μ] ℝ) : comp e (f + g) = comp e f + comp e g := by
  rw [AEEqFun.ext_iff]
  filter_upwards [coeFn_comp e (f + g), coeFn_comp e f, coeFn_comp e g,
    AEEqFun.coeFn_add (comp e f) (comp e g), ae_comp e (AEEqFun.coeFn_add f g)]
    with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3]; exact h5

theorem comp_smul (e : AEIso μ μ) (c : ℝ) (f : X →ₘ[μ] ℝ) : comp e (c • f) = c • comp e f := by
  rw [AEEqFun.ext_iff]
  filter_upwards [coeFn_comp e (c • f), coeFn_comp e f, AEEqFun.coeFn_smul c (comp e f),
    ae_comp e (AEEqFun.coeFn_smul c f)] with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2]; exact h4

theorem mnorm_comp [SFinite μ] (e : AEIso μ μ) (f : X →ₘ[μ] ℝ) :
    mnorm μ ψ (comp e f) = mnorm μ ψ f := by
  have h1 : (fun x => ‖comp e f x‖ₑ) =ᵐ[μ] (fun x => ‖f x‖ₑ) ∘ e.toFun :=
    (coeFn_comp e f).mono fun x hx => by simp only [hx, Function.comp_apply]
  unfold mnorm marcNorm
  rw [rearr_congr_ae h1,
    rearr_comp_measurePreserving e.measurePreserving f.aestronglyMeasurable.eNorm]

theorem comp_symm_comp (e : AEIso μ μ) (f : X →ₘ[μ] ℝ) : comp e.symm (comp e f) = f := by
  rw [AEEqFun.ext_iff]
  filter_upwards [coeFn_comp e.symm (comp e f), ae_comp e.symm (coeFn_comp e f), e.right_inv]
    with x h1 h2 h3
  rw [h1, Function.comp_apply, h2, Function.comp_apply]
  simp only [AEIso.symm] at h3 ⊢
  rw [h3]

theorem comp_comp_symm (e : AEIso μ μ) (f : X →ₘ[μ] ℝ) : comp e (comp e.symm f) = f := by
  have := comp_symm_comp e.symm f
  simpa [AEIso.symm] using this

theorem comp_nonneg (e : AEIso μ μ) {f : X →ₘ[μ] ℝ} (hf : 0 ≤ f) : 0 ≤ comp e f := by
  rw [← AEEqFun.coeFn_le] at hf ⊢
  filter_upwards [AEEqFun.coeFn_zero (μ := μ) (β := ℝ), coeFn_comp e f, ae_comp e hf,
    ae_comp e (AEEqFun.coeFn_zero (μ := μ) (β := ℝ))] with x h0 h1 h2 h3
  rw [h0, h1, Function.comp_apply]
  rw [h3] at h2
  exact h2

end AEEqFun'

namespace MSp

variable [SFinite μ]

/-- The operator `T_Φ` on `M_ψ(μ)`. -/
noncomputable def compL (e : AEIso μ μ) : MSp μ ψ →L[ℝ] MSp μ ψ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨AEEqFun'.comp e f, by
        show mnorm μ ψ _ < ⊤
        rw [AEEqFun'.mnorm_comp]; exact f.2⟩
      map_add' := fun f g => Subtype.ext (AEEqFun'.comp_add e f g)
      map_smul' := fun c f => Subtype.ext (AEEqFun'.comp_smul e c f) }
    1 (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [norm_def, norm_def]
      show (mnorm μ ψ (AEEqFun'.comp e (f : X →ₘ[μ] ℝ))).toReal ≤ _
      rw [AEEqFun'.mnorm_comp])

theorem coe_compL (e : AEIso μ μ) (f : MSp μ ψ) :
    ((compL e f : MSp μ ψ) : X →ₘ[μ] ℝ) = AEEqFun'.comp e f := rfl

theorem compL_nonneg (e : AEIso μ μ) {f : MSp μ ψ} (hf : 0 ≤ f) : 0 ≤ compL e f := by
  rw [← coe_le_coe] at hf ⊢
  exact AEEqFun'.comp_nonneg e hf

theorem compL_symm_compL (e : AEIso μ μ) (f : MSp μ ψ) :
    compL (ψ := ψ) e.symm (compL e f) = f :=
  Subtype.ext (AEEqFun'.comp_symm_comp e f)

theorem compL_compL_symm (e : AEIso μ μ) (f : MSp μ ψ) :
    compL (ψ := ψ) e (compL e.symm f) = f :=
  Subtype.ext (AEEqFun'.comp_comp_symm e f)

end MSp

end GM
