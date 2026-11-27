import GrothendieckMarcinkiewicz.Rearrangement.Marcinkiewicz

/-!
# The Marcinkiewicz space as a normed lattice

Thesis Definition 3.28 and Lemma 3.2. For an s-finite measure `μ` and `ψ : ℝ → ℝ`, the
Marcinkiewicz space `MSp μ ψ` is the space of a.e. classes of real measurable functions with
finite Marcinkiewicz norm `‖f‖ = sup_{t>0} (1/ψ(t)) ∫₀ᵗ |f|*`.

This file builds it as a real normed space and a lattice with solid norm. Completeness
(Lemma 3.4, from the Fatou property) is in `Space/Complete.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

instance AEEqFun.instIsOrderedAddMonoidReal : IsOrderedAddMonoid (X →ₘ[μ] ℝ) where
  add_le_add_left a b h c := by
    rw [← AEEqFun.coeFn_le] at h ⊢
    filter_upwards [h, AEEqFun.coeFn_add a c, AEEqFun.coeFn_add b c] with x hx h1 h2
    rw [h1, h2]
    simp only [Pi.add_apply]
    linarith

theorem marcNorm_add_le_ae [SFinite μ] {ψ : ℝ → ℝ} {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) : marcNorm μ ψ (f + g) ≤ marcNorm μ ψ f + marcNorm μ ψ g := by
  rw [marcNorm_congr_ae (hf.ae_eq_mk.add hg.ae_eq_mk), marcNorm_congr_ae hf.ae_eq_mk,
    marcNorm_congr_ae hg.ae_eq_mk]
  exact marcNorm_add_le hf.measurable_mk hg.measurable_mk

variable (μ) in
/-- The Marcinkiewicz norm of an a.e. class, as an extended real. -/
noncomputable def mnorm (ψ : ℝ → ℝ) (f : X →ₘ[μ] ℝ) : ℝ≥0∞ :=
  marcNorm μ ψ fun x => ‖f x‖ₑ

variable {ψ : ℝ → ℝ}

theorem mnorm_le_of_ae {f g : X →ₘ[μ] ℝ} (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) :
    mnorm μ ψ f ≤ mnorm μ ψ g := by
  refine marcNorm_mono_ae (h.mono fun x hx => ?_)
  simp only [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hx

theorem mnorm_le_add_of_ae [SFinite μ] {f g h : X →ₘ[μ] ℝ}
    (hle : ∀ᵐ x ∂μ, |f x| ≤ |g x| + |h x|) : mnorm μ ψ f ≤ mnorm μ ψ g + mnorm μ ψ h := by
  calc mnorm μ ψ f ≤ marcNorm μ ψ ((fun x => ‖g x‖ₑ) + fun x => ‖h x‖ₑ) := by
        refine marcNorm_mono_ae (hle.mono fun x hx => ?_)
        simp only [Pi.add_apply, Real.eNorm_eq_ofReal_abs]
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hx
    _ ≤ mnorm μ ψ g + mnorm μ ψ h :=
        marcNorm_add_le_ae g.aestronglyMeasurable.eNorm h.aestronglyMeasurable.eNorm

theorem mnorm_add_le [SFinite μ] (f g : X →ₘ[μ] ℝ) :
    mnorm μ ψ (f + g) ≤ mnorm μ ψ f + mnorm μ ψ g :=
  mnorm_le_add_of_ae ((AEEqFun.coeFn_add f g).mono fun x hx => by
    rw [hx, Pi.add_apply]; exact abs_add_le _ _)

theorem mnorm_congr {f g : X →ₘ[μ] ℝ} (h : ∀ᵐ x ∂μ, |f x| = |g x|) :
    mnorm μ ψ f = mnorm μ ψ g :=
  le_antisymm (mnorm_le_of_ae (h.mono fun _ hx => hx.le))
    (mnorm_le_of_ae (h.mono fun _ hx => hx.ge))

theorem mnorm_neg (f : X →ₘ[μ] ℝ) : mnorm μ ψ (-f) = mnorm μ ψ f :=
  mnorm_congr ((AEEqFun.coeFn_neg f).mono fun x hx => by rw [hx, Pi.neg_apply, abs_neg])

theorem mnorm_abs (f : X →ₘ[μ] ℝ) : mnorm μ ψ |f| = mnorm μ ψ f :=
  mnorm_congr ((AEEqFun.coeFn_abs f).mono fun x hx => by rw [hx, abs_abs])

theorem mnorm_smul (c : ℝ) (f : X →ₘ[μ] ℝ) : mnorm μ ψ (c • f) = ‖c‖ₑ * mnorm μ ψ f := by
  unfold mnorm
  rw [← marcNorm_const_mul eNorm_ne_top]
  refine marcNorm_congr_ae ((AEEqFun.coeFn_smul c f).mono fun x hx => ?_)
  dsimp only
  rw [hx, Pi.smul_apply, smul_eq_mul, eNorm_mul]

theorem mnorm_zero : mnorm μ ψ (0 : X →ₘ[μ] ℝ) = 0 := by
  rw [mnorm, marcNorm_congr_ae (g := 0) ((AEEqFun.coeFn_zero (μ := μ) (β := ℝ)).mono
    fun x hx => by simp [hx]), marcNorm_zero]

theorem mnorm_eq_zero_iff {f : X →ₘ[μ] ℝ} : mnorm μ ψ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [mnorm, marcNorm_eq_zero_iff] at h
    rw [AEEqFun.ext_iff]
    filter_upwards [h, AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x hx h0
    rw [h0]
    simpa using hx
  · rintro rfl; exact mnorm_zero

variable (μ ψ) in
/-- **Thesis, Definition 3.28.** The Marcinkiewicz space as a submodule of `L⁰(μ)`. -/
def MSubmodule [SFinite μ] : Submodule ℝ (X →ₘ[μ] ℝ) where
  carrier := {f | mnorm μ ψ f < ∞}
  add_mem' {f g} hf hg := lt_of_le_of_lt (mnorm_add_le f g) (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  zero_mem' := by simp [mnorm_zero]
  smul_mem' c f hf := by
    simp only [mem_ofPred_eq] at hf ⊢
    rw [mnorm_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf

variable (μ ψ) in
/-- The Marcinkiewicz space `M_ψ(μ)`. -/
abbrev MSp [SFinite μ] := ↥(MSubmodule μ ψ)

namespace MSp

variable [SFinite μ]

theorem mnorm_lt_top (f : MSp μ ψ) : mnorm μ ψ (f : X →ₘ[μ] ℝ) < ∞ := f.2

theorem sup_mem {f g : X →ₘ[μ] ℝ} (hf : f ∈ MSubmodule μ ψ) (hg : g ∈ MSubmodule μ ψ) :
    f ⊔ g ∈ MSubmodule μ ψ := by
  refine lt_of_le_of_lt (mnorm_le_add_of_ae ?_) (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  filter_upwards [AEEqFun.coeFn_sup f g] with x hx
  rw [hx]
  exact (abs_max_le_max_abs_abs).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

theorem inf_mem {f g : X →ₘ[μ] ℝ} (hf : f ∈ MSubmodule μ ψ) (hg : g ∈ MSubmodule μ ψ) :
    f ⊓ g ∈ MSubmodule μ ψ := by
  refine lt_of_le_of_lt (mnorm_le_add_of_ae ?_) (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  filter_upwards [AEEqFun.coeFn_inf f g] with x hx
  rw [hx]
  exact (abs_min_le_max_abs_abs).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

instance : Lattice (MSp μ ψ) :=
  Subtype.lattice (fun _ _ hf hg => sup_mem hf hg) (fun _ _ hf hg => inf_mem hf hg)

@[simp, norm_cast] theorem coe_sup (f g : MSp μ ψ) :
    ((f ⊔ g : MSp μ ψ) : X →ₘ[μ] ℝ) = (f : X →ₘ[μ] ℝ) ⊔ g := rfl

@[simp, norm_cast] theorem coe_inf (f g : MSp μ ψ) :
    ((f ⊓ g : MSp μ ψ) : X →ₘ[μ] ℝ) = (f : X →ₘ[μ] ℝ) ⊓ g := rfl

theorem coe_le_coe {f g : MSp μ ψ} : (f : X →ₘ[μ] ℝ) ≤ g ↔ f ≤ g := Iff.rfl

@[simp, norm_cast] theorem coe_abs (f : MSp μ ψ) :
    ((|f| : MSp μ ψ) : X →ₘ[μ] ℝ) = |(f : X →ₘ[μ] ℝ)| := rfl

instance : IsOrderedAddMonoid (MSp μ ψ) where
  add_le_add_left a b h c := by
    rw [← coe_le_coe] at h ⊢
    simpa using add_le_add_left h (c : X →ₘ[μ] ℝ)

/-- The norm, as an `AddGroupNorm`. -/
noncomputable def addGroupNorm : AddGroupNorm (MSp μ ψ) where
  toFun f := (mnorm μ ψ (f : X →ₘ[μ] ℝ)).toReal
  map_zero' := by simp [mnorm_zero]
  add_le' f g := by
    rw [← ENNReal.toReal_add (mnorm_lt_top f).ne (mnorm_lt_top g).ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨mnorm_lt_top f, mnorm_lt_top g⟩).ne
      (mnorm_add_le _ _)
  neg' f := by simp [mnorm_neg]
  eq_zero_of_map_eq_zero' f h := by
    rw [ENNReal.toReal_eq_zero_iff] at h
    rcases h with h | h
    · exact Subtype.ext (mnorm_eq_zero_iff.1 h)
    · exact absurd h (mnorm_lt_top f).ne

noncomputable instance : NormedAddCommGroup (MSp μ ψ) := addGroupNorm.toNormedAddCommGroup

theorem norm_def (f : MSp μ ψ) : ‖f‖ = (mnorm μ ψ (f : X →ₘ[μ] ℝ)).toReal := rfl

theorem ofReal_norm (f : MSp μ ψ) : ENNReal.ofReal ‖f‖ = mnorm μ ψ (f : X →ₘ[μ] ℝ) := by
  rw [norm_def, ENNReal.ofReal_toReal (mnorm_lt_top f).ne]

noncomputable instance : NormedSpace ℝ (MSp μ ψ) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, Submodule.coe_smul, mnorm_smul, ENNReal.toReal_mul]
    simp

instance : HasSolidNorm (MSp μ ψ) where
  solid f g h := by
    rw [← coe_le_coe, coe_abs, coe_abs, ← AEEqFun.coeFn_le] at h
    rw [norm_def, norm_def]
    refine ENNReal.toReal_mono (mnorm_lt_top g).ne (mnorm_le_of_ae ?_)
    filter_upwards [h, AEEqFun.coeFn_abs (f : X →ₘ[μ] ℝ), AEEqFun.coeFn_abs (g : X →ₘ[μ] ℝ)]
      with x hx h1 h2
    rw [h1, h2] at hx
    exact hx

end MSp

end GM
