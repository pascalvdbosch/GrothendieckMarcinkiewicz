import GrothendieckMarcinkiewicz.Space.FunctionNorm
import GrothendieckMarcinkiewicz.Space.Necessity
import GrothendieckMarcinkiewicz.Measure.Lemma42

/-!
# Rearrangement invariant and fully symmetric spaces (Definition 3.21, the spaces `E(μ)`)

**Thesis, Definition 3.21.** A function norm is *rearrangement invariant* if equimeasurable
functions have the same norm, and *fully symmetric* if `∫₀ᵗ f* ≤ ∫₀ᵗ g*` for all `t` implies
`ρ(f) ≤ ρ(g)` (the Hardy–Littlewood–Pólya principle).

**Thesis, Section 6, Equation (30).** For a fully symmetric function norm `ρ₀` on `(0, γ)` with
the Fatou property and a measure `μ` with `μ(X) = γ`, `E(μ) = {f : f* ∈ E(0, γ)}` with
`‖f‖ = ρ₀(f*)`. We prove that `ρ₀ ∘ (·)*` is a function norm with the Fatou property
(`isFunctionNorm_symNorm`, `hasFatou_symNorm`), so `E(μ)` is a Banach lattice (`ESp`), and that
its elements are locally integrable in the sense `∫₀ᵗ f* < ∞` (`lintegral_rearr_lt_top`).

The key facts are `distrib (μγ γ) f* = distrib μ f` (so `(f*)* = f*` on `(0, γ)`), Lemma 3.17
for sums, and the Hardy–Littlewood inequality on `(0, γ)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {X : Type*} [MeasurableSpace X]

section Defs

variable (μ : Measure X)

/-- **Thesis, Definition 3.21**: rearrangement invariance. -/
def IsRearrInvariant (ρ : (X → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∀ f g : X → ℝ≥0∞, (∀ s, distrib μ f s = distrib μ g s) → ρ f = ρ g

/-- **Thesis, Definition 3.21**: full symmetry (Hardy–Littlewood–Pólya). -/
def IsFullySymmetric (ρ : (X → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∀ f g : X → ℝ≥0∞, (∀ t : ℝ, 0 < t → ∫⁻ s in Ioc 0 t, rearr μ f s ≤ ∫⁻ s in Ioc 0 t, rearr μ g s) →
    ρ f ≤ ρ g

variable {μ}

theorem rearr_eq_of_distrib_eq {f g : X → ℝ≥0∞} (h : ∀ s, distrib μ f s = distrib μ g s) :
    rearr μ f = rearr μ g := by
  ext t; unfold rearr; simp_rw [h]

theorem rearr_eq_of_distrib_eq' {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : X → ℝ≥0∞}
    {g : Y → ℝ≥0∞} (h : ∀ s, distrib ν g s = distrib μ f s) : rearr ν g = rearr μ f := by
  ext t; unfold rearr; simp_rw [h]

/-- Fully symmetric norms are rearrangement invariant. -/
theorem IsFullySymmetric.isRearrInvariant {ρ : (X → ℝ≥0∞) → ℝ≥0∞} (h : IsFullySymmetric μ ρ) :
    IsRearrInvariant μ ρ := fun f g hfg =>
  le_antisymm (h f g fun t _ => by rw [rearr_eq_of_distrib_eq hfg])
    (h g f fun t _ => by rw [rearr_eq_of_distrib_eq hfg])

end Defs

/-! ### Rearrangements on `(0, γ)` -/

variable {μ : Measure X}

theorem distrib_le_univ (f : X → ℝ≥0∞) (s : ℝ≥0∞) : distrib μ f s ≤ μ univ :=
  measure_mono (subset_univ _)

/-- `f*` on `(0, μ(X))` is equimeasurable with `f`. -/
theorem distrib_μγ_rearr (f : X → ℝ≥0∞) (s : ℝ≥0∞) :
    distrib (μγ (μ univ)) (rearr μ f) s = distrib μ f s := by
  unfold distrib
  rw [Measure.restrict_apply' (measurableSet_Iγ _)]
  have : {t : ℝ | s < rearr μ f t} ∩ Iγ (μ univ) =
      {t : ℝ | ENNReal.ofReal t < min (distrib μ f s) (μ univ)} ∩ Ioi 0 := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, Iγ, mem_Ioi, lt_rearr_iff, lt_min_iff]
    tauto
  rw [this, volume_ofReal_lt, min_eq_left (distrib_le_univ f s)]
  rfl

theorem rearr_μγ_rearr (f : X → ℝ≥0∞) : rearr (μγ (μ univ)) (rearr μ f) = rearr μ f :=
  rearr_eq_of_distrib_eq' (distrib_μγ_rearr f)

theorem rearr_eq_zero_of_le (f : X → ℝ≥0∞) {t : ℝ} (ht : μ univ ≤ ENNReal.ofReal t) :
    rearr μ f t = 0 :=
  le_antisymm ((rearr_le_iff f t 0).2 ((distrib_le_univ f 0).trans ht)) bot_le

/-- `∫₀ᵗ h ≤ ∫₀ᵗ h*` on `(0, γ)`, for `h` vanishing beyond `γ`. -/
theorem lintegral_le_lintegral_rearr_μγ {γ : ℝ≥0∞} {h : ℝ → ℝ≥0∞} (hh : Measurable h)
    (hzero : ∀ t, γ ≤ ENNReal.ofReal t → h t = 0) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioc 0 t, h s ≤ ∫⁻ s in Ioc 0 t, rearr (μγ γ) h s := by
  have hS : μγ γ (Ioc 0 t) < ∞ := by
    rw [Measure.restrict_apply measurableSet_Ioc]
    exact lt_of_le_of_lt (measure_mono inter_subset_left) (by simp)
  have h1 : ∫⁻ s in Ioc 0 t, h s = ∫⁻ s in Ioc 0 t, h s ∂μγ γ := by
    rw [Measure.restrict_restrict measurableSet_Ioc]
    have : Ioc 0 t = (Ioc 0 t ∩ Iγ γ) ∪ (Ioc 0 t \ Iγ γ) := (inter_union_sdiff _ _).symm
    conv_lhs => rw [this]
    rw [lintegral_union (measurableSet_Ioc.diff (measurableSet_Iγ γ))
      (disjoint_sdiff_right.mono_left inter_subset_right |>.symm.mono_right le_rfl |>.symm)]
    · rw [setLIntegral_congr_fun (measurableSet_Ioc.diff (measurableSet_Iγ γ))
        (fun s hs => hzero s (by
          have := hs.2; simp only [Iγ, mem_inter_iff, mem_ofPred_eq, mem_Ioi, not_and_or,
            not_lt] at this
          rcases this with h' | h'
          · exact h'
          · exact absurd hs.1.1 (not_lt.2 h'))), lintegral_zero, add_zero]
  rw [h1]
  refine (setLIntegral_le_lintegral_rearr hh hS).trans (lintegral_mono_set (Ioc_subset_Ioc_right ?_))
  rw [Measure.restrict_apply measurableSet_Ioc]
  have : volume (Ioc 0 t ∩ Iγ γ) ≤ ENNReal.ofReal t := by
    calc volume (Ioc 0 t ∩ Iγ γ) ≤ volume (Ioc 0 t) := measure_mono inter_subset_left
      _ = ENNReal.ofReal t := by rw [Real.volume_Ioc, sub_zero]
  exact (ENNReal.toReal_le_of_le_ofReal ht.le this)

/-! ### The function norm `ρ₀ ∘ (·)*` -/

/-- The hypotheses of the thesis on `E(0, γ)`: a fully symmetric function norm with the Fatou
property. -/
structure SymData (γ : ℝ≥0∞) (ρ₀ : (ℝ → ℝ≥0∞) → ℝ≥0∞) : Prop where
  fn : IsFunctionNorm (μγ γ) ρ₀
  fatou : HasFatou ρ₀
  sym : IsFullySymmetric (μγ γ) ρ₀

variable (μ) in
/-- `‖f‖_{E(μ)} = ρ₀(f*)` (thesis, Equation (30)). -/
noncomputable def symNorm (ρ₀ : (ℝ → ℝ≥0∞) → ℝ≥0∞) (f : X → ℝ≥0∞) : ℝ≥0∞ := ρ₀ (rearr μ f)

variable {ρ₀ : (ℝ → ℝ≥0∞) → ℝ≥0∞}

theorem rearr_add_le_comparison [SFinite μ] {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioc 0 t, rearr (μγ (μ univ)) (rearr μ (f + g)) s ≤
      ∫⁻ s in Ioc 0 t, rearr (μγ (μ univ)) (rearr μ f + rearr μ g) s := by
  rw [rearr_μγ_rearr]
  have hsum : ∫⁻ s in Ioc 0 t, rearr μ (f + g) s ≤
      (∫⁻ s in Ioc 0 t, rearr μ f s) + ∫⁻ s in Ioc 0 t, rearr μ g s := by
    rw [rearr_congr_ae (hf.ae_eq_mk.add hg.ae_eq_mk), rearr_congr_ae hf.ae_eq_mk,
      rearr_congr_ae hg.ae_eq_mk]
    exact thesis_lemma_3_17 hf.measurable_mk hg.measurable_mk ht.le
  refine hsum.trans ?_
  rw [← lintegral_add_left (measurable_rearr f)]
  exact lintegral_le_lintegral_rearr_μγ ((measurable_rearr f).add (measurable_rearr g))
    (fun s hs => by
      simp only [Pi.add_apply, rearr_eq_zero_of_le f hs, rearr_eq_zero_of_le g hs, add_zero]) ht

theorem isFunctionNorm_symNorm [SFinite μ] (hρ : SymData (μ univ) ρ₀) :
    IsFunctionNorm μ (symNorm μ ρ₀) where
  mono_ae {f g} h := hρ.fn.mono_ae (Eventually.of_forall fun t => rearr_mono_ae h t)
  add_le {f g} hf hg := by
    unfold symNorm
    calc ρ₀ (rearr μ (f + g)) ≤ ρ₀ (rearr μ f + rearr μ g) :=
          hρ.sym _ _ fun t ht => rearr_add_le_comparison hf hg ht
      _ ≤ ρ₀ (rearr μ f) + ρ₀ (rearr μ g) :=
          hρ.fn.add_le (measurable_rearr f).aemeasurable (measurable_rearr g).aemeasurable
  const_mul {c} hc f := by
    unfold symNorm
    have : rearr μ (fun x => c * f x) = fun t => c * rearr μ f t :=
      funext fun t => rearr_const_mul hc f t
    rw [this, hρ.fn.const_mul hc]
  eq_zero_iff {f} := by
    unfold symNorm
    rw [hρ.fn.eq_zero_iff]
    constructor
    · intro h
      have h1 : distrib μ f 0 = 0 := by
        rw [← distrib_μγ_rearr, distrib_congr_ae h]
        simp [distrib]
      have : μ {x | 0 < f x} = 0 := h1
      rw [measure_eq_zero_iff_ae_notMem] at this
      filter_upwards [this] with x hx
      simpa using hx
    · intro h
      rw [rearr_congr_ae h]
      exact Eventually.of_forall fun t => rearr_zero t

theorem hasFatou_symNorm (hρ : SymData (μ univ) ρ₀) : HasFatou (symNorm μ ρ₀) := by
  intro f hf
  unfold symNorm
  have h1 : rearr μ (fun x => ⨆ n, f n x) = fun t => ⨆ n, rearr μ (f n) t :=
    funext fun t => rearr_iSup hf t
  rw [h1]
  exact hρ.fatou _ fun m n hmn t => rearr_mono_ae (Eventually.of_forall fun x => hf hmn x) t

variable (μ) in
/-- The space `E(μ)` of the thesis (Equation (30)). -/
abbrev ESp [SFinite μ] (hρ : SymData (μ univ) ρ₀) : Type _ := FSp (isFunctionNorm_symNorm hρ)

instance [SFinite μ] (hρ : SymData (μ univ) ρ₀) : CompleteSpace (ESp μ hρ) :=
  FSp.completeSpace _ (hasFatou_symNorm hρ)

/-! ### Local integrability -/

/-- Elements of `E(μ)` satisfy `∫₀ᵗ f* < ∞` (a fully symmetric space embeds in `L¹ + L^∞`). -/
theorem lintegral_rearr_lt_top [SFinite μ] (hρ : SymData (μ univ) ρ₀) {f : X → ℝ≥0∞}
    (hf : symNorm μ ρ₀ f < ∞) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioc 0 t, rearr μ f s < ∞ := by
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · have : ∀ s, rearr μ f s = 0 := fun s => le_antisymm
      ((rearr_le_iff f s 0).2 ((distrib_le_univ f 0).trans (by rw [h0]; exact bot_le))) bot_le
    simp [this]
  by_contra hinf
  rw [not_lt, top_le_iff] at hinf
  -- then `∫₀ʳ f* = ∞` for every `r > 0`
  have hall : ∀ r : ℝ, 0 < r → ∫⁻ s in Ioc 0 r, rearr μ f s = ∞ := by
    intro r hr
    rcases le_or_gt t r with htr | hrt
    · exact top_unique (hinf ▸ lintegral_mono_set (Ioc_subset_Ioc_right htr))
    · by_cases hr' : rearr μ f r = ∞
      · have hc : ∀ s ∈ Ioc 0 r, rearr μ f s = ∞ := fun s hs =>
          top_unique (hr' ▸ rearr_anti f hs.2)
        rw [setLIntegral_congr_fun measurableSet_Ioc hc, setLIntegral_const, Real.volume_Ioc,
          sub_zero, ENNReal.top_mul (by simpa using hr)]
      · have hsplit : Ioc 0 t = Ioc 0 r ∪ Ioc r t := (Ioc_union_Ioc_eq_Ioc hr.le hrt.le).symm
        rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)] at hinf
        have hb : ∫⁻ s in Ioc r t, rearr μ f s ≤ ∫⁻ s in Ioc r t, rearr μ f r :=
          setLIntegral_mono' measurableSet_Ioc fun s hs => rearr_anti f hs.1.le
        have hbfin : ∫⁻ s in Ioc r t, rearr μ f s < ∞ := by
          refine lt_of_le_of_lt hb ?_
          rw [setLIntegral_const, Real.volume_Ioc]
          exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hr') ENNReal.ofReal_lt_top
        by_contra hA
        exact absurd hinf (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hA, hbfin⟩).ne
  -- compare with `n · 1_{(0, γ)}`
  set γ := μ univ
  have hcmp : ∀ n : ℕ, ρ₀ (fun s => (n : ℝ≥0∞) * (Iγ γ).indicator 1 s) ≤ ρ₀ (rearr μ f) := by
    intro n
    refine hρ.sym _ _ fun r hr => ?_
    rw [rearr_μγ_rearr, hall r hr]
    exact le_top
  have hone : ρ₀ ((Iγ γ).indicator 1) = 0 := by
    by_contra hne
    have hfin : ρ₀ (rearr μ f) < ∞ := hf
    have : ∀ n : ℕ, (n : ℝ≥0∞) * ρ₀ ((Iγ γ).indicator 1) ≤ ρ₀ (rearr μ f) := fun n => by
      rw [← hρ.fn.const_mul (ENNReal.natCast_ne_top n)]; exact hcmp n
    have hlim : ⨆ n : ℕ, (n : ℝ≥0∞) * ρ₀ ((Iγ γ).indicator 1) = ∞ := by
      rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul hne]
    exact absurd (hlim ▸ iSup_le this) (not_le.2 hfin)
  rw [hρ.fn.eq_zero_iff] at hone
  have : μγ γ (Iγ γ) = 0 := measure_eq_zero_iff_ae_notMem.2
    (hone.mono fun x hx hxI => by simp [indicator_of_mem hxI] at hx)
  rw [Measure.restrict_apply (measurableSet_Iγ γ), inter_self, volume_Iγ] at this
  exact h0 this

end GM
