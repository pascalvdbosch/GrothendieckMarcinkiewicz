import GrothendieckMarcinkiewicz.Rearrangement.Basic

/-!
# The truncation formula and subadditivity of `∫₀ᵗ f*`

* `lintegral_tsub_rearr`: `∫_{(0,∞)} (f* - λ) = ∫ (f - λ) dμ`.
* `lintegral_Ioc_rearr_eq_iInf`: the truncation formula
  `∫₀ᵗ f* = inf_{λ ≥ 0} (∫ (f - λ)⁺ dμ + t λ)`.
  This is the `K`-functional of the couple `(L¹, L^∞)` evaluated at the truncation level
  `λ = f*(t)`, and holds on every s-finite measure space, with or without atoms.
* `thesis_lemma_3_17`: `∫₀ᵗ (f+g)* ≤ ∫₀ᵗ f* + ∫₀ᵗ g*`, equivalently `(f+g)** ≤ f** + g**`.
  The thesis cites Bennett–Sharpley; here it is a direct consequence of the formula.
* `maxFun`: the maximal function `f**(t) = (1/t) ∫₀ᵗ f*` (Definition 3.15).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem distrib_tsub (f : X → ℝ≥0∞) (c s : ℝ≥0∞) :
    distrib μ (fun x => f x - c) s = distrib μ f (s + c) := by
  unfold distrib
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  exact lt_tsub_iff_right

/-- `∫_{(0,∞)} (f* - c) = ∫ (f - c) dμ`. -/
theorem lintegral_tsub_rearr [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), (rearr μ f t - c) = ∫⁻ x, (f x - c) ∂μ := by
  refine lintegral_eq_of_distrib_eq ((measurable_rearr f).sub_const c) (hf.sub_const c)
    fun s => ?_
  rw [distrib_tsub, distrib_tsub, distrib_rearr]

/-- **The truncation formula.** For `t ≥ 0`,
`∫₀ᵗ f* = inf_λ (∫ (f - λ) dμ + t λ)`. -/
theorem lintegral_Ioc_rearr_eq_iInf [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫⁻ s in Ioc 0 t, rearr μ f s = ⨅ c : ℝ≥0∞, (∫⁻ x, (f x - c) ∂μ) + ENNReal.ofReal t * c := by
  apply le_antisymm
  · refine le_iInf fun c => ?_
    rcases eq_or_ne c ∞ with rfl | hc
    · rcases ht.eq_or_lt with rfl | ht'
      · simp
      · rw [ENNReal.mul_top (by simpa using ht'), add_top]; exact le_top
    calc ∫⁻ s in Ioc 0 t, rearr μ f s
        ≤ ∫⁻ s in Ioc 0 t, ((rearr μ f s - c) + c) := lintegral_mono fun s => le_tsub_add
      _ = (∫⁻ s in Ioc 0 t, (rearr μ f s - c)) + c * volume (Ioc 0 t) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ (∫⁻ s in Ioi (0 : ℝ), (rearr μ f s - c)) + ENNReal.ofReal t * c := by
          rw [Real.volume_Ioc, sub_zero, mul_comm]
          gcongr
          exact Ioc_subset_Ioi_self
      _ = (∫⁻ x, (f x - c) ∂μ) + ENNReal.ofReal t * c := by rw [lintegral_tsub_rearr hf]
  · rcases ht.eq_or_lt with rfl | ht'
    · refine iInf_le_of_le ∞ ?_
      simp
    set c := rearr μ f t
    rcases eq_or_ne c ∞ with hc | hc
    · -- `f* = ∞` on `(0, t]`
      have hconst : ∀ s ∈ Ioc 0 t, rearr μ f s = ∞ := fun s hs =>
        top_le_iff.1 (hc ▸ rearr_anti f hs.2)
      rw [setLIntegral_congr_fun measurableSet_Ioc hconst, setLIntegral_const, Real.volume_Ioc,
        sub_zero, ENNReal.top_mul (by simpa using ht')]
      exact le_top
    refine iInf_le_of_le c ?_
    have hzero : ∀ s ∈ Ioi t, rearr μ f s - c = 0 := fun s hs =>
      tsub_eq_zero_of_le (rearr_anti f (le_of_lt hs))
    have hsplit : ∫⁻ s in Ioi (0 : ℝ), (rearr μ f s - c) =
        ∫⁻ s in Ioc 0 t, (rearr μ f s - c) := by
      rw [← Ioc_union_Ioi_eq_Ioi ht, lintegral_union measurableSet_Ioi
        (Ioc_disjoint_Ioi le_rfl), setLIntegral_congr_fun measurableSet_Ioi hzero]
      simp
    have hge : ∀ s ∈ Ioc 0 t, rearr μ f s - c + c = rearr μ f s := fun s hs =>
      tsub_add_cancel_of_le (rearr_anti f hs.2)
    rw [← lintegral_tsub_rearr hf, hsplit]
    calc (∫⁻ s in Ioc 0 t, (rearr μ f s - c)) + ENNReal.ofReal t * c
        = ∫⁻ s in Ioc 0 t, ((rearr μ f s - c) + c) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
            sub_zero, mul_comm]
      _ = ∫⁻ s in Ioc 0 t, rearr μ f s := setLIntegral_congr_fun measurableSet_Ioc hge
      _ ≤ _ := le_rfl

/-- **Thesis, Lemma 3.17.** Subadditivity of `t ↦ ∫₀ᵗ f*`. -/
theorem thesis_lemma_3_17 [SFinite μ] {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc 0 t, rearr μ (f + g) s ≤
      (∫⁻ s in Ioc 0 t, rearr μ f s) + ∫⁻ s in Ioc 0 t, rearr μ g s := by
  rw [lintegral_Ioc_rearr_eq_iInf (hf.add hg) ht, lintegral_Ioc_rearr_eq_iInf hf ht,
    lintegral_Ioc_rearr_eq_iInf hg ht]
  refine ENNReal.le_iInf_add_iInf fun a b => iInf_le_of_le (a + b) ?_
  calc (∫⁻ x, ((f + g) x - (a + b)) ∂μ) + ENNReal.ofReal t * (a + b)
      ≤ (∫⁻ x, ((f x - a) + (g x - b)) ∂μ) + ENNReal.ofReal t * (a + b) := by
        gcongr with x
        exact add_tsub_add_le_tsub_add_tsub
    _ = (∫⁻ x, (f x - a) ∂μ) + ENNReal.ofReal t * a +
          ((∫⁻ x, (g x - b) ∂μ) + ENNReal.ofReal t * b) := by
        rw [lintegral_add_left (hf.sub_const a), mul_add]
        ring

/-- **Thesis, Definition 3.15.** The maximal function `f**(t) = (1/t) ∫₀ᵗ f*`. -/
noncomputable def maxFun (μ : Measure X) (f : X → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ f s

/-- Subadditivity of the maximal function (thesis, Lemma 3.17). -/
theorem maxFun_add_le [SFinite μ] {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {t : ℝ} (ht : 0 ≤ t) : maxFun μ (f + g) t ≤ maxFun μ f t + maxFun μ g t := by
  unfold maxFun
  rw [← mul_add]
  gcongr
  exact thesis_lemma_3_17 hf hg ht

/-- **Thesis, Lemma 3.16 (domination).** `f* ≤ f**`. -/
theorem rearr_le_maxFun (f : X → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    rearr μ f t ≤ maxFun μ f t := by
  unfold maxFun
  have hpos : ENNReal.ofReal t ≠ 0 := by simpa using ht
  calc rearr μ f t = (ENNReal.ofReal t)⁻¹ * (rearr μ f t * ENNReal.ofReal t) := by
        rw [mul_comm (rearr μ f t), ← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top,
          one_mul]
    _ = (ENNReal.ofReal t)⁻¹ * ∫⁻ _ in Ioc 0 t, rearr μ f t := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ f s := by
        exact mul_le_mul_right
          (setLIntegral_mono (measurable_rearr f) fun s (hs : s ∈ Ioc 0 t) => rearr_anti f hs.2) _

end GM
