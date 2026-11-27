import Mathlib

/-!
# Distribution functions and decreasing rearrangements

Thesis §3.1.2–3.1.3. Functions take values in `ℝ≥0∞` (apply the results to `‖f‖ₑ` for real
or vector valued `f`); the rearrangement is a function on `ℝ`, relevant on `(0, ∞)`.

* `distrib μ f s = μ {s < f}` (Definition 3.7), antitone and right continuous (Lemma 3.8).
* `rearr μ f t = inf {s : d_f(s) ≤ t}` (Definition 3.10), antitone (Lemma 3.11).
* `rearr_le_iff`: `f*(t) ≤ s ↔ d_f(s) ≤ t`, the basic duality.
* `distrib_rearr`: `f*` is equimeasurable with `f` (Lemma 3.12).
* `thesis_lemma_3_13`: `(f+g)*(s+t) ≤ f*(s) + g*(t)`.
* `rearr_smul`, `rearr_mono`: homogeneity and monotonicity.
* `lintegral_eq_lintegral_distrib`: layer cake for `ℝ≥0∞`-valued functions.
* `lintegral_rearr`: `∫₀^∞ f* = ∫ f dμ`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- **Thesis, Definition 3.7.** The distribution function `d_f(s) = μ{x : f(x) > s}`. -/
def distrib (f : X → ℝ≥0∞) (s : ℝ≥0∞) : ℝ≥0∞ := μ {x | s < f x}

/-- **Thesis, Definition 3.10.** The decreasing rearrangement
`f*(t) = inf {s ≥ 0 : d_f(s) ≤ t}`. -/
noncomputable def rearr (f : X → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  sInf {s | distrib μ f s ≤ ENNReal.ofReal t}

variable {μ}

/-- **Thesis, Lemma 3.8 (monotonicity).** -/
theorem distrib_anti (f : X → ℝ≥0∞) : Antitone (distrib μ f) :=
  fun _ _ hab => measure_mono fun _ hx => lt_of_le_of_lt hab hx

theorem distrib_top (f : X → ℝ≥0∞) : distrib μ f ∞ = 0 := by
  simp [distrib]

theorem distrib_mono_ae {f g : X → ℝ≥0∞} (h : f ≤ᵐ[μ] g) (s : ℝ≥0∞) :
    distrib μ f s ≤ distrib μ g s :=
  measure_mono_ae (h.mono fun _ hx (hs : s < _) => lt_of_lt_of_le hs hx)

theorem distrib_congr_ae {f g : X → ℝ≥0∞} (h : f =ᵐ[μ] g) (s : ℝ≥0∞) :
    distrib μ f s = distrib μ g s :=
  le_antisymm (distrib_mono_ae h.le s) (distrib_mono_ae h.symm.le s)

/-- **Thesis, Lemma 3.8 (right continuity).** -/
theorem distrib_eq_iSup (f : X → ℝ≥0∞) (s : ℝ≥0∞) :
    distrib μ f s = ⨆ n : ℕ, distrib μ f (s + (n : ℝ≥0∞)⁻¹) := by
  have hmono : Monotone fun n : ℕ => {x | s + (n : ℝ≥0∞)⁻¹ < f x} := by
    intro m n hmn x hx
    simp only [mem_ofPred_eq] at hx ⊢
    refine lt_of_le_of_lt ?_ hx
    gcongr
  have hU : {x | s < f x} = ⋃ n : ℕ, {x | s + (n : ℝ≥0∞)⁻¹ < f x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨r, hr, hsr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (r : ℝ≥0∞)) (by simpa using hr.ne')
      exact ⟨n, lt_of_le_of_lt (by gcongr) hsr⟩
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt le_self_add hn
  unfold distrib
  rw [hU, hmono.measure_iUnion]

/-- `s < f*(t)` exactly when... the key duality: `f*(t) ≤ s ↔ d_f(s) ≤ t`. -/
theorem rearr_le_iff (f : X → ℝ≥0∞) (t : ℝ) (s : ℝ≥0∞) :
    rearr μ f t ≤ s ↔ distrib μ f s ≤ ENNReal.ofReal t := by
  constructor
  · intro h
    rcases eq_or_ne s ∞ with rfl | hs
    · simp [distrib_top]
    rw [distrib_eq_iSup f s]
    refine iSup_le fun n => ?_
    rcases eq_or_ne (s + (n : ℝ≥0∞)⁻¹) ∞ with htop | htop
    · rw [htop, distrib_top]; exact bot_le
    have hlt : rearr μ f t < s + (n : ℝ≥0∞)⁻¹ :=
      lt_of_le_of_lt h (ENNReal.lt_add_right hs (by simp))
    obtain ⟨a, ha, hlt'⟩ := sInf_lt_iff.1 hlt
    exact (distrib_anti f hlt'.le).trans ha
  · intro h
    exact sInf_le h

theorem lt_rearr_iff (f : X → ℝ≥0∞) (t : ℝ) (s : ℝ≥0∞) :
    s < rearr μ f t ↔ ENNReal.ofReal t < distrib μ f s := by
  rw [← not_le, rearr_le_iff, not_le]

theorem distrib_rearr_le (f : X → ℝ≥0∞) (t : ℝ) :
    distrib μ f (rearr μ f t) ≤ ENNReal.ofReal t :=
  (rearr_le_iff f t _).1 le_rfl

/-- **Thesis, Lemma 3.11 (monotonicity).** -/
theorem rearr_anti (f : X → ℝ≥0∞) : Antitone (rearr μ f) := by
  intro t t' htt'
  rw [rearr_le_iff]
  exact (distrib_rearr_le f t).trans (ENNReal.ofReal_le_ofReal htt')

theorem measurable_rearr (f : X → ℝ≥0∞) : Measurable (rearr μ f) :=
  (rearr_anti f).measurable

theorem rearr_mono_ae {f g : X → ℝ≥0∞} (h : f ≤ᵐ[μ] g) (t : ℝ) :
    rearr μ f t ≤ rearr μ g t := by
  rw [rearr_le_iff]
  exact (distrib_mono_ae h _).trans (distrib_rearr_le g t)

theorem rearr_congr_ae {f g : X → ℝ≥0∞} (h : f =ᵐ[μ] g) : rearr μ f = rearr μ g :=
  funext fun t => le_antisymm (rearr_mono_ae h.le t) (rearr_mono_ae h.symm.le t)

theorem rearr_zero (t : ℝ) : rearr μ (0 : X → ℝ≥0∞) t = 0 := by
  apply le_antisymm _ bot_le
  rw [rearr_le_iff]
  simp [distrib]

/-- **Thesis, Lemma 3.13.** `(f + g)*(s + t) ≤ f*(s) + g*(t)`. -/
theorem thesis_lemma_3_13 (f g : X → ℝ≥0∞) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rearr μ (f + g) (s + t) ≤ rearr μ f s + rearr μ g t := by
  rw [rearr_le_iff]
  set a := rearr μ f s
  set b := rearr μ g t
  have hsub : {x | a + b < (f + g) x} ⊆ {x | a < f x} ∪ {x | b < g x} := by
    intro x hx
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    exact absurd hx (not_lt.2 (add_le_add hnot.1 hnot.2))
  calc distrib μ (f + g) (a + b) ≤ μ ({x | a < f x} ∪ {x | b < g x}) := measure_mono hsub
    _ ≤ distrib μ f a + distrib μ g b := measure_union_le _ _
    _ ≤ ENNReal.ofReal s + ENNReal.ofReal t :=
        add_le_add (distrib_rearr_le f s) (distrib_rearr_le g t)
    _ = ENNReal.ofReal (s + t) := (ENNReal.ofReal_add hs ht).symm

theorem distrib_const_mul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (f : X → ℝ≥0∞) (s : ℝ≥0∞) :
    distrib μ (fun x => c * f x) (c * s) = distrib μ f s := by
  unfold distrib
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  exact ENNReal.mul_lt_mul_iff_right hc0 hc

/-- Homogeneity: `(c f)* = c f*` for finite `c`. -/
theorem rearr_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : X → ℝ≥0∞) (t : ℝ) :
    rearr μ (fun x => c * f x) t = c * rearr μ f t := by
  rcases eq_or_ne c 0 with rfl | hc0
  · have : (fun x => (0 : ℝ≥0∞) * f x) = 0 := by ext; simp
    rw [this, rearr_zero, zero_mul]
  apply le_antisymm
  · rw [rearr_le_iff, distrib_const_mul hc0 hc]
    exact distrib_rearr_le f t
  · have h : rearr μ f t ≤ c⁻¹ * rearr μ (fun x => c * f x) t := by
      rw [rearr_le_iff]
      have := distrib_const_mul (μ := μ) hc0 hc f (c⁻¹ * rearr μ (fun x => c * f x) t)
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul] at this
      rw [← this]
      exact distrib_rearr_le _ t
    calc c * rearr μ f t ≤ c * (c⁻¹ * rearr μ (fun x => c * f x) t) := by gcongr
      _ = rearr μ (fun x => c * f x) t := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]

/-- `volume {s > 0 : ofReal s < a} = a`. -/
theorem volume_ofReal_lt (a : ℝ≥0∞) :
    volume ({s : ℝ | ENNReal.ofReal s < a} ∩ Ioi 0) = a := by
  rcases eq_or_ne a ∞ with rfl | ha
  · have : {s : ℝ | ENNReal.ofReal s < ∞} ∩ Ioi 0 = Ioi 0 := by
      ext s; simp
    rw [this, Real.volume_Ioi]
  · have : {s : ℝ | ENNReal.ofReal s < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
      ext s
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).1 h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ha).2 h2, h1⟩
    rw [this, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

/-- **Thesis, Lemma 3.12.** `f*` (on `(0, ∞)` with Lebesgue measure) and `f` are
equimeasurable. -/
theorem distrib_rearr (f : X → ℝ≥0∞) (s : ℝ≥0∞) :
    distrib (volume.restrict (Ioi (0 : ℝ))) (rearr μ f) s = distrib μ f s := by
  unfold distrib
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have : {t : ℝ | s < rearr μ f t} = {t : ℝ | ENNReal.ofReal t < distrib μ f s} := by
    ext t; exact lt_rearr_iff f t s
  rw [this]
  exact volume_ofReal_lt _

/-- Layer cake for `ℝ≥0∞`-valued measurable functions:
`∫ f dμ = ∫_{(0,∞)} μ{f > s} ds`. -/
theorem lintegral_eq_lintegral_distrib [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ s in Ioi (0 : ℝ), distrib μ f (ENNReal.ofReal s) := by
  set ν : Measure ℝ := volume.restrict (Ioi 0)
  have hset : MeasurableSet {p : X × ℝ | ENNReal.ofReal p.2 < f p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
  have hin : ∀ x, ∫⁻ s, {p : X × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, s) ∂ν =
      f x := by
    intro x
    have : (fun s => {p : X × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, s)) =
        {s : ℝ | ENNReal.ofReal s < f x}.indicator (1 : ℝ → ℝ≥0∞) := by
      ext s; simp [indicator]
    rw [this, lintegral_indicator_one (measurableSet_lt ENNReal.measurable_ofReal
      measurable_const), Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal
      measurable_const)]
    exact volume_ofReal_lt _
  have hout : ∀ s, ∫⁻ x, {p : X × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, s) ∂μ =
      distrib μ f (ENNReal.ofReal s) := by
    intro s
    have : (fun x => {p : X × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, s)) =
        {x : X | ENNReal.ofReal s < f x}.indicator (1 : X → ℝ≥0∞) := by
      ext x; simp [indicator]
    rw [this, lintegral_indicator_one (measurableSet_lt measurable_const hf)]
    rfl
  calc ∫⁻ x, f x ∂μ
      = ∫⁻ x, ∫⁻ s, {p : X × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, s) ∂ν ∂μ := by
        simp_rw [hin]
    _ = ∫⁻ s, ∫⁻ x, {p : X × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, s) ∂μ ∂ν :=
        lintegral_lintegral_swap ((measurable_one.indicator hset).aemeasurable)
    _ = ∫⁻ s in Ioi (0 : ℝ), distrib μ f (ENNReal.ofReal s) := by simp_rw [hout]; rfl

/-- Two measurable functions with the same distribution function have the same integral. -/
theorem lintegral_eq_of_distrib_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite μ] [SFinite ν] {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (h : ∀ s, distrib μ f s = distrib ν g s) :
    ∫⁻ x, f x ∂μ = ∫⁻ y, g y ∂ν := by
  rw [lintegral_eq_lintegral_distrib hf, lintegral_eq_lintegral_distrib hg]
  simp_rw [h]

/-- `∫_{(0,∞)} f* = ∫ f dμ`. -/
theorem lintegral_rearr [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ioi (0 : ℝ), rearr μ f t = ∫⁻ x, f x ∂μ :=
  lintegral_eq_of_distrib_eq (measurable_rearr f) hf (distrib_rearr f)

end GM
