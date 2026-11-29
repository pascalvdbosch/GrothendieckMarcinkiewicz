import GrothendieckMarcinkiewicz.Gauge.Basic

/-!
# Lemma 3.30, necessity

**Thesis, Lemma 3.30.** Condition (20) implies `1/φ = ψ(t)/t ∈ M_ψ`; the condition is necessary if
and only if `γ = ∞`.

* Sufficiency is `IsGauge.thesis_lemma_3_30` (`∫₀ᵗ ψ(u)/u du ≤ C ψ(t)`).
* Necessity for `γ = ∞` (`thesis_lemma_3_30_necessity`): if `∫₀ᵗ ψ(u)/u du ≤ C ψ(t)` for all `t`,
  then `ψ(t) log s ≤ ∫_t^{st} ψ(u)/u du ≤ C ψ(st)`, so (20) holds for `log s > C`.
* For finite `γ` the condition is not necessary (`thesis_lemma_3_30_finite`): with the convention
  that a gauge on `(0, 1)` is extended constantly, `ψ(t) = min(√t, 1)` fails (20), while
  `∫₀ᵗ ψ(u)/u du = 2ψ(t)` for `t ≤ 1`, so `ψ(t)/t ∈ M_ψ(0, 1)`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ}

/-- **Thesis, Lemma 3.30, necessity** (`γ = ∞`). -/
theorem thesis_lemma_3_30_necessity (hψ : IsGauge ψ) {C : ℝ}
    (hC : ∀ t > 0, ∫⁻ u in Ioc 0 t, ENNReal.ofReal (ψ u / u) ≤ ENNReal.ofReal (C * ψ t)) :
    ∃ s > 1, LowerGap ψ s := by
  set C' := max C 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := by linarith
  set s := Real.exp (C' + 1)
  have hs : 1 < s := by
    have := Real.add_one_lt_exp (show C' + 1 ≠ 0 by linarith); linarith
  refine ⟨s, hs, (C' + 1) / C', by rw [gt_iff_lt, one_lt_div hC'0]; linarith, fun t ht => ?_⟩
  have hst : t < s * t := by nlinarith
  have hst0 : 0 < s * t := by positivity
  -- `ψ(t) log s ≤ ∫_t^{st} ψ(u)/u du`
  have hint : IntegrableOn (fun u => ψ t / u) (Ioc t (s * t)) :=
    (ContinuousOn.integrableOn_Icc (continuousOn_const.div continuousOn_id fun u hu =>
      (ht.trans_le hu.1).ne')).mono_set Ioc_subset_Icc_self
  have hval : ∫ u in Ioc t (s * t), ψ t / u = ψ t * (C' + 1) := by
    rw [← intervalIntegral.integral_of_le hst.le]
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht hst0,
      mul_div_assoc, div_self ht.ne', mul_one, Real.log_exp]
  have h1 : ENNReal.ofReal (ψ t * (C' + 1)) ≤ ∫⁻ u in Ioc t (s * t), ENNReal.ofReal (ψ u / u) := by
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        div_nonneg (hψ.pos ht).le (ht.trans hu.1).le)]
    refine setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right (hψ.monotoneOn ht (ht.trans hu.1) hu.1.le)
      (ht.trans hu.1).le
  have h2 : ∫⁻ u in Ioc t (s * t), ENNReal.ofReal (ψ u / u) ≤
      ∫⁻ u in Ioc 0 (s * t), ENNReal.ofReal (ψ u / u) :=
    lintegral_mono_set (Ioc_subset_Ioc_left ht.le)
  have h3 := (h1.trans h2).trans (hC (s * t) hst0)
  rw [ENNReal.ofReal_le_ofReal_iff'] at h3
  have hψt := hψ.pos ht
  have hψst := hψ.pos hst0
  rcases h3 with h3 | h3
  · have h4 : C * ψ (s * t) ≤ C' * ψ (s * t) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hψst.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hC'0]
    nlinarith
  · nlinarith

/-- The gauge `min(√t, 1)` (the constant extension of `√t` from `(0, 1)`). -/
noncomputable def sqrtGauge (t : ℝ) : ℝ := min (Real.sqrt t) 1

theorem isGauge_sqrtGauge : IsGauge sqrtGauge where
  pos t ht := lt_min (Real.sqrt_pos.2 ht) one_pos
  concave := (Real.strictConcaveOn_sqrt.concaveOn.subset Ioi_subset_Ici_self (convex_Ioi 0)).inf
    (concaveOn_const 1 (convex_Ioi 0))

/-- **Thesis, Lemma 3.30**: for finite `γ` the condition (20) is not necessary. -/
theorem thesis_lemma_3_30_finite :
    IsGauge sqrtGauge ∧ (¬ ∃ s > 1, LowerGap sqrtGauge s) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ u in Ioc 0 t, ENNReal.ofReal (sqrtGauge u / u) =
        ENNReal.ofReal (2 * sqrtGauge t) := by
  refine ⟨isGauge_sqrtGauge, ?_, fun t ht => ?_⟩
  · rintro ⟨s, hs, α, hα, h⟩
    have h1 := h 1 one_pos
    simp only [sqrtGauge, Real.sqrt_one, min_self, mul_one] at h1
    have : min (Real.sqrt s) 1 = 1 := min_eq_right (by
      rw [Real.one_le_sqrt]; exact hs.le)
    rw [this] at h1
    linarith
  · have hsq : ∀ u ∈ Ioc 0 t, sqrtGauge u / u = u ^ (-(1 / 2 : ℝ)) := fun u hu => by
      have hu1 : u ≤ 1 := hu.2.trans ht.2
      simp only [sqrtGauge, min_eq_left (Real.sqrt_le_one.2 hu1)]
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hu.1.le]
      have h2 : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
        rw [← Real.rpow_add hu.1]; norm_num
      have hp : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu.1 _
      rw [div_eq_iff hu.1.ne']
      field_simp
      linarith
    rw [setLIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [hsq u hu]]
    have hint : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioc 0 t) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
        (r := -(1 / 2 : ℝ)) (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).1 this
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => Real.rpow_nonneg hu.1.le _)]
    congr 1
    rw [← intervalIntegral.integral_of_le ht.1.le, integral_rpow (Or.inl (by norm_num))]
    simp only [sqrtGauge, min_eq_left (Real.sqrt_le_one.2 ht.2)]
    rw [Real.sqrt_eq_rpow, Real.zero_rpow (by norm_num)]
    norm_num
    ring

end GM
