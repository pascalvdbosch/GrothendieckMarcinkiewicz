import GrothendieckMarcinkiewicz.Gauge.Basic

/-!
# `ψ(t)/t` is nonincreasing

For a gauge `ψ`, `t ↦ ψ(t)/t` is nonincreasing on `(0, ∞)`; consequently `ψ(2t) ≤ 2ψ(t)` and
`ψ(t)/2 ≤ ψ(t/2)`.
-/

namespace GM

variable {ψ : ℝ → ℝ}

/-- `ψ(t)/t` is nonincreasing for a gauge. -/
theorem IsGauge.div_anti (hψ : IsGauge ψ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ψ t / t ≤ ψ s / s := by
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have ht : 0 < t := hs.trans hst
  rw [div_le_div_iff₀ ht hs]
  -- `ψ(s)(t - ε) ≥ (s - ε) ψ(t)` for `ε ∈ (0, s)`, by concavity between `ε` and `t`
  have key : ∀ ε, 0 < ε → ε < s → (s - ε) * ψ t ≤ ψ s * (t - ε) := by
    intro ε hε hεs
    have hte : 0 < t - ε := by linarith
    have h := hψ.concave.2 (show (0:ℝ) < ε from hε) (show (0:ℝ) < t from ht)
      (show (0:ℝ) ≤ (t - s) / (t - ε) from div_nonneg (by linarith) hte.le)
      (show (0:ℝ) ≤ (s - ε) / (t - ε) from div_nonneg (by linarith) hte.le)
      (show (t - s) / (t - ε) + (s - ε) / (t - ε) = 1 by field_simp; ring)
    have hpt : (t - s) / (t - ε) * ε + (s - ε) / (t - ε) * t = s := by field_simp; ring
    simp only [smul_eq_mul] at h
    rw [hpt] at h
    have h1 : 0 ≤ (t - s) / (t - ε) * ψ ε :=
      mul_nonneg (div_nonneg (by linarith) hte.le) (hψ.pos hε).le
    have h2 : (s - ε) / (t - ε) * ψ t ≤ ψ s := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hte] at h2
    linarith
  by_contra hcon
  push Not at hcon
  set D := s * ψ t - ψ s * t with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hψt := hψ.pos ht
  set ε := min (s / 2) (D / (2 * ψ t))
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεs : ε < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h := key ε hε hεs
  have hεD : ε * ψ t ≤ D / 2 := by
    have := min_le_right (s / 2) (D / (2 * ψ t))
    calc ε * ψ t ≤ D / (2 * ψ t) * ψ t := mul_le_mul_of_nonneg_right this hψt.le
      _ = D / 2 := by field_simp
  nlinarith [hψ.pos hs]


theorem IsGauge.two_mul_le (hψ : IsGauge ψ) {t : ℝ} (ht : 0 < t) : ψ (2 * t) ≤ 2 * ψ t := by
  have h := hψ.div_anti ht (by linarith : t ≤ 2 * t)
  rw [div_le_div_iff₀ (by positivity) ht] at h
  nlinarith

theorem IsGauge.half_le (hψ : IsGauge ψ) {t : ℝ} (ht : 0 < t) : ψ t / 2 ≤ ψ (t / 2) := by
  have h := hψ.two_mul_le (half_pos ht)
  rw [mul_div_cancel₀ t two_ne_zero] at h
  linarith

end GM
