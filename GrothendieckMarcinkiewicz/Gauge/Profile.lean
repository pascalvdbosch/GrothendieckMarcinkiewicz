import GrothendieckMarcinkiewicz.Gauge.DivAnti

/-!
# The dyadic profile of a gauge

For a gauge `ψ` with `ψ(0+) = 0` and `ε > 0`, the step function `prof ψ ε` takes on each cell
`(ε/2^{k+1}, ε/2^k]` the slope of `ψ` over that cell, and vanishes outside `(0, ε]`. It is a
decreasing replacement for `ψ'` on `(0, ε]` with

* `∫₀^{ε/2^k} prof = ψ(ε/2^k)` (telescoping),
* `∫₀ᵗ prof ≤ 2 ψ(t)` for all `t > 0`,
* `∫₀^τ prof ≥ ψ(τ)/2` for `0 < τ ≤ ε`.

It is used for the necessity part of Theorem 5.5 (i) without symmetric functionals.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ} {ε : ℝ}

/-- The cells `(ε/2^{k+1}, ε/2^k]`. -/
noncomputable def cell (ε : ℝ) (k : ℕ) : Set ℝ := Ioc (ε / 2 ^ (k + 1)) (ε / 2 ^ k)

/-- The slope of `ψ` over the cell `k`. -/
noncomputable def cslope (ψ : ℝ → ℝ) (ε : ℝ) (k : ℕ) : ℝ :=
  (ψ (ε / 2 ^ k) - ψ (ε / 2 ^ (k + 1))) / (ε / 2 ^ (k + 1))

/-- The dyadic profile. -/
noncomputable def prof (ψ : ℝ → ℝ) (ε : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' k, (cell ε k).indicator (fun _ => ENNReal.ofReal (cslope ψ ε k)) x

theorem measurable_prof : Measurable (prof ψ ε) :=
  Measurable.tsum fun k => measurable_const.indicator measurableSet_Ioc

theorem cell_disjoint (hε : 0 < ε) {j k : ℕ} (h : j ≠ k) : Disjoint (cell ε j) (cell ε k) := by
  rw [Set.disjoint_left]
  rintro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  rcases lt_or_gt_of_ne h with h | h
  · have : ε / 2 ^ k ≤ ε / 2 ^ (j + 1) :=
      div_le_div_of_nonneg_left hε.le (by positivity) (pow_le_pow_right₀ one_le_two h)
    linarith
  · have : ε / 2 ^ j ≤ ε / 2 ^ (k + 1) :=
      div_le_div_of_nonneg_left hε.le (by positivity) (pow_le_pow_right₀ one_le_two h)
    linarith

theorem prof_of_mem_cell (hε : 0 < ε) {k : ℕ} {x : ℝ} (hx : x ∈ cell ε k) :
    prof ψ ε x = ENNReal.ofReal (cslope ψ ε k) := by
  unfold prof
  rw [tsum_eq_single k fun j hj => indicator_of_notMem
    (Set.disjoint_left.1 (cell_disjoint hε hj).symm hx) _, indicator_of_mem hx]

theorem prof_of_notMem (hε : 0 < ε) {x : ℝ} (hx : x ∉ Ioc 0 ε) : prof ψ ε x = 0 := by
  unfold prof
  refine tsum_eq_zero_iff.2 fun k => indicator_of_notMem (fun hk => hx ?_) _
  refine ⟨lt_trans (by positivity) hk.1, hk.2.trans (div_le_self hε.le (one_le_pow₀ one_le_two))⟩

theorem exists_cell (hε : 0 < ε) {x : ℝ} (hx : x ∈ Ioc 0 ε) : ∃ k, x ∈ cell ε k :=
  IsGauge.exists_block one_lt_two hx.1 hx.2

/-- Slopes increase towards `0` (concavity). -/
theorem cslope_mono (hψ : IsGauge ψ) (hε : 0 < ε) : Monotone (cslope ψ ε) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h1 : (0:ℝ) < ε / 2 ^ (k + 2) := by positivity
  have h12 : ε / 2 ^ (k + 2) < ε / 2 ^ (k + 1) :=
    div_lt_div_of_pos_left hε (by positivity) (pow_lt_pow_right₀ one_lt_two (by omega))
  have h23 : ε / 2 ^ (k + 1) < ε / 2 ^ k :=
    div_lt_div_of_pos_left hε (by positivity) (pow_lt_pow_right₀ one_lt_two (by omega))
  have h3 : (0:ℝ) < ε / 2 ^ k := by positivity
  have h := hψ.concave.slope_anti_adjacent (x := ε / 2 ^ (k + 2)) (y := ε / 2 ^ (k + 1))
    (z := ε / 2 ^ k) h1 h3 h12 h23
  have e1 : ε / 2 ^ k - ε / 2 ^ (k + 1) = ε / 2 ^ (k + 1) := by
    rw [pow_succ]; field_simp; ring
  have e2 : ε / 2 ^ (k + 1) - ε / 2 ^ (k + 2) = ε / 2 ^ (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]; field_simp; ring
  rw [e1, e2] at h
  unfold cslope
  rw [show k + 1 + 1 = k + 2 by ring]
  exact h

/-- The profile is nonincreasing on `(0, ∞)`. -/
theorem prof_anti (hψ : IsGauge ψ) (hε : 0 < ε) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    prof ψ ε y ≤ prof ψ ε x := by
  by_cases hy : y ∈ Ioc 0 ε
  · obtain ⟨k, hk⟩ := exists_cell hε hy
    obtain ⟨j, hj⟩ := exists_cell hε (⟨hx, hxy.trans hy.2⟩ : x ∈ Ioc 0 ε)
    rw [prof_of_mem_cell hε hk, prof_of_mem_cell hε hj]
    apply ENNReal.ofReal_le_ofReal
    apply cslope_mono hψ hε
    by_contra hjk
    push Not at hjk
    have : ε / 2 ^ k ≤ ε / 2 ^ (j + 1) :=
      div_le_div_of_nonneg_left hε.le (by positivity) (pow_le_pow_right₀ one_le_two hjk)
    linarith [hj.1, hk.2]
  · rw [prof_of_notMem hε hy]; exact bot_le

/-- `∫₀^{ε/2^k} prof = ψ(ε/2^k)`, by telescoping. -/
theorem lintegral_prof_dyadic (hψ : IsGauge ψ) (hε : 0 < ε)
    (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0)) (k : ℕ) :
    ∫⁻ x in Ioc 0 (ε / 2 ^ k), prof ψ ε x = ENNReal.ofReal (ψ (ε / 2 ^ k)) := by
  set D : ℕ → ℝ := fun j => ψ (ε / 2 ^ j) - ψ (ε / 2 ^ (j + 1))
  have hD0 : ∀ j, 0 ≤ D j := fun j => sub_nonneg.2 (hψ.mono (by positivity)
    (div_le_div_of_nonneg_left hε.le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))))
  -- each cell contributes `D j` if it lies in `(0, ε/2^k]`
  have hcell : ∀ j, ∫⁻ x in Ioc 0 (ε / 2 ^ k),
      (cell ε j).indicator (fun _ => ENNReal.ofReal (cslope ψ ε j)) x =
      if k ≤ j then ENNReal.ofReal (D j) else 0 := by
    intro j
    have hm : MeasurableSet (cell ε j) := measurableSet_Ioc
    rw [lintegral_indicator hm, setLIntegral_const, Measure.restrict_apply hm]
    split_ifs with hkj
    · have hsub : cell ε j ⊆ Ioc 0 (ε / 2 ^ k) := fun x hx =>
        ⟨lt_trans (by positivity) hx.1, hx.2.trans (div_le_div_of_nonneg_left hε.le
          (by positivity) (pow_le_pow_right₀ one_le_two hkj))⟩
      rw [inter_eq_left.2 hsub, cell, Real.volume_Ioc, ← ENNReal.ofReal_mul (by
        unfold cslope; exact div_nonneg (hD0 j) (by positivity))]
      congr 1
      have e : ε / 2 ^ j - ε / 2 ^ (j + 1) = ε / 2 ^ (j + 1) := by
        rw [pow_succ]; field_simp; ring
      rw [e, cslope, div_mul_cancel₀ _ (by positivity)]
    · have hdis : cell ε j ∩ Ioc 0 (ε / 2 ^ k) = ∅ := by
        ext x; simp only [cell, mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and,
          not_le]
        intro h1 _
        have : ε / 2 ^ k ≤ ε / 2 ^ (j + 1) :=
          div_le_div_of_nonneg_left hε.le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
        linarith [h1.1]
      rw [hdis, measure_empty, mul_zero]
  unfold prof
  rw [lintegral_tsum (μ := volume.restrict (Ioc 0 (ε / 2 ^ k)))
    (f := fun j x => (cell ε j).indicator (fun _ => ENNReal.ofReal (cslope ψ ε j)) x)
    fun j => (measurable_const.indicator measurableSet_Ioc).aemeasurable]
  simp_rw [hcell]
  -- telescope
  set g : ℕ → ℝ := fun j => if k ≤ j then D j else 0
  have hg0 : ∀ j, 0 ≤ g j := fun j => by simp only [g]; split_ifs; exacts [hD0 j, le_rfl]
  have hconv : (fun j => if k ≤ j then ENNReal.ofReal (D j) else 0) =
      fun j => ENNReal.ofReal (g j) := by
    ext j; simp only [g]; split_ifs <;> simp
  rw [hconv]
  have htel : ∀ n, ∑ j ∈ Finset.range n, g j =
      if k ≤ n then ψ (ε / 2 ^ k) - ψ (ε / 2 ^ n) else 0 := by
    intro n
    induction n with
    | zero => by_cases hk : k = 0 <;> simp [hk]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hkn : k ≤ n
      · rw [if_pos hkn, if_pos (by omega)]
        simp only [g, if_pos hkn, D]; ring
      · by_cases hkn' : k = n + 1
        · subst hkn'; simp [g]
        · rw [if_neg hkn, if_neg (by omega)]; simp [g, hkn]
  have hlim : Tendsto (fun n : ℕ => ψ (ε / 2 ^ n)) atTop (𝓝 0) := by
    refine h0.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
      (show (0:ℝ) < ε / 2 ^ n from div_pos hε (by positivity))⟩)
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop ε
  have hsum : HasSum g (ψ (ε / 2 ^ k)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hg0]
    have hev : (fun n => ∑ j ∈ Finset.range n, g j) =ᶠ[atTop]
        fun n => ψ (ε / 2 ^ k) - ψ (ε / 2 ^ n) := by
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [htel, if_pos hn]
    rw [tendsto_congr' hev]
    simpa using tendsto_const_nhds.sub hlim
  rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hsum.summable, hsum.tsum_eq]

section bounds

variable (hψ : IsGauge ψ) (hε : 0 < ε) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0))
include hψ hε h0

theorem lintegral_prof_Ioi :
    ∫⁻ x in Ioi 0, prof ψ ε x = ENNReal.ofReal (ψ ε) := by
  rw [← Ioc_union_Ioi_eq_Ioi hε.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun x hx =>
      prof_of_notMem hε fun h => absurd h.2 (not_le.2 hx)]
  simpa using lintegral_prof_dyadic hψ hε h0 0

/-- `∫₀ᵗ prof ≤ 2 ψ(t)`. -/
theorem lintegral_prof_le {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in Ioc 0 t, prof ψ ε x ≤ ENNReal.ofReal (2 * ψ t) := by
  have h2 : ψ (2 * t) ≤ 2 * ψ t := hψ.two_mul_le ht
  rcases le_or_gt ε t with hεt | hεt
  · calc ∫⁻ x in Ioc 0 t, prof ψ ε x ≤ ∫⁻ x in Ioi 0, prof ψ ε x :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = ENNReal.ofReal (ψ ε) := lintegral_prof_Ioi hψ hε h0
      _ ≤ ENNReal.ofReal (2 * ψ t) := ENNReal.ofReal_le_ofReal (by
          linarith [hψ.mono hε hεt, hψ.pos ht])
  · obtain ⟨k, hk1, hk2⟩ := IsGauge.exists_block one_lt_two ht hεt.le
    calc ∫⁻ x in Ioc 0 t, prof ψ ε x ≤ ∫⁻ x in Ioc 0 (ε / 2 ^ k), prof ψ ε x :=
          lintegral_mono_set (Ioc_subset_Ioc le_rfl hk2)
      _ = ENNReal.ofReal (ψ (ε / 2 ^ k)) := lintegral_prof_dyadic hψ hε h0 k
      _ ≤ ENNReal.ofReal (2 * ψ t) := by
          apply ENNReal.ofReal_le_ofReal
          have hle : ε / 2 ^ k ≤ 2 * t := by
            rw [pow_succ, ← div_div] at hk1; linarith
          exact (hψ.mono (by positivity) hle).trans h2

/-- `∫₀^τ prof ≥ ψ(τ)/2` for `0 < τ ≤ ε`. -/
theorem le_lintegral_prof {τ : ℝ} (hτ : 0 < τ) (hτε : τ ≤ ε) :
    ENNReal.ofReal (ψ τ / 2) ≤ ∫⁻ x in Ioc 0 τ, prof ψ ε x := by
  obtain ⟨k, hk1, hk2⟩ := IsGauge.exists_block one_lt_two hτ hτε
  have hhalf : τ / 2 ≤ ε / 2 ^ (k + 1) := by
    rw [pow_succ, ← div_div]; linarith
  calc ENNReal.ofReal (ψ τ / 2) ≤ ENNReal.ofReal (ψ (ε / 2 ^ (k + 1))) := by
        apply ENNReal.ofReal_le_ofReal
        exact (hψ.half_le hτ).trans (hψ.mono (by positivity) hhalf)
    _ = ∫⁻ x in Ioc 0 (ε / 2 ^ (k + 1)), prof ψ ε x := (lintegral_prof_dyadic hψ hε h0 _).symm
    _ ≤ ∫⁻ x in Ioc 0 τ, prof ψ ε x := lintegral_mono_set (Ioc_subset_Ioc le_rfl hk1.le)

end bounds

end GM
