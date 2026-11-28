import GrothendieckMarcinkiewicz.Gauge.DivAnti

/-!
# The pointwise tolerance criterion

`research/tolerance-scales.md`, §"A pointwise criterion". Let `Φ` be a gauge (used on `(0, 1]`),
`ψ(t) = Φ(t)/t`, and let `F(t) = ∑_{k ≥ 0} bₖ min(t, 2⁻ᵏ)` be its dyadic interpolating polygon:
`σₖ = 2ψ(2⁻ᵏ) - ψ(2⁻ᵏ⁻¹)` is the chord slope on `[2⁻ᵏ⁻¹, 2⁻ᵏ]`, `b₀ = σ₀`, `bₖ = σₖ - σₖ₋₁`.
Let `g` be a nondecreasing scale with `0 < g ≤ 1`. Assume

* the pointwise comparison (S): `ψ(s) ≤ K ψ(g(s))` for `0 < s ≤ 1`, and
* a lower power estimate: `Φ(v) ≥ c (v/s)^α Φ(s)` for `0 < s ≤ v ≤ 1`.

Then for `0 < t ≤ 1` (inequality (4) of the note, `tolerance_sum`)

  `∑ₖ bₖ min(t, g(2⁻ᵏ)) ≤ (2 + 3K + 2K/(cα)) Φ(t)`.

The proof is the note's: the indices with `g(2⁻ᵏ) > t` contribute at most `t σ ≤ K Φ(t)`; for
the others `bₖ ≤ 2(ψₖ - ψₖ₋₁)`, and Abel summation turns the sum into
`∑ ψₖ (gₖ - gₖ₊₁)` plus a boundary term, bounded by `K ∫ ψ ≤ K Φ/(cα)`.
-/

open Filter Finset MeasureTheory

namespace GM

variable {Φ : ℝ → ℝ}

/-- The dyadic points `2⁻ᵏ`. -/
noncomputable def dpt (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

/-- `ψ(2⁻ᵏ)`. -/
noncomputable def dps (Φ : ℝ → ℝ) (k : ℕ) : ℝ := Φ (dpt k) / dpt k

/-- The chord slope on `[2⁻ᵏ⁻¹, 2⁻ᵏ]`. -/
noncomputable def dsig (Φ : ℝ → ℝ) (k : ℕ) : ℝ := 2 * dps Φ k - dps Φ (k + 1)

/-- `σₖ₋₁`, with `σ₋₁ = 0`. -/
noncomputable def dsigPrev (Φ : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => dsig Φ k

/-- The coefficients `bₖ = σₖ - σₖ₋₁` of the dyadic polygon. -/
noncomputable def dcoef (Φ : ℝ → ℝ) (k : ℕ) : ℝ := dsig Φ k - dsigPrev Φ k

theorem dpt_pos (k : ℕ) : 0 < dpt k := by unfold dpt; positivity

theorem dpt_le_one (k : ℕ) : dpt k ≤ 1 := by
  unfold dpt; exact pow_le_one₀ (by norm_num) (by norm_num)

theorem dpt_succ (k : ℕ) : dpt (k + 1) = dpt k / 2 := by
  unfold dpt; rw [pow_succ]; ring

theorem dpt_anti : Antitone dpt := fun _ _ h =>
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dsig_eq_slope (k : ℕ) :
    dsig Φ k = (Φ (dpt k) - Φ (dpt (k + 1))) / (dpt k - dpt (k + 1)) := by
  have h := dpt_pos k
  unfold dsig dps
  rw [dpt_succ]
  field_simp
  ring

section

variable (hΦ : IsGauge Φ)
include hΦ

theorem dps_mono (k : ℕ) : dps Φ k ≤ dps Φ (k + 1) :=
  hΦ.div_anti (dpt_pos _) (dpt_anti (Nat.le_succ k))

theorem dsig_le_dps (k : ℕ) : dsig Φ k ≤ dps Φ k := by
  have := dps_mono hΦ k; unfold dsig; linarith

theorem dcoef_nonneg (k : ℕ) : 0 ≤ dcoef Φ k := by
  cases k with
  | zero =>
    unfold dcoef dsigPrev
    rw [dsig_eq_slope, sub_zero]
    refine div_nonneg (sub_nonneg.2 (hΦ.mono (dpt_pos _) (dpt_anti (Nat.le_succ 0))))
      (sub_nonneg.2 (dpt_anti (Nat.le_succ 0)))
  | succ k =>
    unfold dcoef
    rw [show dsigPrev Φ (k + 1) = dsig Φ k from rfl, sub_nonneg, dsig_eq_slope, dsig_eq_slope]
    have h1 : dpt (k + 1 + 1) < dpt (k + 1) := by rw [dpt_succ (k + 1)]; linarith [dpt_pos (k + 1)]
    have h2 : dpt (k + 1) < dpt k := by rw [dpt_succ k]; linarith [dpt_pos k]
    exact hΦ.concave.slope_anti_adjacent (show (0:ℝ) < dpt (k + 1 + 1) from dpt_pos _)
      (show (0:ℝ) < dpt k from dpt_pos _) h1 h2

theorem dcoef_le (k : ℕ) : dcoef Φ (k + 1) ≤ 2 * (dps Φ (k + 1) - dps Φ k) := by
  have := dps_mono hΦ (k + 1)
  unfold dcoef dsigPrev dsig; linarith

omit hΦ in
omit hΦ in
theorem sum_dcoef (m : ℕ) : ∑ k ∈ range (m + 1), dcoef Φ k = dsig Φ m := by
  induction m with
  | zero => simp [dcoef, dsigPrev]
  | succ m ih => rw [sum_range_succ, ih]; unfold dcoef dsigPrev; ring

theorem dcoef_zero_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : dcoef Φ 0 * t ≤ 2 * Φ t := by
  have h1 : dcoef Φ 0 ≤ 2 * Φ 1 := by
    have hd1 : 0 ≤ dps Φ 1 := (div_pos (hΦ.pos (dpt_pos 1)) (dpt_pos 1)).le
    have hd0 : dps Φ 0 = Φ 1 := by simp [dps, dpt]
    show dsig Φ 0 - 0 ≤ _
    unfold dsig; rw [hd0]; linarith
  have h2 : t * Φ 1 ≤ Φ t := by
    have := hΦ.div_anti ht0 ht1
    rw [div_one, le_div_iff₀ ht0] at this; linarith
  nlinarith [dcoef_nonneg hΦ 0]

end

/-- Abel summation, as an inequality. -/
theorem abel_le (p g : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hg : ∀ k, 0 ≤ g k) {a N : ℕ}
    (ha : 1 ≤ a) (haN : a ≤ N) :
    ∑ k ∈ Ico a N, (p k - p (k - 1)) * g k ≤
      ∑ k ∈ Ico a N, p k * (g k - g (k + 1)) + p (N - 1) * g N := by
  induction N, haN using Nat.le_induction with
  | base =>
    rw [Ico_self, sum_empty, sum_empty, zero_add]
    exact mul_nonneg (hp _) (hg _)
  | succ N hN ih =>
    rw [sum_Ico_succ_top hN, sum_Ico_succ_top hN, Nat.add_sub_cancel]
    have : N - 1 + 1 = N := by omega
    nlinarith [ih]

theorem psi_intervalIntegrable (hΦ : IsGauge Φ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun τ => Φ τ / τ) volume u v := by
  refine AntitoneOn.intervalIntegrable fun a ha b hb hab => ?_
  exact hΦ.div_anti ((lt_inf_iff.2 ⟨hu, hv⟩).trans_le ha.1) hab

/-- A left Riemann sum of the decreasing function `ψ` along a decreasing sequence. -/
theorem riemann_le (hΦ : IsGauge Φ) {y : ℕ → ℝ} (hy0 : ∀ k, 0 < y k) (hya : Antitone y)
    {a N : ℕ} (haN : a ≤ N) :
    ∑ k ∈ Ico a N, Φ (y k) / y k * (y k - y (k + 1)) ≤ ∫ τ in y N..y a, Φ τ / τ := by
  induction N, haN using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, intervalIntegral.integral_same]
  | succ N hN ih =>
    rw [sum_Ico_succ_top hN, ← intervalIntegral.integral_add_adjacent_intervals
      (psi_intervalIntegrable hΦ (hy0 _) (hy0 N)) (psi_intervalIntegrable hΦ (hy0 N) (hy0 a))]
    have hle : y (N + 1) ≤ y N := hya (Nat.le_succ N)
    have hstep : Φ (y N) / y N * (y N - y (N + 1)) ≤ ∫ τ in y (N + 1)..y N, Φ τ / τ := by
      have := intervalIntegral.integral_mono_on hle intervalIntegrable_const
        (psi_intervalIntegrable hΦ (hy0 _) (hy0 N))
        (fun τ hτ => hΦ.div_anti ((hy0 _).trans_le hτ.1) hτ.2 :
          ∀ τ ∈ Set.Icc (y (N + 1)) (y N), Φ (y N) / y N ≤ Φ τ / τ)
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    linarith

section

variable (hΦ : IsGauge Φ) {g : ℝ → ℝ} (hg0 : ∀ s, 0 < s → 0 < g s) (hg1 : ∀ s, g s ≤ 1)
  (hgm : Monotone g) {K c α : ℝ} (hK : 0 ≤ K)
  (hS : ∀ s, 0 < s → s ≤ 1 → Φ s / s ≤ K * (Φ (g s) / g s))
  (hc : 0 < c) (hα : 0 < α)
  (hpow : ∀ s v, 0 < s → s ≤ v → v ≤ 1 → c * (v / s) ^ α * Φ s ≤ Φ v)

include hΦ hc hα hpow in
/-- `∫ᵤˣ ψ ≤ Φ(x)/(cα)` under the lower power estimate. -/
theorem integral_psi_le {u x : ℝ} (hu : 0 < u) (hux : u ≤ x) (hx : x ≤ 1) :
    ∫ τ in u..x, Φ τ / τ ≤ Φ x / (c * α) := by
  have hx0 : 0 < x := hu.trans_le hux
  have hΦx := (hΦ.pos hx0).le
  have hint2 : IntervalIntegrable (fun τ => c⁻¹ * Φ x * x ^ (-α) * τ ^ (α - 1)) volume u x := by
    refine (continuousOn_const.mul (continuousOn_id.rpow_const fun τ hτ => Or.inl ?_)
      ).intervalIntegrable
    rw [Set.uIcc_of_le hux] at hτ; exact (hu.trans_le hτ.1).ne'
  have hX : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hU : 0 ≤ u ^ α := (Real.rpow_pos_of_pos hu α).le
  calc ∫ τ in u..x, Φ τ / τ ≤ ∫ τ in u..x, c⁻¹ * Φ x * x ^ (-α) * τ ^ (α - 1) := by
        refine intervalIntegral.integral_mono_on hux (psi_intervalIntegrable hΦ hu hx0) hint2
          fun τ hτ => ?_
        have hτ0 : 0 < τ := hu.trans_le hτ.1
        have h := hpow τ x hτ0 hτ.2 hx
        rw [Real.div_rpow hx0.le hτ0.le] at h
        have hT : 0 < τ ^ α := Real.rpow_pos_of_pos hτ0 α
        rw [Real.rpow_neg hx0.le, Real.rpow_sub_one hτ0.ne']
        rw [show c⁻¹ * Φ x * (x ^ α)⁻¹ * (τ ^ α / τ) = (c⁻¹ * Φ x * (x ^ α)⁻¹ * τ ^ α) / τ by
          ring]
        apply div_le_div_of_nonneg_right _ hτ0.le
        rw [show c⁻¹ * Φ x * (x ^ α)⁻¹ * τ ^ α = Φ x / (c * (x ^ α / τ ^ α)) by
          field_simp]
        rw [le_div_iff₀ (by positivity)]
        linarith [h]
    _ = c⁻¹ * Φ x * x ^ (-α) * ((x ^ α - u ^ α) / α) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          sub_add_cancel]
    _ = Φ x / (c * α) * ((x ^ α - u ^ α) / x ^ α) := by
        rw [Real.rpow_neg hx0.le]; field_simp
    _ ≤ Φ x / (c * α) * 1 := by
        gcongr
        exact div_le_one_of_le₀ (by linarith) hX.le
    _ = Φ x / (c * α) := mul_one _

include hΦ hg0 hg1 hgm hK hS hc hα hpow in
/-- The part of the sum where `g(2⁻ᵏ) ≤ t`, for indices `k ≥ a ≥ 1`. -/
theorem tolerance_sum_high {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {a N : ℕ} (ha : 1 ≤ a)
    (haN : a ≤ N) (hhigh : ∀ k, a ≤ k → k < N → g (dpt k) ≤ t) :
    ∑ k ∈ Ico a N, dcoef Φ k * min t (g (dpt k)) ≤ (2 * K + 2 * K / (c * α)) * Φ t := by
  set gk : ℕ → ℝ := fun k => g (dpt k)
  have hgk_anti : Antitone gk := fun i j h => hgm (dpt_anti h)
  have hgk0 : ∀ k, 0 < gk k := fun k => hg0 _ (dpt_pos k)
  have hΦt := (hΦ.pos ht0).le
  have hdps0 : ∀ k, 0 ≤ dps Φ k := fun k => (div_pos (hΦ.pos (dpt_pos k)) (dpt_pos k)).le
  rcases haN.eq_or_lt with rfl | haN'
  · rw [Ico_self, sum_empty]; positivity
  have hgN : gk N ≤ t := (hgk_anti (Nat.sub_le N 1)).trans (hhigh (N - 1) (by omega) (by omega))
  have hga : gk a ≤ t := hhigh a le_rfl haN'
  have hterm : ∀ k ∈ Ico a N, dcoef Φ k * min t (gk k) ≤
      2 * ((dps Φ k - dps Φ (k - 1)) * gk k) := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := (mem_Ico.1 hk).1; omega⟩
    rw [Nat.add_sub_cancel]
    calc dcoef Φ (k' + 1) * min t (gk (k' + 1)) ≤ dcoef Φ (k' + 1) * gk (k' + 1) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (dcoef_nonneg hΦ _)
      _ ≤ 2 * (dps Φ (k' + 1) - dps Φ k') * gk (k' + 1) :=
          mul_le_mul_of_nonneg_right (dcoef_le hΦ k') (hgk0 _).le
      _ = _ := by ring
  have habel := abel_le (dps Φ) gk hdps0 (fun k => (hgk0 k).le) ha haN
  have hriem := riemann_le hΦ hgk0 hgk_anti haN
  have hint := integral_psi_le hΦ hc hα hpow (hgk0 N) (hgk_anti haN) (hg1 (dpt a))
  have h1 : ∑ k ∈ Ico a N, dcoef Φ k * min t (gk k) ≤
      2 * ∑ k ∈ Ico a N, (dps Φ k - dps Φ (k - 1)) * gk k := by
    rw [mul_sum]; exact sum_le_sum hterm
  have h2 : ∑ k ∈ Ico a N, dps Φ k * (gk k - gk (k + 1)) ≤ K * (Φ t / (c * α)) := by
    calc _ ≤ ∑ k ∈ Ico a N, K * (Φ (gk k) / gk k * (gk k - gk (k + 1))) :=
          sum_le_sum fun k _ => by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hS _ (dpt_pos k) (dpt_le_one k))
              (sub_nonneg.2 (hgk_anti (Nat.le_succ k)))
      _ = K * ∑ k ∈ Ico a N, Φ (gk k) / gk k * (gk k - gk (k + 1)) := (mul_sum _ _ _).symm
      _ ≤ K * ∫ τ in gk N..gk a, Φ τ / τ := mul_le_mul_of_nonneg_left hriem hK
      _ ≤ K * (Φ (gk a) / (c * α)) := mul_le_mul_of_nonneg_left hint hK
      _ ≤ K * (Φ t / (c * α)) := by
          gcongr; exact hΦ.mono (hgk0 a) hga
  have h3 : dps Φ (N - 1) * gk N ≤ K * Φ t := by
    have e : N - 1 + 1 = N := by omega
    have hm := dps_mono hΦ (N - 1)
    rw [e] at hm
    calc dps Φ (N - 1) * gk N ≤ dps Φ N * gk N := mul_le_mul_of_nonneg_right hm (hgk0 N).le
      _ ≤ K * (Φ (gk N) / gk N) * gk N :=
          mul_le_mul_of_nonneg_right (hS _ (dpt_pos N) (dpt_le_one N)) (hgk0 N).le
      _ = K * Φ (gk N) := by field_simp [(hgk0 N).ne']
      _ ≤ K * Φ t := mul_le_mul_of_nonneg_left (hΦ.mono (hgk0 N) hgN) hK
  calc _ ≤ 2 * ∑ k ∈ Ico a N, (dps Φ k - dps Φ (k - 1)) * gk k := h1
    _ ≤ 2 * (∑ k ∈ Ico a N, dps Φ k * (gk k - gk (k + 1)) + dps Φ (N - 1) * gk N) := by
        gcongr
    _ ≤ 2 * (K * (Φ t / (c * α)) + K * Φ t) := by gcongr
    _ = (2 * K + 2 * K / (c * α)) * Φ t := by ring

include hΦ hg0 hg1 hgm hK hS hc hα hpow in
/-- **`tolerance-scales.md`, inequality (4) under (S)**, for partial sums. -/
theorem tolerance_sum_range {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (N : ℕ) :
    ∑ k ∈ range N, dcoef Φ k * min t (g (dpt k)) ≤ (2 + 3 * K + 2 * K / (c * α)) * Φ t := by
  set gk : ℕ → ℝ := fun k => g (dpt k)
  have hgk_anti : Antitone gk := fun i j h => hgm (dpt_anti h)
  have hΦt := (hΦ.pos ht0).le
  have hcα : 0 ≤ 2 * K / (c * α) := by positivity
  classical
  set m : ℕ := if h : ∃ k, gk k ≤ t then min N (Nat.find h) else N
  have hmN : m ≤ N := by simp only [m]; split_ifs <;> omega
  have hlow : ∀ k < m, t < gk k := by
    intro k hk
    simp only [m] at hk
    split_ifs at hk with h
    · exact not_le.1 (Nat.find_min h (lt_min_iff.1 hk).2)
    · push Not at h; exact h k
  have hhigh : ∀ k, m ≤ k → k < N → gk k ≤ t := by
    intro k hmk hkN
    simp only [m] at hmk
    split_ifs at hmk with h
    · have hf : Nat.find h ≤ k := by
        by_contra hc'
        push Not at hc'
        have : k < min N (Nat.find h) := lt_min hkN hc'
        omega
      exact (hgk_anti hf).trans (Nat.find_spec h)
    · omega
  rw [← sum_range_add_sum_Ico _ hmN]
  -- indices `< m`
  have hA : ∑ k ∈ range m, dcoef Φ k * min t (gk k) ≤ K * Φ t := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [hm0, sum_range_zero]; positivity
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hm']
    have hsum : ∑ k ∈ range (m' + 1), dcoef Φ k * min t (gk k) = t * dsig Φ m' := by
      rw [← sum_dcoef m', mul_sum]
      exact sum_congr rfl fun k hk => by
        rw [min_eq_left (hlow k (by have := mem_range.1 hk; omega)).le, mul_comm]
    rw [hsum]
    have h1 := dsig_le_dps hΦ m'
    have h2 := hS _ (dpt_pos m') (dpt_le_one m')
    have h3 : Φ (gk m') / gk m' ≤ Φ t / t := hΦ.div_anti ht0 (hlow m' (by omega)).le
    calc t * dsig Φ m' ≤ t * (K * (Φ t / t)) := by
          gcongr; exact h1.trans (h2.trans (by gcongr))
      _ = K * Φ t := by field_simp
  -- indices `≥ m`
  have hB : ∑ k ∈ Ico m N, dcoef Φ k * min t (gk k) ≤
      (2 + 2 * K + 2 * K / (c * α)) * Φ t := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rcases Nat.eq_zero_or_pos N with hN | hN
      · rw [hm0, hN, Ico_self, sum_empty]; positivity
      rw [hm0, sum_eq_sum_Ico_succ_bot hN]
      have h0 : dcoef Φ 0 * min t (gk 0) ≤ 2 * Φ t :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (dcoef_nonneg hΦ 0)).trans
          (dcoef_zero_le hΦ ht0 ht1)
      have hrest := tolerance_sum_high hΦ hg0 hg1 hgm hK hS hc hα hpow ht0 ht1 le_rfl hN
        fun k hk hkN => hhigh k (by omega) hkN
      linarith
    · have := tolerance_sum_high hΦ hg0 hg1 hgm hK hS hc hα hpow ht0 ht1 hm0 hmN hhigh
      linarith
  linarith

include hΦ hg0 hg1 hgm hK hS hc hα hpow in
/-- **`tolerance-scales.md`, inequality (4) under (S)**: the pointwise criterion
`ψ(s) ≤ K ψ(g(s))` with a lower power estimate bounds the tolerance sum by a multiple of
`Φ(t)`, with constant `2 + 3K + 2K/(cα)`. -/
theorem tolerance_sum {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∑' k, dcoef Φ k * min t (g (dpt k)) ≤ (2 + 3 * K + 2 * K / (c * α)) * Φ t :=
  Real.tsum_le_of_sum_range_le (fun k => mul_nonneg (dcoef_nonneg hΦ k)
    (le_min ht0.le (hg0 _ (dpt_pos k)).le))
    (tolerance_sum_range hΦ hg0 hg1 hgm hK hS hc hα hpow ht0 ht1)

end

end GM
