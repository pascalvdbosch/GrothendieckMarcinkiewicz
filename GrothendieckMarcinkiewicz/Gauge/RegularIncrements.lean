import GrothendieckMarcinkiewicz.Gauge.ToleranceScale

/-!
# Regular increments and power-comparable gauges

`research/tolerance-scales.md`, §"Regular increments on a Lipschitz scale" and the
power-comparable corollary. Write `E(u) = e^{-u}`, so that `F(u) = log ψ(E(u))`. Condition (G):
for a nondecreasing `w ≥ 1` and `u ≥ u₀`,

* (upper) `ψ(E(u + w(u))) ≤ e^b ψ(E(u))`,
* (lower) for every `K` some `A ≥ 0` has `e^K ψ(E(u)) ≤ ψ(E(u + A w(u)))`.

Results:

* `iterate_upper`: `ψ(E(u + k w(u))) ≤ e^{kb} ψ(E(u))`.
* `lowerPower_of_upper`: the upper half with `w → ∞` gives a lower power estimate
  `Φ(v) ≥ c (v/s)^α Φ(s)` for every `α < 1` (property 3 of the note).
* `lowerPower_of_sq`: `ψ(u²) ≤ c₂ψ(u)` is the upper half with `w(u) = u`, so it gives a lower
  power estimate for every `α < 1`; hence `tolerance_sum_of_sq` needs no extra hypothesis
  (this completes the power-comparable corollary).
* `rho_le_of_lower`: the ratio bound (5), `ρ_C(E(T)) ≤ exp(A w(T) + A')`.
* `toleranceS_of_G`: (S) for `g_C` from (G).
* `polygon_sum_le`: `∑ₖ bₖ min(t, 2⁻ᵏ) ≤ 3 Φ(t)`.
* **`tolerance_sum_of_G`**: under (G), for every `C ≥ 1` the tolerance sum (4) for `g_C` is
  bounded by a multiple of `Φ(t)`. For bounded `w` through `g_C(s) ≤ R s` and the polygon bound;
  for unbounded `w` through the pointwise criterion.

Unlike the note, the Lipschitz constant of `w` and property 2 are not needed: the summation (4)
follows from (S) and the lower power estimate.
-/

open Set Filter Topology Finset

namespace GM

variable {Φ : ℝ → ℝ}

/-- `E(u) = e^{-u}`. -/
noncomputable def expNeg (u : ℝ) : ℝ := Real.exp (-u)

theorem expNeg_pos (u : ℝ) : 0 < expNeg u := Real.exp_pos _

theorem expNeg_anti {u v : ℝ} (h : u ≤ v) : expNeg v ≤ expNeg u :=
  Real.exp_le_exp.2 (by linarith)

theorem expNeg_le_one {u : ℝ} (hu : 0 ≤ u) : expNeg u ≤ 1 := by
  unfold expNeg; rw [Real.exp_le_one_iff]; linarith

theorem expNeg_add (u v : ℝ) : expNeg (u + v) = expNeg u * expNeg v := by
  unfold expNeg; rw [neg_add, Real.exp_add]

theorem expNeg_neg_log {t : ℝ} (ht : 0 < t) : expNeg (-Real.log t) = t := by
  unfold expNeg; rw [neg_neg, Real.exp_log ht]

section

variable (hΦ : IsGauge Φ)
include hΦ

theorem psiE_mono {u v : ℝ} (h : u ≤ v) : psiOf Φ (expNeg u) ≤ psiOf Φ (expNeg v) :=
  psiOf_anti hΦ (expNeg_pos v) (expNeg_anti h)

/-- Iterating the upper half of (G). -/
theorem iterate_upper {w : ℝ → ℝ} (hwm : Monotone w) {b u₀ : ℝ} (hb : 0 ≤ b)
    (hU : ∀ u, u₀ ≤ u → psiOf Φ (expNeg (u + w u)) ≤ Real.exp b * psiOf Φ (expNeg u))
    (hw0 : ∀ u, 0 ≤ w u) {u : ℝ} (hu : u₀ ≤ u) (k : ℕ) :
    psiOf Φ (expNeg (u + k * w u)) ≤ Real.exp (k * b) * psiOf Φ (expNeg u) := by
  -- there is `u' ≥ u + k w(u)` with `ψ(E u') ≤ e^{kb} ψ(E u)`
  have key : ∀ k : ℕ, ∃ u', u + k * w u ≤ u' ∧ u ≤ u' ∧
      psiOf Φ (expNeg u') ≤ Real.exp (k * b) * psiOf Φ (expNeg u) := by
    intro k
    induction k with
    | zero => exact ⟨u, by simp, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨u', h1, h2, h3⟩ := ih
      refine ⟨u' + w u', ?_, by linarith [hw0 u'], ?_⟩
      · push_cast; nlinarith [hwm h2]
      · calc psiOf Φ (expNeg (u' + w u')) ≤ Real.exp b * psiOf Φ (expNeg u') := hU u' (hu.trans h2)
          _ ≤ Real.exp b * (Real.exp (k * b) * psiOf Φ (expNeg u)) := by gcongr
          _ = Real.exp ((k + 1 : ℕ) * b) * psiOf Φ (expNeg u) := by
              rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  obtain ⟨u', h1, -, h3⟩ := key k
  exact (psiE_mono hΦ h1).trans h3

/-- Conversion of a bound in the logarithmic variable into a lower power estimate. -/
theorem lowerPower_of_log {D α : ℝ} (hD : 0 < D)
    (h : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ →
      psiOf Φ (expNeg u₂) ≤ D * Real.exp ((1 - α) * (u₂ - u₁)) * psiOf Φ (expNeg u₁)) :
    ∀ s v, 0 < s → s ≤ v → v ≤ 1 → D⁻¹ * (v / s) ^ α * Φ s ≤ Φ v := by
  intro s v hs hsv hv1
  have hv : 0 < v := hs.trans_le hsv
  have h1 := h (-Real.log v) (-Real.log s) (by linarith [Real.log_nonpos hv.le hv1])
    (by linarith [Real.log_le_log hs hsv])
  rw [expNeg_neg_log hs, expNeg_neg_log hv] at h1
  have hvs : Real.exp ((1 - α) * (-Real.log s - -Real.log v)) = (v / s) ^ (1 - α) := by
    rw [Real.rpow_def_of_pos (div_pos hv hs), Real.log_div hv.ne' hs.ne']; ring_nf
  rw [hvs] at h1
  unfold psiOf at h1
  have hΦv := (hΦ.pos hv).le
  have hr : 0 < (v / s) ^ α := Real.rpow_pos_of_pos (div_pos hv hs) α
  have hr1 : (v / s) ^ (1 - α) = (v / s) * ((v / s) ^ α)⁻¹ := by
    rw [Real.rpow_sub (div_pos hv hs), Real.rpow_one, div_eq_mul_inv]
  rw [hr1, div_le_iff₀ hs] at h1
  rw [mul_assoc, inv_mul_le_iff₀ hD]
  calc (v / s) ^ α * Φ s ≤ (v / s) ^ α * (D * (v / s * ((v / s) ^ α)⁻¹) * (Φ v / v) * s) := by
        gcongr
    _ = D * Φ v := by field_simp

/-- **Property 3**: the upper half of (G) with `w → ∞` gives a lower power estimate for every
`α < 1`. -/
theorem lowerPower_of_upper {w : ℝ → ℝ} (hwm : Monotone w) (hwt : Tendsto w atTop atTop)
    (hw1 : ∀ u, 1 ≤ w u) {b u₀ : ℝ} (hb : 0 ≤ b) (hu₀ : 0 ≤ u₀)
    (hU : ∀ u, u₀ ≤ u → psiOf Φ (expNeg (u + w u)) ≤ Real.exp b * psiOf Φ (expNeg u))
    {α : ℝ} (hα : α < 1) :
    ∃ c > 0, ∀ s v, 0 < s → s ≤ v → v ≤ 1 → c * (v / s) ^ α * Φ s ≤ Φ v := by
  have hw0 : ∀ u, 0 ≤ w u := fun u => zero_le_one.trans (hw1 u)
  obtain ⟨U, hU1⟩ := eventually_atTop.1 (hwt.eventually (eventually_ge_atTop (b / (1 - α))))
  set U' := max U u₀
  have hU'0 : 0 ≤ U' := hu₀.trans (le_max_right _ _)
  -- the claim above `U'`
  have hclaim : ∀ u₁ u₂, U' ≤ u₁ → u₁ ≤ u₂ →
      psiOf Φ (expNeg u₂) ≤ Real.exp b * Real.exp ((1 - α) * (u₂ - u₁)) *
        psiOf Φ (expNeg u₁) := by
    intro u₁ u₂ h1 h12
    have hw := hw1 u₁
    set k := ⌈(u₂ - u₁) / w u₁⌉₊
    have hk1 : (u₂ - u₁) / w u₁ ≤ k := Nat.le_ceil _
    have hk2 : (k : ℝ) < (u₂ - u₁) / w u₁ + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith)
      (by linarith))
    have hcover : u₂ ≤ u₁ + k * w u₁ := by
      rw [div_le_iff₀ (by linarith)] at hk1; linarith
    have hit := iterate_upper hΦ hwm hb hU hw0 ((le_max_right U u₀).trans h1) k
    have hwU : b / (1 - α) ≤ w u₁ := hU1 U le_rfl |>.trans (hwm ((le_max_left U u₀).trans h1))
    have hkb : k * b ≤ b + (1 - α) * (u₂ - u₁) := by
      have h3 : b / w u₁ ≤ 1 - α := by
        rw [div_le_iff₀ (by linarith)]
        rw [div_le_iff₀ (by linarith)] at hwU; linarith
      calc (k : ℝ) * b ≤ ((u₂ - u₁) / w u₁ + 1) * b := by gcongr
        _ = b + (u₂ - u₁) * (b / w u₁) := by ring
        _ ≤ b + (u₂ - u₁) * (1 - α) := by gcongr
        _ = _ := by ring
    calc psiOf Φ (expNeg u₂) ≤ psiOf Φ (expNeg (u₁ + k * w u₁)) := psiE_mono hΦ hcover
      _ ≤ Real.exp (k * b) * psiOf Φ (expNeg u₁) := hit
      _ ≤ Real.exp (b + (1 - α) * (u₂ - u₁)) * psiOf Φ (expNeg u₁) := by
          gcongr; exact (psiOf_pos hΦ (expNeg_pos _)).le
      _ = _ := by rw [Real.exp_add]
  set D := psiOf Φ (expNeg U') / psiOf Φ (expNeg 0) * Real.exp b
  have hp0 := psiOf_pos hΦ (expNeg_pos 0)
  have hD1 : 1 ≤ psiOf Φ (expNeg U') / psiOf Φ (expNeg 0) :=
    (one_le_div hp0).2 (psiE_mono hΦ hU'0)
  have hD : 0 < D := by positivity
  refine ⟨D⁻¹, inv_pos.2 hD, lowerPower_of_log hΦ hD fun u₁ u₂ h1 h12 => ?_⟩
  have hex : 1 ≤ Real.exp ((1 - α) * (u₂ - u₁)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
  have heb : 1 ≤ Real.exp b := Real.one_le_exp hb
  have hpsi1 : psiOf Φ (expNeg 0) ≤ psiOf Φ (expNeg u₁) := psiE_mono hΦ h1
  have hpu₁ := psiOf_pos hΦ (expNeg_pos u₁)
  rcases le_total u₂ U' with h2 | h2
  · -- both below `U'`
    calc psiOf Φ (expNeg u₂) ≤ psiOf Φ (expNeg U') := psiE_mono hΦ h2
      _ = psiOf Φ (expNeg U') / psiOf Φ (expNeg 0) * psiOf Φ (expNeg 0) := by field_simp
      _ ≤ psiOf Φ (expNeg U') / psiOf Φ (expNeg 0) * psiOf Φ (expNeg u₁) := by gcongr
      _ ≤ D * Real.exp ((1 - α) * (u₂ - u₁)) * psiOf Φ (expNeg u₁) := by
          simp only [D]
          have : 0 ≤ psiOf Φ (expNeg U') / psiOf Φ (expNeg 0) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le heb hex) this]
  rcases le_total U' u₁ with h3 | h3
  · calc psiOf Φ (expNeg u₂) ≤ Real.exp b * Real.exp ((1 - α) * (u₂ - u₁)) *
          psiOf Φ (expNeg u₁) := hclaim u₁ u₂ h3 h12
      _ ≤ D * Real.exp ((1 - α) * (u₂ - u₁)) * psiOf Φ (expNeg u₁) := by
          simp only [D]; gcongr; nlinarith
  · -- `u₁ ≤ U' ≤ u₂`
    have hc := hclaim U' u₂ le_rfl h2
    have hex' : Real.exp ((1 - α) * (u₂ - U')) ≤ Real.exp ((1 - α) * (u₂ - u₁)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    calc psiOf Φ (expNeg u₂) ≤ Real.exp b * Real.exp ((1 - α) * (u₂ - U')) *
          psiOf Φ (expNeg U') := hc
      _ ≤ Real.exp b * Real.exp ((1 - α) * (u₂ - u₁)) *
          (psiOf Φ (expNeg U') / psiOf Φ (expNeg 0) * psiOf Φ (expNeg u₁)) := by
          have hpU : psiOf Φ (expNeg U') ≤
              psiOf Φ (expNeg U') / psiOf Φ (expNeg 0) * psiOf Φ (expNeg u₁) :=
            calc psiOf Φ (expNeg U') = psiOf Φ (expNeg U') / psiOf Φ (expNeg 0) *
                  psiOf Φ (expNeg 0) := by field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_left hpsi1 (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hex' (Real.exp_pos b).le) hpU
            (psiOf_pos hΦ (expNeg_pos _)).le (by positivity)
      _ = D * Real.exp ((1 - α) * (u₂ - u₁)) * psiOf Φ (expNeg u₁) := by simp only [D]; ring

omit hΦ in
/-- A power-comparable gauge satisfies the upper half of (G) with `w(u) = max(u, 1)`. -/
theorem upper_of_sq {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hsq : ∀ u, 0 < u → u ≤ 1 → psiOf Φ (u ^ 2) ≤ c₂ * psiOf Φ u) :
    ∀ u, 1 ≤ u → psiOf Φ (expNeg (u + max u 1)) ≤ Real.exp (Real.log c₂) *
      psiOf Φ (expNeg u) := by
  intro u hu
  rw [max_eq_left hu, Real.exp_log hc₂, show expNeg (u + u) = expNeg u ^ 2 by
    rw [expNeg_add, sq]]
  exact hsq _ (expNeg_pos u) (expNeg_le_one (by linarith))

/-- **The power-comparable corollary, lower power part**: `ψ(u²) ≤ c₂ ψ(u)` gives a lower power
estimate for every `α < 1`. -/
theorem lowerPower_of_sq {c₂ : ℝ} (hsq : ∀ u, 0 < u → u ≤ 1 → psiOf Φ (u ^ 2) ≤ c₂ * psiOf Φ u)
    {α : ℝ} (hα : α < 1) :
    ∃ c > 0, ∀ s v, 0 < s → s ≤ v → v ≤ 1 → c * (v / s) ^ α * Φ s ≤ Φ v := by
  -- `c₂ ≥ 1`
  have hc₂ : 1 ≤ c₂ := by
    have h := hsq (1 / 2) (by norm_num) (by norm_num)
    have h2 : psiOf Φ (1 / 2) ≤ psiOf Φ ((1 / 2) ^ 2) := psiOf_anti hΦ (by norm_num) (by norm_num)
    have hp := psiOf_pos hΦ (show (0:ℝ) < 1 / 2 by norm_num)
    nlinarith
  exact lowerPower_of_upper hΦ (fun a b h => max_le_max h le_rfl)
    (tendsto_atTop_mono (fun u => le_max_left u 1) tendsto_id) (fun u => le_max_right u 1)
    (Real.log_nonneg hc₂) zero_le_one (upper_of_sq (by linarith) hsq) hα

end

/-! ### The polygon bound -/

section

variable (hΦ : IsGauge Φ)
include hΦ

omit hΦ in
theorem dsig_mul (k : ℕ) : dsig Φ k * (dpt k - dpt (k + 1)) = Φ (dpt k) - Φ (dpt (k + 1)) := by
  rw [dsig_eq_slope]
  have : dpt (k + 1) < dpt k := by rw [dpt_succ]; linarith [dpt_pos k]
  field_simp [show dpt k - dpt (k + 1) ≠ 0 by linarith]

theorem dsig_nonneg (k : ℕ) : 0 ≤ dsig Φ k := by
  rw [dsig_eq_slope]
  exact div_nonneg (sub_nonneg.2 (hΦ.mono (dpt_pos _) (dpt_anti (Nat.le_succ k))))
    (sub_nonneg.2 (dpt_anti (Nat.le_succ k)))

omit hΦ in
theorem tendsto_dpt : Tendsto dpt atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- `∑ₖ bₖ min(t, 2⁻ᵏ) ≤ 3 Φ(t)` (partial sums). -/
theorem polygon_sum_range_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (N : ℕ) :
    ∑ k ∈ range N, dcoef Φ k * min t (dpt k) ≤ 3 * Φ t := by
  classical
  have hex : ∃ k, dpt k < t := (tendsto_dpt.eventually (gt_mem_nhds ht0)).exists
  set j := Nat.find hex
  have hj : dpt j < t := Nat.find_spec hex
  have hj0 : j ≠ 0 := fun h => by
    have := Nat.find_spec hex; rw [show Nat.find hex = 0 from h] at this
    simp [dpt] at this; linarith
  obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hm1 : t ≤ dpt m := not_lt.1 (Nat.find_min hex (by omega))
  have hΦt := (hΦ.pos ht0).le
  have hmin_lo : ∀ k ≤ m, min t (dpt k) = t := fun k hk =>
    min_eq_left (hm1.trans (dpt_anti hk))
  have hmin_hi : ∀ k, m + 1 ≤ k → min t (dpt k) = dpt k := fun k hk =>
    min_eq_right ((dpt_anti (hm ▸ hk)).trans hj.le)
  have hlow : ∀ n ≤ m + 1, ∑ k ∈ range n, dcoef Φ k * min t (dpt k) ≤ Φ t := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp; exact hΦt
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [sum_congr rfl fun k hk => by rw [hmin_lo k (by have := Finset.mem_range.1 hk; omega)],
      ← sum_mul, sum_dcoef n']
    have h1 := dsig_le_dps hΦ n'
    have h2 : dps Φ n' ≤ Φ t / t := hΦ.div_anti ht0 (hm1.trans (dpt_anti (by omega)))
    calc dsig Φ n' * t ≤ Φ t / t * t := by gcongr; exact h1.trans h2
      _ = Φ t := by field_simp
  rcases le_or_gt N (m + 1) with hN | hN
  · exact (hlow N hN).trans (by linarith)
  rw [← sum_range_add_sum_Ico _ hN.le]
  have hA := hlow (m + 1) le_rfl
  have hB : ∑ k ∈ Finset.Ico (m + 1) N, dcoef Φ k * min t (dpt k) ≤ 2 * Φ t := by
    rw [sum_congr rfl fun k hk => by rw [hmin_hi k (Finset.mem_Ico.1 hk).1]]
    have hcoef : ∀ k ∈ Finset.Ico (m + 1) N, dcoef Φ k * dpt k = (dsig Φ k - dsig Φ (k - 1)) * dpt k :=
      fun k hk => by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := (Finset.mem_Ico.1 hk).1; omega⟩
        rfl
    rw [sum_congr rfl hcoef]
    have habel := abel_le (dsig Φ) dpt (dsig_nonneg hΦ) (fun k => (dpt_pos k).le)
      (Nat.le_add_left 1 m) hN.le
    have htel : ∑ k ∈ Finset.Ico (m + 1) N, dsig Φ k * (dpt k - dpt (k + 1)) =
        Φ (dpt (m + 1)) - Φ (dpt N) := by
      rw [sum_congr rfl fun k _ => dsig_mul k, sum_Ico_eq_sum_range]
      have := Finset.sum_range_sub' (fun i => Φ (dpt (m + 1 + i))) (N - (m + 1))
      simp only [add_zero] at this
      rw [show m + 1 + (N - (m + 1)) = N by omega] at this
      rw [← this]
      exact sum_congr rfl fun i _ => by rw [show m + 1 + (i + 1) = m + 1 + i + 1 by ring]
    have hlast : dsig Φ (N - 1) * dpt N = Φ (dpt (N - 1)) - Φ (dpt N) := by
      have h1 := dsig_mul (Φ := Φ) (N - 1)
      have e : N - 1 + 1 = N := by omega
      rw [e] at h1
      have e2 : dpt N = dpt (N - 1) / 2 := by rw [← dpt_succ, e]
      rw [← h1, show dpt (N - 1) - dpt N = dpt N by rw [e2]; ring]
    have hΦ1 : Φ (dpt (m + 1)) ≤ Φ t := hΦ.mono (dpt_pos _) (hm ▸ hj.le)
    have hΦ2 : Φ (dpt (N - 1)) ≤ Φ t :=
      (hΦ.mono (dpt_pos _) (dpt_anti (by omega))).trans hΦ1
    have hΦN := (hΦ.pos (dpt_pos N)).le
    linarith
  linarith

end

/-! ### The ratio bound and (S) from (G) -/

section

variable (hΦ : IsGauge Φ) (hinf : Tendsto (psiOf Φ) (𝓝[>] 0) atTop) {C : ℝ} (hC : 1 ≤ C)
  {w : ℝ → ℝ} (hwm : Monotone w) (hw1 : ∀ u, 1 ≤ w u) {u₀ A : ℝ} (hu₀ : 0 ≤ u₀) (hA : 0 ≤ A)
  (hL : ∀ u, u₀ ≤ u → C * psiOf Φ (expNeg u) < psiOf Φ (expNeg (u + A * w u)))

include hΦ hinf hC hwm hw1 hu₀ hA hL

theorem mC_ge_of_lower {N : ℝ} (hN : u₀ ≤ N) : expNeg (N + A * w N) ≤ mC Φ C (expNeg N) := by
  refine le_csInf ⟨_, mem_admSet_self hΦ hinf hC (expNeg_pos N)⟩ fun m hm => ?_
  by_contra h; push Not at h
  have := psiOf_anti hΦ hm.1 h.le
  exact absurd hm.2.2 (not_le.2 ((hL N hN).trans_le this))

/-- **The ratio bound (5)**: `ρ_C(t) ≤ exp(A w(log 1/t) + A')` with `A' = u₀ + A w(u₀)`. -/
theorem rho_le_of_lower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    rhoC Φ C t ≤ Real.exp (A * w (-Real.log t) + (u₀ + A * w u₀)) := by
  have hT : 0 ≤ -Real.log t := by linarith [Real.log_nonpos ht.le ht1]
  refine csSup_le ⟨_, ⟨t, ⟨le_rfl, ht1⟩, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn0 : 0 < n := ht.trans_le hn.1
  set N := -Real.log n
  have hNT : N ≤ -Real.log t := by have := Real.log_le_log ht hn.1; simp only [N]; linarith
  have hnE : expNeg N = n := expNeg_neg_log hn0
  have hm0 := mC_pos hΦ hinf hC hn0
  rw [div_le_iff₀ hm0]
  have hwT : A * w N ≤ A * w (-Real.log t) := mul_le_mul_of_nonneg_left (hwm hNT) hA
  have hw0 : 0 ≤ A * w u₀ := mul_nonneg hA (zero_le_one.trans (hw1 u₀))
  rcases le_total u₀ N with h | h
  · have hm := mC_ge_of_lower hΦ hinf hC hwm hw1 hu₀ hA hL h
    rw [hnE, expNeg_add, hnE] at hm
    calc n = n * expNeg (A * w N) * Real.exp (A * w N) := by
          unfold expNeg; rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ mC Φ C n * Real.exp (A * w N) := by gcongr
      _ ≤ mC Φ C n * Real.exp (A * w (-Real.log t) + (u₀ + A * w u₀)) := by
          gcongr; linarith
      _ = _ := mul_comm _ _
  · -- `n > E(u₀)`: compare with `m_C(E u₀)`
    have hEn : expNeg u₀ ≤ n := by rw [← hnE]; exact expNeg_anti h
    have hm := (mC_ge_of_lower hΦ hinf hC hwm hw1 hu₀ hA hL le_rfl).trans
      (mC_mono hΦ hinf hC (expNeg_pos u₀) hEn)
    have hn1 : n ≤ 1 := hn.2
    calc n ≤ 1 := hn1
      _ = expNeg (u₀ + A * w u₀) * Real.exp (u₀ + A * w u₀) := by
          unfold expNeg; rw [← Real.exp_add]; simp
      _ ≤ mC Φ C n * Real.exp (A * w (-Real.log t) + (u₀ + A * w u₀)) :=
          mul_le_mul hm (Real.exp_le_exp.2 (by
            linarith [mul_nonneg hA (zero_le_one.trans (hw1 (-Real.log t)))]))
            (Real.exp_pos _).le hm0.le
      _ = _ := mul_comm _ _

omit hwm hw1 hu₀ hA hL in
/-- Passing to the limit `t ↑ g_C(s)`. -/
theorem le_of_forall_lt_gC {K : ℝ} (hK : 0 ≤ K) {s : ℝ} (hs : 0 < s)
    (h : ∀ t, 0 < t → t < gC Φ C s → psiOf Φ s ≤ K * psiOf Φ t) :
    psiOf Φ s ≤ K * psiOf Φ (gC Φ C s) := by
  set g := gC Φ C s
  have hg := gC_pos hΦ hinf hC hs
  have hcont : Tendsto (psiOf Φ) (𝓝[<] g) (𝓝 (psiOf Φ g)) :=
    ((psiOf_continuousOn hΦ).continuousAt (Ioi_mem_nhds hg)).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hcont.const_mul K) ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hg] with t htg ht
  exact h t ht.1 htg

/-- **(S) for `g_C` from (G).** -/
theorem toleranceS_of_G {b : ℝ} (hb : 0 ≤ b)
    (hU : ∀ u, u₀ ≤ u → psiOf Φ (expNeg (u + w u)) ≤ Real.exp b * psiOf Φ (expNeg u)) :
    ∃ K ≥ 0, ∀ s, 0 < s → s ≤ 1 → psiOf Φ s ≤ K * psiOf Φ (gC Φ C s) := by
  set A' := u₀ + A * w u₀
  have hA' : 0 ≤ A' := add_nonneg hu₀ (mul_nonneg hA (zero_le_one.trans (hw1 u₀)))
  set k := ⌈A + A'⌉₊
  set s₀ := expNeg (u₀ + A * w u₀ + A')
  set K := max (Real.exp (k * b)) (psiOf Φ s₀ / psiOf Φ 1)
  have hK : 0 ≤ K := (Real.exp_pos _).le.trans (le_max_left _ _)
  refine ⟨K, hK, fun s hs hs1 => le_of_forall_lt_gC hΦ hinf hC hK hs fun t ht htg => ?_⟩
  have ht1 : t ≤ 1 := htg.le.trans (gC_le_one hΦ hinf hC s)
  set T := -Real.log t
  have hT : 0 ≤ T := by linarith [Real.log_nonpos ht.le ht1]
  have htE : expNeg T = t := expNeg_neg_log ht
  -- `s > E(T + A w(T) + A')`
  have hρ := rho_le_of_lower hΦ hinf hC hwm hw1 hu₀ hA hL ht ht1
  have hlt := lt_rho_mul hΦ hinf hC ht htg
  have hρ1 := one_le_rho hΦ hinf hC ht ht1
  have hsE : expNeg (T + A * w T + A') ≤ s := by
    have h1 : expNeg (T + A * w T + A') = t / Real.exp (A * w T + A') := by
      rw [show T + A * w T + A' = T + (A * w T + A') by ring, expNeg_add, htE]
      unfold expNeg; rw [Real.exp_neg, div_eq_mul_inv]
    rw [h1, div_le_iff₀ (Real.exp_pos _)]
    have : t < rhoC Φ C t * s := hlt
    nlinarith [hs.le]
  have hpt := psiOf_pos hΦ ht
  rcases le_total u₀ T with h | h
  · -- iterate the upper half `k` times from `T`
    have hcov : T + A * w T + A' ≤ T + k * w T := by
      have hwT := hw1 T
      have hk : A + A' ≤ k := Nat.le_ceil _
      nlinarith
    have hit := iterate_upper hΦ hwm hb hU (fun u => zero_le_one.trans (hw1 u)) h k
    rw [htE] at hit
    calc psiOf Φ s ≤ psiOf Φ (expNeg (T + A * w T + A')) := psiOf_anti hΦ (expNeg_pos _) hsE
      _ ≤ psiOf Φ (expNeg (T + k * w T)) := psiE_mono hΦ hcov
      _ ≤ Real.exp (k * b) * psiOf Φ t := hit
      _ ≤ K * psiOf Φ t := by gcongr; exact le_max_left _ _
  · -- `t` is not small
    have hs₀ : s₀ ≤ s := by
      refine le_trans (expNeg_anti ?_) hsE
      have := hwm h
      nlinarith
    have hp1 : psiOf Φ 1 ≤ psiOf Φ t := psiOf_anti hΦ ht ht1
    have hp10 := psiOf_pos hΦ one_pos
    calc psiOf Φ s ≤ psiOf Φ s₀ := psiOf_anti hΦ (expNeg_pos _) hs₀
      _ = psiOf Φ s₀ / psiOf Φ 1 * psiOf Φ 1 := by field_simp
      _ ≤ K * psiOf Φ t := by
          gcongr
          · exact le_max_right _ _

end

/-! ### The tolerance sum under (G) -/

/-- **`tolerance-scales.md`, proposition under (G)**: for every `C ≥ 1` the tolerance sum (4)
for the scale `g_C` is bounded by a multiple of `Φ(t)`. -/
theorem tolerance_sum_of_G (hΦ : IsGauge Φ) (hinf : Tendsto (psiOf Φ) (𝓝[>] 0) atTop)
    {w : ℝ → ℝ} (hwm : Monotone w) (hw1 : ∀ u, 1 ≤ w u) {b u₀ : ℝ} (hb : 0 ≤ b) (hu₀ : 0 ≤ u₀)
    (hU : ∀ u, u₀ ≤ u → psiOf Φ (expNeg (u + w u)) ≤ Real.exp b * psiOf Φ (expNeg u))
    (hL : ∀ K : ℝ, ∃ A ≥ 0, ∀ u, u₀ ≤ u →
      Real.exp K * psiOf Φ (expNeg u) ≤ psiOf Φ (expNeg (u + A * w u)))
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ M, ∀ t, 0 < t → t ≤ 1 → ∑' k, dcoef Φ k * min t (gC Φ C (dpt k)) ≤ M * Φ t := by
  obtain ⟨A, hA, hLA⟩ := hL (Real.log C + 1)
  have hL' : ∀ u, u₀ ≤ u → C * psiOf Φ (expNeg u) < psiOf Φ (expNeg (u + A * w u)) := by
    intro u hu
    have hp := psiOf_pos hΦ (expNeg_pos u)
    have hCe : C < Real.exp (Real.log C + 1) := by
      rw [Real.exp_add, Real.exp_log (by linarith)]
      nlinarith [Real.add_one_lt_exp (one_ne_zero), Real.exp_pos 1]
    exact (mul_lt_mul_of_pos_right hCe hp).trans_le (hLA u hu)
  have hnn : ∀ t, 0 < t → ∀ k, 0 ≤ dcoef Φ k * min t (gC Φ C (dpt k)) := fun t ht k =>
    mul_nonneg (dcoef_nonneg hΦ k) (le_min ht.le (gC_pos hΦ hinf hC (dpt_pos k)).le)
  by_cases hbdd : BddAbove (range w)
  · -- bounded `w`: `g_C(s) ≤ R s`
    obtain ⟨W, hW⟩ := hbdd
    set R := Real.exp (A * W + (u₀ + A * w u₀))
    have hR1 : 1 ≤ R := Real.one_le_exp (by
      have := mul_nonneg hA (zero_le_one.trans (hw1 u₀))
      have : 0 ≤ A * W := mul_nonneg hA ((zero_le_one.trans (hw1 0)).trans (hW ⟨0, rfl⟩))
      linarith)
    have hρR : ∀ t, 0 < t → t ≤ 1 → rhoC Φ C t ≤ R := fun t ht ht1 =>
      (rho_le_of_lower hΦ hinf hC hwm hw1 hu₀ hA hL' ht ht1).trans (Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left (hW ⟨-Real.log t, rfl⟩) hA
        linarith))
    have hgR : ∀ s, 0 < s → gC Φ C s ≤ R * s := by
      intro s hs
      rcases le_or_gt 1 (R * s) with h | h
      · exact (gC_le_one hΦ hinf hC s).trans h
      · have hRs : 0 < R * s := by positivity
        refine csInf_le (bddBelow_gSet s) (Or.inl ⟨hRs, h.le, ?_⟩)
        exact mul_le_mul_of_nonneg_right (hρR _ hRs h.le) hs.le
    refine ⟨3 * R, fun t ht0 ht1 => Real.tsum_le_of_sum_range_le (hnn t ht0) fun N => ?_⟩
    calc ∑ k ∈ range N, dcoef Φ k * min t (gC Φ C (dpt k))
        ≤ ∑ k ∈ range N, R * (dcoef Φ k * min t (dpt k)) := by
          refine sum_le_sum fun k _ => ?_
          have hmin : min t (gC Φ C (dpt k)) ≤ R * min t (dpt k) := by
            rcases le_total t (dpt k) with h | h
            · rw [min_eq_left h]
              exact (min_le_left _ _).trans (by nlinarith)
            · rw [min_eq_right h]; exact (min_le_right _ _).trans (hgR _ (dpt_pos k))
          calc dcoef Φ k * min t (gC Φ C (dpt k)) ≤ dcoef Φ k * (R * min t (dpt k)) :=
                mul_le_mul_of_nonneg_left hmin (dcoef_nonneg hΦ k)
            _ = _ := by ring
      _ = R * ∑ k ∈ range N, dcoef Φ k * min t (dpt k) := (mul_sum _ _ _).symm
      _ ≤ R * (3 * Φ t) := by gcongr; exact polygon_sum_range_le hΦ ht0 ht1 N
      _ = 3 * R * Φ t := by ring
  · -- unbounded `w`: the pointwise criterion
    have hwt : Tendsto w atTop atTop := by
      refine tendsto_atTop_atTop.2 fun y => ?_
      by_contra hcon; push Not at hcon
      exact hbdd ⟨y, by
        rintro _ ⟨u, rfl⟩
        obtain ⟨v, hv1, hv2⟩ := hcon (max u 0)
        exact (hwm (le_max_left u 0 |>.trans hv1)).trans hv2.le⟩
    obtain ⟨c, hc, hpow⟩ := lowerPower_of_upper hΦ hwm hwt hw1 hb hu₀ hU
      (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨K, hK, hS⟩ := toleranceS_of_G hΦ hinf hC hwm hw1 hu₀ hA hL' hb hU
    exact ⟨2 + 3 * K + 2 * K / (c * (1 / 2)), fun t ht0 ht1 =>
      tolerance_sum hΦ (fun s hs => gC_pos hΦ hinf hC hs) (gC_le_one hΦ hinf hC)
        (gC_mono hΦ hinf hC) hK hS hc (by norm_num) hpow ht0 ht1⟩

/-- **The power-comparable corollary, complete**: if `ψ(u²) ≤ c₂ψ(u)` on `(0, 1]`, the
tolerance sum (4) for `g_C` is bounded by a multiple of `Φ(t)`, with no further hypothesis. -/
theorem tolerance_sum_of_sq (hΦ : IsGauge Φ) (hinf : Tendsto (psiOf Φ) (𝓝[>] 0) atTop)
    {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (hsq : ∀ u, 0 < u → u ≤ 1 → psiOf Φ (u ^ 2) ≤ c₂ * psiOf Φ u)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ M, ∀ t, 0 < t → t ≤ 1 → ∑' k, dcoef Φ k * min t (gC Φ C (dpt k)) ≤ M * Φ t := by
  obtain ⟨c, hc, hpow⟩ := lowerPower_of_sq hΦ hsq (show (1 / 2 : ℝ) < 1 by norm_num)
  exact ⟨_, fun t ht0 ht1 => tolerance_sum_gC hΦ hinf hC hc₂ hsq hc (by norm_num) hpow ht0 ht1⟩

end GM
