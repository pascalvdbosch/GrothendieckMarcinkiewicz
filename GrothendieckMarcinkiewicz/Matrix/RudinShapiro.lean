import Mathlib

/-!
# Rudin–Shapiro polynomials

`research/noncommuting-density-changes.md`, the construction at the threshold
`η(1 - θ) = 1/2`, uses the Rudin–Shapiro polynomials `P_N`: they have `2ᴺ` coefficients, all
`±1`, so the `ℓ¹`-norm of the coefficients is `2ᴺ`, while `|P_N| ≤ √2 · 2^{N/2}` on the unit
circle. This is the gap between the Wiener algebra and `H^∞` that drives the counterexample.

`P₀ = Q₀ = 1`, `P_{n+1} = P_n + X^{2ⁿ} Q_n`, `Q_{n+1} = P_n - X^{2ⁿ} Q_n`.

* `rs_norm_sq`: `|P_n(z)|² + |Q_n(z)|² = 2^{n+1}` for `|z| = 1` (parallelogram law);
* `rsP_norm_le`: `|P_n(z)| ≤ √(2^{n+1})` on the circle;
* `rs_coeff`: the coefficients of `P_n`, `Q_n` are `±1` below `2ⁿ` and `0` from `2ⁿ` on;
* `rsP_coeff_abs_sum`: `∑_{k < 2ⁿ} |coeff_k P_n| = 2ⁿ`.
-/

open Polynomial Finset

namespace GM

/-- The Rudin–Shapiro pair `(P_n, Q_n)`. -/
noncomputable def rsPQ : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 1)
  | n + 1 => ((rsPQ n).1 + X ^ 2 ^ n * (rsPQ n).2, (rsPQ n).1 - X ^ 2 ^ n * (rsPQ n).2)

noncomputable def rsP (n : ℕ) : ℤ[X] := (rsPQ n).1
noncomputable def rsQ (n : ℕ) : ℤ[X] := (rsPQ n).2

theorem rsP_succ (n : ℕ) : rsP (n + 1) = rsP n + X ^ 2 ^ n * rsQ n := rfl
theorem rsQ_succ (n : ℕ) : rsQ (n + 1) = rsP n - X ^ 2 ^ n * rsQ n := rfl

/-- **The Rudin–Shapiro identity** on the unit circle. -/
theorem rs_norm_sq (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖aeval z (rsP n)‖ ^ 2 + ‖aeval z (rsQ n)‖ ^ 2 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp [rsP, rsQ, rsPQ]; norm_num
  | succ n ih =>
    rw [rsP_succ, rsQ_succ]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X]
    set a := aeval z (rsP n)
    set b := z ^ 2 ^ n * aeval z (rsQ n)
    have hb : ‖b‖ = ‖aeval z (rsQ n)‖ := by
      simp only [b, norm_mul, norm_pow, hz, one_pow, one_mul]
    have hpar := parallelogram_law_with_norm ℝ a b
    rw [pow_succ 2 (n + 1), ← ih, ← hb]
    nlinarith [hpar]

/-- `|P_n(z)| ≤ √(2^{n+1})` on the unit circle. -/
theorem rsP_norm_le (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖aeval z (rsP n)‖ ≤ Real.sqrt (2 ^ (n + 1)) := by
  apply Real.le_sqrt_of_sq_le
  have := rs_norm_sq n hz
  nlinarith [sq_nonneg ‖aeval z (rsQ n)‖]

/-- The coefficients are `±1` below `2ⁿ` and vanish from `2ⁿ` on. -/
theorem rs_coeff (n : ℕ) :
    (∀ k < 2 ^ n, ((rsP n).coeff k = 1 ∨ (rsP n).coeff k = -1) ∧
      ((rsQ n).coeff k = 1 ∨ (rsQ n).coeff k = -1)) ∧
    ∀ k, 2 ^ n ≤ k → (rsP n).coeff k = 0 ∧ (rsQ n).coeff k = 0 := by
  induction n with
  | zero =>
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have : k = 0 := by simpa using hk
      subst this; simp [rsP, rsQ, rsPQ]
    · have : k ≠ 0 := by simp at hk; omega
      simp [rsP, rsQ, rsPQ, coeff_one, this]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hc : ∀ k, (rsP (n + 1)).coeff k =
        (rsP n).coeff k + (if 2 ^ n ≤ k then (rsQ n).coeff (k - 2 ^ n) else 0) ∧
        (rsQ (n + 1)).coeff k =
        (rsP n).coeff k - (if 2 ^ n ≤ k then (rsQ n).coeff (k - 2 ^ n) else 0) := fun k => by
      rw [rsP_succ, rsQ_succ, coeff_add, coeff_sub, coeff_X_pow_mul']
      exact ⟨rfl, rfl⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [(hc k).1, (hc k).2]
      by_cases hkn : k < 2 ^ n
      · rw [if_neg (by omega), add_zero, sub_zero]; exact ⟨(h1 k hkn).1, (h1 k hkn).1⟩
      · rw [if_pos (by omega), (h2 k (by omega)).1, zero_add, zero_sub]
        have := (h1 (k - 2 ^ n) (by rw [pow_succ] at hk; omega)).2
        rcases this with h | h <;> rw [h] <;> simp
    · rw [(hc k).1, (hc k).2, (h2 k (by rw [pow_succ] at hk; omega)).1,
        (h2 (k - 2 ^ n) (by rw [pow_succ] at hk; omega)).2, if_pos (by rw [pow_succ] at hk; omega)]
      simp

/-- The `ℓ¹`-norm of the coefficients of `P_n` is `2ⁿ`. -/
theorem rsP_coeff_abs_sum (n : ℕ) : ∑ k ∈ range (2 ^ n), |(rsP n).coeff k| = 2 ^ n := by
  rw [sum_congr rfl fun k hk => (show |(rsP n).coeff k| = 1 by
    rcases ((rs_coeff n).1 k (mem_range.1 hk)).1 with h | h <;> rw [h] <;> rfl)]
  simp

/-- `P_n` has degree below `2ⁿ`. -/
theorem rsP_natDegree_lt (n : ℕ) : (rsP n).natDegree < 2 ^ n := by
  rw [natDegree_lt_iff_degree_lt]
  · exact degree_lt_iff_coeff_zero _ _ |>.2 fun k hk => ((rs_coeff n).2 k (by exact_mod_cast hk)).1
  · intro h
    have := ((rs_coeff n).1 0 (by positivity)).1
    rw [h, coeff_zero] at this
    rcases this with h | h <;> simp at h

/-- **The Wiener–`H^∞` gap**: polynomials bounded by `1` on the unit circle can have
arbitrarily large `ℓ¹`-norm of coefficients (normalized Rudin–Shapiro polynomials). -/
theorem wiener_gap (M : ℝ) : ∃ (p : ℂ[X]) (N : ℕ), (∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ 1) ∧
    M ≤ ∑ k ∈ range N, ‖p.coeff k‖ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * M ^ 2) (by norm_num : (1:ℝ) < 2)
  set s := Real.sqrt (2 ^ (n + 1))
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  refine ⟨C (1 / (s : ℂ)) * (rsP n).map (Int.castRingHom ℂ), 2 ^ n, fun z hz => ?_, ?_⟩
  · have e : eval₂ (Int.castRingHom ℂ) z (rsP n) = aeval z (rsP n) := by
      rw [aeval_def, algebraMap_int_eq]
    rw [eval_mul, eval_C, eval_map, e, norm_mul]
    have h := rsP_norm_le n hz
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [div_mul_eq_mul_div, one_mul, div_le_one hs]
    simpa [aeval_def] using h
  · have hc : ∀ k ∈ range (2 ^ n), ‖(C (1 / (s : ℂ)) * (rsP n).map (Int.castRingHom ℂ)).coeff k‖
        = 1 / s := by
      intro k hk
      rw [coeff_C_mul, coeff_map, norm_mul, norm_div, norm_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs]
      rcases ((rs_coeff n).1 k (mem_range.1 hk)).1 with h | h <;> rw [h] <;> simp
    rw [sum_congr rfl hc, sum_const, card_range, nsmul_eq_mul]
    push_cast
    rcases le_or_gt M 0 with hM | hM
    · exact hM.trans (by positivity)
    rw [mul_one_div, le_div_iff₀ hs]
    have h2 : (M * s) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), pow_succ (2:ℝ) n, sq ((2:ℝ) ^ n)]
      nlinarith [pow_pos (two_pos : (0:ℝ) < 2) n]
    exact le_of_sq_le_sq (by simpa using h2) (by positivity) |>.trans' le_rfl

end GM
