import GrothendieckMarcinkiewicz.Gauge.Shell
import GrothendieckMarcinkiewicz.Gauge.DivAnti

/-!
# The dyadic slope-drop representation of a gauge

`research/atomic-packing.md`, §"A factorization of the Lorentz predual", representation (6).
Let `ψ` be a gauge with `ψ(0+) = 0`. On `[2ᵏ, 2ᵏ⁺¹]` (`k ∈ ℤ`) let `F` be the chord of `ψ`, of
slope `aₖ = (ψ(2ᵏ⁺¹) - ψ(2ᵏ))/2ᵏ`. The slopes decrease; put `c∞ = inf aₖ` and let
`bₖ = aₖ₋₁ - aₖ ≥ 0` be the drop at `2ᵏ`. Then for `t > 0`

  `F(t) = c∞ t + ∑ₖ bₖ min(t, 2ᵏ)`,  `ψ(t)/2 ≤ F(t) ≤ ψ(t)`   (`rep`, `half_le_poly`,
  `poly_le`),

and the packing bound used for the shell sum (8):

  `∑_{ψ(2ᵏ) ≤ r} bₖ 2ᵏ ≤ r`  for every `r > 0`  (`sum_drop_le`).

Combined with `shell_sum` this gives the estimate (8) of the note (`dyadic_shell`).

The proof of (6) is by telescoping: at `t ∈ [2ᵏ, 2ᵏ⁺¹]` the terms with index `> k` contribute
`t (aₖ - c∞)` and those with index `≤ k` contribute `ψ(2ᵏ) - aₖ 2ᵏ`, using `ψ(0+) = 0`.
-/

open Set Filter Topology Finset
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ}

/-- The slope of `ψ` on `[2ᵏ, 2ᵏ⁺¹]`. -/
noncomputable def dslope (ψ : ℝ → ℝ) (k : ℤ) : ℝ :=
  (ψ (2 ^ (k + 1)) - ψ (2 ^ k)) / 2 ^ k

/-- The limiting slope `c∞ = inf aₖ`. -/
noncomputable def dinf (ψ : ℝ → ℝ) : ℝ := ⨅ k : ℤ, dslope ψ k

/-- The slope drop `bₖ = aₖ₋₁ - aₖ` at `2ᵏ`. -/
noncomputable def ddrop (ψ : ℝ → ℝ) (k : ℤ) : ℝ := dslope ψ (k - 1) - dslope ψ k

theorem two_zpow_pos (k : ℤ) : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k

theorem two_zpow_succ (k : ℤ) : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
  rw [zpow_add_one₀ two_ne_zero, mul_comm]

theorem dslope_mul (k : ℤ) : dslope ψ k * 2 ^ k = ψ (2 ^ (k + 1)) - ψ (2 ^ k) :=
  div_mul_cancel₀ _ (two_zpow_pos k).ne'

theorem two_zpow_mono {j k : ℤ} (h : j ≤ k) : (2 : ℝ) ^ j ≤ 2 ^ k :=
  zpow_le_zpow_right₀ one_le_two h

section

variable (hψ : IsGauge ψ)
include hψ

theorem dslope_nonneg (k : ℤ) : 0 ≤ dslope ψ k := by
  refine div_nonneg (sub_nonneg.2 (hψ.mono (two_zpow_pos k) ?_)) (two_zpow_pos k).le
  rw [two_zpow_succ]; linarith [two_zpow_pos k]

theorem dslope_succ_le (k : ℤ) : dslope ψ (k + 1) ≤ dslope ψ k := by
  have h1 : (2 : ℝ) ^ k < 2 ^ (k + 1) := by rw [two_zpow_succ]; linarith [two_zpow_pos k]
  have h2 : (2 : ℝ) ^ (k + 1) < 2 ^ (k + 1 + 1) := by
    rw [two_zpow_succ (k + 1)]; linarith [two_zpow_pos (k + 1)]
  have h := hψ.concave.slope_anti_adjacent (x := 2 ^ k) (y := 2 ^ (k + 1)) (z := 2 ^ (k + 1 + 1))
    (show (0:ℝ) < 2 ^ k from two_zpow_pos k) (show (0:ℝ) < 2 ^ (k + 1 + 1) from two_zpow_pos _)
    h1 h2
  have e1 : (2 : ℝ) ^ (k + 1 + 1) - 2 ^ (k + 1) = 2 ^ (k + 1) := by
    rw [two_zpow_succ (k + 1)]; ring
  have e2 : (2 : ℝ) ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [two_zpow_succ]; ring
  rw [e1, e2] at h
  exact h

theorem dslope_anti : Antitone (dslope ψ) := antitone_int_of_succ_le (dslope_succ_le hψ)

theorem bddBelow_dslope : BddBelow (range (dslope ψ)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact dslope_nonneg hψ k⟩

theorem dinf_le (k : ℤ) : dinf ψ ≤ dslope ψ k := ciInf_le (bddBelow_dslope hψ) k

theorem dinf_nonneg : 0 ≤ dinf ψ := le_ciInf fun k => dslope_nonneg hψ k

theorem ddrop_nonneg (k : ℤ) : 0 ≤ ddrop ψ k := by
  have := dslope_succ_le hψ (k - 1)
  rw [sub_add_cancel] at this
  unfold ddrop; linarith

theorem tendsto_dslope (k : ℤ) :
    Tendsto (fun n : ℕ => dslope ψ (k + n)) atTop (𝓝 (dinf ψ)) := by
  have hanti : Antitone fun n : ℕ => dslope ψ (k + n) := fun m n h =>
    dslope_anti hψ (by exact_mod_cast (add_le_add_iff_left k).2 (by exact_mod_cast h))
  have hbdd : BddBelow (range fun n : ℕ => dslope ψ (k + n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact dslope_nonneg hψ _⟩
  convert tendsto_atTop_ciInf hanti hbdd using 2
  apply le_antisymm
  · exact le_ciInf fun n => dinf_le hψ _
  · refine le_ciInf fun j => ?_
    refine (ciInf_le hbdd (j - k).toNat).trans (dslope_anti hψ ?_)
    have := Int.self_le_toNat (j - k)
    omega

end

/-! ### Telescoping -/

theorem ddrop_mul (j : ℤ) :
    ddrop ψ j * 2 ^ j = 3 * ψ (2 ^ j) - 2 * ψ (2 ^ (j - 1)) - ψ (2 ^ (j + 1)) := by
  have h1 : dslope ψ (j - 1) * 2 ^ j = 2 * (ψ (2 ^ j) - ψ (2 ^ (j - 1))) := by
    have := dslope_mul (ψ := ψ) (j - 1)
    rw [sub_add_cancel] at this
    rw [← this, show (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) by
      rw [← two_zpow_succ, sub_add_cancel]]
    ring
  unfold ddrop
  rw [sub_mul, h1, dslope_mul]
  ring

theorem head_sum (k : ℤ) (N : ℕ) :
    ∑ n ∈ range N, ddrop ψ (k - n) * 2 ^ (k - n) =
      ψ (2 ^ k) + ψ (2 ^ (k - N + 1)) - 2 * ψ (2 ^ (k - N)) - dslope ψ k * 2 ^ k := by
  induction N with
  | zero => simp [dslope_mul]; ring
  | succ N ih =>
    rw [sum_range_succ, ih, ddrop_mul]
    push_cast
    have e1 : k - ((N : ℤ) + 1) + 1 = k - N := by ring
    have e2 : k - (N : ℤ) - 1 = k - ((N : ℤ) + 1) := by ring
    rw [e1, e2]
    ring

theorem tail_sum (k : ℤ) (N : ℕ) :
    ∑ n ∈ range N, ddrop ψ (k + 1 + n) = dslope ψ k - dslope ψ (k + N) := by
  have := Finset.sum_range_sub' (fun n : ℕ => dslope ψ (k + n)) N
  rw [Nat.cast_zero, add_zero] at this
  rw [← this]
  refine sum_congr rfl fun n _ => ?_
  unfold ddrop
  push_cast
  congr 2 <;> ring

section

variable (hψ : IsGauge ψ) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0))
include hψ h0

theorem tendsto_two_zpow_sub (k : ℤ) :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ (k - N)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => two_zpow_pos _⟩
  have : (fun N : ℕ => (2 : ℝ) ^ (k - N)) = fun N : ℕ => 2 ^ k * (1 / 2) ^ N := by
    funext N
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
  rw [this]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul ((2 : ℝ) ^ k)

omit hψ in
/-- The `k`-th chord at `t ∈ [2ᵏ, 2ᵏ⁺¹]`. -/
theorem hasSum_rep {k : ℤ} {t : ℝ} (hkt : 2 ^ k ≤ t) (htk : t ≤ 2 ^ (k + 1)) (hψ : IsGauge ψ) :
    HasSum (fun j : ℤ => ddrop ψ j * min t (2 ^ j))
      (ψ (2 ^ k) + dslope ψ k * (t - 2 ^ k) - dinf ψ * t) := by
  set f : ℤ → ℝ := fun j => ddrop ψ j * min t (2 ^ j)
  -- shift so that index `0` is `k + 1`
  rw [← (Equiv.addRight (k + 1)).hasSum_iff]
  have hval : ψ (2 ^ k) + dslope ψ k * (t - 2 ^ k) - dinf ψ * t =
      t * (dslope ψ k - dinf ψ) + (ψ (2 ^ k) - dslope ψ k * 2 ^ k) := by ring
  rw [hval]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · -- indices `> k`
    have hterm : ∀ n : ℕ, (f ∘ Equiv.addRight (k + 1)) n = t * ddrop ψ (k + 1 + n) := by
      intro n
      simp only [Function.comp_apply, Equiv.coe_addRight, f]
      rw [min_eq_left (htk.trans (two_zpow_mono (by omega))), mul_comm]
      congr 2; ring
    simp only [hterm]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg ((two_zpow_pos k).le.trans hkt)
      (ddrop_nonneg hψ _)) _).2 ?_
    simp only [← mul_sum, tail_sum]
    exact ((tendsto_dslope hψ k).const_sub _).const_mul t
  · -- indices `≤ k`
    have hterm : ∀ n : ℕ, (f ∘ Equiv.addRight (k + 1)) (-(n + 1)) =
        ddrop ψ (k - n) * 2 ^ (k - n) := by
      intro n
      simp only [Function.comp_apply, Equiv.coe_addRight, f]
      have e : -((n : ℤ) + 1) + (k + 1) = k - n := by ring
      rw [e, min_eq_right ((two_zpow_mono (by omega)).trans hkt)]
    simp only [hterm]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (ddrop_nonneg hψ _)
      (two_zpow_pos _).le) _).2 ?_
    simp only [head_sum]
    have h1 : Tendsto (fun N : ℕ => ψ (2 ^ (k - N))) atTop (𝓝 0) :=
      h0.comp (tendsto_two_zpow_sub hψ h0 k)
    have h2 : Tendsto (fun N : ℕ => ψ (2 ^ (k - N + 1))) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => (2 : ℝ) ^ (k - N + 1)) atTop (𝓝[>] 0) := by
        have := tendsto_two_zpow_sub hψ h0 (k + 1)
        refine this.congr fun N => ?_
        congr 1; ring
      exact h0.comp this
    have := ((tendsto_const_nhds (x := ψ (2 ^ k))).add h2).sub (h1.const_mul 2)
    simpa using this.sub_const (dslope ψ k * 2 ^ k)

end

/-! ### The representation and its consequences -/

section

variable (hψ : IsGauge ψ) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0))
include hψ h0

/-- The dyadic interval containing `t > 0`. -/
theorem exists_dyadic {t : ℝ} (ht : 0 < t) : ∃ k : ℤ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) := by
  refine ⟨Int.log 2 t, ?_, ?_⟩
  · exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) ht
  · exact_mod_cast (Int.lt_zpow_succ_log_self (b := 2) (by norm_num) t).le

/-- **Representation (6)**, in `ℝ≥0∞`: for `t ∈ [2ᵏ, 2ᵏ⁺¹]`,
`c∞ t + ∑ⱼ bⱼ min(t, 2ʲ) = ψ(2ᵏ) + aₖ (t - 2ᵏ)`, the chord of `ψ`. -/
theorem rep {k : ℤ} {t : ℝ} (hkt : 2 ^ k ≤ t) (htk : t ≤ 2 ^ (k + 1)) :
    ENNReal.ofReal (dinf ψ * t) + ∑' j, ENNReal.ofReal (ddrop ψ j * min t (2 ^ j)) =
      ENNReal.ofReal (ψ (2 ^ k) + dslope ψ k * (t - 2 ^ k)) := by
  have ht0 : 0 ≤ t := (two_zpow_pos k).le.trans hkt
  have hs := hasSum_rep h0 hkt htk hψ
  have hnn : ∀ j, 0 ≤ ddrop ψ j * min t (2 ^ j) := fun j =>
    mul_nonneg (ddrop_nonneg hψ j) (le_min ht0 (two_zpow_pos j).le)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs.summable, hs.tsum_eq,
    ← ENNReal.ofReal_add (mul_nonneg (dinf_nonneg hψ) ht0) (hs.nonneg hnn)]
  congr 1; ring

/-- The chord lies below `ψ`. -/
theorem poly_le {k : ℤ} {t : ℝ} (hkt : 2 ^ k ≤ t) (htk : t ≤ 2 ^ (k + 1)) :
    ψ (2 ^ k) + dslope ψ k * (t - 2 ^ k) ≤ ψ t := by
  set x : ℝ := 2 ^ k
  have hx : 0 < x := two_zpow_pos k
  set θ := (t - x) / x
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hx.le
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one hx]; rw [two_zpow_succ] at htk; linarith
  have hy : (0:ℝ) < 2 ^ (k + 1) := two_zpow_pos _
  have h := hψ.concave.2 (show x ∈ Set.Ioi (0:ℝ) from hx) (show (2:ℝ) ^ (k + 1) ∈ Set.Ioi 0 from hy)
    (sub_nonneg.2 hθ1) hθ0 (by ring)
  have ht : (1 - θ) • x + θ • (2 : ℝ) ^ (k + 1) = t := by
    simp only [smul_eq_mul, θ]; rw [two_zpow_succ]; field_simp; ring
  rw [ht, smul_eq_mul, smul_eq_mul] at h
  have hsl : dslope ψ k * (t - x) = θ * (ψ (2 ^ (k + 1)) - ψ x) := by
    simp only [θ, dslope, x]; field_simp
  linarith

omit h0 in
/-- The chord is at least `ψ/2`. -/
theorem half_le_poly {k : ℤ} {t : ℝ} (hkt : 2 ^ k ≤ t) (htk : t ≤ 2 ^ (k + 1)) :
    ψ t / 2 ≤ ψ (2 ^ k) + dslope ψ k * (t - 2 ^ k) := by
  have hx := two_zpow_pos k
  have h1 : ψ t ≤ 2 * ψ (2 ^ k) := by
    have := hψ.two_mul_le hx
    rw [← two_zpow_succ] at this
    exact (hψ.mono (hx.trans_le hkt) htk).trans this
  have h2 : 0 ≤ dslope ψ k * (t - 2 ^ k) := mul_nonneg (dslope_nonneg hψ k) (by linarith)
  linarith

/-- The series at a knot: `c∞ 2ᵏ + ∑ⱼ bⱼ min(2ᵏ, 2ʲ) = ψ(2ᵏ)`. -/
theorem rep_knot (k : ℤ) :
    ENNReal.ofReal (dinf ψ * 2 ^ k) + ∑' j, ENNReal.ofReal (ddrop ψ j * min (2 ^ k) (2 ^ j)) =
      ENNReal.ofReal (ψ (2 ^ k)) := by
  rw [rep hψ h0 le_rfl (two_zpow_mono (by omega)), sub_self, mul_zero, add_zero]

/-- **The packing bound**: `∑_{ψ(2ᵏ) ≤ r} bₖ 2ᵏ ≤ r`. -/
theorem sum_drop_le {r : ℝ} (hr : 0 < r) :
    ∑' j, {j : ℤ | ψ (2 ^ j) ≤ r}.indicator (fun j => ENNReal.ofReal (ddrop ψ j * 2 ^ j)) j ≤
      ENNReal.ofReal r := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  classical
  set s' := s.filter fun j => ψ (2 ^ j) ≤ r
  have hs : ∑ j ∈ s, {j : ℤ | ψ (2 ^ j) ≤ r}.indicator
      (fun j => ENNReal.ofReal (ddrop ψ j * 2 ^ j)) j =
      ∑ j ∈ s', ENNReal.ofReal (ddrop ψ j * 2 ^ j) := by
    rw [Finset.sum_filter]
    exact sum_congr rfl fun j _ => by
      by_cases h : ψ (2 ^ j) ≤ r
      · rw [indicator_of_mem (show j ∈ {j : ℤ | ψ (2 ^ j) ≤ r} from h), if_pos h]
      · rw [indicator_of_notMem (show j ∉ {j : ℤ | ψ (2 ^ j) ≤ r} from h), if_neg h]
  rw [hs]
  rcases s'.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]; exact bot_le
  set m := s'.max' hne
  have hm : ψ (2 ^ m) ≤ r := (Finset.mem_filter.1 (s'.max'_mem hne)).2
  calc ∑ j ∈ s', ENNReal.ofReal (ddrop ψ j * 2 ^ j)
      = ∑ j ∈ s', ENNReal.ofReal (ddrop ψ j * min (2 ^ m) (2 ^ j)) :=
        sum_congr rfl fun j hj => by
          rw [min_eq_right (two_zpow_mono (s'.le_max' j hj))]
    _ ≤ ∑' j, ENNReal.ofReal (ddrop ψ j * min (2 ^ m) (2 ^ j)) := sum_le_tsum _
    _ ≤ ENNReal.ofReal (dinf ψ * 2 ^ m) +
        ∑' j, ENNReal.ofReal (ddrop ψ j * min (2 ^ m) (2 ^ j)) := le_add_self
    _ = ENNReal.ofReal (ψ (2 ^ m)) := rep_knot hψ h0 m
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hm

/-- **The shell estimate (8)** for the dyadic slope drops: for `0 ≤ β < 1` and `D > 0`,
`∑_{ψ(2ᵏ) ≤ D} bₖ 2ᵏ ψ(2ᵏ)^{-β} ≤ 2^β/(1 - 2^{-(1-β)}) · D^{1-β}`. -/
theorem dyadic_shell {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {D : ℝ} (hD : 0 < D) :
    ∑' j, {j : ℤ | ψ (2 ^ j) ≤ D}.indicator
        (fun j => ENNReal.ofReal (ddrop ψ j * 2 ^ j) * ENNReal.ofReal (ψ (2 ^ j) ^ (-β))) j ≤
      ENNReal.ofReal (2 ^ β / (1 - 2 ^ (-(1 - β))) * D ^ (1 - β)) :=
  shell_sum (fun j : ℤ => ψ (2 ^ j)) (fun j => hψ.pos (two_zpow_pos j))
    (fun j => ENNReal.ofReal (ddrop ψ j * 2 ^ j)) (fun r hr => sum_drop_le hψ h0 hr) hβ0 hβ1 hD

end

end GM
