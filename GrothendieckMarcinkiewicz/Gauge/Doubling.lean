import GrothendieckMarcinkiewicz.Gauge.Basic

/-!
# Endpoint doubling gaps and lower power estimates

* `thesis_lemma_3_32`: condition (20) is equivalent to the two endpoint conditions (21),
  `liminf_{t↓0} M_ψ(s,t) > 1` and `liminf_{t→∞} M_ψ(s,t) > 1`.
* `lowerPower_of_lowerGap`, `lowerGap_of_lowerPower`: condition (20) is equivalent to a lower
  power estimate `ψ(ut) ≥ c u^p ψ(t)` for `u ≥ 1` with `p > 0`. The research notes use the
  power form throughout ("lower power estimate", "lower doubling gap").
-/

open Set Filter Topology

namespace GM

/-- Condition (21) at zero: `liminf_{t↓0} M_ψ(s,t) > 1`, with an explicit constant. -/
def LowerGapAtZero (ψ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ α > 1, ∀ᶠ t in 𝓝[>] (0 : ℝ), α ≤ dil ψ s t

/-- Condition (21) at infinity: `liminf_{t→∞} M_ψ(s,t) > 1`, with an explicit constant. -/
def LowerGapAtTop (ψ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ α > 1, ∀ᶠ t in atTop, α ≤ dil ψ s t

/-- A lower power estimate with exponent `p > 0`. -/
def LowerPower (ψ : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ c > 0, ∀ t > 0, ∀ u ≥ 1, c * u ^ p * ψ t ≤ ψ (u * t)

namespace IsGauge

variable {ψ : ℝ → ℝ} (hψ : IsGauge ψ)
include hψ

theorem continuousOn : ContinuousOn ψ (Ioi 0) :=
  hψ.concave.continuousOn isOpen_Ioi

/-- If `ψ(st) = ψ(t)` for some `s > 1`, the gauge is constant on `[t, ∞)`. -/
theorem const_of_dil_eq_one {s t : ℝ} (hs : 1 < s) (ht : 0 < t) (h : ψ (s * t) = ψ t) :
    ∀ u ≥ t, ψ u = ψ t := by
  intro u hu
  have hst : t < s * t := by nlinarith
  apply le_antisymm _ (hψ.mono ht hu)
  rcases le_or_gt u (s * t) with hle | hlt
  · rw [← h]; exact hψ.mono (lt_of_lt_of_le ht hu) hle
  · have hslope := hψ.concave.slope_anti_adjacent (x := t) (y := s * t) (z := u)
      (show (0:ℝ) < t from ht) (show (0:ℝ) < u by linarith) hst hlt
    rw [h, sub_self, zero_div] at hslope
    have : ψ u - ψ t ≤ 0 := by
      have hpos : 0 < u - s * t := by linarith
      have := (div_nonpos_iff.mp hslope)
      rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    linarith

/-- Under the gap at infinity, `M_ψ(s,t) > 1` for every `t > 0`. -/
theorem one_lt_dil {s t : ℝ} (hs : 1 < s) (ht : 0 < t) (htop : LowerGapAtTop ψ s) :
    1 < dil ψ s t := by
  rcases (hψ.one_le_dil hs.le ht).eq_or_lt with heq | hlt
  · exfalso
    have hflat : ψ (s * t) = ψ t := by
      unfold dil at heq
      field_simp [(hψ.pos ht).ne'] at heq
      linarith
    obtain ⟨α, hα, hev⟩ := htop
    obtain ⟨u, hu⟩ := (hev.and (eventually_ge_atTop t)).exists
    have h1 := hψ.const_of_dil_eq_one hs ht hflat u hu.2
    have h2 := hψ.const_of_dil_eq_one hs ht hflat (s * u) (by nlinarith [hu.2])
    have : dil ψ s u = 1 := by
      unfold dil; rw [h1, h2, div_self (hψ.pos ht).ne']
    linarith [hu.1]
  · exact hlt

/-- **Thesis, Lemma 3.32** (for `γ = ∞`). Condition (20) holds at `s > 1` if and only if
both endpoint conditions (21) hold at `s`. -/
theorem thesis_lemma_3_32 {s : ℝ} (hs : 1 < s) :
    LowerGap ψ s ↔ LowerGapAtZero ψ s ∧ LowerGapAtTop ψ s := by
  constructor
  · intro h
    obtain ⟨α, hα, hall⟩ := hψ.lowerGap_iff_dil.1 h
    exact ⟨⟨α, hα, eventually_nhdsWithin_of_forall fun t ht => hall t ht⟩,
      ⟨α, hα, eventually_atTop.2 ⟨1, fun t ht => hall t (by linarith)⟩⟩⟩
  · rintro ⟨⟨α₀, hα₀, h₀⟩, htop⟩
    have htop' := htop
    obtain ⟨α₁, hα₁, h₁⟩ := htop
    obtain ⟨a, ha, hA⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h₀
    have ha0 : 0 < a := ha
    replace hA : ∀ t, 0 < t → t < a → α₀ ≤ dil ψ s t := fun t h1 h2 => hA ⟨h1, h2⟩
    obtain ⟨b, hB⟩ := eventually_atTop.1 h₁
    -- the compact middle part `[a/2, b]`
    have hcont : ContinuousOn (fun t => dil ψ s t) (Icc (a / 2) (max b a)) := by
      have h1 : ContinuousOn ψ (Icc (a / 2) (max b a)) :=
        hψ.continuousOn.mono fun t ht => lt_of_lt_of_le (half_pos ha0) ht.1
      have h2 : ContinuousOn (fun t => ψ (s * t)) (Icc (a / 2) (max b a)) :=
        hψ.continuousOn.comp (continuousOn_const.mul continuousOn_id)
          fun t ht => show 0 < s * t from mul_pos (by linarith) (lt_of_lt_of_le (half_pos ha0) ht.1)
      exact h2.div h1 fun t ht => (hψ.pos (lt_of_lt_of_le (half_pos ha0) ht.1)).ne'
    obtain ⟨m, hm, hmle⟩ := (isCompact_Icc (a := a / 2) (b := max b a)).exists_forall_le' hcont
      (a := 1) fun t ht => hψ.one_lt_dil hs (lt_of_lt_of_le (half_pos ha0) ht.1) htop'
    refine hψ.lowerGap_iff_dil.2 ⟨min α₀ (min α₁ m), lt_min hα₀ (lt_min hα₁ hm), fun t ht => ?_⟩
    rcases lt_or_ge t a with hta | hta
    · exact (min_le_left _ _).trans (hA t ht hta)
    rcases le_or_gt t (max b a) with htb | htb
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (hmle t ⟨by linarith, htb⟩))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (hB t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) htb))))

omit hψ in
/-- Forward iteration of condition (20): `αⁿ ψ(t) ≤ ψ(sⁿ t)`. -/
theorem pow_mul_le_dilate {s α : ℝ} (hgap : ∀ t > 0, α * ψ t ≤ ψ (s * t)) (hα : 0 ≤ α)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (n : ℕ) : α ^ n * ψ t ≤ ψ (s ^ n * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc α ^ (n + 1) * ψ t = α * (α ^ n * ψ t) := by ring
      _ ≤ α * ψ (s ^ n * t) := mul_le_mul_of_nonneg_left ih hα
      _ ≤ ψ (s * (s ^ n * t)) := hgap _ (by positivity)
      _ = ψ (s ^ (n + 1) * t) := by rw [pow_succ]; ring_nf

/-- Condition (20) gives a lower power estimate with exponent `log α / log s`. -/
theorem lowerPower_of_lowerGap {s α : ℝ} (hs : 1 < s) (hα : 1 < α)
    (hgap : ∀ t > 0, α * ψ t ≤ ψ (s * t)) : LowerPower ψ (Real.log α / Real.log s) := by
  set p := Real.log α / Real.log s
  have hls : 0 < Real.log s := Real.log_pos hs
  have hsp : s ^ p = α := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm, div_mul_cancel₀ _ hls.ne',
      Real.exp_log (by linarith)]
  have hp : 0 ≤ p := div_nonneg (Real.log_pos hα).le hls.le
  refine ⟨α⁻¹, by positivity, fun t ht u hu => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hu hs
  have hu0 : 0 < u := by linarith
  -- `u^p < (s^(n+1))^p = α^(n+1)`
  have hup : u ^ p ≤ α ^ (n + 1) := by
    calc u ^ p ≤ (s ^ (n + 1)) ^ p := Real.rpow_le_rpow hu0.le hn2.le hp
      _ = (s ^ p) ^ (n + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm,
          Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ = α ^ (n + 1) := by rw [hsp]
  have hψt := hψ.pos ht
  calc α⁻¹ * u ^ p * ψ t ≤ α⁻¹ * α ^ (n + 1) * ψ t := by gcongr
    _ = α ^ n * ψ t := by rw [pow_succ]; field_simp
    _ ≤ ψ (s ^ n * t) := IsGauge.pow_mul_le_dilate hgap (by linarith) (by linarith) ht n
    _ ≤ ψ (u * t) := hψ.mono (by positivity) (by nlinarith)

/-- A lower power estimate with `p > 0` gives condition (20) at every large `s`. -/
theorem lowerGap_of_lowerPower {p : ℝ} (hp : 0 < p) (h : LowerPower ψ p) :
    ∃ s > 1, LowerGap ψ s := by
  obtain ⟨c, hc, hpow⟩ := h
  -- choose `s ≥ 1` with `c s^p ≥ 2`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, 2 / c < s ^ p ∧ 1 < s := by
    have : Tendsto (fun s : ℝ => s ^ p) atTop atTop := tendsto_rpow_atTop hp
    obtain ⟨s, hs⟩ := ((this.eventually_gt_atTop (2 / c)).and (eventually_gt_atTop 1)).exists
    exact ⟨s, hs⟩
  refine ⟨s, hs.2, 2, one_lt_two, fun t ht => ?_⟩
  have := hpow t ht s hs.2.le
  have h2 : 2 ≤ c * s ^ p := by
    have := hs.1; rw [div_lt_iff₀ hc] at this; linarith
  nlinarith [hψ.pos ht]

/-- Condition (20) is equivalent to a lower power estimate with a positive exponent. -/
theorem lowerGap_iff_lowerPower :
    (∃ s > 1, LowerGap ψ s) ↔ ∃ p > 0, LowerPower ψ p := by
  constructor
  · rintro ⟨s, hs, α, hα, hgap⟩
    exact ⟨_, div_pos (Real.log_pos hα) (Real.log_pos hs), hψ.lowerPower_of_lowerGap hs hα hgap⟩
  · rintro ⟨p, hp, h⟩
    exact hψ.lowerGap_of_lowerPower hp h

end IsGauge

end GM
