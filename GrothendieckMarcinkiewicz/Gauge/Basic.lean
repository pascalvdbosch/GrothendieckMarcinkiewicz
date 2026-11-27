import Mathlib

/-!
# Gauges and the dilation function

Thesis §3.2. A *gauge* is a positive concave function `ψ` on `(0, ∞)`. The thesis also allows
a finite end point `γ`; a gauge on `(0, γ)` extended constantly after `γ` is again a gauge on
`(0, ∞)`, so we work on `(0, ∞)` throughout.

* `IsGauge.monotoneOn`: a positive concave function on `(0, ∞)` is nondecreasing
  (stated without proof in the thesis, §3.2).
* `dil ψ s t = ψ (s t) / ψ t` is the function `M_ψ(s, t)` of Definition 3.28.
* `LowerGap ψ s` is condition (20): `inf_t M_ψ(s, t) > 1`.
* `thesis_lemma_3_29`: the condition does not depend on `s > 1`.
* `thesis_lemma_3_30`: under (20), `∫₀ᵗ ψ(u)/u du ≲ ψ(t)`, i.e. `1/φ ∈ M_ψ`.
-/

open Set Filter Topology MeasureTheory

namespace GM

/-- A gauge: a positive concave function on `(0, ∞)` (thesis §3.2). -/
structure IsGauge (ψ : ℝ → ℝ) : Prop where
  pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < ψ t
  concave : ConcaveOn ℝ (Ioi 0) ψ

/-- The dilation function `M_ψ(s, t) = ψ(st)/ψ(t)` (thesis, Definition 3.28). -/
noncomputable def dil (ψ : ℝ → ℝ) (s t : ℝ) : ℝ := ψ (s * t) / ψ t

/-- Condition (20) of the thesis, `inf_{t>0} M_ψ(s,t) > 1`, written with an explicit
constant: there is `α > 1` with `α ψ(t) ≤ ψ(st)` for all `t > 0`. -/
def LowerGap (ψ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ α > 1, ∀ t > 0, α * ψ t ≤ ψ (s * t)

namespace IsGauge

variable {ψ : ℝ → ℝ} (hψ : IsGauge ψ)
include hψ

/-- A positive concave function on `(0, ∞)` is nondecreasing. -/
theorem monotoneOn : MonotoneOn ψ (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_contra hcon
  push Not at hcon
  have hx0 : (0 : ℝ) < x := hx
  set d := (ψ y - ψ x) / (y - x) with hd_def
  have hd : d < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hψy := hψ.pos (lt_trans hx0 hlt)
  set z := y + ψ y / (-d) + 1 with hz_def
  have hq : 0 < ψ y / (-d) := div_pos hψy (by linarith)
  have hyz : y < z := by linarith
  have hz : z ∈ Ioi (0 : ℝ) := show (0 : ℝ) < z by linarith
  have hslope := hψ.concave.slope_anti_adjacent hx hz hlt hyz
  have hzy : 0 < z - y := by linarith
  rw [div_le_iff₀ hzy] at hslope
  have hψz : 0 < ψ z := hψ.pos (show (0:ℝ) < z by linarith)
  have hcalc : d * (z - y) = -ψ y + d := by
    have hd0 : d ≠ 0 := hd.ne
    rw [hz_def]; field_simp; ring
  rw [← hd_def] at hslope
  linarith

theorem mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : ψ s ≤ ψ t :=
  hψ.monotoneOn hs (lt_of_lt_of_le hs hst) hst

/-- Thesis, Lemma 3.29, first assertion: `M_ψ(s,t) ≥ 1` for `s ≥ 1`. -/
theorem one_le_dil {s t : ℝ} (hs : 1 ≤ s) (ht : 0 < t) : 1 ≤ dil ψ s t := by
  unfold dil
  rw [one_le_div (hψ.pos ht)]
  exact hψ.mono ht (by nlinarith)

/-- The secant estimate in the proof of Lemma 3.29: for `1 < s < s'`,
`ψ(s't) - ψ(t) ≤ (ψ(st) - ψ(t)) (s' - 1)/(s - 1)`. -/
theorem secant {s s' t : ℝ} (hs : 1 < s) (hss' : s < s') (ht : 0 < t) :
    ψ (s' * t) - ψ t ≤ (ψ (s * t) - ψ t) * ((s' - 1) / (s - 1)) := by
  have h1 : t < s * t := by nlinarith
  have h2 : s * t < s' * t := by nlinarith
  have h := hψ.concave.slope_anti_adjacent (x := t) (y := s * t) (z := s' * t)
    (show (0:ℝ) < t from ht) (show (0:ℝ) < s' * t by nlinarith) h1 h2
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
  have hs1 : 0 < s - 1 := by linarith
  rw [mul_div_assoc', le_div_iff₀ hs1]
  have key : (ψ (s' * t) - ψ (s * t)) * (s - 1) * t ≤ (ψ (s * t) - ψ t) * (s' - s) * t := by
    nlinarith
  have key' : (ψ (s' * t) - ψ (s * t)) * (s - 1) ≤ (ψ (s * t) - ψ t) * (s' - s) :=
    le_of_mul_le_mul_right key ht
  nlinarith

theorem lowerGap_iff_dil {s : ℝ} : LowerGap ψ s ↔ ∃ α > 1, ∀ t > 0, α ≤ dil ψ s t := by
  unfold LowerGap dil
  refine exists_congr fun α => and_congr_right fun _ => forall₂_congr fun t ht => ?_
  rw [le_div_iff₀ (hψ.pos ht)]

theorem lowerGap_mono {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') (h : LowerGap ψ s) :
    LowerGap ψ s' := by
  obtain ⟨α, hα, hgap⟩ := h
  exact ⟨α, hα, fun t ht => (hgap t ht).trans (hψ.mono (by positivity) (by nlinarith))⟩

theorem lowerGap_of_lt {s s' : ℝ} (hs' : 1 < s') (hs : s' < s) (h : LowerGap ψ s) :
    LowerGap ψ s' := by
  obtain ⟨α, hα, hgap⟩ := h
  have hs1 : 0 < s - 1 := by linarith
  have hs'1 : 0 < s' - 1 := by linarith
  refine ⟨1 + (α - 1) * ((s' - 1) / (s - 1)), ?_, fun t ht => ?_⟩
  · have : 0 < (α - 1) * ((s' - 1) / (s - 1)) := by
      apply mul_pos <;> [linarith; positivity]
    linarith
  · have hsec := hψ.secant hs' hs ht
    have hg := hgap t ht
    have hpt := hψ.pos ht
    -- (α - 1) ψ t ≤ ψ(st) - ψ t ≤ (ψ(s't) - ψ t) (s-1)/(s'-1)
    rw [div_eq_mul_inv] at hsec
    have hr : 0 < (s - 1) * (s' - 1)⁻¹ := by positivity
    have e1 : (α - 1) * ψ t ≤ (ψ (s' * t) - ψ t) * ((s - 1) * (s' - 1)⁻¹) := by linarith
    have e2 : (α - 1) * ψ t * ((s' - 1) * (s - 1)⁻¹) ≤ ψ (s' * t) - ψ t := by
      calc (α - 1) * ψ t * ((s' - 1) * (s - 1)⁻¹)
          ≤ (ψ (s' * t) - ψ t) * ((s - 1) * (s' - 1)⁻¹) * ((s' - 1) * (s - 1)⁻¹) :=
            mul_le_mul_of_nonneg_right e1 (by positivity)
        _ = ψ (s' * t) - ψ t := by field_simp
    rw [div_eq_mul_inv]
    nlinarith

/-- **Thesis, Lemma 3.29.** Condition (20) holds for some `s > 1` if and only if it holds for
every `s > 1`. (The thesis states the contrapositive: if `inf_t M_ψ(s,t) = 1` for some `s > 1`
then for all `s' > 1`.) -/
theorem thesis_lemma_3_29 : (∃ s > 1, LowerGap ψ s) ↔ ∀ s > 1, LowerGap ψ s := by
  constructor
  · rintro ⟨s, hs, h⟩ s' hs'
    rcases lt_or_ge s' s with hlt | hle
    · exact hψ.lowerGap_of_lt hs' hlt h
    · exact hψ.lowerGap_mono (by linarith) hle h
  · intro h
    exact ⟨2, one_lt_two, h 2 one_lt_two⟩

/-- Condition (20) in the literal form of the thesis: `inf_{t>0} M_ψ(s,t) > 1`. -/
theorem lowerGap_iff_iInf {s : ℝ} (hs : 1 ≤ s) :
    LowerGap ψ s ↔ 1 < ⨅ t : Ioi (0 : ℝ), dil ψ s t := by
  have hbdd : BddBelow (range fun t : Ioi (0 : ℝ) => dil ψ s t) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact hψ.one_le_dil hs t.2⟩
  rw [hψ.lowerGap_iff_dil]
  constructor
  · rintro ⟨α, hα, h⟩
    exact lt_of_lt_of_le hα (le_ciInf fun t => h t t.2)
  · intro h
    exact ⟨_, h, fun t ht => ciInf_le hbdd ⟨t, ht⟩⟩

/-- Thesis, Lemma 3.29, in the literal form: if `inf_t M_ψ(s,t) = 1` for some `s > 1`, then
`inf_t M_ψ(s',t) = 1` for every `s' > 1`. -/
theorem thesis_lemma_3_29' {s s' : ℝ} (hs : 1 < s) (hs' : 1 < s')
    (h : (⨅ t : Ioi (0 : ℝ), dil ψ s t) = 1) : (⨅ t : Ioi (0 : ℝ), dil ψ s' t) = 1 := by
  have hge : ∀ r, 1 ≤ r → 1 ≤ ⨅ t : Ioi (0 : ℝ), dil ψ r t := fun r hr =>
    le_ciInf fun t => hψ.one_le_dil hr t.2
  by_contra hne
  have hlt : 1 < ⨅ t : Ioi (0 : ℝ), dil ψ s' t := lt_of_le_of_ne (hge s' hs'.le) (Ne.symm hne)
  have hgap := (hψ.thesis_lemma_3_29.1 ⟨s', hs', (hψ.lowerGap_iff_iInf hs'.le).2 hlt⟩) s hs
  rw [hψ.lowerGap_iff_iInf hs.le, h] at hgap
  exact lt_irrefl _ hgap

omit hψ in
/-- Iterating condition (20): `αⁿ ψ(t / sⁿ) ≤ ψ(t)`. -/
theorem pow_mul_le_of_gap {s α : ℝ} (hs : 1 < s) (hgap : ∀ t > 0, α * ψ t ≤ ψ (s * t))
    (hα : 0 ≤ α) {t : ℝ} (ht : 0 < t) (n : ℕ) : α ^ n * ψ (t / s ^ n) ≤ ψ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn : 0 < s ^ (n + 1) := by positivity
    have h := hgap (t / s ^ (n + 1)) (by positivity)
    have : s * (t / s ^ (n + 1)) = t / s ^ n := by
      rw [pow_succ]; field_simp
    rw [this] at h
    calc α ^ (n + 1) * ψ (t / s ^ (n + 1)) = α ^ n * (α * ψ (t / s ^ (n + 1))) := by ring
      _ ≤ α ^ n * ψ (t / s ^ n) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ ψ t := ih

omit hψ in
/-- Every point of `(0, t]` lies in a block `(t / s^{n+1}, t / s^n]`. -/
theorem exists_block {s t u : ℝ} (hs : 1 < s) (hu : 0 < u) (hut : u ≤ t) :
    ∃ n : ℕ, t / s ^ (n + 1) < u ∧ u ≤ t / s ^ n := by
  have hex : ∃ n : ℕ, t / s ^ (n + 1) < u := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / u) hs
    refine ⟨n, ?_⟩
    have ht : 0 < t := lt_of_lt_of_le hu hut
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hu] at hn
    calc t < u * s ^ n := by linarith
      _ ≤ u * s ^ (n + 1) := by
        apply mul_le_mul_of_nonneg_left _ hu.le
        exact pow_le_pow_right₀ hs.le (Nat.le_succ n)
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simpa using hut
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have := Nat.find_min hex (show m < Nat.find hex by omega)
    push Not at this
    rw [hm]; exact this

/-- **Thesis, Lemma 3.30 (sufficiency).** Under condition (20) with constants `s, α`,
`∫₀ᵗ ψ(u)/u du ≤ (s-1) α/(α-1) · ψ(t)`. Since `u ↦ ψ(u)/u = 1/φ(u)` is nonincreasing, it is
its own decreasing rearrangement, so this says `‖1/φ‖_{M_ψ} ≤ (s-1)α/(α-1)`. -/
theorem thesis_lemma_3_30 {s α : ℝ} (hs : 1 < s) (hα : 1 < α)
    (hgap : ∀ t > 0, α * ψ t ≤ ψ (s * t)) {t : ℝ} (ht : 0 < t) :
    ∫⁻ u in Ioc 0 t, ENNReal.ofReal (ψ u / u) ≤
      ENNReal.ofReal ((s - 1) * α / (α - 1) * ψ t) := by
  set P : ℕ → Set ℝ := fun n => Ioc (t / s ^ (n + 1)) (t / s ^ n)
  have hcover : Ioc 0 t ⊆ ⋃ n, P n := by
    intro u hu
    obtain ⟨n, h1, h2⟩ := IsGauge.exists_block hs hu.1 hu.2
    exact mem_iUnion.2 ⟨n, h1, h2⟩
  have hpiece : ∀ n : ℕ, ∫⁻ u in P n, ENNReal.ofReal (ψ u / u) ≤
      ENNReal.ofReal ((s - 1) * ψ t * (α⁻¹) ^ n) := by
    intro n
    have hsn : 0 < s ^ n := by positivity
    have hsn1 : 0 < s ^ (n + 1) := by positivity
    have hbound : ∀ u ∈ P n, ENNReal.ofReal (ψ u / u) ≤
        ENNReal.ofReal (ψ (t / s ^ n) * (s ^ (n + 1) / t)) := by
      intro u hu
      apply ENNReal.ofReal_le_ofReal
      have hu0 : 0 < u := lt_trans (by positivity) hu.1
      rw [div_eq_mul_inv]
      apply mul_le_mul (hψ.mono hu0 hu.2) _ (inv_nonneg.2 hu0.le) (hψ.pos (by positivity)).le
      rw [inv_le_comm₀ hu0 (by positivity), inv_div]
      exact hu.1.le
    calc ∫⁻ u in P n, ENNReal.ofReal (ψ u / u)
        ≤ ∫⁻ _ in P n, ENNReal.ofReal (ψ (t / s ^ n) * (s ^ (n + 1) / t)) :=
          setLIntegral_mono measurable_const hbound
      _ = ENNReal.ofReal (ψ (t / s ^ n) * (s ^ (n + 1) / t)) *
            ENNReal.ofReal (t / s ^ n - t / s ^ (n + 1)) := by
          rw [setLIntegral_const, Real.volume_Ioc]
      _ = ENNReal.ofReal (ψ (t / s ^ n) * (s - 1)) := by
          rw [← ENNReal.ofReal_mul (by
            have := hψ.pos (show 0 < t / s ^ n by positivity); positivity)]
          congr 1
          rw [pow_succ]
          field_simp
      _ ≤ ENNReal.ofReal ((s - 1) * ψ t * (α⁻¹) ^ n) := by
          apply ENNReal.ofReal_le_ofReal
          have h := IsGauge.pow_mul_le_of_gap hs hgap (by linarith) ht n
          have hαn : 0 < α ^ n := by positivity
          have h' : ψ (t / s ^ n) ≤ ψ t * (α ^ n)⁻¹ := by
            rw [le_mul_inv_iff₀ hαn]; linarith [h, mul_comm (α ^ n) (ψ (t / s ^ n))]
          calc ψ (t / s ^ n) * (s - 1) ≤ ψ t * (α ^ n)⁻¹ * (s - 1) :=
                mul_le_mul_of_nonneg_right h' (by linarith)
            _ = (s - 1) * ψ t * (α⁻¹) ^ n := by rw [inv_pow]; ring
  have hr0 : 0 ≤ α⁻¹ := by positivity
  have hr1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hsum : Summable fun n : ℕ => (s - 1) * ψ t * (α⁻¹) ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  calc ∫⁻ u in Ioc 0 t, ENNReal.ofReal (ψ u / u)
      ≤ ∫⁻ u in ⋃ n, P n, ENNReal.ofReal (ψ u / u) := lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ u in P n, ENNReal.ofReal (ψ u / u) := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal ((s - 1) * ψ t * (α⁻¹) ^ n) := tsum_le_tsum hpiece
    _ = ENNReal.ofReal (∑' n, (s - 1) * ψ t * (α⁻¹) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by
          have := hψ.pos ht
          have : 0 ≤ s - 1 := by linarith
          positivity) hsum).symm
    _ = ENNReal.ofReal ((s - 1) * α / (α - 1) * ψ t) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        congr 1
        have : α - 1 ≠ 0 := by linarith
        field_simp

end IsGauge

end GM
