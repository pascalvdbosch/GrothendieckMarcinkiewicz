import Mathlib

/-!
# Sierpiński's theorem

A measure is *non-atomic* (thesis, proof of Theorem 3.25) if every measurable set of positive
measure has a measurable subset of strictly smaller positive measure (`IsNonAtomic`).

* `exists_subset_measure_pos_le`: in a non-atomic space, every set of positive finite measure
  contains subsets of arbitrarily small positive measure (repeated halving).
* `exists_subset_measure_eq` (**Sierpiński**): a measurable set `C` of finite measure contains, for
  every `t ≤ μ(C)`, a measurable subset of measure exactly `t` (greedy exhaustion).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable (μ) in
/-- Non-atomic measures. -/
def IsNonAtomic : Prop :=
  ∀ A, MeasurableSet A → 0 < μ A → ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B < μ A

theorem exists_subset_measure_pos_le_half (hna : IsNonAtomic μ) {A : Set X} (hA : MeasurableSet A)
    (h0 : 0 < μ A) (hfin : μ A ≠ ∞) : ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B ≤ μ A / 2 := by
  obtain ⟨B, hBA, hB, hB0, hBlt⟩ := hna A hA h0
  have hBfin : μ B ≠ ∞ := (hBlt.trans_le le_top).ne
  by_cases h : μ B ≤ μ A / 2
  · exact ⟨B, hBA, hB, hB0, h⟩
  · push Not at h
    refine ⟨A \ B, sdiff_subset, hA.diff hB, ?_, ?_⟩
    · rw [measure_sdiff hBA hB.nullMeasurableSet hBfin]
      exact tsub_pos_of_lt hBlt
    · rw [measure_sdiff hBA hB.nullMeasurableSet hBfin]
      calc μ A - μ B ≤ μ A - μ A / 2 := tsub_le_tsub_left h.le _
        _ = μ A / 2 := ENNReal.sub_half hfin

/-- Subsets of arbitrarily small positive measure. -/
theorem exists_subset_measure_pos_le (hna : IsNonAtomic μ) {A : Set X} (hA : MeasurableSet A)
    (h0 : 0 < μ A) (hfin : μ A ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B ≤ ε := by
  have key : ∀ n : ℕ, ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B ≤ μ A * 2⁻¹ ^ n := by
    intro n
    induction n with
    | zero => exact ⟨A, le_rfl, hA, h0, by simp⟩
    | succ n ih =>
      obtain ⟨B, hBA, hB, hB0, hBle⟩ := ih
      obtain ⟨B', hB'B, hB', hB'0, hB'le⟩ := exists_subset_measure_pos_le_half hna hB hB0
        ((measure_mono hBA).trans_lt hfin.lt_top).ne
      refine ⟨B', hB'B.trans hBA, hB', hB'0, hB'le.trans ?_⟩
      rw [div_eq_mul_inv, pow_succ, ← mul_assoc]
      exact mul_le_mul_left hBle _
  -- `μ A / 2^n → 0`
  have hlim : Tendsto (fun n : ℕ => μ A * 2⁻¹ ^ n) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := 2⁻¹) (by norm_num)) (Or.inr hfin) (a := μ A)
    simpa using this
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨B, hBA, hB, hB0, hBle⟩ := key n
  exact ⟨B, hBA, hB, hB0, hBle.trans hn.le⟩

/-- **Sierpiński's theorem.** -/
theorem exists_subset_measure_eq (hna : IsNonAtomic μ) {C : Set X} (hC : MeasurableSet C)
    (hCfin : μ C ≠ ∞) {t : ℝ≥0∞} (ht : t ≤ μ C) : ∃ A ⊆ C, MeasurableSet A ∧ μ A = t := by
  classical
  have httop : t ≠ ∞ := (ht.trans_lt hCfin.lt_top).ne
  -- admissible additions to a set `A`
  set adm : Set X → Set (Set X) := fun A => {B | MeasurableSet B ∧ B ⊆ C \ A ∧ μ A + μ B ≤ t}
  set δ : Set X → ℝ≥0∞ := fun A => ⨆ B ∈ adm A, μ B
  have hδle : ∀ A, δ A ≤ μ C := fun A =>
    iSup₂_le fun B (hB : B ∈ adm A) => measure_mono (hB.2.1.trans sdiff_subset)
  -- greedy choice, for admissible sets `A`
  set Adm := {A : Set X // MeasurableSet A ∧ A ⊆ C ∧ μ A ≤ t}
  have hchoice : ∀ A : Adm, ∃ B, B ∈ adm A.1 ∧ δ A.1 / 2 ≤ μ B := by
    intro A
    rcases eq_or_ne (δ A.1) 0 with h0 | h0
    · exact ⟨∅, ⟨MeasurableSet.empty, empty_subset _, by simpa using A.2.2.2⟩, by
        rw [h0]; simp⟩
    · have hδfin : δ A.1 ≠ ∞ := ((hδle A.1).trans_lt hCfin.lt_top).ne
      have hlt : δ A.1 / 2 < δ A.1 := ENNReal.half_lt_self h0 hδfin
      obtain ⟨B, hB'⟩ := lt_iSup_iff.1 hlt
      obtain ⟨hB, hBlt⟩ := lt_iSup_iff.1 hB'
      exact ⟨B, hB, hBlt.le⟩
  choose B hB hBbig using hchoice
  have hstep : ∀ A : Adm, MeasurableSet (A.1 ∪ B A) ∧ A.1 ∪ B A ⊆ C ∧ μ (A.1 ∪ B A) ≤ t := by
    intro A
    obtain ⟨hBm, hBsub, hBt⟩ := hB A
    refine ⟨A.2.1.union hBm, union_subset A.2.2.1 (hBsub.trans sdiff_subset), ?_⟩
    rw [measure_union (disjoint_sdiff_right.mono_right hBsub) hBm]
    exact hBt
  let st : ℕ → Adm := fun n =>
    Nat.rec (motive := fun _ => Adm) ⟨∅, MeasurableSet.empty, empty_subset _, by simp⟩
      (fun _ A => ⟨A.1 ∪ B A, hstep A⟩) n
  set An : ℕ → Set X := fun n => (st n).1
  have hAsucc : ∀ n, An (n + 1) = An n ∪ B (st n) := fun n => rfl
  have hAmono : Monotone An := monotone_nat_of_le_succ fun n => by
    rw [hAsucc]; exact subset_union_left
  have hAmeas : ∀ n, μ (An (n + 1)) = μ (An n) + μ (B (st n)) := fun n => by
    rw [hAsucc, measure_union (disjoint_sdiff_right.mono_right (hB (st n)).2.1) (hB (st n)).1]
  set A := ⋃ n, An n
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun n => (st n).2.1
  have hAC : A ⊆ C := iUnion_subset fun n => (st n).2.2.1
  have hAt : μ A ≤ t := by
    rw [hAmono.measure_iUnion]; exact iSup_le fun n => (st n).2.2.2
  refine ⟨A, hAC, hAm, le_antisymm hAt ?_⟩
  by_contra hlt
  push Not at hlt
  -- a small set in the remainder
  have hAfin : μ A ≠ ∞ := (hAt.trans_lt httop.lt_top).ne
  have hR : 0 < μ (C \ A) := by
    rw [measure_sdiff hAC hAm.nullMeasurableSet hAfin]
    exact tsub_pos_of_lt (hlt.trans_le ht)
  obtain ⟨D, hDR, hDm, hD0, hDle⟩ := exists_subset_measure_pos_le hna (hC.diff hAm) hR
    ((measure_mono sdiff_subset).trans_lt hCfin.lt_top).ne (tsub_pos_of_lt hlt)
  -- `D` is admissible at every stage, so every greedy step adds at least `μ D / 2`
  have hDadm : ∀ n, D ∈ adm (An n) := fun n => ⟨hDm, hDR.trans (sdiff_subset_sdiff_right
    (subset_iUnion An n)), by
      calc μ (An n) + μ D ≤ μ A + (t - μ A) :=
            add_le_add (measure_mono (subset_iUnion An n)) hDle
        _ = t := add_tsub_cancel_of_le hAt⟩
  have hBlow : ∀ n, μ D / 2 ≤ μ (B (st n)) := fun n =>
    (ENNReal.div_le_div_right (le_iSup₂ (f := fun B (_ : B ∈ adm (An n)) => μ B) D (hDadm n)) 2).trans
      (hBbig (st n))
  have hgrow : ∀ N : ℕ, (N : ℝ≥0∞) * (μ D / 2) ≤ μ (An N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [hAmeas, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hBlow N)
  -- contradiction with `μ (An N) ≤ t < ∞`
  have hpos : μ D / 2 ≠ 0 := (ENNReal.half_pos hD0.ne').ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top httop hpos)
  have h1 := hgrow N
  have h2 : μ (An N) ≤ t := (st N).2.2.2
  have h3 : t < (N : ℝ≥0∞) * (μ D / 2) := by
    rwa [ENNReal.div_lt_iff (Or.inl hpos) (Or.inl (ENNReal.div_ne_top
      ((measure_mono hDR).trans_lt ((measure_mono sdiff_subset).trans_lt hCfin.lt_top)).ne
      two_ne_zero))] at hN
  exact absurd (h3.trans_le (h1.trans h2)) (lt_irrefl t)

end GM
