import GrothendieckMarcinkiewicz.Measure.AEIso

/-!
# The isomorphism theorem for subsets of `(0, ∞)`

Every measurable `A ⊆ (0, ∞)` is isomorphic modulo null sets to the interval
`T_A = [0, λ(A))` with Lebesgue measure, through the distribution map
`F_A(x) = λ(A ∩ (-∞, x])` and its generalized inverse. Consequently two measurable subsets of
`(0, ∞)` with equal measure are isomorphic (`isoTheorem_pos`). This proves the special case of
the imported `Imported.IsoTheorem` that is used in Lemma 4.2, Proposition 5.3 and the necessity
part of Theorem 5.5 (i).

This file: the distribution map and its push-forward.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {A : Set ℝ}

/-- The distribution map `F_A(x) = λ(A ∩ (-∞, x])`. -/
noncomputable def distMap (A : Set ℝ) (x : ℝ) : ℝ := (volume (A ∩ Iic x)).toReal

/-- The target interval `[0, λ(A))`. -/
def tgtI (m : ℝ≥0∞) : Set ℝ := {y | 0 ≤ y ∧ ENNReal.ofReal y < m}

section

variable (hA : A ⊆ Ioi 0)
include hA

theorem vol_inter_Iic_lt_top (x : ℝ) : volume (A ∩ Iic x) < ∞ := by
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (measure_Ioc_lt_top (a := 0) (b := x))
  exact ⟨hA hy.1, hy.2⟩

theorem ofReal_distMap (x : ℝ) : ENNReal.ofReal (distMap A x) = volume (A ∩ Iic x) :=
  ENNReal.ofReal_toReal (vol_inter_Iic_lt_top hA x).ne

theorem distMap_mono : Monotone (distMap A) := fun x y hxy =>
  ENNReal.toReal_mono (vol_inter_Iic_lt_top hA y).ne
    (measure_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hxy)))

theorem distMap_nonneg (x : ℝ) : 0 ≤ distMap A x := ENNReal.toReal_nonneg

theorem distMap_eq_zero {x : ℝ} (hx : x ≤ 0) : distMap A x = 0 := by
  have : A ∩ Iic x = ∅ := by
    ext y; simp only [mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false, not_and]
    intro hy hyx; exact absurd (hA hy) (not_lt.2 (hyx.trans hx))
  simp [distMap, this]

theorem distMap_sub_le {x y : ℝ} (hxy : x ≤ y) : distMap A y - distMap A x ≤ y - x := by
  have h : volume (A ∩ Iic y) ≤ volume (A ∩ Iic x) + volume (Ioc x y) := by
    calc volume (A ∩ Iic y) ≤ volume ((A ∩ Iic x) ∪ Ioc x y) := measure_mono fun z hz => by
          by_cases hzx : z ≤ x
          · exact Or.inl ⟨hz.1, hzx⟩
          · exact Or.inr ⟨not_le.1 hzx, hz.2⟩
      _ ≤ _ := measure_union_le _ _
  rw [Real.volume_Ioc, ← ofReal_distMap hA, ← ofReal_distMap hA,
    ← ENNReal.ofReal_add (distMap_nonneg hA x) (by linarith)] at h
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith [distMap_nonneg hA x])).1 h
  linarith

theorem continuous_distMap : Continuous (distMap A) := by
  refine Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with h | h
  · have h1 := distMap_sub_le hA h
    have h2 := distMap_mono hA h
    rw [abs_lt] at hy ⊢; constructor <;> linarith
  · have h1 := distMap_sub_le hA h
    have h2 := distMap_mono hA h
    rw [abs_lt] at hy ⊢; constructor <;> linarith

/-- `F_A` approaches `λ(A)`: every value below `λ(A)` is exceeded. -/
theorem exists_distMap_gt {c : ℝ} (hc : ENNReal.ofReal c < volume A) :
    ∃ x, c < distMap A x := by
  have hU : A = ⋃ n : ℕ, A ∩ Iic (n : ℝ) := by
    ext y; simp only [mem_iUnion, mem_inter_iff, mem_Iic]
    exact ⟨fun h => ⟨_, h, (exists_nat_ge y).choose_spec⟩, fun ⟨_, h, _⟩ => h⟩
  have hmono : Monotone fun n : ℕ => A ∩ Iic (n : ℝ) := fun m n hmn =>
    inter_subset_inter_right _ (Iic_subset_Iic.2 (by exact_mod_cast hmn))
  rw [hU, hmono.measure_iUnion] at hc
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hc
  refine ⟨n, ?_⟩
  rw [← ofReal_distMap hA] at hn
  by_contra hle
  exact absurd hn (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 hle)))

theorem distMap_le_vol (x : ℝ) : ENNReal.ofReal (distMap A x) ≤ volume A := by
  rw [ofReal_distMap hA]; exact measure_mono inter_subset_left

/-- Intermediate values: every `c ∈ [0, λ(A))` is a value of `F_A`. -/
theorem exists_distMap_eq {c : ℝ} (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < volume A) :
    ∃ x, 0 ≤ x ∧ distMap A x = c := by
  obtain ⟨x₀, hx₀⟩ := exists_distMap_gt hA hc
  have hx₀0 : 0 ≤ x₀ := by
    by_contra h; push Not at h
    rw [distMap_eq_zero hA h.le] at hx₀; linarith
  obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc hx₀0 (continuous_distMap hA).continuousOn
    ⟨by rw [distMap_eq_zero hA le_rfl]; exact hc0, hx₀.le⟩
  exact ⟨x, hx.1, hxc⟩

/-- The cumulative function `λ(A ∩ {F_A ≤ c}) = min(c, λ(A))`. -/
theorem vol_inter_distMap_le (c : ℝ) :
    volume (A ∩ {x | distMap A x ≤ c}) = min (ENNReal.ofReal c) (volume A) := by
  apply le_antisymm
  · refine le_min ?_ (measure_mono inter_subset_left)
    -- for every `ε > 0` with `c + ε < λ(A)`, the set lies below a point where `F_A = c + ε`
    rcases lt_or_ge c 0 with hcneg | hc0
    · have hempty : A ∩ {x | distMap A x ≤ c} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_and, not_le]
        intro _; linarith [distMap_nonneg hA x]
      rw [hempty, measure_empty]; exact bot_le
    by_cases hcm : ENNReal.ofReal c < volume A
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hεpos : (0:ℝ) < ε := hε
      have hsum : ENNReal.ofReal (c + ε) ≤ ENNReal.ofReal c + ε := by
        calc ENNReal.ofReal (c + ε) ≤ ENNReal.ofReal c + ENNReal.ofReal ε := ENNReal.ofReal_add_le
          _ = ENNReal.ofReal c + ε := by rw [ENNReal.ofReal_coe_nnreal]
      rcases lt_or_ge (ENNReal.ofReal (c + ε)) (volume A) with hlt | hge
      · obtain ⟨y, -, hy⟩ := exists_distMap_eq hA (by linarith) hlt
        calc volume (A ∩ {x | distMap A x ≤ c}) ≤ volume (A ∩ Iic y) := by
              refine measure_mono fun x (hx : x ∈ A ∩ {x | distMap A x ≤ c}) => ⟨hx.1, ?_⟩
              by_contra hxy
              simp only [mem_Iic, not_le] at hxy
              have := distMap_mono hA hxy.le
              have hx2 : distMap A x ≤ c := hx.2
              linarith
          _ = ENNReal.ofReal (c + ε) := by rw [← ofReal_distMap hA, hy]
          _ ≤ ENNReal.ofReal c + ε := hsum
      · exact (measure_mono inter_subset_left).trans (hge.trans hsum)
    · push Not at hcm
      exact (measure_mono inter_subset_left).trans hcm
  · -- lower bound
    rcases le_or_gt c 0 with hc | hc
    · rw [ENNReal.ofReal_of_nonpos hc]; simp
    by_cases hcm : ENNReal.ofReal c < volume A
    · obtain ⟨y, -, hy⟩ := exists_distMap_eq hA hc.le hcm
      calc min (ENNReal.ofReal c) (volume A) ≤ ENNReal.ofReal c := min_le_left _ _
        _ = volume (A ∩ Iic y) := by rw [← ofReal_distMap hA, hy]
        _ ≤ _ := measure_mono fun x (hx : x ∈ A ∩ Iic y) =>
            (⟨hx.1, by show distMap A x ≤ c; rw [← hy]; exact distMap_mono hA hx.2⟩ :
              x ∈ A ∩ {x | distMap A x ≤ c})
    · push Not at hcm
      refine (min_le_right _ _).trans (le_of_eq ?_)
      congr 1; symm
      refine inter_eq_left.2 fun x _ => ?_
      show distMap A x ≤ c
      have h := distMap_le_vol hA x
      have hfin : volume A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcm
      exact (ENNReal.ofReal_le_ofReal_iff hc.le).1 (h.trans hcm)

end

theorem vol_tgtI_inter_Iic (m : ℝ≥0∞) (c : ℝ) :
    volume (tgtI m ∩ Iic c) = min (ENNReal.ofReal c) m := by
  rcases le_or_gt c 0 with hc | hc
  · rw [ENNReal.ofReal_of_nonpos hc, min_eq_left (zero_le : (0:ℝ≥0∞) ≤ m), ← nonpos_iff_eq_zero]
    calc volume (tgtI m ∩ Iic c) ≤ volume (Icc (0:ℝ) 0) := measure_mono fun y hy =>
          ⟨hy.1.1, hy.2.trans hc⟩
      _ = 0 := by simp
  rcases lt_or_ge (ENNReal.ofReal c) m with hcm | hcm
  · rw [min_eq_left hcm.le]
    have : tgtI m ∩ Iic c = Icc 0 c := by
      ext y; simp only [tgtI, mem_inter_iff, mem_ofPred_eq, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h2) hcm⟩, h2⟩
    rw [this, Real.volume_Icc, sub_zero]
  · rw [min_eq_right hcm]
    have hfin : m ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcm
    have : tgtI m ∩ Iic c = Ico 0 m.toReal := by
      ext y; simp only [tgtI, mem_inter_iff, mem_ofPred_eq, mem_Iic, mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩
        exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1 hfin).1 h2⟩
      · rintro ⟨h1, h2⟩
        have h2' := (ENNReal.ofReal_lt_iff_lt_toReal h1 hfin).2 h2
        refine ⟨⟨h1, h2'⟩, ?_⟩
        by_contra hyc; push Not at hyc
        exact absurd (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hyc.le) h2') (not_lt.2 hcm)
    rw [this, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal hfin]

end GM
