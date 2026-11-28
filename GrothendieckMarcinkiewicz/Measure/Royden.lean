import GrothendieckMarcinkiewicz.Measure.AEIso

/-!
# The isomorphism theorem for subsets of `(0, ∞)`

Every measurable `A ⊆ (0, ∞)` is isomorphic modulo null sets to the interval
`T_A = [0, λ(A))` with Lebesgue measure, through the distribution map
`F_A(x) = λ(A ∩ (-∞, x])` and its generalized inverse. Consequently two measurable subsets of
`(0, ∞)` with equal measure are isomorphic (`isoTheorem_pos`). This proves the special case of
the isomorphism theorem used in Lemma 4.2 and Proposition 5.3 (formerly imported as
`Imported.IsoTheorem`).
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

/-- The generalized inverse `G(y) = inf {x ≥ 0 : y ≤ F_A(x)}`. -/
noncomputable def distInv (A : Set ℝ) (y : ℝ) : ℝ := sInf {x | 0 ≤ x ∧ y ≤ distMap A x}

section Inverse

variable (hA : A ⊆ Ioi 0) (hAm : MeasurableSet A)
include hA

theorem distInv_nonneg (y : ℝ) : 0 ≤ distInv A y := by
  unfold distInv
  rcases Set.eq_empty_or_nonempty {x | 0 ≤ x ∧ y ≤ distMap A x} with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h fun x hx => hx.1

omit hA in
theorem bddBelow_set (y : ℝ) : BddBelow {x | 0 ≤ x ∧ y ≤ distMap A x} :=
  ⟨0, fun _ hx => hx.1⟩

theorem isClosed_distInv_set (y : ℝ) : IsClosed {x | 0 ≤ x ∧ y ≤ distMap A x} :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_const (continuous_distMap hA))

/-- If the defining set is nonempty, `G(y)` belongs to it and `F(G(y)) = y` for `y > 0`. -/
theorem distMap_distInv {y : ℝ} (hy : 0 < y) (hne : {x | 0 ≤ x ∧ y ≤ distMap A x}.Nonempty) :
    distMap A (distInv A y) = y := by
  have hmem : distInv A y ∈ {x | 0 ≤ x ∧ y ≤ distMap A x} :=
    (isClosed_distInv_set hA y).csInf_mem hne (bddBelow_set y)
  refine le_antisymm ?_ hmem.2
  by_contra hlt
  push Not at hlt
  -- an intermediate point would be smaller
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hmem.1 (continuous_distMap hA).continuousOn
    ⟨by rw [distMap_eq_zero hA le_rfl]; exact hy.le, hlt.le⟩
  have hle : distInv A y ≤ x := csInf_le (bddBelow_set y) ⟨hx.1, hxy.ge⟩
  have hx' : x = distInv A y := le_antisymm hx.2 hle
  rw [hx'] at hxy; linarith

/-- Measurability of the generalized inverse. -/
theorem measurable_distInv : Measurable (distInv A) := by
  refine measurable_of_Iio fun q => ?_
  rcases le_or_gt q 0 with hq | hq
  · have : distInv A ⁻¹' Iio q = ∅ := by
      ext y; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hq.trans (distInv_nonneg hA y)
    rw [this]; exact MeasurableSet.empty
  have hset : distInv A ⁻¹' Iio q =
      (⋂ n : ℕ, {y | distMap A n < y}) ∪
        ⋃ r : ℚ, ⋃ (_ : 0 ≤ (r : ℝ) ∧ (r : ℝ) < q), {y | y ≤ distMap A r} := by
    ext y
    simp only [mem_preimage, mem_Iio, mem_union, mem_iInter, mem_ofPred_eq, mem_iUnion,
      exists_prop]
    rcases Set.eq_empty_or_nonempty {x | 0 ≤ x ∧ y ≤ distMap A x} with h | h
    · have hall : ∀ n : ℕ, distMap A n < y := fun n => by
        by_contra hn; push Not at hn
        exact (h.subset ⟨Nat.cast_nonneg n, hn⟩ : (n : ℝ) ∈ (∅ : Set ℝ))
      have h0 : distInv A y = 0 := by unfold distInv; rw [h, Real.sInf_empty]
      simp only [h0, hq, true_iff]
      exact Or.inl hall
    · unfold distInv
      rw [csInf_lt_iff (bddBelow_set y) h]
      constructor
      · rintro ⟨x, ⟨hx0, hxy⟩, hxq⟩
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hxq
        exact Or.inr ⟨r, ⟨hx0.trans hr1.le, hr2⟩, hxy.trans (distMap_mono hA hr1.le)⟩
      · rintro (hall | ⟨r, ⟨hr0, hrq⟩, hry⟩)
        · obtain ⟨x, hx0, hxy⟩ := h
          obtain ⟨n, hn⟩ := exists_nat_ge x
          exact absurd (hxy.trans (distMap_mono hA hn)) (not_le.2 (hall n))
        · exact ⟨r, ⟨hr0, hry⟩, hrq⟩
  rw [hset]
  refine (MeasurableSet.iInter fun n => measurableSet_lt measurable_const measurable_id).union
    (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_id measurable_const)

include hAm in
/-- The bad set where `F` is flat to the left is null. -/
theorem vol_flat_left :
    volume {x | x ∈ A ∧ ∃ x' < x, distMap A x' = distMap A x} = 0 := by
  -- for rational `q`, the points `x > q` of `A` with `F(x) = F(q)` form a null set
  have hq : ∀ q : ℚ, volume (A ∩ {x | (q : ℝ) < x ∧ distMap A x ≤ distMap A q}) = 0 := by
    intro q
    set U := {x | (q : ℝ) < x ∧ distMap A x ≤ distMap A q}
    -- `A ∩ (q, r]` is null for `r ∈ U`
    have hnull : ∀ r ∈ U, volume (A ∩ Ioc (q : ℝ) r) = 0 := by
      intro r hr
      have h1 : volume (A ∩ Iic r) = volume (A ∩ Iic (q : ℝ)) + volume (A ∩ Ioc (q : ℝ) r) := by
        rw [← measure_union (disjoint_left.2 fun x (hx1 : x ∈ A ∩ Iic (q : ℝ))
          (hx2 : x ∈ A ∩ Ioc (q : ℝ) r) => absurd hx2.2.1 (not_lt.2 hx1.2))
          (hAm.inter measurableSet_Ioc)]
        congr 1; ext x
        simp only [mem_inter_iff, mem_Iic, mem_union, mem_Ioc]
        constructor
        · rintro ⟨hx, hxr⟩
          by_cases hxq : x ≤ q
          · exact Or.inl ⟨hx, hxq⟩
          · exact Or.inr ⟨hx, not_le.1 hxq, hxr⟩
        · rintro (⟨hx, hxq⟩ | ⟨hx, -, hxr⟩)
          · exact ⟨hx, hxq.trans hr.1.le⟩
          · exact ⟨hx, hxr⟩
      have h2 : volume (A ∩ Iic r) ≤ volume (A ∩ Iic (q : ℝ)) := by
        rw [← ofReal_distMap hA, ← ofReal_distMap hA]; exact ENNReal.ofReal_le_ofReal hr.2
      have hfin := (vol_inter_Iic_lt_top hA (q : ℝ)).ne
      rw [h1] at h2
      exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfin (by rw [add_zero]; exact h2))
    -- cover `A ∩ U` by countably many such null sets and one point
    have hU : A ∩ U ⊆ (⋃ r : ℚ, ⋃ (_ : (r : ℝ) ∈ U), A ∩ Ioc (q : ℝ) r) ∪
        {x | ∀ r ∈ U, r ≤ x} := by
      rintro x ⟨hxA, hxU⟩
      by_cases h : ∃ r ∈ U, x < r
      · obtain ⟨r, hrU, hxr⟩ := h
        obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn hxr
        have hr'U : (r' : ℝ) ∈ U := ⟨lt_trans hxU.1 hr'1,
          (distMap_mono hA hr'2.le).trans hrU.2⟩
        exact Or.inl (mem_iUnion₂.2 ⟨r', hr'U, hxA, hxU.1, hr'1.le⟩)
      · push Not at h
        exact Or.inr h
    have hpt : {x | ∀ r ∈ U, r ≤ x} ∩ U ⊆ {sSup U} := by
      rintro x ⟨hx, hxU⟩
      have hbdd : BddAbove U := ⟨x, fun r hr => hx r hr⟩
      exact le_antisymm (le_csSup hbdd hxU) (csSup_le ⟨x, hxU⟩ hx)
    refine measure_mono_null (fun x hx => ?_) (measure_union_null
      (measure_iUnion_null fun r : ℚ => measure_iUnion_null fun (hr : (r : ℝ) ∈ U) => hnull r hr)
      (measure_mono_null hpt (measure_singleton _)))
    rcases hU hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hx.2⟩
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hq)
  obtain ⟨hxA, x', hx'x, hFx⟩ := hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx'x
  refine mem_iUnion.2 ⟨q, hxA, hq2, ?_⟩
  have h1 := distMap_mono hA hq1.le
  have h2 := distMap_mono hA hq2.le
  linarith

include hAm in
/-- `G(F(x)) = x` for almost every `x ∈ A`. -/
theorem ae_distInv_distMap : ∀ᵐ x ∂(volume.restrict A), distInv A (distMap A x) = x := by
  have hnull := vol_flat_left hA hAm
  rw [ae_restrict_iff' hAm]
  have : ∀ᵐ x ∂volume, x ∉ {x | x ∈ A ∧ ∃ x' < x, distMap A x' = distMap A x} :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [this] with x hx hxA
  have hgood : ∀ x' < x, distMap A x' < distMap A x := fun x' hx' =>
    lt_of_le_of_ne (distMap_mono hA hx'.le) fun h => hx ⟨hxA, x', hx', h⟩
  have hFpos : 0 < distMap A x := lt_of_le_of_lt (distMap_nonneg hA _) (hgood (x - 1) (by linarith))
  have hx0 : 0 ≤ x := (hA hxA).le
  have hne : {z | 0 ≤ z ∧ distMap A x ≤ distMap A z}.Nonempty := ⟨x, hx0, le_rfl⟩
  have hF := distMap_distInv hA hFpos hne
  have hle : distInv A (distMap A x) ≤ x := csInf_le (bddBelow_set _) ⟨hx0, le_rfl⟩
  rcases hle.eq_or_lt with h | h
  · exact h
  · exact absurd hF (hgood _ h).ne

include hAm in
/-- The push-forward of `λ|A` under `F_A` is `λ|[0, λ(A))`. -/
theorem map_distMap : Measure.map (distMap A) (volume.restrict A) =
    volume.restrict (tgtI (volume A)) := by
  have hFm : Measurable (distMap A) := (continuous_distMap hA).measurable
  have hcum : ∀ c, Measure.map (distMap A) (volume.restrict A) (Iic c) =
      min (ENNReal.ofReal c) (volume A) := by
    intro c
    rw [Measure.map_apply hFm measurableSet_Iic, Measure.restrict_apply (hFm measurableSet_Iic),
      inter_comm]
    exact vol_inter_distMap_le hA c
  have htgt : ∀ c, volume.restrict (tgtI (volume A)) (Iic c) = min (ENNReal.ofReal c) (volume A) :=
    fun c => by
      rw [Measure.restrict_apply measurableSet_Iic, inter_comm]; exact vol_tgtI_inter_Iic _ c
  have hfin : ∀ c, Measure.map (distMap A) (volume.restrict A) (Iic c) ≠ ∞ := fun c => by
    rw [hcum]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b hab => ?_)
  · exact ne_top_of_le_ne_top (hfin b) (measure_mono Ioc_subset_Iic_self)
  · have hIoc : Ioc a b = Iic b \ Iic a := by ext x; simp [and_comm]
    rw [hIoc, measure_sdiff (Iic_subset_Iic.2 hab.le) measurableSet_Iic.nullMeasurableSet (hfin a),
      measure_sdiff (Iic_subset_Iic.2 hab.le) measurableSet_Iic.nullMeasurableSet
        (by rw [htgt]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)),
      hcum, hcum, htgt, htgt]

end Inverse

/-- Composition of isomorphisms. -/
def AEIso.trans {α : Type*} [MeasurableSpace α] {μ ν ρ : Measure α} (e₁ : AEIso μ ν)
    (e₂ : AEIso ν ρ) : AEIso μ ρ where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  meas_to := e₂.meas_to.comp e₁.meas_to
  meas_inv := e₁.meas_inv.comp e₂.meas_inv
  map_to := by rw [← Measure.map_map e₂.meas_to e₁.meas_to, e₁.map_to, e₂.map_to]
  map_inv := by rw [← Measure.map_map e₁.meas_inv e₂.meas_inv, e₂.map_inv, e₁.map_inv]
  left_inv := by
    filter_upwards [e₁.left_inv, e₁.measurePreserving.quasiMeasurePreserving.ae e₂.left_inv]
      with x h1 h2
    simp only [Function.comp_apply, h2, h1]
  right_inv := by
    filter_upwards [e₂.right_inv, e₂.measurePreserving_inv.quasiMeasurePreserving.ae e₁.right_inv]
      with y h1 h2
    simp only [Function.comp_apply, h2, h1]

/-- Every measurable `A ⊆ (0, ∞)` is isomorphic to `[0, λ(A))`. -/
noncomputable def isoTgt (hA : A ⊆ Ioi 0) (hAm : MeasurableSet A) :
    AEIso (volume.restrict A) (volume.restrict (tgtI (volume A))) where
  toFun := distMap A
  invFun := distInv A
  meas_to := (continuous_distMap hA).measurable
  meas_inv := measurable_distInv hA
  map_to := map_distMap hA hAm
  map_inv := by
    rw [← map_distMap hA hAm, Measure.map_map (measurable_distInv hA)
      (continuous_distMap hA).measurable,
      Measure.map_congr (f := distInv A ∘ distMap A) (g := id)
        ((ae_distInv_distMap hA hAm).mono fun x hx => hx), Measure.map_id]
  left_inv := ae_distInv_distMap hA hAm
  right_inv := by
    rw [← map_distMap hA hAm, ae_map_iff (p := fun y => distMap A (distInv A y) = y)
      (continuous_distMap hA).measurable.aemeasurable
      (measurableSet_eq_fun ((continuous_distMap hA).measurable.comp (measurable_distInv hA))
        measurable_id)]
    filter_upwards [ae_distInv_distMap hA hAm] with x hx
    simp only [Function.comp_apply, hx, id]

/-- **The isomorphism theorem for subsets of `(0, ∞)`** (Royden, Chapter 15, Theorem 12, in the
case used here). -/
theorem isoTheorem_pos {A B : Set ℝ} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : A ⊆ Ioi 0) (hB : B ⊆ Ioi 0) (hAB : volume A = volume B) :
    Nonempty (AEIso (volume.restrict A) (volume.restrict B)) :=
  ⟨(isoTgt hA hAm).trans (by rw [hAB]; exact (isoTgt hB hBm).symm)⟩

end GM
