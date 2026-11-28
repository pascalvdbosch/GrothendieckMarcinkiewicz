import GrothendieckMarcinkiewicz.Measure.Royden

/-!
# The isomorphism theorem for atomless measures on `(0, ∞)`

Let `ν` be a measure on `ℝ` with `ν(-∞, 0] = 0`, `ν(-∞, x] < ∞` for every `x`, and null
singletons. The cumulative function `F(x) = ν(-∞, x]` is continuous and nondecreasing, pushes
`ν` to Lebesgue measure on `[0, ν(ℝ))`, and its generalized inverse is an inverse modulo null
sets (`isoCum`). This is the construction of `Measure/Royden.lean` (where `ν = λ|A`) for a
general measure; continuity now comes from atomlessness instead of the Lipschitz bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ν : Measure ℝ}

/-- The cumulative function `F(x) = ν(-∞, x]`. -/
noncomputable def cumF (ν : Measure ℝ) (x : ℝ) : ℝ := (ν (Iic x)).toReal

/-- The generalized inverse `G(y) = inf {x ≥ 0 : y ≤ F(x)}`. -/
noncomputable def cumInv (ν : Measure ℝ) (y : ℝ) : ℝ := sInf {x | 0 ≤ x ∧ y ≤ cumF ν x}

section

variable (h0 : ν (Iic 0) = 0) (hfin : ∀ x, ν (Iic x) ≠ ∞)
include h0 hfin

omit h0 in
theorem ofReal_cumF (x : ℝ) : ENNReal.ofReal (cumF ν x) = ν (Iic x) :=
  ENNReal.ofReal_toReal (hfin x)

omit h0 in
theorem cumF_mono : Monotone (cumF ν) := fun _x y hxy =>
  ENNReal.toReal_mono (hfin y) (measure_mono (Iic_subset_Iic.2 hxy))

omit h0 hfin in
theorem cumF_nonneg (x : ℝ) : 0 ≤ cumF ν x := ENNReal.toReal_nonneg

omit hfin in
theorem cumF_eq_zero {x : ℝ} (hx : x ≤ 0) : cumF ν x = 0 := by
  have : ν (Iic x) = 0 := measure_mono_null (Iic_subset_Iic.2 hx) h0
  simp [cumF, this]

omit h0 in
theorem cumF_sub_le {x y : ℝ} (_hxy : x ≤ y) :
    cumF ν y - cumF ν x ≤ (ν (Ioc x y)).toReal := by
  have h : ν (Iic y) ≤ ν (Iic x) + ν (Ioc x y) := by
    calc ν (Iic y) ≤ ν (Iic x ∪ Ioc x y) := measure_mono fun z hz => by
          by_cases hzx : z ≤ x
          · exact Or.inl hzx
          · exact Or.inr ⟨not_le.1 hzx, hz⟩
      _ ≤ _ := measure_union_le _ _
  have hIoc : ν (Ioc x y) ≠ ∞ := ne_top_of_le_ne_top (hfin y) (measure_mono Ioc_subset_Iic_self)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin x, hIoc⟩) h
  rw [ENNReal.toReal_add (hfin x) hIoc] at this
  unfold cumF; linarith

omit h0 in
theorem isFiniteMeasureOnCompacts_of_cum : IsFiniteMeasureOnCompacts ν := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨b, hb⟩ := hK.bddAbove
  exact lt_of_le_of_lt (measure_mono fun x hx => (hb hx : x ≤ b)) (hfin b).lt_top

theorem continuous_cumF [NullSingletonClass ν] : Continuous (cumF ν) := by
  have := isFiniteMeasureOnCompacts_of_cum hfin
  refine Metric.continuous_iff.2 fun x ε hε => ?_
  have ht := tendsto_measure_Icc ν x
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ν (Icc (x - δ) (x + δ)) < ENNReal.ofReal ε :=
    ht (gt_mem_nhds (by simpa using hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, half_pos hδ, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hkey := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have hIcc : ν (Icc (x - δ / 2) (x + δ / 2)) ≠ ∞ := (hkey.trans ENNReal.ofReal_lt_top).ne
  have hsmall : (ν (Icc (x - δ / 2) (x + δ / 2))).toReal < ε :=
    (ENNReal.toReal_lt_toReal hIcc ENNReal.ofReal_ne_top).2 hkey |>.trans_le
      (by rw [ENNReal.toReal_ofReal hε.le])
  rw [abs_lt] at hy
  rcases le_total x y with h | h
  · have h1 := cumF_sub_le hfin h
    have h2 := cumF_mono hfin h
    have h3 : (ν (Ioc x y)).toReal ≤ (ν (Icc (x - δ / 2) (x + δ / 2))).toReal :=
      ENNReal.toReal_mono hIcc (measure_mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [abs_lt]; constructor <;> linarith
  · have h1 := cumF_sub_le hfin h
    have h2 := cumF_mono hfin h
    have h3 : (ν (Ioc y x)).toReal ≤ (ν (Icc (x - δ / 2) (x + δ / 2))).toReal :=
      ENNReal.toReal_mono hIcc (measure_mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [abs_lt]; constructor <;> linarith

omit h0 in
theorem exists_cumF_gt {c : ℝ} (hc : ENNReal.ofReal c < ν univ) : ∃ x, c < cumF ν x := by
  have hU : (univ : Set ℝ) = ⋃ n : ℕ, Iic (n : ℝ) := by
    ext y; simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]
    exact exists_nat_ge y
  have hmono : Monotone fun n : ℕ => Iic (n : ℝ) := fun m n hmn =>
    Iic_subset_Iic.2 (by exact_mod_cast hmn)
  rw [hU, hmono.measure_iUnion] at hc
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hc
  refine ⟨n, ?_⟩
  rw [← ofReal_cumF hfin] at hn
  by_contra hle
  exact absurd hn (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 hle)))

omit h0 in
theorem cumF_le_univ (x : ℝ) : ENNReal.ofReal (cumF ν x) ≤ ν univ := by
  rw [ofReal_cumF hfin]; exact measure_mono (subset_univ _)

variable [NullSingletonClass ν]

theorem exists_cumF_eq {c : ℝ} (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < ν univ) :
    ∃ x, 0 ≤ x ∧ cumF ν x = c := by
  obtain ⟨x₀, hx₀⟩ := exists_cumF_gt hfin hc
  have hx₀0 : 0 ≤ x₀ := by
    by_contra h; push Not at h
    rw [cumF_eq_zero h0 h.le] at hx₀; linarith
  obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc hx₀0 (continuous_cumF h0 hfin).continuousOn
    ⟨by rw [cumF_eq_zero h0 le_rfl]; exact hc0, hx₀.le⟩
  exact ⟨x, hx.1, hxc⟩

/-- The cumulative function `ν{F ≤ c} = min(c, ν(ℝ))`. -/
theorem measure_cumF_le (c : ℝ) :
    ν {x | cumF ν x ≤ c} = min (ENNReal.ofReal c) (ν univ) := by
  apply le_antisymm
  · refine le_min ?_ (measure_mono (subset_univ _))
    rcases lt_or_ge c 0 with hcneg | hc0
    · have hempty : {x | cumF ν x ≤ c} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        linarith [cumF_nonneg (ν := ν) x]
      rw [hempty, measure_empty]; exact bot_le
    by_cases hcm : ENNReal.ofReal c < ν univ
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hεpos : (0:ℝ) < ε := hε
      have hsum : ENNReal.ofReal (c + ε) ≤ ENNReal.ofReal c + ε := by
        calc ENNReal.ofReal (c + ε) ≤ ENNReal.ofReal c + ENNReal.ofReal ε := ENNReal.ofReal_add_le
          _ = ENNReal.ofReal c + ε := by rw [ENNReal.ofReal_coe_nnreal]
      rcases lt_or_ge (ENNReal.ofReal (c + ε)) (ν univ) with hlt | hge
      · obtain ⟨y, -, hy⟩ := exists_cumF_eq h0 hfin (by linarith) hlt
        calc ν {x | cumF ν x ≤ c} ≤ ν (Iic y) := by
              refine measure_mono fun x (hx : cumF ν x ≤ c) => ?_
              by_contra hxy
              simp only [mem_Iic, not_le] at hxy
              have := cumF_mono hfin hxy.le
              linarith
          _ = ENNReal.ofReal (c + ε) := by rw [← ofReal_cumF hfin, hy]
          _ ≤ ENNReal.ofReal c + ε := hsum
      · exact (measure_mono (subset_univ _)).trans (hge.trans hsum)
    · push Not at hcm
      exact (measure_mono (subset_univ _)).trans hcm
  · rcases le_or_gt c 0 with hc | hc
    · rw [ENNReal.ofReal_of_nonpos hc]; simp
    by_cases hcm : ENNReal.ofReal c < ν univ
    · obtain ⟨y, -, hy⟩ := exists_cumF_eq h0 hfin hc.le hcm
      calc min (ENNReal.ofReal c) (ν univ) ≤ ENNReal.ofReal c := min_le_left _ _
        _ = ν (Iic y) := by rw [← ofReal_cumF hfin, hy]
        _ ≤ _ := measure_mono fun x (hx : x ≤ y) =>
            (show cumF ν x ≤ c by rw [← hy]; exact cumF_mono hfin hx)
    · push Not at hcm
      refine (min_le_right _ _).trans (le_of_eq ?_)
      congr 1; symm
      refine eq_univ_of_forall fun x => ?_
      show cumF ν x ≤ c
      exact (ENNReal.ofReal_le_ofReal_iff hc.le).1 ((cumF_le_univ hfin x).trans hcm)

omit h0 hfin [NullSingletonClass ν] in
theorem cumInv_nonneg (y : ℝ) : 0 ≤ cumInv ν y := by
  unfold cumInv
  rcases Set.eq_empty_or_nonempty {x | 0 ≤ x ∧ y ≤ cumF ν x} with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h fun x hx => hx.1

omit h0 hfin [NullSingletonClass ν] in
theorem bddBelow_cumSet (y : ℝ) : BddBelow {x | 0 ≤ x ∧ y ≤ cumF ν x} :=
  ⟨0, fun _ hx => hx.1⟩

theorem isClosed_cumSet (y : ℝ) : IsClosed {x | 0 ≤ x ∧ y ≤ cumF ν x} :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_const (continuous_cumF h0 hfin))

theorem cumF_cumInv {y : ℝ} (hy : 0 < y) (hne : {x | 0 ≤ x ∧ y ≤ cumF ν x}.Nonempty) :
    cumF ν (cumInv ν y) = y := by
  have hmem : cumInv ν y ∈ {x | 0 ≤ x ∧ y ≤ cumF ν x} :=
    (isClosed_cumSet h0 hfin y).csInf_mem hne (bddBelow_cumSet y)
  refine le_antisymm ?_ hmem.2
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hmem.1 (continuous_cumF h0 hfin).continuousOn
    ⟨by rw [cumF_eq_zero h0 le_rfl]; exact hy.le, hlt.le⟩
  have hle : cumInv ν y ≤ x := csInf_le (bddBelow_cumSet y) ⟨hx.1, hxy.ge⟩
  have hx' : x = cumInv ν y := le_antisymm hx.2 hle
  rw [hx'] at hxy; linarith

theorem measurable_cumInv : Measurable (cumInv ν) := by
  refine measurable_of_Iio fun q => ?_
  rcases le_or_gt q 0 with hq | hq
  · have : cumInv ν ⁻¹' Iio q = ∅ := by
      ext y; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hq.trans (cumInv_nonneg y)
    rw [this]; exact MeasurableSet.empty
  have hset : cumInv ν ⁻¹' Iio q =
      (⋂ n : ℕ, {y | cumF ν n < y}) ∪
        ⋃ r : ℚ, ⋃ (_ : 0 ≤ (r : ℝ) ∧ (r : ℝ) < q), {y | y ≤ cumF ν r} := by
    ext y
    simp only [mem_preimage, mem_Iio, mem_union, mem_iInter, mem_ofPred_eq, mem_iUnion,
      exists_prop]
    rcases Set.eq_empty_or_nonempty {x | 0 ≤ x ∧ y ≤ cumF ν x} with h | h
    · have hall : ∀ n : ℕ, cumF ν n < y := fun n => by
        by_contra hn; push Not at hn
        exact (h.subset ⟨Nat.cast_nonneg n, hn⟩ : (n : ℝ) ∈ (∅ : Set ℝ))
      have h0' : cumInv ν y = 0 := by unfold cumInv; rw [h, Real.sInf_empty]
      simp only [h0', hq, true_iff]
      exact Or.inl hall
    · unfold cumInv
      rw [csInf_lt_iff (bddBelow_cumSet y) h]
      constructor
      · rintro ⟨x, ⟨hx0, hxy⟩, hxq⟩
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hxq
        exact Or.inr ⟨r, ⟨hx0.trans hr1.le, hr2⟩, hxy.trans (cumF_mono hfin hr1.le)⟩
      · rintro (hall | ⟨r, ⟨hr0, hrq⟩, hry⟩)
        · obtain ⟨x, hx0, hxy⟩ := h
          obtain ⟨n, hn⟩ := exists_nat_ge x
          exact absurd (hxy.trans (cumF_mono hfin hn)) (not_le.2 (hall n))
        · exact ⟨r, ⟨hr0, hry⟩, hrq⟩
  rw [hset]
  refine (MeasurableSet.iInter fun n => measurableSet_lt measurable_const measurable_id).union
    (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_id measurable_const)

omit h0 in
/-- The points where `F` is flat to the left form a null set. -/
theorem measure_flat_left : ν {x | ∃ x' < x, cumF ν x' = cumF ν x} = 0 := by
  have hq : ∀ q : ℚ, ν {x | (q : ℝ) < x ∧ cumF ν x ≤ cumF ν q} = 0 := by
    intro q
    set U := {x | (q : ℝ) < x ∧ cumF ν x ≤ cumF ν q}
    have hnull : ∀ r ∈ U, ν (Ioc (q : ℝ) r) = 0 := by
      intro r hr
      have h1 : ν (Iic r) = ν (Iic (q : ℝ)) + ν (Ioc (q : ℝ) r) := by
        rw [← measure_union (disjoint_left.2 fun x (hx1 : x ∈ Iic (q : ℝ))
          (hx2 : x ∈ Ioc (q : ℝ) r) => absurd hx2.1 (not_lt.2 hx1)) measurableSet_Ioc,
          Iic_union_Ioc_eq_Iic hr.1.le]
      have h2 : ν (Iic r) ≤ ν (Iic (q : ℝ)) := by
        rw [← ofReal_cumF hfin, ← ofReal_cumF hfin]; exact ENNReal.ofReal_le_ofReal hr.2
      rw [h1] at h2
      exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left (hfin _)
        (by rw [add_zero]; exact h2))
    have hU : U ⊆ (⋃ r : ℚ, ⋃ (_ : (r : ℝ) ∈ U), Ioc (q : ℝ) r) ∪ {x | ∀ r ∈ U, r ≤ x} := by
      intro x hxU
      by_cases h : ∃ r ∈ U, x < r
      · obtain ⟨r, hrU, hxr⟩ := h
        obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn hxr
        have hr'U : (r' : ℝ) ∈ U := ⟨lt_trans hxU.1 hr'1,
          (cumF_mono hfin hr'2.le).trans hrU.2⟩
        exact Or.inl (mem_iUnion₂.2 ⟨r', hr'U, hxU.1, hr'1.le⟩)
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
    · exact Or.inr ⟨h, hx⟩
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hq)
  obtain ⟨x', hx'x, hFx⟩ := hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx'x
  refine mem_iUnion.2 ⟨q, hq2, ?_⟩
  have h1 := cumF_mono hfin hq1.le
  have h2 := cumF_mono hfin hq2.le
  linarith

/-- `G(F(x)) = x` for `ν`-almost every `x`. -/
theorem ae_cumInv_cumF : ∀ᵐ x ∂ν, cumInv ν (cumF ν x) = x := by
  have hnull := measure_flat_left hfin
  have hpos : ∀ᵐ x ∂ν, 0 < x := by
    rw [ae_iff]; simp only [not_lt]; exact h0
  have : ∀ᵐ x ∂ν, x ∉ {x | ∃ x' < x, cumF ν x' = cumF ν x} :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [this, hpos] with x hx hx0
  have hgood : ∀ x' < x, cumF ν x' < cumF ν x := fun x' hx' =>
    lt_of_le_of_ne (cumF_mono hfin hx'.le) fun h => hx ⟨x', hx', h⟩
  have hFpos : 0 < cumF ν x :=
    lt_of_le_of_lt (cumF_nonneg _) (hgood (x - 1) (by linarith))
  have hne : {z | 0 ≤ z ∧ cumF ν x ≤ cumF ν z}.Nonempty := ⟨x, hx0.le, le_rfl⟩
  have hF := cumF_cumInv h0 hfin hFpos hne
  have hle : cumInv ν (cumF ν x) ≤ x := csInf_le (bddBelow_cumSet _) ⟨hx0.le, le_rfl⟩
  rcases hle.eq_or_lt with h | h
  · exact h
  · exact absurd hF (hgood _ h).ne

/-- The push-forward of `ν` under `F` is Lebesgue measure on `[0, ν(ℝ))`. -/
theorem map_cumF : Measure.map (cumF ν) ν = volume.restrict (tgtI (ν univ)) := by
  have hFm : Measurable (cumF ν) := (continuous_cumF h0 hfin).measurable
  have hcum : ∀ c, Measure.map (cumF ν) ν (Iic c) = min (ENNReal.ofReal c) (ν univ) := by
    intro c
    rw [Measure.map_apply hFm measurableSet_Iic]
    exact measure_cumF_le h0 hfin c
  have htgt : ∀ c, volume.restrict (tgtI (ν univ)) (Iic c) = min (ENNReal.ofReal c) (ν univ) :=
    fun c => by
      rw [Measure.restrict_apply measurableSet_Iic, inter_comm]; exact vol_tgtI_inter_Iic _ c
  have hfin' : ∀ c, Measure.map (cumF ν) ν (Iic c) ≠ ∞ := fun c => by
    rw [hcum]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b hab => ?_)
  · exact ne_top_of_le_ne_top (hfin' b) (measure_mono Ioc_subset_Iic_self)
  · have hIoc : Ioc a b = Iic b \ Iic a := by ext x; simp [and_comm]
    rw [hIoc, measure_sdiff (Iic_subset_Iic.2 hab.le) measurableSet_Iic.nullMeasurableSet
        (hfin' a),
      measure_sdiff (Iic_subset_Iic.2 hab.le) measurableSet_Iic.nullMeasurableSet
        (by rw [htgt]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)),
      hcum, hcum, htgt, htgt]

end

/-- **Isomorphism theorem on the line**: an atomless measure on `(0, ∞)` that is finite on
every `(-∞, x]` is isomorphic modulo null sets to Lebesgue measure on `[0, ν(ℝ))`. -/
noncomputable def isoCum (h0 : ν (Iic 0) = 0) (hfin : ∀ x, ν (Iic x) ≠ ∞)
    [NullSingletonClass ν] : AEIso ν (volume.restrict (tgtI (ν univ))) where
  toFun := cumF ν
  invFun := cumInv ν
  meas_to := (continuous_cumF h0 hfin).measurable
  meas_inv := measurable_cumInv h0 hfin
  map_to := map_cumF h0 hfin
  map_inv := by
    rw [← map_cumF h0 hfin, Measure.map_map (measurable_cumInv h0 hfin)
      (continuous_cumF h0 hfin).measurable,
      Measure.map_congr (f := cumInv ν ∘ cumF ν) (g := id)
        ((ae_cumInv_cumF h0 hfin).mono fun x hx => hx), Measure.map_id]
  left_inv := ae_cumInv_cumF h0 hfin
  right_inv := by
    rw [← map_cumF h0 hfin, ae_map_iff (p := fun y => cumF ν (cumInv ν y) = y)
      (continuous_cumF h0 hfin).measurable.aemeasurable
      (measurableSet_eq_fun ((continuous_cumF h0 hfin).measurable.comp
        (measurable_cumInv h0 hfin)) measurable_id)]
    filter_upwards [ae_cumInv_cumF h0 hfin] with x hx
    simp only [hx]

end GM
