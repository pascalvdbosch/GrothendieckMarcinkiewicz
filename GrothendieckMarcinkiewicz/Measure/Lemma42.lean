import GrothendieckMarcinkiewicz.Measure.Royden
import GrothendieckMarcinkiewicz.Rearrangement.Basic

/-!
# Lemma 4.2, repaired

**Thesis, Lemma 4.2** (in the one-sided form used for Theorems 4.3 and 5.5). Let
`0 < γ ≤ ∞` and `I_γ = (0, γ)` with Lebesgue measure. For every measurable `f > 0` that is
finite a.e. and has a finite rearrangement somewhere, there is a measure-preserving
isomorphism `Φ` of `I_γ` modulo null sets with `f ≤ 2 f* ∘ Φ` a.e.

The thesis maps each band `{2ⁱ < f ≤ 2ⁱ⁺¹}` onto the band of `f*` with the same values. For
`γ = ∞` these bands may have infinite measure and need not correspond (see `FINDINGS.md`).
Here band `i` is mapped onto `[mᵢ₊₁, mᵢ)` with `mᵢ = μ{f > 2ⁱ}`, where `f* > 2ⁱ`, as long as
`mᵢ < ∞`; all remaining points (where `f ≤ 2^L`, `L` the least index with `m_L < ∞`) form
one piece of infinite measure, mapped onto `[m_L, ∞)`, where `f* > 2^{L-1}` since
`m_{L-1} = ∞`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

/-- The interval `(0, γ)` for `γ ∈ (0, ∞]`. -/
def Iγ (γ : ℝ≥0∞) : Set ℝ := {s | ENNReal.ofReal s < γ} ∩ Ioi 0

theorem measurableSet_Iγ (γ : ℝ≥0∞) : MeasurableSet (Iγ γ) :=
  (measurableSet_lt ENNReal.measurable_ofReal measurable_const).inter measurableSet_Ioi

theorem volume_Iγ (γ : ℝ≥0∞) : volume (Iγ γ) = γ := volume_ofReal_lt γ

/-- Dyadic levels `2ⁱ`. -/
noncomputable def lev (i : ℤ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ i)

theorem lev_pos (i : ℤ) : 0 < lev i := by
  unfold lev; exact ENNReal.ofReal_pos.2 (zpow_pos two_pos i)

theorem lev_lt_top (i : ℤ) : lev i < ∞ := ENNReal.ofReal_lt_top

theorem lev_succ (i : ℤ) : lev (i + 1) = 2 * lev i := by
  unfold lev
  rw [zpow_add_one₀ two_ne_zero, mul_comm, ENNReal.ofReal_mul (by norm_num)]
  simp

theorem lev_strictMono : StrictMono lev := by
  intro i j hij
  unfold lev
  exact (ENNReal.ofReal_lt_ofReal_iff (zpow_pos two_pos j)).2
    (zpow_lt_zpow_right₀ one_lt_two hij)

theorem lev_le_iff {i j : ℤ} : lev i ≤ lev j ↔ i ≤ j := lev_strictMono.le_iff_le

/-- Every `a ∈ (0, ∞)` lies in a dyadic band `(2ⁱ, 2ⁱ⁺¹]`. -/
theorem exists_band_index {a : ℝ≥0∞} (h0 : 0 < a) (htop : a < ∞) :
    ∃ i : ℤ, lev i < a ∧ a ≤ lev (i + 1) := by
  have hr : 0 < a.toReal := ENNReal.toReal_pos h0.ne' htop.ne
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hr one_lt_two
  refine ⟨n, ?_, ?_⟩
  · unfold lev
    exact (ENNReal.ofReal_lt_iff_lt_toReal (zpow_pos two_pos n).le htop.ne).2 hn1
  · unfold lev
    exact (ENNReal.le_ofReal_iff_toReal_le htop.ne (zpow_pos two_pos _).le).2 hn2

theorem exists_lev_ge {a : ℝ≥0∞} (htop : a < ∞) : ∃ i : ℤ, a ≤ lev i := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact ⟨0, bot_le⟩
  obtain ⟨i, -, h⟩ := exists_band_index (pos_iff_ne_zero.2 h0) htop
  exact ⟨i + 1, h⟩

theorem exists_lev_lt {a : ℝ≥0∞} (h0 : 0 < a) : ∃ i : ℤ, lev i < a := by
  rcases eq_or_ne a ∞ with rfl | htop
  · exact ⟨0, lev_lt_top 0⟩
  obtain ⟨i, h, -⟩ := exists_band_index h0 (lt_top_iff_ne_top.2 htop)
  exact ⟨i, h⟩

/-- Lebesgue measure on `(0, γ)`. -/
noncomputable abbrev μγ (γ : ℝ≥0∞) : Measure ℝ := volume.restrict (Iγ γ)

section

variable (γ : ℝ≥0∞) (f : ℝ → ℝ≥0∞)


/-- `mᵢ = μ{f > 2ⁱ}`. -/
noncomputable def mlev (i : ℤ) : ℝ≥0∞ := distrib (μγ γ) f (lev i)

/-- The band `{2ⁱ < f ≤ 2ⁱ⁺¹}`. -/
def band (i : ℤ) : Set ℝ := Iγ γ ∩ {x | lev i < f x ∧ f x ≤ lev (i + 1)}

/-- The target interval `[mᵢ₊₁, mᵢ)`. -/
def tgt (i : ℤ) : Set ℝ :=
  {t | mlev γ f (i + 1) ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < mlev γ f i} ∩ Ioi 0

variable {γ f}

theorem mlev_anti : Antitone (mlev γ f) := fun _ _ hij =>
  distrib_anti f (lev_le_iff.2 hij)

theorem mlev_le (i : ℤ) : mlev γ f i ≤ γ := by
  unfold mlev distrib
  rw [Measure.restrict_apply' (measurableSet_Iγ γ)]
  exact (measure_mono inter_subset_right).trans (volume_Iγ γ).le

theorem measure_restrict_Iγ {S : Set ℝ} (hS : S ⊆ Iγ γ) : (μγ γ) S = volume S := by
  rw [Measure.restrict_apply' (measurableSet_Iγ γ), inter_eq_left.2 hS]

theorem band_subset (i : ℤ) : band γ f i ⊆ Iγ γ := inter_subset_left

theorem tgt_subset (i : ℤ) : tgt γ f i ⊆ Iγ γ := fun _ ht =>
  ⟨lt_of_lt_of_le ht.1.2 (mlev_le i), ht.2⟩

theorem measurableSet_band (hf : Measurable f) (i : ℤ) : MeasurableSet (band γ f i) :=
  (measurableSet_Iγ γ).inter ((measurableSet_lt measurable_const hf).inter
    (measurableSet_le hf measurable_const))

theorem measurableSet_tgt (i : ℤ) : MeasurableSet (tgt γ f i) :=
  ((measurableSet_le measurable_const ENNReal.measurable_ofReal).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)).inter measurableSet_Ioi

theorem volume_inter_lev (j : ℤ) : volume (Iγ γ ∩ {x | lev j < f x}) = mlev γ f j := by
  rw [← measure_restrict_Iγ inter_subset_left, mlev, distrib, Measure.restrict_apply'
    (measurableSet_Iγ γ), Measure.restrict_apply' (measurableSet_Iγ γ)]
  congr 1; ext x; simp [and_comm]

theorem volume_band (hf : Measurable f) {i : ℤ} (hi : mlev γ f i < ∞) :
    volume (band γ f i) = mlev γ f i - mlev γ f (i + 1) := by
  have hsub : Iγ γ ∩ {x | lev (i + 1) < f x} ⊆ Iγ γ ∩ {x | lev i < f x} := fun x hx =>
    ⟨hx.1, lt_trans (lev_strictMono (lt_add_one i)) hx.2⟩
  have heq : band γ f i = (Iγ γ ∩ {x | lev i < f x}) \ (Iγ γ ∩ {x | lev (i + 1) < f x}) := by
    ext x; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun h => absurd h.2 (not_lt.2 h3)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, not_lt.1 fun h => h3 ⟨h1, h⟩⟩
  have hm : ∀ j, volume (Iγ γ ∩ {x | lev j < f x}) = mlev γ f j := fun j => by
    rw [← measure_restrict_Iγ inter_subset_left, mlev, distrib, Measure.restrict_apply'
      (measurableSet_Iγ γ), Measure.restrict_apply' (measurableSet_Iγ γ)]
    congr 1; ext x; simp [and_comm]
  rw [heq, measure_sdiff hsub ((measurableSet_Iγ γ).inter (measurableSet_lt measurable_const
    hf)).nullMeasurableSet, hm, hm]
  rw [hm]; exact ne_top_of_le_ne_top hi.ne (mlev_anti (by omega))

theorem volume_tgt {i : ℤ} (hi : mlev γ f i < ∞) :
    volume (tgt γ f i) = mlev γ f i - mlev γ f (i + 1) := by
  have heq : tgt γ f i = ({t : ℝ | ENNReal.ofReal t < mlev γ f i} ∩ Ioi 0) \
      ({t : ℝ | ENNReal.ofReal t < mlev γ f (i + 1)} ∩ Ioi 0) := by
    ext t; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3⟩, fun h => absurd h.1 (not_lt.2 h1)⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨⟨not_lt.1 fun h => h4 ⟨h, h3⟩, h2⟩, h3⟩
  have hsub : {t : ℝ | ENNReal.ofReal t < mlev γ f (i + 1)} ∩ Ioi 0 ⊆
      {t : ℝ | ENNReal.ofReal t < mlev γ f i} ∩ Ioi 0 := fun t ht =>
    ⟨lt_of_lt_of_le ht.1 (mlev_anti (by omega)), ht.2⟩
  rw [heq, measure_sdiff hsub ((measurableSet_lt ENNReal.measurable_ofReal
    measurable_const).inter measurableSet_Ioi).nullMeasurableSet, volume_ofReal_lt,
    volume_ofReal_lt]
  rw [volume_ofReal_lt]; exact ne_top_of_le_ne_top hi.ne (mlev_anti (by omega))

theorem lev_lt_rearr_of_mem_tgt {i : ℤ} {t : ℝ} (ht : t ∈ tgt γ f i) :
    lev i < rearr (μγ γ) f t :=
  (lt_rearr_iff f t (lev i)).2 ht.1.2

theorem disjoint_band {i j : ℤ} (hij : i ≠ j) : Disjoint (band γ f i) (band γ f j) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, hi1, hi2⟩ ⟨-, hj1, hj2⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact absurd (lt_of_lt_of_le hj1 hi2) (not_lt.2 (lev_le_iff.2 (by omega)))
  · exact absurd (lt_of_lt_of_le hi1 hj2) (not_lt.2 (lev_le_iff.2 (by omega)))

theorem disjoint_tgt {i j : ℤ} (hij : i ≠ j) : Disjoint (tgt γ f i) (tgt γ f j) := by
  rw [Set.disjoint_left]
  rintro t ⟨⟨hi1, hi2⟩, -⟩ ⟨⟨hj1, hj2⟩, -⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact absurd (lt_of_lt_of_le hj2 (mlev_anti (by omega : i + 1 ≤ j))) (not_lt.2 hi1)
  · exact absurd (lt_of_lt_of_le hi2 (mlev_anti (by omega : j + 1 ≤ i))) (not_lt.2 hj1)

/-- **Thesis, Lemma 4.2 (repaired, one-sided, all `γ ∈ (0, ∞]`).** -/
theorem thesis_lemma_4_2 (hf : Measurable f)
    (hpos : ∀ᵐ x ∂(μγ γ), 0 < f x) (hfin : ∀ᵐ x ∂(μγ γ), f x < ∞)
    (hr : ∃ t > 0, rearr (μγ γ) f t < ∞) :
    ∃ e : AEIso (μγ γ) (μγ γ), ∀ᵐ x ∂(μγ γ), f x ≤ 2 * rearr (μγ γ) f (e.toFun x) := by
  classical
  -- some `mᵢ` is finite
  have hsome : ∃ j, mlev γ f j < ∞ := by
    obtain ⟨t, ht, hrt⟩ := hr
    obtain ⟨j, hj⟩ := exists_lev_ge hrt
    exact ⟨j, lt_of_le_of_lt (distrib_anti f hj |>.trans (distrib_rearr_le f t))
      ENNReal.ofReal_lt_top⟩
  -- `mᵢ → 0`
  have hzero : Tendsto (mlev γ f) atTop (𝓝 0) := by
    obtain ⟨j, hj⟩ := hsome
    have h := tendsto_measure_iInter_atTop (μ := (μγ γ)) (s := fun i : ℤ => {x | lev i < f x})
      (fun i => (measurableSet_lt measurable_const hf).nullMeasurableSet)
      (fun i k hik x (hx : lev k < f x) => lt_of_le_of_lt (lev_le_iff.2 hik) hx) ⟨j, hj.ne⟩
    have hI : (μγ γ) (⋂ i : ℤ, {x | lev i < f x}) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hfin)
      simp only [mem_iInter, mem_ofPred_eq] at hx
      simp only [mem_ofPred_eq, not_lt, top_le_iff]
      by_contra hne
      obtain ⟨i, hi⟩ := exists_lev_ge (lt_top_iff_ne_top.2 hne)
      exact absurd (hx i) (not_lt.2 hi)
    rw [hI] at h
    exact h
  have hsmall : ∀ t : ℝ, 0 < t → ∃ j, mlev γ f j ≤ ENNReal.ofReal t := by
    intro t ht
    obtain ⟨j, hj⟩ := (hzero.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 ht))).exists
    exact ⟨j, hj.le⟩
  -- the pieces
  set A : Option ℤ → Set ℝ := fun o => match o with
    | some i => if mlev γ f i < ∞ then band γ f i else ∅
    | none => Iγ γ \ ⋃ i, (if mlev γ f i < ∞ then band γ f i else ∅) with hAdef
  set B : Option ℤ → Set ℝ := fun o => match o with
    | some i => if mlev γ f i < ∞ then tgt γ f i else ∅
    | none => Iγ γ \ ⋃ i, (if mlev γ f i < ∞ then tgt γ f i else ∅) with hBdef
  have hAsub : ∀ i, (if mlev γ f i < ∞ then band γ f i else ∅) ⊆ Iγ γ := fun i => by
    split_ifs; exacts [band_subset i, empty_subset _]
  have hBsub : ∀ i, (if mlev γ f i < ∞ then tgt γ f i else ∅) ⊆ Iγ γ := fun i => by
    split_ifs; exacts [tgt_subset i, empty_subset _]
  have hAm : ∀ o, MeasurableSet (A o) := by
    rintro (_ | i)
    · exact (measurableSet_Iγ γ).diff (MeasurableSet.iUnion fun i => by
        split_ifs; exacts [measurableSet_band hf i, MeasurableSet.empty])
    · show MeasurableSet (if _ then _ else _); split_ifs
      exacts [measurableSet_band hf i, MeasurableSet.empty]
  have hBm : ∀ o, MeasurableSet (B o) := by
    rintro (_ | i)
    · exact (measurableSet_Iγ γ).diff (MeasurableSet.iUnion fun i => by
        split_ifs; exacts [measurableSet_tgt i, MeasurableSet.empty])
    · show MeasurableSet (if _ then _ else _); split_ifs
      exacts [measurableSet_tgt i, MeasurableSet.empty]
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact disjoint_sdiff_left.mono_right (subset_iUnion
        (fun i => if mlev γ f i < ∞ then band γ f i else ∅) j)
    · exact (disjoint_sdiff_left.mono_right (subset_iUnion
        (fun i => if mlev γ f i < ∞ then band γ f i else ∅) i)).symm
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      show Disjoint (if _ then _ else _) (if _ then _ else _)
      split_ifs
      · exact disjoint_band hij'
      all_goals simp
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact disjoint_sdiff_left.mono_right (subset_iUnion
        (fun i => if mlev γ f i < ∞ then tgt γ f i else ∅) j)
    · exact (disjoint_sdiff_left.mono_right (subset_iUnion
        (fun i => if mlev γ f i < ∞ then tgt γ f i else ∅) i)).symm
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      show Disjoint (if _ then _ else _) (if _ then _ else _)
      split_ifs
      · exact disjoint_tgt hij'
      all_goals simp
  have hAU : (⋃ o, A o) = Iγ γ := by
    rw [iUnion_option]
    exact sdiff_union_of_subset (iUnion_subset hAsub)
  have hBU : (⋃ o, B o) = Iγ γ := by
    rw [iUnion_option]
    exact sdiff_union_of_subset (iUnion_subset hBsub)
  -- the rest pieces: equal volumes, and the inequality there
  have key : volume (A none) = volume (B none) ∧
      ∀ᵐ x ∂(volume.restrict (A none)), ∀ t ∈ B none, f x ≤ 2 * rearr (μγ γ) f t := by
    by_cases hall : ∀ i, mlev γ f i < ∞
    · ---------------- all `mᵢ` finite: both rest pieces are null
      have hA0 : volume (A none) = 0 := by
        rw [← measure_restrict_Iγ sdiff_subset]
        refine measure_mono_null (fun x hx => ?_) (ae_iff.1 (hpos.and hfin))
        rintro ⟨h0, htop⟩
        obtain ⟨i, hi1, hi2⟩ := exists_band_index h0 htop
        exact hx.2 (mem_iUnion.2 ⟨i, by rw [if_pos (hall i)]; exact ⟨hx.1, hi1, hi2⟩⟩)
      have hB0 : B none = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro t ⟨ht, hnot⟩
        apply hnot
        have hγ : (μγ γ) {x | 0 < f x} = γ := by
          rw [measure_congr (ae_eq_univ.2 hpos), Measure.restrict_apply_univ, volume_Iγ]
        have hup : (μγ γ) {x | 0 < f x} = ⨆ n : ℕ, mlev γ f (-(n : ℤ)) := by
          have hU : {x | 0 < f x} = ⋃ n : ℕ, {x | lev (-(n : ℤ)) < f x} := by
            ext x
            simp only [mem_ofPred_eq, mem_iUnion]
            constructor
            · intro hx
              obtain ⟨i, hi⟩ := exists_lev_lt hx
              exact ⟨i.natAbs, lt_of_le_of_lt (lev_le_iff.2 (by omega)) hi⟩
            · rintro ⟨n, hn⟩; exact lt_of_le_of_lt bot_le hn
          rw [hU, Monotone.measure_iUnion]
          · rfl
          · intro n k hnk x hx
            exact lt_of_le_of_lt (lev_le_iff.2 (by omega)) hx
        have hlt : ENNReal.ofReal t < ⨆ n : ℕ, mlev γ f (-(n : ℤ)) := by
          rw [← hup, hγ]; exact ht.1
        obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
        obtain ⟨j, hj⟩ := hsmall t ht.2
        obtain ⟨i, hi, himax⟩ := Int.exists_greatest_of_bdd
          (P := fun i => ENNReal.ofReal t < mlev γ f i) ⟨j, fun z hz => by
            by_contra hzj
            exact absurd (lt_of_lt_of_le hz (mlev_anti (by omega : j ≤ z))) (not_lt.2 hj)⟩
          ⟨_, hn⟩
        refine mem_iUnion.2 ⟨i, ?_⟩
        rw [if_pos (hall i)]
        exact ⟨⟨not_lt.1 fun h => absurd (himax (i + 1) h) (by omega), hi⟩, ht.2⟩
      refine ⟨by rw [hA0, hB0, measure_empty], ?_⟩
      rw [Measure.restrict_eq_zero.2 hA0]; simp
    · ---------------- some `mᵢ = ∞`: both rest pieces have infinite measure
      push Not at hall
      obtain ⟨i0, hi0⟩ := hall
      have hi0' : mlev γ f i0 = ∞ := top_le_iff.1 hi0
      obtain ⟨L, hL, hLmin⟩ := Int.exists_least_of_bdd (P := fun i => mlev γ f i < ∞)
        ⟨i0, fun z hz => by
          by_contra h
          exact absurd (hi0' ▸ mlev_anti (by omega : z ≤ i0)) (not_le.2 hz)⟩ hsome
      have hL1 : mlev γ f (L - 1) = ∞ := by
        by_contra h
        have := hLmin (L - 1) (lt_top_iff_ne_top.2 h)
        omega
      have hγ : γ = ∞ := top_le_iff.1 (hL1 ▸ mlev_le (L - 1))
      have hfin_i : ∀ i, mlev γ f i < ∞ → L ≤ i := fun i hi => hLmin i hi
      constructor
      · -- volumes
        have hA : volume (A none) = ∞ := by
          have hsub : band γ f (L - 1) ⊆ A none := by
            intro x hx
            refine ⟨band_subset _ hx, fun hU => ?_⟩
            obtain ⟨i, hi⟩ := mem_iUnion.1 hU
            split_ifs at hi with hmi
            · have hne : L - 1 ≠ i := fun h => by have := hfin_i i hmi; omega
              exact (disjoint_band hne).le_bot ⟨hx, hi⟩
            · exact hi
          have hcover : Iγ γ ∩ {x | lev (L - 1) < f x} ⊆
              band γ f (L - 1) ∪ (Iγ γ ∩ {x | lev L < f x}) := by
            rintro x ⟨hx, hlt⟩
            by_cases h : f x ≤ lev L
            · left; exact ⟨hx, hlt, by rw [sub_add_cancel]; exact h⟩
            · right; exact ⟨hx, not_le.1 h⟩
          have h1 := (measure_mono (μ := volume) hcover).trans (measure_union_le _ _)
          rw [volume_inter_lev, volume_inter_lev, hL1, top_le_iff] at h1
          refine top_le_iff.1 (le_trans ?_ (measure_mono hsub))
          by_contra hlt
          push Not at hlt
          exact absurd h1 (ENNReal.add_lt_top.2 ⟨hlt, hL⟩).ne
        have hB : volume (B none) = ∞ := by
          have hsub : Ioi (mlev γ f L).toReal ⊆ B none := by
            intro t ht
            have ht0 : 0 < t := lt_of_le_of_lt ENNReal.toReal_nonneg ht
            have hlt : mlev γ f L < ENNReal.ofReal t :=
              (ENNReal.lt_ofReal_iff_toReal_lt hL.ne).2 ht
            refine ⟨⟨by rw [hγ]; exact ENNReal.ofReal_lt_top, ht0⟩, fun hU => ?_⟩
            obtain ⟨i, hi⟩ := mem_iUnion.1 hU
            split_ifs at hi with hmi
            · exact absurd (lt_trans hlt (lt_of_lt_of_le hi.1.2 le_rfl))
                (not_lt.2 (mlev_anti (hfin_i i hmi)))
            · exact hi
          exact top_le_iff.1 ((Real.volume_Ioi).symm.le.trans (measure_mono hsub))
        rw [hA, hB]
      · -- the inequality on the rest piece
        have hae : ∀ᵐ x ∂(volume.restrict (A none)), 0 < f x ∧ f x < ∞ :=
          ae_restrict_of_ae_restrict_of_subset sdiff_subset (hpos.and hfin)
        filter_upwards [hae, ae_restrict_mem (hAm none)] with x hx hxA t ht
        have hfx : f x ≤ lev L := by
          by_contra hlt
          push Not at hlt
          obtain ⟨i, hi1, hi2⟩ := exists_band_index hx.1 hx.2
          have hLi : L ≤ i := by
            have := lt_of_lt_of_le hlt hi2
            have := lev_strictMono.lt_iff_lt.1 this
            omega
          have hmi : mlev γ f i < ∞ := lt_of_le_of_lt (mlev_anti hLi) hL
          exact hxA.2 (mem_iUnion.2 ⟨i, by rw [if_pos hmi]; exact ⟨hxA.1, hi1, hi2⟩⟩)
        have hrt : lev (L - 1) < rearr (μγ γ) f t :=
          (lt_rearr_iff f t _).2 (by rw [mlev] at hL1; rw [hL1]; exact ENNReal.ofReal_lt_top)
        calc f x ≤ lev L := hfx
          _ = 2 * lev (L - 1) := by rw [← lev_succ, sub_add_cancel]
          _ ≤ 2 * rearr (μγ γ) f t := by gcongr
  have hvol : ∀ o, volume (A o) = volume (B o) := by
    rintro (_ | i)
    · exact key.1
    · show volume (if _ then _ else _) = volume (if _ then _ else _)
      split_ifs with h
      · exact (volume_band hf h).trans (volume_tgt h).symm
      · rfl
  have hAp : ∀ o, A o ⊆ Ioi 0 := fun o x hx =>
    (show x ∈ Iγ γ from hAU ▸ mem_iUnion.2 ⟨o, hx⟩).2
  have hBp : ∀ o, B o ⊆ Ioi 0 := fun o x hx =>
    (show x ∈ Iγ γ from hBU ▸ mem_iUnion.2 ⟨o, hx⟩).2
  let e : ∀ o, AEIso (volume.restrict (A o)) (volume.restrict (B o)) := fun o =>
    Classical.choice (isoTheorem_pos (hAm o) (hBm o) (hAp o) (hBp o) (hvol o))
  obtain ⟨E, hE⟩ := AEIso.exists_glue A B hAm hBm hAd hBd e
  refine ⟨E.congr (by rw [hAU]) (by rw [hBU]), ?_⟩
  rw [AEIso.congr_toFun]
  have hμ : ae (μγ γ) = ae (Measure.sum fun o => volume.restrict (A o)) := by
    rw [← Measure.restrict_iUnion hAd hAm, hAU]
  show Filter.Eventually _ (ae (μγ γ))
  rw [hμ, Measure.ae_sum_iff]
  rintro (_ | i)
  · filter_upwards [hE none, AEIso.ae_mem (hBm none) (e none), key.2] with x h1 h2 h3
    rw [h1]; exact h3 _ h2
  · filter_upwards [hE (some i), AEIso.ae_mem (hBm (some i)) (e (some i)),
      ae_restrict_mem (hAm (some i))] with x h1 h2 h3
    rw [h1]
    change _ ∈ (if mlev γ f i < ∞ then tgt γ f i else ∅) at h2
    change x ∈ (if mlev γ f i < ∞ then band γ f i else ∅) at h3
    split_ifs at h2 h3 with hi
    · calc f x ≤ lev (i + 1) := h3.2.2
        _ = 2 * lev i := lev_succ i
        _ ≤ 2 * rearr (μγ γ) f _ := by gcongr; exact (lev_lt_rearr_of_mem_tgt h2).le
    · exact absurd h3 (notMem_empty x)

end

end GM
