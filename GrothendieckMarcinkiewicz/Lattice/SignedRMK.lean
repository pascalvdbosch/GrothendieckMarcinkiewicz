import GrothendieckMarcinkiewicz.Lattice.GrothendieckCriterion

/-!
# Regular signed measures: Theorem 2.19, Lemma 2.23, Theorem 2.24 (ii)

For `K` compact Hausdorff (Borel σ-algebra):

* **Theorem 2.19 (Riesz–Markov–Kakutani, signed)** (`thesis_theorem_2_19`): every `ν ∈ C(K)'` is
  `f ↦ ∫ f dμ₁ - ∫ f dμ₂` for finite regular mutually singular measures `μ₁, μ₂` (the Jordan
  decomposition of the regular signed measure of `ν`), and `‖ν‖ = μ₁(K) + μ₂(K)`. The measures are
  the Riesz measures of `ν⁺` and `ν⁻` (in the dual lattice `LDual`); singularity comes from
  `ν⁺ ⊓ ν⁻ = 0` and Borel–Cantelli.
* `rcaPos ν`, `rcaNeg ν`, `rcaSet ν A = μ₁(A) - μ₂(A)`: the chosen Jordan parts and the signed
  measure of `ν`.
* **Lemma 2.23** (`thesis_lemma_2_23_i`, `thesis_lemma_2_23_ii`).
* **Theorem 2.24, (ii) ⇔ (iii)** (`thesis_theorem_2_24_ii_iff_iii`), hence (i) ⇔ (ii) with
  `thesis_theorem_2_24`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace GM

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [BorelSpace K]

/-- **Thesis, Theorem 2.19 (signed Riesz–Markov–Kakutani).** -/
theorem thesis_theorem_2_19 (ν : StrongDual ℝ C(K, ℝ)) :
    ∃ μ₁ μ₂ : Measure K, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
      μ₁ ⟂ₘ μ₂ ∧ (∀ f : C(K, ℝ), ν f = (∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂) ∧
      ‖ν‖ = μ₁.real univ + μ₂.real univ := by
  set w := LDual.ofDual ν
  obtain ⟨μ₁, h1fin, h1reg, h1rep⟩ := exists_regular_rep (LDual.toDual w⁺) (posPart_nonneg w)
  obtain ⟨μ₂, h2fin, h2reg, h2rep⟩ := exists_regular_rep (LDual.toDual w⁻) (negPart_nonneg w)
  haveI := h1fin
  haveI := h2fin
  have hsplit : ∀ f, ν f = w⁺ f - w⁻ f := fun f => by
    have := congrArg (fun φ : LDual C(K, ℝ) => φ f) (posPart_sub_negPart w)
    simp only [LDual.sub_apply] at this
    exact this.symm
  have hone : ∀ (μ : Measure K) [IsFiniteMeasure μ], ∫ x, (1 : C(K, ℝ)) x ∂μ = μ.real univ :=
    fun μ _ => by simp
  refine ⟨μ₁, μ₂, h1fin, h2fin, h1reg, h2reg, ?_, fun f => ?_, ?_⟩
  · -- singularity, from `w⁺ ⊓ w⁻ = 0`
    have hdis : FDisjoint (LDual.toDual w⁺) (LDual.toDual w⁻) :=
      (LDual.inf_eq_zero_iff (posPart_nonneg w) (negPart_nonneg w)).1
        (posPart_inf_negPart_eq_zero w)
    choose g hg0 hg1 hglt using fun k : ℕ =>
      hdis 1 zero_le_one ((1 / 2 : ℝ) ^ k) (by positivity)
    set U : ℕ → Set K := fun k => {x | 1 / 2 < g k x}
    have hUm : ∀ k, MeasurableSet (U k) := fun k =>
      (isOpen_lt continuous_const (g k).continuous).measurableSet
    have hgpos : ∀ k, 0 ≤ w⁺ (g k) := fun k => (posPart_nonneg w) _ (hg0 k)
    have hgneg : ∀ k, 0 ≤ w⁻ (1 - g k) := fun k => (negPart_nonneg w) _ (sub_nonneg.2 (hg1 k))
    have hlt' : ∀ k, w⁺ (g k) + w⁻ (1 - g k) < (1 / 2 : ℝ) ^ k := fun k => hglt k
    have h1U : ∀ k, μ₁.real (U k) ≤ 2 * (1 / 2 : ℝ) ^ k := by
      intro k
      have h := measureReal_le_integral (ν := μ₁) (f := (2 : ℝ) • g k) (fun x => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        exact mul_nonneg zero_le_two ((hg0 k) x)) (hUm k) fun x (hx : 1 / 2 < g k x) => by
          simp only [ContinuousMap.smul_apply, smul_eq_mul]; linarith
      have hint : ∫ x, ((2 : ℝ) • g k) x ∂μ₁ = 2 * w⁺ (g k) := by
        rw [← h1rep ((2 : ℝ) • g k), map_smul, smul_eq_mul]; rfl
      linarith [hlt' k, hgneg k]
    have h2U : ∀ k, μ₂.real (U k)ᶜ ≤ 2 * (1 / 2 : ℝ) ^ k := by
      intro k
      have h := measureReal_le_integral (ν := μ₂) (f := (2 : ℝ) • (1 - g k)) (fun x => by
        have : g k x ≤ 1 := by simpa using (hg1 k) x
        simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sub_apply,
          ContinuousMap.one_apply]
        linarith) (hUm k).compl fun x (hx : x ∈ (U k)ᶜ) => by
          simp only [U, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
          simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sub_apply,
            ContinuousMap.one_apply]; linarith
      have hint : ∫ x, ((2 : ℝ) • (1 - g k)) x ∂μ₂ = 2 * w⁻ (1 - g k) := by
        rw [← h2rep ((2 : ℝ) • (1 - g k)), map_smul, smul_eq_mul]; rfl
      linarith [hlt' k, hgpos k]
    -- Borel–Cantelli for `μ₁`
    have hsum1 : ∑' k, μ₁ (U k) ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∑' k, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k)) ?_
        (ENNReal.tsum_le_tsum fun k => ?_)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_two).mul_left 2)]
        exact ENNReal.ofReal_ne_top
      · rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ (U k))]
        exact ENNReal.ofReal_le_ofReal (h1U k)
    set N := limsup U atTop
    have hN1 : μ₁ N = 0 := measure_limsup_atTop_eq_zero hsum1
    have hNm : MeasurableSet N := MeasurableSet.measurableSet_limsup hUm
    refine ⟨N, hNm, hN1, ?_⟩
    have hNc : Nᶜ = ⋃ n, ⋂ i ≥ n, (U i)ᶜ := by
      simp only [N, Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
        compl_iInter, compl_iUnion]
    rw [hNc]
    refine measure_iUnion_null fun n => ?_
    have hlim : Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 2
    have hT : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (k + n))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hlim.comp (tendsto_add_atTop_nat n))
    refine le_antisymm (ge_of_tendsto' hT fun k => ?_) bot_le
    calc μ₂ (⋂ i ≥ n, (U i)ᶜ) ≤ μ₂ (U (k + n))ᶜ := measure_mono (iInter₂_subset (k + n) (by omega))
      _ = ENNReal.ofReal (μ₂.real (U (k + n))ᶜ) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (h2U _)
  · rw [hsplit, ← h1rep, ← h2rep]; rfl
  · -- the norm
    have h1 : ‖ν‖ = ‖|w|‖ := (LDual.norm_abs w).symm
    have h2 : ‖|w|‖ = |w| 1 := norm_eq_apply_unit ContinuousMap.norm_le_one_iff_abs_le
      (f := LDual.toDual |w|) (abs_nonneg w)
    have h3 : |w| 1 = w⁺ 1 + w⁻ 1 := by
      rw [← posPart_add_negPart w]; rfl
    rw [h1, h2, h3]
    have e1 := h1rep 1
    have e2 := h2rep 1
    simp only [LDual.toDual_apply] at e1 e2
    rw [e1, e2, hone μ₁, hone μ₂]

/-! ### The chosen Jordan parts -/

/-- The positive part of the regular signed measure of `ν`. -/
noncomputable def rcaPos (ν : StrongDual ℝ C(K, ℝ)) : Measure K :=
  Classical.choose (thesis_theorem_2_19 ν)

/-- The negative part of the regular signed measure of `ν`. -/
noncomputable def rcaNeg (ν : StrongDual ℝ C(K, ℝ)) : Measure K :=
  Classical.choose (Classical.choose_spec (thesis_theorem_2_19 ν))

theorem rca_spec (ν : StrongDual ℝ C(K, ℝ)) :
    IsFiniteMeasure (rcaPos ν) ∧ IsFiniteMeasure (rcaNeg ν) ∧ (rcaPos ν).Regular ∧
      (rcaNeg ν).Regular ∧ rcaPos ν ⟂ₘ rcaNeg ν ∧
      (∀ f : C(K, ℝ), ν f = (∫ x, f x ∂rcaPos ν) - ∫ x, f x ∂rcaNeg ν) ∧
      ‖ν‖ = (rcaPos ν).real univ + (rcaNeg ν).real univ :=
  Classical.choose_spec (Classical.choose_spec (thesis_theorem_2_19 ν))

/-- The regular signed measure of `ν`, `μ_ν(A) = μ₁(A) - μ₂(A)`. -/
noncomputable def rcaSet (ν : StrongDual ℝ C(K, ℝ)) (A : Set K) : ℝ :=
  (rcaPos ν).real A - (rcaNeg ν).real A

/-! ### Lemma 2.23 -/

section Lemma223

variable {ν : StrongDual ℝ C(K, ℝ)} {μ₁ μ₂ : Measure K} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
  (hrep : ∀ f : C(K, ℝ), ν f = (∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂)
include hrep

/-- **Thesis, Lemma 2.23 (1).** -/
theorem thesis_lemma_2_23_i [μ₁.Regular] [μ₂.Regular] {O : Set K} (hO : IsOpen O) {ε : ℝ}
    (hε : 0 < ε) : ∃ f : C(K, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∉ O, f x = 0) ∧
      |μ₁.real O - μ₂.real O| - ε < |ν f| := by
  have hε4 : ENNReal.ofReal (ε / 4) ≠ 0 := by simpa using (show 0 < ε / 4 by positivity)
  obtain ⟨C₁, hC₁O, hC₁c, hC₁⟩ :=
    hO.measurableSet.exists_isCompact_sdiff_lt (μ := μ₁) (measure_ne_top _ _) hε4
  obtain ⟨C₂, hC₂O, hC₂c, hC₂⟩ :=
    hO.measurableSet.exists_isCompact_sdiff_lt (μ := μ₂) (measure_ne_top _ _) hε4
  set C := C₁ ∪ C₂
  have hCc : IsCompact C := hC₁c.union hC₂c
  have hCO : C ⊆ O := union_subset hC₁O hC₂O
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    hCc.isClosed (Set.disjoint_compl_left_iff_subset.2 hCO)
  have hfr : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => hf01 x
  have hbound : ∀ (μ : Measure K) [IsFiniteMeasure μ] (C' : Set K), C' ⊆ C →
      μ.real (O \ C') < ε / 4 → |∫ x, f x ∂μ - μ.real O| < ε / 4 := by
    intro μ _ C' hC'C hsmall
    have h1 : μ.real C ≤ ∫ x, f x ∂μ :=
      measureReal_le_integral (fun x => (hfr x).1) hCc.measurableSet fun x hx => by
        rw [hf1 hx]; simp
    have h2 : ∫ x, f x ∂μ ≤ μ.real O :=
      integral_le_measureReal (fun x => (hfr x).2) hO.measurableSet fun x hx => by
        rw [hf0 hx]; simp
    have h3 : μ.real O - μ.real C ≤ μ.real (O \ C') := by
      rw [← measureReal_sdiff hCO hCc.measurableSet]
      exact measureReal_mono (sdiff_subset_sdiff_right hC'C)
    rw [abs_lt]; constructor <;> linarith
  have e1 := hbound μ₁ C₁ subset_union_left (ENNReal.toReal_lt_of_lt_ofReal hC₁)
  have e2 := hbound μ₂ C₂ subset_union_right (ENNReal.toReal_lt_of_lt_ofReal hC₂)
  refine ⟨f, hfr, fun x hx => hf0 hx, ?_⟩
  rw [hrep]
  have := abs_sub_abs_le_abs_sub (μ₁.real O - μ₂.real O) ((∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂)
  have h4 : |(μ₁.real O - μ₂.real O) - ((∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂)| < ε / 2 := by
    rw [abs_lt] at e1 e2 ⊢; constructor <;> linarith
  linarith

omit hrep in
/-- `|∫ f dμ| ≤ μ{f ≠ 0}` for `‖f‖ ≤ 1`. -/
theorem abs_integral_le_measureReal_support (μ : Measure K) [IsFiniteMeasure μ] {f : C(K, ℝ)}
    (hf : ‖f‖ ≤ 1) : |∫ x, f x ∂μ| ≤ μ.real {x | f x ≠ 0} := by
  have hA : MeasurableSet {x | f x ≠ 0} :=
    (isOpen_ne_fun f.continuous continuous_const).measurableSet
  rw [← integral_indicator_one hA]
  refine (abs_integral_le_integral_abs).trans (integral_mono (ContinuousMap.integrable' f).abs
    ((integrable_const 1).indicator hA) fun x => ?_)
  by_cases hx : f x ≠ 0
  · rw [indicator_of_mem hx]
    have := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at this; simp only [Pi.one_apply]; linarith
  · push Not at hx
    rw [indicator_of_notMem (by simpa using hx), hx, abs_zero]

/-- **Thesis, Lemma 2.23 (2).** -/
theorem thesis_lemma_2_23_ii [μ₁.Regular] [μ₂.Regular] (hsing : μ₁ ⟂ₘ μ₂) {f : C(K, ℝ)}
    (hf : ‖f‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ O, IsOpen O ∧ O ⊆ {x | f x ≠ 0} ∧ |ν f| / 2 - ε ≤ |μ₁.real O - μ₂.real O| := by
  set A := {x | f x ≠ 0}
  have hAo : IsOpen A := isOpen_ne_fun f.continuous continuous_const
  have hAm := hAo.measurableSet
  obtain ⟨N, hNm, hN1, hN2⟩ := hsing
  have hN1r : μ₁.real N = 0 := by simp [measureReal_def, hN1]
  have hN2r : μ₂.real Nᶜ = 0 := by simp [measureReal_def, hN2]
  have e1 : μ₁.real A ≤ μ₁.real (A \ N) := by
    calc μ₁.real A ≤ μ₁.real ((A \ N) ∪ N) := measureReal_mono (fun x hx => by
          by_cases h : x ∈ N
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)
      _ ≤ μ₁.real (A \ N) + μ₁.real N := measureReal_union_le _ _
      _ = μ₁.real (A \ N) := by rw [hN1r, add_zero]
  have e2 : μ₂.real A ≤ μ₂.real (A ∩ N) := by
    calc μ₂.real A ≤ μ₂.real ((A ∩ N) ∪ Nᶜ) := measureReal_mono (fun x hx => by
          by_cases h : x ∈ N
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h)
      _ ≤ μ₂.real (A ∩ N) + μ₂.real Nᶜ := measureReal_union_le _ _
      _ = μ₂.real (A ∩ N) := by rw [hN2r, add_zero]
  have hsum : |ν f| ≤ μ₁.real (A \ N) + μ₂.real (A ∩ N) := by
    rw [hrep]
    calc |(∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂| ≤ |∫ x, f x ∂μ₁| + |∫ x, f x ∂μ₂| := abs_sub _ _
      _ ≤ μ₁.real A + μ₂.real A := add_le_add (abs_integral_le_measureReal_support μ₁ hf)
          (abs_integral_le_measureReal_support μ₂ hf)
      _ ≤ _ := add_le_add e1 e2
  have hεne : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  rcases le_total (μ₂.real (A ∩ N)) (μ₁.real (A \ N)) with hcase | hcase
  · -- remove a compact part of `A ∩ N`
    obtain ⟨C, hCsub, hCc, hC⟩ := (hAm.inter hNm).exists_isCompact_sdiff_lt (μ := μ₂)
      (measure_ne_top _ _) hεne
    refine ⟨A \ C, hAo.sdiff hCc.isClosed, sdiff_subset, ?_⟩
    have h1 : μ₁.real (A \ N) ≤ μ₁.real (A \ C) :=
      measureReal_mono (sdiff_subset_sdiff_right (hCsub.trans inter_subset_right))
    have h2 : μ₂.real (A \ C) < ε := by
      calc μ₂.real (A \ C) ≤ μ₂.real (((A ∩ N) \ C) ∪ Nᶜ) := measureReal_mono (fun x hx => by
            by_cases h : x ∈ N
            · exact Or.inl ⟨⟨hx.1, h⟩, hx.2⟩
            · exact Or.inr h)
        _ ≤ μ₂.real ((A ∩ N) \ C) + μ₂.real Nᶜ := measureReal_union_le _ _
        _ < ε := by rw [hN2r, add_zero]; exact ENNReal.toReal_lt_of_lt_ofReal hC
    have := le_abs_self (μ₁.real (A \ C) - μ₂.real (A \ C))
    linarith
  · -- remove a compact part of `A \ N`
    obtain ⟨C, hCsub, hCc, hC⟩ := (hAm.diff hNm).exists_isCompact_sdiff_lt (μ := μ₁)
      (measure_ne_top _ _) hεne
    refine ⟨A \ C, hAo.sdiff hCc.isClosed, sdiff_subset, ?_⟩
    have h1 : μ₂.real (A ∩ N) ≤ μ₂.real (A \ C) :=
      measureReal_mono fun x hx => ⟨hx.1, fun hxC => (hCsub hxC).2 hx.2⟩
    have h2 : μ₁.real (A \ C) < ε := by
      calc μ₁.real (A \ C) ≤ μ₁.real (((A \ N) \ C) ∪ N) := measureReal_mono (fun x hx => by
            by_cases h : x ∈ N
            · exact Or.inr h
            · exact Or.inl ⟨⟨hx.1, h⟩, hx.2⟩)
        _ ≤ μ₁.real ((A \ N) \ C) + μ₁.real N := measureReal_union_le _ _
        _ < ε := by rw [hN1r, add_zero]; exact ENNReal.toReal_lt_of_lt_ofReal hC
    have := neg_abs_le (μ₁.real (A \ C) - μ₂.real (A \ C))
    linarith

end Lemma223

/-! ### Theorem 2.24, (ii) ⇔ (iii) -/

/-- **Thesis, Theorem 2.24, (ii) ⇔ (iii)** (through Lemma 2.23). -/
theorem thesis_theorem_2_24_ii_iff_iii {A : Set (LDual C(K, ℝ))} :
    (∀ O : ℕ → Set K, (∀ n, IsOpen (O n)) → (∀ i j, i ≠ j → Disjoint (O i) (O j)) →
        ∀ γ > 0, ∀ᶠ n in atTop, ∀ a ∈ A, |rcaSet (LDual.toDual a) (O n)| < γ) ↔
      (∀ f : ℕ → C(K, ℝ), (∀ m, ‖f m‖ = 1) → (∀ i j, i ≠ j → |f i| ⊓ |f j| = 0) →
        ∀ γ > 0, ∀ᶠ m in atTop, ∀ a ∈ A, |a (f m)| < γ) := by
  constructor
  · intro h f hf1 hfdis γ hγ
    by_contra hnot
    rw [not_eventually] at hnot
    obtain ⟨φ, hφ, hφf⟩ := extraction_of_frequently_atTop hnot
    choose a haA ha using fun k => (show ∃ a ∈ A, γ ≤ |a (f (φ k))| by
      have := hφf k; push Not at this; exact this)
    -- open sets from Lemma 2.23 (2)
    have hO : ∀ k, ∃ O, IsOpen O ∧ O ⊆ {x | f (φ k) x ≠ 0} ∧
        |a k (f (φ k))| / 2 - γ / 4 ≤ |rcaSet (LDual.toDual (a k)) O| := by
      intro k
      obtain ⟨hfin1, hfin2, hreg1, hreg2, hsing, hrep, -⟩ := rca_spec (LDual.toDual (a k))
      exact thesis_lemma_2_23_ii hrep hsing (hf1 _).le (by positivity)
    choose O hOo hOsub hOval using hO
    have hOdis : ∀ i j, i ≠ j → Disjoint (O i) (O j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hfx := congrArg (fun g : C(K, ℝ) => g x) (hfdis _ _ (hφ.injective.ne hij))
      simp only [ContinuousMap.inf_apply, ContinuousMap.zero_apply, ContinuousMap.abs_apply] at hfx
      have h1 := hOsub i hxi
      have h2 := hOsub j hxj
      simp only [mem_ofPred_eq] at h1 h2
      rcases min_eq_iff.1 hfx with ⟨h, -⟩ | ⟨h, -⟩
      · exact h1 (abs_eq_zero.1 h)
      · exact h2 (abs_eq_zero.1 h)
    obtain ⟨k, hk⟩ := (h O hOo hOdis (γ / 4) (by positivity)).exists
    have := hOval k
    have := hk (a k) (haA k)
    have := ha k
    linarith
  · intro h O hOo hOdis γ hγ
    by_contra hnot
    rw [not_eventually] at hnot
    obtain ⟨φ, hφ, hφf⟩ := extraction_of_frequently_atTop hnot
    choose a haA ha using fun k => (show ∃ a ∈ A, γ ≤ |rcaSet (LDual.toDual a) (O (φ k))| by
      have := hφf k; push Not at this; exact this)
    -- test functions from Lemma 2.23 (1)
    have hf : ∀ k, ∃ f : C(K, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∉ O (φ k), f x = 0) ∧
        γ / 2 < |a k f| := by
      intro k
      obtain ⟨hfin1, hfin2, hreg1, hreg2, -, hrep, -⟩ := rca_spec (LDual.toDual (a k))
      obtain ⟨f, h1, h2, h3⟩ := thesis_lemma_2_23_i hrep (hOo (φ k)) (half_pos hγ)
      refine ⟨f, h1, h2, ?_⟩
      have := ha k
      unfold rcaSet at this
      have : γ / 2 < |LDual.toDual (a k) f| := by linarith
      exact this
    choose f hf01 hf0 hfval using hf
    have hfne : ∀ k, f k ≠ 0 := fun k hk => by
      have := hfval k; rw [hk, map_zero, abs_zero] at this; linarith
    have hfn : ∀ k, 0 < ‖f k‖ := fun k => norm_pos_iff.2 (hfne k)
    have hfle : ∀ k, ‖f k‖ ≤ 1 := fun k =>
      (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 k x).1]; exact (hf01 k x).2
    set g : ℕ → C(K, ℝ) := fun k => ‖f k‖⁻¹ • f k
    have hg1 : ∀ k, ‖g k‖ = 1 := fun k => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hfn k).ne']
    have hgdis : ∀ i j, i ≠ j → |g i| ⊓ |g j| = 0 := by
      intro i j hij
      ext x
      simp only [g, ContinuousMap.inf_apply, ContinuousMap.abs_apply, ContinuousMap.smul_apply,
        smul_eq_mul, ContinuousMap.zero_apply]
      by_cases hxi : x ∈ O (φ i)
      · have hxj : x ∉ O (φ j) := Set.disjoint_left.1 (hOdis _ _ (hφ.injective.ne hij)) hxi
        rw [hf0 j x hxj, mul_zero, abs_zero]
        exact min_eq_right (abs_nonneg _)
      · rw [hf0 i x hxi, mul_zero, abs_zero]
        exact min_eq_left (abs_nonneg _)
    obtain ⟨k, hk⟩ := (h g hg1 hgdis (γ / 2) (half_pos hγ)).exists
    have h1 := hk (a k) (haA k)
    have hval : |a k (g k)| = ‖f k‖⁻¹ * |a k (f k)| := by
      simp only [g, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm]
    have hge : |a k (f k)| ≤ ‖f k‖⁻¹ * |a k (f k)| := by
      have : 1 ≤ ‖f k‖⁻¹ := (one_le_inv₀ (hfn k)).2 (hfle k)
      nlinarith [abs_nonneg (a k (f k))]
    have := hfval k
    linarith

/-- **Thesis, Theorem 2.24 (Grothendieck's weak compactness criterion), (i) ⇔ (ii) ⇔ (iii).** -/
theorem thesis_theorem_2_24_tfae {A : Set (LDual C(K, ℝ))} (hbd : ∃ M, ∀ a ∈ A, ‖a‖ ≤ M) :
    List.TFAE [IsRelWeaklyCompact (LDual.toDual '' A),
      ∀ O : ℕ → Set K, (∀ n, IsOpen (O n)) → (∀ i j, i ≠ j → Disjoint (O i) (O j)) →
        ∀ γ > 0, ∀ᶠ n in atTop, ∀ a ∈ A, |rcaSet (LDual.toDual a) (O n)| < γ,
      ∀ f : ℕ → C(K, ℝ), (∀ m, ‖f m‖ = 1) → (∀ i j, i ≠ j → |f i| ⊓ |f j| = 0) →
        ∀ γ > 0, ∀ᶠ m in atTop, ∀ a ∈ A, |a (f m)| < γ] := by
  tfae_have 1 ↔ 3 := thesis_theorem_2_24 hbd
  tfae_have 2 ↔ 3 := thesis_theorem_2_24_ii_iff_iii
  tfae_finish

end GM
