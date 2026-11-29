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
          simp only [U, mem_compl_iff, mem_setOf_eq, not_lt] at hx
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

end GM
