import GrothendieckMarcinkiewicz.Lattice.CaSpace

/-!
# Completeness of `ca(Σ)` (Lemma 2.17)

A Cauchy sequence in total variation converges setwise, uniformly in the set. The limit is
finitely additive, its partial sums over a disjoint sequence are absolutely summable (they are
differences of two values of the limit), and uniform convergence gives countable additivity.
Convergence in norm follows from `‖ρ‖ = |ρ|(X) = max_B (ρ(B) - ρ(X \ B)) ≤ 2 sup_A |ρ(A)|`.
-/

open MeasureTheory Set Filter Topology Function

namespace GM

namespace CA

variable {X : Type*} [MeasurableSpace X]

theorem abs_apply_le_norm (ρ : CA X) (A : Set X) : |toSM ρ A| ≤ ‖ρ‖ := by
  rw [← Real.norm_eq_abs, norm_def]
  exact (SignedMeasure.norm_le_totalVariation _ A).trans
    (measureReal_mono (subset_univ A) (measure_ne_top _ _))

theorem norm_le_two_mul {ρ : CA X} {ε : ℝ} (h : ∀ A, MeasurableSet A → |toSM ρ A| ≤ ε) :
    ‖ρ‖ ≤ 2 * ε := by
  obtain ⟨⟨B, ⟨hB, -⟩, hBeq⟩, -⟩ := isGreatest_abs ρ MeasurableSet.univ
  rw [norm_eq_abs_apply, ← hBeq]
  have h1 := h B hB
  have h2 := h _ (MeasurableSet.univ.diff hB)
  rw [abs_le] at h1 h2
  show toSM ρ B - toSM ρ (univ \ B) ≤ 2 * ε
  linarith

/-- A finitely additive set function is additive over finite disjoint unions. -/
theorem finset_additive (F : Set X → ℝ) (hempty : F ∅ = 0)
    (hunion : ∀ A B, Disjoint A B → MeasurableSet A → MeasurableSet B → F (A ∪ B) = F A + F B)
    (f : ℕ → Set X) (hf : ∀ i, MeasurableSet (f i)) (hdis : Pairwise (Disjoint on f))
    (s : Finset ℕ) : F (⋃ i ∈ s, f i) = ∑ i ∈ s, F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hempty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, hunion _ _ _ (hf a)
      (Finset.measurableSet_biUnion _ fun i _ => hf i), ih]
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hdis (fun h => ha (h ▸ hi))

instance instCompleteSpace : CompleteSpace (CA X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun μ hμ => ?_
  have hCau := Metric.cauchySeq_iff.1 hμ
  -- setwise Cauchy
  have hc : ∀ A, CauchySeq fun n => toSM (μ n) A := fun A => by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hCau ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have := abs_apply_le_norm (μ m - μ n) A
    rw [toSM_sub, FunLike.coe_sub, Pi.sub_apply] at this
    exact lt_of_le_of_lt this (by rw [← dist_eq_norm]; exact hN m hm n hn)
  choose L hL using fun A => cauchySeq_tendsto_of_complete (hc A)
  -- uniform convergence
  have hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ A, |toSM (μ n) A - L A| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hCau ε hε
    refine ⟨N, fun n hn A => ?_⟩
    have hlim : Tendsto (fun m => |toSM (μ n) A - toSM (μ m) A|) atTop
        (𝓝 |toSM (μ n) A - L A|) := ((hL A).const_sub _).abs
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
    have := abs_apply_le_norm (μ n - μ m) A
    rw [toSM_sub, FunLike.coe_sub, Pi.sub_apply] at this
    exact this.trans (by rw [← dist_eq_norm]; exact (hN n hn m hm).le)
  -- a uniform bound
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖μ n‖ ≤ C := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hμ.isBounded_range
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  have hLC : ∀ A, |L A| ≤ C := fun A =>
    le_of_tendsto (hL A).abs (Eventually.of_forall fun n =>
      (abs_apply_le_norm (μ n) A).trans (hC n))
  -- properties of the limit
  have hL0 : ∀ A, ¬ MeasurableSet A → L A = 0 := fun A hA =>
    tendsto_nhds_unique (hL A) (by
      simp only [VectorMeasure.not_measurable _ hA]; exact tendsto_const_nhds)
  have hLempty : L ∅ = 0 := tendsto_nhds_unique (hL ∅) (by
    simp only [VectorMeasure.empty]; exact tendsto_const_nhds)
  have hLunion : ∀ A B, Disjoint A B → MeasurableSet A → MeasurableSet B →
      L (A ∪ B) = L A + L B := fun A B hAB hA hB =>
    tendsto_nhds_unique (hL (A ∪ B)) (by
      simp only [apply_union hAB hA hB]; exact (hL A).add (hL B))
  have hLfin := finset_additive L hLempty hLunion
  -- the limit signed measure
  set ν : SignedMeasure X :=
    { measureOf' := L
      empty' := hLempty
      not_measurable' := hL0
      m_iUnion' := by
        intro f hf hdis
        -- absolute summability
        have habs : Summable fun i => |L (f i)| := by
          refine summable_of_sum_range_le (c := 2 * C) (fun i => abs_nonneg _) fun N => ?_
          classical
          set P := (Finset.range N).filter fun i => 0 ≤ L (f i)
          set Q := (Finset.range N).filter fun i => ¬ 0 ≤ L (f i)
          have hsplit : ∑ i ∈ Finset.range N, |L (f i)| =
              ∑ i ∈ P, L (f i) - ∑ i ∈ Q, L (f i) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i => 0 ≤ L (f i))]
            rw [Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.1 hi).2,
              Finset.sum_congr rfl fun i hi => abs_of_neg (not_le.1 (Finset.mem_filter.1 hi).2),
              Finset.sum_neg_distrib]
            ring
          rw [hsplit, ← hLfin f hf hdis, ← hLfin f hf hdis]
          have h1 := hLC (⋃ i ∈ P, f i)
          have h2 := hLC (⋃ i ∈ Q, f i)
          rw [abs_le] at h1 h2
          linarith
        refine (habs.of_abs.hasSum_iff_tendsto_nat).2 ?_
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨n, hn⟩ := hunif (ε / 4) (by positivity)
        have hμn := ((toSM (μ n)).m_iUnion hf hdis).tendsto_sum_nat
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hμn (ε / 4) (by positivity)
        refine ⟨N, fun M hM => ?_⟩
        have hBM : ∑ i ∈ Finset.range M, L (f i) = L (⋃ i ∈ Finset.range M, f i) :=
          (hLfin f hf hdis _).symm
        have hBMμ : ∑ i ∈ Finset.range M, toSM (μ n) (f i) =
            toSM (μ n) (⋃ i ∈ Finset.range M, f i) :=
          (finset_additive _ (VectorMeasure.empty _) (fun A B hAB hA hB => apply_union hAB hA hB)
            f hf hdis _).symm
        have h1 := hn n le_rfl (⋃ i ∈ Finset.range M, f i)
        have h2 := hN M hM
        have h3 := hn n le_rfl (⋃ i, f i)
        rw [Real.dist_eq] at h2 ⊢
        rw [hBM]
        rw [hBMμ] at h2
        rw [abs_le] at h1 h3
        rw [abs_lt] at h2 ⊢
        constructor <;> linarith }
  refine ⟨ofSM ν, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have := norm_le_two_mul (ρ := μ n - ofSM ν) (ε := ε / 3) fun A _ => by
    rw [toSM_sub, FunLike.coe_sub, Pi.sub_apply]
    exact hN n hn A
  linarith

/-- **Thesis, Lemma 2.17**: `ca(Σ)` is a Banach lattice and an L-space. -/
theorem thesis_lemma_2_17 : CompleteSpace (CA X) ∧ IsLSpace (CA X) :=
  ⟨inferInstance, isLSpace⟩

end CA

end GM
